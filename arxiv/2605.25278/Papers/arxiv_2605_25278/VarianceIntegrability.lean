module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Rawat, Flaviano Morone, David J.
   Heeger, Stefano Martiniani, "Exact Variance and Fano Factor for Arbitrary Level Crossings in
   Stationary Gaussian Processes", arXiv:2605.25278, https://arxiv.org/abs/2605.25278. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.KacRiceOneDim.LevelSecondMoment
public import Papers.arxiv_2605_25278.CovarianceDiagonalization
public import Papers.arxiv_2605_25278.GaussianIntegrals
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.OwensT

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Rotated Kac–Rice Density Bridge and Geman Local Integrability

Explicit excess correlation integrands (`integrandUpcrossing`, `integrandCrossing`) and Fano
factors (`fanoUpcrossing`, `fanoCrossing`) for arbitrary-level crossings of stationary centered
Gaussian processes, together with:
1. **Rotated `π / 4` Kac–Rice bridge**: identifying `upcrossingDensity2 - upcrossingDensity1²`
   with `integrandUpcrossing` and `levelCrossingDensity2 - levelCrossingDensity1²` with
   `integrandCrossing` via the orthogonal rotation `(y₁, y₂) ↦ ((y₂ - y₁)/√2, (y₂ + y₁)/√2)` and
   `GaussianIntegrals`.
2. **Geman local integrability**: establishing `IntegrableOn` of `levelCrossingDensity2` and
   `upcrossingDensity2` on any finite box `[a, b] ×ˢ [a, b]` from `IsGemanIntegrable r T₀`.

## Main declarations

- `Papers.arxiv_2605_25278.integrandUpcrossing`, `integrandCrossing`, `fanoUpcrossing`,
  `fanoCrossing`, `integrandUpcrossing_neg_lag`, `integrandCrossing_neg_lag`.
- `Papers.arxiv_2605_25278.upcrossingDensity1_statKernel_eq`,
  `downcrossingDensity1_statKernel_eq`, `levelCrossingDensity1_statKernel_eq`,
  `upcrossingDensity2_eq`, `levelCrossingDensity2_eq`,
  `upcrossingDensity2_sub_prod_eq_integrandUpcrossing`,
  `levelCrossingDensity2_sub_prod_eq_integrandCrossing`,
  `upcrossingDensity2_statKernel_symm_diff`, `levelCrossingDensity2_statKernel_symm_diff`.
- `Papers.arxiv_2605_25278.isGemanIntegrable_mono_pos`,
  `integrableOn_Ioc_levelCrossingDensity2_of_geman`, `integrableOn_Ioc_upcrossingDensity2_of_geman`,
  `integrableOn_Ioc_integrandCrossing_of_geman`, `integrableOn_Ioc_integrandUpcrossing_of_geman`,
  `integrableOn_levelCrossingDensity2_of_geman`, `integrableOn_upcrossingDensity2_of_geman`.

## Source correspondence

- `arxiv.tex` (`arXiv:2605.25278`):
  `eq:geman_condition`, `eq:Iup_final_result_owensT`, `eq:fano_factor_final`,
  `eq:I_final_result_owensT_crossing_main`, `eq:fano_factor_final_cross`,
  `section:variance_derivation1`, `section:proof_theorem_upcrossing`,
  `section:explicit_formulae_for_crossings`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2605_25278

/-! ### 1. Explicit Excess Correlation Integrands and Fano Factors -/

/-- Excess two-point correlation integrand `I_up(u, t)` for strict upcrossings at level `u`
and lag `t`. -/
def integrandUpcrossing (r : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (Real.exp (-corrDelta r t * u ^ 2) / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2))) *
    ((Real.exp (-corrAlpha r t * corrGamma r u t ^ 2) /
        (2 * √(corrAlpha r t * corrBeta r t))) *
      (1 + √Real.pi * corrGamma r u t * √(corrAlpha r t + corrBeta r t) *
        Real.exp (corrAlpha r t ^ 2 * corrGamma r u t ^ 2 / (corrAlpha r t + corrBeta r t)) *
        TauCeti.Real.erf
          (corrAlpha r t * corrGamma r u t / √(corrAlpha r t + corrBeta r t))) +
      Real.pi * ((corrAlpha r t - corrBeta r t -
          2 * corrAlpha r t * corrBeta r t * corrGamma r u t ^ 2) /
          (corrAlpha r t * corrBeta r t)) *
        Real.owensT (corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
            (corrAlpha r t + corrBeta r t))) √(corrAlpha r t / corrBeta r t)) -
    (1 / (4 * Real.pi ^ 2)) * ((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / r 0)

/-- Definitional unfolding of `integrandUpcrossing`. -/
theorem integrandUpcrossing_def (r : ℝ → ℝ) (u t : ℝ) :
    integrandUpcrossing r u t =
      (Real.exp (-corrDelta r t * u ^ 2) / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2))) *
        ((Real.exp (-corrAlpha r t * corrGamma r u t ^ 2) /
            (2 * √(corrAlpha r t * corrBeta r t))) *
          (1 + √Real.pi * corrGamma r u t * √(corrAlpha r t + corrBeta r t) *
            Real.exp (corrAlpha r t ^ 2 * corrGamma r u t ^ 2 / (corrAlpha r t + corrBeta r t)) *
            TauCeti.Real.erf
              (corrAlpha r t * corrGamma r u t / √(corrAlpha r t + corrBeta r t))) +
          Real.pi * ((corrAlpha r t - corrBeta r t -
              2 * corrAlpha r t * corrBeta r t * corrGamma r u t ^ 2) /
              (corrAlpha r t * corrBeta r t)) *
            Real.owensT (corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
                (corrAlpha r t + corrBeta r t))) √(corrAlpha r t / corrBeta r t)) -
        (1 / (4 * Real.pi ^ 2)) * ((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / r 0) := by
  rfl

/-- Excess two-point correlation integrand `I(u, t)` for total level crossings at level `u`
and lag `t`. -/
def integrandCrossing (r : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (Real.exp (-corrDelta r t * u ^ 2) / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2))) *
    ((2 * Real.exp (-corrAlpha r t * corrGamma r u t ^ 2) /
        √(corrAlpha r t * corrBeta r t)) *
      (1 + √Real.pi * corrGamma r u t * √(corrAlpha r t + corrBeta r t) *
        Real.exp (corrAlpha r t ^ 2 * corrGamma r u t ^ 2 / (corrAlpha r t + corrBeta r t)) *
        TauCeti.Real.erf
          (corrAlpha r t * corrGamma r u t / √(corrAlpha r t + corrBeta r t))) +
      4 * Real.pi * ((corrAlpha r t - corrBeta r t -
          2 * corrAlpha r t * corrBeta r t * corrGamma r u t ^ 2) /
          (corrAlpha r t * corrBeta r t)) *
        (Real.owensT (corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
            (corrAlpha r t + corrBeta r t))) √(corrAlpha r t / corrBeta r t) - 1 / 8)) -
    (1 / Real.pi ^ 2) * ((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / r 0)

/-- Definitional unfolding of `integrandCrossing`. -/
theorem integrandCrossing_def (r : ℝ → ℝ) (u t : ℝ) :
    integrandCrossing r u t =
      (Real.exp (-corrDelta r t * u ^ 2) / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2))) *
        ((2 * Real.exp (-corrAlpha r t * corrGamma r u t ^ 2) /
            √(corrAlpha r t * corrBeta r t)) *
          (1 + √Real.pi * corrGamma r u t * √(corrAlpha r t + corrBeta r t) *
            Real.exp (corrAlpha r t ^ 2 * corrGamma r u t ^ 2 / (corrAlpha r t + corrBeta r t)) *
            TauCeti.Real.erf
              (corrAlpha r t * corrGamma r u t / √(corrAlpha r t + corrBeta r t))) +
          4 * Real.pi * ((corrAlpha r t - corrBeta r t -
              2 * corrAlpha r t * corrBeta r t * corrGamma r u t ^ 2) /
              (corrAlpha r t * corrBeta r t)) *
            (Real.owensT (corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
                (corrAlpha r t + corrBeta r t))) √(corrAlpha r t / corrBeta r t) - 1 / 8)) -
        (1 / Real.pi ^ 2) * ((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / r 0) := by
  rfl

/-- Asymptotic upcrossing Fano factor `FF_up(u)` in terms of `integrandUpcrossing`. -/
def fanoUpcrossing (r : ℝ → ℝ) (u : ℝ) : ℝ :=
  1 + 4 * Real.pi * √(r 0 / (-deriv^[2] r 0)) * Real.exp (u ^ 2 / (2 * r 0)) *
    ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t

/-- Definitional unfolding of `fanoUpcrossing`. -/
theorem fanoUpcrossing_def (r : ℝ → ℝ) (u : ℝ) :
    fanoUpcrossing r u =
      1 + 4 * Real.pi * √(r 0 / (-deriv^[2] r 0)) * Real.exp (u ^ 2 / (2 * r 0)) *
        ∫ t in Set.Ioi (0 : ℝ), integrandUpcrossing r u t := by
  rfl

/-- Asymptotic total-crossing Fano factor `FF(u)` in terms of `integrandCrossing`. -/
def fanoCrossing (r : ℝ → ℝ) (u : ℝ) : ℝ :=
  1 + 2 * Real.pi * √(r 0 / (-deriv^[2] r 0)) * Real.exp (u ^ 2 / (2 * r 0)) *
    ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t

/-- Definitional unfolding of `fanoCrossing`. -/
theorem fanoCrossing_def (r : ℝ → ℝ) (u : ℝ) :
    fanoCrossing r u =
      1 + 2 * Real.pi * √(r 0 / (-deriv^[2] r 0)) * Real.exp (u ^ 2 / (2 * r 0)) *
        ∫ t in Set.Ioi (0 : ℝ), integrandCrossing r u t := by
  rfl

section Parity

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}

/-- Evenness `corrAlpha r (-t) = corrAlpha r t` for a stationary centered Gaussian process. -/
theorem corrAlpha_neg (hX : IsStationaryCenteredGaussianProcess X P r) (t : ℝ) :
    corrAlpha r (-t) = corrAlpha r t := by
  simp only [corrAlpha_def, r_even hX t, deriv_r_odd hX t, deriv2_r_even hX t, neg_sq]

/-- Evenness `corrBeta r (-t) = corrBeta r t` for a stationary centered Gaussian process. -/
theorem corrBeta_neg (hX : IsStationaryCenteredGaussianProcess X P r) (t : ℝ) :
    corrBeta r (-t) = corrBeta r t := by
  simp only [corrBeta_def, r_even hX t, deriv_r_odd hX t, deriv2_r_even hX t, neg_sq]

/-- Oddness `corrGamma r u (-t) = -corrGamma r u t` for a stationary centered Gaussian
process. -/
theorem corrGamma_neg (hX : IsStationaryCenteredGaussianProcess X P r) (u t : ℝ) :
    corrGamma r u (-t) = -corrGamma r u t := by
  simp only [corrGamma_def, r_even hX t, deriv_r_odd hX t]; ring

/-- Evenness `corrDelta r (-t) = corrDelta r t` for a stationary centered Gaussian process. -/
theorem corrDelta_neg (hX : IsStationaryCenteredGaussianProcess X P r) (t : ℝ) :
    corrDelta r (-t) = corrDelta r t := by
  simp only [corrDelta_def, r_even hX t]

/-- Lag-reversal symmetry `integrandUpcrossing r u (-t) = integrandUpcrossing r u t`. -/
theorem integrandUpcrossing_neg_lag (hX : IsStationaryCenteredGaussianProcess X P r)
    (u t : ℝ) : integrandUpcrossing r u (-t) = integrandUpcrossing r u t := by
  simp only [integrandUpcrossing_def, r_even hX t, corrAlpha_neg hX t, corrBeta_neg hX t,
    corrGamma_neg hX u t, corrDelta_neg hX t]
  rw [neg_sq]
  have hneg1 : corrAlpha r t * (-corrGamma r u t) / √(corrAlpha r t + corrBeta r t) =
      -(corrAlpha r t * corrGamma r u t / √(corrAlpha r t + corrBeta r t)) := by ring
  have hneg2 : -corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
        (corrAlpha r t + corrBeta r t)) =
      -(corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
        (corrAlpha r t + corrBeta r t))) := by ring
  rw [hneg1, hneg2, TauCeti.Real.erf_neg, Real.owensT_neg_left]
  ring

/-- Lag-reversal symmetry `integrandCrossing r u (-t) = integrandCrossing r u t`. -/
theorem integrandCrossing_neg_lag (hX : IsStationaryCenteredGaussianProcess X P r)
    (u t : ℝ) : integrandCrossing r u (-t) = integrandCrossing r u t := by
  simp only [integrandCrossing_def, r_even hX t, corrAlpha_neg hX t, corrBeta_neg hX t,
    corrGamma_neg hX u t, corrDelta_neg hX t]
  rw [neg_sq]
  have hneg1 : corrAlpha r t * (-corrGamma r u t) / √(corrAlpha r t + corrBeta r t) =
      -(corrAlpha r t * corrGamma r u t / √(corrAlpha r t + corrBeta r t)) := by ring
  have hneg2 : -corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
        (corrAlpha r t + corrBeta r t)) =
      -(corrGamma r u t * √(2 * corrAlpha r t * corrBeta r t /
        (corrAlpha r t + corrBeta r t))) := by ring
  rw [hneg1, hneg2, TauCeti.Real.erf_neg, Real.owensT_neg_left]
  ring

end Parity

/-! ### 2. Rotated `π / 4` Kac–Rice Density Bridge -/

section RotatedBridge

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}

/-- Closed form for `upcrossingDensity1 (statKernel r) u s`. -/
theorem upcrossingDensity1_statKernel_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_pos : 0 < r 0) (hq_pos : 0 < -deriv^[2] r 0) (u s : ℝ) :
    upcrossingDensity1 (statKernel r) u s =
      (2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) := by
  have hr10 : r10 (statKernel r) s s = 0 := by simp [deriv_r_zero hX]
  have hrss : 0 < statKernel r s s := by simpa using hr_pos
  have hr11 : 0 < r11 (statKernel r) s s := by simpa using hq_pos
  rw [upcrossingDensity1_eq_of_r10_eq_zero hr10 hrss hr11]
  simp [neg_div]

/-- Closed form for `downcrossingDensity1 (statKernel r) u s`. -/
theorem downcrossingDensity1_statKernel_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_pos : 0 < r 0) (hq_pos : 0 < -deriv^[2] r 0) (u s : ℝ) :
    downcrossingDensity1 (statKernel r) u s =
      (2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) := by
  have hr10 : r10 (statKernel r) s s = 0 := by simp [deriv_r_zero hX]
  have hrss : 0 < statKernel r s s := by simpa using hr_pos
  have hr11 : 0 < r11 (statKernel r) s s := by simpa using hq_pos
  rw [downcrossingDensity1_eq_of_r10_eq_zero hr10 hrss hr11]
  simp [neg_div]

/-- Closed form for `levelCrossingDensity1 (statKernel r) u s`. -/
theorem levelCrossingDensity1_statKernel_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_pos : 0 < r 0) (hq_pos : 0 < -deriv^[2] r 0) (u s : ℝ) :
    levelCrossingDensity1 (statKernel r) u s =
      Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) := by
  have hr10 : r10 (statKernel r) s s = 0 := by simp [deriv_r_zero hX]
  have hrss : 0 < statKernel r s s := by simpa using hr_pos
  have hr11 : 0 < r11 (statKernel r) s s := by simpa using hq_pos
  rw [levelCrossingDensity1_eq_of_r10_eq_zero hr10 hrss hr11]
  simp [neg_div]

private def rotVelIso : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let rotLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun z := WithLp.toLp 2 ![(z 1 - z 0) / √2, (z 1 + z 0) / √2]
      map_add' x y := by
        ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
      map_smul' c x := by
        ext i; fin_cases i <;> simp [PiLp.smul_apply] <;> ring }
  { toLinearEquiv :=
      { toFun := rotLM
        invFun := rotLM
        left_inv z := by
          have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
          ext i; fin_cases i <;> simp [rotLM] <;>
            · field_simp [Real.sqrt_ne_zero'.mpr two_pos]; rw [hs2]; ring
        right_inv z := by
          have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
          ext i; fin_cases i <;> simp [rotLM] <;>
            · field_simp [Real.sqrt_ne_zero'.mpr two_pos]; rw [hs2]; ring
        map_add' := rotLM.map_add
        map_smul' := rotLM.map_smul }
    norm_map' z := by
      have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [LinearEquiv.coe_mk, rotLM, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      field_simp [Real.sqrt_ne_zero'.mpr two_pos]
      rw [hs2]; ring }

private def rotVelEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  let e2 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  e2.trans (rotVelIso.toHomeomorph.toMeasurableEquiv.trans e2.symm)

private lemma rotVelEquiv_apply (z : ℝ × ℝ) :
    rotVelEquiv z = ((z.2 - z.1) / √2, (z.2 + z.1) / √2) := by
  rfl

private lemma measurePreserving_rotVelEquiv :
    MeasurePreserving rotVelEquiv volume volume := by
  let e2 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp2 : MeasurePreserving e2 volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm _)
  have hmp2_inv : MeasurePreserving e2.symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  exact hmp2_inv.comp (rotVelIso.measurePreserving.comp hmp2)

private lemma rotVelEquiv_preimage_quadrant :
    rotVelEquiv ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) = {z : ℝ × ℝ | |z.1| < z.2} := by
  ext ⟨z₁, z₂⟩
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, rotVelEquiv_apply, Set.mem_ofPred_eq,
    div_pos_iff_of_pos_right hs2, abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma pdf_kacCovQuad_statKernel_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {s t : ℝ} (hst : s ≠ t) (u y₁ y₂ : ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad (statKernel r) s t)
        (WithLp.toLp 2 (Sum.elim ![u, u] ![y₁, y₂])) =
      (Real.exp (-corrDelta r (t - s) * u ^ 2) / (2 * Real.pi ^ 2 * √(r 0 ^ 2 - r (t - s) ^ 2))) *
        √(corrAlpha r (t - s) * corrBeta r (t - s)) *
        Real.exp (-corrAlpha r (t - s) * ((y₂ - y₁) / √2 - corrGamma r u (t - s)) ^ 2 -
          corrBeta r (t - s) * ((y₂ + y₁) / √2) ^ 2) := by
  set τ : ℝ := t - s
  have hτ : τ ≠ 0 := sub_ne_zero.mpr hst.symm
  have hQ : kacCovQuad (statKernel r) s t = covMatQ r τ := by
    simpa [τ] using kacCovQuad_statKernel_eq r s (t - s)
  obtain ⟨_, _, hα, hβ⟩ :=
    positivity_of_correlation_term hX hr_smooth hr_pos hr_lt hr_tendsto hτ
  have hr_abs : |r τ| < r 0 := hr_lt τ hτ
  have hr2_pos : 0 < r 0 ^ 2 - r τ ^ 2 := by nlinarith [abs_lt.mp hr_abs]
  have hdet_eq := det_covMatQ_eq_div_alpha_beta hX hr_smooth hr_pos hr_lt hr_tendsto hτ
  have hdet_pos : 0 < (covMatQ r τ).det := by rw [hdet_eq]; positivity
  have hdet_rpow : (covMatQ r τ).det ^ (-(1 : ℝ) / 2) =
      2 * √(corrAlpha r τ * corrBeta r τ) / √(r 0 ^ 2 - r τ ^ 2) := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hdet_pos.le,
      ← Real.sqrt_eq_rpow, hdet_eq, Real.sqrt_div hr2_pos.le,
      show 4 * corrAlpha r τ * corrBeta r τ = 4 * (corrAlpha r τ * corrBeta r τ) by ring,
      Real.sqrt_mul zero_le_four (corrAlpha r τ * corrBeta r τ),
      show √4 = 2 from by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    field_simp [Real.sqrt_ne_zero'.mpr (mul_pos hα hβ), Real.sqrt_ne_zero'.mpr hr2_pos]
  have hpi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) / 2) =
      (4 * Real.pi ^ 2)⁻¹ := by
    have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
    rw [hcard, show -((4 : ℕ) : ℝ) / 2 = (-2 : ℤ) by norm_num, Real.rpow_intCast,
      zpow_neg, zpow_two]
    ring
  have hquad : -⟪WithLp.toLp 2 (Sum.elim ![u, u] ![y₁, y₂]),
      (covMatQ r τ)⁻¹.toEuclideanLin (WithLp.toLp 2 (Sum.elim ![u, u] ![y₁, y₂]))⟫ / 2 =
      -corrDelta r τ * u ^ 2 - corrAlpha r τ * ((y₂ - y₁) / √2 - corrGamma r u τ) ^ 2 -
        corrBeta r τ * ((y₂ + y₁) / √2) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, WithLp.ofLp_toLp, dotProduct_comm,
      show -(Sum.elim ![u, u] ![y₁, y₂] ⬝ᵥ
          ((covMatQ r τ)⁻¹ *ᵥ Sum.elim ![u, u] ![y₁, y₂])) / 2 =
        -(1 / 2 : ℝ) * (Sum.elim ![u, u] ![y₁, y₂] ⬝ᵥ
          ((covMatQ r τ)⁻¹ *ᵥ Sum.elim ![u, u] ![y₁, y₂])) by ring]
    exact covMatQ_quadForm_complete_square hX hr_smooth hr_pos hr_lt hr_tendsto hτ u y₁ y₂
  rw [hQ, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, hpi, hdet_rpow, hquad,
    show -corrDelta r τ * u ^ 2 - corrAlpha r τ * ((y₂ - y₁) / √2 - corrGamma r u τ) ^ 2 -
        corrBeta r τ * ((y₂ + y₁) / √2) ^ 2 =
      (-corrDelta r τ * u ^ 2) + (-corrAlpha r τ * ((y₂ - y₁) / √2 - corrGamma r u τ) ^ 2 -
        corrBeta r τ * ((y₂ + y₁) / √2) ^ 2) by ring,
    Real.exp_add]
  ring

private lemma upcrossingDensity2_statKernel_eq_integral_prod
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {s t : ℝ} (hst : s ≠ t) (u : ℝ) :
    upcrossingDensity2 (statKernel r) u s t =
      (Real.exp (-corrDelta r (t - s) * u ^ 2) / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r (t - s) ^ 2))) *
        √(corrAlpha r (t - s) * corrBeta r (t - s)) *
        ∫ z in {z : ℝ × ℝ | |z.1| < z.2},
          (z.2 ^ 2 - z.1 ^ 2) *
            Real.exp (-corrAlpha r (t - s) * (z.1 - corrGamma r u (t - s)) ^ 2 -
              corrBeta r (t - s) * z.2 ^ 2) := by
  rw [upcrossingDensity2_def, ite_eq_right_iff.mpr fun h ↦ absurd h hst]
  let F : ℝ × ℝ → ℝ := fun y ↦
    y.1 * y.2 * TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad (statKernel r) s t)
      (WithLp.toLp 2 (Sum.elim ![u, u] ![y.1, y.2]))
  rw [show (∫ y in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), F y) =
      ∫ z in {z : ℝ × ℝ | |z.1| < z.2}, F (rotVelEquiv z) by
    rw [← rotVelEquiv_preimage_quadrant]
    exact (measurePreserving_rotVelEquiv.setIntegral_preimage_emb
      rotVelEquiv.measurableEmbedding F (Set.Ioi 0 ×ˢ Set.Ioi 0)).symm]
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [← integral_const_mul]
  refine setIntegral_congr_fun
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_snd).measurableSet fun z _ ↦ ?_
  dsimp only [F]
  rw [rotVelEquiv_apply, pdf_kacCovQuad_statKernel_eq hX hr_smooth hr_pos hr_lt hr_tendsto hst]
  have hy12 : ((z.2 - z.1) / √2) * ((z.2 + z.1) / √2) = (z.2 ^ 2 - z.1 ^ 2) / 2 := by
    field_simp [Real.sqrt_ne_zero'.mpr two_pos]; rw [hs2]; ring
  have hz1 : ((z.2 + z.1) / √2 - (z.2 - z.1) / √2) / √2 = z.1 := by
    field_simp [Real.sqrt_ne_zero'.mpr two_pos]; rw [hs2]; ring
  have hz2 : ((z.2 + z.1) / √2 + (z.2 - z.1) / √2) / √2 = z.2 := by
    field_simp [Real.sqrt_ne_zero'.mpr two_pos]; rw [hs2]; ring
  rw [hy12, hz1, hz2]
  ring

private lemma levelCrossingDensity2_statKernel_eq_integral_prod
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {s t : ℝ} (hst : s ≠ t) (u : ℝ) :
    levelCrossingDensity2 (statKernel r) u s t =
      (Real.exp (-corrDelta r (t - s) * u ^ 2) / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r (t - s) ^ 2))) *
        √(corrAlpha r (t - s) * corrBeta r (t - s)) *
        ∫ z : ℝ × ℝ,
          |z.2 ^ 2 - z.1 ^ 2| *
            Real.exp (-corrAlpha r (t - s) * (z.1 - corrGamma r u (t - s)) ^ 2 -
              corrBeta r (t - s) * z.2 ^ 2) := by
  rw [levelCrossingDensity2_def, ite_eq_right_iff.mpr fun h ↦ absurd h hst]
  let F : ℝ × ℝ → ℝ := fun y ↦
    |y.1 * y.2| * TauCeti.Probability.multivariateGaussianPDFReal 0 (kacCovQuad (statKernel r) s t)
      (WithLp.toLp 2 (Sum.elim ![u, u] ![y.1, y.2]))
  rw [show (∫ y : ℝ × ℝ, F y) = ∫ z : ℝ × ℝ, F (rotVelEquiv z) from
    (measurePreserving_rotVelEquiv.integral_comp' F).symm]
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [F]
  rw [rotVelEquiv_apply, pdf_kacCovQuad_statKernel_eq hX hr_smooth hr_pos hr_lt hr_tendsto hst]
  have hy12 : |((z.2 - z.1) / √2) * ((z.2 + z.1) / √2)| = |z.2 ^ 2 - z.1 ^ 2| / 2 := by
    rw [show ((z.2 - z.1) / √2) * ((z.2 + z.1) / √2) = (z.2 ^ 2 - z.1 ^ 2) / 2 by
      field_simp [Real.sqrt_ne_zero'.mpr two_pos]; rw [hs2]; ring,
      abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hz1 : ((z.2 + z.1) / √2 - (z.2 - z.1) / √2) / √2 = z.1 := by
    field_simp [Real.sqrt_ne_zero'.mpr two_pos]; rw [hs2]; ring
  have hz2 : ((z.2 + z.1) / √2 + (z.2 - z.1) / √2) / √2 = z.2 := by
    field_simp [Real.sqrt_ne_zero'.mpr two_pos]; rw [hs2]; ring
  rw [hy12, hz1, hz2]
  ring

/-- Closed-form expression for `upcrossingDensity2 (statKernel r) u s t` off the diagonal
`s ≠ t`. -/
theorem upcrossingDensity2_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {s t : ℝ} (hst : s ≠ t) (u : ℝ) :
    upcrossingDensity2 (statKernel r) u s t =
      (Real.exp (-corrDelta r (t - s) * u ^ 2) / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r (t - s) ^ 2))) *
        ((Real.exp (-corrAlpha r (t - s) * corrGamma r u (t - s) ^ 2) /
            (2 * √(corrAlpha r (t - s) * corrBeta r (t - s)))) *
          (1 + √Real.pi * corrGamma r u (t - s) * √(corrAlpha r (t - s) + corrBeta r (t - s)) *
            Real.exp (corrAlpha r (t - s) ^ 2 * corrGamma r u (t - s) ^ 2 /
              (corrAlpha r (t - s) + corrBeta r (t - s))) *
            TauCeti.Real.erf (corrAlpha r (t - s) * corrGamma r u (t - s) /
              √(corrAlpha r (t - s) + corrBeta r (t - s)))) +
          Real.pi * ((corrAlpha r (t - s) - corrBeta r (t - s) -
              2 * corrAlpha r (t - s) * corrBeta r (t - s) * corrGamma r u (t - s) ^ 2) /
              (corrAlpha r (t - s) * corrBeta r (t - s))) *
            Real.owensT (corrGamma r u (t - s) * √(2 * corrAlpha r (t - s) * corrBeta r (t - s) /
                (corrAlpha r (t - s) + corrBeta r (t - s))))
              √(corrAlpha r (t - s) / corrBeta r (t - s))) := by
  have hτ : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
  obtain ⟨_, _, hα, hβ⟩ :=
    positivity_of_correlation_term hX hr_smooth hr_pos hr_lt hr_tendsto hτ
  rw [upcrossingDensity2_statKernel_eq_integral_prod hX hr_smooth hr_pos hr_lt hr_tendsto hst u,
    integral_main_prod hα hβ (corrGamma r u (t - s))]
  have hprod : 0 < corrAlpha r (t - s) * corrBeta r (t - s) := mul_pos hα hβ
  have hsprod : 0 < √(corrAlpha r (t - s) * corrBeta r (t - s)) := Real.sqrt_pos.mpr hprod
  have hpow32 : (corrAlpha r (t - s) * corrBeta r (t - s)) ^ (3 / 2 : ℝ) =
      (corrAlpha r (t - s) * corrBeta r (t - s)) * √(corrAlpha r (t - s) * corrBeta r (t - s)) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hprod, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hpow32]
  field_simp [hα.ne', hβ.ne', hsprod.ne']
  ring_nf
  rw [Real.sq_sqrt hprod.le]
  ring

/-- Closed-form expression for `levelCrossingDensity2 (statKernel r) u s t` off the diagonal
`s ≠ t`. -/
theorem levelCrossingDensity2_eq (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {s t : ℝ} (hst : s ≠ t) (u : ℝ) :
    levelCrossingDensity2 (statKernel r) u s t =
      (Real.exp (-corrDelta r (t - s) * u ^ 2) / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r (t - s) ^ 2))) *
        ((2 * Real.exp (-corrAlpha r (t - s) * corrGamma r u (t - s) ^ 2) /
            √(corrAlpha r (t - s) * corrBeta r (t - s))) *
          (1 + √Real.pi * corrGamma r u (t - s) * √(corrAlpha r (t - s) + corrBeta r (t - s)) *
            Real.exp (corrAlpha r (t - s) ^ 2 * corrGamma r u (t - s) ^ 2 /
              (corrAlpha r (t - s) + corrBeta r (t - s))) *
            TauCeti.Real.erf (corrAlpha r (t - s) * corrGamma r u (t - s) /
              √(corrAlpha r (t - s) + corrBeta r (t - s)))) +
          4 * Real.pi * ((corrAlpha r (t - s) - corrBeta r (t - s) -
              2 * corrAlpha r (t - s) * corrBeta r (t - s) * corrGamma r u (t - s) ^ 2) /
              (corrAlpha r (t - s) * corrBeta r (t - s))) *
            (Real.owensT (corrGamma r u (t - s) * √(2 * corrAlpha r (t - s) * corrBeta r (t - s) /
                (corrAlpha r (t - s) + corrBeta r (t - s))))
              √(corrAlpha r (t - s) / corrBeta r (t - s)) - 1 / 8)) := by
  have hτ : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
  obtain ⟨_, _, hα, hβ⟩ :=
    positivity_of_correlation_term hX hr_smooth hr_pos hr_lt hr_tendsto hτ
  rw [levelCrossingDensity2_statKernel_eq_integral_prod hX hr_smooth hr_pos hr_lt hr_tendsto hst u,
    integral_crossing_prod hα hβ (corrGamma r u (t - s))]
  have hprod : 0 < corrAlpha r (t - s) * corrBeta r (t - s) := mul_pos hα hβ
  have hsprod : 0 < √(corrAlpha r (t - s) * corrBeta r (t - s)) := Real.sqrt_pos.mpr hprod
  have hpow32 : (corrAlpha r (t - s) * corrBeta r (t - s)) ^ (3 / 2 : ℝ) =
      (corrAlpha r (t - s) * corrBeta r (t - s)) * √(corrAlpha r (t - s) * corrBeta r (t - s)) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hprod, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hpow32]
  field_simp [hα.ne', hβ.ne', hsprod.ne']
  ring_nf
  rw [Real.sq_sqrt hprod.le]
  ring

/-- Exact bridge identity `upcrossingDensity2 - upcrossingDensity1² = integrandUpcrossing`
for `s ≠ t`. -/
theorem upcrossingDensity2_sub_prod_eq_integrandUpcrossing
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {s t : ℝ} (hst : s ≠ t) (u : ℝ) :
    upcrossingDensity2 (statKernel r) u s t -
        upcrossingDensity1 (statKernel r) u s * upcrossingDensity1 (statKernel r) u t =
      integrandUpcrossing r u (t - s) := by
  have hq : 0 < -deriv^[2] r 0 := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  rw [upcrossingDensity2_eq hX hr_smooth hr_pos hr_lt hr_tendsto hst u,
    upcrossingDensity1_statKernel_eq hX hr_pos hq u s,
    upcrossingDensity1_statKernel_eq hX hr_pos hq u t, integrandUpcrossing_def]
  have hsq : √((-deriv^[2] r 0) / r 0) * √((-deriv^[2] r 0) / r 0) = (-deriv^[2] r 0) / r 0 :=
    Real.mul_self_sqrt (div_pos hq hr_pos).le
  have hexp : Real.exp (-u ^ 2 / (2 * r 0)) * Real.exp (-u ^ 2 / (2 * r 0)) =
      Real.exp (-u ^ 2 / r 0) := by
    rw [← Real.exp_add]; congr 1; field_simp [hr_pos.ne']; ring
  congr 1
  calc ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) *
        ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)))
      = ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹) *
          (√((-deriv^[2] r 0) / r 0) * √((-deriv^[2] r 0) / r 0)) *
          (Real.exp (-u ^ 2 / (2 * r 0)) * Real.exp (-u ^ 2 / (2 * r 0))) := by ring
    _ = (1 / (4 * Real.pi ^ 2)) * ((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / r 0) := by
        rw [hsq, hexp]; ring

/-- Additive form of `upcrossingDensity2_sub_prod_eq_integrandUpcrossing`. -/
theorem upcrossingDensity2_eq_integrandUpcrossing_add_prod
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {s t : ℝ} (hst : s ≠ t) (u : ℝ) :
    upcrossingDensity2 (statKernel r) u s t =
      integrandUpcrossing r u (t - s) +
        upcrossingDensity1 (statKernel r) u s * upcrossingDensity1 (statKernel r) u t := by
  linarith [upcrossingDensity2_sub_prod_eq_integrandUpcrossing hX hr_smooth hr_pos hr_lt
    hr_tendsto hst u]

/-- Exact bridge identity `levelCrossingDensity2 - levelCrossingDensity1² = integrandCrossing`
for `s ≠ t`. -/
theorem levelCrossingDensity2_sub_prod_eq_integrandCrossing
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {s t : ℝ} (hst : s ≠ t) (u : ℝ) :
    levelCrossingDensity2 (statKernel r) u s t -
        levelCrossingDensity1 (statKernel r) u s * levelCrossingDensity1 (statKernel r) u t =
      integrandCrossing r u (t - s) := by
  have hq : 0 < -deriv^[2] r 0 := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  rw [levelCrossingDensity2_eq hX hr_smooth hr_pos hr_lt hr_tendsto hst u,
    levelCrossingDensity1_statKernel_eq hX hr_pos hq u s,
    levelCrossingDensity1_statKernel_eq hX hr_pos hq u t, integrandCrossing_def]
  have hsq : √((-deriv^[2] r 0) / r 0) * √((-deriv^[2] r 0) / r 0) = (-deriv^[2] r 0) / r 0 :=
    Real.mul_self_sqrt (div_pos hq hr_pos).le
  have hexp : Real.exp (-u ^ 2 / (2 * r 0)) * Real.exp (-u ^ 2 / (2 * r 0)) =
      Real.exp (-u ^ 2 / r 0) := by
    rw [← Real.exp_add]; congr 1; field_simp [hr_pos.ne']; ring
  congr 1
  calc (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) *
        (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)))
      = (Real.pi⁻¹ * Real.pi⁻¹) *
          (√((-deriv^[2] r 0) / r 0) * √((-deriv^[2] r 0) / r 0)) *
          (Real.exp (-u ^ 2 / (2 * r 0)) * Real.exp (-u ^ 2 / (2 * r 0))) := by ring
    _ = (1 / Real.pi ^ 2) * ((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / r 0) := by
        rw [hsq, hexp]; ring

/-- Additive form of `levelCrossingDensity2_sub_prod_eq_integrandCrossing`. -/
theorem levelCrossingDensity2_eq_integrandCrossing_add_prod
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {s t : ℝ} (hst : s ≠ t) (u : ℝ) :
    levelCrossingDensity2 (statKernel r) u s t =
      integrandCrossing r u (t - s) +
        levelCrossingDensity1 (statKernel r) u s * levelCrossingDensity1 (statKernel r) u t := by
  linarith [levelCrossingDensity2_sub_prod_eq_integrandCrossing hX hr_smooth hr_pos hr_lt
    hr_tendsto hst u]

/-- Lag-symmetry of `upcrossingDensity2`: `upcrossingDensity2 (statKernel r) u s t` depends only
on `|t - s|`. -/
theorem upcrossingDensity2_statKernel_symm_diff
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    (u s t : ℝ) :
    upcrossingDensity2 (statKernel r) u s t = upcrossingDensity2 (statKernel r) u 0 |t - s| := by
  by_cases hst : s = t
  · subst hst; simp
  have h0 : (0 : ℝ) ≠ |t - s| := (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hst))).ne
  have h1 := upcrossingDensity2_eq_integrandUpcrossing_add_prod
    hX hr_smooth hr_pos hr_lt hr_tendsto hst u
  have h2 := upcrossingDensity2_eq_integrandUpcrossing_add_prod
    hX hr_smooth hr_pos hr_lt hr_tendsto h0 u
  have hq : 0 < -deriv^[2] r 0 := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  rw [h1, h2, sub_zero, upcrossingDensity1_statKernel_eq hX hr_pos hq u s,
    upcrossingDensity1_statKernel_eq hX hr_pos hq u t,
    upcrossingDensity1_statKernel_eq hX hr_pos hq u 0,
    upcrossingDensity1_statKernel_eq hX hr_pos hq u |t - s|]
  rcases le_total 0 (t - s) with hnn | hnp
  · rw [abs_of_nonneg hnn]
  · rw [abs_of_nonpos hnp, integrandUpcrossing_neg_lag hX u (t - s)]

/-- Lag-symmetry of `levelCrossingDensity2`: `levelCrossingDensity2 (statKernel r) u s t` depends
only on `|t - s|`. -/
theorem levelCrossingDensity2_statKernel_symm_diff
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    (u s t : ℝ) :
    levelCrossingDensity2 (statKernel r) u s t =
      levelCrossingDensity2 (statKernel r) u 0 |t - s| := by
  by_cases hst : s = t
  · subst hst; simp
  have h0 : (0 : ℝ) ≠ |t - s| := (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hst))).ne
  have h1 := levelCrossingDensity2_eq_integrandCrossing_add_prod
    hX hr_smooth hr_pos hr_lt hr_tendsto hst u
  have h2 := levelCrossingDensity2_eq_integrandCrossing_add_prod
    hX hr_smooth hr_pos hr_lt hr_tendsto h0 u
  have hq : 0 < -deriv^[2] r 0 := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  rw [h1, h2, sub_zero, levelCrossingDensity1_statKernel_eq hX hr_pos hq u s,
    levelCrossingDensity1_statKernel_eq hX hr_pos hq u t,
    levelCrossingDensity1_statKernel_eq hX hr_pos hq u 0,
    levelCrossingDensity1_statKernel_eq hX hr_pos hq u |t - s|]
  rcases le_total 0 (t - s) with hnn | hnp
  · rw [abs_of_nonneg hnn]
  · rw [abs_of_nonpos hnp, integrandCrossing_neg_lag hX u (t - s)]

end RotatedBridge

/-! ### 3. Geman Local Integrability -/

section GemanLocal

private lemma eq_of_hasDerivAt_eq {f g f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (f' x) x) (h0 : f 0 = g 0)
    (x : ℝ) : f x = g x := by
  have hd : ∀ t, HasDerivAt (f - g) 0 t := fun t ↦ by
    simpa only [sub_self] using (hf t).sub (hg t)
  have hc := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) x 0
  simp only [Pi.sub_apply] at hc
  linarith

private lemma contDiff_r_props_var {r : ℝ → ℝ} (hr_smooth : ContDiff ℝ 2 r) :
    Differentiable ℝ r ∧ Differentiable ℝ (deriv r) ∧ Continuous (deriv^[2] r) := by
  have hdr_cd : ContDiff ℝ 1 (deriv r) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) r from hr_smooth)).2.2
  refine ⟨hr_smooth.differentiable (by norm_num), hdr_cd.differentiable one_ne_zero, ?_⟩
  simpa [iteratedDeriv_eq_iterate] using hr_smooth.continuous_iteratedDeriv' 2

/-- Any interval `(0, L]` inherits the local Geman integrability condition from
`IsGemanIntegrable r T₀` (`0 < T₀`). -/
theorem isGemanIntegrable_mono_pos {r : ℝ → ℝ} (hr_smooth : ContDiff ℝ 2 r)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) {L : ℝ} :
    IsGemanIntegrable r L := by
  rw [isGemanIntegrable_iff] at hgeman ⊢
  rcases le_or_gt L T₀ with hle | hlt
  · exact hgeman.mono_set (Set.Ioc_subset_Ioc_right hle)
  · obtain ⟨_, _, hd2r_cont⟩ := contDiff_r_props_var hr_smooth
    have hcont : ContinuousOn (fun t : ℝ ↦ (deriv^[2] r t - deriv^[2] r 0) / t)
        (Set.Icc T₀ L) :=
      ((hd2r_cont.sub continuous_const).continuousOn).div continuousOn_id
        fun t ht ↦ (lt_of_lt_of_le hT₀ ht.1).ne'
    have hint_tail : IntegrableOn (fun t : ℝ ↦ (deriv^[2] r t - deriv^[2] r 0) / t)
        (Set.Ioc T₀ L) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← Set.Ioc_union_Ioc_eq_Ioc hT₀.le hlt.le]
    exact hgeman.union hint_tail

private lemma integrableOn_K_div_cube {ε : ℝ → ℝ} (hε_cont : Continuous ε)
    (hε_nn : ∀ t, 0 ≤ ε t) {L : ℝ}
    (hε_div : IntegrableOn (fun t : ℝ ↦ ε t / t) (Set.Ioc 0 L) volume) :
    IntegrableOn (fun t : ℝ ↦ (∫ v in (0 : ℝ)..t, v * ε v) / t ^ 3) (Set.Ioc 0 L) volume := by
  let K : ℝ → ℝ := fun t ↦ ∫ v in (0 : ℝ)..t, v * ε v
  have hK_cont : Continuous K :=
    continuous_iff_continuousAt.mpr fun t ↦
      (intervalIntegral.integral_hasDerivAt_right
        ((continuous_id.mul hε_cont).intervalIntegrable 0 t)
        ((continuous_id.mul hε_cont).stronglyMeasurableAtFilter _ _)
        (continuous_id.mul hε_cont).continuousAt).continuousAt
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ K t / t ^ 3) (volume.restrict (Set.Ioc 0 L)) :=
    ((hK_cont.continuousOn (s := Set.Ioc 0 L)).div (continuous_pow 3).continuousOn
      fun t ht ↦ pow_ne_zero 3 ht.1.ne').aestronglyMeasurable measurableSet_Ioc
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let μL : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) L)
  let F : ℝ → ℝ → ℝ≥0∞ := fun t v ↦
    if v ≤ t then ENNReal.ofReal (v * ε v) * ENNReal.ofReal (t⁻¹ ^ 3) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    exact (ENNReal.continuous_ofReal.measurable.comp
        (continuous_snd.mul (hε_cont.comp continuous_snd)).measurable).mul
      (ENNReal.continuous_ofReal.measurable.comp
        (measurable_fst.inv.pow_const 3))
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μL) (ν := μL) hF_meas.aemeasurable
  have hlhs : (∫⁻ t, (∫⁻ v, F t v ∂μL) ∂μL) =
      ∫⁻ t in Set.Ioc 0 L, ‖K t / t ^ 3‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hK_nn : 0 ≤ K t := intervalIntegral.integral_nonneg ht.1.le
      fun v hv ↦ mul_nonneg hv.1 (hε_nn v)
    have hpt : (fun v ↦ F t v) = (Set.Iic t).indicator
        (fun v ↦ ENNReal.ofReal (v * ε v) * ENNReal.ofReal (t⁻¹ ^ 3)) := by
      ext v; by_cases hv : v ≤ t <;> simp [F, hv]
    rw [hpt, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      show Set.Iic t ∩ Set.Ioc (0 : ℝ) L = Set.Ioc 0 t from by
        ext v; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨hvt, hv0, _⟩ ↦ ⟨hv0, hvt⟩, fun ⟨hv0, hvt⟩ ↦ ⟨hvt, hv0, hvt.trans ht.2⟩⟩,
      lintegral_mul_const _ (by fun_prop : Measurable fun v : ℝ ↦ ENNReal.ofReal (v * ε v)),
      ← ofReal_integral_eq_lintegral_ofReal
        ((Continuous.continuousOn
            (by fun_prop : Continuous fun v : ℝ ↦ v * ε v)).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ mul_nonneg hv.1.le (hε_nn v)),
      ← intervalIntegral.integral_of_le ht.1.le,
      ← ENNReal.ofReal_mul hK_nn,
      Real.eNorm_eq_ofReal (div_nonneg hK_nn (pow_nonneg ht.1.le 3)),
      show K t / t ^ 3 = K t * t⁻¹ ^ 3 by rw [div_eq_mul_inv, inv_pow]]
  have hrhs_le : (∫⁻ v, (∫⁻ t, F t v ∂μL) ∂μL) ≤
      ∫⁻ v in Set.Ioc 0 L, ENNReal.ofReal ((1 / 2 : ℝ) * (ε v / v)) := by
    refine setLIntegral_mono' measurableSet_Ioc fun v hv ↦ ?_
    have hpt : (fun t ↦ F t v) = (Set.Ici v).indicator
        (fun t ↦ ENNReal.ofReal (v * ε v) * ENNReal.ofReal (t⁻¹ ^ 3)) := by
      ext t; by_cases hvt : v ≤ t <;> simp [F, hvt]
    rw [hpt, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      show Set.Ici v ∩ Set.Ioc (0 : ℝ) L = Set.Icc v L from by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun ⟨hvt, _, htL⟩ ↦ ⟨hvt, htL⟩, fun ⟨hvt, htL⟩ ↦ ⟨hvt, hv.1.trans_le hvt, htL⟩⟩,
      lintegral_const_mul _ (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t⁻¹ ^ 3)),
      ← restrict_Ioc_eq_restrict_Icc]
    have hint_t : IntegrableOn (fun t : ℝ ↦ t⁻¹ ^ 3) (Set.Ioc v L) volume := by
      have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ ^ 3) (Set.Icc v L) := fun t ht ↦
        ((continuousAt_id.inv₀ (hv.1.trans_le ht.1).ne').pow 3).continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hftc : ∫ t in v..L, t⁻¹ ^ 3 =
        (-(1 / 2 : ℝ) * L⁻¹ ^ 2) - (-(1 / 2 : ℝ) * v⁻¹ ^ 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -(1 / 2 : ℝ) * t⁻¹ ^ 2) (fun t ht ↦ ?_)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv.2).mpr hint_t)
      have ht_pos : 0 < t := hv.1.trans_le (Set.uIcc_of_le hv.2 ▸ ht).1
      have hd1 := ((hasDerivAt_inv ht_pos.ne').pow 2).const_mul (-(1 / 2 : ℝ))
      refine hd1.congr_deriv ?_
      field_simp [ht_pos.ne']
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_div]
      rw [mul_assoc, mul_inv_cancel₀ ht_pos.ne', mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          pow_nonneg (inv_nonneg.mpr (hv.1.trans_le ht.1.le).le) 3),
      ← intervalIntegral.integral_of_le hv.2, hftc,
      ← ENNReal.ofReal_mul (mul_nonneg hv.1.le (hε_nn v))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : (-(1 / 2 : ℝ) * L⁻¹ ^ 2) - (-(1 / 2 : ℝ) * v⁻¹ ^ 2) ≤ (1 / 2 : ℝ) * v⁻¹ ^ 2 := by
      have : 0 ≤ L⁻¹ ^ 2 := sq_nonneg _
      linarith
    calc (v * ε v) * ((-(1 / 2 : ℝ) * L⁻¹ ^ 2) - (-(1 / 2 : ℝ) * v⁻¹ ^ 2))
        ≤ (v * ε v) * ((1 / 2 : ℝ) * v⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hv.1.le (hε_nn v))
      _ = (1 / 2 : ℝ) * (ε v / v) := by
          field_simp [hv.1.ne']
  have hfin : (∫⁻ v in Set.Ioc 0 L, ENNReal.ofReal ((1 / 2 : ℝ) * (ε v / v))) < ⊤ := by
    have hint2 : IntegrableOn (fun v : ℝ ↦ (1 / 2 : ℝ) * (ε v / v)) (Set.Ioc 0 L) volume :=
      hε_div.const_mul (1 / 2)
    have hf := hint2.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hf
    have hle : (∫⁻ v in Set.Ioc 0 L, ENNReal.ofReal ((1 / 2 : ℝ) * (ε v / v))) ≤
        ∫⁻ v in Set.Ioc 0 L, ‖(1 / 2 : ℝ) * (ε v / v)‖ₑ := by
      refine setLIntegral_mono' measurableSet_Ioc fun v hv ↦ ?_
      rw [Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (div_nonneg (hε_nn v) hv.1.le))]
    exact lt_of_le_of_lt hle hf
  rw [← hlhs, hswap]
  exact lt_of_le_of_lt hrhs_le hfin

private lemma levelCrossingDensity2_Ioc_bound_of_geman
    {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (u : ℝ) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun t : ℝ ↦ levelCrossingDensity2 (statKernel r) u 0 t)
      (Set.Ioc 0 L) volume := by
  obtain ⟨hr_diff, hdr_diff, hd2r_cont⟩ := contDiff_r_props_var hr_smooth
  have hq0 : 0 < -deriv^[2] r 0 := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  set q₀ : ℝ := -deriv^[2] r 0
  let ε : ℝ → ℝ := fun s ↦ deriv^[2] r s - deriv^[2] r 0
  have hε_cont : Continuous ε := hd2r_cont.sub continuous_const
  have hε_nn : ∀ s, 0 ≤ ε s := sub_deriv2_r_zero_nonneg hX hr_smooth
  have hε_le : ∀ s, ε s ≤ 2 * q₀ := fun s ↦ by
    have h : deriv^[2] r s ≤ q₀ := (abs_le.mp (abs_deriv2_r_le hX hr_smooth s)).2
    have hq0_eq : -deriv^[2] r 0 = q₀ := rfl
    change deriv^[2] r s - deriv^[2] r 0 ≤ 2 * q₀
    linarith
  let I₀ : ℝ → ℝ := fun t ↦ ∫ v in (0 : ℝ)..t, ε v
  let J : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, I₀ s
  let K : ℝ → ℝ := fun t ↦ ∫ v in (0 : ℝ)..t, v * ε v
  have hdI₀ : ∀ t, HasDerivAt I₀ (ε t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hε_cont.intervalIntegrable 0 t)
      (hε_cont.stronglyMeasurableAtFilter _ _) hε_cont.continuousAt
  have hI₀_cont : Continuous I₀ := continuous_iff_continuousAt.mpr fun t ↦ (hdI₀ t).continuousAt
  have hdJ : ∀ t, HasDerivAt J (I₀ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hI₀_cont.intervalIntegrable 0 t)
      (hI₀_cont.stronglyMeasurableAtFilter _ _) hI₀_cont.continuousAt
  have hdK : ∀ t, HasDerivAt K (t * ε t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right ((continuous_id.mul hε_cont).intervalIntegrable 0 t)
      ((continuous_id.mul hε_cont).stronglyMeasurableAtFilter _ _)
      (continuous_id.mul hε_cont).continuousAt
  have hdr_eq : ∀ t, deriv r t = -q₀ * t + I₀ t := fun t ↦
    eq_of_hasDerivAt_eq (fun x ↦ (hdr_diff x).hasDerivAt)
      (fun x ↦ by
        convert (((hasDerivAt_id' x).const_mul (-q₀)).add (hdI₀ x)) using 1
        dsimp [ε, q₀]; ring)
      (by simp [I₀, deriv_r_zero hX]) t
  have hr_sub_eq : ∀ t, r 0 - r t = (1 / 2 : ℝ) * q₀ * t ^ 2 - J t := fun t ↦
    eq_of_hasDerivAt_eq (f' := fun x ↦ q₀ * x - I₀ x)
      (fun x ↦ ((hasDerivAt_const x (r 0)).sub (hr_diff x).hasDerivAt).congr_deriv
        (by rw [zero_sub, hdr_eq x]; ring))
      (fun x ↦ by
        convert ((((hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * q₀)).sub (hdJ x))) using 1
        ring)
      (by simp [J]) t
  have htI₀_sub_J : ∀ t, t * I₀ t - J t = K t := fun t ↦
    eq_of_hasDerivAt_eq
      (fun x ↦ (((hasDerivAt_id' x).mul (hdI₀ x)).sub (hdJ x)).congr_deriv (by ring))
      hdK (by simp [J, K]) t
  have hJ_le : ∀ {t : ℝ}, 0 ≤ t → J t ≤ q₀ * t ^ 2 := fun {t} ht ↦ by
    have hI₀_le : ∀ {s : ℝ}, 0 ≤ s → I₀ s ≤ 2 * q₀ * s := fun {s} hs ↦ by
      calc I₀ s = ∫ v in (0 : ℝ)..s, ε v := rfl
        _ ≤ ∫ v in (0 : ℝ)..s, (2 * q₀) := intervalIntegral.integral_mono_on hs
            (hε_cont.intervalIntegrable 0 s) (continuous_const.intervalIntegrable 0 s)
            fun v _ ↦ hε_le v
        _ = 2 * q₀ * s := by simp [sub_zero]; ring
    calc J t = ∫ s in (0 : ℝ)..t, I₀ s := rfl
      _ ≤ ∫ s in (0 : ℝ)..t, (2 * q₀ * s) := intervalIntegral.integral_mono_on ht
          (hI₀_cont.intervalIntegrable 0 t)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 t)
          fun s hs ↦ hI₀_le hs.1
      _ = q₀ * t ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          ring
  -- Positive lower bound on `r 0 + r t` on `[0, L]`
  have hsum_pos : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 < r 0 + r t := fun t _ ↦ by
    rcases eq_or_ne t 0 with rfl | ht0
    · linarith
    · linarith [(abs_lt.mp (hr_lt t ht0)).1]
  obtain ⟨tPos, htPos, hminPos⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hL.le⟩
    ((continuous_const.add hr_smooth.continuous).continuousOn)
  set cPos : ℝ := r 0 + r tPos
  have hcPos : 0 < cPos := hsum_pos tPos htPos
  -- Quadratic lower bound `c * t ^ 2 ≤ r 0 - r t` on `[0, L]`
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hd2r_cont.continuousAt (q₀ / 2)
    (half_pos hq0)
  let δ' : ℝ := min (δ / 2) L
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) hL
  have hquad_near : ∀ t ∈ Set.Icc (0 : ℝ) δ', (q₀ / 4) * t ^ 2 ≤ r 0 - r t := fun t ht ↦ by
    have hI₀_near : ∀ s ∈ Set.Icc (0 : ℝ) t, I₀ s ≤ (q₀ / 2) * s := fun s hs ↦ by
      calc I₀ s = ∫ v in (0 : ℝ)..s, ε v := rfl
        _ ≤ ∫ v in (0 : ℝ)..s, (q₀ / 2) := intervalIntegral.integral_mono_on hs.1
            (hε_cont.intervalIntegrable 0 s) (continuous_const.intervalIntegrable 0 s)
            fun v hv ↦ by
              have hv_dist : dist v 0 < δ := by
                rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
                exact (hv.2.trans hs.2).trans_lt (ht.2.trans_lt
                  ((min_le_left _ _).trans_lt (half_lt_self hδ_pos)))
              have hlt := hδ hv_dist
              rw [Real.dist_eq] at hlt
              exact (abs_lt.mp hlt).2.le
        _ = (q₀ / 2) * s := by simp [sub_zero]; ring
    have hJ_near : J t ≤ (q₀ / 4) * t ^ 2 := by
      calc J t = ∫ s in (0 : ℝ)..t, I₀ s := rfl
        _ ≤ ∫ s in (0 : ℝ)..t, ((q₀ / 2) * s) := intervalIntegral.integral_mono_on ht.1
            (hI₀_cont.intervalIntegrable 0 t)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 t)
            fun s hs ↦ hI₀_near s hs
        _ = (q₀ / 4) * t ^ 2 := by
            rw [intervalIntegral.integral_const_mul, integral_id]; ring
    rw [hr_sub_eq t]; linarith
  obtain ⟨tNeg, htNeg, hminNeg⟩ := isCompact_Icc.exists_isMinOn ⟨δ', le_rfl, min_le_right _ _⟩
    ((continuous_const.sub hr_smooth.continuous).continuousOn)
  set mNeg : ℝ := r 0 - r tNeg
  have hmNeg : 0 < mNeg := by
    have htNeg_ne : tNeg ≠ 0 := (lt_of_lt_of_le hδ'_pos htNeg.1).ne'
    linarith [(abs_lt.mp (hr_lt tNeg htNeg_ne)).2]
  set c : ℝ := min (q₀ / 4) (mNeg / L ^ 2)
  have hc_pos : 0 < c := lt_min (by positivity) (div_pos hmNeg (sq_pos_of_pos hL))
  have hquad_lo : ∀ t ∈ Set.Icc (0 : ℝ) L, c * t ^ 2 ≤ r 0 - r t := fun t ht ↦ by
    rcases le_or_gt t δ' with hle | hgt
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg t)).trans
        (hquad_near t ⟨ht.1, hle⟩)
    · have ht_le : t ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
      calc c * t ^ 2 ≤ (mNeg / L ^ 2) * t ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg t)
        _ ≤ (mNeg / L ^ 2) * L ^ 2 := mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ = mNeg := div_mul_cancel₀ mNeg (pow_ne_zero 2 hL.ne')
        _ ≤ r 0 - r t := hminNeg ⟨hgt.le, ht.2⟩
  set c₁ : ℝ := √(c * cPos)
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (mul_pos hc_pos hcPos)
  have hsqrt_lo : ∀ t ∈ Set.Ioc (0 : ℝ) L, c₁ * t ≤ √(r 0 ^ 2 - r t ^ 2) := fun t ht ↦ by
    have h1 : c * t ^ 2 ≤ r 0 - r t := hquad_lo t ⟨ht.1.le, ht.2⟩
    have h2 : cPos ≤ r 0 + r t := hminPos ⟨ht.1.le, ht.2⟩
    have hmul : c * cPos * t ^ 2 ≤ r 0 ^ 2 - r t ^ 2 := by
      have hr_diff_nn : 0 ≤ r 0 - r t := (mul_nonneg hc_pos.le (sq_nonneg t)).trans h1
      calc c * cPos * t ^ 2 = (c * t ^ 2) * cPos := by ring
        _ ≤ (r 0 - r t) * (r 0 + r t) := mul_le_mul h1 h2 hcPos.le hr_diff_nn
        _ = r 0 ^ 2 - r t ^ 2 := by ring
    calc c₁ * t = √(c * cPos * t ^ 2) := by
          rw [Real.sqrt_mul (mul_pos hc_pos hcPos).le, Real.sqrt_sq ht.1.le]
      _ ≤ √(r 0 ^ 2 - r t ^ 2) := Real.sqrt_le_sqrt hmul
  -- MVT bound on `deriv r t` on `[0, L]`
  have hderiv_le : ∀ {t : ℝ}, 0 ≤ t → |deriv r t| ≤ q₀ * t := fun {t} ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [deriv_r_zero hX]
    · have hmv := exists_hasDerivAt_eq_slope (deriv r) (deriv^[2] r) ht_pos
        hdr_diff.continuous.continuousOn (fun x _ ↦ (hdr_diff x).hasDerivAt)
      obtain ⟨ξ, _, hξ⟩ := hmv
      rw [deriv_r_zero hX, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hξ
      have habs : |deriv^[2] r ξ| ≤ q₀ := abs_deriv2_r_le hX hr_smooth ξ
      calc |deriv r t| = |deriv^[2] r ξ * t| := by rw [← hξ]
        _ = |deriv^[2] r ξ| * t := by rw [abs_mul, abs_of_pos ht_pos]
        _ ≤ q₀ * t := mul_le_mul_of_nonneg_right habs ht
  -- Pointwise bound on `levelCrossingDensity2 (statKernel r) u 0 t` for `t ∈ Ioc 0 L`
  have hgemL : IntegrableOn (fun t : ℝ ↦ ε t / t) (Set.Ioc 0 L) volume :=
    (isGemanIntegrable_iff r L).mp (isGemanIntegrable_mono_pos hr_smooth hT₀ hgeman)
  have hK_int : IntegrableOn (fun t : ℝ ↦ K t / t ^ 3) (Set.Ioc 0 L) volume :=
    integrableOn_K_div_cube hε_cont hε_nn hgemL
  have hlin_int : IntegrableOn (fun t : ℝ ↦ t) (Set.Ioc 0 L) volume :=
    continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  let C_dom : ℝ := (2 / Real.pi ^ 2)
  let dom : ℝ → ℝ := fun t ↦
    C_dom * ((2 / c₁) * (ε t / t) + (4 * q₀ / (c * c₁)) * (K t / t ^ 3) +
      (2 * q₀ / (c * c₁)) * (ε t / t) + (2 * q₀ ^ 2 * u ^ 2 / (cPos ^ 2 * c₁)) * t)
  have hdom_int : IntegrableOn dom (Set.Ioc 0 L) volume :=
    ((((hgemL.const_mul (2 / c₁)).add (hK_int.const_mul (4 * q₀ / (c * c₁)))).add
      (hgemL.const_mul (2 * q₀ / (c * c₁)))).add
      (hlin_int.const_mul (2 * q₀ ^ 2 * u ^ 2 / (cPos ^ 2 * c₁)))).const_mul C_dom
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ levelCrossingDensity2 (statKernel r) u 0 t)
      (volume.restrict (Set.Ioc 0 L)) := by
    have hcont_off := continuousOn_offDiag_levelCrossingDensity2 (a := 0) (b := L) (u := u)
      isOpen_univ (Set.subset_univ _) (statKernel_symm hX)
      (contDiff_statKernel hr_smooth).contDiffOn
      (fun a _ b _ hab ↦ by
        have hτ : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        rw [show b = a + (b - a) by ring, kacCovQuad_statKernel_eq]
        exact posDef_covMatQ hX hr_smooth hr_pos hr_lt hr_tendsto hτ)
    have hcont_slice : ContinuousOn (fun t : ℝ ↦ levelCrossingDensity2 (statKernel r) u 0 t)
        (Set.Ioc 0 L) :=
      hcont_off.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨⟨⟨le_rfl, hL.le⟩, ⟨ht.1.le, ht.2⟩⟩, ht.1.ne⟩
    exact hcont_slice.aestronglyMeasurable measurableSet_Ioc
  refine hdom_int.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  have h0t : (0 : ℝ) ≠ t := ht.1.ne
  obtain ⟨hden1, hden2, hα, hβ⟩ :=
    positivity_of_correlation_term_of_pos hX hr_smooth hr_pos hr_lt hr_tendsto ht.1
  have hsum_t : cPos ≤ r t + r 0 := by rw [add_comm]; exact hminPos ⟨ht.1.le, ht.2⟩
  have hr2_pos : 0 < r 0 ^ 2 - r t ^ 2 := by
    nlinarith [abs_lt.mp (hr_lt t ht.1.ne')]
  have hexp_le : Real.exp (-corrDelta r t * u ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff, corrDelta_def]
    have hδ_pos : 0 < 1 / (r t + r 0) := one_div_pos.mpr (lt_of_lt_of_le hcPos hsum_t)
    nlinarith [sq_nonneg u]
  have hcross_le : levelCrossingDensity2 (statKernel r) u 0 t ≤
      C_dom * ((1 / corrAlpha r t + 1 / corrBeta r t + corrGamma r u t ^ 2) /
        √(r 0 ^ 2 - r t ^ 2)) := by
    rw [levelCrossingDensity2_statKernel_eq_integral_prod hX hr_smooth hr_pos hr_lt hr_tendsto
      h0t u, sub_zero, mul_assoc, Measure.volume_eq_prod,
      integral_prod _ (integrable_prod_abs_sq_sub_sq_mul_exp hα hβ (corrGamma r u t))]
    have hint_bd := sqrt_mul_integral_crossing_le hα hβ (corrGamma r u t)
    have hden_pos : 0 < 4 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2) := by positivity
    have hpre : Real.exp (-corrDelta r t * u ^ 2) / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2)) ≤
        1 / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2)) :=
      div_le_div_of_nonneg_right hexp_le hden_pos.le
    have hnn_int : 0 ≤ √(corrAlpha r t * corrBeta r t) * ∫ x : ℝ, ∫ y : ℝ, |y ^ 2 - x ^ 2| *
        Real.exp (-corrAlpha r t * (x - corrGamma r u t) ^ 2 - corrBeta r t * y ^ 2) := by
      have hi1 : 0 ≤ ∫ p : ℝ × ℝ, |p.2 ^ 2 - p.1 ^ 2| *
          Real.exp (-corrAlpha r t * (p.1 - corrGamma r u t) ^ 2 - corrBeta r t * p.2 ^ 2) :=
        integral_nonneg fun p ↦ by positivity
      rw [Measure.volume_eq_prod,
        integral_prod _ (integrable_prod_abs_sq_sub_sq_mul_exp hα hβ (corrGamma r u t))] at hi1
      exact mul_nonneg (Real.sqrt_nonneg _) hi1
    calc (Real.exp (-corrDelta r t * u ^ 2) / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2))) *
          (√(corrAlpha r t * corrBeta r t) * ∫ x : ℝ, ∫ y : ℝ, |y ^ 2 - x ^ 2| *
            Real.exp (-corrAlpha r t * (x - corrGamma r u t) ^ 2 - corrBeta r t * y ^ 2))
        ≤ (1 / (4 * Real.pi ^ 2 * √(r 0 ^ 2 - r t ^ 2))) *
            (8 * (1 / corrAlpha r t + 1 / corrBeta r t + corrGamma r u t ^ 2)) :=
          mul_le_mul hpre hint_bd hnn_int (by positivity)
      _ = C_dom * ((1 / corrAlpha r t + 1 / corrBeta r t + corrGamma r u t ^ 2) /
            √(r 0 ^ 2 - r t ^ 2)) := by dsimp [C_dom]; ring
  have hsq_lo : c₁ * t ≤ √(r 0 ^ 2 - r t ^ 2) := hsqrt_lo t ht
  have hsqrt_pos : 0 < √(r 0 ^ 2 - r t ^ 2) := Real.sqrt_pos.mpr hr2_pos
  have hinv_alpha : 1 / corrAlpha r t ≤ 2 * ε t := by
    have hsum_pos_t : 0 < r t + r 0 := lt_of_lt_of_le hcPos hsum_t
    have hnum_eq : -((deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0)) =
        ε t * (r t + r 0) - (deriv r t) ^ 2 := by dsimp [ε]; ring
    have h1a : 1 / corrAlpha r t =
        2 * (ε t * (r t + r 0) - (deriv r t) ^ 2) / (r t + r 0) := by
      rw [corrAlpha_def, one_div_div]
      field_simp [hsum_pos_t.ne']
      linarith [hnum_eq]
    rw [h1a, div_le_iff₀ hsum_pos_t]
    nlinarith [sq_nonneg (deriv r t)]
  have hinv_beta : 1 / corrBeta r t ≤
      (4 * q₀ / (c * t ^ 2)) * K t + (2 * q₀ / c) * ε t := by
    have hdiff_pos_t : 0 < r 0 - r t := by linarith [(abs_lt.mp (hr_lt t ht.1.ne')).2]
    have hN : -((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0)) ≤
        2 * q₀ * K t + q₀ * t ^ 2 * ε t := by
      have halg : -((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0)) =
          2 * q₀ * (t * I₀ t - J t) - (1 / 2 : ℝ) * q₀ * t ^ 2 * ε t +
            ε t * J t - I₀ t ^ 2 := by
        rw [hdr_eq t, show -deriv^[2] r t + (-deriv^[2] r 0) = 2 * q₀ - ε t by
            dsimp [ε, q₀]; ring,
          show r t - r 0 = -(r 0 - r t) by ring, hr_sub_eq t]
        ring
      rw [halg, htI₀_sub_J t]
      have h1 : ε t * J t ≤ ε t * (q₀ * t ^ 2) :=
        mul_le_mul_of_nonneg_left (hJ_le ht.1.le) (hε_nn t)
      have h2 : 0 ≤ (1 / 2 : ℝ) * q₀ * t ^ 2 * ε t := by
        exact mul_nonneg (by positivity) (hε_nn t)
      have h3 : 0 ≤ I₀ t ^ 2 := sq_nonneg _
      linarith
    have h1b : 1 / corrBeta r t =
        2 * (-((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0))) /
          (r 0 - r t) := by
      rw [corrBeta_def, one_div_div]; field_simp [hdiff_pos_t.ne']
    have hquad_t : c * t ^ 2 ≤ r 0 - r t := hquad_lo t ⟨ht.1.le, ht.2⟩
    have hN_nn : 0 ≤ -((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0)) := by
      linarith
    have hK_nn : 0 ≤ K t := intervalIntegral.integral_nonneg ht.1.le
      fun v hv ↦ mul_nonneg hv.1 (hε_nn v)
    have hnum_nn : 0 ≤ 2 * (2 * q₀ * K t + q₀ * t ^ 2 * ε t) :=
      mul_nonneg zero_le_two (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hq0.le) hK_nn)
        (mul_nonneg (mul_nonneg hq0.le (sq_nonneg t)) (hε_nn t)))
    calc 1 / corrBeta r t
        = 2 * (-((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0))) /
            (r 0 - r t) := h1b
      _ ≤ 2 * (2 * q₀ * K t + q₀ * t ^ 2 * ε t) / (r 0 - r t) :=
          div_le_div_of_nonneg_right (by linarith) hdiff_pos_t.le
      _ ≤ 2 * (2 * q₀ * K t + q₀ * t ^ 2 * ε t) / (c * t ^ 2) :=
          div_le_div_of_nonneg_left hnum_nn (mul_pos hc_pos (sq_pos_of_pos ht.1)) hquad_t
      _ = (4 * q₀ / (c * t ^ 2)) * K t + (2 * q₀ / c) * ε t := by
          field_simp [hc_pos.ne', ht.1.ne']; ring
  have hgamma_le : corrGamma r u t ^ 2 ≤ (2 * q₀ ^ 2 * u ^ 2 / cPos ^ 2) * t ^ 2 := by
    rw [corrGamma_def, mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    have hdp := hderiv_le ht.1.le
    have hdp_sq : (deriv r t) ^ 2 ≤ q₀ ^ 2 * t ^ 2 := by
      rw [← sq_abs (deriv r t)]; nlinarith [abs_nonneg (deriv r t)]
    have hden_sq : cPos ^ 2 ≤ (r t + r 0) ^ 2 := by
      nlinarith [hsum_t, hcPos]
    calc 2 * (deriv r t) ^ 2 / (r t + r 0) ^ 2 * u ^ 2
        ≤ 2 * (q₀ ^ 2 * t ^ 2) / cPos ^ 2 * u ^ 2 := by
          refine mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) (by linarith)
            (sq_pos_of_pos hcPos) hden_sq) (sq_nonneg u)
      _ = (2 * q₀ ^ 2 * u ^ 2 / cPos ^ 2) * t ^ 2 := by ring
  have hsum_bd : (1 / corrAlpha r t + 1 / corrBeta r t + corrGamma r u t ^ 2) /
      √(r 0 ^ 2 - r t ^ 2) ≤
      (2 / c₁) * (ε t / t) + (4 * q₀ / (c * c₁)) * (K t / t ^ 3) +
        (2 * q₀ / (c * c₁)) * (ε t / t) + (2 * q₀ ^ 2 * u ^ 2 / (cPos ^ 2 * c₁)) * t := by
    have hnum_nn : 0 ≤ 1 / corrAlpha r t + 1 / corrBeta r t + corrGamma r u t ^ 2 := by positivity
    calc (1 / corrAlpha r t + 1 / corrBeta r t + corrGamma r u t ^ 2) / √(r 0 ^ 2 - r t ^ 2)
        ≤ (2 * ε t + ((4 * q₀ / (c * t ^ 2)) * K t + (2 * q₀ / c) * ε t) +
            (2 * q₀ ^ 2 * u ^ 2 / cPos ^ 2) * t ^ 2) / (c₁ * t) :=
          div_le_div₀ (by linarith) (by linarith) (mul_pos hc₁_pos ht.1) hsq_lo
      _ = (2 / c₁) * (ε t / t) + (4 * q₀ / (c * c₁)) * (K t / t ^ 3) +
            (2 * q₀ / (c * c₁)) * (ε t / t) + (2 * q₀ ^ 2 * u ^ 2 / (cPos ^ 2 * c₁)) * t := by
          field_simp [hc_pos.ne', hc₁_pos.ne', hcPos.ne', ht.1.ne']; ring
  rw [Real.norm_of_nonneg (levelCrossingDensity2_nonneg (statKernel r) u 0 t)]
  exact hcross_le.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))

/-- Local `L¹(0, L)` integrability of `t ↦ levelCrossingDensity2 (statKernel r) u 0 t` for any
`L > 0` under Geman's condition. -/
theorem integrableOn_Ioc_levelCrossingDensity2_of_geman
    {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (u : ℝ) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun t : ℝ ↦ levelCrossingDensity2 (statKernel r) u 0 t)
      (Set.Ioc 0 L) volume :=
  levelCrossingDensity2_Ioc_bound_of_geman hX hr_smooth hr_pos hr_lt hr_tendsto hT₀ hgeman u hL

/-- Local `L¹(0, L)` integrability of `t ↦ upcrossingDensity2 (statKernel r) u 0 t` for any
`L > 0` under Geman's condition. -/
theorem integrableOn_Ioc_upcrossingDensity2_of_geman
    {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (u : ℝ) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun t : ℝ ↦ upcrossingDensity2 (statKernel r) u 0 t)
      (Set.Ioc 0 L) volume := by
  have hint := integrableOn_Ioc_levelCrossingDensity2_of_geman hX hr_smooth hr_pos hr_lt hr_tendsto
    hT₀ hgeman u hL
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ upcrossingDensity2 (statKernel r) u 0 t)
      (volume.restrict (Set.Ioc 0 L)) := by
    have hcont_off := continuousOn_offDiag_upcrossingDensity2 (a := 0) (b := L) (u := u)
      isOpen_univ (Set.subset_univ _) (statKernel_symm hX)
      (contDiff_statKernel hr_smooth).contDiffOn
      (fun a _ b _ hab ↦ by
        have hτ : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        rw [show b = a + (b - a) by ring, kacCovQuad_statKernel_eq]
        exact posDef_covMatQ hX hr_smooth hr_pos hr_lt hr_tendsto hτ)
    have hcont_slice : ContinuousOn (fun t : ℝ ↦ upcrossingDensity2 (statKernel r) u 0 t)
        (Set.Ioc 0 L) :=
      hcont_off.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨⟨⟨le_rfl, hL.le⟩, ⟨ht.1.le, ht.2⟩⟩, ht.1.ne⟩
    exact hcont_slice.aestronglyMeasurable measurableSet_Ioc
  refine hint.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg (upcrossingDensity2_nonneg (statKernel r) u 0 t)]
  refine upcrossingDensity2_le_levelCrossingDensity2 (Or.inl ?_)
  rw [show t = 0 + t by ring, kacCovQuad_statKernel_eq]
  exact posDef_covMatQ hX hr_smooth hr_pos hr_lt hr_tendsto ht.1.ne'

/-- Local `L¹(0, L)` integrability of `integrandCrossing r u` for any `L > 0` under Geman's
condition. -/
theorem integrableOn_Ioc_integrandCrossing_of_geman
    {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (u : ℝ) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (integrandCrossing r u) (Set.Ioc 0 L) volume := by
  have hint := integrableOn_Ioc_levelCrossingDensity2_of_geman hX hr_smooth hr_pos hr_lt hr_tendsto
    hT₀ hgeman u hL
  have hq : 0 < -deriv^[2] r 0 := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  let c : ℝ := (Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) ^ 2
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioc 0 L) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine (hint.sub hc_int).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  have h0t : (0 : ℝ) ≠ t := ht.1.ne
  have hid := levelCrossingDensity2_sub_prod_eq_integrandCrossing hX hr_smooth hr_pos hr_lt
    hr_tendsto h0t u
  rw [sub_zero] at hid
  change levelCrossingDensity2 (statKernel r) u 0 t - c = integrandCrossing r u t
  rw [← hid, levelCrossingDensity1_statKernel_eq hX hr_pos hq u 0,
    levelCrossingDensity1_statKernel_eq hX hr_pos hq u t, ← sq]

/-- Local `L¹(0, L)` integrability of `integrandUpcrossing r u` for any `L > 0` under Geman's
condition. -/
theorem integrableOn_Ioc_integrandUpcrossing_of_geman
    {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀) (u : ℝ) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (integrandUpcrossing r u) (Set.Ioc 0 L) volume := by
  have hint := integrableOn_Ioc_upcrossingDensity2_of_geman hX hr_smooth hr_pos hr_lt hr_tendsto
    hT₀ hgeman u hL
  have hq : 0 < -deriv^[2] r 0 := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  let c : ℝ :=
    ((2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0))) ^ 2
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioc 0 L) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine (hint.sub hc_int).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  have h0t : (0 : ℝ) ≠ t := ht.1.ne
  have hid := upcrossingDensity2_sub_prod_eq_integrandUpcrossing hX hr_smooth hr_pos hr_lt
    hr_tendsto h0t u
  rw [sub_zero] at hid
  change upcrossingDensity2 (statKernel r) u 0 t - c = integrandUpcrossing r u t
  rw [← hid, upcrossingDensity1_statKernel_eq hX hr_pos hq u 0,
    upcrossingDensity1_statKernel_eq hX hr_pos hq u t, ← sq]

/-- **Geman local integrability for total crossings**: under `IsGemanIntegrable r T₀`,
`(s, t) ↦ levelCrossingDensity2 (statKernel r) u s t` is integrable on `[a, b] ×ˢ [a, b]` for
all `a ≤ b` and `u : ℝ`. -/
theorem integrableOn_levelCrossingDensity2_of_geman
    {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    IntegrableOn (Function.uncurry (levelCrossingDensity2 (statKernel r) u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume := by
  have hmeas : AEStronglyMeasurable (Function.uncurry (levelCrossingDensity2 (statKernel r) u))
      (volume.restrict (Set.Icc a b ×ˢ Set.Icc a b)) :=
    aestronglyMeasurable_levelCrossingDensity2_Icc isOpen_univ (Set.subset_univ _)
      (statKernel_symm hX) (contDiff_statKernel hr_smooth).contDiffOn
      (fun s _ t _ hst ↦ by
        have hτ : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
        rw [show t = s + (t - s) by ring, kacCovQuad_statKernel_eq]
        exact posDef_covMatQ hX hr_smooth hr_pos hr_lt hr_tendsto hτ)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hzero : (volume : Measure (ℝ × ℝ)) (Set.Icc a a ×ˢ Set.Icc a a) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Set.Icc_self, Real.volume_singleton, mul_zero]
    exact IntegrableOn.of_measure_zero hzero
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hint_ioc := integrableOn_Ioc_levelCrossingDensity2_of_geman hX hr_smooth hr_pos hr_lt
    hr_tendsto hT₀ hgeman u hba
  let g : ℝ → ℝ := fun τ ↦ levelCrossingDensity2 (statKernel r) u 0 τ
  have hg_cont_ioc : ContinuousOn g (Set.Ioc 0 (b - a)) := by
    have hcont_off := continuousOn_offDiag_levelCrossingDensity2 (a := 0) (b := b - a) (u := u)
      isOpen_univ (Set.subset_univ _) (statKernel_symm hX)
      (contDiff_statKernel hr_smooth).contDiffOn
      (fun s _ t _ hst ↦ by
        have hτ : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
        rw [show t = s + (t - s) by ring, kacCovQuad_statKernel_eq]
        exact posDef_covMatQ hX hr_smooth hr_pos hr_lt hr_tendsto hτ)
    exact hcont_off.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨⟨⟨le_rfl, hba.le⟩, ⟨hτ.1.le, hτ.2⟩⟩, hτ.1.ne⟩
  let g₀ : ℝ → ℝ := (Set.Ioc 0 (b - a)).indicator
    (Function.extend Subtype.val ((Set.Ioc 0 (b - a)).domRestrict g) (fun _ ↦ 0))
  have hg₀_meas : Measurable g₀ := by
    have hg_meas_sub : Measurable ((Set.Ioc 0 (b - a)).domRestrict g) :=
      (continuousOn_iff_continuous_domRestrict.mp hg_cont_ioc).measurable
    exact ((MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable_extend
      hg_meas_sub measurable_const).indicator measurableSet_Ioc
  have hg₀_eq : ∀ {τ : ℝ}, τ ∈ Set.Ioc 0 (b - a) → g₀ τ = g τ := fun {τ} hτ ↦ by
    simp only [g₀, Set.indicator_of_mem hτ]
    exact Subtype.val_injective.extend_apply ((Set.Ioc 0 (b - a)).domRestrict g) (fun _ ↦ 0)
      ⟨τ, hτ⟩
  let F₀ : ℝ → ℝ≥0∞ := fun τ ↦ ENNReal.ofReal (g₀ τ)
  have hF₀_meas : Measurable F₀ := ENNReal.continuous_ofReal.measurable.comp hg₀_meas
  have hF₁_meas : Measurable (fun p : ℝ × ℝ ↦ F₀ (p.2 - p.1)) :=
    hF₀_meas.comp (measurable_snd.sub measurable_fst)
  have hF₂_meas : Measurable (fun p : ℝ × ℝ ↦ F₀ (p.1 - p.2)) :=
    hF₀_meas.comp (measurable_fst.sub measurable_snd)
  have hF₀_ind : F₀ = (Set.Ioc 0 (b - a)).indicator F₀ := by
    ext τ
    by_cases hτ : τ ∈ Set.Ioc 0 (b - a)
    · simp [Set.indicator_of_mem hτ]
    · simp [Set.indicator_of_notMem hτ, F₀, g₀]
  have hF₀_int : (∫⁻ τ : ℝ, F₀ τ) < ⊤ := by
    have hf := hint_ioc.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hf
    have hle : (∫⁻ τ in Set.Ioc 0 (b - a), F₀ τ) ≤
        ∫⁻ τ in Set.Ioc 0 (b - a), ‖g τ‖ₑ := by
      refine setLIntegral_mono' measurableSet_Ioc fun τ hτ ↦ ?_
      dsimp only [F₀]
      rw [hg₀_eq hτ, Real.eNorm_eq_ofReal (levelCrossingDensity2_nonneg (statKernel r) u 0 τ)]
    rw [hF₀_ind, lintegral_indicator measurableSet_Ioc]
    exact lt_of_le_of_lt hle hf
  have hF₀_prod₁ : (∫⁻ p in Set.Icc a b ×ˢ Set.Icc a b, F₀ (p.2 - p.1)) ≤
      ENNReal.ofReal (b - a) * ∫⁻ τ : ℝ, F₀ τ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ ↦ F₀ (p.2 - p.1)) hF₁_meas.aemeasurable]
    calc ∫⁻ s in Set.Icc a b, ∫⁻ t in Set.Icc a b, F₀ (t - s)
        ≤ ∫⁻ s in Set.Icc a b, ∫⁻ τ : ℝ, F₀ τ := by
          refine setLIntegral_mono' measurableSet_Icc fun s _ ↦ ?_
          calc ∫⁻ t in Set.Icc a b, F₀ (t - s)
              ≤ ∫⁻ t : ℝ, F₀ (t - s) := setLIntegral_le_lintegral _ _
            _ = ∫⁻ τ : ℝ, F₀ τ := MeasureTheory.lintegral_sub_right_eq_self F₀ s
      _ = ENNReal.ofReal (b - a) * ∫⁻ τ : ℝ, F₀ τ := by
          rw [setLIntegral_const, Real.volume_Icc, mul_comm]
  have hF₀_prod₂ : (∫⁻ p in Set.Icc a b ×ˢ Set.Icc a b, F₀ (p.1 - p.2)) ≤
      ENNReal.ofReal (b - a) * ∫⁻ τ : ℝ, F₀ τ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm (fun p : ℝ × ℝ ↦ F₀ (p.1 - p.2)) hF₂_meas.aemeasurable]
    calc ∫⁻ t in Set.Icc a b, ∫⁻ s in Set.Icc a b, F₀ (s - t)
        ≤ ∫⁻ t in Set.Icc a b, ∫⁻ τ : ℝ, F₀ τ := by
          refine setLIntegral_mono' measurableSet_Icc fun t _ ↦ ?_
          calc ∫⁻ s in Set.Icc a b, F₀ (s - t)
              ≤ ∫⁻ s : ℝ, F₀ (s - t) := setLIntegral_le_lintegral _ _
            _ = ∫⁻ τ : ℝ, F₀ τ := MeasureTheory.lintegral_sub_right_eq_self F₀ t
      _ = ENNReal.ofReal (b - a) * ∫⁻ τ : ℝ, F₀ τ := by
          rw [setLIntegral_const, Real.volume_Icc, mul_comm]
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hpt : (∫⁻ p in Set.Icc a b ×ˢ Set.Icc a b,
        ‖Function.uncurry (levelCrossingDensity2 (statKernel r) u) p‖ₑ) ≤
      ∫⁻ p in Set.Icc a b ×ˢ Set.Icc a b, (F₀ (p.2 - p.1) + F₀ (p.1 - p.2)) := by
    refine setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ ?_
    dsimp only [Function.uncurry]
    rw [Real.eNorm_eq_ofReal (levelCrossingDensity2_nonneg (statKernel r) u p.1 p.2)]
    rcases lt_trichotomy p.1 p.2 with hlt12 | heq | hgt12
    · have hτ : p.2 - p.1 ∈ Set.Ioc 0 (b - a) :=
        ⟨sub_pos.mpr hlt12, sub_le_sub hp.2.2 hp.1.1⟩
      rw [levelCrossingDensity2_statKernel_symm_diff hX hr_smooth hr_pos hr_lt hr_tendsto u p.1 p.2,
        abs_of_pos (sub_pos.mpr hlt12)]
      change ENNReal.ofReal (g (p.2 - p.1)) ≤ F₀ (p.2 - p.1) + F₀ (p.1 - p.2)
      rw [← hg₀_eq hτ]
      exact le_self_add
    · rw [heq, levelCrossingDensity2_diag]; simp
    · have hτ : p.1 - p.2 ∈ Set.Ioc 0 (b - a) :=
        ⟨sub_pos.mpr hgt12, sub_le_sub hp.1.2 hp.2.1⟩
      rw [levelCrossingDensity2_statKernel_symm_diff hX hr_smooth hr_pos hr_lt hr_tendsto u p.1 p.2,
        abs_of_neg (sub_neg.mpr hgt12), neg_sub]
      change ENNReal.ofReal (g (p.1 - p.2)) ≤ F₀ (p.2 - p.1) + F₀ (p.1 - p.2)
      rw [← hg₀_eq hτ]
      exact le_add_self
  have hsum_fin : (∫⁻ p in Set.Icc a b ×ˢ Set.Icc a b, (F₀ (p.2 - p.1) + F₀ (p.1 - p.2))) < ⊤ := by
    rw [lintegral_add_left' hF₁_meas.aemeasurable (fun p : ℝ × ℝ ↦ F₀ (p.1 - p.2))]
    exact ENNReal.add_lt_top.mpr
      ⟨lt_of_le_of_lt hF₀_prod₁ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF₀_int),
       lt_of_le_of_lt hF₀_prod₂ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF₀_int)⟩
  exact lt_of_le_of_lt hpt hsum_fin

/-- **Geman local integrability for strict upcrossings**: under `IsGemanIntegrable r T₀`,
`(s, t) ↦ upcrossingDensity2 (statKernel r) u s t` is integrable on `[a, b] ×ˢ [a, b]` for all
`a ≤ b` and `u : ℝ`. -/
theorem integrableOn_upcrossingDensity2_of_geman
    {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}
    (hX : IsStationaryCenteredGaussianProcess X P r) (hr_smooth : ContDiff ℝ 2 r)
    (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hgeman : IsGemanIntegrable r T₀)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    IntegrableOn (Function.uncurry (upcrossingDensity2 (statKernel r) u))
      (Set.Icc a b ×ˢ Set.Icc a b) volume := by
  have hint := integrableOn_levelCrossingDensity2_of_geman hX hr_smooth hr_pos hr_lt hr_tendsto
    hT₀ hgeman hab u
  have hmeas : AEStronglyMeasurable (Function.uncurry (upcrossingDensity2 (statKernel r) u))
      (volume.restrict (Set.Icc a b ×ˢ Set.Icc a b)) :=
    aestronglyMeasurable_upcrossingDensity2_Icc isOpen_univ (Set.subset_univ _)
      (statKernel_symm hX) (contDiff_statKernel hr_smooth).contDiffOn
      (fun s _ t _ hst ↦ by
        have hτ : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
        rw [show t = s + (t - s) by ring, kacCovQuad_statKernel_eq]
        exact posDef_covMatQ hX hr_smooth hr_pos hr_lt hr_tendsto hτ)
  refine hint.mono' hmeas (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc)
    fun p _ ↦ ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_of_nonneg (upcrossingDensity2_nonneg (statKernel r) u p.1 p.2)]
  refine upcrossingDensity2_le_levelCrossingDensity2 ?_
  by_cases hst : p.1 = p.2
  · exact Or.inr hst
  · refine Or.inl ?_
    have hτ : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
    rw [show p.2 = p.1 + (p.2 - p.1) by ring, kacCovQuad_statKernel_eq]
    exact posDef_covMatQ hX hr_smooth hr_pos hr_lt hr_tendsto hτ

end GemanLocal

end Papers.arxiv_2605_25278

end

