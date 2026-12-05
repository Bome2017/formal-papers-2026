module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Venturotti, Georgios Exarchakis,
   "Notes on Fourier-Bessel wavelets", arXiv:2609.26537 (v1), https://arxiv.org/abs/2609.26537.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26537.DiskHarmonics
public import Papers.arxiv_2609_26537.Wavelets

import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Wavelet Normalisations and Stationary-Point Equations

Formalization of Sections 4.3–4.4 of Venturotti and Exarchakis, *"Notes on Fourier-Bessel
wavelets"* (`arXiv:2609.26537v1`), under standard Lean axioms:

1. **$L^2$ Normalisation (`l2NormDenomPosOrder`, `l2NormDenomZeroOrder`, `l2NormConst`)**:
   closed-form evaluation of `∫ x, ‖spatialWavelet m k σ K N x‖ ^ 2` for nonzero and zero angular
   orders via polar disintegration and Weber's exponential integrals, positivity of the $L^2$
   normalisation denominators and constants, and unit $L^2$ norm of
   `spatialWavelet m k σ (zeroMeanConst m k σ) (l2NormConst m k σ)`.
2. **Peak Normalisation and Radial Fourier Response (`unscaledRadialFourierResponse`,
   `radialFourierResponse`, `peakResponseSup`, `peakNormConst`, `unscaledPeakNormConst`)**:
   global `C^∞` smoothness, strict positivity on `(0, ∞)`, Gaussian decay at `∞`, existence of a
   positive global maximizer on `[0, ∞)`, positivity of `peakResponseSup` and `peakNormConst`, and
   scaling relation `peakNormConst m k σ = (2 * π)⁻¹ * unscaledPeakNormConst m k σ`.
3. **Modified Bessel Derivative Identities and Stationary-Point Equations**:
   recurrence-derivative identities `besselI_deriv_eq_sub_div`, `besselI_deriv_eq_add_div`,
   `besselI_deriv_eq_half_add`, and `besselI_zero_deriv`, exact derivatives and stationary-point
   equivalences for `radialFourierResponse`, and attainment of the global peak at a positive
   stationary point.

## Main declarations

* `l2NormDenomPosOrder`, `l2NormDenomZeroOrder`, `l2NormDenom`, `l2NormConst`,
  `integral_norm_sq_spatialWavelet_of_ne_zero`, `integral_norm_sq_spatialWavelet_zero`,
  `l2NormDenomPosOrder_pos`, `l2NormDenomZeroOrder_pos`, `l2NormDenom_pos`, `l2NormConst_pos`,
  `integral_norm_sq_spatialWavelet_l2NormConst`.
* `unscaledRadialFourierResponse`, `radialFourierResponse`, `contDiff_radialFourierResponse`,
  `radialFourierResponse_pos`, `tendsto_radialFourierResponse_atTop`,
  `exists_isMaxOn_abs_radialFourierResponse`, `peakResponseSup`, `peakNormConst`,
  `unscaledPeakNormConst`, `peakResponseSup_pos`, `peakNormConst_pos`,
  `peakNormConst_eq_inv_two_pi_mul_unscaled`.
* `besselI_deriv_eq_sub_div`, `besselI_deriv_eq_add_div`, `besselI_deriv_eq_half_add`,
  `besselI_zero_deriv`, `hasDerivAt_radialFourierResponse_of_ne_zero`,
  `deriv_radialFourierResponse_of_ne_zero_eq_zero_iff`,
  `deriv_radialFourierResponse_of_ne_zero_eq_zero_iff_sub`,
  `hasDerivAt_radialFourierResponse_zero`, `deriv_radialFourierResponse_zero_eq_zero_iff`,
  `exists_stationary_point_radialFourierResponse`.

## Source correspondence

* `fourer-bessel-wavelets.tex` (v1):
  - `\label{prop:l2-positive}`, `\label{eq:l2-positive}`: `l2NormDenomPosOrder`,
    `integral_norm_sq_spatialWavelet_of_ne_zero`, `l2NormDenomPosOrder_pos`.
  - `\label{prop:l2-zero}`, `\label{eq:l2-zero}`: `l2NormDenomZeroOrder`, `l2NormDenom`,
    `l2NormConst`, `integral_norm_sq_spatialWavelet_zero`, `l2NormDenomZeroOrder_pos`,
    `l2NormDenom_pos`, `l2NormConst_pos`, `integral_norm_sq_spatialWavelet_l2NormConst`.
  - `\label{def:peak-normalisation}`, `\label{eq:radial-response-zero}`:
    `unscaledRadialFourierResponse`, `radialFourierResponse`, `contDiff_radialFourierResponse`,
    `radialFourierResponse_pos`, `tendsto_radialFourierResponse_atTop`,
    `exists_isMaxOn_abs_radialFourierResponse`, `peakResponseSup`, `peakNormConst`,
    `unscaledPeakNormConst`, `peakResponseSup_pos`, `peakNormConst_pos`,
    `peakNormConst_eq_inv_two_pi_mul_unscaled`.
  - `\label{eq:modified-bessel-derivative}`: `besselI_deriv_eq_sub_div`,
    `besselI_deriv_eq_add_div`, `besselI_deriv_eq_half_add`, `besselI_zero_deriv`.
  - `\label{eq:peak-condition-positive}`, `\label{eq:qstar-zero}`:
    `hasDerivAt_radialFourierResponse_of_ne_zero`,
    `deriv_radialFourierResponse_of_ne_zero_eq_zero_iff`,
    `deriv_radialFourierResponse_of_ne_zero_eq_zero_iff_sub`,
    `hasDerivAt_radialFourierResponse_zero`, `deriv_radialFourierResponse_zero_eq_zero_iff`,
    `exists_stationary_point_radialFourierResponse`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Pointwise Real Topology

namespace Papers.arxiv_2609_26537

/-! ### Section 1: $L^2$ Normalisation -/

/-- Squared $L^2$ norm denominator for nonzero angular orders `m ≠ 0`:
`\pi \sigma^2 \exp(-\lambda_{m,k}^2 \sigma^2 / 2) I_m(\lambda_{m,k}^2 \sigma^2 / 2)`. -/
def l2NormDenomPosOrder (m : ℤ) (k : ℕ) (σ : ℝ) : ℝ :=
  π * σ ^ 2 * Real.exp (-neumannEigenvalue m k ^ 2 * σ ^ 2 / 2) *
    Real.besselI m (neumannEigenvalue m k ^ 2 * σ ^ 2 / 2)

/-- Unfolding identity for `l2NormDenomPosOrder`. -/
theorem l2NormDenomPosOrder_def (m : ℤ) (k : ℕ) (σ : ℝ) :
    l2NormDenomPosOrder m k σ =
      π * σ ^ 2 * Real.exp (-neumannEigenvalue m k ^ 2 * σ ^ 2 / 2) *
        Real.besselI m (neumannEigenvalue m k ^ 2 * σ ^ 2 / 2) := rfl

/-- Squared $L^2$ norm denominator for the zeroth angular order `m = 0`:
`\pi \sigma^2 (\exp(-\lambda_{0,k}^2 \sigma^2 / 2) I_0(\lambda_{0,k}^2 \sigma^2 / 2)
  - 2 \exp(-3 \sigma^2 \lambda_{0,k}^2 / 4) + \exp(-\sigma^2 \lambda_{0,k}^2))`. -/
def l2NormDenomZeroOrder (k : ℕ) (σ : ℝ) : ℝ :=
  π * σ ^ 2 * (Real.exp (-neumannEigenvalue 0 k ^ 2 * σ ^ 2 / 2) *
    Real.besselI 0 (neumannEigenvalue 0 k ^ 2 * σ ^ 2 / 2) -
    2 * Real.exp (-3 * σ ^ 2 * neumannEigenvalue 0 k ^ 2 / 4) +
    Real.exp (-σ ^ 2 * neumannEigenvalue 0 k ^ 2))

/-- Unfolding identity for `l2NormDenomZeroOrder`. -/
theorem l2NormDenomZeroOrder_def (k : ℕ) (σ : ℝ) :
    l2NormDenomZeroOrder k σ =
      π * σ ^ 2 * (Real.exp (-neumannEigenvalue 0 k ^ 2 * σ ^ 2 / 2) *
        Real.besselI 0 (neumannEigenvalue 0 k ^ 2 * σ ^ 2 / 2) -
        2 * Real.exp (-3 * σ ^ 2 * neumannEigenvalue 0 k ^ 2 / 4) +
        Real.exp (-σ ^ 2 * neumannEigenvalue 0 k ^ 2)) := rfl

/-- Unified squared $L^2$ norm denominator `l2NormDenom m k σ` across all integer orders `m`. -/
def l2NormDenom (m : ℤ) (k : ℕ) (σ : ℝ) : ℝ :=
  if m = 0 then l2NormDenomZeroOrder k σ else l2NormDenomPosOrder m k σ

/-- Unfolding identity for `l2NormDenom`. -/
theorem l2NormDenom_def (m : ℤ) (k : ℕ) (σ : ℝ) :
    l2NormDenom m k σ =
      if m = 0 then l2NormDenomZeroOrder k σ else l2NormDenomPosOrder m k σ := rfl

/-- Value of `l2NormDenom` at `m = 0`. -/
@[simp, grind =]
theorem l2NormDenom_zero (k : ℕ) (σ : ℝ) :
    l2NormDenom 0 k σ = l2NormDenomZeroOrder k σ := by
  simp [l2NormDenom]

/-- Value of `l2NormDenom` for `m ≠ 0`. -/
@[simp, grind =]
theorem l2NormDenom_of_ne_zero {m : ℤ} (hm : m ≠ 0) (k : ℕ) (σ : ℝ) :
    l2NormDenom m k σ = l2NormDenomPosOrder m k σ := by
  simp [l2NormDenom, hm]

/-- The $L^2$ normalisation constant
`N^{(2)}_{m,k} = (\mathrm{l2NormDenom}\, m\, k\, \sigma)^{-1/2}`
for the spatial Fourier–Bessel wavelet. -/
def l2NormConst (m : ℤ) (k : ℕ) (σ : ℝ) : ℝ :=
  (Real.sqrt (l2NormDenom m k σ))⁻¹

/-- Unfolding identity for `l2NormConst`. -/
theorem l2NormConst_def (m : ℤ) (k : ℕ) (σ : ℝ) :
    l2NormConst m k σ = (Real.sqrt (l2NormDenom m k σ))⁻¹ := rfl

/-- Value of `l2NormConst` for `m ≠ 0`. -/
@[simp, grind =]
theorem l2NormConst_of_ne_zero {m : ℤ} (hm : m ≠ 0) (k : ℕ) (σ : ℝ) :
    l2NormConst m k σ = (Real.sqrt (l2NormDenomPosOrder m k σ))⁻¹ := by
  simp [l2NormConst, hm]

/-- Value of `l2NormConst` at `m = 0`. -/
@[simp, grind =]
theorem l2NormConst_zero (k : ℕ) (σ : ℝ) :
    l2NormConst 0 k σ = (Real.sqrt (l2NormDenomZeroOrder k σ))⁻¹ := by
  simp [l2NormConst]

private lemma norm_sq_spatialWavelet_polar (m : ℤ) (k : ℕ) (σ K N : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    ‖spatialWavelet m k σ (K : ℂ) N (MeasureTheory.polarVec2D ρ φ)‖ ^ 2 =
      N ^ 2 * (Real.exp (-ρ ^ 2 / σ ^ 2) *
        (Real.besselJ m (neumannEigenvalue m k * ρ) - K) ^ 2) := by
  rw [MeasureTheory.polarVec2D_def, spatialWavelet_polar m k σ (K : ℂ) N hρ φ]
  have hlam : Real.besselJDerivNatZero m.natAbs (k - 1) = neumannEigenvalue m k := rfl
  rw [hlam]
  set r : ℝ := N * Real.exp (-ρ ^ 2 / (2 * σ ^ 2)) *
    (Real.besselJ m (neumannEigenvalue m k * ρ) - K)
  have hrew : (N : ℂ) * (Real.exp (-ρ ^ 2 / (2 * σ ^ 2)) : ℝ) *
        ((Real.besselJ m (neumannEigenvalue m k * ρ) : ℂ) - (K : ℂ)) *
        Complex.exp (Complex.I * m * φ) =
      (r : ℂ) * Complex.exp ((((m : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [r]
    push_cast
    congr 2
    ring
  rw [hrew, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  dsimp only [r]
  have hexp : Real.exp (-ρ ^ 2 / (2 * σ ^ 2)) ^ 2 = Real.exp (-ρ ^ 2 / σ ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc (N * Real.exp (-ρ ^ 2 / (2 * σ ^ 2)) *
        (Real.besselJ m (neumannEigenvalue m k * ρ) - K)) ^ 2
      = N ^ 2 * (Real.exp (-ρ ^ 2 / (2 * σ ^ 2)) ^ 2 *
          (Real.besselJ m (neumannEigenvalue m k * ρ) - K) ^ 2) := by ring
    _ = N ^ 2 * (Real.exp (-ρ ^ 2 / σ ^ 2) *
          (Real.besselJ m (neumannEigenvalue m k * ρ) - K) ^ 2) := by rw [hexp]

private lemma integrable_norm_sq_spatialWavelet (m : ℤ) (k : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (K : ℂ) (N : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖spatialWavelet m k σ K N x‖ ^ 2) volume := by
  have hmem := memLp_two_spatialWavelet m k hσ K N
  simpa using hmem.integrable_norm_pow two_ne_zero

private lemma integral_norm_sq_spatialWavelet_eq_radial (m : ℤ) (k : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (K N : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖spatialWavelet m k σ (K : ℂ) N x‖ ^ 2 =
      2 * π * N ^ 2 * ∫ ρ in Ioi (0 : ℝ),
        Real.exp (-ρ ^ 2 / σ ^ 2) *
          (Real.besselJ m (neumannEigenvalue m k * ρ) - K) ^ 2 * ρ := by
  rw [MeasureTheory.integral_eq_polar_euclideanFinTwo_zero_two_pi
    (integrable_norm_sq_spatialWavelet m k hσ (K : ℂ) N)]
  have hcongr :
      (∫ ρ in Ioi (0 : ℝ), ρ • ∫ φ in (0 : ℝ)..(2 * π),
        ‖spatialWavelet m k σ (K : ℂ) N (MeasureTheory.polarVec2D ρ φ)‖ ^ 2) =
      ∫ ρ in Ioi (0 : ℝ), (2 * π * N ^ 2) *
        (Real.exp (-ρ ^ 2 / σ ^ 2) *
          (Real.besselJ m (neumannEigenvalue m k * ρ) - K) ^ 2 * ρ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hang : (∫ φ in (0 : ℝ)..(2 * π),
          ‖spatialWavelet m k σ (K : ℂ) N (MeasureTheory.polarVec2D ρ φ)‖ ^ 2) =
        ∫ _ in (0 : ℝ)..(2 * π), N ^ 2 * (Real.exp (-ρ ^ 2 / σ ^ 2) *
          (Real.besselJ m (neumannEigenvalue m k * ρ) - K) ^ 2) :=
      intervalIntegral.integral_congr fun φ _ ↦ norm_sq_spatialWavelet_polar m k σ K N hρ φ
    rw [hang, intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul]
    ring
  rw [hcongr, integral_const_mul]

private lemma integrableOn_exp_neg_div_sq_mul_radius {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun ρ : ℝ ↦ Real.exp (-ρ ^ 2 / σ ^ 2) * ρ) (Ioi 0) volume := by
  have ha : 0 < (σ ^ 2)⁻¹ := by positivity
  have h := _root_.integrableOn_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 1)
  refine h.congr_fun (fun ρ _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_one]
  ring_nf

private lemma integral_exp_neg_div_sq_mul_radius {σ : ℝ} (hσ : 0 < σ) :
    ∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ ^ 2 / σ ^ 2) * ρ = σ ^ 2 / 2 := by
  let F : ℝ → ℝ := fun ρ ↦ -(σ ^ 2 / 2) * Real.exp (-ρ ^ 2 / σ ^ 2)
  have hderiv : ∀ ρ ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-ρ ^ 2 / σ ^ 2) * ρ) ρ := fun ρ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / σ ^ 2) (-2 * ρ / σ ^ 2) ρ := by
      refine ((hasDerivAt_pow 2 ρ).neg.div_const (σ ^ 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    have h2 : HasDerivAt F (Real.exp (-ρ ^ 2 / σ ^ 2) * ρ) ρ := by
      refine (h1.exp.const_mul (-(σ ^ 2 / 2))).congr_deriv ?_
      field_simp [hσ.ne']
    exact h2
  have htend : Tendsto F atTop (𝓝 0) := by
    have hdiv : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 / σ ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (sq_pos_of_pos hσ)
    have hneg : Tendsto (fun ρ : ℝ ↦ -ρ ^ 2 / σ ^ 2) atTop atBot := by
      have heq : (fun ρ : ℝ ↦ -ρ ^ 2 / σ ^ 2) = fun ρ : ℝ ↦ -(ρ ^ 2 / σ ^ 2) := by
        ext ρ; ring
      rw [heq]
      exact tendsto_neg_atTop_atBot.comp hdiv
    simpa [F] using (Real.tendsto_exp_atBot.comp hneg).const_mul (-(σ ^ 2 / 2))
  have hcont : ContinuousWithinAt F (Ici 0) 0 :=
    (by fun_prop : Continuous F).continuousWithinAt
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun ρ hρ ↦ hderiv ρ (Ioi_subset_Ici_self hρ))
    (integrableOn_exp_neg_div_sq_mul_radius hσ) htend
  have hF0 : F 0 = -(σ ^ 2 / 2) := by simp [F]
  rw [hint, hF0, zero_sub, neg_neg]

private lemma besselI_int_pos (m : ℤ) {x : ℝ} (hx : 0 < x) : 0 < Real.besselI m x := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · have hn : (-1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (-1 : ℤ) < (n : ℤ))
    exact Real.besselI_pos hn hx
  · have hn : (-1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (-1 : ℤ) < (n : ℤ))
    rw [Int.cast_neg, Real.besselI_neg_int (n : ℤ) x]
    exact Real.besselI_pos hn hx

private lemma continuous_besselJ_zero_mul (lam : ℝ) :
    Continuous fun ρ : ℝ ↦ Real.besselJ 0 (lam * ρ) := by
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp]
  exact (Real.continuous_besselJ_int 0).comp (continuous_const.mul continuous_id)

/-- Closed-form $L^2$ norm identity for nonzero angular orders `m ≠ 0`:
`\int_{\mathbb{R}^2} \|\psi_{m,k}(x)\|^2\, \mathrm{d}x =
N^2 \cdot \mathrm{l2NormDenomPosOrder}\, m\, k\, \sigma`. -/
theorem integral_norm_sq_spatialWavelet_of_ne_zero {m : ℤ} (hm : m ≠ 0) (k : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (N : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖spatialWavelet m k σ 0 N x‖ ^ 2 =
      N ^ 2 * l2NormDenomPosOrder m k σ := by
  rw [← Complex.ofReal_zero, ← zeroMeanConst_of_ne_zero hm k σ,
    integral_norm_sq_spatialWavelet_eq_radial m k hσ (zeroMeanConst m k σ) N,
    zeroMeanConst_of_ne_zero hm k σ]
  set lam : ℝ := neumannEigenvalue m k
  have hlam : 0 ≤ lam := (Real.besselJDerivNatZero_pos m.natAbs (k - 1)).le
  have ht : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hw := weber_second_integral m ht hlam hlam
  have hlhs :
      (∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ ^ 2 / σ ^ 2) *
        (Real.besselJ m (lam * ρ) - 0) ^ 2 * ρ) =
      ∫ ρ in Ioi (0 : ℝ), Real.exp (-(σ⁻¹) ^ 2 * ρ ^ 2) *
        Real.besselJ m (lam * ρ) * Real.besselJ m (lam * ρ) * ρ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
    rw [sub_zero, show -ρ ^ 2 / σ ^ 2 = -(σ⁻¹) ^ 2 * ρ ^ 2 by ring]
    ring
  have h1 : (2 * (σ⁻¹) ^ 2)⁻¹ = σ ^ 2 / 2 := by field_simp [hσ.ne']
  have h2 : -(lam ^ 2 + lam ^ 2) / (4 * (σ⁻¹) ^ 2) = -lam ^ 2 * σ ^ 2 / 2 := by
    field_simp [hσ.ne']
    ring
  have h3 : lam * lam / (2 * (σ⁻¹) ^ 2) = lam ^ 2 * σ ^ 2 / 2 := by
    field_simp [hσ.ne']
  rw [hlhs, hw, h1, h2, h3, l2NormDenomPosOrder_def]
  ring

/-- Closed-form $L^2$ norm identity for zeroth angular order `m = 0`:
`\int_{\mathbb{R}^2} \|\psi_{0,k}(x)\|^2\, \mathrm{d}x =
N^2 \cdot \mathrm{l2NormDenomZeroOrder}\, k\, \sigma`. -/
theorem integral_norm_sq_spatialWavelet_zero (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (N : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      ‖spatialWavelet 0 k σ (zeroMeanConst 0 k σ) N x‖ ^ 2 =
        N ^ 2 * l2NormDenomZeroOrder k σ := by
  rw [integral_norm_sq_spatialWavelet_eq_radial 0 k hσ (zeroMeanConst 0 k σ) N]
  set lam : ℝ := neumannEigenvalue 0 k
  set K : ℝ := zeroMeanConst 0 k σ
  have hlam : 0 ≤ lam := (Real.besselJDerivNatZero_pos 0 (k - 1)).le
  have ht : 0 < σ⁻¹ := inv_pos.mpr hσ
  let gA : ℝ → ℝ := fun ρ ↦
    Real.exp (-ρ ^ 2 / σ ^ 2) * Real.besselJ 0 (lam * ρ) * Real.besselJ 0 (lam * ρ) * ρ
  let gB : ℝ → ℝ := fun ρ ↦
    (-2 * K) * (Real.exp (-ρ ^ 2 / σ ^ 2) * Real.besselJ 0 (lam * ρ) * ρ)
  let gC : ℝ → ℝ := fun ρ ↦ K ^ 2 * (Real.exp (-ρ ^ 2 / σ ^ 2) * ρ)
  have hgrad : IntegrableOn (fun ρ : ℝ ↦ Real.exp (-ρ ^ 2 / σ ^ 2) * ρ) (Ioi 0) volume :=
    integrableOn_exp_neg_div_sq_mul_radius hσ
  have hJ_cont : Continuous fun ρ : ℝ ↦ Real.besselJ 0 (lam * ρ) :=
    continuous_besselJ_zero_mul lam
  have hgB_base : IntegrableOn
      (fun ρ : ℝ ↦ Real.exp (-ρ ^ 2 / σ ^ 2) * Real.besselJ 0 (lam * ρ) * ρ) (Ioi 0) volume := by
    have hc : Continuous fun ρ : ℝ ↦
        Real.exp (-ρ ^ 2 / σ ^ 2) * Real.besselJ 0 (lam * ρ) * ρ :=
      ((by fun_prop : Continuous fun ρ : ℝ ↦ Real.exp (-ρ ^ 2 / σ ^ 2)).mul hJ_cont).mul
        continuous_id
    refine Integrable.mono' hgrad hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ0 : 0 < ρ := mem_Ioi.mp hρ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hρ0,
      mul_right_comm]
    have hJ : |Real.besselJ 0 (lam * ρ)| ≤ 1 := by
      simpa using Real.abs_besselJ_int_le_one 0 (lam * ρ)
    exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le hρ0.le) hJ
  have hgA_int : IntegrableOn gA (Ioi 0) volume := by
    have hc : Continuous gA :=
      (((by fun_prop : Continuous fun ρ : ℝ ↦ Real.exp (-ρ ^ 2 / σ ^ 2)).mul hJ_cont).mul
        hJ_cont).mul continuous_id
    refine Integrable.mono' hgrad hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ0 : 0 < ρ := mem_Ioi.mp hρ
    dsimp only [gA]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos hρ0]
    have hJ : |Real.besselJ 0 (lam * ρ)| ≤ 1 := by
      simpa using Real.abs_besselJ_int_le_one 0 (lam * ρ)
    have hJ2 : |Real.besselJ 0 (lam * ρ)| * |Real.besselJ 0 (lam * ρ)| ≤ 1 := by
      nlinarith [abs_nonneg (Real.besselJ 0 (lam * ρ))]
    calc Real.exp (-ρ ^ 2 / σ ^ 2) * |Real.besselJ 0 (lam * ρ)| *
          |Real.besselJ 0 (lam * ρ)| * ρ
        = (Real.exp (-ρ ^ 2 / σ ^ 2) * ρ) *
            (|Real.besselJ 0 (lam * ρ)| * |Real.besselJ 0 (lam * ρ)|) := by ring
      _ ≤ (Real.exp (-ρ ^ 2 / σ ^ 2) * ρ) * 1 :=
          mul_le_mul_of_nonneg_left hJ2 (mul_nonneg (Real.exp_pos _).le hρ0.le)
      _ = Real.exp (-ρ ^ 2 / σ ^ 2) * ρ := mul_one _
  have hgB_int : IntegrableOn gB (Ioi 0) volume := hgB_base.const_mul (-2 * K)
  have hgC_int : IntegrableOn gC (Ioi 0) volume := hgrad.const_mul (K ^ 2)
  have hsplit_fun :
      (fun ρ : ℝ ↦ Real.exp (-ρ ^ 2 / σ ^ 2) *
        (Real.besselJ ((0 : ℤ) : ℝ) (lam * ρ) - K) ^ 2 * ρ) =
      fun ρ : ℝ ↦ (gA ρ + gB ρ) + gC ρ := by
    ext ρ
    dsimp only [gA, gB, gC]
    simp only [Int.cast_zero]
    ring
  have hsplit :
      (∫ ρ in Ioi (0 : ℝ),
        Real.exp (-ρ ^ 2 / σ ^ 2) * (Real.besselJ ((0 : ℤ) : ℝ) (lam * ρ) - K) ^ 2 * ρ) =
      (∫ ρ in Ioi (0 : ℝ), gA ρ) + (∫ ρ in Ioi (0 : ℝ), gB ρ) +
        ∫ ρ in Ioi (0 : ℝ), gC ρ := by
    rw [hsplit_fun]
    have h1 := integral_add (hgA_int.add hgB_int) hgC_int
    have h2 := integral_add hgA_int hgB_int
    change (∫ ρ in Ioi (0 : ℝ), (gA + gB) ρ + gC ρ) = _
    rw [h1]
    change (∫ ρ in Ioi (0 : ℝ), gA ρ + gB ρ) + ∫ ρ in Ioi (0 : ℝ), gC ρ = _
    rw [h2]
  have hIA : ∫ ρ in Ioi (0 : ℝ), gA ρ =
      (σ ^ 2 / 2) * Real.exp (-lam ^ 2 * σ ^ 2 / 2) *
        Real.besselI 0 (lam ^ 2 * σ ^ 2 / 2) := by
    have hw := weber_second_integral 0 ht hlam hlam
    have heq : (∫ ρ in Ioi (0 : ℝ), gA ρ) =
        ∫ ρ in Ioi (0 : ℝ), Real.exp (-(σ⁻¹) ^ 2 * ρ ^ 2) *
          Real.besselJ (0 : ℤ) (lam * ρ) * Real.besselJ (0 : ℤ) (lam * ρ) * ρ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
      dsimp only [gA]
      simp only [Int.cast_zero]
      rw [show -ρ ^ 2 / σ ^ 2 = -(σ⁻¹) ^ 2 * ρ ^ 2 by ring]
    have h1 : (2 * (σ⁻¹) ^ 2)⁻¹ = σ ^ 2 / 2 := by field_simp [hσ.ne']
    have h2 : -(lam ^ 2 + lam ^ 2) / (4 * (σ⁻¹) ^ 2) = -lam ^ 2 * σ ^ 2 / 2 := by
      field_simp [hσ.ne']; ring
    have h3 : lam * lam / (2 * (σ⁻¹) ^ 2) = lam ^ 2 * σ ^ 2 / 2 := by
      field_simp [hσ.ne']
    rw [heq, hw, h1, h2, h3]
    simp only [Int.cast_zero]
  have hK_eq : K = Real.exp (-lam ^ 2 * σ ^ 2 / 2) := by
    dsimp only [K, lam]
    rw [zeroMeanConst_zero, neumannEigenvalue_def]
    rfl
  have hIB : ∫ ρ in Ioi (0 : ℝ), gB ρ = -σ ^ 2 * Real.exp (-3 * σ ^ 2 * lam ^ 2 / 4) := by
    have hw := weber_first_integral ht hlam
    have heq :
        (∫ ρ in Ioi (0 : ℝ), Real.exp (-ρ ^ 2 / σ ^ 2) * Real.besselJ 0 (lam * ρ) * ρ) =
        ∫ ρ in Ioi (0 : ℝ), Real.exp (-(σ⁻¹) ^ 2 * ρ ^ 2) * Real.besselJ 0 (lam * ρ) * ρ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
      rw [show -ρ ^ 2 / σ ^ 2 = -(σ⁻¹) ^ 2 * ρ ^ 2 by ring]
    have h1 : (2 * (σ⁻¹) ^ 2)⁻¹ = σ ^ 2 / 2 := by field_simp [hσ.ne']
    have h2 : -lam ^ 2 / (4 * (σ⁻¹) ^ 2) = -lam ^ 2 * σ ^ 2 / 4 := by
      field_simp [hσ.ne']
    dsimp only [gB]
    rw [integral_const_mul, heq, hw, h1, h2, hK_eq]
    have hexp : Real.exp (-lam ^ 2 * σ ^ 2 / 2) * Real.exp (-lam ^ 2 * σ ^ 2 / 4) =
        Real.exp (-3 * σ ^ 2 * lam ^ 2 / 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (-2 * Real.exp (-lam ^ 2 * σ ^ 2 / 2)) *
          (σ ^ 2 / 2 * Real.exp (-lam ^ 2 * σ ^ 2 / 4))
        = -σ ^ 2 * (Real.exp (-lam ^ 2 * σ ^ 2 / 2) * Real.exp (-lam ^ 2 * σ ^ 2 / 4)) := by ring
      _ = -σ ^ 2 * Real.exp (-3 * σ ^ 2 * lam ^ 2 / 4) := by rw [hexp]
  have hIC : ∫ ρ in Ioi (0 : ℝ), gC ρ = (σ ^ 2 / 2) * Real.exp (-σ ^ 2 * lam ^ 2) := by
    have hK2 : K ^ 2 = Real.exp (-σ ^ 2 * lam ^ 2) := by
      rw [hK_eq, ← Real.exp_nat_mul]
      congr 1
      ring
    dsimp only [gC]
    rw [integral_const_mul, integral_exp_neg_div_sq_mul_radius hσ, hK2, mul_comm]
  rw [hsplit, hIA, hIB, hIC, l2NormDenomZeroOrder_def]
  change 2 * π * N ^ 2 * ((σ ^ 2 / 2) * Real.exp (-lam ^ 2 * σ ^ 2 / 2) *
      Real.besselI 0 (lam ^ 2 * σ ^ 2 / 2) +
      -σ ^ 2 * Real.exp (-3 * σ ^ 2 * lam ^ 2 / 4) +
      (σ ^ 2 / 2) * Real.exp (-σ ^ 2 * lam ^ 2)) =
    N ^ 2 * (π * σ ^ 2 * (Real.exp (-lam ^ 2 * σ ^ 2 / 2) *
      Real.besselI 0 (lam ^ 2 * σ ^ 2 / 2) -
      2 * Real.exp (-3 * σ ^ 2 * lam ^ 2 / 4) +
      Real.exp (-σ ^ 2 * lam ^ 2)))
  ring

/-- Positivity of `l2NormDenomPosOrder m k σ` for `m ≠ 0`, `1 ≤ k`, and `0 < σ`. -/
theorem l2NormDenomPosOrder_pos {m : ℤ} (hm : m ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {σ : ℝ} (hσ : 0 < σ) : 0 < l2NormDenomPosOrder m k σ := by
  rw [l2NormDenomPosOrder_def]
  have hlam : 0 < neumannEigenvalue m k := neumannEigenvalue_pos m hk
  have hx : 0 < neumannEigenvalue m k ^ 2 * σ ^ 2 / 2 := by positivity
  have h1 : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hm_gt : (-1 : ℝ) < (m.natAbs : ℝ) := by linarith
  have hI : 0 < Real.besselI m (neumannEigenvalue m k ^ 2 * σ ^ 2 / 2) := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · exact Real.besselI_pos (by simpa using hm_gt) hx
    · rw [Int.cast_neg, Real.besselI_neg_int (n : ℤ) _]
      exact Real.besselI_pos (by simpa using hm_gt) hx
  exact mul_pos (mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos hσ)) (Real.exp_pos _)) hI

/-- Positivity of `l2NormDenomZeroOrder k σ` for `1 ≤ k` and `0 < σ`. -/
theorem l2NormDenomZeroOrder_pos {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    0 < l2NormDenomZeroOrder k σ := by
  have hint := integral_norm_sq_spatialWavelet_zero k hσ 1
  have hrad := integral_norm_sq_spatialWavelet_eq_radial 0 k hσ (zeroMeanConst 0 k σ) 1
  simp only [Int.cast_zero] at hrad
  set lam : ℝ := neumannEigenvalue 0 k
  set K : ℝ := zeroMeanConst 0 k σ
  have hden_eq : l2NormDenomZeroOrder k σ = 2 * π * ∫ ρ in Ioi (0 : ℝ),
      Real.exp (-ρ ^ 2 / σ ^ 2) * (Real.besselJ 0 (lam * ρ) - K) ^ 2 * ρ := by
    calc l2NormDenomZeroOrder k σ
        = 1 ^ 2 * l2NormDenomZeroOrder k σ := by ring
      _ = ∫ x : EuclideanSpace ℝ (Fin 2),
            ‖spatialWavelet 0 k σ (K : ℂ) 1 x‖ ^ 2 := hint.symm
      _ = 2 * π * 1 ^ 2 * ∫ ρ in Ioi (0 : ℝ),
            Real.exp (-ρ ^ 2 / σ ^ 2) * (Real.besselJ 0 (lam * ρ) - K) ^ 2 * ρ := hrad
      _ = _ := by ring
  rw [hden_eq]
  refine mul_pos (by positivity) ?_
  let h : ℝ → ℝ := fun ρ ↦
    Real.exp (-ρ ^ 2 / σ ^ 2) * (Real.besselJ 0 (lam * ρ) - K) ^ 2
  let g : ℝ → ℝ := fun ρ ↦ h ρ * ρ
  have hh_cont : Continuous h :=
    (by fun_prop : Continuous fun ρ : ℝ ↦ Real.exp (-ρ ^ 2 / σ ^ 2)).mul
      (((continuous_besselJ_zero_mul lam).sub continuous_const).pow 2)
  have hlam_pos : 0 < lam := neumannEigenvalue_pos 0 hk
  have hK_lt : K < 1 := by
    have hK_eq : K = Real.exp (-lam ^ 2 * σ ^ 2 / 2) := by
      dsimp only [K, lam]
      rw [zeroMeanConst_zero, neumannEigenvalue_def]
      rfl
    rw [hK_eq, Real.exp_lt_one_iff]
    have hpos : 0 < lam ^ 2 * σ ^ 2 / 2 := by positivity
    linarith
  have hh0 : 0 < h 0 := by
    dsimp only [h]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_zero, Real.besselJ_zero_zero, one_mul]
    exact sq_pos_of_pos (sub_pos.mpr hK_lt)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (hh_cont.continuousAt (x := 0)) (h 0 / 2) (half_pos hh0)
  have hg_int : IntegrableOn g (Ioi 0) volume := by
    have hgrad : IntegrableOn (fun ρ : ℝ ↦ Real.exp (-ρ ^ 2 / σ ^ 2) * ρ) (Ioi 0) volume :=
      integrableOn_exp_neg_div_sq_mul_radius hσ
    refine Integrable.mono' (hgrad.const_mul ((1 + |K|) ^ 2))
      (hh_cont.mul continuous_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ0 : 0 < ρ := mem_Ioi.mp hρ
    dsimp only [g, h]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, abs_of_pos hρ0]
    have hJ : |Real.besselJ 0 (lam * ρ)| ≤ 1 := by
      simpa using Real.abs_besselJ_int_le_one 0 (lam * ρ)
    have hsub : |Real.besselJ 0 (lam * ρ) - K| ≤ 1 + |K| := by
      calc |Real.besselJ 0 (lam * ρ) - K|
          ≤ |Real.besselJ 0 (lam * ρ)| + |K| := abs_sub _ _
        _ ≤ 1 + |K| := add_le_add_left hJ |K|
    have hsq : |Real.besselJ 0 (lam * ρ) - K| ^ 2 ≤ (1 + |K|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsub 2
    calc Real.exp (-ρ ^ 2 / σ ^ 2) * |Real.besselJ 0 (lam * ρ) - K| ^ 2 * ρ
        = (Real.exp (-ρ ^ 2 / σ ^ 2) * ρ) * |Real.besselJ 0 (lam * ρ) - K| ^ 2 := by ring
      _ ≤ (Real.exp (-ρ ^ 2 / σ ^ 2) * ρ) * (1 + |K|) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (Real.exp_pos _).le hρ0.le)
      _ = (1 + |K|) ^ 2 * (Real.exp (-ρ ^ 2 / σ ^ 2) * ρ) := by ring
  let a : ℝ := δ / 4
  let b : ℝ := δ / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have ha0 : 0 < a := by dsimp [a]; positivity
  let c : ℝ := (h 0 / 2) * a
  have hc0 : 0 < c := mul_pos (half_pos hh0) ha0
  have hsub_set : Icc a b ⊆ Ioi (0 : ℝ) := fun ρ hρ ↦ ha0.trans_le hρ.1
  have hmono_on : ∫ _ in Icc a b, c ≤ ∫ ρ in Icc a b, g ρ := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hg_int.mono_set hsub_set) measurableSet_Icc fun ρ hρ ↦ ?_
    have hρ_mem : ρ ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (ha0.trans_le hρ.1)]
      exact hρ.2.trans_lt (by dsimp [b]; linarith)
    have hh_gt : h 0 / 2 < h ρ := by
      have hdist : |h ρ - h 0| < h 0 / 2 := by
        simpa [Real.dist_eq] using hball hρ_mem
      linarith [abs_lt.mp hdist]
    dsimp only [g, c]
    exact mul_le_mul hh_gt.le hρ.1 ha0.le (by positivity)
  have hmono_set : ∫ ρ in Icc a b, g ρ ≤ ∫ ρ in Ioi (0 : ℝ), g ρ := by
    refine setIntegral_mono_set hg_int ?_ hsub_set.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    dsimp only [g, h]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (mem_Ioi.mp hρ).le
  have hconst_pos : 0 < ∫ _ in Icc a b, c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have hba : 0 < b - a := by dsimp [a, b]; linarith
    exact mul_pos hba hc0
  change 0 < ∫ ρ in Ioi (0 : ℝ), g ρ
  exact lt_of_lt_of_le hconst_pos (le_trans hmono_on hmono_set)

/-- Positivity of `l2NormDenom m k σ` for every `m : ℤ`, `1 ≤ k`, and `0 < σ`. -/
theorem l2NormDenom_pos (m : ℤ) {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    0 < l2NormDenom m k σ := by
  by_cases hm : m = 0
  · subst hm
    rw [l2NormDenom_zero]
    exact l2NormDenomZeroOrder_pos hk hσ
  · rw [l2NormDenom_of_ne_zero hm]
    exact l2NormDenomPosOrder_pos hm hk hσ

/-- Positivity of `l2NormConst m k σ` for every `m : ℤ`, `1 ≤ k`, and `0 < σ`. -/
theorem l2NormConst_pos (m : ℤ) {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    0 < l2NormConst m k σ := by
  rw [l2NormConst_def]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (l2NormDenom_pos m hk hσ))

/-- Unit $L^2(\mathbb{R}^2)$ norm of the $L^2$-normalised Fourier–Bessel wavelet for every
`m : ℤ`, `1 ≤ k`, and `0 < σ`. -/
theorem integral_norm_sq_spatialWavelet_l2NormConst (m : ℤ) {k : ℕ} (hk : 1 ≤ k)
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      ‖spatialWavelet m k σ (zeroMeanConst m k σ) (l2NormConst m k σ) x‖ ^ 2 = 1 := by
  by_cases hm : m = 0
  · subst hm
    rw [l2NormConst_zero, integral_norm_sq_spatialWavelet_zero k hσ]
    have hpos := l2NormDenomZeroOrder_pos hk hσ
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [zeroMeanConst_of_ne_zero hm, Complex.ofReal_zero, l2NormConst_of_ne_zero hm,
      integral_norm_sq_spatialWavelet_of_ne_zero hm k hσ]
    have hpos := l2NormDenomPosOrder_pos hm hk hσ
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-! ### Section 2: Peak Normalisation and Radial Fourier Response -/

/-- Unscaled radial Fourier response `R_{m,k}(q)`:
`\sigma^2 \exp(-\sigma^2(\lambda_{m,k}^2 + q^2)/2) I_m(\sigma^2 \lambda_{m,k} q)` for `m ≠ 0`,
and `\sigma^2 \exp(-\sigma^2(\lambda_{0,k}^2 + q^2)/2) (I_0(\sigma^2 \lambda_{0,k} q) - 1)` for
`m = 0`. -/
def unscaledRadialFourierResponse (m : ℤ) (k : ℕ) (σ q : ℝ) : ℝ :=
  if m = 0 then
    σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue 0 k ^ 2 + q ^ 2) / 2) *
      (Real.besselI 0 (σ ^ 2 * neumannEigenvalue 0 k * q) - 1)
  else
    σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue m k ^ 2 + q ^ 2) / 2) *
      Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q)

/-- Unfolding identity for `unscaledRadialFourierResponse`. -/
theorem unscaledRadialFourierResponse_def (m : ℤ) (k : ℕ) (σ q : ℝ) :
    unscaledRadialFourierResponse m k σ q =
      if m = 0 then
        σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue 0 k ^ 2 + q ^ 2) / 2) *
          (Real.besselI 0 (σ ^ 2 * neumannEigenvalue 0 k * q) - 1)
      else
        σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue m k ^ 2 + q ^ 2) / 2) *
          Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q) := rfl

/-- Value of `unscaledRadialFourierResponse` at `m = 0`. -/
@[simp, grind =]
theorem unscaledRadialFourierResponse_zero (k : ℕ) (σ q : ℝ) :
    unscaledRadialFourierResponse 0 k σ q =
      σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue 0 k ^ 2 + q ^ 2) / 2) *
        (Real.besselI 0 (σ ^ 2 * neumannEigenvalue 0 k * q) - 1) := by
  simp [unscaledRadialFourierResponse]

/-- Value of `unscaledRadialFourierResponse` for `m ≠ 0`. -/
@[simp, grind =]
theorem unscaledRadialFourierResponse_of_ne_zero {m : ℤ} (hm : m ≠ 0) (k : ℕ) (σ q : ℝ) :
    unscaledRadialFourierResponse m k σ q =
      σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue m k ^ 2 + q ^ 2) / 2) *
        Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q) := by
  simp [unscaledRadialFourierResponse, hm]

/-- Vanishing of `unscaledRadialFourierResponse` at zero frequency `q = 0`. -/
@[simp, grind =]
theorem unscaledRadialFourierResponse_zero_arg (m : ℤ) (k : ℕ) (σ : ℝ) :
    unscaledRadialFourierResponse m k σ 0 = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    simp [hm, Real.besselI_zero, hmR]

/-- Radial Fourier response `2\pi R_{m,k}(q)` including the `2\pi` angular factor from the 2D
Hankel representation. -/
def radialFourierResponse (m : ℤ) (k : ℕ) (σ q : ℝ) : ℝ :=
  2 * π * unscaledRadialFourierResponse m k σ q

/-- Unfolding identity for `radialFourierResponse`. -/
theorem radialFourierResponse_def (m : ℤ) (k : ℕ) (σ q : ℝ) :
    radialFourierResponse m k σ q = 2 * π * unscaledRadialFourierResponse m k σ q := rfl

/-- Value of `radialFourierResponse` at `m = 0`. -/
@[simp, grind =]
theorem radialFourierResponse_zero (k : ℕ) (σ q : ℝ) :
    radialFourierResponse 0 k σ q =
      2 * π * (σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue 0 k ^ 2 + q ^ 2) / 2) *
        (Real.besselI 0 (σ ^ 2 * neumannEigenvalue 0 k * q) - 1)) := by
  simp [radialFourierResponse]

/-- Value of `radialFourierResponse` for `m ≠ 0`. -/
@[simp, grind =]
theorem radialFourierResponse_of_ne_zero {m : ℤ} (hm : m ≠ 0) (k : ℕ) (σ q : ℝ) :
    radialFourierResponse m k σ q =
      2 * π * (σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue m k ^ 2 + q ^ 2) / 2) *
        Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q)) := by
  simp [radialFourierResponse, hm]

/-- Vanishing of `radialFourierResponse` at zero frequency `q = 0`. -/
@[simp, grind =]
theorem radialFourierResponse_zero_arg (m : ℤ) (k : ℕ) (σ : ℝ) :
    radialFourierResponse m k σ 0 = 0 := by
  simp [radialFourierResponse]

/-- Global `C^∞` smoothness of `unscaledRadialFourierResponse m k σ` on `ℝ`. -/
@[fun_prop]
theorem contDiff_unscaledRadialFourierResponse (m : ℤ) (k : ℕ) (σ : ℝ) :
    ContDiff ℝ ∞ (unscaledRadialFourierResponse m k σ) := by
  by_cases hm : m = 0
  · subst hm
    have hfun : unscaledRadialFourierResponse 0 k σ = fun q : ℝ ↦
        σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue 0 k ^ 2 + q ^ 2) / 2) *
          (Real.besselI ((0 : ℤ) : ℝ) (σ ^ 2 * neumannEigenvalue 0 k * q) - 1) := by
      ext q; simp
    rw [hfun]
    have hI : ContDiff ℝ ∞ fun q : ℝ ↦
        Real.besselI ((0 : ℤ) : ℝ) (σ ^ 2 * neumannEigenvalue 0 k * q) :=
      (Real.contDiff_besselI_int 0).comp (contDiff_const.mul contDiff_id)
    exact (contDiff_const.mul (by fun_prop)).mul (hI.sub contDiff_const)
  · have hfun : unscaledRadialFourierResponse m k σ = fun q : ℝ ↦
        σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue m k ^ 2 + q ^ 2) / 2) *
          Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q) := by
      ext q; simp [hm]
    rw [hfun]
    have hI : ContDiff ℝ ∞ fun q : ℝ ↦
        Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q) :=
      (Real.contDiff_besselI_int m).comp (contDiff_const.mul contDiff_id)
    exact (contDiff_const.mul (by fun_prop)).mul hI

/-- Global `C^∞` smoothness of `radialFourierResponse m k σ` on `ℝ`. -/
@[fun_prop]
theorem contDiff_radialFourierResponse (m : ℤ) (k : ℕ) (σ : ℝ) :
    ContDiff ℝ ∞ (radialFourierResponse m k σ) :=
  contDiff_const.mul (contDiff_unscaledRadialFourierResponse m k σ)

private lemma one_lt_besselI_zero {x : ℝ} (hx : 0 < x) : 1 < Real.besselI 0 x := by
  have hcont : ContinuousOn (Real.besselI (0 : ℝ)) (Icc 0 x) := by
    have hc : Continuous (Real.besselI ((0 : ℤ) : ℝ)) := (Real.contDiff_besselI_int 0).continuous
    simpa using hc.continuousOn
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) x, 0 < deriv (Real.besselI (0 : ℝ)) y := fun y hy ↦ by
    have hd := Real.hasDerivAt_besselI 0 hy.1.ne'
    rw [hd.deriv, zero_add, zero_div, zero_mul, add_zero]
    exact Real.besselI_pos (by norm_num : (-1 : ℝ) < 1) hy.1
  have hstrict : StrictMonoOn (Real.besselI (0 : ℝ)) (Icc 0 x) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 x) hcont (by simpa [interior_Icc] using hderiv)
  have hlt := hstrict (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  simpa using hlt

/-- Strict positivity of `unscaledRadialFourierResponse m k σ q` for `1 ≤ k`, `0 < σ`, and
`0 < q`. -/
theorem unscaledRadialFourierResponse_pos (m : ℤ) {k : ℕ} (hk : 1 ≤ k)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq : 0 < q) :
    0 < unscaledRadialFourierResponse m k σ q := by
  have hlam : 0 < neumannEigenvalue m k := neumannEigenvalue_pos m hk
  have hx : 0 < σ ^ 2 * neumannEigenvalue m k * q := by positivity
  by_cases hm : m = 0
  · subst hm
    rw [unscaledRadialFourierResponse_zero]
    exact mul_pos (mul_pos (sq_pos_of_pos hσ) (Real.exp_pos _))
      (sub_pos.mpr (one_lt_besselI_zero hx))
  · rw [unscaledRadialFourierResponse_of_ne_zero hm]
    exact mul_pos (mul_pos (sq_pos_of_pos hσ) (Real.exp_pos _)) (besselI_int_pos m hx)

/-- Strict positivity of `radialFourierResponse m k σ q` for `1 ≤ k`, `0 < σ`, and `0 < q`. -/
theorem radialFourierResponse_pos (m : ℤ) {k : ℕ} (hk : 1 ≤ k)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq : 0 < q) :
    0 < radialFourierResponse m k σ q :=
  mul_pos (by positivity) (unscaledRadialFourierResponse_pos m hk hσ hq)

/-- Decay at infinity `\lim_{q \to \infty} unscaledRadialFourierResponse m k σ q = 0`. -/
theorem tendsto_unscaledRadialFourierResponse_atTop (m : ℤ) (k : ℕ) (σ : ℝ) :
    Tendsto (unscaledRadialFourierResponse m k σ) atTop (𝓝 0) := by
  by_cases hσ : σ = 0
  · subst hσ
    have hzero : unscaledRadialFourierResponse m k 0 = 0 := by
      ext q
      by_cases hm : m = 0 <;> simp [hm]
    rw [hzero]
    exact tendsto_const_nhds
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  set lam : ℝ := neumannEigenvalue m k
  have hlam : 0 ≤ lam := (Real.besselJDerivNatZero_pos m.natAbs (k - 1)).le
  let env : ℝ → ℝ := fun q ↦ σ ^ 2 * Real.exp (-σ ^ 2 * (q - lam) ^ 2 / 2)
  have henv_tendsto : Tendsto env atTop (𝓝 0) := by
    have hq_sub : Tendsto (fun q : ℝ ↦ q - lam) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + lam, fun q hq ↦ by linarith⟩
    have hsq : Tendsto (fun q : ℝ ↦ (q - lam) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hq_sub
    have hmul : Tendsto (fun q : ℝ ↦ (σ ^ 2 / 2) * (q - lam) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hsq
    have hneg : Tendsto (fun q : ℝ ↦ -σ ^ 2 * (q - lam) ^ 2 / 2) atTop atBot := by
      have heq : (fun q : ℝ ↦ -σ ^ 2 * (q - lam) ^ 2 / 2) =
          fun q : ℝ ↦ -((σ ^ 2 / 2) * (q - lam) ^ 2) := by
        ext q; ring
      rw [heq]
      exact tendsto_neg_atTop_atBot.comp hmul
    simpa [env] using (Real.tendsto_exp_atBot.comp hneg).const_mul (σ ^ 2)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ henv_tendsto)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with q (hq : 0 ≤ q)
  rw [Real.norm_eq_abs]
  have hx_nonneg : 0 ≤ σ ^ 2 * lam * q := by positivity
  have hexp_eq : Real.exp (-σ ^ 2 * (lam ^ 2 + q ^ 2) / 2) * Real.exp (σ ^ 2 * lam * q) =
      Real.exp (-σ ^ 2 * (q - lam) ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hbessel_le :
      (if m = 0 then |Real.besselI 0 (σ ^ 2 * lam * q) - 1|
        else |Real.besselI m (σ ^ 2 * lam * q)|) ≤ Real.exp (σ ^ 2 * lam * q) := by
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte]
      have h1 : 1 ≤ Real.besselI 0 (σ ^ 2 * lam * q) :=
        Real.one_le_besselI_zero_left (σ ^ 2 * lam * q)
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      calc Real.besselI 0 (σ ^ 2 * lam * q) - 1
          ≤ Real.besselI 0 (σ ^ 2 * lam * q) := sub_le_self _ zero_le_one
        _ ≤ |Real.besselI 0 (σ ^ 2 * lam * q)| := le_abs_self _
        _ ≤ Real.exp |σ ^ 2 * lam * q| := Real.abs_besselI_zero_le_exp_abs _
        _ = Real.exp (σ ^ 2 * lam * q) := by rw [abs_of_nonneg hx_nonneg]
    · simp only [hm, ↓reduceIte]
      calc |Real.besselI m (σ ^ 2 * lam * q)|
          ≤ Real.exp |σ ^ 2 * lam * q| := Real.abs_besselI_int_le_exp_abs m _
        _ = Real.exp (σ ^ 2 * lam * q) := by rw [abs_of_nonneg hx_nonneg]
  have habs_eq : |unscaledRadialFourierResponse m k σ q| =
      σ ^ 2 * Real.exp (-σ ^ 2 * (lam ^ 2 + q ^ 2) / 2) *
        (if m = 0 then |Real.besselI 0 (σ ^ 2 * lam * q) - 1|
          else |Real.besselI m (σ ^ 2 * lam * q)|) := by
    by_cases hm : m = 0
    · subst hm
      simp [lam, abs_mul, abs_of_nonneg (sq_nonneg σ), abs_of_pos (Real.exp_pos _)]
    · simp [lam, hm, abs_mul, abs_of_nonneg (sq_nonneg σ), abs_of_pos (Real.exp_pos _)]
  rw [habs_eq]
  calc σ ^ 2 * Real.exp (-σ ^ 2 * (lam ^ 2 + q ^ 2) / 2) *
        (if m = 0 then |Real.besselI 0 (σ ^ 2 * lam * q) - 1|
          else |Real.besselI m (σ ^ 2 * lam * q)|)
      ≤ σ ^ 2 * Real.exp (-σ ^ 2 * (lam ^ 2 + q ^ 2) / 2) * Real.exp (σ ^ 2 * lam * q) :=
        mul_le_mul_of_nonneg_left hbessel_le (mul_nonneg (sq_nonneg σ) (Real.exp_pos _).le)
    _ = env q := by dsimp [env]; rw [mul_assoc, hexp_eq]

/-- Decay at infinity `\lim_{q \to \infty} radialFourierResponse m k σ q = 0`. -/
theorem tendsto_radialFourierResponse_atTop (m : ℤ) (k : ℕ) (σ : ℝ) :
    Tendsto (radialFourierResponse m k σ) atTop (𝓝 0) := by
  have h : Tendsto (fun q : ℝ ↦ (2 * π) * unscaledRadialFourierResponse m k σ q)
      atTop (𝓝 ((2 * π) * 0)) :=
    (tendsto_unscaledRadialFourierResponse_atTop m k σ).const_mul (2 * π)
  rw [mul_zero] at h
  exact h

/-- Existence of a positive frequency `q_star ∈ (0, ∞)` attaining the global maximum of
`|radialFourierResponse m k σ|` on `[0, ∞)`. -/
theorem exists_isMaxOn_abs_radialFourierResponse (m : ℤ) {k : ℕ} (hk : 1 ≤ k)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ q_star ∈ Set.Ioi (0 : ℝ),
      IsMaxOn (fun q : ℝ ↦ |radialFourierResponse m k σ q|) (Set.Ici 0) q_star := by
  let f : ℝ → ℝ := fun q ↦ |radialFourierResponse m k σ q|
  have hf_cont : Continuous f := (contDiff_radialFourierResponse m k σ).continuous.abs
  have hc_pos : 0 < f 1 := by
    dsimp [f]
    rw [abs_pos]
    exact (radialFourierResponse_pos m hk hσ zero_lt_one).ne'
  have hf_tendsto : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_radialFourierResponse_atTop m k σ)
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (hf_tendsto.eventually (gt_mem_nhds hc_pos))
  let Q : ℝ := max Q₀ 1
  have h1Q : (1 : ℝ) ∈ Icc (0 : ℝ) Q := ⟨zero_le_one, le_max_right Q₀ 1⟩
  obtain ⟨q_star, hq_icc, hmax_icc⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1, h1Q⟩ hf_cont.continuousOn
  have hmax_ici : IsMaxOn f (Ici 0) q_star := by
    intro q (hq : 0 ≤ q)
    by_cases hqQ : q ≤ Q
    · exact hmax_icc ⟨hq, hqQ⟩
    · have hq_gt : Q₀ ≤ q := (le_max_left Q₀ 1).trans (not_le.mp hqQ).le
      exact (hQ₀ q hq_gt).le.trans (hmax_icc h1Q)
  have hq_pos : 0 < q_star := by
    rcases hq_icc.1.eq_or_lt with hq0 | hq_lt
    · have hf0 : f q_star = 0 := by
        dsimp [f]
        rw [← hq0, radialFourierResponse_zero_arg, abs_zero]
      have hle : f 1 ≤ f q_star := hmax_ici (zero_le_one : (1 : ℝ) ∈ Ici 0)
      linarith
    · exact hq_lt
  exact ⟨q_star, hq_pos, hmax_ici⟩

/-- Peak radial Fourier response `\sup_{q \ge 0} |2\pi R_{m,k}(q)|`. -/
def peakResponseSup (m : ℤ) (k : ℕ) (σ : ℝ) : ℝ :=
  sSup ((fun q : ℝ ↦ |radialFourierResponse m k σ q|) '' Set.Ici 0)

/-- Unfolding identity for `peakResponseSup`. -/
theorem peakResponseSup_def (m : ℤ) (k : ℕ) (σ : ℝ) :
    peakResponseSup m k σ =
      sSup ((fun q : ℝ ↦ |radialFourierResponse m k σ q|) '' Set.Ici 0) := rfl

/-- Peak normalisation constant `N^{(1)}_{m,k}` defined as the reciprocal of the peak radial
Fourier response. -/
def peakNormConst (m : ℤ) (k : ℕ) (σ : ℝ) : ℝ :=
  (peakResponseSup m k σ)⁻¹

/-- Unfolding identity for `peakNormConst`. -/
theorem peakNormConst_def (m : ℤ) (k : ℕ) (σ : ℝ) :
    peakNormConst m k σ = (peakResponseSup m k σ)⁻¹ := rfl

/-- Unscaled peak normalisation constant defined from `|unscaledRadialFourierResponse m k σ q|`. -/
def unscaledPeakNormConst (m : ℤ) (k : ℕ) (σ : ℝ) : ℝ :=
  (sSup ((fun q : ℝ ↦ |unscaledRadialFourierResponse m k σ q|) '' Set.Ici 0))⁻¹

/-- Unfolding identity for `unscaledPeakNormConst`. -/
theorem unscaledPeakNormConst_def (m : ℤ) (k : ℕ) (σ : ℝ) :
    unscaledPeakNormConst m k σ =
      (sSup ((fun q : ℝ ↦ |unscaledRadialFourierResponse m k σ q|) '' Set.Ici 0))⁻¹ := rfl

/-- Evaluation of `peakResponseSup` at any global maximizer on `[0, ∞)`. -/
theorem peakResponseSup_eq_of_isMaxOn {m : ℤ} {k : ℕ} {σ q_star : ℝ}
    (hq_nonneg : 0 ≤ q_star)
    (hmax : IsMaxOn (fun q : ℝ ↦ |radialFourierResponse m k σ q|) (Set.Ici 0) q_star) :
    peakResponseSup m k σ = |radialFourierResponse m k σ q_star| := by
  rw [peakResponseSup_def]
  have hne : ((fun q : ℝ ↦ |radialFourierResponse m k σ q|) '' Ici 0).Nonempty :=
    ⟨|radialFourierResponse m k σ q_star|, ⟨q_star, hq_nonneg, rfl⟩⟩
  have hbdd : BddAbove ((fun q : ℝ ↦ |radialFourierResponse m k σ q|) '' Ici 0) :=
    ⟨|radialFourierResponse m k σ q_star|, by rintro y ⟨q, hq, rfl⟩; exact hmax hq⟩
  exact le_antisymm
    (csSup_le hne (by rintro y ⟨q, hq, rfl⟩; exact hmax hq))
    (le_csSup hbdd ⟨q_star, hq_nonneg, rfl⟩)

/-- Strict positivity of `peakResponseSup m k σ` for `1 ≤ k` and `0 < σ`. -/
theorem peakResponseSup_pos (m : ℤ) {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    0 < peakResponseSup m k σ := by
  obtain ⟨q_star, hq_pos, hmax⟩ := exists_isMaxOn_abs_radialFourierResponse m hk hσ
  rw [peakResponseSup_eq_of_isMaxOn hq_pos.le hmax, abs_pos]
  exact (radialFourierResponse_pos m hk hσ hq_pos).ne'

/-- Strict positivity of `peakNormConst m k σ` for `1 ≤ k` and `0 < σ`. -/
theorem peakNormConst_pos (m : ℤ) {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    0 < peakNormConst m k σ :=
  inv_pos.mpr (peakResponseSup_pos m hk hσ)

/-- Scaling relation `peakNormConst m k σ = (2 * π)⁻¹ * unscaledPeakNormConst m k σ` between the
`2π`-scaled and unscaled peak normalisation constants. -/
theorem peakNormConst_eq_inv_two_pi_mul_unscaled (m : ℤ) (k : ℕ) (σ : ℝ) :
    peakNormConst m k σ = (2 * π)⁻¹ * unscaledPeakNormConst m k σ := by
  rw [peakNormConst_def, peakResponseSup_def, unscaledPeakNormConst_def]
  set S : Set ℝ := (fun q : ℝ ↦ |unscaledRadialFourierResponse m k σ q|) '' Ici 0
  have himg : (fun q : ℝ ↦ |radialFourierResponse m k σ q|) '' Ici 0 = (2 * π) • S := by
    ext y
    simp only [S, Set.mem_image, Set.mem_smul_set, smul_eq_mul, radialFourierResponse_def]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨|unscaledRadialFourierResponse m k σ q|, ⟨q, hq, rfl⟩, ?_⟩
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    · rintro ⟨z, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨q, hq, ?_⟩
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  rw [himg, Real.sSup_smul_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π), smul_eq_mul, mul_inv]

/-! ### Section 3: Modified Bessel Derivative Identities and Stationary-Point Equations -/

/-- First derivative-recurrence identity for `Real.besselI`:
`I_m'(x) = I_{m - 1}(x) - (m / x) I_m(x)` for `m : ℤ` and `x ≠ 0`. -/
theorem besselI_deriv_eq_sub_div (m : ℤ) {x : ℝ} (hx : x ≠ 0) :
    deriv (Real.besselI m) x = Real.besselI (m - 1) x - (m : ℝ) / x * Real.besselI m x := by
  have hd := Real.deriv_besselI (m : ℝ) hx
  have hrec := Real.two_mul_self_mul_besselI (m : ℝ) x
  rw [hd]
  field_simp [hx]
  linear_combination hrec

/-- Second derivative-recurrence identity for `Real.besselI`:
`I_m'(x) = (m / x) I_m(x) + I_{m + 1}(x)` for `m : ℤ` and `x ≠ 0`. -/
theorem besselI_deriv_eq_add_div (m : ℤ) {x : ℝ} (hx : x ≠ 0) :
    deriv (Real.besselI m) x = (m : ℝ) / x * Real.besselI m x + Real.besselI (m + 1) x := by
  rw [Real.deriv_besselI (m : ℝ) hx, add_comm]

/-- Symmetric derivative identity for `Real.besselI`:
`I_m'(x) = (I_{m - 1}(x) + I_{m + 1}(x)) / 2` for `m : ℤ` and `x : ℝ`. -/
theorem besselI_deriv_eq_half_add (m : ℤ) (x : ℝ) :
    deriv (Real.besselI m) x = (Real.besselI (m - 1) x + Real.besselI (m + 1) x) / 2 :=
  Real.deriv_besselI_int_eq_add_div m x

/-- Derivative of the zeroth-order modified Bessel function: `I_0'(x) = I_1(x)` for `x : ℝ`. -/
theorem besselI_zero_deriv (x : ℝ) :
    deriv (Real.besselI 0) x = Real.besselI 1 x := by
  have hd := besselI_deriv_eq_half_add 0 x
  simp only [Int.cast_zero, zero_sub, zero_add] at hd
  have hneg : Real.besselI (-1 : ℝ) x = Real.besselI (1 : ℝ) x := by
    simpa using Real.besselI_neg_int 1 x
  rw [hd, hneg]
  ring

/-- Exact derivative of `radialFourierResponse m k σ` for nonzero angular order `m ≠ 0`. -/
theorem hasDerivAt_radialFourierResponse_of_ne_zero {m : ℤ} (hm : m ≠ 0)
    (k : ℕ) (σ q : ℝ) :
    HasDerivAt (radialFourierResponse m k σ)
      (2 * π * σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue m k ^ 2 + q ^ 2) / 2) *
        (-σ ^ 2 * q * Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q) +
          σ ^ 2 * neumannEigenvalue m k *
            deriv (Real.besselI m) (σ ^ 2 * neumannEigenvalue m k * q))) q := by
  set lam : ℝ := neumannEigenvalue m k
  have hfun : radialFourierResponse m k σ = fun t : ℝ ↦
      (2 * π * σ ^ 2) * Real.exp (-σ ^ 2 * (lam ^ 2 + t ^ 2) / 2) *
        Real.besselI m (σ ^ 2 * lam * t) := by
    ext t
    simp [radialFourierResponse_of_ne_zero hm, lam, mul_assoc]
  rw [hfun]
  have hexp_arg : HasDerivAt (fun t : ℝ ↦ -σ ^ 2 * (lam ^ 2 + t ^ 2) / 2) (-σ ^ 2 * q) q := by
    have hpow := (hasDerivAt_pow 2 q).const_add (lam ^ 2)
    have hmul := (hpow.const_mul (-σ ^ 2)).div_const 2
    refine hmul.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-σ ^ 2 * (lam ^ 2 + t ^ 2) / 2))
      (Real.exp (-σ ^ 2 * (lam ^ 2 + q ^ 2) / 2) * (-σ ^ 2 * q)) q :=
    hexp_arg.exp
  have hbessel : HasDerivAt (fun t : ℝ ↦ Real.besselI m (σ ^ 2 * lam * t))
      (deriv (Real.besselI m) (σ ^ 2 * lam * q) * (σ ^ 2 * lam)) q := by
    have hd := (Real.hasDerivAt_besselI_int m (σ ^ 2 * lam * q)).comp q
      ((hasDerivAt_id' q).const_mul (σ ^ 2 * lam))
    rw [← (Real.hasDerivAt_besselI_int m (σ ^ 2 * lam * q)).deriv] at hd
    exact hd.congr_deriv (by simp)
  refine (((hexp.const_mul (2 * π * σ ^ 2)).mul hbessel).congr_deriv ?_)
  ring

/-- First stationary-point equation (`\lambda I_m'(x) = q I_m(x)`) for `m ≠ 0`, `1 ≤ k`,
`0 < σ`, and `0 < q`. -/
theorem deriv_radialFourierResponse_of_ne_zero_eq_zero_iff {m : ℤ} (hm : m ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq : 0 < q) :
    deriv (radialFourierResponse m k σ) q = 0 ↔
      neumannEigenvalue m k *
          deriv (Real.besselI m) (σ ^ 2 * neumannEigenvalue m k * q) =
        q * Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q) := by
  rw [(hasDerivAt_radialFourierResponse_of_ne_zero hm k σ q).deriv]
  set lam : ℝ := neumannEigenvalue m k
  set x : ℝ := σ ^ 2 * lam * q
  have hlam : 0 < lam := neumannEigenvalue_pos m hk
  have hx : 0 < x := by positivity
  have hpref : 2 * π * σ ^ 2 * Real.exp (-σ ^ 2 * (lam ^ 2 + q ^ 2) / 2) ≠ 0 := by positivity
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  rw [mul_eq_zero, or_iff_right hpref]
  have hfac : -σ ^ 2 * q * Real.besselI m x + σ ^ 2 * lam * deriv (Real.besselI m) x =
      σ ^ 2 * (lam * deriv (Real.besselI m) x - q * Real.besselI m x) := by ring
  rw [hfac, mul_eq_zero, or_iff_right hσ2, sub_eq_zero]

/-- Explicit stationary-point equation (`\lambda I_{m-1}(x) = I_m(x) (q + m / (\sigma^2 q))`)
for `m ≠ 0`, `1 ≤ k`, `0 < σ`, and `0 < q`. -/
theorem deriv_radialFourierResponse_of_ne_zero_eq_zero_iff_sub {m : ℤ} (hm : m ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq : 0 < q) :
    deriv (radialFourierResponse m k σ) q = 0 ↔
      neumannEigenvalue m k * Real.besselI (m - 1) (σ ^ 2 * neumannEigenvalue m k * q) =
        Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q) *
          (q + (m : ℝ) / (σ ^ 2 * q)) := by
  rw [deriv_radialFourierResponse_of_ne_zero_eq_zero_iff hm hk hσ hq]
  set lam : ℝ := neumannEigenvalue m k
  set x : ℝ := σ ^ 2 * lam * q
  have hlam : 0 < lam := neumannEigenvalue_pos m hk
  have hx : x ≠ 0 := by positivity
  rw [besselI_deriv_eq_sub_div m hx]
  have hcancel : lam * (Real.besselI (m - 1) x - (m : ℝ) / x * Real.besselI m x) =
      lam * Real.besselI (m - 1) x - (m : ℝ) / (σ ^ 2 * q) * Real.besselI m x := by
    dsimp only [x]
    field_simp [hσ.ne', hlam.ne', hq.ne']
  rw [hcancel, sub_eq_iff_eq_add]
  constructor <;> intro h <;> linarith

/-- Exact derivative of `radialFourierResponse 0 k σ` for zeroth angular order `m = 0`. -/
theorem hasDerivAt_radialFourierResponse_zero (k : ℕ) (σ q : ℝ) :
    HasDerivAt (radialFourierResponse 0 k σ)
      (2 * π * σ ^ 2 * Real.exp (-σ ^ 2 * (neumannEigenvalue 0 k ^ 2 + q ^ 2) / 2) *
        (-σ ^ 2 * q * (Real.besselI 0 (σ ^ 2 * neumannEigenvalue 0 k * q) - 1) +
          σ ^ 2 * neumannEigenvalue 0 k *
            Real.besselI 1 (σ ^ 2 * neumannEigenvalue 0 k * q))) q := by
  set lam : ℝ := neumannEigenvalue 0 k
  have hfun : radialFourierResponse 0 k σ = fun t : ℝ ↦
      (2 * π * σ ^ 2) * Real.exp (-σ ^ 2 * (lam ^ 2 + t ^ 2) / 2) *
        (Real.besselI ((0 : ℤ) : ℝ) (σ ^ 2 * lam * t) - 1) := by
    ext t
    simp [radialFourierResponse_zero, lam, mul_assoc]
  rw [hfun]
  have hexp_arg : HasDerivAt (fun t : ℝ ↦ -σ ^ 2 * (lam ^ 2 + t ^ 2) / 2) (-σ ^ 2 * q) q := by
    have hpow := (hasDerivAt_pow 2 q).const_add (lam ^ 2)
    have hmul := (hpow.const_mul (-σ ^ 2)).div_const 2
    refine hmul.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-σ ^ 2 * (lam ^ 2 + t ^ 2) / 2))
      (Real.exp (-σ ^ 2 * (lam ^ 2 + q ^ 2) / 2) * (-σ ^ 2 * q)) q :=
    hexp_arg.exp
  have hbessel : HasDerivAt (fun t : ℝ ↦ Real.besselI ((0 : ℤ) : ℝ) (σ ^ 2 * lam * t) - 1)
      (Real.besselI 1 (σ ^ 2 * lam * q) * (σ ^ 2 * lam)) q := by
    have hd := (Real.hasDerivAt_besselI_int 0 (σ ^ 2 * lam * q)).comp q
      ((hasDerivAt_id' q).const_mul (σ ^ 2 * lam))
    have h0 : deriv (Real.besselI ((0 : ℤ) : ℝ)) (σ ^ 2 * lam * q) =
        Real.besselI 1 (σ ^ 2 * lam * q) := by
      simpa using besselI_zero_deriv (σ ^ 2 * lam * q)
    rw [← (Real.hasDerivAt_besselI_int 0 (σ ^ 2 * lam * q)).deriv, h0] at hd
    exact (hd.sub_const (1 : ℝ)).congr_deriv (by simp)
  refine (((hexp.const_mul (2 * π * σ ^ 2)).mul hbessel).congr_deriv ?_)
  simp only [Int.cast_zero]
  ring

/-- Stationary-point equation (`\lambda I_1(x) = q (I_0(x) - 1)`) for `m = 0`, `1 ≤ k`,
`0 < σ`, and `0 < q`. -/
theorem deriv_radialFourierResponse_zero_eq_zero_iff
    {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq : 0 < q) :
    deriv (radialFourierResponse 0 k σ) q = 0 ↔
      neumannEigenvalue 0 k * Real.besselI 1 (σ ^ 2 * neumannEigenvalue 0 k * q) =
        q * (Real.besselI 0 (σ ^ 2 * neumannEigenvalue 0 k * q) - 1) := by
  rw [(hasDerivAt_radialFourierResponse_zero k σ q).deriv]
  set lam : ℝ := neumannEigenvalue 0 k
  set x : ℝ := σ ^ 2 * lam * q
  have hlam : 0 < lam := neumannEigenvalue_pos 0 hk
  have hx : 0 < x := by positivity
  have hpref : 2 * π * σ ^ 2 * Real.exp (-σ ^ 2 * (lam ^ 2 + q ^ 2) / 2) ≠ 0 := by positivity
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  rw [mul_eq_zero, or_iff_right hpref]
  have hfac : -σ ^ 2 * q * (Real.besselI 0 x - 1) + σ ^ 2 * lam * Real.besselI 1 x =
      σ ^ 2 * (lam * Real.besselI 1 x - q * (Real.besselI 0 x - 1)) := by ring
  rw [hfac, mul_eq_zero, or_iff_right hσ2, sub_eq_zero]

/-- Attainment of the peak radial Fourier response at a positive stationary point `q_star > 0`,
with `deriv (radialFourierResponse m k σ) q_star = 0` and
`peakNormConst m k σ = (radialFourierResponse m k σ q_star)⁻¹`. -/
theorem exists_stationary_point_radialFourierResponse (m : ℤ) {k : ℕ} (hk : 1 ≤ k)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ q_star : ℝ, 0 < q_star ∧
      IsMaxOn (fun q : ℝ ↦ |radialFourierResponse m k σ q|) (Set.Ici 0) q_star ∧
      deriv (radialFourierResponse m k σ) q_star = 0 ∧
      peakNormConst m k σ = (radialFourierResponse m k σ q_star)⁻¹ := by
  obtain ⟨q_star, hq_pos, hmax⟩ := exists_isMaxOn_abs_radialFourierResponse m hk hσ
  have hR_pos : 0 < radialFourierResponse m k σ q_star :=
    radialFourierResponse_pos m hk hσ hq_pos
  have hR_cont : ContinuousAt (radialFourierResponse m k σ) q_star :=
    (contDiff_radialFourierResponse m k σ).continuous.continuousAt
  have hev_pos : ∀ᶠ q in 𝓝 q_star, 0 < radialFourierResponse m k σ q :=
    hR_cont.eventually (lt_mem_nhds hR_pos)
  have hloc_abs : IsLocalMax (fun q : ℝ ↦ |radialFourierResponse m k σ q|) q_star :=
    hmax.isLocalMax (Ici_mem_nhds hq_pos)
  have hloc_R : IsLocalMax (radialFourierResponse m k σ) q_star := by
    refine hloc_abs.congr ?_
    filter_upwards [hev_pos] with q hq
    exact abs_of_pos hq
  have hderiv : deriv (radialFourierResponse m k σ) q_star = 0 := hloc_R.deriv_eq_zero
  have hpeak : peakNormConst m k σ = (radialFourierResponse m k σ q_star)⁻¹ := by
    rw [peakNormConst_def, peakResponseSup_eq_of_isMaxOn hq_pos.le hmax, abs_of_pos hR_pos]
  exact ⟨q_star, hq_pos, hmax, hderiv, hpeak⟩

/-- Peak frequency stationary-point equation for nonzero angular orders `m ≠ 0`. -/
theorem exists_stationary_point_eq_of_ne_zero {m : ℤ} (hm : m ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ q_star : ℝ, 0 < q_star ∧
      neumannEigenvalue m k * Real.besselI (m - 1) (σ ^ 2 * neumannEigenvalue m k * q_star) =
        Real.besselI m (σ ^ 2 * neumannEigenvalue m k * q_star) *
          (q_star + (m : ℝ) / (σ ^ 2 * q_star)) ∧
      peakNormConst m k σ = (radialFourierResponse m k σ q_star)⁻¹ := by
  obtain ⟨q_star, hq_pos, _, hderiv, hpeak⟩ :=
    exists_stationary_point_radialFourierResponse m hk hσ
  exact ⟨q_star, hq_pos,
    (deriv_radialFourierResponse_of_ne_zero_eq_zero_iff_sub hm hk hσ hq_pos).mp hderiv, hpeak⟩

/-- Peak frequency stationary-point equation for zeroth angular order `m = 0`. -/
theorem exists_stationary_point_eq_zero {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    ∃ q_star : ℝ, 0 < q_star ∧
      neumannEigenvalue 0 k * Real.besselI 1 (σ ^ 2 * neumannEigenvalue 0 k * q_star) =
        q_star * (Real.besselI 0 (σ ^ 2 * neumannEigenvalue 0 k * q_star) - 1) ∧
      peakNormConst 0 k σ = (radialFourierResponse 0 k σ q_star)⁻¹ := by
  obtain ⟨q_star, hq_pos, _, hderiv, hpeak⟩ :=
    exists_stationary_point_radialFourierResponse 0 hk hσ
  exact ⟨q_star, hq_pos,
    (deriv_radialFourierResponse_zero_eq_zero_iff hk hσ hq_pos).mp hderiv, hpeak⟩

end Papers.arxiv_2609_26537

end
