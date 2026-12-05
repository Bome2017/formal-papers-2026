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

public import Papers.arxiv_2605_25278.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Stochastic Damped Harmonic Oscillator Application

Complete formalization of Section 4.1 (`sec:sdho`) and Appendix D (`section:sdho_derivation`) of
`arXiv:2605.25278`:
1. **State-space matrices & PSD derivation**: `sdhoJacobian`, `sdhoNoiseMat`, `sdhoPSD`, the
   `(0, 0)` matrix spectral formula `sdhoPSD_matrix_entry` (`eq:psd_general_formula_sdho`,
   `eq:sdho_psd`), `(1 + ω²) sdhoPSD ∈ L¹`, and the `ζ = 0` boundary erratum (`sdhoPSD_zeta_zero`).
2. **All three damping regimes** (`eq:acf_underdamped`, `eq:acf_critical`, `eq:acf_overdamped`):
   exact Fourier transforms, Wiener–Khinchin cosine inversion, equipartition
   (`r(0) = temp / ω₀²`, `r'(0) = 0`, `-r''(0) = temp`), `C²` regularity, strict maximum
   `|r(t)| < r(0)`, decay, Geman & Piterbarg integrability, covariance kernel validity, local
   Lipschitz curvature, and genuine `C¹`-path Gaussian process realizations yielding finite-time
   exact variances and long-time Fano factor convergence.
3. **Damping-ratio independence of Rice mean rates** (`arxiv.tex:517`): `sdho_rice_rate_eq`.

## Main declarations

- `Papers.arxiv_2605_25278.sdhoJacobian`, `sdhoNoiseMat`, `sdhoPSD`
- `Papers.arxiv_2605_25278.sdhoPSD_matrix_entry`, `sdhoPSD_zeta_zero`
- `Papers.arxiv_2605_25278.integrable_sdhoPSD`, `integrable_sq_mul_sdhoPSD`,
  `integrable_one_add_sq_mul_sdhoPSD`
- `Papers.arxiv_2605_25278.sdhoUnderdampedACF`, `fourier_sdhoUnderdampedACF`,
  `sdhoUnderdampedACF_eq_fourierInv`, `sdhoUnderdampedACF_properties`,
  `exists_sdhoUnderdamped_process`
- `Papers.arxiv_2605_25278.sdhoCriticalACF`, `fourier_sdhoCriticalACF`,
  `sdhoCriticalACF_eq_fourierInv`, `sdhoCriticalACF_properties`, `exists_sdhoCritical_process`
- `Papers.arxiv_2605_25278.sdhoOverdampedACF`, `fourier_sdhoOverdampedACF`,
  `sdhoOverdampedACF_eq_fourierInv`, `sdhoOverdampedACF_properties`,
  `exists_sdhoOverdamped_process`
- `Papers.arxiv_2605_25278.sdho_rice_rate_eq`

## Source correspondence

- `arxiv.tex` (`arXiv:2605.25278`):
  `sec:sdho`, `eq:sdho_sde`, `eq:acf_underdamped`, `eq:acf_critical`, `eq:acf_overdamped`,
  `section:sdho_derivation`, `eq:sdho_sde_2d`, `eq:sdho_matrices`,
  `eq:psd_general_formula_sdho`, `eq:sdho_psd`, `eq:acf_ift_sdho`.

## Formalization Notes

- `eq:sdho_sde` (`arxiv.tex:475-478`, `arXiv:2605.25278`): the text
  states `ζ ≥ 0` and claims that the stationary position `x(t)` has variance `r_x(0) = temp / ω₀²`
  in all damping regimes. At `ζ = 0`, the fluctuation–dissipation noise amplitude
  `√(4 ζ ω₀ temp)` vanishes identically, so `sdhoNoiseMat ω₀ 0 temp = 0`,
  `sdhoPSD ω₀ 0 temp ω = 0` for all `ω`, and the Wiener–Khinchin inverse Fourier integral vanishes
  identically (`0 ≠ temp / ω₀²` whenever `0 < ω₀` and `0 < temp`), as proved in
  `sdhoPSD_zeta_zero`. The three stationary regimes require `ζ > 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology Matrix FourierTransform

namespace Papers.arxiv_2605_25278

/-! ### 1. SDHO State-Space Matrices, Power Spectral Density, and `ζ = 0` Erratum -/

section StateSpacePSD

/-- Jacobian matrix `J` of the 2D SDHO state-space SDE (`eq:sdho_matrices`). -/
def sdhoJacobian (ω₀ ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -(ω₀ ^ 2), -(2 * ζ * ω₀)]

/-- Unfolding characterization of `sdhoJacobian`. -/
theorem sdhoJacobian_def (ω₀ ζ : ℝ) :
    sdhoJacobian ω₀ ζ = !![0, 1; -(ω₀ ^ 2), -(2 * ζ * ω₀)] := by rfl

/-- Noise diffusion matrix `L` of the 2D SDHO state-space SDE (`eq:sdho_matrices`). -/
def sdhoNoiseMat (ω₀ ζ temp : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, √(4 * ζ * ω₀ * temp)]

/-- Unfolding characterization of `sdhoNoiseMat`. -/
theorem sdhoNoiseMat_def (ω₀ ζ temp : ℝ) :
    sdhoNoiseMat ω₀ ζ temp = !![0, 0; 0, √(4 * ζ * ω₀ * temp)] := by rfl

/-- Position power spectral density `S_x(ω)` of the SDHO (`eq:sdho_psd`). -/
def sdhoPSD (ω₀ ζ temp ω : ℝ) : ℝ :=
  4 * ζ * ω₀ * temp / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2)

/-- Unfolding characterization of `sdhoPSD`. -/
theorem sdhoPSD_def (ω₀ ζ temp ω : ℝ) :
    sdhoPSD ω₀ ζ temp ω =
      4 * ζ * ω₀ * temp / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2) := by rfl

private lemma sdhoPSD_denom_pos {ω₀ ζ : ℝ} (hω₀ : 0 < ω₀) (hζ : 0 < ζ) (ω : ℝ) :
    0 < (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2 := by
  by_cases hω : ω = 0
  · subst hω; simp only [zero_pow two_ne_zero, sub_zero, mul_zero, add_zero]; positivity
  · linarith [sq_nonneg (ω₀ ^ 2 - ω ^ 2), sq_pos_of_ne_zero (mul_ne_zero (by positivity) hω :
      2 * ζ * ω₀ * ω ≠ 0)]

private lemma continuous_sdhoPSD {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ : 0 < ζ) :
    Continuous (sdhoPSD ω₀ ζ temp) := by
  change Continuous (fun ω ↦ sdhoPSD ω₀ ζ temp ω)
  simp_rw [sdhoPSD_def]
  exact continuous_const.div (by fun_prop) fun ω ↦ (sdhoPSD_denom_pos hω₀ hζ ω).ne'

/-- Strict positivity of `sdhoPSD` for `0 < ω₀`, `0 < ζ`, `0 < temp`. -/
theorem sdhoPSD_pos {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ : 0 < ζ) (htemp : 0 < temp) (ω : ℝ) :
    0 < sdhoPSD ω₀ ζ temp ω := by
  rw [sdhoPSD_def]; exact div_pos (by positivity) (sdhoPSD_denom_pos hω₀ hζ ω)

/-- Nonnegativity of `sdhoPSD` for `0 ≤ ω₀`, `0 ≤ ζ`, `0 ≤ temp`. -/
theorem sdhoPSD_nonneg {ω₀ ζ temp : ℝ} (hω₀ : 0 ≤ ω₀) (hζ : 0 ≤ ζ) (htemp : 0 ≤ temp) (ω : ℝ) :
    0 ≤ sdhoPSD ω₀ ζ temp ω := by
  rw [sdhoPSD_def]; exact div_nonneg (by positivity) (by positivity)

/-- **State-space PSD matrix identity (`eq:psd_general_formula_sdho`, `eq:sdho_psd`)**:
extracting the `(0, 0)` component of `(iωI - J)⁻¹ L Lᵀ (-iωI - J)⁻ᵀ` yields `sdhoPSD ω₀ ζ temp ω`
for `0 < ω₀`, `0 < ζ`, and `0 ≤ temp`. -/
theorem sdhoPSD_matrix_entry {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ : 0 < ζ) (htemp : 0 ≤ temp)
    (ω : ℝ) :
    let Jc : Matrix (Fin 2) (Fin 2) ℂ := (sdhoJacobian ω₀ ζ).map Complex.ofReal
    let Lc : Matrix (Fin 2) (Fin 2) ℂ := (sdhoNoiseMat ω₀ ζ temp).map Complex.ofReal
    let A : Matrix (Fin 2) (Fin 2) ℂ := (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Jc
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      (-(Complex.I * (ω : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Jc
    (A⁻¹ * Lc * Lcᵀ * (B⁻¹)ᵀ) 0 0 = (sdhoPSD ω₀ ζ temp ω : ℂ) := by
  dsimp only
  let Jc : Matrix (Fin 2) (Fin 2) ℂ := (sdhoJacobian ω₀ ζ).map Complex.ofReal
  let Lc : Matrix (Fin 2) (Fin 2) ℂ := (sdhoNoiseMat ω₀ ζ temp).map Complex.ofReal
  let A : Matrix (Fin 2) (Fin 2) ℂ := (Complex.I * (ω : ℂ)) • 1 - Jc
  let B : Matrix (Fin 2) (Fin 2) ℂ := (-(Complex.I * (ω : ℂ))) • 1 - Jc
  let d₁ : ℂ := ((ω₀ ^ 2 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * ζ * ω₀ * ω : ℝ) : ℂ)
  let d₂ : ℂ := ((ω₀ ^ 2 - ω ^ 2 : ℝ) : ℂ) - Complex.I * ((2 * ζ * ω₀ * ω : ℝ) : ℂ)
  have hd_prod : d₁ * d₂ = (((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2 : ℝ) : ℂ) := by
    dsimp only [d₁, d₂]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hd_prod_ne : d₁ * d₂ ≠ 0 := by
    rw [hd_prod]; exact Complex.ofReal_ne_zero.mpr (sdhoPSD_denom_pos hω₀ hζ ω).ne'
  have hd₁ : d₁ ≠ 0 := left_ne_zero_of_mul hd_prod_ne
  have hd₂ : d₂ ≠ 0 := right_ne_zero_of_mul hd_prod_ne
  let Ainv : Matrix (Fin 2) (Fin 2) ℂ :=
    d₁⁻¹ • !![Complex.I * (ω : ℂ) + (2 * ζ * ω₀ : ℝ), 1; -((ω₀ ^ 2 : ℝ) : ℂ), Complex.I * (ω : ℂ)]
  let Binv : Matrix (Fin 2) (Fin 2) ℂ :=
    d₂⁻¹ • !![-(Complex.I * (ω : ℂ)) + (2 * ζ * ω₀ : ℝ), 1;
      -((ω₀ ^ 2 : ℝ) : ℂ), -(Complex.I * (ω : ℂ))]
  have hAinv : A⁻¹ = Ainv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Ainv, Jc, sdhoJacobian_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hd₁] <;> dsimp only [d₁] <;> push_cast <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  have hBinv : B⁻¹ = Binv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Binv, Jc, sdhoJacobian_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hd₂] <;> dsimp only [d₂] <;> push_cast <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  rw [hAinv, hBinv]
  have hsq : ((√(4 * ζ * ω₀ * temp) : ℝ) : ℂ) * ((√(4 * ζ * ω₀ * temp) : ℝ) : ℂ) =
      ((4 * ζ * ω₀ * temp : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp only [Ainv, Binv, sdhoNoiseMat_def, sdhoPSD_def, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero,
    mul_zero, zero_mul, add_zero, zero_add, mul_one]
  rw [show d₁⁻¹ * ((√(4 * ζ * ω₀ * temp) : ℝ) : ℂ) * ((√(4 * ζ * ω₀ * temp) : ℝ) : ℂ) * d₂⁻¹ =
      ((√(4 * ζ * ω₀ * temp) : ℝ) : ℂ) * ((√(4 * ζ * ω₀ * temp) : ℝ) : ℂ) / (d₁ * d₂) by
    field_simp [hd₁, hd₂], hsq, hd_prod, Complex.ofReal_div]

private lemma sdhoPSD_denom_lower_bound {ω₀ ζ : ℝ} (hω₀ : 0 < ω₀) (hζ : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω : ℝ,
      δ * (1 + ω ^ 2) ^ 2 ≤ (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2 := by
  let lam : ℝ := min (1 / 2) (2 * ζ ^ 2)
  let mu : ℝ := min 1 (ω₀ ^ 4)
  have hlam : 0 < lam := lt_min (by norm_num) (by positivity)
  have hmu : 0 < mu := lt_min one_pos (by positivity)
  refine ⟨lam * mu / 2, by positivity, fun ω ↦ ?_⟩
  have h1 : 0 ≤ 1 - lam := by linarith [min_le_left (1 / 2 : ℝ) (2 * ζ ^ 2)]
  have h2 : 0 ≤ 4 * ζ ^ 2 - 2 * lam := by linarith [min_le_right (1 / 2 : ℝ) (2 * ζ ^ 2)]
  have hstep1 : lam * (ω ^ 4 + ω₀ ^ 4) ≤ (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2 := by
    have hdiff : (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2 - lam * (ω ^ 4 + ω₀ ^ 4) =
        (1 - lam) * (ω₀ ^ 2 - ω ^ 2) ^ 2 + (4 * ζ ^ 2 - 2 * lam) * (ω₀ ^ 2 * ω ^ 2) := by ring
    linarith [show 0 ≤ (1 - lam) * (ω₀ ^ 2 - ω ^ 2) ^ 2 +
      (4 * ζ ^ 2 - 2 * lam) * (ω₀ ^ 2 * ω ^ 2) by positivity]
  have hstep2 : (mu / 2) * (1 + ω ^ 2) ^ 2 ≤ ω ^ 4 + ω₀ ^ 4 := by
    nlinarith [sq_nonneg (ω ^ 2 - 1), sq_nonneg (ω ^ 2),
      min_le_left (1 : ℝ) (ω₀ ^ 4), min_le_right (1 : ℝ) (ω₀ ^ 4)]
  nlinarith

/-- `(1 + ω²) sdhoPSD ω₀ ζ temp ω` is integrable on `ℝ` for `0 < ω₀`, `0 < ζ`, `0 ≤ temp`. -/
theorem integrable_one_add_sq_mul_sdhoPSD {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ : 0 < ζ)
    (htemp : 0 ≤ temp) :
    Integrable (fun ω : ℝ ↦ (1 + ω ^ 2) * sdhoPSD ω₀ ζ temp ω) := by
  obtain ⟨δ, hδ, hlb⟩ := sdhoPSD_denom_lower_bound hω₀ hζ
  let C : ℝ := 4 * ζ * ω₀ * temp / δ
  have hcont : Continuous (fun ω : ℝ ↦ (1 + ω ^ 2) * sdhoPSD ω₀ ζ temp ω) :=
    (continuous_const.add (continuous_pow 2)).mul (continuous_sdhoPSD hω₀ hζ)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  have h1w : 0 < 1 + ω ^ 2 := by positivity
  have hden := sdhoPSD_denom_pos hω₀ hζ ω
  rw [Real.norm_of_nonneg (mul_nonneg h1w.le (sdhoPSD_nonneg hω₀.le hζ.le htemp ω)), sdhoPSD_def]
  have hle : 4 * ζ * ω₀ * temp / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2) ≤
      C / (1 + ω ^ 2) ^ 2 := by
    rw [div_le_div_iff₀ hden (pow_pos h1w 2)]
    calc 4 * ζ * ω₀ * temp * (1 + ω ^ 2) ^ 2 = C * (δ * (1 + ω ^ 2) ^ 2) := by
          dsimp only [C]; field_simp [hδ.ne']
      _ ≤ C * ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2) :=
          mul_le_mul_of_nonneg_left (hlb ω) (by positivity)
  calc (1 + ω ^ 2) * (4 * ζ * ω₀ * temp / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2))
      ≤ (1 + ω ^ 2) * (C / (1 + ω ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hle h1w.le
    _ = C * (1 + ω ^ 2)⁻¹ := by field_simp [h1w.ne']

/-- `sdhoPSD ω₀ ζ temp` is integrable on `ℝ` for `0 < ω₀`, `0 < ζ`, `0 ≤ temp`. -/
theorem integrable_sdhoPSD {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ : 0 < ζ) (htemp : 0 ≤ temp) :
    Integrable (sdhoPSD ω₀ ζ temp) := by
  refine (integrable_one_add_sq_mul_sdhoPSD hω₀ hζ htemp).mono'
    (continuous_sdhoPSD hω₀ hζ).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sdhoPSD_nonneg hω₀.le hζ.le htemp ω)]
  exact le_mul_of_one_le_left (sdhoPSD_nonneg hω₀.le hζ.le htemp ω) (by nlinarith [sq_nonneg ω])

/-- `ω ↦ ω ^ 2 * sdhoPSD ω₀ ζ temp ω` is integrable on `ℝ` for `0 < ω₀`, `0 < ζ`, `0 ≤ temp`. -/
theorem integrable_sq_mul_sdhoPSD {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ : 0 < ζ) (htemp : 0 ≤ temp) :
    Integrable (fun ω : ℝ ↦ ω ^ 2 * sdhoPSD ω₀ ζ temp ω) := by
  refine (integrable_one_add_sq_mul_sdhoPSD hω₀ hζ htemp).mono'
    ((continuous_pow 2).mul (continuous_sdhoPSD hω₀ hζ)).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg ω) (sdhoPSD_nonneg hω₀.le hζ.le htemp ω))]
  exact mul_le_mul_of_nonneg_right (by linarith) (sdhoPSD_nonneg hω₀.le hζ.le htemp ω)

/-- **Erratum at `ζ = 0` (`eq:sdho_sde`, `arxiv.tex:475-478`)**: setting `ζ = 0` makes the
fluctuation–dissipation noise matrix `sdhoNoiseMat` and power spectral density `sdhoPSD` vanish
identically, so the Wiener–Khinchin inverse Fourier integral is identically zero and cannot equal
`temp / ω₀ ^ 2 > 0`. -/
theorem sdhoPSD_zeta_zero (ω₀ temp : ℝ) :
    sdhoNoiseMat ω₀ 0 temp = 0 ∧
      (∀ ω : ℝ, sdhoPSD ω₀ 0 temp ω = 0) ∧
      (∀ t : ℝ, (2 * Real.pi)⁻¹ * ∫ ω : ℝ, sdhoPSD ω₀ 0 temp ω * Real.cos (ω * t) = 0) ∧
      (0 < ω₀ → 0 < temp → (0 : ℝ) ≠ temp / ω₀ ^ 2) := by
  refine ⟨?_, fun ω ↦ by simp [sdhoPSD_def], fun t ↦ by simp [sdhoPSD_def],
    fun hω₀ htemp ↦ (div_pos htemp (sq_pos_of_pos hω₀)).ne⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [sdhoNoiseMat_def]

end StateSpacePSD

/-! ### 2. Shared Spectral Strict-Maximum, Reflected-ACF, and Realization Helpers -/

section SharedHelpers

private lemma abs_lt_zero_of_pos_psd {r S : ℝ → ℝ} (hS_cont : Continuous S)
    (hS_pos : ∀ ω, 0 < S ω) (hS_int : Integrable S) {c : ℝ} (hc : 0 < c)
    (hr : ∀ t, r t = c * ∫ ω, S ω * Real.cos (ω * t)) {t : ℝ} (ht : t ≠ 0) :
    |r t| < r 0 := by
  have hcos_int : ∀ x : ℝ, Integrable (fun ω ↦ S ω * Real.cos (ω * x)) := fun x ↦
    hS_int.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hint_pos : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f → (∀ ω, 0 ≤ f ω) →
      (∃ ω, 0 < f ω) → 0 < ∫ ω, f ω := fun {f} hf_c hf_i hf_nn ⟨ω₀, hω₀⟩ ↦ by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hf_nn hf_i]
    exact lt_of_lt_of_le ((isOpen_lt continuous_const hf_c).measure_pos volume ⟨ω₀, hω₀⟩)
      (measure_mono fun ω hω ↦ ne_of_gt hω)
  have hr0_eq : r 0 = c * ∫ ω, S ω := by rw [hr 0]; simp only [mul_zero, Real.cos_zero, mul_one]
  have hsub : 0 < r 0 - r t := by
    rw [hr0_eq, hr t, ← mul_sub, ← integral_sub hS_int (hcos_int t)]
    refine mul_pos hc (hint_pos (by fun_prop) (hS_int.sub (hcos_int t))
      (fun ω ↦ by linarith [mul_le_of_le_one_right (hS_pos ω).le (Real.cos_le_one (ω * t))])
      ⟨Real.pi / t, by
        rw [div_mul_cancel₀ Real.pi ht, Real.cos_pi]; linarith [hS_pos (Real.pi / t)]⟩)
  have hadd : 0 < r 0 + r t := by
    rw [hr0_eq, hr t, ← mul_add, ← integral_add hS_int (hcos_int t)]
    refine mul_pos hc (hint_pos (by fun_prop) (hS_int.add (hcos_int t))
      (fun ω ↦ by linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (ω * t)) (hS_pos ω).le])
      ⟨0, by simp only [zero_mul, Real.cos_zero, mul_one]; linarith [hS_pos 0]⟩)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma sdho_properties_of_reflected {ω₀ ζ temp a C : ℝ} (hω₀ : 0 < ω₀) (hζ : 0 < ζ)
    (htemp : 0 < temp) (ha : 0 < a) {r g : ℝ → ℝ} (hr_eq : r = fun t ↦ g |t|)
    (hg3 : ContDiff ℝ 3 g) (hg0 : g 0 = temp / ω₀ ^ 2) (hdg0 : deriv g 0 = 0)
    (hd2g0 : -deriv^[2] g 0 = temp)
    (hr_spec : ∀ t, r t = (2 * Real.pi)⁻¹ * ∫ ω, sdhoPSD ω₀ ζ temp ω * Real.cos (ω * t))
    (hbd : ∀ t > 0, |g t| + |deriv g t| + |deriv^[2] g t| ≤ C * (1 + t) * Real.exp (-a * t)) :
    ContDiff ℝ 2 r ∧ r 0 = temp / ω₀ ^ 2 ∧ deriv r 0 = 0 ∧ -deriv^[2] r 0 = temp ∧
      (∀ t ≠ 0, |r t| < r 0) ∧ Tendsto r atTop (𝓝 0) ∧
      IsGemanIntegrable r 1 ∧ IsPiterbargIntegrable r ∧
      IsCovarianceKernel (statKernel r) ∧
      (∀ K : ℕ, ∃ C : ℝ, ∀ h ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)),
        |deriv^[2] r h - deriv^[2] r 0| ≤ C * |h|) := by
  obtain ⟨hr2, hdr_eq, hd2r_eq⟩ := contDiff_two_comp_abs (hg3.of_le (by norm_num)) hdg0
  rw [← hr_eq] at hr2 hdr_eq hd2r_eq
  have hr_bd_all : ∀ t > 0,
      |r t| + |deriv r t| + |deriv^[2] r t| ≤ C * (1 + t) * Real.exp (-a * t) := fun t ht ↦ by
    rw [congrFun hr_eq t, abs_of_pos ht, hdr_eq t, ite_eq_left_iff.mpr fun h ↦ (h ht.le).elim,
      hd2r_eq t, abs_of_pos ht]
    exact hbd t ht
  have h1 : Tendsto (fun t : ℝ ↦ C * Real.exp (-a * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr ha))).const_mul C
  have h2 : Tendsto (fun t : ℝ ↦ C * (t ^ (1 : ℝ) * Real.exp (-a * t))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).const_mul C
  have hsum : Tendsto (fun t : ℝ ↦ C * (1 + t) * Real.exp (-a * t)) atTop (𝓝 0) := by
    refine (by simpa using h1.add h2 : Tendsto (fun t : ℝ ↦
      C * Real.exp (-a * t) + C * (t ^ (1 : ℝ) * Real.exp (-a * t))) atTop (𝓝 0)).congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t _; simp only [Real.rpow_one]; ring
  have htend : Tendsto r atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hsum (.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    linarith [abs_nonneg (deriv r t), abs_nonneg (deriv^[2] r t), hr_bd_all t ht]
  have hpit : IsPiterbargIntegrable r := by
    rw [isPiterbargIntegrable_iff]
    have hdr_c : Continuous (deriv r) := hr2.continuous_deriv (by norm_num)
    have hd2r_c : Continuous (deriv^[2] r) := by
      simpa [iteratedDeriv_eq_iterate] using hr2.continuous_iteratedDeriv' 2
    have hcont : Continuous (fun t : ℝ ↦ t * (|r t| + |deriv r t| + |deriv^[2] r t|)) :=
      continuous_id.mul ((hr2.continuous.abs.add hdr_c.abs).add hd2r_c.abs)
    have hdom : IntegrableOn (fun t : ℝ ↦
        C * (t ^ 1 * Real.exp (-(a * t)) + t ^ 2 * Real.exp (-(a * t)))) (Set.Ioi 0) volume :=
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 ha).add
        (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2 ha)).const_mul C
    refine hdom.mono' hcont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ht.le (by positivity))]
    calc t * (|r t| + |deriv r t| + |deriv^[2] r t|)
        ≤ t * (C * (1 + t) * Real.exp (-a * t)) := mul_le_mul_of_nonneg_left (hr_bd_all t ht) ht.le
      _ = C * (t ^ 1 * Real.exp (-(a * t)) + t ^ 2 * Real.exp (-(a * t))) := by rw [neg_mul]; ring
  exact ⟨hr2, by rw [congrFun hr_eq 0, abs_zero, hg0], by simp [hdr_eq 0, hdg0],
    by rw [hd2r_eq 0, abs_zero, hd2g0],
    fun t ht ↦ abs_lt_zero_of_pos_psd (continuous_sdhoPSD hω₀ hζ) (sdhoPSD_pos hω₀ hζ htemp)
      (integrable_sdhoPSD hω₀ hζ htemp.le) (by positivity) hr_spec ht,
    htend, hr_eq ▸ isGemanIntegrable_comp_abs hg3 hdg0 one_pos, hpit,
    isCovarianceKernel_statKernel_of_nonneg_psd (sdhoPSD_nonneg hω₀.le hζ.le htemp.le)
      (integrable_sdhoPSD hω₀ hζ htemp.le) (by positivity) hr_spec,
    hr_eq ▸ localLipschitz_deriv2_comp_abs hg3 hdg0⟩

private lemma exists_sdho_process_of_spectral {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ : 0 < ζ)
    (htemp : 0 < temp) {r : ℝ → ℝ} (hr0 : r 0 = temp / ω₀ ^ 2)
    (hd2r0 : -deriv^[2] r 0 = temp) (hr_cd2 : ContDiff ℝ 2 r)
    (hr_spec : ∀ t, r t = (2 * Real.pi)⁻¹ * ∫ ω, sdhoPSD ω₀ ζ temp ω * Real.cos (ω * t))
    (hr_lt : ∀ s ≠ 0, |r s| < r 0) (hr_tendsto : Tendsto r atTop (𝓝 0))
    (hr_lip : ∀ K : ℕ, ∃ C : ℝ, ∀ h ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)),
      |deriv^[2] r h - deriv^[2] r 0| ≤ C * |h|)
    (hgeman : IsGemanIntegrable r 1) (hpit : IsPiterbargIntegrable r) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsStationaryCenteredGaussianProcess X P r ∧
      (∀ ω, ContDiff ℝ 1 (X · ω)) ∧
      (∀ u : ℝ, ∀ T : ℝ, 0 < T →
        ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
          T * ((2 * Real.pi)⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
          T * ((2 * Real.pi)⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) +
            2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandUpcrossing r u t ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] =
          T * (Real.pi⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) +
            2 * T * ∫ t in Set.Ioc 0 T, (1 - t / T) * integrandCrossing r u t) ∧
      (∀ u : ℝ,
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦
                (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
          atTop (𝓝 (fanoUpcrossing r u)) ∧
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
          atTop (𝓝 (fanoCrossing r u))) := by
  obtain ⟨Ω, _, P, X, hP, hX, hpath_cd⟩ :=
    exists_smooth_stationaryCenteredGaussianProcess_of_nonneg_psd
      (sdhoPSD_nonneg hω₀.le hζ.le htemp.le) (integrable_sdhoPSD hω₀ hζ htemp.le)
      (integrable_sq_mul_sdhoPSD hω₀ hζ htemp.le) (by positivity) hr_spec hr_lip
  have hr_pos : 0 < r 0 := by rw [hr0]; positivity
  have hnt : Nontrivial Ω := by
    by_contra hns; rw [not_nontrivial_iff_subsingleton] at hns
    obtain ⟨ω₁⟩ := nonempty_of_isProbabilityMeasure P
    have hconst : ∀ ω, X 0 ω = X 0 ω₁ := fun ω ↦ congrArg (X 0) (Subsingleton.elim ω ω₁)
    have hx0 : X 0 ω₁ = 0 := by
      have hi := hX.integral_eq_zero 0; simp_rw [hconst] at hi; simpa using hi
    have hzero : r 0 = 0 := by
      have hc := hX.cov_sub 0 0; simp only [sub_self] at hc; rw [← hc]
      exact integral_eq_zero_of_ae (.of_forall fun ω ↦ by simp [hconst ω, hx0])
    linarith
  have hsqrt : √((-deriv^[2] r 0) / r 0) = ω₀ := by
    rw [hd2r0, hr0, div_div_eq_mul_div, mul_div_cancel_left₀ _ htemp.ne', Real.sqrt_sq hω₀.le]
  have hexp : ∀ u : ℝ, -u ^ 2 / (2 * r 0) = -u ^ 2 * ω₀ ^ 2 / (2 * temp) := fun u ↦ by
    rw [hr0]; field_simp [hω₀.ne', htemp.ne']
  have hpath : ∀ ω, ContDiffOn ℝ 1 (X · ω) Set.univ := fun ω ↦ (hpath_cd ω).contDiffOn
  refine ⟨Ω, inferInstance, hnt, P, X, hP, hX, hpath_cd, fun u T hT ↦ ?_, fun u ↦ ?_⟩
  · have hmean := expected_ncard_upcrossing_Ioc_eq hX hr_cd2 hr_pos hr_lt isOpen_univ
      (Set.subset_univ _) hpath hT.le u
    have hvar_up := variance_ncard_upcrossing_Ioc_eq_exact hX hr_cd2 hr_pos hr_lt hr_tendsto
      isOpen_univ (Set.subset_univ _) hpath one_pos hgeman hT u
    have hvar_cr := variance_ncard_levelSet_Ioc_eq_exact hX hr_cd2 hr_pos hr_lt hr_tendsto
      isOpen_univ (Set.subset_univ _) hpath one_pos hgeman hT u
    rw [hsqrt, hexp u] at hmean hvar_up hvar_cr
    exact ⟨hmean, hvar_up, hvar_cr⟩
  · exact ⟨tendsto_variance_div_expected_upcrossing_of_piterbarg hX hr_cd2 hr_pos hr_lt isOpen_univ
      (Set.subset_univ _) hpath one_pos hgeman hpit u,
      tendsto_variance_div_expected_levelSet_of_piterbarg hX hr_cd2 hr_pos hr_lt isOpen_univ
        (Set.subset_univ _) hpath one_pos hgeman hpit u⟩

end SharedHelpers

/-! ### 3. Underdamped SDHO (`0 < ζ < 1`, `eq:acf_underdamped`) -/

section Underdamped

/-- Underdamped SDHO autocorrelation function (`0 < ζ < 1`, `eq:acf_underdamped`). -/
def sdhoUnderdampedACF (ω₀ ζ temp t : ℝ) : ℝ :=
  (temp / ω₀ ^ 2) * Real.exp (-(ζ * ω₀) * |t|) *
    (Real.cos (ω₀ * √(1 - ζ ^ 2) * |t|) +
      (ζ / √(1 - ζ ^ 2)) * Real.sin (ω₀ * √(1 - ζ ^ 2) * |t|))

/-- Unfolding characterization of `sdhoUnderdampedACF`. -/
theorem sdhoUnderdampedACF_def (ω₀ ζ temp t : ℝ) :
    sdhoUnderdampedACF ω₀ ζ temp t =
      (temp / ω₀ ^ 2) * Real.exp (-(ζ * ω₀) * |t|) *
        (Real.cos (ω₀ * √(1 - ζ ^ 2) * |t|) +
          (ζ / √(1 - ζ ^ 2)) * Real.sin (ω₀ * √(1 - ζ ^ 2) * |t|)) := by rfl

/-- Exact Fourier transform of the underdamped SDHO autocorrelation (`eq:acf_underdamped`,
`eq:sdho_psd`). -/
theorem fourier_sdhoUnderdampedACF {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (sdhoUnderdampedACF ω₀ ζ temp t : ℂ)) ξ =
      (sdhoPSD ω₀ ζ temp (2 * Real.pi * ξ) : ℂ) := by
  let a : ℝ := ζ * ω₀; let s : ℝ := √(1 - ζ ^ 2); let d : ℝ := ω₀ * s; let c : ℝ := ζ / s
  have h1z : 0 < 1 - ζ ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1z
  have hs_sq : s ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt h1z.le
  have hF := fourier_exp_neg_mul_abs_mul_cos_add_sin (a := a) (d := d) (c := c) (mul_pos hζ0 hω₀) ξ
  have hscale : 𝓕 (fun t : ℝ ↦ (sdhoUnderdampedACF ω₀ ζ temp t : ℂ)) ξ =
      ((temp / ω₀ ^ 2 : ℝ) : ℂ) *
        𝓕 (fun t : ℝ ↦
          (Real.exp (-a * |t|) * (Real.cos (d * |t|) + c * Real.sin (d * |t|)) : ℂ)) ξ := by
    simp_rw [Real.fourier_eq', sdhoUnderdampedACF_def, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t ↦ by dsimp only [a, d, c, s]; push_cast; ring)
  rw [hscale, hF, ← Complex.ofReal_mul, sdhoPSD_def]
  congr 1
  have hcd : c * d = a := by dsimp only [a, d, c]; field_simp [hs_pos.ne']
  have had : a ^ 2 + d ^ 2 = ω₀ ^ 2 := by dsimp only [a, d]; rw [mul_pow, mul_pow, hs_sq]; ring
  rw [hcd, had, show (ω₀ ^ 2 - (2 * Real.pi * ξ) ^ 2) ^ 2 + 4 * a ^ 2 * (2 * Real.pi * ξ) ^ 2 =
    (ω₀ ^ 2 - (2 * Real.pi * ξ) ^ 2) ^ 2 + (2 * ζ * ω₀ * (2 * Real.pi * ξ)) ^ 2 by
      dsimp only [a]; ring]
  field_simp [hω₀.ne']; dsimp only [a]; ring

/-- Wiener–Khinchin cosine spectral inversion for the underdamped SDHO (`eq:acf_ift_sdho`). -/
theorem sdhoUnderdampedACF_eq_fourierInv {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) (htemp : 0 ≤ temp) (t : ℝ) :
    sdhoUnderdampedACF ω₀ ζ temp t =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, sdhoPSD ω₀ ζ temp ω * Real.cos (ω * t) := by
  have ha : 0 < ζ * ω₀ := mul_pos hζ0 hω₀
  have hcont : Continuous (sdhoUnderdampedACF ω₀ ζ temp) := by
    change Continuous (fun x ↦ sdhoUnderdampedACF ω₀ ζ temp x)
    simp_rw [sdhoUnderdampedACF_def]; fun_prop
  have hint : Integrable (sdhoUnderdampedACF ω₀ ζ temp) := by
    let C : ℝ := |temp / ω₀ ^ 2| * (1 + |ζ / √(1 - ζ ^ 2)|)
    refine ((TauCeti.integrable_exp_neg_mul_abs ha).const_mul C).mono'
      hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, sdhoUnderdampedACF_def, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), neg_mul]
    have htrig : |Real.cos (ω₀ * √(1 - ζ ^ 2) * |x|) +
        (ζ / √(1 - ζ ^ 2)) * Real.sin (ω₀ * √(1 - ζ ^ 2) * |x|)| ≤
        1 + |ζ / √(1 - ζ ^ 2)| :=
      (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _)
        (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)))
    calc |temp / ω₀ ^ 2| * Real.exp (-(ζ * ω₀ * |x|)) *
          |Real.cos (ω₀ * √(1 - ζ ^ 2) * |x|) +
            (ζ / √(1 - ζ ^ 2)) * Real.sin (ω₀ * √(1 - ζ ^ 2) * |x|)|
        ≤ |temp / ω₀ ^ 2| * Real.exp (-(ζ * ω₀ * |x|)) * (1 + |ζ / √(1 - ζ ^ 2)|) :=
          mul_le_mul_of_nonneg_left htrig (by positivity)
      _ = C * Real.exp (-(ζ * ω₀ * |x|)) := by dsimp only [C]; ring
  exact (acf_eq_fourierInv_of_fourier hcont hint (integrable_sdhoPSD hω₀ hζ0 htemp)
    (fourier_sdhoUnderdampedACF hω₀ hζ0 hζ1) t).2

/-- Full analytic properties of the underdamped SDHO autocorrelation (`0 < ζ < 1`). -/
theorem sdhoUnderdampedACF_properties {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (htemp : 0 < temp) :
    ContDiff ℝ 2 (sdhoUnderdampedACF ω₀ ζ temp) ∧
      sdhoUnderdampedACF ω₀ ζ temp 0 = temp / ω₀ ^ 2 ∧
      deriv (sdhoUnderdampedACF ω₀ ζ temp) 0 = 0 ∧
      -deriv^[2] (sdhoUnderdampedACF ω₀ ζ temp) 0 = temp ∧
      (∀ t ≠ 0, |sdhoUnderdampedACF ω₀ ζ temp t| < sdhoUnderdampedACF ω₀ ζ temp 0) ∧
      Tendsto (sdhoUnderdampedACF ω₀ ζ temp) atTop (𝓝 0) ∧
      IsGemanIntegrable (sdhoUnderdampedACF ω₀ ζ temp) 1 ∧
      IsPiterbargIntegrable (sdhoUnderdampedACF ω₀ ζ temp) ∧
      IsCovarianceKernel (statKernel (sdhoUnderdampedACF ω₀ ζ temp)) ∧
      (∀ K : ℕ, ∃ C : ℝ, ∀ h ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)),
        |deriv^[2] (sdhoUnderdampedACF ω₀ ζ temp) h -
          deriv^[2] (sdhoUnderdampedACF ω₀ ζ temp) 0| ≤ C * |h|) := by
  let a : ℝ := ζ * ω₀; let s : ℝ := √(1 - ζ ^ 2); let d : ℝ := ω₀ * s; let c : ℝ := ζ / s
  have h1z : 0 < 1 - ζ ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1z
  have hs_sq : s ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt h1z.le
  let g : ℝ → ℝ := fun t ↦
    (temp / ω₀ ^ 2) * Real.exp (-a * t) * (Real.cos (d * t) + c * Real.sin (d * t))
  have hdg : ∀ t : ℝ, HasDerivAt g (-(temp / (ω₀ * s)) * Real.exp (-a * t) * Real.sin (d * t)) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
      have hc1 : HasDerivAt (fun x : ℝ ↦ Real.cos (d * x)) (-Real.sin (d * t) * d) t := by
        simpa using ((hasDerivAt_id t).const_mul d).cos
      have hs1 : HasDerivAt (fun x : ℝ ↦ Real.sin (d * x)) (Real.cos (d * t) * d) t := by
        simpa using ((hasDerivAt_id t).const_mul d).sin
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos (d * x) + c * Real.sin (d * x))
          (-d * Real.sin (d * t) + c * (d * Real.cos (d * t))) t := by
        convert hc1.add (hs1.const_mul c) using 1; ring
      convert (h1.const_mul (temp / ω₀ ^ 2)).mul h2 using 1
      dsimp only [a, d, c]; field_simp [hω₀.ne', hs_pos.ne']; ring_nf; rw [hs_sq]; ring
  have hdg_eq : ∀ t : ℝ, deriv g t = -(temp / (ω₀ * s)) * Real.exp (-a * t) * Real.sin (d * t) :=
    fun t ↦ (hdg t).deriv
  have hd2g : ∀ t : ℝ, deriv^[2] g t =
      temp * Real.exp (-a * t) * (c * Real.sin (d * t) - Real.cos (d * t)) := fun t ↦ by
    change deriv (deriv g) t = _
    rw [show deriv g = fun x ↦ -(temp / (ω₀ * s)) * Real.exp (-a * x) * Real.sin (d * x) from
      funext hdg_eq]
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (d * x)) (Real.cos (d * t) * d) t := by
      simpa using ((hasDerivAt_id t).const_mul d).sin
    convert ((h1.const_mul (-(temp / (ω₀ * s)))).mul h2).deriv using 1
    dsimp only [a, d, c]; field_simp [hω₀.ne', hs_pos.ne']; ring
  refine sdho_properties_of_reflected hω₀ hζ0 htemp (mul_pos hζ0 hω₀)
    (g := g) (C := (temp / ω₀ ^ 2) * (1 + c) + temp / (ω₀ * s) + temp * (c + 1))
    (by ext t; simp [sdhoUnderdampedACF_def, g, a, d, c, s]) (by dsimp only [g]; fun_prop)
    (by simp [g]) (by simp [hdg_eq]) (by simp [hd2g])
    (sdhoUnderdampedACF_eq_fourierInv hω₀ hζ0 hζ1 htemp.le) fun t ht ↦ ?_
  have hc_pos : 0 < c := div_pos hζ0 hs_pos
  have hg_bd : |g t| ≤ (temp / ω₀ ^ 2) * (1 + c) * Real.exp (-a * t) := by
    dsimp only [g]
    rw [abs_mul, abs_mul, abs_of_pos (div_pos htemp (sq_pos_of_pos hω₀)),
      abs_of_pos (Real.exp_pos _)]
    have htr : |Real.cos (d * t) + c * Real.sin (d * t)| ≤ 1 + c :=
      (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _)
        (by rw [abs_mul, abs_of_pos hc_pos]
            exact mul_le_of_le_one_right hc_pos.le (Real.abs_sin_le_one _)))
    nlinarith [mul_le_mul_of_nonneg_left htr (mul_nonneg (div_pos htemp (sq_pos_of_pos hω₀)).le
      (Real.exp_pos (-a * t)).le)]
  have hdg_bd : |deriv g t| ≤ (temp / (ω₀ * s)) * Real.exp (-a * t) := by
    rw [hdg_eq t, abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos htemp (mul_pos hω₀ hs_pos)),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hd2g_bd : |deriv^[2] g t| ≤ temp * (c + 1) * Real.exp (-a * t) := by
    rw [hd2g t, abs_mul, abs_mul, abs_of_pos htemp, abs_of_pos (Real.exp_pos _)]
    have htr : |c * Real.sin (d * t) - Real.cos (d * t)| ≤ c + 1 :=
      (abs_sub _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_pos hc_pos]
            exact mul_le_of_le_one_right hc_pos.le (Real.abs_sin_le_one _))
        (Real.abs_cos_le_one _))
    nlinarith [mul_le_mul_of_nonneg_left htr (mul_nonneg htemp.le (Real.exp_pos (-a * t)).le)]
  exact (by linarith : _ ≤ ((temp / ω₀ ^ 2) * (1 + c) + temp / (ω₀ * s) + temp * (c + 1)) *
    Real.exp (-a * t)).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (by linarith)) (Real.exp_pos _).le)

/-- **Underdamped SDHO `C¹`-path Gaussian process realization (`0 < ζ < 1`)**: constructs a
genuine `C¹`-sample-path stationary centered Gaussian process with autocorrelation
`sdhoUnderdampedACF ω₀ ζ temp`, yielding exact finite-time variance formulas and long-time Fano
factor convergence (`thrm:main_theorem_upcrossing`, `thrm:main_theorem_crossing`, `sec:sdho`). -/
theorem exists_sdhoUnderdamped_process {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (htemp : 0 < temp) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      IsStationaryCenteredGaussianProcess X P (sdhoUnderdampedACF ω₀ ζ temp) ∧
      (∀ ω, ContDiff ℝ 1 (X · ω)) ∧
      (∀ u : ℝ, ∀ T : ℝ, 0 < T →
        ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
          T * ((2 * Real.pi)⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
          T * ((2 * Real.pi)⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) +
            2 * T * ∫ t in Set.Ioc 0 T,
              (1 - t / T) * integrandUpcrossing (sdhoUnderdampedACF ω₀ ζ temp) u t ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] =
          T * (Real.pi⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) +
            2 * T * ∫ t in Set.Ioc 0 T,
              (1 - t / T) * integrandCrossing (sdhoUnderdampedACF ω₀ ζ temp) u t) ∧
      (∀ u : ℝ,
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦
                (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
          atTop (𝓝 (fanoUpcrossing (sdhoUnderdampedACF ω₀ ζ temp) u)) ∧
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
          atTop (𝓝 (fanoCrossing (sdhoUnderdampedACF ω₀ ζ temp) u))) := by
  obtain ⟨hr2, hr0, _, hd2r0, hr_lt, hr_lim, hgeman, hpit, _, hr_lip⟩ :=
    sdhoUnderdampedACF_properties hω₀ hζ0 hζ1 htemp
  exact exists_sdho_process_of_spectral hω₀ hζ0 htemp hr0 hd2r0 hr2
    (sdhoUnderdampedACF_eq_fourierInv hω₀ hζ0 hζ1 htemp.le) hr_lt hr_lim hr_lip hgeman hpit

end Underdamped

/-! ### 4. Critically Damped SDHO (`ζ = 1`, `eq:acf_critical`) -/

section Critical

/-- Critically damped SDHO autocorrelation function (`ζ = 1`, `eq:acf_critical`). -/
def sdhoCriticalACF (ω₀ temp t : ℝ) : ℝ :=
  (temp / ω₀ ^ 2) * Real.exp (-ω₀ * |t|) * (1 + ω₀ * |t|)

/-- Unfolding characterization of `sdhoCriticalACF`. -/
theorem sdhoCriticalACF_def (ω₀ temp t : ℝ) :
    sdhoCriticalACF ω₀ temp t = (temp / ω₀ ^ 2) * Real.exp (-ω₀ * |t|) * (1 + ω₀ * |t|) := by rfl

/-- Exact Fourier transform of the critically damped SDHO autocorrelation (`eq:acf_critical`,
`eq:sdho_psd` at `ζ = 1`). -/
theorem fourier_sdhoCriticalACF {ω₀ temp : ℝ} (hω₀ : 0 < ω₀) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (sdhoCriticalACF ω₀ temp t : ℂ)) ξ =
      (sdhoPSD ω₀ 1 temp (2 * Real.pi * ξ) : ℂ) := by
  have hF := fourier_one_add_mul_abs_mul_exp_neg_mul_abs hω₀ ξ
  have hscale : 𝓕 (fun t : ℝ ↦ (sdhoCriticalACF ω₀ temp t : ℂ)) ξ =
      ((temp / ω₀ ^ 2 : ℝ) : ℂ) *
        𝓕 (fun t : ℝ ↦ ((1 + ω₀ * |t|) * Real.exp (-ω₀ * |t|) : ℂ)) ξ := by
    simp_rw [Real.fourier_eq', sdhoCriticalACF_def, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t ↦ by push_cast; ring)
  rw [hscale, hF, ← Complex.ofReal_mul, sdhoPSD_def]
  congr 1
  rw [show (ω₀ ^ 2 - (2 * Real.pi * ξ) ^ 2) ^ 2 + (2 * 1 * ω₀ * (2 * Real.pi * ξ)) ^ 2 =
    (ω₀ ^ 2 + (2 * Real.pi * ξ) ^ 2) ^ 2 by ring]
  field_simp [hω₀.ne']

/-- Wiener–Khinchin cosine spectral inversion for the critically damped SDHO (`eq:acf_ift_sdho`). -/
theorem sdhoCriticalACF_eq_fourierInv {ω₀ temp : ℝ} (hω₀ : 0 < ω₀) (htemp : 0 ≤ temp) (t : ℝ) :
    sdhoCriticalACF ω₀ temp t =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, sdhoPSD ω₀ 1 temp ω * Real.cos (ω * t) := by
  have hcont : Continuous (sdhoCriticalACF ω₀ temp) := by
    change Continuous (fun x ↦ sdhoCriticalACF ω₀ temp x)
    simp_rw [sdhoCriticalACF_def]; fun_prop
  have hint : Integrable (sdhoCriticalACF ω₀ temp) := by
    let C : ℝ := |temp / ω₀ ^ 2| * 3
    refine ((TauCeti.integrable_exp_neg_mul_abs (half_pos hω₀)).const_mul C).mono'
      hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, sdhoCriticalACF_def, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 1 + ω₀ * |x|)]
    have h1 : 1 + ω₀ * |x| ≤ 3 * Real.exp ((ω₀ / 2) * |x|) := by
      linarith [Real.add_one_le_exp ((ω₀ / 2) * |x|),
        Real.one_le_exp (by positivity : 0 ≤ (ω₀ / 2) * |x|)]
    calc |temp / ω₀ ^ 2| * Real.exp (-ω₀ * |x|) * (1 + ω₀ * |x|)
        ≤ |temp / ω₀ ^ 2| * Real.exp (-ω₀ * |x|) * (3 * Real.exp ((ω₀ / 2) * |x|)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * (Real.exp (-ω₀ * |x|) * Real.exp ((ω₀ / 2) * |x|)) := by dsimp only [C]; ring
      _ = C * Real.exp (-((ω₀ / 2) * |x|)) := by rw [← Real.exp_add]; congr 2; ring
  exact (acf_eq_fourierInv_of_fourier hcont hint (integrable_sdhoPSD hω₀ one_pos htemp)
    (fourier_sdhoCriticalACF hω₀) t).2

/-- Full analytic properties of the critically damped SDHO autocorrelation (`ζ = 1`). -/
theorem sdhoCriticalACF_properties {ω₀ temp : ℝ} (hω₀ : 0 < ω₀) (htemp : 0 < temp) :
    ContDiff ℝ 2 (sdhoCriticalACF ω₀ temp) ∧
      sdhoCriticalACF ω₀ temp 0 = temp / ω₀ ^ 2 ∧
      deriv (sdhoCriticalACF ω₀ temp) 0 = 0 ∧
      -deriv^[2] (sdhoCriticalACF ω₀ temp) 0 = temp ∧
      (∀ t ≠ 0, |sdhoCriticalACF ω₀ temp t| < sdhoCriticalACF ω₀ temp 0) ∧
      Tendsto (sdhoCriticalACF ω₀ temp) atTop (𝓝 0) ∧
      IsGemanIntegrable (sdhoCriticalACF ω₀ temp) 1 ∧
      IsPiterbargIntegrable (sdhoCriticalACF ω₀ temp) ∧
      IsCovarianceKernel (statKernel (sdhoCriticalACF ω₀ temp)) ∧
      (∀ K : ℕ, ∃ C : ℝ, ∀ h ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)),
        |deriv^[2] (sdhoCriticalACF ω₀ temp) h -
          deriv^[2] (sdhoCriticalACF ω₀ temp) 0| ≤ C * |h|) := by
  let g : ℝ → ℝ := fun t ↦ (temp / ω₀ ^ 2) * Real.exp (-ω₀ * t) * (1 + ω₀ * t)
  have hdg : ∀ t : ℝ, HasDerivAt g (-temp * t * Real.exp (-ω₀ * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-ω₀ * x)) (-ω₀ * Real.exp (-ω₀ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-ω₀)).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + ω₀ * x) ω₀ t := by
      simpa using ((hasDerivAt_id t).const_mul ω₀).const_add 1
    convert (h1.const_mul (temp / ω₀ ^ 2)).mul h2 using 1
    field_simp [hω₀.ne']; ring
  have hdg_eq : ∀ t : ℝ, deriv g t = -temp * t * Real.exp (-ω₀ * t) := fun t ↦ (hdg t).deriv
  have hd2g : ∀ t : ℝ, deriv^[2] g t = -temp * (1 - ω₀ * t) * Real.exp (-ω₀ * t) := fun t ↦ by
    change deriv (deriv g) t = _
    rw [show deriv g = fun x ↦ -temp * x * Real.exp (-ω₀ * x) from funext hdg_eq]
    have h1 : HasDerivAt (fun x : ℝ ↦ -temp * x) (-temp) t := by
      simpa using (hasDerivAt_id t).const_mul (-temp)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-ω₀ * x)) (-ω₀ * Real.exp (-ω₀ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-ω₀)).exp
    convert (h1.mul h2).deriv using 1; ring
  refine sdho_properties_of_reflected hω₀ one_pos htemp hω₀
    (g := g) (C := temp / ω₀ ^ 2 * (1 + ω₀) + temp + temp * (1 + ω₀))
    (by ext t; simp [sdhoCriticalACF_def, g]) (by dsimp only [g]; fun_prop)
    (by simp [g]) (by simp [hdg_eq]) (by simp [hd2g])
    (sdhoCriticalACF_eq_fourierInv hω₀ htemp.le) fun t ht ↦ ?_
  have hg_bd : |g t| ≤ (temp / ω₀ ^ 2) * (1 + ω₀) * (1 + t) * Real.exp (-ω₀ * t) := by
    dsimp only [g]; rw [abs_of_pos (by positivity)]
    have h1 : 1 + ω₀ * t ≤ (1 + ω₀) * (1 + t) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (div_pos htemp (sq_pos_of_pos hω₀)).le
      (Real.exp_pos (-ω₀ * t)).le)]
  have hdg_bd : |deriv g t| ≤ temp * (1 + t) * Real.exp (-ω₀ * t) := by
    rw [hdg_eq t, abs_mul, abs_mul, abs_neg, abs_of_pos htemp, abs_of_pos ht,
      abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (-ω₀ * t)]
  have hd2g_bd : |deriv^[2] g t| ≤ temp * (1 + ω₀) * (1 + t) * Real.exp (-ω₀ * t) := by
    rw [hd2g t, abs_mul, abs_mul, abs_neg, abs_of_pos htemp, abs_of_pos (Real.exp_pos _)]
    have h1 : |1 - ω₀ * t| ≤ (1 + ω₀) * (1 + t) :=
      (abs_sub 1 (ω₀ * t)).trans (by rw [abs_one, abs_of_pos (mul_pos hω₀ ht)]; nlinarith)
    calc temp * |1 - ω₀ * t| * Real.exp (-ω₀ * t)
        ≤ temp * ((1 + ω₀) * (1 + t)) * Real.exp (-ω₀ * t) := by gcongr
      _ = temp * (1 + ω₀) * (1 + t) * Real.exp (-ω₀ * t) := by ring
  linarith

/-- **Critically damped SDHO `C¹`-path Gaussian process realization (`ζ = 1`)**: constructs a
genuine `C¹`-sample-path stationary centered Gaussian process with autocorrelation
`sdhoCriticalACF ω₀ temp`, yielding exact finite-time variance formulas and long-time Fano factor
convergence (`thrm:main_theorem_upcrossing`, `thrm:main_theorem_crossing`, `sec:sdho`). -/
theorem exists_sdhoCritical_process {ω₀ temp : ℝ} (hω₀ : 0 < ω₀) (htemp : 0 < temp) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      IsStationaryCenteredGaussianProcess X P (sdhoCriticalACF ω₀ temp) ∧
      (∀ ω, ContDiff ℝ 1 (X · ω)) ∧
      (∀ u : ℝ, ∀ T : ℝ, 0 < T →
        ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
          T * ((2 * Real.pi)⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
          T * ((2 * Real.pi)⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) +
            2 * T * ∫ t in Set.Ioc 0 T,
              (1 - t / T) * integrandUpcrossing (sdhoCriticalACF ω₀ temp) u t ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] =
          T * (Real.pi⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) +
            2 * T * ∫ t in Set.Ioc 0 T,
              (1 - t / T) * integrandCrossing (sdhoCriticalACF ω₀ temp) u t) ∧
      (∀ u : ℝ,
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦
                (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
          atTop (𝓝 (fanoUpcrossing (sdhoCriticalACF ω₀ temp) u)) ∧
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
          atTop (𝓝 (fanoCrossing (sdhoCriticalACF ω₀ temp) u))) := by
  obtain ⟨hr2, hr0, _, hd2r0, hr_lt, hr_lim, hgeman, hpit, _, hr_lip⟩ :=
    sdhoCriticalACF_properties hω₀ htemp
  exact exists_sdho_process_of_spectral hω₀ one_pos htemp hr0 hd2r0 hr2
    (sdhoCriticalACF_eq_fourierInv hω₀ htemp.le) hr_lt hr_lim hr_lip hgeman hpit

end Critical

/-! ### 5. Overdamped SDHO (`1 < ζ`, `eq:acf_overdamped`) -/

section Overdamped

/-- Overdamped SDHO autocorrelation function (`1 < ζ`, `eq:acf_overdamped`). -/
def sdhoOverdampedACF (ω₀ ζ temp t : ℝ) : ℝ :=
  (temp / (2 * ω₀ ^ 2)) *
    ((1 + ζ / √(ζ ^ 2 - 1)) * Real.exp (-(ω₀ * (ζ - √(ζ ^ 2 - 1))) * |t|) +
      (1 - ζ / √(ζ ^ 2 - 1)) * Real.exp (-(ω₀ * (ζ + √(ζ ^ 2 - 1))) * |t|))

/-- Unfolding characterization of `sdhoOverdampedACF`. -/
theorem sdhoOverdampedACF_def (ω₀ ζ temp t : ℝ) :
    sdhoOverdampedACF ω₀ ζ temp t =
      (temp / (2 * ω₀ ^ 2)) *
        ((1 + ζ / √(ζ ^ 2 - 1)) * Real.exp (-(ω₀ * (ζ - √(ζ ^ 2 - 1))) * |t|) +
          (1 - ζ / √(ζ ^ 2 - 1)) * Real.exp (-(ω₀ * (ζ + √(ζ ^ 2 - 1))) * |t|)) := by rfl

private lemma overdamped_rates_pos {ω₀ ζ : ℝ} (hω₀ : 0 < ω₀) (hζ : 1 < ζ) :
    0 < √(ζ ^ 2 - 1) ∧ 0 < ω₀ * (ζ - √(ζ ^ 2 - 1)) ∧ 0 < ω₀ * (ζ + √(ζ ^ 2 - 1)) := by
  have hs : 0 < √(ζ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hlt : √(ζ ^ 2 - 1) < ζ := by rw [Real.sqrt_lt' (by linarith)]; linarith
  exact ⟨hs, mul_pos hω₀ (by linarith), mul_pos hω₀ (by linarith)⟩

/-- Exact Fourier transform of the overdamped SDHO autocorrelation (`eq:acf_overdamped`,
`eq:sdho_psd`). -/
theorem fourier_sdhoOverdampedACF {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ : 1 < ζ) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (sdhoOverdampedACF ω₀ ζ temp t : ℂ)) ξ =
      (sdhoPSD ω₀ ζ temp (2 * Real.pi * ξ) : ℂ) := by
  let s : ℝ := √(ζ ^ 2 - 1); let a₁ : ℝ := ω₀ * (ζ - s); let a₂ : ℝ := ω₀ * (ζ + s)
  let k₁ : ℝ := (temp / (2 * ω₀ ^ 2)) * (1 + ζ / s)
  let k₂ : ℝ := (temp / (2 * ω₀ ^ 2)) * (1 - ζ / s)
  obtain ⟨hs_pos, ha₁, ha₂⟩ : 0 < s ∧ 0 < a₁ ∧ 0 < a₂ := overdamped_rates_pos hω₀ hζ
  have hs_sq : s ^ 2 = ζ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hsplit : 𝓕 (fun t : ℝ ↦ (sdhoOverdampedACF ω₀ ζ temp t : ℂ)) ξ =
      (k₁ : ℂ) * 𝓕 (fun t : ℝ ↦ (Real.exp (-(a₁ * |t|)) : ℂ)) ξ +
        (k₂ : ℂ) * 𝓕 (fun t : ℝ ↦ (Real.exp (-(a₂ * |t|)) : ℂ)) ξ := by
    let b : ℝ := -(2 * Real.pi * ξ)
    have hi₁ : Integrable (fun t : ℝ ↦ (k₁ : ℂ) *
        (Complex.exp ((b : ℂ) * t * Complex.I) * (Real.exp (-(a₁ * |t|)) : ℂ))) :=
      (TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs ha₁ b).const_mul (k₁ : ℂ)
    have hi₂ : Integrable (fun t : ℝ ↦ (k₂ : ℂ) *
        (Complex.exp ((b : ℂ) * t * Complex.I) * (Real.exp (-(a₂ * |t|)) : ℂ))) :=
      (TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs ha₂ b).const_mul (k₂ : ℂ)
    simp_rw [Real.fourier_eq', smul_eq_mul]
    have hrew1 : (fun t : ℝ ↦
        Complex.exp ((↑(-2 * Real.pi * (inner ℝ t ξ : ℝ)) * Complex.I)) *
          (sdhoOverdampedACF ω₀ ζ temp t : ℂ)) =
        fun t : ℝ ↦
          (k₁ : ℂ) * (Complex.exp ((b : ℂ) * t * Complex.I) * (Real.exp (-(a₁ * |t|)) : ℂ)) +
          (k₂ : ℂ) * (Complex.exp ((b : ℂ) * t * Complex.I) * (Real.exp (-(a₂ * |t|)) : ℂ)) := by
      ext t
      simp only [sdhoOverdampedACF_def, RCLike.inner_apply, conj_trivial, b, k₁, k₂, a₁, a₂, s]
      rw [neg_mul, neg_mul]; push_cast; ring
    have hrew2 : ∀ a : ℝ, (fun t : ℝ ↦
        Complex.exp ((↑(-2 * Real.pi * (inner ℝ t ξ : ℝ)) * Complex.I)) *
          (Real.exp (-(a * |t|)) : ℂ)) =
        fun t : ℝ ↦ Complex.exp ((b : ℂ) * t * Complex.I) * (Real.exp (-(a * |t|)) : ℂ) :=
      fun a ↦ by ext t; simp only [RCLike.inner_apply, conj_trivial, b]; congr 2; push_cast; ring
    rw [hrew1, integral_add hi₁ hi₂, integral_const_mul, integral_const_mul, hrew2 a₁, hrew2 a₂]
  rw [hsplit, TauCeti.fourier_exp_neg_mul_abs ha₁ ξ, TauCeti.fourier_exp_neg_mul_abs ha₂ ξ,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, sdhoPSD_def]
  congr 1
  let ω : ℝ := 2 * Real.pi * ξ
  have hd₁ : a₁ ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hd₂ : a₂ ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hden_prod : (a₁ ^ 2 + ω ^ 2) * (a₂ ^ 2 + ω ^ 2) =
      (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2 := by
    have hprod : a₁ * a₂ = ω₀ ^ 2 := by dsimp only [a₁, a₂]; nlinarith [hs_sq]
    have hsum : a₁ ^ 2 + a₂ ^ 2 = (4 * ζ ^ 2 - 2) * ω₀ ^ 2 := by
      dsimp only [a₁, a₂]; nlinarith [hs_sq]
    calc (a₁ ^ 2 + ω ^ 2) * (a₂ ^ 2 + ω ^ 2)
        = (a₁ * a₂) ^ 2 + (a₁ ^ 2 + a₂ ^ 2) * ω ^ 2 + ω ^ 4 := by ring
      _ = (ω₀ ^ 2) ^ 2 + (4 * ζ ^ 2 - 2) * ω₀ ^ 2 * ω ^ 2 + ω ^ 4 := by rw [hprod, hsum]
      _ = (ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2 := by ring
  have hk₁a₁ : k₁ * (2 * a₁) = temp / (ω₀ * s) := by
    dsimp only [k₁, a₁]; field_simp [hω₀.ne', hs_pos.ne']; ring_nf; rw [hs_sq]; ring
  have hk₂a₂ : k₂ * (2 * a₂) = -(temp / (ω₀ * s)) := by
    dsimp only [k₂, a₂]; field_simp [hω₀.ne', hs_pos.ne']; ring_nf; rw [hs_sq]; ring
  have hdiff_sq : a₂ ^ 2 - a₁ ^ 2 = 4 * ζ * ω₀ ^ 2 * s := by dsimp only [a₁, a₂]; ring
  calc k₁ * (2 * a₁ / (a₁ ^ 2 + ω ^ 2)) + k₂ * (2 * a₂ / (a₂ ^ 2 + ω ^ 2))
      = (k₁ * (2 * a₁)) / (a₁ ^ 2 + ω ^ 2) + (k₂ * (2 * a₂)) / (a₂ ^ 2 + ω ^ 2) := by ring
    _ = (temp / (ω₀ * s)) * (1 / (a₁ ^ 2 + ω ^ 2) - 1 / (a₂ ^ 2 + ω ^ 2)) := by
        rw [hk₁a₁, hk₂a₂]; ring
    _ = (temp / (ω₀ * s)) * ((a₂ ^ 2 - a₁ ^ 2) / ((a₁ ^ 2 + ω ^ 2) * (a₂ ^ 2 + ω ^ 2))) := by
        congr 1; field_simp [hd₁, hd₂]; ring
    _ = 4 * ζ * ω₀ * temp / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (2 * ζ * ω₀ * ω) ^ 2) := by
        rw [hdiff_sq, hden_prod]
        have hdp := (sdhoPSD_denom_pos hω₀ (by linarith : 0 < ζ) ω).ne'
        field_simp [hω₀.ne', hs_pos.ne', hdp]

/-- Wiener–Khinchin cosine spectral inversion for the overdamped SDHO (`eq:acf_ift_sdho`). -/
theorem sdhoOverdampedACF_eq_fourierInv {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ : 1 < ζ)
    (htemp : 0 ≤ temp) (t : ℝ) :
    sdhoOverdampedACF ω₀ ζ temp t =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, sdhoPSD ω₀ ζ temp ω * Real.cos (ω * t) := by
  obtain ⟨_, ha₁, ha₂⟩ := overdamped_rates_pos hω₀ hζ
  have hcont : Continuous (sdhoOverdampedACF ω₀ ζ temp) := by
    change Continuous (fun x ↦ sdhoOverdampedACF ω₀ ζ temp x)
    simp_rw [sdhoOverdampedACF_def]; fun_prop
  have hint : Integrable (sdhoOverdampedACF ω₀ ζ temp) := by
    have h1 := (TauCeti.integrable_exp_neg_mul_abs ha₁).const_mul (1 + ζ / √(ζ ^ 2 - 1))
    have h2 := (TauCeti.integrable_exp_neg_mul_abs ha₂).const_mul (1 - ζ / √(ζ ^ 2 - 1))
    refine ((h1.add h2).const_mul (temp / (2 * ω₀ ^ 2))).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, sdhoOverdampedACF_def, neg_mul]
  exact (acf_eq_fourierInv_of_fourier hcont hint (integrable_sdhoPSD hω₀ (by linarith) htemp)
    (fourier_sdhoOverdampedACF hω₀ hζ) t).2

/-- Full analytic properties of the overdamped SDHO autocorrelation (`1 < ζ`). -/
theorem sdhoOverdampedACF_properties {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ : 1 < ζ)
    (htemp : 0 < temp) :
    ContDiff ℝ 2 (sdhoOverdampedACF ω₀ ζ temp) ∧
      sdhoOverdampedACF ω₀ ζ temp 0 = temp / ω₀ ^ 2 ∧
      deriv (sdhoOverdampedACF ω₀ ζ temp) 0 = 0 ∧
      -deriv^[2] (sdhoOverdampedACF ω₀ ζ temp) 0 = temp ∧
      (∀ t ≠ 0, |sdhoOverdampedACF ω₀ ζ temp t| < sdhoOverdampedACF ω₀ ζ temp 0) ∧
      Tendsto (sdhoOverdampedACF ω₀ ζ temp) atTop (𝓝 0) ∧
      IsGemanIntegrable (sdhoOverdampedACF ω₀ ζ temp) 1 ∧
      IsPiterbargIntegrable (sdhoOverdampedACF ω₀ ζ temp) ∧
      IsCovarianceKernel (statKernel (sdhoOverdampedACF ω₀ ζ temp)) ∧
      (∀ K : ℕ, ∃ C : ℝ, ∀ h ∈ Set.Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)),
        |deriv^[2] (sdhoOverdampedACF ω₀ ζ temp) h -
          deriv^[2] (sdhoOverdampedACF ω₀ ζ temp) 0| ≤ C * |h|) := by
  let s : ℝ := √(ζ ^ 2 - 1); let a₁ : ℝ := ω₀ * (ζ - s); let a₂ : ℝ := ω₀ * (ζ + s)
  obtain ⟨hs_pos, ha₁, ha₂⟩ : 0 < s ∧ 0 < a₁ ∧ 0 < a₂ := overdamped_rates_pos hω₀ hζ
  have hs_sq : s ^ 2 = ζ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have ha₁_le_a₂ : a₁ ≤ a₂ := by dsimp only [a₁, a₂]; nlinarith
  let g : ℝ → ℝ := fun t ↦
    (temp / (2 * ω₀ ^ 2)) *
      ((1 + ζ / s) * Real.exp (-a₁ * t) + (1 - ζ / s) * Real.exp (-a₂ * t))
  have hdg : ∀ t : ℝ, HasDerivAt g
      ((temp / (2 * ω₀ * s)) * (Real.exp (-a₂ * t) - Real.exp (-a₁ * t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a₁ * x)) (-a₁ * Real.exp (-a₁ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a₁)).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a₂ * x)) (-a₂ * Real.exp (-a₂ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a₂)).exp
    convert ((h1.const_mul (1 + ζ / s)).add (h2.const_mul (1 - ζ / s))).const_mul
      (temp / (2 * ω₀ ^ 2)) using 1
    have hc₁ : (temp / (2 * ω₀ ^ 2)) * ((1 + ζ / s) * (-a₁)) = -(temp / (2 * ω₀ * s)) := by
      dsimp only [a₁]; field_simp [hω₀.ne', hs_pos.ne']; ring_nf; rw [hs_sq]; ring
    have hc₂ : (temp / (2 * ω₀ ^ 2)) * ((1 - ζ / s) * (-a₂)) = temp / (2 * ω₀ * s) := by
      dsimp only [a₂]; field_simp [hω₀.ne', hs_pos.ne']; ring_nf; rw [hs_sq]; ring
    calc (temp / (2 * ω₀ * s)) * (Real.exp (-a₂ * t) - Real.exp (-a₁ * t))
        = -(temp / (2 * ω₀ * s)) * Real.exp (-a₁ * t) +
            (temp / (2 * ω₀ * s)) * Real.exp (-a₂ * t) := by ring
      _ = (temp / (2 * ω₀ ^ 2)) * ((1 + ζ / s) * (-a₁)) * Real.exp (-a₁ * t) +
            (temp / (2 * ω₀ ^ 2)) * ((1 - ζ / s) * (-a₂)) * Real.exp (-a₂ * t) := by rw [hc₁, hc₂]
      _ = temp / (2 * ω₀ ^ 2) *
            ((1 + ζ / s) * (-a₁ * Real.exp (-a₁ * t)) +
              (1 - ζ / s) * (-a₂ * Real.exp (-a₂ * t))) := by ring
  have hdg_eq : ∀ t : ℝ, deriv g t =
      (temp / (2 * ω₀ * s)) * (Real.exp (-a₂ * t) - Real.exp (-a₁ * t)) := fun t ↦ (hdg t).deriv
  have hd2g : ∀ t : ℝ, deriv^[2] g t =
      (temp / (2 * ω₀ * s)) * (a₁ * Real.exp (-a₁ * t) - a₂ * Real.exp (-a₂ * t)) := fun t ↦ by
    change deriv (deriv g) t = _
    rw [show deriv g = fun x ↦ (temp / (2 * ω₀ * s)) * (Real.exp (-a₂ * x) - Real.exp (-a₁ * x))
      from funext hdg_eq]
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a₁ * x)) (-a₁ * Real.exp (-a₁ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a₁)).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a₂ * x)) (-a₂ * Real.exp (-a₂ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a₂)).exp
    convert ((h2.sub h1).const_mul (temp / (2 * ω₀ * s))).deriv using 1; ring
  let C_od : ℝ := (temp / (2 * ω₀ ^ 2)) * (|1 + ζ / s| + |1 - ζ / s|) +
    (temp / (2 * ω₀ * s)) * 2 + (temp / (2 * ω₀ * s)) * (a₁ + a₂)
  refine sdho_properties_of_reflected hω₀ (by linarith) htemp ha₁ (g := g) (C := C_od)
    (by ext t; simp [sdhoOverdampedACF_def, g, a₁, a₂, s]) (by dsimp only [g]; fun_prop)
    (by simp only [g, mul_zero, Real.exp_zero, mul_one]; ring) (by simp [hdg_eq])
    (by rw [hd2g 0]; simp only [mul_zero, Real.exp_zero, mul_one]
        dsimp only [a₁, a₂]; field_simp [hω₀.ne', hs_pos.ne']; ring)
    (sdhoOverdampedACF_eq_fourierInv hω₀ hζ htemp.le) fun t ht ↦ ?_
  have hexp_le : Real.exp (-a₂ * t) ≤ Real.exp (-a₁ * t) := Real.exp_le_exp.mpr (by nlinarith)
  have hg_bd : |g t| ≤
      (temp / (2 * ω₀ ^ 2)) * (|1 + ζ / s| + |1 - ζ / s|) * Real.exp (-a₁ * t) := by
    dsimp only [g]; rw [abs_mul, abs_of_pos (by positivity : 0 < temp / (2 * ω₀ ^ 2))]
    have htr : |(1 + ζ / s) * Real.exp (-a₁ * t) + (1 - ζ / s) * Real.exp (-a₂ * t)| ≤
        (|1 + ζ / s| + |1 - ζ / s|) * Real.exp (-a₁ * t) :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        nlinarith [abs_nonneg (1 - ζ / s)])
    nlinarith [mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ temp / (2 * ω₀ ^ 2))]
  have hdg_bd : |deriv g t| ≤ (temp / (2 * ω₀ * s)) * 2 * Real.exp (-a₁ * t) := by
    rw [hdg_eq t, abs_mul, abs_of_pos (by positivity : 0 < temp / (2 * ω₀ * s))]
    have htr : |Real.exp (-a₂ * t) - Real.exp (-a₁ * t)| ≤ 2 * Real.exp (-a₁ * t) :=
      (abs_sub _ _).trans (by
        rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; linarith)
    nlinarith [mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ temp / (2 * ω₀ * s))]
  have hd2g_bd : |deriv^[2] g t| ≤ (temp / (2 * ω₀ * s)) * (a₁ + a₂) * Real.exp (-a₁ * t) := by
    rw [hd2g t, abs_mul, abs_of_pos (by positivity : 0 < temp / (2 * ω₀ * s))]
    have htr : |a₁ * Real.exp (-a₁ * t) - a₂ * Real.exp (-a₂ * t)| ≤
        (a₁ + a₂) * Real.exp (-a₁ * t) :=
      (abs_sub _ _).trans (by
        rw [abs_of_pos (mul_pos ha₁ (Real.exp_pos _)), abs_of_pos (mul_pos ha₂ (Real.exp_pos _))]
        nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ temp / (2 * ω₀ * s))]
  exact (by dsimp only [C_od]; linarith : _ ≤ C_od * Real.exp (-a₁ * t)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith))
      (Real.exp_pos _).le)

/-- **Overdamped SDHO `C¹`-path Gaussian process realization (`1 < ζ`)**: constructs a genuine
`C¹`-sample-path stationary centered Gaussian process with autocorrelation
`sdhoOverdampedACF ω₀ ζ temp`, yielding exact finite-time variance formulas and long-time Fano
factor convergence (`thrm:main_theorem_upcrossing`, `thrm:main_theorem_crossing`, `sec:sdho`). -/
theorem exists_sdhoOverdamped_process {ω₀ ζ temp : ℝ} (hω₀ : 0 < ω₀) (hζ : 1 < ζ)
    (htemp : 0 < temp) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure P ∧
      IsStationaryCenteredGaussianProcess X P (sdhoOverdampedACF ω₀ ζ temp) ∧
      (∀ ω, ContDiff ℝ 1 (X · ω)) ∧
      (∀ u : ℝ, ∀ T : ℝ, 0 < T →
        ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P =
          T * ((2 * Real.pi)⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] =
          T * ((2 * Real.pi)⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) +
            2 * T * ∫ t in Set.Ioc 0 T,
              (1 - t / T) * integrandUpcrossing (sdhoOverdampedACF ω₀ ζ temp) u t ∧
        Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] =
          T * (Real.pi⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp))) +
            2 * T * ∫ t in Set.Ioc 0 T,
              (1 - t / T) * integrandCrossing (sdhoOverdampedACF ω₀ ζ temp) u t) ∧
      (∀ u : ℝ,
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦
                (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u ∧ 0 < deriv (X · ω) t} : ℝ) ∂P)
          atTop (𝓝 (fanoUpcrossing (sdhoOverdampedACF ω₀ ζ temp) u)) ∧
        Tendsto (fun T : ℝ ↦
            Var[fun ω ↦ (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ); P] /
              ∫ ω, (Set.ncard {t ∈ Set.Ioc 0 T | X t ω = u} : ℝ) ∂P)
          atTop (𝓝 (fanoCrossing (sdhoOverdampedACF ω₀ ζ temp) u))) := by
  obtain ⟨hr2, hr0, _, hd2r0, hr_lt, hr_lim, hgeman, hpit, _, hr_lip⟩ :=
    sdhoOverdampedACF_properties hω₀ hζ htemp
  exact exists_sdho_process_of_spectral hω₀ (by linarith) htemp hr0 hd2r0 hr2
    (sdhoOverdampedACF_eq_fourierInv hω₀ hζ htemp.le) hr_lt hr_lim hr_lip hgeman hpit

end Overdamped

/-! ### 6. Damping-Ratio Independence of SDHO Rice Mean Crossing Rates (`arxiv.tex:517`) -/

section RiceIndependence

/-- **Damping-ratio independence of the SDHO Rice mean crossing rates (`arxiv.tex:517`)**:
for any damping ratio `ζ > 0` (underdamped, critically damped, or overdamped), the equipartition
values `r_x(0) = temp / ω₀²` and `-r_x''(0) = temp` yield the exact `ζ`-independent Rice upcrossing
rate `(2π)⁻¹ ω₀ exp(-u² ω₀² / (2 temp))` and total crossing rate
`π⁻¹ ω₀ exp(-u² ω₀² / (2 temp))`. -/
theorem sdho_rice_rate_eq {ω₀ temp : ℝ} (hω₀ : 0 < ω₀) (htemp : 0 < temp) {r : ℝ → ℝ}
    (hr0 : r 0 = temp / ω₀ ^ 2) (hd2r0 : -deriv^[2] r 0 = temp) (u : ℝ) :
    (2 * Real.pi)⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) =
      (2 * Real.pi)⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp)) ∧
    Real.pi⁻¹ * √((-deriv^[2] r 0) / r 0) * Real.exp (-u ^ 2 / (2 * r 0)) =
      Real.pi⁻¹ * ω₀ * Real.exp (-u ^ 2 * ω₀ ^ 2 / (2 * temp)) := by
  have hsqrt : √((-deriv^[2] r 0) / r 0) = ω₀ := by
    rw [hd2r0, hr0, div_div_eq_mul_div, mul_div_cancel_left₀ _ htemp.ne', Real.sqrt_sq hω₀.le]
  have hexp : -u ^ 2 / (2 * r 0) = -u ^ 2 * ω₀ ^ 2 / (2 * temp) := by
    rw [hr0]; field_simp [hω₀.ne', htemp.ne']
  rw [hsqrt, hexp]
  exact ⟨rfl, rfl⟩

end RiceIndependence

end Papers.arxiv_2605_25278

end
