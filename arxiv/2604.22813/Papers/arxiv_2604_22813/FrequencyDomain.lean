module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   "Cyclic fractional Gaussian noise: time and frequency domain properties", arXiv:2604.22813
   (v1), https://arxiv.org/abs/2604.22813. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BivariateFractionalBrownian.SpectralDensity
public import Papers.arxiv_2604_22813.TimeDomain
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases

/-!
# Cyclic Fractional Gaussian Noise: Spectral Matrices, CAFs, and Cyclic Spectra

Frequency-domain theory for Woszczek & Wyłomańska (`arXiv:2604.22813v1`).

## Main declarations

* `Papers.arxiv_2604_22813.stationarySpectralDensityMatrix`,
  `Papers.arxiv_2604_22813.integral_exp_mul_stationarySpectralDensityEntry`: `2 × 2` stationary
  spectral density matrix and Bochner–Herglotz Fourier coefficient recovery under `ℓ¹(ℤ)`.
* `Papers.arxiv_2604_22813.bivariateFgnSpectralMatrix`,
  `Papers.arxiv_2604_22813.bivariateFgnSpectralMatrix_eq_tsum`: `2 × 2` spectral matrix of
  2d fGn, folded series, `ℓ¹(ℤ)` coincidence, and small-frequency limits.
* `Papers.arxiv_2604_22813.HasBohrFourierCoeff`,
  `Papers.arxiv_2604_22813.cyclicFrequencySet_cfgn_cov_eq`: discrete Bohr–Cesàro CAFs and
  exact cyclic-frequency set `{0, 2ω₀, -2ω₀}`.
* `Papers.arxiv_2604_22813.cfgnCyclicSpectrumPos`,
  `Papers.arxiv_2604_22813.integral_exp_mul_cfgnCyclicSpectrumPos`: cyclic spectra `S_Y^α`,
  Bochner–Herglotz and `ℓ¹(ℤ)` Fourier representations, and symmetric zero-value identities.
* `Papers.arxiv_2604_22813.tendsto_cfgnCyclicSpectrumPos_asymptotic`,
  `Papers.arxiv_2604_22813.exists_cfgn_spectral_section5_witness`: small-frequency power-law
  asymptotics of `S_Y^{2ω₀}` and concrete Section 5 non-vacuity witness.

## Source correspondence

* `main_2.tex` (`arXiv:2604.22813v1`):
  * Sec 2.2, Def 4 (`376–386`): `stationarySpectralDensityEntry`,
    `stationarySpectralDensityMatrix`, `integral_exp_mul_stationarySpectralDensityEntry`
  * Sec 2.2, Thm 3 (`\label{th3}`, `387–420`):
    `bivariateFgnDMatrix`, `bivariateFgnCEntry`, `bivariateFgnCMatrix`, `bivariateFgnPosDiag`,
    `bivariateFgnNegDiag`, `bivariateFgnSpectralEntry`, `bivariateFgnSpectralMatrix`,
    `bivariateFgnSpectralMatrix_eq_tsum`, `tendsto_bivariateFgnSpectralEntry_nhdsGT_zero`,
    `bivariateFgnSpectralMatrix_eq_stationarySpectralDensityMatrix`,
    `tendsto_bivariateFgnSpectralEntry_nhdsLT_zero`,
    `tendsto_bivariateFgnSpectralMatrix_nhdsGT_zero`,
    `isEquivalent_bivariateFgnSpectralMatrix_entry_nhdsGT_zero`
  * Sec 3, Def 5b (`457–463`) & Prop 2 (`\label{cafprop}`, `465–500`): `HasBohrFourierCoeff`,
    `hasBohrFourierCoeff_cfgnAcvf_zero`, `hasBohrFourierCoeff_cfgnAcvf_pos`,
    `hasBohrFourierCoeff_cfgnAcvf_neg`, `hasBohrFourierCoeff_cfgnAcvf_other`,
    `hasBohrFourierCoeff_cfgn_cov_zero`, `hasBohrFourierCoeff_cfgn_cov_pos`,
    `hasBohrFourierCoeff_cfgn_cov_neg`, `hasBohrFourierCoeff_cfgn_cov_other`,
    `cfgnCafPos_forall_eq_zero_iff`, `cyclicFrequencySet_cfgnAcvf_eq`,
    `cyclicFrequencySet_cfgn_cov_eq`
  * Sec 3, Def 6 (`502–508`) & Prop 3 (`\label{cs0}`, `509–563`):
    `cfgnCyclicSpectrumZero`, `cfgnCyclicSpectrumPos`, `cfgnCyclicSpectrumNeg`,
    `cfgnCyclicSpectrumNeg_eq_conj_neg`, `integral_exp_mul_cfgnCyclicSpectrumZero`,
    `integral_exp_mul_cfgnCyclicSpectrumPos`, `integral_exp_mul_cfgnCyclicSpectrumNeg`,
    `cfgnCyclicSpectrumZero_eq_tsum`, `cfgnCyclicSpectrumPos_eq_tsum`,
    `cfgnCyclicSpectrumNeg_eq_tsum`
  * Sec 4, Prop 5 (`\label{csasympt}`, `619–661`): `cfgnSpectralMaxD`,
    `cfgnCyclicSpectrumAsymptoticCoeff`, `cfgnCyclicSpectrumAsymptoticCoeff_causal_eq_wellBalanced`,
    `tendsto_cfgnCyclicSpectrumPos_asymptotic`, `isEquivalent_cfgnCyclicSpectrumPos_asymptotic`,
    `tendsto_norm_cfgnCyclicSpectrumPos_asymptotic`
  * Sec 5 remarks (`663–732`): `cfgnCyclicSpectrumPos_im_eq_zero_of_rho_zero`,
    `cfgnCyclicSpectrumNeg_im_eq_zero_of_rho_zero`, `cfgnCyclicSpectrumPos_eq_zero_of_symm`,
    `cfgnCyclicSpectrumNeg_eq_zero_of_symm`, `exists_cfgn_spectral_section5_witness`

## Formalization Notes

Discrepancies repaired in this module (counterexamples in `README.md#formalization-notes`):
* Defs. 4 & 6 (`379`, `506`): missing `1 / (2π)`, `+i h μ` sign, and `H_j + H_k < 1` `ℓ¹(ℤ)`.
* Thm. 3 (`393`, `397`, `413–417`): `2 / π` in `c_{jk}^{wb}`, `(·)_±`, `1_{(0, ∞)}`, `μ → 0⁻` conj.
* Prop. 2 (`465–473`): requires `2ω₀ ∉ πℤ` and `¬(H₁ = H₂ ∧ σ₁ = σ₂ ∧ ρ = 0)`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2604_22813

private lemma fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by omega
private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide
private lemma fbmHurst_pos {H₁ H₂ : ℝ} (h1 : 0 < H₁) (h2 : 0 < H₂) (j : Fin 2) :
    0 < fbmHurst H₁ H₂ j := by rcases fin2_eq_zero_or_one j with rfl | rfl <;> simp [h1, h2]
private lemma fbmHurst_lt_one {H₁ H₂ : ℝ} (h1 : H₁ < 1) (h2 : H₂ < 1) (j : Fin 2) :
    fbmHurst H₁ H₂ j < 1 := by rcases fin2_eq_zero_or_one j with rfl | rfl <;> simp [h1, h2]
private lemma cexp_add_int_two_pi_I (z : ℂ) (m : ℤ) : Complex.exp (z + (m : ℂ) *
    (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### 1. Stationary Spectral Density Matrix and `2 × 2` Bivariate fGn Spectrum -/

/-- `(j, k)`-entry `(1 / (2π)) ∑_{h ∈ ℤ} e^{-i h μ} γ_{jk}(h)` of a stationary spectral matrix. -/
noncomputable def stationarySpectralDensityEntry (γ : Fin 2 → Fin 2 → ℤ → ℝ) (j k : Fin 2)
    (μ : ℝ) : ℂ := (1 / (2 * (Real.pi : ℂ))) *
  ∑' h : ℤ, Complex.exp (-Complex.I * (h : ℂ) * (μ : ℂ)) * (γ j k h : ℂ)
theorem stationarySpectralDensityEntry_def : stationarySpectralDensityEntry =
    fun (γ : Fin 2 → Fin 2 → ℤ → ℝ) (j k : Fin 2) (μ : ℝ) ↦ (1 / (2 * (Real.pi : ℂ))) *
      ∑' h : ℤ, Complex.exp (-Complex.I * (h : ℂ) * (μ : ℂ)) * (γ j k h : ℂ) := by rfl
@[simp, grind =]
theorem stationarySpectralDensityEntry_apply (γ : Fin 2 → Fin 2 → ℤ → ℝ) (j k : Fin 2) (μ : ℝ) :
    stationarySpectralDensityEntry γ j k μ = (1 / (2 * (Real.pi : ℂ))) *
      ∑' h : ℤ, Complex.exp (-Complex.I * (h : ℂ) * (μ : ℂ)) * (γ j k h : ℂ) := by rfl

/-- `2π`-periodicity of `stationarySpectralDensityEntry`. -/
theorem stationarySpectralDensityEntry_periodic (γ : Fin 2 → Fin 2 → ℤ → ℝ) (j k : Fin 2) :
    Function.Periodic (stationarySpectralDensityEntry γ j k) (2 * Real.pi) := fun μ ↦ by
  simp only [stationarySpectralDensityEntry_apply]; congr 1; refine tsum_congr fun h ↦ ?_
  rw [show -Complex.I * (h : ℂ) * ((μ + 2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (h : ℂ) * (μ : ℂ) + ((-h : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, cexp_add_int_two_pi_I]

/-- Continuity of `stationarySpectralDensityEntry` under `ℓ¹(ℤ)` summability. -/
theorem continuous_stationarySpectralDensityEntry {γ : Fin 2 → Fin 2 → ℤ → ℝ} {j k : Fin 2}
    (hsum : Summable (γ j k)) : Continuous (stationarySpectralDensityEntry γ j k) := by
  simp_rw [stationarySpectralDensityEntry_def]
  refine continuous_const.mul (continuous_tsum (fun h ↦ by fun_prop) hsum.norm fun h μ ↦ ?_)
  rw [norm_mul, show -Complex.I * (h : ℂ) * (μ : ℂ) = ((-(h : ℝ) * μ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

/-- Integrability of `stationarySpectralDensityEntry` on `Ioc (-π) π` under `ℓ¹(ℤ)`. -/
theorem integrableOn_stationarySpectralDensityEntry_Ioc {γ : Fin 2 → Fin 2 → ℤ → ℝ}
    {j k : Fin 2} (hsum : Summable (γ j k)) :
    IntegrableOn (stationarySpectralDensityEntry γ j k) (Ioc (-Real.pi) Real.pi) volume :=
  (continuous_stationarySpectralDensityEntry hsum).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
private lemma integral_cexp_int_mul_Ioc (m : ℤ) :
    (∫ μ in Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * (m : ℂ) * (μ : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hm : m = 0
  · subst hm; simp [intervalIntegral.integral_const, Complex.real_smul]; ring
  · simp only [hm, ↓reduceIte]
    rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)),
      show (Complex.I * (m : ℂ)) * (Real.pi : ℂ) = (Complex.I * (m : ℂ)) * ((-Real.pi : ℝ) : ℂ) +
        (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      cexp_add_int_two_pi_I, sub_self, zero_div]

/-- Bochner–Herglotz Fourier coefficient recovery for `stationarySpectralDensityEntry`. -/
theorem integral_exp_mul_stationarySpectralDensityEntry {γ : Fin 2 → Fin 2 → ℤ → ℝ}
    {j k : Fin 2} (hsum : Summable (γ j k)) (h : ℤ) :
    (∫ μ in Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
        stationarySpectralDensityEntry γ j k μ) = (γ j k h : ℂ) := by
  let F : ℤ → ℝ → ℂ := fun m μ ↦ (1 / (2 * (Real.pi : ℂ))) *
    (Complex.exp (Complex.I * ((h - m : ℤ) : ℂ) * (μ : ℂ)) * (γ j k m : ℂ))
  have hnorm (m : ℤ) : ∫ μ in Ioc (-Real.pi) Real.pi, ‖F m μ‖ = ‖γ j k m‖ := by
    have hc (μ : ℝ) : ‖F m μ‖ = (1 / (2 * Real.pi)) * ‖γ j k m‖ := by
      simp only [F, norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, show Complex.I * ((h - m : ℤ) : ℂ) * (μ : ℂ) =
          ((((h - m : ℤ) : ℝ) * μ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc fun μ _ ↦ hc μ, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos]),
      show Real.pi - -Real.pi = 2 * Real.pi by ring]; field_simp [Real.pi_ne_zero]
  have hcongr : (fun μ : ℝ ↦ Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
        stationarySpectralDensityEntry γ j k μ) = fun μ : ℝ ↦ ∑' m : ℤ, F m μ := by
    ext μ; rw [stationarySpectralDensityEntry_apply, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_; dsimp only [F]
    rw [show Complex.exp (Complex.I * ((h - m : ℤ) : ℂ) * (μ : ℂ)) = Complex.exp (Complex.I *
      (h : ℂ) * (μ : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (μ : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  rw [hcongr, ← integral_tsum_of_summable_integral_norm
    (fun m ↦ (by fun_prop : Continuous (F m)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) (by simpa only [hnorm] using hsum.norm)]
  have hterm (m : ℤ) : (∫ μ in Ioc (-Real.pi) Real.pi, F m μ) =
      if m = h then (γ j k h : ℂ) else 0 := by
    dsimp only [F]; rw [integral_const_mul, integral_mul_const, integral_cexp_int_mul_Ioc (h - m)]
    by_cases hm : m = h
    · subst hm; simp only [sub_self, ↓reduceIte]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    · simp only [sub_ne_zero.mpr (Ne.symm hm), hm, ↓reduceIte, zero_mul, mul_zero]
  simp_rw [hterm]; exact tsum_ite_eq h (fun _ ↦ (γ j k h : ℂ))

/-- `2 × 2` discrete-time stationary spectral density matrix `f¹(μ)`. -/
noncomputable def stationarySpectralDensityMatrix (γ : Fin 2 → Fin 2 → ℤ → ℝ) (μ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun j k ↦ stationarySpectralDensityEntry γ j k μ
theorem stationarySpectralDensityMatrix_def : stationarySpectralDensityMatrix = fun
    (γ : Fin 2 → Fin 2 → ℤ → ℝ) (μ : ℝ) ↦
    Matrix.of fun j k ↦ stationarySpectralDensityEntry γ j k μ := by rfl
@[simp, grind =]
theorem stationarySpectralDensityMatrix_apply (γ : Fin 2 → Fin 2 → ℤ → ℝ) (μ : ℝ) (j k : Fin 2) :
    stationarySpectralDensityMatrix γ μ j k = stationarySpectralDensityEntry γ j k μ := by rfl

/-- `2 × 2` Hurst-offset diagonal matrix `D = diag(H₁ - 1 / 2, H₂ - 1 / 2)`. -/
noncomputable def bivariateFgnDMatrix (H₁ H₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun j : Fin 2 ↦ fbmHurst H₁ H₂ j - 1 / 2
theorem bivariateFgnDMatrix_def : bivariateFgnDMatrix =
    fun (H₁ H₂ : ℝ) ↦ Matrix.diagonal fun j : Fin 2 ↦ fbmHurst H₁ H₂ j - 1 / 2 := by rfl
@[simp, grind =]
theorem bivariateFgnDMatrix_apply (H₁ H₂ : ℝ) (j k : Fin 2) :
    bivariateFgnDMatrix H₁ H₂ j k = if j = k then fbmHurst H₁ H₂ j - 1 / 2 else 0 := by rfl

/-- `(j, k)`-entry `c̃_{jk}` of the `2 × 2` spectral amplitude matrix of 2d fGn. -/
noncomputable def bivariateFgnCEntry (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) : ℂ :=
  bivariateFgnSpectralCoeff kind (fbmHurst H₁ H₂ j) (fbmHurst H₁ H₂ k)
    (if j = k then 1 else ρ) (if j = 0 then σ₁ else σ₂) (if k = 0 then σ₁ else σ₂)
theorem bivariateFgnCEntry_def : bivariateFgnCEntry =
    fun (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (j k : Fin 2) ↦
      bivariateFgnSpectralCoeff kind (fbmHurst H₁ H₂ j) (fbmHurst H₁ H₂ k)
        (if j = k then 1 else ρ) (if j = 0 then σ₁ else σ₂) (if k = 0 then σ₁ else σ₂) := by rfl
@[simp, grind =]
theorem bivariateFgnCEntry_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (j k : Fin 2) :
    bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j k =
      bivariateFgnSpectralCoeff kind (fbmHurst H₁ H₂ j) (fbmHurst H₁ H₂ k)
        (if j = k then 1 else ρ) (if j = 0 then σ₁ else σ₂) (if k = 0 then σ₁ else σ₂) := by rfl

/-- Conjugate-transpose symmetry `c̃_{kj} = conj(c̃_{jk})`. -/
theorem bivariateFgnCEntry_swap (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (j k : Fin 2) :
    bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ k j =
      starRingEnd ℂ (bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j k) := by
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one k with rfl | rfl <;>
    simp only [bivariateFgnCEntry_apply, fin2_one_ne_zero, fin2_one_ne_zero.symm, ↓reduceIte] <;>
    exact bivariateFgnSpectralCoeff_swap _ _ _ _ _ _

/-- Diagonal entries `c̃_{jj}` are real-valued for `H₁, H₂ ∈ (0, 1)`. -/
theorem bivariateFgnCEntry_diag_im_eq_zero (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ σ₁ σ₂ : ℝ) (j : Fin 2) : (bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j j).im = 0 := by
  rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp only [bivariateFgnCEntry_apply, fbmHurst_apply, fin2_one_ne_zero, ↓reduceIte]
  · rw [bivariateFgnSpectralCoeff_self kind hH₁0 hH₁1, Complex.ofReal_im]
  · rw [bivariateFgnSpectralCoeff_self kind hH₂0 hH₂1, Complex.ofReal_im]

/-- Diagonal entries `c̃_{jj}` are positive and real for `H₁, H₂ ∈ (0, 1)` and `σ₁, σ₂ > 0`. -/
theorem bivariateFgnCEntry_diag_pos (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (j : Fin 2) :
    0 < (bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j j).re ∧
      (bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j j).im = 0 := by
  rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp only [bivariateFgnCEntry_apply, fbmHurst_apply, fin2_one_ne_zero, ↓reduceIte]
  · exact bivariateFgnSpectralCoeff_self_pos kind hH₁0 hH₁1 hσ₁
  · exact bivariateFgnSpectralCoeff_self_pos kind hH₂0 hH₂1 hσ₂

/-- `2 × 2` spectral amplitude matrix `C̃ = [c̃_{jk}]_{j, k : Fin 2}` of 2d fGn. -/
noncomputable def bivariateFgnCMatrix (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun j k ↦ bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j k
theorem bivariateFgnCMatrix_def : bivariateFgnCMatrix = fun (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ : ℝ) ↦ Matrix.of fun j k ↦ bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j k := by rfl
@[simp, grind =]
theorem bivariateFgnCMatrix_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (j k : Fin 2) :
    bivariateFgnCMatrix kind H₁ H₂ ρ σ₁ σ₂ j k =
      bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j k := by rfl

/-- `bivariateFgnCMatrix` is Hermitian: `C̃ᴴ = C̃`. -/
theorem bivariateFgnCMatrix_conjTranspose (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    (bivariateFgnCMatrix kind H₁ H₂ ρ σ₁ σ₂)ᴴ = bivariateFgnCMatrix kind H₁ H₂ ρ σ₁ σ₂ := by
  ext j k; rw [Matrix.conjTranspose_apply, Complex.star_def, bivariateFgnCMatrix_apply,
    bivariateFgnCMatrix_apply, bivariateFgnCEntry_swap, Complex.conj_conj]

/-- Positive diagonal scaling `(x)_+^{-D}` acting via `posRpow (-(H_j - 1 / 2)) x`. -/
noncomputable def bivariateFgnPosDiag (H₁ H₂ x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j : Fin 2 ↦ ((posRpow (-(fbmHurst H₁ H₂ j - 1 / 2)) x : ℝ) : ℂ)
theorem bivariateFgnPosDiag_def : bivariateFgnPosDiag = fun (H₁ H₂ x : ℝ) ↦
    Matrix.diagonal fun j : Fin 2 ↦ ((posRpow (-(fbmHurst H₁ H₂ j - 1 / 2)) x : ℝ) : ℂ) := by rfl
@[simp, grind =]
theorem bivariateFgnPosDiag_apply (H₁ H₂ x : ℝ) (j k : Fin 2) :
    bivariateFgnPosDiag H₁ H₂ x j k =
      if j = k then ((posRpow (-(fbmHurst H₁ H₂ j - 1 / 2)) x : ℝ) : ℂ) else 0 := by rfl

/-- Negative diagonal scaling `(x)_-^{-D} = (-x)_+^{-D}`. -/
noncomputable def bivariateFgnNegDiag (H₁ H₂ x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  bivariateFgnPosDiag H₁ H₂ (-x)
theorem bivariateFgnNegDiag_def :
    bivariateFgnNegDiag = fun (H₁ H₂ x : ℝ) ↦ bivariateFgnPosDiag H₁ H₂ (-x) := by rfl
@[simp, grind =]
theorem bivariateFgnNegDiag_apply (H₁ H₂ x : ℝ) (j k : Fin 2) :
    bivariateFgnNegDiag H₁ H₂ x j k =
      if j = k then ((posRpow (-(fbmHurst H₁ H₂ j - 1 / 2)) (-x) : ℝ) : ℂ) else 0 := by rfl

/-- `(j, k)`-entry `f_{jk}¹(μ)` of the cross-spectral density matrix of 2d fGn. -/
noncomputable def bivariateFgnSpectralEntry (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) (μ : ℝ) : ℂ :=
  bivariateFgnSpectralDensity kind (fbmHurst H₁ H₂ j) (fbmHurst H₁ H₂ k)
    (if j = k then 1 else ρ) (if j = 0 then σ₁ else σ₂) (if k = 0 then σ₁ else σ₂) μ
theorem bivariateFgnSpectralEntry_def : bivariateFgnSpectralEntry =
    fun (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) (j k : Fin 2) (μ : ℝ) ↦
      bivariateFgnSpectralDensity kind (fbmHurst H₁ H₂ j) (fbmHurst H₁ H₂ k)
        (if j = k then 1 else ρ) (if j = 0 then σ₁ else σ₂)
        (if k = 0 then σ₁ else σ₂) μ := by rfl
@[simp, grind =]
theorem bivariateFgnSpectralEntry_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) (μ : ℝ) : bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ =
      bivariateFgnSpectralDensity kind (fbmHurst H₁ H₂ j) (fbmHurst H₁ H₂ k)
        (if j = k then 1 else ρ) (if j = 0 then σ₁ else σ₂)
        (if k = 0 then σ₁ else σ₂) μ := by rfl

/-- Conjugate-transpose symmetry `f_{kj}¹(μ) = conj(f_{jk}¹(μ))`. -/
theorem bivariateFgnSpectralEntry_swap (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) (μ : ℝ) : bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ k j μ =
      starRingEnd ℂ (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ) := by
  rcases fin2_eq_zero_or_one j with rfl | rfl <;> rcases fin2_eq_zero_or_one k with rfl | rfl <;>
    simp only [bivariateFgnSpectralEntry_apply, fin2_one_ne_zero, fin2_one_ne_zero.symm,
      ↓reduceIte] <;> exact bivariateFgnSpectralDensity_swap _ _ _ _ _ _ _

/-- Reflection symmetry `f_{jk}¹(-μ) = conj(f_{jk}¹(μ))`. -/
theorem bivariateFgnSpectralEntry_neg (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) (μ : ℝ) : bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k (-μ) =
      starRingEnd ℂ (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ) :=
  bivariateFgnSpectralDensity_neg _ _ _ _ _ _ _

/-- Diagonal entries `f_{jj}¹(μ)` are real-valued. -/
theorem bivariateFgnSpectralEntry_diag_im_eq_zero (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ : ℝ) (j : Fin 2) (μ : ℝ) :
    (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j j μ).im = 0 := by
  simp only [bivariateFgnSpectralEntry_apply, ↓reduceIte]
  exact bivariateFgnSpectralDensity_self_im_eq_zero kind _ 1 _ μ

/-- `2π`-periodicity of `bivariateFgnSpectralEntry`. -/
theorem bivariateFgnSpectralEntry_periodic (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) :
    Function.Periodic (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k) (2 * Real.pi) := fun μ ↦
  bivariateFgnSpectralDensity_periodic _ _ _ _ _ _ μ
private lemma bivariateFgnCovEntry_funext (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (j k : Fin 2) : bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k =
      bivariateFgnCov kind (fbmHurst H₁ H₂ j) (fbmHurst H₁ H₂ k) (if j = k then 1 else ρ)
        (if j = 0 then σ₁ else σ₂) (if k = 0 then σ₁ else σ₂) := by
  ext h; fin_cases j <;> fin_cases k <;> simp [bivariateFgnCovEntry_apply, fbmHurst_apply]

/-- Integrability of `bivariateFgnSpectralEntry` on `Ioc (-π) π` for `H₁, H₂ ∈ (0, 1)`. -/
theorem integrableOn_bivariateFgnSpectralEntry_Ioc (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ σ₁ σ₂ : ℝ) (j k : Fin 2) : IntegrableOn (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k)
      (Ioc (-Real.pi) Real.pi) volume := by
  simpa only [bivariateFgnSpectralEntry_def] using integrableOn_bivariateFgnSpectralDensity_Ioc kind
    (fbmHurst_pos hH₁0 hH₂0 j) (fbmHurst_lt_one hH₁1 hH₂1 j)
    (fbmHurst_pos hH₁0 hH₂0 k) (fbmHurst_lt_one hH₁1 hH₂1 k) _ _ _

/-- Bochner–Herglotz spectral representation of `bivariateFgnSpectralEntry` on `(0, 1)²`. -/
theorem integral_exp_mul_bivariateFgnSpectralEntry (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ σ₁ σ₂ : ℝ) (j k : Fin 2) (h : ℤ) :
    (∫ μ in Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
        bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ) =
      (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k h : ℂ) := by
  rw [congrFun (bivariateFgnCovEntry_funext kind H₁ H₂ ρ σ₁ σ₂ j k) h]
  simpa only [bivariateFgnSpectralEntry_apply] using integral_exp_mul_bivariateFgnSpectralDensity
    kind (fbmHurst_pos hH₁0 hH₂0 j) (fbmHurst_lt_one hH₁1 hH₂1 j)
    (fbmHurst_pos hH₁0 hH₂0 k) (fbmHurst_lt_one hH₁1 hH₂1 k) _ _ _ h

/-- Process-level Bochner–Herglotz representation for `bivariateFgnCoord` on `P₁.prod P₂`. -/
theorem integral_exp_mul_bivariateFgnSpectralEntry_eq_covariance
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ} {B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ}
    (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
    (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
    (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
    (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂)
    (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ : ℝ) (j k : Fin 2) (n h : ℤ) :
    (∫ μ in Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
        bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ) =
      (cov[bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ j (n + h),
          bivariateFgnCoord hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ k n;
          P₁.prod P₂] : ℂ) := by
  rw [integral_exp_mul_bivariateFgnSpectralEntry kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ j k h,
    bivariateFgnCoord_covariance_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
      hH₁0 hH₁1 hH₂0 hH₂1 hρ σ₁ σ₂ j k n h]

/-- Entrywise `ℓ¹(ℤ)` Fourier series equality off `2πℤ` for `bivariateFgnSpectralEntry`. -/
theorem bivariateFgnSpectralEntry_eq_stationarySpectralDensityEntry (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    {ρ σ₁ σ₂ : ℝ} {j k : Fin 2} (hsum : Summable (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k))
    {μ : ℝ} (hμ : ∀ m : ℤ, μ ≠ 2 * Real.pi * (m : ℝ)) :
    bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ =
      stationarySpectralDensityEntry (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂) j k μ := by
  have hcov_eq := bivariateFgnCovEntry_funext kind H₁ H₂ ρ σ₁ σ₂ j k
  rw [bivariateFgnSpectralEntry_apply, bivariateFgnSpectralDensity_eq_tsum_of_summable kind
    (fbmHurst_pos hH₁0 hH₂0 j) (fbmHurst_lt_one hH₁1 hH₂1 j) (fbmHurst_pos hH₁0 hH₂0 k)
    (fbmHurst_lt_one hH₁1 hH₂1 k) (hcov_eq ▸ hsum) hμ, stationarySpectralDensityEntry_apply]
  simp_rw [← hcov_eq]

/-- If `H_j + H_k < 1`, `bivariateFgnSpectralEntry` equals its `ℓ¹(ℤ)` Fourier series off `2πℤ`. -/
theorem bivariateFgnSpectralEntry_eq_stationarySpectralDensityEntry_of_add_lt_one
    (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ : ℝ) {j k : Fin 2}
    (hadd : fbmHurst H₁ H₂ j + fbmHurst H₁ H₂ k < 1)
    {μ : ℝ} (hμ : ∀ m : ℤ, μ ≠ 2 * Real.pi * (m : ℝ)) :
    bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ =
      stationarySpectralDensityEntry (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂) j k μ := by
  refine bivariateFgnSpectralEntry_eq_stationarySpectralDensityEntry kind hH₁0 hH₁1 hH₂0 hH₂1 ?_ hμ
  rw [bivariateFgnCovEntry_funext]; exact summable_bivariateFgnCov_of_add_lt_one kind hadd _ _ _

/-- `2 × 2` cross-spectral density matrix `f¹(μ) = [f_{jk}¹(μ)]_{j, k : Fin 2}` of 2d fGn. -/
noncomputable def bivariateFgnSpectralMatrix (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j k ↦ bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ
theorem bivariateFgnSpectralMatrix_def : bivariateFgnSpectralMatrix =
    fun (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) ↦
      Matrix.of fun j k ↦ bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ := by rfl
@[simp, grind =]
theorem bivariateFgnSpectralMatrix_apply (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) (j k : Fin 2) : bivariateFgnSpectralMatrix kind H₁ H₂ ρ σ₁ σ₂ μ j k =
      bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ := by rfl

/-- `bivariateFgnSpectralMatrix` is Hermitian: `f¹(μ)ᴴ = f¹(μ)`. -/
theorem bivariateFgnSpectralMatrix_conjTranspose (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) : (bivariateFgnSpectralMatrix kind H₁ H₂ ρ σ₁ σ₂ μ)ᴴ =
      bivariateFgnSpectralMatrix kind H₁ H₂ ρ σ₁ σ₂ μ := by
  ext j k; rw [Matrix.conjTranspose_apply, Complex.star_def, bivariateFgnSpectralMatrix_apply,
    bivariateFgnSpectralMatrix_apply, bivariateFgnSpectralEntry_swap, Complex.conj_conj]

/-- Frequency reflection conjugates `bivariateFgnSpectralMatrix` entrywise. -/
theorem bivariateFgnSpectralMatrix_neg (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) :
    bivariateFgnSpectralMatrix kind H₁ H₂ ρ σ₁ σ₂ (-μ) =
      (bivariateFgnSpectralMatrix kind H₁ H₂ ρ σ₁ σ₂ μ).map (starRingEnd ℂ) := by
  ext j k; rw [bivariateFgnSpectralMatrix_apply, Matrix.map_apply,
    bivariateFgnSpectralMatrix_apply, bivariateFgnSpectralEntry_neg]

/-- `2π`-periodicity of `bivariateFgnSpectralMatrix`. -/
theorem bivariateFgnSpectralMatrix_periodic (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    Function.Periodic (bivariateFgnSpectralMatrix kind H₁ H₂ ρ σ₁ σ₂) (2 * Real.pi) := fun μ ↦ by
  ext j k; exact bivariateFgnSpectralEntry_periodic kind H₁ H₂ ρ σ₁ σ₂ j k μ
private lemma posRpow_mul_posRpow (β₁ β₂ x : ℝ) :
    posRpow β₁ x * posRpow β₂ x = posRpow (β₁ + β₂) x := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [posRpow_of_pos hx, posRpow_of_pos hx, posRpow_of_pos hx, ← Real.rpow_add hx]
  · rw [posRpow_of_nonpos hx, posRpow_of_nonpos hx, posRpow_of_nonpos hx, mul_zero]
private lemma bivariateFgnPosDiag_mul_matrix_mul_posDiag (H₁ H₂ x : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin 2) :
    (bivariateFgnPosDiag H₁ H₂ x * M * bivariateFgnPosDiag H₁ H₂ x) j k =
      ((posRpow (1 - fbmHurst H₁ H₂ j - fbmHurst H₁ H₂ k) x : ℝ) : ℂ) * M j k := by
  simp only [bivariateFgnPosDiag_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [mul_right_comm, ← Complex.ofReal_mul, posRpow_mul_posRpow, show -(fbmHurst H₁ H₂ j - 1 / 2)
    + -(fbmHurst H₁ H₂ k - 1 / 2) = 1 - fbmHurst H₁ H₂ j - fbmHurst H₁ H₂ k by ring]

/-- Folded `2 × 2` matrix series representation of `bivariateFgnSpectralMatrix` for `0 < H₁, H₂`. -/
theorem bivariateFgnSpectralMatrix_eq_tsum (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ μ : ℝ) :
    bivariateFgnSpectralMatrix kind H₁ H₂ ρ σ₁ σ₂ μ =
      ((‖1 - Complex.exp (-Complex.I * (μ : ℂ))‖ ^ 2 : ℝ) : ℂ) •
        ∑' n : ℤ, (1 / (((μ + 2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) •
          (bivariateFgnPosDiag H₁ H₂ (μ + 2 * Real.pi * (n : ℝ)) *
              bivariateFgnCMatrix kind H₁ H₂ ρ σ₁ σ₂ *
              bivariateFgnPosDiag H₁ H₂ (μ + 2 * Real.pi * (n : ℝ)) +
            bivariateFgnNegDiag H₁ H₂ (μ + 2 * Real.pi * (n : ℝ)) *
              (bivariateFgnCMatrix kind H₁ H₂ ρ σ₁ σ₂).map (starRingEnd ℂ) *
              bivariateFgnNegDiag H₁ H₂ (μ + 2 * Real.pi * (n : ℝ))) := by
  let M : ℤ → Matrix (Fin 2) (Fin 2) ℂ := fun n ↦
    let x := μ + 2 * Real.pi * (n : ℝ); let C := bivariateFgnCMatrix kind H₁ H₂ ρ σ₁ σ₂
    (1 / ((x ^ 2 : ℝ) : ℂ)) • (bivariateFgnPosDiag H₁ H₂ x * C * bivariateFgnPosDiag H₁ H₂ x +
      bivariateFgnNegDiag H₁ H₂ x * C.map (starRingEnd ℂ) * bivariateFgnNegDiag H₁ H₂ x)
  have hM (n j k) : M n j k = bivariateFgnSpectralTerm kind (fbmHurst H₁ H₂ j)
      (fbmHurst H₁ H₂ k) (if j = k then 1 else ρ) (if j = 0 then σ₁ else σ₂)
      (if k = 0 then σ₁ else σ₂) μ n := by
    simp only [M, one_div, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      bivariateFgnNegDiag_def, bivariateFgnPosDiag_mul_matrix_mul_posDiag, Matrix.map_apply,
      bivariateFgnCMatrix_apply, bivariateFgnSpectralTerm_apply, bivariateFgnCEntry_apply]
    rw [mul_comm, div_eq_mul_inv]
  have hsum : HasSum M (Matrix.of fun j k ↦ ∑' n : ℤ, M n j k) :=
    Pi.hasSum.mpr fun j ↦ Pi.hasSum.mpr fun k ↦ by
      simpa only [hM, Matrix.of_apply] using (summable_bivariateFgnSpectralTerm kind
        (fbmHurst_pos hH₁0 hH₂0 j) (fbmHurst_pos hH₁0 hH₂0 k) _ _ _ μ).hasSum
  ext j k; change _ = (_ • ∑' n : ℤ, M n) j k
  rw [hsum.tsum_eq, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    bivariateFgnSpectralMatrix_apply, bivariateFgnSpectralEntry_apply,
    bivariateFgnSpectralDensity_apply]; congr 1; exact tsum_congr fun n ↦ (hM n j k).symm

/-- Matrix-valued `ℓ¹(ℤ)` Fourier series representation for `0 < H₁, H₂ < 1 / 2` off `2πℤ`. -/
theorem bivariateFgnSpectralMatrix_eq_stationarySpectralDensityMatrix
    (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁h : H₁ < 1 / 2)
    (hH₂0 : 0 < H₂) (hH₂h : H₂ < 1 / 2) (ρ σ₁ σ₂ : ℝ)
    {μ : ℝ} (hμ : ∀ m : ℤ, μ ≠ 2 * Real.pi * (m : ℝ)) :
    bivariateFgnSpectralMatrix kind H₁ H₂ ρ σ₁ σ₂ μ =
      stationarySpectralDensityMatrix (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂) μ := by
  ext j k; rw [bivariateFgnSpectralMatrix_apply, stationarySpectralDensityMatrix_apply]
  exact bivariateFgnSpectralEntry_eq_stationarySpectralDensityEntry_of_add_lt_one kind hH₁0
    (by linarith) hH₂0 (by linarith) ρ σ₁ σ₂
    (by fin_cases j <;> fin_cases k <;> simp [fbmHurst_apply] <;> linarith) hμ

/-- Entrywise small-frequency asymptotic as `μ → 0⁺` (`𝓝[>] 0`) for `0 < H₁, H₂`. -/
theorem tendsto_bivariateFgnSpectralEntry_nhdsGT_zero (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ : ℝ) (j k : Fin 2) :
    Tendsto (fun μ : ℝ ↦ bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ /
        ((μ ^ (-(fbmHurst H₁ H₂ j + fbmHurst H₁ H₂ k - 1)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j k)) := by
  simpa only [bivariateFgnSpectralEntry_apply, bivariateFgnCEntry_apply] using
    tendsto_bivariateFgnSpectralDensity_nhdsGT_zero kind
      (fbmHurst_pos hH₁0 hH₂0 j) (fbmHurst_pos hH₁0 hH₂0 k) _ _ _

/-- Entrywise small-frequency asymptotic as `μ → 0⁻` (`𝓝[<] 0`) for `0 < H₁, H₂`. -/
theorem tendsto_bivariateFgnSpectralEntry_nhdsLT_zero (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ : ℝ) (j k : Fin 2) :
    Tendsto (fun μ : ℝ ↦ bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ /
        ((((-μ) ^ (-(fbmHurst H₁ H₂ j + fbmHurst H₁ H₂ k - 1)) : ℝ) : ℂ)))
      (𝓝[<] 0) (𝓝 (starRingEnd ℂ (bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j k))) := by
  simpa only [bivariateFgnSpectralEntry_apply, bivariateFgnCEntry_apply] using
    tendsto_bivariateFgnSpectralDensity_nhdsLT_zero kind
      (fbmHurst_pos hH₁0 hH₂0 j) (fbmHurst_pos hH₁0 hH₂0 k) _ _ _

/-- Two-sided punctured-neighborhood real-part asymptotic as `μ → 0` (`𝓝[≠] 0`). -/
theorem tendsto_re_bivariateFgnSpectralEntry_nhdsNE_zero (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ : ℝ) (j k : Fin 2) :
    Tendsto (fun μ : ℝ ↦ (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k μ).re /
        |μ| ^ (-(fbmHurst H₁ H₂ j + fbmHurst H₁ H₂ k - 1)))
      (𝓝[≠] 0) (𝓝 (bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j k).re) := by
  simpa only [bivariateFgnSpectralEntry_apply, bivariateFgnCEntry_apply] using
    tendsto_re_bivariateFgnSpectralDensity_nhdsNE_zero kind
      (fbmHurst_pos hH₁0 hH₂0 j) (fbmHurst_pos hH₁0 hH₂0 k) _ _ _

/-- Two-sided diagonal asymptotic `f_{jj}¹(μ) / |μ|^{-(2 H_j - 1)} → c̃_{jj}` in `𝓝[≠] 0`. -/
theorem tendsto_bivariateFgnSpectralEntry_diag_nhdsNE_zero (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ : ℝ) (j : Fin 2) :
    Tendsto (fun μ : ℝ ↦ bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j j μ /
        ((|μ| ^ (-(2 * fbmHurst H₁ H₂ j - 1)) : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j j)) := by
  simpa only [bivariateFgnSpectralEntry_apply, bivariateFgnCEntry_apply, ↓reduceIte] using
    tendsto_bivariateFgnSpectralDensity_self_nhdsNE_zero kind
      (fbmHurst_pos hH₁0 hH₂0 j) 1 (if j = 0 then σ₁ else σ₂) (if j = 0 then σ₁ else σ₂)

/-- Matrix small-frequency scaling limit `μ^D f¹(μ) μ^D → C̃` as `μ → 0⁺` (`𝓝[>] 0`). -/
theorem tendsto_bivariateFgnSpectralMatrix_nhdsGT_zero (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ : ℝ) :
    Tendsto (fun μ : ℝ ↦
        (Matrix.diagonal fun j : Fin 2 ↦ ((μ ^ (fbmHurst H₁ H₂ j - 1 / 2) : ℝ) : ℂ)) *
          bivariateFgnSpectralMatrix kind H₁ H₂ ρ σ₁ σ₂ μ *
          (Matrix.diagonal fun j : Fin 2 ↦ ((μ ^ (fbmHurst H₁ H₂ j - 1 / 2) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (bivariateFgnCMatrix kind H₁ H₂ ρ σ₁ σ₂)) := by
  refine tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦
    (tendsto_bivariateFgnSpectralEntry_nhdsGT_zero kind hH₁0 hH₂0 ρ σ₁ σ₂ j k).congr'
      (Eventually.mono self_mem_nhdsWithin fun μ (hμ : 0 < μ) ↦ ?_)
  have hpow : (μ ^ (fbmHurst H₁ H₂ j - 1 / 2) * μ ^ (fbmHurst H₁ H₂ k - 1 / 2) : ℝ) =
      (μ ^ (-(fbmHurst H₁ H₂ j + fbmHurst H₁ H₂ k - 1)))⁻¹ := by
    rw [← Real.rpow_add hμ, ← Real.rpow_neg hμ.le]; congr 1; ring
  dsimp only; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, bivariateFgnSpectralMatrix_apply,
    mul_right_comm, ← Complex.ofReal_mul, hpow, Complex.ofReal_inv, inv_mul_eq_div]

/-- Entrywise asymptotic equivalence `f¹_{jk}(μ) ~ ((μ)_+^{-D} C̃ (μ)_+^{-D})_{jk}` as `μ → 0⁺`. -/
theorem isEquivalent_bivariateFgnSpectralMatrix_entry_nhdsGT_zero (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ : ℝ) (j k : Fin 2) :
    (fun μ : ℝ ↦ bivariateFgnSpectralMatrix kind H₁ H₂ ρ σ₁ σ₂ μ j k) ~[𝓝[>] 0]
      (fun μ : ℝ ↦ (bivariateFgnPosDiag H₁ H₂ μ * bivariateFgnCMatrix kind H₁ H₂ ρ σ₁ σ₂ *
        bivariateFgnPosDiag H₁ H₂ μ) j k) := by
  by_cases hc : bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j k = 0
  · have h0 (μ : ℝ) : bivariateFgnSpectralMatrix kind H₁ H₂ ρ σ₁ σ₂ μ j k = 0 := by
      simp only [bivariateFgnSpectralMatrix_apply, bivariateFgnSpectralEntry_apply,
        bivariateFgnSpectralDensity_apply, bivariateFgnSpectralTerm_apply,
        show bivariateFgnSpectralCoeff kind _ _ _ _ _ = 0 from hc, map_zero, mul_zero, add_zero,
        zero_div, tsum_zero]
    rw [funext h0, show (fun μ ↦ (bivariateFgnPosDiag H₁ H₂ μ * bivariateFgnCMatrix kind H₁ H₂ ρ
      σ₁ σ₂ * bivariateFgnPosDiag H₁ H₂ μ) j k) = 0 from funext fun μ ↦ by
      rw [Pi.zero_apply, bivariateFgnPosDiag_mul_matrix_mul_posDiag, bivariateFgnCMatrix_apply,
        hc, mul_zero]]
    exact Asymptotics.IsEquivalent.refl
  · refine (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.mono self_mem_nhdsWithin fun μ
        (hμ : 0 < μ) ↦ ?_)).mpr ?_
    · rw [bivariateFgnPosDiag_mul_matrix_mul_posDiag, bivariateFgnCMatrix_apply, posRpow_of_pos hμ]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hμ _).ne') hc
    · refine (div_self hc ▸ (tendsto_bivariateFgnSpectralEntry_nhdsGT_zero kind hH₁0 hH₂0 ρ σ₁ σ₂
          j k).div_const _).congr' (Eventually.mono self_mem_nhdsWithin fun μ (hμ : 0 < μ) ↦ ?_)
      rw [Pi.div_apply, bivariateFgnSpectralMatrix_apply,
        bivariateFgnPosDiag_mul_matrix_mul_posDiag, bivariateFgnCMatrix_apply, posRpow_of_pos hμ,
        show 1 - fbmHurst H₁ H₂ j - fbmHurst H₁ H₂ k =
          -(fbmHurst H₁ H₂ j + fbmHurst H₁ H₂ k - 1) by ring,
        div_div, mul_comm _ (bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ j k)]

/-! ### 2. Discrete Bohr–Cesàro Cyclic Autocorrelation Characterization -/

/-- Discrete Bohr–Cesàro Fourier coefficient `c` of `g : ℕ → ℂ` at frequency `α : ℝ`. -/
noncomputable def HasBohrFourierCoeff (g : ℕ → ℂ) (α : ℝ) (c : ℂ) : Prop :=
  Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ Finset.range N,
      g n * Complex.exp (-Complex.I * (α : ℂ) * (n : ℂ))) atTop (𝓝 c)
theorem hasBohrFourierCoeff_def : HasBohrFourierCoeff = fun (g : ℕ → ℂ) (α : ℝ) (c : ℂ) ↦
    Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ Finset.range N,
      g n * Complex.exp (-Complex.I * (α : ℂ) * (n : ℂ))) atTop (𝓝 c) := by rfl
@[simp, grind =]
theorem hasBohrFourierCoeff_iff (g : ℕ → ℂ) (α : ℝ) (c : ℂ) : HasBohrFourierCoeff g α c ↔
    Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) • ∑ n ∈ Finset.range N,
        g n * Complex.exp (-Complex.I * (α : ℂ) * (n : ℂ))) atTop (𝓝 c) := by rfl

/-- Uniqueness of the discrete Bohr–Cesàro Fourier coefficient at frequency `α`. -/
theorem HasBohrFourierCoeff.unique {g : ℕ → ℂ} {α : ℝ} {c₁ c₂ : ℂ}
    (h₁ : HasBohrFourierCoeff g α c₁) (h₂ : HasBohrFourierCoeff g α c₂) : c₁ = c₂ :=
  tendsto_nhds_unique h₁ h₂
private lemma hasBohrFourierCoeff_add {g₁ g₂ : ℕ → ℂ} {α : ℝ} {c₁ c₂ : ℂ}
    (h₁ : HasBohrFourierCoeff g₁ α c₁) (h₂ : HasBohrFourierCoeff g₂ α c₂) :
    HasBohrFourierCoeff (fun n ↦ g₁ n + g₂ n) α (c₁ + c₂) := by
  rw [hasBohrFourierCoeff_iff]; convert h₁.add h₂ using 2 with N; simp_rw [add_mul,
    Finset.sum_add_distrib, smul_add]
private lemma hasBohrFourierCoeff_const_mul {g : ℕ → ℂ} {α : ℝ} (a : ℂ) {c : ℂ}
    (h : HasBohrFourierCoeff g α c) : HasBohrFourierCoeff (fun n ↦ a * g n) α (a * c) := by
  rw [hasBohrFourierCoeff_iff]; convert tendsto_const_nhds.mul h using 2 with N; simp_rw [mul_assoc,
    ← Finset.mul_sum, Complex.real_smul]; ring

/-- Discrete character orthogonality on `ℕ` when `θ - α ∈ 2πℤ`. -/
theorem hasBohrFourierCoeff_cexp_eq_one {θ α : ℝ} (h : ∃ k : ℤ, θ - α = 2 * Real.pi * (k : ℝ)) :
    HasBohrFourierCoeff (fun n : ℕ ↦ Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ))) α 1 := by
  obtain ⟨k, hk⟩ := h
  have hkℂ : (θ : ℂ) - (α : ℂ) = 2 * (Real.pi : ℂ) * (k : ℂ) := by exact_mod_cast hk
  rw [hasBohrFourierCoeff_iff]; refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hterm (n : ℕ) : Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) *
      Complex.exp (-Complex.I * (α : ℂ) * (n : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (θ : ℂ) * (n : ℂ) + -Complex.I * (α : ℂ) * (n : ℂ)
      = ((k * (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; linear_combination Complex.I * (n : ℂ) * hkℂ, Complex.exp_int_mul_two_pi_mul_I]
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))).symm

/-- Discrete character orthogonality on `ℕ` when `θ - α ∉ 2πℤ`. -/
theorem hasBohrFourierCoeff_cexp_eq_zero {θ α : ℝ}
    (h : ∀ k : ℤ, θ - α ≠ 2 * Real.pi * (k : ℝ)) :
    HasBohrFourierCoeff (fun n : ℕ ↦ Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ))) α 0 := by
  rw [hasBohrFourierCoeff_iff]; let z : ℂ := Complex.exp (Complex.I * ((θ - α : ℝ) : ℂ))
  have hz_ne : z ≠ 1 := fun hz1 ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1; have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat] at him; exact h k (by linarith)
  have hz_norm : ‖z‖ = 1 := by
    rw [show z = Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) by simp [z, mul_comm],
      Complex.norm_exp_ofReal_mul_I]
  simp_rw [show ∀ n : ℕ, Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * Complex.exp (-Complex.I *
    (α : ℂ) * (n : ℂ)) = z ^ n from fun n ↦ by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; push_cast; ring]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [zero_mul, Function.comp_def] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).mul_const (2 / ‖z - 1‖))
  filter_upwards [eventually_ge_atTop 1] with N _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
    eq_div_of_mul_eq (sub_ne_zero.mpr hz_ne) (geom_sum_mul z N), norm_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((norm_sub_le (z ^ N) 1).trans
    (by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num)) (norm_nonneg _)) (by positivity)
private noncomputable abbrev bohrChar (θ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ))
private lemma cfgnCaf_bohr_base (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ)
    {α c₀ c₁ c₂ : ℂ} {β : ℝ} (h0 : HasBohrFourierCoeff (bohrChar 0) β c₀)
    (h1 : HasBohrFourierCoeff (bohrChar (2 * ω₀)) β c₁)
    (h2 : HasBohrFourierCoeff (bohrChar (-(2 * ω₀))) β c₂)
    (hsum : α = cfgnCafZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ h * c₀ +
      cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h * c₁ + cfgnCafNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ h * c₂) :
    HasBohrFourierCoeff (fun n : ℕ ↦ (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ) h : ℂ)) β α := by
  rw [show (fun n : ℕ ↦ (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ) h : ℂ)) = fun n : ℕ ↦
      cfgnCafZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ h * bohrChar 0 n + cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h *
      bohrChar (2 * ω₀) n + cfgnCafNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ h * bohrChar (-(2 * ω₀)) n from
    funext fun n ↦ by rw [cfgnAcvf_eq_caf_sum]; simp [bohrChar, Int.cast_natCast], hsum]
  exact hasBohrFourierCoeff_add (hasBohrFourierCoeff_add (hasBohrFourierCoeff_const_mul _ h0)
    (hasBohrFourierCoeff_const_mul _ h1)) (hasBohrFourierCoeff_const_mul _ h2)

/-- Bohr–Cesàro CAF of `cfgnAcvf` at `0` (`cfgnCafZero`) when `2ω₀ ∉ πℤ`. -/
theorem hasBohrFourierCoeff_cfgnAcvf_zero (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    {ω₀ : ℝ} (hω₀ : ∀ k : ℤ, 2 * ω₀ ≠ (k : ℝ) * Real.pi) (h : ℤ) :
    HasBohrFourierCoeff (fun n : ℕ ↦ (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ) h : ℂ)) 0
      (cfgnCafZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ h) :=
  cfgnCaf_bohr_base kind H₁ H₂ ρ σ₁ σ₂ ω₀ h (hasBohrFourierCoeff_cexp_eq_one ⟨0, by ring⟩)
    (hasBohrFourierCoeff_cexp_eq_zero fun k _ ↦ hω₀ (2 * k) (by push_cast; linarith))
    (hasBohrFourierCoeff_cexp_eq_zero fun k _ ↦ hω₀ (-2 * k) (by push_cast; linarith)) (by ring)

/-- Bohr–Cesàro CAF of `cfgnAcvf` at `2ω₀` (`cfgnCafPos`) when `2ω₀ ∉ πℤ`. -/
theorem hasBohrFourierCoeff_cfgnAcvf_pos (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    {ω₀ : ℝ} (hω₀ : ∀ k : ℤ, 2 * ω₀ ≠ (k : ℝ) * Real.pi) (h : ℤ) :
    HasBohrFourierCoeff (fun n : ℕ ↦ (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ) h : ℂ)) (2 * ω₀)
      (cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h) :=
  cfgnCaf_bohr_base kind H₁ H₂ ρ σ₁ σ₂ ω₀ h
    (hasBohrFourierCoeff_cexp_eq_zero fun k _ ↦ hω₀ (-2 * k) (by push_cast; linarith))
    (hasBohrFourierCoeff_cexp_eq_one ⟨0, by ring⟩)
    (hasBohrFourierCoeff_cexp_eq_zero fun k _ ↦ hω₀ (-k) (by push_cast; linarith)) (by ring)

/-- Bohr–Cesàro CAF of `cfgnAcvf` at `-2ω₀` (`cfgnCafNeg`) when `2ω₀ ∉ πℤ`. -/
theorem hasBohrFourierCoeff_cfgnAcvf_neg (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    {ω₀ : ℝ} (hω₀ : ∀ k : ℤ, 2 * ω₀ ≠ (k : ℝ) * Real.pi) (h : ℤ) :
    HasBohrFourierCoeff (fun n : ℕ ↦ (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ) h : ℂ)) (-2 * ω₀)
      (cfgnCafNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ h) :=
  cfgnCaf_bohr_base kind H₁ H₂ ρ σ₁ σ₂ ω₀ h
    (hasBohrFourierCoeff_cexp_eq_zero fun k _ ↦ hω₀ (2 * k) (by push_cast; linarith))
    (hasBohrFourierCoeff_cexp_eq_zero fun k _ ↦ hω₀ k (by linarith))
    (hasBohrFourierCoeff_cexp_eq_one ⟨0, by ring⟩) (by ring)

/-- When `α, α - 2ω₀, α + 2ω₀ ∉ 2πℤ`, the Bohr–Cesàro CAF of `cfgnAcvf` at `α` vanishes. -/
theorem hasBohrFourierCoeff_cfgnAcvf_other (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ)
    {α : ℝ} (hα0 : ∀ k : ℤ, α ≠ 2 * Real.pi * (k : ℝ))
    (hαpos : ∀ k : ℤ, α - 2 * ω₀ ≠ 2 * Real.pi * (k : ℝ))
    (hαneg : ∀ k : ℤ, α + 2 * ω₀ ≠ 2 * Real.pi * (k : ℝ)) (h : ℤ) :
    HasBohrFourierCoeff (fun n : ℕ ↦ (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ) h : ℂ)) α 0 :=
  cfgnCaf_bohr_base kind H₁ H₂ ρ σ₁ σ₂ ω₀ h
    (hasBohrFourierCoeff_cexp_eq_zero fun k _ ↦ hα0 (-k) (by push_cast; linarith))
    (hasBohrFourierCoeff_cexp_eq_zero fun k _ ↦ hαpos (-k) (by push_cast; linarith))
    (hasBohrFourierCoeff_cexp_eq_zero fun k _ ↦ hαneg (-k) (by push_cast; linarith)) (by ring)

section ProcessCaf
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
  {P₂ : Measure Ω₂} {B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ} {B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ}
  (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
  (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
  (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
  (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂)

private lemma cfgn_cov_nat_eq (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ ω₀ : ℝ) (h : ℤ) :
    (fun n : ℕ ↦ (cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ ((n : ℤ) + h),
      cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ); P₁.prod P₂] : ℂ)) =
      fun n : ℕ ↦ (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ) h : ℂ) :=
  funext fun n ↦ by rw [cfgn_nat_covariance_eq_acvf hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind
    hH₁0 hH₁1 hH₂0 hH₂1 hρ σ₁ σ₂ ω₀ n h]

/-- Process-level Bohr–Cesàro CAF of `cfgn` at frequency `0` on `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
theorem hasBohrFourierCoeff_cfgn_cov_zero (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (σ₁ σ₂ : ℝ) {ω₀ : ℝ} (hω₀ : ∀ k : ℤ, 2 * ω₀ ≠ (k : ℝ) * Real.pi) (h : ℤ) :
    HasBohrFourierCoeff (fun n : ℕ ↦
      (cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ ((n : ℤ) + h),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ); P₁.prod P₂] : ℂ))
      0 (cfgnCafZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ h) :=
  cfgn_cov_nat_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1 hρ σ₁ σ₂ ω₀ h ▸
    hasBohrFourierCoeff_cfgnAcvf_zero kind H₁ H₂ ρ σ₁ σ₂ hω₀ h

/-- Process-level Bohr–Cesàro CAF of `cfgn` at frequency `2ω₀` on `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
theorem hasBohrFourierCoeff_cfgn_cov_pos (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (σ₁ σ₂ : ℝ) {ω₀ : ℝ} (hω₀ : ∀ k : ℤ, 2 * ω₀ ≠ (k : ℝ) * Real.pi) (h : ℤ) :
    HasBohrFourierCoeff (fun n : ℕ ↦
      (cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ ((n : ℤ) + h),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ); P₁.prod P₂] : ℂ))
      (2 * ω₀) (cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h) :=
  cfgn_cov_nat_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1 hρ σ₁ σ₂ ω₀ h ▸
    hasBohrFourierCoeff_cfgnAcvf_pos kind H₁ H₂ ρ σ₁ σ₂ hω₀ h

/-- Process-level Bohr–Cesàro CAF of `cfgn` at frequency `-2ω₀` on `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
theorem hasBohrFourierCoeff_cfgn_cov_neg (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (σ₁ σ₂ : ℝ) {ω₀ : ℝ} (hω₀ : ∀ k : ℤ, 2 * ω₀ ≠ (k : ℝ) * Real.pi) (h : ℤ) :
    HasBohrFourierCoeff (fun n : ℕ ↦
      (cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ ((n : ℤ) + h),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ); P₁.prod P₂] : ℂ))
      (-2 * ω₀) (cfgnCafNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ h) :=
  cfgn_cov_nat_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1 hρ σ₁ σ₂ ω₀ h ▸
    hasBohrFourierCoeff_cfgnAcvf_neg kind H₁ H₂ ρ σ₁ σ₂ hω₀ h

/-- Process-level vanishing of off-spectrum Bohr–Cesàro CAFs of `cfgn` on `P₁.prod P₂`. -/
theorem hasBohrFourierCoeff_cfgn_cov_other (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (σ₁ σ₂ ω₀ : ℝ) {α : ℝ} (hα0 : ∀ k : ℤ, α ≠ 2 * Real.pi * (k : ℝ))
    (hαpos : ∀ k : ℤ, α - 2 * ω₀ ≠ 2 * Real.pi * (k : ℝ))
    (hαneg : ∀ k : ℤ, α + 2 * ω₀ ≠ 2 * Real.pi * (k : ℝ)) (h : ℤ) :
    HasBohrFourierCoeff (fun n : ℕ ↦
      (cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ ((n : ℤ) + h),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ); P₁.prod P₂] : ℂ))
      α 0 :=
  cfgn_cov_nat_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1 hρ σ₁ σ₂ ω₀ h ▸
    hasBohrFourierCoeff_cfgnAcvf_other kind H₁ H₂ ρ σ₁ σ₂ ω₀ hα0 hαpos hαneg h
end ProcessCaf
private lemma bivariateFgnCov_self_zero_eq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (kind : BivariateFbmKind) (σ : ℝ) : bivariateFgnCov kind H H 1 σ σ 0 = σ ^ 2 := by
  simp only [bivariateFgnCov_apply, bivariateFbmWeight_self_one hH0 hH1, Int.cast_zero, zero_add,
    zero_sub, abs_one, abs_neg, abs_zero, Real.one_rpow,
    Real.zero_rpow (by linarith : H + H ≠ 0)]; ring
private lemma bivariateFgnCov_self_one_eq {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (kind : BivariateFbmKind) (σ : ℝ) :
    bivariateFgnCov kind H H 1 σ σ 1 = (σ ^ 2 / 2) * ((2 : ℝ) ^ (2 * H) - 2) := by
  rw [bivariateFgnCov_apply, bivariateFbmWeight_self_one hH0 hH1,
    bivariateFbmWeight_self_one hH0 hH1, bivariateFbmWeight_self_one hH0 hH1, Int.cast_one,
    sub_self, abs_zero, Real.zero_rpow (by linarith : H + H ≠ 0), abs_one, Real.one_rpow,
    show (1 : ℝ) + 1 = 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show H + H = 2 * H by ring]; ring
private lemma bivariateFgnCov_rho_zero (kind : BivariateFbmKind) (H₁ H₂ σ₁ σ₂ : ℝ) (h : ℤ) :
    bivariateFgnCov kind H₁ H₂ 0 σ₁ σ₂ h = 0 := by
  have hw (u : ℝ) : bivariateFbmWeight kind H₁ H₂ 0 u = 0 := by
    cases kind <;> simp [bivariateFbmWeight_apply, bivariateFbmRho_apply, bivariateFbmEta_apply]
  rw [bivariateFgnCov_apply, hw, hw, hw]; ring

/-- For `H₁, H₂ ∈ (0, 1)`, `σ₁, σ₂ > 0`, `R_Y^{2ω₀} ≡ 0` iff `H₁ = H₂ ∧ σ₁ = σ₂ ∧ ρ = 0`. -/
theorem cfgnCafPos_forall_eq_zero_iff (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (ω₀ : ℝ) :
    (∀ h : ℤ, cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h = 0) ↔ H₁ = H₂ ∧ σ₁ = σ₂ ∧ ρ = 0 := by
  constructor
  · intro hall
    have hri (h : ℤ) : bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 h = bivariateFgnCovEntry kind
        H₁ H₂ ρ σ₁ σ₂ 1 1 h ∧ bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h +
        bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h = 0 := by
      have hf := (mul_eq_zero.mp (by simpa only [cfgnCafPos_apply] using hall h)).resolve_left
        (div_ne_zero (Complex.exp_ne_zero _) (by norm_num))
      have hre := congrArg Complex.re hf; have him := congrArg Complex.im hf
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
      exact ⟨by linarith, by linarith⟩
    have hd0 : bivariateFgnCov kind H₁ H₁ 1 σ₁ σ₁ 0 = bivariateFgnCov kind H₂ H₂ 1 σ₂ σ₂ 0 := by
      simpa only [bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte] using (hri 0).1
    rw [bivariateFgnCov_self_zero_eq hH₁0 hH₁1, bivariateFgnCov_self_zero_eq hH₂0 hH₂1] at hd0
    obtain rfl : σ₁ = σ₂ := by nlinarith
    have hd1 : bivariateFgnCov kind H₁ H₁ 1 σ₁ σ₁ 1 = bivariateFgnCov kind H₂ H₂ 1 σ₁ σ₁ 1 := by
      simpa only [bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte] using (hri 1).1
    rw [bivariateFgnCov_self_one_eq hH₁0 hH₁1, bivariateFgnCov_self_one_eq hH₂0 hH₂1] at hd1
    have h2 := sub_left_inj.mp (mul_left_cancel₀ (div_ne_zero (pow_ne_zero 2 hσ₁.ne')
      two_ne_zero) hd1)
    obtain rfl : H₁ = H₂ := by
      linarith [(Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective h2]
    have hcross := (hri 0).2
    simp only [bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte, bivariateFgnCov_apply,
      bivariateFbmWeight_apply, bivariateFbmRho_self hH₁0 hH₁1,
      bivariateFbmEta_self_eq_zero] at hcross
    simp only [Int.cast_zero, zero_add, zero_sub, abs_one, Real.one_rpow, abs_neg, abs_zero,
      Real.zero_rpow (by linarith : H₁ + H₁ ≠ 0), mul_one, mul_zero, sub_zero] at hcross
    have hρ0 : ρ * (2 * σ₁ ^ 2) = 0 := by split_ifs at hcross <;> linarith
    exact ⟨rfl, rfl, (mul_eq_zero.mp hρ0).resolve_right (mul_ne_zero two_ne_zero
      (pow_ne_zero 2 hσ₁.ne'))⟩
  · rintro ⟨rfl, rfl, rfl⟩ h
    simp only [cfgnCafPos_apply, bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte,
      bivariateFgnCov_rho_zero, sub_self, add_zero, Complex.ofReal_zero, mul_zero]
private lemma eq_zero_of_eq_two_pi_mul_int {x : ℝ} (h1 : -2 * Real.pi < x) (h2 : x < 2 * Real.pi)
    (hx : ∃ k : ℤ, x = 2 * Real.pi * (k : ℝ)) : x = 0 := by
  obtain ⟨k, rfl⟩ := hx
  have hlt : k < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
  have hgt : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k)
  rw [show k = 0 by omega, Int.cast_zero, mul_zero]

/-- Exact discrete cyclic-frequency set of `cfgnAcvf` in `(-π, π]`: equals `{0, 2ω₀, -2ω₀}`
when `ω₀ ∈ (-π / 2, π / 2) \ {0}`, `H₁, H₂ ∈ (0, 1)`, `σ₁, σ₂ > 0`, and
`¬(H₁ = H₂ ∧ σ₁ = σ₂ ∧ ρ = 0)`. -/
theorem cyclicFrequencySet_cfgnAcvf_eq (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {ω₀ : ℝ} (hω₀_mem : ω₀ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (hω₀_ne : ω₀ ≠ 0)
    (hnd : ¬ (H₁ = H₂ ∧ σ₁ = σ₂ ∧ ρ = 0)) :
    {α ∈ Ioc (-Real.pi) Real.pi | ∃ h : ℤ, ¬ HasBohrFourierCoeff
      (fun n : ℕ ↦ (cfgnAcvf kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ) h : ℂ)) α 0} = {0, 2 * ω₀, -2 * ω₀} := by
  have hω₀ (k : ℤ) (hk : 2 * ω₀ = (k : ℝ) * Real.pi) : False := hω₀_ne <| by
    linarith [eq_zero_of_eq_two_pi_mul_int (x := 4 * ω₀) (by linarith [hω₀_mem.1])
      (by linarith [hω₀_mem.2]) ⟨k, by linarith⟩]
  obtain ⟨h₀, hh₀⟩ : ∃ h : ℤ, cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h ≠ 0 := not_forall.mp fun hz ↦
    hnd ((cfgnCafPos_forall_eq_zero_iff kind hH₁0 hH₁1 hH₂0 hH₂1 ρ hσ₁ hσ₂ ω₀).mp hz)
  ext α; simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hα, h, hh⟩; by_contra! hne
    exact hh (hasBohrFourierCoeff_cfgnAcvf_other kind H₁ H₂ ρ σ₁ σ₂ ω₀
      (fun k hk ↦ hne.1 <| eq_zero_of_eq_two_pi_mul_int (by linarith [hα.1, Real.pi_pos])
        (by linarith [hα.2, Real.pi_pos]) ⟨k, hk⟩)
      (fun k hk ↦ hne.2.1 <| sub_eq_zero.mp <| eq_zero_of_eq_two_pi_mul_int
        (by linarith [hα.1, hω₀_mem.2]) (by linarith [hα.2, hω₀_mem.1]) ⟨k, hk⟩)
      (fun k hk ↦ hne.2.2 <| by
        have h0 := eq_zero_of_eq_two_pi_mul_int (x := α + 2 * ω₀)
          (by linarith [hα.1, hω₀_mem.1]) (by linarith [hα.2, hω₀_mem.2]) ⟨k, hk⟩
        linarith) h)
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, 0, fun hzero ↦ ?_⟩
      have hre := congrArg Complex.re
        ((hasBohrFourierCoeff_cfgnAcvf_zero kind H₁ H₂ ρ σ₁ σ₂ hω₀ 0).unique hzero)
      rw [cfgnCafZero_apply, Complex.ofReal_re, cfgnAcvfStat_apply, Complex.zero_re] at hre
      simp only [Int.cast_zero, mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero,
        bivariateFgnCovEntry_apply, fin2_one_ne_zero, ↓reduceIte,
        bivariateFgnCov_self_zero_eq hH₁0 hH₁1, bivariateFgnCov_self_zero_eq hH₂0 hH₂1] at hre
      nlinarith
    · exact ⟨⟨by linarith [hω₀_mem.1], by linarith [hω₀_mem.2]⟩, h₀, fun hz ↦
        hh₀ ((hasBohrFourierCoeff_cfgnAcvf_pos kind H₁ H₂ ρ σ₁ σ₂ hω₀ h₀).unique hz)⟩
    · refine ⟨⟨by linarith [hω₀_mem.2], by linarith [hω₀_mem.1]⟩, h₀, fun hz ↦ ?_⟩
      have heq := (hasBohrFourierCoeff_cfgnAcvf_neg kind H₁ H₂ ρ σ₁ σ₂ hω₀ h₀).unique hz
      rw [cfgnCafNeg_apply, map_eq_zero] at heq; exact hh₀ heq

/-- Process-level cyclic-frequency set theorem for `cfgn` on `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
theorem cyclicFrequencySet_cfgn_cov_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ} {B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ}
    (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
    (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
    (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
    (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂)
    (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {ω₀ : ℝ} (hω₀_mem : ω₀ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (hω₀_ne : ω₀ ≠ 0)
    (hnd : ¬ (H₁ = H₂ ∧ σ₁ = σ₂ ∧ ρ = 0)) :
    {α ∈ Ioc (-Real.pi) Real.pi | ∃ h : ℤ, ¬ HasBohrFourierCoeff (fun n : ℕ ↦
      (cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ ((n : ℤ) + h),
        cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ ρ σ₁ σ₂ ω₀ (n : ℤ);
        P₁.prod P₂] : ℂ)) α 0} = {0, 2 * ω₀, -2 * ω₀} := by
  simp_rw [cfgn_cov_nat_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hH₁0 hH₁1 hH₂0 hH₂1 hρ]
  exact cyclicFrequencySet_cfgnAcvf_eq kind hH₁0 hH₁1 hH₂0 hH₂1 ρ hσ₁ hσ₂ hω₀_mem hω₀_ne hnd

/-! ### 3. Cyclic Spectra of cfGn and Symmetric Vanishing Identities -/

/-- Zero-frequency cyclic spectrum `S_Y^0(μ)` of unit-amplitude cfGn. -/
noncomputable def cfgnCyclicSpectrumZero (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) : ℂ :=
  (1 / 4 : ℂ) * ((bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 (μ + ω₀) +
      bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 (μ + ω₀) +
      ((2 * (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 (μ + ω₀)).im : ℝ) : ℂ)) +
    (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 (μ - ω₀) +
      bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 (μ - ω₀) -
      ((2 * (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 (μ - ω₀)).im : ℝ) : ℂ)))
theorem cfgnCyclicSpectrumZero_def : cfgnCyclicSpectrumZero = fun (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) ↦ (1 / 4 : ℂ) * ((bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0
      (μ + ω₀) + bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 (μ + ω₀) + ((2 *
      (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 (μ + ω₀)).im : ℝ) : ℂ)) +
    (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 (μ - ω₀) + bivariateFgnSpectralEntry kind
      H₁ H₂ ρ σ₁ σ₂ 1 1 (μ - ω₀) - ((2 * (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1
      (μ - ω₀)).im : ℝ) : ℂ))) := by rfl
@[simp, grind =]
theorem cfgnCyclicSpectrumZero_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) :
    cfgnCyclicSpectrumZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ = (1 / 4 : ℂ) * ((bivariateFgnSpectralEntry
      kind H₁ H₂ ρ σ₁ σ₂ 0 0 (μ + ω₀) + bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1
      (μ + ω₀) + ((2 * (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 (μ + ω₀)).im : ℝ) : ℂ))
    + (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 (μ - ω₀) + bivariateFgnSpectralEntry kind
      H₁ H₂ ρ σ₁ σ₂ 1 1 (μ - ω₀) - ((2 * (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1
      (μ - ω₀)).im : ℝ) : ℂ))) := by rfl

/-- Positive-frequency cyclic spectrum `S_Y^{2ω₀}(μ)` of unit-amplitude cfGn. -/
noncomputable def cfgnCyclicSpectrumPos (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) : ℂ :=
  (1 / 4 : ℂ) * (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 (μ - ω₀) -
    bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 (μ - ω₀) -
    2 * Complex.I * ((bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 (μ - ω₀)).re : ℂ))
theorem cfgnCyclicSpectrumPos_def : cfgnCyclicSpectrumPos = fun (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) ↦ (1 / 4 : ℂ) * (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0
      (μ - ω₀) - bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 (μ - ω₀) - 2 * Complex.I *
      ((bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 (μ - ω₀)).re : ℂ)) := by rfl
@[simp, grind =]
theorem cfgnCyclicSpectrumPos_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) :
    cfgnCyclicSpectrumPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ = (1 / 4 : ℂ) *
      (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 (μ - ω₀) -
        bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 (μ - ω₀) - 2 * Complex.I *
        ((bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 (μ - ω₀)).re : ℂ)) := by rfl

/-- Negative-frequency cyclic spectrum `S_Y^{-2ω₀}(μ)` of unit-amplitude cfGn. -/
noncomputable def cfgnCyclicSpectrumNeg (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) : ℂ :=
  (1 / 4 : ℂ) * (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 (μ + ω₀) -
    bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 (μ + ω₀) +
    2 * Complex.I * ((bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 (μ + ω₀)).re : ℂ))
theorem cfgnCyclicSpectrumNeg_def : cfgnCyclicSpectrumNeg = fun (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) ↦ (1 / 4 : ℂ) * (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0
      (μ + ω₀) - bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 (μ + ω₀) + 2 * Complex.I *
      ((bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 (μ + ω₀)).re : ℂ)) := by rfl
@[simp, grind =]
theorem cfgnCyclicSpectrumNeg_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) :
    cfgnCyclicSpectrumNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ = (1 / 4 : ℂ) *
      (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 (μ + ω₀) -
        bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 (μ + ω₀) + 2 * Complex.I *
        ((bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 (μ + ω₀)).re : ℂ)) := by rfl

/-- Conjugate reflection symmetry `S_Y^{-2ω₀}(μ) = conj(S_Y^{2ω₀}(-μ))`. -/
theorem cfgnCyclicSpectrumNeg_eq_conj_neg (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) :
    cfgnCyclicSpectrumNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ =
      starRingEnd ℂ (cfgnCyclicSpectrumPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ (-μ)) := by
  rw [cfgnCyclicSpectrumNeg_apply, cfgnCyclicSpectrumPos_apply, show -μ - ω₀ = -(μ + ω₀) by ring]
  simp only [bivariateFgnSpectralEntry_neg, map_mul, map_div₀, map_one, map_ofNat, map_sub,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_re, Complex.conj_conj]; ring

/-- The zero-frequency cyclic spectrum `S_Y^0(μ)` is real-valued. -/
theorem cfgnCyclicSpectrumZero_im_eq_zero (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) :
    (cfgnCyclicSpectrumZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ).im = 0 := by
  rw [cfgnCyclicSpectrumZero_apply, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    Complex.im_ofReal_mul]; simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im,
    bivariateFgnSpectralEntry_diag_im_eq_zero, add_zero, sub_zero, mul_zero]

/-- `2π`-periodicity of `cfgnCyclicSpectrumZero`. -/
theorem cfgnCyclicSpectrumZero_periodic (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) :
    Function.Periodic (cfgnCyclicSpectrumZero kind H₁ H₂ ρ σ₁ σ₂ ω₀) (2 * Real.pi) := fun μ ↦ by
  have hp := fun j k ν ↦ bivariateFgnSpectralEntry_periodic kind H₁ H₂ ρ σ₁ σ₂ j k ν
  rw [cfgnCyclicSpectrumZero_apply, cfgnCyclicSpectrumZero_apply, add_right_comm μ _ ω₀,
    show μ + 2 * Real.pi - ω₀ = (μ - ω₀) + 2 * Real.pi by ring]; simp only [hp]

/-- `2π`-periodicity of `cfgnCyclicSpectrumPos`. -/
theorem cfgnCyclicSpectrumPos_periodic (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) :
    Function.Periodic (cfgnCyclicSpectrumPos kind H₁ H₂ ρ σ₁ σ₂ ω₀) (2 * Real.pi) := fun μ ↦ by
  have hp := fun j k ν ↦ bivariateFgnSpectralEntry_periodic kind H₁ H₂ ρ σ₁ σ₂ j k ν
  rw [cfgnCyclicSpectrumPos_apply, cfgnCyclicSpectrumPos_apply,
    show μ + 2 * Real.pi - ω₀ = (μ - ω₀) + 2 * Real.pi by ring]; simp only [hp]

/-- `2π`-periodicity of `cfgnCyclicSpectrumNeg`. -/
theorem cfgnCyclicSpectrumNeg_periodic (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) :
    Function.Periodic (cfgnCyclicSpectrumNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀) (2 * Real.pi) := fun μ ↦ by
  have hp := fun j k ν ↦ bivariateFgnSpectralEntry_periodic kind H₁ H₂ ρ σ₁ σ₂ j k ν
  rw [cfgnCyclicSpectrumNeg_apply, cfgnCyclicSpectrumNeg_apply, add_right_comm μ _ ω₀]
  simp only [hp]

private noncomputable def spectralLincomb (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (a₁ a₂ a₃ a₄ : ℂ) (ν : ℝ) : ℂ := let e := bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂
  a₁ * e 0 0 ν + a₂ * e 1 1 ν + a₃ * e 0 1 ν + a₄ * e 1 0 ν
private noncomputable def covLincomb (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ)
    (a₁ a₂ a₃ a₄ : ℂ) (h : ℤ) : ℂ := let c := bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂
  a₁ * (c 0 0 h : ℂ) + a₂ * (c 1 1 h : ℂ) + a₃ * (c 0 1 h : ℂ) + a₄ * (c 1 0 h : ℂ)
private lemma two_mul_re_entry_eq (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ μ : ℝ) :
    2 * ((bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 μ).re : ℂ) = bivariateFgnSpectralEntry
      kind H₁ H₂ ρ σ₁ σ₂ 0 1 μ + bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 μ := by
  rw [show ∀ z : ℂ, 2 * (z.re : ℂ) = z + starRingEnd ℂ z from fun z ↦ by
    apply Complex.ext <;> simp [two_mul], ← bivariateFgnSpectralEntry_swap]
private lemma cfgnCyclicSpectrumZero_eq_lincomb (kind : BivariateFbmKind)
    (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) : cfgnCyclicSpectrumZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ =
      spectralLincomb kind H₁ H₂ ρ σ₁ σ₂ (1 / 4) (1 / 4) (-Complex.I / 4) (Complex.I / 4) (μ + ω₀)
      + spectralLincomb kind H₁ H₂ ρ σ₁ σ₂ (1 / 4) (1 / 4) (Complex.I / 4) (-Complex.I / 4)
        (μ + -ω₀) := by
  have him (ν : ℝ) : ((2 * (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 ν).im : ℝ) : ℂ) =
      Complex.I * (bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 ν -
        bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 ν) := by
    rw [show ∀ z : ℂ, ((2 * z.im : ℝ) : ℂ) = Complex.I * (starRingEnd ℂ z - z) from fun z ↦ by
      apply Complex.ext <;> simp [two_mul], ← bivariateFgnSpectralEntry_swap]
  simp only [cfgnCyclicSpectrumZero_apply, spectralLincomb, him, ← sub_eq_add_neg]; ring
private lemma cfgnCyclicSpectrumPos_eq_lincomb (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) :
    cfgnCyclicSpectrumPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ = spectralLincomb kind H₁ H₂ ρ σ₁ σ₂
      (1 / 4) (-1 / 4) (-Complex.I / 4) (-Complex.I / 4) (μ + -ω₀) := by
  rw [cfgnCyclicSpectrumPos_apply, spectralLincomb, mul_right_comm (2 : ℂ) Complex.I,
    two_mul_re_entry_eq, ← sub_eq_add_neg]; ring
private lemma cfgnCyclicSpectrumNeg_eq_lincomb (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ μ : ℝ) :
    cfgnCyclicSpectrumNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ = spectralLincomb kind H₁ H₂ ρ σ₁ σ₂
      (1 / 4) (-1 / 4) (Complex.I / 4) (Complex.I / 4) (μ + ω₀) := by
  rw [cfgnCyclicSpectrumNeg_apply, spectralLincomb, mul_right_comm (2 : ℂ) Complex.I,
    two_mul_re_entry_eq]; ring
private lemma cfgnCafZero_eq_covLincomb (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) :
    Complex.exp (-Complex.I * (h : ℂ) * (ω₀ : ℂ)) * covLincomb kind H₁ H₂ ρ σ₁ σ₂ (1 / 4) (1 / 4)
        (-Complex.I / 4) (Complex.I / 4) h + Complex.exp (-Complex.I * (h : ℂ) * ((-ω₀ : ℝ) : ℂ))
        * covLincomb kind H₁ H₂ ρ σ₁ σ₂ (1 / 4) (1 / 4) (Complex.I / 4) (-Complex.I / 4) h =
      cfgnCafZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ h := by
  rw [covLincomb, covLincomb, cfgnCafZero_apply, cfgnAcvfStat_apply,
    show Complex.exp (-Complex.I * (h : ℂ) * ((-ω₀ : ℝ) : ℂ)) = Complex.exp
      (((ω₀ * (h : ℝ) : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring,
    show Complex.exp (-Complex.I * (h : ℂ) * (ω₀ : ℂ)) = Complex.exp
      (((-(ω₀ * (h : ℝ)) : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]
  linear_combination ((1 / 2 : ℂ) * ((bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1 h : ℂ) -
    (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ 1 0 h : ℂ)) * Complex.sin ((ω₀ : ℂ) * h)) *
    Complex.I_sq
private lemma integral_exp_mul_shift (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ : ℝ) (j k : Fin 2) (h : ℤ) (c : ℝ) :
    IntegrableOn (fun μ : ℝ ↦ Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
        bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k (μ + c)) (Ioc (-Real.pi) Real.pi) volume ∧
      (∫ μ in Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
          bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k (μ + c)) =
        Complex.exp (-Complex.I * (h : ℂ) * (c : ℂ)) *
          (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k h : ℂ) := by
  let ψ : ℝ → ℂ := fun ν ↦ Complex.exp (Complex.I * (h : ℂ) * (ν : ℂ)) *
    bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k ν
  have hψ_per : Function.Periodic ψ (2 * Real.pi) := fun ν ↦ by
    dsimp only [ψ]; rw [show Complex.I * (h : ℂ) * ((ν + 2 * Real.pi : ℝ) : ℂ) = Complex.I *
      (h : ℂ) * (ν : ℂ) + (h : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      cexp_add_int_two_pi_I, bivariateFgnSpectralEntry_periodic]
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hψ := integrableOn_bivariateFgnSpectralEntry_Ioc kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ j k
  have hii : IntervalIntegrable ψ volume (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mpr <| by
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
      exact Integrable.mono hψ ((by fun_prop : Continuous fun ν : ℝ ↦ Complex.exp (Complex.I *
        (h : ℂ) * (ν : ℂ))).aestronglyMeasurable.mul hψ.aestronglyMeasurable)
        (ae_of_all _ fun ν ↦ by rw [norm_mul, show Complex.I * (h : ℂ) * (ν : ℂ) =
          (((h : ℝ) * ν : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  have hψ_shift : IntegrableOn (fun μ : ℝ ↦ ψ (μ + c)) (Ioc (-Real.pi) Real.pi) volume := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp ?_
    simpa only [add_sub_cancel_right] using (hψ_per.intervalIntegrable Real.two_pi_pos.ne' hii
      (-Real.pi + c) (Real.pi + c)).comp_add_right c
  have hfun : (fun μ : ℝ ↦ Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
      bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k (μ + c)) =
      fun μ : ℝ ↦ Complex.exp (-Complex.I * (h : ℂ) * (c : ℂ)) * ψ (μ + c) := funext fun μ ↦ by
    dsimp only [ψ]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  refine ⟨hfun ▸ hψ_shift.const_mul _, ?_⟩; rw [hfun, integral_const_mul,
    ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_comp_add_right ψ c,
    show Real.pi + c = (-Real.pi + c) + 2 * Real.pi by ring,
    hψ_per.intervalIntegral_add_eq (-Real.pi + c) (-Real.pi), show -Real.pi + 2 * Real.pi = Real.pi
    by ring, intervalIntegral.integral_of_le hle,
    integral_exp_mul_bivariateFgnSpectralEntry kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ j k h]
private lemma integral_exp_mul_lincomb4_shift (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ σ₁ σ₂ : ℝ) (h : ℤ) (c : ℝ) (a₁ a₂ a₃ a₄ : ℂ) :
    IntegrableOn (fun μ : ℝ ↦ Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
          spectralLincomb kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ a₃ a₄ (μ + c)) (Ioc (-Real.pi) Real.pi) volume ∧
      (∫ μ in Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
          spectralLincomb kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ a₃ a₄ (μ + c)) =
        Complex.exp (-Complex.I * (h : ℂ) * (c : ℂ)) *
          covLincomb kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ a₃ a₄ h := by
  have hs := fun j k ↦ integral_exp_mul_shift kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ j k h c
  let f : Fin 2 → Fin 2 → ℝ → ℂ := fun j k μ ↦ Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
    bivariateFgnSpectralEntry kind H₁ H₂ ρ σ₁ σ₂ j k (μ + c)
  have h12 : IntegrableOn (fun μ : ℝ ↦ a₁ * f 0 0 μ + a₂ * f 1 1 μ) (Ioc (-Real.pi) Real.pi)
      volume := ((hs 0 0).1.const_mul a₁).add ((hs 1 1).1.const_mul a₂)
  have h123 : IntegrableOn (fun μ : ℝ ↦ a₁ * f 0 0 μ + a₂ * f 1 1 μ + a₃ * f 0 1 μ)
      (Ioc (-Real.pi) Real.pi) volume := h12.add ((hs 0 1).1.const_mul a₃)
  have hcongr : (fun μ : ℝ ↦ Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
      spectralLincomb kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ a₃ a₄ (μ + c)) =
      fun μ : ℝ ↦ a₁ * f 0 0 μ + a₂ * f 1 1 μ + a₃ * f 0 1 μ + a₄ * f 1 0 μ :=
    funext fun μ ↦ by simp only [spectralLincomb, f]; ring
  refine ⟨hcongr ▸ h123.add ((hs 1 0).1.const_mul a₄), ?_⟩; rw [hcongr,
    integral_add h123 ((hs 1 0).1.const_mul a₄), integral_add h12 ((hs 0 1).1.const_mul a₃),
    integral_add ((hs 0 0).1.const_mul a₁) ((hs 1 1).1.const_mul a₂), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, (hs 0 0).2, (hs 1 1).2,
    (hs 0 1).2, (hs 1 0).2]; simp only [covLincomb]; ring
private lemma integrableOn_lincomb4_shift (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ c : ℝ) (a₁ a₂ a₃ a₄ : ℂ) :
    IntegrableOn (fun μ : ℝ ↦ spectralLincomb kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ a₃ a₄ (μ + c))
      (Ioc (-Real.pi) Real.pi) volume := by simpa only [Int.cast_zero, mul_zero, zero_mul,
  Complex.exp_zero, one_mul] using (integral_exp_mul_lincomb4_shift kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂
  0 c a₁ a₂ a₃ a₄).1

/-- Lebesgue integrability of `cfgnCyclicSpectrumZero` on `Ioc (-π) π` for `H₁, H₂ ∈ (0, 1)`. -/
theorem integrableOn_cfgnCyclicSpectrumZero_Ioc (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ ω₀ : ℝ) :
    IntegrableOn (cfgnCyclicSpectrumZero kind H₁ H₂ ρ σ₁ σ₂ ω₀) (Ioc (-Real.pi) Real.pi) volume :=
  (funext (cfgnCyclicSpectrumZero_eq_lincomb kind H₁ H₂ ρ σ₁ σ₂ ω₀)).symm ▸
    (integrableOn_lincomb4_shift kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ ω₀ _ _ _ _).add
      (integrableOn_lincomb4_shift kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ (-ω₀) _ _ _ _)

/-- Lebesgue integrability of `cfgnCyclicSpectrumPos` on `Ioc (-π) π` for `H₁, H₂ ∈ (0, 1)`. -/
theorem integrableOn_cfgnCyclicSpectrumPos_Ioc (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ ω₀ : ℝ) :
    IntegrableOn (cfgnCyclicSpectrumPos kind H₁ H₂ ρ σ₁ σ₂ ω₀) (Ioc (-Real.pi) Real.pi) volume :=
  (funext (cfgnCyclicSpectrumPos_eq_lincomb kind H₁ H₂ ρ σ₁ σ₂ ω₀)).symm ▸
    integrableOn_lincomb4_shift kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ (-ω₀) _ _ _ _

/-- Lebesgue integrability of `cfgnCyclicSpectrumNeg` on `Ioc (-π) π` for `H₁, H₂ ∈ (0, 1)`. -/
theorem integrableOn_cfgnCyclicSpectrumNeg_Ioc (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ ω₀ : ℝ) :
    IntegrableOn (cfgnCyclicSpectrumNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀) (Ioc (-Real.pi) Real.pi) volume :=
  (funext (cfgnCyclicSpectrumNeg_eq_lincomb kind H₁ H₂ ρ σ₁ σ₂ ω₀)).symm ▸
    integrableOn_lincomb4_shift kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ ω₀ _ _ _ _

/-- Bochner–Herglotz recovery `∫_{-π}^π e^{i h μ} S_Y^0(μ) dμ = R_Y^0(h)` on `(0, 1)²`. -/
theorem integral_exp_mul_cfgnCyclicSpectrumZero (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) :
    (∫ μ in Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
        cfgnCyclicSpectrumZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ) = cfgnCafZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ h := by
  have hP := integral_exp_mul_lincomb4_shift kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ h ω₀
    (1 / 4) (1 / 4) (-Complex.I / 4) (Complex.I / 4)
  have hM := integral_exp_mul_lincomb4_shift kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ h (-ω₀)
    (1 / 4) (1 / 4) (Complex.I / 4) (-Complex.I / 4)
  simp_rw [cfgnCyclicSpectrumZero_eq_lincomb, mul_add]
  rw [integral_add hP.1 hM.1, hP.2, hM.2, cfgnCafZero_eq_covLincomb]

/-- Bochner–Herglotz recovery `∫_{-π}^π e^{i h μ} S_Y^{2ω₀}(μ) dμ = R_Y^{2ω₀}(h)` on `(0, 1)²`. -/
theorem integral_exp_mul_cfgnCyclicSpectrumPos (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) :
    (∫ μ in Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
        cfgnCyclicSpectrumPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ) = cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h := by
  have hM := integral_exp_mul_lincomb4_shift kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ h (-ω₀)
    (1 / 4) (-1 / 4) (-Complex.I / 4) (-Complex.I / 4)
  simp_rw [cfgnCyclicSpectrumPos_eq_lincomb]; rw [hM.2, covLincomb, cfgnCafPos_apply,
    show Complex.exp (-Complex.I * (h : ℂ) * ((-ω₀ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (ω₀ : ℂ) * (h : ℂ)) by congr 1; push_cast; ring]; push_cast; ring

/-- Bochner–Herglotz recovery `∫_{-π}^π e^{i h μ} S_Y^{-2ω₀}(μ) dμ = R_Y^{-2ω₀}(h)` on `(0, 1)²`. -/
theorem integral_exp_mul_cfgnCyclicSpectrumNeg (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ ω₀ : ℝ) (h : ℤ) :
    (∫ μ in Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * (h : ℂ) * (μ : ℂ)) *
        cfgnCyclicSpectrumNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ) = cfgnCafNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ h := by
  have hP := integral_exp_mul_lincomb4_shift kind hH₁0 hH₁1 hH₂0 hH₂1 ρ σ₁ σ₂ h ω₀
    (1 / 4) (-1 / 4) (Complex.I / 4) (Complex.I / 4)
  simp_rw [cfgnCyclicSpectrumNeg_eq_lincomb]; rw [hP.2, covLincomb, cfgnCafNeg_eq,
    mul_right_comm (-Complex.I) (h : ℂ) (ω₀ : ℂ)]; push_cast; ring
private lemma entry_lincomb4_eq_tsum (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁h : H₁ < 1 / 2) (hH₂0 : 0 < H₂) (hH₂h : H₂ < 1 / 2) (ρ σ₁ σ₂ : ℝ)
    {ν : ℝ} (hν : ∀ m : ℤ, ν ≠ 2 * Real.pi * (m : ℝ)) (a₁ a₂ a₃ a₄ : ℂ) :
    Summable (fun h : ℤ ↦ Complex.exp (-Complex.I * (h : ℂ) * (ν : ℂ)) *
        covLincomb kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ a₃ a₄ h) ∧
      spectralLincomb kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ a₃ a₄ ν = (1 / (2 * (Real.pi : ℂ))) *
        ∑' h : ℤ, Complex.exp (-Complex.I * (h : ℂ) * (ν : ℂ)) *
          covLincomb kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ a₃ a₄ h := by
  have hs (j k : Fin 2) : Summable (fun h : ℤ ↦ Complex.exp (-Complex.I * (h : ℂ) * (ν : ℂ)) *
      (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k h : ℂ)) :=
    ((bivariateFgnCovEntry_funext kind H₁ H₂ ρ σ₁ σ₂ j k ▸ summable_bivariateFgnCov_of_add_lt_one
      kind (by fin_cases j <;> fin_cases k <;> simp [fbmHurst_apply] <;> linarith) _ _ _
      )).norm.of_norm_bounded fun h ↦ by rw [norm_mul, show -Complex.I * (h : ℂ) * (ν : ℂ) =
        (((-(h : ℝ) * ν) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        one_mul, Complex.norm_real]
  have he (j k : Fin 2) :=
    (bivariateFgnSpectralEntry_eq_stationarySpectralDensityEntry_of_add_lt_one kind hH₁0
      (by linarith) hH₂0 (by linarith) ρ σ₁ σ₂
      (by fin_cases j <;> fin_cases k <;> simp [fbmHurst_apply] <;> linarith) hν).trans
      (stationarySpectralDensityEntry_apply _ j k ν)
  let g : Fin 2 → Fin 2 → ℤ → ℂ := fun j k h ↦ Complex.exp (-Complex.I * (h : ℂ) * (ν : ℂ)) *
    (bivariateFgnCovEntry kind H₁ H₂ ρ σ₁ σ₂ j k h : ℂ)
  have hcongr : (fun h : ℤ ↦ Complex.exp (-Complex.I * (h : ℂ) * (ν : ℂ)) *
      covLincomb kind H₁ H₂ ρ σ₁ σ₂ a₁ a₂ a₃ a₄ h) =
      fun h : ℤ ↦ a₁ * g 0 0 h + a₂ * g 1 1 h + a₃ * g 0 1 h + a₄ * g 1 0 h :=
    funext fun h ↦ by simp only [covLincomb, g]; ring
  have h0 := (hs 0 0).mul_left a₁; have h1 := (hs 1 1).mul_left a₂
  have h2 := (hs 0 1).mul_left a₃; have h3 := (hs 1 0).mul_left a₄
  refine ⟨hcongr ▸ ((h0.add h1).add h2).add h3, ?_⟩
  simp only [spectralLincomb, he 0 0, he 1 1, he 0 1, he 1 0]
  rw [hcongr, ((h0.add h1).add h2).tsum_add h3, (h0.add h1).tsum_add h2, h0.tsum_add h1,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]; ring

/-- Fourier series for `cfgnCyclicSpectrumZero` when `H₁, H₂ ∈ (0, 1 / 2)` and `μ ± ω₀ ∉ 2πℤ`. -/
theorem cfgnCyclicSpectrumZero_eq_tsum (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁h : H₁ < 1 / 2) (hH₂0 : 0 < H₂) (hH₂h : H₂ < 1 / 2) (ρ σ₁ σ₂ ω₀ : ℝ)
    {μ : ℝ} (hμ_pos : ∀ m : ℤ, μ + ω₀ ≠ 2 * Real.pi * (m : ℝ))
    (hμ_neg : ∀ m : ℤ, μ - ω₀ ≠ 2 * Real.pi * (m : ℝ)) :
    cfgnCyclicSpectrumZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ = (1 / (2 * (Real.pi : ℂ))) *
      ∑' h : ℤ, cfgnCafZero kind H₁ H₂ ρ σ₁ σ₂ ω₀ h *
        Complex.exp (-Complex.I * (μ : ℂ) * (h : ℂ)) := by
  have hP := entry_lincomb4_eq_tsum kind hH₁0 hH₁h hH₂0 hH₂h ρ σ₁ σ₂ hμ_pos
    (1 / 4) (1 / 4) (-Complex.I / 4) (Complex.I / 4)
  have hM := entry_lincomb4_eq_tsum kind hH₁0 hH₁h hH₂0 hH₂h ρ σ₁ σ₂
    (by simpa [← sub_eq_add_neg] : ∀ m : ℤ, μ + -ω₀ ≠ 2 * Real.pi * (m : ℝ))
    (1 / 4) (1 / 4) (Complex.I / 4) (-Complex.I / 4)
  rw [cfgnCyclicSpectrumZero_eq_lincomb, hP.2, hM.2, ← mul_add, ← hP.1.tsum_add hM.1]
  refine congrArg _ (tsum_congr fun h ↦ ?_)
  have hexp (d : ℝ) : Complex.exp (-Complex.I * (h : ℂ) * ((μ + d : ℝ) : ℂ)) = Complex.exp
      (-Complex.I * (μ : ℂ) * (h : ℂ)) * Complex.exp (-Complex.I * (h : ℂ) * (d : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← cfgnCafZero_eq_covLincomb kind H₁ H₂ ρ σ₁ σ₂ ω₀ h, hexp ω₀, hexp (-ω₀)]; ring

/-- Fourier series for `cfgnCyclicSpectrumPos` when `H₁, H₂ ∈ (0, 1 / 2)` and `μ - ω₀ ∉ 2πℤ`. -/
theorem cfgnCyclicSpectrumPos_eq_tsum (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁h : H₁ < 1 / 2) (hH₂0 : 0 < H₂) (hH₂h : H₂ < 1 / 2) (ρ σ₁ σ₂ ω₀ : ℝ)
    {μ : ℝ} (hμ : ∀ m : ℤ, μ - ω₀ ≠ 2 * Real.pi * (m : ℝ)) :
    cfgnCyclicSpectrumPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ = (1 / (2 * (Real.pi : ℂ))) *
      ∑' h : ℤ, cfgnCafPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ h *
        Complex.exp (-Complex.I * (μ : ℂ) * (h : ℂ)) := by
  have hM := entry_lincomb4_eq_tsum kind hH₁0 hH₁h hH₂0 hH₂h ρ σ₁ σ₂
    (by simpa [← sub_eq_add_neg] : ∀ m : ℤ, μ + -ω₀ ≠ 2 * Real.pi * (m : ℝ))
    (1 / 4) (-1 / 4) (-Complex.I / 4) (-Complex.I / 4)
  rw [cfgnCyclicSpectrumPos_eq_lincomb, hM.2]; refine congrArg _ (tsum_congr fun h ↦ ?_)
  rw [covLincomb, cfgnCafPos_apply, show Complex.exp (-Complex.I * (h : ℂ) * ((μ + -ω₀ : ℝ) : ℂ)) =
    Complex.exp (-Complex.I * (μ : ℂ) * (h : ℂ)) * Complex.exp (Complex.I * (ω₀ : ℂ) * (h : ℂ))
    by rw [← Complex.exp_add]; congr 1; push_cast; ring]; push_cast; ring

/-- Fourier series for `cfgnCyclicSpectrumNeg` when `H₁, H₂ ∈ (0, 1 / 2)` and `μ + ω₀ ∉ 2πℤ`. -/
theorem cfgnCyclicSpectrumNeg_eq_tsum (kind : BivariateFbmKind) {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁)
    (hH₁h : H₁ < 1 / 2) (hH₂0 : 0 < H₂) (hH₂h : H₂ < 1 / 2) (ρ σ₁ σ₂ ω₀ : ℝ)
    {μ : ℝ} (hμ : ∀ m : ℤ, μ + ω₀ ≠ 2 * Real.pi * (m : ℝ)) :
    cfgnCyclicSpectrumNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ = (1 / (2 * (Real.pi : ℂ))) *
      ∑' h : ℤ, cfgnCafNeg kind H₁ H₂ ρ σ₁ σ₂ ω₀ h *
        Complex.exp (-Complex.I * (μ : ℂ) * (h : ℂ)) := by
  rw [cfgnCyclicSpectrumNeg_eq_conj_neg, cfgnCyclicSpectrumPos_eq_tsum kind hH₁0 hH₁h hH₂0 hH₂h ρ σ₁
      σ₂ ω₀ (fun m hm ↦ hμ (-m) (by push_cast; linarith)), map_mul, map_div₀, map_one, map_mul,
    map_ofNat, Complex.conj_ofReal, Complex.conj_tsum]; refine congrArg _ (tsum_congr fun h ↦ ?_)
  rw [map_mul, cfgnCafNeg_apply, ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, map_intCast]; congr 1; congr 1; ring
private lemma bivariateFgnSpectralEntry_offdiag_rho_zero (kind : BivariateFbmKind)
    (H₁ H₂ σ₁ σ₂ ν : ℝ) : bivariateFgnSpectralEntry kind H₁ H₂ 0 σ₁ σ₂ 0 1 ν = 0 := by
  have hc0 : bivariateFgnSpectralCoeff kind H₁ H₂ 0 σ₁ σ₂ = 0 := by
    cases kind <;> simp [bivariateFgnSpectralCoeff_apply]
  rw [bivariateFgnSpectralEntry_apply, bivariateFgnSpectralDensity_apply]
  simp only [fbmHurst_apply, fin2_one_ne_zero, fin2_one_ne_zero.symm, ↓reduceIte,
    bivariateFgnSpectralTerm_apply, hc0, map_zero, mul_zero, add_zero, zero_div, tsum_zero]

/-- Vanishing of the imaginary part of `S_Y^{2ω₀}(μ)` when `ρ = 0`. -/
theorem cfgnCyclicSpectrumPos_im_eq_zero_of_rho_zero (kind : BivariateFbmKind)
    (H₁ H₂ σ₁ σ₂ ω₀ μ : ℝ) : (cfgnCyclicSpectrumPos kind H₁ H₂ 0 σ₁ σ₂ ω₀ μ).im = 0 := by
  rw [cfgnCyclicSpectrumPos_apply, bivariateFgnSpectralEntry_offdiag_rho_zero, Complex.zero_re,
    Complex.ofReal_zero, mul_zero, sub_zero, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
    Complex.im_ofReal_mul]
  simp_rw [Complex.sub_im, bivariateFgnSpectralEntry_diag_im_eq_zero, sub_self, mul_zero]

/-- Vanishing of the imaginary part of `S_Y^{-2ω₀}(μ)` when `ρ = 0`. -/
theorem cfgnCyclicSpectrumNeg_im_eq_zero_of_rho_zero (kind : BivariateFbmKind)
    (H₁ H₂ σ₁ σ₂ ω₀ μ : ℝ) : (cfgnCyclicSpectrumNeg kind H₁ H₂ 0 σ₁ σ₂ ω₀ μ).im = 0 := by
  rw [cfgnCyclicSpectrumNeg_eq_conj_neg, Complex.conj_im,
    cfgnCyclicSpectrumPos_im_eq_zero_of_rho_zero, neg_zero]

/-- Vanishing of `S_Y^{2ω₀}(μ)` when `H₁ = H₂`, `σ₁ = σ₂`, and `ρ = 0`. -/
theorem cfgnCyclicSpectrumPos_eq_zero_of_symm (kind : BivariateFbmKind) (H σ ω₀ μ : ℝ) :
    cfgnCyclicSpectrumPos kind H H 0 σ σ ω₀ μ = 0 := by
  rw [cfgnCyclicSpectrumPos_apply, show bivariateFgnSpectralEntry kind H H 0 σ σ 0 0 (μ - ω₀) =
      bivariateFgnSpectralEntry kind H H 0 σ σ 1 1 (μ - ω₀) by
    simp [bivariateFgnSpectralEntry_apply, fbmHurst_apply], sub_self,
    bivariateFgnSpectralEntry_offdiag_rho_zero]; simp

/-- Vanishing of `S_Y^{-2ω₀}(μ)` when `H₁ = H₂`, `σ₁ = σ₂`, and `ρ = 0`. -/
theorem cfgnCyclicSpectrumNeg_eq_zero_of_symm (kind : BivariateFbmKind) (H σ ω₀ μ : ℝ) :
    cfgnCyclicSpectrumNeg kind H H 0 σ σ ω₀ μ = 0 := by
  rw [cfgnCyclicSpectrumNeg_eq_conj_neg, cfgnCyclicSpectrumPos_eq_zero_of_symm, map_zero]

/-! ### 4. Small-Frequency Power-Law Asymptotics of `cfgnCyclicSpectrumPos` -/

/-- Dominant Hurst-offset exponent `d_max = max (H₁ - 1 / 2) (H₂ - 1 / 2)`. -/
noncomputable def cfgnSpectralMaxD (H₁ H₂ : ℝ) : ℝ := max (H₁ - 1 / 2) (H₂ - 1 / 2)
theorem cfgnSpectralMaxD_def :
    cfgnSpectralMaxD = fun (H₁ H₂ : ℝ) ↦ max (H₁ - 1 / 2) (H₂ - 1 / 2) := by rfl
@[simp, grind =]
theorem cfgnSpectralMaxD_apply (H₁ H₂ : ℝ) :
    cfgnSpectralMaxD H₁ H₂ = max (H₁ - 1 / 2) (H₂ - 1 / 2) := by rfl

/-- Small-frequency asymptotic coefficient `𝒦` of `S_Y^{2ω₀}(μ)` as `μ → ω₀`. -/
noncomputable def cfgnCyclicSpectrumAsymptoticCoeff (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    ℂ := if H₂ < H₁ then (1 / 4 : ℂ) * bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 else if H₁ < H₂
  then -((1 / 4 : ℂ) * bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) else (1 / 4 : ℂ) *
  (bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 - bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 -
    2 * Complex.I * ((bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1).re : ℂ))
theorem cfgnCyclicSpectrumAsymptoticCoeff_def : cfgnCyclicSpectrumAsymptoticCoeff = fun
    (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) ↦ if H₂ < H₁ then (1 / 4 : ℂ) *
    bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 else if H₁ < H₂ then -((1 / 4 : ℂ) *
    bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) else (1 / 4 : ℂ) * (bivariateFgnCEntry kind H₁ H₂ ρ
    σ₁ σ₂ 0 0 - bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 - 2 * Complex.I *
    ((bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1).re : ℂ)) := by rfl
@[simp, grind =]
theorem cfgnCyclicSpectrumAsymptoticCoeff_apply (kind : BivariateFbmKind) (H₁ H₂ ρ σ₁ σ₂ : ℝ) :
    cfgnCyclicSpectrumAsymptoticCoeff kind H₁ H₂ ρ σ₁ σ₂ = if H₂ < H₁ then (1 / 4 : ℂ) *
    bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0 else if H₁ < H₂ then -((1 / 4 : ℂ) *
    bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1) else (1 / 4 : ℂ) * (bivariateFgnCEntry kind H₁ H₂ ρ
    σ₁ σ₂ 0 0 - bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 - 2 * Complex.I *
    ((bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1).re : ℂ)) := by rfl

/-- Independence of `cfgnCyclicSpectrumAsymptoticCoeff` from `BivariateFbmKind` on `(0, 1)²`. -/
theorem cfgnCyclicSpectrumAsymptoticCoeff_causal_eq_wellBalanced {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (ρ σ₁ σ₂ : ℝ) :
    cfgnCyclicSpectrumAsymptoticCoeff .causal H₁ H₂ ρ σ₁ σ₂ =
      cfgnCyclicSpectrumAsymptoticCoeff .wellBalanced H₁ H₂ ρ σ₁ σ₂ := by
  rw [cfgnCyclicSpectrumAsymptoticCoeff_apply, cfgnCyclicSpectrumAsymptoticCoeff_apply]
  rcases lt_trichotomy H₂ H₁ with hgt | rfl | hlt <;>
    simp only [lt_irrefl, ↓reduceIte, bivariateFgnCEntry_apply, fbmHurst_apply, fin2_one_ne_zero]
  · simp only [hgt, ↓reduceIte, bivariateFgnSpectralCoeff_self .causal hH₁0 hH₁1,
      bivariateFgnSpectralCoeff_self .wellBalanced hH₁0 hH₁1]
  · simp only [bivariateFgnSpectralCoeff_self .causal hH₂0 hH₂1,
      bivariateFgnSpectralCoeff_self .wellBalanced hH₂0 hH₂1]
  · simp only [hlt, not_lt_of_gt hlt, ↓reduceIte, bivariateFgnSpectralCoeff_self .causal hH₂0 hH₂1,
      bivariateFgnSpectralCoeff_self .wellBalanced hH₂0 hH₂1]
private lemma cfgnCyclicSpectrumAsymptoticCoeff_eq_zero_iff (kind : BivariateFbmKind)
    {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    cfgnCyclicSpectrumAsymptoticCoeff kind H₁ H₂ ρ σ₁ σ₂ = 0 ↔ H₁ = H₂ ∧ σ₁ = σ₂ ∧ ρ = 0 := by
  constructor
  · intro hk; rw [cfgnCyclicSpectrumAsymptoticCoeff_apply] at hk
    rcases lt_trichotomy H₂ H₁ with hgt | rfl | hlt
    · have hp := (bivariateFgnCEntry_diag_pos kind hH₁0 hH₁1 hH₂0 hH₂1 ρ hσ₁ hσ₂ 0).1
      simp only [hgt, ↓reduceIte] at hk
      rw [(mul_eq_zero.mp hk).resolve_left (by norm_num), Complex.zero_re] at hp; linarith
    · simp only [lt_irrefl, ↓reduceIte] at hk
      have hc := (mul_eq_zero.mp hk).resolve_left (by norm_num)
      simp only [bivariateFgnCEntry_apply, fbmHurst_apply, fin2_one_ne_zero, fin2_one_ne_zero.symm,
        ↓reduceIte, bivariateFgnSpectralCoeff_self kind hH₂0 hH₂1] at hc
      set fac := 1 / (2 * Real.pi) * Real.Gamma (2 * H₂ + 1) * Real.sin (Real.pi * H₂)
      have hfac : fac ≠ 0 := (mul_pos (mul_pos (one_div_pos.mpr Real.two_pi_pos)
        (Real.Gamma_pos_of_pos (by linarith)))
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))).ne'
      have hre := congrArg Complex.re hc; have him := congrArg Complex.im hc
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
        Complex.zero_re, Complex.zero_im, mul_zero, sub_zero, add_zero] at hre him
      have hsq := (mul_eq_zero.mp (by linarith : (σ₁ ^ 2 - σ₂ ^ 2) * fac = 0)).resolve_right hfac
      have hρ0 := (mul_eq_zero.mp (by linarith : (ρ * σ₁ * σ₂) * fac = 0)).resolve_right hfac
      exact ⟨rfl, by nlinarith, (mul_eq_zero.mp ((mul_eq_zero.mp hρ0).resolve_right
        hσ₂.ne')).resolve_right hσ₁.ne'⟩
    · have hp := (bivariateFgnCEntry_diag_pos kind hH₁0 hH₁1 hH₂0 hH₂1 ρ hσ₁ hσ₂ 1).1
      simp only [hlt, not_lt_of_gt hlt, ↓reduceIte, neg_eq_zero] at hk
      rw [(mul_eq_zero.mp hk).resolve_left (by norm_num), Complex.zero_re] at hp; linarith
  · rintro ⟨rfl, rfl, rfl⟩; simp only [cfgnCyclicSpectrumAsymptoticCoeff_apply, lt_irrefl,
      ↓reduceIte, bivariateFgnCEntry_apply, fbmHurst_apply, fin2_one_ne_zero,
      fin2_one_ne_zero.symm, sub_self]; cases kind <;> simp [bivariateFgnSpectralCoeff_apply]
private lemma tendsto_div_abs_rpow_of_le {f : ℝ → ℂ} {L : ℂ} {a b : ℝ}
    (hf : Tendsto (fun y : ℝ ↦ f y / ((|y| ^ (-a) : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 L)) (hab : a ≤ b) :
    Tendsto (fun y : ℝ ↦ f y / ((|y| ^ (-b) : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (if a = b then L else 0)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simpa only [↓reduceIte] using hf
  · have hr : Tendsto (fun y : ℝ ↦ |y| ^ (b - a)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero, Real.zero_rpow (sub_pos.mpr hlt).ne'] using
        (((Real.continuous_rpow_const (sub_pos.mpr hlt).le).comp continuous_abs).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hmul := hf.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)
    rw [Function.comp_def, Complex.ofReal_zero, mul_zero] at hmul; simp only [hlt.ne, ↓reduceIte]
    refine hmul.congr' (Eventually.mono self_mem_nhdsWithin fun y (hy : y ≠ 0) ↦ ?_)
    dsimp only; rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← Complex.ofReal_inv,
      ← Complex.ofReal_inv, ← Real.rpow_neg (abs_nonneg y), ← Real.rpow_neg (abs_nonneg y),
      neg_neg, neg_neg, ← Complex.ofReal_mul, ← Real.rpow_add (abs_pos.mpr hy)]; ring_nf

/-- Small-frequency power-law limit `S_Y^{2ω₀}(μ) / |μ - ω₀|^{-2 d_max} → 𝒦` as `μ → ω₀`. -/
theorem tendsto_cfgnCyclicSpectrumPos_asymptotic (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ ω₀ : ℝ) :
    Tendsto (fun μ : ℝ ↦ cfgnCyclicSpectrumPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ /
        ((|μ - ω₀| ^ (-2 * cfgnSpectralMaxD H₁ H₂) : ℝ) : ℂ))
      (𝓝[≠] ω₀) (𝓝 (cfgnCyclicSpectrumAsymptoticCoeff kind H₁ H₂ ρ σ₁ σ₂)) := by
  let d : ℝ := 2 * cfgnSpectralMaxD H₁ H₂
  have hmax : H₁ - 1 / 2 ≤ cfgnSpectralMaxD H₁ H₂ ∧ H₂ - 1 / 2 ≤ cfgnSpectralMaxD H₁ H₂ :=
    ⟨le_max_left _ _, le_max_right _ _⟩
  have h00 := tendsto_div_abs_rpow_of_le (by simpa only [fbmHurst_apply, ↓reduceIte] using
    tendsto_bivariateFgnSpectralEntry_diag_nhdsNE_zero kind hH₁0 hH₂0 ρ σ₁ σ₂ 0)
    (by linarith [hmax.1] : 2 * H₁ - 1 ≤ d)
  have h11 := tendsto_div_abs_rpow_of_le (by simpa only [fbmHurst_apply, fin2_one_ne_zero,
    ↓reduceIte] using tendsto_bivariateFgnSpectralEntry_diag_nhdsNE_zero kind hH₁0 hH₂0 ρ σ₁ σ₂ 1)
    (by linarith [hmax.2] : 2 * H₂ - 1 ≤ d)
  have h01 := tendsto_div_abs_rpow_of_le ((Complex.continuous_ofReal.continuousAt.tendsto.comp (by
    simpa only [fbmHurst_apply, fin2_one_ne_zero, ↓reduceIte] using
      tendsto_re_bivariateFgnSpectralEntry_nhdsNE_zero kind hH₁0 hH₂0 ρ σ₁ σ₂ 0 1)).congr
    fun y ↦ by rw [Function.comp_apply, Complex.ofReal_div]) (by linarith [hmax.1, hmax.2] :
      H₁ + H₂ - 1 ≤ d)
  have hlim : (1 / 4 : ℂ) * ((if 2 * H₁ - 1 = d then bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 0 0
      else 0) - (if 2 * H₂ - 1 = d then bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 1 1 else 0) -
      2 * Complex.I * (if H₁ + H₂ - 1 = d then
        ((bivariateFgnCEntry kind H₁ H₂ ρ σ₁ σ₂ 0 1).re : ℂ) else 0)) =
      cfgnCyclicSpectrumAsymptoticCoeff kind H₁ H₂ ρ σ₁ σ₂ := by
    rw [cfgnCyclicSpectrumAsymptoticCoeff_apply]; rcases lt_trichotomy H₂ H₁ with hgt | rfl | hlt
    · have hd : d = 2 * H₁ - 1 := by
        rw [show d = 2 * max (H₁ - 1 / 2) (H₂ - 1 / 2) from rfl, max_eq_left (by linarith)]; ring
      simp [hd, hgt, hgt.ne, (by linarith : H₁ + H₂ - 1 ≠ 2 * H₁ - 1)]
    · have hd : d = 2 * H₂ - 1 := by
        rw [show d = 2 * max (H₂ - 1 / 2) (H₂ - 1 / 2) from rfl, max_self]; ring
      simp [hd, show H₂ + H₂ - 1 = 2 * H₂ - 1 by ring]
    · have hd : d = 2 * H₂ - 1 := by
        rw [show d = 2 * max (H₁ - 1 / 2) (H₂ - 1 / 2) from rfl, max_eq_right (by linarith)]; ring
      simp [hd, hlt, not_lt_of_gt hlt, hlt.ne, (by linarith : H₁ + H₂ - 1 ≠ 2 * H₂ - 1)]
  exact ((hlim ▸ ((h00.sub h11).sub (h01.const_mul (2 * Complex.I))).const_mul (1 / 4 : ℂ)).comp
    (tendsto_nhdsWithin_iff.mpr ⟨by simpa only [sub_self] using
      ((continuous_sub_right ω₀).tendsto ω₀).mono_left nhdsWithin_le_nhds,
      Eventually.mono self_mem_nhdsWithin fun _ ↦ sub_ne_zero.mpr⟩)).congr
    fun μ ↦ by rw [Function.comp_apply, cfgnCyclicSpectrumPos_apply, neg_mul,
      show d = 2 * cfgnSpectralMaxD H₁ H₂ from rfl]; ring

/-- Multiplicative equivalence `S_Y^{2ω₀}(μ) ~ 𝒦 |μ - ω₀|^{-2 d_max}` as `μ → ω₀`. -/
theorem isEquivalent_cfgnCyclicSpectrumPos_asymptotic (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1)
    (ρ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (ω₀ : ℝ) :
    cfgnCyclicSpectrumPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ ~[𝓝[≠] ω₀]
      fun μ : ℝ ↦ cfgnCyclicSpectrumAsymptoticCoeff kind H₁ H₂ ρ σ₁ σ₂ *
        ((|μ - ω₀| ^ (-2 * cfgnSpectralMaxD H₁ H₂) : ℝ) : ℂ) := by
  by_cases hK : cfgnCyclicSpectrumAsymptoticCoeff kind H₁ H₂ ρ σ₁ σ₂ = 0
  · obtain ⟨rfl, rfl, rfl⟩ :=
      (cfgnCyclicSpectrumAsymptoticCoeff_eq_zero_iff kind hH₁0 hH₁1 hH₂0 hH₂1 ρ hσ₁ hσ₂).mp hK
    rw [show cfgnCyclicSpectrumPos kind H₁ H₁ 0 σ₁ σ₁ ω₀ = 0 from funext
      (cfgnCyclicSpectrumPos_eq_zero_of_symm kind H₁ σ₁ ω₀), show (fun μ : ℝ ↦
      cfgnCyclicSpectrumAsymptoticCoeff kind H₁ H₁ 0 σ₁ σ₁ * ((|μ - ω₀| ^
      (-2 * cfgnSpectralMaxD H₁ H₁) : ℝ) : ℂ)) = 0 from funext fun _ ↦ by rw [hK, zero_mul]; rfl]
  · refine (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.mono self_mem_nhdsWithin fun μ
      (hμ : μ ≠ ω₀) ↦ mul_ne_zero hK (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos
        (abs_pos.mpr (sub_ne_zero.mpr hμ)) _).ne'))).mpr ((div_self hK ▸
      (tendsto_cfgnCyclicSpectrumPos_asymptotic kind hH₁0 hH₂0 ρ σ₁ σ₂ ω₀).div_const _).congr
      fun μ ↦ by rw [Pi.div_apply, div_div, mul_comm _ (cfgnCyclicSpectrumAsymptoticCoeff ..)])

/-- Small-frequency modulus limit `‖S_Y^{2ω₀}(μ)‖ / |μ - ω₀|^{-2 d_max} → ‖𝒦‖` as `μ → ω₀`. -/
theorem tendsto_norm_cfgnCyclicSpectrumPos_asymptotic (kind : BivariateFbmKind) {H₁ H₂ : ℝ}
    (hH₁0 : 0 < H₁) (hH₂0 : 0 < H₂) (ρ σ₁ σ₂ ω₀ : ℝ) :
    Tendsto (fun μ : ℝ ↦ ‖cfgnCyclicSpectrumPos kind H₁ H₂ ρ σ₁ σ₂ ω₀ μ‖ /
        |μ - ω₀| ^ (-2 * cfgnSpectralMaxD H₁ H₂))
      (𝓝[≠] ω₀) (𝓝 ‖cfgnCyclicSpectrumAsymptoticCoeff kind H₁ H₂ ρ σ₁ σ₂‖) :=
  ((continuous_norm.continuousAt.tendsto.comp
    (tendsto_cfgnCyclicSpectrumPos_asymptotic kind hH₁0 hH₂0 ρ σ₁ σ₂ ω₀)).congr'
    (Eventually.mono self_mem_nhdsWithin fun μ _ ↦ by rw [Function.comp_apply, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]))

/-- Concrete spectral non-vacuity witness on `(Ω₁ × Ω₂, P₁.prod P₂)` at `ω₀ = 0.1 π`,
`σ₁ = σ₂ = 1`, `ρ = 0.15`, `(H₁, H₂) ∈ {(0.85, 0.4), (0.4, 0.85), (0.75, 0.75), (0.4, 0.7)}`,
verifying `{0, 2ω₀, -2ω₀}`, `𝒦 ≠ 0`, small-frequency equivalence, and `ρ = 0` vanishing. -/
theorem exists_cfgn_spectral_section5_witness :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂) (B₁pos B₁neg : ℝ≥0 → Ω₁ → ℝ) (B₂pos B₂neg : ℝ≥0 → Ω₂ → ℝ)
      (hpos₁ : IsPreBrownianReal B₁pos P₁) (hneg₁ : IsPreBrownianReal B₁neg P₁)
      (hind₁ : IndepFun (fun ω t ↦ B₁pos t ω) (fun ω t ↦ B₁neg t ω) P₁)
      (hpos₂ : IsPreBrownianReal B₂pos P₂) (hneg₂ : IsPreBrownianReal B₂neg P₂)
      (hind₂ : IndepFun (fun ω t ↦ B₂pos t ω) (fun ω t ↦ B₂neg t ω) P₂),
      ∀ (kind : BivariateFbmKind) {H₁ H₂ : ℝ},
        ((H₁, H₂) = ((0.85 : ℝ), (0.4 : ℝ)) ∨ (H₁, H₂) = ((0.4 : ℝ), (0.85 : ℝ)) ∨
          (H₁, H₂) = ((0.75 : ℝ), (0.75 : ℝ)) ∨ (H₁, H₂) = ((0.4 : ℝ), (0.7 : ℝ))) →
        {α ∈ Ioc (-Real.pi) Real.pi | ∃ h : ℤ, ¬ HasBohrFourierCoeff (fun n : ℕ ↦
          (cov[cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0.15 1 1 (0.1 * Real.pi)
              ((n : ℤ) + h),
            cfgn hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind H₁ H₂ 0.15 1 1 (0.1 * Real.pi)
              (n : ℤ); P₁.prod P₂] : ℂ)) α 0} =
          {0, 2 * (0.1 * Real.pi), -2 * (0.1 * Real.pi)} ∧
        cfgnCyclicSpectrumAsymptoticCoeff kind H₁ H₂ 0.15 1 1 ≠ 0 ∧
        (cfgnCyclicSpectrumPos kind H₁ H₂ 0.15 1 1 (0.1 * Real.pi) ~[𝓝[≠] (0.1 * Real.pi)]
          fun μ : ℝ ↦ cfgnCyclicSpectrumAsymptoticCoeff kind H₁ H₂ 0.15 1 1 *
            ((|μ - 0.1 * Real.pi| ^ (-2 * cfgnSpectralMaxD H₁ H₂) : ℝ) : ℂ)) ∧
        (∀ μ : ℝ, (cfgnCyclicSpectrumPos kind H₁ H₂ 0 1 1 (0.1 * Real.pi) μ).im = 0) ∧
        (∀ μ : ℝ, cfgnCyclicSpectrumPos kind 0.75 0.75 0 1 1 (0.1 * Real.pi) μ = 0) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, B₁pos, B₁neg, hpos₁, hneg₁, hind₁⟩ := exists_twoSidedWienerDriver
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, B₂pos, B₂neg, hpos₂, hneg₂, hind₂⟩ := exists_twoSidedWienerDriver
  refine ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, B₁pos, B₁neg, B₂pos, B₂neg, hpos₁, hneg₁, hind₁,
    hpos₂, hneg₂, hind₂, fun kind H₁ H₂ hH ↦ ?_⟩
  have hHb : (0 < H₁ ∧ H₁ < 1) ∧ (0 < H₂ ∧ H₂ < 1) := by
    rcases hH with h1 | h2 | h3 | h4 <;>
      [obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2;
       obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4] <;>
      constructor <;> constructor <;> norm_num
  have hω₀_mem : (0.1 * Real.pi : ℝ) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hω₀_ne : (0.1 * Real.pi : ℝ) ≠ 0 := by positivity
  have hnd : ¬ (H₁ = H₂ ∧ (1 : ℝ) = 1 ∧ (0.15 : ℝ) = 0) := by rintro ⟨_, _, h⟩; norm_num at h
  exact ⟨cyclicFrequencySet_cfgn_cov_eq hpos₁ hneg₁ hind₁ hpos₂ hneg₂ hind₂ kind hHb.1.1 hHb.1.2
      hHb.2.1 hHb.2.2 (by norm_num : |(0.15 : ℝ)| ≤ 1) zero_lt_one zero_lt_one hω₀_mem hω₀_ne hnd,
    mt (cfgnCyclicSpectrumAsymptoticCoeff_eq_zero_iff kind hHb.1.1 hHb.1.2 hHb.2.1 hHb.2.2 0.15
      zero_lt_one zero_lt_one).mp hnd,
    isEquivalent_cfgnCyclicSpectrumPos_asymptotic kind hHb.1.1 hHb.1.2 hHb.2.1 hHb.2.2 0.15
      zero_lt_one zero_lt_one (0.1 * Real.pi),
    fun μ ↦ cfgnCyclicSpectrumPos_im_eq_zero_of_rho_zero kind H₁ H₂ 1 1 (0.1 * Real.pi) μ,
    fun μ ↦ cfgnCyclicSpectrumPos_eq_zero_of_symm kind 0.75 1 (0.1 * Real.pi) μ⟩

end Papers.arxiv_2604_22813
