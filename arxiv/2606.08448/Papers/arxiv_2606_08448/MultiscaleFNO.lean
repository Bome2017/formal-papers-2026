module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin You, Zhenli Xu, Wei Cai, "Multiscale
   Fourier Neural Operator for Inverse Wave Scattering in Highly Oscillatory Media",
   arXiv:2606.08448, https://arxiv.org/abs/2606.08448v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08448.FourierNeuralOperators

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Multiscale Spectral Expressivity, Finite-Grid Differentiability, and Parameter Scaling

This module formalizes the spectral truncation bias lower bounds, exact multiscale wavefield
synthesis, finite-grid differentiable realization, and spectral parameter scaling laws for the
Fourier Neural Operator (FNO) and Multiscale Fourier Neural Operator (MscaleFNO) forward
surrogates in `arXiv:2606.08448`, proved under standard Lean axioms.

## Main declarations

* **Spectral bias, relative complex $L_2$ error floor, and multiscale wavefield synthesis**:
  - `Papers.arxiv_2606_08448.spectralConvOp_re_fourierMode_eq_zero`,
    `Papers.arxiv_2606_08448.spectralConvOp_im_fourierMode_eq_zero` (exact annihilation of
    out-of-band oscillatory components).
  - `Papers.arxiv_2606_08448.cubeComplexL2Sq`,
    `Papers.arxiv_2606_08448.relativeComplexL2ErrorSq`,
    `Papers.arxiv_2606_08448.relativeComplexL2Loss`,
    `Papers.arxiv_2606_08448.cubeComplexL2Sq_sum_fourierMode` (finite trigonometric Parseval
    identity on $[0, 1]^d$).
  - `Papers.arxiv_2606_08448.relativeComplexL2ErrorSq_bandlimited_highFreq`,
    `Papers.arxiv_2606_08448.one_le_relativeComplexL2ErrorSq_bandlimited_highFreq`,
    `Papers.arxiv_2606_08448.relativeComplexL2ErrorSq_bandlimited_highFreq_eq_one_iff`
    (universal $\ge 1$ relative $L_2$ error floor for bandlimited predictors against out-of-band
    oscillatory wavefields).
  - `Papers.arxiv_2606_08448.multiscaleWaveSynth`,
    `Papers.arxiv_2606_08448.multiscaleWaveSynth_eval`,
    `Papers.arxiv_2606_08448.exists_mscaleFNOArch_exact_highFreq_synthesis`,
    `Papers.arxiv_2606_08448.highWavenumber_separation_d2_k60` (exact multiscale synthesis of
    arbitrarily high-frequency wavefields with uniformly $O(1)$ branch lifting weights).
* **Finite-grid differentiable realization and spectral parameter scaling**:
  - `Papers.arxiv_2606_08448.DiscreteFourierLayer`,
    `Papers.arxiv_2606_08448.discreteSpectralMatrix`,
    `Papers.arxiv_2606_08448.DiscreteFNO`, `Papers.arxiv_2606_08448.DiscreteMscaleFNO`.
  - `Papers.arxiv_2606_08448.contDiff_discreteFNO_eval`,
    `Papers.arxiv_2606_08448.contDiff_discreteMscaleFNO_eval`,
    `Papers.arxiv_2606_08448.differentiable_discreteMscaleFNO_eval_at`,
    `Papers.arxiv_2606_08448.contDiff_norm_sq_discreteMscaleFNO_sub`.
  - `Papers.arxiv_2606_08448.spectralRealParamCount`,
    `Papers.arxiv_2606_08448.spectralRealParamCount_sq_branches_eq_mul_width`,
    `Papers.arxiv_2606_08448.nyquistModeCutoff`,
    `Papers.arxiv_2606_08448.nyquistModeCutoff_grid101`.

## Source correspondence

* Section 3.1 (`main.tex` lines 180–230): `DiscreteFourierLayer`, `DiscreteFNO`,
  `DiscreteMscaleFNO`, `contDiff_discreteMscaleFNO_eval`,
  `differentiable_discreteMscaleFNO_eval_at`.
* Section 3.2 (`main.tex` lines 456–539):
  - Spectral truncation bias and multiscale recombination (lines 456–505):
    `spectralConvOp_re_fourierMode_eq_zero`, `spectralConvOp_im_fourierMode_eq_zero`,
    `multiscaleWaveSynth`, `multiscaleWaveSynth_eval`,
    `exists_mscaleFNOArch_exact_highFreq_synthesis`.
  - Eqs. (21)–(22) (lines 518–536): `cubeComplexL2Sq`, `relativeComplexL2ErrorSq`,
    `relativeComplexL2Loss`, `relativeComplexL2ErrorSq_bandlimited_highFreq`,
    `one_le_relativeComplexL2ErrorSq_bandlimited_highFreq`,
    `relativeComplexL2ErrorSq_bandlimited_highFreq_eq_one_iff`.
* Section 4.1 (`main.tex` lines 707–738): `spectralRealParamCount`,
  `spectralRealParamCount_sq_branches_eq_mul_width`, `spectralRealParamCount_fno_sec4`,
  `spectralRealParamCount_mscalefno_sec4`.
* Section 4.3 (`main.tex` lines 1190–1258): `nyquistModeCutoff`,
  `card_lowFreqModes_nyquist_of_odd`, `nyquistModeCutoff_grid101`,
  `one_le_relativeComplexL2Loss_of_pointwise`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Matrix

namespace Papers.arxiv_2606_08448

/-! ### 4. Spectral Truncation Bias, Relative $L_2$ Error Floor & Multiscale Synthesis -/

section SpectralBiasAndMultiscale

/-- Every low-frequency Fourier coefficient of the real sinusoidal field
$x \mapsto \mathrm{Re}(e_{\kappa_0}(x))\,w$ vanishes identically whenever $\kappa_0$ lies outside
`lowFreqModes d kMax`. -/
theorem cubeFourierCoeff_re_fourierMode_eq_zero_of_notMem {d C kMax : ℕ}
    {κ₀ : Fin d → ℤ} (hκ₀ : κ₀ ∉ lowFreqModes d kMax) (w : Fin C → ℝ)
    {κ : Fin d → ℤ} (hκ : κ ∈ lowFreqModes d kMax) :
    cubeFourierCoeff (fun x ↦ (fourierMode κ₀ x).re • w) κ = 0 := by
  have hne_pos : κ₀ ≠ κ := fun h ↦ hκ₀ (h ▸ hκ)
  have hne_neg : -κ₀ ≠ κ := fun h ↦ hκ₀ (neg_mem_lowFreqModes_iff.mp (h ▸ hκ))
  ext c
  rw [Pi.zero_apply, cubeFourierCoeff_apply]
  have hre : ∀ x : EuclideanSpace ℝ (Fin d),
      ((((fourierMode κ₀ x).re • w) c : ℝ) : ℂ) * star (fourierMode κ x) =
        ((w c : ℂ) / 2) * (fourierMode κ₀ x * star (fourierMode κ x)) +
        ((w c : ℂ) / 2) * (fourierMode (-κ₀) x * star (fourierMode κ x)) := by
    intro x
    have hz : ((fourierMode κ₀ x).re : ℂ) =
        (fourierMode κ₀ x + fourierMode (-κ₀) x) / 2 := by
      rw [fourierMode_neg_eq_conj, Complex.star_def]
      apply Complex.ext
      · simp [add_div]
      · simp [add_div]
        ring
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, hz]
    ring
  simp_rw [hre]
  have hint1 : IntegrableOn
      (fun x ↦ ((w c : ℂ) / 2) * (fourierMode κ₀ x * star (fourierMode κ x))) (unitCube d) :=
    (continuous_const.mul ((continuous_fourierMode κ₀).mul
      (continuous_star.comp (continuous_fourierMode κ)))).continuousOn.integrableOn_compact
      (isCompact_unitCube d)
  have hint2 : IntegrableOn
      (fun x ↦ ((w c : ℂ) / 2) * (fourierMode (-κ₀) x * star (fourierMode κ x))) (unitCube d) :=
    (continuous_const.mul ((continuous_fourierMode (-κ₀)).mul
      (continuous_star.comp (continuous_fourierMode κ)))).continuousOn.integrableOn_compact
      (isCompact_unitCube d)
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_fourierMode_mul_star, integral_fourierMode_mul_star,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_pos h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_neg h))]
  simp

/-- Every low-frequency Fourier coefficient of the imaginary sinusoidal field
$x \mapsto \mathrm{Im}(e_{\kappa_0}(x))\,w$ vanishes identically whenever $\kappa_0$ lies outside
`lowFreqModes d kMax`. -/
theorem cubeFourierCoeff_im_fourierMode_eq_zero_of_notMem {d C kMax : ℕ}
    {κ₀ : Fin d → ℤ} (hκ₀ : κ₀ ∉ lowFreqModes d kMax) (w : Fin C → ℝ)
    {κ : Fin d → ℤ} (hκ : κ ∈ lowFreqModes d kMax) :
    cubeFourierCoeff (fun x ↦ (fourierMode κ₀ x).im • w) κ = 0 := by
  have hne_pos : κ₀ ≠ κ := fun h ↦ hκ₀ (h ▸ hκ)
  have hne_neg : -κ₀ ≠ κ := fun h ↦ hκ₀ (neg_mem_lowFreqModes_iff.mp (h ▸ hκ))
  ext c
  rw [Pi.zero_apply, cubeFourierCoeff_apply]
  have him : ∀ x : EuclideanSpace ℝ (Fin d),
      ((((fourierMode κ₀ x).im • w) c : ℝ) : ℂ) * star (fourierMode κ x) =
        ((w c : ℂ) / (2 * Complex.I)) * (fourierMode κ₀ x * star (fourierMode κ x)) -
        ((w c : ℂ) / (2 * Complex.I)) * (fourierMode (-κ₀) x * star (fourierMode κ x)) := by
    intro x
    have hz : ((fourierMode κ₀ x).im : ℂ) =
        (fourierMode κ₀ x - fourierMode (-κ₀) x) / (2 * Complex.I) := by
      rw [fourierMode_neg_eq_conj, Complex.star_def]
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      rw [eq_div_iff h2I]
      apply Complex.ext
      · simp
      · simp
        ring
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, hz]
    ring
  simp_rw [him]
  have hint1 : IntegrableOn
      (fun x ↦ ((w c : ℂ) / (2 * Complex.I)) * (fourierMode κ₀ x * star (fourierMode κ x)))
      (unitCube d) :=
    (continuous_const.mul ((continuous_fourierMode κ₀).mul
      (continuous_star.comp (continuous_fourierMode κ)))).continuousOn.integrableOn_compact
      (isCompact_unitCube d)
  have hint2 : IntegrableOn
      (fun x ↦ ((w c : ℂ) / (2 * Complex.I)) * (fourierMode (-κ₀) x * star (fourierMode κ x)))
      (unitCube d) :=
    (continuous_const.mul ((continuous_fourierMode (-κ₀)).mul
      (continuous_star.comp (continuous_fourierMode κ)))).continuousOn.integrableOn_compact
      (isCompact_unitCube d)
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    integral_fourierMode_mul_star, integral_fourierMode_mul_star,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_pos h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_neg h))]
  simp

/-- High-frequency spectral annihilation (cosine/real component): for any wavevector
$\kappa_0 \notin \mathrm{lowFreqModes}\,d\,k_{\max}$ and amplitude $w \in \mathbb{R}^C$, the
truncated spectral convolution operator annihilates $x \mapsto \mathrm{Re}(e_{\kappa_0}(x))\,w$
identically on all of $\mathbb{R}^d$. -/
theorem spectralConvOp_re_fourierMode_eq_zero {d C kMax : ℕ}
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    {κ₀ : Fin d → ℤ} (hκ₀ : κ₀ ∉ lowFreqModes d kMax) (w : Fin C → ℝ) :
    spectralConvOp kMax R (fun x ↦ (fourierMode κ₀ x).re • w) = 0 := by
  ext x c
  rw [Pi.zero_apply, spectralConvOp_apply, spectralConvComplex_apply]
  have hsum : ∑ κ ∈ lowFreqModes d kMax,
      (R κ *ᵥ cubeFourierCoeff (fun y ↦ (fourierMode κ₀ y).re • w) κ) c * fourierMode κ x = 0 := by
    refine Finset.sum_eq_zero fun κ hκ ↦ ?_
    rw [cubeFourierCoeff_re_fourierMode_eq_zero_of_notMem hκ₀ w hκ]
    simp
  rw [hsum, Complex.zero_re]
  rfl

/-- High-frequency spectral annihilation (sine/imaginary component): for any wavevector
$\kappa_0 \notin \mathrm{lowFreqModes}\,d\,k_{\max}$ and amplitude $w \in \mathbb{R}^C$, the
truncated spectral convolution operator annihilates $x \mapsto \mathrm{Im}(e_{\kappa_0}(x))\,w$
identically on all of $\mathbb{R}^d$. -/
theorem spectralConvOp_im_fourierMode_eq_zero {d C kMax : ℕ}
    (R : (Fin d → ℤ) → Matrix (Fin C) (Fin C) ℂ)
    {κ₀ : Fin d → ℤ} (hκ₀ : κ₀ ∉ lowFreqModes d kMax) (w : Fin C → ℝ) :
    spectralConvOp kMax R (fun x ↦ (fourierMode κ₀ x).im • w) = 0 := by
  ext x c
  rw [Pi.zero_apply, spectralConvOp_apply, spectralConvComplex_apply]
  have hsum : ∑ κ ∈ lowFreqModes d kMax,
      (R κ *ᵥ cubeFourierCoeff (fun y ↦ (fourierMode κ₀ y).im • w) κ) c * fourierMode κ x = 0 := by
    refine Finset.sum_eq_zero fun κ hκ ↦ ?_
    rw [cubeFourierCoeff_im_fourierMode_eq_zero_of_notMem hκ₀ w hκ]
    simp
  rw [hsum, Complex.zero_re]
  rfl

/-- On any out-of-band oscillatory input $\kappa_0 \notin \mathrm{lowFreqModes}\,d\,L.k_{\max}$, a
`FourierLayer` loses its nonlocal spectral pathway completely and reduces to a purely pointwise
spatial layer. -/
theorem FourierLayer.eval_re_fourierMode_of_notMem {d C : ℕ} (L : FourierLayer d C)
    {κ₀ : Fin d → ℤ} (hκ₀ : κ₀ ∉ lowFreqModes d L.kMax) (w : Fin C → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin C) :
    L.eval (fun y ↦ (fourierMode κ₀ y).re • w) x c =
      L.act ((L.localWeight *ᵥ ((fourierMode κ₀ x).re • w)) c + L.localBias c) := by
  rw [FourierLayer.eval_apply, spectralConvOp_re_fourierMode_eq_zero L.spectralWeight hκ₀ w]
  simp

/-- Squared complex $L_2$ norm $\|u\|_{2, \mathbb{C}}^2 = \int_{[0, 1]^d} \|u(x)\|^2\,dx$ of a
complex wavefield $u$ on the unit hypercube $[0, 1]^d$. -/
noncomputable def cubeComplexL2Sq {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  ∫ x in unitCube d, ‖u x‖ ^ 2

/-- Definitional expansion of `cubeComplexL2Sq`. -/
theorem cubeComplexL2Sq_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    cubeComplexL2Sq u = ∫ x in unitCube d, ‖u x‖ ^ 2 :=
  rfl

/-- `cubeComplexL2Sq` is always nonnegative. -/
theorem cubeComplexL2Sq_nonneg {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    0 ≤ cubeComplexL2Sq u :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp]
theorem cubeComplexL2Sq_zero {d : ℕ} :
    cubeComplexL2Sq (0 : EuclideanSpace ℝ (Fin d) → ℂ) = 0 := by
  simp [cubeComplexL2Sq_def]

/-- Relative squared complex $L_2$ prediction error
$\|u_{\mathrm{pred}} - u_{\mathrm{true}}\|_{2, \mathbb{C}}^2 /
\|u_{\mathrm{true}}\|_{2, \mathbb{C}}^2$ on $[0, 1]^d$. -/
noncomputable def relativeComplexL2ErrorSq {d : ℕ}
    (uPred uTrue : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  cubeComplexL2Sq (uPred - uTrue) / cubeComplexL2Sq uTrue

/-- Definitional expansion of `relativeComplexL2ErrorSq`. -/
theorem relativeComplexL2ErrorSq_def {d : ℕ}
    (uPred uTrue : EuclideanSpace ℝ (Fin d) → ℂ) :
    relativeComplexL2ErrorSq uPred uTrue =
      cubeComplexL2Sq (uPred - uTrue) / cubeComplexL2Sq uTrue :=
  rfl

/-- `relativeComplexL2ErrorSq` is always nonnegative. -/
theorem relativeComplexL2ErrorSq_nonneg {d : ℕ}
    (uPred uTrue : EuclideanSpace ℝ (Fin d) → ℂ) :
    0 ≤ relativeComplexL2ErrorSq uPred uTrue :=
  div_nonneg (cubeComplexL2Sq_nonneg _) (cubeComplexL2Sq_nonneg _)

@[simp]
theorem relativeComplexL2ErrorSq_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    relativeComplexL2ErrorSq u u = 0 := by
  simp [relativeComplexL2ErrorSq_def]

/-- Empirical dataset-averaged relative complex $L_2$ training loss across $M_{\mathrm{src}}$
sources and $R_{\mathrm{med}}$ medium realizations. -/
noncomputable def relativeComplexL2Loss {d : ℕ} (Msrc Rmed : ℕ)
    (uPred uTrue : Fin Msrc → Fin Rmed → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  (1 / ((Msrc : ℝ) * (Rmed : ℝ))) *
    ∑ m : Fin Msrc, ∑ r : Fin Rmed, relativeComplexL2ErrorSq (uPred m r) (uTrue m r)

/-- Definitional expansion of `relativeComplexL2Loss`. -/
theorem relativeComplexL2Loss_def {d : ℕ} (Msrc Rmed : ℕ)
    (uPred uTrue : Fin Msrc → Fin Rmed → EuclideanSpace ℝ (Fin d) → ℂ) :
    relativeComplexL2Loss Msrc Rmed uPred uTrue =
      (1 / ((Msrc : ℝ) * (Rmed : ℝ))) *
        ∑ m : Fin Msrc, ∑ r : Fin Rmed, relativeComplexL2ErrorSq (uPred m r) (uTrue m r) :=
  rfl

/-- Dataset-averaged relative complex $L_2$ loss is nonnegative. -/
theorem relativeComplexL2Loss_nonneg {d : ℕ} (Msrc Rmed : ℕ)
    (uPred uTrue : Fin Msrc → Fin Rmed → EuclideanSpace ℝ (Fin d) → ℂ) :
    0 ≤ relativeComplexL2Loss Msrc Rmed uPred uTrue := by
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    relativeComplexL2ErrorSq_nonneg _ _

/-- If every sample in a nonempty dataset incurs relative squared $L_2$ error at least $1$, then
the empirical relative complex $L_2$ dataset loss is at least $1$. -/
theorem one_le_relativeComplexL2Loss_of_pointwise {d Msrc Rmed : ℕ}
    (hM : 0 < Msrc) (hR : 0 < Rmed)
    {uPred uTrue : Fin Msrc → Fin Rmed → EuclideanSpace ℝ (Fin d) → ℂ}
    (hfloor : ∀ m r, 1 ≤ relativeComplexL2ErrorSq (uPred m r) (uTrue m r)) :
    1 ≤ relativeComplexL2Loss Msrc Rmed uPred uTrue := by
  rw [relativeComplexL2Loss_def]
  have hMR_pos : (0 : ℝ) < (Msrc : ℝ) * (Rmed : ℝ) := by positivity
  have hsum : (Msrc : ℝ) * (Rmed : ℝ) ≤
      ∑ m : Fin Msrc, ∑ r : Fin Rmed, relativeComplexL2ErrorSq (uPred m r) (uTrue m r) := by
    calc
      (Msrc : ℝ) * (Rmed : ℝ) = ∑ _m : Fin Msrc, ∑ _r : Fin Rmed, (1 : ℝ) := by simp
      _ ≤ ∑ m : Fin Msrc, ∑ r : Fin Rmed, relativeComplexL2ErrorSq (uPred m r) (uTrue m r) :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun r _ ↦ hfloor m r
  rw [one_div, le_inv_mul_iff₀ hMR_pos, mul_one]
  exact hsum

/-- Exact Parseval identity on $[0, 1]^d$ for any finite complex linear combination of periodic
Fourier modes: $\|\sum_{\kappa \in S} a(\kappa)\,e_\kappa\|_{2, \mathbb{C}}^2 =
\sum_{\kappa \in S} \|a(\kappa)\|^2$. -/
theorem cubeComplexL2Sq_sum_fourierMode {d : ℕ} (S : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℂ) :
    cubeComplexL2Sq (fun x ↦ ∑ κ ∈ S, a κ * fourierMode κ x) = ∑ κ ∈ S, ‖a κ‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [cubeComplexL2Sq_def]
  have hcast : ((∫ x in unitCube d, ‖∑ κ ∈ S, a κ * fourierMode κ x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x in unitCube d, ((‖∑ κ ∈ S, a κ * fourierMode κ x‖ ^ 2 : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCube d))
      (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖∑ κ ∈ S, a κ * fourierMode κ x‖ ^ 2)).symm
  rw [hcast]
  have hexpand : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((‖∑ κ ∈ S, a κ * fourierMode κ x‖ ^ 2 : ℝ) : ℂ)) =
      fun x ↦ ∑ κ ∈ S, ∑ μ ∈ S,
        (a κ * star (a μ)) * (fourierMode κ x * star (fourierMode μ x)) := by
    ext x
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [star_mul']
    ring
  rw [hexpand]
  have hint : ∀ κ ∈ S, ∀ μ ∈ S, IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (a κ * star (a μ)) * (fourierMode κ x * star (fourierMode μ x)))
      (unitCube d) := by
    intro κ _ μ _
    exact (continuous_const.mul ((continuous_fourierMode κ).mul
      (continuous_star.comp (continuous_fourierMode μ)))).continuousOn.integrableOn_compact
      (isCompact_unitCube d)
  rw [integral_finsetSum S fun κ hκ ↦ integrable_finsetSum S fun μ hμ ↦ hint κ hκ μ hμ]
  push_cast
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  rw [integral_finsetSum S fun μ hμ ↦ hint κ hκ μ hμ]
  have hrow : ∀ μ ∈ S,
      (∫ x in unitCube d, (a κ * star (a μ)) * (fourierMode κ x * star (fourierMode μ x))) =
        if κ = μ then ((‖a κ‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro μ _
    rw [integral_const_mul, integral_fourierMode_mul_star]
    split_ifs with hκμ
    · subst hκμ
      rw [mul_one, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp
  rw [Finset.sum_congr rfl hrow]
  simp [hκ]

/-- Exact relative complex $L_2$ error identity for any bandlimited trigonometric polynomial
$g(x) = \sum_{\kappa \in \mathrm{lowFreqModes}\,d\,k_{\max}} a(\kappa)\,e_\kappa(x)$ against an
out-of-band oscillatory target $u(x) = \beta\,e_{\kappa_0}(x)$ with $\beta \ne 0$ and
$\kappa_0 \notin \mathrm{lowFreqModes}\,d\,k_{\max}$:
$\mathcal{E}_{\mathrm{rel}}^2(g, u) = 1 + (\sum_\kappa \|a(\kappa)\|^2) / \|\beta\|^2$. -/
theorem relativeComplexL2ErrorSq_bandlimited_highFreq {d kMax : ℕ}
    (a : (Fin d → ℤ) → ℂ) {κ₀ : Fin d → ℤ} (hκ₀ : κ₀ ∉ lowFreqModes d kMax)
    {β : ℂ} (hβ : β ≠ 0) :
    relativeComplexL2ErrorSq
        (fun x ↦ ∑ κ ∈ lowFreqModes d kMax, a κ * fourierMode κ x)
        (fun x ↦ β * fourierMode κ₀ x) =
      1 + (∑ κ ∈ lowFreqModes d kMax, ‖a κ‖ ^ 2) / ‖β‖ ^ 2 := by
  classical
  rw [relativeComplexL2ErrorSq_def]
  have hden : cubeComplexL2Sq (fun x : EuclideanSpace ℝ (Fin d) ↦ β * fourierMode κ₀ x) =
      ‖β‖ ^ 2 := by
    simpa using cubeComplexL2Sq_sum_fourierMode {κ₀} (fun _ ↦ β)
  let c : (Fin d → ℤ) → ℂ := fun κ ↦ if κ = κ₀ then -β else a κ
  have hdiff : ((fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ κ ∈ lowFreqModes d kMax, a κ * fourierMode κ x) -
      (fun x ↦ β * fourierMode κ₀ x)) =
      fun x ↦ ∑ κ ∈ insert κ₀ (lowFreqModes d kMax), c κ * fourierMode κ x := by
    ext x
    rw [Pi.sub_apply, Finset.sum_insert hκ₀]
    have hrest : ∑ κ ∈ lowFreqModes d kMax, c κ * fourierMode κ x =
        ∑ κ ∈ lowFreqModes d kMax, a κ * fourierMode κ x := by
      refine Finset.sum_congr rfl fun κ hκ ↦ ?_
      have hne : κ ≠ κ₀ := fun h ↦ hκ₀ (h ▸ hκ)
      simp [c, hne]
    rw [hrest]
    simp [c, sub_eq_neg_add]
  have hnum : cubeComplexL2Sq
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ κ ∈ lowFreqModes d kMax, a κ * fourierMode κ x) -
        (fun x ↦ β * fourierMode κ₀ x)) =
      ‖β‖ ^ 2 + ∑ κ ∈ lowFreqModes d kMax, ‖a κ‖ ^ 2 := by
    rw [hdiff, cubeComplexL2Sq_sum_fourierMode, Finset.sum_insert hκ₀]
    have hrest : ∑ κ ∈ lowFreqModes d kMax, ‖c κ‖ ^ 2 =
        ∑ κ ∈ lowFreqModes d kMax, ‖a κ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun κ hκ ↦ ?_
      have hne : κ ≠ κ₀ := fun h ↦ hκ₀ (h ▸ hκ)
      simp [c, hne]
    rw [hrest]
    simp [c]
  have hβ_sq_ne : ‖β‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)
  rw [hnum, hden, add_div, div_self hβ_sq_ne]

/-- Universal $\ge 1$ relative $L_2$ error floor: every predictor restricted to
`lowFreqModes d kMax` incurs relative squared $L_2$ error at least $1$ against any nonzero
high-frequency mode $\kappa_0 \notin \mathrm{lowFreqModes}\,d\,k_{\max}$. -/
theorem one_le_relativeComplexL2ErrorSq_bandlimited_highFreq {d kMax : ℕ}
    (a : (Fin d → ℤ) → ℂ) {κ₀ : Fin d → ℤ} (hκ₀ : κ₀ ∉ lowFreqModes d kMax)
    {β : ℂ} (hβ : β ≠ 0) :
    1 ≤ relativeComplexL2ErrorSq
      (fun x ↦ ∑ κ ∈ lowFreqModes d kMax, a κ * fourierMode κ x)
      (fun x ↦ β * fourierMode κ₀ x) := by
  rw [relativeComplexL2ErrorSq_bandlimited_highFreq a hκ₀ hβ]
  have hnonneg : 0 ≤ (∑ κ ∈ lowFreqModes d kMax, ‖a κ‖ ^ 2) / ‖β‖ ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  linarith

/-- Saturation characterization: a bandlimited predictor achieves the lower bound $1$ against an
out-of-band target $\beta\,e_{\kappa_0}$ if and only if all of its low-frequency Fourier
coefficients vanish (equivalently, the predictor collapses to $0$ identically on $[0, 1]^d$). -/
theorem relativeComplexL2ErrorSq_bandlimited_highFreq_eq_one_iff {d kMax : ℕ}
    (a : (Fin d → ℤ) → ℂ) {κ₀ : Fin d → ℤ} (hκ₀ : κ₀ ∉ lowFreqModes d kMax)
    {β : ℂ} (hβ : β ≠ 0) :
    (relativeComplexL2ErrorSq
        (fun x ↦ ∑ κ ∈ lowFreqModes d kMax, a κ * fourierMode κ x)
        (fun x ↦ β * fourierMode κ₀ x) = 1 ↔
      ∀ κ ∈ lowFreqModes d kMax, a κ = 0) ∧
    ((∀ κ ∈ lowFreqModes d kMax, a κ = 0) ↔
      ∀ x ∈ unitCube d, (∑ κ ∈ lowFreqModes d kMax, a κ * fourierMode κ x) = 0) := by
  have hβ_pos : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ)
  refine ⟨?_, ?_⟩
  · rw [relativeComplexL2ErrorSq_bandlimited_highFreq a hκ₀ hβ]
    constructor
    · intro heq
      have hdiv : (∑ κ ∈ lowFreqModes d kMax, ‖a κ‖ ^ 2) / ‖β‖ ^ 2 = 0 := by linarith
      have hsum : ∑ κ ∈ lowFreqModes d kMax, ‖a κ‖ ^ 2 = 0 :=
        (div_eq_zero_iff.mp hdiv).resolve_right hβ_pos.ne'
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum
      intro κ hκ
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall κ hκ))
    · intro hall
      have hsum : ∑ κ ∈ lowFreqModes d kMax, ‖a κ‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun κ hκ ↦ by simp [hall κ hκ]
      simp [hsum]
  · constructor
    · intro hall x _
      exact Finset.sum_eq_zero fun κ hκ ↦ by simp [hall κ hκ]
    · intro hzero
      have hL2 : cubeComplexL2Sq
          (fun x ↦ ∑ κ ∈ lowFreqModes d kMax, a κ * fourierMode κ x) = 0 := by
        rw [cubeComplexL2Sq_def]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        simp [hzero x hx]
      rw [cubeComplexL2Sq_sum_fourierMode] at hL2
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hL2
      intro κ hκ
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall κ hκ))

/-- Positive wavevector-adaptive branch scale factor
$c(\kappa) = 2\pi \big(1 + \sum_{j=1}^d |\kappa_j|\big) > 0$. -/
noncomputable def wavevectorScaleFactor {d : ℕ} (κ : Fin d → ℤ) : ℝ :=
  2 * Real.pi * (1 + ∑ j : Fin d, |(κ j : ℝ)|)

/-- Definitional expansion of `wavevectorScaleFactor`. -/
theorem wavevectorScaleFactor_def {d : ℕ} (κ : Fin d → ℤ) :
    wavevectorScaleFactor κ = 2 * Real.pi * (1 + ∑ j : Fin d, |(κ j : ℝ)|) :=
  rfl

/-- `wavevectorScaleFactor κ` is strictly positive for every wavevector
$\kappa \in \mathbb{Z}^d$. -/
theorem wavevectorScaleFactor_pos {d : ℕ} (κ : Fin d → ℤ) :
    0 < wavevectorScaleFactor κ := by
  rw [wavevectorScaleFactor_def]
  have hsum : 0 ≤ ∑ j : Fin d, |(κ j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : 0 < 1 + ∑ j : Fin d, |(κ j : ℝ)| := by linarith
  exact mul_pos (mul_pos two_pos Real.pi_pos) h1

/-- Single sinusoidal synthesis branch of `multiscaleWaveSynth` with hidden width `2`,
layer cutoff `kMax`, activation `Real.sin`, and unit-bounded lifting weights. -/
noncomputable def waveSynthBranch {d : ℕ} (kMax : ℕ) (κ : Fin d → ℤ) (β : ℂ) :
    FNOArch d 2 2 2 where
  liftWeight := Matrix.of fun _ col ↦
    Fin.addCases (m := 2) (n := d) (fun _ ↦ 0)
      (fun j ↦ (κ j : ℝ) / (1 + ∑ l : Fin d, |(κ l : ℝ)|)) col
  liftBias := ![Real.pi / 2, 0]
  layers :=
    [{ kMax := kMax
       localWeight := 1
       localBias := 0
       spectralWeight := 0
       act := Real.sin }]
  projWeight := Matrix.of fun r s ↦
    if r = 0 then (if s = 0 then β.re else -β.im)
    else (if s = 0 then β.im else β.re)
  projBias := 0

/-- Explicit $B$-branch `MscaleFNOArch` with hidden width $C = 2$, arbitrary per-layer Fourier mode
cutoff `kMax` (including `kMax = 0`), activation $\sigma = \sin$, and wavevector-adaptive scale
factors $c_i = 2\pi(1 + \|\kappa_i\|_1)$ that synthesizes any $B$-mode complex wavefield
$\sum_{i=1}^B \beta_i\,e_{\kappa_i}(x)$. -/
noncomputable def multiscaleWaveSynth {d B : ℕ} (kMax : ℕ)
    (κ : Fin B → (Fin d → ℤ)) (β : Fin B → ℂ) : MscaleFNOArch d B 2 where
  scaleFactors := fun i ↦ wavevectorScaleFactor (κ i)
  branchWeights := fun _ ↦ 1
  branches := fun i ↦ waveSynthBranch kMax (κ i) (β i)

/-- Definitional expansion of `multiscaleWaveSynth`. -/
theorem multiscaleWaveSynth_def {d B : ℕ} (kMax : ℕ)
    (κ : Fin B → (Fin d → ℤ)) (β : Fin B → ℂ) :
    multiscaleWaveSynth kMax κ β =
      { scaleFactors := fun i ↦ wavevectorScaleFactor (κ i)
        branchWeights := fun _ ↦ 1
        branches := fun i ↦ waveSynthBranch kMax (κ i) (β i) } :=
  rfl

/-- Uniform $O(1)$ lifting-weight bound: thanks to the scale factors $c_i$, every lifting weight
entry across all branches of `multiscaleWaveSynth` has absolute value at most $1$, independent of
how large the target wavevectors $\kappa_i$ are. -/
theorem abs_liftWeight_multiscaleWaveSynth_le_one {d B : ℕ} (kMax : ℕ)
    (κ : Fin B → (Fin d → ℤ)) (β : Fin B → ℂ)
    (i : Fin B) (row : Fin 2) (col : Fin (2 + d)) :
    |((multiscaleWaveSynth kMax κ β).branches i).liftWeight row col| ≤ 1 := by
  dsimp [multiscaleWaveSynth, waveSynthBranch]
  refine Fin.addCases (m := 2) (n := d) (fun i₂ ↦ ?_) (fun j ↦ ?_) col
  · simp
  · simp only [Fin.addCases_right]
    have hsum_nonneg : 0 ≤ ∑ l : Fin d, |(κ i l : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hden_pos : 0 < 1 + ∑ l : Fin d, |(κ i l : ℝ)| := by linarith
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hj_le : |(κ i j : ℝ)| ≤ ∑ l : Fin d, |(κ i l : ℝ)| :=
      Finset.single_le_sum (fun l _ ↦ abs_nonneg (κ i l : ℝ)) (Finset.mem_univ j)
    linarith

/-- Exact multiscale wavefield synthesis: `multiscaleWaveSynth` reproduces
$\sum_{i=1}^B \beta_i\,e_{\kappa_i}(x)$ identically at every point $x \in \mathbb{R}^d$ for any
wavevectors $\kappa_i \in \mathbb{Z}^d$ and complex amplitudes $\beta_i \in \mathbb{C}$. -/
theorem multiscaleWaveSynth_eval {d B : ℕ} (kMax : ℕ)
    (κ : Fin B → (Fin d → ℤ)) (β : Fin B → ℂ)
    (α f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (multiscaleWaveSynth kMax κ β).eval α f x =
      ∑ i : Fin B, β i * fourierMode (κ i) x := by
  rw [MscaleFNOArch.eval_eq_sum_complex]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [multiscaleWaveSynth]
  rw [one_mul]
  let θ : ℝ := 2 * Real.pi * ∑ j : Fin d, (κ i j : ℝ) * x j
  have hlift_dot : ∀ row : Fin 2,
      (((waveSynthBranch kMax (κ i) (β i)).liftWeight *ᵥ
        scaledHelmholtzConcat (wavevectorScaleFactor (κ i)) α f x) row) = θ := by
    intro row
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, scaledHelmholtzConcat_def,
      Pi.smul_apply, smul_eq_mul, concatCoord_castAdd, concatCoord_natAdd]
    dsimp [waveSynthBranch]
    simp only [Fin.addCases_left, zero_mul, Finset.sum_const_zero, zero_add,
      Fin.addCases_right]
    have hden_ne : (1 : ℝ) + ∑ l : Fin d, |(κ i l : ℝ)| ≠ 0 := by
      have hsum : 0 ≤ ∑ l : Fin d, |(κ i l : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    rw [wavevectorScaleFactor_def]
    dsimp [θ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hden_ne]
  have hv0 : ∀ y, (waveSynthBranch kMax (κ i) (β i)).lift
      (scaledHelmholtzConcat (wavevectorScaleFactor (κ i)) α f) y =
      ![(((waveSynthBranch kMax (κ i) (β i)).liftWeight *ᵥ
        scaledHelmholtzConcat (wavevectorScaleFactor (κ i)) α f y) 0) + Real.pi / 2,
        ((waveSynthBranch kMax (κ i) (β i)).liftWeight *ᵥ
        scaledHelmholtzConcat (wavevectorScaleFactor (κ i)) α f y) 1] := by
    intro y
    ext row
    fin_cases row <;> simp [FNOArch.lift_def, waveSynthBranch]
  have hv0x : (waveSynthBranch kMax (κ i) (β i)).lift
      (scaledHelmholtzConcat (wavevectorScaleFactor (κ i)) α f) x = ![θ + Real.pi / 2, θ] := by
    rw [hv0 x, hlift_dot 0, hlift_dot 1]
  have hv1 : FNOArch.evalLayers (waveSynthBranch kMax (κ i) (β i)).layers
      ((waveSynthBranch kMax (κ i) (β i)).lift
        (scaledHelmholtzConcat (wavevectorScaleFactor (κ i)) α f)) x =
      ![Real.cos θ, Real.sin θ] := by
    have hcons : FNOArch.evalLayers (waveSynthBranch kMax (κ i) (β i)).layers
        ((waveSynthBranch kMax (κ i) (β i)).lift
          (scaledHelmholtzConcat (wavevectorScaleFactor (κ i)) α f)) x =
        ({ kMax := kMax, localWeight := 1, localBias := 0,
            spectralWeight := 0, act := Real.sin } : FourierLayer d 2).eval
          ((waveSynthBranch kMax (κ i) (β i)).lift
            (scaledHelmholtzConcat (wavevectorScaleFactor (κ i)) α f)) x := rfl
    rw [hcons]
    ext row
    rw [FourierLayer.eval_apply, Matrix.one_mulVec, spectralConvOp_zero_weight, Pi.zero_apply,
      add_zero, hv0x]
    dsimp
    fin_cases row
    · simp [Real.sin_add_pi_div_two]
    · simp
  have hproj : (waveSynthBranch kMax (κ i) (β i)).evalConcat
      (scaledHelmholtzConcat (wavevectorScaleFactor (κ i)) α f) x =
      ![(β i).re * Real.cos θ - (β i).im * Real.sin θ,
        (β i).im * Real.cos θ + (β i).re * Real.sin θ] := by
    ext row
    rw [FNOArch.evalConcat_def, FNOArch.project_def, hv1]
    dsimp [waveSynthBranch]
    fin_cases row
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hproj, fourierMode_eq_exp_ofReal_mul_I]
  change twoChannelToComplex
      ![(β i).re * Real.cos θ - (β i).im * Real.sin θ,
        (β i).im * Real.cos θ + (β i).re * Real.sin θ] =
    β i * Complex.exp ((θ : ℂ) * Complex.I)
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp [twoChannelToComplex_def, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  · simp [twoChannelToComplex_def, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring

/-- Existential multiscale expressivity theorem: for any dimension $d$, branch count $B$, mode
cutoff $k_{\max}$, target wavevectors $\kappa : \mathrm{Fin}\,B \to \mathbb{Z}^d$, and complex
amplitudes $\beta : \mathrm{Fin}\,B \to \mathbb{C}$, there exists an `MscaleFNOArch d B 2` with
uniformly bounded lifting weights ($\le 1$) and mode cutoff $k_{\max}$ achieving zero relative
complex $L_2$ error on $\sum_{i=1}^B \beta_i\,e_{\kappa_i}$. -/
theorem exists_mscaleFNOArch_exact_highFreq_synthesis {d B : ℕ} (kMax : ℕ)
    (κ : Fin B → (Fin d → ℤ)) (β : Fin B → ℂ) :
    ∃ M : MscaleFNOArch d B 2,
      (∀ i, 0 < M.scaleFactors i) ∧
      (∀ i r c, |(M.branches i).liftWeight r c| ≤ 1) ∧
      (∀ α f x, M.eval α f x = ∑ i : Fin B, β i * fourierMode (κ i) x) ∧
      (∀ α f, relativeComplexL2ErrorSq (M.eval α f)
        (fun x ↦ ∑ i : Fin B, β i * fourierMode (κ i) x) = 0) := by
  refine ⟨multiscaleWaveSynth kMax κ β,
    fun i ↦ wavevectorScaleFactor_pos (κ i),
    abs_liftWeight_multiscaleWaveSynth_le_one kMax κ β,
    multiscaleWaveSynth_eval kMax κ β, ?_⟩
  intro α f
  have heq : (multiscaleWaveSynth kMax κ β).eval α f =
      fun x ↦ ∑ i : Fin B, β i * fourierMode (κ i) x :=
    funext (multiscaleWaveSynth_eval kMax κ β α f)
  rw [heq, relativeComplexL2ErrorSq_self]

/-- Concrete $2$D high-wavenumber separation at cutoff $k_{\max} = 20$ and target wavevector
$\kappa_0 = (60, 0)$: every single-scale bandlimited predictor on $\{-20, \dots, 20\}^2$ incurs
relative squared $L_2$ error $\ge 1$, whereas a $4$-branch `MscaleFNOArch 2 4 2` with per-branch
cutoff $20$ achieves exact $0$ relative squared $L_2$ error. -/
theorem highWavenumber_separation_d2_k60 {β : ℂ} (hβ : β ≠ 0) :
    let κ₀ : Fin 2 → ℤ := ![60, 0]
    κ₀ ∉ lowFreqModes 2 20 ∧
      (∀ a : (Fin 2 → ℤ) → ℂ,
        1 ≤ relativeComplexL2ErrorSq
          (fun x ↦ ∑ κ ∈ lowFreqModes 2 20, a κ * fourierMode κ x)
          (fun x ↦ β * fourierMode κ₀ x)) ∧
      ∃ M : MscaleFNOArch 2 4 2,
        ∀ α f, relativeComplexL2ErrorSq (M.eval α f) (fun x ↦ β * fourierMode κ₀ x) = 0 := by
  intro κ₀
  have hnotMem : κ₀ ∉ lowFreqModes 2 20 := by
    rw [mem_lowFreqModes_iff]
    push Not
    refine ⟨0, ?_⟩
    norm_num [κ₀]
  refine ⟨hnotMem, fun a ↦ one_le_relativeComplexL2ErrorSq_bandlimited_highFreq a hnotMem hβ, ?_⟩
  let κFam : Fin 4 → (Fin 2 → ℤ) := fun _ ↦ κ₀
  let βFam : Fin 4 → ℂ := ![β, 0, 0, 0]
  refine ⟨multiscaleWaveSynth 20 κFam βFam, fun α f ↦ ?_⟩
  have heval : (multiscaleWaveSynth 20 κFam βFam).eval α f =
      fun x ↦ β * fourierMode κ₀ x := by
    ext x
    rw [multiscaleWaveSynth_eval]
    simp [Fin.sum_univ_four, κFam, βFam]
  rw [heval, relativeComplexL2ErrorSq_self]

end SpectralBiasAndMultiscale

/-! ### 5. Finite-Grid Differentiable Realization & Spectral Parameter Scaling -/

section DiscreteDifferentiability

/-- Discrete finite-grid Fourier layer on $G$ spatial grid nodes and $C$ feature channels, acting
via a pointwise channel matrix $W_t \in \mathbb{R}^{C \times C}$, bias $b_t \in \mathbb{R}^C$,
realized spatial spectral matrices $S_t^{c, c'} \in \mathbb{R}^{G \times G}$, and scalar
activation $\sigma$. -/
@[ext]
structure DiscreteFourierLayer (G C : ℕ) where
  /-- Pointwise spatial linear channel weight $W_t \in \mathbb{R}^{C \times C}$. -/
  localWeight : Matrix (Fin C) (Fin C) ℝ
  /-- Pointwise spatial channel bias $b_t \in \mathbb{R}^C$. -/
  localBias : Fin C → ℝ
  /-- Realized discrete spectral operator matrices $S_t^{c, c'} \in \mathbb{R}^{G \times G}$
  mapping input channel $c'$ across grid nodes to output channel $c$. -/
  spectralMatrix : Fin C → Fin C → Matrix (Fin G) (Fin G) ℝ
  /-- Pointwise scalar activation function $\sigma : \mathbb{R} \to \mathbb{R}$. -/
  act : ℝ → ℝ

/-- Evaluation of a `DiscreteFourierLayer` on a grid feature tensor $v : \mathrm{Fin}\,G \to
\mathrm{Fin}\,C \to \mathbb{R}$. -/
def DiscreteFourierLayer.eval {G C : ℕ} (L : DiscreteFourierLayer G C)
    (v : Fin G → Fin C → ℝ) (g : Fin G) (c : Fin C) : ℝ :=
  L.act ((L.localWeight *ᵥ v g) c + L.localBias c +
    ∑ c' : Fin C, (L.spectralMatrix c c' *ᵥ fun g' ↦ v g' c') g)

/-- Definitional expansion of `DiscreteFourierLayer.eval`. -/
theorem DiscreteFourierLayer.eval_def {G C : ℕ} (L : DiscreteFourierLayer G C)
    (v : Fin G → Fin C → ℝ) (g : Fin G) (c : Fin C) :
    L.eval v g c = L.act ((L.localWeight *ᵥ v g) c + L.localBias c +
      ∑ c' : Fin C, (L.spectralMatrix c c' *ᵥ fun g' ↦ v g' c') g) :=
  rfl

/-- Realized spatial spectral matrix
$S^{c, c'}_{g, g'} = \mathrm{Re}(\sum_{\kappa \in K} \Phi^{-1}_{g, \kappa}\,R(\kappa)_{c, c'}\,
\Phi_{\kappa, g'})$ associated with forward and inverse discrete Fourier matrices
$(\Phi, \Phi^{-1})$ and complex mode weights $R$. -/
def discreteSpectralMatrix {G C : ℕ} {K : Type*} [Fintype K]
    (dft : Matrix K (Fin G) ℂ) (idft : Matrix (Fin G) K ℂ)
    (R : K → Matrix (Fin C) (Fin C) ℂ) :
    Fin C → Fin C → Matrix (Fin G) (Fin G) ℝ :=
  fun c c' ↦ Matrix.of fun g g' ↦ (∑ κ : K, idft g κ * R κ c c' * dft κ g').re

/-- Definitional expansion of `discreteSpectralMatrix`. -/
theorem discreteSpectralMatrix_def {G C : ℕ} {K : Type*} [Fintype K]
    (dft : Matrix K (Fin G) ℂ) (idft : Matrix (Fin G) K ℂ)
    (R : K → Matrix (Fin C) (Fin C) ℂ) :
    discreteSpectralMatrix dft idft R =
      fun c c' ↦ Matrix.of fun g g' ↦ (∑ κ : K, idft g κ * R κ c c' * dft κ g').re :=
  rfl

/-- Exact equivalence between applying `discreteSpectralMatrix` in the spatial grid domain and
computing $\mathrm{Re}(\Phi^{-1}(R \cdot (\Phi v)))$ in the discrete Fourier domain. -/
theorem sum_discreteSpectralMatrix_mulVec_eq_re {G C : ℕ} {K : Type*} [Fintype K]
    (dft : Matrix K (Fin G) ℂ) (idft : Matrix (Fin G) K ℂ)
    (R : K → Matrix (Fin C) (Fin C) ℂ)
    (v : Fin G → Fin C → ℝ) (g : Fin G) (c : Fin C) :
    (∑ c' : Fin C, (discreteSpectralMatrix dft idft R c c' *ᵥ fun g' ↦ v g' c') g) =
      (∑ κ : K, idft g κ *
        (R κ *ᵥ fun c' ↦ ∑ g' : Fin G, dft κ g' * (v g' c' : ℂ)) c).re := by
  have hre_mul : ∀ (z : ℂ) (r : ℝ), (z * (r : ℂ)).re = z.re * r := by
    intro z r
    simp
  simp only [discreteSpectralMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply]
  calc
    (∑ c' : Fin C, ∑ g' : Fin G, (∑ κ : K, idft g κ * R κ c c' * dft κ g').re * v g' c')
      = ∑ c' : Fin C, ∑ g' : Fin G,
          ((∑ κ : K, idft g κ * R κ c c' * dft κ g') * (v g' c' : ℂ)).re := by
        refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun g' _ ↦ ?_
        rw [hre_mul]
    _ = (∑ c' : Fin C, ∑ g' : Fin G, ∑ κ : K,
          idft g κ * R κ c c' * dft κ g' * (v g' c' : ℂ)).re := by
        simp only [Complex.re_sum, Finset.sum_mul]
    _ = (∑ κ : K, idft g κ *
          ∑ c' : Fin C, R κ c c' * ∑ g' : Fin G, dft κ g' * (v g' c' : ℂ)).re := by
        congr 1
        calc
          (∑ c' : Fin C, ∑ g' : Fin G, ∑ κ : K,
              idft g κ * R κ c c' * dft κ g' * (v g' c' : ℂ))
            = ∑ c' : Fin C, ∑ κ : K, ∑ g' : Fin G,
                idft g κ * R κ c c' * dft κ g' * (v g' c' : ℂ) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ κ : K, ∑ c' : Fin C, ∑ g' : Fin G,
                idft g κ * R κ c c' * dft κ g' * (v g' c' : ℂ) := Finset.sum_comm
          _ = ∑ κ : K, idft g κ *
                ∑ c' : Fin C, R κ c c' * ∑ g' : Fin G, dft κ g' * (v g' c' : ℂ) := by
              refine Finset.sum_congr rfl fun κ _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c' _ ↦ ?_
              have hinner :
                  (∑ g' : Fin G, idft g κ * R κ c c' * dft κ g' * (v g' c' : ℂ)) =
                    idft g κ * (R κ c c' * ∑ g' : Fin G, dft κ g' * (v g' c' : ℂ)) := by
                rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin G)))
                    (f := fun g' ↦ dft κ g' * (v g' c' : ℂ)) (a := R κ c c'),
                  Finset.mul_sum (s := (Finset.univ : Finset (Fin G)))
                    (f := fun g' ↦ R κ c c' * (dft κ g' * (v g' c' : ℂ))) (a := idft g κ)]
                refine Finset.sum_congr rfl fun g' _ ↦ ?_
                ring
              exact hinner

/-- Finite-grid Fourier Neural Operator on $G$ grid nodes mapping $d_{\mathrm{in}}$ lifted input
channels through a list of `DiscreteFourierLayer`s to $d_{\mathrm{out}}$ output channels. -/
@[ext]
structure DiscreteFNO (G dIn C dOut : ℕ) where
  /-- Pointwise lifting weight $P \in \mathbb{R}^{C \times d_{\mathrm{in}}}$. -/
  liftWeight : Matrix (Fin C) (Fin dIn) ℝ
  /-- Pointwise lifting bias in $\mathbb{R}^C$. -/
  liftBias : Fin C → ℝ
  /-- Hidden finite-grid Fourier layers. -/
  layers : List (DiscreteFourierLayer G C)
  /-- Pointwise projection weight $Q \in \mathbb{R}^{d_{\mathrm{out}} \times C}$. -/
  projWeight : Matrix (Fin dOut) (Fin C) ℝ
  /-- Pointwise projection bias in $\mathbb{R}^{d_{\mathrm{out}}}$. -/
  projBias : Fin dOut → ℝ

/-- Pointwise lifting step of a `DiscreteFNO` on a grid input field. -/
def DiscreteFNO.lift {G dIn C dOut : ℕ} (net : DiscreteFNO G dIn C dOut)
    (inp : Fin G → Fin dIn → ℝ) (g : Fin G) : Fin C → ℝ :=
  net.liftWeight *ᵥ inp g + net.liftBias

/-- Sequential evaluation of a list of `DiscreteFourierLayer`s on a grid feature tensor. -/
def DiscreteFNO.evalLayers {G C : ℕ} (layers : List (DiscreteFourierLayer G C))
    (v : Fin G → Fin C → ℝ) : Fin G → Fin C → ℝ :=
  layers.foldl (fun u L ↦ L.eval u) v

@[simp]
theorem DiscreteFNO.evalLayers_nil {G C : ℕ} (v : Fin G → Fin C → ℝ) :
    DiscreteFNO.evalLayers ([] : List (DiscreteFourierLayer G C)) v = v :=
  rfl

@[simp]
theorem DiscreteFNO.evalLayers_cons {G C : ℕ} (L : DiscreteFourierLayer G C)
    (Ls : List (DiscreteFourierLayer G C)) (v : Fin G → Fin C → ℝ) :
    DiscreteFNO.evalLayers (L :: Ls) v = DiscreteFNO.evalLayers Ls (L.eval v) :=
  rfl

/-- Pointwise projection step of a `DiscreteFNO`. -/
def DiscreteFNO.project {G dIn C dOut : ℕ} (net : DiscreteFNO G dIn C dOut)
    (v : Fin G → Fin C → ℝ) (g : Fin G) : Fin dOut → ℝ :=
  net.projWeight *ᵥ v g + net.projBias

/-- Evaluation of a `DiscreteFNO` on an arbitrary $d_{\mathrm{in}}$-channel grid input. -/
def DiscreteFNO.evalConcat {G dIn C dOut : ℕ} (net : DiscreteFNO G dIn C dOut)
    (inp : Fin G → Fin dIn → ℝ) (g : Fin G) : Fin dOut → ℝ :=
  net.project (DiscreteFNO.evalLayers net.layers (net.lift inp)) g

/-- Concatenation $[\alpha_g, f_g, x_g]$ at each grid node $g \in \mathrm{Fin}\,G$ for a medium
vector $\alpha \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,G)$, source vector $f$, and
grid coordinate map $x_{\mathrm{coord}} : \mathrm{Fin}\,G \to \mathbb{R}^d$. -/
def discreteHelmholtzConcat {d G : ℕ} (α : EuclideanSpace ℝ (Fin G)) (f : Fin G → ℝ)
    (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) (g : Fin G) : Fin (2 + d) → ℝ :=
  Fin.append ![α g, f g] (fun j : Fin d ↦ xCoord g j)

/-- Definitional expansion of `discreteHelmholtzConcat`. -/
theorem discreteHelmholtzConcat_def {d G : ℕ} (α : EuclideanSpace ℝ (Fin G)) (f : Fin G → ℝ)
    (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) (g : Fin G) :
    discreteHelmholtzConcat α f xCoord g =
      Fin.append ![α g, f g] (fun j : Fin d ↦ xCoord g j) :=
  rfl

/-- Evaluation of a `DiscreteFNO` on medium vector $\alpha \in
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,G)$, source $f$, and spatial coordinates
$x_{\mathrm{coord}}$. -/
def DiscreteFNO.eval {d G C dOut : ℕ} (net : DiscreteFNO G (2 + d) C dOut)
    (α : EuclideanSpace ℝ (Fin G)) (f : Fin G → ℝ)
    (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) : Fin G → Fin dOut → ℝ :=
  net.evalConcat (discreteHelmholtzConcat α f xCoord)

/-- Definitional expansion of `DiscreteFNO.eval`. -/
theorem DiscreteFNO.eval_def {d G C dOut : ℕ} (net : DiscreteFNO G (2 + d) C dOut)
    (α : EuclideanSpace ℝ (Fin G)) (f : Fin G → ℝ)
    (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) :
    net.eval α f xCoord = net.evalConcat (discreteHelmholtzConcat α f xCoord) :=
  rfl

/-- Finite-grid Multiscale Fourier Neural Operator on $G$ grid nodes with $B$ parallel scale
branches and $C$ hidden channels per branch (spatial dimension $d$ defaults to $2$ for the $2$D
Helmholtz grid and generalizes to arbitrary $d$). -/
@[ext]
structure DiscreteMscaleFNO (G B C : ℕ) (d : ℕ := 2) where
  /-- Input scale factors $c_i \in \mathbb{R}$ across branches. -/
  scaleFactors : Fin B → ℝ
  /-- Linear combination weights $\gamma_i \in \mathbb{R}$ across branches. -/
  branchWeights : Fin B → ℝ
  /-- Parallel finite-grid FNO branches mapping $2 + d$ scaled channels to $2$ real wavefield
  channels. -/
  branches : Fin B → DiscreteFNO G (2 + d) C 2

/-- Evaluation of a `DiscreteMscaleFNO` producing the predicted complex wavefield on `Fin G`. -/
def DiscreteMscaleFNO.eval {G B C d : ℕ} (M : DiscreteMscaleFNO G B C d)
    (α : EuclideanSpace ℝ (Fin G)) (f : Fin G → ℝ)
    (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) (g : Fin G) : ℂ :=
  twoChannelToComplex
    (∑ i : Fin B, M.branchWeights i •
      (M.branches i).evalConcat
        (fun g' ↦ M.scaleFactors i • discreteHelmholtzConcat α f xCoord g') g)

/-- Definitional expansion of `DiscreteMscaleFNO.eval`. -/
theorem DiscreteMscaleFNO.eval_def {G B C d : ℕ} (M : DiscreteMscaleFNO G B C d)
    (α : EuclideanSpace ℝ (Fin G)) (f : Fin G → ℝ)
    (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) (g : Fin G) :
    M.eval α f xCoord g =
      twoChannelToComplex
        (∑ i : Fin B, M.branchWeights i •
          (M.branches i).evalConcat
            (fun g' ↦ M.scaleFactors i • discreteHelmholtzConcat α f xCoord g') g) :=
  rfl

/-- Smoothness preservation through a `DiscreteFourierLayer`: if the activation is $C^n$, then
composing a $C^n$ grid feature family with `L.eval` remains $C^n$. -/
theorem contDiff_discreteFourierLayer_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G C : ℕ} {n : ℕ∞ω} {L : DiscreteFourierLayer G C} (hact : ContDiff ℝ n L.act)
    {v : E → Fin G → Fin C → ℝ} (hv : ∀ g c, ContDiff ℝ n (fun α ↦ v α g c)) :
    ∀ g c, ContDiff ℝ n (fun α ↦ L.eval (v α) g c) := by
  intro g c
  unfold DiscreteFourierLayer.eval
  refine hact.comp ?_
  have hloc : ContDiff ℝ n (fun α ↦ (L.localWeight *ᵥ v α g) c) := by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun c' _ ↦ contDiff_const.mul (hv g c')
  have hspec : ContDiff ℝ n
      (fun α ↦ ∑ c' : Fin C, (L.spectralMatrix c c' *ᵥ fun g' ↦ v α g' c') g) := by
    refine ContDiff.sum fun c' _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun g' _ ↦ contDiff_const.mul (hv g' c')
  exact (hloc.add contDiff_const).add hspec

private lemma contDiff_discreteFNO_evalLayers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G C : ℕ} {n : ℕ∞ω} (layers : List (DiscreteFourierLayer G C))
    (hlayers : ∀ L ∈ layers, ContDiff ℝ n L.act)
    {v : E → Fin G → Fin C → ℝ} (hv : ∀ g c, ContDiff ℝ n (fun α ↦ v α g c)) :
    ∀ g c, ContDiff ℝ n (fun α ↦ DiscreteFNO.evalLayers layers (v α) g c) := by
  induction layers generalizing v with
  | nil => exact hv
  | cons L Ls ih =>
    have hL : ContDiff ℝ n L.act := hlayers L List.mem_cons_self
    have hLs : ∀ L' ∈ Ls, ContDiff ℝ n L'.act :=
      fun L' hmem ↦ hlayers L' (List.mem_cons_of_mem L hmem)
    exact ih hLs (contDiff_discreteFourierLayer_eval hL hv)

/-- Smoothness of `DiscreteFNO.evalConcat` with respect to any $C^n$-parameterized grid input. -/
theorem contDiff_discreteFNO_evalConcat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G dIn C dOut : ℕ} {n : ℕ∞ω} (net : DiscreteFNO G dIn C dOut)
    (hlayers : ∀ L ∈ net.layers, ContDiff ℝ n L.act)
    {inp : E → Fin G → Fin dIn → ℝ} (hinp : ∀ g j, ContDiff ℝ n (fun α ↦ inp α g j)) :
    ContDiff ℝ n (fun α ↦ net.evalConcat (inp α)) := by
  rw [contDiff_pi]
  intro g
  rw [contDiff_pi]
  intro cOut
  have hlift : ∀ g' c, ContDiff ℝ n (fun α ↦ net.lift (inp α) g' c) := by
    intro g' c
    simp only [DiscreteFNO.lift, Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (ContDiff.sum fun j _ ↦ contDiff_const.mul (hinp g' j)).add contDiff_const
  have hhid := contDiff_discreteFNO_evalLayers net.layers hlayers hlift
  simp only [DiscreteFNO.evalConcat, DiscreteFNO.project, Pi.add_apply, Matrix.mulVec, dotProduct]
  exact (ContDiff.sum fun c _ ↦ contDiff_const.mul (hhid g c)).add contDiff_const

private lemma contDiff_discreteHelmholtzConcat {d G : ℕ} {n : ℕ∞ω}
    (f : Fin G → ℝ) (xCoord : Fin G → EuclideanSpace ℝ (Fin d))
    (g : Fin G) (j : Fin (2 + d)) :
    ContDiff ℝ n (fun α : EuclideanSpace ℝ (Fin G) ↦ discreteHelmholtzConcat α f xCoord g j) := by
  unfold discreteHelmholtzConcat
  refine Fin.addCases (m := 2) (n := d) (fun i₂ ↦ ?_) (fun j_d ↦ ?_) j
  · simp only [Fin.append_left]
    fin_cases i₂
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) g).contDiff
    · exact contDiff_const
  · simp only [Fin.append_right]
    exact contDiff_const

/-- Whenever every hidden activation of `net` is $C^n$, the medium-to-field map
$\alpha \mapsto \mathrm{DiscreteFNO.eval}\,\mathrm{net}\,\alpha\,f\,x_{\mathrm{coord}}$ is $C^n$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,G)$. -/
theorem contDiff_discreteFNO_eval {d G C dOut : ℕ} {n : ℕ∞ω}
    (net : DiscreteFNO G (2 + d) C dOut)
    (hlayers : ∀ L ∈ net.layers, ContDiff ℝ n L.act)
    (f : Fin G → ℝ) (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (fun α : EuclideanSpace ℝ (Fin G) ↦ net.eval α f xCoord) :=
  contDiff_discreteFNO_evalConcat net hlayers
    (fun g j ↦ contDiff_discreteHelmholtzConcat f xCoord g j)

/-- Fréchet differentiability of `DiscreteFNO.eval` with respect to the grid medium vector
$\alpha \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,G)$ whenever $n \ne 0$. -/
theorem differentiable_discreteFNO_eval {d G C dOut : ℕ} {n : ℕ∞ω}
    (net : DiscreteFNO G (2 + d) C dOut) (hn : n ≠ 0)
    (hlayers : ∀ L ∈ net.layers, ContDiff ℝ n L.act)
    (f : Fin G → ℝ) (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun α : EuclideanSpace ℝ (Fin G) ↦ net.eval α f xCoord) :=
  (contDiff_discreteFNO_eval net hlayers f xCoord).differentiable hn

/-- Whenever every branch layer activation of `M` is $C^n$, the medium-to-wavefield surrogate map
$\alpha \mapsto \mathrm{DiscreteMscaleFNO.eval}\,M\,\alpha\,f\,x_{\mathrm{coord}} :
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,G) \to (\mathrm{Fin}\,G \to \mathbb{C})$ is
$C^n$. -/
theorem contDiff_discreteMscaleFNO_eval {G B C d : ℕ} {n : ℕ∞ω}
    (M : DiscreteMscaleFNO G B C d)
    (hlayers : ∀ i : Fin B, ∀ L ∈ (M.branches i).layers, ContDiff ℝ n L.act)
    (f : Fin G → ℝ) (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (fun α : EuclideanSpace ℝ (Fin G) ↦ M.eval α f xCoord) := by
  rw [contDiff_pi]
  intro g
  have hbranch : ∀ i : Fin B, ContDiff ℝ n
      (fun α : EuclideanSpace ℝ (Fin G) ↦
        (M.branches i).evalConcat
          (fun g' ↦ M.scaleFactors i • discreteHelmholtzConcat α f xCoord g')) := by
    intro i
    refine contDiff_discreteFNO_evalConcat (M.branches i) (hlayers i) fun g' j ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact contDiff_const.mul (contDiff_discreteHelmholtzConcat f xCoord g' j)
  have hchan : ∀ c : Fin 2, ContDiff ℝ n
      (fun α : EuclideanSpace ℝ (Fin G) ↦
        (∑ i : Fin B, M.branchWeights i •
          (M.branches i).evalConcat
            (fun g' ↦ M.scaleFactors i • discreteHelmholtzConcat α f xCoord g') g) c) := by
    intro c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ContDiff.sum fun i _ ↦ contDiff_const.mul ?_
    exact (contDiff_pi.mp (contDiff_pi.mp (hbranch i) g)) c
  have heq : (fun α : EuclideanSpace ℝ (Fin G) ↦ M.eval α f xCoord g) =
      fun α ↦ Complex.ofRealCLM
        ((∑ i : Fin B, M.branchWeights i •
          (M.branches i).evalConcat
            (fun g' ↦ M.scaleFactors i • discreteHelmholtzConcat α f xCoord g') g) 0) +
        Complex.ofRealCLM
        ((∑ i : Fin B, M.branchWeights i •
          (M.branches i).evalConcat
            (fun g' ↦ M.scaleFactors i • discreteHelmholtzConcat α f xCoord g') g) 1) *
          Complex.I := by
    ext α
    rw [DiscreteMscaleFNO.eval_def, twoChannelToComplex_eq_add_mul_I]
    rfl
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp (hchan 0)).add
    ((Complex.ofRealCLM.contDiff.comp (hchan 1)).mul contDiff_const)

/-- Pointwise $C^n$ smoothness of the predicted complex wavefield $\alpha \mapsto
\mathrm{DiscreteMscaleFNO.eval}\,M\,\alpha\,f\,x_{\mathrm{coord}}\,r$ at any receiver grid node
$r \in \mathrm{Fin}\,G$. -/
theorem contDiff_discreteMscaleFNO_eval_at {G B C d : ℕ} {n : ℕ∞ω}
    (M : DiscreteMscaleFNO G B C d)
    (hlayers : ∀ i : Fin B, ∀ L ∈ (M.branches i).layers, ContDiff ℝ n L.act)
    (f : Fin G → ℝ) (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) (r : Fin G) :
    ContDiff ℝ n (fun α : EuclideanSpace ℝ (Fin G) ↦ M.eval α f xCoord r) :=
  contDiff_pi.mp (contDiff_discreteMscaleFNO_eval M hlayers f xCoord) r

/-- Fréchet differentiability of the full grid wavefield map
$\alpha \mapsto \mathrm{DiscreteMscaleFNO.eval}\,M\,\alpha\,f\,x_{\mathrm{coord}}$ whenever
$n \ne 0$. -/
theorem differentiable_discreteMscaleFNO_eval {G B C d : ℕ} {n : ℕ∞ω}
    (M : DiscreteMscaleFNO G B C d) (hn : n ≠ 0)
    (hlayers : ∀ i : Fin B, ∀ L ∈ (M.branches i).layers, ContDiff ℝ n L.act)
    (f : Fin G → ℝ) (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (fun α : EuclideanSpace ℝ (Fin G) ↦ M.eval α f xCoord) :=
  (contDiff_discreteMscaleFNO_eval M hlayers f xCoord).differentiable hn

/-- Pointwise Fréchet differentiability of $\alpha \mapsto
\mathrm{DiscreteMscaleFNO.eval}\,M\,\alpha\,f\,x_{\mathrm{coord}}\,r$ at any receiver node
$r \in \mathrm{Fin}\,G$ whenever $n \ne 0$. -/
theorem differentiable_discreteMscaleFNO_eval_at {G B C d : ℕ} {n : ℕ∞ω}
    (M : DiscreteMscaleFNO G B C d) (hn : n ≠ 0)
    (hlayers : ∀ i : Fin B, ∀ L ∈ (M.branches i).layers, ContDiff ℝ n L.act)
    (f : Fin G → ℝ) (xCoord : Fin G → EuclideanSpace ℝ (Fin d)) (r : Fin G) :
    Differentiable ℝ (fun α : EuclideanSpace ℝ (Fin G) ↦ M.eval α f xCoord r) :=
  (contDiff_discreteMscaleFNO_eval_at M hlayers f xCoord r).differentiable hn

/-- Smoothness ($C^n$) of the single-pair squared complex observation residual
$\alpha \mapsto \|M.\mathrm{eval}\,\alpha\,f\,x_{\mathrm{coord}}\,r - y_{\mathrm{obs}}\|^2$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,G)$, enabling gradient-based data-consistency
updates via automatic differentiation. -/
theorem contDiff_norm_sq_discreteMscaleFNO_sub {G B C d : ℕ} {n : ℕ∞ω}
    (M : DiscreteMscaleFNO G B C d)
    (hlayers : ∀ i : Fin B, ∀ L ∈ (M.branches i).layers, ContDiff ℝ n L.act)
    (f : Fin G → ℝ) (xCoord : Fin G → EuclideanSpace ℝ (Fin d))
    (r : Fin G) (yObs : ℂ) :
    ContDiff ℝ n (fun α : EuclideanSpace ℝ (Fin G) ↦ ‖M.eval α f xCoord r - yObs‖ ^ 2) :=
  ((contDiff_discreteMscaleFNO_eval_at M hlayers f xCoord r).sub contDiff_const).norm_sq ℂ

/-- Fréchet differentiability of the single-pair squared complex observation residual
$\alpha \mapsto \|M.\mathrm{eval}\,\alpha\,f\,x_{\mathrm{coord}}\,r - y_{\mathrm{obs}}\|^2$
whenever $n \ne 0$. -/
theorem differentiable_norm_sq_discreteMscaleFNO_sub {G B C d : ℕ} {n : ℕ∞ω}
    (M : DiscreteMscaleFNO G B C d) (hn : n ≠ 0)
    (hlayers : ∀ i : Fin B, ∀ L ∈ (M.branches i).layers, ContDiff ℝ n L.act)
    (f : Fin G → ℝ) (xCoord : Fin G → EuclideanSpace ℝ (Fin d))
    (r : Fin G) (yObs : ℂ) :
    Differentiable ℝ (fun α : EuclideanSpace ℝ (Fin G) ↦ ‖M.eval α f xCoord r - yObs‖ ^ 2) :=
  (contDiff_norm_sq_discreteMscaleFNO_sub M hlayers f xCoord r yObs).differentiable hn

/-- Total count of real spectral parameters $2\,B\,L\,m_1\,m_2\,C^2$ across $B$ parallel branches,
$L$ Fourier layers per branch, $m_1 \times m_2$ retained $2$D complex Fourier modes, and
$C \times C$ complex channel weights (counting $2$ real scalars per complex entry). -/
def spectralRealParamCount (B L m₁ m₂ C : ℕ) : ℕ :=
  B * L * 2 * m₁ * m₂ * C ^ 2

/-- Definitional expansion of `spectralRealParamCount`. -/
theorem spectralRealParamCount_def (B L m₁ m₂ C : ℕ) :
    spectralRealParamCount B L m₁ m₂ C = B * L * 2 * m₁ * m₂ * C ^ 2 :=
  rfl

/-- Quadratic width-versus-branch trade-off law: splitting a single-branch FNO of channel width
$r C$ into $r^2$ parallel MscaleFNO branches of channel width $C$ preserves the exact spectral
parameter count identically. -/
theorem spectralRealParamCount_sq_branches_eq_mul_width (r L m₁ m₂ C : ℕ) :
    spectralRealParamCount (r ^ 2) L m₁ m₂ C = spectralRealParamCount 1 L m₁ m₂ (r * C) := by
  rw [spectralRealParamCount_def, spectralRealParamCount_def]
  ring

/-- Exact spectral parameter count ($3{,}276{,}800$ real parameters) of the baseline $4$-layer,
$20 \times 20$-mode, $32$-channel single-scale FNO configuration. -/
theorem spectralRealParamCount_fno_sec4 :
    spectralRealParamCount 1 4 20 20 32 = 3276800 := by
  norm_num [spectralRealParamCount]

/-- Exact spectral parameter count ($3{,}276{,}800$ real parameters) of the $4$-branch, $4$-layer,
$20 \times 20$-mode, $16$-channel MscaleFNO configuration, matching the $32$-channel FNO. -/
theorem spectralRealParamCount_mscalefno_sec4 :
    spectralRealParamCount 4 4 20 20 16 = 3276800 := by
  norm_num [spectralRealParamCount]

/-- Equal spectral-budget identity between the $4$-branch, $16$-channel MscaleFNO and the
single-branch, $32$-channel FNO. -/
theorem spectralRealParamCount_mscalefno_eq_fno_sec4 :
    spectralRealParamCount 4 4 20 20 16 = spectralRealParamCount 1 4 20 20 32 :=
  spectralRealParamCount_sq_branches_eq_mul_width 2 4 20 20 16

/-- Symmetric Nyquist integer mode cutoff $\lfloor (N_{\mathrm{grid}} - 1) / 2 \rfloor$ along an
$N_{\mathrm{grid}}$-point uniform grid axis. -/
def nyquistModeCutoff (Ngrid : ℕ) : ℕ :=
  (Ngrid - 1) / 2

/-- Definitional expansion of `nyquistModeCutoff`. -/
theorem nyquistModeCutoff_def (Ngrid : ℕ) :
    nyquistModeCutoff Ngrid = (Ngrid - 1) / 2 :=
  rfl

/-- For every odd grid size $N_{\mathrm{grid}}$, the symmetric mode interval
$\{-k_{\mathrm{Nyq}}, \dots, k_{\mathrm{Nyq}}\}$ has exact length
$2\,k_{\mathrm{Nyq}} + 1 = N_{\mathrm{grid}}$. -/
theorem two_mul_nyquistModeCutoff_add_one_of_odd {Ngrid : ℕ} (hodd : Odd Ngrid) :
    2 * nyquistModeCutoff Ngrid + 1 = Ngrid := by
  rcases hodd with ⟨k, rfl⟩
  rw [nyquistModeCutoff_def]
  omega

/-- On an odd $N_{\mathrm{grid}}^d$ tensor grid, setting $k_{\max} =
\mathrm{nyquistModeCutoff}\,N_{\mathrm{grid}}$ retains all $N_{\mathrm{grid}}^d$ discrete Fourier
modes with zero spectral truncation. -/
theorem card_lowFreqModes_nyquist_of_odd {d Ngrid : ℕ} (hodd : Odd Ngrid) :
    (lowFreqModes d (nyquistModeCutoff Ngrid)).card = Ngrid ^ d := by
  rw [card_lowFreqModes, two_mul_nyquistModeCutoff_add_one_of_odd hodd]

/-- Nyquist mode-cutoff verification for the $101 \times 101$ spatial grid:
$\mathrm{nyquistModeCutoff}\,101 = 50$, $2 \times 50 + 1 = 101$, and `lowFreqModes 2 50` spans all
$101^2 = 10{,}201$ discrete grid modes. -/
theorem nyquistModeCutoff_grid101 :
    nyquistModeCutoff 101 = 50 ∧
      2 * nyquistModeCutoff 101 + 1 = 101 ∧
      (lowFreqModes 2 (nyquistModeCutoff 101)).card = 101 ^ 2 := by
  have hodd : Odd 101 := ⟨50, by norm_num⟩
  refine ⟨by norm_num [nyquistModeCutoff],
    two_mul_nyquistModeCutoff_add_one_of_odd hodd,
    card_lowFreqModes_nyquist_of_odd hodd⟩

end DiscreteDifferentiability

end Papers.arxiv_2606_08448
