module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey A. Ponomarenko, Morteza Hajati,
   "Wigner picture of partially coherent accelerating beams", arXiv:2601.11416 (v1),
   https://arxiv.org/abs/2601.11416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11416.CoherenceSuppression

import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
import PaperLib.Analysis.SpecialFunctions.AiryLaplace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian-Noise Beam Marginals, Power Conservation, and Cutoff Robustness

This module establishes the spatial and momentum $L^1$ integrability, exact momentum marginal
(Eq. 18), $z$-independent total power conservation, and small-$a$ cutoff robustness for the
Gaussian-noise accelerating beams from Eqs. (18)–(21) and Figs. 1–3 of S. A. Ponomarenko and
M. Hajati, *Wigner picture of partially coherent accelerating beams*, `arXiv:2601.11416v1`.

## Main declarations

* `Papers.arxiv_2601_11416.integrable_gaussianIdealWigner_x`,
  `Papers.arxiv_2601_11416.integral_gaussianIdealWigner_x`,
  `Papers.arxiv_2601_11416.integral_gaussianBeamWigner_x`: exact spatial Lebesgue
  integrability of `gaussianIdealWigner` and `gaussianBeamWigner` and verification of the
  flat momentum marginal $2^{-2/3} f(k)$ (Eqs. 18, 21).
* `Papers.arxiv_2601_11416.integrable_gaussianBeamWigner_prod`,
  `Papers.arxiv_2601_11416.integral_intensityMarginal_gaussianNoiseSpectrum`: joint
  `L¹(ℝ × ℝ)` integrability and exact $z$- and $\xi_c$-independent total power conservation
  $\int I(X, z)\,dX = 2^{-2/3} (2\pi)^{-1} \int f(k)\,dk$.
* `Papers.arxiv_2601_11416.integrable_gaussianIdealWigner_k`,
  `Papers.arxiv_2601_11416.integral_gaussianIdealWigner_k_parabolic_shift`: Gaussian-rate
  momentum integrability of `gaussianIdealWigner` and parabolic invariance of the ideal
  intensity profile.
* `Papers.arxiv_2601_11416.gaussianCutoff`,
  `Papers.arxiv_2601_11416.tendstoUniformlyOn_gaussianBeamWigner`,
  `Papers.arxiv_2601_11416.tendstoUniformlyOn_gaussianBeamWigner_gaussianCutoff`,
  `Papers.arxiv_2601_11416.tendsto_intensityMarginal_cutoff`,
  `Papers.arxiv_2601_11416.tendsto_intensityMarginal_gaussianCutoff`: Gaussian momentum cutoff
  $f_a(k) = e^{-a^2 k^2}$, compact-momentum uniform robustness, and intensity convergence as
  $a \to 0$.

## Source correspondence

* `Wigner_picture_of_partially_coherent_accelerating_beams.tex`:
  - Eqs. (18)–(21) (lines 136–155): $L^1$ marginals and power conservation.
  - Lines 156–184 & Figs. 1–3:
    `gaussianCutoff`, `tendstoUniformlyOn_gaussianBeamWigner`,
    `tendsto_intensityMarginal_cutoff`, `tendsto_intensityMarginal_gaussianCutoff`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Eqs. 4, 8, and 14).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2601_11416

/-! ### 1. Exact Spatial L¹ Integrability, Eq. (18) Integral, and Power Conservation -/

private lemma two_rpow_one_third_mul_half :
    (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 / 3 : ℝ) := by
  rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
  norm_num

private lemma gaussianIdealWigner_eq_laplace (ξc X k z : ℝ) :
    gaussianIdealWigner ξc X k z =
      ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3))) *
        (Real.exp (ξc⁻¹ * (2 * X + (-z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2))) *
          Real.airyAi (2 * X + (-z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2))) := by
  rw [gaussianIdealWigner_def]
  have harg : 2 * X - z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2 =
      2 * X + (-z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2) := by ring
  rw [harg]
  by_cases hξ0 : ξc = 0
  · subst hξ0
    simp only [div_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_add, Real.exp_zero,
      inv_zero, zero_mul, one_mul, mul_one]
  · have hexp : Real.exp ((2 * X - z ^ 2 + (k - z) ^ 2) / ξc + 2 / (3 * ξc ^ 3)) =
        Real.exp (-1 / (3 * ξc ^ 3)) *
          Real.exp (ξc⁻¹ * (2 * X + (-z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hξ0]
      ring
    rw [hexp]
    ring

/-- Spatial Lebesgue integrability `X ↦ gaussianIdealWigner ξc X k z` for every `ξc > 0`. -/
theorem integrable_gaussianIdealWigner_x {ξc : ℝ} (hξ : 0 < ξc) (k z : ℝ) :
    Integrable (fun X : ℝ ↦ gaussianIdealWigner ξc X k z) := by
  let c : ℝ := -z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2
  let g : ℝ → ℝ := fun u ↦ Real.exp (ξc⁻¹ * u) * Real.airyAi u
  have hg : Integrable g := Real.integrable_exp_mul_airyAi_of_pos (inv_pos.mpr hξ)
  have hshift : Integrable (fun y : ℝ ↦ g (y + c)) :=
    hg.comp_add_right c
  have hcomp : Integrable (fun X : ℝ ↦ g (2 * X + c)) :=
    (integrable_comp_mul_left_iff (fun y : ℝ ↦ g (y + c)) (by norm_num : (2 : ℝ) ≠ 0)).mpr hshift
  have hmul := hcomp.const_mul ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3)))
  refine hmul.congr (Eventually.of_forall fun X ↦ ?_)
  exact (gaussianIdealWigner_eq_laplace ξc X k z).symm

/-- Exact spatial integral of `gaussianIdealWigner`: `∫ X, gaussianIdealWigner ξc X k z = 2^(-2/3)`
for every `ξc > 0` and all `k, z : ℝ`. -/
theorem integral_gaussianIdealWigner_x {ξc : ℝ} (hξ : 0 < ξc) (k z : ℝ) :
    ∫ X : ℝ, gaussianIdealWigner ξc X k z = (2 : ℝ) ^ (-2 / 3 : ℝ) := by
  let c : ℝ := -z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2
  let g : ℝ → ℝ := fun u ↦ Real.exp (ξc⁻¹ * u) * Real.airyAi u
  have hfun : (fun X : ℝ ↦ gaussianIdealWigner ξc X k z) =
      fun X : ℝ ↦ ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3))) * g (2 * X + c) :=
    funext fun X ↦ gaussianIdealWigner_eq_laplace ξc X k z
  have hscale := Measure.integral_comp_mul_left (fun y : ℝ ↦ g (y + c)) 2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), smul_eq_mul] at hscale
  have hshift : ∫ y : ℝ, g (y + c) = ∫ u : ℝ, g u :=
    integral_add_right_eq_self g c
  have hlap : ∫ u : ℝ, g u = Real.exp (ξc⁻¹ ^ 3 / 3) :=
    Real.integral_exp_mul_airyAi_of_pos (inv_pos.mpr hξ)
  have hexp_cancel : Real.exp (-1 / (3 * ξc ^ 3)) * Real.exp (ξc⁻¹ ^ 3 / 3) = 1 := by
    rw [← Real.exp_add]
    have h0 : -1 / (3 * ξc ^ 3) + ξc⁻¹ ^ 3 / 3 = 0 := by
      field_simp [hξ.ne']; ring
    rw [h0, Real.exp_zero]
  rw [hfun, integral_const_mul, hscale, hshift, hlap]
  calc (2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3)) *
        ((2 : ℝ)⁻¹ * Real.exp (ξc⁻¹ ^ 3 / 3))
      = ((2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ)⁻¹) *
          (Real.exp (-1 / (3 * ξc ^ 3)) * Real.exp (ξc⁻¹ ^ 3 / 3)) := by ring
    _ = (2 : ℝ) ^ (-2 / 3 : ℝ) * 1 := by rw [two_rpow_one_third_mul_half, hexp_cancel]
    _ = (2 : ℝ) ^ (-2 / 3 : ℝ) := mul_one _

/-- Exact `X`-integrability of `gaussianBeamWigner f` for any `f : ℝ → ℝ` and `ξc > 0`. -/
theorem integrable_gaussianBeamWigner_x (f : ℝ → ℝ) {ξc : ℝ} (hξ : 0 < ξc) (k z : ℝ) :
    Integrable (fun X : ℝ ↦ gaussianBeamWigner f ξc X k z) := by
  simpa only [gaussianBeamWigner_def] using
    (integrable_gaussianIdealWigner_x hξ k z).const_mul (f k)

/-- **Exact Eq. (18) momentum marginal for Gaussian-noise beams**: for any cutoff `f : ℝ → ℝ`
and `ξc > 0`, `∫ X, gaussianBeamWigner f ξc X k z = 2^(-2/3) * f k`. -/
theorem integral_gaussianBeamWigner_x (f : ℝ → ℝ) {ξc : ℝ} (hξ : 0 < ξc) (k z : ℝ) :
    ∫ X : ℝ, gaussianBeamWigner f ξc X k z = (2 : ℝ) ^ (-2 / 3 : ℝ) * f k := by
  simp_rw [gaussianBeamWigner_def, integral_const_mul, integral_gaussianIdealWigner_x hξ k z]
  ring

private lemma integral_abs_gaussianIdealWigner_x_eq (ξc k z : ℝ) :
    ∫ X : ℝ, |gaussianIdealWigner ξc X k z| =
      (2 : ℝ) ^ (-2 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3)) *
        ∫ u : ℝ, |Real.exp (ξc⁻¹ * u) * Real.airyAi u| := by
  let c : ℝ := -z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2
  let g : ℝ → ℝ := fun u ↦ |Real.exp (ξc⁻¹ * u) * Real.airyAi u|
  have hfun : (fun X : ℝ ↦ |gaussianIdealWigner ξc X k z|) =
      fun X : ℝ ↦ ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3))) * g (2 * X + c) := by
    ext X
    rw [gaussianIdealWigner_eq_laplace, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3)))]
  have hscale := Measure.integral_comp_mul_left (fun y : ℝ ↦ g (y + c)) 2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), smul_eq_mul] at hscale
  have hshift : ∫ y : ℝ, g (y + c) = ∫ u : ℝ, g u :=
    integral_add_right_eq_self g c
  rw [hfun, integral_const_mul, hscale, hshift]
  calc (2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3)) * ((2 : ℝ)⁻¹ * ∫ u : ℝ, g u)
      = ((2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ)⁻¹) * Real.exp (-1 / (3 * ξc ^ 3)) *
          ∫ u : ℝ, g u := by ring
    _ = (2 : ℝ) ^ (-2 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3)) *
          ∫ u : ℝ, |Real.exp (ξc⁻¹ * u) * Real.airyAi u| := by
        rw [two_rpow_one_third_mul_half]

/-- Joint phase-space integrability `(X, k) ↦ gaussianBeamWigner f ξc X k z` on `ℝ × ℝ`
for every `f ∈ L¹(ℝ)` and `ξc > 0`. -/
theorem integrable_gaussianBeamWigner_prod {f : ℝ → ℝ} (hf : Integrable f) {ξc : ℝ}
    (hξ : 0 < ξc) (z : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ gaussianBeamWigner f ξc q.1 q.2 z) (volume.prod volume) := by
  let c₀ : ℝ := (2 : ℝ) ^ (-2 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3)) *
    ∫ u : ℝ, |Real.exp (ξc⁻¹ * u) * Real.airyAi u|
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ gaussianBeamWigner f ξc q.2 q.1 z) (volume.prod volume) := by
    have heq : (fun q : ℝ × ℝ ↦ gaussianBeamWigner f ξc q.2 q.1 z) =
        fun q : ℝ × ℝ ↦ f q.1 * gaussianIdealWigner ξc q.2 q.1 z :=
      funext fun q ↦ gaussianBeamWigner_def f ξc q.2 q.1 z
    rw [heq]
    exact hf.aestronglyMeasurable.comp_fst.mul
      ((continuous_gaussianIdealWigner ξc z).comp continuous_swap).aestronglyMeasurable
  have hinner : ∀ k : ℝ, Integrable (fun X : ℝ ↦ gaussianBeamWigner f ξc X k z) :=
    fun k ↦ integrable_gaussianBeamWigner_x f hξ k z
  have hnorm_k : Integrable (fun k : ℝ ↦ ∫ X : ℝ, ‖gaussianBeamWigner f ξc X k z‖) := by
    have heq : (fun k : ℝ ↦ ∫ X : ℝ, ‖gaussianBeamWigner f ξc X k z‖) =
        fun k : ℝ ↦ c₀ * |f k| := by
      ext k
      simp_rw [Real.norm_eq_abs, gaussianBeamWigner_def, abs_mul, integral_const_mul,
        integral_abs_gaussianIdealWigner_x_eq ξc k z]
      dsimp only [c₀]
      ring
    rw [heq]
    exact hf.norm.const_mul c₀
  have hswap : Integrable (fun q : ℝ × ℝ ↦ gaussianBeamWigner f ξc q.2 q.1 z)
      (volume.prod volume) :=
    (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall hinner, hnorm_k⟩
  exact integrable_swap_iff.mp hswap

/-- **Total power conservation (Eqs. 18–21)**: for any `f ∈ L¹(ℝ)` and `ξc > 0`, the spatial
intensity marginal `X ↦ intensityMarginal f (gaussianNoiseSpectrum ξc) X z` is Lebesgue integrable
with `z`- and `ξc`-independent total integral `2^(-2/3) * (2π)⁻¹ * ∫ f(k) dk`. -/
theorem integral_intensityMarginal_gaussianNoiseSpectrum {f : ℝ → ℝ} (hf : Integrable f)
    {ξc : ℝ} (hξ : 0 < ξc) (z : ℝ) :
    Integrable (fun X : ℝ ↦ intensityMarginal f (gaussianNoiseSpectrum ξc) X z) ∧
      ∫ X : ℝ, intensityMarginal f (gaussianNoiseSpectrum ξc) X z =
        (2 : ℝ) ^ (-2 / 3 : ℝ) * (2 * Real.pi)⁻¹ * ∫ k : ℝ, f k := by
  have hprod := integrable_gaussianBeamWigner_prod hf hξ z
  have heq : (fun X : ℝ ↦ intensityMarginal f (gaussianNoiseSpectrum ξc) X z) =
      fun X : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ k : ℝ, gaussianBeamWigner f ξc X k z := by
    ext X
    rw [intensityMarginal_def]
    simp_rw [finitePowerWigner_gaussianNoiseSpectrum_eq f hξ]
  have hint_X : Integrable (fun X : ℝ ↦ ∫ k : ℝ, gaussianBeamWigner f ξc X k z) :=
    hprod.integral_prod_left
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hint_X.const_mul _
  · rw [heq, integral_const_mul, integral_integral_swap hprod]
    simp_rw [integral_gaussianBeamWigner_x f hξ _ z, integral_const_mul]
    ring

/-! ### 2. Momentum Integrability and Small-`a` Cutoff Robustness (Figs. 1–3) -/

/-- Momentum-space Lebesgue integrability `k ↦ gaussianIdealWigner ξc X k z` for every `ξc > 0`
and all `(X, z) ∈ ℝ²`, via exponential decay of `Real.airyAi`. -/
theorem integrable_gaussianIdealWigner_k {ξc : ℝ} (hξ : 0 < ξc) (X z : ℝ) :
    Integrable (fun k : ℝ ↦ gaussianIdealWigner ξc X k z) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Real.exists_abs_airyAi_le
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := Real.exists_abs_airyAi_le_exp_neg (1 / ξc + 1) (by positivity)
  let C : ℝ := max C₀ C₁
  let c : ℝ := 2 * X - z ^ 2 + 1 / ξc ^ 2
  let K : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3)) * C * Real.exp (-c)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  have hgauss : Integrable (fun k : ℝ ↦ Real.exp (-1 * (k - z) ^ 2)) :=
    (integrable_exp_neg_mul_sq zero_lt_one).comp_sub_right z
  refine (hgauss.const_mul K).mono'
    ((continuous_gaussianIdealWigner ξc z).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun k ↦ ?_)
  let u : ℝ := c + (k - z) ^ 2
  have hu_bd : Real.exp (ξc⁻¹ * u) * |Real.airyAi u| ≤ C * Real.exp (-u) := by
    rcases le_or_gt 0 u with hu | hu
    · calc Real.exp (ξc⁻¹ * u) * |Real.airyAi u|
          ≤ Real.exp (ξc⁻¹ * u) * (C₁ * Real.exp (-(1 / ξc + 1) * u)) :=
            mul_le_mul_of_nonneg_left (hC₁ u hu) (Real.exp_pos _).le
        _ = C₁ * (Real.exp (ξc⁻¹ * u) * Real.exp (-(1 / ξc + 1) * u)) := by ring
        _ = C₁ * Real.exp (-u) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ C * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · have hexp1 : Real.exp (ξc⁻¹ * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hξ).le hu.le)
      have hexp2 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
      calc Real.exp (ξc⁻¹ * u) * |Real.airyAi u|
          ≤ 1 * C₀ := mul_le_mul hexp1 (hC₀ u) (abs_nonneg _) zero_le_one
        _ ≤ C * Real.exp (-u) := by
            rw [one_mul, ← mul_one C₀]
            exact mul_le_mul (le_max_left _ _) hexp2 zero_le_one hC_pos.le
  rw [Real.norm_eq_abs, gaussianIdealWigner_eq_laplace]
  have harg : 2 * X + (-z ^ 2 + 1 / ξc ^ 2 + (k - z) ^ 2) = u := by
    dsimp only [u, c]; ring
  rw [harg, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ)),
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  calc (2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3)) *
        (Real.exp (ξc⁻¹ * u) * |Real.airyAi u|)
      ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-1 / (3 * ξc ^ 3)) * (C * Real.exp (-u)) := by
        gcongr
    _ = K * Real.exp (-1 * (k - z) ^ 2) := by
        dsimp only [K, u]
        rw [neg_add, Real.exp_add]
        ring_nf

/-- Ideal intensity marginal `(2π)⁻¹ ∫ k, gaussianIdealWigner ξc X k z` is translation-invariant
along the parabolic accelerating trajectory `(X, z) ↦ (X + z² / 2, z)` for `ξc > 0`. -/
theorem integral_gaussianIdealWigner_k_parabolic_shift {ξc : ℝ} (hξ : 0 < ξc) (X z : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ k : ℝ, gaussianIdealWigner ξc (X + z ^ 2 / 2) k z =
      (2 * Real.pi)⁻¹ * ∫ k : ℝ, gaussianIdealWigner ξc X k 0 := by
  congr 1
  rw [← integral_add_right_eq_self (fun k : ℝ ↦ gaussianIdealWigner ξc (X + z ^ 2 / 2) k z) z]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  exact gaussianIdealWigner_parabolic_shift hξ X k z

/-- Gaussian momentum-space cutoff function `f_a(k) = exp(-a² k²)` (lines 156, 176). -/
def gaussianCutoff (a k : ℝ) : ℝ :=
  Real.exp (-a ^ 2 * k ^ 2)

theorem gaussianCutoff_def (a k : ℝ) : gaussianCutoff a k = Real.exp (-a ^ 2 * k ^ 2) := by
  rfl

theorem gaussianCutoff_pos (a k : ℝ) : 0 < gaussianCutoff a k :=
  Real.exp_pos _

theorem gaussianCutoff_le_one (a k : ℝ) : gaussianCutoff a k ≤ 1 := by
  rw [gaussianCutoff_def, Real.exp_le_one_iff]
  nlinarith [sq_nonneg a, sq_nonneg k]

@[simp]
theorem gaussianCutoff_zero (k : ℝ) : gaussianCutoff 0 k = 1 := by
  simp [gaussianCutoff_def]

@[fun_prop]
theorem continuous_gaussianCutoff (a : ℝ) : Continuous (gaussianCutoff a) := by
  unfold gaussianCutoff
  fun_prop

theorem integrable_gaussianCutoff {a : ℝ} (ha : a ≠ 0) : Integrable (gaussianCutoff a) := by
  unfold gaussianCutoff
  exact integrable_exp_neg_mul_sq (sq_pos_of_ne_zero ha)

theorem integral_gaussianCutoff {a : ℝ} (ha : a ≠ 0) :
    ∫ k : ℝ, gaussianCutoff a k = Real.sqrt (Real.pi / a ^ 2) := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hfun : gaussianCutoff a = fun k : ℝ ↦ Real.exp (-1 * (|a| * k) ^ 2) := by
    ext k
    rw [gaussianCutoff_def, mul_pow, sq_abs]
    ring_nf
  have hsc := Measure.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-1 * u ^ 2)) |a|
  rw [abs_of_pos (inv_pos.mpr ha_pos), smul_eq_mul, integral_gaussian (1 : ℝ), div_one] at hsc
  rw [hfun, hsc, ← Real.sqrt_sq ha_pos.le, sq_abs]
  calc (Real.sqrt (a ^ 2))⁻¹ * Real.sqrt Real.pi
      = Real.sqrt (a ^ 2)⁻¹ * Real.sqrt Real.pi := by rw [Real.sqrt_inv]
    _ = Real.sqrt ((a ^ 2)⁻¹ * Real.pi) :=
        (Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg a)) Real.pi).symm
    _ = Real.sqrt (Real.pi / a ^ 2) := by rw [inv_mul_eq_div]

/-- Explicit total power for the Gaussian cutoff `gaussianCutoff a` (`a ≠ 0`, `ξc > 0`). -/
theorem integral_intensityMarginal_gaussianCutoff {a ξc : ℝ} (ha : a ≠ 0) (hξ : 0 < ξc)
    (z : ℝ) :
    ∫ X : ℝ, intensityMarginal (gaussianCutoff a) (gaussianNoiseSpectrum ξc) X z =
      (2 : ℝ) ^ (-2 / 3 : ℝ) * (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / a ^ 2) := by
  rw [(integral_intensityMarginal_gaussianNoiseSpectrum (integrable_gaussianCutoff ha) hξ z).2,
    integral_gaussianCutoff ha]

/-- **General cutoff-shape insensitivity (line 158)**: whenever a cutoff family `f a` converges
uniformly to `1` on `S ⊆ ℝ` as `a → 0`, `gaussianBeamWigner (f a) ξc X k z` converges
uniformly on `{ (X, k, z) | k ∈ S }` to the ideal WDF `gaussianIdealWigner ξc X k z`. -/
theorem tendstoUniformlyOn_gaussianBeamWigner {ξc : ℝ} (hξ : 0 < ξc) {f : ℝ → ℝ → ℝ}
    {S : Set ℝ} (hf : TendstoUniformlyOn f (fun _ ↦ (1 : ℝ)) (𝓝 (0 : ℝ)) S) :
    TendstoUniformlyOn
      (fun a (q : ℝ × ℝ × ℝ) ↦ gaussianBeamWigner (f a) ξc q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ gaussianIdealWigner ξc q.1 q.2.1 q.2.2)
      (𝓝 (0 : ℝ)) {q : ℝ × ℝ × ℝ | q.2.1 ∈ S} := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_gaussianIdealWigner_le
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
  intro ε hε
  filter_upwards [hf (ε / C) (div_pos hε hC_pos)] with a ha ⟨X, k, z⟩ hk
  rw [Real.dist_eq, gaussianBeamWigner_def,
    show gaussianIdealWigner ξc X k z - f a k * gaussianIdealWigner ξc X k z =
      (1 - f a k) * gaussianIdealWigner ξc X k z by ring,
    abs_mul]
  have ha_k : |1 - f a k| < ε / C := by
    simpa [Real.dist_eq] using ha k hk
  have hW := hC hξ X k z
  calc |1 - f a k| * |gaussianIdealWigner ξc X k z|
      ≤ |1 - f a k| * C := mul_le_mul_of_nonneg_left hW (abs_nonneg _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right ha_k hC_pos
    _ = ε := by field_simp [hC_pos.ne']

/-- **Gaussian-cutoff robustness (Figs. 1–2)**: `gaussianBeamWigner (gaussianCutoff a) ξc`
converges uniformly to `gaussianIdealWigner ξc` on every momentum-bounded slice `|k| ≤ R`
as `a → 0`. -/
theorem tendstoUniformlyOn_gaussianBeamWigner_gaussianCutoff {ξc : ℝ} (hξ : 0 < ξc) (R : ℝ) :
    TendstoUniformlyOn
      (fun a (q : ℝ × ℝ × ℝ) ↦ gaussianBeamWigner (gaussianCutoff a) ξc q.1 q.2.1 q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ gaussianIdealWigner ξc q.1 q.2.1 q.2.2)
      (𝓝 (0 : ℝ)) {q : ℝ × ℝ × ℝ | |q.2.1| ≤ R} := by
  refine tendstoUniformlyOn_gaussianBeamWigner hξ (S := {k : ℝ | |k| ≤ R}) ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun a : ℝ ↦ 1 - Real.exp (-a ^ 2 * R ^ 2)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ ↦ 1 - Real.exp (-a ^ 2 * R ^ 2)) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with a ha k hk
  rw [Real.dist_eq, gaussianCutoff_def]
  have h_le : 1 - Real.exp (-a ^ 2 * k ^ 2) ≤ 1 - Real.exp (-a ^ 2 * R ^ 2) := by
    have hk2 : k ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs k]
      exact sq_le_sq' (by linarith [abs_nonneg k]) hk
    have hexp : Real.exp (-a ^ 2 * R ^ 2) ≤ Real.exp (-a ^ 2 * k ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg a])
    linarith
  have h_nn : 0 ≤ 1 - Real.exp (-a ^ 2 * k ^ 2) := by
    linarith [gaussianCutoff_le_one a k, gaussianCutoff_def a k]
  rw [abs_of_nonneg h_nn]
  have hdist : |1 - Real.exp (-a ^ 2 * R ^ 2)| < ε := by
    simpa [Real.dist_eq] using ha
  exact h_le.trans_lt ((le_abs_self _).trans_lt hdist)

/-- **Intensity-marginal cutoff convergence (Fig. 3, line 158)**: for any uniformly bounded
measurable cutoff family `f a` converging pointwise to `1` as `a → 0`,
`intensityMarginal (f a) (gaussianNoiseSpectrum ξc) X z` converges to
`(2π)⁻¹ ∫ k, gaussianIdealWigner ξc X k z`. -/
theorem tendsto_intensityMarginal_cutoff {ξc : ℝ} (hξ : 0 < ξc) {f : ℝ → ℝ → ℝ} (B : ℝ)
    (hf_meas : ∀ a : ℝ, AEStronglyMeasurable (f a) volume)
    (hf_bd : ∀ a k : ℝ, |f a k| ≤ B)
    (hf_pt : ∀ k : ℝ, Tendsto (fun a : ℝ ↦ f a k) (𝓝 (0 : ℝ)) (𝓝 1)) (X z : ℝ) :
    Tendsto (fun a : ℝ ↦ intensityMarginal (f a) (gaussianNoiseSpectrum ξc) X z) (𝓝 (0 : ℝ))
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ k : ℝ, gaussianIdealWigner ξc X k z)) := by
  have hint_k := integrable_gaussianIdealWigner_k hξ X z
  have hlim_int : Tendsto (fun a : ℝ ↦ ∫ k : ℝ, gaussianBeamWigner (f a) ξc X k z) (𝓝 (0 : ℝ))
      (𝓝 (∫ k : ℝ, gaussianIdealWigner ξc X k z)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : ℝ ↦ B * |gaussianIdealWigner ξc X k z|) ?_ ?_ (hint_k.norm.const_mul B) ?_
    · refine Eventually.of_forall fun a ↦ ?_
      simp_rw [gaussianBeamWigner_def]
      exact (hf_meas a).mul
        ((continuous_gaussianIdealWigner ξc z).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun a ↦ Eventually.of_forall fun k ↦ ?_
      rw [Real.norm_eq_abs, gaussianBeamWigner_def, abs_mul]
      exact mul_le_mul_of_nonneg_right (hf_bd a k) (abs_nonneg _)
    · refine Eventually.of_forall fun k ↦ ?_
      simpa only [gaussianBeamWigner_def, one_mul] using
        (hf_pt k).mul (tendsto_const_nhds (x := gaussianIdealWigner ξc X k z))
  have hmul := tendsto_const_nhds (x := (2 * Real.pi)⁻¹).mul hlim_int
  refine hmul.congr fun a ↦ ?_
  rw [intensityMarginal_def]
  simp_rw [finitePowerWigner_gaussianNoiseSpectrum_eq (f a) hξ]

/-- Convergence of the Gaussian-cutoff intensity marginal `I(X, z)` to the ideal intensity marginal
as the cutoff scale `a → 0`. -/
theorem tendsto_intensityMarginal_gaussianCutoff {ξc : ℝ} (hξ : 0 < ξc) (X z : ℝ) :
    Tendsto (fun a : ℝ ↦ intensityMarginal (gaussianCutoff a) (gaussianNoiseSpectrum ξc) X z)
      (𝓝 (0 : ℝ)) (𝓝 ((2 * Real.pi)⁻¹ * ∫ k : ℝ, gaussianIdealWigner ξc X k z)) :=
  tendsto_intensityMarginal_cutoff hξ 1
    (fun a ↦ (continuous_gaussianCutoff a).aestronglyMeasurable)
    (fun a k ↦ by rw [abs_of_pos (gaussianCutoff_pos a k)]; exact gaussianCutoff_le_one a k)
    (fun k ↦ by
      have hc : Continuous (fun a : ℝ ↦ gaussianCutoff a k) := by
        unfold gaussianCutoff; fun_prop
      simpa using hc.tendsto 0)
    X z

end Papers.arxiv_2601_11416
