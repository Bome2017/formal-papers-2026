module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pratt, Oleh Savchuk, Eren Erdogan,
   Ekaksh Kataria, Christal Martin, Syed Afrid Jahan, Frederi Viens, "Optimally Emulating Smooth
   Functions for Bayesian Analyses", arXiv:2610.29685, https://arxiv.org/abs/2610.29685.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29685.AccuracyAndPriors
public import Papers.arxiv_2610_29685.BasisAndKernel
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Closed-Form 1D Gaussian and Uniform Prior Integrals

Formalization of Section 3.2.1 (`smooth_optimize.tex`) of Pratt, Savchuk, Erdogan, Kataria,
Martin, Jahan, and Viens, *Optimally Emulating Smooth Functions for Bayesian Analyses*
(`arXiv:2610.29685`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `gaussianPriorI`, `gaussianPriorJa`, `gaussianPriorJb`, `gaussianPriorK` — closed-form 1D
  Gaussian prior overlap and weighted moment integrals (`prior1DI_gaussianPriorPDF` through
  `prior1DK_gaussianPriorPDF`), plus positivity (`gaussianPriorI_pos`) and integrability lemmas.
* `uniformPriorThetaBar`, `uniformPriorDeltaTheta`, `uniformPriorThetaPlus`,
  `uniformPriorThetaMinus`, `uniformPriorP`, `uniformPriorQ`, `uniformPriorR`, `uniformPriorI`,
  `uniformPriorJa`, `uniformPriorJb`, `uniformPriorK` — closed-form 1D uniform prior overlap and
  weighted moment integrals in terms of `TauCeti.Real.erf` (`prior1DI_uniformPriorPDF` through
  `prior1DK_uniformPriorPDF`), plus positivity (`uniformPriorI_pos`) and integrability.

## Source correspondence

* `smooth_optimize.tex`:
  -  (`smooth_optimize.tex:124-153`) — `gaussianPriorI`,
    `gaussianPriorJa`, `gaussianPriorJb`, `gaussianPriorK`, `prior1DI_gaussianPriorPDF`,
    `prior1DJa_gaussianPriorPDF`, `prior1DJb_gaussianPriorPDF`, `prior1DK_gaussianPriorPDF`.
  -  (`smooth_optimize.tex:156-199`) — `uniformPriorThetaBar`,
    `uniformPriorDeltaTheta`, `uniformPriorThetaPlus`, `uniformPriorThetaMinus`, `uniformPriorP`,
    `uniformPriorQ`, `uniformPriorR`, `uniformPriorI`, `uniformPriorJa`, `uniformPriorJb`,
    `uniformPriorK`, `prior1DI_uniformPriorPDF`, `prior1DJa_uniformPriorPDF`,
    `prior1DJb_uniformPriorPDF`, `prior1DK_uniformPriorPDF`.

## Formalization Notes

* `smooth_optimize.tex`: in `eq:guassianbeta` (lines 136, 142), `J_{ab;ai}` and `J_{ab;bi}` write
  the multi-dimensional squared norm `|\vec{θ}_a - \vec{θ}_b|^2` in place of `(θ_{ai} - θ_{bi})^2`.
* In `eq:uniformthetamax`: line 173 writes `√π γ` instead of `√(π / γ)` in `q`; lines 183 and
  186 write `- Δθ^2` instead of `+ Δθ^2` in `(1 / (2γ) + Δθ^2) I_{ab;i}`; and lines 184 and 187
  capitalize `P` in place of `p`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2610_29685

/-! ### 1. Exact 1D Gaussian Prior Integrals -/

section GaussianPrior1D

/-- Closed-form 1D Gaussian prior overlap $I_{ab;i}$ (`eq:guassianbeta`). -/
def gaussianPriorI (β a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
  √(β / lam) * Real.exp (-(γ ^ 2 * (a - b) ^ 2 + β * γ * (a ^ 2 + b ^ 2)) / (2 * lam))

/-- Definitional unfolding of `gaussianPriorI`. -/
theorem gaussianPriorI_def (β a b Λ : ℝ) :
    gaussianPriorI β a b Λ =
      let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
      √(β / lam) * Real.exp (-(γ ^ 2 * (a - b) ^ 2 + β * γ * (a ^ 2 + b ^ 2)) / (2 * lam)) := rfl

/-- Strict positivity of `gaussianPriorI` for `β > 0` and `Λ > 0`. -/
theorem gaussianPriorI_pos {β : ℝ} (hβ : 0 < β) (a b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < gaussianPriorI β a b Λ := by
  rw [gaussianPriorI_def]; exact mul_pos (Real.sqrt_pos.mpr (div_pos hβ (by positivity)))
    (Real.exp_pos _)

/-- Closed-form 1D Gaussian prior integral $J_{ab;ai}$ (`eq:guassianbeta`). -/
def gaussianPriorJa (β a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
  gaussianPriorI β a b Λ * (1 / lam + (a - b) ^ 2 * (γ ^ 2 + β * γ) / lam ^ 2 +
    (a ^ 2 + b ^ 2) * β ^ 2 / (2 * lam ^ 2) + β * (a ^ 2 - b ^ 2) / (2 * lam))

/-- Definitional unfolding of `gaussianPriorJa`. -/
theorem gaussianPriorJa_def (β a b Λ : ℝ) :
    gaussianPriorJa β a b Λ =
      let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
      gaussianPriorI β a b Λ * (1 / lam + (a - b) ^ 2 * (γ ^ 2 + β * γ) / lam ^ 2 +
        (a ^ 2 + b ^ 2) * β ^ 2 / (2 * lam ^ 2) + β * (a ^ 2 - b ^ 2) / (2 * lam)) := rfl

/-- Closed-form 1D Gaussian prior integral $J_{ab;bi}$ (`eq:guassianbeta`). -/
def gaussianPriorJb (β a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
  gaussianPriorI β a b Λ * (1 / lam + (a - b) ^ 2 * (γ ^ 2 + β * γ) / lam ^ 2 +
    (a ^ 2 + b ^ 2) * β ^ 2 / (2 * lam ^ 2) - β * (a ^ 2 - b ^ 2) / (2 * lam))

/-- Definitional unfolding of `gaussianPriorJb`. -/
theorem gaussianPriorJb_def (β a b Λ : ℝ) :
    gaussianPriorJb β a b Λ =
      let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
      gaussianPriorI β a b Λ * (1 / lam + (a - b) ^ 2 * (γ ^ 2 + β * γ) / lam ^ 2 +
        (a ^ 2 + b ^ 2) * β ^ 2 / (2 * lam ^ 2) - β * (a ^ 2 - b ^ 2) / (2 * lam)) := rfl

/-- Closed-form 1D Gaussian prior integral $K_{ab;i}$ (`eq:guassianbeta`). -/
def gaussianPriorK (β a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
  gaussianPriorJa β a b Λ * gaussianPriorJb β a b Λ / gaussianPriorI β a b Λ +
    gaussianPriorI β a b Λ * (2 / lam ^ 2 + 2 * β ^ 2 * (a ^ 2 + b ^ 2) / lam ^ 3 -
      (4 * γ ^ 2 + 2 * β * lam) * (a - b) ^ 2 / lam ^ 3)

/-- Definitional unfolding of `gaussianPriorK`. -/
theorem gaussianPriorK_def (β a b Λ : ℝ) :
    gaussianPriorK β a b Λ =
      let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
      gaussianPriorJa β a b Λ * gaussianPriorJb β a b Λ / gaussianPriorI β a b Λ +
        gaussianPriorI β a b Λ * (2 / lam ^ 2 + 2 * β ^ 2 * (a ^ 2 + b ^ 2) / lam ^ 3 -
          (4 * γ ^ 2 + 2 * β * lam) * (a - b) ^ 2 / lam ^ 3) := rfl

private lemma sq_sub_le_poly4 (a θ : ℝ) : (θ - a) ^ 2 ≤ 2 * (1 + a ^ 2) * (1 + θ ^ 4) := by
  have h1 : θ ^ 2 ≤ 1 + θ ^ 4 := by nlinarith [sq_nonneg (θ ^ 2 - 1)]
  have h2 : (θ - a) ^ 2 ≤ 2 * (θ ^ 2 + a ^ 2) := by nlinarith [sq_nonneg (θ + a)]
  nlinarith [sq_nonneg a, sq_nonneg (θ ^ 2)]

private lemma biquad_sub_le_poly4 (a b θ : ℝ) :
    (θ - a) ^ 2 * (θ - b) ^ 2 ≤ 16 * (1 + a ^ 4 + b ^ 4) * (1 + θ ^ 4) := by
  have hm : (θ - a) ^ 2 * (θ - b) ^ 2 ≤ 4 * (θ ^ 2 + a ^ 2) * (θ ^ 2 + b ^ 2) := by
    nlinarith [mul_le_mul (by nlinarith [sq_nonneg (θ + a)] : (θ - a) ^ 2 ≤ 2 * (θ ^ 2 + a ^ 2))
      (by nlinarith [sq_nonneg (θ + b)] : (θ - b) ^ 2 ≤ 2 * (θ ^ 2 + b ^ 2))
      (sq_nonneg _) (by positivity)]
  have h3 : (θ ^ 2 + a ^ 2) * (θ ^ 2 + b ^ 2) ≤ 2 * (θ ^ 4 + a ^ 4 + b ^ 4 + 1) := by
    nlinarith [sq_nonneg (θ ^ 2 - a ^ 2), sq_nonneg (θ ^ 2 - b ^ 2), sq_nonneg (a ^ 2 - b ^ 2)]
  have h4 : θ ^ 4 + a ^ 4 + b ^ 4 + 1 ≤ 2 * (1 + a ^ 4 + b ^ 4) * (1 + θ ^ 4) := by
    nlinarith [mul_nonneg (add_nonneg (pow_nonneg (sq_nonneg a) 2) (pow_nonneg (sq_nonneg b) 2))
      (pow_nonneg (sq_nonneg θ) 2), pow_nonneg (sq_nonneg a) 2, pow_nonneg (sq_nonneg b) 2,
      pow_nonneg (sq_nonneg θ) 2]
  linarith

private lemma gaussianPrior1D_poly_eval {β a b Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ)
    (p : ℝ → ℝ) (c₄ c₃ c₂ c₁ c₀ : ℝ) (hbd : ∃ C : ℝ, ∀ θ : ℝ, |p θ| ≤ C * (1 + θ ^ 4))
    (hp : let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β; let μ := γ * (a + b) / lam
      ∀ θ : ℝ, p θ = c₄ * (θ - μ) ^ 4 + c₃ * (θ - μ) ^ 3 + c₂ * (θ - μ) ^ 2 +
        c₁ * (θ - μ) + c₀) :
    let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
    Integrable (fun θ : ℝ ↦
      gaussianPriorPDF β θ * p θ * Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2))) ∧
    (∫ θ : ℝ, gaussianPriorPDF β θ * p θ *
        Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2))) =
      gaussianPriorI β a b Λ * (3 * c₄ * lam⁻¹ ^ 2 + c₂ * lam⁻¹ + c₀) := by
  intro γ lam; let μ := γ * (a + b) / lam; let v : NNReal := Real.toNNReal lam⁻¹
  have hlam : 0 < lam := by positivity
  have hv : (v : ℝ) = lam⁻¹ := Real.coe_toNNReal lam⁻¹ (by positivity)
  have hv_ne : v ≠ 0 := by rw [← NNReal.coe_ne_zero, hv]; positivity
  have hpre : (√(2 * Real.pi / β))⁻¹ = √(β / lam) * (√(2 * Real.pi * (v : ℝ)))⁻¹ := by
    rw [Real.sqrt_div (by positivity) β, Real.sqrt_div hβ.le lam,
      show √(2 * Real.pi * (v : ℝ)) = √(2 * Real.pi) / √lam by
        rw [hv, ← div_eq_mul_inv, Real.sqrt_div (by positivity) lam]]
    have hsπ : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsβ : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hslam : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'; field_simp [hsπ, hsβ, hslam]
  have heq : (fun θ : ℝ ↦ gaussianPriorPDF β θ * p θ *
        Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2))) =
      fun θ : ℝ ↦ gaussianPriorI β a b Λ * (gaussianPDFReal μ v θ * p θ) := funext fun θ ↦ by
    have hexp : -β * θ ^ 2 / 2 + (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2)) =
        -(γ ^ 2 * (a - b) ^ 2 + β * γ * (a ^ 2 + b ^ 2)) / (2 * lam) +
          (-(θ - μ) ^ 2 / (2 * (v : ℝ))) := by
      rw [hv]; dsimp only [μ, lam, γ]; field_simp [hΛ.ne', hlam.ne']; ring
    rw [gaussianPriorPDF_def, gaussianPriorI_def, gaussianPDFReal, hpre,
      show √(β / lam) * (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-β * θ ^ 2 / 2) * p θ *
          Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2)) =
        √(β / lam) * (Real.exp (-β * θ ^ 2 / 2) *
          Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2))) *
          ((√(2 * Real.pi * (v : ℝ)))⁻¹ * p θ) by ring, ← Real.exp_add, hexp, Real.exp_add]; ring
  have hp_meas : Measurable p := by
    rw [show p = fun θ ↦ c₄ * (θ - μ) ^ 4 + c₃ * (θ - μ) ^ 3 + c₂ * (θ - μ) ^ 2 +
        c₁ * (θ - μ) + c₀ from funext hp]; fun_prop
  have habs4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 :=
    fun x ↦ by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hint_id4 : Integrable (fun θ : ℝ ↦ θ ^ 4) (gaussianReal μ v) := by
    simpa [habs4] using (memLp_id_gaussianReal' (μ := μ) (v := v) 4 (by simp)).integrable_norm_rpow
      (by norm_num) (by simp)
  obtain ⟨C, hC⟩ := hbd
  have hint_law : Integrable p (gaussianReal μ v) :=
    (((integrable_const (1 : ℝ)).add hint_id4).const_mul (max C 0)).mono'
      hp_meas.aestronglyMeasurable (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs]; exact (hC θ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)))
  have hint_smul : Integrable (fun θ : ℝ ↦ gaussianPDFReal μ v θ * p θ) := by
    have hwd := hint_law; rw [gaussianReal_of_var_ne_zero _ hv_ne,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hwd
    simpa [smul_eq_mul, toReal_gaussianPDF] using hwd
  refine ⟨heq ▸ hint_smul.const_mul _, ?_⟩
  rw [heq, integral_const_mul,
    show (∫ θ : ℝ, gaussianPDFReal μ v θ * p θ) = ∫ θ : ℝ, p θ ∂gaussianReal μ v by
      rw [integral_gaussianReal_eq_integral_smul hv_ne]; simp [smul_eq_mul]]
  have hm4c : MemLp (fun θ : ℝ ↦ θ - μ) 4 (gaussianReal μ v) :=
    (memLp_id_gaussianReal' (μ := μ) (v := v) 4 (by simp)).sub (memLp_const μ)
  have hm2c : MemLp (fun θ : ℝ ↦ θ - μ) 2 (gaussianReal μ v) := hm4c.mono_exponent (by norm_num)
  have hi4_raw : Integrable (fun θ : ℝ ↦ (θ - μ) ^ 4) (gaussianReal μ v) := by
    simpa [habs4] using hm4c.integrable_norm_rpow (by norm_num) (by simp)
  have hi4 : Integrable (fun θ ↦ c₄ * (θ - μ) ^ 4) (gaussianReal μ v) := hi4_raw.const_mul _
  have hi3 : Integrable (fun θ ↦ c₃ * (θ - μ) ^ 3) (gaussianReal μ v) :=
    (((integrable_const (1 : ℝ)).add hi4_raw).mono' (by fun_prop) (ae_of_all _ fun θ ↦ by
      rw [Real.norm_eq_abs, abs_pow]; change |θ - μ| ^ 3 ≤ 1 + (θ - μ) ^ 4
      by_cases h1 : |θ - μ| ≤ 1
      · linarith [pow_le_one₀ (abs_nonneg (θ - μ)) h1 (n := 3), pow_nonneg (sq_nonneg (θ - μ)) 2]
      · linarith [pow_le_pow_right₀ (not_le.mp h1).le (show 3 ≤ 4 by decide),
          habs4 (θ - μ)])).const_mul _
  have hi2 : Integrable (fun θ ↦ c₂ * (θ - μ) ^ 2) (gaussianReal μ v) := by
    simpa [pow_two] using hm2c.integrable_sq.const_mul _
  have hi1 : Integrable (fun θ ↦ c₁ * (θ - μ)) (gaussianReal μ v) :=
    (hm2c.integrable (by norm_num)).const_mul _
  have hm3 : (∫ θ, (θ - μ) ^ 3 ∂gaussianReal μ v) = 0 := by
    simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal] using
      centralMoment_id_two_mul_add_one_gaussianReal μ v 1
  have hm2 : (∫ θ, (θ - μ) ^ 2 ∂gaussianReal μ v) = (v : ℝ) := by
    simpa using integral_sub_pow_two_mul_gaussianReal μ v 1
  have hm1 : (∫ θ, (θ - μ) ∂gaussianReal μ v) = 0 := by
    simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      mul_zero, zero_add, pow_one] using centralMoment_id_two_mul_add_one_gaussianReal μ v 0
  have hs1 : Integrable (fun θ ↦ c₄ * (θ - μ) ^ 4 + c₃ * (θ - μ) ^ 3) (gaussianReal μ v) :=
    hi4.add hi3
  have hs2 : Integrable (fun θ ↦ c₄ * (θ - μ) ^ 4 + c₃ * (θ - μ) ^ 3 + c₂ * (θ - μ) ^ 2)
      (gaussianReal μ v) := hs1.add hi2
  have hs3 : Integrable (fun θ ↦ c₄ * (θ - μ) ^ 4 + c₃ * (θ - μ) ^ 3 + c₂ * (θ - μ) ^ 2 +
      c₁ * (θ - μ)) (gaussianReal μ v) := hs2.add hi1
  rw [show p = fun θ ↦ c₄ * (θ - μ) ^ 4 + c₃ * (θ - μ) ^ 3 + c₂ * (θ - μ) ^ 2 + c₁ * (θ - μ) + c₀
      from funext hp, integral_add hs3 (integrable_const _), integral_add hs2 hi1,
    integral_add hs1 hi2, integral_add hi4 hi3, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sub_pow_four_gaussianReal, hm3, hm2, hm1,
    integral_const, MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul, hv]; ring

private lemma gaussianPrior1D_Ja_aux {β a b Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) :
    Integrable (fun θ : ℝ ↦ gaussianPriorPDF β θ * (θ - a) ^ 2 *
        Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2))) ∧
      prior1DJa (gaussianPriorPDF β) a b Λ = gaussianPriorJa β a b Λ := by
  let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β; let μ := γ * (a + b) / lam
  have hlam : 0 < lam := by positivity
  have hev := gaussianPrior1D_poly_eval (a := a) (b := b) hβ hΛ (fun θ ↦ (θ - a) ^ 2)
    0 0 1 (2 * (μ - a)) ((μ - a) ^ 2)
    ⟨2 * (1 + a ^ 2), fun θ ↦ (abs_of_nonneg (sq_nonneg (θ - a))).symm ▸ sq_sub_le_poly4 a θ⟩
    fun _ ↦ by dsimp only [μ, lam, γ]; ring
  refine ⟨hev.1, ?_⟩; rw [prior1DJa_def, hev.2, gaussianPriorJa_def]
  dsimp only [μ, lam, γ]; congr 1; field_simp [hlam.ne']; ring

private lemma gaussianPrior1D_K_aux {β a b Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) :
    Integrable (fun θ : ℝ ↦ gaussianPriorPDF β θ * (θ - a) ^ 2 * (θ - b) ^ 2 *
        Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2))) ∧
      prior1DK (gaussianPriorPDF β) a b Λ = gaussianPriorK β a b Λ := by
  let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β; let μ := γ * (a + b) / lam
  have hlam : 0 < lam := by positivity
  have heq : (fun θ : ℝ ↦ gaussianPriorPDF β θ * (θ - a) ^ 2 * (θ - b) ^ 2 *
      Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2))) =
      fun θ ↦ gaussianPriorPDF β θ * ((θ - a) ^ 2 * (θ - b) ^ 2) *
        Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2)) := funext fun _ ↦ by ring
  have hev := gaussianPrior1D_poly_eval (a := a) (b := b) hβ hΛ (fun θ ↦ (θ - a) ^ 2 * (θ - b) ^ 2)
    1 (2 * ((μ - a) + (μ - b))) ((μ - a) ^ 2 + (μ - b) ^ 2 + 4 * (μ - a) * (μ - b))
    (2 * (μ - a) * (μ - b) * ((μ - a) + (μ - b))) ((μ - a) ^ 2 * (μ - b) ^ 2)
    ⟨16 * (1 + a ^ 4 + b ^ 4), fun θ ↦ (abs_of_nonneg (mul_nonneg (sq_nonneg (θ - a))
      (sq_nonneg (θ - b)))).symm ▸ biquad_sub_le_poly4 a b θ⟩
    fun _ ↦ by dsimp only [μ, lam, γ]; ring
  refine ⟨heq ▸ hev.1, ?_⟩
  rw [prior1DK_def, heq, hev.2, gaussianPriorK_def, gaussianPriorJa_def, gaussianPriorJb_def]
  have hIne : gaussianPriorI β a b Λ ≠ 0 := (gaussianPriorI_pos hβ a b hΛ).ne'
  dsimp only [μ, lam, γ]; field_simp [hIne, hlam.ne', hΛ.ne']; ring

/-- Integrability of the 1D Gaussian prior overlap integrand for `β > 0` and `Λ > 0`. -/
theorem integrable_gaussianPriorPDF_I {β a b Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) :
    Integrable fun θ : ℝ ↦
      gaussianPriorPDF β θ * Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2)) := by
  simpa using (gaussianPrior1D_poly_eval (a := a) (b := b) hβ hΛ (fun _ ↦ 1) 0 0 0 0 1
    ⟨1, fun θ ↦ by rw [abs_one]; nlinarith [pow_nonneg (sq_nonneg θ) 2]⟩ (fun _ ↦ by ring)).1

/-- Integrability of the left-weighted 1D Gaussian prior integrand for `β > 0` and `Λ > 0`. -/
theorem integrable_gaussianPriorPDF_Ja {β a b Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) :
    Integrable fun θ : ℝ ↦ gaussianPriorPDF β θ * (θ - a) ^ 2 *
      Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2)) :=
  (gaussianPrior1D_Ja_aux hβ hΛ).1

/-- Integrability of the right-weighted 1D Gaussian prior integrand for `β > 0` and `Λ > 0`. -/
theorem integrable_gaussianPriorPDF_Jb {β a b Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) :
    Integrable fun θ : ℝ ↦ gaussianPriorPDF β θ * (θ - b) ^ 2 *
      Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2)) := by
  simpa [add_comm] using integrable_gaussianPriorPDF_Ja (a := b) (b := a) hβ hΛ

/-- Integrability of the second-moment 1D Gaussian prior integrand for `β > 0` and `Λ > 0`. -/
theorem integrable_gaussianPriorPDF_K {β a b Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) :
    Integrable fun θ : ℝ ↦ gaussianPriorPDF β θ * (θ - a) ^ 2 * (θ - b) ^ 2 *
      Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2)) :=
  (gaussianPrior1D_K_aux hβ hΛ).1

/-- Exact 1D Gaussian prior overlap $I_{ab;i}$ (`eq:guassianbeta`). -/
theorem prior1DI_gaussianPriorPDF {β a b Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) :
    prior1DI (gaussianPriorPDF β) a b Λ = gaussianPriorI β a b Λ := by
  simpa [prior1DI_def] using (gaussianPrior1D_poly_eval (a := a) (b := b) hβ hΛ (fun _ ↦ 1)
    0 0 0 0 1 ⟨1, fun θ ↦ by rw [abs_one]; nlinarith [pow_nonneg (sq_nonneg θ) 2]⟩
    (fun _ ↦ by ring)).2

/-- Exact 1D Gaussian prior integral $J_{ab;ai}$ (`eq:guassianbeta`). -/
theorem prior1DJa_gaussianPriorPDF {β a b Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) :
    prior1DJa (gaussianPriorPDF β) a b Λ = gaussianPriorJa β a b Λ :=
  (gaussianPrior1D_Ja_aux hβ hΛ).2

/-- Exact 1D Gaussian prior integral $J_{ab;bi}$ (`eq:guassianbeta`). -/
theorem prior1DJb_gaussianPriorPDF {β a b Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) :
    prior1DJb (gaussianPriorPDF β) a b Λ = gaussianPriorJb β a b Λ := by
  rw [show prior1DJb (gaussianPriorPDF β) a b Λ = prior1DJa (gaussianPriorPDF β) b a Λ by
      simp only [prior1DJb_def, prior1DJa_def, add_comm],
    prior1DJa_gaussianPriorPDF hβ hΛ, gaussianPriorJa_def, gaussianPriorJb_def,
    show gaussianPriorI β b a Λ = gaussianPriorI β a b Λ by
      simp only [gaussianPriorI_def, sub_sq]; ring_nf]
  ring

/-- Exact 1D Gaussian prior integral $K_{ab;i}$ (`eq:guassianbeta`). -/
theorem prior1DK_gaussianPriorPDF {β a b Λ : ℝ} (hβ : 0 < β) (hΛ : 0 < Λ) :
    prior1DK (gaussianPriorPDF β) a b Λ = gaussianPriorK β a b Λ :=
  (gaussianPrior1D_K_aux hβ hΛ).2

end GaussianPrior1D

/-! ### 2. Exact 1D Uniform Prior Integrals -/

section UniformPrior1D

/-- Midpoint $\bar{\theta} = (a + b) / 2$ for 1D uniform prior integrals (`eq:uniformthetamax`). -/
def uniformPriorThetaBar (a b : ℝ) : ℝ := (a + b) / 2

/-- Definitional unfolding of `uniformPriorThetaBar`. -/
theorem uniformPriorThetaBar_def (a b : ℝ) : uniformPriorThetaBar a b = (a + b) / 2 := rfl

/-- Half-difference $\Delta\theta = (a - b) / 2$ for 1D uniform prior integrals
(`eq:uniformthetamax`). -/
def uniformPriorDeltaTheta (a b : ℝ) : ℝ := (a - b) / 2

/-- Definitional unfolding of `uniformPriorDeltaTheta`. -/
theorem uniformPriorDeltaTheta_def (a b : ℝ) : uniformPriorDeltaTheta a b = (a - b) / 2 := rfl

/-- Upper shifted endpoint $\theta_+ = \theta_{\max} - \bar{\theta}$ (`eq:uniformthetamax`). -/
def uniformPriorThetaPlus (tmax a b : ℝ) : ℝ := tmax - uniformPriorThetaBar a b

/-- Definitional unfolding of `uniformPriorThetaPlus`. -/
theorem uniformPriorThetaPlus_def (tmax a b : ℝ) :
    uniformPriorThetaPlus tmax a b = tmax - uniformPriorThetaBar a b := rfl

/-- Lower shifted endpoint $\theta_- = -\theta_{\max} - \bar{\theta}$ (`eq:uniformthetamax`). -/
def uniformPriorThetaMinus (tmax a b : ℝ) : ℝ := -tmax - uniformPriorThetaBar a b

/-- Definitional unfolding of `uniformPriorThetaMinus`. -/
theorem uniformPriorThetaMinus_def (tmax a b : ℝ) :
    uniformPriorThetaMinus tmax a b = -tmax - uniformPriorThetaBar a b := rfl

/-- Uniform prior prefactor $p = (2 \theta_{\max})^{-1} e^{-\gamma \Delta\theta^2}$
(`eq:uniformthetamax`). -/
def uniformPriorP (tmax a b Λ : ℝ) : ℝ :=
  (2 * tmax)⁻¹ * Real.exp (-(Λ⁻¹ ^ 2) * (uniformPriorDeltaTheta a b) ^ 2)

/-- Definitional unfolding of `uniformPriorP`. -/
theorem uniformPriorP_def (tmax a b Λ : ℝ) :
    uniformPriorP tmax a b Λ =
      (2 * tmax)⁻¹ * Real.exp (-(Λ⁻¹ ^ 2) * (uniformPriorDeltaTheta a b) ^ 2) := rfl

/-- Uniform prior error-function factor $q$ (repaired $\sqrt{\pi / \gamma}$). -/
def uniformPriorQ (tmax a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2
  (1 / 2) * √(Real.pi / γ) * (TauCeti.Real.erf (√γ * uniformPriorThetaPlus tmax a b) -
    TauCeti.Real.erf (√γ * uniformPriorThetaMinus tmax a b))

/-- Definitional unfolding of `uniformPriorQ`. -/
theorem uniformPriorQ_def (tmax a b Λ : ℝ) :
    uniformPriorQ tmax a b Λ =
      let γ := Λ⁻¹ ^ 2
      (1 / 2) * √(Real.pi / γ) * (TauCeti.Real.erf (√γ * uniformPriorThetaPlus tmax a b) -
        TauCeti.Real.erf (√γ * uniformPriorThetaMinus tmax a b)) := rfl

/-- Boundary Gaussian factor $r = \theta_+ e^{-\gamma \theta_+^2} - \theta_- e^{-\gamma \theta_-^2}$
(`eq:uniformthetamax`). -/
def uniformPriorR (tmax a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let thp := uniformPriorThetaPlus tmax a b
  let thm := uniformPriorThetaMinus tmax a b
  thp * Real.exp (-γ * thp ^ 2) - thm * Real.exp (-γ * thm ^ 2)

/-- Definitional unfolding of `uniformPriorR`. -/
theorem uniformPriorR_def (tmax a b Λ : ℝ) :
    uniformPriorR tmax a b Λ =
      let γ := Λ⁻¹ ^ 2; let thp := uniformPriorThetaPlus tmax a b
      let thm := uniformPriorThetaMinus tmax a b
      thp * Real.exp (-γ * thp ^ 2) - thm * Real.exp (-γ * thm ^ 2) := rfl

/-- Closed-form 1D uniform prior overlap $I_{ab;i} = p q$ (`eq:uniformthetamax`). -/
def uniformPriorI (tmax a b Λ : ℝ) : ℝ := uniformPriorP tmax a b Λ * uniformPriorQ tmax a b Λ

/-- Definitional unfolding of `uniformPriorI`. -/
theorem uniformPriorI_def (tmax a b Λ : ℝ) :
    uniformPriorI tmax a b Λ = uniformPriorP tmax a b Λ * uniformPriorQ tmax a b Λ := rfl

/-- Strict positivity of `uniformPriorI` for `tmax > 0` and `Λ > 0`. -/
theorem uniformPriorI_pos {tmax : ℝ} (ht : 0 < tmax) (a b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < uniformPriorI tmax a b Λ := by
  have hγ : 0 < Λ⁻¹ ^ 2 := by positivity
  have hp : 0 < uniformPriorP tmax a b Λ := by
    rw [uniformPriorP_def]; exact mul_pos (by positivity) (Real.exp_pos _)
  have hlt : uniformPriorThetaMinus tmax a b < uniformPriorThetaPlus tmax a b := by
    simp only [uniformPriorThetaMinus_def, uniformPriorThetaPlus_def]; linarith
  have hq : 0 < uniformPriorQ tmax a b Λ := by
    rw [uniformPriorQ_def]
    exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos Real.pi_pos hγ)))
      (sub_pos.mpr (TauCeti.Real.strictMono_erf (mul_lt_mul_of_pos_left hlt
        (Real.sqrt_pos.mpr hγ))))
  rw [uniformPriorI_def]; exact mul_pos hp hq

/-- Closed-form 1D uniform prior integral $J_{ab;ai}$ (`eq:uniformthetamax`, repaired
`+ Δθ^2`). -/
def uniformPriorJa (tmax a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let dth := uniformPriorDeltaTheta a b
  let thp := uniformPriorThetaPlus tmax a b; let thm := uniformPriorThetaMinus tmax a b
  let p := uniformPriorP tmax a b Λ
  (1 / (2 * γ) + dth ^ 2) * uniformPriorI tmax a b Λ -
    (1 / (2 * γ)) * p * uniformPriorR tmax a b Λ +
    p * Real.exp (-γ * thp ^ 2) * dth / γ - p * Real.exp (-γ * thm ^ 2) * dth / γ

/-- Definitional unfolding of `uniformPriorJa`. -/
theorem uniformPriorJa_def (tmax a b Λ : ℝ) :
    uniformPriorJa tmax a b Λ =
      let γ := Λ⁻¹ ^ 2; let dth := uniformPriorDeltaTheta a b
      let thp := uniformPriorThetaPlus tmax a b; let thm := uniformPriorThetaMinus tmax a b
      let p := uniformPriorP tmax a b Λ
      (1 / (2 * γ) + dth ^ 2) * uniformPriorI tmax a b Λ -
        (1 / (2 * γ)) * p * uniformPriorR tmax a b Λ +
        p * Real.exp (-γ * thp ^ 2) * dth / γ - p * Real.exp (-γ * thm ^ 2) * dth / γ := rfl

/-- Closed-form 1D uniform prior integral $J_{ab;bi}$ (`eq:uniformthetamax`, repaired
`+ Δθ^2`). -/
def uniformPriorJb (tmax a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let dth := uniformPriorDeltaTheta a b
  let thp := uniformPriorThetaPlus tmax a b; let thm := uniformPriorThetaMinus tmax a b
  let p := uniformPriorP tmax a b Λ
  (1 / (2 * γ) + dth ^ 2) * uniformPriorI tmax a b Λ -
    (1 / (2 * γ)) * p * uniformPriorR tmax a b Λ -
    p * Real.exp (-γ * thp ^ 2) * dth / γ + p * Real.exp (-γ * thm ^ 2) * dth / γ

/-- Definitional unfolding of `uniformPriorJb`. -/
theorem uniformPriorJb_def (tmax a b Λ : ℝ) :
    uniformPriorJb tmax a b Λ =
      let γ := Λ⁻¹ ^ 2; let dth := uniformPriorDeltaTheta a b
      let thp := uniformPriorThetaPlus tmax a b; let thm := uniformPriorThetaMinus tmax a b
      let p := uniformPriorP tmax a b Λ
      (1 / (2 * γ) + dth ^ 2) * uniformPriorI tmax a b Λ -
        (1 / (2 * γ)) * p * uniformPriorR tmax a b Λ -
        p * Real.exp (-γ * thp ^ 2) * dth / γ + p * Real.exp (-γ * thm ^ 2) * dth / γ := rfl

/-- Closed-form 1D uniform prior integral $K_{ab;i}$ (`eq:uniformthetamax`). -/
def uniformPriorK (tmax a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let dth := uniformPriorDeltaTheta a b
  let thp := uniformPriorThetaPlus tmax a b; let thm := uniformPriorThetaMinus tmax a b
  let p := uniformPriorP tmax a b Λ
  (1 / 2) * (uniformPriorJa tmax a b Λ + uniformPriorJb tmax a b Λ) * (1 / (2 * γ) + dth ^ 2) +
    uniformPriorI tmax a b Λ * (1 / (2 * γ ^ 2) - 2 * dth ^ 2 / γ) - p * Real.exp (-γ * thp ^ 2) *
    thp * (1 / (2 * γ ^ 2) - 3 * dth ^ 2 / (2 * γ) + thp ^ 2 / (2 * γ)) +
    p * Real.exp (-γ * thm ^ 2) * thm *
      (1 / (2 * γ ^ 2) - 3 * dth ^ 2 / (2 * γ) + thm ^ 2 / (2 * γ))

/-- Definitional unfolding of `uniformPriorK`. -/
theorem uniformPriorK_def (tmax a b Λ : ℝ) :
    uniformPriorK tmax a b Λ =
      let γ := Λ⁻¹ ^ 2; let dth := uniformPriorDeltaTheta a b
      let thp := uniformPriorThetaPlus tmax a b; let thm := uniformPriorThetaMinus tmax a b
      let p := uniformPriorP tmax a b Λ
      (1 / 2) * (uniformPriorJa tmax a b Λ + uniformPriorJb tmax a b Λ) * (1 / (2 * γ) + dth ^ 2) +
        uniformPriorI tmax a b Λ * (1 / (2 * γ ^ 2) - 2 * dth ^ 2 / γ) -
        p * Real.exp (-γ * thp ^ 2) * thp *
          (1 / (2 * γ ^ 2) - 3 * dth ^ 2 / (2 * γ) + thp ^ 2 / (2 * γ)) +
        p * Real.exp (-γ * thm ^ 2) * thm *
          (1 / (2 * γ ^ 2) - 3 * dth ^ 2 / (2 * γ) + thm ^ 2 / (2 * γ)) := rfl

/-- Integrability of `uniformPriorPDF tmax * Φ` for any continuous function `Φ : ℝ → ℝ`. -/
theorem integrable_uniformPriorPDF_mul_continuous {tmax : ℝ} (Φ : ℝ → ℝ) (hΦ : Continuous Φ) :
    Integrable fun θ : ℝ ↦ uniformPriorPDF tmax θ * Φ θ := by
  have heq : (fun θ : ℝ ↦ uniformPriorPDF tmax θ * Φ θ) =
      Set.indicator (Set.Ioo (-tmax) tmax) (fun θ ↦ (2 * tmax)⁻¹ * Φ θ) :=
    funext fun θ ↦ by
      simp only [uniformPriorPDF_eq_indicator, Set.indicator_apply]; split_ifs <;> simp
  rw [heq, integrable_indicator_iff measurableSet_Ioo]
  exact ((continuous_const.mul hΦ).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Set.Ioo_subset_Icc_self

private lemma uniformPrior_integrand_reduce {tmax : ℝ} (ht : 0 < tmax) (a b Λ : ℝ) (Φ : ℝ → ℝ) :
    (∫ θ : ℝ, uniformPriorPDF tmax θ * Φ (θ - uniformPriorThetaBar a b) *
        Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2))) =
      uniformPriorP tmax a b Λ *
        ∫ z in (uniformPriorThetaMinus tmax a b)..(uniformPriorThetaPlus tmax a b),
          Φ z * Real.exp (-(Λ⁻¹ ^ 2) * z ^ 2) := by
  let thbar := uniformPriorThetaBar a b; let γ := Λ⁻¹ ^ 2
  have hfn : (fun θ : ℝ ↦ uniformPriorPDF tmax θ * Φ (θ - thbar) *
        Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2))) =
      Set.indicator (Set.Ioo (-tmax) tmax) (fun θ ↦
        uniformPriorP tmax a b Λ * (Φ (θ - thbar) * Real.exp (-γ * (θ - thbar) ^ 2))) := by
    ext θ; rw [uniformPriorPDF_eq_indicator, Set.indicator_apply, Set.indicator_apply]
    split_ifs
    · rw [uniformPriorP_def, show -((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2) =
        -γ * (uniformPriorDeltaTheta a b) ^ 2 + (-γ * (θ - thbar) ^ 2) by
          dsimp only [γ, thbar, uniformPriorThetaBar_def, uniformPriorDeltaTheta_def]; ring,
        Real.exp_add]; ring
    · ring
  rw [hfn, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
  congr 1; have hsub := intervalIntegral.integral_comp_sub_right
    (fun z : ℝ ↦ Φ z * Real.exp (-γ * z ^ 2)) thbar (a := -tmax) (b := tmax)
  simpa [uniformPriorThetaMinus_def, uniformPriorThetaPlus_def, thbar, γ, sub_eq_add_neg] using
    hsub

private lemma intervalIntegral_exp_neg_mul_sq {γ : ℝ} (hγ : 0 < γ) (A B : ℝ) :
    ∫ z in A..B, Real.exp (-γ * z ^ 2) =
      (1 / 2) * √(Real.pi / γ) * (TauCeti.Real.erf (√γ * B) - TauCeti.Real.erf (√γ * A)) := by
  have hcomp : ∫ z in A..B, Real.exp (-γ * z ^ 2) =
      (√γ)⁻¹ * ∫ u in (√γ * A)..(√γ * B), Real.exp (-u ^ 2) := by
    rw [show ∫ z in A..B, Real.exp (-γ * z ^ 2) = ∫ x in A..B, Real.exp (-(√γ * x) ^ 2) from
        intervalIntegral.integral_congr fun z _ ↦ by rw [mul_pow, Real.sq_sqrt hγ.le]; ring_nf,
      intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-u ^ 2))
        (Real.sqrt_pos.mpr hγ).ne' (a := A) (b := B), smul_eq_mul]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).intervalIntegrable 0 (√γ * A))
    ((continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).intervalIntegrable
      (√γ * A) (√γ * B))
  dsimp only [Function.comp_def] at hsplit
  have hsπ : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hE : ∀ x : ℝ, ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2) = (√Real.pi / 2) * TauCeti.Real.erf x :=
    fun x ↦ by rw [TauCeti.Real.erf_def]; field_simp [hsπ]
  rw [hcomp, show ∫ u in (√γ * A)..(√γ * B), Real.exp (-u ^ 2) =
      (√Real.pi / 2) * (TauCeti.Real.erf (√γ * B) - TauCeti.Real.erf (√γ * A)) by
    linarith [hE (√γ * A), hE (√γ * B)], Real.sqrt_div Real.pi_pos.le γ]; ring

private lemma intervalIntegral_ftc_sub_exp {γ A B c : ℝ} (f F : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ z ∈ Set.uIcc A B, HasDerivAt F (f z - c * Real.exp (-γ * z ^ 2)) z) :
    ∫ z in A..B, f z = c * (∫ z in A..B, Real.exp (-γ * z ^ 2)) + (F B - F A) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hf.sub (by fun_prop)).intervalIntegrable A B)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable A B)
    (Continuous.intervalIntegrable (by fun_prop) A B),
    intervalIntegral.integral_const_mul] at hftc; linarith

private lemma intervalIntegral_z_mul_exp_neg_mul_sq {γ : ℝ} (hγ : 0 < γ) (A B : ℝ) :
    ∫ z in A..B, z * Real.exp (-γ * z ^ 2) =
      (Real.exp (-γ * A ^ 2) - Real.exp (-γ * B ^ 2)) / (2 * γ) := by
  have hd : ∀ z ∈ Set.uIcc A B, HasDerivAt (fun z : ℝ ↦ -(2 * γ)⁻¹ * Real.exp (-γ * z ^ 2))
      (z * Real.exp (-γ * z ^ 2)) z := fun z _ ↦
    ((((hasDerivAt_pow 2 z).const_mul (-γ)).exp).const_mul (-(2 * γ)⁻¹)).congr_deriv
      (by field_simp [hγ.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) A B)]; field_simp [hγ.ne']; ring

private lemma intervalIntegral_z_sq_mul_exp_neg_mul_sq {γ : ℝ} (hγ : 0 < γ) (A B : ℝ) :
    ∫ z in A..B, z ^ 2 * Real.exp (-γ * z ^ 2) =
      (1 / (2 * γ)) * (∫ z in A..B, Real.exp (-γ * z ^ 2)) -
        (B * Real.exp (-γ * B ^ 2) - A * Real.exp (-γ * A ^ 2)) / (2 * γ) := by
  have heq := intervalIntegral_ftc_sub_exp (γ := γ) (A := A) (B := B) (c := 1 / (2 * γ))
    (fun z ↦ z ^ 2 * Real.exp (-γ * z ^ 2)) (fun z ↦ -(z / (2 * γ)) * Real.exp (-γ * z ^ 2))
    (by fun_prop) fun z _ ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ -(z / (2 * γ))) (-(1 / (2 * γ))) z :=
        ((hasDerivAt_id z).div_const (2 * γ)).fun_neg
      have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-γ * z ^ 2))
          ((-2 * γ * z) * Real.exp (-γ * z ^ 2)) z :=
        (((hasDerivAt_pow 2 z).const_mul (-γ)).exp).congr_deriv (by ring)
      exact (hlin.mul hexp).congr_deriv (by field_simp [hγ.ne']; ring)
  rw [heq]; ring

private lemma intervalIntegral_z_pow4_mul_exp_neg_mul_sq {γ : ℝ} (hγ : 0 < γ) (A B : ℝ) :
    ∫ z in A..B, z ^ 4 * Real.exp (-γ * z ^ 2) =
      (3 / (4 * γ ^ 2)) * (∫ z in A..B, Real.exp (-γ * z ^ 2)) -
        (B ^ 3 / (2 * γ) + 3 * B / (4 * γ ^ 2)) * Real.exp (-γ * B ^ 2) +
        (A ^ 3 / (2 * γ) + 3 * A / (4 * γ ^ 2)) * Real.exp (-γ * A ^ 2) := by
  have heq := intervalIntegral_ftc_sub_exp (γ := γ) (A := A) (B := B) (c := 3 / (4 * γ ^ 2))
    (fun z ↦ z ^ 4 * Real.exp (-γ * z ^ 2))
    (fun z ↦ -(z ^ 3 / (2 * γ) + 3 * z / (4 * γ ^ 2)) * Real.exp (-γ * z ^ 2)) (by fun_prop)
    fun z _ ↦ by
      have hpoly : HasDerivAt (fun z : ℝ ↦ -(z ^ 3 / (2 * γ) + 3 * z / (4 * γ ^ 2)))
          (-(3 * z ^ 2 / (2 * γ) + 3 / (4 * γ ^ 2))) z :=
        ((((hasDerivAt_pow 3 z).div_const (2 * γ)).fun_add
          (((hasDerivAt_id z).const_mul 3).div_const (4 * γ ^ 2))).fun_neg).congr_deriv (by ring)
      have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-γ * z ^ 2))
          ((-2 * γ * z) * Real.exp (-γ * z ^ 2)) z :=
        (((hasDerivAt_pow 2 z).const_mul (-γ)).exp).congr_deriv (by ring)
      exact (hpoly.mul hexp).congr_deriv (by field_simp [hγ.ne']; ring)
  rw [heq]; ring

private lemma intervalIntegral_poly4_exp (γ A B c₄ c₂ c₁ c₀ : ℝ) :
    (∫ z in A..B, (c₄ * z ^ 4 + c₂ * z ^ 2 + c₁ * z + c₀) * Real.exp (-γ * z ^ 2)) =
      c₄ * (∫ z in A..B, z ^ 4 * Real.exp (-γ * z ^ 2)) +
      c₂ * (∫ z in A..B, z ^ 2 * Real.exp (-γ * z ^ 2)) +
      c₁ * (∫ z in A..B, z * Real.exp (-γ * z ^ 2)) +
      c₀ * (∫ z in A..B, Real.exp (-γ * z ^ 2)) := by
  have hi : ∀ k : ℕ, ∀ c : ℝ, IntervalIntegrable (fun z ↦ c * (z ^ k * Real.exp (-γ * z ^ 2)))
      volume A B := fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) A B
  rw [show (fun z : ℝ ↦ (c₄ * z ^ 4 + c₂ * z ^ 2 + c₁ * z + c₀) * Real.exp (-γ * z ^ 2)) =
      fun z ↦ ((c₄ * (z ^ 4 * Real.exp (-γ * z ^ 2)) + c₂ * (z ^ 2 * Real.exp (-γ * z ^ 2))) +
        c₁ * (z ^ 1 * Real.exp (-γ * z ^ 2))) + c₀ * (z ^ 0 * Real.exp (-γ * z ^ 2)) from
        funext fun _ ↦ by simp; ring,
    intervalIntegral.integral_add (((hi 4 c₄).add (hi 2 c₂)).add (hi 1 c₁)) (hi 0 c₀),
    intervalIntegral.integral_add ((hi 4 c₄).add (hi 2 c₂)) (hi 1 c₁),
    intervalIntegral.integral_add (hi 4 c₄) (hi 2 c₂)]
  simp [intervalIntegral.integral_const_mul]

/-- Exact 1D uniform prior overlap $I_{ab;i} = p q$ (`eq:uniformthetamax`). -/
theorem prior1DI_uniformPriorPDF {tmax : ℝ} (ht : 0 < tmax) (a b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    prior1DI (uniformPriorPDF tmax) a b Λ = uniformPriorI tmax a b Λ := by
  have hred := uniformPrior_integrand_reduce ht a b Λ (fun _ ↦ 1)
  simp only [mul_one, one_mul] at hred
  rw [prior1DI_def, hred, intervalIntegral_exp_neg_mul_sq (by positivity), uniformPriorI_def,
    uniformPriorQ_def]

/-- Exact 1D uniform prior integral $J_{ab;ai}$ (`eq:uniformthetamax`). -/
theorem prior1DJa_uniformPriorPDF {tmax : ℝ} (ht : 0 < tmax) (a b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    prior1DJa (uniformPriorPDF tmax) a b Λ = uniformPriorJa tmax a b Λ := by
  let dth := uniformPriorDeltaTheta a b; let thp := uniformPriorThetaPlus tmax a b
  let thm := uniformPriorThetaMinus tmax a b; let γ := Λ⁻¹ ^ 2; have hγ : 0 < γ := by positivity
  rw [prior1DJa_def, show (fun θ : ℝ ↦ uniformPriorPDF tmax θ * (θ - a) ^ 2 *
        Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2))) =
      fun θ ↦ uniformPriorPDF tmax θ * ((θ - uniformPriorThetaBar a b) - dth) ^ 2 *
        Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2)) from funext fun θ ↦ by
          dsimp only [dth, uniformPriorDeltaTheta_def, uniformPriorThetaBar_def]; ring_nf,
    uniformPrior_integrand_reduce ht a b Λ (fun z ↦ (z - dth) ^ 2),
    show (∫ z in thm..thp, (z - dth) ^ 2 * Real.exp (-γ * z ^ 2)) =
      ∫ z in thm..thp, (0 * z ^ 4 + 1 * z ^ 2 + (-2 * dth) * z + dth ^ 2) *
        Real.exp (-γ * z ^ 2) from intervalIntegral.integral_congr fun _ _ ↦ by ring,
    intervalIntegral_poly4_exp, intervalIntegral_z_sq_mul_exp_neg_mul_sq hγ,
    intervalIntegral_z_mul_exp_neg_mul_sq hγ, intervalIntegral_exp_neg_mul_sq hγ,
    uniformPriorJa_def, uniformPriorI_def, uniformPriorQ_def, uniformPriorR_def]
  dsimp only [thp, thm, dth, γ]; field_simp [hγ.ne']; ring

/-- Exact 1D uniform prior integral $J_{ab;bi}$ (`eq:uniformthetamax`). -/
theorem prior1DJb_uniformPriorPDF {tmax : ℝ} (ht : 0 < tmax) (a b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    prior1DJb (uniformPriorPDF tmax) a b Λ = uniformPriorJb tmax a b Λ := by
  have htb : uniformPriorThetaBar b a = uniformPriorThetaBar a b := by
    simp [uniformPriorThetaBar_def, add_comm]
  have hdt : uniformPriorDeltaTheta b a = -uniformPriorDeltaTheta a b := by
    simp [uniformPriorDeltaTheta_def]; ring
  rw [show prior1DJb (uniformPriorPDF tmax) a b Λ = prior1DJa (uniformPriorPDF tmax) b a Λ by
      simp only [prior1DJb_def, prior1DJa_def, add_comm],
    prior1DJa_uniformPriorPDF ht b a hΛ, uniformPriorJa_def, uniformPriorJb_def]
  simp only [uniformPriorThetaPlus_def, uniformPriorThetaMinus_def, uniformPriorP_def,
    uniformPriorQ_def, uniformPriorR_def, uniformPriorI_def, htb, hdt, neg_sq]; ring

/-- Exact 1D uniform prior integral $K_{ab;i}$ (`eq:uniformthetamax`). -/
theorem prior1DK_uniformPriorPDF {tmax : ℝ} (ht : 0 < tmax) (a b : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    prior1DK (uniformPriorPDF tmax) a b Λ = uniformPriorK tmax a b Λ := by
  let dth := uniformPriorDeltaTheta a b; let thp := uniformPriorThetaPlus tmax a b
  let thm := uniformPriorThetaMinus tmax a b; let γ := Λ⁻¹ ^ 2; have hγ : 0 < γ := by positivity
  rw [prior1DK_def, show (fun θ : ℝ ↦ uniformPriorPDF tmax θ * (θ - a) ^ 2 * (θ - b) ^ 2 *
        Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2))) =
      fun θ ↦ uniformPriorPDF tmax θ * (((θ - uniformPriorThetaBar a b) - dth) ^ 2 *
          ((θ - uniformPriorThetaBar a b) + dth) ^ 2) *
        Real.exp (-((θ - a) ^ 2 + (θ - b) ^ 2) / (2 * Λ ^ 2)) from funext fun θ ↦ by
          dsimp only [dth, uniformPriorDeltaTheta_def, uniformPriorThetaBar_def]; ring_nf,
    uniformPrior_integrand_reduce ht a b Λ (fun z ↦ (z - dth) ^ 2 * (z + dth) ^ 2),
    show (∫ z in thm..thp, (z - dth) ^ 2 * (z + dth) ^ 2 * Real.exp (-γ * z ^ 2)) =
      ∫ z in thm..thp, (1 * z ^ 4 + (-2 * dth ^ 2) * z ^ 2 + 0 * z + dth ^ 4) *
        Real.exp (-γ * z ^ 2) from intervalIntegral.integral_congr fun _ _ ↦ by ring,
    intervalIntegral_poly4_exp, intervalIntegral_z_pow4_mul_exp_neg_mul_sq hγ,
    intervalIntegral_z_sq_mul_exp_neg_mul_sq hγ, intervalIntegral_exp_neg_mul_sq hγ,
    uniformPriorK_def, uniformPriorJa_def, uniformPriorJb_def, uniformPriorI_def, uniformPriorQ_def,
    uniformPriorR_def]
  dsimp only [thp, thm, dth, γ]; field_simp [hγ.ne']; ring

end UniformPrior1D

end Papers.arxiv_2610_29685
