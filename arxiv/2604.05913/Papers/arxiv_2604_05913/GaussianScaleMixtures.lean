module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonas Lahtinen and Alexandra Koulouri,
   "Overview of Bayesian Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic
   Implementation, and Depth Bias Reduction", arXiv:2604.05913 (v1),
   https://arxiv.org/abs/2604.05913v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
public import PaperLib.Statistics.Bayesian.NormalInverseGamma
public import Papers.arxiv_2604_05913.ScaleMixtureBase
public import TauCeti.Probability.Distributions.MultivariateT.Moments

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Conditionally Gaussian Scale Mixtures: GIG, Variance-Gamma, Group Laplace, and Student-$t$

Formalization of the conditionally Gaussian scale-mixture priors and posteriors on
`EuclideanSpace ℝ (Fin d)` from Sections 2.2.1 and 3 of Lahtinen and Koulouri (*Overview of
Bayesian Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic Implementation, and
Depth Bias Reduction*, `arXiv:2604.05913v1`).

## Main declarations

### GIG conditional posterior and Variance-Gamma marginal (`s = 1`)
* `varianceGammaPDF`, `varianceGammaPDF_def`,
  `varianceGammaPDF_of_pos_ne_zero`,
  `varianceGammaPDF_of_not_pos_or_zero`,
  `varianceGammaPDF_nonneg`, `varianceGammaPDF_pos`,
  `multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_one`,
  `integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_one`,
  `gig_prefactor_line332_counterexample`.

### Isotropic Group Laplace prior
* `groupLaplaceNormConst`, `groupLaplaceNormConst_def`,
  `groupLaplaceNormConst_pos`, `groupLaplacePDF`,
  `groupLaplacePDF_def`, `groupLaplacePDF_of_pos`,
  `groupLaplacePDF_of_nonpos`, `groupLaplacePDF_nonneg`,
  `groupLaplacePDF_pos`, `measurable_groupLaplacePDF`,
  `groupLaplacePDF_one_eq_blockLaplacePDF_one`,
  `measurable_gaussianSmulOne`,
  `integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_groupLaplace`,
  `integrable_groupLaplacePDF`,
  `integral_groupLaplacePDF_eq_one`,
  `integral_coord_groupLaplacePDF_eq_zero`,
  `integrable_mul_groupLaplacePDF`,
  `integral_mul_groupLaplacePDF`.

### Isotropic Student-$t$ scale mixture (`s = -1`)
* `integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_neg_one`,
  `multivariateTPDFReal_smul_one_eq_closedForm`,
  `studentT_line456_counterexample`,
  `integral_mul_multivariateTPDFReal_smul_one`.

## Source correspondence

* `imag-ms-template-instr.tex`:
  - Section 2.2.1 (`\label{sub:CG}`, lines 325--460): `s = 1` GIG posterior and Variance-Gamma
    marginal (lines 325--338, 424--428), `\label{eq:SparsityPrior}` Group Laplace marginal
    (lines 429--436), and `s = -1` Student-$t$ marginal (lines 438--460).
  - Section 3 (lines 617--654): Group Laplace covariance (lines 617--622, 650--654) and
    Student-$t$ covariance (lines 639--649).

## Formalization Notes

* Line 332 (`s = 1` GIG conditional density): the normalizing prefactor inverts the ratio
  `a / b = (2 / \beta) / \|\hat{\mathbf{x}}_k\|^2`, writing
  `(\|\hat{\mathbf{x}}_k\|^2 \beta / 2)^{(\alpha - d/2)/2}`; refuted at
  `d = 1, \alpha = 3/2, \beta = 1, x = ![2]`.
* Line 456--458 (`s = -1` Student-$t$ marginal): omits the factor `2` in `(2 \pi \beta)^{d/2}`
  and `1 + \|\mathbf{x}_k\|^2 / (2 \beta)`; refuted at `d = 2, \alpha = 2, \beta = 1, x = 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_05913

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

section VarianceGammaAndGIG

/-- Unnormalized/marginalized Variance-Gamma density obtained by mixing `N(0, γ I_d)` against
`Gamma(α, β⁻¹)` (`generalizedGammaPDFReal α 1 β γ`), valid for `0 < α`, `0 < β`, `x ≠ 0`. -/
def varianceGammaPDF (d : ℕ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < α ∧ 0 < β ∧ x ≠ 0 then
    (2 * Real.pi) ^ (-(d : ℝ) / 2) / (β ^ α * Real.Gamma α) *
      gigNormConst (α - (d : ℝ) / 2) (2 / β) (‖x‖ ^ 2)
  else 0

/-- Unfolding equation for `varianceGammaPDF`. -/
theorem varianceGammaPDF_def (d : ℕ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    varianceGammaPDF d α β x =
      if 0 < α ∧ 0 < β ∧ x ≠ 0 then
        (2 * Real.pi) ^ (-(d : ℝ) / 2) / (β ^ α * Real.Gamma α) *
          gigNormConst (α - (d : ℝ) / 2) (2 / β) (‖x‖ ^ 2)
      else 0 := rfl

/-- Evaluation of `varianceGammaPDF` at positive `α, β` and `x ≠ 0`. -/
theorem varianceGammaPDF_of_pos_ne_zero (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    varianceGammaPDF d α β x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) / (β ^ α * Real.Gamma α) *
        gigNormConst (α - (d : ℝ) / 2) (2 / β) (‖x‖ ^ 2) :=
  ite_eq_left ⟨hα, hβ, hx⟩

/-- Vanishing of `varianceGammaPDF` outside its positive non-origin domain. -/
@[simp, grind =]
theorem varianceGammaPDF_of_not_pos_or_zero (d : ℕ) {α β : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : ¬ (0 < α ∧ 0 < β ∧ x ≠ 0)) :
    varianceGammaPDF d α β x = 0 :=
  ite_eq_right h

/-- Nonnegativity of `varianceGammaPDF`. -/
theorem varianceGammaPDF_nonneg (d : ℕ) (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ varianceGammaPDF d α β x := by
  by_cases h : 0 < α ∧ 0 < β ∧ x ≠ 0
  · rw [varianceGammaPDF_of_pos_ne_zero d h.1 h.2.1 h.2.2]
    have hnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h.2.2)
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos h.1
    have hC : 0 < gigNormConst (α - (d : ℝ) / 2) (2 / β) (‖x‖ ^ 2) :=
      gigNormConst_pos _ (div_pos two_pos h.2.1) hnorm
    exact mul_nonneg (div_nonneg (Real.rpow_pos_of_pos (by positivity) _).le
      (mul_pos (Real.rpow_pos_of_pos h.2.1 α) hG).le) hC.le
  · rw [varianceGammaPDF_of_not_pos_or_zero d h]

/-- Positivity of `varianceGammaPDF` when `0 < α`, `0 < β`, and `x ≠ 0`. -/
theorem varianceGammaPDF_pos (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < varianceGammaPDF d α β x := by
  rw [varianceGammaPDF_of_pos_ne_zero d hα hβ hx]
  have hnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hC : 0 < gigNormConst (α - (d : ℝ) / 2) (2 / β) (‖x‖ ^ 2) :=
    gigNormConst_pos _ (div_pos two_pos hβ) hnorm
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _)
    (mul_pos (Real.rpow_pos_of_pos hβ α) hG)) hC

/-- Exact pointwise factorization of the `s = 1` Gaussian--Gamma scale mixture into the
Variance-Gamma marginal and the GIG conditional posterior density `gigPDFReal`. -/
theorem multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_one {d : ℕ}
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x *
        generalizedGammaPDFReal α 1 β γ =
      varianceGammaPDF d α β x *
        gigPDFReal (α - (d : ℝ) / 2) (2 / β) (‖x‖ ^ 2) γ := by
  have hnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have ha : 0 < 2 / β := div_pos two_pos hβ
  have hC : gigNormConst (α - (d : ℝ) / 2) (2 / β) (‖x‖ ^ 2) ≠ 0 :=
    (gigNormConst_pos _ ha hnorm).ne'
  rw [multivariateGaussianPDFReal_smul_one 0 hγ x, sub_zero,
    generalizedGammaPDFReal_of_pos hα one_ne_zero hβ hγ,
    varianceGammaPDF_of_pos_ne_zero d hα hβ hx,
    gigPDFReal_of_pos (α - (d : ℝ) / 2) ha hnorm hγ]
  simp only [abs_one, mul_one, Real.rpow_one, Fintype.card_fin]
  rw [Real.mul_rpow (by positivity) hγ.le, Real.div_rpow hγ.le hβ.le,
    show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hγ.le]
  have hpowγ : (γ ^ ((d : ℝ) / 2))⁻¹ * γ ^ (α - 1) = γ ^ (α - (d : ℝ) / 2 - 1) := by
    rw [← Real.rpow_neg hγ.le, ← Real.rpow_add hγ]; congr 1; ring
  have hpowβ : β ^ (α - 1) * β = β ^ α := by
    nth_rw 2 [← Real.rpow_one β]; rw [← Real.rpow_add hβ]; congr 1; ring
  have hexp : Real.exp (-‖x‖ ^ 2 / (2 * γ)) * Real.exp (-(γ / β)) =
      Real.exp (-((2 / β) * γ + ‖x‖ ^ 2 / γ) / 2) := by
    rw [← Real.exp_add]; congr 1; field_simp [hβ.ne', hγ.ne']; ring
  have hGne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hβne : β ^ α ≠ 0 := (Real.rpow_pos_of_pos hβ α).ne'
  have hβ1ne : β ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  have h2pi_eq : -((d : ℝ) / 2) = -(d : ℝ) / 2 := by ring
  have hrhs_eq : α - (d : ℝ) / 2 = (2 * α - (d : ℝ)) / 2 := by ring
  have hC_eq : gigNormConst (α - (d : ℝ) / 2) (2 / β) (‖x‖ ^ 2) =
      gigNormConst ((2 * α - (d : ℝ)) / 2) (2 / β) (‖x‖ ^ 2) := by rw [hrhs_eq]
  calc (2 * Real.pi) ^ (-((d : ℝ) / 2)) * (γ ^ ((d : ℝ) / 2))⁻¹ *
        Real.exp (-‖x‖ ^ 2 / (2 * γ)) *
        (1 / (β * Real.Gamma α) * (γ ^ (α - 1) / β ^ (α - 1)) * Real.exp (-(γ / β)))
      = (2 * Real.pi) ^ (-((d : ℝ) / 2)) / ((β ^ (α - 1) * β) * Real.Gamma α) *
          ((γ ^ ((d : ℝ) / 2))⁻¹ * γ ^ (α - 1)) *
          (Real.exp (-‖x‖ ^ 2 / (2 * γ)) * Real.exp (-(γ / β))) := by
        field_simp [hβ.ne', hβ1ne, hGne]
    _ = (2 * Real.pi) ^ (-((d : ℝ) / 2)) / (β ^ α * Real.Gamma α) *
          (γ ^ (α - (d : ℝ) / 2 - 1) * Real.exp (-((2 / β) * γ + ‖x‖ ^ 2 / γ) / 2)) := by
        rw [hpowβ, hpowγ, hexp]; ring
    _ = (2 * Real.pi) ^ (-((d : ℝ) / 2)) / (β ^ α * Real.Gamma α) *
          gigNormConst (α - (d : ℝ) / 2) (2 / β) (‖x‖ ^ 2) *
          (γ ^ (α - (d : ℝ) / 2 - 1) * Real.exp (-((2 / β) * γ + ‖x‖ ^ 2 / γ) / 2) /
            gigNormConst (α - (d : ℝ) / 2) (2 / β) (‖x‖ ^ 2)) := by
        rw [mul_assoc ((2 * Real.pi) ^ (-((d : ℝ) / 2)) / (β ^ α * Real.Gamma α)),
          mul_div_cancel₀ _ hC]
    _ = _ := by
        rw [show -((d : ℝ) / 2) = -(d : ℝ) / 2 by ring,
          show -(2 / β * γ + ‖x‖ ^ 2 / γ) / 2 = -((2 / β) * γ + ‖x‖ ^ 2 / γ) / 2 by ring]

/-- Exact marginalization of the `s = 1` Gaussian--Gamma scale mixture to `varianceGammaPDF`
for `x ≠ 0`. -/
theorem integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_one {d : ℕ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ∫ γ : ℝ, multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x *
        generalizedGammaPDFReal α 1 β γ =
      varianceGammaPDF d α β x := by
  have hnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have ha : 0 < 2 / β := div_pos two_pos hβ
  have hcongr : (fun γ : ℝ ↦
      multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x *
        generalizedGammaPDFReal α 1 β γ) =
      fun γ : ℝ ↦ varianceGammaPDF d α β x *
        gigPDFReal (α - (d : ℝ) / 2) (2 / β) (‖x‖ ^ 2) γ := by
    funext γ
    rcases le_or_gt γ 0 with hγ | hγ
    · rw [generalizedGammaPDFReal_of_nonpos hγ, gigPDFReal_of_nonpos _ _ _ hγ, mul_zero, mul_zero]
    · exact multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_one hα hβ hγ hx
  rw [hcongr, integral_const_mul, integral_gigPDFReal_eq_one _ ha hnorm, mul_one]

/-- Counterexample to line 332's inverted GIG prefactor: at `d = 1`, `α = 3/2`, `β = 1`, and
`x = ![2]`, the true GIG parameters are `q = 1`, `a = 2`, `b = 4`, so `b / a = 2` while
line 332's `‖x‖^2 * β / 2` evaluates to `2` with exponent `q / 2 = 1 / 2`, whereas the
true GIG normalizing factor puts `(a / b) ^ (q / 2) = (2 / 4) ^ (1 / 2) = 1 / √2` in the
numerator, making the inverted-prefactor density integrate to `2 ≠ 1`. -/
theorem gig_prefactor_line332_counterexample :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let q : ℝ := 3 / 2 - (1 : ℝ) / 2
    let a : ℝ := 2 / 1
    let b : ℝ := ‖x‖ ^ 2
    let line332Density : ℝ → ℝ := fun γ ↦
      if 0 < γ then
        (‖x‖ ^ 2 * 1 / 2) ^ (q / 2) / (2 * Real.besselK q (Real.sqrt (a * b))) *
          γ ^ (q - 1) * Real.exp (-(‖x‖ ^ 2 / (2 * γ) + γ / 1))
      else 0
    (‖x‖ ^ 2 = 4) ∧
      (∫ γ : ℝ, line332Density γ = 2) ∧ (2 : ℝ) ≠ 1 := by
  intro x q a b line332Density
  have hnorm : ‖x‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [x]; norm_num
  have hq : q = 1 := by norm_num [q]
  have ha : a = 2 := by norm_num [a]
  have hb : b = 4 := by simpa [b] using hnorm
  have ha_pos : 0 < a := by norm_num [a]
  have hb_pos : 0 < b := by rw [hb]; norm_num
  have hline : ∀ γ : ℝ, line332Density γ = 2 * gigPDFReal q a b γ := by
    intro γ
    rcases le_or_gt γ 0 with hγ | hγ
    · simp [line332Density, not_lt.mpr hγ, hγ]
    · simp only [line332Density, ite_eq_left hγ]
      rw [gigPDFReal_of_pos q ha_pos hb_pos hγ, gigNormConst_def, hnorm, hq, ha, hb]
      have hKne : Real.besselK 1 (Real.sqrt 8) ≠ 0 :=
        (Real.besselK_pos 1 (Real.sqrt_pos.mpr (by norm_num))).ne'
      have hexp : -(4 / (2 * γ) + γ / 1) = -(2 * γ + 4 / γ) / 2 := by ring
      have hpow2 : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
      rw [hexp]
      norm_num only
      rw [hpow2, Real.rpow_zero]
      field_simp [hKne, (Real.sqrt_pos.mpr two_pos).ne']
      rw [Real.sq_sqrt zero_le_two]
  refine ⟨hnorm, ?_, by norm_num⟩
  simp_rw [hline, integral_const_mul, integral_gigPDFReal_eq_one q ha_pos hb_pos, mul_one]

end VarianceGammaAndGIG

section GroupLaplace

/-- Normalizing constant `λ^d / (2^d * π^((d - 1)/2) * Γ((d + 1)/2))` of the $d$-dimensional
isotropic Group Laplace density `∝ exp (-λ ‖x‖)`. -/
def groupLaplaceNormConst (d : ℕ) (lam : ℝ) : ℝ :=
  lam ^ d / (2 ^ d * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2))

/-- Unfolding equation for `groupLaplaceNormConst`. -/
theorem groupLaplaceNormConst_def (d : ℕ) (lam : ℝ) :
    groupLaplaceNormConst d lam =
      lam ^ d / (2 ^ d * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) := rfl

/-- Positivity of `groupLaplaceNormConst d lam` for `0 < lam`. -/
theorem groupLaplaceNormConst_pos (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    0 < groupLaplaceNormConst d lam := by
  rw [groupLaplaceNormConst_def]
  have hG : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Isotropic $d$-dimensional Group Laplace density `groupLaplaceNormConst d lam * exp (-lam * ‖x‖)`
for `0 < lam`, vanishing for `lam ≤ 0`. -/
def groupLaplacePDF (d : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < lam then groupLaplaceNormConst d lam * Real.exp (-lam * ‖x‖) else 0

/-- Unfolding equation for `groupLaplacePDF`. -/
theorem groupLaplacePDF_def (d : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    groupLaplacePDF d lam x =
      if 0 < lam then groupLaplaceNormConst d lam * Real.exp (-lam * ‖x‖) else 0 := rfl

/-- Evaluation of `groupLaplacePDF` for `0 < lam`. -/
theorem groupLaplacePDF_of_pos (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    groupLaplacePDF d lam x = groupLaplaceNormConst d lam * Real.exp (-lam * ‖x‖) :=
  ite_eq_left hlam

/-- Evaluation of `groupLaplacePDF` for `lam ≤ 0`. -/
@[simp, grind =]
theorem groupLaplacePDF_of_nonpos (d : ℕ) {lam : ℝ} (hlam : lam ≤ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    groupLaplacePDF d lam x = 0 :=
  ite_eq_right (not_lt.mpr hlam)

/-- Nonnegativity of `groupLaplacePDF`. -/
theorem groupLaplacePDF_nonneg (d : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ groupLaplacePDF d lam x := by
  by_cases hlam : 0 < lam
  · rw [groupLaplacePDF_of_pos d hlam]
    exact mul_nonneg (groupLaplaceNormConst_pos d hlam).le (Real.exp_pos _).le
  · rw [groupLaplacePDF_of_nonpos d (not_lt.mp hlam)]

/-- Positivity of `groupLaplacePDF` when `0 < lam`. -/
theorem groupLaplacePDF_pos (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < groupLaplacePDF d lam x := by
  rw [groupLaplacePDF_of_pos d hlam]
  exact mul_pos (groupLaplaceNormConst_pos d hlam) (Real.exp_pos _)

/-- Measurability of `groupLaplacePDF d lam`. -/
@[fun_prop]
theorem measurable_groupLaplacePDF (d : ℕ) (lam : ℝ) : Measurable (groupLaplacePDF d lam) := by
  by_cases hlam : 0 < lam
  · rw [show groupLaplacePDF d lam =
        fun x : EuclideanSpace ℝ (Fin d) ↦ groupLaplaceNormConst d lam * Real.exp (-lam * ‖x‖) from
      funext (groupLaplacePDF_of_pos d hlam)]
    fun_prop
  · rw [show groupLaplacePDF d lam = fun _ ↦ 0 from
      funext (groupLaplacePDF_of_nonpos d (not_lt.mp hlam))]
    exact measurable_const

/-- In dimension `d = 1`, `groupLaplacePDF` reduces to `blockLaplacePDF`. -/
theorem groupLaplacePDF_one_eq_blockLaplacePDF_one (lam : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    groupLaplacePDF 1 lam x = blockLaplacePDF 1 lam x := by
  by_cases hlam : 0 < lam
  · rw [groupLaplacePDF_of_pos 1 hlam, blockLaplacePDF_of_pos 1 hlam, groupLaplaceNormConst_def]
    have hnorm : ‖x‖ = |x 0| := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    simp [hnorm]
  · rw [groupLaplacePDF_of_nonpos 1 (not_lt.mp hlam),
      blockLaplacePDF_of_nonpos 1 (not_lt.mp hlam)]

private lemma groupLaplace_zero_gamma_integral (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ γ : ℝ, multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 *
        generalizedGammaPDFReal (((d : ℝ) + 1) / 2) 1 (2 / lam ^ 2) γ =
      groupLaplaceNormConst d lam := by
  have hα : 0 < ((d : ℝ) + 1) / 2 := by positivity
  have hβ : 0 < 2 / lam ^ 2 := by positivity
  have hGα : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  let K : ℝ → ℝ := fun γ ↦
    ((2 * Real.pi) ^ (-(d : ℝ) / 2) /
      ((2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2))) *
      (γ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(lam ^ 2 / 2 * γ)))
  have hcompl : ∀ γ ∉ Ioi (0 : ℝ),
      multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 *
        generalizedGammaPDFReal (((d : ℝ) + 1) / 2) 1 (2 / lam ^ 2) γ = 0 := by
    intro γ hγ
    rw [generalizedGammaPDFReal_of_nonpos (not_lt.mp (by simpa using hγ)), mul_zero]
  have hIoi : ∀ γ ∈ Ioi (0 : ℝ),
      multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 *
        generalizedGammaPDFReal (((d : ℝ) + 1) / 2) 1 (2 / lam ^ 2) γ = K γ := by
    intro γ hγ
    rw [multivariateGaussianPDFReal_smul_one 0 hγ 0,
      generalizedGammaPDFReal_of_pos hα one_ne_zero hβ hγ]
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero, mul_one, abs_one, Real.rpow_one, Fintype.card_fin]
    rw [Real.mul_rpow (by positivity) hγ.le, Real.div_rpow hγ.le hβ.le,
      show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hγ.le]
    have hγpow : (γ ^ ((d : ℝ) / 2))⁻¹ * γ ^ (((d : ℝ) + 1) / 2 - 1) =
        γ ^ ((1 / 2 : ℝ) - 1) := by
      rw [← Real.rpow_neg hγ.le, ← Real.rpow_add hγ]; congr 1; ring
    have hβpow : (2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2 - 1) * (2 / lam ^ 2) =
        (2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2) := by
      nth_rw 2 [← Real.rpow_one (2 / lam ^ 2)]; rw [← Real.rpow_add hβ]; congr 1; ring
    have hexp : -(γ / (2 / lam ^ 2)) = -(lam ^ 2 / 2 * γ) := by
      field_simp [hlam.ne']
    have hβne : (2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2 - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos hβ _).ne'
    have h2pi_pow : (2 * Real.pi) ^ (-((d : ℝ) / 2)) = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
      congr 1; ring
    rw [hexp, h2pi_pow]
    calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * (γ ^ ((d : ℝ) / 2))⁻¹ *
          (1 / (2 / lam ^ 2 * Real.Gamma (((d : ℝ) + 1) / 2)) *
            (γ ^ (((d : ℝ) + 1) / 2 - 1) / (2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2 - 1)) *
            Real.exp (-(lam ^ 2 / 2 * γ)))
        = ((2 * Real.pi) ^ (-(d : ℝ) / 2) /
            ((2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2 - 1) * (2 / lam ^ 2) *
              Real.Gamma (((d : ℝ) + 1) / 2))) *
            (((γ ^ ((d : ℝ) / 2))⁻¹ * γ ^ (((d : ℝ) + 1) / 2 - 1)) *
              Real.exp (-(lam ^ 2 / 2 * γ))) := by
          field_simp [hGα, hβ.ne', hβne]
      _ = K γ := by dsimp only [K]; rw [hβpow, hγpow]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    setIntegral_congr_fun measurableSet_Ioi hIoi]
  dsimp only [K]
  rw [integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) (by positivity),
    Real.Gamma_one_half_eq, groupLaplaceNormConst_def]
  have hpi_pow : (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.sqrt Real.pi =
      2 ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) - 1) / 2)) := by
    rw [Real.sqrt_eq_rpow, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      Real.mul_rpow two_pos.le Real.pi_pos.le, mul_assoc, ← Real.rpow_add Real.pi_pos]
    congr 2; ring
  have hβ_pow : ((2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2)) * (lam ^ 2 / 2) ^ (1 / 2 : ℝ) =
      (2 : ℝ) ^ ((d : ℝ) / 2) / lam ^ d := by
    rw [Real.div_rpow two_pos.le (sq_nonneg lam), Real.div_rpow (sq_nonneg lam) two_pos.le,
      ← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le, ← Real.rpow_mul hlam.le,
      show ((2 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2) = (d : ℝ) + 1 by norm_num; ring,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have h2 : (2 : ℝ) ^ (((d : ℝ) + 1) / 2) / (2 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_sub two_pos]; congr 1; ring
    have hlam_pow : lam ^ ((d : ℝ) + 1) = lam ^ d * lam := by
      rw [Real.rpow_add hlam, Real.rpow_one, Real.rpow_natCast]
    rw [hlam_pow]
    calc (2 : ℝ) ^ (((d : ℝ) + 1) / 2) / (lam ^ d * lam) * (lam / (2 : ℝ) ^ (1 / 2 : ℝ))
        = ((2 : ℝ) ^ (((d : ℝ) + 1) / 2) / (2 : ℝ) ^ (1 / 2 : ℝ)) / lam ^ d := by
          field_simp [hlam.ne', (Real.rpow_pos_of_pos two_pos (1 / 2 : ℝ)).ne']
      _ = _ := by rw [h2]
  have h2_pow : (2 : ℝ) ^ (-(d : ℝ) / 2) / (2 : ℝ) ^ ((d : ℝ) / 2) = (2 ^ d : ℝ)⁻¹ := by
    rw [← Real.rpow_sub two_pos, show -(d : ℝ) / 2 - (d : ℝ) / 2 = -(d : ℝ) by ring,
      Real.rpow_neg two_pos.le, Real.rpow_natCast]
  have hlam2_nn : 0 ≤ lam ^ 2 / 2 := by positivity
  have hinv_eq : (1 / (lam ^ 2 / 2 : ℝ)) ^ (1 / 2 : ℝ) = (2 / lam ^ 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [one_div, inv_div]
  rw [hinv_eq]
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) /
          ((2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) *
        ((2 / lam ^ 2) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi)
      = ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.sqrt Real.pi) /
          (((2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2) * (lam ^ 2 / 2) ^ (1 / 2 : ℝ)) *
            Real.Gamma (((d : ℝ) + 1) / 2)) := by
        have hmul1 : (2 / lam ^ 2 : ℝ) ^ (1 / 2 : ℝ) * (lam ^ 2 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.mul_rpow (by positivity) hlam2_nn,
            show (2 / lam ^ 2) * (lam ^ 2 / 2) = 1 by field_simp [hlam.ne'], Real.one_rpow]
        have hne_denom : ((2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2) * (lam ^ 2 / 2) ^ (1 / 2 : ℝ)) *
            Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hβ _).ne'
            (Real.rpow_pos_of_pos (by positivity) _).ne') hGα
        field_simp [hne_denom, hGα, (Real.rpow_pos_of_pos hβ _).ne']
        exact hmul1
    _ = (2 ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) - 1) / 2))) /
          (((2 : ℝ) ^ ((d : ℝ) / 2) / lam ^ d) * Real.Gamma (((d : ℝ) + 1) / 2)) := by
        rw [hpi_pow, hβ_pow]
    _ = _ := by
        rw [show -(((d : ℝ) - 1) / 2) = -(((d : ℝ) - 1) / 2) from rfl,
          Real.rpow_neg Real.pi_pos.le,
          show (2 : ℝ) ^ (-(d : ℝ) / 2) * (Real.pi ^ (((d : ℝ) - 1) / 2))⁻¹ /
              ((2 : ℝ) ^ ((d : ℝ) / 2) / lam ^ d * Real.Gamma (((d : ℝ) + 1) / 2)) =
            ((2 : ℝ) ^ (-(d : ℝ) / 2) / (2 : ℝ) ^ ((d : ℝ) / 2)) * lam ^ d /
              (Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) by
            field_simp [hGα, (Real.rpow_pos_of_pos Real.pi_pos _).ne',
              (Real.rpow_pos_of_pos two_pos _).ne'], h2_pow]
        field_simp [hGα, (Real.rpow_pos_of_pos Real.pi_pos _).ne']

/-- Exact Group Laplace marginalization (`\label{eq:SparsityPrior}`, line 431) for ALL
`x : EuclideanSpace ℝ (Fin d)` (both `x = 0` and `x ≠ 0`) when `0 < lam`. -/
theorem integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_groupLaplace
    (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ γ : ℝ, multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x *
        generalizedGammaPDFReal (((d : ℝ) + 1) / 2) 1 (2 / lam ^ 2) γ =
      groupLaplacePDF d lam x := by
  by_cases hx : x = 0
  · subst hx
    rw [groupLaplacePDF_of_pos d hlam, norm_zero, mul_zero, Real.exp_zero, mul_one]
    exact groupLaplace_zero_gamma_integral d hlam
  · have hα : 0 < ((d : ℝ) + 1) / 2 := by positivity
    have hβ : 0 < 2 / lam ^ 2 := by positivity
    rw [integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_one hα hβ hx,
      varianceGammaPDF_of_pos_ne_zero d hα hβ hx, groupLaplacePDF_of_pos d hlam,
      groupLaplaceNormConst_def, gigNormConst_def]
    have hq : ((d : ℝ) + 1) / 2 - (d : ℝ) / 2 = 1 / 2 := by ring
    have ha : 2 / (2 / lam ^ 2) = lam ^ 2 := by field_simp [hlam.ne']
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsqrt_ab : Real.sqrt (lam ^ 2 * ‖x‖ ^ 2) = lam * ‖x‖ := by
      rw [← mul_pow, Real.sqrt_sq (mul_pos hlam hnorm_pos).le]
    have hsqrt_ba : (‖x‖ ^ 2 / lam ^ 2) ^ ((1 / 2 : ℝ) / 2) = Real.sqrt (‖x‖ / lam) := by
      rw [← div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (‖x‖ / lam) 2,
        ← Real.rpow_mul (div_pos hnorm_pos hlam).le]; congr 1; norm_num
    have hK : Real.besselK (1 / 2) (lam * ‖x‖) =
        Real.sqrt (Real.pi / (2 * (lam * ‖x‖))) * Real.exp (-lam * ‖x‖) := by
      simpa [neg_mul] using Real.besselK_one_half (mul_pos hlam hnorm_pos)
    have hsqrt_prod : Real.sqrt (‖x‖ / lam) * Real.sqrt (Real.pi / (2 * (lam * ‖x‖))) =
        Real.sqrt Real.pi / (Real.sqrt 2 * lam) := by
      rw [← Real.sqrt_mul (div_pos hnorm_pos hlam).le,
        show ‖x‖ / lam * (Real.pi / (2 * (lam * ‖x‖))) = Real.pi / (2 * lam ^ 2) by
          field_simp [hlam.ne', hnorm_pos.ne'],
        Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul two_pos.le, Real.sqrt_sq hlam.le]
    have hpi_pow : (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.sqrt Real.pi =
        2 ^ (-(d : ℝ) / 2) * Real.pi ^ (-(((d : ℝ) - 1) / 2)) := by
      rw [Real.sqrt_eq_rpow, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
        Real.mul_rpow two_pos.le Real.pi_pos.le, mul_assoc, ← Real.rpow_add Real.pi_pos]
      congr 2; ring
    have hβ_pow : (2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2) * (Real.sqrt 2 * lam) =
        (2 : ℝ) ^ ((d : ℝ) / 2 + 1) / lam ^ d := by
      rw [Real.div_rpow two_pos.le (sq_nonneg lam), ← Real.rpow_natCast lam 2,
        ← Real.rpow_mul hlam.le,
        show ((2 : ℕ) : ℝ) * (((d : ℝ) + 1) / 2) = (d : ℝ) + 1 by norm_num; ring,
        Real.sqrt_eq_rpow]
      have h2 : (2 : ℝ) ^ (((d : ℝ) + 1) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) =
          (2 : ℝ) ^ ((d : ℝ) / 2 + 1) := by rw [← Real.rpow_add two_pos]; congr 1; ring
      have hlam_pow : lam ^ ((d : ℝ) + 1) = lam ^ d * lam := by
        rw [Real.rpow_add hlam, Real.rpow_one, Real.rpow_natCast]
      rw [hlam_pow]
      calc (2 : ℝ) ^ (((d : ℝ) + 1) / 2) / (lam ^ d * lam) * ((2 : ℝ) ^ (1 / 2 : ℝ) * lam)
          = ((2 : ℝ) ^ (((d : ℝ) + 1) / 2) * (2 : ℝ) ^ (1 / 2 : ℝ)) / lam ^ d := by
            field_simp [hlam.ne']
        _ = _ := by rw [h2]
    have h2_pow : (2 : ℝ) ^ (-(d : ℝ) / 2) * 2 / (2 : ℝ) ^ ((d : ℝ) / 2 + 1) = (2 ^ d : ℝ)⁻¹ := by
      have h21 : (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) =
          (2 : ℝ) ^ (-(d : ℝ) / 2 + 1) := by rw [← Real.rpow_add two_pos]
      rw [Real.rpow_one] at h21
      rw [h21, ← Real.rpow_sub two_pos,
        show -(d : ℝ) / 2 + 1 - ((d : ℝ) / 2 + 1) = -(d : ℝ) by ring,
        Real.rpow_neg two_pos.le, Real.rpow_natCast]
    have hGne : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    rw [hq, ha, hsqrt_ab, hK]
    have hfac : (‖x‖ ^ 2 / lam ^ 2) ^ ((1 / 2 : ℝ) / 2) *
        Real.sqrt (Real.pi / (2 * (lam * ‖x‖))) = Real.sqrt Real.pi / (Real.sqrt 2 * lam) := by
      rw [hsqrt_ba]; exact hsqrt_prod
    calc (2 * Real.pi) ^ (-(d : ℝ) / 2) /
            ((2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) *
          (2 * (‖x‖ ^ 2 / lam ^ 2) ^ ((1 / 2 : ℝ) / 2) *
            (Real.sqrt (Real.pi / (2 * (lam * ‖x‖))) * Real.exp (-lam * ‖x‖)))
        = (((2 * Real.pi) ^ (-(d : ℝ) / 2) *
              ((‖x‖ ^ 2 / lam ^ 2) ^ ((1 / 2 : ℝ) / 2) *
                Real.sqrt (Real.pi / (2 * (lam * ‖x‖)))) * 2) /
            ((2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2) *
              Real.Gamma (((d : ℝ) + 1) / 2))) * Real.exp (-lam * ‖x‖) := by ring
      _ = (((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.sqrt Real.pi * 2) /
            ((2 / lam ^ 2) ^ (((d : ℝ) + 1) / 2) * (Real.sqrt 2 * lam) *
              Real.Gamma (((d : ℝ) + 1) / 2))) * Real.exp (-lam * ‖x‖) := by
          rw [hfac]; ring
      _ = _ := by
          rw [hpi_pow, hβ_pow, show -(((d : ℝ) - 1) / 2) = -(((d : ℝ) - 1) / 2) from rfl,
            Real.rpow_neg Real.pi_pos.le]
          calc (2 ^ (-(d : ℝ) / 2) * (Real.pi ^ (((d : ℝ) - 1) / 2))⁻¹ * 2) /
                  ((2 ^ ((d : ℝ) / 2 + 1) / lam ^ d) * Real.Gamma (((d : ℝ) + 1) / 2)) *
                Real.exp (-lam * ‖x‖)
              = (2 ^ (-(d : ℝ) / 2) * 2 / (2 : ℝ) ^ ((d : ℝ) / 2 + 1)) *
                  lam ^ d / (Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) *
                  Real.exp (-lam * ‖x‖) := by
                field_simp [hlam.ne', hGne, (Real.rpow_pos_of_pos Real.pi_pos _).ne']
            _ = _ := by
                rw [h2_pow]; field_simp [hGne, (Real.rpow_pos_of_pos Real.pi_pos _).ne']

private lemma multivariateGaussianPDFReal_smul_one_eq_prod {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      ∏ i : Fin d, gaussianPDFReal 0 γ.toNNReal (x i) := by
  rw [multivariateGaussianPDFReal_smul_one 0 hγ x, sub_zero, Fintype.card_fin,
    EuclideanSpace.real_norm_sq_eq]
  have hnn : (γ.toNNReal : ℝ) = γ := Real.coe_toNNReal γ hγ.le
  simp_rw [gaussianPDFReal_def, hnn, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 1
  · have hsqrt : (Real.sqrt (2 * Real.pi * γ))⁻¹ ^ d =
        ((2 * Real.pi * γ) ^ (1 / 2 : ℝ))⁻¹ ^ d := by rw [Real.sqrt_eq_rpow]
    rw [hsqrt, ← Real.inv_rpow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity)]
    rw [← Real.inv_rpow (by positivity)]; ring_nf
  · rw [← Finset.sum_neg_distrib, Finset.sum_div]

private lemma integrable_multivariateGaussianPDFReal_smul_one (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hpi : Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDFReal 0 γ.toNNReal (y i))
      volume := by
    change Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDFReal 0 γ.toNNReal (y i))
      (Measure.pi fun _ ↦ volume)
    exact MeasureTheory.Integrable.fintype_prod
      (f := fun (_ : Fin d) (z : ℝ) ↦ gaussianPDFReal 0 γ.toNNReal z)
      fun _ ↦ integrable_gaussianPDFReal 0 γ.toNNReal
  rw [show multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, gaussianPDFReal 0 γ.toNNReal (x.ofLp i) from
    funext (multivariateGaussianPDFReal_smul_one_eq_prod hγ)]
  exact (integrable_euclideanSpace_iff_pi _).mpr hpi

private lemma integral_multivariateGaussianPDFReal_smul_one_eq_one (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x = 1 := by
  have hne : γ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hγ).ne'
  rw [show multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, gaussianPDFReal 0 γ.toNNReal (x.ofLp i) from
    funext (multivariateGaussianPDFReal_smul_one_eq_prod hγ)]
  rw [integral_euclideanSpace_eq_pi
    (fun y : Fin d → ℝ ↦ ∏ i : Fin d, gaussianPDFReal 0 γ.toNNReal (y i))]
  change ∫ y : Fin d → ℝ, ∏ i : Fin d, gaussianPDFReal 0 γ.toNNReal (y i)
      ∂(Measure.pi fun _ ↦ volume) = 1
  rw [MeasureTheory.integral_fintype_prod_eq_pow (fun z : ℝ ↦ gaussianPDFReal 0 γ.toNNReal z),
    integral_gaussianPDFReal_eq_one 0 hne, one_pow]

private lemma integrable_sq_mul_gaussianPDFReal (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 v z) := by
  by_cases hv : v = 0
  · subst hv
    have hz : (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 0 z) = 0 := by
      funext z; simp [gaussianPDFReal_zero_var]
    rw [hz]; exact integrable_zero _ _ _
  · have h := TauCeti.integrable_pow_gaussianReal 0 v 2
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
    exact h.congr (ae_of_all _ fun z ↦ by
      change z ^ 2 * (gaussianPDF 0 v z).toReal = z ^ 2 * gaussianPDFReal 0 v z
      rw [toReal_gaussianPDF])

private lemma integrable_id_mul_gaussianPDFReal (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 v z) := by
  by_cases hv : v = 0
  · subst hv
    have hz : (fun z : ℝ ↦ z * gaussianPDFReal 0 0 z) = 0 := by
      funext z; simp [gaussianPDFReal_zero_var]
    rw [hz]; exact integrable_zero _ _ _
  · have h := TauCeti.integrable_pow_gaussianReal 0 v 1
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
    exact h.congr (ae_of_all _ fun z ↦ by
      change z ^ 1 * (gaussianPDF 0 v z).toReal = z * gaussianPDFReal 0 v z
      rw [pow_one, toReal_gaussianPDF])

private lemma integral_id_mul_gaussianPDFReal_zero (v : ℝ≥0) :
    ∫ z : ℝ, z * gaussianPDFReal 0 v z = 0 := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianPDFReal_zero_var]
  · have h := integral_id_gaussianReal (μ := 0) (v := v)
    rw [integral_gaussianReal_eq_integral_smul hv] at h
    simpa [smul_eq_mul, mul_comm] using h

private lemma integral_sq_mul_gaussianPDFReal_zero (v : ℝ≥0) :
    ∫ z : ℝ, z ^ 2 * gaussianPDFReal 0 v z = v := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianPDFReal_zero_var]
  · have h := integral_sq_gaussianReal 0 v
    rw [integral_gaussianReal_eq_integral_smul hv] at h
    simpa [smul_eq_mul, mul_comm] using h

private lemma integrable_mul_multivariateGaussianPDFReal_smul_one (d : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      x i * x j * multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x) := by
  have hpi := integrable_fintype_prod_coord (d := d)
    (integrable_gaussianPDFReal 0 γ.toNNReal) (integrable_id_mul_gaussianPDFReal γ.toNNReal)
    (integrable_sq_mul_gaussianPDFReal γ.toNNReal) i j
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      x i * x j * multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d,
        (if k = i then x.ofLp k else 1) * (if k = j then x.ofLp k else 1) *
          gaussianPDFReal 0 γ.toNNReal (x.ofLp k) := by
    funext x; rw [multivariateGaussianPDFReal_smul_one_eq_prod hγ]
    exact (prod_coord_eq i j (gaussianPDFReal 0 γ.toNNReal) x).symm
  rw [heq]; exact (integrable_euclideanSpace_iff_pi _).mpr hpi

private lemma integral_mul_multivariateGaussianPDFReal_smul_one (d : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      x i * x j * multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      if i = j then γ else 0 := by
  have hnn : (γ.toNNReal : ℝ) = γ := Real.coe_toNNReal γ hγ.le
  have hne : γ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hγ).ne'
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      x i * x j * multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d,
        (if k = i then x.ofLp k else 1) * (if k = j then x.ofLp k else 1) *
          gaussianPDFReal 0 γ.toNNReal (x.ofLp k) := by
    funext x; rw [multivariateGaussianPDFReal_smul_one_eq_prod hγ]
    exact (prod_coord_eq i j (gaussianPDFReal 0 γ.toNNReal) x).symm
  rw [heq, integral_euclideanSpace_eq_pi (fun y : Fin d → ℝ ↦ ∏ k : Fin d,
      (if k = i then y k else 1) * (if k = j then y k else 1) * gaussianPDFReal 0 γ.toNNReal (y k)),
    integral_fintype_prod_coord (integral_gaussianPDFReal_eq_one 0 hne)
      (integral_id_mul_gaussianPDFReal_zero γ.toNNReal)
      (by rw [integral_sq_mul_gaussianPDFReal_zero, hnn]) i j]

/-- Joint measurability of `multivariateGaussianPDFReal 0 (γ • 1) x` in `(x, γ)`. -/
theorem measurable_gaussianSmulOne (d : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      multivariateGaussianPDFReal 0 (p.2 • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1 := by
  let g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦
    if 0 < p.2 then (2 * Real.pi * p.2) ^ (-(d : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / (2 * p.2))
    else if p.2 = 0 then (if d = 0 then 1 else 0)
    else (2 * Real.pi) ^ (-(d : ℝ) / 2) * (p.2 ^ d) ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪p.1, p.2⁻¹ • p.1⟫ / 2)
  have hmeas_g : Measurable g := by
    have hp1_norm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.1‖) :=
      continuous_norm.measurable.comp measurable_fst
    have hinner : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪p.1, p.2⁻¹ • p.1⟫) :=
      continuous_inner.measurable.comp
        (measurable_fst.prodMk (measurable_snd.inv.smul measurable_fst))
    have htail : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * (p.2 ^ d) ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪p.1, p.2⁻¹ • p.1⟫ / 2)) :=
      (measurable_const.mul ((measurable_snd.pow_const d).pow_const _)).mul
        (hinner.neg.div_const 2 |>.exp)
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (((measurable_const.mul measurable_snd).pow_const _).mul
        (((hp1_norm.pow_const 2).neg.div (measurable_const.mul measurable_snd)).exp))
      (Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const htail)
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      multivariateGaussianPDFReal 0 (p.2 • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1) = g := by
    funext p
    rcases lt_trichotomy p.2 0 with hlt | heq0 | hgt
    · have hg_neg : g p = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (p.2 ^ d) ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪p.1, p.2⁻¹ • p.1⟫ / 2) := by simp [g, not_lt.mpr hlt.le, hlt.ne]
      have hinv : (p.2 • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
          p.2⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        simpa [Units.smul_def] using Matrix.inv_smul' (1 : Matrix (Fin d) (Fin d) ℝ)
          (Units.mk0 p.2 hlt.ne) (by simp : IsUnit (1 : Matrix (Fin d) (Fin d) ℝ).det)
      have hlin : (p.2⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin p.1 = p.2⁻¹ • p.1 := by
        rw [map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
          Matrix.toLin_one]; rfl
      rw [hg_neg, multivariateGaussianPDFReal_def]
      dsimp only
      rw [sub_zero, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hinv, hlin]
    · have hg_zero : g p = if d = 0 then 1 else 0 := by simp [g, heq0]
      rw [hg_zero, heq0, zero_smul, multivariateGaussianPDFReal_def]
      dsimp only
      rw [sub_zero, Fintype.card_fin]
      by_cases hd : d = 0
      · subst hd
        simp only [↓reduceIte, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul,
          Matrix.det_isEmpty, Real.one_rpow]
        have h0 : p.1 = 0 := Subsingleton.elim _ _
        simp [h0]
      · have hne : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
        rw [Matrix.det_zero]; simp [hd]
    · have hg_pos : g p = (2 * Real.pi * p.2) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖p.1‖ ^ 2 / (2 * p.2)) := by simp [g, hgt]
      rw [hg_pos, multivariateGaussianPDFReal_smul_one 0 hgt p.1, sub_zero, Fintype.card_fin]
  rw [heq]; exact hmeas_g

/-- Integrability of `groupLaplacePDF d lam` over `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_groupLaplacePDF (d : ℕ) (lam : ℝ) : Integrable (groupLaplacePDF d lam) := by
  by_cases hlam : 0 < lam
  · have hα : 0 < ((d : ℝ) + 1) / 2 := by positivity
    have hβ : 0 < 2 / lam ^ 2 := by positivity
    obtain ⟨hρ_int, hρ_one⟩ :=
      integrable_and_integral_generalizedGammaPDFReal_eq_one hα one_ne_zero hβ
    exact (scaleMixture_integrable_and_integral_eq_one
      (measurable_gaussianSmulOne d)
      (fun γ x ↦ multivariateGaussianPDFReal_nonneg 0 (γ • 1) x)
      (fun γ hγ ↦ integrable_multivariateGaussianPDFReal_smul_one d hγ)
      (fun γ hγ ↦ integral_multivariateGaussianPDFReal_smul_one_eq_one d hγ)
      (measurable_generalizedGammaPDFReal _ 1 _)
      (generalizedGammaPDFReal_nonneg _ 1 _)
      (fun γ hγ ↦ generalizedGammaPDFReal_of_nonpos hγ)
      hρ_int hρ_one
      (integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_groupLaplace d hlam)).1
  · rw [show groupLaplacePDF d lam = fun _ ↦ 0 from
      funext (groupLaplacePDF_of_nonpos d (not_lt.mp hlam))]
    exact integrable_zero _ _ _

/-- Normalization of `groupLaplacePDF d lam` for `0 < lam`. -/
theorem integral_groupLaplacePDF_eq_one (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x : EuclideanSpace ℝ (Fin d), groupLaplacePDF d lam x = 1 := by
  have hα : 0 < ((d : ℝ) + 1) / 2 := by positivity
  have hβ : 0 < 2 / lam ^ 2 := by positivity
  obtain ⟨hρ_int, hρ_one⟩ :=
    integrable_and_integral_generalizedGammaPDFReal_eq_one hα one_ne_zero hβ
  exact (scaleMixture_integrable_and_integral_eq_one
    (measurable_gaussianSmulOne d)
    (fun γ x ↦ multivariateGaussianPDFReal_nonneg 0 (γ • 1) x)
    (fun γ hγ ↦ integrable_multivariateGaussianPDFReal_smul_one d hγ)
    (fun γ hγ ↦ integral_multivariateGaussianPDFReal_smul_one_eq_one d hγ)
    (measurable_generalizedGammaPDFReal _ 1 _)
    (generalizedGammaPDFReal_nonneg _ 1 _)
    (fun γ hγ ↦ generalizedGammaPDFReal_of_nonpos hγ)
    hρ_int hρ_one
    (integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_groupLaplace d hlam)).2

/-- Zero first coordinate moment of `groupLaplacePDF d lam`. -/
theorem integral_coord_groupLaplacePDF_eq_zero (d : ℕ) (lam : ℝ) (i : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * groupLaplacePDF d lam x = 0 := by
  have hodd : Function.Odd (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * groupLaplacePDF d lam x) := by
    intro x
    by_cases hlam : 0 < lam
    · simp only [PiLp.neg_apply, groupLaplacePDF_of_pos d hlam, norm_neg]; ring
    · simp [groupLaplacePDF_of_nonpos d (not_lt.mp hlam)]
  exact MeasureTheory.integral_eq_zero_of_odd hodd

private lemma gaussianGeneralizedGamma_second_moment {d : ℕ}
    {α s β θ : ℝ} {marg : EuclideanSpace ℝ (Fin d) → ℝ}
    (hγ_int : Integrable (fun γ : ℝ ↦ γ * generalizedGammaPDFReal α s β γ))
    (hγ_mean : ∫ γ : ℝ, γ * generalizedGammaPDFReal α s β γ = θ)
    (hmarg : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ γ : ℝ, multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x *
          generalizedGammaPDFReal α s β γ = marg x)
    (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * marg x) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * marg x = if i = j then θ else 0 :=
  scaleMixture_second_moment
    (fun _ hγ ↦ hγ.le)
    (measurable_gaussianSmulOne d)
    (fun γ x ↦ multivariateGaussianPDFReal_nonneg 0 (γ • 1) x)
    (fun _ hγ ↦ integrable_mul_multivariateGaussianPDFReal_smul_one d hγ)
    (fun _ hγ ↦ integral_mul_multivariateGaussianPDFReal_smul_one d hγ)
    (measurable_generalizedGammaPDFReal α s β)
    (generalizedGammaPDFReal_nonneg α s β)
    (fun _ hγ ↦ generalizedGammaPDFReal_of_nonpos hγ)
    hγ_int hγ_mean hmarg i j

private lemma groupLaplace_second_moment_pair {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * groupLaplacePDF d lam x) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * groupLaplacePDF d lam x =
        if i = j then ((d : ℝ) + 1) / lam ^ 2 else 0 := by
  have hα : 0 < ((d : ℝ) + 1) / 2 := by positivity
  have hβ : 0 < 2 / lam ^ 2 := by positivity
  have hsum : 0 < ((d : ℝ) + 1) / 2 + (1 : ℝ)⁻¹ := by positivity
  have hγ_int := integrable_id_mul_generalizedGammaPDFReal hα hβ hsum
  have hγ_mean : ∫ γ : ℝ, γ * generalizedGammaPDFReal (((d : ℝ) + 1) / 2) 1 (2 / lam ^ 2) γ =
      ((d : ℝ) + 1) / lam ^ 2 := by
    rw [integral_id_mul_generalizedGammaPDFReal hα one_ne_zero hβ hsum, inv_one,
      Real.Gamma_add_one hα.ne']
    have hGne : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    field_simp [hGne, hlam.ne']
  exact gaussianGeneralizedGamma_second_moment hγ_int hγ_mean
    (integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_groupLaplace d hlam) i j

/-- Integrability of quadratic coordinate moments under `groupLaplacePDF`. -/
theorem integrable_mul_groupLaplacePDF (d : ℕ) {lam : ℝ} (hlam : 0 < lam) (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * groupLaplacePDF d lam x) :=
  (groupLaplace_second_moment_pair hlam i j).1

/-- Exact second-moment covariance identity for `groupLaplacePDF` (lines 621
and 651): `∫ x, x i * x j * groupLaplacePDF d lam x = if i = j then (d + 1) / lam^2 else 0`
for `0 < lam`. -/
theorem integral_mul_groupLaplacePDF {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * groupLaplacePDF d lam x =
      if i = j then ((d : ℝ) + 1) / lam ^ 2 else 0 :=
  (groupLaplace_second_moment_pair hlam i j).2

end GroupLaplace

section StudentTScaleMixture

/-- Specialization of Inverse-Gamma--Gaussian marginalization to `s = -1`
`TauCeti.Probability.generalizedGammaPDFReal α (-1) β γ`: for `0 < α` and `0 < β`,
mixing `multivariateGaussianPDFReal 0 (γ • 1) x` against `generalizedGammaPDFReal α (-1) β γ`
produces `multivariateTPDFReal 0 ((β / α) • 1) (2 * α) x`. -/
theorem integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_neg_one {d : ℕ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ γ : ℝ, multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x *
        generalizedGammaPDFReal α (-1) β γ =
      multivariateTPDFReal 0 ((β / α) • (1 : Matrix (Fin d) (Fin d) ℝ)) (2 * α) x := by
  have hcongr : (fun γ : ℝ ↦
      multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x *
        generalizedGammaPDFReal α (-1) β γ) =
      fun γ : ℝ ↦ inverseGammaPDFReal α β γ *
        multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
    funext γ; rw [generalizedGammaPDFReal_neg_one, mul_comm]
  rw [hcongr]
  exact integral_inverseGammaPDFReal_mul_multivariateGaussianPDFReal 0 Matrix.PosDef.one hα hβ x

/-- Explicit closed-form formula for the isotropic Student-$t$ marginal (repaired line 456):
`multivariateTPDFReal 0 ((β / α) • 1) (2 * α) x = Γ(α + d/2) / (Γ(α) (2πβ)^(d/2)) *
(1 + ‖x‖²/(2β))^(-α - d/2)`. -/
theorem multivariateTPDFReal_smul_one_eq_closedForm {d : ℕ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin d)) :
    multivariateTPDFReal 0 ((β / α) • (1 : Matrix (Fin d) (Fin d) ℝ)) (2 * α) x =
      Real.Gamma (α + (d : ℝ) / 2) / (Real.Gamma α * (2 * Real.pi * β) ^ ((d : ℝ) / 2)) *
        (1 + ‖x‖ ^ 2 / (2 * β)) ^ (-α - (d : ℝ) / 2) := by
  rw [← isoStudentTPDFReal_eq_multivariateTPDFReal hα hβ 0 x,
    isoStudentTPDFReal_def, isoStudentTConst_def, Fintype.card_fin, sub_zero]
  congr 2; ring

/-- Counterexample to the paper's line 456--458 Student-$t$ formula: at `d = 2`, `α = 2`, `β = 1`,
`x = 0`, the true density is `1 / π`, whereas line 456 omits the factor `2` in `(2πβ)^(d/2)` and
gives `2 / π ≠ 1 / π`. -/
theorem studentT_line456_counterexample :
    multivariateTPDFReal 0 (((1 : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (2 * 2) 0 =
      1 / Real.pi ∧
      Real.Gamma ((2 : ℝ) + (2 : ℝ) / 2) / (Real.Gamma 2 * (Real.pi * 1) ^ ((2 : ℝ) / 2)) *
        (1 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / 1) ^ (-(2 : ℝ) - (2 : ℝ) / 2) =
        2 / Real.pi ∧
      (1 / Real.pi : ℝ) ≠ 2 / Real.pi := by
  have htrue := multivariateTPDFReal_smul_one_eq_closedForm (d := 2) (α := 2) (β := 1)
    two_pos one_pos 0
  have hG3 : Real.Gamma ((2 : ℝ) + (2 : ℝ) / 2) = 2 := by
    rw [show (2 : ℝ) + (2 : ℝ) / 2 = (2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one two_ne_zero, Real.Gamma_two]; norm_num
  rw [show ((1 : ℝ) / 2) = 1 / (2 : ℝ) from rfl, htrue, hG3, Real.Gamma_two]
  norm_num
  refine ⟨by ring, ?_⟩
  intro h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h12 : (1 : ℝ) = 2 := by
    calc (1 : ℝ) = Real.pi⁻¹ * Real.pi := by field_simp [hpi]
      _ = (2 / Real.pi) * Real.pi := by rw [h]
      _ = 2 := by field_simp [hpi]
  norm_num at h12

/-- Exact second-moment covariance identity for the `s = -1` Student-$t$ marginal (line 644):
for `1 < α`, `0 < β`, `∫ x, x i * x j * multivariateTPDFReal 0 ((β / α) • 1) (2 * α) x =
if i = j then β / (α - 1) else 0`. -/
theorem integral_mul_multivariateTPDFReal_smul_one {d : ℕ} {α β : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j *
        multivariateTPDFReal 0 ((β / α) • (1 : Matrix (Fin d) (Fin d) ℝ)) (2 * α) x =
      if i = j then β / (α - 1) else 0 := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hsum : 0 < α + (-1 : ℝ)⁻¹ := by linarith
  have hγ_int := integrable_id_mul_generalizedGammaPDFReal hα0 hβ hsum
  have hγ_mean : ∫ γ : ℝ, γ * generalizedGammaPDFReal α (-1) β γ = β / (α - 1) := by
    rw [integral_id_mul_generalizedGammaPDFReal hα0 (by norm_num) hβ hsum,
      show α + (-1 : ℝ)⁻¹ = α - 1 by ring,
      show Real.Gamma α = (α - 1) * Real.Gamma (α - 1) by
        simpa using Real.Gamma_add_one (by linarith : α - 1 ≠ 0)]
    field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < α - 1)).ne',
      (by linarith : α - 1 ≠ 0)]
  exact (gaussianGeneralizedGamma_second_moment hγ_int hγ_mean
    (integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_neg_one hα0 hβ) i j).2

end StudentTScaleMixture

end Papers.arxiv_2604_05913
