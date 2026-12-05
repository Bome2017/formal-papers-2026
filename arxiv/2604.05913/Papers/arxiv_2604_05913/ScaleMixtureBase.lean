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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.GeneralizedGamma.Moments
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Scale-Mixture Fubini Helpers, Generalized Gamma Hyperprior, and Block Laplace Prior

Shared Euclidean scale-mixture Fubini infrastructure, Generalized Gamma hyperprior, and
isotropic block Laplace prior on
`EuclideanSpace ℝ (Fin d)` from Sections 2.2.1 and 3 of Lahtinen and Koulouri (*Overview of Bayesian
Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic Implementation, and Depth
Bias Reduction*, `arXiv:2604.05913v1`).

## Main declarations

### Generalized Gamma hyperprior
* `generalizedGammaPDFReal_eq_exp_form`,
  `generalizedGammaPDFReal_one`,
  `generalizedGammaPDFReal_neg_one`,
  `integral_id_mul_generalizedGammaPDFReal`,
  `generalizedGamma_mean_line632_counterexample`.

### Shared Euclidean scale-mixture Fubini infrastructure
* `integral_euclideanSpace_eq_pi`,
  `integrable_euclideanSpace_iff_pi`,
  `prod_coord_eq`,
  `integrable_fintype_prod_coord`,
  `integral_fintype_prod_coord`,
  `scaleMixture_integrable_and_integral_eq_one`,
  `scaleMixture_second_moment`,
  `gammaPDFReal_trunc_pair`,
  `integrable_and_integral_generalizedGammaPDFReal_eq_one`,
  `integrable_id_mul_generalizedGammaPDFReal`.

### Multivariate block Laplace prior
* `blockLaplacePDF`, `blockLaplacePDF_def`,
  `blockLaplacePDF_of_pos`, `blockLaplacePDF_of_nonpos`,
  `blockLaplacePDF_nonneg`, `blockLaplacePDF_pos`,
  `measurable_blockLaplacePDF`,
  `blockLaplacePDF_eq_prod_laplacePDFReal`,
  `integrable_blockLaplacePDF`,
  `integral_blockLaplacePDF_eq_one`,
  `integral_coord_blockLaplacePDF_eq_zero`,
  `integrable_mul_blockLaplacePDF`,
  `integral_mul_blockLaplacePDF`,
  `blockLaplace_normConst_line609_counterexample`.

## Source correspondence

* `imag-ms-template-instr.tex`:
  - Section 2.2.1 (`\label{sub:CG}`, line 240): Generalized Gamma hyperprior `\label{eq:GenGamma}`.
  - Section 3 (lines 607--632): `\label{eq:LapPrior}` block Laplace prior and covariance
    (lines 607--614) and Generalized Gamma hyperprior mean (line 632).

## Formalization Notes

* Line 609: omits the exponent `d` on `w_k / 2` in
  `(w_k / 2)^d \exp(-w_k \|\mathbf{x}_k\|_1)`; refuted at `d = 2, w = 1`.
* Line 632 (Generalized Gamma mean): writes `\beta_k \Gamma((\alpha_k + 1)/s)` divided by
  `\Gamma(\alpha_k / s)` instead of `\beta_k \Gamma(\alpha_k + 1/s) / \Gamma(\alpha_k)`;
  refuted at `\alpha = 2, \beta = 1, s = 2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_05913

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators

section GeneralizedGammaHyperprior

/-- Exponential-logarithmic representation of `TauCeti.Probability.generalizedGammaPDFReal` on
the positive half-line (`0 < α`, `s ≠ 0`, `0 < β`, `0 < γ`), matching Eq. `\label{eq:GenGamma}`. -/
theorem generalizedGammaPDFReal_eq_exp_form {α s β γ : ℝ}
    (hα : 0 < α) (hs : s ≠ 0) (hβ : 0 < β) (hγ : 0 < γ) :
    generalizedGammaPDFReal α s β γ =
      |s| / (β ^ (s * α) * Real.Gamma α) *
        Real.exp (-(γ ^ s / β ^ s) + (s * α - 1) * Real.log γ) := by
  rw [generalizedGammaPDFReal_of_pos hα hs hβ hγ, Real.div_rpow hγ.le hβ.le,
    Real.div_rpow hγ.le hβ.le, Real.rpow_def_of_pos hγ (α * s - 1), Real.exp_add]
  have hβpow : β ^ (α * s - 1) * β = β ^ (s * α) := by
    nth_rw 2 [← Real.rpow_one β]; rw [← Real.rpow_add hβ]; congr 1; ring
  have hβne : β ^ (α * s - 1) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  have hGne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  calc |s| / (β * Real.Gamma α) *
        (Real.exp (Real.log γ * (α * s - 1)) / β ^ (α * s - 1)) * Real.exp (-(γ ^ s / β ^ s))
      = |s| / (β ^ (α * s - 1) * β * Real.Gamma α) *
          (Real.exp (Real.log γ * (α * s - 1)) * Real.exp (-(γ ^ s / β ^ s))) := by
        field_simp [hβ.ne', hβne, hGne]
    _ = |s| / (β ^ (s * α) * Real.Gamma α) *
          (Real.exp (-(γ ^ s / β ^ s)) * Real.exp ((s * α - 1) * Real.log γ)) := by
        rw [hβpow, mul_comm (Real.log γ) (α * s - 1), mul_comm s α]; ring

/-- At `s = 1`, `generalizedGammaPDFReal α 1 β γ` specializes on `(0, ∞)` to the Gamma density
`ProbabilityTheory.gammaPDFReal α β⁻¹ γ` (shape `α`, scale `β`, rate `β⁻¹`). -/
theorem generalizedGammaPDFReal_one {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    generalizedGammaPDFReal α 1 β γ = gammaPDFReal α β⁻¹ γ := by
  rw [generalizedGammaPDFReal_of_pos hα one_ne_zero hβ hγ,
    TauCeti.Probability.gammaPDFReal_of_nonneg hγ.le]
  simp only [abs_one, mul_one, Real.rpow_one, Real.div_rpow hγ.le hβ.le]
  have hβpow : β ^ (α - 1) * β = β ^ α := by
    nth_rw 2 [← Real.rpow_one β]; rw [← Real.rpow_add hβ]; congr 1; ring
  have hβne : β ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  have hGne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [show -(γ / β) = -(β⁻¹ * γ) by ring, Real.inv_rpow hβ.le α,
    show 1 / (β * Real.Gamma α) * (γ ^ (α - 1) / β ^ (α - 1)) * Real.exp (-(β⁻¹ * γ)) =
      (β ^ (α - 1) * β)⁻¹ / Real.Gamma α * γ ^ (α - 1) * Real.exp (-(β⁻¹ * γ)) by
      field_simp [hβ.ne', hβne, hGne], hβpow]

/-- At `s = -1`, `generalizedGammaPDFReal α (-1) β γ` equals
`TauCeti.Probability.inverseGammaPDFReal α β γ` everywhere on `ℝ`. -/
theorem generalizedGammaPDFReal_neg_one (α β γ : ℝ) :
    generalizedGammaPDFReal α (-1) β γ = inverseGammaPDFReal α β γ := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < γ
  · obtain ⟨hα, hβ, hγ⟩ := h
    rw [generalizedGammaPDFReal_of_pos hα (by norm_num) hβ hγ,
      inverseGammaPDFReal_of_pos hα hβ hγ, abs_neg, abs_one, Real.rpow_neg_one, inv_div,
      Real.div_rpow hγ.le hβ.le, show α * (-1 : ℝ) - 1 = -(α + 1) by ring,
      Real.rpow_neg hγ.le, Real.rpow_neg hβ.le]
    have hβpow : β ^ (α + 1) = β ^ α * β := by rw [Real.rpow_add hβ, Real.rpow_one]
    have hγpow : (γ ^ (α + 1))⁻¹ = γ ^ (-α - 1) := by
      rw [← Real.rpow_neg hγ.le]; congr 1; ring
    have hβane : β ^ α ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
    have hβ1ne : β ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
    have hGne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    rw [show -(β / γ) = -β / γ by ring,
      show 1 / (β * Real.Gamma α) * ((γ ^ (α + 1))⁻¹ / (β ^ (α + 1))⁻¹) * Real.exp (-β / γ) =
        β ^ (α + 1) / (β * Real.Gamma α) * (γ ^ (α + 1))⁻¹ * Real.exp (-β / γ) by
        field_simp [hβ.ne', hβ1ne, hGne], hβpow, hγpow]
    field_simp [hβ.ne', hβane, hGne]
  · rcases le_or_gt γ 0 with hγ | hγ
    · rw [generalizedGammaPDFReal_of_nonpos hγ, inverseGammaPDFReal_of_nonpos hγ]
    · have hnot : ¬ (0 < α ∧ 0 < β) := fun hab ↦ h ⟨hab.1, hab.2, hγ⟩
      have hnot' : ¬ (0 < α ∧ (-1 : ℝ) ≠ 0 ∧ 0 < β) := fun h' ↦ hnot ⟨h'.1, h'.2.2⟩
      rw [generalizedGammaPDFReal_of_not_valid hnot', inverseGammaPDFReal_of_not_pos hnot]

/-- Exact Lebesgue density mean of the generalized gamma distribution:
`∫ γ, γ * generalizedGammaPDFReal α s β γ = β * Real.Gamma (α + s⁻¹) / Real.Gamma α`. -/
theorem integral_id_mul_generalizedGammaPDFReal {α s β : ℝ}
    (hα : 0 < α) (hs : s ≠ 0) (hβ : 0 < β) (hsum : 0 < α + s⁻¹) :
    ∫ γ : ℝ, γ * generalizedGammaPDFReal α s β γ =
      β * Real.Gamma (α + s⁻¹) / Real.Gamma α := by
  have hmeas : AEMeasurable (generalizedGammaPDFReal α s β) volume :=
    (measurable_generalizedGammaPDFReal α s β).aemeasurable
  have hnn : 0 ≤ᵐ[volume] generalizedGammaPDFReal α s β :=
    ae_of_all _ (generalizedGammaPDFReal_nonneg α s β)
  have htrans := integral_withDensity_ofReal hmeas hnn (id : ℝ → ℝ)
  simp_rw [← generalizedGammaPDF_eq_ofReal, ← generalizedGammaMeasure_eq_withDensity] at htrans
  have hcomm : (fun γ : ℝ ↦ γ * generalizedGammaPDFReal α s β γ) =
      fun γ : ℝ ↦ generalizedGammaPDFReal α s β γ • (id γ) := by
    funext γ; simp [smul_eq_mul, mul_comm]
  rw [hcomm, ← htrans]
  simpa only [Function.id_def] using integral_id_generalizedGammaMeasure hα hs hβ hsum

/-- Counterexample to the paper's line-632 mean formula
`β * Γ((α + 1) / s) / Γ(α / s)`: for valid parameters `α = 2, β = 1, s = 2`
(`0 < s`, `1 < α`, `0 < β`), the true mean is `3 * √π / 4`, whereas line 632 evaluates to
`√π / 2`. -/
theorem generalizedGamma_mean_line632_counterexample :
    ∫ γ : ℝ, γ * generalizedGammaPDFReal 2 2 1 γ = 3 * Real.sqrt Real.pi / 4 ∧
      (1 : ℝ) * Real.Gamma (((2 : ℝ) + 1) / 2) / Real.Gamma ((2 : ℝ) / 2) = Real.sqrt Real.pi / 2 ∧
      (3 * Real.sqrt Real.pi / 4 : ℝ) ≠ Real.sqrt Real.pi / 2 := by
  have htrue := integral_id_mul_generalizedGammaPDFReal (α := 2) (s := 2) (β := 1)
    two_pos two_ne_zero one_pos (by norm_num)
  have hG25 : Real.Gamma ((2 : ℝ) + (2 : ℝ)⁻¹) = 3 * Real.sqrt Real.pi / 4 := by
    rw [show (2 : ℝ) + (2 : ℝ)⁻¹ = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hG15 : Real.Gamma (((2 : ℝ) + 1) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  rw [hG25, Real.Gamma_two, one_mul, div_one] at htrue
  refine ⟨htrue, ?_, ?_⟩
  · rw [hG15, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one]; ring
  · linarith [Real.sqrt_pos.mpr Real.pi_pos]

end GeneralizedGammaHyperprior

section Helpers

/-- Bochner integral over `EuclideanSpace ℝ (Fin d)` equals the `volume`-integral over
`Fin d → ℝ`. -/
theorem integral_euclideanSpace_eq_pi {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin d → ℝ) → E) :
    (∫ x : EuclideanSpace ℝ (Fin d), f x.ofLp) = ∫ y : Fin d → ℝ, f y :=
  (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding f

/-- `Integrable` on `EuclideanSpace ℝ (Fin d)` is equivalent to `Integrable` on `Fin d → ℝ`. -/
theorem integrable_euclideanSpace_iff_pi {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin d → ℝ) → E) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ f x.ofLp) volume ↔ Integrable f volume :=
  (PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding (g := f)

/-- Product-of-coordinates algebraic identity for second-moment factorization. -/
theorem prod_coord_eq {d : ℕ} (i j : Fin d) (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∏ k : Fin d, (if k = i then x k else 1) * (if k = j then x k else 1) * g (x k)) =
      x i * x j * ∏ k : Fin d, g (x k) := by
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Integrability of a product of coordinate densities weighted by `y i * y j`. -/
theorem integrable_fintype_prod_coord {d : ℕ} {g : ℝ → ℝ}
    (hg0 : Integrable g) (hg1 : Integrable (fun z : ℝ ↦ z * g z))
    (hg2 : Integrable (fun z : ℝ ↦ z ^ 2 * g z)) (i j : Fin d) :
    Integrable (fun y : Fin d → ℝ ↦ ∏ k : Fin d,
      (if k = i then y k else 1) * (if k = j then y k else 1) * g (y k)) := by
  change Integrable (fun y : Fin d → ℝ ↦ ∏ k : Fin d,
    (if k = i then y k else 1) * (if k = j then y k else 1) * g (y k))
    (Measure.pi fun _ ↦ volume)
  refine MeasureTheory.Integrable.fintype_prod
    (f := fun k (z : ℝ) ↦ (if k = i then z else 1) * (if k = j then z else 1) * g z) fun k ↦ ?_
  by_cases hki : k = i <;> by_cases hkj : k = j
  · have : (fun z : ℝ ↦ (if k = i then z else 1) * (if k = j then z else 1) * g z) =
        fun z ↦ z ^ 2 * g z := by
      funext z; rw [ite_eq_left hki, ite_eq_left hkj]; ring
    rw [this]; exact hg2
  · have : (fun z : ℝ ↦ (if k = i then z else 1) * (if k = j then z else 1) * g z) =
        fun z ↦ z * g z := by
      funext z; rw [ite_eq_left hki, ite_eq_right hkj]; ring
    rw [this]; exact hg1
  · have : (fun z : ℝ ↦ (if k = i then z else 1) * (if k = j then z else 1) * g z) =
        fun z ↦ z * g z := by
      funext z; rw [ite_eq_right hki, ite_eq_left hkj]; ring
    rw [this]; exact hg1
  · have : (fun z : ℝ ↦ (if k = i then z else 1) * (if k = j then z else 1) * g z) =
        g := by
      funext z; rw [ite_eq_right hki, ite_eq_right hkj]; ring
    rw [this]; exact hg0

/-- Fubini evaluation of a product of 1D densities weighted by `y i * y j`. -/
theorem integral_fintype_prod_coord {d : ℕ} {g : ℝ → ℝ} {w : ℝ}
    (hg_one : ∫ z : ℝ, g z = 1) (hg_id : ∫ z : ℝ, z * g z = 0)
    (hg_sq : ∫ z : ℝ, z ^ 2 * g z = w) (i j : Fin d) :
    ∫ y : Fin d → ℝ, (∏ k : Fin d,
      (if k = i then y k else 1) * (if k = j then y k else 1) * g (y k)) =
      if i = j then w else 0 := by
  change ∫ y : Fin d → ℝ, (∏ k : Fin d,
    (if k = i then y k else 1) * (if k = j then y k else 1) * g (y k))
    ∂(Measure.pi fun _ ↦ volume) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k (z : ℝ) ↦ (if k = i then z else 1) * (if k = j then z else 1) * g z)]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    have hval : ∀ k : Fin d, ∫ z : ℝ,
        (if k = i then z else 1) * (if k = i then z else 1) * g z =
        if k = i then w else 1 := fun k ↦ by
      by_cases hk : k = i
      · simp [hk, ← sq, hg_sq]
      · simp [hk, hg_one]
    simp_rw [hval]; simp
  · rw [ite_eq_right hij]
    have hi : ∫ z : ℝ, (if i = i then z else 1) * (if i = j then z else 1) * g z = 0 := by
      simp [hij, hg_id]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi

private lemma integrable_prod_kernel_rho {d : ℕ} {K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → ℝ} (hK_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ K p.2 p.1))
    (hK_nn : ∀ γ x, 0 ≤ K γ x) (hK_int : ∀ γ > 0, Integrable (K γ))
    (hK_one : ∀ γ > 0, ∫ x : EuclideanSpace ℝ (Fin d), K γ x = 1)
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ γ, 0 ≤ ρ γ) (hρ_supp : ∀ γ ≤ 0, ρ γ = 0)
    (hρ_int : Integrable ρ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ K p.2 p.1 * ρ p.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ K p.2 p.1 * ρ p.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) :=
    (hK_meas.mul (hρ_meas.comp measurable_snd)).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨ae_of_all _ fun γ ↦ ?_, ?_⟩
  · rcases le_or_gt γ 0 with hγ | hγ
    · simp_rw [hρ_supp γ hγ, mul_zero]; exact integrable_zero _ _ _
    · exact (hK_int γ hγ).mul_const (ρ γ)
  · have hnorm_eq : (fun γ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d), ‖K γ x * ρ γ‖) = ρ := by
      funext γ; rcases le_or_gt γ 0 with hγ | hγ
      · simp [hρ_supp γ hγ]
      · simp_rw [Real.norm_of_nonneg (mul_nonneg (hK_nn γ _) (hρ_nn γ))]
        rw [integral_mul_const, hK_one γ hγ, one_mul]
    rw [hnorm_eq]; exact hρ_int

/-- General Fubini integrability and unit normalization for a nonnegative probability scale mixture
`x ↦ ∫ γ, K γ x * ρ γ` over `EuclideanSpace ℝ (Fin d)`. -/
theorem scaleMixture_integrable_and_integral_eq_one {d : ℕ}
    {K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ} {marg : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ K p.2 p.1))
    (hK_nn : ∀ γ x, 0 ≤ K γ x) (hK_int : ∀ γ > 0, Integrable (K γ))
    (hK_one : ∀ γ > 0, ∫ x : EuclideanSpace ℝ (Fin d), K γ x = 1)
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ γ, 0 ≤ ρ γ) (hρ_supp : ∀ γ ≤ 0, ρ γ = 0)
    (hρ_int : Integrable ρ) (hρ_one : ∫ γ : ℝ, ρ γ = 1)
    (hmarg : ∀ x : EuclideanSpace ℝ (Fin d), ∫ γ : ℝ, K γ x * ρ γ = marg x) :
    Integrable marg ∧ ∫ x : EuclideanSpace ℝ (Fin d), marg x = 1 := by
  have hprod := integrable_prod_kernel_rho hK_meas hK_nn hK_int hK_one hρ_meas hρ_nn hρ_supp hρ_int
  refine ⟨hprod.integral_prod_left.congr (ae_of_all _ hmarg), ?_⟩
  have hswap := integral_integral_swap (f := fun x γ ↦ K γ x * ρ γ) hprod
  have hlhs : (∫ x : EuclideanSpace ℝ (Fin d), ∫ γ : ℝ, K γ x * ρ γ) =
      ∫ x : EuclideanSpace ℝ (Fin d), marg x := integral_congr_ae (ae_of_all _ hmarg)
  have hrhs : (∫ γ : ℝ, ∫ x : EuclideanSpace ℝ (Fin d), K γ x * ρ γ) = 1 := by
    have hinner : ∀ γ : ℝ, (∫ x : EuclideanSpace ℝ (Fin d), K γ x * ρ γ) = ρ γ := fun γ ↦ by
      rcases le_or_gt γ 0 with hγ | hγ
      · simp [hρ_supp γ hγ]
      · rw [integral_mul_const, hK_one γ hγ, one_mul]
    simp_rw [hinner, hρ_one]
  rw [← hlhs, hswap, hrhs]

private lemma integrable_prod_mul_kernel_rho {d : ℕ} {K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ w : ℝ → ℝ} (hw_nn : ∀ γ > 0, 0 ≤ w γ)
    (hK_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ K p.2 p.1))
    (hK_nn : ∀ γ x, 0 ≤ K γ x)
    (hK_mul_int : ∀ γ > 0, ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * K γ x))
    (hK_diag : ∀ γ > 0, ∀ i : Fin d,
      ∫ x : EuclideanSpace ℝ (Fin d), x i * x i * K γ x = w γ)
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ γ, 0 ≤ ρ γ) (hρ_supp : ∀ γ ≤ 0, ρ γ = 0)
    (hwr_int : Integrable (fun γ : ℝ ↦ w γ * ρ γ)) (i j : Fin d) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1 i * p.1 j * K p.2 p.1) * ρ p.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) := by
  have hci : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_fst
  have hcj : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp measurable_fst
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.1 i * p.1 j * K p.2 p.1) * ρ p.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume : Measure ℝ)) :=
    (((hci.mul hcj).mul hK_meas).mul (hρ_meas.comp measurable_snd)).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨ae_of_all _ fun γ ↦ ?_, ?_⟩
  · rcases le_or_gt γ 0 with hγ | hγ
    · simp_rw [hρ_supp γ hγ, mul_zero]; exact integrable_zero _ _ _
    · exact (hK_mul_int γ hγ i j).mul_const (ρ γ)
  · have hbound : ∀ γ : ℝ, ‖∫ x : EuclideanSpace ℝ (Fin d), ‖x i * x j * K γ x * ρ γ‖‖ ≤
        w γ * ρ γ := fun γ ↦ by
      rcases le_or_gt γ 0 with hγ | hγ
      · simp [hρ_supp γ hγ]
      · have hint_ii := hK_mul_int γ hγ i i
        have hint_jj := hK_mul_int γ hγ j j
        have hKγ_meas : Measurable (K γ) := hK_meas.comp (measurable_id.prodMk measurable_const)
        have hpi_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ |x i|) :=
          continuous_abs.measurable.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
        have hpj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ |x j|) :=
          continuous_abs.measurable.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
        have hpt : ∀ x : EuclideanSpace ℝ (Fin d), |x i| * |x j| * K γ x ≤
            (x i * x i * K γ x + x j * x j * K γ x) / 2 := fun x ↦ by
          have hle : |x i| * |x j| ≤ (x i * x i + x j * x j) / 2 := by
            nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
          calc |x i| * |x j| * K γ x ≤ (x i * x i + x j * x j) / 2 * K γ x :=
                mul_le_mul_of_nonneg_right hle (hK_nn γ x)
            _ = (x i * x i * K γ x + x j * x j * K γ x) / 2 := by ring
        have hint_ij : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |x i| * |x j| * K γ x) := by
          refine ((hint_ii.add hint_jj).div_const 2).mono'
            (((hpi_meas.mul hpj_meas).mul hKγ_meas).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (hK_nn γ x))]
          exact hpt x
        have hmono := integral_mono hint_ij ((hint_ii.add hint_jj).div_const 2) hpt
        have hsum_div : (∫ x : EuclideanSpace ℝ (Fin d),
            ((fun x ↦ x i * x i * K γ x) + fun x ↦ x j * x j * K γ x) x / 2) = w γ := by
          rw [integral_div]
          change (∫ x, ((fun x ↦ x i * x i * K γ x) x + (fun x ↦ x j * x j * K γ x) x)) / 2 =
            w γ
          rw [integral_add hint_ii hint_jj, hK_diag γ hγ i, hK_diag γ hγ j]; ring
        have h_abs_int : ∫ x : EuclideanSpace ℝ (Fin d), ‖x i * x j * K γ x * ρ γ‖ =
            (∫ x : EuclideanSpace ℝ (Fin d), |x i| * |x j| * K γ x) * ρ γ := by
          rw [← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hK_nn γ x),
            abs_of_nonneg (hρ_nn γ)]
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), h_abs_int]
        exact mul_le_mul_of_nonneg_right (hmono.trans_eq hsum_div) (hρ_nn γ)
    have hmeas_norm : AEStronglyMeasurable (fun γ : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        ‖x i * x j * K γ x * ρ γ‖) volume := by
      have hqi : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ q.2 i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd
      have hqj : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ q.2 j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp measurable_snd
      have hcomp : Measurable (Function.uncurry fun γ : ℝ ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖x i * x j * K γ x * ρ γ‖) :=
        (((hqi.mul hqj).mul (hK_meas.comp measurable_swap)).mul (hρ_meas.comp measurable_fst)).norm
      exact hcomp.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    exact hwr_int.mono' hmeas_norm (ae_of_all _ fun γ ↦ by
      rcases le_or_gt γ 0 with hγ | hγ
      · simp [hρ_supp γ hγ]
      · have hnn_w : 0 ≤ w γ * ρ γ := mul_nonneg (hw_nn γ hγ) (hρ_nn γ)
        simpa [Real.norm_of_nonneg hnn_w] using hbound γ)

/-- General Fubini second-moment covariance theorem for an isotropic scale mixture
`x ↦ ∫ γ, K γ x * ρ γ` whose kernel `K γ` has second-moment covariance `w γ • 1`. -/
theorem scaleMixture_second_moment {d : ℕ}
    {K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {ρ w : ℝ → ℝ}
    {marg : EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ}
    (hw_nn : ∀ γ > 0, 0 ≤ w γ)
    (hK_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ K p.2 p.1))
    (hK_nn : ∀ γ x, 0 ≤ K γ x)
    (hK_mul_int : ∀ γ > 0, ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * K γ x))
    (hK_mul : ∀ γ > 0, ∀ i j : Fin d,
      ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * K γ x = if i = j then w γ else 0)
    (hρ_meas : Measurable ρ) (hρ_nn : ∀ γ, 0 ≤ ρ γ) (hρ_supp : ∀ γ ≤ 0, ρ γ = 0)
    (hwr_int : Integrable (fun γ : ℝ ↦ w γ * ρ γ))
    (hwr_mean : ∫ γ : ℝ, w γ * ρ γ = θ)
    (hmarg : ∀ x : EuclideanSpace ℝ (Fin d), ∫ γ : ℝ, K γ x * ρ γ = marg x)
    (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * marg x) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * marg x = if i = j then θ else 0 := by
  have hK_diag : ∀ γ > 0, ∀ k : Fin d,
      ∫ x : EuclideanSpace ℝ (Fin d), x k * x k * K γ x = w γ := fun γ hγ k ↦ by
    simpa using hK_mul γ hγ k k
  have hprod := integrable_prod_mul_kernel_rho hw_nn hK_meas hK_nn hK_mul_int hK_diag
    hρ_meas hρ_nn hρ_supp hwr_int i j
  have hlhs_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ γ : ℝ, x i * x j * K γ x * ρ γ) = x i * x j * marg x := fun x ↦ by
    have hassoc : (fun γ : ℝ ↦ x i * x j * K γ x * ρ γ) =
        fun γ : ℝ ↦ (x i * x j) * (K γ x * ρ γ) := by funext γ; ring
    rw [hassoc, integral_const_mul, hmarg x]
  refine ⟨hprod.integral_prod_left.congr (ae_of_all _ hlhs_eq), ?_⟩
  have hswap := integral_integral_swap (f := fun x γ ↦ x i * x j * K γ x * ρ γ) hprod
  have hlhs : (∫ x : EuclideanSpace ℝ (Fin d), ∫ γ : ℝ, x i * x j * K γ x * ρ γ) =
      ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * marg x :=
    integral_congr_ae (ae_of_all _ hlhs_eq)
  have hrhs : (∫ γ : ℝ, ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * K γ x * ρ γ) =
      if i = j then θ else 0 := by
    have hinner : ∀ γ : ℝ,
        (∫ x : EuclideanSpace ℝ (Fin d), x i * x j * K γ x * ρ γ) =
          if i = j then w γ * ρ γ else 0 := fun γ ↦ by
      rcases le_or_gt γ 0 with hγ | hγ
      · simp [hρ_supp γ hγ]
      · rw [integral_mul_const, hK_mul γ hγ i j]; split_ifs <;> simp
    simp_rw [hinner]
    split_ifs
    · exact hwr_mean
    · simp
  rw [← hlhs, hswap, hrhs]

/-- Bundled properties of the zero-truncated Gamma density `if 0 < γ then gammaPDFReal α β γ else 0`
for `0 < α` and `0 < β`. -/
theorem gammaPDFReal_trunc_pair {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let ρ : ℝ → ℝ := fun γ ↦ if 0 < γ then gammaPDFReal α β γ else 0
    Measurable ρ ∧ (∀ γ, 0 ≤ ρ γ) ∧ (∀ γ ≤ 0, ρ γ = 0) ∧
      ρ =ᵐ[volume] gammaPDFReal α β ∧ Integrable ρ ∧ ∫ γ : ℝ, ρ γ = 1 := by
  intro ρ
  have hρ_meas : Measurable ρ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_gammaPDFReal α β) measurable_const
  have hρ_nn : ∀ γ, 0 ≤ ρ γ := fun γ ↦ by
    by_cases hγ : 0 < γ
    · simp [ρ, hγ, gammaPDFReal_nonneg hα hβ]
    · simp [ρ, hγ]
  have hρ_supp : ∀ γ ≤ 0, ρ γ = 0 := fun γ hγ ↦ ite_eq_right (not_lt.mpr hγ)
  have hρ_eq_ae : ρ =ᵐ[volume] gammaPDFReal α β := by
    filter_upwards [Measure.ae_ne volume 0] with γ hγ0
    rcases lt_or_gt_of_ne hγ0 with hlt | hgt
    · simp [ρ, gammaPDFReal, not_le.mpr hlt]
    · simp [ρ, hgt]
  have hρ_int : Integrable ρ := (TauCeti.Probability.integrable_gammaPDFReal hα hβ).congr
    hρ_eq_ae.symm
  have hρ_one : ∫ γ : ℝ, ρ γ = 1 := by
    let _ := isProbabilityMeasure_gammaMeasure hα hβ
    have h := TauCeti.Probability.integral_gammaMeasure_eq hα hβ (fun _ : ℝ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
    rw [integral_congr_ae hρ_eq_ae, ← h]
  exact ⟨hρ_meas, hρ_nn, hρ_supp, hρ_eq_ae, hρ_int, hρ_one⟩

/-- Integrability and unit normalization of `generalizedGammaPDFReal α s β` under `0 < α`, `s ≠ 0`,
and `0 < β`. -/
theorem integrable_and_integral_generalizedGammaPDFReal_eq_one {α s β : ℝ}
    (hα : 0 < α) (hs : s ≠ 0) (hβ : 0 < β) :
    Integrable (generalizedGammaPDFReal α s β) ∧
      ∫ γ : ℝ, generalizedGammaPDFReal α s β γ = 1 := by
  have hmeas : AEMeasurable (generalizedGammaPDFReal α s β) volume :=
    (measurable_generalizedGammaPDFReal α s β).aemeasurable
  have hnn : 0 ≤ᵐ[volume] generalizedGammaPDFReal α s β :=
    ae_of_all _ (generalizedGammaPDFReal_nonneg α s β)
  let _ := isProbabilityMeasure_generalizedGammaMeasure hα hs hβ
  have hint_m : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (generalizedGammaMeasure α s β) :=
    integrable_const 1
  rw [generalizedGammaMeasure_eq_withDensity,
    funext (generalizedGammaPDF_eq_ofReal α s β),
    TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas hnn] at hint_m
  have hint : Integrable (generalizedGammaPDFReal α s β) := by simpa [smul_eq_mul] using hint_m
  have htrans := integral_withDensity_ofReal hmeas hnn (fun _ : ℝ ↦ (1 : ℝ))
  simp_rw [← generalizedGammaPDF_eq_ofReal, ← generalizedGammaMeasure_eq_withDensity] at htrans
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at htrans
  exact ⟨hint, by simpa using htrans.symm⟩

/-- Integrability of `γ ↦ γ * generalizedGammaPDFReal α s β γ` when `0 < α + s⁻¹`. -/
theorem integrable_id_mul_generalizedGammaPDFReal {α s β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsum : 0 < α + s⁻¹) :
    Integrable (fun γ : ℝ ↦ γ * generalizedGammaPDFReal α s β γ) := by
  have hmeas : AEMeasurable (generalizedGammaPDFReal α s β) volume :=
    (measurable_generalizedGammaPDFReal α s β).aemeasurable
  have hnn : 0 ≤ᵐ[volume] generalizedGammaPDFReal α s β :=
    ae_of_all _ (generalizedGammaPDFReal_nonneg α s β)
  have hint_m : Integrable id (generalizedGammaMeasure α s β) :=
    (integrable_id_generalizedGammaMeasure_iff hα hβ).mpr hsum
  rw [generalizedGammaMeasure_eq_withDensity,
    funext (generalizedGammaPDF_eq_ofReal α s β),
    TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas hnn] at hint_m
  exact hint_m.congr (ae_of_all _ fun γ ↦ by simp [smul_eq_mul, mul_comm])

end Helpers

section MultivariateBlockLaplace

/-- Multivariate isotropic block Laplace density
`p(x) = (w / 2)^d * exp (-w * ∑ i, |x i|)` for `0 < w`, vanishing for `w ≤ 0`. -/
def blockLaplacePDF (d : ℕ) (w : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < w then (w / 2) ^ d * Real.exp (-w * ∑ i : Fin d, |x i|) else 0

/-- Unfolding formula for `blockLaplacePDF`. -/
theorem blockLaplacePDF_def (d : ℕ) (w : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    blockLaplacePDF d w x =
      if 0 < w then (w / 2) ^ d * Real.exp (-w * ∑ i : Fin d, |x i|) else 0 := rfl

/-- Evaluation of `blockLaplacePDF` for `0 < w`. -/
theorem blockLaplacePDF_of_pos (d : ℕ) {w : ℝ} (hw : 0 < w) (x : EuclideanSpace ℝ (Fin d)) :
    blockLaplacePDF d w x = (w / 2) ^ d * Real.exp (-w * ∑ i : Fin d, |x i|) :=
  ite_eq_left hw

/-- Evaluation of `blockLaplacePDF` for `w ≤ 0`. -/
@[simp, grind =]
theorem blockLaplacePDF_of_nonpos (d : ℕ) {w : ℝ} (hw : w ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    blockLaplacePDF d w x = 0 :=
  ite_eq_right (not_lt.mpr hw)

/-- Nonnegativity of `blockLaplacePDF` for all `d, w, x`. -/
theorem blockLaplacePDF_nonneg (d : ℕ) (w : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ blockLaplacePDF d w x := by
  by_cases hw : 0 < w
  · rw [blockLaplacePDF_of_pos d hw]; positivity
  · rw [blockLaplacePDF_of_nonpos d (not_lt.mp hw)]

/-- Positivity of `blockLaplacePDF` when `0 < w`. -/
theorem blockLaplacePDF_pos (d : ℕ) {w : ℝ} (hw : 0 < w) (x : EuclideanSpace ℝ (Fin d)) :
    0 < blockLaplacePDF d w x := by
  rw [blockLaplacePDF_of_pos d hw]; positivity

/-- Measurability of `blockLaplacePDF d w`. -/
@[fun_prop]
theorem measurable_blockLaplacePDF (d : ℕ) (w : ℝ) : Measurable (blockLaplacePDF d w) := by
  by_cases hw : 0 < w
  · rw [show blockLaplacePDF d w =
        fun x : EuclideanSpace ℝ (Fin d) ↦ (w / 2) ^ d * Real.exp (-w * ∑ i : Fin d, |x i|) from
      funext (blockLaplacePDF_of_pos d hw)]
    fun_prop
  · rw [show blockLaplacePDF d w = fun _ ↦ 0 from
      funext (blockLaplacePDF_of_nonpos d (not_lt.mp hw))]
    exact measurable_const

/-- Product factorization of the multivariate block Laplace density into independent coordinate
Laplace densities `laplacePDFReal 0 w⁻¹ (x i)` for `0 < w` and any `d : ℕ`. -/
theorem blockLaplacePDF_eq_prod_laplacePDFReal (d : ℕ) {w : ℝ} (hw : 0 < w)
    (x : EuclideanSpace ℝ (Fin d)) :
    blockLaplacePDF d w x = ∏ i : Fin d, laplacePDFReal 0 w⁻¹ (x i) := by
  have hw_inv : 0 < w⁻¹ := inv_pos.mpr hw
  rw [blockLaplacePDF_of_pos d hw]
  simp_rw [laplacePDFReal_of_pos hw_inv, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 1
  · congr 1; field_simp [hw.ne']
  · congr 1
    rw [Finset.mul_sum]
    simp_rw [show ∀ i : Fin d, -|x i| / w⁻¹ = -(w * |x i|) by
      intro i; field_simp [hw.ne']]
    exact Finset.sum_congr rfl fun i _ ↦ neg_mul w |x i|

/-- Integrability of `blockLaplacePDF d w` over `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_blockLaplacePDF (d : ℕ) (w : ℝ) : Integrable (blockLaplacePDF d w) := by
  by_cases hw : 0 < w
  · have hprod : Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, laplacePDFReal 0 w⁻¹ (y i))
        volume := by
      change Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, laplacePDFReal 0 w⁻¹ (y i))
        (Measure.pi fun _ ↦ volume)
      exact MeasureTheory.Integrable.fintype_prod
        (f := fun (_ : Fin d) (z : ℝ) ↦ laplacePDFReal 0 w⁻¹ z)
        fun _ ↦ integrable_laplacePDFReal 0
    rw [show blockLaplacePDF d w =
        fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, laplacePDFReal 0 w⁻¹ (x.ofLp i) from
      funext (blockLaplacePDF_eq_prod_laplacePDFReal d hw)]
    exact (integrable_euclideanSpace_iff_pi _).mpr hprod
  · rw [show blockLaplacePDF d w = fun _ ↦ 0 from
      funext (blockLaplacePDF_of_nonpos d (not_lt.mp hw))]
    exact integrable_zero _ _ _

private lemma integral_laplacePDFReal_eq_one_local {b : ℝ} (hb : 0 < b) :
    ∫ z : ℝ, laplacePDFReal 0 b z = 1 := by
  let _ := isProbabilityMeasure_laplaceMeasure hb 0
  have h := TauCeti.Probability.integral_laplaceMeasure_eq (μ := 0) (b := b) (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
  simpa using h.symm

/-- Normalization of `blockLaplacePDF d w` for `0 < w`. -/
theorem integral_blockLaplacePDF_eq_one (d : ℕ) {w : ℝ} (hw : 0 < w) :
    ∫ x : EuclideanSpace ℝ (Fin d), blockLaplacePDF d w x = 1 := by
  rw [show blockLaplacePDF d w =
      fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, laplacePDFReal 0 w⁻¹ (x.ofLp i) from
    funext (blockLaplacePDF_eq_prod_laplacePDFReal d hw)]
  rw [integral_euclideanSpace_eq_pi (fun y : Fin d → ℝ ↦ ∏ i : Fin d, laplacePDFReal 0 w⁻¹ (y i))]
  change ∫ y : Fin d → ℝ, ∏ i : Fin d, laplacePDFReal 0 w⁻¹ (y i) ∂(Measure.pi fun _ ↦ volume) = 1
  rw [MeasureTheory.integral_fintype_prod_eq_pow (fun z : ℝ ↦ laplacePDFReal 0 w⁻¹ z),
    integral_laplacePDFReal_eq_one_local (inv_pos.mpr hw), one_pow]

/-- Zero first coordinate moment of `blockLaplacePDF d w`. -/
theorem integral_coord_blockLaplacePDF_eq_zero (d : ℕ) (w : ℝ) (i : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * blockLaplacePDF d w x = 0 := by
  have hodd : Function.Odd (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * blockLaplacePDF d w x) := by
    intro x
    by_cases hw : 0 < w
    · simp only [PiLp.neg_apply, blockLaplacePDF_of_pos d hw, abs_neg]; ring
    · simp [blockLaplacePDF_of_nonpos d (not_lt.mp hw)]
  exact MeasureTheory.integral_eq_zero_of_odd hodd

private lemma integrable_id_mul_laplacePDFReal (μ b : ℝ) :
    Integrable (fun z : ℝ ↦ z * laplacePDFReal μ b z) := by
  by_cases hb : 0 < b
  · have h1 := integrable_id_laplaceMeasure (b := b) μ
    rw [TauCeti.Probability.integrable_laplaceMeasure_iff (μ := μ) (b := b)] at h1
    refine h1.congr (ae_of_all _ fun z ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  · simp_rw [laplacePDFReal_of_nonpos (not_lt.mp hb), mul_zero]; exact integrable_zero _ _ _

private lemma integrable_sq_mul_laplacePDFReal (μ b : ℝ) :
    Integrable (fun z : ℝ ↦ z ^ 2 * laplacePDFReal μ b z) := by
  by_cases hb : 0 < b
  · have h0 := integrable_pow_abs_sub_laplaceMeasure (b := b) μ 2
    have h1 := integrable_sub_const_laplaceMeasure (b := b) μ
    have hp : IsProbabilityMeasure (laplaceMeasure μ b) :=
      isProbabilityMeasure_laplaceMeasure hb μ
    have hsum : Integrable (fun z : ℝ ↦ (z - μ) ^ 2 + 2 * μ * (z - μ) + μ ^ 2)
        (laplaceMeasure μ b) :=
      ((h0.congr (ae_of_all _ fun z ↦ by simp [sq_abs])).add (h1.const_mul (2 * μ))).add
        (integrable_const _)
    have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (laplaceMeasure μ b) :=
      hsum.congr (ae_of_all _ fun z ↦ by ring)
    rw [TauCeti.Probability.integrable_laplaceMeasure_iff (μ := μ) (b := b)] at hsq
    refine hsq.congr (ae_of_all _ fun z ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  · simp_rw [laplacePDFReal_of_nonpos (not_lt.mp hb), mul_zero]; exact integrable_zero _ _ _

private lemma integral_id_mul_laplacePDFReal_zero {b : ℝ} (hb : 0 < b) :
    ∫ z : ℝ, z * laplacePDFReal 0 b z = 0 := by
  have h := integral_id_laplaceMeasure hb 0
  rw [TauCeti.Probability.integral_laplaceMeasure_eq (μ := 0) (b := b)] at h
  simpa [smul_eq_mul, mul_comm] using h

private lemma integral_sq_mul_laplacePDFReal_zero {b : ℝ} (hb : 0 < b) :
    ∫ z : ℝ, z ^ 2 * laplacePDFReal 0 b z = 2 * b ^ 2 := by
  have hvar := variance_id_laplaceMeasure hb 0
  have hp : IsProbabilityMeasure (laplaceMeasure 0 b) := isProbabilityMeasure_laplaceMeasure hb 0
  have h2 := integrable_pow_abs_sub_laplaceMeasure (b := b) 0 2
  have hmem : MemLp id 2 (laplaceMeasure 0 b) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact h2.congr (ae_of_all _ fun z ↦ by simp [sub_zero, sq_abs])
  rw [variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, id_eq, integral_id_laplaceMeasure hb 0, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero] at hvar
  rw [TauCeti.Probability.integral_laplaceMeasure_eq (μ := 0) (b := b)] at hvar
  simpa [smul_eq_mul, mul_comm] using hvar

/-- Integrability of quadratic coordinate moments under `blockLaplacePDF`. -/
theorem integrable_mul_blockLaplacePDF (d : ℕ) (w : ℝ) (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * blockLaplacePDF d w x) := by
  by_cases hw : 0 < w
  · have hpi := integrable_fintype_prod_coord (d := d)
      (integrable_laplacePDFReal 0 (b := w⁻¹)) (integrable_id_mul_laplacePDFReal 0 w⁻¹)
      (integrable_sq_mul_laplacePDFReal 0 w⁻¹) i j
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * blockLaplacePDF d w x) =
        fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d,
          (if k = i then x.ofLp k else 1) * (if k = j then x.ofLp k else 1) *
            laplacePDFReal 0 w⁻¹ (x.ofLp k) := by
      funext x; rw [blockLaplacePDF_eq_prod_laplacePDFReal d hw]
      exact (prod_coord_eq i j (laplacePDFReal 0 w⁻¹) x).symm
    rw [heq]; exact (integrable_euclideanSpace_iff_pi _).mpr hpi
  · simp_rw [blockLaplacePDF_of_nonpos d (not_lt.mp hw), mul_zero]; exact integrable_zero _ _ _

/-- Exact second-moment covariance identity for `blockLaplacePDF` (line 612):
`∫ x, x i * x j * blockLaplacePDF d w x = if i = j then 2 / w^2 else 0` for `0 < w`. -/
theorem integral_mul_blockLaplacePDF {d : ℕ} {w : ℝ} (hw : 0 < w) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * blockLaplacePDF d w x =
      if i = j then 2 / w ^ 2 else 0 := by
  have hw_inv : 0 < w⁻¹ := inv_pos.mpr hw
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * blockLaplacePDF d w x) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d,
        (if k = i then x.ofLp k else 1) * (if k = j then x.ofLp k else 1) *
          laplacePDFReal 0 w⁻¹ (x.ofLp k) := by
    funext x; rw [blockLaplacePDF_eq_prod_laplacePDFReal d hw]
    exact (prod_coord_eq i j (laplacePDFReal 0 w⁻¹) x).symm
  rw [heq, integral_euclideanSpace_eq_pi (fun y : Fin d → ℝ ↦ ∏ k : Fin d,
      (if k = i then y k else 1) * (if k = j then y k else 1) * laplacePDFReal 0 w⁻¹ (y k)),
    integral_fintype_prod_coord (integral_laplacePDFReal_eq_one_local hw_inv)
      (integral_id_mul_laplacePDFReal_zero hw_inv)
      (integral_sq_mul_laplacePDFReal_zero hw_inv) i j]
  split_ifs <;> simp [div_eq_mul_inv, inv_pow]

/-- Counterexample to line 609: for `d = 2` and `w = 1`, omitting the
exponent `d` on `w / 2` gives integral `2 ≠ 1`. -/
theorem blockLaplace_normConst_line609_counterexample :
    (∫ x : EuclideanSpace ℝ (Fin 2), (1 / 2 : ℝ) * Real.exp (-1 * ∑ i : Fin 2, |x i|)) = 2 ∧
      (2 : ℝ) ≠ 1 := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * Real.exp (-1 * ∑ i : Fin 2, |x i|)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * blockLaplacePDF 2 1 x := by
    funext x; rw [blockLaplacePDF_of_pos 2 one_pos]; norm_num; ring
  rw [heq, integral_const_mul, integral_blockLaplacePDF_eq_one 2 one_pos, mul_one]
  exact ⟨rfl, by norm_num⟩

end MultivariateBlockLaplace

end Papers.arxiv_2604_05913
