module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Huet, Ilaria Prosdocimi, "Orthogonal
   parametrisations of Extreme-Value distributions", arXiv:2602.16283,
   https://arxiv.org/abs/2602.16283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16283.Preliminaries
public import Papers.arxiv_2602_16283.GammaMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Gumbel Fisher Information and Orthogonal Reparametrisations

This module formalizes the score functions, Hessian expectations, moment-log integral identity,
Fisher information matrix (Appendix A.2), and orthogonal reparametrisations (Theorem 3.1) for the
two-parameter Gumbel distribution `gumbelMeasure μ σ` (`μ ∈ ℝ`, `σ > 0`).

## Main Results

* `gumbelLogDensity`, `gumbelScoreMu`, `gumbelScoreSigma`, `gumbelHessMuMu`,
  `gumbelHessMuSigma`, `gumbelHessSigmaSigma`: log-density and first/second partial derivatives
  with respect to `μ` and `σ`, together with `HasDerivAt` certificates.
* `gumbel_moment_log_expectation`: the moment-log integral identity
  `∫ x, ((x - μ) / σ) ^ n * exp (-k * (x - μ) / σ) ∂(gumbelMeasure μ σ)`
  `= (-1) ^ n * Γ^{(n)}(k + 1)` for `n ≤ 2`, via change of variables `y = exp (-((x - μ) / σ))`.
* `gumbelFisherMatrix`: the `2 × 2` Fisher information matrix in coordinates `(μ, σ)`, together
  with exact score-product and negative-Hessian integral identities.
* `gumbel_reparam_location_pde_iff`, `gumbel_reparam_location_orthogonal`,
  `gumbel_reparam_location_unique`: Part 1 of Theorem 3.1 (transformed location `μ̃(ν, σ)`).
* `gumbel_reparam_scale_pde_iff`, `gumbel_reparam_scale_orthogonal`,
  `gumbel_reparam_scale_unique`: Part 2 of Theorem 3.1 (transformed scale `σ̃(μ, ρ)`).

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2602_16283

open MeasureTheory Filter Set
open scoped Matrix Topology

public section

/-! ### Gumbel Log-Density, Scores, and Second Partial Derivatives -/

/-- The Gumbel log-density `log f^{Gumbel}(x; μ, σ) = -log σ - (x - μ) / σ - exp(-(x - μ) / σ)`
for location `μ ∈ ℝ` and scale `σ > 0`. -/
noncomputable def gumbelLogDensity (μ σ x : ℝ) : ℝ :=
  -Real.log σ - (x - μ) / σ - Real.exp (-((x - μ) / σ))

/-- Definitional unfolding of `gumbelLogDensity`. -/
theorem gumbelLogDensity_def :
    gumbelLogDensity = fun μ σ x ↦
      -Real.log σ - (x - μ) / σ - Real.exp (-((x - μ) / σ)) := by
  rfl

/-- Pointwise evaluation of `gumbelLogDensity`. -/
@[simp]
theorem gumbelLogDensity_apply (μ σ x : ℝ) :
    gumbelLogDensity μ σ x = -Real.log σ - (x - μ) / σ - Real.exp (-((x - μ) / σ)) := by
  rfl

/-- The Gumbel location score `∂_μ log f^{Gumbel}(x; μ, σ) = (1 / σ) (1 - exp(-(x - μ) / σ))`. -/
noncomputable def gumbelScoreMu (μ σ x : ℝ) : ℝ :=
  (1 / σ) * (1 - Real.exp (-((x - μ) / σ)))

/-- Definitional unfolding of `gumbelScoreMu`. -/
theorem gumbelScoreMu_def :
    gumbelScoreMu = fun μ σ x ↦ (1 / σ) * (1 - Real.exp (-((x - μ) / σ))) := by
  rfl

/-- Pointwise evaluation of `gumbelScoreMu`. -/
@[simp]
theorem gumbelScoreMu_apply (μ σ x : ℝ) :
    gumbelScoreMu μ σ x = (1 / σ) * (1 - Real.exp (-((x - μ) / σ))) := by
  rfl

/-- The Gumbel scale score
`∂_σ log f^{Gumbel}(x; μ, σ) = ((x - μ) / σ ^ 2) (1 - exp(-(x - μ) / σ)) - 1 / σ`. -/
noncomputable def gumbelScoreSigma (μ σ x : ℝ) : ℝ :=
  ((x - μ) / σ ^ 2) * (1 - Real.exp (-((x - μ) / σ))) - 1 / σ

/-- Definitional unfolding of `gumbelScoreSigma`. -/
theorem gumbelScoreSigma_def :
    gumbelScoreSigma = fun μ σ x ↦
      ((x - μ) / σ ^ 2) * (1 - Real.exp (-((x - μ) / σ))) - 1 / σ := by
  rfl

/-- Pointwise evaluation of `gumbelScoreSigma`. -/
@[simp]
theorem gumbelScoreSigma_apply (μ σ x : ℝ) :
    gumbelScoreSigma μ σ x =
      ((x - μ) / σ ^ 2) * (1 - Real.exp (-((x - μ) / σ))) - 1 / σ := by
  rfl

/-- The second partial derivative `∂²_{μμ} log f^{Gumbel}(x; μ, σ)`. -/
noncomputable def gumbelHessMuMu (μ σ x : ℝ) : ℝ :=
  -(1 / σ ^ 2) * Real.exp (-((x - μ) / σ))

/-- Definitional unfolding of `gumbelHessMuMu`. -/
theorem gumbelHessMuMu_def :
    gumbelHessMuMu = fun μ σ x ↦ -(1 / σ ^ 2) * Real.exp (-((x - μ) / σ)) := by
  rfl

/-- Pointwise evaluation of `gumbelHessMuMu`. -/
@[simp]
theorem gumbelHessMuMu_apply (μ σ x : ℝ) :
    gumbelHessMuMu μ σ x = -(1 / σ ^ 2) * Real.exp (-((x - μ) / σ)) := by
  rfl

/-- The mixed second partial derivative `∂²_{μσ} log f^{Gumbel}(x; μ, σ)`. -/
noncomputable def gumbelHessMuSigma (μ σ x : ℝ) : ℝ :=
  (1 / σ ^ 2) * (Real.exp (-((x - μ) / σ)) - 1 -
    ((x - μ) / σ) * Real.exp (-((x - μ) / σ)))

/-- Definitional unfolding of `gumbelHessMuSigma`. -/
theorem gumbelHessMuSigma_def :
    gumbelHessMuSigma = fun μ σ x ↦
      (1 / σ ^ 2) * (Real.exp (-((x - μ) / σ)) - 1 -
        ((x - μ) / σ) * Real.exp (-((x - μ) / σ))) := by
  rfl

/-- Pointwise evaluation of `gumbelHessMuSigma`. -/
@[simp]
theorem gumbelHessMuSigma_apply (μ σ x : ℝ) :
    gumbelHessMuSigma μ σ x =
      (1 / σ ^ 2) * (Real.exp (-((x - μ) / σ)) - 1 -
        ((x - μ) / σ) * Real.exp (-((x - μ) / σ))) := by
  rfl

/-- The second partial derivative `∂²_{σσ} log f^{Gumbel}(x; μ, σ)`. -/
noncomputable def gumbelHessSigmaSigma (μ σ x : ℝ) : ℝ :=
  (1 / σ ^ 2) * (1 - 2 * ((x - μ) / σ) * (1 - Real.exp (-((x - μ) / σ))) -
    ((x - μ) / σ) ^ 2 * Real.exp (-((x - μ) / σ)))

/-- Definitional unfolding of `gumbelHessSigmaSigma`. -/
theorem gumbelHessSigmaSigma_def :
    gumbelHessSigmaSigma = fun μ σ x ↦
      (1 / σ ^ 2) * (1 - 2 * ((x - μ) / σ) * (1 - Real.exp (-((x - μ) / σ))) -
        ((x - μ) / σ) ^ 2 * Real.exp (-((x - μ) / σ))) := by
  rfl

/-- Pointwise evaluation of `gumbelHessSigmaSigma`. -/
@[simp]
theorem gumbelHessSigmaSigma_apply (μ σ x : ℝ) :
    gumbelHessSigmaSigma μ σ x =
      (1 / σ ^ 2) * (1 - 2 * ((x - μ) / σ) * (1 - Real.exp (-((x - μ) / σ))) -
        ((x - μ) / σ) ^ 2 * Real.exp (-((x - μ) / σ))) := by
  rfl

/-- For `σ > 0`, `gumbelLogDensity μ σ x` equals `log (gumbelPDFReal μ σ x)`. -/
theorem gumbelLogDensity_eq_log_pdf {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    gumbelLogDensity μ σ x = Real.log (TauCeti.Probability.gumbelPDFReal μ σ x) := by
  rw [gumbel_pdf_eq_of_pos hσ]
  have h1 : (0 : ℝ) < 1 / σ := div_pos one_pos hσ
  have h2 : 0 < Real.exp (-((x - μ) / σ)) := Real.exp_pos _
  have h3 : 0 < Real.exp (-Real.exp (-((x - μ) / σ))) := Real.exp_pos _
  rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
    Real.log_div one_ne_zero hσ.ne', Real.log_one, Real.log_exp, Real.log_exp]
  simp only [gumbelLogDensity_apply]
  ring

private lemma hasDerivAt_neg_std_mu (σ μ x : ℝ) :
    HasDerivAt (fun m : ℝ ↦ -((x - m) / σ)) (1 / σ) μ := by
  have hd := (((hasDerivAt_const μ x).fun_sub (hasDerivAt_id μ)).div_const σ).fun_neg
  convert hd using 1
  · ext m; simp
  · ring

private lemma hasDerivAt_neg_std_sigma {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -((x - μ) / s)) ((x - μ) / σ ^ 2) σ := by
  have hd := ((hasDerivAt_inv hσ.ne').const_mul (-(x - μ)))
  convert hd using 1
  · ext s; ring
  · ring

/-- Partial derivative of `gumbelLogDensity` with respect to location `μ`. -/
theorem hasDerivAt_gumbelLogDensity_mu {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    HasDerivAt (fun m ↦ gumbelLogDensity m σ x) (gumbelScoreMu μ σ x) μ := by
  have _ := hσ.ne'
  have harg := hasDerivAt_neg_std_mu σ μ x
  have hd := ((hasDerivAt_const μ (-Real.log σ)).fun_add harg).fun_sub harg.exp
  convert hd using 1
  · ext m; simp only [gumbelLogDensity_apply]; ring
  · simp only [gumbelScoreMu_apply]; ring

/-- Partial derivative of `gumbelLogDensity` with respect to scale `σ > 0`. -/
theorem hasDerivAt_gumbelLogDensity_sigma {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    HasDerivAt (fun s ↦ gumbelLogDensity μ s x) (gumbelScoreSigma μ σ x) σ := by
  have harg := hasDerivAt_neg_std_sigma hσ μ x
  have hd := ((Real.hasDerivAt_log hσ.ne').fun_neg.fun_add harg).fun_sub harg.exp
  convert hd using 1
  · ext s; simp only [gumbelLogDensity_apply]; ring
  · simp only [gumbelScoreSigma_apply]; ring

/-- Second partial derivative `∂_μ (gumbelScoreMu)` equals `gumbelHessMuMu`. -/
theorem hasDerivAt_gumbelScoreMu_mu {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    HasDerivAt (fun m ↦ gumbelScoreMu m σ x) (gumbelHessMuMu μ σ x) μ := by
  have _ := hσ.ne'
  have harg := hasDerivAt_neg_std_mu σ μ x
  have hd := ((hasDerivAt_const μ (1 : ℝ)).fun_sub harg.exp).const_mul (1 / σ)
  convert hd using 1
  · ext m; simp only [gumbelScoreMu_apply]
  · rw [gumbelHessMuMu_apply]
    ring

/-- Mixed partial derivative `∂_σ (gumbelScoreMu)` equals `gumbelHessMuSigma`. -/
theorem hasDerivAt_gumbelScoreMu_sigma {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    HasDerivAt (fun s ↦ gumbelScoreMu μ s x) (gumbelHessMuSigma μ σ x) σ := by
  have harg := hasDerivAt_neg_std_sigma hσ μ x
  have hd := (hasDerivAt_inv hσ.ne').fun_mul ((hasDerivAt_const σ (1 : ℝ)).fun_sub harg.exp)
  convert hd using 1
  · ext s; simp only [gumbelScoreMu_apply, one_div]
  · simp only [gumbelHessMuSigma_apply]; field_simp [hσ.ne']; ring

/-- Mixed partial derivative `∂_μ (gumbelScoreSigma)` equals `gumbelHessMuSigma`. -/
theorem hasDerivAt_gumbelScoreSigma_mu {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    HasDerivAt (fun m ↦ gumbelScoreSigma m σ x) (gumbelHessMuSigma μ σ x) μ := by
  have _ := hσ.ne'
  have hlin := ((hasDerivAt_const μ x).fun_sub (hasDerivAt_id μ)).div_const (σ ^ 2)
  have harg := hasDerivAt_neg_std_mu σ μ x
  have hd := (hlin.fun_mul ((hasDerivAt_const μ (1 : ℝ)).fun_sub harg.exp)).sub_const (1 / σ)
  convert hd using 1
  · ext m; simp only [gumbelScoreSigma_apply, id_eq]
  · rw [gumbelHessMuSigma_apply]
    simp only [id_eq]
    field_simp [hσ.ne']
    ring

/-- Second partial derivative `∂_σ (gumbelScoreSigma)` equals `gumbelHessSigmaSigma`. -/
theorem hasDerivAt_gumbelScoreSigma_sigma {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    HasDerivAt (fun s ↦ gumbelScoreSigma μ s x) (gumbelHessSigmaSigma μ σ x) σ := by
  have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(σ ^ 2)⁻¹) σ := hasDerivAt_inv hσ.ne'
  have hinv2 : HasDerivAt (fun s : ℝ ↦ s⁻¹ ^ 2) (2 * σ⁻¹ ^ (2 - 1) * (-(σ ^ 2)⁻¹)) σ :=
    hinv.pow 2
  have harg := hasDerivAt_neg_std_sigma hσ μ x
  have hd := ((hinv2.const_mul (x - μ)).fun_mul
    ((hasDerivAt_const σ (1 : ℝ)).fun_sub harg.exp)).fun_sub hinv
  convert hd using 1
  · ext s; simp only [gumbelScoreSigma_apply, div_eq_mul_inv, one_mul, inv_pow]
  · rw [gumbelHessSigmaSigma_apply]
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hp : (2 : ℕ) - 1 = 1 := rfl
    rw [hp, pow_one]
    field_simp [hσ0]
    ring

/-! ### Gumbel Moment-Log Integral Identity -/

private lemma gumbel_exp_map_image {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    (fun x : ℝ ↦ Real.exp (-((x - μ) / σ))) '' univ = Ioi (0 : ℝ) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_Ioi]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ Real.exp_pos _, fun hy ↦ ⟨μ - σ * Real.log y, ?_⟩⟩
  have hlog : -((μ - σ * Real.log y - μ) / σ) = Real.log y := by field_simp [hσ.ne']; ring
  rw [hlog, Real.exp_log hy]

private lemma gumbel_exp_map_antitone {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    AntitoneOn (fun x : ℝ ↦ Real.exp (-((x - μ) / σ))) univ := by
  intro x _ y _ hxy
  simp only [Real.exp_le_exp, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hxy μ) hσ.le

private lemma gumbel_exp_hasDerivWithinAt (σ μ x : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-((t - μ) / σ)))
      (-(1 / σ) * Real.exp (-((x - μ) / σ))) univ x := by
  have harg : HasDerivAt (fun t : ℝ ↦ -((t - μ) / σ)) (-(1 / σ)) x := by
    have hd := (((hasDerivAt_id x).sub_const μ).div_const σ).fun_neg
    convert hd using 1
    ext t; simp only [id_eq]
  convert harg.exp.hasDerivWithinAt using 1
  ring

private lemma gumbel_moment_integrand_eq {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k n : ℕ) (x : ℝ) :
    ((1 / σ) * Real.exp (-((x - μ) / σ))) *
        ((-1 : ℝ) ^ n *
          ((Real.exp (-((x - μ) / σ))) ^ k *
            Real.log (Real.exp (-((x - μ) / σ))) ^ n *
            Real.exp (-Real.exp (-((x - μ) / σ))))) =
      TauCeti.Probability.gumbelPDFReal μ σ x *
        (((x - μ) / σ) ^ n * Real.exp (-((k : ℝ) * ((x - μ) / σ)))) := by
  rw [gumbel_pdf_eq_of_pos hσ, Real.log_exp]
  have hpow : (Real.exp (-((x - μ) / σ))) ^ k = Real.exp (-((k : ℝ) * ((x - μ) / σ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hneg : (-1 : ℝ) ^ n * (-((x - μ) / σ)) ^ n = ((x - μ) / σ) ^ n := by
    rw [← mul_pow]; congr 1; ring
  rw [hpow]
  calc
    ((1 / σ) * Real.exp (-((x - μ) / σ))) *
        ((-1 : ℝ) ^ n *
          (Real.exp (-((k : ℝ) * ((x - μ) / σ))) *
            (-((x - μ) / σ)) ^ n *
            Real.exp (-Real.exp (-((x - μ) / σ))))) =
      ((1 / σ) * Real.exp (-((x - μ) / σ)) * Real.exp (-Real.exp (-((x - μ) / σ)))) *
        (((-1 : ℝ) ^ n * (-((x - μ) / σ)) ^ n) *
          Real.exp (-((k : ℝ) * ((x - μ) / σ)))) := by ring
    _ = ((1 / σ) * Real.exp (-((x - μ) / σ)) * Real.exp (-Real.exp (-((x - μ) / σ)))) *
          (((x - μ) / σ) ^ n * Real.exp (-((k : ℝ) * ((x - μ) / σ)))) := by rw [hneg]

/-- Integrability of `x ↦ ((x - μ) / σ) ^ n * exp (-k * (x - μ) / σ)` under
`gumbelMeasure μ σ` for all `k, n : ℕ` and `σ > 0`. -/
theorem integrable_gumbel_moment_exp {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k n : ℕ) :
    Integrable
      (fun x : ℝ ↦ ((x - μ) / σ) ^ n * Real.exp (-((k : ℝ) * ((x - μ) / σ))))
      (TauCeti.Probability.gumbelMeasure μ σ) := by
  rw [TauCeti.Probability.integrable_gumbelMeasure_iff]
  let g : ℝ → ℝ := fun y ↦ (-1 : ℝ) ^ n * (y ^ k * Real.log y ^ n * Real.exp (-y))
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := by
    have hbase := integrableOn_rpow_mul_log_pow_exp_neg_Ioi n (by positivity : (0 : ℝ) < k + 1)
    have hmul : IntegrableOn (fun y : ℝ ↦ (-1 : ℝ) ^ n *
        (y ^ ((k : ℝ) + 1 - 1) * Real.log y ^ n * Real.exp (-y))) (Ioi 0) :=
      hbase.const_mul ((-1 : ℝ) ^ n)
    refine hmul.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp only [g, add_sub_cancel_right, Real.rpow_natCast]
  have himg := (integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    MeasurableSet.univ (fun x _ ↦ gumbel_exp_hasDerivWithinAt σ μ x)
    (gumbel_exp_map_antitone hσ μ) g).mp (by rwa [gumbel_exp_map_image hσ μ])
  rw [← integrableOn_univ]
  refine himg.congr_fun (fun x _ ↦ ?_) MeasurableSet.univ
  simp only [g, smul_eq_mul, neg_mul, neg_neg]
  exact gumbel_moment_integrand_eq hσ μ k n x

/-- For `σ > 0`, `μ ∈ ℝ`, `k : ℕ`, and `n ≤ 2`,
`E[((X - μ) / σ) ^ n * exp(-k * (X - μ) / σ)] = (-1) ^ n * Γ^{(n)}(k + 1)` under
`X ~ gumbelMeasure μ σ`. -/
theorem gumbel_moment_log_expectation {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k n : ℕ) (hn : n ≤ 2) :
    ∫ x, ((x - μ) / σ) ^ n * Real.exp (-((k : ℝ) * ((x - μ) / σ)))
        ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      (-1 : ℝ) ^ n * iteratedDeriv n Real.Gamma (k + 1) := by
  rw [TauCeti.Probability.integral_gumbelMeasure_eq]
  let f : ℝ → ℝ := fun x ↦ Real.exp (-((x - μ) / σ))
  let f' : ℝ → ℝ := fun x ↦ -(1 / σ) * Real.exp (-((x - μ) / σ))
  let g : ℝ → ℝ := fun y ↦ (-1 : ℝ) ^ n * (y ^ k * Real.log y ^ n * Real.exp (-y))
  have hchg := integral_image_eq_integral_deriv_smul_of_antitoneOn
    MeasurableSet.univ (fun x _ ↦ gumbel_exp_hasDerivWithinAt σ μ x)
    (gumbel_exp_map_antitone hσ μ) g
  rw [gumbel_exp_map_image hσ μ] at hchg
  have hrhs :
      ∫ x, TauCeti.Probability.gumbelPDFReal μ σ x •
          (((x - μ) / σ) ^ n * Real.exp (-((k : ℝ) * ((x - μ) / σ)))) =
        ∫ x in univ, (-f' x) • g (f x) := by
    rw [setIntegral_univ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [f, f', g, smul_eq_mul, neg_mul, neg_neg]
    exact (gumbel_moment_integrand_eq hσ μ k n x).symm
  rw [hrhs, ← hchg]
  simp only [g]
  rw [integral_const_mul]
  congr 1
  interval_cases n
  · simp only [pow_zero, mul_one, iteratedDeriv_zero]
    exact integral_Ioi_pow_mul_exp_neg k
  · simp only [pow_one, iteratedDeriv_one]
    exact integral_Ioi_pow_mul_log_mul_exp_neg k
  · exact integral_Ioi_pow_mul_log_sq_mul_exp_neg k

/-! ### Gumbel Fisher Information Matrix and Expectation Identities -/

/-- The `2 × 2` Fisher information matrix of the `Gumbel(μ, σ)` distribution in coordinates
`(0 : μ, 1 : σ)`. -/
noncomputable def gumbelFisherMatrix (_μ σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / σ ^ 2, (Real.eulerMascheroniConstant - 1) / σ ^ 2;
    (Real.eulerMascheroniConstant - 1) / σ ^ 2,
    (Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 -
      2 * Real.eulerMascheroniConstant + 1) / σ ^ 2]

/-- Definitional unfolding of `gumbelFisherMatrix`. -/
theorem gumbelFisherMatrix_def :
    gumbelFisherMatrix = fun (_μ σ : ℝ) ↦
      !![1 / σ ^ 2, (Real.eulerMascheroniConstant - 1) / σ ^ 2;
        (Real.eulerMascheroniConstant - 1) / σ ^ 2,
        (Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 -
          2 * Real.eulerMascheroniConstant + 1) / σ ^ 2] := by
  rfl

/-- `(0, 0)` (`μ, μ`) entry of `gumbelFisherMatrix`. -/
@[simp]
theorem gumbelFisherMatrix_zero_zero (μ σ : ℝ) :
    gumbelFisherMatrix μ σ 0 0 = 1 / σ ^ 2 := by
  rfl

/-- `(0, 1)` (`μ, σ`) entry of `gumbelFisherMatrix`. -/
@[simp]
theorem gumbelFisherMatrix_zero_one (μ σ : ℝ) :
    gumbelFisherMatrix μ σ 0 1 = (Real.eulerMascheroniConstant - 1) / σ ^ 2 := by
  rfl

/-- `(1, 0)` (`σ, μ`) entry of `gumbelFisherMatrix`. -/
@[simp]
theorem gumbelFisherMatrix_one_zero (μ σ : ℝ) :
    gumbelFisherMatrix μ σ 1 0 = (Real.eulerMascheroniConstant - 1) / σ ^ 2 := by
  rfl

/-- `(1, 1)` (`σ, σ`) entry of `gumbelFisherMatrix`. -/
@[simp]
theorem gumbelFisherMatrix_one_one (μ σ : ℝ) :
    gumbelFisherMatrix μ σ 1 1 =
      (Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 -
        2 * Real.eulerMascheroniConstant + 1) / σ ^ 2 := by
  rfl

/-- `gumbelFisherMatrix μ σ` is symmetric. -/
theorem isSymm_gumbelFisherMatrix (μ σ : ℝ) : (gumbelFisherMatrix μ σ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Positivity of `π ^ 2 / 6 + γ ^ 2 - 2γ + 1`, the numerator of `i_{σσ}` in
`gumbelFisherMatrix`. -/
theorem gumbelSigmaDenom_pos :
    0 < Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 -
      2 * Real.eulerMascheroniConstant + 1 := by
  have hpi : 0 < Real.pi ^ 2 / 6 := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
  have hsq : 0 ≤ (Real.eulerMascheroniConstant - 1) ^ 2 := sq_nonneg _
  linarith

private noncomputable def gumbelTerm (μ σ : ℝ) (k n : ℕ) (x : ℝ) : ℝ :=
  ((x - μ) / σ) ^ n * Real.exp (-((k : ℝ) * ((x - μ) / σ)))

private lemma int_gumbelTerm {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) (k n : ℕ) :
    Integrable (gumbelTerm μ σ k n) (TauCeti.Probability.gumbelMeasure μ σ) :=
  integrable_gumbel_moment_exp hσ μ k n

private lemma gumbel_moment_0_0 {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelTerm μ σ 0 0 x ∂(TauCeti.Probability.gumbelMeasure μ σ) = 1 := by
  simpa [gumbelTerm, gamma_one_val] using gumbel_moment_log_expectation hσ μ 0 0 (by decide)

private lemma gumbel_moment_1_0 {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelTerm μ σ 1 0 x ∂(TauCeti.Probability.gumbelMeasure μ σ) = 1 := by
  have h := gumbel_moment_log_expectation hσ μ 1 0 (by decide)
  norm_num [gamma_two_val] at h
  have hcongr : (fun x ↦ gumbelTerm μ σ 1 0 x) = fun x ↦ Real.exp (-((x - μ) / σ)) := by
    ext x
    simp [gumbelTerm]
  rwa [hcongr]

private lemma gumbel_moment_2_0 {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelTerm μ σ 2 0 x ∂(TauCeti.Probability.gumbelMeasure μ σ) = 2 := by
  have h := gumbel_moment_log_expectation hσ μ 2 0 (by decide)
  norm_num [gamma_three_val] at h
  have hcongr : (fun x ↦ gumbelTerm μ σ 2 0 x) =
      fun x ↦ Real.exp (-(2 * ((x - μ) / σ))) := by
    ext x
    simp [gumbelTerm]
  rwa [hcongr]

private lemma gumbel_moment_0_1 {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelTerm μ σ 0 1 x ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      Real.eulerMascheroniConstant := by
  simpa [gumbelTerm, deriv_gamma_one_val] using gumbel_moment_log_expectation hσ μ 0 1 (by decide)

private lemma gumbel_moment_1_1 {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelTerm μ σ 1 1 x ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      Real.eulerMascheroniConstant - 1 := by
  have h := gumbel_moment_log_expectation hσ μ 1 1 (by decide)
  norm_num [deriv_gamma_two_val] at h
  have hcongr : (fun x ↦ gumbelTerm μ σ 1 1 x) =
      fun x ↦ (x - μ) / σ * Real.exp (-((x - μ) / σ)) := by
    ext x
    simp [gumbelTerm]
  rw [hcongr]
  linarith

private lemma gumbel_moment_2_1 {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelTerm μ σ 2 1 x ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      2 * Real.eulerMascheroniConstant - 3 := by
  have h := gumbel_moment_log_expectation hσ μ 2 1 (by decide)
  norm_num [deriv_gamma_three_val] at h
  have hcongr : (fun x ↦ gumbelTerm μ σ 2 1 x) =
      fun x ↦ (x - μ) / σ * Real.exp (-(2 * ((x - μ) / σ))) := by
    ext x
    simp [gumbelTerm]
  rw [hcongr]
  linarith

private lemma gumbel_moment_0_2 {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelTerm μ σ 0 2 x ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
  simpa [gumbelTerm, iteratedDeriv2_gamma_one_val] using
    gumbel_moment_log_expectation hσ μ 0 2 (by decide)

private lemma gumbel_moment_1_2 {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelTerm μ σ 1 2 x ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      Real.eulerMascheroniConstant ^ 2 - 2 * Real.eulerMascheroniConstant + Real.pi ^ 2 / 6 := by
  have h := gumbel_moment_log_expectation hσ μ 1 2 (by decide)
  norm_num [iteratedDeriv2_gamma_two_val] at h
  have hcongr : (fun x ↦ gumbelTerm μ σ 1 2 x) =
      fun x ↦ ((x - μ) / σ) ^ 2 * Real.exp (-((x - μ) / σ)) := by
    ext x
    simp [gumbelTerm]
  rwa [hcongr]

private lemma gumbel_moment_2_2 {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelTerm μ σ 2 2 x ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      2 - 6 * Real.eulerMascheroniConstant + 2 * Real.eulerMascheroniConstant ^ 2 +
        Real.pi ^ 2 / 3 := by
  have h := gumbel_moment_log_expectation hσ μ 2 2 (by decide)
  norm_num [iteratedDeriv2_gamma_three_val] at h
  have hcongr : (fun x ↦ gumbelTerm μ σ 2 2 x) =
      fun x ↦ ((x - μ) / σ) ^ 2 * Real.exp (-(2 * ((x - μ) / σ))) := by
    ext x
    simp [gumbelTerm]
  rwa [hcongr]

private lemma exp_neg_two_mul (z : ℝ) : Real.exp (-(2 * z)) = Real.exp (-z) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma integral_gumbel_lincomb6 {μM : Measure ℝ} {f₁ f₂ f₃ f₄ f₅ f₆ : ℝ → ℝ}
    (h₁ : Integrable f₁ μM) (h₂ : Integrable f₂ μM) (h₃ : Integrable f₃ μM)
    (h₄ : Integrable f₄ μM) (h₅ : Integrable f₅ μM) (h₆ : Integrable f₆ μM)
    (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    ∫ x, ((((c₁ * f₁ x + c₂ * f₂ x) + c₃ * f₃ x) + c₄ * f₄ x) + c₅ * f₅ x) + c₆ * f₆ x ∂μM =
      c₁ * ∫ x, f₁ x ∂μM + c₂ * ∫ x, f₂ x ∂μM + c₃ * ∫ x, f₃ x ∂μM +
        c₄ * ∫ x, f₄ x ∂μM + c₅ * ∫ x, f₅ x ∂μM + c₆ * ∫ x, f₆ x ∂μM := by
  have hf₁ := h₁.const_mul c₁
  have hf₂ := h₂.const_mul c₂
  have hf₃ := h₃.const_mul c₃
  have hf₄ := h₄.const_mul c₄
  have hf₅ := h₅.const_mul c₅
  have hf₆ := h₆.const_mul c₆
  have h12 : Integrable (fun x ↦ c₁ * f₁ x + c₂ * f₂ x) μM := hf₁.add hf₂
  have h123 : Integrable (fun x ↦ (c₁ * f₁ x + c₂ * f₂ x) + c₃ * f₃ x) μM := h12.add hf₃
  have h1234 : Integrable (fun x ↦ ((c₁ * f₁ x + c₂ * f₂ x) + c₃ * f₃ x) + c₄ * f₄ x) μM :=
    h123.add hf₄
  have h12345 :
      Integrable (fun x ↦ (((c₁ * f₁ x + c₂ * f₂ x) + c₃ * f₃ x) + c₄ * f₄ x) + c₅ * f₅ x) μM :=
    h1234.add hf₅
  rw [integral_add h12345 hf₆, integral_add h1234 hf₅, integral_add h123 hf₄,
    integral_add h12 hf₃, integral_add hf₁ hf₂,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Score-product identity `i_{μμ} = E[(∂_μ log f^{Gumbel}) ^ 2] = 1 / σ ^ 2`. -/
theorem gumbel_fisher_mu_mu {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelScoreMu μ σ x ^ 2 ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      gumbelFisherMatrix μ σ 0 0 := by
  have h00 := int_gumbelTerm hσ μ 0 0
  have h10 := int_gumbelTerm hσ μ 1 0
  have h20 := int_gumbelTerm hσ μ 2 0
  have heq : (fun x ↦ gumbelScoreMu μ σ x ^ 2) = fun x ↦
      (1 / σ ^ 2) * ((((1 * gumbelTerm μ σ 0 0 x + (-2) * gumbelTerm μ σ 1 0 x) +
        1 * gumbelTerm μ σ 2 0 x) + 0 * gumbelTerm μ σ 0 0 x) +
        0 * gumbelTerm μ σ 0 0 x + 0 * gumbelTerm μ σ 0 0 x) := by
    ext x
    simp only [gumbelScoreMu_apply, gumbelTerm, pow_zero, Nat.cast_zero, zero_mul, neg_zero,
      Real.exp_zero, one_mul, Nat.cast_one, Nat.cast_ofNat]
    have h2 : Real.exp (-(2 * ((x - μ) / σ))) = Real.exp (-((x - μ) / σ)) ^ 2 :=
      exp_neg_two_mul ((x - μ) / σ)
    rw [show -((2 : ℝ) * ((x - μ) / σ)) = -(2 * ((x - μ) / σ)) by ring, h2]
    ring
  rw [heq, integral_const_mul, integral_gumbel_lincomb6 h00 h10 h20 h00 h00 h00,
    gumbel_moment_0_0 hσ μ, gumbel_moment_1_0 hσ μ, gumbel_moment_2_0 hσ μ,
    gumbelFisherMatrix_zero_zero]
  ring

/-- Score-product identity
`i_{μσ} = E[∂_μ log f^{Gumbel} · ∂_σ log f^{Gumbel}] = (γ - 1) / σ ^ 2`. -/
theorem gumbel_fisher_mu_sigma {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelScoreMu μ σ x * gumbelScoreSigma μ σ x ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      gumbelFisherMatrix μ σ 0 1 := by
  have h00 := int_gumbelTerm hσ μ 0 0
  have h01 := int_gumbelTerm hσ μ 0 1
  have h10 := int_gumbelTerm hσ μ 1 0
  have h11 := int_gumbelTerm hσ μ 1 1
  have h21 := int_gumbelTerm hσ μ 2 1
  have heq : (fun x ↦ gumbelScoreMu μ σ x * gumbelScoreSigma μ σ x) = fun x ↦
      (1 / σ ^ 2) * (((((-1) * gumbelTerm μ σ 0 0 x + 1 * gumbelTerm μ σ 0 1 x) +
        1 * gumbelTerm μ σ 1 0 x) + (-2) * gumbelTerm μ σ 1 1 x) +
        1 * gumbelTerm μ σ 2 1 x + 0 * gumbelTerm μ σ 0 0 x) := by
    ext x
    simp only [gumbelScoreMu_apply, gumbelScoreSigma_apply, gumbelTerm, pow_zero, pow_one,
      Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, one_mul, Nat.cast_one,
      Nat.cast_ofNat]
    have h2 : Real.exp (-(2 * ((x - μ) / σ))) = Real.exp (-((x - μ) / σ)) ^ 2 :=
      exp_neg_two_mul ((x - μ) / σ)
    rw [show -((2 : ℝ) * ((x - μ) / σ)) = -(2 * ((x - μ) / σ)) by ring, h2]
    ring
  rw [heq, integral_const_mul, integral_gumbel_lincomb6 h00 h01 h10 h11 h21 h00,
    gumbel_moment_0_0 hσ μ, gumbel_moment_0_1 hσ μ, gumbel_moment_1_0 hσ μ,
    gumbel_moment_1_1 hσ μ, gumbel_moment_2_1 hσ μ, gumbelFisherMatrix_zero_one]
  ring

/-- Score-product identity `i_{σσ} = E[(∂_σ log f^{Gumbel}) ^ 2]`. -/
theorem gumbel_fisher_sigma_sigma {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, gumbelScoreSigma μ σ x ^ 2 ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      gumbelFisherMatrix μ σ 1 1 := by
  have h00 := int_gumbelTerm hσ μ 0 0
  have h01 := int_gumbelTerm hσ μ 0 1
  have h11 := int_gumbelTerm hσ μ 1 1
  have h02 := int_gumbelTerm hσ μ 0 2
  have h12 := int_gumbelTerm hσ μ 1 2
  have h22 := int_gumbelTerm hσ μ 2 2
  have heq : (fun x ↦ gumbelScoreSigma μ σ x ^ 2) = fun x ↦
      (1 / σ ^ 2) * (((((1 * gumbelTerm μ σ 0 0 x + (-2) * gumbelTerm μ σ 0 1 x) +
        2 * gumbelTerm μ σ 1 1 x) + 1 * gumbelTerm μ σ 0 2 x) +
        (-2) * gumbelTerm μ σ 1 2 x) + 1 * gumbelTerm μ σ 2 2 x) := by
    ext x
    simp only [gumbelScoreSigma_apply, gumbelTerm, pow_zero, pow_one, Nat.cast_zero, zero_mul,
      neg_zero, Real.exp_zero, mul_one, one_mul, Nat.cast_one, Nat.cast_ofNat]
    have h2 : Real.exp (-(2 * ((x - μ) / σ))) = Real.exp (-((x - μ) / σ)) ^ 2 :=
      exp_neg_two_mul ((x - μ) / σ)
    rw [show -((2 : ℝ) * ((x - μ) / σ)) = -(2 * ((x - μ) / σ)) by ring, h2]
    ring
  rw [heq, integral_const_mul, integral_gumbel_lincomb6 h00 h01 h11 h02 h12 h22,
    gumbel_moment_0_0 hσ μ, gumbel_moment_0_1 hσ μ, gumbel_moment_1_1 hσ μ,
    gumbel_moment_0_2 hσ μ, gumbel_moment_1_2 hσ μ, gumbel_moment_2_2 hσ μ,
    gumbelFisherMatrix_one_one]
  ring

/-- Negative-Hessian identity `-E[∂²_{μμ} log f^{Gumbel}] = i_{μμ}`. -/
theorem gumbel_neg_hess_mu_mu {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    -∫ x, gumbelHessMuMu μ σ x ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      gumbelFisherMatrix μ σ 0 0 := by
  have heq : (fun x ↦ -gumbelHessMuMu μ σ x) = fun x ↦ (1 / σ ^ 2) * gumbelTerm μ σ 1 0 x := by
    ext x
    simp [gumbelTerm]
  rw [← integral_neg, heq, integral_const_mul, gumbel_moment_1_0 hσ μ,
    gumbelFisherMatrix_zero_zero]
  ring

/-- Negative-Hessian identity `-E[∂²_{μσ} log f^{Gumbel}] = i_{μσ}`. -/
theorem gumbel_neg_hess_mu_sigma {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    -∫ x, gumbelHessMuSigma μ σ x ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      gumbelFisherMatrix μ σ 0 1 := by
  have h00 := int_gumbelTerm hσ μ 0 0
  have h10 := int_gumbelTerm hσ μ 1 0
  have h11 := int_gumbelTerm hσ μ 1 1
  have heq : (fun x ↦ -gumbelHessMuSigma μ σ x) = fun x ↦
      (1 / σ ^ 2) * (((((1 * gumbelTerm μ σ 0 0 x + (-1) * gumbelTerm μ σ 1 0 x) +
        1 * gumbelTerm μ σ 1 1 x) + 0 * gumbelTerm μ σ 0 0 x) +
        0 * gumbelTerm μ σ 0 0 x) + 0 * gumbelTerm μ σ 0 0 x) := by
    ext x
    simp [gumbelTerm]
    ring
  rw [← integral_neg, heq, integral_const_mul,
    integral_gumbel_lincomb6 h00 h10 h11 h00 h00 h00,
    gumbel_moment_0_0 hσ μ, gumbel_moment_1_0 hσ μ, gumbel_moment_1_1 hσ μ,
    gumbelFisherMatrix_zero_one]
  ring

/-- Negative-Hessian identity `-E[∂²_{σσ} log f^{Gumbel}] = i_{σσ}`. -/
theorem gumbel_neg_hess_sigma_sigma {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    -∫ x, gumbelHessSigmaSigma μ σ x ∂(TauCeti.Probability.gumbelMeasure μ σ) =
      gumbelFisherMatrix μ σ 1 1 := by
  have h00 := int_gumbelTerm hσ μ 0 0
  have h01 := int_gumbelTerm hσ μ 0 1
  have h11 := int_gumbelTerm hσ μ 1 1
  have h12 := int_gumbelTerm hσ μ 1 2
  have heq : (fun x ↦ -gumbelHessSigmaSigma μ σ x) = fun x ↦
      (1 / σ ^ 2) * (((((-1) * gumbelTerm μ σ 0 0 x + 2 * gumbelTerm μ σ 0 1 x) +
        (-2) * gumbelTerm μ σ 1 1 x) + 1 * gumbelTerm μ σ 1 2 x) +
        0 * gumbelTerm μ σ 0 0 x + 0 * gumbelTerm μ σ 0 0 x) := by
    ext x
    simp [gumbelTerm]
    ring
  rw [← integral_neg, heq, integral_const_mul,
    integral_gumbel_lincomb6 h00 h01 h11 h12 h00 h00,
    gumbel_moment_0_0 hσ μ, gumbel_moment_0_1 hσ μ, gumbel_moment_1_1 hσ μ,
    gumbel_moment_1_2 hσ μ, gumbelFisherMatrix_one_one]
  ring

/-! ### Theorem 3.1: Orthogonal Reparametrisations of the Gumbel Distribution -/

private lemma hasFDerivAt_fin2_pair {f₀ f₁ : (Fin 2 → ℝ) → ℝ}
    {L₀ L₁ : (Fin 2 → ℝ) →L[ℝ] ℝ} {p : Fin 2 → ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hf₀ : HasFDerivAt f₀ L₀ p) (hf₁ : HasFDerivAt f₁ L₁ p)
    (hL₀ : ∀ v : Fin 2 → ℝ, L₀ v = J 0 0 * v 0 + J 0 1 * v 1)
    (hL₁ : ∀ v : Fin 2 → ℝ, L₁ v = J 1 0 * v 0 + J 1 1 * v 1) :
    HasFDerivAt (fun q ↦ ![f₀ q, f₁ q])
      (Matrix.mulVecLin J).toContinuousLinearMap p := by
  let φ : Fin 2 → (Fin 2 → ℝ) → ℝ := Fin.cases f₀ (fun _ ↦ f₁)
  let φ' : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := Fin.cases L₀ (fun _ ↦ L₁)
  have hpi := hasFDerivAt_pi (φ := φ) (φ' := φ') |>.mpr (fun i : Fin 2 ↦ by
    fin_cases i
    · exact hf₀
    · exact hf₁)
  convert hpi using 1
  · ext q i
    fin_cases i <;> rfl
  · ext v i
    fin_cases i
    · change (J *ᵥ v) 0 = L₀ v
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (hL₀ v).symm
    · have h1 : φ' 1 = L₁ := by rfl
      change (J *ᵥ v) 1 = (φ' 1) v
      rw [h1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (hL₁ v).symm

/-- Cox–Reid orthogonality PDE for the Gumbel distribution with interest parameter `σ > 0` and
transformed location `μ̃`: `i_{μμ} (∂μ̃/∂σ) = -i_{μσ}` iff `∂μ̃/∂σ = 1 - γ`. -/
theorem gumbel_reparam_location_pde_iff (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (dμ_dσ : ℝ) :
    gumbelFisherMatrix μ σ 0 0 * dμ_dσ = -gumbelFisherMatrix μ σ 0 1 ↔
      dμ_dσ = 1 - Real.eulerMascheroniConstant := by
  simp only [gumbelFisherMatrix_zero_zero, gumbelFisherMatrix_zero_one]
  have hinv : (1 / σ ^ 2) ≠ 0 := (div_pos one_pos (sq_pos_of_pos hσ)).ne'
  constructor
  · intro h
    exact mul_left_cancel₀ hinv (by rw [h]; ring)
  · intro h
    rw [h]
    ring

/-- **Theorem 3.1, Part 1 (Orthogonality)**: For `μ̃(ν, σ) = (1 - γ) * σ + C₁(ν)` with
`C₁'(ν) = c₁' ≠ 0` and `σ > 0`, the reparametrisation `(σ, ν) ↦ (μ̃(ν, σ), σ)` has invertible
Jacobian `J` and Cox–Reid orthogonal Fisher matrix `Jᵀ * gumbelFisherMatrix (μ̃ ν σ) σ * J`. -/
theorem gumbel_reparam_location_orthogonal {C₁ : ℝ → ℝ} {c₁' ν σ : ℝ}
    (hC₁ : HasDerivAt C₁ c₁' ν) (hc₁' : c₁' ≠ 0) (hσ : 0 < σ) :
    let tilde_μ : ℝ → ℝ → ℝ := fun ν' σ' ↦ (1 - Real.eulerMascheroniConstant) * σ' + C₁ ν'
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![1 - Real.eulerMascheroniConstant, c₁'; 1, 0]
    HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![tilde_μ (p 1) (p 0), p 0])
        (Matrix.mulVecLin J).toContinuousLinearMap ![σ, ν] ∧
      IsUnit J.det ∧
      IsCoxReidOrthogonalMatrix (Jᵀ * gumbelFisherMatrix (tilde_μ ν σ) σ * J) := by
  intro tilde_μ J
  have hproj0 := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
    (x := ![σ, ν])
  have hproj1 := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).hasFDerivAt
    (x := ![σ, ν])
  have h0 := (hproj0.const_mul (1 - Real.eulerMascheroniConstant)).add
    (hC₁.hasFDerivAt.comp ![σ, ν] hproj1)
  refine ⟨hasFDerivAt_fin2_pair h0 hproj0 (fun v ↦ ?_) (fun v ↦ ?_), ?_, ?_⟩
  · simp [J, smul_eq_mul, mul_comm]
  · simp [J]
  · have hdet : J.det = -c₁' := by simp [J, Matrix.det_fin_two]
    rw [hdet]
    exact (neg_ne_zero.mpr hc₁').isUnit
  · let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let dθ_dψ : Fin 1 → ℝ := fun _ ↦ 1 - Real.eulerMascheroniConstant
    let dθ_dlam : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c₁'
    have hJ : J = P * reparamJacobian dθ_dψ dθ_dlam := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j
      · change 1 - Real.eulerMascheroniConstant =
            0 * reparamJacobian dθ_dψ dθ_dlam 0 0 + 1 * reparamJacobian dθ_dψ dθ_dlam 1 0
        rw [reparamJacobian_zero_zero, show (1 : Fin 2) = Fin.succ 0 from rfl,
          reparamJacobian_succ_zero]
        simp [dθ_dψ]
      · change c₁' =
            0 * reparamJacobian dθ_dψ dθ_dlam 0 1 + 1 * reparamJacobian dθ_dψ dθ_dlam 1 1
        rw [show (1 : Fin 2) = Fin.succ 0 from rfl,
          reparamJacobian_zero_succ, reparamJacobian_succ_succ]
        simp [dθ_dlam]
      · change 1 =
            1 * reparamJacobian dθ_dψ dθ_dlam 0 0 + 0 * reparamJacobian dθ_dψ dθ_dlam 1 0
        rw [reparamJacobian_zero_zero, show (1 : Fin 2) = Fin.succ 0 from rfl,
          reparamJacobian_succ_zero]
        ring
      · change 0 =
            1 * reparamJacobian dθ_dψ dθ_dlam 0 1 + 0 * reparamJacobian dθ_dψ dθ_dlam 1 1
        rw [show (1 : Fin 2) = Fin.succ 0 from rfl,
          reparamJacobian_zero_succ, reparamJacobian_succ_succ]
        ring
    have hmat :
        Jᵀ * gumbelFisherMatrix (tilde_μ ν σ) σ * J =
          (reparamJacobian dθ_dψ dθ_dlam)ᵀ *
            (Pᵀ * gumbelFisherMatrix (tilde_μ ν σ) σ * P) *
            reparamJacobian dθ_dψ dθ_dlam := by
      rw [hJ, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hmat, coxReid_pde_one_iff _ dθ_dψ dθ_dlam hc₁']
    have h11 : (Pᵀ * gumbelFisherMatrix (tilde_μ ν σ) σ * P) 1 1 =
        gumbelFisherMatrix (tilde_μ ν σ) σ 0 0 := by
      simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : (Pᵀ * gumbelFisherMatrix (tilde_μ ν σ) σ * P) 0 1 =
        gumbelFisherMatrix (tilde_μ ν σ) σ 0 1 := by
      simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h11, h01]
    exact (gumbel_reparam_location_pde_iff (tilde_μ ν σ) hσ
      (1 - Real.eulerMascheroniConstant)).mpr rfl

/-- **Theorem 3.1, Part 1 (Uniqueness)**: Any function `μ̃ : ℝ → ℝ` differentiable on `(0, ∞)`
solving the Cox–Reid PDE `i_{μμ} μ̃'(σ) = -i_{μσ}` for all `σ > 0` has the affine form
`μ̃(σ) = (1 - γ) * σ + C₁` on `(0, ∞)`. -/
theorem gumbel_reparam_location_unique {tilde_μ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ tilde_μ (Ioi (0 : ℝ)))
    (hpde : ∀ σ ∈ Ioi (0 : ℝ),
      gumbelFisherMatrix (tilde_μ σ) σ 0 0 * deriv tilde_μ σ =
        -gumbelFisherMatrix (tilde_μ σ) σ 0 1) :
    ∃ C₁ : ℝ, ∀ σ > 0, tilde_μ σ = (1 - Real.eulerMascheroniConstant) * σ + C₁ := by
  let g : ℝ → ℝ := fun σ ↦ (1 - Real.eulerMascheroniConstant) * σ
  have hg_diff : DifferentiableOn ℝ g (Ioi (0 : ℝ)) :=
    (differentiable_id.const_mul (1 - Real.eulerMascheroniConstant)).differentiableOn
  have heq_deriv : EqOn (deriv tilde_μ) (deriv g) (Ioi (0 : ℝ)) := by
    intro σ hσ
    have h1 := (gumbel_reparam_location_pde_iff (tilde_μ σ) hσ (deriv tilde_μ σ)).mp (hpde σ hσ)
    have h2 : deriv g σ = 1 - Real.eulerMascheroniConstant := by
      have hd : HasDerivAt g (1 - Real.eulerMascheroniConstant) σ := by
        simpa [g] using (hasDerivAt_id σ).const_mul (1 - Real.eulerMascheroniConstant)
      exact hd.deriv
    exact h1.trans h2.symm
  obtain ⟨C₁, hC₁⟩ :=
    isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi hdiff hg_diff heq_deriv
  exact ⟨C₁, fun σ hσ ↦ hC₁ hσ⟩

/-- Cox–Reid orthogonality PDE for the Gumbel distribution with interest parameter `μ ∈ ℝ` and
transformed scale `σ̃ > 0`: `i_{σσ} (∂σ̃/∂μ) = -i_{μσ}` iff
`∂σ̃/∂μ = (1 - γ) / (π ^ 2 / 6 + γ ^ 2 - 2γ + 1)`. -/
theorem gumbel_reparam_scale_pde_iff (μ : ℝ) {tilde_σ : ℝ} (hσ : 0 < tilde_σ) (dσ_dμ : ℝ) :
    gumbelFisherMatrix μ tilde_σ 1 1 * dσ_dμ = -gumbelFisherMatrix μ tilde_σ 0 1 ↔
      dσ_dμ = (1 - Real.eulerMascheroniConstant) /
        (Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 -
          2 * Real.eulerMascheroniConstant + 1) := by
  simp only [gumbelFisherMatrix_one_one, gumbelFisherMatrix_zero_one]
  set D := Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 -
    2 * Real.eulerMascheroniConstant + 1
  have hD : 0 < D := gumbelSigmaDenom_pos
  have hc : D / tilde_σ ^ 2 ≠ 0 := (div_pos hD (sq_pos_of_pos hσ)).ne'
  constructor
  · intro h
    refine mul_left_cancel₀ hc ?_
    rw [h]
    field_simp [hD.ne', hσ.ne']
    ring
  · intro h
    rw [h]
    field_simp [hD.ne', hσ.ne']
    ring

/-- **Theorem 3.1, Part 2 (Orthogonality)**: For `σ̃(μ, ρ) = ((1 - γ) / D) * μ + C₂(ρ)` with
`σ̃(μ, ρ) > 0` and `C₂'(ρ) = c₂' ≠ 0`, the reparametrisation `(μ, ρ) ↦ (μ, σ̃(μ, ρ))` has
invertible Jacobian `J` and Cox–Reid orthogonal Fisher matrix
`Jᵀ * gumbelFisherMatrix μ (σ̃ μ ρ) * J`. -/
theorem gumbel_reparam_scale_orthogonal {C₂ : ℝ → ℝ} {c₂' μ ρ : ℝ}
    (hC₂ : HasDerivAt C₂ c₂' ρ) (hc₂' : c₂' ≠ 0)
    (hσ : 0 < ((1 - Real.eulerMascheroniConstant) /
      (Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 -
        2 * Real.eulerMascheroniConstant + 1)) * μ + C₂ ρ) :
    let a : ℝ := (1 - Real.eulerMascheroniConstant) /
      (Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 -
        2 * Real.eulerMascheroniConstant + 1)
    let tilde_σ : ℝ → ℝ → ℝ := fun μ' ρ' ↦ a * μ' + C₂ ρ'
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      reparamJacobian (fun _ ↦ a) (Matrix.of fun _ _ ↦ c₂')
    HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![p 0, tilde_σ (p 0) (p 1)])
        (Matrix.mulVecLin J).toContinuousLinearMap ![μ, ρ] ∧
      IsUnit J.det ∧
      IsCoxReidOrthogonalMatrix (Jᵀ * gumbelFisherMatrix μ (tilde_σ μ ρ) * J) := by
  intro a tilde_σ J
  have hproj0 := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
    (x := ![μ, ρ])
  have hproj1 := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).hasFDerivAt
    (x := ![μ, ρ])
  have h1 := (hproj0.const_mul a).add (hC₂.hasFDerivAt.comp ![μ, ρ] hproj1)
  refine ⟨hasFDerivAt_fin2_pair hproj0 h1 (fun v ↦ ?_) (fun v ↦ ?_), ?_, ?_⟩
  · dsimp only [J]
    rw [reparamJacobian_zero_zero, show (1 : Fin 2) = Fin.succ 0 from rfl,
      reparamJacobian_zero_succ]
    simp
  · dsimp only [J]
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl,
      reparamJacobian_succ_zero, reparamJacobian_succ_succ]
    simp [smul_eq_mul, mul_comm]
  · rw [reparamJacobian_det, Matrix.det_fin_one]
    exact hc₂'.isUnit
  · rw [coxReid_pde_one_iff (gumbelFisherMatrix μ (tilde_σ μ ρ))
      (fun _ ↦ a) (Matrix.of fun _ _ ↦ c₂') hc₂']
    exact (gumbel_reparam_scale_pde_iff μ hσ a).mpr rfl

/-- **Theorem 3.1, Part 2 (Uniqueness)**: On any connected open set `s ⊆ ℝ` where `σ̃ > 0`, any
function `σ̃ : ℝ → ℝ` differentiable on `s` solving `i_{σσ} σ̃'(μ) = -i_{μσ}` for all `μ ∈ s` has
the affine form `σ̃(μ) = ((1 - γ) / (π ^ 2 / 6 + γ ^ 2 - 2γ + 1)) * μ + C₂` on `s`. -/
theorem gumbel_reparam_scale_unique {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {tilde_σ : ℝ → ℝ} (hdiff : DifferentiableOn ℝ tilde_σ s)
    (hpos : ∀ μ ∈ s, 0 < tilde_σ μ)
    (hpde : ∀ μ ∈ s,
      gumbelFisherMatrix μ (tilde_σ μ) 1 1 * deriv tilde_σ μ =
        -gumbelFisherMatrix μ (tilde_σ μ) 0 1) :
    ∃ C₂ : ℝ, ∀ μ ∈ s,
      tilde_σ μ =
        ((1 - Real.eulerMascheroniConstant) /
          (Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 -
            2 * Real.eulerMascheroniConstant + 1)) * μ + C₂ := by
  let a : ℝ := (1 - Real.eulerMascheroniConstant) /
    (Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 -
      2 * Real.eulerMascheroniConstant + 1)
  let g : ℝ → ℝ := fun μ ↦ a * μ
  have hg_diff : DifferentiableOn ℝ g s := (differentiable_id.const_mul a).differentiableOn
  have heq_deriv : EqOn (deriv tilde_σ) (deriv g) s := by
    intro μ hμ
    have h1 := (gumbel_reparam_scale_pde_iff μ (hpos μ hμ) (deriv tilde_σ μ)).mp (hpde μ hμ)
    have h2 : deriv g μ = a := by
      have hd : HasDerivAt g a μ := by simpa [g] using (hasDerivAt_id μ).const_mul a
      exact hd.deriv
    exact h1.trans h2.symm
  exact hs_open.exists_eq_add_of_deriv_eq hs_conn hdiff hg_diff heq_deriv

/-- Joint satisfiability witness for `gumbel_reparam_scale_unique` on `Ioi (0 : ℝ)`. -/
theorem gumbel_reparam_scale_witness :
    ∃ (tilde_σ : ℝ → ℝ),
      DifferentiableOn ℝ tilde_σ (Ioi (0 : ℝ)) ∧
      (∀ μ ∈ Ioi (0 : ℝ), 0 < tilde_σ μ) ∧
      (∀ μ ∈ Ioi (0 : ℝ),
        gumbelFisherMatrix μ (tilde_σ μ) 1 1 * deriv tilde_σ μ =
          -gumbelFisherMatrix μ (tilde_σ μ) 0 1) := by
  let a : ℝ := (1 - Real.eulerMascheroniConstant) /
    (Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 -
      2 * Real.eulerMascheroniConstant + 1)
  have ha_pos : 0 < a :=
    div_pos (sub_pos.mpr (Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)))
      gumbelSigmaDenom_pos
  let tilde_σ : ℝ → ℝ := fun μ ↦ a * μ + 1
  refine ⟨tilde_σ, ((differentiable_id.const_mul a).add_const 1).differentiableOn, ?_, ?_⟩
  · intro μ hμ
    linarith [mul_pos ha_pos hμ]
  · intro μ hμ
    have hpos : 0 < tilde_σ μ := by linarith [mul_pos ha_pos hμ]
    have hd : deriv tilde_σ μ = a := by
      have hhas : HasDerivAt tilde_σ a μ := by
        simpa [tilde_σ] using ((hasDerivAt_id μ).const_mul a).add_const 1
      exact hhas.deriv
    rw [hd]
    exact (gumbel_reparam_scale_pde_iff μ hpos a).mpr rfl

end

end Papers.arxiv_2602_16283
