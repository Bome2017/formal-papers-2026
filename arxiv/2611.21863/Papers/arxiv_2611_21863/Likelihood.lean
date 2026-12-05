module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sie Hendrata Dharmawan (Hendrata Dharmawan) and Peter Chin, "When Is Membership Graded?
Identifiability and Resolution Limits of a Graded Gaussian Mixture Model", arXiv:2611.21863 (v1),
https://arxiv.org/abs/2611.21863. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2611_21863.Model

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Marginal Log-Likelihood Unboundedness and Boundedness Regimes

Formalizes the likelihood singularity and boundedness contrast from Appendix F.1
(`\label{app:em-code}`, "The likelihood has no global maximum") and Appendix D
(`\label{app:sweep}`, point-mass fits) of Dharmawan and Chin, *When Is Membership Graded?
Identifiability and Resolution Limits of a Graded Gaussian Mixture Model* (`arXiv:2611.21863v1`).

## Main declarations

- `Papers.arxiv_2611_21863.g2m2LogLik`: marginal log-likelihood on `x : Fin N → ℝ`.
- `Papers.arxiv_2611_21863.g2m2LogLik_swap`: label-swap invariance of the marginal log-likelihood.
- `Papers.arxiv_2611_21863.tendsto_g2m2Density_at_mean_nhdsGT_zero`: for `a > 0`, `b ∈ (0, 1]`, and
  `σ₂ > 0`, the marginal density at `μ₁` diverges to `+∞` as `σ₁ → 0⁺`.
- `Papers.arxiv_2611_21863.g2m2Density_uniform_pos_lower_bound`: uniform positive lower bound on
  `g2m2Density` at any point `x₀` as `σ₁` varies in `(0, 1)`.
- `Papers.arxiv_2611_21863.tendsto_g2m2LogLik_atTop_of_pure_end`,
  `Papers.arxiv_2611_21863.tendsto_g2m2LogLik_atTop_of_pure_end_left`: divergence of the marginal
  log-likelihood to `+∞` when `c * (1 - p) ≤ 1` (resp. `c * p ≤ 1`), placing the collapsing
  component's mean at an observation.
- `Papers.arxiv_2611_21863.not_bddAbove_g2m2LogLik_of_pure_end`,
  `Papers.arxiv_2611_21863.not_bddAbove_g2m2LogLik_free_pi`: nonexistence of a global maximum of
  the fixed-concentration marginal log-likelihood over `μ₁, μ₂ ∈ ℝ` and `σ₁, σ₂ > 0`
  (and for every `c > 0` when `p ∈ (0, 1)` is free).
- `Papers.arxiv_2611_21863.g2m2Density_le_of_one_lt_right`,
  `Papers.arxiv_2611_21863.g2m2Density_le_of_one_lt_left`,
  `Papers.arxiv_2611_21863.g2m2LogLik_le_of_one_lt_right`: uniform upper bounds when the Beta
  exponent at the collapsing pure end exceeds `1`.

## Source correspondence

- `sections/appendix.tex`, Subsection F.1 (`\label{app:em-code}`,
  "The likelihood has no global maximum") and Appendix D (`\label{app:sweep}`, point-mass fits).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2611_21863

/-! ### Marginal log-likelihood -/

/-- Marginal log-likelihood of the two-type graded Gaussian mixture model on a finite dataset
`x : Fin N → ℝ`. -/
def g2m2LogLik {N : ℕ} (μ₁ μ₂ σ₁ σ₂ a b : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, Real.log (g2m2Density μ₁ μ₂ σ₁ σ₂ a b (x i))

/-- Unfolding lemma for `g2m2LogLik`. -/
theorem g2m2LogLik_def {N : ℕ} (μ₁ μ₂ σ₁ σ₂ a b : ℝ) (x : Fin N → ℝ) :
    g2m2LogLik μ₁ μ₂ σ₁ σ₂ a b x =
      ∑ i : Fin N, Real.log (g2m2Density μ₁ μ₂ σ₁ σ₂ a b (x i)) :=
  (rfl)

/-- Label-swap symmetry of `g2m2LogLik`. -/
theorem g2m2LogLik_swap {N : ℕ} (μ₁ μ₂ σ₁ σ₂ a b : ℝ) (x : Fin N → ℝ) :
    g2m2LogLik μ₁ μ₂ σ₁ σ₂ a b x = g2m2LogLik μ₂ μ₁ σ₂ σ₁ b a x := by
  simp only [g2m2LogLik_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [g2m2Density_swap]

/-! ### Singularity at a pure end (`b ≤ 1` or `a ≤ 1`) -/

private lemma beta_pow_left_lower_bound {a u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 1) :
    min 1 ((1 / 2 : ℝ) ^ (a - 1)) ≤ u ^ (a - 1) := by
  by_cases ha : 0 ≤ a - 1
  · exact le_trans (min_le_right _ _) (Real.rpow_le_rpow (by positivity) hu1 ha)
  · have ha' : a - 1 ≤ 0 := le_of_not_ge ha
    have hle : (1 : ℝ) ^ (a - 1) ≤ u ^ (a - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hu2 ha'
    simpa using le_trans (min_le_left _ _) hle

/-- For `a > 0`, `b ∈ (0, 1]`, and `σ₂ > 0`, the marginal density at `μ₁` diverges to `+∞`
as `σ₁ → 0⁺`. -/
theorem tendsto_g2m2Density_at_mean_nhdsGT_zero {a b : ℝ} (ha : 0 < a) (hb : b ∈ Ioc 0 1)
    (μ₁ μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    Tendsto (fun σ₁ ↦ g2m2Density μ₁ μ₂ σ₁ σ₂ a b μ₁) (𝓝[>] 0) atTop := by
  have hb0 : 0 < b := hb.1
  have hb1 : b ≤ 1 := hb.2
  have hbeta_pos : 0 < beta a b := beta_pos ha hb0
  let c₀ : ℝ := min 1 ((1 / 2 : ℝ) ^ (a - 1))
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  let C : ℝ := (1 / beta a b) * c₀ * (Real.sqrt (2 * π * (1 + σ₂ ^ 2)))⁻¹ *
    Real.exp (-((μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2)))
  have hC_pos : 0 < C := by positivity
  have hbound :
      (fun σ₁ : ℝ ↦ C * (Real.log (1 / 2) - Real.log σ₁)) ≤ᶠ[𝓝[>] 0]
        fun σ₁ ↦ g2m2Density μ₁ μ₂ σ₁ σ₂ a b μ₁ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ₁ hσ₁
    have hσ₁_pos : 0 < σ₁ := hσ₁.1
    have hσ₁_lt : σ₁ < 1 / 2 := hσ₁.2
    let f : ℝ → ℝ := fun u ↦
      betaPDFReal a b u *
        gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) μ₁
    have hf_eq : g2m2Density μ₁ μ₂ σ₁ σ₂ a b μ₁ = ∫ u, f u := by
      rw [g2m2Density_def, TauCeti.Probability.integral_betaMeasure_eq ha hb0]
      rfl
    have hf_int : Integrable f := by
      have h := (TauCeti.Probability.integrable_betaMeasure_iff ha hb0
        (g := fun u ↦
          gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) μ₁)).1
        (integrable_gaussianPDFReal_cond_betaMeasure ha hb0 hσ₁_pos hσ₂ μ₁)
      simpa [f, smul_eq_mul] using h
    have hf_nn : ∀ u : ℝ, 0 ≤ f u := fun u ↦
      mul_nonneg (TauCeti.Probability.betaPDFReal_nonneg ha hb0 u)
        (gaussianPDFReal_nonneg _ _ _)
    let S : Set ℝ := Ioo (1 / 2 : ℝ) (1 - σ₁)
    have hle_set : ∫ u in S, f u ≤ g2m2Density μ₁ μ₂ σ₁ σ₂ a b μ₁ := by
      rw [hf_eq]
      exact setIntegral_le_integral hf_int (ae_of_all _ hf_nn)
    have hpt : ∀ u ∈ S, C * (1 - u)⁻¹ ≤ f u := by
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hu1 : u < 1 := by linarith [hu.2]
      have hy_pos : 0 < 1 - u := sub_pos.mpr hu1
      have hy_le : 1 - u ≤ 1 := by linarith [hu0]
      have hσ₁_le_y : σ₁ < 1 - u := by linarith [hu.2]
      have hbeta_u :
          betaPDFReal a b u = (1 / beta a b) * u ^ (a - 1) * (1 - u) ^ (b - 1) := by
        rw [betaPDFReal, ite_eq_left ⟨hu0, hu1⟩]
      have ha_pow : c₀ ≤ u ^ (a - 1) :=
        beta_pow_left_lower_bound hu.1.le hu1.le
      have hb_pow : 1 ≤ (1 - u) ^ (b - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy_pos hy_le (sub_nonpos.mpr hb1)
      have hcv_ge : (1 - u) ^ 2 * σ₂ ^ 2 ≤ (condVar σ₁ σ₂ u : ℝ) := by
        rw [coe_condVar]
        nlinarith [sq_nonneg u, sq_nonneg σ₁]
      have hcv_le : (condVar σ₁ σ₂ u : ℝ) ≤ (1 - u) ^ 2 * (1 + σ₂ ^ 2) := by
        rw [coe_condVar]
        have hu_sq : u ^ 2 ≤ 1 := by nlinarith [hu0, hu1]
        have hσ₁_sq : σ₁ ^ 2 ≤ (1 - u) ^ 2 := by nlinarith [hσ₁_pos, hσ₁_le_y]
        nlinarith [sq_nonneg σ₁]
      have hsqrt_le :
          Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)) ≤
            Real.sqrt (2 * π * (1 + σ₂ ^ 2)) * (1 - u) := by
        calc
          Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ))
            ≤ Real.sqrt (2 * π * ((1 - u) ^ 2 * (1 + σ₂ ^ 2))) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcv_le (by positivity))
          _ = Real.sqrt ((2 * π * (1 + σ₂ ^ 2)) * (1 - u) ^ 2) := by ring_nf
          _ = Real.sqrt (2 * π * (1 + σ₂ ^ 2)) * Real.sqrt ((1 - u) ^ 2) :=
                Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (2 * π * (1 + σ₂ ^ 2)) * (1 - u) := by
                rw [Real.sqrt_sq hy_pos.le]
      have hcv_pos : 0 < (condVar σ₁ σ₂ u : ℝ) :=
        lt_of_lt_of_le (by positivity) hcv_ge
      have hinv_ge :
          (Real.sqrt (2 * π * (1 + σ₂ ^ 2)))⁻¹ * (1 - u)⁻¹ ≤
            (Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ := by
        have h1 := inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
        rwa [mul_inv_rev, mul_comm (1 - u)⁻¹ _] at h1
      have hmean_sq :
          (μ₁ - (u * μ₁ + (1 - u) * μ₂)) ^ 2 = (1 - u) ^ 2 * (μ₁ - μ₂) ^ 2 := by ring
      have hexp_arg :
          -((μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2)) ≤
            -(μ₁ - (u * μ₁ + (1 - u) * μ₂)) ^ 2 / (2 * (condVar σ₁ σ₂ u : ℝ)) := by
        rw [neg_div, neg_le_neg_iff, hmean_sq]
        have hden : 2 * ((1 - u) ^ 2 * σ₂ ^ 2) ≤ 2 * (condVar σ₁ σ₂ u : ℝ) := by
          linarith
        have h1 :
            (1 - u) ^ 2 * (μ₁ - μ₂) ^ 2 / (2 * (condVar σ₁ σ₂ u : ℝ)) ≤
              (1 - u) ^ 2 * (μ₁ - μ₂) ^ 2 / (2 * ((1 - u) ^ 2 * σ₂ ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have h2 :
            (1 - u) ^ 2 * (μ₁ - μ₂) ^ 2 / (2 * ((1 - u) ^ 2 * σ₂ ^ 2)) =
              (μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2) := by
          have hy2 : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 hy_pos.ne'
          field_simp
        linarith
      have hexp_ge :
          Real.exp (-((μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2))) ≤
            Real.exp (-(μ₁ - (u * μ₁ + (1 - u) * μ₂)) ^ 2 /
              (2 * (condVar σ₁ σ₂ u : ℝ))) :=
        Real.exp_le_exp.mpr hexp_arg
      have hgauss_ge :
          (Real.sqrt (2 * π * (1 + σ₂ ^ 2)))⁻¹ *
              Real.exp (-((μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2))) * (1 - u)⁻¹ ≤
            gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) μ₁ := by
        rw [gaussianPDFReal_def]
        have hinv_nn : 0 ≤ (Real.sqrt (2 * π * (1 + σ₂ ^ 2)))⁻¹ * (1 - u)⁻¹ := by
          positivity
        calc
          (Real.sqrt (2 * π * (1 + σ₂ ^ 2)))⁻¹ *
                Real.exp (-((μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2))) * (1 - u)⁻¹
            = ((Real.sqrt (2 * π * (1 + σ₂ ^ 2)))⁻¹ * (1 - u)⁻¹) *
                Real.exp (-((μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2))) := by ring
          _ ≤ (Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ *
                Real.exp (-(μ₁ - (u * μ₁ + (1 - u) * μ₂)) ^ 2 /
                  (2 * (condVar σ₁ σ₂ u : ℝ))) :=
              mul_le_mul hinv_ge hexp_ge (Real.exp_nonneg _)
                (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hbeta_ge : (1 / beta a b) * c₀ ≤ betaPDFReal a b u := by
        rw [hbeta_u]
        have h1 : (1 / beta a b) * c₀ ≤ (1 / beta a b) * u ^ (a - 1) :=
          mul_le_mul_of_nonneg_left ha_pow (by positivity)
        have h2 : 0 ≤ (1 / beta a b) * u ^ (a - 1) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg hu0.le _)
        calc
          (1 / beta a b) * c₀ ≤ (1 / beta a b) * u ^ (a - 1) := h1
          _ = (1 / beta a b) * u ^ (a - 1) * 1 := (mul_one _).symm
          _ ≤ (1 / beta a b) * u ^ (a - 1) * (1 - u) ^ (b - 1) :=
              mul_le_mul_of_nonneg_left hb_pow h2
      have hgauss_nn :
          0 ≤ (Real.sqrt (2 * π * (1 + σ₂ ^ 2)))⁻¹ *
            Real.exp (-((μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2))) * (1 - u)⁻¹ := by
        positivity
      calc
        C * (1 - u)⁻¹
          = ((1 / beta a b) * c₀) *
              ((Real.sqrt (2 * π * (1 + σ₂ ^ 2)))⁻¹ *
                Real.exp (-((μ₁ - μ₂) ^ 2 / (2 * σ₂ ^ 2))) * (1 - u)⁻¹) := by
              dsimp only [C]; ring
        _ ≤ betaPDFReal a b u *
              gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) μ₁ :=
              mul_le_mul hbeta_ge hgauss_ge hgauss_nn
                (TauCeti.Probability.betaPDFReal_nonneg ha hb0 u)
    have hcont_inv : ContinuousOn (fun u : ℝ ↦ C * (1 - u)⁻¹) (Icc (1 / 2) (1 - σ₁)) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (by fun_prop) ?_)
      intro u hu
      linarith [hu.2, hσ₁_pos]
    have hint_inv : IntegrableOn (fun u : ℝ ↦ C * (1 - u)⁻¹) S :=
      (hcont_inv.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hmono : ∫ u in S, C * (1 - u)⁻¹ ≤ ∫ u in S, f u :=
      setIntegral_mono_on hint_inv hf_int.integrableOn measurableSet_Ioo hpt
    have hval : ∫ u in S, C * (1 - u)⁻¹ = C * (Real.log (1 / 2) - Real.log σ₁) := by
      have hle1 : (1 / 2 : ℝ) ≤ 1 - σ₁ := by linarith
      rw [show S = Ioo (1 / 2 : ℝ) (1 - σ₁) from rfl, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hle1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun y : ℝ ↦ y⁻¹) 1]
      norm_num only
      rw [show (1 : ℝ) - (1 - σ₁) = σ₁ by ring,
        integral_inv_of_pos hσ₁_pos (by norm_num),
        Real.log_div (by norm_num) hσ₁_pos.ne']
    linarith [hval, hmono, hle_set]
  have hlim :
      Tendsto (fun σ₁ : ℝ ↦ C * (Real.log (1 / 2) - Real.log σ₁)) (𝓝[>] 0) atTop := by
    have hlog :
        Tendsto (fun σ₁ : ℝ ↦ Real.log (1 / 2) - Real.log σ₁) (𝓝[>] 0) atTop := by
      simpa [sub_eq_add_neg, add_comm] using
        (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero).atTop_add
          (tendsto_const_nhds (x := Real.log (1 / 2)))
    exact hlog.const_mul_atTop hC_pos
  exact tendsto_atTop_mono' (𝓝[>] 0) hbound hlim

/-- For any `a, b, σ₂ > 0` and `x₀ : ℝ`, `g2m2Density μ₁ μ₂ σ₁ σ₂ a b x₀`
admits a uniform positive lower bound over all `σ₁ ∈ (0, 1)`. -/
theorem g2m2Density_uniform_pos_lower_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (μ₁ μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (x₀ : ℝ) :
    ∃ δ > 0, ∀ σ₁ ∈ Ioo (0 : ℝ) 1,
      δ ≤ g2m2Density μ₁ μ₂ σ₁ σ₂ a b x₀ := by
  let _ := isProbabilityMeasureBeta ha hb
  let c₁ : ℝ := (Real.sqrt (2 * π * (1 + σ₂ ^ 2)))⁻¹ *
    Real.exp (-((|x₀| + |μ₁| + |μ₂|) ^ 2 / (2 * (σ₂ ^ 2 / 16))))
  have hc₁_pos : 0 < c₁ := by positivity
  let S : Set ℝ := Icc (1 / 4 : ℝ) (3 / 4)
  have hS_pos : 0 < (betaMeasure a b).real S := by
    have hmem : (1 / 2 : ℝ) ∈ (betaMeasure a b).support := by
      rw [TauCeti.Probability.support_betaMeasure ha hb]
      norm_num
    have hopen : 0 < betaMeasure a b (Ioo (1 / 4) (3 / 4)) :=
      (Measure.mem_support_iff_forall (1 / 2)).mp hmem (Ioo (1 / 4) (3 / 4))
        (isOpen_Ioo.mem_nhds (by norm_num))
    have hle : betaMeasure a b (Ioo (1 / 4) (3 / 4)) ≤ betaMeasure a b S :=
      measure_mono Ioo_subset_Icc_self
    have hS_lt : betaMeasure a b S ≠ ⊤ := measure_ne_top _ _
    exact ENNReal.toReal_pos (lt_of_lt_of_le hopen hle).ne' hS_lt
  refine ⟨c₁ * (betaMeasure a b).real S, mul_pos hc₁_pos hS_pos, fun σ₁ hσ₁ ↦ ?_⟩
  have hσ₁_pos : 0 < σ₁ := hσ₁.1
  have hσ₁_lt : σ₁ < 1 := hσ₁.2
  have hint_g :
      Integrable (fun u ↦
          gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x₀)
        (betaMeasure a b) :=
    integrable_gaussianPDFReal_cond_betaMeasure ha hb hσ₁_pos hσ₂ x₀
  have hpt : ∀ u ∈ S,
      c₁ ≤ gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x₀ := by
    intro u hu
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1u : 1 / 4 ≤ 1 - u := by linarith [hu.2]
    have hcv_ge : σ₂ ^ 2 / 16 ≤ (condVar σ₁ σ₂ u : ℝ) := by
      rw [coe_condVar]
      have hsq : 1 / 16 ≤ (1 - u) ^ 2 := by nlinarith
      nlinarith [sq_nonneg u, sq_nonneg σ₁, sq_nonneg σ₂]
    have hcv_le : (condVar σ₁ σ₂ u : ℝ) ≤ 1 + σ₂ ^ 2 := by
      have h := condVar_le_add (σ₁ := σ₁) (σ₂ := σ₂) hu01
      have hσ₁_sq : σ₁ ^ 2 ≤ 1 := by nlinarith
      linarith
    have hmean : |x₀ - (u * μ₁ + (1 - u) * μ₂)| ≤ |x₀| + |μ₁| + |μ₂| := by
      have huabs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu01.1], hu01.2⟩
      have h1uabs : |1 - u| ≤ 1 := abs_le.mpr ⟨by linarith [hu01.2], by linarith [hu01.1]⟩
      calc
        |x₀ - (u * μ₁ + (1 - u) * μ₂)|
          ≤ |x₀| + |u * μ₁ + (1 - u) * μ₂| := abs_sub _ _
        _ ≤ |x₀| + (|u| * |μ₁| + |1 - u| * |μ₂|) := by
            gcongr
            simpa [abs_mul] using abs_add_le (u * μ₁) ((1 - u) * μ₂)
        _ ≤ |x₀| + (1 * |μ₁| + 1 * |μ₂|) := by gcongr
        _ = |x₀| + |μ₁| + |μ₂| := by ring
    have hsq : (x₀ - (u * μ₁ + (1 - u) * μ₂)) ^ 2 ≤ (|x₀| + |μ₁| + |μ₂|) ^ 2 := by
      rw [← sq_abs (x₀ - (u * μ₁ + (1 - u) * μ₂))]
      gcongr
    have hexp :
        Real.exp (-((|x₀| + |μ₁| + |μ₂|) ^ 2 / (2 * (σ₂ ^ 2 / 16)))) ≤
          Real.exp (-(x₀ - (u * μ₁ + (1 - u) * μ₂)) ^ 2 /
            (2 * (condVar σ₁ σ₂ u : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_le_neg_iff]
      have hden_pos : 0 < 2 * (σ₂ ^ 2 / 16) := by positivity
      exact div_le_div₀ (by positivity) hsq hden_pos (by linarith)
    have hcv_pos : 0 < (condVar σ₁ σ₂ u : ℝ) :=
      lt_of_lt_of_le (by positivity) hcv_ge
    have hinv :
        (Real.sqrt (2 * π * (1 + σ₂ ^ 2)))⁻¹ ≤
          (Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ := by
      refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul_of_nonneg_left hcv_le (by positivity)
    rw [gaussianPDFReal_def]
    exact mul_le_mul hinv hexp (Real.exp_nonneg _)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hmono_S :
      ∫ _u in S, c₁ ∂betaMeasure a b ≤
        ∫ u in S, gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x₀
          ∂betaMeasure a b :=
    setIntegral_mono_on (integrableOn_const) hint_g.integrableOn measurableSet_Icc hpt
  have hle_univ :
      ∫ u in S, gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x₀
          ∂betaMeasure a b ≤
        g2m2Density μ₁ μ₂ σ₁ σ₂ a b x₀ := by
    rw [g2m2Density_def]
    exact setIntegral_le_integral hint_g (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)
  have hconst_val : ∫ _u in S, c₁ ∂betaMeasure a b = c₁ * (betaMeasure a b).real S := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  linarith [hconst_val, hmono_S, hle_univ]

/-- When `c * (1 - p) ≤ 1`, placing the type-1 mean at an observation `x i₀` and letting
`σ₁ → 0⁺` drives the marginal log-likelihood to `+∞`. -/
theorem tendsto_g2m2LogLik_atTop_of_pure_end {N : ℕ} (i₀ : Fin N) (x : Fin N → ℝ)
    {c p : ℝ} (hc : 0 < c) (hp : p ∈ Ioo 0 1) (hb : c * (1 - p) ≤ 1)
    (μ₂ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    Tendsto (fun σ₁ ↦ g2m2LogLik (x i₀) μ₂ σ₁ σ₂ (c * p) (c * (1 - p)) x)
      (𝓝[>] 0) atTop := by
  have ha_pos : 0 < c * p := mul_pos hc hp.1
  have hb_pos : 0 < c * (1 - p) := mul_pos hc (sub_pos.mpr hp.2)
  have hdens_top :
      Tendsto (fun σ₁ ↦ g2m2Density (x i₀) μ₂ σ₁ σ₂ (c * p) (c * (1 - p)) (x i₀))
        (𝓝[>] 0) atTop :=
    tendsto_g2m2Density_at_mean_nhdsGT_zero ha_pos ⟨hb_pos, hb⟩ (x i₀) μ₂ hσ₂
  have hlog_top :
      Tendsto (fun σ₁ ↦
          Real.log (g2m2Density (x i₀) μ₂ σ₁ σ₂ (c * p) (c * (1 - p)) (x i₀)))
        (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hdens_top
  have hother :
      ∀ i : Fin N, ∃ δ > 0, ∀ σ₁ ∈ Ioo (0 : ℝ) 1,
        δ ≤ g2m2Density (x i₀) μ₂ σ₁ σ₂ (c * p) (c * (1 - p)) (x i) :=
    fun i ↦ g2m2Density_uniform_pos_lower_bound ha_pos hb_pos (x i₀) μ₂ hσ₂ (x i)
  choose δ hδ_pos hδ_le using hother
  let B : ℝ := ∑ i ∈ Finset.univ.erase i₀, Real.log (δ i)
  have hbound :
      (fun σ₁ ↦
          Real.log (g2m2Density (x i₀) μ₂ σ₁ σ₂ (c * p) (c * (1 - p)) (x i₀)) +
            B) ≤ᶠ[𝓝[>] 0]
        fun σ₁ ↦ g2m2LogLik (x i₀) μ₂ σ₁ σ₂ (c * p) (c * (1 - p)) x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ₁ hσ₁
    rw [g2m2LogLik_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    exact Real.log_le_log (hδ_pos i) (hδ_le i σ₁ hσ₁)
  exact tendsto_atTop_mono' (𝓝[>] 0) hbound
    (hlog_top.atTop_add (tendsto_const_nhds (x := B)))

/-- Symmetrically, when `c * p ≤ 1`, placing the type-2 mean at an observation `x i₀` and
letting `σ₂ → 0⁺` drives the marginal log-likelihood to `+∞`. -/
theorem tendsto_g2m2LogLik_atTop_of_pure_end_left {N : ℕ} (i₀ : Fin N) (x : Fin N → ℝ)
    {c p : ℝ} (hc : 0 < c) (hp : p ∈ Ioo 0 1) (ha : c * p ≤ 1)
    (μ₁ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) :
    Tendsto (fun σ₂ ↦ g2m2LogLik μ₁ (x i₀) σ₁ σ₂ (c * p) (c * (1 - p)) x)
      (𝓝[>] 0) atTop := by
  have hp' : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  have hb' : c * (1 - (1 - p)) ≤ 1 := by simpa [sub_sub_cancel] using ha
  have h := tendsto_g2m2LogLik_atTop_of_pure_end i₀ x hc hp' hb' μ₁ hσ₁
  refine h.congr fun σ₂ ↦ ?_
  rw [g2m2LogLik_swap]
  simp only [sub_sub_cancel]

/-- When `c * (1 - p) ≤ 1` and `N > 0`, the fixed-concentration marginal log-likelihood has no
upper bound (and hence no global maximum) over `(μ₁, μ₂) ∈ ℝ²` and `σ₁, σ₂ > 0`. -/
theorem not_bddAbove_g2m2LogLik_of_pure_end {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ)
    {c p : ℝ} (hc : 0 < c) (hp : p ∈ Ioo 0 1) (hb : c * (1 - p) ≤ 1) :
    ¬ BddAbove (Set.range fun q : ℝ × ℝ × Ioi (0 : ℝ) × Ioi (0 : ℝ) ↦
      g2m2LogLik q.1 q.2.1 (q.2.2.1 : ℝ) (q.2.2.2 : ℝ) (c * p) (c * (1 - p)) x) := by
  rintro ⟨M, hM⟩
  let i₀ : Fin N := ⟨0, hN⟩
  have hlim := tendsto_g2m2LogLik_atTop_of_pure_end i₀ x hc hp hb 0 zero_lt_one
  have hev : ∀ᶠ σ₁ in 𝓝[>] (0 : ℝ),
      M + 1 ≤ g2m2LogLik (x i₀) 0 σ₁ 1 (c * p) (c * (1 - p)) x :=
    hlim.eventually_ge_atTop (M + 1)
  obtain ⟨σ₁, hσ₁_ge, hσ₁_mem⟩ := (hev.and self_mem_nhdsWithin).exists
  have hle : g2m2LogLik (x i₀) 0 σ₁ 1 (c * p) (c * (1 - p)) x ≤ M :=
    hM ⟨(x i₀, 0, ⟨σ₁, hσ₁_mem⟩, ⟨1, zero_lt_one⟩), rfl⟩
  linarith

/-- For every `c > 0` and nonempty dataset `x : Fin N → ℝ`, allowing `p ∈ (0, 1)` to vary
freely leaves the fixed-concentration marginal log-likelihood unbounded above. -/
theorem not_bddAbove_g2m2LogLik_free_pi {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ)
    {c : ℝ} (hc : 0 < c) :
    ¬ BddAbove (Set.range fun
        q : ℝ × ℝ × Ioi (0 : ℝ) × Ioi (0 : ℝ) × Ioo (0 : ℝ) 1 ↦
      g2m2LogLik q.1 q.2.1 (q.2.2.1 : ℝ) (q.2.2.2.1 : ℝ)
        (c * (q.2.2.2.2 : ℝ)) (c * (1 - (q.2.2.2.2 : ℝ))) x) := by
  let p₀ : ℝ := 1 - min (1 / 2) (1 / c)
  have hmin_pos : 0 < min (1 / 2) (1 / c) := lt_min (by norm_num) (one_div_pos.mpr hc)
  have hmin_le_half : min (1 / 2) (1 / c) ≤ 1 / 2 := min_le_left _ _
  have hmin_le_inv : min (1 / 2) (1 / c) ≤ 1 / c := min_le_right _ _
  have hp₀ : p₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hb₀ : c * (1 - p₀) ≤ 1 := by
    have h1 : 1 - p₀ = min (1 / 2) (1 / c) := by dsimp [p₀]; ring
    rw [h1]
    calc
      c * min (1 / 2) (1 / c) ≤ c * (1 / c) := mul_le_mul_of_nonneg_left hmin_le_inv hc.le
      _ = 1 := mul_one_div_cancel hc.ne'
  intro hbdd
  refine not_bddAbove_g2m2LogLik_of_pure_end hN x hc hp₀ hb₀ ?_
  rcases hbdd with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨⟨μ₁, μ₂, σ₁, σ₂⟩, rfl⟩
  exact hM ⟨(μ₁, μ₂, σ₁, σ₂, ⟨p₀, hp₀⟩), rfl⟩

/-! ### Boundedness contrast (`b > 1` or `a > 1`) -/

/-- When `1 < b`, `0 < a`, and `σ₂ > 0` is fixed, the marginal density `g2m2Density` is uniformly
bounded above over all `μ₁, μ₂, σ₁, x : ℝ` by
`(beta a b)⁻¹ * (√(2 * π) * σ₂)⁻¹ * beta a (b - 1)`. -/
theorem g2m2Density_le_of_one_lt_right {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    (μ₁ μ₂ σ₁ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (x : ℝ) :
    g2m2Density μ₁ μ₂ σ₁ σ₂ a b x ≤
      (beta a b)⁻¹ * (√(2 * π) * σ₂)⁻¹ * beta a (b - 1) := by
  have hb_pos : 0 < b := by linarith
  let _ := isProbabilityMeasureBeta ha hb_pos
  have ha_sum : 0 < a + (0 : ℝ) := by simpa using ha
  have hb_sum : 0 < b + (-1 : ℝ) := by linarith
  have hint_rpow :
      Integrable
        (fun u : ℝ ↦ (√(2 * π) * σ₂)⁻¹ * (u ^ (0 : ℝ) * (1 - u) ^ (-1 : ℝ)))
        (betaMeasure a b) :=
    ((TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha hb_pos).2
      ⟨ha_sum, hb_sum⟩).const_mul _
  have hae_le :
      ∀ᵐ u ∂betaMeasure a b,
        gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x ≤
          (√(2 * π) * σ₂)⁻¹ * (u ^ (0 : ℝ) * (1 - u) ^ (-1 : ℝ)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a b] with u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hcv_ge : (1 - u) ^ 2 * σ₂ ^ 2 ≤ (condVar σ₁ σ₂ u : ℝ) := by
      rw [coe_condVar]
      nlinarith [sq_nonneg u, sq_nonneg σ₁]
    have hcv_pos : 0 < (condVar σ₁ σ₂ u : ℝ) :=
      lt_of_lt_of_le (by positivity) hcv_ge
    have hsqrt_ge :
        √(2 * π) * ((1 - u) * σ₂) ≤ √(2 * π * (condVar σ₁ σ₂ u : ℝ)) := by
      calc
        √(2 * π) * ((1 - u) * σ₂)
          = √(2 * π) * √(((1 - u) * σ₂) ^ 2) := by
              rw [Real.sqrt_sq (by positivity)]
        _ = √(2 * π * ((1 - u) * σ₂) ^ 2) := by
              rw [← Real.sqrt_mul (by positivity)]
        _ ≤ √(2 * π * (condVar σ₁ σ₂ u : ℝ)) := by
              refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
              simpa [mul_pow] using hcv_ge
    have hinv_le :
        (√(2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ ≤
          (√(2 * π) * σ₂)⁻¹ * (1 - u)⁻¹ := by
      have h1 := inv_anti₀ (by positivity) hsqrt_ge
      calc
        (√(2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹
          ≤ (√(2 * π) * ((1 - u) * σ₂))⁻¹ := h1
        _ = (√(2 * π) * σ₂)⁻¹ * (1 - u)⁻¹ := by
              rw [mul_inv_rev, mul_inv_rev]
              ring
    have hexp_le :
        Real.exp (-(x - (u * μ₁ + (1 - u) * μ₂)) ^ 2 /
          (2 * (condVar σ₁ σ₂ u : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    rw [gaussianPDFReal_def]
    calc
      (√(2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ *
            Real.exp (-(x - (u * μ₁ + (1 - u) * μ₂)) ^ 2 /
              (2 * (condVar σ₁ σ₂ u : ℝ)))
        ≤ (√(2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ * 1 := by gcongr
      _ ≤ (√(2 * π) * σ₂)⁻¹ * (1 - u)⁻¹ := by simpa using hinv_le
      _ = (√(2 * π) * σ₂)⁻¹ * (u ^ (0 : ℝ) * (1 - u) ^ (-1 : ℝ)) := by
            rw [Real.rpow_zero, one_mul, Real.rpow_neg_one]
  have hint_g :
      Integrable (fun u ↦ gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x)
        (betaMeasure a b) := by
    refine hint_rpow.mono' ?_ ?_
    · unfold gaussianPDFReal
      fun_prop
    · filter_upwards [hae_le] with u hu
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact hu
  have hmono := integral_mono_ae hint_g hint_rpow hae_le
  have hrhs :
      (∫ u, (√(2 * π) * σ₂)⁻¹ * (u ^ (0 : ℝ) * (1 - u) ^ (-1 : ℝ))
          ∂betaMeasure a b) =
        (beta a b)⁻¹ * (√(2 * π) * σ₂)⁻¹ * beta a (b - 1) := by
    rw [integral_const_mul,
      TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure ha hb_pos ha_sum hb_sum]
    simp only [add_zero, ← sub_eq_add_neg, div_eq_mul_inv]
    ring
  rw [g2m2Density_def]
  linarith [hmono, hrhs]

/-- Symmetrically, when `1 < a`, `0 < b`, and `σ₁ > 0` is fixed, the marginal density
`g2m2Density` is uniformly bounded above over all `μ₁, μ₂, σ₂, x : ℝ`. -/
theorem g2m2Density_le_of_one_lt_left {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (μ₁ μ₂ : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (σ₂ x : ℝ) :
    g2m2Density μ₁ μ₂ σ₁ σ₂ a b x ≤
      (beta b a)⁻¹ * (√(2 * π) * σ₁)⁻¹ * beta b (a - 1) := by
  rw [g2m2Density_swap]
  exact g2m2Density_le_of_one_lt_right hb ha μ₂ μ₁ σ₂ hσ₁ x

/-- When `1 < b`, `0 < a`, and `σ₂ > 0` is fixed, the marginal log-likelihood is uniformly
bounded above over all `μ₁, μ₂ : ℝ`, `σ₁ > 0`, and all datasets `x : Fin N → ℝ`. -/
theorem g2m2LogLik_le_of_one_lt_right {N : ℕ} (μ₁ μ₂ : ℝ) {σ₁ σ₂ a b : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (ha : 0 < a) (hb : 1 < b) (x : Fin N → ℝ) :
    g2m2LogLik μ₁ μ₂ σ₁ σ₂ a b x ≤
      (N : ℝ) * Real.log ((beta a b)⁻¹ * (√(2 * π) * σ₂)⁻¹ * beta a (b - 1)) := by
  have hb_pos : 0 < b := by linarith
  rw [g2m2LogLik_def]
  calc
    ∑ i : Fin N, Real.log (g2m2Density μ₁ μ₂ σ₁ σ₂ a b (x i))
      ≤ ∑ _i : Fin N,
          Real.log ((beta a b)⁻¹ * (√(2 * π) * σ₂)⁻¹ * beta a (b - 1)) := by
          refine Finset.sum_le_sum fun i _ ↦ Real.log_le_log ?_ ?_
          · exact g2m2Density_pos ha hb_pos hσ₁ hσ₂ (x i)
          · exact g2m2Density_le_of_one_lt_right ha hb μ₁ μ₂ σ₁ hσ₂ (x i)
    _ = (N : ℝ) * Real.log ((beta a b)⁻¹ * (√(2 * π) * σ₂)⁻¹ * beta a (b - 1)) := by
          simp

end Papers.arxiv_2611_21863

end
