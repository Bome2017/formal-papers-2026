module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import Papers.arxiv_2606_31455.ContinuousApprox
public import Papers.arxiv_2606_31455.ContinuousDistributions

import TauCeti.Probability.Independence.InfinitePi

/-!
# Continuous-Time FGM Renewal and Moran--Downton Availability Instantiations (`arXiv:2606.31455`)

Formalizes the continuous-time model instantiations in Section 6.4 (`\label{subsec:cont-approx}`,
lines 2489--2605) of Leonidas Kordalis and Samis Trevezas, *"Discrete time-multidimensional
renewal theory and applications"* (`arXiv:2606.31455`, `main.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`:

- `fgmRenewalMeasure`, `contRenewalFunc_fgm_eq_renewalIntegral`,
  `gridRenewalFunc_fgm_eq_convInv_mul`, `gridRenewalFunc_fgm_le_contRenewalFunc`,
  `ae_tendsto_contMultiCount_diag_div_fgm`, `tendsto_contRenewalFunc_diag_div_fgm`: canonical
  infinite-product i.i.d.\ process with `fgmExpNNRealMeasure` increments (`\label{def:fgm-exp}`)
  and instantiation of Hunter's integral equation, grid discretization `\eqref{eq:Mh-solution}`,
  and diagonal strong law $\lim_{t \to \infty} M(t,t)/t = \min\{\lambda_1, \lambda_2\} =
  (\max\{\lambda_1^{-1}, \lambda_2^{-1}\})^{-1}$.
- `fgmGridStep`, `fgmIllustRhoMemIcc`, `gridRenewalFunc_fgm_step_eq_convInv_mul`,
  `tendsto_contRenewalFunc_diag_div_fgm_1_1`, `tendsto_contRenewalFunc_diag_div_fgm_5_4`,
  `tendsto_contRenewalFunc_diag_div_fgm_6_7`: concrete Section 6.4 instantiations for grid step
  $h_1 = h_2 = 0.01$, $\rho \in \{-0.8, 0, 0.8\}$, and $(\lambda_1, \lambda_2) \in
  \{(1, 1), (5, 4), (6, 7)\}$ (`fig:renewal-limit1`--`fig:renewal-limit3`).
- `moranDowntonAltRenewalMeasure`, `contPointAvailability_moranDownton_eq_renewalIntegral`,
  `existsUnique_gridAvailabilityApprox_moranDownton`,
  `existsUnique_gridAvailabilityApprox_moranDownton_step`: parametric infinite-product alternating
  renewal realization with independent `moranDowntonNNRealMeasure` up- and down-time increments
  (`tab:avail-mc`, step $h = 0.01$).

## Source correspondence

- `\label{subsec:cont-approx}` (L2489--2532), `fig:renewal-limit1`--`fig:renewal-limit3`:
  `fgmRenewalMeasure`, `contRenewalFunc_fgm_eq_renewalIntegral`,
  `gridRenewalFunc_fgm_eq_convInv_mul`, `gridRenewalFunc_fgm_le_contRenewalFunc`,
  `ae_tendsto_contMultiCount_diag_div_fgm`, `tendsto_contRenewalFunc_diag_div_fgm`,
  `fgmGridStep`, `gridRenewalFunc_fgm_step_eq_convInv_mul`,
  `tendsto_contRenewalFunc_diag_div_fgm_1_1`, `tendsto_contRenewalFunc_diag_div_fgm_5_4`,
  `tendsto_contRenewalFunc_diag_div_fgm_6_7`.
- `\label{subsec:cont-approx}` (L2581--2605), `tab:avail-mc`: `moranDowntonAltRenewalMeasure`,
  `contPointAvailability_moranDownton_eq_renewalIntegral`,
  `existsUnique_gridAvailabilityApprox_moranDownton`,
  `existsUnique_gridAvailabilityApprox_moranDownton_step` (note that `main.tex:2586-2605` omits the
  numerical parameter values $(\lambda_1, \lambda_2, \rho)$ for `tab:avail-mc`, so the continuous
  Moran--Downton alternating-renewal availability model is instantiated parametrically over
  arbitrary admissible rates and dependence parameters).
-/

public section

namespace Papers.arxiv_2606_31455

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

section FGMContinuousRenewal

/-- Canonical infinite-product probability space realizing an i.i.d.\ continuous-time bivariate
renewal sequence on $\mathbb{R}_+^2$ with Farlie--Gumbel--Morgenstern bivariate exponential
increments (`\label{def:fgm-exp}`, `\label{subsec:cont-approx}`). -/
noncomputable def fgmRenewalMeasure (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    Measure (ℕ → Fin 2 → ℝ≥0) :=
  have : IsProbabilityMeasure (fgmExpNNRealMeasure lam₁ lam₂ rho) :=
    isProbabilityMeasure_fgmExpNNRealMeasure h₁ h₂ hrho
  Measure.infinitePi fun _ : ℕ ↦ fgmExpNNRealMeasure lam₁ lam₂ rho

/-- Definitional unfolding of `fgmRenewalMeasure`. -/
theorem fgmRenewalMeasure_def (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho =
      have : IsProbabilityMeasure (fgmExpNNRealMeasure lam₁ lam₂ rho) :=
        isProbabilityMeasure_fgmExpNNRealMeasure h₁ h₂ hrho
      Measure.infinitePi fun _ : ℕ ↦ fgmExpNNRealMeasure lam₁ lam₂ rho :=
  (rfl)

/-- Probability-measure instance on `fgmRenewalMeasure`. -/
instance instIsProbabilityMeasureFGMRenewalMeasure {lam₁ lam₂ rho : ℝ}
    {h₁ : 0 < lam₁} {h₂ : 0 < lam₂} {hrho : rho ∈ Set.Icc (-1 : ℝ) 1} :
    IsProbabilityMeasure (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) := by
  have : IsProbabilityMeasure (fgmExpNNRealMeasure lam₁ lam₂ rho) :=
    isProbabilityMeasure_fgmExpNNRealMeasure h₁ h₂ hrho
  rw [fgmRenewalMeasure_def]
  infer_instance

/-- Marginal distribution of the $n$-th FGM increment under `fgmRenewalMeasure`. -/
@[simp]
theorem fgmRenewalMeasure_map_eval (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho).map (fun ω ↦ ω n) =
      fgmExpNNRealMeasure lam₁ lam₂ rho := by
  have : IsProbabilityMeasure (fgmExpNNRealMeasure lam₁ lam₂ rho) :=
    isProbabilityMeasure_fgmExpNNRealMeasure h₁ h₂ hrho
  rw [fgmRenewalMeasure_def, Measure.infinitePi_map_eval]

/-- Coordinate evaluation sequence is i.i.d.\ under `fgmRenewalMeasure`. -/
theorem iIndepFun_fgmRenewalMeasure (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    iIndepFun (fun n (ω : ℕ → Fin 2 → ℝ≥0) ↦ ω n)
      (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) := by
  have : IsProbabilityMeasure (fgmExpNNRealMeasure lam₁ lam₂ rho) :=
    isProbabilityMeasure_fgmExpNNRealMeasure h₁ h₂ hrho
  rw [fgmRenewalMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- All coordinate increments are identically distributed under `fgmRenewalMeasure`. -/
theorem identDistrib_fgmRenewalMeasure (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    IdentDistrib (fun ω : ℕ → Fin 2 → ℝ≥0 ↦ ω n) (fun ω ↦ ω 0)
      (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
      (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) := by
  have : IsProbabilityMeasure (fgmExpNNRealMeasure lam₁ lam₂ rho) :=
    isProbabilityMeasure_fgmExpNNRealMeasure h₁ h₂ hrho
  rw [fgmRenewalMeasure_def]
  exact Measure.identDistrib_eval_infinitePi (fgmExpNNRealMeasure lam₁ lam₂ rho) n 0

/-- Under `fgmRenewalMeasure`, the origin event `{ω | ω 0 = 0}` has probability `0`. -/
theorem probReal_fgmRenewalMeasure_zero (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho).real {ω : ℕ → Fin 2 → ℝ≥0 | ω 0 = 0} = 0 := by
  have hmap : ({ω : ℕ → Fin 2 → ℝ≥0 | ω 0 = 0} : Set _) = (fun ω ↦ ω 0) ⁻¹' {0} := rfl
  rw [hmap,
    ← MeasureTheory.map_measureReal_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
    fgmRenewalMeasure_map_eval, probReal_fgmExpNNRealMeasure_zero]

/-- Under `fgmRenewalMeasure`, $\mathbb{P}(X_0 = 0_2) < 1$. -/
theorem probReal_fgmRenewalMeasure_zero_lt_one (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho).real {ω : ℕ → Fin 2 → ℝ≥0 | ω 0 = 0} < 1 := by
  rw [probReal_fgmRenewalMeasure_zero]
  exact zero_lt_one

/-- Each coordinate of `ω 0` is integrable under `fgmRenewalMeasure`. -/
theorem integrable_coord_fgmRenewalMeasure (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (i : Fin 2) :
    Integrable (fun ω : ℕ → Fin 2 → ℝ≥0 ↦ (ω 0 i : ℝ))
      (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) := by
  have hmeas : Measurable (fun x : Fin 2 → ℝ≥0 ↦ (x i : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_pi_apply i)
  have hint : Integrable (fun x : Fin 2 → ℝ≥0 ↦ (x i : ℝ))
      ((fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho).map (fun ω ↦ ω 0)) := by
    rw [fgmRenewalMeasure_map_eval]
    exact integrable_coord_fgmExpNNRealMeasure h₁ h₂ hrho i
  exact (integrable_map_measure hmeas.aestronglyMeasurable
    (measurable_pi_apply (0 : ℕ)).aemeasurable).mp hint

/-- First coordinate expectation $\mu_1 = \lambda_1^{-1}$ under `fgmRenewalMeasure`. -/
theorem integral_coord_zero_fgmRenewalMeasure (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ ω : ℕ → Fin 2 → ℝ≥0, (ω 0 0 : ℝ)
      ∂(fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) = lam₁⁻¹ := by
  have hmeas : Measurable (fun x : Fin 2 → ℝ≥0 ↦ (x 0 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_pi_apply 0)
  calc ∫ ω : ℕ → Fin 2 → ℝ≥0, (ω 0 0 : ℝ)
        ∂(fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
      = ∫ x : Fin 2 → ℝ≥0, (x 0 : ℝ)
          ∂((fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho).map (fun ω ↦ ω 0)) := by
          rw [integral_map (measurable_pi_apply (0 : ℕ)).aemeasurable
            hmeas.aestronglyMeasurable]
    _ = lam₁⁻¹ := by
          rw [fgmRenewalMeasure_map_eval]
          exact integral_coord_zero_fgmExpNNRealMeasure h₁ h₂ hrho

/-- Second coordinate expectation $\mu_2 = \lambda_2^{-1}$ under `fgmRenewalMeasure`. -/
theorem integral_coord_one_fgmRenewalMeasure (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ ω : ℕ → Fin 2 → ℝ≥0, (ω 0 1 : ℝ)
      ∂(fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) = lam₂⁻¹ := by
  have hmeas : Measurable (fun x : Fin 2 → ℝ≥0 ↦ (x 1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_pi_apply 1)
  calc ∫ ω : ℕ → Fin 2 → ℝ≥0, (ω 0 1 : ℝ)
        ∂(fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
      = ∫ x : Fin 2 → ℝ≥0, (x 1 : ℝ)
          ∂((fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho).map (fun ω ↦ ω 0)) := by
          rw [integral_map (measurable_pi_apply (0 : ℕ)).aemeasurable
            hmeas.aestronglyMeasurable]
    _ = lam₂⁻¹ := by
          rw [fgmRenewalMeasure_map_eval]
          exact integral_coord_one_fgmExpNNRealMeasure h₁ h₂ hrho

/-- Hunter's bivariate renewal integral equation `\eqref{eq:renewal-integral}` instantiated for the
FGM bivariate exponential renewal process (`\label{subsec:cont-approx}`, `\label{def:fgm-exp}`). -/
theorem contRenewalFunc_fgm_eq_renewalIntegral (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) (x : Fin 2 → ℝ≥0) :
    contRenewalFunc (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) (fun n ω ↦ ω n) x =
      contCDF (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) (fun ω ↦ ω 0) x +
        bivStieltjesConv
          (contRenewalFunc (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) (fun n ω ↦ ω n))
          (fgmExpNNRealMeasure lam₁ lam₂ rho) x := by
  have heq := contRenewalFunc_eq_renewalIntegral
    (iIndepFun_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
    (identDistrib_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
    measurable_pi_apply (probReal_fgmRenewalMeasure_zero_lt_one lam₁ lam₂ rho h₁ h₂ hrho) x
  simpa only [fgmRenewalMeasure_map_eval] using heq

/-- Discretized renewal equation solution $M_{h_{1:2}} = (e_0 - f_{h_{1:2}})^{(-1)} * F_{h_{1:2}}$
(`\eqref{eq:Mh-solution}`) instantiated for the FGM bivariate exponential model. -/
theorem gridRenewalFunc_fgm_eq_convInv_mul (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1)
    {s₁ s₂ : ℝ≥0} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    gridRenewalFunc (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) (fun n ω ↦ ω n) s₁ s₂ =
      convInv (1 - gridCellPMF (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
          (fun ω ↦ ω 0) s₁ s₂) *
        gridCDF (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) (fun ω ↦ ω 0) s₁ s₂ :=
  gridRenewalFunc_eq_convInv_mul
    (iIndepFun_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
    (identDistrib_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
    measurable_pi_apply (probReal_fgmRenewalMeasure_zero_lt_one lam₁ lam₂ rho h₁ h₂ hrho) hs₁ hs₂

/-- Discretization lower bound $M_{h_{1:2}}(k) \le M(h_1 k_1, h_2 k_2)$ instantiated for the FGM
bivariate exponential model (`\label{subsec:cont-approx}`). -/
theorem gridRenewalFunc_fgm_le_contRenewalFunc (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1)
    {s₁ s₂ : ℝ≥0} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (k : Fin 2 → ℕ) :
    gridRenewalFunc (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) (fun n ω ↦ ω n) s₁ s₂ k ≤
      contRenewalFunc (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) (fun n ω ↦ ω n)
        (gridPoint s₁ s₂ k) :=
  gridRenewalFunc_le_contRenewalFunc
    (iIndepFun_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
    (identDistrib_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
    measurable_pi_apply (probReal_fgmRenewalMeasure_zero_lt_one lam₁ lam₂ rho h₁ h₂ hrho)
    hs₁ hs₂ k

/-- Almost-sure diagonal renewal rate limit for the FGM bivariate exponential model:
$\lim_{t \to \infty} N(t,t)/t = \min\{\lambda_1, \lambda_2\} = (\max\{\lambda_1^{-1},
\lambda_2^{-1}\})^{-1}$ almost surely (`\label{subsec:cont-approx}`, L2497--2511). -/
theorem ae_tendsto_contMultiCount_diag_div_fgm (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ ω ∂fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho,
      Tendsto (fun t : ℝ≥0 ↦ (contMultiCount (fun n ω' ↦ ω' n) ![t, t] ω : ℝ) / (t : ℝ))
        atTop (𝓝 (min lam₁ lam₂)) := by
  have hpos : ∀ i : Fin 2, 0 < ∫ ω : ℕ → Fin 2 → ℝ≥0, (ω 0 i : ℝ)
      ∂fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho := by
    intro i
    fin_cases i
    · change 0 < ∫ ω : ℕ → Fin 2 → ℝ≥0, (ω 0 0 : ℝ)
        ∂fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho
      rw [integral_coord_zero_fgmRenewalMeasure]
      exact inv_pos.mpr h₁
    · change 0 < ∫ ω : ℕ → Fin 2 → ℝ≥0, (ω 0 1 : ℝ)
        ∂fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho
      rw [integral_coord_one_fgmRenewalMeasure]
      exact inv_pos.mpr h₂
  have hlim := ae_tendsto_contMultiCount_diag_div
    (iIndepFun_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
    (identDistrib_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
    measurable_pi_apply (integrable_coord_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) hpos
  rwa [integral_coord_zero_fgmRenewalMeasure, integral_coord_one_fgmRenewalMeasure,
    inv_inv, inv_inv] at hlim

/-- Diagonal renewal function limit for the FGM bivariate exponential model:
$\lim_{t \to \infty} M(t,t)/t = \min\{\lambda_1, \lambda_2\} = (\max\{\lambda_1^{-1},
\lambda_2^{-1}\})^{-1}$ (`\label{subsec:cont-approx}`, L2497--2511). -/
theorem tendsto_contRenewalFunc_diag_div_fgm (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    Tendsto (fun t : ℝ≥0 ↦
        contRenewalFunc (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) (fun n ω ↦ ω n) ![t, t] /
          (t : ℝ))
      atTop (𝓝 (min lam₁ lam₂)) := by
  have hpos : ∀ i : Fin 2, 0 < ∫ ω : ℕ → Fin 2 → ℝ≥0, (ω 0 i : ℝ)
      ∂fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho := by
    intro i
    fin_cases i
    · change 0 < ∫ ω : ℕ → Fin 2 → ℝ≥0, (ω 0 0 : ℝ)
        ∂fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho
      rw [integral_coord_zero_fgmRenewalMeasure]
      exact inv_pos.mpr h₁
    · change 0 < ∫ ω : ℕ → Fin 2 → ℝ≥0, (ω 0 1 : ℝ)
        ∂fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho
      rw [integral_coord_one_fgmRenewalMeasure]
      exact inv_pos.mpr h₂
  have hlim := tendsto_contRenewalFunc_diag_div
    (iIndepFun_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
    (identDistrib_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho)
    measurable_pi_apply (integrable_coord_fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) hpos
  rwa [integral_coord_zero_fgmRenewalMeasure, integral_coord_one_fgmRenewalMeasure,
    inv_inv, inv_inv] at hlim

/-- Diagonal renewal function limit for the FGM bivariate exponential model in the
reciprocal-maximum form $\lim_{t \to \infty} M(t,t)/t = (\max\{\lambda_1^{-1},
\lambda_2^{-1}\})^{-1}$ (`\label{subsec:cont-approx}`, L2502--2506). -/
theorem tendsto_contRenewalFunc_diag_div_fgm_eq_inv_max (lam₁ lam₂ rho : ℝ)
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    Tendsto (fun t : ℝ≥0 ↦
        contRenewalFunc (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ hrho) (fun n ω ↦ ω n) ![t, t] /
          (t : ℝ))
      atTop (𝓝 ((max lam₁⁻¹ lam₂⁻¹)⁻¹)) := by
  have heq : min lam₁ lam₂ = (max lam₁⁻¹ lam₂⁻¹)⁻¹ := by
    simpa only [inv_inv] using min_inv_eq_inv_max (inv_pos.mpr h₁) (inv_pos.mpr h₂)
  exact heq ▸ tendsto_contRenewalFunc_diag_div_fgm lam₁ lam₂ rho h₁ h₂ hrho

end FGMContinuousRenewal

section FGMNumericalIllustration

/-- Discretization step size $h_1 = h_2 = 0.01$ used in Section 6.4 numerical experiments
(`main.tex:2491, 2588`). -/
noncomputable def fgmGridStep : ℝ≥0 := (1 / 100 : ℝ≥0)

/-- Definitional value of `fgmGridStep`. -/
theorem fgmGridStep_def : fgmGridStep = (1 / 100 : ℝ≥0) := (rfl)

/-- Positivity of `fgmGridStep`. -/
theorem fgmGridStep_pos : 0 < fgmGridStep := by
  rw [fgmGridStep_def]
  norm_num

/-- Real coercion `(fgmGridStep : ℝ) = 0.01`. -/
theorem fgmGridStep_coe : (fgmGridStep : ℝ) = 0.01 := by
  rw [fgmGridStep_def]
  norm_num

/-- Every dependence parameter $\rho \in \{-0.8, 0, 0.8\}$ lies in $[-1, 1]$
(`main.tex:2492`). -/
theorem fgmIllustRhoMemIcc {rho : ℝ} (hrho : rho ∈ ({-0.8, 0, 0.8} : Set ℝ)) :
    rho ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hrho with rfl | rfl | rfl <;> norm_num

/-- Section 6.4 grid discretization equation `\eqref{eq:Mh-solution}` at $h_1 = h_2 = 0.01$ for
$\rho \in \{-0.8, 0, 0.8\}$ (`main.tex:2490-2495`). -/
theorem gridRenewalFunc_fgm_step_eq_convInv_mul {lam₁ lam₂ rho : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) (hrho : rho ∈ ({-0.8, 0, 0.8} : Set ℝ)) :
    gridRenewalFunc
        (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ (fgmIllustRhoMemIcc hrho))
        (fun n ω ↦ ω n) fgmGridStep fgmGridStep =
      convInv (1 - gridCellPMF
          (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ (fgmIllustRhoMemIcc hrho))
          (fun ω ↦ ω 0) fgmGridStep fgmGridStep) *
        gridCDF (fgmRenewalMeasure lam₁ lam₂ rho h₁ h₂ (fgmIllustRhoMemIcc hrho))
          (fun ω ↦ ω 0) fgmGridStep fgmGridStep :=
  gridRenewalFunc_fgm_eq_convInv_mul lam₁ lam₂ rho h₁ h₂ (fgmIllustRhoMemIcc hrho)
    fgmGridStep_pos fgmGridStep_pos

/-- Parameter setting (i) $(\lambda_1, \lambda_2) = (1, 1)$, $\rho \in \{-0.8, 0, 0.8\}$
(`fig:renewal-limit1`, `main.tex:2493, 2516`): $M(t,t)/t \to 1$ independent of $\rho$. -/
theorem tendsto_contRenewalFunc_diag_div_fgm_1_1 {rho : ℝ}
    (hrho : rho ∈ ({-0.8, 0, 0.8} : Set ℝ)) :
    Tendsto (fun t : ℝ≥0 ↦
        contRenewalFunc
            (fgmRenewalMeasure 1 1 rho zero_lt_one zero_lt_one (fgmIllustRhoMemIcc hrho))
            (fun n ω ↦ ω n) ![t, t] /
          (t : ℝ))
      atTop (𝓝 (1 : ℝ)) := by
  simpa using tendsto_contRenewalFunc_diag_div_fgm 1 1 rho zero_lt_one zero_lt_one
    (fgmIllustRhoMemIcc hrho)

/-- Parameter setting (ii) $(\lambda_1, \lambda_2) = (5, 4)$, $\rho \in \{-0.8, 0, 0.8\}$
(`fig:renewal-limit2`, `main.tex:2494, 2523`): $M(t,t)/t \to \min\{5, 4\} = 4$ independent of
$\rho$. -/
theorem tendsto_contRenewalFunc_diag_div_fgm_5_4 {rho : ℝ}
    (hrho : rho ∈ ({-0.8, 0, 0.8} : Set ℝ)) :
    Tendsto (fun t : ℝ≥0 ↦
        contRenewalFunc
            (fgmRenewalMeasure 5 4 rho (by norm_num) (by norm_num) (fgmIllustRhoMemIcc hrho))
            (fun n ω ↦ ω n) ![t, t] /
          (t : ℝ))
      atTop (𝓝 (4 : ℝ)) := by
  have hlim := tendsto_contRenewalFunc_diag_div_fgm 5 4 rho (by norm_num) (by norm_num)
    (fgmIllustRhoMemIcc hrho)
  rwa [show min (5 : ℝ) 4 = 4 by norm_num] at hlim

/-- Parameter setting (iii) $(\lambda_1, \lambda_2) = (6, 7)$, $\rho \in \{-0.8, 0, 0.8\}$
(`fig:renewal-limit3`, `main.tex:2495, 2530`): $M(t,t)/t \to \min\{6, 7\} = 6$ independent of
$\rho$. -/
theorem tendsto_contRenewalFunc_diag_div_fgm_6_7 {rho : ℝ}
    (hrho : rho ∈ ({-0.8, 0, 0.8} : Set ℝ)) :
    Tendsto (fun t : ℝ≥0 ↦
        contRenewalFunc
            (fgmRenewalMeasure 6 7 rho (by norm_num) (by norm_num) (fgmIllustRhoMemIcc hrho))
            (fun n ω ↦ ω n) ![t, t] /
          (t : ℝ))
      atTop (𝓝 (6 : ℝ)) := by
  have hlim := tendsto_contRenewalFunc_diag_div_fgm 6 7 rho (by norm_num) (by norm_num)
    (fgmIllustRhoMemIcc hrho)
  rwa [show min (6 : ℝ) 7 = 6 by norm_num] at hlim

end FGMNumericalIllustration

section MoranDowntonContinuousAvailability

/-- Canonical infinite-product probability space realizing independent i.i.d.\ up-time and
down-time vectors on $\mathbb{R}_+^2$ distributed as `moranDowntonNNRealMeasure`
(`\label{subsec:cont-approx}`, `tab:avail-mc`). -/
noncomputable def moranDowntonAltRenewalMeasure
    (lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD : ℝ)
    (hU₁ : 0 < lamU₁) (hU₂ : 0 < lamU₂) (hrhoU0 : 0 ≤ rhoU) (hrhoU1 : rhoU < 1)
    (hD₁ : 0 < lamD₁) (hD₂ : 0 < lamD₂) (hrhoD0 : 0 ≤ rhoD) (hrhoD1 : rhoD < 1) :
    Measure (ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0)) :=
  let _ : IsProbabilityMeasure (moranDowntonNNRealMeasure lamU₁ lamU₂ rhoU) :=
    isProbabilityMeasure_moranDowntonNNRealMeasure hU₁ hU₂ hrhoU0 hrhoU1
  let _ : IsProbabilityMeasure (moranDowntonNNRealMeasure lamD₁ lamD₂ rhoD) :=
    isProbabilityMeasure_moranDowntonNNRealMeasure hD₁ hD₂ hrhoD0 hrhoD1
  Measure.infinitePi fun _ : ℕ ↦
    (moranDowntonNNRealMeasure lamU₁ lamU₂ rhoU).prod
      (moranDowntonNNRealMeasure lamD₁ lamD₂ rhoD)

/-- Definitional unfolding of `moranDowntonAltRenewalMeasure`. -/
theorem moranDowntonAltRenewalMeasure_def
    (lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD : ℝ)
    (hU₁ : 0 < lamU₁) (hU₂ : 0 < lamU₂) (hrhoU0 : 0 ≤ rhoU) (hrhoU1 : rhoU < 1)
    (hD₁ : 0 < lamD₁) (hD₂ : 0 < lamD₂) (hrhoD0 : 0 ≤ rhoD) (hrhoD1 : rhoD < 1) :
    moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
        hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1 =
      have _ : IsProbabilityMeasure (moranDowntonNNRealMeasure lamU₁ lamU₂ rhoU) :=
        isProbabilityMeasure_moranDowntonNNRealMeasure hU₁ hU₂ hrhoU0 hrhoU1
      have _ : IsProbabilityMeasure (moranDowntonNNRealMeasure lamD₁ lamD₂ rhoD) :=
        isProbabilityMeasure_moranDowntonNNRealMeasure hD₁ hD₂ hrhoD0 hrhoD1
      Measure.infinitePi fun _ : ℕ ↦
        (moranDowntonNNRealMeasure lamU₁ lamU₂ rhoU).prod
          (moranDowntonNNRealMeasure lamD₁ lamD₂ rhoD) :=
  (rfl)

/-- Probability-measure instance on `moranDowntonAltRenewalMeasure`. -/
instance instIsProbabilityMeasureMoranDowntonAltRenewalMeasure
    {lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD : ℝ}
    {hU₁ : 0 < lamU₁} {hU₂ : 0 < lamU₂} {hrhoU0 : 0 ≤ rhoU} {hrhoU1 : rhoU < 1}
    {hD₁ : 0 < lamD₁} {hD₂ : 0 < lamD₂} {hrhoD0 : 0 ≤ rhoD} {hrhoD1 : rhoD < 1} :
    IsProbabilityMeasure
      (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
        hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1) := by
  have := isProbabilityMeasure_moranDowntonNNRealMeasure hU₁ hU₂ hrhoU0 hrhoU1
  have := isProbabilityMeasure_moranDowntonNNRealMeasure hD₁ hD₂ hrhoD0 hrhoD1
  rw [moranDowntonAltRenewalMeasure_def]
  infer_instance

/-- Up-time marginal distribution of cycle `n` under `moranDowntonAltRenewalMeasure`. -/
@[simp]
theorem moranDowntonAltRenewalMeasure_map_fst
    (lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD : ℝ)
    (hU₁ : 0 < lamU₁) (hU₂ : 0 < lamU₂) (hrhoU0 : 0 ≤ rhoU) (hrhoU1 : rhoU < 1)
    (hD₁ : 0 < lamD₁) (hD₂ : 0 < lamD₂) (hrhoD0 : 0 ≤ rhoD) (hrhoD1 : rhoD < 1) (n : ℕ) :
    (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
        hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1).map (fun ω ↦ (ω n).1) =
      moranDowntonNNRealMeasure lamU₁ lamU₂ rhoU := by
  have := isProbabilityMeasure_moranDowntonNNRealMeasure hU₁ hU₂ hrhoU0 hrhoU1
  have := isProbabilityMeasure_moranDowntonNNRealMeasure hD₁ hD₂ hrhoD0 hrhoD1
  let P := moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
    hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1
  have hpi : Measurable (fun ω : ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) ↦ ω n) := measurable_pi_apply n
  have hUn : Measurable (fun ω : ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) ↦ (ω n).1) :=
    measurable_fst.comp hpi
  have heval : P.map (fun ω ↦ ω n) =
      (moranDowntonNNRealMeasure lamU₁ lamU₂ rhoU).prod
        (moranDowntonNNRealMeasure lamD₁ lamD₂ rhoD) := by
    dsimp [P]
    rw [moranDowntonAltRenewalMeasure_def, Measure.infinitePi_map_eval]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hUn hs]
  have hpre : ((fun ω : ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) ↦ (ω n).1) ⁻¹' s) =
      (fun ω ↦ ω n) ⁻¹' (s ×ˢ Set.univ) := by ext ω; simp
  rw [hpre, ← Measure.map_apply hpi (hs.prod MeasurableSet.univ), heval, Measure.prod_prod,
    measure_univ, mul_one]

/-- Independence across cycles under `moranDowntonAltRenewalMeasure`. -/
theorem iIndepFun_moranDowntonAltRenewalMeasure
    (lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD : ℝ)
    (hU₁ : 0 < lamU₁) (hU₂ : 0 < lamU₂) (hrhoU0 : 0 ≤ rhoU) (hrhoU1 : rhoU < 1)
    (hD₁ : 0 < lamD₁) (hD₂ : 0 < lamD₂) (hrhoD0 : 0 ≤ rhoD) (hrhoD1 : rhoD < 1) :
    iIndepFun (fun n (ω : ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0)) ↦ ω n)
      (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
        hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1) := by
  have := isProbabilityMeasure_moranDowntonNNRealMeasure hU₁ hU₂ hrhoU0 hrhoU1
  have := isProbabilityMeasure_moranDowntonNNRealMeasure hD₁ hD₂ hrhoD0 hrhoD1
  rw [moranDowntonAltRenewalMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Identical cycle distribution under `moranDowntonAltRenewalMeasure`. -/
theorem identDistrib_moranDowntonAltRenewalMeasure
    (lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD : ℝ)
    (hU₁ : 0 < lamU₁) (hU₂ : 0 < lamU₂) (hrhoU0 : 0 ≤ rhoU) (hrhoU1 : rhoU < 1)
    (hD₁ : 0 < lamD₁) (hD₂ : 0 < lamD₂) (hrhoD0 : 0 ≤ rhoD) (hrhoD1 : rhoD < 1) (n : ℕ) :
    IdentDistrib (fun ω : ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) ↦ ω n) (fun ω ↦ ω 0)
      (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
        hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
      (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
        hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1) := by
  have := isProbabilityMeasure_moranDowntonNNRealMeasure hU₁ hU₂ hrhoU0 hrhoU1
  have := isProbabilityMeasure_moranDowntonNNRealMeasure hD₁ hD₂ hrhoD0 hrhoD1
  rw [moranDowntonAltRenewalMeasure_def]
  exact Measure.identDistrib_eval_infinitePi _ n 0

/-- Under `moranDowntonAltRenewalMeasure`, the cycle duration has zero origin atom:
$\mathbb{P}(C_0 = 0_2) = 0 < 1$. -/
theorem probReal_cycleDur_moranDowntonAltRenewal_zero_lt_one
    (lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD : ℝ)
    (hU₁ : 0 < lamU₁) (hU₂ : 0 < lamU₂) (hrhoU0 : 0 ≤ rhoU) (hrhoU1 : rhoU < 1)
    (hD₁ : 0 < lamD₁) (hD₂ : 0 < lamD₂) (hrhoD0 : 0 ≤ rhoD) (hrhoD1 : rhoD < 1) :
    (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
        hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1).real
      {ω : ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) |
        contCycleDur (fun n ω' ↦ (ω' n).1) (fun n ω' ↦ (ω' n).2) 0 ω = 0} < 1 := by
  let P := moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
    hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1
  have hsub : {ω : ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) |
        contCycleDur (fun n ω' ↦ (ω' n).1) (fun n ω' ↦ (ω' n).2) 0 ω = 0} ⊆
      {ω | (ω 0).1 = 0} := by
    intro ω hω
    change contCycleDur (fun n ω' ↦ (ω' n).1) (fun n ω' ↦ (ω' n).2) 0 ω = 0 at hω
    rw [contCycleDur_def] at hω
    change (ω 0).1 = 0
    funext i
    exact (add_eq_zero.mp (congrFun hω i)).1
  have hU0 : P.real {ω : ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) | (ω 0).1 = 0} = 0 := by
    have hpre : {ω : ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) | (ω 0).1 = 0} =
        (fun ω ↦ (ω 0).1) ⁻¹' {0} := rfl
    have hmeas : Measurable (fun ω : ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) ↦ (ω 0).1) :=
      measurable_fst.comp (measurable_pi_apply (0 : ℕ))
    rw [hpre, ← MeasureTheory.map_measureReal_apply hmeas (measurableSet_singleton 0),
      moranDowntonAltRenewalMeasure_map_fst, probReal_moranDowntonNNRealMeasure_zero]
  have hzero : P.real {ω : ℕ → (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) |
      contCycleDur (fun n ω' ↦ (ω' n).1) (fun n ω' ↦ (ω' n).2) 0 ω = 0} ≤ 0 := by
    simpa [hU0] using measureReal_mono (μ := P) hsub
  exact lt_of_le_of_lt hzero zero_lt_one

/-- Continuous-time alternating-renewal availability integral equation `\eqref{eq:avail-cont}`
instantiated parametrically on `moranDowntonAltRenewalMeasure` (`tab:avail-mc`). -/
theorem contPointAvailability_moranDownton_eq_renewalIntegral
    (lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD : ℝ)
    (hU₁ : 0 < lamU₁) (hU₂ : 0 < lamU₂) (hrhoU0 : 0 ≤ rhoU) (hrhoU1 : rhoU < 1)
    (hD₁ : 0 < lamD₁) (hD₂ : 0 < lamD₂) (hrhoD0 : 0 ≤ rhoD) (hrhoD1 : rhoD < 1)
    (x : Fin 2 → ℝ≥0) :
    contPointAvailability
        (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
          hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
        (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) x =
      contUpSurvival
          (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
            hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
          (fun n ω ↦ (ω n).1) x +
        bivStieltjesConv
          (contPointAvailability
            (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
              hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
            (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2))
          ((moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
              hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1).map
            (contCycleDur (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) 0)) x :=
  contPointAvailability_eq_renewalIntegral
    (iIndepFun_moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
      hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
    (identDistrib_moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
      hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
    (fun n ↦ measurable_fst.comp (measurable_pi_apply n))
    (fun n ↦ measurable_snd.comp (measurable_pi_apply n)) x

/-- Unique discrete grid availability equation and solution instantiated parametrically on
`moranDowntonAltRenewalMeasure` (`tab:avail-mc`). -/
theorem existsUnique_gridAvailabilityApprox_moranDownton
    (lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD : ℝ)
    (hU₁ : 0 < lamU₁) (hU₂ : 0 < lamU₂) (hrhoU0 : 0 ≤ rhoU) (hrhoU1 : rhoU < 1)
    (hD₁ : 0 < lamD₁) (hD₂ : 0 < lamD₂) (hrhoD0 : 0 ≤ rhoD) (hrhoD1 : rhoD < 1)
    {s₁ s₂ : ℝ≥0} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (g : MultiSeq 2) :
    IsRenewalEq
        (gridCyclePMF
          (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
            hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
          (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) s₁ s₂)
        (gridUpSurvival
          (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
            hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
          (fun n ω ↦ (ω n).1) s₁ s₂) g ↔
      g = gridAvailabilityApprox
        (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
          hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
        (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) s₁ s₂ :=
  existsUnique_gridAvailabilityApprox
    (measurable_fst.comp (measurable_pi_apply (0 : ℕ)))
    (measurable_snd.comp (measurable_pi_apply (0 : ℕ)))
    (probReal_cycleDur_moranDowntonAltRenewal_zero_lt_one
      lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
    hs₁ hs₂ g

/-- Specialization of `existsUnique_gridAvailabilityApprox_moranDownton` at step size
$h_1 = h_2 = 0.01$ (`main.tex:2588`). -/
theorem existsUnique_gridAvailabilityApprox_moranDownton_step
    (lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD : ℝ)
    (hU₁ : 0 < lamU₁) (hU₂ : 0 < lamU₂) (hrhoU0 : 0 ≤ rhoU) (hrhoU1 : rhoU < 1)
    (hD₁ : 0 < lamD₁) (hD₂ : 0 < lamD₂) (hrhoD0 : 0 ≤ rhoD) (hrhoD1 : rhoD < 1)
    (g : MultiSeq 2) :
    IsRenewalEq
        (gridCyclePMF
          (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
            hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
          (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) fgmGridStep fgmGridStep)
        (gridUpSurvival
          (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
            hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
          (fun n ω ↦ (ω n).1) fgmGridStep fgmGridStep) g ↔
      g = gridAvailabilityApprox
        (moranDowntonAltRenewalMeasure lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD
          hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1)
        (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2) fgmGridStep fgmGridStep :=
  existsUnique_gridAvailabilityApprox_moranDownton
    lamU₁ lamU₂ rhoU lamD₁ lamD₂ rhoD hU₁ hU₂ hrhoU0 hrhoU1 hD₁ hD₂ hrhoD0 hrhoD1
    fgmGridStep_pos fgmGridStep_pos g

end MoranDowntonContinuousAvailability

end Papers.arxiv_2606_31455
