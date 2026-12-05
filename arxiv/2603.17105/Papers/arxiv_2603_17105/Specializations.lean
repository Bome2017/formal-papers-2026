module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicoleta Dumitru, Laurentiu Leustean,
   "Quantitative asymptotic regularity and $T$-asymptotic regularity for the inexact generalized
   Halpern iteration", arXiv:2603.17105v2, https://arxiv.org/abs/2603.17105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17105.MainTheorems

import Mathlib.Tactic.Positivity

/-!
# Specializations: Kanzow--Shehu, Generalized Halpern, and SAM

This module formalizes Subsections 4.1, 4.2, and 4.3 of Dumitru and Leu\c{s}tean
(`arXiv:2603.17105v2`, updated `2026-07-15`), deriving quantitative rates and qualitative
asymptotic and `T`-asymptotic regularity for special cases of the inexact generalized Halpern
iteration:

* Subsection 4.1 (Equation (1)): Kanzow--Shehu iteration (`f(x) = u`, `\rho = 0`).
* Subsection 4.2: exact generalized Halpern iteration (`r_n = 0`, `M_r = 0`), with an additional
  qualitative corollary when `\alpha_n + \beta_n + \delta_n = 1`.
* Subsection 4.3: Sequential Averaging Method (SAM, `\alpha_n = 0`, `\beta_n = 1 - \delta_n`,
  `r_n = 0`) in Propositions 4.4 and 4.5, together with the specialization to the classical
  Halpern iteration (`MonotoneOperator.halpernIter`).

## Main declarations

* Kanzow--Shehu: `Papers.arxiv_2603_17105.kanzowShehuIter_asymptoticRegularity_rate_Q1_of_bound`,
  `Papers.arxiv_2603_17105.kanzowShehuIter_tAsymptoticRegularity_rate_Q1_of_bound`,
  `Papers.arxiv_2603_17105.kanzowShehuIter_asymptoticRegularity_rate_Q1s_of_bound`,
  `Papers.arxiv_2603_17105.kanzowShehuIter_tAsymptoticRegularity_rate_Q1s_of_bound`,
  `Papers.arxiv_2603_17105.kanzowShehuIter_qualitative`.
* Generalized Halpern: `Papers.arxiv_2603_17105.genHalpernIter_asymptoticRegularity_rate_Q1`,
  `Papers.arxiv_2603_17105.genHalpernIter_tAsymptoticRegularity_rate_Q1`,
  `Papers.arxiv_2603_17105.genHalpernIter_asymptoticRegularity_rate_Q1s`,
  `Papers.arxiv_2603_17105.genHalpernIter_tAsymptoticRegularity_rate_Q1s`,
  `Papers.arxiv_2603_17105.genHalpernIter_qualitative`,
  `Papers.arxiv_2603_17105.genHalpernIter_qualitative_sum_eq_one`.
* SAM & classical Halpern: `Papers.arxiv_2603_17105.samChi`, `Papers.arxiv_2603_17105.samPhi`,
  `Papers.arxiv_2603_17105.samPhi_pos`, `Papers.arxiv_2603_17105.samPhi_zero_eq`,
  `Papers.arxiv_2603_17105.samPhiStar`, `Papers.arxiv_2603_17105.samPhiStar_pos`,
  `Papers.arxiv_2603_17105.samPsi`, `Papers.arxiv_2603_17105.samPsiStar`,
  `Papers.arxiv_2603_17105.samIter_asymptoticRegularity_rate_Q1`,
  `Papers.arxiv_2603_17105.samIter_tAsymptoticRegularity_rate_Q1`,
  `Papers.arxiv_2603_17105.samIter_asymptoticRegularity_rate_Q1s`,
  `Papers.arxiv_2603_17105.samIter_tAsymptoticRegularity_rate_Q1s`,
  `Papers.arxiv_2603_17105.samIter_qualitative`,
  `Papers.arxiv_2603_17105.halpernIter_asymptoticRegularity_rate_Q1`,
  `Papers.arxiv_2603_17105.halpernIter_tAsymptoticRegularity_rate_Q1`,
  `Papers.arxiv_2603_17105.halpernIter_asymptoticRegularity_rate_Q1s`,
  `Papers.arxiv_2603_17105.halpernIter_tAsymptoticRegularity_rate_Q1s`,
  `Papers.arxiv_2603_17105.halpernIter_qualitative`.

## Source correspondence

Corresponds to `Dumitru+Leustean-main.tex`, Section 4 (`arXiv:2603.17105v2`, updated
`2026-07-15`), Subsections 4.1, 4.2, and 4.3 (Propositions 4.4 and 4.5).
-/

public section

namespace Papers.arxiv_2603_17105

open scoped BigOperators Topology

private theorem rate_mono {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {l : X}
    {φ ψ : ℕ → ℕ} (hφ : IsRateOfConvergence x l φ) (hφψ : ∀ k, φ k ≤ ψ k) :
    IsRateOfConvergence x l ψ :=
  fun k n hn ↦ hφ k n ((hφψ k).trans hn)

private lemma isSeriesCauchyModulus_zero :
    IsSeriesCauchyModulus (fun _ : ℕ ↦ (0 : ℝ)) (fun _ ↦ 0) := by
  intro k n p _; simp only [Finset.sum_const_zero, sub_self, Real.dist_eq, abs_zero]; positivity

/-! ### 1. Specialization to the Kanzow--Shehu Iteration (`\eqref{KanShe-iteration}`) -/

section KanzowShehu

private lemma const_contraction_le {X : Type*} [NormedAddCommGroup X] (u x y : X) :
    ‖(fun _ ↦ u) x - (fun _ ↦ u) y‖ ≤ (0 : ℝ) * ‖x - y‖ := by
  simp only [sub_self, norm_zero, zero_mul, le_refl]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Quantitative rate of asymptotic regularity for the Kanzow--Shehu iteration
(`\eqref{KanShe-iteration}`) under `(Q1 \delta_n)` with `\rho = 0` and residual bound `Mr`. -/
theorem kanzowShehuIter_asymptoticRegularity_rate_Q1_of_bound
    {T : X → X} (u : X) {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd Mr : ℕ} {σ₁ σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1δ : IsRateOfDivergence δ σ₁) (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hsum_r : Summable (fun n ↦ ‖r n‖)) (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) :
    let Kp := halpernConst (fun _ ↦ u) 0 x₀ p Mabd Mr
    IsRateOfAsymptoticRegularity (kanzowShehuIter T u α β δ r x₀)
      (fun k ↦ maxPrefix σ₁ (halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) +
        Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) + 2)) := by
  have h := inexactGenHalpern_asymptoticRegularity_rate_Q1_of_bound x₀ hT hp le_rfl zero_lt_one
    (const_contraction_le u) hparam hsum_abd hMabd hQ1δ hQ2δ hQ1α hQ1β hQ1r hsum_r hMr
  refine rate_mono h fun k ↦ ?_; rw [halpernPhi_zero_eq]

/-- Quantitative rate of `T`-asymptotic regularity for the Kanzow--Shehu iteration
(`\eqref{KanShe-iteration}`) under `(Q1 \delta_n)`, `(Q2 \beta_n)`, and `(Q2 r_n)` with
`\rho = 0` and residual bound `Mr`. -/
theorem kanzowShehuIter_tAsymptoticRegularity_rate_Q1_of_bound
    {T : X → X} (u : X) {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd Mr : ℕ} {σ₁ σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1δ : IsRateOfDivergence δ σ₁) (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hsum_r : Summable (fun n ↦ ‖r n‖)) (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ))
    (hQ2β : IsRateOfConvergence β 1 γ₂) (hQ2r : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) lam₂) :
    let Kp := halpernConst (fun _ ↦ u) 0 x₀ p Mabd Mr
    let Φ := fun k ↦ maxPrefix σ₁ (halpernChi Kp σ₂ θ₁ γ₁ lam₁ (2 * k + 1) +
      Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) + 2)
    IsRateOfConvergence
      (fun n ↦ ‖kanzowShehuIter T u α β δ r x₀ n - T (kanzowShehuIter T u α β δ r x₀ n)‖) 0
      (fun k ↦ max (Φ (3 * k + 2)) (max (γ₂ (6 * Kp * (k + 1) - 1)) (lam₂ (3 * k + 2) + 1))) := by
  have h := inexactGenHalpern_tAsymptoticRegularity_rate_Q1_of_bound x₀ hT hp le_rfl zero_lt_one
    (const_contraction_le u) hparam hsum_abd hMabd hQ1δ hQ2δ hQ1α hQ1β hQ1r hsum_r hMr hQ2β hQ2r
  refine rate_mono h fun k ↦ ?_; dsimp only; rw [halpernPsi_apply, halpernPhi_zero_eq]

/-- Quantitative rate of asymptotic regularity for the Kanzow--Shehu iteration
(`\eqref{KanShe-iteration}`) under `(Q1^* \delta_n)` and residual bound `Mr`. -/
theorem kanzowShehuIter_asymptoticRegularity_rate_Q1s_of_bound
    {T : X → X} (u : X) {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd Mr : ℕ} {σ₁Star : ℕ → ℕ → ℕ} {σ₂ θ₁ γ₁ lam₁ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hsum_r : Summable (fun n ↦ ‖r n‖)) (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ)) :
    IsRateOfAsymptoticRegularity (kanzowShehuIter T u α β δ r x₀)
      (halpernPhiStar (halpernConst (fun _ ↦ u) 0 x₀ p Mabd Mr) σ₁Star σ₂ θ₁ γ₁ lam₁) := by
  have hQ1sδ' : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - (0 : ℝ)) * δ (n + 1))
      σ₁Star := by simpa only [sub_zero, one_mul] using hQ1sδ
  simpa only [kanzowShehuIter_def] using
    inexactGenHalpern_asymptoticRegularity_rate_Q1s_of_bound x₀ hT hp le_rfl zero_lt_one
      (const_contraction_le u) hparam hsum_abd hMabd hQ1sδ' hQ2δ hQ1α hQ1β hQ1r hsum_r hMr

/-- Quantitative rate of `T`-asymptotic regularity for the Kanzow--Shehu iteration
(`\eqref{KanShe-iteration}`) under `(Q1^* \delta_n)`, `(Q2 \beta_n)`, and `(Q2 r_n)` with
residual bound `Mr`. -/
theorem kanzowShehuIter_tAsymptoticRegularity_rate_Q1s_of_bound
    {T : X → X} (u : X) {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X) {p : X}
    {Mabd Mr : ℕ} {σ₁Star : ℕ → ℕ → ℕ} {σ₂ θ₁ γ₁ lam₁ γ₂ lam₂ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ1r : IsSeriesCauchyModulus (fun n ↦ ‖r n - r (n + 1)‖) lam₁)
    (hsum_r : Summable (fun n ↦ ‖r n‖)) (hMr : ∑' n : ℕ, ‖r n‖ ≤ (Mr : ℝ))
    (hQ2β : IsRateOfConvergence β 1 γ₂) (hQ2r : IsSeriesCauchyModulus (fun n ↦ ‖r n‖) lam₂) :
    IsRateOfConvergence
      (fun n ↦ ‖kanzowShehuIter T u α β δ r x₀ n - T (kanzowShehuIter T u α β δ r x₀ n)‖) 0
      (halpernPsiStar (halpernConst (fun _ ↦ u) 0 x₀ p Mabd Mr)
        σ₁Star σ₂ θ₁ γ₁ lam₁ γ₂ lam₂) := by
  have hQ1sδ' : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - (0 : ℝ)) * δ (n + 1))
      σ₁Star := by simpa only [sub_zero, one_mul] using hQ1sδ
  simpa only [kanzowShehuIter_def] using
    inexactGenHalpern_tAsymptoticRegularity_rate_Q1s_of_bound x₀ hT hp le_rfl zero_lt_one
      (const_contraction_le u) hparam hsum_abd hMabd hQ1sδ' hQ2δ hQ1α hQ1β hQ1r hsum_r hMr
      hQ2β hQ2r

/-- Qualitative asymptotic regularity and `T`-asymptotic regularity for the Kanzow--Shehu
iteration (`\eqref{KanShe-iteration}`). -/
theorem kanzowShehuIter_qualitative
    {T : X → X} (u : X) {α β δ : ℕ → ℝ} {r : ℕ → X} (x₀ : X)
    (hT : LipschitzWith 1 T) (hfix : (Function.fixedPoints T).Nonempty)
    (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hsum_dδ : Summable (fun n ↦ |δ n - δ (n + 1)|))
    (hsum_dα : Summable (fun n ↦ |α n - α (n + 1)|))
    (hsum_dβ : Summable (fun n ↦ |β n - β (n + 1)|))
    (hsum_r : Summable (fun n ↦ ‖r n‖)) (hsum_dr : Summable (fun n ↦ ‖r n - r (n + 1)‖))
    (hβ : Filter.Tendsto β Filter.atTop (𝓝 1))
    (hδ : ¬ Summable δ ∨
      ∀ m : ℕ, Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m N, (1 - δ (i + 1)))
        Filter.atTop (𝓝 0)) :
    IsAsymptoticallyRegular (kanzowShehuIter T u α β δ r x₀) ∧
      IsTAsymptoticallyRegular T (kanzowShehuIter T u α β δ r x₀) := by
  have hδ' : ¬ Summable δ ∨
      ∀ m : ℕ, Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m N, (1 - (1 - (0 : ℝ)) * δ (i + 1)))
        Filter.atTop (𝓝 0) := by simpa only [sub_zero, one_mul] using hδ
  simpa only [kanzowShehuIter_def] using
    inexactGenHalpern_qualitative x₀ hT hfix le_rfl zero_lt_one (const_contraction_le u)
      hparam hsum_abd hsum_dδ hsum_dα hsum_dβ hsum_r hsum_dr hβ hδ'

end KanzowShehu

/-! ### 2. Specialization to the Exact Generalized Halpern Iteration -/

section GeneralizedHalpern

variable {X : Type*} [NormedAddCommGroup X]

private lemma halpernChi_zero_right (Kp : ℕ) (σ₂ θ₁ γ₁ : ℕ → ℕ) (k : ℕ) :
    halpernChi Kp σ₂ θ₁ γ₁ (fun _ ↦ 0) k =
      max (σ₂ (6 * Kp * (k + 1) - 1))
        (max (θ₁ (6 * Kp * (k + 1) - 1)) (γ₁ (6 * Kp * (k + 1) - 1))) := by
  rw [halpernChi_apply, Nat.max_zero]

private lemma isSeriesCauchyModulus_norm_zero :
    IsSeriesCauchyModulus (fun _ : ℕ ↦ ‖(0 : X)‖) (fun _ ↦ 0) := by
  simpa only [norm_zero] using isSeriesCauchyModulus_zero

private lemma isSeriesCauchyModulus_norm_sub_zero :
    IsSeriesCauchyModulus (fun _ : ℕ ↦ ‖(0 : X) - (0 : X)‖) (fun _ ↦ 0) := by
  simpa only [sub_self, norm_zero] using isSeriesCauchyModulus_zero

private lemma summable_norm_zero : Summable (fun _ : ℕ ↦ ‖(0 : X)‖) :=
  by simpa only [norm_zero] using summable_zero

private lemma tsum_norm_zero_le : ∑' _ : ℕ, ‖(0 : X)‖ ≤ ((0 : ℕ) : ℝ) :=
  by simpa only [norm_zero, tsum_zero, Nat.cast_zero] using le_rfl

variable [NormedSpace ℝ X]

/-- Quantitative rate of asymptotic regularity for the exact generalized Halpern iteration
(`r_n = 0`, `M_r = 0`) under `(Q1 \delta_n)`. -/
theorem genHalpernIter_asymptoticRegularity_rate_Q1
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} (x₀ : X) {p : X} {Mabd : ℕ} {σ₁ σ₂ θ₁ γ₁ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1δ : IsRateOfDivergence δ σ₁) (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁) :
    let Kp := halpernConst f ρ x₀ p Mabd 0
    let χ := fun k ↦ max (σ₂ (6 * Kp * (k + 1) - 1))
      (max (θ₁ (6 * Kp * (k + 1) - 1)) (γ₁ (6 * Kp * (k + 1) - 1)))
    IsRateOfAsymptoticRegularity (genHalpernIter T f α β δ x₀)
      (fun k ↦ maxPrefix σ₁ (Nat.ceil (((χ (2 * k + 1) : ℝ) + 1 +
        (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1)) := by
  have h := inexactGenHalpern_asymptoticRegularity_rate_Q1_of_bound x₀ hT hp hρ₀ hρ₁ hf hparam
    hsum_abd hMabd hQ1δ hQ2δ hQ1α hQ1β isSeriesCauchyModulus_norm_sub_zero
    summable_norm_zero tsum_norm_zero_le
  refine rate_mono h fun k ↦ ?_; dsimp only; rw [← halpernChi_zero_right, ← halpernPhi_apply]

/-- Quantitative rate of `T`-asymptotic regularity for the exact generalized Halpern iteration
(`r_n = 0`, `M_r = 0`) under `(Q1 \delta_n)` and `(Q2 \beta_n)`. -/
theorem genHalpernIter_tAsymptoticRegularity_rate_Q1
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} (x₀ : X) {p : X} {Mabd : ℕ}
    {σ₁ σ₂ θ₁ γ₁ γ₂ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1δ : IsRateOfDivergence δ σ₁) (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ2β : IsRateOfConvergence β 1 γ₂) :
    let Kp := halpernConst f ρ x₀ p Mabd 0
    let χ := fun k ↦ max (σ₂ (6 * Kp * (k + 1) - 1))
      (max (θ₁ (6 * Kp * (k + 1) - 1)) (γ₁ (6 * Kp * (k + 1) - 1)))
    let Φ := fun k ↦ maxPrefix σ₁ (Nat.ceil (((χ (2 * k + 1) : ℝ) + 1 +
      (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1)
    IsRateOfConvergence
      (fun n ↦ ‖genHalpernIter T f α β δ x₀ n - T (genHalpernIter T f α β δ x₀ n)‖) 0
      (fun k ↦ max (Φ (3 * k + 2)) (γ₂ (6 * Kp * (k + 1) - 1))) := by
  have h := inexactGenHalpern_tAsymptoticRegularity_rate_Q1_of_bound x₀ hT hp hρ₀ hρ₁ hf hparam
    hsum_abd hMabd hQ1δ hQ2δ hQ1α hQ1β isSeriesCauchyModulus_norm_sub_zero
    summable_norm_zero tsum_norm_zero_le hQ2β isSeriesCauchyModulus_norm_zero
  refine rate_mono h fun k ↦ ?_; dsimp only
  set Kp := halpernConst f ρ x₀ p Mabd 0
  have hpos := halpernPhi_pos (Kp := Kp) (σ₂ := σ₂) (θ₁ := θ₁) (γ₁ := γ₁) (lam₁ := fun _ ↦ 0)
    hparam hQ1δ hρ₁ (3 * k + 2)
  rw [halpernPsi_apply]
  refine (max_le (le_max_left _ _)
    (max_le (le_max_right _ _) ((le_trans (by omega) hpos).trans (le_max_left _ _)))).trans_eq ?_
  rw [halpernPhi_apply, halpernChi_zero_right]

/-- Quantitative rate of asymptotic regularity for the exact generalized Halpern iteration
(`r_n = 0`, `M_r = 0`) under `(Q1^* \delta_n)`. -/
theorem genHalpernIter_asymptoticRegularity_rate_Q1s
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} (x₀ : X) {p : X} {Mabd : ℕ}
    {σ₁Star : ℕ → ℕ → ℕ} {σ₂ θ₁ γ₁ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - ρ) * δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁) :
    let Kp := halpernConst f ρ x₀ p Mabd 0
    let χ := fun k ↦ max (σ₂ (6 * Kp * (k + 1) - 1))
      (max (θ₁ (6 * Kp * (k + 1) - 1)) (γ₁ (6 * Kp * (k + 1) - 1)))
    IsRateOfAsymptoticRegularity (genHalpernIter T f α β δ x₀)
      (fun k ↦ σ₁Star (χ (2 * k + 1) + 1) (4 * Kp * (k + 1) - 1) + 1) := by
  have h := inexactGenHalpern_asymptoticRegularity_rate_Q1s_of_bound x₀ hT hp hρ₀ hρ₁ hf hparam
    hsum_abd hMabd hQ1sδ hQ2δ hQ1α hQ1β isSeriesCauchyModulus_norm_sub_zero
    summable_norm_zero tsum_norm_zero_le
  refine rate_mono h fun k ↦ ?_; dsimp only; rw [← halpernChi_zero_right, ← halpernPhiStar_apply]

/-- Quantitative rate of `T`-asymptotic regularity for the exact generalized Halpern iteration
(`r_n = 0`, `M_r = 0`) under `(Q1^* \delta_n)` and `(Q2 \beta_n)`. -/
theorem genHalpernIter_tAsymptoticRegularity_rate_Q1s
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} (x₀ : X) {p : X} {Mabd : ℕ}
    {σ₁Star : ℕ → ℕ → ℕ} {σ₂ θ₁ γ₁ γ₂ : ℕ → ℕ}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖) (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hMabd : ∑' n : ℕ, (1 - α n - β n - δ n) ≤ (Mabd : ℝ))
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - ρ) * δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ1α : IsSeriesCauchyModulus (fun n ↦ |α n - α (n + 1)|) θ₁)
    (hQ1β : IsSeriesCauchyModulus (fun n ↦ |β n - β (n + 1)|) γ₁)
    (hQ2β : IsRateOfConvergence β 1 γ₂) :
    let Kp := halpernConst f ρ x₀ p Mabd 0
    let χ := fun k ↦ max (σ₂ (6 * Kp * (k + 1) - 1))
      (max (θ₁ (6 * Kp * (k + 1) - 1)) (γ₁ (6 * Kp * (k + 1) - 1)))
    let ΦStar := fun k ↦ σ₁Star (χ (2 * k + 1) + 1) (4 * Kp * (k + 1) - 1) + 1
    IsRateOfConvergence
      (fun n ↦ ‖genHalpernIter T f α β δ x₀ n - T (genHalpernIter T f α β δ x₀ n)‖) 0
      (fun k ↦ max (ΦStar (3 * k + 2)) (γ₂ (6 * Kp * (k + 1) - 1))) := by
  have h := inexactGenHalpern_tAsymptoticRegularity_rate_Q1s_of_bound x₀ hT hp hρ₀ hρ₁ hf hparam
    hsum_abd hMabd hQ1sδ hQ2δ hQ1α hQ1β isSeriesCauchyModulus_norm_sub_zero
    summable_norm_zero tsum_norm_zero_le hQ2β isSeriesCauchyModulus_norm_zero
  refine rate_mono h fun k ↦ ?_; dsimp only
  set Kp := halpernConst f ρ x₀ p Mabd 0
  have hpos := halpernPhiStar_pos Kp σ₁Star σ₂ θ₁ γ₁ (fun _ ↦ 0) (3 * k + 2)
  rw [halpernPsiStar_apply]
  refine (max_le (le_max_left _ _)
    (max_le (le_max_right _ _) ((le_trans (by omega) hpos).trans (le_max_left _ _)))).trans_eq ?_
  rw [halpernPhiStar_apply, halpernChi_zero_right]

/-- Qualitative asymptotic regularity and `T`-asymptotic regularity for the exact generalized
Halpern iteration (`r_n = 0`). -/
theorem genHalpernIter_qualitative
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} (x₀ : X)
    (hT : LipschitzWith 1 T) (hfix : (Function.fixedPoints T).Nonempty)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hparam : IsHalpernParam α β δ)
    (hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n))
    (hsum_dδ : Summable (fun n ↦ |δ n - δ (n + 1)|))
    (hsum_dα : Summable (fun n ↦ |α n - α (n + 1)|))
    (hsum_dβ : Summable (fun n ↦ |β n - β (n + 1)|))
    (hβ : Filter.Tendsto β Filter.atTop (𝓝 1))
    (hδ : ¬ Summable δ ∨
      ∀ m : ℕ, Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m N, (1 - (1 - ρ) * δ (i + 1)))
        Filter.atTop (𝓝 0)) :
    IsAsymptoticallyRegular (genHalpernIter T f α β δ x₀) ∧
      IsTAsymptoticallyRegular T (genHalpernIter T f α β δ x₀) := by
  have hsum_dr : Summable (fun _ : ℕ ↦ ‖(0 : X) - (0 : X)‖) := by
    simpa only [sub_self, norm_zero] using summable_zero
  simpa only [genHalpernIter_def] using
    inexactGenHalpern_qualitative x₀ hT hfix hρ₀ hρ₁ hf hparam hsum_abd hsum_dδ hsum_dα hsum_dβ
      summable_norm_zero hsum_dr hβ hδ

/-- Qualitative asymptotic regularity and `T`-asymptotic regularity for the exact generalized
Halpern iteration when `\alpha_n + \beta_n + \delta_n = 1` for all `n`. -/
theorem genHalpernIter_qualitative_sum_eq_one
    {T f : X → X} {ρ : ℝ} {α β δ : ℕ → ℝ} (x₀ : X)
    (hT : LipschitzWith 1 T) (hfix : (Function.fixedPoints T).Nonempty)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hparam : IsHalpernParam α β δ) (hsum_eq : ∀ n : ℕ, α n + β n + δ n = 1)
    (hsum_dδ : Summable (fun n ↦ |δ n - δ (n + 1)|))
    (hsum_dα : Summable (fun n ↦ |α n - α (n + 1)|))
    (hsum_dβ : Summable (fun n ↦ |β n - β (n + 1)|))
    (hβ : Filter.Tendsto β Filter.atTop (𝓝 1))
    (hδ : ¬ Summable δ ∨
      ∀ m : ℕ, Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m N, (1 - (1 - ρ) * δ (i + 1)))
        Filter.atTop (𝓝 0)) :
    IsAsymptoticallyRegular (genHalpernIter T f α β δ x₀) ∧
      IsTAsymptoticallyRegular T (genHalpernIter T f α β δ x₀) := by
  have hsum_abd : Summable (fun n ↦ 1 - α n - β n - δ n) := by
    have hzero : (fun n ↦ 1 - α n - β n - δ n) = fun _ ↦ 0 := by ext n; linarith [hsum_eq n]
    rw [hzero]; exact summable_zero
  exact genHalpernIter_qualitative x₀ hT hfix hρ₀ hρ₁ hf hparam hsum_abd hsum_dδ hsum_dα hsum_dβ
    hβ hδ

end GeneralizedHalpern

/-! ### 3. Sequential Averaging Method (SAM) and Classical Halpern Iteration
(`\label{subsec-VAM}`) -/

section SAMAndHalpern

/-- Simplified series Cauchy modulus `\chi(k) = \sigma_2(6 K_p (k + 1) - 1)` for SAM
(`\label{SAM-quant-t-as-reg}`). -/
@[expose] def samChi (Kp : ℕ) (σ₂ : ℕ → ℕ) (k : ℕ) : ℕ :=
  σ₂ (6 * Kp * (k + 1) - 1)

/-- Definitional expansion of `samChi`. -/
theorem samChi_def (Kp : ℕ) (σ₂ : ℕ → ℕ) (k : ℕ) :
    samChi Kp σ₂ k = σ₂ (6 * Kp * (k + 1) - 1) := rfl

/-- Evaluation formula for `samChi`. -/
@[simp, grind =] theorem samChi_apply (Kp : ℕ) (σ₂ : ℕ → ℕ) (k : ℕ) :
    samChi Kp σ₂ k = σ₂ (6 * Kp * (k + 1) - 1) := rfl

private lemma samChi_eq_halpernChi (Kp : ℕ) (σ₂ : ℕ → ℕ) (k : ℕ) :
    samChi Kp σ₂ k = halpernChi Kp σ₂ (fun _ ↦ 0) σ₂ (fun _ ↦ 0) k := by
  rw [samChi_apply, halpernChi_apply, Nat.max_zero, Nat.zero_max, max_self]

/-- Quantitative rate of asymptotic regularity `\Phi_0(k)` for SAM (`\label{SAM-quant-t-as-reg}`)
under a divergence rate `\sigma_1` of `\sum \delta_n`. -/
@[expose] noncomputable def samPhi (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ : ℕ → ℕ) (k : ℕ) : ℕ :=
  maxPrefix σ₁
    (Nat.ceil (((samChi Kp σ₂ (2 * k + 1) : ℝ) + 1 +
      (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1)

/-- Definitional expansion of `samPhi`. -/
theorem samPhi_def (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ : ℕ → ℕ) (k : ℕ) :
    samPhi ρ Kp σ₁ σ₂ k =
      maxPrefix σ₁
        (Nat.ceil (((samChi Kp σ₂ (2 * k + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1) := rfl

/-- Evaluation formula for `samPhi`. -/
@[simp, grind =] theorem samPhi_apply (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ : ℕ → ℕ) (k : ℕ) :
    samPhi ρ Kp σ₁ σ₂ k =
      maxPrefix σ₁
        (Nat.ceil (((samChi Kp σ₂ (2 * k + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1) := rfl

private lemma samPhi_eq_halpernPhi (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ : ℕ → ℕ) (k : ℕ) :
    samPhi ρ Kp σ₁ σ₂ k = halpernPhi ρ Kp σ₁ σ₂ (fun _ ↦ 0) σ₂ (fun _ ↦ 0) k := by
  rw [samPhi_apply, halpernPhi_apply, samChi_eq_halpernChi]

/-- Strict positivity `1 ≤ samPhi ρ Kp σ₁ σ₂ k` whenever `\delta` takes values in `[0, 1]`,
`\sigma_1` is a divergence rate of `\sum \delta_n`, and `\rho < 1`. -/
theorem samPhi_pos {δ : ℕ → ℝ} {ρ : ℝ} {Kp : ℕ} {σ₁ σ₂ : ℕ → ℕ}
    (hδ : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1) (hQ1δ : IsRateOfDivergence δ σ₁)
    (hρ₁ : ρ < 1) (k : ℕ) : 1 ≤ samPhi ρ Kp σ₁ σ₂ k := by
  rw [samPhi_eq_halpernPhi]
  exact halpernPhi_pos (isHalpernParam_sam hδ) hQ1δ hρ₁ k

/-- At `\rho = 0`, `samPhi` simplifies to an integer-argument evaluation of `maxPrefix σ₁`. -/
theorem samPhi_zero_eq (Kp : ℕ) (σ₁ σ₂ : ℕ → ℕ) (k : ℕ) :
    samPhi 0 Kp σ₁ σ₂ k =
      maxPrefix σ₁ (samChi Kp σ₂ (2 * k + 1) +
        Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) + 2) := by
  rw [samPhi_eq_halpernPhi, halpernPhi_zero_eq, samChi_eq_halpernChi]

/-- Quantitative rate of asymptotic regularity `\Phi_0^*(k)` for SAM (`\label{SAM-quant-t-as-reg}`)
under a product-decay modulus `\sigma_1^*` of `(1 - \rho) \delta_{n+1}`. -/
@[expose] def samPhiStar (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ : ℕ → ℕ) (k : ℕ) : ℕ :=
  σ₁Star (samChi Kp σ₂ (2 * k + 1) + 1) (4 * Kp * (k + 1) - 1) + 1

/-- Definitional expansion of `samPhiStar`. -/
theorem samPhiStar_def (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ : ℕ → ℕ) (k : ℕ) :
    samPhiStar Kp σ₁Star σ₂ k =
      σ₁Star (samChi Kp σ₂ (2 * k + 1) + 1) (4 * Kp * (k + 1) - 1) + 1 := rfl

/-- Evaluation formula for `samPhiStar`. -/
@[simp, grind =] theorem samPhiStar_apply (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ : ℕ → ℕ) (k : ℕ) :
    samPhiStar Kp σ₁Star σ₂ k =
      σ₁Star (samChi Kp σ₂ (2 * k + 1) + 1) (4 * Kp * (k + 1) - 1) + 1 := rfl

private lemma samPhiStar_eq_halpernPhiStar (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ)
    (σ₂ : ℕ → ℕ) (k : ℕ) :
    samPhiStar Kp σ₁Star σ₂ k =
      halpernPhiStar Kp σ₁Star σ₂ (fun _ ↦ 0) σ₂ (fun _ ↦ 0) k := by
  rw [samPhiStar_apply, halpernPhiStar_apply, samChi_eq_halpernChi]

/-- Strict positivity `1 ≤ samPhiStar Kp σ₁Star σ₂ k`. -/
theorem samPhiStar_pos (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ : ℕ → ℕ) (k : ℕ) :
    1 ≤ samPhiStar Kp σ₁Star σ₂ k := by
  rw [samPhiStar_apply]; exact Nat.le_add_left 1 _

/-- Quantitative rate of `T`-asymptotic regularity `\Psi_0(k)` for SAM
(`\label{SAM-quant-t-as-reg}`) under `(Q1 \delta_n)`. -/
@[expose] noncomputable def samPsi (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ σ₃ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (samPhi ρ Kp σ₁ σ₂ (3 * k + 2)) (σ₃ (6 * Kp * (k + 1) - 1))

/-- Definitional expansion of `samPsi`. -/
theorem samPsi_def (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ σ₃ : ℕ → ℕ) (k : ℕ) :
    samPsi ρ Kp σ₁ σ₂ σ₃ k =
      max (samPhi ρ Kp σ₁ σ₂ (3 * k + 2)) (σ₃ (6 * Kp * (k + 1) - 1)) := rfl

/-- Evaluation formula for `samPsi`. -/
@[simp, grind =] theorem samPsi_apply (ρ : ℝ) (Kp : ℕ) (σ₁ σ₂ σ₃ : ℕ → ℕ) (k : ℕ) :
    samPsi ρ Kp σ₁ σ₂ σ₃ k =
      max (samPhi ρ Kp σ₁ σ₂ (3 * k + 2)) (σ₃ (6 * Kp * (k + 1) - 1)) := rfl

/-- Quantitative rate of `T`-asymptotic regularity `\Psi_0^*(k)` for SAM
(`\label{SAM-quant-t-as-reg}`) under `(Q1^* \delta_n)`. -/
@[expose] def samPsiStar (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ σ₃ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (samPhiStar Kp σ₁Star σ₂ (3 * k + 2)) (σ₃ (6 * Kp * (k + 1) - 1))

/-- Definitional expansion of `samPsiStar`. -/
theorem samPsiStar_def (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ σ₃ : ℕ → ℕ) (k : ℕ) :
    samPsiStar Kp σ₁Star σ₂ σ₃ k =
      max (samPhiStar Kp σ₁Star σ₂ (3 * k + 2)) (σ₃ (6 * Kp * (k + 1) - 1)) := rfl

/-- Evaluation formula for `samPsiStar`. -/
@[simp, grind =] theorem samPsiStar_apply (Kp : ℕ) (σ₁Star : ℕ → ℕ → ℕ) (σ₂ σ₃ : ℕ → ℕ) (k : ℕ) :
    samPsiStar Kp σ₁Star σ₂ σ₃ k =
      max (samPhiStar Kp σ₁Star σ₂ (3 * k + 2)) (σ₃ (6 * Kp * (k + 1) - 1)) := rfl

private lemma sam_abd_zero (δ : ℕ → ℝ) :
    (fun n ↦ 1 - (0 : ℝ) - (1 - δ n) - δ n) = fun _ ↦ 0 := by ext n; ring

private lemma sam_summable_zero {δ : ℕ → ℝ} : Summable (fun n ↦ 1 - (0 : ℝ) - (1 - δ n) - δ n) :=
  sam_abd_zero δ ▸ summable_zero

private lemma sam_tsum_le_zero {δ : ℕ → ℝ} :
    ∑' n : ℕ, (1 - (0 : ℝ) - (1 - δ n) - δ n) ≤ ((0 : ℕ) : ℝ) := by
  rw [sam_abd_zero δ, tsum_zero, Nat.cast_zero]

private lemma sam_isSeriesCauchyModulus_alpha :
    IsSeriesCauchyModulus (fun _ : ℕ ↦ |(0 : ℝ) - 0|) (fun _ ↦ 0) := by
  simpa only [sub_self, abs_zero] using isSeriesCauchyModulus_zero

private lemma sam_isSeriesCauchyModulus_beta {δ : ℕ → ℝ} {σ₂ : ℕ → ℕ}
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂) :
    IsSeriesCauchyModulus (fun n ↦ |(1 - δ n) - (1 - δ (n + 1))|) σ₂ := by
  simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hQ2δ

private lemma sam_isRateOfConvergence_beta {δ : ℕ → ℝ} {σ₃ : ℕ → ℕ}
    (hQ3δ : IsRateOfConvergence δ 0 σ₃) :
    IsRateOfConvergence (fun n ↦ 1 - δ n) 1 σ₃ := by
  intro k n hn
  have h := hQ3δ k n hn
  rw [Real.dist_eq, sub_zero] at h
  rw [Real.dist_eq, show (1 - δ n) - 1 = -δ n by ring, abs_neg]
  exact h

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma halpernIter_eq_samIter_fun (T : X → X) (u : X) (δ : ℕ → ℝ) (x₀ : X) :
    MonotoneOperator.halpernIter T u δ x₀ = samIter T (fun _ ↦ u) δ x₀ :=
  funext (halpernIter_eq_samIter T u δ x₀)

/-- Proposition `\label{SAM-quant-t-as-reg}`(i) under `(Q1 \delta_n)`: quantitative rate of
asymptotic regularity `samPhi` for SAM under `(Q1 \delta_n)` and `(Q2 \delta_n)`. -/
theorem samIter_asymptoticRegularity_rate_Q1 {T f : X → X} {ρ : ℝ} {δ : ℕ → ℝ} (x₀ : X) {p : X}
    {σ₁ σ₂ : ℕ → ℕ} (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hδ : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1) (hQ1δ : IsRateOfDivergence δ σ₁)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂) :
    IsRateOfAsymptoticRegularity (samIter T f δ x₀)
      (samPhi ρ (Nat.ceil (2 * halpernBoundZero f ρ x₀ p) + 1) σ₁ σ₂) := by
  have h := inexactGenHalpern_asymptoticRegularity_rate_Q1_of_bound x₀ hT hp hρ₀ hρ₁ hf
    (isHalpernParam_sam hδ) sam_summable_zero sam_tsum_le_zero hQ1δ hQ2δ
    sam_isSeriesCauchyModulus_alpha (sam_isSeriesCauchyModulus_beta hQ2δ)
    isSeriesCauchyModulus_norm_sub_zero summable_norm_zero tsum_norm_zero_le
  simp only [halpernConst_zero_zero] at h
  refine rate_mono h fun k ↦ ?_; rw [samPhi_eq_halpernPhi]

/-- Proposition `\label{SAM-quant-t-as-reg}`(ii) under `(Q1 \delta_n)`: quantitative rate of
`T`-asymptotic regularity `samPsi` for SAM under `(Q1 \delta_n)`, `(Q2 \delta_n)`, and
`(Q3 \delta_n)`. -/
theorem samIter_tAsymptoticRegularity_rate_Q1 {T f : X → X} {ρ : ℝ} {δ : ℕ → ℝ} (x₀ : X) {p : X}
    {σ₁ σ₂ σ₃ : ℕ → ℕ} (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hδ : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1) (hQ1δ : IsRateOfDivergence δ σ₁)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ3δ : IsRateOfConvergence δ 0 σ₃) :
    IsRateOfConvergence (fun n ↦ ‖samIter T f δ x₀ n - T (samIter T f δ x₀ n)‖) 0
      (samPsi ρ (Nat.ceil (2 * halpernBoundZero f ρ x₀ p) + 1) σ₁ σ₂ σ₃) := by
  have h := inexactGenHalpern_tAsymptoticRegularity_rate_Q1_of_bound x₀ hT hp hρ₀ hρ₁ hf
    (isHalpernParam_sam hδ) sam_summable_zero sam_tsum_le_zero hQ1δ hQ2δ
    sam_isSeriesCauchyModulus_alpha (sam_isSeriesCauchyModulus_beta hQ2δ)
    isSeriesCauchyModulus_norm_sub_zero summable_norm_zero tsum_norm_zero_le
    (sam_isRateOfConvergence_beta hQ3δ) isSeriesCauchyModulus_norm_zero
  simp only [halpernConst_zero_zero] at h
  refine rate_mono h fun k ↦ ?_
  have hpos := samPhi_pos (Kp := Nat.ceil (2 * halpernBoundZero f ρ x₀ p) + 1)
    (σ₂ := σ₂) hδ hQ1δ hρ₁ (3 * k + 2)
  rw [halpernPsi_apply, ← samPhi_eq_halpernPhi, samPsi_apply]
  exact max_le (le_max_left _ _)
    (max_le (le_max_right _ _) ((le_trans (by omega) hpos).trans (le_max_left _ _)))

/-- Proposition `\label{SAM-quant-t-as-reg}`(i) under `(Q1^* \delta_n)`: quantitative rate of
asymptotic regularity `samPhiStar` for SAM under `(Q1^* \delta_n)` and `(Q2 \delta_n)`. -/
theorem samIter_asymptoticRegularity_rate_Q1s {T f : X → X} {ρ : ℝ} {δ : ℕ → ℝ} (x₀ : X) {p : X}
    {σ₁Star : ℕ → ℕ → ℕ} {σ₂ : ℕ → ℕ} (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hδ : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1)
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - ρ) * δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂) :
    IsRateOfAsymptoticRegularity (samIter T f δ x₀)
      (samPhiStar (Nat.ceil (2 * halpernBoundZero f ρ x₀ p) + 1) σ₁Star σ₂) := by
  have h := inexactGenHalpern_asymptoticRegularity_rate_Q1s_of_bound x₀ hT hp hρ₀ hρ₁ hf
    (isHalpernParam_sam hδ) sam_summable_zero sam_tsum_le_zero hQ1sδ hQ2δ
    sam_isSeriesCauchyModulus_alpha (sam_isSeriesCauchyModulus_beta hQ2δ)
    isSeriesCauchyModulus_norm_sub_zero summable_norm_zero tsum_norm_zero_le
  simp only [halpernConst_zero_zero] at h
  refine rate_mono h fun k ↦ ?_; rw [samPhiStar_eq_halpernPhiStar]

/-- Proposition `\label{SAM-quant-t-as-reg}`(ii) under `(Q1^* \delta_n)`: quantitative rate of
`T`-asymptotic regularity `samPsiStar` for SAM under `(Q1^* \delta_n)`, `(Q2 \delta_n)`, and
`(Q3 \delta_n)`. -/
theorem samIter_tAsymptoticRegularity_rate_Q1s {T f : X → X} {ρ : ℝ} {δ : ℕ → ℝ} (x₀ : X) {p : X}
    {σ₁Star : ℕ → ℕ → ℕ} {σ₂ σ₃ : ℕ → ℕ} (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hδ : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1)
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - ρ) * δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ3δ : IsRateOfConvergence δ 0 σ₃) :
    IsRateOfConvergence (fun n ↦ ‖samIter T f δ x₀ n - T (samIter T f δ x₀ n)‖) 0
      (samPsiStar (Nat.ceil (2 * halpernBoundZero f ρ x₀ p) + 1) σ₁Star σ₂ σ₃) := by
  have h := inexactGenHalpern_tAsymptoticRegularity_rate_Q1s_of_bound x₀ hT hp hρ₀ hρ₁ hf
    (isHalpernParam_sam hδ) sam_summable_zero sam_tsum_le_zero hQ1sδ hQ2δ
    sam_isSeriesCauchyModulus_alpha (sam_isSeriesCauchyModulus_beta hQ2δ)
    isSeriesCauchyModulus_norm_sub_zero summable_norm_zero tsum_norm_zero_le
    (sam_isRateOfConvergence_beta hQ3δ) isSeriesCauchyModulus_norm_zero
  simp only [halpernConst_zero_zero] at h
  refine rate_mono h fun k ↦ ?_
  have hpos := samPhiStar_pos (Nat.ceil (2 * halpernBoundZero f ρ x₀ p) + 1)
    σ₁Star σ₂ (3 * k + 2)
  rw [halpernPsiStar_apply, ← samPhiStar_eq_halpernPhiStar, samPsiStar_apply]
  exact max_le (le_max_left _ _)
    (max_le (le_max_right _ _) ((le_trans (by omega) hpos).trans (le_max_left _ _)))

/-- Proposition `\label{SAM-t-as-reg}`: qualitative asymptotic regularity and `T`-asymptotic
regularity for SAM. -/
theorem samIter_qualitative {T f : X → X} {ρ : ℝ} {δ : ℕ → ℝ} (x₀ : X)
    (hT : LipschitzWith 1 T) (hfix : (Function.fixedPoints T).Nonempty)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hδIcc : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1)
    (hsum_dδ : Summable (fun n ↦ |δ n - δ (n + 1)|))
    (hδTendsto : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (hδ : ¬ Summable δ ∨
      ∀ m : ℕ, Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m N, (1 - (1 - ρ) * δ (i + 1)))
        Filter.atTop (𝓝 0)) :
    IsAsymptoticallyRegular (samIter T f δ x₀) ∧
      IsTAsymptoticallyRegular T (samIter T f δ x₀) := by
  have hsum_dα : Summable (fun _ : ℕ ↦ |(0 : ℝ) - 0|) := by
    simpa only [sub_self, abs_zero] using summable_zero
  have hsum_dβ : Summable (fun n ↦ |(1 - δ n) - (1 - δ (n + 1))|) := by
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hsum_dδ
  have hβ : Filter.Tendsto (fun n ↦ 1 - δ n) Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hδTendsto
  have hgen := genHalpernIter_qualitative x₀ hT hfix hρ₀ hρ₁ hf (isHalpernParam_sam hδIcc)
    sam_summable_zero hsum_dδ hsum_dα hsum_dβ hβ hδ
  have hfun : samIter T f δ x₀ = genHalpernIter T f (fun _ ↦ 0) (fun m ↦ 1 - δ m) δ x₀ :=
    funext (samIter_eq_genHalpernIter T f δ x₀)
  rw [hfun]; exact hgen

/-- Quantitative rate of asymptotic regularity for the classical Halpern iteration
(`MonotoneOperator.halpernIter`) under `(Q1 \delta_n)` and `(Q2 \delta_n)`. -/
theorem halpernIter_asymptoticRegularity_rate_Q1 {T : X → X} (u : X) {δ : ℕ → ℝ} (x₀ : X) {p : X}
    {σ₁ σ₂ : ℕ → ℕ} (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hδ : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1) (hQ1δ : IsRateOfDivergence δ σ₁)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂) :
    let Kp := Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 1
    IsRateOfAsymptoticRegularity (MonotoneOperator.halpernIter T u δ x₀)
      (fun k ↦ maxPrefix σ₁ (samChi Kp σ₂ (2 * k + 1) +
        Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) + 2)) := by
  have h := samIter_asymptoticRegularity_rate_Q1 x₀ hT hp le_rfl zero_lt_one
    (const_contraction_le u) hδ hQ1δ hQ2δ
  simp only [halpernBoundZero_const] at h
  rw [halpernIter_eq_samIter_fun]
  refine rate_mono h fun k ↦ ?_; rw [samPhi_zero_eq]

/-- Quantitative rate of `T`-asymptotic regularity for the classical Halpern iteration
(`MonotoneOperator.halpernIter`) under `(Q1 \delta_n)`, `(Q2 \delta_n)`, and `(Q3 \delta_n)`. -/
theorem halpernIter_tAsymptoticRegularity_rate_Q1 {T : X → X} (u : X) {δ : ℕ → ℝ} (x₀ : X) {p : X}
    {σ₁ σ₂ σ₃ : ℕ → ℕ} (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hδ : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1) (hQ1δ : IsRateOfDivergence δ σ₁)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ3δ : IsRateOfConvergence δ 0 σ₃) :
    let Kp := Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 1
    let Φ := fun k ↦ maxPrefix σ₁ (samChi Kp σ₂ (2 * k + 1) +
      Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) + 2)
    IsRateOfConvergence
      (fun n ↦ ‖MonotoneOperator.halpernIter T u δ x₀ n -
        T (MonotoneOperator.halpernIter T u δ x₀ n)‖) 0
      (fun k ↦ max (Φ (3 * k + 2)) (σ₃ (6 * Kp * (k + 1) - 1))) := by
  have h := samIter_tAsymptoticRegularity_rate_Q1 x₀ hT hp le_rfl zero_lt_one
    (const_contraction_le u) hδ hQ1δ hQ2δ hQ3δ
  simp only [halpernBoundZero_const] at h
  rw [halpernIter_eq_samIter_fun]
  refine rate_mono h fun k ↦ ?_; dsimp only; rw [samPsi_apply, samPhi_zero_eq]

/-- Quantitative rate of asymptotic regularity for the classical Halpern iteration
(`MonotoneOperator.halpernIter`) under `(Q1^* \delta_n)` and `(Q2 \delta_n)`. -/
theorem halpernIter_asymptoticRegularity_rate_Q1s {T : X → X} (u : X) {δ : ℕ → ℝ} (x₀ : X) {p : X}
    {σ₁Star : ℕ → ℕ → ℕ} {σ₂ : ℕ → ℕ} (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hδ : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1)
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂) :
    IsRateOfAsymptoticRegularity (MonotoneOperator.halpernIter T u δ x₀)
      (samPhiStar (Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 1) σ₁Star σ₂) := by
  have hQ1sδ' : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - (0 : ℝ)) * δ (n + 1))
      σ₁Star := by simpa only [sub_zero, one_mul] using hQ1sδ
  simpa only [halpernIter_eq_samIter_fun, halpernBoundZero_const] using
    samIter_asymptoticRegularity_rate_Q1s x₀ hT hp le_rfl zero_lt_one
      (const_contraction_le u) hδ hQ1sδ' hQ2δ

/-- Quantitative rate of `T`-asymptotic regularity for the classical Halpern iteration
(`MonotoneOperator.halpernIter`) under `(Q1^* \delta_n)`, `(Q2 \delta_n)`, and `(Q3 \delta_n)`. -/
theorem halpernIter_tAsymptoticRegularity_rate_Q1s {T : X → X} (u : X) {δ : ℕ → ℝ} (x₀ : X) {p : X}
    {σ₁Star : ℕ → ℕ → ℕ} {σ₂ σ₃ : ℕ → ℕ} (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hδ : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1)
    (hQ1sδ : QuantitativeRates.IsProductDecayModulus (fun n ↦ δ (n + 1)) σ₁Star)
    (hQ2δ : IsSeriesCauchyModulus (fun n ↦ |δ n - δ (n + 1)|) σ₂)
    (hQ3δ : IsRateOfConvergence δ 0 σ₃) :
    IsRateOfConvergence
      (fun n ↦ ‖MonotoneOperator.halpernIter T u δ x₀ n -
        T (MonotoneOperator.halpernIter T u δ x₀ n)‖) 0
      (samPsiStar (Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 1) σ₁Star σ₂ σ₃) := by
  have hQ1sδ' : QuantitativeRates.IsProductDecayModulus (fun n ↦ (1 - (0 : ℝ)) * δ (n + 1))
      σ₁Star := by simpa only [sub_zero, one_mul] using hQ1sδ
  simpa only [halpernIter_eq_samIter_fun, halpernBoundZero_const] using
    samIter_tAsymptoticRegularity_rate_Q1s x₀ hT hp le_rfl zero_lt_one
      (const_contraction_le u) hδ hQ1sδ' hQ2δ hQ3δ

/-- Qualitative asymptotic regularity and `T`-asymptotic regularity for the classical Halpern
iteration (`MonotoneOperator.halpernIter`). -/
theorem halpernIter_qualitative {T : X → X} (u : X) {δ : ℕ → ℝ} (x₀ : X)
    (hT : LipschitzWith 1 T) (hfix : (Function.fixedPoints T).Nonempty)
    (hδIcc : ∀ n : ℕ, δ n ∈ Set.Icc (0 : ℝ) 1)
    (hsum_dδ : Summable (fun n ↦ |δ n - δ (n + 1)|))
    (hδTendsto : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (hδ : ¬ Summable δ ∨
      ∀ m : ℕ, Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m N, (1 - δ (i + 1)))
        Filter.atTop (𝓝 0)) :
    IsAsymptoticallyRegular (MonotoneOperator.halpernIter T u δ x₀) ∧
      IsTAsymptoticallyRegular T (MonotoneOperator.halpernIter T u δ x₀) := by
  have hδ' : ¬ Summable δ ∨
      ∀ m : ℕ, Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m N, (1 - (1 - (0 : ℝ)) * δ (i + 1)))
        Filter.atTop (𝓝 0) := by simpa only [sub_zero, one_mul] using hδ
  simpa only [halpernIter_eq_samIter_fun] using
    samIter_qualitative x₀ hT hfix le_rfl zero_lt_one (const_contraction_le u)
      hδIcc hsum_dδ hδTendsto hδ'

end SAMAndHalpern

end Papers.arxiv_2603_17105
