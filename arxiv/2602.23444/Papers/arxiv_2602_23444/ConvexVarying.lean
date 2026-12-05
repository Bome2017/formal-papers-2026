module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zimeng Wang and Alp Yurtsever,
"Generalized Stochastic Gradient Descent with Momentum Methods for Smooth Optimization",
arXiv:2602.23444 (v1), https://arxiv.org/abs/2602.23444. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_23444.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Holder

/-!
# Time-Varying Convex Convergence of Generalized SGDM

Accelerated last-lookahead-iterate convergence analysis for generalized stochastic gradient descent
with momentum (G-SGDM) under time-varying parameters on smooth convex objectives, covering the
auxiliary SGD-like sequence `v_k`, Lyapunov contraction theorem, deterministic `O(1 / t ^ 2)`
rate, and repaired stochastic `O(1 / t ^ 2 + σ / √t)` rate from Section 4.2 of Zimeng Wang and
Alp Yurtsever, *Generalized Stochastic Gradient Descent with Momentum Methods for Smooth
Optimization* (`arXiv:2602.23444v1`).

## Main declarations

* `Papers.arxiv_2602_23444.gsgdmAuxV`, `Papers.arxiv_2602_23444.gsgdmAuxV_sub_iter_eq`,
  `Papers.arxiv_2602_23444.gsgdmAuxV_succ`, `Papers.arxiv_2602_23444.lem_v_sgd`: auxiliary
  time-varying sequence `v_k`, lookahead gap relation, and SGD-like update identity.
* `Papers.arxiv_2602_23444.gsgdmTheta`, `Papers.arxiv_2602_23444.gsgdmVaryingLyapunov`,
  `Papers.arxiv_2602_23444.gsgdmVaryingPhiOne`: discount products `Θ_k`, time-varying
  Lyapunov functional `Φ_k`, and initial Lyapunov value `Φ_1`.
* `Papers.arxiv_2602_23444.suboptimality_convex_varying`: general time-varying expected
  lookahead suboptimality bound under the cleared-denominator momentum condition and step-size
  constraints.
* `Papers.arxiv_2602_23444.gsgdmGenTheta`, `Papers.arxiv_2602_23444.gsgdmGenEta`,
  `Papers.arxiv_2602_23444.gsgdmGenBeta`, `Papers.arxiv_2602_23444.gsgdmStochStep`:
  explicit recursive time-varying schedule and horizon-tuned stochastic step size.
* `Papers.arxiv_2602_23444.suboptimality_convex_varying_sigma_zero`,
  `Papers.arxiv_2602_23444.suboptimality_convex_varying_det_of_eq`,
  `Papers.arxiv_2602_23444.suboptimality_convex_varying_det`,
  `Papers.arxiv_2602_23444.suboptimality_convex_varying_stoch_sharp`,
  `Papers.arxiv_2602_23444.suboptimality_convex_varying_stoch`: deterministic `O(1 / t ^ 2)`
  rate and repaired stochastic `O(1 / t ^ 2 + σ / √t)` rate.

## Source correspondence

From `main.tex` (Section 4.2, lines 521–789):

* `\eqref{def:vk}`, `\eqref{eq:cvx-cond-beta}`, `\eqref{eq:v-sgd}`,
  `\eqref{eq:v-x}`: `Papers.arxiv_2602_23444.gsgdmAuxV`,
  `Papers.arxiv_2602_23444.gsgdmAuxV_sub_iter_eq`, `Papers.arxiv_2602_23444.gsgdmAuxV_succ`,
  `Papers.arxiv_2602_23444.lem_v_sgd`, `Papers.arxiv_2602_23444.lem_v_sgd_of_div`.
* `\eqref{def:Theta}`, `\eqref{def:Phi_k}`, `\eqref{def:Phi_1}`,
  `\eqref{eq:cvx-lr-0}`–`\eqref{eq:rate-general}`: `Papers.arxiv_2602_23444.gsgdmTheta`,
  `Papers.arxiv_2602_23444.gsgdmVaryingLyapunov`,
  `Papers.arxiv_2602_23444.gsgdmVaryingPhiOne`,
  `Papers.arxiv_2602_23444.suboptimality_convex_varying`,
  `Papers.arxiv_2602_23444.suboptimality_convex_varying_of_div`.
* `\label{cor:cvx-vary}`, `\eqref{eq:eta-gen}`, `\eqref{eq:beta-gen}`, `\eqref{eq:gamma-gen}`:
  `Papers.arxiv_2602_23444.gsgdmGenTheta`, `Papers.arxiv_2602_23444.gsgdmGenEta`,
  `Papers.arxiv_2602_23444.gsgdmGenBeta`, `Papers.arxiv_2602_23444.gsgdmStochStep`,
  `Papers.arxiv_2602_23444.suboptimality_convex_varying_sigma_zero`,
  `Papers.arxiv_2602_23444.suboptimality_convex_varying_det_of_eq`,
  `Papers.arxiv_2602_23444.suboptimality_convex_varying_det`,
  `Papers.arxiv_2602_23444.suboptimality_convex_varying_stoch_sharp`,
  `Papers.arxiv_2602_23444.suboptimality_convex_varying_stoch`.

## Formalization Notes

* In `\label{thm:cvx-vary}` (`main.tex:527`), the literal divided condition
  `β_k * η_k / η_{k-1} = θ_{k+1} * (1 / θ_k - 1)` divides by zero when `η_1 = 0`, which occurs
  in `\label{cor:cvx-vary}`(i) (`γ = 1 / L`). Using the cleared-denominator condition
  `β_k * η_k = θ_{k+1} * (1 / θ_k - 1) * η_{k-1}` restores validity for `\label{cor:cvx-vary}`(i).
* In `\label{cor:cvx-vary}`(ii) (`main.tex:700-721`), `η_k` can hit `0` for `γ ∈ (0, 1 / L)`
  (making `β_k` in `\eqref{eq:beta-gen}` undefined by division by zero), and the algebraic
  step from `\eqref{eq:Phi_1-stoc}` to `\eqref{eq:rate-general}` (`main.tex:784-786`) omits the
  factor `2 * t / (t + 1)` (bounded by `2`) on `σ * ‖x_1 - x*‖^2 / (C * √t)`. The repaired
  stochastic theorems assume `∀ k, 2 ≤ k → gsgdmGenEta L β₁ γ k ≠ 0` and replace
  `‖x₁ - xStar‖ ^ 2 / C` with `2 * t / (t + 1) * ‖x₁ - xStar‖ ^ 2 / C` (and
  `2 * ‖x₁ - xStar‖ ^ 2 / C`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_2602_23444

/-! ### Auxiliary time-varying sequence `v_k` and SGD-like update -/

section AuxSequenceV

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Auxiliary time-varying sequence `v_k` defined by `v_k = x₁` for `k ≤ 1` and
`v_k = (1 / θ_k) • (x_k - (1 - θ_k) • x_{k - 1} + ((1 - θ_k) * γ_{k - 1}) • g_{k - 1})` for
`k ≥ 2`. -/
def gsgdmAuxV (β γ η θ : ℕ → ℝ) (x₁ : E) (g : ℕ → E) (k : ℕ) : E :=
  if k ≤ 1 then x₁ else (1 / θ k) •
    (gsgdmIter β γ η x₁ g k - (1 - θ k) • gsgdmIter β γ η x₁ g (k - 1) +
      ((1 - θ k) * γ (k - 1)) • g (k - 1))

theorem gsgdmAuxV_def (β γ η θ : ℕ → ℝ) (x₁ : E) (g : ℕ → E) (k : ℕ) :
    gsgdmAuxV β γ η θ x₁ g k = if k ≤ 1 then x₁ else (1 / θ k) •
      (gsgdmIter β γ η x₁ g k - (1 - θ k) • gsgdmIter β γ η x₁ g (k - 1) +
        ((1 - θ k) * γ (k - 1)) • g (k - 1)) := rfl

@[simp, grind =] theorem gsgdmAuxV_zero (β γ η θ : ℕ → ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmAuxV β γ η θ x₁ g 0 = x₁ := rfl

@[simp, grind =] theorem gsgdmAuxV_one (β γ η θ : ℕ → ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmAuxV β γ η θ x₁ g 1 = x₁ := rfl

/-- Explicit formula for `gsgdmAuxV` when `k ≥ 2`. -/
theorem gsgdmAuxV_of_two_le (β γ η θ : ℕ → ℝ) (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 2 ≤ k) :
    gsgdmAuxV β γ η θ x₁ g k = (1 / θ k) •
      (gsgdmIter β γ η x₁ g k - (1 - θ k) • gsgdmIter β γ η x₁ g (k - 1) +
        ((1 - θ k) * γ (k - 1)) • g (k - 1)) := by
  rw [gsgdmAuxV_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Lookahead gap identity `v_k - x_k = (1 / θ_k - 1) • (x_k - y_k)` for all `k ≥ 1` with
`θ k ≠ 0`. -/
theorem gsgdmAuxV_sub_iter_eq (β γ η θ : ℕ → ℝ) (x₁ : E) (g : ℕ → E)
    {k : ℕ} (hk : 1 ≤ k) (hθ : θ k ≠ 0) :
    gsgdmAuxV β γ η θ x₁ g k - gsgdmIter β γ η x₁ g k =
      (1 / θ k - 1) • (gsgdmIter β γ η x₁ g k - gsgdmLookaheadY β γ η x₁ g k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    rw [gsgdmAuxV_of_two_le _ _ _ _ _ _ hk2,
      gsgdmLookaheadY_succ_of_one_le _ _ _ _ _ hn1, show n + 2 - 1 = n + 1 by rfl]
    set xk := gsgdmIter β γ η x₁ g (n + 2)
    set xk1 := gsgdmIter β γ η x₁ g (n + 1)
    set t := θ (n + 2)
    have hrew : xk - (1 - t) • xk1 + ((1 - t) * γ (n + 1)) • g (n + 1) =
        xk - (1 - t) • (xk1 - γ (n + 1) • g (n + 1)) := by module
    rw [hrew, smul_sub, smul_smul]
    have hcoeff : (1 / t) * (1 - t) = 1 / t - 1 := by field_simp [hθ]
    rw [hcoeff]
    module

/-- SGD-like one-step recurrence `v_{k + 1} = v_k - (γ_k + (1 - β_k) / θ_{k + 1} * η_k) • g_k`
under `θ k ≠ 0`, `θ (k + 1) ≠ 0`, and the cleared-denominator parameter condition. -/
theorem gsgdmAuxV_succ (β γ η θ : ℕ → ℝ) (x₁ : E) (g : ℕ → E)
    {k : ℕ} (hk : 1 ≤ k) (hθk : θ k ≠ 0) (hθk1 : θ (k + 1) ≠ 0)
    (hcond : ∀ j, 2 ≤ j → β j * η j = θ (j + 1) * (1 / θ j - 1) * η (j - 1)) :
    gsgdmAuxV β γ η θ x₁ g (k + 1) =
      gsgdmAuxV β γ η θ x₁ g k - (γ k + (1 - β k) / θ (k + 1) * η k) • g k := by
  have hrew_next : gsgdmAuxV β γ η θ x₁ g (k + 1) =
      gsgdmIter β γ η x₁ g k - γ k • g k - (η k / θ (k + 1)) • gsgdmMomentum β g k := by
    rw [gsgdmAuxV_of_two_le _ _ _ _ _ _ (by omega : 2 ≤ k + 1), Nat.add_sub_cancel,
      gsgdmIter_succ_of_one_le _ _ _ _ _ hk]
    set xk := gsgdmIter β γ η x₁ g k
    set mk := gsgdmMomentum β g k
    have hcomb : xk - γ k • g k - η k • mk - (1 - θ (k + 1)) • xk +
        ((1 - θ (k + 1)) * γ k) • g k =
        θ (k + 1) • (xk - γ k • g k) - η k • mk := by module
    rw [hcomb, smul_sub, smul_smul, smul_smul, one_div_mul_cancel hθk1, one_smul,
      one_div_mul_eq_div]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [hrew_next, gsgdmAuxV_one, gsgdmIter_one, gsgdmMomentum_one, smul_smul]
    have hc : η 1 / θ 2 * (1 - β 1) = (1 - β 1) / θ 2 * η 1 := by ring
    rw [hc]
    module
  · rw [hrew_next, gsgdmMomentum_of_one_le _ _ hk]
    have hv_k : gsgdmAuxV β γ η θ x₁ g k =
        gsgdmIter β γ η x₁ g k - ((1 / θ k - 1) * η (k - 1)) • gsgdmMomentum β g (k - 1) := by
      have hdiff := gsgdmAuxV_sub_iter_eq β γ η θ x₁ g hk hθk
      have hy := gsgdmLookaheadY_sub_gsgdmIter β γ η x₁ g hk
      have hxy : gsgdmIter β γ η x₁ g k - gsgdmLookaheadY β γ η x₁ g k =
          -(η (k - 1) • gsgdmMomentum β g (k - 1)) := by
        rw [← neg_sub, hy]
      rw [hxy, smul_neg, smul_smul] at hdiff
      calc gsgdmAuxV β γ η θ x₁ g k
          = (gsgdmAuxV β γ η θ x₁ g k - gsgdmIter β γ η x₁ g k) + gsgdmIter β γ η x₁ g k := by
            abel
        _ = gsgdmIter β γ η x₁ g k -
              ((1 / θ k - 1) * η (k - 1)) • gsgdmMomentum β g (k - 1) := by
            rw [hdiff]; abel
    rw [hv_k]
    have hc_m : η k / θ (k + 1) * β k = (1 / θ k - 1) * η (k - 1) := by
      have hc := hcond k hk2
      calc η k / θ (k + 1) * β k = (β k * η k) / θ (k + 1) := by ring
        _ = (θ (k + 1) * (1 / θ k - 1) * η (k - 1)) / θ (k + 1) := by rw [hc]
        _ = (1 / θ k - 1) * η (k - 1) := by field_simp [hθk1]
    have hc_g : η k / θ (k + 1) * (1 - β k) = (1 - β k) / θ (k + 1) * η k := by ring
    rw [smul_add, smul_smul, smul_smul, hc_m, hc_g]
    module

/-- Combined statement of the time-varying SGD-like recurrence and lookahead-difference identity
for `gsgdmAuxV`. -/
theorem lem_v_sgd (β γ η θ : ℕ → ℝ) (x₁ : E) (g : ℕ → E)
    (hθ : ∀ j, 1 ≤ j → θ j ≠ 0)
    (hcond : ∀ j, 2 ≤ j → β j * η j = θ (j + 1) * (1 / θ j - 1) * η (j - 1))
    {k : ℕ} (hk : 1 ≤ k) :
    gsgdmAuxV β γ η θ x₁ g (k + 1) =
        gsgdmAuxV β γ η θ x₁ g k - (γ k + (1 - β k) / θ (k + 1) * η k) • g k ∧
      gsgdmAuxV β γ η θ x₁ g k - gsgdmIter β γ η x₁ g k =
        (1 / θ k - 1) • (gsgdmIter β γ η x₁ g k - gsgdmLookaheadY β γ η x₁ g k) :=
  ⟨gsgdmAuxV_succ β γ η θ x₁ g hk (hθ k hk) (hθ (k + 1) (by omega)) hcond,
    gsgdmAuxV_sub_iter_eq β γ η θ x₁ g hk (hθ k hk)⟩

/-- Version of `lem_v_sgd` deduced from the literal divided condition
`β j * η j / η (j - 1) = θ (j + 1) * (1 / θ j - 1)` whenever `η (j - 1) ≠ 0` for `j ≥ 2`. -/
theorem lem_v_sgd_of_div (β γ η θ : ℕ → ℝ) (x₁ : E) (g : ℕ → E)
    (hθ : ∀ j, 1 ≤ j → θ j ≠ 0) (hη : ∀ j, 2 ≤ j → η (j - 1) ≠ 0)
    (hdiv : ∀ j, 2 ≤ j → β j * η j / η (j - 1) = θ (j + 1) * (1 / θ j - 1))
    {k : ℕ} (hk : 1 ≤ k) :
    gsgdmAuxV β γ η θ x₁ g (k + 1) =
        gsgdmAuxV β γ η θ x₁ g k - (γ k + (1 - β k) / θ (k + 1) * η k) • g k ∧
      gsgdmAuxV β γ η θ x₁ g k - gsgdmIter β γ η x₁ g k =
        (1 / θ k - 1) • (gsgdmIter β γ η x₁ g k - gsgdmLookaheadY β γ η x₁ g k) :=
  lem_v_sgd β γ η θ x₁ g hθ
    (fun j hj ↦ by rw [← hdiv j hj, div_mul_cancel₀ _ (hη j hj)]) hk

end AuxSequenceV

/-! ### Discount products `Θ_k`, Lyapunov functions, and stochastic regularity of `v_k` -/

section LyapunovDefs

/-- Recursive discount product sequence `Θ_0 = 1`, `Θ_k = (1 - θ_k) * Θ_{k - 1}`. -/
def gsgdmTheta (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - θ (k + 1)) * gsgdmTheta θ k

@[simp, grind =] theorem gsgdmTheta_zero (θ : ℕ → ℝ) : gsgdmTheta θ 0 = 1 := rfl

@[simp, grind =] theorem gsgdmTheta_succ (θ : ℕ → ℝ) (k : ℕ) :
    gsgdmTheta θ (k + 1) = (1 - θ (k + 1)) * gsgdmTheta θ k := rfl

theorem gsgdmTheta_def (θ : ℕ → ℝ) (k : ℕ) :
    gsgdmTheta θ k = if k = 0 then 1 else (1 - θ k) * gsgdmTheta θ (k - 1) := by
  cases k <;> simp

/-- Strict positivity `0 < gsgdmTheta θ k` whenever `θ j < 1` for all `j ≥ 1`. -/
theorem gsgdmTheta_pos {θ : ℕ → ℝ} (hθ : ∀ j, 1 ≤ j → θ j < 1) (k : ℕ) :
    0 < gsgdmTheta θ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [gsgdmTheta_succ]
    exact mul_pos (sub_pos.mpr (hθ (n + 1) (Nat.le_add_left 1 n))) ih

/-- Time-varying Lyapunov functional
`(1 / Θ_{k - 1}) * (f (y k) - fStar) + p k * ‖v k - xStar‖ ^ 2`. -/
def gsgdmVaryingLyapunov {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (fStar : ℝ)
    (θ p : ℕ → ℝ) (y v : ℕ → E) (xStar : E) (k : ℕ) : ℝ :=
  1 / gsgdmTheta θ (k - 1) * (f (y k) - fStar) + p k * ‖v k - xStar‖ ^ 2

theorem gsgdmVaryingLyapunov_def {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (fStar : ℝ)
    (θ p : ℕ → ℝ) (y v : ℕ → E) (xStar : E) (k : ℕ) :
    gsgdmVaryingLyapunov f fStar θ p y v xStar k =
      1 / gsgdmTheta θ (k - 1) * (f (y k) - fStar) + p k * ‖v k - xStar‖ ^ 2 := rfl

/-- Initial time-varying Lyapunov constant
`Φ_1 = f x₁ - fStar + (θ₁ * θ₂) / (2 * (1 - θ₁) * (θ₂ * γ₁ + (1 - β₁) * η₁)) * ‖x₁ - xStar‖ ^ 2`. -/
def gsgdmVaryingPhiOne {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (fStar : ℝ)
    (β₁ γ₁ η₁ θ₁ θ₂ : ℝ) (x₁ xStar : E) : ℝ :=
  f x₁ - fStar + (θ₁ * θ₂) / (2 * (1 - θ₁) * (θ₂ * γ₁ + (1 - β₁) * η₁)) * ‖x₁ - xStar‖ ^ 2

theorem gsgdmVaryingPhiOne_def {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (fStar : ℝ)
    (β₁ γ₁ η₁ θ₁ θ₂ : ℝ) (x₁ xStar : E) :
    gsgdmVaryingPhiOne f fStar β₁ γ₁ η₁ θ₁ θ₂ x₁ xStar =
      f x₁ - fStar +
        (θ₁ * θ₂) / (2 * (1 - θ₁) * (θ₂ * γ₁ + (1 - β₁) * η₁)) * ‖x₁ - xStar‖ ^ 2 := rfl

end LyapunovDefs

section StochasticAuxV

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

namespace IsStochasticGradOracle

variable {f : E → ℝ} {L σ : ℝ} {β γ η : ℕ → ℝ} {x₁ : E} {g : ℕ → Ω → E}

/-- Predictability (`ℱ (k - 1)`-strong measurability) of the auxiliary sequence `v_k` for
`k ≥ 1`. -/
theorem stronglyMeasurable_gsgdmAuxV (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (θ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gsgdmAuxV β γ η θ x₁ (fun j ↦ g j ω) k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa only [Nat.sub_self, gsgdmAuxV_one] using
      (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] _)
  · have hk1 : 1 ≤ k - 1 := by omega
    have hfun : (fun ω ↦ gsgdmAuxV β γ η θ x₁ (fun j ↦ g j ω) k) =
        fun ω ↦ (1 / θ k) •
          ((gsgdmIter β γ η x₁ (fun j ↦ g j ω) k -
              (1 - θ k) • gsgdmIter β γ η x₁ (fun j ↦ g j ω) (k - 1)) +
            ((1 - θ k) * γ (k - 1)) • g (k - 1) ω) := by
      ext ω; exact gsgdmAuxV_of_two_le β γ η θ x₁ (fun j ↦ g j ω) hk2
    rw [hfun]
    have hx_prev := (h.stronglyMeasurable_gsgdmIter hk1).mono
      (ℱ.mono (by omega : k - 1 - 1 ≤ k - 1))
    exact (((h.stronglyMeasurable_gsgdmIter hk).sub (hx_prev.const_smul (1 - θ k))).add
      ((h.stronglyMeasurable_grad hk1).const_smul ((1 - θ k) * γ (k - 1)))).const_smul (1 / θ k)

end IsStochasticGradOracle

section MemLpAuxV

variable [IsProbabilityMeasure P]

namespace IsStochasticGradOracle

variable {f : E → ℝ} {L σ : ℝ} {β γ η : ℕ → ℝ} {x₁ : E} {g : ℕ → Ω → E}

/-- Square-integrability `MemLp (v_k) 2 P` of the auxiliary sequence `v_k` for every `k : ℕ`. -/
theorem memLp_gsgdmAuxV (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) (θ : ℕ → ℝ) (k : ℕ) :
    MemLp (fun ω ↦ gsgdmAuxV β γ η θ x₁ (fun j ↦ g j ω) k) 2 P := by
  by_cases hk : k ≤ 1
  · have hfun : (fun ω ↦ gsgdmAuxV β γ η θ x₁ (fun j ↦ g j ω) k) = fun _ ↦ x₁ := by
      ext ω; rw [gsgdmAuxV_def, ite_eq_left_iff.mpr fun h0 ↦ absurd hk h0]
    rw [hfun]; exact memLp_const x₁
  · have hk2 : 2 ≤ k := by omega
    have hk1 : 1 ≤ k - 1 := by omega
    have hfun : (fun ω ↦ gsgdmAuxV β γ η θ x₁ (fun j ↦ g j ω) k) =
        (1 / θ k) •
          (((fun ω ↦ gsgdmIter β γ η x₁ (fun j ↦ g j ω) k) -
              (1 - θ k) • fun ω ↦ gsgdmIter β γ η x₁ (fun j ↦ g j ω) (k - 1)) +
            ((1 - θ k) * γ (k - 1)) • g (k - 1)) := by
      ext ω; exact gsgdmAuxV_of_two_le β γ η θ x₁ (fun j ↦ g j ω) hk2
    rw [hfun]
    exact (((h.memLp_gsgdmIter k).sub ((h.memLp_gsgdmIter (k - 1)).const_smul (1 - θ k))).add
      ((h.memLp_grad hk1).const_smul ((1 - θ k) * γ (k - 1)))).const_smul (1 / θ k)

end IsStochasticGradOracle

end MemLpAuxV

end StochasticAuxV

/-! ### General time-varying convex convergence (`thm:cvx-vary`) -/

private lemma integrable_inner_two {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω}
    {U V : Ω → E} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) P :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU hV)

private lemma inner_cancellation_pointwise {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β γ η θ p : ℕ → ℝ) (x₁ xStar : E) (hθ : ∀ j, 1 ≤ j → θ j ∈ Set.Ioo 0 1)
    {k : ℕ} (hk : 1 ≤ k)
    (hp_eq : p k = θ k / (2 * (γ k + (1 - β k) / θ (k + 1) * η k) * gsgdmTheta θ k))
    (hγt_pos : 0 < γ k + (1 - β k) / θ (k + 1) * η k) (gseq : ℕ → E) :
    let x := gsgdmIter β γ η x₁ gseq
    let y := gsgdmLookaheadY β γ η x₁ gseq
    let v := gsgdmAuxV β γ η θ x₁ gseq
    let γt := γ k + (1 - β k) / θ (k + 1) * η k
    (1 / gsgdmTheta θ (k - 1)) • (x k - y k) +
      (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) • (x k - xStar) +
      (2 * p k * γt) • (xStar - v k) = 0 := by
  intro x y v γt
  have hθk : θ k ∈ Set.Ioo 0 1 := hθ k hk
  have hΘk1_pos : 0 < gsgdmTheta θ (k - 1) := gsgdmTheta_pos (fun j hj ↦ (hθ j hj).2) (k - 1)
  have hΘk_pos : 0 < gsgdmTheta θ k := gsgdmTheta_pos (fun j hj ↦ (hθ j hj).2) k
  have hΘ_step : gsgdmTheta θ k = (1 - θ k) * gsgdmTheta θ (k - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp
  have h2pγ : 2 * p k * γt = θ k / gsgdmTheta θ k := by
    have hγt_ne : γt ≠ 0 := hγt_pos.ne'
    calc 2 * p k * γt = 2 * (θ k / (2 * γt * gsgdmTheta θ k)) * γt := by rw [hp_eq]
      _ = θ k / gsgdmTheta θ k := by field_simp [hγt_ne, hΘk_pos.ne']
  have hv_sub : xStar - v k = (xStar - x k) - (1 / θ k - 1) • (x k - y k) := by
    have hd := gsgdmAuxV_sub_iter_eq β γ η θ x₁ gseq hk hθk.1.ne'
    dsimp only [v, x, y] at hd ⊢
    rw [← hd]
    abel
  rw [h2pγ, hv_sub]
  have hgroup :
      (1 / gsgdmTheta θ (k - 1)) • (x k - y k) +
        (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) • (x k - xStar) +
        (θ k / gsgdmTheta θ k) • ((xStar - x k) - (1 / θ k - 1) • (x k - y k)) =
      (1 / gsgdmTheta θ (k - 1) - (θ k / gsgdmTheta θ k) * (1 / θ k - 1)) • (x k - y k) +
        ((1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) - θ k / gsgdmTheta θ k) •
          (x k - xStar) := by
    module
  have hc1 : 1 / gsgdmTheta θ (k - 1) - (θ k / gsgdmTheta θ k) * (1 / θ k - 1) = 0 := by
    rw [hΘ_step]
    have h1 : 1 - θ k ≠ 0 := (sub_pos.mpr hθk.2).ne'
    have h2 : θ k ≠ 0 := hθk.1.ne'
    have h3 : gsgdmTheta θ (k - 1) ≠ 0 := hΘk1_pos.ne'
    field_simp [h1, h2, h3]; ring
  have hc2 : (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) - θ k / gsgdmTheta θ k = 0 := by
    rw [hΘ_step]
    have h1 : 1 - θ k ≠ 0 := (sub_pos.mpr hθk.2).ne'
    have h3 : gsgdmTheta θ (k - 1) ≠ 0 := hΘk1_pos.ne'
    field_simp [h1, h3]; ring
  rw [hgroup, hc1, hc2, zero_smul, zero_smul, add_zero]

section VaryingConvexTheorem

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma lyapunov_pointwise_step {f : E → ℝ} {L : ℝ} (hsmooth : IsLSmooth L f)
    (hconv : ConvexOn ℝ Set.univ f) (β γ η θ p : ℕ → ℝ) (x₁ xStar : E)
    (hθ : ∀ j, 1 ≤ j → θ j ∈ Set.Ioo 0 1)
    (hcond : ∀ j, 2 ≤ j → β j * η j = θ (j + 1) * (1 / θ j - 1) * η (j - 1))
    {k : ℕ} (hk : 1 ≤ k) (hp : p (k + 1) ≤ p k)
    (hp_eq : p k = θ k / (2 * (γ k + (1 - β k) / θ (k + 1) * η k) * gsgdmTheta θ k))
    (hγt_pos : 0 < γ k + (1 - β k) / θ (k + 1) * η k)
    (gseq : ℕ → E) :
    let x := gsgdmIter β γ η x₁ gseq
    let y := gsgdmLookaheadY β γ η x₁ gseq
    let v := gsgdmAuxV β γ η θ x₁ gseq
    let γt := γ k + (1 - β k) / θ (k + 1) * η k
    gsgdmVaryingLyapunov f (f xStar) θ p y v xStar (k + 1) -
        gsgdmVaryingLyapunov f (f xStar) θ p y v xStar k ≤
      (-(γ k / gsgdmTheta θ k)) * ⟪gradient f (x k), gseq k⟫_ℝ +
        (L * γ k ^ 2 / (2 * gsgdmTheta θ k) + p k * γt ^ 2) * ‖gseq k‖ ^ 2 +
        2 * p k * γt * ⟪gseq k, xStar - v k⟫_ℝ +
        (1 / gsgdmTheta θ (k - 1)) * ⟪gradient f (x k), x k - y k⟫_ℝ +
        (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) * ⟪gradient f (x k), x k - xStar⟫_ℝ := by
  intro x y v γt
  have hθk : θ k ∈ Set.Ioo 0 1 := hθ k hk
  have hθk1 : θ (k + 1) ∈ Set.Ioo 0 1 := hθ (k + 1) (by omega)
  have hΘk1_pos : 0 < gsgdmTheta θ (k - 1) := gsgdmTheta_pos (fun j hj ↦ (hθ j hj).2) (k - 1)
  have hΘk_pos : 0 < gsgdmTheta θ k := gsgdmTheta_pos (fun j hj ↦ (hθ j hj).2) k
  have hΘ_step : gsgdmTheta θ k = (1 - θ k) * gsgdmTheta θ (k - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp
  have hdiff_Θ_nn : 0 ≤ 1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1) := by
    rw [hΘ_step]
    have h1θk : 0 < 1 - θ k := sub_pos.mpr hθk.2
    have heq : 1 / ((1 - θ k) * gsgdmTheta θ (k - 1)) - 1 / gsgdmTheta θ (k - 1) =
        θ k / ((1 - θ k) * gsgdmTheta θ (k - 1)) := by
      have hne1 : 1 - θ k ≠ 0 := h1θk.ne'
      have hne2 : gsgdmTheta θ (k - 1) ≠ 0 := hΘk1_pos.ne'
      field_simp [hne1, hne2]; ring
    rw [heq]
    exact (div_pos hθk.1 (mul_pos h1θk hΘk1_pos)).le
  have hΦ_diff : gsgdmVaryingLyapunov f (f xStar) θ p y v xStar (k + 1) -
      gsgdmVaryingLyapunov f (f xStar) θ p y v xStar k ≤
      1 / gsgdmTheta θ (k - 1) * (f (y (k + 1)) - f (y k)) +
        (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) * (f (y (k + 1)) - f xStar) +
        p k * (‖v (k + 1) - xStar‖ ^ 2 - ‖v k - xStar‖ ^ 2) := by
    rw [gsgdmVaryingLyapunov_def, gsgdmVaryingLyapunov_def, Nat.add_sub_cancel]
    have hp_sq : p (k + 1) * ‖v (k + 1) - xStar‖ ^ 2 ≤ p k * ‖v (k + 1) - xStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    linarith
  have hv_succ : v (k + 1) = v k - γt • gseq k :=
    gsgdmAuxV_succ β γ η θ x₁ gseq hk hθk.1.ne' hθk1.1.ne' hcond
  have hv_sq : ‖v (k + 1) - xStar‖ ^ 2 - ‖v k - xStar‖ ^ 2 =
      γt ^ 2 * ‖gseq k‖ ^ 2 + 2 * γt * ⟪gseq k, xStar - v k⟫_ℝ := by
    rw [hv_succ, show v k - γt • gseq k - xStar = (v k - xStar) - γt • gseq k by abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγt_pos.le, mul_pow, real_inner_smul_right,
      real_inner_comm (gseq k), show xStar - v k = -(v k - xStar) by abel, inner_neg_right]
    ring
  have hy_smooth : f (y (k + 1)) ≤
      f (x k) - γ k * ⟪gradient f (x k), gseq k⟫_ℝ + L * γ k ^ 2 / 2 * ‖gseq k‖ ^ 2 := by
    have hub := hsmooth.apply_le_add_inner_add_half_norm_sq (x k) (y (k + 1))
    have hdiff : y (k + 1) - x k = -(γ k • gseq k) := by
      dsimp only [y, x]
      rw [gsgdmLookaheadY_succ_of_one_le _ _ _ _ _ hk]
      abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hub
    linarith
  have hconv_low := (convexOn_univ_iff_gradient_lower hsmooth.differentiable).mp hconv
  have htan1 : f (x k) - f (y k) ≤ ⟪gradient f (x k), x k - y k⟫_ℝ := by
    have ht := hconv_low (x k) (y k)
    rw [show y k - x k = -(x k - y k) by abel, inner_neg_right] at ht
    linarith
  have htan2 : f (x k) - f xStar ≤ ⟪gradient f (x k), x k - xStar⟫_ℝ := by
    have ht := hconv_low (x k) xStar
    rw [show xStar - x k = -(x k - xStar) by abel, inner_neg_right] at ht
    linarith
  have hpk_nn : 0 ≤ p k := by rw [hp_eq]; exact div_nonneg hθk.1.le (by positivity)
  have h1 : 1 / gsgdmTheta θ (k - 1) * (f (y (k + 1)) - f (y k)) +
      (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) * (f (y (k + 1)) - f xStar) =
      1 / gsgdmTheta θ k * f (y (k + 1)) - 1 / gsgdmTheta θ (k - 1) * f (y k) -
        (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) * f xStar := by ring
  have h2 : 1 / gsgdmTheta θ k * f (y (k + 1)) ≤
      1 / gsgdmTheta θ k * f (x k) - (γ k / gsgdmTheta θ k) * ⟪gradient f (x k), gseq k⟫_ℝ +
        (L * γ k ^ 2 / (2 * gsgdmTheta θ k)) * ‖gseq k‖ ^ 2 := by
    calc 1 / gsgdmTheta θ k * f (y (k + 1))
        ≤ 1 / gsgdmTheta θ k * (f (x k) - γ k * ⟪gradient f (x k), gseq k⟫_ℝ +
            L * γ k ^ 2 / 2 * ‖gseq k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hy_smooth (one_div_nonneg.mpr hΘk_pos.le)
      _ = _ := by ring
  have h3 : 1 / gsgdmTheta θ (k - 1) * (f (x k) - f (y k)) ≤
      1 / gsgdmTheta θ (k - 1) * ⟪gradient f (x k), x k - y k⟫_ℝ :=
    mul_le_mul_of_nonneg_left htan1 (one_div_nonneg.mpr hΘk1_pos.le)
  have h4 : (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) * (f (x k) - f xStar) ≤
      (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) * ⟪gradient f (x k), x k - xStar⟫_ℝ :=
    mul_le_mul_of_nonneg_left htan2 hdiff_Θ_nn
  have hpk_eq : p k * (‖v (k + 1) - xStar‖ ^ 2 - ‖v k - xStar‖ ^ 2) =
      p k * γt ^ 2 * ‖gseq k‖ ^ 2 + 2 * p k * γt * ⟪gseq k, xStar - v k⟫_ℝ := by
    rw [hv_sq]; ring
  have hsplit : 1 / gsgdmTheta θ k * f (x k) - 1 / gsgdmTheta θ (k - 1) * f (y k) -
      (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) * f xStar =
      1 / gsgdmTheta θ (k - 1) * (f (x k) - f (y k)) +
        (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) * (f (x k) - f xStar) := by ring
  have hnorm_split : (L * γ k ^ 2 / (2 * gsgdmTheta θ k) + p k * γt ^ 2) * ‖gseq k‖ ^ 2 =
      L * γ k ^ 2 / (2 * gsgdmTheta θ k) * ‖gseq k‖ ^ 2 + p k * γt ^ 2 * ‖gseq k‖ ^ 2 :=
    add_mul _ _ _
  linarith


/-- General time-varying expected suboptimality bound at the lookahead point `y_t` relative to any
comparison point `xStar : E` (in particular, any global minimizer) on a convex `L`-smooth objective
`f` under a filtered bounded-variance stochastic gradient oracle, using the cleared-denominator
momentum condition `β_k * η_k = θ_{k + 1} * (1 / θ_k - 1) * η_{k - 1}` and explicit positivity
`0 < γ k` guarding division by zero in the step-size inequality. -/
theorem suboptimality_convex_varying
    {f : E → ℝ} {L σ : ℝ} {β γ η θ : ℕ → ℝ} {x₁ xStar : E} {g : ℕ → Ω → E}
    (horacle : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (hconv : ConvexOn ℝ Set.univ f)
    (hθ : ∀ k, 1 ≤ k → θ k ∈ Set.Ioo 0 1)
    (hcond : ∀ k, 2 ≤ k → β k * η k = θ (k + 1) * (1 / θ k - 1) * η (k - 1))
    (hγ_pos : ∀ k, 1 ≤ k → 0 < γ k)
    (hlr0 : ∀ k, 1 ≤ k → 0 < γ k + (1 - β k) / θ (k + 1) * η k)
    (hlr1 : ∀ k, 1 ≤ k →
      0 ≤ 2 - L * γ k - θ k * (1 - β k) * η k / (θ (k + 1) * γ k) - θ k)
    (hlr2 : ∀ k, 1 ≤ k →
      θ (k + 2) / ((1 - θ (k + 1)) * (θ (k + 2) * γ (k + 1) + (1 - β (k + 1)) * η (k + 1))) ≤
        θ k / (θ (k + 1) * γ k + (1 - β k) * η k))
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, f (gsgdmLookaheadY β γ η x₁ (fun j ↦ g j ω) t) ∂P - f xStar ≤
      gsgdmVaryingPhiOne f (f xStar) (β 1) (γ 1) (η 1) (θ 1) (θ 2) x₁ xStar *
          gsgdmTheta θ (t - 1) +
        σ ^ 2 * ∑ k ∈ Finset.Icc 1 (t - 1),
          gsgdmTheta θ (t - 1) / (2 * gsgdmTheta θ k) *
            (L * γ k ^ 2 + θ k * (γ k + (1 - β k) / θ (k + 1) * η k)) := by
  have hsmooth := horacle.isLSmooth
  have hL : 0 < L := hsmooth.pos
  let γt : ℕ → ℝ := fun k ↦ γ k + (1 - β k) / θ (k + 1) * η k
  let p : ℕ → ℝ := fun k ↦ θ k / (2 * γt k * gsgdmTheta θ k)
  let x : ℕ → Ω → E := fun k ω ↦ gsgdmIter β γ η x₁ (fun j ↦ g j ω) k
  let y : ℕ → Ω → E := fun k ω ↦ gsgdmLookaheadY β γ η x₁ (fun j ↦ g j ω) k
  let v : ℕ → Ω → E := fun k ω ↦ gsgdmAuxV β γ η θ x₁ (fun j ↦ g j ω) k
  let Φ : ℕ → ℝ :=
    fun k ↦ ∫ ω, gsgdmVaryingLyapunov f (f xStar) θ p (fun i ↦ y i ω) (fun i ↦ v i ω) xStar k ∂P
  have hΘ_pos : ∀ k, 0 < gsgdmTheta θ k := gsgdmTheta_pos fun j hj ↦ (hθ j hj).2
  have hp_pos : ∀ {k}, 1 ≤ k → 0 < p k := fun {k} hk ↦ by
    have hθk := (hθ k hk).1
    have hγtk := hlr0 k hk
    have hΘk := hΘ_pos k
    dsimp only [p, γt]
    exact div_pos hθk (by positivity)
  have hp_mono : ∀ {k}, 1 ≤ k → p (k + 1) ≤ p k := fun {k} hk ↦ by
    have hθk1 := hθ (k + 1) (by omega)
    have hθk2 := hθ (k + 2) (by omega)
    have h1θk1 : 0 < 1 - θ (k + 1) := sub_pos.mpr hθk1.2
    have hΘk := hΘ_pos k
    have hγtk := hlr0 k hk
    have hγtk1 := hlr0 (k + 1) (by omega)
    have heq_lhs : p (k + 1) = (θ (k + 1) / (2 * gsgdmTheta θ k)) *
        (θ (k + 2) / ((1 - θ (k + 1)) *
          (θ (k + 2) * γ (k + 1) + (1 - β (k + 1)) * η (k + 1)))) := by
      dsimp only [p, γt]
      rw [gsgdmTheta_succ]
      have hne1 : 1 - θ (k + 1) ≠ 0 := h1θk1.ne'
      have hne2 : θ (k + 2) ≠ 0 := hθk2.1.ne'
      have hne3 : gsgdmTheta θ k ≠ 0 := hΘk.ne'
      have hne4 : γ (k + 1) + (1 - β (k + 1)) / θ (k + 2) * η (k + 1) ≠ 0 := hγtk1.ne'
      have hne5 : θ (k + 2) * γ (k + 1) + (1 - β (k + 1)) * η (k + 1) ≠ 0 := by
        have hrel : θ (k + 2) * γ (k + 1) + (1 - β (k + 1)) * η (k + 1) =
            θ (k + 2) * (γ (k + 1) + (1 - β (k + 1)) / θ (k + 2) * η (k + 1)) := by
          field_simp [hne2]
        rw [hrel]
        exact mul_ne_zero hne2 hne4
      field_simp [hne1, hne2, hne3, hne4, hne5]
    have heq_rhs : p k = (θ (k + 1) / (2 * gsgdmTheta θ k)) *
        (θ k / (θ (k + 1) * γ k + (1 - β k) * η k)) := by
      dsimp only [p, γt]
      have hne1 : θ (k + 1) ≠ 0 := hθk1.1.ne'
      have hne2 : gsgdmTheta θ k ≠ 0 := hΘk.ne'
      have hne3 : γ k + (1 - β k) / θ (k + 1) * η k ≠ 0 := hγtk.ne'
      have hne4 : θ (k + 1) * γ k + (1 - β k) * η k ≠ 0 := by
        have hrel : θ (k + 1) * γ k + (1 - β k) * η k =
            θ (k + 1) * (γ k + (1 - β k) / θ (k + 1) * η k) := by
          field_simp [hne1]
        rw [hrel]
        exact mul_ne_zero hne1 hne3
      field_simp [hne1, hne2, hne3, hne4]
    rw [heq_lhs, heq_rhs]
    exact mul_le_mul_of_nonneg_left (hlr2 k hk)
      (div_nonneg hθk1.1.le (mul_pos zero_lt_two hΘk).le)
  have hΦ_int : ∀ k, Integrable (fun ω ↦
      gsgdmVaryingLyapunov f (f xStar) θ p (fun i ↦ y i ω) (fun i ↦ v i ω) xStar k) P := fun k ↦ by
    have hf_int : Integrable (fun ω ↦ 1 / gsgdmTheta θ (k - 1) * (f (y k ω) - f xStar)) P :=
      ((horacle.integrable_apply_gsgdmLookaheadY k).sub (integrable_const (f xStar))).const_mul _
    have hv_int : Integrable (fun ω ↦ p k * ‖v k ω - xStar‖ ^ 2) P :=
      (((horacle.memLp_gsgdmAuxV θ k).sub (memLp_const xStar)).integrable_norm_pow
        (by norm_num)).const_mul _
    exact hf_int.add hv_int
  have hstep : ∀ {k}, 1 ≤ k → Φ (k + 1) - Φ k ≤
      σ ^ 2 * (gsgdmTheta θ k * 2)⁻¹ * (L * γ k ^ 2 + θ k * γt k) := fun {k} hk ↦ by
    have hθk := hθ k hk
    have hθk1 := hθ (k + 1) (by omega)
    have hΘk1_pos := hΘ_pos (k - 1)
    have hΘk_pos := hΘ_pos k
    have hγtk := hlr0 k hk
    have hγk := hγ_pos k hk
    have hgrad_L2 : MemLp (fun ω ↦ gradient f (x k ω)) 2 P := horacle.memLp_gradient_gsgdmIter k
    have hg_L2 : MemLp (g k) 2 P := horacle.memLp_grad hk
    have hx_sub_y_L2 : MemLp (fun ω ↦ x k ω - y k ω) 2 P :=
      (horacle.memLp_gsgdmIter k).sub (horacle.memLp_gsgdmLookaheadY k)
    have hx_sub_star_L2 : MemLp (fun ω ↦ x k ω - xStar) 2 P :=
      (horacle.memLp_gsgdmIter k).sub (memLp_const xStar)
    have hstar_sub_v_L2 : MemLp (fun ω ↦ xStar - v k ω) 2 P :=
      (memLp_const xStar).sub (horacle.memLp_gsgdmAuxV θ k)
    let f1 : Ω → ℝ := fun ω ↦ (-(γ k / gsgdmTheta θ k)) * ⟪gradient f (x k ω), g k ω⟫_ℝ
    let f2 : Ω → ℝ := fun ω ↦ (L * γ k ^ 2 / (2 * gsgdmTheta θ k) + p k * γt k ^ 2) * ‖g k ω‖ ^ 2
    let f3 : Ω → ℝ := fun ω ↦ 2 * p k * γt k * ⟪g k ω, xStar - v k ω⟫_ℝ
    let f4 : Ω → ℝ := fun ω ↦ 1 / gsgdmTheta θ (k - 1) * ⟪gradient f (x k ω), x k ω - y k ω⟫_ℝ
    let f5 : Ω → ℝ := fun ω ↦
      (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) * ⟪gradient f (x k ω), x k ω - xStar⟫_ℝ
    have h1_int : Integrable f1 P := (integrable_inner_two hgrad_L2 hg_L2).const_mul _
    have h2_int : Integrable f2 P := (hg_L2.integrable_norm_pow (by norm_num)).const_mul _
    have h3_int : Integrable f3 P := (integrable_inner_two hg_L2 hstar_sub_v_L2).const_mul _
    have h4_int : Integrable f4 P := (integrable_inner_two hgrad_L2 hx_sub_y_L2).const_mul _
    have h5_int : Integrable f5 P := (integrable_inner_two hgrad_L2 hx_sub_star_L2).const_mul _
    have hrhs_int : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω + f4 ω + f5 ω) P :=
      (((h1_int.add h2_int).add h3_int).add h4_int).add h5_int
    have hpw : ∀ ω : Ω,
        gsgdmVaryingLyapunov f (f xStar) θ p (fun i ↦ y i ω) (fun i ↦ v i ω) xStar (k + 1) -
            gsgdmVaryingLyapunov f (f xStar) θ p (fun i ↦ y i ω) (fun i ↦ v i ω) xStar k ≤
          f1 ω + f2 ω + f3 ω + f4 ω + f5 ω := fun ω ↦
      lyapunov_pointwise_step hsmooth hconv β γ η θ p x₁ xStar hθ hcond hk (hp_mono hk) rfl hγtk
        (fun j ↦ g j ω)
    have h12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := h1_int.add h2_int
    have h13 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) P := h12.add h3_int
    have h14 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω + f4 ω) P := h13.add h4_int
    have hsplit_rhs : ∫ ω, f1 ω + f2 ω + f3 ω + f4 ω + f5 ω ∂P =
        ∫ ω, f1 ω ∂P + ∫ ω, f2 ω ∂P + ∫ ω, f3 ω ∂P + ∫ ω, f4 ω ∂P + ∫ ω, f5 ω ∂P := by
      rw [integral_add h14 h5_int, integral_add h13 h4_int, integral_add h12 h3_int,
        integral_add h1_int h2_int]
    have hint := integral_mono ((hΦ_int (k + 1)).sub (hΦ_int k)) hrhs_int hpw
    simp only [Pi.sub_apply] at hint
    rw [integral_sub (hΦ_int (k + 1)) (hΦ_int k), hsplit_rhs] at hint
    dsimp only [f1, f2, f3, f4, f5] at hint
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul] at hint
    have hgrad_meas : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gradient f (x k ω)) :=
      hsmooth.continuous_gradient.comp_stronglyMeasurable (horacle.stronglyMeasurable_gsgdmIter hk)
    have hv_meas : StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ xStar - v k ω) :=
      stronglyMeasurable_const.sub (horacle.stronglyMeasurable_gsgdmAuxV θ hk)
    have ht1 : ∫ ω, ⟪gradient f (x k ω), g k ω⟫_ℝ ∂P = ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P := by
      simpa only [x, real_inner_self_eq_norm_sq] using
        horacle.integral_inner_stochGrad_left_eq hk hgrad_meas hgrad_L2
    have ht2 : ∫ ω, ⟪g k ω, xStar - v k ω⟫_ℝ ∂P =
        ∫ ω, ⟪gradient f (x k ω), xStar - v k ω⟫_ℝ ∂P :=
      horacle.integral_inner_stochGrad_right_eq hk hv_meas hstar_sub_v_L2
    have ht3 : ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ (∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P) + σ ^ 2 :=
      horacle.integral_norm_stochGrad_sq_le hk
    have hcomb_int :
        2 * p k * γt k * (∫ ω, ⟪gradient f (x k ω), xStar - v k ω⟫_ℝ ∂P) +
          (1 / gsgdmTheta θ (k - 1)) * (∫ ω, ⟪gradient f (x k ω), x k ω - y k ω⟫_ℝ ∂P) +
          (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) *
            (∫ ω, ⟪gradient f (x k ω), x k ω - xStar⟫_ℝ ∂P) = 0 := by
      let g1 : Ω → ℝ := fun ω ↦ 1 / gsgdmTheta θ (k - 1) * ⟪gradient f (x k ω), x k ω - y k ω⟫_ℝ
      let g2 : Ω → ℝ := fun ω ↦
        (1 / gsgdmTheta θ k - 1 / gsgdmTheta θ (k - 1)) * ⟪gradient f (x k ω), x k ω - xStar⟫_ℝ
      let g3 : Ω → ℝ := fun ω ↦ (2 * p k * γt k) * ⟪gradient f (x k ω), xStar - v k ω⟫_ℝ
      have hi1 : Integrable g1 P := h4_int
      have hi2 : Integrable g2 P := h5_int
      have hi12 : Integrable (fun ω ↦ g1 ω + g2 ω) P := hi1.add hi2
      have hi3 : Integrable g3 P := (integrable_inner_two hgrad_L2 hstar_sub_v_L2).const_mul _
      have hsum_eq : (fun ω ↦ g1 ω + g2 ω + g3 ω) = 0 := by
        ext ω
        dsimp only [g1, g2, g3]
        rw [Pi.zero_apply, ← real_inner_smul_right, ← real_inner_smul_right,
          ← real_inner_smul_right, ← inner_add_right, ← inner_add_right,
          inner_cancellation_pointwise β γ η θ p x₁ xStar hθ hk rfl hγtk (fun j ↦ g j ω),
          inner_zero_right]
      have hpull : ∫ ω, g1 ω ∂P + ∫ ω, g2 ω ∂P + ∫ ω, g3 ω ∂P = 0 := by
        rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, hsum_eq]; simp
      dsimp only [g1, g2, g3] at hpull
      rw [integral_const_mul, integral_const_mul, integral_const_mul] at hpull
      linarith
    have hcoef_g : 0 ≤ L * γ k ^ 2 / (2 * gsgdmTheta θ k) + p k * γt k ^ 2 := by
      have := hp_pos hk
      positivity
    have hg_scaled := mul_le_mul_of_nonneg_left ht3 hcoef_g
    have hgrad_coef_le :
        (L * γ k ^ 2 / (2 * gsgdmTheta θ k) + p k * γt k ^ 2) - γ k / gsgdmTheta θ k ≤ 0 := by
      have hid : (L * γ k ^ 2 / (2 * gsgdmTheta θ k) + p k * γt k ^ 2) - γ k / gsgdmTheta θ k =
          -(γ k / (2 * gsgdmTheta θ k)) *
            (2 - L * γ k - θ k * (1 - β k) * η k / (θ (k + 1) * γ k) - θ k) := by
        dsimp only [p, γt]
        have h1 : θ (k + 1) ≠ 0 := hθk1.1.ne'
        have h2 : gsgdmTheta θ k ≠ 0 := hΘk_pos.ne'
        have h3 : γ k ≠ 0 := hγk.ne'
        have h4 : γ k + (1 - β k) / θ (k + 1) * η k ≠ 0 := hγtk.ne'
        field_simp [h1, h2, h3, h4]; ring
      rw [hid]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (hlr1 k hk)
    have hgrad_nn : 0 ≤ ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdrop := mul_le_mul_of_nonneg_right hgrad_coef_le hgrad_nn
    have hnoise_eq : (L * γ k ^ 2 / (2 * gsgdmTheta θ k) + p k * γt k ^ 2) * σ ^ 2 =
        σ ^ 2 * (gsgdmTheta θ k * 2)⁻¹ * (L * γ k ^ 2 + θ k * γt k) := by
      dsimp only [p, γt]
      have h1 : gsgdmTheta θ k ≠ 0 := hΘk_pos.ne'
      have h2 : γ k + (1 - β k) / θ (k + 1) * η k ≠ 0 := hγtk.ne'
      field_simp [h1, h2]
    dsimp only [Φ] at hint ⊢
    rw [ht1, ht2] at hint
    linarith
  have htel : Φ t - Φ 1 ≤
      ∑ k ∈ Finset.Icc 1 (t - 1),
        σ ^ 2 * (gsgdmTheta θ k * 2)⁻¹ * (L * γ k ^ 2 + θ k * γt k) := by
    have hsum_tel : ∑ k ∈ Finset.Icc 1 (t - 1), (Φ (k + 1) - Φ k) = Φ t - Φ 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih (Nat.le_add_left 1 n)]
        ring
    rw [← hsum_tel]
    exact Finset.sum_le_sum fun k hk ↦ hstep (Finset.mem_Icc.mp hk).1
  have hΦ1 : Φ 1 = gsgdmVaryingPhiOne f (f xStar) (β 1) (γ 1) (η 1) (θ 1) (θ 2) x₁ xStar := by
    have hθ1 := hθ 1 le_rfl
    have hθ2 := hθ 2 (by omega)
    have hγt1 := hlr0 1 le_rfl
    have hcoef : p 1 = (θ 1 * θ 2) / (2 * (1 - θ 1) * (θ 2 * γ 1 + (1 - β 1) * η 1)) := by
      dsimp only [p, γt]
      rw [gsgdmTheta_succ, gsgdmTheta_zero, mul_one]
      have h1 : 1 - θ 1 ≠ 0 := (sub_pos.mpr hθ1.2).ne'
      have h2 : θ 2 ≠ 0 := hθ2.1.ne'
      have h3 : γ 1 + (1 - β 1) / θ 2 * η 1 ≠ 0 := hγt1.ne'
      have h4 : θ 2 * γ 1 + (1 - β 1) * η 1 ≠ 0 := by
        have hrel : θ 2 * γ 1 + (1 - β 1) * η 1 = θ 2 * (γ 1 + (1 - β 1) / θ 2 * η 1) := by
          field_simp [h2]
        rw [hrel]
        exact mul_ne_zero h2 h3
      field_simp [h1, h2, h3, h4]
    dsimp only [Φ]
    simp only [gsgdmVaryingLyapunov_def, Nat.sub_self, gsgdmTheta_zero, div_one, one_mul,
      y, v, gsgdmLookaheadY_one, gsgdmAuxV_one, integral_const, probReal_univ, one_smul,
      gsgdmVaryingPhiOne_def, hcoef]
  have hlow : (1 / gsgdmTheta θ (t - 1)) *
      (∫ ω, f (y t ω) ∂P - f xStar) ≤ Φ t := by
    have hpt_nn : 0 ≤ p t := (hp_pos ht).le
    have hterm_nn : 0 ≤ ∫ ω, p t * ‖v t ω - xStar‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ mul_nonneg hpt_nn (sq_nonneg _)
    have hf_int : Integrable (fun ω ↦ 1 / gsgdmTheta θ (t - 1) * (f (y t ω) - f xStar)) P :=
      ((horacle.integrable_apply_gsgdmLookaheadY t).sub (integrable_const (f xStar))).const_mul _
    have hv_int : Integrable (fun ω ↦ p t * ‖v t ω - xStar‖ ^ 2) P :=
      (((horacle.memLp_gsgdmAuxV θ t).sub (memLp_const xStar)).integrable_norm_pow
        (by norm_num)).const_mul _
    have hfn : (fun ω ↦ gsgdmVaryingLyapunov f (f xStar) θ p
        (fun i ↦ y i ω) (fun i ↦ v i ω) xStar t) =
        fun ω ↦ 1 / gsgdmTheta θ (t - 1) * (f (y t ω) - f xStar) + p t * ‖v t ω - xStar‖ ^ 2 :=
      funext fun _ ↦ gsgdmVaryingLyapunov_def _ _ _ _ _ _ _ _
    have hadd : Φ t = (1 / gsgdmTheta θ (t - 1)) * (∫ ω, f (y t ω) ∂P - f xStar) +
        ∫ ω, p t * ‖v t ω - xStar‖ ^ 2 ∂P := by
      dsimp only [Φ]
      rw [hfn, integral_add hf_int hv_int, integral_const_mul,
        integral_sub (horacle.integrable_apply_gsgdmLookaheadY t) (integrable_const (f xStar)),
        integral_const, probReal_univ, one_smul]
    linarith
  have hΘt1_pos : 0 < gsgdmTheta θ (t - 1) := hΘ_pos (t - 1)
  have hle : Φ t ≤ gsgdmVaryingPhiOne f (f xStar) (β 1) (γ 1) (η 1) (θ 1) (θ 2) x₁ xStar +
      ∑ k ∈ Finset.Icc 1 (t - 1),
        σ ^ 2 * (gsgdmTheta θ k * 2)⁻¹ * (L * γ k ^ 2 + θ k * γt k) := by
    linarith [htel, hΦ1]
  have hmul := mul_le_mul_of_nonneg_left (hlow.trans hle) hΘt1_pos.le
  have hlhs_eq : gsgdmTheta θ (t - 1) *
      ((1 / gsgdmTheta θ (t - 1)) * (∫ ω, f (y t ω) ∂P - f xStar)) =
      ∫ ω, f (y t ω) ∂P - f xStar := by
    field_simp [hΘt1_pos.ne']
  have hrhs_eq : gsgdmTheta θ (t - 1) *
      (gsgdmVaryingPhiOne f (f xStar) (β 1) (γ 1) (η 1) (θ 1) (θ 2) x₁ xStar +
        ∑ k ∈ Finset.Icc 1 (t - 1),
          σ ^ 2 * (gsgdmTheta θ k * 2)⁻¹ * (L * γ k ^ 2 + θ k * γt k)) =
      gsgdmVaryingPhiOne f (f xStar) (β 1) (γ 1) (η 1) (θ 1) (θ 2) x₁ xStar *
          gsgdmTheta θ (t - 1) +
        σ ^ 2 * ∑ k ∈ Finset.Icc 1 (t - 1),
          gsgdmTheta θ (t - 1) / (2 * gsgdmTheta θ k) * (L * γ k ^ 2 + θ k * γt k) := by
    rw [mul_add, mul_comm (gsgdmTheta θ (t - 1)) (gsgdmVaryingPhiOne _ _ _ _ _ _ _ _ _),
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hlhs_eq, hrhs_eq] at hmul
  exact hmul

/-- Version of `suboptimality_convex_varying` deduced from the literal divided condition
`β k * η k / η (k - 1) = θ (k + 1) * (1 / θ k - 1)` whenever `η (k - 1) ≠ 0` for `k ≥ 2`. -/
theorem suboptimality_convex_varying_of_div
    {f : E → ℝ} {L σ : ℝ} {β γ η θ : ℕ → ℝ} {x₁ xStar : E} {g : ℕ → Ω → E}
    (horacle : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (hconv : ConvexOn ℝ Set.univ f)
    (hθ : ∀ k, 1 ≤ k → θ k ∈ Set.Ioo 0 1)
    (hη : ∀ k, 2 ≤ k → η (k - 1) ≠ 0)
    (hdiv : ∀ k, 2 ≤ k → β k * η k / η (k - 1) = θ (k + 1) * (1 / θ k - 1))
    (hγ_pos : ∀ k, 1 ≤ k → 0 < γ k)
    (hlr0 : ∀ k, 1 ≤ k → 0 < γ k + (1 - β k) / θ (k + 1) * η k)
    (hlr1 : ∀ k, 1 ≤ k →
      0 ≤ 2 - L * γ k - θ k * (1 - β k) * η k / (θ (k + 1) * γ k) - θ k)
    (hlr2 : ∀ k, 1 ≤ k →
      θ (k + 2) / ((1 - θ (k + 1)) * (θ (k + 2) * γ (k + 1) + (1 - β (k + 1)) * η (k + 1))) ≤
        θ k / (θ (k + 1) * γ k + (1 - β k) * η k))
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, f (gsgdmLookaheadY β γ η x₁ (fun j ↦ g j ω) t) ∂P - f xStar ≤
      gsgdmVaryingPhiOne f (f xStar) (β 1) (γ 1) (η 1) (θ 1) (θ 2) x₁ xStar *
          gsgdmTheta θ (t - 1) +
        σ ^ 2 * ∑ k ∈ Finset.Icc 1 (t - 1),
          gsgdmTheta θ (t - 1) / (2 * gsgdmTheta θ k) *
            (L * γ k ^ 2 + θ k * (γ k + (1 - β k) / θ (k + 1) * η k)) :=
  suboptimality_convex_varying horacle hconv hθ
    (fun k hk ↦ by rw [← hdiv k hk, div_mul_cancel₀ _ (hη k hk)]) hγ_pos hlr0 hlr1 hlr2 ht

end VaryingConvexTheorem

/-! ### Explicit time-varying schedule and accelerated rates (`cor:cvx-vary`) -/

section VaryingSchedule

/-- Canonical sequence `θ_k = 2 / (k + 2)` achieving `O(1 / t ^ 2)` decay. -/
def gsgdmGenTheta (k : ℕ) : ℝ :=
  2 / ((k : ℝ) + 2)

theorem gsgdmGenTheta_def (k : ℕ) : gsgdmGenTheta k = 2 / ((k : ℝ) + 2) := rfl

@[simp, grind =] theorem gsgdmGenTheta_apply (k : ℕ) :
    gsgdmGenTheta k = 2 / ((k : ℝ) + 2) := rfl

/-- Membership `gsgdmGenTheta k ∈ Set.Ioo 0 1` for every `k ≥ 1`. -/
theorem gsgdmGenTheta_mem_Ioo {k : ℕ} (hk : 1 ≤ k) : gsgdmGenTheta k ∈ Set.Ioo 0 1 := by
  rw [gsgdmGenTheta_apply]
  have hk_cast : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Closed form `gsgdmTheta gsgdmGenTheta k = 2 / ((k + 1) * (k + 2))` for every `k : ℕ`. -/
theorem gsgdmTheta_gsgdmGenTheta (k : ℕ) :
    gsgdmTheta gsgdmGenTheta k = 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [gsgdmTheta_succ, ih, gsgdmGenTheta_apply]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    ring

/-- Recursive step-size sequence `η_k = (k / (k + 3)) * η_{k - 1} + ((k + 1) * L * γ ^ 2 - 2 * γ) /
(k + 3)` for `k ≥ 2`, initialized at `η_1 = (L * γ ^ 2 - γ) / (2 * (1 - β₁))`. -/
def gsgdmGenEta (L β₁ γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (L * γ ^ 2 - γ) / (2 * (1 - β₁))
  | k + 2 =>
    ((k + 2 : ℝ) / ((k + 2 : ℝ) + 3)) * gsgdmGenEta L β₁ γ (k + 1) +
      (((k + 2 : ℝ) + 1) * L * γ ^ 2 - 2 * γ) / ((k + 2 : ℝ) + 3)

@[simp, grind =] theorem gsgdmGenEta_zero (L β₁ γ : ℝ) : gsgdmGenEta L β₁ γ 0 = 0 := rfl

@[simp, grind =] theorem gsgdmGenEta_one (L β₁ γ : ℝ) :
    gsgdmGenEta L β₁ γ 1 = (L * γ ^ 2 - γ) / (2 * (1 - β₁)) := rfl

/-- Recurrence equation for `gsgdmGenEta` when `k ≥ 2`. -/
theorem gsgdmGenEta_of_two_le (L β₁ γ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    gsgdmGenEta L β₁ γ k =
      ((k : ℝ) / ((k : ℝ) + 3)) * gsgdmGenEta L β₁ γ (k - 1) +
        (((k : ℝ) + 1) * L * γ ^ 2 - 2 * γ) / ((k : ℝ) + 3) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [gsgdmGenEta]
  push_cast
  rfl

/-- Recursive momentum sequence `β_k = k * η_{k - 1} / ((k + 3) * η_k)` for `k ≥ 2`, initialized
at `β₁`. -/
def gsgdmGenBeta (L β₁ γ : ℝ) : ℕ → ℝ
  | 0 => β₁
  | 1 => β₁
  | k + 2 =>
    ((k + 2 : ℝ) * gsgdmGenEta L β₁ γ (k + 1)) /
      (((k + 2 : ℝ) + 3) * gsgdmGenEta L β₁ γ (k + 2))

@[simp, grind =] theorem gsgdmGenBeta_zero (L β₁ γ : ℝ) : gsgdmGenBeta L β₁ γ 0 = β₁ := rfl

@[simp, grind =] theorem gsgdmGenBeta_one (L β₁ γ : ℝ) : gsgdmGenBeta L β₁ γ 1 = β₁ := rfl

/-- Explicit formula for `gsgdmGenBeta` when `k ≥ 2`. -/
theorem gsgdmGenBeta_of_two_le (L β₁ γ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    gsgdmGenBeta L β₁ γ k =
      ((k : ℝ) * gsgdmGenEta L β₁ γ (k - 1)) /
        (((k : ℝ) + 3) * gsgdmGenEta L β₁ γ k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [gsgdmGenBeta]
  push_cast
  rfl

/-- Cleared-denominator compatibility `β_k * η_k = θ_{k + 1} * (1 / θ_k - 1) * η_{k - 1}` for
`k ≥ 2` whenever `gsgdmGenEta L β₁ γ k ≠ 0`. -/
theorem gsgdmGenBeta_mul_eta (L β₁ γ : ℝ) {k : ℕ} (hk : 2 ≤ k)
    (hη : gsgdmGenEta L β₁ γ k ≠ 0) :
    gsgdmGenBeta L β₁ γ k * gsgdmGenEta L β₁ γ k =
      gsgdmGenTheta (k + 1) * (1 / gsgdmGenTheta k - 1) * gsgdmGenEta L β₁ γ (k - 1) := by
  rw [gsgdmGenBeta_of_two_le L β₁ γ hk, gsgdmGenTheta_apply, gsgdmGenTheta_apply]
  push_cast
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hη, hk3]
  ring

/-- Telescoping residual identity `(1 - β_k) * η_k = ((k + 1) * L * γ ^ 2 - 2 * γ) / (k + 3)` for
all `k ≥ 1` whenever `β₁ ≠ 1` and `gsgdmGenEta L β₁ γ j ≠ 0` for all `j ≥ 2`. -/
theorem one_sub_gsgdmGenBeta_mul_eta {L β₁ γ : ℝ} (hβ₁ : β₁ ≠ 1)
    (hη : ∀ j, 2 ≤ j → gsgdmGenEta L β₁ γ j ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (1 - gsgdmGenBeta L β₁ γ k) * gsgdmGenEta L β₁ γ k =
      (((k : ℝ) + 1) * L * γ ^ 2 - 2 * γ) / ((k : ℝ) + 3) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [gsgdmGenBeta_one, gsgdmGenEta_one]
    have h1β : 1 - β₁ ≠ 0 := sub_ne_zero.mpr hβ₁.symm
    push_cast
    field_simp [h1β]
    ring
  · have hηk := hη k hk2
    have hrec := gsgdmGenEta_of_two_le L β₁ γ hk2
    have hmul : gsgdmGenBeta L β₁ γ k * gsgdmGenEta L β₁ γ k =
        ((k : ℝ) / ((k : ℝ) + 3)) * gsgdmGenEta L β₁ γ (k - 1) := by
      rw [gsgdmGenBeta_of_two_le L β₁ γ hk2]
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hηk, hk3]
    calc (1 - gsgdmGenBeta L β₁ γ k) * gsgdmGenEta L β₁ γ k
        = gsgdmGenEta L β₁ γ k - gsgdmGenBeta L β₁ γ k * gsgdmGenEta L β₁ γ k := by ring
      _ = (((k : ℝ) + 1) * L * γ ^ 2 - 2 * γ) / ((k : ℝ) + 3) := by linarith

/-- Automatic strict positivity `0 < gsgdmGenEta L β₁ (1 / L) k` for every `k ≥ 2` in the
deterministic setting `γ = 1 / L`. -/
theorem gsgdmGenEta_pos_of_inv {L β₁ : ℝ} (hL : 0 < L) :
    ∀ {k : ℕ}, 2 ≤ k → 0 < gsgdmGenEta L β₁ (1 / L) k := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero =>
    rw [gsgdmGenEta_of_two_le L β₁ (1 / L) le_rfl, gsgdmGenEta_one]
    have hzero : L * (1 / L) ^ 2 - 1 / L = 0 := by field_simp [hL.ne']; ring
    rw [hzero, zero_div, mul_zero, zero_add]
    have hpos : (((2 : ℕ) : ℝ) + 1) * L * (1 / L) ^ 2 - 2 * (1 / L) = 1 / L := by
      push_cast; field_simp [hL.ne']; ring
    rw [hpos]
    positivity
  | succ n ih =>
    have hm1 := ih (by omega)
    rw [gsgdmGenEta_of_two_le L β₁ (1 / L) (by omega : 2 ≤ n + 1 + 2),
      show n + 1 + 2 - 1 = n + 2 by rfl]
    have hterm : 0 < ((((n + 1 + 2 : ℕ) : ℝ) + 1) * L * (1 / L) ^ 2 - 2 * (1 / L)) /
        (((n + 1 + 2 : ℕ) : ℝ) + 3) := by
      push_cast
      have hnum : (((n : ℝ) + 1 + 2 + 1) * L * (1 / L) ^ 2 - 2 * (1 / L)) =
          ((n : ℝ) + 2) / L := by
        field_simp [hL.ne']; ring
      rw [hnum]
      positivity
    have hprev : 0 ≤ (((n + 1 + 2 : ℕ) : ℝ) / (((n + 1 + 2 : ℕ) : ℝ) + 3)) *
        gsgdmGenEta L β₁ (1 / L) (n + 2) := mul_nonneg (by positivity) hm1.le
    linarith

private lemma sum_Icc_succ_mul_succ (m : ℕ) :
    3 * ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) + 1) * ((k : ℝ) + 2) =
      (m : ℝ) * (((m : ℝ) + 1) ^ 2 + 4 * ((m : ℝ) + 1) + 6) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih]
    push_cast
    ring

end VaryingSchedule

section VaryingStepDef

/-- Horizon-tuned stochastic step size
`min (1 / L) (t ^ (-(3 / 4 : ℝ)) * Real.sqrt (C / (σ * L)))`. -/
def gsgdmStochStep (L σ C : ℝ) (t : ℕ) : ℝ :=
  min (1 / L) ((t : ℝ) ^ (-(3 / 4 : ℝ)) * Real.sqrt (C / (σ * L)))

theorem gsgdmStochStep_def (L σ C : ℝ) (t : ℕ) :
    gsgdmStochStep L σ C t = min (1 / L) ((t : ℝ) ^ (-(3 / 4 : ℝ)) * Real.sqrt (C / (σ * L))) :=
  rfl

@[simp, grind =] theorem gsgdmStochStep_apply (L σ C : ℝ) (t : ℕ) :
    gsgdmStochStep L σ C t = min (1 / L) ((t : ℝ) ^ (-(3 / 4 : ℝ)) * Real.sqrt (C / (σ * L))) :=
  rfl

end VaryingStepDef

section VaryingCorollary

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma suboptimality_convex_varying_gen_of_step
    {f : E → ℝ} {L σ β₁ γ : ℝ} {x₁ xStar : E} {g : ℕ → Ω → E}
    (horacle : IsStochasticGradOracle ℱ P f L σ
      (gsgdmGenBeta L β₁ γ) (fun _ ↦ γ) (gsgdmGenEta L β₁ γ) x₁ g)
    (hconv : ConvexOn ℝ Set.univ f)
    (hβ₁ : β₁ ∈ Set.Ico 0 1)
    (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1 / L)
    (hη : ∀ k, 2 ≤ k → gsgdmGenEta L β₁ γ k ≠ 0)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, f (gsgdmLookaheadY (gsgdmGenBeta L β₁ γ) (fun _ ↦ γ) (gsgdmGenEta L β₁ γ) x₁
        (fun j ↦ g j ω) t) ∂P - f xStar ≤
      2 * (f x₁ - f xStar) / ((t : ℝ) * ((t : ℝ) + 1)) +
        2 * ‖x₁ - xStar‖ ^ 2 / (L * γ ^ 2 * (t : ℝ) * ((t : ℝ) + 1)) +
        11 * (t : ℝ) * σ ^ 2 * L * γ ^ 2 / 3 := by
  have hL : 0 < L := horacle.isLSmooth.pos
  have hσ : 0 ≤ σ := horacle.sigma_nonneg
  have hβ₁_ne : β₁ ≠ 1 := hβ₁.2.ne
  let β := gsgdmGenBeta L β₁ γ
  let η := gsgdmGenEta L β₁ γ
  let θ := gsgdmGenTheta
  have hθ_mem : ∀ k, 1 ≤ k → θ k ∈ Set.Ioo 0 1 := fun _ hk ↦ gsgdmGenTheta_mem_Ioo hk
  have hcond : ∀ k, 2 ≤ k → β k * η k = θ (k + 1) * (1 / θ k - 1) * η (k - 1) :=
    fun k hk ↦ gsgdmGenBeta_mul_eta L β₁ γ hk (hη k hk)
  have hres : ∀ k, 1 ≤ k →
      (1 - β k) * η k = (((k : ℝ) + 1) * L * γ ^ 2 - 2 * γ) / ((k : ℝ) + 3) :=
    fun k hk ↦ one_sub_gsgdmGenBeta_mul_eta hβ₁_ne hη hk
  have heff : ∀ {k}, 1 ≤ k → γ + (1 - β k) / θ (k + 1) * η k = ((k : ℝ) + 1) * L * γ ^ 2 / 2 :=
    fun {k} hk ↦ by
      have hmul : (1 - β k) / θ (k + 1) * η k = (1 - β k) * η k / θ (k + 1) := by ring
      rw [hmul, hres k hk]
      dsimp only [θ]
      rw [gsgdmGenTheta_apply]
      push_cast
      have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hk3]
      ring
  have hlr0 : ∀ k, 1 ≤ k → 0 < γ + (1 - β k) / θ (k + 1) * η k := fun k hk ↦ by
    rw [heff hk]; positivity
  have hlr1 : ∀ k, 1 ≤ k →
      0 ≤ 2 - L * γ - θ k * (1 - β k) * η k / (θ (k + 1) * γ) - θ k := fun k hk ↦ by
    have hsplit : θ k * (1 - β k) * η k / (θ (k + 1) * γ) =
        θ k * ((1 - β k) * η k) / (θ (k + 1) * γ) := by ring
    rw [hsplit, hres k hk]
    dsimp only [θ]
    rw [gsgdmGenTheta_apply, gsgdmGenTheta_apply]
    push_cast
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have hid : 2 - L * γ -
          (2 / ((k : ℝ) + 2)) * ((((k : ℝ) + 1) * L * γ ^ 2 - 2 * γ) / ((k : ℝ) + 3)) /
            ((2 / ((k : ℝ) + 1 + 2)) * γ) - 2 / ((k : ℝ) + 2) =
        (2 * ((k : ℝ) + 2) - (2 * (k : ℝ) + 3) * (L * γ)) / ((k : ℝ) + 2) := by
      field_simp [hk2, hk3, hγ_pos.ne']
      ring
    rw [hid]
    have hLγ : L * γ ≤ 1 := by
      simpa only [mul_one_div_cancel hL.ne'] using mul_le_mul_of_nonneg_left hγ_le hL.le
    have hnum : (2 * (k : ℝ) + 3) * (L * γ) ≤ 2 * (k : ℝ) + 3 :=
      mul_le_of_le_one_right (by positivity) hLγ
    refine div_nonneg (by linarith) (by positivity)
  have hlr2 : ∀ k, 1 ≤ k →
      θ (k + 2) / ((1 - θ (k + 1)) * (θ (k + 2) * γ + (1 - β (k + 1)) * η (k + 1))) ≤
        θ k / (θ (k + 1) * γ + (1 - β k) * η k) := fun k hk ↦ by
    have hres_k := hres k hk
    have hres_k1 := hres (k + 1) (by omega)
    dsimp only [θ]
    rw [gsgdmGenTheta_apply, gsgdmGenTheta_apply, gsgdmGenTheta_apply, hres_k, hres_k1]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
    have hden_r : 2 / ((k : ℝ) + 1 + 2) * γ +
        (((k : ℝ) + 1) * L * γ ^ 2 - 2 * γ) / ((k : ℝ) + 3) =
        ((k : ℝ) + 1) * L * γ ^ 2 / ((k : ℝ) + 3) := by
      field_simp [hk3]; ring
    have hden_l : 2 / ((k : ℝ) + 2 + 2) * γ +
        (((k : ℝ) + 1 + 1) * L * γ ^ 2 - 2 * γ) / ((k : ℝ) + 1 + 3) =
        ((k : ℝ) + 2) * L * γ ^ 2 / ((k : ℝ) + 4) := by
      field_simp [hk4]; ring
    have h1θ : 1 - 2 / ((k : ℝ) + 1 + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 3) := by
      field_simp [hk3]; ring
    rw [hden_r, hden_l, h1θ]
    have hLγ2 : L * γ ^ 2 ≠ 0 := (mul_pos hL (sq_pos_of_pos hγ_pos)).ne'
    have hLden1 : ((k : ℝ) + 1) * L * γ ^ 2 / ((k : ℝ) + 3) ≠ 0 := by positivity
    have hLden2 : ((k : ℝ) + 2) * L * γ ^ 2 / ((k : ℝ) + 4) ≠ 0 := by positivity
    have h1θ_ne : ((k : ℝ) + 1) / ((k : ℝ) + 3) ≠ 0 := by positivity
    refine le_of_eq ?_
    field_simp [hk1, hk2, hk3, hk4, hLγ2, hLden1, hLden2, h1θ_ne]
    ring
  have hmain := suboptimality_convex_varying (xStar := xStar) horacle hconv hθ_mem hcond
    (fun _ _ ↦ hγ_pos) hlr0 hlr1 hlr2 ht
  have ht_cast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by exact_mod_cast Nat.sub_add_cancel ht
  have hΘt1 : gsgdmTheta θ (t - 1) = 2 / ((t : ℝ) * ((t : ℝ) + 1)) := by
    dsimp only [θ]
    rw [gsgdmTheta_gsgdmGenTheta (t - 1), ht_cast,
      show ((t - 1 : ℕ) : ℝ) + 2 = (t : ℝ) + 1 by linarith]
  have hPhi1 : gsgdmVaryingPhiOne f (f xStar) (β 1) γ (η 1) (θ 1) (θ 2) x₁ xStar =
      f x₁ - f xStar + 1 / (L * γ ^ 2) * ‖x₁ - xStar‖ ^ 2 := by
    rw [gsgdmVaryingPhiOne_def]
    have hθ1 : θ 1 = 2 / 3 := by dsimp only [θ]; rw [gsgdmGenTheta_apply]; norm_num
    have hθ2 : θ 2 = 1 / 2 := by dsimp only [θ]; rw [gsgdmGenTheta_apply]; norm_num
    have hres1' : (1 - β 1) * η 1 = (2 * L * γ ^ 2 - 2 * γ) / 4 := by
      rw [hres 1 le_rfl]; norm_num
    rw [hθ1, hθ2, hres1']
    have hden : (2 : ℝ) * (1 - 2 / 3) * (1 / 2 * γ + (2 * L * γ ^ 2 - 2 * γ) / 4) =
        L * γ ^ 2 / 3 := by ring
    have hc : (2 / 3 : ℝ) * (1 / 2) /
          (2 * (1 - 2 / 3) * (1 / 2 * γ + (2 * L * γ ^ 2 - 2 * γ) / 4)) =
        1 / (L * γ ^ 2) := by
      rw [hden]
      have hLγ2 : L * γ ^ 2 ≠ 0 := (mul_pos hL (sq_pos_of_pos hγ_pos)).ne'
      field_simp [hLγ2]
    rw [hc]
  have hterm1_eq : gsgdmVaryingPhiOne f (f xStar) (β 1) γ (η 1) (θ 1) (θ 2) x₁ xStar *
        gsgdmTheta θ (t - 1) =
      2 * (f x₁ - f xStar) / ((t : ℝ) * ((t : ℝ) + 1)) +
        2 * ‖x₁ - xStar‖ ^ 2 / (L * γ ^ 2 * (t : ℝ) * ((t : ℝ) + 1)) := by
    rw [hPhi1, hΘt1]
    have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have hLγ2 : L * γ ^ 2 ≠ 0 := (mul_pos hL (sq_pos_of_pos hγ_pos)).ne'
    field_simp [ht0, ht1, hLγ2]
  have hnoise_sum :
      ∑ k ∈ Finset.Icc 1 (t - 1),
          gsgdmTheta θ (t - 1) / (2 * gsgdmTheta θ k) *
            (L * γ ^ 2 + θ k * (γ + (1 - β k) / θ (k + 1) * η k)) ≤
        11 * (t : ℝ) * L * γ ^ 2 / 3 := by
    have hitem : ∀ k ∈ Finset.Icc 1 (t - 1),
        gsgdmTheta θ (t - 1) / (2 * gsgdmTheta θ k) *
            (L * γ ^ 2 + θ k * (γ + (1 - β k) / θ (k + 1) * η k)) ≤
          L * γ ^ 2 / ((t : ℝ) * ((t : ℝ) + 1)) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      intro k hk_mem
      have hk : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
      rw [heff hk, hΘt1]
      dsimp only [θ]
      rw [gsgdmTheta_gsgdmGenTheta k, gsgdmGenTheta_apply]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
      have hcoef_le : L * γ ^ 2 + 2 / ((k : ℝ) + 2) * (((k : ℝ) + 1) * L * γ ^ 2 / 2) ≤
          2 * (L * γ ^ 2) := by
        have hlin : L * γ ^ 2 + 2 / ((k : ℝ) + 2) * (((k : ℝ) + 1) * L * γ ^ 2 / 2) =
            (1 + ((k : ℝ) + 1) / ((k : ℝ) + 2)) * (L * γ ^ 2) := by
          field_simp [hk2]
        have hfrac : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        rw [hlin]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hpre_nn : 0 ≤ (2 / ((t : ℝ) * ((t : ℝ) + 1))) /
          (2 * (2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) := by positivity
      have hscaled := mul_le_mul_of_nonneg_left hcoef_le hpre_nn
      have hrhs : (2 / ((t : ℝ) * ((t : ℝ) + 1))) /
            (2 * (2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) * (2 * (L * γ ^ 2)) =
          L * γ ^ 2 / ((t : ℝ) * ((t : ℝ) + 1)) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        field_simp [hk1, hk2, ht0, ht1]
      rwa [hrhs] at hscaled
    have hsum1 := Finset.sum_le_sum hitem
    rw [← Finset.mul_sum] at hsum1
    have hsum_id : ∑ k ∈ Finset.Icc 1 (t - 1), (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        (((t - 1 : ℕ) : ℝ) * ((t : ℝ) ^ 2 + 4 * (t : ℝ) + 6)) / 3 := by
      have hid := sum_Icc_succ_mul_succ (t - 1)
      rw [ht_cast] at hid
      linarith
    rw [hsum_id] at hsum1
    have hbound : L * γ ^ 2 / ((t : ℝ) * ((t : ℝ) + 1)) *
          ((((t - 1 : ℕ) : ℝ) * ((t : ℝ) ^ 2 + 4 * (t : ℝ) + 6)) / 3) ≤
        11 * (t : ℝ) * L * γ ^ 2 / 3 := by
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hm1 : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) + 1 := by linarith
      have hpoly : (t : ℝ) ^ 2 + 4 * (t : ℝ) + 6 ≤ 11 * (t : ℝ) ^ 2 := by
        have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
        nlinarith
      have hprod1 : ((t - 1 : ℕ) : ℝ) * ((t : ℝ) ^ 2 + 4 * (t : ℝ) + 6) ≤
          ((t : ℝ) + 1) * (11 * (t : ℝ) ^ 2) :=
        mul_le_mul hm1 hpoly (by positivity) (by positivity)
      have hdiv1 : (((t - 1 : ℕ) : ℝ) * ((t : ℝ) ^ 2 + 4 * (t : ℝ) + 6)) / 3 ≤
          (((t : ℝ) + 1) * (11 * (t : ℝ) ^ 2)) / 3 :=
        div_le_div_of_nonneg_right hprod1 (by norm_num)
      have hmul1 := mul_le_mul_of_nonneg_left hdiv1
        (div_nonneg (by positivity : 0 ≤ L * γ ^ 2) (mul_pos ht_pos ht1_pos).le)
      have halg : L * γ ^ 2 / ((t : ℝ) * ((t : ℝ) + 1)) *
            ((((t : ℝ) + 1) * (11 * (t : ℝ) ^ 2)) / 3) =
          11 * (t : ℝ) * L * γ ^ 2 / 3 := by
        field_simp [ht_pos.ne', ht1_pos.ne']
      rwa [halg] at hmul1
    exact hsum1.trans hbound
  have hnoise_scaled := mul_le_mul_of_nonneg_left hnoise_sum (sq_nonneg σ)
  have hnoise_rw : σ ^ 2 * (11 * (t : ℝ) * L * γ ^ 2 / 3) =
      11 * (t : ℝ) * σ ^ 2 * L * γ ^ 2 / 3 := by
    ring
  rw [hterm1_eq] at hmain
  linarith

/-- Time-varying `O(1 / t ^ 2)` convergence bound under a zero-variance (`σ = 0`) stochastic
gradient oracle with constant step size `γ = 1 / L` and schedule `(gsgdmGenBeta, gsgdmGenEta)`
relative to any comparison point `xStar : E`. -/
theorem suboptimality_convex_varying_sigma_zero
    {f : E → ℝ} {L β₁ : ℝ} {x₁ xStar : E} {g : ℕ → Ω → E}
    (horacle : IsStochasticGradOracle ℱ P f L 0
      (gsgdmGenBeta L β₁ (1 / L)) (fun _ ↦ 1 / L) (gsgdmGenEta L β₁ (1 / L)) x₁ g)
    (hconv : ConvexOn ℝ Set.univ f)
    (hβ₁ : β₁ ∈ Set.Ico 0 1)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, f (gsgdmLookaheadY (gsgdmGenBeta L β₁ (1 / L)) (fun _ ↦ 1 / L)
        (gsgdmGenEta L β₁ (1 / L)) x₁ (fun j ↦ g j ω) t) ∂P - f xStar ≤
      2 * (f x₁ - f xStar + L * ‖x₁ - xStar‖ ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) := by
  have hL : 0 < L := horacle.isLSmooth.pos
  have hη : ∀ k, 2 ≤ k → gsgdmGenEta L β₁ (1 / L) k ≠ 0 :=
    fun _ hk ↦ (gsgdmGenEta_pos_of_inv hL hk).ne'
  have hbd := suboptimality_convex_varying_gen_of_step (xStar := xStar) horacle hconv hβ₁
    (one_div_pos.mpr hL) le_rfl hη ht
  have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have hrhs : 2 * (f x₁ - f xStar) / ((t : ℝ) * ((t : ℝ) + 1)) +
        2 * ‖x₁ - xStar‖ ^ 2 / (L * (1 / L) ^ 2 * (t : ℝ) * ((t : ℝ) + 1)) +
        11 * (t : ℝ) * (0 : ℝ) ^ 2 * L * (1 / L) ^ 2 / 3 =
      2 * (f x₁ - f xStar + L * ‖x₁ - xStar‖ ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) := by
    field_simp [hL.ne', ht0, ht1]
    ring
  rwa [hrhs] at hbd

end VaryingCorollary

section DeterministicVaryingCorollary

private def trivialUnitFiltration : Filtration ℕ (⊤ : MeasurableSpace Unit) where
  seq _ := ⊤
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

/-- Optimal `O(1 / t ^ 2)` deterministic convergence at the lookahead point `y_t` for open-loop
exact-gradient generalized SGDM with `γ = 1 / L` and schedule `(gsgdmGenBeta, gsgdmGenEta)`
relative to any comparison point `xStar : E`. -/
theorem suboptimality_convex_varying_det_of_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L β₁ : ℝ} {x₁ xStar : E}
    (hsmooth : IsLSmooth L f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hβ₁ : β₁ ∈ Set.Ico 0 1)
    {g : ℕ → E}
    (hgrad : ∀ k, 1 ≤ k →
      g k = gradient f (gsgdmIter (gsgdmGenBeta L β₁ (1 / L)) (fun _ ↦ 1 / L)
        (gsgdmGenEta L β₁ (1 / L)) x₁ g k))
    {t : ℕ} (ht : 1 ≤ t) :
    f (gsgdmLookaheadY (gsgdmGenBeta L β₁ (1 / L)) (fun _ ↦ 1 / L)
        (gsgdmGenEta L β₁ (1 / L)) x₁ g t) - f xStar ≤
      2 * (f x₁ - f xStar + L * ‖x₁ - xStar‖ ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) := by
  let mUnit : MeasurableSpace Unit := ⊤
  let PUnitProb : Measure Unit := @Measure.dirac Unit mUnit ()
  have : @IsProbabilityMeasure Unit mUnit PUnitProb :=
    @Measure.dirac.isProbabilityMeasure Unit mUnit ()
  let β := gsgdmGenBeta L β₁ (1 / L)
  let γ : ℕ → ℝ := fun _ ↦ 1 / L
  let η := gsgdmGenEta L β₁ (1 / L)
  have horacle : @IsStochasticGradOracle Unit E mUnit _ _ _ trivialUnitFiltration PUnitProb
      f L 0 β γ η x₁ (fun k _ ↦ g k) := by
    rw [isStochasticGradOracle_iff]
    refine ⟨hsmooth, le_rfl, fun _ _ ↦ stronglyMeasurable_const, fun k _ ↦ memLp_const (g k),
      fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hce : PUnitProb[fun _ : Unit ↦ g k | trivialUnitFiltration (k - 1)] = fun _ ↦ g k :=
        condExp_of_stronglyMeasurable (trivialUnitFiltration.le (k - 1)) stronglyMeasurable_const
          (integrable_const (g k))
      rw [hce]
      exact Filter.Eventually.of_forall fun _ ↦ hgrad k hk
    · have hzero : (fun _ : Unit ↦ ‖g k - gradient f (gsgdmIter β γ η x₁ g k)‖ ^ 2) = 0 := by
        ext _; simp [β, γ, η, hgrad k hk]
      rw [hzero, condExp_zero]
      exact Filter.Eventually.of_forall fun _ ↦ by norm_num
  have hbd := @suboptimality_convex_varying_sigma_zero Unit E mUnit _ _ _ trivialUnitFiltration
    PUnitProb _ f L β₁ x₁ xStar (fun k _ ↦ g k) horacle hconv hβ₁ t ht
  simpa only [integral_const, probReal_univ, one_smul] using hbd

/-- Optimal `O(1 / t ^ 2)` deterministic convergence at the lookahead point `y_t` for closed-loop
generalized SGDM driven by `gradient f` with `γ = 1 / L` and schedule `(gsgdmGenBeta, gsgdmGenEta)`
relative to any comparison point `xStar : E`. -/
theorem suboptimality_convex_varying_det
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L β₁ : ℝ} {x₁ xStar : E}
    (hsmooth : IsLSmooth L f)
    (hconv : ConvexOn ℝ Set.univ f)
    (hβ₁ : β₁ ∈ Set.Ico 0 1)
    {t : ℕ} (ht : 1 ≤ t) :
    let β := gsgdmGenBeta L β₁ (1 / L)
    let γ : ℕ → ℝ := fun _ ↦ 1 / L
    let η := gsgdmGenEta L β₁ (1 / L)
    f (gsgdmLookaheadY β γ η x₁ (fun k ↦ gradient f (gsgdmDetIter β γ η x₁ (gradient f) k)) t) -
        f xStar ≤
      2 * (f x₁ - f xStar + L * ‖x₁ - xStar‖ ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) := by
  dsimp only
  let β := gsgdmGenBeta L β₁ (1 / L)
  let γ : ℕ → ℝ := fun _ ↦ 1 / L
  let η := gsgdmGenEta L β₁ (1 / L)
  let gDet : ℕ → E := fun k ↦ gradient f (gsgdmDetIter β γ η x₁ (gradient f) k)
  have heq : gsgdmDetIter β γ η x₁ (gradient f) = gsgdmIter β γ η x₁ gDet :=
    gsgdmDetIter_eq_gsgdmIter β γ η x₁ (gradient f)
  have hgrad : ∀ k, 1 ≤ k → gDet k = gradient f (gsgdmIter β γ η x₁ gDet k) := fun k _ ↦
    congrArg (fun u : ℕ → E ↦ gradient f (u k)) heq
  exact suboptimality_convex_varying_det_of_eq hsmooth hconv hβ₁ hgrad ht

end DeterministicVaryingCorollary

section StochasticVaryingCorollary

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Sharp repaired `O(1 / t ^ 2 + σ / √t)` stochastic convergence bound for time-varying G-SGDM
with recursive schedule `(gsgdmGenBeta L β₁ γ, fun _ ↦ γ, gsgdmGenEta L β₁ γ)` and horizon-tuned
step size `γ = gsgdmStochStep L σ C t` for any comparison point `xStar : E`, with explicit
nonvanishing `η_k ≠ 0` (`k ≥ 2`) and exact coefficient `2 * t / (t + 1)` on
`‖x₁ - xStar‖ ^ 2 / C`. -/
theorem suboptimality_convex_varying_stoch_sharp
    {f : E → ℝ} {L σ β₁ C : ℝ} {x₁ xStar : E} {g : ℕ → Ω → E} {t : ℕ}
    (horacle : IsStochasticGradOracle ℱ P f L σ
      (gsgdmGenBeta L β₁ (gsgdmStochStep L σ C t))
      (fun _ ↦ gsgdmStochStep L σ C t)
      (gsgdmGenEta L β₁ (gsgdmStochStep L σ C t)) x₁ g)
    (hconv : ConvexOn ℝ Set.univ f)
    (hβ₁ : β₁ ∈ Set.Ico 0 1)
    (hσ : 0 < σ)
    (hC : 0 < C)
    (hη : ∀ k, 2 ≤ k → gsgdmGenEta L β₁ (gsgdmStochStep L σ C t) k ≠ 0)
    (ht : 1 ≤ t) :
    ∫ ω, f (gsgdmLookaheadY (gsgdmGenBeta L β₁ (gsgdmStochStep L σ C t))
        (fun _ ↦ gsgdmStochStep L σ C t) (gsgdmGenEta L β₁ (gsgdmStochStep L σ C t))
        x₁ (fun j ↦ g j ω) t) ∂P - f xStar ≤
      2 * (f x₁ - f xStar + L * ‖x₁ - xStar‖ ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) +
        (σ / Real.sqrt t) *
          (2 * (t : ℝ) / ((t : ℝ) + 1) * ‖x₁ - xStar‖ ^ 2 / C + 11 * C / 3) := by
  have hL : 0 < L := horacle.isLSmooth.pos
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  set γ : ℝ := gsgdmStochStep L σ C t
  set γ_alt : ℝ := (t : ℝ) ^ (-(3 / 4 : ℝ)) * Real.sqrt (C / (σ * L))
  have hγ_eq : γ = min (1 / L) γ_alt := gsgdmStochStep_apply L σ C t
  have hpow_pos : 0 < (t : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos ht_pos _
  have hsqrt_pos : 0 < Real.sqrt (C / (σ * L)) := Real.sqrt_pos.mpr (by positivity)
  have hγ_alt_pos : 0 < γ_alt := mul_pos hpow_pos hsqrt_pos
  have hγ_pos : 0 < γ := hγ_eq ▸ lt_min (one_div_pos.mpr hL) hγ_alt_pos
  have hγ_le_inv : γ ≤ 1 / L := hγ_eq ▸ min_le_left _ _
  have hγ_le_alt : γ ≤ γ_alt := hγ_eq ▸ min_le_right _ _
  have hgen :=
    suboptimality_convex_varying_gen_of_step (xStar := xStar) horacle hconv hβ₁ hγ_pos
      hγ_le_inv hη ht
  have hpow_sq : ((t : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 = (t : ℝ) ^ (-(3 / 2 : ℝ)) := by
    calc ((t : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2
        = ((t : ℝ) ^ (-(3 / 4 : ℝ))) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (t : ℝ) ^ (-(3 / 4 : ℝ) * 2) := (Real.rpow_mul ht_pos.le _ _).symm
      _ = (t : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
  have hγ_alt_sq : γ_alt ^ 2 = (t : ℝ) ^ (-(3 / 2 : ℝ)) * (C / (σ * L)) := by
    dsimp only [γ_alt]
    rw [mul_pow, hpow_sq, Real.sq_sqrt (by positivity)]
  have hsqrt_t : Real.sqrt t = (t : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
  have hrpow_neg_half : (t : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt t := by
    rw [Real.rpow_neg ht_pos.le, ← hsqrt_t, one_div]
  have ht_mul_rpow : (t : ℝ) * (t : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / Real.sqrt t := by
    calc (t : ℝ) * (t : ℝ) ^ (-(3 / 2 : ℝ))
        = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = (t : ℝ) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add ht_pos _ _).symm
      _ = (t : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
      _ = 1 / Real.sqrt t := hrpow_neg_half
  have hnoise_bd : 11 * (t : ℝ) * σ ^ 2 * L * γ ^ 2 / 3 ≤
      (σ / Real.sqrt t) * (11 * C / 3) := by
    have hγ2 : γ ^ 2 ≤ γ_alt ^ 2 := pow_le_pow_left₀ hγ_pos.le hγ_le_alt 2
    have hm := mul_le_mul_of_nonneg_left hγ2 (by positivity : 0 ≤ 11 * (t : ℝ) * σ ^ 2 * L / 3)
    have h1 : 11 * (t : ℝ) * σ ^ 2 * L / 3 * γ ^ 2 = 11 * (t : ℝ) * σ ^ 2 * L * γ ^ 2 / 3 := by
      ring
    have h2 : 11 * (t : ℝ) * σ ^ 2 * L / 3 * γ_alt ^ 2 = (σ / Real.sqrt t) * (11 * C / 3) := by
      rw [hγ_alt_sq]
      calc 11 * (t : ℝ) * σ ^ 2 * L / 3 * ((t : ℝ) ^ (-(3 / 2 : ℝ)) * (C / (σ * L)))
          = 11 / 3 * σ ^ 2 * L * (C / (σ * L)) * ((t : ℝ) * (t : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
        _ = 11 / 3 * σ ^ 2 * L * (C / (σ * L)) * (1 / Real.sqrt t) := by rw [ht_mul_rpow]
        _ = (σ / Real.sqrt t) * (11 * C / 3) := by
          field_simp [hσ.ne', hL.ne']
    linarith
  have hinv_Lγ2 : 1 / (L * γ ^ 2) ≤ L + σ * (t : ℝ) ^ (3 / 2 : ℝ) / C := by
    rcases min_choice (1 / L) γ_alt with hmin1 | hmin2
    · have hγ_inv : γ = 1 / L := hγ_eq.trans hmin1
      rw [hγ_inv]
      have heq : 1 / (L * (1 / L) ^ 2) = L := by field_simp [hL.ne']
      rw [heq]
      have hadd : 0 ≤ σ * (t : ℝ) ^ (3 / 2 : ℝ) / C := by positivity
      linarith
    · have hγ_alt' : γ = γ_alt := hγ_eq.trans hmin2
      rw [hγ_alt', hγ_alt_sq]
      have hpos1 : 0 < (t : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
      have hneg32 : (t : ℝ) ^ (-(3 / 2 : ℝ)) = ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        Real.rpow_neg ht_pos.le (3 / 2 : ℝ)
      rw [hneg32]
      have heq : 1 / (L * (((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (C / (σ * L)))) =
          σ * (t : ℝ) ^ (3 / 2 : ℝ) / C := by
        field_simp [hL.ne', hσ.ne', hC.ne', hpos1.ne']
      rw [heq]
      linarith
  have hfirst_bd : 2 * ‖x₁ - xStar‖ ^ 2 / (L * γ ^ 2 * (t : ℝ) * ((t : ℝ) + 1)) ≤
      2 * (L * ‖x₁ - xStar‖ ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) +
        (σ / Real.sqrt t) * (2 * (t : ℝ) / ((t : ℝ) + 1) * ‖x₁ - xStar‖ ^ 2 / C) := by
    have hm := mul_le_mul_of_nonneg_left hinv_Lγ2
      (div_nonneg (by positivity : 0 ≤ 2 * ‖x₁ - xStar‖ ^ 2) (mul_pos ht_pos ht1_pos).le)
    have hlhs_eq : (2 * ‖x₁ - xStar‖ ^ 2 / ((t : ℝ) * ((t : ℝ) + 1))) * (1 / (L * γ ^ 2)) =
        2 * ‖x₁ - xStar‖ ^ 2 / (L * γ ^ 2 * (t : ℝ) * ((t : ℝ) + 1)) := by
      field_simp [hL.ne', hγ_pos.ne', ht_pos.ne', ht1_pos.ne']
    have ht_div_rpow : (t : ℝ) ^ (3 / 2 : ℝ) / (t : ℝ) = Real.sqrt t := by
      calc (t : ℝ) ^ (3 / 2 : ℝ) / (t : ℝ)
          = (t : ℝ) ^ (3 / 2 : ℝ) * (t : ℝ) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg ht_pos.le, Real.rpow_one, div_eq_mul_inv]
        _ = (t : ℝ) ^ ((3 / 2 : ℝ) + (-1 : ℝ)) := (Real.rpow_add ht_pos _ _).symm
        _ = (t : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        _ = Real.sqrt t := hsqrt_t.symm
    have hsqrt_inv : Real.sqrt t = (t : ℝ) / Real.sqrt t := by
      have hsq : Real.sqrt t * Real.sqrt t = (t : ℝ) := Real.mul_self_sqrt ht_pos.le
      have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      field_simp [hs0]
      linarith
    have hrhs_eq : (2 * ‖x₁ - xStar‖ ^ 2 / ((t : ℝ) * ((t : ℝ) + 1))) *
          (L + σ * (t : ℝ) ^ (3 / 2 : ℝ) / C) =
        2 * (L * ‖x₁ - xStar‖ ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) +
          (σ / Real.sqrt t) * (2 * (t : ℝ) / ((t : ℝ) + 1) * ‖x₁ - xStar‖ ^ 2 / C) := by
      have hpart : (2 * ‖x₁ - xStar‖ ^ 2 / ((t : ℝ) * ((t : ℝ) + 1))) *
            (σ * (t : ℝ) ^ (3 / 2 : ℝ) / C) =
          (σ / Real.sqrt t) * (2 * (t : ℝ) / ((t : ℝ) + 1) * ‖x₁ - xStar‖ ^ 2 / C) := by
        calc (2 * ‖x₁ - xStar‖ ^ 2 / ((t : ℝ) * ((t : ℝ) + 1))) *
              (σ * (t : ℝ) ^ (3 / 2 : ℝ) / C)
            = 2 * σ * ‖x₁ - xStar‖ ^ 2 / (((t : ℝ) + 1) * C) *
                ((t : ℝ) ^ (3 / 2 : ℝ) / (t : ℝ)) := by field_simp [ht_pos.ne', ht1_pos.ne', hC.ne']
          _ = 2 * σ * ‖x₁ - xStar‖ ^ 2 / (((t : ℝ) + 1) * C) * ((t : ℝ) / Real.sqrt t) := by
              conv_lhs => rw [ht_div_rpow, hsqrt_inv]
          _ = (σ / Real.sqrt t) * (2 * (t : ℝ) / ((t : ℝ) + 1) * ‖x₁ - xStar‖ ^ 2 / C) := by
              field_simp [ht1_pos.ne', hC.ne', (Real.sqrt_pos.mpr ht_pos).ne']
      rw [mul_add, ← hpart]; ring
    linarith
  have hsum_eq1 : 2 * (f x₁ - f xStar) / ((t : ℝ) * ((t : ℝ) + 1)) +
        2 * (L * ‖x₁ - xStar‖ ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) =
      2 * (f x₁ - f xStar + L * ‖x₁ - xStar‖ ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) := by ring
  have hsum_eq2 : (σ / Real.sqrt t) * (2 * (t : ℝ) / ((t : ℝ) + 1) * ‖x₁ - xStar‖ ^ 2 / C) +
        (σ / Real.sqrt t) * (11 * C / 3) =
      (σ / Real.sqrt t) * (2 * (t : ℝ) / ((t : ℝ) + 1) * ‖x₁ - xStar‖ ^ 2 / C + 11 * C / 3) := by
    ring
  linarith

/-- Repaired `O(1 / t ^ 2 + σ / √t)` stochastic convergence bound for time-varying G-SGDM with
recursive schedule `(gsgdmGenBeta L β₁ γ, fun _ ↦ γ, gsgdmGenEta L β₁ γ)` and horizon-tuned step
size `γ = gsgdmStochStep L σ C t` for any comparison point `xStar : E` (in particular, any global
minimizer), with explicit nonvanishing `η_k ≠ 0` (`k ≥ 2`) and the repaired factor `2` on
`‖x₁ - xStar‖ ^ 2 / C` (bounding `2 * t / (t + 1) < 2`). -/
theorem suboptimality_convex_varying_stoch
    {f : E → ℝ} {L σ β₁ C : ℝ} {x₁ xStar : E} {g : ℕ → Ω → E} {t : ℕ}
    (horacle : IsStochasticGradOracle ℱ P f L σ
      (gsgdmGenBeta L β₁ (gsgdmStochStep L σ C t))
      (fun _ ↦ gsgdmStochStep L σ C t)
      (gsgdmGenEta L β₁ (gsgdmStochStep L σ C t)) x₁ g)
    (hconv : ConvexOn ℝ Set.univ f)
    (hβ₁ : β₁ ∈ Set.Ico 0 1)
    (hσ : 0 < σ)
    (hC : 0 < C)
    (hη : ∀ k, 2 ≤ k → gsgdmGenEta L β₁ (gsgdmStochStep L σ C t) k ≠ 0)
    (ht : 1 ≤ t) :
    ∫ ω, f (gsgdmLookaheadY (gsgdmGenBeta L β₁ (gsgdmStochStep L σ C t))
        (fun _ ↦ gsgdmStochStep L σ C t) (gsgdmGenEta L β₁ (gsgdmStochStep L σ C t))
        x₁ (fun j ↦ g j ω) t) ∂P - f xStar ≤
      2 * (f x₁ - f xStar + L * ‖x₁ - xStar‖ ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) +
        (σ / Real.sqrt t) * (2 * ‖x₁ - xStar‖ ^ 2 / C + 11 * C / 3) := by
  have hsharp :=
    suboptimality_convex_varying_stoch_sharp (xStar := xStar) horacle hconv hβ₁ hσ hC hη ht
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hratio : 2 * (t : ℝ) / ((t : ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ ht1_pos]
    linarith
  have hterm : 2 * (t : ℝ) / ((t : ℝ) + 1) * ‖x₁ - xStar‖ ^ 2 / C ≤ 2 * ‖x₁ - xStar‖ ^ 2 / C := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hratio (sq_nonneg _)) hC.le
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hterm (11 * C / 3))
    (div_nonneg hσ.le (Real.sqrt_nonneg (t : ℝ)))
  linarith

end StochasticVaryingCorollary

end Papers.arxiv_2602_23444

end
