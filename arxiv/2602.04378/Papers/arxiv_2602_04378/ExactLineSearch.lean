module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jannis Halbey, Daniel Deza, Max Zimmer,
Christophe Roux, Bartolomeo Stellato, and Sebastian Pokutta, "Lower Bounds for Frank-Wolfe on
Strongly Convex Sets", arXiv:2602.04378 (v1), https://arxiv.org/abs/2602.04378. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2602_04378/README.md.
-/

public import Papers.arxiv_2602_04378.ModelSetup

import Mathlib.Tactic.Positivity

/-!
# Exact Line-Search and Short-Step Frank-Wolfe Dynamics on Euclidean Balls

We formalize the closed-form exact line-search and short-step Frank-Wolfe update rules, exact polar
recurrences, universal one-step contraction with its equality characterization, and `O(1 / √ε)`
primal-gap upper rate for the Euclidean unit-ball projection problem `(P_B)`:

- **Exact step size and deterministic update map**: closed-form exact line-search step size
  `ballExactStepSize`, step-size membership in `(0, 1]` away from `p` with
  `ballExactStepSize p x = 1 ↔ ballPolarCos p x = -1`, coincidence with `frankWolfeShortStep 2`,
  and trajectory equivalence `IsExactLineSearchFW ↔ IsShortStepFW ↔
  (∀ t, x (t + 1) = ballExactFWStep p (x t))`.
- **Exact polar recurrences and universal contraction**: exact formulas for
  `ballResidual p (ballExactFWStep p x) ^ 2` and `ballPolarCos p (ballExactFWStep p x)`, the
  universal contraction inequality `r_{t+1} ≤ r_t / (1 + r_t)`, and the exact equality
  equivalence `r_{t+1} = r_t / (1 + r_t) ↔ |θ_{t+1}| = 1`.
- **Sublinear `O(1 / √ε)` upper rate**: telescoping reciprocal bound
  `f(x_t) - f(p) ≤ 1 / (t + 1 / r₀)²` and iteration-complexity guarantee `f(x_t) - f(p) ≤ ε`
  whenever `1 / √ε ≤ t`.

## Main declarations

- **Step size & update map**: `Papers.arxiv_2602_04378.ballExactStepSize`,
  `Papers.arxiv_2602_04378.ballExactFWStep`,
  `Papers.arxiv_2602_04378.sq_ballResidual_le_exactDenom`,
  `Papers.arxiv_2602_04378.ballExactStepSize_denom_pos`,
  `Papers.arxiv_2602_04378.ballExactStepSize_mem_Ioc`,
  `Papers.arxiv_2602_04378.ballExactStepSize_mem_Icc`,
  `Papers.arxiv_2602_04378.ballExactStepSize_eq_one_iff`,
  `Papers.arxiv_2602_04378.ballExactStepSize_eq_frankWolfeShortStep`,
  `Papers.arxiv_2602_04378.ballExactFWStep_mem_closedBall`,
  `Papers.arxiv_2602_04378.isShortStepFW_ball_iff`,
  `Papers.arxiv_2602_04378.isExactLineSearchFW_ball_iff`.
- **Polar updates & contraction**: `Papers.arxiv_2602_04378.ballResidual_ballExactFWStep_sq`,
  `Papers.arxiv_2602_04378.inner_ballExactFWStep_sub_target`,
  `Papers.arxiv_2602_04378.ballPolarCos_ballExactFWStep`,
  `Papers.arxiv_2602_04378.ballResidual_ballExactFWStep_le`,
  `Papers.arxiv_2602_04378.ballResidual_ballExactFWStep_eq_iff`.
- **Upper convergence rate**: `Papers.arxiv_2602_04378.ballResidual_le_inv_add_of_init_pos`,
  `Papers.arxiv_2602_04378.ballTargetObj_sub_le_inv_add_sq_of_init_pos`,
  `Papers.arxiv_2602_04378.ballTargetObj_sub_le_inv_add_sq`,
  `Papers.arxiv_2602_04378.ballTargetObj_sub_le_of_inv_sqrt_le`.

## Source correspondence

Anchored to `main.tex` (Section 2) and
`appendix.tex` (Appendix A.2):
- `\label{eq:r_t+1 exact ls}`, `\label{eq:theta_t+1 exact ls}`:
  `Papers.arxiv_2602_04378.ballExactStepSize`, `Papers.arxiv_2602_04378.ballExactFWStep`,
  `Papers.arxiv_2602_04378.ballExactStepSize_mem_Ioc`,
  `Papers.arxiv_2602_04378.ballExactStepSize_eq_one_iff`,
  `Papers.arxiv_2602_04378.ballExactStepSize_eq_frankWolfeShortStep`,
  `Papers.arxiv_2602_04378.isShortStepFW_ball_iff`,
  `Papers.arxiv_2602_04378.isExactLineSearchFW_ball_iff`,
  `Papers.arxiv_2602_04378.ballResidual_ballExactFWStep_sq`,
  `Papers.arxiv_2602_04378.inner_ballExactFWStep_sub_target`,
  `Papers.arxiv_2602_04378.ballPolarCos_ballExactFWStep`.
- `\label{eq:ball_universal}`: `Papers.arxiv_2602_04378.ballResidual_ballExactFWStep_le`,
  `Papers.arxiv_2602_04378.ballResidual_ballExactFWStep_eq_iff`.
- `\label{prop:ball_rate}`, `\label{eq:ball_reciprocal}`:
  `Papers.arxiv_2602_04378.ballResidual_le_inv_add_of_init_pos`,
  `Papers.arxiv_2602_04378.ballTargetObj_sub_le_inv_add_sq_of_init_pos`,
  `Papers.arxiv_2602_04378.ballTargetObj_sub_le_inv_add_sq`,
  `Papers.arxiv_2602_04378.ballTargetObj_sub_le_of_inv_sqrt_le`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_04378

open Optimization Metric Set
open scoped InnerProductSpace

/-! ### Exact line search / short step closed-form dynamics and `O(1 / √ε)` upper rate -/

section ExactLineSearchAndRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed-form exact line-search / short-step size `γ*` on `Metric.closedBall 0 1` for
`ballTargetObj p`: `0` at `x = p` and `r (1 + r + θ) / ((1 + r)² + 1 + 2 (1 + r) θ)` for
`x ≠ p`. -/
def ballExactStepSize (p x : E) : ℝ :=
  by
    classical
    exact if x = p then 0 else
      (ballResidual p x * (1 + ballResidual p x + ballPolarCos p x)) /
        ((1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x)

/-- Definitional unfolding of `ballExactStepSize`. -/
theorem ballExactStepSize_def [DecidableEq E] (p x : E) :
    ballExactStepSize p x =
      if x = p then 0 else
        (ballResidual p x * (1 + ballResidual p x + ballPolarCos p x)) /
          ((1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x) := by
  unfold ballExactStepSize
  congr

@[simp, grind =]
theorem ballExactStepSize_self (p : E) : ballExactStepSize p p = 0 := by
  classical
  simp [ballExactStepSize_def]

/-- Evaluation of `ballExactStepSize p x` for `x ≠ p`. -/
theorem ballExactStepSize_of_ne {p x : E} (hne : x ≠ p) :
    ballExactStepSize p x =
      (ballResidual p x * (1 + ballResidual p x + ballPolarCos p x)) /
        ((1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x) := by
  classical
  rw [ballExactStepSize_def]
  split_ifs with h
  · exact absurd h hne
  · rfl

/-- Deterministic one-step exact line-search / short-step Frank-Wolfe update map on
`Metric.closedBall 0 1` for `ballTargetObj p`. -/
def ballExactFWStep (p x : E) : E :=
  (1 - ballExactStepSize p x) • x + ballExactStepSize p x • ballLMO p x

/-- Definitional unfolding of `ballExactFWStep`. -/
theorem ballExactFWStep_def (p x : E) :
    ballExactFWStep p x =
      (1 - ballExactStepSize p x) • x + ballExactStepSize p x • ballLMO p x := by
  unfold ballExactFWStep
  rfl

@[simp, grind =]
theorem ballExactFWStep_self (p : E) : ballExactFWStep p p = p := by
  simp [ballExactFWStep_def]

/-- Positivity lower bound `r² ≤ (1 + r)² + 1 + 2 (1 + r) θ` on the polar exact-step denominator
whenever `‖p‖ = 1` and `x ≠ p`. -/
theorem sq_ballResidual_le_exactDenom {p x : E} (hp : ‖p‖ = 1) (hne : x ≠ p) :
    ballResidual p x ^ 2 ≤
      (1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x := by
  have hr : 0 < ballResidual p x := ballResidual_pos_iff.2 hne
  have hθ : -1 ≤ ballPolarCos p x := neg_le_of_abs_le (abs_ballPolarCos_le_one hp x)
  have hident :
      (1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x -
          ballResidual p x ^ 2 =
        2 * (1 + ballResidual p x) * (1 + ballPolarCos p x) := by ring
  have hnn : 0 ≤ 2 * (1 + ballResidual p x) * (1 + ballPolarCos p x) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Strict positivity of `(1 + r)² + 1 + 2 (1 + r) θ` whenever `‖p‖ = 1` and `x ≠ p`. -/
theorem ballExactStepSize_denom_pos {p x : E} (hp : ‖p‖ = 1) (hne : x ≠ p) :
    0 < (1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x := by
  have hr : 0 < ballResidual p x := ballResidual_pos_iff.2 hne
  exact (sq_pos_of_pos hr).trans_le (sq_ballResidual_le_exactDenom hp hne)

/-- For `‖p‖ = 1` and `x ≠ p`, `ballExactStepSize p x` lies in `Set.Ioc 0 1`. -/
theorem ballExactStepSize_mem_Ioc {p x : E} (hp : ‖p‖ = 1) (hne : x ≠ p) :
    ballExactStepSize p x ∈ Set.Ioc (0 : ℝ) 1 := by
  have hr : 0 < ballResidual p x := ballResidual_pos_iff.2 hne
  have hθ : -1 ≤ ballPolarCos p x := neg_le_of_abs_le (abs_ballPolarCos_le_one hp x)
  have hden : 0 <
      (1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x :=
    ballExactStepSize_denom_pos hp hne
  have hnum : 0 < ballResidual p x * (1 + ballResidual p x + ballPolarCos p x) :=
    mul_pos hr (by linarith)
  rw [ballExactStepSize_of_ne hne]
  refine ⟨div_pos hnum hden, (div_le_one hden).2 ?_⟩
  have hdiff :
      ((1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x) -
          ballResidual p x * (1 + ballResidual p x + ballPolarCos p x) =
        (ballResidual p x + 2) * (1 + ballPolarCos p x) := by ring
  have hnn : 0 ≤ (ballResidual p x + 2) * (1 + ballPolarCos p x) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- For `‖p‖ = 1`, `ballExactStepSize p x` always lies in `Set.Icc 0 1`. -/
theorem ballExactStepSize_mem_Icc {p : E} (hp : ‖p‖ = 1) (x : E) :
    ballExactStepSize p x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hxp : x = p
  · simp [hxp]
  · exact ⟨(ballExactStepSize_mem_Ioc hp hxp).1.le, (ballExactStepSize_mem_Ioc hp hxp).2⟩

/-- Collinearity characterization: for `‖p‖ = 1` and `x ≠ p`, `ballExactStepSize p x = 1` holds if
and only if `ballPolarCos p x = -1`. -/
theorem ballExactStepSize_eq_one_iff {p x : E} (hp : ‖p‖ = 1) (hne : x ≠ p) :
    ballExactStepSize p x = 1 ↔ ballPolarCos p x = -1 := by
  have hr : 0 < ballResidual p x := ballResidual_pos_iff.2 hne
  have hden : 0 <
      (1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x :=
    ballExactStepSize_denom_pos hp hne
  rw [ballExactStepSize_of_ne hne, div_eq_one_iff_eq hden.ne']
  have hdiff :
      ((1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x) -
          ballResidual p x * (1 + ballResidual p x + ballPolarCos p x) =
        (ballResidual p x + 2) * (1 + ballPolarCos p x) := by ring
  constructor
  · intro heq
    have hprod : (ballResidual p x + 2) * (1 + ballPolarCos p x) = 0 := by linarith
    rcases mul_eq_zero.1 hprod with hr2 | hθ1
    · linarith
    · linarith
  · intro hθ
    rw [hθ]
    linarith

/-- Coincidence of `ballExactStepSize p x` with `frankWolfeShortStep 2` for `ballTargetGrad p` and
`ballLMO p` whenever `‖p‖ = 1`. -/
theorem ballExactStepSize_eq_frankWolfeShortStep {p : E} (hp : ‖p‖ = 1) (x : E) :
    ballExactStepSize p x =
      frankWolfeShortStep 2 (ballTargetGrad p x) x (ballLMO p x) := by
  by_cases hxp : x = p
  · simp [hxp]
  · have hr : 0 < ballResidual p x := ballResidual_pos_iff.2 hxp
    set r := ballResidual p x
    set u := r⁻¹ • (x - p)
    have hr_eq : ‖x - p‖ = r := (ballResidual_def p x).symm
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, hr_eq, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
    have hxp_u : x - p = r • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hup : ⟪u, p⟫_ℝ = ballPolarCos p x := by
      dsimp only [u, r]
      rw [real_inner_smul_left, ballResidual_def, ballPolarCos_def, div_eq_inv_mul]
    have hxv : x - ballLMO p x = (1 + r) • u + p := by
      rw [ballLMO_of_ne hxp, sub_neg_eq_add, ← ballResidual_def]
      calc
        x + u = (x - p) + p + u := by abel
        _ = r • u + p + u := by rw [hxp_u]
        _ = (1 + r) • u + p := by module
    have hnorm_sq : ‖x - ballLMO p x‖ ^ 2 =
        (1 + r) ^ 2 + 1 + 2 * (1 + r) * ballPolarCos p x := by
      rw [hxv, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm, hp,
        real_inner_smul_left, hup]
      ring
    have hinner : ⟪ballTargetGrad p x, x - ballLMO p x⟫_ℝ =
        2 * (r * (1 + r + ballPolarCos p x)) := by
      rw [ballTargetGrad_def, hxp_u, hxv, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
        real_inner_smul_left, real_inner_smul_left, hup]
      ring
    have hle_one := (ballExactStepSize_mem_Ioc hp hxp).2
    rw [frankWolfeShortStep_def, hinner, hnorm_sq, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
      ← ballExactStepSize_of_ne hxp, min_eq_right hle_one]

/-- Feasibility preservation: if `‖p‖ = 1` and `x ∈ Metric.closedBall 0 1`, then
`ballExactFWStep p x ∈ Metric.closedBall 0 1`. -/
theorem ballExactFWStep_mem_closedBall {p x : E} (hp : ‖p‖ = 1)
    (hx : x ∈ Metric.closedBall (0 : E) 1) :
    ballExactFWStep p x ∈ Metric.closedBall (0 : E) 1 := by
  have hγ := ballExactStepSize_mem_Icc hp x
  exact convex_closedBall (0 : E) 1 hx (ballLMO_mem_closedBall hp x)
    (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 _)

/-- Short-step Frank-Wolfe trajectory characterization on `Metric.closedBall 0 1` for
`ballTargetGrad p` (`L = 2`) when `‖p‖ = 1` and `x 0 ∈ Metric.closedBall 0 1`. -/
theorem isShortStepFW_ball_iff {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hx₀ : x 0 ∈ Metric.closedBall (0 : E) 1) :
    IsShortStepFW (Metric.closedBall (0 : E) 1) 2 (ballTargetGrad p) x ↔
      ∀ t : ℕ, x (t + 1) = ballExactFWStep p (x t) := by
  constructor
  · rintro ⟨v, γ, hseq, hγ⟩ t
    by_cases hxt : x t = p
    · have hγ0 : γ t = 0 := by
        rw [hγ t, hxt, ballTargetGrad_self, frankWolfeShortStep_zero_grad]
      rw [hseq.step_eq t, hxt, hγ0]
      simp
    · have hvt : v t = ballLMO p (x t) := by
        rw [ballLMO_of_ne hxt]
        exact (isLinearMinOracle_ballTargetGrad_iff hxt).1 (hseq.oracle t)
      have hγt : γ t = ballExactStepSize p (x t) := by
        rw [hγ t, hvt, ← ballExactStepSize_eq_frankWolfeShortStep hp (x t)]
      rw [hseq.step_eq t, hvt, hγt, ← ballExactFWStep_def]
  · intro hstep
    refine ⟨fun t ↦ ballLMO p (x t), fun t ↦ ballExactStepSize p (x t),
      ⟨hx₀, fun t ↦ ⟨isLinearMinOracle_ballTargetGrad_ballLMO hp (x t),
        ballExactStepSize_mem_Icc hp (x t), hstep t⟩⟩,
      fun t ↦ ballExactStepSize_eq_frankWolfeShortStep hp (x t)⟩

/-- Exact line-search Frank-Wolfe trajectory characterization on `Metric.closedBall 0 1` for
`ballTargetObj p` when `‖p‖ = 1` and `x 0 ∈ Metric.closedBall 0 1`. -/
theorem isExactLineSearchFW_ball_iff {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hx₀ : x 0 ∈ Metric.closedBall (0 : E) 1) :
    IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x ↔
      ∀ t : ℕ, x (t + 1) = ballExactFWStep p (x t) := by
  have hf : ballTargetObj p = fun z : E ↦ ‖z - p‖ ^ 2 := funext (ballTargetObj_def p)
  have hg : ballTargetGrad p = fun z : E ↦ (2 : ℝ) • (z - p) := funext (ballTargetGrad_def p)
  have hcoinc :
      IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x ↔
        IsShortStepFW (Metric.closedBall (0 : E) 1) 2 (ballTargetGrad p) x := by
    rw [hf, hg]
    exact isExactLineSearchFW_iff_isShortStepFW_norm_sub_sq (convex_closedBall (0 : E) 1) p x
  exact hcoinc.trans (isShortStepFW_ball_iff hp hx₀)

private lemma polar_exact_residual_sq_alg {r θ D : ℝ}
    (hD : D = (r + 1) ^ 2 + 2 * (r + 1) * θ + 1) (hD0 : D ≠ 0) :
    ((1 - r * (1 + r + θ) / D) * r - r * (1 + r + θ) / D) ^ 2 -
        2 * (r * (1 + r + θ) / D) *
          ((1 - r * (1 + r + θ) / D) * r - r * (1 + r + θ) / D) * θ +
        (r * (1 + r + θ) / D) ^ 2 =
      r ^ 2 * (1 - θ ^ 2) / D := by
  field_simp [hD0]
  subst hD
  ring

private lemma polar_exact_inner_alg {r θ D : ℝ}
    (hD : D = (r + 1) ^ 2 + 2 * (r + 1) * θ + 1) (hr0 : r ≠ 0) (hD0 : D ≠ 0) :
    ((1 - r * (1 + r + θ) / D) * r - r * (1 + r + θ) / D) * θ - r * (1 + r + θ) / D =
      -((r + 1) / r) * (r ^ 2 * (1 - θ ^ 2) / D) := by
  field_simp [hr0, hD0]
  subst hD
  ring

/-- Exact line-search squared residual update: for `‖p‖ = 1` and `x ≠ p`,
`ballResidual p (ballExactFWStep p x) ^ 2 = r² (1 - θ²) / ((r + 1)² + 2 (r + 1) θ + 1)`. -/
theorem ballResidual_ballExactFWStep_sq {p x : E} (hp : ‖p‖ = 1) (hne : x ≠ p) :
    ballResidual p (ballExactFWStep p x) ^ 2 =
      ballResidual p x ^ 2 * (1 - ballPolarCos p x ^ 2) /
        ((ballResidual p x + 1) ^ 2 + 2 * (ballResidual p x + 1) * ballPolarCos p x + 1) := by
  have hv := isLinearMinOracle_ballTargetGrad_ballLMO hp x
  have hden : 0 <
      (1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x :=
    ballExactStepSize_denom_pos hp hne
  have hden' :
      (ballResidual p x + 1) ^ 2 + 2 * (ballResidual p x + 1) * ballPolarCos p x + 1 ≠ 0 :=
    by linarith
  have hd_eq :
      (1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x =
        (ballResidual p x + 1) ^ 2 + 2 * (ballResidual p x + 1) * ballPolarCos p x + 1 := by ring
  rw [ballExactFWStep_def, ballResidual_step_sq hp hne hv, ballExactStepSize_of_ne hne, hd_eq]
  exact polar_exact_residual_sq_alg rfl hden'

/-- Exact line-search inner-product update: for `‖p‖ = 1` and `x ≠ p`,
`⟪ballExactFWStep p x - p, p⟫_ℝ = -((r + 1) / r) * ballResidual p (ballExactFWStep p x) ^ 2`. -/
theorem inner_ballExactFWStep_sub_target {p x : E} (hp : ‖p‖ = 1) (hne : x ≠ p) :
    ⟪ballExactFWStep p x - p, p⟫_ℝ =
      -((ballResidual p x + 1) / ballResidual p x) *
        ballResidual p (ballExactFWStep p x) ^ 2 := by
  have hr : 0 < ballResidual p x := ballResidual_pos_iff.2 hne
  have hv := isLinearMinOracle_ballTargetGrad_ballLMO hp x
  have hden : 0 <
      (1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x :=
    ballExactStepSize_denom_pos hp hne
  have hden' :
      (ballResidual p x + 1) ^ 2 + 2 * (ballResidual p x + 1) * ballPolarCos p x + 1 ≠ 0 :=
    by linarith
  have hd_eq :
      (1 + ballResidual p x) ^ 2 + 1 + 2 * (1 + ballResidual p x) * ballPolarCos p x =
        (ballResidual p x + 1) ^ 2 + 2 * (ballResidual p x + 1) * ballPolarCos p x + 1 := by ring
  rw [ballResidual_ballExactFWStep_sq hp hne, ballExactFWStep_def,
    inner_step_sub_target hp hne hv, ballExactStepSize_of_ne hne, hd_eq]
  exact polar_exact_inner_alg rfl hr.ne' hden'

/-- Exact line-search polar cosine update: for `‖p‖ = 1`, `x ≠ p`, and
`ballExactFWStep p x ≠ p`,
`ballPolarCos p (ballExactFWStep p x) = -((r + 1) / r) * ballResidual p (ballExactFWStep p x)`. -/
theorem ballPolarCos_ballExactFWStep {p x : E} (hp : ‖p‖ = 1) (hne : x ≠ p)
    (hne' : ballExactFWStep p x ≠ p) :
    ballPolarCos p (ballExactFWStep p x) =
      -((ballResidual p x + 1) / ballResidual p x) *
        ballResidual p (ballExactFWStep p x) := by
  have hr'_ne : ballResidual p (ballExactFWStep p x) ≠ 0 :=
    (ballResidual_pos_iff.2 hne').ne'
  rw [ballPolarCos_def, ← ballResidual_def, inner_ballExactFWStep_sub_target hp hne, sq,
    ← mul_assoc, mul_div_cancel_right₀ _ hr'_ne]

/-- Universal one-step residual contraction: for `‖p‖ = 1` and every `x : E`,
`ballResidual p (ballExactFWStep p x) ≤ ballResidual p x / (1 + ballResidual p x)`. -/
theorem ballResidual_ballExactFWStep_le {p : E} (hp : ‖p‖ = 1) (x : E) :
    ballResidual p (ballExactFWStep p x) ≤
      ballResidual p x / (1 + ballResidual p x) := by
  by_cases hxp : x = p
  · simp [hxp]
  · have hr : 0 < ballResidual p x := ballResidual_pos_iff.2 hxp
    have hr1 : 0 < 1 + ballResidual p x := by linarith
    by_cases hxp' : ballExactFWStep p x = p
    · rw [hxp', ballResidual_self]
      exact div_nonneg hr.le hr1.le
    · have habs := abs_ballPolarCos_le_one hp (ballExactFWStep p x)
      have hneg_le : -ballPolarCos p (ballExactFWStep p x) ≤ 1 := (neg_le_abs _).trans habs
      rw [ballPolarCos_ballExactFWStep hp hxp hxp', neg_mul, neg_neg] at hneg_le
      rw [le_div_iff₀ hr1]
      have hmul := mul_le_mul_of_nonneg_left hneg_le hr.le
      have hsimp : ballResidual p x *
          ((ballResidual p x + 1) / ballResidual p x *
            ballResidual p (ballExactFWStep p x)) =
          ballResidual p (ballExactFWStep p x) * (1 + ballResidual p x) := by
        field_simp [hr.ne']
        ring
      linarith

/-- Equality characterization in the one-step residual contraction bound: for `‖p‖ = 1`,
`x ≠ p`, and `ballExactFWStep p x ≠ p`, equality
`ballResidual p (ballExactFWStep p x) = ballResidual p x / (1 + ballResidual p x)` holds if and
only if `|ballPolarCos p (ballExactFWStep p x)| = 1`. -/
theorem ballResidual_ballExactFWStep_eq_iff {p x : E} (hp : ‖p‖ = 1) (hne : x ≠ p)
    (hne' : ballExactFWStep p x ≠ p) :
    ballResidual p (ballExactFWStep p x) = ballResidual p x / (1 + ballResidual p x) ↔
      |ballPolarCos p (ballExactFWStep p x)| = 1 := by
  have hr : 0 < ballResidual p x := ballResidual_pos_iff.2 hne
  have hr1 : 0 < 1 + ballResidual p x := by linarith
  have hr'_nn : 0 ≤ ballResidual p (ballExactFWStep p x) := ballResidual_nonneg p _
  have hcos : ballPolarCos p (ballExactFWStep p x) =
      -((ballResidual p x + 1) / ballResidual p x) *
        ballResidual p (ballExactFWStep p x) :=
    ballPolarCos_ballExactFWStep hp hne hne'
  have habs : |ballPolarCos p (ballExactFWStep p x)| =
      (ballResidual p x + 1) / ballResidual p x *
        ballResidual p (ballExactFWStep p x) := by
    rw [hcos, abs_mul, abs_neg, abs_of_pos (div_pos (by linarith) hr), abs_of_nonneg hr'_nn]
  rw [habs]
  constructor
  · intro heq
    rw [heq]
    field_simp [hr.ne', hr1.ne']
    ring
  · intro heq
    rw [eq_div_iff hr1.ne']
    have hmul : ballResidual p x *
        ((ballResidual p x + 1) / ballResidual p x *
          ballResidual p (ballExactFWStep p x)) =
        ballResidual p x * 1 := congrArg (fun t : ℝ ↦ ballResidual p x * t) heq
    have hsimp : ballResidual p x *
        ((ballResidual p x + 1) / ballResidual p x *
          ballResidual p (ballExactFWStep p x)) =
        ballResidual p (ballExactFWStep p x) * (1 + ballResidual p x) := by
      field_simp [hr.ne']
      ring
    linarith

/-- Residual bound `ballResidual p (x t) ≤ 1 / (t + 1 / ballResidual p (x 0))` along any exact
line-search Frank-Wolfe trajectory on `Metric.closedBall 0 1` with `‖p‖ = 1` and
`0 < ballResidual p (x 0)`. -/
theorem ballResidual_le_inv_add_of_init_pos {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    (hr₀ : 0 < ballResidual p (x 0)) (t : ℕ) :
    ballResidual p (x t) ≤ 1 / ((t : ℝ) + 1 / ballResidual p (x 0)) := by
  have hx₀ : x 0 ∈ Metric.closedBall (0 : E) 1 :=
    hfw.mem (convex_closedBall (0 : E) 1) 0
  have hstep : ∀ k : ℕ, x (k + 1) = ballExactFWStep p (x k) :=
    (isExactLineSearchFW_ball_iff hp hx₀).1 hfw
  induction t with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_div_one_div]
  | succ t ih =>
    set A : ℝ := (t : ℝ) + 1 / ballResidual p (x 0)
    have hA : 0 < A := add_pos_of_nonneg_of_pos (Nat.cast_nonneg t) (one_div_pos.2 hr₀)
    have h1 := ballResidual_ballExactFWStep_le hp (x t)
    rw [← hstep t] at h1
    have hrt_nn : 0 ≤ ballResidual p (x t) := ballResidual_nonneg p (x t)
    have hmono : ballResidual p (x t) / (1 + ballResidual p (x t)) ≤
        (1 / A) / (1 + 1 / A) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    have halg : (1 / A) / (1 + 1 / A) = 1 / ((t + 1 : ℕ) + 1 / ballResidual p (x 0)) := by
      rw [Nat.cast_add, Nat.cast_one]
      have hA1 : A + 1 ≠ 0 := by positivity
      have h1A : 1 + 1 / A ≠ 0 := by positivity
      dsimp only [A] at hA hA1 h1A ⊢
      field_simp [hA.ne', hA1, h1A]
      ring
    exact h1.trans (hmono.trans_eq halg)

/-- Sublinear primal-gap upper bound `f(x_t) - f(p) ≤ 1 / (t + 1 / r₀)²` requiring only
`0 < ballResidual p (x 0)`. -/
theorem ballTargetObj_sub_le_inv_add_sq_of_init_pos {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    (hr₀ : 0 < ballResidual p (x 0)) (t : ℕ) :
    ballTargetObj p (x t) - ballTargetObj p p ≤
      1 / ((t : ℝ) + 1 / ballResidual p (x 0)) ^ 2 := by
  have hle := ballResidual_le_inv_add_of_init_pos hp hfw hr₀ t
  have hsq := pow_le_pow_left₀ (ballResidual_nonneg p (x t)) hle 2
  rw [ballResidual_sq, div_pow, one_pow] at hsq
  simpa [ballTargetObj_self] using hsq

/-- **Sublinear convergence rate on the Euclidean unit ball.** Along any exact line-search
Frank-Wolfe trajectory on `Metric.closedBall 0 1` (`‖p‖ = 1`), for every `t : ℕ` with
`0 < ballResidual p (x t)`,
`ballTargetObj p (x t) - ballTargetObj p p ≤ 1 / (t + 1 / ballResidual p (x 0)) ^ 2`. -/
theorem ballTargetObj_sub_le_inv_add_sq {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    {t : ℕ} (hrt : 0 < ballResidual p (x t)) :
    ballTargetObj p (x t) - ballTargetObj p p ≤
      1 / ((t : ℝ) + 1 / ballResidual p (x 0)) ^ 2 := by
  have hr₀ : 0 < ballResidual p (x 0) := by
    by_contra hle0
    have h0 : ballResidual p (x 0) = 0 :=
      le_antisymm (not_lt.1 hle0) (ballResidual_nonneg p (x 0))
    have hmon := hfw.antitone (Nat.zero_le t)
    dsimp only [Function.comp_def] at hmon
    rw [← ballResidual_sq, ← ballResidual_sq, h0, zero_pow two_ne_zero] at hmon
    linarith [sq_pos_of_pos hrt]
  exact ballTargetObj_sub_le_inv_add_sq_of_init_pos hp hfw hr₀ t

/-- `O(1 / √ε)` iteration-complexity bound: for every `0 < ε` and `t : ℕ` with
`1 / Real.sqrt ε ≤ t`, `ballTargetObj p (x t) - ballTargetObj p p ≤ ε`. -/
theorem ballTargetObj_sub_le_of_inv_sqrt_le {p : E} (hp : ‖p‖ = 1) {x : ℕ → E}
    (hfw : IsExactLineSearchFW (Metric.closedBall (0 : E) 1) (ballTargetObj p) (ballTargetGrad p) x)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 1 / Real.sqrt ε ≤ (t : ℝ)) :
    ballTargetObj p (x t) - ballTargetObj p p ≤ ε := by
  rcases (ballResidual_nonneg p (x 0)).eq_or_lt with hr0_zero | hr₀
  · have hmon := hfw.antitone (Nat.zero_le t)
    dsimp only [Function.comp_def] at hmon
    have h0 : ballTargetObj p (x 0) = 0 := by
      rw [← ballResidual_sq, ← hr0_zero, zero_pow two_ne_zero]
    rw [ballTargetObj_self, sub_zero]
    linarith
  · refine (ballTargetObj_sub_le_inv_add_sq_of_init_pos hp hfw hr₀ t).trans ?_
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
    have hle_sum : 1 / Real.sqrt ε ≤ (t : ℝ) + 1 / ballResidual p (x 0) :=
      ht.trans (le_add_of_nonneg_right (one_div_nonneg.2 hr₀.le))
    have hsq_le : (1 / Real.sqrt ε) ^ 2 ≤ ((t : ℝ) + 1 / ballResidual p (x 0)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle_sum 2
    rw [div_pow, one_pow, Real.sq_sqrt hε.le] at hsq_le
    rw [div_le_iff₀ (lt_of_lt_of_le (div_pos zero_lt_one hε) hsq_le)]
    have hmul := mul_le_mul_of_nonneg_left hsq_le hε.le
    rwa [mul_one_div_cancel hε.ne'] at hmul

end ExactLineSearchAndRate

end Papers.arxiv_2602_04378

end

end
