module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "Third-Order Dynamical
   Systems for Generalized Inverse Mixed Variational Inequality Problems", arXiv:2602.11817 (v1),
   https://arxiv.org/abs/2602.11817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11817.Preliminaries
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Convergence of the Continuous-Time Third-Order GIMVI System

Continuous-time Lyapunov analysis, exponential convergence theorems, parameter-selection regimes,
and joint intended-domain witnesses for Section 3 of Nam Van Tran, *Third-Order Dynamical Systems
for Generalized Inverse Mixed Variational Inequality Problems* (`arXiv:2602.11817v1`). All results
are proved under standard Lean axioms.

## Main declarations

* Parameters & uniqueness: `contC2`, `contC1`, `contC0`, `contA1`, `contA0`, `paramDelta`,
  `eq_of_isGimviSol`.
* Lyapunov convergence & rate corollaries: `norm_sub_sq_le_poly_exp`,
  `norm_sub_sq_le_poly_exp_of_three_mul_le`, `norm_sub_sq_le_poly_exp_of_lt_three_mul`,
  `exponential_convergence_strongGlobalSolution`,
  `exponential_convergence_strongGlobalSolution_exp_neg_mul`,
  `exponential_convergence_strongGlobalSolution_of_zero_vel`,
  `not_exponential_convergence_zero_vel_prefactor`.
* Small-rate regime: `contC0_pos_of_lt_min`, `contC1_pos_of_lt_min`, `contA0_pos_of_lt_sq_div_two`,
  `exists_eps_pos_continuousCond_of_pos`, `exponential_convergence_of_coeff_bounds`,
  `exponential_convergence_of_coeff_bounds_exp_neg_mul`,
  `exponential_convergence_of_coeff_bounds_of_zero_vel`, `continuousSystem_small_coeff_witness`.
* Unit-rate (`ε = 1`) and double-rate (`ε = 2`) regimes: `epsOne_beta_interval_nonempty`,
  `epsOne_q_p_interval_nonempty`, `continuousCond_one_of_interval`,
  `norm_sub_sq_le_poly_exp_of_eps_one`, `exponential_convergence_of_eps_one`,
  `exponential_convergence_of_eps_one_exp_neg_mul`,
  `exponential_convergence_of_eps_one_of_zero_vel`, `epsTwo_beta_interval_nonempty`,
  `epsTwo_q_p_interval_nonempty`, `continuousCond_two_of_interval`,
  `norm_sub_sq_le_poly_exp_of_eps_two`, `norm_sub_sq_le_poly_exp_neg_two`,
  `exponential_convergence_of_eps_two`, `exponential_convergence_of_eps_two_exp_neg_mul`,
  `exponential_convergence_of_eps_two_of_zero_vel`, `continuousSystem_eps_two_witness`.

## Source correspondence

Read against `third-order_GIMVIPs_-_v3.tex`:

* Section 3 (`Assumption 1 \label{a3.1}`, lines 468–479) and Section 3.1 (eqs. `(12)–(23)`,
  `Thm 3.1 \label{dl3.2}`, `Rmk 3.2–3.3`, lines 483–653): parameters, `eq_of_isGimviSol`,
  `norm_sub_sq_le_poly_exp`, `exponential_convergence_strongGlobalSolution`,
  `exponential_convergence_strongGlobalSolution_of_zero_vel`,
  `not_exponential_convergence_zero_vel_prefactor`.
* Section 3.2, Corollary 3.4 (`\label{hq3.5}`, eqs. `(25)–(26)`, lines 655–664):
  `contC0_pos_of_lt_min`, `contC1_pos_of_lt_min`, `contA0_pos_of_lt_sq_div_two`,
  `exists_eps_pos_continuousCond_of_pos`, `exponential_convergence_of_coeff_bounds`.
* Section 3.2, Theorem 3.5 (`ε = 1`, eqs. `(27)–(30)`, lines 666–724) and
  Theorem 3.6 (`ε = 2`, eqs. `(37)–(39)`, lines 733–821): interval nonemptiness, Lyapunov
  condition verifications, polynomial-exponential bounds, and exponential convergence.

## Formalization Notes

* Theorem 3.1 (`\label{dl3.2}`, lines 513–515) states `‖w(t) - w*‖ ≤ μ ‖w(t₀) - w*‖ e^{-θ t}`
  without `w'(t₀) = w''(t₀) = 0`; when `w(t₀) = w*` and `w'(t₀) ≠ 0` the bound fails
  (`not_exponential_convergence_zero_vel_prefactor`). The sharp bound uses
  `‖v₀ - w*‖ + ‖v₁‖ + ‖v₂‖` (`exponential_convergence_strongGlobalSolution`), and the
  `‖w(t₀) - w*‖` prefactor holds under `v₁ = 0` and `v₂ = 0`
  (`exponential_convergence_strongGlobalSolution_of_zero_vel`).
* In the proof of Theorem 3.1, lines 552 and 556 omit the square on `‖Ψ(w)‖`, lines 567 and 573
  miswrite the `φ₂` coefficient, line 572 writes `- 2 a₁` for `- 2 a₂` (fixed via `(12)` on lines
  578–579), and line 575 claims `C₀ > 0` unnecessarily. Theorem 3.6 line 776 writes `2 / δ` for
  `2 / (c₁ c²)`. See `Papers.arxiv_2602_11817.Operators` for the `β²` erratum in `(6)`/`(11)`.
-/

@[expose] public section

namespace Papers.arxiv_2602_11817

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### Continuous-Time Lyapunov Parameters and Uniqueness -/

section ParametersAndUniqueness

/-- Continuous-time Lyapunov parameter `C₂ = c₁ * a₁ / a₀`. -/
noncomputable def contC2 (c₁ a₀ a₁ : ℝ) : ℝ := c₁ * a₁ / a₀

/-- Definitional equality for `contC2`. -/
theorem contC2_def (c₁ a₀ a₁ : ℝ) : contC2 c₁ a₀ a₁ = c₁ * a₁ / a₀ := rfl

/-- Continuous-time Lyapunov parameter `C₁ = c₁ * a₂ * a₁ / a₀ - 3`. -/
noncomputable def contC1 (c₁ a₀ a₁ a₂ : ℝ) : ℝ := c₁ * a₂ * a₁ / a₀ - 3

/-- Definitional equality for `contC1`. -/
theorem contC1_def (c₁ a₀ a₁ a₂ : ℝ) : contC1 c₁ a₀ a₁ a₂ = c₁ * a₂ * a₁ / a₀ - 3 := rfl

/-- Continuous-time Lyapunov parameter `C₀ = c₁ * a₁ ^ 2 / a₀ - 2 * a₂`. -/
noncomputable def contC0 (c₁ a₀ a₁ a₂ : ℝ) : ℝ := c₁ * a₁ ^ 2 / a₀ - 2 * a₂

/-- Definitional equality for `contC0`. -/
theorem contC0_def (c₁ a₀ a₁ a₂ : ℝ) : contC0 c₁ a₀ a₁ a₂ = c₁ * a₁ ^ 2 / a₀ - 2 * a₂ := rfl

/-- Continuous-time Lyapunov parameter `A₁ = c₁ * a₂ / a₀`. -/
noncomputable def contA1 (c₁ a₀ a₂ : ℝ) : ℝ := c₁ * a₂ / a₀

/-- Definitional equality for `contA1`. -/
theorem contA1_def (c₁ a₀ a₂ : ℝ) : contA1 c₁ a₀ a₂ = c₁ * a₂ / a₀ := rfl

/-- Continuous-time Lyapunov parameter `A₀ = (c₁ / a₀) * (a₂ ^ 2 - 2 * a₁)`. -/
noncomputable def contA0 (c₁ a₀ a₁ a₂ : ℝ) : ℝ := c₁ / a₀ * (a₂ ^ 2 - 2 * a₁)

/-- Definitional equality for `contA0`. -/
theorem contA0_def (c₁ a₀ a₁ a₂ : ℝ) : contA0 c₁ a₀ a₁ a₂ = c₁ / a₀ * (a₂ ^ 2 - 2 * a₁) := rfl

/-- Auxiliary reciprocal parameter `δ = 1 / (c₁ ^ 2 * c ^ 2)`. -/
noncomputable def paramDelta (c₁ c : ℝ) : ℝ := 1 / (c₁ ^ 2 * c ^ 2)

/-- Definitional equality for `paramDelta`. -/
theorem paramDelta_def (c₁ c : ℝ) : paramDelta c₁ c = 1 / (c₁ ^ 2 * c ^ 2) := rfl

/-- Uniqueness of the GIMVI solution whenever the sharp residual modulus `gimviC` is positive. -/
theorem eq_of_isGimviSol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Set H} {F g : H → H} {h : H → EReal}
    (hφ : TauCeti.IsProper (constrainedCost Ω h))
    (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (constrainedCost Ω h))
    {lam η ζ β γ : ℝ} (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖)
    (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) (hc : 0 < gimviC lam η ζ β γ)
    {w₁ w₂ : H} (hw₁ : IsGimviSol Ω F g h w₁) (hw₂ : IsGimviSol Ω F g h w₂) :
    w₁ = w₂ := by
  have hres1 : gimviResidual Ω F g h γ w₁ = 0 :=
    (gimviResidual_eq_zero_iff_isGimviSol hφ hconv hlsc hγ).mpr hw₁
  have hle : gimviC lam η ζ β γ * ‖w₁ - w₂‖ ≤ 0 := by
    simpa [hres1] using gimviResidual_norm_ge hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hw₂ w₁
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hc))

end ParametersAndUniqueness

/-! ### Algebraic Parameter Regimes and Continuity Helpers -/

section AlgebraicParameterRegimes

/-- Positivity of `contC0` under the subquadratic damping and upper `a₀` bounds. -/
theorem contC0_pos_of_lt_min {c₁ a₀ a₁ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hbound : a₀ < c₁ * min (a₁ * a₂ / 3) (a₁ ^ 2 / (2 * a₂))) :
    0 < contC0 c₁ a₀ a₁ a₂ := by
  have hlt : a₀ < c₁ * (a₁ ^ 2 / (2 * a₂)) := hbound.trans_le <| by
    by_cases hc1 : 0 ≤ c₁
    · exact mul_le_mul_of_nonneg_left (min_le_right _ _) hc1
    · have hmin_pos : 0 < min (a₁ * a₂ / 3) (a₁ ^ 2 / (2 * a₂)) := by positivity
      linarith [mul_neg_of_neg_of_pos (lt_of_not_ge hc1) hmin_pos]
  rw [contC0_def]
  have hmul : 2 * a₂ * a₀ < c₁ * a₁ ^ 2 := by
    have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * a₂)
    have hr : 2 * a₂ * (c₁ * (a₁ ^ 2 / (2 * a₂))) = c₁ * a₁ ^ 2 := by field_simp [ha₂.ne']
    linarith
  exact sub_pos.mpr ((lt_div_iff₀ ha₀).mpr hmul)

/-- Positivity of `contC1` under the subquadratic damping and upper `a₀` bounds. -/
theorem contC1_pos_of_lt_min {c₁ a₀ a₁ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hbound : a₀ < c₁ * min (a₁ * a₂ / 3) (a₁ ^ 2 / (2 * a₂))) :
    0 < contC1 c₁ a₀ a₁ a₂ := by
  have hc1_pos : 0 < c₁ := pos_of_mul_pos_left (ha₀.trans hbound) (by positivity)
  have hlt : a₀ < c₁ * (a₁ * a₂ / 3) :=
    hbound.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hc1_pos.le)
  rw [contC1_def]; exact sub_pos.mpr ((lt_div_iff₀ ha₀).mpr (by linarith))

/-- Positivity of `contA0` when `a₁ < a₂ ^ 2 / 2` and `0 < c₁, a₀`. -/
theorem contA0_pos_of_lt_sq_div_two {c₁ a₀ a₁ a₂ : ℝ} (hc₁ : 0 < c₁) (ha₀ : 0 < a₀)
    (ha₁_lt : a₁ < a₂ ^ 2 / 2) : 0 < contA0 c₁ a₀ a₁ a₂ := by
  rw [contA0_def]; exact mul_pos (div_pos hc₁ ha₀) (by linarith)

/-- Continuity at `ε = 0⁺`: whenever `c, c₁, a₀, a₁, a₂, C₀, C₁, A₀` are all positive, there
exists `ε > 0` satisfying all six continuous-time Lyapunov parameter inequalities. -/
theorem exists_eps_pos_continuousCond_of_pos {c c₁ a₀ a₁ a₂ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hC₀ : 0 < contC0 c₁ a₀ a₁ a₂) (hC₁ : 0 < contC1 c₁ a₀ a₁ a₂)
    (hA₀ : 0 < contA0 c₁ a₀ a₁ a₂) :
    ∃ ε > 0,
      0 ≤ -ε ^ 3 + a₂ * ε ^ 2 - a₁ * ε + c₁ * c ^ 2 * a₀ ∧
      0 ≤ contC2 c₁ a₀ a₁ * ε ^ 2 - contC1 c₁ a₀ a₁ a₂ * ε + contC0 c₁ a₀ a₁ a₂ ∧
      0 ≤ 3 * ε ^ 2 - 2 * a₂ * ε + a₁ ∧
      0 ≤ -2 * contC2 c₁ a₀ a₁ * ε + contC1 c₁ a₀ a₁ a₂ ∧
      0 ≤ -contA1 c₁ a₀ a₂ * ε + contA0 c₁ a₀ a₁ a₂ ∧
      2 * ε < a₂ := by
  set C₂ := contC2 c₁ a₀ a₁; set C₁ := contC1 c₁ a₀ a₁ a₂; set C₀ := contC0 c₁ a₀ a₁ a₂
  set A₁ := contA1 c₁ a₀ a₂; set A₀ := contA0 c₁ a₀ a₁ a₂
  have ev_of : ∀ {p : ℝ → ℝ}, Continuous p → 0 < p 0 → ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < p ε :=
    fun hp h0 ↦ hp.continuousAt.eventually (lt_mem_nhds h0)
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hev := (hmem.and
    (((ev_of (p := fun ε ↦ -ε ^ 3 + a₂ * ε ^ 2 - a₁ * ε + c₁ * c ^ 2 * a₀) (by fun_prop)
      (by ring_nf; positivity)).and
      ((ev_of (p := fun ε ↦ C₂ * ε ^ 2 - C₁ * ε + C₀) (by fun_prop) (by simpa using hC₀)).and
      ((ev_of (p := fun ε ↦ 3 * ε ^ 2 - 2 * a₂ * ε + a₁) (by fun_prop) (by simpa using ha₁)).and
      ((ev_of (p := fun ε ↦ -2 * C₂ * ε + C₁) (by fun_prop) (by simpa using hC₁)).and
      ((ev_of (p := fun ε ↦ -A₁ * ε + A₀) (by fun_prop) (by simpa using hA₀)).and
      (ev_of (p := fun ε ↦ a₂ - 2 * ε) (by fun_prop) (by simpa using ha₂))))))).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨ε, hε, h1, h2, h3, h4, h5, h6⟩ := hev
  exact ⟨ε, hε, h1.le, h2.le, h3.le, h4.le, h5.le, sub_pos.mp h6⟩

/-- Interval nonemptiness for `a₁` in the `ε = 1` regime: `underlineBeta < barBeta`. -/
theorem epsOne_beta_interval_nonempty {δ a₂ : ℝ}
    (ha₂ : max 3 (max (3 * δ + 2) (4 * δ)) < a₂) :
    max (2 * a₂ - 3) (δ * (2 * a₂ - 3)) < (1 / 2 : ℝ) * a₂ * (a₂ - 1) := by
  have h3 : 3 < a₂ := (le_max_left _ _).trans_lt ha₂
  have h4δ : 4 * δ < a₂ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ha₂
  have hm1 : 4 * δ * (2 * a₂ - 3) < a₂ * (2 * a₂ - 3) := mul_lt_mul_of_pos_right h4δ (by linarith)
  exact max_lt (by nlinarith) (by nlinarith)

/-- Interval nonemptiness for `a₀` in the `ε = 1` regime: `underlineQ < barP`. -/
theorem epsOne_q_p_interval_nonempty {c c₁ a₁ a₂ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁)
    (ha₂ : max 3 (max (3 * paramDelta c₁ c + 2) (4 * paramDelta c₁ c)) < a₂)
    (ha₁_lo : max (2 * a₂ - 3) (paramDelta c₁ c * (2 * a₂ - 3)) < a₁) :
    (a₁ - a₂ + 1) / (c₁ * c ^ 2) <
      c₁ * min (a₁ * (a₂ - 2) / 3) (a₁ * (a₁ - a₂ + 1) / (2 * a₂ - 3)) := by
  let δ := paramDelta c₁ c
  have h3 : 3 < a₂ := (le_max_left _ _).trans_lt ha₂
  have h3δ : 3 * δ + 2 < a₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ha₂
  have hlo1 : 2 * a₂ - 3 < a₁ := (le_max_left _ _).trans_lt ha₁_lo
  have hlo2 : δ * (2 * a₂ - 3) < a₁ := (le_max_right _ _).trans_lt ha₁_lo
  have ha₁_pos : 0 < a₁ := by linarith
  have h2a : 0 < 2 * a₂ - 3 := by linarith
  have hcc : 0 < c₁ * c ^ 2 := by positivity
  have hinv : 1 / (c₁ * c ^ 2) = c₁ * δ := by dsimp only [δ]; rw [paramDelta_def]; field_simp
  rw [mul_min_of_nonneg _ _ hc₁.le]
  refine lt_min ?_ ?_
  · have h1 : (a₁ - a₂ + 1) / (c₁ * c ^ 2) < a₁ / (c₁ * c ^ 2) :=
      div_lt_div_of_pos_right (by linarith) hcc
    have h2 : a₁ / (c₁ * c ^ 2) = c₁ * (a₁ * δ) := by
      rw [div_eq_mul_inv, ← one_div, hinv]; ring
    have h3' : a₁ * δ < a₁ * (a₂ - 2) / 3 := by
      have hδlt : δ < (a₂ - 2) / 3 := by linarith
      exact (mul_lt_mul_of_pos_left hδlt ha₁_pos).trans_eq (by ring)
    linarith [mul_lt_mul_of_pos_left h3' hc₁]
  · have hLHS : (a₁ - a₂ + 1) / (c₁ * c ^ 2) = c₁ * ((a₁ - a₂ + 1) * δ) := by
      rw [div_eq_mul_inv, ← one_div, hinv]; ring
    rw [hLHS]; refine mul_lt_mul_of_pos_left ?_ hc₁
    have hδlt : δ < a₁ / (2 * a₂ - 3) := (lt_div_iff₀ h2a).mpr hlo2
    exact (mul_lt_mul_of_pos_left hδlt (by linarith : 0 < a₁ - a₂ + 1)).trans_eq (by ring)

/-- Verification of the six continuous-time Lyapunov conditions at `ε = 1` under the unit-rate
interval bounds. -/
theorem continuousCond_one_of_interval {c c₁ a₀ a₁ a₂ : ℝ} (hc : 0 < c) (ha₀ : 0 < a₀)
    (ha₂ : max 3 (max (3 * paramDelta c₁ c + 2) (4 * paramDelta c₁ c)) < a₂)
    (ha₁_lo : max (2 * a₂ - 3) (paramDelta c₁ c * (2 * a₂ - 3)) < a₁)
    (ha₁_hi : a₁ < (1 / 2 : ℝ) * a₂ * (a₂ - 1))
    (ha₀_lo : (a₁ - a₂ + 1) / (c₁ * c ^ 2) < a₀)
    (ha₀_hi : a₀ < c₁ * min (a₁ * (a₂ - 2) / 3) (a₁ * (a₁ - a₂ + 1) / (2 * a₂ - 3))) :
    0 ≤ -(1 : ℝ) ^ 3 + a₂ * 1 ^ 2 - a₁ * 1 + c₁ * c ^ 2 * a₀ ∧
      0 ≤ contC2 c₁ a₀ a₁ * 1 ^ 2 - contC1 c₁ a₀ a₁ a₂ * 1 + contC0 c₁ a₀ a₁ a₂ ∧
      0 ≤ 3 * 1 ^ 2 - 2 * a₂ * 1 + a₁ ∧
      0 ≤ -2 * contC2 c₁ a₀ a₁ * 1 + contC1 c₁ a₀ a₁ a₂ ∧
      0 ≤ -contA1 c₁ a₀ a₂ * 1 + contA0 c₁ a₀ a₁ a₂ ∧
      2 * (1 : ℝ) < a₂ := by
  have h3 : 3 < a₂ := (le_max_left _ _).trans_lt ha₂
  have hlo1 : 2 * a₂ - 3 < a₁ := (le_max_left _ _).trans_lt ha₁_lo
  have ha₁_pos : 0 < a₁ := by linarith
  have h2a : 0 < 2 * a₂ - 3 := by linarith
  have hnum_pos : 0 < a₁ - a₂ + 1 := by linarith
  have ha2_sub : 0 < a₂ - 2 := by linarith
  have hc₁ : 0 < c₁ := pos_of_mul_pos_left (ha₀.trans ha₀_hi)
    (lt_min (by positivity) (by positivity)).le
  have ha₀_hi1 := ha₀_hi.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hc₁.le)
  have ha₀_hi2 := ha₀_hi.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁.le)
  refine ⟨?_, ?_, by linarith, ?_, ?_, by linarith⟩
  · have hmul := (div_lt_iff₀ (by positivity : 0 < c₁ * c ^ 2)).mp ha₀_lo; linarith
  · rw [contC2_def, contC1_def, contC0_def]
    have hm := mul_lt_mul_of_pos_right ha₀_hi2 h2a
    have hr : c₁ * (a₁ * (a₁ - a₂ + 1) / (2 * a₂ - 3)) * (2 * a₂ - 3) =
        c₁ * a₁ * (a₁ - a₂ + 1) := by rw [mul_assoc, div_mul_cancel₀ _ h2a.ne', mul_assoc]
    have hdiv : (2 * a₂ - 3 : ℝ) < c₁ * a₁ * (a₁ - a₂ + 1) / a₀ :=
      (lt_div_iff₀ ha₀).mpr (by linarith)
    linarith [show c₁ * a₁ / a₀ * 1 ^ 2 - (c₁ * a₂ * a₁ / a₀ - 3) * 1 +
      (c₁ * a₁ ^ 2 / a₀ - 2 * a₂) = c₁ * a₁ * (a₁ - a₂ + 1) / a₀ - (2 * a₂ - 3) by ring]
  · rw [contC2_def, contC1_def]
    have hdiv : (3 : ℝ) < c₁ * a₁ * (a₂ - 2) / a₀ := (lt_div_iff₀ ha₀).mpr (by linarith)
    linarith [show -2 * (c₁ * a₁ / a₀) * 1 + (c₁ * a₂ * a₁ / a₀ - 3) =
      c₁ * a₁ * (a₂ - 2) / a₀ - 3 by ring]
  · rw [contA1_def, contA0_def, show -(c₁ * a₂ / a₀) * 1 + c₁ / a₀ * (a₂ ^ 2 - 2 * a₁) =
      (c₁ / a₀) * (a₂ * (a₂ - 1) - 2 * a₁) by ring]
    exact mul_nonneg (div_nonneg hc₁.le ha₀.le) (by linarith)

/-- Interval nonemptiness for `a₁` in the `ε = 2` regime. -/
theorem epsTwo_beta_interval_nonempty {δ a₂ : ℝ}
    (ha₂ : max (8 * δ) (max 6 (6 * δ + 4)) < a₂) :
    max (4 * (a₂ - 3)) (4 * δ * (a₂ - 3)) < (1 / 2 : ℝ) * a₂ * (a₂ - 2) := by
  have h8δ : 8 * δ < a₂ := (le_max_left _ _).trans_lt ha₂
  have h6 : 6 < a₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ha₂
  exact max_lt (by nlinarith) (by nlinarith)

/-- Interval nonemptiness for `a₀` in the `ε = 2` regime. -/
theorem epsTwo_q_p_interval_nonempty {c c₁ a₁ a₂ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁)
    (ha₂ : max (8 * paramDelta c₁ c) (max 6 (6 * paramDelta c₁ c + 4)) < a₂)
    (ha₁_lo : max (4 * (a₂ - 3)) (4 * paramDelta c₁ c * (a₂ - 3)) < a₁) :
    2 / (c₁ * c ^ 2) * (a₁ - 2 * a₂ + 4) <
      c₁ * a₁ * min ((a₁ - 2 * a₂ + 4) / (2 * (a₂ - 3))) ((1 / 3 : ℝ) * (a₂ - 4)) := by
  let δ := paramDelta c₁ c
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [paramDelta_def]; positivity
  have h6 : 6 < a₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ha₂
  have h6δ : 6 * δ + 4 < a₂ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ha₂
  have hlo1 : 4 * (a₂ - 3) < a₁ := (le_max_left _ _).trans_lt ha₁_lo
  have hlo2 : 4 * δ * (a₂ - 3) < a₁ := (le_max_right _ _).trans_lt ha₁_lo
  have ha₁_pos : 0 < a₁ := by linarith
  have ha₂_sub3 : 0 < 2 * (a₂ - 3) := by linarith
  have hnum_pos : 0 < a₁ - 2 * a₂ + 4 := by linarith
  have hinv : 1 / (c₁ * c ^ 2) = c₁ * δ := by dsimp only [δ]; rw [paramDelta_def]; field_simp
  have hLHS : 2 / (c₁ * c ^ 2) * (a₁ - 2 * a₂ + 4) =
      (c₁ * a₁) * ((2 * δ * (a₁ - 2 * a₂ + 4)) / a₁) := by
    rw [div_eq_mul_inv, ← one_div, hinv]; field_simp
  rw [hLHS]; refine mul_lt_mul_of_pos_left (lt_min ?_ ?_) (mul_pos hc₁ ha₁_pos)
  · rw [div_lt_div_iff₀ ha₁_pos ha₂_sub3]; nlinarith
  · rw [div_lt_iff₀ ha₁_pos]; nlinarith

/-- Verification of the six continuous-time Lyapunov conditions at `ε = 2` under the double-rate
interval bounds. -/
theorem continuousCond_two_of_interval {c c₁ a₀ a₁ a₂ : ℝ} (hc : 0 < c) (ha₀ : 0 < a₀)
    (ha₂ : max (8 * paramDelta c₁ c) (max 6 (6 * paramDelta c₁ c + 4)) < a₂)
    (ha₁_lo : max (4 * (a₂ - 3)) (4 * paramDelta c₁ c * (a₂ - 3)) < a₁)
    (ha₁_hi : a₁ < (1 / 2 : ℝ) * a₂ * (a₂ - 2))
    (ha₀_lo : 2 / (c₁ * c ^ 2) * (a₁ - 2 * a₂ + 4) < a₀)
    (ha₀_hi : a₀ < c₁ * a₁ *
      min ((a₁ - 2 * a₂ + 4) / (2 * (a₂ - 3))) ((1 / 3 : ℝ) * (a₂ - 4))) :
    0 ≤ -(2 : ℝ) ^ 3 + a₂ * 2 ^ 2 - a₁ * 2 + c₁ * c ^ 2 * a₀ ∧
      0 ≤ contC2 c₁ a₀ a₁ * 2 ^ 2 - contC1 c₁ a₀ a₁ a₂ * 2 + contC0 c₁ a₀ a₁ a₂ ∧
      0 ≤ 3 * 2 ^ 2 - 2 * a₂ * 2 + a₁ ∧
      0 ≤ -2 * contC2 c₁ a₀ a₁ * 2 + contC1 c₁ a₀ a₁ a₂ ∧
      0 ≤ -contA1 c₁ a₀ a₂ * 2 + contA0 c₁ a₀ a₁ a₂ ∧
      2 * (2 : ℝ) < a₂ := by
  have h6 : 6 < a₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ha₂
  have hlo1 : 4 * (a₂ - 3) < a₁ := (le_max_left _ _).trans_lt ha₁_lo
  have ha₁_pos : 0 < a₁ := by linarith
  have h2a : 0 < 2 * (a₂ - 3) := by linarith
  have hnum_pos : 0 < a₁ - 2 * a₂ + 4 := by linarith
  have ha₂_sub4 : 0 < a₂ - 4 := by linarith
  have hc₁ : 0 < c₁ := pos_of_mul_pos_left (pos_of_mul_pos_left (ha₀.trans ha₀_hi)
    (lt_min (by positivity) (by positivity)).le) ha₁_pos.le
  have ha₀_hi1 := ha₀_hi.trans_le
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hc₁.le ha₁_pos.le))
  have ha₀_hi2 := ha₀_hi.trans_le
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hc₁.le ha₁_pos.le))
  refine ⟨?_, ?_, by linarith, ?_, ?_, by linarith⟩
  · have hm := mul_lt_mul_of_pos_left ha₀_lo (by positivity : 0 < c₁ * c ^ 2)
    have hl : c₁ * c ^ 2 * (2 / (c₁ * c ^ 2) * (a₁ - 2 * a₂ + 4)) =
        2 * (a₁ - 2 * a₂ + 4) := by field_simp
    linarith
  · rw [contC2_def, contC1_def, contC0_def]
    have hm := mul_lt_mul_of_pos_right ha₀_hi1 h2a
    have hr : c₁ * a₁ * ((a₁ - 2 * a₂ + 4) / (2 * (a₂ - 3))) * (2 * (a₂ - 3)) =
        c₁ * a₁ * (a₁ - 2 * a₂ + 4) := by rw [mul_assoc, div_mul_cancel₀ _ h2a.ne']
    have hdiv : 2 * (a₂ - 3) < c₁ * a₁ * (a₁ - 2 * a₂ + 4) / a₀ :=
      (lt_div_iff₀ ha₀).mpr (by linarith)
    linarith [show c₁ * a₁ / a₀ * 2 ^ 2 - (c₁ * a₂ * a₁ / a₀ - 3) * 2 +
      (c₁ * a₁ ^ 2 / a₀ - 2 * a₂) = c₁ * a₁ * (a₁ - 2 * a₂ + 4) / a₀ - 2 * (a₂ - 3) by ring]
  · rw [contC2_def, contC1_def]
    have hdiv : (3 : ℝ) < c₁ * a₁ * (a₂ - 4) / a₀ := (lt_div_iff₀ ha₀).mpr (by linarith)
    linarith [show -2 * (c₁ * a₁ / a₀) * 2 + (c₁ * a₂ * a₁ / a₀ - 3) =
      c₁ * a₁ * (a₂ - 4) / a₀ - 3 by ring]
  · rw [contA1_def, contA0_def, show -(c₁ * a₂ / a₀) * 2 + c₁ / a₀ * (a₂ ^ 2 - 2 * a₁) =
      (c₁ / a₀) * (a₂ * (a₂ - 2) - 2 * a₁) by ring]
    exact mul_nonneg (div_nonneg hc₁.le ha₀.le) (by linarith)

end AlgebraicParameterRegimes

/-! ### Lyapunov Differential Inequality and Convergence Theorems -/

section LyapunovConvergence

section Helpers

private lemma integral_exp_sub_mul_iteratedDeriv_eq (t₀ a s ν : ℝ) (n : ℕ) {z : ℝ → ℝ}
    (hz : ContDiff ℝ n z) :
    (∫ t in a..s, Real.exp (ν * (t - t₀)) * iteratedDeriv n z t) =
      Real.exp (ν * (s - t₀)) *
          (∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDeriv j z s) +
        (-ν) ^ n * (∫ t in a..s, Real.exp (ν * (t - t₀)) * z t) -
        Real.exp (ν * (a - t₀)) *
          (∑ j ∈ Finset.range n, (-ν) ^ (n - 1 - j) * iteratedDeriv j z a) := by
  simpa only [iteratedDerivWithin_univ] using
    integral_exp_sub_mul_iteratedDerivWithin_eq uniqueDiffOn_univ (Set.subset_univ _) n
      hz.contDiffOn

private lemma contDiff_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n k : ℕ) {f : ℝ → E} (hf : ContDiff ℝ (n + k : ℕ) f) :
    ContDiff ℝ n (iteratedDeriv k f) := by
  simpa only [← iteratedDeriv_eq_iterate] using ContDiff.iterate_deriv' n k hf

private lemma intervalIntegral_add_of_cont {a b : ℝ} {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) : (∫ t in a..b, f t + g t) = (∫ t in a..b, f t) + ∫ t in a..b, g t :=
  intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

private lemma hasDerivAt_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {f : ℝ → E} (hf : ContDiff ℝ (k + 1 : ℕ) f) (t : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv k (by norm_cast; omega)) t).hasDerivAt

private lemma iteratedDeriv_one_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : ℝ → E) : iteratedDeriv 1 (iteratedDeriv k f) = iteratedDeriv (k + 1) f := by
  rw [iteratedDeriv_one, iteratedDeriv_succ]

private lemma norm_sq_iteratedDeriv_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : ℝ → H} (hf : ContDiff ℝ 1 f) (t : ℝ) :
    iteratedDeriv 1 (fun s ↦ ‖f s‖ ^ 2) t = 2 * ⟪iteratedDeriv 1 f t, f t⟫_ℝ := by
  have h0 : HasDerivAt f (iteratedDeriv 1 f t) t := by
    simpa only [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv 0 hf t
  have hsq : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ ⟪f s, f s⟫_ℝ := by
    ext s; exact (real_inner_self_eq_norm_sq (f s)).symm
  have hd : HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * ⟪iteratedDeriv 1 f t, f t⟫_ℝ) t := by
    rw [hsq]; simpa only [real_inner_comm (f t) (iteratedDeriv 1 f t), two_mul] using h0.inner ℝ h0
  rw [iteratedDeriv_one, hd.deriv]

private lemma norm_sq_iteratedDeriv_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : ℝ → H} (hf : ContDiff ℝ 2 f) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ ‖f s‖ ^ 2) t =
      2 * ⟪iteratedDeriv 2 f t, f t⟫_ℝ + 2 * ‖iteratedDeriv 1 f t‖ ^ 2 := by
  have h0 : HasDerivAt f (iteratedDeriv 1 f t) t := by
    simpa only [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv 0 (hf.of_le (by decide)) t
  have h1 : HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f t) t :=
    hasDerivAt_iteratedDeriv 1 hf t
  have hEq : iteratedDeriv 1 (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ 2 * ⟪iteratedDeriv 1 f s, f s⟫_ℝ :=
    funext fun s ↦ norm_sq_iteratedDeriv_one (hf.of_le (by decide)) s
  have hd : HasDerivAt (fun s ↦ 2 * ⟪iteratedDeriv 1 f s, f s⟫_ℝ)
      (2 * ⟪iteratedDeriv 2 f t, f t⟫_ℝ + 2 * ‖iteratedDeriv 1 f t‖ ^ 2) t := by
    simpa only [real_inner_self_eq_norm_sq, mul_add, add_comm] using (h1.inner ℝ h0).const_mul 2
  rw [iteratedDeriv_succ, hEq, hd.deriv]

private lemma norm_sq_iteratedDeriv_three {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : ℝ → H} (hf : ContDiff ℝ 3 f) (t : ℝ) :
    iteratedDeriv 3 (fun s ↦ ‖f s‖ ^ 2) t =
      2 * ⟪iteratedDeriv 3 f t, f t⟫_ℝ + 6 * ⟪iteratedDeriv 2 f t, iteratedDeriv 1 f t⟫_ℝ := by
  have h0 : HasDerivAt f (iteratedDeriv 1 f t) t := by
    simpa only [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv 0 (hf.of_le (by decide)) t
  have h2 := hasDerivAt_iteratedDeriv 2 hf t
  have hEq : iteratedDeriv 2 (fun s ↦ ‖f s‖ ^ 2) =
      fun s ↦ 2 * ⟪iteratedDeriv 2 f s, f s⟫_ℝ + 2 * ‖iteratedDeriv 1 f s‖ ^ 2 :=
    funext fun s ↦ norm_sq_iteratedDeriv_two (hf.of_le (by decide)) s
  have hd_a := (h2.inner ℝ h0).const_mul 2
  have hf1 : ContDiff ℝ 2 (iteratedDeriv 1 f) := contDiff_iteratedDeriv 2 1 hf
  have hd_b : HasDerivAt (fun s ↦ 2 * ‖iteratedDeriv 1 f s‖ ^ 2)
      (2 * (2 * ⟪iteratedDeriv 2 f t, iteratedDeriv 1 f t⟫_ℝ)) t := by
    have hsq := ((hf1.norm_sq ℝ).differentiable (by decide) t).hasDerivAt
    rw [← iteratedDeriv_one, norm_sq_iteratedDeriv_one (hf1.of_le (by decide)) t,
      iteratedDeriv_one_iteratedDeriv] at hsq
    exact hsq.const_mul 2
  change iteratedDeriv 3 (fun s ↦ ‖f s‖ ^ 2) t = _
  rw [iteratedDeriv_succ, hEq, show (fun s ↦ 2 * ⟪iteratedDeriv 2 f s, f s⟫_ℝ +
    2 * ‖iteratedDeriv 1 f s‖ ^ 2) = (fun s ↦ 2 * ⟪iteratedDeriv 2 f s, f s⟫_ℝ) +
    fun s ↦ 2 * ‖iteratedDeriv 1 f s‖ ^ 2 from rfl, (hd_a.add hd_b).deriv]; ring

private lemma iteratedDeriv_sub_const_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c : E) {k : ℕ} (hk : 0 < k) :
    iteratedDeriv k (fun s ↦ f s - c) = iteratedDeriv k f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [iteratedDeriv_succ', iteratedDeriv_succ']; congr 1; ext s; exact deriv_sub_const c

private lemma norm_add_three_sq_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℝ → H) (hu : ContDiff ℝ 3 u) (a₁ a₂ t : ℝ) :
    let φ₁ : ℝ → ℝ := fun s ↦ ‖iteratedDeriv 1 u s‖ ^ 2
    let φ₂ : ℝ → ℝ := fun s ↦ ‖iteratedDeriv 2 u s‖ ^ 2
    let φ₃ : ℝ → ℝ := fun s ↦ ‖iteratedDeriv 3 u s‖ ^ 2
    ‖iteratedDeriv 3 u t + a₂ • iteratedDeriv 2 u t + a₁ • iteratedDeriv 1 u t‖ ^ 2 =
      a₁ * iteratedDeriv 2 φ₁ t + a₂ * a₁ * iteratedDeriv 1 φ₁ t + a₁ ^ 2 * φ₁ t +
        a₂ * iteratedDeriv 1 φ₂ t + (a₂ ^ 2 - 2 * a₁) * φ₂ t + φ₃ t := by
  intro φ₁ φ₂ φ₃
  have hu1 : ContDiff ℝ 2 (iteratedDeriv 1 u) := contDiff_iteratedDeriv 2 1 hu
  have hu2 : ContDiff ℝ 1 (iteratedDeriv 2 u) := contDiff_iteratedDeriv 1 2 hu
  have hφ1_1 : iteratedDeriv 1 φ₁ t = 2 * ⟪iteratedDeriv 2 u t, iteratedDeriv 1 u t⟫_ℝ := by
    simpa only [iteratedDeriv_one_iteratedDeriv] using
      norm_sq_iteratedDeriv_one (hu1.of_le (by decide)) t
  have hφ1_2 : iteratedDeriv 2 φ₁ t =
      2 * ⟪iteratedDeriv 3 u t, iteratedDeriv 1 u t⟫_ℝ + 2 * ‖iteratedDeriv 2 u t‖ ^ 2 := by
    have h12 : iteratedDeriv 2 (iteratedDeriv 1 u) t = iteratedDeriv 3 u t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one_iteratedDeriv, ← iteratedDeriv_succ]
    simpa only [iteratedDeriv_one_iteratedDeriv, h12] using norm_sq_iteratedDeriv_two hu1 t
  have hφ2_1 : iteratedDeriv 1 φ₂ t = 2 * ⟪iteratedDeriv 3 u t, iteratedDeriv 2 u t⟫_ℝ := by
    simpa only [iteratedDeriv_one_iteratedDeriv] using norm_sq_iteratedDeriv_one hu2 t
  have hci :
      ⟪iteratedDeriv 1 u t, iteratedDeriv 2 u t⟫_ℝ = ⟪iteratedDeriv 2 u t, iteratedDeriv 1 u t⟫_ℝ ∧
      ⟪iteratedDeriv 1 u t, iteratedDeriv 3 u t⟫_ℝ = ⟪iteratedDeriv 3 u t, iteratedDeriv 1 u t⟫_ℝ ∧
      ⟪iteratedDeriv 2 u t, iteratedDeriv 3 u t⟫_ℝ = ⟪iteratedDeriv 3 u t, iteratedDeriv 2 u t⟫_ℝ :=
    ⟨real_inner_comm _ _, real_inner_comm _ _, real_inner_comm _ _⟩
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
  rw [hci.1, hci.2.1, hci.2.2]
  simp only [φ₁, φ₂, φ₃, hφ1_1, hφ1_2, hφ2_1]; ring

private lemma exp_decay_of_poly_exp {r₁ r₂ r₃ ρ D : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₃ : 0 < r₃) (hρ : 0 < ρ) (hD : 0 ≤ D) {w_norm : ℝ → ℝ}
    {t₀ : ℝ} (hbd : ∀ t, t₀ ≤ t →
      w_norm t ^ 2 ≤ (r₁ * (t - t₀) ^ 2 + r₂ * (t - t₀) + r₃) * D ^ 2 * Real.exp (-ρ * (t - t₀))) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t → w_norm t ≤ μ * D * Real.exp (-θ * (t - t₀)) := by
  set α := ρ / 2; set M := 4 * r₁ / α ^ 2 + r₂ / α + r₃
  have hα : 0 < α := by positivity
  have hM : 0 < M := by positivity
  refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hM, ρ / 4, by positivity, fun t ht ↦ ?_⟩
  set τ := t - t₀
  have hτ : 0 ≤ τ := sub_nonneg.mpr ht
  have hexp_ge : 1 + α * τ + (α ^ 2 / 4) * τ ^ 2 ≤ Real.exp (α * τ) := by
    have hsq := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (α / 2 * τ)) 2
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (α / 2 * τ) = α * τ by norm_num; ring] at hsq
    linarith
  have hτ1 : τ ≤ Real.exp (α * τ) / α := by rw [le_div_iff₀ hα]; nlinarith [sq_nonneg τ]
  have hτ2 : τ ^ 2 ≤ 4 * Real.exp (α * τ) / α ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hα)]; nlinarith
  have hexp1 : 1 ≤ Real.exp (α * τ) := by
    linarith [Real.add_one_le_exp (α * τ), mul_nonneg hα.le hτ]
  have hpoly : r₁ * τ ^ 2 + r₂ * τ + r₃ ≤ M * Real.exp (α * τ) := by
    have h1 := mul_le_mul_of_nonneg_left hτ2 hr₁.le
    have h2 := mul_le_mul_of_nonneg_left hτ1 hr₂.le
    have h3 : r₃ ≤ r₃ * Real.exp (α * τ) := le_mul_of_one_le_right hr₃.le hexp1
    have h4 : r₁ * (4 * Real.exp (α * τ) / α ^ 2) + r₂ * (Real.exp (α * τ) / α) +
        r₃ * Real.exp (α * τ) = M * Real.exp (α * τ) := by dsimp only [M]; ring
    linarith
  have hexp_split : Real.exp (α * τ) * Real.exp (-ρ * τ) = Real.exp (-2 * (ρ / 4 * τ)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [α]; ring
  have hsq_le : w_norm t ^ 2 ≤ (Real.sqrt M * D * Real.exp (-(ρ / 4) * τ)) ^ 2 :=
    (hbd t ht).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly (sq_nonneg D))
      (Real.exp_pos _).le).trans_eq <| by
        rw [mul_assoc (M * Real.exp (α * τ)), mul_comm (D ^ 2), ← mul_assoc,
          mul_assoc M (Real.exp (α * τ)), hexp_split, mul_pow, mul_pow, ← Real.exp_nat_mul,
          Real.sq_sqrt hM.le, show ((2 : ℕ) : ℝ) * (-(ρ / 4) * τ) = -2 * (ρ / 4 * τ) by ring]
        ring
  exact le_of_pow_le_pow_left₀ (by decide)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hD) (Real.exp_pos _).le) hsq_le

private lemma exp_shift_to_neg_mul {D t₀ : ℝ} {w_norm : ℝ → ℝ}
    (h : ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t → w_norm t ≤ μ * D * Real.exp (-θ * (t - t₀))) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t → w_norm t ≤ μ * D * Real.exp (-θ * t) := by
  obtain ⟨μ, hμ, θ, hθ, hbd⟩ := h
  refine ⟨μ * Real.exp (θ * t₀), mul_pos hμ (Real.exp_pos _), θ, hθ, fun t ht ↦ ?_⟩
  have hexp : Real.exp (θ * t₀) * Real.exp (-θ * t) = Real.exp (-θ * (t - t₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  exact (hbd t ht).trans_eq (by rw [← hexp]; ring)

end Helpers

section GimviAssumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Set H} {F g : H → H} {h : H → EReal}
  (hφ : TauCeti.IsProper (constrainedCost Ω h))
  (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
  (hlsc : LowerSemicontinuous (constrainedCost Ω h))
  {lam η ζ β γ : ℝ} (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
  (hF_mon : IsStronglyMonotoneOperator lam F)
  (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖)
  (hcoupl : IsStronglyCoupledMonotone ζ F g)
  (hγ : 0 < γ) (hc : 0 < gimviC lam η ζ β γ) {wStar : H} (hwStar : IsGimviSol Ω F g h wStar)
include hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc hwStar

private lemma lyapunov_differential_ineq {a₀ a₁ a₂ : ℝ} (ha₀ : 0 < a₀) (t₀ : ℝ) (v₀ v₁ v₂ : H)
    {t : ℝ} (ht : t₀ ≤ t) :
    let c := gimviC lam η ζ β γ
    let c₁ := gimviC1 lam η ζ β γ
    let u := strongGlobalTrajectory Ω F g h hφ hconv hlsc hF_lip hg_lip hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
    let φ : ℝ → ℝ := fun s ↦ ‖u s - wStar‖ ^ 2
    let φ₁ : ℝ → ℝ := fun s ↦ ‖iteratedDeriv 1 u s‖ ^ 2
    let φ₂ : ℝ → ℝ := fun s ↦ ‖iteratedDeriv 2 u s‖ ^ 2
    iteratedDeriv 3 φ t + a₂ * iteratedDeriv 2 φ t + a₁ * iteratedDeriv 1 φ t +
        a₀ * c₁ * c ^ 2 * φ t + contC2 c₁ a₀ a₁ * iteratedDeriv 2 φ₁ t +
        contC1 c₁ a₀ a₁ a₂ * iteratedDeriv 1 φ₁ t + contC0 c₁ a₀ a₁ a₂ * φ₁ t +
        contA1 c₁ a₀ a₂ * iteratedDeriv 1 φ₂ t + contA0 c₁ a₀ a₁ a₂ * φ₂ t ≤ 0 := by
  intro c c₁ u φ φ₁ φ₂
  have hu : ContDiff ℝ 3 u := contDiff_three_strongGlobalTrajectory hφ hconv hlsc hF_lip hg_lip hγ
    a₀ a₁ a₂ t₀ v₀ v₁ v₂
  have hu1 : ContDiff ℝ 2 (iteratedDeriv 1 u) := contDiff_iteratedDeriv 2 1 hu
  have hu_diff : ContDiff ℝ 3 (fun s ↦ u s - wStar) := hu.sub contDiff_const
  have hsub : ∀ k, 0 < k → iteratedDeriv k (fun s ↦ u s - wStar) t = iteratedDeriv k u t :=
    fun k hk ↦ by rw [iteratedDeriv_sub_const_of_pos u wStar hk]
  have hφ_1 : iteratedDeriv 1 φ t = 2 * ⟪iteratedDeriv 1 u t, u t - wStar⟫_ℝ := by
    simpa only [hsub 1 (by decide)] using norm_sq_iteratedDeriv_one (hu_diff.of_le (by decide)) t
  have hφ_2 : iteratedDeriv 2 φ t = 2 * ⟪iteratedDeriv 2 u t, u t - wStar⟫_ℝ + 2 * φ₁ t := by
    simpa only [hsub 2 (by decide), hsub 1 (by decide)] using
      norm_sq_iteratedDeriv_two (hu_diff.of_le (by decide)) t
  have hφ_3 : iteratedDeriv 3 φ t =
      2 * ⟪iteratedDeriv 3 u t, u t - wStar⟫_ℝ + 3 * iteratedDeriv 1 φ₁ t := by
    have hφ1_1 : iteratedDeriv 1 φ₁ t = 2 * ⟪iteratedDeriv 2 u t, iteratedDeriv 1 u t⟫_ℝ := by
      simpa only [iteratedDeriv_one_iteratedDeriv] using
        norm_sq_iteratedDeriv_one (hu1.of_le (by decide)) t
    rw [norm_sq_iteratedDeriv_three hu_diff t, hsub 3 (by decide), hsub 2 (by decide),
      hsub 1 (by decide), hφ1_1]; ring
  have hw_traj := isStrongGlobalSolution_strongGlobalTrajectory hφ hconv hlsc hF_lip hg_lip hγ
    a₀ a₁ a₂ t₀ v₀ v₁ v₂
  have hboot := hw_traj.bootstrap hφ hconv hlsc hF_lip hg_lip hγ
  have hdw : ∀ {j}, j ≤ 3 → iteratedDerivWithin j u (Set.Ici t₀) t = iteratedDeriv j u t :=
    fun hj ↦ by simpa only [hboot.1 ht] using hboot.2.2.1 _ hj ht
  have hode : iteratedDeriv 3 u t + a₂ • iteratedDeriv 2 u t + a₁ • iteratedDeriv 1 u t =
      -a₀ • gimviResidual Ω F g h γ (u t) := by
    rw [← hdw (by decide : 3 ≤ 3), ← hdw (by decide : 2 ≤ 3), ← hdw (by decide : 1 ≤ 3)]
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_left (hboot.2.2.2.1 t (Set.mem_Ici.mpr ht))
  have hcomb : iteratedDeriv 3 φ t + a₂ * iteratedDeriv 2 φ t + a₁ * iteratedDeriv 1 φ t =
      -2 * a₀ * ⟪u t - wStar, gimviResidual Ω F g h γ (u t)⟫_ℝ +
        2 * a₂ * φ₁ t + 3 * iteratedDeriv 1 φ₁ t := by
    have hlin : 2 * ⟪iteratedDeriv 3 u t + a₂ • iteratedDeriv 2 u t + a₁ • iteratedDeriv 1 u t,
        u t - wStar⟫_ℝ = -2 * a₀ * ⟪u t - wStar, gimviResidual Ω F g h γ (u t)⟫_ℝ := by
      rw [hode, neg_smul, inner_neg_left, inner_smul_left, real_inner_comm]
      simp only [starRingEnd_apply, star_trivial]; ring
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial] at hlin
    rw [hφ_3, hφ_2, hφ_1]; linarith
  have hest := gimviResidual_estimates hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc hwStar (u t)
  have hc1_nn : 0 ≤ c₁ := div_nonneg hc.le (sq_nonneg _)
  have hc_sq : c ^ 2 * φ t ≤ ‖gimviResidual Ω F g h γ (u t)‖ ^ 2 := by
    have hle := hest.2.1
    nlinarith [mul_nonneg hc.le (norm_nonneg (u t - wStar)),
      norm_nonneg (gimviResidual Ω F g h γ (u t))]
  have hres_sq : ‖gimviResidual Ω F g h γ (u t)‖ ^ 2 = (1 / a₀ ^ 2) *
      ‖iteratedDeriv 3 u t + a₂ • iteratedDeriv 2 u t + a₁ • iteratedDeriv 1 u t‖ ^ 2 := by
    have hres_eq : gimviResidual Ω F g h γ (u t) = (-(1 / a₀)) •
        (iteratedDeriv 3 u t + a₂ • iteratedDeriv 2 u t + a₁ • iteratedDeriv 1 u t) := by
      rw [hode, smul_smul]; field_simp [ha₀.ne']; simp only [one_smul]
    rw [hres_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hbd_inner : -2 * a₀ * ⟪u t - wStar, gimviResidual Ω F g h γ (u t)⟫_ℝ ≤
      -a₀ * c₁ * c ^ 2 * φ t - (c₁ / a₀) *
        ‖iteratedDeriv 3 u t + a₂ • iteratedDeriv 2 u t + a₁ • iteratedDeriv 1 u t‖ ^ 2 := by
    have h1' : -2 * a₀ * ⟪u t - wStar, gimviResidual Ω F g h γ (u t)⟫_ℝ ≤
        -2 * a₀ * (c₁ * ‖gimviResidual Ω F g h γ (u t)‖ ^ 2) := by nlinarith [hest.1]
    have h2' := mul_le_mul_of_nonneg_left hc_sq (mul_nonneg ha₀.le hc1_nn)
    have h3' : a₀ * c₁ * ‖gimviResidual Ω F g h γ (u t)‖ ^ 2 = (c₁ / a₀) *
        ‖iteratedDeriv 3 u t + a₂ • iteratedDeriv 2 u t + a₁ • iteratedDeriv 1 u t‖ ^ 2 := by
      rw [hres_sq]; field_simp [ha₀.ne']
    linarith
  have hid := norm_add_three_sq_identity u hu a₁ a₂ t
  have hφ3_nn : 0 ≤ (c₁ / a₀) * ‖iteratedDeriv 3 u t‖ ^ 2 :=
    mul_nonneg (div_nonneg hc1_nn ha₀.le) (sq_nonneg _)
  rw [hcomb]; rw [hid] at hbd_inner
  rw [contC2_def, contC1_def, contC0_def, contA1_def, contA0_def]
  have hr : (c₁ / a₀) * (a₁ * iteratedDeriv 2 φ₁ t + a₂ * a₁ * iteratedDeriv 1 φ₁ t +
      a₁ ^ 2 * φ₁ t + a₂ * iteratedDeriv 1 φ₂ t + (a₂ ^ 2 - 2 * a₁) * φ₂ t +
      ‖iteratedDeriv 3 u t‖ ^ 2) = (c₁ * a₁ / a₀) * iteratedDeriv 2 φ₁ t +
      (c₁ * a₂ * a₁ / a₀) * iteratedDeriv 1 φ₁ t + (c₁ * a₁ ^ 2 / a₀) * φ₁ t +
      (c₁ * a₂ / a₀) * iteratedDeriv 1 φ₂ t + (c₁ / a₀ * (a₂ ^ 2 - 2 * a₁)) * φ₂ t +
      (c₁ / a₀) * ‖iteratedDeriv 3 u t‖ ^ 2 := by ring
  linarith

private lemma first_integral_lyapunov_ineq {a₀ a₁ a₂ ε : ℝ} (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (h38 : 0 ≤ -ε ^ 3 + a₂ * ε ^ 2 - a₁ * ε + gimviC1 lam η ζ β γ * (gimviC lam η ζ β γ) ^ 2 * a₀)
    (h39 : 0 ≤ contC2 (gimviC1 lam η ζ β γ) a₀ a₁ * ε ^ 2 -
      contC1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ * ε + contC0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
    (h312 : 0 ≤ -contA1 (gimviC1 lam η ζ β γ) a₀ a₂ * ε + contA0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
    (t₀ : ℝ) (v₀ v₁ v₂ : H) {s : ℝ} (hs : t₀ ≤ s) :
    let c₁ := gimviC1 lam η ζ β γ
    let u := strongGlobalTrajectory Ω F g h hφ hconv hlsc hF_lip hg_lip hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
    let φ : ℝ → ℝ := fun r ↦ ‖u r - wStar‖ ^ 2
    let φ₁ : ℝ → ℝ := fun r ↦ ‖iteratedDeriv 1 u r‖ ^ 2
    let φ₂ : ℝ → ℝ := fun r ↦ ‖iteratedDeriv 2 u r‖ ^ 2
    let R₁ := (ε ^ 2 - a₂ * ε + a₁) * φ t₀ + (a₂ - ε) * iteratedDeriv 1 φ t₀ +
      iteratedDeriv 2 φ t₀ + (-contC2 c₁ a₀ a₁ * ε + contC1 c₁ a₀ a₁ a₂) * φ₁ t₀ +
      contC2 c₁ a₀ a₁ * iteratedDeriv 1 φ₁ t₀ + contA1 c₁ a₀ a₂ * φ₂ t₀
    Real.exp (ε * (s - t₀)) *
        ((ε ^ 2 - a₂ * ε + a₁) * φ s + (a₂ - ε) * iteratedDeriv 1 φ s + iteratedDeriv 2 φ s +
          (-contC2 c₁ a₀ a₁ * ε + contC1 c₁ a₀ a₁ a₂) * φ₁ s +
          contC2 c₁ a₀ a₁ * iteratedDeriv 1 φ₁ s) ≤ R₁ := by
  intro c₁ u φ φ₁ φ₂ R₁
  set c := gimviC lam η ζ β γ
  set C₂ := contC2 c₁ a₀ a₁; set C₁ := contC1 c₁ a₀ a₁ a₂; set C₀ := contC0 c₁ a₀ a₁ a₂
  set A₁ := contA1 c₁ a₀ a₂; set A₀ := contA0 c₁ a₀ a₁ a₂
  have hu := contDiff_three_strongGlobalTrajectory hφ hconv hlsc hF_lip hg_lip hγ a₀ a₁ a₂ t₀
    v₀ v₁ v₂
  have hφ_cd : ContDiff ℝ 3 φ := (hu.sub contDiff_const).norm_sq ℝ
  have hφ1_cd : ContDiff ℝ 2 φ₁ := (contDiff_iteratedDeriv 2 1 hu).norm_sq ℝ
  have hφ2_cd : ContDiff ℝ 1 φ₂ := (contDiff_iteratedDeriv 1 2 hu).norm_sq ℝ
  have : Continuous φ := hφ_cd.continuous; have : Continuous φ₁ := hφ1_cd.continuous
  have : Continuous (iteratedDeriv 1 φ) := hφ_cd.continuous_iteratedDeriv 1 (by decide)
  have : Continuous (iteratedDeriv 2 φ) := hφ_cd.continuous_iteratedDeriv 2 (by decide)
  have : Continuous (iteratedDeriv 3 φ) := hφ_cd.continuous_iteratedDeriv 3 (by decide)
  have : Continuous (iteratedDeriv 1 φ₁) := hφ1_cd.continuous_iteratedDeriv 1 (by decide)
  have : Continuous (iteratedDeriv 2 φ₁) := hφ1_cd.continuous_iteratedDeriv 2 (by decide)
  have : Continuous φ₂ := hφ2_cd.continuous
  have : Continuous (iteratedDeriv 1 φ₂) := hφ2_cd.continuous_iteratedDeriv 1 (by decide)
  let integr : ℝ → ℝ := fun t ↦ Real.exp (ε * (t - t₀)) *
    (iteratedDeriv 3 φ t + a₂ * iteratedDeriv 2 φ t + a₁ * iteratedDeriv 1 φ t +
      a₀ * c₁ * c ^ 2 * φ t + C₂ * iteratedDeriv 2 φ₁ t + C₁ * iteratedDeriv 1 φ₁ t +
      C₀ * φ₁ t + A₁ * iteratedDeriv 1 φ₂ t + A₀ * φ₂ t)
  have hint_nonpos : (∫ t in t₀..s, integr t) ≤ 0 :=
    (intervalIntegral.integral_mono_on hs
      ((by dsimp only [integr]; fun_prop : Continuous integr).intervalIntegrable t₀ s)
      intervalIntegrable_const fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (lyapunov_differential_ineq hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc hwStar
          ha₀ t₀ v₀ v₁ v₂ ht.1)).trans_eq intervalIntegral.integral_zero
  have ibp_φ3 := integral_exp_sub_mul_iteratedDeriv_eq t₀ t₀ s ε 3 hφ_cd
  have ibp_φ2 := integral_exp_sub_mul_iteratedDeriv_eq t₀ t₀ s ε 2 (hφ_cd.of_le (by decide))
  have ibp_φ1 := integral_exp_sub_mul_iteratedDeriv_eq t₀ t₀ s ε 1 (hφ_cd.of_le (by decide))
  have ibp_12 := integral_exp_sub_mul_iteratedDeriv_eq t₀ t₀ s ε 2 hφ1_cd
  have ibp_11 := integral_exp_sub_mul_iteratedDeriv_eq t₀ t₀ s ε 1 (hφ1_cd.of_le (by decide))
  have ibp_21 := integral_exp_sub_mul_iteratedDeriv_eq t₀ t₀ s ε 1 hφ2_cd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, pow_zero, one_mul, iteratedDeriv_zero, sub_self, mul_zero, Real.exp_zero]
    at ibp_φ3 ibp_φ2 ibp_φ1 ibp_12 ibp_11 ibp_21
  have iexp_nn : ∀ {p : ℝ → ℝ}, (∀ t, 0 ≤ p t) → 0 ≤ ∫ t in t₀..s, Real.exp (ε * (t - t₀)) * p t :=
    fun hp ↦ intervalIntegral.integral_nonneg hs fun t _ ↦ mul_nonneg (Real.exp_pos _).le (hp t)
  have hc1_nn : 0 ≤ c₁ := div_nonneg hc.le (sq_nonneg _)
  have hmid : (∫ t in t₀..s, integr t) = Real.exp (ε * (s - t₀)) *
      ((ε ^ 2 - a₂ * ε + a₁) * φ s + (a₂ - ε) * iteratedDeriv 1 φ s + iteratedDeriv 2 φ s +
        (-C₂ * ε + C₁) * φ₁ s + C₂ * iteratedDeriv 1 φ₁ s) + A₁ * Real.exp (ε * (s - t₀)) * φ₂ s +
      (-ε ^ 3 + a₂ * ε ^ 2 - a₁ * ε + a₀ * c₁ * c ^ 2) *
        (∫ t in t₀..s, Real.exp (ε * (t - t₀)) * φ t) +
      (C₂ * ε ^ 2 - C₁ * ε + C₀) * (∫ t in t₀..s, Real.exp (ε * (t - t₀)) * φ₁ t) +
      (-A₁ * ε + A₀) * (∫ t in t₀..s, Real.exp (ε * (t - t₀)) * φ₂ t) - R₁ := by
    rw [show integr = fun t ↦ (((((((Real.exp (ε * (t - t₀)) * iteratedDeriv 3 φ t +
        a₂ * (Real.exp (ε * (t - t₀)) * iteratedDeriv 2 φ t)) +
        a₁ * (Real.exp (ε * (t - t₀)) * iteratedDeriv 1 φ t)) +
        (a₀ * c₁ * c ^ 2) * (Real.exp (ε * (t - t₀)) * φ t)) +
        C₂ * (Real.exp (ε * (t - t₀)) * iteratedDeriv 2 φ₁ t)) +
        C₁ * (Real.exp (ε * (t - t₀)) * iteratedDeriv 1 φ₁ t)) +
        C₀ * (Real.exp (ε * (t - t₀)) * φ₁ t)) +
        A₁ * (Real.exp (ε * (t - t₀)) * iteratedDeriv 1 φ₂ t)) +
        A₀ * (Real.exp (ε * (t - t₀)) * φ₂ t) by ext t; dsimp only [integr]; ring]
    repeat rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop)]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [ibp_φ3, ibp_φ2, ibp_φ1, ibp_12, ibp_11, ibp_21]; simp only [R₁, C₂, C₁, A₁]; ring
  have hA1_nn : 0 ≤ A₁ * Real.exp (ε * (s - t₀)) * φ₂ s := mul_nonneg
    (mul_nonneg (div_nonneg (mul_nonneg hc1_nn ha₂.le) ha₀.le) (Real.exp_pos _).le) (sq_nonneg _)
  linarith [hA1_nn, mul_nonneg (by linarith : 0 ≤ -ε ^ 3 + a₂ * ε ^ 2 - a₁ * ε + a₀ * c₁ * c ^ 2)
      (iexp_nn (p := φ) fun _ ↦ sq_nonneg _),
    mul_nonneg h39 (iexp_nn (p := φ₁) fun _ ↦ sq_nonneg _),
    mul_nonneg h312 (iexp_nn (p := φ₂) fun _ ↦ sq_nonneg _)]

private lemma second_integral_lyapunov_ineq {a₀ a₁ a₂ ε : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂)
    (h38 : 0 ≤ -ε ^ 3 + a₂ * ε ^ 2 - a₁ * ε + gimviC1 lam η ζ β γ * (gimviC lam η ζ β γ) ^ 2 * a₀)
    (h39 : 0 ≤ contC2 (gimviC1 lam η ζ β γ) a₀ a₁ * ε ^ 2 -
      contC1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ * ε + contC0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
    (h310 : 0 ≤ 3 * ε ^ 2 - 2 * a₂ * ε + a₁)
    (h311 : 0 ≤ -2 * contC2 (gimviC1 lam η ζ β γ) a₀ a₁ * ε + contC1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
    (h312 : 0 ≤ -contA1 (gimviC1 lam η ζ β γ) a₀ a₂ * ε + contA0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
    (t₀ : ℝ) (v₀ v₁ v₂ : H) {r : ℝ} (hr : t₀ ≤ r) :
    let c₁ := gimviC1 lam η ζ β γ
    let u := strongGlobalTrajectory Ω F g h hφ hconv hlsc hF_lip hg_lip hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
    let φ : ℝ → ℝ := fun s ↦ ‖u s - wStar‖ ^ 2
    let φ₁ : ℝ → ℝ := fun s ↦ ‖iteratedDeriv 1 u s‖ ^ 2
    let φ₂ : ℝ → ℝ := fun s ↦ ‖iteratedDeriv 2 u s‖ ^ 2
    let R₁ := (ε ^ 2 - a₂ * ε + a₁) * φ t₀ + (a₂ - ε) * iteratedDeriv 1 φ t₀ +
      iteratedDeriv 2 φ t₀ + (-contC2 c₁ a₀ a₁ * ε + contC1 c₁ a₀ a₁ a₂) * φ₁ t₀ +
      contC2 c₁ a₀ a₁ * iteratedDeriv 1 φ₁ t₀ + contA1 c₁ a₀ a₂ * φ₂ t₀
    let R₂ := (a₂ - 2 * ε) * φ t₀ + iteratedDeriv 1 φ t₀ + contC2 c₁ a₀ a₁ * φ₁ t₀
    Real.exp (ε * (r - t₀)) * iteratedDeriv 1 φ r +
        (a₂ - 2 * ε) * Real.exp (ε * (r - t₀)) * φ r ≤ R₁ * (r - t₀) + R₂ := by
  intro c₁ u φ φ₁ φ₂ R₁ R₂
  set C₂ := contC2 c₁ a₀ a₁; set C₁ := contC1 c₁ a₀ a₁ a₂
  have hu := contDiff_three_strongGlobalTrajectory hφ hconv hlsc hF_lip hg_lip hγ a₀ a₁ a₂ t₀
    v₀ v₁ v₂
  have hφ_cd : ContDiff ℝ 3 φ := (hu.sub contDiff_const).norm_sq ℝ
  have hφ1_cd : ContDiff ℝ 2 φ₁ := (contDiff_iteratedDeriv 2 1 hu).norm_sq ℝ
  have : Continuous φ := hφ_cd.continuous; have : Continuous φ₁ := hφ1_cd.continuous
  have : Continuous (iteratedDeriv 1 φ) := hφ_cd.continuous_iteratedDeriv 1 (by decide)
  have : Continuous (iteratedDeriv 2 φ) := hφ_cd.continuous_iteratedDeriv 2 (by decide)
  have : Continuous (iteratedDeriv 1 φ₁) := hφ1_cd.continuous_iteratedDeriv 1 (by decide)
  let integr : ℝ → ℝ := fun s ↦ Real.exp (ε * (s - t₀)) *
    ((ε ^ 2 - a₂ * ε + a₁) * φ s + (a₂ - ε) * iteratedDeriv 1 φ s + iteratedDeriv 2 φ s +
      (-C₂ * ε + C₁) * φ₁ s + C₂ * iteratedDeriv 1 φ₁ s)
  have hint_le : (∫ s in t₀..r, integr s) ≤ R₁ * (r - t₀) :=
    (intervalIntegral.integral_mono_on hr
      ((by dsimp only [integr]; fun_prop : Continuous integr).intervalIntegrable t₀ r)
      intervalIntegrable_const fun s hs ↦ first_integral_lyapunov_ineq hφ hconv hlsc hF_lip
        hF_mon hg_lip hcoupl hγ hc hwStar ha₀ ha₂ h38 h39 h312 t₀ v₀ v₁ v₂ hs.1).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have ibp_φ2 := integral_exp_sub_mul_iteratedDeriv_eq t₀ t₀ r ε 2 (hφ_cd.of_le (by decide))
  have ibp_φ1 := integral_exp_sub_mul_iteratedDeriv_eq t₀ t₀ r ε 1 (hφ_cd.of_le (by decide))
  have ibp_11 := integral_exp_sub_mul_iteratedDeriv_eq t₀ t₀ r ε 1 (hφ1_cd.of_le (by decide))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, pow_zero, one_mul, iteratedDeriv_zero, sub_self, mul_zero, Real.exp_zero]
    at ibp_φ2 ibp_φ1 ibp_11
  have iexp_nn : ∀ {p : ℝ → ℝ}, (∀ s, 0 ≤ p s) → 0 ≤ ∫ s in t₀..r, Real.exp (ε * (s - t₀)) * p s :=
    fun hp ↦ intervalIntegral.integral_nonneg hr fun s _ ↦ mul_nonneg (Real.exp_pos _).le (hp s)
  have hc1_nn : 0 ≤ c₁ := div_nonneg hc.le (sq_nonneg _)
  have hmid : (∫ s in t₀..r, integr s) =
      Real.exp (ε * (r - t₀)) * iteratedDeriv 1 φ r + (a₂ - 2 * ε) * Real.exp (ε * (r - t₀)) * φ r +
      (3 * ε ^ 2 - 2 * a₂ * ε + a₁) * (∫ s in t₀..r, Real.exp (ε * (s - t₀)) * φ s) +
      C₂ * Real.exp (ε * (r - t₀)) * φ₁ r +
      (-2 * C₂ * ε + C₁) * (∫ s in t₀..r, Real.exp (ε * (s - t₀)) * φ₁ s) - R₂ := by
    rw [show integr = fun s ↦ (((ε ^ 2 - a₂ * ε + a₁) * (Real.exp (ε * (s - t₀)) * φ s) +
        (a₂ - ε) * (Real.exp (ε * (s - t₀)) * iteratedDeriv 1 φ s)) +
        Real.exp (ε * (s - t₀)) * iteratedDeriv 2 φ s) +
        ((-C₂ * ε + C₁) * (Real.exp (ε * (s - t₀)) * φ₁ s) +
        C₂ * (Real.exp (ε * (s - t₀)) * iteratedDeriv 1 φ₁ s)) by ext s; dsimp only [integr]; ring]
    repeat rw [intervalIntegral_add_of_cont (by fun_prop) (by fun_prop)]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [ibp_φ2, ibp_φ1, ibp_11]; simp only [R₂, C₂]; ring
  have hC2_nn : 0 ≤ C₂ * Real.exp (ε * (r - t₀)) * φ₁ r := mul_nonneg
    (mul_nonneg (div_nonneg (mul_nonneg hc1_nn ha₁.le) ha₀.le) (Real.exp_pos _).le) (sq_nonneg _)
  linarith [hC2_nn, mul_nonneg h310 (iexp_nn (p := φ) fun _ ↦ sq_nonneg _),
    mul_nonneg h311 (iexp_nn (p := φ₁) fun _ ↦ sq_nonneg _)]

section GeneralCoeff

variable {a₀ a₁ a₂ ε : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hε : 0 < ε)
  (h38 : 0 ≤ -ε ^ 3 + a₂ * ε ^ 2 - a₁ * ε + gimviC1 lam η ζ β γ * (gimviC lam η ζ β γ) ^ 2 * a₀)
  (h39 : 0 ≤ contC2 (gimviC1 lam η ζ β γ) a₀ a₁ * ε ^ 2 -
    contC1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂ * ε + contC0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
  (h310 : 0 ≤ 3 * ε ^ 2 - 2 * a₂ * ε + a₁)
  (h311 : 0 ≤ -2 * contC2 (gimviC1 lam η ζ β γ) a₀ a₁ * ε + contC1 (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
  (h312 : 0 ≤ -contA1 (gimviC1 lam η ζ β γ) a₀ a₂ * ε + contA0 (gimviC1 lam η ζ β γ) a₀ a₁ a₂)
include ha₀ ha₁ ha₂ h38 h39 h310 h311 h312

section GeneralLyapunov

variable (h313 : 2 * ε < a₂)
include h313

/-- Unified polynomial-exponential Lyapunov bound for strong global solutions of the third-order
GIMVI dynamical system with exponential rate `min ε (a₂ - 2 * ε)`. -/
theorem norm_sub_sq_le_poly_exp {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ r₁ > 0, ∃ r₂ > 0, ∃ r₃ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ^ 2 ≤
        (r₁ * (t - t₀) ^ 2 + r₂ * (t - t₀) + r₃) * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) ^ 2 *
          Real.exp (-min ε (a₂ - 2 * ε) * (t - t₀)) := by
  set c₁ := gimviC1 lam η ζ β γ
  set u := strongGlobalTrajectory Ω F g h hφ hconv hlsc hF_lip hg_lip hγ a₀ a₁ a₂ t₀ v₀ v₁ v₂
  set φ : ℝ → ℝ := fun s ↦ ‖u s - wStar‖ ^ 2
  set φ₁ : ℝ → ℝ := fun s ↦ ‖iteratedDeriv 1 u s‖ ^ 2
  set φ₂ : ℝ → ℝ := fun s ↦ ‖iteratedDeriv 2 u s‖ ^ 2
  set R₁ := (ε ^ 2 - a₂ * ε + a₁) * φ t₀ + (a₂ - ε) * iteratedDeriv 1 φ t₀ +
    iteratedDeriv 2 φ t₀ + (-contC2 c₁ a₀ a₁ * ε + contC1 c₁ a₀ a₁ a₂) * φ₁ t₀ +
    contC2 c₁ a₀ a₁ * iteratedDeriv 1 φ₁ t₀ + contA1 c₁ a₀ a₂ * φ₂ t₀
  set R₂ := (a₂ - 2 * ε) * φ t₀ + iteratedDeriv 1 φ t₀ + contC2 c₁ a₀ a₁ * φ₁ t₀
  set M₁ := |ε ^ 2 - a₂ * ε + a₁| + 2 * |a₂ - ε| + 4 +
    |-contC2 c₁ a₀ a₁ * ε + contC1 c₁ a₀ a₁ a₂| + 2 * |contC2 c₁ a₀ a₁| + |contA1 c₁ a₀ a₂| + 1
  set M₂ := |a₂ - 2 * ε| + 2 + |contC2 c₁ a₀ a₁| + 1
  refine ⟨(1 / 2 : ℝ) * M₁, by positivity, M₂, by positivity, 1, one_pos, fun t ht ↦ ?_⟩
  have hu := contDiff_three_strongGlobalTrajectory hφ hconv hlsc hF_lip hg_lip hγ a₀ a₁ a₂ t₀
    v₀ v₁ v₂
  have hu1 : ContDiff ℝ 2 (iteratedDeriv 1 u) := contDiff_iteratedDeriv 2 1 hu
  have hu_diff : ContDiff ℝ 3 (fun s ↦ u s - wStar) := hu.sub contDiff_const
  have hφ_cd : ContDiff ℝ 3 φ := hu_diff.norm_sq ℝ
  have hw_traj := isStrongGlobalSolution_strongGlobalTrajectory hφ hconv hlsc hF_lip hg_lip hγ
    a₀ a₁ a₂ t₀ v₀ v₁ v₂
  have hboot := hw_traj.bootstrap hφ hconv hlsc hF_lip hg_lip hγ
  have hu0_val : u t₀ = v₀ := hw_traj.2.2.2.1
  have hu1_val : iteratedDeriv 1 u t₀ = v₁ := by
    dsimp only [u]; rw [← hboot.2.2.1 1 (by decide) (Set.mem_Ici.mpr le_rfl)]
    exact hw_traj.2.2.2.2.1
  have hu2_val : iteratedDeriv 2 u t₀ = v₂ := by
    dsimp only [u]; rw [← hboot.2.2.1 2 (by decide) (Set.mem_Ici.mpr le_rfl)]
    exact hw_traj.2.2.2.2.2
  set D := ‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖
  have hD0 : ‖v₀ - wStar‖ ≤ D := by linarith [norm_nonneg v₁, norm_nonneg v₂]
  have hD1 : ‖v₁‖ ≤ D := by linarith [norm_nonneg (v₀ - wStar), norm_nonneg v₂]
  have hD2 : ‖v₂‖ ≤ D := by linarith [norm_nonneg (v₀ - wStar), norm_nonneg v₁]
  have hD_nn : 0 ≤ D := by positivity
  have hφ_t0 : φ t₀ ≤ D ^ 2 := by
    simpa only [φ, hu0_val] using pow_le_pow_left₀ (norm_nonneg _) hD0 2
  have hφ1_t0 : φ₁ t₀ ≤ D ^ 2 := by
    simpa only [φ₁, hu1_val] using pow_le_pow_left₀ (norm_nonneg _) hD1 2
  have hφ2_t0 : φ₂ t₀ ≤ D ^ 2 := by
    simpa only [φ₂, hu2_val] using pow_le_pow_left₀ (norm_nonneg _) hD2 2
  have hin_bd : ∀ x y : H, ‖x‖ ≤ D → ‖y‖ ≤ D → |2 * ⟪x, y⟫_ℝ| ≤ 2 * D ^ 2 := fun x y hx hy ↦ by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm x y).trans
      ((mul_le_mul hx hy (norm_nonneg _) hD_nn).trans_eq (sq D).symm)) (by norm_num)
  have hφ'_t0 : |iteratedDeriv 1 φ t₀| ≤ 2 * D ^ 2 := by
    rw [norm_sq_iteratedDeriv_one (hu_diff.of_le (by decide)) t₀,
      iteratedDeriv_sub_const_of_pos u wStar (by decide), hu0_val, hu1_val]
    exact hin_bd v₁ (v₀ - wStar) hD1 hD0
  have hφ''_t0 : |iteratedDeriv 2 φ t₀| ≤ 4 * D ^ 2 := by
    rw [norm_sq_iteratedDeriv_two (hu_diff.of_le (by decide)) t₀,
      iteratedDeriv_sub_const_of_pos u wStar (by decide),
      iteratedDeriv_sub_const_of_pos u wStar (by decide), hu0_val, hu1_val, hu2_val]
    have h2 : |2 * ‖v₁‖ ^ 2| ≤ 2 * D ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD1 2) (by norm_num)
    exact (abs_add_le _ _).trans
      ((add_le_add (hin_bd v₂ (v₀ - wStar) hD2 hD0) h2).trans_eq (by ring))
  have hφ1'_t0 : |iteratedDeriv 1 φ₁ t₀| ≤ 2 * D ^ 2 := by
    have hEq : iteratedDeriv 1 φ₁ t₀ = 2 * ⟪iteratedDeriv 2 u t₀, iteratedDeriv 1 u t₀⟫_ℝ := by
      simpa only [iteratedDeriv_one_iteratedDeriv] using
        norm_sq_iteratedDeriv_one (hu1.of_le (by decide)) t₀
    rw [hEq, hu1_val, hu2_val]; exact hin_bd v₂ v₁ hD2 hD1
  have abs_mul_le : ∀ a b : ℝ, 0 ≤ b → b ≤ D ^ 2 → a * b ≤ |a| * D ^ 2 := fun a b hb hbd ↦
    (le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hb]; exact
      mul_le_mul_of_nonneg_left hbd (abs_nonneg _))
  have mul_abs_le : ∀ a b : ℝ, |b| ≤ 2 * D ^ 2 → a * b ≤ 2 * |a| * D ^ 2 := fun a b hbd ↦
    (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg a])
  have hD_sq : 0 ≤ D ^ 2 := sq_nonneg D
  have hR1_le : R₁ ≤ M₁ * D ^ 2 := by
    dsimp only [R₁, M₁]
    linarith [abs_mul_le (ε ^ 2 - a₂ * ε + a₁) (φ t₀) (sq_nonneg _) hφ_t0,
      mul_abs_le (a₂ - ε) (iteratedDeriv 1 φ t₀) hφ'_t0,
      (le_abs_self _).trans hφ''_t0,
      abs_mul_le (-contC2 c₁ a₀ a₁ * ε + contC1 c₁ a₀ a₁ a₂) (φ₁ t₀) (sq_nonneg _) hφ1_t0,
      mul_abs_le (contC2 c₁ a₀ a₁) (iteratedDeriv 1 φ₁ t₀) hφ1'_t0,
      abs_mul_le (contA1 c₁ a₀ a₂) (φ₂ t₀) (sq_nonneg _) hφ2_t0]
  have hR2_le : R₂ ≤ M₂ * D ^ 2 := by
    dsimp only [R₂, M₂]
    linarith [abs_mul_le (a₂ - 2 * ε) (φ t₀) (sq_nonneg _) hφ_t0,
      (le_abs_self _).trans hφ'_t0,
      abs_mul_le (contC2 c₁ a₀ a₁) (φ₁ t₀) (sq_nonneg _) hφ1_t0]
  let ψ : ℝ → ℝ := fun r ↦ Real.exp ((a₂ - 2 * ε) * (r - t₀)) * φ r
  have hψ_deriv : ∀ r, HasDerivAt ψ
      (Real.exp ((a₂ - 3 * ε) * (r - t₀)) * (Real.exp (ε * (r - t₀)) * iteratedDeriv 1 φ r +
        (a₂ - 2 * ε) * Real.exp (ε * (r - t₀)) * φ r)) r := fun r ↦ by
    have he := (((hasDerivAt_id r).sub_const t₀).const_mul (a₂ - 2 * ε)).exp
    have hφd : HasDerivAt φ (iteratedDeriv 1 φ r) r := by
      simpa only [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv 0 (hφ_cd.of_le (by decide)) r
    have hmul : HasDerivAt ψ
        (Real.exp ((a₂ - 2 * ε) * (id r - t₀)) * ((a₂ - 2 * ε) * 1) * φ r +
          Real.exp ((a₂ - 2 * ε) * (id r - t₀)) * iteratedDeriv 1 φ r) r := he.mul hφd
    have hexp : Real.exp ((a₂ - 3 * ε) * (r - t₀)) * Real.exp (ε * (r - t₀)) =
        Real.exp ((a₂ - 2 * ε) * (r - t₀)) := by rw [← Real.exp_add]; congr 1; ring
    exact hmul.congr_deriv (by dsimp only [id]; rw [← hexp]; ring)
  have : Continuous φ := hφ_cd.continuous
  have : Continuous (iteratedDeriv 1 φ) := hφ_cd.continuous_iteratedDeriv 1 (by decide)
  have hψ_cont : Continuous (fun r ↦ Real.exp ((a₂ - 3 * ε) * (r - t₀)) *
      (Real.exp (ε * (r - t₀)) * iteratedDeriv 1 φ r +
        (a₂ - 2 * ε) * Real.exp (ε * (r - t₀)) * φ r)) := by fun_prop
  have hI_le : ψ t - ψ t₀ ≤ ∫ r in t₀..t,
      Real.exp ((a₂ - 3 * ε) * (r - t₀)) * (M₁ * D ^ 2 * (r - t₀) + M₂ * D ^ 2) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hψ_deriv r)
      (hψ_cont.intervalIntegrable t₀ t)]
    refine intervalIntegral.integral_mono_on ht (hψ_cont.intervalIntegrable t₀ t)
      (Continuous.intervalIntegrable (by fun_prop) t₀ t) fun r hr ↦
      mul_le_mul_of_nonneg_left ((second_integral_lyapunov_ineq hφ hconv hlsc hF_lip hF_mon hg_lip
        hcoupl hγ hc hwStar ha₀ ha₁ ha₂ h38 h39 h310 h311 h312 t₀ v₀ v₁ v₂ hr.1).trans
        (add_le_add (mul_le_mul_of_nonneg_right hR1_le (sub_nonneg.mpr hr.1)) hR2_le))
        (Real.exp_pos _).le
  have hint_poly : (∫ r in t₀..t, M₁ * D ^ 2 * (r - t₀) + M₂ * D ^ 2) =
      ((1 / 2 : ℝ) * M₁ * (t - t₀) ^ 2 + M₂ * (t - t₀)) * D ^ 2 := by
    let F_poly : ℝ → ℝ := fun r ↦ ((1 / 2 : ℝ) * M₁ * (r - t₀) ^ 2 + M₂ * (r - t₀)) * D ^ 2
    have hF_deriv : ∀ r, HasDerivAt F_poly (M₁ * D ^ 2 * (r - t₀) + M₂ * D ^ 2) r := fun r ↦
      ((((((hasDerivAt_id r).sub_const t₀).pow 2).const_mul ((1 / 2 : ℝ) * M₁)).add
        (((hasDerivAt_id r).sub_const t₀).const_mul M₂)).mul_const (D ^ 2)).congr_deriv
        (by dsimp only [id]; simp only [Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat]; ring)
    simpa only [F_poly, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_mul, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF_deriv r)
        (Continuous.intervalIntegrable (by fun_prop) t₀ t)
  rw [hw.eqOn_strongGlobalTrajectory hφ hconv hlsc hF_lip hg_lip hγ ht]
  change φ t ≤ _
  have hψ_t0 : ψ t₀ = φ t₀ := by simp [ψ]
  have hdiv_exp : φ t = Real.exp (-(a₂ - 2 * ε) * (t - t₀)) * ψ t := by
    dsimp only [ψ]
    rw [← mul_assoc, ← Real.exp_add, show -(a₂ - 2 * ε) * (t - t₀) + (a₂ - 2 * ε) * (t - t₀) = 0
      by ring, Real.exp_zero, one_mul]
  rcases le_or_gt (3 * ε) a₂ with hle3 | hgt3
  · rw [min_eq_left (by linarith : ε ≤ a₂ - 2 * ε)]
    have hI2 : (∫ r in t₀..t, Real.exp ((a₂ - 3 * ε) * (r - t₀)) *
        (M₁ * D ^ 2 * (r - t₀) + M₂ * D ^ 2)) ≤ Real.exp ((a₂ - 3 * ε) * (t - t₀)) *
        ((1 / 2 : ℝ) * M₁ * (t - t₀) ^ 2 + M₂ * (t - t₀)) * D ^ 2 := by
      rw [mul_assoc, ← hint_poly, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) t₀ t)
        (Continuous.intervalIntegrable (by fun_prop) t₀ t) fun r hr ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (sub_le_sub_right hr.2 t₀) (by linarith)))
          (by have hr0 : 0 ≤ r - t₀ := sub_nonneg.mpr hr.1; positivity)
    have hexp_prod : Real.exp (-(a₂ - 2 * ε) * (t - t₀)) * Real.exp ((a₂ - 3 * ε) * (t - t₀)) =
        Real.exp (-ε * (t - t₀)) := by rw [← Real.exp_add]; congr 1; ring
    have hexp_le : Real.exp (-(a₂ - 2 * ε) * (t - t₀)) ≤ Real.exp (-ε * (t - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ht))
    calc φ t ≤ Real.exp (-(a₂ - 2 * ε) * (t - t₀)) * (φ t₀ + Real.exp ((a₂ - 3 * ε) * (t - t₀)) *
          ((1 / 2 : ℝ) * M₁ * (t - t₀) ^ 2 + M₂ * (t - t₀)) * D ^ 2) := by
          rw [hdiv_exp]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ ((1 / 2 : ℝ) * M₁ * (t - t₀) ^ 2 + M₂ * (t - t₀) + 1) * D ^ 2 *
          Real.exp (-ε * (t - t₀)) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hexp_prod]
          exact (add_le_add ((mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hφ_t0 (Real.exp_pos _).le)) le_rfl).trans_eq (by ring)
  · rw [min_eq_right (by linarith : a₂ - 2 * ε ≤ ε)]
    have hI2 : (∫ r in t₀..t, Real.exp ((a₂ - 3 * ε) * (r - t₀)) *
        (M₁ * D ^ 2 * (r - t₀) + M₂ * D ^ 2)) ≤
        ((1 / 2 : ℝ) * M₁ * (t - t₀) ^ 2 + M₂ * (t - t₀)) * D ^ 2 := by
      rw [← hint_poly]
      refine intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) t₀ t)
        (Continuous.intervalIntegrable (by fun_prop) t₀ t) fun r hr ↦ ?_
      have hr0 : 0 ≤ r - t₀ := sub_nonneg.mpr hr.1
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr0)) (by positivity)
    rw [hdiv_exp]
    exact (mul_le_mul_of_nonneg_left (by linarith : ψ t ≤ 1 * D ^ 2 +
      ((1 / 2 : ℝ) * M₁ * (t - t₀) ^ 2 + M₂ * (t - t₀)) * D ^ 2) (Real.exp_pos _).le).trans_eq
      (by ring)

section
include hε

/-- Sharp exponential convergence of strong global solutions of the third-order GIMVI system in
terms of the shifted time `t - t₀` and full initial state `‖v₀ - w*‖ + ‖v₁‖ + ‖v₂‖`. -/
theorem exponential_convergence_strongGlobalSolution {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) * Real.exp (-θ * (t - t₀)) := by
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hbd⟩ :=
    norm_sub_sq_le_poly_exp hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc hwStar
      ha₀ ha₁ ha₂ h38 h39 h310 h311 h312 h313 hw
  exact exp_decay_of_poly_exp hr₁ hr₂ hr₃ (lt_min hε (sub_pos.mpr h313)) (by positivity) hbd

/-- Exponential convergence of strong global solutions in the `Real.exp (-θ * t)` form with full
initial-state prefactor `‖v₀ - w*‖ + ‖v₁‖ + ‖v₂‖`. -/
theorem exponential_convergence_strongGlobalSolution_exp_neg_mul {t₀ : ℝ} {v₀ v₁ v₂ : H}
    {w : ℝ → H} (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) * Real.exp (-θ * t) :=
  exp_shift_to_neg_mul
    (exponential_convergence_strongGlobalSolution hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc
      hwStar ha₀ ha₁ ha₂ hε h38 h39 h310 h311 h312 h313 hw)

/-- Specialization of exponential convergence to vanishing initial velocity and acceleration
(`v₁ = 0` and `v₂ = 0`), recovering the exact prefactor `‖w t₀ - w*‖`. -/
theorem exponential_convergence_strongGlobalSolution_of_zero_vel {t₀ : ℝ} {v₀ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ 0 0 w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * ‖w t₀ - wStar‖ * Real.exp (-θ * t) := by
  simpa only [norm_zero, add_zero, hw.2.2.2.1] using
    exponential_convergence_strongGlobalSolution_exp_neg_mul hφ hconv hlsc hF_lip hF_mon hg_lip
      hcoupl hγ hc hwStar ha₀ ha₁ ha₂ hε h38 h39 h310 h311 h312 h313 hw

end
end GeneralLyapunov

/-- Polynomial-exponential Lyapunov bound with exponent `-ε * (t - t₀)` when `3 * ε ≤ a₂`. -/
theorem norm_sub_sq_le_poly_exp_of_three_mul_le (hle : 3 * ε ≤ a₂)
    {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ r₁ > 0, ∃ r₂ > 0, ∃ r₃ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ^ 2 ≤
        (r₁ * (t - t₀) ^ 2 + r₂ * (t - t₀) + r₃) * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) ^ 2 *
          Real.exp (-ε * (t - t₀)) := by
  simpa only [min_eq_left (by linarith : ε ≤ a₂ - 2 * ε)] using
    norm_sub_sq_le_poly_exp hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc hwStar
      ha₀ ha₁ ha₂ h38 h39 h310 h311 h312 (by linarith : 2 * ε < a₂) hw

/-- Polynomial-exponential Lyapunov bound with exponent `-(a₂ - 2 * ε) * (t - t₀)` when
`2 * ε < a₂` and `a₂ < 3 * ε`. -/
theorem norm_sub_sq_le_poly_exp_of_lt_three_mul (h313 : 2 * ε < a₂) (hlt : a₂ < 3 * ε)
    {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ r₁ > 0, ∃ r₂ > 0, ∃ r₃ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ^ 2 ≤
        (r₁ * (t - t₀) ^ 2 + r₂ * (t - t₀) + r₃) * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) ^ 2 *
          Real.exp (-(a₂ - 2 * ε) * (t - t₀)) := by
  simpa only [min_eq_right (by linarith : a₂ - 2 * ε ≤ ε)] using
    norm_sub_sq_le_poly_exp hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc hwStar
      ha₀ ha₁ ha₂ h38 h39 h310 h311 h312 h313 hw

end GeneralCoeff

section SmallCoeff

variable {a₀ a₁ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
  (ha₁_lt : a₁ < a₂ ^ 2 / 2)
  (ha₀_lt : a₀ < gimviC1 lam η ζ β γ * min (a₁ * a₂ / 3) (a₁ ^ 2 / (2 * a₂)))
include ha₀ ha₁ ha₂ ha₁_lt ha₀_lt

/-- Exponential convergence in the small-rate coefficient regime (`a₁ < a₂ ^ 2 / 2` and
`a₀ < c₁ * min (a₁ * a₂ / 3) (a₁ ^ 2 / (2 * a₂))`). -/
theorem exponential_convergence_of_coeff_bounds {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) * Real.exp (-θ * (t - t₀)) := by
  have hc₁ : 0 < gimviC1 lam η ζ β γ := pos_of_mul_pos_left (ha₀.trans ha₀_lt) (by positivity)
  obtain ⟨ε, hε, h38, h39, h310, h311, h312, h313⟩ := exists_eps_pos_continuousCond_of_pos hc hc₁
    ha₀ ha₁ ha₂ (contC0_pos_of_lt_min ha₀ ha₁ ha₂ ha₀_lt)
    (contC1_pos_of_lt_min ha₀ ha₁ ha₂ ha₀_lt) (contA0_pos_of_lt_sq_div_two hc₁ ha₀ ha₁_lt)
  exact exponential_convergence_strongGlobalSolution hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ
    hc hwStar ha₀ ha₁ ha₂ hε h38 h39 h310 h311 h312 h313 hw

/-- Exponential convergence in `Real.exp (-θ * t)` form under the small-rate coefficient bounds. -/
theorem exponential_convergence_of_coeff_bounds_exp_neg_mul {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) * Real.exp (-θ * t) :=
  exp_shift_to_neg_mul (exponential_convergence_of_coeff_bounds hφ hconv hlsc hF_lip hF_mon hg_lip
    hcoupl hγ hc hwStar ha₀ ha₁ ha₂ ha₁_lt ha₀_lt hw)

/-- Zero-velocity specialization of exponential convergence under the small-rate coefficient
bounds. -/
theorem exponential_convergence_of_coeff_bounds_of_zero_vel {t₀ : ℝ} {v₀ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ 0 0 w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * ‖w t₀ - wStar‖ * Real.exp (-θ * t) := by
  simpa only [norm_zero, add_zero, hw.2.2.2.1] using
    exponential_convergence_of_coeff_bounds_exp_neg_mul hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl
      hγ hc hwStar ha₀ ha₁ ha₂ ha₁_lt ha₀_lt hw

end SmallCoeff

section EpsOne

variable {a₀ a₁ a₂ : ℝ} (ha₀ : 0 < a₀)
  (ha₂ : max 3 (max (3 * paramDelta (gimviC1 lam η ζ β γ) (gimviC lam η ζ β γ) + 2)
    (4 * paramDelta (gimviC1 lam η ζ β γ) (gimviC lam η ζ β γ))) < a₂)
  (ha₁_lo : max (2 * a₂ - 3)
    (paramDelta (gimviC1 lam η ζ β γ) (gimviC lam η ζ β γ) * (2 * a₂ - 3)) < a₁)
  (ha₁_hi : a₁ < (1 / 2 : ℝ) * a₂ * (a₂ - 1))
  (ha₀_lo : (a₁ - a₂ + 1) / (gimviC1 lam η ζ β γ * (gimviC lam η ζ β γ) ^ 2) < a₀)
  (ha₀_hi : a₀ < gimviC1 lam η ζ β γ *
    min (a₁ * (a₂ - 2) / 3) (a₁ * (a₁ - a₂ + 1) / (2 * a₂ - 3)))
include ha₀ ha₂ ha₁_lo ha₁_hi ha₀_lo ha₀_hi

/-- Polynomial-exponential Lyapunov bound at rate `ε = 1` under the unit-rate interval bounds. -/
theorem norm_sub_sq_le_poly_exp_of_eps_one {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ r₁ > 0, ∃ r₂ > 0, ∃ r₃ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ^ 2 ≤
        (r₁ * (t - t₀) ^ 2 + r₂ * (t - t₀) + r₃) * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) ^ 2 *
          Real.exp (-(1 : ℝ) * (t - t₀)) := by
  obtain ⟨h38, h39, h310, h311, h312, _⟩ :=
    continuousCond_one_of_interval hc ha₀ ha₂ ha₁_lo ha₁_hi ha₀_lo ha₀_hi
  exact norm_sub_sq_le_poly_exp_of_three_mul_le hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc
    hwStar ha₀ (by linarith [(le_max_left _ _).trans_lt ha₁_lo])
    (by linarith [(le_max_left _ _).trans_lt ha₂])
    h38 h39 h310 h311 h312 (by linarith [(le_max_left _ _).trans_lt ha₂]) hw

/-- Exponential convergence in the `ε = 1` parameter regime. -/
theorem exponential_convergence_of_eps_one {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) * Real.exp (-θ * (t - t₀)) := by
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hbd⟩ := norm_sub_sq_le_poly_exp_of_eps_one hφ hconv hlsc hF_lip
    hF_mon hg_lip hcoupl hγ hc hwStar ha₀ ha₂ ha₁_lo ha₁_hi ha₀_lo ha₀_hi hw
  exact exp_decay_of_poly_exp hr₁ hr₂ hr₃ one_pos (by positivity) hbd

/-- Exponential convergence in `Real.exp (-θ * t)` form under the `ε = 1` interval bounds. -/
theorem exponential_convergence_of_eps_one_exp_neg_mul {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) * Real.exp (-θ * t) :=
  exp_shift_to_neg_mul (exponential_convergence_of_eps_one hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl
    hγ hc hwStar ha₀ ha₂ ha₁_lo ha₁_hi ha₀_lo ha₀_hi hw)

/-- Zero-velocity specialization of exponential convergence in the `ε = 1` regime. -/
theorem exponential_convergence_of_eps_one_of_zero_vel {t₀ : ℝ} {v₀ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ 0 0 w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * ‖w t₀ - wStar‖ * Real.exp (-θ * t) := by
  simpa only [norm_zero, add_zero, hw.2.2.2.1] using
    exponential_convergence_of_eps_one_exp_neg_mul hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc
      hwStar ha₀ ha₂ ha₁_lo ha₁_hi ha₀_lo ha₀_hi hw

end EpsOne

section EpsTwo

variable {a₀ a₁ a₂ : ℝ} (ha₀ : 0 < a₀)
  (ha₂ : max (8 * paramDelta (gimviC1 lam η ζ β γ) (gimviC lam η ζ β γ))
    (max 6 (6 * paramDelta (gimviC1 lam η ζ β γ) (gimviC lam η ζ β γ) + 4)) < a₂)
  (ha₁_lo : max (4 * (a₂ - 3))
    (4 * paramDelta (gimviC1 lam η ζ β γ) (gimviC lam η ζ β γ) * (a₂ - 3)) < a₁)
  (ha₁_hi : a₁ < (1 / 2 : ℝ) * a₂ * (a₂ - 2))
  (ha₀_lo : 2 / (gimviC1 lam η ζ β γ * (gimviC lam η ζ β γ) ^ 2) * (a₁ - 2 * a₂ + 4) < a₀)
  (ha₀_hi : a₀ < gimviC1 lam η ζ β γ * a₁ *
    min ((a₁ - 2 * a₂ + 4) / (2 * (a₂ - 3))) ((1 / 3 : ℝ) * (a₂ - 4)))
include ha₀ ha₂ ha₁_lo ha₁_hi ha₀_lo ha₀_hi

/-- Polynomial-exponential Lyapunov bound at rate `ε = 2` (`exp (-2 * (t - t₀))`) under the
double-rate interval bounds. -/
theorem norm_sub_sq_le_poly_exp_of_eps_two {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ r₁ > 0, ∃ r₂ > 0, ∃ r₃ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ^ 2 ≤
        (r₁ * (t - t₀) ^ 2 + r₂ * (t - t₀) + r₃) * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) ^ 2 *
          Real.exp (-(2 : ℝ) * (t - t₀)) := by
  have h6 : 6 < a₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt ha₂
  obtain ⟨h38, h39, h310, h311, h312, _⟩ :=
    continuousCond_two_of_interval hc ha₀ ha₂ ha₁_lo ha₁_hi ha₀_lo ha₀_hi
  exact norm_sub_sq_le_poly_exp_of_three_mul_le hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc
    hwStar ha₀ (by linarith [(le_max_left _ _).trans_lt ha₁_lo]) (by linarith)
    h38 h39 h310 h311 h312 (by linarith) hw

/-- Quadratic-exponential decay bound `(r₁ * t ^ 2 + r₂ * t + r₃) * Real.exp (-2 * t)` under the
`ε = 2` interval bounds. -/
theorem norm_sub_sq_le_poly_exp_neg_two {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ r₁ > 0, ∃ r₂ > 0, ∃ r₃ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ^ 2 ≤ (r₁ * t ^ 2 + r₂ * t + r₃) * Real.exp (-(2 : ℝ) * t) := by
  obtain ⟨R₁, hR₁, R₂, hR₂, R₃, hR₃, hbd⟩ := norm_sub_sq_le_poly_exp_of_eps_two hφ hconv hlsc
    hF_lip hF_mon hg_lip hcoupl hγ hc hwStar ha₀ ha₂ ha₁_lo ha₁_hi ha₀_lo ha₀_hi hw
  set D : ℝ := (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) ^ 2 + 1
  set A := R₁ * D; set B := R₂ * D; set C := R₃ * D; set E := Real.exp (2 * t₀)
  have hA : 0 < A := mul_pos hR₁ (by positivity)
  have hB : 0 < B := mul_pos hR₂ (by positivity)
  refine ⟨E * (2 * A + B / 2 + 1 / 2), by positivity, E, Real.exp_pos _,
    E * (2 * A * t₀ ^ 2 + B * (1 / 2 + |t₀|) + C + 1 / 2), by positivity, fun t ht ↦ ?_⟩
  have hexp : Real.exp (-(2 : ℝ) * (t - t₀)) = E * Real.exp (-(2 : ℝ) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle : (R₁ * (t - t₀) ^ 2 + R₂ * (t - t₀) + R₃) * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) ^ 2 ≤
      (2 * A + B / 2 + 1 / 2) * t ^ 2 + 1 * t +
        (2 * A * t₀ ^ 2 + B * (1 / 2 + |t₀|) + C + 1 / 2) := by
    have hD_le : (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) ^ 2 ≤ D := by dsimp only [D]; linarith
    have hpoly : (R₁ * (t - t₀) ^ 2 + R₂ * (t - t₀) + R₃) * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) ^ 2 ≤
        A * (t - t₀) ^ 2 + B * (t - t₀) + C := by
      have : 0 ≤ t - t₀ := sub_nonneg.mpr ht
      exact (mul_le_mul_of_nonneg_left hD_le (by positivity)).trans_eq
        (by dsimp only [A, B, C]; ring)
    linarith [mul_nonneg hA.le (sq_nonneg (t + t₀)), mul_nonneg hB.le
      (add_nonneg (div_nonneg (sq_nonneg (t - 1)) (by norm_num : (0 : ℝ) ≤ 2))
        (by linarith [neg_le_abs t₀] : 0 ≤ |t₀| + t₀)),
      div_nonneg (sq_nonneg (t + 1)) (by norm_num : (0 : ℝ) ≤ 2)]
  exact (hbd t ht).trans (by
    rw [hexp]; exact (mul_le_mul_of_nonneg_right hle
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq (by ring))

/-- Exponential convergence in the `ε = 2` parameter regime. -/
theorem exponential_convergence_of_eps_two {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) * Real.exp (-θ * (t - t₀)) := by
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hbd⟩ := norm_sub_sq_le_poly_exp_of_eps_two hφ hconv hlsc hF_lip
    hF_mon hg_lip hcoupl hγ hc hwStar ha₀ ha₂ ha₁_lo ha₁_hi ha₀_lo ha₀_hi hw
  exact exp_decay_of_poly_exp hr₁ hr₂ hr₃ two_pos (by positivity) hbd

/-- Exponential convergence in `Real.exp (-θ * t)` form under the `ε = 2` interval bounds. -/
theorem exponential_convergence_of_eps_two_exp_neg_mul {t₀ : ℝ} {v₀ v₁ v₂ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ v₁ v₂ w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) * Real.exp (-θ * t) :=
  exp_shift_to_neg_mul (exponential_convergence_of_eps_two hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl
    hγ hc hwStar ha₀ ha₂ ha₁_lo ha₁_hi ha₀_lo ha₀_hi hw)

/-- Zero-velocity specialization of exponential convergence in the `ε = 2` regime. -/
theorem exponential_convergence_of_eps_two_of_zero_vel {t₀ : ℝ} {v₀ : H} {w : ℝ → H}
    (hw : IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ t₀ v₀ 0 0 w) :
    ∃ μ > 0, ∃ θ > 0, ∀ t, t₀ ≤ t →
      ‖w t - wStar‖ ≤ μ * ‖w t₀ - wStar‖ * Real.exp (-θ * t) := by
  simpa only [norm_zero, add_zero, hw.2.2.2.1] using
    exponential_convergence_of_eps_two_exp_neg_mul hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc
      hwStar ha₀ ha₂ ha₁_lo ha₁_hi ha₀_lo ha₀_hi hw

end EpsTwo

end GimviAssumptions

end LyapunovConvergence

/-! ### Counterexample to Zero-Velocity Prefactor and Non-Vacuity Witnesses -/

section CounterexampleAndWitnesses

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` refuting the exponential bound with prefactor
`‖w t₀ - w*‖` when `w'(t₀) ≠ 0`, while satisfying every assumption of the continuous-time
convergence theorems at `ε = 2`. -/
theorem not_exponential_convergence_zero_vel_prefactor :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let h : EuclideanSpace ℝ (Fin 2) → EReal := 0
    let γ : ℝ := 1; let a₀ : ℝ := 8400000000; let a₁ : ℝ := 58000000; let a₂ : ℝ := 11000
    let wStar : EuclideanSpace ℝ (Fin 2) := 0; let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let c := gimviC 1 1 1 1 γ; let c₁ := gimviC1 1 1 1 1 γ; let δ := paramDelta c₁ c
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧ TauCeti.IsProper (constrainedCost Ω h) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | constrainedCost Ω h p.1 ≤ p.2} ∧
      LowerSemicontinuous (constrainedCost Ω h) ∧ IsStronglyMonotoneOperator 1 F ∧
      (∀ u v, ‖F u - F v‖ ≤ 1 * ‖u - v‖) ∧ (∀ u v, ‖g u - g v‖ ≤ 1 * ‖u - v‖) ∧
      IsStronglyCoupledMonotone 1 F g ∧ IsGimviSol Ω F g h wStar ∧ 0 < c ∧
      max (8 * δ) (max 6 (6 * δ + 4)) < a₂ ∧
      max (4 * (a₂ - 3)) (4 * δ * (a₂ - 3)) < a₁ ∧ a₁ < (1 / 2 : ℝ) * a₂ * (a₂ - 2) ∧
      2 / (c₁ * c ^ 2) * (a₁ - 2 * a₂ + 4) < a₀ ∧
      a₀ < c₁ * a₁ * min ((a₁ - 2 * a₂ + 4) / (2 * (a₂ - 3))) ((1 / 3 : ℝ) * (a₂ - 4)) ∧
      v₁ ≠ 0 ∧ ∃ w : ℝ → EuclideanSpace ℝ (Fin 2),
        IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ 0 wStar v₁ 0 w ∧
        ∀ μ > 0, ∀ θ > 0, ∃ t ≥ 0, μ * ‖w 0 - wStar‖ * Real.exp (-θ * t) < ‖w t - wStar‖ := by
  intro Ω F g h γ a₀ a₁ a₂ wStar v₁ c c₁ δ
  have hφ := isProper_constrainedCost_zero (Set.univ_nonempty : Ω.Nonempty)
  have hconv := convex_epigraph_constrainedCost_zero (convex_univ : Convex ℝ Ω)
  have hlsc := lowerSemicontinuous_constrainedCost_zero (isClosed_univ : IsClosed Ω)
  have hF_lip : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖F u - F v‖ ≤ 1 * ‖u - v‖ :=
    fun _ _ ↦ by simp [F]
  have hg_lip : ∀ u v : EuclideanSpace ℝ (Fin 2), ‖g u - g v‖ ≤ 1 * ‖u - v‖ :=
    fun _ _ ↦ by simp [g]
  have hwStar : IsGimviSol Ω F g h wStar := by
    rw [isGimviSol_iff]
    exact ⟨Set.mem_univ _, by simp [h], by simp [h], fun v _ ↦ by simp [g, h, wStar]⟩
  have hc_val : c = 1 / 2 := by
    rw [show c = gimviC 1 1 1 1 γ from rfl, gimviC_def]; norm_num [γ]
  have hc1_val : c₁ = 1 / 18 := by
    rw [show c₁ = gimviC1 1 1 1 1 γ from rfl, gimviC1_def, gimviC_def]; norm_num [γ]
  have hδ_val : δ = 1296 := by dsimp only [δ]; rw [paramDelta_def, hc_val, hc1_val]; norm_num
  have ha₂_gt : max (8 * δ) (max 6 (6 * δ + 4)) < a₂ := by
    rw [hδ_val]; exact max_lt (by norm_num [a₂]) (max_lt (by norm_num [a₂]) (by norm_num [a₂]))
  have ha₁_gt : max (4 * (a₂ - 3)) (4 * δ * (a₂ - 3)) < a₁ := by
    rw [hδ_val]; exact max_lt (by norm_num [a₁, a₂]) (by norm_num [a₁, a₂])
  have ha₀_lt :
      a₀ < c₁ * a₁ * min ((a₁ - 2 * a₂ + 4) / (2 * (a₂ - 3))) ((1 / 3 : ℝ) * (a₂ - 4)) := by
    rw [hc1_val, mul_min_of_nonneg _ _ (by positivity)]
    exact lt_min (by norm_num [a₀, a₁, a₂]) (by norm_num [a₀, a₁, a₂])
  have hv1_ne : v₁ ≠ 0 := fun heq ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq; simp [v₁] at h0
  set w := strongGlobalTrajectory Ω F g h hφ hconv hlsc hF_lip hg_lip one_pos a₀ a₁ a₂ 0 wStar v₁ 0
  have hw := isStrongGlobalSolution_strongGlobalTrajectory hφ hconv hlsc hF_lip hg_lip one_pos
    a₀ a₁ a₂ 0 wStar v₁ 0
  have hw0 : w 0 = wStar := hw.2.2.2.1
  have hwt_pos : ∃ t ≥ (0 : ℝ), 0 < ‖w t - wStar‖ := by
    have hboot := (hw.bootstrap hφ hconv hlsc hF_lip hg_lip one_pos).2.2.2.2 0
      (Set.mem_Ici.mpr le_rfl)
    have hdw : HasDerivWithinAt w v₁ (Set.Ici 0) 0 := by simpa only [hw.2.2.2.2.1] using hboot.1
    let ψ : ℝ → ℝ := fun t ↦ ⟪w t, v₁⟫_ℝ
    have hψ_deriv : HasDerivWithinAt ψ 1 (Set.Ici 0) 0 := by
      have hv1_sq : ⟪v₁, v₁⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v₁]
      simpa only [ψ, inner_zero_right, zero_add, hv1_sq] using
        hdw.inner ℝ (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) v₁)
    have htend : Tendsto (slope ψ 0) (𝓝[>] 0) (𝓝 1) := by
      have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
        ext x; simp [lt_iff_le_and_ne, ne_comm]
      have ht := hasDerivWithinAt_iff_tendsto_slope.mp hψ_deriv; rwa [hset] at ht
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht_pos, hsl⟩ := (hmem.and (htend.eventually (lt_mem_nhds one_pos))).exists
    have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; rw [hw0]; simp [wStar]
    have hψt : 0 < ψ t := by
      rw [slope_def_module, sub_zero, hψ0, sub_zero, smul_eq_mul] at hsl
      exact pos_of_mul_pos_right hsl (inv_pos.mpr ht_pos).le
    refine ⟨t, ht_pos.le, norm_sub_pos_iff.mpr fun heq ↦ ?_⟩
    simp only [ψ, heq, wStar, inner_zero_left, lt_self_iff_false] at hψt
  refine ⟨Set.univ_nonempty, isClosed_univ, convex_univ, hφ, hconv, hlsc,
    fun _ _ ↦ by simp [F], hF_lip, hg_lip, fun _ _ ↦ by simp [F, g], hwStar,
    by rw [hc_val]; norm_num, ha₂_gt, ha₁_gt, by norm_num [a₁, a₂],
    by rw [hc_val, hc1_val]; norm_num [a₀, a₁, a₂], ha₀_lt, hv1_ne, w, hw, fun _ _ _ _ ↦ ?_⟩
  obtain ⟨t, ht0, hwt⟩ := hwt_pos; exact ⟨t, ht0, by rw [hw0]; simpa using hwt⟩

private lemma subspace_props :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let h : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((x 1 ^ 2 : ℝ) : EReal)
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧ TauCeti.IsProper (constrainedCost Ω h) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | constrainedCost Ω h p.1 ≤ p.2} ∧
      LowerSemicontinuous (constrainedCost Ω h) := by
  intro Ω h
  have hclosed : IsClosed Ω :=
    isClosed_eq (EuclideanSpace.proj (ι := Fin 2) 0).continuous continuous_const
  have hconv_Ω : Convex ℝ Ω := fun x hx y hy a b _ _ _ ↦ by
    simp only [Ω, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]; ring
  exact ⟨⟨0, rfl⟩, hclosed, hconv_Ω,
    isProper_constrainedCost_coe (⟨0, rfl⟩ : Ω.Nonempty)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2),
    convex_epigraph_constrainedCost_coe ⟨hconv_Ω, fun x _ y _ a b ha hb _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (x 1 - y 1), mul_nonneg ha hb]⟩,
    lowerSemicontinuous_constrainedCost_coe_of_continuousOn hclosed
      ((EuclideanSpace.proj (ι := Fin 2) 1).continuous.pow 2).continuousOn⟩

private lemma nontrivial_gimvi_data :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[4 * x 0 - 3 * x 1, 3 * x 0 + 4 * x 1]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[3 * x 0 - 4 * x 1, 4 * x 0 + 3 * x 1 - 74]
    IsStronglyMonotoneOperator 4 F ∧ (∀ u v, ‖F u - F v‖ ≤ 5 * ‖u - v‖) ∧
      (∀ u v, ‖g u - g v‖ ≤ 5 * ‖u - v‖) ∧ IsStronglyCoupledMonotone 24 F g ∧
      IsGimviSol {x | x 0 = 0} F g (fun x ↦ ((x 1 ^ 2 : ℝ) : EReal)) !₂[3, 4] ∧
      gimviC 4 5 24 5 1 = 5 / 2 ∧ gimviC1 4 5 24 5 1 = 1 / 90 ∧
      paramDelta (gimviC1 4 5 24 5 1) (gimviC 4 5 24 5 1) = 1296 := by
  intro F g
  have hF_sub (u v : EuclideanSpace ℝ (Fin 2)) : F u - F v = F (u - v) := by
    ext i; fin_cases i <;> simp [F] <;> ring
  have hg_sub (u v : EuclideanSpace ℝ (Fin 2)) :
      g u - g v = !₂[3 * (u - v) 0 - 4 * (u - v) 1, 4 * (u - v) 0 + 3 * (u - v) 1] := by
    ext i; fin_cases i <;> simp [g] <;> ring
  have skew_le_five : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 25 →
      ∀ x : EuclideanSpace ℝ (Fin 2), ‖!₂[a * x 0 - b * x 1, b * x 0 + a * x 1]‖ ≤ 5 * ‖x‖ := by
    intro a b hab x
    have hsq : ‖!₂[a * x 0 - b * x 1, b * x 0 + a * x 1]‖ ^ 2 ≤ (5 * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp_rw [Fin.sum_univ_two]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hab, sq_nonneg (x 0), sq_nonneg (x 1)]
    nlinarith [norm_nonneg (!₂[a * x 0 - b * x 1, b * x 0 + a * x 1]), norm_nonneg x]
  have hF_mon : IsStronglyMonotoneOperator 4 F := fun u v ↦ by
    rw [hF_sub, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]; simp_rw [Fin.sum_univ_two]
    simp only [F, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]; nlinarith
  have hcoupl : IsStronglyCoupledMonotone 24 F g := fun u v ↦ by
    rw [hF_sub, hg_sub, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
    simp_rw [Fin.sum_univ_two]
    simp only [F, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]; nlinarith
  have hwStar : IsGimviSol {x | x 0 = 0} F g (fun x ↦ ((x 1 ^ 2 : ℝ) : EReal)) !₂[3, 4] := by
    rw [isGimviSol_coe_iff]; refine ⟨?_, fun v hv ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, F, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · have hv0 : v 0 = 0 := hv; rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [F, g, hv0, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (v 1 - 25)]
  have hc : gimviC 4 5 24 5 1 = 5 / 2 := by rw [gimviC_def]; norm_num
  have hc1 : gimviC1 4 5 24 5 1 = 1 / 90 := by rw [gimviC1_def, gimviC_def]; norm_num
  exact ⟨hF_mon, fun u v ↦ by rw [hF_sub]; exact skew_le_five 4 3 (by norm_num) (u - v),
    fun u v ↦ by rw [hg_sub]; exact skew_le_five 3 4 (by norm_num) (u - v), hcoupl, hwStar,
    hc, hc1, by rw [paramDelta_def, hc, hc1]; norm_num⟩

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with proper subspace
`Ω = {x | x 0 = 0}`, nontrivial operators `F`, `g`, quadratic cost `h(x) = (x 1)^2`, and
nontrivial initial data `(v₀, v₁, v₂)` satisfying the small-rate parameter regime. -/
theorem continuousSystem_small_coeff_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[4 * x 0 - 3 * x 1, 3 * x 0 + 4 * x 1]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[3 * x 0 - 4 * x 1, 4 * x 0 + 3 * x 1 - 74]
    let h : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((x 1 ^ 2 : ℝ) : EReal)
    let wStar : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
    let γ : ℝ := 1; let a₀ : ℝ := 1 / 400; let a₁ : ℝ := 1; let a₂ : ℝ := 2
    let v₀ : EuclideanSpace ℝ (Fin 2) := 0; let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let v₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧ TauCeti.IsProper (constrainedCost Ω h) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | constrainedCost Ω h p.1 ≤ p.2} ∧
      LowerSemicontinuous (constrainedCost Ω h) ∧ IsGimviSol Ω F g h wStar ∧
      0 < gimviC 4 5 24 5 γ ∧ a₁ < a₂ ^ 2 / 2 ∧
      a₀ < gimviC1 4 5 24 5 γ * min (a₁ * a₂ / 3) (a₁ ^ 2 / (2 * a₂)) ∧
      ∃ w, IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ 0 v₀ v₁ v₂ w ∧
        ∃ μ > 0, ∃ θ > 0, ∀ t, 0 ≤ t →
          ‖w t - wStar‖ ≤ μ * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) * Real.exp (-θ * (t - 0)) := by
  intro Ω F g h wStar γ a₀ a₁ a₂ v₀ v₁ v₂
  obtain ⟨hne, hclosed, hconv_Ω, hφ, hconv, hlsc⟩ := subspace_props
  obtain ⟨hF_mon, hF_lip, hg_lip, hcoupl, hwStar, hc, hc1, _⟩ := nontrivial_gimvi_data
  have hc_pos : 0 < gimviC 4 5 24 5 γ := by rw [hc]; norm_num
  have ha1_lt : a₁ < a₂ ^ 2 / 2 := by norm_num [a₁, a₂]
  have ha0_lt : a₀ < gimviC1 4 5 24 5 γ * min (a₁ * a₂ / 3) (a₁ ^ 2 / (2 * a₂)) := by
    rw [hc1, mul_min_of_nonneg _ _ (by norm_num)]
    exact lt_min (by norm_num [a₀, a₁, a₂]) (by norm_num [a₀, a₁, a₂])
  have hw := isStrongGlobalSolution_strongGlobalTrajectory hφ hconv hlsc hF_lip hg_lip one_pos
    a₀ a₁ a₂ 0 v₀ v₁ v₂
  exact ⟨hne, hclosed, hconv_Ω, hφ, hconv, hlsc, hwStar, hc_pos, ha1_lt, ha0_lt, _, hw,
    exponential_convergence_of_coeff_bounds hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl one_pos
      hc_pos hwStar (by norm_num [a₀]) (by norm_num [a₁]) (by norm_num [a₂]) ha1_lt ha0_lt hw⟩

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with proper subspace
`Ω = {x | x 0 = 0}`, nontrivial operators `F`, `g`, quadratic cost `h(x) = (x 1)^2`, and
nontrivial initial data `(v₀, v₁, v₂)` satisfying the `ε = 2` parameter regime. -/
theorem continuousSystem_eps_two_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[4 * x 0 - 3 * x 1, 3 * x 0 + 4 * x 1]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[3 * x 0 - 4 * x 1, 4 * x 0 + 3 * x 1 - 74]
    let h : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((x 1 ^ 2 : ℝ) : EReal)
    let wStar : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
    let γ : ℝ := 1; let a₀ : ℝ := 1680000000; let a₁ : ℝ := 58000000; let a₂ : ℝ := 11000
    let v₀ : EuclideanSpace ℝ (Fin 2) := 0; let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let v₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let c := gimviC 4 5 24 5 γ; let c₁ := gimviC1 4 5 24 5 γ; let δ := paramDelta c₁ c
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧ TauCeti.IsProper (constrainedCost Ω h) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | constrainedCost Ω h p.1 ≤ p.2} ∧
      LowerSemicontinuous (constrainedCost Ω h) ∧ IsGimviSol Ω F g h wStar ∧ 0 < c ∧
      max (8 * δ) (max 6 (6 * δ + 4)) < a₂ ∧
      max (4 * (a₂ - 3)) (4 * δ * (a₂ - 3)) < a₁ ∧ a₁ < (1 / 2 : ℝ) * a₂ * (a₂ - 2) ∧
      2 / (c₁ * c ^ 2) * (a₁ - 2 * a₂ + 4) < a₀ ∧
      a₀ < c₁ * a₁ * min ((a₁ - 2 * a₂ + 4) / (2 * (a₂ - 3))) ((1 / 3 : ℝ) * (a₂ - 4)) ∧
      ∃ w, IsStrongGlobalSolution Ω F g h γ a₀ a₁ a₂ 0 v₀ v₁ v₂ w ∧
        (∃ r₁ > 0, ∃ r₂ > 0, ∃ r₃ > 0, ∀ t, 0 ≤ t →
          ‖w t - wStar‖ ^ 2 ≤ (r₁ * t ^ 2 + r₂ * t + r₃) * Real.exp (-(2 : ℝ) * t)) ∧
        (∃ μ > 0, ∃ θ > 0, ∀ t, 0 ≤ t →
          ‖w t - wStar‖ ≤ μ * (‖v₀ - wStar‖ + ‖v₁‖ + ‖v₂‖) * Real.exp (-θ * (t - 0))) := by
  intro Ω F g h wStar γ a₀ a₁ a₂ v₀ v₁ v₂ c c₁ δ
  obtain ⟨hne, hclosed, hconv_Ω, hφ, hconv, hlsc⟩ := subspace_props
  obtain ⟨hF_mon, hF_lip, hg_lip, hcoupl, hwStar, hc, hc1, hδ⟩ := nontrivial_gimvi_data
  have hc_pos : 0 < c := by rw [show c = gimviC 4 5 24 5 1 from rfl, hc]; norm_num
  have ha₂_gt : max (8 * δ) (max 6 (6 * δ + 4)) < a₂ := by
    rw [show δ = 1296 from hδ]
    exact max_lt (by norm_num [a₂]) (max_lt (by norm_num [a₂]) (by norm_num [a₂]))
  have ha₁_gt : max (4 * (a₂ - 3)) (4 * δ * (a₂ - 3)) < a₁ := by
    rw [show δ = 1296 from hδ]; exact max_lt (by norm_num [a₁, a₂]) (by norm_num [a₁, a₂])
  have ha₁_lt : a₁ < (1 / 2 : ℝ) * a₂ * (a₂ - 2) := by norm_num [a₁, a₂]
  have ha₀_gt : 2 / (c₁ * c ^ 2) * (a₁ - 2 * a₂ + 4) < a₀ := by
    rw [show c = gimviC 4 5 24 5 1 from rfl, show c₁ = gimviC1 4 5 24 5 1 from rfl, hc, hc1]
    norm_num [a₀, a₁, a₂]
  have ha₀_lt :
      a₀ < c₁ * a₁ * min ((a₁ - 2 * a₂ + 4) / (2 * (a₂ - 3))) ((1 / 3 : ℝ) * (a₂ - 4)) := by
    rw [show c₁ = gimviC1 4 5 24 5 1 from rfl, hc1, mul_min_of_nonneg _ _ (by positivity)]
    exact lt_min (by norm_num [a₀, a₁, a₂]) (by norm_num [a₀, a₁, a₂])
  have hw := isStrongGlobalSolution_strongGlobalTrajectory hφ hconv hlsc hF_lip hg_lip one_pos
    a₀ a₁ a₂ 0 v₀ v₁ v₂
  exact ⟨hne, hclosed, hconv_Ω, hφ, hconv, hlsc, hwStar, hc_pos, ha₂_gt, ha₁_gt, ha₁_lt,
    ha₀_gt, ha₀_lt, _, hw,
    norm_sub_sq_le_poly_exp_neg_two hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl one_pos hc_pos
      hwStar (by norm_num [a₀]) ha₂_gt ha₁_gt ha₁_lt ha₀_gt ha₀_lt hw,
    exponential_convergence_of_eps_two hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl one_pos hc_pos
      hwStar (by norm_num [a₀]) ha₂_gt ha₁_gt ha₁_lt ha₀_gt ha₀_lt hw⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2602_11817
