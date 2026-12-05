module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Guevara, Marco Zenari, Giorgio
   Nicoletti, Elisa Marini, Samir Suweis, Sandro Azaele, Marco Formentin, "Pulse
   desynchronization of neural populations by targeting the centroid of the limit cycle in phase
   space", arXiv:2603.12878 (v1), https://arxiv.org/abs/2603.12878v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12878.Model
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Defs.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn

/-!
# Appendix A Statement Discrepancies, Counterexamples, and Repaired Bounds

This module formalizes two statement discrepancies in Appendix A of Guevara, Zenari, Nicoletti,
Marini, Suweis, Azaele, and Formentin, *Pulse desynchronization of neural populations by targeting
the centroid of the limit cycle in phase space* (`arXiv:2603.12878v1`), together with compiling
counterexamples on the paper's `FitzHughNagumoParams` and `IsParticleSolution` carriers and
repaired bounds proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12878.blowupTestParams`, `Papers.arxiv_2603_12878.blowupTestParams_def`,
  `Papers.arxiv_2603_12878.blowupTestParams_delta_pos`: parameter choice
  $(\xi, \delta, \nu, \varepsilon, \alpha, \beta, \gamma, \mu, \sigma) =
  (0, 1, 0, 0, 0, 0, 0, 0, 0)$ with $\delta = 1 > 0$.
* `Papers.arxiv_2603_12878.not_exists_particleSolution_of_delta_pos`: non-existence of global
  particle solutions on $[0, 1]$ for `blowupTestParams` with deterministic initial data
  $x_0 \equiv 1$, $y_0 \equiv 0$ and arbitrary $I : \mathrm{Fin}\,1 \to \mathbb{R}$, showing that
  a dissipative cubic sign hypothesis $\delta \le 0$ is needed for global existence in Appendix A.
* `Papers.arxiv_2603_12878.exp_integral_bound_negative_xi_counterexample`,
  `Papers.arxiv_2603_12878.exp_integral_bound_negative_xi_strict_counterexample`: explicit
  counterexamples showing that the integrating-factor inequality
  $\exp\bigl(\int_s^t (\xi + \delta (u(r)^2 + u(r)v(r) + v(r)^2))\,dr\bigr) \le \exp(\xi T)$
  fails when $\xi < 0$, even for $\delta < 0$ and $0 \le s < t < T$ (or $0 < s < t < T$).
* `Papers.arxiv_2603_12878.exp_integral_bound_repaired`: repaired integrating-factor bound
  $\exp\bigl(\int_s^t (\xi + \delta (u(r)^2 + u(r)v(r) + v(r)^2))\,dr\bigr) \le
  \exp(\max(\xi, 0)\,T)$ valid for all $\delta \le 0$, all $0 \le s \le t \le T$, and all
  continuous trajectories $u, v : \mathbb{R} \to \mathbb{R}$.

## Source correspondence

* `main_2026_03_05.tex` (`arXiv:2603.12878v1`), Appendix A
  (`Propagation of chaos`, lines 374–407 and proof line 467): all counterexamples
  and repaired bounds below.

## Formalization Notes

1. **Missing dissipative cubic sign hypothesis ($\delta \le 0$) in Appendix A**: The theorem
   statement in Appendix A (lines 374–407) omits a sign restriction on the cubic coefficient
   $\delta$ (whereas line 467 of its proof invokes $\delta < 0$). When $\delta > 0$, solutions can
   blow up in finite time: for `blowupTestParams` ($\delta = 1$, all other parameters $0$) and
   deterministic initial state $x_0 \equiv 1$, $y_0 \equiv 0$, no solution exists on $[0, 1]$
   (`not_exists_particleSolution_of_delta_pos`).
2. **Sign restriction in the integrating-factor bound (Appendix A, proof line 467)**: Line 467
   claims that for $\delta < 0$ and $0 < s < t < T$,
   $\exp\bigl(\int_s^t (\xi + \delta (u(r)^2 + u(r)v(r) + v(r)^2))\,dr\bigr) \le \exp(\xi T)$.
   This fails when $\xi < 0$ because $t - s < T$ reverses the inequality on negative exponents
   (`exp_integral_bound_negative_xi_counterexample`,
   `exp_integral_bound_negative_xi_strict_counterexample`). Replacing $\xi$ with $\max(\xi, 0)$
   restores the bound for all $\delta \le 0$ and $0 \le s \le t \le T$
   (`exp_integral_bound_repaired`).
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2603_12878

/-! ### Erratum 1: Finite-Time Blow-Up When $\delta > 0$ -/

/-- Parameter tuple $(\xi, \delta, \nu, \varepsilon, \alpha, \beta, \gamma, \mu, \sigma) =
(0, 1, 0, 0, 0, 0, 0, 0, 0)$ with positive cubic coefficient $\delta = 1 > 0$. -/
def blowupTestParams : FitzHughNagumoParams :=
  ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩

/-- Unfolding equation for `blowupTestParams`. -/
theorem blowupTestParams_def :
    blowupTestParams = ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

@[simp] theorem blowupTestParams_ξ : blowupTestParams.ξ = 0 := rfl
@[simp] theorem blowupTestParams_δ : blowupTestParams.δ = 1 := rfl
@[simp] theorem blowupTestParams_ν : blowupTestParams.ν = 0 := rfl
@[simp] theorem blowupTestParams_ε : blowupTestParams.ε = 0 := rfl
@[simp] theorem blowupTestParams_α : blowupTestParams.α = 0 := rfl
@[simp] theorem blowupTestParams_β : blowupTestParams.β = 0 := rfl
@[simp] theorem blowupTestParams_γ : blowupTestParams.γ = 0 := rfl
@[simp] theorem blowupTestParams_μ : blowupTestParams.μ = 0 := rfl
@[simp] theorem blowupTestParams_σ : blowupTestParams.σ = 0 := rfl

/-- Positivity of the cubic coefficient $\delta = 1 > 0$ for `blowupTestParams`. -/
theorem blowupTestParams_delta_pos : 0 < blowupTestParams.δ := by
  rw [blowupTestParams_δ]
  norm_num

/-- Non-existence of global particle trajectories on $[0, 1]$ for `blowupTestParams`
($\delta = 1 > 0$) with deterministic initial state $x_0 \equiv 1$, $y_0 \equiv 0$ and arbitrary
input realization $I : \mathrm{Fin}\,1 \to \mathbb{R}$. Any trajectory on $[0, 1]$ satisfies
$x_0'(t) = x_0(t)^3$ with $x_0(0) = 1$, so $(1 - 2t) x_0(t)^2 - 1$ solves a linear homogeneous ODE
with zero initial value and vanishes on $[0, 1]$ by Grönwall uniqueness, contradicting $t = 1/2$. -/
theorem not_exists_particleSolution_of_delta_pos (I : Fin 1 → ℝ) :
    ¬ ∃ x y : Fin 1 → ℝ → ℝ,
      (∀ i, x i 0 = (1 : ℝ) ∧ y i 0 = (0 : ℝ)) ∧
      IsParticleSolution blowupTestParams 1 I x y (Set.Icc 0 1) := by
  rintro ⟨x, y, hinit, hsol⟩
  rw [isParticleSolution_def] at hsol
  have hxderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (x 0) (x 0 t ^ 3) t := by
    intro t ht
    have hdx := (hsol t ht 0).1
    rw [particleDriftX_def, blowupTestParams_ξ, blowupTestParams_δ, blowupTestParams_ν,
      blowupTestParams_ε, blowupTestParams_μ, blowupTestParams_σ] at hdx
    have hdrift :
        0 * x 0 t + 1 * x 0 t ^ 3 + 0 * y 0 t + 0 * meanField 1 (fun j ↦ x j t) + 0 + 0 * I 0 =
          x 0 t ^ 3 := by
      ring
    rwa [hdrift] at hdx
  have hx_cont : ContinuousOn (x 0) (Set.Icc 0 1) :=
    fun t ht ↦ (hxderiv t ht).continuousAt.continuousWithinAt
  let h : ℝ → ℝ := fun t ↦ (1 - 2 * t) * x 0 t ^ 2 - 1
  let h' : ℝ → ℝ := fun t ↦ 2 * x 0 t ^ 2 * h t
  have hh0 : h 0 = 0 := by
    dsimp only [h]
    rw [(hinit 0).1]
    norm_num
  have hh_cont : ContinuousOn h (Set.Icc 0 1) :=
    ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
      (hx_cont.pow 2)).sub continuousOn_const
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun τ ↦ 1 - 2 * τ) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun τ ↦ x 0 τ ^ 2) (2 * x 0 t ^ 1 * x 0 t ^ 3) t :=
      (hxderiv t ht).pow 2
    have hprod :
        HasDerivAt (fun τ ↦ (1 - 2 * τ) * x 0 τ ^ 2 - 1)
          ((-2) * x 0 t ^ 2 + (1 - 2 * t) * (2 * x 0 t ^ 1 * x 0 t ^ 3)) t :=
      (h1.mul h2).sub_const 1
    have heq : (-2) * x 0 t ^ 2 + (1 - 2 * t) * (2 * x 0 t ^ 1 * x 0 t ^ 3) = h' t := by
      dsimp only [h', h]
      ring
    rwa [heq] at hprod
  have hcoef_cont : ContinuousOn (fun t ↦ 2 * x 0 t ^ 2) (Set.Icc 0 1) :=
    continuousOn_const.mul (hx_cont.pow 2)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoef_cont
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖h' t‖ ≤ K * ‖h t‖ := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    change ‖2 * x 0 t ^ 2 * h t‖ ≤ K * ‖h t‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK t ht_icc) (norm_nonneg _)
  have hh_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hh_cont (fun t ht ↦ (hh_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) hh0 hbound
  have h_half := hh_zero (1 / 2) (by norm_num)
  dsimp only [h] at h_half
  norm_num at h_half

/-! ### Erratum 2: Integrating-Factor Exponential Bound -/

private theorem quadratic_form_nonneg (a b : ℝ) : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
  calc a ^ 2 + a * b + b ^ 2
      = (a + b / 2) ^ 2 + 3 / 4 * b ^ 2 := by ring
    _ ≥ 0 := by positivity

/-- Counterexample showing that the integrating-factor bound
$\exp\bigl(\int_s^t (\xi + \delta (u(r)^2 + u(r)v(r) + v(r)^2))\,dr\bigr) \le \exp(\xi T)$
fails when $\xi < 0$, even for $\delta < 0$ and $0 \le s < t < T$: for
$(\xi, \delta, s, t, T) = (-1, -1, 0, 1, 2)$ and $u = v \equiv 0$, the integral equals $-1 > -2$. -/
theorem exp_integral_bound_negative_xi_counterexample :
    Real.exp ((-1 : ℝ) * 2) <
      Real.exp (∫ _r in (0 : ℝ)..1,
        ((-1 : ℝ) + (-1 : ℝ) * ((0 : ℝ) ^ 2 + 0 * 0 + 0 ^ 2))) := by
  have hint :
      (∫ _r in (0 : ℝ)..1, ((-1 : ℝ) + (-1 : ℝ) * ((0 : ℝ) ^ 2 + 0 * 0 + 0 ^ 2))) = -1 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hint, Real.exp_lt_exp]
  norm_num

/-- Strict-interior counterexample ($0 < s < t < T$) showing that
$\exp\bigl(\int_s^t (\xi + \delta (u(r)^2 + u(r)v(r) + v(r)^2))\,dr\bigr) \le \exp(\xi T)$
fails for $(\xi, \delta, s, t, T) = (-1, -1, 1/2, 1, 2)$ and $u = v \equiv 0$. -/
theorem exp_integral_bound_negative_xi_strict_counterexample :
    Real.exp ((-1 : ℝ) * 2) <
      Real.exp (∫ _r in (1 / 2 : ℝ)..1,
        ((-1 : ℝ) + (-1 : ℝ) * ((0 : ℝ) ^ 2 + 0 * 0 + 0 ^ 2))) := by
  have hint :
      (∫ _r in (1 / 2 : ℝ)..1,
        ((-1 : ℝ) + (-1 : ℝ) * ((0 : ℝ) ^ 2 + 0 * 0 + 0 ^ 2))) = -1 / 2 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hint, Real.exp_lt_exp]
  norm_num

/-- Repaired integrating-factor exponential bound: for all $\xi, \delta \in \mathbb{R}$ with
$\delta \le 0$, all $0 \le s \le t \le T$, and all continuous trajectories
$u, v : \mathbb{R} \to \mathbb{R}$,
$\exp\bigl(\int_s^t (\xi + \delta (u(r)^2 + u(r)v(r) + v(r)^2))\,dr\bigr) \le
\exp(\max(\xi, 0)\,T)$. -/
theorem exp_integral_bound_repaired (ξ δ : ℝ) (hδ : δ ≤ 0) (s t T : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (u v : ℝ → ℝ)
    (hu : Continuous u) (hv : Continuous v) :
    Real.exp (∫ r in s..t, (ξ + δ * (u r ^ 2 + u r * v r + v r ^ 2))) ≤
      Real.exp (max ξ 0 * T) := by
  rw [Real.exp_le_exp]
  have hcont : Continuous (fun r ↦ ξ + δ * (u r ^ 2 + u r * v r + v r ^ 2)) :=
    continuous_const.add
      (continuous_const.mul (((hu.pow 2).add (hu.mul hv)).add (hv.pow 2)))
  have hint :
      IntervalIntegrable (fun r ↦ ξ + δ * (u r ^ 2 + u r * v r + v r ^ 2)) volume s t :=
    hcont.intervalIntegrable s t
  have hpt : ∀ r : ℝ, ξ + δ * (u r ^ 2 + u r * v r + v r ^ 2) ≤ max ξ 0 := by
    intro r
    have hprod : δ * (u r ^ 2 + u r * v r + v r ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hδ (quadratic_form_nonneg (u r) (v r))
    linarith [le_max_left ξ 0]
  have hmono :
      (∫ r in s..t, (ξ + δ * (u r ^ 2 + u r * v r + v r ^ 2))) ≤ ∫ _r in s..t, max ξ 0 :=
    intervalIntegral.integral_mono_on hst hint intervalIntegrable_const fun r _ ↦ hpt r
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : (t - s) * max ξ 0 ≤ max ξ 0 * T := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (le_max_right ξ 0)
  exact hmono.trans hlen

end Papers.arxiv_2603_12878
