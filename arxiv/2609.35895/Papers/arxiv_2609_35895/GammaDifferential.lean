module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahouton Norbert Hounkonnou, "Generalized
   Charlier Recurrence Coefficients: Hankel Formulas, Laguerre--Freud Dynamics, and Painlevé V
   Connections", arXiv:2609.35895 (v1), https://arxiv.org/abs/2609.35895. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2609_35895.WeightMoments
public import Papers.arxiv_2609_35895.LaguerreFreud
public import Papers.arxiv_2609_35895.TodaPainleve

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Scalar Second-Order Nonlinear Differential Equation for `\gamma_n` (Appendix A)

Formalization of Appendix A (`\label{app:gamma-ode}`) of Hounkonnou (`arXiv:2609.35895v1`):
the general-`\alpha` Charlier weight `w(k) = \eta^k / ((\alpha + 1)_k k!)`, its `\alpha = 0`
specialization to `\rho_\mu`, the Euler operator `\vartheta_\eta = \eta \, d/d\eta`, elimination
of `\beta_n` in terms of `A_n = \vartheta_\eta \gamma_n / \gamma_n + n \eta / \gamma_n`, the
general-`\alpha` and `\alpha = 0, \eta = \mu` scalar second-order nonlinear ODEs satisfied by
`\gamma_n`, and compiling counterexamples + repairs for the two scaling typos in Appendix A.

## Main declarations

* `Papers.«arxiv-2609.35895».generalizedCharlierWeightParam`,
  `Papers.«arxiv-2609.35895».generalizedCharlierWeightParam_zero_eq`:
  general-`\alpha` Charlier weight and specialization to `\rho_\mu`.
* `Papers.«arxiv-2609.35895».eulerOp`:
  Euler differential operator `\vartheta_\eta f(\eta) = \eta f'(\eta)`.
* `Papers.«arxiv-2609.35895».app_beta_from_gamma`,
  `Papers.«arxiv-2609.35895».app_beta_from_gamma_specialized`:
  algebraic elimination of `\beta_n` in terms of `\gamma_n` and `\vartheta_\eta \gamma_n`.
* `Papers.«arxiv-2609.35895».app_gamma_second_order_general`,
  `Papers.«arxiv-2609.35895».app_gamma_second_order_specialized`,
  `Papers.«arxiv-2609.35895».app_expanded_euler_term`:
  general-`\alpha` and specialized scalar second-order nonlinear ODEs for `\gamma_n`.
* `Papers.«arxiv-2609.35895».app_beta_first_order_unscaled_counterexample`,
  `Papers.«arxiv-2609.35895».app_gamma_second_order_unhalved_counterexample`:
  counterexamples for the two Appendix A scaling omissions.

## Source correspondence

`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`
(`arXiv:2609.35895v1`):
`\label{app:gamma-ode}`, `\label{eq:app-generalized-charlier-weight}`,
`\label{eq:app-nu-one-specialization}`, `\label{eq:app-euler-operator}`,
`\label{eq:app-beta-first-order-system}`, `\label{eq:app-gamma-first-order-system}`,
`\label{eq:app-beta-from-gamma}`, `\label{eq:app-An-definition}`, `\label{eq:app-beta-An}`,
`\label{eq:app-gamma-second-order-general}`, `\label{eq:app-gamma-second-order-specialized}`,
`\label{eq:app-beta-from-gamma-specialized}`, `\label{eq:app-expanded-euler-term}`.

## Formalization notes

1. In `\eqref{eq:app-beta-first-order-system}`, a factor `\eta` is omitted in front of
   `(\alpha - n) n + (2 n - \alpha - \beta_n) \beta_n - \gamma_n`; see
   `app_beta_first_order_unscaled_counterexample` and `app_beta_first_order_specialized`.
2. In `\eqref{eq:app-gamma-second-order-general}` and
   `\eqref{eq:app-gamma-second-order-specialized}`,
   a factor `1 / 2` is omitted in front of `(n - \alpha - 1)(3 n - \alpha + 1)`; see
   `app_gamma_second_order_unhalved_counterexample` and `app_gamma_second_order_specialized`.
-/

public section

noncomputable section

open Finset Filter Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2609_35895

/-! ### Scalar nonlinear differential equation for `\gamma_n` (Appendix A) -/

/-- General-`\alpha` Charlier weight `w(k) = \eta^k / ((\alpha + 1)_k k!)`
(`\label{eq:app-generalized-charlier-weight}`). -/
@[expose] def generalizedCharlierWeightParam (α η : ℝ) (k : ℕ) : ℝ :=
  η ^ k / ((ascPochhammer ℝ k).eval (α + 1) * (k ! : ℝ))

theorem generalizedCharlierWeightParam_def (α η : ℝ) (k : ℕ) :
    generalizedCharlierWeightParam α η k =
      η ^ k / ((ascPochhammer ℝ k).eval (α + 1) * (k ! : ℝ)) :=
  rfl

/-- Specialization `\alpha = 0, \eta = \mu` recovers `\rho_\mu(k) = \mu^k / (k!)^2`
(`\label{eq:app-nu-one-specialization}`). -/
theorem generalizedCharlierWeightParam_zero_eq (μ : ℝ) (k : ℕ) :
    generalizedCharlierWeightParam 0 μ k = genCharlierWeight μ k := by
  rw [generalizedCharlierWeightParam_def, zero_add, ← twoParamCharlierWeight_def,
    twoParamCharlierWeight_one]

/-- Euler differential operator `\vartheta_\eta f(\eta) = \eta \frac{d}{d\eta} f(\eta)`
(`\label{eq:app-euler-operator}`). -/
@[expose] def eulerOp (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  η * deriv f η

theorem eulerOp_def (f : ℝ → ℝ) (η : ℝ) :
    eulerOp f η = η * deriv f η :=
  rfl

/-- Elimination of `\beta_n` in terms of
`A_n = \vartheta_\eta \gamma_n / \gamma_n + n \eta / \gamma_n`
(`\label{eq:app-beta-from-gamma}`, `\label{eq:app-An-definition}`, `\label{eq:app-beta-An}`). -/
theorem app_beta_from_gamma {η α : ℝ} {n : ℕ} {β γ : ℝ → ℝ}
    (hγ_ne : γ η ≠ 0)
    (hγ_eq : eulerOp γ η = (α - (n : ℝ) + 1 + 2 * β η) * γ η - (n : ℝ) * η) :
    β η = (1 / 2) * ((eulerOp γ η / γ η + (n : ℝ) * η / γ η) - α + (n : ℝ) - 1) := by
  field_simp [hγ_ne]
  linarith

/-- General-`\alpha` scalar second-order nonlinear ODE for `\gamma_n(\eta)`
(`\label{eq:app-gamma-second-order-general}`, with the exact factor `1 / 2` on the
constant term). -/
theorem app_gamma_second_order_general {η α : ℝ} (hη : η ≠ 0) {n : ℕ} {β γ : ℝ → ℝ}
    (hγ_diff : DifferentiableAt ℝ γ η) (hγ'_diff : DifferentiableAt ℝ (deriv γ) η)
    (hγ_ne : γ η ≠ 0) (hη_sub : η - γ η ≠ 0)
    (hγ_ev : ∀ᶠ t in 𝓝 η, eulerOp γ t = (α - (n : ℝ) + 1 + 2 * β t) * γ t - (n : ℝ) * t)
    (hβ_eq : eulerOp β η =
      (η ^ 2 + η * ((α - (n : ℝ)) * (n : ℝ) + (2 * (n : ℝ) - α - β η) * β η - γ η)) /
        (η - γ η) - γ η) :
    let A := fun t ↦ eulerOp γ t / γ t + (n : ℝ) * t / γ t
    (1 - γ η / η) * (eulerOp A η + 2 * γ η) + 2 * (γ η - η + ((n : ℝ) - α) * (n : ℝ)) =
      -(1 / 2) * (A η) ^ 2 + ((n : ℝ) + 1) * A η +
        (1 / 2) * ((n : ℝ) - α - 1) * (3 * (n : ℝ) - α + 1) := by
  intro A
  have hγ_cont : ContinuousAt γ η := hγ_diff.continuousAt
  have hβ_ev : ∀ᶠ t in 𝓝 η, β t = (1 / 2) * (A t - α + (n : ℝ) - 1) := by
    filter_upwards [hγ_ev, hγ_cont.eventually_ne hγ_ne] with t ht hγt
    exact app_beta_from_gamma hγt ht
  have hA_diff : DifferentiableAt ℝ A η := by
    have heul : DifferentiableAt ℝ (eulerOp γ) η := differentiableAt_id.mul hγ'_diff
    exact (heul.div hγ_diff hγ_ne).add
      ((differentiableAt_const (n : ℝ) |>.mul differentiableAt_id).div hγ_diff hγ_ne)
  have hβ_deriv : deriv β η = (1 / 2) * deriv A η := by
    have h1 : deriv (fun t ↦ (1 / 2) * (A t - α + (n : ℝ) - 1)) η = (1 / 2) * deriv A η := by
      have hd := (hasDerivAt_const η (1 / 2 : ℝ)).mul
        (((hA_diff.hasDerivAt.sub (hasDerivAt_const η α)).add
          (hasDerivAt_const η (n : ℝ))).sub (hasDerivAt_const η (1 : ℝ)))
      convert hd.deriv using 1
      simp
    rw [Filter.EventuallyEq.deriv_eq hβ_ev, h1]
  have hβ_η : β η = (1 / 2) * (A η - α + (n : ℝ) - 1) := hβ_ev.self_of_nhds
  have heul_β : eulerOp β η = (1 / 2) * eulerOp A η := by
    simp only [eulerOp, hβ_deriv]
    ring
  rw [heul_β, hβ_η] at hβ_eq
  have hcleared :
      (η - γ η) * ((1 / 2) * eulerOp A η + γ η) =
        η ^ 2 + η * ((α - (n : ℝ)) * (n : ℝ) +
          (2 * (n : ℝ) - α - (1 / 2) * (A η - α + (n : ℝ) - 1)) *
            ((1 / 2) * (A η - α + (n : ℝ) - 1)) - γ η) := by
    have hβ_eq' : (1 / 2) * eulerOp A η + γ η =
        (η ^ 2 + η * ((α - (n : ℝ)) * (n : ℝ) +
          (2 * (n : ℝ) - α - (1 / 2) * (A η - α + (n : ℝ) - 1)) *
            ((1 / 2) * (A η - α + (n : ℝ) - 1)) - γ η)) /
          (η - γ η) := by
      linarith
    rw [eq_div_iff hη_sub] at hβ_eq'
    linarith
  have hmul_η : η * (1 - γ η / η) = η - γ η := by
    field_simp [hη]
  apply mul_left_cancel₀ hη
  linear_combination 2 * hcleared + (eulerOp A η + 2 * γ η) * hmul_η

private lemma bessel_series_tail_bound :
    ∑' m : ℕ, (2 : ℝ) ^ (m + 4) / (((m + 4)! : ℝ) ^ 2) ≤ (1 / 36 : ℝ) * (25 / 23 : ℝ) := by
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 36 : ℝ) * ((2 / 25 : ℝ) ^ m))
      ((1 / 36 : ℝ) * (1 - 2 / 25 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 36 : ℝ)
  have hgeom_val : (1 / 36 : ℝ) * (1 - 2 / 25 : ℝ)⁻¹ = (1 / 36 : ℝ) * (25 / 23 : ℝ) := by norm_num
  rw [hgeom_val] at hgeom
  have hsumm : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 4) / (((m + 4)! : ℝ) ^ 2) := by
    have h := (summable_pow_mul_genCharlierWeight 2 0).comp_injective
      (fun a b (hab : a + 4 = b + 4) ↦ Nat.add_right_cancel hab)
    simpa [genCharlierWeight_def, Function.comp_def] using h
  have hfac : ∀ m : ℕ, (24 : ℝ) * (5 : ℝ) ^ m ≤ ((m + 4)! : ℝ) := by
    intro m
    induction m with
    | zero => norm_num [Nat.factorial]
    | succ k ih =>
      rw [Nat.add_right_comm, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hk : (5 : ℝ) ≤ ((k + 4 + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) k]
  refine hsumm.tsum_le_of_sum_le fun s ↦ ?_
  calc
    ∑ m ∈ s, (2 : ℝ) ^ (m + 4) / (((m + 4)! : ℝ) ^ 2)
      ≤ ∑ m ∈ s, (1 / 36 : ℝ) * ((2 / 25 : ℝ) ^ m) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hfac_sq : (576 : ℝ) * (25 : ℝ) ^ m ≤ (((m + 4)! : ℝ) ^ 2) := by
          have hsq : ((24 : ℝ) * (5 : ℝ) ^ m) ^ 2 ≤ (((m + 4)! : ℝ) ^ 2) :=
            pow_le_pow_left₀ (by positivity) (hfac m) 2
          have h25 : ((5 : ℝ) ^ m) ^ 2 = (25 : ℝ) ^ m := by
            rw [← pow_mul, mul_comm m 2, pow_mul]
            norm_num
          calc
            (576 : ℝ) * (25 : ℝ) ^ m = ((24 : ℝ) * (5 : ℝ) ^ m) ^ 2 := by
              rw [mul_pow, h25]
              norm_num
            _ ≤ (((m + 4)! : ℝ) ^ 2) := hsq
        rw [div_le_iff₀ (by positivity)]
        calc
          (2 : ℝ) ^ (m + 4) = 16 * (2 : ℝ) ^ m := by rw [pow_add]; ring
          _ = (1 / 36 : ℝ) * ((2 / 25 : ℝ) ^ m) * ((576 : ℝ) * (25 : ℝ) ^ m) := by
            rw [div_pow]
            field_simp
            norm_num
          _ ≤ (1 / 36 : ℝ) * ((2 / 25 : ℝ) ^ m) * (((m + 4)! : ℝ) ^ 2) := by
            gcongr
    _ ≤ ∑' m : ℕ, (1 / 36 : ℝ) * ((2 / 25 : ℝ) ^ m) :=
      hgeom.summable.sum_le_tsum s (fun m _ ↦ by positivity)
    _ = (1 / 36 : ℝ) * (25 / 23 : ℝ) := hgeom.tsum_eq

/-- At `\mu = 2`, `\beta_0(2) > 1` (so `\beta_0(2)^2 \ne 1`). -/
theorem one_lt_betaCoeff_two_zero : 1 < betaCoeff 2 0 := by
  have hM0_pos : 0 < genCharlierMoment 2 0 := genCharlierMoment_zero_pos two_pos
  rw [betaCoeff_zero_eq_moment_div, one_lt_div hM0_pos]
  have hM1_ge : (14 / 3 : ℝ) ≤ genCharlierMoment 2 1 := by
    rw [genCharlierMoment_def]
    have hsum := (summable_pow_mul_genCharlierWeight 2 1).sum_le_tsum (Finset.range 4)
      (fun k _ ↦ by
        have := genCharlierWeight_nonneg (by norm_num : (0 : ℝ) ≤ 2) k
        positivity)
    have h4 : ∑ k ∈ Finset.range 4, (k : ℝ) ^ 1 * genCharlierWeight 2 k = 14 / 3 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        genCharlierWeight_def, Nat.factorial]
      norm_num
    linarith
  have hM0_le : genCharlierMoment 2 0 ≤ 38 / 9 + (1 / 36 : ℝ) * (25 / 23 : ℝ) := by
    rw [genCharlierMoment_def, ← (summable_pow_mul_genCharlierWeight 2 0).sum_add_tsum_nat_add 4]
    have h4 : ∑ k ∈ Finset.range 4, (k : ℝ) ^ 0 * genCharlierWeight 2 k = 38 / 9 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        genCharlierWeight_def, Nat.factorial]
      norm_num
    have htail : ∑' m : ℕ, ((m + 4 : ℕ) : ℝ) ^ 0 * genCharlierWeight 2 (m + 4) =
        ∑' m : ℕ, (2 : ℝ) ^ (m + 4) / (((m + 4)! : ℝ) ^ 2) := by
      congr 1 with m
      simp [genCharlierWeight_def]
    rw [h4, htail]
    linarith [bessel_series_tail_bound]
  linarith

/-- Counterexample showing that the literal unscaled equation
`\eqref{eq:app-beta-first-order-system}` without the factor `\eta` in the numerator is false
at `\alpha = 0, \eta = \mu = 2, n = 0`. -/
theorem app_beta_first_order_unscaled_counterexample :
    eulerOp (fun t ↦ betaCoeff t 0) 2 ≠
      ((2 : ℝ) ^ 2 + (0 - (0 : ℕ)) * (0 : ℕ) +
        (2 * (0 : ℕ) - 0 - betaCoeff 2 0) * betaCoeff 2 0 - gammaCoeff 2 1) /
        (2 - gammaCoeff 2 1) - gammaCoeff 2 1 := by
  have hμ : (0 : ℝ) < 2 := two_pos
  have heul : eulerOp (fun t ↦ betaCoeff t 0) 2 = gammaCoeff 2 1 := by
    rw [eulerOp_def, toda_beta hμ 0, gammaCoeff_zero, sub_zero]
  have hγ1 : gammaCoeff 2 1 = 2 - (betaCoeff 2 0) ^ 2 := gammaCoeff_one_eq_sub_sq hμ
  have hβ0_gt : 1 < betaCoeff 2 0 := one_lt_betaCoeff_two_zero
  have hden : 2 - gammaCoeff 2 1 ≠ 0 := by linarith [gammaCoeff_lt_mu hμ le_rfl]
  intro h
  rw [heul, hγ1] at h
  simp only [Nat.cast_zero, sub_zero, zero_sub, mul_zero, add_zero] at h
  have hden' : 2 - (2 - betaCoeff 2 0 ^ 2) ≠ 0 := by
    rw [← hγ1]
    exact hden
  have h' : (2 - betaCoeff 2 0 ^ 2) + (2 - betaCoeff 2 0 ^ 2) =
      (2 ^ 2 + (-betaCoeff 2 0) * betaCoeff 2 0 - (2 - betaCoeff 2 0 ^ 2)) /
        (2 - (2 - betaCoeff 2 0 ^ 2)) := by
    linarith
  rw [eq_div_iff hden'] at h'
  have hsq : (betaCoeff 2 0 ^ 2 - 1) ^ 2 = 0 := by linarith
  have h1 : betaCoeff 2 0 ^ 2 = 1 := by nlinarith
  nlinarith

/-- Specialized first-order Laguerre--Freud–Toda system for `(\beta_n, \gamma_n)` at
`\alpha = 0, \eta = \mu > 0` (repaired `\eqref{eq:app-beta-first-order-system}` and
`\eqref{eq:app-gamma-first-order-system}`). -/
theorem app_beta_first_order_specialized {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    eulerOp (fun t ↦ betaCoeff t n) μ =
      (μ ^ 2 + μ * ((0 - (n : ℝ)) * (n : ℝ) +
        (2 * (n : ℝ) - 0 - betaCoeff μ n) * betaCoeff μ n - gammaCoeff μ n)) /
        (μ - gammaCoeff μ n) - gammaCoeff μ n := by
  have hden : μ - gammaCoeff μ n ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [gammaCoeff_zero, hμ.ne']
    · linarith [gammaCoeff_lt_mu hμ hn]
  rw [eulerOp_def, toda_beta hμ n, eq_sub_iff_add_eq, eq_div_iff hden]
  have hlf2 := laguerre_freud_second hμ n
  linear_combination -hlf2

theorem app_gamma_first_order_specialized {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    eulerOp (fun t ↦ gammaCoeff t n) μ =
      (0 - (n : ℝ) + 1 + 2 * betaCoeff μ n) * gammaCoeff μ n - (n : ℝ) * μ := by
  rw [eulerOp_def, eulerDeriv_gammaCoeff_eq hμ n]
  ring

/-- Reconstruction of `\beta_n(\mu)` from `\gamma_n(\mu)`
(`\label{eq:app-beta-from-gamma-specialized}`). -/
theorem app_beta_from_gamma_specialized {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    betaCoeff μ n =
      (1 / 2) *
        (μ * deriv (fun t ↦ gammaCoeff t n) μ / gammaCoeff μ n +
          (n : ℝ) * μ / gammaCoeff μ n + (n : ℝ) - 1) := by
  have h := app_beta_from_gamma (α := 0) (η := μ) (n := n)
    (β := fun t ↦ betaCoeff t n) (γ := fun t ↦ gammaCoeff t n)
    (gammaCoeff_pos hμ hn).ne' (app_gamma_first_order_specialized hμ n)
  rw [eulerOp_def] at h
  linarith

/-- Expanded Euler derivative identity (`\label{eq:app-expanded-euler-term}`). -/
theorem app_expanded_euler_term {μ : ℝ} (n : ℕ) {g : ℝ → ℝ}
    (hg_diff : DifferentiableAt ℝ g μ) (hg'_diff : DifferentiableAt ℝ (deriv g) μ)
    (hg_ne : g μ ≠ 0) :
    eulerOp (fun t ↦ eulerOp g t / g t + (n : ℝ) * t / g t) μ =
      (μ * deriv g μ + μ ^ 2 * deriv (deriv g) μ + (n : ℝ) * μ) / g μ -
        μ ^ 2 * deriv g μ * (deriv g μ + (n : ℝ)) / (g μ) ^ 2 := by
  have hnum_hd : HasDerivAt (fun t ↦ eulerOp g t + (n : ℝ) * t)
      (1 * deriv g μ + μ * deriv (deriv g) μ + (n : ℝ) * 1) μ := by
    have h1 : HasDerivAt (fun t ↦ eulerOp g t) (1 * deriv g μ + μ * deriv (deriv g) μ) μ :=
      (hasDerivAt_id μ).mul hg'_diff.hasDerivAt
    have h2 : HasDerivAt (fun t ↦ (n : ℝ) * t) ((n : ℝ) * 1) μ :=
      (hasDerivAt_id μ).const_mul (n : ℝ)
    exact h1.add h2
  have hrew : (fun t ↦ eulerOp g t / g t + (n : ℝ) * t / g t) =
      fun t ↦ (eulerOp g t + (n : ℝ) * t) / g t := by
    ext t
    rw [add_div]
  have hq : HasDerivAt (fun t ↦ (eulerOp g t + (n : ℝ) * t) / g t)
      (((1 * deriv g μ + μ * deriv (deriv g) μ + (n : ℝ) * 1) * g μ -
        (eulerOp g μ + (n : ℝ) * μ) * deriv g μ) / (g μ) ^ 2) μ :=
    hnum_hd.div hg_diff.hasDerivAt hg_ne
  rw [eulerOp_def, hrew, hq.deriv]
  simp only [eulerOp_def]
  field_simp [hg_ne]

/-- Specialized scalar second-order nonlinear ODE satisfied by `g(\mu) = \gamma_n(\mu)`
(`\label{eq:app-gamma-second-order-specialized}`, with the exact factor `1 / 2` on
`(n - 1)(3 n + 1)`). -/
theorem app_gamma_second_order_specialized {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    let g := fun t ↦ gammaCoeff t n
    let A := fun t ↦ eulerOp g t / g t + (n : ℝ) * t / g t
    (1 - g μ / μ) * (eulerOp A μ + 2 * g μ) + 2 * (g μ - μ + (n : ℝ) ^ 2) =
      -(1 / 2) * (A μ) ^ 2 + ((n : ℝ) + 1) * A μ +
        (1 / 2) * ((n : ℝ) - 1) * (3 * (n : ℝ) + 1) := by
  intro g A
  have h := app_gamma_second_order_general (η := μ) (α := 0) hμ.ne' (n := n)
    (β := fun t ↦ betaCoeff t n) (γ := fun t ↦ gammaCoeff t n)
    (differentiableAt_gammaCoeff hμ n) (differentiableAt_deriv_gammaCoeff hμ n)
    (gammaCoeff_pos hμ hn).ne' (by linarith [gammaCoeff_lt_mu hμ hn])
    (by filter_upwards [Ioi_mem_nhds hμ] with t ht using app_gamma_first_order_specialized ht n)
    (app_beta_first_order_specialized hμ n)
  simp only [sub_zero, sq] at h ⊢
  exact h

/-- Counterexample at `n = 2, \mu = 1` showing that omitting the `1 / 2` factor in front of
`(n - 1)(3 n + 1)` in `\eqref{eq:app-gamma-second-order-specialized}` yields `7 \ne 7 / 2`. -/
theorem app_gamma_second_order_unhalved_counterexample :
    let g := fun t ↦ gammaCoeff t 2
    let A := fun t ↦ eulerOp g t / g t + (2 : ℝ) * t / g t
    (1 - g 1 / 1) * (eulerOp A 1 + 2 * g 1) + 2 * (g 1 - 1 + (2 : ℝ) ^ 2) ≠
      -(1 / 2) * (A 1) ^ 2 + ((2 : ℝ) + 1) * A 1 + ((2 : ℝ) - 1) * (3 * (2 : ℝ) + 1) := by
  have h := app_gamma_second_order_specialized one_pos (by norm_num : 1 ≤ 2)
  dsimp only at h ⊢
  norm_num at h ⊢
  linarith

end Papers.arxiv_2609_35895
