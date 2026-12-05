module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Abakar A. Mahamat, and
   Idriss Tondji, "Accelerated Exact Recovery from Noisy Data via Averaging and Noise-Aware
   Adaptive Bregman-Kaczmarz", arXiv:2607.16003 (v1), https://arxiv.org/abs/2607.16003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2607_16003.SpectralAndWeights

/-!
# Adaptive Step-Size Sequence, Lambert-$W_0$ Bound, Asymptotic Regimes, and Estimators

Formalization of the deterministic adaptive auxiliary sequence `(\beta_k)` and step size
`(\eta_k)`, batch-size monotonicity of the scaled rate bound, Lambert-$W_0$ forward-Euler upper
bound, vanishing-noise and late-iteration asymptotic regimes, over-relaxation step-size remarks,
and heuristic hyperparameter estimators from Lionel Tondji, Abakar A. Mahamat, and Idriss Tondji,
*Accelerated Exact Recovery from Noisy Data via Averaging and Noise-Aware Adaptive
Bregman-Kaczmarz* (`arXiv:2607.16003v1`).

## Main declarations

- **Adaptive sequence**: `Papers.arxiv_2607_16003.betaSeq`, `Papers.arxiv_2607_16003.betaSeq_def`,
  `Papers.arxiv_2607_16003.betaSeq_zero`, `Papers.arxiv_2607_16003.betaSeq_succ`,
  `Papers.arxiv_2607_16003.etaOpt`, `Papers.arxiv_2607_16003.etaOpt_def`,
  `Papers.arxiv_2607_16003.betaSeq_succ_eq_etaOpt`, `Papers.arxiv_2607_16003.hSeq`,
  `Papers.arxiv_2607_16003.hSeq_def`, `Papers.arxiv_2607_16003.betaSeq_nonneg`,
  `Papers.arxiv_2607_16003.betaSeq_pos`, `Papers.arxiv_2607_16003.betaSeq_zero_init`,
  `Papers.arxiv_2607_16003.etaOpt_nonneg`, `Papers.arxiv_2607_16003.etaOpt_pos`,
  `Papers.arxiv_2607_16003.etaOpt_lt_inv_two_mul`, `Papers.arxiv_2607_16003.etaOpt_lt_inv`,
  `Papers.arxiv_2607_16003.one_sub_mul_etaOpt_nonneg`,
  `Papers.arxiv_2607_16003.betaSeq_succ_eq_quad`, `Papers.arxiv_2607_16003.betaSeq_strictAnti`,
  `Papers.arxiv_2607_16003.betaSeq_antitone`, `Papers.arxiv_2607_16003.tendsto_betaSeq_zero`.
- **Parameter & batch monotonicity**: `Papers.arxiv_2607_16003.betaSeq_mono_init`,
  `Papers.arxiv_2607_16003.betaSeq_mono_spectral`,
  `Papers.arxiv_2607_16003.div_tau_mul_betaSeq_mono`,
  `Papers.arxiv_2607_16003.hSeq_mono_batch_of_antitone`,
  `Papers.arxiv_2607_16003.hSeq_mono_batch_upperBound`,
  `Papers.arxiv_2607_16003.hSeq_mono_batch_noiseOpt`.
- **Lambert-$W_0$ bound**: `Papers.arxiv_2607_16003.lambertC0`,
  `Papers.arxiv_2607_16003.lambertC0_def`, `Papers.arxiv_2607_16003.lambertBetaBound`,
  `Papers.arxiv_2607_16003.lambertBetaBound_def`, `Papers.arxiv_2607_16003.lambertHBound`,
  `Papers.arxiv_2607_16003.lambertHBound_def`,
  `Papers.arxiv_2607_16003.betaSeq_lt_lambertBetaBound_of_pos`,
  `Papers.arxiv_2607_16003.betaSeq_le_lambertBetaBound`,
  `Papers.arxiv_2607_16003.hSeq_le_lambertBound`.
- **Vanishing-noise asymptotics (`\delta \to 0^+`)**: `Papers.arxiv_2607_16003.hVanishing`,
  `Papers.arxiv_2607_16003.hVanishing_def`, `Papers.arxiv_2607_16003.hVanishing_sub_le`,
  `Papers.arxiv_2607_16003.hVanishing_sub_isBigO`, `Papers.arxiv_2607_16003.tendsto_hVanishing`,
  `Papers.arxiv_2607_16003.hVanishing_eventually_le_exp`,
  `Papers.arxiv_2607_16003.lambertHBound_vanishing_sub_isBigO`,
  `Papers.arxiv_2607_16003.tendsto_lambertHBound_vanishing`,
  `Papers.arxiv_2607_16003.tendsto_etaOpt_vanishing_zero`,
  `Papers.arxiv_2607_16003.tendsto_etaOpt_vanishing`,
  `Papers.arxiv_2607_16003.tendsto_etaOpt_vanishing_boundary`,
  `Papers.arxiv_2607_16003.hVanishing_uniform_sub_isBigO`,
  `Papers.arxiv_2607_16003.hVanishing_uniform_eventually_le_exp`,
  `Papers.arxiv_2607_16003.hVanishing_noiseOpt_sub_isBigO`,
  `Papers.arxiv_2607_16003.hVanishing_noiseOpt_eventually_le_exp`.
- **Late-iteration asymptotics & over-relaxation (`k \to \infty`)**:
  `Papers.arxiv_2607_16003.betaSeq_sub_isBigO`,
  `Papers.arxiv_2607_16003.betaSeq_div_sub_one_eventually_le`,
  `Papers.arxiv_2607_16003.hSeq_div_sub_one_eventually_le`,
  `Papers.arxiv_2607_16003.hSeq_uniform_div_sub_one_eventually_le`,
  `Papers.arxiv_2607_16003.hSeq_noiseOpt_div_sub_one_eventually_le`,
  `Papers.arxiv_2607_16003.etaOpt_div_sub_one_eventually_le`,
  `Papers.arxiv_2607_16003.etaOpt_isEquivalent`,
  `Papers.arxiv_2607_16003.one_lt_inv_two_mul_of_lt_half`,
  `Papers.arxiv_2607_16003.two_lt_inv_two_mul_of_lt_quarter`,
  `Papers.arxiv_2607_16003.inv_two_mul_specMax_uniform_one`,
  `Papers.arxiv_2607_16003.two_lt_inv_two_mul_specMax_uniform`.
- **Heuristic estimators**: `Papers.arxiv_2607_16003.gammaTilde`,
  `Papers.arxiv_2607_16003.gammaTilde_def`, `Papers.arxiv_2607_16003.beta0Tilde`,
  `Papers.arxiv_2607_16003.beta0Tilde_def`, `Papers.arxiv_2607_16003.gammaTilde_eq_of_geometric`,
  `Papers.arxiv_2607_16003.beta0Tilde_eq_of_plateau`,
  `Papers.arxiv_2607_16003.beta0Tilde_eq_of_plateau_val`,
  `Papers.arxiv_2607_16003.geometric_recurrence_unroll`,
  `Papers.arxiv_2607_16003.geometric_recurrence_unroll_constStep`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2607.16003v1`):
- Sections 2.2–2.3 (`\label{eq:etaopt}`, `\label{thm:main}`, `\label{prop:taumono}`(2)–(3),
  Remark `(iii)`) and Appendix D (`\label{app:thm-proof}` Steps 3–4): Section 1 declarations.
- Section 2.5 (`\label{cor:asymp}`, `\label{rem:regimes}`) and Appendix E
  (`\label{sec:app-cor-asymp}`): Sections 2 and 3 declarations.
- Section 2.6 (`\label{sec:hyper}`, `\label{gamma-tilde}`, `\label{beta_0_tilde}`): Section 4
  declarations.

## Formalization notes

Four statement and derivation discrepancies in `arXiv:2607.16003v1`:
1. `\label{cor:asymp}` (line 427) writes `=` for the Lambert-$W_0$ formula of `h(k)`, whereas the
   forward-Euler comparison gives `≤` (`hSeq_le_lambertBound`), with strict `<` for `k ≥ 1`
   (`betaSeq_lt_lambertBetaBound_of_pos`, witnessed at `k = 1` in `WitnessesAndErrata.lean`);
   Appendix E (line 1429) omits `\gamma` in the exponent inside `W_0`.
2. `\label{cor:asymp}`(1) (lines 433–438) and Appendix E (lines 1453, 1477) replace `h(k)` by
   `lambertHBound`, giving leading term `‖A‖_F^2 exp(-\alpha \gamma k / (4 \sigma_{\max}(T))) D_f`
   (`lambertHBound_vanishing_sub_isBigO`), whereas the exact limit of `hVanishing` as
   `\delta \to 0^+` is `‖A‖_F^2 (1 - \alpha \gamma / (4 \sigma_{\max}(T)))^k D_f + O(\delta)`
   (`hVanishing_sub_isBigO`), bounded above by the exponential (`hVanishing_eventually_le_exp`).
3. `\label{cor:asymp}`(1) (line 439) claims `\eta_k \to 1 / (2 \sigma_{\max}(T))`, which holds for
   all `k` under `\alpha \gamma < 4 U` (`tendsto_etaOpt_vanishing`) and at `k = 0` under
   `\alpha \gamma \le 4 U` (`tendsto_etaOpt_vanishing_zero`), while on `\alpha \gamma = 4 U` it
   converges to `1 / (2 U (k + 1))` (`tendsto_etaOpt_vanishing_boundary`).
4. `\label{sec:hyper}` (line 474) writes `N_1 \le j < N` in prose while `\label{beta_0_tilde}`
   (line 480) sums over `N - N_1 \le j < N`, and Appendix E (line 1463) omits one factor `\alpha`
   in `\beta_0` for optimal weights (using `\alpha^2` in line 1468).
-/

@[expose] public section

open Asymptotics Filter Set Topology
open scoped Asymptotics Matrix Topology

namespace Papers.arxiv_2607_16003

/-! ### 1. Adaptive Sequence `betaSeq`, `etaOpt`, and `hSeq` -/

section AdaptiveSequence

/-- Deterministic adaptive auxiliary sequence `\beta_k` from `\label{eq:etaopt}`:
`\beta_0 = \beta_0`, `\beta_{k+1} = \beta_k (1 - \alpha \gamma \eta_k / 2)` where
`\eta_k = \alpha \gamma \beta_k / (1 + 2 \alpha \gamma U \beta_k)`. -/
noncomputable def betaSeq (α γ U β₀ : ℝ) : ℕ → ℝ :=
  Nat.rec β₀ fun _ b ↦
    b * (1 - α * γ * (α * γ * b / (1 + 2 * α * γ * U * b)) / 2)

/-- Definitional formula for `Papers.arxiv_2607_16003.betaSeq`. -/
theorem betaSeq_def (α γ U β₀ : ℝ) :
    betaSeq α γ U β₀ =
      Nat.rec β₀ fun _ b ↦
        b * (1 - α * γ * (α * γ * b / (1 + 2 * α * γ * U * b)) / 2) :=
  rfl

/-- Initial value `betaSeq α γ U β₀ 0 = β₀`. -/
@[simp, grind =]
theorem betaSeq_zero (α γ U β₀ : ℝ) : betaSeq α γ U β₀ 0 = β₀ := rfl

/-- Recurrence relation for `Papers.arxiv_2607_16003.betaSeq` at `k + 1`. -/
theorem betaSeq_succ (α γ U β₀ : ℝ) (k : ℕ) :
    betaSeq α γ U β₀ (k + 1) =
      betaSeq α γ U β₀ k *
        (1 - α * γ * (α * γ * betaSeq α γ U β₀ k /
          (1 + 2 * α * γ * U * betaSeq α γ U β₀ k)) / 2) := rfl

/-- Adaptive step size `\eta_k = \alpha \gamma \beta_k / (1 + 2 \alpha \gamma U \beta_k)`
from `\label{eq:etaopt}`. -/
noncomputable def etaOpt (α γ U β₀ : ℝ) (k : ℕ) : ℝ :=
  α * γ * betaSeq α γ U β₀ k / (1 + 2 * α * γ * U * betaSeq α γ U β₀ k)

/-- Definitional formula for `Papers.arxiv_2607_16003.etaOpt`. -/
theorem etaOpt_def (α γ U β₀ : ℝ) (k : ℕ) :
    etaOpt α γ U β₀ k =
      α * γ * betaSeq α γ U β₀ k / (1 + 2 * α * γ * U * betaSeq α γ U β₀ k) := rfl

/-- Recurrence relation of `Papers.arxiv_2607_16003.betaSeq` via `Papers.arxiv_2607_16003.etaOpt`:
`\beta_{k+1} = \beta_k (1 - \alpha \gamma \eta_k / 2)`. -/
theorem betaSeq_succ_eq_etaOpt (α γ U β₀ : ℝ) (k : ℕ) :
    betaSeq α γ U β₀ (k + 1) = betaSeq α γ U β₀ k * (1 - α * γ * etaOpt α γ U β₀ k / 2) :=
  rfl

/-- Scaled convergence-bound sequence `h(k) = \alpha \mathrm{Tr}(W \Sigma) \beta_k / \tau`
from `\label{sec:asymp}`. -/
noncomputable def hSeq (α γ U β₀ trWSigma : ℝ) (τ : ℕ) (k : ℕ) : ℝ :=
  α * trWSigma * betaSeq α γ U β₀ k / (τ : ℝ)

/-- Definitional formula for `Papers.arxiv_2607_16003.hSeq`. -/
theorem hSeq_def (α γ U β₀ trWSigma : ℝ) (τ : ℕ) (k : ℕ) :
    hSeq α γ U β₀ trWSigma τ k = α * trWSigma * betaSeq α γ U β₀ k / (τ : ℝ) :=
  rfl

private lemma one_sub_step_eq_div {α γ U b : ℝ} (hden : 1 + 2 * α * γ * U * b ≠ 0) :
    1 - α * γ * (α * γ * b / (1 + 2 * α * γ * U * b)) / 2 =
      (1 + α * γ * (4 * U - α * γ) * b / 2) / (1 + 2 * α * γ * U * b) := by
  rw [eq_div_iff hden, sub_mul, one_mul]
  calc
    1 + 2 * α * γ * U * b - α * γ * (α * γ * b / (1 + 2 * α * γ * U * b)) / 2 *
        (1 + 2 * α * γ * U * b)
      = 1 + 2 * α * γ * U * b - (α * γ / 2) *
          (α * γ * b / (1 + 2 * α * γ * U * b) * (1 + 2 * α * γ * U * b)) := by ring
    _ = 1 + 2 * α * γ * U * b - (α * γ / 2) * (α * γ * b) := by
          rw [div_mul_cancel₀ _ hden]
    _ = 1 + α * γ * (4 * U - α * γ) * b / 2 := by ring

private lemma one_sub_step_pos {α γ U b : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hb : 0 ≤ b) :
    0 < 1 - α * γ * (α * γ * b / (1 + 2 * α * γ * U * b)) / 2 := by
  have hden : 0 < 1 + 2 * α * γ * U * b := by positivity
  rw [one_sub_step_eq_div hden.ne']
  have hsub : 0 ≤ 4 * U - α * γ := sub_nonneg.mpr hαγ
  exact div_pos (by positivity) hden

/-- For `0 < \alpha`, `0 < \gamma`, `0 < U`, `\alpha \gamma \le 4 U`, and `0 \le \beta_0`, every
term `betaSeq α γ U β₀ k` is nonnegative. -/
theorem betaSeq_nonneg {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 ≤ β₀) (k : ℕ) :
    0 ≤ betaSeq α γ U β₀ k := by
  induction k with
  | zero => simpa using hβ₀
  | succ k ih => rw [betaSeq_succ]; exact mul_nonneg ih (one_sub_step_pos hα hγ hU hαγ ih).le

/-- For `0 < \alpha`, `0 < \gamma`, `0 < U`, `\alpha \gamma \le 4 U`, and `0 < \beta_0`, every
term `betaSeq α γ U β₀ k` is strictly positive. -/
theorem betaSeq_pos {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    0 < betaSeq α γ U β₀ k := by
  induction k with
  | zero => simpa using hβ₀
  | succ k ih => rw [betaSeq_succ]; exact mul_pos ih (one_sub_step_pos hα hγ hU hαγ ih.le)

/-- When `\beta_0 = 0`, `betaSeq α γ U 0 k = 0` for all `k`. -/
@[simp, grind =]
theorem betaSeq_zero_init (α γ U : ℝ) (k : ℕ) : betaSeq α γ U 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [betaSeq_succ, ih]

/-- For `0 < \alpha`, `0 < \gamma`, `0 < U`, `\alpha \gamma \le 4 U`, and `0 \le \beta_0`, every
adaptive step `etaOpt α γ U β₀ k` is nonnegative. -/
theorem etaOpt_nonneg {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 ≤ β₀) (k : ℕ) :
    0 ≤ etaOpt α γ U β₀ k := by
  have hbk := betaSeq_nonneg hα hγ hU hαγ hβ₀ k
  rw [etaOpt_def]; positivity

/-- For `0 < \alpha`, `0 < \gamma`, `0 < U`, `\alpha \gamma \le 4 U`, and `0 < \beta_0`, every
adaptive step `etaOpt α γ U β₀ k` is strictly positive. -/
theorem etaOpt_pos {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    0 < etaOpt α γ U β₀ k := by
  have hbk := betaSeq_pos hα hγ hU hαγ hβ₀ k
  rw [etaOpt_def]; positivity

/-- Step-size upper bound `etaOpt α γ U β₀ k < 1 / (2 * U)`. -/
theorem etaOpt_lt_inv_two_mul {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 ≤ β₀) (k : ℕ) :
    etaOpt α γ U β₀ k < 1 / (2 * U) := by
  have hbk := betaSeq_nonneg hα hγ hU hαγ hβ₀ k
  rw [etaOpt_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Step 3 admissibility: `etaOpt α γ U β₀ k < 1 / U`. -/
theorem etaOpt_lt_inv {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 ≤ β₀) (k : ℕ) :
    etaOpt α γ U β₀ k < 1 / U :=
  (etaOpt_lt_inv_two_mul hα hγ hU hαγ hβ₀ k).trans
    (by rw [div_lt_div_iff₀ (by positivity) hU]; linarith)

/-- Nonnegativity of `1 - \gamma \alpha \eta_k (1 - \eta_k U)` under `\alpha \gamma \le 4 U`. -/
theorem one_sub_mul_etaOpt_nonneg {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 ≤ β₀) (k : ℕ) :
    0 ≤ 1 - γ * α * etaOpt α γ U β₀ k * (1 - etaOpt α γ U β₀ k * U) := by
  set e : ℝ := etaOpt α γ U β₀ k
  have he_nn := etaOpt_nonneg hα hγ hU hαγ hβ₀ k
  have he_lt := etaOpt_lt_inv_two_mul hα hγ hU hαγ hβ₀ k
  have h1eU : 0 ≤ 1 - e * U := by
    have hmul : e * U < 1 / 2 := by
      have h' := mul_lt_mul_of_pos_right he_lt hU
      linarith [show (1 / (2 * U)) * U = 1 / 2 by field_simp]
    linarith
  have hbound : γ * α * e * (1 - e * U) ≤ 4 * U * (e * (1 - e * U)) := by
    have hga : γ * α ≤ 4 * U := by linarith
    nlinarith [mul_nonneg he_nn h1eU]
  have hsq : 1 - 4 * U * (e * (1 - e * U)) = (1 - 2 * U * e) ^ 2 := by ring
  linarith [sq_nonneg (1 - 2 * U * e)]

/-- Step 4 telescoping identity:
`\beta_{k+1} = (1 - \alpha \gamma \eta_k (1 - \eta_k U)) \beta_k + \eta_k^2 / 2`. -/
theorem betaSeq_succ_eq_quad {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 ≤ β₀) (k : ℕ) :
    betaSeq α γ U β₀ (k + 1) =
      (1 - α * γ * etaOpt α γ U β₀ k * (1 - etaOpt α γ U β₀ k * U)) *
          betaSeq α γ U β₀ k +
        etaOpt α γ U β₀ k ^ 2 / 2 := by
  have hbk := betaSeq_nonneg hα hγ hU hαγ hβ₀ k
  have hden : 1 + 2 * α * γ * U * betaSeq α γ U β₀ k ≠ 0 := by positivity
  rw [betaSeq_succ, etaOpt_def]
  field_simp
  ring

/-- For `0 < \beta_0`, `betaSeq α γ U β₀` is strictly decreasing. -/
theorem betaSeq_strictAnti {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) :
    StrictAnti (betaSeq α γ U β₀) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hbk := betaSeq_pos hα hγ hU hαγ hβ₀ k
  have hek := etaOpt_pos hα hγ hU hαγ hβ₀ k
  have hsub : 0 < α * γ * etaOpt α γ U β₀ k / 2 := by positivity
  rw [betaSeq_succ_eq_etaOpt]
  exact mul_lt_of_lt_one_right hbk (by linarith)

/-- For `0 \le \beta_0`, `betaSeq α γ U β₀` is antitone. -/
theorem betaSeq_antitone {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 ≤ β₀) :
    Antitone (betaSeq α γ U β₀) := by
  rcases eq_or_lt_of_le hβ₀ with rfl | hpos
  · intro m n _; simp
  · exact (betaSeq_strictAnti hα hγ hU hαγ hpos).antitone

/-- Convergence `betaSeq α γ U β₀ k → 0` as `k → ∞` for `0 ≤ β₀`. -/
theorem tendsto_betaSeq_zero {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 ≤ β₀) :
    Tendsto (betaSeq α γ U β₀) atTop (𝓝 0) := by
  have hant := betaSeq_antitone hα hγ hU hαγ hβ₀
  have hbdd : BddBelow (Set.range (betaSeq α γ U β₀)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact betaSeq_nonneg hα hγ hU hαγ hβ₀ k⟩
  set L : ℝ := ⨅ k, betaSeq α γ U β₀ k
  have hlim : Tendsto (betaSeq α γ U β₀) atTop (𝓝 L) := tendsto_atTop_ciInf hant hbdd
  have hL_nn : 0 ≤ L := ge_of_tendsto hlim (Eventually.of_forall
    (betaSeq_nonneg hα hγ hU hαγ hβ₀))
  have hdenL : 1 + 2 * α * γ * U * L ≠ 0 := by positivity
  let step : ℝ → ℝ := fun b ↦ b * (1 - α * γ * (α * γ * b / (1 + 2 * α * γ * U * b)) / 2)
  have hcont : ContinuousAt step L :=
    continuousAt_id.mul (continuousAt_const.sub ((continuousAt_const.mul
      ((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hdenL)).div_const 2))
  have hfixed : step L = L :=
    tendsto_nhds_unique (hcont.tendsto.comp hlim) (hlim.comp (tendsto_add_atTop_nat 1))
  have heq : L * (α * γ * (α * γ * L / (1 + 2 * α * γ * U * L)) / 2) = 0 := by
    dsimp only [step] at hfixed; linarith
  have hL0 : L = 0 := by
    rcases mul_eq_zero.mp heq with hL | hrest
    · exact hL
    · have hrest' : α * γ * (α * γ * L / (1 + 2 * α * γ * U * L)) = 0 := by linarith
      have hq : α * γ * L / (1 + 2 * α * γ * U * L) = 0 :=
        (mul_eq_zero.mp hrest').resolve_left (mul_pos hα hγ).ne'
      have hnum : α * γ * L = 0 := (div_eq_zero_iff.mp hq).resolve_right hdenL
      exact (mul_eq_zero.mp hnum).resolve_left (mul_pos hα hγ).ne'
  simpa [hL0] using hlim

private lemma betaStep_mono_val {α γ U b b' : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hb : 0 ≤ b) (hbb' : b ≤ b') :
    b * (1 - α * γ * (α * γ * b / (1 + 2 * α * γ * U * b)) / 2) ≤
      b' * (1 - α * γ * (α * γ * b' / (1 + 2 * α * γ * U * b')) / 2) := by
  have hb' : 0 ≤ b' := hb.trans hbb'
  have hden : 0 < 1 + 2 * α * γ * U * b := by positivity
  have hden' : 0 < 1 + 2 * α * γ * U * b' := by positivity
  have hdiff :
      b' * (1 - α * γ * (α * γ * b' / (1 + 2 * α * γ * U * b')) / 2) -
        b * (1 - α * γ * (α * γ * b / (1 + 2 * α * γ * U * b)) / 2) =
        ((b' - b) * (1 + α * γ * (4 * U - α * γ) * (b' + b + 2 * α * γ * U * b * b') / 2)) /
          ((1 + 2 * α * γ * U * b) * (1 + 2 * α * γ * U * b')) := by field_simp; ring
  have hsub_nn : 0 ≤ b' - b := sub_nonneg.mpr hbb'
  have h4U : 0 ≤ 4 * U - α * γ := sub_nonneg.mpr hαγ
  linarith [show 0 ≤ ((b' - b) * (1 + α * γ * (4 * U - α * γ) *
    (b' + b + 2 * α * γ * U * b * b') / 2)) /
    ((1 + 2 * α * γ * U * b) * (1 + 2 * α * γ * U * b')) by positivity]

/-- Monotonicity of `Papers.arxiv_2607_16003.betaSeq` in the initial value `\beta_0`. -/
theorem betaSeq_mono_init {α γ U β₀ β₀' : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hβ₀ : 0 ≤ β₀) (hβ : β₀ ≤ β₀') (k : ℕ) :
    betaSeq α γ U β₀ k ≤ betaSeq α γ U β₀' k := by
  induction k with
  | zero => simpa using hβ
  | succ k ih =>
    rw [betaSeq_succ, betaSeq_succ]
    exact betaStep_mono_val hα hγ hU hαγ (betaSeq_nonneg hα hγ hU hαγ hβ₀ k) ih

/-- Monotonicity of `Papers.arxiv_2607_16003.betaSeq` in the spectral upper bound `U`. -/
theorem betaSeq_mono_spectral {α γ U₁ U₂ β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU₂ : 0 < U₂) (hU : U₂ ≤ U₁) (hαγ : α * γ ≤ 4 * U₂)
    (hβ₀ : 0 ≤ β₀) (k : ℕ) :
    betaSeq α γ U₂ β₀ k ≤ betaSeq α γ U₁ β₀ k := by
  have hU₁ : 0 < U₁ := hU₂.trans_le hU
  have hαγ₁ : α * γ ≤ 4 * U₁ := hαγ.trans (by linarith)
  induction k with
  | zero => rfl
  | succ k ih =>
    have hbk₂ := betaSeq_nonneg hα hγ hU₂ hαγ hβ₀ k
    rw [betaSeq_succ, betaSeq_succ]
    have hden₂ : 0 < 1 + 2 * α * γ * U₂ * betaSeq α γ U₂ β₀ k := by positivity
    have hden_le : 1 + 2 * α * γ * U₂ * betaSeq α γ U₂ β₀ k ≤
        1 + 2 * α * γ * U₁ * betaSeq α γ U₂ β₀ k := by
      nlinarith [mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2 * α * γ * betaSeq α γ U₂ β₀ k)]
    have hfrac := div_le_div_of_nonneg_left (by positivity : 0 ≤ α * γ * betaSeq α γ U₂ β₀ k)
      hden₂ hden_le
    have hstep_U :
        betaSeq α γ U₂ β₀ k * (1 - α * γ * (α * γ * betaSeq α γ U₂ β₀ k /
          (1 + 2 * α * γ * U₂ * betaSeq α γ U₂ β₀ k)) / 2) ≤
        betaSeq α γ U₂ β₀ k * (1 - α * γ * (α * γ * betaSeq α γ U₂ β₀ k /
          (1 + 2 * α * γ * U₁ * betaSeq α γ U₂ β₀ k)) / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_pos hα hγ]) hbk₂
    exact hstep_U.trans (betaStep_mono_val hα hγ hU₁ hαγ₁ hbk₂ ih)

private lemma scaled_betaStep_eq {α γ U C d : ℝ} {τ : ℕ}
    (hτ : 0 < τ) (hC : 0 < C) (hd : 0 ≤ d) (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) :
    (C / (τ : ℝ)) * ((τ : ℝ) * d / C * (1 - α * γ *
      (α * γ * ((τ : ℝ) * d / C) / (1 + 2 * α * γ * U * ((τ : ℝ) * d / C))) / 2)) =
      d * (1 - α ^ 2 * γ ^ 2 * d / (2 * (C / (τ : ℝ) + 2 * α * γ * U * d))) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hden1 : 1 + 2 * α * γ * U * ((τ : ℝ) * d / C) ≠ 0 := by positivity
  have hden2 : 2 * (C / (τ : ℝ) + 2 * α * γ * U * d) ≠ 0 := by positivity
  field_simp

/-- Batch-size monotonicity of the scaled rate bound (`\label{prop:taumono}`(2) and Remark `(iii)`):
with `\beta_0(\tau) = \tau D_0 / C`, `(C / \tau) \beta_k(U(\tau), \beta_0(\tau))` is non-increasing
in `\tau` whenever `U(\tau_2) \le U(\tau_1)`. -/
theorem div_tau_mul_betaSeq_mono {α γ U₁ U₂ C D₀ : ℝ} {τ₁ τ₂ : ℕ}
    (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hα : 0 < α) (hγ : 0 < γ) (hU₂ : 0 < U₂) (hU : U₂ ≤ U₁)
    (hαγ : α * γ ≤ 4 * U₂) (hC : 0 < C) (hD₀ : 0 ≤ D₀) (k : ℕ) :
    (C / (τ₂ : ℝ)) * betaSeq α γ U₂ ((τ₂ : ℝ) * D₀ / C) k ≤
      (C / (τ₁ : ℝ)) * betaSeq α γ U₁ ((τ₁ : ℝ) * D₀ / C) k := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  have hU₁ : 0 < U₁ := hU₂.trans_le hU
  have hαγ₁ : α * γ ≤ 4 * U₁ := hαγ.trans (by linarith)
  have hτ₁_pos : (0 : ℝ) < τ₁ := Nat.cast_pos.mpr hτ₁
  have hτ₂_pos : (0 : ℝ) < τ₂ := Nat.cast_pos.mpr hτ₂
  induction k with
  | zero =>
    simp only [betaSeq_zero]
    rw [show C / (τ₂ : ℝ) * ((τ₂ : ℝ) * D₀ / C) = D₀ by field_simp,
      show C / (τ₁ : ℝ) * ((τ₁ : ℝ) * D₀ / C) = D₀ by field_simp]
  | succ k ih =>
    set d₂ : ℝ := (C / (τ₂ : ℝ)) * betaSeq α γ U₂ ((τ₂ : ℝ) * D₀ / C) k
    set d₁ : ℝ := (C / (τ₁ : ℝ)) * betaSeq α γ U₁ ((τ₁ : ℝ) * D₀ / C) k
    have hd₂_nn : 0 ≤ d₂ := mul_nonneg (div_nonneg hC.le hτ₂_pos.le)
      (betaSeq_nonneg hα hγ hU₂ hαγ (by positivity) k)
    have hbk₂ : betaSeq α γ U₂ ((τ₂ : ℝ) * D₀ / C) k = (τ₂ : ℝ) * d₂ / C := by
      dsimp [d₂]; field_simp
    have hbk₁ : betaSeq α γ U₁ ((τ₁ : ℝ) * D₀ / C) k = (τ₁ : ℝ) * d₁ / C := by
      dsimp [d₁]; field_simp
    have hstep_lhs : (C / (τ₂ : ℝ)) * betaSeq α γ U₂ ((τ₂ : ℝ) * D₀ / C) (k + 1) =
        d₂ * (1 - α ^ 2 * γ ^ 2 * d₂ / (2 * (C / (τ₂ : ℝ) + 2 * α * γ * U₂ * d₂))) := by
      rw [betaSeq_succ, hbk₂]; exact scaled_betaStep_eq hτ₂ hC hd₂_nn hα hγ hU₂
    have hstep_mid : d₂ * (1 - α ^ 2 * γ ^ 2 * d₂ / (2 * (C / (τ₂ : ℝ) + 2 * α * γ * U₂ * d₂))) ≤
        d₂ * (1 - α ^ 2 * γ ^ 2 * d₂ / (2 * (C / (τ₁ : ℝ) + 2 * α * γ * U₁ * d₂))) := by
      have hden₂ : 0 < 2 * (C / (τ₂ : ℝ) + 2 * α * γ * U₂ * d₂) := by positivity
      have hinv := div_le_div_of_nonneg_left hC.le hτ₁_pos (by exact_mod_cast hτ : (τ₁ : ℝ) ≤ τ₂)
      have hden_le : 2 * (C / (τ₂ : ℝ) + 2 * α * γ * U₂ * d₂) ≤
          2 * (C / (τ₁ : ℝ) + 2 * α * γ * U₁ * d₂) := by
        nlinarith [mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2 * α * γ * d₂)]
      have hfrac := div_le_div_of_nonneg_left (by positivity : 0 ≤ α ^ 2 * γ ^ 2 * d₂) hden₂ hden_le
      exact mul_le_mul_of_nonneg_left (by linarith) hd₂_nn
    have hstep_rhs : d₂ * (1 - α ^ 2 * γ ^ 2 * d₂ / (2 * (C / (τ₁ : ℝ) + 2 * α * γ * U₁ * d₂))) ≤
        (C / (τ₁ : ℝ)) * betaSeq α γ U₁ ((τ₁ : ℝ) * D₀ / C) (k + 1) := by
      rw [← scaled_betaStep_eq hτ₁ hC hd₂_nn hα hγ hU₁, betaSeq_succ, hbk₁]
      refine mul_le_mul_of_nonneg_left (betaStep_mono_val hα hγ hU₁ hαγ₁ (by positivity) ?_)
        (div_nonneg hC.le hτ₁_pos.le)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ih hτ₁_pos.le) hC.le
    exact hstep_lhs.trans_le (hstep_mid.trans hstep_rhs)

/-- Batch-size monotonicity expressed in terms of `hSeq` and `noiseConst` under any antitone
spectral sequence `U : ℕ → ℝ`. -/
theorem hSeq_mono_batch_of_antitone {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {p w σ : Fin m → ℝ} {α γ D₀ : ℝ} {U : ℕ → ℝ} {τ₁ τ₂ : ℕ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (hσ : ∃ i, 0 < σ i)
    (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hγ : 0 < γ) (hU₂ : 0 < U τ₂) (hU : U τ₂ ≤ U τ₁)
    (hαγ : α * γ ≤ 4 * U τ₂) (hD₀ : 0 ≤ D₀) (k : ℕ) :
    let trWSigma := (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace
    let C := noiseConst p w A σ
    hSeq α γ (U τ₂) ((τ₂ : ℝ) * D₀ / C) trWSigma τ₂ k ≤
      hSeq α γ (U τ₁) ((τ₁ : ℝ) * D₀ / C) trWSigma τ₁ k := by
  dsimp only
  have : NeZero m := hcoup.neZero
  have hfrob : 0 < frobNormSq A := frobNormSq_pos_of_forall_rowVec_ne_zero hrow
  have hC_pos : 0 < noiseConst p w A σ := noiseConst_pos hcoup hrow hσ
  have hC_eq := noiseConst_eq_alpha_div_frob_mul_trace (σ := σ) hcoup
  have hrew (τ : ℕ) (u : ℝ) :
      hSeq α γ u ((τ : ℝ) * D₀ / noiseConst p w A σ)
        (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace τ k =
        frobNormSq A * ((noiseConst p w A σ / (τ : ℝ)) *
          betaSeq α γ u ((τ : ℝ) * D₀ / noiseConst p w A σ) k) := by
    rw [hSeq_def, hC_eq]
    field_simp [hfrob.ne']
  rw [hrew τ₂ (U τ₂), hrew τ₁ (U τ₁)]
  exact mul_le_mul_of_nonneg_left
    (div_tau_mul_betaSeq_mono hτ₁ hτ hcoup.alpha_pos hγ hU₂ hU hαγ hC_pos hD₀ k) hfrob.le

/-- Certified batch-size monotonicity (`\label{prop:taumono}`(2)) using `aabkSpectralUpperBound`. -/
theorem hSeq_mono_batch_upperBound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {p w σ : Fin m → ℝ} {α γ D₀ : ℝ} {τ₁ τ₂ : ℕ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (hσ : ∃ i, 0 < σ i)
    (hcond : α * specMax A ^ 2 / frobNormSq A ≤ specMax (Matrix.diagonal w))
    (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hγ : 0 < γ)
    (hαγ : α * γ ≤ 4 * aabkSpectralUpperBound A w α τ₂) (hD₀ : 0 ≤ D₀) (k : ℕ) :
    let trWSigma := (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace
    let C := noiseConst p w A σ
    hSeq α γ (aabkSpectralUpperBound A w α τ₂) ((τ₂ : ℝ) * D₀ / C) trWSigma τ₂ k ≤
      hSeq α γ (aabkSpectralUpperBound A w α τ₁) ((τ₁ : ℝ) * D₀ / C) trWSigma τ₁ k := by
  have : NeZero m := hcoup.neZero
  have hA := ne_zero_of_forall_rowVec_ne_zero hrow
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  have hU₂ : 0 < aabkSpectralUpperBound A w α τ₂ := by
    have hdiag_pos : 0 < specMax (Matrix.diagonal w) :=
      (div_pos (mul_pos hcoup.alpha_pos (sq_pos_of_pos (specMax_pos hA)))
        (frobNormSq_pos hA)).trans_le hcond
    rw [aabkSpectralUpperBound_def]
    have h1 : 0 < (1 / (2 * (τ₂ : ℝ))) * specMax (Matrix.diagonal w) := by positivity
    have hτ_ge : (1 : ℝ) ≤ τ₂ := by exact_mod_cast hτ₂
    have h2 : 0 ≤ (α / (2 * frobNormSq A)) * (1 - 1 / (τ₂ : ℝ)) * specMax A ^ 2 :=
      mul_nonneg (mul_nonneg (div_nonneg hcoup.alpha_pos.le
        (mul_nonneg zero_le_two (frobNormSq_nonneg A)))
        (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hτ₂)).mpr hτ_ge))) (sq_nonneg _)
    linarith
  exact hSeq_mono_batch_of_antitone hcoup hrow hσ hτ₁ hτ hγ hU₂
    (aabkSpectralUpperBound_antitone hcond hτ₁ hτ) hαγ hD₀ k

/-- Unconditional batch-size monotonicity (`\label{prop:taumono}`(3)) for optimal noise-aware
weights `noiseOptWeight A σ α` and probabilities `noiseOptProb A σ`. -/
theorem hSeq_mono_batch_noiseOpt {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    {σ : Fin m → ℝ} {α γ D₀ : ℝ} {τ₁ τ₂ : ℕ}
    (hrow : ∀ i, rowVec A i ≠ 0) (hσ : ∀ i, 0 < σ i) (hα : 0 < α)
    (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hγ : 0 < γ)
    (hαγ : α * γ ≤ 4 * aabkSpectralUpperBound A (noiseOptWeight A σ α) α τ₂)
    (hD₀ : 0 ≤ D₀) (k : ℕ) :
    let w := noiseOptWeight A σ α
    let trWSigma := (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace
    let C := noiseConst (noiseOptProb A σ) w A σ
    hSeq α γ (aabkSpectralUpperBound A w α τ₂) ((τ₂ : ℝ) * D₀ / C) trWSigma τ₂ k ≤
      hSeq α γ (aabkSpectralUpperBound A w α τ₁) ((τ₁ : ℝ) * D₀ / C) trWSigma τ₁ k :=
  hSeq_mono_batch_upperBound (isCoupling_noiseOpt hrow hσ hα) hrow ⟨0, hσ 0⟩
    (alpha_mul_specMax_sq_div_frob_le_specMax_diagonal_noiseOptWeight
      (ne_zero_of_forall_rowVec_ne_zero hrow) hσ hα.le)
    hτ₁ hτ hγ hαγ hD₀ k

end AdaptiveSequence

/-! ### 2. Lambert-$W_0$ Forward-Euler Upper Bound -/

section LambertBound

/-- Initial Lambert-$W_0$ constant
`c_0 = (1 / (2 \alpha \gamma U \beta_0)) \exp(1 / (2 \alpha \gamma U \beta_0))`
from `\label{cor:asymp}`. -/
noncomputable def lambertC0 (α γ U β₀ : ℝ) : ℝ :=
  (1 / (2 * α * γ * U * β₀)) * Real.exp (1 / (2 * α * γ * U * β₀))

/-- Definitional formula for `Papers.arxiv_2607_16003.lambertC0`. -/
theorem lambertC0_def (α γ U β₀ : ℝ) :
    lambertC0 α γ U β₀ = (1 / (2 * α * γ * U * β₀)) * Real.exp (1 / (2 * α * γ * U * β₀)) :=
  rfl

/-- Lambert-$W_0$ upper bound on `\beta_k` from `\label{cor:asymp}` and `\label{sec:app-cor-asymp}`:
`1 / (2 \alpha \gamma U W_0(c_0 \exp(\alpha \gamma k / (4 U))))`. -/
noncomputable def lambertBetaBound (α γ U β₀ : ℝ) (k : ℕ) : ℝ :=
  1 / (2 * α * γ * U * Real.lambertW (lambertC0 α γ U β₀ * Real.exp (α * γ * (k : ℝ) / (4 * U))))

/-- Definitional formula for `Papers.arxiv_2607_16003.lambertBetaBound`. -/
theorem lambertBetaBound_def (α γ U β₀ : ℝ) (k : ℕ) :
    lambertBetaBound α γ U β₀ k =
      1 / (2 * α * γ * U *
        Real.lambertW (lambertC0 α γ U β₀ * Real.exp (α * γ * (k : ℝ) / (4 * U)))) :=
  rfl

/-- Lambert-$W_0$ upper bound on `h(k)` from `\label{cor:asymp}`:
`\mathrm{Tr}(W \Sigma) / (2 \tau \gamma U W_0(c_0 \exp(\alpha \gamma k / (4 U))))`. -/
noncomputable def lambertHBound (α γ U β₀ trWSigma : ℝ) (τ : ℕ) (k : ℕ) : ℝ :=
  trWSigma / (2 * (τ : ℝ) * γ * U *
    Real.lambertW (lambertC0 α γ U β₀ * Real.exp (α * γ * (k : ℝ) / (4 * U))))

/-- Definitional formula for `Papers.arxiv_2607_16003.lambertHBound`. -/
theorem lambertHBound_def (α γ U β₀ trWSigma : ℝ) (τ : ℕ) (k : ℕ) :
    lambertHBound α γ U β₀ trWSigma τ k =
      trWSigma / (2 * (τ : ℝ) * γ * U *
        Real.lambertW (lambertC0 α γ U β₀ * Real.exp (α * γ * (k : ℝ) / (4 * U)))) :=
  rfl

private noncomputable def lambertZ (α γ U β₀ : ℝ) (k : ℕ) : ℝ :=
  1 / (2 * α * γ * U * betaSeq α γ U β₀ k)

private lemma lambertZ_pos {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    0 < lambertZ α γ U β₀ k := by
  have hbk := betaSeq_pos hα hγ hU hαγ hβ₀ k; rw [lambertZ]; positivity

private lemma betaSeq_eq_inv_lambertZ {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    betaSeq α γ U β₀ k = 1 / (2 * α * γ * U * lambertZ α γ U β₀ k) := by
  have hbk := betaSeq_pos hα hγ hU hαγ hβ₀ k; rw [lambertZ]; field_simp

private lemma etaOpt_eq_lambertZ {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    etaOpt α γ U β₀ k = 1 / (2 * U * (lambertZ α γ U β₀ k + 1)) := by
  have hz := lambertZ_pos hα hγ hU hαγ hβ₀ k
  rw [etaOpt_def, betaSeq_eq_inv_lambertZ hα hγ hU hαγ hβ₀ k]; field_simp

private lemma lambertZ_succ {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    lambertZ α γ U β₀ (k + 1) = lambertZ α γ U β₀ k * (1 + lambertZ α γ U β₀ k) /
      (1 + lambertZ α γ U β₀ k - α * γ / (4 * U)) := by
  have hz := lambertZ_pos hα hγ hU hαγ hβ₀ k
  have hbk1 := betaSeq_pos hα hγ hU hαγ hβ₀ (k + 1)
  have hden : 0 < 1 + lambertZ α γ U β₀ k - α * γ / (4 * U) := by
    linarith [(div_le_one (by positivity : 0 < 4 * U)).mpr hαγ]
  rw [lambertZ, betaSeq_succ, betaSeq_eq_inv_lambertZ hα hγ hU hαγ hβ₀ k]; field_simp; ring

private lemma lambertZ_le {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    lambertZ α γ U β₀ k ≤ lambertZ α γ U β₀ 0 + (k : ℝ) * (α * γ / (4 * U)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set z := lambertZ α γ U β₀ k; set v := α * γ / (4 * U)
    have hz := lambertZ_pos hα hγ hU hαγ hβ₀ k
    have hv_le : v ≤ 1 := (div_le_one (by positivity)).mpr hαγ
    have hden : 0 < 1 + z - v := by linarith
    have hdiff : z * (1 + z) / (1 + z - v) - (z + v) = -(v * (1 - v)) / (1 + z - v) := by
      field_simp; ring
    have hnonpos : -(v * (1 - v)) / (1 + z - v) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by positivity)
        (sub_nonneg.mpr hv_le))) hden.le
    rw [lambertZ_succ hα hγ hU hαγ hβ₀ k]; push_cast; linarith

private lemma lambertZ_eq_add_nat {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ = 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    lambertZ α γ U β₀ k = lambertZ α γ U β₀ 0 + (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hv : α * γ / (4 * U) = 1 := by rw [hαγ]; field_simp
    have hz := lambertZ_pos hα hγ hU hαγ.le hβ₀ k
    rw [lambertZ_succ hα hγ hU hαγ.le hβ₀ k, hv, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hz.ne', ih]; push_cast; ring

private lemma lambertZ_add_log_succ_gt {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    lambertZ α γ U β₀ k + Real.log (lambertZ α γ U β₀ k) + α * γ / (4 * U) <
      lambertZ α γ U β₀ (k + 1) + Real.log (lambertZ α γ U β₀ (k + 1)) := by
  set z := lambertZ α γ U β₀ k; set z' := lambertZ α γ U β₀ (k + 1); set v := α * γ / (4 * U)
  have hz := lambertZ_pos hα hγ hU hαγ hβ₀ k; have hz' := lambertZ_pos hα hγ hU hαγ hβ₀ (k + 1)
  have hv_pos : 0 < v := by positivity
  have hv_le : v ≤ 1 := (div_le_one (by positivity)).mpr hαγ
  have h1z : 0 < 1 + z := by linarith
  have hden : 0 < 1 + z - v := by linarith
  have hz'_eq : z' = z * (1 + z) / (1 + z - v) := lambertZ_succ hα hγ hU hαγ hβ₀ k
  have hz_diff : v * z / (1 + z) < z' - z := by
    rw [show z' - z = v * z / (1 + z - v) by rw [hz'_eq]; field_simp; ring]
    exact div_lt_div_of_pos_left (mul_pos hv_pos hz) hden (by linarith)
  have hlog_diff : v / (1 + z) ≤ Real.log z' - Real.log z := by
    have h1sub : 0 < 1 - v / (1 + z) := by
      linarith [(div_lt_one h1z).mpr (by linarith : v < 1 + z)]
    have hratio : z' / z = (1 - v / (1 + z))⁻¹ := by
      have hz_pos : 0 < z := hz; rw [hz'_eq]; field_simp
    rw [← Real.log_div hz'.ne' hz.ne', hratio, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos h1sub]
  linarith [show v * z / (1 + z) + v / (1 + z) = v by field_simp; ring]

private lemma lambertZ_add_log_ge {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    lambertZ α γ U β₀ 0 + Real.log (lambertZ α γ U β₀ 0) + (k : ℝ) * (α * γ / (4 * U)) ≤
      lambertZ α γ U β₀ k + Real.log (lambertZ α γ U β₀ k) := by
  induction k with
  | zero => simp
  | succ k ih => have hstep := lambertZ_add_log_succ_gt hα hγ hU hαγ hβ₀ k; push_cast; linarith

private lemma lambertW_arg_eq_exp {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    lambertC0 α γ U β₀ * Real.exp (α * γ * (k : ℝ) / (4 * U)) =
      Real.exp (lambertZ α γ U β₀ 0 + Real.log (lambertZ α γ U β₀ 0) +
        (k : ℝ) * (α * γ / (4 * U))) := by
  have hz₀ := lambertZ_pos hα hγ hU hαγ hβ₀ 0
  rw [lambertC0_def, ← show lambertZ α γ U β₀ 0 = 1 / (2 * α * γ * U * β₀) by simp [lambertZ],
    Real.exp_add, Real.exp_add, Real.exp_log hz₀,
    show α * γ * (k : ℝ) / (4 * U) = (k : ℝ) * (α * γ / (4 * U)) by ring]; ring

private lemma lambertW_le_lambertZ {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    Real.lambertW (lambertC0 α γ U β₀ * Real.exp (α * γ * (k : ℝ) / (4 * U))) ≤
      lambertZ α γ U β₀ k := by
  have hzk := lambertZ_pos hα hγ hU hαγ hβ₀ k
  have harg_pos : 0 < lambertC0 α γ U β₀ * Real.exp (α * γ * (k : ℝ) / (4 * U)) := by
    rw [lambertW_arg_eq_exp hα hγ hU hαγ hβ₀ k]; exact Real.exp_pos _
  rw [Real.lambertW_le_iff ((neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans harg_pos.le)
    (by linarith), lambertW_arg_eq_exp hα hγ hU hαγ hβ₀ k,
    show lambertZ α γ U β₀ k * Real.exp (lambertZ α γ U β₀ k) =
      Real.exp (lambertZ α γ U β₀ k + Real.log (lambertZ α γ U β₀ k)) by
        rw [Real.exp_add, Real.exp_log hzk, mul_comm]]
  exact Real.exp_le_exp.mpr (lambertZ_add_log_ge hα hγ hU hαγ hβ₀ k)

/-- Strict Lambert-$W_0$ forward-Euler inequality for `k ≥ 1`:
`betaSeq α γ U β₀ k < lambertBetaBound α γ U β₀ k`. -/
theorem betaSeq_lt_lambertBetaBound_of_pos {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀)
    {k : ℕ} (hk : 0 < k) :
    betaSeq α γ U β₀ k < lambertBetaBound α γ U β₀ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hzk := lambertZ_pos hα hγ hU hαγ hβ₀ (m + 1)
  have harg_pos : 0 < lambertC0 α γ U β₀ * Real.exp (α * γ * ((m + 1 : ℕ) : ℝ) / (4 * U)) := by
    rw [lambertW_arg_eq_exp hα hγ hU hαγ hβ₀ (m + 1)]; exact Real.exp_pos _
  have hlt_exp :
      lambertC0 α γ U β₀ * Real.exp (α * γ * ((m + 1 : ℕ) : ℝ) / (4 * U)) <
        lambertZ α γ U β₀ (m + 1) * Real.exp (lambertZ α γ U β₀ (m + 1)) := by
    have hlog_lt :
        lambertZ α γ U β₀ 0 + Real.log (lambertZ α γ U β₀ 0) +
            ((m + 1 : ℕ) : ℝ) * (α * γ / (4 * U)) <
          lambertZ α γ U β₀ (m + 1) + Real.log (lambertZ α γ U β₀ (m + 1)) := by
      have ih := lambertZ_add_log_ge hα hγ hU hαγ hβ₀ m
      have hst := lambertZ_add_log_succ_gt hα hγ hU hαγ hβ₀ m
      push_cast; linarith
    rw [lambertW_arg_eq_exp hα hγ hU hαγ hβ₀ (m + 1),
      show lambertZ α γ U β₀ (m + 1) * Real.exp (lambertZ α γ U β₀ (m + 1)) =
        Real.exp (lambertZ α γ U β₀ (m + 1) + Real.log (lambertZ α γ U β₀ (m + 1))) by
          rw [Real.exp_add, Real.exp_log hzk, mul_comm]]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hW_lt :
      Real.lambertW (lambertC0 α γ U β₀ * Real.exp (α * γ * ((m + 1 : ℕ) : ℝ) / (4 * U))) <
        lambertZ α γ U β₀ (m + 1) := by
    have h := Real.lambertW_strictMonoOn
      ((neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans harg_pos.le)
      ((neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (mul_pos hzk (Real.exp_pos _)).le) hlt_exp
    rwa [Real.lambertW_mul_exp_self (by linarith)] at h
  have hW_pos := Real.lambertW_pos harg_pos
  rw [betaSeq_eq_inv_lambertZ hα hγ hU hαγ hβ₀ (m + 1), lambertBetaBound_def]
  exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by gcongr)

/-- Lambert-$W_0$ forward-Euler upper bound on `Papers.arxiv_2607_16003.betaSeq`:
`betaSeq α γ U β₀ k ≤ lambertBetaBound α γ U β₀ k` (`\label{sec:app-cor-asymp}`). -/
theorem betaSeq_le_lambertBetaBound {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) (k : ℕ) :
    betaSeq α γ U β₀ k ≤ lambertBetaBound α γ U β₀ k := by
  have harg_pos : 0 < lambertC0 α γ U β₀ * Real.exp (α * γ * (k : ℝ) / (4 * U)) := by
    rw [lambertW_arg_eq_exp hα hγ hU hαγ hβ₀ k]; exact Real.exp_pos _
  have hW_pos := Real.lambertW_pos harg_pos
  have hW_le := lambertW_le_lambertZ hα hγ hU hαγ hβ₀ k
  rw [betaSeq_eq_inv_lambertZ hα hγ hU hαγ hβ₀ k, lambertBetaBound_def]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)

/-- Lambert-$W_0$ upper bound on `Papers.arxiv_2607_16003.hSeq` (`\label{cor:asymp}`):
`hSeq α γ U β₀ trWSigma τ k ≤
  trWSigma / (2 * τ * γ * U * W_0(c_0 exp(\alpha \gamma k / (4 U))))`. -/
theorem hSeq_le_lambertBound {α γ U β₀ trWSigma : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀)
    (hτ : 0 < τ) (htr : 0 ≤ trWSigma) (k : ℕ) :
    hSeq α γ U β₀ trWSigma τ k ≤
      trWSigma / (2 * (τ : ℝ) * γ * U *
        Real.lambertW (lambertC0 α γ U β₀ * Real.exp (α * γ * (k : ℝ) / (4 * U)))) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hscale := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (betaSeq_le_lambertBetaBound hα hγ hU hαγ hβ₀ k) (mul_nonneg hα.le htr)) hτ_pos.le
  rw [hSeq_def]
  refine hscale.trans_eq ?_
  rw [lambertBetaBound_def]; field_simp

end LambertBound

/-! ### 3. Asymptotic Regimes (`\label{cor:asymp}` and `\label{rem:regimes}`) -/

section AsymptoticRegimes

/-- Vanishing-noise error sequence `h(k)` parameterized by `\delta = \mathrm{Tr}(W \Sigma)`
with `\beta_0(\delta) = \tau \|A\|_F^2 D_0 / (\alpha \delta)`. -/
noncomputable def hVanishing (α γ U frobSq D₀ : ℝ) (τ : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  hSeq α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) δ τ k

/-- Definitional formula for `Papers.arxiv_2607_16003.hVanishing`. -/
theorem hVanishing_def (α γ U frobSq D₀ : ℝ) (τ : ℕ) (δ : ℝ) (k : ℕ) :
    hVanishing α γ U frobSq D₀ τ δ k =
      hSeq α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) δ τ k :=
  rfl

private lemma hVanishing_nonneg {α γ U frobSq D₀ δ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 ≤ frobSq) (hD₀ : 0 ≤ D₀) (hτ : 0 < τ) (hδ : 0 < δ) (k : ℕ) :
    0 ≤ hVanishing α γ U frobSq D₀ τ δ k := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  rw [hVanishing_def, hSeq_def]
  have hbk : 0 ≤ betaSeq α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) k :=
    betaSeq_nonneg hα hγ hU hαγ (by positivity) k
  exact div_nonneg (mul_nonneg (mul_nonneg hα.le hδ.le) hbk) hτ_pos.le

private lemma hVanishing_succ {α γ U frobSq D₀ δ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 ≤ frobSq) (hD₀ : 0 ≤ D₀) (hτ : 0 < τ) (hδ : 0 < δ) (k : ℕ) :
    hVanishing α γ U frobSq D₀ τ δ (k + 1) =
      (1 - α * γ / (4 * U)) * hVanishing α γ U frobSq D₀ τ δ k +
        (α * γ / (4 * U * (τ : ℝ))) *
          (hVanishing α γ U frobSq D₀ τ δ k * δ /
            (δ / (τ : ℝ) + 2 * γ * U * hVanishing α γ U frobSq D₀ τ δ k)) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  set h := hVanishing α γ U frobSq D₀ τ δ k
  have hh_nn : 0 ≤ h := hVanishing_nonneg hα hγ hU hαγ hfrob hD₀ hτ hδ k
  have hbk_eq : betaSeq α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) k = (τ : ℝ) * h / (α * δ) := by
    simp only [h, hVanishing_def, hSeq_def]; field_simp
  rw [hVanishing_def, hSeq_def, betaSeq_succ, hbk_eq]
  field_simp; ring

/-- Uniform quantitative `O(\delta)` bound for `hVanishing`: for `\delta > 0`,
`0 ≤ hVanishing ... δ k - frobSq * (1 - α * γ / (4 * U)) ^ k * D₀ ≤ δ / (2 * τ * γ * U)`. -/
theorem hVanishing_sub_le {α γ U frobSq D₀ δ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 ≤ frobSq) (hD₀ : 0 ≤ D₀) (hτ : 0 < τ) (hδ : 0 < δ) (k : ℕ) :
    0 ≤ hVanishing α γ U frobSq D₀ τ δ k - frobSq * (1 - α * γ / (4 * U)) ^ k * D₀ ∧
      hVanishing α γ U frobSq D₀ τ δ k - frobSq * (1 - α * γ / (4 * U)) ^ k * D₀ ≤
        δ / (2 * (τ : ℝ) * γ * U) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hr_nn : 0 ≤ 1 - α * γ / (4 * U) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hαγ)
  induction k with
  | zero =>
    have h0 : hVanishing α γ U frobSq D₀ τ δ 0 = frobSq * D₀ := by
      rw [hVanishing_def, hSeq_def, betaSeq_zero]; field_simp
    rw [h0, pow_zero, mul_one, sub_self]
    exact ⟨le_rfl, by positivity⟩
  | succ k ih =>
    set h := hVanishing α γ U frobSq D₀ τ δ k
    set L := frobSq * (1 - α * γ / (4 * U)) ^ k * D₀
    set r := 1 - α * γ / (4 * U)
    have hh_nn := hVanishing_nonneg hα hγ hU hαγ hfrob hD₀ hτ hδ k
    have hden : 0 < δ / (τ : ℝ) + 2 * γ * U * h := by positivity
    have hdiff : hVanishing α γ U frobSq D₀ τ δ (k + 1) - frobSq * r ^ (k + 1) * D₀ =
        r * (h - L) + (α * γ / (4 * U * (τ : ℝ))) *
          (h * δ / (δ / (τ : ℝ) + 2 * γ * U * h)) := by
      rw [hVanishing_succ hα hγ hU hαγ hfrob hD₀ hτ hδ k,
        show frobSq * r ^ (k + 1) * D₀ = r * L by simp only [L, pow_succ]; ring]; ring
    have hfrac_le : h / (δ / (τ : ℝ) + 2 * γ * U * h) ≤ 1 / (2 * γ * U) := by
      rw [div_le_div_iff₀ hden (by positivity)]; nlinarith [show 0 ≤ δ / (τ : ℝ) by positivity]
    have herr_le : (α * γ / (4 * U * (τ : ℝ))) * (h * δ / (δ / (τ : ℝ) + 2 * γ * U * h)) ≤
        α * δ / (8 * (τ : ℝ) * U ^ 2) := by
      calc (α * γ / (4 * U * (τ : ℝ))) * (h * δ / (δ / (τ : ℝ) + 2 * γ * U * h))
          = (α * γ / (4 * U * (τ : ℝ))) * ((h / (δ / (τ : ℝ) + 2 * γ * U * h)) * δ) := by ring
        _ ≤ (α * γ / (4 * U * (τ : ℝ))) * ((1 / (2 * γ * U)) * δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac_le hδ.le) (by positivity)
        _ = α * δ / (8 * (τ : ℝ) * U ^ 2) := by field_simp; ring
    have hcomb : r * (δ / (2 * (τ : ℝ) * γ * U)) + α * δ / (8 * (τ : ℝ) * U ^ 2) =
        δ / (2 * (τ : ℝ) * γ * U) := by dsimp only [r]; field_simp; ring
    rw [hdiff]
    exact ⟨add_nonneg (mul_nonneg hr_nn ih.1) (by positivity),
      by linarith [mul_le_mul_of_nonneg_left ih.2 hr_nn]⟩

/-- Quantitative `O(\delta)` vanishing-noise remainder for `Papers.arxiv_2607_16003.hVanishing`:
`hVanishing ... δ k - frobSq * (1 - α * γ / (4 * U)) ^ k * D₀ =O[𝓝[>] 0] id`. -/
theorem hVanishing_sub_isBigO {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (k : ℕ) :
    (fun δ ↦ hVanishing α γ U frobSq D₀ τ δ k - frobSq * (1 - α * γ / (4 * U)) ^ k * D₀)
      =O[𝓝[>] 0] id := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  refine IsBigO.of_bound (1 / (2 * (τ : ℝ) * γ * U)) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ_pos : 0 < δ := hδ
  have hbound := hVanishing_sub_le hα hγ hU hαγ hfrob.le hD₀.le hτ hδ_pos k
  rw [Real.norm_eq_abs, abs_of_nonneg hbound.1, id_eq, Real.norm_eq_abs, abs_of_pos hδ_pos]
  linarith [show (1 / (2 * (τ : ℝ) * γ * U)) * δ = δ / (2 * (τ : ℝ) * γ * U) by ring]

/-- Exact vanishing-noise limit for `Papers.arxiv_2607_16003.hVanishing`:
`hVanishing α γ U frobSq D₀ τ δ k → frobSq * (1 - α * γ / (4 * U)) ^ k * D₀` as `δ → 0^+`. -/
theorem tendsto_hVanishing {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (k : ℕ) :
    Tendsto (fun δ ↦ hVanishing α γ U frobSq D₀ τ δ k) (𝓝[>] 0)
      (𝓝 (frobSq * (1 - α * γ / (4 * U)) ^ k * D₀)) := by
  have hsub : Tendsto (fun δ ↦ hVanishing α γ U frobSq D₀ τ δ k -
      frobSq * (1 - α * γ / (4 * U)) ^ k * D₀) (𝓝[>] 0) (𝓝 0) :=
    (hVanishing_sub_isBigO hα hγ hU hαγ hfrob hD₀ hτ k).trans_tendsto continuousWithinAt_id
  simpa using hsub.add_const (frobSq * (1 - α * γ / (4 * U)) ^ k * D₀)

/-- Repaired exponential vanishing-noise upper bound (`\label{cor:asymp}`(1)):
`∃ C > 0, ∀ᶠ δ in 𝓝[>] 0, hVanishing α γ U frobSq D₀ τ δ k ≤
  frobSq * Real.exp (-α * γ * k / (4 * U)) * D₀ + C * δ`. -/
theorem hVanishing_eventually_le_exp {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (k : ℕ) :
    ∃ C > 0, ∀ᶠ δ in 𝓝[>] 0,
      hVanishing α γ U frobSq D₀ τ δ k ≤
        frobSq * Real.exp (-α * γ * (k : ℝ) / (4 * U)) * D₀ + C * δ := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  refine ⟨1 / (2 * (τ : ℝ) * γ * U), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hbound := (hVanishing_sub_le hα hγ hU hαγ hfrob.le hD₀.le hτ hδ k).2
  have h1sub_nn : 0 ≤ 1 - α * γ / (4 * U) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hαγ)
  have hpow : (1 - α * γ / (4 * U)) ^ k ≤ Real.exp (-α * γ * (k : ℝ) / (4 * U)) := by
    have h1sub_exp : 1 - α * γ / (4 * U) ≤ Real.exp (-(α * γ / (4 * U))) := by
      linarith [Real.add_one_le_exp (-(α * γ / (4 * U)))]
    simpa [← Real.exp_nat_mul, show (k : ℝ) * -(α * γ / (4 * U)) =
      -α * γ * (k : ℝ) / (4 * U) by ring] using pow_le_pow_left₀ h1sub_nn h1sub_exp k
  have hlead := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hfrob.le) hD₀.le
  linarith [show δ / (2 * (τ : ℝ) * γ * U) = (1 / (2 * (τ : ℝ) * γ * U)) * δ by ring]

private lemma abs_exp_sub_one_le_two_mul {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp t - 1| ≤ 2 * |t| := by
  rcases abs_le.mp ht with ⟨ht_lo, ht_hi⟩
  rcases le_total t 0 with ht0 | ht0
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht0)), abs_of_nonpos ht0]
    linarith [Real.add_one_le_exp t]
  · have hneg : 1 - t ≤ (Real.exp t)⁻¹ := by
      have h := Real.add_one_le_exp (-t); rw [Real.exp_neg] at h; linarith
    have h1t_pos : 0 < 1 - t := by linarith
    have hexp_le : Real.exp t ≤ (1 - t)⁻¹ := by
      have h := inv_anti₀ h1t_pos hneg; rwa [inv_inv] at h
    have hinv_le : (1 - t)⁻¹ ≤ 1 + 2 * t := by
      rw [inv_le_iff_one_le_mul₀ h1t_pos]
      linarith [mul_nonneg ht0 (show 0 ≤ 1 - 2 * t by linarith)]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht0)), abs_of_nonneg ht0]
    linarith

/-- Vanishing-noise asymptotic expansion for the Lambert-$W_0$ bound `lambertHBound`:
`lambertHBound ... - frobSq * Real.exp (-α * γ * k / (4 * U)) * D₀ =O[𝓝[>] 0] id`. -/
theorem lambertHBound_vanishing_sub_isBigO {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (k : ℕ) :
    (fun δ ↦ lambertHBound α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) δ τ k -
        frobSq * Real.exp (-α * γ * (k : ℝ) / (4 * U)) * D₀) =O[𝓝[>] 0] id := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  set H₀ : ℝ := frobSq * D₀
  set c : ℝ := 2 * (τ : ℝ) * γ * U * H₀
  set v : ℝ := α * γ / (4 * U)
  set K : ℝ := (Real.exp (1 + v * (k : ℝ)) + 1) / c
  have hH₀ : 0 < H₀ := mul_pos hfrob hD₀
  have hc : 0 < c := by positivity
  have hK : 0 < K := by positivity
  refine IsBigO.of_bound (2 * H₀ * Real.exp (-v * (k : ℝ)) * K) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hc (by positivity) : 0 < min c (1 / (2 * K)))]
    with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_le_c : δ ≤ c := (hδ.2.trans_le (min_le_left _ _)).le
  have hδ_le_K : δ ≤ 1 / (2 * K) := (hδ.2.trans_le (min_le_right _ _)).le
  set X : ℝ := (δ / c) * Real.exp (δ / c) * Real.exp (v * (k : ℝ))
  have hX_pos : 0 < X := by positivity
  set w : ℝ := Real.lambertW X
  have hw_pos : 0 < w := Real.lambertW_pos hX_pos
  have hc₀_eq : lambertC0 α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) *
      Real.exp (α * γ * (k : ℝ) / (4 * U)) = X := by
    rw [lambertC0_def, show 1 / (2 * α * γ * U * ((τ : ℝ) * frobSq * D₀ / (α * δ))) = δ / c by
      dsimp only [c, H₀]; field_simp, show α * γ * (k : ℝ) / (4 * U) = v * (k : ℝ) by
      dsimp only [v]; ring]
  have hlam_eq : lambertHBound α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) δ τ k =
      H₀ * Real.exp (-v * (k : ℝ)) * Real.exp (w - δ / c) := by
    have hw_mul : w * Real.exp w = X :=
      Real.lambertW_mul_exp ((neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hX_pos.le)
    rw [lambertHBound_def, hc₀_eq]
    change δ / (2 * (τ : ℝ) * γ * U * w) = H₀ * Real.exp (-v * (k : ℝ)) * Real.exp (w - δ / c)
    rw [div_eq_iff (by positivity)]
    calc
      δ = c * X * Real.exp (-v * (k : ℝ) - δ / c) := by
            dsimp only [X]
            rw [Real.exp_sub, show -v * (k : ℝ) = -(v * (k : ℝ)) by ring, Real.exp_neg]
            field_simp
      _ = c * (w * Real.exp w) * Real.exp (-v * (k : ℝ) - δ / c) := by rw [hw_mul]
      _ = H₀ * Real.exp (-v * (k : ℝ)) * Real.exp (w - δ / c) * (2 * (τ : ℝ) * γ * U * w) := by
            rw [Real.exp_sub, Real.exp_sub, show -v * (k : ℝ) = -(v * (k : ℝ)) by ring,
              Real.exp_neg]
            dsimp only [c]; field_simp
  have hw_le_X : w ≤ X := Real.lambertW_le_self hX_pos.le
  have hX_le : X ≤ (Real.exp (1 + v * (k : ℝ)) / c) * δ := by
    have hexp_c := Real.exp_le_exp.mpr ((div_le_one hc).mpr hδ_le_c)
    have h1 : X ≤ (δ / c) * Real.exp 1 * Real.exp (v * (k : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_c (div_nonneg hδ_pos.le hc.le)) (Real.exp_pos _).le
    rwa [mul_assoc, ← Real.exp_add, show δ / c * Real.exp (1 + v * (k : ℝ)) =
      (Real.exp (1 + v * (k : ℝ)) / c) * δ by ring] at h1
  have habs_w : |w - δ / c| ≤ K * δ := by
    have h1 := abs_sub w (δ / c)
    rw [abs_of_pos hw_pos, abs_of_pos (div_pos hδ_pos hc)] at h1
    linarith [show K * δ = (Real.exp (1 + v * (k : ℝ)) / c) * δ + δ / c by
      dsimp only [K]; ring]
  have hexp_bound := abs_exp_sub_one_le_two_mul (habs_w.trans (by
    calc K * δ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hδ_le_K hK.le
      _ = 1 / 2 := by field_simp))
  have hlead_eq : frobSq * Real.exp (-α * γ * (k : ℝ) / (4 * U)) * D₀ =
      H₀ * Real.exp (-v * (k : ℝ)) := by
    dsimp only [H₀, v]
    rw [show -α * γ * (k : ℝ) / (4 * U) = -(α * γ / (4 * U)) * (k : ℝ) by ring]; ring
  rw [hlam_eq, hlead_eq, show H₀ * Real.exp (-v * (k : ℝ)) * Real.exp (w - δ / c) -
      H₀ * Real.exp (-v * (k : ℝ)) =
      H₀ * Real.exp (-v * (k : ℝ)) * (Real.exp (w - δ / c) - 1) by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hH₀ (Real.exp_pos _)), id_eq,
    Real.norm_eq_abs, abs_of_pos hδ_pos]
  nlinarith [mul_pos hH₀ (Real.exp_pos (-v * (k : ℝ)))]

/-- Vanishing-noise limit of `lambertHBound` as `\delta \to 0^+`. -/
theorem tendsto_lambertHBound_vanishing {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (k : ℕ) :
    Tendsto (fun δ ↦ lambertHBound α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) δ τ k)
      (𝓝[>] 0) (𝓝 (frobSq * Real.exp (-α * γ * (k : ℝ) / (4 * U)) * D₀)) := by
  have hsub : Tendsto (fun δ ↦ lambertHBound α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) δ τ k -
      frobSq * Real.exp (-α * γ * (k : ℝ) / (4 * U)) * D₀) (𝓝[>] 0) (𝓝 0) :=
    (lambertHBound_vanishing_sub_isBigO hα hγ hU hfrob hD₀ hτ k).trans_tendsto
      continuousWithinAt_id
  simpa using hsub.add_const (frobSq * Real.exp (-α * γ * (k : ℝ) / (4 * U)) * D₀)

private lemma etaOpt_vanishing_eq {α γ U frobSq D₀ δ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hτ : 0 < τ) (hδ : 0 < δ) (k : ℕ) :
    etaOpt α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) k =
      γ * (τ : ℝ) * hVanishing α γ U frobSq D₀ τ δ k /
        (δ + 2 * γ * U * (τ : ℝ) * hVanishing α γ U frobSq D₀ τ δ k) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  rw [etaOpt_def, hVanishing_def, hSeq_def]; field_simp

/-- Vanishing-noise step-size limit at `k = 0`:
`etaOpt α γ U (τ * frobSq * D₀ / (α * δ)) 0 → 1 / (2 * U)` as `δ → 0^+`. -/
theorem tendsto_etaOpt_vanishing_zero {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) :
    Tendsto (fun δ ↦ etaOpt α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) 0) (𝓝[>] 0)
      (𝓝 (1 / (2 * U))) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hev : (fun δ ↦ etaOpt α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) 0) =ᶠ[𝓝[>] 0]
      fun δ ↦ γ * (τ : ℝ) * (frobSq * D₀) / (δ + 2 * γ * U * (τ : ℝ) * (frobSq * D₀)) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    rw [etaOpt_vanishing_eq hα hτ hδ_pos 0, hVanishing_def, hSeq_def, betaSeq_zero,
      show α * δ * ((τ : ℝ) * frobSq * D₀ / (α * δ)) / (τ : ℝ) = frobSq * D₀ by field_simp]
  have hden_lim : Tendsto (fun δ : ℝ ↦ δ + 2 * γ * U * (τ : ℝ) * (frobSq * D₀)) (𝓝[>] 0)
      (𝓝 (0 + 2 * γ * U * (τ : ℝ) * (frobSq * D₀))) :=
    Tendsto.add continuousWithinAt_id tendsto_const_nhds
  have hlim := (tendsto_const_nhds (x := γ * (τ : ℝ) * (frobSq * D₀))).div hden_lim
    (by positivity : 0 + 2 * γ * U * (τ : ℝ) * (frobSq * D₀) ≠ 0)
  rw [show γ * (τ : ℝ) * (frobSq * D₀) / (0 + 2 * γ * U * (τ : ℝ) * (frobSq * D₀)) =
    1 / (2 * U) by field_simp; ring] at hlim
  exact hlim.congr' hev.symm

/-- Vanishing-noise step-size limit for all `k` under `\alpha \gamma < 4 U`:
`etaOpt α γ U (τ * frobSq * D₀ / (α * δ)) k → 1 / (2 * U)` as `δ → 0^+`. -/
theorem tendsto_etaOpt_vanishing {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ < 4 * U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (k : ℕ) :
    Tendsto (fun δ ↦ etaOpt α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) k) (𝓝[>] 0)
      (𝓝 (1 / (2 * U))) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hr_pos : 0 < 1 - α * γ / (4 * U) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hαγ)
  have hL_pos : 0 < frobSq * (1 - α * γ / (4 * U)) ^ k * D₀ := by positivity
  have hh := tendsto_hVanishing hα hγ hU hαγ.le hfrob hD₀ hτ k
  have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have hquot := ((tendsto_const_nhds (x := γ * (τ : ℝ))).mul hh).div
    (hid.add ((tendsto_const_nhds (x := 2 * γ * U * (τ : ℝ))).mul hh)) (by positivity)
  have hval :
      γ * (τ : ℝ) * (frobSq * (1 - α * γ / (4 * U)) ^ k * D₀) /
          (0 + 2 * γ * U * (τ : ℝ) * (frobSq * (1 - α * γ / (4 * U)) ^ k * D₀)) =
        1 / (2 * U) := by
    rw [zero_add, div_eq_iff (by positivity)]; field_simp
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (etaOpt_vanishing_eq hα hτ hδ k).symm

/-- Boundary vanishing-noise step-size limit when `\alpha \gamma = 4 U`:
`etaOpt α γ U (τ * frobSq * D₀ / (α * δ)) k → 1 / (2 * U * (k + 1))` as `δ → 0^+`. -/
theorem tendsto_etaOpt_vanishing_boundary {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ = 4 * U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (k : ℕ) :
    Tendsto (fun δ ↦ etaOpt α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) k) (𝓝[>] 0)
      (𝓝 (1 / (2 * U * ((k : ℝ) + 1)))) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hev : (fun δ ↦ etaOpt α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) k) =ᶠ[𝓝[>] 0]
      fun δ ↦ 1 / (2 * U * (δ / (2 * γ * U * (τ : ℝ) * frobSq * D₀) + (k : ℝ) + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    have hβ₀ : 0 < (τ : ℝ) * frobSq * D₀ / (α * δ) := by positivity
    rw [etaOpt_eq_lambertZ hα hγ hU hαγ.le hβ₀ k, lambertZ_eq_add_nat hα hγ hU hαγ hβ₀ k,
      show lambertZ α γ U ((τ : ℝ) * frobSq * D₀ / (α * δ)) 0 =
        δ / (2 * γ * U * (τ : ℝ) * frobSq * D₀) by simp only [lambertZ, betaSeq_zero]; field_simp,
      add_assoc]
  have hz_lim : Tendsto (fun δ : ℝ ↦ δ / (2 * γ * U * (τ : ℝ) * frobSq * D₀) + (k : ℝ) + 1)
      (𝓝[>] 0) (𝓝 (0 / (2 * γ * U * (τ : ℝ) * frobSq * D₀) + (k : ℝ) + 1)) :=
    Tendsto.add (Tendsto.add (continuousWithinAt_id.div_const _) tendsto_const_nhds)
      tendsto_const_nhds
  have hden_lim : Tendsto
      (fun δ : ℝ ↦ 2 * U * (δ / (2 * γ * U * (τ : ℝ) * frobSq * D₀) + (k : ℝ) + 1))
      (𝓝[>] 0) (𝓝 (2 * U * ((k : ℝ) + 1))) := by
    simpa [zero_div, zero_add, add_assoc] using (tendsto_const_nhds (x := 2 * U)).mul hz_lim
  exact ((tendsto_const_nhds (x := (1 : ℝ))).div hden_lim (by positivity)).congr' hev.symm

private lemma tendsto_const_mul_sq_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ c * x ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun x : ℝ ↦ c * x ^ 2) := continuous_const.mul (continuous_pow 2)
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos hc (sq_pos_of_pos hx)

private lemma hVanishing_scale_isBigO {α γ U frobSq D₀ c : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (hc : 0 < c) (k : ℕ) :
    (fun s : ℝ ↦ hVanishing α γ U frobSq D₀ τ (c * s ^ 2) k -
        frobSq * (1 - α * γ / (4 * U)) ^ k * D₀) =O[𝓝[>] 0] (fun s ↦ s ^ 2) :=
  ((hVanishing_sub_isBigO hα hγ hU hαγ hfrob hD₀ hτ k).comp_tendsto
    (tendsto_const_mul_sq_nhdsGT hc)).trans ((isBigO_refl _ _).const_mul_left c)

private lemma hVanishing_scale_eventually_le_exp {α γ U frobSq D₀ c : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (hc : 0 < c) (k : ℕ) :
    ∃ C > 0, ∀ᶠ s in 𝓝[>] 0,
      hVanishing α γ U frobSq D₀ τ (c * s ^ 2) k ≤
        frobSq * Real.exp (-α * γ * (k : ℝ) / (4 * U)) * D₀ + C * s ^ 2 := by
  obtain ⟨C, hC, hev⟩ := hVanishing_eventually_le_exp hα hγ hU hαγ hfrob hD₀ hτ k
  refine ⟨C * c, mul_pos hC hc, ?_⟩
  filter_upwards [(tendsto_const_mul_sq_nhdsGT hc).eventually hev] with s hs
  simpa [mul_assoc] using hs

/-- Uniform-weight specialization (`\delta = \alpha \sigma^2`) of the vanishing-noise `O(\delta)`
asymptotic (`\label{cor:asymp}`(1)). -/
theorem hVanishing_uniform_sub_isBigO {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (k : ℕ) :
    (fun σ : ℝ ↦ hVanishing α γ U frobSq D₀ τ (α * σ ^ 2) k -
        frobSq * (1 - α * γ / (4 * U)) ^ k * D₀) =O[𝓝[>] 0] (fun σ ↦ σ ^ 2) :=
  hVanishing_scale_isBigO hα hγ hU hαγ hfrob hD₀ hτ hα k

/-- Uniform-weight specialization (`\delta = \alpha \sigma^2`) of the exponential upper bound
(`\label{cor:asymp}`(1)). -/
theorem hVanishing_uniform_eventually_le_exp {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (k : ℕ) :
    ∃ C > 0, ∀ᶠ σ in 𝓝[>] 0,
      hVanishing α γ U frobSq D₀ τ (α * σ ^ 2) k ≤
        frobSq * Real.exp (-α * γ * (k : ℝ) / (4 * U)) * D₀ + C * σ ^ 2 :=
  hVanishing_scale_eventually_le_exp hα hγ hU hαγ hfrob hD₀ hτ hα k

/-- Optimal-weight specialization (`\delta = (\alpha / \|A\|_F^2) \bar{\sigma}^2`) of the
vanishing-noise `O(\delta)` asymptotic (`\label{cor:asymp}`(1)). -/
theorem hVanishing_noiseOpt_sub_isBigO {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (k : ℕ) :
    (fun σBar : ℝ ↦ hVanishing α γ U frobSq D₀ τ ((α / frobSq) * σBar ^ 2) k -
        frobSq * (1 - α * γ / (4 * U)) ^ k * D₀) =O[𝓝[>] 0] (fun σBar ↦ σBar ^ 2) :=
  hVanishing_scale_isBigO hα hγ hU hαγ hfrob hD₀ hτ (div_pos hα hfrob) k

/-- Optimal-weight specialization (`\delta = (\alpha / \|A\|_F^2) \bar{\sigma}^2`) of the
exponential upper bound (`\label{cor:asymp}`(1)). -/
theorem hVanishing_noiseOpt_eventually_le_exp {α γ U frobSq D₀ : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U)
    (hfrob : 0 < frobSq) (hD₀ : 0 < D₀) (hτ : 0 < τ) (k : ℕ) :
    ∃ C > 0, ∀ᶠ σBar in 𝓝[>] 0,
      hVanishing α γ U frobSq D₀ τ ((α / frobSq) * σBar ^ 2) k ≤
        frobSq * Real.exp (-α * γ * (k : ℝ) / (4 * U)) * D₀ + C * σBar ^ 2 :=
  hVanishing_scale_eventually_le_exp hα hγ hU hαγ hfrob hD₀ hτ (div_pos hα hfrob) k

private lemma lambertZ_late_asymptotics {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) :
    let v := α * γ / (4 * U)
    ∃ C₁ > 0, ∀ᶠ k : ℕ in atTop,
      |lambertZ α γ U β₀ k - (k : ℝ) * v| ≤ C₁ * Real.log (k : ℝ) ∧
        (v / 2) * (k : ℝ) ≤ lambertZ α γ U β₀ k ∧
        1 ≤ (k : ℝ) ∧ 0 < Real.log (k : ℝ) := by
  dsimp only
  set v : ℝ := α * γ / (4 * U)
  set c₀ : ℝ := lambertC0 α γ U β₀
  have hv : 0 < v := by positivity
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; rw [lambertC0_def]; positivity
  have hz₀ := lambertZ_pos hα hγ hU hαγ hβ₀ 0
  set C₁ : ℝ := max (|Real.log c₀| + Real.log (v + 1) + 1) (lambertZ α γ U β₀ 0)
  have hlog_pos_v : 0 < Real.log (v + 1) := Real.log_pos (by linarith)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogk : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  have hexp_top : Tendsto (fun k : ℕ ↦ c₀ * Real.exp ((k : ℝ) * v)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (hnat.atTop_mul_const hv)).const_mul_atTop hc₀
  have hlog_div : Tendsto (fun k : ℕ ↦ C₁ * (Real.log (k : ℝ) / (k : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat).const_mul C₁
    simpa only [Function.comp_def, id_eq, mul_zero] using h0
  refine ⟨C₁, hC₁, ?_⟩
  filter_upwards [hexp_top.eventually_ge_atTop (Real.exp 1), hlogk.eventually_ge_atTop 1,
    hnat.eventually_ge_atTop 1, hnat.eventually_ge_atTop (Real.log c₀),
    hlog_div.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < v / 2))] with
      k hk_exp hk_log hk_one hk_c₀ hk_div
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hX_eq : lambertC0 α γ U β₀ * Real.exp (α * γ * (k : ℝ) / (4 * U)) =
      c₀ * Real.exp ((k : ℝ) * v) := by
    dsimp only [c₀, v]; congr 2; ring
  have hlogX : Real.log (c₀ * Real.exp ((k : ℝ) * v)) = Real.log c₀ + (k : ℝ) * v := by
    rw [Real.log_mul hc₀.ne' (Real.exp_ne_zero _), Real.log_exp]
  have hW_le : Real.log c₀ + (k : ℝ) * v - Real.log (Real.log c₀ + (k : ℝ) * v) ≤
      lambertZ α γ U β₀ k := by
    have h1 := Real.log_sub_log_log_le_lambertW hk_exp
    have h2 := lambertW_le_lambertZ hα hγ hU hαγ hβ₀ k
    rw [hX_eq] at h2
    rw [hlogX] at h1
    exact h1.trans h2
  have hlogX_pos : 0 < Real.log c₀ + (k : ℝ) * v := by
    have h := Real.log_le_log (Real.exp_pos 1) hk_exp
    rw [Real.log_exp, hlogX] at h; linarith
  have hloglog_le : Real.log (Real.log c₀ + (k : ℝ) * v) ≤ Real.log (k : ℝ) + Real.log (v + 1) := by
    have h := Real.log_le_log hlogX_pos
      (by linarith : Real.log c₀ + (k : ℝ) * v ≤ (k : ℝ) * (v + 1))
    rwa [Real.log_mul hk_pos.ne' (by linarith)] at h
  have hlow : -(C₁ * Real.log (k : ℝ)) ≤ lambertZ α γ U β₀ k - (k : ℝ) * v := by
    have h1 : -(|Real.log c₀| * Real.log (k : ℝ)) ≤ Real.log c₀ := by
      linarith [neg_abs_le (Real.log c₀), le_mul_of_one_le_right (abs_nonneg (Real.log c₀)) hk_log]
    have h2 := le_mul_of_one_le_right hlog_pos_v.le hk_log
    have h3 : (|Real.log c₀| + Real.log (v + 1) + 1) * Real.log (k : ℝ) ≤ C₁ * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlogk_pos.le
    linarith
  have hhigh : lambertZ α γ U β₀ k - (k : ℝ) * v ≤ C₁ * Real.log (k : ℝ) := by
    have h1 := lambertZ_le hα hγ hU hαγ hβ₀ k
    have h2 : lambertZ α γ U β₀ 0 ≤ C₁ := le_max_right _ _
    have h3 : C₁ ≤ C₁ * Real.log (k : ℝ) := le_mul_of_one_le_right hC₁.le hk_log
    dsimp only [v]; linarith
  have habs := abs_le.mpr ⟨hlow, hhigh⟩
  have hC₁_log_le : C₁ * Real.log (k : ℝ) ≤ (v / 2) * (k : ℝ) := by
    have h'' := mul_le_mul_of_nonneg_right hk_div hk_pos.le
    rwa [show C₁ * (Real.log (k : ℝ) / (k : ℝ)) * (k : ℝ) =
      C₁ * Real.log (k : ℝ) by field_simp] at h''
  exact ⟨habs, by linarith [(abs_le.mp habs).1], hk_one, hlogk_pos⟩

/-- Late-iteration two-term remainder for `betaSeq` (`\label{cor:asymp}`(2)):
`betaSeq α γ U β₀ k - 2 / (α ^ 2 * γ ^ 2 * k) =O[atTop] (fun k ↦ Real.log k / k ^ 2)`. -/
theorem betaSeq_sub_isBigO {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) :
    (fun k : ℕ ↦ betaSeq α γ U β₀ k - 2 / (α ^ 2 * γ ^ 2 * (k : ℝ))) =O[atTop]
      (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
  set v : ℝ := α * γ / (4 * U)
  set M : ℝ := 2 * α * γ * U
  have hv : 0 < v := by positivity
  have hM : 0 < M := by positivity
  obtain ⟨C₁, hC₁, hev⟩ := lambertZ_late_asymptotics hα hγ hU hαγ hβ₀
  refine IsBigO.of_bound (2 * C₁ / (M * v ^ 2)) ?_
  filter_upwards [hev] with k ⟨habs, hz_low, hk_one, hlogk_pos⟩
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hz_pos := lambertZ_pos hα hγ hU hαγ hβ₀ k
  have hdiff_eq : betaSeq α γ U β₀ k - 2 / (α ^ 2 * γ ^ 2 * (k : ℝ)) =
      ((k : ℝ) * v - lambertZ α γ U β₀ k) / (M * lambertZ α γ U β₀ k * ((k : ℝ) * v)) := by
    rw [betaSeq_eq_inv_lambertZ hα hγ hU hαγ hβ₀ k]; dsimp only [M, v]; field_simp; ring
  have hden_ge : M * ((v / 2) * (k : ℝ)) * ((k : ℝ) * v) ≤
      M * lambertZ α γ U β₀ k * ((k : ℝ) * v) := by
    nlinarith [mul_le_mul_of_nonneg_left hz_low (by positivity : 0 ≤ M * ((k : ℝ) * v))]
  rw [hdiff_eq, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : 0 < M * lambertZ α γ U β₀ k * ((k : ℝ) * v)),
    abs_sub_comm ((k : ℝ) * v), Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hlogk_pos.le (sq_nonneg _))]
  calc
    |lambertZ α γ U β₀ k - (k : ℝ) * v| / (M * lambertZ α γ U β₀ k * ((k : ℝ) * v))
      ≤ (C₁ * Real.log (k : ℝ)) / (M * ((v / 2) * (k : ℝ)) * ((k : ℝ) * v)) :=
        div_le_div₀ (by positivity) habs (by positivity) hden_ge
    _ = 2 * C₁ / (M * v ^ 2) * (Real.log (k : ℝ) / (k : ℝ) ^ 2) := by field_simp

/-- Multiplicative relative-error rate for `Papers.arxiv_2607_16003.betaSeq` as `k → ∞`. -/
theorem betaSeq_div_sub_one_eventually_le {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) :
    ∃ C, ∀ᶠ k in atTop,
      |betaSeq α γ U β₀ k / (2 / (α ^ 2 * γ ^ 2 * (k : ℝ))) - 1| ≤
        C * (Real.log (k : ℝ) / (k : ℝ)) := by
  set v : ℝ := α * γ / (4 * U)
  have hv : 0 < v := by positivity
  obtain ⟨C₁, hC₁, hev⟩ := lambertZ_late_asymptotics hα hγ hU hαγ hβ₀
  refine ⟨2 * C₁ / v, ?_⟩
  filter_upwards [hev] with k ⟨habs, hz_low, hk_one, hlogk_pos⟩
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hz_pos := lambertZ_pos hα hγ hU hαγ hβ₀ k
  have hratio_eq : betaSeq α γ U β₀ k / (2 / (α ^ 2 * γ ^ 2 * (k : ℝ))) - 1 =
      ((k : ℝ) * v - lambertZ α γ U β₀ k) / lambertZ α γ U β₀ k := by
    rw [betaSeq_eq_inv_lambertZ hα hγ hU hαγ hβ₀ k]; dsimp only [v]; field_simp; ring
  rw [hratio_eq, abs_div, abs_of_pos hz_pos, abs_sub_comm ((k : ℝ) * v)]
  calc
    |lambertZ α γ U β₀ k - (k : ℝ) * v| / lambertZ α γ U β₀ k
      ≤ (C₁ * Real.log (k : ℝ)) / ((v / 2) * (k : ℝ)) :=
        div_le_div₀ (by positivity) habs (by positivity) hz_low
    _ = 2 * C₁ / v * (Real.log (k : ℝ) / (k : ℝ)) := by field_simp

/-- Late-iteration multiplicative relative-error rate for `Papers.arxiv_2607_16003.hSeq`
(`\label{cor:asymp}`(2)):
`hSeq α γ U β₀ trWSigma τ k = (2 * trWSigma / (α * τ * γ ^ 2 * k)) * (1 + O(log k / k))`. -/
theorem hSeq_div_sub_one_eventually_le {α γ U β₀ trWSigma : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀)
    (hτ : 0 < τ) (htr : 0 < trWSigma) :
    ∃ C, ∀ᶠ k in atTop,
      |hSeq α γ U β₀ trWSigma τ k / (2 * trWSigma / (α * (τ : ℝ) * γ ^ 2 * (k : ℝ))) - 1| ≤
        C * (Real.log (k : ℝ) / (k : ℝ)) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  obtain ⟨C, hev⟩ := betaSeq_div_sub_one_eventually_le hα hγ hU hαγ hβ₀
  refine ⟨C, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with k hk_bd hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  rwa [show hSeq α γ U β₀ trWSigma τ k / (2 * trWSigma / (α * (τ : ℝ) * γ ^ 2 * (k : ℝ))) =
    betaSeq α γ U β₀ k / (2 / (α ^ 2 * γ ^ 2 * (k : ℝ))) by rw [hSeq_def]; field_simp]

/-- Uniform-weight specialization (`trWSigma = α * σSq`) of `hSeq_div_sub_one_eventually_le`:
leading decay `2 * σSq / (τ * γ ^ 2 * k)` (`\label{cor:asymp}`(2)). -/
theorem hSeq_uniform_div_sub_one_eventually_le {α γ U β₀ σSq : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀)
    (hτ : 0 < τ) (hσ : 0 < σSq) :
    ∃ C, ∀ᶠ k in atTop,
      |hSeq α γ U β₀ (α * σSq) τ k / (2 * σSq / ((τ : ℝ) * γ ^ 2 * (k : ℝ))) - 1| ≤
        C * (Real.log (k : ℝ) / (k : ℝ)) := by
  obtain ⟨C, hev⟩ := hSeq_div_sub_one_eventually_le hα hγ hU hαγ hβ₀ hτ (mul_pos hα hσ)
  refine ⟨C, ?_⟩
  filter_upwards [hev] with k hk
  rwa [← show 2 * (α * σSq) / (α * (τ : ℝ) * γ ^ 2 * (k : ℝ)) =
    2 * σSq / ((τ : ℝ) * γ ^ 2 * (k : ℝ)) by field_simp]

/-- Optimal-weight specialization (`trWSigma = α * σBarSq / frobSq`) of
`hSeq_div_sub_one_eventually_le`: leading decay `2 * σBarSq / (τ * k * γ ^ 2 * ‖A‖_F^2)`
(`\label{cor:asymp}`(2)). -/
theorem hSeq_noiseOpt_div_sub_one_eventually_le {α γ U β₀ σBarSq frobSq : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀)
    (hτ : 0 < τ) (hσBar : 0 < σBarSq) (hfrob : 0 < frobSq) :
    ∃ C, ∀ᶠ k in atTop,
      |hSeq α γ U β₀ (α * σBarSq / frobSq) τ k /
          (2 * σBarSq / ((τ : ℝ) * (k : ℝ) * γ ^ 2 * frobSq)) - 1| ≤
        C * (Real.log (k : ℝ) / (k : ℝ)) := by
  obtain ⟨C, hev⟩ := hSeq_div_sub_one_eventually_le hα hγ hU hαγ hβ₀ hτ
    (div_pos (mul_pos hα hσBar) hfrob)
  refine ⟨C, ?_⟩
  filter_upwards [hev] with k hk
  rwa [← show 2 * (α * σBarSq / frobSq) / (α * (τ : ℝ) * γ ^ 2 * (k : ℝ)) =
    2 * σBarSq / ((τ : ℝ) * (k : ℝ) * γ ^ 2 * frobSq) by field_simp]

/-- Late-iteration relative-error bound for the adaptive step size (`\label{cor:asymp}`(2)):
`\eta_k / (2 / (\alpha \gamma k + 4 U)) - 1 = O(\log k / k)`. -/
theorem etaOpt_div_sub_one_eventually_le {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) :
    ∃ C, ∀ᶠ k in atTop,
      |etaOpt α γ U β₀ k / (2 / (α * γ * (k : ℝ) + 4 * U)) - 1| ≤
        C * (Real.log (k : ℝ) / (k : ℝ)) := by
  set v : ℝ := α * γ / (4 * U)
  have hv : 0 < v := by positivity
  obtain ⟨C₁, hC₁, hev⟩ := lambertZ_late_asymptotics hα hγ hU hαγ hβ₀
  refine ⟨2 * C₁ / v, ?_⟩
  filter_upwards [hev] with k ⟨habs, hz_low, hk_one, hlogk_pos⟩
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hz_pos := lambertZ_pos hα hγ hU hαγ hβ₀ k
  have hratio_eq :
      etaOpt α γ U β₀ k / (2 / (α * γ * (k : ℝ) + 4 * U)) - 1 =
        ((k : ℝ) * v - lambertZ α γ U β₀ k) / (lambertZ α γ U β₀ k + 1) := by
    rw [etaOpt_eq_lambertZ hα hγ hU hαγ hβ₀ k]; dsimp only [v]; field_simp; ring
  rw [hratio_eq, abs_div, abs_of_pos (by linarith : 0 < lambertZ α γ U β₀ k + 1),
    abs_sub_comm ((k : ℝ) * v)]
  calc
    |lambertZ α γ U β₀ k - (k : ℝ) * v| / (lambertZ α γ U β₀ k + 1)
      ≤ (C₁ * Real.log (k : ℝ)) / ((v / 2) * (k : ℝ)) :=
        div_le_div₀ (by positivity) habs (by positivity) (by linarith)
    _ = 2 * C₁ / v * (Real.log (k : ℝ) / (k : ℝ)) := by field_simp

/-- Late-iteration asymptotic equivalence (`\label{cor:asymp}`(2)):
`\eta_k \sim 2 / (\alpha \gamma k + 4 U)` as `k \to \infty`. -/
theorem etaOpt_isEquivalent {α γ U β₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hαγ : α * γ ≤ 4 * U) (hβ₀ : 0 < β₀) :
    etaOpt α γ U β₀ ~[atTop] (fun k : ℕ ↦ 2 / (α * γ * (k : ℝ) + 4 * U)) := by
  obtain ⟨C, hev⟩ := etaOpt_div_sub_one_eventually_le hα hγ hU hαγ hβ₀
  have hlog : Tendsto (fun k : ℕ ↦ C * (Real.log (k : ℝ) / (k : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul C
    simpa only [Function.comp_def, id_eq, mul_zero] using h0
  have hdiff_zero : Tendsto (fun k : ℕ ↦ etaOpt α γ U β₀ k /
      (2 / (α * γ * (k : ℝ) + 4 * U)) - 1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hev] with k hk
    simpa only [Real.norm_eq_abs] using hk
  exact isEquivalent_of_tendsto_one (by simpa [Pi.div_def] using hdiff_zero.add_const 1)

/-- Over-relaxation threshold (`\label{rem:regimes}`): `0 < U < 1 / 2` implies `1 < 1 / (2 * U)`. -/
theorem one_lt_inv_two_mul_of_lt_half {U : ℝ} (hU : 0 < U) (hU_lt : U < 1 / 2) :
    1 < 1 / (2 * U) := by rw [one_lt_div (by positivity)]; linarith

/-- Over-relaxation threshold (`\label{rem:regimes}`): `0 < U < 1 / 4` implies `2 < 1 / (2 * U)`. -/
theorem two_lt_inv_two_mul_of_lt_quarter {U : ℝ} (hU : 0 < U) (hU_lt : U < 1 / 4) :
    2 < 1 / (2 * U) := by rw [lt_div_iff₀ (by positivity)]; linarith

/-- For `\alpha = 1`, `\tau = 1`, and uniform weights `w = fun _ ↦ 1`, the maximum admissible step
equals `1` (`\label{rem:regimes}`). -/
theorem inv_two_mul_specMax_uniform_one {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) : 1 / (2 * specMax (aabkMatrix A (fun _ ↦ (1 : ℝ)) 1 1)) = 1 := by
  rw [specMax_aabkMatrix_uniform one_pos zero_le_one hA]; norm_num

/-- Over-relaxation regime under uniform weights with `\alpha = 1` (`\label{rem:regimes}`):
whenever `2 < stableRank A`, for sufficiently large `\tau`, `2 < 1 / (2 * \sigma_{\max}(T))`. -/
theorem two_lt_inv_two_mul_specMax_uniform {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) (hsr : 2 < stableRank A) :
    ∀ᶠ τ in atTop, 2 < 1 / (2 * specMax (aabkMatrix A (fun _ ↦ (1 : ℝ)) 1 τ)) := by
  have hlim := tendsto_specMax_aabkMatrix_uniform A (zero_le_one' ℝ) hA
  have hlim_lt : 1 * specMax A ^ 2 / (2 * frobNormSq A) < 1 / 4 := by
    have hspec : 0 < specMax A ^ 2 := sq_pos_of_pos (specMax_pos hA)
    have hfrob : 0 < frobNormSq A := frobNormSq_pos hA
    have hsr' : 2 < frobNormSq A / specMax A ^ 2 := by rwa [← stableRank_def]
    have hmul : 2 * specMax A ^ 2 < frobNormSq A := (lt_div_iff₀ hspec).mp hsr'
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  filter_upwards [hlim.eventually (Iio_mem_nhds hlim_lt), eventually_ge_atTop 1] with τ hτ_lt hτ1
  exact two_lt_inv_two_mul_of_lt_quarter
    (specMax_aabkMatrix_pos A hτ1 (zero_le_one' ℝ) fun _ ↦ zero_lt_one) hτ_lt

end AsymptoticRegimes

/-! ### 4. Heuristic Hyperparameter Estimators (`\label{sec:hyper}`) -/

section HyperparameterEstimators

/-- Heuristic estimator `\tilde{\gamma}` of `\gamma` from an auxiliary constant-step run
(`dval j = D_f^{x_j^*}(x_j, x_N)`, `\label{gamma-tilde}`). -/
noncomputable def gammaTilde (α specT : ℝ) (N₀ : ℕ) (dval : ℕ → ℝ) : ℝ :=
  (4 * specT / α) * (1 - (N₀ : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N₀, dval j / dval (j - 1))

/-- Definitional formula for `Papers.arxiv_2607_16003.gammaTilde`. -/
theorem gammaTilde_def (α specT : ℝ) (N₀ : ℕ) (dval : ℕ → ℝ) :
    gammaTilde α specT N₀ dval =
      (4 * specT / α) * (1 - (N₀ : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N₀, dval j / dval (j - 1)) := rfl

/-- Heuristic estimator `\tilde{\beta}_0` of `\beta_0` from the plateau phase of an auxiliary
constant-step run (`\label{beta_0_tilde}`). -/
noncomputable def beta0Tilde (α specT gammaEst : ℝ) (N₁ N : ℕ) (dval : ℕ → ℝ) : ℝ :=
  (2 * α * specT)⁻¹ * ((gammaEst / (N₁ : ℝ)) * ∑ j ∈ Finset.Ico (N - N₁) N, dval j / dval 0)⁻¹

/-- Definitional formula for `Papers.arxiv_2607_16003.beta0Tilde`. -/
theorem beta0Tilde_def (α specT gammaEst : ℝ) (N₁ N : ℕ) (dval : ℕ → ℝ) :
    beta0Tilde α specT gammaEst N₁ N dval =
      (2 * α * specT)⁻¹ *
        ((gammaEst / (N₁ : ℝ)) * ∑ j ∈ Finset.Ico (N - N₁) N, dval j / dval 0)⁻¹ := rfl

/-- Exact recovery of `\gamma` by `Papers.arxiv_2607_16003.gammaTilde` under exact geometric decay
`dval j = (1 - \alpha \gamma / (4 \mathrm{specT})) dval (j - 1)` on `1 ≤ j ≤ N₀`. -/
theorem gammaTilde_eq_of_geometric {α specT γ : ℝ} {N₀ : ℕ} {dval : ℕ → ℝ}
    (hN₀ : 0 < N₀) (hα : α ≠ 0) (hT : specT ≠ 0)
    (hgeom : ∀ j ∈ Finset.Icc 1 N₀, dval j = (1 - α * γ / (4 * specT)) * dval (j - 1))
    (hd : ∀ j ∈ Finset.Icc 1 N₀, dval (j - 1) ≠ 0) :
    gammaTilde α specT N₀ dval = γ := by
  have hN₀_ne : (N₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN₀).ne'
  have hsum : ∑ j ∈ Finset.Icc 1 N₀, dval j / dval (j - 1) =
      (N₀ : ℝ) * (1 - α * γ / (4 * specT)) := by
    have hterm : ∀ j ∈ Finset.Icc 1 N₀, dval j / dval (j - 1) = 1 - α * γ / (4 * specT) :=
      fun j hj ↦ by rw [hgeom j hj, mul_div_cancel_right₀ _ (hd j hj)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show N₀ + 1 - 1 = N₀ by omega]
  rw [gammaTilde_def, hsum]; field_simp; ring

/-- Exact recovery of `\beta_0` by `Papers.arxiv_2607_16003.beta0Tilde` under an exact plateau
`dval j / dval 0 = 1 / (2 \gamma \alpha \mathrm{specT} \beta_0)` on `N - N₁ ≤ j < N`. -/
theorem beta0Tilde_eq_of_plateau {α specT γ β₀ : ℝ} {N₁ N : ℕ} {dval : ℕ → ℝ}
    (hN₁ : 0 < N₁) (hN : N₁ ≤ N) (hα : α ≠ 0) (hT : specT ≠ 0) (hγ : γ ≠ 0) (hβ₀ : β₀ ≠ 0)
    (hplat : ∀ j ∈ Finset.Ico (N - N₁) N, dval j / dval 0 = 1 / (2 * γ * α * specT * β₀)) :
    beta0Tilde α specT γ N₁ N dval = β₀ := by
  have hN₁_ne : (N₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN₁).ne'
  have hsum : ∑ j ∈ Finset.Ico (N - N₁) N, dval j / dval 0 =
      (N₁ : ℝ) * (1 / (2 * γ * α * specT * β₀)) := by
    rw [Finset.sum_congr rfl hplat, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show N - (N - N₁) = N₁ by omega]
  rw [beta0Tilde_def, hsum]; field_simp

/-- Exact recovery of `\beta_0` by `beta0Tilde` from unnormalized plateau values
`dval j = dval 0 / (2 \gamma \alpha \mathrm{specT} \beta_0)` when `dval 0 ≠ 0`. -/
theorem beta0Tilde_eq_of_plateau_val {α specT γ β₀ : ℝ} {N₁ N : ℕ} {dval : ℕ → ℝ}
    (hN₁ : 0 < N₁) (hN : N₁ ≤ N) (hα : α ≠ 0) (hT : specT ≠ 0) (hγ : γ ≠ 0) (hβ₀ : β₀ ≠ 0)
    (hd₀ : dval 0 ≠ 0)
    (hplat : ∀ j ∈ Finset.Ico (N - N₁) N, dval j = dval 0 / (2 * γ * α * specT * β₀)) :
    beta0Tilde α specT γ N₁ N dval = β₀ := by
  refine beta0Tilde_eq_of_plateau hN₁ hN hα hT hγ hβ₀ fun j hj ↦ ?_
  rw [hplat j hj]; field_simp

/-- Deterministic unrolling of a contractive affine recurrence (`\label{sec:hyper}`):
if `∀ k, u (k + 1) ≤ r * u k + c` with `0 ≤ r < 1` and `0 ≤ c`, then
`u k ≤ r ^ k * u 0 + c / (1 - r)` for all `k`. -/
theorem geometric_recurrence_unroll {u : ℕ → ℝ} {r c : ℝ}
    (hr_nn : 0 ≤ r) (hr_lt : r < 1) (hc : 0 ≤ c) (hrec : ∀ k, u (k + 1) ≤ r * u k + c) (k : ℕ) :
    u k ≤ r ^ k * u 0 + c / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  induction k with
  | zero => simpa using le_add_of_nonneg_right (a := u 0) (div_nonneg hc h1r.le)
  | succ k ih =>
    have hstep := hrec k
    have hmul := mul_le_mul_of_nonneg_left ih hr_nn
    have hid : r * (r ^ k * u 0 + c / (1 - r)) + c = r ^ (k + 1) * u 0 + c / (1 - r) := by
      rw [pow_succ']; field_simp [h1r.ne']; ring
    linarith

/-- Constant-step specialization of `geometric_recurrence_unroll` for `\eta_k =
1 / (2 \mathrm{specT})` (`\label{sec:hyper}`): from
`u (k + 1) ≤ (1 - \alpha \gamma / (4 \mathrm{specT})) u k + cNoise / (8 \tau \mathrm{specT}^2)`
follows `u k ≤ (1 - \alpha \gamma / (4 \mathrm{specT})) ^ k u 0 +
cNoise / (2 \tau \alpha \gamma \mathrm{specT})`. -/
theorem geometric_recurrence_unroll_constStep {u : ℕ → ℝ} {α γ specT cNoise : ℝ} {τ : ℕ}
    (hα : 0 < α) (hγ : 0 < γ) (hT : 0 < specT) (hαγ : α * γ ≤ 4 * specT)
    (hτ : 0 < τ) (hcNoise : 0 ≤ cNoise)
    (hrec : ∀ k, u (k + 1) ≤
      (1 - α * γ / (4 * specT)) * u k + cNoise / (8 * (τ : ℝ) * specT ^ 2)) (k : ℕ) :
    u k ≤ (1 - α * γ / (4 * specT)) ^ k * u 0 + cNoise / (2 * (τ : ℝ) * α * γ * specT) := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hr_nn : 0 ≤ 1 - α * γ / (4 * specT) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hαγ)
  have hr_lt : 1 - α * γ / (4 * specT) < 1 := by
    have : 0 < α * γ / (4 * specT) := by positivity
    linarith
  have h := geometric_recurrence_unroll hr_nn hr_lt (by positivity) hrec k
  rwa [show (cNoise / (8 * (τ : ℝ) * specT ^ 2)) / (1 - (1 - α * γ / (4 * specT))) =
    cNoise / (2 * (τ : ℝ) * α * γ * specT) by field_simp; ring] at h

end HyperparameterEstimators

end Papers.arxiv_2607_16003

