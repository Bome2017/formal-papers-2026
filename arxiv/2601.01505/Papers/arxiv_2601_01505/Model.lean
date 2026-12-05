module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Ioffredi, Stefano Marmi, Matteo
   Tanzi, "Chaos and Synchronization in Financial Leverages Dynamics: Modeling Systemic Risk
   with Coupled Unimodal Maps", arXiv:2601.01505 (v2), https://arxiv.org/abs/2601.01505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Unimodal Leverage Dynamics: Model Derivation and Viability Domain

This module formalizes the mathematical model of financial leverage dynamics introduced in
Sections 1, 2, and 3.1 of Ioffredi, Marmi, and Tanzi (`arXiv:2601.01505v2`):

1. **VaR regulation and Chebyshev tail bound (Section 1, `main.tex`, lines 123–149)**:
   `var_chebyshev_tail_le` proves the Chebyshev left-tail bound
   $P(r^p \le -\Lambda_{\mathrm{VaR}}) \le P(|r^p - \mu| \ge \mu + \Lambda_{\mathrm{VaR}}) \le
   \sigma^2 / (\mu + \Lambda_{\mathrm{VaR}})^2$ for an $L^2$ portfolio return $r^p$, and
   `var_leverage_bound_of_chebyshev` derives the resulting VaR leverage bounds
   $A / E \le 1 / \Lambda_{\mathrm{VaR}} \le 1 / (\sigma / \sqrt{P_{\mathrm{VaR}}} - \mu)$ and the
   stringent bound $1 / \Lambda_{\mathrm{VaR}} \le \sqrt{P_{\mathrm{VaR}}} / \sigma = (\alpha
   \sigma)^{-1}$.
2. **Parameters and leverage maps (Section 2, `main.tex`, lines 188, 219–225; Section 3, lines
   262, 284–285)**: `ModelParams` stores the Value-at-Risk multiplier $\alpha > 0$, market
   liquidity parameter $\gamma > 0$, and asymptotic exogenous return variance
   $\Sigma_\varepsilon > 0$ (together with `stdParams` for $\alpha = 1.64$, $\gamma = 100$,
   $\Sigma_\varepsilon = 0.0015^2$). `singleMap` defines the single-bank unimodal leverage map
   $T(x)$, `coupledMap` / `coupledStep` define the $N$-bank mean-field coupled system
   $T_i(\lambda_1, \dots, \lambda_N)$, `twoBankStep` specializes to $N = 2$, and
   `twoBankStep_diag_eq` captures synchronization along the diagonal.
3. **Microfoundation from VaR targeting and fast-timescale rebalancing (`\label{Sec:Model}`,
   `main.tex`, lines 345–456)**: `rebalance_demand_eq`, `ar1_coeff_eq_of_const_weights`,
   `priceImpact_return_eq`, `one_sub_ar1_coeff_eq`, `abs_ar1_coeff_le_one_iff`, and
   `leverage_update_of_var_recursion` derive the coupled deterministic map from linear price
   impact, constant asset weights $\pi_i$, AR(1) stationarity
   $|\phi_t| \le 1 \iff \sum_i \pi_i \lambda_{i,t} \le 1 + \gamma$, and exponentially weighted
   variance estimation.
4. **Viability domain and intended-domain non-vacuity (`main.tex`, lines 455–456)**:
   `ViableSetN` and `ViableSet` define the invariant viability domain $\mathcal{V}$ where
   $\lambda_{i,t} \ge 1$ and $\sum_i \pi_i \lambda_{i,t} < 1 + \gamma$ for all $t \in \mathbb{N}$.
   `Icc_prod_subset_viableSet` and `diag_fixedPt_mem_viableSet` provide sufficient conditions for
   invariant rectangles and equilibrium trajectories in $\mathcal{V}$.

## Main declarations

- `var_chebyshev_tail_le`, `var_leverage_bound_of_chebyshev`: Section 1 VaR Chebyshev tail and
  leverage upper bounds.
- `ModelParams`, `stdParams`: model parameters and standard simulation values.
- `singleMap`, `coupledMap`, `coupledStep`, `twoBankStep`, `twoBankStep_diag_eq`: single-bank and
  coupled leverage maps and diagonal reduction.
- `rebalance_demand_eq`, `ar1Coeff`, `ar1_coeff_eq_of_const_weights`, `priceImpact_return_eq`,
  `one_sub_ar1_coeff_eq`, `abs_ar1_coeff_le_one_iff`, `leverage_update_of_var_recursion`: model
  derivation identities.
- `ViableSetN`, `ViableSet`, `Icc_prod_subset_viableSet`, `diag_fixedPt_mem_viableSet`:
  viability sets and non-vacuity criteria.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.01505v2`), Section 1
(lines 123–149), Section 2 (lines 188, 219–225), and Section 3 (`\label{Eq:LevEvolution}` line 262,
lines 284–285, `\label{Sec:Model}` lines 345–456, `\label{eq:fond}` line 364, `\label{eq:sigma}`
line 421, `\label{eq:2}` line 440, `\label{eq:5}` line 446).

## Formalization notes

- In Eq. `\ref{Eq:LevEvolution}` (`main.tex`, line 262), the upper summation limit in the
  denominator was printed as $\sum_{i=1}^2 \pi_i \lambda_{i,t-1}$ instead of
  $\sum_{j=1}^N \pi_j \lambda_{j,t-1}$; Eq. `\ref{eq:5}` (line 446) gives the general $N$-bank
  formula used in `coupledMap`. `stdParams_eq_levEvolution_truncated_counterexample` proves that
  the truncated 2-term sum gives a strictly different leverage update for $N = 3$ on `stdParams`.
- In Section 3.1 (`main.tex`, lines 412 and 416), the AR(1) feedback coefficient was printed as
  $\phi_t = \frac{\sum_{i=1}^N (\lambda_{i,t}\pi_i - 1)}{\gamma}$ instead of
  $\phi_t = \frac{\sum_{i=1}^N (\lambda_{i,t} - 1)\pi_i}{\gamma}$ (`ar1Coeff`), which is the
  algebraic consequence of line 399 under $\pi_i = A^\star_i / \sum_a A^\star_a$ and matches
  Eq. `\ref{eq:5}` and line 455. `printed_ar1Coeff_ne_ar1Coeff` proves the exact offset
  $-(N - 1)/\gamma \ne 0$ for all $N \ge 2$ with $\sum_{i=1}^N \pi_i = 1$, and
  `stdParams_printed_ar1Coeff_counterexample` provides a concrete $N = 2$ witness on `stdParams`.
-/

namespace Papers.arxiv_2601_01505

@[expose] public section

/-! ### Section 1 (`main.tex`, lines 123–149): VaR Constraint and Chebyshev Bound -/

open scoped ProbabilityTheory in
/-- Chebyshev left-tail bound for portfolio returns (`main.tex`, lines 131–139):
for an $L^2$ portfolio return $r^p$ under a probability measure $P$ with mean $\mu = P[r^p]$ and
VaR threshold $\Lambda_{\mathrm{VaR}}$ satisfying $\mu + \Lambda_{\mathrm{VaR}} > 0$,
$$P(r^p \le -\Lambda_{\mathrm{VaR}}) \le P(|r^p - \mu| \ge \mu + \Lambda_{\mathrm{VaR}})
  \le \mathrm{ofReal}\!\left(\frac{\mathrm{Var}(r^p)}{(\mu + \Lambda_{\mathrm{VaR}})^2}\right).$$ -/
theorem var_chebyshev_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {rP : Ω → ℝ} (hrP : MeasureTheory.MemLp rP 2 P)
    {ΛVaR : ℝ} (hpos : 0 < P[rP] + ΛVaR) :
    P {ω | rP ω ≤ -ΛVaR} ≤ P {ω | P[rP] + ΛVaR ≤ |rP ω - P[rP]|} ∧
      P {ω | rP ω ≤ -ΛVaR} ≤
        ENNReal.ofReal (ProbabilityTheory.variance rP P / (P[rP] + ΛVaR) ^ 2) := by
  have hsub : {ω | rP ω ≤ -ΛVaR} ⊆ {ω | P[rP] + ΛVaR ≤ |rP ω - P[rP]|} := by
    intro ω hω
    change rP ω ≤ -ΛVaR at hω
    change P[rP] + ΛVaR ≤ |rP ω - P[rP]|
    have h1 : P[rP] + ΛVaR ≤ -(rP ω - P[rP]) := by linarith
    exact h1.trans (neg_le_abs _)
  have hmeas : P {ω | rP ω ≤ -ΛVaR} ≤ P {ω | P[rP] + ΛVaR ≤ |rP ω - P[rP]|} :=
    MeasureTheory.measure_mono hsub
  have hcheb : P {ω | P[rP] + ΛVaR ≤ |rP ω - P[rP]|} ≤
      ENNReal.ofReal (ProbabilityTheory.variance rP P / (P[rP] + ΛVaR) ^ 2) :=
    ProbabilityTheory.meas_ge_le_variance_div_sq hrP hpos
  exact ⟨hmeas, hmeas.trans hcheb⟩

/-- Algebraic VaR leverage bounds from Section 1 (`main.tex`, lines 130, 140–149):
when $\Lambda_{\mathrm{VaR}} \ge \sigma / \sqrt{P_{\mathrm{VaR}}} - \mu > 0$ and the maximum
loss constraint $A \Lambda_{\mathrm{VaR}} \le E$ holds with $A \ge 0$, $E > 0$, $\sigma > 0$,
and $P_{\mathrm{VaR}} > 0$:
(a) the Chebyshev tail bound satisfies $\sigma^2 / (\mu + \Lambda_{\mathrm{VaR}})^2 \le
P_{\mathrm{VaR}}$,
(b) leverage satisfies $A / E \le 1 / \Lambda_{\mathrm{VaR}} \le
    1 / (\sigma / \sqrt{P_{\mathrm{VaR}}} - \mu)$ (and $0 \le A / E$), and
(c) under the stricter requirement $\Lambda_{\mathrm{VaR}} \ge \sigma / \sqrt{P_{\mathrm{VaR}}}$
    with $\mu \ge 0$, we obtain $1 / \Lambda_{\mathrm{VaR}} \le \sqrt{P_{\mathrm{VaR}}} / \sigma
    = 1 / (\alpha \sigma)$ for $\alpha = 1 / \sqrt{P_{\mathrm{VaR}}}$. -/
theorem var_leverage_bound_of_chebyshev {σ pVaR μ ΛVaR A E : ℝ}
    (hσ : 0 < σ) (hpVaR : 0 < pVaR) (hA : 0 ≤ A) (hE : 0 < E)
    (hden : 0 < σ / Real.sqrt pVaR - μ)
    (hΛ : σ / Real.sqrt pVaR - μ ≤ ΛVaR)
    (hAE : A * ΛVaR ≤ E) :
    σ ^ 2 / (μ + ΛVaR) ^ 2 ≤ pVaR ∧
      (A / E ≤ 1 / ΛVaR ∧ 1 / ΛVaR ≤ 1 / (σ / Real.sqrt pVaR - μ)) ∧
      (0 ≤ μ → σ / Real.sqrt pVaR ≤ ΛVaR →
        let α := 1 / Real.sqrt pVaR
        1 / ΛVaR ≤ Real.sqrt pVaR / σ ∧ 1 / ΛVaR ≤ 1 / (α * σ) ∧
          Real.sqrt pVaR / σ ≤ 1 / (σ / Real.sqrt pVaR - μ)) ∧
      0 ≤ A / E := by
  have hsqrt_pos : 0 < Real.sqrt pVaR := Real.sqrt_pos.mpr hpVaR
  have hσ_sqrt_pos : 0 < σ / Real.sqrt pVaR := div_pos hσ hsqrt_pos
  have hΛ_pos : 0 < ΛVaR := lt_of_lt_of_le hden hΛ
  have hμΛ_pos : 0 < μ + ΛVaR := lt_of_lt_of_le hσ_sqrt_pos (by linarith)
  have hσ_sqrt_le : σ / Real.sqrt pVaR ≤ μ + ΛVaR := by linarith
  refine ⟨?_, ⟨?_, ?_⟩, ?_, div_nonneg hA hE.le⟩
  · have hσ_le : σ ≤ (μ + ΛVaR) * Real.sqrt pVaR :=
      (div_le_iff₀ hsqrt_pos).mp hσ_sqrt_le
    have hsq : σ ^ 2 ≤ ((μ + ΛVaR) * Real.sqrt pVaR) ^ 2 :=
      pow_le_pow_left₀ hσ.le hσ_le 2
    have hsq' : σ ^ 2 ≤ (μ + ΛVaR) ^ 2 * pVaR := by
      rw [mul_pow, Real.sq_sqrt hpVaR.le] at hsq
      exact hsq
    exact (div_le_iff₀ (sq_pos_of_pos hμΛ_pos)).mpr (by linarith)
  · rw [div_le_div_iff₀ hE hΛ_pos]
    linarith
  · exact one_div_le_one_div_of_le hden hΛ
  · intro hμ hΛ_str α
    have h1 : 1 / ΛVaR ≤ Real.sqrt pVaR / σ := by
      have hdiv : 1 / ΛVaR ≤ 1 / (σ / Real.sqrt pVaR) :=
        one_div_le_one_div_of_le (div_pos hσ hsqrt_pos) hΛ_str
      simpa [one_div_div] using hdiv
    have h2 : 1 / ΛVaR ≤ 1 / (α * σ) := by
      have hαeq : α * σ = σ / Real.sqrt pVaR := by
        dsimp [α]
        ring
      rw [hαeq]
      exact one_div_le_one_div_of_le (div_pos hσ hsqrt_pos) hΛ_str
    have h3 : Real.sqrt pVaR / σ ≤ 1 / (σ / Real.sqrt pVaR - μ) := by
      have hle : σ / Real.sqrt pVaR - μ ≤ σ / Real.sqrt pVaR := by linarith
      have hdiv := one_div_le_one_div_of_le hden hle
      simpa [one_div_div] using hdiv
    exact ⟨h1, h2, h3⟩

/-! ### Section 2 & 3 (`main.tex`, lines 188, 219–225, 262, 284–285): Parameters and Maps -/

/-- Positive financial market parameters for the leverage dynamical system:
Value-at-Risk multiplier $\alpha > 0$, asset liquidity $\gamma > 0$, and limiting exogenous
variance $\Sigma_\varepsilon > 0$. -/
@[ext]
structure ModelParams where
  /-- Value-at-Risk quantile multiplier $\alpha$. -/
  α : ℝ
  /-- Asset market liquidity parameter $\gamma$. -/
  γ : ℝ
  /-- Asymptotic rescaled exogenous return variance $\Sigma_\varepsilon$. -/
  sigmaEps : ℝ
  /-- Positivity of $\alpha$. -/
  hα : 0 < α
  /-- Positivity of $\gamma$. -/
  hγ : 0 < γ
  /-- Positivity of $\Sigma_\varepsilon$. -/
  hSigma : 0 < sigmaEps

/-- Standard simulation parameters from Section 2 (`main.tex`, lines 219–225):
$\alpha = 1.64$, $\gamma = 100$, $\Sigma_\varepsilon = 0.0015^2$. -/
def stdParams : ModelParams where
  α := 1.64
  γ := 100
  sigmaEps := 0.0015 ^ 2
  hα := by norm_num
  hγ := by norm_num
  hSigma := by norm_num

/-- Standard Value-at-Risk quantile multiplier $\alpha = 1.64$. -/
@[simp]
lemma stdParams_α : stdParams.α = 1.64 := rfl

/-- Standard liquidity parameter $\gamma = 100$. -/
@[simp]
lemma stdParams_γ : stdParams.γ = 100 := rfl

/-- Standard asymptotic exogenous return variance $\Sigma_\varepsilon = 0.0015^2$. -/
@[simp]
lemma stdParams_sigmaEps : stdParams.sigmaEps = 0.0015 ^ 2 := rfl

/-- Single-bank unimodal leverage evolution map $T : \mathbb{R} \to \mathbb{R}$ from Section 2
(`main.tex`, line 188):
$$T(x) = \left(\frac{\omega}{x^2} +
  \frac{(1 - \omega)\alpha^2\gamma^2\Sigma_\varepsilon}{(1 + \gamma - x)^2}\right)^{-1/2}.$$ -/
noncomputable def singleMap (p : ModelParams) (ω x : ℝ) : ℝ :=
  (ω / x ^ 2 + (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding for `singleMap`. -/
lemma singleMap_def (p : ModelParams) (ω x : ℝ) :
    singleMap p ω x =
      (ω / x ^ 2 + (1 - ω) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - x) ^ 2) ^
        (-(1 / 2 : ℝ)) :=
  rfl

/-- $i$-th component $T_i(\lambda)$ of the $N$-bank coupled leverage map from
Eq. `\ref{Eq:LevEvolution}` (`main.tex`, line 262) and Eq. `\ref{eq:5}` (`main.tex`, line 446):
$$T_i(\lambda) = \left(\frac{\omega_i}{\lambda_i^2} +
  \frac{(1 - \omega_i)\alpha^2\gamma^2\Sigma_\varepsilon}
       {(1 + \gamma - \sum_{j=1}^N \pi_j \lambda_j)^2}\right)^{-1/2}.$$ -/
noncomputable def coupledMap (p : ModelParams) {N : ℕ} (ω π : Fin N → ℝ) (i : Fin N)
    (x : Fin N → ℝ) : ℝ :=
  (ω i / (x i) ^ 2 +
    (1 - ω i) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps /
      (1 + p.γ - ∑ j : Fin N, π j * x j) ^ 2) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding for `coupledMap`. -/
lemma coupledMap_def (p : ModelParams) {N : ℕ} (ω π : Fin N → ℝ) (i : Fin N) (x : Fin N → ℝ) :
    coupledMap p ω π i x =
      (ω i / (x i) ^ 2 +
        (1 - ω i) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps /
          (1 + p.γ - ∑ j : Fin N, π j * x j) ^ 2) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- Simultaneous update map $T = (T_1, \dots, T_N) : (\mathrm{Fin}\,N \to \mathbb{R}) \to
(\mathrm{Fin}\,N \to \mathbb{R})$ for $N$ banks. -/
noncomputable def coupledStep (p : ModelParams) {N : ℕ} (ω π : Fin N → ℝ) (x : Fin N → ℝ) :
    Fin N → ℝ :=
  fun i ↦ coupledMap p ω π i x

/-- Definitional unfolding for `coupledStep`. -/
lemma coupledStep_def (p : ModelParams) {N : ℕ} (ω π : Fin N → ℝ) (x : Fin N → ℝ) (i : Fin N) :
    coupledStep p ω π x i = coupledMap p ω π i x :=
  rfl

/-- Two-bank specialization $(T_1(\lambda_1, \lambda_2), T_2(\lambda_1, \lambda_2))$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def twoBankStep (p : ModelParams) (ω₁ ω₂ π₁ π₂ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((ω₁ / x.1 ^ 2 +
      (1 - ω₁) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - (π₁ * x.1 + π₂ * x.2)) ^ 2) ^
      (-(1 / 2 : ℝ)),
   (ω₂ / x.2 ^ 2 +
      (1 - ω₂) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - (π₁ * x.1 + π₂ * x.2)) ^ 2) ^
      (-(1 / 2 : ℝ)))

/-- Definitional unfolding for `twoBankStep`. -/
lemma twoBankStep_def (p : ModelParams) (ω₁ ω₂ π₁ π₂ : ℝ) (x : ℝ × ℝ) :
    twoBankStep p ω₁ ω₂ π₁ π₂ x =
      ((ω₁ / x.1 ^ 2 +
          (1 - ω₁) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - (π₁ * x.1 + π₂ * x.2)) ^ 2) ^
          (-(1 / 2 : ℝ)),
       (ω₂ / x.2 ^ 2 +
          (1 - ω₂) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps / (1 + p.γ - (π₁ * x.1 + π₂ * x.2)) ^ 2) ^
          (-(1 / 2 : ℝ))) :=
  rfl

/-- Correspondence between `twoBankStep` and `coupledStep` on `Fin 2`. -/
lemma coupledStep_fin2_eq_twoBankStep (p : ModelParams) (ω₁ ω₂ π₁ π₂ : ℝ) (x : ℝ × ℝ) :
    let v := ![x.1, x.2]
    (coupledStep p ![ω₁, ω₂] ![π₁, π₂] v 0, coupledStep p ![ω₁, ω₂] ![π₁, π₂] v 1) =
      twoBankStep p ω₁ ω₂ π₁ π₂ x := by
  simp [coupledStep_def, coupledMap_def, twoBankStep_def, Fin.sum_univ_two]

/-- Diagonal reduction for `twoBankStep` (`main.tex`, lines 284–285): when both banks share
the same memory $\omega$, the same leverage $x$, and normalized weights $\pi_1 + \pi_2 = 1$,
the two-bank step leaves the diagonal invariant with both coordinates equal to `singleMap p ω x`. -/
lemma twoBankStep_diag_eq (p : ModelParams) (ω π₁ π₂ x : ℝ) (hπ_sum : π₁ + π₂ = 1) :
    twoBankStep p ω ω π₁ π₂ (x, x) = (singleMap p ω x, singleMap p ω x) := by
  have hcomb : π₁ * x + π₂ * x = x := by linear_combination x * hπ_sum
  simp only [twoBankStep_def, singleMap_def, hcomb]

/-- When all banks share the same leverage $x$, the $N$-bank coupled map reduces to the
single-bank unimodal map `singleMap` provided $\sum_{j=1}^N \pi_j = 1$. -/
lemma coupledMap_const_eq_singleMap (p : ModelParams) {N : ℕ} (ω π : Fin N → ℝ)
    (hπ_sum : ∑ j : Fin N, π j = 1) (i : Fin N) (x : ℝ) :
    coupledMap p ω π i (fun _ ↦ x) = singleMap p (ω i) x := by
  have hsum : ∑ j : Fin N, π j * x = x := by
    rw [← Finset.sum_mul, hπ_sum, one_mul]
  simp [coupledMap_def, singleMap_def, hsum]

/-! ### Section 3.1 (`\label{Sec:Model}`, `main.tex`, lines 345–456): Microfoundation -/

/-- Portfolio rebalancing demand identity from Section 3.1 (`main.tex`, lines 377–379):
if desired asset size is $A^\star_{i,s} = \lambda_{i,t} E_{i,s}$, equity evolves by
$E_{i,s} = E_{i,s-} + r_s A^\star_{i,s-}$, and pre-rebalance assets are
$A_{i,s} = A^\star_{i,s-}(1 + r_s)$, then
$A^\star_{i,s} - A_{i,s} = (\lambda_{i,t} - 1) r_s A^\star_{i,s-}$. -/
theorem rebalance_demand_eq {lam eqPrev assetPrev r : ℝ}
    (hAssetPrev : assetPrev = lam * eqPrev) :
    lam * (eqPrev + r * assetPrev) - assetPrev * (1 + r) = (lam - 1) * r * assetPrev := by
  calc
    lam * (eqPrev + r * assetPrev) - assetPrev * (1 + r)
        = (lam * eqPrev) + lam * r * assetPrev - assetPrev - r * assetPrev := by ring
    _ = assetPrev + lam * r * assetPrev - assetPrev - r * assetPrev := by rw [hAssetPrev]
    _ = (lam - 1) * r * assetPrev := by ring

/-- Fast-timescale AR(1) feedback coefficient
$\phi_t = \frac{\sum_{i=1}^N (\lambda_{i,t} - 1)\pi_i}{\gamma}$ from Section 3.1
(`main.tex`, lines 412 and 416). -/
noncomputable def ar1Coeff (p : ModelParams) {N : ℕ} (π lam : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (lam i - 1) * π i) / p.γ

/-- Definitional unfolding for `ar1Coeff`. -/
lemma ar1Coeff_def (p : ModelParams) {N : ℕ} (π lam : Fin N → ℝ) :
    ar1Coeff p π lam = (∑ i : Fin N, (lam i - 1) * π i) / p.γ :=
  rfl

/-- Under constant normalized asset weights $\pi_i = A^\star_i / \sum_j A^\star_j$, the linear
price-impact feedback ratio simplifies to `ar1Coeff` (`main.tex`, lines 390–416). -/
theorem ar1_coeff_eq_of_const_weights (p : ModelParams) {N : ℕ} (π lam asset : Fin N → ℝ)
    (hC : ∑ i : Fin N, asset i ≠ 0) (hπ_def : ∀ i, π i = asset i / ∑ j : Fin N, asset j) :
    (∑ i : Fin N, (lam i - 1) * asset i) / (p.γ * ∑ i : Fin N, asset i) = ar1Coeff p π lam := by
  have hterm : ∀ i, (lam i - 1) * asset i = ((lam i - 1) * π i) * ∑ j : Fin N, asset j := by
    intro i
    rw [hπ_def i]
    field_simp [hC]
  have hnum : ∑ i : Fin N, (lam i - 1) * asset i =
      (∑ i : Fin N, (lam i - 1) * π i) * ∑ j : Fin N, asset j := by
    simp_rw [hterm]
    rw [← Finset.sum_mul]
  rw [hnum, ar1Coeff]
  have hγ : p.γ ≠ 0 := p.hγ.ne'
  field_simp [hC, hγ]

/-- Linear price-impact return recursion (`main.tex`, lines 383–400):
combining total rebalancing demand $D_s = \sum_{i=1}^N (\lambda_{i,t} - 1) r_{s - 1/\mathbb{n}}
A^\star_{i, s - 2/\mathbb{n}}$, market capitalization $C_s = \sum_{i=1}^N A^\star_{i, s -
2/\mathbb{n}}$,
linear price impact $e_s = D_s / (\gamma C_s)$, and normalized weights
$\pi_i = A^\star_{i, s - 2/\mathbb{n}} / C_s$ yields $r_s =
  \phi_t r_{s - 1/\mathbb{n}} + \epsilon_s$. -/
theorem priceImpact_return_eq (p : ModelParams) {N : ℕ} (π lam Aprev : Fin N → ℝ)
    (rPrev ε : ℝ) (hC : ∑ i : Fin N, Aprev i ≠ 0)
    (hπ : ∀ i, π i = Aprev i / ∑ j : Fin N, Aprev j) :
    (∑ i : Fin N, (lam i - 1) * rPrev * Aprev i) / (p.γ * ∑ i : Fin N, Aprev i) + ε =
      ar1Coeff p π lam * rPrev + ε := by
  have hsum : ∑ i : Fin N, (lam i - 1) * rPrev * Aprev i =
      (∑ i : Fin N, (lam i - 1) * Aprev i) * rPrev := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, mul_div_right_comm, ar1_coeff_eq_of_const_weights p π lam Aprev hC hπ]

/-- Algebraic identity $1 - \phi_t = \frac{1 + \gamma - \sum_{i=1}^N \pi_i \lambda_{i,t}}{\gamma}$
whenever $\sum_{i=1}^N \pi_i = 1$. -/
lemma one_sub_ar1_coeff_eq (p : ModelParams) {N : ℕ} (π lam : Fin N → ℝ)
    (hπ_sum : ∑ i : Fin N, π i = 1) :
    1 - ar1Coeff p π lam = (1 + p.γ - ∑ i : Fin N, π i * lam i) / p.γ := by
  have hsum : ∑ i : Fin N, (lam i - 1) * π i = (∑ i : Fin N, π i * lam i) - 1 := by
    calc
      ∑ i : Fin N, (lam i - 1) * π i
          = ∑ i : Fin N, (π i * lam i - π i) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin N, π i * lam i) - ∑ i : Fin N, π i :=
            Finset.sum_sub_distrib (fun i ↦ π i * lam i) (fun i ↦ π i)
      _ = (∑ i : Fin N, π i * lam i) - 1 := by rw [hπ_sum]
  rw [ar1Coeff, hsum]
  have hγ : p.γ ≠ 0 := p.hγ.ne'
  field_simp [hγ]
  ring

/-- AR(1) stationarity condition (`main.tex`, line 455): when $\lambda_{i,t} \ge 1$ and
$\pi_i \ge 0$ with $\sum_{i=1}^N \pi_i = 1$, $|\phi_t| \le 1$ is equivalent to
$\sum_{i=1}^N \pi_i \lambda_{i,t} \le 1 + \gamma$. -/
theorem abs_ar1_coeff_le_one_iff (p : ModelParams) {N : ℕ} (π lam : Fin N → ℝ)
    (hπ_nonneg : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : Fin N, π i = 1)
    (hlam_ge_one : ∀ i, 1 ≤ lam i) :
    |ar1Coeff p π lam| ≤ 1 ↔ ∑ i : Fin N, π i * lam i ≤ 1 + p.γ := by
  have hphi_nonneg : 0 ≤ ar1Coeff p π lam := by
    rw [ar1Coeff]
    refine div_nonneg ?_ p.hγ.le
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr (hlam_ge_one i)) (hπ_nonneg i)
  rw [abs_of_nonneg hphi_nonneg, ar1Coeff, div_le_one p.hγ]
  have hsum : ∑ i : Fin N, (lam i - 1) * π i = (∑ i : Fin N, π i * lam i) - 1 := by
    calc
      ∑ i : Fin N, (lam i - 1) * π i
          = ∑ i : Fin N, (π i * lam i - π i) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin N, π i * lam i) - ∑ i : Fin N, π i :=
            Finset.sum_sub_distrib (fun i ↦ π i * lam i) (fun i ↦ π i)
      _ = (∑ i : Fin N, π i * lam i) - 1 := by rw [hπ_sum]
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- Derivation of Eq. `\ref{eq:2}` / `\ref{eq:5}` / `\ref{Eq:LevEvolution}` (`main.tex`,
lines 262, 364, 421, 440, 446): combining the VaR leverage rule
$\lambda_{i,t} = (\alpha \sigma_{e,t})^{-1}$ (Eq. `\ref{eq:fond}`, line 364),
the exponentially weighted variance recursion
$\sigma_{e,t}^2 = \omega_i \sigma_{e,t-1}^2 + (1-\omega_i)\hat{\sigma}_{e,t}^2$
(Eq. `\ref{eq:sigma}`, line 421), and the limiting AR(1) return variance
$\hat{\sigma}_{e,t}^2 = \Sigma_\varepsilon / (1 - \phi_{t-1})^2$ yields `coupledMap`. -/
theorem leverage_update_of_var_recursion (p : ModelParams) {N : ℕ} (ω π : Fin N → ℝ)
    (hπ_sum : ∑ j : Fin N, π j = 1) (lamPrev lamNext : Fin N → ℝ) (σPrev σNext : Fin N → ℝ)
    (h_prev : ∀ i, lamPrev i = 1 / (p.α * σPrev i))
    (h_next : ∀ i, lamNext i = 1 / (p.α * σNext i))
    (hσ_pos : ∀ i, 0 < σNext i)
    (h_var : ∀ i, (σNext i) ^ 2 =
      ω i * (σPrev i) ^ 2 + (1 - ω i) * (p.sigmaEps / (1 - ar1Coeff p π lamPrev) ^ 2)) :
    ∀ i, lamNext i = coupledMap p ω π i lamPrev := by
  intro i
  have hα : p.α ≠ 0 := p.hα.ne'
  have hγ : p.γ ≠ 0 := p.hγ.ne'
  have h_inv_sq :
      1 / (lamNext i) ^ 2 =
        ω i / (lamPrev i) ^ 2 +
          (1 - ω i) * p.α ^ 2 * p.γ ^ 2 * p.sigmaEps /
            (1 + p.γ - ∑ j : Fin N, π j * lamPrev j) ^ 2 := by
    rw [h_next i, one_div_pow, one_div_one_div, mul_pow, h_var i,
      one_sub_ar1_coeff_eq p π lamPrev hπ_sum]
    have hσ_prev_sq : (σPrev i) ^ 2 = 1 / (p.α ^ 2 * (lamPrev i) ^ 2) := by
      rw [h_prev i]
      field_simp [hα]
    rw [hσ_prev_sq]
    field_simp [hα, hγ]
  have hlam_pos : 0 < lamNext i := by
    rw [h_next i]
    exact one_div_pos.mpr (mul_pos p.hα (hσ_pos i))
  have h_base_pos : 0 < 1 / (lamNext i) ^ 2 := one_div_pos.mpr (sq_pos_of_pos hlam_pos)
  rw [coupledMap_def, ← h_inv_sq]
  calc
    lamNext i = ((lamNext i) ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (lamNext i) 2, ← Real.rpow_mul hlam_pos.le]
      norm_num
    _ = ((1 / (lamNext i) ^ 2)⁻¹) ^ (1 / 2 : ℝ) := by
      congr 1
      field_simp [hlam_pos.ne']
    _ = (1 / (lamNext i) ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.inv_rpow h_base_pos.le, ← Real.rpow_neg h_base_pos.le]

/-! ### Viability Set and Intended-Domain Non-Vacuity -/

/-- The viability set $\mathcal{V} \subseteq \mathbb{R}^N$ (`main.tex`, lines 455–456):
initial vectors $\lambda_0$ whose forward trajectory $\lambda_t = T^t(\lambda_0)$ satisfies
$\lambda_{i,t} \ge 1$ and $\sum_{i=1}^N \pi_i \lambda_{i,t} < 1 + \gamma$ for all $t \in \mathbb{N}$
(ensuring well-definedness of $T$ and AR(1) stationarity $|\phi_t| < 1$). -/
def ViableSetN (p : ModelParams) {N : ℕ} (ω π : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x | ∀ t : ℕ, (∀ i, 1 ≤ (coupledStep p ω π)^[t] x i) ∧
    ∑ i : Fin N, π i * (coupledStep p ω π)^[t] x i < 1 + p.γ}

/-- Membership characterization for `ViableSetN`. -/
lemma mem_viableSetN_iff (p : ModelParams) {N : ℕ} (ω π : Fin N → ℝ) (x : Fin N → ℝ) :
    x ∈ ViableSetN p ω π ↔
      ∀ t : ℕ, (∀ i, 1 ≤ (coupledStep p ω π)^[t] x i) ∧
        ∑ i : Fin N, π i * (coupledStep p ω π)^[t] x i < 1 + p.γ :=
  Iff.rfl

/-- Two-bank specialization $\mathcal{V} \subseteq \mathbb{R}^2$ (`main.tex`, line 456). -/
def ViableSet (p : ModelParams) (ω₁ ω₂ π₁ π₂ : ℝ) : Set (ℝ × ℝ) :=
  {x | ∀ t : ℕ,
    1 ≤ ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).1 ∧
    1 ≤ ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).2 ∧
    π₁ * ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).1 +
      π₂ * ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).2 < 1 + p.γ}

/-- Membership characterization for `ViableSet`. -/
lemma mem_viableSet_iff (p : ModelParams) (ω₁ ω₂ π₁ π₂ : ℝ) (x : ℝ × ℝ) :
    x ∈ ViableSet p ω₁ ω₂ π₁ π₂ ↔
      ∀ t : ℕ,
        1 ≤ ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).1 ∧
        1 ≤ ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).2 ∧
        π₁ * ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).1 +
          π₂ * ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).2 < 1 + p.γ :=
  Iff.rfl

/-- Sufficient condition for a rectangle $[a, b]^2$ with $1 \le a \le b < 1 + \gamma$ to be
forward invariant under `twoBankStep` and hence contained in `ViableSet`. -/
theorem Icc_prod_subset_viableSet (p : ModelParams) {ω₁ ω₂ π₁ π₂ a b : ℝ}
    (hπ₁ : 0 ≤ π₁) (hπ₂ : 0 ≤ π₂) (hπ_sum : π₁ + π₂ = 1)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hbγ : b < 1 + p.γ)
    (hstep : ∀ x ∈ Set.Icc a b ×ˢ Set.Icc a b,
      twoBankStep p ω₁ ω₂ π₁ π₂ x ∈ Set.Icc a b ×ˢ Set.Icc a b) :
    Set.Icc a b ×ˢ Set.Icc a b ⊆ ViableSet p ω₁ ω₂ π₁ π₂ := by
  intro x hx
  have horb : ∀ t : ℕ, (twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x ∈ Set.Icc a b ×ˢ Set.Icc a b := by
    intro t
    induction t with
    | zero => simpa using hx
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  intro t
  have ht := horb t
  refine ⟨le_trans ha1 ht.1.1, le_trans ha1 ht.2.1, ?_⟩
  have hconv : π₁ * ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).1 +
      π₂ * ((twoBankStep p ω₁ ω₂ π₁ π₂)^[t] x).2 ≤ b := by
    nlinarith [ht.1.2, ht.2.2]
  linarith

/-- Any fixed point $y_* \in [1, 1 + \gamma)$ of the single-bank map $T(y_*) = y_*$ gives a
diagonal equilibrium $(y_*, y_*) \in \mathcal{V}$ for any weights $\pi_1, \pi_2 \ge 0$ with
$\pi_1 + \pi_2 = 1$. -/
theorem diag_fixedPt_mem_viableSet (p : ModelParams) {ω π₁ π₂ yStar : ℝ}
    (hπ_sum : π₁ + π₂ = 1) (hy1 : 1 ≤ yStar) (hyγ : yStar < 1 + p.γ)
    (hfix : singleMap p ω yStar = yStar) :
    (yStar, yStar) ∈ ViableSet p ω ω π₁ π₂ := by
  have hstep : twoBankStep p ω ω π₁ π₂ (yStar, yStar) = (yStar, yStar) := by
    rw [twoBankStep_diag_eq p ω π₁ π₂ yStar hπ_sum, hfix]
  intro t
  have hiter : (twoBankStep p ω ω π₁ π₂)^[t] (yStar, yStar) = (yStar, yStar) :=
    Function.IsFixedPt.iterate hstep t
  rw [hiter]
  have hcomb : π₁ * yStar + π₂ * yStar = yStar := by linear_combination yStar * hπ_sum
  exact ⟨hy1, hy1, by linarith⟩

/-! ### Formalized Discrepancy Counterexamples -/

/-- Exact discrepancy for the parenthesization typo in the AR(1) coefficient (`main.tex`,
lines 412 and 416): for any $N \ge 2$ and normalized weights $\sum_{i=1}^N \pi_i = 1$, the
printed expression $\frac{\sum_{i=1}^N (\lambda_i \pi_i - 1)}{\gamma}$ differs from
`ar1Coeff p π lam` $= \frac{\sum_{i=1}^N (\lambda_i - 1)\pi_i}{\gamma}$ by the nonzero offset
$-(N - 1) / \gamma$. -/
theorem printed_ar1Coeff_ne_ar1Coeff (p : ModelParams) {N : ℕ} (hN : 2 ≤ N)
    (π lam : Fin N → ℝ) (hπ_sum : ∑ i : Fin N, π i = 1) :
    (∑ i : Fin N, (lam i * π i - 1)) / p.γ = ar1Coeff p π lam - ((N : ℝ) - 1) / p.γ ∧
      (∑ i : Fin N, (lam i * π i - 1)) / p.γ ≠ ar1Coeff p π lam := by
  have h1 : ∑ i : Fin N, (lam i * π i - 1) = (∑ i : Fin N, lam i * π i) - (N : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have h2 : ∑ i : Fin N, (lam i - 1) * π i = (∑ i : Fin N, lam i * π i) - 1 := by
    calc
      ∑ i : Fin N, (lam i - 1) * π i
          = ∑ i : Fin N, (lam i * π i - π i) := Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin N, lam i * π i) - ∑ i : Fin N, π i :=
            Finset.sum_sub_distrib (fun i ↦ lam i * π i) (fun i ↦ π i)
      _ = (∑ i : Fin N, lam i * π i) - 1 := by rw [hπ_sum]
  have hnum : ∑ i : Fin N, (lam i * π i - 1) =
      (∑ i : Fin N, (lam i - 1) * π i) - ((N : ℝ) - 1) := by
    linarith
  have heq : (∑ i : Fin N, (lam i * π i - 1)) / p.γ =
      ar1Coeff p π lam - ((N : ℝ) - 1) / p.γ := by
    rw [ar1Coeff_def, hnum, sub_div]
  have hN_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hdiff_pos : 0 < ((N : ℝ) - 1) / p.γ := div_pos hN_pos p.hγ
  exact ⟨heq, by linarith⟩

/-- Concrete $N = 2$ counterexample on `stdParams` for the AR(1) parenthesization typo
(`main.tex`, lines 412 and 416) with $\pi = (1/2, 1/2)$ and $\lambda = (1, 1)$. -/
theorem stdParams_printed_ar1Coeff_counterexample :
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let lam : Fin 2 → ℝ := ![1, 1]
    (∑ i : Fin 2, (lam i * π i - 1)) / stdParams.γ ≠ ar1Coeff stdParams π lam := by
  refine (printed_ar1Coeff_ne_ar1Coeff stdParams (le_refl 2) ![1 / 2, 1 / 2] ![1, 1] ?_).2
  simp [Fin.sum_univ_two]
  norm_num

/-- Concrete $N = 3$ counterexample on `stdParams` for the upper summation limit typo in
Eq. `\ref{Eq:LevEvolution}` (`main.tex`, line 262): with $\omega = (1/2, 1/2, 1/2)$,
$\pi = (1/3, 1/3, 1/3)$, and $x = (1, 1, 1)$, the truncated 2-term sum $\pi_0 x_0 + \pi_1 x_1$
yields a strictly different leverage update than `coupledMap stdParams ω π 0 x`. -/
theorem stdParams_eq_levEvolution_truncated_counterexample :
    let ω : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let π : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let x : Fin 3 → ℝ := ![1, 1, 1]
    (ω 0 / (x 0) ^ 2 +
      (1 - ω 0) * stdParams.α ^ 2 * stdParams.γ ^ 2 * stdParams.sigmaEps /
        (1 + stdParams.γ - (π 0 * x 0 + π 1 * x 1)) ^ 2) ^ (-(1 / 2 : ℝ)) ≠
      coupledMap stdParams ω π 0 x := by
  intro ω π x
  rw [coupledMap_def]
  have hsum3 : ∑ j : Fin 3, π j * x j = 1 := by
    simp [π, x, Fin.sum_univ_three]
    norm_num
  have hsum2 : π 0 * x 0 + π 1 * x 1 = 2 / 3 := by
    simp [π, x]
    norm_num
  rw [hsum3, hsum2]
  simp only [ω, x, stdParams_α, stdParams_γ, stdParams_sigmaEps, Matrix.cons_val_zero]
  refine ne_of_gt ?_
  exact Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)

end

end Papers.arxiv_2601_01505
