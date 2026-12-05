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

public import PaperLib.Analysis.OrthogonalPolynomials.CharlierZeros
public import Papers.arxiv_2609_35895.HankelDeterminants
public import Papers.arxiv_2609_35895.LaguerreFreud
public import Papers.arxiv_2609_35895.MarkovJFraction
public import Papers.arxiv_2609_35895.TodaPainleve
public import Papers.arxiv_2609_35895.GammaDifferential

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.Exponential

/-!
# Recursive Computation, Cross-Validation, and Classical Charlier Comparison

Formalization of Section 6 (`\label{sec:recursive-computation}`), Section 8
(`\label{sec:numerical-validation}`), Conclusion (`\label{sec:conclusion}`), and Appendix B
(`\label{app:moment-numerics}`) of Hounkonnou (`arXiv:2609.35895v1`):
the sequential local Laguerre--Freud recursive algorithm `(β_n^{\mathrm{LF}}, γ_n^{\mathrm{LF}})`,
exact well-definedness and agreement with the orthogonal-polynomial and Hankel recurrence
coefficients, positivity diagnostics, recursive moment-series accumulation, positive definiteness
of the truncated Hankel moment matrix, exact vanishing of all discrete Laguerre--Freud residuals
and cross-validation discrepancies, and the qualitative recurrence comparison with the classical
Charlier weight `w_{\mathrm{Ch}}(k) = a^k / k!` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.35895».lfRecStep`, `Papers.«arxiv-2609.35895».lfRecPair`,
  `Papers.«arxiv-2609.35895».lfRecBeta`, `Papers.«arxiv-2609.35895».lfRecGamma`:
  sequential local Laguerre--Freud recursion (`\label{sec:recursive-computation}`).
* `Papers.«arxiv-2609.35895».lfRecBeta_eq_betaCoeff`,
  `Papers.«arxiv-2609.35895».lfRecGamma_eq_gammaCoeff`,
  `Papers.«arxiv-2609.35895».lfRecGamma_pos`,
  `Papers.«arxiv-2609.35895».lfRecGamma_ne_mu`:
  exact agreement, positivity diagnostic, and nonvanishing denominators for `\mu > 0`.
* `Papers.«arxiv-2609.35895».momentTerm`, `Papers.«arxiv-2609.35895».truncatedHankelMatrix`,
  `Papers.«arxiv-2609.35895».hankelBeta`, `Papers.«arxiv-2609.35895».hankelGamma`:
  recursive moment terms, truncated Hankel matrix, and Hankel-based reference coefficients
  (`\label{sec:numerical-validation}`, `\label{app:moment-numerics}`).
* `Papers.«arxiv-2609.35895».residualOne`, `Papers.«arxiv-2609.35895».residualTwo`,
  `Papers.«arxiv-2609.35895».maxResidualOne_eq_zero`,
  `Papers.«arxiv-2609.35895».maxResidualTwo_eq_zero`,
  `Papers.«arxiv-2609.35895».maxCrossValidationBeta_eq_zero`,
  `Papers.«arxiv-2609.35895».maxCrossValidationGamma_eq_zero`:
  discrete Laguerre--Freud residuals and exact vanishing of cutoff maxima and cross-validation
  errors.
* `Papers.«arxiv-2609.35895».classicalCharlierWeight`,
  `Papers.«arxiv-2609.35895».classicalCharlierInner`,
  `Papers.«arxiv-2609.35895».classicalCharlierPoly`,
  `Papers.«arxiv-2609.35895».classicalCharlier_three_term_recurrence`,
  `Papers.«arxiv-2609.35895».classicalCharlierBeta_eq`,
  `Papers.«arxiv-2609.35895».classicalCharlierGamma_eq`,
  `Papers.«arxiv-2609.35895».tendsto_classicalCharlierGamma_atTop`,
  `Papers.«arxiv-2609.35895».subdiagonal_qualitative_contrast`:
  classical Charlier weight, monic orthogonal polynomials, explicit recurrence coefficients
  `\beta_n^{\mathrm{Ch}} = n + a` and `\gamma_n^{\mathrm{Ch}} = n a`, and qualitative subdiagonal
  divergence `\gamma_n^{\mathrm{Ch}} \to +\infty` vs bounded convergence `\gamma_n \to \mu`.

## Source correspondence

`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`
(`arXiv:2609.35895v1`):
`\label{sec:recursive-computation}`, `\label{eq:algorithm-beta-zero}`,
`\label{eq:algorithm-gamma-one}`, `\label{eq:algorithm-beta-one}`,
`\label{eq:algorithm-initial-data}`, `\label{eq:algorithm-gamma-recursion}`,
`\label{eq:algorithm-beta-recursion}`, `\label{sec:numerical-validation}`,
`\label{eq:numerical-weight}`, `\label{eq:numerical-moments}`, `\label{eq:numerical-beta}`,
`\label{eq:numerical-gamma}`, `\label{eq:numerical-gamma-positivity}`,
`\label{eq:numerical-parameter-values}`, `\label{eq:numerical-discrete-system-first}`,
`\label{eq:numerical-discrete-system-second}`, `\label{eq:numerical-residual-one}`,
`\label{eq:numerical-residual-two}`, `\label{eq:numerical-residual-maxima}`,
`\label{eq:numerical-cross-validation-errors}`, `\label{eq:numerical-leading-asymptotics}`,
`\label{sec:conclusion}`, `\label{app:moment-numerics}`, `\label{eq:app-moment-series}`,
`\label{eq:app-moment-term}`, `\label{eq:app-moment-term-recurrence}`,
`\label{eq:app-moment-accumulation}`, `\label{eq:app-moment-matrix}`,
`\label{eq:app-moment-beta}`, `\label{eq:app-moment-gamma}`.
-/

public section

noncomputable section

open Finset Filter Matrix Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2609_35895

/-! ### Section 6: Sequential local Laguerre--Freud recursive algorithm -/

/-- One step of the local Laguerre--Freud update map (`\label{eq:algorithm-gamma-recursion}`,
`\label{eq:algorithm-beta-recursion}`) sending `(β_n, γ_n)` at index `n` to `(β_{n+1}, γ_{n+1})`. -/
@[expose] def lfRecStep (μ : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let γNext := μ + μ * (p.1 - (n : ℝ)) ^ 2 / (p.2 - μ)
  let βNext := μ * ((n + 1 : ℕ) : ℝ) / γNext - p.1 + (n : ℝ)
  (βNext, γNext)

theorem lfRecStep_def (μ : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    lfRecStep μ n p =
      (μ * ((n + 1 : ℕ) : ℝ) / (μ + μ * (p.1 - (n : ℝ)) ^ 2 / (p.2 - μ)) - p.1 + (n : ℝ),
        μ + μ * (p.1 - (n : ℝ)) ^ 2 / (p.2 - μ)) :=
  rfl

@[simp]
theorem lfRecStep_fst (μ : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    (lfRecStep μ n p).1 =
      μ * ((n + 1 : ℕ) : ℝ) / (lfRecStep μ n p).2 - p.1 + (n : ℝ) :=
  rfl

@[simp]
theorem lfRecStep_snd (μ : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    (lfRecStep μ n p).2 = μ + μ * (p.1 - (n : ℝ)) ^ 2 / (p.2 - μ) :=
  rfl

/-- Sequential local Laguerre--Freud pair `(β_n^{\mathrm{LF}}, γ_n^{\mathrm{LF}})` initialized by
`\eqref{eq:algorithm-beta-zero}`–`\eqref{eq:algorithm-beta-one}` and updated for `n \ge 1` via
`lfRecStep` (`\eqref{eq:algorithm-gamma-recursion}`–`\eqref{eq:algorithm-beta-recursion}`). -/
@[expose] def lfRecPair (μ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (betaCoeff μ 0, 0)
  | 1 =>
      let β₀ := betaCoeff μ 0
      let γ₁ := μ - β₀ ^ 2
      (μ / γ₁ - β₀, γ₁)
  | m + 2 => lfRecStep μ (m + 1) (lfRecPair μ (m + 1))

theorem lfRecPair_zero (μ : ℝ) : lfRecPair μ 0 = (betaCoeff μ 0, 0) :=
  rfl

theorem lfRecPair_one (μ : ℝ) :
    lfRecPair μ 1 = (μ / (μ - (betaCoeff μ 0) ^ 2) - betaCoeff μ 0, μ - (betaCoeff μ 0) ^ 2) :=
  rfl

theorem lfRecPair_succ_succ (μ : ℝ) (m : ℕ) :
    lfRecPair μ (m + 2) = lfRecStep μ (m + 1) (lfRecPair μ (m + 1)) :=
  rfl

/-- Recursively generated diagonal coefficient `\beta_n^{\mathrm{LF}}`. -/
@[expose] def lfRecBeta (μ : ℝ) (n : ℕ) : ℝ :=
  (lfRecPair μ n).1

theorem lfRecBeta_def (μ : ℝ) (n : ℕ) : lfRecBeta μ n = (lfRecPair μ n).1 :=
  rfl

/-- Recursively generated subdiagonal coefficient `\gamma_n^{\mathrm{LF}}`. -/
@[expose] def lfRecGamma (μ : ℝ) (n : ℕ) : ℝ :=
  (lfRecPair μ n).2

theorem lfRecGamma_def (μ : ℝ) (n : ℕ) : lfRecGamma μ n = (lfRecPair μ n).2 :=
  rfl

@[simp]
theorem lfRecBeta_zero (μ : ℝ) : lfRecBeta μ 0 = betaCoeff μ 0 :=
  rfl

/-- Initial Bessel representation `\beta_0^{\mathrm{LF}} = \sqrt{\mu} I_1(2\sqrt{\mu}) /
I_0(2\sqrt{\mu})` (`\label{eq:algorithm-beta-zero}`). -/
theorem lfRecBeta_zero_eq_bessel {μ : ℝ} (hμ : 0 < μ) :
    lfRecBeta μ 0 =
      Real.sqrt μ * (Real.besselI 1 (2 * Real.sqrt μ) / Real.besselI 0 (2 * Real.sqrt μ)) := by
  rw [lfRecBeta_zero, betaCoeff_zero_eq_bessel hμ]

@[simp]
theorem lfRecGamma_zero (μ : ℝ) : lfRecGamma μ 0 = 0 :=
  rfl

/-- Initialization `\gamma_1^{\mathrm{LF}} = \mu - (\beta_0^{\mathrm{LF}})^2`
(`\label{eq:algorithm-gamma-one}`). -/
@[simp]
theorem lfRecGamma_one (μ : ℝ) : lfRecGamma μ 1 = μ - (lfRecBeta μ 0) ^ 2 :=
  rfl

/-- Initialization `\beta_1^{\mathrm{LF}} = \mu / \gamma_1^{\mathrm{LF}} - \beta_0^{\mathrm{LF}}`
(`\label{eq:algorithm-beta-one}`). -/
@[simp]
theorem lfRecBeta_one (μ : ℝ) : lfRecBeta μ 1 = μ / lfRecGamma μ 1 - lfRecBeta μ 0 :=
  rfl

/-- Explicit subdiagonal recursion `\gamma_{n+1}^{\mathrm{LF}} = \mu + \mu (\beta_n^{\mathrm{LF}} -
n)^2 / (\gamma_n^{\mathrm{LF}} - \mu)` for `n \ge 1` (`\label{eq:algorithm-gamma-recursion}`). -/
theorem lfRecGamma_succ_of_one_le (μ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    lfRecGamma μ (n + 1) =
      μ + μ * (lfRecBeta μ n - (n : ℝ)) ^ 2 / (lfRecGamma μ n - μ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

/-- Explicit diagonal recursion `\beta_{n+1}^{\mathrm{LF}} = \mu (n + 1) /
\gamma_{n+1}^{\mathrm{LF}} - \beta_n^{\mathrm{LF}} + n` for `n \ge 1`
(`\label{eq:algorithm-beta-recursion}`). -/
theorem lfRecBeta_succ_of_one_le (μ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    lfRecBeta μ (n + 1) =
      μ * ((n + 1 : ℕ) : ℝ) / lfRecGamma μ (n + 1) - lfRecBeta μ n + (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

/-- Exact agreement of the local Laguerre--Freud recursive pair `(β_n^{\mathrm{LF}},
γ_n^{\mathrm{LF}})` with `(betaCoeff μ n, gammaCoeff μ n)` for all `\mu > 0` and all `n \ge 0`. -/
theorem lfRecPair_eq_coeff_pair {μ : ℝ} (hμ : 0 < μ) :
    ∀ n : ℕ, lfRecPair μ n = (betaCoeff μ n, gammaCoeff μ n)
  | 0 => by simp [lfRecPair_zero]
  | 1 => by
      rw [lfRecPair_one]
      have hγ₁ : μ - (betaCoeff μ 0) ^ 2 = gammaCoeff μ 1 :=
        (gammaCoeff_one_eq_sub_sq hμ).symm
      have hβ₁ : μ / gammaCoeff μ 1 - betaCoeff μ 0 = betaCoeff μ 1 := by
        simpa using (betaCoeff_succ_eq hμ 0).symm
      rw [hγ₁, hβ₁]
  | m + 2 => by
      have ih := lfRecPair_eq_coeff_pair hμ (m + 1)
      rw [lfRecPair_succ_succ, ih, Prod.ext_iff]
      refine ⟨?_, ?_⟩
      · rw [lfRecStep_fst, lfRecStep_snd, ← gammaCoeff_succ_eq hμ (m + 1),
          ← betaCoeff_succ_eq hμ (m + 1)]
      · rw [lfRecStep_snd, ← gammaCoeff_succ_eq hμ (m + 1)]

/-- Exact equivalence `\beta_n^{\mathrm{LF}} = \beta_n` for all `\mu > 0` and `n \in \mathbb{N}`. -/
theorem lfRecBeta_eq_betaCoeff {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    lfRecBeta μ n = betaCoeff μ n :=
  congrArg Prod.fst (lfRecPair_eq_coeff_pair hμ n)

/-- Exact equivalence `\gamma_n^{\mathrm{LF}} = \gamma_n` for all `\mu > 0` and
`n \in \mathbb{N}`. -/
theorem lfRecGamma_eq_gammaCoeff {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    lfRecGamma μ n = gammaCoeff μ n :=
  congrArg Prod.snd (lfRecPair_eq_coeff_pair hμ n)

/-- Positivity diagnostic `\gamma_n^{\mathrm{LF}} > 0` for `\mu > 0` and `n \ge 1`
(`\label{eq:numerical-gamma-positivity}`). -/
theorem lfRecGamma_pos {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    0 < lfRecGamma μ n := by
  rw [lfRecGamma_eq_gammaCoeff hμ]
  exact gammaCoeff_pos hμ hn

/-- Under exact arithmetic for `\mu > 0`, a nonpositive value `\gamma_n^{\mathrm{LF}} \le 0` cannot
occur at any degree `n \ge 1`. -/
theorem not_lfRecGamma_nonpos {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    ¬ lfRecGamma μ n ≤ 0 :=
  not_le.mpr (lfRecGamma_pos hμ hn)

/-- Strict upper bound `\gamma_n^{\mathrm{LF}} < \mu` for `\mu > 0` and `n \ge 1`. -/
theorem lfRecGamma_lt_mu {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    lfRecGamma μ n < μ := by
  rw [lfRecGamma_eq_gammaCoeff hμ]
  exact gammaCoeff_lt_mu hμ hn

/-- Nonvanishing of the subdiagonal denominator `\gamma_n^{\mathrm{LF}} \ne \mu` for `\mu > 0` and
all `n \in \mathbb{N}`, guaranteeing well-definedness of `\eqref{eq:algorithm-gamma-recursion}`. -/
theorem lfRecGamma_ne_mu {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    lfRecGamma μ n ≠ μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hμ.ne
  · exact (lfRecGamma_lt_mu hμ hn).ne

/-- Nonvanishing `\gamma_n^{\mathrm{LF}} \ne 0` for `\mu > 0` and `n \ge 1`, guaranteeing
well-definedness of `\eqref{eq:algorithm-beta-recursion}`. -/
theorem lfRecGamma_ne_zero {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    lfRecGamma μ n ≠ 0 :=
  (lfRecGamma_pos hμ hn).ne'

/-- Small-denominator asymptotic behavior `\gamma_n^{\mathrm{LF}} - \mu \to 0` as `n \to \infty`
discussed in Section 6.3 (`\label{sec:recursive-computation}`). -/
theorem tendsto_lfRecGamma_sub_mu {μ : ℝ} (hμ : 0 < μ) :
    Filter.Tendsto (fun n : ℕ ↦ lfRecGamma μ n - μ) Filter.atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ lfRecGamma μ n - μ) = fun n : ℕ ↦ gammaCoeff μ n - μ := by
    ext n
    rw [lfRecGamma_eq_gammaCoeff hμ]
  rw [heq]
  simpa using (tendsto_gammaCoeff hμ).sub (tendsto_const_nhds (x := μ))

/-! ### Section 8 & Appendix B: Moment-based reference computation and discrete validation -/

/-- Recursive weight term `t_k(\mu)` generated by `t_0 = 1` and
`t_{k+1} = (\mu / (k + 1)^2) t_k`
(`\label{eq:app-moment-term}`–`\label{eq:app-moment-term-recurrence}`). -/
@[expose] def momentTerm (μ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => μ / ((k + 1 : ℝ) ^ 2) * momentTerm μ k

@[simp]
theorem momentTerm_zero (μ : ℝ) : momentTerm μ 0 = 1 :=
  rfl

@[simp]
theorem momentTerm_succ (μ : ℝ) (k : ℕ) :
    momentTerm μ (k + 1) = μ / ((k + 1 : ℝ) ^ 2) * momentTerm μ k :=
  rfl

/-- Exact agreement `t_k(\mu) = \rho_\mu(k) = \mu^k / (k!)^2` (`\label{eq:app-moment-term}`). -/
theorem momentTerm_eq_genCharlierWeight (μ : ℝ) :
    ∀ k : ℕ, momentTerm μ k = genCharlierWeight μ k
  | 0 => by simp
  | k + 1 => by
      rw [momentTerm_succ, momentTerm_eq_genCharlierWeight μ k]
      have hk : ((k + 1 : ℝ) ^ 2) ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, eq_comm, eq_div_iff hk, mul_comm _ ((k + 1 : ℝ) ^ 2),
        succ_sq_mul_genCharlierWeight_succ]

/-- Moment accumulation identity `M_r(\mu) = \sum_{k=0}^\infty k^r t_k(\mu)`
(`\label{eq:app-moment-accumulation}`). -/
theorem genCharlierMoment_eq_tsum_momentTerm (μ : ℝ) (r : ℕ) :
    genCharlierMoment μ r = ∑' k : ℕ, (k : ℝ) ^ r * momentTerm μ k := by
  rw [genCharlierMoment_def]
  congr 1 with k
  rw [momentTerm_eq_genCharlierWeight]

/-- Adaptive truncation convergence: the partial sums `\sum_{k=0}^{K-1} k^r t_k(\mu)` converge to
`M_r(\mu)` as `K \to \infty`, so the truncation tail falls below any tolerance `\varepsilon > 0`. -/
theorem tendsto_partialSum_momentTerm (μ : ℝ) (r : ℕ) :
    Filter.Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, (k : ℝ) ^ r * momentTerm μ k)
      Filter.atTop (𝓝 (genCharlierMoment μ r)) := by
  have hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ r * momentTerm μ k := by
    simp_rw [momentTerm_eq_genCharlierWeight]
    exact summable_pow_mul_genCharlierWeight μ r
  rw [genCharlierMoment_eq_tsum_momentTerm]
  exact hsum.hasSum.tendsto_sum_nat

/-- Truncated `(N + 1) × (N + 1)` Hankel moment matrix `H_N(\mu) = [M_{j+k}(\mu)]_{j,k=0}^N`
(`\label{eq:app-moment-matrix}`). -/
@[expose] def truncatedHankelMatrix (μ : ℝ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  hankelMatrix μ (N + 1)

theorem truncatedHankelMatrix_def (μ : ℝ) (N : ℕ) :
    truncatedHankelMatrix μ N = hankelMatrix μ (N + 1) :=
  rfl

@[simp]
theorem truncatedHankelMatrix_apply (μ : ℝ) (N : ℕ) (j k : Fin (N + 1)) :
    truncatedHankelMatrix μ N j k = genCharlierMoment μ (j.1 + k.1) :=
  hankelMatrix_apply μ (N + 1) j k

/-- Positive definiteness of `H_N(\mu)` for `\mu > 0`, justifying Cholesky factorization and
Gram--Schmidt orthogonalization of `1, x, \dots, x^N` (`\label{app:moment-numerics}`). -/
theorem truncatedHankelMatrix_posDef {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    (truncatedHankelMatrix μ N).PosDef :=
  hankelMatrix_posDef hμ (N + 1)

/-- Hankel-based diagonal reference coefficient `\beta_n^{\mathrm{H}} =
\Lambda_{n+1}/\Delta_{n+1} - \Lambda_n/\Delta_n` (`\label{eq:beta-hankel}`,
`\label{eq:app-moment-beta}`). -/
@[expose] def hankelBeta (μ : ℝ) (n : ℕ) : ℝ :=
  borderedHankelDet μ (n + 1) / hankelDet μ (n + 1) - borderedHankelDet μ n / hankelDet μ n

theorem hankelBeta_def (μ : ℝ) (n : ℕ) :
    hankelBeta μ n =
      borderedHankelDet μ (n + 1) / hankelDet μ (n + 1) - borderedHankelDet μ n / hankelDet μ n :=
  rfl

/-- Hankel-based subdiagonal reference coefficient `\gamma_n^{\mathrm{H}} =
\Delta_{n+1}\Delta_{n-1}/\Delta_n^2` for `n \ge 1` (with `\gamma_0^{\mathrm{H}} = 0`,
`\label{eq:gamma-hankel}`, `\label{eq:app-moment-gamma}`). -/
@[expose] def hankelGamma (μ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else hankelDet μ (n + 1) * hankelDet μ (n - 1) / (hankelDet μ n) ^ 2

theorem hankelGamma_def (μ : ℝ) (n : ℕ) :
    hankelGamma μ n =
      if n = 0 then 0 else hankelDet μ (n + 1) * hankelDet μ (n - 1) / (hankelDet μ n) ^ 2 :=
  rfl

@[simp]
theorem hankelGamma_zero (μ : ℝ) : hankelGamma μ 0 = 0 :=
  rfl

theorem hankelGamma_of_one_le (μ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    hankelGamma μ n = hankelDet μ (n + 1) * hankelDet μ (n - 1) / (hankelDet μ n) ^ 2 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Exact identity `\beta_n^{\mathrm{H}} = \beta_n` for `\mu > 0`. -/
theorem hankelBeta_eq_betaCoeff {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    hankelBeta μ n = betaCoeff μ n :=
  (betaCoeff_eq_borderedHankelDet hμ n).symm

/-- Exact identity `\gamma_n^{\mathrm{H}} = \gamma_n` for `\mu > 0`. -/
theorem hankelGamma_eq_gammaCoeff {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    hankelGamma μ n = gammaCoeff μ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [hankelGamma_of_one_le μ hn, gammaCoeff_eq_hankelDet hμ hn]

/-- Exact cross-validation identity `\beta_n^{\mathrm{LF}} = \beta_n^{\mathrm{H}}` for `\mu > 0`. -/
theorem lfRecBeta_eq_hankelBeta {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    lfRecBeta μ n = hankelBeta μ n := by
  rw [lfRecBeta_eq_betaCoeff hμ, hankelBeta_eq_betaCoeff hμ]

/-- Exact cross-validation identity `\gamma_n^{\mathrm{LF}} = \gamma_n^{\mathrm{H}}` for
`\mu > 0`. -/
theorem lfRecGamma_eq_hankelGamma {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    lfRecGamma μ n = hankelGamma μ n := by
  rw [lfRecGamma_eq_gammaCoeff hμ, hankelGamma_eq_gammaCoeff hμ]

/-- First discrete Laguerre--Freud residual
`R_n^{(1)} = \beta_n + \beta_{n-1} - n + 1 - \mu n / \gamma_n`
(`\label{eq:numerical-residual-one}`). -/
@[expose] def residualOne (μ : ℝ) (n : ℕ) : ℝ :=
  betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1 - μ * (n : ℝ) / gammaCoeff μ n

theorem residualOne_def (μ : ℝ) (n : ℕ) :
    residualOne μ n =
      betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1 - μ * (n : ℝ) / gammaCoeff μ n :=
  rfl

/-- Second discrete Laguerre--Freud residual
`R_n^{(2)} = (\gamma_{n+1} - \mu)(\gamma_n - \mu) - \mu (\beta_n - n)^2`
(`\label{eq:numerical-residual-two}`). -/
@[expose] def residualTwo (μ : ℝ) (n : ℕ) : ℝ :=
  (gammaCoeff μ (n + 1) - μ) * (gammaCoeff μ n - μ) - μ * (betaCoeff μ n - (n : ℝ)) ^ 2

theorem residualTwo_def (μ : ℝ) (n : ℕ) :
    residualTwo μ n =
      (gammaCoeff μ (n + 1) - μ) * (gammaCoeff μ n - μ) - μ * (betaCoeff μ n - (n : ℝ)) ^ 2 :=
  rfl

/-- Exact vanishing `R_n^{(1)} = 0` for all `\mu > 0` and `n \ge 1`. -/
theorem residualOne_eq_zero {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    residualOne μ n = 0 := by
  rw [residualOne_def, sub_eq_zero]
  exact laguerre_freud_first hμ hn

/-- Exact vanishing `R_n^{(2)} = 0` for all `\mu > 0` and `n \ge 0`. -/
theorem residualTwo_eq_zero {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    residualTwo μ n = 0 := by
  rw [residualTwo_def, sub_eq_zero]
  exact laguerre_freud_second hμ n

/-- Cutoff maximum `\max_{1 \le n \le N} |R_n^{(1)}(\mu)|` (`\label{eq:numerical-residual-maxima}`,
with `0` if `N = 0`). -/
@[expose] def maxResidualOne (μ : ℝ) (N : ℕ) : ℝ :=
  if h : 1 ≤ N then
    ((Finset.Icc 1 N).image fun n ↦ |residualOne μ n|).max'
      (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ _)
  else 0

theorem maxResidualOne_def (μ : ℝ) (N : ℕ) :
    maxResidualOne μ N =
      if h : 1 ≤ N then
        ((Finset.Icc 1 N).image fun n ↦ |residualOne μ n|).max'
          (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ _)
      else 0 :=
  rfl

/-- Cutoff maximum `\max_{1 \le n \le N - 1} |R_n^{(2)}(\mu)|`
(`\label{eq:numerical-residual-maxima}`, with `0` if `N \le 1`). -/
@[expose] def maxResidualTwo (μ : ℝ) (N : ℕ) : ℝ :=
  if h : 2 ≤ N then
    ((Finset.Icc 1 (N - 1)).image fun n ↦ |residualTwo μ n|).max'
      (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ _)
  else 0

theorem maxResidualTwo_def (μ : ℝ) (N : ℕ) :
    maxResidualTwo μ N =
      if h : 2 ≤ N then
        ((Finset.Icc 1 (N - 1)).image fun n ↦ |residualTwo μ n|).max'
          (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ _)
      else 0 :=
  rfl

/-- Cutoff maximum `\max_{0 \le n \le N} |\beta_n^{\mathrm{LF}} - \beta_n^{\mathrm{H}}|`
(`\label{eq:numerical-cross-validation-errors}`). -/
@[expose] def maxCrossValidationBeta (μ : ℝ) (N : ℕ) : ℝ :=
  ((Finset.Icc 0 N).image fun n ↦ |lfRecBeta μ n - hankelBeta μ n|).max'
    (Finset.Nonempty.image ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩⟩ _)

theorem maxCrossValidationBeta_def (μ : ℝ) (N : ℕ) :
    maxCrossValidationBeta μ N =
      ((Finset.Icc 0 N).image fun n ↦ |lfRecBeta μ n - hankelBeta μ n|).max'
        (Finset.Nonempty.image ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩⟩ _) :=
  rfl

/-- Cutoff maximum `\max_{1 \le n \le N} |\gamma_n^{\mathrm{LF}} - \gamma_n^{\mathrm{H}}|`
(`\label{eq:numerical-cross-validation-errors}`, with `0` if `N = 0`). -/
@[expose] def maxCrossValidationGamma (μ : ℝ) (N : ℕ) : ℝ :=
  if h : 1 ≤ N then
    ((Finset.Icc 1 N).image fun n ↦ |lfRecGamma μ n - hankelGamma μ n|).max'
      (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ _)
  else 0

theorem maxCrossValidationGamma_def (μ : ℝ) (N : ℕ) :
    maxCrossValidationGamma μ N =
      if h : 1 ≤ N then
        ((Finset.Icc 1 N).image fun n ↦ |lfRecGamma μ n - hankelGamma μ n|).max'
          (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ _)
      else 0 :=
  rfl

private lemma finset_image_max'_eq_zero_of_forall {s : Finset ℕ} (hs : s.Nonempty)
    {f : ℕ → ℝ} (hf : ∀ n ∈ s, f n = 0) :
    (s.image f).max' (hs.image f) = 0 := by
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ 0 fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
    rw [hf n hn]
  · obtain ⟨n₀, hn₀⟩ := hs
    have hmem : (0 : ℝ) ∈ s.image f := by
      rw [← hf n₀ hn₀]
      exact Finset.mem_image_of_mem f hn₀
    exact Finset.le_max' _ 0 hmem

/-- Exact vanishing `\max_{1 \le n \le N} |R_n^{(1)}(\mu)| = 0` for all `\mu > 0` and `N \in
\mathbb{N}`. -/
theorem maxResidualOne_eq_zero {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    maxResidualOne μ N = 0 := by
  rw [maxResidualOne_def]
  split_ifs with h
  · refine finset_image_max'_eq_zero_of_forall ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ fun n hn ↦ ?_
    rw [residualOne_eq_zero hμ (Finset.mem_Icc.mp hn).1, abs_zero]
  · rfl

/-- Exact vanishing `\max_{1 \le n \le N - 1} |R_n^{(2)}(\mu)| = 0` for all `\mu > 0` and
`N \in \mathbb{N}`. -/
theorem maxResidualTwo_eq_zero {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    maxResidualTwo μ N = 0 := by
  rw [maxResidualTwo_def]
  split_ifs with h
  · refine finset_image_max'_eq_zero_of_forall ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      fun n _ ↦ ?_
    rw [residualTwo_eq_zero hμ n, abs_zero]
  · rfl

/-- Exact vanishing `\max_{0 \le n \le N} |\beta_n^{\mathrm{LF}} - \beta_n^{\mathrm{H}}| = 0`
for all `\mu > 0` and `N \in \mathbb{N}`. -/
theorem maxCrossValidationBeta_eq_zero {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    maxCrossValidationBeta μ N = 0 := by
  rw [maxCrossValidationBeta_def]
  refine finset_image_max'_eq_zero_of_forall ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩⟩
    fun n _ ↦ ?_
  rw [lfRecBeta_eq_hankelBeta hμ n, sub_self, abs_zero]

/-- Exact vanishing `\max_{1 \le n \le N} |\gamma_n^{\mathrm{LF}} - \gamma_n^{\mathrm{H}}| = 0`
for all `\mu > 0` and `N \in \mathbb{N}`. -/
theorem maxCrossValidationGamma_eq_zero {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    maxCrossValidationGamma μ N = 0 := by
  rw [maxCrossValidationGamma_def]
  split_ifs with h
  · refine finset_image_max'_eq_zero_of_forall ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩ fun n _ ↦ ?_
    rw [lfRecGamma_eq_hankelGamma hμ n, sub_self, abs_zero]
  · rfl

/-- Benchmark parameter set `\{1/10, 1, 10\}` (`\label{eq:numerical-parameter-values}`). -/
@[expose] def validationTestParameters : Finset ℝ :=
  {1 / 10, 1, 10}

theorem validationTestParameters_def :
    validationTestParameters = ({1 / 10, 1, 10} : Finset ℝ) :=
  rfl

/-- Every benchmark parameter `\mu \in \{1/10, 1, 10\}` is strictly positive, and at the paper's
benchmark cutoff `N = 20` all exact discrete residuals and cross-validation discrepancies vanish
identically while `\gamma_n^{\mathrm{LF}} \in (0, \mu)` for `1 \le n \le 20`. -/
theorem validation_benchmark_exact {μ : ℝ} (hμ_mem : μ ∈ validationTestParameters) :
    0 < μ ∧
      maxResidualOne μ 20 = 0 ∧
      maxResidualTwo μ 20 = 0 ∧
      maxCrossValidationBeta μ 20 = 0 ∧
      maxCrossValidationGamma μ 20 = 0 ∧
      (∀ n ∈ Finset.Icc 1 20, 0 < lfRecGamma μ n ∧ lfRecGamma μ n < μ) := by
  have hμ : 0 < μ := by
    rw [validationTestParameters_def] at hμ_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hμ_mem
    rcases hμ_mem with rfl | rfl | rfl <;> norm_num
  refine ⟨hμ, maxResidualOne_eq_zero hμ 20, maxResidualTwo_eq_zero hμ 20,
    maxCrossValidationBeta_eq_zero hμ 20, maxCrossValidationGamma_eq_zero hμ 20, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  exact ⟨lfRecGamma_pos hμ hn1, lfRecGamma_lt_mu hμ hn1⟩

/-! ### Conclusion: Classical Charlier weight and qualitative recurrence contrast -/

/-- Classical Charlier discrete weight `w_{\mathrm{Ch}}(k) = a^k / k!` on `\mathbb{N}_0`
(`\label{sec:conclusion}`). -/
@[expose] def classicalCharlierWeight (a : ℝ) (k : ℕ) : ℝ :=
  a ^ k / (k ! : ℝ)

theorem classicalCharlierWeight_def (a : ℝ) (k : ℕ) :
    classicalCharlierWeight a k = a ^ k / (k ! : ℝ) :=
  rfl

@[simp]
theorem classicalCharlierWeight_zero (a : ℝ) : classicalCharlierWeight a 0 = 1 := by
  simp [classicalCharlierWeight_def]

theorem classicalCharlierWeight_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < classicalCharlierWeight a k := by
  rw [classicalCharlierWeight_def]
  positivity

/-- Summability of `f(k) g(k) w_{\mathrm{Ch}}(k)` on `\mathbb{N}_0` for all `a : ℝ` and polynomials
`f, g : ℝ[X]`. -/
theorem summable_eval_mul_eval_mul_classicalCharlierWeight (a : ℝ) (f g : ℝ[X]) :
    Summable fun k : ℕ ↦ f.eval (k : ℝ) * g.eval (k : ℝ) * classicalCharlierWeight a k := by
  have hpois := Polynomial.summable_poisson_eval a (f * g)
  have hscale := hpois.mul_left (Real.exp a)
  refine hscale.congr fun k ↦ ?_
  rw [classicalCharlierWeight_def, eval_mul]
  have hexp : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    Real.exp a * (Real.exp (-a) * a ^ k / (k ! : ℝ) * (f.eval (k : ℝ) * g.eval (k : ℝ))) =
        (Real.exp a * Real.exp (-a)) *
          (f.eval (k : ℝ) * g.eval (k : ℝ) * (a ^ k / (k ! : ℝ))) := by ring
    _ = f.eval (k : ℝ) * g.eval (k : ℝ) * (a ^ k / (k ! : ℝ)) := by rw [hexp, one_mul]

/-- Discrete inner product `\langle f, g \rangle_{\mathrm{Ch}, a} =
\sum_{k=0}^\infty f(k) g(k) a^k / k!` associated with `w_{\mathrm{Ch}}(k) = a^k / k!`. -/
@[expose] def classicalCharlierInner (a : ℝ) (f g : ℝ[X]) : ℝ :=
  ∑' k : ℕ, f.eval (k : ℝ) * g.eval (k : ℝ) * classicalCharlierWeight a k

theorem classicalCharlierInner_def (a : ℝ) (f g : ℝ[X]) :
    classicalCharlierInner a f g =
      ∑' k : ℕ, f.eval (k : ℝ) * g.eval (k : ℝ) * classicalCharlierWeight a k :=
  rfl

/-- Bridge to the normalized Poisson moment functional:
`\langle f, g \rangle_{\mathrm{Ch}, a} = e^a \Lambda_a(f g)`. -/
theorem classicalCharlierInner_eq_exp_mul_poissonFunctional (a : ℝ) (f g : ℝ[X]) :
    classicalCharlierInner a f g = Real.exp a * Polynomial.poissonFunctional ℝ a (f * g) := by
  rw [classicalCharlierInner_def, Polynomial.poissonFunctional_eq_tsum, ← tsum_mul_left]
  congr 1 with k
  rw [classicalCharlierWeight_def, eval_mul]
  have hexp : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    f.eval (k : ℝ) * g.eval (k : ℝ) * (a ^ k / (k ! : ℝ)) =
        (Real.exp a * Real.exp (-a)) *
          (f.eval (k : ℝ) * g.eval (k : ℝ) * (a ^ k / (k ! : ℝ))) := by rw [hexp, one_mul]
    _ = Real.exp a * (Real.exp (-a) * a ^ k / (k ! : ℝ) * (f.eval (k : ℝ) * g.eval (k : ℝ))) := by
        ring

/-- Monic classical Charlier polynomial `C_n^{\mathrm{mon}}(x; a) = (-a)^n C_n(x; a)`. -/
@[expose] def classicalCharlierPoly (a : ℝ) (n : ℕ) : ℝ[X] :=
  C ((-a) ^ n) * Polynomial.charlierPoly ℝ a n

theorem classicalCharlierPoly_def (a : ℝ) (n : ℕ) :
    classicalCharlierPoly a n = C ((-a) ^ n) * Polynomial.charlierPoly ℝ a n :=
  rfl

@[simp]
theorem classicalCharlierPoly_zero (a : ℝ) : classicalCharlierPoly a 0 = 1 := by
  simp [classicalCharlierPoly_def]

/-- Degree `n` of `classicalCharlierPoly a n` for `a \ne 0`. -/
theorem classicalCharlierPoly_natDegree {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    (classicalCharlierPoly a n).natDegree = n := by
  rw [classicalCharlierPoly_def, natDegree_C_mul (pow_ne_zero n (neg_ne_zero.mpr ha)),
    Polynomial.natDegree_charlierPoly ℝ ha n]

/-- Monicity of `classicalCharlierPoly a n` for `a \ne 0`. -/
theorem classicalCharlierPoly_monic {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    (classicalCharlierPoly a n).Monic := by
  rw [Polynomial.Monic, classicalCharlierPoly_def, leadingCoeff_mul, leadingCoeff_C,
    Polynomial.leadingCoeff_charlierPoly ℝ ha n, ← mul_pow]
  have h1 : (-a) * (-a⁻¹) = 1 := by field_simp [ha]
  rw [h1, one_pow]

/-- Orthogonality and squared norm of `classicalCharlierPoly a` with respect to
`w_{\mathrm{Ch}}(k) = a^k / k!`:
`\langle C_m^{\mathrm{mon}}, C_n^{\mathrm{mon}} \rangle_{\mathrm{Ch}, a} = e^a a^n n! \delta_{mn}`
for `a \ne 0`. -/
theorem classicalCharlierInner_classicalCharlierPoly {a : ℝ} (ha : a ≠ 0) (m n : ℕ) :
    classicalCharlierInner a (classicalCharlierPoly a m) (classicalCharlierPoly a n) =
      if m = n then Real.exp a * a ^ n * (n ! : ℝ) else 0 := by
  rw [classicalCharlierInner_eq_exp_mul_poissonFunctional, classicalCharlierPoly_def,
    classicalCharlierPoly_def]
  have hmul :
      C ((-a) ^ m) * Polynomial.charlierPoly ℝ a m *
          (C ((-a) ^ n) * Polynomial.charlierPoly ℝ a n) =
        ((-a) ^ m * (-a) ^ n) •
          (Polynomial.charlierPoly ℝ a m * Polynomial.charlierPoly ℝ a n) := by
    rw [smul_eq_C_mul, C_mul]
    ring
  rw [hmul, LinearMap.map_smul, smul_eq_mul,
    Polynomial.poissonFunctional_charlierPoly_mul_charlierPoly ℝ ha m n]
  split_ifs with hmn
  · subst hmn
    have hpow : (-a) ^ m * (-a) ^ m * a⁻¹ ^ m = a ^ m := by
      calc
        (-a) ^ m * (-a) ^ m * a⁻¹ ^ m = ((-a) * (-a) * a⁻¹) ^ m := by
          rw [← mul_pow, ← mul_pow]
        _ = a ^ m := by
          congr 1
          field_simp [ha]
    calc
      Real.exp a * ((-a) ^ m * (-a) ^ m * (a⁻¹ ^ m * (m ! : ℝ))) =
          Real.exp a * ((-a) ^ m * (-a) ^ m * a⁻¹ ^ m) * (m ! : ℝ) := by ring
      _ = Real.exp a * a ^ m * (m ! : ℝ) := by rw [hpow]
  · simp

/-- Explicit diagonal recurrence coefficient `\beta_n^{\mathrm{Ch}} = n + a` of the classical
Charlier family (`\label{sec:conclusion}`). -/
@[expose] def classicalCharlierBeta (a : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) + a

theorem classicalCharlierBeta_def (a : ℝ) (n : ℕ) :
    classicalCharlierBeta a n = (n : ℝ) + a :=
  rfl

/-- Explicit subdiagonal recurrence coefficient `\gamma_n^{\mathrm{Ch}} = n a` of the classical
Charlier family (`\label{sec:conclusion}`). -/
@[expose] def classicalCharlierGamma (a : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * a

theorem classicalCharlierGamma_def (a : ℝ) (n : ℕ) :
    classicalCharlierGamma a n = (n : ℝ) * a :=
  rfl

@[simp]
theorem classicalCharlierGamma_zero (a : ℝ) : classicalCharlierGamma a 0 = 0 := by
  simp [classicalCharlierGamma_def]

/-- Monic three-term recurrence relation for the classical Charlier polynomials (`a \ne 0`):
`x C_n^{\mathrm{mon}}(x; a) = C_{n+1}^{\mathrm{mon}}(x; a) + (n + a) C_n^{\mathrm{mon}}(x; a) +
n a C_{n-1}^{\mathrm{mon}}(x; a)`. -/
theorem classicalCharlier_three_term_recurrence {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    X * classicalCharlierPoly a n =
      classicalCharlierPoly a (n + 1) +
        C (classicalCharlierBeta a n) * classicalCharlierPoly a n +
        C (classicalCharlierGamma a n) * classicalCharlierPoly a (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := Polynomial.X_mul_charlierPoly_zero ℝ ha
    simp only [classicalCharlierPoly_def, classicalCharlierBeta_def, classicalCharlierGamma_def,
      Nat.cast_zero, zero_add, zero_mul, C_0, pow_zero, pow_one, C_1, one_mul, C_neg]
    linear_combination h0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hs := Polynomial.X_mul_charlierPoly_succ ℝ ha m
    have hscale := congrArg (fun p : ℝ[X] ↦ C ((-a) ^ (m + 1)) * p) hs
    simp only [classicalCharlierPoly_def, classicalCharlierBeta_def, classicalCharlierGamma_def,
      Nat.succ_sub_one, Nat.cast_succ]
    have hpow2 : (-a) ^ (m + 2) = (-a) ^ (m + 1) * (-a) := pow_succ (-a) (m + 1)
    have hpow1 : (-a) ^ (m + 1) = (-a) ^ m * (-a) := pow_succ (-a) m
    rw [hpow2, C_mul]
    have hterm :
        C (((m : ℝ) + 1) * a) * (C ((-a) ^ m) * charlierPoly ℝ a m) =
          C ((-a) ^ (m + 1)) * (-C ((m : ℝ) + 1) * charlierPoly ℝ a m) := by
      simp only [hpow1, C_mul, map_neg]
      ring
    rw [hterm]
    simp only [C_neg]
    linear_combination hscale

/-- Recovery of `\beta_n^{\mathrm{Ch}} = n + a` from the discrete inner product ratio
`\langle x C_n^{\mathrm{mon}}, C_n^{\mathrm{mon}} \rangle_{\mathrm{Ch}, a} /
\langle C_n^{\mathrm{mon}}, C_n^{\mathrm{mon}} \rangle_{\mathrm{Ch}, a}` for `a > 0`. -/
theorem classicalCharlierBeta_eq_inner_div {a : ℝ} (ha : 0 < a) (n : ℕ) :
    classicalCharlierInner a (X * classicalCharlierPoly a n) (classicalCharlierPoly a n) /
        classicalCharlierInner a (classicalCharlierPoly a n) (classicalCharlierPoly a n) =
      classicalCharlierBeta a n := by
  have hrec := classicalCharlier_three_term_recurrence ha.ne' n
  rw [classicalCharlierInner_eq_exp_mul_poissonFunctional,
    classicalCharlierInner_classicalCharlierPoly ha.ne' n n,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    hrec, add_mul, add_mul, map_add, map_add]
  have h1 :
      Polynomial.poissonFunctional ℝ a
          (classicalCharlierPoly a (n + 1) * classicalCharlierPoly a n) = 0 := by
    have h := classicalCharlierInner_classicalCharlierPoly ha.ne' (n + 1) n
    rw [classicalCharlierInner_eq_exp_mul_poissonFunctional,
      ite_eq_right_iff.mpr fun h' ↦ by omega] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos a).ne'
  have h2 :
      Polynomial.poissonFunctional ℝ a
          (C (classicalCharlierBeta a n) * classicalCharlierPoly a n *
            classicalCharlierPoly a n) =
        classicalCharlierBeta a n * (a ^ n * (n ! : ℝ)) := by
    have hself := classicalCharlierInner_classicalCharlierPoly ha.ne' n n
    rw [classicalCharlierInner_eq_exp_mul_poissonFunctional,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hself
    have hself' :
        Polynomial.poissonFunctional ℝ a
            (classicalCharlierPoly a n * classicalCharlierPoly a n) =
          a ^ n * (n ! : ℝ) := by
      have hexp_ne : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
      apply mul_left_cancel₀ hexp_ne
      linarith
    rw [mul_assoc, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul, hself']
  have h3 :
      Polynomial.poissonFunctional ℝ a
          (C (classicalCharlierGamma a n) * classicalCharlierPoly a (n - 1) *
            classicalCharlierPoly a n) = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [classicalCharlierGamma_zero]
    · rw [mul_assoc, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]
      have h := classicalCharlierInner_classicalCharlierPoly ha.ne' (n - 1) n
      rw [classicalCharlierInner_eq_exp_mul_poissonFunctional,
        ite_eq_right_iff.mpr fun h' ↦ by omega] at h
      rw [(mul_eq_zero.mp h).resolve_left (Real.exp_pos a).ne', mul_zero]
  rw [h1, h2, h3, zero_add, add_zero]
  have hden_pos : 0 < Real.exp a * a ^ n * (n ! : ℝ) := by positivity
  field_simp [hden_pos.ne']

/-- Recovery of `\gamma_n^{\mathrm{Ch}} = n a` from the squared-norm ratio
`\langle C_n^{\mathrm{mon}}, C_n^{\mathrm{mon}} \rangle_{\mathrm{Ch}, a} /
\langle C_{n-1}^{\mathrm{mon}}, C_{n-1}^{\mathrm{mon}} \rangle_{\mathrm{Ch}, a}` for `a > 0` and
`n \ge 1`. -/
theorem classicalCharlierGamma_eq_inner_div {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    classicalCharlierInner a (classicalCharlierPoly a n) (classicalCharlierPoly a n) /
        classicalCharlierInner a (classicalCharlierPoly a (n - 1))
          (classicalCharlierPoly a (n - 1)) =
      classicalCharlierGamma a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, classicalCharlierInner_classicalCharlierPoly ha.ne' (m + 1) (m + 1),
    classicalCharlierInner_classicalCharlierPoly ha.ne' m m,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    classicalCharlierGamma_def, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
  have hexp : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  have hpow : a ^ m ≠ 0 := pow_ne_zero m ha.ne'
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp [hexp, hpow, hfac]

/-- Linear divergence `\gamma_n^{\mathrm{Ch}} = n a \to +\infty` as `n \to \infty` for `a > 0`. -/
theorem tendsto_classicalCharlierGamma_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun n : ℕ ↦ classicalCharlierGamma a n) Filter.atTop Filter.atTop := by
  simp_rw [classicalCharlierGamma_def]
  exact Filter.Tendsto.atTop_mul_const ha tendsto_natCast_atTop_atTop

/-- Leading diagonal asymptotic `\beta_n^{\mathrm{Ch}} / n \to 1` as `n \to \infty`. -/
theorem tendsto_classicalCharlierBeta_div_nat (a : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ classicalCharlierBeta a n / (n : ℝ)) Filter.atTop (𝓝 1) := by
  have hev :
      (fun n : ℕ ↦ classicalCharlierBeta a n / (n : ℝ)) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ 1 + a / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [classicalCharlierBeta_def, add_div, div_self hn_ne]
  rw [tendsto_congr' hev]
  have h0 : Filter.Tendsto (fun n : ℕ ↦ a / (n : ℝ)) Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds (x := a)).div_atTop tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0

/-- Qualitative recurrence comparison stated in the Conclusion (`\label{sec:conclusion}`):
for `a > 0` and `\mu > 0`, while both diagonal sequences grow linearly (`\beta_n^{\mathrm{Ch}} / n
\to 1` and `\beta_n(\mu) / n \to 1`), the classical Charlier subdiagonal sequence diverges linearly
(`\gamma_n^{\mathrm{Ch}} = n a \to +\infty`), whereas the generalized Charlier subdiagonal sequence
associated with `\rho_\mu(k) = \mu^k / (k!)^2` remains strictly bounded in `(0, \mu)` for all
`n \ge 1` and converges to the finite limit `\mu`. -/
theorem subdiagonal_qualitative_contrast {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    Filter.Tendsto (fun n : ℕ ↦ classicalCharlierBeta a n / (n : ℝ)) Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun n : ℕ ↦ betaCoeff μ n / (n : ℝ)) Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun n : ℕ ↦ classicalCharlierGamma a n) Filter.atTop Filter.atTop ∧
      (∀ {n : ℕ}, 1 ≤ n → 0 < gammaCoeff μ n ∧ gammaCoeff μ n < μ) ∧
      Filter.Tendsto (fun n : ℕ ↦ gammaCoeff μ n) Filter.atTop (𝓝 μ) :=
  ⟨tendsto_classicalCharlierBeta_div_nat a,
    tendsto_betaCoeff_div_nat hμ,
    tendsto_classicalCharlierGamma_atTop ha,
    fun hn ↦ ⟨gammaCoeff_pos hμ hn, gammaCoeff_lt_mu hμ hn⟩,
    tendsto_gammaCoeff hμ⟩

/-- Unified synthesis theorem corresponding to the main informal theorem in Section 1
(`\label{sec:introduction}`): for the generalized Charlier weight `\rho_\mu(k) = \mu^k / (k!)^2`
(`\mu > 0`), the monic recurrence coefficients `(\beta_n, \gamma_n)` are simultaneously
characterized by (i) Hankel and bordered-Hankel determinant formulas, (ii) the normalized Markov
function `\widehat{m}(z) = m(z)/M_0(\mu)` and its convergent Jacobi continued fraction for
`\mathrm{Im}\, z \ne 0`, (iii) the local Laguerre--Freud recurrence and scalar second-order
difference equation, and (iv) the Toda deformation, Painlevé V representation for `\beta_n`, and
scalar second-order nonlinear ODE for `\gamma_n`, together with the leading large-degree
asymptotics `\beta_n / n \to 1` and `\gamma_n \to \mu`. -/
theorem generalized_charlier_four_descriptions {μ : ℝ} (hμ : 0 < μ) :
    (∀ {n : ℕ}, 1 ≤ n →
      gammaCoeff μ n = hankelDet μ (n + 1) * hankelDet μ (n - 1) / (hankelDet μ n) ^ 2) ∧
    (∀ n : ℕ,
      betaCoeff μ n =
        borderedHankelDet μ (n + 1) / hankelDet μ (n + 1) -
          borderedHankelDet μ n / hankelDet μ n) ∧
    (∀ {z : ℂ}, z.im ≠ 0 →
      Filter.Tendsto (fun n ↦ jFractionConvergent μ n z) Filter.atTop
        (𝓝 (normalizedMarkovFunction μ z))) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1 = μ * (n : ℝ) / gammaCoeff μ n) ∧
    (∀ n : ℕ,
      (gammaCoeff μ (n + 1) - μ) * (gammaCoeff μ n - μ) = μ * (betaCoeff μ n - (n : ℝ)) ^ 2) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      (((n + 1 : ℕ) : ℝ) / (betaCoeff μ (n + 1) + betaCoeff μ n - (n : ℝ)) - 1) *
        ((n : ℝ) / (betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1) - 1) =
        (betaCoeff μ n - (n : ℝ)) ^ 2 / μ) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      μ * deriv (fun t ↦ gammaCoeff t n) μ =
        gammaCoeff μ n * (betaCoeff μ n - betaCoeff μ (n - 1))) ∧
    (∀ n : ℕ,
      μ * deriv (fun t ↦ betaCoeff t n) μ = gammaCoeff μ (n + 1) - gammaCoeff μ n) ∧
    (∀ n : ℕ,
      IsPainleveV 0 (-((n + 1 : ℝ) ^ 2) / 2) 2 0 (painleveFirstSol n) μ ∧
      betaCoeff μ n =
        ((n + 1 : ℝ) - (3 * (n : ℝ) + 1) * painleveFirstSol n μ +
            2 * (n : ℝ) * (painleveFirstSol n μ) ^ 2 +
            μ * deriv (painleveFirstSol n) μ) /
          (2 * painleveFirstSol n μ * (painleveFirstSol n μ - 1))) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      let g := fun t ↦ gammaCoeff t n
      let A := fun t ↦ eulerOp g t / g t + (n : ℝ) * t / g t
      (1 - g μ / μ) * (eulerOp A μ + 2 * g μ) + 2 * (g μ - μ + (n : ℝ) ^ 2) =
        -(1 / 2) * (A μ) ^ 2 + ((n : ℝ) + 1) * A μ +
          (1 / 2) * ((n : ℝ) - 1) * (3 * (n : ℝ) + 1)) ∧
    Filter.Tendsto (fun n : ℕ ↦ betaCoeff μ n / (n : ℝ)) Filter.atTop (𝓝 1) ∧
    Filter.Tendsto (fun n : ℕ ↦ gammaCoeff μ n) Filter.atTop (𝓝 μ) :=
  ⟨fun hn ↦ gammaCoeff_eq_hankelDet hμ hn,
    fun n ↦ betaCoeff_eq_borderedHankelDet hμ n,
    fun hz ↦ tendsto_jFractionConvergent hμ hz,
    fun hn ↦ laguerre_freud_first hμ hn,
    fun n ↦ laguerre_freud_second hμ n,
    fun hn ↦ scalar_discrete_beta hμ hn,
    fun hn ↦ toda_gamma hμ hn,
    fun n ↦ toda_beta hμ n,
    fun n ↦ ⟨painleveFirstSol_isPainleveV hμ n, betaCoeff_eq_painleveFirst hμ n⟩,
    fun hn ↦ app_gamma_second_order_specialized hμ hn,
    tendsto_betaCoeff_div_nat hμ,
    tendsto_gammaCoeff hμ⟩

end Papers.arxiv_2609_35895
