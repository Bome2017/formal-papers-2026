module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2602_07563.JansonCLT
public import Papers.arxiv_2602_07563.PolynomialDegrees
public import Papers.arxiv_2602_07563.VarianceLimit
public import Papers.arxiv_2602_07563.ZeroFreeAsymptotics

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic
import TauCeti.Probability.Moments.Basic

/-!
# Scaling Limits, Open Conjectures 10–12, and Propositions 13–16

This module completes the probabilistic and complex-analytic synthesis of Johan Wästlund, *Moment
generating functions in combinatorial optimization: Bipartite matching* (`arXiv:2602.07563v1`) in
Lean with standard Lean axioms:

1. Probabilistic large-$n$ limits $\mathbb{E}[C_n] \to \pi^2 / 6$,
   $n\,\mathrm{Var}(C_n) \to 4\,\mathrm{Re}\,\zeta(2) - 4\,\mathrm{Re}\,\zeta(3)$, and convergence
   in probability $C_n \xrightarrow{\mathbb{P}} \pi^2 / 6$ (`\eqref{zeta2}`, `\eqref{varLimit}`).
2. Rescaled perfect-matching cost $\tilde{C}_n = \sqrt{n}(C_n - \pi^2/6)$, its MGF and cumulants,
   and equivalence of Gaussian convergence between $\pi^2 / 6$-centering and $\mathbb{E}[C_n]$-
   centering (`\eqref{rescaled}`, `\eqref{5398}`--`\eqref{5410}`).
3. Unconditional positivity of all cumulants $\kappa_p(C_{k,m,n}) > 0$ for $k \in \{1, 2\}$, all
   $m, n \ge k$, and all $p \ge 1$, plus the large-$p$ cumulant asymptotic
   $\kappa_p(C_{3,3,3}) \cdot 3^p / (p - 1)! \to 5$.
4. Open Conjectures 10, 11, and 12 (`PositiveCumulantsConjecture`, `ZeroFreeDiskConjecture`,
   `RescaledMatchingCLTConjecture`), Propositions 13 and 14 establishing the implication chain
   $\text{Conjecture 10} \Rightarrow \text{Conjecture 11} \Rightarrow \text{Conjecture 12}$,
   unconditional verification of Conjecture 11 for all $k \le 3$ (Proposition 15), unconditional
   finiteness of counterexamples for every fixed $k$ (Proposition 16), and a joint concrete witness
   for $3 \times 3$ perfect matching.

## Main declarations

* `Papers.arxiv_2602_07563.tendsto_integral_matchingCostRV_diag_atTop`,
  `Papers.arxiv_2602_07563.tendsto_mul_variance_matchingCostRV_diag_atTop`,
  `Papers.arxiv_2602_07563.tendsto_measure_abs_matchingCostRV_sub_pi_sq_div_six`.
* `Papers.arxiv_2602_07563.rescaledMatchingCostRV`,
  `Papers.arxiv_2602_07563.meanCenteredMatchingCostRV`,
  `Papers.arxiv_2602_07563.mgf_rescaledMatchingCostRV`,
  `Papers.arxiv_2602_07563.tendsto_cumulant_one_rescaledMatchingCostRV`,
  `Papers.arxiv_2602_07563.tendsto_cumulant_two_rescaledMatchingCostRV`.
* `Papers.arxiv_2602_07563.cumulant_matchingCostRV_one_pos`,
  `Papers.arxiv_2602_07563.cumulant_matchingCostRV_two_pos`,
  `Papers.arxiv_2602_07563.tendsto_scaled_cumulant_matchingCostRV_three`.
* `Papers.arxiv_2602_07563.IsZeroFreeOnMainDisk`,
  `Papers.arxiv_2602_07563.PositiveCumulantsConjecture`,
  `Papers.arxiv_2602_07563.NonnegCumulantsConjecture`,
  `Papers.arxiv_2602_07563.ZeroFreeDiskConjecture`,
  `Papers.arxiv_2602_07563.RescaledMatchingCLTConjecture`.
* `Papers.arxiv_2602_07563.isZeroFreeOnMainDisk_of_nonneg_cumulants`,
  `Papers.arxiv_2602_07563.positiveCumulantsConjecture_imp_zeroFreeDiskConjecture`,
  `Papers.arxiv_2602_07563.clt_of_isZeroFreeOnMainDisk_diag`,
  `Papers.arxiv_2602_07563.zeroFreeDiskConjecture_imp_rescaledMatchingCLTConjecture`,
  `Papers.arxiv_2602_07563.isZeroFreeOnMainDisk_of_le_three`,
  `Papers.arxiv_2602_07563.finite_pairs_with_zero_in_closedDisk`,
  `Papers.arxiv_2602_07563.concrete_three_by_three_joint_witness`.

## Source correspondence

* Sections 1.1--1.4 (`\eqref{zeta2}`, `\eqref{varLimit}`, `\eqref{rescaled}`), Section 2.1
  (line 5744), Section 2.3 ($k = 1, 2$), and Sections 4.2--4.4 (Conjectures 10--12 and
  Propositions 13--16).

## Formalization Notes

None in the sections formalized by this module (see `ZeroFreeAsymptotics.lean` and
`README.md#formalization-notes` for
the `-2 t^3` sign and denominator normalization in the proof of Proposition 15).
-/

public section

open scoped Polynomial Topology ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Metric Set

namespace Papers.arxiv_2602_07563

/-! ### 1. Probabilistic Large-$n$ Mean, Variance, and Convergence in Probability -/

/-- **Probabilistic Aldous–zeta(2) limit (`\eqref{zeta2}`)**: on $K_{n,n}$ with independent
$\mathrm{Exp}(1)$ edge costs, $\lim_{n \to \infty} \mathbb{E}[C_n] = \pi^2 / 6$. -/
theorem tendsto_integral_matchingCostRV_diag_atTop :
    Tendsto (fun n : ℕ ↦ ∫ ω, matchingCostRV n n n ω ∂edgeCostMeasure n n) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
  refine tendsto_ratFirstCumulant_diag_atTop.congr fun n ↦ ?_
  rw [ratFirstCumulant_diag_eq_harmonic_sq, integral_matchingCostRV_diag_eq_parisi]

/-- Zeta-value form of `tendsto_integral_matchingCostRV_diag_atTop`. -/
theorem tendsto_integral_matchingCostRV_diag_atTop_zeta :
    Tendsto (fun n : ℕ ↦ ∫ ω, matchingCostRV n n n ω ∂edgeCostMeasure n n) atTop
      (𝓝 (riemannZeta 2).re) :=
  riemannZeta_two_re ▸ tendsto_integral_matchingCostRV_diag_atTop

/-- **Probabilistic Wästlund variance limit (`\eqref{varLimit}`)**:
$\lim_{n \to \infty} n\,\mathrm{Var}(C_n) = 4\,\mathrm{Re}\,\zeta(2) - 4\,\mathrm{Re}\,\zeta(3)$.
-/
theorem tendsto_mul_variance_matchingCostRV_diag_atTop_zeta :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * variance (matchingCostRV n n n) (edgeCostMeasure n n)) atTop
      (𝓝 (4 * (riemannZeta 2).re - 4 * (riemannZeta 3).re)) := by
  simp_rw [variance_matchingCostRV_eq_ratSecondCumulant le_rfl le_rfl]
  exact tendsto_mul_ratSecondCumulant_diag_atTop_zeta

/-- `asymptoticMatchingVariance` form of `tendsto_mul_variance_matchingCostRV_diag_atTop_zeta`. -/
theorem tendsto_mul_variance_matchingCostRV_diag_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * variance (matchingCostRV n n n) (edgeCostMeasure n n)) atTop
      (𝓝 asymptoticMatchingVariance) := by
  simp_rw [variance_matchingCostRV_eq_ratSecondCumulant le_rfl le_rfl]
  exact tendsto_mul_ratSecondCumulant_diag_atTop

/-- Vanishing of the unscaled variance $\lim_{n \to \infty} \mathrm{Var}(C_n) = 0$. -/
theorem tendsto_variance_matchingCostRV_diag_atTop_zero :
    Tendsto (fun n : ℕ ↦ variance (matchingCostRV n n n) (edgeCostMeasure n n)) atTop (𝓝 0) := by
  simp_rw [variance_matchingCostRV_eq_ratSecondCumulant le_rfl le_rfl]
  exact tendsto_ratSecondCumulant_diag_atTop_zero

/-- **Convergence in probability $C_n \xrightarrow{\mathbb{P}} \pi^2 / 6$ (`Moments1.tex`,
line 5353)**: for every $\varepsilon > 0$,
$\lim_{n \to \infty} \mathbb{P}(|C_n - \pi^2 / 6| \ge \varepsilon) = 0$. -/
theorem tendsto_measure_abs_matchingCostRV_sub_pi_sq_div_six {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦ (edgeCostMeasure n n) {ω | ε ≤ |matchingCostRV n n n ω - Real.pi ^ 2 / 6|})
      atTop (𝓝 0) := by
  set N : ℕ := Nat.ceil (2 / ε) + 1
  have hvar_lim : Tendsto
      (fun n : ℕ ↦
        ENNReal.ofReal (variance (matchingCostRV n n n) (edgeCostMeasure n n) / (ε / 2) ^ 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun n : ℕ ↦ variance (matchingCostRV n n n) (edgeCostMeasure n n) / (ε / 2) ^ 2)
        atTop (𝓝 0) := by
      simpa using tendsto_variance_matchingCostRV_diag_atTop_zero.div_const ((ε / 2) ^ 2)
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvar_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn1 : 1 ≤ n := by omega
  have hmean : (∫ ω, matchingCostRV n n n ω ∂edgeCostMeasure n n) = ratFirstCumulant n n n := by
    rw [integral_matchingCostRV_diag_eq_parisi, ratFirstCumulant_diag_eq_harmonic_sq]
  have h1n_le : 1 / (n : ℝ) ≤ ε / 2 := by
    have hceil : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil (2 / ε)
    have hn_gt : (Nat.ceil (2 / ε) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : _ < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [div_le_div_iff₀ hn_pos zero_lt_two, one_mul]
    have h2 : 2 ≤ ε * (n : ℝ) := (div_le_iff₀' hε).mp (hceil.trans hn_gt.le)
    linarith
  have hbias :
      |(∫ ω, matchingCostRV n n n ω ∂edgeCostMeasure n n) - Real.pi ^ 2 / 6| ≤ ε / 2 := by
    rw [hmean]
    exact (abs_ratFirstCumulant_diag_sub_pi_sq_div_six_le hn1).trans h1n_le
  have hsub : {ω | ε ≤ |matchingCostRV n n n ω - Real.pi ^ 2 / 6|} ⊆
      {ω | ε / 2 ≤
        |matchingCostRV n n n ω - ∫ ω', matchingCostRV n n n ω' ∂edgeCostMeasure n n|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri := abs_sub_le (matchingCostRV n n n ω)
      (∫ ω', matchingCostRV n n n ω' ∂edgeCostMeasure n n) (Real.pi ^ 2 / 6)
    linarith
  have hmemLp : MemLp (matchingCostRV n n n) 2 (edgeCostMeasure n n) :=
    memLp_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_matchingCostRV le_rfl le_rfl) 2
  exact (measure_mono hsub).trans (meas_ge_le_variance_div_sq hmemLp (half_pos hε))

/-- Real-valued probability form of `tendsto_measure_abs_matchingCostRV_sub_pi_sq_div_six`. -/
theorem tendsto_measureReal_abs_matchingCostRV_sub_pi_sq_div_six {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n : ℕ ↦
        (edgeCostMeasure n n).real {ω | ε ≤ |matchingCostRV n n n ω - Real.pi ^ 2 / 6|})
      atTop (𝓝 0) := by
  simpa [Measure.real, Function.comp_def] using
    ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp
      (tendsto_measure_abs_matchingCostRV_sub_pi_sq_div_six hε)

/-! ### 2. Rescaled Perfect-Matching Cost $\tilde{C}_n$ and Cumulant Scaling -/

/-- Rescaled $n \times n$ minimum perfect-matching cost
$\tilde{C}_n = \sqrt{n}\,(C_{n,n,n} - \pi^2 / 6)$ (`\eqref{rescaled}`, `Moments1.tex`, line 5381).
-/
noncomputable def rescaledMatchingCostRV (n : ℕ) (ω : Fin n × Fin n → ℝ) : ℝ :=
  Real.sqrt (n : ℝ) * (matchingCostRV n n n ω - Real.pi ^ 2 / 6)

/-- Definitional unfolding of `rescaledMatchingCostRV`. -/
theorem rescaledMatchingCostRV_def (n : ℕ) (ω : Fin n × Fin n → ℝ) :
    rescaledMatchingCostRV n ω =
      Real.sqrt (n : ℝ) * (matchingCostRV n n n ω - Real.pi ^ 2 / 6) := by rfl

/-- Finite-$n$-mean-centered rescaled matching cost $\sqrt{n}\,(C_{n,n,n} - \mathbb{E}[C_{n,n,n}])$
(`Moments1.tex`, line 5383). -/
noncomputable def meanCenteredMatchingCostRV (n : ℕ) (ω : Fin n × Fin n → ℝ) : ℝ :=
  Real.sqrt (n : ℝ) *
    (matchingCostRV n n n ω - ∫ ω', matchingCostRV n n n ω' ∂edgeCostMeasure n n)

/-- Definitional unfolding of `meanCenteredMatchingCostRV`. -/
theorem meanCenteredMatchingCostRV_def (n : ℕ) (ω : Fin n × Fin n → ℝ) :
    meanCenteredMatchingCostRV n ω =
      Real.sqrt (n : ℝ) *
        (matchingCostRV n n n ω - ∫ ω', matchingCostRV n n n ω' ∂edgeCostMeasure n n) := by rfl

/-- Measurability of `rescaledMatchingCostRV n`. -/
@[fun_prop]
theorem measurable_rescaledMatchingCostRV (n : ℕ) : Measurable (rescaledMatchingCostRV n) := by
  have hfn : rescaledMatchingCostRV n =
      fun ω ↦ Real.sqrt (n : ℝ) * (matchingCostRV n n n ω - Real.pi ^ 2 / 6) :=
    funext (rescaledMatchingCostRV_def n)
  rw [hfn]
  exact measurable_const.mul ((measurable_matchingCostRV n n n).sub measurable_const)

/-- Measurability of `meanCenteredMatchingCostRV n`. -/
@[fun_prop]
theorem measurable_meanCenteredMatchingCostRV (n : ℕ) :
    Measurable (meanCenteredMatchingCostRV n) := by
  have hfn : meanCenteredMatchingCostRV n = fun ω ↦
      Real.sqrt (n : ℝ) *
        (matchingCostRV n n n ω - ∫ ω', matchingCostRV n n n ω' ∂edgeCostMeasure n n) :=
    funext (meanCenteredMatchingCostRV_def n)
  rw [hfn]
  exact measurable_const.mul ((measurable_matchingCostRV n n n).sub measurable_const)

/-- For every $n \in \mathbb{N}$, $0$ lies in the interior of
`integrableExpSet (rescaledMatchingCostRV n) (edgeCostMeasure n n)`. -/
theorem zero_mem_interior_integrableExpSet_rescaledMatchingCostRV (n : ℕ) :
    (0 : ℝ) ∈ interior (integrableExpSet (rescaledMatchingCostRV n) (edgeCostMeasure n n)) := by
  have h0 := zero_mem_interior_integrableExpSet_matchingCostRV (k := n) le_rfl le_rfl
  have h1 := zero_mem_interior_integrableExpSet_add_const h0 (-(Real.pi ^ 2 / 6))
  have hfn : rescaledMatchingCostRV n =
      fun ω ↦ Real.sqrt (n : ℝ) * (matchingCostRV n n n ω + -(Real.pi ^ 2 / 6)) := by
    ext ω
    rw [rescaledMatchingCostRV_def, sub_eq_add_neg]
  rw [hfn]
  exact zero_mem_interior_integrableExpSet_const_mul h1 (Real.sqrt (n : ℝ))

/-- **Moment generating function of $\tilde{C}_n$ (`\eqref{5398}`)**:
$\tilde{F}_n(t) = e^{-t \sqrt{n} \pi^2 / 6} F_n(t \sqrt{n})$. -/
theorem mgf_rescaledMatchingCostRV (n : ℕ) (t : ℝ) :
    mgf (rescaledMatchingCostRV n) (edgeCostMeasure n n) t =
      Real.exp (-(t * Real.sqrt (n : ℝ) * (Real.pi ^ 2 / 6))) *
        mgf (matchingCostRV n n n) (edgeCostMeasure n n) (t * Real.sqrt (n : ℝ)) := by
  have hfn : rescaledMatchingCostRV n =
      fun ω ↦ Real.sqrt (n : ℝ) * (matchingCostRV n n n ω + -(Real.pi ^ 2 / 6)) := by
    ext ω
    rw [rescaledMatchingCostRV_def, sub_eq_add_neg]
  rw [hfn, mgf_const_mul, mgf_add_const]
  have hexp : Real.sqrt (n : ℝ) * t * -(Real.pi ^ 2 / 6) =
      -(t * Real.sqrt (n : ℝ) * (Real.pi ^ 2 / 6)) := by ring
  rw [hexp, mul_comm (Real.sqrt (n : ℝ)) t, mul_comm]

/-- First cumulant of $\tilde{C}_n$: $\kappa_1(\tilde{C}_n) = \sqrt{n}\,(\kappa_1(C_n) - \pi^2/6)$.
-/
theorem cumulant_one_rescaledMatchingCostRV (n : ℕ) :
    cumulant (rescaledMatchingCostRV n) 1 (edgeCostMeasure n n) =
      Real.sqrt (n : ℝ) * (ratFirstCumulant n n n - Real.pi ^ 2 / 6) := by
  have h0 := zero_mem_interior_integrableExpSet_matchingCostRV (k := n) le_rfl le_rfl
  have h1 := zero_mem_interior_integrableExpSet_add_const h0 (-(Real.pi ^ 2 / 6))
  have hfn : rescaledMatchingCostRV n =
      fun ω ↦ Real.sqrt (n : ℝ) * (matchingCostRV n n n ω + -(Real.pi ^ 2 / 6)) := by
    ext ω
    rw [rescaledMatchingCostRV_def, sub_eq_add_neg]
  rw [hfn, cumulant_const_mul h1, pow_one, cumulant_add_const_one h0,
    cumulant_one_matchingCostRV_eq_ratFirstCumulant le_rfl le_rfl, sub_eq_add_neg]

/-- $\lim_{n \to \infty} \kappa_1(\tilde{C}_n) = 0$ (`Moments1.tex`, line 5407). -/
theorem tendsto_cumulant_one_rescaledMatchingCostRV :
    Tendsto (fun n : ℕ ↦ cumulant (rescaledMatchingCostRV n) 1 (edgeCostMeasure n n))
      atTop (𝓝 0) := by
  simp_rw [cumulant_one_rescaledMatchingCostRV]
  exact tendsto_sqrt_mul_ratFirstCumulant_sub_pi_sq_div_six

/-- Higher cumulants of $\tilde{C}_n$ (`Moments1.tex`, line 5410): for $p \ge 2$,
$\kappa_p(\tilde{C}_n) = (\sqrt{n})^p\,\kappa_p(C_n)$. -/
theorem cumulant_rescaledMatchingCostRV_of_two_le (n : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    cumulant (rescaledMatchingCostRV n) p (edgeCostMeasure n n) =
      (Real.sqrt (n : ℝ)) ^ p * cumulant (matchingCostRV n n n) p (edgeCostMeasure n n) := by
  have h0 := zero_mem_interior_integrableExpSet_matchingCostRV (k := n) le_rfl le_rfl
  have h1 : (0 : ℝ) ∈ interior
      (integrableExpSet (fun ω ↦ matchingCostRV n n n ω - Real.pi ^ 2 / 6)
        (edgeCostMeasure n n)) := by
    simpa only [sub_eq_add_neg] using
      zero_mem_interior_integrableExpSet_add_const h0 (-(Real.pi ^ 2 / 6))
  have hfn : rescaledMatchingCostRV n =
      fun ω ↦ Real.sqrt (n : ℝ) * (matchingCostRV n n n ω - Real.pi ^ 2 / 6) :=
    funext (rescaledMatchingCostRV_def n)
  rw [hfn, cumulant_const_mul h1, cumulant_sub_const_of_two_le h0 _ hp]

/-- Second cumulant of $\tilde{C}_n$: $\kappa_2(\tilde{C}_n) = n\,\kappa_2(C_n)$. -/
theorem cumulant_two_rescaledMatchingCostRV (n : ℕ) :
    cumulant (rescaledMatchingCostRV n) 2 (edgeCostMeasure n n) =
      (n : ℝ) * ratSecondCumulant n n n := by
  rw [cumulant_rescaledMatchingCostRV_of_two_le n le_rfl, Real.sq_sqrt (Nat.cast_nonneg n),
    cumulant_two_matchingCostRV_eq_ratSecondCumulant le_rfl le_rfl]

/-- $\lim_{n \to \infty} \kappa_2(\tilde{C}_n) =
4\,\mathrm{Re}\,\zeta(2) - 4\,\mathrm{Re}\,\zeta(3)$ (`Moments1.tex`, line 5408). -/
theorem tendsto_cumulant_two_rescaledMatchingCostRV :
    Tendsto (fun n : ℕ ↦ cumulant (rescaledMatchingCostRV n) 2 (edgeCostMeasure n n))
      atTop (𝓝 asymptoticMatchingVariance) := by
  simp_rw [cumulant_two_rescaledMatchingCostRV]
  exact tendsto_mul_ratSecondCumulant_diag_atTop

/-! ### 3. Unconditional Cumulant Positivity ($k = 1, 2$) and Large-$p$ Asymptotic ($k = 3$) -/

private theorem roots_one_sub_C_mul_X {c : ℂ} (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X : ℂ[X]).roots = {c⁻¹} := by
  have hfac : (1 : ℂ[X]) - Polynomial.C c * Polynomial.X =
      Polynomial.C (-c) * (Polynomial.X - Polynomial.C c⁻¹) := by
    apply Polynomial.funext; intro z
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp [hc]
    ring
  rw [hfac, Polynomial.roots_C_mul _ (neg_ne_zero.mpr hc), Polynomial.roots_X_sub_C]

/-- Exact cumulants for $k = 1$: for $1 \le m$, $1 \le n$, and $1 \le p$,
$\kappa_p(C_{1,m,n}) = (p - 1)! / (mn)^p$. -/
theorem cumulant_matchingCostRV_one_eq {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    cumulant (matchingCostRV 1 m n) p (edgeCostMeasure m n) =
      ((p - 1).factorial : ℝ) / ((m : ℝ) * n) ^ p := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c : ℂ := 1 / ((m : ℂ) * (n : ℂ))
  have hc0 : c ≠ 0 := one_div_ne_zero (mul_ne_zero hm0 hn0)
  set Q : ℂ[X] := 1 - Polynomial.C c * Polynomial.X
  have hQ0 : Q.eval 0 = 1 := by simp [Q]
  have hmgf_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (mgf (matchingCostRV 1 m n) (edgeCostMeasure m n) t : ℂ) =
        (1 : ℂ[X]).eval (t : ℂ) / Q.eval (t : ℂ) := by
    filter_upwards [isOpen_Iio.mem_nhds zero_lt_one] with t ht
    rw [Set.mem_Iio] at ht
    have hmn_ge1 : (1 : ℝ) ≤ (m : ℝ) * n / (1 : ℕ) := by
      simp only [Nat.cast_one, div_one]
      exact_mod_cast Nat.mul_pos (by omega : 0 < m) (by omega : 0 < n)
    have hQt : Q.eval (t : ℂ) ≠ 0 := fun h0 ↦ by
      have hmem : (t : ℂ) ∈ Q.roots :=
        (Polynomial.mem_roots (fun hQ ↦ by simp [hQ] at hQ0)).mpr h0
      rw [roots_one_sub_C_mul_X hc0, Multiset.mem_singleton] at hmem
      have hre := congrArg Complex.re hmem
      have cinv : c⁻¹ = (((m : ℝ) * n : ℝ) : ℂ) := by dsimp [c]; push_cast; field_simp
      rw [cinv, Complex.ofReal_re, Complex.ofReal_re] at hre
      simp only [Nat.cast_one, div_one] at hmn_ge1
      linarith
    rw [← complexMGF_ofReal,
      complexMGF_eq_evalRatFunc_mgfRat le_rfl hm hn (by simpa using lt_of_lt_of_le ht hmn_ge1),
      mgfRat_one_eq hm hn]
    have hrat : (1 : RatFunc ℂ) / (1 - RatFunc.C c * RatFunc.X) =
        algebraMap ℂ[X] (RatFunc ℂ) 1 / algebraMap ℂ[X] (RatFunc ℂ) Q := by
      simp [Q, map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [hrat, evalRatFunc_algebraMap_div hQt, Polynomial.eval_one]
  have hcum := cumulant_eq_sum_inv_pow_roots_re
    (zero_mem_interior_integrableExpSet_matchingCostRV hm hn)
    (by simp : (1 : ℂ[X]).eval 0 = 1) hQ0 hmgf_ev hp
  rw [hcum, roots_one_sub_C_mul_X hc0, Polynomial.roots_one]
  simp only [Multiset.map_singleton, Multiset.sum_singleton, inv_inv, Multiset.empty_eq_zero,
    Multiset.map_zero, Multiset.sum_zero, Complex.zero_re, sub_zero]
  have hc_re : (c ^ p).re = 1 / ((m : ℝ) * n) ^ p := by
    have hc_cast : c = ((1 / ((m : ℝ) * n) : ℝ) : ℂ) := by dsimp [c]; push_cast; rfl
    rw [hc_cast, ← Complex.ofReal_pow, Complex.ofReal_re, one_div_pow]
  rw [hc_re]
  ring

/-- Unconditional positivity of all cumulants for $k = 1$ ($1 \le m, n$, $1 \le p$). -/
theorem cumulant_matchingCostRV_one_pos {m n p : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    0 < cumulant (matchingCostRV 1 m n) p (edgeCostMeasure m n) := by
  rw [cumulant_matchingCostRV_one_eq hm hn hp]
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (pow_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) p)

/-- Exact cumulants for $k = 2$: for $2 \le m$, $2 \le n$, and $1 \le p$,
$$\kappa_p(C_{2,m,n}) = (p - 1)!\left(\left(\frac{2}{mn}\right)^p +
  \left(\frac{1}{(m - 1)n}\right)^p + \left(\frac{1}{m(n - 1)}\right)^p -
  \left(\frac{1}{mn}\right)^p\right).$$ -/
theorem cumulant_matchingCostRV_two_eq {m n p : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    cumulant (matchingCostRV 2 m n) p (edgeCostMeasure m n) =
      ((p - 1).factorial : ℝ) *
        ((2 / ((m : ℝ) * n)) ^ p + (1 / (((m - 1 : ℕ) : ℝ) * n)) ^ p +
          (1 / ((m : ℝ) * (n - 1 : ℕ))) ^ p - (1 / ((m : ℝ) * n)) ^ p) := by
  set cP : ℂ := 1 / ((m : ℂ) * (n : ℂ))
  set c1 : ℂ := 2 / ((m : ℂ) * (n : ℂ))
  set c2 : ℂ := 1 / (((m - 1 : ℕ) : ℂ) * (n : ℂ))
  set c3 : ℂ := 1 / ((m : ℂ) * ((n - 1 : ℕ) : ℂ))
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : ((m - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcP : cP ≠ 0 := one_div_ne_zero (mul_ne_zero hm0 hn0)
  have hc1 : c1 ≠ 0 := div_ne_zero two_ne_zero (mul_ne_zero hm0 hn0)
  have hc2 : c2 ≠ 0 := one_div_ne_zero (mul_ne_zero hm1 hn0)
  have hc3 : c3 ≠ 0 := one_div_ne_zero (mul_ne_zero hm0 hn1)
  set P : ℂ[X] := 1 - Polynomial.C cP * Polynomial.X
  set Q₁ : ℂ[X] := 1 - Polynomial.C c1 * Polynomial.X
  set Q₂ : ℂ[X] := 1 - Polynomial.C c2 * Polynomial.X
  set Q₃ : ℂ[X] := 1 - Polynomial.C c3 * Polynomial.X
  set Q : ℂ[X] := Q₁ * Q₂ * Q₃
  have hP0 : P.eval 0 = 1 := by simp [P]
  have hQ0 : Q.eval 0 = 1 := by simp [Q, Q₁, Q₂, Q₃]
  have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0
  have hQ12_ne : Q₁ * Q₂ ≠ 0 := fun h ↦ hQ_ne (by simp [Q, h])
  have hmgf_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (mgf (matchingCostRV 2 m n) (edgeCostMeasure m n) t : ℂ) =
        P.eval (t : ℂ) / Q.eval (t : ℂ) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ Q.eval (t : ℂ)) 0 :=
      (Q.continuous.comp Complex.continuous_ofReal).continuousAt
    have hQ_nhds : ∀ᶠ t : ℝ in 𝓝 0, Q.eval (t : ℂ) ≠ 0 :=
      hcont.eventually_ne (by simpa using hQ0.trans_ne one_ne_zero)
    filter_upwards [isOpen_Iio.mem_nhds zero_lt_one, hQ_nhds] with t ht hQt
    rw [Set.mem_Iio] at ht
    have hmn2 : (1 : ℝ) ≤ (m : ℝ) * n / 2 := by
      have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [← complexMGF_ofReal,
      complexMGF_eq_evalRatFunc_mgfRat (by omega) hm hn
        (by simpa using lt_of_lt_of_le ht hmn2),
      mgfRat_two_eq hm hn, evalRatFunc_algebraMap_div hQt]
  have hcum := cumulant_eq_sum_inv_pow_roots_re
    (zero_mem_interior_integrableExpSet_matchingCostRV hm hn) hP0 hQ0 hmgf_ev hp
  have hQroots : Q.roots = {c1⁻¹} + {c2⁻¹} + {c3⁻¹} := by
    dsimp [Q]
    rw [Polynomial.roots_mul hQ_ne, Polynomial.roots_mul hQ12_ne,
      roots_one_sub_C_mul_X hc1, roots_one_sub_C_mul_X hc2, roots_one_sub_C_mul_X hc3]
    rfl
  rw [hcum, roots_one_sub_C_mul_X hcP, hQroots]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    inv_inv, Complex.add_re]
  have hreP : (cP ^ p).re = (1 / ((m : ℝ) * n)) ^ p := by
    have hc : cP = ((1 / ((m : ℝ) * n) : ℝ) : ℂ) := by dsimp [cP]; push_cast; rfl
    rw [hc, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre1 : (c1 ^ p).re = (2 / ((m : ℝ) * n)) ^ p := by
    have hc : c1 = ((2 / ((m : ℝ) * n) : ℝ) : ℂ) := by dsimp [c1]; push_cast; rfl
    rw [hc, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre2 : (c2 ^ p).re = (1 / (((m - 1 : ℕ) : ℝ) * n)) ^ p := by
    have hc : c2 = ((1 / (((m - 1 : ℕ) : ℝ) * n) : ℝ) : ℂ) := by dsimp [c2]; push_cast; rfl
    rw [hc, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre3 : (c3 ^ p).re = (1 / ((m : ℝ) * (n - 1 : ℕ))) ^ p := by
    have hc : c3 = ((1 / ((m : ℝ) * (n - 1 : ℕ)) : ℝ) : ℂ) := by dsimp [c3]; push_cast; rfl
    rw [hc, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hreP, hre1, hre2, hre3]

/-- Unconditional positivity of all cumulants for $k = 2$ ($2 \le m, n$, $1 \le p$). -/
theorem cumulant_matchingCostRV_two_pos {m n p : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    0 < cumulant (matchingCostRV 2 m n) p (edgeCostMeasure m n) := by
  rw [cumulant_matchingCostRV_two_eq hm hn hp]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h12 : (1 / ((m : ℝ) * n)) ^ p ≤ (2 / ((m : ℝ) * n)) ^ p :=
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right one_le_two (mul_pos hm_pos hn_pos).le) p
  have hpos2 : 0 < (1 / (((m - 1 : ℕ) : ℝ) * n)) ^ p := pow_pos (by positivity) p
  have hpos3 : 0 < (1 / ((m : ℝ) * (n - 1 : ℕ))) ^ p := pow_pos (by positivity) p
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by linarith)

/-- **Large-$p$ cumulant asymptotic for $C_{3,3,3}$ (`Moments1.tex`, line 5744)**:
$\lim_{p \to \infty} \frac{3^p}{(p - 1)!}\,\kappa_p(C_{3,3,3}) = 5$. -/
theorem tendsto_scaled_cumulant_matchingCostRV_three :
    Tendsto
      (fun p : ℕ ↦
        cumulant (matchingCostRV 3 3 3) p (edgeCostMeasure 3 3) * (3 : ℝ) ^ p /
          ((p - 1).factorial : ℝ))
      atTop (𝓝 5) := by
  set R_num : ℂ[X] := 162 - 90 * Polynomial.X + 16 * Polynomial.X ^ 2 - Polynomial.X ^ 3
  have hR_ne : R_num ≠ 0 := fun h ↦ by
    have h0 := congrArg (Polynomial.eval 0) h
    simp [R_num] at h0
  have hroots_gt3 : ∀ ρ ∈ R_num.roots, (3 : ℝ) < ‖ρ‖ := by
    intro ρ hρ
    by_contra hle
    push Not at hle
    have hρ0 : R_num.eval ρ = 0 := (Polynomial.mem_roots hR_ne).mp hρ
    have hρ_ne3 : ρ ≠ 3 := fun h3 ↦ by subst h3; norm_num [R_num] at hρ0
    have hρ_ne4 : ρ ≠ 4 := fun h4 ↦ by subst h4; norm_num [R_num] at hρ0
    set Q_raw : ℂ[X] := (4 - Polynomial.X) * (3 - Polynomial.X) ^ 5
    have hQ_ne0 : Q_raw ≠ 0 := fun h ↦ by
      have h0 := congrArg (Polynomial.eval 0) h
      simp [Q_raw] at h0
    have hmul := (RatFunc.num_mul_eq_mul_denom_iff hQ_ne0).mpr mgfRat_three_three_three
    have hev := congrArg (Polynomial.eval ρ) hmul
    dsimp only [R_num] at hρ0
    simp only [Polynomial.eval_mul, hρ0, mul_zero, zero_mul] at hev
    have hQ_ρ : Q_raw.eval ρ ≠ 0 := by
      simp only [Q_raw, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hρ_ne4))
        (pow_ne_zero 5 (sub_ne_zero.mpr (Ne.symm hρ_ne3)))
    have hnum0 : (mgfRat 3 3 3).num.eval ρ = 0 := (mul_eq_zero.mp hev).resolve_right hQ_ρ
    exact mgfRat_three_zeroFree le_rfl le_rfl (by norm_num; exact hle) hnum0
  have hmultiset_zero : ∀ M : Multiset ℂ, (∀ ρ ∈ M, (3 : ℝ) < ‖ρ‖) →
      Tendsto (fun p : ℕ ↦ (M.map fun ρ ↦ ((3 : ℂ) / ρ) ^ p).sum) atTop (𝓝 0) := by
    intro M hM
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      have ha : (3 : ℝ) < ‖a‖ := hM a (Multiset.mem_cons_self a M)
      have hnorm : ‖(3 : ℂ) / a‖ < 1 := by
        rw [norm_div, Complex.norm_ofNat]
        exact (div_lt_one (by linarith)).mpr ha
      simpa only [Multiset.map_cons, Multiset.sum_cons, add_zero] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).add
          (ih fun ρ hρ ↦ hM ρ (Multiset.mem_cons_of_mem hρ))
  have htend_re : Tendsto
      (fun p : ℕ ↦ ((R_num.roots.map fun ρ ↦ ((3 : ℂ) / ρ) ^ p).sum).re) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Complex.continuous_re.tendsto 0).comp (hmultiset_zero R_num.roots hroots_gt3)
  have htend_34 : Tendsto (fun p : ℕ ↦ ((3 : ℝ) / 4) ^ p) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have htend_rhs : Tendsto
      (fun p : ℕ ↦ (5 : ℝ) + ((3 : ℝ) / 4) ^ p -
        ((R_num.roots.map fun ρ ↦ ((3 : ℂ) / ρ) ^ p).sum).re)
      atTop (𝓝 5) := by
    simpa using (tendsto_const_nhds.add htend_34).sub htend_re
  refine htend_rhs.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hfac_ne : ((p - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3_ne : (3 : ℝ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  have hscale_m : ∀ M : Multiset ℂ,
      (3 : ℝ) ^ p * ((M.map fun ρ ↦ ρ⁻¹ ^ p).sum).re =
        ((M.map fun ρ ↦ ((3 : ℂ) / ρ) ^ p).sum).re := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, mul_add, ih]
      congr 1
      have h1 : ((3 : ℂ) / a) ^ p = (((3 : ℝ) ^ p : ℝ) : ℂ) * a⁻¹ ^ p := by
        rw [div_eq_mul_inv, mul_pow]
        push_cast
        rfl
      rw [h1, Complex.re_ofReal_mul]
  rw [cumulant_matchingCostRV_three_eq hp, mul_assoc, mul_div_cancel_left₀ _ hfac_ne,
    mul_comm _ ((3 : ℝ) ^ p), mul_sub, mul_add, mul_div_cancel₀ _ h3_ne, mul_one_div, ← div_pow]
  rw [hscale_m R_num.roots]

/-! ### 4. Open Conjectures 10–12 and Propositions 13–16 -/

/-- Zero-freeness of the rational moment generating function $F_{k,m,n}$ on the open main disk
$|z| < mn / k$ centered at the origin. -/
def IsZeroFreeOnMainDisk (k m n : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ < (m : ℝ) * n / k → evalRatFunc (mgfRat k m n) z ≠ 0

/-- Definitional unfolding of `IsZeroFreeOnMainDisk`. -/
theorem isZeroFreeOnMainDisk_def (k m n : ℕ) :
    IsZeroFreeOnMainDisk k m n ↔
      ∀ z : ℂ, ‖z‖ < (m : ℝ) * n / k → evalRatFunc (mgfRat k m n) z ≠ 0 := Iff.rfl

/-- For $1 \le k \le \min(m, n)$, `IsZeroFreeOnMainDisk k m n` is equivalent to the reduced
numerator `(mgfRat k m n).num` having no complex zeros in $|z| < mn / k$. -/
theorem isZeroFreeOnMainDisk_iff_num_eval_ne_zero {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n) :
    IsZeroFreeOnMainDisk k m n ↔
      ∀ z : ℂ, ‖z‖ < (m : ℝ) * n / k → (mgfRat k m n).num.eval z ≠ 0 := by
  rw [isZeroFreeOnMainDisk_def]
  refine ⟨fun h z hz hnum ↦ h z hz (by rw [evalRatFunc_def, hnum, zero_div]), fun h z hz ↦ ?_⟩
  rw [evalRatFunc_def]
  refine div_ne_zero (h z hz) fun hden ↦ ?_
  have hle := le_norm_of_eval_defaultDenPoly_eq_zero hk1 hkm hkn
    (eval_defaultDenPoly_eq_zero_of_denom_eval_eq_zero hkm hkn hden)
  linarith

/-- For $1 \le k \le \min(m, n)$, `IsZeroFreeOnMainDisk k m n` is also equivalent to the unreduced
numerator `unreducedNumPoly k m n` having no complex zeros in $|z| < mn / k$ (since
`defaultDenPoly k m n` has no zeros in $|z| < mn / k$, no cancellation can occur inside this disk).
-/
theorem isZeroFreeOnMainDisk_iff_unreducedNumPoly_eval_ne_zero {k m n : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m) (hkn : k ≤ n) :
    IsZeroFreeOnMainDisk k m n ↔
      ∀ z : ℂ, ‖z‖ < (m : ℝ) * n / k → (unreducedNumPoly k m n).eval z ≠ 0 := by
  rw [isZeroFreeOnMainDisk_def]
  constructor
  · intro h z hz hP0
    have hQ : (defaultDenPoly k m n).eval z ≠ 0 := fun hQ0 ↦
      not_le.mpr hz (le_norm_of_eval_defaultDenPoly_eq_zero hk1 hkm hkn hQ0)
    refine h z hz ?_
    rw [mgfRat_eq_div_defaultDenPoly hkm hkn, evalRatFunc_algebraMap_div hQ, hP0, zero_div]
  · intro h z hz
    have hQ : (defaultDenPoly k m n).eval z ≠ 0 := fun hQ0 ↦
      not_le.mpr hz (le_norm_of_eval_defaultDenPoly_eq_zero hk1 hkm hkn hQ0)
    rw [mgfRat_eq_div_defaultDenPoly hkm hkn, evalRatFunc_algebraMap_div hQ]
    exact div_ne_zero (h z hz) hQ

/-- **Proposition 15 and $k \le 3$ verification of Conjecture 11**: for all
$1 \le k \le 3$ with $k \le m$ and $k \le n$, `IsZeroFreeOnMainDisk k m n` holds unconditionally.
-/
theorem isZeroFreeOnMainDisk_of_le_three {k m n : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hkm : k ≤ m)
    (hkn : k ≤ n) :
    IsZeroFreeOnMainDisk k m n := by
  rw [isZeroFreeOnMainDisk_iff_num_eval_ne_zero hk1 hkm hkn]
  intro z hz
  interval_cases k
  · exact mgfRat_one_zeroFree hkm hkn z
  · exact mgfRat_two_zeroFree hkm hkn (by simpa using hz.le)
  · exact mgfRat_three_zeroFree hkm hkn (by simpa using hz.le)

/-- Open Conjecture 10 (`\label{C:positive}`, `Moments1.tex`, line 6075): for all $1 \le k \le
\min(m, n)$ and all $p \ge 1$, the $p$-th cumulant $\kappa_p(C_{k,m,n})$ is strictly positive. -/
def PositiveCumulantsConjecture : Prop :=
  ∀ (k m n p : ℕ), 1 ≤ k → k ≤ m → k ≤ n → 1 ≤ p →
    0 < cumulant (matchingCostRV k m n) p (edgeCostMeasure m n)

/-- Definitional unfolding of `PositiveCumulantsConjecture`. -/
theorem positiveCumulantsConjecture_def :
    PositiveCumulantsConjecture ↔
      ∀ (k m n p : ℕ), 1 ≤ k → k ≤ m → k ≤ n → 1 ≤ p →
        0 < cumulant (matchingCostRV k m n) p (edgeCostMeasure m n) := Iff.rfl

/-- Open Conjecture 10 (weak nonnegative-cumulant form sufficient for Proposition 13,
`Moments1.tex`, lines 6075 and 6191): all cumulants $\kappa_p(C_{k,m,n})$ ($1 \le k \le \min(m, n)$,
$p \ge 1$) are nonnegative. -/
def NonnegCumulantsConjecture : Prop :=
  ∀ (k m n p : ℕ), 1 ≤ k → k ≤ m → k ≤ n → 1 ≤ p →
    0 ≤ cumulant (matchingCostRV k m n) p (edgeCostMeasure m n)

/-- Definitional unfolding of `NonnegCumulantsConjecture`. -/
theorem nonnegCumulantsConjecture_def :
    NonnegCumulantsConjecture ↔
      ∀ (k m n p : ℕ), 1 ≤ k → k ≤ m → k ≤ n → 1 ≤ p →
        0 ≤ cumulant (matchingCostRV k m n) p (edgeCostMeasure m n) := Iff.rfl

/-- Open Conjecture 11 (`\label{C:zeroFree}`, `Moments1.tex`, line 6083): for all $1 \le k \le
\min(m, n)$, the moment generating function $F_{k,m,n}(z)$ has no complex zeros in the open disk
$|z| < mn / k$. -/
def ZeroFreeDiskConjecture : Prop :=
  ∀ (k m n : ℕ), 1 ≤ k → k ≤ m → k ≤ n → IsZeroFreeOnMainDisk k m n

/-- Definitional unfolding of `ZeroFreeDiskConjecture`. -/
theorem zeroFreeDiskConjecture_def :
    ZeroFreeDiskConjecture ↔
      ∀ (k m n : ℕ), 1 ≤ k → k ≤ m → k ≤ n → IsZeroFreeOnMainDisk k m n := Iff.rfl

/-- Open Conjecture 12 (`\label{C:clt}`, `Moments1.tex`, line 6181): as $n \to \infty$,
$\sqrt{n}\,(C_{n,n,n} - \pi^2 / 6)$ converges in distribution to
$\mathcal{N}(0, 4\,\mathrm{Re}\,\zeta(2) - 4\,\mathrm{Re}\,\zeta(3))$. -/
def RescaledMatchingCLTConjecture : Prop :=
  TendstoInDistribution rescaledMatchingCostRV atTop id
    (fun n ↦ edgeCostMeasure n n)
    (gaussianReal 0 (Real.toNNReal asymptoticMatchingVariance))

/-- Definitional unfolding of `RescaledMatchingCLTConjecture`. -/
theorem rescaledMatchingCLTConjecture_def :
    RescaledMatchingCLTConjecture ↔
      TendstoInDistribution rescaledMatchingCostRV atTop id
        (fun n ↦ edgeCostMeasure n n)
        (gaussianReal 0 (Real.toNNReal asymptoticMatchingVariance)) := Iff.rfl

/-- Equivalence of `RescaledMatchingCLTConjecture` between centering by the limit $\pi^2 / 6$ and
centering by the exact finite-$n$ expectation $\mathbb{E}[C_n]$ (`Moments1.tex`, line 5383). -/
theorem rescaledMatchingCLTConjecture_iff_meanCentered :
    RescaledMatchingCLTConjecture ↔
      TendstoInDistribution meanCenteredMatchingCostRV atTop id
        (fun n ↦ edgeCostMeasure n n)
        (gaussianReal 0 (Real.toNNReal asymptoticMatchingVariance)) := by
  rw [rescaledMatchingCLTConjecture_def]
  let νLim : ProbabilityMeasure ℝ :=
    ⟨gaussianReal 0 (Real.toNNReal asymptoticMatchingVariance), inferInstance⟩
  let μRes : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(edgeCostMeasure n n).map (rescaledMatchingCostRV n),
      (Measure.isProbabilityMeasure_map_iff
        (measurable_rescaledMatchingCostRV n).aemeasurable).mpr inferInstance⟩
  let μMean : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(edgeCostMeasure n n).map (meanCenteredMatchingCostRV n),
      (Measure.isProbabilityMeasure_map_iff
        (measurable_meanCenteredMatchingCostRV n).aemeasurable).mpr inferInstance⟩
  set δ : ℕ → ℝ := fun n ↦ Real.sqrt (n : ℝ) * (ratFirstCumulant n n n - Real.pi ^ 2 / 6)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_sqrt_mul_ratFirstCumulant_sub_pi_sq_div_six
  have hshift : ∀ n ω, meanCenteredMatchingCostRV n ω = rescaledMatchingCostRV n ω - δ n := by
    intro n ω
    rw [meanCenteredMatchingCostRV_def, rescaledMatchingCostRV_def,
      integral_matchingCostRV_diag_eq_parisi, ← ratFirstCumulant_diag_eq_harmonic_sq]
    dsimp only [δ]
    ring
  have hcf_rel : ∀ n t, charFun (μMean n : Measure ℝ) t =
      Complex.exp (-((t : ℂ) * (δ n : ℂ) * Complex.I)) * charFun (μRes n : Measure ℝ) t := by
    intro n t
    change charFun ((edgeCostMeasure n n).map (meanCenteredMatchingCostRV n)) t =
      Complex.exp (-((t : ℂ) * (δ n : ℂ) * Complex.I)) *
        charFun ((edgeCostMeasure n n).map (rescaledMatchingCostRV n)) t
    rw [charFun_apply_real, charFun_apply_real,
      integral_map (measurable_meanCenteredMatchingCostRV n).aemeasurable (by fun_prop),
      integral_map (measurable_rescaledMatchingCostRV n).aemeasurable (by fun_prop),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [hshift n ω, Complex.ofReal_sub, ← Complex.exp_add]
    congr 1
    ring
  have hexp_lim : ∀ t : ℝ,
      Tendsto (fun n ↦ Complex.exp (-((t : ℂ) * (δ n : ℂ) * Complex.I))) atTop (𝓝 1) := fun t ↦ by
    have h1 : Tendsto (fun n ↦ -((t : ℂ) * (δ n : ℂ) * Complex.I)) atTop (𝓝 0) := by
      have hc : Tendsto (fun n ↦ (δ n : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hδ_lim
      simpa using ((hc.const_mul (t : ℂ)).mul_const Complex.I).neg
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp h1
  have hexp_inv_lim : ∀ t : ℝ,
      Tendsto (fun n ↦ Complex.exp ((t : ℂ) * (δ n : ℂ) * Complex.I)) atTop (𝓝 1) := fun t ↦ by
    simpa using hexp_lim (-t)
  constructor
  · intro h
    refine ⟨fun n ↦ (measurable_meanCenteredMatchingCostRV n).aemeasurable, aemeasurable_id, ?_⟩
    have hres_t : Tendsto μRes atTop (𝓝 νLim) := by
      simpa [μRes, νLim, Measure.map_id] using h.tendsto
    have hmean_t : Tendsto μMean atTop (𝓝 νLim) := by
      rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun] at hres_t ⊢
      intro t
      simpa [hcf_rel _ t] using (hexp_lim t).mul (hres_t t)
    simpa [μMean, νLim, Measure.map_id] using hmean_t
  · intro h
    refine ⟨fun n ↦ (measurable_rescaledMatchingCostRV n).aemeasurable, aemeasurable_id, ?_⟩
    have hmean_t : Tendsto μMean atTop (𝓝 νLim) := by
      simpa [μMean, νLim, Measure.map_id] using h.tendsto
    have hres_t : Tendsto μRes atTop (𝓝 νLim) := by
      rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun] at hmean_t ⊢
      intro t
      have hmul := (hexp_inv_lim t).mul (hmean_t t)
      rw [one_mul] at hmul
      refine hmul.congr fun n ↦ ?_
      rw [hcf_rel n t, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    simpa [μRes, νLim, Measure.map_id] using hres_t

/-- **Proposition 13 (instance-level for $C_{k,m,n}$, `Moments1.tex`, line 6191)**: if $1 \le k \le
\min(m, n)$ and all cumulants $\kappa_p(C_{k,m,n})$ ($p \ge 1$) are nonnegative, then
`IsZeroFreeOnMainDisk k m n` holds. -/
theorem isZeroFreeOnMainDisk_of_nonneg_cumulants {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hkn : k ≤ n)
    (hκ : ∀ p : ℕ, 1 ≤ p → 0 ≤ cumulant (matchingCostRV k m n) p (edgeCostMeasure m n)) :
    IsZeroFreeOnMainDisk k m n := by
  rw [isZeroFreeOnMainDisk_iff_unreducedNumPoly_eval_ne_zero hk1 hkm hkn]
  intro z hz hP0
  have hmem : z ∈ (unreducedNumPoly k m n).roots :=
    (Polynomial.mem_roots (unreducedNumPoly_ne_zero k m n)).mpr hP0
  obtain ⟨ξ, hξ, hle⟩ := prop_nonneg_cumulants_zeroFree
    (zero_mem_interior_integrableExpSet_matchingCostRV hkm hkn)
    (eval_zero_unreducedNumPoly k m n) (eval_zero_defaultDenPoly k m n)
    (eventually_mgf_matchingCostRV_eq_div hkm hkn) hκ z hmem
  have hξ0 : (defaultDenPoly k m n).eval ξ = 0 :=
    (Polynomial.mem_roots (defaultDenPoly_ne_zero k m n)).mp hξ
  linarith [le_norm_of_eval_defaultDenPoly_eq_zero hk1 hkm hkn hξ0]

/-- **Proposition 13 (`NonnegCumulantsConjecture → ZeroFreeDiskConjecture`)**. -/
theorem nonnegCumulantsConjecture_imp_zeroFreeDiskConjecture :
    NonnegCumulantsConjecture → ZeroFreeDiskConjecture := by
  rw [nonnegCumulantsConjecture_def, zeroFreeDiskConjecture_def]
  exact fun h k m n hk1 hkm hkn ↦
    isZeroFreeOnMainDisk_of_nonneg_cumulants hk1 hkm hkn (fun p hp ↦ h k m n p hk1 hkm hkn hp)

/-- **Proposition 13 (`Conjecture 10 → Conjecture 11`, `Moments1.tex`, line 6189)**:
`PositiveCumulantsConjecture → ZeroFreeDiskConjecture`. -/
theorem positiveCumulantsConjecture_imp_zeroFreeDiskConjecture :
    PositiveCumulantsConjecture → ZeroFreeDiskConjecture := fun h ↦
  nonnegCumulantsConjecture_imp_zeroFreeDiskConjecture
    (nonnegCumulantsConjecture_def.mpr fun k m n p hk1 hkm hkn hp ↦
      (positiveCumulantsConjecture_def.mp h k m n p hk1 hkm hkn hp).le)

private theorem choose_two_add_succ_choose_two (n : ℕ) :
    n.choose 2 + (n + 1).choose 2 = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right,
      Nat.choose_one_right]
    linarith

/-- Quantitative cumulant bound (`Moments1.tex`, line 6218): if $1 \le n$ and
`IsZeroFreeOnMainDisk n n n` holds, then for every $p \ge 1$,
$|\kappa_p(C_{n,n,n})| \le (p - 1)!\,n^2 / n^p$. -/
theorem abs_cumulant_matchingCostRV_diag_le_of_isZeroFreeOnMainDisk {n p : ℕ} (hn : 1 ≤ n)
    (hzf : IsZeroFreeOnMainDisk n n n) (hp : 1 ≤ p) :
    |cumulant (matchingCostRV n n n) p (edgeCostMeasure n n)| ≤
      ((p - 1).factorial : ℝ) * (n : ℝ) ^ 2 / (n : ℝ) ^ p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hzf_P := (isZeroFreeOnMainDisk_iff_unreducedNumPoly_eval_ne_zero hn le_rfl le_rfl).mp hzf
  have hQ_roots : ∀ ξ ∈ (defaultDenPoly n n n).roots, (n : ℝ) ≤ ‖ξ‖ := fun ξ hξ ↦ by
    have h0 := (Polynomial.mem_roots (defaultDenPoly_ne_zero n n n)).mp hξ
    have hle := le_norm_of_eval_defaultDenPoly_eq_zero hn le_rfl le_rfl h0
    rwa [mul_div_cancel_right₀ _ hn_pos.ne'] at hle
  have hP_roots : ∀ ρ ∈ (unreducedNumPoly n n n).roots, (n : ℝ) ≤ ‖ρ‖ := fun ρ hρ ↦ by
    by_contra hlt
    push Not at hlt
    have hlt' : ‖ρ‖ < (n : ℝ) * n / n := by rwa [mul_div_cancel_right₀ _ hn_pos.ne']
    exact hzf_P ρ hlt' ((Polynomial.mem_roots (unreducedNumPoly_ne_zero n n n)).mp hρ)
  have hbound := cumulant_bound_of_zeroFree
    (zero_mem_interior_integrableExpSet_matchingCostRV le_rfl le_rfl)
    (eval_zero_unreducedNumPoly n n n) (eval_zero_defaultDenPoly n n n)
    (eventually_mgf_matchingCostRV_eq_div le_rfl le_rfl) hn_pos hQ_roots hP_roots hp
  rwa [natDegree_unreducedNumPoly (le_min le_rfl le_rfl),
    natDegree_defaultDenPoly (le_min le_rfl le_rfl), choose_two_add_succ_choose_two,
    Nat.cast_pow] at hbound

/-- **Proposition 14 (`Moments1.tex`, line 6212)**: if `IsZeroFreeOnMainDisk n n n` holds for all
$n \ge 1$, then all cumulants of order $p \ge 3$ of $\tilde{C}_n$ converge to $0$ as $n \to \infty$
and `RescaledMatchingCLTConjecture` holds. -/
theorem clt_of_isZeroFreeOnMainDisk_diag
    (hzf : ∀ n : ℕ, 1 ≤ n → IsZeroFreeOnMainDisk n n n) :
    (∀ p : ℕ, 3 ≤ p →
      Tendsto (fun n : ℕ ↦ cumulant (rescaledMatchingCostRV n) p (edgeCostMeasure n n))
        atTop (𝓝 0)) ∧
      RescaledMatchingCLTConjecture := by
  rw [rescaledMatchingCLTConjecture_def]
  have hv_coe : ((Real.toNNReal asymptoticMatchingVariance : ℝ≥0) : ℝ) =
      asymptoticMatchingVariance :=
    Real.coe_toNNReal asymptoticMatchingVariance asymptoticMatchingVariance_pos.le
  have hκ2 : Tendsto (fun n : ℕ ↦ cumulant (rescaledMatchingCostRV n) 2 (edgeCostMeasure n n))
      atTop (𝓝 ((Real.toNNReal asymptoticMatchingVariance : ℝ≥0) : ℝ)) := by
    rw [hv_coe]
    exact tendsto_cumulant_two_rescaledMatchingCostRV
  have hinv_sqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
  have hκ5 : ∀ p : ℕ, 5 ≤ p →
      Tendsto (fun n : ℕ ↦ cumulant (rescaledMatchingCostRV n) p (edgeCostMeasure n n))
        atTop (𝓝 0) := by
    intro p hp5
    have hlim_ub : Tendsto
        (fun n : ℕ ↦ ((p - 1).factorial : ℝ) * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using hinv_sqrt.const_mul ((p - 1).factorial : ℝ)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_ub
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hs_pos : 0 < Real.sqrt (n : ℝ) := lt_of_lt_of_le zero_lt_one hs_ge1
    rw [Real.norm_eq_abs, cumulant_rescaledMatchingCostRV_of_two_le n (by omega), abs_mul,
      abs_of_pos (pow_pos hs_pos p)]
    have hb := abs_cumulant_matchingCostRV_diag_le_of_isZeroFreeOnMainDisk (p := p) hn (hzf n hn)
      (by omega)
    calc (Real.sqrt (n : ℝ)) ^ p *
          |cumulant (matchingCostRV n n n) p (edgeCostMeasure n n)|
        ≤ (Real.sqrt (n : ℝ)) ^ p * (((p - 1).factorial : ℝ) * (n : ℝ) ^ 2 / (n : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left hb (pow_nonneg hs_pos.le p)
      _ = ((p - 1).factorial : ℝ) * ((Real.sqrt (n : ℝ)) ^ (p - 4))⁻¹ := by
          have hpow_n : (n : ℝ) ^ p =
              (Real.sqrt (n : ℝ)) ^ p *
                ((Real.sqrt (n : ℝ)) ^ 4 * (Real.sqrt (n : ℝ)) ^ (p - 4)) := by
            calc (n : ℝ) ^ p
                = ((Real.sqrt (n : ℝ)) ^ 2) ^ p := by rw [Real.sq_sqrt hn_pos.le]
              _ = (Real.sqrt (n : ℝ)) ^ p * (Real.sqrt (n : ℝ)) ^ p := by
                  rw [← pow_mul, two_mul, pow_add]
              _ = (Real.sqrt (n : ℝ)) ^ p *
                    ((Real.sqrt (n : ℝ)) ^ 4 * (Real.sqrt (n : ℝ)) ^ (p - 4)) := by
                  congr 1
                  rw [← pow_add, Nat.add_sub_of_le (by omega : 4 ≤ p)]
          have hpow4 : (n : ℝ) ^ 2 = (Real.sqrt (n : ℝ)) ^ 4 := by
            calc (n : ℝ) ^ 2 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
              _ = (Real.sqrt (n : ℝ)) ^ 4 := by rw [← pow_mul]
          rw [hpow_n, hpow4]
          field_simp [hs_pos.ne']
      _ ≤ ((p - 1).factorial : ℝ) * (Real.sqrt (n : ℝ))⁻¹ := by
          refine mul_le_mul_of_nonneg_left (inv_anti₀ hs_pos ?_) (Nat.cast_nonneg _)
          simpa using pow_le_pow_right₀ hs_ge1 (by omega : 1 ≤ p - 4)
  exact janson_higher_cumulant_clt measurable_rescaledMatchingCostRV
    zero_mem_interior_integrableExpSet_rescaledMatchingCostRV
    tendsto_cumulant_one_rescaledMatchingCostRV hκ2 (m := 5) (by omega) hκ5

/-- **Proposition 14 (`Conjecture 11 → Conjecture 12`, `Moments1.tex`, line 6189)**:
`ZeroFreeDiskConjecture → RescaledMatchingCLTConjecture`. -/
theorem zeroFreeDiskConjecture_imp_rescaledMatchingCLTConjecture :
    ZeroFreeDiskConjecture → RescaledMatchingCLTConjecture := fun h ↦
  (clt_of_isZeroFreeOnMainDisk_diag fun n hn ↦
    zeroFreeDiskConjecture_def.mp h n n n hn le_rfl le_rfl).2

/-- Combined implication `PositiveCumulantsConjecture → RescaledMatchingCLTConjecture`
(`Conjecture 10 → Conjecture 12`). -/
theorem positiveCumulantsConjecture_imp_rescaledMatchingCLTConjecture :
    PositiveCumulantsConjecture → RescaledMatchingCLTConjecture :=
  zeroFreeDiskConjecture_imp_rescaledMatchingCLTConjecture ∘
    positiveCumulantsConjecture_imp_zeroFreeDiskConjecture

/-- **Proposition 16 (`\label{P:finitely}`, unconditional statement, `Moments1.tex`, line 6288)**:
for every fixed $k \in \mathbb{N}$, there are only finitely many pairs of integers $m, n \ge k$ for
which $F_{k,m,n}(z)$ has a complex zero in the closed disk $|z| \le mn / k$. -/
theorem finite_pairs_with_zero_in_closedDisk (k : ℕ) :
    {p : ℕ × ℕ | k ≤ p.1 ∧ k ≤ p.2 ∧
      ∃ z : ℂ, ‖z‖ ≤ (p.1 * p.2 : ℝ) / k ∧ (mgfRat k p.1 p.2).num.eval z = 0}.Finite :=
  finite_pairs_with_zero_in_closedDisk_of_symm (fun _ _ hkm hkn ↦ mgfRat_swap hkm hkn)

/-- Open-disk corollary of Proposition 16: for every fixed $k \in \mathbb{N}$, only finitely many
pairs $(m, n)$ with $m, n \ge k$ can violate `IsZeroFreeOnMainDisk k m n`. -/
theorem finite_counterexamples_isZeroFreeOnMainDisk (k : ℕ) :
    {p : ℕ × ℕ | 1 ≤ k ∧ k ≤ p.1 ∧ k ≤ p.2 ∧ ¬ IsZeroFreeOnMainDisk k p.1 p.2}.Finite := by
  refine (finite_pairs_with_zero_in_closedDisk k).subset fun ⟨m, n⟩ ⟨hk1, hkm, hkn, hnot⟩ ↦ ?_
  rw [isZeroFreeOnMainDisk_iff_num_eval_ne_zero hk1 hkm hkn] at hnot
  push Not at hnot
  obtain ⟨z, hz, hnum⟩ := hnot
  exact ⟨hkm, hkn, z, (by simpa [mul_comm] using hz.le : ‖z‖ ≤ (m * n : ℝ) / k), hnum⟩

/-- Unconditional joint concrete witness on $3 \times 3$ minimum perfect matching verifying
simultaneous satisfiability of the probabilistic model, exponential-moment domain, polynomial
degrees, exact cumulants, probability density law, and zero-free disk. -/
theorem concrete_three_by_three_joint_witness :
    IsProbabilityMeasure (edgeCostMeasure 3 3) ∧
      integrableExpSet (matchingCostRV 3 3 3) (edgeCostMeasure 3 3) = Set.Iio 3 ∧
      (unreducedNumPoly 3 3 3).natDegree = 3 ∧
      (defaultDenPoly 3 3 3).natDegree = 6 ∧
      (edgeCostMeasure 3 3).map (matchingCostRV 3 3 3) =
        volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (density333 x)) ∧
      (∫ ω, matchingCostRV 3 3 3 ω ∂edgeCostMeasure 3 3) = 49 / 36 ∧
      variance (matchingCostRV 3 3 3) (edgeCostMeasure 3 3) = 73 / 144 ∧
      cumulant (matchingCostRV 3 3 3) 3 (edgeCostMeasure 3 3) = 8185 / 23328 ∧
      IsZeroFreeOnMainDisk 3 3 3 := by
  refine ⟨inferInstance, ?_, ?_, ?_, map_matchingCostRV_three_eq_withDensity,
    integral_matchingCostRV_three_three_three, variance_matchingCostRV_three_three_three,
    cumulant_three_matchingCostRV_three_three_three,
    isZeroFreeOnMainDisk_of_le_three (by omega) le_rfl le_rfl le_rfl⟩
  · simpa using integrableExpSet_matchingCostRV_eq_Iio (k := 3) (m := 3) (n := 3)
      (by omega) le_rfl le_rfl
  · exact (natDegree_unreducedNumPoly (k := 3) (m := 3) (n := 3)
      (le_min le_rfl le_rfl)).trans (by decide)
  · exact (natDegree_defaultDenPoly (k := 3) (m := 3) (n := 3)
      (le_min le_rfl le_rfl)).trans (by decide)

end Papers.arxiv_2602_07563
