module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Elias, Qiyu Sun, Nader Motee,
   "From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case", arXiv:2610.04873
   (v1), https://arxiv.org/abs/2610.04873. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.Schur
public import Papers.arxiv_2610_04873.CarlemanRecursion
public import Papers.arxiv_2610_04873.Stability

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite-Section Convergence, Feedback Truncation, and Schur Operator Bounds

This module formalizes the remainder of Section 4 (`\label{sec:finitesection}`) and Appendix A.4
(`\label{app:proofThm3}`) of Philip J. Elias, Qiyu Sun, and Nader Motee, *From
Hamilton--Jacobi--Bellman to Riccati via Carleman: The Scalar Case* (`arXiv:2610.04873v1`,
`2026-10-04`), using only standard Lean axioms:

1. **Theorem 3 (`\ref{finitesection.thm}`)**: exponential convergence rate of the degree-`N`
   finite-section value gradient `U_N(x) = liftedUFin N (carlemanPiSol f g q r) x` to
   `hjbValueDeriv f g q r x` on `(-ρ, ρ)`, both in sharp `(|x| / ρ) ^ (N + 1)` form
   (`thm_finitesection_sharp`) and in the stated `(|x| / ρ) ^ N` form (`thm_finitesection`), plus
   the standing-assumptions existence corollary (`exists_thm_finitesection`).
2. **Feedback truncation and `root.tex:741` Case-1 erratum**: a concrete counterexample showing
   that the literal formula `-r⁻¹ g(x) U_N(x)` fails the stated error bound by a factor of `2` and
   does not converge to `u^*(x)` (`erratum_uNStar_literal_counterexample`), the repaired feedback
   bound for `-(2 * r)⁻¹ g(x) U_N(x)` (`uStarTrunc_repaired_bound`), and convergence of the
   Carleman truncated feedback `u_N(x) = liftedFeedbackFin N (carlemanPiSol f g q r) g r x` from
   `\eqref{eqn:V_N}` (`tendsto_liftedFeedbackFin`).
3. **Remark 2 (`root.tex:757–777`)**: boundedness and explicit Schur operator-norm bounds for the
   Toeplitz matrix `carlemanPi (carlemanPiSol f g q r)` on `ℓ^p` (`1 ≤ p ≤ ∞`) for `ρ > 1`
   (`remark2_schur_bounded`) and on the weighted spaces `ℓ^p_σ` for `0 < σ < ρ`
   (`remark2_weighted_schur_bounded`).
4. **Remark 1 synthesis**: connecting `carlemanPiSol` to `remark1_lyapunov_and_uniqueness`
   (`remark1_carlemanPiSol`).

## Main declarations

* `Papers.«arxiv-2610.04873».thm_finitesection_sharp`,
  `Papers.«arxiv-2610.04873».thm_finitesection`,
  `Papers.«arxiv-2610.04873».exists_thm_finitesection`: Theorem 3.
* `Papers.«arxiv-2610.04873».erratum_uNStar_literal_counterexample`,
  `Papers.«arxiv-2610.04873».uStarTrunc_repaired_bound`,
  `Papers.«arxiv-2610.04873».tendsto_uStarTrunc_repaired`,
  `Papers.«arxiv-2610.04873».tendsto_liftedFeedbackFin`: truncated feedback convergence and the
  `root.tex:741` factor-of-2 repair.
* `Papers.«arxiv-2610.04873».remark2_schur_bounded`,
  `Papers.«arxiv-2610.04873».remark2_weighted_schur_bounded`: Remark 2 Schur operator bounds.
* `Papers.«arxiv-2610.04873».remark1_carlemanPiSol`: Remark 1 synthesis for `carlemanPiSol`.

## Source correspondence

* `root.tex`, Section 4 (`\label{sec:finitesection}`,
  lines 718–788) and Appendix A.4 (`\label{app:proofThm3}`, lines 976–992):
  - Theorem `\ref{finitesection.thm}` (`\eqref{finitesection.thm.eq1}`):
    `thm_finitesection_sharp`, `thm_finitesection`, `exists_thm_finitesection`.
  - Truncated feedback (`root.tex:741` and `\eqref{eqn:V_N}` at `root.tex:785`):
    `erratum_uNStar_literal_counterexample`, `uStarTrunc_repaired_bound`,
    `tendsto_liftedFeedbackFin`.
  - Remark 2 (`root.tex:757–777`): `remark2_schur_bounded`, `remark2_weighted_schur_bounded`.
  - Remark 1 (`root.tex` Section 3): `remark1_carlemanPiSol`.

## Formalization notes

* `root.tex`, line 741 (`arXiv:2610.04873v1`): the text writes
  `u_N^*(x) := -\frac{1}{r} g(x) U_N(x)` and states that it inherits the bound of Theorem 3
  with an extra factor `|g(x)| / (2r)`. Because `U_N(x)` approximates `V_x(x)` and
  `u^*(x) = -\frac{1}{2r} g(x) V_x(x)` (`\eqref{eqn:uStar}`), the literal formula with `-1/r`
  instead of `-1/(2r)` converges to `2 u^*(x)` rather than `u^*(x)` and violates the stated
  error bound (`erratum_uNStar_literal_counterexample`). Using the factor `-1/(2r)` restores the
  exact bound (`uStarTrunc_repaired_bound`), and the Carleman truncated feedback
  `u_N(x) = -r⁻¹ Ψ_N(x)ᵀ Π_N g_N` (`\eqref{eqn:V_N}`) converges to `u^*(x)`
  (`tendsto_liftedFeedbackFin`).
-/

public section

open Filter SequenceSpace Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_04873

section Theorem3

private lemma enorm_lt_ofReal_of_mem_Ioo {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ∈ Set.Ioo (-ρ) ρ) :
    ‖x‖ₑ < ENNReal.ofReal ρ := by
  rw [Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 (abs_lt.2 hx)

/-- Sharp exponential tail bound: under the standing hypotheses at `0` and a Cauchy estimate
`|v_k| ≤ M ρ^{-k}` (`k ≥ 1`) on `(-ρ, ρ)`, the degree-`N` finite section `U_N(x)` satisfies
`|U_N(x) - V_x(x)| ≤ M (1 - |x| / ρ)⁻¹ (|x| / ρ)^{N + 1}` for all `N : ℕ` and `x ∈ (-ρ, ρ)`. -/
theorem thm_finitesection_sharp {f g q : ℝ → ℝ} {r ρ M : ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hr : 0 < r) (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hρ : 0 < ρ) (hp : HasFPowerSeriesOnBall (hjbValueDeriv f g q r) p 0 (ENNReal.ofReal ρ))
    (hvk : ∀ k ≥ 1, |hjbCoeff f g q r k| ≤ M * ρ ^ (-(k : ℤ)))
    {x : ℝ} (hx : x ∈ Set.Ioo (-ρ) ρ) (N : ℕ) :
    |liftedUFin N (carlemanPiSol f g q r) x - hjbValueDeriv f g q r x| ≤
      M * (1 - |x| / ρ)⁻¹ * (|x| / ρ) ^ (N + 1) := by
  have hx_abs : |x| < ρ := abs_lt.2 hx
  have hq0' : 0 ≤ |x| / ρ := div_nonneg (abs_nonneg x) hρ.le
  have hq1' : |x| / ρ < 1 := (div_lt_one hρ).2 hx_abs
  have hx_lt : ‖x‖ₑ < ENNReal.ofReal ρ := enorm_lt_ofReal_of_mem_Ioo hρ hx
  have hsum : HasSum (fun k : ℕ ↦ hjbCoeff f g q r k * x ^ k) (hjbValueDeriv f g q r x) := by
    simpa only [hjbCoeff_def] using hasFPowerSeriesOnBall_hasSum_taylorCoeff hp hx_lt
  have htail :
      HasSum (fun m : ℕ ↦ hjbCoeff f g q r (m + (N + 1)) * x ^ (m + (N + 1)))
        (hjbValueDeriv f g q r x - ∑ k ∈ Finset.range (N + 1), hjbCoeff f g q r k * x ^ k) :=
    (hasSum_nat_add_iff' (N + 1)).2 hsum
  have hpref :
      (∑ k ∈ Finset.range (N + 1), hjbCoeff f g q r k * x ^ k) =
        liftedUFin N (carlemanPiSol f g q r) x := by
    rw [Finset.sum_range_succ', hjbCoeff_zero r hf0, zero_mul, add_zero]
    exact (liftedUFin_carlemanPiSol_eq_taylor hr hf0 hq0 hq1 hq2 hg0 hf hg hq N x).symm
  rw [hpref] at htail
  have hterm_le : ∀ m : ℕ,
      ‖hjbCoeff f g q r (m + (N + 1)) * x ^ (m + (N + 1))‖ ≤
        (M * (|x| / ρ) ^ (N + 1)) * (|x| / ρ) ^ m := fun m ↦ by
    have hm1 : 1 ≤ m + (N + 1) := by omega
    have hcoeff := hvk (m + (N + 1)) hm1
    have hpow : ρ ^ (-((m + (N + 1) : ℕ) : ℤ)) * |x| ^ (m + (N + 1)) =
        (|x| / ρ) ^ (N + 1) * (|x| / ρ) ^ m := by
      rw [zpow_neg, zpow_natCast, mul_comm ((ρ ^ (m + (N + 1)))⁻¹), ← div_eq_mul_inv,
        ← div_pow, add_comm m (N + 1), pow_add]
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |hjbCoeff f g q r (m + (N + 1))| * |x| ^ (m + (N + 1))
          ≤ (M * ρ ^ (-((m + (N + 1) : ℕ) : ℤ))) * |x| ^ (m + (N + 1)) := by gcongr
      _ = (M * (|x| / ρ) ^ (N + 1)) * (|x| / ρ) ^ m := by
        rw [mul_assoc, hpow]; ring
  have hgeom : Summable fun m : ℕ ↦ (M * (|x| / ρ) ^ (N + 1)) * (|x| / ρ) ^ m :=
    (summable_geometric_of_lt_one hq0' hq1').mul_left _
  have hnorm_sum :
      Summable fun m : ℕ ↦ ‖hjbCoeff f g q r (m + (N + 1)) * x ^ (m + (N + 1))‖ :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [abs_sub_comm, ← Real.norm_eq_abs, ← htail.tsum_eq]
  calc
    ‖∑' m : ℕ, hjbCoeff f g q r (m + (N + 1)) * x ^ (m + (N + 1))‖
        ≤ ∑' m : ℕ, ‖hjbCoeff f g q r (m + (N + 1)) * x ^ (m + (N + 1))‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, (M * (|x| / ρ) ^ (N + 1)) * (|x| / ρ) ^ m :=
      hnorm_sum.tsum_le_tsum hterm_le hgeom
    _ = (M * (|x| / ρ) ^ (N + 1)) * (1 - |x| / ρ)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0' hq1']
    _ = M * (1 - |x| / ρ)⁻¹ * (|x| / ρ) ^ (N + 1) := by ring

/-- Finite-section convergence and tail bound: for every `x ∈ (-ρ, ρ)` and `N ≥ 1`,
`|U_N(x) - V_x(x)| ≤ M (1 - |x| / ρ)⁻¹ (|x| / ρ)^N`, and `U_N(x) → V_x(x)` as `N → ∞`. -/
theorem thm_finitesection {f g q : ℝ → ℝ} {r ρ M : ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hr : 0 < r) (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hρ : 0 < ρ) (hp : HasFPowerSeriesOnBall (hjbValueDeriv f g q r) p 0 (ENNReal.ofReal ρ))
    (hM : 0 ≤ M) (hvk : ∀ k ≥ 1, |hjbCoeff f g q r k| ≤ M * ρ ^ (-(k : ℤ))) :
    (∀ x ∈ Set.Ioo (-ρ) ρ, ∀ N : ℕ, 1 ≤ N →
      |liftedUFin N (carlemanPiSol f g q r) x - hjbValueDeriv f g q r x| ≤
        M * (1 - |x| / ρ)⁻¹ * (|x| / ρ) ^ N) ∧
      ∀ x ∈ Set.Ioo (-ρ) ρ,
        Tendsto (fun N ↦ liftedUFin N (carlemanPiSol f g q r) x) atTop
          (𝓝 (hjbValueDeriv f g q r x)) := by
  refine ⟨fun x hx N _ ↦ ?_, fun x hx ↦ ?_⟩
  · have hq0' : 0 ≤ |x| / ρ := div_nonneg (abs_nonneg x) hρ.le
    have hq1' : |x| / ρ < 1 := (div_lt_one hρ).2 (abs_lt.2 hx)
    have hinv_nn : 0 ≤ (1 - |x| / ρ)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hq1'.le)
    have hpow : (|x| / ρ) ^ (N + 1) ≤ (|x| / ρ) ^ N := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hq0' N) hq1'.le
    calc
      |liftedUFin N (carlemanPiSol f g q r) x - hjbValueDeriv f g q r x|
          ≤ M * (1 - |x| / ρ)⁻¹ * (|x| / ρ) ^ (N + 1) :=
        thm_finitesection_sharp hr hf0 hq0 hq1 hq2 hg0 hf hg hq hρ hp hvk hx N
      _ ≤ M * (1 - |x| / ρ)⁻¹ * (|x| / ρ) ^ N :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hM hinv_nn)
  · have hq0' : 0 ≤ |x| / ρ := div_nonneg (abs_nonneg x) hρ.le
    have hq1' : |x| / ρ < 1 := (div_lt_one hρ).2 (abs_lt.2 hx)
    have hlim_pow : Tendsto (fun N : ℕ ↦ (|x| / ρ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0' hq1'
    have hlim_bd :
        Tendsto (fun N : ℕ ↦ M * (1 - |x| / ρ)⁻¹ * (|x| / ρ) ^ (N + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (|x| / ρ) ^ (N + 1)) atTop (𝓝 0) :=
        hlim_pow.comp (tendsto_add_atTop_nat 1)
      simpa only [mul_zero] using h1.const_mul (M * (1 - |x| / ρ)⁻¹)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by
        rw [Real.norm_eq_abs]
        exact thm_finitesection_sharp hr hf0 hq0 hq1 hq2 hg0 hf hg hq hρ hp hvk hx N)
      hlim_bd

/-- Existential finite-section convergence bound under only the standing assumptions at the origin,
obtained via `exists_cauchy_bound_hjbCoeff`. -/
theorem exists_thm_finitesection {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ M : ℝ, 0 ≤ M ∧
      (∀ x ∈ Set.Ioo (-ρ) ρ, ∀ N : ℕ, 1 ≤ N →
        |liftedUFin N (carlemanPiSol f g q r) x - hjbValueDeriv f g q r x| ≤
          M * (1 - |x| / ρ)⁻¹ * (|x| / ρ) ^ N) ∧
      ∀ x ∈ Set.Ioo (-ρ) ρ,
        Tendsto (fun N ↦ liftedUFin N (carlemanPiSol f g q r) x) atTop
          (𝓝 (hjbValueDeriv f g q r x)) := by
  obtain ⟨ρ, hρ, p, hp, M, hM, hvk⟩ :=
    exists_cauchy_bound_hjbCoeff hr hf0 hq0 hq1 hq2 hg0 hf hg hq
  exact ⟨ρ, hρ, M, hM,
    thm_finitesection hr hf0 hq0 hq1 hq2 hg0 hf hg hq hρ hp hM (fun k _ ↦ hvk k)⟩

end Theorem3

section FeedbackAndErratum

/-- Counterexample to the literal truncated feedback formula with prefactor `-r⁻¹`: on
`(f(x) = x, g(x) = 1, q(x) = x^2, r = 1)` with `ρ = 2` and `M = 10` (satisfying all standing
assumptions, global nonnegativity of `q`, detectability, `g ≠ 0`, and the Cauchy bound on
`(-2, 2)`), evaluating at `x = 1 / 2 ∈ (-2, 2)` gives `U_N(1/2) = V_x(1/2) = 1 + √2` for all
`N ≥ 1`, yet `-r⁻¹ g(1/2) U_N(1/2)` violates both the sharp error bound (with `> 0`) and the
`M`-bound for all `N ≥ 2`, and fails to converge to `u^*(1/2)`. -/
theorem erratum_uNStar_literal_counterexample :
    let f : ℝ → ℝ := fun y ↦ y
    let g : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun y ↦ y ^ 2
    let r : ℝ := 1
    let ρ : ℝ := 2
    let M : ℝ := 10
    (0 < r ∧ f 0 = 0 ∧ q 0 = 0 ∧ deriv q 0 = 0 ∧
      0 < taylorCoeff q 2 ∧ taylorCoeff g 0 ≠ 0 ∧
      (∀ y, 0 ≤ q y) ∧ (∀ y, f y = 0 → q y = 0 → y = 0) ∧ (∀ y, g y ≠ 0) ∧
      AnalyticAt ℝ f 0 ∧ AnalyticAt ℝ g 0 ∧ AnalyticAt ℝ q 0 ∧
      0 < ρ ∧ 0 ≤ M ∧ (1 / 2 : ℝ) ∈ Set.Ioo (-ρ) ρ ∧
      (∃ p : FormalMultilinearSeries ℝ ℝ ℝ,
        HasFPowerSeriesOnBall (hjbValueDeriv f g q r) p 0 (ENNReal.ofReal ρ)) ∧
      (∀ k ≥ 1, |hjbCoeff f g q r k| ≤ M * ρ ^ (-(k : ℤ)))) ∧
      (∀ N ≥ 1,
        liftedUFin N (carlemanPiSol f g q r) (1 / 2) = hjbValueDeriv f g q r (1 / 2) ∧
        hjbValueDeriv f g q r (1 / 2) = 1 + Real.sqrt 2 ∧
        (|(-r⁻¹ * g (1 / 2) * liftedUFin N (carlemanPiSol f g q r) (1 / 2)) -
            hjbOptimalControl f g q r (1 / 2)| >
          (|g (1 / 2)| / (2 * r)) *
            |liftedUFin N (carlemanPiSol f g q r) (1 / 2) - hjbValueDeriv f g q r (1 / 2)|)) ∧
      (∀ N ≥ 2,
        |(-r⁻¹ * g (1 / 2) * liftedUFin N (carlemanPiSol f g q r) (1 / 2)) -
            hjbOptimalControl f g q r (1 / 2)| >
          (|g (1 / 2)| / (2 * r)) *
            (M * (1 - |(1 / 2 : ℝ)| / ρ)⁻¹ * (|(1 / 2 : ℝ)| / ρ) ^ N)) ∧
      ¬ Tendsto (fun N ↦ -r⁻¹ * g (1 / 2) * liftedUFin N (carlemanPiSol f g q r) (1 / 2))
        atTop (𝓝 (hjbOptimalControl f g q r (1 / 2))) := by
  let f : ℝ → ℝ := fun y ↦ y
  let g : ℝ → ℝ := fun _ ↦ 1
  let q : ℝ → ℝ := fun y ↦ y ^ 2
  let r : ℝ := 1
  let ρ : ℝ := 2
  let M : ℝ := 10
  have hr : 0 < r := one_pos
  have hf0 : f 0 = 0 := rfl
  have hq0 : q 0 = 0 := by norm_num [q]
  have hq1 : deriv q 0 = 0 := by
    simp [q]
  have hf_an : AnalyticAt ℝ f 0 := analyticAt_id
  have hg_an : AnalyticAt ℝ g 0 := analyticAt_const
  have hq_an : AnalyticAt ℝ q 0 := analyticAt_id.pow 2
  have hid_ts : TauCeti.taylorSeries (id : ℝ → ℝ) 0 = PowerSeries.X := by
    have hsub : (id : ℝ → ℝ) = fun z : ℝ ↦ z - 0 := by ext z; simp
    rw [hsub, TauCeti.taylorSeries_sub_const]
  have hf1 : taylorCoeff f 1 = 1 := by
    rw [taylorCoeff_one]
    exact (hasDerivAt_id (0 : ℝ)).deriv
  have hg0_val : taylorCoeff g 0 = 1 := by simp [g]
  have hg0 : taylorCoeff g 0 ≠ 0 := by rw [hg0_val]; exact one_ne_zero
  have hq_ts : TauCeti.taylorSeries q 0 = PowerSeries.X ^ 2 := by
    have hq_eq : q = (id : ℝ → ℝ) ^ 2 := rfl
    rw [hq_eq, TauCeti.taylorSeries_pow (analyticAt_id (𝕜 := ℝ)) 2, hid_ts]
  have hq2_val : taylorCoeff q 2 = 1 := by
    rw [taylorCoeff_def, hq_ts]
    simp [PowerSeries.coeff_X_pow]
  have hq2 : 0 < taylorCoeff q 2 := by rw [hq2_val]; exact one_pos
  have hΔ : hamDelta f g q r = 2 := by
    rw [hamDelta_def, hf1, hg0_val, hq2_val]
    norm_num [r]
  have hL : ∀ y : ℝ, carlemanL f g q r y = 2 := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [carlemanL_zero r hf0 hq0 hq1 hf_an hg_an hq_an, hΔ]
    · have hsq := sq_mul_carlemanL r hf0 hq0 hq1 hf_an.differentiableAt
        hg_an.differentiableAt hq_an.differentiableAt y
      have hmul : y ^ 2 * carlemanL f g q r y = y ^ 2 * 2 := by
        rw [hsq]
        dsimp [f, g, q, r]
        ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hy) hmul
  let c : ℝ := 2 * (1 + Real.sqrt 2)
  have hVx_eq : hjbValueDeriv f g q r = fun y ↦ c * y := by
    ext y
    rw [hjbValueDeriv_def, hL y]
    dsimp [f, g, r, c]
    ring
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun k : ℕ ↦ if k = 1 then c else 0)
  have hp : HasFPowerSeriesOnBall (hjbValueDeriv f g q r) p 0 (ENNReal.ofReal ρ) := by
    have hp_rad : ENNReal.ofReal ρ ≤ p.radius := by
      refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨r', hr'1, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
      have hsum : Summable fun k : ℕ ↦ ‖p k‖ * (r' : ℝ) ^ k := by
        refine summable_of_ne_finset_zero (s := {1}) fun k hk ↦ ?_
        have hk1 : k ≠ 1 := by simpa using hk
        simp [p, hk1]
      exact not_lt_of_ge (p.le_radius_of_summable_norm hsum) hr'1
    refine ⟨hp_rad, ENNReal.ofReal_pos.2 (by norm_num [ρ]), fun {y} _ ↦ ?_⟩
    rw [zero_add, hVx_eq]
    have hsingle : HasSum (fun k : ℕ ↦ if k = 1 then c * y else 0) (c * y) := by
      simpa using hasSum_ite_eq (1 : ℕ) (c * y)
    refine hsingle.congr_fun fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    split_ifs <;> simp [‹_›]
  have hcoeff : ∀ k : ℕ, hjbCoeff f g q r k = if k = 1 then c else 0 := fun k ↦ by
    rw [hjbCoeff_def, taylorCoeff_eq_of_hasFPowerSeriesAt hp.hasFPowerSeriesAt k]
    simp [p, FormalMultilinearSeries.coeff_ofScalars]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_le : c ≤ 5 := by dsimp [c]; linarith
  have hvk : ∀ k ≥ 1, |hjbCoeff f g q r k| ≤ M * ρ ^ (-(k : ℤ)) := fun k hk ↦ by
    rw [hcoeff k]
    rcases eq_or_ne k 1 with rfl | hk1
    · simp only [↓reduceIte, abs_of_pos hc_pos]
      norm_num [M, ρ]
      exact hc_le
    · simp only [hk1, ↓reduceIte, abs_zero]
      positivity
  have hUN : ∀ N ≥ 1, liftedUFin N (carlemanPiSol f g q r) (1 / 2) = 1 + Real.sqrt 2 :=
      fun N hN ↦ by
    rw [liftedUFin_carlemanPiSol_eq_taylor hr hf0 hq0 hq1 hq2 hg0 hf_an hg_an hq_an N (1 / 2)]
    rw [Finset.sum_eq_single 0]
    · rw [hcoeff 1]
      dsimp [c]
      norm_num
      ring
    · intro k _ hk0
      rw [hcoeff (k + 1), ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_mul]
    · intro h0; exact (h0 (Finset.mem_range.2 hN)).elim
  have hVx_half : hjbValueDeriv f g q r (1 / 2) = 1 + Real.sqrt 2 := by
    rw [hVx_eq]
    dsimp [c]
    ring
  have huStar_half : hjbOptimalControl f g q r (1 / 2) = -(1 + Real.sqrt 2) / 2 := by
    rw [hjbOptimalControl_def, hL (1 / 2)]
    dsimp [f, g]
    ring
  have hgap :
      |(-r⁻¹ * g (1 / 2) * (1 + Real.sqrt 2)) - hjbOptimalControl f g q r (1 / 2)| =
        (1 + Real.sqrt 2) / 2 := by
    rw [huStar_half]
    dsimp [g, r]
    have heq :
        -(1 : ℝ)⁻¹ * 1 * (1 + Real.sqrt 2) - -(1 + Real.sqrt 2) / 2 =
          -((1 + Real.sqrt 2) / 2) := by ring
    rw [heq, abs_neg, abs_of_pos (by linarith)]
  refine ⟨⟨hr, hf0, hq0, hq1, hq2, hg0, fun y ↦ by dsimp [q]; positivity,
    fun y hy _ ↦ hy, fun _ ↦ one_ne_zero, hf_an, hg_an, hq_an,
    by norm_num [ρ], by norm_num [M], by constructor <;> norm_num [ρ], ⟨p, hp⟩, hvk⟩,
    fun N hN ↦ ?_, fun N hN ↦ ?_, ?_⟩
  · refine ⟨(hUN N hN).trans hVx_half.symm, hVx_half, ?_⟩
    rw [hUN N hN, hVx_half, hgap, sub_self, abs_zero, mul_zero]
    linarith
  · rw [hUN N (by omega), hgap]
    have hrhs : (|g (1 / 2)| / (2 * r)) *
        (M * (1 - |(1 / 2 : ℝ)| / ρ)⁻¹ * (|(1 / 2 : ℝ)| / ρ) ^ N) =
        (20 / 3 : ℝ) * (1 / 4 : ℝ) ^ N := by
      dsimp [g, r, M, ρ]
      norm_num
      ring
    have hpow : (1 / 4 : ℝ) ^ N ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    have hle512 : (20 / 3 : ℝ) * (1 / 4 : ℝ) ^ N ≤ 5 / 12 := by
      calc
        (20 / 3 : ℝ) * (1 / 4 : ℝ) ^ N ≤ (20 / 3 : ℝ) * (1 / 4 : ℝ) ^ 2 := by gcongr
        _ = 5 / 12 := by norm_num
    rw [hrhs]
    linarith
  · intro hlim
    have hev : (fun N ↦ -r⁻¹ * g (1 / 2) * liftedUFin N (carlemanPiSol f g q r) (1 / 2)) =ᶠ[atTop]
        fun _ ↦ -(1 + Real.sqrt 2) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hUN N hN]
      dsimp [g, r]
      ring
    have hlim' : Tendsto (fun N ↦ -r⁻¹ * g (1 / 2) * liftedUFin N (carlemanPiSol f g q r) (1 / 2))
        atTop (𝓝 (-(1 + Real.sqrt 2))) := tendsto_const_nhds.congr' hev.symm
    have heq := tendsto_nhds_unique hlim hlim'
    rw [huStar_half] at heq
    linarith

/-- Repaired truncated feedback error bound: using the HJB multiplier `-(2 * r)⁻¹ g(x)` rather
than `-r⁻¹ g(x)`, the truncated feedback `-(2 * r)⁻¹ g(x) U_N(x)` satisfies the `|g(x)| / (2r)`
error bound on `(-ρ, ρ)` for `N ≥ 1`. -/
theorem uStarTrunc_repaired_bound {f g q : ℝ → ℝ} {r ρ M : ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hr : 0 < r) (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hρ : 0 < ρ) (hp : HasFPowerSeriesOnBall (hjbValueDeriv f g q r) p 0 (ENNReal.ofReal ρ))
    (hM : 0 ≤ M) (hvk : ∀ k ≥ 1, |hjbCoeff f g q r k| ≤ M * ρ ^ (-(k : ℤ)))
    {x : ℝ} (hx : x ∈ Set.Ioo (-ρ) ρ) (hgx : g x ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    |-(2 * r)⁻¹ * g x * liftedUFin N (carlemanPiSol f g q r) x -
        hjbOptimalControl f g q r x| ≤
      (|g x| / (2 * r)) * (M * (1 - |x| / ρ)⁻¹ * (|x| / ρ) ^ N) := by
  have hopt : hjbOptimalControl f g q r x =
      -(2 * r)⁻¹ * g x * hjbValueDeriv f g q r x := by
    rw [← hjbFeedbackFromDeriv_hjbValueDeriv hr.ne' hgx, hjbFeedbackFromDeriv_def]
  have hdiff :
      -(2 * r)⁻¹ * g x * liftedUFin N (carlemanPiSol f g q r) x - hjbOptimalControl f g q r x =
        -(2 * r)⁻¹ * g x *
          (liftedUFin N (carlemanPiSol f g q r) x - hjbValueDeriv f g q r x) := by
    rw [hopt]
    ring
  have hfac : |-(2 * r)⁻¹ * g x| = |g x| / (2 * r) := by
    rw [abs_mul, abs_neg, abs_inv, abs_of_pos (by linarith), div_eq_mul_inv, mul_comm]
  rw [hdiff, abs_mul, hfac]
  have hthm := (thm_finitesection hr hf0 hq0 hq1 hq2 hg0 hf hg hq hρ hp hM hvk).1 x hx N hN
  exact mul_le_mul_of_nonneg_left hthm (by positivity)

/-- Convergence of the repaired truncated feedback `-(2 * r)⁻¹ g(x) U_N(x)` to
`hjbOptimalControl f g q r x` as `N → ∞` on `(-ρ, ρ)`. -/
theorem tendsto_uStarTrunc_repaired {f g q : ℝ → ℝ} {r ρ M : ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hr : 0 < r) (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hρ : 0 < ρ) (hp : HasFPowerSeriesOnBall (hjbValueDeriv f g q r) p 0 (ENNReal.ofReal ρ))
    (hM : 0 ≤ M) (hvk : ∀ k ≥ 1, |hjbCoeff f g q r k| ≤ M * ρ ^ (-(k : ℤ)))
    {x : ℝ} (hx : x ∈ Set.Ioo (-ρ) ρ) (hgx : g x ≠ 0) :
    Tendsto (fun N ↦ -(2 * r)⁻¹ * g x * liftedUFin N (carlemanPiSol f g q r) x)
      atTop (𝓝 (hjbOptimalControl f g q r x)) := by
  have hlim := (thm_finitesection hr hf0 hq0 hq1 hq2 hg0 hf hg hq hρ hp hM hvk).2 x hx
  have hopt : hjbOptimalControl f g q r x =
      -(2 * r)⁻¹ * g x * hjbValueDeriv f g q r x := by
    rw [← hjbFeedbackFromDeriv_hjbValueDeriv hr.ne' hgx, hjbFeedbackFromDeriv_def]
  rw [hopt]
  exact hlim.const_mul (-(2 * r)⁻¹ * g x)

/-- Convergence of the truncated Carleman feedback `liftedFeedbackFin`: when `g` has a convergent
power series on `Metric.eball 0 (ENNReal.ofReal ρg)` (`0 < ρg`) and `V_x` on
`Metric.eball 0 (ENNReal.ofReal ρ)` (`0 < ρ`), for every `x ∈ (-min ρ ρg, min ρ ρg)` with
`g x ≠ 0`, `liftedFeedbackFin N (carlemanPiSol f g q r) g r x → hjbOptimalControl f g q r x`
as `N → ∞`. -/
theorem tendsto_liftedFeedbackFin {f g q : ℝ → ℝ} {r ρ ρg : ℝ}
    {p pg : FormalMultilinearSeries ℝ ℝ ℝ}
    (hr : 0 < r) (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hq : AnalyticAt ℝ q 0)
    (hρ : 0 < ρ) (hp : HasFPowerSeriesOnBall (hjbValueDeriv f g q r) p 0 (ENNReal.ofReal ρ))
    (hρg : 0 < ρg) (hpg : HasFPowerSeriesOnBall g pg 0 (ENNReal.ofReal ρg))
    {x : ℝ} (hx : x ∈ Set.Ioo (-min ρ ρg) (min ρ ρg)) (hgx : g x ≠ 0) :
    Tendsto (fun N ↦ liftedFeedbackFin N (carlemanPiSol f g q r) g r x) atTop
      (𝓝 (hjbOptimalControl f g q r x)) := by
  have hg : AnalyticAt ℝ g 0 := hpg.analyticAt
  have hx_abs : |x| < min ρ ρg := abs_lt.2 hx
  have hx_ρ : x ∈ Set.Ioo (-ρ) ρ := abs_lt.1 (hx_abs.trans_le (min_le_left ρ ρg))
  have hx_ρg : x ∈ Set.Ioo (-ρg) ρg := abs_lt.1 (hx_abs.trans_le (min_le_right ρ ρg))
  have hx_lt_ρ : ‖x‖ₑ < ENNReal.ofReal ρ := enorm_lt_ofReal_of_mem_Ioo hρ hx_ρ
  have hx_lt_ρg : ‖x‖ₑ < ENNReal.ofReal ρg := enorm_lt_ofReal_of_mem_Ioo hρg hx_ρg
  have hcoeff := (thm_HJBcoefficient hr hf0 hq0 hq1 hq2 hg0 hf hg hq).2.2.2.2.2
  have hV_norm : Summable fun k : ℕ ↦ ‖hjbCoeff f g q r k * x ^ k‖ := by
    simpa only [hjbCoeff_def] using summable_norm_taylorCoeff hp hx_lt_ρ
  have hV_hasSum : HasSum (fun k : ℕ ↦ hjbCoeff f g q r k * x ^ k) (hjbValueDeriv f g q r x) := by
    simpa only [hjbCoeff_def] using hasFPowerSeriesOnBall_hasSum_taylorCoeff hp hx_lt_ρ
  have hπ_norm : Summable fun k : ℕ ↦ ‖carlemanPiSol f g q r k * x ^ k‖ := by
    rcases eq_or_ne x 0 with rfl | hx0
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by simpa using hk
      simp [hk0]
    · have hV_tail : Summable fun k : ℕ ↦ ‖hjbCoeff f g q r (k + 1) * x ^ (k + 1)‖ :=
        (summable_nat_add_iff 1).2 hV_norm
      have hscale :
          (fun k : ℕ ↦ ‖carlemanPiSol f g q r k * x ^ k‖) =
            fun k ↦ (2 * |x|)⁻¹ * ‖hjbCoeff f g q r (k + 1) * x ^ (k + 1)‖ := by
        ext k
        rw [← hcoeff k, pow_succ', Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2x : 2 * |x| ≠ 0 := mul_ne_zero two_ne_zero (abs_ne_zero.2 hx0)
        field_simp [h2x]
      rw [hscale]
      exact hV_tail.mul_left _
  have hg_norm : Summable fun j : ℕ ↦ ‖carlemanG g j * x ^ j‖ := by
    simpa only [carlemanG_def] using summable_norm_taylorCoeff hpg hx_lt_ρg
  have hg_tsum : (∑' j : ℕ, carlemanG g j * x ^ j) = g x := by
    simpa only [carlemanG_def] using
      (hasFPowerSeriesOnBall_hasSum_taylorCoeff hpg hx_lt_ρg).tsum_eq
  have hπ_tsum : x * (∑' k : ℕ, carlemanPiSol f g q r k * x ^ k) =
      hjbValueDeriv f g q r x / 2 := by
    have hV_tail :
        HasSum (fun k : ℕ ↦ hjbCoeff f g q r (k + 1) * x ^ (k + 1))
          (hjbValueDeriv f g q r x) := by
      have ht := (hasSum_nat_add_iff' 1).2 hV_hasSum
      simpa only [Finset.sum_range_one, hjbCoeff_zero r hf0, zero_mul, sub_zero] using ht
    have hmul : HasSum (fun k : ℕ ↦ hjbCoeff f g q r (k + 1) * x ^ (k + 1))
        (2 * (x * ∑' k : ℕ, carlemanPiSol f g q r k * x ^ k)) := by
      have h1 := hπ_norm.of_norm.hasSum.mul_left (2 * x)
      rw [mul_assoc] at h1
      refine h1.congr_fun fun k ↦ ?_
      rw [← hcoeff k, pow_succ']
      ring
    have heq := hmul.unique hV_tail
    linarith
  have hprod := hasSum_carlemanPi_mul_eval (carlemanPiSol f g q r) (carlemanG g) hπ_norm hg_norm
  rw [hπ_tsum, hg_tsum] at hprod
  have hsum_tendsto :
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N,
          liftedControlVec (carlemanPiSol f g q r) g i * x ^ (i + 1))
        atTop (𝓝 ((hjbValueDeriv f g q r x / 2) * g x)) := by
    simpa only [liftedControlVec_def] using hprod.tendsto_sum_nat
  have hlim_eq :
      -r⁻¹ * ((hjbValueDeriv f g q r x / 2) * g x) = hjbOptimalControl f g q r x := by
    rw [← hjbFeedbackFromDeriv_hjbValueDeriv hr.ne' hgx, hjbFeedbackFromDeriv_def]
    ring
  have hfb :
      (fun N ↦ liftedFeedbackFin N (carlemanPiSol f g q r) g r x) =
        fun N ↦ -r⁻¹ * ∑ i ∈ Finset.range N,
          liftedControlVec (carlemanPiSol f g q r) g i * x ^ (i + 1) := by
    ext N
    exact liftedFeedbackFin_eq_sum N (carlemanPiSol f g q r) g r x
  rw [hfb, ← hlim_eq]
  exact hsum_tendsto.const_mul (-r⁻¹)

end FeedbackAndErratum

section Remark2

private lemma carlemanPiSol_norm_le_of_cauchy {f g q : ℝ → ℝ} {r ρ M : ℝ}
    (hr : 0 < r) (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hvk : ∀ k ≥ 1, |hjbCoeff f g q r k| ≤ M * ρ ^ (-(k : ℤ))) (k : ℕ) :
    ‖carlemanPiSol f g q r k‖ ≤ (M / 2) * ρ ^ (-(k + 1 : ℤ)) := by
  have hcoeff := (thm_HJBcoefficient hr hf0 hq0 hq1 hq2 hg0 hf hg hq).2.2.2.2.2 k
  have hk := hvk (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  rw [Real.norm_eq_abs]
  have hpi : |carlemanPiSol f g q r k| = |hjbCoeff f g q r (k + 1)| / 2 := by
    rw [← hcoeff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hpi]
  calc
    |hjbCoeff f g q r (k + 1)| / 2 ≤ (M * ρ ^ (-((k + 1 : ℕ) : ℤ))) / 2 := by gcongr
    _ = (M / 2) * ρ ^ (-(k + 1 : ℤ)) := by push_cast; ring

/-- Unweighted `ℓ^p` Schur boundedness: when the Cauchy radius exceeds `1` (`1 < ρ`), the
lower-triangular Toeplitz solution `Π = carlemanPi (carlemanPiSol f g q r)` is Schur-bounded with
Schur norm `∑' m, ‖π_m‖ₑ`, real Schur norm `∑' m, |π_m| ≤ M / (2 * (ρ - 1))`, and defines a
bounded operator on `ℓ^p(ℕ, ℝ)` of norm at most `M / (2 * (ρ - 1))` for every `1 ≤ p ≤ ∞`. -/
theorem remark2_schur_bounded {f g q : ℝ → ℝ} {r ρ M : ℝ}
    (hr : 0 < r) (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hρ : 1 < ρ) (hvk : ∀ k ≥ 1, |hjbCoeff f g q r k| ≤ M * ρ ^ (-(k : ℤ))) :
    IsSchurBounded (carlemanPi (carlemanPiSol f g q r)) ∧
      schurNorm (carlemanPi (carlemanPiSol f g q r)) =
        ∑' m : ℕ, ‖carlemanPiSol f g q r m‖ₑ ∧
      realSchurNorm (carlemanPi (carlemanPiSol f g q r)) =
        ∑' m : ℕ, |carlemanPiSol f g q r m| ∧
      realSchurNorm (carlemanPi (carlemanPiSol f g q r)) ≤ M / (2 * (ρ - 1)) ∧
      ∃ hsum : Summable (fun m ↦ ‖carlemanPiSol f g q r m‖),
        ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
          ‖toeplitzSchurCLM (carlemanPiSol f g q r) hsum p‖ ≤ M / (2 * (ρ - 1)) := by
  have ha : ∀ k, ‖carlemanPiSol f g q r k‖ ≤ (M / 2) * ρ ^ (-(k + 1 : ℤ)) :=
    carlemanPiSol_norm_le_of_cauchy hr hf0 hq0 hq1 hq2 hg0 hf hg hq hvk
  have hgeom := summable_geom_mul_of_norm_le (by norm_num : (0 : ℝ) ≤ 1) hρ ha
  have hsum : Summable fun m : ℕ ↦ ‖carlemanPiSol f g q r m‖ := by
    simpa only [one_pow, one_mul] using hgeom.1
  have htsum_le : (∑' m : ℕ, ‖carlemanPiSol f g q r m‖) ≤ M / (2 * (ρ - 1)) := by
    simpa only [one_pow, one_mul] using hgeom.2
  have hschur : IsSchurBounded (carlemanPi (carlemanPiSol f g q r)) := by
    rw [carlemanPi_def, isSchurBounded_lowerTriangularToeplitz_iff]
    exact hsum
  have hnorm_eq :
      schurNorm (carlemanPi (carlemanPiSol f g q r)) = ∑' m : ℕ, ‖carlemanPiSol f g q r m‖ₑ := by
    rw [carlemanPi_def, schurNorm_lowerTriangularToeplitz_eq_tsum]
  have hreal_eq :
      realSchurNorm (carlemanPi (carlemanPiSol f g q r)) =
        ∑' m : ℕ, |carlemanPiSol f g q r m| := by
    rw [carlemanPi_def, realSchurNorm_lowerTriangularToeplitz hsum]
    simp only [Real.norm_eq_abs]
  have hreal_le : realSchurNorm (carlemanPi (carlemanPiSol f g q r)) ≤ M / (2 * (ρ - 1)) := by
    rw [carlemanPi_def, realSchurNorm_lowerTriangularToeplitz hsum]
    exact htsum_le
  refine ⟨hschur, hnorm_eq, hreal_eq, hreal_le, hsum, fun p _ ↦ ?_⟩
  exact (norm_toeplitzSchurCLM_le (carlemanPiSol f g q r) hsum p).trans htsum_le

/-- Weighted `ℓ^p_σ` Schur boundedness: for any Cauchy radius `ρ > 0` and any geometric weight
`0 < σ < ρ`, the lower-triangular Toeplitz solution `carlemanPiSol f g q r` defines a bounded
linear operator `weightedToeplitzSchurCLM` on the weighted Banach sequence space `ℓ^p_σ`
(`1 ≤ p ≤ ∞`) with operator norm at most `M / (2 * (ρ - σ))`. -/
theorem remark2_weighted_schur_bounded {f g q : ℝ → ℝ} {r ρ M σ : ℝ}
    (hr : 0 < r) (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0)
    (hσ : 0 < σ) (hσρ : σ < ρ)
    (hvk : ∀ k ≥ 1, |hjbCoeff f g q r k| ≤ M * ρ ^ (-(k : ℤ))) :
    ∃ hsum : Summable (fun k ↦ σ ^ k * ‖carlemanPiSol f g q r k‖),
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        ‖weightedToeplitzSchurCLM (𝕜 := ℝ) hσ (carlemanPiSol f g q r) hsum p‖ ≤
          M / (2 * (ρ - σ)) := by
  have ha : ∀ k, ‖carlemanPiSol f g q r k‖ ≤ (M / 2) * ρ ^ (-(k + 1 : ℤ)) :=
    carlemanPiSol_norm_le_of_cauchy hr hf0 hq0 hq1 hq2 hg0 hf hg hq hvk
  refine ⟨(summable_geom_mul_of_norm_le hσ.le hσρ ha).1, fun p _ ↦ ?_⟩
  exact norm_weightedToeplitzSchurCLM_le_of_norm_le hσ hσρ ha p

end Remark2

section Remark1

private lemma eventually_nonneg_q_nhds_local {q : ℝ → ℝ}
    (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) (hq2 : 0 < taylorCoeff q 2) (hq_an : AnalyticAt ℝ q 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ q s := by
  let q₂ : ℝ → ℝ := dslope (dslope q 0) 0
  have hq₂_an : AnalyticAt ℝ q₂ 0 := (hq_an.dslope 0).dslope 0
  have hq₂_0 : q₂ 0 = taylorCoeff q 2 := by
    change dslope (dslope q 0) 0 0 = taylorCoeff q 2
    rw [← taylorCoeff_zero (dslope (dslope q 0) 0), taylorCoeff_dslope, taylorCoeff_dslope]
  have hq₂_pos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < q₂ s :=
    hq₂_an.continuousAt.eventually (by rw [hq₂_0]; exact Ioi_mem_nhds hq2)
  filter_upwards [hq₂_pos] with s hs
  have h1 : s * dslope q 0 s = q s := by
    simpa [sub_zero, hq0, smul_eq_mul] using sub_smul_dslope q 0 s
  have h2 : s * q₂ s = dslope q 0 s := by
    simpa [q₂, sub_zero, dslope_same, hq1, smul_eq_mul] using sub_smul_dslope (dslope q 0) 0 s
  have hsq : q s = s ^ 2 * q₂ s := by rw [← h1, ← h2]; ring
  rw [hsq]
  exact mul_nonneg (sq_nonneg s) hs.le

/-- Local uniqueness and closed-loop Lyapunov dissipation for `carlemanPiSol`: under the standing
hypotheses at `0`, the recursive Toeplitz solution `π = carlemanPiSol f g q r` satisfies
`π 0 > 0`, `liftedU π` agrees with `hjbValueDeriv f g q r` on a neighborhood of `0`, and on a
symmetric open interval `(-ρ, ρ)` it satisfies the closed-loop Lyapunov dissipation identity
`U(x)(f(x) + g(x) u^*(x)) = -(q(x) + r u^*(x)^2) ≤ 0`. -/
theorem remark1_carlemanPiSol {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    0 < carlemanPiSol f g q r 0 ∧
      (liftedU (carlemanPiSol f g q r) =ᶠ[𝓝 0] hjbValueDeriv f g q r) ∧
      ∃ ρ : ℝ, 0 < ρ ∧
        ∀ x ∈ Set.Ioo (-ρ) ρ,
          let uStar :=
            -(r⁻¹ * ∑' i : ℕ, liftedControlVec (carlemanPiSol f g q r) g i * x ^ (i + 1))
          liftedU (carlemanPiSol f g q r) x * (f x + g x * uStar) = -(q x + r * uStar ^ 2) ∧
            liftedU (carlemanPiSol f g q r) x * (f x + g x * uStar) ≤ 0 := by
  have hthm2 := thm_HJBcoefficient hr hf0 hq0 hq1 hq2 hg0 hf hg hq
  have hπ0 : 0 < carlemanPiSol f g q r 0 := hthm2.2.1
  have hsol : liftedRiccatiQuadEq f g q r (carlemanPiSol f g q r) := hthm2.2.2.1
  obtain ⟨ρ₁, hρ₁, _, _, M, hM, hvk⟩ :=
    exists_cauchy_bound_hjbCoeff hr hf0 hq0 hq1 hq2 hg0 hf hg hq
  obtain ⟨pf, Rf, hpf⟩ := hf
  obtain ⟨pg, Rg, hpg⟩ := hg
  obtain ⟨pq, Rq, hpq⟩ := hq
  obtain ⟨δ, hδ, hq_ball⟩ := Metric.mem_nhds_iff.1
    (eventually_nonneg_q_nhds_local hq0 hq1 hq2 ⟨pq, Rq, hpq⟩)
  let Rmin : ℝ≥0∞ := min (ENNReal.ofReal ρ₁) (min Rf (min Rg (min Rq (ENNReal.ofReal δ))))
  have hRmin_pos : 0 < Rmin := by
    simp only [Rmin, lt_min_iff, ENNReal.ofReal_pos]
    exact ⟨hρ₁, hpf.r_pos, hpg.r_pos, hpq.r_pos, hδ⟩
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hRmin_pos
  let ρ : ℝ := r₀
  have hρ_pos : 0 < ρ := NNReal.coe_pos.2 (ENNReal.ofReal_pos.1 (by
    simpa [ENNReal.ofReal_coe_nnreal] using hr₀_pos))
  have hr₀_le : ENNReal.ofReal ρ ≤ Rmin := by
    rw [ENNReal.ofReal_coe_nnreal]
    exact hr₀_lt.le
  have hρ_le_ρ₁ : ρ ≤ ρ₁ := (ENNReal.ofReal_le_ofReal_iff hρ₁.le).1
    (hr₀_le.trans (min_le_left _ _))
  have hRf : ENNReal.ofReal ρ ≤ Rf :=
    hr₀_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRg : ENNReal.ofReal ρ ≤ Rg :=
    hr₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRq : ENNReal.ofReal ρ ≤ Rq :=
    hr₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_le_δ : ρ ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ.le).1
    (hr₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  have hq_nn_ball : ∀ x ∈ Set.Ioo (-ρ) ρ, 0 ≤ q x := fun x hx ↦
    hq_ball (by
      simpa [Metric.mem_ball, Real.dist_eq] using (abs_lt.2 hx).trans_le hρ_le_δ)
  have hbd_ρ₁ : ∀ k : ℕ, |carlemanPiSol f g q r k| ≤ (M / 2) * ρ₁ ^ (-(k + 1 : ℤ)) := fun k ↦ by
    simpa [Real.norm_eq_abs] using carlemanPiSol_norm_le_of_cauchy hr hf0 hq0 hq1 hq2 hg0
      ⟨pf, Rf, hpf⟩ ⟨pg, Rg, hpg⟩ ⟨pq, Rq, hpq⟩ (fun m _ ↦ hvk m) k
  have hbd : ∀ k : ℕ, |carlemanPiSol f g q r k| ≤ (M / 2) * ρ ^ (-(k + 1 : ℤ)) := fun k ↦ by
    have hpow : ρ₁ ^ (-(k + 1 : ℤ)) ≤ ρ ^ (-(k + 1 : ℤ)) := by
      have hcast : -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 hρ₁.le) (inv_anti₀ hρ_pos hρ_le_ρ₁) (k + 1)
    exact (hbd_ρ₁ k).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hrem := remark1_lyapunov_and_uniqueness hr hf0 hq0 hq1 hq2 hg0 hπ0 hρ_pos
    hRf hRg hRq hpf hpg hpq hq_nn_ball hbd hsol
  exact ⟨hπ0, hrem.1, ρ, hρ_pos, hrem.2⟩

end Remark1

end Papers.arxiv_2610_04873
