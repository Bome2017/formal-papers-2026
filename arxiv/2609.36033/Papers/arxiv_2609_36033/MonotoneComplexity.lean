module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Nicolas Loizou, "Dual-Anchor
   Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding", arXiv:2609.36033,
   https://arxiv.org/abs/2609.36033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_36033.OuterTheorem
public import Papers.arxiv_2609_36033.ResolventApprox

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Complexity Analysis and Huber Saddle Experiment for Monotone Root-Finding

This module establishes the analytic allocation inequalities, the near-optimal oracle complexity
corollary (`cor_weighted`, `cor_weighted_norm`, `cor_weighted_complexity_isBigO`) for stochastic
monotone root-finding via `sDualOHM` and `approxResolvent`, and the Experiment 2 Huber saddle-point
minimax problem with Gaussian noise oracle from Yoon and Loizou, *Dual-Anchor Acceleration Is
Near-Optimal for Stochastic Monotone Root-Finding* (`arXiv:2609.36033`).

## Main declarations

- `Papers.arxiv_2609_36033.exp_one_eighth_lt`, `Papers.arxiv_2609_36033.log_32_mul_cube_le`,
  `Papers.arxiv_2609_36033.div_log_add_one_le`, `Papers.arxiv_2609_36033.sum_inv_sqrt_le`,
  `Papers.arxiv_2609_36033.sum_inv_mul_sqrt_log_le`: elementary analytic bounds
  (`eq:app-sqrtlog-sum`).
- `Papers.arxiv_2609_36033.totalOracleCalls_le`,
  `Papers.arxiv_2609_36033.monotoneBatchSchedule_variance_le`,
  `Papers.arxiv_2609_36033.sum_monotoneBatchSchedule_div_log_le`: general allocation cost and
  scheduled batch variance/complexity bounds (`eq:app-general-allocation-cost`,
  `eq:app-allocation-variance`).
- `Papers.arxiv_2609_36033.cor_weighted`, `Papers.arxiv_2609_36033.cor_weighted_norm`,
  `Papers.arxiv_2609_36033.cor_weighted_complexity_isBigO`: near-optimal oracle complexity bounds
  for monotone Lipschitz root-finding (`cor:weighted`, `eq:streaming-complexity`).
- `Papers.arxiv_2609_36033.huberClip`, `Papers.arxiv_2609_36033.huberSaddle`,
  `Papers.arxiv_2609_36033.huberSaddle_zero`,
  `Papers.arxiv_2609_36033.huberSaddle_isMonotoneOperator`,
  `Papers.arxiv_2609_36033.huberSaddle_lipschitzWith_one`,
  `Papers.arxiv_2609_36033.huberSaddle_not_isCocoercive`,
  `Papers.arxiv_2609_36033.huberOracleMeasure`,
  `Papers.arxiv_2609_36033.huberOracle_isStochasticOracle`,
  `Papers.arxiv_2609_36033.huberOracle_isSamplewiseMonotoneLipschitz`,
  `Papers.arxiv_2609_36033.huberOracle_iIndepFun`,
  `Papers.arxiv_2609_36033.exp2_huberSaddle_properties`,
  `Papers.arxiv_2609_36033.exp2_cor_weighted`: Experiment 2 Huber minimax operator, Gaussian
  oracle, non-cocoercivity separation, and concrete complexity instantiation.

## Source correspondence

- `eq:app-sqrtlog-sum` (`sections/appendix.tex`): `sum_inv_mul_sqrt_log_le`.
- `eq:app-general-allocation-cost` (`sections/appendix.tex`): `totalOracleCalls_le`.
- `eq:app-allocation-variance` (`sections/appendix.tex`): `monotoneBatchSchedule_variance_le`.
- `cor:weighted` / `eq:streaming-complexity` (`sections/monotone.tex`, `sections/appendix.tex`):
  `cor_weighted`, `cor_weighted_norm`, `cor_weighted_complexity_isBigO`.
- Experiment 2 (`sections/experiments.tex`): `huberClip`, `huberSaddle`, `huberOracleMeasure`,
  `exp2_huberSaddle_properties`, `exp2_cor_weighted`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_36033

/-! ### Analytic Inequalities -/

section AnalyticBounds

private lemma one_le_log_eN {N : ℕ} (hN : 1 ≤ N) : 1 ≤ Real.log (Real.exp 1 * N) := by
  have h1 : Real.exp 1 ≤ Real.exp 1 * N :=
    le_mul_of_one_le_right (Real.exp_pos 1).le (by exact_mod_cast hN)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 * N) := Real.log_le_log (Real.exp_pos 1) h1

private lemma one_le_log_eN_div {N k : ℕ} (hkN : k < N) :
    1 ≤ Real.log (Real.exp 1 * N / ((N : ℝ) - k)) := by
  have hk_lt : (k : ℝ) < N := by exact_mod_cast hkN
  have hNk_pos : 0 < (N : ℝ) - k := by linarith
  have he_le : Real.exp 1 ≤ Real.exp 1 * N / ((N : ℝ) - k) := by
    rw [le_div_iff₀ hNk_pos]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k]) (Real.exp_pos 1).le
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 * N / ((N : ℝ) - k)) := Real.log_le_log (Real.exp_pos 1) he_le

/-- Numerical bound $e^{1/8} < 8/7$. -/
theorem exp_one_eighth_lt : Real.exp (1 / 8) < 8 / 7 := by
  have hpow : (Real.exp (1 / 8)) ^ 8 < (8 / 7 : ℝ) ^ 8 := by
    have hexp : (Real.exp (1 / 8)) ^ 8 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp hpow

/-- Logarithmic bound $\log(32 N^3) \le 4 \log(e N)$ for $N \ge 2$. -/
theorem log_32_mul_cube_le {N : ℕ} (hN : 2 ≤ N) :
    Real.log (32 * (N : ℝ) ^ 3) ≤ 4 * Real.log (Real.exp 1 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have he4 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
  have hmul : 32 * (N : ℝ) ^ 3 ≤ (Real.exp 1 * (N : ℝ)) ^ 4 := by
    have h32 : (32 : ℝ) ≤ (Real.exp 1) ^ 4 * (N : ℝ) := by nlinarith
    calc 32 * (N : ℝ) ^ 3 ≤ ((Real.exp 1) ^ 4 * (N : ℝ)) * (N : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right h32 (by positivity)
      _ = (Real.exp 1 * (N : ℝ)) ^ 4 := by ring
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hmul

/-- Elementary splitting bound $\frac{b}{\log(b+1)} \le \frac{2b}{t} + \frac{e^{t/2}}{\log 2}$
for $b, t \ge 1$. -/
theorem div_log_add_one_le {b t : ℝ} (hb : 1 ≤ b) (ht : 1 ≤ t) :
    b / Real.log (b + 1) ≤ 2 * b / t + Real.exp (t / 2) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hcmp : Real.exp (t / 2) ≤ b
  · have hlog_lt : t / 2 < Real.log (b + 1) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (by linarith)
    have h1 : b / Real.log (b + 1) ≤ b / (t / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hlog_lt.le
    have h2 : b / (t / 2) = 2 * b / t := by ring
    have h3 : 0 ≤ Real.exp (t / 2) / Real.log 2 := by positivity
    linarith
  · have hlt : b < Real.exp (t / 2) := lt_of_not_ge hcmp
    have hlog2_le : Real.log 2 ≤ Real.log (b + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h1 : b / Real.log (b + 1) ≤ b / Real.log 2 :=
      div_le_div_of_nonneg_left (by linarith) hlog2_pos hlog2_le
    have h2 : b / Real.log 2 ≤ Real.exp (t / 2) / Real.log 2 :=
      div_le_div_of_nonneg_right hlt.le hlog2_pos.le
    have h3 : 0 ≤ 2 * b / t := by positivity
    linarith

/-- Square-root harmonic sum bound $\sum_{k=0}^{N-1} (N - k)^{-1/2} \le 2\sqrt{N}$. -/
theorem sum_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (Real.sqrt ((N : ℝ) - k))⁻¹ ≤ 2 * Real.sqrt N := by
  have hind : ∀ M : ℕ, ∑ j ∈ Finset.range M, (Real.sqrt ((j : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt M := by
    intro M
    induction M with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hs_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        have hsq : (2 * Real.sqrt (n * ((n : ℝ) + 1))) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith
        have hmid : 2 * Real.sqrt (n * ((n : ℝ) + 1)) ≤ 2 * (n : ℝ) + 1 :=
          (abs_le_of_sq_le_sq' hsq (by positivity)).2
        have hmul_sqrt : Real.sqrt n * Real.sqrt ((n : ℝ) + 1) = Real.sqrt (n * ((n : ℝ) + 1)) :=
          (Real.sqrt_mul (Nat.cast_nonneg n) _).symm
        have hstep : 2 * Real.sqrt n + (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤
            2 * Real.sqrt ((n : ℝ) + 1) := by
          rw [← sub_nonneg]
          have hid :
              2 * Real.sqrt ((n : ℝ) + 1) - (2 * Real.sqrt n + (Real.sqrt ((n : ℝ) + 1))⁻¹) =
                (2 * ((n : ℝ) + 1) - (2 * Real.sqrt (n * ((n : ℝ) + 1)) + 1)) /
                  Real.sqrt ((n : ℝ) + 1) := by
            rw [← hmul_sqrt]
            field_simp [hs_pos.ne']
            rw [Real.sq_sqrt (by positivity)]
          rw [hid]
          exact div_nonneg (by linarith) hs_pos.le
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
  have hrev :
      ∑ k ∈ Finset.range N, (Real.sqrt ((N : ℝ) - k))⁻¹ =
        ∑ j ∈ Finset.range N, (Real.sqrt ((j : ℝ) + 1))⁻¹ := by
    rw [← Finset.sum_range_reflect (fun j ↦ (Real.sqrt ((j : ℝ) + 1))⁻¹) N]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hsub : ((N - 1 - k : ℕ) : ℝ) + 1 = (N : ℝ) - k := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hsub]
  rw [hrev]
  exact hind N

/-- Telescoping mean-value bound:
$\sum_{k=0}^{N-1} \frac{1}{(N - k)\sqrt{\log(e N / (N - k))}} \le 2 \sqrt{\log(e N)}$
for $N \ge 1$. -/
theorem sum_inv_mul_sqrt_log_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N,
        (((N : ℝ) - k) * Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))))⁻¹ ≤
      2 * Real.sqrt (Real.log (Real.exp 1 * N)) := by
  by_cases hN1 : N = 1
  · subst hN1
    simp only [Finset.sum_range_one, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one, div_one,
      Real.log_exp, Real.sqrt_one, inv_one]
    norm_num
  have hN2 : 2 ≤ N := by omega
  let φ : ℝ → ℝ := fun x ↦ (x * Real.sqrt (Real.log (Real.exp 1 * N / x)))⁻¹
  have hrev :
      ∑ k ∈ Finset.range N,
          (((N : ℝ) - k) * Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))))⁻¹ =
        ∑ j ∈ Finset.range N, φ ((j : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect (fun j ↦ φ ((j : ℝ) + 1)) N]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hsub : ((N - 1 - k : ℕ) : ℝ) + 1 = (N : ℝ) - k := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    dsimp only [φ]
    rw [hsub]
  rw [hrev]
  have hsplit : ∑ j ∈ Finset.range N, φ ((j : ℝ) + 1) =
      φ 1 + ∑ j ∈ Finset.Ico 1 N, φ ((j : ℝ) + 1) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
    simp only [Nat.cast_zero, zero_add]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let g : ℝ → ℝ := fun x ↦ -2 * Real.sqrt (Real.log (Real.exp 1 * N) - Real.log x)
  have hsub_ge1 : ∀ x ∈ Set.Icc (1 : ℝ) N, 1 ≤ Real.log (Real.exp 1 * N) - Real.log x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    rw [← Real.log_div (by positivity) hx_pos.ne']
    have he_le : Real.exp 1 ≤ Real.exp 1 * N / x := by
      rw [le_div_iff₀ hx_pos]
      exact mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos 1).le
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * N / x) := Real.log_le_log (Real.exp_pos 1) he_le
  have hg_deriv : ∀ x ∈ Set.Icc (1 : ℝ) N, HasDerivAt g (φ x) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hsub_pos : 0 < Real.log (Real.exp 1 * N) - Real.log x := by linarith [hsub_ge1 x hx]
    have hlog := (Real.hasDerivAt_log hx_pos.ne').const_sub (Real.log (Real.exp 1 * N))
    have hg := ((Real.hasDerivAt_sqrt hsub_pos.ne').comp x hlog).const_mul (-2)
    refine hg.congr_deriv ?_
    dsimp only [φ]
    rw [Real.log_div (by positivity) hx_pos.ne']
    have hs_pos : 0 < Real.sqrt (Real.log (Real.exp 1 * N) - Real.log x) :=
      Real.sqrt_pos.mpr hsub_pos
    field_simp [hx_pos.ne', hs_pos.ne']
  let h : ℝ → ℝ := fun x ↦ x ^ 2 * (Real.log (Real.exp 1 * N) - Real.log x)
  have hh_deriv : ∀ x ∈ Set.Icc (1 : ℝ) N,
      HasDerivAt h (2 * x * (Real.log (Real.exp 1 * N) - Real.log x) + x ^ 2 * (-x⁻¹)) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hlog := (Real.hasDerivAt_log hx_pos.ne').const_sub (Real.log (Real.exp 1 * N))
    refine ((hasDerivAt_pow 2 x).mul hlog).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hh_mono : MonotoneOn h (Set.Icc (1 : ℝ) N) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (1 : ℝ) N)
      (f' := fun x ↦ 2 * x * (Real.log (Real.exp 1 * N) - Real.log x) + x ^ 2 * (-x⁻¹))
      ?_ ?_ ?_
    · intro x hx; exact (hh_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hh_deriv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hx_pos : 0 < x := by linarith [hx'.1]
      have h1 : 1 ≤ Real.log (Real.exp 1 * N) - Real.log x := hsub_ge1 x hx'
      have heq : 2 * x * (Real.log (Real.exp 1 * N) - Real.log x) + x ^ 2 * (-x⁻¹) =
          x * (2 * (Real.log (Real.exp 1 * N) - Real.log x) - 1) := by
        field_simp [hx_pos.ne']; ring
      rw [heq]
      exact mul_nonneg hx_pos.le (by linarith)
  have hterm : ∀ j ∈ Finset.Ico 1 N, φ ((j : ℝ) + 1) ≤ g ((j : ℝ) + 1) - g j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_Icc : (j : ℝ) ∈ Set.Icc (1 : ℝ) N :=
      ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2.le⟩
    have hj1_Icc : (j : ℝ) + 1 ∈ Set.Icc (1 : ℝ) N :=
      ⟨by exact_mod_cast (by omega : 1 ≤ j + 1), by exact_mod_cast (by omega : j + 1 ≤ N)⟩
    have hmvt : ∃ c ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1),
        φ c = (g ((j : ℝ) + 1) - g j) / (((j : ℝ) + 1) - j) := by
      refine exists_hasDerivAt_eq_slope g φ (by linarith) ?_ ?_
      · intro x hx
        have hx' : x ∈ Set.Icc (1 : ℝ) N := ⟨hj_Icc.1.trans hx.1, hx.2.trans hj1_Icc.2⟩
        exact (hg_deriv x hx').continuousAt.continuousWithinAt
      · intro x hx
        exact hg_deriv x ⟨hj_Icc.1.trans hx.1.le, hx.2.le.trans hj1_Icc.2⟩
    rcases hmvt with ⟨c, hc, hslope⟩
    have hc_Icc : c ∈ Set.Icc (1 : ℝ) N := ⟨hj_Icc.1.trans hc.1.le, hc.2.le.trans hj1_Icc.2⟩
    have hslope' : φ c = g ((j : ℝ) + 1) - g j := by
      simpa only [add_sub_cancel_left, div_one] using hslope
    have hh_le : h c ≤ h ((j : ℝ) + 1) := hh_mono hc_Icc hj1_Icc hc.2.le
    have hψ_sq : ∀ x ∈ Set.Icc (1 : ℝ) N,
        h x = (x * Real.sqrt (Real.log (Real.exp 1 * N / x))) ^ 2 := by
      intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hsub_nn : 0 ≤ Real.log (Real.exp 1 * N / x) := by
        rw [Real.log_div (by positivity) hx_pos.ne']; linarith [hsub_ge1 x hx]
      dsimp only [h]
      rw [mul_pow, Real.sq_sqrt hsub_nn, Real.log_div (by positivity) hx_pos.ne']
    rw [hψ_sq c hc_Icc, hψ_sq ((j : ℝ) + 1) hj1_Icc] at hh_le
    have hc_pos : 0 < c * Real.sqrt (Real.log (Real.exp 1 * N / c)) := by
      have hc_gt0 : 0 < c := by linarith [hc_Icc.1]
      have hsub_pos : 0 < Real.log (Real.exp 1 * N / c) := by
        rw [Real.log_div (by positivity) hc_gt0.ne']; linarith [hsub_ge1 c hc_Icc]
      exact mul_pos hc_gt0 (Real.sqrt_pos.mpr hsub_pos)
    have hψ_le : c * Real.sqrt (Real.log (Real.exp 1 * N / c)) ≤
        ((j : ℝ) + 1) * Real.sqrt (Real.log (Real.exp 1 * N / ((j : ℝ) + 1))) :=
      (abs_le_of_sq_le_sq' hh_le (by positivity)).2
    have hφ_le : φ ((j : ℝ) + 1) ≤ φ c := inv_anti₀ hc_pos hψ_le
    linarith
  have hsum_ico : ∑ j ∈ Finset.Ico 1 N, (g ((j : ℝ) + 1) - g j) = g N - g 1 := by
    have hfull : ∑ j ∈ Finset.range N, (g ((j : ℝ) + 1) - g j) = g N - g 0 := by
      simpa using Finset.sum_range_sub (fun j ↦ g (j : ℝ)) N
    have hbot : ∑ j ∈ Finset.range N, (g ((j : ℝ) + 1) - g j) =
        (g 1 - g 0) + ∑ j ∈ Finset.Ico 1 N, (g ((j : ℝ) + 1) - g j) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
      simp only [Nat.cast_zero, zero_add]
    linarith
  have hgN : g N = -2 := by
    dsimp only [g]
    rw [Real.log_mul (Real.exp_pos 1).ne' hN_pos.ne', Real.log_exp]
    norm_num
  have hg1 : g 1 = -2 * Real.sqrt (Real.log (Real.exp 1 * N)) := by
    dsimp only [g]
    rw [Real.log_one, sub_zero]
  have hφ1 : φ 1 ≤ 1 := by
    dsimp only [φ]
    have hs : 1 ≤ Real.sqrt (Real.log (Real.exp 1 * N)) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (Real.log (Real.exp 1 * N)) := Real.sqrt_le_sqrt (one_le_log_eN hN)
    simpa only [div_one, one_mul] using inv_le_one_of_one_le₀ hs
  have hsum_le := Finset.sum_le_sum hterm
  rw [hsplit]
  linarith

end AnalyticBounds

/-! ### General Allocation Cost and Monotone Schedule Bounds -/

section AllocationBounds

private lemma rho_mem_Ioc {N : ℕ} (hN : 2 ≤ N) :
    0 < 1 / (2 * (N : ℝ) ^ 3) ∧ 1 / (2 * (N : ℝ) ^ 3) ≤ 1 := by
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h8 : (16 : ℝ) ≤ 2 * (N : ℝ) ^ 3 := by
    calc (16 : ℝ) = 2 * 2 ^ 3 := by norm_num
      _ ≤ 2 * (N : ℝ) ^ 3 := by gcongr
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- General oracle-evaluation cost bound for arbitrary batch lengths `B k ≥ 1` with outer
tolerance `ρ = 1 / (2 N^3)` and `N ≥ 2`. -/
theorem totalOracleCalls_le {N : ℕ} {B : ℕ → ℕ} (hN : 2 ≤ N) (hB : ∀ k < N, 1 ≤ B k) :
    ∑ k ∈ Finset.range N, (approxResolventOracleCalls (B k) (1 / (2 * (N : ℝ) ^ 3)) : ℝ) ≤
      50 * Real.log (Real.exp 1 * N) *
        (∑ k ∈ Finset.range N, (B k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k))) +
        (48 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ) * Real.log (Real.exp 1 * N) := by
  let ρ : ℝ := 1 / (2 * (N : ℝ) ^ 3)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hρ0, hρ1⟩ := rho_mem_Ioc hN
  have hlog_eN_ge1 : 1 ≤ Real.log (Real.exp 1 * N) := one_le_log_eN (by omega)
  have hlog_16 : Real.log (16 / ρ) ≤ 4 * Real.log (Real.exp 1 * N) := by
    have heq : 16 / ρ = 32 * (N : ℝ) ^ 3 := by
      dsimp only [ρ]; rw [div_div_eq_mul_div, div_one]; ring
    rw [heq]
    exact log_32_mul_cube_le hN
  have hterm : ∀ k ∈ Finset.range N,
      (approxResolventOracleCalls (B k) ρ : ℝ) ≤
        2 * (B k : ℝ) +
          24 * Real.log (Real.exp 1 * N) * ((B k : ℝ) / Real.log ((B k : ℝ) + 1)) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hBk := hB k hkN
    have hBk_ge1 : (1 : ℝ) ≤ B k := by exact_mod_cast hBk
    have hlog_B_pos : 0 < Real.log ((B k : ℝ) + 1) := Real.log_pos (by linarith)
    have h1 : (approxResolventOracleCalls (B k) ρ : ℝ) ≤
        2 * (B k : ℝ) + 3 * ((B k : ℝ) + 1) * Real.log (16 / ρ) / Real.log ((B k : ℝ) + 1) :=
      approxResolventOracleCalls_le hBk hρ0 hρ1
    have hnum : 3 * ((B k : ℝ) + 1) * Real.log (16 / ρ) ≤
        (6 * (B k : ℝ)) * (4 * Real.log (Real.exp 1 * N)) :=
      mul_le_mul (by linarith) hlog_16
        (Real.log_nonneg (by rw [le_div_iff₀ hρ0]; linarith)) (by positivity)
    have h2 :
        3 * ((B k : ℝ) + 1) * Real.log (16 / ρ) / Real.log ((B k : ℝ) + 1) ≤
          24 * Real.log (Real.exp 1 * N) * ((B k : ℝ) / Real.log ((B k : ℝ) + 1)) := by
      calc 3 * ((B k : ℝ) + 1) * Real.log (16 / ρ) / Real.log ((B k : ℝ) + 1)
          ≤ (6 * (B k : ℝ)) * (4 * Real.log (Real.exp 1 * N)) / Real.log ((B k : ℝ) + 1) :=
            div_le_div_of_nonneg_right hnum hlog_B_pos.le
        _ = 24 * Real.log (Real.exp 1 * N) * ((B k : ℝ) / Real.log ((B k : ℝ) + 1)) := by ring
    linarith
  have hsum_B :
      ∑ k ∈ Finset.range N, (B k : ℝ) ≤
        Real.log (Real.exp 1 * N) *
          ∑ k ∈ Finset.range N, (B k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hNk_ge1 : (1 : ℝ) ≤ (N : ℝ) - k := by
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : k + 1 ≤ N)
      linarith
    have hlog_ge1 := one_le_log_eN_div hkN
    have hlog_le : Real.log (Real.exp 1 * N / ((N : ℝ) - k)) ≤ Real.log (Real.exp 1 * N) :=
      Real.log_le_log (by positivity) (div_le_self (by positivity) hNk_ge1)
    calc (B k : ℝ) = Real.log (Real.exp 1 * N / ((N : ℝ) - k)) *
          ((B k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k))) := by
          field_simp [(by linarith : 0 < Real.log (Real.exp 1 * N / ((N : ℝ) - k))).ne']
      _ ≤ Real.log (Real.exp 1 * N) *
          ((B k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k))) := by gcongr
  have hsum_div :
      ∑ k ∈ Finset.range N, (B k : ℝ) / Real.log ((B k : ℝ) + 1) ≤
        2 * ∑ k ∈ Finset.range N, (B k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k)) +
          (2 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ) := by
    have hpt : ∀ k ∈ Finset.range N,
        (B k : ℝ) / Real.log ((B k : ℝ) + 1) ≤
          2 * ((B k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k))) +
            (Real.sqrt (Real.exp 1) * Real.sqrt N / Real.log 2) *
              (Real.sqrt ((N : ℝ) - k))⁻¹ := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have hBk_ge1 : (1 : ℝ) ≤ B k := by exact_mod_cast hB k hkN
      have hNk_pos : 0 < (N : ℝ) - k := by
        have : (k : ℝ) < N := by exact_mod_cast hkN
        linarith
      have hbase := div_log_add_one_le hBk_ge1 (one_le_log_eN_div hkN)
      have hexp_eq :
          Real.exp (Real.log (Real.exp 1 * N / ((N : ℝ) - k)) / 2) =
            Real.sqrt (Real.exp 1) * Real.sqrt N * (Real.sqrt ((N : ℝ) - k))⁻¹ := by
        have hsq : Real.exp (Real.log (Real.exp 1 * N / ((N : ℝ) - k)) / 2) ^ 2 =
            Real.exp 1 * N / ((N : ℝ) - k) := by
          rw [← Real.exp_nat_mul]
          have hmul2 : (2 : ℕ) * (Real.log (Real.exp 1 * N / ((N : ℝ) - k)) / 2) =
              Real.log (Real.exp 1 * N / ((N : ℝ) - k)) := by push_cast; ring
          rw [hmul2, Real.exp_log (by positivity)]
        have hsqrt_eq : Real.exp (Real.log (Real.exp 1 * N / ((N : ℝ) - k)) / 2) =
            Real.sqrt (Real.exp 1 * N / ((N : ℝ) - k)) := by
          symm
          rw [Real.sqrt_eq_iff_eq_sq (by positivity) (Real.exp_pos _).le]
          exact hsq.symm
        rw [hsqrt_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (Real.exp_pos 1).le,
          div_eq_mul_inv]
      rw [hexp_eq] at hbase
      linarith [show 2 * (B k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k)) =
          2 * ((B k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k))) from by ring,
        show (Real.sqrt (Real.exp 1) * Real.sqrt N * (Real.sqrt ((N : ℝ) - k))⁻¹) / Real.log 2 =
          (Real.sqrt (Real.exp 1) * Real.sqrt N / Real.log 2) *
            (Real.sqrt ((N : ℝ) - k))⁻¹ from by ring]
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsqrt_sum := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le N)
      (by positivity : 0 ≤ Real.sqrt (Real.exp 1) * Real.sqrt N / Real.log 2)
    have hsimp : (Real.sqrt (Real.exp 1) * Real.sqrt N / Real.log 2) * (2 * Real.sqrt N) =
        (2 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ) := by
      have : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      calc (Real.sqrt (Real.exp 1) * Real.sqrt N / Real.log 2) * (2 * Real.sqrt N)
          = (2 * Real.sqrt (Real.exp 1) / Real.log 2) * (Real.sqrt N * Real.sqrt N) := by ring
        _ = (2 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ) := by rw [this]
    linarith
  have hmain := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hmain
  have h1 := mul_le_mul_of_nonneg_left hsum_B (by norm_num : (0 : ℝ) ≤ 2)
  have h2 := mul_le_mul_of_nonneg_left hsum_div (by positivity : 0 ≤ 24 * Real.log (Real.exp 1 * N))
  have hcomb :
      2 * (Real.log (Real.exp 1 * N) *
          ∑ k ∈ Finset.range N, (B k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k))) +
        24 * Real.log (Real.exp 1 * N) *
          (2 * ∑ k ∈ Finset.range N, (B k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k)) +
            (2 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ)) =
      50 * Real.log (Real.exp 1 * N) *
        (∑ k ∈ Finset.range N, (B k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k))) +
        (48 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ) * Real.log (Real.exp 1 * N) := by
    ring
  change ∑ k ∈ Finset.range N, (approxResolventOracleCalls (B k) ρ : ℝ) ≤ _
  linarith

/-- Variance bound for the optimized batch schedule `monotoneBatchSchedule N σ ε`. -/
theorem monotoneBatchSchedule_variance_le {N : ℕ} {σ ε : ℝ} (hN : 2 ≤ N) (hσ : 0 ≤ σ)
    (hε : 0 < ε) :
    σ ^ 2 * ∑ k ∈ Finset.range N,
        1 / (((N : ℝ) - k) ^ 2 * ((monotoneBatchSchedule N σ ε k : ℝ) + 1)) ≤
      ε ^ 2 / 512 := by
  by_cases hσ0 : σ = 0
  · subst hσ0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
  have hlog_eN_ge1 : 1 ≤ Real.log (Real.exp 1 * N) := one_le_log_eN (by omega)
  have hterm : ∀ k ∈ Finset.range N,
      σ ^ 2 * (1 / (((N : ℝ) - k) ^ 2 * ((monotoneBatchSchedule N σ ε k : ℝ) + 1))) ≤
        (ε ^ 2 / (1024 * Real.sqrt (Real.log (Real.exp 1 * N)))) *
          (((N : ℝ) - k) * Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))))⁻¹ := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hNk_pos : 0 < (N : ℝ) - k := by
      have : (k : ℝ) < N := by exact_mod_cast hkN
      linarith
    have hlog_ge1 := one_le_log_eN_div hkN
    let c : ℝ := (1024 * σ ^ 2 / (ε ^ 2 * ((N : ℝ) - k))) *
      Real.sqrt (Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * N / ((N : ℝ) - k)))
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hc_le_B1 : c ≤ (monotoneBatchSchedule N σ ε k : ℝ) + 1 := by
      have hceil_le : Nat.ceil c ≤ monotoneBatchSchedule N σ ε k := by
        rw [monotoneBatchSchedule_def]; exact le_max_right _ _
      have : (Nat.ceil c : ℝ) ≤ monotoneBatchSchedule N σ ε k := by exact_mod_cast hceil_le
      linarith [Nat.le_ceil c]
    have hinv : 1 / (((N : ℝ) - k) ^ 2 * ((monotoneBatchSchedule N σ ε k : ℝ) + 1)) ≤
        1 / (((N : ℝ) - k) ^ 2 * c) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hc_le_B1 (sq_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg σ)
    have hsqrt_split :
        Real.sqrt (Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * N / ((N : ℝ) - k))) =
          Real.sqrt (Real.log (Real.exp 1 * N)) *
            Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))) :=
      Real.sqrt_mul (by linarith) _
    have hs1 : 0 < Real.sqrt (Real.log (Real.exp 1 * N)) := Real.sqrt_pos.mpr (by linarith)
    have hs2 : 0 < Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))) :=
      Real.sqrt_pos.mpr (by linarith)
    have heq : σ ^ 2 * (1 / (((N : ℝ) - k) ^ 2 * c)) =
        (ε ^ 2 / (1024 * Real.sqrt (Real.log (Real.exp 1 * N)))) *
          (((N : ℝ) - k) * Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))))⁻¹ := by
      dsimp only [c]
      rw [hsqrt_split]
      field_simp [hσ_pos.ne', hε.ne', hNk_pos.ne', hs1.ne', hs2.ne']
    exact hmul.trans_eq heq
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hs1 : 0 < Real.sqrt (Real.log (Real.exp 1 * N)) := Real.sqrt_pos.mpr (by linarith)
  have hsum := mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_log_le (by omega : 1 ≤ N))
    (by positivity : 0 ≤ ε ^ 2 / (1024 * Real.sqrt (Real.log (Real.exp 1 * N))))
  refine hsum.trans_eq ?_
  field_simp [hs1.ne']
  norm_num

/-- Weighted batch-schedule sum bound:
$\sum_{k=0}^{N-1} \frac{B_k}{\log(eN/(N-k))} \le N + \frac{2048\sigma^2}{\varepsilon^2}\log(eN)$. -/
theorem sum_monotoneBatchSchedule_div_log_le {N : ℕ} (σ : ℝ) {ε : ℝ} (hN : 2 ≤ N)
    (hε : 0 < ε) :
    ∑ k ∈ Finset.range N,
        (monotoneBatchSchedule N σ ε k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k)) ≤
      (N : ℝ) + (2048 * σ ^ 2 / ε ^ 2) * Real.log (Real.exp 1 * N) := by
  have hlog_eN_ge1 : 1 ≤ Real.log (Real.exp 1 * N) := one_le_log_eN (by omega)
  have hterm : ∀ k ∈ Finset.range N,
      (monotoneBatchSchedule N σ ε k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k)) ≤
        1 + (1024 * σ ^ 2 * Real.sqrt (Real.log (Real.exp 1 * N)) / ε ^ 2) *
          (((N : ℝ) - k) * Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))))⁻¹ := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hNk_pos : 0 < (N : ℝ) - k := by
      have : (k : ℝ) < N := by exact_mod_cast hkN
      linarith
    have hlog_ge1 := one_le_log_eN_div hkN
    let c : ℝ := (1024 * σ ^ 2 / (ε ^ 2 * ((N : ℝ) - k))) *
      Real.sqrt (Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * N / ((N : ℝ) - k)))
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have hB_le : (monotoneBatchSchedule N σ ε k : ℝ) ≤ 1 + c := by
      rw [monotoneBatchSchedule_def]
      by_cases hceil : Nat.ceil c ≤ 1
      · rw [max_eq_left hceil, Nat.cast_one]; linarith
      · rw [max_eq_right (lt_of_not_ge hceil).le]; linarith [Nat.ceil_lt_add_one hc_nn]
    have hdiv_le := div_le_div_of_nonneg_right hB_le
      (by linarith : 0 ≤ Real.log (Real.exp 1 * N / ((N : ℝ) - k)))
    have h1_le : 1 / Real.log (Real.exp 1 * N / ((N : ℝ) - k)) ≤ 1 :=
      div_le_one_of_le₀ hlog_ge1 (by linarith)
    have hsqrt_split :
        Real.sqrt (Real.log (Real.exp 1 * N) * Real.log (Real.exp 1 * N / ((N : ℝ) - k))) =
          Real.sqrt (Real.log (Real.exp 1 * N)) *
            Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))) :=
      Real.sqrt_mul (by linarith) _
    have hs2 : 0 < Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))) :=
      Real.sqrt_pos.mpr (by linarith)
    have hc_div : c / Real.log (Real.exp 1 * N / ((N : ℝ) - k)) =
        (1024 * σ ^ 2 * Real.sqrt (Real.log (Real.exp 1 * N)) / ε ^ 2) *
          (((N : ℝ) - k) * Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))))⁻¹ := by
      have hdiv_sq :
          Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))) /
            Real.log (Real.exp 1 * N / ((N : ℝ) - k)) =
            (Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))))⁻¹ := by
        conv_lhs => rhs; rw [(Real.sq_sqrt (by linarith : 0 ≤ Real.log _)).symm]
        field_simp [hs2.ne']
      dsimp only [c]
      rw [hsqrt_split, show (1024 * σ ^ 2 / (ε ^ 2 * ((N : ℝ) - k)) *
          (Real.sqrt (Real.log (Real.exp 1 * N)) *
            Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))))) /
          Real.log (Real.exp 1 * N / ((N : ℝ) - k)) =
          (1024 * σ ^ 2 * Real.sqrt (Real.log (Real.exp 1 * N)) / ε ^ 2) * ((N : ℝ) - k)⁻¹ *
          (Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))) /
            Real.log (Real.exp 1 * N / ((N : ℝ) - k))) by field_simp, hdiv_sq, mul_inv]
      ring
    calc (monotoneBatchSchedule N σ ε k : ℝ) / Real.log (Real.exp 1 * N / ((N : ℝ) - k))
        ≤ (1 + c) / Real.log (Real.exp 1 * N / ((N : ℝ) - k)) := hdiv_le
      _ = 1 / Real.log (Real.exp 1 * N / ((N : ℝ) - k)) +
          c / Real.log (Real.exp 1 * N / ((N : ℝ) - k)) := by ring
      _ ≤ 1 + (1024 * σ ^ 2 * Real.sqrt (Real.log (Real.exp 1 * N)) / ε ^ 2) *
          (((N : ℝ) - k) * Real.sqrt (Real.log (Real.exp 1 * N / ((N : ℝ) - k))))⁻¹ := by
          linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at hsum
  have hbound := mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_log_le (by omega : 1 ≤ N))
    (by positivity : 0 ≤ 1024 * σ ^ 2 * Real.sqrt (Real.log (Real.exp 1 * N)) / ε ^ 2)
  have heq :
      (1024 * σ ^ 2 * Real.sqrt (Real.log (Real.exp 1 * N)) / ε ^ 2) *
          (2 * Real.sqrt (Real.log (Real.exp 1 * N))) =
        (2048 * σ ^ 2 / ε ^ 2) * Real.log (Real.exp 1 * N) := by
    have hsq : Real.sqrt (Real.log (Real.exp 1 * N)) * Real.sqrt (Real.log (Real.exp 1 * N)) =
        Real.log (Real.exp 1 * N) := Real.mul_self_sqrt (by linarith)
    calc (1024 * σ ^ 2 * Real.sqrt (Real.log (Real.exp 1 * N)) / ε ^ 2) *
          (2 * Real.sqrt (Real.log (Real.exp 1 * N)))
        = (2048 * σ ^ 2 / ε ^ 2) *
            (Real.sqrt (Real.log (Real.exp 1 * N)) * Real.sqrt (Real.log (Real.exp 1 * N))) := by
          ring
      _ = (2048 * σ ^ 2 / ε ^ 2) * Real.log (Real.exp 1 * N) := by rw [hsq]
  linarith

/-- Explicit oracle-evaluation complexity bound for `monotoneBatchSchedule N σ ε` and
`ρ = 1 / (2 N^3)` when `2 ≤ N`. -/
theorem totalOracleCalls_monotoneBatchSchedule_le {N : ℕ} (σ : ℝ) {ε : ℝ} (hN : 2 ≤ N)
    (hε : 0 < ε) :
    ∑ k ∈ Finset.range N,
        (approxResolventOracleCalls (monotoneBatchSchedule N σ ε k)
          (1 / (2 * (N : ℝ) ^ 3)) : ℝ) ≤
      (50 + 48 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ) * Real.log (Real.exp 1 * N) +
        102400 * (σ ^ 2 / ε ^ 2) * (Real.log (Real.exp 1 * N)) ^ 2 := by
  have h1 := totalOracleCalls_le hN (B := monotoneBatchSchedule N σ ε)
    fun k _ ↦ one_le_monotoneBatchSchedule N σ ε k
  have h2 := sum_monotoneBatchSchedule_div_log_le σ hN hε
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 * N) := (by linarith [one_le_log_eN (by omega : 1 ≤ N)])
  have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 50) hlog_nn)
  rw [mul_add] at hmul
  have heq1 :
      50 * Real.log (Real.exp 1 * N) * ((2048 * σ ^ 2 / ε ^ 2) * Real.log (Real.exp 1 * N)) =
        102400 * (σ ^ 2 / ε ^ 2) * (Real.log (Real.exp 1 * N)) ^ 2 := by ring
  have heq2 :
      50 * Real.log (Real.exp 1 * N) * (N : ℝ) +
          (48 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ) * Real.log (Real.exp 1 * N) =
        (50 + 48 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ) * Real.log (Real.exp 1 * N) := by
    ring
  linarith

/-- Uniform non-asymptotic oracle-evaluation bound in terms of `1 + L * D / ε` for
`N = max 2 ⌈32 L D / ε⌉`. -/
theorem totalOracleCalls_monotoneBatchSchedule_uniform_le {L D : ℝ} (σ : ℝ) {ε : ℝ}
    (hL : 0 < L) (hD : 0 ≤ D) (hε : 0 < ε) :
    let N : ℕ := max 2 (Nat.ceil (32 * L * D / ε))
    ∑ k ∈ Finset.range N,
        (approxResolventOracleCalls (monotoneBatchSchedule N σ ε k)
          (1 / (2 * (N : ℝ) ^ 3)) : ℝ) ≤
      2560000 * ((1 + L * D / ε) * (1 + Real.log (1 + L * D / ε)) +
        (σ ^ 2 / ε ^ 2) * (1 + Real.log (1 + L * D / ε)) ^ 2) := by
  intro N
  have hN2 : 2 ≤ N := le_max_left _ _
  have hbase := totalOracleCalls_monotoneBatchSchedule_le σ hN2 hε
  let X : ℝ := 1 + L * D / ε
  have hLD_nn : 0 ≤ L * D / ε := by positivity
  have hX_ge1 : 1 ≤ X := by dsimp only [X]; linarith
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX_ge1
  have hN_le : (N : ℝ) ≤ 32 * X := by
    have hceil_lt : (Nat.ceil (32 * L * D / ε) : ℝ) < 32 * L * D / ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h32 : 32 * X = 32 * L * D / ε + 32 := by dsimp only [X]; ring
    have hmax_le : (N : ℝ) = max (2 : ℝ) (Nat.ceil (32 * L * D / ε) : ℝ) := by
      dsimp only [N]; push_cast; rfl
    rw [hmax_le]
    refine max_le ?_ (by linarith)
    dsimp only [X]; linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_N_le : Real.log (Real.exp 1 * N) ≤ 5 * (1 + Real.log X) := by
    have h1 : Real.exp 1 * (N : ℝ) ≤ Real.exp 1 * 32 * X := by
      have := mul_le_mul_of_nonneg_left hN_le (Real.exp_pos 1).le
      linarith
    have h2 : Real.log (Real.exp 1 * N) ≤ Real.log (Real.exp 1 * 32 * X) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (Real.exp 1 * 32 * X) = 1 + Real.log 32 + Real.log X := by
      rw [Real.log_mul (by positivity) (by linarith),
        Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
    have hlog32 : Real.log 32 ≤ 4 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    linarith
  have hlog_N_nn : 0 ≤ Real.log (Real.exp 1 * N) := by linarith [one_le_log_eN (by omega : 1 ≤ N)]
  have hconst_le : 50 + 48 * Real.sqrt (Real.exp 1) / Real.log 2 ≤ 200 := by
    have hsqrt_e : Real.sqrt (Real.exp 1) ≤ 2 := by
      calc Real.sqrt (Real.exp 1) ≤ Real.sqrt (2 ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [Real.exp_one_lt_three])
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hdiv : 48 * Real.sqrt (Real.exp 1) / Real.log 2 ≤ 48 * 2 / 0.69 :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith [Real.log_two_gt_d9])
    linarith
  have hterm1 : (50 + 48 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ) *
      Real.log (Real.exp 1 * N) ≤ 32000 * (X * (1 + Real.log X)) := by
    have h1 := mul_le_mul hconst_le hN_le hN_pos.le (by norm_num)
    linarith [mul_le_mul h1 hlog_N_le hlog_N_nn (by positivity)]
  have hterm2 : 102400 * (σ ^ 2 / ε ^ 2) * (Real.log (Real.exp 1 * N)) ^ 2 ≤
      2560000 * ((σ ^ 2 / ε ^ 2) * (1 + Real.log X) ^ 2) := by
    have hsq := pow_le_pow_left₀ hlog_N_nn hlog_N_le 2
    linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 102400 * (σ ^ 2 / ε ^ 2))]
  nlinarith [show 0 ≤ X * (1 + Real.log X) by positivity,
    show 0 ≤ (σ ^ 2 / ε ^ 2) * (1 + Real.log X) ^ 2 by positivity]

end AllocationBounds

/-! ### Near-Optimal Oracle Complexity for Monotone Root-Finding -/

section MonotoneComplexity

private lemma memLp_sDualOHM_T_local {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {ρ σSq : ℕ → ℝ}
    (hN : 2 ≤ N) (hfix : T_det xstar = xstar)
    (hcond : IsGenRandomOperatorCond P m M T T_det xstar ρ σSq)
    {k : ℕ} (hkN : k < N) (hkM : k < M) :
    MemLp (fun ω ↦ T k ω (sDualOHM N T x₀ k ω)) 2 P := by
  let x := sDualOHM N T x₀
  have hk_meas : Measurable[⨆ i < k, m i] (x k) :=
    measurable_sDualOHM fun i hi ↦ hcond.jointly_meas i (lt_trans hi hkM)
  have hk_lp : MemLp (x k) 2 P := memLp_sDualOHM hN hfix hcond hkN hkM.le
  have hm_past_le : (⨆ i < k, m i) ≤ mΩ := iSup₂_le fun i hi ↦ hcond.hm_le i (lt_trans hi hkM)
  have hind_k := indep_prefix_of_iIndep hcond.hm_le hcond.indep hkM
  let mH : MeasurableSpace H := inferInstance
  let f : H × Ω → H := fun q ↦ T k q.2 q.1 - xstar
  have hf_meas : @Measurable (H × Ω) H (mH.prod (m k)) inferInstance f := by
    let : MeasurableSpace (H × Ω) := mH.prod (m k)
    let : MeasurableSpace Ω := m k
    exact ((hcond.jointly_meas k hkM).comp (measurable_snd.prodMk measurable_fst)).sub
      measurable_const
  have hf_lp : ∀ u : H, MemLp (fun ω ↦ f (u, ω)) 2 P := fun u ↦
    (hcond.memLp_map k hkM u).sub (memLp_const xstar)
  have hbd : ∀ u : H, ∫ ω, ‖f (u, ω)‖ ^ 2 ∂P ≤ (1 + ρ k) * ‖u - xstar‖ ^ 2 + σSq k := fun u ↦ by
    have hb := hcond.bias_le k hkM u xstar
    rw [hfix, sub_self, norm_zero] at hb
    dsimp only [f]
    nlinarith
  have h_sub := (memLp_two_comp_of_indep hm_past_le (hcond.hm_le k hkM) hind_k hk_meas hk_lp
    hf_meas hf_lp (by linarith [hcond.rho_nonneg k hkM]) (hcond.sigmaSq_nonneg k hkM) hbd).1
  have heq : (fun ω ↦ T k ω (x k ω)) = fun ω ↦ f (x k ω, ω) + xstar := by
    ext ω; dsimp only [f]; abel
  change MemLp (fun ω ↦ T k ω (x k ω)) 2 P
  rw [heq]
  exact h_sub.add (memLp_const xstar)

/-- Near-optimal oracle complexity and quadratic residual convergence for stochastic monotone
`L`-Lipschitz root-finding via `sDualOHM` and `approxResolvent`. -/
theorem cor_weighted {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H}
    {x₀ xstar : H} {σ L D ε : ℝ}
    (hε : 0 < ε) (hFstar : F xstar = 0) (hD : ‖x₀ - xstar‖ ≤ D)
    (hOrac : ∀ k < max 2 (Nat.ceil (32 * L * D / ε)),
      ∀ j < monotoneBatchSchedule (max 2 (Nat.ceil (32 * L * D / ε))) σ ε k,
        IsStochasticOracle P (ξ k j) F_oracle F σ)
    (hSW : ∀ k < max 2 (Nat.ceil (32 * L * D / ε)),
      ∀ j < monotoneBatchSchedule (max 2 (Nat.ceil (32 * L * D / ε))) σ ε k,
        IsSamplewiseMonotoneLipschitz P (ξ k j) F_oracle L)
    (hInd : ProbabilityTheory.iIndepFun
      (fun p : (k' : Fin (max 2 (Nat.ceil (32 * L * D / ε)))) ×
        Fin (monotoneBatchSchedule (max 2 (Nat.ceil (32 * L * D / ε))) σ ε k'.1) ↦
        ξ p.1 p.2) P) :
    let N : ℕ := max 2 (Nat.ceil (32 * L * D / ε))
    let ρ : ℕ → ℝ := fun _ ↦ 1 / (2 * (N : ℝ) ^ 3)
    let α : ℝ := 1 / (2 * L)
    let B : ℕ → ℕ := monotoneBatchSchedule N σ ε
    let T : ℕ → Ω → H → H :=
      fun k ω u ↦ approxResolvent F_oracle (fun j ↦ ξ k j ω) (B k) (ρ k) α u
    let yN : Ω → H := fun ω ↦ T (N - 1) ω (sDualOHM N T x₀ (N - 1) ω)
    ∫ ω, ‖F (yN ω)‖ ^ 2 ∂P ≤ (3 / 4 : ℝ) * ε ^ 2 ∧
      ∫ ω, ‖F (yN ω)‖ ^ 2 ∂P ≤ ε ^ 2 ∧
      ∑ k ∈ Finset.range N, (approxResolventOracleCalls (B k) (ρ k) : ℝ) ≤
        (50 + 48 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ) * Real.log (Real.exp 1 * N) +
          102400 * (σ ^ 2 / ε ^ 2) * (Real.log (Real.exp 1 * N)) ^ 2 ∧
      ∑ k ∈ Finset.range N, (approxResolventOracleCalls (B k) (ρ k) : ℝ) ≤
        2560000 * ((1 + L * D / ε) * (1 + Real.log (1 + L * D / ε)) +
          (σ ^ 2 / ε ^ 2) * (1 + Real.log (1 + L * D / ε)) ^ 2) := by
  intro N ρ α B T yN
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN0 : 0 < N := by omega
  have hB0 : 0 < B 0 := one_le_monotoneBatchSchedule N σ ε 0
  have hσ : 0 ≤ σ := (hOrac 0 hN0 0 hB0).sigma_nonneg
  have hL : 0 < L := (hSW 0 hN0 0 hB0).pos
  have hD_nn : 0 ≤ D := (norm_nonneg (x₀ - xstar)).trans hD
  have hML := mean_monotone_lipschitz_of_samplewise (hOrac 0 hN0 0 hB0) (hSW 0 hN0 0 hB0)
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hαL : α ≤ 1 / L := div_le_div_of_nonneg_left (by norm_num) hL (by linarith)
  have hρ_bd : ∀ k < N, 0 < ρ k ∧ ρ k ≤ 1 := fun _ _ ↦ rho_mem_Ioc hN2
  have hcond := approxResolvent_satisfies_cond (xstar := xstar) hFstar rfl
    (fun k _ ↦ one_le_monotoneBatchSchedule N σ ε k) hρ_bd hOrac hSW hInd
  have houter := cor_outer_monotone hN2 hL hML.1 hML.2 hFstar hα0 hαL hD hcond le_rfl
  dsimp only at houter
  let σSq : ℕ → ℝ := fun k ↦ 6 * α ^ 2 * σ ^ 2 / ((B k : ℝ) + 1)
  let R : ℝ := ∑ k ∈ Finset.range N, ρ k
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hR_eq : R = 1 / (2 * (N : ℝ) ^ 2) := by
    dsimp only [R, ρ]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hR_le : R ≤ 1 / 8 := by
    rw [hR_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hexpR_lt : Real.exp R < 8 / 7 := (Real.exp_le_exp.mpr hR_le).trans_lt exp_one_eighth_lt
  have hR_sum_le :
      R * ∑ k ∈ Finset.range N, σSq k ≤
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2 := by
    rw [hR_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hNk_pos : 0 < (N : ℝ) - k := by
      have : (k : ℝ) < N := by exact_mod_cast hkN
      linarith
    have hNk_le : (N : ℝ) - k ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq_le : ((N : ℝ) - k) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hNk_pos.le hNk_le 2
    have hσSq_nn : 0 ≤ σSq k := by dsimp only [σSq]; positivity
    have hinv_le : 1 / (2 * (N : ℝ) ^ 2) ≤ 1 / (2 * ((N : ℝ) - k) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc (1 / (2 * (N : ℝ) ^ 2)) * σSq k ≤ (1 / (2 * ((N : ℝ) - k) ^ 2)) * σSq k :=
          mul_le_mul_of_nonneg_right hinv_le hσSq_nn
      _ = (1 / 2 : ℝ) * (σSq k / ((N : ℝ) - k) ^ 2) := by
          field_simp [hNk_pos.ne']
  have hσ_sum_eq :
      ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2 =
        6 * α ^ 2 * (σ ^ 2 * ∑ k ∈ Finset.range N,
          1 / (((N : ℝ) - k) ^ 2 * ((B k : ℝ) + 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [σSq]
    rw [div_div, mul_comm ((B k : ℝ) + 1)]
    ring
  have hα_inv_sq : 1 / α ^ 2 = 4 * L ^ 2 := by
    dsimp only [α]; field_simp [hL.ne']; ring
  have htail :
      (30 / α ^ 2) * R * Real.exp R * (D ^ 2 + ∑ k ∈ Finset.range N, σSq k) ≤
        (120 / (7 * α ^ 2)) *
          (D ^ 2 / (N : ℝ) ^ 2 + ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2) := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, σSq k :=
      Finset.sum_nonneg fun _ _ ↦ by dsimp only [σSq]; positivity
    have hRD_nn : 0 ≤ R * (D ^ 2 + ∑ k ∈ Finset.range N, σSq k) :=
      mul_nonneg (by rw [hR_eq]; positivity) (by positivity)
    have hstep1 :
        (30 / α ^ 2) * R * Real.exp R * (D ^ 2 + ∑ k ∈ Finset.range N, σSq k) ≤
          (30 / α ^ 2) * (8 / 7) * (R * D ^ 2 + R * ∑ k ∈ Finset.range N, σSq k) := by
      rw [show (30 / α ^ 2) * R * Real.exp R * (D ^ 2 + ∑ k ∈ Finset.range N, σSq k) =
          (30 / α ^ 2) * Real.exp R * (R * (D ^ 2 + ∑ k ∈ Finset.range N, σSq k)) by ring,
        show (30 / α ^ 2) * (8 / 7) * (R * D ^ 2 + R * ∑ k ∈ Finset.range N, σSq k) =
          (30 / α ^ 2) * (8 / 7) * (R * (D ^ 2 + ∑ k ∈ Finset.range N, σSq k)) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexpR_lt.le (by positivity)) hRD_nn
    have hstep2 :
        (30 / α ^ 2) * (8 / 7) * (R * D ^ 2 + R * ∑ k ∈ Finset.range N, σSq k) ≤
          (30 / α ^ 2) * (8 / 7) * ((1 / 2 : ℝ) * (D ^ 2 / (N : ℝ) ^ 2) +
            (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2) := by
      rw [show R * D ^ 2 = (1 / 2 : ℝ) * (D ^ 2 / (N : ℝ) ^ 2) by rw [hR_eq]; ring]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hR_sum_le _) (by positivity)
    refine hstep1.trans (hstep2.trans_eq (by ring))
  have houter' :
      ∫ ω, ‖F (yN ω)‖ ^ 2 ∂P ≤
        (704 / 7 : ℝ) * (L ^ 2 * D ^ 2 / (N : ℝ) ^ 2) +
          (1728 / 7 : ℝ) * (σ ^ 2 * ∑ k ∈ Finset.range N,
            1 / (((N : ℝ) - k) ^ 2 * ((B k : ℝ) + 1))) := by
    change ∫ ω, ‖F (yN ω)‖ ^ 2 ∂P ≤
        8 * D ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) +
          (24 / α ^ 2) * ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2 +
          (30 / α ^ 2) * R * Real.exp R * (D ^ 2 + ∑ k ∈ Finset.range N, σSq k) at houter
    have hrew :
        8 * D ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) +
            (24 / α ^ 2) * ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2 +
            (120 / (7 * α ^ 2)) *
              (D ^ 2 / (N : ℝ) ^ 2 + ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2) =
          (176 / 7 : ℝ) * (1 / α ^ 2) * (D ^ 2 / (N : ℝ) ^ 2) +
            (288 / 7 : ℝ) * (1 / α ^ 2) *
              ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2 := by
      field_simp [hα0.ne', hN_pos.ne']; ring
    have hcomb : ∫ ω, ‖F (yN ω)‖ ^ 2 ∂P ≤
        (176 / 7 : ℝ) * (1 / α ^ 2) * (D ^ 2 / (N : ℝ) ^ 2) +
          (288 / 7 : ℝ) * (1 / α ^ 2) * ∑ k ∈ Finset.range N, σSq k / ((N : ℝ) - k) ^ 2 := by
      linarith [houter, htail, hrew]
    rw [hσ_sum_eq] at hcomb
    have h1 : (176 / 7 : ℝ) * (1 / α ^ 2) * (D ^ 2 / (N : ℝ) ^ 2) =
        (704 / 7 : ℝ) * (L ^ 2 * D ^ 2 / (N : ℝ) ^ 2) := by rw [hα_inv_sq]; ring
    have h2 : (288 / 7 : ℝ) * (1 / α ^ 2) * (6 * α ^ 2 * (σ ^ 2 * ∑ k ∈ Finset.range N,
        1 / (((N : ℝ) - k) ^ 2 * ((B k : ℝ) + 1)))) =
        (1728 / 7 : ℝ) * (σ ^ 2 * ∑ k ∈ Finset.range N,
          1 / (((N : ℝ) - k) ^ 2 * ((B k : ℝ) + 1))) := by field_simp [hα0.ne']; ring
    rwa [h1, h2] at hcomb
  have hLDN : L ^ 2 * D ^ 2 / (N : ℝ) ^ 2 ≤ ε ^ 2 / 1024 := by
    have hceil_le : 32 * L * D / ε ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (32 * L * D / ε)))
    have hLD_le : L * D / N ≤ ε / 32 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num)]
      linarith [(div_le_iff₀ hε).mp hceil_le]
    calc L ^ 2 * D ^ 2 / (N : ℝ) ^ 2 = (L * D / (N : ℝ)) ^ 2 := by ring
      _ ≤ (ε / 32) ^ 2 := pow_le_pow_left₀ (by positivity) hLD_le 2
      _ = ε ^ 2 / 1024 := by ring
  have hvar := monotoneBatchSchedule_variance_le (σ := σ) (ε := ε) hN2 hσ hε
  have hvar_nn :
      0 ≤ σ ^ 2 * ∑ k ∈ Finset.range N, 1 / (((N : ℝ) - k) ^ 2 * ((B k : ℝ) + 1)) := by
    positivity
  have h34 : ∫ ω, ‖F (yN ω)‖ ^ 2 ∂P ≤ (3 / 4 : ℝ) * ε ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ L ^ 2 * D ^ 2 / (N : ℝ) ^ 2 by positivity]
  refine ⟨h34, by nlinarith [sq_nonneg ε], ?_, ?_⟩
  · simpa only [ρ, B] using totalOracleCalls_monotoneBatchSchedule_le σ hN2 hε
  · simpa only [N, ρ, B] using totalOracleCalls_monotoneBatchSchedule_uniform_le σ hL hD_nn hε

/-- First-moment operator-norm convergence `E[‖F(yN)‖] ≤ ε` for `cor_weighted`. -/
theorem cor_weighted_norm {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H}
    {x₀ xstar : H} {σ L D ε : ℝ}
    (hε : 0 < ε) (hFstar : F xstar = 0) (hD : ‖x₀ - xstar‖ ≤ D)
    (hOrac : ∀ k < max 2 (Nat.ceil (32 * L * D / ε)),
      ∀ j < monotoneBatchSchedule (max 2 (Nat.ceil (32 * L * D / ε))) σ ε k,
        IsStochasticOracle P (ξ k j) F_oracle F σ)
    (hSW : ∀ k < max 2 (Nat.ceil (32 * L * D / ε)),
      ∀ j < monotoneBatchSchedule (max 2 (Nat.ceil (32 * L * D / ε))) σ ε k,
        IsSamplewiseMonotoneLipschitz P (ξ k j) F_oracle L)
    (hInd : ProbabilityTheory.iIndepFun
      (fun p : (k' : Fin (max 2 (Nat.ceil (32 * L * D / ε)))) ×
        Fin (monotoneBatchSchedule (max 2 (Nat.ceil (32 * L * D / ε))) σ ε k'.1) ↦
        ξ p.1 p.2) P) :
    let N : ℕ := max 2 (Nat.ceil (32 * L * D / ε))
    let ρ : ℕ → ℝ := fun _ ↦ 1 / (2 * (N : ℝ) ^ 3)
    let α : ℝ := 1 / (2 * L)
    let B : ℕ → ℕ := monotoneBatchSchedule N σ ε
    let T : ℕ → Ω → H → H :=
      fun k ω u ↦ approxResolvent F_oracle (fun j ↦ ξ k j ω) (B k) (ρ k) α u
    let yN : Ω → H := fun ω ↦ T (N - 1) ω (sDualOHM N T x₀ (N - 1) ω)
    ∫ ω, ‖F (yN ω)‖ ∂P ≤ ε := by
  intro N ρ α B T yN
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN0 : 0 < N := by omega
  have hB0 : 0 < B 0 := one_le_monotoneBatchSchedule N σ ε 0
  have hL : 0 < L := (hSW 0 hN0 0 hB0).pos
  have hML := mean_monotone_lipschitz_of_samplewise (hOrac 0 hN0 0 hB0) (hSW 0 hN0 0 hB0)
  have hFmax : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun F) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hML.1 hML.2.continuous
  have hTfix : MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α xstar = xstar :=
    (hFmax.isFixedPt_resolvent_iff (by dsimp only [α]; positivity)).mpr
      (by simpa [MonotoneOperator.zeroSet_ofFun] using hFstar)
  have hcond := approxResolvent_satisfies_cond (xstar := xstar) hFstar rfl
    (fun k _ ↦ one_le_monotoneBatchSchedule N σ ε k) (fun _ _ ↦ rho_mem_Ioc hN2)
    hOrac hSW hInd
  have hx_meas : Measurable (sDualOHM N T x₀ (N - 1)) :=
    (measurable_sDualOHM fun i hi ↦
      hcond.jointly_meas i (lt_of_lt_of_le hi (by omega))).mono
      (iSup₂_le fun i hi ↦ hcond.hm_le i (lt_of_lt_of_le hi (by omega))) le_rfl
  have hy_meas : Measurable yN := by
    have hT_meas : Measurable (Function.uncurry (T (N - 1))) :=
      (hcond.jointly_meas (N - 1) (by omega)).mono
        (MeasurableSpace.prod_mono (hcond.hm_le (N - 1) (by omega)) le_rfl) le_rfl
    exact hT_meas.comp (measurable_id.prodMk hx_meas)
  have hy_lp : MemLp yN 2 P :=
    memLp_sDualOHM_T_local hN2 hTfix hcond (by omega) (by omega)
  have hFy_lp : MemLp (fun ω ↦ F (yN ω)) 2 P := by
    have hF_meas : Measurable (fun ω ↦ F (yN ω)) := hML.2.continuous.measurable.comp hy_meas
    have hy_sub_lp : MemLp (fun ω ↦ L * ‖yN ω - xstar‖) 2 P :=
      (hy_lp.sub (memLp_const xstar)).norm.const_mul L
    refine hy_sub_lp.mono' hF_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hdist := hML.2.dist_le_mul (yN ω) xstar
    rw [hFstar, dist_zero_right, dist_eq_norm, Real.coe_toNNReal L hL.le] at hdist
    exact hdist
  have hnorm_int : Integrable (fun ω ↦ ‖F (yN ω)‖) P := hFy_lp.norm.integrable one_le_two
  have hsq_int : Integrable (fun ω ↦ ‖F (yN ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hFy_lp.aestronglyMeasurable).mp hFy_lp
  have hint_mono := integral_mono (hnorm_int.const_mul (2 * ε))
    (hsq_int.add (integrable_const (ε ^ 2)))
    (fun ω ↦ by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖F (yN ω)‖ - ε)])
  rw [integral_const_mul] at hint_mono
  have hadd := integral_add hsq_int (integrable_const (ε ^ 2))
  dsimp only [Pi.add_apply] at hadd hint_mono
  rw [hadd, integral_const, probReal_univ, one_smul] at hint_mono
  have hsq_le := (cor_weighted hε hFstar hD hOrac hSW hInd).2.1
  nlinarith

/-- Asymptotic oracle complexity bound as $\varepsilon \to 0^+$ for `0 < L`, `0 < D`, and
arbitrary `σ : ℝ`. -/
theorem cor_weighted_complexity_isBigO {L D : ℝ} (σ : ℝ) (hL : 0 < L) (hD : 0 < D) :
    (fun ε : ℝ ↦
      ∑ k ∈ Finset.range (max 2 (Nat.ceil (32 * L * D / ε))),
        (approxResolventOracleCalls
          (monotoneBatchSchedule (max 2 (Nat.ceil (32 * L * D / ε))) σ ε k)
          (1 / (2 * ((max 2 (Nat.ceil (32 * L * D / ε)) : ℕ) : ℝ) ^ 3)) : ℝ))
      =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦
        (1 + L * D / ε) * Real.log (1 + L * D / ε) +
          (σ ^ 2 / ε ^ 2) * (Real.log (1 + L * D / ε)) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10240000, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < L * D / 2)] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < L * D / 2 := hε.2
  have hX_gt3 : 3 < 1 + L * D / ε := by
    have : 2 < L * D / ε := (lt_div_iff₀ hε_pos).mpr (by linarith)
    linarith
  have hlog_gt1 : 1 < Real.log (1 + L * D / ε) := by
    have : Real.exp 1 < 1 + L * D / ε := lt_trans Real.exp_one_lt_three hX_gt3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (1 + L * D / ε) := Real.log_lt_log (Real.exp_pos 1) this
  have h_unif := totalOracleCalls_monotoneBatchSchedule_uniform_le σ hL hD.le hε_pos
  dsimp only at h_unif
  have h1 : 1 + Real.log (1 + L * D / ε) ≤ 2 * Real.log (1 + L * D / ε) := by linarith
  have h2 : (1 + Real.log (1 + L * D / ε)) ^ 2 ≤ 4 * (Real.log (1 + L * D / ε)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by linarith) h1 2
    linarith
  have h_bound :
      2560000 * ((1 + L * D / ε) * (1 + Real.log (1 + L * D / ε)) +
          (σ ^ 2 / ε ^ 2) * (1 + Real.log (1 + L * D / ε)) ^ 2) ≤
        10240000 * ((1 + L * D / ε) * Real.log (1 + L * D / ε) +
          (σ ^ 2 / ε ^ 2) * (Real.log (1 + L * D / ε)) ^ 2) := by
    have hA : (1 + L * D / ε) * (1 + Real.log (1 + L * D / ε)) ≤
        4 * ((1 + L * D / ε) * Real.log (1 + L * D / ε)) := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + L * D / ε)
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + L * D / ε)
        (by linarith : 0 ≤ Real.log (1 + L * D / ε))]
    have hB : (σ ^ 2 / ε ^ 2) * (1 + Real.log (1 + L * D / ε)) ^ 2 ≤
        4 * ((σ ^ 2 / ε ^ 2) * (Real.log (1 + L * D / ε)) ^ 2) :=
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ σ ^ 2 / ε ^ 2)).trans_eq (by ring)
    linarith
  have hlhs_nn :
      0 ≤ ∑ k ∈ Finset.range (max 2 (Nat.ceil (32 * L * D / ε))),
        (approxResolventOracleCalls
          (monotoneBatchSchedule (max 2 (Nat.ceil (32 * L * D / ε))) σ ε k)
          (1 / (2 * ((max 2 (Nat.ceil (32 * L * D / ε)) : ℕ) : ℝ) ^ 3)) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hrhs_nn :
      0 ≤ (1 + L * D / ε) * Real.log (1 + L * D / ε) +
        (σ ^ 2 / ε ^ 2) * (Real.log (1 + L * D / ε)) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
  exact h_unif.trans h_bound

end MonotoneComplexity

/-! ### Experiment 2: Huber Saddle-Point Problem and Gaussian Oracle -/

section Experiment2

/-- Scalar Huber clipping function $c_\nu(t) = \min\{\nu, \max\{-\nu, t\}\}$. -/
def huberClip (ν t : ℝ) : ℝ :=
  min ν (max (-ν) t)

/-- Definitional unfolding of `huberClip`. -/
theorem huberClip_def (ν t : ℝ) : huberClip ν t = min ν (max (-ν) t) :=
  rfl

/-- `huberClip ν 0 = 0` when `0 ≤ ν`. -/
theorem huberClip_zero {ν : ℝ} (hν : 0 ≤ ν) : huberClip ν 0 = 0 := by
  rw [huberClip_def, max_eq_right (by linarith), min_eq_right hν]

/-- Monotonicity of `huberClip ν`. -/
theorem huberClip_monotone (ν : ℝ) : Monotone (huberClip ν) := fun _ _ hst ↦
  min_le_min_left ν (max_le_max_left (-ν) hst)

/-- Sign-compatibility `(huberClip ν s - huberClip ν t) * (s - t) ≥ 0`. -/
theorem huberClip_mul_sub_nonneg (ν s t : ℝ) :
    0 ≤ (huberClip ν s - huberClip ν t) * (s - t) := by
  rcases le_total s t with hst | hts
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (huberClip_monotone ν hst))
      (sub_nonpos.mpr hst)
  · exact mul_nonneg (sub_nonneg.mpr (huberClip_monotone ν hts)) (sub_nonneg.mpr hts)

/-- Nonexpansiveness of `huberClip ν`: `(huberClip ν s - huberClip ν t)^2 ≤ (s - t)^2`. -/
theorem huberClip_sub_sq_le (ν s t : ℝ) :
    (huberClip ν s - huberClip ν t) ^ 2 ≤ (s - t) ^ 2 := by
  have aux : ∀ a b : ℝ, a ≤ b → huberClip ν b - huberClip ν a ≤ b - a := by
    intro a b hab
    dsimp only [huberClip]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rcases le_total s t with hst | hts
  · have h0 : 0 ≤ huberClip ν t - huberClip ν s := sub_nonneg.mpr (huberClip_monotone ν hst)
    calc (huberClip ν s - huberClip ν t) ^ 2 = (huberClip ν t - huberClip ν s) ^ 2 := by ring
      _ ≤ (t - s) ^ 2 := pow_le_pow_left₀ h0 (aux s t hst) 2
      _ = (s - t) ^ 2 := by ring
  · have h0 : 0 ≤ huberClip ν s - huberClip ν t := sub_nonneg.mpr (huberClip_monotone ν hts)
    exact pow_le_pow_left₀ h0 (aux t s hts) 2

/-- Huber minimax saddle operator on $\mathbb{R}^{2m}$:
$(x^{(1)}, x^{(2)}) \mapsto \bigl((1-\delta) c_\nu(x^{(1)}) + \delta x^{(2)},\;
(1-\delta) c_\nu(x^{(2)}) - \delta x^{(1)}\bigr)$. -/
noncomputable def huberSaddle (m : ℕ) (δ ν : ℝ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.toLp 2 fun k : Fin (2 * m) ↦
    if hk : k.1 < m then
      (1 - δ) * huberClip ν (x k) + δ * x ⟨k.1 + m, by omega⟩
    else
      (1 - δ) * huberClip ν (x k) - δ * x ⟨k.1 - m, by omega⟩

/-- Definitional unfolding of `huberSaddle`. -/
theorem huberSaddle_def (m : ℕ) (δ ν : ℝ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    huberSaddle m δ ν x = WithLp.toLp 2 fun k : Fin (2 * m) ↦
      if hk : k.1 < m then
        (1 - δ) * huberClip ν (x k) + δ * x ⟨k.1 + m, by omega⟩
      else
        (1 - δ) * huberClip ν (x k) - δ * x ⟨k.1 - m, by omega⟩ :=
  rfl

/-- Coordinatewise evaluation of `huberSaddle`. -/
@[simp, grind =]
theorem huberSaddle_apply (m : ℕ) (δ ν : ℝ) (x : EuclideanSpace ℝ (Fin (2 * m)))
    (k : Fin (2 * m)) :
    huberSaddle m δ ν x k =
      if hk : k.1 < m then
        (1 - δ) * huberClip ν (x k) + δ * x ⟨k.1 + m, by omega⟩
      else
        (1 - δ) * huberClip ν (x k) - δ * x ⟨k.1 - m, by omega⟩ :=
  rfl

/-- First-block coordinate evaluation of `huberSaddle` (`k.1 < m`). -/
theorem huberSaddle_apply_lt (m : ℕ) (δ ν : ℝ) (x : EuclideanSpace ℝ (Fin (2 * m)))
    {k : Fin (2 * m)} (hk : k.1 < m) :
    huberSaddle m δ ν x k = (1 - δ) * huberClip ν (x k) + δ * x ⟨k.1 + m, by omega⟩ := by
  simp [hk]

/-- Second-block coordinate evaluation of `huberSaddle` (`m ≤ k.1`). -/
theorem huberSaddle_apply_ge (m : ℕ) (δ ν : ℝ) (x : EuclideanSpace ℝ (Fin (2 * m)))
    {k : Fin (2 * m)} (hk : m ≤ k.1) :
    huberSaddle m δ ν x k = (1 - δ) * huberClip ν (x k) - δ * x ⟨k.1 - m, by omega⟩ := by
  simp [Nat.not_lt.mpr hk]

private lemma sum_fin_two_mul_eq {m : ℕ} (f : Fin (2 * m) → ℝ) :
    ∑ k : Fin (2 * m), f k =
      ∑ i : Fin m, (f ⟨i.1, by omega⟩ + f ⟨i.1 + m, by omega⟩) := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨i.1 + m, by omega⟩)
      invFun := fun k ↦ if hk : k.1 < m then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - m, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl i => simp [i.2]
        | inr i =>
            have hnot : ¬ (i.1 + m < m) := by omega
            simp only [Sum.elim_inr, hnot, ↓reduceDIte]
            congr 1; ext; simp
      right_inv := fun k ↦ by
        by_cases hk : k.1 < m
        · simp [hk]
        · ext; simp [hk]; omega }
  rw [← Fintype.sum_equiv e (fun s ↦ f (e s)) f fun _ ↦ rfl, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  rfl

/-- Zero is a root of `huberSaddle m δ ν` when `0 ≤ ν`. -/
theorem huberSaddle_zero (m : ℕ) (δ : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    huberSaddle m δ ν 0 = 0 := by
  ext k
  by_cases hk : k.1 < m
  · simp [hk, huberClip_zero hν]
  · simp [hk, huberClip_zero hν]

/-- Monotonicity of `huberSaddle m δ ν` for `δ < 1`. -/
theorem huberSaddle_isMonotoneOperator (m : ℕ) {δ : ℝ} (ν : ℝ) (hδ1 : δ < 1) :
    IsMonotoneOperator (huberSaddle m δ ν) := by
  intro x y
  rw [PiLp.inner_apply]
  have hrew :
      ∑ k : Fin (2 * m), ⟪(huberSaddle m δ ν x - huberSaddle m δ ν y) k, (x - y) k⟫_ℝ =
        ∑ i : Fin m, (1 - δ) *
          ((huberClip ν (x ⟨i.1, by omega⟩) - huberClip ν (y ⟨i.1, by omega⟩)) *
            (x ⟨i.1, by omega⟩ - y ⟨i.1, by omega⟩) +
           (huberClip ν (x ⟨i.1 + m, by omega⟩) - huberClip ν (y ⟨i.1 + m, by omega⟩)) *
            (x ⟨i.1 + m, by omega⟩ - y ⟨i.1 + m, by omega⟩)) := by
    rw [sum_fin_two_mul_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : (⟨i.1, by omega⟩ : Fin (2 * m)).1 < m := i.2
    have hi2 : m ≤ (⟨i.1 + m, by omega⟩ : Fin (2 * m)).1 := by dsimp; omega
    have hidx : (⟨(i.1 + m) - m, by omega⟩ : Fin (2 * m)) = ⟨i.1, by omega⟩ := Fin.ext (by simp)
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      huberSaddle_apply_lt m δ ν _ hi1, huberSaddle_apply_ge m δ ν _ hi2, hidx]
    ring
  rw [hrew]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith) (add_nonneg
    (huberClip_mul_sub_nonneg ν _ _) (huberClip_mul_sub_nonneg ν _ _))

/-- `1`-Lipschitz continuity of `huberSaddle m δ ν` for `0 < δ < 1`. -/
theorem huberSaddle_lipschitzWith_one (m : ℕ) {δ : ℝ} (ν : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    LipschitzWith 1 (huberSaddle m δ ν) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    sum_fin_two_mul_eq, sum_fin_two_mul_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi1 : (⟨i.1, by omega⟩ : Fin (2 * m)).1 < m := i.2
  have hi2 : m ≤ (⟨i.1 + m, by omega⟩ : Fin (2 * m)).1 := by dsimp; omega
  have hidx : (⟨(i.1 + m) - m, by omega⟩ : Fin (2 * m)) = ⟨i.1, by omega⟩ := Fin.ext (by simp)
  simp only [PiLp.sub_apply, huberSaddle_apply_lt m δ ν _ hi1, huberSaddle_apply_ge m δ ν _ hi2,
    hidx]
  let g₁ := huberClip ν (x ⟨i.1, by omega⟩) - huberClip ν (y ⟨i.1, by omega⟩)
  let g₂ := huberClip ν (x ⟨i.1 + m, by omega⟩) - huberClip ν (y ⟨i.1 + m, by omega⟩)
  let d₁ := x ⟨i.1, by omega⟩ - y ⟨i.1, by omega⟩
  let d₂ := x ⟨i.1 + m, by omega⟩ - y ⟨i.1 + m, by omega⟩
  rw [show (((1 - δ) * huberClip ν (x ⟨i.1, by omega⟩) + δ * x ⟨i.1 + m, by omega⟩ -
        ((1 - δ) * huberClip ν (y ⟨i.1, by omega⟩) + δ * y ⟨i.1 + m, by omega⟩)) ^ 2 +
      ((1 - δ) * huberClip ν (x ⟨i.1 + m, by omega⟩) - δ * x ⟨i.1, by omega⟩ -
        ((1 - δ) * huberClip ν (y ⟨i.1 + m, by omega⟩) - δ * y ⟨i.1, by omega⟩)) ^ 2) =
      (1 - δ) * (g₁ ^ 2 + g₂ ^ 2) + δ * (d₁ ^ 2 + d₂ ^ 2) -
        δ * (1 - δ) * ((g₁ - d₂) ^ 2 + (g₂ + d₁) ^ 2) by dsimp only [g₁, g₂, d₁, d₂]; ring]
  have hrem : 0 ≤ δ * (1 - δ) * ((g₁ - d₂) ^ 2 + (g₂ + d₁) ^ 2) := by positivity
  have hg1 : g₁ ^ 2 ≤ d₁ ^ 2 := huberClip_sub_sq_le ν _ _
  have hg2 : g₂ ^ 2 ≤ d₂ ^ 2 := huberClip_sub_sq_le ν _ _
  nlinarith

/-- Non-cocoercivity of `huberSaddle m δ ν` for `1 ≤ m`, `0 < δ`, `0 ≤ ν`:
no `β > 0` makes `huberSaddle m δ ν` `β`-cocoercive. -/
theorem huberSaddle_not_isCocoercive {m : ℕ} (hm : 1 ≤ m) {δ ν : ℝ}
    (hδ0 : 0 < δ) (hν : 0 ≤ ν) :
    ∀ β > 0, ¬ IsCocoercive β (huberSaddle m δ ν) := by
  intro β hβ hc
  let x : EuclideanSpace ℝ (Fin (2 * m)) :=
    WithLp.toLp 2 fun k : Fin (2 * m) ↦ if k.1 = 0 then ν else 0
  let y : EuclideanSpace ℝ (Fin (2 * m)) :=
    WithLp.toLp 2 fun k : Fin (2 * m) ↦ if k.1 = 0 then ν + 1 else 0
  have hx_at : ∀ i : Fin (2 * m), x i = if i.1 = 0 then ν else 0 := fun _ ↦ rfl
  have hy_at : ∀ i : Fin (2 * m), y i = if i.1 = 0 then ν + 1 else 0 := fun _ ↦ rfl
  have hcoco := hc x y
  have hinner : ⟪huberSaddle m δ ν x - huberSaddle m δ ν y, x - y⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk0 : k.1 = 0
    · have hkm : k.1 < m := by omega
      have hkx : x k = ν := by rw [hx_at, ite_eq_left_iff]; intro h; exact absurd hk0 h
      have hky : y k = ν + 1 := by rw [hy_at, ite_eq_left_iff]; intro h; exact absurd hk0 h
      have hpx : x ⟨k.1 + m, by omega⟩ = 0 := by
        rw [hx_at, ite_eq_right_iff]; intro h; exfalso; dsimp at h; omega
      have hpy : y ⟨k.1 + m, by omega⟩ = 0 := by
        rw [hy_at, ite_eq_right_iff]; intro h; exfalso; dsimp at h; omega
      have hc1 : huberClip ν ν = ν := by
        rw [huberClip_def, max_eq_right (by linarith), min_self]
      have hc2 : huberClip ν (ν + 1) = ν := by
        rw [huberClip_def, max_eq_right (by linarith), min_eq_left (by linarith)]
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
        huberSaddle_apply_lt m δ ν _ hkm, hkx, hky, hpx, hpy, hc1, hc2]
      ring
    · have hdiff : (x - y) k = 0 := by
        dsimp only [x, y]; simp [PiLp.sub_apply, hk0]
      simp [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hdiff]
  have hnorm_ge : δ ^ 2 ≤ ‖huberSaddle m δ ν x - huberSaddle m δ ν y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm_m :
        ((huberSaddle m δ ν x - huberSaddle m δ ν y) ⟨m, by omega⟩) ^ 2 = δ ^ 2 := by
      have hm_ge : m ≤ (⟨m, by omega⟩ : Fin (2 * m)).1 := le_rfl
      have hmx : x ⟨m, by omega⟩ = 0 := by
        rw [hx_at, ite_eq_right_iff]; intro h; exfalso; dsimp at h; omega
      have hmy : y ⟨m, by omega⟩ = 0 := by
        rw [hy_at, ite_eq_right_iff]; intro h; exfalso; dsimp at h; omega
      have h0x : x ⟨(⟨m, by omega⟩ : Fin (2 * m)).1 - m, by omega⟩ = ν := by
        rw [hx_at, ite_eq_left_iff]; intro h; exfalso; apply h; simp
      have h0y : y ⟨(⟨m, by omega⟩ : Fin (2 * m)).1 - m, by omega⟩ = ν + 1 := by
        rw [hy_at, ite_eq_left_iff]; intro h; exfalso; apply h; simp
      simp only [PiLp.sub_apply, huberSaddle_apply_ge m δ ν _ hm_ge, hmx, hmy, h0x, h0y,
        huberClip_zero hν]
      ring
    calc δ ^ 2 = ((huberSaddle m δ ν x - huberSaddle m δ ν y) ⟨m, by omega⟩) ^ 2 :=
          hterm_m.symm
      _ ≤ ∑ k : Fin (2 * m), ((huberSaddle m δ ν x - huberSaddle m δ ν y) k) ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hpos : 0 < β * δ ^ 2 := mul_pos hβ (sq_pos_of_pos hδ0)
  nlinarith

/-- Single-draw isotropic Gaussian noise distribution
$\mathcal{N}(0, (\sigma^2 / (2m)) I_{2m})$ on $\mathbb{R}^{2m}$. -/
noncomputable def huberSingleNoiseMeasure (m : ℕ) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin (2 * m))) :=
  (stdGaussian (EuclideanSpace ℝ (Fin (2 * m)))).map (fun z ↦ (σ / Real.sqrt (2 * m)) • z)

/-- Probability-measure instance for `huberSingleNoiseMeasure m σ`. -/
instance isProbabilityMeasure_huberSingleNoiseMeasure (m : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (huberSingleNoiseMeasure m σ) := by
  dsimp only [huberSingleNoiseMeasure]; infer_instance

/-- Countable product probability measure on `(ℕ × ℕ) → EuclideanSpace ℝ (Fin (2 * m))`
generating i.i.d. isotropic Gaussian noises `ω (k, j)` for all outer and inner indices. -/
noncomputable def huberOracleMeasure (m : ℕ) (σ : ℝ) :
    Measure ((ℕ × ℕ) → EuclideanSpace ℝ (Fin (2 * m))) :=
  Measure.infinitePi (fun _ : ℕ × ℕ ↦ huberSingleNoiseMeasure m σ)

/-- Probability-measure instance for `huberOracleMeasure m σ`. -/
instance isProbabilityMeasure_huberOracleMeasure (m : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (huberOracleMeasure m σ) := by
  dsimp only [huberOracleMeasure]; infer_instance

private lemma integral_norm_sq_stdGaussian (n : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = n := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hsq : ∀ z : EuclideanSpace ℝ (Fin n),
      ‖z‖ ^ 2 = ∑ i : Fin n, ⟪b i, z⟫_ℝ ^ 2 := fun z ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.basisFun_inner]
  simp_rw [hsq]
  have hint : ∀ i ∈ Finset.univ, Integrable (fun z ↦ ⟪b i, z⟫_ℝ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := fun i _ ↦ by
    have hmem := TauCeti.Probability.memLp_inner_stdGaussian (b i) 2 (by simp)
    have hnorm := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    refine hnorm.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum Finset.univ hint]
  have hterm : ∀ i : Fin n,
      ∫ z, ⟪b i, z⟫_ℝ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 1 := fun i ↦ by
    rw [TauCeti.Probability.integral_sq_inner_stdGaussian (b i),
      b.orthonormal.norm_eq_one i, one_pow]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Verification of `IsStochasticOracle` for the additive Gaussian Huber saddle oracle
`F(x; z) = huberSaddle m δ ν x + z` on `huberOracleMeasure m σ`. -/
theorem huberOracle_isStochasticOracle {m : ℕ} (hm : 1 ≤ m) (δ ν : ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) (k j : ℕ) :
    IsStochasticOracle (huberOracleMeasure m σ)
      (fun ω : (ℕ × ℕ) → EuclideanSpace ℝ (Fin (2 * m)) ↦ ω (k, j))
      (fun z x ↦ huberSaddle m δ ν x + z) (huberSaddle m δ ν) σ := by
  let E := EuclideanSpace ℝ (Fin (2 * m))
  let c : ℝ := σ / Real.sqrt (2 * m)
  have hξ_meas : Measurable (fun ω : (ℕ × ℕ) → E ↦ ω (k, j)) := measurable_pi_apply (k, j)
  have hmap_eval : (huberOracleMeasure m σ).map (fun ω ↦ ω (k, j)) =
      huberSingleNoiseMeasure m σ :=
    Measure.infinitePi_map_eval (fun _ : ℕ × ℕ ↦ huberSingleNoiseMeasure m σ) (k, j)
  have hcont_huber : Continuous (huberSaddle m δ ν) := by
    have heq : huberSaddle m δ ν = fun x ↦ WithLp.toLp 2 fun i : Fin (2 * m) ↦
        if hi : i.1 < m then (1 - δ) * huberClip ν (x i) + δ * x ⟨i.1 + m, by omega⟩
        else (1 - δ) * huberClip ν (x i) - δ * x ⟨i.1 - m, by omega⟩ :=
      funext (huberSaddle_def m δ ν)
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (2 * m) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have hclip_cont : Continuous (huberClip ν) :=
      continuous_const.min (continuous_const.max continuous_id)
    by_cases hi : i.1 < m
    · simp only [hi, ↓reduceDIte]
      exact (continuous_const.mul (hclip_cont.comp (PiLp.continuous_apply 2 _ i))).add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin (2 * m) ↦ ℝ)
          ⟨i.1 + m, by omega⟩))
    · simp only [hi, ↓reduceDIte]
      exact (continuous_const.mul (hclip_cont.comp (PiLp.continuous_apply 2 _ i))).sub
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin (2 * m) ↦ ℝ)
          ⟨i.1 - m, by omega⟩))
  have h_id_lp_single : MemLp (id : E → E) 2 (huberSingleNoiseMeasure m σ) := by
    dsimp only [huberSingleNoiseMeasure]
    rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    exact (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_smul c
  have hξ_lp : MemLp (fun ω : (ℕ × ℕ) → E ↦ ω (k, j)) 2 (huberOracleMeasure m σ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hξ_meas.aemeasurable).mp
      (hmap_eval.symm ▸ h_id_lp_single)
  have h_noise_int : ∫ ω : (ℕ × ℕ) → E, ω (k, j) ∂(huberOracleMeasure m σ) = 0 := by
    calc ∫ ω, ω (k, j) ∂(huberOracleMeasure m σ)
        = ∫ y, y ∂((huberOracleMeasure m σ).map (fun ω ↦ ω (k, j))) :=
          (integral_map hξ_meas.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ y, y ∂(huberSingleNoiseMeasure m σ) := by rw [hmap_eval]
      _ = ∫ z, c • z ∂(stdGaussian E) := by
          dsimp only [huberSingleNoiseMeasure]
          exact integral_map (by fun_prop) (by fun_prop)
      _ = c • ∫ z, z ∂(stdGaussian E) := integral_smul c (id : E → E)
      _ = 0 := by rw [integral_id_stdGaussian, smul_zero]
  have h_noise_sq :
      ∫ ω : (ℕ × ℕ) → E, ‖ω (k, j)‖ ^ 2 ∂(huberOracleMeasure m σ) = σ ^ 2 := by
    have h2m_pos : (0 : ℝ) < 2 * m := by exact_mod_cast (by omega : 0 < 2 * m)
    have hcont_nsq : Continuous fun y : E ↦ ‖y‖ ^ 2 := continuous_norm.pow 2
    calc ∫ ω, ‖ω (k, j)‖ ^ 2 ∂(huberOracleMeasure m σ)
        = ∫ y : E, ‖y‖ ^ 2 ∂((huberOracleMeasure m σ).map (fun ω ↦ ω (k, j))) :=
          (integral_map hξ_meas.aemeasurable hcont_nsq.aestronglyMeasurable).symm
      _ = ∫ y : E, ‖y‖ ^ 2 ∂(huberSingleNoiseMeasure m σ) := by rw [hmap_eval]
      _ = ∫ z : E, ‖c • z‖ ^ 2 ∂(stdGaussian E) := by
          dsimp only [huberSingleNoiseMeasure]
          exact integral_map (by fun_prop) hcont_nsq.aestronglyMeasurable
      _ = ∫ z : E, c ^ 2 * ‖z‖ ^ 2 ∂(stdGaussian E) := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      _ = c ^ 2 * ∫ z : E, ‖z‖ ^ 2 ∂(stdGaussian E) := integral_const_mul _ _
      _ = c ^ 2 * (2 * m : ℕ) := by rw [integral_norm_sq_stdGaussian (2 * m)]
      _ = σ ^ 2 := by
          dsimp only [c]
          rw [Nat.cast_mul, Nat.cast_ofNat, div_pow, Real.sq_sqrt h2m_pos.le]
          field_simp [h2m_pos.ne']
  refine
    { sigma_nonneg := hσ
      meas_ξ := hξ_meas
      jointly_meas := ((hcont_huber.comp continuous_snd).add continuous_fst).measurable
      memLp_oracle := fun x ↦ (memLp_const (huberSaddle m δ ν x)).add hξ_lp
      unbiased := fun x ↦ by
        have hadd := integral_add (integrable_const (huberSaddle m δ ν x))
          (hξ_lp.integrable one_le_two)
        rw [hadd, integral_const, probReal_univ, one_smul, h_noise_int, add_zero]
      var_le := fun x ↦ by
        simp only [add_sub_cancel_left]
        exact h_noise_sq.le }

/-- Verification of `IsSamplewiseMonotoneLipschitz` with constant `L = 1` for the additive
Gaussian Huber saddle oracle (`0 < δ < 1`). -/
theorem huberOracle_isSamplewiseMonotoneLipschitz {m : ℕ} {δ : ℝ} (ν : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (σ : ℝ) (k j : ℕ) :
    IsSamplewiseMonotoneLipschitz (huberOracleMeasure m σ)
      (fun ω : (ℕ × ℕ) → EuclideanSpace ℝ (Fin (2 * m)) ↦ ω (k, j))
      (fun z x ↦ huberSaddle m δ ν x + z) 1 := by
  refine ⟨zero_lt_one, Eventually.of_forall fun ω ↦ ⟨?_, ?_⟩⟩
  · intro x y
    have hsub : (huberSaddle m δ ν x + ω (k, j)) - (huberSaddle m δ ν y + ω (k, j)) =
        huberSaddle m δ ν x - huberSaddle m δ ν y := by abel
    rw [hsub]
    exact huberSaddle_isMonotoneOperator m ν hδ1 x y
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hdist : dist (huberSaddle m δ ν x + ω (k, j)) (huberSaddle m δ ν y + ω (k, j)) =
        dist (huberSaddle m δ ν x) (huberSaddle m δ ν y) := by
      simp [dist_eq_norm]
    rw [hdist]
    simpa only [Real.toNNReal_one] using (huberSaddle_lipschitzWith_one m ν hδ0 hδ1).dist_le_mul x y

/-- Joint independence of all stochastic noise draws `(k', j') ↦ ω (k'.1, j'.1)` under
`huberOracleMeasure m σ`. -/
theorem huberOracle_iIndepFun (m : ℕ) (σ : ℝ) (N : ℕ) (B : ℕ → ℕ) :
    ProbabilityTheory.iIndepFun
      (fun p : (k' : Fin N) × Fin (B k') ↦
        fun ω : (ℕ × ℕ) → EuclideanSpace ℝ (Fin (2 * m)) ↦ ω (p.1.1, p.2.1))
      (huberOracleMeasure m σ) := by
  have hind : ProbabilityTheory.iIndepFun
      (fun (i : ℕ × ℕ) (ω : (ℕ × ℕ) → EuclideanSpace ℝ (Fin (2 * m))) ↦ ω i)
      (huberOracleMeasure m σ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  refine hind.precomp (g := fun p : (k' : Fin N) × Fin (B k') ↦ (p.1.1, p.2.1)) ?_
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hp
  simp only [Prod.mk.injEq] at hp
  have hk : k₁ = k₂ := Fin.ext hp.1
  subst hk
  congr 1
  exact Fin.ext hp.2

/-- Properties of the Huber minimax operator (`m = 512`, `2m = 1024`, `δ = 0.01`,
`ν = 5 × 10⁻⁵`): root at zero, monotonicity, `1`-Lipschitzness, and failure of cocoercivity. -/
theorem exp2_huberSaddle_properties :
    let F := huberSaddle 512 (0.01 : ℝ) (5e-5 : ℝ)
    F 0 = 0 ∧ IsMonotoneOperator F ∧ LipschitzWith 1 F ∧ ∀ β > 0, ¬ IsCocoercive β F := by
  intro F
  have hδ0 : (0 : ℝ) < 0.01 := by norm_num
  have hδ1 : (0.01 : ℝ) < 1 := by norm_num
  have hν : (0 : ℝ) ≤ 5e-5 := by norm_num
  exact ⟨huberSaddle_zero 512 0.01 hν, huberSaddle_isMonotoneOperator 512 5e-5 hδ1,
    huberSaddle_lipschitzWith_one 512 5e-5 hδ0 hδ1,
    huberSaddle_not_isCocoercive (by norm_num) hδ0 hν⟩

/-- Concrete instantiation of `cor_weighted` for `huberSaddle` with dimension `2 * 512 = 1024`,
`δ = 0.01`, `ν = 5 × 10⁻⁵`, Gaussian noise `σ = 0.032`, and initial vector `‖x₀‖ ≤ 1`. -/
theorem exp2_cor_weighted {x₀ : EuclideanSpace ℝ (Fin (2 * 512))} (hx₀ : ‖x₀‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    let F := huberSaddle 512 (0.01 : ℝ) (5e-5 : ℝ)
    let F_oracle := fun z x ↦ F x + z
    let P := huberOracleMeasure 512 (0.032 : ℝ)
    let ξ : ℕ → ℕ → ((ℕ × ℕ) → EuclideanSpace ℝ (Fin (2 * 512))) →
        EuclideanSpace ℝ (Fin (2 * 512)) := fun k j ω ↦ ω (k, j)
    let N : ℕ := max 2 (Nat.ceil (32 * 1 * 1 / ε))
    let ρ : ℕ → ℝ := fun _ ↦ 1 / (2 * (N : ℝ) ^ 3)
    let α : ℝ := 1 / (2 * (1 : ℝ))
    let B : ℕ → ℕ := monotoneBatchSchedule N (0.032 : ℝ) ε
    let T := fun k ω u ↦ approxResolvent F_oracle (fun j ↦ ξ k j ω) (B k) (ρ k) α u
    let yN := fun ω ↦ T (N - 1) ω (sDualOHM N T x₀ (N - 1) ω)
    ∫ ω, ‖F (yN ω)‖ ^ 2 ∂P ≤ (3 / 4 : ℝ) * ε ^ 2 ∧
      ∫ ω, ‖F (yN ω)‖ ^ 2 ∂P ≤ ε ^ 2 ∧
      ∑ k ∈ Finset.range N, (approxResolventOracleCalls (B k) (ρ k) : ℝ) ≤
        (50 + 48 * Real.sqrt (Real.exp 1) / Real.log 2) * (N : ℝ) * Real.log (Real.exp 1 * N) +
          102400 * ((0.032 : ℝ) ^ 2 / ε ^ 2) * (Real.log (Real.exp 1 * N)) ^ 2 ∧
      ∑ k ∈ Finset.range N, (approxResolventOracleCalls (B k) (ρ k) : ℝ) ≤
        2560000 * ((1 + 1 * 1 / ε) * (1 + Real.log (1 + 1 * 1 / ε)) +
          ((0.032 : ℝ) ^ 2 / ε ^ 2) * (1 + Real.log (1 + 1 * 1 / ε)) ^ 2) := by
  intro F F_oracle P ξ N ρ α B T yN
  have hm : 1 ≤ 512 := by norm_num
  have hδ0 : (0 : ℝ) < 0.01 := by norm_num
  have hδ1 : (0.01 : ℝ) < 1 := by norm_num
  have hν : (0 : ℝ) ≤ 5e-5 := by norm_num
  have hσ : (0 : ℝ) ≤ 0.032 := by norm_num
  have hF0 : F 0 = 0 := huberSaddle_zero 512 0.01 hν
  have hD : ‖x₀ - 0‖ ≤ (1 : ℝ) := by simpa only [sub_zero] using hx₀
  exact cor_weighted (P := P) (ξ := ξ) (F_oracle := F_oracle) (F := F)
    (x₀ := x₀) (xstar := 0) (σ := (0.032 : ℝ)) (L := 1) (D := 1) (ε := ε)
    hε hF0 hD
    (fun k _ j _ ↦ huberOracle_isStochasticOracle hm 0.01 5e-5 hσ k j)
    (fun k _ j _ ↦ huberOracle_isSamplewiseMonotoneLipschitz 5e-5 hδ0 hδ1 0.032 k j)
    (huberOracle_iIndepFun 512 0.032 N B)

end Experiment2

end Papers.arxiv_2609_36033
