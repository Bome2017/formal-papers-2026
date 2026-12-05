module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meisam Mohammady, "A Nonlinear Deficiency
   Identity for the Riemann Zeta Function with Optimal Approximation Rates", arXiv:2604.16530
   (v3), https://arxiv.org/abs/2604.16530. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Core Definitions for the Riemann Zeta Deficiency Framework

This module defines the real Riemann zeta restriction, Dirichlet partial sums, series tails,
finite and asymptotic deficiency functionals, raw and bias-corrected deficiency estimators,
convergence rate exponents, and the balancing base threshold, together with their basic algebraic,
positivity, monotonicity, and limit APIs.

## Main declarations

- `Papers.«arxiv-2604.16530».zetaReal`: real part `(riemannZeta s).re` of the Riemann zeta
  function at real argument `s`.
- `Papers.«arxiv-2604.16530».ofReal_zetaReal`: for `1 < s`, `(zetaReal s : ℂ) = riemannZeta s`.
- `Papers.«arxiv-2604.16530».zetaReal_two_mul_nat`: Euler's formula for `ζ(2m)` (`m ≠ 0`).
- `Papers.«arxiv-2604.16530».zetaPartialSum`: Dirichlet partial sum
  `S_n^{(p)} = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-p)`.
- `Papers.«arxiv-2604.16530».zetaTail`: series tail `t_n^{(p)} = ζ(p) - S_n^{(p)}`.
- `Papers.«arxiv-2604.16530».finiteDeficiency`: finite nonlinear deficiency
  `D_n^{(p,q)} = (S_n^{(p)}) ^ (q / p) - S_n^{(q)}`.
- `Papers.«arxiv-2604.16530».infDeficiency`: asymptotic deficiency
  `D_∞^{(p,q)} = lim_{n → ∞} D_n^{(p,q)}`.
- `Papers.«arxiv-2604.16530».rawDeficiencyEstimator`: uncorrected deficiency estimator
  `A_n^{(p,q)} = ζ(p) ^ (q / p) - D_n^{(p,q)}`.
- `Papers.«arxiv-2604.16530».correctedDeficiencyEstimator`: bias-corrected deficiency estimator
  `B_n^{(p,q)} = A_n^{(p,q)} - (q / p) * ζ(p) ^ (q / p - 1) * t_n^{(p)}`.
- `Papers.«arxiv-2604.16530».deficiencyRateExponent`: convergence rate exponent
  `r(p) = min (2 * p - 2) (q - 1)`.
- `Papers.«arxiv-2604.16530».balancingBaseExponent`: balancing threshold `p_* = (q + 1) / 2`.

## Source correspondence (`main.tex`, `arXiv:2604.16530v3`)

- Section 1 & Section 2.1–2.2 (`background.tex`): `zetaReal`, `ofReal_zetaReal`,
  `riemannZeta_im_eq_zero`, `zetaReal_eq_tsum_nat_add_one`, `zetaReal_two_mul_nat`,
  `zetaReal_two`, `zetaReal_four`, `zetaReal_six`.
- Section 3.1 (Definition 3.1, Theorem 3.2): `zetaPartialSum`, `finiteDeficiency`,
  `infDeficiency`.
- Section 3.2: `rawDeficiencyEstimator`, `zetaTail`, `correctedDeficiencyEstimator`,
  `deficiencyRateExponent`, `balancingBaseExponent`.
-/

public section

namespace Papers.arxiv_2604_16530

open Filter Topology

/-! ### Real Riemann Zeta Values -/

/-- Real part of the Riemann zeta function `ζ(s)` at a real argument `s : ℝ`. -/
noncomputable def zetaReal (s : ℝ) : ℝ :=
  (riemannZeta s).re

/-- Definitional unfolding of `zetaReal`. -/
theorem zetaReal_def (s : ℝ) : zetaReal s = (riemannZeta s).re := by
  rfl

/-- Summability of `k ↦ ((k + 1 : ℝ)) ^ (-s)` for `1 < s`. -/
theorem summable_nat_add_one_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ (-s)) := by
  have h0 : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith : -s < -1)
  simpa [Nat.cast_add, Nat.cast_one] using (_root_.summable_nat_add_iff 1).mpr h0

/-- For `1 < s`, `riemannZeta s` has zero imaginary part, so `(zetaReal s : ℂ) = riemannZeta s`. -/
theorem ofReal_zetaReal {s : ℝ} (hs : 1 < s) :
    ((zetaReal s : ℝ) : ℂ) = riemannZeta s := by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have hsum : Summable (fun k : ℕ ↦ (((k + 1 : ℝ) ^ (-s) : ℝ) : ℂ)) :=
    Complex.summable_ofReal.mpr (summable_nat_add_one_rpow_neg hs)
  have hzeta : riemannZeta (s : ℂ) = ∑' k : ℕ, (((k + 1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs']
    refine tsum_congr fun k ↦ ?_
    have hk : 0 < (k + 1 : ℝ) := by positivity
    have hcast : ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_cpow hk.le, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Real.rpow_neg hk.le, one_div]
  rw [zetaReal_def, hzeta, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- For `1 < s`, the imaginary part of `riemannZeta s` vanishes. -/
theorem riemannZeta_im_eq_zero {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).im = 0 := by
  rw [← ofReal_zetaReal hs, Complex.ofReal_im]

/-- For `1 < s`, `zetaReal s` equals the convergent Dirichlet series `∑' k : ℕ, (k + 1) ^ (-s)`. -/
theorem zetaReal_eq_tsum_nat_add_one {s : ℝ} (hs : 1 < s) :
    zetaReal s = ∑' k : ℕ, ((k + 1 : ℝ)) ^ (-s) := by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  rw [zetaReal_def, zeta_eq_tsum_one_div_nat_add_one_cpow hs', Complex.re_tsum]
  · refine tsum_congr fun k ↦ ?_
    have hk : 0 < (k + 1 : ℝ) := by positivity
    have hcast : ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_cpow hk.le, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re, Real.rpow_neg hk.le, one_div]
  · rw [← summable_norm_iff]
    have hnorm : (fun k : ℕ ↦ ‖1 / ((k : ℂ) + 1) ^ (s : ℂ)‖) =
        fun k : ℕ ↦ ((k + 1 : ℝ)) ^ (-s) := by
      ext k
      have hk : 0 < (k + 1 : ℝ) := by positivity
      have hcast : ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hk, Complex.ofReal_re,
        Real.rpow_neg hk.le, one_div]
    rw [hnorm]
    exact summable_nat_add_one_rpow_neg hs

/-- For `1 < s`, `zetaReal s` equals `∑' k : ℕ, (k : ℝ) ^ (-s)`. -/
theorem zetaReal_eq_tsum_nat {s : ℝ} (hs : 1 < s) :
    zetaReal s = ∑' k : ℕ, ((k : ℝ)) ^ (-s) := by
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith : -s < -1)
  rw [zetaReal_eq_tsum_nat_add_one hs, hsum.tsum_eq_zero_add]
  have h0 : (0 : ℝ) ^ (-s) = 0 := Real.zero_rpow (by linarith : -s ≠ 0)
  simp [h0]

/-- For `1 < s`, `1 < zetaReal s`. -/
theorem one_lt_zetaReal {s : ℝ} (hs : 1 < s) : 1 < zetaReal s := by
  rw [zetaReal_eq_tsum_nat_add_one hs]
  have hsum := summable_nat_add_one_rpow_neg hs
  have h0 : ((0 + 1 : ℝ)) ^ (-s) = 1 := by norm_num
  have h1 : 0 < ((1 + 1 : ℝ)) ^ (-s) := by positivity
  have hle : ((0 + 1 : ℝ)) ^ (-s) + ((1 + 1 : ℝ)) ^ (-s) ≤
      ∑' k : ℕ, ((k + 1 : ℝ)) ^ (-s) :=
    (hsum.sum_le_tsum ({0, 1} : Finset ℕ) (fun k _ ↦ by positivity)).trans_eq' (by simp)
  linarith

/-- For `1 < s`, `0 < zetaReal s`. -/
theorem zetaReal_pos {s : ℝ} (hs : 1 < s) : 0 < zetaReal s :=
  zero_lt_one.trans (one_lt_zetaReal hs)

/-- Euler's formula at positive even integers: for `m ≠ 0`,
`ζ(2m) = (-1)^{m+1} B_{2m} (2π)^{2m} / (2 (2m)!)`. -/
theorem zetaReal_two_mul_nat {m : ℕ} (hm : m ≠ 0) :
    zetaReal (2 * m) =
      (-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ) * (2 * Real.pi) ^ (2 * m) /
        (2 * ((2 * m).factorial : ℝ)) := by
  rw [zetaReal_def]
  have hcast : ((2 * (m : ℝ) : ℝ) : ℂ) = 2 * (m : ℂ) := by push_cast; rfl
  rw [hcast, riemannZeta_two_mul_nat hm]
  have h2pow : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
    have hpos : 1 ≤ 2 * m := by omega
    conv_lhs => rw [← Nat.sub_add_cancel hpos]
    ring
  have hre :
      ((-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (2 * m - 1) * (Real.pi : ℂ) ^ (2 * m) *
          (bernoulli (2 * m) : ℂ) / ((2 * m).factorial : ℂ)).re =
        (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
          (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) := by
    norm_cast
  rw [hre, mul_pow, h2pow]
  ring

/-- Closed form `ζ(2) = π ^ 2 / 6`. -/
theorem zetaReal_two : zetaReal 2 = Real.pi ^ 2 / 6 := by
  rw [zetaReal_def]
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [h2, riemannZeta_two]
  simp [← Complex.ofReal_pow]

/-- Closed form `ζ(4) = π ^ 4 / 90`. -/
theorem zetaReal_four : zetaReal 4 = Real.pi ^ 4 / 90 := by
  rw [zetaReal_def]
  have h4 : ((4 : ℝ) : ℂ) = 4 := by norm_num
  rw [h4, riemannZeta_four]
  simp [← Complex.ofReal_pow]

/-- Closed form `ζ(6) = π ^ 6 / 945`. -/
theorem zetaReal_six : zetaReal 6 = Real.pi ^ 6 / 945 := by
  rw [zetaReal_def]
  have h6 : ((6 : ℝ) : ℂ) = 2 * ((3 : ℕ) : ℂ) := by norm_num
  have hb5 : bernoulli' 5 = 0 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
  have hb6 : bernoulli 6 = 1 / 42 := by
    rw [bernoulli, bernoulli'_def]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, hb5]
  rw [h6, riemannZeta_two_mul_nat (by norm_num : (3 : ℕ) ≠ 0)]
  norm_num [Nat.factorial, hb6, ← Complex.ofReal_pow]
  ring

/-! ### Dirichlet Partial Sums and Tails -/

/-- Dirichlet partial sum `S_n^{(p)} = ∑_{k=1}^n k^{-p}` for `p : ℝ` and `n : ℕ`. -/
noncomputable def zetaPartialSum (p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-p)

/-- Definitional unfolding of `zetaPartialSum`. -/
theorem zetaPartialSum_def (p : ℝ) (n : ℕ) :
    zetaPartialSum p n = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-p) := by
  rfl

/-- At `n = 0`, `zetaPartialSum p 0 = 0`. -/
@[simp, grind =]
theorem zetaPartialSum_zero (p : ℝ) : zetaPartialSum p 0 = 0 := by
  simp [zetaPartialSum]

/-- At `n = 1`, `zetaPartialSum p 1 = 1`. -/
@[simp, grind =]
theorem zetaPartialSum_one (p : ℝ) : zetaPartialSum p 1 = 1 := by
  simp [zetaPartialSum]

/-- Step recurrence `S_{n+1}^{(p)} = S_n^{(p)} + (n + 1)^{-p}`. -/
theorem zetaPartialSum_succ (p : ℝ) (n : ℕ) :
    zetaPartialSum p (n + 1) = zetaPartialSum p n + ((n + 1 : ℝ)) ^ (-p) := by
  simp only [zetaPartialSum, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  push_cast
  rfl

/-- Zero-indexed `Finset.range` representation of `zetaPartialSum`. -/
theorem zetaPartialSum_eq_sum_range (p : ℝ) (n : ℕ) :
    zetaPartialSum p n = ∑ k ∈ Finset.range n, ((k + 1 : ℝ)) ^ (-p) := by
  induction n with
  | zero => simp
  | succ n ih => rw [zetaPartialSum_succ, ih, Finset.sum_range_succ]

/-- Nonnegativity of `zetaPartialSum p n`. -/
theorem zetaPartialSum_nonneg (p : ℝ) (n : ℕ) : 0 ≤ zetaPartialSum p n := by
  rw [zetaPartialSum_eq_sum_range]
  exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- For `1 ≤ n`, `1 ≤ zetaPartialSum p n`. -/
theorem one_le_zetaPartialSum (p : ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ zetaPartialSum p n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [zetaPartialSum_eq_sum_range, Finset.sum_range_succ']
  have h0 : ((0 : ℕ) + 1 : ℝ) ^ (-p) = 1 := by norm_num
  rw [h0]
  have hrest : 0 ≤ ∑ k ∈ Finset.range m, (((k + 1 : ℕ) + 1 : ℝ)) ^ (-p) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  linarith

/-- For `1 ≤ n`, `0 < zetaPartialSum p n`. -/
theorem zetaPartialSum_pos (p : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < zetaPartialSum p n := by
  exact zero_lt_one.trans_le (one_le_zetaPartialSum p hn)

/-- `n ↦ zetaPartialSum p n` is monotone nondecreasing. -/
theorem monotone_zetaPartialSum (p : ℝ) : Monotone (zetaPartialSum p) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [zetaPartialSum_succ]
  linarith [show (0 : ℝ) ≤ ((n + 1 : ℝ)) ^ (-p) by positivity]

/-- For `1 < p`, `zetaPartialSum p n → zetaReal p` as `n → ∞`. -/
theorem tendsto_zetaPartialSum {p : ℝ} (hp : 1 < p) :
    Tendsto (zetaPartialSum p) atTop (𝓝 (zetaReal p)) := by
  rw [zetaReal_eq_tsum_nat_add_one hp]
  convert (summable_nat_add_one_rpow_neg hp).hasSum.tendsto_sum_nat using 1
  ext n
  exact zetaPartialSum_eq_sum_range p n

/-- For `1 < p`, `zetaPartialSum p n ≤ zetaReal p`. -/
theorem zetaPartialSum_le_zetaReal {p : ℝ} (hp : 1 < p) (n : ℕ) :
    zetaPartialSum p n ≤ zetaReal p := by
  rw [zetaReal_eq_tsum_nat_add_one hp, zetaPartialSum_eq_sum_range]
  exact (summable_nat_add_one_rpow_neg hp).sum_le_tsum (Finset.range n) (fun _ _ ↦ by positivity)

/-- For `1 < p`, `zetaPartialSum p n < zetaReal p`. -/
theorem zetaPartialSum_lt_zetaReal {p : ℝ} (hp : 1 < p) (n : ℕ) :
    zetaPartialSum p n < zetaReal p := by
  have h1 : zetaPartialSum p n < zetaPartialSum p (n + 1) := by
    rw [zetaPartialSum_succ]
    linarith [show (0 : ℝ) < ((n + 1 : ℝ)) ^ (-p) by positivity]
  exact h1.trans_le (zetaPartialSum_le_zetaReal hp (n + 1))

/-- Base series tail `t_n^{(p)} = ζ(p) - S_n^{(p)}`. -/
noncomputable def zetaTail (p : ℝ) (n : ℕ) : ℝ :=
  zetaReal p - zetaPartialSum p n

/-- Definitional unfolding of `zetaTail`. -/
theorem zetaTail_def (p : ℝ) (n : ℕ) :
    zetaTail p n = zetaReal p - zetaPartialSum p n := by
  rfl

/-- Shifted infinite series representation `t_n^{(p)} = ∑' k : ℕ, (k + n + 1)^{-p}`. -/
theorem zetaTail_eq_tsum {p : ℝ} (hp : 1 < p) (n : ℕ) :
    zetaTail p n = ∑' k : ℕ, ((k + n + 1 : ℝ)) ^ (-p) := by
  rw [zetaTail_def, zetaReal_eq_tsum_nat_add_one hp, zetaPartialSum_eq_sum_range, sub_eq_iff_eq_add,
    add_comm, ← (summable_nat_add_one_rpow_neg hp).sum_add_tsum_nat_add n]
  push_cast
  rfl

/-- For `1 < p`, `0 < zetaTail p n`. -/
theorem zetaTail_pos {p : ℝ} (hp : 1 < p) (n : ℕ) : 0 < zetaTail p n := by
  exact sub_pos.mpr (zetaPartialSum_lt_zetaReal hp n)

/-- For `1 < p`, `zetaTail p n → 0` as `n → ∞`. -/
theorem tendsto_zetaTail {p : ℝ} (hp : 1 < p) :
    Tendsto (zetaTail p) atTop (𝓝 0) := by
  have h : Tendsto (zetaTail p) atTop (𝓝 (zetaReal p - zetaReal p)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ zetaReal p) atTop (𝓝 (zetaReal p))).sub
      (tendsto_zetaPartialSum hp)
  rwa [sub_self] at h

/-! ### Deficiency Functionals, Estimators, and Exponents -/

/-- Finite nonlinear deficiency `D_n^{(p,q)} = (S_n^{(p)})^{q/p} - S_n^{(q)}`. -/
noncomputable def finiteDeficiency (p q : ℝ) (n : ℕ) : ℝ :=
  (zetaPartialSum p n) ^ (q / p) - zetaPartialSum q n

/-- Definitional unfolding of `finiteDeficiency`. -/
theorem finiteDeficiency_def (p q : ℝ) (n : ℕ) :
    finiteDeficiency p q n = (zetaPartialSum p n) ^ (q / p) - zetaPartialSum q n := by
  rfl

/-- At `n = 0`, `finiteDeficiency p q 0 = 0` whenever `q / p ≠ 0`. -/
theorem finiteDeficiency_zero {p q : ℝ} (hqp : q / p ≠ 0) :
    finiteDeficiency p q 0 = 0 := by
  simp [finiteDeficiency, Real.zero_rpow hqp]

/-- At `n = 1`, `finiteDeficiency p q 1 = 0`. -/
@[simp, grind =]
theorem finiteDeficiency_one (p q : ℝ) : finiteDeficiency p q 1 = 0 := by
  simp [finiteDeficiency]

/-- Asymptotic deficiency `D_∞^{(p,q)} = lim_{n → ∞} D_n^{(p,q)}`. -/
noncomputable def infDeficiency (p q : ℝ) : ℝ :=
  limUnder atTop (finiteDeficiency p q)

/-- Definitional unfolding of `infDeficiency`. -/
theorem infDeficiency_def (p q : ℝ) :
    infDeficiency p q = limUnder atTop (finiteDeficiency p q) := by
  rfl

/-- Uncorrected deficiency estimator `A_n^{(p,q)} = ζ(p)^{q/p} - D_n^{(p,q)}`. -/
noncomputable def rawDeficiencyEstimator (p q : ℝ) (n : ℕ) : ℝ :=
  (zetaReal p) ^ (q / p) - finiteDeficiency p q n

/-- Definitional unfolding of `rawDeficiencyEstimator`. -/
theorem rawDeficiencyEstimator_def (p q : ℝ) (n : ℕ) :
    rawDeficiencyEstimator p q n = (zetaReal p) ^ (q / p) - finiteDeficiency p q n := by
  rfl

/-- Decomposition `A_n^{(p,q)} = T_n^{(q)} + (ζ(p)^{q/p} - (S_n^{(p)})^{q/p})`. -/
theorem rawDeficiencyEstimator_eq_add_tail (p q : ℝ) (n : ℕ) :
    rawDeficiencyEstimator p q n =
      zetaPartialSum q n + ((zetaReal p) ^ (q / p) - (zetaPartialSum p n) ^ (q / p)) := by
  rw [rawDeficiencyEstimator_def, finiteDeficiency_def]
  ring

/-- Bias-corrected deficiency estimator
`B_n^{(p,q)} = A_n^{(p,q)} - (q / p) * ζ(p)^{q/p - 1} * t_n^{(p)}`. -/
noncomputable def correctedDeficiencyEstimator (p q : ℝ) (n : ℕ) : ℝ :=
  rawDeficiencyEstimator p q n - (q / p) * (zetaReal p) ^ (q / p - 1) * zetaTail p n

/-- Definitional unfolding of `correctedDeficiencyEstimator`. -/
theorem correctedDeficiencyEstimator_def (p q : ℝ) (n : ℕ) :
    correctedDeficiencyEstimator p q n =
      rawDeficiencyEstimator p q n - (q / p) * (zetaReal p) ^ (q / p - 1) * zetaTail p n := by
  rfl

/-- Expanded formula
`B_n^{(p,q)} = ζ(p)^{q/p} - D_n^{(p,q)} - (q/p) ζ(p)^{q/p-1} (ζ(p) - S_n^{(p)})`. -/
theorem correctedDeficiencyEstimator_eq (p q : ℝ) (n : ℕ) :
    correctedDeficiencyEstimator p q n =
      (zetaReal p) ^ (q / p) - finiteDeficiency p q n -
        (q / p) * (zetaReal p) ^ (q / p - 1) * (zetaReal p - zetaPartialSum p n) := by
  rw [correctedDeficiencyEstimator_def, rawDeficiencyEstimator_def, zetaTail_def]

/-- Convergence rate exponent `r(p) = min(2p - 2, q - 1)`. -/
def deficiencyRateExponent (p q : ℝ) : ℝ :=
  min (2 * p - 2) (q - 1)

/-- Definitional unfolding of `deficiencyRateExponent`. -/
theorem deficiencyRateExponent_def (p q : ℝ) :
    deficiencyRateExponent p q = min (2 * p - 2) (q - 1) := by
  rfl

/-- Balancing threshold `p_* = (q + 1) / 2`. -/
noncomputable def balancingBaseExponent (q : ℝ) : ℝ :=
  (q + 1) / 2

/-- Definitional unfolding of `balancingBaseExponent`. -/
theorem balancingBaseExponent_def (q : ℝ) :
    balancingBaseExponent q = (q + 1) / 2 := by
  rfl

end Papers.arxiv_2604_16530
