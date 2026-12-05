module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Labouriau, "From Coefficients to
   Distributions: De~Moivre and the Operational View of Probability", arXiv:2605.25227 (v1),
   https://arxiv.org/abs/2605.25227v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_25227.Defs
import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Gaussian Approximation, Chebyshev Tail Bounds, and Bulk Riemann Sum Estimates

This module formalizes Steps 1--3 of Appendix A ("Proof of the Proposition") of R. Labouriau,
*"From Coefficients to Distributions: De Moivre and the Operational View of Probability"*
(`arXiv:2605.25227v1`):

1. **Bulk and tail decomposition**: splitting the standardized binomial pairing `⟨T_n, φ⟩` into
   bulk indices `bulkIndices n p M` (`|x_k| ≤ M`) and tail indices `tailIndices n p M`
   (`|x_k| > M`), together with the local Gaussian term
   `gaussianTerm n p k = (1 / √(2 * π)) * exp (-x_k^2 / 2) * Δx`.
2. **Step 1 (Local Gaussian approximation)**: non-asymptotic point-mass approximation
   `|binomialWeight n p k - gaussianTerm n p k| ≤ 10000 / (n * p * (1 - p))` and its multiplicative
   relative-error form `binomialWeight n p k = gaussianTerm n p k * (1 + r)` with
   `|r| ≤ 30000 * exp (M^2 / 2) / √(n * p * (1 - p))` on the bulk region `|x_k| ≤ M`.
3. **Step 2 (Schwartz rapid decay and Chebyshev tail estimate)**: rapid decay
   `|φ x| ≤ C_N * (1 + |x|)^(-N)` for every `φ ∈ 𝓢(ℝ, ℝ)` and `N : ℕ`, the Chebyshev tail mass
   bound `∑_{|x_k| > M} w_k ≤ 1 / M^2`, and the uniform tail pairing bound
   `|∑_{|x_k| > M} w_k φ(x_k)| ≤ SchwartzMap.seminorm ℝ 0 0 φ / M^2`.
4. **Step 3 (Quantitative bulk replacement and Riemann sum approximation)**: explicit seminorm
   bounds for replacing `binomialWeight` by `gaussianTerm` on `|x_k| ≤ M` and comparing the
   resulting Gaussian Riemann sum with `(1 / √(2 * π)) * ∫ x in (-M)..M, φ x * exp (-x^2 / 2)`,
   yielding both quantitative seminorm bounds for uniform convergence on von Neumann bounded sets
   and the `n → ∞` bulk convergence limit.
-/

public section

namespace Papers.arxiv_2605_25227

open Filter MeasureTheory ProbabilityTheory Real SchwartzMap Set
open scoped Complex ENNReal NNReal ProbabilityTheory SchwartzMap Topology unitInterval

/-! ### Bulk/Tail Index Sets and Local Gaussian Terms -/

/-- The local Gaussian approximation term
`(1 / √(2 * π)) * exp (-x_k^2 / 2) * Δx` at standardized grid point `x_k = standardizedArg n p k`.
-/
noncomputable def gaussianTerm (n : ℕ) (p : unitInterval) (k : ℕ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) *
    Real.exp (-(standardizedArg n p k) ^ 2 / 2) * gridSpacing n p

@[simp]
theorem gaussianTerm_apply (n : ℕ) (p : unitInterval) (k : ℕ) :
    gaussianTerm n p k =
      (1 / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(standardizedArg n p k) ^ 2 / 2) * gridSpacing n p := by
  rfl

theorem gaussianTerm_def (n : ℕ) (p : unitInterval) :
    gaussianTerm n p =
      fun k ↦
        (1 / Real.sqrt (2 * Real.pi)) *
          Real.exp (-(standardizedArg n p k) ^ 2 / 2) * gridSpacing n p := by
  rfl

/-- The bulk index set `{k ∈ {0, ..., n} | |x_k| ≤ M}` from Appendix A. -/
noncomputable def bulkIndices (n : ℕ) (p : unitInterval) (M : ℝ) : Finset ℕ :=
  (Finset.Iic n).filter (fun k ↦ |standardizedArg n p k| ≤ M)

@[simp]
theorem mem_bulkIndices {n : ℕ} {p : unitInterval} {M : ℝ} {k : ℕ} :
    k ∈ bulkIndices n p M ↔ k ≤ n ∧ |standardizedArg n p k| ≤ M := by
  simp [bulkIndices]

/-- The tail index set `{k ∈ {0, ..., n} | |x_k| > M}` from Appendix A. -/
noncomputable def tailIndices (n : ℕ) (p : unitInterval) (M : ℝ) : Finset ℕ :=
  (Finset.Iic n).filter (fun k ↦ M < |standardizedArg n p k|)

@[simp]
theorem mem_tailIndices {n : ℕ} {p : unitInterval} {M : ℝ} {k : ℕ} :
    k ∈ tailIndices n p M ↔ k ≤ n ∧ M < |standardizedArg n p k| := by
  simp [tailIndices]

/-- Decomposition of the standardized binomial pairing `⟨T_n, φ⟩` into bulk (`|x_k| ≤ M`) and tail
(`|x_k| > M`) sums. -/
theorem standardizedBinomialPairing_eq_bulk_add_tail (n : ℕ) (p : unitInterval) (M : ℝ)
    (φ : ℝ → ℝ) :
    standardizedBinomialPairing n p φ =
      (∑ k ∈ bulkIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)) +
        (∑ k ∈ tailIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)) := by
  classical
  rw [standardizedBinomialPairing_apply, bulkIndices, tailIndices]
  have hnot :
      (Finset.Iic n).filter (fun k ↦ M < |standardizedArg n p k|) =
        (Finset.Iic n).filter (fun k ↦ ¬ |standardizedArg n p k| ≤ M) := by
    refine Finset.filter_congr fun k _ ↦ ?_
    exact not_le.symm
  rw [hnot, Finset.sum_filter_add_sum_filter_not]

/-! ### Step 1: Local Gaussian Approximation -/

private theorem gaussianTerm_eq_petrov_density {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (k : ℕ) :
    gaussianTerm n p k =
      (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))) *
        Real.exp (-((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 /
          (2 * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))) := by
  set var : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hp1)
  simp only [gaussianTerm_apply, standardizedArg_apply, gridSpacing_apply]
  have hsqrt : Real.sqrt (2 * Real.pi * var) = Real.sqrt (2 * Real.pi) * Real.sqrt var :=
    Real.sqrt_mul (by positivity) var
  have hexp :
      -(((k : ℝ) - (n : ℝ) * (p : ℝ)) / Real.sqrt var) ^ 2 / 2 =
        -((k : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 / (2 * var) := by
    rw [div_pow, Real.sq_sqrt hvar_pos.le]
    ring
  rw [hsqrt, hexp]
  ring

/-- **Local Gaussian approximation (additive form)**: for every `n ≥ 1`, `p ∈ (0, 1)`, and `k : ℕ`,
`|binomialWeight n p k - gaussianTerm n p k| ≤ 10000 / (n * p * (1 - p))`. -/
theorem abs_binomialWeight_sub_gaussianTerm_le {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (k : ℕ) :
    |binomialWeight n p k - gaussianTerm n p k| ≤
      10000 / ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  rw [binomialWeight_eq_binomial_real_singleton, gaussianTerm_eq_petrov_density hn hp0 hp1 k]
  exact ProbabilityTheory.abs_binomial_real_singleton_sub_gaussian_le hn hp0 hp1 k

/-- **Local Gaussian approximation (multiplicative relative-error form on `|x_k| ≤ M`)**:
for every `n ≥ 1`, `p ∈ (0, 1)`, and `k : ℕ` with `|standardizedArg n p k| ≤ M`, there exists a
relative error `r : ℝ` such that `binomialWeight n p k = gaussianTerm n p k * (1 + r)` and
`|r| ≤ 30000 * exp (M^2 / 2) / √(n * p * (1 - p))`. -/
theorem exists_binomialWeight_local_relative_error {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} {k : ℕ}
    (hk : |standardizedArg n p k| ≤ M) :
    ∃ r : ℝ,
      binomialWeight n p k = gaussianTerm n p k * (1 + r) ∧
      |r| ≤
        30000 * Real.exp (M ^ 2 / 2) /
          Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  set var : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  set sd : ℝ := Real.sqrt var
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hp1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hvar_pos
  have hg_pos : 0 < gaussianTerm n p k := by
    rw [gaussianTerm_apply, gridSpacing_apply]
    positivity
  let r : ℝ := (binomialWeight n p k - gaussianTerm n p k) / gaussianTerm n p k
  refine ⟨r, ?_, ?_⟩
  · dsimp only [r]
    field_simp [hg_pos.ne']
    ring
  · have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans hk
    have hsq : (standardizedArg n p k) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (standardizedArg n p k)]
      exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hM_nonneg])
    have hexp_le :
        Real.exp (-M ^ 2 / 2) ≤ Real.exp (-(standardizedArg n p k) ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      linarith
    have h2pi_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [Real.pi_le_four]⟩
    have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hg_lower :
        1 / (3 * Real.exp (M ^ 2 / 2) * sd) ≤ gaussianTerm n p k := by
      rw [gaussianTerm_apply, gridSpacing_apply]
      have hexp_inv :
          Real.exp (-M ^ 2 / 2) = 1 / Real.exp (M ^ 2 / 2) := by
        rw [neg_div, Real.exp_neg, one_div]
      calc 1 / (3 * Real.exp (M ^ 2 / 2) * sd)
          = (1 / 3) * Real.exp (-M ^ 2 / 2) * (1 / sd) := by
            rw [hexp_inv]
            ring
        _ ≤ (1 / Real.sqrt (2 * Real.pi)) *
              Real.exp (-(standardizedArg n p k) ^ 2 / 2) * (1 / sd) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul (one_div_le_one_div_of_le h2pi_pos h2pi_le) hexp_le
              (by positivity) (by positivity)
    have hdiff := abs_binomialWeight_sub_gaussianTerm_le hn hp0 hp1 k
    dsimp only [r]
    rw [abs_div, abs_of_pos hg_pos]
    calc |binomialWeight n p k - gaussianTerm n p k| / gaussianTerm n p k
        ≤ (10000 / var) / (1 / (3 * Real.exp (M ^ 2 / 2) * sd)) := by
          refine div_le_div₀ (by positivity) hdiff (by positivity) hg_lower
      _ = 30000 * Real.exp (M ^ 2 / 2) / sd := by
          have hvar_eq : var = sd ^ 2 := (Real.sq_sqrt hvar_pos.le).symm
          rw [hvar_eq]
          field_simp [hsd_pos.ne']
          ring

/-! ### Step 2: Schwartz Rapid Decay and Chebyshev Tail Estimate -/

/-- **Schwartz rapid decay**: for every `φ ∈ 𝓢(ℝ, ℝ)` and `N : ℕ`, there exists `C_N ≥ 0` such that
`|φ x| ≤ C_N * (1 + |x|)^(-N)` for all `x : ℝ`. -/
theorem exists_schwartz_rapid_decay_bound (φ : 𝓢(ℝ, ℝ)) (N : ℕ) :
    ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ x : ℝ, |φ x| ≤ C_N * (1 + |x|) ^ (-(N : ℤ)) := by
  let C_N : ℝ :=
    ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * SchwartzMap.seminorm ℝ j 0 φ
  refine ⟨C_N, ?_, fun x ↦ ?_⟩
  · refine Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  · have hpos : 0 < 1 + |x| := by positivity
    have hpow_pos : 0 < (1 + |x|) ^ N := pow_pos hpos N
    have hmul : (1 + |x|) ^ N * |φ x| ≤ C_N := by
      have hbinom :
          (1 + |x|) ^ N =
            ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * |x| ^ j := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hbinom, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      simpa [Real.norm_eq_abs] using SchwartzMap.norm_pow_mul_le_seminorm ℝ φ j x
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
    linarith

/-- **Chebyshev tail estimate for the standardized binomial weights**: for every `n ≥ 1`,
`p ∈ (0, 1)`, and `M > 0`, `∑_{|x_k| > M} w_k ≤ 1 / M^2`. -/
theorem sum_binomialWeight_tail_le_inv_sq {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} (hM : 0 < M) :
    ∑ k ∈ tailIndices n p M, binomialWeight n p k ≤ 1 / M ^ 2 := by
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM
  rw [le_div_iff₀ hM2_pos, Finset.sum_mul]
  calc ∑ k ∈ tailIndices n p M, binomialWeight n p k * M ^ 2
      ≤ ∑ k ∈ tailIndices n p M, binomialWeight n p k * (standardizedArg n p k) ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [mem_tailIndices] at hk
        have hsq : M ^ 2 ≤ (standardizedArg n p k) ^ 2 := by
          rw [← sq_abs (standardizedArg n p k)]
          exact sq_le_sq.mpr (by rw [abs_of_pos hM, abs_abs]; exact hk.2.le)
        exact mul_le_mul_of_nonneg_left hsq (binomialWeight_nonneg n p k)
    _ ≤ ∑ k ∈ Finset.Iic n, binomialWeight n p k * (standardizedArg n p k) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ ?_
        exact mul_nonneg (binomialWeight_nonneg n p k) (sq_nonneg _)
    _ = 1 := sum_binomialWeight_standardizedArg_sq hn hp0 hp1

/-- **Uniform Chebyshev tail bound on the standardized binomial pairing**: for every `n ≥ 1`,
`p ∈ (0, 1)`, `M > 0`, and `φ ∈ 𝓢(ℝ, ℝ)`,
`|∑_{|x_k| > M} w_k φ(x_k)| ≤ SchwartzMap.seminorm ℝ 0 0 φ / M^2`. -/
theorem abs_sum_tail_binomialWeight_mul_le {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} (hM : 0 < M) (φ : 𝓢(ℝ, ℝ)) :
    |∑ k ∈ tailIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)| ≤
      SchwartzMap.seminorm ℝ 0 0 φ / M ^ 2 := by
  calc |∑ k ∈ tailIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)|
      ≤ ∑ k ∈ tailIndices n p M, |binomialWeight n p k * φ (standardizedArg n p k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ tailIndices n p M, binomialWeight n p k * SchwartzMap.seminorm ℝ 0 0 φ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (binomialWeight_nonneg n p k)]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _)
          (binomialWeight_nonneg n p k)
    _ = (∑ k ∈ tailIndices n p M, binomialWeight n p k) * SchwartzMap.seminorm ℝ 0 0 φ :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / M ^ 2) * SchwartzMap.seminorm ℝ 0 0 φ :=
        mul_le_mul_of_nonneg_right (sum_binomialWeight_tail_le_inv_sq hn hp0 hp1 hM)
          (apply_nonneg _ _)
    _ = SchwartzMap.seminorm ℝ 0 0 φ / M ^ 2 := by ring

/-! ### Step 3: Quantitative Bulk Replacement and Riemann Sum Approximation -/

/-- The number of bulk grid points `{k ≤ n | |x_k| ≤ M}` is at most
`2 * M * √(n * p * (1 - p)) + 1`. -/
theorem card_bulkIndices_le {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} (hM : 0 ≤ M) :
    ((bulkIndices n p M).card : ℝ) ≤
      2 * M * Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) + 1 := by
  set var : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  set sd : ℝ := Real.sqrt var
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hp1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hvar_pos
  by_cases hS : (bulkIndices n p M).Nonempty
  · let a := (bulkIndices n p M).min' hS
    let b := (bulkIndices n p M).max' hS
    have ha_mem : a ∈ bulkIndices n p M := Finset.min'_mem _ hS
    have hb_mem : b ∈ bulkIndices n p M := Finset.max'_mem _ hS
    have hab : a ≤ b := Finset.min'_le _ b hb_mem
    have hsub : bulkIndices n p M ⊆ Finset.Icc a b := fun k hk ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ k hk, Finset.le_max' _ k hk⟩
    have hcard_nat : (bulkIndices n p M).card ≤ b + 1 - a := by
      calc (bulkIndices n p M).card
          ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
        _ = b + 1 - a := Nat.card_Icc a b
    have hcard_real : ((bulkIndices n p M).card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by
      have hcast : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        ring
      exact (Nat.cast_le.mpr hcard_nat).trans_eq hcast
    have ha_arg : -M ≤ standardizedArg n p a :=
      (abs_le.mp (mem_bulkIndices.mp ha_mem).2).1
    have hb_arg : standardizedArg n p b ≤ M :=
      (abs_le.mp (mem_bulkIndices.mp hb_mem).2).2
    have hba_diff :
        (b : ℝ) - (a : ℝ) = (standardizedArg n p b - standardizedArg n p a) * sd := by
      simp only [standardizedArg_apply]
      field_simp [hsd_pos.ne']
      ring
    have hba_le : (b : ℝ) - (a : ℝ) ≤ 2 * M * sd := by
      rw [hba_diff]
      nlinarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Quantitative bulk replacement bound**: on `|x_k| ≤ M`, replacing `binomialWeight n p k` by
`gaussianTerm n p k` changes the bulk pairing by at most
`(2 * M * √(n * p * (1 - p)) + 1) * (10000 / (n * p * (1 - p))) * SchwartzMap.seminorm ℝ 0 0 φ`. -/
theorem abs_sum_bulk_binomialWeight_sub_gaussianTerm_le {n : ℕ} (hn : 1 ≤ n)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} (hM : 0 ≤ M)
    (φ : 𝓢(ℝ, ℝ)) :
    |(∑ k ∈ bulkIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)) -
        (∑ k ∈ bulkIndices n p M, gaussianTerm n p k * φ (standardizedArg n p k))| ≤
      (2 * M * Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) + 1) *
        (10000 / ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) *
          SchwartzMap.seminorm ℝ 0 0 φ := by
  set var : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hp1)
  rw [← Finset.sum_sub_distrib]
  calc |∑ k ∈ bulkIndices n p M,
          (binomialWeight n p k * φ (standardizedArg n p k) -
            gaussianTerm n p k * φ (standardizedArg n p k))|
      ≤ ∑ k ∈ bulkIndices n p M,
          |binomialWeight n p k * φ (standardizedArg n p k) -
            gaussianTerm n p k * φ (standardizedArg n p k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ bulkIndices n p M,
          (10000 / var) * SchwartzMap.seminorm ℝ 0 0 φ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (abs_binomialWeight_sub_gaussianTerm_le hn hp0 hp1 k)
          (SchwartzMap.norm_le_seminorm ℝ φ _) (abs_nonneg _) (by positivity)
    _ = ((bulkIndices n p M).card : ℝ) * ((10000 / var) * SchwartzMap.seminorm ℝ 0 0 φ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * M * Real.sqrt var + 1) * (10000 / var) * SchwartzMap.seminorm ℝ 0 0 φ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right (card_bulkIndices_le hn hp0 hp1 hM) ?_
        exact mul_nonneg (by positivity) (apply_nonneg _ _)

private theorem abs_mul_exp_neg_sq_div_two_le_one (t : ℝ) :
    |t| * Real.exp (-t ^ 2 / 2) ≤ 1 := by
  have h1 : |t| ≤ 1 + t ^ 2 / 2 := by
    have hsq : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg (|t| - 1)
    have habs2 : |t| ^ 2 = t ^ 2 := sq_abs t
    linarith
  have h2 : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (t ^ 2 / 2)]
  calc |t| * Real.exp (-t ^ 2 / 2)
      ≤ Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg _)
    _ = 1 := by
        rw [← Real.exp_add, show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring, Real.exp_zero]

private theorem abs_deriv_schwartz_le_seminorm (φ : 𝓢(ℝ, ℝ)) (t : ℝ) :
    |deriv (⇑φ) t| ≤ SchwartzMap.seminorm ℝ 0 1 φ := by
  have h := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ 1 t
  rwa [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at h

/-- **Lipschitz continuity of the Gaussian-weighted Schwartz integrand**: for every `φ ∈ 𝓢(ℝ, ℝ)`
and `x, y : ℝ`,
`|φ y * exp (-y^2 / 2) - φ x * exp (-x^2 / 2)| ≤
  (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) * |y - x|`. -/
theorem abs_gaussianIntegrand_sub_le (φ : 𝓢(ℝ, ℝ)) (x y : ℝ) :
    |φ y * Real.exp (-y ^ 2 / 2) - φ x * Real.exp (-x ^ 2 / 2)| ≤
      (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) * |y - x| := by
  let g : ℝ → ℝ := fun t ↦ φ t * Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ t : ℝ,
      HasDerivAt g (deriv (⇑φ) t * Real.exp (-t ^ 2 / 2) +
        φ t * (Real.exp (-t ^ 2 / 2) * (-t))) t := by
    intro t
    have hφ : HasDerivAt (⇑φ) (deriv (⇑φ) t) t :=
      (φ.differentiableAt).hasDerivAt
    have hquad : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t := by
      convert ((hasDerivAt_pow 2 t).neg.div_const (2 : ℝ)) using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-t)) t :=
      hquad.exp
    exact hφ.mul hexp
  have hdiff : Differentiable ℝ g := fun t ↦ (hderiv t).differentiableAt
  have hbound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖deriv g t‖ ≤ SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ := by
    intro t _
    rw [(hderiv t).deriv, Real.norm_eq_abs]
    have hexp_le : Real.exp (-t ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have h1 : |deriv (⇑φ) t * Real.exp (-t ^ 2 / 2)| ≤ SchwartzMap.seminorm ℝ 0 1 φ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |deriv (⇑φ) t| * Real.exp (-t ^ 2 / 2)
          ≤ SchwartzMap.seminorm ℝ 0 1 φ * 1 :=
            mul_le_mul (abs_deriv_schwartz_le_seminorm φ t) hexp_le
              (Real.exp_nonneg _) (apply_nonneg _ _)
        _ = SchwartzMap.seminorm ℝ 0 1 φ := mul_one _
    have h2 : |φ t * (Real.exp (-t ^ 2 / 2) * (-t))| ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
      have hrew : |φ t * (Real.exp (-t ^ 2 / 2) * (-t))| =
          |φ t| * (|t| * Real.exp (-t ^ 2 / 2)) := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg]
        ring
      rw [hrew]
      calc |φ t| * (|t| * Real.exp (-t ^ 2 / 2))
          ≤ SchwartzMap.seminorm ℝ 0 0 φ * 1 :=
            mul_le_mul (SchwartzMap.norm_le_seminorm ℝ φ t)
              (abs_mul_exp_neg_sq_div_two_le_one t)
              (by positivity) (apply_nonneg _ _)
        _ = SchwartzMap.seminorm ℝ 0 0 φ := mul_one _
    calc |deriv (⇑φ) t * Real.exp (-t ^ 2 / 2) + φ t * (Real.exp (-t ^ 2 / 2) * (-t))|
        ≤ |deriv (⇑φ) t * Real.exp (-t ^ 2 / 2)| +
            |φ t * (Real.exp (-t ^ 2 / 2) * (-t))| := abs_add_le _ _
      _ ≤ SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ := add_le_add h1 h2
  have hmvt :=
    Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (fun t _ ↦ hdiff t)
      hbound convex_univ (Set.mem_univ x) (Set.mem_univ y)
  simpa [g, Real.norm_eq_abs] using hmvt

private theorem bulkIndices_eq_Ico {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} (hM : 0 < M)
    (hright : M * Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ (n : ℝ) * (1 - (p : ℝ))) :
    let sd := Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
    let a := Nat.ceil ((n : ℝ) * (p : ℝ) - M * sd)
    let b := Nat.floor ((n : ℝ) * (p : ℝ) + M * sd)
    a ≤ b + 1 ∧ bulkIndices n p M = Finset.Ico a (b + 1) := by
  intro sd a b
  have hvar_pos : 0 < (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hp1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hvar_pos
  have hupper_nonneg : 0 ≤ (n : ℝ) * (p : ℝ) + M * sd := by positivity
  have hab : a ≤ b + 1 := by
    refine Nat.ceil_le.mpr ?_
    have hlt : (n : ℝ) * (p : ℝ) + M * sd < (b : ℝ) + 1 :=
      Nat.lt_floor_add_one ((n : ℝ) * (p : ℝ) + M * sd)
    rw [Nat.cast_add, Nat.cast_one]
    linarith [mul_pos hM hsd_pos]
  refine ⟨hab, ?_⟩
  ext k
  rw [mem_bulkIndices, Finset.mem_Ico]
  constructor
  · rintro ⟨_, hk_abs⟩
    rw [standardizedArg_apply, abs_le, div_le_iff₀ hsd_pos, le_div_iff₀ hsd_pos] at hk_abs
    have ha_le : a ≤ k := Nat.ceil_le.mpr (by linarith [hk_abs.1])
    have hk_le_b : k ≤ b := (Nat.le_floor_iff hupper_nonneg).mpr (by linarith [hk_abs.2])
    exact ⟨ha_le, Nat.lt_succ_of_le hk_le_b⟩
  · rintro ⟨ha_le, hk_lt⟩
    have hk_le_b : k ≤ b := Nat.le_of_lt_succ hk_lt
    have h1 : (n : ℝ) * (p : ℝ) - M * sd ≤ (k : ℝ) := Nat.ceil_le.mp ha_le
    have h2 : (k : ℝ) ≤ (n : ℝ) * (p : ℝ) + M * sd :=
      (Nat.le_floor_iff hupper_nonneg).mp hk_le_b
    have hk_le_n : k ≤ n := by
      exact_mod_cast (show (k : ℝ) ≤ (n : ℝ) by linarith)
    refine ⟨hk_le_n, ?_⟩
    rw [standardizedArg_apply, abs_le, div_le_iff₀ hsd_pos, le_div_iff₀ hsd_pos]
    exact ⟨by linarith, by linarith⟩

private theorem abs_gaussianIntegrand_le_seminorm (φ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    |φ x * Real.exp (-x ^ 2 / 2)| ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |φ x| * Real.exp (-x ^ 2 / 2)
      ≤ SchwartzMap.seminorm ℝ 0 0 φ * 1 :=
        mul_le_mul (SchwartzMap.norm_le_seminorm ℝ φ x)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
          (Real.exp_nonneg _) (apply_nonneg _ _)
    _ = SchwartzMap.seminorm ℝ 0 0 φ := mul_one _

/-- **Quantitative Riemann sum bound on the bulk interval `[-M, M]`**: for `n ≥ 1`, `p ∈ (0, 1)`,
`M > 0`, `√(n * p * (1 - p)) ≥ 1`, and `[-M, M]` contained in the standardized support
`[-n * p / √(n * p * (1 - p)), n * (1 - p) / √(n * p * (1 - p))]`, the Gaussian bulk Riemann sum
approximates `(1 / √(2 * π)) * ∫ x in (-M)..M, φ x * exp (-x^2 / 2)` with explicit seminorm error
at most `((2 * M + Δx) * (‖φ‖_{0,1} + ‖φ‖_{0,0}) + 2 * ‖φ‖_{0,0}) * Δx`. -/
theorem abs_sum_bulk_gaussianTerm_sub_intervalIntegral_le {n : ℕ} (hn : 1 ≤ n)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} (hM : 0 < M)
    (hσ : 1 ≤ Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
    (hleft : M * Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ (n : ℝ) * (p : ℝ))
    (hright : M * Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ (n : ℝ) * (1 - (p : ℝ)))
    (φ : 𝓢(ℝ, ℝ)) :
    |(∑ k ∈ bulkIndices n p M, gaussianTerm n p k * φ (standardizedArg n p k)) -
        (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2)| ≤
      ((2 * M + gridSpacing n p) *
          (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) +
        2 * SchwartzMap.seminorm ℝ 0 0 φ) * gridSpacing n p := by
  set var : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  set sd : ℝ := Real.sqrt var
  set Δx : ℝ := gridSpacing n p
  let g : ℝ → ℝ := fun x ↦ φ x * Real.exp (-x ^ 2 / 2)
  let L : ℝ := SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ
  let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  have hsd_pos : 0 < sd := zero_lt_one.trans_le hσ
  have hΔx_eq : Δx = 1 / sd := gridSpacing_apply n p
  have hΔx_pos : 0 < Δx := by
    rw [hΔx_eq]
    positivity
  have hL_nonneg : 0 ≤ L := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hS₀_nonneg : 0 ≤ S₀ := apply_nonneg _ _
  have hg_cont : Continuous g := φ.continuous.mul (by fun_prop)
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦
    hg_cont.intervalIntegrable u v
  let a := Nat.ceil ((n : ℝ) * (p : ℝ) - M * sd)
  let b := Nat.floor ((n : ℝ) * (p : ℝ) + M * sd)
  obtain ⟨hab, hbulk_eq⟩ := bulkIndices_eq_Ico hn hp0 hp1 hM hright
  change a ≤ b + 1 at hab
  change bulkIndices n p M = Finset.Ico a (b + 1) at hbulk_eq
  have hxa_ge : -M ≤ standardizedArg n p a := by
    have h1 : (n : ℝ) * (p : ℝ) - M * sd ≤ (a : ℝ) := Nat.le_ceil _
    rw [standardizedArg_apply, le_div_iff₀ hsd_pos]
    linarith
  have hxa_le : standardizedArg n p a ≤ -M + Δx := by
    have h1 : (a : ℝ) < (n : ℝ) * (p : ℝ) - M * sd + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    rw [standardizedArg_apply, hΔx_eq, div_le_iff₀ hsd_pos]
    have hmul : (-M + 1 / sd) * sd = -M * sd + 1 := by
      field_simp [hsd_pos.ne']
    linarith
  have hxb_ge : M ≤ standardizedArg n p (b + 1) := by
    have h1 : (n : ℝ) * (p : ℝ) + M * sd < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [standardizedArg_apply, Nat.cast_add, Nat.cast_one, le_div_iff₀ hsd_pos]
    linarith
  have hxb_le : standardizedArg n p (b + 1) ≤ M + Δx := by
    have h1 : (b : ℝ) ≤ (n : ℝ) * (p : ℝ) + M * sd :=
      Nat.floor_le (by positivity)
    rw [standardizedArg_apply, Nat.cast_add, Nat.cast_one, hΔx_eq, div_le_iff₀ hsd_pos]
    have hmul : (M + 1 / sd) * sd = M * sd + 1 := by
      field_simp [hsd_pos.ne']
    linarith
  have hstep : ∀ k : ℕ,
      |g (standardizedArg n p k) * Δx -
          ∫ x in (standardizedArg n p k)..(standardizedArg n p (k + 1)), g x| ≤
        (L * Δx) * Δx := by
    intro k
    have hsucc : standardizedArg n p (k + 1) - standardizedArg n p k = Δx :=
      standardizedArg_succ_sub n p k
    have hle : standardizedArg n p k ≤ standardizedArg n p (k + 1) := by
      linarith
    have hconst :
        g (standardizedArg n p k) * Δx =
          ∫ _x in (standardizedArg n p k)..(standardizedArg n p (k + 1)),
            g (standardizedArg n p k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hsucc, mul_comm]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hg_int _ _)]
    have hnorm :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := standardizedArg n p k) (b := standardizedArg n p (k + 1))
        (C := L * Δx) (f := fun x ↦ g (standardizedArg n p k) - g x) fun x hx ↦ by
          rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hx
          rw [Real.norm_eq_abs]
          calc |g (standardizedArg n p k) - g x|
              ≤ L * |standardizedArg n p k - x| :=
                abs_gaussianIntegrand_sub_le φ x (standardizedArg n p k)
            _ ≤ L * Δx := by
                refine mul_le_mul_of_nonneg_left ?_ hL_nonneg
                rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1])]
                linarith [hx.2]
    rw [Real.norm_eq_abs, hsucc, abs_of_pos hΔx_pos] at hnorm
    exact hnorm
  have hadj :
      ∑ k ∈ Finset.Ico a (b + 1),
          ∫ x in (standardizedArg n p k)..(standardizedArg n p (k + 1)), g x =
        ∫ x in (standardizedArg n p a)..(standardizedArg n p (b + 1)), g x :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hab fun k _ ↦ hg_int _ _
  have hsum_step :
      |(∑ k ∈ Finset.Ico a (b + 1), g (standardizedArg n p k) * Δx) -
          ∫ x in (standardizedArg n p a)..(standardizedArg n p (b + 1)), g x| ≤
        (2 * M + Δx) * L * Δx := by
    rw [← hadj, ← Finset.sum_sub_distrib]
    have hcard_mul : ((b + 1 - a : ℕ) : ℝ) * Δx ≤ 2 * M + Δx := by
      have hdiff :
          ((b + 1 - a : ℕ) : ℝ) * Δx =
            standardizedArg n p (b + 1) - standardizedArg n p a := by
        rw [Nat.cast_sub hab, standardizedArg_apply, standardizedArg_apply,
          Nat.cast_add, Nat.cast_one, hΔx_eq]
        ring
      linarith
    calc |∑ k ∈ Finset.Ico a (b + 1),
            (g (standardizedArg n p k) * Δx -
              ∫ x in (standardizedArg n p k)..(standardizedArg n p (k + 1)), g x)|
        ≤ ∑ k ∈ Finset.Ico a (b + 1),
            |g (standardizedArg n p k) * Δx -
              ∫ x in (standardizedArg n p k)..(standardizedArg n p (k + 1)), g x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico a (b + 1), (L * Δx) * Δx :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (((b + 1 - a : ℕ) : ℝ) * Δx) * L * Δx := by
          simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          ring
      _ ≤ (2 * M + Δx) * L * Δx := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard_mul hL_nonneg) hΔx_pos.le
  have hend_left :
      |∫ x in (-M)..(standardizedArg n p a), g x| ≤ S₀ * Δx := by
    have hnorm :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -M) (b := standardizedArg n p a) (C := S₀) (f := g) fun x _ ↦ by
          simpa [Real.norm_eq_abs, g, S₀] using abs_gaussianIntegrand_le_seminorm φ x
    rw [Real.norm_eq_abs] at hnorm
    have habs : |standardizedArg n p a - (-M)| ≤ Δx := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact hnorm.trans (mul_le_mul_of_nonneg_left habs hS₀_nonneg)
  have hend_right :
      |∫ x in (standardizedArg n p (b + 1))..M, g x| ≤ S₀ * Δx := by
    have hnorm :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := standardizedArg n p (b + 1)) (b := M) (C := S₀) (f := g) fun x _ ↦ by
          simpa [Real.norm_eq_abs, g, S₀] using abs_gaussianIntegrand_le_seminorm φ x
    rw [Real.norm_eq_abs] at hnorm
    have habs : |M - standardizedArg n p (b + 1)| ≤ Δx := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    exact hnorm.trans (mul_le_mul_of_nonneg_left habs hS₀_nonneg)
  have hsplit_int :
      ∫ x in (-M)..M, g x =
        (∫ x in (-M)..(standardizedArg n p a), g x) +
          (∫ x in (standardizedArg n p a)..(standardizedArg n p (b + 1)), g x) +
          (∫ x in (standardizedArg n p (b + 1))..M, g x) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int (-M) (standardizedArg n p a))
      (hg_int (standardizedArg n p a) (standardizedArg n p (b + 1)))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int (-M) (standardizedArg n p (b + 1)))
      (hg_int (standardizedArg n p (b + 1)) M)
    linarith
  have htotal_unscaled :
      |(∑ k ∈ bulkIndices n p M, g (standardizedArg n p k) * Δx) - ∫ x in (-M)..M, g x| ≤
        ((2 * M + Δx) * L + 2 * S₀) * Δx := by
    rw [hbulk_eq, hsplit_int]
    set I_mid := ∫ x in (standardizedArg n p a)..(standardizedArg n p (b + 1)), g x
    set I_left := ∫ x in (-M)..(standardizedArg n p a), g x
    set I_right := ∫ x in (standardizedArg n p (b + 1))..M, g x
    set S_bulk := ∑ k ∈ Finset.Ico a (b + 1), g (standardizedArg n p k) * Δx
    have hdecomp : S_bulk - (I_left + I_mid + I_right) =
        (S_bulk - I_mid) + (-I_left) + (-I_right) := by ring
    rw [hdecomp]
    calc |(S_bulk - I_mid) + (-I_left) + (-I_right)|
        ≤ |S_bulk - I_mid| + |-I_left| + |-I_right| := by
          linarith [abs_add_le (S_bulk - I_mid + -I_left) (-I_right),
            abs_add_le (S_bulk - I_mid) (-I_left)]
      _ = |S_bulk - I_mid| + |I_left| + |I_right| := by
          rw [abs_neg, abs_neg]
      _ ≤ (2 * M + Δx) * L * Δx + S₀ * Δx + S₀ * Δx := by
          linarith [hsum_step, hend_left, hend_right]
      _ = ((2 * M + Δx) * L + 2 * S₀) * Δx := by ring
  have hfactor :
      (∑ k ∈ bulkIndices n p M, gaussianTerm n p k * φ (standardizedArg n p k)) -
          (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, g x =
        (1 / Real.sqrt (2 * Real.pi)) *
          ((∑ k ∈ bulkIndices n p M, g (standardizedArg n p k) * Δx) -
            ∫ x in (-M)..M, g x) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [gaussianTerm_apply, g, Δx]
    ring
  have h2pi_ge_one : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.two_le_pi]
  have hinv_le_one : 1 / Real.sqrt (2 * Real.pi) ≤ 1 :=
    div_le_one_of_le₀ h2pi_ge_one (by positivity)
  rw [hfactor, abs_mul, abs_of_pos (by positivity)]
  calc (1 / Real.sqrt (2 * Real.pi)) *
        |(∑ k ∈ bulkIndices n p M, g (standardizedArg n p k) * Δx) - ∫ x in (-M)..M, g x|
      ≤ 1 * (((2 * M + Δx) * L + 2 * S₀) * Δx) :=
        mul_le_mul hinv_le_one htotal_unscaled (abs_nonneg _) zero_le_one
    _ = ((2 * M + Δx) * L + 2 * S₀) * Δx := one_mul _

/-- **Combined quantitative bulk error bound**: for `n ≥ 1`, `p ∈ (0, 1)`, `M > 0`,
`√(n * p * (1 - p)) ≥ 1`, and `M * √(n * p * (1 - p)) ≤ min (n * p) (n * (1 - p))`, the bulk
binomial sum `∑_{|x_k| ≤ M} w_k φ(x_k)` differs from the truncated Gaussian integral
`(1 / √(2 * π)) * ∫ x in (-M)..M, φ x * exp (-x^2 / 2)` by at most the sum of the local Gaussian
replacement error and the Riemann sum discretization error. -/
theorem abs_sum_bulk_binomialWeight_sub_intervalIntegral_le {n : ℕ} (hn : 1 ≤ n)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} (hM : 0 < M)
    (hσ : 1 ≤ Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
    (hleft : M * Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ (n : ℝ) * (p : ℝ))
    (hright : M * Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ (n : ℝ) * (1 - (p : ℝ)))
    (φ : 𝓢(ℝ, ℝ)) :
    |(∑ k ∈ bulkIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)) -
        (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2)| ≤
      (2 * M * Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) + 1) *
          (10000 / ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) *
            SchwartzMap.seminorm ℝ 0 0 φ +
        ((2 * M + gridSpacing n p) *
            (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) +
          2 * SchwartzMap.seminorm ℝ 0 0 φ) * gridSpacing n p := by
  have h1 := abs_sum_bulk_binomialWeight_sub_gaussianTerm_le hn hp0 hp1 hM.le φ
  have h2 := abs_sum_bulk_gaussianTerm_sub_intervalIntegral_le hn hp0 hp1 hM hσ hleft hright φ
  calc |(∑ k ∈ bulkIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)) -
          (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2)|
      ≤ |(∑ k ∈ bulkIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)) -
            (∑ k ∈ bulkIndices n p M, gaussianTerm n p k * φ (standardizedArg n p k))| +
          |(∑ k ∈ bulkIndices n p M, gaussianTerm n p k * φ (standardizedArg n p k)) -
            (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2)| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

private theorem bulk_support_bounds_of_le_sqrt {n : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ}
    (hσ1 : 1 ≤ Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
    (hσM : M ≤ Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) :
    1 ≤ n ∧
    M * Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ (n : ℝ) * (p : ℝ) ∧
    M * Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤ (n : ℝ) * (1 - (p : ℝ)) ∧
    gridSpacing n p ≤ 1 := by
  set var : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  set sd : ℝ := Real.sqrt var
  have hsd_pos : 0 < sd := zero_lt_one.trans_le hσ1
  have hvar_pos : 0 < var := by
    by_contra hnot
    push Not at hnot
    have hzero : sd = 0 := Real.sqrt_eq_zero_of_nonpos hnot
    linarith
  have hn : 1 ≤ n := by
    by_contra hnot
    have hn0 : n = 0 := by omega
    simp [var, hn0] at hvar_pos
  have hvar_eq : sd * sd = var := Real.mul_self_sqrt hvar_pos.le
  have hMsd_le_var : M * sd ≤ var := by
    calc M * sd ≤ sd * sd := mul_le_mul_of_nonneg_right hσM hsd_pos.le
      _ = var := hvar_eq
  have hvar_le_left : var ≤ (n : ℝ) * (p : ℝ) := by
    dsimp only [var]
    nlinarith [show 0 ≤ (n : ℝ) * (p : ℝ) by positivity]
  have hvar_le_right : var ≤ (n : ℝ) * (1 - (p : ℝ)) := by
    dsimp only [var]
    nlinarith [show 0 ≤ (n : ℝ) * (1 - (p : ℝ)) by positivity]
  have hgrid : gridSpacing n p ≤ 1 := by
    rw [gridSpacing_apply]
    exact div_le_one_of_le₀ hσ1 hsd_pos.le
  exact ⟨hn, hMsd_le_var.trans hvar_le_left, hMsd_le_var.trans hvar_le_right, hgrid⟩

/-- **Explicit `O((n * p * (1 - p))^(-1/2))` seminorm bound on the bulk pairing**: whenever
`max 1 M ≤ √(n * p * (1 - p))`, the bulk binomial pairing differs from the truncated Gaussian
integral by at most
`((10000 * (2 * M + 1) + 2 * M + 3) * ‖φ‖_{0,0} + (2 * M + 1) * ‖φ‖_{0,1}) / √(n * p * (1 - p))`.
-/
theorem abs_sum_bulk_binomialWeight_sub_intervalIntegral_le_div_sqrt {n : ℕ}
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} (hM : 0 < M)
    (hσ1 : 1 ≤ Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
    (hσM : M ≤ Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) (φ : 𝓢(ℝ, ℝ)) :
    |(∑ k ∈ bulkIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)) -
        (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2)| ≤
      ((10000 * (2 * M + 1) + 2 * M + 3) * SchwartzMap.seminorm ℝ 0 0 φ +
          (2 * M + 1) * SchwartzMap.seminorm ℝ 0 1 φ) /
        Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  set var : ℝ := (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  set sd : ℝ := Real.sqrt var
  obtain ⟨hn, hleft, hright, hgrid⟩ := bulk_support_bounds_of_le_sqrt hp0 hp1 hσ1 hσM
  have hsd_pos : 0 < sd := zero_lt_one.trans_le hσ1
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hp0) (sub_pos.mpr hp1)
  have hvar_eq : var = sd ^ 2 := (Real.sq_sqrt hvar_pos.le).symm
  have hcomb :=
    abs_sum_bulk_binomialWeight_sub_intervalIntegral_le hn hp0 hp1 hM hσ1 hleft hright φ
  have hterm1 :
      (2 * M * sd + 1) * (10000 / var) ≤ 10000 * (2 * M + 1) / sd := by
    have hle1 : 2 * M * sd + 1 ≤ (2 * M + 1) * sd := by linarith
    calc (2 * M * sd + 1) * (10000 / var)
        ≤ ((2 * M + 1) * sd) * (10000 / var) :=
          mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = 10000 * (2 * M + 1) / sd := by
          rw [hvar_eq]
          field_simp [hsd_pos.ne']
  have hterm2 :
      ((2 * M + gridSpacing n p) *
          (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) +
        2 * SchwartzMap.seminorm ℝ 0 0 φ) * gridSpacing n p ≤
        ((2 * M + 1) * (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) +
          2 * SchwartzMap.seminorm ℝ 0 0 φ) / sd := by
    have hS_nonneg :
        0 ≤ SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ :=
      add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
    have hgrid_nonneg : 0 ≤ gridSpacing n p := by
      rw [gridSpacing_apply]
      positivity
    calc ((2 * M + gridSpacing n p) *
            (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) +
          2 * SchwartzMap.seminorm ℝ 0 0 φ) * gridSpacing n p
        ≤ ((2 * M + 1) * (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) +
            2 * SchwartzMap.seminorm ℝ 0 0 φ) * gridSpacing n p := by
          gcongr
      _ = ((2 * M + 1) * (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) +
            2 * SchwartzMap.seminorm ℝ 0 0 φ) / sd := by
          rw [gridSpacing_apply]
          ring
  calc |(∑ k ∈ bulkIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)) -
          (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2)|
      ≤ (10000 * (2 * M + 1) / sd) * SchwartzMap.seminorm ℝ 0 0 φ +
          ((2 * M + 1) * (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) +
            2 * SchwartzMap.seminorm ℝ 0 0 φ) / sd := by
        refine hcomb.trans (add_le_add ?_ hterm2)
        exact mul_le_mul_of_nonneg_right hterm1 (apply_nonneg _ _)
    _ = ((10000 * (2 * M + 1) + 2 * M + 3) * SchwartzMap.seminorm ℝ 0 0 φ +
          (2 * M + 1) * SchwartzMap.seminorm ℝ 0 1 φ) / sd := by
        ring

/-- **Convergence of the Gaussian bulk Riemann sum as `n → ∞`**: for every `p ∈ (0, 1)`, `M > 0`,
and `φ ∈ 𝓢(ℝ, ℝ)`,
`∑_{|x_k| ≤ M} gaussianTerm n p k * φ(x_k) → (1 / √(2 * π)) * ∫ x in (-M)..M, φ x * exp (-x^2 / 2)`.
-/
theorem tendsto_sum_bulk_gaussianTerm_mul {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} (hM : 0 < M) (φ : 𝓢(ℝ, ℝ)) :
    Tendsto
      (fun n : ℕ ↦ ∑ k ∈ bulkIndices n p M, gaussianTerm n p k * φ (standardizedArg n p k))
      atTop
      (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ :=
    (2 * M + 1) * (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) +
      2 * SchwartzMap.seminorm ℝ 0 0 φ
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  let K : ℝ := max (max 1 M) ((C + 1) / ε)
  have hK1 : 1 ≤ K := (le_max_left 1 M).trans (le_max_left _ _)
  have hKM : M ≤ K := (le_max_right 1 M).trans (le_max_left _ _)
  have hKε : (C + 1) / ε ≤ K := le_max_right _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hpq_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  refine ⟨Nat.ceil (K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))) + 1, fun n hn ↦ ?_⟩
  set sd : ℝ := Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
  have hK_lt_sd : K < sd := by
    have h1 : K ^ 2 / ((p : ℝ) * (1 - (p : ℝ))) < (n : ℝ) := by
      calc K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))
          ≤ (Nat.ceil (K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))) : ℝ) := Nat.le_ceil _
        _ < (n : ℝ) := by exact_mod_cast (show Nat.ceil _ < n by omega)
    have h2 : K ^ 2 < (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
      have := (div_lt_iff₀ hpq_pos).mp h1
      linarith
    rw [← Real.sqrt_sq hK_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg K) h2
  have hσ1 : 1 ≤ sd := hK1.trans hK_lt_sd.le
  have hσM : M ≤ sd := hKM.trans hK_lt_sd.le
  obtain ⟨hn1, hleft, hright, hgrid⟩ := bulk_support_bounds_of_le_sqrt hp0 hp1 hσ1 hσM
  have hbound :=
    abs_sum_bulk_gaussianTerm_sub_intervalIntegral_le hn1 hp0 hp1 hM hσ1 hleft hright φ
  have hS_nonneg :
      0 ≤ SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ :=
    add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hgrid_nonneg : 0 ≤ gridSpacing n p := by
    rw [gridSpacing_apply]
    positivity
  have hle_C :
      ((2 * M + gridSpacing n p) *
          (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) +
        2 * SchwartzMap.seminorm ℝ 0 0 φ) * gridSpacing n p ≤ C / sd := by
    calc ((2 * M + gridSpacing n p) *
            (SchwartzMap.seminorm ℝ 0 1 φ + SchwartzMap.seminorm ℝ 0 0 φ) +
          2 * SchwartzMap.seminorm ℝ 0 0 φ) * gridSpacing n p
        ≤ C * gridSpacing n p := by
          dsimp only [C]
          gcongr
      _ = C / sd := by
          rw [gridSpacing_apply]
          ring
  rw [Real.dist_eq]
  calc |(∑ k ∈ bulkIndices n p M, gaussianTerm n p k * φ (standardizedArg n p k)) -
          (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2)|
      ≤ C / sd := hbound.trans hle_C
    _ ≤ C / K := div_le_div_of_nonneg_left hC_nonneg hK_pos hK_lt_sd.le
    _ < (C + 1) / K := div_lt_div_of_pos_right (by linarith) hK_pos
    _ ≤ ε := by
        rw [div_le_iff₀ hK_pos]
        have := (div_le_iff₀ hε).mp hKε
        linarith

/-- **Convergence of the binomial bulk sum to the truncated Gaussian integral as `n → ∞`**:
for every `p ∈ (0, 1)`, `M > 0`, and `φ ∈ 𝓢(ℝ, ℝ)`,
`∑_{|x_k| ≤ M} w_k φ(x_k) → (1 / √(2 * π)) * ∫ x in (-M)..M, φ x * exp (-x^2 / 2)`. -/
theorem tendsto_sum_bulk_binomialWeight_mul {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {M : ℝ} (hM : 0 < M) (φ : 𝓢(ℝ, ℝ)) :
    Tendsto
      (fun n : ℕ ↦ ∑ k ∈ bulkIndices n p M, binomialWeight n p k * φ (standardizedArg n p k))
      atTop
      (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ :=
    (10000 * (2 * M + 1) + 2 * M + 3) * SchwartzMap.seminorm ℝ 0 0 φ +
      (2 * M + 1) * SchwartzMap.seminorm ℝ 0 1 φ
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  let K : ℝ := max (max 1 M) ((C + 1) / ε)
  have hK1 : 1 ≤ K := (le_max_left 1 M).trans (le_max_left _ _)
  have hKM : M ≤ K := (le_max_right 1 M).trans (le_max_left _ _)
  have hKε : (C + 1) / ε ≤ K := le_max_right _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hpq_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  refine ⟨Nat.ceil (K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))) + 1, fun n hn ↦ ?_⟩
  set sd : ℝ := Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
  have hK_lt_sd : K < sd := by
    have h1 : K ^ 2 / ((p : ℝ) * (1 - (p : ℝ))) < (n : ℝ) := by
      calc K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))
          ≤ (Nat.ceil (K ^ 2 / ((p : ℝ) * (1 - (p : ℝ)))) : ℝ) := Nat.le_ceil _
        _ < (n : ℝ) := by exact_mod_cast (show Nat.ceil _ < n by omega)
    have h2 : K ^ 2 < (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
      have := (div_lt_iff₀ hpq_pos).mp h1
      linarith
    rw [← Real.sqrt_sq hK_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg K) h2
  have hσ1 : 1 ≤ sd := hK1.trans hK_lt_sd.le
  have hσM : M ≤ sd := hKM.trans hK_lt_sd.le
  have hbound :=
    abs_sum_bulk_binomialWeight_sub_intervalIntegral_le_div_sqrt hp0 hp1 hM hσ1 hσM φ
  rw [Real.dist_eq]
  calc |(∑ k ∈ bulkIndices n p M, binomialWeight n p k * φ (standardizedArg n p k)) -
          (1 / Real.sqrt (2 * Real.pi)) * ∫ x in (-M)..M, φ x * Real.exp (-x ^ 2 / 2)|
      ≤ C / sd := hbound
    _ ≤ C / K := div_le_div_of_nonneg_left hC_nonneg hK_pos hK_lt_sd.le
    _ < (C + 1) / K := div_lt_div_of_pos_right (by linarith) hK_pos
    _ ≤ ε := by
        rw [div_le_iff₀ hK_pos]
        have := (div_le_iff₀ hε).mp hKε
        linarith

end Papers.arxiv_2605_25227
