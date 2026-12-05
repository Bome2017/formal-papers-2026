module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.ScalarPlateau
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General-`N` Scalar Monotonicity and Small-Mode Power Bounds (`arXiv:2605.28613`)

Proves `t1ThresholdN_two_eq`, general-`N` monotonicity of `scalarRec` in `μ` and `α`
(`scalarRec_mono_mu`, `scalarRec_strictMono_mu`, `scalarRec_mono_alpha`), monotonicity and
antitonicity of `g(x) = x^{N-1}(μ - x^N)` (`gFun_monotoneOn`, `gFun_antitoneOn`), and
small/tail eigenvalue power upper bounds (`scalarRec_pow_le_tail`,
`scalarRec_pow_le_of_le_t1ThresholdN`).
-/

public section

noncomputable section

open scoped BigOperators
open Filter Topology MeasureTheory intervalIntegral

namespace Papers.arxiv_2605_28613

/-! ### 1. Explicit `N = 2` Threshold Match and General-`N` Monotonicity -/

private theorem tNPlus_two_eq {μ y α : ℝ} (hα : 0 < α) (hαy : α ≤ y) (hyμ : y ^ 2 < μ) :
    tNPlus 2 μ y α = 1 / (2 * μ) * (Real.log (μ / α ^ 2 - 1) - Real.log (μ / y ^ 2 - 1)) := by
  have hμ₀ : 0 < μ := lt_of_le_of_lt (sq_nonneg y) hyμ
  rw [tNPlus_def]; simp only [Nat.reduceSubDiff, pow_one]
  set G : ℝ → ℝ := fun x ↦ -(1 / (2 * μ)) * Real.log (μ / x ^ 2 - 1)
  have hderiv : ∀ x ∈ Set.uIcc α y, HasDerivAt G (1 / (x * (μ - x ^ 2))) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hαy] at hx
    have hx₀ : 0 < x := lt_of_lt_of_le hα hx.1
    have hxμ : x ^ 2 < μ := lt_of_le_of_lt (pow_le_pow_left₀ hx₀.le hx.2 2) hyμ
    have hq₀ : 0 < μ / x ^ 2 - 1 := by rw [sub_pos, one_lt_div (sq_pos_of_pos hx₀)]; exact hxμ
    have hd1 : HasDerivAt (fun t ↦ μ / t ^ 2 - 1) (-2 * μ / x ^ 3) x := by
      simpa [pow_one] using (((hasDerivAt_const x μ).div (hasDerivAt_pow 2 x)
        (pow_ne_zero 2 hx₀.ne')).sub_const 1).congr_deriv (by field_simp [hx₀.ne']; ring)
    refine (((Real.hasDerivAt_log hq₀.ne').comp x hd1).const_mul (-(1 / (2 * μ)))).congr_deriv ?_
    have hsub : μ - x ^ 2 ≠ 0 := (sub_pos.mpr hxμ).ne'
    have hq_eq : μ / x ^ 2 - 1 = (μ - x ^ 2) / x ^ 2 := by field_simp [hx₀.ne']
    rw [hq_eq]; field_simp [hμ₀.ne', hx₀.ne', hsub]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    simpa [Nat.reduceSubDiff, pow_one] using tNPlus_integrable (N := 2) hα hαy hyμ)]
  dsimp only [G]; ring

/-- For `N = 2`, `t1ThresholdN 2 μ ε' α η` equals `t1Threshold μ ε' α η`. -/
theorem t1ThresholdN_two_eq {μ ε' α η : ℝ} (hα : 0 < α) (hε'₀ : 0 < ε') (hε'₁ : ε' < 1)
    (hα_le : α ^ 2 ≤ ε' * μ) :
    t1ThresholdN 2 μ ε' α η = t1Threshold μ ε' α η := by
  have hμ₀ : 0 < μ := pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hα) hα_le) hε'₀.le
  set y := Real.sqrt (ε' * μ)
  have hy_eq : (ε' * μ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = y := by
    dsimp only [y]; push_cast; rw [← Real.sqrt_eq_rpow]
  have hy2 : y ^ 2 = ε' * μ := Real.sq_sqrt (mul_pos hε'₀ hμ₀).le
  have hyμ : y ^ 2 < μ := by rw [hy2]; exact mul_lt_of_lt_one_left hμ₀ hε'₁
  rw [t1ThresholdN_def, hy_eq, tNPlus_two_eq hα (Real.le_sqrt_of_sq_le hα_le) hyμ, t1Threshold_def]
  rw [show μ / y ^ 2 - 1 = 1 / ε' - 1 by rw [hy2]; field_simp [hμ₀.ne', hε'₀.ne'], ← mul_assoc]
  congr 1; simp only [one_div, mul_inv]; ring

theorem le_of_pow_le {N : ℕ} (hN : 1 ≤ N) {x M : ℝ} (hM : 0 ≤ M)
    (hpow : x ^ N ≤ M ^ N) : x ≤ M := by
  by_contra hlt; push Not at hlt
  exact absurd hpow (not_le_of_gt (pow_lt_pow_left₀ hlt hM (by omega)))

/-- Positivity and uniform bound `0 < d(k) ≤ M` across all four sign regimes of `μ`. -/
theorem scalarRec_pos_all {N : ℕ} (hN : 2 ≤ N) {α η μ M : ℝ} (hα : 0 < α) (hαM : α ≤ M)
    (hμM : |μ| ≤ M ^ N) (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) * M ^ (2 * N - 2))) (k : ℕ) :
    0 < scalarRec N α η μ k ∧ scalarRec N α η μ k ≤ M := by
  have hM₀ : 0 < M := lt_of_lt_of_le hα hαM
  have hN1 : 1 ≤ N := by omega
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_le : (N : ℝ) ≤ 3 * (N : ℝ) - 2 := by linarith
  have hr_le : |μ| ^ ((1 : ℝ) / (N : ℝ)) ≤ M := by
    refine le_of_pow_le hN1 hM₀.le ?_
    rwa [rpow_one_div_pow_nat (abs_nonneg μ) hN1]
  by_cases hgt : α ^ N < μ
  · have hμ₀ : 0 < μ := lt_trans (pow_pos hα N) hgt
    have hMμ : μ ^ ((1 : ℝ) / (N : ℝ)) ≤ M := by rwa [← abs_of_pos hμ₀]
    have hη' : η < 1 / ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))) := by
      refine lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le (by positivity) ?_)
      rw [← rpow_one_div_pow_two_sub hμ₀.le hN]
      exact mul_le_mul hN_le (pow_le_pow_left₀ (Real.rpow_nonneg hμ₀.le _) hMμ _)
        (by positivity) (by linarith)
    have h := scalarRec_mem_Icc_of_gt hN hα hgt hη₀ hη' k
    exact ⟨lt_of_lt_of_le hα h.1, le_trans h.2.2 hMμ⟩
  · push Not at hgt
    have hη_α : η < 1 / ((N : ℝ) * α ^ (2 * N - 2)) :=
      lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul hN_le (pow_le_pow_left₀ hα.le hαM _) (by positivity) (by linarith)))
    by_cases hμ₀ : 0 < μ
    · have h := scalarRec_mem_Icc_of_nonneg_le hN hα hμ₀.le hgt hη₀ hη_α k
      exact ⟨lt_of_lt_of_le (Real.rpow_pos_of_pos hμ₀ _) h.1, le_trans h.2.2 hαM⟩
    · rcases eq_or_lt_of_le (not_lt.mp hμ₀) with rfl | hμ_neg
      · have hη0 : η < 1 / α ^ (2 * N - 2) := by
          refine lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le (pow_pos hα _) ?_)
          calc α ^ (2 * N - 2) = 1 * α ^ (2 * N - 2) := (one_mul _).symm
            _ ≤ (3 * (N : ℝ) - 2) * M ^ (2 * N - 2) :=
                mul_le_mul (by linarith) (pow_le_pow_left₀ hα.le hαM _) (by positivity)
                  (by linarith)
        have h := scalarRec_mem_Ioc_of_zero hN hα hη₀ hη0 k
        exact ⟨h.1, le_trans h.2.2 hαM⟩
      · have hηn : η < 1 / ((3 * (N : ℝ) - 2) *
            (max α (|μ| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)) := by
          refine lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le ?_ ?_)
          · have hmp : 0 < max α (|μ| ^ ((1 : ℝ) / (N : ℝ))) := lt_of_lt_of_le hα (le_max_left _ _)
            have h3N : (0 : ℝ) < 3 * (N : ℝ) - 2 := by linarith
            positivity
          · exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (le_trans hα.le (le_max_left _ _)) (max_le hαM hr_le) _)
              (by linarith)
        have h := scalarRec_mem_Ioc_of_neg hN hα hμ_neg hη₀ hηn k
        exact ⟨h.1, le_trans h.2.2 hαM⟩

private theorem scalarRec_step_diff_ge {N : ℕ} (hN : 2 ≤ N) (η μ₁ μ₂ M x₁ x₂ : ℝ)
    (hx₁₀ : 0 < x₁) (hx₁M : x₁ ≤ M) (hx₂₀ : 0 < x₂) (hx₂M : x₂ ≤ M) (hx₁₂ : x₁ ≤ x₂)
    (hμ₁M : |μ₁| ≤ M ^ N) (hη₀ : 0 < η)
    (hη₁ : η * ((if 0 ≤ μ₁ then 2 * (N : ℝ) - 1 else 3 * (N : ℝ) - 2) * M ^ (2 * N - 2)) < 1) :
    η * x₂ ^ (N - 1) * (μ₂ - μ₁) ≤
      (x₂ - η * x₂ ^ (N - 1) * (x₂ ^ N - μ₂)) - (x₁ - η * x₁ ^ (N - 1) * (x₁ ^ N - μ₁)) := by
  have hM₀ : 0 < M := lt_of_lt_of_le hx₁₀ hx₁M
  set S₁ := ∑ j ∈ Finset.range (2 * N - 1), x₂ ^ (2 * N - 1 - 1 - j) * x₁ ^ j
  set S₂ := ∑ j ∈ Finset.range (N - 1), x₂ ^ (N - 1 - 1 - j) * x₁ ^ j
  have hs1 := geom_sum_pow_sub x₂ x₁ (by omega : 1 ≤ 2 * N - 1)
  have hs2 := geom_sum_pow_sub x₂ x₁ (by omega : 1 ≤ N - 1)
  have hp2 : ∀ x : ℝ, x ^ (N - 1) * x ^ N = x ^ (2 * N - 1) := fun x ↦ by
    rw [← pow_add]; congr 1; omega
  have hfac : (x₂ - η * x₂ ^ (N - 1) * (x₂ ^ N - μ₂)) -
      (x₁ - η * x₁ ^ (N - 1) * (x₁ ^ N - μ₁)) =
      η * x₂ ^ (N - 1) * (μ₂ - μ₁) + (x₂ - x₁) * (1 - η * S₁ + η * μ₁ * S₂) := by
    linear_combination -η * hp2 x₂ + η * hp2 x₁ - η * hs1 + η * μ₁ * hs2
  have hS1_ub : S₁ ≤ (2 * (N : ℝ) - 1) * M ^ (2 * N - 2) := by
    have hle := geom_sum_le_of_le hx₂₀.le hx₁₀.le hx₂M hx₁M (N := 2 * N - 1)
    have hcast : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub : 2 * N - 1 - 1 = 2 * N - 2 := by omega
    rwa [hcast, hsub] at hle
  have hS2_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS2_ub : S₂ ≤ ((N : ℝ) - 1) * M ^ (N - 2) := by
    have hle := geom_sum_le_of_le hx₂₀.le hx₁₀.le hx₂M hx₁M (N := N - 1)
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub : N - 1 - 1 = N - 2 := by omega
    rwa [hcast, hsub] at hle
  have hpowM : M ^ N * M ^ (N - 2) = M ^ (2 * N - 2) := by rw [← pow_add]; congr 1; omega
  have hcoeff : 0 ≤ 1 - η * S₁ + η * μ₁ * S₂ := by
    split_ifs at hη₁ with hμ₁
    · have : 0 ≤ η * μ₁ * S₂ := by positivity
      linarith [mul_le_mul_of_nonneg_left hS1_ub hη₀.le]
    · have hμ_lb : -M ^ N ≤ μ₁ := by linarith [abs_le.mp hμ₁M]
      have hmul : -M ^ N * (((N : ℝ) - 1) * M ^ (N - 2)) ≤ μ₁ * S₂ :=
        le_trans (mul_le_mul_of_nonpos_left hS2_ub (by linarith [pow_pos hM₀ N]))
          (mul_le_mul_of_nonneg_right hμ_lb hS2_nn)
      have hprod : M ^ N * (((N : ℝ) - 1) * M ^ (N - 2)) = ((N : ℝ) - 1) * M ^ (2 * N - 2) := by
        linear_combination ((N : ℝ) - 1) * hpowM
      nlinarith [mul_le_mul_of_nonneg_left hS1_ub hη₀.le, mul_le_mul_of_nonneg_left hmul hη₀.le]
  rw [hfac]; linarith [mul_nonneg (sub_nonneg.mpr hx₁₂) hcoeff]

/-- Monotonicity of `scalarRec N α η μ k` with respect to `μ`. -/
theorem scalarRec_mono_mu {N : ℕ} (hN : 2 ≤ N) {α η μ₁ μ₂ M : ℝ} (hα : 0 < α) (hαM : α ≤ M)
    (hμ₁M : |μ₁| ≤ M ^ N) (hμ₂M : |μ₂| ≤ M ^ N) (hμ₁₂ : μ₁ ≤ μ₂) (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) * M ^ (2 * N - 2))) (k : ℕ) :
    scalarRec N α η μ₁ k ≤ scalarRec N α η μ₂ k := by
  have hM₀ : 0 < M := lt_of_lt_of_le hα hαM
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3N : (0 : ℝ) < 3 * (N : ℝ) - 2 := by linarith
  have hη_if : η * ((if 0 ≤ μ₁ then 2 * (N : ℝ) - 1 else 3 * (N : ℝ) - 2) * M ^ (2 * N - 2)) <
      1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
    split_ifs <;> linarith) (pow_nonneg hM₀.le _)) hη₀.le) ((lt_div_iff₀ (by positivity)).mp hη₁)
  induction k with
  | zero => simp
  | succ k ih =>
      obtain ⟨hx₁₀, hx₁M⟩ := scalarRec_pos_all hN hα hαM hμ₁M hη₀ hη₁ k
      obtain ⟨hx₂₀, hx₂M⟩ := scalarRec_pos_all hN hα hαM hμ₂M hη₀ hη₁ k
      have hstep := scalarRec_step_diff_ge hN η μ₁ μ₂ M _ _ hx₁₀ hx₁M hx₂₀ hx₂M ih hμ₁M hη₀ hη_if
      have hpos : 0 ≤ η * scalarRec N α η μ₂ k ^ (N - 1) * (μ₂ - μ₁) := by
        exact mul_nonneg (mul_nonneg hη₀.le (pow_nonneg hx₂₀.le _)) (sub_nonneg.mpr hμ₁₂)
      rw [scalarRec_succ, scalarRec_succ]; linarith

/-- Strict monotonicity of `scalarRec N α η μ k` with respect to `μ` for `k ≥ 1`. -/
theorem scalarRec_strictMono_mu {N : ℕ} (hN : 2 ≤ N) {α η μ₁ μ₂ M : ℝ} (hα : 0 < α)
    (hαM : α ≤ M) (hμ₁M : |μ₁| ≤ M ^ N) (hμ₂M : |μ₂| ≤ M ^ N) (hμ₁₂ : μ₁ < μ₂) (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((3 * (N : ℝ) - 2) * M ^ (2 * N - 2))) {k : ℕ} (hk : 1 ≤ k) :
    scalarRec N α η μ₁ k < scalarRec N α η μ₂ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨hx₁₀, hx₁M⟩ := scalarRec_pos_all hN hα hαM hμ₁M hη₀ hη₁ m
  obtain ⟨hx₂₀, hx₂M⟩ := scalarRec_pos_all hN hα hαM hμ₂M hη₀ hη₁ m
  have hM₀ : 0 < M := lt_of_lt_of_le hα hαM
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3N : (0 : ℝ) < 3 * (N : ℝ) - 2 := by linarith
  have hη_if : η * ((if 0 ≤ μ₁ then 2 * (N : ℝ) - 1 else 3 * (N : ℝ) - 2) * M ^ (2 * N - 2)) <
      1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
    split_ifs <;> linarith) (pow_nonneg hM₀.le _)) hη₀.le) ((lt_div_iff₀ (by positivity)).mp hη₁)
  have hle := scalarRec_mono_mu hN hα hαM hμ₁M hμ₂M hμ₁₂.le hη₀ hη₁ m
  have hstep := scalarRec_step_diff_ge hN η μ₁ μ₂ M _ _ hx₁₀ hx₁M hx₂₀ hx₂M hle hμ₁M hη₀ hη_if
  have hpos : 0 < η * scalarRec N α η μ₂ m ^ (N - 1) * (μ₂ - μ₁) :=
    mul_pos (mul_pos hη₀ (pow_pos hx₂₀ _)) (sub_pos.mpr hμ₁₂)
  rw [scalarRec_succ, scalarRec_succ]; linarith

/-- Monotonicity of `scalarRec N α η μ k` with respect to initial scale `α ≤ μ^{1/N}`. -/
theorem scalarRec_mono_alpha {N : ℕ} (hN : 2 ≤ N) {α₁ α₂ η μ : ℝ} (hα₁ : 0 < α₁)
    (hα₁₂ : α₁ ≤ α₂) (hα₂μ : α₂ ≤ μ ^ ((1 : ℝ) / (N : ℝ))) (hμ : 0 < μ) (hη₀ : 0 < η)
    (hη₁ : η < 1 / ((2 * (N : ℝ) - 1) * μ ^ (2 - 2 / (N : ℝ)))) (k : ℕ) :
    scalarRec N α₁ η μ k ≤ scalarRec N α₂ η μ k := by
  set M := μ ^ ((1 : ℝ) / (N : ℝ))
  have hM₀ : 0 < M := Real.rpow_pos_of_pos hμ _
  have hMN : M ^ N = μ := rpow_one_div_pow_nat hμ.le (by omega)
  have hM2 : M ^ (2 * N - 2) = μ ^ (2 - 2 / (N : ℝ)) := rpow_one_div_pow_two_sub hμ.le hN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2N : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
  have hηN : η < 1 / ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))) :=
    lt_of_lt_of_le hη₁ (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hμ.le _)))
  have hη_if : η * ((if 0 ≤ μ then 2 * (N : ℝ) - 1 else 3 * (N : ℝ) - 2) * M ^ (2 * N - 2)) <
      1 := by
    split_ifs
    · rw [hM2]; exact (lt_div_iff₀ (by positivity)).mp hη₁
    · linarith
  have hbd : ∀ α, 0 < α → α ≤ M → ∀ j, 0 < scalarRec N α η μ j ∧ scalarRec N α η μ j ≤ M := by
    intro α hα hαM j
    rcases lt_or_ge (α ^ N) μ with hlt | hge
    · have h := scalarRec_mem_Icc_of_gt hN hα hlt hη₀ hηN j
      exact ⟨lt_of_lt_of_le hα h.1, h.2.2⟩
    · have hηα : η < 1 / ((N : ℝ) * α ^ (2 * N - 2)) :=
        lt_of_lt_of_le hηN (one_div_le_one_div_of_le (by positivity) (by
          rw [← hM2]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.le hαM _) (by positivity)))
      have h := scalarRec_mem_Icc_of_nonneg_le hN hα hμ.le hge hη₀ hηα j
      exact ⟨lt_of_lt_of_le hM₀ h.1, le_trans h.2.2 hαM⟩
  induction k with
  | zero => exact hα₁₂
  | succ k ih =>
      obtain ⟨hx₁₀, hx₁M⟩ := hbd α₁ hα₁ (le_trans hα₁₂ hα₂μ) k
      obtain ⟨hx₂₀, hx₂M⟩ := hbd α₂ (lt_of_lt_of_le hα₁ hα₁₂) hα₂μ k
      have hstep := scalarRec_step_diff_ge hN η μ μ M _ _ hx₁₀ hx₁M hx₂₀ hx₂M ih
        (by rw [abs_of_pos hμ, hMN]) hη₀ hη_if
      rw [sub_self, mul_zero] at hstep
      rw [scalarRec_succ, scalarRec_succ]; linarith

/-! ### 2. Derivative of `g(x)` and Small-Eigenvalue Power Upper Bounds -/

private theorem gFun_hasDerivAt {N : ℕ} (hN : 2 ≤ N) (μ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (N - 1) * (μ - t ^ N))
      (x ^ (N - 2) * (((N : ℝ) - 1) * μ - (2 * (N : ℝ) - 1) * x ^ N)) x := by
  have hd := (hasDerivAt_pow (N - 1) x).mul ((hasDerivAt_const x μ).sub (hasDerivAt_pow N x))
  refine hd.congr_deriv ?_; simp only [Pi.sub_apply]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hp1 : x ^ (N - 1) * x ^ (N - 1) = x ^ (N - 2) * x ^ N := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [show N - 1 - 1 = N - 2 by omega, hcast]; linear_combination -(N : ℝ) * hp1

theorem gFun_monotoneOn {N : ℕ} {μ : ℝ} (hN : 2 ≤ N) (hμ₀ : 0 < μ) :
    MonotoneOn (fun x : ℝ ↦ x ^ (N - 1) * (μ - x ^ N))
      (Set.Icc 0 ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)))) := by
  set xc := (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))
  have hxcN : xc ^ N = cConst N * μ :=
    rpow_one_div_pow_nat (mul_pos (cConst_pos hN) hμ₀).le (by omega)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 xc) (by fun_prop) (by fun_prop)
  rw [interior_Icc]; intro x hx; rw [(gFun_hasDerivAt hN μ x).deriv]
  have hxN : x ^ N ≤ cConst N * μ := by rw [← hxcN]; exact pow_le_pow_left₀ hx.1.le hx.2.le N
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [cConst_def, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hxN
  exact mul_nonneg (pow_nonneg hx.1.le _) (by linarith)

theorem gFun_antitoneOn {N : ℕ} {μ : ℝ} (hN : 2 ≤ N) (hμ₀ : 0 < μ) :
    AntitoneOn (fun x : ℝ ↦ x ^ (N - 1) * (μ - x ^ N))
      (Set.Ici ((cConst N * μ) ^ ((1 : ℝ) / (N : ℝ)))) := by
  set xc := (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))
  have hxc₀ : 0 ≤ xc := Real.rpow_nonneg (mul_pos (cConst_pos hN) hμ₀).le _
  have hxcN : xc ^ N = cConst N * μ :=
    rpow_one_div_pow_nat (mul_pos (cConst_pos hN) hμ₀).le (by omega)
  apply antitoneOn_of_deriv_nonpos (convex_Ici xc) (by fun_prop) (by fun_prop)
  rw [interior_Ici]; intro x hx; rw [(gFun_hasDerivAt hN μ x).deriv]
  have hxN : cConst N * μ ≤ x ^ N := by rw [← hxcN]; exact pow_le_pow_left₀ hxc₀ hx.le N
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [cConst_def, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at hxN
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (le_trans hxc₀ hx.le) _) (by linarith)

/-- Uniform small/tail eigenvalue bound `(d k)^N ≤ α^N / ε'` when `ε' * max μ 0 ≤ α^N`. -/
theorem scalarRec_pow_le_tail {N : ℕ} (hN : 2 ≤ N) {α η ε' μ : ℝ} (hα : 0 < α) (hη₀ : 0 < η)
    (hε'₀ : 0 < ε') (hε'₁ : ε' ≤ 1)
    (hη : η < 1 / ((3 * (N : ℝ) - 2) *
      (max α (|μ| ^ ((1 : ℝ) / (N : ℝ)))) ^ (2 * N - 2)))
    (hμ_ub : ε' * max μ 0 ≤ α ^ N) (k : ℕ) :
    0 ≤ scalarRec N α η μ k ∧ (scalarRec N α η μ k) ^ N ≤ α ^ N / ε' := by
  have hN1 : 1 ≤ N := by omega
  set M := max α (|μ| ^ ((1 : ℝ) / (N : ℝ)))
  have hαM : α ≤ M := le_max_left _ _
  have hμM : |μ| ≤ M ^ N := by
    calc |μ| = (|μ| ^ ((1 : ℝ) / (N : ℝ))) ^ N := (rpow_one_div_pow_nat (abs_nonneg μ) hN1).symm
      _ ≤ M ^ N := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg μ) _) (le_max_right _ _) N
  have hpos := (scalarRec_pos_all hN hα hαM hμM hη₀ hη k).1
  refine ⟨hpos.le, ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_le : (N : ℝ) ≤ 3 * (N : ℝ) - 2 := by linarith
  rcases le_or_gt μ (α ^ N) with hle | hgt
  · have hdk_le_α : scalarRec N α η μ k ≤ α := by
      have hη_α : η < 1 / ((N : ℝ) * α ^ (2 * N - 2)) :=
        lt_of_lt_of_le hη (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul hN_le (pow_le_pow_left₀ hα.le hαM _) (by positivity) (by linarith)))
      by_cases hμ₀ : 0 < μ
      · exact (scalarRec_mem_Icc_of_nonneg_le hN hα hμ₀.le hle hη₀ hη_α k).2.2
      · rcases eq_or_lt_of_le (not_lt.mp hμ₀) with rfl | hμ_neg
        · have hη0 : η < 1 / α ^ (2 * N - 2) :=
            lt_of_lt_of_le hη (one_div_le_one_div_of_le (pow_pos hα _) (by
              calc α ^ (2 * N - 2) = 1 * α ^ (2 * N - 2) := (one_mul _).symm
                _ ≤ (3 * (N : ℝ) - 2) * M ^ (2 * N - 2) :=
                    mul_le_mul (by linarith) (pow_le_pow_left₀ hα.le hαM _) (by positivity)
                      (by linarith)))
          exact (scalarRec_mem_Ioc_of_zero hN hα hη₀ hη0 k).2.2
        · exact (scalarRec_mem_Ioc_of_neg hN hα hμ_neg hη₀ hη k).2.2
    exact le_trans (pow_le_pow_left₀ hpos.le hdk_le_α N)
      (le_div_self (pow_pos hα N).le hε'₀ hε'₁)
  · have hμ₀ : 0 < μ := lt_trans (pow_pos hα N) hgt
    have hαM' : α ≤ μ ^ ((1 : ℝ) / (N : ℝ)) :=
      le_of_pow_le hN1 (Real.rpow_nonneg hμ₀.le _)
        (by rw [rpow_one_div_pow_nat hμ₀.le hN1]; exact hgt.le)
    have hη_μ : η < 1 / ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ))) := by
      refine lt_of_lt_of_le hη (one_div_le_one_div_of_le (by positivity) ?_)
      dsimp only [M]; rw [← rpow_one_div_pow_two_sub hμ₀.le hN, abs_of_pos hμ₀, max_eq_right hαM']
      exact mul_le_mul_of_nonneg_right hN_le (by positivity)
    have hdk_le := (scalarRec_mem_Icc_of_gt hN hα hgt hη₀ hη_μ k).2.2
    have hpow : (scalarRec N α η μ k) ^ N ≤ μ := by
      calc (scalarRec N α η μ k) ^ N ≤ (μ ^ ((1 : ℝ) / (N : ℝ))) ^ N :=
            pow_le_pow_left₀ hpos.le hdk_le N
        _ = μ := rpow_one_div_pow_nat hμ₀.le hN1
    rw [max_eq_left hμ₀.le] at hμ_ub
    exact le_trans hpow ((le_div_iff₀' hε'₀).mpr hμ_ub)

/-- General-`N` small-mode upper bound for `k ≤ t1ThresholdN N μ ε' α η`. -/
theorem scalarRec_pow_le_of_le_t1ThresholdN {N : ℕ} (hN : 2 ≤ N) {α η ε' μ : ℝ}
    (hα : 0 < α) (hε'₀ : 0 < ε') (hε'₁ : ε' < cConst N) (hα_lt : α ^ N < ε' * μ)
    (hη₀ : 0 < η) (hη₁ : η < 1 / ((N : ℝ) * μ ^ (2 - 2 / (N : ℝ)))) {k : ℕ}
    (hk : (k : ℝ) ≤ t1ThresholdN N μ ε' α η) :
    (scalarRec N α η μ k) ^ N ≤ ε' * μ := by
  have hN1 : 1 ≤ N := by omega
  have hμ₀ : 0 < μ := pos_of_mul_pos_right (lt_trans (pow_pos hα N) hα_lt) hε'₀.le
  have hc₁ : cConst N < 1 := cConst_lt_one hN
  have hμ_gt : α ^ N < μ := lt_trans hα_lt (mul_lt_of_lt_one_left hμ₀ (lt_trans hε'₁ hc₁))
  set xk := (ε' * μ) ^ ((1 : ℝ) / (N : ℝ))
  set xc := (cConst N * μ) ^ ((1 : ℝ) / (N : ℝ))
  have hxk₀ : 0 < xk := Real.rpow_pos_of_pos (mul_pos hε'₀ hμ₀) _
  have hxkN : xk ^ N = ε' * μ := rpow_one_div_pow_nat (mul_pos hε'₀ hμ₀).le hN1
  have hxk_lt_xc : xk < xc :=
    Real.rpow_lt_rpow (mul_pos hε'₀ hμ₀).le (mul_lt_mul_of_pos_right hε'₁ hμ₀) (by positivity)
  have hxkN_lt : xk ^ N < μ := by rw [hxkN]; exact mul_lt_of_lt_one_left hμ₀ (lt_trans hε'₁ hc₁)
  have hinv := scalarRec_mem_Icc_of_gt hN hα hμ_gt hη₀ hη₁
  by_contra hgt; push Not at hgt
  have hxk_lt_dk : xk < scalarRec N α η μ k := by
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (lt_of_lt_of_le hα (hinv k).1).le hle N; rw [hxkN] at this; linarith
  classical
  have hex : ∃ j, xk < scalarRec N α η μ j := ⟨k, hxk_lt_dk⟩
  let j₀ := Nat.find hex
  have hj₀_spec : xk < scalarRec N α η μ j₀ := Nat.find_spec hex
  have hj₀_pos : 1 ≤ j₀ := by
    by_contra h0; push Not at h0
    have h0' : j₀ = 0 := by omega
    rw [h0', scalarRec_zero] at hj₀_spec
    have := pow_lt_pow_left₀ hj₀_spec hxk₀.le (by omega : N ≠ 0)
    rw [hxkN] at this; linarith
  set m := j₀ - 1
  have hm_succ : m + 1 = j₀ := Nat.sub_add_cancel hj₀_pos
  have hle_xk : ∀ j ≤ m, scalarRec N α η μ j ≤ xk := fun j hj ↦ by
    by_contra hlt; push Not at hlt; exact Nat.find_min hex (by omega) hlt
  have hg_mono := gFun_monotoneOn hN hμ₀
  have hstep_le : ∀ j ≤ m, ∀ b, scalarRec N α η μ j ≤ b → b ≤ xk →
      tNPlus N μ b (scalarRec N α η μ j) ≤
        (b - scalarRec N α η μ j) /
          (scalarRec N α η μ j ^ (N - 1) * (μ - scalarRec N α η μ j ^ N)) :=
    fun j hj b hab hbxk ↦ by
    set a := scalarRec N α η μ j
    have ha₀ : 0 < a := lt_of_lt_of_le hα (hinv j).1
    have haN : a ^ N < μ := lt_of_le_of_lt (pow_le_pow_left₀ ha₀.le (hle_xk j hj) N) hxkN_lt
    have hbN : b ^ N < μ :=
      lt_of_le_of_lt (pow_le_pow_left₀ (le_trans ha₀.le hab) hbxk N) hxkN_lt
    rw [tNPlus_def]
    have hm := intervalIntegral.integral_mono_on hab (tNPlus_integrable ha₀ hab hbN)
      intervalIntegrable_const fun x hx ↦ one_div_le_one_div_of_le
        (mul_pos (pow_pos ha₀ _) (sub_pos.mpr haN))
        (hg_mono ⟨ha₀.le, le_trans (hle_xk j hj) hxk_lt_xc.le⟩
          ⟨(lt_of_lt_of_le ha₀ hx.1).le, le_trans hx.2 (le_trans hbxk hxk_lt_xc.le)⟩ hx.1)
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at hm
  have hstep_eq : ∀ j ≤ m, (scalarRec N α η μ (j + 1) - scalarRec N α η μ j) /
      (scalarRec N α η μ j ^ (N - 1) * (μ - scalarRec N α η μ j ^ N)) = η := fun j hj ↦ by
    set a := scalarRec N α η μ j
    have ha₀ : 0 < a := lt_of_lt_of_le hα (hinv j).1
    have haN : a ^ N < μ := lt_of_le_of_lt (pow_le_pow_left₀ ha₀.le (hle_xk j hj) N) hxkN_lt
    rw [scalarRec_succ]
    have : a - η * a ^ (N - 1) * (a ^ N - μ) - a = η * (a ^ (N - 1) * (μ - a ^ N)) := by ring
    rw [this, mul_div_cancel_right₀ _ (mul_pos (pow_pos ha₀ _) (sub_pos.mpr haN)).ne']
  have hsum_le : ∀ n ≤ m, tNPlus N μ (scalarRec N α η μ n) α ≤ (n : ℝ) * η := fun n hn ↦ by
    induction n with
    | zero => simp [tNPlus_def, integral_same]
    | succ n ih =>
        have hns : n ≤ m := Nat.le_of_succ_le hn
        have hn1N : scalarRec N α η μ (n + 1) ^ N < μ :=
          lt_of_le_of_lt (pow_le_pow_left₀ (lt_of_lt_of_le hα (hinv (n + 1)).1).le
            (hle_xk (n + 1) hn) N) hxkN_lt
        have := tNPlus_add hα (hinv n).1 (hinv n).2.1 hn1N
        have := hstep_le n hns _ (hinv n).2.1 (hle_xk (n + 1) hn)
        have := hstep_eq n hns
        push_cast; linarith [ih hns]
  have hm_last : tNPlus N μ xk (scalarRec N α η μ m) < η := by
    set a := scalarRec N α η μ m
    have ha₀ : 0 < a := lt_of_lt_of_le hα (hinv m).1
    have haN : a ^ N < μ := lt_of_le_of_lt (pow_le_pow_left₀ ha₀.le (hle_xk m le_rfl) N) hxkN_lt
    have hga₀ : 0 < a ^ (N - 1) * (μ - a ^ N) := mul_pos (pow_pos ha₀ _) (sub_pos.mpr haN)
    have hlt_s : xk - a < scalarRec N α η μ (m + 1) - a := by rw [hm_succ]; linarith
    have := div_lt_div_of_pos_right hlt_s hga₀
    linarith [hstep_le m le_rfl xk (hle_xk m le_rfl) le_rfl, hstep_eq m le_rfl]
  have hadj := tNPlus_add hα (hinv m).1 (hle_xk m le_rfl) hxkN_lt
  have htotal : tNPlus N μ xk α < (j₀ : ℝ) * η := by
    have hm1 : ((m : ℝ) + 1) = (j₀ : ℝ) := by exact_mod_cast hm_succ
    linarith [hsum_le m le_rfl, show ((m : ℝ) + 1) * η = (j₀ : ℝ) * η by rw [hm1]]
  have hk_mul : (j₀ : ℝ) * η ≤ (k : ℝ) * η :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.find_le hxk_lt_dk)) hη₀.le
  rw [t1ThresholdN_def, one_div_mul_eq_div, le_div_iff₀' hη₀] at hk; linarith

end Papers.arxiv_2605_28613
