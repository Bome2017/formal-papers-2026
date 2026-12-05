module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matia Bojović, Saverio Salzo, and
   Massimiliano Pontil, "AdaGrad does not adapt to Hölder-smoothness for composite objectives",
   arXiv:2606.29893 (v1), https://arxiv.org/abs/2606.29893. Original paper copyright (c) 2026
   Matia Bojović, Saverio Salzo, and Massimiliano Pontil, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2606_29893.Model
public import Papers.arxiv_2606_29893.AdaGrad

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence, Nonasymptotic Lower Bound, and Averaged-Iterate Analysis

Formalization of the main lower-bound analysis for one-dimensional composite AdaGrad on the
pathological objective $F_{p,c}(x) = f_{p,c}(x) + \varphi(x)$ (`compositePathologicalObj`),
together with the Hölder-class failure corollary, averaged-iterate extension, Section 4 accumulator
contrasts on the trajectory, and concrete parameter witnesses.

## Main declarations

- **AdaGrad weights, stepsizes, and cancelled recursion on `(compositeSmoothPart p c,
  compositeLinearReg)`**:
  `Papers.arxiv_2606_29893.adaGradWeight_compositeSmoothPart_bounds`,
  `Papers.arxiv_2606_29893.adaGradWeight_compositeSmoothPart_pos`,
  `Papers.arxiv_2606_29893.adaGradStepSize_compositeSmoothPart_bounds`,
  `Papers.arxiv_2606_29893.adaGradStepSize_compositeSmoothPart_le`,
  `Papers.arxiv_2606_29893.adaGradStepSize_compositeSmoothPart_decay`,
  `Papers.arxiv_2606_29893.adaGradIter_compositeSmoothPart_succ`.
- **Sign preservation, monotonicity, negative-initialization counterexample, and convergence to
  `0`**:
  `Papers.arxiv_2606_29893.adaGradIter_compositeSmoothPart_pos_of_pos`,
  `Papers.arxiv_2606_29893.adaGradIter_compositeSmoothPart_neg_of_neg`,
  `Papers.arxiv_2606_29893.adaGradIter_compositeSmoothPart_zero_of_zero`,
  `Papers.arxiv_2606_29893.adaGradIter_compositeSmoothPart_ne_zero`,
  `Papers.arxiv_2606_29893.sign_adaGradIter_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.strictAnti_adaGradIter_compositeSmoothPart_of_pos`,
  `Papers.arxiv_2606_29893.strictMono_adaGradIter_compositeSmoothPart_of_neg`,
  `Papers.arxiv_2606_29893.abs_adaGradIter_compositeSmoothPart_succ`,
  `Papers.arxiv_2606_29893.strictAnti_abs_adaGradIter_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.antitone_abs_adaGradIter_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.not_antitone_adaGradIter_compositeSmoothPart_of_neg`,
  `Papers.arxiv_2606_29893.not_antitone_adaGradIter_witness`,
  `Papers.arxiv_2606_29893.tendsto_adaGradIter_compositeSmoothPart_zero`.
- **Nonasymptotic lower bound and failure of Hölder adaptivity**:
  `Papers.arxiv_2606_29893.compositePathologicalObj_adaGradIter_lower_bound`,
  `Papers.arxiv_2606_29893.exists_composite_holder_adaGrad_lower_bound`,
  `Papers.arxiv_2606_29893.not_adaGrad_holder_rate`.
- **Averaged iterates**:
  `Papers.arxiv_2606_29893.adaGradAvgIter`, `Papers.arxiv_2606_29893.adaGradAvgIter_def`,
  `Papers.arxiv_2606_29893.adaGradAvgIter_one`,
  `Papers.arxiv_2606_29893.abs_le_abs_adaGradAvgIter`,
  `Papers.arxiv_2606_29893.abs_adaGradIter_le_abs_adaGradAvgIter`,
  `Papers.arxiv_2606_29893.compositePathologicalObj_adaGradIter_le_avg`,
  `Papers.arxiv_2606_29893.compositePathologicalObj_adaGradAvgIter_lower_bound`,
  `Papers.arxiv_2606_29893.exists_composite_holder_adaGradAvg_lower_bound`.
- **Section 4 accumulator contrast and concrete intended-domain witness**:
  `Papers.arxiv_2606_29893.gradMapping_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.tendsto_gradMapping_adaGradIter_zero`,
  `Papers.arxiv_2606_29893.stationary_gradMapping_contrast_compositePathologicalObj`,
  `Papers.arxiv_2606_29893.summable_adaGradIter_compositeSmoothPart_diff_sq`,
  `Papers.arxiv_2606_29893.bddAbove_adaGradDiffWeight_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.adaGradDiffStepSize_pos_lower_bound`,
  `Papers.arxiv_2606_29893.exists_adaGradDiffWeight_le_mul_rpow_of_isHolderSmooth1D`,
  `Papers.arxiv_2606_29893.fig1_pathological_witness`.

## Source correspondence

Read against `adagrad_holder.tex` (`arXiv:2606.29893v1`):

- Section 3 (`lines 369–398`):
  `Papers.arxiv_2606_29893.adaGradIter_compositeSmoothPart_succ`,
  `Papers.arxiv_2606_29893.adaGradWeight_compositeSmoothPart_bounds`,
  `Papers.arxiv_2606_29893.adaGradStepSize_compositeSmoothPart_bounds`.
- Lemma 1 (`lines 400–479`):
  `Papers.arxiv_2606_29893.adaGradIter_compositeSmoothPart_pos_of_pos`,
  `Papers.arxiv_2606_29893.adaGradIter_compositeSmoothPart_neg_of_neg`,
  `Papers.arxiv_2606_29893.sign_adaGradIter_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.strictAnti_abs_adaGradIter_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.antitone_abs_adaGradIter_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.not_antitone_adaGradIter_compositeSmoothPart_of_neg`,
  `Papers.arxiv_2606_29893.not_antitone_adaGradIter_witness`,
  `Papers.arxiv_2606_29893.tendsto_adaGradIter_compositeSmoothPart_zero`.
- Theorem 1 (`lines 481–631`):
  `Papers.arxiv_2606_29893.compositePathologicalObj_adaGradIter_lower_bound`.
- Corollary 1 (`lines 633–663`) & Contributions (`lines 114–136`):
  `Papers.arxiv_2606_29893.exists_composite_holder_adaGrad_lower_bound`,
  `Papers.arxiv_2606_29893.not_adaGrad_holder_rate`.
- Remark 2 (`Averaged iterate`, `lines 664–685`):
  `Papers.arxiv_2606_29893.adaGradAvgIter`,
  `Papers.arxiv_2606_29893.abs_adaGradIter_le_abs_adaGradAvgIter`,
  `Papers.arxiv_2606_29893.compositePathologicalObj_adaGradIter_le_avg`,
  `Papers.arxiv_2606_29893.compositePathologicalObj_adaGradAvgIter_lower_bound`,
  `Papers.arxiv_2606_29893.exists_composite_holder_adaGradAvg_lower_bound`.
- Section 4 (`lines 687–741`) & Figure 1 (`lines 170–260`):
  `Papers.arxiv_2606_29893.adaGradStepSize_compositeSmoothPart_decay`,
  `Papers.arxiv_2606_29893.gradMapping_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.tendsto_gradMapping_adaGradIter_zero`,
  `Papers.arxiv_2606_29893.stationary_gradMapping_contrast_compositePathologicalObj`,
  `Papers.arxiv_2606_29893.summable_adaGradIter_compositeSmoothPart_diff_sq`,
  `Papers.arxiv_2606_29893.bddAbove_adaGradDiffWeight_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.adaGradDiffStepSize_pos_lower_bound`,
  `Papers.arxiv_2606_29893.exists_adaGradDiffWeight_le_mul_rpow_of_isHolderSmooth1D`,
  `Papers.arxiv_2606_29893.fig1_pathological_witness`.
-/

@[expose] public section

noncomputable section

open Filter Set BigOperators
open scoped NNReal Topology

namespace Papers.arxiv_2606_29893

/-! ### Specialized weights, stepsizes, and cancelled AdaGrad recursion -/

section SpecializedAdaGrad

private lemma adaGradIter_compositeLinearReg_eq (f : ℝ → ℝ) (ε η x₀ : ℝ) :
    adaGradIter f (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ =
      adaGradIter f (fun y : ℝ ↦ (y : EReal)) ε η x₀ := by
  have hfun : (fun y : ℝ ↦ (compositeLinearReg y : EReal)) = fun y : ℝ ↦ (y : EReal) :=
    funext fun y ↦ by simp only [compositeLinearReg_apply]
  rw [hfun]

/-- Two-sided growth bounds for the AdaGrad weight `adaGradWeight (compositeSmoothPart p c)`
along any sequence `x : ℕ → ℝ`:
`ε + (1 - c) * √(n + 1) ≤ w_n ≤ ε + (1 + c) * √(n + 1)` for `2 < p` and `c ∈ Set.Ioo 0 1`. -/
theorem adaGradWeight_compositeSmoothPart_bounds {p c : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (ε : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ε + (1 - c) * Real.sqrt ((n : ℝ) + 1) ≤ adaGradWeight (compositeSmoothPart p c) x ε n ∧
      adaGradWeight (compositeSmoothPart p c) x ε n ≤ ε + (1 + c) * Real.sqrt ((n : ℝ) + 1) := by
  refine ⟨?_, ?_⟩
  · exact adaGradWeight_ge_of_abs_deriv_ge (by linarith [hc.2]) fun k _ ↦
      (abs_deriv_compositeSmoothPart_bounds hp hc.1.le hc.2.le (x k)).1
  · exact adaGradWeight_le_of_abs_deriv_le fun k _ ↦
      (abs_deriv_compositeSmoothPart_bounds hp hc.1.le hc.2.le (x k)).2

/-- Strict positivity of `adaGradWeight (compositeSmoothPart p c) x ε n` for `2 < p`,
`c ∈ Set.Ioo 0 1`, and `0 ≤ ε` (including `ε = 0`). -/
theorem adaGradWeight_compositeSmoothPart_pos {p c ε : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (x : ℕ → ℝ) (n : ℕ) :
    0 < adaGradWeight (compositeSmoothPart p c) x ε n := by
  have hlow := (adaGradWeight_compositeSmoothPart_bounds hp hc ε x n).1
  have hpos : 0 < (1 - c) * Real.sqrt ((n : ℝ) + 1) :=
    mul_pos (sub_pos.2 hc.2) (Real.sqrt_pos.2 (by positivity))
  linarith

/-- Two-sided stepsize bounds for `adaGradStepSize (compositeSmoothPart p c)` when `2 < p`,
`c ∈ Set.Ioo 0 1`, `0 ≤ ε`, and `0 < η`. -/
theorem adaGradStepSize_compositeSmoothPart_bounds {p c ε η : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη : 0 < η) (x : ℕ → ℝ) (n : ℕ) :
    η / (ε + (1 + c) * Real.sqrt ((n : ℝ) + 1)) ≤
        adaGradStepSize (compositeSmoothPart p c) x ε η n ∧
      adaGradStepSize (compositeSmoothPart p c) x ε η n ≤
        η / (ε + (1 - c) * Real.sqrt ((n : ℝ) + 1)) := by
  have hw := adaGradWeight_compositeSmoothPart_bounds hp hc ε x n
  have hwpos := adaGradWeight_compositeSmoothPart_pos hp hc hε x n
  have hlowpos : 0 < ε + (1 - c) * Real.sqrt ((n : ℝ) + 1) := by
    have hpos : 0 < (1 - c) * Real.sqrt ((n : ℝ) + 1) :=
      mul_pos (sub_pos.2 hc.2) (Real.sqrt_pos.2 (by positivity))
    linarith
  rw [adaGradStepSize_def]
  exact ⟨div_le_div_of_nonneg_left hη.le hwpos hw.2,
    div_le_div_of_nonneg_left hη.le hlowpos hw.1⟩

/-- Uniform stepsize upper bound `adaGradStepSize (compositeSmoothPart p c) x ε η n ≤ η / (1 - c)`
for `2 < p`, `c ∈ Set.Ioo 0 1`, `0 ≤ ε`, and `0 ≤ η`. -/
theorem adaGradStepSize_compositeSmoothPart_le {p c ε η : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (x : ℕ → ℝ) (n : ℕ) :
    adaGradStepSize (compositeSmoothPart p c) x ε η n ≤ η / (1 - c) := by
  have h1c : 0 < 1 - c := sub_pos.2 hc.2
  have hsqrt1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hwlow : 1 - c ≤ adaGradWeight (compositeSmoothPart p c) x ε n := by
    have hbd := (adaGradWeight_compositeSmoothPart_bounds hp hc ε x n).1
    nlinarith
  rw [adaGradStepSize_def]
  exact div_le_div_of_nonneg_left hη h1c hwlow

/-- `O(n ^ (-1/2))` stepsize decay on `(compositeSmoothPart p c, compositeLinearReg)` for all
`n ≥ 1`: `η / ((ε + (1 + c) * √2) * √n) ≤ γ_n ≤ (η / (1 - c)) * n ^ (-1/2)`. -/
theorem adaGradStepSize_compositeSmoothPart_decay {p c ε η : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη : 0 < η) (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (η / (ε + (1 + c) * Real.sqrt 2)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        adaGradStepSize (compositeSmoothPart p c) x ε η n ∧
      adaGradStepSize (compositeSmoothPart p c) x ε η n ≤
        (η / (1 - c)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hrpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le]
  have hb := adaGradStepSize_compositeSmoothPart_bounds hp hc hε hη x n
  refine ⟨?_, ?_⟩
  · have hn_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt hn_le
    have h1s : 1 ≤ Real.sqrt (n : ℝ) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hεs : ε ≤ ε * Real.sqrt (n : ℝ) := by nlinarith
    have hc0 : 0 ≤ 1 + c := by linarith [hc.1]
    have hden_le : ε + (1 + c) * Real.sqrt ((n : ℝ) + 1) ≤
        (ε + (1 + c) * Real.sqrt 2) * Real.sqrt (n : ℝ) := by
      have hmul : (1 + c) * Real.sqrt ((n : ℝ) + 1) ≤ (1 + c) * (Real.sqrt 2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hc0
      linarith
    have hden_pos : 0 < ε + (1 + c) * Real.sqrt ((n : ℝ) + 1) := by
      have h1 : 0 < (1 + c) * Real.sqrt ((n : ℝ) + 1) :=
        mul_pos (by linarith [hc.1]) (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < n + 1))
      linarith
    have hdiv := div_le_div_of_nonneg_left hη.le hden_pos hden_le
    have hcoeff_ne : ε + (1 + c) * Real.sqrt 2 ≠ 0 := by
      have h2pos : 0 < (1 + c) * Real.sqrt 2 :=
        mul_pos (by linarith [hc.1]) (Real.sqrt_pos.2 zero_lt_two)
      linarith
    rw [hrpow]
    calc (η / (ε + (1 + c) * Real.sqrt 2)) * (Real.sqrt (n : ℝ))⁻¹
        = η / ((ε + (1 + c) * Real.sqrt 2) * Real.sqrt (n : ℝ)) := by
          field_simp [hcoeff_ne, hsqrt_pos.ne']
      _ ≤ η / (ε + (1 + c) * Real.sqrt ((n : ℝ) + 1)) := hdiv
      _ ≤ adaGradStepSize (compositeSmoothPart p c) x ε η n := hb.1
  · have hsqrt_ge : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have h1c : 0 < 1 - c := sub_pos.2 hc.2
    have hden_ge : (1 - c) * Real.sqrt (n : ℝ) ≤ ε + (1 - c) * Real.sqrt ((n : ℝ) + 1) := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_left hη.le (mul_pos h1c hsqrt_pos) hden_ge
    rw [hrpow]
    calc adaGradStepSize (compositeSmoothPart p c) x ε η n
        ≤ η / (ε + (1 - c) * Real.sqrt ((n : ℝ) + 1)) := hb.2
      _ ≤ η / ((1 - c) * Real.sqrt (n : ℝ)) := hdiv
      _ = (η / (1 - c)) * (Real.sqrt (n : ℝ))⁻¹ := by
          field_simp [h1c.ne', hsqrt_pos.ne']

/-- Exact cancellation of the linear part `-x` and `φ(x) = x` in the AdaGrad update:
`x_{n + 1} = x_n - γ_n * g'_{p,c}(x_n)` whenever `2 < p`, `0 ≤ ε`, and `0 ≤ η`. -/
theorem adaGradIter_compositeSmoothPart_succ {p c ε η x₀ : ℝ} (hp : 2 < p) (hε : 0 ≤ ε)
    (hη : 0 ≤ η) (n : ℕ) :
    adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
        (n + 1) =
      adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ n -
        adaGradStepSize (compositeSmoothPart p c)
            (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
              ε η x₀)
            ε η n *
          huberPowerDeriv p c
            (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
              ε η x₀ n) := by
  rw [adaGradIter_compositeLinearReg_eq, adaGradIter_succ_linear_id hε hη n,
    deriv_compositeSmoothPart hp c]
  ring

end SpecializedAdaGrad

/-! ### Constant sign, monotonicity, negative-initialization counterexample, and convergence to
`0` -/

section ConvergenceToZero

private lemma adaGradStepSize_mul_lip_lt_one {p c ε η : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη₁ : η < (1 - c) / (c * (p - 1))) (x : ℕ → ℝ) (n : ℕ) :
    adaGradStepSize (compositeSmoothPart p c) x ε η n * (c * (p - 1)) < 1 := by
  have h1c : 0 < 1 - c := sub_pos.2 hc.2
  have hL : 0 < c * (p - 1) := mul_pos hc.1 (by linarith)
  by_cases hη₀ : 0 ≤ η
  · have hstep := adaGradStepSize_compositeSmoothPart_le hp hc hε hη₀ x n
    calc adaGradStepSize (compositeSmoothPart p c) x ε η n * (c * (p - 1))
        ≤ (η / (1 - c)) * (c * (p - 1)) := mul_le_mul_of_nonneg_right hstep hL.le
      _ < ((1 - c) / (c * (p - 1)) / (1 - c)) * (c * (p - 1)) := by
          gcongr
      _ = ((1 - c) / (1 - c)) * ((c * (p - 1)) / (c * (p - 1))) := by ring
      _ = 1 := by rw [div_self h1c.ne', div_self hL.ne', mul_one]
  · push Not at hη₀
    have hw := adaGradWeight_compositeSmoothPart_pos hp hc hε x n
    rw [adaGradStepSize_def]
    have hneg : η / adaGradWeight (compositeSmoothPart p c) x ε n < 0 :=
      div_neg_of_neg_of_pos hη₀ hw
    nlinarith

private lemma adaGradIter_step_pos {p c ε η x₀ : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) {n : ℕ}
    (hpos : 0 < adaGradIter (compositeSmoothPart p c)
      (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ n) :
    0 < adaGradIter (compositeSmoothPart p c)
        (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ (n + 1) ∧
      adaGradIter (compositeSmoothPart p c)
          (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ (n + 1) <
        adaGradIter (compositeSmoothPart p c)
          (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ n := by
  let x := adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
  change 0 < x (n + 1) ∧ x (n + 1) < x n
  have hrec := adaGradIter_compositeSmoothPart_succ (c := c) (x₀ := x₀) hp hε hη₀.le n
  have hγpos : 0 < adaGradStepSize (compositeSmoothPart p c) x ε η n :=
    adaGradStepSize_pos hη₀ (adaGradWeight_compositeSmoothPart_pos hp hc hε x n)
  have hgpos : 0 < huberPowerDeriv p c (x n) := huberPowerDeriv_pos_of_pos hc.1 hpos
  have hgnonneg : 0 ≤ huberPowerDeriv p c (x n) := hgpos.le
  have hgle : huberPowerDeriv p c (x n) ≤ c * (p - 1) * x n := by
    have hbd := abs_huberPowerDeriv_le_mul_abs hp hc.1.le (x n)
    rwa [abs_of_nonneg hgnonneg, abs_of_pos hpos] at hbd
  have hγL := adaGradStepSize_mul_lip_lt_one hp hc hε hη₁ x n
  refine ⟨?_, ?_⟩
  · have hmul : adaGradStepSize (compositeSmoothPart p c) x ε η n * huberPowerDeriv p c (x n) ≤
        adaGradStepSize (compositeSmoothPart p c) x ε η n * (c * (p - 1) * x n) :=
      mul_le_mul_of_nonneg_left hgle hγpos.le
    have hgt :
        0 < (1 - adaGradStepSize (compositeSmoothPart p c) x ε η n * (c * (p - 1))) * x n :=
      mul_pos (sub_pos.2 hγL) hpos
    linarith
  · have hprod :
        0 < adaGradStepSize (compositeSmoothPart p c) x ε η n * huberPowerDeriv p c (x n) :=
      mul_pos hγpos hgpos
    linarith

private lemma adaGradIter_step_neg {p c ε η x₀ : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) {n : ℕ}
    (hneg : adaGradIter (compositeSmoothPart p c)
      (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ n < 0) :
    adaGradIter (compositeSmoothPart p c)
          (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ n <
        adaGradIter (compositeSmoothPart p c)
          (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ (n + 1) ∧
      adaGradIter (compositeSmoothPart p c)
          (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ (n + 1) < 0 := by
  let x := adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
  change x n < x (n + 1) ∧ x (n + 1) < 0
  have hrec := adaGradIter_compositeSmoothPart_succ (c := c) (x₀ := x₀) hp hε hη₀.le n
  have hγpos : 0 < adaGradStepSize (compositeSmoothPart p c) x ε η n :=
    adaGradStepSize_pos hη₀ (adaGradWeight_compositeSmoothPart_pos hp hc hε x n)
  have hgneg : huberPowerDeriv p c (x n) < 0 := huberPowerDeriv_neg_of_neg hc.1 hneg
  have hgle : -(c * (p - 1) * (-x n)) ≤ huberPowerDeriv p c (x n) := by
    have hbd := abs_huberPowerDeriv_le_mul_abs hp hc.1.le (x n)
    rw [abs_of_neg hgneg, abs_of_neg hneg] at hbd
    linarith
  have hγL := adaGradStepSize_mul_lip_lt_one hp hc hε hη₁ x n
  refine ⟨?_, ?_⟩
  · have hprod :
        adaGradStepSize (compositeSmoothPart p c) x ε η n * huberPowerDeriv p c (x n) < 0 :=
      mul_neg_of_pos_of_neg hγpos hgneg
    linarith
  · have hmul : adaGradStepSize (compositeSmoothPart p c) x ε η n * (-(c * (p - 1) * (-x n))) ≤
        adaGradStepSize (compositeSmoothPart p c) x ε η n * huberPowerDeriv p c (x n) :=
      mul_le_mul_of_nonneg_left hgle hγpos.le
    have hlt :
        (1 - adaGradStepSize (compositeSmoothPart p c) x ε η n * (c * (p - 1))) * x n < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.2 hγL) hneg
    linarith

/-- Sign preservation for positive initialization: if `0 < x₀`, then `0 < x_n` for all `n`. -/
theorem adaGradIter_compositeSmoothPart_pos_of_pos {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1)))
    (hx₀ : 0 < x₀) (n : ℕ) :
    0 < adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
      ε η x₀ n := by
  induction n with
  | zero => simpa using hx₀
  | succ k ih => exact (adaGradIter_step_pos hp hc hε hη₀ hη₁ ih).1

/-- Sign preservation for negative initialization: if `x₀ < 0`, then `x_n < 0` for all `n`. -/
theorem adaGradIter_compositeSmoothPart_neg_of_neg {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1)))
    (hx₀ : x₀ < 0) (n : ℕ) :
    adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
      ε η x₀ n < 0 := by
  induction n with
  | zero => simpa using hx₀
  | succ k ih => exact (adaGradIter_step_neg hp hc hε hη₀ hη₁ ih).2

/-- Fixed-point stationarity at `x₀ = 0`: `adaGradIter ... 0 n = 0` for all `n : ℕ`. -/
theorem adaGradIter_compositeSmoothPart_zero_of_zero {p c ε η : ℝ} (hp : 2 < p) (hε : 0 ≤ ε)
    (hη : 0 ≤ η) (n : ℕ) :
    adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
      ε η 0 n = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [adaGradIter_compositeSmoothPart_succ (c := c) hp hε hη k, ih,
        huberPowerDeriv_zero (lt_trans one_lt_two hp) c, mul_zero, sub_zero]

/-- Nonvanishing of iterates for `x₀ ≠ 0`: every `x_n ≠ 0`. -/
theorem adaGradIter_compositeSmoothPart_ne_zero {p c ε η x₀ : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) (hx₀ : x₀ ≠ 0) (n : ℕ) :
    adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
      ε η x₀ n ≠ 0 := by
  rcases hx₀.lt_or_gt with hlt | hgt
  · exact (adaGradIter_compositeSmoothPart_neg_of_neg hp hc hε hη₀ hη₁ hlt n).ne
  · exact (adaGradIter_compositeSmoothPart_pos_of_pos hp hc hε hη₀ hη₁ hgt n).ne'

/-- Constant sign along the entire AdaGrad trajectory: `Real.sign (x_n) = Real.sign x₀`. -/
theorem sign_adaGradIter_compositeSmoothPart {p c ε η x₀ : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) (n : ℕ) :
    Real.sign (adaGradIter (compositeSmoothPart p c)
      (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ n) = Real.sign x₀ := by
  rcases lt_trichotomy x₀ 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg (adaGradIter_compositeSmoothPart_neg_of_neg hp hc hε hη₀ hη₁ hlt n),
      Real.sign_of_neg hlt]
  · rw [adaGradIter_compositeSmoothPart_zero_of_zero hp hε hη₀.le n]
  · rw [Real.sign_of_pos (adaGradIter_compositeSmoothPart_pos_of_pos hp hc hε hη₀ hη₁ hgt n),
      Real.sign_of_pos hgt]

/-- For `0 < x₀`, the AdaGrad iterates form a strictly decreasing sequence. -/
theorem strictAnti_adaGradIter_compositeSmoothPart_of_pos {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1)))
    (hx₀ : 0 < x₀) :
    StrictAnti (adaGradIter (compositeSmoothPart p c)
      (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀) :=
  strictAnti_nat_of_succ_lt fun k ↦
    (adaGradIter_step_pos hp hc hε hη₀ hη₁
      (adaGradIter_compositeSmoothPart_pos_of_pos hp hc hε hη₀ hη₁ hx₀ k)).2

/-- For `x₀ < 0`, the AdaGrad iterates form a strictly increasing sequence. -/
theorem strictMono_adaGradIter_compositeSmoothPart_of_neg {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1)))
    (hx₀ : x₀ < 0) :
    StrictMono (adaGradIter (compositeSmoothPart p c)
      (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀) :=
  strictMono_nat_of_lt_succ fun k ↦
    (adaGradIter_step_neg hp hc hε hη₀ hη₁
      (adaGradIter_compositeSmoothPart_neg_of_neg hp hc hε hη₀ hη₁ hx₀ k)).1

/-- Radial recursion `|x_{n + 1}| = |x_n| - γ_n * g'_{p,c}(|x_n|)` valid for every `x₀ : ℝ`. -/
theorem abs_adaGradIter_compositeSmoothPart_succ {p c ε η x₀ : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) (n : ℕ) :
    |adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
        ε η x₀ (n + 1)| =
      |adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
          ε η x₀ n| -
        adaGradStepSize (compositeSmoothPart p c)
            (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
              ε η x₀)
            ε η n *
          huberPowerDeriv p c
            |adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
              ε η x₀ n| := by
  let x := adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
  change |x (n + 1)| = |x n| - adaGradStepSize (compositeSmoothPart p c) x ε η n *
    huberPowerDeriv p c |x n|
  have hrec := adaGradIter_compositeSmoothPart_succ (c := c) (x₀ := x₀) hp hε hη₀.le n
  rcases lt_trichotomy x₀ 0 with hlt | rfl | hgt
  · have hx_n := adaGradIter_compositeSmoothPart_neg_of_neg hp hc hε hη₀ hη₁ hlt n
    have hx_s := adaGradIter_compositeSmoothPart_neg_of_neg hp hc hε hη₀ hη₁ hlt (n + 1)
    rw [abs_of_neg hx_s, abs_of_neg hx_n, huberPowerDeriv_neg, hrec]
    ring
  · have hx_n := adaGradIter_compositeSmoothPart_zero_of_zero (c := c) hp hε hη₀.le n
    have hx_s := adaGradIter_compositeSmoothPart_zero_of_zero (c := c) hp hε hη₀.le (n + 1)
    dsimp only [x]
    rw [hx_n, hx_s, abs_zero, huberPowerDeriv_zero (lt_trans one_lt_two hp) c, mul_zero, sub_zero]
  · have hx_n := adaGradIter_compositeSmoothPart_pos_of_pos hp hc hε hη₀ hη₁ hgt n
    have hx_s := adaGradIter_compositeSmoothPart_pos_of_pos hp hc hε hη₀ hη₁ hgt (n + 1)
    rw [abs_of_pos hx_s, abs_of_pos hx_n, hrec]

/-- For `x₀ ≠ 0`, the absolute magnitudes `(fun n ↦ |x_n|)` are strictly decreasing. -/
theorem strictAnti_abs_adaGradIter_compositeSmoothPart {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1)))
    (hx₀ : x₀ ≠ 0) :
    StrictAnti (fun n ↦ |adaGradIter (compositeSmoothPart p c)
      (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ n|) := by
  let x := adaGradIter (compositeSmoothPart p c)
    (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [abs_adaGradIter_compositeSmoothPart_succ hp hc hε hη₀ hη₁ k]
  have hpos : 0 < |x k| :=
    abs_pos.2 (adaGradIter_compositeSmoothPart_ne_zero hp hc hε hη₀ hη₁ hx₀ k)
  have hγ : 0 < adaGradStepSize (compositeSmoothPart p c) x ε η k :=
    adaGradStepSize_pos hη₀ (adaGradWeight_compositeSmoothPart_pos hp hc hε x k)
  have hg : 0 < huberPowerDeriv p c |x k| := huberPowerDeriv_pos_of_pos hc.1 hpos
  change |x k| - adaGradStepSize (compositeSmoothPart p c) x ε η k *
    huberPowerDeriv p c |x k| < |x k|
  nlinarith

/-- For every initialization `x₀ : ℝ`, the absolute magnitudes `(fun n ↦ |x_n|)` are
nonincreasing (`Antitone`). -/
theorem antitone_abs_adaGradIter_compositeSmoothPart {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) :
    Antitone (fun n ↦ |adaGradIter (compositeSmoothPart p c)
      (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ n|) := by
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · intro m n _
    dsimp only
    rw [adaGradIter_compositeSmoothPart_zero_of_zero (c := c) hp hε hη₀.le m,
      adaGradIter_compositeSmoothPart_zero_of_zero (c := c) hp hε hη₀.le n]
  · exact (strictAnti_abs_adaGradIter_compositeSmoothPart hp hc hε hη₀ hη₁ hx₀).antitone

/-- Disproof of literal `Antitone x` when `x₀ < 0`: for any `p > 2`, `c ∈ (0, 1)`, `ε ≥ 0`,
`0 < η < (1 - c) / (c * (p - 1))`, and `x₀ < 0`, the AdaGrad sequence `(x_n)` is not
nonincreasing. -/
theorem not_antitone_adaGradIter_compositeSmoothPart_of_neg {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1)))
    (hx₀ : x₀ < 0) :
    ¬ Antitone (adaGradIter (compositeSmoothPart p c)
      (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀) := by
  intro hanti
  have hinc := strictMono_adaGradIter_compositeSmoothPart_of_neg hp hc hε hη₀ hη₁ hx₀
    (Nat.zero_lt_one)
  have hdec := hanti (Nat.zero_le 1)
  linarith

/-- Concrete counterexample satisfying every standing and local assumption (`p = 4 > 2`,
`c = 1/2 ∈ (0, 1)`, `ε = 0 ≥ 0`, `0 < η = 1/4 < (1 - 1/2) / (1/2 * (4 - 1)) = 1/3`,
`x₀ = -1 ≠ 0`) for which `adaGradIter` is not nonincreasing (`x_0 = -1 < x_1`). -/
theorem not_antitone_adaGradIter_witness :
    let p : ℝ := 4
    let c : ℝ := 1 / 2
    let ε : ℝ := 0
    let η : ℝ := 1 / 4
    let x₀ : ℝ := -1
    2 < p ∧ c ∈ Ioo 0 1 ∧ 0 ≤ ε ∧ 0 < η ∧ η < (1 - c) / (c * (p - 1)) ∧ x₀ ≠ 0 ∧
      ¬ Antitone (adaGradIter (compositeSmoothPart p c)
        (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀) := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, le_rfl, by norm_num, by norm_num, by norm_num,
    not_antitone_adaGradIter_compositeSmoothPart_of_neg (by norm_num) ⟨by norm_num, by norm_num⟩
      le_rfl (by norm_num) (by norm_num) (by norm_num)⟩

/-- Global convergence of the AdaGrad iterates `(x_n)` to the composite minimizer `0` under
`2 < p`, `c ∈ Set.Ioo 0 1`, `0 ≤ ε`, and `0 < η < (1 - c) / (c * (p - 1))`. -/
theorem tendsto_adaGradIter_compositeSmoothPart_zero {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) :
    Tendsto
      (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀)
      atTop (𝓝 0) := by
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · have hzero :
        adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
          ε η 0 = fun _ ↦ 0 :=
      funext (adaGradIter_compositeSmoothPart_zero_of_zero hp hε hη₀.le)
    rw [hzero]
    exact tendsto_const_nhds
  · let x := adaGradIter (compositeSmoothPart p c)
      (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
    let r : ℕ → ℝ := fun n ↦ |x n|
    have hr_anti : Antitone r := antitone_abs_adaGradIter_compositeSmoothPart hp hc hε hη₀ hη₁
    have hr_bdd : BddBelow (range r) := ⟨0, by rintro _ ⟨n, rfl⟩; exact abs_nonneg _⟩
    have htend : Tendsto r atTop (𝓝 (⨅ n, r n)) := tendsto_atTop_ciInf hr_anti hr_bdd
    set rBar : ℝ := ⨅ n, r n
    have hrBar_nonneg : 0 ≤ rBar := le_ciInf fun n ↦ abs_nonneg (x n)
    have hrBar_eq : rBar = 0 := by
      by_contra hrBar_ne
      have hrBar_pos : 0 < rBar := hrBar_nonneg.lt_of_ne' hrBar_ne
      set a : ℝ := huberPowerDeriv p c rBar
      have ha_pos : 0 < a := huberPowerDeriv_pos_of_pos hc.1 hrBar_pos
      have hg_ge : ∀ k : ℕ, a ≤ huberPowerDeriv p c (r k) := fun k ↦
        monotone_huberPowerDeriv hp hc.1.le (ciInf_le hr_bdd k)
      have hd_pos : 0 < η * a := mul_pos hη₀ ha_pos
      have hden_pos : 0 < ε + 1 + c := by linarith [hc.1]
      set N : ℕ := Nat.ceil (((ε + 1 + c) * r 0 / (η * a)) ^ 2) + 1
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos _)
      have hstep_ge : ∀ k ∈ Finset.range N,
          η * a / ((ε + 1 + c) * Real.sqrt (N : ℝ)) ≤ r k - r (k + 1) := fun k hk ↦ by
        have hkN : k + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
        have hsqrt1 : 1 ≤ Real.sqrt ((k : ℝ) + 1) := by
          conv_lhs => rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hsqrtN : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt (N : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hkN)
        have h1N : 1 ≤ Real.sqrt (N : ℝ) := hsqrt1.trans hsqrtN
        have hw_le : adaGradWeight (compositeSmoothPart p c) x ε k ≤
            (ε + 1 + c) * Real.sqrt (N : ℝ) := by
          have hw := (adaGradWeight_compositeSmoothPart_bounds hp hc ε x k).2
          have hc0 : 0 ≤ 1 + c := by linarith [hc.1]
          nlinarith
        have hγ_ge : η / ((ε + 1 + c) * Real.sqrt (N : ℝ)) ≤
            adaGradStepSize (compositeSmoothPart p c) x ε η k := by
          rw [adaGradStepSize_def]
          exact div_le_div_of_nonneg_left hη₀.le
            (adaGradWeight_compositeSmoothPart_pos hp hc hε x k) hw_le
        have hrec : r (k + 1) = r k - adaGradStepSize (compositeSmoothPart p c) x ε η k *
            huberPowerDeriv p c (r k) :=
          abs_adaGradIter_compositeSmoothPart_succ hp hc hε hη₀ hη₁ k
        have hmul : (η / ((ε + 1 + c) * Real.sqrt (N : ℝ))) * a ≤
            adaGradStepSize (compositeSmoothPart p c) x ε η k * huberPowerDeriv p c (r k) :=
          mul_le_mul hγ_ge (hg_ge k) ha_pos.le
            (adaGradStepSize_nonneg hε hη₀.le k)
        calc η * a / ((ε + 1 + c) * Real.sqrt (N : ℝ))
            = (η / ((ε + 1 + c) * Real.sqrt (N : ℝ))) * a := by ring
          _ ≤ adaGradStepSize (compositeSmoothPart p c) x ε η k * huberPowerDeriv p c (r k) := hmul
          _ = r k - r (k + 1) := by linarith
      have hsum_ge : (N : ℝ) * (η * a / ((ε + 1 + c) * Real.sqrt (N : ℝ))) ≤
          ∑ k ∈ Finset.range N, (r k - r (k + 1)) := by
        have hconst : ∑ _k ∈ Finset.range N, η * a / ((ε + 1 + c) * Real.sqrt (N : ℝ)) =
            (N : ℝ) * (η * a / ((ε + 1 + c) * Real.sqrt (N : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← hconst]
        exact Finset.sum_le_sum hstep_ge
      have htel : ∑ k ∈ Finset.range N, (r k - r (k + 1)) = r 0 - r N := by
        simpa using Finset.sum_range_sub' r N
      have hrN_nn : 0 ≤ r N := abs_nonneg _
      have hsqrt_simp : (N : ℝ) * (η * a / ((ε + 1 + c) * Real.sqrt (N : ℝ))) =
          (η * a / (ε + 1 + c)) * Real.sqrt (N : ℝ) := by
        have hsnz : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN_pos).ne'
        have hdiv : (N : ℝ) / Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) := by
          rw [div_eq_iff hsnz, Real.mul_self_sqrt hN_pos.le]
        calc (N : ℝ) * (η * a / ((ε + 1 + c) * Real.sqrt (N : ℝ)))
            = (η * a / (ε + 1 + c)) * ((N : ℝ) / Real.sqrt (N : ℝ)) := by
              field_simp [hden_pos.ne', hsnz]
          _ = (η * a / (ε + 1 + c)) * Real.sqrt (N : ℝ) := by rw [hdiv]
      have hgt_N : (((ε + 1 + c) * r 0 / (η * a)) ^ 2) < (N : ℝ) := by
        have hceil := Nat.le_ceil (((ε + 1 + c) * r 0 / (η * a)) ^ 2)
        have h1 : (((ε + 1 + c) * r 0 / (η * a)) ^ 2) ≤
            (Nat.ceil (((ε + 1 + c) * r 0 / (η * a)) ^ 2) : ℝ) := hceil
        have h2 : (N : ℝ) = (Nat.ceil (((ε + 1 + c) * r 0 / (η * a)) ^ 2) : ℝ) + 1 := by
          simp [N]
        linarith
      have hsqrt_gt : (ε + 1 + c) * r 0 / (η * a) < Real.sqrt (N : ℝ) := by
        have hnn : 0 ≤ (ε + 1 + c) * r 0 / (η * a) := by positivity
        conv_lhs => rw [← Real.sqrt_sq hnn]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt_N
      have hbig : r 0 < (η * a / (ε + 1 + c)) * Real.sqrt (N : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hsqrt_gt (div_pos hd_pos hden_pos)
        have hcancel : (η * a / (ε + 1 + c)) * ((ε + 1 + c) * r 0 / (η * a)) = r 0 := by
          field_simp [hden_pos.ne', hd_pos.ne']
        linarith
      linarith
    rw [hrBar_eq] at htend
    exact (tendsto_zero_iff_abs_tendsto_zero x).2 htend

end ConvergenceToZero

/-! ### Nonasymptotic lower bound and failure of Hölder adaptivity -/

section NonasymptoticLowerBound

private lemma rpow_neg_sub_one_le {q θ : ℝ} (hq : 0 < q) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1 / 2) :
    (1 - θ) ^ (-q) - 1 ≤ q * (2 : ℝ) ^ (q + 1) * θ := by
  let φ : ℝ → ℝ := fun t ↦ (1 - t) ^ (-q)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivWithinAt φ (q * (1 - t) ^ (-(q + 1))) (Icc (0 : ℝ) (1 / 2)) t := fun t ht ↦ by
    have h1t_ne : 1 - t ≠ 0 := by linarith [ht.2]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa [Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hpow := hlin.rpow_const (p := -q) (Or.inl h1t_ne)
    have heq : (-1 : ℝ) * (-q) * (1 - t) ^ (-q - 1) = q * (1 - t) ^ (-(q + 1)) := by
      rw [show -q - 1 = -(q + 1) by ring]; ring
    rw [heq] at hpow
    exact hpow.hasDerivWithinAt
  have hbd : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      ‖q * (1 - t) ^ (-(q + 1))‖ ≤ q * (2 : ℝ) ^ (q + 1) := fun t ht ↦ by
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have hpow_le : (1 - t) ^ (-(q + 1)) ≤ (2 : ℝ) ^ (q + 1) := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hhalf
        (by linarith : -(q + 1) ≤ 0)
      have htwo : ((1 / 2 : ℝ) ^ (-(q + 1))) = (2 : ℝ) ^ (q + 1) := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
      rwa [htwo] at hle
    have hnn : 0 ≤ q * (1 - t) ^ (-(q + 1)) :=
      mul_nonneg hq.le (Real.rpow_nonneg h1t_pos.le _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left hpow_le hq.le
  have hmvt := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd (left_mem_Icc.2 (by norm_num)) ⟨hθ₀, hθ₁⟩
  have hφ0 : φ 0 = 1 := by simp [φ]
  rw [hφ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hθ₀] at hmvt
  exact (le_abs_self _).trans hmvt

private lemma sum_inv_sqrt_succ_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt (n : ℝ) := by
  have hterm : ∀ k : ℕ,
      (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := fun k ↦ by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hsq_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
    have hsum_pos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) :=
      add_pos_of_pos_of_nonneg hsq_pos (Real.sqrt_nonneg _)
    have hdiff_sq :
        (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
      have h1 : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
        Real.mul_self_sqrt (by linarith)
      have h2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_nn
      nlinarith
    have hsum_le : Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
      have hle := Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
      linarith
    have hinv_le : (2 * Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
        (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))⁻¹ :=
      inv_anti₀ hsum_pos hsum_le
    have hdiff_eq :
        Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) =
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      exact hdiff_sq
    rw [hdiff_eq]
    calc (Real.sqrt ((k : ℝ) + 1))⁻¹ = 2 * (2 * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
          field_simp [hsq_pos.ne']
      _ ≤ 2 * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le zero_le_two
  calc ∑ k ∈ Finset.range n, (Real.sqrt ((k : ℝ) + 1))⁻¹
      ≤ ∑ k ∈ Finset.range n, 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * ∑ k ∈ Finset.range n, (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
        rw [Finset.mul_sum]
    _ = 2 * (Real.sqrt (n : ℝ) - Real.sqrt (0 : ℝ)) := by
        have htel : ∑ k ∈ Finset.range n, (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) =
            Real.sqrt (n : ℝ) - Real.sqrt (0 : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using
            Finset.sum_range_sub (fun k : ℕ ↦ Real.sqrt (k : ℝ)) n
        rw [htel]
    _ = 2 * Real.sqrt (n : ℝ) := by simp

private lemma adaGradIter_rpow_neg_step_le {p c ε η x₀ : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) (hx₀ : x₀ ≠ 0) {k : ℕ}
    (hk :
      |adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ k|
        < min 1 (((1 - c) / (2 * c * η)) ^ (1 / (p - 2)))) :
    |adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
          ε η x₀ (k + 1)| ^ (-(p - 2)) -
        |adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
          ε η x₀ k| ^ (-(p - 2)) ≤
      ((p - 2) * (2 : ℝ) ^ ((p - 2) + 1) * c * η / (1 - c)) * (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
  let x := adaGradIter (compositeSmoothPart p c)
    (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
  let r : ℕ → ℝ := fun n ↦ |x n|
  change r (k + 1) ^ (-(p - 2)) - r k ^ (-(p - 2)) ≤ _
  have h1c : 0 < 1 - c := sub_pos.2 hc.2
  have hq : 0 < p - 2 := sub_pos.2 hp
  set q : ℝ := p - 2
  have hrk_pos : 0 < r k :=
    abs_pos.2 (adaGradIter_compositeSmoothPart_ne_zero hp hc hε hη₀ hη₁ hx₀ k)
  have hrk_le1 : r k ≤ 1 := ((lt_of_lt_of_le hk (min_le_left _ _))).le
  have hgk : huberPowerDeriv p c (r k) = c * (r k) ^ (p - 1) := by
    rw [huberPowerDeriv_of_abs_le (by rw [abs_of_pos hrk_pos]; exact hrk_le1),
      Real.sign_of_pos hrk_pos, abs_of_pos hrk_pos, mul_one]
  let γk := adaGradStepSize (compositeSmoothPart p c) x ε η k
  let θk := γk * huberPowerDeriv p c (r k) / r k
  have hγk_pos : 0 < γk :=
    adaGradStepSize_pos hη₀ (adaGradWeight_compositeSmoothPart_pos hp hc hε x k)
  have hγk_le : γk ≤ η / ((1 - c) * Real.sqrt ((k : ℝ) + 1)) := by
    have hb := (adaGradStepSize_compositeSmoothPart_bounds hp hc hε hη₀ x k).2
    have hden_pos : 0 < (1 - c) * Real.sqrt ((k : ℝ) + 1) :=
      mul_pos h1c (Real.sqrt_pos.2 (by positivity))
    exact hb.trans (div_le_div_of_nonneg_left hη₀.le hden_pos (by linarith))
  have hγk_unif : γk ≤ η / (1 - c) :=
    adaGradStepSize_compositeSmoothPart_le hp hc hε hη₀.le x k
  have hθk_nn : 0 ≤ θk :=
    div_nonneg (mul_nonneg hγk_pos.le (huberPowerDeriv_pos_of_pos hc.1 hrk_pos).le) hrk_pos.le
  have hpow_le : (r k) ^ q ≤ (1 - c) / (2 * c * η) := by
    have hle_rad : r k ≤ ((1 - c) / (2 * c * η)) ^ (1 / q) :=
      (lt_of_lt_of_le hk (min_le_right _ _)).le
    have hpow := Real.rpow_le_rpow hrk_pos.le hle_rad hq.le
    rwa [← Real.rpow_mul (div_pos h1c (mul_pos (mul_pos two_pos hc.1) hη₀)).le,
      one_div_mul_cancel hq.ne', Real.rpow_one] at hpow
  have hθk_eq : θk = γk * c * (r k) ^ q := by
    have hp1 : p - 1 = q + 1 := by dsimp only [q]; ring
    dsimp only [θk]
    rw [hgk, hp1, Real.rpow_add hrk_pos, Real.rpow_one]
    field_simp [hrk_pos.ne']
  have hθk_le_half : θk ≤ 1 / 2 := by
    rw [hθk_eq]
    calc γk * c * (r k) ^ q
        ≤ (η / (1 - c)) * c * ((1 - c) / (2 * c * η)) := by
          have h1 : γk * c ≤ (η / (1 - c)) * c := mul_le_mul_of_nonneg_right hγk_unif hc.1.le
          exact mul_le_mul h1 hpow_le (Real.rpow_nonneg hrk_pos.le _)
            (mul_nonneg (div_nonneg hη₀.le h1c.le) hc.1.le)
      _ = 1 / 2 := by field_simp [h1c.ne', hc.1.ne', hη₀.ne']
  have hr_succ_eq : r (k + 1) = r k * (1 - θk) := by
    have hrec := abs_adaGradIter_compositeSmoothPart_succ (x₀ := x₀) hp hc hε hη₀ hη₁ k
    change r (k + 1) = r k - γk * huberPowerDeriv p c (r k) at hrec
    dsimp only [θk]
    rw [hrec]
    field_simp [hrk_pos.ne']
  have hr_pow_eq : r (k + 1) ^ (-q) - r k ^ (-q) = r k ^ (-q) * ((1 - θk) ^ (-q) - 1) := by
    rw [hr_succ_eq, Real.mul_rpow hrk_pos.le (by linarith)]
    ring
  have hstep1 : r k ^ (-q) * ((1 - θk) ^ (-q) - 1) ≤ r k ^ (-q) * (q * (2 : ℝ) ^ (q + 1) * θk) :=
    mul_le_mul_of_nonneg_left (rpow_neg_sub_one_le hq hθk_nn hθk_le_half)
      (Real.rpow_nonneg hrk_pos.le _)
  have hcancel : r k ^ (-q) * (q * (2 : ℝ) ^ (q + 1) * θk) = q * (2 : ℝ) ^ (q + 1) * c * γk := by
    rw [hθk_eq]
    have hprod : r k ^ (-q) * r k ^ q = 1 := by
      rw [← Real.rpow_add hrk_pos, neg_add_cancel, Real.rpow_zero]
    calc r k ^ (-q) * (q * (2 : ℝ) ^ (q + 1) * (γk * c * r k ^ q))
        = (r k ^ (-q) * r k ^ q) * (q * (2 : ℝ) ^ (q + 1) * c * γk) := by ring
      _ = q * (2 : ℝ) ^ (q + 1) * c * γk := by rw [hprod, one_mul]
  have hstep2 : q * (2 : ℝ) ^ (q + 1) * c * γk ≤
      (q * (2 : ℝ) ^ (q + 1) * c * η / (1 - c)) * (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hγk_le
      (mul_nonneg (mul_nonneg hq.le (Real.rpow_nonneg zero_le_two (q + 1))) hc.1.le)
    have hsqrt_ne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    refine hmul.trans_eq ?_
    field_simp [h1c.ne', hsqrt_ne]
  linarith

private lemma compositePathologicalObj_adaGradIter_tail_lower_bound {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1)))
    (hx₀ : x₀ ≠ 0) :
    ∃ (nBar : ℕ) (C₁ : ℝ), 1 ≤ nBar ∧ 0 < C₁ ∧ ∀ n ≥ nBar,
      C₁ * (n : ℝ) ^ (-(p / (2 * (p - 2)))) ≤
        compositePathologicalObj p c
          (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
            ε η x₀ n) := by
  let x := adaGradIter (compositeSmoothPart p c)
    (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
  let r : ℕ → ℝ := fun n ↦ |x n|
  have h1c : 0 < 1 - c := sub_pos.2 hc.2
  have hq : 0 < p - 2 := sub_pos.2 hp
  set q : ℝ := p - 2
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦
    abs_pos.2 (adaGradIter_compositeSmoothPart_ne_zero hp hc hε hη₀ hη₁ hx₀ n)
  have htend_abs : Tendsto r atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero x).1
      (tendsto_adaGradIter_compositeSmoothPart_zero hp hc hε hη₀ hη₁)
  set bound_rad : ℝ := min 1 (((1 - c) / (2 * c * η)) ^ (1 / q))
  have hbound_pos : 0 < bound_rad :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos h1c (mul_pos (mul_pos two_pos hc.1) hη₀)) _)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 htend_abs bound_rad hbound_pos
  set nBar : ℕ := max N₀ 1
  have hnBar_ge1 : 1 ≤ nBar := le_max_right N₀ 1
  have hr_le_bound : ∀ n ≥ nBar, r n < bound_rad := fun n hn ↦ by
    have hdist := hN₀ n ((le_max_left N₀ 1).trans hn)
    simpa [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] using hdist
  have hr_le_one : ∀ n ≥ nBar, r n ≤ 1 := fun n hn ↦
    ((hr_le_bound n hn).trans_le (min_le_left _ _)).le
  set M : ℝ := q * (2 : ℝ) ^ (q + 1) * c * η / (1 - c)
  have hM_nn : 0 ≤ M :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hq.le (Real.rpow_nonneg zero_le_two _))
      hc.1.le) hη₀.le) h1c.le
  have htelescoped : ∀ n ≥ nBar,
      r n ^ (-q) ≤ r nBar ^ (-q) + M * ∑ k ∈ Finset.Ico nBar n, (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm_diff := adaGradIter_rpow_neg_step_le hp hc hε hη₀ hη₁ hx₀ (hr_le_bound m hm)
      change r (m + 1) ^ (-q) - r m ^ (-q) ≤ M * (Real.sqrt ((m : ℝ) + 1))⁻¹ at hm_diff
      rw [Finset.sum_Ico_succ_top hm, mul_add]
      linarith
  set A : ℝ := r nBar ^ (-q) + 2 * M
  have hA_pos : 0 < A := by
    have h1 : 0 < r nBar ^ (-q) := Real.rpow_pos_of_pos (hr_pos nBar) _
    linarith
  have hrpow_le_A : ∀ n ≥ nBar, r n ^ (-q) ≤ A * Real.sqrt (n : ℝ) := fun n hn ↦ by
    have hsum_sub :
        ∑ k ∈ Finset.Ico nBar n, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
          ∑ k ∈ Finset.range n, (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro k hk
        exact Finset.mem_range.2 (Finset.mem_Ico.1 hk).2
      · exact fun _ _ _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _)
    have hsum_bd : ∑ k ∈ Finset.Ico nBar n, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt (n : ℝ) :=
      hsum_sub.trans (sum_inv_sqrt_succ_le n)
    have hn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (hnBar_ge1.trans hn))
    have htel := htelescoped n hn
    have hmul : M * ∑ k ∈ Finset.Ico nBar n, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤
        2 * M * Real.sqrt (n : ℝ) := by
      calc M * ∑ k ∈ Finset.Ico nBar n, (Real.sqrt ((k : ℝ) + 1))⁻¹
          ≤ M * (2 * Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hsum_bd hM_nn
        _ = 2 * M * Real.sqrt (n : ℝ) := by ring
    have hfirst : r nBar ^ (-q) ≤ r nBar ^ (-q) * Real.sqrt (n : ℝ) := by
      have hpos_r : 0 ≤ r nBar ^ (-q) := Real.rpow_nonneg (hr_pos nBar).le _
      nlinarith
    calc r n ^ (-q)
        ≤ r nBar ^ (-q) + M * ∑ k ∈ Finset.Ico nBar n, (Real.sqrt ((k : ℝ) + 1))⁻¹ := htel
      _ ≤ r nBar ^ (-q) * Real.sqrt (n : ℝ) + 2 * M * Real.sqrt (n : ℝ) := add_le_add hfirst hmul
      _ = A * Real.sqrt (n : ℝ) := by dsimp only [A]; ring
  set C₁ : ℝ := (c / p) * A ^ (-(p / q))
  have hC₁_pos : 0 < C₁ := mul_pos (div_pos hc.1 (by linarith)) (Real.rpow_pos_of_pos hA_pos _)
  refine ⟨nBar, C₁, hnBar_ge1, hC₁_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 (hnBar_ge1.trans hn)))
  have hrn_pos : 0 < r n := hr_pos n
  have hle_A := hrpow_le_A n hn
  rw [Real.sqrt_eq_rpow] at hle_A
  have hprod_pos : 0 < r n ^ (-q) := Real.rpow_pos_of_pos hrn_pos _
  have hpow_neg := Real.rpow_le_rpow_of_nonpos hprod_pos hle_A
    (by linarith [div_pos one_pos hq] : -(1 / q) ≤ 0)
  have hlhs_r : (r n ^ (-q)) ^ (-(1 / q)) = r n := by
    rw [← Real.rpow_mul hrn_pos.le]
    have heq : (-q) * (-(1 / q)) = 1 := by field_simp [hq.ne']
    rw [heq, Real.rpow_one]
  have hrhs_A : (A * (n : ℝ) ^ (1 / 2 : ℝ)) ^ (-(1 / q)) =
      A ^ (-(1 / q)) * (n : ℝ) ^ (-(1 / (2 * q))) := by
    rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le]
    congr 1
    ring
  rw [hlhs_r, hrhs_A] at hpow_neg
  have hp_pow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hn_pos.le _))
    hpow_neg (by linarith : 0 ≤ p)
  have hlhs_p : (A ^ (-(1 / q)) * (n : ℝ) ^ (-(1 / (2 * q)))) ^ p =
      A ^ (-(p / q)) * (n : ℝ) ^ (-(p / (2 * (p - 2)))) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hn_pos.le]
    congr 1
    · congr 1; ring
    · congr 1; dsimp only [q]; ring
  rw [hlhs_p] at hp_pow
  have hF_eq : compositePathologicalObj p c (x n) = (c / p) * (r n) ^ p := by
    rw [← compositePathologicalObj_abs, compositePathologicalObj_eq_huberPower,
      huberPower_of_abs_le (by rw [abs_of_pos hrn_pos]; exact hr_le_one n hn),
      abs_of_pos hrn_pos]
  rw [hF_eq]
  calc C₁ * (n : ℝ) ^ (-(p / (2 * (p - 2))))
      = (c / p) * (A ^ (-(p / q)) * (n : ℝ) ^ (-(p / (2 * (p - 2))))) := by
        dsimp only [C₁]; ring
    _ ≤ (c / p) * (r n) ^ p := mul_le_mul_of_nonneg_left hp_pow (div_nonneg hc.1.le (by linarith))

/-- **Nonasymptotic lower bound for composite AdaGrad:** for `2 < p`, `c ∈ Set.Ioo 0 1`,
`0 ≤ ε`, `0 < η < (1 - c) / (c * (p - 1))`, and `x₀ ≠ 0`, there exists `κ > 0` such that
`κ * n ^ (-(p / (2 * (p - 2)))) ≤ F(x_n) - F_⋆` for all `n ≥ 1`. -/
theorem compositePathologicalObj_adaGradIter_lower_bound {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1)))
    (hx₀ : x₀ ≠ 0) :
    ∃ κ > 0, ∀ n : ℕ, 1 ≤ n →
      κ * (n : ℝ) ^ (-(p / (2 * (p - 2)))) ≤
        compositePathologicalObj p c
            (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
              ε η x₀ n) -
          ⨅ y : ℝ, compositePathologicalObj p c y := by
  let x := adaGradIter (compositeSmoothPart p c)
    (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
  obtain ⟨nBar, C₁, _, hC₁_pos, htail_bound⟩ :=
    compositePathologicalObj_adaGradIter_tail_lower_bound hp hc hε hη₀ hη₁ hx₀
  have hF_pos : ∀ n : ℕ, 0 < compositePathologicalObj p c (x n) := fun n ↦
    (compositePathologicalObj_pos_iff_ne_zero (by linarith) hc.1).2
      (adaGradIter_compositeSmoothPart_ne_zero hp hc hε hη₀ hη₁ hx₀ n)
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (p / (2 * (p - 2))) * compositePathologicalObj p c (x n)
  have hg_pos : ∀ n : ℕ, 1 ≤ n → 0 < g n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn))
    exact mul_pos (Real.rpow_pos_of_pos hn_pos _) (hF_pos n)
  have hiInf_eq : (⨅ y : ℝ, compositePathologicalObj p c y) = 0 :=
    iInf_compositePathologicalObj_eq_zero (by linarith) hc.1.le
  by_cases hne : (Finset.Ico 1 nBar).Nonempty
  · set C₂ : ℝ := (Finset.Ico 1 nBar).inf' hne g
    have hC₂_pos : 0 < C₂ := (Finset.lt_inf'_iff hne).2 fun k hk ↦
      hg_pos k (Finset.mem_Ico.1 hk).1
    refine ⟨min C₁ C₂, lt_min hC₁_pos hC₂_pos, fun n hn ↦ ?_⟩
    rw [hiInf_eq, sub_zero]
    by_cases htail : nBar ≤ n
    · exact (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans (htail_bound n htail)
    · have hmem : n ∈ Finset.Ico 1 nBar := Finset.mem_Ico.2 ⟨hn, Nat.lt_of_not_le htail⟩
      have hle_g : min C₁ C₂ ≤ g n := (min_le_right C₁ C₂).trans (Finset.inf'_le g hmem)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn))
      have hrpow_pos : 0 < (n : ℝ) ^ (-(p / (2 * (p - 2)))) := Real.rpow_pos_of_pos hn_pos _
      have hmul := mul_le_mul_of_nonneg_right hle_g hrpow_pos.le
      have hcancel :
          g n * (n : ℝ) ^ (-(p / (2 * (p - 2)))) = compositePathologicalObj p c (x n) := by
        dsimp only [g]
        rw [mul_assoc, mul_comm (compositePathologicalObj p c (x n)), ← mul_assoc,
          ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      linarith
  · refine ⟨C₁, hC₁_pos, fun n hn ↦ ?_⟩
    rw [hiInf_eq, sub_zero]
    have htail : nBar ≤ n := by
      by_contra hlt
      exact hne ⟨n, Finset.mem_Ico.2 ⟨hn, Nat.lt_of_not_le hlt⟩⟩
    exact htail_bound n htail

private lemma not_le_mul_rpow_of_lower_bound {u : ℕ → ℝ} {α β κ : ℝ} (hκ : 0 < κ)
    (hαβ : α < β) (hlow : ∀ n : ℕ, 1 ≤ n → κ * (n : ℝ) ^ (-α) ≤ u n) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → u n ≤ C * (n : ℝ) ^ (-β) := by
  rintro ⟨C, hC⟩
  have hdiff_pos : 0 < β - α := sub_pos.2 hαβ
  have hpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β - α)) atTop atTop :=
    (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hpow_top) (C / κ + 1))
  set n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn1))
  have hle_exp : κ * (n : ℝ) ^ (-α) ≤ C * (n : ℝ) ^ (-β) := (hlow n hn1).trans (hC n hn1)
  have hmul := mul_le_mul_of_nonneg_right hle_exp (Real.rpow_pos_of_pos hn_pos β).le
  have hlhs : κ * (n : ℝ) ^ (-α) * (n : ℝ) ^ β = κ * (n : ℝ) ^ (β - α) := by
    rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_eq_sub]
  have hrhs : C * (n : ℝ) ^ (-β) * (n : ℝ) ^ β = C := by
    rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [hlhs, hrhs] at hmul
  have hgt := hN n (le_max_left N 1)
  have hcontra : C + κ ≤ κ * (n : ℝ) ^ (β - α) := by
    have hmul' := mul_le_mul_of_nonneg_left hgt hκ.le
    have hsimp : κ * (C / κ + 1) = C + κ := by field_simp [hκ.ne']
    linarith
  linarith

end NonasymptoticLowerBound

/-! ### Averaged iterates (`Remark 2`) and Hölder-class impossibility corollaries -/

section AveragedIterate

/-- Uniform average of the first `n` iterates `x_1, ..., x_n`:
`\bar x_n = n⁻¹ * ∑ k ∈ Finset.Icc 1 n, x k`. -/
def adaGradAvgIter (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, x k

/-- Definitional formula for `Papers.arxiv_2606_29893.adaGradAvgIter`. -/
theorem adaGradAvgIter_def (x : ℕ → ℝ) (n : ℕ) :
    adaGradAvgIter x n = (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, x k :=
  rfl

/-- Evaluation of `adaGradAvgIter` at `n = 1`: `adaGradAvgIter x 1 = x 1`. -/
@[simp, grind =]
theorem adaGradAvgIter_one (x : ℕ → ℝ) : adaGradAvgIter x 1 = x 1 := by
  simp [adaGradAvgIter_def]

/-- If `|x|` is nonincreasing (`Antitone`) and `x` has constant sign (all nonnegative or all
nonpositive), then `|x n| ≤ |adaGradAvgIter x n|` for every `1 ≤ n`. -/
theorem abs_le_abs_adaGradAvgIter {x : ℕ → ℝ} (hanti : Antitone (fun k ↦ |x k|))
    (hsign : (∀ k : ℕ, 0 ≤ x k) ∨ (∀ k : ℕ, x k ≤ 0)) {n : ℕ} (hn : 1 ≤ n) :
    |x n| ≤ |adaGradAvgIter x n| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn))
  have hcard : (Finset.Icc 1 n).card = n := by simp [Nat.card_Icc]
  rw [adaGradAvgIter_def]
  rcases hsign with hnn | hnp
  · have hle : ∀ k ∈ Finset.Icc 1 n, x n ≤ x k := fun k hk ↦ by
      have h := hanti (Finset.mem_Icc.1 hk).2
      dsimp only at h
      rwa [abs_of_nonneg (hnn k), abs_of_nonneg (hnn n)] at h
    have hsum : (n : ℝ) * x n ≤ ∑ k ∈ Finset.Icc 1 n, x k := by
      have hconst : ∑ _k ∈ Finset.Icc 1 n, x n = (n : ℝ) * x n := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum hle
    have havg : x n ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, x k := by
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
    rw [abs_of_nonneg (hnn n), abs_of_nonneg ((hnn n).trans havg)]
    exact havg
  · have hle : ∀ k ∈ Finset.Icc 1 n, x k ≤ x n := fun k hk ↦ by
      have h := hanti (Finset.mem_Icc.1 hk).2
      dsimp only at h
      rw [abs_of_nonpos (hnp k), abs_of_nonpos (hnp n)] at h
      linarith
    have hsum : ∑ k ∈ Finset.Icc 1 n, x k ≤ (n : ℝ) * x n := by
      have hconst : ∑ _k ∈ Finset.Icc 1 n, x n = (n : ℝ) * x n := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum hle
    have havg : (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, x k ≤ x n := by
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
    rw [abs_of_nonpos (hnp n), abs_of_nonpos (havg.trans (hnp n))]
    linarith

/-- For the pathological AdaGrad trajectory `(x_n)`, `|x_n| ≤ |adaGradAvgIter x n|` for all
`n ≥ 1`. -/
theorem abs_adaGradIter_le_abs_adaGradAvgIter {p c ε η x₀ : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) {n : ℕ} (hn : 1 ≤ n) :
    |adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
        ε η x₀ n| ≤
      |adaGradAvgIter
        (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
          ε η x₀)
        n| := by
  refine abs_le_abs_adaGradAvgIter
    (antitone_abs_adaGradIter_compositeSmoothPart hp hc hε hη₀ hη₁) ?_ hn
  rcases lt_trichotomy x₀ 0 with hlt | rfl | hgt
  · exact Or.inr fun k ↦
      (adaGradIter_compositeSmoothPart_neg_of_neg hp hc hε hη₀ hη₁ hlt k).le
  · exact Or.inl fun k ↦
      (adaGradIter_compositeSmoothPart_zero_of_zero (c := c) hp hε hη₀.le k).ge
  · exact Or.inl fun k ↦
      (adaGradIter_compositeSmoothPart_pos_of_pos hp hc hε hη₀ hη₁ hgt k).le

/-- By radial monotonicity of `compositePathologicalObj p c`,
`F(x_n) ≤ F(\bar x_n)` for every `n ≥ 1`. -/
theorem compositePathologicalObj_adaGradIter_le_avg {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1)))
    {n : ℕ} (hn : 1 ≤ n) :
    compositePathologicalObj p c
        (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
          ε η x₀ n) ≤
      compositePathologicalObj p c
        (adaGradAvgIter
          (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
            ε η x₀)
          n) :=
  compositePathologicalObj_le_of_abs_le (by linarith) hc.1.le
    (abs_adaGradIter_le_abs_adaGradAvgIter hp hc hε hη₀ hη₁ hn)

/-- Nonasymptotic lower bound for both the last iterate `x_n` and the averaged iterate
`\bar x_n` on `compositePathologicalObj p c`. -/
theorem compositePathologicalObj_adaGradAvgIter_lower_bound {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1)))
    (hx₀ : x₀ ≠ 0) :
    ∃ κ > 0, ∀ n : ℕ, 1 ≤ n →
      κ * (n : ℝ) ^ (-(p / (2 * (p - 2)))) ≤
          compositePathologicalObj p c
              (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
                ε η x₀ n) -
            ⨅ y : ℝ, compositePathologicalObj p c y ∧
        κ * (n : ℝ) ^ (-(p / (2 * (p - 2)))) ≤
          compositePathologicalObj p c
              (adaGradAvgIter
                (adaGradIter (compositeSmoothPart p c)
                  (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀)
                n) -
            ⨅ y : ℝ, compositePathologicalObj p c y := by
  obtain ⟨κ, hκ, hbd⟩ := compositePathologicalObj_adaGradIter_lower_bound hp hc hε hη₀ hη₁ hx₀
  refine ⟨κ, hκ, fun n hn ↦ ⟨hbd n hn, ?_⟩⟩
  have hle := compositePathologicalObj_adaGradIter_le_avg (x₀ := x₀) hp hc hε hη₀ hη₁ hn
  linarith [hbd n hn]

/-- Averaged-iterate extension of the Hölder-class failure corollary: for every `ν ∈ Set.Ioc 0 1`
and `α ∈ Set.Ioo (1 / 2) ((1 + ν) / 2)`, the same composite objective `(f, φ)` yields both
`F(\bar x_n) - F_⋆ ≥ κ * n ^ (-α)` for all `n ≥ 1` and the impossibility of an
`O(n ^ (-(1 + ν) / 2))` rate for the averaged iterates. -/
theorem exists_composite_holder_adaGradAvg_lower_bound {ν α : ℝ} (hν : ν ∈ Ioc 0 1)
    (hα₁ : 1 / 2 < α) (hα₂ : α < (1 + ν) / 2) :
    ∃ (f : ℝ → ℝ) (φ : ℝ → ℝ),
      IsHolderSmooth1D ν f ∧
      ConvexOn ℝ univ f ∧
      ContDiff ℝ 1 f ∧
      (∃ a b : ℝ, ∀ y : ℝ, φ y = a * y + b) ∧
      TauCeti.IsProper (fun y : ℝ ↦ (φ y : EReal)) ∧
      LowerSemicontinuous (fun y : ℝ ↦ (φ y : EReal)) ∧
      Convex ℝ {q : ℝ × ℝ | (φ q.1 : EReal) ≤ q.2} ∧
      BddBelow (Set.range (fun y : ℝ ↦ TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y)) ∧
      IsMinOn (fun y : ℝ ↦ TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y) univ 0 ∧
      ∃ η_max > 0, ∀ ε : ℝ, 0 ≤ ε → ∀ η ∈ Ioo 0 η_max, ∀ x₀ : ℝ, x₀ ≠ 0 →
        (∃ κ > 0, ∀ n : ℕ, 1 ≤ n →
          κ * (n : ℝ) ^ (-α) ≤
              TauCeti.compositeObj f (fun z ↦ (φ z : EReal))
                  (adaGradIter f (fun z ↦ (φ z : EReal)) ε η x₀ n) -
                (⨅ y : ℝ, TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y) ∧
            κ * (n : ℝ) ^ (-α) ≤
              TauCeti.compositeObj f (fun z ↦ (φ z : EReal))
                  (adaGradAvgIter (adaGradIter f (fun z ↦ (φ z : EReal)) ε η x₀) n) -
                ⨅ y : ℝ, TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y) ∧
        (¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
          TauCeti.compositeObj f (fun z ↦ (φ z : EReal))
              (adaGradAvgIter (adaGradIter f (fun z ↦ (φ z : EReal)) ε η x₀) n) -
            (⨅ y : ℝ, TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y) ≤
            C * (n : ℝ) ^ (-((1 + ν) / 2))) := by
  have hden_pos : 0 < 2 * α - 1 := by linarith
  set p : ℝ := 4 * α / (2 * α - 1)
  have hp2 : p - 2 = 2 / (2 * α - 1) := by
    dsimp only [p]
    rw [show 4 * α / (2 * α - 1) = (2 + 2 * (2 * α - 1)) / (2 * α - 1) by congr 1; ring,
      add_div, mul_div_cancel_right₀ _ hden_pos.ne']
    ring
  have hp : 2 < p := by
    have hgt : 0 < 2 / (2 * α - 1) := div_pos two_pos hden_pos
    linarith
  have hexp : p / (2 * (p - 2)) = α := by
    dsimp only [p]
    rw [hp2, div_eq_iff (mul_ne_zero two_ne_zero (div_pos two_pos hden_pos).ne')]
    have hmul : α * (2 * (2 / (2 * α - 1))) = 4 * α / (2 * α - 1) := by ring
    exact hmul.symm
  set c : ℝ := 1 / 2
  have hc : c ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hsmooth := compositeSmoothPart_holder_smoothness hp hc
  have hηmax : 0 < (1 - c) / (c * (p - 1)) :=
    div_pos (sub_pos.2 hc.2) (mul_pos hc.1 (by linarith))
  refine ⟨compositeSmoothPart p c, compositeLinearReg, hsmooth.2.2.2.2 ν hν, hsmooth.1,
    hsmooth.2.1, ⟨1, 0, fun y ↦ by simp⟩, isProper_coe_compositeLinearReg,
    lowerSemicontinuous_coe_compositeLinearReg, convex_epigraph_coe_compositeLinearReg, ?_, ?_,
    (1 - c) / (c * (p - 1)), hηmax, fun ε hε η hη x₀ hx₀ ↦ ?_⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    change 0 ≤ compositePathologicalObj p c y
    exact compositePathologicalObj_nonneg (by linarith) hc.1.le y
  · rw [show (fun y ↦ TauCeti.compositeObj (compositeSmoothPart p c)
        (fun z ↦ (compositeLinearReg z : EReal)) y) = compositePathologicalObj p c from
      funext fun y ↦ (compositePathologicalObj_def p c y).symm]
    exact isMinOn_compositePathologicalObj_zero (by linarith) hc.1.le
  · obtain ⟨κ, hκ, hbd⟩ :=
      compositePathologicalObj_adaGradAvgIter_lower_bound hp hc hε hη.1 hη.2 hx₀
    rw [hexp] at hbd
    exact ⟨⟨κ, hκ, hbd⟩,
      not_le_mul_rpow_of_lower_bound hκ hα₂ fun n hn ↦ (hbd n hn).2⟩

/-- **Failure of AdaGrad across every Hölder-smooth class `C^{1,ν}(ℝ)`:** for every
`ν ∈ Set.Ioc 0 1` and `α ∈ Set.Ioo (1 / 2) ((1 + ν) / 2)`, there exist a convex `C^1`,
`IsHolderSmooth1D ν` function `f` and an affine `Γ₀(ℝ)` function `φ` (attaining the global
composite minimum at `0`) together with a stepsize threshold `η_max > 0` such that for every
`ε ≥ 0`, `η ∈ Set.Ioo 0 η_max`, and `x₀ ≠ 0`, there exists `κ > 0` satisfying
`κ * n ^ (-α) ≤ F(x_n) - F_⋆` for all `n ≥ 1`, and in particular the Hölder-smooth rate
`O(n ^ (-(1 + ν) / 2))` fails. -/
theorem exists_composite_holder_adaGrad_lower_bound {ν α : ℝ} (hν : ν ∈ Ioc 0 1)
    (hα₁ : 1 / 2 < α) (hα₂ : α < (1 + ν) / 2) :
    ∃ (f : ℝ → ℝ) (φ : ℝ → ℝ),
      IsHolderSmooth1D ν f ∧
      ConvexOn ℝ univ f ∧
      ContDiff ℝ 1 f ∧
      (∃ a b : ℝ, ∀ y : ℝ, φ y = a * y + b) ∧
      TauCeti.IsProper (fun y : ℝ ↦ (φ y : EReal)) ∧
      LowerSemicontinuous (fun y : ℝ ↦ (φ y : EReal)) ∧
      Convex ℝ {q : ℝ × ℝ | (φ q.1 : EReal) ≤ q.2} ∧
      BddBelow (Set.range (fun y : ℝ ↦ TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y)) ∧
      IsMinOn (fun y : ℝ ↦ TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y) univ 0 ∧
      ∃ η_max > 0, ∀ ε : ℝ, 0 ≤ ε → ∀ η ∈ Ioo 0 η_max, ∀ x₀ : ℝ, x₀ ≠ 0 →
        (∃ κ > 0, ∀ n : ℕ, 1 ≤ n →
          κ * (n : ℝ) ^ (-α) ≤
            TauCeti.compositeObj f (fun z ↦ (φ z : EReal))
                (adaGradIter f (fun z ↦ (φ z : EReal)) ε η x₀ n) -
              ⨅ y : ℝ, TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y) ∧
        (¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
          TauCeti.compositeObj f (fun z ↦ (φ z : EReal))
              (adaGradIter f (fun z ↦ (φ z : EReal)) ε η x₀ n) -
            (⨅ y : ℝ, TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y) ≤
            C * (n : ℝ) ^ (-((1 + ν) / 2))) := by
  obtain ⟨f, φ, hf_h, hf_c, hf_cd, hφ_aff, hφ_p, hφ_l, hφ_cx, hbdd, hmin, η_max, hηmax, hrun⟩ :=
    exists_composite_holder_adaGradAvg_lower_bound hν hα₁ hα₂
  refine ⟨f, φ, hf_h, hf_c, hf_cd, hφ_aff, hφ_p, hφ_l, hφ_cx, hbdd, hmin, η_max, hηmax,
    fun ε hε η hη x₀ hx₀ ↦ ?_⟩
  obtain ⟨⟨κ, hκ, hbd⟩, _⟩ := hrun ε hε η hη x₀ hx₀
  exact ⟨⟨κ, hκ, fun n hn ↦ (hbd n hn).1⟩,
    not_le_mul_rpow_of_lower_bound hκ hα₂ fun n hn ↦ (hbd n hn).1⟩

/-- Explicit impossibility of the unconstrained `O(n ^ (-(1 + ν) / 2))` Hölder-smooth rate for
composite AdaGrad for every `ν ∈ Set.Ioc 0 1`. -/
theorem not_adaGrad_holder_rate {ν : ℝ} (hν : ν ∈ Ioc 0 1) :
    ∃ (f : ℝ → ℝ) (φ : ℝ → ℝ),
      IsHolderSmooth1D ν f ∧
      ConvexOn ℝ univ f ∧
      ContDiff ℝ 1 f ∧
      (∃ a b : ℝ, ∀ y : ℝ, φ y = a * y + b) ∧
      TauCeti.IsProper (fun y : ℝ ↦ (φ y : EReal)) ∧
      LowerSemicontinuous (fun y : ℝ ↦ (φ y : EReal)) ∧
      Convex ℝ {q : ℝ × ℝ | (φ q.1 : EReal) ≤ q.2} ∧
      BddBelow (Set.range (fun y : ℝ ↦ TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y)) ∧
      IsMinOn (fun y : ℝ ↦ TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y) univ 0 ∧
      ∃ η_max > 0, ∀ ε : ℝ, 0 ≤ ε → ∀ η ∈ Ioo 0 η_max, ∀ x₀ : ℝ, x₀ ≠ 0 →
        ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
          TauCeti.compositeObj f (fun z ↦ (φ z : EReal))
              (adaGradIter f (fun z ↦ (φ z : EReal)) ε η x₀ n) -
            (⨅ y : ℝ, TauCeti.compositeObj f (fun z ↦ (φ z : EReal)) y) ≤
            C * (n : ℝ) ^ (-((1 + ν) / 2)) := by
  let α : ℝ := (2 + ν) / 4
  have hα₁ : 1 / 2 < α := by dsimp only [α]; linarith [hν.1]
  have hα₂ : α < (1 + ν) / 2 := by dsimp only [α]; linarith [hν.1]
  obtain ⟨f, φ, hf_h, hf_c, hf_cd, hφ_aff, hφ_p, hφ_l, hφ_cx, hbdd, hmin, η_max, hηmax, hrun⟩ :=
    exists_composite_holder_adaGrad_lower_bound hν hα₁ hα₂
  exact ⟨f, φ, hf_h, hf_c, hf_cd, hφ_aff, hφ_p, hφ_l, hφ_cx, hbdd, hmin, η_max, hηmax,
    fun ε hε η hη x₀ hx₀ ↦ (hrun ε hε η hη x₀ hx₀).2⟩

end AveragedIterate

/-! ### Section 4 trajectory contrasts and concrete intended-domain witnesses -/

section DiscussionAndWitnesses

/-- Exact gradient mapping on `(compositeSmoothPart p c, compositeLinearReg)` for any `2 < p`
and `0 < γ`: `G_γ(x) = huberPowerDeriv p c x`. -/
theorem gradMapping_compositeSmoothPart {p c : ℝ} (hp : 2 < p) {γ : ℝ≥0} (hγ : 0 < γ) (x : ℝ) :
    TauCeti.gradMapping (deriv (compositeSmoothPart p c))
        (fun y : ℝ ↦ (compositeLinearReg y : EReal)) γ x =
      huberPowerDeriv p c x := by
  have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
  rw [gradMapping_real_eq _ _ hγ,
    show (fun y : ℝ ↦ (compositeLinearReg y : EReal)) = fun y : ℝ ↦ (y : EReal) from
      funext fun y ↦ by simp only [compositeLinearReg_apply],
    proximalMap_id_coe, deriv_compositeSmoothPart hp c]
  field_simp [hγ_ne]
  ring

/-- Along the pathological AdaGrad trajectory `(x_n)` with `γ_n = toNNReal (adaGradStepSize ...)`,
the composite gradient mapping vanishes asymptotically: `G_{γ_n}(x_n) → 0`. -/
theorem tendsto_gradMapping_adaGradIter_zero {p c ε η x₀ : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) :
    Tendsto
      (fun n : ℕ ↦
        TauCeti.gradMapping (deriv (compositeSmoothPart p c))
          (fun y : ℝ ↦ (compositeLinearReg y : EReal))
          (Real.toNNReal (adaGradStepSize (compositeSmoothPart p c)
            (adaGradIter (compositeSmoothPart p c)
              (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀)
            ε η n))
          (adaGradIter (compositeSmoothPart p c)
            (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀ n))
      atTop (𝓝 0) := by
  let x := adaGradIter (compositeSmoothPart p c)
    (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
  have heq :
      (fun n : ℕ ↦
        TauCeti.gradMapping (deriv (compositeSmoothPart p c))
          (fun y : ℝ ↦ (compositeLinearReg y : EReal))
          (Real.toNNReal (adaGradStepSize (compositeSmoothPart p c) x ε η n)) (x n)) =
        fun n : ℕ ↦ huberPowerDeriv p c (x n) := by
    ext n
    have hγpos :
        0 < Real.toNNReal (adaGradStepSize (compositeSmoothPart p c) x ε η n) :=
      Real.toNNReal_pos.2
        (adaGradStepSize_pos hη₀ (adaGradWeight_compositeSmoothPart_pos hp hc hε x n))
    exact gradMapping_compositeSmoothPart hp hγpos (x n)
  rw [heq]
  have hcont : ContinuousAt (huberPowerDeriv p c) 0 :=
    (continuous_huberPowerDeriv (lt_trans one_lt_two hp) c).continuousAt
  rw [← huberPowerDeriv_zero (lt_trans one_lt_two hp) c]
  exact hcont.tendsto.comp (tendsto_adaGradIter_compositeSmoothPart_zero hp hc hε hη₀ hη₁)

/-- Instantiation of `stationary_gradMapping_contrast` on the pathological composite pair
`(compositeSmoothPart p c, compositeLinearReg)` at the global minimizer `0`: the squared
gradient-mapping accumulator vanishes identically for any stepsizes `γ`, whereas
`adaGradWeight (compositeSmoothPart p c) (fun _ ↦ 0) ε n = ε + √(n + 1) > ε`. -/
theorem stationary_gradMapping_contrast_compositePathologicalObj {p c : ℝ} (hp : 2 < p)
    (hc : 0 ≤ c) (γ : ℕ → ℝ≥0) (ε : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        |TauCeti.gradMapping (deriv (compositeSmoothPart p c))
          (fun y : ℝ ↦ (compositeLinearReg y : EReal)) (γ k) 0| ^ 2 = 0) ∧
      adaGradWeight (compositeSmoothPart p c) (fun _ ↦ 0) ε n =
        ε + Real.sqrt ((n : ℝ) + 1) ∧
      ε < adaGradWeight (compositeSmoothPart p c) (fun _ ↦ 0) ε n := by
  have hmin : ∀ z : ℝ,
      TauCeti.erealCompositeObj (compositeSmoothPart p c)
          (fun y : ℝ ↦ (compositeLinearReg y : EReal)) 0 ≤
        TauCeti.erealCompositeObj (compositeSmoothPart p c)
          (fun y : ℝ ↦ (compositeLinearReg y : EReal)) z := by
    intro z
    rw [TauCeti.erealCompositeObj_coe, TauCeti.erealCompositeObj_coe, EReal.coe_le_coe_iff]
    exact isMinOn_compositePathologicalObj_zero (by linarith) hc (mem_univ z)
  have hcon := stationary_gradMapping_contrast
    (convexOn_compositeSmoothPart hp hc)
    (contDiff_one_compositeSmoothPart hp c).differentiable_one
    isProper_coe_compositeLinearReg lowerSemicontinuous_coe_compositeLinearReg
    convex_epigraph_coe_compositeLinearReg hmin
    (deriv_compositeSmoothPart_zero_ne_zero hp c) γ ε n
  rwa [deriv_compositeSmoothPart_zero_eq_neg_one hp c, abs_neg, abs_one, one_mul] at hcon

/-- Along the pathological AdaGrad trajectory `(x_n)`, the squared successive iterate differences
`(x_{k + 1} - x_k)^2` are summable with total sum at most `x₀ ^ 2`. -/
theorem summable_adaGradIter_compositeSmoothPart_diff_sq {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) :
    Summable (fun k : ℕ ↦
      (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
          ε η x₀ (k + 1) -
        adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
          ε η x₀ k) ^ 2) := by
  let x := adaGradIter (compositeSmoothPart p c)
    (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
  let r : ℕ → ℝ := fun n ↦ |x n|
  have hr_anti : Antitone r := antitone_abs_adaGradIter_compositeSmoothPart hp hc hε hη₀ hη₁
  have hdiff_eq : ∀ k : ℕ, |x (k + 1) - x k| = r k - r (k + 1) := fun k ↦ by
    rcases lt_trichotomy x₀ 0 with hlt | rfl | hgt
    · have hlt_step := strictMono_adaGradIter_compositeSmoothPart_of_neg hp hc hε hη₀ hη₁ hlt
        (Nat.lt_succ_self k)
      have hk_neg := adaGradIter_compositeSmoothPart_neg_of_neg hp hc hε hη₀ hη₁ hlt k
      have hs_neg := adaGradIter_compositeSmoothPart_neg_of_neg hp hc hε hη₀ hη₁ hlt (k + 1)
      dsimp only [r, x]
      rw [abs_of_pos (sub_pos.2 hlt_step), abs_of_neg hk_neg, abs_of_neg hs_neg]
      ring
    · dsimp only [r, x]
      rw [adaGradIter_compositeSmoothPart_zero_of_zero (c := c) hp hε hη₀.le k,
        adaGradIter_compositeSmoothPart_zero_of_zero (c := c) hp hε hη₀.le (k + 1)]
      simp
    · have hgt_step := strictAnti_adaGradIter_compositeSmoothPart_of_pos hp hc hε hη₀ hη₁ hgt
        (Nat.lt_succ_self k)
      have hk_pos := adaGradIter_compositeSmoothPart_pos_of_pos hp hc hε hη₀ hη₁ hgt k
      have hs_pos := adaGradIter_compositeSmoothPart_pos_of_pos hp hc hε hη₀ hη₁ hgt (k + 1)
      dsimp only [r, x]
      rw [abs_of_neg (sub_neg.2 hgt_step), abs_of_pos hk_pos, abs_of_pos hs_pos]
      ring
  refine summable_of_sum_range_le (c := x₀ ^ 2) (fun k ↦ sq_nonneg _) fun N ↦ ?_
  have hterm_le : ∀ k : ℕ, (x (k + 1) - x k) ^ 2 ≤ |x₀| * (r k - r (k + 1)) := fun k ↦ by
    have hnn : 0 ≤ r k - r (k + 1) := sub_nonneg.2 (hr_anti (Nat.le_succ k))
    have hle0 : r k - r (k + 1) ≤ |x₀| := by
      have hk0 : r k ≤ r 0 := hr_anti (Nat.zero_le k)
      have hs0 : 0 ≤ r (k + 1) := abs_nonneg _
      have hr0 : r 0 = |x₀| := by simp [r, x]
      linarith
    calc (x (k + 1) - x k) ^ 2 = |x (k + 1) - x k| ^ 2 := (sq_abs _).symm
      _ = (r k - r (k + 1)) * (r k - r (k + 1)) := by rw [hdiff_eq k, sq]
      _ ≤ |x₀| * (r k - r (k + 1)) := mul_le_mul_of_nonneg_right hle0 hnn
  calc ∑ k ∈ Finset.range N, (x (k + 1) - x k) ^ 2
      ≤ ∑ k ∈ Finset.range N, |x₀| * (r k - r (k + 1)) :=
        Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = |x₀| * ∑ k ∈ Finset.range N, (r k - r (k + 1)) := by rw [Finset.mul_sum]
    _ = |x₀| * (r 0 - r N) := by
        have htel : ∑ k ∈ Finset.range N, (r k - r (k + 1)) = r 0 - r N := by
          simpa using Finset.sum_range_sub' r N
        rw [htel]
    _ ≤ |x₀| * r 0 := mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg _)) (abs_nonneg _)
    _ = x₀ ^ 2 := by
        have hr0 : r 0 = |x₀| := by simp [r, x]
        rw [hr0, ← sq, sq_abs]

/-- Uniform boundedness of the `AdaGrad-Diff` weight along the pathological AdaGrad trajectory
`(x_n)`, contrasting with the `Θ(√n)` divergence of the standard `adaGradWeight`. -/
theorem bddAbove_adaGradDiffWeight_compositeSmoothPart {p c ε η x₀ : ℝ} (hp : 2 < p)
    (hc : c ∈ Ioo 0 1) (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) :
    BddAbove (range (adaGradDiffWeight (compositeSmoothPart p c)
      (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
        ε η x₀)
      ε)) := by
  refine adaGradDiffWeight_bddAbove_of_summable (L := c * (p - 1))
    (mul_nonneg hc.1.le (by linarith)) (fun u v ↦ ?_)
    (summable_adaGradIter_compositeSmoothPart_diff_sq hp hc hε hη₀ hη₁) ε
  rw [deriv_compositeSmoothPart hp c u, deriv_compositeSmoothPart hp c v,
    sub_sub_sub_cancel_right]
  exact abs_huberPowerDeriv_sub_le hp hc.1.le u v

/-- Uniform positive lower bound (constant-order stepsize) on the `AdaGrad-Diff` stepsize
`η / adaGradDiffWeight (compositeSmoothPart p c) x ε n` along the pathological trajectory
`(x_n)`. -/
theorem adaGradDiffStepSize_pos_lower_bound {p c ε η x₀ : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hε : 0 ≤ ε) (hη₀ : 0 < η) (hη₁ : η < (1 - c) / (c * (p - 1))) :
    ∃ γ_min > 0, ∀ n : ℕ,
      γ_min ≤ η / adaGradDiffWeight (compositeSmoothPart p c)
        (adaGradIter (compositeSmoothPart p c) (fun y : ℝ ↦ (compositeLinearReg y : EReal))
          ε η x₀)
        ε n := by
  let x := adaGradIter (compositeSmoothPart p c)
    (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
  obtain ⟨W, hW⟩ := bddAbove_adaGradDiffWeight_compositeSmoothPart (x₀ := x₀) hp hc hε hη₀ hη₁
  have hw0_pos : 0 < adaGradDiffWeight (compositeSmoothPart p c) x ε 0 := by
    rw [adaGradDiffWeight_def, Finset.range_one, Finset.sum_singleton, adaGradDiffTerm_zero,
      Real.sqrt_sq (abs_nonneg _)]
    have hlow := (abs_deriv_compositeSmoothPart_bounds hp hc.1.le hc.2.le (x 0)).1
    linarith [hc.2]
  have hw_pos : ∀ n : ℕ, 0 < adaGradDiffWeight (compositeSmoothPart p c) x ε n := fun n ↦
    hw0_pos.trans_le (adaGradDiffWeight_mono (compositeSmoothPart p c) x ε (Nat.zero_le n))
  have hW_pos : 0 < W := (hw_pos 0).trans_le (hW ⟨0, rfl⟩)
  refine ⟨η / W, div_pos hη₀ hW_pos, fun n ↦ ?_⟩
  exact div_le_div_of_nonneg_left hη₀.le (hw_pos n) (hW ⟨n, rfl⟩)

/-- Sublinear `O(n ^ ((1 - ν) / 2))` growth bound on `adaGradDiffWeight f x ε` directly from
`IsHolderSmooth1D ν f` (`ν ∈ Set.Ioc 0 1`) and square-summable iterate steps. -/
theorem exists_adaGradDiffWeight_le_mul_rpow_of_isHolderSmooth1D {f : ℝ → ℝ} {x : ℕ → ℝ}
    {ν ε : ℝ} (hν : ν ∈ Ioc 0 1) (hε : 0 ≤ ε) (hf : IsHolderSmooth1D ν f)
    (hsumm : Summable (fun k ↦ (x (k + 1) - x k) ^ 2)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → adaGradDiffWeight f x ε n ≤ C * (n : ℝ) ^ ((1 - ν) / 2) := by
  obtain ⟨L, hL, hholder⟩ := hf.2
  exact exists_adaGradDiffWeight_le_mul_rpow_of_summable hν.1.le hν.2 hL.le hε hholder hsumm

/-- Concrete intended-domain non-vacuity witness matching the paper's Figure 1 parameters
(`p = 6`, `c = 4 / 5`, `ε = 0`, `η = 1 / 40`, `x₀ = 1`): confirms joint satisfiability of all
hypotheses for `C^{1,1}` smoothness, `f'(0) = -1 ≠ 0`, `x_n → 0`, the strict `n ^ (-3 / 4)`
lower bound (and averaged-iterate lower bound), and uniform boundedness of `adaGradDiffWeight`. -/
theorem fig1_pathological_witness :
    let p : ℝ := 6
    let c : ℝ := 4 / 5
    let ε : ℝ := 0
    let η : ℝ := 1 / 40
    let x₀ : ℝ := 1
    let x := adaGradIter (compositeSmoothPart p c)
      (fun y : ℝ ↦ (compositeLinearReg y : EReal)) ε η x₀
    IsHolderSmooth1D 1 (compositeSmoothPart p c) ∧
      deriv (compositeSmoothPart p c) 0 = -1 ∧
      IsMinOn (compositePathologicalObj p c) univ 0 ∧
      Tendsto x atTop (𝓝 0) ∧
      BddAbove (range (adaGradDiffWeight (compositeSmoothPart p c) x ε)) ∧
      ∃ κ > 0, ∀ n : ℕ, 1 ≤ n →
        κ * (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤
            compositePathologicalObj p c (x n) - ⨅ y : ℝ, compositePathologicalObj p c y ∧
          κ * (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤
            compositePathologicalObj p c (adaGradAvgIter x n) -
              ⨅ y : ℝ, compositePathologicalObj p c y := by
  have hp : (2 : ℝ) < 6 := by norm_num
  have hc : (4 / 5 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hε : (0 : ℝ) ≤ 0 := le_rfl
  have hη₀ : (0 : ℝ) < 1 / 40 := by norm_num
  have hη₁ : (1 / 40 : ℝ) < (1 - 4 / 5 : ℝ) / ((4 / 5 : ℝ) * (6 - 1)) := by norm_num
  have hx₀ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hexp : (6 : ℝ) / (2 * (6 - 2)) = 3 / 4 := by norm_num
  obtain ⟨κ, hκ, hbd⟩ := compositePathologicalObj_adaGradAvgIter_lower_bound
    (x₀ := 1) hp hc hε hη₀ hη₁ hx₀
  rw [hexp] at hbd
  exact ⟨(compositeSmoothPart_holder_smoothness hp hc).2.2.2.2 1 ⟨zero_lt_one, le_rfl⟩,
    deriv_compositeSmoothPart_zero_eq_neg_one hp (4 / 5),
    isMinOn_compositePathologicalObj_zero (by norm_num) (by norm_num),
    tendsto_adaGradIter_compositeSmoothPart_zero hp hc hε hη₀ hη₁,
    bddAbove_adaGradDiffWeight_compositeSmoothPart hp hc hε hη₀ hη₁,
    κ, hκ, hbd⟩

end DiscussionAndWitnesses

end Papers.arxiv_2606_29893

end
