module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quansen Jiu, Yuhan Cao, "Periodic Solutions
   to the Steady Viscous Burgers Equation: A Constructive Example", arXiv:2608.05677,
   https://arxiv.org/abs/2608.05677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_05677.ErrorFlow

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Higher-Order Error Estimates and Existence of Periodic Solutions

Higher-order `(n + 1)`-th error analysis (Section 3.2) of Jiu and Cao, *Periodic Solutions to
the Steady Viscous Burgers Equation: A Constructive Example* (`arXiv:2608.05677`):

1. **Local Cauchy well-posedness (`lemma_3_3`, `\eqref{6.3}`)**: local `C^2` existence and
   uniqueness for the `(n + 1)`-th order Cauchy problem.
2. **Global existence and uniform bounds on `[0, 2π / λ²]` (`lemma_6_2`)**:
   for `x₀ < -X`, `0 < |λ| < λ'`, and `|y₀| < 1`, the solution of `\eqref{6.4}` exists on
   `[0, 2π / λ²]` and satisfies `-2 M ≤ v(y) < 0` uniformly in `λ` and `y₀`, together with the
   integrating-factor variable `orderHigherW` (`\eqref{6.5}`) and barriers `orderHigherBarUp`,
   `orderHigherBarLow` (`\eqref{65.6}`–`\eqref{65.7}`).
3. **Periodic shooting and `th_6_1`**: boundary defect `orderHigherPhi`
   (`\eqref{6.6}`), uniform `O(λ²)` convergence to `y₀` via `ode_damping_three_bound`
   (`\eqref{6.9}`–`\eqref{6.10}`), variational derivative bounds (`\eqref{6.11}`), and global
   `2π / λ²`-periodic `C²` solutions of `\eqref{6.2}` bounded uniformly in `λ`.
4. **Literal errata counterexamples**: `\eqref{6.12}` and `\eqref{6.13}` exponent typos in
   lines 1289 and 1301 (`not_literal_eq_6_12`, `not_literal_eq_6_13`).

## Main declarations

* `Papers.arxiv_2608_05677.lemma_3_3`
* `Papers.arxiv_2608_05677.orderHigherW`, `Papers.arxiv_2608_05677.orderHigherBarUp`,
  `Papers.arxiv_2608_05677.orderHigherBarLow`
* `Papers.arxiv_2608_05677.lemma_6_2`
* `Papers.arxiv_2608_05677.orderHigherPhi`, `Papers.arxiv_2608_05677.th_6_1`
* `Papers.arxiv_2608_05677.not_literal_eq_6_12`,
  `Papers.arxiv_2608_05677.not_literal_eq_6_13`

## Source correspondence

* Section 3.2 (`\label{6.3}`, `\eqref{6.1}`–`\eqref{6.13}`).

## Formalization Notes

* Equations `\eqref{6.12}` and `\eqref{6.13}` print `-2 y` instead of `-y / 2` and
  `-y / (2 M + 4)` instead of `-(2 M + 4) y` (`not_literal_eq_6_12`, `not_literal_eq_6_13`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_05677

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Real

/-! ### Local Cauchy problem (`\eqref{6.3}`) -/

/-- Local Cauchy problem (`\eqref{6.3}`): for any `n : ℕ`, `lam ≠ 0`, `x₀`, `y₀`, there exists
`T > 0` such that `\eqref{6.3}` has a unique `C^2` solution on `[0, T)`. -/
theorem lemma_3_3 (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (x₀ y₀ : ℝ) :
    ∃ T > 0, ∃ v : ℝ → ℝ,
      ContDiff ℝ 2 v ∧ v 0 = x₀ ∧ deriv v 0 = y₀ ∧
        (∀ y ∈ Ico (0 : ℝ) T, errorSecondOrderLHS n lam v y = 0) ∧
        ∀ w : ℝ → ℝ, w 0 = x₀ → deriv w 0 = y₀ →
          (∀ t ∈ Ico (0 : ℝ) T, DifferentiableAt ℝ w t) →
          ContinuousOn (deriv w) (Ico (0 : ℝ) T) →
          (∀ t ∈ Ioo (0 : ℝ) T,
            DifferentiableAt ℝ (deriv w) t ∧ errorSecondOrderLHS n lam w t = 0) →
          ∀ t ∈ Ico (0 : ℝ) T, w t = v t :=
  local_error_cauchy n hlam x₀ y₀

/-! ### Integrating-factor variable and barriers (`\eqref{6.5}`–`\eqref{65.7}`) -/

section IntegratingFactorBarriers

private lemma pow_two_n_add_two_nonneg (n : ℕ) (lam : ℝ) : 0 ≤ lam ^ (2 * n + 2) := by
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]
  exact pow_nonneg (sq_nonneg lam) (n + 1)

private lemma pow_two_n_add_two_le_one (n : ℕ) {lam : ℝ} (hlam : |lam| ≤ 1) :
    lam ^ (2 * n + 2) ≤ 1 := by
  have hlam2 : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam]
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]
  exact pow_le_one₀ (sq_nonneg lam) hlam2

private lemma pow_two_n_add_two_le_sq (n : ℕ) {lam : ℝ} (hlam : |lam| ≤ 1) :
    lam ^ (2 * n + 2) ≤ lam ^ 2 := by
  have hlam2 : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam]
  have hpow : (lam ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg lam) hlam2
  calc lam ^ (2 * n + 2) = lam ^ 2 * (lam ^ 2) ^ n := by
        rw [show 2 * n + 2 = 2 + 2 * n by ring, pow_add, pow_mul]
    _ ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left hpow (sq_nonneg lam)
    _ = lam ^ 2 := mul_one _

/-- Integrating-factor transformed variable `w_{n+1}` in `\eqref{6.5}`:
`w_{n+1}(y) = exp(-∫_0^y U_n(λ², λ² t) dt) v_{n+1}(y)`. -/
def orderHigherW (n : ℕ) (lam : ℝ) (v : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (-∫ t in (0 : ℝ)..y, approxSum n (lam ^ 2) (lam ^ 2 * t)) * v y

theorem orderHigherW_def (n : ℕ) (lam : ℝ) (v : ℝ → ℝ) :
    orderHigherW n lam v = fun y ↦
      Real.exp (-∫ t in (0 : ℝ)..y, approxSum n (lam ^ 2) (lam ^ 2 * t)) * v y := by
  ext y; rw [orderHigherW]

@[simp]
theorem orderHigherW_apply (n : ℕ) (lam : ℝ) (v : ℝ → ℝ) (y : ℝ) :
    orderHigherW n lam v y =
      Real.exp (-∫ t in (0 : ℝ)..y, approxSum n (lam ^ 2) (lam ^ 2 * t)) * v y := by
  rw [orderHigherW]

theorem orderHigherW_zero (n : ℕ) (lam : ℝ) (v : ℝ → ℝ) :
    orderHigherW n lam v 0 = v 0 := by
  simp [orderHigherW_apply]

/-- Upper barrier `\overline{w}_{n+1}(y) = 2 x₀ / (2 - λ^{2n+2} x₀ y)` in `\eqref{65.6}`. -/
def orderHigherBarUp (n : ℕ) (lam x₀ y : ℝ) : ℝ :=
  2 * x₀ / (2 - lam ^ (2 * n + 2) * x₀ * y)

theorem orderHigherBarUp_def (n : ℕ) (lam x₀ : ℝ) :
    orderHigherBarUp n lam x₀ = fun y ↦ 2 * x₀ / (2 - lam ^ (2 * n + 2) * x₀ * y) := by
  ext y; rw [orderHigherBarUp]

@[simp]
theorem orderHigherBarUp_apply (n : ℕ) (lam x₀ y : ℝ) :
    orderHigherBarUp n lam x₀ y = 2 * x₀ / (2 - lam ^ (2 * n + 2) * x₀ * y) := by
  rw [orderHigherBarUp]

theorem orderHigherBarUp_zero (n : ℕ) (lam x₀ : ℝ) :
    orderHigherBarUp n lam x₀ 0 = x₀ := by
  simp [orderHigherBarUp_apply]

/-- Lower barrier `\underline{w}_{n+1}(y) = x₀ - M exp(8π / λ²) y` in `\eqref{65.7}`. -/
def orderHigherBarLow (lam x₀ M y : ℝ) : ℝ :=
  x₀ - M * Real.exp (8 * π / lam ^ 2) * y

theorem orderHigherBarLow_def (lam x₀ M : ℝ) :
    orderHigherBarLow lam x₀ M = fun y ↦ x₀ - M * Real.exp (8 * π / lam ^ 2) * y := by
  ext y; rw [orderHigherBarLow]

@[simp]
theorem orderHigherBarLow_apply (lam x₀ M y : ℝ) :
    orderHigherBarLow lam x₀ M y = x₀ - M * Real.exp (8 * π / lam ^ 2) * y := by
  rw [orderHigherBarLow]

theorem orderHigherBarLow_zero (lam x₀ M : ℝ) :
    orderHigherBarLow lam x₀ M 0 = x₀ := by
  simp [orderHigherBarLow_apply]

private lemma orderHigherBarUp_denom_pos (n : ℕ) (lam : ℝ) {x₀ y : ℝ}
    (hx₀ : x₀ < 0) (hy : 0 ≤ y) :
    0 < 2 - lam ^ (2 * n + 2) * x₀ * y := by
  have hpow := pow_two_n_add_two_nonneg n lam
  have hnonpos : lam ^ (2 * n + 2) * x₀ * y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpow hx₀.le) hy
  linarith

theorem orderHigherBarUp_neg (n : ℕ) (lam : ℝ) {x₀ y : ℝ} (hx₀ : x₀ < 0) (hy : 0 ≤ y) :
    orderHigherBarUp n lam x₀ y < 0 := by
  rw [orderHigherBarUp_apply]
  exact div_neg_of_neg_of_pos (by linarith) (orderHigherBarUp_denom_pos n lam hx₀ hy)

theorem hasDerivAt_orderHigherBarUp (n : ℕ) (lam : ℝ) {x₀ y : ℝ}
    (hx₀ : x₀ < 0) (hy : 0 ≤ y) :
    HasDerivAt (orderHigherBarUp n lam x₀)
      ((lam ^ (2 * n + 2) / 2) * orderHigherBarUp n lam x₀ y ^ 2) y := by
  rw [orderHigherBarUp_def]
  have hden : 2 - lam ^ (2 * n + 2) * x₀ * y ≠ 0 :=
    (orderHigherBarUp_denom_pos n lam hx₀ hy).ne'
  have hd_den : HasDerivAt (fun t : ℝ ↦ 2 - lam ^ (2 * n + 2) * x₀ * t)
      (-(lam ^ (2 * n + 2) * x₀)) y := by
    have h1 := (hasDerivAt_id y).const_mul (lam ^ (2 * n + 2) * x₀)
    exact ((hasDerivAt_const y (2 : ℝ)).sub h1).congr_deriv (by simp)
  have hinv := (hd_den.inv hden).const_mul (2 * x₀)
  have hfun : (fun t : ℝ ↦ 2 * x₀ / (2 - lam ^ (2 * n + 2) * x₀ * t)) =
      fun t : ℝ ↦ 2 * x₀ * (2 - lam ^ (2 * n + 2) * x₀ * t)⁻¹ := by
    ext t; ring
  rw [hfun]
  refine hinv.congr_deriv ?_
  field_simp [hden]

theorem hasDerivAt_orderHigherBarLow (lam x₀ M y : ℝ) :
    HasDerivAt (orderHigherBarLow lam x₀ M) (-M * Real.exp (8 * π / lam ^ 2)) y := by
  rw [orderHigherBarLow_def]
  have h1 := (hasDerivAt_id y).const_mul (M * Real.exp (8 * π / lam ^ 2))
  exact ((hasDerivAt_const y x₀).sub h1).congr_deriv (by simp)

theorem hasDerivAt_orderHigherW {n : ℕ} {lam x₀ y₀ y : ℝ} {v : ℝ → ℝ}
    (hv : HasDerivAt v (errorFirstOrderRHS n lam x₀ y₀ y (v y)) y) :
    let J : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, approxSum n (lam ^ 2) (lam ^ 2 * t)
    HasDerivAt (orderHigherW n lam v)
      ((lam ^ (2 * n + 2) / 2) * Real.exp (J y) * orderHigherW n lam v y ^ 2 +
        Real.exp (-J y) *
          (scaledErrorAntideriv n lam (lam ^ 2 * y) + y₀ -
            (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀)) y := by
  intro J
  have hcU : Continuous (fun t : ℝ ↦ approxSum n (lam ^ 2) (lam ^ 2 * t)) :=
    (contDiff_approxSum n (lam ^ 2)).continuous.comp (continuous_const.mul continuous_id)
  have hJ : HasDerivAt J (approxSum n (lam ^ 2) (lam ^ 2 * y)) y :=
    (hcU.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hexp : HasDerivAt (fun r ↦ Real.exp (-J r))
      (-approxSum n (lam ^ 2) (lam ^ 2 * y) * Real.exp (-J y)) y := by
    simpa [mul_comm] using hJ.neg.exp
  rw [orderHigherW_def]
  refine (hexp.mul hv).congr_deriv ?_
  dsimp only
  rw [errorFirstOrderRHS_apply]
  have hexp_sq : Real.exp (J y) * Real.exp (-J y) ^ 2 = Real.exp (-J y) := by
    rw [sq, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  calc (-approxSum n (lam ^ 2) (lam ^ 2 * y) * Real.exp (-J y)) * v y +
        Real.exp (-J y) *
          ((lam ^ (2 * n + 2) / 2) * v y ^ 2 + approxSum n (lam ^ 2) (lam ^ 2 * y) * v y +
            scaledErrorAntideriv n lam (lam ^ 2 * y) + y₀ -
            (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀)
      = (lam ^ (2 * n + 2) / 2) * (Real.exp (J y) * Real.exp (-J y) ^ 2) * v y ^ 2 +
          Real.exp (-J y) *
            (scaledErrorAntideriv n lam (lam ^ 2 * y) + y₀ -
              (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) := by
          rw [hexp_sq]; ring
    _ = (lam ^ (2 * n + 2) / 2) * Real.exp (J y) * (Real.exp (-J y) * v y) ^ 2 +
          Real.exp (-J y) *
            (scaledErrorAntideriv n lam (lam ^ 2 * y) + y₀ -
              (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) := by ring

end IntegratingFactorBarriers

/-! ### Core uniform bounds and `lemma_6_2` -/

section Lemma62Section

private lemma abs_clamp_sub_le (R w₁ w₂ : ℝ) :
    |max (-R) (min R w₁) - max (-R) (min R w₂)| ≤ |w₁ - w₂| := by
  have hmin : |min R w₁ - min R w₂| ≤ |w₁ - w₂| := by
    rcases le_total R w₁ with h₁ | h₁ <;> rcases le_total R w₂ with h₂ | h₂
    · simp [min_eq_left h₁, min_eq_left h₂]
    · rw [min_eq_left h₁, min_eq_right h₂, abs_of_nonneg (sub_nonneg.mpr h₂),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right h₁, min_eq_left h₂, abs_of_nonpos (sub_nonpos.mpr h₁),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right h₁, min_eq_right h₂]
  have hmax : ∀ a b c : ℝ, |max a b - max a c| ≤ |b - c| := fun a b c ↦ by
    rcases le_total a b with h₁ | h₁ <;> rcases le_total a c with h₂ | h₂
    · simp [max_eq_right h₁, max_eq_right h₂]
    · rw [max_eq_right h₁, max_eq_left h₂, abs_of_nonneg (sub_nonneg.mpr h₁),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left h₁, max_eq_right h₂, abs_of_nonpos (sub_nonpos.mpr h₂),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left h₁, max_eq_left h₂]
  exact (hmax (-R) (min R w₁) (min R w₂)).trans hmin

private lemma abs_clamp_le {R : ℝ} (hR : 0 ≤ R) (w : ℝ) :
    |max (-R) (min R w)| ≤ R := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private structure HigherOrderData (n : ℕ) where
  C_U : ℝ
  hCU_pos : 0 < C_U
  hCU_bd : ∀ {lam x : ℝ}, |lam| ≤ 1 → |approxSum n (lam ^ 2) x - approxBase x| ≤ C_U * lam ^ 2
  B_F : ℝ
  hBF_pos : 0 < B_F
  hBF_bd : ∀ {lam x : ℝ}, |lam| ≤ 1 → |scaledErrorAntideriv n lam x| ≤ B_F
  B_F' : ℝ
  hBF'_pos : 0 < B_F'
  hBF'_bd : ∀ {lam x : ℝ}, |lam| ≤ 1 → x ∈ Icc (0 : ℝ) (2 * π) →
    |scaledErrorAntideriv n lam x| ≤ B_F' * (2 * π - x)
  X : ℝ
  hX_eq : X = 2 * B_F + 4
  lam' : ℝ
  hlam'_pos : 0 < lam'
  hlam'_le : lam' ≤ 1 / 2
  hU_bd : ∀ {lam : ℝ}, |lam| < lam' → ∀ x : ℝ,
    -4 < approxSum n (lam ^ 2) x ∧ approxSum n (lam ^ 2) x < -1 / 2

private def mkHigherOrderData (n : ℕ) : HigherOrderData n :=
  let hU := approxSum_sub_base_bound n
  let C_U : ℝ := Classical.choose hU
  have hCU : 0 < C_U ∧ ∀ {lam x : ℝ}, |lam| ≤ 1 →
      |approxSum n (lam ^ 2) x - approxBase x| ≤ C_U * lam ^ 2 := Classical.choose_spec hU
  let hF := scaledErrorAntideriv_uniform_bound n
  let B_F : ℝ := Classical.choose hF
  have hBF : 0 < B_F ∧ ∀ {lam x : ℝ}, |lam| ≤ 1 →
      |scaledErrorAntideriv n lam x| ≤ B_F := Classical.choose_spec hF
  let hF' := scaledErrorAntideriv_dist_two_pi_le n
  let B_F' : ℝ := Classical.choose hF'
  have hBF' : 0 < B_F' ∧ ∀ {lam x : ℝ}, |lam| ≤ 1 → x ∈ Icc (0 : ℝ) (2 * π) →
      |scaledErrorAntideriv n lam x| ≤ B_F' * (2 * π - x) := Classical.choose_spec hF'
  let lam' : ℝ := min (1 / 2 : ℝ) (1 / Real.sqrt (2 * C_U + 2))
  have hlam'_pos : 0 < lam' := lt_min (by norm_num)
    (div_pos one_pos (Real.sqrt_pos.mpr (by linarith [hCU.1])))
  { C_U := C_U
    hCU_pos := hCU.1
    hCU_bd := hCU.2
    B_F := B_F
    hBF_pos := hBF.1
    hBF_bd := hBF.2
    B_F' := B_F'
    hBF'_pos := hBF'.1
    hBF'_bd := hBF'.2
    X := 2 * B_F + 4
    hX_eq := rfl
    lam' := lam'
    hlam'_pos := hlam'_pos
    hlam'_le := min_le_left _ _
    hU_bd := fun {lam} hlam x ↦ by
      have hlam1 : |lam| ≤ 1 := (hlam.le.trans (min_le_left _ _)).trans (by norm_num)
      have hsq_rt : |lam| < 1 / Real.sqrt (2 * C_U + 2) := hlam.trans_le (min_le_right _ _)
      have hsq : lam ^ 2 < 1 / (2 * C_U + 2) := by
        have hpos : 0 < 2 * C_U + 2 := by linarith [hCU.1]
        have habs_sq : lam ^ 2 < (1 / Real.sqrt (2 * C_U + 2)) ^ 2 := by
          rw [← sq_abs lam]
          exact pow_lt_pow_left₀ hsq_rt (abs_nonneg lam) two_ne_zero
        rwa [div_pow, one_pow, Real.sq_sqrt hpos.le] at habs_sq
      have hCU_lam : C_U * lam ^ 2 < 1 / 2 := by
        have h1 : (2 * C_U + 2) * lam ^ 2 < 1 := (lt_div_iff₀' (by linarith [hCU.1])).mp hsq
        nlinarith [sq_nonneg lam]
      have hdiff := abs_le.mp (hCU.2 (lam := lam) (x := x) hlam1)
      have hbase_lo : -3 ≤ approxBase x := by rw [approxBase_apply]; linarith [Real.cos_le_one x]
      have hbase_hi : approxBase x ≤ -1 := by
        rw [approxBase_apply]; linarith [Real.neg_one_le_cos x]
      constructor <;> linarith }

private lemma forcing_const_bounds {n : ℕ} (d : HigherOrderData n) {x₀ lam y₀ : ℝ}
    (hx₀ : x₀ < -d.X) (hlam : |lam| < d.lam') (hy₀ : |y₀| < 1) :
    let M : ℝ := d.B_F + 2 + x₀ ^ 2 - 4 * x₀
    0 < M ∧ |x₀| < 2 * M ∧ ∀ y : ℝ,
      -M < scaledErrorAntideriv n lam (lam ^ 2 * y) + y₀ -
          (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀ ∧
        scaledErrorAntideriv n lam (lam ^ 2 * y) + y₀ -
          (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀ < -1 := by
  intro M
  have hx₀_lt4 : x₀ < -4 := by rw [d.hX_eq] at hx₀; linarith [d.hBF_pos]
  have hM_pos : 0 < M := by nlinarith [d.hBF_pos]
  have hx₀_lt_M : |x₀| < 2 * M := by rw [abs_of_neg (by linarith)]; nlinarith [d.hBF_pos]
  refine ⟨hM_pos, hx₀_lt_M, fun y ↦ ?_⟩
  have hlam1 : |lam| ≤ 1 := (hlam.le.trans d.hlam'_le).trans (by norm_num)
  have hpow_le := pow_two_n_add_two_le_one n hlam1
  have hpow_nn := pow_two_n_add_two_nonneg n lam
  have hF_bd := abs_le.mp (d.hBF_bd (lam := lam) (x := lam ^ 2 * y) hlam1)
  have hU0 := d.hU_bd hlam 0
  have hy₀_bd := abs_lt.mp hy₀
  have hprod_hi : -approxSum n (lam ^ 2) 0 * x₀ < (1 / 2) * x₀ := by nlinarith
  have hprod_lo : 4 * x₀ < -approxSum n (lam ^ 2) 0 * x₀ := by nlinarith
  have hsq_hi : (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 ≤ x₀ ^ 2 := by nlinarith [sq_nonneg x₀]
  have hsq_lo : 0 ≤ (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 := mul_nonneg (by positivity) (sq_nonneg x₀)
  constructor
  · linarith [hF_bd.1, hy₀_bd.1]
  · rw [d.hX_eq] at hx₀; linarith [hF_bd.2, hy₀_bd.2]

private lemma exit_time_interval_bound {n : ℕ} (d : HigherOrderData n) {x₀ lam y₀ : ℝ}
    (hx₀ : x₀ < -d.X) (hlam0 : lam ≠ 0) (hlam : |lam| < d.lam') (hy₀ : |y₀| < 1)
    {u : ℝ → ℝ} (hu0 : u 0 = x₀) (hu_cont : ContinuousOn u (Icc 0 (2 * π / lam ^ 2)))
    (hu_ode : ∀ y ∈ Ioo (0 : ℝ) (2 * π / lam ^ 2),
      |u y| ≤ 2 * (d.B_F + 2 + x₀ ^ 2 - 4 * x₀) + 1 →
      HasDerivAt u (errorFirstOrderRHS n lam x₀ y₀ y (u y)) y) :
    let M : ℝ := d.B_F + 2 + x₀ ^ 2 - 4 * x₀
    ∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2), -2 * M ≤ u y ∧ u y < 0 := by
  intro M
  set R : ℝ := 2 * M + 1
  set L : ℝ := 2 * π / lam ^ 2
  have hL : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam0)
  have hx₀_lt4 : x₀ < -4 := by rw [d.hX_eq] at hx₀; linarith [d.hBF_pos]
  obtain ⟨hM_pos, hx₀_bd, hc_bd⟩ := forcing_const_bounds d hx₀ hlam hy₀
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hlam1 : |lam| ≤ 1 := (hlam.le.trans d.hlam'_le).trans (by norm_num)
  have hpow_le := pow_two_n_add_two_le_one n hlam1
  have hpow_nn := pow_two_n_add_two_nonneg n lam
  let Fc : ℝ → ℝ → ℝ := fun t w ↦ errorFirstOrderRHS n lam x₀ y₀ t (max (-R) (min R w))
  let K : ℝ := 2 * R + 4
  have hK : 0 ≤ K := by dsimp only [K]; linarith
  have hFc_lip : ∀ t ∈ Ioo (0 : ℝ) L, ∀ w₁ w₂, |Fc t w₁ - Fc t w₂| ≤ K * |w₁ - w₂| := by
    intro t _ w₁ w₂
    set c₁ : ℝ := max (-R) (min R w₁)
    set c₂ : ℝ := max (-R) (min R w₂)
    have hc₁ : |c₁| ≤ R := abs_clamp_le hR_pos.le w₁
    have hc₂ : |c₂| ≤ R := abs_clamp_le hR_pos.le w₂
    have hU := d.hU_bd hlam (lam ^ 2 * t)
    have hU_abs : |approxSum n (lam ^ 2) (lam ^ 2 * t)| ≤ 4 :=
      abs_le.mpr ⟨hU.1.le, by linarith [hU.2]⟩
    have hdiff : Fc t w₁ - Fc t w₂ =
        ((lam ^ (2 * n + 2) / 2) * (c₁ + c₂) + approxSum n (lam ^ 2) (lam ^ 2 * t)) *
          (c₁ - c₂) := by
      dsimp only [Fc]; rw [errorFirstOrderRHS_apply, errorFirstOrderRHS_apply]; ring
    have hcoef :
        |(lam ^ (2 * n + 2) / 2) * (c₁ + c₂) + approxSum n (lam ^ 2) (lam ^ 2 * t)| ≤ K := by
      have h1 : |(lam ^ (2 * n + 2) / 2) * (c₁ + c₂)| ≤ 1 * (R + R) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hpow_nn zero_le_two)]
        exact mul_le_mul (by linarith) ((abs_add_le c₁ c₂).trans (add_le_add hc₁ hc₂))
          (abs_nonneg _) zero_le_one
      have h2 := abs_add_le ((lam ^ (2 * n + 2) / 2) * (c₁ + c₂))
        (approxSum n (lam ^ 2) (lam ^ 2 * t))
      dsimp only [K]; linarith
    rw [hdiff, abs_mul]
    exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (abs_clamp_sub_le R w₁ w₂) hK)
  have hFc_lip1 : ∀ t ∈ Ioo (0 : ℝ) L, ∀ w₁ w₂, w₂ ≤ w₁ → Fc t w₁ - Fc t w₂ ≤ K * (w₁ - w₂) := by
    intro t ht w₁ w₂ hw
    refine (le_abs_self _).trans ?_
    simpa only [abs_of_nonneg (sub_nonneg.mpr hw)] using hFc_lip t ht w₁ w₂
  have hlow_barrier : ∀ t : ℝ, 0 ≤ Fc t (-2 * M) := fun t ↦ by
    have hcl : max (-R) (min R (-2 * M)) = -2 * M := by
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    dsimp only [Fc]
    rw [hcl, errorFirstOrderRHS_apply]
    have hU := d.hU_bd hlam (lam ^ 2 * t)
    have hUmul : M < approxSum n (lam ^ 2) (lam ^ 2 * t) * (-2 * M) := by nlinarith
    have hsq : 0 ≤ (lam ^ (2 * n + 2) / 2) * (-2 * M) ^ 2 :=
      mul_nonneg (div_nonneg hpow_nn zero_le_two) (sq_nonneg _)
    linarith [(hc_bd t).1]
  have hup_barrier : ∀ t : ℝ, Fc t 0 ≤ 0 := fun t ↦ by
    have hcl : max (-R) (min R (0 : ℝ)) = 0 := by
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    dsimp only [Fc]; rw [hcl, errorFirstOrderRHS_apply]; norm_num; linarith [(hc_bd t).2]
  have hu_bd : ∀ y ∈ Icc (0 : ℝ) L, |u y| < 2 * M + 1 / 2 := by
    let S : Set ℝ := Icc 0 L ∩ (fun y ↦ |u y|) ⁻¹' Ici (2 * M + 1 / 2)
    have hS_empty : S = ∅ := by
      by_contra hne
      have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      have hS_closed : IsClosed S :=
        hu_cont.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_comp : IsCompact S :=
        IsCompact.of_isClosed_subset isCompact_Icc hS_closed inter_subset_left
      obtain ⟨t₀, ht₀, ht₀_min⟩ := hS_comp.exists_isLeast hS_ne
      have ht₀_pos : 0 < t₀ := by
        rcases eq_or_lt_of_le ht₀.1.1 with h0 | hpos
        · have hbad : 2 * M + 1 / 2 ≤ |u 0| := h0 ▸ ht₀.2
          rw [hu0] at hbad; linarith
        · exact hpos
      have hsub_t₀ : Icc 0 t₀ ⊆ Icc 0 L := Icc_subset_Icc_right ht₀.1.2
      have hsub_oo : Ioo 0 t₀ ⊆ Ioo 0 L := Ioo_subset_Ioo_right ht₀.1.2
      have hu_t₀_bd : ∀ y ∈ Icc 0 t₀, |u y| ≤ 2 * M + 1 / 2 := fun y hy ↦ by
        rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
        · have hmem : Icc 0 L ∈ 𝓝[<] y :=
            mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht₀.1.2⟩
          have hlim : Tendsto (fun s ↦ |u s|) (𝓝[<] y) (𝓝 |u y|) :=
            (hu_cont.abs y ht₀.1).tendsto.mono_left (nhdsWithin_le_of_mem hmem)
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
          by_contra hs_gt
          push Not at hs_gt
          have hs_mem : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans ht₀.1.2⟩, hs_gt.le⟩
          linarith [ht₀_min hs_mem, hs.2]
        · by_contra hy_gt
          push Not at hy_gt
          have hy_mem : y ∈ S := ⟨⟨hy.1, hy.2.trans ht₀.1.2⟩, hy_gt.le⟩
          linarith [ht₀_min hy_mem, hy_lt]
      have hu_Fc : ∀ y ∈ Ioo 0 t₀, HasDerivAt u (Fc y (u y)) y := fun y hy ↦ by
        have hyR : |u y| ≤ R := (hu_t₀_bd y (Ioo_subset_Icc_self hy)).trans (by linarith)
        have hcl : max (-R) (min R (u y)) = u y := by
          have hle := abs_le.mp hyR; rw [min_eq_right hle.2, max_eq_right hle.1]
        dsimp only [Fc]; rw [hcl]; exact hu_ode y (hsub_oo hy) hyR
      have hlow_t₀ := ODE.ode_comparison_le_of_le (a := 0) (b := t₀) hK continuousOn_const
        (hu_cont.mono hsub_t₀) (fun t _ ↦ hasDerivAt_const t (-2 * M)) hu_Fc
        (fun t ht ↦ hFc_lip1 t (hsub_oo ht)) (fun t _ ↦ hlow_barrier t) (fun _ _ ↦ le_rfl)
        (by rw [hu0]; linarith [abs_lt.mp hx₀_bd]) t₀ ⟨ht₀_pos.le, le_rfl⟩
      have hup_t₀ := ODE.ode_comparison_lt_of_lt (a := 0) (b := t₀) hK (hu_cont.mono hsub_t₀)
        continuousOn_const hu_Fc (fun t _ ↦ hasDerivAt_const t (0 : ℝ))
        (fun t ht ↦ hFc_lip t (hsub_oo ht)) (fun _ _ ↦ le_rfl) (fun t _ ↦ hup_barrier t)
        (by rw [hu0]; linarith) t₀ ⟨ht₀_pos.le, le_rfl⟩
      have hbad : |u t₀| ≤ 2 * M := abs_le.mpr ⟨by linarith, by linarith [hup_t₀]⟩
      have hmem : 2 * M + 1 / 2 ≤ |u t₀| := ht₀.2
      linarith
    intro y hy
    by_contra hy_ge
    push Not at hy_ge
    have hy_mem : y ∈ S := ⟨hy, hy_ge⟩
    rw [hS_empty] at hy_mem
    exact hy_mem
  have hu_Fc_all : ∀ y ∈ Ioo 0 L, HasDerivAt u (Fc y (u y)) y := fun y hy ↦ by
    have hyR : |u y| ≤ R := (hu_bd y (Ioo_subset_Icc_self hy)).le.trans (by linarith)
    have hcl : max (-R) (min R (u y)) = u y := by
      have hle := abs_le.mp hyR; rw [min_eq_right hle.2, max_eq_right hle.1]
    dsimp only [Fc]; rw [hcl]; exact hu_ode y hy hyR
  intro y hy
  have hlow := ODE.ode_comparison_le_of_le (a := 0) (b := L) hK continuousOn_const hu_cont
    (fun t _ ↦ hasDerivAt_const t (-2 * M)) hu_Fc_all hFc_lip1 (fun t _ ↦ hlow_barrier t)
    (fun _ _ ↦ le_rfl) (by rw [hu0]; linarith [abs_lt.mp hx₀_bd]) y hy
  have hup := ODE.ode_comparison_lt_of_lt (a := 0) (b := L) hK hu_cont continuousOn_const
    hu_Fc_all (fun t _ ↦ hasDerivAt_const t (0 : ℝ)) hFc_lip (fun _ _ ↦ le_rfl)
    (fun t _ ↦ hup_barrier t) (by rw [hu0]; linarith) y hy
  exact ⟨hlow, hup⟩

private lemma lemma_6_2_core {n : ℕ} (d : HigherOrderData n) {x₀ : ℝ} (hx₀ : x₀ < -d.X) :
    let M : ℝ := d.B_F + 2 + x₀ ^ 2 - 4 * x₀
    0 < M ∧ ∀ {lam y₀ : ℝ}, lam ≠ 0 → |lam| < d.lam' → |y₀| < 1 →
      let v := errorSolFlow n lam x₀ y₀ (2 * M + 1)
      ContDiff ℝ 2 v ∧ v 0 = x₀ ∧ deriv v 0 = y₀ ∧
        (∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2),
          HasDerivAt v (errorFirstOrderRHS n lam x₀ y₀ y (v y)) y) ∧
        (∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2), -2 * M ≤ v y ∧ v y < 0) ∧
        (∀ w : ℝ → ℝ, w 0 = x₀ → ContinuousOn w (Icc (0 : ℝ) (2 * π / lam ^ 2)) →
          (∀ y ∈ Ioo (0 : ℝ) (2 * π / lam ^ 2),
            HasDerivAt w (errorFirstOrderRHS n lam x₀ y₀ y (w y)) y) →
          ∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2), w y = v y) := by
  intro M
  have hM_pos : 0 < M := by
    have hx₀_lt4 : x₀ < -4 := by rw [d.hX_eq] at hx₀; linarith [d.hBF_pos]
    nlinarith [d.hBF_pos]
  refine ⟨hM_pos, fun {lam y₀} hlam0 hlam hy₀ ↦ ?_⟩
  set R : ℝ := 2 * M + 1
  set L : ℝ := 2 * π / lam ^ 2
  have hL : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam0)
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  let v : ℝ → ℝ := errorSolFlow n lam x₀ y₀ R
  have hv_bd : ∀ y ∈ Icc (0 : ℝ) L, -2 * M ≤ v y ∧ v y < 0 :=
    exit_time_interval_bound d hx₀ hlam0 hlam hy₀ (errorSolFlow_zero_arg n lam x₀ y₀ R)
      (continuous_errorSolFlow n lam x₀ y₀ R).continuousOn fun y _ hyR ↦
        hasDerivAt_errorSolFlow_of_bound hR_pos.le hyR
  have hv_abs : ∀ y ∈ Icc (0 : ℝ) L, |v y| ≤ R := fun y hy ↦ by
    have h := hv_bd y hy
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hv_ode : ∀ y ∈ Icc (0 : ℝ) L, HasDerivAt v (errorFirstOrderRHS n lam x₀ y₀ y (v y)) y :=
    fun y hy ↦ hasDerivAt_errorSolFlow_of_bound hR_pos.le (hv_abs y hy)
  have hdv0 : deriv v 0 = y₀ := by
    have hd0 := (hv_ode 0 ⟨le_rfl, hL.le⟩).deriv
    dsimp only [v] at hd0
    rwa [errorSolFlow_zero_arg, errorFirstOrderRHS_init] at hd0
  refine ⟨contDiff_two_errorSolFlow n lam x₀ y₀ R, errorSolFlow_zero_arg n lam x₀ y₀ R, hdv0,
    hv_ode, hv_bd, fun w hw0 hw_cont hw_ode y hy ↦ ?_⟩
  have hw_bd := exit_time_interval_bound d hx₀ hlam0 hlam hy₀ hw0 hw_cont fun t ht _ ↦ hw_ode t ht
  have hw_abs : ∀ t ∈ Icc (0 : ℝ) L, |w t| ≤ R := fun t ht ↦ by
    have h := hw_bd t ht
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  exact errorSolFlow_eq_of_hasDerivAt hR_pos.le ⟨le_rfl, hL.le⟩ hw_cont hw0 hw_abs hw_ode hy

/-- Global existence and uniform bounds on `[0, 2π / λ²]`: for each `n`, there
exist `X > 0` and `lam' > 0` such that for any `x₀ < -X`, there exists `M > 0` such that for
all `lam ≠ 0`, `|lam| < lam'`, `|y₀| < 1`, the solution `v = errorSolFlow n lam x₀ y₀ (2 * M + 1)`
of `\eqref{6.4}` exists on `[0, 2π / λ²]`, satisfies `-2 M ≤ v y < 0`, and is unique. -/
theorem lemma_6_2 (n : ℕ) :
    ∃ X > 0, ∃ lam' > 0, ∀ {x₀ : ℝ}, x₀ < -X → ∃ M > 0, ∀ {lam y₀ : ℝ},
      lam ≠ 0 → |lam| < lam' → |y₀| < 1 →
        let v := errorSolFlow n lam x₀ y₀ (2 * M + 1)
        ContDiff ℝ 2 v ∧ v 0 = x₀ ∧ deriv v 0 = y₀ ∧
          (∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2),
            HasDerivAt v (errorFirstOrderRHS n lam x₀ y₀ y (v y)) y) ∧
          (∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2), -2 * M ≤ v y ∧ v y < 0) ∧
          (∀ w : ℝ → ℝ, w 0 = x₀ → ContinuousOn w (Icc (0 : ℝ) (2 * π / lam ^ 2)) →
            (∀ y ∈ Ioo (0 : ℝ) (2 * π / lam ^ 2),
              HasDerivAt w (errorFirstOrderRHS n lam x₀ y₀ y (w y)) y) →
            ∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2), w y = v y) := by
  let d := mkHigherOrderData n
  have hX_pos : 0 < d.X := by rw [d.hX_eq]; linarith [d.hBF_pos]
  refine ⟨d.X, hX_pos, d.lam', d.hlam'_pos, fun {x₀} hx₀ ↦ ?_⟩
  obtain ⟨hM, hv⟩ := lemma_6_2_core d hx₀
  exact ⟨_, hM, hv⟩

/-- Integrating-factor barrier comparison (`\eqref{6.5}`–`\eqref{65.7}`): for `x₀ < -X`,
`0 < |lam| < lam'`, `|y₀| < 1`, `orderHigherBarLow ≤ orderHigherW ≤ orderHigherBarUp`
holds on `[0, 2π / λ²]`. -/
theorem orderHigherW_barriers (n : ℕ) :
    ∃ X > 0, ∃ lam' > 0, ∀ {x₀ : ℝ}, x₀ < -X → ∃ M > 0, ∀ {lam y₀ : ℝ},
      lam ≠ 0 → |lam| < lam' → |y₀| < 1 →
        let v := errorSolFlow n lam x₀ y₀ (2 * M + 1)
        ∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2),
          orderHigherBarLow lam x₀ M y ≤ orderHigherW n lam v y ∧
            orderHigherW n lam v y ≤ orderHigherBarUp n lam x₀ y := by
  let d := mkHigherOrderData n
  have hX_pos : 0 < d.X := by rw [d.hX_eq]; linarith [d.hBF_pos]
  refine ⟨d.X, hX_pos, d.lam', d.hlam'_pos, fun {x₀} hx₀ ↦ ?_⟩
  let M : ℝ := d.B_F + 2 + x₀ ^ 2 - 4 * x₀
  have hx₀_lt4 : x₀ < -4 := by rw [d.hX_eq] at hx₀; linarith [d.hBF_pos]
  have hx₀_neg : x₀ < 0 := by linarith
  have hM_pos : 0 < M := by nlinarith [d.hBF_pos]
  refine ⟨M, hM_pos, fun {lam y₀} hlam0 hlam hy₀ y hy ↦ ?_⟩
  let v : ℝ → ℝ := errorSolFlow n lam x₀ y₀ (2 * M + 1)
  set L : ℝ := 2 * π / lam ^ 2
  have hL : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam0)
  obtain ⟨hM_pos', hx₀_M, hc_bd⟩ := forcing_const_bounds d hx₀ hlam hy₀
  obtain ⟨_, hv_all⟩ := lemma_6_2_core d hx₀
  obtain ⟨_, _, _, hv_ode, hv_bd, _⟩ := hv_all hlam0 hlam hy₀
  let J : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, approxSum n (lam ^ 2) (lam ^ 2 * t)
  have hcU : Continuous (fun t : ℝ ↦ approxSum n (lam ^ 2) (lam ^ 2 * t)) :=
    (contDiff_approxSum n (lam ^ 2)).continuous.comp (continuous_const.mul continuous_id)
  have hJ_le : ∀ s ∈ Icc (0 : ℝ) L, J s ≤ 0 := fun s hs ↦ by
    simpa [J] using intervalIntegral.integral_mono_on (μ := volume) hs.1
      (hcU.intervalIntegrable 0 s) (intervalIntegrable_const (c := (0 : ℝ)))
      fun t _ ↦ (d.hU_bd hlam (lam ^ 2 * t)).2.le.trans (by norm_num)
  have hnegJ_le : ∀ s ∈ Icc (0 : ℝ) L, -J s ≤ 8 * π / lam ^ 2 := fun s hs ↦ by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hs.1
      (intervalIntegrable_const (c := (-4 : ℝ))) (hcU.intervalIntegrable 0 s)
      fun t _ ↦ (d.hU_bd hlam (lam ^ 2 * t)).1.le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    calc -J s ≤ -(s * (-4)) := neg_le_neg hmono
      _ = s * 4 := by ring
      _ ≤ L * 4 := mul_le_mul_of_nonneg_right hs.2 (by norm_num)
      _ = 8 * π / lam ^ 2 := by dsimp only [L]; ring
  have hw_cont : ContinuousOn (orderHigherW n lam v) (Icc 0 L) := by
    rw [orderHigherW_def]
    have hJc : Continuous J := continuous_iff_continuousAt.mpr fun r ↦
      (hcU.integral_hasStrictDerivAt 0 r).hasDerivAt.continuousAt
    exact (Real.continuous_exp.comp hJc.neg).continuousOn.mul
      (continuous_errorSolFlow n lam x₀ y₀ (2 * M + 1)).continuousOn
  have hw_deriv : ∀ s ∈ Ioo (0 : ℝ) L,
      HasDerivAt (orderHigherW n lam v)
        ((lam ^ (2 * n + 2) / 2) * Real.exp (J s) * orderHigherW n lam v s ^ 2 +
          Real.exp (-J s) *
            (scaledErrorAntideriv n lam (lam ^ 2 * s) + y₀ -
              (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀)) s :=
    fun s hs ↦ hasDerivAt_orderHigherW (hv_ode s (Ioo_subset_Icc_self hs))
  have hbarUp_cont : ContinuousOn (orderHigherBarUp n lam x₀) (Icc 0 L) := by
    rw [orderHigherBarUp_def]
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun s hs ↦ (orderHigherBarUp_denom_pos n lam hx₀_neg hs.1).ne'
  have hpow := pow_two_n_add_two_nonneg n lam
  have hlow_cmp := ODE.ode_comparison_le_of_le (a := 0) (b := L) (K := 0)
    (F := fun _ _ ↦ -M * Real.exp (8 * π / lam ^ 2)) le_rfl
    (by rw [orderHigherBarLow_def]; fun_prop) hw_cont
    (fun t _ ↦ hasDerivAt_orderHigherBarLow lam x₀ M t) hw_deriv
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (fun t ht ↦ by
      have ht_icc := Ioo_subset_Icc_self ht
      have hq_nn : 0 ≤ (lam ^ (2 * n + 2) / 2) * Real.exp (J t) * orderHigherW n lam v t ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg hpow zero_le_two) (Real.exp_pos _).le) (sq_nonneg _)
      have hexp_le := Real.exp_le_exp.mpr (hnegJ_le t ht_icc)
      have h1 : -M * Real.exp (-J t) ≤ Real.exp (-J t) *
          (scaledErrorAntideriv n lam (lam ^ 2 * t) + y₀ -
            (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) := by
        nlinarith [Real.exp_pos (-J t), (hc_bd t).1]
      nlinarith [hM_pos])
    (by
      rw [orderHigherBarLow_zero, orderHigherW_zero]
      dsimp only [v]; rw [errorSolFlow_zero_arg])
  let K_w : ℝ := Real.exp (8 * π / lam ^ 2) * (2 * M) + 1
  have hKw_pos : 0 < K_w := by positivity
  let Fw : ℝ → ℝ → ℝ := fun _ w ↦ (lam ^ (2 * n + 2) / 2) * (max (-K_w) (min K_w w)) ^ 2
  have hFw_lip : ∀ t ∈ Ioo (0 : ℝ) L, ∀ w₁ w₂,
      w₂ ≤ w₁ → Fw t w₁ - Fw t w₂ ≤ (lam ^ (2 * n + 2) * K_w) * (w₁ - w₂) := by
    intro _ _ w₁ w₂ hw
    set c₁ := max (-K_w) (min K_w w₁)
    set c₂ := max (-K_w) (min K_w w₂)
    have hc₁ : |c₁| ≤ K_w := abs_clamp_le hKw_pos.le w₁
    have hc₂ : |c₂| ≤ K_w := abs_clamp_le hKw_pos.le w₂
    have hsum : |c₁ + c₂| ≤ 2 * K_w := by
      calc |c₁ + c₂| ≤ |c₁| + |c₂| := abs_add_le c₁ c₂
        _ ≤ K_w + K_w := add_le_add hc₁ hc₂
        _ = 2 * K_w := by ring
    have hbd : |Fw 0 w₁ - Fw 0 w₂| ≤ (lam ^ (2 * n + 2) * K_w) * |w₁ - w₂| := by
      rw [show Fw 0 w₁ - Fw 0 w₂ = (lam ^ (2 * n + 2) / 2) * (c₁ + c₂) * (c₁ - c₂) by
        dsimp only [Fw]; ring, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hpow zero_le_two)]
      calc (lam ^ (2 * n + 2) / 2) * |c₁ + c₂| * |c₁ - c₂|
          ≤ (lam ^ (2 * n + 2) / 2) * (2 * K_w) * |w₁ - w₂| :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum (div_nonneg hpow zero_le_two))
              (abs_clamp_sub_le K_w w₁ w₂) (abs_nonneg _) (by positivity)
        _ = (lam ^ (2 * n + 2) * K_w) * |w₁ - w₂| := by ring
    refine (le_abs_self _).trans ?_
    simpa only [Fw, abs_of_nonneg (sub_nonneg.mpr hw)] using hbd
  have hup_cmp := ODE.ode_comparison_le_of_le (a := 0) (b := L) (K := lam ^ (2 * n + 2) * K_w)
    (F := Fw) (by positivity) hw_cont hbarUp_cont hw_deriv
    (fun t ht ↦ hasDerivAt_orderHigherBarUp n lam hx₀_neg ht.1.le) hFw_lip
    (fun t ht ↦ by
      have ht_icc := Ioo_subset_Icc_self ht
      have hv_abs : |v t| ≤ 2 * M :=
        abs_le.mpr ⟨by linarith [(hv_bd t ht_icc).1], by linarith [(hv_bd t ht_icc).2]⟩
      have hw_abs : |orderHigherW n lam v t| ≤ K_w := by
        rw [orderHigherW_apply, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-J t) * |v t| ≤ Real.exp (8 * π / lam ^ 2) * (2 * M) :=
              mul_le_mul (Real.exp_le_exp.mpr (hnegJ_le t ht_icc)) hv_abs
                (abs_nonneg _) (Real.exp_pos _).le
          _ ≤ K_w := by dsimp only [K_w]; linarith
      have hcl : max (-K_w) (min K_w (orderHigherW n lam v t)) = orderHigherW n lam v t := by
        have hle := abs_le.mp hw_abs; rw [min_eq_right hle.2, max_eq_right hle.1]
      dsimp only [Fw]; rw [hcl]
      have hexpJ : Real.exp (J t) ≤ 1 := Real.exp_le_one_iff.mpr (hJ_le t ht_icc)
      have hc_neg : Real.exp (-J t) *
          (scaledErrorAntideriv n lam (lam ^ 2 * t) + y₀ -
            (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(hc_bd t).2])
      have hpow2 : 0 ≤ lam ^ (2 * n + 2) / 2 := div_nonneg hpow zero_le_two
      have hprod_nn : 0 ≤ (lam ^ (2 * n + 2) / 2) * orderHigherW n lam v t ^ 2 :=
        mul_nonneg hpow2 (sq_nonneg _)
      have hterm1 : (lam ^ (2 * n + 2) / 2) * Real.exp (J t) * orderHigherW n lam v t ^ 2 ≤
          (lam ^ (2 * n + 2) / 2) * orderHigherW n lam v t ^ 2 := by
        calc (lam ^ (2 * n + 2) / 2) * Real.exp (J t) * orderHigherW n lam v t ^ 2
            = ((lam ^ (2 * n + 2) / 2) * orderHigherW n lam v t ^ 2) * Real.exp (J t) := by ring
          _ ≤ ((lam ^ (2 * n + 2) / 2) * orderHigherW n lam v t ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hexpJ hprod_nn
          _ = (lam ^ (2 * n + 2) / 2) * orderHigherW n lam v t ^ 2 := mul_one _
      linarith)
    (fun t ht ↦ by
      have hden_ge : 2 ≤ 2 - lam ^ (2 * n + 2) * x₀ * t := by
        have hle : lam ^ (2 * n + 2) * x₀ * t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpow hx₀_neg.le) ht.1.le
        linarith
      have hbar_abs : |orderHigherBarUp n lam x₀ t| ≤ K_w := by
        rw [orderHigherBarUp_apply, abs_div,
          abs_of_pos (orderHigherBarUp_denom_pos n lam hx₀_neg ht.1.le)]
        have h1 : |2 * x₀| / (2 - lam ^ (2 * n + 2) * x₀ * t) ≤ |2 * x₀| / 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_two hden_ge
        have h3 : (1 : ℝ) ≤ Real.exp (8 * π / lam ^ 2) :=
          Real.one_le_exp (div_nonneg (by positivity) (sq_nonneg lam))
        calc |2 * x₀| / (2 - lam ^ (2 * n + 2) * x₀ * t) ≤ |2 * x₀| / 2 := h1
          _ = |x₀| := by rw [abs_mul, abs_two]; ring
          _ ≤ 2 * M := hx₀_M.le
          _ ≤ Real.exp (8 * π / lam ^ 2) * (2 * M) := by nlinarith
          _ ≤ K_w := by dsimp only [K_w]; linarith
      have hcl : max (-K_w) (min K_w (orderHigherBarUp n lam x₀ t)) =
          orderHigherBarUp n lam x₀ t := by
        have hle := abs_le.mp hbar_abs; rw [min_eq_right hle.2, max_eq_right hle.1]
      dsimp only [Fw]; rw [hcl])
    (by rw [orderHigherW_zero, orderHigherBarUp_zero]; dsimp only [v]; rw [errorSolFlow_zero_arg])
  exact ⟨hlow_cmp y hy, hup_cmp y hy⟩

end Lemma62Section

/-! ### Periodic shooting function `orderHigherPhi` and `th_6_1` -/

section Theorem61Section

/-- Shooting defect function `\Phi_{n+1}(\lambda, y₀)` in `\eqref{6.6}`:
`orderHigherPhi n lam x₀ R y₀ = 0` characterizes `v(2π / λ²) = x₀` when `|v(2π / λ²)| ≤ R`. -/
def orderHigherPhi (n : ℕ) (lam x₀ R y₀ : ℝ) : ℝ :=
  -deriv (errorSolFlow n lam x₀ y₀ R) (2 * π / lam ^ 2) +
    (lam ^ (2 * n + 2) / 2) * errorSolFlow n lam x₀ y₀ R (2 * π / lam ^ 2) ^ 2 +
    y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2

theorem orderHigherPhi_def (n : ℕ) (lam x₀ R : ℝ) :
    orderHigherPhi n lam x₀ R = fun y₀ ↦
      -deriv (errorSolFlow n lam x₀ y₀ R) (2 * π / lam ^ 2) +
        (lam ^ (2 * n + 2) / 2) * errorSolFlow n lam x₀ y₀ R (2 * π / lam ^ 2) ^ 2 +
        y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 := by
  ext y₀; rw [orderHigherPhi]

theorem orderHigherPhi_apply (n : ℕ) (lam x₀ R y₀ : ℝ) :
    orderHigherPhi n lam x₀ R y₀ =
      -deriv (errorSolFlow n lam x₀ y₀ R) (2 * π / lam ^ 2) +
        (lam ^ (2 * n + 2) / 2) * errorSolFlow n lam x₀ y₀ R (2 * π / lam ^ 2) ^ 2 +
        y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 := by
  rw [orderHigherPhi]

private lemma orderHigherPhi_eq_of_mem {n : ℕ} (d : HigherOrderData n) {x₀ lam y₀ : ℝ}
    (hx₀ : x₀ < -d.X) (hlam0 : lam ≠ 0) (hlam : |lam| < d.lam') (hy₀ : |y₀| < 1) :
    let M : ℝ := d.B_F + 2 + x₀ ^ 2 - 4 * x₀
    let R : ℝ := 2 * M + 1
    orderHigherPhi n lam x₀ R y₀ =
      -approxSum n (lam ^ 2) 0 * (errorSolFlow n lam x₀ y₀ R (2 * π / lam ^ 2) - x₀) := by
  intro M R
  obtain ⟨_, hv_all⟩ := lemma_6_2_core d hx₀
  obtain ⟨_, _, _, hv_ode, _, _⟩ := hv_all hlam0 hlam hy₀
  have hL : 0 ≤ 2 * π / lam ^ 2 := div_nonneg Real.two_pi_pos.le (sq_pos_of_ne_zero hlam0).le
  have hvL : deriv (errorSolFlow n lam x₀ y₀ R) (2 * π / lam ^ 2) =
      errorFirstOrderRHS n lam x₀ y₀ (2 * π / lam ^ 2)
        (errorSolFlow n lam x₀ y₀ R (2 * π / lam ^ 2)) :=
    (hv_ode (2 * π / lam ^ 2) ⟨hL, le_rfl⟩).deriv
  rw [orderHigherPhi_apply]
  exact periodic_boundary_defect hlam0 hvL

private lemma hasDerivAt_orderHigherPhi {n : ℕ} (d : HigherOrderData n) {x₀ lam y₀ : ℝ}
    (hx₀ : x₀ < -d.X) (hlam0 : lam ≠ 0) (hlam : |lam| < d.lam') (hy₀ : |y₀| < 1) :
    let M : ℝ := d.B_F + 2 + x₀ ^ 2 - 4 * x₀
    let R : ℝ := 2 * M + 1
    HasDerivAt (orderHigherPhi n lam x₀ R)
      (-approxSum n (lam ^ 2) 0 *
        deriv (fun z ↦ errorSolFlow n lam x₀ z R (2 * π / lam ^ 2)) y₀) y₀ := by
  intro M R
  set L : ℝ := 2 * π / lam ^ 2
  have hv_d : HasDerivAt (fun z ↦ errorSolFlow n lam x₀ z R L)
      (deriv (fun z ↦ errorSolFlow n lam x₀ z R L) y₀) y₀ :=
    ((contDiff_errorSolFlow_param n lam x₀ R L).differentiable (by simp) y₀).hasDerivAt
  have hlin : HasDerivAt (fun z ↦ -approxSum n (lam ^ 2) 0 * (errorSolFlow n lam x₀ z R L - x₀))
      (-approxSum n (lam ^ 2) 0 * deriv (fun z ↦ errorSolFlow n lam x₀ z R L) y₀) y₀ := by
    simpa [mul_one] using (hv_d.sub_const x₀).const_mul (-approxSum n (lam ^ 2) 0)
  have hev : orderHigherPhi n lam x₀ R =ᶠ[𝓝 y₀]
      fun z ↦ -approxSum n (lam ^ 2) 0 * (errorSolFlow n lam x₀ z R L - x₀) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hy₀).1 (abs_lt.mp hy₀).2] with z hz
    exact orderHigherPhi_eq_of_mem d hx₀ hlam0 hlam (abs_lt.mpr hz)
  exact hlin.congr_of_eventuallyEq hev

private lemma exp_neg_three_two_pi_div_sq_le {lam : ℝ} (hlam0 : lam ≠ 0) :
    Real.exp (-3 * (2 * π / lam ^ 2)) ≤ lam ^ 2 := by
  set L : ℝ := 2 * π / lam ^ 2
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam0
  have hL : 0 < L := div_pos Real.two_pi_pos hlam2
  have h3L : 3 * L ≤ Real.exp (3 * L) := by linarith [Real.add_one_le_exp (3 * L)]
  have hpi : (1 : ℝ) ≤ 6 * π := by nlinarith [Real.two_le_pi]
  rw [show -3 * L = -(3 * L) by ring, Real.exp_neg]
  calc (Real.exp (3 * L))⁻¹ ≤ (3 * L)⁻¹ := inv_anti₀ (by linarith) h3L
    _ = lam ^ 2 / (6 * π) := by dsimp only [L]; field_simp [hlam0]; ring
    _ ≤ lam ^ 2 := div_le_self (sq_nonneg lam) hpi

private lemma three_add_approxSum_le {n : ℕ} (d : HigherOrderData n) {lam L y : ℝ}
    (hlam1 : |lam| ≤ 1) (hlamL : lam ^ 2 * L = 2 * π) :
    |3 + approxSum n (lam ^ 2) (lam ^ 2 * y)| ≤
      d.C_U * lam ^ 2 + (lam ^ 2) ^ 2 * (L - y) ^ 2 / 2 := by
  have heq : 3 + approxSum n (lam ^ 2) (lam ^ 2 * y) =
      (approxSum n (lam ^ 2) (lam ^ 2 * y) - approxBase (lam ^ 2 * y)) +
        (1 - Real.cos (lam ^ 2 * y)) := by
    rw [approxBase_apply]; ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add (d.hCU_bd hlam1) (one_sub_cos_dist_two_pi_le hlamL))

private lemma shooting_damping_combine {n : ℕ} (d : HigherOrderData n) {lam c r K : ℝ}
    (hlam0 : lam ≠ 0) (hlam : |lam| < d.lam') (hc : |c| ≤ 1) (hr : |r| ≤ K * lam ^ 2) :
    let L : ℝ := 2 * π / lam ^ 2
    |-approxSum n (lam ^ 2) 0 * ((c / 3) * (1 - Real.exp (-3 * L)) + r) - c| ≤
      (1 + d.C_U + 4 * K) * lam ^ 2 := by
  intro L
  have hlam1 : |lam| ≤ 1 := (hlam.le.trans d.hlam'_le).trans (by norm_num)
  let δ : ℝ := approxSum n (lam ^ 2) 0 - approxBase 0
  have hδ_bd : |δ| ≤ d.C_U * lam ^ 2 := d.hCU_bd hlam1
  have hU0_eq : -approxSum n (lam ^ 2) 0 = 3 - δ := by
    dsimp only [δ]; rw [approxBase_apply, Real.cos_zero]; ring
  have hU0_abs : |-approxSum n (lam ^ 2) 0| ≤ 4 := by
    have hU := d.hU_bd hlam 0
    rw [abs_neg]; exact abs_le.mpr ⟨hU.1.le, by linarith [hU.2]⟩
  have hL : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam0)
  have h1m_exp : 0 ≤ 1 - Real.exp (-3 * L) ∧ 1 - Real.exp (-3 * L) ≤ 1 := by
    have hp := Real.exp_pos (-3 * L)
    have hle : Real.exp (-3 * L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  have heq : -approxSum n (lam ^ 2) 0 * ((c / 3) * (1 - Real.exp (-3 * L)) + r) - c =
      -c * Real.exp (-3 * L) - (δ * c / 3) * (1 - Real.exp (-3 * L)) +
        (-approxSum n (lam ^ 2) 0) * r := by
    rw [hU0_eq]; ring
  have h1 : |-c * Real.exp (-3 * L)| ≤ lam ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (Real.exp_pos _).le]
    calc |c| * Real.exp (-3 * L) ≤ 1 * lam ^ 2 :=
          mul_le_mul hc (exp_neg_three_two_pi_div_sq_le hlam0) (Real.exp_pos _).le zero_le_one
      _ = lam ^ 2 := one_mul _
  have h2 : |(δ * c / 3) * (1 - Real.exp (-3 * L))| ≤ d.C_U * lam ^ 2 := by
    rw [abs_mul, abs_of_nonneg h1m_exp.1]
    have hdiv : |δ * c / 3| ≤ d.C_U * lam ^ 2 := by
      rw [abs_div, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
      have hCU := d.hCU_pos
      calc |δ| * |c| / 3 ≤ (d.C_U * lam ^ 2) * 1 / 3 := by gcongr
        _ ≤ d.C_U * lam ^ 2 := by nlinarith [sq_nonneg lam]
    calc |δ * c / 3| * (1 - Real.exp (-3 * L)) ≤ (d.C_U * lam ^ 2) * 1 :=
          mul_le_mul hdiv h1m_exp.2 h1m_exp.1 (by have hCU := d.hCU_pos; positivity)
      _ = d.C_U * lam ^ 2 := mul_one _
  have h3 : |-approxSum n (lam ^ 2) 0 * r| ≤ 4 * K * lam ^ 2 := by
    rw [abs_mul]
    calc |-approxSum n (lam ^ 2) 0| * |r| ≤ 4 * (K * lam ^ 2) :=
          mul_le_mul hU0_abs hr (abs_nonneg _) (by norm_num)
      _ = 4 * K * lam ^ 2 := by ring
  rw [heq]
  have ht1 := abs_add_le (-c * Real.exp (-3 * L) - (δ * c / 3) * (1 - Real.exp (-3 * L)))
    ((-approxSum n (lam ^ 2) 0) * r)
  have ht2 := abs_sub (-c * Real.exp (-3 * L)) ((δ * c / 3) * (1 - Real.exp (-3 * L)))
  linarith

private lemma orderHigherPhi_sub_id_bound {n : ℕ} (d : HigherOrderData n) {x₀ : ℝ}
    (hx₀ : x₀ < -d.X) :
    let M : ℝ := d.B_F + 2 + x₀ ^ 2 - 4 * x₀
    let R : ℝ := 2 * M + 1
    let C₂ : ℝ := 1 + d.C_U +
      4 * ((2 * M ^ 2 + 2 * M * d.C_U + x₀ ^ 2 / 2 + d.C_U * |x₀|) / 3 +
        d.B_F' / 9 + 2 * M / 27)
    0 < C₂ ∧ ∀ {lam y₀ : ℝ}, lam ≠ 0 → |lam| < d.lam' → |y₀| < 1 →
      |orderHigherPhi n lam x₀ R y₀ - y₀| ≤ C₂ * lam ^ 2 := by
  intro M R C₂
  have hx₀_lt4 : x₀ < -4 := by rw [d.hX_eq] at hx₀; linarith [d.hBF_pos]
  have hM_pos : 0 < M := by nlinarith [d.hBF_pos]
  have hC₂_pos : 0 < C₂ := by have hCU := d.hCU_pos; have hBF' := d.hBF'_pos; positivity
  refine ⟨hC₂_pos, fun {lam y₀} hlam0 hlam hy₀ ↦ ?_⟩
  set L : ℝ := 2 * π / lam ^ 2
  have hL : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam0)
  have hlam1 : |lam| ≤ 1 := (hlam.le.trans d.hlam'_le).trans (by norm_num)
  have hlam2_le : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam1]
  have hlamL : lam ^ 2 * L = 2 * π := mul_div_cancel₀ (2 * π) (pow_ne_zero 2 hlam0)
  obtain ⟨_, hv_all⟩ := lemma_6_2_core d hx₀
  obtain ⟨_, _, _, hv_ode, hv_bd, _⟩ := hv_all hlam0 hlam hy₀
  let v : ℝ → ℝ := errorSolFlow n lam x₀ y₀ R
  let vtilde : ℝ → ℝ := fun y ↦ x₀ + (y₀ / 3) * (1 - Real.exp (-3 * y))
  let r : ℝ → ℝ := fun y ↦ v y - vtilde y
  let q : ℝ → ℝ := fun y ↦
    (lam ^ (2 * n + 2) / 2) * v y ^ 2 + (3 + approxSum n (lam ^ 2) (lam ^ 2 * y)) * v y +
      scaledErrorAntideriv n lam (lam ^ 2 * y) -
      (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - (3 + approxSum n (lam ^ 2) 0) * x₀
  have hr_cont : ContinuousOn r (Icc 0 L) :=
    (continuous_errorSolFlow n lam x₀ y₀ R).continuousOn.sub (by fun_prop)
  have hq_cont : ContinuousOn q (Icc 0 L) := by
    have hcv := continuous_errorSolFlow n lam x₀ y₀ R
    have hcU := (contDiff_approxSum n (lam ^ 2)).continuous
    have hcF := (contDiff_scaledErrorAntideriv n lam).continuous
    exact (((((continuous_const.mul (hcv.pow 2)).add
      ((continuous_const.add (hcU.comp (continuous_const.mul continuous_id))).mul hcv)).add
      (hcF.comp (continuous_const.mul continuous_id))).sub continuous_const).sub
      continuous_const).continuousOn
  have hvtilde_deriv : ∀ y : ℝ, HasDerivAt vtilde (y₀ * Real.exp (-3 * y)) y := fun y ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -3 * s) (-3) y := by
      simpa using (hasDerivAt_id y).const_mul (-3)
    exact ((hasDerivAt_const y x₀).add
      (((hasDerivAt_const y (1 : ℝ)).sub hlin.exp).const_mul (y₀ / 3))).congr_deriv (by ring)
  have hr_deriv : ∀ y ∈ Ioo (0 : ℝ) L, HasDerivAt r (-3 * r y + q y) y := fun y hy ↦ by
    refine ((hv_ode y (Ioo_subset_Icc_self hy)).sub (hvtilde_deriv y)).congr_deriv ?_
    dsimp only [r, q, vtilde]; rw [errorFirstOrderRHS_apply]; ring
  let A₀ : ℝ := (2 * M ^ 2 + 2 * M * d.C_U + x₀ ^ 2 / 2 + d.C_U * |x₀|) * lam ^ 2
  let A₁ : ℝ := d.B_F' * lam ^ 2
  let A₂ : ℝ := M * lam ^ 4
  have hA₀ : 0 ≤ A₀ := by have hCU := d.hCU_pos; positivity
  have hA₁ : 0 ≤ A₁ := by have hBF' := d.hBF'_pos; positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hpow_le := pow_two_n_add_two_le_sq n hlam1
  have hpow_nn := pow_two_n_add_two_nonneg n lam
  have hq_bd : ∀ y ∈ Icc (0 : ℝ) L, |q y| ≤ A₀ + A₁ * (L - y) + A₂ * (L - y) ^ 2 := fun y hy ↦ by
    have hv_abs : |v y| ≤ 2 * M :=
      abs_le.mpr ⟨by linarith [(hv_bd y hy).1], by linarith [(hv_bd y hy).2]⟩
    have h3U_y := three_add_approxSum_le d hlam1 hlamL (y := y)
    have h3U_0 : |3 + approxSum n (lam ^ 2) 0| ≤ d.C_U * lam ^ 2 := by
      rw [show 3 + approxSum n (lam ^ 2) 0 = approxSum n (lam ^ 2) 0 - approxBase 0 by
        rw [approxBase_apply, Real.cos_zero]; ring]
      exact d.hCU_bd hlam1
    have hx_mem : lam ^ 2 * y ∈ Icc (0 : ℝ) (2 * π) :=
      ⟨mul_nonneg (sq_nonneg lam) hy.1,
        by rw [← hlamL]; exact mul_le_mul_of_nonneg_left hy.2 (sq_nonneg lam)⟩
    have hF_bd : |scaledErrorAntideriv n lam (lam ^ 2 * y)| ≤ A₁ * (L - y) := by
      calc |scaledErrorAntideriv n lam (lam ^ 2 * y)|
          ≤ d.B_F' * (2 * π - lam ^ 2 * y) := d.hBF'_bd hlam1 hx_mem
        _ = A₁ * (L - y) := by dsimp only [A₁]; rw [← hlamL]; ring
    have ht1 : |(lam ^ (2 * n + 2) / 2) * v y ^ 2| ≤ 2 * M ^ 2 * lam ^ 2 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hpow_nn zero_le_two), abs_pow]
      calc (lam ^ (2 * n + 2) / 2) * |v y| ^ 2 ≤ (lam ^ 2 / 2) * (2 * M) ^ 2 := by gcongr
        _ = 2 * M ^ 2 * lam ^ 2 := by ring
    have ht2 : |(3 + approxSum n (lam ^ 2) (lam ^ 2 * y)) * v y| ≤
        2 * M * d.C_U * lam ^ 2 + M * lam ^ 4 * (L - y) ^ 2 := by
      rw [abs_mul]
      calc |3 + approxSum n (lam ^ 2) (lam ^ 2 * y)| * |v y|
          ≤ (d.C_U * lam ^ 2 + (lam ^ 2) ^ 2 * (L - y) ^ 2 / 2) * (2 * M) :=
            mul_le_mul h3U_y hv_abs (abs_nonneg _) (by have hCU := d.hCU_pos; positivity)
        _ = 2 * M * d.C_U * lam ^ 2 + M * lam ^ 4 * (L - y) ^ 2 := by ring
    have ht4 : |(lam ^ (2 * n + 2) / 2) * x₀ ^ 2| ≤ (x₀ ^ 2 / 2) * lam ^ 2 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hpow_nn zero_le_two), abs_of_nonneg (sq_nonneg x₀)]
      nlinarith [sq_nonneg x₀]
    have ht5 : |(3 + approxSum n (lam ^ 2) 0) * x₀| ≤ d.C_U * |x₀| * lam ^ 2 := by
      rw [abs_mul]
      calc |3 + approxSum n (lam ^ 2) 0| * |x₀| ≤ (d.C_U * lam ^ 2) * |x₀| :=
            mul_le_mul_of_nonneg_right h3U_0 (abs_nonneg _)
        _ = d.C_U * |x₀| * lam ^ 2 := by ring
    dsimp only [q]
    have hs1 := abs_sub ((lam ^ (2 * n + 2) / 2) * v y ^ 2 +
        (3 + approxSum n (lam ^ 2) (lam ^ 2 * y)) * v y +
        scaledErrorAntideriv n lam (lam ^ 2 * y) - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2)
      ((3 + approxSum n (lam ^ 2) 0) * x₀)
    have hs2 := abs_sub ((lam ^ (2 * n + 2) / 2) * v y ^ 2 +
        (3 + approxSum n (lam ^ 2) (lam ^ 2 * y)) * v y +
        scaledErrorAntideriv n lam (lam ^ 2 * y)) ((lam ^ (2 * n + 2) / 2) * x₀ ^ 2)
    have hs3 := abs_add_le ((lam ^ (2 * n + 2) / 2) * v y ^ 2 +
        (3 + approxSum n (lam ^ 2) (lam ^ 2 * y)) * v y)
      (scaledErrorAntideriv n lam (lam ^ 2 * y))
    have hs4 := abs_add_le ((lam ^ (2 * n + 2) / 2) * v y ^ 2)
      ((3 + approxSum n (lam ^ 2) (lam ^ 2 * y)) * v y)
    have hA_eq : A₀ + A₁ * (L - y) + A₂ * (L - y) ^ 2 =
        2 * M ^ 2 * lam ^ 2 + (2 * M * d.C_U * lam ^ 2 + M * lam ^ 4 * (L - y) ^ 2) +
          A₁ * (L - y) + (x₀ ^ 2 / 2) * lam ^ 2 + d.C_U * |x₀| * lam ^ 2 := by
      dsimp only [A₀, A₂]; ring
    linarith
  have hrL := ode_damping_three_bound hL.le hA₀ hA₁ hA₂ hr_cont hq_cont
    (by simp [r, v, vtilde, errorSolFlow_zero_arg]) hr_deriv hq_bd
  have hlam4 : lam ^ 4 ≤ lam ^ 2 := by nlinarith [sq_nonneg lam]
  set K_r : ℝ := (2 * M ^ 2 + 2 * M * d.C_U + x₀ ^ 2 / 2 + d.C_U * |x₀|) / 3 +
    d.B_F' / 9 + 2 * M / 27
  have hrL_bd : |r L| ≤ K_r * lam ^ 2 := by
    have hA2_le : 2 * A₂ / 27 ≤ (2 * M / 27) * lam ^ 2 := by dsimp only [A₂]; nlinarith
    have hsum_eq : A₀ / 3 + A₁ / 9 =
        ((2 * M ^ 2 + 2 * M * d.C_U + x₀ ^ 2 / 2 + d.C_U * |x₀|) / 3 +
          d.B_F' / 9) * lam ^ 2 := by
      dsimp only [A₀, A₁]; ring
    dsimp only [K_r]; linarith
  have hcomb := shooting_damping_combine d hlam0 hlam hy₀.le hrL_bd
  have hPhi_eq : orderHigherPhi n lam x₀ R y₀ =
      -approxSum n (lam ^ 2) 0 * ((y₀ / 3) * (1 - Real.exp (-3 * L)) + r L) := by
    rw [orderHigherPhi_eq_of_mem d hx₀ hlam0 hlam hy₀]
    congr 1; dsimp only [r, vtilde]; ring
  rw [hPhi_eq]
  exact hcomb

/-- Variational equation upper and lower barrier bounds (`\eqref{6.11}`–`\eqref{6.13}`):
`(1 / (2M + 4)) (1 - exp (-(2M + 4) y)) ≤ errorSolFlowDeriv ≤ 2 (1 - exp (-y / 2))`
on `[0, 2π / λ²]`. -/
theorem orderHigherVar_barriers (n : ℕ) :
    ∃ X > 0, ∃ lam' > 0, ∀ {x₀ : ℝ}, x₀ < -X → ∃ M > 0, ∀ {lam y₀ : ℝ},
      lam ≠ 0 → |lam| < lam' → |y₀| < 1 →
        let z : ℝ → ℝ := errorSolFlowDeriv n lam x₀ y₀ (2 * M + 1)
        ∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2),
          (1 / (2 * M + 4)) * (1 - Real.exp (-(2 * M + 4) * y)) ≤ z y ∧
            z y ≤ 2 * (1 - Real.exp (-y / 2)) := by
  let d := mkHigherOrderData n
  have hX_pos : 0 < d.X := by rw [d.hX_eq]; linarith [d.hBF_pos]
  refine ⟨d.X, hX_pos, d.lam', d.hlam'_pos, fun {x₀} hx₀ ↦ ?_⟩
  let M : ℝ := d.B_F + 2 + x₀ ^ 2 - 4 * x₀
  have hx₀_lt4 : x₀ < -4 := by rw [d.hX_eq] at hx₀; linarith [d.hBF_pos]
  have hM_pos : 0 < M := by nlinarith [d.hBF_pos]
  refine ⟨M, hM_pos, fun {lam y₀} hlam0 hlam hy₀ y hy ↦ ?_⟩
  let z : ℝ → ℝ := errorSolFlowDeriv n lam x₀ y₀ (2 * M + 1)
  set R : ℝ := 2 * M + 1
  set L : ℝ := 2 * π / lam ^ 2
  have hL : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam0)
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hpow_nn := pow_two_n_add_two_nonneg n lam
  obtain ⟨_, hv_all⟩ := lemma_6_2_core d hx₀
  obtain ⟨_, _, _, _, hv_bd, _⟩ := hv_all hlam0 hlam hy₀
  have hv_abs : ∀ s ∈ Icc (0 : ℝ) L, |errorSolFlow n lam x₀ y₀ R s| ≤ R := fun s hs ↦
    abs_le.mpr ⟨by linarith [(hv_bd s hs).1], by linarith [(hv_bd s hs).2]⟩
  obtain ⟨hz0, hz_cont, hz_ode⟩ := hasDerivAt_errorSolFlowDeriv hR_pos hL.le hv_abs
  let a : ℝ → ℝ := fun t ↦
    lam ^ (2 * n + 2) * errorSolFlow n lam x₀ y₀ R t + approxSum n (lam ^ 2) (lam ^ 2 * t)
  have ha_bd : ∀ t ∈ Icc (0 : ℝ) L, -(2 * M + 4) ≤ a t ∧ a t ≤ -1 / 2 := fun t ht ↦ by
    have hU := d.hU_bd hlam (lam ^ 2 * t)
    have hv := hv_bd t ht
    dsimp only [a]; constructor
    · have : -2 * M ≤ lam ^ (2 * n + 2) * errorSolFlow n lam x₀ y₀ R t := by
        have hlam1 : |lam| ≤ 1 := (hlam.le.trans d.hlam'_le).trans (by norm_num)
        have hpow_le := pow_two_n_add_two_le_one n hlam1
        nlinarith [hv.1, hv.2]
      linarith [hU.1]
    · have : lam ^ (2 * n + 2) * errorSolFlow n lam x₀ y₀ R t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpow_nn hv.2.le
      linarith [hU.2]
  let Fz : ℝ → ℝ → ℝ := fun t w ↦ a t * w + 1
  have hFz_lip : ∀ t ∈ Ioo (0 : ℝ) L, ∀ w₁ w₂, w₂ ≤ w₁ → Fz t w₁ - Fz t w₂ ≤ 0 * (w₁ - w₂) := by
    intro t ht w₁ w₂ hw
    have ha_neg : a t ≤ 0 := (ha_bd t (Ioo_subset_Icc_self ht)).2.trans (by norm_num)
    rw [show Fz t w₁ - Fz t w₂ = a t * (w₁ - w₂) by dsimp only [Fz]; ring, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg ha_neg (sub_nonneg.mpr hw)
  let zLow : ℝ → ℝ := fun s ↦ (1 / (2 * M + 4)) * (1 - Real.exp (-(2 * M + 4) * s))
  let zUp : ℝ → ℝ := fun s ↦ 2 * (1 - Real.exp (-s / 2))
  have hzLow_d : ∀ s : ℝ, HasDerivAt zLow (-(2 * M + 4) * zLow s + 1) s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(2 * M + 4) * t) (-(2 * M + 4)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(2 * M + 4))
    refine (((hasDerivAt_const s (1 : ℝ)).sub hlin.exp).const_mul
      (1 / (2 * M + 4))).congr_deriv ?_
    dsimp only [zLow]; have hnz : (2 * M + 4 : ℝ) ≠ 0 := by linarith
    field_simp [hnz]; ring
  have hzUp_d : ∀ s : ℝ, HasDerivAt zUp (-(1 / 2 : ℝ) * zUp s + 1) s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-(1 / 2 : ℝ)) s :=
      ((hasDerivAt_id s).neg.div_const (2 : ℝ)).congr_deriv (by ring)
    refine (((hasDerivAt_const s (1 : ℝ)).sub hlin.exp).const_mul 2).congr_deriv ?_
    dsimp only [zUp]; ring
  have hlow := ODE.ode_comparison_le_of_le (a := 0) (b := L) (K := 0) (F := Fz) le_rfl
    (by dsimp only [zLow]; fun_prop) hz_cont (fun t _ ↦ hzLow_d t) hz_ode hFz_lip
    (fun t ht ↦ by
      have hnn : 0 ≤ zLow t :=
        mul_nonneg (by positivity)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])))
      dsimp only [Fz]; nlinarith [(ha_bd t (Ioo_subset_Icc_self ht)).1])
    (fun _ _ ↦ le_rfl) (by simp [zLow, hz0])
  have hup := ODE.ode_comparison_le_of_le (a := 0) (b := L) (K := 0) (F := Fz) le_rfl
    hz_cont (by dsimp only [zUp]; fun_prop) hz_ode (fun t _ ↦ hzUp_d t) hFz_lip
    (fun _ _ ↦ le_rfl)
    (fun t ht ↦ by
      have hnn : 0 ≤ zUp t :=
        mul_nonneg zero_le_two (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.1])))
      dsimp only [Fz]; nlinarith [(ha_bd t (Ioo_subset_Icc_self ht)).2])
    (by simp [zUp, hz0])
  exact ⟨hlow y hy, hup y hy⟩

private lemma slope_errorSolFlow_sub_ztilde_bound {n : ℕ} (d : HigherOrderData n) {x₀ lam : ℝ}
    (hx₀ : x₀ < -d.X) (hlam0 : lam ≠ 0) (hlam : |lam| < d.lam') :
    let M : ℝ := d.B_F + 2 + x₀ ^ 2 - 4 * x₀
    let R : ℝ := 2 * M + 1
    let L : ℝ := 2 * π / lam ^ 2
    ∀ {z₁ z₂ : ℝ}, z₂ ∈ Ioo (-1 : ℝ) 1 → z₁ ∈ Ioo (-1 : ℝ) 1 → z₂ < z₁ →
      |slope (fun z ↦ errorSolFlow n lam x₀ z R L) z₂ z₁ -
          (1 / 3 : ℝ) * (1 - Real.exp (-3 * L))| ≤
        ((4 * M + 2 * d.C_U) / 3 + 2 / 27) * lam ^ 2 := by
  intro M R L z₁ z₂ hz₂ hz₁ hlt
  have hL : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam0)
  have hx₀_lt4 : x₀ < -4 := by rw [d.hX_eq] at hx₀; linarith [d.hBF_pos]
  have hM_pos : 0 < M := by nlinarith [d.hBF_pos]
  have hlam1 : |lam| ≤ 1 := (hlam.le.trans d.hlam'_le).trans (by norm_num)
  have hlam2_le : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam1]
  have hlamL : lam ^ 2 * L = 2 * π := mul_div_cancel₀ (2 * π) (pow_ne_zero 2 hlam0)
  have hpow_nn := pow_two_n_add_two_nonneg n lam
  have hpow_le := pow_two_n_add_two_le_sq n hlam1
  obtain ⟨_, hv_all⟩ := lemma_6_2_core d hx₀
  obtain ⟨_, _, _, hv₁_ode, hv₁_bd, _⟩ := hv_all hlam0 hlam (abs_lt.mpr hz₁)
  obtain ⟨_, _, _, hv₂_ode, hv₂_bd, _⟩ := hv_all hlam0 hlam (abs_lt.mpr hz₂)
  let v₁ : ℝ → ℝ := errorSolFlow n lam x₀ z₁ R
  let v₂ : ℝ → ℝ := errorSolFlow n lam x₀ z₂ R
  let dq : ℝ → ℝ := fun s ↦ (v₁ s - v₂ s) / (z₁ - z₂)
  have hdz : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hdq0 : dq 0 = 0 := by simp [dq, v₁, v₂, errorSolFlow_zero_arg]
  have hdq_cont : ContinuousOn dq (Icc 0 L) :=
    ((continuous_errorSolFlow n lam x₀ z₁ R).sub
      (continuous_errorSolFlow n lam x₀ z₂ R)).div_const (z₁ - z₂) |>.continuousOn
  let b : ℝ → ℝ := fun s ↦
    (lam ^ (2 * n + 2) / 2) * (v₁ s + v₂ s) + approxSum n (lam ^ 2) (lam ^ 2 * s)
  have hb_bd : ∀ s ∈ Icc (0 : ℝ) L, -(2 * M + 4) ≤ b s ∧ b s ≤ -1 / 2 := fun s hs ↦ by
    have h1 := hv₁_bd s hs
    have h2 := hv₂_bd s hs
    have hU := d.hU_bd hlam (lam ^ 2 * s)
    dsimp only [b]; constructor
    · have : -2 * M ≤ (lam ^ (2 * n + 2) / 2) * (v₁ s + v₂ s) := by
        have hpow_one := pow_two_n_add_two_le_one n hlam1
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      linarith [hU.1]
    · have : (lam ^ (2 * n + 2) / 2) * (v₁ s + v₂ s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hpow_nn zero_le_two) (by linarith [h1.2, h2.2])
      linarith [hU.2]
  have hdq_ode : ∀ s ∈ Ioo (0 : ℝ) L, HasDerivAt dq (b s * dq s + 1) s := fun s hs ↦ by
    have hsub := ((hv₁_ode s (Ioo_subset_Icc_self hs)).sub
      (hv₂_ode s (Ioo_subset_Icc_self hs))).div_const (z₁ - z₂)
    refine hsub.congr_deriv ?_
    dsimp only [dq, b, v₁, v₂, R, M]
    rw [errorFirstOrderRHS_apply, errorFirstOrderRHS_apply]
    generalize errorSolFlow n lam x₀ z₁ (2 * (d.B_F + 2 + x₀ ^ 2 - 4 * x₀) + 1) s = w₁
    generalize errorSolFlow n lam x₀ z₂ (2 * (d.B_F + 2 + x₀ ^ 2 - 4 * x₀) + 1) s = w₂
    field_simp [hdz]; ring
  let Fb : ℝ → ℝ → ℝ := fun s w ↦ b s * w + 1
  have hFb_lip : ∀ s ∈ Ioo (0 : ℝ) L, ∀ w₁ w₂, w₂ ≤ w₁ → Fb s w₁ - Fb s w₂ ≤ 0 * (w₁ - w₂) := by
    intro s hs w₁ w₂ hw
    have hb_neg : b s ≤ 0 := (hb_bd s (Ioo_subset_Icc_self hs)).2.trans (by norm_num)
    rw [show Fb s w₁ - Fb s w₂ = b s * (w₁ - w₂) by dsimp only [Fb]; ring, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hb_neg (sub_nonneg.mpr hw)
  have hdq_nn : ∀ s ∈ Icc (0 : ℝ) L, 0 ≤ dq s :=
    ODE.ode_comparison_le_of_le (a := 0) (b := L) (K := 0) (F := Fb) le_rfl
      continuousOn_const hdq_cont (fun s _ ↦ hasDerivAt_const s (0 : ℝ)) hdq_ode hFb_lip
      (fun s _ ↦ by dsimp only [Fb]; norm_num) (fun _ _ ↦ le_rfl) (by simp [hdq0])
  have hdq_le2 : ∀ s ∈ Icc (0 : ℝ) L, dq s ≤ 2 :=
    ODE.ode_comparison_le_of_le (a := 0) (b := L) (K := 0) (F := Fb) le_rfl
      hdq_cont continuousOn_const hdq_ode (fun s _ ↦ hasDerivAt_const s (2 : ℝ)) hFb_lip
      (fun _ _ ↦ le_rfl)
      (fun s hs ↦ by dsimp only [Fb]; linarith [(hb_bd s (Ioo_subset_Icc_self hs)).2])
      (by simp [hdq0])
  let ztilde : ℝ → ℝ := fun s ↦ (1 / 3 : ℝ) * (1 - Real.exp (-3 * s))
  let rd : ℝ → ℝ := fun s ↦ dq s - ztilde s
  let qd : ℝ → ℝ := fun s ↦
    ((lam ^ (2 * n + 2) / 2) * (v₁ s + v₂ s) + (3 + approxSum n (lam ^ 2) (lam ^ 2 * s))) * dq s
  have hrd_cont : ContinuousOn rd (Icc 0 L) := hdq_cont.sub (by fun_prop)
  have hqd_cont : ContinuousOn qd (Icc 0 L) := by
    have hc1 := continuous_errorSolFlow n lam x₀ z₁ R
    have hc2 := continuous_errorSolFlow n lam x₀ z₂ R
    have hcU := (contDiff_approxSum n (lam ^ 2)).continuous
    exact (((continuousOn_const.mul (hc1.add hc2).continuousOn).add
      (continuousOn_const.add
        (hcU.comp (continuous_const.mul continuous_id)).continuousOn)).mul hdq_cont)
  have hztilde_d : ∀ s : ℝ, HasDerivAt ztilde (Real.exp (-3 * s)) s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -3 * t) (-3) s := by
      simpa using (hasDerivAt_id s).const_mul (-3)
    exact ((hasDerivAt_const s (1 : ℝ)).sub hlin.exp).const_mul (1 / 3) |>.congr_deriv (by ring)
  have hrd_ode : ∀ s ∈ Ioo (0 : ℝ) L, HasDerivAt rd (-3 * rd s + qd s) s := fun s hs ↦ by
    refine ((hdq_ode s hs).sub (hztilde_d s)).congr_deriv ?_
    dsimp only [rd, qd, ztilde, b]; ring
  have hqd_bd : ∀ s ∈ Icc (0 : ℝ) L,
      |qd s| ≤ (4 * M + 2 * d.C_U) * lam ^ 2 + 0 * (L - s) + lam ^ 4 * (L - s) ^ 2 := by
    intro s hs
    have hdq_abs : |dq s| ≤ 2 := abs_le.mpr ⟨by linarith [hdq_nn s hs], hdq_le2 s hs⟩
    have hv₁_abs : |v₁ s| ≤ 2 * M :=
      abs_le.mpr ⟨by linarith [(hv₁_bd s hs).1], by linarith [(hv₁_bd s hs).2]⟩
    have hv₂_abs : |v₂ s| ≤ 2 * M :=
      abs_le.mpr ⟨by linarith [(hv₂_bd s hs).1], by linarith [(hv₂_bd s hs).2]⟩
    have h3U := three_add_approxSum_le d hlam1 hlamL (y := s)
    have hterm1 : |(lam ^ (2 * n + 2) / 2) * (v₁ s + v₂ s)| ≤ 2 * M * lam ^ 2 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hpow_nn zero_le_two)]
      calc (lam ^ (2 * n + 2) / 2) * |v₁ s + v₂ s|
          ≤ (lam ^ 2 / 2) * (2 * M + 2 * M) :=
            mul_le_mul (div_le_div_of_nonneg_right hpow_le zero_le_two)
              ((abs_add_le _ _).trans (add_le_add hv₁_abs hv₂_abs)) (abs_nonneg _)
              (div_nonneg (sq_nonneg lam) zero_le_two)
        _ = 2 * M * lam ^ 2 := by ring
    have hsum_bd := (abs_add_le _ _).trans (add_le_add hterm1 h3U)
    dsimp only [qd]; rw [abs_mul]
    calc |(lam ^ (2 * n + 2) / 2) * (v₁ s + v₂ s) +
            (3 + approxSum n (lam ^ 2) (lam ^ 2 * s))| * |dq s|
        ≤ (2 * M * lam ^ 2 + (d.C_U * lam ^ 2 + (lam ^ 2) ^ 2 * (L - s) ^ 2 / 2)) * 2 :=
          mul_le_mul hsum_bd hdq_abs (abs_nonneg _) (by have hCU := d.hCU_pos; positivity)
      _ = (4 * M + 2 * d.C_U) * lam ^ 2 + 0 * (L - s) + lam ^ 4 * (L - s) ^ 2 := by ring
  have hA₀ : 0 ≤ (4 * M + 2 * d.C_U) * lam ^ 2 := by have hCU := d.hCU_pos; positivity
  have hrdL := ode_damping_three_bound hL.le hA₀ le_rfl (by positivity) hrd_cont hqd_cont
    (by simp [rd, ztilde, hdq0]) hrd_ode hqd_bd
  have hlam4 : lam ^ 4 ≤ lam ^ 2 := by nlinarith [sq_nonneg lam]
  have hslope_eq : slope (fun z ↦ errorSolFlow n lam x₀ z R L) z₂ z₁ = dq L := by
    rw [slope_def_field]
  rw [hslope_eq]
  have hA2 : 2 * lam ^ 4 / 27 ≤ (2 / 27 : ℝ) * lam ^ 2 := by nlinarith
  dsimp only [rd, ztilde] at hrdL
  linarith

private lemma deriv_orderHigherPhi_sub_one_bound {n : ℕ} (d : HigherOrderData n) {x₀ : ℝ}
    (hx₀ : x₀ < -d.X) :
    let M : ℝ := d.B_F + 2 + x₀ ^ 2 - 4 * x₀
    let R : ℝ := 2 * M + 1
    let C₃ : ℝ := 1 + d.C_U + 4 * ((4 * M + 2 * d.C_U) / 3 + 2 / 27)
    0 < C₃ ∧ ∀ {lam y₀ : ℝ}, lam ≠ 0 → |lam| < d.lam' → |y₀| < 1 →
      |deriv (orderHigherPhi n lam x₀ R) y₀ - 1| ≤ C₃ * lam ^ 2 := by
  intro M R C₃
  have hx₀_lt4 : x₀ < -4 := by rw [d.hX_eq] at hx₀; linarith [d.hBF_pos]
  have hM_pos : 0 < M := by nlinarith [d.hBF_pos]
  have hC₃_pos : 0 < C₃ := by have hCU := d.hCU_pos; positivity
  refine ⟨hC₃_pos, fun {lam y₀} hlam0 hlam hy₀ ↦ ?_⟩
  set L : ℝ := 2 * π / lam ^ 2
  set K_z : ℝ := (4 * M + 2 * d.C_U) / 3 + 2 / 27
  have hy₀_ioo : y₀ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hy₀
  let f : ℝ → ℝ := fun z ↦ errorSolFlow n lam x₀ z R L
  have hf_d : HasDerivAt f (deriv f y₀) y₀ :=
    ((contDiff_errorSolFlow_param n lam x₀ R L).differentiable (by simp) y₀).hasDerivAt
  have htend : Tendsto (fun z ↦ |slope f y₀ z - (1 / 3 : ℝ) * (1 - Real.exp (-3 * L))|)
      (𝓝[>] y₀) (𝓝 |deriv f y₀ - (1 / 3 : ℝ) * (1 - Real.exp (-3 * L))|) :=
    ((hf_d.tendsto_slope.mono_left (nhdsWithin_mono y₀ fun _ hz ↦ ne_of_gt hz)).sub_const _).abs
  have hderiv_bd : |deriv f y₀ - (1 / 3 : ℝ) * (1 - Real.exp (-3 * L))| ≤ K_z * lam ^ 2 := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hy₀_ioo.2] with z hz
    have hz_ioo : z ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy₀_ioo.1, hz.1], hz.2⟩
    exact slope_errorSolFlow_sub_ztilde_bound d hx₀ hlam0 hlam hy₀_ioo hz_ioo hz.1
  have hdPhi : deriv (orderHigherPhi n lam x₀ R) y₀ = -approxSum n (lam ^ 2) 0 * deriv f y₀ :=
    (hasDerivAt_orderHigherPhi d hx₀ hlam0 hlam hy₀).deriv
  have hcomb := shooting_damping_combine d hlam0 hlam (by norm_num : |(1 : ℝ)| ≤ 1) hderiv_bd
  have heq : deriv (orderHigherPhi n lam x₀ R) y₀ - 1 =
      -approxSum n (lam ^ 2) 0 *
        ((1 / 3 : ℝ) * (1 - Real.exp (-3 * L)) +
          (deriv f y₀ - (1 / 3 : ℝ) * (1 - Real.exp (-3 * L)))) - 1 := by
    rw [hdPhi]; ring
  rw [heq]
  simpa only [one_div] using hcomb

/-- Periodic shooting existence and uniqueness: for every `n : ℕ`, there exist
`x₀`, `lam₁ > 0`, `R > 0` such that for `0 < |lam| < lam₁`, `orderHigherPhi n lam x₀ R` has a
unique root `y₀ ∈ (-1, 1)`, yielding a global `2π / λ²`-periodic `C^2` solution of `\eqref{6.2}`
bounded by `R` uniformly in `lam`. -/
theorem th_6_1_unique_shooting (n : ℕ) :
    ∃ x₀ : ℝ, ∃ lam₁ > 0, ∃ R > 0, ∀ {lam : ℝ}, lam ≠ 0 → |lam| < lam₁ →
      ∃! y₀ : ℝ, y₀ ∈ Ioo (-1 : ℝ) 1 ∧ orderHigherPhi n lam x₀ R y₀ = 0 ∧
        let v := errorSolFlow n lam x₀ y₀ R
        Function.Periodic v (2 * π / lam ^ 2) ∧ ContDiff ℝ 2 v ∧
          v 0 = v (2 * π / lam ^ 2) ∧ (∀ y : ℝ, errorSecondOrderLHS n lam v y = 0) ∧
          (∀ y : ℝ, |v y| ≤ R) := by
  let d := mkHigherOrderData n
  let x₀ : ℝ := -(d.X + 1)
  have hx₀ : x₀ < -d.X := by dsimp only [x₀]; linarith
  let M : ℝ := d.B_F + 2 + x₀ ^ 2 - 4 * x₀
  let R : ℝ := 2 * M + 1
  have hx₀_lt4 : x₀ < -4 := by rw [d.hX_eq] at hx₀; linarith [d.hBF_pos]
  have hM_pos : 0 < M := by nlinarith [d.hBF_pos]
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  obtain ⟨hC₂_pos, hPhi_bd⟩ := orderHigherPhi_sub_id_bound d hx₀
  obtain ⟨hC₃_pos, hdPhi_bd⟩ := deriv_orderHigherPhi_sub_one_bound d hx₀
  set C₂ : ℝ := 1 + d.C_U +
    4 * ((2 * M ^ 2 + 2 * M * d.C_U + x₀ ^ 2 / 2 + d.C_U * |x₀|) / 3 +
      d.B_F' / 9 + 2 * M / 27)
  set C₃ : ℝ := 1 + d.C_U + 4 * ((4 * M + 2 * d.C_U) / 3 + 2 / 27)
  let lam₁ : ℝ := min d.lam' (min (1 / Real.sqrt (4 * C₂ + 1)) (1 / Real.sqrt (2 * C₃ + 1)))
  have hlam₁_pos : 0 < lam₁ :=
    lt_min d.hlam'_pos (lt_min (div_pos one_pos (Real.sqrt_pos.mpr (by linarith)))
      (div_pos one_pos (Real.sqrt_pos.mpr (by linarith))))
  refine ⟨x₀, lam₁, hlam₁_pos, R, hR_pos, fun {lam} hlam0 hlam1 ↦ ?_⟩
  have hlam' : |lam| < d.lam' := hlam1.trans_le (min_le_left _ _)
  have hC₂_lt : C₂ * lam ^ 2 < 1 / 4 := by
    have hrt : |lam| < 1 / Real.sqrt (4 * C₂ + 1) :=
      hlam1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hsq : lam ^ 2 < 1 / (4 * C₂ + 1) := by
      have habs : lam ^ 2 < (1 / Real.sqrt (4 * C₂ + 1)) ^ 2 := by
        rw [← sq_abs lam]; exact pow_lt_pow_left₀ hrt (abs_nonneg lam) two_ne_zero
      rwa [div_pow, one_pow, Real.sq_sqrt (by linarith)] at habs
    have h1 : (4 * C₂ + 1) * lam ^ 2 < 1 := (lt_div_iff₀' (by linarith)).mp hsq
    nlinarith [sq_nonneg lam]
  have hC₃_lt : C₃ * lam ^ 2 < 1 / 2 := by
    have hrt : |lam| < 1 / Real.sqrt (2 * C₃ + 1) :=
      hlam1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : lam ^ 2 < 1 / (2 * C₃ + 1) := by
      have habs : lam ^ 2 < (1 / Real.sqrt (2 * C₃ + 1)) ^ 2 := by
        rw [← sq_abs lam]; exact pow_lt_pow_left₀ hrt (abs_nonneg lam) two_ne_zero
      rwa [div_pow, one_pow, Real.sq_sqrt (by linarith)] at habs
    have h1 : (2 * C₃ + 1) * lam ^ 2 < 1 := (lt_div_iff₀' (by linarith)).mp hsq
    nlinarith [sq_nonneg lam]
  have hPhi_cont : ContinuousOn (orderHigherPhi n lam x₀ R) (Icc (-1 / 2 : ℝ) (1 / 2)) :=
    fun y hy ↦ (hasDerivAt_orderHigherPhi d hx₀ hlam0 hlam'
      (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).continuousAt.continuousWithinAt
  have hPhi_lo : orderHigherPhi n lam x₀ R (-1 / 2) < 0 := by
    have h := abs_le.mp (hPhi_bd hlam0 hlam' (by norm_num : |(-1 / 2 : ℝ)| < 1)); linarith
  have hPhi_hi : 0 < orderHigherPhi n lam x₀ R (1 / 2) := by
    have h := abs_le.mp (hPhi_bd hlam0 hlam' (by norm_num : |(1 / 2 : ℝ)| < 1)); linarith
  obtain ⟨y₀, hy₀_icc, hy₀_root⟩ := intermediate_value_Icc
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) hPhi_cont ⟨hPhi_lo.le, hPhi_hi.le⟩
  have hy₀_ioo : y₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy₀_icc.1], by linarith [hy₀_icc.2]⟩
  have hPhi_mono : StrictMonoOn (orderHigherPhi n lam x₀ R) (Ioo (-1 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-1) 1)
      (fun y hy ↦ (hasDerivAt_orderHigherPhi d hx₀ hlam0 hlam'
        (abs_lt.mpr hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ ?_)
    rw [interior_Ioo] at hy
    have h := abs_le.mp (hdPhi_bd hlam0 hlam' (abs_lt.mpr hy))
    linarith
  have hper_sol : ∀ z : ℝ, z ∈ Ioo (-1 : ℝ) 1 → orderHigherPhi n lam x₀ R z = 0 →
      let v := errorSolFlow n lam x₀ z R
      Function.Periodic v (2 * π / lam ^ 2) ∧ ContDiff ℝ 2 v ∧
        v 0 = v (2 * π / lam ^ 2) ∧ (∀ y : ℝ, errorSecondOrderLHS n lam v y = 0) ∧
        (∀ y : ℝ, |v y| ≤ R) := by
    intro z hz hz0
    obtain ⟨_, hv_all⟩ := lemma_6_2_core d hx₀
    obtain ⟨_, _, _, _, hv_bd, _⟩ := hv_all hlam0 hlam' (abs_lt.mpr hz)
    have hv_abs : ∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2), |errorSolFlow n lam x₀ z R y| ≤ R :=
      fun y hy ↦ abs_le.mpr ⟨by linarith [(hv_bd y hy).1], by linarith [(hv_bd y hy).2]⟩
    have hphi_eq := orderHigherPhi_eq_of_mem d hx₀ hlam0 hlam' (abs_lt.mpr hz)
    dsimp only at hphi_eq
    rw [hz0] at hphi_eq
    have hU0_nz : -approxSum n (lam ^ 2) 0 ≠ 0 := by linarith [(d.hU_bd hlam' 0).2]
    have hvL_eq : errorSolFlow n lam x₀ z R (2 * π / lam ^ 2) = x₀ := by
      have hsub0 : errorSolFlow n lam x₀ z R (2 * π / lam ^ 2) - x₀ = 0 :=
        (mul_eq_zero.mp hphi_eq.symm).resolve_left hU0_nz
      linarith
    obtain ⟨hper, hcd2, hbd_all, hode2⟩ :=
      errorSolFlow_periodic_of_eq hlam0 hR_pos.le hv_abs hvL_eq
    have hv0L : errorSolFlow n lam x₀ z R 0 = errorSolFlow n lam x₀ z R (2 * π / lam ^ 2) := by
      rw [errorSolFlow_zero_arg, hvL_eq]
    exact ⟨hper, hcd2, hv0L, hode2, hbd_all⟩
  refine ⟨y₀, ⟨hy₀_ioo, hy₀_root, hper_sol y₀ hy₀_ioo hy₀_root⟩, fun z ⟨hz_ioo, hz_root, _⟩ ↦ ?_⟩
  exact hPhi_mono.injOn hz_ioo hy₀_ioo (hz_root.trans hy₀_root.symm)

/-- Higher-order periodic solution theorem: for any `n : ℕ`, there exist
`lam₁ > 0` and a uniform constant `C > 0` (independent of `lam`) such that for all
`0 < |lam| < lam₁`, `\eqref{6.2}` has a global `2π / λ²`-periodic `C^2` solution `v` satisfying
`v 0 = v (2π / λ²)` and `|v y| ≤ C` for all `y`. -/
theorem th_6_1 (n : ℕ) :
    ∃ lam₁ > 0, ∃ C > 0, ∀ {lam : ℝ}, lam ≠ 0 → |lam| < lam₁ →
      ∃ v : ℝ → ℝ, ContDiff ℝ 2 v ∧ Function.Periodic v (2 * π / lam ^ 2) ∧
        v 0 = v (2 * π / lam ^ 2) ∧ (∀ y : ℝ, errorSecondOrderLHS n lam v y = 0) ∧
        (∀ y : ℝ, |v y| ≤ C) := by
  obtain ⟨x₀, lam₁, hlam₁, R, hR, hshoot⟩ := th_6_1_unique_shooting n
  refine ⟨lam₁, hlam₁, R, hR, fun {lam} hlam0 hlam1 ↦ ?_⟩
  obtain ⟨y₀, ⟨_, _, hper, hcd2, hv0L, hode2, hbd⟩, _⟩ := hshoot hlam0 hlam1
  exact ⟨errorSolFlow n lam x₀ y₀ R, hcd2, hper, hv0L, hode2, hbd⟩

end Theorem61Section

/-! ### Literal errata counterexamples (`\eqref{6.12}`, `\eqref{6.13}`) -/

section ErrataSection

/-- Literal `\eqref{6.12}` (line 1289) writes `2 (1 - exp (-2 y))` instead of
`2 (1 - exp (-y / 2))`, which fails the upper-barrier ODE `z'(y) = -(1/2) z(y) + 1` at `y = 0`. -/
theorem not_literal_eq_6_12 :
    let z : ℝ → ℝ := fun y ↦ 2 * (1 - Real.exp (-2 * y))
    deriv z 0 ≠ -(1 / 2 : ℝ) * z 0 + 1 := by
  intro z
  have hd : HasDerivAt z 4 0 := by
    have hlin : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * y)) (-2) 0 := by simpa using hlin.exp
    exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp).const_mul 2).congr_deriv (by ring)
  have hz0 : z 0 = 0 := by simp [z]
  rw [hd.deriv, hz0]
  norm_num

/-- Literal `\eqref{6.13}` (line 1301) writes `(1 / (2M + 4)) (1 - exp (-y / (2M + 4)))` instead
of `(1 / (2M + 4)) (1 - exp (-(2M + 4) y))`, failing `z'(y) = -(2M + 4) z(y) + 1` at `y = 0`. -/
theorem not_literal_eq_6_13 :
    ∀ {M : ℝ}, 0 < M →
      let z : ℝ → ℝ := fun y ↦ (1 / (2 * M + 4)) * (1 - Real.exp (-y / (2 * M + 4)))
      deriv z 0 ≠ -(2 * M + 4) * z 0 + 1 := by
  intro M hM z
  have hden : (2 * M + 4 : ℝ) ≠ 0 := by linarith
  have hd : HasDerivAt z (1 / (2 * M + 4) ^ 2) 0 := by
    have hlin : HasDerivAt (fun y : ℝ ↦ -y / (2 * M + 4)) (-(1 / (2 * M + 4))) 0 :=
      ((hasDerivAt_id (0 : ℝ)).neg.div_const (2 * M + 4)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y / (2 * M + 4))) (-(1 / (2 * M + 4))) 0 := by
      simpa using hlin.exp
    have hmul := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp).const_mul (1 / (2 * M + 4))
    refine hmul.congr_deriv ?_
    field_simp [hden]; ring
  have hz0 : z 0 = 0 := by simp [z]
  rw [hd.deriv, hz0]
  have hsq : (1 : ℝ) < (2 * M + 4) ^ 2 := by nlinarith
  intro heq
  have hmul := congrArg ((2 * M + 4) ^ 2 * ·) heq
  have h1 : (2 * M + 4) ^ 2 * (1 / (2 * M + 4) ^ 2) = 1 := by field_simp [hden]
  rw [h1] at hmul
  linarith

end ErrataSection

end Papers.arxiv_2608_05677

end
