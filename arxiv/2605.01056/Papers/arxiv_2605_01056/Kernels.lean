module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Numerical Reliability of
   Logistic Gene Regulatory Network Models: Preventing Expression Shutdown and Robust
   Integration of Boolean-Derived ODE Systems", arXiv:2605.01056 (v2),
   https://arxiv.org/abs/2605.01056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Logistic and Hill Regulatory Kernels: Smoothness, Matching, and Singularity Analysis

Formalizes the logistic activation and repression kernels (`f⁺`, `f⁻`), the global `C^∞` and
`|λ| / 4`-Lipschitz guarantees, threshold slope matching (`λ = n / θ`), and the contrasting Hill
kernel pathologies (`h⁺(0) = 0`, `0 < n < 1` non-Lipschitzness, `C^⌊n⌋` origin singularity,
non-integer complex branch corruption, and odd-integer negativity) from Sections 2 and 4 of
`arXiv:2605.01056v2`.

## Main declarations

- `Papers.«arxiv-2605.01056».logisticPos`, `logisticNeg`, `hillPos`, `hillNeg`: canonical logistic
  and Hill regulatory functions built on `Real.sigmoid` and `Real.rpow`.
- `logisticPos_add_logisticNeg`, `logisticPos_zero`, `logisticNeg_zero`, `hillPos_zero`,
  `hillNeg_zero`: complement symmetry and basal expression comparisons.
- `hasDerivAt_logisticPos`, `hasDerivAt_logisticNeg`, `contDiff_logisticPos`,
  `contDiff_logisticNeg`, `lipschitzWith_logisticPos`, `lipschitzWith_logisticNeg`:
  self-referential derivatives, global `C^∞` smoothness, and optimal `|λ| / 4` Lipschitz constant.
- `hasDerivAt_hillPos_of_pos`, `slope_match_iff`, `slope_match_neg_iff`: Hill vs. logistic
  threshold slope matching (`λ = n / θ`).
- `not_differentiableAt_hillPos_zero`, `not_locallyLipschitz_hillPos_zero`,
  `contDiffOn_hillPos_of_le`, `not_contDiffWithinAt_hillPos_zero`,
  `complex_cpow_im_ne_zero_of_neg_of_not_int`, `hillPos_neg_of_odd_of_neg`: origin regularity
  breakdown, complex branch corruption, and odd-exponent negativity.

## Source correspondence

- `paper2.tex`:
  - `sec:prelim` (`eq:p2_logistic_kernels`), `subsec:reg_functions_def` (`eq:hill`, `eq:logistic`),
    `sec:hill_pathologies_empirical`, `sec:logistic_stability`, `sec:general_failure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01056

open Filter Function Real Set
open scoped NNReal Topology ContDiff

/-! ### 1. Logistic and Hill Kernel Definitions and Basic Bounds -/

/-- Logistic activation function `f⁺(x, θ, λ) = 1 / (1 + exp (-λ * (x - θ)))`, expressed via
`Real.sigmoid`. -/
noncomputable def logisticPos (θ lam x : ℝ) : ℝ :=
  Real.sigmoid (lam * (x - θ))

/-- Logistic repression function `f⁻(x, θ, λ) = 1 / (1 + exp (λ * (x - θ)))`, expressed via
`Real.sigmoid`. -/
noncomputable def logisticNeg (θ lam x : ℝ) : ℝ :=
  Real.sigmoid (lam * (θ - x))

/-- Increasing Hill activation function `h⁺(x, θ, n) = x ^ n / (θ ^ n + x ^ n)`. -/
noncomputable def hillPos (θ n x : ℝ) : ℝ :=
  x ^ n / (θ ^ n + x ^ n)

/-- Decreasing Hill repression function `h⁻(x, θ, n) = θ ^ n / (θ ^ n + x ^ n)`. -/
noncomputable def hillNeg (θ n x : ℝ) : ℝ :=
  θ ^ n / (θ ^ n + x ^ n)

theorem logisticPos_def (θ lam x : ℝ) :
    logisticPos θ lam x = Real.sigmoid (lam * (x - θ)) := by rfl

theorem logisticPos_eq_inv (θ lam x : ℝ) :
    logisticPos θ lam x = (1 + Real.exp (-(lam * (x - θ))))⁻¹ := by
  rw [logisticPos_def, Real.sigmoid_def]

theorem logisticNeg_def (θ lam x : ℝ) :
    logisticNeg θ lam x = Real.sigmoid (lam * (θ - x)) := by rfl

theorem logisticNeg_eq_inv (θ lam x : ℝ) :
    logisticNeg θ lam x = (1 + Real.exp (lam * (x - θ)))⁻¹ := by
  rw [logisticNeg_def, Real.sigmoid_def]
  have h : -(lam * (θ - x)) = lam * (x - θ) := by ring
  rw [h]

theorem hillPos_def (θ n x : ℝ) :
    hillPos θ n x = x ^ n / (θ ^ n + x ^ n) := by rfl

theorem hillNeg_def (θ n x : ℝ) :
    hillNeg θ n x = θ ^ n / (θ ^ n + x ^ n) := by rfl

/-- Complement symmetry `f⁻(x, θ, λ) = 1 - f⁺(x, θ, λ)`. -/
@[simp]
theorem logisticNeg_eq_one_sub (θ lam x : ℝ) :
    logisticNeg θ lam x = 1 - logisticPos θ lam x := by
  rw [logisticNeg_def, logisticPos_def, show lam * (θ - x) = -(lam * (x - θ)) by ring]
  exact Real.sigmoid_neg (lam * (x - θ))

theorem logisticPos_add_logisticNeg (θ lam x : ℝ) :
    logisticPos θ lam x + logisticNeg θ lam x = 1 := by
  rw [logisticNeg_eq_one_sub]; ring

theorem logisticPos_eq_one_sub (θ lam x : ℝ) :
    logisticPos θ lam x = 1 - logisticNeg θ lam x := by
  rw [logisticNeg_eq_one_sub]; ring

@[bound]
theorem logisticPos_pos (θ lam x : ℝ) : 0 < logisticPos θ lam x := by
  rw [logisticPos_def]; exact Real.sigmoid_pos _

@[bound]
theorem logisticPos_nonneg (θ lam x : ℝ) : 0 ≤ logisticPos θ lam x :=
  (logisticPos_pos θ lam x).le

@[bound]
theorem logisticPos_lt_one (θ lam x : ℝ) : logisticPos θ lam x < 1 := by
  rw [logisticPos_def]; exact Real.sigmoid_lt_one _

@[bound]
theorem logisticPos_le_one (θ lam x : ℝ) : logisticPos θ lam x ≤ 1 :=
  (logisticPos_lt_one θ lam x).le

@[bound]
theorem logisticNeg_pos (θ lam x : ℝ) : 0 < logisticNeg θ lam x := by
  rw [logisticNeg_def]; exact Real.sigmoid_pos _

@[bound]
theorem logisticNeg_nonneg (θ lam x : ℝ) : 0 ≤ logisticNeg θ lam x :=
  (logisticNeg_pos θ lam x).le

@[bound]
theorem logisticNeg_lt_one (θ lam x : ℝ) : logisticNeg θ lam x < 1 := by
  rw [logisticNeg_def]; exact Real.sigmoid_lt_one _

@[bound]
theorem logisticNeg_le_one (θ lam x : ℝ) : logisticNeg θ lam x ≤ 1 :=
  (logisticNeg_lt_one θ lam x).le

@[simp]
theorem logisticPos_at_threshold (θ lam : ℝ) : logisticPos θ lam θ = 2⁻¹ := by
  simp [logisticPos_def]

theorem logisticNeg_at_threshold (θ lam : ℝ) : logisticNeg θ lam θ = 2⁻¹ := by
  rw [logisticNeg_eq_one_sub, logisticPos_at_threshold]; norm_num

theorem logisticPos_zero (θ lam : ℝ) :
    logisticPos θ lam 0 = (1 + Real.exp (lam * θ))⁻¹ := by
  rw [logisticPos_eq_inv]; ring_nf

theorem logisticNeg_zero (θ lam : ℝ) :
    logisticNeg θ lam 0 = (1 + Real.exp (-(lam * θ)))⁻¹ := by
  rw [logisticNeg_eq_inv]; ring_nf

theorem hillPos_zero (θ : ℝ) {n : ℝ} (hn : 0 < n) :
    hillPos θ n 0 = 0 := by
  rw [hillPos_def, Real.zero_rpow hn.ne', zero_div]

theorem hillNeg_zero {θ n : ℝ} (hθ : 0 < θ) (hn : 0 < n) :
    hillNeg θ n 0 = 1 := by
  rw [hillNeg_def, Real.zero_rpow hn.ne', add_zero]
  exact div_self (Real.rpow_pos_of_pos hθ n).ne'

theorem hillPos_add_hillNeg {θ n x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    hillPos θ n x + hillNeg θ n x = 1 := by
  have hden : 0 < θ ^ n + x ^ n := add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos hθ n) (Real.rpow_nonneg hx n)
  rw [hillPos_def, hillNeg_def, ← add_div, add_comm (x ^ n), div_self hden.ne']

theorem hillPos_at_threshold {θ n : ℝ} (hθ : 0 < θ) :
    hillPos θ n θ = 2⁻¹ := by
  have hp : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  rw [hillPos_def]
  field_simp [hp.ne']
  norm_num

theorem hillPos_nonneg {θ n x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    0 ≤ hillPos θ n x := by
  rw [hillPos_def]
  exact div_nonneg (Real.rpow_nonneg hx n)
    (add_nonneg (Real.rpow_pos_of_pos hθ n).le (Real.rpow_nonneg hx n))

theorem hillPos_lt_one {θ n x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    hillPos θ n x < 1 := by
  rw [hillPos_def, div_lt_one (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hθ n)
    (Real.rpow_nonneg hx n))]
  linarith [Real.rpow_pos_of_pos hθ n]

theorem hillPos_pos_of_pos {θ n x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    0 < hillPos θ n x := by
  rw [hillPos_def]
  exact div_pos (Real.rpow_pos_of_pos hx n)
    (add_pos (Real.rpow_pos_of_pos hθ n) (Real.rpow_pos_of_pos hx n))

theorem logisticPos_strictMono {θ lam : ℝ} (hlam : 0 < lam) :
    StrictMono (logisticPos θ lam) := fun _ _ hab ↦ by
  rw [logisticPos_def, logisticPos_def]
  exact Real.sigmoid_strictMono (mul_lt_mul_of_pos_left (sub_lt_sub_right hab θ) hlam)

theorem logisticNeg_strictAnti {θ lam : ℝ} (hlam : 0 < lam) :
    StrictAnti (logisticNeg θ lam) := fun _ _ hab ↦ by
  rw [logisticNeg_def, logisticNeg_def]
  exact Real.sigmoid_strictMono (mul_lt_mul_of_pos_left (sub_lt_sub_left hab θ) hlam)

/-! ### 2. Self-Referential Derivatives, Global `C^∞` Smoothness, and `|λ| / 4`-Lipschitzness -/

/-- Self-referential derivative identity
`(d/dx) f⁺(x, θ, λ) = λ * f⁺(x, θ, λ) * (1 - f⁺(x, θ, λ))`. -/
theorem hasDerivAt_logisticPos (θ lam x : ℝ) :
    HasDerivAt (logisticPos θ lam)
      (lam * logisticPos θ lam x * (1 - logisticPos θ lam x)) x := by
  have hfun : logisticPos θ lam = fun y ↦ Real.sigmoid (lam * (y - θ)) := by
    ext y; exact logisticPos_def θ lam y
  rw [hfun]
  have harg : HasDerivAt (fun y ↦ lam * (y - θ)) lam x := by
    simpa using ((hasDerivAt_id x).sub_const θ).const_mul lam
  have hcomp := (Real.hasDerivAt_sigmoid (lam * (x - θ))).comp x harg
  simpa [Function.comp_def, logisticPos_def, mul_assoc, mul_comm, mul_left_comm] using hcomp

/-- Self-referential derivative identity
`(d/dx) f⁻(x, θ, λ) = -λ * f⁻(x, θ, λ) * (1 - f⁻(x, θ, λ))`. -/
theorem hasDerivAt_logisticNeg (θ lam x : ℝ) :
    HasDerivAt (logisticNeg θ lam)
      (-lam * logisticNeg θ lam x * (1 - logisticNeg θ lam x)) x := by
  have hfun : logisticNeg θ lam = fun y ↦ Real.sigmoid (lam * (θ - y)) := by
    ext y; exact logisticNeg_def θ lam y
  rw [hfun]
  have harg : HasDerivAt (fun y ↦ lam * (θ - y)) (-lam) x := by
    simpa using ((hasDerivAt_const x θ).sub (hasDerivAt_id x)).const_mul lam
  have hcomp := (Real.hasDerivAt_sigmoid (lam * (θ - x))).comp x harg
  simpa [Function.comp_def, logisticNeg_def, mul_assoc, mul_comm, mul_left_comm] using hcomp

theorem deriv_logisticPos (θ lam x : ℝ) :
    deriv (logisticPos θ lam) x = lam * logisticPos θ lam x * (1 - logisticPos θ lam x) :=
  (hasDerivAt_logisticPos θ lam x).deriv

theorem deriv_logisticNeg (θ lam x : ℝ) :
    deriv (logisticNeg θ lam) x = -lam * logisticNeg θ lam x * (1 - logisticNeg θ lam x) :=
  (hasDerivAt_logisticNeg θ lam x).deriv

theorem deriv_logisticPos_pos {θ lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    0 < deriv (logisticPos θ lam) x := by
  rw [deriv_logisticPos]
  have h1 : 0 < logisticPos θ lam x := logisticPos_pos θ lam x
  have h2 : 0 < 1 - logisticPos θ lam x := sub_pos.mpr (logisticPos_lt_one θ lam x)
  positivity

theorem deriv_logisticNeg_neg {θ lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    deriv (logisticNeg θ lam) x < 0 := by
  rw [deriv_logisticNeg]
  have h1 : 0 < logisticNeg θ lam x := logisticNeg_pos θ lam x
  have h2 : 0 < 1 - logisticNeg θ lam x := sub_pos.mpr (logisticNeg_lt_one θ lam x)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hlam) h1) h2

theorem contDiff_logisticPos (θ lam : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (logisticPos θ lam) := by
  have hfun : logisticPos θ lam = fun x : ℝ ↦ Real.sigmoid (lam * (x - θ)) := by
    ext x; exact logisticPos_def θ lam x
  rw [hfun]
  have harg : ContDiff ℝ m (fun x : ℝ ↦ lam * (x - θ)) := by fun_prop
  exact (contDiff_sigmoid.of_le le_top).comp harg

theorem contDiff_logisticNeg (θ lam : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (logisticNeg θ lam) := by
  have hfun : logisticNeg θ lam = fun x : ℝ ↦ Real.sigmoid (lam * (θ - x)) := by
    ext x; exact logisticNeg_def θ lam x
  rw [hfun]
  have harg : ContDiff ℝ m (fun x : ℝ ↦ lam * (θ - x)) := by fun_prop
  exact (contDiff_sigmoid.of_le le_top).comp harg

theorem differentiable_logisticPos (θ lam : ℝ) :
    Differentiable ℝ (logisticPos θ lam) :=
  fun x ↦ (hasDerivAt_logisticPos θ lam x).differentiableAt

theorem differentiable_logisticNeg (θ lam : ℝ) :
    Differentiable ℝ (logisticNeg θ lam) :=
  fun x ↦ (hasDerivAt_logisticNeg θ lam x).differentiableAt

/-- Sharp unit-sigmoid derivative bound `Real.sigmoid x * (1 - Real.sigmoid x) ≤ 1 / 4`. -/
private lemma sigmoid_mul_one_sub_le (x : ℝ) :
    Real.sigmoid x * (1 - Real.sigmoid x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

/-- Maximum-slope bound `|deriv (logisticPos θ lam) x| ≤ |lam| / 4`, attained at `x = θ`. -/
theorem abs_deriv_logisticPos_le (θ lam x : ℝ) :
    |deriv (logisticPos θ lam) x| ≤ |lam| / 4 := by
  rw [deriv_logisticPos, logisticPos_def, mul_assoc, abs_mul]
  have h0 : 0 ≤ Real.sigmoid (lam * (x - θ)) * (1 - Real.sigmoid (lam * (x - θ))) := by
    have ha := Real.sigmoid_nonneg (lam * (x - θ))
    have hb : 0 ≤ 1 - Real.sigmoid (lam * (x - θ)) := sub_nonneg.mpr (Real.sigmoid_le_one _)
    exact mul_nonneg ha hb
  rw [abs_of_nonneg h0]
  calc |lam| * (Real.sigmoid (lam * (x - θ)) * (1 - Real.sigmoid (lam * (x - θ))))
      ≤ |lam| * (1 / 4) := mul_le_mul_of_nonneg_left (sigmoid_mul_one_sub_le _) (abs_nonneg lam)
    _ = |lam| / 4 := by ring

theorem abs_deriv_logisticNeg_le (θ lam x : ℝ) :
    |deriv (logisticNeg θ lam) x| ≤ |lam| / 4 := by
  rw [deriv_logisticNeg, logisticNeg_def, mul_assoc, abs_mul, abs_neg]
  have h0 : 0 ≤ Real.sigmoid (lam * (θ - x)) * (1 - Real.sigmoid (lam * (θ - x))) := by
    have ha := Real.sigmoid_nonneg (lam * (θ - x))
    have hb : 0 ≤ 1 - Real.sigmoid (lam * (θ - x)) := sub_nonneg.mpr (Real.sigmoid_le_one _)
    exact mul_nonneg ha hb
  rw [abs_of_nonneg h0]
  calc |lam| * (Real.sigmoid (lam * (θ - x)) * (1 - Real.sigmoid (lam * (θ - x))))
      ≤ |lam| * (1 / 4) := mul_le_mul_of_nonneg_left (sigmoid_mul_one_sub_le _) (abs_nonneg lam)
    _ = |lam| / 4 := by ring

theorem deriv_logisticPos_at_threshold (θ lam : ℝ) :
    deriv (logisticPos θ lam) θ = lam / 4 := by
  rw [deriv_logisticPos, logisticPos_at_threshold]; ring

theorem deriv_logisticNeg_at_threshold (θ lam : ℝ) :
    deriv (logisticNeg θ lam) θ = -(lam / 4) := by
  rw [deriv_logisticNeg, logisticNeg_at_threshold]; ring

/-- Global `‖λ‖₊ / 4`-Lipschitz continuity of `logisticPos θ lam` on all of `ℝ`. -/
theorem lipschitzWith_logisticPos (θ lam : ℝ) :
    LipschitzWith (‖lam‖₊ / 4) (logisticPos θ lam) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_logisticPos θ lam) fun x ↦ ?_
  change ‖deriv (logisticPos θ lam) x‖₊ ≤ ‖lam‖₊ / 4
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_deriv_logisticPos_le θ lam x

/-- Global `‖λ‖₊ / 4`-Lipschitz continuity of `logisticNeg θ lam` on all of `ℝ`. -/
theorem lipschitzWith_logisticNeg (θ lam : ℝ) :
    LipschitzWith (‖lam‖₊ / 4) (logisticNeg θ lam) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_logisticNeg θ lam) fun x ↦ ?_
  change ‖deriv (logisticNeg θ lam) x‖₊ ≤ ‖lam‖₊ / 4
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_deriv_logisticNeg_le θ lam x

/-! ### 3. Hill Derivatives and Slope Matching -/

theorem hasDerivAt_hillPos_of_pos {θ n x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (hillPos θ n) (n * θ ^ n * x ^ (n - 1) / (θ ^ n + x ^ n) ^ 2) x := by
  have hfun : hillPos θ n = fun t ↦ t ^ n / (θ ^ n + t ^ n) := by
    ext t; exact hillPos_def θ n t
  rw [hfun]
  have hxpow : HasDerivAt (fun t : ℝ ↦ t ^ n) (n * x ^ (n - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hden : θ ^ n + x ^ n ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos hθ n) (Real.rpow_pos_of_pos hx n)).ne'
  have hdiv := hxpow.div (hxpow.const_add (θ ^ n)) hden
  convert hdiv using 1
  ring

theorem deriv_hillPos_at_threshold {θ n : ℝ} (hθ : 0 < θ) :
    deriv (hillPos θ n) θ = n / (4 * θ) := by
  rw [(hasDerivAt_hillPos_of_pos hθ hθ).deriv]
  have hp : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  have hx : θ ^ (n - 1) = θ ^ n / θ := Real.rpow_sub_one hθ.ne' n
  rw [hx]
  field_simp [hθ.ne', hp.ne']
  ring

theorem slope_match_iff {θ n lam : ℝ} (hθ : 0 < θ) :
    deriv (logisticPos θ lam) θ = deriv (hillPos θ n) θ ↔ lam = n / θ := by
  rw [deriv_logisticPos_at_threshold, deriv_hillPos_at_threshold hθ]
  constructor <;> intro h
  · field_simp [hθ.ne'] at h ⊢; linarith
  · rw [h]; ring

theorem hillNeg_eq_one_sub_hillPos {θ n x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    hillNeg θ n x = 1 - hillPos θ n x := by
  linarith [hillPos_add_hillNeg (n := n) hθ hx]

theorem hasDerivAt_hillNeg_of_pos {θ n x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (hillNeg θ n) (-(n * θ ^ n * x ^ (n - 1) / (θ ^ n + x ^ n) ^ 2)) x := by
  have hfun : hillNeg θ n = fun t ↦ θ ^ n / (θ ^ n + t ^ n) := by
    ext t; exact hillNeg_def θ n t
  rw [hfun]
  have hxpow : HasDerivAt (fun t : ℝ ↦ t ^ n) (n * x ^ (n - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hden : θ ^ n + x ^ n ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos hθ n) (Real.rpow_pos_of_pos hx n)).ne'
  have hdiv := (hasDerivAt_const x (θ ^ n)).div (hxpow.const_add (θ ^ n)) hden
  convert hdiv using 1
  ring

theorem deriv_hillNeg_at_threshold {θ n : ℝ} (hθ : 0 < θ) :
    deriv (hillNeg θ n) θ = -(n / (4 * θ)) := by
  rw [(hasDerivAt_hillNeg_of_pos hθ hθ).deriv]
  have hp : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  have hx : θ ^ (n - 1) = θ ^ n / θ := Real.rpow_sub_one hθ.ne' n
  rw [hx]
  field_simp [hθ.ne', hp.ne']
  ring

theorem slope_match_neg_iff {θ n lam : ℝ} (hθ : 0 < θ) :
    deriv (logisticNeg θ lam) θ = deriv (hillNeg θ n) θ ↔ lam = n / θ := by
  rw [deriv_logisticNeg_at_threshold, deriv_hillNeg_at_threshold hθ]
  constructor <;> intro h
  · have h' : lam / 4 = n / (4 * θ) := by linarith
    field_simp [hθ.ne'] at h' ⊢; linarith
  · rw [h]; ring

/-! ### 4. Origin Singularities and Complex Branch Corruption of Hill Functions -/

private lemma eventually_rpow_eq_hillPos_ratio {θ n : ℝ} (hθ : 0 < θ) (hn : 0 < n) :
    ∀ᶠ x : ℝ in 𝓝 0,
      θ ^ n + x ^ n ≠ 0 ∧ 1 - hillPos θ n x ≠ 0 ∧
        x ^ n = θ ^ n * (hillPos θ n x / (1 - hillPos θ n x)) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ n) 0 :=
    continuousAt_id.rpow_const (Or.inr hn.le)
  have hθp : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  have hev : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), |x ^ n| < θ ^ n / 2 := by
    have h0 : (0 : ℝ) ^ n = 0 := Real.zero_rpow hn.ne'
    have hball : Metric.ball ((0 : ℝ) ^ n) (θ ^ n / 2) ∈ 𝓝 ((0 : ℝ) ^ n) :=
      Metric.ball_mem_nhds _ (half_pos hθp)
    filter_upwards [hcont.preimage_mem_nhds hball] with x hx
    simpa [h0, Real.dist_eq] using hx
  filter_upwards [hev] with x hx
  have hadd : 0 < θ ^ n + x ^ n := by linarith [(abs_lt.mp hx).1]
  have h1sub : 1 - hillPos θ n x = θ ^ n / (θ ^ n + x ^ n) := by
    rw [hillPos_def, one_sub_div hadd.ne', add_sub_cancel_right]
  have h1ne : 1 - hillPos θ n x ≠ 0 := by
    rw [h1sub]
    exact div_ne_zero hθp.ne' hadd.ne'
  refine ⟨hadd.ne', h1ne, ?_⟩
  rw [h1sub, hillPos_def, div_div_div_cancel_right₀ hadd.ne']
  field_simp [hθp.ne']

/-- For `0 < n < 1` and `θ > 0`, `hillPos θ n` is not differentiable at `x = 0`. -/
theorem not_differentiableAt_hillPos_zero {θ n : ℝ} (hθ : 0 < θ) (hn0 : 0 < n) (hn1 : n < 1) :
    ¬ DifferentiableAt ℝ (hillPos θ n) 0 := by
  intro hdiff
  have hev := eventually_rpow_eq_hillPos_ratio hθ hn0
  have h01 : 1 - hillPos θ n 0 ≠ 0 := by simp [hillPos_zero θ hn0]
  have hratio : DifferentiableAt ℝ (fun x : ℝ ↦ θ ^ n * (hillPos θ n x / (1 - hillPos θ n x))) 0 :=
    ((hdiff.div (differentiableAt_const 1 |>.sub hdiff) h01).const_mul (θ ^ n))
  have heq : (fun x : ℝ ↦ x ^ n) =ᶠ[𝓝 0]
      fun x : ℝ ↦ θ ^ n * (hillPos θ n x / (1 - hillPos θ n x)) :=
    hev.mono fun _ h ↦ h.2.2
  have hpow : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ n) 0 :=
    hratio.congr_of_eventuallyEq heq
  exact Real.not_differentiableAt_rpow_const_zero hn1 hn0.ne' hpow

/-- For `0 < n < 1` and `θ > 0`, `hillPos θ n` is not locally Lipschitz on any right neighborhood
of `0`. -/
theorem not_locallyLipschitz_hillPos_zero {θ n : ℝ} (hθ : 0 < θ) (hn0 : 0 < n) (hn1 : n < 1) :
    ¬ ∃ r > (0 : ℝ), ∃ L : ℝ≥0, LipschitzOnWith L (hillPos θ n) (Set.Ico 0 r) := by
  rintro ⟨r, hr, L, hL⟩
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (n - 1) / (2 * θ ^ n)) (𝓝[>] 0) atTop := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (n - 1)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith)
    have hc : 0 < (2 * θ ^ n)⁻¹ := by positivity
    simpa [div_eq_mul_inv] using hpow.atTop_mul_const hc
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo 0 (min r θ) := Ioo_mem_nhdsGT (lt_min hr hθ)
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, (L : ℝ) < x ^ (n - 1) / (2 * θ ^ n) :=
    hlim.eventually_gt_atTop (L : ℝ)
  obtain ⟨x, ⟨hx0, hxmin⟩, hxgt⟩ := (h1.and h2).exists
  have hxr : x ∈ Set.Ico 0 r := ⟨hx0.le, hxmin.trans_le (min_le_left _ _)⟩
  have h0r : (0 : ℝ) ∈ Set.Ico 0 r := ⟨le_rfl, hr⟩
  have hlip := hL.dist_le_mul x hxr 0 h0r
  rw [hillPos_zero θ hn0, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg (hillPos_nonneg hθ hx0.le), abs_of_pos hx0] at hlip
  have hle_den : θ ^ n + x ^ n ≤ 2 * θ ^ n := by
    have hxle : x ≤ θ := (hxmin.trans_le (min_le_right _ _)).le
    have hpow : x ^ n ≤ θ ^ n := Real.rpow_le_rpow hx0.le hxle hn0.le
    linarith
  have hpos_den : 0 < θ ^ n + x ^ n :=
    add_pos (Real.rpow_pos_of_pos hθ n) (Real.rpow_pos_of_pos hx0 n)
  have hlow : x ^ n / (2 * θ ^ n) ≤ hillPos θ n x := by
    rw [hillPos_def]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le n) hpos_den hle_den
  have hmul : x ^ n / (2 * θ ^ n) = (x ^ (n - 1) / (2 * θ ^ n)) * x := by
    rw [show x ^ n = x ^ (n - 1) * x by
      rw [← Real.rpow_add_one hx0.ne', sub_add_cancel]]
    ring
  rw [hmul] at hlow
  nlinarith

/-- For `k ≤ n` (`k : ℕ`), `hillPos θ n` is `C^k` on `[0, ∞)`. -/
theorem contDiffOn_hillPos_of_le {θ n : ℝ} (hθ : 0 < θ) {k : ℕ}
    (hk : (k : ℝ) ≤ n) :
    ContDiffOn ℝ k (hillPos θ n) (Set.Ici 0) := by
  have hfun : hillPos θ n = fun x : ℝ ↦ x ^ n / (θ ^ n + x ^ n) := by
    ext x; exact hillPos_def θ n x
  rw [hfun]
  have hpow : ContDiffOn ℝ k (fun x : ℝ ↦ x ^ n) (Set.Ici 0) :=
    (Real.contDiff_rpow_const_of_le hk).contDiffOn
  have hden : ContDiffOn ℝ k (fun x : ℝ ↦ θ ^ n + x ^ n) (Set.Ici 0) :=
    contDiffOn_const.add hpow
  refine hpow.div hden fun x hx ↦ ?_
  exact (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hθ n) (Real.rpow_nonneg hx n)).ne'

/-- If `θ > 0` and `n ∈ (k, k + 1)` with `k : ℕ`, then `hillPos θ n` fails to be `C^{k+1}` on
`[0, ∞)` at `0` (and hence is not `ContDiffAt ℝ (k + 1)` at `0`). -/
theorem not_contDiffWithinAt_hillPos_zero {θ n : ℝ} (hθ : 0 < θ) {k : ℕ}
    (hnlo : (k : ℝ) < n) (hnhi : n < (k : ℝ) + 1) :
    ¬ ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (hillPos θ n) (Set.Ici 0) 0 := by
  intro hcd
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.cast_nonneg k) hnlo
  have hev := eventually_rpow_eq_hillPos_ratio hθ hn0
  have hratio : ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (fun x : ℝ ↦ θ ^ n * (hillPos θ n x / (1 - hillPos θ n x))) (Set.Ici 0) 0 := by
    have h01 : 1 - hillPos θ n 0 ≠ 0 := by simp [hillPos_zero θ hn0]
    exact contDiffWithinAt_const.mul (hcd.div (contDiffWithinAt_const.sub hcd) h01)
  have hrpow : ContDiffWithinAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (fun x : ℝ ↦ x ^ n) (Set.Ici 0) 0 :=
    hratio.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds |>.mono fun _ h ↦ h.2.2)
      (by simp [hillPos_zero θ hn0, Real.zero_rpow hn0.ne'])
  have hne_top : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp
  obtain ⟨u, hu_mem, hcu⟩ := (contDiffWithinAt_iff_contDiffOn_nhds hne_top).mp hrpow
  have hmem0 : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  rw [insert_eq_of_mem hmem0, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hu_mem
  obtain ⟨v, hv_mem, hvu⟩ := hu_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hv_mem
  have hsub : Set.Ico (0 : ℝ) δ ⊆ u := fun x hx ↦
    hvu ⟨hball (by simpa [Real.dist_eq, abs_of_nonneg hx.1] using hx.2), hx.1⟩
  have hcd_Ico : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
      (fun x : ℝ ↦ x ^ n) (Set.Ico (0 : ℝ) δ) := hcu.mono hsub
  have hcont_iter : ContinuousOn
      (iteratedDerivWithin (k + 1) (fun x : ℝ ↦ x ^ n) (Set.Ico (0 : ℝ) δ))
      (Set.Ico (0 : ℝ) δ) :=
    hcd_Ico.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ico 0 δ)
  have hcont0 : ContinuousWithinAt
      (iteratedDerivWithin (k + 1) (fun x : ℝ ↦ x ^ n) (Set.Ico (0 : ℝ) δ))
      (Set.Ico (0 : ℝ) δ) 0 := hcont_iter 0 ⟨le_rfl, hδ⟩
  set C : ℝ :=
    ‖iteratedDerivWithin (k + 1) (fun x : ℝ ↦ x ^ n) (Set.Ico (0 : ℝ) δ) 0‖ + 1
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ico (0 : ℝ) δ] 0 :=
    le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hδ) fun _ hx ↦ ⟨hx.1.le, hx.2⟩))
  have hbdd : ∀ᶠ x : ℝ in 𝓝[>] 0,
      ‖iteratedDerivWithin (k + 1) (fun x : ℝ ↦ x ^ n) (Set.Ico (0 : ℝ) δ) x‖ < C :=
    (hcont0.norm.tendsto.mono_left hle).eventually_lt_const (lt_add_one _)
  have hpoch : 0 < (descPochhammer ℝ (k + 1)).eval n := by
    rw [descPochhammer_eval_eq_prod_range]
    refine Finset.prod_pos fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hki : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
    linarith
  have hblow : Tendsto
      (fun x : ℝ ↦ |(descPochhammer ℝ (k + 1)).eval n| * x ^ (n - ((k + 1 : ℕ) : ℝ)))
      (𝓝[>] 0) atTop := by
    have hr : Tendsto (fun x : ℝ ↦ x ^ (n - ((k + 1 : ℕ) : ℝ))) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by push_cast; linarith)
    have hp : 0 < |(descPochhammer ℝ (k + 1)).eval n| := abs_pos.mpr hpoch.ne'
    simpa [mul_comm] using hr.atTop_mul_const hp
  have hev_gt : ∀ᶠ x : ℝ in 𝓝[>] 0,
      C < |(descPochhammer ℝ (k + 1)).eval n| * x ^ (n - ((k + 1 : ℕ) : ℝ)) :=
    hblow.eventually_gt_atTop C
  have hioo : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨x, ⟨hx_pos, hx_lt⟩, hltC, hgtC⟩ :=
    (hioo.and (hbdd.and hev_gt)).exists
  have hiter_eq : iteratedDerivWithin (k + 1) (fun y : ℝ ↦ y ^ n) (Set.Ico (0 : ℝ) δ) x =
      (descPochhammer ℝ (k + 1)).eval n * x ^ (n - ((k + 1 : ℕ) : ℝ)) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico 0 δ)
      (Real.contDiffAt_rpow_const_of_ne hx_pos.ne') ⟨hx_pos.le, hx_lt⟩,
      iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
  rw [hiter_eq, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hltC
  linarith

theorem not_contDiffAt_hillPos_zero {θ n : ℝ} (hθ : 0 < θ) {k : ℕ}
    (hnlo : (k : ℝ) < n) (hnhi : n < (k : ℝ) + 1) :
    ¬ ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (hillPos θ n) 0 := fun h ↦
  not_contDiffWithinAt_hillPos_zero hθ hnlo hnhi h.contDiffWithinAt

/-- For `x < 0` and non-integer exponent `n ∉ ℤ`, the principal complex power `(x : ℂ) ^ (n : ℂ)`
has strictly nonzero imaginary part `|x| ^ n * Real.sin (π * n) ≠ 0`. -/
theorem complex_cpow_im_ne_zero_of_neg_of_not_int {x n : ℝ} (hx : x < 0)
    (hn : ¬ ∃ m : ℤ, n = m) :
    ((x : ℂ) ^ (n : ℂ)).im ≠ 0 := by
  rw [Complex.cpow_ofReal_im, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx,
    Complex.arg_ofReal_of_neg hx]
  have hpos : 0 < (-x) ^ n := Real.rpow_pos_of_pos (neg_pos.mpr hx) n
  have hsin : Real.sin (Real.pi * n) ≠ 0 := by
    rw [ne_eq, Real.sin_eq_zero_iff]
    rintro ⟨m, hm⟩
    exact hn ⟨m, by
      have : (m : ℝ) * Real.pi = Real.pi * n := hm
      nlinarith [Real.pi_pos]⟩
  exact mul_ne_zero hpos.ne' hsin

/-- For odd positive integer exponents `n`, `hillPos θ n x < 0` for `x ∈ (-θ, 0)`. -/
theorem hillPos_neg_of_odd_of_neg {θ x : ℝ} (hθ : 0 < θ) {k : ℕ} (hk : Odd k)
    (hx_lo : -θ < x) (hx_hi : x < 0) :
    hillPos θ (k : ℝ) x < 0 := by
  rw [hillPos_def]
  simp only [Real.rpow_natCast]
  have hnum : x ^ k < 0 := hk.pow_neg hx_hi
  have hden : 0 < θ ^ k + x ^ k := by
    have h1 : |x| < θ := abs_lt.mpr ⟨hx_lo, hx_hi.trans hθ⟩
    have h2 : |x| ^ k < θ ^ k := pow_lt_pow_left₀ h1 (abs_nonneg x) hk.pos.ne'
    have h3 : -x ^ k ≤ |x| ^ k := by
      rw [← abs_pow]; exact neg_le_abs _
    linarith
  exact div_neg_of_neg_of_pos hnum hden

end Papers.arxiv_2605_01056
