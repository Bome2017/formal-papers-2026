module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Riccati Reductions
   for Modified Bessel Ratios: Bernstein Positivity, Exact Certificates, and Transfer
   Obstructions", arXiv:2607.05538, https://arxiv.org/abs/2607.05538. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05538.Preliminaries

import Papers.arxiv_2607_05538.ExactCertificates

/-!
# Log-Concavity Obstructions from One Rational Certificate

This module formalizes the exact rational log-concavity obstruction at `(ν, u) = (0, 10)` for
modified Bessel functions of the first kind and its consequences for square-root log-concavity,
the associated Riccati differential inequality, and the contiguous Bessel ratio lower bound on
`(0, ∞)`:

1. **Rational certificate at `u = 10`**: Identification of the logarithmic derivative
   `r_0(10) = besselILogDeriv 0 10` and the contiguous ratio `q_0(10) = besselIShiftRatio 0 10`
   with `I_1(10) / I_0(10)`, together with the certified strict rational upper bound
   `I_1(10) / I_0(10) < 9487 / 10000`.
2. **Positivity of the Riccati expression at `(0, 10)`**: Exact evaluation
   `g_0''(10) = 199 / 200 - r_0(10) / 10 - r_0(10) ^ 2` for `g_0(u) = log (√u I_0(u))` and the
   certified positive lower bound `9831 / 100000000 < g_0''(10)`.
3. **One-point second-derivative obstruction to concavity**: Any differentiable function on
   `(0, ∞)` with strictly positive second derivative at a single point `u_0 > 0` fails both
   concavity (`ConcaveOn`) and strict concavity (`StrictConcaveOn`) on `(0, ∞)`.
4. **Refutation of square-root log-concavity and open-set persistence**: Failure of concavity and
   strict concavity of `u ↦ log (√u I_ν(u))` (and `u ↦ log (u ^ (1 / 2) I_ν(u))`) on `(0, ∞)` at
   `ν = 0`, refutation of universal strict log-concavity over `ν ≥ 0` and over `ν > 0`,
   persistence of `g_ν''(u) > 0` on a nonempty open subset of `(0, ∞) × (0, ∞)`, and failure of
   concavity for all `ν` in an interval `[0, ν_0)` with `ν_0 > 0`.
5. **Refutation of the Riccati inequality and quadratic ratio bound**: Explicit failure at
   `(ν, u) = (0, 10)` and universal refutations over `ν ≥ 0, u > 0` of both the Riccati inequality
   `1 + (ν ^ 2 - 1 / 2) / u ^ 2 - r_ν(u) / u - r_ν(u) ^ 2 < 0` and the quadratic lower bound
   `q_ν(u) ^ 2 + (2 * ν + 1) * q_ν(u) / u + (ν + 1 / 2) / u ^ 2 > 1`.

## Main declarations

* `Papers.arxiv_2607_05538.besselILogDeriv_zero_ten_eq_shiftRatio`,
  `Papers.arxiv_2607_05538.besselIShiftRatio_zero_ten_eq_div`,
  `Papers.arxiv_2607_05538.besselILogDeriv_zero_ten_eq_div`,
  `Papers.arxiv_2607_05538.besselIShiftRatio_zero_ten_lt`,
  `Papers.arxiv_2607_05538.besselILogDeriv_zero_ten_lt`,
  `Papers.arxiv_2607_05538.rational_certificate_at_ten`: rational enclosure certificate for
  `r_0(10) = q_0(10) = I_1(10) / I_0(10) < 9487 / 10000`.
* `Papers.arxiv_2607_05538.deriv2_besselSqrtLog_zero_ten_eq`,
  `Papers.arxiv_2607_05538.lt_deriv2_besselSqrtLog_zero_ten`,
  `Papers.arxiv_2607_05538.le_deriv2_besselSqrtLog_zero_ten`,
  `Papers.arxiv_2607_05538.deriv2_besselSqrtLog_zero_ten_pos`,
  `Papers.arxiv_2607_05538.riccati_positive_at_zero_ten`: certified positive lower bound
  `9831 / 100000000 ≤ g_0''(10)` and strict positivity at `(0, 10)`.
* `Papers.arxiv_2607_05538.not_concaveOn_Ioi_of_deriv2_pos`,
  `Papers.arxiv_2607_05538.not_strictConcaveOn_Ioi_of_deriv2_pos`: general one-point positive
  second-derivative obstructions to `ConcaveOn` and `StrictConcaveOn` on `(0, ∞)`.
* `Papers.arxiv_2607_05538.not_concaveOn_besselSqrtLog_zero`,
  `Papers.arxiv_2607_05538.not_strictConcaveOn_besselSqrtLog_zero`,
  `Papers.arxiv_2607_05538.not_forall_nonneg_strictConcaveOn_besselSqrtLog`,
  `Papers.arxiv_2607_05538.not_forall_nonneg_strictConcaveOn_log_sqrt_mul_besselI`,
  `Papers.arxiv_2607_05538.exists_isOpen_pos_deriv2_besselSqrtLog`,
  `Papers.arxiv_2607_05538.exists_Ico_not_concaveOn_besselSqrtLog`: failure of square-root
  log-concavity at `ν = 0`, open-set persistence for `ν > 0`, and interval persistence on
  `[0, ν_0)`.
* `Papers.arxiv_2607_05538.le_riccati_expr_zero_ten`,
  `Papers.arxiv_2607_05538.not_riccati_ineq_zero_ten`,
  `Papers.arxiv_2607_05538.not_forall_riccati_ineq`,
  `Papers.arxiv_2607_05538.not_forall_riccati_ineq_besselI`: failure of the Riccati
  log-concavity inequality at `(0, 10)` and refutation of the universal inequality.
* `Papers.arxiv_2607_05538.quadratic_ratio_bound_zero_ten_le`,
  `Papers.arxiv_2607_05538.quadratic_ratio_bound_zero_ten_lt_one`,
  `Papers.arxiv_2607_05538.not_forall_quadratic_ratio_bound`,
  `Papers.arxiv_2607_05538.not_forall_quadratic_ratio_bound_besselI`: failure of the quadratic
  lower bound for `I_{ν + 1} / I_ν` at `(0, 10)` and refutation of the universal bound.

## Source correspondence

* `paper_v008.tex` (`\label{sec:certificate-cluster}`):
  - `\label{lem:certificate}`: `besselILogDeriv_zero_ten_eq_shiftRatio`,
    `besselIShiftRatio_zero_ten_eq_div`, `besselILogDeriv_zero_ten_eq_div`,
    `besselIShiftRatio_zero_ten_lt`, `besselILogDeriv_zero_ten_lt`,
    `rational_certificate_at_ten`.
  - `\label{thm:riccati-positive}`: `deriv2_besselSqrtLog_zero_ten_eq`,
    `lt_deriv2_besselSqrtLog_zero_ten`, `le_deriv2_besselSqrtLog_zero_ten`,
    `deriv2_besselSqrtLog_zero_ten_pos`, `riccati_positive_at_zero_ten`.
  - `\label{cx:sqrt-log-concavity}`: `not_concaveOn_Ioi_of_deriv2_pos`,
    `not_strictConcaveOn_Ioi_of_deriv2_pos`, `differentiableAt_besselSqrtLog`,
    `not_concaveOn_besselSqrtLog_of_deriv2_pos`,
    `not_strictConcaveOn_besselSqrtLog_of_deriv2_pos`,
    `not_concaveOn_besselSqrtLog_zero`, `not_strictConcaveOn_besselSqrtLog_zero`,
    `not_concaveOn_log_sqrt_mul_besselI_zero`,
    `not_strictConcaveOn_log_sqrt_mul_besselI_zero`,
    `not_concaveOn_log_rpow_half_mul_besselI_zero`,
    `not_strictConcaveOn_log_rpow_half_mul_besselI_zero`,
    `not_forall_nonneg_concaveOn_besselSqrtLog`,
    `not_forall_nonneg_strictConcaveOn_besselSqrtLog`,
    `not_forall_nonneg_concaveOn_log_sqrt_mul_besselI`,
    `not_forall_nonneg_strictConcaveOn_log_sqrt_mul_besselI`,
    `exists_isOpen_pos_deriv2_besselSqrtLog`,
    `not_forall_pos_strictConcaveOn_besselSqrtLog`,
    `not_forall_pos_strictConcaveOn_log_sqrt_mul_besselI`,
    `exists_Ico_deriv2_besselSqrtLog_ten_pos`,
    `exists_Ico_not_concaveOn_besselSqrtLog`,
    `exists_Ico_not_concaveOn_log_sqrt_mul_besselI`.
  - `\label{cx:riccati-inequality}`: `le_riccati_expr_zero_ten`, `riccati_expr_zero_ten_pos`,
    `not_riccati_ineq_zero_ten`, `not_forall_riccati_ineq`, `not_forall_riccati_ineq_besselI`.
  - `\label{cx:quadratic-bound}`: `quadratic_ratio_bound_zero_ten_le`,
    `quadratic_ratio_bound_zero_ten_lt_one`, `not_quadratic_ratio_bound_zero_ten`,
    `not_forall_quadratic_ratio_bound`, `not_forall_quadratic_ratio_bound_besselI`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2607_05538

/-! ### 1. Rational certificate at `u = 10` -/

/-- At `(ν, u) = (0, 10)`, the logarithmic derivative `besselILogDeriv 0 10` equals the contiguous
ratio `besselIShiftRatio 0 10`. -/
theorem besselILogDeriv_zero_ten_eq_shiftRatio :
    besselILogDeriv 0 10 = besselIShiftRatio 0 10 :=
  besselILogDeriv_zero_left (by norm_num)

/-- At `(ν, u) = (0, 10)`, the contiguous ratio `besselIShiftRatio 0 10` equals
`I_1(10) / I_0(10)`. -/
theorem besselIShiftRatio_zero_ten_eq_div :
    besselIShiftRatio 0 10 = Real.besselI 1 10 / Real.besselI 0 10 := by
  rw [besselIShiftRatio_def, zero_add]

/-- At `(ν, u) = (0, 10)`, the logarithmic derivative `besselILogDeriv 0 10` equals
`I_1(10) / I_0(10)`. -/
theorem besselILogDeriv_zero_ten_eq_div :
    besselILogDeriv 0 10 = Real.besselI 1 10 / Real.besselI 0 10 :=
  besselILogDeriv_zero_ten_eq_shiftRatio.trans besselIShiftRatio_zero_ten_eq_div

/-- Certified strict rational upper bound `q_0(10) < 9487 / 10000` for the contiguous modified
Bessel ratio at `u = 10`. -/
theorem besselIShiftRatio_zero_ten_lt : besselIShiftRatio 0 10 < 9487 / 10000 :=
  besselIShiftRatio_zero_ten_eq_div.trans_lt besselI_one_ten_div_besselI_zero_ten_lt

/-- Certified strict rational upper bound `r_0(10) < 9487 / 10000` for the modified Bessel
logarithmic derivative at `(ν, u) = (0, 10)`. -/
theorem besselILogDeriv_zero_ten_lt : besselILogDeriv 0 10 < 9487 / 10000 :=
  besselILogDeriv_zero_ten_eq_div.trans_lt besselI_one_ten_div_besselI_zero_ten_lt

/-- Combined rational certificate chain at `u = 10`:
`r_0(10) = q_0(10) = I_1(10) / I_0(10) < 9487 / 10000`. -/
theorem rational_certificate_at_ten :
    besselILogDeriv 0 10 = besselIShiftRatio 0 10 ∧
      besselIShiftRatio 0 10 = Real.besselI 1 10 / Real.besselI 0 10 ∧
      Real.besselI 1 10 / Real.besselI 0 10 < 9487 / 10000 :=
  ⟨besselILogDeriv_zero_ten_eq_shiftRatio, besselIShiftRatio_zero_ten_eq_div,
    besselI_one_ten_div_besselI_zero_ten_lt⟩

/-! ### 2. Positivity of the Riccati expression at `(0, 10)` -/

/-- Riccati evaluation of the second derivative of `g_0(u) = log (√u I_0(u))` at `u = 10`:
`g_0''(10) = 199 / 200 - r_0(10) / 10 - r_0(10) ^ 2`. -/
theorem deriv2_besselSqrtLog_zero_ten_eq :
    deriv (deriv (besselSqrtLog 0)) 10 =
      199 / 200 - besselILogDeriv 0 10 / 10 - besselILogDeriv 0 10 ^ 2 := by
  rw [deriv2_besselSqrtLog_eq_riccati (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 10)]
  ring

/-- Certified strict lower bound `9831 / 100000000 < g_0''(10)` for the second derivative of
`besselSqrtLog 0` at `u = 10`. -/
theorem lt_deriv2_besselSqrtLog_zero_ten :
    9831 / 100000000 < deriv (deriv (besselSqrtLog 0)) 10 := by
  have hr_pos : 0 < besselILogDeriv 0 10 :=
    besselILogDeriv_pos le_rfl (by norm_num : (0 : ℝ) < 10)
  have hρ_eval :
      quadObstruction (1 + ((0 : ℝ) ^ 2 - 1 / 2) / (10 : ℝ) ^ 2) (1 / 10) 1 (9487 / 10000) =
        9831 / 100000000 := by
    rw [quadObstruction_apply]
    linear_combination riccati_quad_eval_9487_div_10000
  have hρ_pos :
      0 < quadObstruction (1 + ((0 : ℝ) ^ 2 - 1 / 2) / (10 : ℝ) ^ 2) (1 / 10) 1 (9487 / 10000) := by
    rw [hρ_eval]
    norm_num
  have hgt := (quadObstruction_gt_of_pos
    (A := 1 + ((0 : ℝ) ^ 2 - 1 / 2) / (10 : ℝ) ^ 2) (B := 1 / 10) (C := 1)
    (by norm_num) (by norm_num) (Or.inl (by norm_num))
    hr_pos besselILogDeriv_zero_ten_lt hρ_pos).1
  rwa [hρ_eval, ← deriv2_besselSqrtLog_eq_quadObstruction
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 10)] at hgt

/-- Certified lower bound `9831 / 100000000 ≤ g_0''(10)` for the second derivative of
`besselSqrtLog 0` at `u = 10`. -/
theorem le_deriv2_besselSqrtLog_zero_ten :
    9831 / 100000000 ≤ deriv (deriv (besselSqrtLog 0)) 10 :=
  lt_deriv2_besselSqrtLog_zero_ten.le

/-- Strict positivity `0 < g_0''(10)` of the second derivative of `besselSqrtLog 0` at `u = 10`. -/
theorem deriv2_besselSqrtLog_zero_ten_pos :
    0 < deriv (deriv (besselSqrtLog 0)) 10 :=
  lt_trans (by norm_num) lt_deriv2_besselSqrtLog_zero_ten

/-- Combined Riccati positivity package at `(ν, u) = (0, 10)`:
`g_0''(10) = 199 / 200 - r_0(10) / 10 - r_0(10) ^ 2 ≥ 9831 / 100000000 > 0`. -/
theorem riccati_positive_at_zero_ten :
    deriv (deriv (besselSqrtLog 0)) 10 =
        199 / 200 - besselILogDeriv 0 10 / 10 - besselILogDeriv 0 10 ^ 2 ∧
      9831 / 100000000 ≤ deriv (deriv (besselSqrtLog 0)) 10 ∧
      0 < (9831 / 100000000 : ℝ) :=
  ⟨deriv2_besselSqrtLog_zero_ten_eq, le_deriv2_besselSqrtLog_zero_ten, by norm_num⟩

/-! ### 3. One-point second-derivative obstruction to concavity on `(0, ∞)` -/

/-- If `g : ℝ → ℝ` is differentiable at every point of `(0, ∞)` and `0 < deriv (deriv g) u₀` at
some `u₀ > 0`, then `g` is not concave on `(0, ∞)`. -/
theorem not_concaveOn_Ioi_of_deriv2_pos {g : ℝ → ℝ}
    (hg : ∀ u > 0, DifferentiableAt ℝ g u) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hd2 : 0 < deriv (deriv g) u₀) : ¬ ConcaveOn ℝ (Ioi 0) g := by
  intro hc
  have hanti : AntitoneOn (deriv g) (Ioi 0) := hc.antitoneOn_deriv fun u hu ↦ hg u hu
  have hle : derivWithin (deriv g) (Ioi 0) u₀ ≤ 0 := hanti.derivWithin_nonpos
  rw [derivWithin_of_isOpen isOpen_Ioi hu₀] at hle
  exact not_le_of_gt hd2 hle

/-- If `g : ℝ → ℝ` is differentiable at every point of `(0, ∞)` and `0 < deriv (deriv g) u₀` at
some `u₀ > 0`, then `g` is not strictly concave on `(0, ∞)`. -/
theorem not_strictConcaveOn_Ioi_of_deriv2_pos {g : ℝ → ℝ}
    (hg : ∀ u > 0, DifferentiableAt ℝ g u) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hd2 : 0 < deriv (deriv g) u₀) : ¬ StrictConcaveOn ℝ (Ioi 0) g :=
  fun hc ↦ not_concaveOn_Ioi_of_deriv2_pos hg hu₀ hd2 hc.concaveOn

/-- For `-1 < ν` and `0 < u`, `besselSqrtLog ν` is differentiable at `u`. -/
theorem differentiableAt_besselSqrtLog {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    DifferentiableAt ℝ (besselSqrtLog ν) u :=
  (hasDerivAt_besselSqrtLog hν hu).differentiableAt

/-- For `-1 < ν`, if `0 < deriv (deriv (besselSqrtLog ν)) u₀` at some `u₀ > 0`, then
`besselSqrtLog ν` is not concave on `(0, ∞)`. -/
theorem not_concaveOn_besselSqrtLog_of_deriv2_pos {ν u₀ : ℝ} (hν : -1 < ν) (hu₀ : 0 < u₀)
    (hd2 : 0 < deriv (deriv (besselSqrtLog ν)) u₀) :
    ¬ ConcaveOn ℝ (Ioi 0) (besselSqrtLog ν) :=
  not_concaveOn_Ioi_of_deriv2_pos (fun _ hu ↦ differentiableAt_besselSqrtLog hν hu) hu₀ hd2

/-- For `-1 < ν`, if `0 < deriv (deriv (besselSqrtLog ν)) u₀` at some `u₀ > 0`, then
`besselSqrtLog ν` is not strictly concave on `(0, ∞)`. -/
theorem not_strictConcaveOn_besselSqrtLog_of_deriv2_pos {ν u₀ : ℝ} (hν : -1 < ν) (hu₀ : 0 < u₀)
    (hd2 : 0 < deriv (deriv (besselSqrtLog ν)) u₀) :
    ¬ StrictConcaveOn ℝ (Ioi 0) (besselSqrtLog ν) :=
  not_strictConcaveOn_Ioi_of_deriv2_pos (fun _ hu ↦ differentiableAt_besselSqrtLog hν hu) hu₀ hd2

/-! ### 4. Counterexample: failure of square-root log-concavity -/

/-- At order `ν = 0`, `besselSqrtLog 0` is not concave on `(0, ∞)`. -/
theorem not_concaveOn_besselSqrtLog_zero : ¬ ConcaveOn ℝ (Ioi 0) (besselSqrtLog 0) :=
  not_concaveOn_besselSqrtLog_of_deriv2_pos (by norm_num) (by norm_num : (0 : ℝ) < 10)
    deriv2_besselSqrtLog_zero_ten_pos

/-- At order `ν = 0`, `besselSqrtLog 0` is not strictly concave on `(0, ∞)`. -/
theorem not_strictConcaveOn_besselSqrtLog_zero : ¬ StrictConcaveOn ℝ (Ioi 0) (besselSqrtLog 0) :=
  not_strictConcaveOn_besselSqrtLog_of_deriv2_pos (by norm_num) (by norm_num : (0 : ℝ) < 10)
    deriv2_besselSqrtLog_zero_ten_pos

/-- Raw logarithmic form at order `ν = 0`: `u ↦ log (√u I_0(u))` is not concave on `(0, ∞)`. -/
theorem not_concaveOn_log_sqrt_mul_besselI_zero :
    ¬ ConcaveOn ℝ (Ioi 0) (fun u : ℝ ↦ Real.log (Real.sqrt u * Real.besselI 0 u)) := by
  have hfun : (fun u : ℝ ↦ Real.log (Real.sqrt u * Real.besselI 0 u)) = besselSqrtLog 0 :=
    (funext (besselSqrtLog_def 0)).symm
  rw [hfun]
  exact not_concaveOn_besselSqrtLog_zero

/-- Raw logarithmic form at order `ν = 0`: `u ↦ log (√u I_0(u))` is not strictly concave on
`(0, ∞)`. -/
theorem not_strictConcaveOn_log_sqrt_mul_besselI_zero :
    ¬ StrictConcaveOn ℝ (Ioi 0) (fun u : ℝ ↦ Real.log (Real.sqrt u * Real.besselI 0 u)) := by
  have hfun : (fun u : ℝ ↦ Real.log (Real.sqrt u * Real.besselI 0 u)) = besselSqrtLog 0 :=
    (funext (besselSqrtLog_def 0)).symm
  rw [hfun]
  exact not_strictConcaveOn_besselSqrtLog_zero

/-- Fractional-power form at `(ν, μ) = (0, 1 / 2)`: `u ↦ log (u ^ (1 / 2) * I_0(u))` is not
concave on `(0, ∞)`. -/
theorem not_concaveOn_log_rpow_half_mul_besselI_zero :
    ¬ ConcaveOn ℝ (Ioi 0) (fun u : ℝ ↦ Real.log (u ^ (1 / 2 : ℝ) * Real.besselI 0 u)) := by
  intro hc
  refine not_concaveOn_log_sqrt_mul_besselI_zero (hc.congr fun u _ ↦ ?_)
  rw [Real.sqrt_eq_rpow]

/-- Fractional-power form at `(ν, μ) = (0, 1 / 2)`: `u ↦ log (u ^ (1 / 2) * I_0(u))` is not
strictly concave on `(0, ∞)`. -/
theorem not_strictConcaveOn_log_rpow_half_mul_besselI_zero :
    ¬ StrictConcaveOn ℝ (Ioi 0)
      (fun u : ℝ ↦ Real.log (u ^ (1 / 2 : ℝ) * Real.besselI 0 u)) :=
  fun hc ↦ not_concaveOn_log_rpow_half_mul_besselI_zero hc.concaveOn

/-- Universal concavity of `besselSqrtLog ν` on `(0, ∞)` for all `ν ≥ 0` is false. -/
theorem not_forall_nonneg_concaveOn_besselSqrtLog :
    ¬ ∀ ν : ℝ, 0 ≤ ν → ConcaveOn ℝ (Ioi 0) (besselSqrtLog ν) :=
  fun h ↦ not_concaveOn_besselSqrtLog_zero (h 0 le_rfl)

/-- Refutation of universal square-root strict log-concavity: it is false that `besselSqrtLog ν` is
strictly concave on `(0, ∞)` for every `ν ≥ 0`. -/
theorem not_forall_nonneg_strictConcaveOn_besselSqrtLog :
    ¬ ∀ ν : ℝ, 0 ≤ ν → StrictConcaveOn ℝ (Ioi 0) (besselSqrtLog ν) :=
  fun h ↦ not_strictConcaveOn_besselSqrtLog_zero (h 0 le_rfl)

/-- Raw logarithmic refutation: it is false that `u ↦ log (√u I_ν(u))` is concave on `(0, ∞)` for
every `ν ≥ 0`. -/
theorem not_forall_nonneg_concaveOn_log_sqrt_mul_besselI :
    ¬ ∀ ν : ℝ, 0 ≤ ν →
      ConcaveOn ℝ (Ioi 0) (fun u : ℝ ↦ Real.log (Real.sqrt u * Real.besselI ν u)) :=
  fun h ↦ not_concaveOn_log_sqrt_mul_besselI_zero (h 0 le_rfl)

/-- Raw logarithmic refutation: it is false that `u ↦ log (√u I_ν(u))` is strictly concave on
`(0, ∞)` for every `ν ≥ 0`. -/
theorem not_forall_nonneg_strictConcaveOn_log_sqrt_mul_besselI :
    ¬ ∀ ν : ℝ, 0 ≤ ν →
      StrictConcaveOn ℝ (Ioi 0) (fun u : ℝ ↦ Real.log (Real.sqrt u * Real.besselI ν u)) :=
  fun h ↦ not_strictConcaveOn_log_sqrt_mul_besselI_zero (h 0 le_rfl)

/-- Open-set persistence of positive second derivative in `(ν, u)` with `ν > 0` and `u > 0`: there
exists a nonempty open subset `U ⊆ (0, ∞) × (0, ∞)` on which `g_ν''(u) > 0`. -/
theorem exists_isOpen_pos_deriv2_besselSqrtLog :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ (∀ p ∈ U, 0 < p.1 ∧ 0 < p.2) ∧
      ∀ p ∈ U, 0 < deriv (deriv (besselSqrtLog p.1)) p.2 := by
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (deriv (besselSqrtLog p.1)) p.2) (0, 10) :=
    continuousAt_deriv2_besselSqrtLog (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 10)
  have hnhds :
      {p : ℝ × ℝ | 0 < deriv (deriv (besselSqrtLog p.1)) p.2} ∈ 𝓝 ((0 : ℝ), (10 : ℝ)) :=
    hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds deriv2_besselSqrtLog_zero_ten_pos)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε one_pos
  have hδ_le_ε : δ ≤ ε := min_le_left ε 1
  refine ⟨Metric.ball ((0 : ℝ), (10 : ℝ)) δ ∩ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)),
    Metric.isOpen_ball.inter (isOpen_Ioi.prod isOpen_Ioi), ?_, ?_, ?_⟩
  · refine ⟨(δ / 2, (10 : ℝ)), ⟨?_, ⟨half_pos hδ_pos, by norm_num⟩⟩⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ (by simp [hδ_pos])
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  · exact fun p hp ↦ hp.2
  · exact fun p hp ↦ hball (Metric.ball_subset_ball hδ_le_ε hp.1)

/-- Even restricted to strictly positive orders `ν > 0`, universal strict concavity of
`besselSqrtLog ν` on `(0, ∞)` fails. -/
theorem not_forall_pos_strictConcaveOn_besselSqrtLog :
    ¬ ∀ ν : ℝ, 0 < ν → StrictConcaveOn ℝ (Ioi 0) (besselSqrtLog ν) := by
  intro h
  obtain ⟨U, _, ⟨⟨ν, u⟩, hpU⟩, hpos, hd2⟩ := exists_isOpen_pos_deriv2_besselSqrtLog
  obtain ⟨hν, hu⟩ := hpos (ν, u) hpU
  exact not_strictConcaveOn_besselSqrtLog_of_deriv2_pos
    (by linarith : -1 < ν) hu (hd2 (ν, u) hpU) (h ν hν)

/-- Raw logarithmic form for strictly positive orders: it is false that `u ↦ log (√u I_ν(u))` is
strictly concave on `(0, ∞)` for every `ν > 0`. -/
theorem not_forall_pos_strictConcaveOn_log_sqrt_mul_besselI :
    ¬ ∀ ν : ℝ, 0 < ν →
      StrictConcaveOn ℝ (Ioi 0) (fun u : ℝ ↦ Real.log (Real.sqrt u * Real.besselI ν u)) := by
  intro h
  refine not_forall_pos_strictConcaveOn_besselSqrtLog fun ν hν ↦ ?_
  have hfun : besselSqrtLog ν = fun u : ℝ ↦ Real.log (Real.sqrt u * Real.besselI ν u) :=
    funext (besselSqrtLog_def ν)
  rw [hfun]
  exact h ν hν

/-- Interval persistence at `u = 10`: there exists `ν₀ > 0` such that `g_ν''(10) > 0` for every
`ν ∈ [0, ν₀)`. -/
theorem exists_Ico_deriv2_besselSqrtLog_ten_pos :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν ∈ Ico 0 ν₀, 0 < deriv (deriv (besselSqrtLog ν)) 10 := by
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (deriv (besselSqrtLog p.1)) p.2) (0, 10) :=
    continuousAt_deriv2_besselSqrtLog (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 10)
  have hnhds :
      {p : ℝ × ℝ | 0 < deriv (deriv (besselSqrtLog p.1)) p.2} ∈ 𝓝 ((0 : ℝ), (10 : ℝ)) :=
    hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds deriv2_besselSqrtLog_zero_ten_pos)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨ε, hε, fun ν hν ↦ @hball (ν, 10) ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  refine max_lt ?_ (by simp [hε])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hν.1]
  exact hν.2

/-- Interval persistence of non-concavity: there exists `ν₀ > 0` such that for every
`ν ∈ [0, ν₀)`, `besselSqrtLog ν` is neither concave nor strictly concave on `(0, ∞)`. -/
theorem exists_Ico_not_concaveOn_besselSqrtLog :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν ∈ Ico 0 ν₀,
      ¬ ConcaveOn ℝ (Ioi 0) (besselSqrtLog ν) ∧
        ¬ StrictConcaveOn ℝ (Ioi 0) (besselSqrtLog ν) := by
  obtain ⟨ν₀, hν₀, hpos⟩ := exists_Ico_deriv2_besselSqrtLog_ten_pos
  refine ⟨ν₀, hν₀, fun ν hν ↦ ?_⟩
  have hν_gt : -1 < ν := by linarith [hν.1]
  have hd2 : 0 < deriv (deriv (besselSqrtLog ν)) 10 := hpos ν hν
  exact ⟨not_concaveOn_besselSqrtLog_of_deriv2_pos hν_gt (by norm_num) hd2,
    not_strictConcaveOn_besselSqrtLog_of_deriv2_pos hν_gt (by norm_num) hd2⟩

/-- Raw logarithmic interval persistence: there exists `ν₀ > 0` such that for every `ν ∈ [0, ν₀)`,
`u ↦ log (√u I_ν(u))` is neither concave nor strictly concave on `(0, ∞)`. -/
theorem exists_Ico_not_concaveOn_log_sqrt_mul_besselI :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν ∈ Ico 0 ν₀,
      ¬ ConcaveOn ℝ (Ioi 0) (fun u : ℝ ↦ Real.log (Real.sqrt u * Real.besselI ν u)) ∧
        ¬ StrictConcaveOn ℝ (Ioi 0) (fun u : ℝ ↦ Real.log (Real.sqrt u * Real.besselI ν u)) := by
  obtain ⟨ν₀, hν₀, hnot⟩ := exists_Ico_not_concaveOn_besselSqrtLog
  refine ⟨ν₀, hν₀, fun ν hν ↦ ?_⟩
  have hfun : (fun u : ℝ ↦ Real.log (Real.sqrt u * Real.besselI ν u)) = besselSqrtLog ν :=
    (funext (besselSqrtLog_def ν)).symm
  rw [hfun]
  exact hnot ν hν

/-! ### 5. Counterexample: failure of the Riccati log-concavity inequality -/

/-- Quantitative positive lower bound on the Riccati expression at `(ν, u) = (0, 10)`:
`9831 / 100000000 ≤ 1 + (0 ^ 2 - 1 / 2) / 10 ^ 2 - r_0(10) / 10 - r_0(10) ^ 2`. -/
theorem le_riccati_expr_zero_ten :
    9831 / 100000000 ≤
      1 + ((0 : ℝ) ^ 2 - 1 / 2) / 10 ^ 2 - besselILogDeriv 0 10 / 10 -
        besselILogDeriv 0 10 ^ 2 := by
  rw [← deriv2_besselSqrtLog_eq_riccati (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 10)]
  exact le_deriv2_besselSqrtLog_zero_ten

/-- Strict positivity of the Riccati expression at `(ν, u) = (0, 10)`. -/
theorem riccati_expr_zero_ten_pos :
    0 < 1 + ((0 : ℝ) ^ 2 - 1 / 2) / 10 ^ 2 - besselILogDeriv 0 10 / 10 -
      besselILogDeriv 0 10 ^ 2 :=
  lt_of_lt_of_le (by norm_num) le_riccati_expr_zero_ten

/-- The Riccati log-concavity inequality
`1 + (ν ^ 2 - 1 / 2) / u ^ 2 - r_ν(u) / u - r_ν(u) ^ 2 < 0` fails at `(ν, u) = (0, 10)`. -/
theorem not_riccati_ineq_zero_ten :
    ¬ (1 + ((0 : ℝ) ^ 2 - 1 / 2) / 10 ^ 2 - besselILogDeriv 0 10 / 10 -
        besselILogDeriv 0 10 ^ 2 < 0) :=
  not_lt_of_ge riccati_expr_zero_ten_pos.le

/-- Refutation of the universal Riccati log-concavity inequality over `ν ≥ 0` and `u > 0`. -/
theorem not_forall_riccati_ineq :
    ¬ ∀ ν u : ℝ, 0 ≤ ν → 0 < u →
      1 + (ν ^ 2 - 1 / 2) / u ^ 2 - besselILogDeriv ν u / u - besselILogDeriv ν u ^ 2 < 0 :=
  fun h ↦ not_riccati_ineq_zero_ten (h 0 10 le_rfl (by norm_num))

/-- Raw `Real.besselI` refutation of the universal Riccati log-concavity inequality over `ν ≥ 0`
and `u > 0`. -/
theorem not_forall_riccati_ineq_besselI :
    ¬ ∀ ν u : ℝ, 0 ≤ ν → 0 < u →
      1 + (ν ^ 2 - 1 / 2) / u ^ 2 -
        (deriv (Real.besselI ν) u / Real.besselI ν u) / u -
        (deriv (Real.besselI ν) u / Real.besselI ν u) ^ 2 < 0 := by
  intro h
  refine not_forall_riccati_ineq fun ν u hν hu ↦ ?_
  rw [besselILogDeriv_def]
  exact h ν u hν hu

/-! ### 6. Counterexample: failure of the quadratic ratio lower bound -/

/-- Certified upper bound on the quadratic ratio expression at `(ν, u) = (0, 10)`:
`q_0(10) ^ 2 + q_0(10) / 10 + 1 / 200 ≤ 1 - 9831 / 10 ^ 8`. -/
theorem quadratic_ratio_bound_zero_ten_le :
    besselIShiftRatio 0 10 ^ 2 + besselIShiftRatio 0 10 / 10 + 1 / 200 ≤
      1 - 9831 / 10 ^ 8 := by
  have h1 := deriv2_besselSqrtLog_eq_shiftRatio (ν := 0) (u := 10) (by norm_num) (by norm_num)
  have h2 := le_deriv2_besselSqrtLog_zero_ten
  norm_num at h1 ⊢
  linarith

/-- At `(ν, u) = (0, 10)`, `q_0(10) ^ 2 + q_0(10) / 10 + 1 / 200 < 1`. -/
theorem quadratic_ratio_bound_zero_ten_lt_one :
    besselIShiftRatio 0 10 ^ 2 + besselIShiftRatio 0 10 / 10 + 1 / 200 < 1 :=
  quadratic_ratio_bound_zero_ten_le.trans_lt (by norm_num)

/-- The quadratic ratio lower bound
`1 < q_ν(u) ^ 2 + (2 * ν + 1) * q_ν(u) / u + (ν + 1 / 2) / u ^ 2` fails at `(ν, u) = (0, 10)`. -/
theorem not_quadratic_ratio_bound_zero_ten :
    ¬ (1 < besselIShiftRatio 0 10 ^ 2 + (2 * (0 : ℝ) + 1) * besselIShiftRatio 0 10 / 10 +
        ((0 : ℝ) + 1 / 2) / 10 ^ 2) := by
  intro h
  have hlt := quadratic_ratio_bound_zero_ten_lt_one
  norm_num at h
  linarith

/-- Refutation of the universal quadratic lower bound for `q_ν(u)` over `ν ≥ 0` and `u > 0`. -/
theorem not_forall_quadratic_ratio_bound :
    ¬ ∀ ν u : ℝ, 0 ≤ ν → 0 < u →
      1 < besselIShiftRatio ν u ^ 2 + (2 * ν + 1) * besselIShiftRatio ν u / u +
        (ν + 1 / 2) / u ^ 2 :=
  fun h ↦ not_quadratic_ratio_bound_zero_ten (h 0 10 le_rfl (by norm_num))

/-- Raw `Real.besselI` refutation of the universal quadratic lower bound for `I_{ν + 1} / I_ν`
over `ν ≥ 0` and `u > 0`. -/
theorem not_forall_quadratic_ratio_bound_besselI :
    ¬ ∀ ν u : ℝ, 0 ≤ ν → 0 < u →
      1 < (Real.besselI (ν + 1) u / Real.besselI ν u) ^ 2 +
        (2 * ν + 1) * (Real.besselI (ν + 1) u / Real.besselI ν u) / u +
        (ν + 1 / 2) / u ^ 2 := by
  intro h
  refine not_forall_quadratic_ratio_bound fun ν u hν hu ↦ ?_
  rw [besselIShiftRatio_def]
  exact h ν u hν hu

end Papers.arxiv_2607_05538

end
