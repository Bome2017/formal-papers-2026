module

/- Source paper provenance (adapted work):
Krzysztof Piejko, Janusz Sokół, and Katarzyna Trąbka-Więcław,
"Hadamard product of convex functions and Jackson operator", arXiv:2605.18412 (2026-05-18),
https://arxiv.org/abs/2605.18412. Dedicated to the public domain under Creative Commons CC0 1.0
Universal (https://creativecommons.org/publicdomain/zero/1.0/; legalcode:
https://creativecommons.org/publicdomain/zero/1.0/legalcode), provided without warranties
(CC0 1.0 Section 4(b)). Modifications: AI-generated Lean 4 formalization adapted from the source
preprint; no endorsement by the original authors is implied. See Papers/arxiv-2605.18412/README.md.
-/

public import Papers.arxiv_2605_18412.ConvexChord
public import Papers.arxiv_2605_18412.SubordinationLog
public import Papers.arxiv_2605_18412.ZetaDerivative

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Main Theorems and Corollaries for Convex Functions and the $\zeta$-Derivative

Formalizes Section 3 (`\label{t22}` through `\label{t26}`) of Piejko, Sokół, and Trąbka-Więcław
(`arXiv:2605.18412`):

- **Theorem 3.1 (`\label{t22}`)**: For every $f \in \mathcal{K}$, $z \in \mathbb{D}$, and
  $|\zeta| \le 1$ ($\zeta \notin \{0, 1\}$),
  $\mathrm{Re}\{\frac{\zeta}{1 - \zeta}(\frac{f'(z)}{\zeta \mathrm{d}_\zeta f(z)} - 1)\} > 1/2$,
  together with the analytic extension `zetaRatioShift` across $\zeta \in \{0, 1\}$, sharpness via
  `koebeConvex`, and failure on the starlike class $\mathcal{S}^*$ via $f(z) = z + z^2 / 2$.
- **Corollaries 3.2–3.5 (`\label{c50}`, `\label{c550}`, `\label{c51}`, `\label{c52}`)**: Sharp
  lower bounds on $\mathrm{Re}\{f'(z) / ((1 - \zeta)\mathrm{d}_\zeta f(z))\}$,
  $\mathrm{Re}\{(f'(z) / \mathrm{d}_\zeta f(z) - 1) / (1 - \zeta)\}$, and
  $\mathrm{Re}\{f'(z) / \mathrm{d}_q f(z)\} > (1 + q)/2$ ($q \in [0, 1)$), the $q = 0$
  Marx–Strohhäcker starlikeness order $1/2$, negative resolution of the open problem
  `\label{conjecture}` for complex $\zeta$, and Carathéodory representation of
  $f'(z) / \mathrm{d}_q f(z)$.
- **Theorem 3.6 (`\label{t25}`)**: Lindelöf subordination
  $f'(z) / \mathrm{d}_q f(z) \prec (1 - q z) / (1 - z)$ and sharp real-part and modulus distortion
  bounds $(1 + q r)/(1 + r) \le \mathrm{Re}, |f'(z) / \mathrm{d}_q f(z)| \le (1 - q r)/(1 - r)$
  on $|z| = r < 1$, $q \in [0, 1)$.
- **Theorem 3.7 (`\label{t26}`)**: Logarithmic Hadamard convolution bound
  $\mathrm{Re}\{f(z) / ([\log\frac{1}{1 - z}] * z \mathrm{d}_q f(z))\} > (1 + q)/2$
  for $z \in \mathbb{D} \setminus \{0\}$ and $q \in [0, 1)$ (plus the `dslope` quotient bound at
  all $z \in \mathbb{D}$).

## Main declarations

- Analytic bridge & Theorem 3.1 (`\label{t22}`): `zetaRatioShift`,
  `re_zetaRatioShift_pos`, `re_zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_gt_half`,
  `re_mul_deriv_div_gt_half_of_isConvexAnalytic`,
  `re_one_add_mul_second_deriv_div_two_deriv_gt_half`,
  `zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_koebeConvex`,
  `not_forall_re_zeta_div_one_sub_gt_of_gt_half`, `isStarlikeOfOrder_zero_add_half_sq`,
  `zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_add_half_sq`,
  `not_re_zeta_div_one_sub_gt_half_add_half_sq`.
- Corollaries 3.2–3.5 & Open Problem (`\label{c50}`, `\label{c550}`, `\label{c51}`,
  `\label{conjecture}`, `\label{c52}`): `re_deriv_div_one_sub_mul_zetaDeriv_gt`,
  `re_deriv_div_one_sub_mul_zetaDeriv_pos`,
  `re_inv_one_sub_mul_deriv_div_zetaDeriv_sub_one_gt_neg_half`,
  `re_inv_one_sub_mul_re_eq_one_sub_norm_sq_div`,
  `re_deriv_div_one_sub_mul_zetaDeriv_gt_norm_sq`, `re_deriv_div_qDeriv_gt`,
  `isZetaDerivRatioClass_of_isConvexAnalytic`, `isStarlikeOfOrder_half_of_isConvexAnalytic`,
  `not_forall_re_deriv_div_qDeriv_gt_of_gt`, `OpenProblemConjecture`,
  `openProblemConjecture_def`, `not_openProblemConjecture`,
  `exists_isNormalizedCaratheodory_deriv_eq_mul_qDeriv`.
- Theorem 3.6 (`\label{t25}`): `isSubordinate_deriv_div_qDeriv_one_add`,
  `isSubordinate_deriv_div_qDeriv`, `re_deriv_div_qDeriv_bounds`,
  `norm_deriv_div_qDeriv_bounds`, `re_deriv_div_qDeriv_koebeConvex_neg_ofReal`,
  `re_deriv_div_qDeriv_koebeConvex_ofReal`.
- Theorem 3.7 (`\label{t26}`): `re_dslope_div_hadamardProd_log_mul_qDeriv_gt`,
  `re_div_hadamardProd_log_mul_qDeriv_gt`.

## Source correspondence

In `KTW1325.tex`:
- `\label{t22}` (lines 265–410) & starlike counterexample (lines 413–420):
  `zetaRatioShift`, `re_zetaRatioShift_pos`,
  `re_zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_gt_half`,
  `re_mul_deriv_div_gt_half_of_isConvexAnalytic`,
  `re_one_add_mul_second_deriv_div_two_deriv_gt_half`,
  `zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_koebeConvex`,
  `not_forall_re_zeta_div_one_sub_gt_of_gt_half`, `isStarlikeOfOrder_zero_add_half_sq`,
  `zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_add_half_sq`,
  `not_re_zeta_div_one_sub_gt_half_add_half_sq`.
- `\label{c50}`, `\label{3c50}` (lines 426–449): `re_deriv_div_one_sub_mul_zetaDeriv_gt`,
  `re_deriv_div_one_sub_mul_zetaDeriv_pos`,
  `re_inv_one_sub_mul_deriv_div_zetaDeriv_sub_one_gt_neg_half`.
- `\label{c550}` (lines 452–479): `re_inv_one_sub_mul_re_eq_one_sub_norm_sq_div`,
  `re_deriv_div_one_sub_mul_zetaDeriv_gt_norm_sq`.
- `\label{c51}` & $q = 0$ remark (lines 486–495, 506–511): `re_deriv_div_qDeriv_gt`,
  `isZetaDerivRatioClass_of_isConvexAnalytic`, `isStarlikeOfOrder_half_of_isConvexAnalytic`,
  `not_forall_re_deriv_div_qDeriv_gt_of_gt`.
- `\label{conjecture}` (lines 499–504): `OpenProblemConjecture`, `openProblemConjecture_def`,
  `not_openProblemConjecture`.
- `\label{c52}` (lines 514–541): `exists_isNormalizedCaratheodory_deriv_eq_mul_qDeriv`.
- `\label{t25}`, `\label{1t25}`, `\label{2t25}`, `\label{3t25}` (lines 553–593):
  `isSubordinate_deriv_div_qDeriv_one_add`, `isSubordinate_deriv_div_qDeriv`,
  `re_deriv_div_qDeriv_bounds`, `norm_deriv_div_qDeriv_bounds`,
  `re_deriv_div_qDeriv_koebeConvex_neg_ofReal`, `re_deriv_div_qDeriv_koebeConvex_ofReal`.
- `\label{t26}`, `\label{1t26}`, `\label{3t26}` (lines 596–636):
  `re_dslope_div_hadamardProd_log_mul_qDeriv_gt`, `re_div_hadamardProd_log_mul_qDeriv_gt`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2605_18412

section Theorem31

/-- The analytic extension $h(\zeta) = \frac{f'(z)}{(1 - \zeta)\mathrm{d}_\zeta f(z)} -
\frac{1 + \zeta}{2(1 - \zeta)}$ ($\zeta \neq 1$) with removable-singularity limit
$h(1) = \frac{1}{2}\left(1 + \frac{z f''(z)}{f'(z)}\right)$. -/
noncomputable def zetaRatioShift (f : ℂ → ℂ) (z ζ : ℂ) : ℂ :=
  by classical exact (
    if ζ = 1 then (1 + z * deriv (deriv f) z / deriv f z) / 2
    else deriv f z / ((1 - ζ) * zetaDeriv ζ f z) - (1 + ζ) / (2 * (1 - ζ)))

/-- Definitional formula for `zetaRatioShift`. -/
theorem zetaRatioShift_def (f : ℂ → ℂ) (z ζ : ℂ) :
    zetaRatioShift f z ζ =
      (by classical exact (
        if ζ = 1 then (1 + z * deriv (deriv f) z / deriv f z) / 2
        else deriv f z / ((1 - ζ) * zetaDeriv ζ f z) - (1 + ζ) / (2 * (1 - ζ)))) := by
  rw [zetaRatioShift]

/-- Evaluation of `zetaRatioShift` at `ζ = 1`. -/
@[simp] theorem zetaRatioShift_one (f : ℂ → ℂ) (z : ℂ) :
    zetaRatioShift f z 1 = (1 + z * deriv (deriv f) z / deriv f z) / 2 := by
  classical simp [zetaRatioShift_def]

/-- Evaluation of `zetaRatioShift` away from `ζ = 1`. -/
theorem zetaRatioShift_of_ne_one (f : ℂ → ℂ) (z : ℂ) {ζ : ℂ} (hζ1 : ζ ≠ 1) :
    zetaRatioShift f z ζ =
      deriv f z / ((1 - ζ) * zetaDeriv ζ f z) - (1 + ζ) / (2 * (1 - ζ)) := by
  classical simp [zetaRatioShift_def, hζ1]

/-- For `f ∈ Complex.IsConvexAnalytic` and `z ∈ Metric.ball (0 : ℂ) 1`,
`zetaRatioShift f z 0 = z * deriv f z / f z - 1 / 2` when `z ≠ 0`. -/
theorem zetaRatioShift_zero {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    zetaRatioShift f z 0 = z * deriv f z / f z - 1 / 2 := by
  rw [zetaRatioShift_of_ne_one f z zero_ne_one,
    zetaDeriv_zero_param_eq_dslope hf.isNormalizedAnalytic.differentiableOn
      hf.isNormalizedAnalytic.map_zero hz,
    hf.isNormalizedAnalytic.dslope_eq_div hz0]
  have hfz : f z ≠ 0 := fun h0 ↦ hz0 <|
    hf.isSchlicht.injOn hz (mem_ball_self one_pos) (h0.trans hf.isNormalizedAnalytic.map_zero.symm)
  field_simp [hz0, hfz]; ring

/-- Algebraic bridge for `ζ ≠ 0` and `ζ ≠ 1`:
`zetaRatioShift f z ζ + 1 / 2 = (ζ / (1 - ζ)) * (deriv f z / (ζ * zetaDeriv ζ f z) - 1)`. -/
theorem zetaRatioShift_add_half {f : ℂ → ℂ} {z ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1)
    (hd : zetaDeriv ζ f z ≠ 0) :
    zetaRatioShift f z ζ + 1 / 2 =
      (ζ / (1 - ζ)) * (deriv f z / (ζ * zetaDeriv ζ f z) - 1) := by
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  rw [zetaRatioShift_of_ne_one f z hζ1]
  field_simp [hζ0, h1ζ, hd]; ring

private lemma differentiableOn_zetaRatioShift_closedBall {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ DifferentiableOn ℂ (zetaRatioShift f z) (Metric.ball 0 R) := by
  let R : ℝ := ‖z‖⁻¹
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hR1 : 1 < R := (one_lt_inv₀ hzn_pos).mpr (mem_ball_zero_iff.mp hz)
  let U : Set ℂ := {ξ : ℂ | ξ * z ∈ Metric.ball (0 : ℂ) 1}
  have hU_open : IsOpen U := isOpen_ball.preimage (continuous_id.mul continuous_const)
  have h1U : (1 : ℂ) ∈ U := by simpa [U] using hz
  have hsub : Metric.ball (0 : ℂ) R ⊆ U := fun ξ hξ ↦ by
    rw [Set.mem_ofPred_eq, mem_ball_zero_iff, norm_mul]
    exact (mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hξ) hzn_pos).trans_eq
      (inv_mul_cancel₀ hzn_pos.ne')
  let g : ℂ → ℂ := fun ξ ↦ f (ξ * z)
  let ψ : ℂ → ℂ := dslope g 1
  have hg_diff : DifferentiableOn ℂ g U :=
    hf.isNormalizedAnalytic.differentiableOn.comp (differentiableOn_id.mul_const z) fun _ hξ ↦ hξ
  have hψ_diff : DifferentiableOn ℂ ψ U :=
    (_root_.Complex.differentiableOn_dslope (hU_open.mem_nhds h1U)).mpr hg_diff
  have hψ1 : ψ 1 = deriv f z * z := by
    dsimp only [ψ]
    rw [dslope_same]
    have hf_at : HasDerivAt f (deriv f z) ((1 : ℂ) * z) := by
      rw [one_mul]
      exact (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hf_at.comp (1 : ℂ)
      (((hasDerivAt_id' (1 : ℂ)).mul_const z).congr_deriv (one_mul z))).deriv
  have hψ_ne : ∀ ξ ∈ Metric.ball (0 : ℂ) R, ψ ξ ≠ 0 := fun ξ hξ ↦ by
    by_cases hξ1 : ξ = 1
    · rw [hξ1, hψ1]; exact mul_ne_zero (hf.deriv_ne_zero hz) hz0
    · dsimp only [ψ]
      rw [dslope_of_ne _ hξ1, slope_def_field]
      refine div_ne_zero (sub_ne_zero.mpr fun hfeq ↦ hξ1 ?_) (sub_ne_zero.mpr hξ1)
      have hinj := hf.isSchlicht.injOn (hsub hξ) hz (by simpa [g] using hfeq)
      exact mul_right_cancel₀ hz0 (by linear_combination hinj)
  let N : ℂ → ℂ := fun ξ ↦ 2 * z * deriv f z - (1 + ξ) * ψ ξ
  have hN_diff : DifferentiableOn ℂ N U :=
    (differentiableOn_const _).sub
      (((differentiableOn_const (1 : ℂ)).add differentiableOn_id).mul hψ_diff)
  have hN1 : N 1 = 0 := by dsimp only [N]; rw [hψ1]; ring
  let H : ℂ → ℂ := fun ξ ↦ -(dslope N 1 ξ) / (2 * ψ ξ)
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 R) :=
    (((_root_.Complex.differentiableOn_dslope
      (hU_open.mem_nhds h1U)).mpr hN_diff).neg.mono hsub).div
      ((differentiableOn_const (2 : ℂ)).mul (hψ_diff.mono hsub))
      fun ξ hξ ↦ mul_ne_zero two_ne_zero (hψ_ne ξ hξ)
  have hψ'_1 : deriv ψ 1 = z ^ 2 * deriv (deriv f) z / 2 := by
    have hev : (fun ξ ↦ zetaDeriv ξ f z) =ᶠ[𝓝 (1 : ℂ)] fun ξ ↦ ψ ξ / z := by
      filter_upwards [hU_open.mem_nhds h1U] with ξ hξ
      exact zetaDeriv_eq_dslope_comp hf.isNormalizedAnalytic.differentiableOn hz hξ hz0
    have hψ_at1 := (hψ_diff.differentiableAt (hU_open.mem_nhds h1U)).hasDerivAt
    have hd := deriv_zetaDeriv_param_one hf.isNormalizedAnalytic.differentiableOn hz
    rw [hev.deriv_eq, (hψ_at1.div_const z).deriv] at hd
    rw [div_eq_iff hz0] at hd
    linear_combination hd
  have hN'_1 : deriv N 1 = -(deriv f z * z) * (1 + z * deriv (deriv f) z / deriv f z) := by
    have hψ_at1 := (hψ_diff.differentiableAt (hU_open.mem_nhds h1U)).hasDerivAt
    have hmul : HasDerivAt (fun ξ : ℂ ↦ (1 + ξ) * ψ ξ) (1 * ψ 1 + (1 + 1) * deriv ψ 1) 1 :=
      (((hasDerivAt_id' (1 : ℂ)).const_add 1).fun_mul hψ_at1)
    have hN_at1 : HasDerivAt N (0 - (1 * ψ 1 + (1 + 1) * deriv ψ 1)) 1 :=
      (hasDerivAt_const (1 : ℂ) (2 * z * deriv f z)).sub hmul
    rw [hN_at1.deriv, hψ1, hψ'_1]
    field_simp [hf.deriv_ne_zero hz]; ring
  refine ⟨R, hR1, hH_diff.congr fun ξ hξ ↦ ?_⟩
  by_cases hξ1 : ξ = 1
  · subst hξ1
    dsimp only [H]
    rw [dslope_same, hN'_1, hψ1, zetaRatioShift_one]
    field_simp [hf.deriv_ne_zero hz, hz0]
  · have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ1)
    have hψξ : ψ ξ ≠ 0 := hψ_ne ξ hξ
    have hzd : zetaDeriv ξ f z = ψ ξ / z :=
      zetaDeriv_eq_dslope_comp hf.isNormalizedAnalytic.differentiableOn hz (hsub hξ) hz0
    dsimp only [H]
    rw [dslope_of_ne _ hξ1, slope_def_field, hN1, sub_zero,
      zetaRatioShift_of_ne_one f z hξ1, hzd]
    dsimp only [N]
    field_simp [h1ξ, hψξ, hz0]; ring

/-- **Key positivity lemma for Theorem 3.1 (`\label{9t22}`)**: for
`f ∈ Complex.IsConvexAnalytic`, `z ∈ Metric.ball (0 : ℂ) 1`, and
`ζ ∈ Metric.closedBall (0 : ℂ) 1`, `0 < (zetaRatioShift f z ζ).re`. -/
theorem re_zetaRatioShift_pos {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
    0 < (zetaRatioShift f z ζ).re := by
  by_cases hz0 : z = 0
  · subst hz0
    by_cases hζ1 : ζ = 1
    · subst hζ1; rw [zetaRatioShift_one]; norm_num
    · rw [zetaRatioShift_of_ne_one f 0 hζ1,
        zetaDeriv_zero_of_isNormalizedAnalytic hf.isNormalizedAnalytic ζ,
        hf.isNormalizedAnalytic.deriv_zero]
      have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ1)
      have hhalf : 1 / ((1 - ζ) * 1) - (1 + ζ) / (2 * (1 - ζ)) = 1 / 2 := by
        field_simp [h1ζ]; ring
      rw [hhalf]; norm_num
  · obtain ⟨R, hR1, hdiff⟩ := differentiableOn_zetaRatioShift_closedBall hf hz hz0
    have hsub_cb : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R :=
      Metric.closedBall_subset_ball hR1
    have hsphere_pos : ∀ ξ : ℂ, ‖ξ‖ = 1 → 0 < (zetaRatioShift f z ξ).re := fun ξ hξ1 ↦ by
      by_cases hξ_eq1 : ξ = 1
      · subst hξ_eq1; rw [zetaRatioShift_one, div_ofNat_re]
        exact half_pos (hf.re_one_add_mul_deriv_div_pos hz)
      · have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ_eq1)
        have hξz : ξ * z ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, hξ1, one_mul]; exact mem_ball_zero_iff.mp hz
        have hre_mob : ((1 + ξ) / (2 * (1 - ξ))).re = 0 := by
          have hid : (1 + ξ) / (2 * (1 - ξ)) = (1 - ξ)⁻¹ - ((1 / 2 : ℝ) : ℂ) := by
            push_cast; field_simp [h1ξ]; ring
          have hns1 : normSq ξ = 1 := by rw [normSq_eq_norm_sq, hξ1, one_pow]
          have hns : normSq (1 - ξ) = 2 * (1 - ξ).re := by
            simp only [normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub]
            simp only [normSq_apply] at hns1; linarith
          have hpos : 0 < (1 - ξ).re := by linarith [normSq_pos.mpr h1ξ]
          rw [hid, sub_re, inv_re, hns, ofReal_re]
          field_simp [hpos.ne']; ring
        have hquot : deriv f z / ((1 - ξ) * zetaDeriv ξ f z) =
            deriv f z * (z / (f z - f (ξ * z))) := by
          rw [zetaDeriv_eq_div_sub hf.isNormalizedAnalytic.differentiableOn hz hξz hz0 hξ_eq1]
          have hsub_eq : (1 - ξ) * ((f (ξ * z) - f z) / ((ξ - 1) * z)) =
              (f z - f (ξ * z)) / z := by
            have hξ1_sub : ξ - 1 ≠ 0 := sub_ne_zero.mpr hξ_eq1
            field_simp [hξ1_sub, hz0]; ring
          rw [hsub_eq, div_div_eq_mul_div, mul_div_assoc]
        rw [zetaRatioShift_of_ne_one f z hξ_eq1, sub_re, hre_mob, sub_zero, hquot]
        exact re_deriv_mul_div_sub_circle_pos hf hz hz0 hξ1 hξ_eq1
    let g : ℂ → ℂ := fun ξ ↦ Complex.exp (-zetaRatioShift f z ξ)
    have hg_cont : ContinuousOn g (Metric.closedBall 0 1) :=
      Complex.continuous_exp.comp_continuousOn (hdiff.mono hsub_cb).continuousOn.neg
    obtain ⟨ξ₀, hξ₀_cb, hξ₀_max⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, mem_closedBall_self zero_le_one⟩
        (continuous_norm.comp_continuousOn hg_cont)
    have hle_re : (zetaRatioShift f z ξ₀).re ≤ (zetaRatioShift f z ζ).re := by
      have hm := hξ₀_max hζ
      simp only [Function.comp_apply, g, norm_exp, neg_re, Real.exp_le_exp, neg_le_neg_iff] at hm
      exact hm
    have hξ₀_pos : 0 < (zetaRatioShift f z ξ₀).re := by
      by_cases hξ₀_in : ξ₀ ∈ Metric.ball (0 : ℂ) 1
      · have hg_const : EqOn g (Function.const ℂ (g ξ₀)) (Metric.ball 0 1) :=
          eq_const_of_exists_max ((hdiff.mono (Metric.ball_subset_ball hR1.le)).neg.cexp) hξ₀_in
            fun w hw ↦ hξ₀_max (Metric.ball_subset_closedBall hw)
        have h1_mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
          mem_closedBall_zero_iff.mpr (by norm_num)
        have h_eq1 : g 1 = g ξ₀ := by
          obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
            ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ h1_mem)
          exact tendsto_nhds_unique
            ((hg_cont 1 h1_mem).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
                (Eventually.of_forall fun n ↦ Metric.ball_subset_closedBall (hu_mem n))))
            (tendsto_const_nhds.congr fun n ↦ (hg_const (hu_mem n)).symm)
        have hre_eq : (zetaRatioShift f z ξ₀).re = (zetaRatioShift f z 1).re := by
          have hnorm := congrArg norm h_eq1
          simp only [g, norm_exp, neg_re, Real.exp_eq_exp, neg_inj] at hnorm
          exact hnorm.symm
        rw [hre_eq]; exact hsphere_pos 1 (by norm_num)
      · have hnorm_eq : ‖ξ₀‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp hξ₀_cb) (not_lt.mp (by simpa using hξ₀_in))
        exact hsphere_pos ξ₀ hnorm_eq
    exact hξ₀_pos.trans_le hle_re

/-- **Theorem 3.1 (`\label{t22}`)**: If `f ∈ Complex.IsConvexAnalytic`, then
`1 / 2 < ((ζ / (1 - ζ)) * (deriv f z / (ζ * zetaDeriv ζ f z) - 1)).re` for all
`z ∈ Metric.ball (0 : ℂ) 1` and `ζ ∈ Metric.closedBall (0 : ℂ) 1` with `ζ ≠ 0` and `ζ ≠ 1`. -/
theorem re_zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_gt_half {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) :
    (1 / 2 : ℝ) < ((ζ / (1 - ζ)) * (deriv f z / (ζ * zetaDeriv ζ f z) - 1)).re := by
  have hd := zetaDeriv_ne_zero_of_norm_le_one (mem_closedBall_zero_iff.mp hζ) hf hz
  rw [← zetaRatioShift_add_half hζ0 hζ1 hd, add_re, div_ofNat_re, one_re]
  linarith [re_zetaRatioShift_pos hf hz hζ]

/-- Boundary limit of Theorem 3.1 (`\label{t22}`) at `ζ = 0` (Marx–Strohhäcker): for
`f ∈ Complex.IsConvexAnalytic` and nonzero `z ∈ Metric.ball (0 : ℂ) 1`,
`1 / 2 < (z * deriv f z / f z).re`. -/
theorem re_mul_deriv_div_gt_half_of_isConvexAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    (1 / 2 : ℝ) < (z * deriv f z / f z).re := by
  have h0 := re_zetaRatioShift_pos hf hz (mem_closedBall_self zero_le_one)
  rw [zetaRatioShift_zero hf hz hz0, sub_re, div_ofNat_re, one_re] at h0
  linarith

/-- Boundary limit of Theorem 3.1 (`\label{t22}`) at `ζ = 1`: for `f ∈ Complex.IsConvexAnalytic`
and `z ∈ Metric.ball (0 : ℂ) 1`,
`1 / 2 < (1 + z * deriv (deriv f) z / (2 * deriv f z)).re`. -/
theorem re_one_add_mul_second_deriv_div_two_deriv_gt_half {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) < (1 + z * deriv (deriv f) z / (2 * deriv f z)).re := by
  have h1 := re_zetaRatioShift_pos hf hz
    ((mem_closedBall_zero_iff (a := (1 : ℂ)) (r := 1)).mpr (by norm_num))
  rw [zetaRatioShift_one, div_ofNat_re] at h1
  have hid : (1 + z * deriv (deriv f) z / (2 * deriv f z)).re =
      1 / 2 + (1 + z * deriv (deriv f) z / deriv f z).re / 2 := by
    rw [show 1 + z * deriv (deriv f) z / (2 * deriv f z) =
      1 / 2 + (1 + z * deriv (deriv f) z / deriv f z) / 2 by ring,
      add_re, div_ofNat_re, div_ofNat_re, one_re]
  linarith

/-- Extremal identity for `koebeConvex` in Theorem 3.1 (`\label{t22}`):
`(ζ / (1 - ζ)) * (deriv koebeConvex z / (ζ * zetaDeriv ζ koebeConvex z) - 1) = 1 / (1 - z)`
for `z ∈ Metric.ball (0 : ℂ) 1` and `ζ ∈ Metric.closedBall (0 : ℂ) 1` (`ζ ≠ 0`, `ζ ≠ 1`). -/
theorem zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_koebeConvex
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1)
    (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) :
    (ζ / (1 - ζ)) * (deriv koebeConvex z / (ζ * zetaDeriv ζ koebeConvex z) - 1) =
      1 / (1 - z) := by
  have hζ_norm : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
  have hζz : ζ * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hζ_norm).trans_lt (mem_ball_zero_iff.mp hz)
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  rw [show deriv koebeConvex z / (ζ * zetaDeriv ζ koebeConvex z) =
      (deriv koebeConvex z / zetaDeriv ζ koebeConvex z) / ζ by ring,
    deriv_div_zetaDeriv_koebeConvex hz hζz]
  field_simp [hζ0, h1ζ, h1z]; ring

/-- **Sharpness of Theorem 3.1 (`\label{t22}`)**: for any `ζ ∈ Metric.closedBall (0 : ℂ) 1`
(`ζ ≠ 0`, `ζ ≠ 1`), no constant `c > 1 / 2` can replace `1 / 2` in `\eqref{1t22}` across all
`f ∈ Complex.IsConvexAnalytic` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem not_forall_re_zeta_div_one_sub_gt_of_gt_half {ζ : ℂ}
    (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) {c : ℝ}
    (hc : (1 / 2 : ℝ) < c) :
    ¬ (∀ f : ℂ → ℂ, IsConvexAnalytic f → ∀ z ∈ Metric.ball (0 : ℂ) 1,
      c < ((ζ / (1 - ζ)) * (deriv f z / (ζ * zetaDeriv ζ f z) - 1)).re) := by
  intro hall
  have hc_pos : 0 < c := by linarith
  let u : ℝ := max 0 (1 / c - 1)
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu1 : u < 1 := max_lt zero_lt_one <| by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hc_pos]; linarith
  let t : ℝ := (1 + u) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  let z : ℂ := ((-t : ℝ) : ℂ)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonpos (by linarith)]; linarith
  have hgt := hall koebeConvex isConvexAnalytic_koebeConvex z hz
  rw [zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_koebeConvex hz hζ hζ0 hζ1] at hgt
  have h1z_eq : 1 - z = ((1 + t : ℝ) : ℂ) := by
    dsimp only [z]; push_cast; ring
  have h1t_pos : 0 < 1 + t := by linarith
  rw [h1z_eq, ← ofReal_one, ← ofReal_div, ofReal_re, lt_div_iff₀ h1t_pos] at hgt
  have hct : 1 < c * (1 + t) := by
    have h1 : 1 / c - 1 ≤ u := le_max_right _ _
    have h2 : u < t := by dsimp [t]; linarith
    have h3 : 1 / c < 1 + t := by linarith
    rwa [div_lt_iff₀ hc_pos, mul_comm] at h3
  linarith

/-- The starlike quadratic map `z ↦ z + z ^ 2 / 2` belongs to `Complex.IsStarlikeOfOrder 0`. -/
theorem isStarlikeOfOrder_zero_add_half_sq :
    IsStarlikeOfOrder 0 (fun z : ℂ ↦ z + z ^ 2 / 2) := by
  let f : ℂ → ℂ := fun z ↦ z + z ^ 2 / 2
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.add ((differentiableOn_id.pow 2).div_const 2)
  have hd : ∀ z : ℂ, deriv f z = 1 + z := fun z ↦ by
    have h := (hasDerivAt_id' z).fun_add (((hasDerivAt_id' z).pow 2).div_const 2)
    simpa [f] using h.deriv
  have hf_norm : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], by simp [hd 0]⟩
  have hdslope_eq : ∀ z : ℂ, dslope f 0 z = 1 + z / 2 := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hf_norm.dslope_zero]; simp
    · rw [hf_norm.dslope_eq_div hz0]; dsimp only [f]; field_simp [hz0]
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz h0 ↦ by
    rw [hdslope_eq z] at h0
    have hz_eq : z = -2 := by linear_combination 2 * h0
    have := mem_ball_zero_iff.mp hz; rw [hz_eq] at this; norm_num at this
  refine ⟨isNormalizedHolomorphicOn_ball_iff.mpr hf_norm, hdslope_ne, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hfz : f z ≠ 0 := by
      have hds := hdslope_ne z hz
      rw [hf_norm.dslope_eq_div hz0] at hds
      exact fun h0 ↦ hds (by simp [h0])
    rw [logDerivNormalized_eq_mul_deriv_div
        (hf_norm.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
        hf_norm.map_zero hz0 hfz,
      show z * deriv f z / f z = (1 + z) / (1 + z / 2) by
        dsimp only [f]; rw [hd z]; field_simp [hz0]]
    have h1z2 : 1 + z / 2 ≠ 0 := by simpa [hdslope_eq z] using hdslope_ne z hz
    have hid : (1 + z) / (1 + z / 2) = 2 - (1 + z / 2)⁻¹ := by
      apply (div_eq_iff h1z2).mpr
      rw [sub_mul, inv_mul_cancel₀ h1z2]; ring
    rw [hid, sub_re, re_ofNat]
    have hinv_lt : ((1 + z / 2)⁻¹).re < 2 := by
      have hlow : (1 / 2 : ℝ) < ‖1 + z / 2‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-z / 2)
        rw [norm_one, show 1 - (-z / 2) = 1 + z / 2 by ring, norm_div, norm_neg, norm_ofNat]
          at htri
        linarith [mem_ball_zero_iff.mp hz]
      exact (Complex.re_le_norm _).trans_lt <| by
        rw [norm_inv, inv_lt_comm₀ (by positivity) two_pos]; linarith
    linarith

/-- Explicit formula for `(ζ / (1 - ζ)) * (deriv f z / (ζ * zetaDeriv ζ f z) - 1)` on the
starlike function `f(z) = z + z ^ 2 / 2` (lines 415–418 of `KTW1325.tex`). -/
theorem zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_add_half_sq (ζ z : ℂ) :
    (ζ / (1 - ζ)) *
        (deriv (fun w : ℂ ↦ w + w ^ 2 / 2) z /
          (ζ * zetaDeriv ζ (fun w : ℂ ↦ w + w ^ 2 / 2) z) - 1) =
      (ζ / (1 - ζ)) * ((1 + z) / (ζ * (1 + (1 + ζ) * z / 2)) - 1) := by
  have hd : deriv (fun w : ℂ ↦ w + w ^ 2 / 2) z = 1 + z := by
    have h := (hasDerivAt_id' z).fun_add (((hasDerivAt_id' z).pow 2).div_const 2)
    simpa using h.deriv
  have hzd : zetaDeriv ζ (fun w : ℂ ↦ w + w ^ 2 / 2) z = 1 + (1 + ζ) * z / 2 := by
    let f : ℂ → ℂ := fun w ↦ w + w ^ 2 / 2
    let a : ℕ → ℂ := fun k ↦ if k = 1 then 1 else if k = 2 then 1 / 2 else 0
    have hf_sum : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * w ^ k) (f w) := fun w _ ↦ by
      have hfin :
          HasSum (fun k : ℕ ↦ a k * w ^ k) (∑ k ∈ Finset.range 3, a k * w ^ k) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          have hk3 : 3 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk); dsimp only [a]
          rw [ite_eq_right_iff.mpr fun h ↦ by omega,
            ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
      have hsum_eq : ∑ k ∈ Finset.range 3, a k * w ^ k = f w := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, a, f,
          Nat.reduceEqDiff, ↓reduceIte, pow_one]
        ring
      rwa [hsum_eq] at hfin
    have hcoeff : ∀ k : ℕ, taylorCoeffZero f k = a k :=
      taylorCoeffZero_eq_of_hasSum_on_ball hf_sum
    have hhad : hadamardProd f (zetaKoebeKernel ζ) = fun w : ℂ ↦ w + (1 + ζ) * w ^ 2 / 2 := by
      ext w
      have hfin : HasSum (fun k : ℕ ↦ taylorCoeffZero f k * taylorCoeffZero (zetaKoebeKernel ζ) k *
            w ^ k)
          (∑ k ∈ Finset.range 3, taylorCoeffZero f k * taylorCoeffZero (zetaKoebeKernel ζ) k *
            w ^ k) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          have hk3 : 3 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk); rw [hcoeff k]; dsimp only [a]
          rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
            zero_mul, zero_mul]
      rw [hadamardProd_apply, hfin.tsum_eq]
      have hq2 : QAnalogue.qInt ζ 2 = 1 + ζ := by
        rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hcoeff, a,
        taylorCoeffZero_zetaKoebeKernel, Nat.reduceEqDiff, ↓reduceIte, zero_mul,
        QAnalogue.qInt_one_right, mul_one, pow_one, hq2]
      ring
    change zetaDeriv ζ f z = _
    rw [zetaDeriv_apply, hhad]
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same]
      have h0 := (hasDerivAt_id' (0 : ℂ)).fun_add
        (((hasDerivAt_id' (0 : ℂ)).pow 2).const_mul (1 + ζ) |>.div_const 2)
      simpa using h0.deriv
    · rw [dslope_of_ne _ hz0, slope_def_field]; field_simp [hz0]; ring
  rw [hd, hzd]

/-- **Failure of Theorem 3.1 (`\label{t22}`) on starlike functions**: for `f(z) = z + z ^ 2 / 2`,
at `ζ = 1 / 2` and `z = -4 / 5 ∈ Metric.ball (0 : ℂ) 1`, the real part in `\eqref{1t22}` equals
`-3 < 1 / 2`. -/
theorem not_re_zeta_div_one_sub_gt_half_add_half_sq :
    ¬ (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1,
      (1 / 2 : ℝ) <
        ((ζ / (1 - ζ)) *
          (deriv (fun w : ℂ ↦ w + w ^ 2 / 2) z /
            (ζ * zetaDeriv ζ (fun w : ℂ ↦ w + w ^ 2 / 2) z) - 1)).re) := by
  intro hall
  have hz : (-4 / 5 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hζ : (1 / 2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff]; norm_num
  have hgt := hall (-4 / 5) hz (1 / 2) hζ
  rw [zeta_div_one_sub_mul_deriv_div_zetaDeriv_sub_one_add_half_sq] at hgt
  norm_num at hgt

end Theorem31

section Corollaries32To35

/-- **Corollary 3.2 (`\label{c50}`, eq. 3.10)**: for `f ∈ Complex.IsConvexAnalytic`,
`z ∈ Metric.ball (0 : ℂ) 1`, and `ζ ∈ Metric.closedBall (0 : ℂ) 1` (`ζ ≠ 1`),
`((1 + ζ) / (2 * (1 - ζ))).re < (deriv f z / ((1 - ζ) * zetaDeriv ζ f z)).re`. -/
theorem re_deriv_div_one_sub_mul_zetaDeriv_gt {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) (hζ1 : ζ ≠ 1) :
    ((1 + ζ) / (2 * (1 - ζ))).re < (deriv f z / ((1 - ζ) * zetaDeriv ζ f z)).re := by
  have h0 := re_zetaRatioShift_pos hf hz hζ
  rw [zetaRatioShift_of_ne_one f z hζ1, sub_re] at h0
  linarith

/-- Positivity consequence of Corollary 3.2 (`\label{c50}` / `\label{3c50}`): for
`f ∈ Complex.IsConvexAnalytic` and `z, ζ ∈ Metric.ball (0 : ℂ) 1`,
`0 < (deriv f z / ((1 - ζ) * zetaDeriv ζ f z)).re`. -/
theorem re_deriv_div_one_sub_mul_zetaDeriv_pos {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    0 < (deriv f z / ((1 - ζ) * zetaDeriv ζ f z)).re := by
  have hζ1 : ζ ≠ 1 := fun h1 ↦ by simp [h1] at hζ
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have hpos_mob : 0 < ((1 + ζ) / (2 * (1 - ζ))).re := by
    rw [div_re, ← add_div]
    have hnum : 0 < (1 + ζ).re * (2 * (1 - ζ)).re + (1 + ζ).im * (2 * (1 - ζ)).im := by
      simp only [add_re, one_re, add_im, one_im, zero_add, mul_re, re_ofNat, sub_re, im_ofNat,
        sub_im, zero_sub, zero_mul, sub_zero, mul_im, zero_add]
      have hlt : ζ.re ^ 2 + ζ.im ^ 2 < 1 := by
        have h1 : ‖ζ‖ ^ 2 < 1 := by
          have := mem_ball_zero_iff.mp hζ
          nlinarith [norm_nonneg ζ]
        rw [← normSq_eq_norm_sq, normSq_apply] at h1
        linarith
      linarith
    exact div_pos hnum (normSq_pos.mpr (mul_ne_zero two_ne_zero h1ζ))
  exact hpos_mob.trans
    (re_deriv_div_one_sub_mul_zetaDeriv_gt hf hz (Metric.ball_subset_closedBall hζ) hζ1)

/-- **Corollary 3.2 (`\label{c50}`, eq. 3.11)**: for `f ∈ Complex.IsConvexAnalytic`,
`z ∈ Metric.ball (0 : ℂ) 1`, and `ζ ∈ Metric.closedBall (0 : ℂ) 1` (`ζ ≠ 1`),
`-1 / 2 < ((1 / (1 - ζ)) * (deriv f z / zetaDeriv ζ f z - 1)).re`. -/
theorem re_inv_one_sub_mul_deriv_div_zetaDeriv_sub_one_gt_neg_half {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) (hζ1 : ζ ≠ 1) :
    -(1 / 2 : ℝ) < ((1 / (1 - ζ)) * (deriv f z / zetaDeriv ζ f z - 1)).re := by
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have hzd := zetaDeriv_ne_zero_of_norm_le_one (mem_closedBall_zero_iff.mp hζ) hf hz
  have hid : (1 / (1 - ζ)) * (deriv f z / zetaDeriv ζ f z - 1) =
      zetaRatioShift f z ζ - 1 / 2 := by
    rw [zetaRatioShift_of_ne_one f z hζ1]
    field_simp [h1ζ, hzd]; ring
  rw [hid, sub_re, div_ofNat_re, one_re]
  linarith [re_zetaRatioShift_pos hf hz hζ]

/-- Algebraic identity in Corollary 3.3 (`\label{c550}`): for `ζ ≠ 1`,
`((1 + ζ) / (2 * (1 - ζ))).re = (1 - ‖ζ‖ ^ 2) / (2 * (1 - 2 * ζ.re + ‖ζ‖ ^ 2)) =`
`(1 - ‖ζ‖ ^ 2) / (2 * ‖1 - ζ‖ ^ 2)`. -/
theorem re_inv_one_sub_mul_re_eq_one_sub_norm_sq_div {ζ : ℂ} (hζ1 : ζ ≠ 1) :
    ((1 + ζ) / (2 * (1 - ζ))).re = (1 - ‖ζ‖ ^ 2) / (2 * (1 - 2 * ζ.re + ‖ζ‖ ^ 2)) ∧
      (1 - ‖ζ‖ ^ 2) / (2 * (1 - 2 * ζ.re + ‖ζ‖ ^ 2)) = (1 - ‖ζ‖ ^ 2) / (2 * ‖1 - ζ‖ ^ 2) := by
  have hreim : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have hns : normSq (1 - ζ) = 1 - 2 * ζ.re + ‖ζ‖ ^ 2 := by
    rw [← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub]; ring
  have hns_norm : ‖1 - ζ‖ ^ 2 = 1 - 2 * ζ.re + ‖ζ‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, hns]
  have hd_ne : 1 - 2 * ζ.re + ‖ζ‖ ^ 2 ≠ 0 := by
    rw [← hns]; exact (normSq_pos.mpr (sub_ne_zero.mpr hζ1.symm)).ne'
  refine ⟨?_, by rw [hns_norm]⟩
  rw [div_re]
  have hns2 : normSq (2 * (1 - ζ)) = 4 * (1 - 2 * ζ.re + ‖ζ‖ ^ 2) := by
    rw [map_mul, normSq_ofNat, hns]; ring
  simp only [add_re, one_re, add_im, one_im, zero_add, mul_re, re_ofNat, sub_re, im_ofNat,
    sub_im, zero_sub, zero_mul, sub_zero, mul_im, zero_add, hns2]
  have hnum_eq :
      (1 + ζ.re) * (2 * (1 - ζ.re)) + ζ.im * (2 * -ζ.im + 0) = 2 * (1 - ‖ζ‖ ^ 2) := by
    linear_combination -2 * hreim
  rw [← add_div, hnum_eq]
  field_simp [hd_ne]; ring

/-- **Corollary 3.3 (`\label{c550}`)**: for `f ∈ Complex.IsConvexAnalytic`,
`z ∈ Metric.ball (0 : ℂ) 1`, and `ζ ∈ Metric.closedBall (0 : ℂ) 1` (`ζ ≠ 1`),
`(1 - ‖ζ‖ ^ 2) / (2 * ‖1 - ζ‖ ^ 2) < (deriv f z / ((1 - ζ) * zetaDeriv ζ f z)).re`. -/
theorem re_deriv_div_one_sub_mul_zetaDeriv_gt_norm_sq {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) (hζ1 : ζ ≠ 1) :
    (1 - ‖ζ‖ ^ 2) / (2 * ‖1 - ζ‖ ^ 2) < (deriv f z / ((1 - ζ) * zetaDeriv ζ f z)).re := by
  have hid := re_inv_one_sub_mul_re_eq_one_sub_norm_sq_div hζ1
  rw [← hid.2, ← hid.1]
  exact re_deriv_div_one_sub_mul_zetaDeriv_gt hf hz hζ hζ1

/-- **Corollary 3.4 (`\label{c51}`)**: for `f ∈ Complex.IsConvexAnalytic`, `q ∈ Set.Ico 0 1`, and
`z ∈ Metric.ball (0 : ℂ) 1`, `(1 + q) / 2 < (deriv f z / zetaDeriv (q : ℂ) f z).re`. -/
theorem re_deriv_div_qDeriv_gt {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {q : ℝ}
    (hq : q ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + q) / 2 < (deriv f z / zetaDeriv (q : ℂ) f z).re := by
  have hq1_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hq_cb : (q : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hq.1]; exact hq.2.le
  have hq_ne1 : (q : ℂ) ≠ 1 := fun h1 ↦ by
    have hre := congrArg re h1; simp at hre; linarith [hq.2]
  have hgt := re_deriv_div_one_sub_mul_zetaDeriv_gt hf hz hq_cb hq_ne1
  have h1q : 1 - (q : ℂ) = ((1 - q : ℝ) : ℂ) := by push_cast; ring
  rw [h1q, show (1 + (q : ℂ)) / (2 * ((1 - q : ℝ) : ℂ)) =
      ((((1 + q) / 2) / (1 - q) : ℝ) : ℂ) by push_cast; field_simp [hq1_pos.ne'],
    ofReal_re,
    show deriv f z / (((1 - q : ℝ) : ℂ) * zetaDeriv (q : ℂ) f z) =
      (deriv f z / zetaDeriv (q : ℂ) f z) / ((1 - q : ℝ) : ℂ) by ring,
    div_ofReal_re, div_lt_div_iff_of_pos_right hq1_pos] at hgt
  linarith

/-- Equivalently in Corollary 3.4 (`\label{c51}`): `f ∈ Complex.IsConvexAnalytic` and
`q ∈ Set.Ico 0 1` imply `f ∈ IsZetaDerivRatioClass (q : ℂ) ((1 + q) / 2)`. -/
theorem isZetaDerivRatioClass_of_isConvexAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    IsZetaDerivRatioClass (q : ℂ) ((1 + q) / 2) f := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hq.1]; exact hq.2.le
  rw [isZetaDerivRatioClass_iff]
  exact ⟨hf.isNormalizedAnalytic,
    fun z hz ↦ zetaDeriv_ne_zero_of_norm_le_one hq_norm hf hz,
    fun z hz ↦ re_deriv_div_qDeriv_gt hf hq hz⟩

/-- Specialization of Corollary 3.4 (`\label{c51}`) at `q = 0`: every convex univalent function
`f ∈ Complex.IsConvexAnalytic` is starlike of order `1 / 2` (`Complex.IsStarlikeOfOrder (1 / 2) f`).
-/
theorem isStarlikeOfOrder_half_of_isConvexAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsStarlikeOfOrder (1 / 2) f := by
  refine ⟨isNormalizedHolomorphicOn_ball_iff.mpr hf.isNormalizedAnalytic,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hz0 : z = 0
    · subst hz0; rw [hf.isNormalizedAnalytic.dslope_zero]; exact one_ne_zero
    · rw [hf.isNormalizedAnalytic.dslope_eq_div hz0]
      exact div_ne_zero (fun h0 ↦ hz0 (hf.isSchlicht.injOn hz (mem_ball_self one_pos)
        (h0.trans hf.isNormalizedAnalytic.map_zero.symm))) hz0
  · by_cases hz0 : z = 0
    · subst hz0; simp; norm_num
    · have hfz : f z ≠ 0 := fun h0 ↦ hz0 (hf.isSchlicht.injOn hz (mem_ball_self one_pos)
        (h0.trans hf.isNormalizedAnalytic.map_zero.symm))
      rw [logDerivNormalized_eq_mul_deriv_div
        (hf.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz))
        hf.isNormalizedAnalytic.map_zero hz0 hfz]
      exact re_mul_deriv_div_gt_half_of_isConvexAnalytic hf hz hz0

/-- **Sharpness of Corollary 3.4 (`\label{c51}`)**: for `q ∈ Set.Ico 0 1`, `(1 + q) / 2` cannot be
replaced by any `c > (1 + q) / 2` across all `f ∈ Complex.IsConvexAnalytic` and
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem not_forall_re_deriv_div_qDeriv_gt_of_gt {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    {c : ℝ} (hc : (1 + q) / 2 < c) :
    ¬ (∀ f : ℂ → ℂ, IsConvexAnalytic f → ∀ z ∈ Metric.ball (0 : ℂ) 1,
      c < (deriv f z / zetaDeriv (q : ℂ) f z).re) := by
  intro hall
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hc_sub_pos : 0 < c - q := by linarith [hq.2]
  let d : ℝ := (c - q) / (1 - q)
  have hd_half : (1 / 2 : ℝ) < d := by dsimp [d]; rw [lt_div_iff₀ h1q_pos]; linarith
  let u : ℝ := max 0 (1 / d - 1)
  have hu0 : 0 ≤ u := le_max_left _ _
  have hu1 : u < 1 := max_lt zero_lt_one <| by
    rw [sub_lt_iff_lt_add, one_div, inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  let t : ℝ := (1 + u) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  let z : ℂ := ((-t : ℝ) : ℂ)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonpos (by linarith)]; linarith
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hq.1]; exact hq.2.le
  have hqz : (q : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hq_norm).trans_lt (mem_ball_zero_iff.mp hz)
  have hgt := hall koebeConvex isConvexAnalytic_koebeConvex z hz
  rw [deriv_div_zetaDeriv_koebeConvex hz hqz] at hgt
  have hnum_eq : 1 - (q : ℂ) * z = ((1 + q * t : ℝ) : ℂ) := by dsimp only [z]; push_cast; ring
  have h1z_eq : 1 - z = ((1 + t : ℝ) : ℂ) := by dsimp only [z]; push_cast; ring
  have h1t_pos : 0 < 1 + t := by linarith
  rw [hnum_eq, h1z_eq, ← ofReal_div, ofReal_re] at hgt
  have hlt_d : (1 + q * t) / (1 + t) < q + (1 - q) * d := by
    have h1 : 1 / d - 1 ≤ u := le_max_right _ _
    have h2 : u < t := by dsimp [t]; linarith
    have h3 : 1 / d < 1 + t := by linarith
    have hinv_lt : (1 + t)⁻¹ < d := by
      rw [inv_lt_comm₀ h1t_pos (by linarith)]; rwa [one_div] at h3
    have hdecomp : (1 + q * t) / (1 + t) = q + (1 - q) * (1 + t)⁻¹ := by
      field_simp [h1t_pos.ne']; ring
    rw [hdecomp]
    linarith [mul_lt_mul_of_pos_left hinv_lt h1q_pos]
  have hqd : q + (1 - q) * d = c := by dsimp [d]; field_simp [h1q_pos.ne']; ring
  linarith

/-- Statement of the Open Problem (`\label{conjecture}`, lines 499–504 of `KTW1325.tex`):
whether `f ∈ Complex.IsConvexAnalytic` implies `(1 + ‖ζ‖) / 2 < (deriv f z / zetaDeriv ζ f z).re`
for all `z ∈ Metric.ball (0 : ℂ) 1` and `ζ ∈ Metric.closedBall (0 : ℂ) 1`. -/
def OpenProblemConjecture : Prop :=
  ∀ f : ℂ → ℂ, IsConvexAnalytic f → ∀ z ∈ Metric.ball (0 : ℂ) 1,
    ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1,
      (1 + ‖ζ‖) / 2 < (deriv f z / zetaDeriv ζ f z).re

/-- Definitional characterization of `OpenProblemConjecture`. -/
theorem openProblemConjecture_def :
    OpenProblemConjecture ↔
      ∀ f : ℂ → ℂ, IsConvexAnalytic f → ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1,
          (1 + ‖ζ‖) / 2 < (deriv f z / zetaDeriv ζ f z).re := Iff.rfl

/-- **Negative answer to the Open Problem (`\label{conjecture}`)**: `OpenProblemConjecture` is
false, as witnessed by `koebeConvex` at `ζ = -1 / 2` and `z = -4 / 5`. -/
theorem not_openProblemConjecture : ¬ OpenProblemConjecture := fun h ↦ by
  have hz : (-4 / 5 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hζ : (-1 / 2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff]; norm_num
  linarith [h koebeConvex isConvexAnalytic_koebeConvex (-4 / 5) hz (-1 / 2) hζ,
    re_deriv_div_zetaDeriv_koebeConvex_neg_half_lt]

/-- **Corollary 3.5 (`\label{c52}`)**: if `f ∈ Complex.IsConvexAnalytic` and `q ∈ Set.Ico 0 1`,
then there exists `p : ℂ → ℂ` in `Complex.IsNormalizedCaratheodory` with `0 < (p z).re` on
`Metric.ball (0 : ℂ) 1` such that
`deriv f z = (((1 - q) / 2 : ℝ) * p z + ((1 + q) / 2 : ℝ)) * zetaDeriv (q : ℂ) f z`. -/
theorem exists_isNormalizedCaratheodory_deriv_eq_mul_qDeriv {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv f z =
          ((((1 - q) / 2 : ℝ) : ℂ) * p z + (((1 + q) / 2 : ℝ) : ℂ)) *
            zetaDeriv (q : ℂ) f z := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have h1q_c : ((1 - q : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1q_pos.ne'
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hq.1]; exact hq.2.le
  let p : ℂ → ℂ := fun z ↦
    (2 * (deriv f z / zetaDeriv (q : ℂ) f z) - (((1 + q : ℝ) : ℂ))) / ((1 - q : ℝ) : ℂ)
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).div
        (differentiableOn_zetaDeriv_ball hq_norm hf.isNormalizedAnalytic.differentiableOn)
        fun z hz ↦ zetaDeriv_ne_zero_of_norm_le_one hq_norm hf hz).const_mul 2
      |>.sub (differentiableOn_const _)).div_const _
  have hp_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := fun z hz ↦ by
    dsimp only [p]
    rw [div_ofReal_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, ofReal_re]
    exact div_pos (by linarith [re_deriv_div_qDeriv_gt hf hq hz]) h1q_pos
  have hp0 : p 0 = 1 := by
    dsimp only [p]
    rw [hf.isNormalizedAnalytic.deriv_zero,
      zetaDeriv_zero_of_isNormalizedAnalytic hf.isNormalizedAnalytic (q : ℂ),
      div_one, show 2 * (1 : ℂ) - ((1 + q : ℝ) : ℂ) = ((1 - q : ℝ) : ℂ) by push_cast; ring,
      div_self h1q_c]
  refine ⟨p, isNormalizedCaratheodory_iff.mpr
      ⟨isCaratheodoryOnDisc_iff.mpr ⟨hp_diff, fun z hz ↦ (hp_pos z hz).le⟩, hp0⟩,
    hp_pos, fun z hz ↦ ?_⟩
  have hzd := zetaDeriv_ne_zero_of_norm_le_one hq_norm hf hz
  dsimp only [p]
  field_simp [h1q_c, hzd]
  push_cast; ring

end Corollaries32To35

section Theorems36And37

/-- First subordination in Theorem 3.6 (`\label{t25}`, line 574): for `f ∈ Complex.IsConvexAnalytic`
and `q ∈ Set.Ico 0 1`, `z ↦ deriv f z / zetaDeriv (q : ℂ) f z` is subordinate to
`z ↦ (1 + (1 - 2 * ((1 + q) / 2)) * z) / (1 - z)`. -/
theorem isSubordinate_deriv_div_qDeriv_one_add {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    IsSubordinate (fun z ↦ deriv f z / zetaDeriv (q : ℂ) f z)
      (fun z ↦ (1 + ((1 - 2 * ((1 + q) / 2) : ℝ) : ℂ) * z) / (1 - z)) := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hq.1]; exact hq.2.le
  refine isSubordinate_one_add_mul_div_one_sub
    ((hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).div
      (differentiableOn_zetaDeriv_ball hq_norm hf.isNormalizedAnalytic.differentiableOn)
      fun z hz ↦ zetaDeriv_ne_zero_of_norm_le_one hq_norm hf hz) ?_ (by linarith [hq.2])
    fun z hz ↦ re_deriv_div_qDeriv_gt hf hq hz
  change deriv f 0 / zetaDeriv (q : ℂ) f 0 = 1
  rw [hf.isNormalizedAnalytic.deriv_zero,
    zetaDeriv_zero_of_isNormalizedAnalytic hf.isNormalizedAnalytic (q : ℂ), div_one]

/-- Second subordination in Theorem 3.6 (`\label{t25}`, `\label{2t25}`): for
`f ∈ Complex.IsConvexAnalytic` and `q ∈ Set.Ico 0 1`, `z ↦ deriv f z / zetaDeriv (q : ℂ) f z` is
subordinate to `z ↦ (1 - q * z) / (1 - z)`. -/
theorem isSubordinate_deriv_div_qDeriv {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    IsSubordinate (fun z ↦ deriv f z / zetaDeriv (q : ℂ) f z)
      (fun z ↦ (1 - (q : ℂ) * z) / (1 - z)) :=
  (isSubordinate_deriv_div_qDeriv_one_add hf hq).congr_right fun _ _ ↦ by
    dsimp only; push_cast; ring

/-- **Theorem 3.6 (`\label{t25}`, eq. 3.17)**: for `f ∈ Complex.IsConvexAnalytic`,
`q ∈ Set.Ico 0 1`, and `‖z‖ = r < 1`,
`(1 + q * r) / (1 + r) ≤ (deriv f z / zetaDeriv (q : ℂ) f z).re ≤ (1 - q * r) / (1 - r)`. -/
theorem re_deriv_div_qDeriv_bounds {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} {r : ℝ} (hzr : ‖z‖ = r) (hr1 : r < 1) :
    (1 + q * r) / (1 + r) ≤ (deriv f z / zetaDeriv (q : ℂ) f z).re ∧
      (deriv f z / zetaDeriv (q : ℂ) f z).re ≤ (1 - q * r) / (1 - r) := by
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzr]; exact hr1
  obtain ⟨ω, hω, hcomp⟩ := (isSubordinate_iff.mp (isSubordinate_deriv_div_qDeriv hf hq))
  have hval : deriv f z / zetaDeriv (q : ℂ) f z =
      ((fun w ↦ (1 - (q : ℂ) * w) / (1 - w)) ∘ ω) z := hcomp hz
  rw [hval, Function.comp_apply]
  exact re_one_sub_mul_div_one_sub_bounds hq (hzr ▸ norm_nonneg z) hr1
    (hzr ▸ hω.norm_le_norm hz)

/-- **Theorem 3.6 (`\label{t25}`, eq. 3.18)**: for `f ∈ Complex.IsConvexAnalytic`,
`q ∈ Set.Ico 0 1`, and `‖z‖ = r < 1`,
`(1 + q * r) / (1 + r) ≤ ‖deriv f z / zetaDeriv (q : ℂ) f z‖ ≤ (1 - q * r) / (1 - r)`. -/
theorem norm_deriv_div_qDeriv_bounds {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} {r : ℝ} (hzr : ‖z‖ = r) (hr1 : r < 1) :
    (1 + q * r) / (1 + r) ≤ ‖deriv f z / zetaDeriv (q : ℂ) f z‖ ∧
      ‖deriv f z / zetaDeriv (q : ℂ) f z‖ ≤ (1 - q * r) / (1 - r) := by
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzr]; exact hr1
  obtain ⟨ω, hω, hcomp⟩ := (isSubordinate_iff.mp (isSubordinate_deriv_div_qDeriv hf hq))
  have hval : deriv f z / zetaDeriv (q : ℂ) f z =
      ((fun w ↦ (1 - (q : ℂ) * w) / (1 - w)) ∘ ω) z := hcomp hz
  rw [hval, Function.comp_apply]
  exact norm_one_sub_mul_div_one_sub_bounds hq (hzr ▸ norm_nonneg z) hr1
    (hzr ▸ hω.norm_le_norm hz)

/-- Lower-bound sharpness in Theorem 3.6 (`\label{t25}`): for `koebeConvex` at `z = -r`,
`deriv koebeConvex (-r) / zetaDeriv (q : ℂ) koebeConvex (-r) = ((1 + q * r) / (1 + r) : ℝ)`. -/
theorem re_deriv_div_qDeriv_koebeConvex_neg_ofReal {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (deriv koebeConvex ((-r : ℝ) : ℂ) / zetaDeriv (q : ℂ) koebeConvex ((-r : ℝ) : ℂ)).re =
      (1 + q * r) / (1 + r) := by
  have hz : ((-r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonpos (by linarith)]; linarith
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hq.1]; exact hq.2.le
  have hqz : (q : ℂ) * ((-r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq_norm).trans_lt (mem_ball_zero_iff.mp hz)
  rw [deriv_div_zetaDeriv_koebeConvex hz hqz,
    show (1 - (q : ℂ) * ((-r : ℝ) : ℂ)) / (1 - ((-r : ℝ) : ℂ)) =
      (((1 + q * r) / (1 + r) : ℝ) : ℂ) by push_cast; field_simp [(by linarith : 1 + r ≠ 0)]; ring,
    ofReal_re]

/-- Upper-bound sharpness in Theorem 3.6 (`\label{t25}`): for `koebeConvex` at `z = r`,
`deriv koebeConvex r / zetaDeriv (q : ℂ) koebeConvex r = ((1 - q * r) / (1 - r) : ℝ)`. -/
theorem re_deriv_div_qDeriv_koebeConvex_ofReal {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (deriv koebeConvex (r : ℂ) / zetaDeriv (q : ℂ) koebeConvex (r : ℂ)).re =
      (1 - q * r) / (1 - r) := by
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hq.1]; exact hq.2.le
  have hqz : (q : ℂ) * (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq_norm).trans_lt (mem_ball_zero_iff.mp hz)
  rw [deriv_div_zetaDeriv_koebeConvex hz hqz,
    show (1 - (q : ℂ) * (r : ℂ)) / (1 - (r : ℂ)) =
      (((1 - q * r) / (1 - r) : ℝ) : ℂ) by push_cast; field_simp [(by linarith : 1 - r ≠ 0)],
    ofReal_re]

private lemma starlike_hadamardProd_log_mul_qDeriv {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    IsStarlikeOfOrder 0
      (hadamardProd (fun w ↦ Complex.log ((1 - w)⁻¹)) (fun w ↦ w * zetaDeriv (q : ℂ) f w)) := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hq.1]; exact hq.2.le
  exact hadamardProd_isStarlikeOfOrder isConvexAnalytic_log_inv_one_sub
    (isStarlikeOfOrder_zero_mul_zetaDeriv hq_norm hf) le_rfl

private lemma deriv_hadamardProd_log_mul_qDeriv {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (hadamardProd (fun w ↦ Complex.log ((1 - w)⁻¹))
        (fun w ↦ w * zetaDeriv (q : ℂ) f w)) z =
      zetaDeriv (q : ℂ) f z := by
  have hq_norm : ‖(q : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hq.1]; exact hq.2.le
  let g : ℂ → ℂ := fun w ↦ w * zetaDeriv (q : ℂ) f w
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_id.mul
      (differentiableOn_zetaDeriv_ball hq_norm hf.isNormalizedAnalytic.differentiableOn)
  rw [deriv_hadamardProd_log_inv_one_sub hg_diff (by simp [g]) hz]
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same]
    have hzd_diff :=
      differentiableOn_zetaDeriv_ball hq_norm hf.isNormalizedAnalytic.differentiableOn
    have hd0 := ((hasDerivAt_id' (0 : ℂ)).fun_mul
      (hzd_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt).deriv
    simpa [g] using hd0
  · rw [dslope_of_ne _ hz0, slope_def_field]; simp only [g, zero_mul, sub_zero]
    exact mul_div_cancel_left₀ _ hz0

/-- **Theorem 3.7 (`\label{t26}`, difference-quotient form)**: for `f ∈ Complex.IsConvexAnalytic`,
`q ∈ Set.Ico 0 1`, and every `z ∈ Metric.ball (0 : ℂ) 1` (including `z = 0`), `(1 + q) / 2` is
strictly less than `(dslope f 0 z / dslope L_q 0 z).re`, where
`L_q = hadamardProd (fun w ↦ Complex.log ((1 - w)⁻¹)) (fun w ↦ w * zetaDeriv (q : ℂ) f w)`. -/
theorem re_dslope_div_hadamardProd_log_mul_qDeriv_gt {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + q) / 2 <
      (dslope f 0 z /
        dslope (hadamardProd (fun w ↦ Complex.log ((1 - w)⁻¹))
          (fun w ↦ w * zetaDeriv (q : ℂ) f w)) 0 z).re :=
  re_dslope_div_gt_of_re_deriv_div_gt
    hf.isNormalizedAnalytic.differentiableOn hf.isNormalizedAnalytic.map_zero
    (starlike_hadamardProd_log_mul_qDeriv hf hq)
    (fun w hw ↦ by
      rw [deriv_hadamardProd_log_mul_qDeriv hf hq hw]
      exact re_deriv_div_qDeriv_gt hf hq hw)
    hz

/-- **Theorem 3.7 (`\label{t26}`, eq. 3.21)**: for `f ∈ Complex.IsConvexAnalytic`,
`q ∈ Set.Ico 0 1`, and nonzero `z ∈ Metric.ball (0 : ℂ) 1`, `(1 + q) / 2` is strictly less than
`(f z / hadamardProd (fun w ↦ Complex.log ((1 - w)⁻¹)) (fun w ↦ w * zetaDeriv (q : ℂ) f w) z).re`.
-/
theorem re_div_hadamardProd_log_mul_qDeriv_gt {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) :
    (1 + q) / 2 <
      (f z /
        hadamardProd (fun w ↦ Complex.log ((1 - w)⁻¹))
          (fun w ↦ w * zetaDeriv (q : ℂ) f w) z).re :=
  re_div_gt_of_re_deriv_div_gt
    hf.isNormalizedAnalytic.differentiableOn hf.isNormalizedAnalytic.map_zero
    (starlike_hadamardProd_log_mul_qDeriv hf hq)
    (fun w hw ↦ by
      rw [deriv_hadamardProd_log_mul_qDeriv hf hq hw]
      exact re_deriv_div_qDeriv_gt hf hq hw)
    hz hz0

end Theorems36And37

end Papers.arxiv_2605_18412
