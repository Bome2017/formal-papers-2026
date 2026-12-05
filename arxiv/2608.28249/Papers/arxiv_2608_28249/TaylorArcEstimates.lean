module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dymowski, "Lattice points in
   high-dimensional $\ell^q$ balls with small radii", arXiv:2608.28249,
   https://arxiv.org/abs/2608.28249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28249.LagrangeCoefficients
public import Papers.arxiv_2608_28249.SaddlePointExistence

import PaperLib.Analysis.Complex.PolarAsymptotics.Basic
import PaperLib.Combinatorics.Analytic.Hayman
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Taylor Expansion and Circular-Arc Estimates for the Saddle-Point Phase

Links the canonical saddle point `saddlePoint q α` to the Lagrange-inverted analytic branch
`invHq q (α : ℂ)` on `(0, 1 / 32)`, defines the logarithmic phase
`fq q α z = log (h_q z) - α * log z` and its polar real/imaginary projections `ψq` and `φq`,
establishes uniform Cauchy derivative bounds, quadratic circular-arc Taylor approximations
(`eq:ftay`), and proves minor-arc exponential decay (`eq:W2bound`).

## Main declarations

- `Papers.arxiv_2608_28249.saddlePoint_eq_invHq_re`,
  `Papers.arxiv_2608_28249.saddlePoint_ofReal_eq_invHq`,
  `Papers.arxiv_2608_28249.abs_saddlePoint_sub_half_le`,
  `Papers.arxiv_2608_28249.saddlePoint_bounds_of_pos`: identification of `saddlePoint q α`
  with `invHq q α` and first-order bounds.
- `Papers.arxiv_2608_28249.fq`, `Papers.arxiv_2608_28249.fq_analyticOnNhd`,
  `Papers.arxiv_2608_28249.cexp_nat_mul_fq`, `Papers.arxiv_2608_28249.deriv_fq_saddlePoint`,
  `Papers.arxiv_2608_28249.deriv_deriv_fq_saddlePoint_bounds`,
  `Papers.arxiv_2608_28249.norm_iteratedDeriv_three_fq_le`,
  `Papers.arxiv_2608_28249.fq_arc_taylor`: complex phase function, derivative bounds, and
  arc Taylor expansion.
- `Papers.arxiv_2608_28249.φq`, `Papers.arxiv_2608_28249.ψq`,
  `Papers.arxiv_2608_28249.norm_iteratedDeriv_three_fq_circle_le`,
  `Papers.arxiv_2608_28249.abs_φq_le`, `Papers.arxiv_2608_28249.ψq_bounds`: polar phase
  bounds on the major arc `|θ| ≤ 1 / 16`.
- `Papers.arxiv_2608_28249.cos_le_one_sub_sq_div_twenty`,
  `Papers.arxiv_2608_28249.norm_one_add_two_mul_le`,
  `Papers.arxiv_2608_28249.norm_hq_div_evalAt_le_exp`,
  `Papers.arxiv_2608_28249.deltaArc`, `Papers.arxiv_2608_28249.c2Const`,
  `Papers.arxiv_2608_28249.norm_hq_div_evalAt_saddlePoint_le_exp`: minor-arc decay estimates.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.28249`), Section 3
(lines 346–378 and 427–502): `\label{eq:fdefi}`, and the major-arc /
minor-arc estimates for `W_1, W_2, V_1, V_2`.

## Formalization Notes

None in this module; formalized under standard Lean axioms.
-/

public section

open Filter Finset Metric Set Topology
open scoped BigOperators PowerSeries Real

namespace Papers.arxiv_2608_28249

/-! ### 1. Saddle-Point Link and First-Order Bounds -/

section SaddlePointLink

/-- Identification `saddlePoint q α = (invHq q α).re` for `2 ≤ q` and `0 < α < 1 / 32`. -/
theorem saddlePoint_eq_invHq_re {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1 / 32) : saddlePoint q α = (invHq q (α : ℂ)).re := by
  have hmem := invHq_ofReal_re_mem_Ioo hq2 hα0 hα1
  have htm := tiltedMean_invHq_re_eq hq2 hα0 hα1
  exact (saddlePoint_eq_of_tiltedMean_eq (by omega : 1 ≤ q)
    ⟨hmem.1, hmem.2.trans (by norm_num)⟩ htm).symm

/-- Complex identification `(saddlePoint q α : ℂ) = invHq q α` for `2 ≤ q` and
`0 < α < 1 / 32`. -/
theorem saddlePoint_ofReal_eq_invHq {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1 / 32) : (saddlePoint q α : ℂ) = invHq q (α : ℂ) := by
  have him := invHq_ofReal_im_eq_zero hq2 (by rw [abs_of_pos hα0]; exact hα1)
  exact Complex.ext (by simp [saddlePoint_eq_invHq_re hq2 hα0 hα1]) (by simp [him])

/-- First-order approximation `|saddlePoint q α - α / 2| ≤ 3072 * α ^ 2` for `2 ≤ q` and
`0 < α ≤ 1 / 128`. -/
theorem abs_saddlePoint_sub_half_le {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / 128) : |saddlePoint q α - α / 2| ≤ 3072 * α ^ 2 := by
  rw [saddlePoint_eq_invHq_re hq2 hα0 (hα1.trans_lt (by norm_num))]
  have hαc : ‖(α : ℂ)‖ ≤ 1 / 128 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hα0.le]
  have hle := norm_invHq_sub_half_le hq2 hαc
  rw [Complex.norm_real, Real.norm_of_nonneg hα0.le] at hle
  have hre : |(invHq q (α : ℂ)).re - α / 2| ≤ ‖invHq q (α : ℂ) - (α : ℂ) / 2‖ := by
    simpa using Complex.abs_re_le_norm (invHq q (α : ℂ) - (α : ℂ) / 2)
  exact hre.trans hle

/-- Comparison bounds `α / 4 < saddlePoint q α < α < 1 / 4` for `2 ≤ q` and
`0 < α ≤ 1 / 128`. -/
theorem saddlePoint_bounds_of_pos {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / 128) :
    α / 4 < saddlePoint q α ∧ saddlePoint q α < α ∧ α < 1 / 4 := by
  rw [saddlePoint_eq_invHq_re hq2 hα0 (hα1.trans_lt (by norm_num))]
  exact invHq_bounds_of_pos hq2 hα0 hα1

end SaddlePointLink

/-! ### 2. Logarithmic Phase `fq`, Critical Point, and Derivative Estimates -/

section PhaseFunction

/-- Logarithmic phase function $f_q(z) = \log(h_q(z)) - \alpha \log z$ (`eq:fdefi`). -/
noncomputable def fq (q : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  Complex.log (hq q z) - (α : ℂ) * Complex.log z

/-- Definitional unfolding of `fq`. -/
theorem fq_def (q : ℕ) (α : ℝ) (z : ℂ) :
    fq q α z = Complex.log (hq q z) - (α : ℂ) * Complex.log z := by
  rfl

private lemma hq_mem_slitPlane {q : ℕ} (hq2 : 2 ≤ q) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    hq q z ∈ Complex.slitPlane := by
  have hsub := norm_hq_sub_one_le hq2 hz
  have hre : 0 < (hq q z).re := by
    have h1 : (1 - hq q z).re ≤ ‖1 - hq q z‖ := Complex.re_le_norm _
    rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at h1
    linarith
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)

private lemma analyticOnNhd_log_hq {q : ℕ} (hq2 : 2 ≤ q) :
    AnalyticOnNhd ℂ (fun z ↦ Complex.log (hq q z)) (Metric.ball (0 : ℂ) (1 / 8)) := by
  have hsub : Metric.ball (0 : ℂ) (1 / 8) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (by norm_num)
  exact ((hq_analyticOnNhd q).mono hsub).clog fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hq_mem_slitPlane hq2 hz.le

/-- Complex analyticity of `fq q α` on `Metric.ball 0 (1 / 8) ∩ Complex.slitPlane`. -/
theorem fq_analyticOnNhd {q : ℕ} (hq2 : 2 ≤ q) (α : ℝ) :
    AnalyticOnNhd ℂ (fq q α) (Metric.ball (0 : ℂ) (1 / 8) ∩ Complex.slitPlane) := by
  intro z hz
  have h1 : AnalyticAt ℂ (fun w ↦ Complex.log (hq q w)) z :=
    analyticOnNhd_log_hq hq2 z hz.1
  have h2 : AnalyticAt ℂ (fun w ↦ (α : ℂ) * Complex.log w) z :=
    analyticAt_const.mul (analyticAt_clog hz.2)
  have hsub : fq q α = fun w ↦ Complex.log (hq q w) - (α : ℂ) * Complex.log w :=
    funext (fq_def q α)
  rw [hsub]
  exact h1.sub h2

/-- Exponential identity `exp (d * fq q α z) = hq q z ^ d / z ^ n` when `α = n / d`,
`0 < d`, `‖z‖ ≤ 1 / 8`, and `z ∈ Complex.slitPlane` (`eq:fdefi`). -/
theorem cexp_nat_mul_fq {d q n : ℕ} {α : ℝ} (hα : α = (n : ℝ) / d) (hd : 0 < d)
    {z : ℂ} (hz1 : ‖z‖ ≤ 1 / 8) (hz_sp : z ∈ Complex.slitPlane) (hq2 : 2 ≤ q) :
    Complex.exp ((d : ℂ) * fq q α z) = hq q z ^ d / z ^ n := by
  have hz0 : z ≠ 0 := ne_of_mem_of_not_mem hz_sp Complex.zero_notMem_slitPlane
  have hq0 : hq q z ≠ 0 := hq_ne_zero_of_norm_le_eighth hq2 hz1
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdn : (d : ℂ) * (α : ℂ) = (n : ℂ) := by
    rw [hα]
    push_cast
    field_simp [hd0]
  rw [fq_def, mul_sub, ← mul_assoc, hdn, Complex.exp_sub, Complex.exp_nat_mul,
    Complex.exp_nat_mul, Complex.exp_log hq0, Complex.exp_log hz0]

private lemma analyticOnNhd_logDeriv_hq {q : ℕ} (hq2 : 2 ≤ q) :
    AnalyticOnNhd ℂ (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (Metric.ball (0 : ℂ) (1 / 8)) := by
  have hsub : Metric.ball (0 : ℂ) (1 / 8) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (by norm_num)
  intro ζ hζ
  have hζn : ‖ζ‖ ≤ 1 / 8 := by
    rw [Metric.mem_ball, dist_zero_right] at hζ
    exact hζ.le
  exact ((hq_analyticOnNhd q).deriv ζ (hsub hζ)).div (hq_analyticOnNhd q ζ (hsub hζ))
    (hq_ne_zero_of_norm_le_eighth hq2 hζn)

private lemma norm_logDeriv_hq_le {q : ℕ} (hq2 : 2 ≤ q) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 16) :
    ‖deriv (hq q) ζ / hq q ζ‖ ≤ 3 := by
  rw [norm_div]
  have hnum := norm_deriv_hq_le hq2 hζ
  have hden := norm_hq_ge_of_norm_le hq2 hζ
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- First derivative of `fq q α` on `Metric.ball 0 (1 / 8) ∩ Complex.slitPlane`. -/
theorem deriv_fq_eq {q : ℕ} (hq2 : 2 ≤ q) (α : ℝ) {z : ℂ}
    (hz1 : z ∈ Metric.ball (0 : ℂ) (1 / 8)) (hz2 : z ∈ Complex.slitPlane) :
    deriv (fq q α) z = deriv (hq q) z / hq q z - (α : ℂ) / z := by
  have h_hq : HasDerivAt (hq q) (deriv (hq q) z) z :=
    (hq_analyticOnNhd q z (Metric.ball_subset_ball (by norm_num) hz1)).differentiableAt.hasDerivAt
  have hzn : ‖z‖ ≤ 1 / 8 := by
    rw [Metric.mem_ball, dist_zero_right] at hz1
    exact hz1.le
  have h_log_hq := h_hq.clog (hq_mem_slitPlane hq2 hzn)
  have h_log_z := (Complex.hasDerivAt_log hz2).const_mul (α : ℂ)
  have h_fq : HasDerivAt (fq q α) (deriv (hq q) z / hq q z - (α : ℂ) / z) z := by
    have heq : (fun w ↦ Complex.log (hq q w) - (α : ℂ) * Complex.log w) = fq q α :=
      (funext (fq_def q α)).symm
    rw [← heq]
    exact (h_log_hq.sub h_log_z).congr_deriv (by simp only [div_eq_mul_inv])
  exact h_fq.deriv

/-- Critical-point condition `deriv (fq q α) (saddlePoint q α) = 0` for `2 ≤ q` and
`0 < α ≤ 1 / 128`. -/
theorem deriv_fq_saddlePoint {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / 128) : deriv (fq q α) (saddlePoint q α : ℂ) = 0 := by
  obtain ⟨hr_lo, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα1
  have hr0 : 0 < saddlePoint q α := by linarith
  have hr_ball : (saddlePoint q α : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 8) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    linarith
  have hr_sp : (saddlePoint q α : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr hr0
  rw [deriv_fq_eq hq2 α hr_ball hr_sp]
  have hsp := hq_saddlePoint_complex_eq (by omega : 1 ≤ q) hα0
  have hrc : (saddlePoint q α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  rw [sub_eq_zero, ← hsp]
  field_simp [hrc]

private lemma norm_inv_factorial_mul_iteratedDeriv_logDeriv_hq_le {q : ℕ} (hq2 : 2 ≤ q)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 64) (n : ℕ) :
    ‖(n.factorial : ℂ)⁻¹ *
      iteratedDeriv n (fun ζ ↦ deriv (hq q) ζ / hq q ζ) w‖ ≤ 3 * (32 : ℝ) ^ n := by
  have han : AnalyticOnNhd ℂ (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (Metric.ball w (3 / 64)) := by
    intro ζ hζ
    have hζ8 : ζ ∈ Metric.ball (0 : ℂ) (1 / 8) := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hζ
      calc
        ‖ζ‖ = ‖(ζ - w) + w‖ := by ring_nf
        _ ≤ ‖ζ - w‖ + ‖w‖ := norm_add_le _ _
        _ < 3 / 64 + 1 / 64 := add_lt_add_of_lt_of_le hζ hw
        _ < 1 / 8 := by norm_num
    exact analyticOnNhd_logDeriv_hq hq2 ζ hζ8
  have hsph : ∀ ζ ∈ Metric.sphere w (1 / 32), ‖deriv (hq q) ζ / hq q ζ‖ ≤ 3 := by
    intro ζ hζ
    rw [Metric.mem_sphere, dist_eq_norm] at hζ
    have hζ16 : ‖ζ‖ ≤ 1 / 16 := by
      calc
        ‖ζ‖ = ‖(ζ - w) + w‖ := by ring_nf
        _ ≤ ‖ζ - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 1 / 32 + 1 / 64 := by linarith
        _ ≤ 1 / 16 := by norm_num
    exact norm_logDeriv_hq_le hq2 hζ16
  have hcauchy := Complex.norm_inv_factorial_mul_iteratedDeriv_le (c := w)
    (r := 1 / 32) (R := 3 / 64) (M := 3) n (by norm_num) (by norm_num) han hsph
  simpa only [one_div, inv_inv] using hcauchy

/-- Uniform Cauchy bound `‖deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) w‖ ≤ 96` for `2 ≤ q`
and `‖w‖ ≤ 1 / 64`. -/
theorem norm_deriv_logDeriv_hq_le {q : ℕ} (hq2 : 2 ≤ q) {w : ℂ} (hw : ‖w‖ ≤ 1 / 64) :
    ‖deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) w‖ ≤ 96 := by
  have h1 := norm_inv_factorial_mul_iteratedDeriv_logDeriv_hq_le hq2 hw 1
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one, pow_one] at h1
  linarith

/-- Uniform Cauchy bound `‖iteratedDeriv 2 (fun ζ ↦ deriv (hq q) ζ / hq q ζ) w‖ ≤ 6144`
for `2 ≤ q` and `‖w‖ ≤ 1 / 64`. -/
theorem norm_iteratedDeriv_two_logDeriv_hq_le {q : ℕ} (hq2 : 2 ≤ q) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / 64) :
    ‖iteratedDeriv 2 (fun ζ ↦ deriv (hq q) ζ / hq q ζ) w‖ ≤ 6144 := by
  have h2 := norm_inv_factorial_mul_iteratedDeriv_logDeriv_hq_le hq2 hw 2
  norm_num [Nat.factorial] at h2
  linarith

/-- Second derivative formula for `fq q α` on `Metric.ball 0 (1 / 8) ∩ Complex.slitPlane`. -/
theorem deriv_deriv_fq_eq {q : ℕ} (hq2 : 2 ≤ q) (α : ℝ) {z : ℂ}
    (hz1 : z ∈ Metric.ball (0 : ℂ) (1 / 8)) (hz2 : z ∈ Complex.slitPlane) :
    deriv (deriv (fq q α)) z =
      (α : ℂ) / z ^ 2 + deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) z := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) (1 / 8) ∩ Complex.slitPlane) :=
    Metric.isOpen_ball.inter Complex.isOpen_slitPlane
  have hev : deriv (fq q α) =ᶠ[𝓝 z] fun ζ ↦ deriv (hq q) ζ / hq q ζ - (α : ℂ) / ζ :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨hz1, hz2⟩) fun ζ hζ ↦
      deriv_fq_eq hq2 α hζ.1 hζ.2
  have hz0 : z ≠ 0 := ne_of_mem_of_not_mem hz2 Complex.zero_notMem_slitPlane
  have hL : HasDerivAt (fun ζ ↦ deriv (hq q) ζ / hq q ζ)
      (deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) z) z :=
    (analyticOnNhd_logDeriv_hq hq2 z hz1).differentiableAt.hasDerivAt
  have hinv : HasDerivAt (fun ζ : ℂ ↦ (α : ℂ) / ζ) (-(α : ℂ) / z ^ 2) z := by
    have h1 := (hasDerivAt_inv hz0).const_mul (α : ℂ)
    exact (h1.congr_deriv (by simp only [div_eq_mul_inv]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ζ ↦ by simp [div_eq_mul_inv])
  have hsub : HasDerivAt (fun ζ ↦ deriv (hq q) ζ / hq q ζ - (α : ℂ) / ζ)
      (deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) z - -(α : ℂ) / z ^ 2) z :=
    hL.sub hinv
  rw [hev.deriv_eq, hsub.deriv]
  ring

private lemma im_iteratedDeriv_logDeriv_hq_eq_zero {q : ℕ} (hq2 : 2 ≤ q) (k : ℕ)
    {r : ℝ} (hr : r ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 / 8)) :
    (iteratedDeriv k (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ)).im = 0 := by
  refine PowerSeries.im_iteratedDeriv_ofReal_eq_zero (analyticOnNhd_logDeriv_hq hq2) ?_ k hr
  intro x hx
  have hx1 : |x| < 1 := (abs_lt.mpr hx).trans (by norm_num)
  have hx_norm : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx1
  have hd : deriv (hq q) (x : ℂ) = (((d⁄dX (hqSeries q)).evalAt x : ℝ) : ℂ) := by
    rw [(hasDerivAt_hq q hx_norm).deriv, PowerSeries.evalAt_complex_ofReal]
  have hv : hq q (x : ℂ) = (((hqSeries q).evalAt x : ℝ) : ℂ) := by
    rw [hq_def, PowerSeries.evalAt_complex_ofReal]
  rw [hd, hv, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Reality and bounds `1 / (2 * α) < f''(r).re < 5 / α` at `r = saddlePoint q α` for `2 ≤ q`
and `0 < α ≤ (1 / 64) ^ 3`. -/
theorem deriv_deriv_fq_saddlePoint_bounds {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ (1 / 64) ^ 3) :
    (deriv (deriv (fq q α)) (saddlePoint q α : ℂ)).im = 0 ∧
      1 / (2 * α) < (deriv (deriv (fq q α)) (saddlePoint q α : ℂ)).re ∧
      (deriv (deriv (fq q α)) (saddlePoint q α : ℂ)).re < 5 / α := by
  have hα128 : α ≤ 1 / 128 := hα1.trans (by norm_num)
  obtain ⟨hr_lo, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα128
  set r := saddlePoint q α
  have hr0 : 0 < r := by linarith
  have hr64 : ‖(r : ℂ)‖ ≤ 1 / 64 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr_hi.le.trans (hα1.trans (by norm_num))
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 8) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    linarith [hα128]
  have hr_sp : (r : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hr0
  have heq := deriv_deriv_fq_eq hq2 α hr_ball hr_sp
  have hL_im : (deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ)).im = 0 := by
    rw [← iteratedDeriv_one]
    exact im_iteratedDeriv_logDeriv_hq_eq_zero hq2 1 ⟨by linarith, by linarith⟩
  have him : (deriv (deriv (fq q α)) (r : ℂ)).im = 0 := by
    rw [heq, Complex.add_im, hL_im, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_im]
  have hre_eq : (deriv (deriv (fq q α)) (r : ℂ)).re =
      α / r ^ 2 + (deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ)).re := by
    rw [heq, Complex.add_re, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
  have hL_bd : |(deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ)).re| ≤ 96 :=
    (Complex.abs_re_le_norm _).trans (norm_deriv_logDeriv_hq_le hq2 hr64)
  have hL_abs := abs_le.mp hL_bd
  have hlo : 1 / (2 * α) < α / r ^ 2 + (deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ)).re := by
    have hr_sq : r ^ 2 < α ^ 2 := sq_lt_sq' (by linarith) hr_hi
    have h1 : 1 / α < α / r ^ 2 := by
      rw [div_lt_div_iff₀ hα0 (sq_pos_of_pos hr0)]
      nlinarith
    have h96 : (96 : ℝ) < 1 / (2 * α) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have h12 : 1 / α - 1 / (2 * α) = 1 / (2 * α) := by
      field_simp [hα0.ne']
      ring
    linarith
  have hhalf := abs_saddlePoint_sub_half_le hq2 hα0 hα128
  have h3072 : 3072 * α ^ 2 ≤ (3 / 256) * α := by
    have h1 : 3072 * α ≤ 3 / 256 := by linarith
    nlinarith
  have hr_ge : (125 / 256 : ℝ) * α ≤ r := by linarith [(abs_le.mp hhalf).1]
  have hr_sq_ge : ((125 / 256 : ℝ) * α) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (by positivity) hr_ge 2
  have hdiv_le : α / r ^ 2 ≤ (65536 / 15625 : ℝ) / α := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hr0) hα0]
    nlinarith
  have hhi : α / r ^ 2 + (deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ)).re < 5 / α := by
    have h96_lt : (96 : ℝ) < (1 / 2 : ℝ) / α := by
      rw [lt_div_iff₀ hα0]
      nlinarith
    have hsum : (65536 / 15625 : ℝ) / α + (1 / 2 : ℝ) / α < 5 / α := by
      rw [← add_div]
      exact div_lt_div_of_pos_right (by norm_num) hα0
    linarith
  exact ⟨him, hre_eq ▸ hlo, hre_eq ▸ hhi⟩

/-- Scaled second-derivative bounds `n / 32 < d * r^2 * f''(r).re < 5 * n` when `α = n / d`,
`0 < n`, `0 < d`, and `α ≤ (1 / 64) ^ 3`. -/
theorem mul_sq_saddlePoint_mul_deriv_deriv_fq_bounds {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 0 < n)
    (hd : 0 < d) {α : ℝ} (hα : α = (n : ℝ) / d) (hα1 : α ≤ (1 / 64) ^ 3) :
    (n : ℝ) / 32 < (d : ℝ) * saddlePoint q α ^ 2 *
      (deriv (deriv (fq q α)) (saddlePoint q α : ℂ)).re ∧
    (d : ℝ) * saddlePoint q α ^ 2 *
      (deriv (deriv (fq q α)) (saddlePoint q α : ℂ)).re < 5 * (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hα0 : 0 < α := by rw [hα]; positivity
  have hα128 : α ≤ 1 / 128 := hα1.trans (by norm_num)
  obtain ⟨hr_lo, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα128
  obtain ⟨_, hf_lo, hf_hi⟩ := deriv_deriv_fq_saddlePoint_bounds hq2 hα0 hα1
  have hdn : (d : ℝ) * α = (n : ℝ) := by rw [hα]; field_simp [hd0.ne']
  have hsq_lo : (α / 4) ^ 2 < saddlePoint q α ^ 2 := sq_lt_sq' (by linarith) hr_lo
  have hsq_hi : saddlePoint q α ^ 2 < α ^ 2 := sq_lt_sq' (by linarith) hr_hi
  have hdsq_pos : 0 < (d : ℝ) * saddlePoint q α ^ 2 := by
    have hr0 : 0 < saddlePoint q α := by linarith
    positivity
  have hlo : (n : ℝ) / 32 < (d : ℝ) * saddlePoint q α ^ 2 *
      (deriv (deriv (fq q α)) (saddlePoint q α : ℂ)).re := by
    calc
      (n : ℝ) / 32 = (d : ℝ) * (α / 4) ^ 2 * (1 / (2 * α)) := by
        rw [← hdn]; field_simp [hα0.ne']; ring
      _ < (d : ℝ) * saddlePoint q α ^ 2 * (1 / (2 * α)) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq_lo hd0) (by positivity)
      _ < (d : ℝ) * saddlePoint q α ^ 2 *
          (deriv (deriv (fq q α)) (saddlePoint q α : ℂ)).re :=
        mul_lt_mul_of_pos_left hf_lo hdsq_pos
  have hhi : (d : ℝ) * saddlePoint q α ^ 2 *
      (deriv (deriv (fq q α)) (saddlePoint q α : ℂ)).re < 5 * (n : ℝ) := by
    calc
      (d : ℝ) * saddlePoint q α ^ 2 *
          (deriv (deriv (fq q α)) (saddlePoint q α : ℂ)).re
        < (d : ℝ) * saddlePoint q α ^ 2 * (5 / α) :=
          mul_lt_mul_of_pos_left hf_hi hdsq_pos
      _ < (d : ℝ) * α ^ 2 * (5 / α) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq_hi hd0) (by positivity)
      _ = 5 * (n : ℝ) := by rw [← hdn]; field_simp [hα0.ne']
  exact ⟨hlo, hhi⟩

private lemma iteratedDeriv_three_fq_eq {q : ℕ} (hq2 : 2 ≤ q) (α : ℝ) {z : ℂ}
    (hz1 : z ∈ Metric.ball (0 : ℂ) (1 / 8)) (hz2 : z ∈ Complex.slitPlane) :
    iteratedDeriv 3 (fq q α) z =
      iteratedDeriv 2 (fun ζ ↦ deriv (hq q) ζ / hq q ζ) z - 2 * (α : ℂ) / z ^ 3 := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) (1 / 8) ∩ Complex.slitPlane) :=
    Metric.isOpen_ball.inter Complex.isOpen_slitPlane
  have hev : deriv (deriv (fq q α)) =ᶠ[𝓝 z]
      fun ζ ↦ (α : ℂ) / ζ ^ 2 + deriv (fun w ↦ deriv (hq q) w / hq q w) ζ :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨hz1, hz2⟩) fun ζ hζ ↦
      deriv_deriv_fq_eq hq2 α hζ.1 hζ.2
  have hz0 : z ≠ 0 := ne_of_mem_of_not_mem hz2 Complex.zero_notMem_slitPlane
  have hL : HasDerivAt (deriv (fun w ↦ deriv (hq q) w / hq q w))
      (iteratedDeriv 2 (fun w ↦ deriv (hq q) w / hq q w) z) z := by
    have hL1 := ((analyticOnNhd_logDeriv_hq hq2).deriv z hz1).differentiableAt.hasDerivAt
    rwa [show deriv (deriv (fun w ↦ deriv (hq q) w / hq q w)) z =
        iteratedDeriv 2 (fun w ↦ deriv (hq q) w / hq q w) z by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at hL1
  have hpow : HasDerivAt (fun ζ : ℂ ↦ (α : ℂ) / ζ ^ 2) (-2 * (α : ℂ) / z ^ 3) z := by
    have hp2 : HasDerivAt (fun ζ : ℂ ↦ ζ ^ 2) (2 * z ^ 1) z := by simpa using hasDerivAt_pow 2 z
    have h1 := (hp2.inv (pow_ne_zero 2 hz0)).const_mul (α : ℂ)
    exact (h1.congr_deriv (by field_simp [hz0])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ζ ↦ by simp [div_eq_mul_inv])
  have hadd : HasDerivAt
      (fun ζ ↦ (α : ℂ) / ζ ^ 2 + deriv (fun w ↦ deriv (hq q) w / hq q w) ζ)
      (-2 * (α : ℂ) / z ^ 3 + iteratedDeriv 2 (fun w ↦ deriv (hq q) w / hq q w) z) z :=
    hpow.add hL
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hadd.deriv]
  ring

private lemma norm_iteratedDeriv_three_fq_le_of_bounds {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ (1 / 64) ^ 3) {w : ℂ} (hw1 : ‖w‖ ≤ 1 / 64)
    (hw2 : α / 8 ≤ ‖w‖) (hw_sp : w ∈ Complex.slitPlane) :
    ‖iteratedDeriv 3 (fq q α) w‖ ≤ 1100 / α ^ 2 := by
  have hw_ball : w ∈ Metric.ball (0 : ℂ) (1 / 8) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  rw [iteratedDeriv_three_fq_eq hq2 α hw_ball hw_sp, sub_eq_add_neg]
  have hL2 := norm_iteratedDeriv_two_logDeriv_hq_le hq2 hw1
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw2
  have hterm2 : ‖-(2 * (α : ℂ) / w ^ 3)‖ ≤ 1024 / α ^ 2 := by
    rw [norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hα0.le]
    have hpow : (α / 8) ^ 3 ≤ ‖w‖ ^ 3 := pow_le_pow_left₀ (by positivity) hw2 3
    rw [div_le_div_iff₀ (pow_pos hw_pos 3) (sq_pos_of_pos hα0)]
    have hcub : α ^ 3 / 512 ≤ ‖w‖ ^ 3 := by linarith [show (α / 8) ^ 3 = α ^ 3 / 512 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hcub (by positivity : 0 ≤ (1024 : ℝ))]
  have h6144 : (6144 : ℝ) ≤ 76 / α ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hα0)]
    have hα2 : α ^ 2 ≤ ((1 / 64 : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ hα0.le hα1 2
    nlinarith
  calc
    ‖iteratedDeriv 2 (fun ζ ↦ deriv (hq q) ζ / hq q ζ) w + -(2 * (α : ℂ) / w ^ 3)‖
      ≤ ‖iteratedDeriv 2 (fun ζ ↦ deriv (hq q) ζ / hq q ζ) w‖ +
        ‖-(2 * (α : ℂ) / w ^ 3)‖ := norm_add_le _ _
    _ ≤ 6144 + 1024 / α ^ 2 := add_le_add hL2 hterm2
    _ ≤ 76 / α ^ 2 + 1024 / α ^ 2 := add_le_add h6144 le_rfl
    _ = 1100 / α ^ 2 := by ring

/-- Third-derivative arc bound `‖iteratedDeriv 3 (fq q α) (r * exp (I * θ))‖ ≤ 200 / α ^ 2`
for `2 ≤ q`, `0 < α ≤ (1 / 64) ^ 3`, `r = saddlePoint q α`, and `|θ| ≤ 1 / 16`. -/
theorem norm_iteratedDeriv_three_fq_le {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ (1 / 64) ^ 3) {θ : ℝ} (hθ : |θ| ≤ 1 / 16) :
    ‖iteratedDeriv 3 (fq q α)
      ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ 200 / α ^ 2 := by
  have hα128 : α ≤ 1 / 128 := hα1.trans (by norm_num)
  obtain ⟨hr_lo, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα128
  set r := saddlePoint q α
  have hr0 : 0 < r := by linarith
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hzn : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) (1 / 8) := by
    rw [Metric.mem_ball, dist_zero_right, hzn]
    linarith [hα128]
  have hcos : 0 < Real.cos θ := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [(abs_le.mp hθ).1, Real.two_le_pi]
    · linarith [(abs_le.mp hθ).2, Real.two_le_pi]
  have hz_re : z.re = r * Real.cos θ := by
    dsimp only [z]
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hz_sp : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hz_re]; exact mul_pos hr0 hcos))
  rw [iteratedDeriv_three_fq_eq hq2 α hz_ball hz_sp, sub_eq_add_neg]
  have hL2 := norm_iteratedDeriv_two_logDeriv_hq_le hq2
    (by rw [hzn]; exact hr_hi.le.trans (hα1.trans (by norm_num)))
  have hterm2 : ‖-(2 * (α : ℂ) / z ^ 3)‖ ≤ 128 / α ^ 2 := by
    rw [norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hα0.le, hzn]
    have hpow : (α / 4) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hr_lo.le 3
    rw [div_le_div_iff₀ (pow_pos hr0 3) (sq_pos_of_pos hα0)]
    have hcub : α ^ 3 / 64 ≤ r ^ 3 := by linarith [show (α / 4) ^ 3 = α ^ 3 / 64 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hcub (by positivity : 0 ≤ (128 : ℝ))]
  have h6144 : (6144 : ℝ) ≤ 72 / α ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hα0)]
    have hα2 : α ^ 2 ≤ ((1 / 64 : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ hα0.le hα1 2
    nlinarith
  calc
    ‖iteratedDeriv 2 (fun ζ ↦ deriv (hq q) ζ / hq q ζ) z + -(2 * (α : ℂ) / z ^ 3)‖
      ≤ ‖iteratedDeriv 2 (fun ζ ↦ deriv (hq q) ζ / hq q ζ) z‖ +
        ‖-(2 * (α : ℂ) / z ^ 3)‖ := norm_add_le _ _
    _ ≤ 6144 + 128 / α ^ 2 := add_le_add hL2 hterm2
    _ ≤ 72 / α ^ 2 + 128 / α ^ 2 := add_le_add h6144 le_rfl
    _ = 200 / α ^ 2 := by ring

private lemma norm_sub_quad_of_hasDerivAt {f f₁ f₂ f₃ : ℝ → ℂ} {M : ℝ}
    (hf0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f₁ t) t)
    (hf1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t)
    (hf2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ t) t)
    (hM : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖f₃ t‖ ≤ M) :
    ‖f 1 - (f 0 + f₁ 0 + f₂ 0 / 2)‖ ≤ M / 2 := by
  let G : ℝ → ℂ := fun t ↦
    f t + (1 - (t : ℂ)) * f₁ t + ((1 - (t : ℂ)) ^ 2 / 2) * f₂ t
  have hG : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt G (((1 - (t : ℂ)) ^ 2 / 2) * f₃ t) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have h1t : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ)) (-1) t := by
      simpa only [zero_sub, Complex.ofReal_one] using
        (hasDerivAt_id' t).ofReal_comp.const_sub (1 : ℂ)
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) * f₁ s)
        (-f₁ t + (1 - (t : ℂ)) * f₂ t) t :=
      (h1t.mul (hf1 t ht)).congr_deriv (by ring)
    have hd2_l : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) ^ 2 / 2) (-(1 - (t : ℂ))) t :=
      ((h1t.pow 2).div_const 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ ((1 - (s : ℂ)) ^ 2 / 2) * f₂ s)
        (-(1 - (t : ℂ)) * f₂ t + ((1 - (t : ℂ)) ^ 2 / 2) * f₃ t) t :=
      (hd2_l.mul (hf2 t ht)).congr_deriv (by ring)
    exact (((hf0 t ht).add hd1).add hd2).hasDerivWithinAt.congr_deriv (by ring)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hG (C := M / 2) fun t ht ↦ by
    have h1t_le : |1 - t| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
      linarith [ht.1]
    have h1t_sq : ‖((1 - (t : ℂ)) ^ 2 / 2)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have : |1 - t| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1t_le 2
      linarith
    rw [norm_mul]
    calc
      ‖((1 - (t : ℂ)) ^ 2 / 2)‖ * ‖f₃ t‖ ≤ (1 / 2) * M :=
        mul_le_mul h1t_sq (hM t ht) (norm_nonneg _) (by positivity)
      _ = M / 2 := by ring
  have hG1 : G 1 = f 1 := by simp [G]
  have hG0 : G 0 = f 0 + f₁ 0 + f₂ 0 / 2 := by simp [G]; ring
  rwa [hG1, hG0] at hmvt

/-- Complex circular-arc Taylor expansion (`eq:ftay`): along `z = r * exp (I * θ)` with
`r = saddlePoint q α`, `|θ| ≤ 1 / 16`, and `0 < α ≤ (1 / 64) ^ 3`,
`‖fq q α z - (fq q α r + deriv (deriv (fq q α)) r / 2 * (z - r) ^ 2)‖ ≤ C / α ^ 2 * ‖z - r‖ ^ 3`. -/
theorem fq_arc_taylor :
    ∃ C > 0, ∀ q, 2 ≤ q → ∀ α, 0 < α → α ≤ (1 / 64) ^ 3 → ∀ θ : ℝ, |θ| ≤ 1 / 16 →
      let r := saddlePoint q α
      let z := (r : ℂ) * Complex.exp (Complex.I * θ)
      ‖fq q α z - (fq q α (r : ℂ) +
        deriv (deriv (fq q α)) (r : ℂ) / 2 * (z - (r : ℂ)) ^ 2)‖ ≤
          C / α ^ 2 * ‖z - (r : ℂ)‖ ^ 3 := by
  refine ⟨550, by norm_num, fun q hq2 α hα0 hα1 θ hθ ↦ ?_⟩
  intro r z
  have hα128 : α ≤ 1 / 128 := hα1.trans (by norm_num)
  obtain ⟨hr_lo, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα128
  have hr0 : 0 < r := by linarith
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
    have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hθ_sq : θ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
    linarith
  let u : ℂ := z - (r : ℂ)
  let w : ℝ → ℂ := fun t ↦ (r : ℂ) + (t : ℂ) * u
  have hw_re : ∀ t ∈ Set.Icc (0 : ℝ) 1, r / 2 ≤ (w t).re := fun t ht ↦ by
    have hz_re : z.re = r * Real.cos θ := by
      dsimp only [z]
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have hw_eq : (w t).re = r * (1 - t + t * Real.cos θ) := by
      dsimp only [w, u]
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rw [hz_re]; ring
    rw [hw_eq]
    have h1 : (1 / 2 : ℝ) ≤ 1 - t + t * Real.cos θ := by
      have hmul : t * (1 / 2 : ℝ) ≤ t * Real.cos θ := mul_le_mul_of_nonneg_left hcos_ge ht.1
      linarith [ht.2]
    nlinarith
  have hw_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w t‖ ≤ r := fun t ht ↦ by
    have hw_eq : w t = ((1 - t : ℝ) : ℂ) * (r : ℂ) + (t : ℂ) * z := by
      dsimp only [w, u]; push_cast; ring
    have hzn : ‖z‖ = r := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    rw [hw_eq]
    calc
      ‖((1 - t : ℝ) : ℂ) * (r : ℂ) + (t : ℂ) * z‖
        ≤ ‖((1 - t : ℝ) : ℂ) * (r : ℂ)‖ + ‖(t : ℂ) * z‖ := norm_add_le _ _
      _ = (1 - t) * r + t * r := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg hr0.le,
          Real.norm_of_nonneg ht.1, hzn]
      _ = r := by ring
  have hw_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      w t ∈ Metric.ball (0 : ℂ) (1 / 8) ∩ Complex.slitPlane := fun t ht ↦ by
    refine ⟨?_, Complex.mem_slitPlane_iff.mpr
      (Or.inl (lt_of_lt_of_le (by positivity) (hw_re t ht)))⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (hw_norm t ht).trans_lt (by linarith [hα128])
  have hwt : ∀ t : ℝ, HasDerivAt w u t := fun t ↦ by
    simpa only [zero_add, Complex.ofReal_one, one_mul] using
      ((hasDerivAt_id' t).ofReal_comp.mul_const u).const_add (r : ℂ)
  let f := fq q α
  have hf0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ f (w s)) (u * deriv f (w t)) t := fun t ht ↦ by
    have h := (fq_analyticOnNhd hq2 α (w t) (hw_mem t ht)).differentiableAt.hasDerivAt
    simpa only [Function.comp_def, mul_comm] using h.comp t (hwt t)
  have hf1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ u * deriv f (w s)) (u ^ 2 * deriv (deriv f) (w t)) t := fun t ht ↦ by
    have h := ((fq_analyticOnNhd hq2 α).deriv (w t) (hw_mem t ht)).differentiableAt.hasDerivAt
    exact ((h.comp t (hwt t)).const_mul u).congr_deriv (by ring)
  have hf2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ u ^ 2 * deriv (deriv f) (w s))
        (u ^ 3 * iteratedDeriv 3 f (w t)) t := fun t ht ↦ by
    have h :=
      ((fq_analyticOnNhd hq2 α).deriv.deriv (w t) (hw_mem t ht)).differentiableAt.hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact ((h.comp t (hwt t)).const_mul (u ^ 2)).congr_deriv (by ring)
  have hquad := norm_sub_quad_of_hasDerivAt hf0 hf1 hf2 (M := 1100 / α ^ 2 * ‖u‖ ^ 3) fun t ht ↦ by
    have ht_icc := Set.Ico_subset_Icc_self ht
    have hw64 : ‖w t‖ ≤ 1 / 64 :=
      (hw_norm t ht_icc).trans (hr_hi.le.trans (hα1.trans (by norm_num)))
    have hw_lo : α / 8 ≤ ‖w t‖ := (by linarith : α / 8 ≤ r / 2).trans
      ((hw_re t ht_icc).trans (Complex.re_le_norm _))
    have h3 := norm_iteratedDeriv_three_fq_le_of_bounds hq2 hα0 hα1 hw64 hw_lo (hw_mem t ht_icc).2
    rw [norm_mul, norm_pow, mul_comm (‖u‖ ^ 3)]
    exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg _) 3)
  have hw0 : w 0 = (r : ℂ) := by simp [w]
  have hw1 : w 1 = z := by simp [w, u]
  rw [hw1, hw0, deriv_fq_saddlePoint hq2 hα0 hα128, mul_zero, add_zero] at hquad
  calc
    ‖fq q α z - (fq q α (r : ℂ) +
        deriv (deriv (fq q α)) (r : ℂ) / 2 * (z - (r : ℂ)) ^ 2)‖
      = ‖f z - (f (r : ℂ) + u ^ 2 * deriv (deriv f) (r : ℂ) / 2)‖ := by
        dsimp only [f, u]; congr 2; ring
    _ ≤ 1100 / α ^ 2 * ‖u‖ ^ 3 / 2 := hquad
    _ = 550 / α ^ 2 * ‖z - (r : ℂ)‖ ^ 3 := by dsimp only [u]; ring

end PhaseFunction

/-! ### 3. Polar Phase Functions $\varphi_q, \psi_q$ and Major-Arc Estimates -/

section PolarPhase

/-- Imaginary part of the circular-arc phase
$\varphi_q(\alpha, \theta) = \mathrm{Im}\,f_q(r e^{i\theta})$ with
$r = \mathrm{saddlePoint}\ q\ \alpha$. -/
noncomputable def φq (q : ℕ) (α θ : ℝ) : ℝ :=
  (fq q α ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * θ))).im

/-- Definitional unfolding of `φq`. -/
theorem φq_def (q : ℕ) (α θ : ℝ) :
    φq q α θ = (fq q α ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * θ))).im := by
  rfl

/-- Real phase increment $\psi_q(\alpha, \theta) = \mathrm{Re}\,(f_q(r e^{i\theta}) - f_q(r))$
with $r = \mathrm{saddlePoint}\ q\ \alpha$. -/
noncomputable def ψq (q : ℕ) (α θ : ℝ) : ℝ :=
  (fq q α ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * θ)) -
    fq q α (saddlePoint q α : ℂ)).re

/-- Definitional unfolding of `ψq`. -/
theorem ψq_def (q : ℕ) (α θ : ℝ) :
    ψq q α θ =
      (fq q α ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * θ)) -
        fq q α (saddlePoint q α : ℂ)).re := by
  rfl

/-- Circular branch formula for `fq q α (r * exp (I * θ))` when `0 < r` and `|θ| < π`. -/
theorem fq_circle_eq (q : ℕ) (α : ℝ) {r : ℝ} (hr0 : 0 < r) {θ : ℝ} (hθ : |θ| < Real.pi) :
    fq q α ((r : ℂ) * Complex.exp (Complex.I * θ)) =
      Complex.log (hq q ((r : ℂ) * Complex.exp (Complex.I * θ))) -
        (α : ℂ) * ((Real.log r : ℂ) + Complex.I * θ) := by
  have hlog : Complex.log ((r : ℂ) * Complex.exp (Complex.I * θ)) =
      (Real.log r : ℂ) + Complex.I * θ := by
    have hexp : ((r : ℂ) * Complex.exp (Complex.I * θ)) =
        Complex.exp ((Real.log r : ℂ) + Complex.I * θ) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0]
    have him : ((Real.log r : ℂ) + Complex.I * θ).im = θ := by simp [Complex.ofReal_im]
    rw [hexp, Complex.log_exp (by rw [him]; exact (abs_lt.mp hθ).1)
      (by rw [him]; exact (abs_lt.mp hθ).2.le)]
  rw [fq_def, hlog]

private lemma deriv_log_hq_circle_eq {q : ℕ} (hq2 : 2 ≤ q) {r : ℝ} (hr0 : 0 < r) (hr8 : r < 1 / 8)
    (t : ℝ) :
    let φ : ℂ → ℂ := fun z ↦ Complex.log (hq q z)
    let L : ℂ → ℂ := fun ζ ↦ deriv (hq q) ζ / hq q ζ
    let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * t)
    deriv φ z = L z ∧ deriv (deriv φ) z = deriv L z ∧
      iteratedDeriv 3 φ z = iteratedDeriv 2 L z := by
  intro φ L z
  have hz_ball : z ∈ Metric.ball (0 : ℂ) (1 / 8) := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hr8
  have h_loc : ∀ ζ ∈ Metric.ball (0 : ℂ) (1 / 8), deriv φ ζ = L ζ := fun ζ hζ ↦ by
    have hζn : ‖ζ‖ ≤ 1 / 8 := by
      rw [Metric.mem_ball, dist_zero_right] at hζ
      exact hζ.le
    have h_hq : HasDerivAt (hq q) (deriv (hq q) ζ) ζ :=
      (hq_analyticOnNhd q ζ (Metric.ball_subset_ball (by norm_num) hζ)).differentiableAt.hasDerivAt
    exact (h_hq.clog (hq_mem_slitPlane hq2 hζn)).deriv
  have hev : deriv φ =ᶠ[𝓝 z] L :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_ball) h_loc
  have hev2 : deriv (deriv φ) =ᶠ[𝓝 z] deriv L := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_ball) fun ζ hζ ↦ ?_
    have hevζ : deriv φ =ᶠ[𝓝 ζ] L :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hζ) h_loc
    exact hevζ.deriv_eq
  refine ⟨hev.self_of_nhds, hev.deriv_eq, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hev2.deriv_eq,
    iteratedDeriv_succ, iteratedDeriv_one]

private lemma norm_iteratedDeriv_three_log_hq_circle_le {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ (1 / 64) ^ 3) (t : ℝ) :
    ‖iteratedDeriv 3 (fun s : ℝ ↦
      Complex.log (hq q ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * s)))) t‖ ≤ 4 * α := by
  have hα128 : α ≤ 1 / 128 := hα1.trans (by norm_num)
  obtain ⟨_, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα128
  set r := saddlePoint q α
  have hr0 : 0 < r := by linarith [saddlePoint_pos (by omega : 1 ≤ q) hα0]
  have hr8 : r < 1 / 8 := by linarith [hα128]
  have hr64 : r ≤ 1 / 64 := hr_hi.le.trans (hα1.trans (by norm_num))
  have hle := PowerSeries.norm_iteratedDeriv_three_comp_circle_le
    (analyticOnNhd_log_hq hq2) hr0.le hr8 t
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * t)
  have hzn : ‖z‖ ≤ 1 / 64 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hr64
  obtain ⟨hd1, hd2, hd3⟩ := deriv_log_hq_circle_eq hq2 hr0 hr8 t
  have hL0 : ‖deriv (hq q) z / hq q z‖ ≤ 3 := norm_logDeriv_hq_le hq2 (hzn.trans (by norm_num))
  have hL1 : ‖deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) z‖ ≤ 96 :=
    norm_deriv_logDeriv_hq_le hq2 hzn
  have hL2 : ‖iteratedDeriv 2 (fun ζ ↦ deriv (hq q) ζ / hq q ζ) z‖ ≤ 6144 :=
    norm_iteratedDeriv_two_logDeriv_hq_le hq2 hzn
  have h1 : 3 * r ^ 2 * 96 ≤ (1 / 2 : ℝ) * r := by
    have hr_bd : 288 * r ≤ 1 / 2 := by linarith
    nlinarith
  have h2 : r ^ 3 * 6144 ≤ (1 / 2 : ℝ) * r := by
    have hr_sq : 6144 * r ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith
  calc
    ‖iteratedDeriv 3 (fun s : ℝ ↦ Complex.log (hq q ((r : ℂ) * Complex.exp (Complex.I * s)))) t‖
      ≤ r * ‖deriv (fun ζ ↦ Complex.log (hq q ζ)) z‖ +
        3 * r ^ 2 * ‖deriv (deriv (fun ζ ↦ Complex.log (hq q ζ))) z‖ +
        r ^ 3 * ‖iteratedDeriv 3 (fun ζ ↦ Complex.log (hq q ζ)) z‖ := hle
    _ = r * ‖deriv (hq q) z / hq q z‖ +
        3 * r ^ 2 * ‖deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) z‖ +
        r ^ 3 * ‖iteratedDeriv 2 (fun ζ ↦ deriv (hq q) ζ / hq q ζ) z‖ := by
      rw [hd1, hd2, hd3]
    _ ≤ r * 3 + 3 * r ^ 2 * 96 + r ^ 3 * 6144 := by gcongr
    _ ≤ r * 3 + (1 / 2 : ℝ) * r + (1 / 2 : ℝ) * r := by linarith
    _ = 4 * r := by ring
    _ ≤ 4 * α := by linarith

/-- Third-derivative circular-arc bound
`‖iteratedDeriv 3 (fun t ↦ fq q α (r * exp (I * t))) θ‖ ≤ 10 * α`
for `2 ≤ q`, `0 < α ≤ (1 / 64) ^ 3`, and `|θ| ≤ 1 / 16`. -/
theorem norm_iteratedDeriv_three_fq_circle_le {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ (1 / 64) ^ 3) {θ : ℝ} (hθ : |θ| ≤ 1 / 16) :
    ‖iteratedDeriv 3
      (fun t : ℝ ↦ fq q α ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * t))) θ‖ ≤
      10 * α := by
  have hα128 : α ≤ 1 / 128 := hα1.trans (by norm_num)
  obtain ⟨hr_lo, _, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα128
  set r := saddlePoint q α
  have hr0 : 0 < r := by linarith
  have h_open : IsOpen (Set.Ioo (-Real.pi) Real.pi) := isOpen_Ioo
  let g : ℝ → ℂ := fun t ↦ fq q α ((r : ℂ) * Complex.exp (Complex.I * t))
  let g₀ : ℝ → ℂ := fun t ↦ Complex.log (hq q ((r : ℂ) * Complex.exp (Complex.I * t)))
  have hzC : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * t))
      (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * s))) s := fun s ↦
    (((Complex.hasDerivAt_exp (Complex.I * (s : ℂ))).comp s
      (((hasDerivAt_id' s).ofReal_comp).const_mul Complex.I)).const_mul (r : ℂ)).congr_deriv
      (by simp only [Complex.ofReal_one, mul_one]; ring)
  have hg₀_diff : ∀ s : ℝ, DifferentiableAt ℝ g₀ s := fun s ↦ by
    have hzn : ‖(r : ℂ) * Complex.exp (Complex.I * s)‖ < 1 / 8 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_I_mul_ofReal, mul_one]
      linarith [hα128]
    have han := analyticOnNhd_log_hq hq2 _ (by rwa [Metric.mem_ball, dist_zero_right])
    exact (han.differentiableAt.restrictScalars ℝ).comp s (hzC s).differentiableAt
  have hlin_deriv : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ (α : ℂ) * ((Real.log r : ℂ) + Complex.I * t))
        ((α : ℂ) * Complex.I) s := fun s ↦
    (((((hasDerivAt_id' s).ofReal_comp).const_mul Complex.I).const_add
      (Real.log r : ℂ)).const_mul (α : ℂ)).congr_deriv (by simp)
  have h1 : ∀ t ∈ Set.Ioo (-Real.pi) Real.pi, deriv g t = deriv g₀ t - (α : ℂ) * Complex.I := by
    intro t ht
    have hev : g =ᶠ[𝓝 t] fun s ↦ g₀ s - (α : ℂ) * ((Real.log r : ℂ) + Complex.I * s) :=
      Filter.eventually_of_mem (h_open.mem_nhds ht) fun s hs ↦
        fq_circle_eq q α hr0 (abs_lt.mpr hs)
    have hsub : HasDerivAt (fun s ↦ g₀ s - (α : ℂ) * ((Real.log r : ℂ) + Complex.I * s))
        (deriv g₀ t - (α : ℂ) * Complex.I) t :=
      (hg₀_diff t).hasDerivAt.sub (hlin_deriv t)
    rw [hev.deriv_eq, hsub.deriv]
  have hθpi : θ ∈ Set.Ioo (-Real.pi) Real.pi := by
    have hlt : |θ| < Real.pi := hθ.trans_lt (by linarith [Real.two_le_pi])
    exact abs_lt.mp hlt
  have hev2 : iteratedDeriv 2 g =ᶠ[𝓝 θ] iteratedDeriv 2 g₀ := by
    refine Filter.eventually_of_mem (h_open.mem_nhds hθpi) fun t ht ↦ ?_
    have hev1 : deriv g =ᶠ[𝓝 t] fun s ↦ deriv g₀ s - (α : ℂ) * Complex.I :=
      Filter.eventually_of_mem (h_open.mem_nhds ht) h1
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hev1.deriv_eq,
      deriv_sub_const, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [iteratedDeriv_succ, hev2.deriv_eq, ← iteratedDeriv_succ]
  exact (norm_iteratedDeriv_three_log_hq_circle_le hq2 hα0 hα1 θ).trans (by linarith)

private lemma norm_fq_circle_sub_quad_le {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ (1 / 64) ^ 3) {θ : ℝ} (hθ : |θ| ≤ 1 / 16) :
    let r := saddlePoint q α
    let L : ℂ → ℂ := fun ζ ↦ deriv (hq q) ζ / hq q ζ
    ‖fq q α ((r : ℂ) * Complex.exp (Complex.I * θ)) -
      (fq q α (r : ℂ) - ((θ : ℂ) ^ 2 / 2) * ((α : ℂ) + (r : ℂ) ^ 2 * deriv L (r : ℂ)))‖ ≤
      2 * α * |θ| ^ 3 := by
  intro r L
  have hα128 : α ≤ 1 / 128 := hα1.trans (by norm_num)
  obtain ⟨hr_lo, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα128
  have hr0 : 0 < r := by linarith
  have hr8 : r < 1 / 8 := by linarith [hα128]
  have hr64 : r ≤ 1 / 64 := hr_hi.le.trans (hα1.trans (by norm_num))
  let z : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ))
  have hzn : ∀ t : ℝ, ‖z t‖ = r := fun t ↦ by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hz_ball : ∀ t : ℝ, z t ∈ Metric.ball (0 : ℂ) (1 / 8) := fun t ↦ by
    rw [Metric.mem_ball, dist_zero_right, hzn t]
    exact hr8
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (Complex.I * (θ : ℂ) * z t) t := fun t ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ Complex.I * ((s * θ : ℝ) : ℂ)) (Complex.I * (θ : ℂ)) t := by
      have h1 := ((hasDerivAt_id' t).mul_const θ).ofReal_comp.const_mul Complex.I
      simpa only [one_mul, Complex.ofReal_mul] using h1
    exact ((Complex.hasDerivAt_exp _).comp t hmul |>.const_mul (r : ℂ)).congr_deriv
      (by dsimp only [z]; simp only [Complex.ofReal_mul]; ring)
  let f : ℝ → ℂ := fun t ↦
    Complex.log (hq q (z t)) - (α : ℂ) * ((Real.log r : ℂ) + Complex.I * ((t * θ : ℝ) : ℂ))
  let f₁ : ℝ → ℂ := fun t ↦ Complex.I * (θ : ℂ) * (z t * L (z t) - (α : ℂ))
  let f₂ : ℝ → ℂ := fun t ↦ -((θ : ℂ) ^ 2) * (z t * L (z t) + z t ^ 2 * deriv L (z t))
  let f₃ : ℝ → ℂ := fun t ↦ -Complex.I * (θ : ℂ) ^ 3 *
    (z t * L (z t) + 3 * z t ^ 2 * deriv L (z t) + z t ^ 3 * iteratedDeriv 2 L (z t))
  have hL_da : ∀ (k : ℕ) (t : ℝ),
      HasDerivAt (fun s ↦ iteratedDeriv k L (z s))
        (Complex.I * (θ : ℂ) * z t * iteratedDeriv (k + 1) L (z t)) t := fun k t ↦ by
    have han := ((analyticOnNhd_logDeriv_hq hq2).iterated_deriv k (z t) (hz_ball t))
    rw [← iteratedDeriv_eq_iterate] at han
    have hc := han.differentiableAt.hasDerivAt.comp t (hz_deriv t)
    rw [iteratedDeriv_succ]
    simpa only [Function.comp_def, mul_comm] using hc
  have hf0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f₁ t) t := fun t _ ↦ by
    have h1 := ((analyticOnNhd_log_hq hq2 (z t) (hz_ball t)).differentiableAt.hasDerivAt.comp
      t (hz_deriv t))
    have hd_log : deriv (fun w ↦ Complex.log (hq q w)) (z t) = L (z t) :=
      (deriv_log_hq_circle_eq hq2 hr0 hr8 (t * θ)).1
    have h2 : HasDerivAt (fun s : ℝ ↦ (α : ℂ) * ((Real.log r : ℂ) +
        Complex.I * ((s * θ : ℝ) : ℂ))) ((α : ℂ) * (Complex.I * (θ : ℂ))) t := by
      have hm := (((hasDerivAt_id' t).mul_const θ).ofReal_comp.const_mul Complex.I).const_add
        (Real.log r : ℂ) |>.const_mul (α : ℂ)
      exact hm.congr_deriv (by simp)
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [f₁]
    rw [hd_log]
    ring
  have hf1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t := fun t _ ↦ by
    have hL0 := hL_da 0 t
    simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at hL0
    have hzL : HasDerivAt (fun s ↦ z s * L (z s) - (α : ℂ))
        (Complex.I * (θ : ℂ) * (z t * L (z t) + z t ^ 2 * deriv L (z t))) t :=
      (((hz_deriv t).mul hL0).sub_const (α : ℂ)).congr_deriv (by ring)
    refine (hzL.const_mul (Complex.I * (θ : ℂ))).congr_deriv ?_
    dsimp only [f₂]
    rw [show Complex.I * (θ : ℂ) * (Complex.I * (θ : ℂ) * (z t * L (z t) +
        z t ^ 2 * deriv L (z t))) = Complex.I ^ 2 * (θ : ℂ) ^ 2 *
          (z t * L (z t) + z t ^ 2 * deriv L (z t)) by ring, Complex.I_sq]
    ring
  have hf2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ t) t := fun t _ ↦ by
    have hL0 := hL_da 0 t
    have hL1 := hL_da 1 t
    simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at hL0 hL1
    have hzL : HasDerivAt (fun s ↦ z s * L (z s))
        (Complex.I * (θ : ℂ) * (z t * L (z t) + z t ^ 2 * deriv L (z t))) t :=
      ((hz_deriv t).mul hL0).congr_deriv (by ring)
    have hz2L : HasDerivAt (fun s ↦ z s ^ 2 * deriv L (z s))
        (Complex.I * (θ : ℂ) * (2 * z t ^ 2 * deriv L (z t) +
          z t ^ 3 * iteratedDeriv 2 L (z t))) t :=
      (((hz_deriv t).pow 2).mul hL1).congr_deriv (by simp only [Pi.pow_apply]; ring)
    refine ((hzL.add hz2L).const_mul (-((θ : ℂ) ^ 2))).congr_deriv ?_
    dsimp only [f₃]
    ring
  have hM : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖f₃ t‖ ≤ 4 * α * |θ| ^ 3 := fun t _ ↦ by
    dsimp only [f₃]
    have hzt64 : ‖z t‖ ≤ 1 / 64 := by rw [hzn t]; exact hr64
    have hL0 := norm_logDeriv_hq_le hq2 (hzt64.trans (by norm_num))
    have hL1 := norm_deriv_logDeriv_hq_le hq2 hzt64
    have hL2 := norm_iteratedDeriv_two_logDeriv_hq_le hq2 hzt64
    have htri : ‖z t * L (z t) + 3 * z t ^ 2 * deriv L (z t) +
        z t ^ 3 * iteratedDeriv 2 L (z t)‖ ≤ 4 * α := by
      have h1 : 3 * r ^ 2 * 96 ≤ (1 / 2 : ℝ) * r := by
        have : 288 * r ≤ 1 / 2 := by linarith
        nlinarith
      have h2 : r ^ 3 * 6144 ≤ (1 / 2 : ℝ) * r := by
        have : 6144 * r ^ 2 ≤ 1 / 2 := by nlinarith
        nlinarith
      calc
        ‖z t * L (z t) + 3 * z t ^ 2 * deriv L (z t) + z t ^ 3 * iteratedDeriv 2 L (z t)‖
          ≤ ‖z t * L (z t) + 3 * z t ^ 2 * deriv L (z t)‖ +
            ‖z t ^ 3 * iteratedDeriv 2 L (z t)‖ := norm_add_le _ _
        _ ≤ (‖z t‖ * ‖L (z t)‖ + 3 * ‖z t‖ ^ 2 * ‖deriv L (z t)‖) +
            ‖z t‖ ^ 3 * ‖iteratedDeriv 2 L (z t)‖ := by
          refine add_le_add ?_ (by rw [norm_mul, norm_pow])
          calc
            ‖z t * L (z t) + 3 * z t ^ 2 * deriv L (z t)‖
              ≤ ‖z t * L (z t)‖ + ‖3 * z t ^ 2 * deriv L (z t)‖ := norm_add_le _ _
            _ = ‖z t‖ * ‖L (z t)‖ + 3 * ‖z t‖ ^ 2 * ‖deriv L (z t)‖ := by
              simp [norm_pow]
        _ ≤ (r * 3 + 3 * r ^ 2 * 96) + r ^ 3 * 6144 := by rw [hzn t]; gcongr
        _ ≤ 4 * r := by linarith
        _ ≤ 4 * α := by linarith
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, mul_comm (|θ| ^ 3)]
    exact mul_le_mul_of_nonneg_right htri (pow_nonneg (abs_nonneg _) 3)
  have hquad := norm_sub_quad_of_hasDerivAt hf0 hf1 hf2 hM
  have hθpi : |θ| < Real.pi := hθ.trans_lt (by linarith [Real.two_le_pi])
  have hf_1 : f 1 = fq q α ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
    dsimp only [f, z]
    rw [one_mul, fq_circle_eq q α hr0 hθpi]
  have hf_0 : f 0 = fq q α (r : ℂ) := by
    dsimp only [f, z]
    rw [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, add_zero,
      fq_def, ← Complex.ofReal_log hr0.le]
  have hf1_0 : f₁ 0 = 0 := by
    dsimp only [f₁, z]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hsp := hq_saddlePoint_complex_eq (by omega : 1 ≤ q) hα0
    have hrL : (r : ℂ) * L (r : ℂ) = (α : ℂ) := by
      dsimp only [L]; rw [← mul_div_assoc]; exact hsp
    rw [hrL, sub_self, mul_zero]
  have hf2_0 : f₂ 0 = -((θ : ℂ) ^ 2) * ((α : ℂ) + (r : ℂ) ^ 2 * deriv L (r : ℂ)) := by
    dsimp only [f₂, z]
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hsp := hq_saddlePoint_complex_eq (by omega : 1 ≤ q) hα0
    have hrL : (r : ℂ) * L (r : ℂ) = (α : ℂ) := by
      dsimp only [L]; rw [← mul_div_assoc]; exact hsp
    rw [hrL]
  rw [hf_1, hf_0, hf1_0, hf2_0] at hquad
  refine hquad.trans_eq' ?_ |>.trans_eq (by ring)
  congr 2; ring

/-- Major-arc imaginary phase bound `|φq q α θ| ≤ 10 * α * |θ| ^ 3` for `2 ≤ q`,
`0 < α ≤ (1 / 64) ^ 3`, and `|θ| ≤ 1 / 16`. -/
theorem abs_φq_le {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ (1 / 64) ^ 3) {θ : ℝ} (hθ : |θ| ≤ 1 / 16) :
    |φq q α θ| ≤ 10 * α * |θ| ^ 3 := by
  have hα128 : α ≤ 1 / 128 := hα1.trans (by norm_num)
  obtain ⟨hr_lo, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα128
  set r := saddlePoint q α
  have hr0 : 0 < r := by linarith
  have hrem := norm_fq_circle_sub_quad_le hq2 hα0 hα1 hθ
  have h_im_r : (fq q α (r : ℂ)).im = 0 := by
    rw [fq_def, Complex.sub_im]
    have h1 : (Complex.log (hq q (r : ℂ))).im = 0 := by
      rw [hq_def, PowerSeries.evalAt_complex_ofReal,
        ← Complex.ofReal_log (hq_evalAt_pos (by omega : 1 ≤ q) hr0.le
          (by linarith [hα128])).le, Complex.ofReal_im]
    have h2 : ((α : ℂ) * Complex.log (r : ℂ)).im = 0 := by
      rw [← Complex.ofReal_log hr0.le, ← Complex.ofReal_mul, Complex.ofReal_im]
    linarith
  have h_im_L : (deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ)).im = 0 := by
    rw [← iteratedDeriv_one]
    exact im_iteratedDeriv_logDeriv_hq_eq_zero hq2 1 ⟨by linarith, by linarith⟩
  have h_im_quad : (fq q α (r : ℂ) - ((θ : ℂ) ^ 2 / 2) *
      ((α : ℂ) + (r : ℂ) ^ 2 * deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ))).im = 0 := by
    simp only [Complex.sub_im, h_im_r, zero_sub]
    have hreal : deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ) =
        (((deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [h_im_L])
    have hc : (((θ : ℂ) ^ 2 / 2) * ((α : ℂ) + (r : ℂ) ^ 2 *
        deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ))).im = 0 := by
      rw [hreal]
      norm_cast
    linarith
  have him_le : |φq q α θ| ≤ 2 * α * |θ| ^ 3 := by
    have h1 : |φq q α θ| = |(fq q α ((r : ℂ) * Complex.exp (Complex.I * θ)) -
        (fq q α (r : ℂ) - ((θ : ℂ) ^ 2 / 2) *
          ((α : ℂ) + (r : ℂ) ^ 2 * deriv (fun ζ ↦ deriv (hq q) ζ / hq q ζ) (r : ℂ)))).im| := by
      rw [Complex.sub_im, h_im_quad, sub_zero, φq_def]
    rw [h1]
    exact (Complex.abs_im_le_norm _).trans hrem
  exact him_le.trans (by nlinarith [pow_nonneg (abs_nonneg θ) 3])

/-- Major-arc real phase bounds `-2 * α * θ ^ 2 ≤ ψq q α θ ≤ -(1 / 4) * α * θ ^ 2` for
`2 ≤ q`, `0 < α ≤ (1 / 64) ^ 3`, and `|θ| ≤ 1 / 16`. -/
theorem ψq_bounds {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ (1 / 64) ^ 3)
    {θ : ℝ} (hθ : |θ| ≤ 1 / 16) :
    -2 * α * θ ^ 2 ≤ ψq q α θ ∧ ψq q α θ ≤ -(1 / 4) * α * θ ^ 2 := by
  have hα128 : α ≤ 1 / 128 := hα1.trans (by norm_num)
  obtain ⟨hr_lo, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα128
  set r := saddlePoint q α
  have hr0 : 0 < r := by linarith
  have hrem := norm_fq_circle_sub_quad_le hq2 hα0 hα1 hθ
  set L : ℂ → ℂ := fun ζ ↦ deriv (hq q) ζ / hq q ζ
  have hr64 : ‖(r : ℂ)‖ ≤ 1 / 64 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr_hi.le.trans (hα1.trans (by norm_num))
  have hL_im : (deriv L (r : ℂ)).im = 0 := by
    rw [← iteratedDeriv_one]
    exact im_iteratedDeriv_logDeriv_hq_eq_zero hq2 1 ⟨by linarith, by linarith⟩
  have hre_quad : (fq q α ((r : ℂ) * Complex.exp (Complex.I * θ)) -
      (fq q α (r : ℂ) - ((θ : ℂ) ^ 2 / 2) *
        ((α : ℂ) + (r : ℂ) ^ 2 * deriv L (r : ℂ)))).re =
      ψq q α θ + (θ ^ 2 / 2) * (α + r ^ 2 * (deriv L (r : ℂ)).re) := by
    have hL_real : deriv L (r : ℂ) = (((deriv L (r : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hL_im])
    rw [show fq q α ((r : ℂ) * Complex.exp (Complex.I * θ)) -
        (fq q α (r : ℂ) - ((θ : ℂ) ^ 2 / 2) * ((α : ℂ) + (r : ℂ) ^ 2 * deriv L (r : ℂ))) =
        (fq q α ((r : ℂ) * Complex.exp (Complex.I * θ)) - fq q α (r : ℂ)) +
          ((θ : ℂ) ^ 2 / 2) * ((α : ℂ) + (r : ℂ) ^ 2 * deriv L (r : ℂ)) by ring,
      Complex.add_re, ψq_def, hL_real]
    congr 1
    norm_cast
  have hre_le : |ψq q α θ + (θ ^ 2 / 2) * (α + r ^ 2 * (deriv L (r : ℂ)).re)| ≤
      2 * α * |θ| ^ 3 := by
    rw [← hre_quad]
    exact (Complex.abs_re_le_norm _).trans hrem
  have hL_bd : |(deriv L (r : ℂ)).re| ≤ 96 :=
    (Complex.abs_re_le_norm _).trans (norm_deriv_logDeriv_hq_le hq2 hr64)
  have h_rL : |r ^ 2 * (deriv L (r : ℂ)).re| ≤ (3 / 8192) * α := by
    have hr_sq : r ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hr0.le hr_hi.le 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    have h1 : r ^ 2 * |(deriv L (r : ℂ)).re| ≤ α ^ 2 * 96 :=
      mul_le_mul hr_sq hL_bd (abs_nonneg _) (sq_nonneg α)
    have h2 : α * 96 ≤ 3 / 8192 := by linarith
    nlinarith
  have h_cub : 2 * α * |θ| ^ 3 ≤ (1 / 8) * α * θ ^ 2 := by
    have h1 : |θ| ^ 3 = θ ^ 2 * |θ| := by rw [← sq_abs θ]; ring
    rw [h1]
    have h2 : 0 ≤ α * θ ^ 2 := by positivity
    nlinarith
  have h_abs := abs_le.mp hre_le
  have h_rL_abs := abs_le.mp h_rL
  have h_prod1 : (θ ^ 2 / 2) * (α + r ^ 2 * (deriv L (r : ℂ)).re) ≤
      (θ ^ 2 / 2) * ((1 + 3 / 8192) * α) :=
    mul_le_mul_of_nonneg_left (by linarith [h_rL_abs.2]) (by positivity)
  have h_prod2 : (θ ^ 2 / 2) * ((1 - 3 / 8192) * α) ≤
      (θ ^ 2 / 2) * (α + r ^ 2 * (deriv L (r : ℂ)).re) :=
    mul_le_mul_of_nonneg_left (by linarith [h_rL_abs.1]) (by positivity)
  refine ⟨by linarith [h_abs.1, h_prod1, h_cub], by linarith [h_abs.2, h_prod2, h_cub]⟩

end PolarPhase

/-! ### 4. Minor-Arc Exponential Decay Estimates -/

section MinorArc

/-- Elementary cosine upper bound `Real.cos θ ≤ 1 - θ ^ 2 / 20` on `|θ| ≤ π`. -/
theorem cos_le_one_sub_sq_div_twenty {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    Real.cos θ ≤ 1 - θ ^ 2 / 20 := by
  have hcos := Real.cos_le_one_sub_mul_cos_sq hθ
  have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have h2pi : (1 / 20 : ℝ) ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]
    linarith
  have hmul : (1 / 20 : ℝ) * θ ^ 2 ≤ (2 / Real.pi ^ 2) * θ ^ 2 :=
    mul_le_mul_of_nonneg_right h2pi (sq_nonneg θ)
  linarith

/-- Minor-arc lower-order bound `‖1 + 2 * (r * exp (I * θ))‖ ≤ 1 + 2 * (1 - δ ^ 2 / 40) * r`
for `0 < δ ≤ |θ| ≤ π` and `0 < r < 1 / 2`. -/
theorem norm_one_add_two_mul_le {δ r θ : ℝ} (hδ0 : 0 < δ) (hr0 : 0 < r) (hr2 : r < 1 / 2)
    (hθ1 : δ ≤ |θ|) (hθ2 : |θ| ≤ Real.pi) :
    ‖1 + 2 * ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ 1 + 2 * (1 - δ ^ 2 / 40) * r := by
  have hcos : Real.cos θ ≤ 1 - δ ^ 2 / 20 := by
    have h1 := cos_le_one_sub_sq_div_twenty hθ2
    have hsq : δ ^ 2 ≤ θ ^ 2 := by
      rw [← sq_abs θ]
      exact pow_le_pow_left₀ hδ0.le hθ1 2
    linarith
  have hns : ‖1 + 2 * ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 =
      1 + 4 * r * Real.cos θ + 4 * r ^ 2 := by
    rw [Complex.sq_norm]
    have hz : (1 + 2 * ((r : ℂ) * Complex.exp (Complex.I * θ))) =
        ((1 + 2 * r * Real.cos θ : ℝ) : ℂ) + ((2 * r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im] <;> ring
    rw [hz, Complex.normSq_add_mul_I]
    have htrig := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg r]
  have hδ_pi : δ ^ 2 ≤ 16 := by
    have h1 : δ ≤ Real.pi := hθ1.trans hθ2
    nlinarith [Real.pi_le_four]
  have hrhs_nonneg : 0 ≤ 1 + 2 * (1 - δ ^ 2 / 40) * r := by nlinarith
  have hsq_le : ‖1 + 2 * ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ^ 2 ≤
      (1 + 2 * (1 - δ ^ 2 / 40) * r) ^ 2 := by
    rw [hns]
    have h1 : 1 + 4 * r * Real.cos θ + 4 * r ^ 2 ≤
        1 + 4 * r * (1 - δ ^ 2 / 20) + 4 * r ^ 2 := by
      have h4r : 0 ≤ 4 * r := by positivity
      linarith [mul_le_mul_of_nonneg_left hcos h4r]
    have hdiff : (1 + 2 * (1 - δ ^ 2 / 40) * r) ^ 2 -
        (1 + 4 * r * (1 - δ ^ 2 / 20) + 4 * r ^ 2) =
        (δ ^ 2 / 10) * r * (1 - 2 * r) + 4 * r ^ 2 * (δ ^ 2 / 40) ^ 2 := by ring
    have hdiff_nonneg : 0 ≤ (δ ^ 2 / 10) * r * (1 - 2 * r) + 4 * r ^ 2 * (δ ^ 2 / 40) ^ 2 := by
      have h12r : 0 ≤ 1 - 2 * r := by linarith
      positivity
    linarith
  exact (abs_le_of_sq_le_sq' hsq_le hrhs_nonneg).2

/-- Minor-arc exponential decay: for `2 ≤ q`, `0 < δ < 1`, `0 < r ≤ 1 / 4`,
`4 * r ^ 3 ≤ δ ^ 2 / 40`, and `δ ≤ |θ| ≤ π`,
`‖hq q (r * exp (I * θ))‖ / (hqSeries q).evalAt r ≤ Real.exp (-(δ ^ 2 / 40) * r / 2)`. -/
theorem norm_hq_div_evalAt_le_exp {q : ℕ} (hq2 : 2 ≤ q) {δ r θ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hr0 : 0 < r) (hr3 : 4 * r ^ 3 ≤ δ ^ 2 / 40) (hr4 : r ≤ 1 / 4)
    (hθ1 : δ ≤ |θ|) (hθ2 : |θ| ≤ Real.pi) :
    ‖hq q ((r : ℂ) * Complex.exp (Complex.I * θ))‖ / (hqSeries q).evalAt r ≤
      Real.exp (-(δ ^ 2 / 40) * r / 2) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hzn : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hzn1 : ‖z‖ < 1 := by rw [hzn]; linarith
  have htail_sum : HasSum (fun k : ℕ ↦ (2 : ℂ) * z ^ ((k + 2) ^ q)) (hq q z - (1 + 2 * z)) := by
    have hs := hasSum_hq_nat (by omega : 1 ≤ q) hzn1
    rw [← hasSum_nat_add_iff' 2, Finset.sum_range_succ, Finset.sum_range_one] at hs
    have h0 : (0 : ℕ) ^ q = 0 := Nat.zero_pow (by omega : 0 < q)
    simp only [↓reduceIte, h0, pow_zero, mul_one, one_pow, pow_one] at hs
    refine hs.congr_fun fun k ↦ ?_
    have hne : k + 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
  have hgeom : HasSum (fun k : ℕ ↦ 2 * r ^ (k + 4)) (2 * r ^ 4 / (1 - r)) := by
    have hg := (hasSum_geometric_of_norm_lt_one
      (by rw [Real.norm_of_nonneg hr0.le]; linarith : ‖r‖ < 1)).mul_left (2 * r ^ 4)
    convert hg using 1
    · ext k; rw [pow_add]; ring
    · ring
  have hbd : ∀ k : ℕ, ‖(2 : ℂ) * z ^ ((k + 2) ^ q)‖ ≤ 2 * r ^ (k + 4) := fun k ↦ by
    have hexp : k + 4 ≤ (k + 2) ^ q := by
      have hsq : (k + 2) ^ 2 ≤ (k + 2) ^ q := Nat.pow_le_pow_right (by omega) hq2
      have hlin : k + 4 ≤ (k + 2) ^ 2 := by nlinarith
      exact hlin.trans hsq
    rw [norm_mul, norm_pow, Complex.norm_ofNat, hzn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le (by linarith) hexp) zero_le_two
  have hs_norm : Summable (fun k : ℕ ↦ ‖(2 : ℂ) * z ^ ((k + 2) ^ q)‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  have htail_le : ‖hq q z - (1 + 2 * z)‖ ≤ (8 / 3 : ℝ) * r ^ 4 := by
    have h1 : ‖hq q z - (1 + 2 * z)‖ ≤ 2 * r ^ 4 / (1 - r) := by
      rw [← htail_sum.tsum_eq]
      exact (norm_tsum_le_tsum_norm hs_norm).trans
        ((hs_norm.tsum_le_tsum hbd hgeom.summable).trans_eq hgeom.tsum_eq)
    have h2 : 2 * r ^ 4 / (1 - r) ≤ (8 / 3 : ℝ) * r ^ 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hr0.le 4]
    exact h1.trans h2
  have heval_ge : 1 + 2 * r ≤ (hqSeries q).evalAt r := by
    rw [hq_evalAt_eq_one_add_two_tsum (by omega : 1 ≤ q)
      (by rw [abs_of_pos hr0]; linarith)]
    have hsum_r : Summable (fun k : ℕ ↦ r ^ ((k + 1) ^ q)) := by
      have hg := (hasSum_geometric_of_norm_lt_one
        (by rw [Real.norm_of_nonneg hr0.le]; linarith : ‖r‖ < 1)).summable
      refine hg.of_nonneg_of_le (fun k ↦ pow_nonneg hr0.le _) fun k ↦ ?_
      have hexp : k ≤ (k + 1) ^ q := by
        have h1 : k + 1 ≤ (k + 1) ^ q := Nat.le_self_pow (by omega : q ≠ 0) (k + 1)
        omega
      exact pow_le_pow_of_le_one hr0.le (by linarith) hexp
    have h0 := hsum_r.le_tsum 0 fun _ _ ↦ pow_nonneg hr0.le _
    simp only [zero_add, one_pow, pow_one] at h0
    linarith
  have hnorm12 := norm_one_add_two_mul_le hδ0 hr0 (by linarith) hθ1 hθ2
  have htri : ‖hq q z‖ ≤ ‖1 + 2 * z‖ + ‖hq q z - (1 + 2 * z)‖ := by
    have ha := norm_add_le (1 + 2 * z) (hq q z - (1 + 2 * z))
    simpa [add_sub_cancel] using ha
  set c₂ : ℝ := δ ^ 2 / 40
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₂_lt : c₂ < 1 / 40 := by dsimp only [c₂]; nlinarith
  have hnum_le : ‖hq q z‖ ≤ 1 + 2 * r - (4 / 3 : ℝ) * c₂ * r := by
    have h4 : (8 / 3 : ℝ) * r ^ 4 ≤ (2 / 3 : ℝ) * c₂ * r := by
      have : r ^ 4 = r ^ 3 * r := by ring
      nlinarith
    linarith
  have heval_pos : 0 < (hqSeries q).evalAt r := by linarith
  have h12r_pos : 0 < 1 + 2 * r := by linarith
  have hsub_nonneg : 0 ≤ 1 + 2 * r - (4 / 3 : ℝ) * c₂ * r := by
    have : ‖hq q z‖ ≥ 0 := norm_nonneg _
    linarith
  have hdiv_le : ‖hq q z‖ / (hqSeries q).evalAt r ≤
      (1 + 2 * r - (4 / 3 : ℝ) * c₂ * r) / (1 + 2 * r) := by
    calc
      ‖hq q z‖ / (hqSeries q).evalAt r
        ≤ (1 + 2 * r - (4 / 3 : ℝ) * c₂ * r) / (hqSeries q).evalAt r :=
          div_le_div_of_nonneg_right hnum_le heval_pos.le
      _ ≤ (1 + 2 * r - (4 / 3 : ℝ) * c₂ * r) / (1 + 2 * r) :=
          div_le_div_of_nonneg_left hsub_nonneg h12r_pos heval_ge
  have hfrac_ge : c₂ * r / 2 ≤ ((4 / 3 : ℝ) * c₂ * r) / (1 + 2 * r) := by
    rw [le_div_iff₀ h12r_pos]
    nlinarith [mul_pos hc₂_pos hr0]
  have hlin_le : (1 + 2 * r - (4 / 3 : ℝ) * c₂ * r) / (1 + 2 * r) ≤ 1 - c₂ * r / 2 := by
    have heq : (1 + 2 * r - (4 / 3 : ℝ) * c₂ * r) / (1 + 2 * r) =
        1 - ((4 / 3 : ℝ) * c₂ * r) / (1 + 2 * r) := by
      field_simp [h12r_pos.ne']
    rw [heq]
    linarith
  have hexp_le : 1 - c₂ * r / 2 ≤ Real.exp (-(δ ^ 2 / 40) * r / 2) := by
    have h1 := Real.add_one_le_exp (-c₂ * r / 2)
    dsimp only [c₂] at h1 ⊢
    linarith
  exact (hdiv_le.trans hlin_le).trans hexp_le

/-- Canonical major/minor-arc cutoff angle `δ = 1 / 64`. -/
noncomputable def deltaArc : ℝ := 1 / 64

/-- Definitional unfolding of `deltaArc`. -/
theorem deltaArc_def : deltaArc = 1 / 64 := by rfl

/-- Minor-arc decay constant `c₂ = deltaArc ^ 2 / 40`. -/
noncomputable def c2Const : ℝ := deltaArc ^ 2 / 40

/-- Definitional unfolding of `c2Const`. -/
theorem c2Const_def : c2Const = deltaArc ^ 2 / 40 := by rfl

/-- Minor-arc decay specialized at `deltaArc = 1 / 64`, `r = saddlePoint q α`, and
`0 < α ≤ (1 / 64) ^ 3`. -/
theorem norm_hq_div_evalAt_saddlePoint_le_exp {q : ℕ} (hq2 : 2 ≤ q) {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ (1 / 64) ^ 3) (hθ1 : deltaArc ≤ |θ|) (hθ2 : |θ| ≤ Real.pi) :
    ‖hq q ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * θ))‖ /
      (hqSeries q).evalAt (saddlePoint q α) ≤ Real.exp (-c2Const * saddlePoint q α / 2) := by
  have hα128 : α ≤ 1 / 128 := hα1.trans (by norm_num)
  obtain ⟨hr_lo, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα128
  set r := saddlePoint q α
  have hr0 : 0 < r := by linarith
  have hr3 : 4 * r ^ 3 ≤ deltaArc ^ 2 / 40 := by
    have hr64 : r ≤ (1 / 64 : ℝ) ^ 3 := hr_hi.le.trans hα1
    have hpow : r ^ 3 ≤ ((1 / 64 : ℝ) ^ 3) ^ 3 := pow_le_pow_left₀ hr0.le hr64 3
    rw [deltaArc_def]
    linarith
  have hr4 : r ≤ 1 / 4 := hr_hi.le.trans (hα128.trans (by norm_num))
  rw [c2Const_def]
  exact norm_hq_div_evalAt_le_exp hq2 (by rw [deltaArc_def]; norm_num)
    (by rw [deltaArc_def]; norm_num) hr0 hr3 hr4 hθ1 hθ2

/-- Power form of minor-arc decay along `|arg z| ≥ deltaArc` when `α = n / d`,
`0 < n`, `0 < d`, and `α ≤ (1 / 64) ^ 3`. -/
theorem norm_hq_div_evalAt_pow_saddlePoint_le_exp {d q n : ℕ} (hq2 : 2 ≤ q) (hn : 0 < n)
    (hd : 0 < d) {α θ : ℝ} (hα : α = (n : ℝ) / d) (hα1 : α ≤ (1 / 64) ^ 3)
    (hθ1 : deltaArc ≤ |θ|) (hθ2 : |θ| ≤ Real.pi) :
    (‖hq q ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * θ))‖ /
      (hqSeries q).evalAt (saddlePoint q α)) ^ d ≤ Real.exp (-c2Const * (n : ℝ) / 8) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hα0 : 0 < α := by rw [hα]; positivity
  have hα128 : α ≤ 1 / 128 := hα1.trans (by norm_num)
  obtain ⟨hr_lo, hr_hi, _⟩ := saddlePoint_bounds_of_pos hq2 hα0 hα128
  have hr0 : 0 < saddlePoint q α := by linarith
  have heval_pos : 0 < (hqSeries q).evalAt (saddlePoint q α) :=
    hq_evalAt_pos (by omega : 1 ≤ q) hr0.le (by linarith [hα128])
  have hbase := norm_hq_div_evalAt_saddlePoint_le_exp hq2 hα0 hα1 hθ1 hθ2
  have hpow : (‖hq q ((saddlePoint q α : ℂ) * Complex.exp (Complex.I * θ))‖ /
      (hqSeries q).evalAt (saddlePoint q α)) ^ d ≤
      (Real.exp (-c2Const * saddlePoint q α / 2)) ^ d :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) heval_pos.le) hbase d
  rw [← Real.exp_nat_mul] at hpow
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  have hc2 : 0 < c2Const := by rw [c2Const_def, deltaArc_def]; positivity
  have hdn : (d : ℝ) * α = (n : ℝ) := by rw [hα]; field_simp [hd0.ne']
  have h1 : -c2Const * (n : ℝ) / 8 = (d : ℝ) * (-c2Const * (α / 4) / 2) := by
    rw [← hdn]; ring
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ hd0.le
  linarith [mul_le_mul_of_nonneg_left hr_lo.le hc2.le]

end MinorArc

end Papers.arxiv_2608_28249
