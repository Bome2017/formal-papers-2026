module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Nunokawa, Janusz Sokół, "On
   starlikeness of $p$-valent analytic functions", arXiv:2605.18590,
   https://arxiv.org/abs/2605.18590. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.18590/README.md.
-/

public import Papers.arxiv_2605_18590.Defs
public import Papers.arxiv_2605_18590.BackgroundLemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Differential Argument Step, Recursive Sequence $\alpha_n$, and Threshold Root $\gamma_0$

This module establishes the open-mapping nonvanishing criterion, the master differential
argument-bound step for holomorphic functions on `Metric.ball (0 : ℂ) 1`, the recursive angular
sequence $\{\alpha_n\}$ together with its harmonic-series majorant $\{x_n\}$ and zero limit,
and the unique root $\gamma_0 \in (0, 1)$ of $2\gamma + \frac{2}{\pi}\arctan \gamma = 1$, under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.18590».ne_zero_of_abs_arg_lt_pi`: open-mapping nonvanishing on the unit
  disc from a uniform strict bound `|Complex.arg (g z)| < θ < Real.pi`.
- `Papers.«arxiv-2605.18590».differential_arg_bound_step`: master differential implication from
  `|Complex.arg (k * q z + z * deriv q z)| < (π / 2) * (γ + (2 / π) * arctan (γ / k))` to
  `q z ≠ 0 ∧ |Complex.arg (q z)| < γ * π / 2` on `Metric.ball (0 : ℂ) 1`.
- `Papers.«arxiv-2605.18590».phiStep`, `Papers.«arxiv-2605.18590».alphaStep`,
  `Papers.«arxiv-2605.18590».alphaSeq`: step function $\phi_k(x) = x + \frac{2}{\pi}\arctan(x/k)$,
  its positive inverse, and the sequence $\{\alpha_n\}$ solving
  $\alpha_k + \frac{2}{\pi}\arctan(\alpha_k / k) = \alpha_{k-1}$.
- `Papers.«arxiv-2605.18590».xSeq`, `Papers.«arxiv-2605.18590».tendsto_xSeq_zero`,
  `Papers.«arxiv-2605.18590».tendsto_alphaSeq_zero`,
  `Papers.«arxiv-2605.18590».exists_sigma_alphaSeq_add_lt_one`: comparison sequence
  $x_n = 2 / \prod_{k=1}^n (1 + 1/(k\pi))$, logarithmic harmonic-series proof of $x_n \to 0$
  and $\alpha_n \to 0$, and eventual satisfaction of $\alpha_s + \alpha_{s-1} < 1$.
- `Papers.«arxiv-2605.18590».existsUnique_gammaZero`, `Papers.«arxiv-2605.18590».gammaZero`:
  existence, uniqueness, and defining equation of $\gamma_0 \in (0, 1)$.

## Source correspondence

In `MN_JS96.tex` (`arXiv:2605.18590`, Section 2):

- Differential argument step used in Theorem 2.1 (`\label{t1}`) and Theorem 2.4 (`\label{t3}`):
  `ne_zero_of_abs_arg_lt_pi`, `differential_arg_bound_step`.
- Corollary 2.3 (`\label{c2}`, lines 325–328): `existsUnique_gammaZero`, `gammaZero`,
  `gammaZero_spec`, `gammaZero_add_eq`.
- Sequence $\{\alpha_n\}$, comparison sequence $\{x_n\}$, and limit `\eqref{limit}`
  (lines 359–394): `phiStep`, `alphaStep`, `alphaSeq`, `xSeq`, `xSeq_eq_div_prod`,
  `alphaSeq_three_halves_lt_xSeq`, `tendsto_xSeq_zero`, `tendsto_alphaSeq_zero`.
- Remark 2 asymptotic condition $\alpha_s + \alpha_{s-1} < 1$: `exists_sigma_alphaSeq_add_lt_one`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2605_18590

/-! ### Open-mapping nonvanishing and differential argument-bound step -/

section DifferentialArgStep

/-- If `g` is holomorphic on `Metric.ball (0 : ℂ) 1` with `g 0 ≠ 0` and
`|Complex.arg (g z)| < θ < Real.pi` on the unit disc, then `g` never vanishes on the unit disc. -/
theorem ne_zero_of_abs_arg_lt_pi {g : ℂ → ℂ} {θ : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 ≠ 0)
    (hθ : θ < Real.pi)
    (harg : ∀ z ∈ Metric.ball (0 : ℂ) 1, |Complex.arg (g z)| < θ) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0 := by
  intro z₀ hz₀ hgz₀
  have hgan : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hg.analyticOnNhd isOpen_ball
  have hsub_eq : (fun z ↦ g z - g z₀) = g := by ext z; simp [hgz₀]
  have hord_ne_top : analyticOrderAt (fun z ↦ g z - g z₀) z₀ ≠ ⊤ := by
    intro htop
    rw [hsub_eq, analyticOrderAt_eq_top] at htop
    exact hg0 (hgan.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected hz₀ htop (mem_ball_self one_pos))
  obtain ⟨m, hm_eq⟩ := WithTop.ne_top_iff_exists.mp hord_ne_top
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hord0 : analyticOrderAt g z₀ = 0 := by
      rw [← hsub_eq, ← hm_eq, show m = 0 by omega]; rfl
    exact ((hgan z₀ hz₀).analyticOrderAt_eq_zero.mp hord0) hgz₀
  obtain ⟨η, hη_pos, hroots⟩ := exists_distinct_roots_of_analyticOrderAt_eq (hgan z₀ hz₀) hm_pos
    hm_eq.symm (isOpen_ball.mem_nhds hz₀)
  let w : ℂ := -((η / 2 : ℝ) : ℂ)
  have hw_ball : w ∈ Metric.ball (g z₀) η := by
    rw [hgz₀, mem_ball_zero_iff]
    simp only [w, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη_pos)]
    exact half_lt_self hη_pos
  have hw_ne : w ≠ g z₀ := by
    rw [hgz₀]; exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (half_pos hη_pos).ne')
  have hcard : (1 : ℕ∞) ≤ (Metric.ball (0 : ℂ) 1 ∩ g ⁻¹' {w}).encard :=
    (Nat.cast_le.mpr hm_pos).trans (hroots w hw_ball hw_ne)
  have hne_fib : (Metric.ball (0 : ℂ) 1 ∩ g ⁻¹' {w}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.encard_empty] at hcard
    exact not_le_of_gt (by simp : (0 : ℕ∞) < 1) hcard
  obtain ⟨z₁, hz₁, hgz₁⟩ := hne_fib
  have harg_w : Complex.arg (g z₁) = Real.pi := by
    rw [Set.mem_singleton_iff.mp hgz₁, Complex.arg_eq_pi_iff]
    exact ⟨by simp only [w, Complex.neg_re, Complex.ofReal_re]; linarith [half_pos hη_pos],
      by simp [w]⟩
  have hlt := harg z₁ hz₁
  rw [harg_w, abs_of_pos Real.pi_pos] at hlt
  linarith

private lemma differential_arg_bound_subdisc {q : ℂ → ℂ} {k : ℕ} {γ r : ℝ}
    (hk : 1 ≤ k) (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (harg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg ((k : ℂ) * q z + z * deriv q z)| <
        (Real.pi / 2) * (γ + (2 / Real.pi) * Real.arctan (γ / (k : ℝ))))
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) r, q z ≠ 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, |Complex.arg (q z)| < γ * Real.pi / 2 := by
  let g : ℂ → ℂ := fun z ↦ (k : ℂ) * q z + z * deriv q z
  set θ : ℝ := (Real.pi / 2) * (γ + (2 / Real.pi) * Real.arctan (γ / (k : ℝ)))
  have hθ_eq : θ = Real.pi * γ / 2 + Real.arctan (γ / (k : ℝ)) := by
    dsimp [θ]; field_simp [Real.pi_pos.ne']
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  intro z hz
  have hz_norm : ‖z‖ < r := mem_ball_zero_iff.mp hz
  set ρ : ℝ := (‖z‖ + r) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg z]
  have hz_lt_ρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
  have hρ_lt_r : ρ < r := by dsimp [ρ]; linarith
  let qρ : ℂ → ℂ := fun w ↦ q ((ρ : ℂ) * w)
  have hmap_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, (ρ : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
    intro w hw
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
    nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
  have hmap_unit : ∀ w ∈ Metric.ball (0 : ℂ) 1, (ρ : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := fun w hw ↦
    ball_subset_ball hr1 (hmap_ball w hw)
  have hqρ_diff : DifferentiableOn ℂ qρ (Metric.ball 0 1) := fun w hw ↦
    ((hq.differentiableAt (isOpen_ball.mem_nhds (hmap_unit w hw))).comp w
      ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt
  have hqρ0 : qρ 0 = 1 := by simp [qρ, hq0]
  have hqρ_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, qρ w ≠ 0 := fun w hw ↦ hq_ne _ (hmap_ball w hw)
  have hqρ_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv qρ w = (ρ : ℂ) * deriv q ((ρ : ℂ) * w) := by
    intro w hw
    have hq_at : DifferentiableAt ℂ q ((ρ : ℂ) * w) :=
      hq.differentiableAt (isOpen_ball.mem_nhds (hmap_unit w hw))
    have hlin : HasDerivAt (fun u : ℂ ↦ (ρ : ℂ) * u) (ρ : ℂ) w := by
      simpa using (hasDerivAt_id' w).const_mul (ρ : ℂ)
    have hcomp : HasDerivAt qρ (deriv q ((ρ : ℂ) * w) * (ρ : ℂ)) w :=
      HasDerivAt.comp w hq_at.hasDerivAt hlin
    rw [hcomp.deriv, mul_comm]
  have hqρ_all : ∀ w ∈ Metric.ball (0 : ℂ) 1, |Complex.arg (qρ w)| < Real.pi * γ / 2 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨w, hw, hle⟩ := hnot
    have hfail : ∃ w ∈ Metric.ball (0 : ℂ) 1, ¬ |Complex.arg (qρ w)| < Real.pi * γ / 2 :=
      ⟨w, hw, not_lt.mpr hle⟩
    obtain ⟨w₀, hw₀, harg_lt, harg_eq⟩ := exists_first_arg_exit hqρ_diff hqρ0 hqρ_ne hγ0
      (by linarith) hfail
    obtain ⟨c, _, _, _, _, hc1, hc_eq⟩ :=
      nunokawa_arg_lemma_principal (le_rfl : 1 ≤ 1) hqρ_diff hqρ0
        (fun _ _ hj ↦ by omega) hqρ_ne hγ0 (by linarith) hw₀ harg_lt harg_eq
    have hqw₀_ne : qρ w₀ ≠ 0 := hqρ_ne w₀ hw₀
    have hg_fac : g ((ρ : ℂ) * w₀) = qρ w₀ * ((k : ℂ) + w₀ * deriv qρ w₀ / qρ w₀) := by
      have hq_ne' : q ((ρ : ℂ) * w₀) ≠ 0 := hqw₀_ne
      dsimp [g, qρ]
      rw [hqρ_deriv w₀ hw₀]
      field_simp [hq_ne']
    have harg_g_lt : |Complex.arg (g ((ρ : ℂ) * w₀))| < θ := harg _ (hmap_unit w₀ hw₀)
    have hat_ge : Real.arctan (γ / (k : ℝ)) ≤ Real.arctan (γ * c / (k : ℝ)) :=
      Real.arctan_mono (by gcongr; nlinarith)
    have hat_pos : 0 < Real.arctan (γ / (k : ℝ)) := Real.arctan_pos.mpr (div_pos hγ0 hk_pos)
    have hat_lt : Real.arctan (γ * c / (k : ℝ)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hre_ne : ∀ y : ℝ, (k : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun y h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith
    rcases eq_or_eq_neg_of_abs_eq harg_eq with hpos | hneg
    · have hv_eq : (k : ℂ) + w₀ * deriv qρ w₀ / qρ w₀ =
          (k : ℂ) + ((γ * c : ℝ) : ℂ) * Complex.I := by
        rw [hc_eq, hpos]; congr 2
        exact_mod_cast (by field_simp [Real.pi_pos.ne'] :
          2 * c * (Real.pi * γ / 2) / Real.pi = γ * c)
      have harg_v := arg_natCast_add_ofReal_mul_I hk (γ * c)
      have hmem : Complex.arg (qρ w₀) +
          Complex.arg ((k : ℂ) + ((γ * c : ℝ) : ℂ) * Complex.I) ∈ Set.Ioc (-Real.pi) Real.pi := by
        rw [hpos, harg_v]; exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have harg_g : Complex.arg (g ((ρ : ℂ) * w₀)) =
          Real.pi * γ / 2 + Real.arctan (γ * c / (k : ℝ)) := by
        rw [hg_fac, hv_eq, arg_mul_eq_add_of_mem_Ioc hqw₀_ne (hre_ne _) hmem, hpos, harg_v]
      linarith [le_abs_self (Complex.arg (g ((ρ : ℂ) * w₀)))]
    · have hv_eq : (k : ℂ) + w₀ * deriv qρ w₀ / qρ w₀ =
          (k : ℂ) + ((-(γ * c) : ℝ) : ℂ) * Complex.I := by
        rw [hc_eq, hneg]; congr 2
        exact_mod_cast (by field_simp [Real.pi_pos.ne'] :
          2 * c * -(Real.pi * γ / 2) / Real.pi = -(γ * c))
      have harg_v : Complex.arg ((k : ℂ) + ((-(γ * c) : ℝ) : ℂ) * Complex.I) =
          -Real.arctan (γ * c / (k : ℝ)) := by
        rw [arg_natCast_add_ofReal_mul_I hk (-(γ * c)), neg_div, Real.arctan_neg]
      have hmem : Complex.arg (qρ w₀) +
          Complex.arg ((k : ℂ) + ((-(γ * c) : ℝ) : ℂ) * Complex.I) ∈
            Set.Ioc (-Real.pi) Real.pi := by
        rw [hneg, harg_v]; exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have harg_g : Complex.arg (g ((ρ : ℂ) * w₀)) =
          -(Real.pi * γ / 2) + -Real.arctan (γ * c / (k : ℝ)) := by
        rw [hg_fac, hv_eq, arg_mul_eq_add_of_mem_Ioc hqw₀_ne (hre_ne _) hmem, hneg, harg_v]
      linarith [neg_le_abs (Complex.arg (g ((ρ : ℂ) * w₀)))]
  let w : ℂ := ((ρ⁻¹ : ℝ) : ℂ) * z
  have hw_mem : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos)]
    exact (inv_mul_lt_one₀ hρ_pos).mpr hz_lt_ρ
  have hqw : qρ w = q z := by
    dsimp [qρ, w]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ_pos.ne',
      Complex.ofReal_one, one_mul]
  have hres := hqρ_all w hw_mem
  rw [hqw] at hres
  linarith

private lemma norm_one_sub_mul_exp_lt_one {φ t : ℝ}
    (hφ : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (ht0 : 0 < t) (htc : t < Real.cos φ) :
    ‖(1 : ℂ) - (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ < 1 := by
  set u : ℂ := (1 : ℂ) - (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  have hnsq : Complex.normSq u = 1 - t * (2 * Real.cos φ - t) := by
    rw [Complex.normSq_apply]
    simp only [u, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, zero_sub]
    linear_combination t ^ 2 * Real.cos_sq_add_sin_sq φ
  have hsq_lt : ‖u‖ ^ 2 < 1 ^ 2 := by rw [Complex.sq_norm, hnsq, one_pow]; nlinarith
  nlinarith [norm_nonneg u]

/-- Master differential argument-bound step: if `q` is holomorphic on `Metric.ball (0 : ℂ) 1` with
`q 0 = 1`, `1 ≤ k`, `0 < γ ≤ 1`, and
`|Complex.arg (k * q z + z * deriv q z)| < (π / 2) * (γ + (2 / π) * arctan (γ / k))` on the unit
disc, then `q z ≠ 0` and `|Complex.arg (q z)| < γ * π / 2` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem differential_arg_bound_step {q : ℂ → ℂ} {k : ℕ} {γ : ℝ}
    (hk : 1 ≤ k) (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (harg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg ((k : ℂ) * q z + z * deriv q z)| <
        (Real.pi / 2) * (γ + (2 / Real.pi) * Real.arctan (γ / (k : ℝ)))) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      q z ≠ 0 ∧ |Complex.arg (q z)| < γ * Real.pi / 2 := by
  let g : ℂ → ℂ := fun z ↦ (k : ℂ) * q z + z * deriv q z
  set θ : ℝ := (Real.pi / 2) * (γ + (2 / Real.pi) * Real.arctan (γ / (k : ℝ)))
  have hθ_lt : θ < Real.pi := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hat_le : Real.arctan (γ / (k : ℝ)) ≤ Real.pi / 4 :=
      (Real.arctan_mono ((div_le_self hγ0.le hk1).trans hγ1)).trans Real.arctan_one.le
    have hθ_eq : θ = Real.pi * γ / 2 + Real.arctan (γ / (k : ℝ)) := by
      dsimp [θ]; field_simp [Real.pi_pos.ne']
    rw [hθ_eq]; nlinarith [Real.pi_pos]
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    ((differentiableOn_const _).mul hq).add (differentiableOn_id.mul (hq.deriv isOpen_ball))
  have hg0 : g 0 ≠ 0 := by
    dsimp [g]; rw [hq0, mul_one, zero_mul, add_zero]; exact Nat.cast_ne_zero.mpr (by omega)
  have hg_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0 :=
    ne_zero_of_abs_arg_lt_pi hg_diff hg0 hθ_lt harg
  have hq_ne_all : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨z₀, hz₀, hqz₀⟩ := hnot
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    set R : ℝ := (‖z₀‖ + 1) / 2
    have hR_lt : R < 1 := by dsimp [R]; linarith
    have hz₀_lt_R : ‖z₀‖ < R := by dsimp [R]; linarith
    let K : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ q ⁻¹' {0}
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
        ((hq.continuousOn.mono (closedBall_subset_ball hR_lt)).preimage_isClosed_of_isClosed
          isClosed_closedBall isClosed_singleton) Set.inter_subset_left
    have hK_ne : K.Nonempty := ⟨z₀, mem_closedBall_zero_iff.mpr hz₀_lt_R.le, hqz₀⟩
    obtain ⟨z₁, hz₁_K, hz₁_min⟩ := hK_compact.exists_isMinOn hK_ne continuous_norm.continuousOn
    have hz₁_ball : z₁ ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hR_lt hz₁_K.1
    have hqz₁ : q z₁ = 0 := Set.mem_singleton_iff.mp hz₁_K.2
    have hz₁_le_z₀ : ‖z₁‖ ≤ ‖z₀‖ := hz₁_min ⟨mem_closedBall_zero_iff.mpr hz₀_lt_R.le, hqz₀⟩
    have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by rw [h0, hq0] at hqz₁; exact one_ne_zero hqz₁
    have hq_ne_r₁ : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₁‖, q z ≠ 0 := fun z hz hqz ↦ by
      have hz_R : z ∈ Metric.closedBall (0 : ℂ) R :=
        mem_closedBall_zero_iff.mpr
          ((mem_ball_zero_iff.mp hz).le.trans (hz₁_le_z₀.trans hz₀_lt_R.le))
      exact not_lt_of_ge (hz₁_min ⟨hz_R, hqz⟩) (mem_ball_zero_iff.mp hz)
    have hq_arg_r₁ := differential_arg_bound_subdisc hk hq hq0 hγ0 hγ1 harg
      (norm_pos_iff.mpr hz₁_ne) (mem_ball_zero_iff.mp hz₁_ball).le hq_ne_r₁
    have hq_re_r₁ : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₁‖, 0 < (q z).re := fun z hz ↦
      (abs_arg_lt_pi_div_two_iff_re_pos (hq_ne_r₁ z hz)).mp
        ((hq_arg_r₁ z hz).trans_le (by nlinarith [Real.pi_pos]))
    set w : ℂ := z₁ * deriv q z₁
    have hw_eq_g : w = g z₁ := by simp [w, g, hqz₁]
    have hw_ne : w ≠ 0 := hw_eq_g ▸ hg_ne z₁ hz₁_ball
    let G : ℝ → ℝ := fun φ ↦ (-(w * Complex.exp ((φ : ℂ) * Complex.I))).re
    have hG_Ioo : ∀ φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 ≤ G φ := by
      intro φ hφ
      let v : ℂ := z₁ * Complex.exp ((φ : ℂ) * Complex.I)
      have hF_deriv : HasDerivAt (fun t : ℝ ↦ (q (z₁ - (t : ℂ) * v)).re) (G φ) 0 := by
        have hlin : HasDerivAt (fun s : ℂ ↦ z₁ - s * v) (-v) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const v).const_sub z₁
        have hq_at : DifferentiableAt ℂ q (z₁ - (0 : ℂ) * v) := by
          simpa using hq.differentiableAt (isOpen_ball.mem_nhds hz₁_ball)
        exact ((HasDerivAt.comp (0 : ℂ) hq_at.hasDerivAt hlin).congr_deriv
          (show deriv q (z₁ - (0 : ℂ) * v) * -v = -(w * Complex.exp ((φ : ℂ) * Complex.I)) by
            simp only [zero_mul, sub_zero, v, w]; ring)).real_of_complex
      have htend : Tendsto (slope (fun t : ℝ ↦ (q (z₁ - (t : ℂ) * v)).re) 0)
          (𝓝[>] (0 : ℝ)) (𝓝 (G φ)) :=
        (hasDerivAt_iff_tendsto_slope.mp hF_deriv).mono_left (nhdsGT_le_nhdsNE 0)
      have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          0 ≤ slope (fun s : ℝ ↦ (q (z₁ - (s : ℂ) * v)).re) 0 t := by
        filter_upwards [Ioo_mem_nhdsGT (Real.cos_pos_of_mem_Ioo hφ)] with t ht
        have hz_mem : z₁ - (t : ℂ) * v ∈ Metric.ball (0 : ℂ) ‖z₁‖ := by
          have hfac : z₁ - (t : ℂ) * v =
              z₁ * (1 - (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by dsimp [v]; ring
          rw [hfac, mem_ball_zero_iff, norm_mul]
          have hlt := norm_one_sub_mul_exp_lt_one hφ ht.1 ht.2
          have hr₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁_ne
          nlinarith
        rw [slope_def_field, Complex.ofReal_zero, zero_mul, sub_zero, hqz₁, Complex.zero_re,
          sub_zero, sub_zero]
        exact div_nonneg (hq_re_r₁ _ hz_mem).le ht.1.le
      exact ge_of_tendsto htend hpos_ev
    have hG_cont : Continuous G :=
      Complex.continuous_re.comp
        ((continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).neg)
    have hG_Icc : ∀ φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), 0 ≤ G φ := by
      have hsub : Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ⊆ G ⁻¹' Set.Ici (0 : ℝ) := by
        rw [← closure_Ioo (by linarith [Real.pi_pos] : -(Real.pi / 2) ≠ Real.pi / 2)]
        exact (isClosed_Ici.preimage hG_cont).closure_subset_iff.mpr hG_Ioo
      exact fun φ hφ ↦ hsub hφ
    have hG0 := hG_Icc 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hGpi := hG_Icc (Real.pi / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hGnpi := hG_Icc (-(Real.pi / 2)) ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have hw_re_le : w.re ≤ 0 := by simp [G] at hG0; linarith
    have hw_im_ge : 0 ≤ w.im := by
      have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
        rw [Complex.exp_mul_I]; simp
      simpa [G, hexp] using hGpi
    have hw_im_le : w.im ≤ 0 := by
      have hexp : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
        rw [Complex.exp_mul_I]; simp
      simp only [G, hexp, mul_neg, neg_neg, Complex.mul_I_re] at hGnpi
      linarith
    have hw_im : w.im = 0 := le_antisymm hw_im_le hw_im_ge
    have hw_re_lt : w.re < 0 := lt_of_le_of_ne hw_re_le fun hre0 ↦ hw_ne (Complex.ext hre0 hw_im)
    have harg_g : Complex.arg (g z₁) = Real.pi := by
      rw [← hw_eq_g, Complex.arg_eq_pi_iff]; exact ⟨hw_re_lt, hw_im⟩
    have hlt := harg z₁ hz₁_ball
    rw [harg_g, abs_of_pos Real.pi_pos] at hlt
    linarith
  have hq_arg_all :=
    differential_arg_bound_subdisc hk hq hq0 hγ0 hγ1 harg one_pos le_rfl hq_ne_all
  exact fun z hz ↦ ⟨hq_ne_all z hz, hq_arg_all z hz⟩

end DifferentialArgStep

/-! ### The recursive sequence $\{\alpha_n\}$ and its limit `\eqref{limit}` -/

section AlphaSequence

/-- The step map $\phi_k(x) := x + \frac{2}{\pi} \arctan(x / k)$. -/
noncomputable def phiStep (k : ℕ) (x : ℝ) : ℝ :=
  x + (2 / Real.pi) * Real.arctan (x / (k : ℝ))

/-- Definitional unfolding of `phiStep`. -/
theorem phiStep_def (k : ℕ) (x : ℝ) :
    phiStep k x = x + (2 / Real.pi) * Real.arctan (x / (k : ℝ)) := by
  rw [phiStep]

/-- At `x = 0`, `phiStep k 0 = 0`. -/
@[simp]
theorem phiStep_zero (k : ℕ) : phiStep k 0 = 0 := by
  simp [phiStep_def]

/-- For `1 ≤ k`, `phiStep k` is strictly increasing on `ℝ`. -/
theorem strictMono_phiStep {k : ℕ} (hk : 1 ≤ k) : StrictMono (phiStep k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2pi : (0 : ℝ) < 2 / Real.pi := by positivity [Real.pi_pos]
  intro a b hab
  simp only [phiStep_def]
  have hlt := Real.arctan_strictMono (div_lt_div_of_pos_right hab hk_pos)
  nlinarith

/-- For `1 ≤ k` and `0 < y`, there is a unique positive solution `x` to `phiStep k x = y`. -/
theorem existsUnique_phiStep {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    ∃! x : ℝ, 0 < x ∧ phiStep k x = y := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcont : Continuous (phiStep k) := by
    rw [show phiStep k = fun x ↦ x + (2 / Real.pi) * Real.arctan (x / (k : ℝ)) from
      funext (phiStep_def k)]
    exact continuous_id.add
      (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const _)))
  have hy_le : y ≤ phiStep k y := by
    rw [phiStep_def]
    have hat : 0 < Real.arctan (y / (k : ℝ)) := Real.arctan_pos.mpr (div_pos hy hk_pos)
    have h2pi : (0 : ℝ) < 2 / Real.pi := by positivity [Real.pi_pos]
    nlinarith
  have hy_mem : y ∈ Set.Icc (phiStep k 0) (phiStep k y) :=
    ⟨by rw [phiStep_zero]; exact hy.le, hy_le⟩
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc hy.le hcont.continuousOn hy_mem
  have hx_pos : 0 < x := lt_of_le_of_ne hx_mem.1 fun hx0 ↦ by
    rw [← hx0, phiStep_zero] at hfx; exact hy.ne hfx
  exact ⟨x, ⟨hx_pos, hfx⟩, fun x' ⟨_, hfx'⟩ ↦
    (strictMono_phiStep hk).injective (hfx'.trans hfx.symm)⟩

/-- Positive inverse step: for `1 ≤ k` and `0 < y`, the unique positive real `x` solving
`phiStep k x = y` (totalized to `0` outside that domain). -/
noncomputable def alphaStep (k : ℕ) (y : ℝ) : ℝ :=
  if h : 1 ≤ k ∧ 0 < y then (existsUnique_phiStep h.1 h.2).exists.choose else 0

/-- For `1 ≤ k` and `0 < y`, `alphaStep k y` is strictly positive. -/
theorem alphaStep_pos {k : ℕ} {y : ℝ} (hk : 1 ≤ k) (hy : 0 < y) : 0 < alphaStep k y := by
  rw [alphaStep]
  split_ifs with h
  · exact (existsUnique_phiStep h.1 h.2).exists.choose_spec.1
  · exact absurd ⟨hk, hy⟩ h

/-- For `1 ≤ k` and `0 < y`, `alphaStep k y` satisfies `phiStep k (alphaStep k y) = y`. -/
theorem phiStep_alphaStep {k : ℕ} {y : ℝ} (hk : 1 ≤ k) (hy : 0 < y) :
    phiStep k (alphaStep k y) = y := by
  rw [alphaStep]
  split_ifs with h
  · exact (existsUnique_phiStep h.1 h.2).exists.choose_spec.2
  · exact absurd ⟨hk, hy⟩ h

/-- Uniqueness characterization of `alphaStep`: if `1 ≤ k`, `0 < y`, and `phiStep k x = y`, then
`alphaStep k y = x`. -/
theorem alphaStep_eq_of_eq {k : ℕ} {x y : ℝ} (hk : 1 ≤ k) (hy : 0 < y)
    (h : phiStep k x = y) : alphaStep k y = x :=
  (strictMono_phiStep hk).injective ((phiStep_alphaStep hk hy).trans h.symm)

/-- For `1 ≤ k` and `0 < y`, `alphaStep k y < y`. -/
theorem alphaStep_lt_self {k : ℕ} {y : ℝ} (hk : 1 ≤ k) (hy : 0 < y) : alphaStep k y < y := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrec := phiStep_alphaStep hk hy
  rw [phiStep_def] at hrec
  have hat : 0 < Real.arctan (alphaStep k y / (k : ℝ)) :=
    Real.arctan_pos.mpr (div_pos (alphaStep_pos hk hy) hk_pos)
  have h2pi : (0 : ℝ) < 2 / Real.pi := by positivity [Real.pi_pos]
  nlinarith

/-- Monotonicity of `alphaStep k` in its positive real argument. -/
theorem alphaStep_mono {k : ℕ} {y₁ y₂ : ℝ} (hk : 1 ≤ k) (hy₁ : 0 < y₁) (hle : y₁ ≤ y₂) :
    alphaStep k y₁ ≤ alphaStep k y₂ := by
  refine (strictMono_phiStep hk).le_iff_le.mp ?_
  rw [phiStep_alphaStep hk hy₁, phiStep_alphaStep hk (hy₁.trans_le hle)]
  exact hle

/-- The recursive angular sequence `alphaSeq α₀` defined by `alphaSeq α₀ 0 = α₀` and
`alphaSeq α₀ (k + 1) = alphaStep (k + 1) (alphaSeq α₀ k)`. -/
noncomputable def alphaSeq (α₀ : ℝ) : ℕ → ℝ
  | 0 => α₀
  | k + 1 => alphaStep (k + 1) (alphaSeq α₀ k)

/-- Initial value of `alphaSeq`. -/
@[simp]
theorem alphaSeq_zero (α₀ : ℝ) : alphaSeq α₀ 0 = α₀ := by
  rw [alphaSeq]

/-- Step recurrence of `alphaSeq`. -/
@[simp]
theorem alphaSeq_succ (α₀ : ℝ) (k : ℕ) :
    alphaSeq α₀ (k + 1) = alphaStep (k + 1) (alphaSeq α₀ k) := by
  rw [alphaSeq]

/-- For `0 < α₀`, every term `alphaSeq α₀ n` is strictly positive. -/
theorem alphaSeq_pos {α₀ : ℝ} (hα₀ : 0 < α₀) : ∀ n : ℕ, 0 < alphaSeq α₀ n
  | 0 => by rw [alphaSeq_zero]; exact hα₀
  | k + 1 => by rw [alphaSeq_succ]; exact alphaStep_pos (Nat.succ_pos k) (alphaSeq_pos hα₀ k)

/-- Defining implicit recurrence for `alphaSeq`: for `0 < α₀` and `1 ≤ k`,
`alphaSeq α₀ k + (2 / π) * arctan (alphaSeq α₀ k / k) = alphaSeq α₀ (k - 1)`. -/
theorem alphaSeq_rec {α₀ : ℝ} (hα₀ : 0 < α₀) {k : ℕ} (hk : 1 ≤ k) :
    alphaSeq α₀ k + (2 / Real.pi) * Real.arctan (alphaSeq α₀ k / (k : ℝ)) =
      alphaSeq α₀ (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    simpa [phiStep_def] using phiStep_alphaStep (Nat.succ_pos m) (alphaSeq_pos hα₀ m)

/-- Uniqueness of any sequence satisfying the `alphaSeq` recurrence up to index `p`. -/
theorem alphaSeq_eq_of_rec {α : ℕ → ℝ} {α₀ : ℝ} {p : ℕ}
    (hα₀ : 0 < α₀) (h0 : α 0 = α₀)
    (hrec : ∀ k, 1 ≤ k → k ≤ p →
      α k + (2 / Real.pi) * Real.arctan (α k / (k : ℝ)) = α (k - 1)) :
    ∀ k ≤ p, α k = alphaSeq α₀ k := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ m ih =>
    intro hm
    have hprev : α m = alphaSeq α₀ m := ih (Nat.le_of_succ_le hm)
    have heq := hrec (m + 1) (Nat.succ_pos m) hm
    rw [Nat.add_sub_cancel, hprev] at heq
    rw [alphaSeq_succ]
    exact (alphaStep_eq_of_eq (Nat.succ_pos m) (alphaSeq_pos hα₀ m)
      (by rwa [phiStep_def])).symm

/-- For `0 < α₀`, `alphaSeq α₀` is strictly decreasing. -/
theorem alphaSeq_strictAnti {α₀ : ℝ} (hα₀ : 0 < α₀) : StrictAnti (alphaSeq α₀) :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    rw [alphaSeq_succ]; exact alphaStep_lt_self (Nat.succ_pos k) (alphaSeq_pos hα₀ k)

/-- Monotonicity of `alphaSeq` with respect to the initial value `α₀`. -/
theorem alphaSeq_mono_init {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hle : α₀ ≤ β₀) :
    ∀ n : ℕ, alphaSeq α₀ n ≤ alphaSeq β₀ n
  | 0 => by simpa using hle
  | k + 1 => by
    rw [alphaSeq_succ, alphaSeq_succ]
    exact alphaStep_mono (Nat.succ_pos k) (alphaSeq_pos hα₀ k) (alphaSeq_mono_init hα₀ hle k)

/-- Exact first iterate at `α₀ = 3 / 2`: `alphaSeq (3 / 2) 1 = 1`. -/
theorem alphaSeq_three_halves_one : alphaSeq (3 / 2) 1 = 1 := by
  rw [alphaSeq_succ, alphaSeq_zero]
  refine alphaStep_eq_of_eq le_rfl (by norm_num) ?_
  rw [phiStep_def, Nat.cast_one, div_one, Real.arctan_one]
  field_simp [Real.pi_pos.ne']
  ring

/-- For `0 < α₀ ≤ 3 / 2` and `1 ≤ k`, `alphaSeq α₀ k ≤ 1`. -/
theorem alphaSeq_le_one {α₀ : ℝ} (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ 3 / 2) {k : ℕ} (hk : 1 ≤ k) :
    alphaSeq α₀ k ≤ 1 :=
  calc alphaSeq α₀ k ≤ alphaSeq (3 / 2) k := alphaSeq_mono_init hα₀ hα₁ k
    _ ≤ alphaSeq (3 / 2) 1 := (alphaSeq_strictAnti (by norm_num)).antitone hk
    _ = 1 := alphaSeq_three_halves_one

/-- For `0 < α₀ ≤ 3 / 2` and `2 ≤ k`, `alphaSeq α₀ k < 1`. -/
theorem alphaSeq_lt_one_of_two_le {α₀ : ℝ} (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ 3 / 2)
    {k : ℕ} (hk : 2 ≤ k) : alphaSeq α₀ k < 1 :=
  calc alphaSeq α₀ k ≤ alphaSeq (3 / 2) k := alphaSeq_mono_init hα₀ hα₁ k
    _ < alphaSeq (3 / 2) 1 := alphaSeq_strictAnti (by norm_num) (by omega : 1 < k)
    _ = 1 := alphaSeq_three_halves_one

/-- For `0 < α₀ ≤ 3 / 2` and `2 ≤ k`, `alphaSeq α₀ k + alphaSeq α₀ (k - 1) < 2`. -/
theorem alphaSeq_add_prev_lt_two {α₀ : ℝ} (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ 3 / 2)
    {k : ℕ} (hk : 2 ≤ k) : alphaSeq α₀ k + alphaSeq α₀ (k - 1) < 2 := by
  linarith [alphaSeq_lt_one_of_two_le hα₀ hα₁ hk, alphaSeq_le_one hα₀ hα₁ (by omega : 1 ≤ k - 1)]

/-- Comparison sequence `xSeq` with `xSeq 0 = 2` and
`xSeq (k + 1) = xSeq k / (1 + 1 / ((k + 1) * Real.pi))`. -/
noncomputable def xSeq : ℕ → ℝ
  | 0 => 2
  | k + 1 => xSeq k / (1 + 1 / (((k + 1 : ℕ) : ℝ) * Real.pi))

/-- Initial value of `xSeq`. -/
@[simp]
theorem xSeq_zero : xSeq 0 = 2 := by
  rw [xSeq]

/-- Step recurrence of `xSeq`. -/
@[simp]
theorem xSeq_succ (k : ℕ) :
    xSeq (k + 1) = xSeq k / (1 + 1 / (((k + 1 : ℕ) : ℝ) * Real.pi)) := by
  rw [xSeq]

/-- Closed product formula for `xSeq`:
`xSeq n = 2 / ∏ k ∈ Finset.range n, (1 + 1 / ((k + 1) * Real.pi))`. -/
theorem xSeq_eq_div_prod (n : ℕ) :
    xSeq n = 2 / ∏ k ∈ Finset.range n, (1 + 1 / (((k + 1 : ℕ) : ℝ) * Real.pi)) := by
  induction n with
  | zero => simp
  | succ k ih => rw [xSeq_succ, ih, Finset.prod_range_succ, div_div]

private lemma half_mul_le_arctan {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.arctan u := by
  let f : ℝ → ℝ := fun t ↦ Real.arctan t - t / 2
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (1 / (1 + t ^ 2) - 1 / 2) t := fun t ↦
    (Real.hasDerivAt_arctan t).fun_sub ((hasDerivAt_id' t).div_const (2 : ℝ))
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hf_deriv t).deriv, sub_nonneg, one_div, one_div]
    have ht' := interior_subset ht
    exact inv_anti₀ (by positivity) (by nlinarith [ht'.1, ht'.2])
  have h0u := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  simpa [f] using h0u

/-- Majorization of `alphaSeq (3 / 2)` by `xSeq`: `alphaSeq (3 / 2) n < xSeq n` for all `n`. -/
theorem alphaSeq_three_halves_lt_xSeq (n : ℕ) : alphaSeq (3 / 2) n < xSeq n := by
  induction n with
  | zero => rw [alphaSeq_zero, xSeq_zero]; norm_num
  | succ k ih =>
    set a : ℝ := alphaSeq (3 / 2) (k + 1)
    set m : ℝ := ((k + 1 : ℕ) : ℝ)
    have hm_ge : 1 ≤ m := by dsimp [m]; norm_cast; omega
    have hm_pos : 0 < m := by linarith
    have ha_pos : 0 < a := alphaSeq_pos (by norm_num) (k + 1)
    have ha_le : a ≤ 1 := alphaSeq_le_one (by norm_num) le_rfl (Nat.succ_pos k)
    have hat_ge : (a / m) / 2 ≤ Real.arctan (a / m) :=
      half_mul_le_arctan (div_nonneg ha_pos.le hm_pos.le)
        ((div_le_self ha_pos.le hm_ge).trans ha_le)
    have hterm_ge : a / (m * Real.pi) ≤ (2 / Real.pi) * Real.arctan (a / m) := by
      have h1 := mul_le_mul_of_nonneg_left hat_ge
        (by positivity [Real.pi_pos] : (0 : ℝ) ≤ 2 / Real.pi)
      have h2 : (2 / Real.pi) * ((a / m) / 2) = a / (m * Real.pi) := by
        field_simp [Real.pi_pos.ne', hm_pos.ne']
      linarith
    have hrec : a + (2 / Real.pi) * Real.arctan (a / m) = alphaSeq (3 / 2) k := by
      simpa [a, m] using alphaSeq_rec (by norm_num : (0 : ℝ) < 3 / 2) (Nat.succ_pos k)
    have hfac_pos : 0 < 1 + 1 / (m * Real.pi) := by positivity [Real.pi_pos]
    rw [xSeq_succ]
    refine (lt_div_iff₀ hfac_pos).mpr ?_
    have hmul_eq : a * (1 + 1 / (m * Real.pi)) = a + a / (m * Real.pi) := by ring
    linarith

/-- The comparison sequence `xSeq` converges to `0` (via `log` and divergence of the harmonic
series). -/
theorem tendsto_xSeq_zero : Filter.Tendsto xSeq Filter.atTop (𝓝 0) := by
  let P : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n, (1 + 1 / (((k + 1 : ℕ) : ℝ) * Real.pi))
  have hfac_pos : ∀ k : ℕ, 0 < 1 + 1 / (((k + 1 : ℕ) : ℝ) * Real.pi) := fun k ↦ by
    positivity [Real.pi_pos]
  have hP_pos : ∀ n : ℕ, 0 < P n := fun n ↦ Finset.prod_pos fun k _ ↦ hfac_pos k
  have hlog_ge : ∀ n : ℕ,
      (1 / Real.pi) * ∑ k ∈ Finset.range n, (1 / ((k + 2 : ℕ) : ℝ)) ≤ Real.log (P n) := by
    intro n
    rw [Real.log_prod fun k _ ↦ (hfac_pos k).ne', Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    set y : ℝ := 1 + 1 / (((k + 1 : ℕ) : ℝ) * Real.pi)
    have hstep_eq : 1 - y⁻¹ = (1 / Real.pi) * (1 / (((k + 1 : ℕ) : ℝ) + 1 / Real.pi)) := by
      dsimp [y]
      have hkp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hden : ((k + 1 : ℕ) : ℝ) * Real.pi + 1 ≠ 0 := by positivity [Real.pi_pos]
      field_simp [Real.pi_pos.ne', hkp.ne', hden]
      ring
    have hinv_pi_le : 1 / Real.pi ≤ 1 :=
      (div_le_one Real.pi_pos).mpr (by linarith [Real.two_le_pi])
    have hden_le : ((k + 1 : ℕ) : ℝ) + 1 / Real.pi ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hfrac_le : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / (((k + 1 : ℕ) : ℝ) + 1 / Real.pi) :=
      one_div_le_one_div_of_le (by positivity [Real.pi_pos]) hden_le
    calc (1 / Real.pi) * (1 / ((k + 2 : ℕ) : ℝ))
        ≤ (1 / Real.pi) * (1 / (((k + 1 : ℕ) : ℝ) + 1 / Real.pi)) :=
          mul_le_mul_of_nonneg_left hfrac_le (by positivity [Real.pi_pos])
      _ = 1 - y⁻¹ := hstep_eq.symm
      _ ≤ Real.log y := Real.one_sub_inv_le_log_of_pos (hfac_pos k)
  have hharm_shift : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (1 / ((k + 2 : ℕ) : ℝ)))
      atTop atTop := by
    have hsum_eq : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (1 / ((k + 2 : ℕ) : ℝ)) =
          (∑ k ∈ Finset.range (n + 1), (1 / ((k : ℝ) + 1))) - 1 := fun n ↦ by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, div_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    simp_rw [hsum_eq]
    have hbase : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (1 / ((k : ℝ) + 1)))
        atTop atTop :=
      Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
    exact hbase.atTop_add tendsto_const_nhds
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (P n)) atTop atTop :=
    tendsto_atTop_mono hlog_ge (hharm_shift.const_mul_atTop (by positivity [Real.pi_pos]))
  have hP_atTop : Tendsto P atTop atTop :=
    (Real.tendsto_exp_atTop.comp hlog_atTop).congr fun n ↦ Real.exp_log (hP_pos n)
  rw [show xSeq = fun n ↦ 2 / P n from funext xSeq_eq_div_prod]
  exact tendsto_const_nhds.div_atTop hP_atTop

/-- For every `α₀ ∈ (0, 3 / 2]`, the recursive sequence `alphaSeq α₀` converges to `0`. -/
theorem tendsto_alphaSeq_zero {α₀ : ℝ} (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ 3 / 2) :
    Filter.Tendsto (alphaSeq α₀) Filter.atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_xSeq_zero
    (fun n ↦ (alphaSeq_pos hα₀ n).le)
    (fun n ↦ (alphaSeq_mono_init hα₀ hα₁ n).trans (alphaSeq_three_halves_lt_xSeq n).le)

/-- For every `α₀ ∈ (0, 3 / 2]`, there exists `σ ≥ 2` such that
`alphaSeq α₀ s + alphaSeq α₀ (s - 1) < 1` for all `s ≥ σ`. -/
theorem exists_sigma_alphaSeq_add_lt_one {α₀ : ℝ} (hα₀ : 0 < α₀) (hα₁ : α₀ ≤ 3 / 2) :
    ∃ σ : ℕ, 2 ≤ σ ∧ ∀ s, σ ≤ s → alphaSeq α₀ s + alphaSeq α₀ (s - 1) < 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_alphaSeq_zero hα₀ hα₁)).2 (1 / 2) (by norm_num))
  exact ⟨max 2 (N + 1), le_max_left _ _, fun s hs ↦ by
    linarith [hN s (by omega), hN (s - 1) (by omega)]⟩

end AlphaSequence

/-! ### The threshold root $\gamma_0$ -/

section GammaZero

private lemma strictMono_two_mul_add_arctan :
    StrictMono (fun γ : ℝ ↦ 2 * γ + (2 / Real.pi) * Real.arctan γ) :=
  (strictMono_id.const_mul two_pos).add
    (Real.arctan_strictMono.const_mul (by positivity [Real.pi_pos]))

/-- Existence and uniqueness of the root `γ ∈ (0, 1)` solving
`2 * γ + (2 / Real.pi) * Real.arctan γ = 1`. -/
theorem existsUnique_gammaZero :
    ∃! γ : ℝ, 0 < γ ∧ γ < 1 ∧ 2 * γ + (2 / Real.pi) * Real.arctan γ = 1 := by
  let F : ℝ → ℝ := fun γ ↦ 2 * γ + (2 / Real.pi) * Real.arctan γ
  have hcont : Continuous F :=
    (continuous_const.mul continuous_id).add (continuous_const.mul Real.continuous_arctan)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 5 / 2 := by
    dsimp [F]; rw [Real.arctan_one]; field_simp [Real.pi_pos.ne']; ring
  have h1_mem : (1 : ℝ) ∈ Set.Icc (F 0) (F 1) :=
    ⟨by rw [hF0]; norm_num, by rw [hF1]; norm_num⟩
  obtain ⟨γ, hγ_mem, hFγ⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn h1_mem
  have hγ_pos : 0 < γ :=
    lt_of_le_of_ne hγ_mem.1 fun h0 ↦ by rw [← h0, hF0] at hFγ; norm_num at hFγ
  have hγ_lt : γ < 1 :=
    lt_of_le_of_ne hγ_mem.2 fun h1 ↦ by rw [h1, hF1] at hFγ; norm_num at hFγ
  exact ⟨γ, ⟨hγ_pos, hγ_lt, hFγ⟩, fun γ' ⟨_, _, hFγ'⟩ ↦
    strictMono_two_mul_add_arctan.injective (hFγ'.trans hFγ.symm)⟩

/-- The unique real root $\gamma_0 \in (0, 1)$ of $2\gamma + \frac{2}{\pi}\arctan \gamma = 1$. -/
noncomputable def gammaZero : ℝ :=
  existsUnique_gammaZero.exists.choose

/-- `gammaZero` is strictly positive. -/
theorem gammaZero_pos : 0 < gammaZero :=
  existsUnique_gammaZero.exists.choose_spec.1

/-- `gammaZero` is strictly less than `1`. -/
theorem gammaZero_lt_one : gammaZero < 1 :=
  existsUnique_gammaZero.exists.choose_spec.2.1

/-- Defining equation of `gammaZero`: `2 * gammaZero + (2 / π) * arctan gammaZero = 1`. -/
theorem gammaZero_spec : 2 * gammaZero + (2 / Real.pi) * Real.arctan gammaZero = 1 :=
  existsUnique_gammaZero.exists.choose_spec.2.2

/-- Uniqueness of `gammaZero` as a real solution to `2 * γ + (2 / π) * arctan γ = 1`. -/
theorem gammaZero_eq_of_eq {γ : ℝ} (h : 2 * γ + (2 / Real.pi) * Real.arctan γ = 1) :
    γ = gammaZero :=
  strictMono_two_mul_add_arctan.injective (h.trans gammaZero_spec.symm)

/-- Equivalent form of `gammaZero_spec`:
`gammaZero + (2 / π) * arctan gammaZero = 1 - gammaZero`. -/
theorem gammaZero_add_eq :
    gammaZero + (2 / Real.pi) * Real.arctan gammaZero = 1 - gammaZero := by
  linarith [gammaZero_spec]

end GammaZero

end Papers.arxiv_2605_18590
