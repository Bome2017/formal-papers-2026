module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umar Raza, Mohsan Raza, Rashid Ali,
   "Invariance of the Initial Coefficient Differences of Ma-Minda Convex Functions",
   arXiv:2606.13112, https://arxiv.org/abs/2606.13112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart

import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Classical Ma–Minda Subordinating Functions

This module defines the seven classical Ma–Minda subordinating functions studied in Examples 2.5
and 2.7 of Raza–Raza–Ali (`maMindaPhiExp`, `maMindaPhiSine`, `maMindaPhiLemniscate`,
`maMindaPhiLune`, `maMindaPhiRevLemniscate`, `maMindaPhiCardioid`, and `maMindaPhiBooth`),
together with the scaled linear family `maMindaPhiScaledLinear`, and establishes their
normalization at `0`, holomorphicity on `Metric.ball (0 : ℂ) 1`, exact first and second Taylor
coefficients `B₁ = deriv Φ 0` and `B₂ = iteratedDeriv 2 Φ 0 / 2`, and geometric Ma–Minda
admissibility and normalized Carathéodory properties.

## Main declarations

- `Complex.maMindaPhiExp`: exponential subordinator $\Phi_e(z) = e^z$, with
  `Complex.differentiableOn_maMindaPhiExp`, `Complex.deriv_maMindaPhiExp_zero`,
  `Complex.iteratedDeriv_two_maMindaPhiExp_zero_div_two`,
  `Complex.isNormalizedCaratheodory_maMindaPhiExp`, `Complex.injOn_maMindaPhiExp_ball`,
  `Complex.conj_mem_image_maMindaPhiExp`, and `Complex.starConvex_image_maMindaPhiExp`.
- `Complex.maMindaPhiSine`: sine subordinator $\Phi_{\sin}(z) = 1 + \sin z$, with
  `Complex.differentiableOn_maMindaPhiSine`, `Complex.deriv_maMindaPhiSine_zero`, and
  `Complex.iteratedDeriv_two_maMindaPhiSine_zero_div_two`.
- `Complex.maMindaPhiLemniscate`: Bernoulli lemniscate subordinator $\Phi_L(z) = \sqrt{1 + z}$,
  with `Complex.differentiableOn_maMindaPhiLemniscate`, `Complex.deriv_maMindaPhiLemniscate_zero`,
  `Complex.iteratedDeriv_two_maMindaPhiLemniscate_zero_div_two`,
  `Complex.isNormalizedCaratheodory_maMindaPhiLemniscate`,
  `Complex.injOn_maMindaPhiLemniscate_ball`, `Complex.conj_mem_image_maMindaPhiLemniscate`, and
  `Complex.starConvex_image_maMindaPhiLemniscate`.
- `Complex.maMindaPhiLune`: lune subordinator $\Phi_l(z) = z + \sqrt{1 + z^2}$, with
  `Complex.differentiableOn_maMindaPhiLune`, `Complex.deriv_maMindaPhiLune_zero`, and
  `Complex.iteratedDeriv_two_maMindaPhiLune_zero_div_two`.
- `Complex.maMindaPhiRevLemniscate`: reverse lemniscate subordinator $\Phi_{RL}(z)$, with
  `Complex.differentiableOn_maMindaPhiRevLemniscate`,
  `Complex.deriv_maMindaPhiRevLemniscate_zero`, `Complex.zero_lt_revLemniscateB1`, and
  `Complex.iteratedDeriv_two_maMindaPhiRevLemniscate_zero_div_two`.
- `Complex.maMindaPhiCardioid`: cardioid subordinator $\Phi_C(z) = 1 + \frac{4}{3} z +
  \frac{2}{3} z^2$, with `Complex.differentiableOn_maMindaPhiCardioid`,
  `Complex.deriv_maMindaPhiCardioid_zero`,
  `Complex.iteratedDeriv_two_maMindaPhiCardioid_zero_div_two`, and
  `Complex.isNormalizedCaratheodory_maMindaPhiCardioid`.
- `Complex.maMindaPhiBooth`: Booth lemniscate subordinator
  $\Phi_{\mathcal{BS}}(\alpha, z) = 1 + \frac{z}{1 - \alpha z^2}$, with
  `Complex.differentiableOn_maMindaPhiBooth`, `Complex.deriv_maMindaPhiBooth_zero`, and
  `Complex.iteratedDeriv_two_maMindaPhiBooth_zero_div_two`.
- `Complex.maMindaPhiScaledLinear`: scaled linear subordinator $\Phi_{\mathrm{lin}, c}(z) = 1 + cz$,
  with `Complex.differentiableOn_maMindaPhiScaledLinear`,
  `Complex.deriv_maMindaPhiScaledLinear_zero`,
  `Complex.iteratedDeriv_two_maMindaPhiScaledLinear_zero_div_two`,
  `Complex.injOn_maMindaPhiScaledLinear_ball`, `Complex.conj_mem_image_maMindaPhiScaledLinear`,
  and `Complex.starConvex_image_maMindaPhiScaledLinear`.

## Source correspondence

In `Convex.tex`:
- Example 2.5 (lines 868–891): `Complex.maMindaPhiExp`, `Complex.maMindaPhiSine`,
  `Complex.maMindaPhiLemniscate`, `Complex.maMindaPhiLune`, `Complex.maMindaPhiRevLemniscate`,
  `Complex.zero_lt_revLemniscateB1`, `Complex.maMindaPhiCardioid`, `Complex.maMindaPhiBooth`, and
  `Complex.maMindaPhiScaledLinear` (together with their `_zero`, `differentiableOn_*`,
  `deriv_*_zero`, `iteratedDeriv_two_*_zero_div_two`, and geometric admissibility theorems).
- Example 2.7 (lines 898–909): `Complex.maMindaPhiExp` and `Complex.maMindaPhiLune` initial Taylor
  coefficients (`B₁ = 1`, `B₂ = 1 / 2`).

-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2606_13112

/-! ### Private analytic helpers on the open unit disc -/

section Helpers

private lemma one_add_re_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 + w).re := by
  have hre : -‖w‖ ≤ w.re := by linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  simp only [add_re, one_re]
  linarith

private lemma one_add_mem_slitPlane_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    1 + w ∈ Complex.slitPlane :=
  Or.inl (one_add_re_pos_of_norm_lt_one hw)

private lemma one_add_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 :=
  Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_norm_lt_one hw)

private lemma norm_real_mul_lt_one {c : ℝ} (hc : |c| ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖(c : ℂ) * z‖ < 1 := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_nonneg z, abs_nonneg c]

private lemma linearFrac_mem_slitPlane {A B : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z) ∈ Complex.slitPlane := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 1 + (B : ℂ) * z ≠ 0 :=
    one_add_ne_zero_of_norm_lt_one (norm_real_mul_lt_one hB hz)
  refine Or.inl ?_
  rw [Complex.div_re]
  have hns : 0 < Complex.normSq (1 + (B : ℂ) * z) := Complex.normSq_pos.mpr hden
  have hre_le : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have hneg_le : -‖z‖ ≤ z.re := by linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  have hnormSq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hA1 : -1 ≤ A ∧ A ≤ 1 := abs_le.mp hA
  have hB1 : -1 ≤ B ∧ B ≤ 1 := abs_le.mp hB
  have hnum : 0 < (1 + A * z.re) * (1 + B * z.re) + A * z.im * (B * z.im) := by
    have hrewrite :
        (1 + A * z.re) * (1 + B * z.re) + A * z.im * (B * z.im) =
          1 + (A + B) * z.re + A * B * ‖z‖ ^ 2 := by
      rw [← hnormSq]
      ring
    rw [hrewrite]
    rcases le_total 0 (A + B) with hAB | hAB
    · have h1 : 0 < (1 - A * ‖z‖) * (1 - B * ‖z‖) :=
        mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg z])
      nlinarith
    · have h1 : 0 < (1 + A * ‖z‖) * (1 + B * ‖z‖) :=
        mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg z])
      nlinarith
  have h1 : (1 + (A : ℂ) * z).re = 1 + A * z.re := by simp
  have h2 : (1 + (B : ℂ) * z).re = 1 + B * z.re := by simp
  have h3 : (1 + (A : ℂ) * z).im = A * z.im := by simp
  have h4 : (1 + (B : ℂ) * z).im = B * z.im := by simp
  rw [h1, h2, h3, h4, ← add_div]
  exact div_pos hnum hns

private lemma differentiableOn_cpow_linearFrac {A B : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (α : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ((1 + (A : ℂ) * z) / (1 + (B : ℂ) * z)) ^ α)
      (Metric.ball 0 1) :=
  (((differentiableOn_const 1).add ((differentiableOn_const (A : ℂ)).mul differentiableOn_id)).div
    ((differentiableOn_const 1).add ((differentiableOn_const (B : ℂ)).mul differentiableOn_id))
    fun _ hz ↦ one_add_ne_zero_of_norm_lt_one (norm_real_mul_lt_one hB hz)).cpow_const
    fun _ hz ↦ linearFrac_mem_slitPlane hA hB hz

private lemma iteratedDeriv_two_eq_of_eventually_hasDerivAt {f f' : ℂ → ℂ} {f''0 : ℂ}
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (f' z) z) (hf' : HasDerivAt f' f''0 0) :
    iteratedDeriv 2 f 0 = f''0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hEq : deriv f =ᶠ[𝓝 0] f' := hf.mono fun _ hz ↦ hz.deriv
  rw [hEq.deriv_eq, hf'.deriv]

private lemma deriv_cpow_at_zero {g g' : ℂ → ℂ} {α : ℂ}
    (hg0 : g 0 = 1) (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (g' z) z) :
    deriv (fun z ↦ (g z) ^ α) 0 = α * g' 0 := by
  have hd := hg.self_of_nhds.cpow_const (c := α) (by simp [hg0])
  rw [hd.deriv, hg0, Complex.one_cpow, mul_one]

private lemma iteratedDeriv_two_cpow_div_two {g g' : ℂ → ℂ} {g''0 α : ℂ}
    (hg0 : g 0 = 1) (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (g' z) z)
    (hg' : HasDerivAt g' g''0 0) :
    iteratedDeriv 2 (fun z ↦ (g z) ^ α) 0 / 2 =
      α * (g''0 / 2) + α * (α - 1) / 2 * (g' 0) ^ 2 := by
  have h0 : HasDerivAt g (g' 0) 0 := hg.self_of_nhds
  have hslit0 : g 0 ∈ Complex.slitPlane := by simp [hg0]
  have hslit : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ Complex.slitPlane :=
    h0.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hslit0)
  have hderiv : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt (fun w ↦ (g w) ^ α) (α * (g z) ^ (α - 1) * g' z) z :=
    (hg.and hslit).mono fun _ ⟨hgz, hsz⟩ ↦ hgz.cpow_const hsz
  have hprod := ((h0.cpow_const (c := α - 1) hslit0).const_mul α).mul hg'
  rw [iteratedDeriv_two_eq_of_eventually_hasDerivAt hderiv hprod, hg0,
    Complex.one_cpow, Complex.one_cpow]
  ring

private lemma hasDerivAt_const_add_mul (a c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ a + c * w) c z := by
  have h : HasDerivAt (fun w : ℂ ↦ c * w) (c * 1) z := (hasDerivAt_id' z).const_mul c
  rw [mul_one] at h
  exact h.const_add a

private lemma hasDerivAt_sq_at (z : ℂ) : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
  have h := hasDerivAt_pow 2 z
  norm_num at h
  exact h

private lemma eventually_hasDerivAt_linearFrac (A B : ℝ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun w ↦ (1 + (A : ℂ) * w) / (1 + (B : ℂ) * w))
      (((A - B : ℝ) : ℂ) / (1 + (B : ℂ) * z) ^ 2) z := by
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + (B : ℂ) * z ≠ 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt).eventually_ne
      (by simp)
  filter_upwards [hne] with z hz
  convert (hasDerivAt_const_add_mul 1 (A : ℂ) z).div
    (hasDerivAt_const_add_mul 1 (B : ℂ) z) hz using 1
  push_cast
  ring

private lemma hasDerivAt_linearFrac_deriv (A B : ℝ) :
    HasDerivAt (fun z : ℂ ↦ ((A - B : ℝ) : ℂ) / (1 + (B : ℂ) * z) ^ 2)
      ((-2 * B * (A - B) : ℝ) : ℂ) 0 := by
  have hden : HasDerivAt (fun z : ℂ ↦ (1 + (B : ℂ) * z) ^ 2) (2 * (B : ℂ)) 0 := by
    convert (hasDerivAt_const_add_mul 1 (B : ℂ) 0).pow 2 using 1
    ring
  convert (hasDerivAt_const (0 : ℂ) ((A - B : ℝ) : ℂ)).div hden (by simp) using 1
  push_cast
  ring

end Helpers

/-! ### 1. Exponential subordinator $\Phi_e(z) = e^z$ -/

section Exp

/-- The exponential Ma–Minda subordinating function $\Phi_e(z) = e^z$. -/
noncomputable def maMindaPhiExp (z : ℂ) : ℂ := Complex.exp z

/-- Definitional formula for `Complex.maMindaPhiExp`. -/
theorem maMindaPhiExp_def : maMindaPhiExp = fun z ↦ Complex.exp z := by
  rfl

@[simp, grind =]
theorem maMindaPhiExp_apply (z : ℂ) : maMindaPhiExp z = Complex.exp z := by
  rfl

/-- `Complex.maMindaPhiExp` takes the value `1` at `0`. -/
theorem maMindaPhiExp_zero : maMindaPhiExp 0 = 1 := by
  simp

/-- `Complex.maMindaPhiExp` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_maMindaPhiExp : DifferentiableOn ℂ maMindaPhiExp (Metric.ball 0 1) := by
  rw [maMindaPhiExp_def]
  exact Complex.differentiable_exp.differentiableOn

/-- First Taylor coefficient at `0` of `Complex.maMindaPhiExp`: $\Phi_e'(0) = 1$. -/
theorem deriv_maMindaPhiExp_zero : deriv maMindaPhiExp 0 = 1 := by
  rw [maMindaPhiExp_def, Complex.deriv_exp, Complex.exp_zero]

/-- Second Taylor coefficient at `0` of `Complex.maMindaPhiExp`: $\Phi_e''(0) / 2 = 1 / 2$. -/
theorem iteratedDeriv_two_maMindaPhiExp_zero_div_two :
    iteratedDeriv 2 maMindaPhiExp 0 / 2 = ((1 / 2 : ℝ) : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, maMindaPhiExp_def, Complex.deriv_exp,
    Complex.deriv_exp, Complex.exp_zero]
  push_cast
  ring

/-- `Complex.maMindaPhiExp` belongs to the normalized Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_maMindaPhiExp : IsNormalizedCaratheodory maMindaPhiExp := by
  refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_maMindaPhiExp, fun z hz ↦ ?_⟩, maMindaPhiExp_zero⟩
  rw [maMindaPhiExp_apply, Complex.exp_re]
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have him : |z.im| < Real.pi / 2 := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    linarith [Real.pi_gt_three]
  exact mul_nonneg (Real.exp_pos z.re).le (Real.cos_pos_of_mem_Ioo (abs_lt.mp him)).le

/-- `Complex.maMindaPhiExp` is univalent (injective) on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_maMindaPhiExp_ball : Set.InjOn maMindaPhiExp (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [maMindaPhiExp_apply, maMindaPhiExp_apply, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨n, hn⟩ := heq
  have him : z₁.im - z₂.im = (n : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hn
    simp only [add_im, mul_im, mul_re, intCast_re, intCast_im, zero_mul, add_zero, ofReal_re,
      ofReal_im, I_re, I_im, mul_one, re_ofNat, im_ofNat, sub_zero] at h
    linarith
  have hlt : |(n : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
    calc |(n : ℝ)| * (2 * Real.pi)
        = |(n : ℝ) * (2 * Real.pi)| := by rw [abs_mul, abs_of_pos Real.two_pi_pos]
      _ = |z₁.im - z₂.im| := by rw [← him]
      _ ≤ |z₁.im| + |z₂.im| := abs_sub _ _
      _ ≤ ‖z₁‖ + ‖z₂‖ := add_le_add (Complex.abs_im_le_norm z₁) (Complex.abs_im_le_norm z₂)
      _ < 1 + 1 := add_lt_add (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
      _ < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hn_abs : |(n : ℝ)| < 1 := by
    have hpos : 0 < 2 * Real.pi := Real.two_pi_pos
    nlinarith
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hn_abs
  have hn_lo : (-1 : ℤ) < n := by exact_mod_cast hlo
  have hn_hi : n < 1 := by exact_mod_cast hhi
  have hn_zero : n = 0 := by omega
  simp [hn, hn_zero]

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiExp` is symmetric with respect to
the real axis. -/
theorem conj_mem_image_maMindaPhiExp :
    ∀ w ∈ maMindaPhiExp '' Metric.ball 0 1, starRingEnd ℂ w ∈ maMindaPhiExp '' Metric.ball 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨starRingEnd ℂ z, ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_conj]
    exact mem_ball_zero_iff.mp hz
  · rw [maMindaPhiExp_apply, maMindaPhiExp_apply, Complex.exp_conj]

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiExp` is starlike with respect to
`1 = maMindaPhiExp 0`. -/
theorem starConvex_image_maMindaPhiExp :
    StarConvex ℝ (1 : ℂ) (maMindaPhiExp '' Metric.ball 0 1) := by
  refine (convex_image_ball_of_re_one_add_mul_deriv_div_pos differentiableOn_maMindaPhiExp
    injOn_maMindaPhiExp_ball fun z hz ↦ ?_).starConvex
    ⟨0, mem_ball_self one_pos, maMindaPhiExp_zero⟩
  rw [maMindaPhiExp_def, Complex.deriv_exp, Complex.deriv_exp,
    mul_div_cancel_right₀ z (Complex.exp_ne_zero z)]
  exact one_add_re_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

end Exp

/-! ### 2. Sine subordinator $\Phi_{\sin}(z) = 1 + \sin z$ -/

section Sine

/-- The sine Ma–Minda subordinating function $\Phi_{\sin}(z) = 1 + \sin z$. -/
noncomputable def maMindaPhiSine (z : ℂ) : ℂ := 1 + Complex.sin z

/-- Definitional formula for `Complex.maMindaPhiSine`. -/
theorem maMindaPhiSine_def : maMindaPhiSine = fun z ↦ 1 + Complex.sin z := by
  rfl

@[simp, grind =]
theorem maMindaPhiSine_apply (z : ℂ) : maMindaPhiSine z = 1 + Complex.sin z := by
  rfl

/-- `Complex.maMindaPhiSine` takes the value `1` at `0`. -/
theorem maMindaPhiSine_zero : maMindaPhiSine 0 = 1 := by
  simp

/-- `Complex.maMindaPhiSine` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_maMindaPhiSine : DifferentiableOn ℂ maMindaPhiSine (Metric.ball 0 1) := by
  rw [maMindaPhiSine_def]
  exact (differentiableOn_const 1).add Complex.differentiable_sin.differentiableOn

private lemma eventually_hasDerivAt_maMindaPhiSine :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt maMindaPhiSine (Complex.cos z) z := by
  rw [maMindaPhiSine_def]
  exact Filter.Eventually.of_forall fun z ↦ (Complex.hasDerivAt_sin z).const_add 1

/-- First Taylor coefficient at `0` of `Complex.maMindaPhiSine`: $\Phi_{\sin}'(0) = 1$. -/
theorem deriv_maMindaPhiSine_zero : deriv maMindaPhiSine 0 = 1 := by
  rw [eventually_hasDerivAt_maMindaPhiSine.self_of_nhds.deriv, Complex.cos_zero]

/-- Second Taylor coefficient at `0` of `Complex.maMindaPhiSine`: $\Phi_{\sin}''(0) / 2 = 0$. -/
theorem iteratedDeriv_two_maMindaPhiSine_zero_div_two :
    iteratedDeriv 2 maMindaPhiSine 0 / 2 = 0 := by
  rw [iteratedDeriv_two_eq_of_eventually_hasDerivAt eventually_hasDerivAt_maMindaPhiSine
    (Complex.hasDerivAt_cos 0)]
  simp

end Sine

/-! ### 3. Bernoulli lemniscate subordinator $\Phi_L(z) = \sqrt{1 + z}$ -/

section Lemniscate

/-- The Bernoulli lemniscate Ma–Minda subordinating function $\Phi_L(z) = \sqrt{1 + z}$. -/
noncomputable def maMindaPhiLemniscate (z : ℂ) : ℂ := (1 + z) ^ ((1 / 2 : ℝ) : ℂ)

/-- Definitional formula for `Complex.maMindaPhiLemniscate`. -/
theorem maMindaPhiLemniscate_def :
    maMindaPhiLemniscate = fun z ↦ (1 + z) ^ ((1 / 2 : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem maMindaPhiLemniscate_apply (z : ℂ) :
    maMindaPhiLemniscate z = (1 + z) ^ ((1 / 2 : ℝ) : ℂ) := by
  rfl

/-- `Complex.maMindaPhiLemniscate` takes the value `1` at `0`. -/
theorem maMindaPhiLemniscate_zero : maMindaPhiLemniscate 0 = 1 := by
  simp

/-- `Complex.maMindaPhiLemniscate` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_maMindaPhiLemniscate :
    DifferentiableOn ℂ maMindaPhiLemniscate (Metric.ball 0 1) := by
  rw [maMindaPhiLemniscate_def]
  exact ((differentiableOn_const 1).add differentiableOn_id).cpow_const fun _ hz ↦
    one_add_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hz)

/-- First Taylor coefficient at `0` of `Complex.maMindaPhiLemniscate`: $\Phi_L'(0) = 1 / 2$. -/
theorem deriv_maMindaPhiLemniscate_zero :
    deriv maMindaPhiLemniscate 0 = ((1 / 2 : ℝ) : ℂ) := by
  have hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z :=
    Filter.Eventually.of_forall fun z ↦ by simpa using (hasDerivAt_id' z).const_add 1
  rw [maMindaPhiLemniscate_def, deriv_cpow_at_zero (by simp) hg, mul_one]

/-- Second Taylor coefficient at `0` of `Complex.maMindaPhiLemniscate`:
$\Phi_L''(0) / 2 = -1 / 8$. -/
theorem iteratedDeriv_two_maMindaPhiLemniscate_zero_div_two :
    iteratedDeriv 2 maMindaPhiLemniscate 0 / 2 = ((-1 / 8 : ℝ) : ℂ) := by
  have hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z :=
    Filter.Eventually.of_forall fun z ↦ by simpa using (hasDerivAt_id' z).const_add 1
  rw [maMindaPhiLemniscate_def,
    iteratedDeriv_two_cpow_div_two (by simp) hg (hasDerivAt_const (0 : ℂ) (1 : ℂ))]
  push_cast
  ring

private lemma sq_maMindaPhiLemniscate {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    maMindaPhiLemniscate z ^ 2 = 1 + z := by
  have hne : 1 + z ≠ 0 := one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  rw [maMindaPhiLemniscate_apply, Complex.cpow_def_of_ne_zero hne, ← Complex.exp_nat_mul]
  have hexp : ((2 : ℕ) : ℂ) * (Complex.log (1 + z) * ((1 / 2 : ℝ) : ℂ)) =
      Complex.log (1 + z) := by
    push_cast
    ring
  rw [hexp, Complex.exp_log hne]

/-- `Complex.maMindaPhiLemniscate` belongs to the normalized Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_maMindaPhiLemniscate :
    IsNormalizedCaratheodory maMindaPhiLemniscate := by
  refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_maMindaPhiLemniscate, fun z hz ↦ ?_⟩, maMindaPhiLemniscate_zero⟩
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : 0 < (1 + z).re := one_add_re_pos_of_norm_lt_one hzn
  have hne : 1 + z ≠ 0 := one_add_ne_zero_of_norm_lt_one hzn
  obtain ⟨harg_lo, harg_hi⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  rw [maMindaPhiLemniscate_apply, Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
  have him_eq : (Complex.log (1 + z) * ((1 / 2 : ℝ) : ℂ)).im = (1 + z).arg / 2 := by
    rw [Complex.mul_im, Complex.log_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    ring
  have him_mem : (Complex.log (1 + z) * ((1 / 2 : ℝ) : ℂ)).im ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [him_eq]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_pos_of_mem_Ioo him_mem).le

/-- `Complex.maMindaPhiLemniscate` is univalent (injective) on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_maMindaPhiLemniscate_ball : Set.InjOn maMindaPhiLemniscate (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hsq := congrArg (fun w : ℂ ↦ w ^ 2) heq
  rw [sq_maMindaPhiLemniscate hz₁, sq_maMindaPhiLemniscate hz₂] at hsq
  exact add_left_cancel hsq

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiLemniscate` is symmetric with
respect to the real axis. -/
theorem conj_mem_image_maMindaPhiLemniscate :
    ∀ w ∈ maMindaPhiLemniscate '' Metric.ball 0 1,
      starRingEnd ℂ w ∈ maMindaPhiLemniscate '' Metric.ball 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  have hre : 0 < (1 + z).re := one_add_re_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have harg : (starRingEnd ℂ (1 + z)).arg ≠ Real.pi := fun hpi ↦ by
    have hlt := (Complex.arg_eq_pi_iff.mp hpi).1
    rw [conj_re] at hlt
    linarith
  refine ⟨starRingEnd ℂ z, ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_conj]
    exact mem_ball_zero_iff.mp hz
  · have hc := Complex.cpow_conj (starRingEnd ℂ (1 + z)) ((1 / 2 : ℝ) : ℂ) harg
    simp only [conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, map_add,
      map_one] at hc
    rw [maMindaPhiLemniscate_apply, maMindaPhiLemniscate_apply, hc]

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiLemniscate` is starlike with
respect to `1 = maMindaPhiLemniscate 0`. -/
theorem starConvex_image_maMindaPhiLemniscate :
    StarConvex ℝ (1 : ℂ) (maMindaPhiLemniscate '' Metric.ball 0 1) := by
  have hf_diff : DifferentiableOn ℂ maMindaPhiLemniscate (Metric.ball 0 1) :=
    differentiableOn_maMindaPhiLemniscate
  refine (convex_image_ball_of_re_one_add_mul_deriv_div_pos hf_diff injOn_maMindaPhiLemniscate_ball
    fun z hz ↦ ?_).starConvex ⟨0, mem_ball_self one_pos, maMindaPhiLemniscate_zero⟩
  have hsq_ev : (fun w ↦ maMindaPhiLemniscate w ^ 2) =ᶠ[𝓝 z] fun w ↦ 1 + w :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ sq_maMindaPhiLemniscate hw
  have h1_ev : (fun w ↦ 2 * maMindaPhiLemniscate w * deriv maMindaPhiLemniscate w) =ᶠ[𝓝 z]
      fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hz, hsq_ev.eventuallyEq_nhds] with w hw heq
    have hfd : HasDerivAt maMindaPhiLemniscate (deriv maMindaPhiLemniscate w) w :=
      (hf_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL : HasDerivAt (fun u ↦ maMindaPhiLemniscate u ^ 2)
        (2 * maMindaPhiLemniscate w * deriv maMindaPhiLemniscate w) w := by
      convert hfd.pow 2 using 1
      ring
    have hR : HasDerivAt (fun u : ℂ ↦ 1 + u) 1 w := by
      simpa using (hasDerivAt_id w).const_add 1
    exact hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
  have h1_z : 2 * maMindaPhiLemniscate z * deriv maMindaPhiLemniscate z = 1 :=
    h1_ev.self_of_nhds
  have hdfz_ne : deriv maMindaPhiLemniscate z ≠ 0 := fun h0 ↦ by
    rw [h0] at h1_z
    norm_num at h1_z
  have hfd_z : HasDerivAt maMindaPhiLemniscate (deriv maMindaPhiLemniscate z) z :=
    (hf_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hf2_z : HasDerivAt (deriv maMindaPhiLemniscate)
      (deriv (deriv maMindaPhiLemniscate) z) z :=
    ((hf_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hprod_d : HasDerivAt (fun w ↦ 2 * maMindaPhiLemniscate w * deriv maMindaPhiLemniscate w)
      (2 * deriv maMindaPhiLemniscate z * deriv maMindaPhiLemniscate z +
        2 * maMindaPhiLemniscate z * deriv (deriv maMindaPhiLemniscate) z) z :=
    (hfd_z.const_mul 2).mul hf2_z
  have h2_z : 2 * deriv maMindaPhiLemniscate z * deriv maMindaPhiLemniscate z +
      2 * maMindaPhiLemniscate z * deriv (deriv maMindaPhiLemniscate) z = 0 :=
    hprod_d.deriv.symm.trans (h1_ev.deriv_eq.trans (deriv_const z (1 : ℂ)))
  have hrel : 2 * (1 + z) * deriv (deriv maMindaPhiLemniscate) z +
      deriv maMindaPhiLemniscate z = 0 := by
    rw [← sq_maMindaPhiLemniscate hz]
    linear_combination maMindaPhiLemniscate z * h2_z - deriv maMindaPhiLemniscate z * h1_z
  have h1z_ne : 1 + z ≠ 0 := one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hquot : 1 + z * deriv (deriv maMindaPhiLemniscate) z / deriv maMindaPhiLemniscate z =
      (1 / 2 : ℂ) + (1 / 2 : ℂ) * (1 + z)⁻¹ := by
    field_simp [hdfz_ne, h1z_ne]
    linear_combination z * hrel
  rw [hquot]
  have hre_pos : 0 < (1 + z).re := one_add_re_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hinv_re : 0 < ((1 + z)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hre_pos (Complex.normSq_pos.mpr h1z_ne)
  have hsplit : ((1 / 2 : ℂ) + (1 / 2 : ℂ) * (1 + z)⁻¹).re =
      1 / 2 + (1 / 2) * ((1 + z)⁻¹).re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, add_re, ofReal_re, re_ofReal_mul]
  rw [hsplit]
  linarith

end Lemniscate

/-! ### 4. Lune subordinator $\Phi_l(z) = z + \sqrt{1 + z^2}$ -/

section Lune

/-- The lune Ma–Minda subordinating function $\Phi_l(z) = z + \sqrt{1 + z^2}$. -/
noncomputable def maMindaPhiLune (z : ℂ) : ℂ := z + (1 + z ^ 2) ^ ((1 / 2 : ℝ) : ℂ)

/-- Definitional formula for `Complex.maMindaPhiLune`. -/
theorem maMindaPhiLune_def : maMindaPhiLune = fun z ↦ z + (1 + z ^ 2) ^ ((1 / 2 : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem maMindaPhiLune_apply (z : ℂ) :
    maMindaPhiLune z = z + (1 + z ^ 2) ^ ((1 / 2 : ℝ) : ℂ) := by
  rfl

/-- `Complex.maMindaPhiLune` takes the value `1` at `0`. -/
theorem maMindaPhiLune_zero : maMindaPhiLune 0 = 1 := by
  simp

/-- `Complex.maMindaPhiLune` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_maMindaPhiLune : DifferentiableOn ℂ maMindaPhiLune (Metric.ball 0 1) := by
  rw [maMindaPhiLune_def]
  refine differentiableOn_id.add
    (((differentiableOn_const 1).add (differentiableOn_id.pow 2)).cpow_const ?_)
  intro z hz
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine one_add_mem_slitPlane_of_norm_lt_one ?_
  rw [norm_pow]
  nlinarith [norm_nonneg z]

private lemma eventually_hasDerivAt_one_add_sq :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun w : ℂ ↦ 1 + w ^ 2) (2 * z) z :=
  Filter.Eventually.of_forall fun z ↦ (hasDerivAt_sq_at z).const_add 1

/-- First Taylor coefficient at `0` of `Complex.maMindaPhiLune`: $\Phi_l'(0) = 1$. -/
theorem deriv_maMindaPhiLune_zero : deriv maMindaPhiLune 0 = 1 := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (1 + z ^ 2) ^ ((1 / 2 : ℝ) : ℂ)) 0 :=
    ((eventually_hasDerivAt_one_add_sq.self_of_nhds).cpow_const (by simp)).differentiableAt
  rw [maMindaPhiLune_def, deriv_fun_add differentiableAt_fun_id h1, deriv_id'',
    deriv_cpow_at_zero (by simp) eventually_hasDerivAt_one_add_sq]
  simp

/-- Second Taylor coefficient at `0` of `Complex.maMindaPhiLune`: $\Phi_l''(0) / 2 = 1 / 2$. -/
theorem iteratedDeriv_two_maMindaPhiLune_zero_div_two :
    iteratedDeriv 2 maMindaPhiLune 0 / 2 = ((1 / 2 : ℝ) : ℂ) := by
  have hslit : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + z ^ 2 ∈ Complex.slitPlane :=
    ((continuous_const.add (continuous_pow 2)).continuousAt).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
  have hEq : deriv maMindaPhiLune =ᶠ[𝓝 0]
      fun z ↦ 1 + deriv (fun w : ℂ ↦ (1 + w ^ 2) ^ ((1 / 2 : ℝ) : ℂ)) z := by
    filter_upwards [hslit] with z hsz
    have hdz : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + w ^ 2) ^ ((1 / 2 : ℝ) : ℂ)) z :=
      (((hasDerivAt_sq_at z).const_add 1).cpow_const hsz).differentiableAt
    rw [maMindaPhiLune_def, deriv_fun_add differentiableAt_fun_id hdz, deriv_id'']
  have h2 : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 0 := by
    have h := (hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ)
    rwa [mul_one] at h
  have hcpow := iteratedDeriv_two_cpow_div_two (α := ((1 / 2 : ℝ) : ℂ)) (by simp)
    eventually_hasDerivAt_one_add_sq h2
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hcpow ⊢
  rw [hEq.deriv_eq, deriv_const_add', hcpow]
  push_cast
  ring

end Lune

/-! ### 5. Reverse lemniscate subordinator $\Phi_{RL}(z)$ -/

section RevLemniscate

/-- The reverse lemniscate Ma–Minda subordinating function
$\Phi_{RL}(z) = \sqrt{2} - (\sqrt{2} - 1)\sqrt{(1 - z) / (1 + 2(\sqrt{2} - 1)z)}$. -/
noncomputable def maMindaPhiRevLemniscate (z : ℂ) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) *
    ((1 - z) / (1 + ((2 * (Real.sqrt 2 - 1) : ℝ) : ℂ) * z)) ^ ((1 / 2 : ℝ) : ℂ)

/-- Definitional formula for `Complex.maMindaPhiRevLemniscate`. -/
theorem maMindaPhiRevLemniscate_def :
    maMindaPhiRevLemniscate = fun z ↦
      ((Real.sqrt 2 : ℝ) : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) *
        ((1 - z) / (1 + ((2 * (Real.sqrt 2 - 1) : ℝ) : ℂ) * z)) ^ ((1 / 2 : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem maMindaPhiRevLemniscate_apply (z : ℂ) :
    maMindaPhiRevLemniscate z =
      ((Real.sqrt 2 : ℝ) : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) *
        ((1 - z) / (1 + ((2 * (Real.sqrt 2 - 1) : ℝ) : ℂ) * z)) ^ ((1 / 2 : ℝ) : ℂ) := by
  rfl

/-- `Complex.maMindaPhiRevLemniscate` takes the value `1` at `0`. -/
theorem maMindaPhiRevLemniscate_zero : maMindaPhiRevLemniscate 0 = 1 := by
  simp

private lemma maMindaPhiRevLemniscate_eq_sub_mul_cpow :
    maMindaPhiRevLemniscate = fun z ↦
      ((Real.sqrt 2 : ℝ) : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) *
        ((1 + ((-1 : ℝ) : ℂ) * z) / (1 + ((2 * (Real.sqrt 2 - 1) : ℝ) : ℂ) * z)) ^
          ((1 / 2 : ℝ) : ℂ) := by
  ext z
  simp [maMindaPhiRevLemniscate_apply, sub_eq_add_neg]

private lemma abs_two_mul_sqrt_two_sub_one_le_one : |2 * (Real.sqrt 2 - 1)| ≤ 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- `Complex.maMindaPhiRevLemniscate` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_maMindaPhiRevLemniscate :
    DifferentiableOn ℂ maMindaPhiRevLemniscate (Metric.ball 0 1) := by
  rw [maMindaPhiRevLemniscate_eq_sub_mul_cpow]
  exact (differentiableOn_const _).sub ((differentiableOn_const _).mul
    (differentiableOn_cpow_linearFrac (by norm_num) abs_two_mul_sqrt_two_sub_one_le_one _))

/-- First Taylor coefficient at `0` of `Complex.maMindaPhiRevLemniscate`:
$\Phi_{RL}'(0) = (5 - 3\sqrt{2}) / 2$. -/
theorem deriv_maMindaPhiRevLemniscate_zero :
    deriv maMindaPhiRevLemniscate 0 = (((5 - 3 * Real.sqrt 2) / 2 : ℝ) : ℂ) := by
  rw [maMindaPhiRevLemniscate_eq_sub_mul_cpow, deriv_const_sub, deriv_const_mul_field,
    deriv_cpow_at_zero (by simp) (eventually_hasDerivAt_linearFrac (-1) (2 * (Real.sqrt 2 - 1)))]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination hsq

/-- Positivity of the first Taylor coefficient of `Complex.maMindaPhiRevLemniscate`:
`0 < (5 - 3 * Real.sqrt 2) / 2`. -/
theorem zero_lt_revLemniscateB1 : 0 < (5 - 3 * Real.sqrt 2) / 2 := by
  have hlt : 3 * Real.sqrt 2 < 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

/-- Second Taylor coefficient at `0` of `Complex.maMindaPhiRevLemniscate`:
$\Phi_{RL}''(0) / 2 = (71 - 51\sqrt{2}) / 8$. -/
theorem iteratedDeriv_two_maMindaPhiRevLemniscate_zero_div_two :
    iteratedDeriv 2 maMindaPhiRevLemniscate 0 / 2 = (((71 - 51 * Real.sqrt 2) / 8 : ℝ) : ℂ) := by
  set a : ℝ := 2 * (Real.sqrt 2 - 1)
  let h : ℂ → ℂ := fun z ↦ ((1 + ((-1 : ℝ) : ℂ) * z) / (1 + (a : ℂ) * z)) ^ ((1 / 2 : ℝ) : ℂ)
  have hd : deriv maMindaPhiRevLemniscate =
      fun z ↦ (-((Real.sqrt 2 - 1 : ℝ) : ℂ)) * deriv h z := by
    ext z
    rw [maMindaPhiRevLemniscate_eq_sub_mul_cpow, deriv_const_sub, deriv_const_mul_field]
    ring
  have h2 : iteratedDeriv 2 maMindaPhiRevLemniscate 0 / 2 =
      -((Real.sqrt 2 - 1 : ℝ) : ℂ) * (iteratedDeriv 2 h 0 / 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const_mul_field,
      iteratedDeriv_succ, iteratedDeriv_one]
    ring
  rw [h2, iteratedDeriv_two_cpow_div_two (by simp) (eventually_hasDerivAt_linearFrac (-1) a)
    (hasDerivAt_linearFrac_deriv (-1) a)]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  dsimp only [a]
  push_cast
  linear_combination (4 - (3 / 2 : ℂ) * (Real.sqrt 2 : ℂ)) * hsq

end RevLemniscate

/-! ### 6. Cardioid subordinator $\Phi_C(z) = 1 + \frac{4}{3} z + \frac{2}{3} z^2$ -/

section Cardioid

/-- The cardioid Ma–Minda subordinating function $\Phi_C(z) = 1 + \frac{4}{3}z + \frac{2}{3}z^2$. -/
noncomputable def maMindaPhiCardioid (z : ℂ) : ℂ := 1 + (4 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2

/-- Definitional formula for `Complex.maMindaPhiCardioid`. -/
theorem maMindaPhiCardioid_def :
    maMindaPhiCardioid = fun z ↦ 1 + (4 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2 := by
  rfl

@[simp, grind =]
theorem maMindaPhiCardioid_apply (z : ℂ) :
    maMindaPhiCardioid z = 1 + (4 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2 := by
  rfl

/-- `Complex.maMindaPhiCardioid` takes the value `1` at `0`. -/
theorem maMindaPhiCardioid_zero : maMindaPhiCardioid 0 = 1 := by
  simp

/-- `Complex.maMindaPhiCardioid` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_maMindaPhiCardioid :
    DifferentiableOn ℂ maMindaPhiCardioid (Metric.ball 0 1) := by
  rw [maMindaPhiCardioid_def]
  exact ((differentiableOn_const 1).add ((differentiableOn_const (4 / 3 : ℂ)).mul
    differentiableOn_id)).add ((differentiableOn_const (2 / 3 : ℂ)).mul (differentiableOn_id.pow 2))

private lemma eventually_hasDerivAt_maMindaPhiCardioid :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt maMindaPhiCardioid ((4 / 3 : ℂ) + (4 / 3 : ℂ) * z) z := by
  rw [maMindaPhiCardioid_def]
  exact Filter.Eventually.of_forall fun z ↦ by
    have h2 : HasDerivAt (fun w : ℂ ↦ (2 / 3 : ℂ) * w ^ 2) ((4 / 3 : ℂ) * z) z := by
      convert (hasDerivAt_sq_at z).const_mul (2 / 3 : ℂ) using 1
      ring
    exact (hasDerivAt_const_add_mul 1 (4 / 3 : ℂ) z).add h2

/-- First Taylor coefficient at `0` of `Complex.maMindaPhiCardioid`: $\Phi_C'(0) = 4 / 3$. -/
theorem deriv_maMindaPhiCardioid_zero : deriv maMindaPhiCardioid 0 = ((4 / 3 : ℝ) : ℂ) := by
  rw [eventually_hasDerivAt_maMindaPhiCardioid.self_of_nhds.deriv]
  push_cast
  ring

/-- Second Taylor coefficient at `0` of `Complex.maMindaPhiCardioid`: $\Phi_C''(0) / 2 = 2 / 3$. -/
theorem iteratedDeriv_two_maMindaPhiCardioid_zero_div_two :
    iteratedDeriv 2 maMindaPhiCardioid 0 / 2 = ((2 / 3 : ℝ) : ℂ) := by
  rw [iteratedDeriv_two_eq_of_eventually_hasDerivAt eventually_hasDerivAt_maMindaPhiCardioid
    (hasDerivAt_const_add_mul (4 / 3 : ℂ) (4 / 3 : ℂ) 0)]
  push_cast
  ring

/-- `Complex.maMindaPhiCardioid` belongs to the normalized Carathéodory class $\mathcal{P}$. -/
theorem isNormalizedCaratheodory_maMindaPhiCardioid :
    IsNormalizedCaratheodory maMindaPhiCardioid := by
  refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_maMindaPhiCardioid, fun z hz ↦ ?_⟩, maMindaPhiCardioid_zero⟩
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hns : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h1 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hre_id : (maMindaPhiCardioid z).re =
      (2 / 3) * (1 - z.re ^ 2 - z.im ^ 2) + (4 / 3) * (z.re + 1 / 2) ^ 2 := by
    simp only [maMindaPhiCardioid_apply, add_re, one_re, sq, mul_re, div_ofNat_re, div_ofNat_im,
      re_ofNat, im_ofNat]
    ring
  rw [hre_id]
  nlinarith [sq_nonneg (z.re + 1 / 2)]

end Cardioid

/-! ### 7. Booth lemniscate subordinator $\Phi_{\mathcal{BS}}(\alpha, z)$ -/

section Booth

/-- The Booth lemniscate Ma–Minda subordinating function
$\Phi_{\mathcal{BS}}(\alpha, z) = 1 + z / (1 - \alpha z^2)$. -/
noncomputable def maMindaPhiBooth (α : ℝ) (z : ℂ) : ℂ := 1 + z / (1 - (α : ℂ) * z ^ 2)

/-- Definitional formula for `Complex.maMindaPhiBooth`. -/
theorem maMindaPhiBooth_def (α : ℝ) :
    maMindaPhiBooth α = fun z ↦ 1 + z / (1 - (α : ℂ) * z ^ 2) := by
  rfl

@[simp, grind =]
theorem maMindaPhiBooth_apply (α : ℝ) (z : ℂ) :
    maMindaPhiBooth α z = 1 + z / (1 - (α : ℂ) * z ^ 2) := by
  rfl

/-- `Complex.maMindaPhiBooth α` takes the value `1` at `0`. -/
theorem maMindaPhiBooth_zero (α : ℝ) : maMindaPhiBooth α 0 = 1 := by
  simp

/-- `Complex.maMindaPhiBooth α` is complex differentiable on `Metric.ball (0 : ℂ) 1` whenever
`|α| ≤ 1`. -/
theorem differentiableOn_maMindaPhiBooth {α : ℝ} (hα : |α| ≤ 1) :
    DifferentiableOn ℂ (maMindaPhiBooth α) (Metric.ball 0 1) := by
  rw [maMindaPhiBooth_def]
  refine (differentiableOn_const 1).add (differentiableOn_id.div ?_ ?_)
  · exact (differentiableOn_const 1).sub
      ((differentiableOn_const (α : ℂ)).mul (differentiableOn_id.pow 2))
  · intro z hz
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm : ‖-((α : ℂ) * z ^ 2)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg z, abs_nonneg α]
    simpa [sub_eq_add_neg] using one_add_ne_zero_of_norm_lt_one hnorm

private lemma eventually_hasDerivAt_maMindaPhiBooth (α : ℝ) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt (maMindaPhiBooth α)
        ((1 + (α : ℂ) * z ^ 2) / (1 - (α : ℂ) * z ^ 2) ^ 2) z := by
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - (α : ℂ) * z ^ 2 ≠ 0 :=
    ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt).eventually_ne
      (by simp)
  filter_upwards [hne] with z hz
  have hden := ((hasDerivAt_sq_at z).const_mul (α : ℂ)).const_sub 1
  have hq := ((hasDerivAt_id' z).div hden hz).const_add 1
  rw [maMindaPhiBooth_def]
  convert hq using 1
  ring

/-- First Taylor coefficient at `0` of `Complex.maMindaPhiBooth α`:
$\Phi_{\mathcal{BS}}'(\alpha, 0) = 1$. -/
theorem deriv_maMindaPhiBooth_zero (α : ℝ) : deriv (maMindaPhiBooth α) 0 = 1 := by
  rw [(eventually_hasDerivAt_maMindaPhiBooth α).self_of_nhds.deriv]
  simp

/-- Second Taylor coefficient at `0` of `Complex.maMindaPhiBooth α`:
$\Phi_{\mathcal{BS}}''(\alpha, 0) / 2 = 0$. -/
theorem iteratedDeriv_two_maMindaPhiBooth_zero_div_two (α : ℝ) :
    iteratedDeriv 2 (maMindaPhiBooth α) 0 / 2 = 0 := by
  have hsq : HasDerivAt (fun z : ℂ ↦ z ^ 2) 0 0 := by simpa using hasDerivAt_sq_at 0
  have hnum : HasDerivAt (fun z : ℂ ↦ 1 + (α : ℂ) * z ^ 2) 0 0 := by
    have h := (hsq.const_mul (α : ℂ)).const_add 1
    rwa [mul_zero] at h
  have hden : HasDerivAt (fun z : ℂ ↦ (1 - (α : ℂ) * z ^ 2) ^ 2) 0 0 := by
    convert ((hsq.const_mul (α : ℂ)).const_sub 1).pow 2 using 1
    ring
  have h2 : HasDerivAt
      (fun z : ℂ ↦ (1 + (α : ℂ) * z ^ 2) / (1 - (α : ℂ) * z ^ 2) ^ 2) 0 0 := by
    convert hnum.div hden (by simp) using 1
    simp
  rw [iteratedDeriv_two_eq_of_eventually_hasDerivAt (eventually_hasDerivAt_maMindaPhiBooth α) h2,
    zero_div]

end Booth

/-! ### 8. Scaled linear subordinator $\Phi_{\mathrm{lin}, c}(z) = 1 + c z$ -/

section ScaledLinear

/-- The scaled linear Ma–Minda subordinating function $\Phi_{\mathrm{lin}, c}(z) = 1 + c z$. -/
noncomputable def maMindaPhiScaledLinear (c : ℝ) (z : ℂ) : ℂ := 1 + (c : ℂ) * z

/-- Definitional formula for `Complex.maMindaPhiScaledLinear`. -/
theorem maMindaPhiScaledLinear_def (c : ℝ) :
    maMindaPhiScaledLinear c = fun z ↦ 1 + (c : ℂ) * z := by
  rfl

@[simp, grind =]
theorem maMindaPhiScaledLinear_apply (c : ℝ) (z : ℂ) :
    maMindaPhiScaledLinear c z = 1 + (c : ℂ) * z := by
  rfl

/-- `Complex.maMindaPhiScaledLinear c` takes the value `1` at `0`. -/
theorem maMindaPhiScaledLinear_zero (c : ℝ) : maMindaPhiScaledLinear c 0 = 1 := by
  simp

/-- `Complex.maMindaPhiScaledLinear c` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_maMindaPhiScaledLinear (c : ℝ) :
    DifferentiableOn ℂ (maMindaPhiScaledLinear c) (Metric.ball 0 1) := by
  rw [maMindaPhiScaledLinear_def]
  exact (differentiableOn_const 1).add ((differentiableOn_const (c : ℂ)).mul differentiableOn_id)

/-- First Taylor coefficient at `0` of `Complex.maMindaPhiScaledLinear c`:
$\Phi_{\mathrm{lin}, c}'(0) = c$. -/
theorem deriv_maMindaPhiScaledLinear_zero (c : ℝ) :
    deriv (maMindaPhiScaledLinear c) 0 = (c : ℂ) := by
  rw [maMindaPhiScaledLinear_def, (hasDerivAt_const_add_mul 1 (c : ℂ) 0).deriv]

/-- Second Taylor coefficient at `0` of `Complex.maMindaPhiScaledLinear c`:
$\Phi_{\mathrm{lin}, c}''(0) / 2 = 0$. -/
theorem iteratedDeriv_two_maMindaPhiScaledLinear_zero_div_two (c : ℝ) :
    iteratedDeriv 2 (maMindaPhiScaledLinear c) 0 / 2 = 0 := by
  rw [maMindaPhiScaledLinear_def,
    iteratedDeriv_two_eq_of_eventually_hasDerivAt
      (Filter.Eventually.of_forall (hasDerivAt_const_add_mul 1 (c : ℂ)))
      (hasDerivAt_const 0 (c : ℂ)),
    zero_div]

/-- For `0 < c`, `Complex.maMindaPhiScaledLinear c` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_maMindaPhiScaledLinear_ball {c : ℝ} (hc : 0 < c) :
    Set.InjOn (maMindaPhiScaledLinear c) (Metric.ball 0 1) := by
  intro z₁ _ z₂ _ heq
  rw [maMindaPhiScaledLinear_apply, maMindaPhiScaledLinear_apply] at heq
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr hc.ne') (add_left_cancel heq)

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiScaledLinear c` is symmetric with
respect to the real axis. -/
theorem conj_mem_image_maMindaPhiScaledLinear (c : ℝ) :
    ∀ w ∈ maMindaPhiScaledLinear c '' Metric.ball 0 1,
      starRingEnd ℂ w ∈ maMindaPhiScaledLinear c '' Metric.ball 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨starRingEnd ℂ z, ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_conj]
    exact mem_ball_zero_iff.mp hz
  · simp [maMindaPhiScaledLinear_apply]

/-- The image of `Metric.ball (0 : ℂ) 1` under `Complex.maMindaPhiScaledLinear c` is starlike with
respect to `1 = maMindaPhiScaledLinear c 0`. -/
theorem starConvex_image_maMindaPhiScaledLinear (c : ℝ) :
    StarConvex ℝ (1 : ℂ) (maMindaPhiScaledLinear c '' Metric.ball 0 1) := by
  rintro _ ⟨z, hz, rfl⟩ a b ha hb hab
  refine ⟨b • z, ?_, ?_⟩
  · have hmem := convex_ball (0 : ℂ) 1 (mem_ball_self one_pos) hz ha hb hab
    simpa using hmem
  · simp only [maMindaPhiScaledLinear_apply, Complex.real_smul]
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination -hab_c

end ScaledLinear

end Papers.arxiv_2606_13112
