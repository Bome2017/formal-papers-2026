module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva-Maria Graefe, "Imaginary Barrier, Real
   Transfer: Non-Hermitian Dynamical Tunnelling", arXiv:2608.16545 (v1),
   https://arxiv.org/abs/2608.16545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2608_16545.SquareWell

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.CauSeqFilter
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Sqrt

/-!
# Large-Absorption Decoupling Limit of the Absorbing Infinite Square Well

Formalization of the asymptotic `Γ₀ → ∞` decoupling of the non-Hermitian infinite square well on
`[-L, L]` with central absorbing barrier `(-a, a)` from Eva-Maria Graefe, *"Imaginary Barrier,
Real Transfer: Non-Hermitian Dynamical Tunnelling"* (`arXiv:2608.16545v1`), under standard Lean
axioms.

## Main declarations

* `sq_im_sqrt_ge`, `norm_cos_div_sin_le_of_one_le_abs_im`,
  `norm_sin_div_cos_le_of_one_le_abs_im`: branch-independent square-root imaginary growth and
  complex trigonometric ratio bounds for `1 ≤ |z.im|`.
* `outerWellEigenenergy`, `tendsto_even_or_odd_real_branch`: limiting real outer-well energies
  `ℏ^2 π^2 j^2 / (2 m (L - a)^2)` for convergent branches of `evenQuantCond` or `oddQuantCond`.
* `paper_outerWellEnergy_erratum`: Case-1 erratum disproof for Eq. (110), which omits the factor
  `2` in the denominator.
* `exists_outerWell_branches`, `exists_outerWell_eigenpair_branches`: Banach fixed-point
  (`ContractingWith.fixedPoint`) existence of distinct even and odd branches converging to each
  `outerWellEigenenergy L a m ℏ j` (`j ≥ 1`).
* `innerBarrierDecayEnergy`, `tendsto_decay_branch_even`, `tendsto_decay_branch_odd`: limiting
  decaying inner-barrier energies `ℏ^2 π^2 j^2 / (8 m a^2) - i Γ₀` (Eq. 114).
* `paper_decayWaveNumber_erratum`: Case-1 erratum disproof for the prose formula `k̃_n = nπ/a` at
  `dynamical_tunneling_absorbing_barrier.tex:112`, together with the sharp equivalence
  `(sin (a * kt) = 0 ∨ cos (a * kt) = 0) ↔ ∃ j : ℤ, kt = j * π / (2 * a)`.
* `exists_decay_branch`, `exists_decay_eigenpair_branch`: Banach fixed-point existence of decaying
  branches (even for odd `j`, odd for even `j`) converging after shifting by `+i Γ₀` to
  `innerBarrierDecayEnergy a m ℏ j` (`j ≥ 1`).

## Source correspondence

* `dynamical_tunneling_absorbing_barrier.tex:106-117` (Eqs. 110, 114, and Fig. 3 `Box_abs.pdf`).

## Formalization Notes

* Eq. (110) (`dynamical_tunneling_absorbing_barrier.tex:110`, `arXiv:2608.16545v1`): writes
  `E_{j, real}^{(∞)} = ħ^2 π^2 j^2 / (m (L - a)^2)`, omitting the factor `2` in the denominator
  (the true energy `ħ^2 π^2 j^2 / (2 m (L - a)^2)` matches the dashed lines in Fig. 3).
* `dynamical_tunneling_absorbing_barrier.tex:112` (`arXiv:2608.16545v1`): writes that
  `sin (a k̃) = 0` or `cos (a k̃) = 0` means `k̃_n = n π / a`, omitting the factor `2` in the
  denominator (the true wave numbers are `j π / (2 a)`, matching Eq. 114).
-/

public section

namespace Papers.arxiv_2608_16545

open Complex Filter Metric Set Topology
open scoped NNReal

/-! ### 1. Square-Root Imaginary Growth and Complex Trigonometric Bounds -/

/-- Exact formula for `w.im^2` in terms of `‖z‖` and `z.re` when `w^2 = z`. -/
theorem sq_im_eq_of_sq_eq {z w : ℂ} (hw : w ^ 2 = z) :
    w.im ^ 2 = (‖z‖ - z.re) / 2 := by
  have hn : ‖z‖ = w.re ^ 2 + w.im ^ 2 := by
    rw [← hw, norm_pow, Complex.sq_norm, Complex.normSq_apply]; ring
  have hr : z.re = w.re ^ 2 - w.im ^ 2 := by rw [← hw, sq, Complex.mul_re]; ring
  linarith

/-- Branch-independent lower bound `w.im^2 ≥ (|z.im| - |z.re|) / 2` for `w^2 = z`. -/
theorem sq_im_sqrt_ge {z w : ℂ} (hw : w ^ 2 = z) :
    (|z.im| - |z.re|) / 2 ≤ w.im ^ 2 := by
  rw [sq_im_eq_of_sq_eq hw]; linarith [Complex.abs_im_le_norm z, le_abs_self z.re]

/-- If `w t ^ 2 = z t`, `(z t).re` stays eventually bounded, and `|(z t).im| → ∞`, then
`|(w t).im| → ∞`. -/
theorem tendsto_abs_im_of_sq_tendsto {α : Type*} {l : Filter α} {z w : α → ℂ}
    (hw : ∀ t, w t ^ 2 = z t) (hre : ∃ C : ℝ, ∀ᶠ t in l, |(z t).re| ≤ C)
    (him : Tendsto (fun t ↦ |(z t).im|) l atTop) :
    Tendsto (fun t ↦ |(w t).im|) l atTop := by
  rcases hre with ⟨C, hC⟩
  rw [Filter.tendsto_atTop] at him ⊢; intro B
  filter_upwards [hC, him (2 * (max B 0) ^ 2 + C)] with t htC htM
  have hsq := sq_im_sqrt_ge (hw t)
  have hB : (max B 0) ^ 2 ≤ |(w t).im| ^ 2 := by rw [sq_abs]; linarith
  exact (le_max_left B 0).trans (by nlinarith [abs_nonneg (w t).im, le_max_right B 0])

/-- Under the hypotheses of `tendsto_abs_im_of_sq_tendsto`, `‖w t‖ → ∞`. -/
theorem tendsto_norm_of_sq_tendsto {α : Type*} {l : Filter α} {z w : α → ℂ}
    (hw : ∀ t, w t ^ 2 = z t) (hre : ∃ C : ℝ, ∀ᶠ t in l, |(z t).re| ≤ C)
    (him : Tendsto (fun t ↦ |(z t).im|) l atTop) :
    Tendsto (fun t ↦ ‖w t‖) l atTop :=
  tendsto_atTop_mono (fun t ↦ Complex.abs_im_le_norm (w t))
    (tendsto_abs_im_of_sq_tendsto hw hre him)

private lemma two_norm_exp_pm (z s : ℂ) (hs : ‖s‖ = 1) :
    Real.exp |z.im| - Real.exp (-|z.im|) ≤
        ‖Complex.exp (-z * Complex.I) + s * Complex.exp (z * Complex.I)‖ ∧
      ‖Complex.exp (-z * Complex.I) + s * Complex.exp (z * Complex.I)‖ ≤
        Real.exp |z.im| + Real.exp (-|z.im|) := by
  have hn1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hn2 : ‖s * Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [norm_mul, hs, one_mul, Complex.norm_exp]; simp [Complex.mul_re]
  have hrev := abs_norm_sub_norm_le
    (Complex.exp (-z * Complex.I)) (-(s * Complex.exp (z * Complex.I)))
  rw [norm_neg, sub_neg_eq_add, hn1, hn2] at hrev
  have htri := norm_add_le (Complex.exp (-z * Complex.I)) (s * Complex.exp (z * Complex.I))
  rw [hn1, hn2] at htri
  rcases le_total 0 z.im with hy | hy
  · rw [abs_of_nonneg hy]
    have hexp := Real.exp_le_exp.mpr (by linarith : -z.im ≤ z.im)
    rw [abs_of_nonneg (sub_nonneg.mpr hexp)] at hrev; exact ⟨hrev, htri⟩
  · rw [abs_of_nonpos hy, neg_neg]
    have hexp := Real.exp_le_exp.mpr (by linarith : z.im ≤ -z.im)
    rw [abs_of_nonpos (sub_nonpos.mpr hexp), neg_sub] at hrev; exact ⟨hrev, by linarith⟩

private lemma two_norm_sin_bounds (z : ℂ) :
    Real.exp |z.im| - Real.exp (-|z.im|) ≤ 2 * ‖Complex.sin z‖ ∧
      2 * ‖Complex.sin z‖ ≤ Real.exp |z.im| + Real.exp (-|z.im|) := by
  have h := congrArg norm (Complex.two_sin z)
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    show Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I) =
      Complex.exp (-z * Complex.I) + (-1 : ℂ) * Complex.exp (z * Complex.I) by ring] at h
  rw [h]; exact two_norm_exp_pm z (-1) (by simp)

private lemma two_norm_cos_bounds (z : ℂ) :
    Real.exp |z.im| - Real.exp (-|z.im|) ≤ 2 * ‖Complex.cos z‖ ∧
      2 * ‖Complex.cos z‖ ≤ Real.exp |z.im| + Real.exp (-|z.im|) := by
  have h := congrArg norm (Complex.two_cos z)
  rw [norm_mul, Complex.norm_ofNat, add_comm,
    show Complex.exp (-z * Complex.I) + Complex.exp (z * Complex.I) =
      Complex.exp (-z * Complex.I) + (1 : ℂ) * Complex.exp (z * Complex.I) by ring] at h
  rw [h]; exact two_norm_exp_pm z 1 norm_one

private lemma norm_sin_cos_le_exp_of_im_le {z : ℂ} {B : ℝ} (hz : |z.im| ≤ B) :
    ‖Complex.sin z‖ ≤ Real.exp B ∧ ‖Complex.cos z‖ ≤ Real.exp B := by
  have h1 := Real.exp_le_exp.mpr hz
  have h2 := Real.exp_le_exp.mpr (by linarith [abs_nonneg z.im] : -|z.im| ≤ |z.im|)
  exact ⟨by linarith [(two_norm_sin_bounds z).2], by linarith [(two_norm_cos_bounds z).2]⟩

private lemma exp_sub_neg_ge_one {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ Real.exp u - Real.exp (-u) ∧
      Real.exp u + Real.exp (-u) ≤ 2 * (Real.exp u - Real.exp (-u)) := by
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have he_u : Real.exp 1 ≤ Real.exp u := Real.exp_le_exp.mpr hu
  have he_neg : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2u : (3 : ℝ) ≤ Real.exp u * Real.exp u := by
    nlinarith [mul_self_le_mul_self (by linarith) he_u]
  have hinv : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3neg : 3 * Real.exp (-u) ≤ Real.exp u := by
    nlinarith [mul_le_mul_of_nonneg_right h2u (Real.exp_pos (-u)).le]
  exact ⟨by linarith, by linarith⟩

/-- For `1 ≤ |z.im|`, `Complex.sin z ≠ 0`. -/
theorem sin_ne_zero_of_one_le_abs_im {z : ℂ} (hz : 1 ≤ |z.im|) : Complex.sin z ≠ 0 := fun hs ↦ by
  have h := (two_norm_sin_bounds z).1; have h1 := (exp_sub_neg_ge_one hz).1
  rw [hs, norm_zero, mul_zero] at h; linarith

/-- For `1 ≤ |z.im|`, `Complex.cos z ≠ 0`. -/
theorem cos_ne_zero_of_one_le_abs_im {z : ℂ} (hz : 1 ≤ |z.im|) : Complex.cos z ≠ 0 := fun hc ↦ by
  have h := (two_norm_cos_bounds z).1; have h1 := (exp_sub_neg_ge_one hz).1
  rw [hc, norm_zero, mul_zero] at h; linarith

/-- For `1 ≤ |z.im|`, `‖Complex.cos z / Complex.sin z‖ ≤ 2`. -/
theorem norm_cos_div_sin_le_of_one_le_abs_im {z : ℂ} (hz : 1 ≤ |z.im|) :
    ‖Complex.cos z / Complex.sin z‖ ≤ 2 := by
  have hs := two_norm_sin_bounds z; have hc := two_norm_cos_bounds z
  have hexp := exp_sub_neg_ge_one hz
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sin_ne_zero_of_one_le_abs_im hz))]; linarith

/-- For `1 ≤ |z.im|`, `‖Complex.sin z / Complex.cos z‖ ≤ 2`. -/
theorem norm_sin_div_cos_le_of_one_le_abs_im {z : ℂ} (hz : 1 ≤ |z.im|) :
    ‖Complex.sin z / Complex.cos z‖ ≤ 2 := by
  have hs := two_norm_sin_bounds z; have hc := two_norm_cos_bounds z
  have hexp := exp_sub_neg_ge_one hz
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (cos_ne_zero_of_one_le_abs_im hz))]; linarith

private lemma norm_sin_cos_ge_half {z : ℂ} (hz : 1 ≤ |z.im|) :
    (1 / 2 : ℝ) ≤ ‖Complex.sin z‖ ∧ (1 / 2 : ℝ) ≤ ‖Complex.cos z‖ := by
  have h1 := (exp_sub_neg_ge_one hz).1
  exact ⟨by linarith [(two_norm_sin_bounds z).1], by linarith [(two_norm_cos_bounds z).1]⟩

private lemma norm_cos_le_two_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Complex.cos w‖ ≤ 2 := by
  have him : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
  have he1 : Real.exp |w.im| ≤ Real.exp 1 := Real.exp_le_exp.mpr him
  have he2 : Real.exp (-|w.im|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg w.im])
  linarith [(two_norm_cos_bounds w).2, Real.exp_one_lt_d9]

private lemma norm_sin_le_two_mul_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sin w‖ ≤ 2 * ‖w‖ := by
  have hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖deriv Complex.sin z‖ ≤ 2 := fun z hz ↦ by
    rw [(Complex.hasDerivAt_sin z).deriv]
    exact norm_cos_le_two_of_norm_le_one (by simpa [mem_closedBall, dist_zero_right] using hz)
  simpa using (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (Complex.hasDerivAt_sin z).differentiableAt) hbd
    (mem_closedBall_self zero_le_one) (by simpa [mem_closedBall, dist_zero_right] using hw)

private lemma norm_cos_sub_one_le_two_sq {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.cos w - 1‖ ≤ 2 * ‖w‖ ^ 2 := by
  have hbd : ∀ z ∈ closedBall (0 : ℂ) ‖w‖, ‖deriv Complex.cos z‖ ≤ 2 * ‖w‖ := fun z hz ↦ by
    have hz1 : ‖z‖ ≤ ‖w‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    rw [(Complex.hasDerivAt_cos z).deriv, norm_neg]
    exact (norm_sin_le_two_mul_of_norm_le_one (hz1.trans hw)).trans (by linarith)
  simpa [sq, mul_assoc] using (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (Complex.hasDerivAt_cos z).differentiableAt) hbd
    (mem_closedBall_self (norm_nonneg w)) (by simp [mem_closedBall, dist_zero_right])

private lemma eq_zero_of_even_norm_sq_tendsto {f : ℂ → ℂ} {w : ℝ → ℂ} {w_inf : ℂ}
    (hf : Continuous f) (heven : ∀ z, ‖f (-z)‖ = ‖f z‖)
    (hw : Tendsto (fun t ↦ w t ^ 2) atTop (nhds (w_inf ^ 2)))
    (hf0 : Tendsto (fun t ↦ f (w t)) atTop (nhds 0)) : f w_inf = 0 := by
  by_contra hne
  have hε : 0 < ‖f w_inf‖ / 2 := div_pos (norm_pos_iff.mpr hne) two_pos
  rcases Metric.continuousAt_iff.mp (hf.continuousAt (x := w_inf)) _ hε with ⟨δ₁, hδ₁, hB₁⟩
  rcases Metric.continuousAt_iff.mp (hf.continuousAt (x := -w_inf)) _ hε with ⟨δ₂, hδ₂, hB₂⟩
  set δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub : Tendsto (fun t ↦ w t ^ 2 - w_inf ^ 2) atTop (nhds 0) := by
    rw [← sub_self (w_inf ^ 2)]; exact hw.sub_const (w_inf ^ 2)
  have hnorm : Tendsto (fun t ↦ ‖w t ^ 2 - w_inf ^ 2‖) atTop (nhds 0) := by
    simpa [norm_zero] using hsub.norm
  have hprod : Tendsto (fun t ↦ ‖w t - w_inf‖ * ‖w t + w_inf‖) atTop (nhds 0) :=
    hnorm.congr fun t ↦ by rw [← norm_mul]; congr 1; ring
  have hsmall : ∀ᶠ t in atTop, ‖w t - w_inf‖ * ‖w t + w_inf‖ < δ ^ 2 := by
    simpa [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      using (Metric.tendsto_nhds.mp hprod) (δ ^ 2) (sq_pos_of_pos hδ)
  have hfsmall : ∀ᶠ t in atTop, ‖f (w t)‖ < ‖f w_inf‖ / 2 := by
    simpa [dist_zero_right] using (Metric.tendsto_nhds.mp hf0) (‖f w_inf‖ / 2) hε
  obtain ⟨t, ht_prod, ht_f⟩ := (hsmall.and hfsmall).exists
  have hnear : ‖w t - w_inf‖ < δ ∨ ‖w t + w_inf‖ < δ := by
    by_contra! hge
    have : δ * δ ≤ ‖w t - w_inf‖ * ‖w t + w_inf‖ := mul_le_mul hge.1 hge.2 hδ.le (norm_nonneg _)
    linarith [sq δ]
  rcases hnear with h1 | h2
  · have hlt : ‖f (w t) - f w_inf‖ < ‖f w_inf‖ / 2 := by
      simpa [dist_eq_norm] using hB₁ (by simpa [dist_eq_norm] using h1.trans_le (min_le_left _ _))
    linarith [show ‖f w_inf‖ - ‖f (w t)‖ ≤ ‖f (w t) - f w_inf‖ by
      simpa [norm_sub_rev] using norm_sub_norm_le (f w_inf) (f (w t))]
  · have hlt : ‖f (w t) - f (-w_inf)‖ < ‖f w_inf‖ / 2 := by
      simpa [dist_eq_norm] using
        hB₂ (by simpa [dist_eq_norm, sub_neg_eq_add] using h2.trans_le (min_le_right _ _))
    have hlb : ‖f (-w_inf)‖ - ‖f (w t)‖ ≤ ‖f (w t) - f (-w_inf)‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (f (-w_inf)) (f (w t))
    rw [heven] at hlb; linarith

private lemma tendsto_abs_im_of_shift {c σ : ℝ} (hc : 0 < c) (hσ : σ ≠ 0)
    {f w : ℝ → ℂ} {f_lim : ℂ} (hlim : Tendsto f atTop (nhds f_lim))
    (hw : ∀ t, w t ^ 2 = ((c : ℝ) : ℂ) * (f t + Complex.I * ((σ * t : ℝ) : ℂ))) :
    Tendsto (fun t ↦ |(w t).im|) atTop atTop ∧ Tendsto (fun t ↦ ‖w t‖) atTop atTop := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ t in atTop, ‖f t‖ ≤ M := by
    refine ⟨‖f_lim‖ + 1, ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp hlim) 1 zero_lt_one] with t ht
    rw [dist_eq_norm] at ht; linarith [norm_sub_norm_le (f t) f_lim]
  have hre : ∃ C : ℝ, ∀ᶠ t in atTop,
      |(((c : ℝ) : ℂ) * (f t + Complex.I * ((σ * t : ℝ) : ℂ))).re| ≤ C := by
    refine ⟨c * M, ?_⟩
    filter_upwards [hM] with t ht
    rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos hc]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ht) hc.le
  have him : Tendsto (fun t ↦
      |(((c : ℝ) : ℂ) * (f t + Complex.I * ((σ * t : ℝ) : ℂ))).im|) atTop atTop := by
    rw [Filter.tendsto_atTop]; intro B
    filter_upwards [hM, eventually_ge_atTop ((M + max B 0 / c) / |σ|)] with t htM ht
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hc]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    have hσ_abs : 0 < |σ| := abs_pos.mpr hσ
    have h1 : M + max B 0 / c ≤ |σ| * t := by
      rw [← mul_div_cancel₀ (M + max B 0 / c) hσ_abs.ne']
      exact mul_le_mul_of_nonneg_left ht hσ_abs.le
    have hle : |(f t).im| ≤ M := (Complex.abs_im_le_norm _).trans htM
    have h2 : max B 0 / c ≤ |(f t).im + σ * t| := by
      rcases le_total 0 σ with hσp | hσn
      · rw [abs_of_nonneg hσp] at h1
        exact (by linarith [(abs_le.mp hle).1] : max B 0 / c ≤ _).trans (le_abs_self _)
      · rw [abs_of_nonpos hσn] at h1
        exact (by linarith [(abs_le.mp hle).2] : max B 0 / c ≤ -_).trans (neg_le_abs _)
    have hmul := mul_le_mul_of_nonneg_left h2 hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at hmul; exact (le_max_left B 0).trans hmul
  exact ⟨tendsto_abs_im_of_sq_tendsto hw hre him, tendsto_norm_of_sq_tendsto hw hre him⟩

private lemma bdd_of_sq_tendsto {c : ℝ} (hc : 0 < c) {f w : ℝ → ℂ} {f_lim : ℂ}
    (hlim : Tendsto f atTop (nhds f_lim)) (hw : ∀ t, w t ^ 2 = ((c : ℝ) : ℂ) * f t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop, ‖w t‖ ≤ K := by
  refine ⟨Real.sqrt (c * (‖f_lim‖ + 1)), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp hlim) 1 zero_lt_one] with t ht
  rw [dist_eq_norm] at ht
  have hle : ‖f t‖ ≤ ‖f_lim‖ + 1 := by linarith [norm_sub_norm_le (f t) f_lim]
  have hsq : ‖w t‖ ^ 2 ≤ c * (‖f_lim‖ + 1) := by
    rw [← norm_pow, hw t, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left hle hc.le
  exact Real.le_sqrt_of_sq_le hsq

private lemma factor_div_eq {u v c₁ c₂ d₁ d₂ : ℂ} (hv : v ≠ 0) (hc₁ : c₁ ≠ 0)
    (heq : u * c₂ * d₂ = v * c₁ * d₁) : d₁ = (u / v) * c₂ * (d₂ / c₁) := by
  field_simp [hv, hc₁]; linear_combination -heq

/-! ### 2. Outer-Well Real Decoupling Limit and Erratum -/

/-- Exact real outer-well eigenenergy `ℏ^2 π^2 j^2 / (2 m (L - a)^2)` for a well of width
`L - a`. -/
noncomputable def outerWellEigenenergy (L a m ℏ : ℝ) (j : ℕ) : ℝ :=
  ℏ ^ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 / (2 * m * (L - a) ^ 2)

/-- Unapplied defining identity for `outerWellEigenenergy`. -/
theorem outerWellEigenenergy_def (L a m ℏ : ℝ) :
    outerWellEigenenergy L a m ℏ =
      fun j : ℕ ↦ ℏ ^ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 / (2 * m * (L - a) ^ 2) := by rfl

/-- Pointwise defining identity for `outerWellEigenenergy`. -/
@[simp] theorem outerWellEigenenergy_apply (L a m ℏ : ℝ) (j : ℕ) :
    outerWellEigenenergy L a m ℏ j =
      ℏ ^ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 / (2 * m * (L - a) ^ 2) := by rfl

/-- As `Γ₀ → ∞`, any convergent branch `E Γ₀ → E_inf` of `evenQuantCond` or `oddQuantCond`
satisfies `sin ((L - a) * waveNumber m ℏ E_inf) = 0`, and hence `E_inf` is one of the real
outer-well eigenenergies `outerWellEigenenergy L a m ℏ j`. -/
theorem tendsto_even_or_odd_real_branch {L a m ℏ : ℝ} {E : ℝ → ℂ} {E_inf : ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hlim : Tendsto E atTop (nhds E_inf))
    (hq : ∀ᶠ Γ₀ in atTop,
      evenQuantCond L a m ℏ Γ₀ (E Γ₀) ∨ oddQuantCond L a m ℏ Γ₀ (E Γ₀)) :
    Complex.sin (((L - a : ℝ) : ℂ) * waveNumber m ℏ E_inf) = 0 ∧
      ∃ j : ℕ, E_inf = (outerWellEigenenergy L a m ℏ j : ℂ) := by
  set k : ℝ → ℂ := fun Γ₀ ↦ waveNumber m ℏ (E Γ₀)
  set kt : ℝ → ℂ := fun Γ₀ ↦ innerWaveNumber m ℏ Γ₀ (E Γ₀)
  have hc_pos : 0 < 2 * m / ℏ ^ 2 := by positivity
  obtain ⟨hkt_im, hkt_norm⟩ := tendsto_abs_im_of_shift hc_pos one_ne_zero hlim fun Γ₀ ↦ by
    rw [innerWaveNumber_sq m ℏ Γ₀ (E Γ₀)]; push_cast; ring
  obtain ⟨K, hK0, hK⟩ := bdd_of_sq_tendsto hc_pos hlim fun Γ₀ ↦ by
    rw [waveNumber_sq m ℏ (E Γ₀)]; push_cast; ring
  have h_a_im : ∀ᶠ Γ₀ in atTop, 1 ≤ |((a : ℂ) * kt Γ₀).im| := by
    filter_upwards [(Filter.tendsto_atTop.mp hkt_im) (1 / a)] with Γ₀ hΓ₀
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos ha, ← mul_one_div_cancel ha.ne']
    exact mul_le_mul_of_nonneg_left hΓ₀ ha.le
  have hsin_bdd : ∀ᶠ Γ₀ in atTop,
      ‖Complex.sin (((L - a : ℝ) : ℂ) * k Γ₀)‖ ≤ 2 * K * Real.exp ((L - a) * K) / ‖kt Γ₀‖ := by
    filter_upwards [hq, h_a_im, hK] with Γ₀ hqΓ haim hKΓ
    have hkt0 : kt Γ₀ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, Complex.zero_im, abs_zero] at haim; linarith
    have hs0 := sin_ne_zero_of_one_le_abs_im haim
    have hc0 := cos_ne_zero_of_one_le_abs_im haim
    have him : |(((L - a : ℝ) : ℂ) * k Γ₀).im| ≤ (L - a) * K :=
      (Complex.abs_im_le_norm _).trans (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr haL).le]
        exact mul_le_mul_of_nonneg_left hKΓ (sub_pos.mpr haL).le)
    have hcos_bdd := (norm_sin_cos_le_exp_of_im_le him).2
    have hkt_pos : 0 < ‖kt Γ₀‖ := norm_pos_iff.mpr hkt0
    have hbd : ∀ r : ℂ, ‖r‖ ≤ 2 →
        ‖(k Γ₀ / kt Γ₀) * Complex.cos (((L - a : ℝ) : ℂ) * k Γ₀) * r‖ ≤
          2 * K * Real.exp ((L - a) * K) / ‖kt Γ₀‖ := fun r hr ↦ by
      rw [norm_mul, norm_mul, norm_div]
      have := mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hKΓ hkt_pos.le) hcos_bdd
        (norm_nonneg _) (div_nonneg hK0 hkt_pos.le)) hr (norm_nonneg _) (by positivity)
      linarith [show K / ‖kt Γ₀‖ * Real.exp ((L - a) * K) * 2 =
        2 * K * Real.exp ((L - a) * K) / ‖kt Γ₀‖ by ring]
    rcases hqΓ with he | ho
    · rw [evenQuantCond_iff] at he
      rw [factor_div_eq hkt0 hs0 he]; exact hbd _ (norm_cos_div_sin_le_of_one_le_abs_im haim)
    · rw [oddQuantCond_iff] at ho
      have hfac : Complex.sin (((L - a : ℝ) : ℂ) * k Γ₀) =
          (-k Γ₀ / kt Γ₀) * Complex.cos (((L - a : ℝ) : ℂ) * k Γ₀) *
            (Complex.sin ((a : ℂ) * kt Γ₀) / Complex.cos ((a : ℂ) * kt Γ₀)) :=
        factor_div_eq hkt0 hc0 (by linear_combination -ho)
      rw [hfac, neg_div, neg_mul, neg_mul, norm_neg]
      exact hbd _ (norm_sin_div_cos_le_of_one_le_abs_im haim)
  have hsin_tendsto : Tendsto (fun Γ₀ ↦ Complex.sin (((L - a : ℝ) : ℂ) * k Γ₀)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) hsin_bdd (tendsto_const_nhds.div_atTop hkt_norm))
  have hk_sq_lim : Tendsto (fun Γ₀ ↦ (((L - a : ℝ) : ℂ) * k Γ₀) ^ 2) atTop
      (nhds ((((L - a : ℝ) : ℂ) * waveNumber m ℏ E_inf) ^ 2)) := by
    have heq : (fun Γ₀ ↦ (((L - a : ℝ) : ℂ) * k Γ₀) ^ 2) =
        fun Γ₀ ↦ ((L - a : ℝ) : ℂ) ^ 2 * (2 * (m : ℂ) * E Γ₀ / (ℏ : ℂ) ^ 2) :=
      funext fun Γ₀ ↦ by rw [mul_pow, waveNumber_sq m ℏ (E Γ₀)]
    rw [heq, mul_pow, waveNumber_sq m ℏ E_inf]
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul hlim).div_const _)
  have hsin_zero := eq_zero_of_even_norm_sq_tendsto Complex.continuous_sin
    (fun z ↦ by simp [Complex.sin_neg]) hk_sq_lim hsin_tendsto
  refine ⟨hsin_zero, ?_⟩
  rcases Complex.sin_eq_zero_iff.mp hsin_zero with ⟨n, hn⟩
  refine ⟨n.natAbs, ?_⟩
  have hL_ne : ((L - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr haL).ne'
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hℏ_ne : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  have hzn : (n : ℂ) ^ 2 = ((n.natAbs : ℕ) : ℂ) ^ 2 := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.natAbs_sq n).symm
    rw [Int.cast_pow, Int.cast_pow, Int.cast_natCast] at h; exact h
  have hk_eq : waveNumber m ℏ E_inf = (n : ℂ) * (Real.pi : ℂ) / ((L - a : ℝ) : ℂ) :=
    eq_div_of_mul_eq hL_ne (by linear_combination hn)
  have hsq : 2 * (m : ℂ) * E_inf / (ℏ : ℂ) ^ 2 =
      ((n : ℂ) * (Real.pi : ℂ) / ((L - a : ℝ) : ℂ)) ^ 2 := by
    rw [← waveNumber_sq m ℏ E_inf, hk_eq]
  calc
    E_inf = (ℏ : ℂ) ^ 2 * (2 * (m : ℂ) * E_inf / (ℏ : ℂ) ^ 2) / (2 * (m : ℂ)) := by
      field_simp [hm_ne, hℏ_ne]
    _ = (ℏ : ℂ) ^ 2 * ((n : ℂ) * (Real.pi : ℂ) / ((L - a : ℝ) : ℂ)) ^ 2 / (2 * (m : ℂ)) := by
      rw [hsq]
    _ = (outerWellEigenenergy L a m ℏ n.natAbs : ℂ) := by
      rw [outerWellEigenenergy_apply, div_pow, mul_pow, hzn]; push_cast
      rw [← Complex.ofReal_sub]; field_simp [hm_ne, hℏ_ne, hL_ne]

/-- Case-1 erratum disproof for Eq. (110) (`dynamical_tunneling_absorbing_barrier.tex:110`,
`arXiv:2608.16545v1`): the paper's formula `ℏ^2 π^2 j^2 / (m (L - a)^2)` omits the factor `2` in
the denominator, equaling `2 * outerWellEigenenergy L a m ℏ j` and strictly differing from
`outerWellEigenenergy L a m ℏ j` for all `a < L`, `0 < m`, `0 < ℏ`, `1 ≤ j`. -/
theorem paper_outerWellEnergy_erratum {L a m ℏ : ℝ} {j : ℕ}
    (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) (hj : 1 ≤ j) :
    ℏ ^ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 / (m * (L - a) ^ 2) =
        2 * outerWellEigenenergy L a m ℏ j ∧
      ℏ ^ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 / (m * (L - a) ^ 2) ≠
        outerWellEigenenergy L a m ℏ j := by
  have hd : L - a ≠ 0 := (sub_pos.mpr haL).ne'
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hj)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : ℏ ^ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 / (m * (L - a) ^ 2) =
      2 * outerWellEigenenergy L a m ℏ j := by
    rw [outerWellEigenenergy_apply]; field_simp [hm.ne', hd]
  have hpos : 0 < outerWellEigenenergy L a m ℏ j := by rw [outerWellEigenenergy_apply]; positivity
  exact ⟨heq, fun hne ↦ by linarith⟩

/-! ### 3. Contraction-Mapping Fixed-Point Machinery and Outer-Well Branches -/

private noncomputable def branchPerturb (α β x₀ σ : ℝ) (sgn : ℂ) (useCot : Bool)
    (Γ₀ : ℝ) (x : ℂ) : ℂ :=
  let w := Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))
  let ratio := if useCot then Complex.cos ((β : ℂ) * w) / Complex.sin ((β : ℂ) * w)
    else Complex.sin ((β : ℂ) * w) / Complex.cos ((β : ℂ) * w)
  sgn * (x / ((α : ℂ) * w)) * Complex.cos ((α : ℂ) * (x - (x₀ : ℂ))) * ratio

private noncomputable def branchMap (α β x₀ σ : ℝ) (sgn : ℂ) (useCot : Bool)
    (Γ₀ : ℝ) (x : ℂ) : ℂ :=
  (x - Complex.sin ((α : ℂ) * (x - (x₀ : ℂ))) / (α : ℂ)) +
    branchPerturb α β x₀ σ sgn useCot Γ₀ x

private lemma norm_alpha_sub_le {α x₀ r : ℝ} (hα : 0 < α) (hr : r ≤ 1 / (4 * α))
    {x : ℂ} (hx : x ∈ closedBall (x₀ : ℂ) r) :
    ‖(α : ℂ) * (x - (x₀ : ℂ))‖ ≤ 1 / 4 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
  have hxr : ‖x - (x₀ : ℂ)‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
  exact (mul_le_mul_of_nonneg_left (hxr.trans hr) hα.le).trans_eq (by field_simp [hα.ne'])

private lemma branch_sqrt_bounds {M σ Γ₀ : ℝ} {x₁ x₂ : ℂ} (hM : 0 ≤ M) (hσ : σ ≠ 0)
    (hx₁ : ‖x₁‖ ≤ M) (hx₂ : ‖x₂‖ ≤ M) (hΓ : 2 * M ^ 2 < |σ| * Γ₀) :
    let w₁ := Complex.sqrt (x₁ ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))
    let w₂ := Complex.sqrt (x₂ ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))
    let B := Real.sqrt ((|σ| * Γ₀ - 2 * M ^ 2) / 2)
    0 < B ∧ B ≤ |w₁.im| ∧ B ≤ |w₂.im| ∧ B ≤ ‖w₁‖ ∧ B ≤ ‖w₂‖ ∧
      ‖w₁ - w₂‖ ≤ 2 * M * ‖x₁ - x₂‖ / B := by
  intro w₁ w₂ B
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by linarith)
  have him_lb : ∀ {x : ℂ}, ‖x‖ ≤ M →
      B ≤ |(Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))).im| := fun {x} hx ↦ by
    set z := x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ)
    have hx2 : ‖x ^ 2‖ ≤ M ^ 2 := by rw [norm_pow]; nlinarith [norm_nonneg x]
    have hre : |z.re| ≤ M ^ 2 := by
      rw [show z.re = (x ^ 2).re by simp [z]]; exact (Complex.abs_re_le_norm _).trans hx2
    have hzim : |(x ^ 2).im| ≤ M ^ 2 := (Complex.abs_im_le_norm _).trans hx2
    have him : |σ| * Γ₀ - M ^ 2 ≤ |z.im| := by
      rw [show z.im = (x ^ 2).im + σ * Γ₀ by simp [z]]
      rcases le_total 0 σ with hσp | hσn
      · rw [abs_of_nonneg hσp]
        exact (by linarith [(abs_le.mp hzim).1] : σ * Γ₀ - M ^ 2 ≤ _).trans (le_abs_self _)
      · rw [abs_of_nonpos hσn]
        exact (by linarith [(abs_le.mp hzim).2] : (-σ) * Γ₀ - M ^ 2 ≤ -_).trans (neg_le_abs _)
    have hsq := sq_im_sqrt_ge (Complex.sq_sqrt z)
    exact Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rw [sq_abs]; linarith⟩
  have hB₁ := him_lb hx₁; have hB₂ := him_lb hx₂
  have hN₁ := hB₁.trans (Complex.abs_im_le_norm w₁)
  have hN₂ := hB₂.trans (Complex.abs_im_le_norm w₂)
  have him_sign : 0 ≤ w₁.im * w₂.im := by
    have hsgn : ∀ {x : ℂ}, ‖x‖ ≤ M →
        (0 < σ → 0 ≤ (Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))).im) ∧
        (σ < 0 → (Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))).im ≤ 0) :=
      fun {x} hx ↦ by
        set z := x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ)
        have hx2 : |(x ^ 2).im| ≤ M ^ 2 :=
          (Complex.abs_im_le_norm _).trans (by rw [norm_pow]; nlinarith [norm_nonneg x])
        have hzim : z.im = (x ^ 2).im + σ * Γ₀ := by simp [z]
        refine ⟨fun hσp ↦ ?_, fun hσn ↦ ?_⟩
        · rw [abs_of_pos hσp] at hΓ
          exact Complex.sqrt_im_nonneg (by rw [hzim]; linarith [(abs_le.mp hx2).1, sq_nonneg M])
        · rw [abs_of_neg hσn] at hΓ
          have hz_neg : z.im < 0 := by rw [hzim]; linarith [(abs_le.mp hx2).2, sq_nonneg M]
          have hw2 : 2 * (Complex.sqrt z).re * (Complex.sqrt z).im = z.im := by
            have := congrArg Complex.im (Complex.sq_sqrt z)
            rw [sq, Complex.mul_im] at this; linarith
          have hre_nn : 0 ≤ (Complex.sqrt z).re := Complex.sqrt_re_nonneg z
          by_contra! hw_pos; nlinarith
    rcases lt_or_gt_of_ne hσ with hσn | hσp
    · exact mul_nonneg_of_nonpos_of_nonpos ((hsgn hx₁).2 hσn) ((hsgn hx₂).2 hσn)
    · exact mul_nonneg ((hsgn hx₁).1 hσp) ((hsgn hx₂).1 hσp)
  have hsum_ge : B ≤ ‖w₁ + w₂‖ := by
    have hre_nn : 0 ≤ w₁.re * w₂.re :=
      mul_nonneg (Complex.sqrt_re_nonneg _) (Complex.sqrt_re_nonneg _)
    have hsq : ‖w₁‖ ^ 2 ≤ ‖w₁ + w₂‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im]
      linarith [mul_self_nonneg w₂.re, mul_self_nonneg w₂.im]
    exact hN₁.trans (by nlinarith [norm_nonneg w₁, norm_nonneg (w₁ + w₂)])
  have hprod : (w₁ - w₂) * (w₁ + w₂) = (x₁ - x₂) * (x₁ + x₂) := by
    have hdiff : w₁ ^ 2 - w₂ ^ 2 = x₁ ^ 2 - x₂ ^ 2 := by
      dsimp [w₁, w₂]; rw [Complex.sq_sqrt, Complex.sq_sqrt]; ring
    linear_combination hdiff
  have h1 : ‖w₁ - w₂‖ * ‖w₁ + w₂‖ ≤ ‖x₁ - x₂‖ * (2 * M) := by
    rw [← norm_mul, hprod, norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le x₁ x₂).trans (by linarith)) (norm_nonneg _)
  have hdiff_le : ‖w₁ - w₂‖ ≤ 2 * M * ‖x₁ - x₂‖ / B := by
    calc ‖w₁ - w₂‖ ≤ ‖x₁ - x₂‖ * (2 * M) / ‖w₁ + w₂‖ :=
          (le_div_iff₀ (lt_of_lt_of_le hB_pos hsum_ge)).mpr h1
      _ ≤ ‖x₁ - x₂‖ * (2 * M) / B :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (by linarith)) hB_pos hsum_ge
      _ = 2 * M * ‖x₁ - x₂‖ / B := by ring
  exact ⟨hB_pos, hB₁, hB₂, hN₁, hN₂, hdiff_le⟩

private lemma branch_main_lip {α x₀ r : ℝ} (hα : 0 < α) (hr : r ≤ 1 / (4 * α))
    {x₁ x₂ : ℂ} (hx₁ : x₁ ∈ closedBall (x₀ : ℂ) r) (hx₂ : x₂ ∈ closedBall (x₀ : ℂ) r) :
    ‖(x₁ - Complex.sin ((α : ℂ) * (x₁ - (x₀ : ℂ))) / (α : ℂ)) -
      (x₂ - Complex.sin ((α : ℂ) * (x₂ - (x₀ : ℂ))) / (α : ℂ))‖ ≤ (1 / 4 : ℝ) * ‖x₁ - x₂‖ := by
  set g : ℂ → ℂ := fun x ↦ x - Complex.sin ((α : ℂ) * (x - (x₀ : ℂ))) / (α : ℂ)
  have hderiv : ∀ x, HasDerivAt g (1 - Complex.cos ((α : ℂ) * (x - (x₀ : ℂ)))) x := fun x ↦ by
    have ha_c : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hd1 : HasDerivAt (fun y : ℂ ↦ (α : ℂ) * (y - (x₀ : ℂ))) (α : ℂ) x := by
      simpa using ((hasDerivAt_id x).sub_const (x₀ : ℂ)).const_mul (α : ℂ)
    exact (hasDerivAt_id x).fun_sub ((((Complex.hasDerivAt_sin _).comp x hd1).div_const
      (α : ℂ)).congr_deriv (by field_simp [ha_c]))
  have hbound : ∀ x ∈ closedBall (x₀ : ℂ) r, ‖deriv g x‖ ≤ 1 / 4 := fun x hx ↦ by
    rw [(hderiv x).deriv, norm_sub_rev]
    have harg := norm_alpha_sub_le hα hr hx
    have hcos := norm_cos_sub_one_le_two_sq (harg.trans (by norm_num))
    have hsq : ‖(α : ℂ) * (x - (x₀ : ℂ))‖ ^ 2 ≤ (1 / 4) ^ 2 := by
      nlinarith [norm_nonneg ((α : ℂ) * (x - (x₀ : ℂ)))]
    linarith
  exact (convex_closedBall (x₀ : ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hderiv x).differentiableAt) hbound hx₂ hx₁

private lemma branchRatio_diff_le (useCot : Bool) {z₁ z₂ : ℂ}
    (hz₁ : 1 ≤ |z₁.im|) (hz₂ : 1 ≤ |z₂.im|) (hd : ‖z₁ - z₂‖ ≤ 1) :
    let rfn : ℂ → ℂ := fun z ↦
      if useCot then Complex.cos z / Complex.sin z else Complex.sin z / Complex.cos z
    ‖rfn z₁ - rfn z₂‖ ≤ 8 * ‖z₁ - z₂‖ := by
  intro rfn
  have hsin_le := norm_sin_le_two_mul_of_norm_le_one hd
  cases useCot
  · have hc₁ := cos_ne_zero_of_one_le_abs_im hz₁; have hc₂ := cos_ne_zero_of_one_le_abs_im hz₂
    have heq : rfn z₁ - rfn z₂ = Complex.sin (z₁ - z₂) / (Complex.cos z₁ * Complex.cos z₂) := by
      dsimp [rfn]; rw [Complex.sin_sub]; field_simp [hc₁, hc₂]
    have hden : (1 / 4 : ℝ) ≤ ‖Complex.cos z₁‖ * ‖Complex.cos z₂‖ := by
      nlinarith [(norm_sin_cos_ge_half hz₁).2, (norm_sin_cos_ge_half hz₂).2]
    rw [heq, norm_div, norm_mul, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (z₁ - z₂)]
  · have hs₁ := sin_ne_zero_of_one_le_abs_im hz₁; have hs₂ := sin_ne_zero_of_one_le_abs_im hz₂
    have heq : rfn z₁ - rfn z₂ = -Complex.sin (z₁ - z₂) / (Complex.sin z₁ * Complex.sin z₂) := by
      dsimp [rfn]; rw [Complex.sin_sub]; field_simp [hs₁, hs₂]; ring
    have hden : (1 / 4 : ℝ) ≤ ‖Complex.sin z₁‖ * ‖Complex.sin z₂‖ := by
      nlinarith [(norm_sin_cos_ge_half hz₁).1, (norm_sin_cos_ge_half hz₂).1]
    rw [heq, norm_div, norm_neg, norm_mul, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (z₁ - z₂)]

private lemma branchPerturb_bounds_aux {α β x₀ σ r M B : ℝ} {sgn : ℂ} {useCot : Bool} {Γ₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx₀ : 0 < x₀) (hr : 0 < r) (hr_a : r ≤ 1 / (4 * α))
    (hM_eq : M = x₀ + r) (hσ : σ ≠ 0) (hsgn : ‖sgn‖ = 1) (hΓ : 2 * M ^ 2 < |σ| * Γ₀)
    (hB_eq : B = Real.sqrt ((|σ| * Γ₀ - 2 * M ^ 2) / 2))
    (hB1 : 1 ≤ B) (hB_invβ : 1 / β ≤ B) (hB_C2 : 16 * M / (α * r) ≤ B)
    (hB_C3 : 4 * β * M * r ≤ B)
    (hB_C4 : 4 * ((2 * M / α) * (16 * β * M + 4 * M) + (2 + 4 * α * M) / α * 2) ≤ B) :
    (∀ x ∈ closedBall (x₀ : ℂ) r,
      ‖branchPerturb α β x₀ σ sgn useCot Γ₀ x‖ ≤ (4 * M / α) / B ∧
      ‖branchPerturb α β x₀ σ sgn useCot Γ₀ x‖ ≤ r / 4 ∧
      1 ≤ |((β : ℂ) * Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))).im|) ∧
    (∀ x₁ ∈ closedBall (x₀ : ℂ) r, ∀ x₂ ∈ closedBall (x₀ : ℂ) r,
      ‖branchPerturb α β x₀ σ sgn useCot Γ₀ x₁ - branchPerturb α β x₀ σ sgn useCot Γ₀ x₂‖ ≤
        (1 / 4 : ℝ) * ‖x₁ - x₂‖) := by
  have hM : 0 < M := by linarith
  have hB_pos : 0 < B := by linarith
  have hxM : ∀ {x : ℂ}, x ∈ closedBall (x₀ : ℂ) r → ‖x‖ ≤ M := fun {x} hx ↦ by
    have hxr : ‖x - (x₀ : ℂ)‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    have h1 := norm_add_le (x - (x₀ : ℂ)) (x₀ : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hx₀.le] at h1; linarith
  have hcos_b : ∀ {x : ℂ}, x ∈ closedBall (x₀ : ℂ) r →
      ‖Complex.cos ((α : ℂ) * (x - (x₀ : ℂ)))‖ ≤ 2 := fun hx ↦
    norm_cos_le_two_of_norm_le_one ((norm_alpha_sub_le hα hr_a hx).trans (by norm_num))
  have hβ_im : ∀ {x : ℂ}, x ∈ closedBall (x₀ : ℂ) r →
      1 ≤ |((β : ℂ) * Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))).im| :=
    fun hx ↦ by
      have hsb := branch_sqrt_bounds hM.le hσ (hxM hx) (hxM hx) hΓ; rw [← hB_eq] at hsb
      rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hβ, ← mul_one_div_cancel hβ.ne']
      exact mul_le_mul_of_nonneg_left (hB_invβ.trans hsb.2.1) hβ.le
  set rfn : ℂ → ℂ := fun z ↦
    if useCot then Complex.cos z / Complex.sin z else Complex.sin z / Complex.cos z
  have hrfn_b : ∀ {z : ℂ}, 1 ≤ |z.im| → ‖rfn z‖ ≤ 2 := fun {z} hz ↦ by
    cases useCot <;> [exact norm_sin_div_cos_le_of_one_le_abs_im hz;
      exact norm_cos_div_sin_le_of_one_le_abs_im hz]
  refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · have hsb := branch_sqrt_bounds hM.le hσ (hxM hx) (hxM hx) hΓ; rw [← hB_eq] at hsb
    have him := hβ_im hx
    have hest : ‖branchPerturb α β x₀ σ sgn useCot Γ₀ x‖ ≤ (4 * M / α) / B := by
      dsimp [branchPerturb]
      rw [norm_mul, norm_mul, norm_mul, hsgn, one_mul, norm_div, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hα.le]
      have hdiv := div_le_div₀ hM.le (hxM hx) (mul_pos hα hB_pos)
        (mul_le_mul_of_nonneg_left hsb.2.2.2.1 hα.le)
      exact (mul_le_mul (mul_le_mul hdiv (hcos_b hx) (norm_nonneg _) (by positivity))
        (hrfn_b him) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hr4 : ‖branchPerturb α β x₀ σ sgn useCot Γ₀ x‖ ≤ r / 4 := by
      have hC12 : 4 * M / α = (16 * M / (α * r)) * (r / 4) := by field_simp [hr.ne']; ring
      exact hest.trans ((div_le_iff₀ hB_pos).mpr (by rw [hC12]; nlinarith))
    exact ⟨hest, hr4, him⟩
  · have hsb := branch_sqrt_bounds hM.le hσ (hxM hx₁) (hxM hx₂) hΓ; rw [← hB_eq] at hsb
    set w₁ := Complex.sqrt (x₁ ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))
    set w₂ := Complex.sqrt (x₂ ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))
    have him₁ := hβ_im hx₁; have him₂ := hβ_im hx₂
    have hw_diff_1 : ‖(β : ℂ) * w₁ - (β : ℂ) * w₂‖ ≤ 1 := by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      have hx12 : ‖x₁ - x₂‖ ≤ 2 * r := by
        have h1 : ‖x₁ - (x₀ : ℂ)‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx₁
        have h2 : ‖x₂ - (x₀ : ℂ)‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx₂
        rw [show x₁ - x₂ = (x₁ - (x₀ : ℂ)) - (x₂ - (x₀ : ℂ)) by ring]
        exact (norm_sub_le _ _).trans (by linarith)
      have hbd := mul_le_mul_of_nonneg_left (hsb.2.2.2.2.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx12 (by linarith)) hB_pos.le)) hβ.le
      exact (hbd.trans_eq (by ring)).trans ((div_le_one hB_pos).mpr hB_C3)
    have hrfn_diff : ‖rfn ((β : ℂ) * w₁) - rfn ((β : ℂ) * w₂)‖ ≤
        16 * β * M / B * ‖x₁ - x₂‖ := by
      have hd := branchRatio_diff_le useCot him₁ him₂ hw_diff_1
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le] at hd
      nlinarith [hsb.2.2.2.2.2, show 8 * (β * (2 * M * ‖x₁ - x₂‖ / B)) =
        16 * β * M / B * ‖x₁ - x₂‖ by ring]
    set p : ℂ → ℂ := fun x ↦ sgn * (x / (α : ℂ)) * Complex.cos ((α : ℂ) * (x - (x₀ : ℂ)))
    set q : ℂ → ℂ := fun x ↦
      (1 / Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))) *
        rfn ((β : ℂ) * Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ)))
    have hp_b : ‖p x₁‖ ≤ 2 * M / α := by
      dsimp [p]; rw [norm_mul, norm_mul, hsgn, one_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hα.le]
      exact (mul_le_mul (div_le_div_of_nonneg_right (hxM hx₁) hα.le) (hcos_b hx₁)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hcos_lip : ‖Complex.cos ((α : ℂ) * (x₁ - (x₀ : ℂ))) -
        Complex.cos ((α : ℂ) * (x₂ - (x₀ : ℂ)))‖ ≤ 2 * α * ‖x₁ - x₂‖ := by
      set hcos : ℂ → ℂ := fun x ↦ Complex.cos ((α : ℂ) * (x - (x₀ : ℂ)))
      have hder : ∀ x, HasDerivAt hcos
          (-((α : ℂ) * Complex.sin ((α : ℂ) * (x - (x₀ : ℂ))))) x := fun x ↦
        (((Complex.hasDerivAt_cos _).comp x (by
          simpa using ((hasDerivAt_id x).sub_const (x₀ : ℂ)).const_mul (α : ℂ))).congr_deriv
          (by ring))
      have hbd : ∀ x ∈ closedBall (x₀ : ℂ) r, ‖deriv hcos x‖ ≤ 2 * α := fun x hx ↦ by
        rw [(hder x).deriv, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
        have harg1 := (norm_alpha_sub_le hα hr_a hx).trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
        exact (mul_le_mul_of_nonneg_left ((norm_sin_le_two_mul_of_norm_le_one harg1).trans
          (by linarith)) hα.le).trans_eq (mul_comm α 2)
      exact (convex_closedBall (x₀ : ℂ) r).norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ (hder x).differentiableAt) hbd hx₂ hx₁
    have hp_lip : ‖p x₁ - p x₂‖ ≤ (2 + 4 * α * M) / α * ‖x₁ - x₂‖ := by
      have heq : p x₁ - p x₂ = (sgn / (α : ℂ)) *
          (x₁ * (Complex.cos ((α : ℂ) * (x₁ - (x₀ : ℂ))) -
              Complex.cos ((α : ℂ) * (x₂ - (x₀ : ℂ)))) +
            (x₁ - x₂) * Complex.cos ((α : ℂ) * (x₂ - (x₀ : ℂ)))) := by dsimp [p]; ring
      rw [heq, norm_mul, norm_div, hsgn, Complex.norm_real, Real.norm_of_nonneg hα.le]
      have hinner : ‖x₁ * (Complex.cos ((α : ℂ) * (x₁ - (x₀ : ℂ))) -
            Complex.cos ((α : ℂ) * (x₂ - (x₀ : ℂ)))) +
          (x₁ - x₂) * Complex.cos ((α : ℂ) * (x₂ - (x₀ : ℂ)))‖ ≤
          (2 + 4 * α * M) * ‖x₁ - x₂‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        have h1 := mul_le_mul (hxM hx₁) hcos_lip (norm_nonneg _) hM.le
        have h2 := mul_le_mul_of_nonneg_left (hcos_b hx₂) (norm_nonneg (x₁ - x₂))
        linarith [show 0 ≤ 2 * α * M * ‖x₁ - x₂‖ by positivity]
      exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
    have hq_b2 : ‖q x₂‖ ≤ 2 / B := by
      dsimp [q]; rw [norm_mul, one_div, norm_inv]
      exact (mul_le_mul (inv_anti₀ hB_pos hsb.2.2.2.2.1) (hrfn_b him₂)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hq_lip : ‖q x₁ - q x₂‖ ≤ (16 * β * M + 4 * M) / B ^ 2 * ‖x₁ - x₂‖ := by
      have hw₁0 : w₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hB_pos hsb.2.2.2.1)
      have hw₂0 : w₂ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hB_pos hsb.2.2.2.2.1)
      have hinv_diff : ‖1 / w₁ - 1 / w₂‖ ≤ 2 * M / B ^ 3 * ‖x₁ - x₂‖ := by
        rw [show 1 / w₁ - 1 / w₂ = (w₂ - w₁) / (w₁ * w₂) by field_simp [hw₁0, hw₂0],
          norm_div, norm_mul, norm_sub_rev]
        have hden := mul_le_mul hsb.2.2.2.1 hsb.2.2.2.2.1 hB_pos.le (norm_nonneg _)
        exact (div_le_div₀ (by positivity) hsb.2.2.2.2.2 (mul_pos hB_pos hB_pos) hden).trans_eq
          (by ring)
      rw [show q x₁ - q x₂ = (1 / w₁) * (rfn ((β : ℂ) * w₁) - rfn ((β : ℂ) * w₂)) +
          (1 / w₁ - 1 / w₂) * rfn ((β : ℂ) * w₂) by dsimp [q]; ring]
      refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, one_div, norm_inv]
      have h1 : ‖w₁‖⁻¹ * ‖rfn ((β : ℂ) * w₁) - rfn ((β : ℂ) * w₂)‖ ≤
          16 * β * M / B ^ 2 * ‖x₁ - x₂‖ :=
        (mul_le_mul (inv_anti₀ hB_pos hsb.2.2.2.1) hrfn_diff
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have h2 := mul_le_mul hinv_diff (hrfn_b him₂) (norm_nonneg _) (by positivity)
      have hB3 : B ^ 2 ≤ B ^ 3 := by nlinarith [sq_nonneg B]
      have hdiv := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * M) (sq_pos_of_pos hB_pos) hB3)
        (norm_nonneg (x₁ - x₂))
      have h2' : ‖1 / w₁ - 1 / w₂‖ * ‖rfn ((β : ℂ) * w₂)‖ ≤ 4 * M / B ^ 2 * ‖x₁ - x₂‖ :=
        h2.trans (le_of_eq_of_le (by ring) hdiv)
      simp only [one_div] at h2' ⊢
      refine (add_le_add h1 h2').trans_eq ?_; ring
    have heps : ∀ x, branchPerturb α β x₀ σ sgn useCot Γ₀ x = p x * q x := fun x ↦ by
      dsimp [branchPerturb, p, q]; ring
    rw [heps x₁, heps x₂,
      show p x₁ * q x₁ - p x₂ * q x₂ = p x₁ * (q x₁ - q x₂) + (p x₁ - p x₂) * q x₂ by ring]
    have hB2 : B ≤ B ^ 2 := by nlinarith
    have hdiv2 : (2 * M / α) * ((16 * β * M + 4 * M) / B ^ 2) ≤
        (2 * M / α) * ((16 * β * M + 4 * M) / B) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) hB_pos hB2) (by positivity)
    have hC4B : ((2 * M / α) * (16 * β * M + 4 * M) + (2 + 4 * α * M) / α * 2) / B ≤ 1 / 4 :=
      (div_le_iff₀ hB_pos).mpr (by linarith)
    calc ‖p x₁ * (q x₁ - q x₂) + (p x₁ - p x₂) * q x₂‖
      _ ≤ ‖p x₁‖ * ‖q x₁ - q x₂‖ + ‖p x₁ - p x₂‖ * ‖q x₂‖ := by
          rw [← norm_mul (p x₁), ← norm_mul (p x₁ - p x₂)]; exact norm_add_le _ _
      _ ≤ (2 * M / α) * ((16 * β * M + 4 * M) / B ^ 2 * ‖x₁ - x₂‖) +
            ((2 + 4 * α * M) / α * ‖x₁ - x₂‖) * (2 / B) :=
          add_le_add (mul_le_mul hp_b hq_lip (norm_nonneg _) (by positivity))
            (mul_le_mul hp_lip hq_b2 (norm_nonneg _) (by positivity))
      _ = ((2 * M / α) * ((16 * β * M + 4 * M) / B ^ 2) +
            ((2 + 4 * α * M) / α) * (2 / B)) * ‖x₁ - x₂‖ := by ring
      _ ≤ ((2 * M / α) * ((16 * β * M + 4 * M) / B) +
            ((2 + 4 * α * M) / α) * (2 / B)) * ‖x₁ - x₂‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = (((2 * M / α) * (16 * β * M + 4 * M) + (2 + 4 * α * M) / α * 2) / B) * ‖x₁ - x₂‖ := by
          ring
      _ ≤ (1 / 4 : ℝ) * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right hC4B (norm_nonneg _)

private lemma branchPerturb_bounds {α β x₀ σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx₀ : 0 < x₀)
    (hσ : σ ≠ 0) (sgn : ℂ) (hsgn : ‖sgn‖ = 1) (useCot : Bool) :
    let r : ℝ := min (1 / (4 * α)) (x₀ / 2)
    let M : ℝ := x₀ + r
    ∃ Γ_thr : ℝ, ∀ {Γ₀ : ℝ}, Γ_thr ≤ Γ₀ →
      let B := Real.sqrt ((|σ| * Γ₀ - 2 * M ^ 2) / 2)
      (∀ x ∈ closedBall (x₀ : ℂ) r,
        ‖branchPerturb α β x₀ σ sgn useCot Γ₀ x‖ ≤ (4 * M / α) / B ∧
        ‖branchPerturb α β x₀ σ sgn useCot Γ₀ x‖ ≤ r / 4 ∧
        1 ≤ |((β : ℂ) * Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))).im|) ∧
      (∀ x₁ ∈ closedBall (x₀ : ℂ) r, ∀ x₂ ∈ closedBall (x₀ : ℂ) r,
        ‖branchPerturb α β x₀ σ sgn useCot Γ₀ x₁ - branchPerturb α β x₀ σ sgn useCot Γ₀ x₂‖ ≤
          (1 / 4 : ℝ) * ‖x₁ - x₂‖) := by
  intro r M
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  set C2 := 16 * M / (α * r); set C3 := 4 * β * M * r
  set C4 := (2 * M / α) * (16 * β * M + 4 * M) + (2 + 4 * α * M) / α * 2
  set B0 := max (max 1 (1 / β)) (max (max C2 C3) (4 * C4))
  have hB0 : 1 ≤ B0 := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨(2 * M ^ 2 + 2 * B0 ^ 2) / |σ|, fun {Γ₀} hΓ ↦ ?_⟩
  intro B
  have hmul : 2 * M ^ 2 + 2 * B0 ^ 2 ≤ |σ| * Γ₀ := by
    rw [← mul_div_cancel₀ (2 * M ^ 2 + 2 * B0 ^ 2) (abs_ne_zero.mpr hσ)]
    exact mul_le_mul_of_nonneg_left hΓ (abs_nonneg σ)
  have hB_ge : B0 ≤ B := Real.le_sqrt_of_sq_le (by linarith)
  exact branchPerturb_bounds_aux hα hβ hx₀ hr (min_le_left _ _) rfl hσ hsgn (by nlinarith) rfl
    (hB0.trans hB_ge) (((le_max_right _ _).trans (le_max_left _ _)).trans hB_ge)
    ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB_ge)
    ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB_ge)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hB_ge)

private lemma branch_fixedPoint_exists {α β x₀ σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx₀ : 0 < x₀)
    (hσ : σ ≠ 0) (sgn : ℂ) (hsgn : ‖sgn‖ = 1) (useCot : Bool) :
    let r : ℝ := min (1 / (4 * α)) (x₀ / 2)
    ∃ x : ℝ → ℂ,
      (∀ Γ₀, x Γ₀ ∈ closedBall (x₀ : ℂ) r) ∧
      (∀ᶠ Γ₀ in atTop, Function.IsFixedPt (branchMap α β x₀ σ sgn useCot Γ₀) (x Γ₀) ∧
        1 ≤ |((β : ℂ) * Complex.sqrt ((x Γ₀) ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))).im| ∧
        x Γ₀ ≠ 0 ∧
        Complex.sqrt ((x Γ₀) ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ)) ≠ 0) ∧
      Tendsto x atTop (nhds (x₀ : ℂ)) := by
  intro r
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr_a : r ≤ 1 / (4 * α) := min_le_left _ _
  set M := x₀ + r; have hM : 0 < M := by linarith
  set Bfn : ℝ → ℝ := fun Γ₀ ↦ Real.sqrt ((|σ| * Γ₀ - 2 * M ^ 2) / 2)
  obtain ⟨Γ_thr₀, h_pb⟩ := branchPerturb_bounds hα hβ hx₀ hσ sgn hsgn useCot
  set Γ_thr := max Γ_thr₀ ((2 * M ^ 2 + 2) / |σ|)
  have hmaps : ∀ {Γ₀ : ℝ}, Γ_thr ≤ Γ₀ →
      MapsTo (branchMap α β x₀ σ sgn useCot Γ₀)
        (closedBall (x₀ : ℂ) r) (closedBall (x₀ : ℂ) r) := fun {Γ₀} hΓ x hx ↦ by
    have hg := branch_main_lip hα hr_a hx (mem_closedBall_self hr.le)
    simp only [sub_self, mul_zero, Complex.sin_zero, zero_div, sub_zero] at hg
    have hxr : ‖x - (x₀ : ℂ)‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hpe := (h_pb ((le_max_left _ _).trans hΓ)).1 x hx
    rw [mem_closedBall, dist_eq_norm, show branchMap α β x₀ σ sgn useCot Γ₀ x - (x₀ : ℂ) =
      ((x - Complex.sin ((α : ℂ) * (x - (x₀ : ℂ))) / (α : ℂ)) - (x₀ : ℂ)) +
        branchPerturb α β x₀ σ sgn useCot Γ₀ x by dsimp [branchMap]; ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hcontr : ∀ {Γ₀ : ℝ} (hΓ : Γ_thr ≤ Γ₀),
      ContractingWith (1 / 2 : ℝ≥0) (Set.MapsTo.restrict (branchMap α β x₀ σ sgn useCot Γ₀)
        (closedBall (x₀ : ℂ) r) (closedBall (x₀ : ℂ) r) (hmaps hΓ)) := fun {Γ₀} hΓ ↦ by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have hlip1 := branch_main_lip hα hr_a x.2 y.2
    have hlip2 := (h_pb ((le_max_left _ _).trans hΓ)).2 x.1 x.2 y.1 y.2
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; push_cast
    change ‖branchMap α β x₀ σ sgn useCot Γ₀ x.1 - branchMap α β x₀ σ sgn useCot Γ₀ y.1‖ ≤
      (1 / 2 : ℝ) * ‖x.1 - y.1‖
    rw [show branchMap α β x₀ σ sgn useCot Γ₀ x.1 - branchMap α β x₀ σ sgn useCot Γ₀ y.1 =
      ((x.1 - Complex.sin ((α : ℂ) * (x.1 - (x₀ : ℂ))) / (α : ℂ)) -
        (y.1 - Complex.sin ((α : ℂ) * (y.1 - (x₀ : ℂ))) / (α : ℂ))) +
        (branchPerturb α β x₀ σ sgn useCot Γ₀ x.1 -
          branchPerturb α β x₀ σ sgn useCot Γ₀ y.1) by dsimp [branchMap]; ring]
    exact (norm_add_le _ _).trans (by linarith)
  classical
  have : CompleteSpace (closedBall (x₀ : ℂ) r) := isClosed_closedBall.completeSpace_coe
  have : Nonempty (closedBall (x₀ : ℂ) r) := ⟨⟨(x₀ : ℂ), mem_closedBall_self hr.le⟩⟩
  set x : ℝ → ℂ := fun Γ₀ ↦ if hΓ : Γ_thr ≤ Γ₀ then ((hcontr hΓ).fixedPoint _).1 else (x₀ : ℂ)
  have hx_val : ∀ {Γ₀ : ℝ} (hΓ : Γ_thr ≤ Γ₀), x Γ₀ = ((hcontr hΓ).fixedPoint _).1 :=
    fun hΓ ↦ dite_eq_left hΓ
  refine ⟨x, fun Γ₀ ↦ by dsimp [x]; split_ifs with hΓ; exacts [((hcontr hΓ).fixedPoint _).2,
      mem_closedBall_self hr.le], ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop Γ_thr] with Γ₀ hΓ
    have hfp : Function.IsFixedPt (branchMap α β x₀ σ sgn useCot Γ₀) (x Γ₀) := by
      dsimp [Function.IsFixedPt]; rw [hx_val hΓ]
      exact congrArg Subtype.val ((hcontr hΓ).fixedPoint_isFixedPt)
    have hx_mem : x Γ₀ ∈ closedBall (x₀ : ℂ) r := (hx_val hΓ) ▸ ((hcontr hΓ).fixedPoint _).2
    have hpe := (h_pb ((le_max_left _ _).trans hΓ)).1 (x Γ₀) hx_mem
    have h_gt : 2 * M ^ 2 < |σ| * Γ₀ := by
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hΓ) (abs_nonneg σ)
      rw [mul_div_cancel₀ _ (abs_ne_zero.mpr hσ)] at hmul; linarith
    have hxM : ‖x Γ₀‖ ≤ M := by
      have hxr : ‖x Γ₀ - (x₀ : ℂ)‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx_mem
      have h1 := norm_add_le (x Γ₀ - (x₀ : ℂ)) (x₀ : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hx₀.le] at h1; linarith
    have hsb := branch_sqrt_bounds hM.le hσ hxM hxM h_gt
    have hx_ne : x Γ₀ ≠ 0 := by
      have hxr : ‖x Γ₀ - (x₀ : ℂ)‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx_mem
      have h1 := norm_sub_norm_le (x₀ : ℂ) (x Γ₀)
      rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hx₀.le] at h1
      have : r ≤ x₀ / 2 := min_le_right _ _; exact norm_pos_iff.mp (by linarith)
    exact ⟨hfp, hpe.2.2, hx_ne, norm_pos_iff.mp (lt_of_lt_of_le hsb.1 hsb.2.2.2.1)⟩
  · have hB_tend : Tendsto (fun Γ₀ ↦ (4 * M / α) / Bfn Γ₀) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨(2 * M ^ 2 + 2 * (max b 0) ^ 2) / |σ|, fun Γ₀ hΓ ↦ by
          have hmul := mul_le_mul_of_nonneg_left hΓ (abs_nonneg σ)
          rw [mul_div_cancel₀ _ (abs_ne_zero.mpr hσ)] at hmul
          exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (by linarith))⟩)
    have hdist_le : ∀ᶠ Γ₀ in atTop, ‖x Γ₀ - (x₀ : ℂ)‖ ≤ (4 / 3 : ℝ) * ((4 * M / α) / Bfn Γ₀) := by
      filter_upwards [eventually_ge_atTop Γ_thr] with Γ₀ hΓ
      have hx_mem : x Γ₀ ∈ closedBall (x₀ : ℂ) r := (hx_val hΓ) ▸ ((hcontr hΓ).fixedPoint _).2
      have hfp : branchMap α β x₀ σ sgn useCot Γ₀ (x Γ₀) = x Γ₀ := by
        rw [hx_val hΓ]; exact congrArg Subtype.val ((hcontr hΓ).fixedPoint_isFixedPt)
      have hg := branch_main_lip hα hr_a hx_mem (mem_closedBall_self hr.le)
      simp only [sub_self, mul_zero, Complex.sin_zero, zero_div, sub_zero] at hg
      have hpe := (h_pb ((le_max_left _ _).trans hΓ)).1 (x Γ₀) hx_mem
      have h_tri : ‖x Γ₀ - (x₀ : ℂ)‖ ≤
          ‖(x Γ₀ - Complex.sin ((α : ℂ) * (x Γ₀ - (x₀ : ℂ))) / (α : ℂ)) - (x₀ : ℂ)‖ +
            ‖branchPerturb α β x₀ σ sgn useCot Γ₀ (x Γ₀)‖ := by
        nth_rw 1 [← hfp]; dsimp [branchMap]
        rw [show (x Γ₀ - Complex.sin ((α : ℂ) * (x Γ₀ - (x₀ : ℂ))) / (α : ℂ)) +
          branchPerturb α β x₀ σ sgn useCot Γ₀ (x Γ₀) - (x₀ : ℂ) =
          ((x Γ₀ - Complex.sin ((α : ℂ) * (x Γ₀ - (x₀ : ℂ))) / (α : ℂ)) - (x₀ : ℂ)) +
            branchPerturb α β x₀ σ sgn useCot Γ₀ (x Γ₀) by ring]
        exact norm_add_le _ _
      linarith
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hdist_le
      (by simpa using hB_tend.const_mul (4 / 3 : ℝ)))

private lemma branchMap_fixedPt_eq {α β x₀ σ : ℝ} {sgn : ℂ} {useCot : Bool} {Γ₀ : ℝ} {x : ℂ}
    (hα : α ≠ 0) (hw : Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ)) ≠ 0)
    (hβw : 1 ≤ |((β : ℂ) * Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))).im|)
    (hfp : Function.IsFixedPt (branchMap α β x₀ σ sgn useCot Γ₀) x) :
    let w := Complex.sqrt (x ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))
    if useCot then
      sgn * x * Complex.cos ((α : ℂ) * (x - (x₀ : ℂ))) * Complex.cos ((β : ℂ) * w) =
        w * Complex.sin ((β : ℂ) * w) * Complex.sin ((α : ℂ) * (x - (x₀ : ℂ)))
    else
      sgn * x * Complex.cos ((α : ℂ) * (x - (x₀ : ℂ))) * Complex.sin ((β : ℂ) * w) =
        w * Complex.cos ((β : ℂ) * w) * Complex.sin ((α : ℂ) * (x - (x₀ : ℂ))) := by
  intro w
  have hα_c : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have h1 : Complex.sin ((α : ℂ) * (x - (x₀ : ℂ))) / (α : ℂ) =
      branchPerturb α β x₀ σ sgn useCot Γ₀ x := by
    have := congrArg (· - x) hfp; dsimp [branchMap] at this; linear_combination -this
  set cα := Complex.cos ((α : ℂ) * (x - (x₀ : ℂ)))
  set sα := Complex.sin ((α : ℂ) * (x - (x₀ : ℂ)))
  set cβ := Complex.cos ((β : ℂ) * w); set sβ := Complex.sin ((β : ℂ) * w)
  cases useCot
  · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
    have hc : cβ ≠ 0 := cos_ne_zero_of_one_le_abs_im hβw
    dsimp [branchPerturb] at h1
    change sα / (α : ℂ) = sgn * (x / ((α : ℂ) * w)) * cα * (sβ / cβ) at h1
    calc sgn * x * cα * sβ
      _ = (sgn * (x / ((α : ℂ) * w)) * cα * (sβ / cβ)) * ((α : ℂ) * w * cβ) := by
          field_simp [hα_c, show w ≠ 0 from hw, hc]
      _ = (sα / (α : ℂ)) * ((α : ℂ) * w * cβ) := by rw [← h1]
      _ = w * cβ * sα := by field_simp [hα_c]
  · simp only [ite_true] at h1 ⊢
    have hs : sβ ≠ 0 := sin_ne_zero_of_one_le_abs_im hβw
    dsimp [branchPerturb] at h1
    change sα / (α : ℂ) = sgn * (x / ((α : ℂ) * w)) * cα * (cβ / sβ) at h1
    calc sgn * x * cα * cβ
      _ = (sgn * (x / ((α : ℂ) * w)) * cα * (cβ / sβ)) * ((α : ℂ) * w * sβ) := by
          field_simp [hα_c, show w ≠ 0 from hw, hs]
      _ = (sα / (α : ℂ)) * ((α : ℂ) * w * sβ) := by rw [← h1]
      _ = w * sβ * sα := by field_simp [hα_c]

private lemma sin_add_nat_pi (z : ℂ) (j : ℕ) :
    Complex.sin (z + (j : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ j * Complex.sin z := by
  induction j with
  | zero => simp
  | succ n ih =>
      push_cast; rw [add_mul, ← add_assoc, one_mul, Complex.sin_add_pi, ih, pow_succ]; ring

private lemma cos_add_nat_pi (z : ℂ) (j : ℕ) :
    Complex.cos (z + (j : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ j * Complex.cos z := by
  induction j with
  | zero => simp
  | succ n ih =>
      push_cast; rw [add_mul, ← add_assoc, one_mul, Complex.cos_add_pi, ih, pow_succ]; ring

/-- For every `j ≥ 1`, `0 < a < L`, `0 < m`, `0 < ℏ`, Banach's fixed-point theorem
(`ContractingWith.fixedPoint`) yields distinct even and odd quantization branches `E_even Γ₀` and
`E_odd Γ₀` both converging to `outerWellEigenenergy L a m ℏ j` as `Γ₀ → ∞`. -/
theorem exists_outerWell_branches {L a m ℏ : ℝ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ E_even E_odd : ℝ → ℂ,
      (∀ᶠ Γ₀ in atTop,
        evenQuantCond L a m ℏ Γ₀ (E_even Γ₀) ∧
        oddQuantCond L a m ℏ Γ₀ (E_odd Γ₀) ∧
        E_even Γ₀ ≠ 0 ∧ E_odd Γ₀ ≠ 0 ∧
        E_even Γ₀ ≠ -Complex.I * (Γ₀ : ℂ) ∧
        E_odd Γ₀ ≠ -Complex.I * (Γ₀ : ℂ) ∧
        E_even Γ₀ ≠ E_odd Γ₀) ∧
      Tendsto E_even atTop (nhds (outerWellEigenenergy L a m ℏ j : ℂ)) ∧
      Tendsto E_odd atTop (nhds (outerWellEigenenergy L a m ℏ j : ℂ)) := by
  set d := L - a; have hd : 0 < d := sub_pos.mpr haL
  set k0 := (j : ℝ) * Real.pi / d
  have hk0 : 0 < k0 := div_pos (mul_pos (Nat.cast_pos.mpr hj) Real.pi_pos) hd
  set σ := 2 * m / ℏ ^ 2; have hσ : σ ≠ 0 := (by positivity : 0 < σ).ne'
  obtain ⟨ke, hke_ball, hke_fp, hke_lim⟩ := branch_fixedPoint_exists hd ha hk0 hσ 1 norm_one true
  obtain ⟨ko, hko_ball, hko_fp, hko_lim⟩ :=
    branch_fixedPoint_exists hd ha hk0 hσ (-1) (by simp) false
  set E_even : ℝ → ℂ := fun Γ₀ ↦ (ℏ : ℂ) ^ 2 * ke Γ₀ ^ 2 / (2 * (m : ℂ))
  set E_odd : ℝ → ℂ := fun Γ₀ ↦ (ℏ : ℂ) ^ 2 * ko Γ₀ ^ 2 / (2 * (m : ℂ))
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hℏ_ne : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have h_elim : (ℏ : ℂ) ^ 2 * (k0 : ℂ) ^ 2 / (2 * (m : ℂ)) =
      (outerWellEigenenergy L a m ℏ j : ℂ) := by
    rw [outerWellEigenenergy_apply]; dsimp [k0, d]; push_cast; field_simp [hm_ne, hℏ_ne, hd_ne]
  have hke_sq : ∀ Γ₀, ke Γ₀ ^ 2 = 2 * (m : ℂ) * E_even Γ₀ / (ℏ : ℂ) ^ 2 := fun Γ₀ ↦ by
    dsimp [E_even]; field_simp [hm_ne, hℏ_ne]
  have hko_sq : ∀ Γ₀, ko Γ₀ ^ 2 = 2 * (m : ℂ) * E_odd Γ₀ / (ℏ : ℂ) ^ 2 := fun Γ₀ ↦ by
    dsimp [E_odd]; field_simp [hm_ne, hℏ_ne]
  have hkt_sq : ∀ (k : ℂ) (Γ₀ : ℝ),
      Complex.sqrt (k ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ)) ^ 2 =
        2 * (m : ℂ) * ((ℏ : ℂ) ^ 2 * k ^ 2 / (2 * (m : ℂ)) + Complex.I * (Γ₀ : ℂ)) /
          (ℏ : ℂ) ^ 2 := fun k Γ₀ ↦ by
    rw [Complex.sq_sqrt]; dsimp [σ]; push_cast; field_simp [hm_ne, hℏ_ne]
  have hkd0 : (d : ℂ) * (k0 : ℂ) = (j : ℂ) * (Real.pi : ℂ) := by
    dsimp [k0]; push_cast; field_simp [hd_ne]
  have hE_even_lim : Tendsto E_even atTop (nhds (outerWellEigenenergy L a m ℏ j : ℂ)) := by
    rw [← h_elim]; exact (tendsto_const_nhds.mul (hke_lim.pow 2)).div_const _
  have hE_odd_lim : Tendsto E_odd atTop (nhds (outerWellEigenenergy L a m ℏ j : ℂ)) := by
    rw [← h_elim]; exact (tendsto_const_nhds.mul (hko_lim.pow 2)).div_const _
  refine ⟨E_even, E_odd, ?_, hE_even_lim, hE_odd_lim⟩
  have hE0_nn : 0 ≤ outerWellEigenenergy L a m ℏ j := by rw [outerWellEigenenergy_apply]; positivity
  have hE0_lt : ‖(outerWellEigenenergy L a m ℏ j : ℂ)‖ < outerWellEigenenergy L a m ℏ j + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hE0_nn]; linarith
  filter_upwards [hke_fp, hko_fp, (tendsto_order.mp hE_even_lim.norm).2 _ hE0_lt,
    (tendsto_order.mp hE_odd_lim.norm).2 _ hE0_lt,
    eventually_ge_atTop (outerWellEigenenergy L a m ℏ j + 2)] with
    Γ₀ ⟨hfp_e, him_e, hke0, hw_e0⟩ ⟨hfp_o, him_o, hko0, hw_o0⟩ hne_e hne_o hΓbig
  have heven_cond : evenQuantCond L a m ℏ Γ₀ (E_even Γ₀) := by
    rw [evenQuantCond_iff_of_sq_eq (hke_sq Γ₀) (hkt_sq (ke Γ₀) Γ₀)]
    have h2 := branchMap_fixedPt_eq hd.ne' hw_e0 him_e hfp_e
    simp only [ite_true, one_mul] at h2
    have harg : ((L - a : ℝ) : ℂ) * ke Γ₀ = (d : ℂ) * (ke Γ₀ - (k0 : ℂ)) + (j : ℂ) * Real.pi := by
      dsimp [d]; rw [mul_sub, hkd0]; ring
    rw [harg, sin_add_nat_pi, cos_add_nat_pi]; linear_combination (-1 : ℂ) ^ j * h2
  have hodd_cond : oddQuantCond L a m ℏ Γ₀ (E_odd Γ₀) := by
    rw [oddQuantCond_iff_of_sq_eq (hko_sq Γ₀) (hkt_sq (ko Γ₀) Γ₀)]
    have h2 := branchMap_fixedPt_eq hd.ne' hw_o0 him_o hfp_o
    simp only [Bool.false_eq_true, ite_false] at h2
    have harg : ((L - a : ℝ) : ℂ) * ko Γ₀ = (d : ℂ) * (ko Γ₀ - (k0 : ℂ)) + (j : ℂ) * Real.pi := by
      dsimp [d]; rw [mul_sub, hkd0]; ring
    rw [harg, sin_add_nat_pi, cos_add_nat_pi]; linear_combination (-1 : ℂ) ^ j * (-h2)
  have hEe0 : E_even Γ₀ ≠ 0 := by
    dsimp [E_even]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hℏ_ne) (pow_ne_zero 2 hke0))
      (mul_ne_zero two_ne_zero hm_ne)
  have hEo0 : E_odd Γ₀ ≠ 0 := by
    dsimp [E_odd]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hℏ_ne) (pow_ne_zero 2 hko0))
      (mul_ne_zero two_ne_zero hm_ne)
  have hEe_abs : E_even Γ₀ ≠ -Complex.I * (Γ₀ : ℂ) := fun h ↦ by
    have hn : ‖E_even Γ₀‖ = Γ₀ := by
      rw [h, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    linarith
  have hEo_abs : E_odd Γ₀ ≠ -Complex.I * (Γ₀ : ℂ) := fun h ↦ by
    have hn : ‖E_odd Γ₀‖ = Γ₀ := by
      rw [h, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    linarith
  have hEe_ne_Eo : E_even Γ₀ ≠ E_odd Γ₀ := by
    intro heq
    have h_re_pos : ∀ {x : ℂ}, x ∈ closedBall (k0 : ℂ) (min (1 / (4 * d)) (k0 / 2)) →
        0 < x.re := fun {x} hx ↦ by
      have h1 : |x.re - k0| ≤ ‖x - (k0 : ℂ)‖ := by
        simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (x - (k0 : ℂ))
      have h2 : ‖x - (k0 : ℂ)‖ ≤ k0 / 2 :=
        (by simpa [mem_closedBall, dist_eq_norm] using hx : ‖x - (k0 : ℂ)‖ ≤ _).trans
          (min_le_right _ _)
      linarith [(abs_le.mp (h1.trans h2)).1]
    have hke_eq_ko : ke Γ₀ = ko Γ₀ := by
      have hsq : ke Γ₀ ^ 2 = ko Γ₀ ^ 2 := by rw [hke_sq Γ₀, hko_sq Γ₀, heq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · have h1 := h_re_pos (hke_ball Γ₀); have h2 := h_re_pos (hko_ball Γ₀)
        rw [h, Complex.neg_re] at h1; linarith
    have he' := (evenQuantCond_iff_of_sq_eq (hke_sq Γ₀) (hkt_sq (ke Γ₀) Γ₀)).mp heven_cond
    have ho' := (oddQuantCond_iff_of_sq_eq (hko_sq Γ₀) (hkt_sq (ko Γ₀) Γ₀)).mp hodd_cond
    rw [← hke_eq_ko] at ho'
    set w_e := Complex.sqrt (ke Γ₀ ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ))
    have hcos_zero : Complex.cos (((L - a : ℝ) : ℂ) * ke Γ₀) = 0 := by
      have hsum : ke Γ₀ * Complex.cos (((L - a : ℝ) : ℂ) * ke Γ₀) *
          (Complex.cos ((a : ℂ) * w_e) ^ 2 + Complex.sin ((a : ℂ) * w_e) ^ 2) = 0 := by
        linear_combination Complex.cos ((a : ℂ) * w_e) * he' + Complex.sin ((a : ℂ) * w_e) * ho'
      rw [Complex.cos_sq_add_sin_sq, mul_one] at hsum; exact (mul_eq_zero.mp hsum).resolve_left hke0
    have harg : ((L - a : ℝ) : ℂ) * ke Γ₀ = (d : ℂ) * (ke Γ₀ - (k0 : ℂ)) + (j : ℂ) * Real.pi := by
      dsimp [d]; rw [mul_sub, hkd0]; ring
    rw [harg, cos_add_nat_pi] at hcos_zero
    have hc_d_zero := (mul_eq_zero.mp hcos_zero).resolve_left (pow_ne_zero j (by norm_num))
    have harg_14 := norm_alpha_sub_le hd (min_le_left _ _) (hke_ball Γ₀)
    have hc1 := norm_cos_sub_one_le_two_sq (harg_14.trans (by norm_num))
    rw [hc_d_zero, zero_sub, norm_neg, norm_one] at hc1
    have hsq : ‖(d : ℂ) * (ke Γ₀ - (k0 : ℂ))‖ ^ 2 ≤ (1 / 4) ^ 2 := by
      nlinarith [norm_nonneg ((d : ℂ) * (ke Γ₀ - (k0 : ℂ)))]
    linarith
  exact ⟨heven_cond, hodd_cond, hEe0, hEo0, hEe_abs, hEo_abs, hEe_ne_Eo⟩

/-- Eigenpair formulation of `exists_outerWell_branches`: for every `j ≥ 1`, distinct even and
odd square-well eigenenergies exist for large `Γ₀` and converge to `outerWellEigenenergy L a m ℏ j`.
-/
theorem exists_outerWell_eigenpair_branches {L a m ℏ : ℝ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ E_even E_odd : ℝ → ℂ,
      (∀ᶠ Γ₀ in atTop,
        (∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ (E_even Γ₀) φ ∧ ∀ x, φ (-x) = φ x) ∧
        (∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ (E_odd Γ₀) φ ∧ ∀ x, φ (-x) = -φ x) ∧
        E_even Γ₀ ≠ E_odd Γ₀) ∧
      Tendsto E_even atTop (nhds (outerWellEigenenergy L a m ℏ j : ℂ)) ∧
      Tendsto E_odd atTop (nhds (outerWellEigenenergy L a m ℏ j : ℂ)) := by
  obtain ⟨E_even, E_odd, hq, hl1, hl2⟩ := exists_outerWell_branches ha haL hm hℏ hj
  refine ⟨E_even, E_odd, ?_, hl1, hl2⟩
  filter_upwards [hq] with Γ₀ ⟨he, ho, he0, ho0, heabs, hoabs, hne⟩
  exact ⟨(exists_even_eigenpair_iff_evenQuantCond ha haL hm hℏ he0 heabs).mpr he,
    (exists_odd_eigenpair_iff_oddQuantCond ha haL hm hℏ ho0 hoabs).mpr ho, hne⟩

/-! ### 4. Inner-Barrier Decaying Decoupling Limit, Erratum, and Branches -/

/-- Exact limiting real part `ℏ^2 π^2 j^2 / (8 m a^2)` of the decaying inner-barrier eigenvalues
in Eq. (114). -/
noncomputable def innerBarrierDecayEnergy (a m ℏ : ℝ) (j : ℕ) : ℝ :=
  ℏ ^ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 / (8 * m * a ^ 2)

/-- Unapplied defining identity for `innerBarrierDecayEnergy`. -/
theorem innerBarrierDecayEnergy_def (a m ℏ : ℝ) :
    innerBarrierDecayEnergy a m ℏ =
      fun j : ℕ ↦ ℏ ^ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 / (8 * m * a ^ 2) := by rfl

/-- Pointwise defining identity for `innerBarrierDecayEnergy`. -/
@[simp] theorem innerBarrierDecayEnergy_apply (a m ℏ : ℝ) (j : ℕ) :
    innerBarrierDecayEnergy a m ℏ j =
      ℏ ^ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 / (8 * m * a ^ 2) := by rfl

private lemma tendsto_decay_sin_or_cos_zero {L a m ℏ : ℝ} {E : ℝ → ℂ} {E_tilde : ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hlim : Tendsto (fun Γ₀ ↦ E Γ₀ + Complex.I * (Γ₀ : ℂ)) atTop (nhds E_tilde))
    (useCos : Bool)
    (hq : ∀ᶠ Γ₀ in atTop,
      if useCos then evenQuantCond L a m ℏ Γ₀ (E Γ₀) else oddQuantCond L a m ℏ Γ₀ (E Γ₀)) :
    (if useCos then
      Complex.cos ((a : ℂ) * (Complex.sqrt (2 * (m : ℂ) * E_tilde) / (ℏ : ℂ)))
    else
      Complex.sin ((a : ℂ) * (Complex.sqrt (2 * (m : ℂ) * E_tilde) / (ℏ : ℂ)))) = 0 := by
  set k : ℝ → ℂ := fun Γ₀ ↦ waveNumber m ℏ (E Γ₀)
  set kt : ℝ → ℂ := fun Γ₀ ↦ innerWaveNumber m ℏ Γ₀ (E Γ₀)
  set kt_inf : ℂ := Complex.sqrt (2 * (m : ℂ) * E_tilde) / (ℏ : ℂ)
  have hc_pos : 0 < 2 * m / ℏ ^ 2 := by positivity
  obtain ⟨hk_absim, hk_norm⟩ := tendsto_abs_im_of_shift hc_pos (by norm_num : (-1 : ℝ) ≠ 0) hlim
    fun Γ₀ ↦ by rw [waveNumber_sq m ℏ (E Γ₀)]; push_cast; ring
  obtain ⟨K, hK0, hK⟩ := bdd_of_sq_tendsto hc_pos hlim fun Γ₀ ↦ by
    rw [innerWaveNumber_sq m ℏ Γ₀ (E Γ₀)]; push_cast; ring
  have hd : 0 < L - a := sub_pos.mpr haL
  have h_d_im : ∀ᶠ Γ₀ in atTop, 1 ≤ |(((L - a : ℝ) : ℂ) * k Γ₀).im| := by
    filter_upwards [(Filter.tendsto_atTop.mp hk_absim) (1 / (L - a))] with Γ₀ hΓ₀
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hd, ← mul_one_div_cancel hd.ne']
    exact mul_le_mul_of_nonneg_left hΓ₀ hd.le
  have h_trig_bdd : ∀ᶠ Γ₀ in atTop,
      ‖if useCos then Complex.cos ((a : ℂ) * kt Γ₀) else Complex.sin ((a : ℂ) * kt Γ₀)‖ ≤
        2 * K * Real.exp (a * K) / ‖k Γ₀‖ := by
    filter_upwards [hq, h_d_im, hK] with Γ₀ hqΓ haim hKΓ
    have hk0 : k Γ₀ ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, Complex.zero_im, abs_zero] at haim; linarith
    have hc0 := cos_ne_zero_of_one_le_abs_im haim
    have him : |((a : ℂ) * kt Γ₀).im| ≤ a * K := (Complex.abs_im_le_norm _).trans (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left hKΓ ha.le)
    have htrig_sc := norm_sin_cos_le_exp_of_im_le him
    have hrat := norm_sin_div_cos_le_of_one_le_abs_im haim
    have hk_pos : 0 < ‖k Γ₀‖ := norm_pos_iff.mpr hk0
    have hbd : ∀ t : ℂ, ‖t‖ ≤ Real.exp (a * K) →
        ‖(kt Γ₀ / k Γ₀) * t *
          (Complex.sin (((L - a : ℝ) : ℂ) * k Γ₀) / Complex.cos (((L - a : ℝ) : ℂ) * k Γ₀))‖ ≤
          2 * K * Real.exp (a * K) / ‖k Γ₀‖ := fun t ht ↦ by
      rw [norm_mul, norm_mul, norm_div]
      have := mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hKΓ hk_pos.le) ht
        (norm_nonneg _) (div_nonneg hK0 hk_pos.le)) hrat (norm_nonneg _) (by positivity)
      linarith [show K / ‖k Γ₀‖ * Real.exp (a * K) * 2 =
        2 * K * Real.exp (a * K) / ‖k Γ₀‖ by ring]
    cases useCos
    · simp only [Bool.false_eq_true, ite_false] at hqΓ ⊢
      rw [oddQuantCond_iff] at hqΓ
      have hfac : Complex.sin ((a : ℂ) * kt Γ₀) =
          (-kt Γ₀ / k Γ₀) * Complex.cos ((a : ℂ) * kt Γ₀) *
            (Complex.sin (((L - a : ℝ) : ℂ) * k Γ₀) /
              Complex.cos (((L - a : ℝ) : ℂ) * k Γ₀)) :=
        factor_div_eq hk0 hc0 (by linear_combination -hqΓ)
      rw [hfac, neg_div, neg_mul, neg_mul, norm_neg]; exact hbd _ htrig_sc.2
    · simp only [ite_true] at hqΓ ⊢
      rw [evenQuantCond_iff] at hqΓ
      rw [factor_div_eq hk0 hc0 hqΓ.symm]; exact hbd _ htrig_sc.1
  have h_tend0 : Tendsto (fun Γ₀ ↦
      if useCos then Complex.cos ((a : ℂ) * kt Γ₀) else Complex.sin ((a : ℂ) * kt Γ₀))
      atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) h_trig_bdd (tendsto_const_nhds.div_atTop hk_norm))
  have hkt_sq_lim : Tendsto (fun Γ₀ ↦ ((a : ℂ) * kt Γ₀) ^ 2) atTop
      (nhds (((a : ℂ) * kt_inf) ^ 2)) := by
    have heq : (fun Γ₀ ↦ ((a : ℂ) * kt Γ₀) ^ 2) = fun Γ₀ ↦
        (a : ℂ) ^ 2 * (2 * (m : ℂ) * (E Γ₀ + Complex.I * (Γ₀ : ℂ)) / (ℏ : ℂ) ^ 2) :=
      funext fun Γ₀ ↦ by rw [mul_pow, innerWaveNumber_sq m ℏ Γ₀ (E Γ₀)]
    have hinf_sq : ((a : ℂ) * kt_inf) ^ 2 =
        (a : ℂ) ^ 2 * (2 * (m : ℂ) * E_tilde / (ℏ : ℂ) ^ 2) := by
      dsimp [kt_inf]; rw [mul_pow, div_pow, Complex.sq_sqrt]
    rw [heq, hinf_sq]; exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul hlim).div_const _)
  cases useCos
  · simp only [Bool.false_eq_true, ite_false] at h_tend0 ⊢
    exact eq_zero_of_even_norm_sq_tendsto Complex.continuous_sin
      (fun z ↦ by simp [Complex.sin_neg]) hkt_sq_lim h_tend0
  · simp only [ite_true] at h_tend0 ⊢
    exact eq_zero_of_even_norm_sq_tendsto Complex.continuous_cos
      (fun z ↦ by simp [Complex.cos_neg]) hkt_sq_lim h_tend0

/-- For `E Γ₀ + i Γ₀ → E_tilde` satisfying `evenQuantCond`, `cos (a √(2 m E_tilde) / ℏ) = 0` and
`E_tilde = innerBarrierDecayEnergy a m ℏ j` for some odd `j : ℕ`. -/
theorem tendsto_decay_branch_even {L a m ℏ : ℝ} {E : ℝ → ℂ} {E_tilde : ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hlim : Tendsto (fun Γ₀ ↦ E Γ₀ + Complex.I * (Γ₀ : ℂ)) atTop (nhds E_tilde))
    (hq : ∀ᶠ Γ₀ in atTop, evenQuantCond L a m ℏ Γ₀ (E Γ₀)) :
    Complex.cos ((a : ℂ) * Complex.sqrt (2 * (m : ℂ) * E_tilde) / (ℏ : ℂ)) = 0 ∧
      ∃ j : ℕ, Odd j ∧ E_tilde = (innerBarrierDecayEnergy a m ℏ j : ℂ) := by
  have hcos := tendsto_decay_sin_or_cos_zero ha haL hm hℏ hlim true (by simpa using hq)
  simp only [ite_true] at hcos; rw [← mul_div_assoc] at hcos; refine ⟨hcos, ?_⟩
  rw [mul_div_assoc] at hcos
  rcases Complex.cos_eq_zero_iff.mp hcos with ⟨n, hn⟩
  refine ⟨(2 * n + 1).natAbs, ?_, ?_⟩
  · have : ((2 * n + 1).natAbs : ℤ) % 2 = 1 := by
      rcases Int.natAbs_eq (2 * n + 1) with h | h <;> omega
    exact Nat.odd_iff.mpr (by omega)
  · have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    have hℏ_ne : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
    have hsq : ((a : ℂ) * (Complex.sqrt (2 * (m : ℂ) * E_tilde) / (ℏ : ℂ))) ^ 2 =
        ((2 * (n : ℂ) + 1) * (Real.pi : ℂ) / 2) ^ 2 := by rw [hn]
    rw [mul_pow, div_pow, Complex.sq_sqrt] at hsq
    have hzn : (2 * (n : ℂ) + 1) ^ 2 = (((2 * n + 1).natAbs : ℕ) : ℂ) ^ 2 := by
      have h := congrArg (Int.cast (R := ℂ)) (Int.natAbs_sq (2 * n + 1)).symm
      rw [Int.cast_pow, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
        Int.cast_natCast] at h
      exact h
    calc E_tilde
      _ = (ℏ : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ) ^ 2) *
          ((a : ℂ) ^ 2 * (2 * (m : ℂ) * E_tilde / (ℏ : ℂ) ^ 2)) := by
        field_simp [ha_ne, hm_ne, hℏ_ne]
      _ = (ℏ : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ) ^ 2) *
          ((2 * (n : ℂ) + 1) * (Real.pi : ℂ) / 2) ^ 2 := by rw [hsq]
      _ = (innerBarrierDecayEnergy a m ℏ (2 * n + 1).natAbs : ℂ) := by
        rw [innerBarrierDecayEnergy_apply, mul_div_assoc, mul_pow, hzn]
        push_cast; field_simp [ha_ne, hm_ne, hℏ_ne]; ring

/-- For `E Γ₀ + i Γ₀ → E_tilde` satisfying `oddQuantCond`, `sin (a √(2 m E_tilde) / ℏ) = 0` and
`E_tilde = innerBarrierDecayEnergy a m ℏ j` for some even `j : ℕ`. -/
theorem tendsto_decay_branch_odd {L a m ℏ : ℝ} {E : ℝ → ℂ} {E_tilde : ℂ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ)
    (hlim : Tendsto (fun Γ₀ ↦ E Γ₀ + Complex.I * (Γ₀ : ℂ)) atTop (nhds E_tilde))
    (hq : ∀ᶠ Γ₀ in atTop, oddQuantCond L a m ℏ Γ₀ (E Γ₀)) :
    Complex.sin ((a : ℂ) * Complex.sqrt (2 * (m : ℂ) * E_tilde) / (ℏ : ℂ)) = 0 ∧
      ∃ j : ℕ, Even j ∧ E_tilde = (innerBarrierDecayEnergy a m ℏ j : ℂ) := by
  have hsin := tendsto_decay_sin_or_cos_zero ha haL hm hℏ hlim false (by simpa using hq)
  simp only [Bool.false_eq_true, ite_false] at hsin; rw [← mul_div_assoc] at hsin
  refine ⟨hsin, ?_⟩
  rw [mul_div_assoc] at hsin
  rcases Complex.sin_eq_zero_iff.mp hsin with ⟨n, hn⟩
  refine ⟨(2 * n).natAbs, ⟨n.natAbs, by omega⟩, ?_⟩
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hℏ_ne : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  have hsq : ((a : ℂ) * (Complex.sqrt (2 * (m : ℂ) * E_tilde) / (ℏ : ℂ))) ^ 2 =
      ((n : ℂ) * (Real.pi : ℂ)) ^ 2 := by rw [hn]
  rw [mul_pow, div_pow, Complex.sq_sqrt] at hsq
  have hzn : (2 * (n : ℂ)) ^ 2 = (((2 * n).natAbs : ℕ) : ℂ) ^ 2 := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.natAbs_sq (2 * n)).symm
    rw [Int.cast_pow, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h
    exact h
  calc E_tilde
    _ = (ℏ : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ) ^ 2) *
        ((a : ℂ) ^ 2 * (2 * (m : ℂ) * E_tilde / (ℏ : ℂ) ^ 2)) := by field_simp [ha_ne, hm_ne, hℏ_ne]
    _ = (ℏ : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ) ^ 2) * ((n : ℂ) * (Real.pi : ℂ)) ^ 2 := by rw [hsq]
    _ = (innerBarrierDecayEnergy a m ℏ (2 * n).natAbs : ℂ) := by
      rw [innerBarrierDecayEnergy_apply]; push_cast
      rw [← hzn]; field_simp [ha_ne, hm_ne, hℏ_ne]; ring

/-- Case-1 erratum disproof for `dynamical_tunneling_absorbing_barrier.tex:112`
(`arXiv:2608.16545v1`): `(sin (a * kt) = 0 ∨ cos (a * kt) = 0)` is NOT equivalent to
`∃ n : ℤ, kt = n * π / a` (witnessed by `kt = π / (2 * a)`), and instead is sharply equivalent
to `∃ j : ℤ, kt = j * π / (2 * a)`. -/
theorem paper_decayWaveNumber_erratum {a : ℝ} (ha : 0 < a) :
    (¬ ∀ kt : ℂ,
      (Complex.sin ((a : ℂ) * kt) = 0 ∨ Complex.cos ((a : ℂ) * kt) = 0) ↔
        ∃ n : ℤ, kt = (n : ℂ) * (Real.pi : ℂ) / (a : ℂ)) ∧
    (∀ kt : ℂ,
      (Complex.sin ((a : ℂ) * kt) = 0 ∨ Complex.cos ((a : ℂ) * kt) = 0) ↔
        ∃ j : ℤ, kt = (j : ℂ) * (Real.pi : ℂ) / (2 * (a : ℂ))) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨?_, fun kt ↦ ?_⟩
  · intro hall
    have hspec := (hall ((Real.pi : ℂ) / (2 * (a : ℂ)))).mp (Or.inr (by
      rw [show (a : ℂ) * ((Real.pi : ℂ) / (2 * (a : ℂ))) = (Real.pi : ℂ) / 2 by
        field_simp [ha_ne], Complex.cos_pi_div_two]))
    rcases hspec with ⟨n, hn⟩
    have hmul : (2 : ℂ) * (n : ℂ) = 1 := by
      have := congrArg (fun z : ℂ ↦ z * (2 * (a : ℂ)) / (Real.pi : ℂ)) hn
      field_simp [ha_ne, hpi_ne] at this; linear_combination -this
    have hre : 2 * n = 1 := by exact_mod_cast congrArg Complex.re hmul
    omega
  · constructor
    · rintro (hs | hc)
      · rcases Complex.sin_eq_zero_iff.mp hs with ⟨n, hn⟩
        refine ⟨2 * n, ?_⟩; push_cast
        have := congrArg (· / (a : ℂ)) hn; field_simp [ha_ne] at this ⊢; linear_combination this
      · rcases Complex.cos_eq_zero_iff.mp hc with ⟨n, hn⟩
        refine ⟨2 * n + 1, ?_⟩; push_cast
        have := congrArg (· / (a : ℂ)) hn; field_simp [ha_ne] at this ⊢; linear_combination this
    · rintro ⟨j, hj⟩
      have harg : (a : ℂ) * kt = (j : ℂ) * (Real.pi : ℂ) / 2 := by rw [hj]; field_simp [ha_ne]
      rcases Int.even_or_odd j with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · left; rw [harg, show ((n + n : ℤ) : ℂ) * (Real.pi : ℂ) / 2 = (n : ℂ) * (Real.pi : ℂ) by
          push_cast; ring]
        exact Complex.sin_int_mul_pi n
      · right; rw [harg, show ((2 * n + 1 : ℤ) : ℂ) * (Real.pi : ℂ) / 2 =
          (2 * (n : ℂ) + 1) * (Real.pi : ℂ) / 2 by push_cast; ring]
        exact Complex.cos_eq_zero_iff.mpr ⟨n, rfl⟩

/-- For every `j ≥ 1`, `0 < a < L`, `0 < m`, `0 < ℏ`, Banach's fixed-point theorem
(`ContractingWith.fixedPoint`) yields a decaying root branch `E_decay Γ₀` (satisfying
`evenQuantCond` for odd `j` and `oddQuantCond` for even `j`) with
`E_decay Γ₀ + i Γ₀ → innerBarrierDecayEnergy a m ℏ j` as `Γ₀ → ∞`. -/
theorem exists_decay_branch {L a m ℏ : ℝ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ E_decay : ℝ → ℂ,
      (∀ᶠ Γ₀ in atTop,
        (Odd j → evenQuantCond L a m ℏ Γ₀ (E_decay Γ₀)) ∧
        (Even j → oddQuantCond L a m ℏ Γ₀ (E_decay Γ₀)) ∧
        E_decay Γ₀ ≠ 0 ∧ E_decay Γ₀ ≠ -Complex.I * (Γ₀ : ℂ)) ∧
      Tendsto (fun Γ₀ ↦ E_decay Γ₀ + Complex.I * (Γ₀ : ℂ)) atTop
        (nhds (innerBarrierDecayEnergy a m ℏ j : ℂ)) := by
  set d := L - a; have hd : 0 < d := sub_pos.mpr haL
  set kt0 := (j : ℝ) * Real.pi / (2 * a)
  have hkt0 : 0 < kt0 := div_pos (mul_pos (Nat.cast_pos.mpr hj) Real.pi_pos) (by positivity)
  set σ := -(2 * m / ℏ ^ 2)
  have hσ : σ ≠ 0 := neg_ne_zero.mpr (by positivity : 0 < 2 * m / ℏ ^ 2).ne'
  obtain ⟨kt, _, hkt_fp, hkt_lim⟩ := branch_fixedPoint_exists ha hd hkt0 hσ (-1) (by simp) false
  set E_decay : ℝ → ℂ := fun Γ₀ ↦
    (ℏ : ℂ) ^ 2 * kt Γ₀ ^ 2 / (2 * (m : ℂ)) - Complex.I * (Γ₀ : ℂ)
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hℏ_ne : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  have h_elim : (ℏ : ℂ) ^ 2 * (kt0 : ℂ) ^ 2 / (2 * (m : ℂ)) =
      (innerBarrierDecayEnergy a m ℏ j : ℂ) := by
    rw [innerBarrierDecayEnergy_apply]; dsimp [kt0]; push_cast
    field_simp [ha_ne, hm_ne, hℏ_ne]; ring
  have hkt_sq : ∀ Γ₀, kt Γ₀ ^ 2 = 2 * (m : ℂ) * (E_decay Γ₀ + Complex.I * (Γ₀ : ℂ)) / (ℏ : ℂ) ^ 2 :=
    fun Γ₀ ↦ by dsimp [E_decay]; field_simp [hm_ne, hℏ_ne]; ring
  have hk_sq : ∀ (k : ℂ) (Γ₀ : ℝ),
      Complex.sqrt (k ^ 2 + Complex.I * ((σ * Γ₀ : ℝ) : ℂ)) ^ 2 =
        2 * (m : ℂ) * ((ℏ : ℂ) ^ 2 * k ^ 2 / (2 * (m : ℂ)) - Complex.I * (Γ₀ : ℂ)) /
          (ℏ : ℂ) ^ 2 := fun k Γ₀ ↦ by
    rw [Complex.sq_sqrt]; dsimp [σ]; push_cast; field_simp [hm_ne, hℏ_ne]; ring
  have hE_lim : Tendsto (fun Γ₀ ↦ E_decay Γ₀ + Complex.I * (Γ₀ : ℂ)) atTop
      (nhds (innerBarrierDecayEnergy a m ℏ j : ℂ)) := by
    have hshift : (fun Γ₀ ↦ E_decay Γ₀ + Complex.I * (Γ₀ : ℂ)) =
        fun Γ₀ ↦ (ℏ : ℂ) ^ 2 * kt Γ₀ ^ 2 / (2 * (m : ℂ)) := by ext Γ₀; dsimp [E_decay]; ring
    rw [hshift, ← h_elim]; exact (tendsto_const_nhds.mul (hkt_lim.pow 2)).div_const _
  refine ⟨E_decay, ?_, hE_lim⟩
  have hE0_nn : 0 ≤ innerBarrierDecayEnergy a m ℏ j := by
    rw [innerBarrierDecayEnergy_apply]; positivity
  have hE0_lt : ‖(innerBarrierDecayEnergy a m ℏ j : ℂ)‖ <
      innerBarrierDecayEnergy a m ℏ j + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hE0_nn]; linarith
  filter_upwards [hkt_fp, (tendsto_order.mp hE_lim.norm).2 _ hE0_lt,
    eventually_ge_atTop (innerBarrierDecayEnergy a m ℏ j + 2)] with
    Γ₀ ⟨hfp, him_d, hkt_ne, hw_ne⟩ hnorm_lt hΓbig
  have h2 := branchMap_fixedPt_eq ha.ne' hw_ne him_d hfp
  simp only [Bool.false_eq_true, ite_false] at h2
  have hE_ne0 : E_decay Γ₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_add, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at hnorm_lt
    linarith
  have hE_abs : E_decay Γ₀ ≠ -Complex.I * (Γ₀ : ℂ) := fun h ↦
    hkt_ne (sq_eq_zero_iff.mp (by rw [hkt_sq, h]; ring_nf))
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_, hE_ne0, hE_abs⟩
  · rw [evenQuantCond_iff_of_sq_eq (hk_sq (kt Γ₀) Γ₀) (hkt_sq Γ₀)]
    rcases hodd with ⟨n, rfl⟩
    have harg : (a : ℂ) * kt Γ₀ =
        (a : ℂ) * (kt Γ₀ - (kt0 : ℂ)) + (n : ℂ) * (Real.pi : ℂ) + (Real.pi : ℂ) / 2 := by
      dsimp [kt0]; push_cast; field_simp [ha_ne]; ring
    rw [harg, Complex.cos_add_pi_div_two, Complex.sin_add_pi_div_two,
      sin_add_nat_pi, cos_add_nat_pi]
    dsimp [d] at h2; linear_combination (-1 : ℂ) ^ n * h2
  · rw [oddQuantCond_iff_of_sq_eq (hk_sq (kt Γ₀) Γ₀) (hkt_sq Γ₀)]
    rcases heven with ⟨n, rfl⟩
    have harg : (a : ℂ) * kt Γ₀ = (a : ℂ) * (kt Γ₀ - (kt0 : ℂ)) + (n : ℂ) * (Real.pi : ℂ) := by
      dsimp [kt0]; push_cast; field_simp [ha_ne]; ring
    rw [harg, sin_add_nat_pi, cos_add_nat_pi]
    dsimp [d] at h2; linear_combination (-1 : ℂ) ^ n * (-h2)

/-- Eigenpair formulation of `exists_decay_branch`: for every `j ≥ 1`, a decaying square-well
eigenenergy branch exists (even for odd `j`, odd for even `j`) with
`E_decay Γ₀ + i Γ₀ → innerBarrierDecayEnergy a m ℏ j` as `Γ₀ → ∞`. -/
theorem exists_decay_eigenpair_branch {L a m ℏ : ℝ}
    (ha : 0 < a) (haL : a < L) (hm : 0 < m) (hℏ : 0 < ℏ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ E_decay : ℝ → ℂ,
      (∀ᶠ Γ₀ in atTop,
        (Odd j →
          ∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ (E_decay Γ₀) φ ∧ ∀ x, φ (-x) = φ x) ∧
        (Even j →
          ∃ φ, IsSquareWellEigenpair L a m ℏ Γ₀ (E_decay Γ₀) φ ∧ ∀ x, φ (-x) = -φ x)) ∧
      Tendsto (fun Γ₀ ↦ E_decay Γ₀ + Complex.I * (Γ₀ : ℂ)) atTop
        (nhds (innerBarrierDecayEnergy a m ℏ j : ℂ)) := by
  obtain ⟨E_decay, hq, hl⟩ := exists_decay_branch ha haL hm hℏ hj
  refine ⟨E_decay, ?_, hl⟩
  filter_upwards [hq] with Γ₀ ⟨he, ho, h0, habs⟩
  exact ⟨fun hodd ↦ (exists_even_eigenpair_iff_evenQuantCond ha haL hm hℏ h0 habs).mpr (he hodd),
    fun heven ↦ (exists_odd_eigenpair_iff_oddQuantCond ha haL hm hℏ h0 habs).mpr (ho heven)⟩

end Papers.arxiv_2608_16545
