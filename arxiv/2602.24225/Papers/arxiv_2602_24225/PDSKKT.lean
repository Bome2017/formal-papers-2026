module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2602_24225.PDSOptimization

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# KKT Theory and Active-Layer Bounds for PDS Optimization

Smooth $C^2(\mathbb{R})$ calculus of $g(x) = \exp(-\theta/x)$, canonical nonlinear programming
formulation of Power Division Superposition (PDS) on `Optimization.NonlinearProgram`, linear
independence constraint qualification (LICQ), KKT multiplier positivity and uniqueness, multiplier
sandwich bounds, and active-layer upper bounds from Sections III and VI of Adeel Mahmood,
*"Weighted Unequal Error Protection over a Rayleigh Fading Channel"* (`arXiv:2602.24225v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24225.pdsLayerGainDeriv`, `pdsLayerGainSecondDeriv`,
  `contDiff_pdsLayerGain`, `strictConvexOn_pdsLayerGain_Icc_half`,
  `strictConcaveOn_pdsLayerGain_Ici_half`: $C^2(\mathbb{R})$ calculus and curvature of $g$.
* `Papers.arxiv_2602_24225.pdsNLP`, `pdsNLP_isKKTPoint_iff`,
  `pdsNLP_lagrangianHessianMatrix_apply`, `pdsNLP_hasLICQ_of_mem_pdsTransformedSimplex`,
  `pdsKKT_lam_pos`, `IsOptPDSTransformed.existsUnique_isKKTPoint`: canonical `NonlinearProgram`,
  diagonal Lagrangian Hessian, LICQ, multiplier positivity, and multiplier uniqueness.
* `Papers.arxiv_2602_24225.pdsC`, `pdsLambdaMin`, `pdsLambdaMax`, `pdsMaxActiveLayers`,
  `pdsSingleLayerThreshold`, `IsOptPDSTransformed.pdsC_bounds_and_lam_mem_Icc`,
  `IsOptPDSTransformed.active_layer_bound`,
  `IsOptPDSTransformed.eq_single_of_singleLayerThreshold_lt`,
  `IsOptPDSTransformed.pdsActiveCount_le_logb`, `IsOptPDSTransformed.half_lt_first`:
  multiplier bounds, active-layer upper bounds, single-layer regime, logarithmic active-layer
  bound, and first-coordinate concavity-region bound.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`): Theorem 5, Section VI
  (`\label{maxtomin}`, `\label{stationarity}`--`\label{eq_const}`),
  Lemmas 5--8, and Corollary 3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter Real Set Matrix Optimization
open scoped BigOperators Topology ContDiff

/-! ### 1. $C^2(\mathbb{R})$ calculus and curvature of `pdsLayerGain` -/

section LayerGainCalculus

/-- First derivative $g'(x) = (\theta / x^2) \exp(-\theta / x)$ for $x > 0$ and $0$ for
$x \le 0$. -/
def pdsLayerGainDeriv (θ x : ℝ) : ℝ :=
  if 0 < x then (θ / x ^ 2) * Real.exp (-θ / x) else 0

theorem pdsLayerGainDeriv_def (θ x : ℝ) :
    pdsLayerGainDeriv θ x = if 0 < x then (θ / x ^ 2) * Real.exp (-θ / x) else 0 := rfl

@[simp, grind =]
theorem pdsLayerGainDeriv_of_nonpos {θ x : ℝ} (hx : x ≤ 0) : pdsLayerGainDeriv θ x = 0 := by
  rw [pdsLayerGainDeriv_def]; split_ifs <;> [linarith; rfl]

theorem pdsLayerGainDeriv_of_pos {θ x : ℝ} (hx : 0 < x) :
    pdsLayerGainDeriv θ x = (θ / x ^ 2) * Real.exp (-θ / x) := by
  rw [pdsLayerGainDeriv_def]; split_ifs; rfl

theorem pdsLayerGainDeriv_eq_psi_div {θ x : ℝ} (hθ : θ ≠ 0) (hx : 0 < x) :
    pdsLayerGainDeriv θ x = psi (θ / x) / θ := by
  rw [pdsLayerGainDeriv_of_pos hx, psi_def]
  have hneg : -(θ / x) = -θ / x := by ring
  rw [hneg]; field_simp [hθ, hx.ne']

theorem pdsLayerGainDeriv_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) : 0 ≤ pdsLayerGainDeriv θ x := by
  rw [pdsLayerGainDeriv_def]; split_ifs
  · exact mul_nonneg (div_nonneg hθ (sq_nonneg x)) (Real.exp_pos _).le
  · exact le_rfl

theorem pdsLayerGainDeriv_pos {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    0 < pdsLayerGainDeriv θ x := by
  rw [pdsLayerGainDeriv_of_pos hx]
  exact mul_pos (div_pos hθ (sq_pos_of_pos hx)) (Real.exp_pos _)

/-- Second derivative $g''(x) = (\theta(\theta - 2x) / x^4) \exp(-\theta / x)$ for $x > 0$ and
$0$ for $x \le 0$. -/
def pdsLayerGainSecondDeriv (θ x : ℝ) : ℝ :=
  if 0 < x then (θ * (θ - 2 * x) / x ^ 4) * Real.exp (-θ / x) else 0

theorem pdsLayerGainSecondDeriv_def (θ x : ℝ) :
    pdsLayerGainSecondDeriv θ x =
      if 0 < x then (θ * (θ - 2 * x) / x ^ 4) * Real.exp (-θ / x) else 0 := rfl

@[simp, grind =]
theorem pdsLayerGainSecondDeriv_of_nonpos {θ x : ℝ} (hx : x ≤ 0) :
    pdsLayerGainSecondDeriv θ x = 0 := by
  rw [pdsLayerGainSecondDeriv_def]; split_ifs <;> [linarith; rfl]

theorem pdsLayerGainSecondDeriv_of_pos {θ x : ℝ} (hx : 0 < x) :
    pdsLayerGainSecondDeriv θ x = (θ * (θ - 2 * x) / x ^ 4) * Real.exp (-θ / x) := by
  rw [pdsLayerGainSecondDeriv_def]; split_ifs; rfl

theorem pdsLayerGainSecondDeriv_pos_of_lt_half {θ x : ℝ} (hθ : 0 < θ) (hx0 : 0 < x)
    (hx : x < θ / 2) : 0 < pdsLayerGainSecondDeriv θ x := by
  rw [pdsLayerGainSecondDeriv_of_pos hx0]
  exact mul_pos (div_pos (mul_pos hθ (by linarith)) (pow_pos hx0 4)) (Real.exp_pos _)

@[simp]
theorem pdsLayerGainSecondDeriv_eq_zero_at_half (θ : ℝ) :
    pdsLayerGainSecondDeriv θ (θ / 2) = 0 := by
  rw [pdsLayerGainSecondDeriv_def]; split_ifs <;> ring

theorem pdsLayerGainSecondDeriv_neg_of_half_lt {θ x : ℝ} (hθ : 0 < θ) (hx : θ / 2 < x) :
    pdsLayerGainSecondDeriv θ x < 0 := by
  have hx0 : 0 < x := by linarith
  rw [pdsLayerGainSecondDeriv_of_pos hx0]
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hθ (by linarith)) (pow_pos hx0 4))
    (Real.exp_pos _)

theorem pdsLayerGainSecondDeriv_nonpos_of_half_le {θ x : ℝ} (hθ : 0 < θ) (hx : θ / 2 ≤ x) :
    pdsLayerGainSecondDeriv θ x ≤ 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · exact (pdsLayerGainSecondDeriv_neg_of_half_lt hθ hlt).le

private lemma tendsto_inv_pow_mul_exp_neg_div_nhdsGT_zero {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ (1 / x ^ k) * Real.exp (-θ / x)) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun x : ℝ ↦ θ * x⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_const_mul_atTop_iff_pos tendsto_inv_nhdsGT_zero).mpr hθ
  have hlim : Tendsto (fun x : ℝ ↦ θ⁻¹ ^ k * ((θ * x⁻¹) ^ k * Real.exp (-(θ * x⁻¹))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hdiv).const_mul (θ⁻¹ ^ k)
  refine hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
  have hx0 : 0 < x := hx
  dsimp only
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel_left₀ hθ.ne', inv_pow, one_div,
    show -(θ * x⁻¹) = -θ / x by ring]

/-- Right-hand limit $\lim_{x \to 0^+} g'(x) = 0$ for $\theta > 0$. -/
theorem tendsto_pdsLayerGainDeriv_nhdsGT_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (pdsLayerGainDeriv θ) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ ↦ θ * ((1 / x ^ 2) * Real.exp (-θ / x))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_pow_mul_exp_neg_div_nhdsGT_zero hθ 2).const_mul θ
  refine ht.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
  rw [pdsLayerGainDeriv_of_pos hx]; ring

/-- Right-hand limit $\lim_{x \to 0^+} g''(x) = 0$ for $\theta > 0$. -/
theorem tendsto_pdsLayerGainSecondDeriv_nhdsGT_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (pdsLayerGainSecondDeriv θ) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ ↦
      θ ^ 2 * ((1 / x ^ 4) * Real.exp (-θ / x)) - 2 * θ * ((1 / x ^ 3) * Real.exp (-θ / x)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      ((tendsto_inv_pow_mul_exp_neg_div_nhdsGT_zero hθ 4).const_mul (θ ^ 2)).sub
        ((tendsto_inv_pow_mul_exp_neg_div_nhdsGT_zero hθ 3).const_mul (2 * θ))
  refine ht.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
  have hx0 : 0 < x := hx
  rw [pdsLayerGainSecondDeriv_of_pos hx0]; field_simp [hx0.ne']

private lemma hasDerivAt_pdsLayerGain_of_pos {θ x : ℝ} (hx : 0 < x) :
    HasDerivAt (pdsLayerGain θ) (pdsLayerGainDeriv θ x) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-θ * y⁻¹)) (pdsLayerGainDeriv θ x) x := by
    refine (((hasDerivAt_inv hx.ne').const_mul (-θ)).exp).congr_deriv ?_
    rw [pdsLayerGainDeriv_of_pos hx, show -θ * x⁻¹ = -θ / x by ring]; ring
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
    dsimp only; rw [pdsLayerGain_of_pos hy, show -θ / y = -θ * y⁻¹ by ring])

private lemma hasDerivAt_pdsLayerGainDeriv_of_pos {θ x : ℝ} (hx : 0 < x) :
    HasDerivAt (pdsLayerGainDeriv θ) (pdsLayerGainSecondDeriv θ x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ θ * (y ^ 2)⁻¹) (-2 * θ / x ^ 3) x := by
    refine (((hasDerivAt_pow 2 x).fun_inv (pow_ne_zero 2 hx.ne')).const_mul θ).congr_deriv ?_
    push_cast; field_simp [hx.ne']
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-θ * y⁻¹)) ((θ / x ^ 2) * Real.exp (-θ / x)) x := by
    refine (((hasDerivAt_inv hx.ne').const_mul (-θ)).exp).congr_deriv ?_
    rw [show -θ * x⁻¹ = -θ / x by ring]; ring
  have hm : HasDerivAt (fun y : ℝ ↦ (θ * (y ^ 2)⁻¹) * Real.exp (-θ * y⁻¹))
      (pdsLayerGainSecondDeriv θ x) x := by
    refine (h1.fun_mul h2).congr_deriv ?_
    rw [pdsLayerGainSecondDeriv_of_pos hx, show -θ * x⁻¹ = -θ / x by ring]
    field_simp [hx.ne']; ring
  exact hm.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
    dsimp only; rw [pdsLayerGainDeriv_of_pos hy, div_eq_mul_inv, show -θ / y = -θ * y⁻¹ by ring])

private lemma hasDerivAt_zero_and_continuous_of_tendsto_nhdsGT {f f' : ℝ → ℝ}
    (hnonpos : ∀ x ≤ 0, f x = 0) (hf'_nonpos : ∀ x ≤ 0, f' x = 0)
    (hcont0 : ContinuousAt f 0) (hderiv : ∀ x > 0, HasDerivAt f (f' x) x)
    (hlim : Tendsto f' (𝓝[>] 0) (𝓝 0)) (hf'_cont_pos : ∀ x > 0, ContinuousAt f' x) :
    HasDerivAt f (f' 0) 0 ∧ Continuous f' := by
  have hf'0 : f' 0 = 0 := hf'_nonpos 0 le_rfl
  have hf'_cont0 : ContinuousAt f' 0 := Metric.continuousAt_iff.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases le_or_gt y 0 with hy0 | hy0 <;>
      [simpa [hf'_nonpos y hy0, hf'0] using hε; simpa [hf'0] using hball hy0 hy]
  refine ⟨?_, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  · rw [hf'0, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf'_cont0 ε hε
    refine ⟨δ, hδ, fun t ht_ne ht_dist ↦ ?_⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [hnonpos t ht.le, hnonpos 0 le_rfl, hε]
    · exact absurd rfl ht_ne
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht (fun z hz ↦ by
        rcases eq_or_lt_of_le hz.1 with rfl | hz0 <;>
          [exact hcont0.continuousWithinAt; exact (hderiv z hz0).continuousAt.continuousWithinAt])
        fun z hz ↦ hderiv z hz.1
      have hc_dist : dist c 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
        rw [Real.dist_eq, sub_zero, abs_of_pos ht] at ht_dist; exact hc.2.trans ht_dist
      rw [show t⁻¹ • (f (0 + t) - f 0) = f' c by
        rw [zero_add, smul_eq_mul, inv_mul_eq_div]; simpa [sub_zero] using hslope.symm]
      simpa [hf'0] using hball hc_dist
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr
        (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ (hf'_nonpos y hy.le).symm)
    · exact hf'_cont0
    · exact hf'_cont_pos x hx

private lemma hasDerivAt_zero_and_continuous_pdsLayerGainDeriv {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (pdsLayerGain θ) (pdsLayerGainDeriv θ 0) 0 ∧ Continuous (pdsLayerGainDeriv θ) :=
  hasDerivAt_zero_and_continuous_of_tendsto_nhdsGT
    (fun _ hx ↦ pdsLayerGain_of_nonpos hx) (fun _ hx ↦ pdsLayerGainDeriv_of_nonpos hx)
    (continuous_pdsLayerGain hθ).continuousAt (fun _ hx ↦ hasDerivAt_pdsLayerGain_of_pos hx)
    (tendsto_pdsLayerGainDeriv_nhdsGT_zero hθ)
    (fun _ hx ↦ (hasDerivAt_pdsLayerGainDeriv_of_pos hx).continuousAt)

/-- Continuity of $g'$ across $\mathbb{R}$ for $\theta > 0$. -/
theorem continuous_pdsLayerGainDeriv {θ : ℝ} (hθ : 0 < θ) : Continuous (pdsLayerGainDeriv θ) :=
  (hasDerivAt_zero_and_continuous_pdsLayerGainDeriv hθ).2

/-- Pointwise first derivative of $g(x)$ across $\mathbb{R}$ (including $x = 0$). -/
theorem hasDerivAt_pdsLayerGain {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (pdsLayerGain θ) (pdsLayerGainDeriv θ x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [pdsLayerGainDeriv_of_nonpos hx.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ by simp [pdsLayerGain_of_nonpos hy.le])
  · exact (hasDerivAt_zero_and_continuous_pdsLayerGainDeriv hθ).1
  · exact hasDerivAt_pdsLayerGain_of_pos hx

private lemma hasDerivAt_zero_and_continuous_pdsLayerGainSecondDeriv {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (pdsLayerGainDeriv θ) (pdsLayerGainSecondDeriv θ 0) 0 ∧
      Continuous (pdsLayerGainSecondDeriv θ) :=
  hasDerivAt_zero_and_continuous_of_tendsto_nhdsGT
    (fun _ hx ↦ pdsLayerGainDeriv_of_nonpos hx) (fun _ hx ↦ pdsLayerGainSecondDeriv_of_nonpos hx)
    (continuous_pdsLayerGainDeriv hθ).continuousAt
    (fun _ hx ↦ hasDerivAt_pdsLayerGainDeriv_of_pos hx)
    (tendsto_pdsLayerGainSecondDeriv_nhdsGT_zero hθ) fun x hx ↦ by
      have hnum : ContinuousAt (fun y : ℝ ↦ θ * (θ - 2 * y)) x :=
        continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      have hc : ContinuousAt
          (fun y : ℝ ↦ (θ * (θ - 2 * y) / y ^ 4) * Real.exp (-θ / y)) x :=
        (hnum.div (continuousAt_id.pow 4) (pow_ne_zero 4 hx.ne')).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hx.ne'))
      exact hc.congr (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
        (pdsLayerGainSecondDeriv_of_pos hy).symm)

/-- Continuity of $g''$ across $\mathbb{R}$ for $\theta > 0$. -/
theorem continuous_pdsLayerGainSecondDeriv {θ : ℝ} (hθ : 0 < θ) :
    Continuous (pdsLayerGainSecondDeriv θ) :=
  (hasDerivAt_zero_and_continuous_pdsLayerGainSecondDeriv hθ).2

/-- Pointwise second derivative of $g(x)$ across $\mathbb{R}$ (including $x = 0$). -/
theorem hasDerivAt_pdsLayerGainDeriv {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (pdsLayerGainDeriv θ) (pdsLayerGainSecondDeriv θ x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [pdsLayerGainSecondDeriv_of_nonpos hx.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ by
        simp [pdsLayerGainDeriv_of_nonpos hy.le])
  · exact (hasDerivAt_zero_and_continuous_pdsLayerGainSecondDeriv hθ).1
  · exact hasDerivAt_pdsLayerGainDeriv_of_pos hx

/-- Global $C^2(\mathbb{R})$ smoothness of the single-layer PDS gain $g(x)$. -/
theorem contDiff_pdsLayerGain {θ : ℝ} (hθ : 0 < θ) : ContDiff ℝ 2 (pdsLayerGain θ) := by
  have hd1 : deriv (pdsLayerGain θ) = pdsLayerGainDeriv θ :=
    funext fun x ↦ (hasDerivAt_pdsLayerGain hθ x).deriv
  have hd2 : deriv (pdsLayerGainDeriv θ) = pdsLayerGainSecondDeriv θ :=
    funext fun x ↦ (hasDerivAt_pdsLayerGainDeriv hθ x).deriv
  have hc1 : ContDiff ℝ 1 (pdsLayerGainDeriv θ) :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_pdsLayerGainDeriv hθ x).differentiableAt,
      hd2 ▸ continuous_pdsLayerGainSecondDeriv hθ⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (hasDerivAt_pdsLayerGain hθ x).differentiableAt, by simp, hd1 ▸ hc1⟩

/-- Strict convexity of $g(x)$ on $[0, \theta/2]$ for $\theta > 0$. -/
theorem strictConvexOn_pdsLayerGain_Icc_half {θ : ℝ} (hθ : 0 < θ) :
    StrictConvexOn ℝ (Icc 0 (θ / 2)) (pdsLayerGain θ) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 (θ / 2))
    (continuous_pdsLayerGain hθ).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hd1 : deriv (pdsLayerGain θ) = pdsLayerGainDeriv θ :=
    funext fun y ↦ (hasDerivAt_pdsLayerGain hθ y).deriv
  change 0 < deriv (deriv (pdsLayerGain θ)) x
  rw [hd1, (hasDerivAt_pdsLayerGainDeriv hθ x).deriv]
  exact pdsLayerGainSecondDeriv_pos_of_lt_half hθ hx.1 hx.2

/-- Strict concavity of $g(x)$ on $[\theta/2, \infty)$ for $\theta > 0$. -/
theorem strictConcaveOn_pdsLayerGain_Ici_half {θ : ℝ} (hθ : 0 < θ) :
    StrictConcaveOn ℝ (Ici (θ / 2)) (pdsLayerGain θ) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici (θ / 2))
    (continuous_pdsLayerGain hθ).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hd1 : deriv (pdsLayerGain θ) = pdsLayerGainDeriv θ :=
    funext fun y ↦ (hasDerivAt_pdsLayerGain hθ y).deriv
  change deriv (deriv (pdsLayerGain θ)) x < 0
  rw [hd1, (hasDerivAt_pdsLayerGainDeriv hθ x).deriv]
  exact pdsLayerGainSecondDeriv_neg_of_half_lt hθ hx

end LayerGainCalculus

/-! ### 2. Canonical `Optimization.NonlinearProgram`, KKT, Hessian, LICQ, and multipliers -/

section NonlinearProgramFormulation

/-- Canonical smooth nonlinear program
$\min \{ -G(\vec{x}) \mid \sum_i (2^R)^i x_i - 1 = 0,\ x_j \ge 0 \}$ for transformed PDS on
`EuclideanSpace ℝ (Fin K)`. -/
def pdsNLP {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    NonlinearProgram (EuclideanSpace ℝ (Fin K)) (Fin 1) (Fin K) where
  obj x := -pdsTransformedObj θ d (fun i ↦ x i)
  eqCon _ x := (∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * x i) - 1
  ineqCon j x := x j

@[simp]
theorem pdsNLP_obj {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    (pdsNLP R θ d).obj x = -pdsTransformedObj θ d (fun i ↦ x i) := rfl

@[simp]
theorem pdsNLP_eqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (a : Fin 1)
    (x : EuclideanSpace ℝ (Fin K)) :
    (pdsNLP R θ d).eqCon a x = (∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * x i) - 1 := rfl

@[simp]
theorem pdsNLP_ineqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K)
    (x : EuclideanSpace ℝ (Fin K)) : (pdsNLP R θ d).ineqCon j x = x j := rfl

theorem pdsNLP_isFeasible_toLp_iff {K : ℕ} (R θ : ℝ) (d x : Fin K → ℝ) :
    (pdsNLP R θ d).IsFeasible (WithLp.toLp 2 x) ↔ x ∈ pdsTransformedSimplex R K := by
  rw [(pdsNLP R θ d).isFeasible_iff, mem_pdsTransformedSimplex_iff]
  exact ⟨fun ⟨heq, hnn⟩ ↦ ⟨sub_eq_zero.mp (heq 0), hnn⟩,
    fun ⟨hsum, hnn⟩ ↦ ⟨fun _ ↦ sub_eq_zero.mpr hsum, hnn⟩⟩

theorem pdsNLP_mem_feasibleSet_toLp_iff {K : ℕ} (R θ : ℝ) (d x : Fin K → ℝ) :
    WithLp.toLp 2 x ∈ (pdsNLP R θ d).feasibleSet ↔ x ∈ pdsTransformedSimplex R K :=
  ((pdsNLP R θ d).mem_feasibleSet_iff).trans (pdsNLP_isFeasible_toLp_iff R θ d x)

theorem pdsNLP_ofLp_mem_pdsTransformedSimplex {K : ℕ} {R θ : ℝ} {d : Fin K → ℝ}
    {x : EuclideanSpace ℝ (Fin K)} (hx : x ∈ (pdsNLP R θ d).feasibleSet) :
    (fun i ↦ x i) ∈ pdsTransformedSimplex R K :=
  (pdsNLP_mem_feasibleSet_toLp_iff R θ d (fun i ↦ x i)).mp hx

theorem pdsNLP_feasibleSet_eq_image {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) :
    (pdsNLP R θ d).feasibleSet =
      (fun x : Fin K → ℝ ↦ WithLp.toLp 2 x) '' pdsTransformedSimplex R K := by
  ext x; refine ⟨fun hx ↦ ⟨fun i ↦ x i, pdsNLP_ofLp_mem_pdsTransformedSimplex hx, rfl⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩; exact (pdsNLP_mem_feasibleSet_toLp_iff R θ d v).mpr hv

/-- Twice continuous differentiability of `(pdsNLP R θ d).obj` for $\theta > 0$. -/
theorem contDiff_pdsNLP_obj {K : ℕ} {θ : ℝ} (hθ : 0 < θ) (R : ℝ) (d : Fin K → ℝ) :
    ContDiff ℝ 2 (pdsNLP R θ d).obj := by
  change ContDiff ℝ 2
    (fun x : EuclideanSpace ℝ (Fin K) ↦ -∑ i : Fin K, pdsLayerGain θ (x i) * d i)
  exact (ContDiff.sum fun i _ ↦
    ((contDiff_pdsLayerGain hθ).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).mul
      contDiff_const).neg

/-- Twice continuous differentiability of `(pdsNLP R θ d).eqCon`. -/
theorem contDiff_pdsNLP_eqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (a : Fin 1) :
    ContDiff ℝ 2 ((pdsNLP R θ d).eqCon a) :=
  (ContDiff.sum fun i _ ↦ contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub
    contDiff_const

/-- Twice continuous differentiability of `(pdsNLP R θ d).ineqCon`. -/
theorem contDiff_pdsNLP_ineqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K) :
    ContDiff ℝ 2 ((pdsNLP R θ d).ineqCon j) := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

/-- Fréchet derivative of `(pdsNLP R θ d).obj` on `EuclideanSpace ℝ (Fin K)`. -/
theorem hasFDerivAt_pdsNLP_obj {K : ℕ} {θ : ℝ} (hθ : 0 < θ) (R : ℝ) (d : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    HasFDerivAt (pdsNLP R θ d).obj
      (∑ i : Fin K, (-pdsLayerGainDeriv θ (x i) * d i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hterm : ∀ i : Fin K, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin K) ↦ -(pdsLayerGain θ (y i) * d i))
      ((-pdsLayerGainDeriv θ (x i) * d i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
    let pr := EuclideanSpace.proj (𝕜 := ℝ) i
    have h0 : HasDerivAt (pdsLayerGain θ) (pdsLayerGainDeriv θ (x i)) (pr x) :=
      hasDerivAt_pdsLayerGain hθ (x i)
    have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) ↦ pdsLayerGain θ (y i))
        (pdsLayerGainDeriv θ (x i) • pr) x :=
      HasDerivAt.comp_hasFDerivAt x h0 pr.hasFDerivAt
    exact ((HasFDerivAt.mul_const hc (d i)).neg).congr_fderiv (by ext u; simp [pr]; ring)
  exact (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      simp only [pdsNLP_obj, pdsTransformedObj_def, Finset.sum_neg_distrib])

theorem fderiv_pdsNLP_obj {K : ℕ} {θ : ℝ} (hθ : 0 < θ) (R : ℝ) (d : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    fderiv ℝ (pdsNLP R θ d).obj x =
      ∑ i : Fin K, (-pdsLayerGainDeriv θ (x i) * d i) • EuclideanSpace.proj (𝕜 := ℝ) i :=
  (hasFDerivAt_pdsNLP_obj hθ R d x).fderiv

theorem fderiv_pdsNLP_eqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (a : Fin 1)
    (x : EuclideanSpace ℝ (Fin K)) :
    fderiv ℝ ((pdsNLP R θ d).eqCon a) x =
      ∑ i : Fin K, (((2 : ℝ) ^ R) ^ (i : ℕ)) • EuclideanSpace.proj (𝕜 := ℝ) i := by
  have hd : HasFDerivAt ((pdsNLP R θ d).eqCon a)
      (∑ i : Fin K, (((2 : ℝ) ^ R) ^ (i : ℕ)) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin K))) fun (i : Fin K) _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul
        (((2 : ℝ) ^ R) ^ (i : ℕ))).sub_const 1
  exact hd.fderiv

theorem fderiv_pdsNLP_ineqCon {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K)
    (x : EuclideanSpace ℝ (Fin K)) :
    fderiv ℝ ((pdsNLP R θ d).ineqCon j) x = EuclideanSpace.proj (𝕜 := ℝ) j :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.fderiv

/-- Coordinate characterization of KKT points of `pdsNLP` with equality multiplier
`fun _ ↦ -lam`. -/
theorem pdsNLP_isKKTPoint_iff {K : ℕ} {θ : ℝ} (hθ : 0 < θ) (R : ℝ) (d x : Fin K → ℝ)
    (lam : ℝ) (μ : Fin K → ℝ) :
    (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 x) (fun _ ↦ -lam) μ ↔
      x ∈ pdsTransformedSimplex R K ∧ (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * x i = 0) ∧
        ∀ i : Fin K,
          -pdsLayerGainDeriv θ (x i) * d i + lam * ((2 : ℝ) ^ R) ^ (i : ℕ) - μ i = 0 := by
  rw [(pdsNLP R θ d).isKKTPoint_iff, pdsNLP_isFeasible_toLp_iff,
    fderiv_pdsNLP_obj hθ R d (WithLp.toLp 2 x)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hstat i
    have hi := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin K)) ↦
      L (EuclideanSpace.single i (1 : ℝ))) hstat
    simp [fderiv_pdsNLP_eqCon, fderiv_pdsNLP_ineqCon] at hi
    linarith
  · intro hcoord; ext w
    simp only [fderiv_pdsNLP_eqCon, fderiv_pdsNLP_ineqCon, FunLike.coe_sub,
      Pi.sub_apply, FunLike.coe_zero, Pi.zero_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_one, PiLp.proj_apply]
    calc (∑ i : Fin K, (-pdsLayerGainDeriv θ (x i) * d i) * w i) -
          (-lam * ∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * w i) - ∑ i : Fin K, μ i * w i
        = ∑ i : Fin K,
            (-pdsLayerGainDeriv θ (x i) * d i + lam * ((2 : ℝ) ^ R) ^ (i : ℕ) - μ i) * w i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hcoord i, zero_mul]

/-- Explicit diagonal evaluation of `lagrangianSecondDeriv` for `pdsNLP`. -/
theorem pdsNLP_lagrangianSecondDeriv_apply {K : ℕ} {θ : ℝ} (hθ : 0 < θ) (R : ℝ) (d : Fin K → ℝ)
    (x p q : EuclideanSpace ℝ (Fin K)) (μEq : Fin 1 → ℝ) (μ : Fin K → ℝ) :
    (pdsNLP R θ d).lagrangianSecondDeriv x μEq μ p q =
      ∑ i : Fin K, (-pdsLayerGainSecondDeriv θ (x i) * d i) * p i * q i := by
  let pr := fun i : Fin K ↦ EuclideanSpace.proj (𝕜 := ℝ) i
  have hLd : (fun y : EuclideanSpace ℝ (Fin K) ↦
      fderiv ℝ (fun z ↦ (pdsNLP R θ d).lagrangian z μEq μ) y) =
      fun y ↦ (∑ i : Fin K, (-pdsLayerGainDeriv θ (y i) * d i) • pr i) -
        (∑ a : Fin 1, μEq a • ∑ i : Fin K, (((2 : ℝ) ^ R) ^ (i : ℕ)) • pr i) -
        (∑ j : Fin K, μ j • pr j) := by
    ext y w
    rw [(pdsNLP R θ d).fderiv_lagrangian μEq μ
      ((contDiff_pdsNLP_obj hθ R d).differentiable (by norm_num) y)
      (fun a ↦ (contDiff_pdsNLP_eqCon R θ d a).differentiable (by norm_num) y)
      (fun j ↦ (contDiff_pdsNLP_ineqCon R θ d j).differentiable (by norm_num) y),
      fderiv_pdsNLP_obj hθ R d y]
    simp [fderiv_pdsNLP_eqCon, fderiv_pdsNLP_ineqCon, pr]
  have hsum_d : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin K) ↦
        ∑ i : Fin K, (-pdsLayerGainDeriv θ (y i) * d i) • pr i)
      (∑ i : Fin K, ((-pdsLayerGainSecondDeriv θ (x i) * d i) • pr i).smulRight (pr i)) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ by
      have h0 : HasDerivAt (pdsLayerGainDeriv θ) (pdsLayerGainSecondDeriv θ (x i)) (pr i x) :=
        hasDerivAt_pdsLayerGainDeriv hθ (x i)
      have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) ↦ pdsLayerGainDeriv θ (y i))
          (pdsLayerGainSecondDeriv θ (x i) • pr i) x :=
        HasDerivAt.comp_hasFDerivAt x h0 (pr i).hasFDerivAt
      have hsc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin K) ↦ -pdsLayerGainDeriv θ (y i) * d i)
          ((-pdsLayerGainSecondDeriv θ (x i) * d i) • pr i) x :=
        (HasFDerivAt.mul_const hc.neg (d i)).congr_fderiv (by ext u; simp [pr]; ring)
      exact HasFDerivAt.smul_const hsc (pr i)
  have hL2 : (pdsNLP R θ d).lagrangianSecondDeriv x μEq μ =
      ∑ i : Fin K, ((-pdsLayerGainSecondDeriv θ (x i) * d i) • pr i).smulRight (pr i) := by
    rw [(pdsNLP R θ d).lagrangianSecondDeriv_def, hLd]
    simpa using ((hsum_d.sub_const _).sub_const _).fderiv
  rw [hL2]; simp [pr, mul_assoc]

/-- Diagonal entries of `lagrangianHessianMatrix` for `pdsNLP`. -/
theorem pdsNLP_lagrangianHessianMatrix_apply {K : ℕ} {θ : ℝ} (hθ : 0 < θ) (R : ℝ) (d : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin K)) (μEq : Fin 1 → ℝ) (μ : Fin K → ℝ) (j k : Fin K) :
    (pdsNLP R θ d).lagrangianHessianMatrix x μEq μ j k =
      if j = k then -pdsLayerGainSecondDeriv θ (x j) * d j else 0 := by
  rw [(pdsNLP R θ d).lagrangianHessianMatrix_apply,
    pdsNLP_lagrangianSecondDeriv_apply hθ R d x _ _ μEq μ]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [hjk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [Ne.symm hjk]
    · simp [hij]

/-- Quadratic-form formula $p^\top \nabla_{xx}^2 \mathcal{L}(x, \mu_{\mathrm{eq}}, \mu) p =
\sum_i (-g''(x_i) d_i) p_i^2$. -/
theorem pdsNLP_dotProduct_lagrangianHessianMatrix_mulVec {K : ℕ} {θ : ℝ} (hθ : 0 < θ) (R : ℝ)
    (d : Fin K → ℝ) (x : EuclideanSpace ℝ (Fin K)) (μEq : Fin 1 → ℝ) (μ p : Fin K → ℝ) :
    p ⬝ᵥ ((pdsNLP R θ d).lagrangianHessianMatrix x μEq μ *ᵥ p) =
      ∑ i : Fin K, (-pdsLayerGainSecondDeriv θ (x i) * d i) * p i ^ 2 := by
  have h := (pdsNLP R θ d).lagrangianSecondDeriv_eq_dotProduct_mulVec x
    (WithLp.toLp 2 p) (WithLp.toLp 2 p) μEq μ
  rw [pdsNLP_lagrangianSecondDeriv_apply hθ R d] at h
  refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  change (-pdsLayerGainSecondDeriv θ (x i) * d i) * p i * p i = _; ring

/-- Coordinate characterization of `(pdsNLP R θ d).activeKernel`. -/
theorem pdsNLP_mem_activeKernel_toLp_iff {K : ℕ} (R θ : ℝ) (d x p : Fin K → ℝ) :
    WithLp.toLp 2 p ∈ (pdsNLP R θ d).activeKernel (WithLp.toLp 2 x) ↔
      (∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * p i = 0) ∧ ∀ j : Fin K, x j = 0 → p j = 0 := by
  rw [(pdsNLP R θ d).mem_activeKernel_iff]
  simp [fderiv_pdsNLP_eqCon, fderiv_pdsNLP_ineqCon, (pdsNLP R θ d).mem_activeSet_iff]

/-- LICQ holds for `pdsNLP` at any point $x$ with a nonzero coordinate $x_{i_0} \ne 0$. -/
theorem pdsNLP_hasLICQ_of_ne_zero {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) {x : Fin K → ℝ} {i₀ : Fin K}
    (hi₀ : x i₀ ≠ 0) : (pdsNLP R θ d).HasLICQ (WithLp.toLp 2 x) := by
  rw [(pdsNLP R θ d).hasLICQ_iff_forall_sum_eq_zero]
  intro μEq lam hzero hsum
  have hcoord : ∀ j : Fin K, μEq 0 * ((2 : ℝ) ^ R) ^ (j : ℕ) + lam j = 0 := fun j ↦ by
    have hj := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin K)) ↦
      L (EuclideanSpace.single j (1 : ℝ))) hsum
    simpa [fderiv_pdsNLP_eqCon, fderiv_pdsNLP_ineqCon] using hj
  have hlam0 : lam i₀ = 0 := hzero i₀ (by simpa [(pdsNLP R θ d).mem_activeSet_iff] using hi₀)
  have hpow0 : ((2 : ℝ) ^ R) ^ (i₀ : ℕ) ≠ 0 :=
    (pow_pos (Real.rpow_pos_of_pos two_pos R) _).ne'
  have hμ0 : μEq 0 = 0 :=
    (mul_eq_zero.mp (by linarith [hcoord i₀])).resolve_right hpow0
  refine ⟨funext fun a ↦ by rw [Subsingleton.elim a 0, Pi.zero_apply, hμ0],
    funext fun j ↦ ?_⟩
  simp only [Pi.zero_apply]
  have hj := hcoord j
  rw [hμ0, zero_mul, zero_add] at hj
  exact hj

theorem pdsNLP_hasLICQ_of_pos {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) {x : Fin K → ℝ} {i₀ : Fin K}
    (hi₀ : 0 < x i₀) : (pdsNLP R θ d).HasLICQ (WithLp.toLp 2 x) :=
  pdsNLP_hasLICQ_of_ne_zero R θ d hi₀.ne'

/-- LICQ holds at every feasible point of $\mathcal{S}_K$. -/
theorem pdsNLP_hasLICQ_of_mem_pdsTransformedSimplex {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ)
    {x : Fin K → ℝ} (hx : x ∈ pdsTransformedSimplex R K) :
    (pdsNLP R θ d).HasLICQ (WithLp.toLp 2 x) := by
  obtain ⟨hsum, _⟩ := mem_pdsTransformedSimplex_iff.mp hx
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by linarith : ∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * x i ≠ 0)
  exact pdsNLP_hasLICQ_of_ne_zero R θ d (right_ne_zero_of_mul hi₀)

/-- Every KKT point of `pdsNLP` has strictly positive equality multiplier $\lambda > 0$. -/
theorem pdsKKT_lam_pos {K : ℕ} {R θ : ℝ} (hθ : 0 < θ) {d x : Fin K → ℝ} (hd : IsImportanceVec d)
    {lam : ℝ} {μ : Fin K → ℝ}
    (hkkt : (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 x) (fun _ ↦ -lam) μ) : 0 < lam := by
  obtain ⟨hx, _, hcs, hstat⟩ := (pdsNLP_isKKTPoint_iff hθ R d x lam μ).mp hkkt
  obtain ⟨hsum, hnn⟩ := mem_pdsTransformedSimplex_iff.mp hx
  obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by linarith : ∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * x i ≠ 0)
  have hxj : 0 < x j := lt_of_le_of_ne (hnn j) (Ne.symm (right_ne_zero_of_mul hjne))
  have hμ0 : μ j = 0 := (mul_eq_zero.mp (hcs j)).resolve_right hxj.ne'
  have hprod : 0 < lam * ((2 : ℝ) ^ R) ^ (j : ℕ) := by
    linarith [hstat j, hμ0, mul_pos (pdsLayerGainDeriv_pos hθ hxj) (hd.pos j)]
  exact (mul_pos_iff_of_pos_right (pow_pos (Real.rpow_pos_of_pos two_pos R) _)).mp hprod

/-- Strict complementarity holds automatically at every KKT point of `pdsNLP`. -/
theorem pdsKKT_hasStrictComplementarity {K : ℕ} {R θ : ℝ} (hθ : 0 < θ) {d x : Fin K → ℝ}
    (hd : IsImportanceVec d) {lam : ℝ} {μ : Fin K → ℝ}
    (hkkt : (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 x) (fun _ ↦ -lam) μ) :
    (pdsNLP R θ d).HasStrictComplementarity (WithLp.toLp 2 x) μ := by
  have hlam := pdsKKT_lam_pos hθ hd hkkt
  obtain ⟨_, _, _, hstat⟩ := (pdsNLP_isKKTPoint_iff hθ R d x lam μ).mp hkkt
  rw [(pdsNLP R θ d).hasStrictComplementarity_iff_ineqCon]
  intro j hj
  have hs := hstat j
  simp only [pdsNLP_ineqCon] at hj
  rw [hj, pdsLayerGainDeriv_of_nonpos le_rfl, neg_zero, zero_mul, zero_add] at hs
  have hpos : 0 < lam * ((2 : ℝ) ^ R) ^ (j : ℕ) :=
    mul_pos hlam (pow_pos (Real.rpow_pos_of_pos two_pos R) _)
  linarith

/-- Existence and uniqueness of KKT multipliers $(\lambda, \vec{\mu})$ at every maximizer of the
transformed PDS problem. -/
theorem IsOptPDSTransformed.existsUnique_isKKTPoint {K : ℕ} {R θ : ℝ} (hθ : 0 < θ)
    {d x : Fin K → ℝ} (hopt : IsOptPDSTransformed R θ d x) :
    ∃! p : ℝ × (Fin K → ℝ),
      (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 x) (fun _ ↦ -p.1) p.2 := by
  have hfeas : (pdsNLP R θ d).IsFeasible (WithLp.toLp 2 x) :=
    (pdsNLP_isFeasible_toLp_iff R θ d x).mpr hopt.1
  have hmin : IsMinOn (pdsNLP R θ d).obj (pdsNLP R θ d).feasibleSet (WithLp.toLp 2 x) :=
    fun y hy ↦ neg_le_neg (hopt.2 (pdsNLP_ofLp_mem_pdsTransformedSimplex hy))
  have hlicq := pdsNLP_hasLICQ_of_mem_pdsTransformedSimplex R θ d hopt.1
  obtain ⟨⟨μEq, μ⟩, hkkt, hunique⟩ :=
    (pdsNLP R θ d).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hfeas
      hmin.isLocalMinOn ((contDiff_pdsNLP_obj hθ R d).contDiffAt.differentiableAt (by norm_num))
      (fun a ↦ (contDiff_pdsNLP_eqCon R θ d a).contDiffAt.of_le one_le_two)
      (fun j ↦ (contDiff_pdsNLP_ineqCon R θ d j).contDiffAt.of_le one_le_two) hlicq
  have hμEq : (fun _ : Fin 1 ↦ -(-μEq 0)) = μEq := funext fun a ↦ by
    rw [Subsingleton.elim a 0, neg_neg]
  refine ⟨(-μEq 0, μ), by dsimp only; rwa [hμEq], fun ⟨lam', μ'⟩ hk' ↦ ?_⟩
  obtain ⟨h1_fn, rfl⟩ := Prod.mk.inj (hunique (fun _ ↦ -lam', μ') hk')
  have h1 : -lam' = μEq 0 := congr_fun h1_fn 0
  exact Prod.ext (by linarith) rfl

end NonlinearProgramFormulation

/-! ### 3. Multiplier bounds, active-layer bound, and single-layer regime -/

section MultiplierAndActiveLayerTheory

/-- Structural optimality predicate for transformed PDS margin vectors: antitone coordinates,
strictly positive first coordinate, zero-suffix property, and strict antitonicity across active
coordinates. -/
def HasPDSOptStructure {K : ℕ} (hK : 0 < K) (x : Fin K → ℝ) : Prop :=
  Antitone x ∧ 0 < x ⟨0, hK⟩ ∧ (∀ i : Fin K, x i = 0 ↔ ∀ j ≥ i, x j = 0) ∧
    StrictAntiOn x {i : Fin K | (i : ℕ) < pdsActiveCount x}

theorem hasPDSOptStructure_def {K : ℕ} (hK : 0 < K) (x : Fin K → ℝ) :
    HasPDSOptStructure hK x = (Antitone x ∧ 0 < x ⟨0, hK⟩ ∧
      (∀ i : Fin K, x i = 0 ↔ ∀ j ≥ i, x j = 0) ∧
      StrictAntiOn x {i : Fin K | (i : ℕ) < pdsActiveCount x}) := rfl

@[simp, grind =]
theorem hasPDSOptStructure_iff {K : ℕ} (hK : 0 < K) (x : Fin K → ℝ) :
    HasPDSOptStructure hK x ↔ Antitone x ∧ 0 < x ⟨0, hK⟩ ∧
      (∀ i : Fin K, x i = 0 ↔ ∀ j ≥ i, x j = 0) ∧
      StrictAntiOn x {i : Fin K | (i : ℕ) < pdsActiveCount x} := Iff.rfl

/-- Every maximizer of the transformed PDS problem satisfies `HasPDSOptStructure`. -/
theorem IsOptPDSTransformed.hasPDSOptStructure {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) {d x : Fin K → ℝ} (hd : IsImportanceVec d) (hopt : IsOptPDSTransformed R θ d x) :
    HasPDSOptStructure hK x :=
  ⟨hopt.antitone hR hθ hd, hopt.pos_zero hK hR hθ hd, hopt.eq_zero_iff_forall_ge hR hθ hd,
    hopt.strictAntiOn_active hR hθ hd⟩

/-- Last active layer index $\ell - 1 \in \mathrm{Fin}\,K$ ($0$ when $x$ has at most one active
coordinate). -/
def pdsActiveCutoff {K : ℕ} (hK : 0 < K) (x : Fin K → ℝ) : Fin K :=
  ⟨pdsActiveCount x - 1, by have := pdsActiveCount_le K x; omega⟩

theorem pdsActiveCutoff_val {K : ℕ} (hK : 0 < K) (x : Fin K → ℝ) :
    (pdsActiveCutoff hK x).1 = pdsActiveCount x - 1 := rfl

/-- Scaled multiplier $c_i(\lambda) = \lambda \theta (2^R)^i / d_i$. -/
def pdsC {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (i : Fin K) (lam : ℝ) : ℝ :=
  lam * θ * ((2 : ℝ) ^ R) ^ (i : ℕ) / d i

theorem pdsC_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (i : Fin K) (lam : ℝ) :
    pdsC R θ d i lam = lam * θ * ((2 : ℝ) ^ R) ^ (i : ℕ) / d i := rfl

/-- Lower multiplier bound $\lambda_{\min} = d_1 \theta e^{-\theta}$ ($0$ when $K = 0$). -/
def pdsLambdaMin {K : ℕ} (θ : ℝ) (d : Fin K → ℝ) : ℝ :=
  (if hK : 0 < K then d ⟨0, hK⟩ else 0) * θ * Real.exp (-θ)

theorem pdsLambdaMin_of_pos {K : ℕ} (hK : 0 < K) (θ : ℝ) (d : Fin K → ℝ) :
    pdsLambdaMin θ d = d ⟨0, hK⟩ * θ * Real.exp (-θ) := by
  rw [pdsLambdaMin, dite_eq_left_of_eq_true (eq_true hK)]

/-- Layer-$j$ upper multiplier bound $\lambda_{\max}(j) = 4 e^{-2} d_j / (\theta (2^R)^j)$. -/
def pdsLambdaMax {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K) : ℝ :=
  4 * Real.exp (-2) * d j / (θ * ((2 : ℝ) ^ R) ^ (j : ℕ))

theorem pdsLambdaMax_def {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) (j : Fin K) :
    pdsLambdaMax R θ d j = 4 * Real.exp (-2) * d j / (θ * ((2 : ℝ) ^ R) ^ (j : ℕ)) := rfl

/-- Upper bound $\ell_{\mathrm{PDS}} \in \{1, \dots, K\}$ on active PDS layers ($0$ when
$K = 0$). -/
def pdsMaxActiveLayers {K : ℕ} (R θ : ℝ) (d : Fin K → ℝ) : ℕ :=
  if hK : 0 < K then
    if 2 ≤ θ then 1
    else
      (Finset.univ.filter fun i : Fin K ↦
        ((2 : ℝ) ^ R) ^ (i.1 + 1) / d i ≤
          ((2 : ℝ) ^ R / d ⟨0, hK⟩) * (4 * Real.exp (-2) / (θ ^ 2 * Real.exp (-θ)))).sup
        fun i ↦ i.1 + 1
  else 0

theorem pdsMaxActiveLayers_of_pos {K : ℕ} (hK : 0 < K) (R θ : ℝ) (d : Fin K → ℝ) :
    pdsMaxActiveLayers R θ d =
      if 2 ≤ θ then 1
      else
        (Finset.univ.filter fun i : Fin K ↦
          ((2 : ℝ) ^ R) ^ (i.1 + 1) / d i ≤
            ((2 : ℝ) ^ R / d ⟨0, hK⟩) * (4 * Real.exp (-2) / (θ ^ 2 * Real.exp (-θ)))).sup
          fun i ↦ i.1 + 1 := by
  rw [pdsMaxActiveLayers, dite_eq_left_of_eq_true (eq_true hK)]

theorem pdsMaxActiveLayers_eq_one_of_two_le {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hθ : 2 ≤ θ)
    (d : Fin K → ℝ) : pdsMaxActiveLayers R θ d = 1 := by
  rw [pdsMaxActiveLayers_of_pos hK, ite_eq_left_iff.mpr fun h ↦ absurd hθ h]

/-- Single-layer sufficient threshold $-2 W_0(-e^{-1}\sqrt{d_2 / (2^R d_1)})$ for $K \ge 2$. -/
def pdsSingleLayerThreshold {K : ℕ} (hK2 : 1 < K) (R : ℝ) (d : Fin K → ℝ) : ℝ :=
  -2 * Real.lambertW
    (-Real.exp (-1) * Real.sqrt (d ⟨1, hK2⟩ / ((2 : ℝ) ^ R * d ⟨0, by omega⟩)))

theorem pdsSingleLayerThreshold_def {K : ℕ} (hK2 : 1 < K) (R : ℝ) (d : Fin K → ℝ) :
    pdsSingleLayerThreshold hK2 R d =
      -2 * Real.lambertW
        (-Real.exp (-1) * Real.sqrt (d ⟨1, hK2⟩ / ((2 : ℝ) ^ R * d ⟨0, by omega⟩))) := rfl

theorem pdsLambdaMin_pos {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 < θ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) : 0 < pdsLambdaMin θ d := by
  rw [pdsLambdaMin_of_pos hK]; exact mul_pos (mul_pos (hd.pos ⟨0, hK⟩) hθ) (Real.exp_pos _)

theorem pdsC_first_pdsLambdaMin {K : ℕ} (hK : 0 < K) (R θ : ℝ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) :
    pdsC R θ d ⟨0, hK⟩ (pdsLambdaMin θ d) = θ ^ 2 * Real.exp (-θ) := by
  have hd0 : d ⟨0, hK⟩ ≠ 0 := (hd.pos ⟨0, hK⟩).ne'
  rw [pdsC_def, pdsLambdaMin_of_pos hK]; simp only [pow_zero, mul_one]
  field_simp [hd0]

theorem pdsC_pdsLambdaMax {K : ℕ} {R θ : ℝ} (hθ : 0 < θ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (j : Fin K) :
    pdsC R θ d j (pdsLambdaMax R θ d j) = 4 * Real.exp (-2) := by
  have hdj : d j ≠ 0 := (hd.pos j).ne'
  have hpow : ((2 : ℝ) ^ R) ^ (j : ℕ) ≠ 0 := (pow_pos (Real.rpow_pos_of_pos two_pos R) _).ne'
  rw [pdsC_def, pdsLambdaMax_def]; field_simp [hθ.ne', hdj, hpow]

theorem pdsLambdaMin_le_iff {K : ℕ} (hK : 0 < K) (R : ℝ) {θ : ℝ} (hθ : 0 < θ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (lam : ℝ) :
    pdsLambdaMin θ d ≤ lam ↔ θ ^ 2 * Real.exp (-θ) ≤ pdsC R θ d ⟨0, hK⟩ lam := by
  rw [pdsLambdaMin_of_pos hK, pdsC_def]; simp only [pow_zero, mul_one]
  rw [le_div_iff₀ (hd.pos ⟨0, hK⟩)]
  have : d ⟨0, hK⟩ * θ * Real.exp (-θ) ≤ lam ↔
      (d ⟨0, hK⟩ * θ * Real.exp (-θ)) * θ ≤ lam * θ := (mul_le_mul_iff_left₀ hθ).symm
  rw [this]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem le_pdsLambdaMax_iff {K : ℕ} {R θ : ℝ} (hθ : 0 < θ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (j : Fin K) (lam : ℝ) :
    lam ≤ pdsLambdaMax R θ d j ↔ pdsC R θ d j lam ≤ 4 * Real.exp (-2) := by
  have hden : 0 < θ * ((2 : ℝ) ^ R) ^ (j : ℕ) :=
    mul_pos hθ (pow_pos (Real.rpow_pos_of_pos two_pos R) _)
  rw [pdsLambdaMax_def, pdsC_def, le_div_iff₀ hden, div_le_iff₀ (hd.pos j)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem pdsC_strictMono_index {K : ℕ} {R θ lam : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) (hlam : 0 < lam)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {i j : Fin K} (hij : i < j) :
    pdsC R θ d i lam < pdsC R θ d j lam := by
  have hpow : ((2 : ℝ) ^ R) ^ (i : ℕ) ≤ ((2 : ℝ) ^ R) ^ (j : ℕ) :=
    pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) hR) (Fin.le_def.mpr hij.le)
  have hnum : lam * θ * ((2 : ℝ) ^ R) ^ (i : ℕ) ≤ lam * θ * ((2 : ℝ) ^ R) ^ (j : ℕ) :=
    mul_le_mul_of_nonneg_left hpow (mul_pos hlam hθ).le
  have hnum_pos : 0 < lam * θ * ((2 : ℝ) ^ R) ^ (i : ℕ) :=
    mul_pos (mul_pos hlam hθ) (pow_pos (Real.rpow_pos_of_pos two_pos R) _)
  rw [pdsC_def, pdsC_def]
  exact lt_of_lt_of_le (div_lt_div_of_pos_left hnum_pos (hd.pos j) (hd.strictAnti hij))
    (div_le_div_of_nonneg_right hnum (hd.pos j).le)

theorem pdsC_strictMono_lam {K : ℕ} {R θ : ℝ} (hθ : 0 < θ) {d : Fin K → ℝ}
    (hd : IsImportanceVec d) (i : Fin K) : StrictMono (pdsC R θ d i) := fun _ _ hab ↦ by
  rw [pdsC_def, pdsC_def]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hab hθ)
      (pow_pos (Real.rpow_pos_of_pos two_pos R) _)) (hd.pos i)

theorem pdsLambdaMin_le_pdsLambdaMax_iff {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) (j : Fin K) :
    pdsLambdaMin θ d ≤ pdsLambdaMax R θ d j ↔
      ((2 : ℝ) ^ R) ^ (j.1 + 1) / d j ≤
        ((2 : ℝ) ^ R / d ⟨0, hK⟩) * (4 * Real.exp (-2) / (θ ^ 2 * Real.exp (-θ))) := by
  have h2R : 0 < (2 : ℝ) ^ R := Real.rpow_pos_of_pos two_pos R
  have hpow : 0 < ((2 : ℝ) ^ R) ^ (j : ℕ) := pow_pos h2R _
  have hψ : 0 < θ ^ 2 * Real.exp (-θ) := mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)
  rw [pdsLambdaMin_of_pos hK, pdsLambdaMax_def, le_div_iff₀ (mul_pos hθ hpow),
    pow_succ, div_mul_div_comm, div_le_div_iff₀ (hd.pos j) (mul_pos (hd.pos ⟨0, hK⟩) hψ)]
  have hiff : d ⟨0, hK⟩ * θ * Real.exp (-θ) * (θ * ((2 : ℝ) ^ R) ^ (j : ℕ)) ≤
      4 * Real.exp (-2) * d j ↔
      ((2 : ℝ) ^ R) ^ (j : ℕ) * (2 : ℝ) ^ R * (d ⟨0, hK⟩ * (θ ^ 2 * Real.exp (-θ))) ≤
        (2 : ℝ) ^ R * (4 * Real.exp (-2)) * d j := by
    have h1 : ((2 : ℝ) ^ R) ^ (j : ℕ) * (2 : ℝ) ^ R * (d ⟨0, hK⟩ * (θ ^ 2 * Real.exp (-θ))) =
        (2 : ℝ) ^ R * (d ⟨0, hK⟩ * θ * Real.exp (-θ) * (θ * ((2 : ℝ) ^ R) ^ (j : ℕ))) := by ring
    have h2 : (2 : ℝ) ^ R * (4 * Real.exp (-2)) * d j =
        (2 : ℝ) ^ R * (4 * Real.exp (-2) * d j) := by ring
    rw [h1, h2]; exact (mul_le_mul_iff_right₀ h2R).symm
  exact hiff

theorem le_pdsMaxActiveLayers_iff_of_lt_two {K : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    (hθ2 : θ < 2) {d : Fin K → ℝ} (hd : IsImportanceVec d) (j : Fin K) :
    j.1 + 1 ≤ pdsMaxActiveLayers R θ d ↔ pdsLambdaMin θ d ≤ pdsLambdaMax R θ d j := by
  have hK : 0 < K := Nat.zero_lt_of_lt j.isLt
  rw [pdsMaxActiveLayers_of_pos hK, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hθ2),
    pdsLambdaMin_le_pdsLambdaMax_iff hK hθ hd j]
  let p : Fin K → Prop := fun i ↦
    ((2 : ℝ) ^ R) ^ (i.1 + 1) / d i ≤
      ((2 : ℝ) ^ R / d ⟨0, hK⟩) * (4 * Real.exp (-2) / (θ ^ 2 * Real.exp (-θ)))
  change j.1 + 1 ≤ (Finset.univ.filter p).sup (fun i : Fin K ↦ i.1 + 1) ↔ p j
  refine ⟨fun hle ↦ ?_, fun hj ↦ Finset.le_sup (f := fun i : Fin K ↦ i.1 + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  by_contra hnot
  have hnot' : ((2 : ℝ) ^ R / d ⟨0, hK⟩) * (4 * Real.exp (-2) / (θ ^ 2 * Real.exp (-θ))) <
      ((2 : ℝ) ^ R) ^ (j.1 + 1) / d j := lt_of_not_ge hnot
  have hsup : (Finset.univ.filter p).sup (fun i : Fin K ↦ i.1 + 1) ≤ j.1 :=
    Finset.sup_le fun i hi ↦ by
      have hip : p i := (Finset.mem_filter.mp hi).2
      have hij : i.1 < j.1 := Fin.lt_def.mp <| by
        by_contra hge
        have hji : j ≤ i := not_lt.mp hge
        have hpow : ((2 : ℝ) ^ R) ^ (j.1 + 1) ≤ ((2 : ℝ) ^ R) ^ (i.1 + 1) :=
          pow_le_pow_right₀ (Real.one_le_rpow (by norm_num) hR) (Nat.succ_le_succ hji)
        have hmono : ((2 : ℝ) ^ R) ^ (j.1 + 1) / d j ≤ ((2 : ℝ) ^ R) ^ (i.1 + 1) / d i :=
          (div_le_div_of_nonneg_left (pow_nonneg (Real.rpow_nonneg zero_le_two R) _)
            (hd.pos i) (hd.strictAnti.antitone hji)).trans
            (div_le_div_of_nonneg_right hpow (hd.pos i).le)
        linarith
      omega
  omega

/-- Range $1 \le \ell_{\mathrm{PDS}} \le K$ for $K > 0$, $R \ge 0$, and $\theta > 0$. -/
theorem pdsMaxActiveLayers_pos {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    1 ≤ pdsMaxActiveLayers R θ d ∧ pdsMaxActiveLayers R θ d ≤ K := by
  rcases le_or_gt 2 θ with hθ2 | hθ2
  · rw [pdsMaxActiveLayers_eq_one_of_two_le hK hθ2]; omega
  · have h0 : (⟨0, hK⟩ : Fin K).1 + 1 ≤ pdsMaxActiveLayers R θ d := by
      rw [le_pdsMaxActiveLayers_iff_of_lt_two hR hθ hθ2 hd, pdsLambdaMin_of_pos hK,
        pdsLambdaMax_def, pow_zero, mul_one, le_div_iff₀ hθ]
      have hψ := psi_le_four_mul_exp_neg_two hθ.le
      rw [psi_def] at hψ
      nlinarith [hd.pos ⟨0, hK⟩]
    refine ⟨h0, ?_⟩
    rw [pdsMaxActiveLayers_of_pos hK, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hθ2)]
    exact Finset.sup_le fun i _ ↦ i.isLt

theorem pdsC_mem_Icc {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) {i ℓ : Fin K} (hi : i ≤ ℓ)
    {lam : ℝ} (hlam : lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ)) :
    pdsC R θ d i lam ∈ Icc (θ ^ 2 * Real.exp (-θ)) (4 * Real.exp (-2)) := by
  have hpos : 0 < lam := lt_of_lt_of_le (pdsLambdaMin_pos hK hθ hd) hlam.1
  have hlow := (pdsLambdaMin_le_iff hK R hθ hd lam).mp hlam.1
  have hupp := (le_pdsLambdaMax_iff hθ hd ℓ lam).mp hlam.2
  have h0i : pdsC R θ d ⟨0, hK⟩ lam ≤ pdsC R θ d i lam := by
    rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.zero_le i.1) : (⟨0, hK⟩ : Fin K) ≤ i) with rfl | hlt
    · exact le_rfl
    · exact (pdsC_strictMono_index hR hθ hpos hd hlt).le
  have hiℓ : pdsC R θ d i lam ≤ pdsC R θ d ℓ lam := by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact le_rfl
    · exact (pdsC_strictMono_index hR hθ hpos hd hlt).le
  exact ⟨hlow.trans h0i, hiℓ.trans hupp⟩

theorem psiLowerRoot_psi_of_le_two {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) :
    psiLowerRoot (θ ^ 2 * Real.exp (-θ)) = θ := by
  rw [psiLowerRoot_def]
  have hsq : θ ^ 2 * Real.exp (-θ) = (θ * Real.exp (-θ / 2)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  rw [hsq, Real.sqrt_sq (mul_nonneg hθ0 (Real.exp_pos _).le),
    show -(θ * Real.exp (-θ / 2)) / 2 = (-θ / 2) * Real.exp (-θ / 2) by ring,
    Real.lambertW_mul_exp_self (by linarith)]
  ring

theorem pdsSingleLayerThreshold_eq_psiLowerRoot {K : ℕ} (hK2 : 1 < K) (R : ℝ) (d : Fin K → ℝ) :
    pdsSingleLayerThreshold hK2 R d =
      psiLowerRoot (4 * Real.exp (-2) * (d ⟨1, hK2⟩ / ((2 : ℝ) ^ R * d ⟨0, by omega⟩))) := by
  have h4 : 4 * Real.exp (-2) = (2 * Real.exp (-1)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  rw [pdsSingleLayerThreshold_def, psiLowerRoot_def, h4,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  congr 2; ring

theorem pdsSingleLayerThreshold_lt_two {K : ℕ} (hK2 : 1 < K) {R : ℝ} (hR : 0 ≤ R)
    {d : Fin K → ℝ} (hd : IsImportanceVec d) : pdsSingleLayerThreshold hK2 R d < 2 := by
  rw [pdsSingleLayerThreshold_eq_psiLowerRoot hK2 R d]
  apply psiLowerRoot_lt_two
  have hlt : d ⟨1, hK2⟩ < (2 : ℝ) ^ R * d ⟨0, by omega⟩ := by
    have hdlt : d ⟨1, hK2⟩ < d ⟨0, by omega⟩ := hd.strictAnti (Fin.mk_lt_mk.mpr zero_lt_one)
    have h2R : 1 ≤ (2 : ℝ) ^ R := Real.one_le_rpow (by norm_num) hR
    nlinarith [hd.pos ⟨0, by omega⟩]
  have hr1 : d ⟨1, hK2⟩ / ((2 : ℝ) ^ R * d ⟨0, by omega⟩) < 1 :=
    (div_lt_one (mul_pos (Real.rpow_pos_of_pos two_pos R) (hd.pos ⟨0, by omega⟩))).mpr hlt
  nlinarith [Real.exp_pos (-2)]

/-- Active-coordinate KKT identity $\psi(\theta / x_i) = c_i(\lambda)$ when $x_i > 0$. -/
theorem psi_eq_pdsC_of_kkt {K : ℕ} {R θ : ℝ} (hθ : 0 < θ) {d x : Fin K → ℝ}
    (hd : IsImportanceVec d) {lam : ℝ} {μ : Fin K → ℝ}
    (hkkt : (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 x) (fun _ ↦ -lam) μ)
    {i : Fin K} (hxi : 0 < x i) : psi (θ / x i) = pdsC R θ d i lam := by
  obtain ⟨_, _, hcs, hstat⟩ := (pdsNLP_isKKTPoint_iff hθ R d x lam μ).mp hkkt
  have hμ0 : μ i = 0 := (mul_eq_zero.mp (hcs i)).resolve_right hxi.ne'
  have hs := hstat i
  rw [hμ0, sub_zero, pdsLayerGainDeriv_eq_psi_div hθ.ne' hxi] at hs
  rw [pdsC_def]; field_simp [hθ.ne', (hd.pos i).ne'] at hs ⊢; linarith

/-- Any feasible vector in $\mathcal{S}_K$ whose positive coordinates form a prefix of length $1$
equals $e_1 = (1, 0, \dots, 0)$. -/
theorem eq_single_zero_of_pdsActiveCount_eq_one {K : ℕ} (hK : 0 < K) {R : ℝ}
    {x : Fin K → ℝ} (hx : x ∈ pdsTransformedSimplex R K)
    (hpos_iff : ∀ i : Fin K, 0 < x i ↔ (i : ℕ) < pdsActiveCount x)
    (hcnt : pdsActiveCount x = 1) : x = Pi.single ⟨0, hK⟩ 1 := by
  obtain ⟨hsum, hnn⟩ := mem_pdsTransformedSimplex_iff.mp hx
  have hzero : ∀ j : Fin K, j ≠ ⟨0, hK⟩ → x j = 0 := fun j hj ↦ by
    refine le_antisymm (not_lt.mp ?_) (hnn j)
    rw [hpos_iff j, hcnt]; intro hlt; exact hj (Fin.ext (by simp; omega))
  have h1 : x ⟨0, hK⟩ = 1 := by
    rw [← hsum]; symm
    calc ∑ i : Fin K, ((2 : ℝ) ^ R) ^ (i : ℕ) * x i
        = ((2 : ℝ) ^ R) ^ ((⟨0, hK⟩ : Fin K) : ℕ) * x ⟨0, hK⟩ :=
          Finset.sum_eq_single (⟨0, hK⟩ : Fin K) (fun j _ hj ↦ by rw [hzero j hj, mul_zero])
            (fun h ↦ absurd (Finset.mem_univ _) h)
      _ = x ⟨0, hK⟩ := by simp
  ext j; by_cases hj : j = ⟨0, hK⟩
  · subst hj; simp [h1]
  · simp [Pi.single_eq_of_ne hj, hzero j hj]

/-- For $\theta \ge 2$, every optimal transformed PDS vector has one active layer and equals
$(1, 0, \dots, 0)$. -/
theorem IsOptPDSTransformed.eq_single_of_two_le {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    (hθ2 : 2 ≤ θ) {d x : Fin K → ℝ} (hd : IsImportanceVec d)
    (hopt : IsOptPDSTransformed R θ d x) :
    pdsActiveCount x = 1 ∧ pdsMaxActiveLayers R θ d = 1 ∧ x = Pi.single ⟨0, hK⟩ 1 := by
  have hθ : 0 < θ := by linarith
  obtain ⟨⟨lam, μ⟩, hkkt, _⟩ := hopt.existsUnique_isKKTPoint hθ
  have hlam := pdsKKT_lam_pos hθ hd hkkt
  have hpos_iff := hopt.pos_iff_lt_pdsActiveCount hR hθ hd
  have hcnt_pos : 1 ≤ pdsActiveCount x := by
    have := (hpos_iff ⟨0, hK⟩).mp (hopt.pos_zero hK hR hθ hd); omega
  have hcnt1 : pdsActiveCount x = 1 := by
    by_contra hne
    have hgt1 : 1 < pdsActiveCount x := by omega
    have hK2 : 1 < K := lt_of_lt_of_le hgt1 (pdsActiveCount_le K x)
    let i₀ : Fin K := ⟨0, hK⟩
    let i₁ : Fin K := ⟨1, hK2⟩
    have hx0 : 0 < x i₀ := (hpos_iff i₀).mpr (by simp [i₀]; omega)
    have hx1 : 0 < x i₁ := (hpos_iff i₁).mpr hgt1
    have hi0_act : i₀ ∈ {i : Fin K | (i : ℕ) < pdsActiveCount x} := by
      change (0 : ℕ) < pdsActiveCount x; omega
    have hi1_act : i₁ ∈ {i : Fin K | (i : ℕ) < pdsActiveCount x} := hgt1
    have hx1_lt : x i₁ < x i₀ :=
      hopt.strictAntiOn_active hR hθ hd hi0_act hi1_act (Fin.mk_lt_mk.mpr zero_lt_one)
    have hx0_le1 : x i₀ ≤ 1 := le_one_of_mem_pdsTransformedSimplex hR.le hopt.1 i₀
    have hy0_ge2 : 2 ≤ θ / x i₀ := by
      rw [le_div_iff₀ hx0]; nlinarith
    have hy_lt : θ / x i₀ < θ / x i₁ := div_lt_div_of_pos_left hθ hx1 hx1_lt
    have hψ_lt := strictAntiOn_psi_Ici hy0_ge2 (hy0_ge2.trans hy_lt.le) hy_lt
    rw [psi_eq_pdsC_of_kkt hθ hd hkkt hx0, psi_eq_pdsC_of_kkt hθ hd hkkt hx1] at hψ_lt
    linarith [pdsC_strictMono_index hR.le hθ hlam hd (Fin.mk_lt_mk.mpr zero_lt_one : i₀ < i₁)]
  exact ⟨hcnt1, pdsMaxActiveLayers_eq_one_of_two_le hK hθ2 d,
    eq_single_zero_of_pdsActiveCount_eq_one hK hopt.1 hpos_iff hcnt1⟩

/-- Global optimality of $(1, 0, \dots, 0)$ whenever $\theta \ge 2$. -/
theorem isOptPDSTransformed_single_of_two_le {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    (hθ2 : 2 ≤ θ) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    IsOptPDSTransformed R θ d (Pi.single ⟨0, hK⟩ 1) := by
  obtain ⟨x, hx⟩ := exists_isOptPDSTransformed hK hR.le (by linarith) d
  obtain ⟨_, _, heq⟩ := hx.eq_single_of_two_le hK hR hθ2 hd
  exact heq ▸ hx

/-- For $0 < \theta < 2$, at any optimal $\vec{x}$ with active cutoff $\ell$,
$\theta^2 e^{-\theta} \le c_1(\lambda) < \dots < c_\ell(\lambda) \le 4 e^{-2}$ and
$\lambda \in [\lambda_{\min}, \lambda_{\max}(\ell)]$. -/
theorem IsOptPDSTransformed.pdsC_bounds_and_lam_mem_Icc {K : ℕ} (hK : 0 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ2 : θ < 2) {d x : Fin K → ℝ} (hd : IsImportanceVec d)
    (hopt : IsOptPDSTransformed R θ d x) {lam : ℝ} {μ : Fin K → ℝ}
    (hkkt : (pdsNLP R θ d).IsKKTPoint (WithLp.toLp 2 x) (fun _ ↦ -lam) μ) :
    let ℓ := pdsActiveCutoff hK x
    θ ^ 2 * Real.exp (-θ) ≤ pdsC R θ d ⟨0, hK⟩ lam ∧
      (∀ i j : Fin K, i < j → j ≤ ℓ → pdsC R θ d i lam < pdsC R θ d j lam) ∧
      pdsC R θ d ℓ lam ≤ 4 * Real.exp (-2) ∧
      lam ∈ Icc (pdsLambdaMin θ d) (pdsLambdaMax R θ d ℓ) := by
  intro ℓ
  have hlam := pdsKKT_lam_pos hθ hd hkkt
  have hpos_iff := hopt.pos_iff_lt_pdsActiveCount hR hθ hd
  have hx0 : 0 < x ⟨0, hK⟩ := hopt.pos_zero hK hR hθ hd
  have hcnt_pos : 1 ≤ pdsActiveCount x := by have := (hpos_iff ⟨0, hK⟩).mp hx0; omega
  have hℓ_act : (ℓ : ℕ) < pdsActiveCount x := by rw [pdsActiveCutoff_val]; omega
  have hxℓ : 0 < x ℓ := (hpos_iff ℓ).mpr hℓ_act
  have hCℓ_le : pdsC R θ d ℓ lam ≤ 4 * Real.exp (-2) := by
    rw [← psi_eq_pdsC_of_kkt hθ hd hkkt hxℓ]
    exact psi_le_four_mul_exp_neg_two (div_pos hθ hxℓ).le
  have hC0_ge : θ ^ 2 * Real.exp (-θ) ≤ pdsC R θ d ⟨0, hK⟩ lam := by
    by_contra hlt; push Not at hlt
    have hψ0 : psi (θ / x ⟨0, hK⟩) < psi θ := by
      rw [psi_eq_pdsC_of_kkt hθ hd hkkt hx0, psi_def]; exact hlt
    have hx0_le1 : x ⟨0, hK⟩ ≤ 1 := le_one_of_mem_pdsTransformedSimplex hR.le hopt.1 ⟨0, hK⟩
    have hθ_le_y0 : θ ≤ θ / x ⟨0, hK⟩ := by rw [le_div_iff₀ hx0]; nlinarith
    have hy0_gt2 : 2 < θ / x ⟨0, hK⟩ := by
      by_contra hle; push Not at hle
      have := strictMonoOn_psi_Icc.monotoneOn ⟨hθ.le, hθ2.le⟩ ⟨hθ.le.trans hθ_le_y0, hle⟩ hθ_le_y0
      linarith
    rcases eq_or_lt_of_le (Fin.le_def.mpr (Nat.zero_le ℓ.1) : (⟨0, hK⟩ : Fin K) ≤ ℓ) with heq | h0ℓ
    · have hcnt1 : pdsActiveCount x = 1 := by
        have h0 : ℓ.1 = 0 := by simpa using congrArg Fin.val heq.symm
        rw [pdsActiveCutoff_val] at h0; omega
      have hx_eq := eq_single_zero_of_pdsActiveCount_eq_one hK hopt.1 hpos_iff hcnt1
      have hx01 : x ⟨0, hK⟩ = 1 := by rw [hx_eq]; simp
      rw [hx01, div_one] at hy0_gt2; linarith
    · have hxℓ_lt : x ℓ < x ⟨0, hK⟩ :=
        hopt.strictAntiOn_active hR hθ hd ((hpos_iff ⟨0, hK⟩).mp hx0) hℓ_act h0ℓ
      have hy_lt : θ / x ⟨0, hK⟩ < θ / x ℓ := div_lt_div_of_pos_left hθ hxℓ hxℓ_lt
      have hψ_lt := strictAntiOn_psi_Ici hy0_gt2.le (hy0_gt2.trans hy_lt).le hy_lt
      rw [psi_eq_pdsC_of_kkt hθ hd hkkt hx0, psi_eq_pdsC_of_kkt hθ hd hkkt hxℓ] at hψ_lt
      linarith [pdsC_strictMono_index hR.le hθ hlam hd h0ℓ]
  exact ⟨hC0_ge, fun i j hij _ ↦ pdsC_strictMono_index hR.le hθ hlam hd hij, hCℓ_le,
    ⟨(pdsLambdaMin_le_iff hK R hθ hd lam).mpr hC0_ge,
      (le_pdsLambdaMax_iff hθ hd ℓ lam).mpr hCℓ_le⟩⟩

/-- Active-layer prefix structure and upper bound $\ell \le \ell_{\mathrm{PDS}}$ for every
maximizer of the transformed PDS problem. -/
theorem IsOptPDSTransformed.active_layer_bound {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) {d x : Fin K → ℝ} (hd : IsImportanceVec d) (hopt : IsOptPDSTransformed R θ d x) :
    (∀ i : Fin K, 0 < x i ↔ (i : ℕ) < pdsActiveCount x) ∧
      (∀ i : Fin K, pdsActiveCount x ≤ (i : ℕ) → x i = 0) ∧
      pdsActiveCount x ≤ pdsMaxActiveLayers R θ d := by
  have hpos_iff := hopt.pos_iff_lt_pdsActiveCount hR hθ hd
  have hzero : ∀ i : Fin K, pdsActiveCount x ≤ (i : ℕ) → x i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp (mt (hpos_iff i).mp (not_lt.mpr hi))) (hopt.1.2 i)
  refine ⟨hpos_iff, hzero, ?_⟩
  rcases le_or_gt 2 θ with hθ2 | hθ2
  · obtain ⟨hcnt1, hmax1, _⟩ := hopt.eq_single_of_two_le hK hR hθ2 hd
    rw [hcnt1, hmax1]
  · obtain ⟨⟨lam, μ⟩, hkkt, _⟩ := hopt.existsUnique_isKKTPoint hθ
    obtain ⟨_, _, _, hlam⟩ := hopt.pdsC_bounds_and_lam_mem_Icc hK hR hθ hθ2 hd hkkt
    have hcnt_pos : 1 ≤ pdsActiveCount x := by
      have := (hpos_iff ⟨0, hK⟩).mp (hopt.pos_zero hK hR hθ hd); omega
    have hle := (le_pdsMaxActiveLayers_iff_of_lt_two hR.le hθ hθ2 hd (pdsActiveCutoff hK x)).mpr
      (hlam.1.trans hlam.2)
    rw [pdsActiveCutoff_val] at hle; omega

/-- Whenever $\theta$ exceeds `pdsSingleLayerThreshold`, the upper bound $\ell_{\mathrm{PDS}}$
collapses to $1$. -/
theorem pdsMaxActiveLayers_eq_one_of_singleLayerThreshold_lt {K : ℕ} (hK2 : 1 < K) {R θ : ℝ}
    (hR : 0 ≤ R) (hθ : 0 < θ) {d : Fin K → ℝ} (hd : IsImportanceVec d)
    (hgt : pdsSingleLayerThreshold hK2 R d < θ) : pdsMaxActiveLayers R θ d = 1 := by
  have hK : 0 < K := by omega
  rcases le_or_gt 2 θ with hθ2 | hθ2
  · exact pdsMaxActiveLayers_eq_one_of_two_le hK hθ2 d
  · refine le_antisymm ?_ (pdsMaxActiveLayers_pos hK hR hθ hd).1
    by_contra hgt1; push Not at hgt1
    have h2le : (⟨1, hK2⟩ : Fin K).1 + 1 ≤ pdsMaxActiveLayers R θ d := by simp; omega
    have hlam := (le_pdsMaxActiveLayers_iff_of_lt_two hR hθ hθ2 hd ⟨1, hK2⟩).mp h2le
    set c := 4 * Real.exp (-2) * (d ⟨1, hK2⟩ / ((2 : ℝ) ^ R * d ⟨0, hK⟩))
    have hc0 : 0 < c := by
      have h2R := Real.rpow_pos_of_pos two_pos R
      have hd1 := hd.pos ⟨1, hK2⟩; have hd0 := hd.pos ⟨0, hK⟩
      positivity
    have hc_lt : c < 4 * Real.exp (-2) := by
      have hlt : d ⟨1, hK2⟩ < (2 : ℝ) ^ R * d ⟨0, hK⟩ := by
        have hdlt : d ⟨1, hK2⟩ < d ⟨0, hK⟩ := hd.strictAnti (Fin.mk_lt_mk.mpr zero_lt_one)
        have h2R : 1 ≤ (2 : ℝ) ^ R := Real.one_le_rpow (by norm_num) hR
        nlinarith [hd.pos ⟨0, hK⟩]
      have hr1 : d ⟨1, hK2⟩ / ((2 : ℝ) ^ R * d ⟨0, hK⟩) < 1 :=
        (div_lt_one (mul_pos (Real.rpow_pos_of_pos two_pos R) (hd.pos ⟨0, hK⟩))).mpr hlt
      nlinarith [Real.exp_pos (-2)]
    rw [pdsSingleLayerThreshold_eq_psiLowerRoot hK2 R d] at hgt
    have hψ_lt : c < θ ^ 2 * Real.exp (-θ) := by
      have h1 := strictMonoOn_psi_Icc ⟨(psiLowerRoot_pos hc0 hc_lt.le).le,
        psiLowerRoot_le_two hc_lt.le⟩ ⟨hθ.le, hθ2.le⟩ hgt
      rwa [psi_psiLowerRoot hc0.le hc_lt.le, psi_def] at h1
    rw [pdsLambdaMin_of_pos hK, pdsLambdaMax_def, pow_one,
      le_div_iff₀ (mul_pos hθ (Real.rpow_pos_of_pos two_pos R))] at hlam
    have hmul := mul_lt_mul_of_pos_right hψ_lt
      (mul_pos (Real.rpow_pos_of_pos two_pos R) (hd.pos ⟨0, hK⟩))
    have hc_simp : c * ((2 : ℝ) ^ R * d ⟨0, hK⟩) = 4 * Real.exp (-2) * d ⟨1, hK2⟩ := by
      dsimp [c]; field_simp [(Real.rpow_pos_of_pos two_pos R).ne', (hd.pos ⟨0, hK⟩).ne']
    linarith

/-- Single-layer optimality criterion: if $\theta > -2 W_0(-e^{-1}\sqrt{d_2/(2^R d_1)})$, then
every maximizer of the transformed PDS problem has $\ell = 1$ and equals $(1, 0, \dots, 0)$. -/
theorem IsOptPDSTransformed.eq_single_of_singleLayerThreshold_lt {K : ℕ} (hK2 : 1 < K) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) {d x : Fin K → ℝ} (hd : IsImportanceVec d)
    (hopt : IsOptPDSTransformed R θ d x)
    (hgt : -2 * Real.lambertW
      (-Real.exp (-1) * Real.sqrt (d ⟨1, hK2⟩ / ((2 : ℝ) ^ R * d ⟨0, by omega⟩))) < θ) :
    pdsActiveCount x = 1 ∧ x = Pi.single ⟨0, by omega⟩ 1 := by
  have hK : 0 < K := by omega
  obtain ⟨hpos_iff, _, hle⟩ := hopt.active_layer_bound hK hR hθ hd
  have hmax1 := pdsMaxActiveLayers_eq_one_of_singleLayerThreshold_lt hK2 hR.le hθ hd hgt
  have hcnt_pos : 1 ≤ pdsActiveCount x := by
    have := (hpos_iff ⟨0, hK⟩).mp (hopt.pos_zero hK hR hθ hd); omega
  have hcnt1 : pdsActiveCount x = 1 := by omega
  exact ⟨hcnt1, eq_single_zero_of_pdsActiveCount_eq_one hK hopt.1 hpos_iff hcnt1⟩

/-- Logarithmic upper bound on the number of active layers $\ell$ of any maximizer of the
transformed PDS problem. -/
theorem IsOptPDSTransformed.pdsActiveCount_le_logb {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R)
    (hθ : 0 < θ) {d x : Fin K → ℝ} (hd : IsImportanceVec d) (hopt : IsOptPDSTransformed R θ d x) :
    (pdsActiveCount x : ℝ) ≤
      if 2 ≤ θ then 1
      else 1 + (1 / R) * Real.logb 2 (4 * Real.exp (-2) / (θ ^ 2 * Real.exp (-θ))) := by
  split_ifs with hθ2
  · obtain ⟨hcnt1, _, _⟩ := hopt.eq_single_of_two_le hK hR hθ2 hd
    simp [hcnt1]
  · push Not at hθ2
    obtain ⟨⟨lam, μ⟩, hkkt, _⟩ := hopt.existsUnique_isKKTPoint hθ
    obtain ⟨_, _, _, hlam⟩ := hopt.pdsC_bounds_and_lam_mem_Icc hK hR hθ hθ2 hd hkkt
    set ℓ := pdsActiveCutoff hK x
    have hpos_iff := hopt.pos_iff_lt_pdsActiveCount hR hθ hd
    have hcnt_pos : 1 ≤ pdsActiveCount x := by
      have := (hpos_iff ⟨0, hK⟩).mp (hopt.pos_zero hK hR hθ hd); omega
    have hcnt_eq : (pdsActiveCount x : ℝ) = (ℓ.1 : ℝ) + 1 := by
      have : pdsActiveCount x = ℓ.1 + 1 := by rw [pdsActiveCutoff_val]; omega
      exact_mod_cast this
    have hmin_max : pdsLambdaMin θ d ≤ pdsLambdaMax R θ d ℓ := hlam.1.trans hlam.2
    rw [pdsLambdaMin_of_pos hK, pdsLambdaMax_def,
      le_div_iff₀ (mul_pos hθ (pow_pos (Real.rpow_pos_of_pos two_pos R) _))] at hmin_max
    have hd_le : d ℓ ≤ d ⟨0, hK⟩ := hd.strictAnti.antitone (Fin.le_def.mpr (Nat.zero_le ℓ.1))
    have hψ_pos : 0 < θ ^ 2 * Real.exp (-θ) := mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)
    have hpow_le : (2 : ℝ) ^ (R * (ℓ.1 : ℝ)) ≤ 4 * Real.exp (-2) / (θ ^ 2 * Real.exp (-θ)) := by
      rw [Real.rpow_mul zero_le_two, Real.rpow_natCast, le_div_iff₀ hψ_pos]
      have h1 : d ⟨0, hK⟩ * (((2 : ℝ) ^ R) ^ (ℓ : ℕ) * (θ ^ 2 * Real.exp (-θ))) ≤
          d ⟨0, hK⟩ * (4 * Real.exp (-2)) := by
        nlinarith [Real.exp_pos (-2)]
      exact (mul_le_mul_iff_right₀ (hd.pos ⟨0, hK⟩)).mp h1
    have hlog : R * (ℓ.1 : ℝ) ≤ Real.logb 2 (4 * Real.exp (-2) / (θ ^ 2 * Real.exp (-θ))) :=
      (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
        (div_pos (by positivity) hψ_pos)).mpr hpow_le
    have hdiv : (ℓ.1 : ℝ) ≤
        (1 / R) * Real.logb 2 (4 * Real.exp (-2) / (θ ^ 2 * Real.exp (-θ))) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hR]; linarith
    linarith

/-- For $0 < \theta < 2$, every maximizer of the transformed PDS problem satisfies
$x_1^\star > \theta / 2$. -/
theorem IsOptPDSTransformed.half_lt_first {K : ℕ} (hK : 0 < K) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hθ2 : θ < 2) {d x : Fin K → ℝ} (hd : IsImportanceVec d) (hopt : IsOptPDSTransformed R θ d x) :
    θ / 2 < x ⟨0, hK⟩ := by
  have hpos_iff := hopt.pos_iff_lt_pdsActiveCount hR hθ hd
  have hx0 : 0 < x ⟨0, hK⟩ := hopt.pos_zero hK hR hθ hd
  have hcnt_pos : 1 ≤ pdsActiveCount x := by have := (hpos_iff ⟨0, hK⟩).mp hx0; omega
  rcases eq_or_lt_of_le hcnt_pos with hcnt1 | hgt1
  · have hx_eq := eq_single_zero_of_pdsActiveCount_eq_one hK hopt.1 hpos_iff hcnt1.symm
    have hx01 : x ⟨0, hK⟩ = 1 := by rw [hx_eq]; simp
    linarith
  · obtain ⟨⟨lam, μ⟩, hkkt, _⟩ := hopt.existsUnique_isKKTPoint hθ
    obtain ⟨_, hstrictC, _, _⟩ := hopt.pdsC_bounds_and_lam_mem_Icc hK hR hθ hθ2 hd hkkt
    set ℓ := pdsActiveCutoff hK x
    have h0ℓ : (⟨0, hK⟩ : Fin K) < ℓ :=
      Fin.lt_def.mpr (by simp [ℓ, pdsActiveCutoff_val]; omega)
    have hℓ_act : (ℓ : ℕ) < pdsActiveCount x := by rw [pdsActiveCutoff_val]; omega
    have hxℓ : 0 < x ℓ := (hpos_iff ℓ).mpr hℓ_act
    have hxℓ_lt : x ℓ < x ⟨0, hK⟩ :=
      hopt.strictAntiOn_active hR hθ hd ((hpos_iff ⟨0, hK⟩).mp hx0) hℓ_act h0ℓ
    have hy_lt : θ / x ⟨0, hK⟩ < θ / x ℓ := div_lt_div_of_pos_left hθ hxℓ hxℓ_lt
    have hy0_lt2 : θ / x ⟨0, hK⟩ < 2 := by
      by_contra hge; push Not at hge
      have hψ := strictAntiOn_psi_Ici hge (hge.trans hy_lt.le) hy_lt
      rw [psi_eq_pdsC_of_kkt hθ hd hkkt hx0, psi_eq_pdsC_of_kkt hθ hd hkkt hxℓ] at hψ
      linarith [hstrictC ⟨0, hK⟩ ℓ h0ℓ le_rfl]
    rw [div_lt_iff₀ hx0] at hy0_lt2; linarith

end MultiplierAndActiveLayerTheory

end Papers.arxiv_2602_24225
