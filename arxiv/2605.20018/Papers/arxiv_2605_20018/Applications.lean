module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20018.AnalyticSelfMaps
public import Papers.arxiv_2605_20018.MainTheorems
public import Papers.arxiv_2605_20018.PositiveHarmonicCore
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

import PaperLib.Analysis.PDE.HarmonicGradientBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Section 5 Applications, Remarks, Examples, and Non-Vacuity Witnesses

This module completes the applications and remarks of Llorente and Nicolau (*The Law of the
Iterated Logarithm for smooth functions*, `arXiv:2605.20018`, Sections 1 and 5, `main.tex`,
lines 203, 312–345, and 804–880) under standard Lean axioms:

* **Corollary 1.3** (`corollary_positive_harmonic`, `\label{positiveharmonic}`): Law of the
  Iterated Logarithm for `log v(x, y) + A²(v)(x, y)` for positive harmonic functions `v` in the
  upper half-space `ℝ^{d+1}_+`.
* **Corollary 1.4** (`corollary_analytic_self_maps_angle`, `corollary_analytic_self_maps`,
  `\label{analyticselfmappings}`): Law of the Iterated Logarithm for
  `d_h(f(r ξ), 0) - A²(f)(ξ, r)` for analytic self-maps `f : 𝔻 → 𝔻`, both in real angle
  coordinates and with respect to canonical uniform arc-length probability measure on `∂𝔻`.
* **Section 1 Bloch example** (`example_log_inv_y_bloch_no_self_improvement`, `main.tex`,
  line 203): the non-harmonic Bloch function `u(x, y) = log(1 / y)` with `Δ u(x, y) = y⁻²`,
  exhibiting maximal Bloch growth and failing LIL self-improvement at every `x ∈ ℝ^d`.
* **Remark 5.1** (`tendsto_remark_blaschke_literal_interval_id`,
  `not_remark_blaschke_literal_interval_id`, `squareFuncSelfMap_ge_const_mul_log_of_dyadic_lower`,
  `\label{blaschke}`): disproof of the literal near-origin interval `[(1 - r) / 2, 1 - r]` for
  `f = id` and proof of the converse logarithmic lower bound from the corrected boundary-shell
  condition on `[1 - s, 1 - s / 2]`.
* **Non-vacuity witnesses** (`exists_posHarmonic_nonconstant_witness`,
  `exists_analyticSelfMap_nonconstant_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_20018

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped InnerProductSpace Laplacian Interval

/-! ### 1. Shared Asymptotic Helpers -/

private lemma squareFunctionPsi_const_eq {B y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    squareFunctionPsi (fun _ ↦ B) y = B ^ 2 * Real.log (1 / y) := by
  rw [squareFunctionPsi_def,
    show (fun t : ℝ ↦ B ^ 2 / t) = fun t ↦ B ^ 2 * t⁻¹ from funext fun t ↦ div_eq_mul_inv _ _,
    intervalIntegral.integral_const_mul, integral_inv_of_pos hy.1 zero_lt_one]

private lemma tendsto_log_log_const_mul_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℝ ↦ Real.log (Real.log (c * X)) / Real.log (Real.log X)) atTop (𝓝 1) := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hll : Tendsto (fun X : ℝ ↦ Real.log (Real.log X)) atTop atTop := hlog.comp hlog
  have h1p : Tendsto (fun X : ℝ ↦ Real.log (1 + Real.log c / Real.log X)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog) :
        Tendsto (fun X : ℝ ↦ 1 + Real.log c / Real.log X) atTop (𝓝 1))
    simpa only [Function.comp_def, Real.log_one] using h
  refine (by simpa using tendsto_const_nhds.add (h1p.div_atTop hll) :
      Tendsto (fun X : ℝ ↦ 1 + Real.log (1 + Real.log c / Real.log X) /
        Real.log (Real.log X)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (Real.exp (|Real.log c| + 2))),
    hll.eventually_gt_atTop 0] with X hX hll_pos
  have hX0 : 0 < X := zero_lt_one.trans ((le_max_left _ _).trans_lt hX)
  have hlogX_big : |Real.log c| + 2 < Real.log X := by
    rw [← Real.log_exp (|Real.log c| + 2)]
    exact Real.log_lt_log (Real.exp_pos _) ((le_max_right _ _).trans_lt hX)
  have hlogX_pos : 0 < Real.log X := by linarith [abs_nonneg (Real.log c)]
  have h1p_pos : 0 < 1 + Real.log c / Real.log X := by
    have hle : -(Real.log c / Real.log X) < 1 := by
      rw [← neg_div, div_lt_one hlogX_pos]
      linarith [neg_le_abs (Real.log c), le_abs_self (Real.log c)]
    linarith
  have hrew : Real.log (c * X) = Real.log X * (1 + Real.log c / Real.log X) := by
    rw [Real.log_mul hc.ne' hX0.ne']; field_simp [hlogX_pos.ne']; ring
  rw [hrew, Real.log_mul hlogX_pos.ne' h1p_pos.ne', add_div, div_self hll_pos.ne']

private lemma tendsto_sqrt_psi_const_div_log {B : ℝ} (hB : 0 < B) :
    Tendsto (fun y : ℝ ↦
      Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
        Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y))) /
      Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))))
      (𝓝[>] (0 : ℝ)) (𝓝 B) := by
  have hlog := tendsto_log_one_div_atTop
  have hlll : Tendsto (fun y : ℝ ↦ Real.log (Real.log (Real.log (1 / y)))) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hlog)
  have hll_B : Tendsto (fun y : ℝ ↦ Real.log (Real.log (B ^ 2 * Real.log (1 / y))))
      (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (hlog.const_mul_atTop (sq_pos_of_pos hB)))
  have hratio : Tendsto (fun y : ℝ ↦
      B * Real.sqrt (Real.log (Real.log (B ^ 2 * Real.log (1 / y))) /
        Real.log (Real.log (Real.log (1 / y))))) (𝓝[>] 0) (𝓝 B) := by
    simpa [Function.comp_def, Real.sqrt_one, mul_one] using
      ((Real.continuous_sqrt.tendsto 1).comp
        ((tendsto_log_log_const_mul_div_atTop (sq_pos_of_pos hB)).comp hlog)).const_mul B
  refine hratio.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hlog.eventually_gt_atTop 0,
    hlll.eventually_gt_atTop 0, hll_B.eventually_gt_atTop 0] with y hy h1 h2 h3
  rw [squareFunctionPsi_const_eq hy,
    show B ^ 2 * Real.log (1 / y) * Real.log (Real.log (B ^ 2 * Real.log (1 / y))) =
      B ^ 2 * (Real.log (1 / y) * Real.log (Real.log (B ^ 2 * Real.log (1 / y)))) by ring,
    Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le, mul_div_assoc,
    ← Real.sqrt_div (mul_nonneg h1.le h3.le), mul_div_mul_left _ _ h1.ne']

private lemma tendsto_sqrt_log_denom_atTop :
    Tendsto (fun y : ℝ ↦
      Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))))
      (𝓝[>] (0 : ℝ)) atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_log_one_div_atTop.atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_log_one_div_atTop)))

private lemma limsup_div_log_denom_of_const_gauge {B C₁ : ℝ} (hB : 0 < B) (hC₁ : 0 ≤ C₁)
    {f : ℝ → ℝ} (hf_nn : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 ≤ f y)
    (hlim : Filter.limsup (fun y ↦
      ((f y / Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
        Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y))) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) ≤ (C₁ : EReal)) :
    Filter.limsup (fun y ↦
      ((f y / Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) : ℝ) :
        EReal)) (𝓝[>] (0 : ℝ)) ≤ ((C₁ * B : ℝ) : EReal) := by
  let D_B : ℝ → ℝ := fun y ↦
    Real.sqrt (squareFunctionPsi (fun _ ↦ B) y *
      Real.log (Real.log (squareFunctionPsi (fun _ ↦ B) y)))
  let D_log : ℝ → ℝ := fun y ↦
    Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y))))
  have hDB_top : Tendsto D_B (𝓝[>] 0) atTop :=
    tendsto_sqrt_squareFunctionPsi_log_log_atTop (isNonincreasingGauge_const hB)
  have hmul := ereal_limsup_mul_tendsto
    (hf_nn := by filter_upwards [hf_nn] with y hy; exact div_nonneg hy (Real.sqrt_nonneg _))
    (hg_pos := by
      filter_upwards [hDB_top.eventually_gt_atTop 0,
        tendsto_sqrt_log_denom_atTop.eventually_gt_atTop 0] with y h1 h2
      exact div_pos h1 h2)
    hC₁ hB hlim (tendsto_sqrt_psi_const_div_log hB)
  refine (Filter.limsup_congr ?_).le.trans hmul
  filter_upwards [hDB_top.eventually_gt_atTop 0] with y hDB_pos
  congr 1; exact (div_mul_div_cancel₀ hDB_pos.ne').symm

/-! ### 2. Corollary 1.3: Positive Harmonic Functions in $\mathbb{R}^{d+1}_+$ -/

/-- **Corollary 1.3 (`positiveharmonic`)**: there exists a constant $C = C(d) > 0$ such that
for every positive harmonic function $v$ in $\mathbb{R}^{d+1}_+$ and almost every $x \in
\mathbb{R}^d$,
$\limsup_{y \to 0^+} |\log v(x, y) + A^2(v)(x, y)| / \sqrt{\log(1/y) \log\log\log(1/y)} \leq C$. -/
theorem corollary_positive_harmonic (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      IsPosHarmonicHalfSpace v →
      ∀ᵐ x ∂volume,
        Filter.limsup (fun y ↦
          ((|Real.log (v (x, y)) + squareFuncPosHarmonic v x y| /
            Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))) : ℝ) :
            EReal)) (𝓝[>] (0 : ℝ)) ≤ (C : EReal) := by
  obtain ⟨B, C₀, hB, _, hC₀_le, hBE⟩ := log_posHarmonic_inBEClass d
  obtain ⟨C₁, hC₁, hmain⟩ := theorem_main_lil (d := d) (isNonincreasingGauge_const hB)
    ((isGaugeDominated_iff _ _).mpr fun _ _ ↦ hC₀_le) (hasIntegralAverageBound_const B)
  refine ⟨C₁ * B, mul_pos hC₁ hB, fun v hv ↦ ?_⟩
  filter_upwards [hmain (fun p ↦ Real.log (v p)) (hBE v hv)] with x hx
  have hstep := limsup_div_log_denom_of_const_gauge hB hC₁.le
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hx
  refine (Filter.limsup_congr ?_).le.trans hstep
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with y hy
  rw [integral_laplacian_log_posHarmonic_eq hv x hy, sub_neg_eq_add]

/-! ### 3. Corollary 1.4: Analytic Self-Maps of the Unit Disc -/

private def realToEuclideanFin1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun θ := WithLp.toLp 2 (fun _ ↦ θ)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; rw [Fin.eq_zero i]
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' θ := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma tendsto_one_sub_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
      ((continuous_const.sub continuous_id).continuousAt (x := (1 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using h
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub_pos.mpr hr

private lemma tendsto_neg_log_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[<] (1 : ℝ)) (𝓝 (-Real.log 1)) :=
      ((Real.continuousAt_log one_ne_zero).neg).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.log_one] using h
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact neg_pos.mpr (Real.log_neg hr.1 hr.2)

private lemma tendsto_disk_denom_ratio_one :
    Tendsto (fun r : ℝ ↦
      Real.sqrt (Real.log (1 / (-Real.log r)) *
        Real.log (Real.log (Real.log (1 / (-Real.log r))))) /
      Real.sqrt (Real.log (1 / (1 - r)) *
        Real.log (Real.log (Real.log (1 / (1 - r)))))) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  let X : ℝ → ℝ := fun r ↦ Real.log (1 / (1 - r))
  let Y : ℝ → ℝ := fun r ↦ Real.log (1 / (-Real.log r))
  have hX_top : Tendsto X (𝓝[<] 1) atTop :=
    tendsto_log_one_div_atTop.comp tendsto_one_sub_nhdsGT_zero
  have hY_top : Tendsto Y (𝓝[<] 1) atTop :=
    tendsto_log_one_div_atTop.comp tendsto_neg_log_nhdsGT_zero
  have hllX_top : Tendsto (fun r ↦ Real.log (Real.log (X r))) (𝓝[<] 1) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hX_top)
  have hllY_top : Tendsto (fun r ↦ Real.log (Real.log (Y r))) (𝓝[<] 1) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hY_top)
  have hbounds : ∀ᶠ r in 𝓝[<] (1 : ℝ), X r - Real.log 2 ≤ Y r ∧ Y r ≤ X r := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    have hr0 : 0 < r := lt_trans (by norm_num) hr.1
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have hlog_ge : 1 - r ≤ -Real.log r := by linarith [Real.log_le_sub_one_of_pos hr0]
    have hlog_le : -Real.log r ≤ 2 * (1 - r) := by
      have h1 : Real.log (1 / r) ≤ 1 / r - 1 :=
        Real.log_le_sub_one_of_pos (one_div_pos.mpr hr0)
      have h2 : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
      have h3 : 1 / r - 1 = (1 - r) / r := by field_simp [hr0.ne']
      have h4 : (1 - r) / r ≤ 2 * (1 - r) := by rw [div_le_iff₀ hr0]; nlinarith [hr.1]
      linarith
    have hneg_pos : 0 < -Real.log r := h1r.trans_le hlog_ge
    refine ⟨?_, Real.log_le_log (one_div_pos.mpr hneg_pos)
      ((one_div_le_one_div hneg_pos h1r).mpr hlog_ge)⟩
    have hinv : (1 / (1 - r)) / 2 ≤ 1 / (-Real.log r) := by
      rw [div_div, one_div_le_one_div (by positivity) hneg_pos]; linarith
    have hlog := Real.log_le_log (by positivity) hinv
    rwa [Real.log_div (one_div_ne_zero h1r.ne') two_ne_zero] at hlog
  have hYX : Tendsto (fun r ↦ Y r / X r) (𝓝[<] 1) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun r ↦ 1 - Real.log 2 / X r) (h := fun _ ↦ (1 : ℝ))
      (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hX_top))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hbounds, hX_top.eventually_gt_atTop 0] with r hr hX_pos
      have h1 := div_le_div_of_nonneg_right hr.1 hX_pos.le
      rwa [sub_div, div_self hX_pos.ne'] at h1
    · filter_upwards [hbounds, hX_top.eventually_gt_atTop 0] with r hr hX_pos
      exact (div_le_one hX_pos).mpr hr.2
  have hll_ratio :
      Tendsto (fun r ↦ Real.log (Real.log (Y r)) / Real.log (Real.log (X r))) (𝓝[<] 1) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun r ↦ Real.log (Real.log ((1 / 2) * X r)) / Real.log (Real.log (X r)))
      (h := fun _ ↦ (1 : ℝ))
      ((tendsto_log_log_const_mul_div_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hX_top)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hbounds, hX_top.eventually_gt_atTop (max (2 * Real.log 2) (2 * Real.exp 1)),
        hllX_top.eventually_gt_atTop 0] with r hr hX_big hllX_pos
      have hhalf_le : (1 / 2) * X r ≤ Y r := by linarith [(le_max_left _ _).trans_lt hX_big, hr.1]
      have hhalf_gt_e : Real.exp 1 < (1 / 2) * X r := by
        linarith [(le_max_right _ _).trans_lt hX_big]
      have hlog_pos : 0 < Real.log ((1 / 2) * X r) := by
        have h1 := Real.log_lt_log (Real.exp_pos 1) hhalf_gt_e
        rw [Real.log_exp] at h1; linarith
      exact div_le_div_of_nonneg_right
        (Real.log_le_log hlog_pos (Real.log_le_log ((Real.exp_pos 1).trans hhalf_gt_e) hhalf_le))
        hllX_pos.le
    · filter_upwards [hbounds, hY_top.eventually_gt_atTop 1, hllX_top.eventually_gt_atTop 0]
        with r hr hY1 hllX_pos
      exact (div_le_one hllX_pos).mpr
        (Real.log_le_log (Real.log_pos hY1) (Real.log_le_log (zero_lt_one.trans hY1) hr.2))
  have hprod : Tendsto (fun r ↦ Real.sqrt ((Y r / X r) *
      (Real.log (Real.log (Y r)) / Real.log (Real.log (X r))))) (𝓝[<] 1) (𝓝 1) := by
    simpa [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp (by simpa using hYX.mul hll_ratio)
  refine hprod.congr' ?_
  filter_upwards [hX_top.eventually_gt_atTop 0, hY_top.eventually_gt_atTop 0,
    hllX_top.eventually_gt_atTop 0, hllY_top.eventually_gt_atTop 0]
    with r hX_pos hY_pos hllX_pos hllY_pos
  dsimp only [X, Y] at hX_pos hY_pos hllX_pos hllY_pos ⊢
  rw [← Real.sqrt_div (mul_nonneg hY_pos.le hllY_pos.le)]
  congr 1; field_simp [hX_pos.ne', hllX_pos.ne']

/-- **Corollary 1.4 (`analyticselfmappings`, real-angle form)**: there exists a universal
constant $C > 0$ such that for every analytic self-map $f : \mathbb{D} \to \mathbb{D}$ and almost
every $\theta \in \mathbb{R}$, with $\xi = e^{i \theta}$,
$\limsup_{r \to 1^-} |d_h(f(r\xi), 0) -
  A^2(f)(\xi, r)| / \sqrt{\log(1/(1-r)) \log\log\log(1/(1-r))} \leq C$. -/
theorem corollary_analytic_self_maps_angle :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 1) →
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) →
      ∀ᵐ θ : ℝ ∂volume,
        let ξ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
        Filter.limsup (fun r : ℝ ↦
          ((|poincareDist (f ((r : ℂ) * ξ)) 0 - squareFuncSelfMap f ξ r| /
            Real.sqrt (Real.log (1 / (1 - r)) *
              Real.log (Real.log (Real.log (1 / (1 - r))))) : ℝ) : EReal))
          (𝓝[<] (1 : ℝ)) ≤ (C : EReal) := by
  obtain ⟨B₁, C₁, hB₁, _, hC₁_le, hBE⟩ := liftedSelfMapPotential_inBEClass
  obtain ⟨C₂, hC₂, happrox⟩ := abs_integral_laplacian_sub_squareFuncSelfMap_le
  obtain ⟨C_lil, hC_lil, hmain⟩ := theorem_main_lil (d := 1) (isNonincreasingGauge_const hB₁)
    ((isGaugeDominated_iff _ _).mpr fun _ _ ↦ hC₁_le) (hasIntegralAverageBound_const B₁)
  refine ⟨C_lil * B₁, mul_pos hC_lil hB₁, fun f hf_diff hf_maps ↦ ?_⟩
  have hae_θ := realToEuclideanFin1.measurePreserving.quasiMeasurePreserving.ae
    (hmain (liftedSelfMapPotential f) (hBE f hf_diff hf_maps))
  let D_log : ℝ → ℝ := fun y ↦
    Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y))))
  let D_disk : ℝ → ℝ := fun r ↦
    Real.sqrt (Real.log (1 / (1 - r)) * Real.log (Real.log (Real.log (1 / (1 - r)))))
  have hD_disk_top : Tendsto D_disk (𝓝[<] 1) atTop :=
    tendsto_sqrt_log_denom_atTop.comp tendsto_one_sub_nhdsGT_zero
  have hD_log_r_top : Tendsto (fun r ↦ D_log (-Real.log r)) (𝓝[<] 1) atTop :=
    tendsto_sqrt_log_denom_atTop.comp tendsto_neg_log_nhdsGT_zero
  filter_upwards [hae_θ] with θ hθ
  set x : EuclideanSpace ℝ (Fin 1) := realToEuclideanFin1 θ
  set ξ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hx0 : x 0 = θ := rfl
  have hlim_y := limsup_div_log_denom_of_const_gauge hB₁ hC_lil.le
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hθ
  refine ereal_limsup_le_of_eventually_lt fun L hL ↦ ?_
  let δ : ℝ := min 1 ((L - C_lil * B₁) / (2 * (C_lil * B₁ + 3)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (sub_pos.mpr hL) (by positivity))
  have hδ_lt : (C_lil * B₁ + δ) * (1 + δ) + δ < L := by
    have h1 : (C_lil * B₁ + 2 + δ) * δ ≤
        (C_lil * B₁ + 3) * ((L - C_lil * B₁) / (2 * (C_lil * B₁ + 3))) :=
      mul_le_mul (by linarith [min_le_left 1 ((L - C_lil * B₁) / (2 * (C_lil * B₁ + 3)))])
        (min_le_right _ _) hδ.le (by positivity)
    have h2 : (C_lil * B₁ + 3) * ((L - C_lil * B₁) / (2 * (C_lil * B₁ + 3))) =
        (L - C_lil * B₁) / 2 := by
      have hpos : C_lil * B₁ + 3 ≠ 0 := by positivity
      field_simp [hpos]
    nlinarith
  have hev_main_r := tendsto_neg_log_nhdsGT_zero.eventually
    (eventually_lt_of_ereal_limsup_le hlim_y (by linarith : C_lil * B₁ < C_lil * B₁ + δ))
  have hev_ratio := tendsto_disk_denom_ratio_one.eventually (gt_mem_nhds (by linarith : 1 < 1 + δ))
  have hev_err := (tendsto_const_nhds (x := 2 * Real.log 2 + C₂)).div_atTop hD_disk_top
    |>.eventually (gt_mem_nhds hδ)
  filter_upwards [Ioo_mem_nhdsLT (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)),
    hD_disk_top.eventually_gt_atTop 0, hD_log_r_top.eventually_gt_atTop 0,
    hev_main_r, hev_ratio, hev_err] with r hr hDd_pos hDl_pos hmain_r hratio_r herr_r
  have hr0 : 0 < r := (Real.exp_pos (-1)).trans hr.1
  set y : ℝ := -Real.log r
  have hy_pos : 0 < y := neg_pos.mpr (Real.log_neg hr0 hr.2)
  have hy_le1 : y ≤ 1 := by
    have h1 := Real.log_lt_log (Real.exp_pos (-1)) hr.1
    rw [Real.log_exp] at h1; linarith
  have hexp_y : Real.exp (-y) = r := by simp only [y, neg_neg, Real.exp_log hr0]
  have hdisk_eq : expHalfSpaceToDisk (x, y) = (r : ℂ) * ξ := by
    rw [expHalfSpaceToDisk_apply, hx0, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, hexp_y, mul_comm]
  have hdiff1 : |poincareDist (f ((r : ℂ) * ξ)) 0 - liftedSelfMapPotential f (x, y)| ≤
      2 * Real.log 2 := by
    rw [liftedSelfMapPotential_apply, hdisk_eq, abs_sub_comm]
    exact abs_selfMapPotential_sub_poincareDist_le hf_maps
      (hdisk_eq ▸ mem_ball_expHalfSpaceToDisk (mem_upperHalfSpaceRd.mpr hy_pos))
  have hdiff2 : |(∫ h in y..1, h * laplacianHalfSpace (liftedSelfMapPotential f) x h) -
      squareFuncSelfMap f ξ r| ≤ C₂ := by
    simpa [hx0, hexp_y] using happrox f hf_diff hf_maps x ⟨hy_pos, hy_le1⟩
  set M := |liftedSelfMapPotential f (x, y) -
    ∫ h in y..1, h * laplacianHalfSpace (liftedSelfMapPotential f) x h|
  have hnum_le : |poincareDist (f ((r : ℂ) * ξ)) 0 - squareFuncSelfMap f ξ r| ≤
      M + (2 * Real.log 2 + C₂) := by
    set a := poincareDist (f ((r : ℂ) * ξ)) 0
    set b := squareFuncSelfMap f ξ r
    set c := liftedSelfMapPotential f (x, y)
    set I := ∫ h in y..1, h * laplacianHalfSpace (liftedSelfMapPotential f) x h
    have hid : a - b = (c - I) + ((a - c) + (I - b)) := by ring
    rw [hid]
    calc |(c - I) + ((a - c) + (I - b))|
      _ ≤ M + |(a - c) + (I - b)| := abs_add_le _ _
      _ ≤ M + (|a - c| + |I - b|) := add_le_add_right (abs_add_le _ _) _
      _ ≤ M + (2 * Real.log 2 + C₂) := add_le_add_right (add_le_add hdiff1 hdiff2) _
  have hdiv_le : |poincareDist (f ((r : ℂ) * ξ)) 0 - squareFuncSelfMap f ξ r| / D_disk r ≤
      (M / D_log y) * (D_log y / D_disk r) + (2 * Real.log 2 + C₂) / D_disk r := by
    have hmul_id : (M / D_log y) * (D_log y / D_disk r) = M / D_disk r := by
      field_simp [hDl_pos.ne', hDd_pos.ne']
    rw [hmul_id, ← add_div]
    exact div_le_div_of_nonneg_right hnum_le hDd_pos.le
  have hprod_lt : (M / D_log y) * (D_log y / D_disk r) < (C_lil * B₁ + δ) * (1 + δ) :=
    mul_lt_mul'' hmain_r hratio_r (div_nonneg (abs_nonneg _) hDl_pos.le)
      (div_nonneg hDl_pos.le hDd_pos.le)
  linarith

private lemma ae_uniformSphereMeasure_of_ae_angle {P : ℂ → Prop}
    (hθ : ∀ᵐ θ : ℝ ∂volume, P (Complex.exp (Complex.I * (θ : ℂ)))) :
    ∀ᵐ ξ : Metric.sphere (0 : ℂ) 1 ∂(TauCeti.Probability.uniformSphereMeasure ℂ), P (ξ : ℂ) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have _ : Fact (0 < 2 * Real.pi) := ⟨h2pi⟩
  have hsub : ∀ᵐ θ : Ioc (0 : ℝ) (0 + 2 * Real.pi) ∂(Measure.comap Subtype.val volume),
      P (Complex.exp (Complex.I * ((θ : ℝ) : ℂ))) :=
    (MeasureTheory.measurePreserving_subtype_coe measurableSet_Ioc).quasiMeasurePreserving.ae
      (ae_restrict_of_ae hθ)
  have hadd_vol : ∀ᵐ z : AddCircle (2 * Real.pi) ∂volume,
      P ((AddCircle.homeomorphCircle' z : Circle) : ℂ) := by
    have hq := (AddCircle.measurePreserving_equivIoc (T := 2 * Real.pi)
      (a := 0)).quasiMeasurePreserving.ae hsub
    filter_upwards [hq] with z hz
    have hmk : (((AddCircle.equivIoc (2 * Real.pi) 0 z : ℝ) : AddCircle (2 * Real.pi))) = z :=
      AddCircle.coe_equivIoc
    have hval : ((AddCircle.homeomorphCircle' z : Circle) : ℂ) =
        Complex.exp (Complex.I * ((AddCircle.equivIoc (2 * Real.pi) 0 z : ℝ) : ℂ)) := by
      conv_lhs => rw [← hmk]
      rw [AddCircle.homeomorphCircle'_apply_mk]
      simp [Circle.coe_exp, mul_comm]
    rwa [hval]
  have hhaar : ∀ᵐ z : AddCircle (2 * Real.pi) ∂AddCircle.haarAddCircle,
      P ((AddCircle.homeomorphCircle' z : Circle) : ℂ) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi), ae_iff, smul_apply,
      smul_eq_mul, mul_eq_zero] at hadd_vol
    exact hadd_vol.resolve_left (ENNReal.ofReal_pos.mpr h2pi).ne'
  rw [← TauCeti.Probability.map_homeomorphCircle'_haarAddCircle]
  exact AddCircle.homeomorphCircle'.toMeasurableEquiv.measurableEmbedding.ae_map_iff.mpr hhaar

/-- **Corollary 1.4 (`analyticselfmappings`)**: there exists a universal constant $C > 0$ such
that for every analytic self-map $f : \mathbb{D} \to \mathbb{D}$ and almost every
$\xi \in \partial\mathbb{D}$ with respect to uniform arc-length probability measure,
$\limsup_{r \to 1^-} |d_h(f(r\xi), 0) -
  A^2(f)(\xi, r)| / \sqrt{\log(1/(1-r)) \log\log\log(1/(1-r))} \leq C$. -/
theorem corollary_analytic_self_maps :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 1) →
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) →
      ∀ᵐ ξ : Metric.sphere (0 : ℂ) 1 ∂(TauCeti.Probability.uniformSphereMeasure ℂ),
        Filter.limsup (fun r : ℝ ↦
          ((|poincareDist (f ((r : ℂ) * (ξ : ℂ))) 0 - squareFuncSelfMap f (ξ : ℂ) r| /
            Real.sqrt (Real.log (1 / (1 - r)) *
              Real.log (Real.log (Real.log (1 / (1 - r))))) : ℝ) : EReal))
          (𝓝[<] (1 : ℝ)) ≤ (C : EReal) := by
  obtain ⟨C, hC, hangle⟩ := corollary_analytic_self_maps_angle
  exact ⟨C, hC, fun f hf_diff hf_maps ↦
    ae_uniformSphereMeasure_of_ae_angle
      (P := fun ξ : ℂ ↦
        Filter.limsup (fun r : ℝ ↦
          ((|poincareDist (f ((r : ℂ) * ξ)) 0 - squareFuncSelfMap f ξ r| /
            Real.sqrt (Real.log (1 / (1 - r)) *
              Real.log (Real.log (Real.log (1 / (1 - r))))) : ℝ) : EReal))
          (𝓝[<] (1 : ℝ)) ≤ (C : EReal))
      (hangle f hf_diff hf_maps)⟩

/-! ### 4. Section 1 Non-Harmonic Bloch Example (`u(x, y) = log(1 / y)`) -/

private def verticalCoordCLM (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    ((halfSpaceEquiv d).symm :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ)

private lemma verticalCoordCLM_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    verticalCoordCLM d z = z (Fin.last d) := by
  have h := halfSpaceEquiv_apply_last d ((halfSpaceEquiv d).symm z).1 ((halfSpaceEquiv d).symm z).2
  simpa [verticalCoordCLM] using h.symm

private lemma norm_verticalCoordCLM (d : ℕ) : ‖verticalCoordCLM d‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [verticalCoordCLM_apply, Real.norm_eq_abs, one_mul]
    exact PiLp.norm_apply_le (p := 2) z (Fin.last d)
  · let e : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single (Fin.last d) (1 : ℝ)
    have h_le := (verticalCoordCLM d).le_opNorm e
    have he_val : verticalCoordCLM d e = 1 := by rw [verticalCoordCLM_apply]; simp [e]
    simpa [e, PiLp.norm_single, he_val] using h_le

private lemma isPosHarmonicHalfSpace_snd (d : ℕ) :
    IsPosHarmonicHalfSpace (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) := by
  rw [isPosHarmonicHalfSpace_iff]
  refine ⟨?_, fun p hp ↦ mem_upperHalfSpaceRd.mp hp⟩
  have hL_eq : liftHalfSpace (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) = verticalCoordCLM d :=
    funext fun z ↦ by rw [liftHalfSpace_apply]; rfl
  rw [hL_eq]
  intro z _
  refine ⟨(verticalCoordCLM d).contDiff.contDiffAt, Eventually.of_forall fun _ ↦ ?_⟩
  have hfd : fderiv ℝ (verticalCoordCLM d) = fun _ ↦ verticalCoordCLM d :=
    funext fun _ ↦ (verticalCoordCLM d).hasFDerivAt.fderiv
  simp only [TauCeti.laplacian_eq_traceL, hfd, fderiv_const_apply, map_zero, Pi.zero_apply]

/-- **Section 1 Bloch example (`main.tex`, line 203)**: the function $u(x, y) = \log(1 / y)$ is
$C^3$ on $\mathbb{R}^{d+1}_+$, belongs to $\mathcal{B}_1$, has Laplacian $\Delta u(x, y) = 1 / y^2$,
achieves maximal Bloch growth $|u(x, y)| / \log(1 / y) = 1$ for $0 < y < 1$, and diverges to
$+\infty$ when divided by the LIL denominator $\sqrt{\log(1 / y) \log\log\log(1 / y)}$. -/
theorem example_log_inv_y_bloch_no_self_improvement (d : ℕ) :
    let u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ Real.log (1 / p.2)
    ContDiffOn ℝ 3 u (UpperHalfSpaceRd d) ∧
    InBClass (fun _ ↦ 1) u ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}, 0 < y → laplacianHalfSpace u x y = 1 / y ^ 2) ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)), ∀ y ∈ Ioo (0 : ℝ) 1,
      |u (x, y)| / Real.log (1 / y) = 1) ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun y ↦ |u (x, y)| /
        Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))))
        (𝓝[>] (0 : ℝ)) atTop) := by
  intro u
  have hu_eq : u = fun p ↦ -Real.log p.2 :=
    funext fun p ↦ by dsimp only [u]; rw [one_div, Real.log_inv]
  have hC3 : ContDiffOn ℝ 3 u (UpperHalfSpaceRd d) := by
    rw [hu_eq]
    intro p hp
    exact (((Real.contDiffAt_log (n := 3)).mpr (mem_upperHalfSpaceRd.mp hp).ne').comp p
      contDiff_snd.contDiffAt).neg.contDiffWithinAt
  have hlift_eq : liftHalfSpace u = -(Real.log ∘ verticalCoordCLM d) :=
    funext fun z ↦ by rw [liftHalfSpace_apply, hu_eq]; rfl
  have hB : InBClass (fun _ ↦ 1) u := by
    rw [inBClass_iff]
    refine ⟨hC3.of_le (by norm_num), fun x y hy ↦ ?_⟩
    set z := halfSpaceEquiv d (x, y)
    have hz_eq : verticalCoordCLM d z = y := by
      rw [verticalCoordCLM_apply, halfSpaceEquiv_apply_last]
    have h1 : HasFDerivAt (Real.log ∘ verticalCoordCLM d) (y⁻¹ • verticalCoordCLM d) z := by
      simpa [hz_eq] using
        (Real.hasDerivAt_log (hz_eq ▸ hy.1.ne')).comp_hasFDerivAt z (verticalCoordCLM d).hasFDerivAt
    have hderiv : HasFDerivAt (liftHalfSpace u) (-(y⁻¹ • verticalCoordCLM d)) z := by
      rw [hlift_eq]; exact h1.neg
    rw [gradNormHalfSpace_def, hderiv.fderiv, norm_neg, norm_smul, norm_verticalCoordCLM, mul_one,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy.1), mul_inv_cancel₀ hy.1.ne']
  have hlap : ∀ (x : EuclideanSpace ℝ (Fin d)) {y : ℝ}, 0 < y →
      laplacianHalfSpace u x y = 1 / y ^ 2 := by
    intro x y hy
    set z := halfSpaceEquiv d (x, y)
    have hz_pos : 0 < z (Fin.last d) := by simpa [z, halfSpaceEquiv_apply_last] using hy
    have hz_eq : verticalCoordCLM d z = y := by
      rw [verticalCoordCLM_apply, halfSpaceEquiv_apply_last]
    have hharm : HarmonicAt (verticalCoordCLM d) z := by
      have hL_eq : liftHalfSpace (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) =
          verticalCoordCLM d := funext fun w ↦ by rw [liftHalfSpace_apply]; rfl
      have h := ((isPosHarmonicHalfSpace_iff _).mp (isPosHarmonicHalfSpace_snd d)).1 z hz_pos
      rwa [hL_eq] at h
    rw [laplacianHalfSpace_def, hlift_eq, InnerProductSpace.laplacian_neg, Pi.neg_apply]
    change -(Δ (fun w ↦ Real.log (verticalCoordCLM d w)) z) = 1 / y ^ 2
    rw [HarmonicOnNhd.laplacian_log_eq hharm (hz_eq ▸ hy),
      (verticalCoordCLM d).hasFDerivAt.fderiv, norm_verticalCoordCLM, hz_eq]
    ring
  have hmax : ∀ (x : EuclideanSpace ℝ (Fin d)), ∀ y ∈ Ioo (0 : ℝ) 1,
      |u (x, y)| / Real.log (1 / y) = 1 := fun x y hy ↦ by
    have hpos : 0 < Real.log (1 / y) := Real.log_pos ((one_lt_div hy.1).mpr hy.2)
    change |Real.log (1 / y)| / Real.log (1 / y) = 1
    rw [abs_of_pos hpos, div_self hpos.ne']
  have hdiv : ∀ (x : EuclideanSpace ℝ (Fin d)),
      Tendsto (fun y ↦ |u (x, y)| /
        Real.sqrt (Real.log (1 / y) * Real.log (Real.log (Real.log (1 / y)))))
        (𝓝[>] (0 : ℝ)) atTop := fun x ↦ by
    have hX := tendsto_log_one_div_atTop
    have hlower : Tendsto (fun y ↦ Real.sqrt (Real.sqrt (Real.log (1 / y)) / 2))
        (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((Real.tendsto_sqrt_atTop.comp hX).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    refine tendsto_atTop_mono' _ ?_ hlower
    filter_upwards [hX.eventually_gt_atTop (Real.exp 1),
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hX)).eventually_gt_atTop 0]
      with y hXe hlll_pos
    set X := Real.log (1 / y)
    have hX_pos : 0 < X := (Real.exp_pos 1).trans hXe
    have hlogX_pos : 0 < Real.log X := by
      have h1 := Real.log_lt_log (Real.exp_pos 1) hXe; rw [Real.log_exp] at h1; linarith
    have hlll_le : Real.log (Real.log X) ≤ 2 * Real.sqrt X := by
      have h1 : Real.log (Real.log X) ≤ Real.log X := by
        linarith [Real.log_le_sub_one_of_pos hlogX_pos]
      have h2 : Real.log X = 2 * Real.log (Real.sqrt X) := by
        rw [← Real.log_rpow (Real.sqrt_pos.mpr hX_pos), Real.rpow_two, Real.sq_sqrt hX_pos.le]
      have h3 : Real.log (Real.sqrt X) ≤ Real.sqrt X := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX_pos)]
      linarith
    have hfrac_le : Real.sqrt X / 2 ≤ X / Real.log (Real.log X) := by
      dsimp only [Function.comp_def] at hlll_pos
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlll_pos]
      calc Real.sqrt X * Real.log (Real.log X)
        _ ≤ Real.sqrt X * (2 * Real.sqrt X) :=
          mul_le_mul_of_nonneg_left hlll_le (Real.sqrt_nonneg _)
        _ = X * 2 := by
            rw [show Real.sqrt X * (2 * Real.sqrt X) = (Real.sqrt X * Real.sqrt X) * 2 by ring,
              Real.mul_self_sqrt hX_pos.le]
    have hsq_eq : Real.sqrt (X / Real.log (Real.log X)) =
        |X| / Real.sqrt (X * Real.log (Real.log X)) := by
      dsimp only [Function.comp_def] at hlll_pos
      rw [abs_of_pos hX_pos, Real.sqrt_div hX_pos.le, Real.sqrt_mul hX_pos.le]
      have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
      have hden_pos : 0 < Real.sqrt (Real.log (Real.log X)) := Real.sqrt_pos.mpr hlll_pos
      rw [div_eq_div_iff hden_pos.ne' (mul_pos hsq_pos hden_pos).ne']
      calc Real.sqrt X * (Real.sqrt X * Real.sqrt (Real.log (Real.log X)))
        _ = (Real.sqrt X * Real.sqrt X) * Real.sqrt (Real.log (Real.log X)) := by ring
        _ = X * Real.sqrt (Real.log (Real.log X)) := by rw [Real.mul_self_sqrt hX_pos.le]
    exact (Real.sqrt_le_sqrt hfrac_le).trans_eq hsq_eq
  exact ⟨hC3, hB, hlap, hmax, hdiv⟩

/-! ### 5. Remark 5.1: Blaschke Products and Bounded Compression -/

/-- For the identity map $f = \mathrm{id}$ and any $\xi \in \partial\mathbb{D}$, the integral over
the literal near-origin interval $[(1 - r)/2, 1 - r]$ printed in Remark 5.1 (`main.tex`, line 877)
tends to $0$ as $r \to 1^-$. -/
theorem tendsto_remark_blaschke_literal_interval_id {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    Tendsto (fun r : ℝ ↦
      ∫ t in ((1 - r) / 2)..(1 - r),
        (1 - t ^ 2) * ‖deriv id ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖id ((t : ℂ) * ξ)‖ ^ 2) ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hupper : Tendsto (fun r : ℝ ↦ (2 / 3 : ℝ) * (1 - r)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_one_sub_nhdsGT_zero.mono_right nhdsWithin_le_nhds).const_mul (2 / 3 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    refine intervalIntegral.integral_nonneg (by linarith [hr.2]) fun t ht ↦ ?_
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [hr.1, hr.2, ht.1, ht.2]
    positivity
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    have hle : (1 - r) / 2 ≤ 1 - r := by linarith [hr.2]
    have hcongr :
        ∫ t in ((1 - r) / 2)..(1 - r),
          (1 - t ^ 2) * ‖deriv id ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖id ((t : ℂ) * ξ)‖ ^ 2) ^ 2 =
        ∫ t in ((1 - r) / 2)..(1 - r), 1 / (1 - t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hle] at ht
      have h1 : 0 < 1 - t ^ 2 := by nlinarith [hr.1, hr.2, ht.1, ht.2]
      have hnorm : ‖((t : ℂ) * ξ)‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.2, ht.1]), hξ,
          mul_one]
      change (1 - t ^ 2) * ‖deriv id ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖(t : ℂ) * ξ‖ ^ 2) ^ 2 =
        1 / (1 - t ^ 2)
      rw [deriv_id', norm_one, one_pow, mul_one, hnorm]; field_simp [h1.ne']
    rw [hcongr]
    have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (1 - t ^ 2)) (Icc ((1 - r) / 2) (1 - r)) :=
      fun t ht ↦ (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.pow 2))
        (by
          have h1 : 0 < 1 - t ^ 2 := by nlinarith [hr.1, hr.2, ht.1, ht.2]
          simpa using h1.ne')).continuousWithinAt
    have hmono : ∫ t in ((1 - r) / 2)..(1 - r), 1 / (1 - t ^ 2) ≤
        ∫ _ in ((1 - r) / 2)..(1 - r), (4 / 3 : ℝ) :=
      intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable_of_Icc hle)
        intervalIntegrable_const fun t ht ↦ by
          have hden : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith [hr.1, hr.2, ht.1, ht.2]
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Disproof of the literal lower bound in Remark 5.1 (`main.tex`, line 877) for the identity map:
no positive constant $c_2 > 0$ satisfies $c_2 < \int_{(1-r)/2}^{1-r} \frac{(1-t^2)|f'(t\xi)|^2}
{(1 - |f(t\xi)|^2)^2} \, dt$ for all $r \in (0, 1)$ when $f = \mathrm{id}$. -/
theorem not_remark_blaschke_literal_interval_id {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ¬ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ r ∈ Ioo (0 : ℝ) 1,
      c₂ < ∫ t in ((1 - r) / 2)..(1 - r),
        (1 - t ^ 2) * ‖deriv id ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖id ((t : ℂ) * ξ)‖ ^ 2) ^ 2 := by
  rintro ⟨c₂, hc₂, hlow⟩
  have hboth : ∀ᶠ r in 𝓝[<] (1 : ℝ), False := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
      (tendsto_remark_blaschke_literal_interval_id hξ).eventually (gt_mem_nhds hc₂)] with r hr hlt
    exact lt_asymm (hlow r hr) hlt
  exact hboth.exists.elim fun _ hf ↦ hf

private lemma continuousOn_selfMap_weighted_Ioc {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {w : ℝ → ℝ} {b : ℝ} (hb1 : b < 1)
    (hw : ∀ t ∈ Ioc 0 b, ContinuousAt w t) :
    ContinuousOn (fun t : ℝ ↦
      w t * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2) (Ioc 0 b) := by
  intro t ht
  have htz_mem : (t : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hξ, mul_one]
    exact ht.2.trans_lt hb1
  have hden : (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
      (mem_ball_zero_iff.mp (hf_maps htz_mem))).ne'
  have hline : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * ξ) t :=
    Complex.continuous_ofReal.continuousAt.mul continuousAt_const
  have hf_c : ContinuousAt (fun s : ℝ ↦ f ((s : ℂ) * ξ)) t :=
    ContinuousAt.comp (f := fun s : ℝ ↦ (s : ℂ) * ξ) (g := f)
      (hf_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds htz_mem)) hline
  have hdf_c : ContinuousAt (fun s : ℝ ↦ deriv f ((s : ℂ) * ξ)) t :=
    ContinuousAt.comp (f := fun s : ℝ ↦ (s : ℂ) * ξ) (g := deriv f)
      ((hf_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.continuousAt
        (isOpen_ball.mem_nhds htz_mem)) hline
  exact (((hw t ht).mul (hdf_c.norm.pow 2)).div
    ((continuousAt_const.sub (hf_c.norm.pow 2)).pow 2) hden).continuousWithinAt

private lemma continuousOn_selfMap_log_Ioc {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {b : ℝ} (hb1 : b < 1) :
    ContinuousOn (fun t : ℝ ↦
      4 * Real.log (1 / t) * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 /
        (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2) (Ioc 0 b) :=
  continuousOn_selfMap_weighted_Ioc hf_diff hf_maps hξ hb1 fun _ ht ↦
    continuousAt_const.mul ((Real.continuousAt_log (one_div_ne_zero ht.1.ne')).comp
      (continuousAt_const.div continuousAt_id ht.1.ne'))

private lemma intervalIntegrable_selfMap_zero {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    IntervalIntegrable (fun t : ℝ ↦
      4 * Real.log (1 / t) * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 /
        (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2) volume 0 b := by
  have hint_half : ∀ c : ℝ, 0 ≤ c → c ≤ 1 / 2 →
      IntervalIntegrable (fun t : ℝ ↦
        4 * Real.log (1 / t) * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 /
          (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2) volume 0 c := by
    intro c hc0 hc_half
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
        4 * Real.log (1 / t) * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 /
          (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2) (volume.restrict (Ι 0 c)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      rw [uIoc_of_le hc0]
      exact continuousOn_selfMap_log_Ioc hf_diff hf_maps hξ (hc_half.trans_lt (by norm_num))
    refine ((intervalIntegral.intervalIntegrable_log'.neg).const_mul (64 / 9)).mono_fun' hmeas ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le hc0] at ht
    have ht_lt : t < 1 := ht.2.trans_lt (hc_half.trans_lt (by norm_num))
    have htz_mem : (t : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hξ, mul_one]
      exact ht_lt
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hf_diff hf_maps htz_mem
    have hnorm_tz : ‖(t : ℂ) * ξ‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hξ, mul_one]
    rw [hnorm_tz] at hsp
    have hlog_eq : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
    have hlog_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht_lt.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [hlog_eq]; positivity), hlog_eq]
    have hden_ge : (3 / 4 : ℝ) ^ 2 ≤ (1 - t ^ 2) ^ 2 := by
      have h1 : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2.trans hc_half]
      nlinarith
    have hsq : ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2 ≤
        1 / (1 - t ^ 2) ^ 2 := by
      rw [← div_pow, ← one_div_pow]
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _)
        (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hf_maps htz_mem))).le)
        hsp 2
    calc 4 * -Real.log t * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2
      _ = 4 * -Real.log t * (‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2) := by
          ring
      _ ≤ 4 * -Real.log t * (1 / (1 - t ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ 4 * -Real.log t * (1 / (3 / 4 : ℝ) ^ 2) := by gcongr
      _ = (64 / 9 : ℝ) * (-Real.log t) := by ring
  by_cases hb_le : b ≤ 1 / 2
  · exact hint_half b hb0 hb_le
  · push Not at hb_le
    refine (hint_half (1 / 2) (by norm_num) le_rfl).trans ?_
    exact ContinuousOn.intervalIntegrable_of_Icc hb_le.le
      ((continuousOn_selfMap_log_Ioc hf_diff hf_maps hξ hb1).mono fun _ ht ↦
        ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2⟩)

/-- **Remark 5.1 (`blaschke`, converse logarithmic lower bound)**: if an analytic self-map
$f : \mathbb{D} \to \mathbb{D}$ satisfies the corrected boundary-shell lower bound
$\int_{1 - s}^{1 - s/2} \frac{(1 - t^2)|f'(t\xi)|^2}{(1 - |f(t\xi)|^2)^2} \, dt \geq c_2 > 0$
for all $s \in (0, 1)$, then there exists $c_3 > 0$ such that
$c_3 \log(1 / (1 - r)) \leq A^2(f)(\xi, r)$ for all $r \in (1/2, 1)$. -/
theorem squareFuncSelfMap_ge_const_mul_log_of_dyadic_lower {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hlow : ∀ s ∈ Ioo (0 : ℝ) 1,
      c₂ ≤ ∫ t in (1 - s)..(1 - s / 2),
        (1 - t ^ 2) * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ r ∈ Ioo (1 / 2 : ℝ) 1,
      c₃ * Real.log (1 / (1 - r)) ≤ squareFuncSelfMap f ξ r := by
  let g : ℝ → ℝ := fun t ↦
    4 * Real.log (1 / t) * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2
  let h : ℝ → ℝ := fun t ↦
    (1 - t ^ 2) * ‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2
  have hshell : ∀ s ∈ Ioo (0 : ℝ) 1, 2 * c₂ ≤ ∫ t in (1 - s)..(1 - s / 2), g t := by
    intro s hs
    have hle : 1 - s ≤ 1 - s / 2 := by linarith [hs.1]
    have ha : 0 < 1 - s := sub_pos.mpr hs.2
    have hb : 1 - s / 2 < 1 := by linarith [hs.1]
    have hg_int : IntervalIntegrable g volume (1 - s) (1 - s / 2) :=
      ContinuousOn.intervalIntegrable_of_Icc hle
        ((continuousOn_selfMap_log_Ioc hf_diff hf_maps hξ hb).mono fun _ ht ↦
          ⟨ha.trans_le ht.1, ht.2⟩)
    have hh_int : IntervalIntegrable h volume (1 - s) (1 - s / 2) :=
      ContinuousOn.intervalIntegrable_of_Icc hle
        ((continuousOn_selfMap_weighted_Ioc hf_diff hf_maps hξ hb fun t _ ↦
          continuousAt_const.sub (continuousAt_id.pow 2)).mono fun _ ht ↦
          ⟨ha.trans_le ht.1, ht.2⟩)
    have hmono : ∫ t in (1 - s)..(1 - s / 2), 2 * h t ≤ ∫ t in (1 - s)..(1 - s / 2), g t := by
      refine intervalIntegral.integral_mono_on hle (hh_int.const_mul 2) hg_int fun t ht ↦ ?_
      have hlog_ge : 1 - t ≤ Real.log (1 / t) := by
        simpa using Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr (ha.trans_le ht.1))
      have h1t : 2 * (1 - t ^ 2) ≤ 4 * Real.log (1 / t) := by
        nlinarith [ha.trans_le ht.1, ht.2.trans_lt hb]
      calc 2 * h t
        _ = (2 * (1 - t ^ 2)) * (‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2) :=
            by dsimp [h]; ring
        _ ≤ (4 * Real.log (1 / t)) *
              (‖deriv f ((t : ℂ) * ξ)‖ ^ 2 / (1 - ‖f ((t : ℂ) * ξ)‖ ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_right h1t (by positivity)
        _ = g t := by dsimp [g]; ring
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith [hlow s hs]
  refine ⟨c₂ / Real.log 2, div_pos hc₂ (Real.log_pos one_lt_two), fun r hr ↦ ?_⟩
  set δ : ℝ := 1 - r
  have hδ0 : 0 < δ := sub_pos.mpr hr.2
  have hex : ∃ m : ℕ, 1 ≤ (2 : ℝ) ^ m * δ := by
    obtain ⟨m, hm⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
      (1 / δ)).exists
    exact ⟨m, (div_le_iff₀ hδ0).mp hm⟩
  classical
  let M : ℕ := Nat.find hex
  have hM_spec : 1 ≤ (2 : ℝ) ^ M * δ := Nat.find_spec hex
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt; push Not at hlt
    have hle1 : M ≤ 1 := Nat.lt_succ_iff.mp hlt
    interval_cases M
    · simp only [pow_zero, one_mul] at hM_spec; linarith [hr.1]
    · simp only [pow_one] at hM_spec; linarith [hr.1]
  let N : ℕ := M - 1
  have hN1 : 1 ≤ N := by omega
  let a : ℕ → ℝ := fun k ↦ 1 - (2 : ℝ) ^ (N - k) * δ
  have ha_lt1 : ∀ k ≤ N, a k < 1 := fun k _ ↦ by
    dsimp [a]; linarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (N - k)) hδ0]
  have ha0_pos : 0 < a 0 := by
    dsimp [a]; simpa using sub_pos.mpr (not_le.mp (Nat.find_min hex (by omega : N < M)))
  have ha_mono : ∀ k < N, a k ≤ a (k + 1) := fun k hk ↦ by
    dsimp [a]
    have hpow : (2 : ℝ) ^ (N - (k + 1)) ≤ (2 : ℝ) ^ (N - k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have ha_le : ∀ {j k : ℕ}, j ≤ k → k ≤ N → a j ≤ a k := fun {j k} hjk hkN ↦ by
    dsimp [a]
    have hpow : (2 : ℝ) ^ (N - k) ≤ (2 : ℝ) ^ (N - j) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have haN : a N = r := by dsimp [a]; simp [δ]
  have hsum_eq : ∑ k ∈ Finset.range N, ∫ t in (a k)..(a (k + 1)), g t =
      ∫ t in (a 0)..(a N), g t :=
    intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
      ContinuousOn.intervalIntegrable_of_Icc (ha_mono k hk)
        ((continuousOn_selfMap_log_Ioc hf_diff hf_maps hξ (ha_lt1 (k + 1) (by omega))).mono
          fun _ ht ↦ ⟨(ha0_pos.trans_le (ha_le (Nat.zero_le k) (by omega))).trans_le ht.1, ht.2⟩)
  have hsum_ge : (N : ℝ) * (2 * c₂) ≤ ∫ t in (a 0)..r, g t := by
    rw [← haN, ← hsum_eq]
    calc (N : ℝ) * (2 * c₂)
      _ = ∑ _ ∈ Finset.range N, (2 * c₂) := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫ t in (a k)..(a (k + 1)), g t := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN : k < N := Finset.mem_range.mp hk
          set s : ℝ := (2 : ℝ) ^ (N - k) * δ
          have hs1 : s < 1 := not_le.mp (Nat.find_min hex (by omega : N - k < M))
          have hak1 : a (k + 1) = 1 - s / 2 := by
            dsimp [a, s]
            rw [show N - k = (N - (k + 1)) + 1 by omega, pow_succ]; ring
          rw [hak1]
          exact hshell s ⟨by positivity, hs1⟩
  have hsplit : squareFuncSelfMap f ξ r =
      (∫ t in (0 : ℝ)..(a 0), g t) + ∫ t in (a 0)..r, g t := by
    rw [squareFuncSelfMap_def]
    have h1 :=
      intervalIntegrable_selfMap_zero hf_diff hf_maps hξ ha0_pos.le (ha_lt1 0 (Nat.zero_le _))
    have h2 : IntervalIntegrable g volume (a 0) r :=
      ContinuousOn.intervalIntegrable_of_Icc (haN ▸ ha_le (Nat.zero_le N) le_rfl)
        ((continuousOn_selfMap_log_Ioc hf_diff hf_maps hξ hr.2).mono fun _ ht ↦
          ⟨ha0_pos.trans_le ht.1, ht.2⟩)
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hhead_nn : 0 ≤ ∫ t in (0 : ℝ)..(a 0), g t := by
    refine intervalIntegral.integral_nonneg ha0_pos.le fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [g]
    · have hlog_nn : 0 ≤ Real.log (1 / t) :=
        Real.log_nonneg ((one_le_div ht0).mpr (ht.2.trans_lt (ha_lt1 0 (Nat.zero_le _))).le)
      dsimp [g]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log (1 / δ) ≤ 2 * (N : ℝ) * Real.log 2 := by
    have hinv : 1 / δ ≤ (2 : ℝ) ^ (N + 1) := by
      rw [div_le_iff₀ hδ0, show N + 1 = M by omega]; exact hM_spec
    have h1 : Real.log (1 / δ) ≤ ((N + 1 : ℕ) : ℝ) * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_le_log (one_div_pos.mpr hδ0) hinv
    have h2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * N)
    nlinarith
  have hfinal : (c₂ / Real.log 2) * Real.log (1 / δ) ≤ (N : ℝ) * (2 * c₂) :=
    (mul_le_mul_of_nonneg_left hlog_le (div_nonneg hc₂.le hlog2.le)).trans_eq
      (by field_simp [hlog2.ne'])
  linarith

/-! ### 6. Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Corollary 1.3: there exists a nonconstant positive harmonic function
on $\mathbb{R}^{d+1}_+$, namely $v(x, y) = y$. -/
theorem exists_posHarmonic_nonconstant_witness (d : ℕ) :
    ∃ v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      (∃ p ∈ UpperHalfSpaceRd d, ∃ q ∈ UpperHalfSpaceRd d, v p ≠ v q) ∧
        IsPosHarmonicHalfSpace v :=
  ⟨fun p ↦ p.2,
    ⟨(0, 1), mem_upperHalfSpaceRd.mpr zero_lt_one, (0, 2), mem_upperHalfSpaceRd.mpr zero_lt_two,
      by norm_num⟩,
    isPosHarmonicHalfSpace_snd d⟩

/-- Non-vacuity witness for Corollary 1.4: there exists a nonconstant analytic self-map of the
open unit disc $\mathbb{D}$, namely the identity map. -/
theorem exists_analyticSelfMap_nonconstant_witness :
    ∃ f : ℂ → ℂ,
      (∃ z ∈ Metric.ball (0 : ℂ) 1, ∃ w ∈ Metric.ball (0 : ℂ) 1, f z ≠ f w) ∧
        DifferentiableOn ℂ f (Metric.ball 0 1) ∧
        Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1) :=
  ⟨id,
    ⟨0, mem_ball_self zero_lt_one, (1 / 2 : ℂ),
      by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩,
    differentiableOn_id, mapsTo_id _⟩

end Papers.arxiv_2605_20018
