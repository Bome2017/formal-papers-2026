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

public import Papers.arxiv_2605_01056.AutoregulationHill

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Positive Autoregulation: Logistic Bistability, Theorem 3.1, and Basal Escape

Formalizes the logistic positive-autoregulation bifurcation analysis, Theorem 3.1
(`thm:bistability`), range widening, numerical critical amplification brackets, equilibrium
stability slopes, and nonlinear basal-production escape from Section 3.2
(`ex:positive_autoregulation`) of `arXiv:2605.01056v2`:
- critical ratio and amplification (`logisticCritRatio`, `logisticCritAlpha`), tangency
  (`eq:tangency_logistic`, `eq:transcendental`, `eq:saddle_node_canonical`), root trichotomy
  (`logistic_saddleNode_root_trichotomy`), and Theorem 3.1 (`thm_bistability`) with sharp cusp
  value `2 * θ` and Case-1 counterexample (`thm_bistability_cusp_alpha_ne_two_of_theta_ne_one`);
- exact `λ → ∞` asymptotics (`tendsto_logisticCritRoot_pos_sub_log`,
  `tendsto_logisticCritAlpha_upper_asymptotic`), strict widening (`logisticCritAlpha_widening`),
  and tightened numerical brackets for `λ = 3, 4, 5` (`tab:alpha_crit_logistic`);
- equilibrium uniqueness, interval signs, and derivative slope helpers
  (`logistic_monostable_unique_and_signs`, `logistic_bistable_three_equilibria_slopes`);
- full nonlinear escape of the `(0.01, 0.01)` trajectory above `θ = 1` for all `t ≥ 4500`, paired
  with its global existence witness `example_autoregLogistic_table_escape_witness`.

## Source correspondence

- `paper2.tex`:
  - `ex:positive_autoregulation` (`eq:tangency_logistic`, `eq:transcendental`,
    `tab:alpha_crit_logistic`, `thm:bistability`, `eq:saddle_node_canonical`,
    `eq:bistability_asymptotics`, `fig:autoreg_sim`).

## Formalization Notes

- **Theorem 3.1(ii)(b) (`paper2.tex`, line 710)**: For `λ * θ = 2`, the unique double root
  `z = 0` yields the degenerate cusp at `α_crit(0) = 4 / λ = 2 * θ`. The paper writes
  `(degenerate cusp at α = 2)`, which assumes the `θ = 1` normalization of
  `tab:alpha_crit_logistic`. Formalized via the Case-1 counterexample
  `thm_bistability_cusp_alpha_ne_two_of_theta_ne_one` (`θ = 2, λ = 1`) and the sharp general
  cusp value `2 * θ` in `logistic_saddleNode_root_trichotomy` and `thm_bistability`.
-/

public section

namespace Papers.arxiv_2605_01056

open Filter Function Matrix Metric Set Topology
open scoped NNReal Topology

/-! ### 1. Logistic Bistability, Widening, Numerical Brackets, and Basal Escape -/

/-- Critical logistic ratio `(2 + e^z + e^{-z}) / (1 + e^z - z)`. -/
noncomputable def logisticCritRatio (z : ℝ) : ℝ :=
  (2 + Real.exp z + Real.exp (-z)) / (1 + Real.exp z - z)

theorem logisticCritRatio_def (z : ℝ) :
    logisticCritRatio z = (2 + Real.exp z + Real.exp (-z)) / (1 + Real.exp z - z) := by rfl

/-- Critical logistic amplification `α_crit(θ, z) = θ * logisticCritRatio z`. -/
noncomputable def logisticCritAlpha (theta z : ℝ) : ℝ :=
  theta * logisticCritRatio z

theorem logisticCritAlpha_def (theta z : ℝ) :
    logisticCritAlpha theta z = theta * logisticCritRatio z := by rfl

private lemma one_add_exp_sub_pos (z : ℝ) : 0 < 1 + Real.exp z - z := by
  linarith [Real.add_one_le_exp z]

theorem logisticCritRatio_pos (z : ℝ) : 0 < logisticCritRatio z :=
  logisticCritRatio_def z ▸ div_pos (by positivity) (one_add_exp_sub_pos z)

theorem logisticCritAlpha_pos {theta : ℝ} (htheta : 0 < theta) (z : ℝ) :
    0 < logisticCritAlpha theta z :=
  logisticCritAlpha_def theta z ▸ mul_pos htheta (logisticCritRatio_pos z)

/-- Exact logistic saddle-node tangency characterization for `x = α * f⁺(x)` and
`1 = α * f⁺'(x)`. -/
theorem logistic_tangency_iff {theta lam alpha x : ℝ}
    (htheta : 0 < theta) (hlam : 0 < lam) :
    (x = alpha * logisticPos theta lam x ∧ 1 = alpha * deriv (logisticPos theta lam) x) ↔
      let z := lam * (x - theta)
      let y := logisticPos theta lam x
      lam * theta + z = 1 + Real.exp z ∧
        alpha = logisticCritAlpha theta z ∧
        alpha = (lam * y * (1 - y))⁻¹ := by
  set z := lam * (x - theta)
  set y := logisticPos theta lam x
  have he : 0 < Real.exp z := Real.exp_pos z
  have hy_eq : y = Real.exp z / (1 + Real.exp z) := by
    change logisticPos theta lam x = _
    rw [logisticPos_eq_inv, show -(lam * (x - theta)) = -z by rfl, Real.exp_neg]
    field_simp [he.ne']; ring
  have h1y_eq : 1 - y = 1 / (1 + Real.exp z) := by rw [hy_eq]; field_simp; ring
  have hy1y_eq : y * (1 - y) = Real.exp z / (1 + Real.exp z) ^ 2 := by
    rw [h1y_eq, hy_eq]; field_simp
  have hy_pos : 0 < y := logisticPos_pos theta lam x
  have h1y_pos : 0 < 1 - y := sub_pos.mpr (logisticPos_lt_one theta lam x)
  constructor
  · rintro ⟨hfix, htan⟩
    rw [deriv_logisticPos] at htan
    have hα_y : alpha = (lam * y * (1 - y))⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
    have hx_eq : x = (1 + Real.exp z) / lam := by
      calc x = alpha * y := hfix
        _ = (lam * y * (1 - y))⁻¹ * y := by rw [hα_y]
        _ = (1 + Real.exp z) / lam := by rw [h1y_eq, hy_eq]; field_simp [hlam.ne', he.ne']
    have htr : lam * theta + z = 1 + Real.exp z := by
      have hzx : lam * theta + z = lam * x := by dsimp [z]; ring
      rw [hzx, hx_eq]; field_simp [hlam.ne']
    have hα_crit : alpha = logisticCritAlpha theta z := by
      rw [logisticCritAlpha_def, logisticCritRatio_def, Real.exp_neg,
        show 1 + Real.exp z - z = lam * theta by linarith, hα_y, mul_assoc, hy1y_eq]
      field_simp [hlam.ne', htheta.ne', he.ne']; ring
    exact ⟨htr, hα_crit, hα_y⟩
  · rintro ⟨htr, _, hα_y⟩
    have hx_eq : x = (1 + Real.exp z) / lam := by
      have hzx : lam * x = lam * theta + z := by dsimp [z]; ring
      rw [htr] at hzx; exact eq_div_of_mul_eq hlam.ne' (by linarith)
    refine ⟨by rw [hα_y, h1y_eq, hy_eq, hx_eq]; field_simp [hlam.ne', he.ne'], ?_⟩
    rw [deriv_logisticPos]; change 1 = alpha * (lam * y * (1 - y))
    rw [hα_y]; field_simp [hlam.ne', hy_pos.ne', h1y_pos.ne']

/-- Canonical saddle-node characterization (`eq:saddle_node_canonical`): `x = α * f⁺(x)` and
`1 = α * f⁺'(x)` hold iff `z = λ * (x - θ)` solves `exp z - z = λ * θ - 1` and
`α = (1 + exp z) * (1 + exp (-z)) / λ = (2 + exp z + exp (-z)) / λ`. -/
theorem logistic_tangency_canonical_iff {theta lam alpha x : ℝ}
    (htheta : 0 < theta) (hlam : 0 < lam) :
    (x = alpha * logisticPos theta lam x ∧ 1 = alpha * deriv (logisticPos theta lam) x) ↔
      let z := lam * (x - theta)
      Real.exp z - z = lam * theta - 1 ∧
        alpha = (1 + Real.exp z) * (1 + Real.exp (-z)) / lam ∧
        alpha = (2 + Real.exp z + Real.exp (-z)) / lam := by
  rw [logistic_tangency_iff htheta hlam]
  dsimp only
  set z := lam * (x - theta)
  set y := logisticPos theta lam x
  have he : 0 < Real.exp z := Real.exp_pos z
  have hprod : (1 + Real.exp z) * (1 + Real.exp (-z)) = 2 + Real.exp z + Real.exp (-z) := by
    rw [Real.exp_neg]; field_simp [he.ne']; ring
  have hy_eq : y = Real.exp z / (1 + Real.exp z) := by
    change logisticPos theta lam x = _
    rw [logisticPos_eq_inv, show -(lam * (x - theta)) = -z by rfl, Real.exp_neg]
    field_simp [he.ne']; ring
  have h1y_eq : 1 - y = 1 / (1 + Real.exp z) := by rw [hy_eq]; field_simp; ring
  have hy1y_inv : (lam * y * (1 - y))⁻¹ = (2 + Real.exp z + Real.exp (-z)) / lam := by
    rw [h1y_eq, hy_eq, Real.exp_neg]; field_simp [hlam.ne', he.ne']; ring
  constructor
  · rintro ⟨htr, _, hα_y⟩
    have hα_sum : alpha = (2 + Real.exp z + Real.exp (-z)) / lam := hα_y.trans hy1y_inv
    exact ⟨by linarith, by rw [hα_sum, hprod], hα_sum⟩
  · rintro ⟨htr, _, hα_sum⟩
    have htr' : lam * theta + z = 1 + Real.exp z := by linarith
    have hα_crit : alpha = logisticCritAlpha theta z := by
      rw [hα_sum, logisticCritAlpha_def, logisticCritRatio_def,
        show 1 + Real.exp z - z = lam * theta by linarith]
      field_simp [htheta.ne', hlam.ne']
    exact ⟨htr', hα_crit, hα_sum.trans hy1y_inv.symm⟩

private noncomputable def logisticRatio (theta lam x : ℝ) : ℝ :=
  x / logisticPos theta lam x

private lemma logisticRatio_eq_iff (theta lam alpha x : ℝ) :
    x = alpha * logisticPos theta lam x ↔ logisticRatio theta lam x = alpha :=
  div_eq_iff (logisticPos_pos theta lam x).ne' |>.symm

private noncomputable def expLogitG (z : ℝ) : ℝ := 1 + Real.exp z - z

private lemma one_add_sq_div_two_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h; linarith

private lemma hasDerivAt_logisticRatio (theta lam x : ℝ) :
    HasDerivAt (logisticRatio theta lam)
      (Real.exp (-(lam * (x - theta))) * (expLogitG (lam * (x - theta)) - lam * theta)) x := by
  have hfun : logisticRatio theta lam = fun t ↦ t * (1 + Real.exp (-(lam * (t - theta)))) := by
    ext t; rw [logisticRatio, logisticPos_eq_inv, div_inv_eq_mul]
  rw [hfun]
  have hd_arg : HasDerivAt (fun t ↦ -(lam * (t - theta))) (-lam) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const theta).const_mul lam).fun_neg
  refine ((hasDerivAt_id' x).mul ((hd_arg.exp).const_add 1)).congr_deriv ?_
  dsimp [expLogitG]; rw [Real.exp_neg]
  field_simp [(Real.exp_pos (lam * (x - theta))).ne']; ring

private lemma hasDerivAt_expLogitG (z : ℝ) : HasDerivAt expLogitG (Real.exp z - 1) z := by
  have hfun : expLogitG = fun t ↦ 1 + Real.exp t - t := rfl
  rw [hfun]
  simpa only [zero_add] using
    ((hasDerivAt_const z (1 : ℝ)).fun_add (Real.hasDerivAt_exp z)).fun_sub (hasDerivAt_id' z)

private lemma expLogitG_strictAntiOn_Iic : StrictAntiOn expLogitG (Iic 0) :=
  strictAntiOn_of_deriv_neg (convex_Iic 0)
    (fun z _ ↦ (hasDerivAt_expLogitG z).continuousAt.continuousWithinAt) fun z hz ↦ by
      simp only [interior_Iic, mem_Iio] at hz
      rwa [(hasDerivAt_expLogitG z).deriv, sub_lt_zero, Real.exp_lt_one_iff]

private lemma expLogitG_strictMonoOn_Ici : StrictMonoOn expLogitG (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun z _ ↦ (hasDerivAt_expLogitG z).continuousAt.continuousWithinAt) fun z hz ↦ by
      simp only [interior_Ici, mem_Ioi] at hz
      rwa [(hasDerivAt_expLogitG z).deriv, sub_pos, Real.one_lt_exp_iff]

/-- Degenerate boundary witness at `λ = 2, θ = 1`: single tangency at `x = 1, α = 2`. -/
theorem logisticCritAlpha_two_one :
    logisticCritAlpha 1 0 = 2 ∧ (2 : ℝ) * 1 + 0 = 1 + Real.exp 0 ∧
      (1 : ℝ) = 2 * logisticPos 1 2 1 ∧ (1 : ℝ) = 2 * deriv (logisticPos 1 2) 1 :=
  ⟨by rw [logisticCritAlpha_def, logisticCritRatio_def]; norm_num, by norm_num,
    by simp [logisticPos_at_threshold], by rw [deriv_logisticPos_at_threshold]; norm_num⟩

/-- **Unique equilibrium for `λ θ ≤ 2`**: for every `α > 0`, `x = α * logisticPos θ λ x` has
a unique real solution. -/
theorem logistic_unique_eq_of_lam_theta_le_two {theta lam alpha : ℝ}
    (hlam : 0 < lam) (hlt : lam * theta ≤ 2) (halpha : 0 < alpha) :
    ∃! x : ℝ, x = alpha * logisticPos theta lam x := by
  have hderiv_pos : ∀ x ≠ theta, 0 < deriv (logisticRatio theta lam) x := fun x hx ↦ by
    rw [(hasDerivAt_logisticRatio theta lam x).deriv]
    have hgt : 2 < expLogitG (lam * (x - theta)) := by
      dsimp [expLogitG]; linarith [Real.add_one_lt_exp (mul_ne_zero hlam.ne' (sub_ne_zero.mpr hx))]
    exact mul_pos (Real.exp_pos _) (by linarith)
  have hcont : Continuous (logisticRatio theta lam) := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_logisticRatio theta lam x).continuousAt
  have hmono_lo : StrictMonoOn (logisticRatio theta lam) (Iic theta) :=
    strictMonoOn_of_deriv_pos (convex_Iic theta) hcont.continuousOn
      fun x hx ↦ hderiv_pos x (by simp only [interior_Iic, mem_Iio] at hx; exact hx.ne)
  have hmono_hi : StrictMonoOn (logisticRatio theta lam) (Ici theta) :=
    strictMonoOn_of_deriv_pos (convex_Ici theta) hcont.continuousOn
      fun x hx ↦ hderiv_pos x (by simp only [interior_Ici, mem_Ioi] at hx; exact hx.ne')
  have hmono : StrictMono (logisticRatio theta lam) := fun a b hab ↦
    (le_or_gt b theta).elim (fun hb ↦ hmono_lo (hab.le.trans hb) hb hab) fun hb ↦
      (le_or_gt theta a).elim (fun ha ↦ hmono_hi ha (ha.trans hab.le) hab)
        fun ha ↦ (hmono_lo ha.le le_rfl ha).trans (hmono_hi le_rfl hb.le hb)
  have h0 : logisticRatio theta lam 0 = 0 := by rw [logisticRatio, zero_div]
  have hhi : alpha + 1 ≤ logisticRatio theta lam (alpha + 1) := by
    rw [logisticRatio]; exact le_div_self (by positivity)
      (logisticPos_pos theta lam (alpha + 1)) (logisticPos_le_one theta lam (alpha + 1))
  obtain ⟨x, _, hxr⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ alpha + 1)
    hcont.continuousOn (⟨by linarith, by linarith⟩ :
      alpha ∈ Icc (logisticRatio theta lam 0) (logisticRatio theta lam (alpha + 1)))
  exact ⟨x, (logisticRatio_eq_iff theta lam alpha x).mpr hxr,
    fun y hy ↦ hmono.injective (((logisticRatio_eq_iff theta lam alpha y).mp hy).trans hxr.symm)⟩

/-- **Two transcendental critical roots for `λ θ > 2`**: unique `z₁ < 0` and unique `z₂ > 0`
solving `1 + exp z - z = lt`, with `z₂ < -z₁` and `logisticCritRatio z₂ < logisticCritRatio z₁`. -/
theorem existsUnique_logisticCritRoots {lt : ℝ} (hlt : 2 < lt) :
    ∃ z₁ z₂ : ℝ,
      z₁ < 0 ∧ 0 < z₂ ∧
      1 + Real.exp z₁ - z₁ = lt ∧ 1 + Real.exp z₂ - z₂ = lt ∧
      (∀ z < 0, 1 + Real.exp z - z = lt → z = z₁) ∧
      (∀ z > 0, 1 + Real.exp z - z = lt → z = z₂) ∧
      z₂ < -z₁ ∧ logisticCritRatio z₂ < logisticCritRatio z₁ := by
  have hg_cont : Continuous expLogitG :=
    (continuous_const.add Real.continuous_exp).sub continuous_id
  have hg0 : expLogitG 0 = 2 := by dsimp [expLogitG]; norm_num
  have hg_neg : lt < expLogitG (-lt) := by dsimp [expLogitG]; linarith [Real.exp_pos (-lt)]
  have hg_pos : lt < expLogitG lt := by
    have hsum := one_add_sq_div_two_le_exp (by linarith : (0 : ℝ) ≤ lt)
    dsimp [expLogitG]; nlinarith
  obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := intermediate_value_Icc' (by linarith : -lt ≤ 0)
    hg_cont.continuousOn (⟨hg0.le.trans hlt.le, hg_neg.le⟩ :
      lt ∈ Icc (expLogitG 0) (expLogitG (-lt)))
  obtain ⟨z₂, hz₂_mem, hz₂_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ lt)
    hg_cont.continuousOn (⟨hg0.le.trans hlt.le, hg_pos.le⟩ : lt ∈ Icc (expLogitG 0) (expLogitG lt))
  have hz₁_lt : z₁ < 0 := lt_of_le_of_ne hz₁_mem.2 fun h ↦ by rw [h, hg0] at hz₁_eq; linarith
  have hz₂_gt : 0 < z₂ := lt_of_le_of_ne hz₂_mem.1 fun h ↦ by rw [← h, hg0] at hz₂_eq; linarith
  have hsinh_mono : StrictMonoOn (fun t ↦ Real.sinh t - t) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn fun t ht ↦ by
        simp only [interior_Ici, mem_Ioi] at ht
        rw [((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id' t)).deriv, sub_pos,
          Real.cosh_eq, Real.exp_neg, one_lt_div (by positivity)]
        have he1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
        nlinarith [sq_pos_of_pos (sub_pos.mpr he1), mul_inv_cancel₀ (Real.exp_pos t).ne']
  have hz₂_lt_neg_z₁ : z₂ < -z₁ := by
    have hsinh_pos : 0 < Real.sinh z₂ - z₂ := by
      simpa using hsinh_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hz₂_gt.le hz₂_gt
    have hdiff : expLogitG (-z₂) - expLogitG z₂ = 2 * (z₂ - Real.sinh z₂) := by
      dsimp [expLogitG]; rw [Real.sinh_eq]; ring
    have hlt_g : expLogitG (-z₂) < expLogitG z₁ := by
      have : expLogitG z₂ = expLogitG z₁ := hz₂_eq.trans hz₁_eq.symm
      linarith
    by_contra hnot
    exact (expLogitG_strictAntiOn_Iic.antitoneOn (le_of_lt (neg_lt_zero.mpr hz₂_gt))
      hz₁_lt.le (neg_le.mp (not_lt.mp hnot))).not_gt hlt_g
  have hcosh_mono : StrictMonoOn Real.cosh (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun t ht ↦ by
      simp only [interior_Ici, mem_Ioi] at ht
      rw [(Real.hasDerivAt_cosh t).deriv]; exact Real.sinh_pos_iff.mpr ht
  have hrat_lt : logisticCritRatio z₂ < logisticCritRatio z₁ := by
    have hcosh_lt : Real.cosh z₂ < Real.cosh z₁ := by
      simpa [Real.cosh_neg] using hcosh_mono hz₂_gt.le (neg_pos.mpr hz₁_lt).le hz₂_lt_neg_z₁
    rw [Real.cosh_eq, Real.cosh_eq] at hcosh_lt
    rw [logisticCritRatio_def, logisticCritRatio_def]
    change (2 + Real.exp z₂ + Real.exp (-z₂)) / expLogitG z₂ <
      (2 + Real.exp z₁ + Real.exp (-z₁)) / expLogitG z₁
    rw [hz₁_eq, hz₂_eq]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
  exact ⟨z₁, z₂, hz₁_lt, hz₂_gt, hz₁_eq, hz₂_eq,
    fun z hz hzq ↦ expLogitG_strictAntiOn_Iic.injOn hz.le hz₁_lt.le (hzq.trans hz₁_eq.symm),
    fun z hz hzq ↦ expLogitG_strictMonoOn_Ici.injOn hz.le hz₂_gt.le (hzq.trans hz₂_eq.symm),
    hz₂_lt_neg_z₁, hrat_lt⟩

private lemma logisticRatio_at_crit {theta lam z : ℝ} (htheta : 0 < theta) (hlam : 0 < lam)
    (hz : 1 + Real.exp z - z = lam * theta) :
    logisticRatio theta lam (theta + z / lam) = logisticCritAlpha theta z := by
  have he : 0 < Real.exp z := Real.exp_pos z
  have harg : lam * ((theta + z / lam) - theta) = z := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hlam.ne']
  have hnum : theta + z / lam = (1 + Real.exp z) / lam := by
    have h1 : (theta + z / lam) * lam = lam * theta + z := by field_simp [hlam.ne']
    exact eq_div_of_mul_eq hlam.ne' (by linarith)
  rw [logisticRatio, logisticPos_eq_inv, harg, hnum, logisticCritAlpha_def, logisticCritRatio_def,
    hz, Real.exp_neg, div_inv_eq_mul]
  field_simp [hlam.ne', htheta.ne', he.ne']; ring

/-- **Theorem 3.1(ii) root trichotomy**: for `λ, θ > 0`, the saddle-node equation
`exp z - z = λ * θ - 1` has (a) no real root if `λ * θ < 2`, (b) a unique double root `z = 0`
with cusp amplification `α_crit = 2 * θ` if `λ * θ = 2`, and (c) exactly two real roots
`z_neg < 0 < z_pos` with `α_crit(θ, z_pos) < α_crit(θ, z_neg)` if `2 < λ * θ`. -/
theorem logistic_saddleNode_root_trichotomy {theta lam : ℝ}
    (htheta : 0 < theta) (hlam : 0 < lam) :
    (lam * theta < 2 → ∀ z : ℝ, Real.exp z - z ≠ lam * theta - 1) ∧
    (lam * theta = 2 →
      (∀ z : ℝ, Real.exp z - z = lam * theta - 1 ↔ z = 0) ∧
      deriv (fun z : ℝ ↦ Real.exp z - z) 0 = 0 ∧
      logisticCritAlpha theta 0 = 2 * theta ∧
      (1 + Real.exp 0) * (1 + Real.exp (-0)) / lam = 2 * theta ∧
      (2 + Real.exp 0 + Real.exp (-0)) / lam = 2 * theta) ∧
    (2 < lam * theta →
      ∃ z_neg z_pos : ℝ, z_neg < 0 ∧ 0 < z_pos ∧
        Real.exp z_neg - z_neg = lam * theta - 1 ∧
        Real.exp z_pos - z_pos = lam * theta - 1 ∧
        (∀ z : ℝ, Real.exp z - z = lam * theta - 1 → z = z_neg ∨ z = z_pos) ∧
        logisticCritAlpha theta z_pos < logisticCritAlpha theta z_neg) := by
  refine ⟨fun hlt z hz ↦ by linarith [Real.add_one_le_exp z], fun heq ↦ ?_, fun hlt ↦ ?_⟩
  · refine ⟨fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
    · by_contra hne; linarith [Real.add_one_lt_exp hne]
    · rw [hz, Real.exp_zero]; linarith
    · rw [((Real.hasDerivAt_exp 0).fun_sub (hasDerivAt_id' 0)).deriv]; norm_num
    · rw [logisticCritAlpha_def, logisticCritRatio_def]; norm_num; ring
    · rw [neg_zero, Real.exp_zero]; field_simp [hlam.ne']; linarith
    · rw [neg_zero, Real.exp_zero]; field_simp [hlam.ne']; linarith
  · obtain ⟨z₁, z₂, hz₁, hz₂, hz₁_eq, hz₂_eq, hz₁_uniq, hz₂_uniq, _, hrat_lt⟩ :=
      existsUnique_logisticCritRoots hlt
    refine ⟨z₁, z₂, hz₁, hz₂, by linarith, by linarith, fun z hz ↦ ?_,
      mul_lt_mul_of_pos_left hrat_lt htheta⟩
    rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · exact Or.inl (hz₁_uniq z hz_neg (by linarith))
    · exfalso; norm_num at hz; linarith
    · exact Or.inr (hz₂_uniq z hz_pos (by linarith))

/-- **Case-1 counterexample to `α = 2` in Theorem 3.1(ii)(b)**: for `θ = 2` and `λ = 1`, we have
`λ * θ = 2`, the unique saddle-node cusp occurs at `α = 4 = 2 * θ ≠ 2` (and `x = 2`), while
tangency fails for `α = 2` and `x = 2 * f⁺(x)` has a unique equilibrium. -/
theorem thm_bistability_cusp_alpha_ne_two_of_theta_ne_one :
    (1 : ℝ) * 2 = 2 ∧
      ((2 : ℝ) = 4 * logisticPos 2 1 2 ∧ 1 = 4 * deriv (logisticPos 2 1) 2) ∧
      (4 : ℝ) = 2 * 2 ∧
      (4 : ℝ) ≠ 2 ∧
      (∀ x : ℝ, ¬ (x = 2 * logisticPos 2 1 x ∧ 1 = 2 * deriv (logisticPos 2 1) x)) ∧
      (∃! x : ℝ, x = 2 * logisticPos 2 1 x) := by
  refine ⟨by norm_num, ⟨?_, ?_⟩, by norm_num, by norm_num, fun x hx ↦ ?_,
    logistic_unique_eq_of_lam_theta_le_two one_pos (by norm_num) (by norm_num)⟩
  · rw [logisticPos_at_threshold]; norm_num
  · rw [deriv_logisticPos_at_threshold]; norm_num
  · rw [logistic_tangency_canonical_iff (by norm_num : (0 : ℝ) < 2) one_pos] at hx
    dsimp only at hx
    have hz0 : (1 : ℝ) * (x - 2) = 0 := by
      by_contra hne; linarith [Real.add_one_lt_exp hne, hx.1]
    rw [hz0] at hx
    rw [neg_zero, Real.exp_zero] at hx
    norm_num at hx

/-- **Logistic bistability trichotomy (`λ θ > 2`)**: with `α_low = α_crit(θ, z₂) < α_high =
α_crit(θ, z₁)`, `x = α f⁺(x)` has 1 root (`< θ`) for `0 < α < α_low`, 3 roots
`0 < x_low < x_mid < x_high` for `α_low < α < α_high`, and 1 root (`> θ`) for `α_high < α`. -/
theorem logistic_bistability_trichotomy {theta lam : ℝ} (htheta : 0 < theta) (hlam : 0 < lam)
    (hlt : 2 < lam * theta) :
    ∃ z₁ z₂ : ℝ, z₁ < 0 ∧ 0 < z₂ ∧
      1 + Real.exp z₁ - z₁ = lam * theta ∧ 1 + Real.exp z₂ - z₂ = lam * theta ∧
      logisticCritAlpha theta z₂ < logisticCritAlpha theta z₁ ∧
      (∀ α, 0 < α → α < logisticCritAlpha theta z₂ →
        (∃! x, x = α * logisticPos theta lam x) ∧
          (∀ x, x = α * logisticPos theta lam x → x < theta)) ∧
      (∀ α, logisticCritAlpha theta z₂ < α → α < logisticCritAlpha theta z₁ →
        ∃ x_low x_mid x_high : ℝ, 0 < x_low ∧ x_low < x_mid ∧ x_mid < x_high ∧
          x_low = α * logisticPos theta lam x_low ∧ x_mid = α * logisticPos theta lam x_mid ∧
          x_high = α * logisticPos theta lam x_high ∧
          (∀ x, x = α * logisticPos theta lam x → x = x_low ∨ x = x_mid ∨ x = x_high)) ∧
      (∀ α, logisticCritAlpha theta z₁ < α →
        (∃! x, x = α * logisticPos theta lam x) ∧
          (∀ x, x = α * logisticPos theta lam x → theta < x)) := by
  obtain ⟨z₁, z₂, hz₁_lt, hz₂_gt, hz₁_eq, hz₂_eq, _, _, _, hrat_lt⟩ :=
    existsUnique_logisticCritRoots hlt
  let x_c1 := theta + z₁ / lam; let x_c2 := theta + z₂ / lam
  let α_low := logisticCritAlpha theta z₂; let α_high := logisticCritAlpha theta z₁
  have hα_lt : α_low < α_high := mul_lt_mul_of_pos_left hrat_lt htheta
  have hz_c1 : lam * (x_c1 - theta) = z₁ := by
    dsimp [x_c1]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hlam.ne']
  have hz_c2 : lam * (x_c2 - theta) = z₂ := by
    dsimp [x_c2]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hlam.ne']
  have hx_c1_pos : 0 < x_c1 := by
    have hmul : lam * x_c1 = 1 + Real.exp z₁ := by linarith
    nlinarith [Real.exp_pos z₁]
  have hx_c1_lt_th : x_c1 < theta := by dsimp [x_c1]; linarith [div_neg_of_neg_of_pos hz₁_lt hlam]
  have hth_lt_xc2 : theta < x_c2 := by dsimp [x_c2]; linarith [div_pos hz₂_gt hlam]
  have hx_c1_c2 : x_c1 < x_c2 := hx_c1_lt_th.trans hth_lt_xc2
  have hrat_c1 : logisticRatio theta lam x_c1 = α_high := logisticRatio_at_crit htheta hlam hz₁_eq
  have hrat_c2 : logisticRatio theta lam x_c2 = α_low := logisticRatio_at_crit htheta hlam hz₂_eq
  have hcont_all : Continuous (logisticRatio theta lam) := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_logisticRatio theta lam x).continuousAt
  have hmono_1 : StrictMonoOn (logisticRatio theta lam) (Iic x_c1) :=
    strictMonoOn_of_deriv_pos (convex_Iic x_c1) hcont_all.continuousOn fun x hx ↦ by
      simp only [interior_Iic, mem_Iio] at hx; rw [(hasDerivAt_logisticRatio theta lam x).deriv]
      have hz_lt : lam * (x - theta) < z₁ :=
        hz_c1 ▸ mul_lt_mul_of_pos_left (sub_lt_sub_right hx theta) hlam
      exact mul_pos (Real.exp_pos _) (sub_pos.mpr (hz₁_eq ▸
        expLogitG_strictAntiOn_Iic (hz_lt.le.trans hz₁_lt.le) hz₁_lt.le hz_lt))
  have hanti_2 : StrictAntiOn (logisticRatio theta lam) (Icc x_c1 x_c2) :=
    strictAntiOn_of_deriv_neg (convex_Icc x_c1 x_c2) hcont_all.continuousOn fun x hx ↦ by
      simp only [interior_Icc, mem_Ioo] at hx; rw [(hasDerivAt_logisticRatio theta lam x).deriv]
      have hz1 : z₁ < lam * (x - theta) :=
        hz_c1 ▸ mul_lt_mul_of_pos_left (sub_lt_sub_right hx.1 theta) hlam
      have hz2 : lam * (x - theta) < z₂ :=
        hz_c2 ▸ mul_lt_mul_of_pos_left (sub_lt_sub_right hx.2 theta) hlam
      have hg_lt : expLogitG (lam * (x - theta)) < lam * theta :=
        (le_or_gt (lam * (x - theta)) 0).elim
          (fun h ↦ hz₁_eq ▸ expLogitG_strictAntiOn_Iic hz₁_lt.le h hz1)
          (fun h ↦ hz₂_eq ▸ expLogitG_strictMonoOn_Ici h.le hz₂_gt.le hz2)
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hg_lt)
  have hmono_3 : StrictMonoOn (logisticRatio theta lam) (Ici x_c2) :=
    strictMonoOn_of_deriv_pos (convex_Ici x_c2) hcont_all.continuousOn fun x hx ↦ by
      simp only [interior_Ici, mem_Ioi] at hx; rw [(hasDerivAt_logisticRatio theta lam x).deriv]
      have hz_gt : z₂ < lam * (x - theta) :=
        hz_c2 ▸ mul_lt_mul_of_pos_left (sub_lt_sub_right hx theta) hlam
      exact mul_pos (Real.exp_pos _) (sub_pos.mpr (hz₂_eq ▸
        expLogitG_strictMonoOn_Ici hz₂_gt.le (hz₂_gt.le.trans hz_gt.le) hz_gt))
  have h0_rat : logisticRatio theta lam 0 = 0 := by rw [logisticRatio, zero_div]
  have hge_low : ∀ {y : ℝ}, x_c1 ≤ y → α_low ≤ logisticRatio theta lam y := fun {y} hy ↦
    (le_or_gt y x_c2).elim (fun h ↦ hrat_c2 ▸ hanti_2.antitoneOn ⟨hy, h⟩ ⟨hx_c1_c2.le, le_rfl⟩ h)
      (fun h ↦ hrat_c2 ▸ hmono_3.monotoneOn le_rfl h.le h.le)
  have hle_high : ∀ {y : ℝ}, y ≤ x_c2 → logisticRatio theta lam y ≤ α_high := fun {y} hy ↦
    (le_or_gt y x_c1).elim (fun h ↦ hrat_c1 ▸ hmono_1.monotoneOn h le_rfl h)
      (fun h ↦ hrat_c1 ▸ hanti_2.antitoneOn ⟨le_rfl, hx_c1_c2.le⟩ ⟨h.le, hy⟩ h.le)
  have hex_lo : ∀ α ∈ Ioo 0 α_high, ∃ x ∈ Ioo 0 x_c1, logisticRatio theta lam x = α :=
    fun α hα ↦ by
      obtain ⟨x, hm, hr⟩ := intermediate_value_Icc hx_c1_pos.le hcont_all.continuousOn
        (⟨by linarith [h0_rat, hα.1], by linarith [hrat_c1, hα.2]⟩ :
          α ∈ Icc (logisticRatio theta lam 0) (logisticRatio theta lam x_c1))
      exact ⟨x, ⟨lt_of_le_of_ne hm.1 fun h ↦ by rw [← h, h0_rat] at hr; linarith [hα.1],
        lt_of_le_of_ne hm.2 fun h ↦ by rw [h, hrat_c1] at hr; linarith [hα.2]⟩, hr⟩
  have hex_hi : ∀ α, α_low < α → ∃ x ∈ Ioi x_c2, logisticRatio theta lam x = α :=
    fun α hα_lo ↦ by
      have hα0 : 0 < α := (logisticCritAlpha_pos htheta z₂).trans hα_lo
      let M := max x_c2 (α + 1)
      have hRM : α ≤ logisticRatio theta lam M :=
        (le_trans (by linarith) (le_max_right x_c2 (α + 1))).trans (by
          rw [logisticRatio]; exact le_div_self (by linarith [le_max_right x_c2 (α + 1)])
            (logisticPos_pos theta lam M) (logisticPos_le_one theta lam M))
      obtain ⟨x, hm, hr⟩ := intermediate_value_Icc (le_max_left x_c2 (α + 1))
        hcont_all.continuousOn (⟨by linarith [hrat_c2], hRM⟩ :
          α ∈ Icc (logisticRatio theta lam x_c2) (logisticRatio theta lam M))
      exact ⟨x, lt_of_le_of_ne hm.1 fun h ↦ by rw [← h, hrat_c2] at hr; linarith, hr⟩
  refine ⟨z₁, z₂, hz₁_lt, hz₂_gt, hz₁_eq, hz₂_eq, hα_lt, ?_, ?_, ?_⟩
  · intro α hα0 hα_lo
    obtain ⟨x, hx_mem, hx_r⟩ := hex_lo α ⟨hα0, hα_lo.trans hα_lt⟩
    have huniq : ∀ y, y = α * logisticPos theta lam y → y = x := fun y hy ↦ by
      have hy_r := (logisticRatio_eq_iff theta lam α y).mp hy
      exact (le_or_gt y x_c1).elim (fun h ↦ hmono_1.injOn h hx_mem.2.le (hy_r.trans hx_r.symm))
        fun h ↦ by linarith [hge_low h.le]
    exact ⟨⟨x, (logisticRatio_eq_iff theta lam α x).mpr hx_r, huniq⟩,
      fun y hy ↦ (huniq y hy).symm ▸ hx_mem.2.trans hx_c1_lt_th⟩
  · intro α hα_lo hα_hi
    have hα0 : 0 < α := (logisticCritAlpha_pos htheta z₂).trans hα_lo
    obtain ⟨x_low, hxl_mem, hxl_r⟩ := hex_lo α ⟨hα0, hα_hi⟩
    obtain ⟨x_mid, hxm_mem, hxm_r⟩ := intermediate_value_Icc' hx_c1_c2.le hcont_all.continuousOn
      (⟨by linarith [hrat_c2], by linarith [hrat_c1]⟩ :
        α ∈ Icc (logisticRatio theta lam x_c2) (logisticRatio theta lam x_c1))
    obtain ⟨x_high, hxh_gt, hxh_r⟩ := hex_hi α hα_lo
    have hxm_gt : x_c1 < x_mid :=
      lt_of_le_of_ne hxm_mem.1 fun h ↦ by rw [← h, hrat_c1] at hxm_r; linarith
    have hxm_lt : x_mid < x_c2 :=
      lt_of_le_of_ne hxm_mem.2 fun h ↦ by rw [h, hrat_c2] at hxm_r; linarith
    refine ⟨x_low, x_mid, x_high, hxl_mem.1, hxl_mem.2.trans hxm_gt, hxm_lt.trans hxh_gt,
      (logisticRatio_eq_iff theta lam α x_low).mpr hxl_r,
      (logisticRatio_eq_iff theta lam α x_mid).mpr hxm_r,
      (logisticRatio_eq_iff theta lam α x_high).mpr hxh_r, fun y hy ↦ ?_⟩
    have hy_r := (logisticRatio_eq_iff theta lam α y).mp hy
    rcases le_or_gt y x_c1 with hy1 | hy1
    · left; exact hmono_1.injOn hy1 hxl_mem.2.le (hy_r.trans hxl_r.symm)
    · rcases le_or_gt y x_c2 with hy2 | hy2
      · right; left; exact hanti_2.injOn ⟨hy1.le, hy2⟩ hxm_mem (hy_r.trans hxm_r.symm)
      · right; right; exact hmono_3.injOn hy2.le hxh_gt.le (hy_r.trans hxh_r.symm)
  · intro α hα_hi
    obtain ⟨x, hxc2_lt, hx_r⟩ := hex_hi α (hα_lt.trans hα_hi)
    have huniq : ∀ y, y = α * logisticPos theta lam y → y = x := fun y hy ↦ by
      have hy_r := (logisticRatio_eq_iff theta lam α y).mp hy
      exact (le_or_gt y x_c2).elim (fun h ↦ by linarith [hle_high h])
        fun h ↦ hmono_3.injOn h.le hxc2_lt.le (hy_r.trans hx_r.symm)
    exact ⟨⟨x, (logisticRatio_eq_iff theta lam α x).mpr hx_r, huniq⟩,
      fun y hy ↦ (huniq y hy).symm ▸ hth_lt_xc2.trans hxc2_lt⟩

/-- Derivative of `logisticCritRatio` (`-2 z sinh z / (1 + e^z - z)^2`). -/
theorem hasDerivAt_logisticCritRatio (z : ℝ) :
    HasDerivAt logisticCritRatio ((-2 * z * Real.sinh z) / (1 + Real.exp z - z) ^ 2) z := by
  have hfun : logisticCritRatio =
      fun t ↦ (2 + Real.exp t + Real.exp (-t)) / (1 + Real.exp t - t) := rfl
  rw [hfun]
  have hnum : HasDerivAt (fun t ↦ 2 + Real.exp t + Real.exp (-t)) (Real.exp z - Real.exp (-z)) z :=
    (((hasDerivAt_const z (2 : ℝ)).fun_add (Real.hasDerivAt_exp z)).fun_add
      ((hasDerivAt_id' z).fun_neg.exp)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t ↦ 1 + Real.exp t - t) (Real.exp z - 1) z := by
    simpa only [zero_add] using
      ((hasDerivAt_const z (1 : ℝ)).fun_add (Real.hasDerivAt_exp z)).fun_sub (hasDerivAt_id' z)
  refine (hnum.fun_div hden (one_add_exp_sub_pos z).ne').congr_deriv ?_
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp [(Real.exp_pos z).ne', (one_add_exp_sub_pos z).ne']; ring

theorem deriv_logisticCritRatio (z : ℝ) :
    deriv logisticCritRatio z = (-2 * z * Real.sinh z) / (1 + Real.exp z - z) ^ 2 :=
  (hasDerivAt_logisticCritRatio z).deriv

theorem strictAntiOn_logisticCritRatio_Ici : StrictAntiOn logisticCritRatio (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun z _ ↦ (hasDerivAt_logisticCritRatio z).continuousAt.continuousWithinAt) fun z hz ↦ by
      simp only [interior_Ici, mem_Ioi] at hz; rw [deriv_logisticCritRatio z]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (Real.sinh_pos_iff.mpr hz))
        (sq_pos_of_pos (one_add_exp_sub_pos z))

theorem strictAntiOn_logisticCritRatio_Iic : StrictAntiOn logisticCritRatio (Iic 0) :=
  strictAntiOn_of_deriv_neg (convex_Iic 0)
    (fun z _ ↦ (hasDerivAt_logisticCritRatio z).continuousAt.continuousWithinAt) fun z hz ↦ by
      simp only [interior_Iic, mem_Iio] at hz; rw [deriv_logisticCritRatio z]
      have hsinh : Real.sinh z < 0 := by
        rw [Real.sinh_eq]
        linarith [Real.exp_lt_one_iff.mpr hz, Real.one_lt_exp_iff.mpr (neg_pos.mpr hz)]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hsinh)
        (sq_pos_of_pos (one_add_exp_sub_pos z))

/-- **Bistable range widening**: for fixed `θ > 0`, as steepness `λ > 2 / θ` increases,
`α_low(λ)` strictly decreases to `θ` while `α_high(λ)` strictly increases to `+∞`. -/
theorem logisticCritAlpha_widening {theta : ℝ} (htheta : 0 < theta) {z₁ z₂ : ℝ → ℝ}
    (hz₁ : ∀ lam ∈ Ioi (2 / theta), z₁ lam < 0 ∧ 1 + Real.exp (z₁ lam) - z₁ lam = lam * theta)
    (hz₂ : ∀ lam ∈ Ioi (2 / theta), 0 < z₂ lam ∧ 1 + Real.exp (z₂ lam) - z₂ lam = lam * theta) :
    StrictAntiOn (fun lam ↦ logisticCritAlpha theta (z₂ lam)) (Ioi (2 / theta)) ∧
      StrictMonoOn (fun lam ↦ logisticCritAlpha theta (z₁ lam)) (Ioi (2 / theta)) ∧
      Tendsto (fun lam ↦ logisticCritAlpha theta (z₂ lam)) atTop (𝓝 theta) ∧
      Tendsto (fun lam ↦ logisticCritAlpha theta (z₁ lam)) atTop atTop := by
  have hz₂_mono : StrictMonoOn z₂ (Ioi (2 / theta)) := fun a ha b hb hab ↦ by
    obtain ⟨ha0, ha_eq⟩ := hz₂ a ha; obtain ⟨hb0, hb_eq⟩ := hz₂ b hb; by_contra hle
    have hge := expLogitG_strictMonoOn_Ici.monotoneOn hb0.le ha0.le (not_lt.mp hle)
    change expLogitG (z₂ a) = a * theta at ha_eq; change expLogitG (z₂ b) = b * theta at hb_eq
    linarith [mul_lt_mul_of_pos_right hab htheta]
  have hz₁_anti : StrictAntiOn z₁ (Ioi (2 / theta)) := fun a ha b hb hab ↦ by
    obtain ⟨ha0, ha_eq⟩ := hz₁ a ha; obtain ⟨hb0, hb_eq⟩ := hz₁ b hb; by_contra hle
    have hge := expLogitG_strictAntiOn_Iic.antitoneOn ha0.le hb0.le (not_lt.mp hle)
    change expLogitG (z₁ a) = a * theta at ha_eq; change expLogitG (z₁ b) = b * theta at hb_eq
    linarith [mul_lt_mul_of_pos_right hab htheta]
  have hz₂_top : Tendsto z₂ atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    refine ⟨max (2 / theta + 1) (expLogitG (max M 0) / theta + 1), fun lam hlam ↦ ?_⟩
    obtain ⟨hz0, hz_eq⟩ :=
      hz₂ lam ((lt_add_one (2 / theta)).trans_le ((le_max_left _ _).trans hlam))
    have hmul := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlam) htheta.le
    rw [add_mul, div_mul_cancel₀ _ htheta.ne', one_mul] at hmul
    have hlt_g : expLogitG (max M 0) < expLogitG (z₂ lam) :=
      (by linarith : expLogitG (max M 0) < lam * theta).trans_eq hz_eq.symm
    refine (le_max_left M 0).trans (le_of_not_gt fun hnot ↦ ?_)
    exact (expLogitG_strictMonoOn_Ici.monotoneOn hz0.le (le_max_right M 0) hnot.le).not_gt hlt_g
  have hrat_one : Tendsto logisticCritRatio atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id) :
        Tendsto (fun z : ℝ ↦ (1 : ℝ) + 6 / z) atTop (𝓝 (1 + 0))))
      (eventually_ge_atTop (1 : ℝ) |>.mono fun z _ ↦ by
        rw [logisticCritRatio_def, one_le_div (one_add_exp_sub_pos z)]
        linarith [Real.exp_pos (-z)])
      (eventually_ge_atTop (1 : ℝ) |>.mono fun z hz ↦ ?_)
    have hden := one_add_exp_sub_pos z
    have hsum := one_add_sq_div_two_le_exp (by linarith : (0 : ℝ) ≤ z)
    have he_neg : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsub : logisticCritRatio z - 1 = (1 + z + Real.exp (-z)) / (1 + Real.exp z - z) := by
      rw [logisticCritRatio_def, div_sub_one hden.ne']; ring_nf
    have hdiv : (1 + z + Real.exp (-z)) / (1 + Real.exp z - z) ≤ (3 * z) / (z ^ 2 / 2) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
    rw [show (3 * z) / (z ^ 2 / 2) = 6 / z by field_simp [show z ≠ 0 by linarith]; ring] at hdiv
    linarith
  have htend₂ : Tendsto (fun lam ↦ logisticCritAlpha theta (z₂ lam)) atTop (𝓝 theta) := by
    simpa [logisticCritAlpha_def] using (hrat_one.comp hz₂_top).const_mul theta
  have htend₁ : Tendsto (fun lam ↦ logisticCritAlpha theta (z₁ lam)) atTop atTop := by
    refine tendsto_atTop_mono' atTop
      (eventually_ge_atTop (max (3 / theta) (4 / theta)) |>.mono fun lam hlam ↦ ?_)
      (tendsto_id.const_mul_atTop (by positivity : 0 < theta ^ 2 / 8))
    obtain ⟨hz0, hz_eq⟩ := hz₁ lam
      ((div_lt_div_of_pos_right (by norm_num) htheta).trans_le ((le_max_left _ _).trans hlam))
    have hlt4 : 4 ≤ lam * theta := (div_le_iff₀ htheta).mp ((le_max_right _ _).trans hlam)
    have he1 : Real.exp (z₁ lam) ≤ 1 := Real.exp_le_one_iff.mpr hz0.le
    have hsum := one_add_sq_div_two_le_exp (by linarith : 0 ≤ -z₁ lam)
    have hexp_neg : (lam * theta) ^ 2 / 8 ≤ Real.exp (-z₁ lam) := by
      have hsq : (lam * theta / 2) ^ 2 / 2 ≤ (-z₁ lam) ^ 2 / 2 := by nlinarith
      nlinarith
    dsimp only [id_eq]; rw [logisticCritAlpha_def, logisticCritRatio_def, hz_eq]
    have hrat_lo :
        lam * theta / 8 ≤ (2 + Real.exp (z₁ lam) + Real.exp (-z₁ lam)) / (lam * theta) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [Real.exp_pos (z₁ lam)]
    exact (by ring : theta ^ 2 / 8 * lam = theta * (lam * theta / 8)) ▸
      mul_le_mul_of_nonneg_left hrat_lo htheta.le
  exact ⟨fun a ha b hb hab ↦ mul_lt_mul_of_pos_left (strictAntiOn_logisticCritRatio_Ici
      (hz₂ a ha).1.le (hz₂ b hb).1.le (hz₂_mono ha hb hab)) htheta,
    fun a ha b hb hab ↦ mul_lt_mul_of_pos_left (strictAntiOn_logisticCritRatio_Iic
      (hz₁ b hb).1.le (hz₁ a ha).1.le (hz₁_anti ha hb hab)) htheta,
    htend₂, htend₁⟩

/-- **Theorem 3.1(iii) positive-root asymptotic**: for fixed `θ > 0`, the positive root `z₊(λ)` of
`1 + exp z - z = λ * θ` satisfies `z₊(λ) - log (λ * θ - 1) → 0` as `λ → ∞`. -/
theorem tendsto_logisticCritRoot_pos_sub_log {theta : ℝ} (htheta : 0 < theta) {z₂ : ℝ → ℝ}
    (hz₂ : ∀ lam ∈ Ioi (2 / theta), 0 < z₂ lam ∧ 1 + Real.exp (z₂ lam) - z₂ lam = lam * theta) :
    Tendsto (fun lam ↦ z₂ lam - Real.log (lam * theta - 1)) atTop (𝓝 0) := by
  have hu_top : Tendsto (fun lam ↦ lam * theta - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨(M + 1) / theta, fun lam hlam ↦ by
      have := mul_le_mul_of_nonneg_right hlam htheta.le
      rw [div_mul_cancel₀ _ htheta.ne'] at this; linarith⟩
  have hsqrt_zero : Tendsto (fun lam ↦ Real.sqrt (2 / (lam * theta - 1))) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]; exact (tendsto_const_nhds.div_atTop hu_top).sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_zero ?_ ?_
  · refine (eventually_gt_atTop (2 / theta)).mono fun lam hlam ↦ ?_
    obtain ⟨hz0, hz_eq⟩ := hz₂ lam hlam
    have hu_pos : 0 < lam * theta - 1 := by linarith [(div_lt_iff₀ htheta).mp hlam]
    have hlog := Real.log_le_log hu_pos (by linarith : lam * theta - 1 ≤ Real.exp (z₂ lam))
    rw [Real.log_exp] at hlog; linarith
  · refine (eventually_gt_atTop (2 / theta)).mono fun lam hlam ↦ ?_
    obtain ⟨hz0, hz_eq⟩ := hz₂ lam hlam
    set u := lam * theta - 1
    have hu_pos : 0 < u := by dsimp [u]; linarith [(div_lt_iff₀ htheta).mp hlam]
    have hexp_eq : Real.exp (z₂ lam) = u + z₂ lam := by dsimp [u]; linarith
    have hlog_z : z₂ lam = Real.log (u + z₂ lam) := by rw [← hexp_eq, Real.log_exp]
    have hsub_eq : z₂ lam - Real.log u = Real.log ((u + z₂ lam) / u) := by
      conv_lhs => rw [hlog_z]
      exact (Real.log_div (by linarith) hu_pos.ne').symm
    have hlog_le : z₂ lam - Real.log u ≤ z₂ lam / u := by
      rw [hsub_eq]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (show 0 < u + z₂ lam by linarith) hu_pos)
      have h2 : (u + z₂ lam) / u - 1 = z₂ lam / u := by field_simp [hu_pos.ne']; ring
      linarith
    have hsq : z₂ lam ^ 2 ≤ 2 * u := by linarith [one_add_sq_div_two_le_exp hz0.le]
    have hdiv_sq : (z₂ lam / u) ^ 2 ≤ 2 / u := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hu_pos) hu_pos]; nlinarith
    exact hlog_le.trans
      ((Real.sqrt_sq (div_nonneg hz0.le hu_pos.le)).symm ▸ Real.sqrt_le_sqrt hdiv_sq)

/-- **Theorem 3.1(iii) upper-threshold asymptotic**: for fixed `θ > 0`, the upper critical
amplification satisfies `α_upper(λ) / (exp (λ * θ - 1) / λ) → 1` as `λ → ∞`. -/
theorem tendsto_logisticCritAlpha_upper_asymptotic {theta : ℝ} (htheta : 0 < theta) {z₁ : ℝ → ℝ}
    (hz₁ : ∀ lam ∈ Ioi (2 / theta), z₁ lam < 0 ∧ 1 + Real.exp (z₁ lam) - z₁ lam = lam * theta) :
    Tendsto (fun lam ↦ logisticCritAlpha theta (z₁ lam) / (Real.exp (lam * theta - 1) / lam))
      atTop (𝓝 1) := by
  have hz₁_bot : Tendsto z₁ atTop atBot := tendsto_atTop_atBot.mpr fun M ↦
    ⟨max (2 / theta + 1) ((2 - M) / theta), fun lam hlam ↦ by
      obtain ⟨hz0, hz_eq⟩ := hz₁ lam
        ((lt_add_one (2 / theta)).trans_le ((le_max_left _ _).trans hlam))
      have he1 : Real.exp (z₁ lam) ≤ 1 := Real.exp_le_one_iff.mpr hz0.le
      have hmul := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlam) htheta.le
      rw [div_mul_cancel₀ _ htheta.ne'] at hmul; linarith⟩
  have hexp_z₁ : Tendsto (fun lam ↦ Real.exp (z₁ lam)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hz₁_bot
  have hu_top : Tendsto (fun lam ↦ Real.exp (lam * theta - 1)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨(M + 1) / theta,
      fun lam hlam ↦ by
        have := mul_le_mul_of_nonneg_right hlam htheta.le
        rw [div_mul_cancel₀ _ htheta.ne'] at this; linarith⟩)
  have ht1 : Tendsto (fun lam ↦ (2 + Real.exp (z₁ lam)) / Real.exp (lam * theta - 1))
      atTop (𝓝 0) :=
    (tendsto_const_nhds.add hexp_z₁).div_atTop hu_top
  have hneg : Tendsto (fun lam ↦ -Real.exp (z₁ lam)) atTop (𝓝 0) := by
    simpa only [neg_zero] using hexp_z₁.neg
  have ht2 : Tendsto (fun lam ↦ Real.exp (-Real.exp (z₁ lam))) atTop (𝓝 1) :=
    (Real.continuous_exp.tendsto' 0 1 Real.exp_zero).comp hneg
  have hsum : Tendsto (fun lam ↦
      (2 + Real.exp (z₁ lam)) / Real.exp (lam * theta - 1) + Real.exp (-Real.exp (z₁ lam)))
      atTop (𝓝 (0 + 1)) := ht1.add ht2
  rw [zero_add] at hsum
  refine hsum.congr' ((eventually_gt_atTop (2 / theta)).mono fun lam hlam ↦ ?_)
  obtain ⟨_, hz_eq⟩ := hz₁ lam hlam
  have hlam0 : 0 < lam := (div_pos (by norm_num) htheta).trans hlam
  have hα : logisticCritAlpha theta (z₁ lam) =
      (2 + Real.exp (z₁ lam) + Real.exp (-(z₁ lam))) / lam := by
    rw [logisticCritAlpha_def, logisticCritRatio_def, hz_eq]
    field_simp [htheta.ne', hlam0.ne']
  have hexp_sub : Real.exp (-(z₁ lam)) / Real.exp (lam * theta - 1) =
      Real.exp (-Real.exp (z₁ lam)) := by
    rw [← Real.exp_sub, show -(z₁ lam) - (lam * theta - 1) = -Real.exp (z₁ lam) by linarith]
  dsimp only; symm; rw [hα, div_div_div_cancel_right₀ hlam0.ne', add_div, hexp_sub]

private noncomputable def logisticCritRootPair (lt : ℝ) : ℝ × ℝ :=
  if h : 2 < lt then
    let hEx := existsUnique_logisticCritRoots h
    (hEx.choose, hEx.choose_spec.choose)
  else (0, 0)

private lemma logisticCritRootPair_spec {lt : ℝ} (hlt : 2 < lt) :
    let p := logisticCritRootPair lt
    p.1 < 0 ∧ 0 < p.2 ∧
      1 + Real.exp p.1 - p.1 = lt ∧ 1 + Real.exp p.2 - p.2 = lt ∧
      (∀ z : ℝ, 1 + Real.exp z - z = lt → z = p.1 ∨ z = p.2) := by
  have hdef : logisticCritRootPair lt =
      ((existsUnique_logisticCritRoots hlt).choose,
        (existsUnique_logisticCritRoots hlt).choose_spec.choose) := by
    dsimp [logisticCritRootPair]; split_ifs with h'
    · rfl
    · exact absurd hlt h'
  have hspec := (existsUnique_logisticCritRoots hlt).choose_spec.choose_spec
  dsimp only; rw [hdef]
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, fun z hz ↦ ?_⟩
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · exact Or.inl (hspec.2.2.2.2.1 z hneg hz)
  · exfalso; norm_num at hz; linarith
  · exact Or.inr (hspec.2.2.2.2.2.1 z hpos hz)

/-- **Theorem 3.1 (`thm:bistability`)**: complete saddle-node characterization, root-count
trichotomy (with sharp degenerate cusp `α = 2 * θ` at `λ * θ = 2`), bistability interval
`(α_lower, α_upper)`, and asymptotic widening as `λ → ∞` with `θ > 0` fixed. -/
theorem thm_bistability {theta lam : ℝ} (htheta : 0 < theta) (hlam : 0 < lam) :
    (∀ alpha x : ℝ,
      (x = alpha * logisticPos theta lam x ∧ 1 = alpha * deriv (logisticPos theta lam) x) ↔
        let z := lam * (x - theta)
        Real.exp z - z = lam * theta - 1 ∧
          alpha = (1 + Real.exp z) * (1 + Real.exp (-z)) / lam ∧
          alpha = (2 + Real.exp z + Real.exp (-z)) / lam) ∧
    ((lam * theta < 2 → ∀ z : ℝ, Real.exp z - z ≠ lam * theta - 1) ∧
      (lam * theta = 2 →
        (∀ z : ℝ, Real.exp z - z = lam * theta - 1 ↔ z = 0) ∧
        deriv (fun z : ℝ ↦ Real.exp z - z) 0 = 0 ∧
        logisticCritAlpha theta 0 = 2 * theta ∧
        (2 + Real.exp 0 + Real.exp (-0)) / lam = 2 * theta) ∧
      (2 < lam * theta →
        ∃ z_neg z_pos : ℝ, z_neg < 0 ∧ 0 < z_pos ∧
          Real.exp z_neg - z_neg = lam * theta - 1 ∧
          Real.exp z_pos - z_pos = lam * theta - 1 ∧
          (∀ z : ℝ, Real.exp z - z = lam * theta - 1 → z = z_neg ∨ z = z_pos) ∧
          logisticCritAlpha theta z_pos < logisticCritAlpha theta z_neg ∧
          (∀ α, 0 < α → α < logisticCritAlpha theta z_pos →
            ∃! x, x = α * logisticPos theta lam x) ∧
          (∀ α ∈ Ioo (logisticCritAlpha theta z_pos) (logisticCritAlpha theta z_neg),
            ∃ x_low x_mid x_high : ℝ, 0 < x_low ∧ x_low < x_mid ∧ x_mid < x_high ∧
              x_low = α * logisticPos theta lam x_low ∧
              x_mid = α * logisticPos theta lam x_mid ∧
              x_high = α * logisticPos theta lam x_high ∧
              (∀ x, x = α * logisticPos theta lam x → x = x_low ∨ x = x_mid ∨ x = x_high)) ∧
          (∀ α, logisticCritAlpha theta z_neg < α →
            ∃! x, x = α * logisticPos theta lam x))) ∧
    (∃ z_neg z_pos : ℝ → ℝ,
      (∀ lam' ∈ Ioi (2 / theta),
        z_neg lam' < 0 ∧ 0 < z_pos lam' ∧
        Real.exp (z_neg lam') - z_neg lam' = lam' * theta - 1 ∧
        Real.exp (z_pos lam') - z_pos lam' = lam' * theta - 1 ∧
        (∀ z : ℝ, Real.exp z - z = lam' * theta - 1 → z = z_neg lam' ∨ z = z_pos lam')) ∧
      StrictAntiOn (fun lam' ↦ logisticCritAlpha theta (z_pos lam')) (Ioi (2 / theta)) ∧
      StrictMonoOn (fun lam' ↦ logisticCritAlpha theta (z_neg lam')) (Ioi (2 / theta)) ∧
      Tendsto (fun lam' ↦ z_pos lam' - Real.log (lam' * theta - 1)) atTop (𝓝 0) ∧
      Tendsto (fun lam' ↦ logisticCritAlpha theta (z_pos lam')) atTop (𝓝 theta) ∧
      Tendsto (fun lam' ↦
        logisticCritAlpha theta (z_neg lam') / (Real.exp (lam' * theta - 1) / lam'))
        atTop (𝓝 1) ∧
      Tendsto (fun lam' ↦ logisticCritAlpha theta (z_neg lam')) atTop atTop) := by
  have htri := logistic_saddleNode_root_trichotomy htheta hlam
  refine ⟨fun _ _ ↦ logistic_tangency_canonical_iff htheta hlam,
    ⟨htri.1, fun heq ↦ ?_, fun hlt ↦ ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3, _, h5⟩ := htri.2.1 heq
    exact ⟨h1, h2, h3, h5⟩
  · obtain ⟨z_neg, z_pos, hz_neg, hz_pos, hz_neg_eq, hz_pos_eq, huniq, hα_lt⟩ := htri.2.2 hlt
    obtain ⟨w₁, w₂, hw₁, hw₂, hw₁_eq, hw₂_eq, _, hlo, hbis, hhi⟩ :=
      logistic_bistability_trichotomy htheta hlam hlt
    have hw₁' : w₁ = z_neg := (huniq w₁ (by linarith)).elim id fun h ↦ by linarith
    have hw₂' : w₂ = z_pos := (huniq w₂ (by linarith)).elim (fun h ↦ by linarith) id
    rw [hw₂'] at hlo; rw [hw₁', hw₂'] at hbis; rw [hw₁'] at hhi
    exact ⟨z_neg, z_pos, hz_neg, hz_pos, hz_neg_eq, hz_pos_eq, huniq, hα_lt,
      fun α h0 hlt' ↦ (hlo α h0 hlt').1, fun α hα ↦ hbis α hα.1 hα.2,
      fun α hgt' ↦ (hhi α hgt').1⟩
  · let z_neg : ℝ → ℝ := fun lam' ↦ (logisticCritRootPair (lam' * theta)).1
    let z_pos : ℝ → ℝ := fun lam' ↦ (logisticCritRootPair (lam' * theta)).2
    have hz_neg : ∀ lam' ∈ Ioi (2 / theta),
        z_neg lam' < 0 ∧ 1 + Real.exp (z_neg lam') - z_neg lam' = lam' * theta := fun lam' hlam' ↦
      let h := logisticCritRootPair_spec ((div_lt_iff₀ htheta).mp hlam'); ⟨h.1, h.2.2.1⟩
    have hz_pos : ∀ lam' ∈ Ioi (2 / theta),
        0 < z_pos lam' ∧ 1 + Real.exp (z_pos lam') - z_pos lam' = lam' * theta := fun lam' hlam' ↦
      let h := logisticCritRootPair_spec ((div_lt_iff₀ htheta).mp hlam'); ⟨h.2.1, h.2.2.2.1⟩
    obtain ⟨hanti, hmono, hlow, htop⟩ := logisticCritAlpha_widening htheta hz_neg hz_pos
    refine ⟨z_neg, z_pos, fun lam' hlam' ↦ ?_, hanti, hmono,
      tendsto_logisticCritRoot_pos_sub_log htheta hz_pos, hlow,
      tendsto_logisticCritAlpha_upper_asymptotic htheta hz_neg, htop⟩
    have hs := logisticCritRootPair_spec ((div_lt_iff₀ htheta).mp hlam')
    exact ⟨hs.1, hs.2.1, by linarith [hs.2.2.1], by linarith [hs.2.2.2.1],
      fun z hz ↦ hs.2.2.2.2 z (by linarith)⟩

private lemma pos_of_continuous_ne_zero_on_interval {g : ℝ → ℝ} (hg : Continuous g)
    {S : Set ℝ} (hS : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → Icc a b ⊆ S)
    (hne : ∀ x ∈ S, g x ≠ 0) {p : ℝ} (hp : p ∈ S) (hgp : 0 < g p) :
    ∀ x ∈ S, 0 < g x := by
  intro x hx
  by_contra hle
  have hgx : g x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne x hx)
  rcases lt_trichotomy x p with hxp | rfl | hpx
  · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hxp.le hg.continuousOn
      (⟨hgx.le, hgp.le⟩ : (0 : ℝ) ∈ Icc (g x) (g p))
    exact hne c (hS x hx p hp hxp.le hc_mem) hc0
  · linarith
  · obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hpx.le hg.continuousOn
      (⟨hgx.le, hgp.le⟩ : (0 : ℝ) ∈ Icc (g x) (g p))
    exact hne c (hS p hp x hx hpx.le hc_mem) hc0

private lemma deriv_nonpos_of_Ioo_nonpos_right {g : ℝ → ℝ} {a b g' : ℝ} (hab : a < b)
    (hg0 : g a = 0) (hg_deriv : HasDerivAt g g' a) (hle : ∀ x ∈ Ioo a b, g x ≤ 0) :
    g' ≤ 0 := by
  by_contra hlt
  have hpos : 0 < g' := lt_of_not_ge hlt
  have hball := (hasDerivAt_iff_tendsto_slope.mp hg_deriv).eventually
    (Metric.ball_mem_nhds g' hpos)
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hball
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hV
  set y := a + min (δ / 2) ((b - a) / 2)
  have hmin : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
  have hy_mem : y ∈ Ioo a b := ⟨by linarith, by linarith [min_le_right (δ / 2) ((b - a) / 2)]⟩
  have hy_ball : y ∈ Metric.ball a δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy_mem.1)]
    linarith [min_le_left (δ / 2) ((b - a) / 2)]
  have hdist : dist (slope g a y) g' < g' :=
    Metric.mem_ball.mp (hsub ⟨hδball hy_ball, hy_mem.1.ne'⟩)
  rw [Real.dist_eq, abs_lt, slope_def_field, hg0, sub_zero] at hdist
  have hnonpos : g y / (y - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hle y hy_mem)
    (sub_pos.mpr hy_mem.1).le
  linarith

private lemma deriv_nonneg_of_Ioo_nonpos_left {g : ℝ → ℝ} {a b g' : ℝ} (hab : a < b)
    (hg0 : g b = 0) (hg_deriv : HasDerivAt g g' b) (hle : ∀ x ∈ Ioo a b, g x ≤ 0) :
    0 ≤ g' := by
  by_contra hlt
  have hneg : g' < 0 := lt_of_not_ge hlt
  have hball := (hasDerivAt_iff_tendsto_slope.mp hg_deriv).eventually
    (Metric.ball_mem_nhds g' (neg_pos.mpr hneg))
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hball
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hV
  set y := b - min (δ / 2) ((b - a) / 2)
  have hmin : 0 < min (δ / 2) ((b - a) / 2) := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
  have hy_mem : y ∈ Ioo a b := ⟨by linarith [min_le_right (δ / 2) ((b - a) / 2)], by linarith⟩
  have hy_ball : y ∈ Metric.ball b δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy_mem.2)]
    linarith [min_le_left (δ / 2) ((b - a) / 2)]
  have hdist : dist (slope g b y) g' < -g' :=
    Metric.mem_ball.mp (hsub ⟨hδball hy_ball, hy_mem.2.ne⟩)
  rw [Real.dist_eq, abs_lt, slope_def_field, hg0, sub_zero] at hdist
  have hnonneg : 0 ≤ g y / (y - b) := div_nonneg_of_nonpos (hle y hy_mem) (sub_neg.mpr hy_mem.2).le
  linarith

private lemma deriv_nonpos_of_Ioo_nonneg_left {g : ℝ → ℝ} {a b g' : ℝ} (hab : a < b)
    (hg0 : g b = 0) (hg_deriv : HasDerivAt g g' b) (hge : ∀ x ∈ Ioo a b, 0 ≤ g x) :
    g' ≤ 0 := by
  have h := deriv_nonneg_of_Ioo_nonpos_left (g := fun x ↦ -g x) hab (neg_eq_zero.mpr hg0)
    hg_deriv.neg fun x hx ↦ neg_nonpos.mpr (hge x hx)
  exact neg_nonneg.mp h

private lemma logistic_tangency_crit_mem {theta lam alpha x z₁ z₂ : ℝ}
    (htheta : 0 < theta) (hlam : 0 < lam) (hlt : 2 < lam * theta)
    (hz₁ : z₁ < 0) (hz₁_eq : 1 + Real.exp z₁ - z₁ = lam * theta)
    (hz₂ : 0 < z₂) (hz₂_eq : 1 + Real.exp z₂ - z₂ = lam * theta)
    (hx_eq : x = alpha * logisticPos theta lam x)
    (htan1 : alpha * deriv (logisticPos theta lam) x = 1) :
    alpha = logisticCritAlpha theta z₁ ∨ alpha = logisticCritAlpha theta z₂ := by
  obtain ⟨_, _, _, _, _, _, hu₁_uniq, hu₂_uniq, _, _⟩ := existsUnique_logisticCritRoots hlt
  have htan := (logistic_tangency_iff htheta hlam).mp ⟨hx_eq, htan1.symm⟩
  dsimp only at htan
  set z := lam * (x - theta)
  rcases lt_trichotomy z 0 with hz_neg | hz0 | hz_pos
  · left
    have hz_eq : z = z₁ := (hu₁_uniq z hz_neg (by linarith [htan.1])).trans
      (hu₁_uniq z₁ hz₁ hz₁_eq).symm
    rw [hz_eq] at htan; exact htan.2.1
  · rw [hz0, Real.exp_zero] at htan; linarith
  · right
    have hz_eq : z = z₂ := (hu₂_uniq z hz_pos (by linarith [htan.1])).trans
      (hu₂_uniq z₂ hz₂ hz₂_eq).symm
    rw [hz_eq] at htan; exact htan.2.1

/-- **Monostable equilibrium uniqueness, interval signs, and derivative slope**: when `α > 0`
and either `λ * θ ≤ 2` or `α ∉ [α_lower, α_upper]`, `x = α * f⁺(x)` has a unique equilibrium
`x* ∈ (0, α)`, with `x < α * f⁺(x)` below `x*`, `α * f⁺(x) < x` above `x*`, and
`α * f⁺'(x*) ≤ 1` (strict `< 1` except at the degenerate cusp `λ * θ = 2 ∧ α = 2 * θ`). -/
theorem logistic_monostable_unique_and_signs {theta lam alpha : ℝ}
    (htheta : 0 < theta) (hlam : 0 < lam) (halpha : 0 < alpha)
    (hreg : lam * theta ≤ 2 ∨
      (∃ z₁ z₂ : ℝ, z₁ < 0 ∧ 0 < z₂ ∧
        1 + Real.exp z₁ - z₁ = lam * theta ∧ 1 + Real.exp z₂ - z₂ = lam * theta ∧
        (alpha < logisticCritAlpha theta z₂ ∨ logisticCritAlpha theta z₁ < alpha))) :
    ∃ x_star : ℝ,
      0 < x_star ∧ x_star < alpha ∧
      x_star = alpha * logisticPos theta lam x_star ∧
      (∀ x, x = alpha * logisticPos theta lam x → x = x_star) ∧
      (∀ x < x_star, x < alpha * logisticPos theta lam x) ∧
      (∀ x > x_star, alpha * logisticPos theta lam x < x) ∧
      alpha * deriv (logisticPos theta lam) x_star ≤ 1 ∧
      (alpha * deriv (logisticPos theta lam) x_star = 1 ↔
        lam * theta = 2 ∧ alpha = 2 * theta) := by
  have huniq_ex : ∃! x : ℝ, x = alpha * logisticPos theta lam x := by
    rcases hreg with hle | ⟨z₁, z₂, hz₁, hz₂, hz₁_eq, hz₂_eq, hα⟩
    · exact logistic_unique_eq_of_lam_theta_le_two hlam hle halpha
    · have hlt2 : 2 < lam * theta := by
        have := expLogitG_strictMonoOn_Ici (le_rfl : (0 : ℝ) ∈ Ici 0) hz₂.le hz₂
        dsimp [expLogitG] at this; rw [Real.exp_zero] at this; linarith
      obtain ⟨_, _, _, _, _, _, hu₁_uniq, hu₂_uniq, _, _⟩ := existsUnique_logisticCritRoots hlt2
      obtain ⟨w₁, w₂, hw₁, hw₂, hw₁_eq, hw₂_eq, _, hlo, _, hhi⟩ :=
        logistic_bistability_trichotomy htheta hlam hlt2
      have hw₁' : w₁ = z₁ := (hu₁_uniq w₁ hw₁ hw₁_eq).trans (hu₁_uniq z₁ hz₁ hz₁_eq).symm
      have hw₂' : w₂ = z₂ := (hu₂_uniq w₂ hw₂ hw₂_eq).trans (hu₂_uniq z₂ hz₂ hz₂_eq).symm
      rw [hw₂'] at hlo; rw [hw₁'] at hhi
      exact hα.elim (fun h ↦ (hlo alpha halpha h).1) (fun h ↦ (hhi alpha h).1)
  obtain ⟨x_star, hx_eq, hx_uniq⟩ := huniq_ex
  have hx_pos : 0 < x_star := hx_eq ▸ mul_pos halpha (logisticPos_pos theta lam x_star)
  have hx_lt_α : x_star < alpha :=
    hx_eq ▸ mul_lt_of_lt_one_right halpha (logisticPos_lt_one theta lam x_star)
  let g : ℝ → ℝ := fun x ↦ alpha * logisticPos theta lam x - x
  have hg_cont : Continuous g :=
    (continuous_const.mul (differentiable_logisticPos theta lam).continuous).sub continuous_id
  have hg_ne : ∀ x ≠ x_star, g x ≠ 0 :=
    fun x hx hgx ↦ hx (hx_uniq x (by dsimp [g] at hgx; linarith))
  have hg_lo : ∀ x < x_star, 0 < g x := pos_of_continuous_ne_zero_on_interval (S := Iio x_star)
    hg_cont (fun _ _ _ hb _ _ hc ↦ hc.2.trans_lt hb)
    (fun x hx ↦ hg_ne x (mem_Iio.mp hx).ne) (p := 0) hx_pos
    (by dsimp [g]; linarith [mul_pos halpha (logisticPos_pos theta lam 0)])
  have hg_hi : ∀ x > x_star, 0 < -g x := pos_of_continuous_ne_zero_on_interval
    (g := fun x ↦ -g x) (S := Ioi x_star) hg_cont.neg
    (fun _ ha _ _ _ _ hc ↦ ha.trans_le hc.1)
    (fun x hx h ↦ hg_ne x (mem_Ioi.mp hx).ne' (neg_eq_zero.mp h)) (p := alpha) hx_lt_α
    (by dsimp [g]; linarith [mul_lt_of_lt_one_right halpha (logisticPos_lt_one theta lam alpha)])
  have hg_deriv : HasDerivAt g (alpha * deriv (logisticPos theta lam) x_star - 1) x_star := by
    rw [deriv_logisticPos]
    exact ((hasDerivAt_logisticPos theta lam x_star).const_mul alpha).fun_sub
      (hasDerivAt_id' x_star)
  have hderiv_le : alpha * deriv (logisticPos theta lam) x_star ≤ 1 := by
    have hle := deriv_nonpos_of_Ioo_nonpos_right hx_lt_α (by dsimp [g]; linarith) hg_deriv
      fun x hx ↦ (neg_pos.mp (hg_hi x hx.1)).le
    linarith
  refine ⟨x_star, hx_pos, hx_lt_α, hx_eq, hx_uniq, fun x hx ↦ by linarith [hg_lo x hx],
    fun x hx ↦ by linarith [hg_hi x hx], hderiv_le, ⟨fun hderiv1 ↦ ?_, ?_⟩⟩
  · rcases hreg with hle | ⟨z₁, z₂, hz₁, hz₂, hz₁_eq, hz₂_eq, hα⟩
    · have htan := (logistic_tangency_iff htheta hlam).mp ⟨hx_eq, hderiv1.symm⟩
      dsimp only at htan
      set z := lam * (x_star - theta)
      have hlt2 : lam * theta = 2 := by linarith [Real.add_one_le_exp z, htan.1]
      obtain ⟨huniq_z, _, _, _, hα_cusp⟩ :=
        (logistic_saddleNode_root_trichotomy htheta hlam).2.1 hlt2
      have hz0 : z = 0 := (huniq_z z).mp (by linarith [htan.1])
      refine ⟨hlt2, ?_⟩
      have hcan := ((logistic_tangency_canonical_iff htheta hlam).mp ⟨hx_eq, hderiv1.symm⟩).2.2
      have hz0' : lam * (x_star - theta) = 0 := hz0
      rw [hz0'] at hcan; exact hcan.trans hα_cusp
    · have hlt2 : 2 < lam * theta := by
        have := expLogitG_strictMonoOn_Ici (le_rfl : (0 : ℝ) ∈ Ici 0) hz₂.le hz₂
        dsimp [expLogitG] at this; rw [Real.exp_zero] at this; linarith
      obtain ⟨_, _, _, _, _, _, hu₁_uniq, hu₂_uniq, _, hrat_lt⟩ :=
        existsUnique_logisticCritRoots hlt2
      have hα_lt : logisticCritAlpha theta z₂ < logisticCritAlpha theta z₁ := by
        rw [hu₁_uniq z₁ hz₁ hz₁_eq, hu₂_uniq z₂ hz₂ hz₂_eq]
        exact mul_lt_mul_of_pos_left hrat_lt htheta
      have hmem := logistic_tangency_crit_mem htheta hlam hlt2 hz₁ hz₁_eq hz₂ hz₂_eq hx_eq hderiv1
      rcases hmem with h | h <;> rcases hα with hα | hα <;> linarith
  · rintro ⟨hlt2, hα2⟩
    have hx_θ : x_star = theta :=
      (hx_uniq theta (by dsimp only; rw [logisticPos_at_threshold, hα2]; ring)).symm
    rw [hx_θ, deriv_logisticPos_at_threshold, hα2]
    calc (2 * theta) * (lam / 4) = (lam * theta) / 2 := by ring
      _ = 1 := by rw [hlt2]; norm_num

/-- **Bistable equilibrium ordering, interval signs, and alternating slopes**: when `2 < λ * θ`
and `α ∈ (α_lower, α_upper)`, `x = α * f⁺(x)` has exact equilibria `0 < x_low < x_mid < x_high < α`,
with `x - α * f⁺(x)` strictly negative on `(-∞, x_low)` and `(x_mid, x_high)` and strictly positive
on `(x_low, x_mid)` and `(x_high, ∞)`, and `α * f⁺'(x_low) < 1`, `1 < α * f⁺'(x_mid)`, and
`α * f⁺'(x_high) < 1`. -/
theorem logistic_bistable_three_equilibria_slopes {theta lam alpha z₁ z₂ : ℝ}
    (htheta : 0 < theta) (hlam : 0 < lam) (hlt : 2 < lam * theta)
    (hz₁ : z₁ < 0) (hz₁_eq : 1 + Real.exp z₁ - z₁ = lam * theta)
    (hz₂ : 0 < z₂) (hz₂_eq : 1 + Real.exp z₂ - z₂ = lam * theta)
    (halpha : alpha ∈ Ioo (logisticCritAlpha theta z₂) (logisticCritAlpha theta z₁)) :
    ∃ x_low x_mid x_high : ℝ,
      0 < x_low ∧ x_low < x_mid ∧ x_mid < x_high ∧ x_high < alpha ∧
      x_low = alpha * logisticPos theta lam x_low ∧
      x_mid = alpha * logisticPos theta lam x_mid ∧
      x_high = alpha * logisticPos theta lam x_high ∧
      (∀ x, x = alpha * logisticPos theta lam x → x = x_low ∨ x = x_mid ∨ x = x_high) ∧
      alpha * deriv (logisticPos theta lam) x_low < 1 ∧
      1 < alpha * deriv (logisticPos theta lam) x_mid ∧
      alpha * deriv (logisticPos theta lam) x_high < 1 ∧
      (∀ x < x_low, x - alpha * logisticPos theta lam x < 0) ∧
      (∀ x ∈ Ioo x_low x_mid, 0 < x - alpha * logisticPos theta lam x) ∧
      (∀ x ∈ Ioo x_mid x_high, x - alpha * logisticPos theta lam x < 0) ∧
      (∀ x > x_high, 0 < x - alpha * logisticPos theta lam x) := by
  obtain ⟨_, _, _, _, _, _, hu₁_uniq, hu₂_uniq, _, _⟩ := existsUnique_logisticCritRoots hlt
  obtain ⟨w₁, w₂, hw₁, hw₂, hw₁_eq, hw₂_eq, _, _, htri, _⟩ :=
    logistic_bistability_trichotomy htheta hlam hlt
  have hw₁' : w₁ = z₁ := (hu₁_uniq w₁ hw₁ hw₁_eq).trans (hu₁_uniq z₁ hz₁ hz₁_eq).symm
  have hw₂' : w₂ = z₂ := (hu₂_uniq w₂ hw₂ hw₂_eq).trans (hu₂_uniq z₂ hz₂ hz₂_eq).symm
  rw [hw₁', hw₂'] at htri
  obtain ⟨x_low, x_mid, x_high, hxl0, hxlm, hxmh, hxl_eq, hxm_eq, hxh_eq, huniq⟩ :=
    htri alpha halpha.1 halpha.2
  have halpha0 : 0 < alpha := (logisticCritAlpha_pos htheta z₂).trans halpha.1
  have hxh_lt_α : x_high < alpha :=
    hxh_eq ▸ mul_lt_of_lt_one_right halpha0 (logisticPos_lt_one theta lam x_high)
  let g : ℝ → ℝ := fun x ↦ alpha * logisticPos theta lam x - x
  have hg_cont : Continuous g :=
    (continuous_const.mul (differentiable_logisticPos theta lam).continuous).sub continuous_id
  let x_c1 := theta + z₁ / lam; let x_c2 := theta + z₂ / lam
  have hx_c1_pos : 0 < x_c1 := by
    have hmul : lam * x_c1 = 1 + Real.exp z₁ := by
      dsimp [x_c1]; field_simp [hlam.ne']; linarith
    nlinarith [Real.exp_pos z₁]
  have hx_c1_c2 : x_c1 < x_c2 := by
    dsimp [x_c1, x_c2]; linarith [div_lt_div_of_pos_right (hz₁.trans hz₂) hlam]
  have hxc1_eq : x_c1 = logisticCritAlpha theta z₁ * logisticPos theta lam x_c1 :=
    (logisticRatio_eq_iff theta lam (logisticCritAlpha theta z₁) x_c1).mpr
      (logisticRatio_at_crit htheta hlam hz₁_eq)
  have hxc2_eq : x_c2 = logisticCritAlpha theta z₂ * logisticPos theta lam x_c2 :=
    (logisticRatio_eq_iff theta lam (logisticCritAlpha theta z₂) x_c2).mpr
      (logisticRatio_at_crit htheta hlam hz₂_eq)
  have hg_c1 : g x_c1 < 0 := by
    have hlt' := mul_lt_mul_of_pos_right halpha.2 (logisticPos_pos theta lam x_c1)
    dsimp [g]; linarith
  have hg_c2 : 0 < g x_c2 := by
    have hlt' := mul_lt_mul_of_pos_right halpha.1 (logisticPos_pos theta lam x_c2)
    dsimp [g]; linarith
  have hx_c2_lt_α : x_c2 < alpha := by
    have h1 := mul_lt_of_lt_one_right halpha0 (logisticPos_lt_one theta lam x_c2)
    dsimp [g] at hg_c2; linarith
  have hg0 : 0 < g 0 := by dsimp [g]; linarith [mul_pos halpha0 (logisticPos_pos theta lam 0)]
  have hgα : g alpha < 0 := by
    dsimp [g]; linarith [mul_lt_of_lt_one_right halpha0 (logisticPos_lt_one theta lam alpha)]
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc' hx_c1_pos.le hg_cont.continuousOn
    (⟨hg_c1.le, hg0.le⟩ : (0 : ℝ) ∈ Icc (g x_c1) (g 0))
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc hx_c1_c2.le hg_cont.continuousOn
    (⟨hg_c1.le, hg_c2.le⟩ : (0 : ℝ) ∈ Icc (g x_c1) (g x_c2))
  obtain ⟨r₃, hr₃_mem, hr₃_eq⟩ := intermediate_value_Icc' hx_c2_lt_α.le hg_cont.continuousOn
    (⟨hgα.le, hg_c2.le⟩ : (0 : ℝ) ∈ Icc (g alpha) (g x_c2))
  have hr₁_lt : r₁ < x_c1 := lt_of_le_of_ne hr₁_mem.2 fun h ↦ by rw [h] at hr₁_eq; linarith
  have hr₂_gt : x_c1 < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h ↦ by rw [← h] at hr₂_eq; linarith
  have hr₂_lt : r₂ < x_c2 := lt_of_le_of_ne hr₂_mem.2 fun h ↦ by rw [h] at hr₂_eq; linarith
  have hr₃_gt : x_c2 < r₃ := lt_of_le_of_ne hr₃_mem.1 fun h ↦ by rw [← h] at hr₃_eq; linarith
  have hr123 : r₁ = x_low ∧ r₂ = x_mid ∧ r₃ = x_high := by
    have h1 := huniq r₁ (by dsimp [g] at hr₁_eq; linarith)
    have h2 := huniq r₂ (by dsimp [g] at hr₂_eq; linarith)
    have h3 := huniq r₃ (by dsimp [g] at hr₃_eq; linarith)
    rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2 <;> rcases h3 with e3 | e3 | e3
    all_goals first | linarith | exact ⟨e1, e2, e3⟩
  have hxc1_mem : x_c1 ∈ Ioo x_low x_mid := ⟨hr123.1 ▸ hr₁_lt, hr123.2.1 ▸ hr₂_gt⟩
  have hxc2_mem : x_c2 ∈ Ioo x_mid x_high := ⟨hr123.2.1 ▸ hr₂_lt, hr123.2.2 ▸ hr₃_gt⟩
  have hgz : ∀ x, g x = 0 → x = x_low ∨ x = x_mid ∨ x = x_high :=
    fun x hgx ↦ huniq x (by dsimp [g] at hgx; linarith)
  have hsign1 : ∀ x < x_low, 0 < g x := pos_of_continuous_ne_zero_on_interval (S := Iio x_low)
    hg_cont (fun _ _ _ hb _ _ hc ↦ hc.2.trans_lt hb)
    (fun x hx hgx ↦ by rcases hgz x hgx with h | h | h <;> linarith [mem_Iio.mp hx])
    (p := 0) hxl0 hg0
  have hsign2 : ∀ x ∈ Ioo x_low x_mid, 0 < -g x := pos_of_continuous_ne_zero_on_interval
    (g := fun x ↦ -g x) (S := Ioo x_low x_mid) hg_cont.neg
    (fun _ ha _ hb _ _ hc ↦ ⟨ha.1.trans_le hc.1, hc.2.trans_lt hb.2⟩)
    (fun x hx h ↦ by
      rcases hgz x (neg_eq_zero.mp h) with e | e | e <;> linarith [hx.1, hx.2])
    (p := x_c1) hxc1_mem (neg_pos.mpr hg_c1)
  have hsign3 : ∀ x ∈ Ioo x_mid x_high, 0 < g x := pos_of_continuous_ne_zero_on_interval
    (S := Ioo x_mid x_high) hg_cont
    (fun _ ha _ hb _ _ hc ↦ ⟨ha.1.trans_le hc.1, hc.2.trans_lt hb.2⟩)
    (fun x hx hgx ↦ by rcases hgz x hgx with e | e | e <;> linarith [hx.1, hx.2])
    (p := x_c2) hxc2_mem hg_c2
  have hsign4 : ∀ x > x_high, 0 < -g x := pos_of_continuous_ne_zero_on_interval
    (g := fun x ↦ -g x) (S := Ioi x_high) hg_cont.neg
    (fun _ ha _ _ _ _ hc ↦ ha.trans_le hc.1)
    (fun x hx h ↦ by
      rcases hgz x (neg_eq_zero.mp h) with e | e | e <;> linarith [mem_Ioi.mp hx])
    (p := alpha) hxh_lt_α (neg_pos.mpr hgα)
  have hg_deriv : ∀ x, HasDerivAt g (alpha * deriv (logisticPos theta lam) x - 1) x := fun x ↦ by
    rw [deriv_logisticPos]
    exact ((hasDerivAt_logisticPos theta lam x).const_mul alpha).fun_sub (hasDerivAt_id' x)
  have hslope_ne : ∀ x, x = alpha * logisticPos theta lam x →
      alpha * deriv (logisticPos theta lam) x ≠ 1 := fun x hx_eq htan1 ↦ by
    rcases logistic_tangency_crit_mem htheta hlam hlt hz₁ hz₁_eq hz₂ hz₂_eq hx_eq htan1 with h | h
    · linarith [halpha.2]
    · linarith [halpha.1]
  have hlow_le : alpha * deriv (logisticPos theta lam) x_low ≤ 1 := by
    have := deriv_nonpos_of_Ioo_nonpos_right hxlm (by dsimp [g]; linarith) (hg_deriv x_low)
      fun x hx ↦ (neg_pos.mp (hsign2 x hx)).le
    linarith
  have hmid_ge : 1 ≤ alpha * deriv (logisticPos theta lam) x_mid := by
    have := deriv_nonneg_of_Ioo_nonpos_left hxlm (by dsimp [g]; linarith) (hg_deriv x_mid)
      fun x hx ↦ (neg_pos.mp (hsign2 x hx)).le
    linarith
  have hhigh_le : alpha * deriv (logisticPos theta lam) x_high ≤ 1 := by
    have := deriv_nonpos_of_Ioo_nonneg_left hxmh (by dsimp [g]; linarith) (hg_deriv x_high)
      fun x hx ↦ (hsign3 x hx).le
    linarith
  refine ⟨x_low, x_mid, x_high, hxl0, hxlm, hxmh, hxh_lt_α, hxl_eq, hxm_eq, hxh_eq, huniq,
    lt_of_le_of_ne hlow_le (hslope_ne x_low hxl_eq),
    lt_of_le_of_ne hmid_ge (hslope_ne x_mid hxm_eq).symm,
    lt_of_le_of_ne hhigh_le (hslope_ne x_high hxh_eq),
    fun x hx ↦ by dsimp [g] at hsign1; linarith [hsign1 x hx],
    fun x hx ↦ by dsimp [g] at hsign2; linarith [hsign2 x hx],
    fun x hx ↦ by dsimp [g] at hsign3; linarith [hsign3 x hx],
    fun x hx ↦ by dsimp [g] at hsign4; linarith [hsign4 x hx]⟩

private lemma taylor4_le_exp {r : ℝ} (hr : 0 ≤ r) :
    1 + r + r ^ 2 / 2 + r ^ 3 / 6 ≤ Real.exp r := by
  have h := Real.sum_le_exp_of_nonneg hr 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h; linarith

private lemma exp_le_taylor4 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 * 5 / 96 := by
  have h := Real.exp_bound' hr0 hr1 (by norm_num : 0 < 4)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h; linarith

private lemma exp_nat_eq (m : ℕ) : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
  rw [← Real.exp_nat_mul, mul_one]

private lemma add_inv_strictMonoOn : StrictMonoOn (fun u : ℝ ↦ u + u⁻¹) (Ici 1) :=
  fun a ha b hb hab ↦ by
    have ha1 : 1 ≤ a := ha; have hb1 : 1 ≤ b := hb
    have hdiff : b + b⁻¹ - (a + a⁻¹) = (b - a) * (a * b - 1) / (a * b) := by
      field_simp [show a ≠ 0 by linarith, show b ≠ 0 by linarith]; ring
    have hpos : 0 < (b - a) * (a * b - 1) / (a * b) :=
      div_pos (mul_pos (by linarith) (by nlinarith)) (mul_pos (by linarith) (by linarith))
    linarith

private lemma add_inv_strictAntiOn : StrictAntiOn (fun u : ℝ ↦ u + u⁻¹) (Ioc 0 1) :=
  fun a ha b hb hab ↦ by
    have ha0 : 0 < a := ha.1; have hb0 : 0 < b := hb.1; have hb1 : b ≤ 1 := hb.2
    have hdiff : a + a⁻¹ - (b + b⁻¹) = (b - a) * (1 - a * b) / (a * b) := by
      field_simp [ha0.ne', hb0.ne']; ring
    have hpos : 0 < (b - a) * (1 - a * b) / (a * b) :=
      div_pos (mul_pos (by linarith) (by nlinarith)) (mul_pos ha0 hb0)
    linarith

private lemma table_pos_crit_mem (m : ℕ) {lam r1 r2 lo hi z : ℝ} (hlam : 0 < lam)
    (ha1 : 1 ≤ lam - 1 + (m + r1)) (hr1 : 0 ≤ r1 ∧ r1 ≤ 1) (hr2 : 0 ≤ r2) (hz : 0 < z)
    (hz_eq : 1 + Real.exp z - z = lam)
    (hga : (2.7182818286 : ℝ) ^ m * (1 + r1 + r1 ^ 2 / 2 + r1 ^ 3 / 6 + r1 ^ 4 * 5 / 96) <
      lam - 1 + (m + r1))
    (hgb : lam - 1 + (m + r2) < (2.7182818283 : ℝ) ^ m * (1 + r2 + r2 ^ 2 / 2 + r2 ^ 3 / 6))
    (hlo : lo < (2 + (lam - 1 + (m + r1)) + (lam - 1 + (m + r1))⁻¹) / lam)
    (hhi : (2 + (lam - 1 + (m + r2)) + (lam - 1 + (m + r2))⁻¹) / lam < hi) :
    z ∈ Ioo ((m : ℝ) + r1) (m + r2) ∧ logisticCritAlpha 1 z ∈ Ioo lo hi := by
  have hea : Real.exp ((m : ℝ) + r1) < lam - 1 + (m + r1) := by
    rw [Real.exp_add, exp_nat_eq]
    exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le m)
      (exp_le_taylor4 hr1.1 hr1.2) (Real.exp_pos _).le (by positivity)).trans_lt hga
  have heb : lam - 1 + (m + r2) < Real.exp ((m : ℝ) + r2) := by
    rw [Real.exp_add, exp_nat_eq]
    exact hgb.trans_le (mul_le_mul (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le m)
      (taylor4_le_exp hr2) (by positivity) (by positivity))
  have hz_mem : z ∈ Ioo ((m : ℝ) + r1) (m + r2) := ⟨by
    by_contra hle
    exact (expLogitG_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr hz.le)
      (mem_Ici.mpr (add_nonneg m.cast_nonneg hr1.1)) (not_lt.mp hle)).not_gt
      (by dsimp [expLogitG]; linarith), by
    by_contra hle
    exact (expLogitG_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr (add_nonneg m.cast_nonneg hr2))
      (mem_Ici.mpr hz.le) (not_lt.mp hle)).not_gt (by dsimp [expLogitG]; linarith)⟩
  let u := lam - 1 + z
  have hu : u = Real.exp z := by dsimp [u]; linarith
  have hu_ge : 1 ≤ u := by dsimp [u]; linarith [hz_mem.1]
  have h1 := add_inv_strictMonoOn (a := lam - 1 + (m + r1)) (b := u)
    (mem_Ici.mpr ha1) (mem_Ici.mpr hu_ge) (by dsimp [u]; linarith [hz_mem.1])
  have h2 := add_inv_strictMonoOn (a := u) (b := lam - 1 + (m + r2))
    (mem_Ici.mpr hu_ge) (mem_Ici.mpr (by linarith [hz_mem.1, hz_mem.2]))
    (by dsimp [u]; linarith [hz_mem.2])
  dsimp only at h1 h2
  rw [logisticCritAlpha_def, one_mul, logisticCritRatio_def, hz_eq, Real.exp_neg, ← hu]
  exact ⟨hz_mem, ⟨hlo.trans (div_lt_div_of_pos_right (by linarith) hlam),
    (div_lt_div_of_pos_right (by linarith) hlam).trans hhi⟩⟩

private lemma table_neg_crit_mem (m : ℕ) {lam r1 r2 lo hi z : ℝ} (hlam : 0 < lam)
    (ha0 : 0 < lam - 1 + (-(m : ℝ) + r1)) (hb1 : lam - 1 + (-(m : ℝ) + r2) ≤ 1)
    (hm12 : -(m : ℝ) + r1 ≤ 0 ∧ -(m : ℝ) + r2 ≤ 0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2 ∧ r2 ≤ 1)
    (hz : z < 0) (hz_eq : 1 + Real.exp z - z = lam)
    (hga : lam - 1 + (-(m : ℝ) + r1) <
      (1 + r1 + r1 ^ 2 / 2 + r1 ^ 3 / 6) / (2.7182818286 : ℝ) ^ m)
    (hgb : (1 + r2 + r2 ^ 2 / 2 + r2 ^ 3 / 6 + r2 ^ 4 * 5 / 96) / (2.7182818283 : ℝ) ^ m <
      lam - 1 + (-(m : ℝ) + r2))
    (hlo : lo < (2 + (lam - 1 + (-(m : ℝ) + r2)) + (lam - 1 + (-(m : ℝ) + r2))⁻¹) / lam)
    (hhi : (2 + (lam - 1 + (-(m : ℝ) + r1)) + (lam - 1 + (-(m : ℝ) + r1))⁻¹) / lam < hi) :
    z ∈ Ioo (-(m : ℝ) + r1) (-(m : ℝ) + r2) ∧ logisticCritAlpha 1 z ∈ Ioo lo hi := by
  have hea : lam - 1 + (-(m : ℝ) + r1) < Real.exp (-(m : ℝ) + r1) := by
    rw [Real.exp_add, Real.exp_neg, exp_nat_eq, inv_mul_eq_div]
    exact hga.trans_le ((div_le_div_of_nonneg_right (taylor4_le_exp hr1) (by positivity)).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
        (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le m)))
  have heb : Real.exp (-(m : ℝ) + r2) < lam - 1 + (-(m : ℝ) + r2) := by
    rw [Real.exp_add, Real.exp_neg, exp_nat_eq, inv_mul_eq_div]
    have hdiv : Real.exp r2 / Real.exp 1 ^ m ≤
        (1 + r2 + r2 ^ 2 / 2 + r2 ^ 3 / 6 + r2 ^ 4 * 5 / 96) / (2.7182818283 : ℝ) ^ m :=
      (div_le_div_of_nonneg_right (exp_le_taylor4 hr2.1 hr2.2) (by positivity)).trans
        (div_le_div_of_nonneg_left ((Real.exp_pos r2).le.trans (exp_le_taylor4 hr2.1 hr2.2))
          (by positivity) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le m))
    exact hdiv.trans_lt hgb
  have hz_mem : z ∈ Ioo (-(m : ℝ) + r1) (-(m : ℝ) + r2) := ⟨by
    by_contra hle
    exact (expLogitG_strictAntiOn_Iic.antitoneOn (mem_Iic.mpr hz.le) (mem_Iic.mpr hm12.1)
      (not_lt.mp hle)).not_gt (by dsimp [expLogitG]; linarith), by
    by_contra hle
    exact (expLogitG_strictAntiOn_Iic.antitoneOn (mem_Iic.mpr hm12.2) (mem_Iic.mpr hz.le)
      (not_lt.mp hle)).not_gt (by dsimp [expLogitG]; linarith)⟩
  let u := lam - 1 + z
  have hu : u = Real.exp z := by dsimp [u]; linarith
  have hu_pos : 0 < u := by dsimp [u]; linarith [hz_mem.1]
  have hu_le : u ≤ 1 := by dsimp [u]; linarith [hz_mem.2, hb1]
  have h1 := add_inv_strictAntiOn (a := u) (b := lam - 1 + (-(m : ℝ) + r2))
    ⟨hu_pos, hu_le⟩ ⟨by linarith [hz_mem.1, hz_mem.2], hb1⟩ (by dsimp [u]; linarith [hz_mem.2])
  have h2 := add_inv_strictAntiOn (a := lam - 1 + (-(m : ℝ) + r1)) (b := u)
    ⟨ha0, by linarith [hz_mem.1, hz_mem.2, hb1]⟩ ⟨hu_pos, hu_le⟩
    (by dsimp [u]; linarith [hz_mem.1])
  dsimp only at h1 h2
  rw [logisticCritAlpha_def, one_mul, logisticCritRatio_def, hz_eq, Real.exp_neg, ← hu]
  exact ⟨hz_mem, ⟨hlo.trans (div_lt_div_of_pos_right (by linarith) hlam),
    (div_lt_div_of_pos_right (by linarith) hlam).trans hhi⟩⟩

/-- Critical amplification brackets and monostability at `α = 600` for `λ = 3, θ = 1`. -/
theorem logisticCritAlpha_table_lam3 :
    ∃ z₁ z₂ : ℝ, z₁ ∈ Ioo (-1.85 : ℝ) (-1.84) ∧ z₂ ∈ Ioo (1.14 : ℝ) 1.15 ∧
      1 + Real.exp z₁ - z₁ = 3 ∧ 1 + Real.exp z₂ - z₂ = 3 ∧
      logisticCritAlpha 1 z₂ ∈ Ioo (1.820 : ℝ) 1.822 ∧
      logisticCritAlpha 1 z₁ ∈ Ioo (2.8209 : ℝ) 2.8220 ∧
      logisticCritAlpha 1 z₁ < 600 ∧
      (∃! x, x = 600 * logisticPos 1 3 x) ∧
      (∀ x, x = 600 * logisticPos 1 3 x → 1 < x) := by
  obtain ⟨z₁, z₂, hz₁_lt, hz₂_gt, hz₁_eq, hz₂_eq, _, _, _, hmono⟩ :=
    logistic_bistability_trichotomy (theta := 1) (lam := 3) one_pos (by norm_num) (by norm_num)
  rw [mul_one] at hz₁_eq hz₂_eq
  have h2 := table_pos_crit_mem 1 (lam := 3) (r1 := 0.145) (r2 := 0.148) (lo := 1.820)
    (hi := 1.822) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz₂_gt hz₂_eq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := table_neg_crit_mem 2 (lam := 3) (r1 := 0.15855) (r2 := 0.15862) (lo := 2.8209)
    (hi := 2.8220) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hz₁_lt hz₁_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hα₁_lt600 : logisticCritAlpha 1 z₁ < 600 := by linarith [h1.2.2]
  exact ⟨z₁, z₂, ⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩,
    ⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩, hz₁_eq, hz₂_eq, h2.2, h1.2, hα₁_lt600,
    hmono 600 hα₁_lt600⟩

/-- Critical amplification brackets for `λ = 4, θ = 1`. -/
theorem logisticCritAlpha_table_lam4 :
    ∃ z₁ z₂ : ℝ, z₁ < 0 ∧ 0 < z₂ ∧
      1 + Real.exp z₁ - z₁ = 4 ∧ 1 + Real.exp z₂ - z₂ = 4 ∧
      logisticCritAlpha 1 z₂ ∈ Ioo (1.680 : ℝ) 1.684 ∧
      logisticCritAlpha 1 z₁ ∈ Ioo (5.275 : ℝ) 5.280 := by
  obtain ⟨z₁, z₂, hz₁_lt, hz₂_gt, hz₁_eq, hz₂_eq, _⟩ :=
    existsUnique_logisticCritRoots (lt := 4) (by norm_num)
  have h2 := table_pos_crit_mem 1 (lam := 4) (r1 := 0.503) (r2 := 0.509) (lo := 1.680)
    (hi := 1.684) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz₂_gt hz₂_eq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := table_neg_crit_mem 3 (lam := 4) (r1 := 0.05246) (r2 := 0.05248) (lo := 5.275)
    (hi := 5.280) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hz₁_lt hz₁_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨z₁, z₂, hz₁_lt, hz₂_gt, hz₁_eq, hz₂_eq, h2.2, h1.2⟩

/-- Critical amplification brackets for `λ = 5, θ = 1`. -/
theorem logisticCritAlpha_table_lam5 :
    ∃ z₁ z₂ : ℝ, z₁ < 0 ∧ 0 < z₂ ∧
      1 + Real.exp z₁ - z₁ = 5 ∧ 1 + Real.exp z₂ - z₂ = 5 ∧
      logisticCritAlpha 1 z₂ ∈ Ioo (1.583 : ℝ) 1.587 ∧
      logisticCritAlpha 1 z₁ ∈ Ioo (11.11 : ℝ) 11.14 := by
  obtain ⟨z₁, z₂, hz₁_lt, hz₂_gt, hz₁_eq, hz₂_eq, _⟩ :=
    existsUnique_logisticCritRoots (lt := 5) (by norm_num)
  have h2 := table_pos_crit_mem 1 (lam := 5) (r1 := 0.745) (r2 := 0.761) (lo := 1.583)
    (hi := 1.587) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz₂_gt hz₂_eq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := table_neg_crit_mem 4 (lam := 5) (r1 := 0.018660) (r2 := 0.018663) (lo := 11.11)
    (hi := 11.14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hz₁_lt hz₁_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨z₁, z₂, hz₁_lt, hz₂_gt, hz₁_eq, hz₂_eq, h2.2, h1.2⟩

/-- Basal production rate `f(0)` and basal mRNA level `m_basal = 3 * f(0)` for `λ = 3, θ = 1`. -/
theorem logisticPos_zero_table_bounds :
    logisticPos 1 3 0 = (1 + Real.exp 3)⁻¹ ∧
      logisticPos 1 3 0 ∈ Ioo (0.047 : ℝ) 0.048 ∧
      3 * logisticPos 1 3 0 ∈ Ioo (0.142 : ℝ) 0.143 := by
  have hf0 : logisticPos 1 3 0 = (1 + Real.exp 3)⁻¹ := by rw [logisticPos_eq_inv]; norm_num
  have he3_lo : (2.7182818283 : ℝ) ^ 3 < Real.exp 3 :=
    exp_nat_eq 3 ▸ pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have he3_hi : Real.exp 3 < (2.7182818286 : ℝ) ^ 3 :=
    exp_nat_eq 3 ▸ pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have hden_pos : 0 < 1 + Real.exp 3 := by positivity
  have hf_lo : (0.0474 : ℝ) < (1 + Real.exp 3)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hden_pos]
    nlinarith [show (0.0474 : ℝ) * (1 + 2.7182818286 ^ 3) < 1 by norm_num]
  have hf_hi : (1 + Real.exp 3)⁻¹ < 0.0475 := by
    rw [← one_div, div_lt_iff₀ hden_pos]
    nlinarith [show (1 : ℝ) < 0.0475 * (1 + 2.7182818283 ^ 3) by norm_num]
  rw [hf0]; exact ⟨rfl, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Full nonlinear logistic escape from `(0.01, 0.01)`**: every solution of the
biophysical-parameter logistic model starting at `(0.01, 0.01)` dominates the explicit basal
linear solution `(m_lin, x_lin)` for all `t ≥ 0` and strictly exceeds the activation threshold
`θ = 1` for all `t ≥ 4500`. -/
theorem autoregLogistic_table_escape_from_low_init {p : ℝ → ℝ × ℝ} (hp0 : p 0 = (0.01, 0.01))
    (hp : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt p (autoregLogisticField 0.003 0.001 0.002 0.00001 3 1 (p t)) (Ici 0) t) :
    let m_lin : ℝ → ℝ := fun t ↦ 0.142 + (0.01 - 0.142) * Real.exp (-0.001 * t)
    let x_lin : ℝ → ℝ := fun t ↦
      28.4 - (28.39 + 4 / 15) * Real.exp (-0.00001 * t) + (4 / 15) * Real.exp (-0.001 * t)
    (∀ t ≥ (0 : ℝ), 0 < (p t).1 ∧ 0 < (p t).2 ∧ m_lin t ≤ (p t).1 ∧ x_lin t ≤ (p t).2) ∧
      ∀ t ≥ (4500 : ℝ), 1 < (p t).2 := by
  intro m_lin x_lin
  have hp_sol : ODE.IsGlobalForwardODESol
      (autoregLogisticField 0.003 0.001 0.002 0.00001 3 1) univ (p 0) p :=
    ODE.isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ trivial, hp⟩
  have hpos : ∀ t ≥ (0 : ℝ), 0 < (p t).1 ∧ 0 < (p t).2 := fun t ht ↦
    ht.eq_or_lt.elim (fun h ↦ by rw [← h, hp0]; norm_num) fun ht_pos ↦
      autoregLogisticField_pos_of_nonneg 3 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hp_sol (by rw [hp0]; norm_num) (by rw [hp0]; norm_num) ht_pos
  have hbasal : ∀ s ≥ (0 : ℝ), 0.000142 ≤ 0.003 * logisticPos 1 3 (p s).2 := fun s hs ↦ by
    have hm_f := (logisticPos_strictMono (θ := 1) (by norm_num : (0 : ℝ) < 3)).monotone
      (hpos s hs).2.le
    linarith [(logisticPos_zero_table_bounds.2.2).1]
  have hm_ge : ∀ t ≥ (0 : ℝ), m_lin t ≤ (p t).1 := fun t ht ↦ by
    have hneg := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (c := -0.000142)
      (by norm_num : (0 : ℝ) < 0.001) (continuous_fst.comp_continuousOn hp_sol.continuousOn).neg
      (fun s hs ↦ (autoregLogistic_fst_deriv hp_sol hs).neg) (fun s hs ↦ by
        simp only [Pi.neg_apply, Function.comp_def]; linarith [hbasal s hs]) ht
    simp only [Pi.neg_apply, Function.comp_def] at hneg; rw [hp0] at hneg
    dsimp [m_lin]; linarith
  have hx_lin_d : ∀ t : ℝ, HasDerivAt x_lin (0.002 * m_lin t - 0.00001 * x_lin t) t := fun t ↦ by
    have he1 := ((hasDerivAt_id' t).const_mul (-0.00001)).exp.const_mul (28.39 + 4 / 15)
    have he2 := ((hasDerivAt_id' t).const_mul (-0.001)).exp.const_mul (4 / 15)
    refine (((hasDerivAt_const t (28.4 : ℝ)).fun_sub he1).fun_add he2).congr_deriv ?_
    dsimp [m_lin, x_lin]; ring
  have hx_ge : ∀ t ≥ (0 : ℝ), x_lin t ≤ (p t).2 := fun t ht ↦ by
    have hx_cont : ContinuousOn (fun r ↦ x_lin r - (p r).2) (Ici 0) :=
      (continuous_iff_continuousAt.mpr fun r ↦ (hx_lin_d r).continuousAt).continuousOn.sub
        (continuous_snd.comp_continuousOn hp_sol.continuousOn)
    have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ x_lin r - (p r).2)
        (0.002 * (m_lin s - (p s).1) - 0.00001 * (x_lin s - (p s).2)) (Ici s) s := fun s hs ↦
      ((hx_lin_d s).hasDerivWithinAt.sub
        (autoregLogistic_snd_deriv hp_sol hs)).congr_deriv (by ring)
    have hneg := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (c := 0)
      (by norm_num : (0 : ℝ) < 0.00001) hx_cont hVd (fun s hs ↦ by linarith [hm_ge s hs]) ht
    rw [show x_lin 0 - (p 0).2 = 0 by dsimp [x_lin]; rw [hp0]; norm_num] at hneg
    simp only [zero_div, zero_mul, add_zero] at hneg; linarith
  have hx_mono : StrictMonoOn x_lin (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t _ ↦ (hx_lin_d t).continuousAt.continuousWithinAt) fun t ht ↦ by
      simp only [interior_Ici, mem_Ioi] at ht; rw [(hx_lin_d t).deriv]
      have hle := Real.exp_le_exp.mpr (by linarith : -0.001 * t ≤ -0.00001 * t)
      have hpos_e : 0 < Real.exp (-0.00001 * t) := Real.exp_pos _
      dsimp [m_lin, x_lin]; nlinarith
  have hx_4500 : 1 < x_lin 4500 := by
    have hsum := one_add_sq_div_two_le_exp (by norm_num : (0 : ℝ) ≤ 0.045)
    have he_inv : Real.exp (-0.00001 * 4500) ≤ (1.0460125 : ℝ)⁻¹ := by
      rw [show (-0.00001 : ℝ) * 4500 = -0.045 by norm_num, Real.exp_neg]
      exact inv_anti₀ (by norm_num) (by linarith)
    have he2_pos : 0 < Real.exp (-0.001 * 4500) := Real.exp_pos _
    dsimp [x_lin]; nlinarith [show (1 : ℝ) < 28.4 - (28.39 + 4 / 15) * 1.0460125⁻¹ by norm_num]
  exact ⟨fun t ht ↦ ⟨(hpos t ht).1, (hpos t ht).2, hm_ge t ht, hx_ge t ht⟩, fun t ht ↦
    hx_4500.trans_le ((hx_mono.monotoneOn (mem_Ici.mpr (by norm_num))
      (mem_Ici.mpr (by linarith)) ht).trans (hx_ge t (by linarith)))⟩

/-- **Existence of the low-initial logistic escape trajectory (non-vacuity)**: there exists a
forward ODE solution `p : ℝ → ℝ × ℝ` of the biophysical-parameter logistic autoregulation model
starting at `(0.01, 0.01)`. -/
theorem exists_autoregLogistic_table_sol_from_low_init :
    ∃ p : ℝ → ℝ × ℝ, p 0 = (0.01, 0.01) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt p (autoregLogisticField 0.003 0.001 0.002 0.00001 3 1 (p t))
          (Ici 0) t := by
  obtain ⟨p, hp, _⟩ :=
    existsUnique_globalForwardODESol_autoregLogisticField 0.003 0.001 0.002 0.00001 3 1
      (0.01, 0.01)
  obtain ⟨hp0, _, hp_deriv⟩ := ODE.isGlobalForwardODESol_iff.mp hp
  exact ⟨p, hp0, hp_deriv⟩

/-- Joint non-vacuity and escape witness for the logistic autoregulation model from
`(0.01, 0.01)`. -/
theorem example_autoregLogistic_table_escape_witness :
    let m_lin : ℝ → ℝ := fun t ↦ 0.142 + (0.01 - 0.142) * Real.exp (-0.001 * t)
    let x_lin : ℝ → ℝ := fun t ↦
      28.4 - (28.39 + 4 / 15) * Real.exp (-0.00001 * t) + (4 / 15) * Real.exp (-0.001 * t)
    ∃ p : ℝ → ℝ × ℝ, p 0 = (0.01, 0.01) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt p (autoregLogisticField 0.003 0.001 0.002 0.00001 3 1 (p t))
          (Ici 0) t) ∧
      (∀ t ≥ (0 : ℝ), 0 < (p t).1 ∧ 0 < (p t).2 ∧ m_lin t ≤ (p t).1 ∧ x_lin t ≤ (p t).2) ∧
      ∀ t ≥ (4500 : ℝ), 1 < (p t).2 := by
  obtain ⟨p, hp0, hp⟩ := exists_autoregLogistic_table_sol_from_low_init
  obtain ⟨hbound, hesc⟩ := autoregLogistic_table_escape_from_low_init hp0 hp
  exact ⟨p, hp0, hp, hbound, hesc⟩

end Papers.arxiv_2605_01056
