/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.ThreeForms

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Low-Temperature Global Optimization Regime

Formalization of Section 3.2 (Lemmas `\ref{partition_laplace}`, `\ref{gibbs_concentration}`, and
`\ref{uniform_test}`, Proposition `\ref{conditional_mass_concentration}`, Theorems
`\ref{conditional_low_temp}` and `\ref{small_lambda}`, Remark `\ref{non_commute}`, and
Corollaries `\ref{terminal_process_concentration}` and `\ref{objective_exact_init}`) from
Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift optimizer for non-convex
optimization* (`arXiv:2605.24485`).

## Main declarations and source correspondence

Inside `namespace Papers.arxiv_2605_24485`, read against
`LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Lemma `\ref{partition_laplace}` (`lines 822–849`): `tendsto_neg_log_partitionFunc`
* Lemma `\ref{gibbs_concentration}` (`lines 853–883`): `exists_inf_outside_ball_gt`,
  `integral_gibbsDensity_tail_exp_le`, `gibbsMeasure_tail_exp_le`, `gibbsMeasure_tendsto_dirac`
* Lemma `\ref{uniform_test}` (`lines 887–908`): `tendsto_uniform_test`
* Proposition `\ref{conditional_mass_concentration}` (`lines 912–954`):
  `integral_condTermDensity_tail_exp_le`, `condTermMeasure_tail_exp_le`
* Theorem `\ref{conditional_low_temp}` (`lines 956–977`):
  `tendsto_integral_condTermDensity_uniform`
* Theorem `\ref{small_lambda}` (`lines 983–1025`): `tendsto_hLambda_small_lambda`,
  `tendsto_barycenter_small_lambda`, `tendsto_optimalDrift_small_lambda`,
  `tendsto_valueFun_small_lambda`
* Remark `\ref{non_commute}` (`lines 1029–1031`): `non_commute_limits_ne`,
  `commute_limits_at_minimizer`
* Corollary `\ref{terminal_process_concentration}` (`lines 1035–1048`):
  `tendsto_integral_doob_mixture`, `tendsto_integral_doobKernel_T_mixture`
* Corollary `\ref{objective_exact_init}` (`lines 1050–1079`): `tendsto_integral_f_gibbsDensity`,
  `integral_hLambda_zero_mul_doobMeasure_T_f`,
  `tendsto_integral_hLambda_zero_mul_doobMeasure_T_f`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Private Helpers for Exponential Bounds and Uniform Kernel Continuity -/

section Helpers

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Positivity of `∫ y, Real.exp (-f y)` under `BasicAssumptions f`. -/
private lemma integral_exp_neg_pos (hf : BasicAssumptions f) : 0 < ∫ y, Real.exp (-f y) := by
  have h1 : invTemp 1 1 (1 / 2) = 1 := by rw [invTemp_def]; norm_num
  have hpos := partitionFunc_pos hf zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  rw [partitionFunc_def, h1] at hpos; simpa only [neg_one_mul] using hpos

/-- Positivity of `(volume (Metric.ball x₀ ρ)).toReal` for `ρ > 0`. -/
private lemma ball_volume_toReal_pos {x₀ : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 < ρ) :
    0 < (volume (Metric.ball x₀ ρ)).toReal :=
  ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hρ))
    measure_ball_lt_top.ne

/-- Measurability of `{y | r ≤ ‖y - xStar‖}`. -/
private lemma measurableSet_outside_ball (xStar : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin d) | r ≤ ‖y - xStar‖} :=
  (isClosed_le continuous_const
    (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet

/-- Integral against `volume.withDensity (ENNReal.ofReal ∘ g)` for continuous `g ≥ 0`. -/
private lemma integral_withDensity_ofReal_eq {g φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ y, 0 ≤ g y) :
    ∫ y, φ y ∂(volume.withDensity fun y ↦ ENNReal.ofReal (g y)) = ∫ y, φ y * g y := by
  rw [integral_withDensity_eq_integral_toReal_smul hg_cont.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hg_nonneg y), smul_eq_mul, mul_comm]

/-- Lower bound on `partitionFunc` from a ball around a point where `f ≤ m + ε`. -/
private lemma partitionFunc_ge_of_ball_le (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam)
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ m ε : ℝ}
    (hball : ∀ y ∈ Metric.ball x₀ ρ, f y ≤ m + ε) :
    (volume (Metric.ball x₀ ρ)).toReal * Real.exp (-invTemp T β lam * (m + ε)) ≤
      partitionFunc f T β lam := by
  have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam
  rw [partitionFunc_def]
  calc (volume (Metric.ball x₀ ρ)).toReal * Real.exp (-invTemp T β lam * (m + ε))
      = ∫ _ in Metric.ball x₀ ρ, Real.exp (-invTemp T β lam * (m + ε)) := by
        rw [setIntegral_const, Measure.real, smul_eq_mul]
    _ ≤ ∫ y in Metric.ball x₀ ρ, Real.exp (-invTemp T β lam * f y) :=
        setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
          (hf.integrable_exp _ hα).integrableOn measurableSet_ball fun y hy ↦
          Real.exp_le_exp.2 (by nlinarith [hball y hy])
    _ ≤ ∫ y, Real.exp (-invTemp T β lam * f y) :=
        setIntegral_le_integral (hf.integrable_exp _ hα) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

/-- Upper bound on the tail integral `∫_{‖y - xStar‖ ≥ r} exp (-α_λ f(y))` for `α_λ ≥ 1`. -/
private lemma setIntegral_exp_tail_le (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) (hlam_le : lam ≤ T / (2 * β))
    {xStar : EuclideanSpace ℝ (Fin d)} {r m_r : ℝ}
    (hm_bound : ∀ y, r ≤ ‖y - xStar‖ → m_r ≤ f y) :
    ∫ y in {y | r ≤ ‖y - xStar‖}, Real.exp (-invTemp T β lam * f y) ≤
      Real.exp (-(invTemp T β lam - 1) * m_r) * ∫ y, Real.exp (-f y) := by
  have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam
  have hα1 : 1 ≤ invTemp T β lam := by
    rw [invTemp_def, le_div_iff₀ (by positivity)]
    have hmul : lam * (2 * β) ≤ T / (2 * β) * (2 * β) :=
      mul_le_mul_of_nonneg_right hlam_le (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-f y)) := by
    simpa only [neg_one_mul] using hf.integrable_exp 1 zero_lt_one
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (hf.integrable_exp _ hα).integrableOn
    (hint1.const_mul _).integrableOn (measurableSet_outside_ball xStar r) fun y hy ↦ ?_).trans
    (setIntegral_le_integral (hint1.const_mul _)
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by have hfy := hm_bound y hy; nlinarith)

/-- Algebraic rearrangement of Laplace exponential ratios into `C * exp (-c / lam)`. -/
private lemma exp_ratio_bound_eq {T β lam P J V m_r m_low : ℝ}
    (hβ : β ≠ 0) (hlam : lam ≠ 0) (hV : V ≠ 0) :
    (P * (Real.exp (-(invTemp T β lam - 1) * m_r) * J)) /
        (V * Real.exp (-invTemp T β lam * m_low)) =
      (P * Real.exp m_r * J / V) * Real.exp (-(T * (m_r - m_low) / (2 * β)) / lam) := by
  simp only [invTemp_def]; rw [div_eq_mul_inv _ (V * _), mul_inv, ← Real.exp_neg]
  have hreord : P * (Real.exp (-(T / (2 * lam * β) - 1) * m_r) * J) *
        (V⁻¹ * Real.exp (-(-(T / (2 * lam * β)) * m_low))) =
      (P * Real.exp m_r * J / V) * (Real.exp (-(T / (2 * lam * β) - 1) * m_r - m_r) *
        Real.exp (-(-(T / (2 * lam * β)) * m_low))) := by
    rw [Real.exp_sub]; field_simp [hV, (Real.exp_pos m_r).ne']
  rw [hreord, ← Real.exp_add]; congr 2; field_simp [hβ, hlam]; ring

/-- Exponential decay `C * exp (-c / lam) → 0` as `lam → 0⁺` for `c > 0`. -/
private lemma tendsto_const_mul_exp_neg_div_zero (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun lam : ℝ ↦ C * Real.exp (-c / lam)) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun lam : ℝ ↦ -c / lam) (𝓝[>] 0) atBot := by
    simp_rw [neg_div]
    exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero)
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hdiv).const_mul C

/-- Uniform bounds on `T - p.1` and `‖p.2‖` for a nonempty compact set `K ⊆ Iio T ×ˢ univ`. -/
private lemma exists_compact_time_space_bounds {d : ℕ} {T : ℝ}
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKT : K ⊆ Iio T ×ˢ univ) :
    ∃ δ_K > 0, ∃ M_T ≥ δ_K, ∃ R_K > 0, ∀ p ∈ K,
      δ_K ≤ T - p.1 ∧ T - p.1 ≤ M_T ∧ ‖p.2‖ ≤ R_K := by
  have hcont_t : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ T - p.1 :=
    continuous_const.sub continuous_fst
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hK.exists_isMinOn hKne hcont_t.continuousOn
  obtain ⟨p_max, hp_max_mem, hp_max⟩ := hK.exists_isMaxOn hKne hcont_t.continuousOn
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ × EuclideanSpace ℝ (Fin d))
  refine ⟨T - p_min.1, sub_pos.2 (hKT hp_min_mem).1, T - p_max.1, hp_min hp_max_mem,
    max R₀ 1, by positivity, fun p hp ↦ ?_⟩
  have hp_norm : ‖p.2‖ ≤ R₀ := by
    have hdist : dist p 0 ≤ R₀ := mem_closedBall.1 (hR₀ hp)
    rw [dist_zero_right, Prod.norm_def] at hdist; exact (le_max_right _ _).trans hdist
  exact ⟨hp_min hp, hp_max hp, hp_norm.trans (le_max_left _ _)⟩

/-- Elementary bound `u * exp (-u^2 / A) ≤ √(A / 2)` for `A > 0`. -/
private lemma mul_exp_neg_sq_div_le {u A : ℝ} (hA : 0 < A) :
    u * Real.exp (-u ^ 2 / A) ≤ Real.sqrt (A / 2) := by
  set s : ℝ := Real.sqrt (A / 2)
  have hs : 0 < s := Real.sqrt_pos.2 (half_pos hA)
  have hexp1 : 1 + (u / s) ^ 2 / 2 ≤ Real.exp ((u / s) ^ 2 / 2) := by
    linarith [Real.add_one_le_exp ((u / s) ^ 2 / 2)]
  have hlin : u / s ≤ Real.exp ((u / s) ^ 2 / 2) := by nlinarith [sq_nonneg (u / s - 1)]
  have harg : (u / s) ^ 2 / 2 = u ^ 2 / A := by
    rw [div_pow, Real.sq_sqrt (half_pos hA).le]; field_simp [hA.ne']
  rw [harg] at hlin
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hs] at hlin; linarith [mul_comm s (Real.exp (u ^ 2 / A))]

/-- Bounding the Euclidean norm by the sum of absolute coordinates. -/
private lemma norm_le_sum_abs_coords {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  classical
  have hv : v = ∑ i : Fin d, v i • (EuclideanSpace.basisFun (Fin d) ℝ) i := by
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  conv_lhs => rw [hv]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i, mul_one, Real.norm_eq_abs]

/-- Joint continuity of `(r, x, y) ↦ G_r(x - y)` at any point with `r₀ > 0` and `β > 0`. -/
private lemma continuousAt_diffHeatKernel_pair {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {r₀ : ℝ} {x₀ y₀ : EuclideanSpace ℝ (Fin d)} (hr₀ : 0 < r₀) :
    ContinuousAt (fun w : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      diffHeatKernel β w.1.1 (w.1.2 - w.2)) ((r₀, x₀), y₀) := by
  have hbase : ContinuousAt (fun w : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      4 * π * (β * w.1.1)) ((r₀, x₀), y₀) :=
    (continuous_const.mul (continuous_const.mul (continuous_fst.comp continuous_fst))).continuousAt
  have h1 := hbase.rpow_const (p := -(d : ℝ) / 2) (Or.inl (by positivity))
  have h2 : ContinuousAt (fun w : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖w.1.2 - w.2‖ ^ 2 / (4 * (β * w.1.1)))) ((r₀, x₀), y₀) :=
    Real.continuous_exp.continuousAt.comp
      (((((continuous_snd.comp continuous_fst).sub continuous_snd).norm.pow 2).neg).continuousAt.div
        ((continuous_const.mul (continuous_const.mul
          (continuous_fst.comp continuous_fst))).continuousAt) (by positivity))
  exact (h1.mul h2).congr (Eventually.of_forall fun w ↦ (diffHeatKernel_apply β w.1.1 _).symm)

/-- Continuity of `gibbsDensity f T β lam`. -/
private lemma continuous_gibbsDensity (hf : BasicAssumptions f) (T β lam : ℝ) :
    Continuous (gibbsDensity f T β lam) := by
  have hfun : gibbsDensity f T β lam = fun y ↦
      Real.exp (-invTemp T β lam * f y) / partitionFunc f T β lam :=
    funext fun y ↦ gibbsDensity_def f T β lam y
  rw [hfun]
  exact (Real.continuous_exp.comp (continuous_const.mul hf.contDiff.continuous)).div_const _

/-- Continuity of `condTermDensity f T β lam t x`. -/
private lemma continuous_condTermDensity (hf : BasicAssumptions f) (T β lam t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (condTermDensity f T β lam t x) := by
  have hfun : condTermDensity f T β lam t x = fun y ↦
      diffHeatKernel β (T - t) (x - y) * gibbsDensity f T β lam y / hLambda f T β lam t x :=
    funext fun y ↦ condTermDensity_def f T β lam t x y
  rw [hfun]
  exact (((contDiff_diffHeatKernel (d := d) (k := 0) β (T - t)).continuous.comp
    (continuous_const.sub continuous_id)).mul (continuous_gibbsDensity hf T β lam)).div_const _

/-- Integrability of `|f y| * gibbsDensity f T β lam y` for `0 < lam`. -/
private lemma integrable_abs_mul_gibbsDensity (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    Integrable (fun y ↦ |f y| * gibbsDensity f T β lam y) := by
  have hfun : (fun y ↦ |f y| * gibbsDensity f T β lam y) =
      fun y ↦ (|f y| * Real.exp (-invTemp T β lam * f y)) / partitionFunc f T β lam := by
    ext y; rw [gibbsDensity_def, mul_div_assoc']
  rw [hfun]
  exact (hf.integrable_abs_mul_exp (invTemp_pos hT hβ hlam)).div_const _

/-- Composition of joint continuity of `diffHeatKernel` with continuous arguments. -/
private lemma continuousAt_diffHeatKernel_comp {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {α : Type*} [TopologicalSpace α] {r : α → ℝ} {x y : α → EuclideanSpace ℝ (Fin d)}
    (hr : Continuous r) (hx : Continuous x) (hy : Continuous y)
    {a : α} (hra : 0 < r a) :
    ContinuousAt (fun a ↦ diffHeatKernel β (r a) (x a - y a)) a :=
  (continuousAt_diffHeatKernel_pair hβ hra).comp_of_eq
    (((hr.prodMk hx).prodMk hy).continuousAt (x := a)) rfl

/-- Continuity of `(t, x) ↦ G_{T-t}(x - x^*)` on `K ⊆ Iio T ×ˢ univ`. -/
private lemma continuousOn_diffHeatKernel_target {d : ℕ} {T β : ℝ} (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hKT : K ⊆ Iio T ×ˢ univ)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      diffHeatKernel β (T - p.1) (p.2 - xStar)) K := fun _ hp ↦
  (continuousAt_diffHeatKernel_comp hβ (continuous_const.sub continuous_fst) continuous_snd
    continuous_const (sub_pos.2 (hKT hp).1)).continuousWithinAt

/-- Existence of a small ball around a global minimizer where `f y ≤ minVal f + ε`. -/
private lemma exists_ball_f_le (hf : BasicAssumptions f) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : f x₀ = minVal f) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball x₀ ρ, f y ≤ minVal f + ε := by
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.continuousAt_iff.1 hf.contDiff.continuous.continuousAt ε hε
  refine ⟨ρ, hρ, fun y hy ↦ ?_⟩
  have hdist : |f y - f x₀| < ε := by simpa [Real.dist_eq] using hρ_ball hy
  linarith [(abs_lt.1 hdist).2, hx₀]

/-- Extracting equicontinuity at `x^*` from uniform continuity on `K ×ˢ closedBall x^* 1`. -/
private lemma equicontinuousAt_of_continuousOn_prod_closedBall {d : ℕ}
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {xStar : EuclideanSpace ℝ (Fin d)}
    {Φ : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : ContinuousOn Φ (K ×ˢ Metric.closedBall xStar 1)) :
    ∀ ε > 0, ∃ r > 0, ∀ (p : K) y, ‖y - xStar‖ ≤ r → |Φ (p.1, y) - Φ (p.1, xStar)| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod (isCompact_closedBall xStar 1)).uniformContinuousOn_of_continuous hΦ) ε hε
  refine ⟨min (δ / 2) 1, by positivity, fun p y hy ↦ ?_⟩
  have hy1 : y ∈ Metric.closedBall xStar 1 :=
    Metric.mem_closedBall.2 ((dist_eq_norm y xStar).trans_le (hy.trans (min_le_right _ _)))
  have hx1 : xStar ∈ Metric.closedBall xStar 1 := Metric.mem_closedBall_self zero_le_one
  have hdist_q : dist (p.1, y) (p.1, xStar) < δ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
    have : ‖y - xStar‖ ≤ δ / 2 := hy.trans (min_le_left _ _)
    linarith
  simpa only [Real.dist_eq] using (hδ_unif (p.1, y) ⟨p.2, hy1⟩ (p.1, xStar) ⟨p.2, hx1⟩ hdist_q).le

end Helpers

/-! ### 2. Laplace Principle and Gibbs Concentration -/

section GibbsConcentration

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Lemma 3.3 (`Lemma \ref{partition_laplace}`).**
Under `BasicAssumptions f`, `-(2λβ/T) log M_λ → f_*` as `λ ↓ 0`. -/
theorem tendsto_neg_log_partitionFunc (hf : BasicAssumptions f) {T β : ℝ}
    (hT : 0 < T) (hβ : 0 < β) :
    Tendsto (fun lam ↦ -(2 * lam * β / T) * Real.log (partitionFunc f T β lam))
      (𝓝[>] 0) (𝓝 (minVal f)) := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_minimizer
  have hf_x₀ : f x₀ = minVal f := by
    refine le_antisymm ?_ (hf.minVal_le x₀)
    rw [minVal_def]
    exact le_csInf (Set.range_nonempty f) (Set.forall_mem_range.2 hx₀)
  set I₁ : ℝ := ∫ y, Real.exp (-f y)
  have hI₁_pos : 0 < I₁ := integral_exp_neg_pos hf
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨ρ, hρ, hball_le⟩ := exists_ball_f_le hf hf_x₀ (half_pos hε)
  set V_ρ : ℝ := (volume (Metric.ball x₀ ρ)).toReal
  have hV_pos : 0 < V_ρ := ball_volume_toReal_pos hρ
  set C_low : ℝ := |minVal f + Real.log I₁| + 1
  set C_up : ℝ := |Real.log V_ρ| + 1
  set δ₁ : ℝ := T / (2 * β)
  set δ₂ : ℝ := (ε / 2) * T / (2 * β * C_low)
  set δ₃ : ℝ := (ε / 2) * T / (2 * β * C_up)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < min δ₁ (min δ₂ δ₃))] with
    lam ⟨hlam_pos, hlam_lt⟩
  have hlam_δ₁ : lam ≤ δ₁ := le_trans hlam_lt.le (min_le_left _ _)
  have hlam_δ₂ : lam < δ₂ := lt_of_lt_of_le hlam_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hlam_δ₃ : lam < δ₃ := lt_of_lt_of_le hlam_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hM_pos : 0 < partitionFunc f T β lam := partitionFunc_pos hf hT hβ hlam_pos
  have hscale_pos : 0 < 2 * lam * β / T := by positivity
  have hscale_inv : (2 * lam * β / T) * invTemp T β lam = 1 := by
    rw [invTemp_def]; field_simp [hT.ne', hβ.ne', hlam_pos.ne']
  have hlog_low : Real.log V_ρ - invTemp T β lam * (minVal f + ε / 2) ≤
      Real.log (partitionFunc f T β lam) := by
    have h1 := Real.log_le_log (by positivity)
      (partitionFunc_ge_of_ball_le hf hT hβ hlam_pos hball_le)
    rw [Real.log_mul hV_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have hlog_up : Real.log (partitionFunc f T β lam) ≤
      -(invTemp T β lam - 1) * minVal f + Real.log I₁ := by
    have htail := setIntegral_exp_tail_le hf hT hβ hlam_pos hlam_δ₁
      (xStar := x₀) (r := 0) (m_r := minVal f) (fun y _ ↦ hf.minVal_le y)
    have huniv : {y : EuclideanSpace ℝ (Fin d) | (0 : ℝ) ≤ ‖y - x₀‖} = univ :=
      Set.eq_univ_iff_forall.2 fun _ ↦ norm_nonneg _
    rw [huniv, Measure.restrict_univ, ← partitionFunc_def] at htail
    have h1 := Real.log_le_log hM_pos htail
    rw [Real.log_mul (Real.exp_pos _).ne' hI₁_pos.ne', Real.log_exp] at h1
    linarith
  have h_upper : -(2 * lam * β / T) * Real.log (partitionFunc f T β lam) < minVal f + ε := by
    have hmul := mul_le_mul_of_nonneg_left hlog_low hscale_pos.le
    have hlin : (2 * lam * β / T) * (Real.log V_ρ - invTemp T β lam * (minVal f + ε / 2)) =
        (2 * lam * β / T) * Real.log V_ρ - (minVal f + ε / 2) := by
      calc (2 * lam * β / T) * (Real.log V_ρ - invTemp T β lam * (minVal f + ε / 2))
          = (2 * lam * β / T) * Real.log V_ρ -
              ((2 * lam * β / T) * invTemp T β lam) * (minVal f + ε / 2) := by ring
        _ = _ := by rw [hscale_inv, one_mul]
    have herr : -(2 * lam * β / T) * Real.log V_ρ < ε / 2 := by
      have hCup_ne : C_up ≠ 0 := by positivity
      have h1 : -(2 * lam * β / T) * Real.log V_ρ ≤ (2 * lam * β / T) * C_up := by
        have := neg_abs_le (Real.log V_ρ); have : |Real.log V_ρ| ≤ C_up := by simp [C_up]
        nlinarith
      calc -(2 * lam * β / T) * Real.log V_ρ ≤ (2 * lam * β / T) * C_up := h1
        _ < (2 * δ₃ * β / T) * C_up := by gcongr
        _ = ε / 2 := by simp only [δ₃]; field_simp [hT.ne', hβ.ne', hCup_ne]
    linarith
  have h_lower : minVal f - ε < -(2 * lam * β / T) * Real.log (partitionFunc f T β lam) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_up hscale_pos.le
    have hlin : (2 * lam * β / T) * (-(invTemp T β lam - 1) * minVal f + Real.log I₁) =
        -minVal f + (2 * lam * β / T) * (minVal f + Real.log I₁) := by
      calc (2 * lam * β / T) * (-(invTemp T β lam - 1) * minVal f + Real.log I₁)
          = -((2 * lam * β / T) * invTemp T β lam) * minVal f +
              (2 * lam * β / T) * (minVal f + Real.log I₁) := by ring
        _ = _ := by rw [hscale_inv]; ring
    have herr : (2 * lam * β / T) * (minVal f + Real.log I₁) < ε / 2 := by
      have hClow_ne : C_low ≠ 0 := by positivity
      calc (2 * lam * β / T) * (minVal f + Real.log I₁) ≤ (2 * lam * β / T) * C_low :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simp [C_low])) hscale_pos.le
        _ < (2 * δ₂ * β / T) * C_low := by gcongr
        _ = ε / 2 := by simp only [δ₂]; field_simp [hT.ne', hβ.ne', hClow_ne]
    linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Lemma 3.4(a) (`Lemma \ref{gibbs_concentration}`, strict infimum gap).**
Under `UniqueMinAssumptions f xStar`, for every `r > 0`,
`inf_{‖y - x^*‖ ≥ r} f(y) > f_*`. -/
theorem exists_inf_outside_ball_gt {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {r : ℝ} (hr : 0 < r) :
    ∃ m_r > minVal f, ∀ y, r ≤ ‖y - xStar‖ → m_r ≤ f y := by
  have hcoerc : Tendsto f (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
    hf.basic.coercive.mono_left Metric.cobounded_eq_cocompact.symm.le
  obtain ⟨K₀, hK₀, hK₀_bd⟩ := Filter.mem_cocompact.1 (hcoerc (eventually_ge_atTop (minVal f + 1)))
  obtain ⟨R₀, hR₀⟩ := hK₀.isBounded.subset_closedBall xStar
  set R : ℝ := max R₀ r
  have h_far : ∀ y, R < ‖y - xStar‖ → minVal f + 1 ≤ f y := fun y hy ↦ by
    refine hK₀_bd fun hyK ↦ ?_
    have hdist : dist y xStar ≤ R₀ := mem_closedBall.1 (hR₀ hyK)
    rw [dist_eq_norm] at hdist; linarith [le_max_left R₀ r]
  set A : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar R \ Metric.ball xStar r
  by_cases hA : A.Nonempty
  · obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      ((isCompact_closedBall xStar R).diff isOpen_ball).exists_isMinOn
        hA hf.basic.contDiff.continuous.continuousOn
    have hy₀_norm : r ≤ ‖y₀ - xStar‖ := by
      rw [← dist_eq_norm]; exact not_lt.1 (Metric.mem_ball.not.1 hy₀_mem.2)
    have hy₀_ne : y₀ ≠ xStar := fun h ↦ by simp [h] at hy₀_norm; linarith
    have hy₀_gt : minVal f < f y₀ := by
      rw [hf.minVal_eq]; exact lt_of_not_ge fun hle ↦ hy₀_ne (hf.unique y₀ hle)
    refine ⟨min (f y₀) (minVal f + 1), lt_min hy₀_gt (by linarith), fun y hy ↦ ?_⟩
    by_cases hyR : ‖y - xStar‖ ≤ R
    · exact (min_le_left _ _).trans (hy₀_min ⟨Metric.mem_closedBall.2 (by rwa [dist_eq_norm]),
        Metric.mem_ball.not.2 (not_lt.2 (by rwa [dist_eq_norm]))⟩)
    · exact (min_le_right _ _).trans (h_far y (not_le.1 hyR))
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    refine ⟨minVal f + 1, by linarith, fun y hy ↦ h_far y (lt_of_not_ge fun hyR ↦ ?_)⟩
    have hyA : y ∈ A := ⟨Metric.mem_closedBall.2 (by rwa [dist_eq_norm]),
      Metric.mem_ball.not.2 (not_lt.2 (by rwa [dist_eq_norm]))⟩
    rw [hA] at hyA; exact hyA

/-- **Lemma 3.4(b) (`Lemma \ref{gibbs_concentration}`, density tail integral bound).**
For every `r > 0`, `∫_{‖y - x^*‖ ≥ r} π_λ(y) dy ≤ C_r exp (-c_r / λ)` for small `λ > 0`. -/
theorem integral_gibbsDensity_tail_exp_le {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {r : ℝ} (hr : 0 < r) :
    ∃ C_r > 0, ∃ c_r > 0, ∃ lam_r > 0, ∀ lam ∈ Ioc 0 lam_r,
      ∫ y in {y | r ≤ ‖y - xStar‖}, gibbsDensity f T β lam y ≤ C_r * Real.exp (-c_r / lam) := by
  obtain ⟨m_r, hm_r, hm_bound⟩ := exists_inf_outside_ball_gt hf hr
  set ε_r : ℝ := (m_r - minVal f) / 2
  have hε_r : 0 < ε_r := half_pos (sub_pos.2 hm_r)
  obtain ⟨ρ, hρ, hball_le⟩ := exists_ball_f_le hf.basic hf.minVal_eq.symm hε_r
  set V_ρ : ℝ := (volume (Metric.ball xStar ρ)).toReal
  have hV_pos : 0 < V_ρ := ball_volume_toReal_pos hρ
  set I₁ : ℝ := ∫ y, Real.exp (-f y)
  have hI₁_pos : 0 < I₁ := integral_exp_neg_pos hf.basic
  set C_r : ℝ := 1 * Real.exp m_r * I₁ / V_ρ
  set c_r : ℝ := T * (m_r - (minVal f + ε_r)) / (2 * β)
  have hgap : 0 < m_r - (minVal f + ε_r) := by simp only [ε_r]; linarith
  refine ⟨C_r, by positivity, c_r, by positivity, T / (2 * β), by positivity, ?_⟩
  rintro lam ⟨hlam_pos, hlam_le⟩
  have hlow_M := partitionFunc_ge_of_ball_le hf.basic hT hβ hlam_pos hball_le
  have hnum := setIntegral_exp_tail_le hf.basic hT hβ hlam_pos hlam_le hm_bound
  simp only [gibbsDensity_def, integral_div]
  calc (∫ y in {y | r ≤ ‖y - xStar‖}, Real.exp (-invTemp T β lam * f y)) /
          partitionFunc f T β lam
      ≤ (1 * (Real.exp (-(invTemp T β lam - 1) * m_r) * I₁)) /
          (V_ρ * Real.exp (-invTemp T β lam * (minVal f + ε_r))) := by
        rw [one_mul]; exact div_le_div₀ (by positivity) hnum (by positivity) hlow_M
    _ = C_r * Real.exp (-c_r / lam) :=
        exp_ratio_bound_eq hβ.ne' hlam_pos.ne' hV_pos.ne'

/-- **Lemma 3.4(c) (`Lemma \ref{gibbs_concentration}`, Gibbs measure tail bound).**
For every `r > 0`, `π_λ({y | ‖y - x^*‖ ≥ r}) ≤ C_r exp (-c_r / λ)` for small `λ > 0`. -/
theorem gibbsMeasure_tail_exp_le {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {r : ℝ} (hr : 0 < r) :
    ∃ C_r > 0, ∃ c_r > 0, ∃ lam_r > 0, ∀ lam ∈ Ioc 0 lam_r,
      (gibbsMeasure f T β lam {y | r ≤ ‖y - xStar‖}).toReal ≤ C_r * Real.exp (-c_r / lam) := by
  obtain ⟨C_r, hCr, c_r, hcr, lam_r, hlamr, hbound⟩ :=
    integral_gibbsDensity_tail_exp_le hf hT hβ hr
  have hS_meas := measurableSet_outside_ball xStar r
  refine ⟨C_r, hCr, c_r, hcr, lam_r, hlamr, fun lam hlam ↦ ?_⟩
  rw [gibbsMeasure_def, withDensity_apply _ hS_meas,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_gibbsDensity hf.basic hT hβ hlam.1).integrableOn
      (ae_of_all _ fun y ↦ (gibbsDensity_pos hf.basic hT hβ hlam.1 y).le),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS_meas fun y _ ↦
      (gibbsDensity_pos hf.basic hT hβ hlam.1 y).le)]
  exact hbound lam hlam

/-! ### 3. Elementary Uniform Testing Lemma (`Lemma \ref{uniform_test}`) -/

/-- **Lemma 3.5 (`Lemma \ref{uniform_test}`).**
If probability measures `μ a` concentrate at `x^*` along a filter `l` and `ℱ` is an equibounded
measurable family equicontinuous at `x^*`, then `sup_i |∫ ℱ i d(μ a) - ℱ i x^*| → 0` along `l`. -/
theorem tendsto_uniform_test {α ι : Type*} {l : Filter α}
    {xStar : EuclideanSpace ℝ (Fin d)}
    {μ : α → Measure (EuclideanSpace ℝ (Fin d))}
    (hprob : ∀ a, IsProbabilityMeasure (μ a))
    (hconc : ∀ r > 0, Tendsto (fun a ↦ (μ a {y | r < ‖y - xStar‖}).toReal) l (𝓝 0))
    {ℱ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmeas : ∀ i, Measurable (ℱ i))
    (hbdd : ∃ M ≥ 0, ∀ i y, |ℱ i y| ≤ M)
    (heq : ∀ ε > 0, ∃ r > 0, ∀ i y, ‖y - xStar‖ ≤ r → |ℱ i y - ℱ i xStar| ≤ ε) :
    Tendsto (fun a ↦ ⨆ i, |∫ y, ℱ i y ∂(μ a) - ℱ i xStar|) l (𝓝 0) := by
  by_cases hι : IsEmpty ι
  · simp only [Real.iSup_of_isEmpty]; exact tendsto_const_nhds
  rw [not_isEmpty_iff] at hι
  obtain ⟨M, hM0, hM⟩ := hbdd
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, h_eq⟩ := heq (ε / 2) (half_pos hε)
  set B : Set (EuclideanSpace ℝ (Fin d)) := {y | ‖y - xStar‖ ≤ r}
  have hB_meas : MeasurableSet B :=
    isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
      |>.measurableSet
  have hBc_eq : Bᶜ = {y | r < ‖y - xStar‖} := by ext y; simp [B, not_le]
  have htend_tail : Tendsto (fun a ↦ (2 * M + 1) * (μ a {y | r < ‖y - xStar‖}).toReal)
      l (𝓝 0) := by
    simpa only [mul_zero] using (hconc r hr).const_mul (2 * M + 1)
  filter_upwards [(Metric.tendsto_nhds.1 htend_tail (ε / 2) (half_pos hε))] with a ha
  have _ : IsProbabilityMeasure (μ a) := hprob a
  have h_ptwise : ∀ i : ι, |∫ y, ℱ i y ∂(μ a) - ℱ i xStar| ≤
      ε / 2 + (2 * M + 1) * (μ a {y | r < ‖y - xStar‖}).toReal := fun i ↦ by
    have hint_i : Integrable (ℱ i) (μ a) := Integrable.of_bound (hmeas i).aestronglyMeasurable M
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hM i y)
    have hint_c : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ ℱ i xStar) (μ a) :=
      integrable_const _
    have hint_abs : Integrable (fun y ↦ |ℱ i y - ℱ i xStar|) (μ a) := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hint_i.sub hint_c).norm
    rw [show ∫ y, ℱ i y ∂(μ a) - ℱ i xStar = ∫ y, (ℱ i y - ℱ i xStar) ∂(μ a) by
      rw [integral_sub hint_i hint_c, integral_const, probReal_univ, one_smul]]
    have habs_le : |∫ y, (ℱ i y - ℱ i xStar) ∂(μ a)| ≤ ∫ y, |ℱ i y - ℱ i xStar| ∂(μ a) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (ℱ i · - ℱ i xStar)
    rw [← integral_add_compl hB_meas hint_abs] at habs_le
    have hB_le : ∫ y in B, |ℱ i y - ℱ i xStar| ∂(μ a) ≤ ε / 2 := by
      have h1 : (μ a).real B ≤ 1 := by
        rw [Measure.real, ← ENNReal.toReal_one, ← measure_univ (μ := μ a)]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ B))
      calc ∫ y in B, |ℱ i y - ℱ i xStar| ∂(μ a) ≤ ∫ _ in B, (ε / 2) ∂(μ a) :=
            setIntegral_mono_on hint_abs.integrableOn
              (integrableOn_const (measure_ne_top (μ a) B)) hB_meas fun y hy ↦ h_eq i y hy
        _ = (ε / 2) * (μ a).real B := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ε / 2 := by nlinarith
    have hBc_le : ∫ y in Bᶜ, |ℱ i y - ℱ i xStar| ∂(μ a) ≤
        (2 * M + 1) * (μ a {y | r < ‖y - xStar‖}).toReal :=
      (setIntegral_mono_on (f := fun y ↦ |ℱ i y - ℱ i xStar|) (g := fun _ ↦ 2 * M + 1)
        hint_abs.integrableOn (integrableOn_const (measure_ne_top (μ a) Bᶜ)) hB_meas.compl
        fun y _ ↦ by have := abs_sub (ℱ i y) (ℱ i xStar); linarith [hM i y, hM i xStar]).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, hBc_eq])
    linarith
  have hsup_le := ciSup_le h_ptwise
  have hsup_nonneg : 0 ≤ ⨆ i, |∫ y, ℱ i y ∂(μ a) - ℱ i xStar| := by
    obtain ⟨i₀⟩ := hι
    exact (abs_nonneg _).trans (le_ciSup
      ⟨ε / 2 + (2 * M + 1) * (μ a {y | r < ‖y - xStar‖}).toReal,
        Set.forall_mem_range.2 h_ptwise⟩ i₀)
  have ha_lt : (2 * M + 1) * (μ a {y | r < ‖y - xStar‖}).toReal < ε / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ha; exact ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]; linarith

/-- Uniform-in-`i` convergence of `∫ ℱ i y * gibbsDensity f T β lam y` to `ℱ i xStar`. -/
private lemma tendsto_uniform_gibbsDensity {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) {ι : Type*}
    {ℱ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmeas : ∀ i, Measurable (ℱ i))
    (hbdd : ∃ M ≥ 0, ∀ i y, |ℱ i y| ≤ M)
    (heq : ∀ ε > 0, ∃ r > 0, ∀ i y, ‖y - xStar‖ ≤ r → |ℱ i y - ℱ i xStar| ≤ ε) :
    ∀ ε > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ i : ι,
      |(∫ y, ℱ i y * gibbsDensity f T β lam y) - ℱ i xStar| < ε := by
  let l : Filter {lam : ℝ // 0 < lam} := comap Subtype.val (𝓝[>] 0)
  have hconc : ∀ r > 0, Tendsto
      (fun a : {lam : ℝ // 0 < lam} ↦
        (gibbsMeasure f T β a.1 {y | r < ‖y - xStar‖}).toReal) l (𝓝 0) := by
    intro r hr
    obtain ⟨C_r, _, c_r, hcr, lam_r, hlamr, htail⟩ := gibbsMeasure_tail_exp_le hf hT hβ hr
    have htend0 : Tendsto (fun lam : ℝ ↦
        (gibbsMeasure f T β lam {y | r < ‖y - xStar‖}).toReal) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
        (tendsto_const_mul_exp_neg_div_zero C_r hcr)
      filter_upwards [Ioc_mem_nhdsGT hlamr] with lam hlam
      have _ := isProbabilityMeasure_gibbsMeasure hf.basic hT hβ hlam.1
      have hsub : {y : EuclideanSpace ℝ (Fin d) | r < ‖y - xStar‖} ⊆
          {y : EuclideanSpace ℝ (Fin d) | r ≤ ‖y - xStar‖} := fun _ (hy : r < _) ↦ hy.le
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans (htail lam hlam)
    exact htend0.comp tendsto_comap
  have h_unif := tendsto_uniform_test (xStar := xStar) (l := l)
    (μ := fun a : {lam : ℝ // 0 < lam} ↦ gibbsMeasure f T β a.1)
    (fun a ↦ isProbabilityMeasure_gibbsMeasure hf.basic hT hβ a.2)
    hconc hmeas hbdd heq
  obtain ⟨M, hM0, hM⟩ := hbdd
  intro ε hε
  obtain ⟨s, hs, hs_sub⟩ := mem_comap.1 ((Metric.tendsto_nhds.1 h_unif) ε hε)
  filter_upwards [inter_mem hs self_mem_nhdsWithin] with lam ⟨hlam_s, hlam_pos⟩ i
  have ha : dist (⨆ j, |∫ y, ℱ j y ∂(gibbsMeasure f T β lam) - ℱ j xStar|) 0 < ε :=
    hs_sub (a := ⟨lam, hlam_pos⟩) hlam_s
  have h_eq : ∀ j : ι, ∫ y, ℱ j y ∂(gibbsMeasure f T β lam) =
      ∫ y, ℱ j y * gibbsDensity f T β lam y := fun j ↦ by
    rw [gibbsMeasure_def]
    exact integral_withDensity_ofReal_eq (continuous_gibbsDensity hf.basic T β lam) fun y ↦
      (gibbsDensity_pos hf.basic hT hβ hlam_pos y).le
  have hbdd_sup : BddAbove (range fun j : ι ↦
      |∫ y, ℱ j y ∂(gibbsMeasure f T β lam) - ℱ j xStar|) := by
    refine ⟨2 * M, Set.forall_mem_range.2 fun j ↦ ?_⟩
    have _ := isProbabilityMeasure_gibbsMeasure hf.basic hT hβ hlam_pos
    have hint_j : Integrable (ℱ j) (gibbsMeasure f T β lam) :=
      Integrable.of_bound (hmeas j).aestronglyMeasurable M
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hM j y)
    have hint_le : ∫ y, ‖ℱ j y‖ ∂(gibbsMeasure f T β lam) ≤ M :=
      (integral_mono hint_j.norm (integrable_const M) fun y ↦ by
        dsimp only; rw [Real.norm_eq_abs]; exact hM j y).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    calc |∫ y, ℱ j y ∂(gibbsMeasure f T β lam) - ℱ j xStar|
        ≤ ‖∫ y, ℱ j y ∂(gibbsMeasure f T β lam)‖ + ‖ℱ j xStar‖ := abs_sub _ _
      _ ≤ ∫ y, ‖ℱ j y‖ ∂(gibbsMeasure f T β lam) + M :=
          add_le_add (norm_integral_le_integral_norm _) (by rw [Real.norm_eq_abs]; exact hM j xStar)
      _ ≤ 2 * M := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans (le_ciSup hbdd_sup i))] at ha
  rw [← h_eq i]; exact (le_ciSup hbdd_sup i).trans_lt ha

/-- **Lemma 3.4(d) (`Lemma \ref{gibbs_concentration}`, narrow convergence).**
For every bounded continuous `φ : ℝ^d → ℝ`, `∫ φ(y) π_λ(y) dy → φ(x^*)` as `λ ↓ 0`. -/
theorem gibbsMeasure_tendsto_dirac {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : Continuous φ)
    {M : ℝ} (hφ_bd : ∀ y, ‖φ y‖ ≤ M) :
    Tendsto (fun lam ↦ ∫ y, φ y * gibbsDensity f T β lam y) (𝓝[>] 0) (𝓝 (φ xStar)) := by
  have h_unif := tendsto_uniform_gibbsDensity hf hT hβ
    (ℱ := fun _ : Unit ↦ φ) (fun _ ↦ hφ_cont.measurable)
    ⟨max M 0, le_max_right _ _, fun _ y ↦ by
      rw [← Real.norm_eq_abs]; exact (hφ_bd y).trans (le_max_left _ _)⟩
    (fun ε hε ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hφ_cont.continuousAt ε hε
      refine ⟨r / 2, half_pos hr, fun _ y hy ↦ ?_⟩
      simpa only [Real.dist_eq] using
        (hball (by rw [dist_eq_norm]; linarith : dist y xStar < r)).le)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [h_unif ε hε] with lam hlam
  rw [Real.dist_eq]
  exact hlam ()

end GibbsConcentration

/-! ### 4. Conditional Mass Concentration and Uniform Narrow Convergence -/

section ConditionalLowTemp

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Proposition 3.6(a) (`Proposition \ref{conditional_mass_concentration}`, density tail bound).**
For every compact `K ⊆ [0, T) × ℝ^d` and `r > 0`,
`sup_{(t,x) ∈ K} ∫_{‖y - x^*‖ ≥ r} η_{λ,t,x}(y) dy ≤ C_{K,r} exp (-c_{K,r} / λ)` for small `λ`. -/
theorem integral_condTermDensity_tail_exp_le {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∃ c > 0, ∃ lam₀ > 0, ∀ lam ∈ Ioc 0 lam₀, ∀ p ∈ K,
      ∫ y in {y | r ≤ ‖y - xStar‖}, condTermDensity f T β lam p.1 p.2 y ≤
        C * Real.exp (-c / lam) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨δ_K, hδ_K, M_T, hMT_ge, R_K, hRK, hK_bd⟩ :=
      exists_compact_time_space_bounds hK hKne hKT
    obtain ⟨m_r, hm_r, hm_bound⟩ := exists_inf_outside_ball_gt hf hr
    set ε_r : ℝ := (m_r - minVal f) / 2
    have hε_r : 0 < ε_r := half_pos (sub_pos.2 hm_r)
    obtain ⟨ρ_r, hρ_r, hball_le⟩ := exists_ball_f_le hf.basic hf.minVal_eq.symm hε_r
    set V_r : ℝ := (volume (Metric.ball xStar ρ_r)).toReal
    have hV_pos : 0 < V_r := ball_volume_toReal_pos hρ_r
    set B_dist : ℝ := R_K + ρ_r + ‖xStar‖
    set m_Kr : ℝ := (4 * π * (β * M_T)) ^ (-(d : ℝ) / 2) *
      Real.exp (-(B_dist ^ 2) / (4 * (β * δ_K)))
    have hMT_pos : 0 < M_T := lt_of_lt_of_le hδ_K hMT_ge
    have hd_nonpos : -(d : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hker_low : ∀ p ∈ K, ∀ y ∈ Metric.ball xStar ρ_r,
        m_Kr ≤ diffHeatKernel β (T - p.1) (p.2 - y) := by
      intro p hp y hy
      obtain ⟨ht_low, _, hx_norm⟩ := hK_bd p hp
      have ht_pos : 0 < T - p.1 := lt_of_lt_of_le hδ_K ht_low
      rw [diffHeatKernel_apply]
      have hpref_le : (4 * π * (β * M_T)) ^ (-(d : ℝ) / 2) ≤
          (4 * π * (β * (T - p.1))) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) hd_nonpos
      have hdist_y : ‖p.2 - y‖ ≤ B_dist := by
        have hy_b : ‖y - xStar‖ ≤ ρ_r := by rw [← dist_eq_norm]; exact (mem_ball.1 hy).le
        have hy_norm : ‖y‖ ≤ ρ_r + ‖xStar‖ := by
          calc ‖y‖ = ‖(y - xStar) + xStar‖ := by abel_nf
            _ ≤ ‖y - xStar‖ + ‖xStar‖ := norm_add_le _ _
            _ ≤ ρ_r + ‖xStar‖ := by linarith
        calc ‖p.2 - y‖ ≤ ‖p.2‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ R_K + (ρ_r + ‖xStar‖) := add_le_add hx_norm hy_norm
          _ = B_dist := by simp only [B_dist]; ring
      have hexp_arg : -(B_dist ^ 2) / (4 * (β * δ_K)) ≤ -‖p.2 - y‖ ^ 2 / (4 * (β * (T - p.1))) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        have hsq : ‖p.2 - y‖ ^ 2 ≤ B_dist ^ 2 := by nlinarith [norm_nonneg (p.2 - y)]
        exact div_le_div₀ (sq_nonneg _) hsq (by positivity) (by gcongr)
      exact mul_le_mul hpref_le (Real.exp_le_exp.2 hexp_arg) (Real.exp_pos _).le (by positivity)
    set I₁ : ℝ := ∫ y, Real.exp (-f y)
    have hI₁_pos : 0 < I₁ := integral_exp_neg_pos hf.basic
    set P_δ : ℝ := (4 * π * (β * δ_K)) ^ (-(d : ℝ) / 2)
    set C : ℝ := P_δ * Real.exp m_r * I₁ / (m_Kr * V_r)
    set c : ℝ := T * (m_r - (minVal f + ε_r)) / (2 * β)
    have hgap : 0 < m_r - (minVal f + ε_r) := by simp only [ε_r]; linarith
    refine ⟨C, by positivity, c, by positivity, T / (2 * β), by positivity, ?_⟩
    rintro lam ⟨hlam_pos, hlam_le⟩ p hp
    obtain ⟨ht_low, _, _⟩ := hK_bd p hp
    have ht_lt : p.1 < T := (hKT hp).1
    have ht_pos : 0 < T - p.1 := sub_pos.2 ht_lt
    have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam_pos
    have hM_pos : 0 < partitionFunc f T β lam := partitionFunc_pos hf.basic hT hβ hlam_pos
    have hh_pos : 0 < hLambda f T β lam p.1 p.2 := hLambda_pos hf.basic hT hβ hlam_pos ht_lt p.2
    have hden_eq : partitionFunc f T β lam * hLambda f T β lam p.1 p.2 =
        ∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y) := by
      rw [hLambda_eq_integral]; simp only [gibbsDensity_def, mul_div_assoc', integral_div]
      exact mul_div_cancel_left₀ _ hM_pos.ne'
    have hint_full : Integrable fun y ↦
        diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y) := by
      have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
          diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y) :=
        ((contDiff_diffHeatKernel (d := d) (k := 0) β (T - p.1)).continuous.comp
          (continuous_const.sub continuous_id)).mul
          (Real.continuous_exp.comp (continuous_const.mul hf.basic.contDiff.continuous))
      refine ((hf.basic.integrable_exp _ hα).const_mul
        ((4 * π * (β * (T - p.1))) ^ (-(d : ℝ) / 2))).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [norm_of_nonneg (mul_nonneg (diffHeatKernel_pos hβ ht_pos _).le (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (diffHeatKernel_le hβ ht_pos _) (Real.exp_pos _).le
    have hden_low : (m_Kr * V_r) * Real.exp (-invTemp T β lam * (minVal f + ε_r)) ≤
        partitionFunc f T β lam * hLambda f T β lam p.1 p.2 := by
      rw [hden_eq]
      calc (m_Kr * V_r) * Real.exp (-invTemp T β lam * (minVal f + ε_r))
          = ∫ _ in Metric.ball xStar ρ_r,
              m_Kr * Real.exp (-invTemp T β lam * (minVal f + ε_r)) := by
            rw [setIntegral_const, Measure.real, smul_eq_mul]; ring
        _ ≤ ∫ y in Metric.ball xStar ρ_r,
              diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y) :=
            setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              hint_full.integrableOn measurableSet_ball fun y hy ↦
              mul_le_mul (hker_low p hp y hy)
                (Real.exp_le_exp.2 (by nlinarith [hball_le y hy]))
                (Real.exp_pos _).le (diffHeatKernel_pos hβ ht_pos _).le
        _ ≤ ∫ y, diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y) :=
            setIntegral_le_integral hint_full
              (ae_of_all _ fun _ ↦ mul_nonneg (diffHeatKernel_pos hβ ht_pos _).le
                (Real.exp_pos _).le)
    have hnum_up : ∫ y in {y | r ≤ ‖y - xStar‖},
          diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y) ≤
        P_δ * (Real.exp (-(invTemp T β lam - 1) * m_r) * I₁) := by
      have hker_up : ∀ y, diffHeatKernel β (T - p.1) (p.2 - y) ≤ P_δ := fun y ↦
        (diffHeatKernel_le hβ ht_pos (p.2 - y)).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) hd_nonpos)
      calc ∫ y in {y | r ≤ ‖y - xStar‖},
              diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y)
          ≤ ∫ y in {y | r ≤ ‖y - xStar‖}, P_δ * Real.exp (-invTemp T β lam * f y) :=
            setIntegral_mono_on hint_full.integrableOn
              ((hf.basic.integrable_exp _ hα).const_mul _).integrableOn
              (measurableSet_outside_ball xStar r) fun y _ ↦
              mul_le_mul_of_nonneg_right (hker_up y) (Real.exp_pos _).le
        _ = P_δ * ∫ y in {y | r ≤ ‖y - xStar‖}, Real.exp (-invTemp T β lam * f y) :=
            integral_const_mul _ _
        _ ≤ P_δ * (Real.exp (-(invTemp T β lam - 1) * m_r) * I₁) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_exp_tail_le hf.basic hT hβ hlam_pos hlam_le hm_bound) (by positivity)
    have hcond_eq : ∀ y, condTermDensity f T β lam p.1 p.2 y =
        (diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y)) /
          (partitionFunc f T β lam * hLambda f T β lam p.1 p.2) := fun y ↦ by
      rw [condTermDensity_def, gibbsDensity_def]; field_simp [hM_pos.ne', hh_pos.ne']
    simp_rw [hcond_eq]; rw [integral_div]
    calc (∫ y in {y | r ≤ ‖y - xStar‖},
            diffHeatKernel β (T - p.1) (p.2 - y) * Real.exp (-invTemp T β lam * f y)) /
          (partitionFunc f T β lam * hLambda f T β lam p.1 p.2)
        ≤ (P_δ * (Real.exp (-(invTemp T β lam - 1) * m_r) * I₁)) /
          ((m_Kr * V_r) * Real.exp (-invTemp T β lam * (minVal f + ε_r))) :=
          div_le_div₀ (by positivity) hnum_up (by positivity) hden_low
      _ = C * Real.exp (-c / lam) := exp_ratio_bound_eq hβ.ne' hlam_pos.ne' (by positivity)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun _ _ p hp ↦ ?_⟩
    rw [hKne] at hp; exact False.elim hp

/-- **Proposition 3.6(b) (`Proposition \ref{conditional_mass_concentration}`, measure tail bound).**
For every compact `K ⊆ [0, T) × ℝ^d` and `r > 0`,
`sup_{(t,x) ∈ K} η_{λ,t,x}({y | ‖y - x^*‖ ≥ r}) ≤ C_{K,r} exp (-c_{K,r} / λ)` for small `λ`. -/
theorem condTermMeasure_tail_exp_le {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∃ c > 0, ∃ lam₀ > 0, ∀ lam ∈ Ioc 0 lam₀, ∀ p ∈ K,
      (condTermMeasure f T β lam p.1 p.2 {y | r ≤ ‖y - xStar‖}).toReal ≤
        C * Real.exp (-c / lam) := by
  obtain ⟨C, hC, c, hc, lam₀, hlam₀, hbound⟩ :=
    integral_condTermDensity_tail_exp_le hf hT hβ hK hKT hr
  have hS_meas := measurableSet_outside_ball xStar r
  refine ⟨C, hC, c, hc, lam₀, hlam₀, fun lam hlam p hp ↦ ?_⟩
  have ht_lt : p.1 < T := (hKT hp).1
  rw [condTermMeasure_def, withDensity_apply _ hS_meas,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_condTermDensity hf.basic hT hβ hlam.1 ht_lt p.2).integrableOn
      (ae_of_all _ fun y ↦ (condTermDensity_pos hf.basic hT hβ hlam.1 ht_lt p.2 y).le),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS_meas fun y _ ↦
      (condTermDensity_pos hf.basic hT hβ hlam.1 ht_lt p.2 y).le)]
  exact hbound lam hlam p hp

/-- **Theorem 3.7 (`Theorem \ref{conditional_low_temp}`).**
For every compact `K ⊆ [0, T) × ℝ^d` and every bounded continuous `φ : ℝ^d → ℝ`,
`∫ φ(y) η_{λ,t,x}(y) dy → φ(x^*)` as `λ ↓ 0`, uniformly for `(t, x) ∈ K`. -/
theorem tendsto_integral_condTermDensity_uniform {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : Continuous φ)
    {M : ℝ} (hφ_bd : ∀ y, ‖φ y‖ ≤ M) :
    TendstoUniformlyOn
      (fun lam (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦
        ∫ y, φ y * condTermDensity f T β lam p.1 p.2 y)
      (fun _ ↦ φ xStar) (𝓝[>] 0) K := by
  by_cases hKne : K.Nonempty
  · let α := {lam : ℝ // 0 < lam} × K
    let l : Filter α := comap (fun a : α ↦ a.1.1) (𝓝[>] 0)
    have hconc : ∀ r > 0, Tendsto
        (fun a : α ↦ (condTermMeasure f T β a.1.1 a.2.1.1 a.2.1.2 {y | r < ‖y - xStar‖}).toReal)
        l (𝓝 0) := by
      intro r hr
      obtain ⟨C, _, c, hc, lam₀, hlam₀, htail⟩ :=
        condTermMeasure_tail_exp_le hf hT hβ hK hKT hr
      have h_event : ∀ᶠ a : α in l,
          (condTermMeasure f T β a.1.1 a.2.1.1 a.2.1.2 {y | r < ‖y - xStar‖}).toReal ≤
            C * Real.exp (-c / a.1.1) := by
        refine eventually_comap.2 ?_
        filter_upwards [Ioc_mem_nhdsGT hlam₀] with lam hlam a ha_eq
        subst ha_eq
        have _ := isProbabilityMeasure_condTermMeasure hf.basic hT hβ a.1.2 (hKT a.2.2).1 a.2.1.2
        have hsub : {y : EuclideanSpace ℝ (Fin d) | r < ‖y - xStar‖} ⊆
            {y : EuclideanSpace ℝ (Fin d) | r ≤ ‖y - xStar‖} := fun _ (hy : r < _) ↦ hy.le
        exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
          (htail a.1.1 hlam a.2.1 a.2.2)
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) h_event
        ((tendsto_const_mul_exp_neg_div_zero C hc).comp tendsto_comap)
    have h_unif := tendsto_uniform_test (xStar := xStar) (l := l)
      (μ := fun a : α ↦ condTermMeasure f T β a.1.1 a.2.1.1 a.2.1.2)
      (fun a ↦ isProbabilityMeasure_condTermMeasure hf.basic hT hβ a.1.2 (hKT a.2.2).1 a.2.1.2)
      hconc (ℱ := fun _ : Unit ↦ φ) (fun _ ↦ hφ_cont.measurable)
      ⟨max M 0, le_max_right _ _, fun _ y ↦ by
        rw [← Real.norm_eq_abs]; exact (hφ_bd y).trans (le_max_left _ _)⟩
      (fun ε hε ↦ by
        obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hφ_cont.continuousAt ε hε
        refine ⟨r / 2, half_pos hr, fun _ y hy ↦ ?_⟩
        simpa only [Real.dist_eq] using
          (hball (by rw [dist_eq_norm]; linarith : dist y xStar < r)).le)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨s, hs, hs_sub⟩ := mem_comap.1 ((Metric.tendsto_nhds.1 h_unif) ε hε)
    filter_upwards [inter_mem hs self_mem_nhdsWithin] with lam ⟨hlam_s, hlam_pos⟩ p hp
    have ht_lt : p.1 < T := (hKT hp).1
    have ha : dist (⨆ _ : Unit,
        |∫ y, φ y ∂(condTermMeasure f T β lam p.1 p.2) - φ xStar|) 0 < ε :=
      hs_sub (a := (⟨lam, hlam_pos⟩, ⟨p, hp⟩)) hlam_s
    rw [ciSup_unique, condTermMeasure_def,
      integral_withDensity_ofReal_eq (continuous_condTermDensity hf.basic T β lam p.1 p.2)
        (fun y ↦ (condTermDensity_pos hf.basic hT hβ hlam_pos ht_lt p.2 y).le),
      Real.dist_eq, sub_zero, abs_abs] at ha
    rwa [Real.dist_eq, abs_sub_comm]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; rw [hKne]; exact tendstoUniformlyOn_empty

end ConditionalLowTemp

/-! ### 5. Uniform Low-Temperature Limits (`Theorem \ref{small_lambda}`) -/

section SmallLambdaFieldLimits

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Theorem 3.8(1) (`Theorem \ref{small_lambda}`, `\eqref{uniform_h}`).**
On any compact `K ⊆ [0, T) × ℝ^d`, `h_λ(t, x) → G_{T-t}(x - x^*)` uniformly as `λ ↓ 0`. -/
theorem tendsto_hLambda_small_lambda {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) :
    TendstoUniformlyOn
      (fun lam (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦ hLambda f T β lam p.1 p.2)
      (fun p ↦ diffHeatKernel β (T - p.1) (p.2 - xStar)) (𝓝[>] 0) K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨δ_K, hδ_K, _, _, _, _, hK_bd⟩ :=
      exists_compact_time_space_bounds hK hKne hKT
    set ℱ : K → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p y ↦ diffHeatKernel β (T - p.1.1) (p.1.2 - y)
    have hmeas : ∀ p : K, Measurable (ℱ p) := fun p ↦
      ((contDiff_diffHeatKernel (d := d) (k := 0) β (T - p.1.1)).continuous.comp
        (continuous_const.sub continuous_id)).measurable
    set M : ℝ := (4 * π * (β * δ_K)) ^ (-(d : ℝ) / 2)
    have hbdd : ∃ M' ≥ 0, ∀ (p : K) y, |ℱ p y| ≤ M' := by
      refine ⟨M, by positivity, fun p y ↦ ?_⟩
      obtain ⟨ht_low, _, _⟩ := hK_bd p.1 p.2
      have ht_pos : 0 < T - p.1.1 := lt_of_lt_of_le hδ_K ht_low
      rw [abs_of_pos (diffHeatKernel_pos hβ ht_pos _)]
      exact (diffHeatKernel_le hβ ht_pos _).trans
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
          (by linarith [Nat.cast_nonneg (α := ℝ) d]))
    have hΦ_cont : ContinuousOn
        (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          diffHeatKernel β (T - q.1.1) (q.1.2 - q.2))
        (K ×ˢ Metric.closedBall xStar 1) := fun q hq ↦ by
      obtain ⟨ht_low, _, _⟩ := hK_bd q.1 hq.1
      exact (continuousAt_diffHeatKernel_comp hβ
        (continuous_const.sub (continuous_fst.comp continuous_fst))
        (continuous_snd.comp continuous_fst) continuous_snd
        (lt_of_lt_of_le hδ_K ht_low)).continuousWithinAt
    have h_unif := tendsto_uniform_gibbsDensity hf hT hβ hmeas hbdd
      (equicontinuousAt_of_continuousOn_prod_closedBall hK hΦ_cont)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [h_unif ε hε] with lam hlam p hp
    have hp_lt := hlam ⟨p, hp⟩
    dsimp only [ℱ] at hp_lt; rw [← hLambda_eq_integral f T β lam p.1 p.2] at hp_lt
    rwa [Real.dist_eq, abs_sub_comm]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; rw [hKne]; exact tendstoUniformlyOn_empty

/-- **Theorem 3.8(2) (`Theorem \ref{small_lambda}`, `\eqref{eq:alambda-limit}`).**
On any compact `K ⊆ [0, T) × ℝ^d`, `a_λ(t, x) → x^*` uniformly as `λ ↓ 0`. -/
theorem tendsto_barycenter_small_lambda {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) :
    TendstoUniformlyOn
      (fun lam (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦ barycenter f T β lam p.1 p.2)
      (fun _ ↦ xStar) (𝓝[>] 0) K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨δ_K, hδ_K, M_T, hMT_ge, R_K, hRK, hK_bd⟩ :=
      exists_compact_time_space_bounds hK hKne hKT
    have hMT_pos : 0 < M_T := lt_of_lt_of_le hδ_K hMT_ge
    have hcoord_unif : ∀ i : Fin d, TendstoUniformlyOn
        (fun lam (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦
          ∫ y, (y i * diffHeatKernel β (T - p.1) (p.2 - y)) * gibbsDensity f T β lam y)
        (fun p ↦ xStar i * diffHeatKernel β (T - p.1) (p.2 - xStar)) (𝓝[>] 0) K := by
      intro i
      set ℱ : K → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun p y ↦ y i * diffHeatKernel β (T - p.1.1) (p.1.2 - y)
      have hmeas : ∀ p : K, Measurable (ℱ p) := fun p ↦
        ((EuclideanSpace.proj i).continuous.mul
          ((contDiff_diffHeatKernel (d := d) (k := 0) β (T - p.1.1)).continuous.comp
            (continuous_const.sub continuous_id))).measurable
      set P_max : ℝ := (4 * π * (β * δ_K)) ^ (-(d : ℝ) / 2)
      set M_coord : ℝ := P_max * (R_K + Real.sqrt (4 * (β * M_T) / 2))
      have hbdd : ∃ M' ≥ 0, ∀ (p : K) y, |ℱ p y| ≤ M' := by
        refine ⟨M_coord, by positivity, fun p y ↦ ?_⟩
        obtain ⟨ht_low, _, hx_norm⟩ := hK_bd p.1 p.2
        have ht_pos : 0 < T - p.1.1 := lt_of_lt_of_le hδ_K ht_low
        have hyi : |y i| ≤ R_K + ‖p.1.2 - y‖ := by
          have h1 : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
          have h2 : ‖y‖ ≤ ‖p.1.2‖ + ‖p.1.2 - y‖ := by
            simpa [sub_sub_cancel] using norm_sub_le p.1.2 (p.1.2 - y)
          linarith
        have hker_le : diffHeatKernel β (T - p.1.1) (p.1.2 - y) ≤
            P_max * Real.exp (-‖p.1.2 - y‖ ^ 2 / (4 * (β * M_T))) := by
          rw [diffHeatKernel_apply]
          have hpref : (4 * π * (β * (T - p.1.1))) ^ (-(d : ℝ) / 2) ≤ P_max :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
              (by linarith [Nat.cast_nonneg (α := ℝ) d])
          have hexp : Real.exp (-‖p.1.2 - y‖ ^ 2 / (4 * (β * (T - p.1.1)))) ≤
              Real.exp (-‖p.1.2 - y‖ ^ 2 / (4 * (β * M_T))) := by
            refine Real.exp_le_exp.2 ?_; rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
          exact mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
        have hker_pos := diffHeatKernel_pos hβ ht_pos (p.1.2 - y)
        rw [abs_mul, abs_of_pos hker_pos]
        calc |y i| * diffHeatKernel β (T - p.1.1) (p.1.2 - y)
            ≤ (R_K + ‖p.1.2 - y‖) * (P_max * Real.exp (-‖p.1.2 - y‖ ^ 2 / (4 * (β * M_T)))) :=
              mul_le_mul hyi hker_le hker_pos.le (by positivity)
          _ = P_max * (R_K * Real.exp (-‖p.1.2 - y‖ ^ 2 / (4 * (β * M_T))) +
                ‖p.1.2 - y‖ * Real.exp (-‖p.1.2 - y‖ ^ 2 / (4 * (β * M_T)))) := by ring
          _ ≤ P_max * (R_K * 1 + Real.sqrt (4 * (β * M_T) / 2)) := by
              gcongr
              · exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
                  (neg_nonpos.2 (sq_nonneg _)) (by positivity))
              · exact mul_exp_neg_sq_div_le (by positivity)
          _ = M_coord := by simp only [M_coord]; ring
      have hΦ_cont : ContinuousOn
          (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
            (EuclideanSpace.proj i) q.2 * diffHeatKernel β (T - q.1.1) (q.1.2 - q.2))
          (K ×ˢ Metric.closedBall xStar 1) := fun q hq ↦ by
        obtain ⟨ht_low, _, _⟩ := hK_bd q.1 hq.1
        have h1 : ContinuousAt (fun w : (ℝ × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d) ↦ (EuclideanSpace.proj i) w.2) q :=
          ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousAt
        have h2 := continuousAt_diffHeatKernel_comp hβ
          (continuous_const.sub (continuous_fst.comp continuous_fst))
          (continuous_snd.comp continuous_fst) continuous_snd (lt_of_lt_of_le hδ_K ht_low)
        exact (h1.mul h2).continuousWithinAt
      have h_unif := tendsto_uniform_gibbsDensity hf hT hβ hmeas hbdd
        (equicontinuousAt_of_continuousOn_prod_closedBall hK hΦ_cont)
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [h_unif ε hε] with lam hlam p hp
      have hp_lt := hlam ⟨p, hp⟩; dsimp only [ℱ] at hp_lt; rwa [Real.dist_eq, abs_sub_comm]
    set G₀ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ diffHeatKernel β (T - p.1) (p.2 - xStar)
    obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
      hK.exists_isMinOn hKne (continuousOn_diffHeatKernel_target hβ hKT xStar)
    set g_min : ℝ := G₀ p_min
    have hg_min : 0 < g_min :=
      diffHeatKernel_pos hβ (lt_of_lt_of_le hδ_K (hK_bd p_min hp_min_mem).1) _
    have hh_unif := Metric.tendstoUniformlyOn_iff.1 (tendsto_hLambda_small_lambda hf hT hβ hK hKT)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    set η : ℝ := (g_min / 2) * ε / ((d : ℝ) + 1 + ‖xStar‖)
    have hη : 0 < η := by positivity
    have hev_coords : ∀ᶠ lam in 𝓝[>] 0, ∀ i : Fin d, ∀ p ∈ K, dist (xStar i * G₀ p)
        (∫ y, (y i * diffHeatKernel β (T - p.1) (p.2 - y)) * gibbsDensity f T β lam y) < η :=
      eventually_all.2 fun i ↦ Metric.tendstoUniformlyOn_iff.1 (hcoord_unif i) η hη
    filter_upwards [self_mem_nhdsWithin, hh_unif (g_min / 2) (half_pos hg_min),
      hh_unif η hη, hev_coords] with lam (hlam_pos : 0 < lam) hh1 hh2 hcoords p hp
    have ht_lt : p.1 < T := (hKT hp).1
    have hh_pos : 0 < hLambda f T β lam p.1 p.2 := hLambda_pos hf.basic hT hβ hlam_pos ht_lt p.2
    have hh_low : g_min / 2 ≤ hLambda f T β lam p.1 p.2 := by
      have hdist : |G₀ p - hLambda f T β lam p.1 p.2| < g_min / 2 := by
        simpa only [Real.dist_eq] using hh1 p hp
      linarith [(abs_lt.1 hdist).2, show g_min ≤ G₀ p from hp_min hp]
    set num : EuclideanSpace ℝ (Fin d) :=
      ∫ y, (diffHeatKernel β (T - p.1) (p.2 - y) * gibbsDensity f T β lam y) • y
    have hint_num : Integrable fun y : EuclideanSpace ℝ (Fin d) ↦
        (diffHeatKernel β (T - p.1) (p.2 - y) * gibbsDensity f T β lam y) • y := by
      have h_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦
            (diffHeatKernel β (T - p.1) (p.2 - y) * gibbsDensity f T β lam y) • y) =
          hLambda f T β lam p.1 p.2 • fun y ↦ condTermDensity f T β lam p.1 p.2 y • y := by
        ext y
        simp only [Pi.smul_apply, condTermDensity_def, smul_smul, mul_div_cancel₀ _ hh_pos.ne']
      rw [h_eq]
      refine ((integrable_norm_pow_mul_condTermDensity hf.basic hT hβ hlam_pos ht_lt p.2 1).mono'
        ((continuous_condTermDensity hf.basic T β lam p.1 p.2).smul
          continuous_id).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)).smul _
      change ‖condTermDensity f T β lam p.1 p.2 y • y‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (condTermDensity_pos hf.basic hT hβ hlam_pos ht_lt p.2 y), pow_one, mul_comm]
    have hbary_eq : barycenter f T β lam p.1 p.2 = (hLambda f T β lam p.1 p.2)⁻¹ • num := by
      rw [barycenter_eq_integral hf.basic hT hβ hlam_pos ht_lt p.2]
      simp only [num, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [condTermDensity_def, smul_smul]; congr 1; field_simp [hh_pos.ne']
    have hnum_coord : ∀ i : Fin d, num i =
        ∫ y, (y i * diffHeatKernel β (T - p.1) (p.2 - y)) * gibbsDensity f T β lam y := fun i ↦ by
      have hproj := (EuclideanSpace.proj i).integral_comp_comm hint_num
      simp only [EuclideanSpace.coe_proj] at hproj; rw [← hproj]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    have hnum_diff : ‖num - G₀ p • xStar‖ ≤ (d : ℝ) * η := by
      calc ‖num - G₀ p • xStar‖ ≤ ∑ i : Fin d, |(num - G₀ p • xStar) i| := norm_le_sum_abs_coords _
        _ ≤ ∑ _ : Fin d, η := Finset.sum_le_sum fun i _ ↦ by
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hnum_coord i]
            have hdist : |xStar i * G₀ p - ∫ y, (y i * diffHeatKernel β (T - p.1) (p.2 - y)) *
                gibbsDensity f T β lam y| < η := by
              simpa only [Real.dist_eq] using hcoords i p hp
            rw [abs_sub_comm, mul_comm (G₀ p)]; exact hdist.le
        _ = (d : ℝ) * η := by simp
    have h_alg : barycenter f T β lam p.1 p.2 - xStar = (hLambda f T β lam p.1 p.2)⁻¹ •
        ((num - G₀ p • xStar) + (G₀ p - hLambda f T β lam p.1 p.2) • xStar) := by
      calc barycenter f T β lam p.1 p.2 - xStar
          = (hLambda f T β lam p.1 p.2)⁻¹ • num -
              ((hLambda f T β lam p.1 p.2)⁻¹ * hLambda f T β lam p.1 p.2) • xStar := by
            rw [hbary_eq, inv_mul_cancel₀ hh_pos.ne', one_smul]
        _ = _ := by module
    have hh2_le : |G₀ p - hLambda f T β lam p.1 p.2| ≤ η :=
      (by simpa only [Real.dist_eq] using hh2 p hp : |G₀ p - hLambda f T β lam p.1 p.2| < η).le
    rw [dist_eq_norm, norm_sub_rev, h_alg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hh_pos)]
    have hvec : ‖(num - G₀ p • xStar) + (G₀ p - hLambda f T β lam p.1 p.2) • xStar‖ ≤
        (d : ℝ) * η + η * ‖xStar‖ := by
      refine (norm_add_le _ _).trans (add_le_add hnum_diff ?_)
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hh2_le (norm_nonneg _)
    have hden_ne : (d : ℝ) + 1 + ‖xStar‖ ≠ 0 := by positivity
    have hg_ne : g_min / 2 ≠ 0 := (half_pos hg_min).ne'
    have hε_eq : (g_min / 2)⁻¹ * (((d : ℝ) + 1 + ‖xStar‖) * η) = ε := by
      simp only [η]; field_simp [hden_ne, hg_ne]
    calc (hLambda f T β lam p.1 p.2)⁻¹ *
            ‖(num - G₀ p • xStar) + (G₀ p - hLambda f T β lam p.1 p.2) • xStar‖
        ≤ (g_min / 2)⁻¹ * ((d : ℝ) * η + η * ‖xStar‖) :=
          mul_le_mul (inv_anti₀ (half_pos hg_min) hh_low) hvec (norm_nonneg _) (by positivity)
      _ < (g_min / 2)⁻¹ * (((d : ℝ) + 1 + ‖xStar‖) * η) := by
          have : 0 < (g_min / 2)⁻¹ := by positivity
          nlinarith
      _ = ε := hε_eq
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; rw [hKne]; exact tendstoUniformlyOn_empty

/-- **Theorem 3.8(3) (`Theorem \ref{small_lambda}`, optimal drift limit).**
On any compact `K ⊆ [0, T) × ℝ^d`, `u_λ^*(t, x) → -(x - x^*) / (T - t)` uniformly as `λ ↓ 0`. -/
theorem tendsto_optimalDrift_small_lambda {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) :
    TendstoUniformlyOn
      (fun lam (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦ optimalDrift f T β lam p.1 p.2)
      (fun p ↦ -((T - p.1)⁻¹ • (p.2 - xStar))) (𝓝[>] 0) K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨δ_K, hδ_K, _, _, _, _, hK_bd⟩ :=
      exists_compact_time_space_bounds hK hKne hKT
    have hbary_unif := Metric.tendstoUniformlyOn_iff.1
      (tendsto_barycenter_small_lambda hf hT hβ hK hKT)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      hbary_unif (ε * δ_K) (mul_pos hε hδ_K)] with lam (hlam_pos : 0 < lam) hbary p hp
    obtain ⟨ht_low, _, _⟩ := hK_bd p hp
    have ht_lt : p.1 < T := (hKT hp).1
    have ht_pos : 0 < T - p.1 := sub_pos.2 ht_lt
    rw [optimalDrift_eq_barycentric hf.basic hT hβ hlam_pos ht_lt p.2, one_div]
    have hdiff : -((T - p.1)⁻¹ • (p.2 - xStar)) -
        -((T - p.1)⁻¹ • (p.2 - barycenter f T β lam p.1 p.2)) =
        (T - p.1)⁻¹ • (xStar - barycenter f T β lam p.1 p.2) := by module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht_pos)]
    have hb_norm : ‖xStar - barycenter f T β lam p.1 p.2‖ < ε * δ_K := by
      simpa only [dist_eq_norm] using hbary p hp
    calc (T - p.1)⁻¹ * ‖xStar - barycenter f T β lam p.1 p.2‖
        ≤ δ_K⁻¹ * ‖xStar - barycenter f T β lam p.1 p.2‖ :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hδ_K ht_low) (norm_nonneg _)
      _ < δ_K⁻¹ * (ε * δ_K) := by gcongr
      _ = ε := by field_simp [hδ_K.ne']
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; rw [hKne]; exact tendstoUniformlyOn_empty

/-- **Theorem 3.8(4) (`Theorem \ref{small_lambda}`, value-function limit).**
On any compact `K ⊆ [0, T) × ℝ^d`, `V_λ(t, x) → f_*` uniformly as `λ ↓ 0`. -/
theorem tendsto_valueFun_small_lambda {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKT : K ⊆ Iio T ×ˢ univ) :
    TendstoUniformlyOn
      (fun lam (p : ℝ × EuclideanSpace ℝ (Fin d)) ↦ valueFun f T β lam p.1 p.2)
      (fun _ ↦ minVal f) (𝓝[>] 0) K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨δ_K, hδ_K, _, _, _, _, hK_bd⟩ :=
      exists_compact_time_space_bounds hK hKne hKT
    set G₀ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ diffHeatKernel β (T - p.1) (p.2 - xStar)
    have hG0_contOn := continuousOn_diffHeatKernel_target hβ hKT xStar
    obtain ⟨p_min, hp_min_mem, hp_min⟩ := hK.exists_isMinOn hKne hG0_contOn
    obtain ⟨p_max, hp_max_mem, hp_max⟩ := hK.exists_isMaxOn hKne hG0_contOn
    set g_min : ℝ := G₀ p_min
    set g_max : ℝ := G₀ p_max
    have hg_min : 0 < g_min := by
      obtain ⟨ht_low, _, _⟩ := hK_bd p_min hp_min_mem
      exact diffHeatKernel_pos hβ (lt_of_lt_of_le hδ_K ht_low) _
    have hg_max : g_min ≤ g_max := hp_min hp_max_mem
    set L : ℝ := max |Real.log (g_min / 2)| |Real.log (g_max + g_min / 2)| + 1
    have hL : 0 < L := by positivity
    have hh_unif := Metric.tendstoUniformlyOn_iff.1
      (tendsto_hLambda_small_lambda hf hT hβ hK hKT)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev_M : ∀ᶠ lam in 𝓝[>] 0,
        dist (minVal f) (-(2 * lam * β / T) * Real.log (partitionFunc f T β lam)) < ε / 2 :=
      (Metric.tendsto_nhds.1 (tendsto_neg_log_partitionFunc hf.basic hT hβ) (ε / 2)
        (half_pos hε)).mono fun lam h ↦ by rwa [dist_comm]
    set δ_lam : ℝ := (ε / 2) * T / (2 * β * L)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ_lam),
      hh_unif (g_min / 2) (half_pos hg_min), hev_M] with
      lam ⟨hlam_pos, hlam_lt⟩ hh_bd hM_bd p hp
    have hh_dist : |G₀ p - hLambda f T β lam p.1 p.2| < g_min / 2 := by
      simpa only [Real.dist_eq] using hh_bd p hp
    have hh_low : g_min / 2 ≤ hLambda f T β lam p.1 p.2 := by
      linarith [(abs_lt.1 hh_dist).2, show g_min ≤ G₀ p from hp_min hp]
    have hh_up : hLambda f T β lam p.1 p.2 ≤ g_max + g_min / 2 := by
      linarith [(abs_lt.1 hh_dist).1, show G₀ p ≤ g_max from hp_max hp]
    have hlog_abs : |Real.log (hLambda f T β lam p.1 p.2)| ≤ L := by
      have hL1 : |Real.log (g_min / 2)| ≤ L :=
        (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      have hL2 : |Real.log (g_max + g_min / 2)| ≤ L :=
        (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
      exact abs_le.2
        ⟨by linarith [neg_abs_le (Real.log (g_min / 2)), Real.log_le_log (half_pos hg_min) hh_low],
         by linarith [le_abs_self (Real.log (g_max + g_min / 2)),
           Real.log_le_log (by linarith) hh_up]⟩
    have hscale_pos : 0 < 2 * lam * β / T := by positivity
    have hterm1 : |-(2 * lam * β / T) * Real.log (hLambda f T β lam p.1 p.2)| < ε / 2 := by
      rw [abs_mul, abs_neg, abs_of_pos hscale_pos]
      calc (2 * lam * β / T) * |Real.log (hLambda f T β lam p.1 p.2)|
          ≤ (2 * lam * β / T) * L := mul_le_mul_of_nonneg_left hlog_abs hscale_pos.le
        _ < (2 * δ_lam * β / T) * L := by gcongr
        _ = ε / 2 := by simp only [δ_lam]; field_simp [hT.ne', hβ.ne', hL.ne']
    have hterm2 : |minVal f - -(2 * lam * β / T) * Real.log (partitionFunc f T β lam)| < ε / 2 := by
      simpa only [Real.dist_eq] using hM_bd
    rw [Real.dist_eq, valueFun_def, phiLambda_def]
    have hsplit : minVal f - ((lam / T) * (-2 * β * Real.log (hLambda f T β lam p.1 p.2)) -
          (2 * lam * β / T) * Real.log (partitionFunc f T β lam)) =
        (minVal f - -(2 * lam * β / T) * Real.log (partitionFunc f T β lam)) -
          (-(2 * lam * β / T) * Real.log (hLambda f T β lam p.1 p.2)) := by ring
    rw [hsplit]
    have := abs_sub (minVal f - -(2 * lam * β / T) * Real.log (partitionFunc f T β lam))
      (-(2 * lam * β / T) * Real.log (hLambda f T β lam p.1 p.2))
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; rw [hKne]; exact tendstoUniformlyOn_empty

end SmallLambdaFieldLimits

/-! ### 6. Non-Commutativity of Terminal and Low-Temperature Limits (`Remark \ref{non_commute}`) -/

section NonCommuteRemark

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Remark 3.9(1) (`Remark \ref{non_commute}`, non-commutativity away from `x^*`).**
At any point `x ≠ x^*` with `∇f(x) ≠ 0`, the terminal limit `-(T / λ) ∇f(x)` (`t ↑ T`) and the
low-temperature limit `-(x - x^*) / (T - t)` (`λ ↓ 0`) cannot coincide identically. -/
theorem non_commute_limits_ne {T : ℝ} {x xStar : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ xStar) (hgrad : gradient f x ≠ 0) :
    ¬ (∀ lam > 0, ∀ t < T, -(T / lam) • gradient f x = -((T - t)⁻¹ • (x - xStar))) := by
  intro hall
  have h1 := hall 1 zero_lt_one (T - 1) (by linarith)
  have h2 := hall 2 (by norm_num) (T - 1) (by linarith)
  rw [show T - (T - 1) = 1 by ring, inv_one, one_smul] at h1 h2; rw [div_one] at h1
  have hdiff : (T / 2) • gradient f x = 0 := by
    have hneg_inj : T • gradient f x = (T / 2) • gradient f x := by
      simpa only [neg_smul, neg_neg] using congrArg Neg.neg (h1.trans h2.symm)
    have : (T - T / 2) • gradient f x = 0 := by rw [sub_smul, hneg_inj, sub_self]
    simpa only [show T - T / 2 = T / 2 by ring] using this
  have hT_zero : T = 0 := (smul_eq_zero.1 hdiff).elim (fun h ↦ by linarith) (absurd · hgrad)
  rw [hT_zero, neg_zero, zero_smul] at h1
  exact hx (sub_eq_zero.1 (neg_eq_zero.1 h1.symm))

/-- **Remark 3.9(2) (`Remark \ref{non_commute}`, agreement at the global minimizer `x^*`).**
Under `UniqueMinAssumptions f xStar`, both limiting fields vanish at `x = x^*`. -/
theorem commute_limits_at_minimizer {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) (T lam t : ℝ) :
    -(T / lam) • gradient f xStar = 0 ∧ -((T - t)⁻¹ • (xStar - xStar)) = 0 := by
  have hloc : IsLocalMin f xStar := Filter.Eventually.of_forall hf.isMin
  have hgrad0 : gradient f xStar = 0 := TauCeti.gradient_eq_zero_iff.2 hloc.fderiv_eq_zero
  exact ⟨by rw [hgrad0, smul_zero], by simp⟩

end NonCommuteRemark

/-! ### 7. Process-Level Concentration and Exact-Initialization Corollaries -/

section ProcessCorollaries

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- **Corollary 3.10(a) (`Corollary \ref{terminal_process_concentration}`, mixture limit).**
If `ρ₀` is a probability measure supported in a compact set `K₀ ⊆ ℝ^d` (`ρ₀ K₀ᶜ = 0`), then for
every bounded continuous `φ : ℝ^d → ℝ`,
`∫ (∫ φ(y) η_{λ,0,x}(y) dy) dρ₀(x) → φ(x^*)` as `λ ↓ 0`. -/
theorem tendsto_integral_doob_mixture {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} (hK₀ : IsCompact K₀) (hρ₀_supp : ρ₀ K₀ᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : Continuous φ)
    {M : ℝ} (hφ_bd : ∀ y, ‖φ y‖ ≤ M) :
    Tendsto (fun lam ↦ ∫ x, (∫ y, φ y * condTermDensity f T β lam 0 x y) ∂ρ₀)
      (𝓝[>] 0) (𝓝 (φ xStar)) := by
  set K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {(0 : ℝ)} ×ˢ K₀
  have hK : IsCompact K := isCompact_singleton.prod hK₀
  have hKT : K ⊆ Iio T ×ˢ univ := by
    rintro ⟨t, x⟩ ⟨ht, _⟩; rw [mem_singleton_iff] at ht; exact ⟨by rw [ht]; exact hT, mem_univ x⟩
  have hunif := Metric.tendstoUniformlyOn_iff.1
    (tendsto_integral_condTermDensity_uniform hf hT hβ hK hKT hφ_cont hφ_bd)
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [self_mem_nhdsWithin, hunif (ε / 2) (half_pos hε)] with
    lam (hlam_pos : 0 < lam) hunif_lam
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, φ y * condTermDensity f T β lam 0 x y
  have hF_meas : StronglyMeasurable F := by
    have hker_cont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        diffHeatKernel β (T - 0) (p.1 - p.2) * gibbsDensity f T β lam p.2 :=
      ((contDiff_diffHeatKernel (d := d) (k := 0) β (T - 0)).continuous.comp
        (continuous_fst.sub continuous_snd)).mul
        ((continuous_gibbsDensity hf.basic T β lam).comp continuous_snd)
    have hF_eq : F = fun x ↦
        (∫ y, φ y * (diffHeatKernel β (T - 0) (x - y) * gibbsDensity f T β lam y)) /
        (∫ y, diffHeatKernel β (T - 0) (x - y) * gibbsDensity f T β lam y) := by
      ext x; simp only [F, condTermDensity_def, hLambda_eq_integral f T β lam 0 x,
        mul_div_assoc', integral_div]
    rw [hF_eq]
    exact ((hφ_cont.comp continuous_snd).mul hker_cont).stronglyMeasurable.integral_prod_right'.div
      hker_cont.stronglyMeasurable.integral_prod_right'
  have hF_bd : ∀ x, |F x| ≤ M₀ := fun x ↦ by
    have hint_d := integrable_condTermDensity hf.basic hT hβ hlam_pos hT x
    have hpt : ∀ y, ‖φ y * condTermDensity f T β lam 0 x y‖ ≤
        M₀ * condTermDensity f T β lam 0 x y := fun y ↦ by
      rw [norm_mul, Real.norm_of_nonneg (condTermDensity_pos hf.basic hT hβ hlam_pos hT x y).le]
      exact mul_le_mul_of_nonneg_right ((hφ_bd y).trans (le_max_left _ _))
        (condTermDensity_pos hf.basic hT hβ hlam_pos hT x y).le
    have hint_p : Integrable (fun y ↦ φ y * condTermDensity f T β lam 0 x y) :=
      (hint_d.const_mul M₀).mono'
        (hφ_cont.measurable.aestronglyMeasurable.mul hint_d.aestronglyMeasurable)
        (ae_of_all _ hpt)
    have h1 : ∫ y, ‖φ y * condTermDensity f T β lam 0 x y‖ ≤ M₀ :=
      (integral_mono hint_p.norm (hint_d.const_mul M₀) hpt).trans_eq
        (by rw [integral_const_mul, integral_condTermDensity hf.basic hT hβ hlam_pos hT x, mul_one])
    exact ((Real.norm_eq_abs _).symm.trans_le
      (norm_integral_le_integral_norm (fun y ↦ φ y * condTermDensity f T β lam 0 x y))).trans h1
  have hint_F : Integrable F ρ₀ := Integrable.of_bound hF_meas.aestronglyMeasurable M₀
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hF_bd x)
  have hint_c : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ φ xStar) ρ₀ := integrable_const _
  rw [Real.dist_eq, show ∫ x, F x ∂ρ₀ - φ xStar = ∫ x, (F x - φ xStar) ∂ρ₀ by
    rw [integral_sub hint_F hint_c, integral_const, probReal_univ, one_smul]]
  have hbound_int : |∫ x, (F x - φ xStar) ∂ρ₀| ≤ ε / 2 := by
    calc |∫ x, (F x - φ xStar) ∂ρ₀| ≤ ∫ x, ‖F x - φ xStar‖ ∂ρ₀ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ F x - φ xStar)
      _ ≤ ∫ _ : EuclideanSpace ℝ (Fin d), (ε / 2) ∂ρ₀ := by
          refine integral_mono_ae (hint_F.sub hint_c).norm (integrable_const _) ?_
          filter_upwards [ae_iff.2 hρ₀_supp] with x hx
          have hdist : |φ xStar - F x| < ε / 2 := by
            simpa only [Real.dist_eq, F] using hunif_lam (0, x) ⟨mem_singleton 0, hx⟩
          rw [Real.norm_eq_abs, abs_sub_comm]; exact hdist.le
      _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
  linarith

/-- **Corollary 3.10(b) (`Corollary \ref{terminal_process_concentration}`, Doob terminal kernel).**
Equivalently, in terms of the terminal Doob transition kernel `doobKernel f T β lam 0 x T y`
(via `doobKernel_T`), `∫ (∫ φ(y) p_λ^*(0, x; T, y) dy) dρ₀(x) → φ(x^*)` as `λ ↓ 0`. -/
theorem tendsto_integral_doobKernel_T_mixture {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    {K₀ : Set (EuclideanSpace ℝ (Fin d))} (hK₀ : IsCompact K₀) (hρ₀_supp : ρ₀ K₀ᶜ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : Continuous φ)
    {M : ℝ} (hφ_bd : ∀ y, ‖φ y‖ ≤ M) :
    Tendsto (fun lam ↦ ∫ x, (∫ y, φ y * doobKernel f T β lam 0 x T y) ∂ρ₀)
      (𝓝[>] 0) (𝓝 (φ xStar)) := by
  have heq : (fun lam ↦ ∫ x, (∫ y, φ y * doobKernel f T β lam 0 x T y) ∂ρ₀) =
      fun lam ↦ ∫ x, (∫ y, φ y * condTermDensity f T β lam 0 x y) ∂ρ₀ := by
    ext lam
    refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    dsimp only; rw [doobKernel_T f T β lam 0 x y]
  rw [heq]; exact tendsto_integral_doob_mixture hf hT hβ hK₀ hρ₀_supp hφ_cont hφ_bd

/-- **Corollary 3.11(a) (`Corollary \ref{objective_exact_init}`, Gibbs objective limit).**
Under `UniqueMinAssumptions f xStar`, `∫ f(y) π_λ(y) dy → f_*` as `λ ↓ 0`. -/
theorem tendsto_integral_f_gibbsDensity {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) :
    Tendsto (fun lam ↦ ∫ y, f y * gibbsDensity f T β lam y) (𝓝[>] 0) (𝓝 (minVal f)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1
    hf.basic.contDiff.continuous.continuousAt (ε / 2) (half_pos hε)
  set r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  have hf_ball : ∀ y, ‖y - xStar‖ ≤ r' → f y ≤ minVal f + ε / 2 := fun y hy ↦ by
    have hdist : |f y - f xStar| < ε / 2 := by
      rw [← Real.dist_eq]; refine hball ?_; rw [dist_eq_norm]; linarith [show r' = r / 2 from rfl]
    linarith [(abs_lt.1 hdist).2, hf.minVal_eq]
  obtain ⟨m_r, hm_r, hm_bound⟩ := exists_inf_outside_ball_gt hf hr'
  set ε_r : ℝ := (m_r - minVal f) / 2
  have hε_r : 0 < ε_r := half_pos (sub_pos.2 hm_r)
  obtain ⟨ρ, hρ, hball_le⟩ := exists_ball_f_le hf.basic hf.minVal_eq.symm hε_r
  set V_ρ : ℝ := (volume (Metric.ball xStar ρ)).toReal
  have hV_pos : 0 < V_ρ := ball_volume_toReal_pos hρ
  set J₁ : ℝ := ∫ y, |f y| * Real.exp (-f y)
  have hint_J₁ : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ |f y| * Real.exp (-f y)) := by
    simpa only [neg_one_mul] using hf.basic.integrable_abs_mul_exp zero_lt_one
  have hJ₁_nonneg : 0 ≤ J₁ := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  set C_obj : ℝ := 1 * Real.exp m_r * J₁ / V_ρ
  set c_obj : ℝ := T * (m_r - (minVal f + ε_r)) / (2 * β)
  have hgap : 0 < m_r - (minVal f + ε_r) := by simp only [ε_r]; linarith
  obtain ⟨C_r, _, c_r, hcr, lam_r, hlamr, htail_pi⟩ :=
    integral_gibbsDensity_tail_exp_le hf hT hβ hr'
  have htend_obj : Tendsto (fun lam : ℝ ↦
      |minVal f + ε / 2| * (C_r * Real.exp (-c_r / lam)) + C_obj * Real.exp (-c_obj / lam))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_mul_exp_neg_div_zero C_r hcr).const_mul |minVal f + ε / 2|).add
        (tendsto_const_mul_exp_neg_div_zero C_obj (c := c_obj) (by positivity))
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < T / (2 * β)), Ioc_mem_nhdsGT hlamr,
    Metric.tendsto_nhds.1 htend_obj (ε / 2) (half_pos hε)] with
    lam ⟨hlam_pos, hlam_le⟩ hlam_r hsmall
  have hα : 0 < invTemp T β lam := invTemp_pos hT hβ hlam_pos
  have hint_pi := integrable_gibbsDensity hf.basic hT hβ hlam_pos
  have hint_abs_fpi := integrable_abs_mul_gibbsDensity hf.basic hT hβ hlam_pos
  have hint_fpi : Integrable (fun y ↦ f y * gibbsDensity f T β lam y) := by
    have hcont := hf.basic.contDiff.continuous.mul (continuous_gibbsDensity hf.basic T β lam)
    refine hint_abs_fpi.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gibbsDensity_pos hf.basic hT hβ hlam_pos y)]
  have h_lower : minVal f ≤ ∫ y, f y * gibbsDensity f T β lam y := by
    calc minVal f = ∫ y, minVal f * gibbsDensity f T β lam y := by
          rw [integral_const_mul, integral_gibbsDensity hf.basic hT hβ hlam_pos, mul_one]
      _ ≤ ∫ y, f y * gibbsDensity f T β lam y :=
          integral_mono (hint_pi.const_mul _) hint_fpi fun y ↦
            mul_le_mul_of_nonneg_right (hf.basic.minVal_le y)
              (gibbsDensity_pos hf.basic hT hβ hlam_pos y).le
  set B : Set (EuclideanSpace ℝ (Fin d)) := {y | ‖y - xStar‖ ≤ r'}
  have hB_meas : MeasurableSet B :=
    isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
      |>.measurableSet
  have hS_meas := measurableSet_outside_ball xStar r'
  have hBc_sub : Bᶜ ⊆ {y : EuclideanSpace ℝ (Fin d) | r' ≤ ‖y - xStar‖} :=
    fun _ (hy : ¬ _ ≤ _) ↦ le_of_not_ge hy
  have hB_int : ∫ y in B, f y * gibbsDensity f T β lam y ≤
      minVal f + ε / 2 + |minVal f + ε / 2| * (C_r * Real.exp (-c_r / lam)) := by
    have h1 : ∫ y in B, f y * gibbsDensity f T β lam y ≤
        (minVal f + ε / 2) * ∫ y in B, gibbsDensity f T β lam y := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_fpi.integrableOn
        (hint_pi.const_mul _).integrableOn hB_meas fun y hy ↦
        mul_le_mul_of_nonneg_right (hf_ball y hy) (gibbsDensity_pos hf.basic hT hβ hlam_pos y).le
    have hsplit_pi : ∫ y in B, gibbsDensity f T β lam y =
        1 - ∫ y in Bᶜ, gibbsDensity f T β lam y := by
      have hsum := integral_add_compl hB_meas hint_pi
      rw [integral_gibbsDensity hf.basic hT hβ hlam_pos] at hsum; linarith
    have htail_Bc : ∫ y in Bᶜ, gibbsDensity f T β lam y ≤ C_r * Real.exp (-c_r / lam) :=
      (setIntegral_mono_set hint_pi.integrableOn
        (ae_of_all _ fun y ↦ (gibbsDensity_pos hf.basic hT hβ hlam_pos y).le)
        (Eventually.of_forall hBc_sub)).trans (htail_pi lam hlam_r)
    have htail_nonneg : 0 ≤ ∫ y in Bᶜ, gibbsDensity f T β lam y :=
      setIntegral_nonneg hB_meas.compl fun y _ ↦ (gibbsDensity_pos hf.basic hT hβ hlam_pos y).le
    rw [hsplit_pi] at h1
    have hneg := neg_le_abs (minVal f + ε / 2)
    have h3 : |minVal f + ε / 2| * ∫ y in Bᶜ, gibbsDensity f T β lam y ≤
        |minVal f + ε / 2| * (C_r * Real.exp (-c_r / lam)) := by gcongr
    nlinarith
  have hBc_int : ∫ y in Bᶜ, f y * gibbsDensity f T β lam y ≤ C_obj * Real.exp (-c_obj / lam) := by
    have hα1 : 1 ≤ invTemp T β lam := by
      rw [invTemp_def, le_div_iff₀ (by positivity)]
      have hmul : lam * (2 * β) ≤ T / (2 * β) * (2 * β) :=
        mul_le_mul_of_nonneg_right hlam_le (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith
    have hlow_M := partitionFunc_ge_of_ball_le hf.basic hT hβ hlam_pos hball_le
    have hnum_abs : ∫ y in {y | r' ≤ ‖y - xStar‖}, |f y| * Real.exp (-invTemp T β lam * f y) ≤
        1 * (Real.exp (-(invTemp T β lam - 1) * m_r) * J₁) := by
      rw [one_mul, ← integral_const_mul]
      refine (setIntegral_mono_on (hf.basic.integrable_abs_mul_exp hα).integrableOn
        (hint_J₁.const_mul _).integrableOn hS_meas fun y hy ↦ ?_).trans
        (setIntegral_le_integral (hint_J₁.const_mul _)
          (ae_of_all _ fun _ ↦ by positivity))
      have hfy := hm_bound y hy
      have hexp_le : Real.exp (-invTemp T β lam * f y) ≤
          Real.exp (-(invTemp T β lam - 1) * m_r) * Real.exp (-f y) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      calc |f y| * Real.exp (-invTemp T β lam * f y)
          ≤ |f y| * (Real.exp (-(invTemp T β lam - 1) * m_r) * Real.exp (-f y)) :=
            mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
        _ = Real.exp (-(invTemp T β lam - 1) * m_r) * (|f y| * Real.exp (-f y)) := by ring
    calc ∫ y in Bᶜ, f y * gibbsDensity f T β lam y
        ≤ ∫ y in {y | r' ≤ ‖y - xStar‖}, |f y| * gibbsDensity f T β lam y :=
          (setIntegral_mono_on hint_fpi.integrableOn hint_abs_fpi.integrableOn hB_meas.compl
            fun y _ ↦ mul_le_mul_of_nonneg_right (le_abs_self _)
              (gibbsDensity_pos hf.basic hT hβ hlam_pos y).le).trans
          (setIntegral_mono_set hint_abs_fpi.integrableOn
            (ae_of_all _ fun y ↦ mul_nonneg (abs_nonneg _)
              (gibbsDensity_pos hf.basic hT hβ hlam_pos y).le) (Eventually.of_forall hBc_sub))
      _ = (∫ y in {y | r' ≤ ‖y - xStar‖}, |f y| * Real.exp (-invTemp T β lam * f y)) /
            partitionFunc f T β lam := by simp only [gibbsDensity_def, mul_div_assoc', integral_div]
      _ ≤ (1 * (Real.exp (-(invTemp T β lam - 1) * m_r) * J₁)) /
            (V_ρ * Real.exp (-invTemp T β lam * (minVal f + ε_r))) :=
          div_le_div₀ (by positivity) hnum_abs (by positivity) hlow_M
      _ = C_obj * Real.exp (-c_obj / lam) := exp_ratio_bound_eq hβ.ne' hlam_pos.ne' hV_pos.ne'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have h_upper : ∫ y, f y * gibbsDensity f T β lam y < minVal f + ε := by
    rw [← integral_add_compl hB_meas hint_fpi]; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Corollary 3.11(b) (`Corollary \ref{objective_exact_init}`, exact initialization identity).**
Under exact optimal initialization `h_λ(0, ·)`, the expected terminal objective equals the Gibbs
expectation: `∫ h_λ(0, x) (∫ f(y) ∂doobMeasure f T β lam 0 x T) dx = ∫ f(y) π_λ(y) dy`
(extending `integral_hLambda_zero_mul_doobMeasure_T` to the coercive objective `f`). -/
theorem integral_hLambda_zero_mul_doobMeasure_T_f (hf : BasicAssumptions f) {T β lam : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hlam : 0 < lam) :
    ∫ x, hLambda f T β lam 0 x * ∫ y, f y ∂doobMeasure f T β lam 0 x T =
      ∫ y, f y * gibbsDensity f T β lam y := by
  have hF_cont : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      diffHeatKernel β T (p.1 - p.2) * (f p.2 * gibbsDensity f T β lam p.2) :=
    ((contDiff_diffHeatKernel (d := d) (k := 0) β T).continuous.comp
      (continuous_fst.sub continuous_snd)).mul
      ((hf.contDiff.continuous.mul (continuous_gibbsDensity hf T β lam)).comp continuous_snd)
  have hF_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      diffHeatKernel β T (p.1 - p.2) * (f p.2 * gibbsDensity f T β lam p.2))
      (volume.prod volume) := by
    rw [integrable_prod_iff' hF_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · dsimp only; exact ((integrable_diffHeatKernel hβ hT).comp_sub_right y).mul_const _
    · have hnorm_eq : (fun y ↦ ∫ x,
          ‖diffHeatKernel β T (x - y) * (f y * gibbsDensity f T β lam y)‖) =
          fun y ↦ |f y| * gibbsDensity f T β lam y := by
        ext y
        simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (diffHeatKernel_pos hβ hT _),
          abs_of_pos (gibbsDensity_pos hf hT hβ hlam y), integral_mul_const,
          integral_sub_right_eq_self (diffHeatKernel β T) y, integral_diffHeatKernel hβ hT, one_mul]
      rw [hnorm_eq]; exact integrable_abs_mul_gibbsDensity hf hT hβ hlam
  have h_inner : ∀ x, hLambda f T β lam 0 x * ∫ y, f y ∂doobMeasure f T β lam 0 x T =
      ∫ y, diffHeatKernel β T (x - y) * (f y * gibbsDensity f T β lam y) := fun x ↦ by
    have hh0 : hLambda f T β lam 0 x ≠ 0 := (hLambda_pos hf hT hβ hlam hT x).ne'
    rw [doobMeasure_T, condTermMeasure_def,
      integral_withDensity_ofReal_eq (continuous_condTermDensity hf T β lam 0 x)
        (fun y ↦ (condTermDensity_pos hf hT hβ hlam hT x y).le), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [condTermDensity_def, sub_zero]; field_simp [hh0]
  simp_rw [h_inner]; rw [integral_integral_swap hF_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [integral_mul_const, integral_sub_right_eq_self (diffHeatKernel β T) y,
    integral_diffHeatKernel hβ hT, one_mul]

/-- **Corollary 3.11(c) (`Corollary \ref{objective_exact_init}`, process-level convergence).**
Under `UniqueMinAssumptions f xStar` and exact optimal initialization `h_λ(0, ·)`,
`E[f(X_T^λ)] → f_*` as `λ ↓ 0`. -/
theorem tendsto_integral_hLambda_zero_mul_doobMeasure_T_f {xStar : EuclideanSpace ℝ (Fin d)}
    (hf : UniqueMinAssumptions f xStar) {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) :
    Tendsto (fun lam ↦ ∫ x, hLambda f T β lam 0 x * ∫ y, f y ∂doobMeasure f T β lam 0 x T)
      (𝓝[>] 0) (𝓝 (minVal f)) := by
  refine (tendsto_integral_f_gibbsDensity hf hT hβ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam_pos : 0 < lam)
  exact (integral_hLambda_zero_mul_doobMeasure_T_f hf.basic hT hβ hlam_pos).symm

end ProcessCorollaries

end Papers.arxiv_2605_24485

end
