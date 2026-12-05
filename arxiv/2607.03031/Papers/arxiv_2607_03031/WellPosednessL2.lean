module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.LinearHeat

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Agmon Inequality, Difference Estimates, and $L^2$-Mild Uniqueness

This module proves the 1D Agmon inequality, mild-solution restriction/concatenation properties, and
unified contraction/uniqueness estimates for the shifted and boundary-coupled Allen–Cahn systems on
$(0, 1)$ under standard Lean axioms (local/maximal existence and blow-up alternatives for Appendix
A.1 Lemmas A.3 and A.4 are established in `WellPosednessL2Existence`):

1. **One-dimensional Agmon inequality (`agmon_unitInterval_of_trace_one_zero`)**: for any
   `u ∈ H^1(0, 1)` with vanishing right endpoint trace `u(1) = 0`,
   `‖u‖_{L^∞(0, 1)}^2 ≤ 2 ‖u‖_{L^2(0, 1)} ‖u_x‖_{L^2(0, 1)}`.
2. **Mild solution restriction, concatenation, and uniqueness**: `mono_Icc`, `trans`, and
   `eqOn` uniqueness theorems for `IsDirichletHeatMildSolOn`, `IsShiftedMildSolOn`, and
   `IsAllenCahnMildSolOn`.
3. **Unified step difference bounds (`mildStep_diff_bounds`)**: contraction estimates in
   `C([s₁, s₂]; \mathcal{H}) \cap L^2(s₁, s₂; \mathcal{H}^1)` used for both global uniqueness and
   Picard fixed-point local existence.

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`:
- Section 4: `agmon_unitInterval_of_trace_one_zero`.
- Appendix A.1:
  `mildStep_diff_bounds`, `eqOn_shiftedMildSolOn_lipschitzFeedback`,
  `eqOn_shiftedMildSolOn_boundedControl`, `eqOn_allenCahnMildSolOn_lipschitzFeedback`,
  `eqOn_allenCahnMildSolOn_boundedControl`.

## Formalization Notes

None.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

public section

noncomputable section

namespace Papers.arxiv_2607_03031

/-! ### Section 1: 1D Agmon Inequality and Shifted Cubic Nemytskii Bounds -/

private lemma integral_abs_mul_abs_le_norm_mul_norm {f g : UnitIntervalL2} :
    ∫ x in Ioo (0 : ℝ) 1, |f x| * |g x| ≤ ‖f‖ * ‖g‖ := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hf_abs : MemLp (fun x ↦ |f x|) 2 μ := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp f).norm
  have hg_abs : MemLp (fun x ↦ |g x|) 2 μ := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp g).norm
  have hnorm : ∀ (u : UnitIntervalL2) (hu : MemLp (fun x ↦ |u x|) 2 μ),
      ‖hu.toLp (fun x ↦ |u x|)‖ = ‖u‖ := fun u hu ↦ by
    rw [Lp.norm_toLp, Lp.norm_def]; congr 1
    simpa only [Real.norm_eq_abs] using
      (eLpNorm_norm (f := (u : ℝ → ℝ)) (p := 2) (μ := μ) (Lp.aestronglyMeasurable u))
  have hinner : ⟪hf_abs.toLp _, hg_abs.toLp _⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, |f x| * |g x| := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf_abs.coeFn_toLp, hg_abs.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hinner, ← hnorm f hf_abs, ← hnorm g hg_abs]
  exact real_inner_le_norm _ _

/-- Pointwise 1D Agmon bound on `[0, 1]` for `u ∈ H^1(0, 1)` with vanishing right trace `u(1) = 0`:
`|u(x)|^2 ≤ 2 ‖u‖_{L^2(0,1)} ‖u_x‖_{L^2(0,1)}` for all `x ∈ [0, 1]`. -/
theorem abs_intervalRepresentativeL_sq_le_two_mul_norm_of_trace_one_zero (u : UnitIntervalH1)
    (h1 : (TauCeti.W1p.intervalTraceL zero_lt_one u).2 = 0) (x : Icc (0 : ℝ) 1) :
    |TauCeti.W1p.intervalRepresentativeL zero_lt_one u x| ^ 2 ≤
      2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := by
  let w : ℝ → ℝ :=
    fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one t)
  have hw_ac : AbsolutelyContinuousOnInterval w x.1 1 :=
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one u).mono
      (by rw [uIcc_of_le x.2.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc x.2.1 le_rfl)
  have hw_der : ∀ᵐ τ, τ ∈ uIoc x.1 1 → HasDerivAt w (TauCeti.W1p.gradient u τ) τ :=
    (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one u).mono fun τ hτ hmem ↦ hτ <|
      by rw [uIoc_of_le zero_le_one]; rw [uIoc_of_le x.2.2] at hmem
         exact ⟨lt_of_le_of_lt x.2.1 hmem.1, hmem.2⟩
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hw_ac hw_ac hw_der hw_der
  have hw1 : w 1 = 0 := by
    dsimp only [w]; rw [projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)]
    simpa only [TauCeti.W1p.intervalTraceL_apply] using h1
  have hwx : w x.1 = TauCeti.W1p.intervalRepresentativeL zero_lt_one u x := by
    dsimp only [w]; rw [projIcc_of_mem zero_le_one x.2]
  have hint_eq : ∫ τ in x.1..1, TauCeti.W1p.gradient u τ * w τ =
      ∫ τ in x.1..1, w τ * TauCeti.W1p.gradient u τ :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hw1, hwx, hint_eq] at hibp
  have hsq : |TauCeti.W1p.intervalRepresentativeL zero_lt_one u x| ^ 2 =
      2 * |∫ τ in x.1..1, w τ * TauCeti.W1p.gradient u τ| := by
    rw [sq_abs]
    have hneg : ∫ τ in x.1..1, w τ * TauCeti.W1p.gradient u τ ≤ 0 := by
      linarith [sq_nonneg (TauCeti.W1p.intervalRepresentativeL zero_lt_one u x)]
    rw [abs_of_nonpos hneg]; linarith
  have hm_prod : Integrable (fun τ ↦ |w τ * TauCeti.W1p.gradient u τ|)
      (volume.restrict (Ioc 0 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine (((Lp.memLp (TauCeti.W1p.value u)).integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient u))).norm).congr ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u] with τ hτ
    dsimp only [w]; rw [Real.norm_eq_abs, Pi.mul_apply, hτ]
  have hle_int : |∫ τ in x.1..1, w τ * TauCeti.W1p.gradient u τ| ≤
      ∫ τ in Ioo (0 : ℝ) 1, |TauCeti.W1p.value u τ| * |TauCeti.W1p.gradient u τ| := by
    refine (intervalIntegral.abs_integral_le_integral_abs x.2.2).trans ?_
    rw [intervalIntegral.integral_of_le x.2.2]
    refine (setIntegral_mono_set hm_prod (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall fun τ (hτ : τ ∈ Ioc x.1 1) ↦
        (⟨lt_of_le_of_lt x.2.1 hτ.1, hτ.2⟩ : τ ∈ Ioc 0 1))).trans_eq ?_
    rw [integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u] with τ hτ
    dsimp only [w]; rw [← hτ, abs_mul]
  rw [hsq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle_int.trans integral_abs_mul_abs_le_norm_mul_norm) zero_le_two

/-- **1D Agmon inequality** (`\eqref{AG610}`): for `u ∈ H^1(0, 1)` with vanishing right trace
`(W1p.intervalTraceL zero_lt_one u).2 = 0`, almost everywhere on `(0, 1)` we have
`|W1p.value u x| ^ 2 ≤ 2 * ‖W1p.value u‖ * ‖W1p.gradient u‖`. -/
theorem agmon_unitInterval_of_trace_one_zero (u : UnitIntervalH1)
    (h1 : (TauCeti.W1p.intervalTraceL zero_lt_one u).2 = 0) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      |TauCeti.W1p.value u x| ^ 2 ≤ 2 * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient u‖ := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u,
    ae_restrict_mem measurableSet_Ioo] with x hx hx_ioo
  rw [hx]
  exact abs_intervalRepresentativeL_sq_le_two_mul_norm_of_trace_one_zero u h1
    (projIcc 0 1 zero_le_one x)

/-- Agmon inequality specialized to `w ∈ H^1_0(0, 1)`. -/
theorem agmon_unitIntervalH10 (w : UnitIntervalH10) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      |TauCeti.W1p.value (w : UnitIntervalH1) x| ^ 2 ≤
        2 * ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ *
          ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ :=
  agmon_unitInterval_of_trace_one_zero (w : UnitIntervalH1)
    (by rw [intervalTraceL_unitIntervalH10_eq_zero w]; rfl)

/-- Almost-everywhere pointwise bound `|(boundaryLiftOp a) x| ≤ |a|` on `(0, 1)`. -/
theorem ae_abs_boundaryLiftOp_le (a : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |(boundaryLiftOp a) x| ≤ |a| := by
  have hcoe : (boundaryLiftOp a : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ a * boundaryProfileFun x := by
    rw [boundaryLiftOp_apply, boundaryProfileL2_def]
    filter_upwards [Lp.coeFn_smul a (memLp_boundaryProfileFun.toLp boundaryProfileFun),
      memLp_boundaryProfileFun.coeFn_toLp] with x hsm hfn
    rw [hsm, Pi.smul_apply, smul_eq_mul, hfn]
  filter_upwards [hcoe] with x hx
  rw [hx, abs_mul, boundaryProfileFun_def]
  exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one _)

/-- Pointwise a.e. Agmon bound for the shifted field `D a + w` with `w ∈ H^1_0(0, 1)`. -/
theorem ae_abs_shifted_le (w : UnitIntervalH10) (a : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      |(boundaryLiftOp a + TauCeti.W1p.value (w : UnitIntervalH1)) x| ≤
        |a| + Real.sqrt (2 * ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ *
          ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖) := by
  filter_upwards [Lp.coeFn_add (boundaryLiftOp a) (TauCeti.W1p.value (w : UnitIntervalH1)),
    ae_abs_boundaryLiftOp_le a, agmon_unitIntervalH10 w] with x hadd ha hw
  rw [hadd, Pi.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  exact Real.le_sqrt_of_sq_le hw

/-- Quadratic bound on `(|a| + √(2 ‖w‖_{L^2} ‖w_x‖_{L^2}))^2`. -/
theorem agmon_shifted_sq_le (w : UnitIntervalH10) (a : ℝ) :
    (|a| + Real.sqrt (2 * ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ *
      ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖)) ^ 2 ≤
      2 * a ^ 2 + 4 * ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ *
        ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ := by
  have hsq : Real.sqrt (2 * ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ *
      ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖) ^ 2 =
      2 * ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ *
        ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ := Real.sq_sqrt (by positivity)
  nlinarith [sq_nonneg (|a| - Real.sqrt (2 * ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ *
    ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖)), sq_abs a]

/-- Quantitative `L^2` cubic bound for `D a + w` with `w ∈ H^1_0(0, 1)`. -/
theorem norm_cubicNemytskiiL2_shifted_le (w : UnitIntervalH10) (a : ℝ) :
    ‖cubicNemytskiiL2 (boundaryLiftOp a + TauCeti.W1p.value (w : UnitIntervalH1))‖ ≤
      (2 * a ^ 2 + 4 * ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ *
        ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖) *
        (|a| + ‖TauCeti.W1p.value (w : UnitIntervalH1)‖) :=
  (norm_cubicNemytskiiL2_le_of_ae_abs_le (ae_abs_shifted_le w a)).trans <|
    mul_le_mul (agmon_shifted_sq_le w a)
      ((norm_add_le _ _).trans (add_le_add (norm_boundaryLiftOp_apply_le a) le_rfl))
      (norm_nonneg _) (by positivity)

/-- Quantitative `L^2` difference bound for `(D a₁ + w₁)^3 - (D a₂ + w₂)^3`. -/
theorem norm_cubicNemytskiiL2_shifted_sub_le (w₁ w₂ : UnitIntervalH10) (a₁ a₂ : ℝ) :
    ‖cubicNemytskiiL2 (boundaryLiftOp a₁ + TauCeti.W1p.value (w₁ : UnitIntervalH1)) -
        cubicNemytskiiL2 (boundaryLiftOp a₂ + TauCeti.W1p.value (w₂ : UnitIntervalH1))‖ ≤
      (3 / 2 : ℝ) *
        ((2 * a₁ ^ 2 + 4 * ‖TauCeti.W1p.value (w₁ : UnitIntervalH1)‖ *
            ‖TauCeti.W1p.gradient (w₁ : UnitIntervalH1)‖) +
          (2 * a₂ ^ 2 + 4 * ‖TauCeti.W1p.value (w₂ : UnitIntervalH1)‖ *
            ‖TauCeti.W1p.gradient (w₂ : UnitIntervalH1)‖)) *
        (‖TauCeti.W1p.value (w₁ : UnitIntervalH1) - TauCeti.W1p.value (w₂ : UnitIntervalH1)‖ +
          |a₁ - a₂|) := by
  have hnorm_diff : ‖(boundaryLiftOp a₁ + TauCeti.W1p.value (w₁ : UnitIntervalH1)) -
      (boundaryLiftOp a₂ + TauCeti.W1p.value (w₂ : UnitIntervalH1))‖ ≤
      ‖TauCeti.W1p.value (w₁ : UnitIntervalH1) - TauCeti.W1p.value (w₂ : UnitIntervalH1)‖ +
        |a₁ - a₂| := by
    rw [show (boundaryLiftOp a₁ + TauCeti.W1p.value (w₁ : UnitIntervalH1)) -
        (boundaryLiftOp a₂ + TauCeti.W1p.value (w₂ : UnitIntervalH1)) =
      (TauCeti.W1p.value (w₁ : UnitIntervalH1) - TauCeti.W1p.value (w₂ : UnitIntervalH1)) +
        boundaryLiftOp (a₁ - a₂) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_boundaryLiftOp_apply_le _))
  exact (norm_cubicNemytskiiL2_sub_le_of_ae_abs_le
    (ae_abs_shifted_le w₁ a₁) (ae_abs_shifted_le w₂ a₂)).trans <|
    mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add (agmon_shifted_sq_le w₁ a₁) (agmon_shifted_sq_le w₂ a₂)) (by norm_num))
      hnorm_diff (norm_nonneg _) (by positivity)

/-! ### Section 2: Mild Solution Restriction, Concatenation, Congruence, and Linearity -/

/-- Joint continuity of `(t, y) ↦ (dirichletSemigroupL2 unitIntervalOpen).realOperator t y`. -/
theorem continuous_uncurry_dirichletSemigroupL2 :
    Continuous (fun p : ℝ × UnitIntervalL2 ↦
      (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).realOperator p.1 p.2) := by
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, x₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp
    (S.continuous_realOperator_apply x₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun {p} hp ↦ ?_⟩
  have hs := h1 ((max_lt_iff.mp hp).1.trans_le (min_le_left _ _))
  have hx : dist p.2 x₀ < ε / 2 := (max_lt_iff.mp hp).2.trans_le (min_le_right _ _)
  rw [dist_eq_norm] at hs hx ⊢
  have hle : ‖S.realOperator p.1 (p.2 - x₀)‖ ≤ ‖p.2 - x₀‖ :=
    ((S.realOperator p.1).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (S.contracting_real p.1) (norm_nonneg _)).trans_eq (one_mul _))
  rw [show S.realOperator p.1 p.2 - S.realOperator s₀ x₀ =
      S.realOperator p.1 (p.2 - x₀) + (S.realOperator p.1 x₀ - S.realOperator s₀ x₀) by
    rw [map_sub]; abel]
  linarith [norm_add_le (S.realOperator p.1 (p.2 - x₀))
    (S.realOperator p.1 x₀ - S.realOperator s₀ x₀)]

/-- Interval integrability of the Duhamel integrand `τ ↦ S(t - τ) f(τ)` on `[t₁, t]`. -/
theorem intervalIntegrable_dirichletSemigroupL2_apply {t₁ t₂ : ℝ}
    {f : ℝ → UnitIntervalL2} (hf : IntegrableOn f (Ioo t₁ t₂))
    {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    IntervalIntegrable
      (fun τ ↦ TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - τ).toNNReal (f τ))
      volume t₁ t := by
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  rw [show (fun τ ↦ S (t - τ).toNNReal (f τ)) = fun τ ↦ S.realOperator (t - τ) (f τ) from
      funext fun τ ↦ by rw [S.realOperator_def, S.toStronglyContinuousSemigroup_apply],
    intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hf_ioc := (hf.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Ioc_subset_Ioc_right ht.2)
  exact hf_ioc.norm.mono' (continuous_uncurry_dirichletSemigroupL2.comp_aestronglyMeasurable
    ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
      hf_ioc.aestronglyMeasurable))
    (Filter.Eventually.of_forall fun τ ↦ ((S.realOperator (t - τ)).le_opNorm (f τ)).trans
      ((mul_le_mul_of_nonneg_right (S.contracting_real _) (norm_nonneg _)).trans_eq (one_mul _)))

/-- Continuity of the cubic Nemytskii map `u ↦ u^3` from `H^1(0, 1)` to `L^2(0, 1)`. -/
theorem continuous_cubicNemytskiiL2_unitIntervalH1 :
    Continuous (fun u : UnitIntervalH1 ↦ cubicNemytskiiL2 (TauCeti.W1p.value u)) := by
  rw [Metric.continuous_iff]; intro u₀ ε hε
  set C : ℝ := (3 / 2 : ℝ) * ((Real.sqrt 2 * (‖u₀‖ + 1)) ^ 2 + (Real.sqrt 2 * ‖u₀‖) ^ 2) + 1
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε (by positivity)), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by
    linarith [norm_sub_norm_le u u₀, hu.trans_le (min_le_left _ _)]
  have hae : ∀ (v : UnitIntervalH1) (R : ℝ), ‖v‖ ≤ R →
      ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |TauCeti.W1p.value v x| ≤ Real.sqrt 2 * R := by
    intro v R hR
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v] with x hx
    rw [hx]; simpa only [sub_zero, TauCeti.sobolevIntervalConst_one] using
      (TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst zero_lt_one v
        (projIcc 0 1 zero_le_one x)).trans (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _))
  have hval_le : ‖TauCeti.W1p.value u - TauCeti.W1p.value u₀‖ ≤ ‖u - u₀‖ := by
    rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
      ← map_sub, TauCeti.W1p.valueL_apply]
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    linarith [sq_nonneg ‖TauCeti.W1p.gradient (u - u₀)‖]
  exact (((norm_cubicNemytskiiL2_sub_le_of_ae_abs_le (hae u _ hu_norm) (hae u₀ _ le_rfl)).trans
    (mul_le_mul_of_nonneg_left hval_le (by positivity))).trans
    (by dsimp only [C]; nlinarith [norm_nonneg (u - u₀)])).trans_lt
    ((mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) (by positivity)).trans_eq
      (mul_div_cancel₀ ε (by positivity)))

/-- `L^1((t₁, t₂); L^2(0, 1))` integrability of `(D a + w)^3` for `wa ∈ C([t₁, t₂]; H)` with
`w ∈ L^2(t₁, t₂; H^1_0(0, 1))`. -/
theorem integrableOn_cubicNemytskiiL2_shifted {t₁ t₂ : ℝ} {wa : ℝ → StateSpaceH}
    (hwa_cont : ContinuousOn wa (Icc t₁ t₂)) {wH1 : ℝ → UnitIntervalH10}
    (hw_mem : MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)))
    (hw_val : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂),
      TauCeti.W1p.value (wH1 τ : UnitIntervalH1) = (wa τ).fst) :
    IntegrableOn (fun τ ↦ cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst))
      (Ioo t₁ t₂) := by
  rcases le_or_gt t₂ t₁ with hle | hlt
  · rw [Ioo_eq_empty_of_le hle]; exact integrableOn_empty
  · let μ := volume.restrict (Ioo t₁ t₂)
    have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
    let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
    have hfst_cont : ContinuousOn (fun t ↦ (wa t).fst) (Icc t₁ t₂) :=
      continuous_fst.comp_continuousOn (eqv.continuous.comp_continuousOn hwa_cont)
    have hsnd_cont : ContinuousOn (fun t ↦ (wa t).snd) (Icc t₁ t₂) :=
      continuous_snd.comp_continuousOn (eqv.continuous.comp_continuousOn hwa_cont)
    let yH1 : ℝ → UnitIntervalH1 := fun τ ↦ (wH1 τ : UnitIntervalH1) + (wa τ).snd •
      boundaryProfileH1
    have hyH1_mem : MemLp yH1 2 μ := by
      have h2_cont := hsnd_cont.smul (continuousOn_const (c := boundaryProfileH1))
      obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h2_cont
      exact (MemLp.of_le (g := wH1) hw_mem
        (continuous_subtype_val.comp_aestronglyMeasurable hw_mem.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ ↦ le_rfl)).add
        (MemLp.of_bound (h2_cont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
          (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) M₂
          (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ hM₂ τ (Ioo_subset_Icc_self hτ)))
    have hyH1_val : ∀ᵐ τ ∂μ, TauCeti.W1p.value (yH1 τ) = boundaryLiftOp (wa τ).snd +
        (wa τ).fst := by
      filter_upwards [hw_val] with τ hτ; dsimp only [yH1]
      rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, hτ, value_boundaryProfileH1, boundaryLiftOp_apply, add_comm]
    obtain ⟨M_y, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hfst_cont.add (boundaryLiftOp.continuous.comp_continuousOn hsnd_cont))
    have hnorm_bound : ∀ t ∈ Icc t₁ t₂, ‖(wa t).fst + boundaryLiftOp (wa t).snd‖ ≤ max M_y 0 :=
      fun t ht ↦ (hMy t ht).trans (le_max_left _ _)
    refine ((by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        hyH1_mem.integrable_norm_rpow (by norm_num) (by norm_num) :
        Integrable (fun τ ↦ ‖yH1 τ‖ ^ 2) μ).const_mul (2 * max M_y 0)).mono'
      ((continuous_cubicNemytskiiL2_unitIntervalH1.comp_aestronglyMeasurable
        hyH1_mem.aestronglyMeasurable).congr (hyH1_val.mono fun τ hτ ↦ by dsimp only; rw [hτ])) ?_
    filter_upwards [hyH1_val, ae_restrict_mem measurableSet_Ioo] with τ hτ ht_ioo
    have hcb := (memLp_cube_of_unitIntervalH1 (yH1 τ)).2
    rw [hτ] at hcb
    have hbd := hnorm_bound τ (Ioo_subset_Icc_self ht_ioo)
    rw [add_comm] at hbd
    exact hcb.trans ((mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring))

/-- `L^1((t₁, t₂); L^2(0, 1))` integrability of the shifted right-hand side
`w - D u - (D a + w)^3`. -/
theorem integrableOn_shiftedForcing {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) {wa : ℝ → StateSpaceH}
    {u : ℝ → ℝ} (hwa_cont : ContinuousOn wa (Icc t₁ t₂))
    (hu_int : IntervalIntegrable u volume t₁ t₂) {wH1 : ℝ → UnitIntervalH10}
    (hw_mem : MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)))
    (hw_val : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂),
      TauCeti.W1p.value (wH1 τ : UnitIntervalH1) = (wa τ).fst) :
    IntegrableOn (fun τ ↦ (wa τ).fst - boundaryLiftOp (u τ) -
        cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)) (Ioo t₁ t₂) := by
  let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  have hfst_cont : ContinuousOn (fun t ↦ (wa t).fst) (Icc t₁ t₂) :=
    continuous_fst.comp_continuousOn (eqv.continuous.comp_continuousOn hwa_cont)
  exact ((hfst_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).sub
    (boundaryLiftOp.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp
      hu_int))).sub (integrableOn_cubicNemytskiiL2_shifted hwa_cont hw_mem hw_val)

/-- Gradient `L^2(t₁, t₂; H^1_0)` bound for any witness `yH1` of a mild heat solution. -/
theorem dirichletHeatMildSolOn_gradient_integral_le {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    {y₀ : UnitIntervalL2} {f y : ℝ → UnitIntervalL2} (hf : IntegrableOn f (Ioo t₁ t₂))
    (hsol : IsDirichletHeatMildSolOn t₁ t₂ y₀ f y) {yH1 : ℝ → UnitIntervalH10}
    (hyH1_val : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂),
      TauCeti.W1p.value (yH1 τ : UnitIntervalH1) = y τ) :
    ∫ τ in t₁..t₂, ‖TauCeti.W1p.gradient (yH1 τ : UnitIntervalH1)‖ ^ 2 ≤
      (‖y₀‖ + ∫ τ in t₁..t₂, ‖f τ‖) ^ 2 := by
  obtain ⟨_, yH1', _, hyH1'_val, hgrad_le⟩ := dirichletHeatMildSolOn_norm_bounds ht hf hsol
  have hae_eq : yH1 =ᵐ[volume.restrict (Ioo t₁ t₂)] yH1' := by
    filter_upwards [hyH1_val, hyH1'_val] with τ h1 h2
    exact Subtype.ext (TauCeti.W1p.ext_value (h1.trans h2.symm))
  have hint_eq : ∫ τ in t₁..t₂, ‖TauCeti.W1p.gradient (yH1 τ : UnitIntervalH1)‖ ^ 2 =
      ∫ τ in t₁..t₂, ‖TauCeti.W1p.gradient (yH1' τ : UnitIntervalH1)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hae_eq.mono fun τ hτ ↦ by dsimp only; rw [hτ])
  rwa [hint_eq]

/-- Semigroup property `S(a)(S(b) y) = S(a + b) y` for `0 ≤ a, b`. -/
theorem dirichletSemigroupL2_add_apply {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (y : UnitIntervalL2) :
    TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen a.toNNReal
      (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen b.toNNReal y) =
      TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (a + b).toNNReal y := by
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  have h := (S.realOperator_add_apply a b ha hb y).symm
  simpa only [S.realOperator_def, S.toStronglyContinuousSemigroup_apply] using h

/-- Initial-value evaluation `y t₁ = y₀` for `IsDirichletHeatMildSolOn` when `t₁ ≤ t₂`. -/
theorem IsDirichletHeatMildSolOn.init {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    {y₀ : UnitIntervalL2} {f y : ℝ → UnitIntervalL2}
    (hsol : IsDirichletHeatMildSolOn t₁ t₂ y₀ f y) : y t₁ = y₀ := by
  have hm := ((isDirichletHeatMildSolOn_def _ _ _ _ _).mp hsol).2.1 t₁ (left_mem_Icc.mpr hle)
  simpa only [sub_self, Real.toNNReal_zero, intervalIntegral.integral_same, add_zero,
    ← (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).toStronglyContinuousSemigroup_apply,
    (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).map_zero_apply] using hm

/-- Initial-value evaluation `wa t₁ = wa₀` for `IsShiftedMildSolOn` when `t₁ ≤ t₂`. -/
theorem IsShiftedMildSolOn.init {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    {wa₀ : StateSpaceH} {u : ℝ → ℝ} {wa : ℝ → StateSpaceH}
    (hsol : IsShiftedMildSolOn t₁ t₂ wa₀ u wa) : wa t₁ = wa₀ := by
  obtain ⟨_, _, ha, hheat⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsol
  have hsnd : (wa t₁).snd = wa₀.snd := by simpa using ha t₁ (left_mem_Icc.mpr hle)
  have hfst : (wa t₁).fst = wa₀.fst := hheat.init hle
  exact (WithLp.ofLp_injective 1) (Prod.ext hfst hsnd)

/-- Control a.e.-congruence invariance of `IsShiftedMildSolOn` on `[t₁, t₂]` (`t₁ ≤ t₂`). -/
theorem IsShiftedMildSolOn.congr_control {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    {wa₀ : StateSpaceH} {u₁ u₂ : ℝ → ℝ} {wa : ℝ → StateSpaceH}
    (hu : u₁ =ᵐ[volume.restrict (Ioo t₁ t₂)] u₂) :
    IsShiftedMildSolOn t₁ t₂ wa₀ u₁ wa ↔ IsShiftedMildSolOn t₁ t₂ wa₀ u₂ wa := by
  let ya₀ := toShiftedStateH.symm wa₀
  let ya : ℝ → StateSpaceH := fun t ↦ toShiftedStateH.symm (wa t)
  have h0 : toShiftedStateH ya₀ = wa₀ := toShiftedStateH.apply_symm_apply wa₀
  have hy : (fun t ↦ toShiftedStateH (ya t)) = wa :=
    funext fun t ↦ toShiftedStateH.apply_symm_apply (wa t)
  have h1 := isAllenCahnMildSolOn_iff_isShiftedMildSolOn hle ya₀ u₁ ya
  have h2 := isAllenCahnMildSolOn_iff_isShiftedMildSolOn hle ya₀ u₂ ya
  rw [h0, hy] at h1 h2
  exact h1.symm.trans ((isAllenCahnMildSolOn_congr_control hle hu).trans h2)

/-- Congruence of `IsShiftedMildSolOn` under agreement on `Icc t₁ t₂`. -/
theorem IsShiftedMildSolOn.congr_sol {t₁ t₂ : ℝ} {wa₀ : StateSpaceH} {u : ℝ → ℝ}
    {wa₁ wa₂ : ℝ → StateSpaceH} (heq : Set.EqOn wa₁ wa₂ (Icc t₁ t₂))
    (hsol : IsShiftedMildSolOn t₁ t₂ wa₀ u wa₁) :
    IsShiftedMildSolOn t₁ t₂ wa₀ u wa₂ := by
  obtain ⟨hc, hu_int, ha, hheat⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsol
  obtain ⟨hcont_fst, hmild, wH1, hw_mem, hw_val⟩ :=
    (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hheat
  refine (isShiftedMildSolOn_def _ _ _ _ _).mpr ⟨hc.congr fun t ht ↦ (heq ht).symm, hu_int, ?_,
    (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr
      ⟨hcont_fst.congr fun t ht ↦ congrArg (WithLp.fst (p := 1)) (heq ht).symm, ?_,
        wH1, hw_mem, ?_⟩⟩
  · intro t ht
    rw [← heq ht, ha t ht]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc t₁ t₂ := (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht) hτ
    rw [heq hτ']
  · intro t ht
    rw [← heq ht, hmild t ht]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc t₁ t₂ := (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht) hτ
    rw [heq hτ']
  · filter_upwards [hw_val, ae_restrict_mem measurableSet_Ioo] with t ht ht_ioo
    rw [ht, heq (Ioo_subset_Icc_self ht_ioo)]

/-- Subinterval restriction of `L^2` membership on `(t₁, t₂)` to `(s₁, s₂) ⊆ (t₁, t₂)`. -/
theorem memLp_subinterval_of_memLp {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : t₁ ≤ s₁) (hs₂ : s₂ ≤ t₂)
    {wH1 : ℝ → UnitIntervalH10} (hw : MemLp wH1 2 (volume.restrict (Ioo t₁ t₂))) :
    MemLp wH1 2 (volume.restrict (Ioo s₁ s₂)) :=
  hw.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hs₁ hs₂) le_rfl)

/-- Glue two `L^2` families on `(t₁, t₂)` and `(t₂, t₃)` into an `L^2` family on `(t₁, t₃)`. -/
theorem memLp_glue_Ioo {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃)
    {wH1₁ wH1₂ : ℝ → UnitIntervalH10}
    (hw₁ : MemLp wH1₁ 2 (volume.restrict (Ioo t₁ t₂)))
    (hw₂ : MemLp wH1₂ 2 (volume.restrict (Ioo t₂ t₃))) :
    MemLp (fun τ ↦ (Ioc t₁ t₂).indicator wH1₁ τ + (Ioc t₂ t₃).indicator wH1₂ τ) 2
      (volume.restrict (Ioo t₁ t₃)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have h1 : MemLp ((Ioc t₁ t₂).indicator wH1₁) 2 (volume.restrict (Ioc t₁ t₃)) :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr <| by
      rwa [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right h₂₃), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have h2 : MemLp ((Ioc t₂ t₃).indicator wH1₂) 2 (volume.restrict (Ioc t₁ t₃)) :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr <| by
      rwa [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_left h₁₂), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h1.add h2

/-- Subinterval restriction of `IsDirichletHeatMildSolOn` to `[s₁, s₂] ⊆ [t₁, t₂]`. -/
theorem IsDirichletHeatMildSolOn.mono_Icc {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : t₁ ≤ s₁)
    (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ t₂) {y₀ : UnitIntervalL2} {f y : ℝ → UnitIntervalL2}
    (hf : IntegrableOn f (Ioo t₁ t₂)) (hsol : IsDirichletHeatMildSolOn t₁ t₂ y₀ f y) :
    IsDirichletHeatMildSolOn s₁ s₂ (y s₁) f y := by
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  obtain ⟨hc, hmild, yH1, hy_mem, hy_val⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hsol
  have hs₁_mem : s₁ ∈ Icc t₁ t₂ := ⟨hs₁, hs.trans hs₂⟩
  refine (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr ⟨hc.mono (Icc_subset_Icc hs₁ hs₂),
    fun t ht ↦ ?_, ⟨yH1, memLp_subinterval_of_memLp hs₁ hs₂ hy_mem,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs₁ hs₂) hy_val⟩⟩
  have ht_mem : t ∈ Icc t₁ t₂ := Icc_subset_Icc hs₁ hs₂ ht
  have h1 : S (t - s₁).toNNReal (y s₁) =
      S (t - t₁).toNNReal y₀ + ∫ τ in t₁..s₁, S (t - τ).toNNReal (f τ) := by
    rw [hmild s₁ hs₁_mem, map_add,
      dirichletSemigroupL2_add_apply (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hs₁),
      show (t - s₁) + (s₁ - t₁) = t - t₁ by ring]
    congr 1
    rw [← (S (t - s₁).toNNReal).intervalIntegral_comp_comm
      (intervalIntegrable_dirichletSemigroupL2_apply hf hs₁_mem)]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs₁] at hτ
    rw [dirichletSemigroupL2_add_apply (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hτ.2),
      show (t - s₁) + (s₁ - τ) = t - τ by ring]
  have hf_int_t := intervalIntegrable_dirichletSemigroupL2_apply hf ht_mem
  have hi₁ := hf_int_t.mono_set
    (by rw [uIcc_of_le hs₁, uIcc_of_le ht_mem.1]; exact Icc_subset_Icc_right ht.1)
  have hi₂ := hf_int_t.mono_set
    (by rw [uIcc_of_le ht.1, uIcc_of_le ht_mem.1]; exact Icc_subset_Icc_left hs₁)
  rw [hmild t ht_mem, h1, add_assoc, intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]

/-- Concatenation of `IsDirichletHeatMildSolOn` on `[t₁, t₂]` and `[t₂, t₃]`. -/
theorem IsDirichletHeatMildSolOn.trans {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃)
    {y₀ : UnitIntervalL2} {f y : ℝ → UnitIntervalL2}
    (hf₁₂ : IntegrableOn f (Ioo t₁ t₂)) (hf₂₃ : IntegrableOn f (Ioo t₂ t₃))
    (hsol₁₂ : IsDirichletHeatMildSolOn t₁ t₂ y₀ f y)
    (hsol₂₃ : IsDirichletHeatMildSolOn t₂ t₃ (y t₂) f y) :
    IsDirichletHeatMildSolOn t₁ t₃ y₀ f y := by
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  obtain ⟨hc₁, hmild₁, yH1₁, hym₁, hyv₁⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hsol₁₂
  obtain ⟨hc₂, hmild₂, yH1₂, hym₂, hyv₂⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hsol₂₃
  have hf₁₃ : IntegrableOn f (Ioo t₁ t₃) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (h₁₂.trans h₂₃)]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le h₁₂).mpr hf₁₂).trans
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le h₂₃).mpr hf₂₃)
  refine (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr ⟨?_, fun t ht ↦ ?_,
    fun τ ↦ (Ioc t₁ t₂).indicator yH1₁ τ + (Ioc t₂ t₃).indicator yH1₂ τ,
    memLp_glue_Ioo h₁₂ h₂₃ hym₁ hym₂, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc h₁₂ h₂₃]
    exact hc₁.union_of_isClosed hc₂ isClosed_Icc isClosed_Icc
  · rcases le_or_gt t t₂ with hle | hgt
    · exact hmild₁ t ⟨ht.1, hle⟩
    · have hf_t := intervalIntegrable_dirichletSemigroupL2_apply hf₁₃ ht
      have hf_1 := hf_t.mono_set
        (by rw [uIcc_of_le h₁₂, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hgt.le)
      have hf_2 := hf_t.mono_set
        (by rw [uIcc_of_le hgt.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_left h₁₂)
      rw [hmild₂ t ⟨hgt.le, ht.2⟩, hmild₁ t₂ (right_mem_Icc.mpr h₁₂), map_add,
        dirichletSemigroupL2_add_apply (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr h₁₂),
        show (t - t₂) + (t₂ - t₁) = t - t₁ by ring,
        ← (S (t - t₂).toNNReal).intervalIntegral_comp_comm
          (intervalIntegrable_dirichletSemigroupL2_apply hf₁₂ (right_mem_Icc.mpr h₁₂))]
      have hint_eq : ∫ τ in t₁..t₂, S (t - t₂).toNNReal (S (t₂ - τ).toNNReal (f τ)) =
          ∫ τ in t₁..t₂, S (t - τ).toNNReal (f τ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le h₁₂] at hτ
        rw [dirichletSemigroupL2_add_apply (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hτ.2),
          show (t - t₂) + (t₂ - τ) = t - τ by ring]
      rw [hint_eq, add_assoc, intervalIntegral.integral_add_adjacent_intervals hf_1 hf_2]
  · have hae1 : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₃),
        τ ∈ Ioo t₁ t₂ → TauCeti.W1p.value (yH1₁ τ : UnitIntervalH1) = y τ :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo |>.mp hyv₁).mono fun _ h m ↦ h m)
    have hae2 : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₃),
        τ ∈ Ioo t₂ t₃ → TauCeti.W1p.value (yH1₂ τ : UnitIntervalH1) = y τ :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo |>.mp hyv₂).mono fun _ h m ↦ h m)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae1, hae2,
      ae_restrict_of_ae (Measure.ae_ne volume t₂)] with τ hτ h1 h2 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [indicator_of_mem (⟨hτ.1, hlt.le⟩ : τ ∈ Ioc t₁ t₂),
        indicator_of_notMem (fun (h : τ ∈ Ioc t₂ t₃) ↦ hlt.not_gt h.1), add_zero]
      exact h1 ⟨hτ.1, hlt⟩
    · rw [indicator_of_notMem (fun (h : τ ∈ Ioc t₁ t₂) ↦ hgt.not_ge h.2),
        indicator_of_mem (⟨hgt, hτ.2.le⟩ : τ ∈ Ioc t₂ t₃), zero_add]
      exact h2 ⟨hgt, hτ.2⟩

/-- Interval integrability of the boundary ODE RHS `(1 - π^2 / 4) a(τ) + u(τ)`. -/
theorem intervalIntegrable_ode_rhs {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {wa : ℝ → StateSpaceH} {u : ℝ → ℝ} (hc : ContinuousOn wa (Icc s₁ s₂))
    (hu : IntervalIntegrable u volume s₁ s₂) :
    IntervalIntegrable (fun τ ↦ (1 - Real.pi ^ 2 / 4) * (wa τ).snd + u τ) volume s₁ s₂ := by
  let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  have hsnd : ContinuousOn (fun τ ↦ (wa τ).snd) (Icc s₁ s₂) :=
    continuous_snd.comp_continuousOn (eqv.continuous.comp_continuousOn hc)
  exact ((continuousOn_const.mul hsnd).intervalIntegrable_of_Icc hs).add hu

/-- Subinterval restriction of `IsShiftedMildSolOn` to `[s₁, s₂] ⊆ [t₁, t₂]`. -/
theorem IsShiftedMildSolOn.mono_Icc {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : t₁ ≤ s₁)
    (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ t₂) {wa₀ : StateSpaceH} {u : ℝ → ℝ} {wa : ℝ → StateSpaceH}
    (hsol : IsShiftedMildSolOn t₁ t₂ wa₀ u wa) :
    IsShiftedMildSolOn s₁ s₂ (wa s₁) u wa := by
  obtain ⟨hc, hu_int, ha, hheat⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsol
  obtain ⟨_, _, wH1, hw_mem, hw_val⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hheat
  have hle : t₁ ≤ t₂ := hs₁.trans (hs.trans hs₂)
  have hf_int := integrableOn_shiftedForcing hle hc hu_int hw_mem hw_val
  have hu_sub := hu_int.mono_set
    (by rw [uIcc_of_le hs, uIcc_of_le hle]; exact Icc_subset_Icc hs₁ hs₂)
  have h_ode_all := intervalIntegrable_ode_rhs hle hc hu_int
  have h_ode : ∀ t ∈ Icc s₁ s₂,
      (wa t).snd = (wa s₁).snd + ∫ τ in s₁..t, ((1 - Real.pi ^ 2 / 4) * (wa τ).snd + u τ) := by
    intro t ht
    have ht_mem := Icc_subset_Icc hs₁ hs₂ ht
    have h_int_1 := h_ode_all.mono_set
      (by rw [uIcc_of_le hs₁, uIcc_of_le hle]; exact Icc_subset_Icc_right (hs.trans hs₂))
    have h_int_2 := h_ode_all.mono_set
      (by rw [uIcc_of_le ht.1, uIcc_of_le hle]; exact Icc_subset_Icc hs₁ ht_mem.2)
    rw [ha t ht_mem, ha s₁ ⟨hs₁, hs.trans hs₂⟩,
      ← intervalIntegral.integral_add_adjacent_intervals h_int_1 h_int_2]; ring
  exact (isShiftedMildSolOn_def _ _ _ _ _).mpr
    ⟨hc.mono (Icc_subset_Icc hs₁ hs₂), hu_sub, h_ode, hheat.mono_Icc hs₁ hs hs₂ hf_int⟩

/-- Concatenation of `IsShiftedMildSolOn` on `[t₁, t₂]` and `[t₂, t₃]`. -/
theorem IsShiftedMildSolOn.trans {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃)
    {wa₀ : StateSpaceH} {u : ℝ → ℝ} {wa : ℝ → StateSpaceH}
    (hsol₁₂ : IsShiftedMildSolOn t₁ t₂ wa₀ u wa)
    (hsol₂₃ : IsShiftedMildSolOn t₂ t₃ (wa t₂) u wa) :
    IsShiftedMildSolOn t₁ t₃ wa₀ u wa := by
  obtain ⟨hc₁, hu₁, ha₁, hheat₁⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsol₁₂
  obtain ⟨hc₂, hu₂, ha₂, hheat₂⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsol₂₃
  obtain ⟨_, _, wH1₁, hw_mem₁, hw_val₁⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hheat₁
  obtain ⟨_, _, wH1₂, hw_mem₂, hw_val₂⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hheat₂
  have hc₁₃ : ContinuousOn wa (Icc t₁ t₃) := by
    rw [← Icc_union_Icc_eq_Icc h₁₂ h₂₃]
    exact hc₁.union_of_isClosed hc₂ isClosed_Icc isClosed_Icc
  have hu₁₃ : IntervalIntegrable u volume t₁ t₃ := hu₁.trans hu₂
  have h_ode_all := intervalIntegrable_ode_rhs (h₁₂.trans h₂₃) hc₁₃ hu₁₃
  refine (isShiftedMildSolOn_def _ _ _ _ _).mpr ⟨hc₁₃, hu₁₃, fun t ht ↦ ?_,
    hheat₁.trans h₁₂ h₂₃ (integrableOn_shiftedForcing h₁₂ hc₁ hu₁ hw_mem₁ hw_val₁)
      (integrableOn_shiftedForcing h₂₃ hc₂ hu₂ hw_mem₂ hw_val₂) hheat₂⟩
  rcases le_or_gt t t₂ with hle | hgt
  · exact ha₁ t ⟨ht.1, hle⟩
  · have h_int_1 := h_ode_all.mono_set
      (by rw [uIcc_of_le h₁₂, uIcc_of_le (h₁₂.trans h₂₃)]; exact Icc_subset_Icc_right h₂₃)
    have h_int_2 := h_ode_all.mono_set
      (by rw [uIcc_of_le hgt.le, uIcc_of_le (h₁₂.trans h₂₃)]; exact Icc_subset_Icc h₁₂ ht.2)
    rw [ha₂ t ⟨hgt.le, ht.2⟩, ha₁ t₂ (right_mem_Icc.mpr h₁₂),
      ← intervalIntegral.integral_add_adjacent_intervals h_int_1 h_int_2]; ring

/-- Subinterval restriction of `IsAllenCahnMildSolOn` to `[s₁, s₂] ⊆ [t₁, t₂]`. -/
theorem IsAllenCahnMildSolOn.mono_Icc {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : t₁ ≤ s₁)
    (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ t₂) {ya₀ : StateSpaceH} {u : ℝ → ℝ} {ya : ℝ → StateSpaceH}
    (hsol : IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya) :
    IsAllenCahnMildSolOn s₁ s₂ (ya s₁) u ya := by
  have hle : t₁ ≤ t₂ := hs₁.trans (hs.trans hs₂)
  rw [isAllenCahnMildSolOn_iff_isShiftedMildSolOn hs]
  exact ((isAllenCahnMildSolOn_iff_isShiftedMildSolOn hle _ _ _).mp hsol).mono_Icc hs₁ hs hs₂

/-- Concatenation of `IsAllenCahnMildSolOn` on `[t₁, t₂]` and `[t₂, t₃]`. -/
theorem IsAllenCahnMildSolOn.trans {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃)
    {ya₀ : StateSpaceH} {u : ℝ → ℝ} {ya : ℝ → StateSpaceH}
    (hsol₁₂ : IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya)
    (hsol₂₃ : IsAllenCahnMildSolOn t₂ t₃ (ya t₂) u ya) :
    IsAllenCahnMildSolOn t₁ t₃ ya₀ u ya := by
  rw [isAllenCahnMildSolOn_iff_isShiftedMildSolOn (h₁₂.trans h₂₃)]
  exact ((isAllenCahnMildSolOn_iff_isShiftedMildSolOn h₁₂ _ _ _).mp hsol₁₂).trans h₁₂ h₂₃
    ((isAllenCahnMildSolOn_iff_isShiftedMildSolOn h₂₃ _ _ _).mp hsol₂₃)

/-! ### Section 3: Unified Difference Estimates and Global Uniqueness -/

/-- Shifted Allen–Cahn forcing `w - D u - (D a + w)^3` along `(wa, u)`. -/
def shiftedForcing (wa : ℝ → StateSpaceH) (u : ℝ → ℝ) (τ : ℝ) : UnitIntervalL2 :=
  (wa τ).fst - boundaryLiftOp (u τ) -
    cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)

/-- Definitional unfolding of `shiftedForcing`. -/
theorem shiftedForcing_def (wa : ℝ → StateSpaceH) (u : ℝ → ℝ) (τ : ℝ) :
    shiftedForcing wa u τ = (wa τ).fst - boundaryLiftOp (u τ) -
      cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst) := by rfl

/-- Difference of two mild Dirichlet heat solutions on `[t₁, t₂]`. -/
theorem IsDirichletHeatMildSolOn.sub {t₁ t₂ : ℝ} {y₀₁ y₀₂ : UnitIntervalL2}
    {f₁ f₂ y₁ y₂ : ℝ → UnitIntervalL2} (hf₁ : IntegrableOn f₁ (Ioo t₁ t₂))
    (hf₂ : IntegrableOn f₂ (Ioo t₁ t₂))
    (h₁ : IsDirichletHeatMildSolOn t₁ t₂ y₀₁ f₁ y₁)
    (h₂ : IsDirichletHeatMildSolOn t₁ t₂ y₀₂ f₂ y₂) :
    IsDirichletHeatMildSolOn t₁ t₂ (y₀₁ - y₀₂) (f₁ - f₂) (y₁ - y₂) := by
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  obtain ⟨hc₁, hm₁, yH1₁, hm_mem₁, hm_val₁⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp h₁
  obtain ⟨hc₂, hm₂, yH1₂, hm_mem₂, hm_val₂⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp h₂
  refine (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr ⟨hc₁.sub hc₂, fun t ht ↦ ?_,
    ⟨yH1₁ - yH1₂, hm_mem₁.sub hm_mem₂, ?_⟩⟩
  · have hi₁ := intervalIntegrable_dirichletSemigroupL2_apply hf₁ ht
    have hi₂ := intervalIntegrable_dirichletSemigroupL2_apply hf₂ ht
    rw [Pi.sub_apply, hm₁ t ht, hm₂ t ht, map_sub]
    have hsub : ∫ τ in t₁..t, S (t - τ).toNNReal ((f₁ - f₂) τ) =
        (∫ τ in t₁..t, S (t - τ).toNNReal (f₁ τ)) -
          ∫ τ in t₁..t, S (t - τ).toNNReal (f₂ τ) := by
      rw [← intervalIntegral.integral_sub hi₁ hi₂]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [Pi.sub_apply, map_sub]
    rw [hsub]; abel
  · filter_upwards [hm_val₁, hm_val₂] with τ hτ₁ hτ₂
    rw [Pi.sub_apply, Pi.sub_apply, ← TauCeti.W1p.valueL_apply, Submodule.coe_sub, map_sub,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, hτ₁, hτ₂]

/-- `L^2` membership of weak spatial gradients for an `L^2` family in `H^1_0(0, 1)`. -/
theorem memLp_gradient_of_memLp_H10 {μ : Measure ℝ} {wH1 : ℝ → UnitIntervalH10}
    (hw : MemLp wH1 2 μ) :
    MemLp (fun τ ↦ TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)) 2 μ := by
  let T : UnitIntervalH10 →L[ℝ] UnitIntervalL2 :=
    TauCeti.W1p.gradientL.comp (Submodule.subtypeL _)
  have hfun : (fun τ ↦ TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)) = fun τ ↦ T (wH1 τ) :=
    funext fun τ ↦ by
      dsimp only [T]
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, TauCeti.W1p.gradientL_apply]
  exact MemLp.of_le (g := wH1) hw
    (hfun ▸ T.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ ↦ norm_gradient_le_norm_unitIntervalH10 (wH1 τ))

/-- Cauchy–Schwarz bound `∫ ‖w_x‖ ≤ G √(s₂ - s₁)` from `∫ ‖w_x‖^2 ≤ G^2`. -/
theorem integral_norm_gradient_le_sqrt {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    {wH1 : ℝ → UnitIntervalH10} (hw : MemLp wH1 2 (volume.restrict (Ioo s₁ s₂)))
    {G : ℝ} (hG_nn : 0 ≤ G)
    (hG : ∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ ^ 2 ≤ G ^ 2) :
    ∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ ≤
      G * Real.sqrt (s₂ - s₁) := by
  have hsq_int : IntervalIntegrable
      (fun τ ↦ ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ ^ 2) volume s₁ s₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs]
    simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two] using
      (memLp_gradient_of_memLp_H10 hw).integrable_norm_rpow (by norm_num) (by norm_num)
  exact (TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hs hsq_int).trans <| by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hG_nn, hG⟩) (Real.sqrt_nonneg _)

/-- Monotonicity of `∫ ‖w_x‖^2` on subintervals `[s₁, s₂] ⊆ [t₁, t₂]`. -/
theorem gradient_sq_subinterval_le {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : t₁ ≤ s₁) (hs : s₁ ≤ s₂)
    (hs₂ : s₂ ≤ t₂) {y : ℝ → UnitIntervalL2} {wH1 wH1' : ℝ → UnitIntervalH10}
    (hw_mem : MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)))
    (hw_val : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), TauCeti.W1p.value (wH1 τ : UnitIntervalH1) = y τ)
    (hw_val' : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
      TauCeti.W1p.value (wH1' τ : UnitIntervalH1) = y τ) :
    ∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient (wH1' τ : UnitIntervalH1)‖ ^ 2 ≤
      ∫ τ in t₁..t₂, ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ ^ 2 := by
  have hae : wH1' =ᵐ[volume.restrict (Ioo s₁ s₂)] wH1 := by
    filter_upwards [hw_val',
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs₁ hs₂) hw_val] with τ h1 h2
    exact Subtype.ext (TauCeti.W1p.ext_value (h1.trans h2.symm))
  have hint_eq : ∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient (wH1' τ : UnitIntervalH1)‖ ^ 2 =
      ∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hae.mono fun τ hτ ↦ by dsimp only; rw [hτ])
  have hsq_ii : IntervalIntegrable
      (fun τ ↦ ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ ^ 2) volume t₁ t₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hs₁.trans (hs.trans hs₂))]
    simpa only [IntegrableOn, ENNReal.toReal_ofNat, Real.rpow_two] using
      (memLp_gradient_of_memLp_H10 hw_mem).integrable_norm_rpow (by norm_num) (by norm_num)
  rw [hint_eq]
  exact intervalIntegral.integral_mono_interval hs₁ hs hs₂
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_ii

/-- Unified difference estimate for one mild-solution step `wa' = \Phi(wa, u)` on `[s₁, s₂]`
in `C([s₁, s₂]; \mathcal{H}) \cap L^2(s₁, s₂; \mathcal{H}^1)`. -/
theorem mildStep_diff_bounds {s₁ s₂ : ℝ} (hs : s₁ < s₂) (wa₀ : StateSpaceH)
    {wa₁ wa₂ wa'₁ wa'₂ : ℝ → StateSpaceH} {u₁ u₂ : ℝ → ℝ}
    (hc₁ : ContinuousOn wa₁ (Icc s₁ s₂)) (hc₂ : ContinuousOn wa₂ (Icc s₁ s₂))
    (hu₁ : IntervalIntegrable u₁ volume s₁ s₂) (hu₂ : IntervalIntegrable u₂ volume s₁ s₂)
    {wH1₁ wH1₂ zH1₁ zH1₂ : ℝ → UnitIntervalH10}
    (hm₁ : MemLp wH1₁ 2 (volume.restrict (Ioo s₁ s₂)))
    (hm₂ : MemLp wH1₂ 2 (volume.restrict (Ioo s₁ s₂)))
    (hv₁ : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
      TauCeti.W1p.value (wH1₁ τ : UnitIntervalH1) = (wa₁ τ).fst)
    (hv₂ : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
      TauCeti.W1p.value (wH1₂ τ : UnitIntervalH1) = (wa₂ τ).fst)
    (hz₁ : IsDirichletHeatMildSolOn s₁ s₂ wa₀.fst (shiftedForcing wa₁ u₁) (fun t ↦ (wa'₁ t).fst))
    (hz₂ : IsDirichletHeatMildSolOn s₁ s₂ wa₀.fst (shiftedForcing wa₂ u₂) (fun t ↦ (wa'₂ t).fst))
    (hzv₁ : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
      TauCeti.W1p.value (zH1₁ τ : UnitIntervalH1) = (wa'₁ τ).fst)
    (hzv₂ : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂),
      TauCeti.W1p.value (zH1₂ τ : UnitIntervalH1) = (wa'₂ τ).fst)
    (hb₁ : ∀ t ∈ Icc s₁ s₂, (wa'₁ t).snd = wa₀.snd +
      ∫ τ in s₁..t, ((1 - Real.pi ^ 2 / 4) * (wa₁ τ).snd + u₁ τ))
    (hb₂ : ∀ t ∈ Icc s₁ s₂, (wa'₂ t).snd = wa₀.snd +
      ∫ τ in s₁..t, ((1 - Real.pi ^ 2 / 4) * (wa₂ τ).snd + u₂ τ))
    {R G L_U D : ℝ} (hR : 0 ≤ R) (hG : 0 ≤ G) (hLU : 0 ≤ L_U) (hD : 0 ≤ D)
    (hbd₁ : ∀ τ ∈ Icc s₁ s₂, ‖wa₁ τ‖ ≤ R) (hbd₂ : ∀ τ ∈ Icc s₁ s₂, ‖wa₂ τ‖ ≤ R)
    (hG₁ : ∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient (wH1₁ τ : UnitIntervalH1)‖ ^ 2 ≤ G ^ 2)
    (hG₂ : ∫ τ in s₁..s₂, ‖TauCeti.W1p.gradient (wH1₂ τ : UnitIntervalH1)‖ ^ 2 ≤ G ^ 2)
    (hu_lip : ∀ᵐ τ ∂volume.restrict (Ioo s₁ s₂), |u₁ τ - u₂ τ| ≤ L_U * ‖wa₁ τ - wa₂ τ‖)
    (hwa_diff : ∀ τ ∈ Icc s₁ s₂, ‖wa₁ τ - wa₂ τ‖ ≤ D) :
    let K := (1 + 2 * L_U + |1 - Real.pi ^ 2 / 4| + 6 * R ^ 2) * (s₂ - s₁) +
      12 * R * G * Real.sqrt (s₂ - s₁)
    (∀ t ∈ Icc s₁ s₂, ‖wa'₁ t - wa'₂ t‖ ≤ K * D) ∧
      ∫ τ in s₁..s₂,
        ‖TauCeti.W1p.gradient ((zH1₁ τ - zH1₂ τ : UnitIntervalH10) : UnitIntervalH1)‖ ^ 2 ≤
        (K * D) ^ 2 := by
  intro K
  let μ := volume.restrict (Ioo s₁ s₂)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hμ_real : μ.real univ = s₂ - s₁ := by
    simp [μ, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.le)]
  have hf₁ := integrableOn_shiftedForcing hs.le hc₁ hu₁ hm₁ hv₁
  have hf₂ := integrableOn_shiftedForcing hs.le hc₂ hu₂ hm₂ hv₂
  have hf_diff : IntegrableOn (shiftedForcing wa₁ u₁ - shiftedForcing wa₂ u₂) (Ioo s₁ s₂) :=
    hf₁.sub hf₂
  let g₁ : ℝ → ℝ := fun τ ↦ ‖TauCeti.W1p.gradient (wH1₁ τ : UnitIntervalH1)‖
  let g₂ : ℝ → ℝ := fun τ ↦ ‖TauCeti.W1p.gradient (wH1₂ τ : UnitIntervalH1)‖
  have hg₁_int : Integrable g₁ μ := (memLp_gradient_of_memLp_H10 hm₁).norm.integrable one_le_two
  have hg₂_int : Integrable g₂ μ := (memLp_gradient_of_memLp_H10 hm₂).norm.integrable one_le_two
  let c₀ : ℝ := (1 + L_U + 6 * R ^ 2) * D
  have hf_int_le : ∫ τ in s₁..s₂, ‖(shiftedForcing wa₁ u₁ - shiftedForcing wa₂ u₂) τ‖ ≤
      ((1 + L_U + 6 * R ^ 2) * (s₂ - s₁) + 12 * R * G * Real.sqrt (s₂ - s₁)) * D := by
    have hae_le : ∀ᵐ τ ∂μ, ‖(shiftedForcing wa₁ u₁ - shiftedForcing wa₂ u₂) τ‖ ≤
        c₀ + 6 * R * D * g₁ τ + 6 * R * D * g₂ τ := by
      filter_upwards [hv₁, hv₂, hu_lip, ae_restrict_mem measurableSet_Ioo] with τ h1 h2 hlip hioo
      have hicc := Ioo_subset_Icc_self hioo
      have hb₁' := hbd₁ τ hicc; have hb₂' := hbd₂ τ hicc; rw [norm_stateSpaceH] at hb₁' hb₂'
      have hw₁ : ‖(wa₁ τ).fst‖ ≤ R := (le_add_of_nonneg_right (abs_nonneg _)).trans hb₁'
      have ha₁ : |(wa₁ τ).snd| ≤ R := (le_add_of_nonneg_left (norm_nonneg _)).trans hb₁'
      have hw₂ : ‖(wa₂ τ).fst‖ ≤ R := (le_add_of_nonneg_right (abs_nonneg _)).trans hb₂'
      have ha₂ : |(wa₂ τ).snd| ≤ R := (le_add_of_nonneg_left (norm_nonneg _)).trans hb₂'
      have ha₁_sq : (wa₁ τ).snd ^ 2 ≤ R ^ 2 := by
        nlinarith [abs_nonneg (wa₁ τ).snd, sq_abs (wa₁ τ).snd]
      have ha₂_sq : (wa₂ τ).snd ^ 2 ≤ R ^ 2 := by
        nlinarith [abs_nonneg (wa₂ τ).snd, sq_abs (wa₂ τ).snd]
      have hcub := norm_cubicNemytskiiL2_shifted_sub_le (wH1₁ τ) (wH1₂ τ) (wa₁ τ).snd (wa₂ τ).snd
      rw [h1, h2] at hcub
      have hcub' : ‖cubicNemytskiiL2 (boundaryLiftOp (wa₁ τ).snd + (wa₁ τ).fst) -
            cubicNemytskiiL2 (boundaryLiftOp (wa₂ τ).snd + (wa₂ τ).fst)‖ ≤
          (6 * R ^ 2 + 6 * R * g₁ τ + 6 * R * g₂ τ) * ‖wa₁ τ - wa₂ τ‖ := by
        have hM : (3 / 2 : ℝ) * ((2 * (wa₁ τ).snd ^ 2 + 4 * ‖(wa₁ τ).fst‖ * g₁ τ) +
              (2 * (wa₂ τ).snd ^ 2 + 4 * ‖(wa₂ τ).fst‖ * g₂ τ)) ≤
            6 * R ^ 2 + 6 * R * g₁ τ + 6 * R * g₂ τ := by
          have hg1n : 0 ≤ g₁ τ := norm_nonneg _
          have hg2n : 0 ≤ g₂ τ := norm_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right hw₁ hg1n, mul_le_mul_of_nonneg_right hw₂ hg2n]
        change _ ≤ _ * (‖(wa₁ τ - wa₂ τ).fst‖ + |(wa₁ τ - wa₂ τ).snd|) at hcub
        rw [← norm_stateSpaceH] at hcub
        exact hcub.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
      have hlin : ‖(wa₁ τ - wa₂ τ).fst - boundaryLiftOp (u₁ τ - u₂ τ)‖ ≤
          (1 + L_U) * ‖wa₁ τ - wa₂ τ‖ := by
        have h1' : ‖(wa₁ τ - wa₂ τ).fst‖ ≤ ‖wa₁ τ - wa₂ τ‖ := by
          rw [norm_stateSpaceH]; exact le_add_of_nonneg_right (abs_nonneg _)
        linarith [norm_sub_le (wa₁ τ - wa₂ τ).fst (boundaryLiftOp (u₁ τ - u₂ τ)),
          (norm_boundaryLiftOp_apply_le _).trans hlip]
      have hfeq : (shiftedForcing wa₁ u₁ - shiftedForcing wa₂ u₂) τ =
          ((wa₁ τ - wa₂ τ).fst - boundaryLiftOp (u₁ τ - u₂ τ)) -
            (cubicNemytskiiL2 (boundaryLiftOp (wa₁ τ).snd + (wa₁ τ).fst) -
              cubicNemytskiiL2 (boundaryLiftOp (wa₂ τ).snd + (wa₂ τ).fst)) := by
        rw [Pi.sub_apply]; dsimp only [shiftedForcing]
        rw [map_sub, show (wa₁ τ - wa₂ τ).fst = (wa₁ τ).fst - (wa₂ τ).fst from rfl]; abel
      have htot := hfeq ▸ (norm_sub_le _ _).trans (add_le_add hlin hcub')
      have hcnn : 0 ≤ 1 + L_U + 6 * R ^ 2 + 6 * R * g₁ τ + 6 * R * g₂ τ := by
        have : 0 ≤ g₁ τ := norm_nonneg _; have : 0 ≤ g₂ τ := norm_nonneg _; positivity
      calc ‖(shiftedForcing wa₁ u₁ - shiftedForcing wa₂ u₂) τ‖
          ≤ (1 + L_U + 6 * R ^ 2 + 6 * R * g₁ τ + 6 * R * g₂ τ) * ‖wa₁ τ - wa₂ τ‖ := by linarith
        _ ≤ (1 + L_U + 6 * R ^ 2 + 6 * R * g₁ τ + 6 * R * g₂ τ) * D :=
            mul_le_mul_of_nonneg_left (hwa_diff τ hicc) hcnn
        _ = c₀ + 6 * R * D * g₁ τ + 6 * R * D * g₂ τ := by dsimp only [c₀]; ring
    rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
    refine (integral_mono_ae hf_diff.norm
      (((integrable_const c₀).add (hg₁_int.const_mul _)).add (hg₂_int.const_mul _)) hae_le).trans
      ?_
    simp only [Pi.add_apply]
    have h12_int : Integrable (fun x ↦ c₀ + 6 * R * D * g₁ x) μ :=
      (integrable_const c₀).add (hg₁_int.const_mul (6 * R * D))
    rw [integral_add h12_int (hg₂_int.const_mul (6 * R * D)),
      integral_add (integrable_const c₀) (hg₁_int.const_mul (6 * R * D)),
      integral_const_mul (6 * R * D) g₁, integral_const_mul (6 * R * D) g₂,
      integral_const, hμ_real, smul_eq_mul]
    have hg₁_le : ∫ τ in Ioo s₁ s₂, g₁ τ ≤ G * Real.sqrt (s₂ - s₁) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
      exact integral_norm_gradient_le_sqrt hs.le hm₁ hG hG₁
    have hg₂_le : ∫ τ in Ioo s₁ s₂, g₂ τ ≤ G * Real.sqrt (s₂ - s₁) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
      exact integral_norm_gradient_le_sqrt hs.le hm₂ hG hG₂
    have h1 := mul_le_mul_of_nonneg_left hg₁_le (by positivity : 0 ≤ 6 * R * D)
    have h2 := mul_le_mul_of_nonneg_left hg₂_le (by positivity : 0 ≤ 6 * R * D)
    dsimp only [c₀]; nlinarith
  have hz_sub := hz₁.sub hf₁ hf₂ hz₂; rw [sub_self] at hz_sub
  have hz_bds := dirichletHeatMildSolOn_norm_bounds hs hf_diff hz_sub
  have hi_ode₁ := intervalIntegrable_ode_rhs hs.le hc₁ hu₁
  have hi_ode₂ := intervalIntegrable_ode_rhs hs.le hc₂ hu₂
  let bdiff : ℝ → ℝ := fun τ ↦ ((1 - Real.pi ^ 2 / 4) * (wa₁ τ).snd + u₁ τ) -
    ((1 - Real.pi ^ 2 / 4) * (wa₂ τ).snd + u₂ τ)
  have hbdiff_ii : IntervalIntegrable bdiff volume s₁ s₂ := hi_ode₁.sub hi_ode₂
  have hbdiff_int_le :
      ∫ τ in s₁..s₂, |bdiff τ| ≤ (|1 - Real.pi ^ 2 / 4| + L_U) * (s₂ - s₁) * D := by
    have hae_b : ∀ᵐ τ ∂μ, |bdiff τ| ≤ (|1 - Real.pi ^ 2 / 4| + L_U) * D := by
      filter_upwards [hu_lip, ae_restrict_mem measurableSet_Ioo] with τ hlip hioo
      have ha_sub : |(wa₁ τ).snd - (wa₂ τ).snd| ≤ ‖wa₁ τ - wa₂ τ‖ := by
        rw [show (wa₁ τ).snd - (wa₂ τ).snd = (wa₁ τ - wa₂ τ).snd from rfl, norm_stateSpaceH]
        exact le_add_of_nonneg_left (norm_nonneg _)
      rw [show bdiff τ = (1 - Real.pi ^ 2 / 4) * ((wa₁ τ).snd - (wa₂ τ).snd) + (u₁ τ - u₂ τ) by
        dsimp only [bdiff]; ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul]
      linarith [mul_le_mul_of_nonneg_left (ha_sub.trans (hwa_diff τ (Ioo_subset_Icc_self hioo)))
          (abs_nonneg (1 - Real.pi ^ 2 / 4)),
        hlip.trans (mul_le_mul_of_nonneg_left (hwa_diff τ (Ioo_subset_Icc_self hioo)) hLU)]
    rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]
    refine (integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mp hbdiff_ii).norm
      (integrable_const _) hae_b).trans ?_
    rw [integral_const, hμ_real, smul_eq_mul]; ring_nf; rfl
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hfst : ‖(wa'₁ t - wa'₂ t).fst‖ ≤
        ∫ τ in s₁..s₂, ‖(shiftedForcing wa₁ u₁ - shiftedForcing wa₂ u₂) τ‖ := by
      have h0 := hz_bds.1 t ht; rw [norm_zero, zero_add] at h0
      exact h0.trans (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).mpr hf_diff.norm))
    have hsnd : |(wa'₁ t - wa'₂ t).snd| ≤ ∫ τ in s₁..s₂, |bdiff τ| := by
      have hsub := fun {f : ℝ → ℝ} (hf : IntervalIntegrable f volume s₁ s₂) ↦
        hf.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hs.le]; exact Icc_subset_Icc_right ht.2)
      have hsub_snd : (wa'₁ t - wa'₂ t).snd = ∫ τ in s₁..t, bdiff τ := by
        change (wa'₁ t).snd - (wa'₂ t).snd = _
        rw [hb₁ t ht, hb₂ t ht, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (hsub hi_ode₁) (hsub hi_ode₂)]
      rw [hsub_snd]
      exact (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbdiff_ii.norm)
    rw [norm_stateSpaceH]; dsimp only [K]; linarith
  · have hval_diff : ∀ᵐ τ ∂μ,
        TauCeti.W1p.value ((zH1₁ τ - zH1₂ τ : UnitIntervalH10) : UnitIntervalH1) =
          (wa'₁ τ).fst - (wa'₂ τ).fst := by
      filter_upwards [hzv₁, hzv₂] with τ h1 h2
      rw [← TauCeti.W1p.valueL_apply, Submodule.coe_sub, map_sub,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, h1, h2]
    refine (dirichletHeatMildSolOn_gradient_integral_le hs hf_diff hz_sub hval_diff).trans ?_
    rw [norm_zero, zero_add]
    have hK_le : ∫ τ in s₁..s₂, ‖(shiftedForcing wa₁ u₁ - shiftedForcing wa₂ u₂) τ‖ ≤ K * D := by
      refine hf_int_le.trans (mul_le_mul_of_nonneg_right ?_ hD)
      have : 0 ≤ (L_U + |1 - Real.pi ^ 2 / 4|) * (s₂ - s₁) :=
        mul_nonneg (add_nonneg hLU (abs_nonneg _)) (sub_nonneg.mpr hs.le)
      dsimp only [K]; linarith
    exact pow_le_pow_left₀
      (intervalIntegral.integral_nonneg hs.le fun _ _ ↦ norm_nonneg _) hK_le 2

/-- Uniqueness on `[t₁, t₂]` of shifted mild solutions under an a.e. Lipschitz comparison. -/
theorem eqOn_shiftedMildSolOn_of_lip {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    {L : ℝ} (hL : 0 ≤ L) {wa₀ : StateSpaceH} {u₁ u₂ : ℝ → ℝ} {wa₁ wa₂ : ℝ → StateSpaceH}
    (hsol₁ : IsShiftedMildSolOn t₁ t₂ wa₀ u₁ wa₁)
    (hsol₂ : IsShiftedMildSolOn t₁ t₂ wa₀ u₂ wa₂)
    (hu_lip : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), |u₁ τ - u₂ τ| ≤ L * ‖wa₁ τ - wa₂ τ‖) :
    Set.EqOn wa₁ wa₂ (Icc t₁ t₂) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · intro t ht; obtain rfl := le_antisymm ht.2 ht.1; rw [hsol₁.init le_rfl, hsol₂.init le_rfl]
  · obtain ⟨hc₁, _, _, hh₁⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsol₁
    obtain ⟨hc₂, _, _, hh₂⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsol₂
    obtain ⟨_, _, wH1₁, hw_mem₁, hw_val₁⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hh₁
    obtain ⟨_, _, wH1₂, hw_mem₂, hw_val₂⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hh₂
    obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
    obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
    let R : ℝ := max (max R₁ R₂) 0
    have hR : 0 ≤ R := le_max_right _ _
    have hb₁ : ∀ t ∈ Icc t₁ t₂, ‖wa₁ t‖ ≤ R := fun t ht ↦
      (hR₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hb₂ : ∀ t ∈ Icc t₁ t₂, ‖wa₂ t‖ ≤ R := fun t ht ↦
      (hR₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
    let I₁ := ∫ τ in t₁..t₂, ‖TauCeti.W1p.gradient (wH1₁ τ : UnitIntervalH1)‖ ^ 2
    let I₂ := ∫ τ in t₁..t₂, ‖TauCeti.W1p.gradient (wH1₂ τ : UnitIntervalH1)‖ ^ 2
    let G : ℝ := Real.sqrt (max I₁ I₂)
    have hG : 0 ≤ G := Real.sqrt_nonneg _
    have hI_sq : I₁ ≤ G ^ 2 ∧ I₂ ≤ G ^ 2 := by
      have hnn : 0 ≤ max I₁ I₂ :=
        le_max_iff.mpr (Or.inl (intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ sq_nonneg _))
      dsimp only [G]; rw [Real.sq_sqrt hnn]; exact ⟨le_max_left _ _, le_max_right _ _⟩
    let A : ℝ := 1 + 2 * L + |1 - Real.pi ^ 2 / 4| + 6 * R ^ 2 + 1
    let B : ℝ := 12 * R * G + 1
    have hA_pos : 0 < A := by positivity
    have hB_pos : 0 < B := by positivity
    let δ : ℝ := min (1 / (4 * A)) ((1 / (4 * B)) ^ 2)
    have hδ_pos : 0 < δ := by positivity
    let S : Set ℝ := { t ∈ Icc t₁ t₂ | Set.EqOn wa₁ wa₂ (Icc t₁ t) }
    have ht₁_mem : t₁ ∈ S := ⟨left_mem_Icc.mpr hlt.le, fun t ht ↦ by
      obtain rfl := le_antisymm ht.2 ht.1; rw [hsol₁.init hlt.le, hsol₂.init hlt.le]⟩
    have hS_bdd : BddAbove S := ⟨t₂, fun _ ht ↦ ht.1.2⟩
    let tstar : ℝ := sSup S
    have ht₁_le_star : t₁ ≤ tstar := le_csSup hS_bdd ht₁_mem
    have hstar_le_t₂ : tstar ≤ t₂ := csSup_le ⟨t₁, ht₁_mem⟩ fun _ ht ↦ ht.1.2
    have hstar_eq_on : Set.EqOn wa₁ wa₂ (Icc t₁ tstar) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · rcases eq_or_lt_of_le ht₁_le_star with h_eq | ht_star
        · rw [← h_eq, hsol₁.init hlt.le, hsol₂.init hlt.le]
        · have hcw : ContinuousWithinAt (fun s ↦ wa₁ s - wa₂ s) (Ico t₁ tstar) tstar :=
            (((hc₁.sub hc₂).mono (Icc_subset_Icc_right hstar_le_t₂)).continuousWithinAt
              (right_mem_Icc.mpr ht₁_le_star)).mono Ico_subset_Icc_self
          have hmem : wa₁ tstar - wa₂ tstar ∈ closure ({0} : Set StateSpaceH) :=
            hcw.mem_closure (by rw [closure_Ico ht_star.ne]; exact right_mem_Icc.mpr ht_star.le)
              fun s hs ↦ by
                obtain ⟨u, huS, hsu⟩ := exists_lt_of_lt_csSup ⟨t₁, ht₁_mem⟩ hs.2
                simp only [mem_singleton_iff, sub_eq_zero]; exact huS.2 ⟨hs.1, hsu.le⟩
          rw [isClosed_singleton.closure_eq, mem_singleton_iff, sub_eq_zero] at hmem; exact hmem
      · obtain ⟨u, huS, htu⟩ := exists_lt_of_lt_csSup ⟨t₁, ht₁_mem⟩ ht_lt
        exact huS.2 ⟨ht.1, htu.le⟩
    by_contra hne
    have hstar_lt : tstar < t₂ := lt_of_le_of_ne hstar_le_t₂ fun h_eq ↦ hne (h_eq ▸ hstar_eq_on)
    let s₂ : ℝ := min t₂ (tstar + δ)
    have hstar_lt_s₂ : tstar < s₂ := lt_min hstar_lt (by linarith)
    have hs₂_le_t₂ : s₂ ≤ t₂ := min_le_left _ _
    have hsub₁ := hsol₁.mono_Icc ht₁_le_star hstar_lt_s₂.le hs₂_le_t₂
    have hsub₂ := hsol₂.mono_Icc ht₁_le_star hstar_lt_s₂.le hs₂_le_t₂
    rw [hstar_eq_on (right_mem_Icc.mpr ht₁_le_star)] at hsub₁
    obtain ⟨hc'₁, hu'₁, ha'₁, hh'₁⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsub₁
    obtain ⟨hc'₂, hu'₂, ha'₂, hh'₂⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsub₂
    obtain ⟨_, _, wH1'₁, hw_mem'₁, hw_val'₁⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hh'₁
    obtain ⟨_, _, wH1'₂, hw_mem'₂, hw_val'₂⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hh'₂
    obtain ⟨tmax, htmax_mem, htmax_max⟩ := isCompact_Icc.exists_isMaxOn
      (⟨tstar, left_mem_Icc.mpr hstar_lt_s₂.le⟩ : (Icc tstar s₂).Nonempty) ((hc'₁.sub hc'₂).norm)
    let D : ℝ := ‖wa₁ tmax - wa₂ tmax‖
    have hwa_diff : ∀ τ ∈ Icc tstar s₂, ‖wa₁ τ - wa₂ τ‖ ≤ D := fun τ hτ ↦ htmax_max hτ
    have hD_le := (mildStep_diff_bounds hstar_lt_s₂ (wa₂ tstar) hc'₁ hc'₂ hu'₁ hu'₂
      hw_mem'₁ hw_mem'₂ hw_val'₁ hw_val'₂ hh'₁ hh'₂ hw_val'₁ hw_val'₂ ha'₁ ha'₂ hR hG hL
      (norm_nonneg _) (fun τ hτ ↦ hb₁ τ (Icc_subset_Icc ht₁_le_star hs₂_le_t₂ hτ))
      (fun τ hτ ↦ hb₂ τ (Icc_subset_Icc ht₁_le_star hs₂_le_t₂ hτ))
      ((gradient_sq_subinterval_le ht₁_le_star hstar_lt_s₂.le hs₂_le_t₂
        hw_mem₁ hw_val₁ hw_val'₁).trans hI_sq.1)
      ((gradient_sq_subinterval_le ht₁_le_star hstar_lt_s₂.le hs₂_le_t₂
        hw_mem₂ hw_val₂ hw_val'₂).trans hI_sq.2)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ht₁_le_star hs₂_le_t₂) hu_lip)
      hwa_diff).1 tmax htmax_mem
    have hd_le_δ : s₂ - tstar ≤ δ := by linarith [min_le_right t₂ (tstar + δ)]
    have hK_le : (1 + 2 * L + |1 - Real.pi ^ 2 / 4| + 6 * R ^ 2) * (s₂ - tstar) +
        12 * R * G * Real.sqrt (s₂ - tstar) ≤ 1 / 2 := by
      have h1 : A * (s₂ - tstar) ≤ 1 / 4 := by
        calc A * (s₂ - tstar) ≤ A * δ := mul_le_mul_of_nonneg_left hd_le_δ hA_pos.le
          _ ≤ A * (1 / (4 * A)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hA_pos.le
          _ = 1 / 4 := by field_simp [hA_pos.ne']
      have h2 : B * Real.sqrt (s₂ - tstar) ≤ 1 / 4 := by
        have hsqrt : Real.sqrt (s₂ - tstar) ≤ 1 / (4 * B) :=
          (Real.sqrt_le_sqrt (hd_le_δ.trans (min_le_right _ _))).trans_eq
            (Real.sqrt_sq (by positivity))
        calc B * Real.sqrt (s₂ - tstar) ≤ B * (1 / (4 * B)) :=
              mul_le_mul_of_nonneg_left hsqrt hB_pos.le
          _ = 1 / 4 := by field_simp [hB_pos.ne']
      have hlen_nn : 0 ≤ s₂ - tstar := sub_nonneg.mpr hstar_lt_s₂.le
      dsimp only [A, B] at h1 h2; nlinarith [Real.sqrt_nonneg (s₂ - tstar)]
    have hD_zero : D = 0 := by nlinarith [norm_nonneg (wa₁ tmax - wa₂ tmax)]
    have hs₂_mem : s₂ ∈ S := ⟨⟨ht₁_le_star.trans hstar_lt_s₂.le, hs₂_le_t₂⟩, fun τ hτ ↦ by
      rcases le_or_gt τ tstar with hle_star | hgt_star
      · exact hstar_eq_on ⟨hτ.1, hle_star⟩
      · exact sub_eq_zero.mp (norm_le_zero_iff.mp
          ((hwa_diff τ ⟨hgt_star.le, hτ.2⟩).trans_eq hD_zero))⟩
    exact hstar_lt_s₂.not_ge (le_csSup hS_bdd hs₂_mem)

/-- Global uniqueness on `[t₁, t₂]` of shifted mild solutions with a Lipschitz feedback `G`. -/
theorem eqOn_shiftedMildSolOn_lipschitzFeedback {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    {L : ℝ} (hL : 0 ≤ L) (G : StateSpaceH → ℝ)
    (hG_lip : ∀ wa₁ wa₂ : StateSpaceH, |G wa₁ - G wa₂| ≤ L * ‖wa₁ - wa₂‖)
    {wa₀ : StateSpaceH} {wa₁ wa₂ : ℝ → StateSpaceH}
    (hsol₁ : IsShiftedMildSolOn t₁ t₂ wa₀ (fun τ ↦ G (wa₁ τ)) wa₁)
    (hsol₂ : IsShiftedMildSolOn t₁ t₂ wa₀ (fun τ ↦ G (wa₂ τ)) wa₂) :
    Set.EqOn wa₁ wa₂ (Icc t₁ t₂) :=
  eqOn_shiftedMildSolOn_of_lip hle hL hsol₁ hsol₂
    (Filter.Eventually.of_forall fun τ ↦ hG_lip (wa₁ τ) (wa₂ τ))

/-- Global uniqueness on `[t₁, t₂]` of shifted mild solutions with a given control `u`. -/
theorem eqOn_shiftedMildSolOn_boundedControl {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    {wa₀ : StateSpaceH} {u : ℝ → ℝ} {wa₁ wa₂ : ℝ → StateSpaceH}
    (hsol₁ : IsShiftedMildSolOn t₁ t₂ wa₀ u wa₁)
    (hsol₂ : IsShiftedMildSolOn t₁ t₂ wa₀ u wa₂) :
    Set.EqOn wa₁ wa₂ (Icc t₁ t₂) :=
  eqOn_shiftedMildSolOn_of_lip hle le_rfl hsol₁ hsol₂
    (Filter.Eventually.of_forall fun τ ↦ by simp)

/-- Global uniqueness on `[t₁, t₂]` of Allen–Cahn mild solutions with a Lipschitz feedback `F`. -/
theorem eqOn_allenCahnMildSolOn_lipschitzFeedback {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    {L : ℝ} (hL : 0 ≤ L) (F : StateSpaceH → ℝ)
    (hF_lip : ∀ ya₁ ya₂ : StateSpaceH, |F ya₁ - F ya₂| ≤ L * ‖ya₁ - ya₂‖)
    {ya₀ : StateSpaceH} {ya₁ ya₂ : ℝ → StateSpaceH}
    (hsol₁ : IsAllenCahnMildSolOn t₁ t₂ ya₀ (fun τ ↦ F (ya₁ τ)) ya₁)
    (hsol₂ : IsAllenCahnMildSolOn t₁ t₂ ya₀ (fun τ ↦ F (ya₂ τ)) ya₂) :
    Set.EqOn ya₁ ya₂ (Icc t₁ t₂) := by
  let G : StateSpaceH → ℝ := fun wa ↦ F (toShiftedStateH.symm wa)
  have hG_lip : ∀ wa₁ wa₂ : StateSpaceH, |G wa₁ - G wa₂| ≤ (2 * L) * ‖wa₁ - wa₂‖ := fun wa₁ wa₂ ↦
    calc |G wa₁ - G wa₂| ≤ L * ‖toShiftedStateH.symm wa₁ - toShiftedStateH.symm wa₂‖ := hF_lip _ _
      _ = L * ‖toShiftedStateH.symm (wa₁ - wa₂)‖ := by rw [map_sub]
      _ ≤ L * (2 * ‖wa₁ - wa₂‖) := mul_le_mul_of_nonneg_left (norm_toShiftedStateH_symm_le _) hL
      _ = (2 * L) * ‖wa₁ - wa₂‖ := by ring
  have hs₁ : IsShiftedMildSolOn t₁ t₂ (toShiftedStateH ya₀)
      (fun τ ↦ G (toShiftedStateH (ya₁ τ))) (fun t ↦ toShiftedStateH (ya₁ t)) := by
    simpa only [G, ContinuousLinearEquiv.symm_apply_apply] using
      (isAllenCahnMildSolOn_iff_isShiftedMildSolOn hle ya₀ (fun τ ↦ F (ya₁ τ)) ya₁).mp hsol₁
  have hs₂ : IsShiftedMildSolOn t₁ t₂ (toShiftedStateH ya₀)
      (fun τ ↦ G (toShiftedStateH (ya₂ τ))) (fun t ↦ toShiftedStateH (ya₂ t)) := by
    simpa only [G, ContinuousLinearEquiv.symm_apply_apply] using
      (isAllenCahnMildSolOn_iff_isShiftedMildSolOn hle ya₀ (fun τ ↦ F (ya₂ τ)) ya₂).mp hsol₂
  exact fun _ ht ↦ toShiftedStateH.injective
    (eqOn_shiftedMildSolOn_lipschitzFeedback hle (by positivity) G hG_lip hs₁ hs₂ ht)

/-- Global uniqueness on `[t₁, t₂]` of Allen–Cahn mild solutions with a given control `u`. -/
theorem eqOn_allenCahnMildSolOn_boundedControl {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    {ya₀ : StateSpaceH} {u : ℝ → ℝ} {ya₁ ya₂ : ℝ → StateSpaceH}
    (hsol₁ : IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya₁)
    (hsol₂ : IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya₂) :
    Set.EqOn ya₁ ya₂ (Icc t₁ t₂) :=
  fun _ ht ↦ toShiftedStateH.injective (eqOn_shiftedMildSolOn_boundedControl hle
    ((isAllenCahnMildSolOn_iff_isShiftedMildSolOn hle _ _ _).mp hsol₁)
    ((isAllenCahnMildSolOn_iff_isShiftedMildSolOn hle _ _ _).mp hsol₂) ht)

end Papers.arxiv_2607_03031
end


