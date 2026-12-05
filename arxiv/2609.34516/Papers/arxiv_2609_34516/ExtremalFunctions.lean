module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "On the
   Nazarov--Shcheglova Conjecture for Sharp Sobolev Inequalities: The Case (n,p)=(3,2)",
   arXiv:2609.34516 (v1), https://arxiv.org/abs/2609.34516. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34516.SharpConstant

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explicit Extremal Functions `f_0`, `V_0`, `U_*` and Uniqueness (Section 3, Step 2)

This module proves the remainder of Step 2 of Section 3 of Jleli--Samet (`arXiv:2609.34516v1`):

1. **Explicit extremals `f_0`, `V_0` on `(-1, 1)` (`\eqref{eq:f0}`--`\eqref{eq:V0}`)**:
   `A^* g_0 = f_0` where `f_0(t) = t(4|t| - 3)/8`, and `V_0 = A f_0 \in X` is given explicitly by
   `V_0(t) = t(1 - |t|)^2(1 + 2|t|)/48`.
2. **Uniqueness for `C_*`**:
   The extremal functions for `C_*` are precisely the nonzero scalar multiples of `V_0`.
3. **Explicit extremal `U_*`, uniqueness, and symmetry for `\lambda_3(3, 1, 2, 1)`
   (`\eqref{eq:U-star}`--`\eqref{eq:Ustar}`)**:
   The extremal functions for `\lambda_3(3, 1, 2, 1)` are precisely the nonzero scalar multiples of
   `U_*`, where `U_*(x) = x^3(16x^2 - 25x + 10)` on `[0, 1/2]` and `U_*(1 - x)` on `[1/2, 1]`, and
   `U_*` satisfies `U_*(1 - x) = U_*(x)` on `[0, 1]`.

## Main declarations

* `Papers.arxiv_2609_34516.extremalFunctionF0Fn`,
  `Papers.arxiv_2609_34516.extremalFunctionF0`,
  `Papers.arxiv_2609_34516.operatorAStar_sgnLInfty_eq`: explicit formula and `A^* g_0 = f_0`.
* `Papers.arxiv_2609_34516.extremalFunctionV0Fn`,
  `Papers.arxiv_2609_34516.extremalFunctionV0`,
  `Papers.arxiv_2609_34516.isExtremalCStar_iff`: explicit `V_0 \in X` and uniqueness for `C_*`.
* `Papers.arxiv_2609_34516.extremalFunctionUStarFn`,
  `Papers.arxiv_2609_34516.extremalFunctionUStar`,
  `Papers.arxiv_2609_34516.isExtremalLambda3_3_1_2_1_iff`,
  `Papers.arxiv_2609_34516.isSymmetricMidpoint01_extremalFunctionUStar`: explicit extremal `U_*`,
  uniqueness up to nonzero scalars for `\lambda_3(3, 1, 2, 1)`, and midpoint symmetry.

## Source correspondence

* `article.tex` (`arXiv:2609.34516v1`):
  * Section 3, Step 2 (`\eqref{eq:Astar-g-0-proj}`--`\eqref{eq:Ustar}`):
    `extremalFunctionF0`, `operatorAStar_sgnLInfty_eq`, `extremalFunctionV0`,
    `isExtremalCStar_iff`, `extremalFunctionUStarFn`, `extremalFunctionUStar`,
    `isExtremalLambda3_3_1_2_1_iff`, `isSymmetricMidpoint01_extremalFunctionUStar`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2609_34516

open TauCeti

local instance instIsFiniteMeasureIooExt :
    IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩

local instance instIsFiniteMeasureIooPosExt :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

private lemma lp_top_norm_le_of_ae' {μ : Measure ℝ} (f : Lp ℝ ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖(f : ℝ → ℝ) x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound h)

private lemma measurable_real_sign' : Measurable Real.sign := by
  have h : Real.sign = fun r : ℝ ↦ if r < 0 then -1 else if 0 < r then 1 else 0 := by
    ext r
    rcases lt_trichotomy r 0 with h | rfl | h
    · simp [Real.sign_of_neg h, h]
    · simp
    · simp [Real.sign_of_pos h, h, not_lt.2 h.le]
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

/-! ### Explicit extremals `f_0` and `V_0` on `(-1, 1)` -/

/-- Explicit extremal function `f_0(t) = \frac{t(4|t| - 3)}{8}` (`\eqref{eq:f0}`). -/
@[expose] def extremalFunctionF0Fn (t : ℝ) : ℝ :=
  t * (4 * |t| - 3) / 8

theorem memLp_extremalFunctionF0Fn :
    MemLp extremalFunctionF0Fn 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hcont : Continuous extremalFunctionF0Fn := by unfold extremalFunctionF0Fn; fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs]
  unfold extremalFunctionF0Fn
  have habs : |t| ≤ 1 := abs_le.2 ⟨(mem_Ioo.1 ht).1.le, (mem_Ioo.1 ht).2.le⟩
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h1 : |4 * |t| - 3| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith [abs_nonneg t]
  nlinarith [abs_nonneg t]

/-- `f_0 \in L^2(-1, 1)` (`\eqref{eq:f0}`). -/
def extremalFunctionF0 : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  memLp_extremalFunctionF0Fn.toLp extremalFunctionF0Fn

theorem extremalFunctionF0_coeFn_ae :
    (extremalFunctionF0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] extremalFunctionF0Fn :=
  memLp_extremalFunctionF0Fn.coeFn_toLp

private lemma integral_sign_mul_rampPhiFn {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∫ x in Ioo (-1 : ℝ) 1, Real.sign x * rampPhiFn x t =
      1 / 2 - t + (1 / 2) * t * |t| := by
  have h1 : IntegrableOn (fun x ↦ Real.sign x * rampPhiFn x t) (Ioo (-1 : ℝ) 1) volume := by
    have hcont : Continuous (fun x ↦ rampPhiFn x t) := by
      simp only [rampPhiFn_apply]; fun_prop
    refine Integrable.mono' (g := fun _ ↦ (1 : ℝ) * (|t| + 1)) (integrableOn_const (by simp))
      (measurable_real_sign'.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hs : |Real.sign x| ≤ 1 := by
      rcases lt_trichotomy x 0 with h | h | h
      · simp [Real.sign_of_neg h]
      · simp [h]
      · simp [Real.sign_of_pos h]
    have hr : |rampPhiFn x t| ≤ |t| + 1 := by
      rw [rampPhiFn_apply]
      rcases le_total (x - t) 0 with h | h
      · rw [max_eq_right h, abs_zero]; linarith [abs_nonneg t]
      · rw [max_eq_left h, abs_of_nonneg h]
        linarith [(mem_Ioo.1 hx).2, neg_le_abs t]
    exact mul_le_mul hs hr (abs_nonneg _) zero_le_one
  have hi1 : IntervalIntegrable (fun x ↦ Real.sign x * rampPhiFn x t) volume (-1) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact (integrableOn_Ioc_iff_integrableOn_Ioo).2
      (h1.mono_set (Ioo_subset_Ioo_right (by norm_num : (0 : ℝ) ≤ 1)))
  have hi2 : IntervalIntegrable (fun x ↦ Real.sign x * rampPhiFn x t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_Ioc_iff_integrableOn_Ioo).2
      (h1.mono_set (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0)))
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : ∫ x in (-1 : ℝ)..0, Real.sign x * rampPhiFn x t =
      -∫ x in (-1 : ℝ)..0, rampPhiFn x t := by
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 0 →
        Real.sign x * rampPhiFn x t = -rampPhiFn x t := by
      have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by rw [ae_iff]; simp
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      filter_upwards [hne] with x hx0 hx
      rw [Real.sign_of_neg (lt_of_le_of_ne (mem_Ioc.1 hx).2 hx0)]
      ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg]
  have hright : ∫ x in (0 : ℝ)..1, Real.sign x * rampPhiFn x t =
      ∫ x in (0 : ℝ)..1, rampPhiFn x t := by
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
        Real.sign x * rampPhiFn x t = rampPhiFn x t := by
      rw [uIoc_of_le zero_le_one]
      filter_upwards with x hx
      rw [Real.sign_of_pos (mem_Ioc.1 hx).1]
      ring
    exact intervalIntegral.integral_congr_ae hae
  rw [hleft, hright]
  rcases le_total t 0 with ht0 | ht0
  · rw [abs_of_nonpos ht0]
    have hL : ∫ x in (-1 : ℝ)..0, rampPhiFn x t = t ^ 2 / 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
        (by apply Continuous.intervalIntegrable; simp only [rampPhiFn_apply]; fun_prop)
        (by apply Continuous.intervalIntegrable; simp only [rampPhiFn_apply]; fun_prop)]
      have hL1 : ∫ x in (-1 : ℝ)..t, rampPhiFn x t = 0 := by
        have hc : ∫ x in (-1 : ℝ)..t, rampPhiFn x t = ∫ _ in (-1 : ℝ)..t, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [uIcc_of_le (mem_Ioo.1 ht).1.le] at hx
          simp [rampPhiFn_apply, max_eq_right (sub_nonpos.2 hx.2)]
        rw [hc, intervalIntegral.integral_zero]
      have hL2 : ∫ x in t..0, rampPhiFn x t = t ^ 2 / 2 := by
        have hc : ∫ x in t..0, rampPhiFn x t = ∫ x in t..0, (x - t) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [uIcc_of_le ht0] at hx
          simp [rampPhiFn_apply, max_eq_left (sub_nonneg.2 hx.1)]
        rw [hc]
        have hd : ∀ x ∈ uIcc t 0, HasDerivAt (fun s : ℝ ↦ (s - t) ^ 2 / 2) (x - t) x :=
          fun x _ ↦ ((((hasDerivAt_id x).sub_const t).pow 2).div_const (2 : ℝ)).congr_deriv
            (by norm_num)
        have hint : IntervalIntegrable (fun x : ℝ ↦ x - t) volume t 0 := by
          apply Continuous.intervalIntegrable; fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        ring
      rw [hL1, hL2, zero_add]
    have hR : ∫ x in (0 : ℝ)..1, rampPhiFn x t = 1 / 2 - t := by
      have hc : ∫ x in (0 : ℝ)..1, rampPhiFn x t = ∫ x in (0 : ℝ)..1, (x - t) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le zero_le_one] at hx
        simp [rampPhiFn_apply, max_eq_left (sub_nonneg.2 (ht0.trans hx.1))]
      rw [hc]
      have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ (s - t) ^ 2 / 2) (x - t) x :=
        fun x _ ↦ ((((hasDerivAt_id x).sub_const t).pow 2).div_const (2 : ℝ)).congr_deriv
          (by norm_num)
      have hint : IntervalIntegrable (fun x : ℝ ↦ x - t) volume 0 1 := by
        apply Continuous.intervalIntegrable; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      ring
    rw [hL, hR]
    ring
  · rw [abs_of_nonneg ht0]
    have hL : ∫ x in (-1 : ℝ)..0, rampPhiFn x t = 0 := by
      have hc : ∫ x in (-1 : ℝ)..0, rampPhiFn x t = ∫ _ in (-1 : ℝ)..0, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
        simp [rampPhiFn_apply, max_eq_right (sub_nonpos.2 (hx.2.trans ht0))]
      rw [hc, intervalIntegral.integral_zero]
    have hR : ∫ x in (0 : ℝ)..1, rampPhiFn x t = (1 - t) ^ 2 / 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
        (by apply Continuous.intervalIntegrable; simp only [rampPhiFn_apply]; fun_prop)
        (by apply Continuous.intervalIntegrable; simp only [rampPhiFn_apply]; fun_prop)]
      have hR1 : ∫ x in (0 : ℝ)..t, rampPhiFn x t = 0 := by
        have hc : ∫ x in (0 : ℝ)..t, rampPhiFn x t = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [uIcc_of_le ht0] at hx
          simp [rampPhiFn_apply, max_eq_right (sub_nonpos.2 hx.2)]
        rw [hc, intervalIntegral.integral_zero]
      have hR2 : ∫ x in t..1, rampPhiFn x t = (1 - t) ^ 2 / 2 := by
        have hc : ∫ x in t..1, rampPhiFn x t = ∫ x in t..1, (x - t) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [uIcc_of_le (mem_Ioo.1 ht).2.le] at hx
          simp [rampPhiFn_apply, max_eq_left (sub_nonneg.2 hx.1)]
        rw [hc]
        have hd : ∀ x ∈ uIcc t 1, HasDerivAt (fun s : ℝ ↦ (s - t) ^ 2 / 2) (x - t) x :=
          fun x _ ↦ ((((hasDerivAt_id x).sub_const t).pow 2).div_const (2 : ℝ)).congr_deriv
            (by norm_num)
        have hint : IntervalIntegrable (fun x : ℝ ↦ x - t) volume t 1 := by
          apply Continuous.intervalIntegrable; fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        ring
      rw [hR1, hR2, zero_add]
    rw [hL, hR]
    ring

/-- Step 2 (`\eqref{eq:f0}`): `A^* g_0 = f_0`. -/
theorem operatorAStar_sgnLInfty_eq :
    operatorAStar sgnLInfty = extremalFunctionF0 := by
  let FFn : ℝ → ℝ := fun t ↦ 1 / 2 - t + (1 / 2) * t * |t|
  have hF_mem : MemLp FFn 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have hcont : Continuous FFn := by dsimp only [FFn]; fun_prop
    refine MemLp.of_bound hcont.aestronglyMeasurable 2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    dsimp only [FFn]
    set a := |t|
    have ha_nonneg : 0 ≤ a := abs_nonneg t
    have habs : a ≤ 1 := abs_le.2 ⟨(mem_Ioo.1 ht).1.le, (mem_Ioo.1 ht).2.le⟩
    have h1 : |1 / 2 - t + 1 / 2 * t * a| ≤ |1 / 2| + |t| + |1 / 2 * t * a| := by
      calc |1 / 2 - t + 1 / 2 * t * a|
          ≤ |1 / 2 - t| + |1 / 2 * t * a| := abs_add_le _ _
        _ ≤ |1 / 2| + |t| + |1 / 2 * t * a| := add_le_add_left (abs_sub (1 / 2 : ℝ) t) _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg ha_nonneg] at h1
    have ha_eq : |t| = a := rfl
    rw [ha_eq] at h1
    nlinarith
  let F : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := hF_mem.toLp FFn
  have hF_coe : (F : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] FFn := hF_mem.coeFn_toLp
  have hAStar_F : operatorAStar sgnLInfty = orthProjPoly2 F := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_operatorAStar_eq]
    have horthF : ⟪orthProjPoly2 F, w⟫_ℝ = ⟪F, orthProjPoly2 w⟫_ℝ := by
      have hw_split : projPoly2 w + orthProjPoly2 w = w := add_sub_cancel _ _
      have hp1 : ⟪orthProjPoly2 F, projPoly2 w⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (projPoly2_mem w) (orthProjPoly2_mem_orthogonal F)
      calc ⟪orthProjPoly2 F, w⟫_ℝ
          = ⟪orthProjPoly2 F, projPoly2 w + orthProjPoly2 w⟫_ℝ := by rw [hw_split]
        _ = ⟪orthProjPoly2 F, projPoly2 w⟫_ℝ + ⟪orthProjPoly2 F, orthProjPoly2 w⟫_ℝ :=
          inner_add_right _ _ _
        _ = ⟪F, orthProjPoly2 w⟫_ℝ := by
          rw [hp1, zero_add, inner_orthProjPoly2_eq_left (orthProjPoly2_mem_orthogonal w)]
    rw [horthF, L2.inner_def]
    have hAw : (operatorA w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun x ↦ ∫ t in Ioo (-1 : ℝ) 1, rampPhiFn x t * (orthProjPoly2 w : ℝ → ℝ) t := by
      filter_upwards [operatorA_coeFn_ae w] with x hx
      have hcomm : ⟪projRampR x, w⟫_ℝ = ⟪rampPhi x, orthProjPoly2 w⟫_ℝ := by
        have hw_split : projPoly2 w + orthProjPoly2 w = w := add_sub_cancel _ _
        have hp1 : ⟪orthProjPoly2 (rampPhi x), projPoly2 w⟫_ℝ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (projPoly2_mem w)
            (orthProjPoly2_mem_orthogonal _)
        calc ⟪projRampR x, w⟫_ℝ
            = ⟪orthProjPoly2 (rampPhi x), w⟫_ℝ := rfl
          _ = ⟪orthProjPoly2 (rampPhi x), projPoly2 w + orthProjPoly2 w⟫_ℝ := by rw [hw_split]
          _ = ⟪orthProjPoly2 (rampPhi x), projPoly2 w⟫_ℝ +
                ⟪orthProjPoly2 (rampPhi x), orthProjPoly2 w⟫_ℝ := inner_add_right _ _ _
          _ = ⟪rampPhi x, orthProjPoly2 w⟫_ℝ := by
            rw [hp1, zero_add, inner_orthProjPoly2_eq_left (orthProjPoly2_mem_orthogonal w)]
      rw [hx, hcomm, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [rampPhi_coeFn_ae x] with t ht
      rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
    have hlhs : ∫ x in Ioo (-1 : ℝ) 1, (sgnLInfty : ℝ → ℝ) x * (operatorA w : ℝ → ℝ) x =
        ∫ x in Ioo (-1 : ℝ) 1, ∫ t in Ioo (-1 : ℝ) 1,
          Real.sign x * rampPhiFn x t * (orthProjPoly2 w : ℝ → ℝ) t := by
      refine integral_congr_ae ?_
      filter_upwards [sgnLInfty_coeFn_ae, hAw] with x h1 h2
      rw [h1, h2, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ by ring)
    let μ := volume.restrict (Ioo (-1 : ℝ) 1)
    have hfub_int : Integrable (fun p : ℝ × ℝ ↦
        Real.sign p.1 * rampPhiFn p.1 p.2 * (orthProjPoly2 w : ℝ → ℝ) p.2) (μ.prod μ) := by
      have haes : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          Real.sign p.1 * rampPhiFn p.1 p.2 * (orthProjPoly2 w : ℝ → ℝ) p.2) (μ.prod μ) :=
        (((measurable_real_sign'.comp_aemeasurable
          measurable_fst.aemeasurable).aestronglyMeasurable).mul
          (by simp only [rampPhiFn_apply]; fun_prop :
            Continuous (fun p : ℝ × ℝ ↦ rampPhiFn p.1 p.2)).aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable (orthProjPoly2 w)).comp_quasiMeasurePreserving
            MeasureTheory.Measure.quasiMeasurePreserving_snd)
      refine Integrable.mono' (g := fun p : ℝ × ℝ ↦ 2 * |(orthProjPoly2 w : ℝ → ℝ) p.2|)
        (Integrable.mul_prod (integrable_const (2 : ℝ))
          ((Lp.memLp (orthProjPoly2 w)).integrable one_le_two).norm)
        haes ?_
      have hm1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Ioo (-1 : ℝ) 1 :=
        MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      have hm2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ Ioo (-1 : ℝ) 1 :=
        MeasureTheory.Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hm1, hm2] with p hm1 hm2
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hs : |Real.sign p.1| ≤ 1 := by
        rcases lt_trichotomy p.1 0 with h | h | h
        · simp [Real.sign_of_neg h]
        · simp [h]
        · simp [Real.sign_of_pos h]
      have hr : |rampPhiFn p.1 p.2| ≤ 2 := by
        rw [rampPhiFn_apply]
        rcases le_total (p.1 - p.2) 0 with h | h
        · rw [max_eq_right h, abs_zero]; norm_num
        · rw [max_eq_left h, abs_of_nonneg h]
          linarith [(mem_Ioo.1 hm1).2, (mem_Ioo.1 hm2).1]
      calc |Real.sign p.1| * |rampPhiFn p.1 p.2| * |(orthProjPoly2 w : ℝ → ℝ) p.2|
          ≤ (1 * 2) * |(orthProjPoly2 w : ℝ → ℝ) p.2| :=
            mul_le_mul_of_nonneg_right (mul_le_mul hs hr (abs_nonneg _) zero_le_one) (abs_nonneg _)
        _ = 2 * |(orthProjPoly2 w : ℝ → ℝ) p.2| := by ring
    have hrhs : ∫ t in Ioo (-1 : ℝ) 1, ⟪(F : ℝ → ℝ) t, (orthProjPoly2 w : ℝ → ℝ) t⟫_ℝ =
        ∫ t in Ioo (-1 : ℝ) 1, ∫ x in Ioo (-1 : ℝ) 1,
          Real.sign x * rampPhiFn x t * (orthProjPoly2 w : ℝ → ℝ) t := by
      refine integral_congr_ae ?_
      filter_upwards [hF_coe, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [RCLike.inner_apply, conj_trivial, ht, mul_comm]
      dsimp only [FFn]
      rw [← integral_sign_mul_rampPhiFn hmem, ← MeasureTheory.integral_mul_const]
    rw [hlhs, hrhs, MeasureTheory.integral_integral_swap hfub_int]
  have hF_0 : ⟪F, poly2Lp 1 0 0⟫_ℝ = 1 := by
    rw [L2.inner_def]
    have hae : (fun t ↦ ⟪(F : ℝ → ℝ) t, (poly2Lp 1 0 0 : ℝ → ℝ) t⟫_ℝ) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ FFn t := by
      filter_upwards [hF_coe, poly2Lp_coeFn_ae 1 0 0] with t h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]
      simp [poly2Fn_apply]
    rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
        (by dsimp only [FFn]; apply Continuous.intervalIntegrable; fun_prop)
        (by dsimp only [FFn]; apply Continuous.intervalIntegrable; fun_prop)]
    have hL : ∫ t in (-1 : ℝ)..0, FFn t = 5 / 6 := by
      have hc : ∫ t in (-1 : ℝ)..0, FFn t = ∫ t in (-1 : ℝ)..0, (1 / 2 - t - t ^ 2 / 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
        dsimp only [FFn]
        rw [abs_of_nonpos ht.2]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc (-1 : ℝ) 0,
          HasDerivAt (fun s : ℝ ↦ s / 2 - s ^ 2 / 2 - s ^ 3 / 6) (1 / 2 - t - t ^ 2 / 2) t :=
        fun t _ ↦ ((((hasDerivAt_id t).div_const (2 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).sub
          ((hasDerivAt_pow 3 t).div_const (6 : ℝ))).congr_deriv (by norm_num; ring)
      have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / 2 - t - t ^ 2 / 2) volume (-1) 0 := by
        apply Continuous.intervalIntegrable; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      norm_num
    have hR : ∫ t in (0 : ℝ)..1, FFn t = 1 / 6 := by
      have hc : ∫ t in (0 : ℝ)..1, FFn t = ∫ t in (0 : ℝ)..1, (1 / 2 - t + t ^ 2 / 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        dsimp only [FFn]
        rw [abs_of_nonneg ht.1]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s / 2 - s ^ 2 / 2 + s ^ 3 / 6) (1 / 2 - t + t ^ 2 / 2) t :=
        fun t _ ↦ ((((hasDerivAt_id t).div_const (2 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).add
          ((hasDerivAt_pow 3 t).div_const (6 : ℝ))).congr_deriv (by norm_num; ring)
      have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / 2 - t + t ^ 2 / 2) volume 0 1 := by
        apply Continuous.intervalIntegrable; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      norm_num
    rw [hL, hR]
    norm_num
  have hF_1 : ⟪F, poly2Lp 0 1 0⟫_ℝ = -5 / 12 := by
    rw [L2.inner_def]
    have hae : (fun t ↦ ⟪(F : ℝ → ℝ) t, (poly2Lp 0 1 0 : ℝ → ℝ) t⟫_ℝ) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ FFn t * t := by
      filter_upwards [hF_coe, poly2Lp_coeFn_ae 0 1 0] with t h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]
      simp [poly2Fn_apply, mul_comm]
    rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
        (by dsimp only [FFn]; apply Continuous.intervalIntegrable; fun_prop)
        (by dsimp only [FFn]; apply Continuous.intervalIntegrable; fun_prop)]
    have hL : ∫ t in (-1 : ℝ)..0, FFn t * t = -11 / 24 := by
      have hc : ∫ t in (-1 : ℝ)..0, FFn t * t =
          ∫ t in (-1 : ℝ)..0, (t / 2 - t ^ 2 - t ^ 3 / 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
        dsimp only [FFn]
        rw [abs_of_nonpos ht.2]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc (-1 : ℝ) 0,
          HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4 - s ^ 3 / 3 - s ^ 4 / 8)
            (t / 2 - t ^ 2 - t ^ 3 / 2) t :=
        fun t _ ↦ ((((hasDerivAt_pow 2 t).div_const (4 : ℝ)).sub
          ((hasDerivAt_pow 3 t).div_const (3 : ℝ))).sub
          ((hasDerivAt_pow 4 t).div_const (8 : ℝ))).congr_deriv (by norm_num; ring)
      have hint : IntervalIntegrable (fun t : ℝ ↦ t / 2 - t ^ 2 - t ^ 3 / 2) volume (-1) 0 := by
        apply Continuous.intervalIntegrable; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      norm_num
    have hR : ∫ t in (0 : ℝ)..1, FFn t * t = 1 / 24 := by
      have hc : ∫ t in (0 : ℝ)..1, FFn t * t = ∫ t in (0 : ℝ)..1, (t / 2 - t ^ 2 + t ^ 3 / 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        dsimp only [FFn]
        rw [abs_of_nonneg ht.1]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4 - s ^ 3 / 3 + s ^ 4 / 8)
            (t / 2 - t ^ 2 + t ^ 3 / 2) t :=
        fun t _ ↦ ((((hasDerivAt_pow 2 t).div_const (4 : ℝ)).sub
          ((hasDerivAt_pow 3 t).div_const (3 : ℝ))).add
          ((hasDerivAt_pow 4 t).div_const (8 : ℝ))).congr_deriv (by norm_num; ring)
      have hint : IntervalIntegrable (fun t : ℝ ↦ t / 2 - t ^ 2 + t ^ 3 / 2) volume 0 1 := by
        apply Continuous.intervalIntegrable; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      norm_num
    rw [hL, hR]
    norm_num
  have hF_2 : ⟪F, poly2Lp (-1 / 3) 0 1⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun t ↦ ⟪(F : ℝ → ℝ) t, (poly2Lp (-1 / 3) 0 1 : ℝ → ℝ) t⟫_ℝ) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ FFn t * (-1 / 3 + t ^ 2) := by
      filter_upwards [hF_coe, poly2Lp_coeFn_ae (-1 / 3) 0 1] with t h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]
      simp [poly2Fn_apply, mul_comm]
    rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
        (by dsimp only [FFn]; apply Continuous.intervalIntegrable; fun_prop)
        (by dsimp only [FFn]; apply Continuous.intervalIntegrable; fun_prop)]
    have hL : ∫ t in (-1 : ℝ)..0, FFn t * (-1 / 3 + t ^ 2) = 7 / 180 := by
      have hc : ∫ t in (-1 : ℝ)..0, FFn t * (-1 / 3 + t ^ 2) =
          ∫ t in (-1 : ℝ)..0, (-1 / 6 + t / 3 + (2 / 3) * t ^ 2 - t ^ 3 - t ^ 4 / 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
        dsimp only [FFn]
        rw [abs_of_nonpos ht.2]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc (-1 : ℝ) 0,
          HasDerivAt (fun s : ℝ ↦ -s / 6 + s ^ 2 / 6 + s ^ 3 * (2 / 9) - s ^ 4 / 4 - s ^ 5 / 10)
            (-1 / 6 + t / 3 + (2 / 3) * t ^ 2 - t ^ 3 - t ^ 4 / 2) t :=
        fun t _ ↦ ((((((hasDerivAt_id t).neg.div_const (6 : ℝ)).add
          ((hasDerivAt_pow 2 t).div_const (6 : ℝ))).add
          ((hasDerivAt_pow 3 t).mul_const (2 / 9 : ℝ))).sub
          ((hasDerivAt_pow 4 t).div_const (4 : ℝ))).sub
          ((hasDerivAt_pow 5 t).div_const (10 : ℝ))).congr_deriv (by norm_num; ring)
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ -1 / 6 + t / 3 + (2 / 3) * t ^ 2 - t ^ 3 - t ^ 4 / 2) volume (-1) 0 := by
        apply Continuous.intervalIntegrable; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      norm_num
    have hR : ∫ t in (0 : ℝ)..1, FFn t * (-1 / 3 + t ^ 2) = -7 / 180 := by
      have hc : ∫ t in (0 : ℝ)..1, FFn t * (-1 / 3 + t ^ 2) =
          ∫ t in (0 : ℝ)..1, (-1 / 6 + t / 3 + (1 / 3) * t ^ 2 - t ^ 3 + t ^ 4 / 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        dsimp only [FFn]
        rw [abs_of_nonneg ht.1]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -s / 6 + s ^ 2 / 6 + s ^ 3 * (1 / 9) - s ^ 4 / 4 + s ^ 5 / 10)
            (-1 / 6 + t / 3 + (1 / 3) * t ^ 2 - t ^ 3 + t ^ 4 / 2) t :=
        fun t _ ↦ ((((((hasDerivAt_id t).neg.div_const (6 : ℝ)).add
          ((hasDerivAt_pow 2 t).div_const (6 : ℝ))).add
          ((hasDerivAt_pow 3 t).mul_const (1 / 9 : ℝ))).sub
          ((hasDerivAt_pow 4 t).div_const (4 : ℝ))).add
          ((hasDerivAt_pow 5 t).div_const (10 : ℝ))).congr_deriv (by norm_num; ring)
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ -1 / 6 + t / 3 + (1 / 3) * t ^ 2 - t ^ 3 + t ^ 4 / 2) volume 0 1 := by
        apply Continuous.intervalIntegrable; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      norm_num
    rw [hL, hR]
    norm_num
  rw [hAStar_F, orthProjPoly2_apply,
    projPoly2_eq_explicit F, hF_0, hF_1, hF_2]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub F _, hF_coe,
    Lp.coeFn_add (((1 / 2 : ℝ) * 1) • poly2Lp 1 0 0 + ((3 / 2 : ℝ) * (-5 / 12)) • poly2Lp 0 1 0)
      (((45 / 8 : ℝ) * 0) • poly2Lp (-1 / 3) 0 1),
    Lp.coeFn_add (((1 / 2 : ℝ) * 1) • poly2Lp 1 0 0) (((3 / 2 : ℝ) * (-5 / 12)) • poly2Lp 0 1 0),
    Lp.coeFn_smul ((1 / 2 : ℝ) * 1) (poly2Lp 1 0 0),
    Lp.coeFn_smul ((3 / 2 : ℝ) * (-5 / 12)) (poly2Lp 0 1 0),
    Lp.coeFn_smul ((45 / 8 : ℝ) * 0) (poly2Lp (-1 / 3) 0 1),
    poly2Lp_coeFn_ae 1 0 0, poly2Lp_coeFn_ae 0 1 0, poly2Lp_coeFn_ae (-1 / 3) 0 1,
    extremalFunctionF0_coeFn_ae] with t hsub hF h1 h2 h3 h4 h5 h6 h7 h8 hf0
  rw [hsub, Pi.sub_apply, hF, h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply,
    h4, Pi.smul_apply, h5, Pi.smul_apply, h6, h7, h8, hf0]
  simp only [FFn, poly2Fn_apply, extremalFunctionF0Fn]
  simp only [smul_eq_mul]
  ring

/-- Explicit extremal function `V_0(t) = \frac{t(1 - |t|)^2(1 + 2|t|)}{48}` on `[-1, 1]`
(`\eqref{eq:V0}`). -/
@[expose] def extremalFunctionV0Fn (t : ℝ) : ℝ :=
  t * (1 - |t|) ^ 2 * (1 + 2 * |t|) / 48

private lemma intervalIntegral_congr_Ioo {a b x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y)
    {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) :
    ∫ s in x..y, f s = ∫ s in x..y, g s := by
  have hsub : Ioo x y ⊆ Ioo a b := fun s hs ↦
    mem_Ioo.2 ⟨lt_of_le_of_lt (mem_Icc.1 hx).1 (mem_Ioo.1 hs).1,
      lt_of_lt_of_le (mem_Ioo.1 hs).2 (mem_Icc.1 hy).2⟩
  have hae : ∀ᵐ s ∂volume.restrict (Ioc x y), f s = g s := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := x) (b := y))]
    exact ae_restrict_of_ae_restrict_of_subset hsub hfg
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hxy]
  rwa [ae_restrict_iff' measurableSet_Ioc] at hae

private lemma integral_extremalFunctionF0Fn {t : ℝ} (_ht : t ∈ Icc (-1 : ℝ) 1) :
    ∫ s in (-1 : ℝ)..t, extremalFunctionF0Fn s =
      (1 - |t|) * (1 + |t| - 8 * |t| ^ 2) / 48 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
    (by unfold extremalFunctionF0Fn; apply Continuous.intervalIntegrable; fun_prop)
    (by unfold extremalFunctionF0Fn; apply Continuous.intervalIntegrable; fun_prop)]
  have hm1_0 : ∫ s in (-1 : ℝ)..0, extremalFunctionF0Fn s = 1 / 48 := by
    have hc : ∫ s in (-1 : ℝ)..0, extremalFunctionF0Fn s =
        ∫ s in (-1 : ℝ)..0, (-s ^ 2 / 2 - 3 * s / 8) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hs
      unfold extremalFunctionF0Fn
      rw [abs_of_nonpos hs.2]
      ring
    rw [hc]
    have hd : ∀ s ∈ uIcc (-1 : ℝ) 0,
        HasDerivAt (fun r : ℝ ↦ -r ^ 3 / 6 - 3 * r ^ 2 / 16) (-s ^ 2 / 2 - 3 * s / 8) s := by
      intro s _
      exact (((hasDerivAt_pow 3 s).neg.div_const (6 : ℝ)).sub
        (((hasDerivAt_pow 2 s).const_mul (3 : ℝ)).div_const (16 : ℝ))).congr_deriv
        (by norm_num; ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ -s ^ 2 / 2 - 3 * s / 8) volume (-1) 0 := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    norm_num
  rw [hm1_0]
  rcases le_total t 0 with ht0 | ht0
  · rw [abs_of_nonpos ht0]
    have hc : ∫ s in (0 : ℝ)..t, extremalFunctionF0Fn s =
        ∫ s in (0 : ℝ)..t, (-s ^ 2 / 2 - 3 * s / 8) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_ge ht0] at hs
      unfold extremalFunctionF0Fn
      rw [abs_of_nonpos hs.2]
      ring
    rw [hc]
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ -r ^ 3 / 6 - 3 * r ^ 2 / 16) (-s ^ 2 / 2 - 3 * s / 8) s := by
      intro s _
      exact (((hasDerivAt_pow 3 s).neg.div_const (6 : ℝ)).sub
        (((hasDerivAt_pow 2 s).const_mul (3 : ℝ)).div_const (16 : ℝ))).congr_deriv
        (by norm_num; ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ -s ^ 2 / 2 - 3 * s / 8) volume 0 t := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  · rw [abs_of_nonneg ht0]
    have hc : ∫ s in (0 : ℝ)..t, extremalFunctionF0Fn s =
        ∫ s in (0 : ℝ)..t, (s ^ 2 / 2 - 3 * s / 8) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht0] at hs
      unfold extremalFunctionF0Fn
      rw [abs_of_nonneg hs.1]
      ring
    rw [hc]
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ r ^ 3 / 6 - 3 * r ^ 2 / 16) (s ^ 2 / 2 - 3 * s / 8) s := by
      intro s _
      exact (((hasDerivAt_pow 3 s).div_const (6 : ℝ)).sub
        (((hasDerivAt_pow 2 s).const_mul (3 : ℝ)).div_const (16 : ℝ))).congr_deriv
        (by norm_num; ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 / 2 - 3 * s / 8) volume 0 t := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring

private lemma integral_prim_extremalFunctionF0Fn {t : ℝ} (_ht : t ∈ Icc (-1 : ℝ) 1) :
    ∫ s in (-1 : ℝ)..t, ((1 - |s|) * (1 + |s| - 8 * |s| ^ 2) / 48) =
      extremalFunctionV0Fn t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hm1_0 : ∫ s in (-1 : ℝ)..0, ((1 - |s|) * (1 + |s| - 8 * |s| ^ 2) / 48) = 0 := by
    have hc : ∫ s in (-1 : ℝ)..0, ((1 - |s|) * (1 + |s| - 8 * |s| ^ 2) / 48) =
        ∫ s in (-1 : ℝ)..0, ((-8 * s ^ 3 - 9 * s ^ 2 + 1) / 48) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hs
      rw [abs_of_nonpos hs.2]
      ring
    rw [hc]
    have hd : ∀ s ∈ uIcc (-1 : ℝ) 0,
        HasDerivAt (fun r : ℝ ↦ (-2 * r ^ 4 - 3 * r ^ 3 + r) / 48)
          ((-8 * s ^ 3 - 9 * s ^ 2 + 1) / 48) s := by
      intro s _
      exact (((((hasDerivAt_pow 4 s).const_mul (-2 : ℝ)).sub
        ((hasDerivAt_pow 3 s).const_mul (3 : ℝ))).add
        (hasDerivAt_id s)).div_const (48 : ℝ)).congr_deriv (by norm_num; ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ (-8 * s ^ 3 - 9 * s ^ 2 + 1) / 48)
        volume (-1) 0 := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    norm_num
  rw [hm1_0, zero_add]
  rcases le_total t 0 with ht0 | ht0
  · unfold extremalFunctionV0Fn
    rw [abs_of_nonpos ht0]
    have hc : ∫ s in (0 : ℝ)..t, ((1 - |s|) * (1 + |s| - 8 * |s| ^ 2) / 48) =
        ∫ s in (0 : ℝ)..t, ((-8 * s ^ 3 - 9 * s ^ 2 + 1) / 48) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_ge ht0] at hs
      rw [abs_of_nonpos hs.2]
      ring
    rw [hc]
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ (-2 * r ^ 4 - 3 * r ^ 3 + r) / 48)
          ((-8 * s ^ 3 - 9 * s ^ 2 + 1) / 48) s := by
      intro s _
      exact (((((hasDerivAt_pow 4 s).const_mul (-2 : ℝ)).sub
        ((hasDerivAt_pow 3 s).const_mul (3 : ℝ))).add
        (hasDerivAt_id s)).div_const (48 : ℝ)).congr_deriv (by norm_num; ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ (-8 * s ^ 3 - 9 * s ^ 2 + 1) / 48)
        volume 0 t := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  · unfold extremalFunctionV0Fn
    rw [abs_of_nonneg ht0]
    have hc : ∫ s in (0 : ℝ)..t, ((1 - |s|) * (1 + |s| - 8 * |s| ^ 2) / 48) =
        ∫ s in (0 : ℝ)..t, ((8 * s ^ 3 - 9 * s ^ 2 + 1) / 48) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht0] at hs
      rw [abs_of_nonneg hs.1]
      ring
    rw [hc]
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ (2 * r ^ 4 - 3 * r ^ 3 + r) / 48)
          ((8 * s ^ 3 - 9 * s ^ 2 + 1) / 48) s := by
      intro s _
      exact (((((hasDerivAt_pow 4 s).const_mul (2 : ℝ)).sub
        ((hasDerivAt_pow 3 s).const_mul (3 : ℝ))).add
        (hasDerivAt_id s)).div_const (48 : ℝ)).congr_deriv (by norm_num; ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ (8 * s ^ 3 - 9 * s ^ 2 + 1) / 48)
        volume 0 t := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring

private lemma exists_extremalFunctionV0_data :
    ∃ V : spaceX,
      operatorD2 V = extremalFunctionF0 ∧
      ∀ t : Icc (-1 : ℝ) 1,
        W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V.1) t =
          extremalFunctionV0Fn t.1 := by
  obtain ⟨V0, hrep0, hrep1, hD2⟩ :=
    exists_wkp2_of_primitive (by norm_num : (-1 : ℝ) < 1) (Lp.memLp extremalFunctionF0)
  have hrep1_eq : ∀ t : Icc (-1 : ℝ) 1,
      W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.derivW1pL (-1) 1 2 V0) t =
        (1 - |t.1|) * (1 + |t.1| - 8 * |t.1| ^ 2) / 48 := by
    intro t
    rw [hrep1 t]
    have hc : ∫ s in (-1 : ℝ)..t.1, (extremalFunctionF0 : ℝ → ℝ) s =
        ∫ s in (-1 : ℝ)..t.1, extremalFunctionF0Fn s :=
      intervalIntegral_congr_Ioo (left_mem_Icc.2 (by norm_num)) t.2 (mem_Icc.1 t.2).1
        extremalFunctionF0_coeFn_ae
    rw [hc, integral_extremalFunctionF0Fn t.2]
  have hrep0_eq : ∀ t : Icc (-1 : ℝ) 1,
      W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V0) t =
        extremalFunctionV0Fn t.1 := by
    intro t
    rw [hrep0 t]
    have hc : ∫ s in (-1 : ℝ)..t.1, ∫ r in (-1 : ℝ)..s, (extremalFunctionF0 : ℝ → ℝ) r =
        ∫ s in (-1 : ℝ)..t.1, ((1 - |s|) * (1 + |s| - 8 * |s| ^ 2) / 48) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (mem_Icc.1 t.2).1] at hs
      have hsIcc : s ∈ Icc (-1 : ℝ) 1 := mem_Icc.2 ⟨hs.1, hs.2.trans (mem_Icc.1 t.2).2⟩
      have h1 := hrep1_eq ⟨s, hsIcc⟩
      rw [hrep1 ⟨s, hsIcc⟩] at h1
      exact h1
    rw [hc, integral_prim_extremalFunctionF0Fn t.2]
  have hV0_mem : V0 ∈ spaceX := by
    refine ⟨?_, ?_, ?_⟩
    · rw [W1p.intervalTraceL_apply]
      refine Prod.ext ?_ ?_
      · rw [hrep0_eq ⟨-1, left_mem_Icc.2 (by norm_num)⟩]; unfold extremalFunctionV0Fn; norm_num
      · rw [hrep0_eq ⟨1, right_mem_Icc.2 (by norm_num)⟩]; unfold extremalFunctionV0Fn; norm_num
    · rw [W1p.intervalTraceL_apply]
      refine Prod.ext ?_ ?_
      · rw [hrep1_eq ⟨-1, left_mem_Icc.2 (by norm_num)⟩]; norm_num
      · rw [hrep1_eq ⟨1, right_mem_Icc.2 (by norm_num)⟩]; norm_num
    · have hae : (Wkp.value 2 V0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          extremalFunctionV0Fn := by
        rw [← Wkp.value_firstOrder 1 V0, ← Wkp.firstOrderL_apply]
        filter_upwards [W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
          (Wkp.firstOrderL 1 V0), ae_restrict_mem measurableSet_Ioo] with t ht hmem
        rw [ht, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem),
          hrep0_eq ⟨t, Ioo_subset_Icc_self hmem⟩]
      have hcongr : ∫ t in Ioo (-1 : ℝ) 1, (Wkp.value 2 V0 : ℝ → ℝ) t =
          ∫ t in Ioo (-1 : ℝ) 1, extremalFunctionV0Fn t := integral_congr_ae hae
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hneg_int : ∫ t in (-1 : ℝ)..1, extremalFunctionV0Fn (-t) =
          ∫ t in (-1 : ℝ)..1, extremalFunctionV0Fn t := by
        simp
      have hodd_int : ∫ t in (-1 : ℝ)..1, extremalFunctionV0Fn (-t) =
          -∫ t in (-1 : ℝ)..1, extremalFunctionV0Fn t := by
        have hc : ∫ t in (-1 : ℝ)..1, extremalFunctionV0Fn (-t) =
            ∫ t in (-1 : ℝ)..1, (-extremalFunctionV0Fn t) :=
          intervalIntegral.integral_congr fun t _ ↦ by
            unfold extremalFunctionV0Fn; rw [abs_neg]; ring
        rw [hc, intervalIntegral.integral_neg]
      linarith
  refine ⟨⟨V0, hV0_mem⟩, ?_, hrep0_eq⟩
  exact hD2.trans (Lp.toLp_coeFn _ _)

/-- The explicit extremal function `V_0 \in X` (`\eqref{eq:V0}`). -/
def extremalFunctionV0 : spaceX :=
  Classical.choose exists_extremalFunctionV0_data

theorem operatorD2_extremalFunctionV0 :
    operatorD2 extremalFunctionV0 = extremalFunctionF0 :=
  (Classical.choose_spec exists_extremalFunctionV0_data).1

theorem intervalRepresentativeL_extremalFunctionV0 (t : Icc (-1 : ℝ) 1) :
    W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.firstOrderL 1 extremalFunctionV0.1) t =
      extremalFunctionV0Fn t.1 :=
  (Classical.choose_spec exists_extremalFunctionV0_data).2 t

theorem extremalFunctionV0_ne_zero : extremalFunctionV0 ≠ 0 := by
  intro h0
  have h1 := intervalRepresentativeL_extremalFunctionV0 ⟨1 / 2, by norm_num⟩
  have h01 : extremalFunctionV0.1 = 0 := by rw [h0]; rfl
  rw [h01, map_zero, map_zero] at h1
  simp only [ContinuousMap.zero_apply] at h1
  unfold extremalFunctionV0Fn at h1
  norm_num at h1

private lemma norm_extremalFunctionF0 :
    ‖extremalFunctionF0‖ = 1 / (4 * Real.sqrt 10) := by
  rw [← operatorAStar_sgnLInfty_eq]
  have hpos : (0 : ℝ) < 1 / (4 * Real.sqrt 10) := by positivity
  have hsq_val : (1 / (4 * Real.sqrt 10)) ^ 2 = 1 / 160 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq := norm_sq_operatorAStar_sgnLInfty
  nlinarith [norm_nonneg (operatorAStar sgnLInfty), hpos]

/-- Step 2 (`\eqref{normV0L1}`--`\eqref{eq:Cstar}`): the extremal functions in `X` for
`C_*` are precisely the nonzero scalar multiples of `V_0`. -/
theorem isExtremalCStar_iff (V : spaceX) :
    IsExtremalCStar V ↔ ∃ c : ℝ, c ≠ 0 ∧ V = c • extremalFunctionV0 := by
  have hC : constantCStar = 1 / (4 * Real.sqrt 10) := constantCStar_eq
  have hV0_ext : IsExtremalCStar extremalFunctionV0 := by
    refine ⟨extremalFunctionV0_ne_zero, ?_⟩
    have hV0_ae : (Wkp.value 2 extremalFunctionV0.1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)] extremalFunctionV0Fn := by
      rw [← Wkp.value_firstOrder 1 extremalFunctionV0.1, ← Wkp.firstOrderL_apply]
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 extremalFunctionV0.1), ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [ht, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem),
        intervalRepresentativeL_extremalFunctionV0 ⟨t, Ioo_subset_Icc_self hmem⟩]
    have hL1 : ∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 extremalFunctionV0.1 t| =
        ⟪operatorAStar sgnLInfty, extremalFunctionF0⟫_ℝ := by
      rw [inner_operatorAStar_eq]
      refine integral_congr_ae ?_
      filter_upwards [hV0_ae, sgnLInfty_coeFn_ae,
        operatorA_comp_operatorD2 extremalFunctionV0,
        ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 ht
      rw [h1, h2, ← operatorD2_extremalFunctionV0, h3, h1]
      unfold extremalFunctionV0Fn
      have ht1 : 0 ≤ 1 - |t| := by
        have : |t| ≤ 1 := abs_le.2 ⟨(mem_Ioo.1 ht).1.le, (mem_Ioo.1 ht).2.le⟩
        linarith
      have ht2 : 0 ≤ (1 - |t|) ^ 2 * (1 + 2 * |t|) / 48 := by positivity
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · rw [Real.sign_of_neg hlt, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 48), abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (1 - |t|)), abs_of_nonneg (by positivity : 0 ≤ 1 + 2 * |t|),
          abs_of_neg hlt]
        ring
      · simp
      · rw [Real.sign_of_pos hgt, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 48), abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (1 - |t|)), abs_of_nonneg (by positivity : 0 ≤ 1 + 2 * |t|),
          abs_of_pos hgt]
        ring
    rw [hL1, operatorAStar_sgnLInfty_eq, real_inner_self_eq_norm_sq, sq,
      operatorD2_extremalFunctionV0, hC, ← norm_extremalFunctionF0]
  constructor
  · rintro ⟨hV, heq⟩
    set f := operatorD2 V
    have hf_ne : f ≠ 0 := fun h0 ↦
      hV (operatorD2_bijective_onto_orthogonal.2.1 trivial trivial (h0.trans (map_zero _).symm))
    have hf_norm_pos : 0 < ‖f‖ := norm_pos_iff.2 hf_ne
    let gFn : ℝ → ℝ := fun t ↦ Real.sign (Wkp.value 2 V.1 t)
    have hg_mem : MemLp gFn ∞ (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      refine MemLp.of_bound
        ((measurable_real_sign'.comp_aemeasurable
          (Lp.aestronglyMeasurable _).aemeasurable).aestronglyMeasurable)
        1 (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs]
      rcases lt_trichotomy (Wkp.value 2 V.1 t) 0 with h | h | h
      · simp [gFn, Real.sign_of_neg h]
      · simp [gFn, h]
      · simp [gFn, Real.sign_of_pos h]
    let g := hg_mem.toLp gFn
    have hg_norm : ‖g‖ ≤ 1 := by
      refine lp_top_norm_le_of_ae' g zero_le_one ?_
      filter_upwards [hg_mem.coeFn_toLp] with t ht
      rw [ht, Real.norm_eq_abs]
      rcases lt_trichotomy (Wkp.value 2 V.1 t) 0 with h | h | h
      · simp [gFn, Real.sign_of_neg h]
      · simp [gFn, h]
      · simp [gFn, Real.sign_of_pos h]
    have hL1 : ∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 V.1 t| = ⟪operatorAStar g, f⟫_ℝ := by
      rw [inner_operatorAStar_eq]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp, operatorA_comp_operatorD2 V] with t h1 h2
      rw [h1, h2]
      dsimp only [gFn]
      rcases lt_trichotomy (Wkp.value 2 V.1 t) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp [h]
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    have hchain1 : ⟪operatorAStar g, f⟫_ℝ ≤ ‖operatorAStar g‖ * ‖f‖ := real_inner_le_norm _ _
    have hchain2 : ‖operatorAStar g‖ * ‖f‖ ≤ constantCStar * ‖f‖ := by
      have h1 := (operatorAStar.le_opNorm g).trans
        (mul_le_mul_of_nonneg_left hg_norm (norm_nonneg operatorAStar))
      rw [mul_one, opNorm_operatorAStar_eq, ← hC] at h1
      exact mul_le_mul_of_nonneg_right h1 hf_norm_pos.le
    have hcs_eq : ⟪operatorAStar g, f⟫_ℝ = ‖operatorAStar g‖ * ‖f‖ := by linarith
    have hAg_norm : ‖operatorAStar g‖ = 1 / (4 * Real.sqrt 10) := by
      have : ‖operatorAStar g‖ * ‖f‖ = constantCStar * ‖f‖ := by linarith
      rw [hC] at this
      exact mul_right_cancel₀ hf_norm_pos.ne' this
    have hg_cases : g = sgnLInfty ∨ g = -sgnLInfty :=
      (extremal_operatorAStar_iff hg_norm).1 hAg_norm
    have hAg_cases : operatorAStar g = extremalFunctionF0 ∨
        operatorAStar g = -extremalFunctionF0 := by
      rcases hg_cases with hgs | hgs
      · rw [hgs]; exact Or.inl operatorAStar_sgnLInfty_eq
      · rw [hgs, map_neg, operatorAStar_sgnLInfty_eq]; exact Or.inr rfl
    have hcolin : ∃ c : ℝ, c ≠ 0 ∧ f = c • extremalFunctionF0 := by
      have hdiff_zero : ‖‖f‖ • operatorAStar g - ‖operatorAStar g‖ • f‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg f), abs_of_nonneg (norm_nonneg (operatorAStar g)),
          real_inner_smul_left, real_inner_smul_right, hcs_eq]
        ring
      have hdiff : ‖f‖ • operatorAStar g = ‖operatorAStar g‖ • f :=
        sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_zero))
      have hAg_pos : 0 < ‖operatorAStar g‖ := by rw [hAg_norm]; positivity
      rcases hAg_cases with hAg | hAg
      · have hdiff1 : ‖f‖ • extremalFunctionF0 = ‖operatorAStar g‖ • f := by
          calc ‖f‖ • extremalFunctionF0 = ‖f‖ • operatorAStar g := by rw [hAg]
            _ = ‖operatorAStar g‖ • f := hdiff
        refine ⟨‖f‖ / ‖operatorAStar g‖, div_ne_zero hf_norm_pos.ne' hAg_pos.ne', ?_⟩
        rw [div_eq_inv_mul, mul_smul, hdiff1, inv_smul_smul₀ hAg_pos.ne']
      · have hdiff1 : -(‖f‖ • extremalFunctionF0) = ‖operatorAStar g‖ • f := by
          calc -(‖f‖ • extremalFunctionF0) = ‖f‖ • (-extremalFunctionF0) := by rw [smul_neg]
            _ = ‖f‖ • operatorAStar g := by rw [hAg]
            _ = ‖operatorAStar g‖ • f := hdiff
        refine ⟨-(‖f‖ / ‖operatorAStar g‖),
          neg_ne_zero.2 (div_ne_zero hf_norm_pos.ne' hAg_pos.ne'), ?_⟩
        rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, hdiff1, inv_smul_smul₀ hAg_pos.ne']
    obtain ⟨c, hc, hfc⟩ := hcolin
    refine ⟨c, hc, ?_⟩
    apply operatorD2_bijective_onto_orthogonal.2.1 trivial trivial
    rw [map_smul, operatorD2_extremalFunctionV0]
    exact hfc
  · rintro ⟨c, hc, rfl⟩
    refine ⟨smul_ne_zero hc extremalFunctionV0_ne_zero, ?_⟩
    have hae : (Wkp.value 2 (c • extremalFunctionV0).1 : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)]
        fun t ↦ c * Wkp.value 2 extremalFunctionV0.1 t := by
      change (Wkp.value 2 (c • extremalFunctionV0.1) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)] _
      rw [Wkp.value_smul]
      filter_upwards [Lp.coeFn_smul c (Wkp.value 2 extremalFunctionV0.1)] with t ht
      simpa [smul_eq_mul] using ht
    have hL1 : ∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 (c • extremalFunctionV0).1 t| =
        |c| * ∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 extremalFunctionV0.1 t| := by
      have hcongr : ∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 (c • extremalFunctionV0).1 t| =
          ∫ t in Ioo (-1 : ℝ) 1, |c| * |Wkp.value 2 extremalFunctionV0.1 t| := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with t ht
        rw [ht, abs_mul]
      rw [hcongr, MeasureTheory.integral_const_mul]
    rw [hL1, hV0_ext.2, map_smul, norm_smul, Real.norm_eq_abs]
    ring

/-! ### Explicit extremal `U_*` on `[0, 1]` and uniqueness for `\lambda_3(3, 1, 2, 1)` -/

/-- Explicit piecewise quintic extremal function `U_*` on `[0, 1]` (`\eqref{eq:Ustar}`):
`U_*(x) = x^3(16x^2 - 25x + 10)` for `0 ≤ x ≤ 1/2` and `U_*(1 - x)` for `1/2 ≤ x ≤ 1`. -/
@[expose] def extremalFunctionUStarFn (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then
    x ^ 3 * (16 * x ^ 2 - 25 * x + 10)
  else
    (1 - x) ^ 3 * (16 * (1 - x) ^ 2 - 25 * (1 - x) + 10)

theorem extremalFunctionUStarFn_apply (x : ℝ) :
    extremalFunctionUStarFn x =
      if x ≤ 1 / 2 then
        x ^ 3 * (16 * x ^ 2 - 25 * x + 10)
      else
        (1 - x) ^ 3 * (16 * (1 - x) ^ 2 - 25 * (1 - x) + 10) := rfl

theorem extremalFunctionUStarFn_symm (x : ℝ) :
    extremalFunctionUStarFn (1 - x) = extremalFunctionUStarFn x := by
  unfold extremalFunctionUStarFn
  split_ifs with h1 h2 h3
  · have hx : x = 1 / 2 := by linarith
    subst hx
    ring
  · ring
  · ring
  · linarith

private lemma integral_extremalFunctionV0Fn_rescaled {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    -120 * ∫ s in (0 : ℝ)..x, extremalFunctionV0Fn (2 * s - 1) =
      extremalFunctionUStarFn x := by
  have hleft : ∀ y ∈ Icc (0 : ℝ) (1 / 2),
      ∫ s in (0 : ℝ)..y, extremalFunctionV0Fn (2 * s - 1) =
        (-16 * y ^ 5 + 25 * y ^ 4 - 10 * y ^ 3) / 120 := by
    intro y hy
    have hc : ∫ s in (0 : ℝ)..y, extremalFunctionV0Fn (2 * s - 1) =
        ∫ s in (0 : ℝ)..y, ((-16 * s ^ 4 + 20 * s ^ 3 - 6 * s ^ 2) / 24) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (mem_Icc.1 hy).1] at hs
      unfold extremalFunctionV0Fn
      rw [abs_of_nonpos (by linarith [hs.2, (mem_Icc.1 hy).2] : 2 * s - 1 ≤ 0)]
      ring
    rw [hc]
    have hd : ∀ s ∈ uIcc (0 : ℝ) y,
        HasDerivAt (fun r : ℝ ↦ (-16 * r ^ 5 + 25 * r ^ 4 - 10 * r ^ 3) / 120)
          ((-16 * s ^ 4 + 20 * s ^ 3 - 6 * s ^ 2) / 24) s := by
      intro s _
      exact (((((hasDerivAt_pow 5 s).const_mul (-16 : ℝ)).add
        ((hasDerivAt_pow 4 s).const_mul (25 : ℝ))).sub
        ((hasDerivAt_pow 3 s).const_mul (10 : ℝ))).div_const (120 : ℝ)).congr_deriv
        (by norm_num; ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ (-16 * s ^ 4 + 20 * s ^ 3 - 6 * s ^ 2) / 24)
        volume 0 y := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  rcases le_total x (1 / 2) with hx12 | hx12
  · unfold extremalFunctionUStarFn
    simp only [hx12, ↓reduceIte]
    rw [hleft x ⟨(mem_Icc.1 hx).1, hx12⟩]
    ring
  · unfold extremalFunctionUStarFn
    split_ifs with hle
    · have hxeq : x = 1 / 2 := le_antisymm hle hx12
      subst hxeq
      rw [hleft (1 / 2) (right_mem_Icc.2 (by norm_num))]
      norm_num
    · have hint1 : IntervalIntegrable (fun s : ℝ ↦ extremalFunctionV0Fn (2 * s - 1))
          volume 0 (1 / 2) := by
        unfold extremalFunctionV0Fn; apply Continuous.intervalIntegrable; fun_prop
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ extremalFunctionV0Fn (2 * s - 1))
          volume (1 / 2) x := by
        unfold extremalFunctionV0Fn; apply Continuous.intervalIntegrable; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
        hleft (1 / 2) (right_mem_Icc.2 (by norm_num))]
      have hc : ∫ s in (1 / 2 : ℝ)..x, extremalFunctionV0Fn (2 * s - 1) =
          ∫ s in (1 / 2 : ℝ)..x,
            ((8 * s ^ 4 - 22 * s ^ 3 + 21 * s ^ 2 - 8 * s + 1) / 12) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hx12] at hs
        unfold extremalFunctionV0Fn
        rw [abs_of_nonneg (by linarith [hs.1] : 0 ≤ 2 * s - 1)]
        ring
      rw [hc]
      have hd : ∀ s ∈ uIcc (1 / 2 : ℝ) x,
          HasDerivAt
            (fun r : ℝ ↦ (16 * r ^ 5 - 55 * r ^ 4 + 70 * r ^ 3 - 40 * r ^ 2 + 10 * r - 1) / 120)
            ((8 * s ^ 4 - 22 * s ^ 3 + 21 * s ^ 2 - 8 * s + 1) / 12) s := by
        intro s _
        exact (((((hasDerivAt_pow 5 s).const_mul (16 : ℝ)).sub
          ((hasDerivAt_pow 4 s).const_mul (55 : ℝ))).add
          ((hasDerivAt_pow 3 s).const_mul (70 : ℝ))).sub
          ((hasDerivAt_pow 2 s).const_mul (40 : ℝ))).add
          ((hasDerivAt_id s).const_mul (10 : ℝ)) |>.sub_const (1 : ℝ) |>.div_const
          (120 : ℝ) |>.congr_deriv (by norm_num; ring)
      have hint3 : IntervalIntegrable
          (fun s : ℝ ↦ (8 * s ^ 4 - 22 * s ^ 3 + 21 * s ^ 2 - 8 * s + 1) / 12)
          volume (1 / 2) x := by
        apply Continuous.intervalIntegrable; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint3]
      ring

/-- The extremal function `U_* \in \mathring W_2^3(0, 1)` normalized so that
`T U_* = -120 V_0` (`\eqref{eq:U-star}`). -/
def extremalFunctionUStar : zeroBoundarySobolev01 3 2 :=
  Classical.choose (rescaleOpT_bijective.2 ((-120 : ℝ) • extremalFunctionV0))

theorem rescaleOpT_extremalFunctionUStar :
    rescaleOpT extremalFunctionUStar = (-120 : ℝ) • extremalFunctionV0 :=
  Classical.choose_spec (rescaleOpT_bijective.2 ((-120 : ℝ) • extremalFunctionV0))

theorem extremalFunctionUStar_ne_zero : extremalFunctionUStar ≠ 0 := by
  intro h0
  have h1 := rescaleOpT_extremalFunctionUStar
  rw [h0, map_zero] at h1
  exact smul_ne_zero (by norm_num) extremalFunctionV0_ne_zero h1.symm

theorem intervalRepresentativeL_extremalFunctionUStar (x : Icc (0 : ℝ) 1) :
    W1p.intervalRepresentativeL (zero_lt_one (α := ℝ))
      (sobolevDerivW1pL 0 1 2 3 0 (by decide) extremalFunctionUStar.1) x =
      extremalFunctionUStarFn x.1 := by
  have hu0 : W1p.intervalRepresentativeL (zero_lt_one (α := ℝ))
      (sobolevDerivW1pL 0 1 2 3 0 (by decide) extremalFunctionUStar.1)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 :=
    congrArg Prod.fst
      ((W1p.intervalTraceL_apply _ _).symm.trans (extremalFunctionUStar.2 0 (by decide)))
  have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub (zero_lt_one (α := ℝ))
    (sobolevDerivW1pL 0 1 2 3 0 (by decide) extremalFunctionUStar.1)
    ⟨0, left_mem_Icc.2 zero_le_one⟩ x
  have hgrad_eq : W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) extremalFunctionUStar.1) =
      W1p.value (sobolevDerivW1pL 0 1 2 3 1 (by decide) extremalFunctionUStar.1) := by
    have hfo : ∀ v : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1,
        Wkp.firstOrder 0 v = v :=
      fun v ↦ W1p.ext_value ((Wkp.value_firstOrder 0 v).trans (Wkp.value_one v))
    rw [sobolevDerivW1pL_apply, iteratedDerivW1pL_zero, Wkp.firstOrderL_apply,
      value_sobolevDerivW1pL, sobolevDerivL_one_three,
      truncateWkpL_succ_apply 0 1 2 (by decide : 1 ≤ 2),
      truncateWkpL_succ_apply 0 1 2 (le_refl 1), truncateWkpL_refl, ContinuousLinearMap.id_apply,
      hfo]
  have hgrad : (W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) extremalFunctionUStar.1) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun s ↦ -120 * extremalFunctionV0Fn (2 * s - 1) := by
    have hrep := intervalRepresentativeL_rescaleOpT extremalFunctionUStar
    rw [hgrad_eq]
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL (zero_lt_one (α := ℝ))
        (sobolevDerivW1pL 0 1 2 3 1 (by decide) extremalFunctionUStar.1),
      ae_restrict_mem measurableSet_Ioo] with s hs2 hsI
    let t0 : Icc (-1 : ℝ) 1 := ⟨2 * s - 1, mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hsI).1],
      by linarith [(mem_Ioo.1 hsI).2]⟩⟩
    have ht_pt : (⟨(t0.1 + 1) / 2, mem_Icc.2 ⟨by linarith [(mem_Icc.1 t0.2).1],
        by linarith [(mem_Icc.1 t0.2).2]⟩⟩ : Icc (0 : ℝ) 1) =
        ⟨s, Ioo_subset_Icc_self hsI⟩ :=
      Subtype.ext (by dsimp [t0]; ring)
    rw [hs2, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hsI), ← ht_pt, ← hrep t0,
      rescaleOpT_extremalFunctionUStar]
    change W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.firstOrderL 1 ((-120 : ℝ) • extremalFunctionV0.1)) t0 = _
    rw [map_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
      intervalRepresentativeL_extremalFunctionV0]
  have hcongr : ∫ s in (0 : ℝ)..x.1,
      (W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) extremalFunctionUStar.1) :
        ℝ → ℝ) s =
      ∫ s in (0 : ℝ)..x.1, (-120 * extremalFunctionV0Fn (2 * s - 1)) :=
    intervalIntegral_congr_Ioo (left_mem_Icc.2 zero_le_one) x.2 (mem_Icc.1 x.2).1 hgrad
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_extremalFunctionV0Fn_rescaled x.2, hu0, sub_zero] at hftc
  exact hftc.symm

/-- Step 2: the extremal functions for `\lambda_3(3, 1, 2, 1)` are precisely the nonzero scalar
multiples of `U_*`. -/
theorem isExtremalLambda3_3_1_2_1_iff (u : zeroBoundarySobolev01 3 2) :
    IsExtremalLambda3 3 1 2 1 u ↔ ∃ c : ℝ, c ≠ 0 ∧ u = c • extremalFunctionUStar := by
  rw [isExtremalLambda3_3_1_2_1_iff_isExtremalCStar u, isExtremalCStar_iff]
  constructor
  · rintro ⟨c, hc, hTu⟩
    refine ⟨-c / 120, div_ne_zero (neg_ne_zero.2 hc) (by norm_num), rescaleOpT_bijective.1 ?_⟩
    rw [hTu, map_smul, rescaleOpT_extremalFunctionUStar, smul_smul]
    exact congrArg (· • extremalFunctionV0) (by ring)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨-120 * c, mul_ne_zero (by norm_num) hc, ?_⟩
    rw [map_smul, rescaleOpT_extremalFunctionUStar, smul_smul]
    exact congrArg (· • extremalFunctionV0) (by ring)

/-- Step 2: `U_*` is symmetric about `x = 1/2`. -/
theorem isSymmetricMidpoint01_extremalFunctionUStar :
    IsSymmetricMidpoint01 (by decide : 1 ≤ 3) extremalFunctionUStar.1 := by
  intro x
  rw [intervalRepresentativeL_extremalFunctionUStar,
    intervalRepresentativeL_extremalFunctionUStar, extremalFunctionUStarFn_symm]

end Papers.arxiv_2609_34516

end
