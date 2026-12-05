module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Belcheva, N. Zlateva, "Perturbation
   method for non-convex variational problems", arXiv:2606.09053,
   https://arxiv.org/abs/2606.09053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Sequences

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Core Definitions for Perturbation Method on Non-Convex Variational Problems

This module introduces the mathematical objects and functionals used throughout the formalization
of H. Belcheva and N. Zlateva, *Perturbation method for non-convex variational problems*
(`arXiv:2606.09053`).

## Main declarations

- `Papers.arxiv_2606_09053.unitIntervalMeasure`: Lebesgue measure restricted to `(0, 1]`.
- `Papers.arxiv_2606_09053.L2Unit`: Bochner space `L²([0, 1], X)`.
- `Papers.arxiv_2606_09053.volterraPt` and `Papers.arxiv_2606_09053.volterraOp`: The Volterra
  integration operator `φ(v)(t) = ∫₀ᵗ v(s) ds` both pointwise and as a bounded linear operator
  on `L²([0, 1], X)`.
- `Papers.arxiv_2606_09053.SquaredSeminorm`: The closed cone `P` of nonnegative, convex,
  continuous, `2`-homogeneous functions `p : X → ℝ` (squares of continuous seminorms), equipped
  with the uniform metric `ρ̄(p₁, p₂) = sup_{x ∈ B_X} |p₁(x) - p₂(x)|`.
- `Papers.arxiv_2606_09053.LiftedSquaredSeminorm`: The lifted perturbation cone `𝒫` on
  `L²([0, 1], X)` given by `𝔭(v) = ∫₀¹ p(v(t)) dt` with metric `ρ(𝔭₁, 𝔭₂) = ρ̄(p₁, p₂)`.
- `Papers.arxiv_2606_09053.kinetic`, `Papers.arxiv_2606_09053.potential`, and
  `Papers.arxiv_2606_09053.objective`: The kinetic energy `K_p`, potential functional `F`, and
  total action functional `H_p = K_p + F`.
- `Papers.arxiv_2606_09053.tauTopology`: The intermediate topology `τ` on `L²([0, 1], X)`
  induced by `v ↦ (v_w, φ(v))`.
- `Papers.arxiv_2606_09053.metricThickening`, `Papers.arxiv_2606_09053.seqNoncompactness`,
  `Papers.arxiv_2606_09053.deltaArgmin`, and `Papers.arxiv_2606_09053.perturbedNorm`:
  `ε`-thickenings, measure of sequential non-compactness `μ`, `δ`-approximate minimizer sets, and
  the perturbed norm `|x| = √(‖x‖² + p(x))`.

## Source correspondence

- `PetrurbMethod_v2.tex`, Section 1,
  Section 2,
  Section 3, Section 4,
  and Section 6.
-/

public section

namespace Papers.arxiv_2606_09053

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- Lebesgue measure on `ℝ` restricted to `(0, 1]`. -/
@[expose]
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Ioc (0 : ℝ) 1) := rfl

@[simp]
theorem unitIntervalMeasure_univ :
    unitIntervalMeasure univ = 1 := by
  simp [unitIntervalMeasure, Real.volume_Ioc]

scoped instance instIsFiniteMeasureUnitIntervalMeasure :
    IsFiniteMeasure unitIntervalMeasure where
  measure_univ_lt_top := by simp

/-- The Bochner space `L²([0, 1], X)` of square-integrable `X`-valued functions on `[0, 1]`. -/
abbrev L2Unit (X : Type*) [NormedAddCommGroup X] : Type _ :=
  Lp X 2 unitIntervalMeasure

section Volterra

/-- Every `v ∈ L2Unit X` is integrable on `[0, 1]` with respect to Lebesgue measure. -/
theorem integrableOn_Ioc_of_mem_L2Unit {X : Type*} [NormedAddCommGroup X] (v : L2Unit X) :
    IntegrableOn (v : ℝ → X) (Ioc (0 : ℝ) 1) volume := by
  have h2 : MemLp (v : ℝ → X) 2 unitIntervalMeasure := Lp.memLp v
  have h1 : MemLp (v : ℝ → X) 1 unitIntervalMeasure := h2.mono_exponent (by norm_num)
  exact memLp_one_iff_integrable.mp h1

/-- Every `v ∈ L2Unit X` is interval integrable on `0..t` for any `t ∈ [0, 1]`. -/
theorem intervalIntegrable_of_mem_L2Unit {X : Type*} [NormedAddCommGroup X] (v : L2Unit X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IntervalIntegrable (v : ℝ → X) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
  exact (integrableOn_Ioc_of_mem_L2Unit v).mono_set (Ioc_subset_Ioc_right ht1)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise Volterra primitive `φ(v)(t) = ∫₀ᵗ v(s) ds` for `v ∈ L2Unit X`. -/
@[expose]
noncomputable def volterraPt (v : L2Unit X) (t : ℝ) : X :=
  ∫ s in (0 : ℝ)..t, (v : ℝ → X) s

theorem volterraPt_def (v : L2Unit X) (t : ℝ) :
    volterraPt v t = ∫ s in (0 : ℝ)..t, (v : ℝ → X) s := rfl

@[simp]
theorem volterraPt_zero_time (v : L2Unit X) :
    volterraPt v 0 = 0 := by
  simp [volterraPt]

@[simp]
theorem volterraPt_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volterraPt (0 : L2Unit X) t = 0 := by
  unfold volterraPt
  rw [intervalIntegral.integral_of_le ht0]
  have h0 : ((0 : L2Unit X) : ℝ → X) =ᵐ[unitIntervalMeasure] 0 :=
    Lp.coeFn_zero X 2 unitIntervalMeasure
  have hae : ((0 : L2Unit X) : ℝ → X) =ᵐ[volume.restrict (Ioc 0 t)] 0 :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht1) le_rfl) h0
  rw [integral_congr_ae hae]
  simp

theorem volterraPt_add (v w : L2Unit X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volterraPt (v + w) t = volterraPt v t + volterraPt w t := by
  unfold volterraPt
  have hv := intervalIntegrable_of_mem_L2Unit v ht0 ht1
  have hw := intervalIntegrable_of_mem_L2Unit w ht0 ht1
  rw [← intervalIntegral.integral_add hv hw, intervalIntegral.integral_of_le ht0,
    intervalIntegral.integral_of_le ht0]
  have hae := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht1) le_rfl) (Lp.coeFn_add v w)
  exact integral_congr_ae hae

theorem volterraPt_smul (c : ℝ) (v : L2Unit X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volterraPt (c • v) t = c • volterraPt v t := by
  unfold volterraPt
  rw [← intervalIntegral.integral_smul, intervalIntegral.integral_of_le ht0,
    intervalIntegral.integral_of_le ht0]
  have hae := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht1) le_rfl) (Lp.coeFn_smul c v)
  exact integral_congr_ae hae

/-- Hölder increment estimate `‖volterraPt v t - volterraPt v s‖ ≤ |t - s| ^ (1 / 2 : ℝ) * ‖v‖`
for `s, t ∈ [0, 1]`. -/
theorem norm_volterraPt_sub_le (v : L2Unit X) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖volterraPt v t - volterraPt v s‖ ≤ |t - s| ^ ((1 : ℝ) / 2) * ‖v‖ := by
  wlog hst : s ≤ t generalizing s t
  · push Not at hst
    rw [norm_sub_rev, abs_sub_comm]
    exact this ht0 ht1 hs0 hs1 hst.le
  have hint0s := intervalIntegrable_of_mem_L2Unit v hs0 hs1
  have hintst : IntervalIntegrable (v : ℝ → X) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact (integrableOn_Ioc_of_mem_L2Unit v).mono_set (Ioc_subset_Ioc hs0 ht1)
  have hdiff : volterraPt v t - volterraPt v s = ∫ u in s..t, (v : ℝ → X) u := by
    unfold volterraPt
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0s hintst, add_sub_cancel_left]
  rw [hdiff, intervalIntegral.integral_of_le hst, abs_of_nonneg (sub_nonneg.mpr hst)]
  have hv2 : MemLp (v : ℝ → X) 2 unitIntervalMeasure := Lp.memLp v
  have hv2_sub : MemLp (v : ℝ → X) 2 (volume.restrict (Ioc s t)) :=
    hv2.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hs0 ht1) le_rfl)
  have h12 : eLpNorm (v : ℝ → X) 1 (volume.restrict (Ioc s t)) ≤
      eLpNorm (v : ℝ → X) 2 (volume.restrict (Ioc s t)) *
        (volume.restrict (Ioc s t)) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
      hv2_sub.aestronglyMeasurable
  have hnorm_v : ‖v‖ = (eLpNorm (v : ℝ → X) 2 unitIntervalMeasure).toReal :=
    Lp.norm_def v
  have hint_le : ‖∫ u in Ioc s t, (v : ℝ → X) u‖ ≤
      (eLpNorm (v : ℝ → X) 1 (volume.restrict (Ioc s t))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hv2_sub.aestronglyMeasurable]
    exact (norm_integral_le_lintegral_norm (v : ℝ → X)).trans_eq (by simp [ofReal_norm])
  have hmeas_eq : ((volume.restrict (Ioc s t)) univ ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal = (t - s) ^ ((1 : ℝ) / 2) := by
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
    norm_num
  have hv_sub_le : eLpNorm (v : ℝ → X) 2 (volume.restrict (Ioc s t)) ≤
      eLpNorm (v : ℝ → X) 2 unitIntervalMeasure :=
    eLpNorm_mono_measure _ (Measure.restrict_mono (Ioc_subset_Ioc hs0 ht1) le_rfl)
  have hrpow_ne_top : (volume.restrict (Ioc s t)) univ ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    simp [Real.volume_Ioc]
  calc ‖∫ u in Ioc s t, (v : ℝ → X) u‖
      ≤ (eLpNorm (v : ℝ → X) 1 (volume.restrict (Ioc s t))).toReal := hint_le
    _ ≤ (eLpNorm (v : ℝ → X) 2 (volume.restrict (Ioc s t)) *
          (volume.restrict (Ioc s t)) univ ^
            (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hv2_sub.eLpNorm_ne_top hrpow_ne_top) h12
    _ = (eLpNorm (v : ℝ → X) 2 (volume.restrict (Ioc s t))).toReal *
          ((volume.restrict (Ioc s t)) univ ^
            (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
        ENNReal.toReal_mul
    _ ≤ ‖v‖ * (t - s) ^ ((1 : ℝ) / 2) := by
        rw [hmeas_eq, hnorm_v]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.toReal_mono hv2.eLpNorm_ne_top hv_sub_le)
          (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
    _ = (t - s) ^ ((1 : ℝ) / 2) * ‖v‖ := mul_comm _ _

/-- Pointwise norm bound `‖volterraPt v t‖ ≤ ‖v‖` for `t ∈ [0, 1]`. -/
theorem norm_volterraPt_le (v : L2Unit X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖volterraPt v t‖ ≤ ‖v‖ := by
  have h := norm_volterraPt_sub_le v le_rfl zero_le_one ht0 ht1
  simp only [volterraPt_zero_time, sub_zero, abs_of_nonneg ht0] at h
  have hr : t ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one ht0 ht1 (by norm_num)
  calc ‖volterraPt v t‖ ≤ t ^ ((1 : ℝ) / 2) * ‖v‖ := h
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    _ = ‖v‖ := one_mul _

/-- `volterraPt v` is continuous on `[0, 1]`. -/
theorem continuousOn_volterraPt (v : L2Unit X) :
    ContinuousOn (volterraPt v) (Icc 0 1) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hv : ‖v‖ = 0
  · refine ⟨1, zero_lt_one, fun s hs _ => ?_⟩
    rw [dist_eq_norm]
    have hle := norm_volterraPt_sub_le v ht.1 ht.2 hs.1 hs.2
    rw [hv, mul_zero] at hle
    exact hle.trans_lt hε
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    refine ⟨(ε / ‖v‖) ^ 2, sq_pos_of_pos (div_pos hε hv_pos), fun s hs hst => ?_⟩
    rw [dist_eq_norm]
    rw [Real.dist_eq] at hst
    have hle := norm_volterraPt_sub_le v ht.1 ht.2 hs.1 hs.2
    have hr : |s - t| ^ ((1 : ℝ) / 2) < ε / ‖v‖ := by
      have h1 : |s - t| ^ ((1 : ℝ) / 2) < ((ε / ‖v‖) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.rpow_lt_rpow (abs_nonneg _) hst (by norm_num)
      rwa [← Real.rpow_natCast (ε / ‖v‖) 2, ← Real.rpow_mul (div_nonneg hε.le hv_pos.le),
        Nat.cast_ofNat, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at h1
    calc ‖volterraPt v s - volterraPt v t‖
        ≤ |s - t| ^ ((1 : ℝ) / 2) * ‖v‖ := hle
      _ < (ε / ‖v‖) * ‖v‖ := (mul_lt_mul_iff_left₀ hv_pos).mpr hr
      _ = ε := div_mul_cancel₀ ε hv

/-- `volterraPt v` is square-integrable on `(0, 1]`. -/
theorem memLp_volterraPt (v : L2Unit X) :
    MemLp (volterraPt v) 2 unitIntervalMeasure := by
  have haes : AEStronglyMeasurable (volterraPt v) unitIntervalMeasure :=
    ((continuousOn_volterraPt v).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine MemLp.of_bound haes ‖v‖ ?_
  change ∀ᵐ t ∂volume.restrict (Ioc 0 1), ‖volterraPt v t‖ ≤ ‖v‖
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun t ht =>
    norm_volterraPt_le v (mem_Ioc.mp ht).1.le (mem_Ioc.mp ht).2

/-- The bounded linear Volterra operator `φ : L²([0, 1], X) →L[ℝ] L²([0, 1], X)`. -/
noncomputable def volterraOp : L2Unit X →L[ℝ] L2Unit X :=
  LinearMap.mkContinuous
    { toFun := fun v => (memLp_volterraPt v).toLp (volterraPt v)
      map_add' := fun v w => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        change ∀ᵐ t ∂volume.restrict (Ioc 0 1),
          volterraPt (v + w) t = volterraPt v t + volterraPt w t
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun t ht =>
          volterraPt_add v w (mem_Ioc.mp ht).1.le (mem_Ioc.mp ht).2
      map_smul' := fun c v => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        change ∀ᵐ t ∂volume.restrict (Ioc 0 1), volterraPt (c • v) t = c • volterraPt v t
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun t ht =>
          volterraPt_smul c v (mem_Ioc.mp ht).1.le (mem_Ioc.mp ht).2 }
    1
    (fun v => by
      rw [one_mul]
      change ‖(memLp_volterraPt v).toLp (volterraPt v)‖ ≤ ‖v‖
      rw [Lp.norm_toLp]
      have hbound : eLpNorm (volterraPt v) 2 unitIntervalMeasure ≤
          eLpNorm (fun _ : ℝ => ‖v‖) 2 unitIntervalMeasure := by
        refine eLpNorm_mono_ae (memLp_volterraPt v).aestronglyMeasurable ?_
        change ∀ᵐ t ∂volume.restrict (Ioc 0 1), ‖volterraPt v t‖ ≤ ‖(‖v‖ : ℝ)‖
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun t ht => by
          rw [Real.norm_of_nonneg (norm_nonneg v)]
          exact norm_volterraPt_le v (mem_Ioc.mp ht).1.le (mem_Ioc.mp ht).2
      have hμ_ne : unitIntervalMeasure ≠ 0 := by
        intro h
        have := congr_arg (fun m => m univ) h
        simp at this
      calc (eLpNorm (volterraPt v) 2 unitIntervalMeasure).toReal
          ≤ (eLpNorm (fun _ : ℝ => ‖v‖) 2 unitIntervalMeasure).toReal :=
            ENNReal.toReal_mono (memLp_const ‖v‖).eLpNorm_ne_top hbound
        _ = ‖v‖ := by
            rw [eLpNorm_const ‖v‖ (by norm_num) hμ_ne]
            simp)

theorem volterraOp_ae_eq (v : L2Unit X) :
    (volterraOp v : ℝ → X) =ᵐ[unitIntervalMeasure] volterraPt v := by
  unfold volterraOp
  exact MemLp.coeFn_toLp (memLp_volterraPt v)

theorem norm_volterraOp_le_one :
    ‖(volterraOp : L2Unit X →L[ℝ] L2Unit X)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Volterra

section SquaredSeminorm

/-- The closed cone `P` of squares of continuous seminorms on `X`: nonnegative, convex,
continuous, `2`-homogeneous functions `p : X → ℝ`. -/
@[ext]
structure SquaredSeminorm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The underlying real-valued function on `X`. -/
  toFun : X → ℝ
  /-- Nonnegativity `0 ≤ p(x)`. -/
  nonneg' : ∀ x : X, 0 ≤ toFun x
  /-- Convexity on `X`. -/
  convex' : ConvexOn ℝ univ toFun
  /-- Continuity on `X`. -/
  continuous' : Continuous toFun
  /-- Positive/real `2`-homogeneity `p(t • x) = t² p(x)`. -/
  homog' : ∀ (t : ℝ) (x : X), toFun (t • x) = t ^ 2 * toFun x

instance {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    FunLike (SquaredSeminorm X) X ℝ where
  coe p := p.toFun
  coe_injective p₁ p₂ h := by
    cases p₁
    cases p₂
    congr

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

@[simp]
theorem SquaredSeminorm.nonneg (p : SquaredSeminorm X) (x : X) : 0 ≤ p x :=
  p.nonneg' x

theorem SquaredSeminorm.convex (p : SquaredSeminorm X) : ConvexOn ℝ univ (p : X → ℝ) :=
  p.convex'

theorem SquaredSeminorm.continuous (p : SquaredSeminorm X) : Continuous (p : X → ℝ) :=
  p.continuous'

@[simp]
theorem SquaredSeminorm.map_smul (p : SquaredSeminorm X) (t : ℝ) (x : X) :
    p (t • x) = t ^ 2 * p x :=
  p.homog' t x

@[simp]
theorem SquaredSeminorm.map_zero (p : SquaredSeminorm X) : p 0 = 0 := by
  have h := p.map_smul 0 0
  simpa using h

@[simp]
theorem SquaredSeminorm.map_neg (p : SquaredSeminorm X) (x : X) : p (-x) = p x := by
  have h := p.map_smul (-1) x
  simpa using h

instance : Zero (SquaredSeminorm X) where
  zero :=
    { toFun := fun _ => 0
      nonneg' := fun _ => le_rfl
      convex' := convexOn_const 0 convex_univ
      continuous' := continuous_const
      homog' := fun _ _ => by simp }

@[simp]
theorem SquaredSeminorm.zero_apply (x : X) : (0 : SquaredSeminorm X) x = 0 := rfl

instance : Add (SquaredSeminorm X) where
  add p₁ p₂ :=
    { toFun := fun x => p₁ x + p₂ x
      nonneg' := fun x => add_nonneg (p₁.nonneg x) (p₂.nonneg x)
      convex' := ⟨convex_univ, fun x hx y hy a b ha hb hab => by
        have h1 := p₁.convex.2 hx hy ha hb hab
        have h2 := p₂.convex.2 hx hy ha hb hab
        dsimp only at h1 h2 ⊢
        simp only [smul_eq_mul] at h1 h2 ⊢
        linarith⟩
      continuous' := p₁.continuous.add p₂.continuous
      homog' := fun t x => by simp [mul_add] }

@[simp]
theorem SquaredSeminorm.add_apply (p₁ p₂ : SquaredSeminorm X) (x : X) :
    (p₁ + p₂) x = p₁ x + p₂ x := rfl

instance : AddCommMonoid (SquaredSeminorm X) where
  add_assoc a b c := by
    ext x
    exact add_assoc (a x) (b x) (c x)
  zero_add a := by
    ext x
    exact zero_add (a x)
  add_zero a := by
    ext x
    exact add_zero (a x)
  add_comm a b := by
    ext x
    exact add_comm (a x) (b x)
  nsmul := nsmulRec

/-- Construct a `SquaredSeminorm X` as the square `x ↦ (q x)^2` of a continuous seminorm `q`. -/
@[expose]
def SquaredSeminorm.ofSeminorm (q : Seminorm ℝ X) (hq : Continuous q) : SquaredSeminorm X where
  toFun x := (q x) ^ 2
  nonneg' x := sq_nonneg (q x)
  convex' := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hq_tri : q (a • x + b • y) ≤ a * q x + b * q y := by
      calc q (a • x + b • y) ≤ q (a • x) + q (b • y) := map_add_le_add q _ _
        _ = ‖a‖ * q x + ‖b‖ * q y := by simp [map_smul_eq_mul]
        _ = a * q x + b * q y := by
          rw [Real.norm_eq_abs, abs_of_nonneg ha, Real.norm_eq_abs, abs_of_nonneg hb]
    have hsq_mono : (q (a • x + b • y)) ^ 2 ≤ (a * q x + b * q y) ^ 2 :=
      pow_le_pow_left₀ (by simp) hq_tri 2
    have hconv_sq : (a * q x + b * q y) ^ 2 ≤ a * (q x) ^ 2 + b * (q y) ^ 2 := by
      have hid : a * (q x) ^ 2 + b * (q y) ^ 2 - (a * q x + b * q y) ^ 2 =
          a * b * (q x - q y) ^ 2 := by
        calc a * (q x) ^ 2 + b * (q y) ^ 2 - (a * q x + b * q y) ^ 2
            = (a + b) * (a * (q x) ^ 2 + b * (q y) ^ 2) - (a * q x + b * q y) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (q x - q y) ^ 2 := by ring
      have hnonneg : 0 ≤ a * b * (q x - q y) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    simpa [smul_eq_mul] using hsq_mono.trans hconv_sq
  continuous' := hq.pow 2
  homog' t x := by
    simp only [map_smul_eq_mul, mul_pow, Real.norm_eq_abs, sq_abs]

@[simp]
theorem SquaredSeminorm.ofSeminorm_apply (q : Seminorm ℝ X) (hq : Continuous q) (x : X) :
    SquaredSeminorm.ofSeminorm q hq x = (q x) ^ 2 := rfl

/-- Extract the underlying continuous seminorm `q(x) = √(p(x))` from `p : SquaredSeminorm X`. -/
@[expose]
noncomputable def SquaredSeminorm.toSeminorm (p : SquaredSeminorm X) : Seminorm ℝ X where
  toFun x := Real.sqrt (p x)
  map_zero' := by simp
  add_le' x y := by
    by_cases hx : p x = 0
    · by_cases hy : p y = 0
      · have hmid : p ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ 0 := by
          have hc := p.convex.right (mem_univ x) (mem_univ y)
            (show (0 : ℝ) ≤ 1 / 2 by norm_num)
            (show (0 : ℝ) ≤ 1 / 2 by norm_num)
            (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
          simpa [smul_eq_mul, hx, hy] using hc
        have hxy : p (x + y) ≤ 0 := by
          have h2 : x + y = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
            rw [smul_add, smul_smul, smul_smul]
            norm_num
          rw [h2, p.map_smul]
          nlinarith
        have hxy0 : p (x + y) = 0 := le_antisymm hxy (p.nonneg _)
        simp [hx, hy, hxy0]
      · have hy_pos : 0 < Real.sqrt (p y) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (p.nonneg y) (Ne.symm hy))
        have h_est : ∀ ε : ℝ, 0 < ε → Real.sqrt (p (x + y)) ≤ Real.sqrt (p y) + ε := by
          intro ε hε
          have hb : 0 < Real.sqrt (p y) + ε := by linarith
          have h1 : x + y = (Real.sqrt (p y) + ε) • ((ε / (Real.sqrt (p y) + ε)) • (ε⁻¹ • x) +
              (Real.sqrt (p y) / (Real.sqrt (p y) + ε)) • ((Real.sqrt (p y))⁻¹ • y)) := by
            have hε0 : ε ≠ 0 := hε.ne'
            have hy0 : Real.sqrt (p y) ≠ 0 := hy_pos.ne'
            have hb0 : Real.sqrt (p y) + ε ≠ 0 := hb.ne'
            rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
            field_simp [hε0, hy0, hb0]
            simp
          have ha0 : 0 ≤ ε / (Real.sqrt (p y) + ε) := div_nonneg hε.le hb.le
          have hb0' : 0 ≤ Real.sqrt (p y) / (Real.sqrt (p y) + ε) := div_nonneg hy_pos.le hb.le
          have hab : ε / (Real.sqrt (p y) + ε) + Real.sqrt (p y) / (Real.sqrt (p y) + ε) = 1 := by
            rw [← add_div, add_comm]
            exact div_self hb.ne'
          have hc := p.convex.right
            (mem_univ (ε⁻¹ • x)) (mem_univ ((Real.sqrt (p y))⁻¹ • y)) ha0 hb0' hab
          have hterm1 : p (ε⁻¹ • x) = 0 := by simp [hx]
          have hterm2 : p ((Real.sqrt (p y))⁻¹ • y) = 1 := by
            rw [p.map_smul, inv_pow, Real.sq_sqrt (p.nonneg y)]
            exact inv_mul_cancel₀ hy
          have hle1 : p ((ε / (Real.sqrt (p y) + ε)) • (ε⁻¹ • x) +
              (Real.sqrt (p y) / (Real.sqrt (p y) + ε)) • ((Real.sqrt (p y))⁻¹ • y)) ≤ 1 := by
            simp only [smul_eq_mul, hterm1, hterm2, mul_zero, zero_add, mul_one] at hc
            exact hc.trans (div_le_one_of_le₀ (by linarith) hb.le)
          have hp_le : p (x + y) ≤ (Real.sqrt (p y) + ε) ^ 2 := by
            rw [h1, p.map_smul]
            nlinarith [sq_nonneg (Real.sqrt (p y) + ε)]
          exact Real.sqrt_le_iff.mpr ⟨hb.le, hp_le⟩
        have hle : Real.sqrt (p (x + y)) ≤ Real.sqrt (p y) :=
          le_of_forall_pos_le_add fun ε hε => by simpa [add_comm] using h_est ε hε
        simpa [hx] using hle
    · by_cases hy : p y = 0
      · have hx_pos : 0 < Real.sqrt (p x) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (p.nonneg x) (Ne.symm hx))
        have h_est : ∀ ε : ℝ, 0 < ε → Real.sqrt (p (x + y)) ≤ Real.sqrt (p x) + ε := by
          intro ε hε
          have ha : 0 < Real.sqrt (p x) + ε := by linarith
          have h1 : x + y = (Real.sqrt (p x) + ε) • ((Real.sqrt (p x) / (Real.sqrt (p x) + ε)) •
              ((Real.sqrt (p x))⁻¹ • x) + (ε / (Real.sqrt (p x) + ε)) • (ε⁻¹ • y)) := by
            have hε0 : ε ≠ 0 := hε.ne'
            have hx0 : Real.sqrt (p x) ≠ 0 := hx_pos.ne'
            have ha0 : Real.sqrt (p x) + ε ≠ 0 := ha.ne'
            rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
            field_simp [hε0, hx0, ha0]
            simp
          have ha0' : 0 ≤ Real.sqrt (p x) / (Real.sqrt (p x) + ε) := div_nonneg hx_pos.le ha.le
          have hb0' : 0 ≤ ε / (Real.sqrt (p x) + ε) := div_nonneg hε.le ha.le
          have hab : Real.sqrt (p x) / (Real.sqrt (p x) + ε) + ε / (Real.sqrt (p x) + ε) = 1 := by
            rw [← add_div]
            exact div_self ha.ne'
          have hc := p.convex.right
            (mem_univ ((Real.sqrt (p x))⁻¹ • x)) (mem_univ (ε⁻¹ • y)) ha0' hb0' hab
          have hterm1 : p ((Real.sqrt (p x))⁻¹ • x) = 1 := by
            rw [p.map_smul, inv_pow, Real.sq_sqrt (p.nonneg x)]
            exact inv_mul_cancel₀ hx
          have hterm2 : p (ε⁻¹ • y) = 0 := by simp [hy]
          have hle1 : p ((Real.sqrt (p x) / (Real.sqrt (p x) + ε)) • ((Real.sqrt (p x))⁻¹ • x) +
              (ε / (Real.sqrt (p x) + ε)) • (ε⁻¹ • y)) ≤ 1 := by
            simp only [smul_eq_mul, hterm1, hterm2, mul_one, mul_zero, add_zero] at hc
            exact hc.trans (div_le_one_of_le₀ (by linarith) ha.le)
          have hp_le : p (x + y) ≤ (Real.sqrt (p x) + ε) ^ 2 := by
            rw [h1, p.map_smul]
            nlinarith [sq_nonneg (Real.sqrt (p x) + ε)]
          exact Real.sqrt_le_iff.mpr ⟨ha.le, hp_le⟩
        have hle : Real.sqrt (p (x + y)) ≤ Real.sqrt (p x) :=
          le_of_forall_pos_le_add fun ε hε => h_est ε hε
        simpa [hy] using hle
      · set a := Real.sqrt (p x)
        set b := Real.sqrt (p y)
        have ha : 0 < a := Real.sqrt_pos.mpr (lt_of_le_of_ne (p.nonneg x) (Ne.symm hx))
        have hb : 0 < b := Real.sqrt_pos.mpr (lt_of_le_of_ne (p.nonneg y) (Ne.symm hy))
        have hab_pos : 0 < a + b := add_pos ha hb
        have h1 : x + y = (a + b) • ((a / (a + b)) • (a⁻¹ • x) + (b / (a + b)) • (b⁻¹ • y)) := by
          rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          field_simp [ha.ne', hb.ne', hab_pos.ne']
          simp
        have hc := p.convex.2 (mem_univ (a⁻¹ • x)) (mem_univ (b⁻¹ • y))
          (div_nonneg ha.le hab_pos.le) (div_nonneg hb.le hab_pos.le)
          (by rw [← add_div]; exact div_self hab_pos.ne')
        have hterm1 : p (a⁻¹ • x) = 1 := by
          rw [p.map_smul, inv_pow, Real.sq_sqrt (p.nonneg x)]
          exact inv_mul_cancel₀ hx
        have hterm2 : p (b⁻¹ • y) = 1 := by
          rw [p.map_smul, inv_pow, Real.sq_sqrt (p.nonneg y)]
          exact inv_mul_cancel₀ hy
        have hle1 : p ((a / (a + b)) • (a⁻¹ • x) + (b / (a + b)) • (b⁻¹ • y)) ≤ 1 := by
          simp only [smul_eq_mul, hterm1, hterm2, mul_one] at hc
          rwa [← add_div, div_self hab_pos.ne'] at hc
        have hp_le : p (x + y) ≤ (a + b) ^ 2 := by
          rw [h1, p.map_smul]
          nlinarith [sq_nonneg (a + b)]
        exact Real.sqrt_le_iff.mpr ⟨hab_pos.le, hp_le⟩
  neg' x := by simp
  smul' c x := by
    simp only [p.map_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

@[simp]
theorem SquaredSeminorm.toSeminorm_apply (p : SquaredSeminorm X) (x : X) :
    p.toSeminorm x = Real.sqrt (p x) := rfl

theorem SquaredSeminorm.sq_toSeminorm (p : SquaredSeminorm X) (x : X) :
    (p.toSeminorm x) ^ 2 = p x :=
  Real.sq_sqrt (p.nonneg x)

theorem SquaredSeminorm.continuous_toSeminorm (p : SquaredSeminorm X) :
    Continuous p.toSeminorm :=
  p.continuous.sqrt

/-- Every `p : SquaredSeminorm X` is bounded on the closed unit ball `Metric.closedBall 0 1`. -/
theorem SquaredSeminorm.bddAbove_image_closedBall (p : SquaredSeminorm X) :
    BddAbove ((p : X → ℝ) '' Metric.closedBall (0 : X) 1) := by
  have hcont0 : ContinuousAt p.toSeminorm 0 := p.continuous_toSeminorm.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 1 zero_lt_one
  have hbound_ball : ∀ x ∈ Metric.closedBall (0 : X) 1, p.toSeminorm x ≤ 2 / δ := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    set c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ_pos
    have hcx : dist (c • x) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      calc c * ‖x‖ ≤ c * 1 := mul_le_mul_of_nonneg_left hx hc_pos.le
        _ = δ / 2 := mul_one _
        _ < δ := half_lt_self hδ_pos
    have hq_cx : p.toSeminorm (c • x) < 1 := by
      have hd := hδ hcx
      simp only [SquaredSeminorm.toSeminorm_apply, SquaredSeminorm.map_zero, Real.sqrt_zero,
        Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hd
      exact hd
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc_pos] at hq_cx
    calc p.toSeminorm x = (c * p.toSeminorm x) / c := by field_simp [hc_pos.ne']
      _ ≤ 1 / c := div_le_div_of_nonneg_right hq_cx.le hc_pos.le
      _ = 2 / δ := by simp [c]
  refine ⟨(2 / δ) ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc p x = (p.toSeminorm x) ^ 2 := (p.sq_toSeminorm x).symm
    _ ≤ (2 / δ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hbound_ball x hx) 2

/-- Uniform distance `ρ̄(p₁, p₂) = sup_{x ∈ B_X} |p₁(x) - p₂(x)|` on `SquaredSeminorm X`. -/
@[expose]
noncomputable def squaredSeminormDist (p₁ p₂ : SquaredSeminorm X) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Metric.closedBall (0 : X) 1, r = |p₁ x - p₂ x|}

theorem squaredSeminormDist_bddAbove (p₁ p₂ : SquaredSeminorm X) :
    BddAbove {r : ℝ | ∃ x ∈ Metric.closedBall (0 : X) 1, r = |p₁ x - p₂ x|} := by
  obtain ⟨M₁, hM₁⟩ := p₁.bddAbove_image_closedBall
  obtain ⟨M₂, hM₂⟩ := p₂.bddAbove_image_closedBall
  refine ⟨max M₁ 0 + max M₂ 0, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  have h1 : p₁ x ≤ max M₁ 0 := (hM₁ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have h2 : p₂ x ≤ max M₂ 0 := (hM₂ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  calc |p₁ x - p₂ x| ≤ |p₁ x| + |p₂ x| := abs_sub _ _
    _ = p₁ x + p₂ x := by rw [abs_of_nonneg (p₁.nonneg x), abs_of_nonneg (p₂.nonneg x)]
    _ ≤ max M₁ 0 + max M₂ 0 := add_le_add h1 h2

theorem squaredSeminormDist_nonempty (p₁ p₂ : SquaredSeminorm X) :
    {r : ℝ | ∃ x ∈ Metric.closedBall (0 : X) 1, r = |p₁ x - p₂ x|}.Nonempty :=
  ⟨|p₁ 0 - p₂ 0|, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩

theorem abs_sub_le_squaredSeminormDist (p₁ p₂ : SquaredSeminorm X) {x : X}
    (hx : x ∈ Metric.closedBall (0 : X) 1) :
    |p₁ x - p₂ x| ≤ squaredSeminormDist p₁ p₂ :=
  le_csSup (squaredSeminormDist_bddAbove p₁ p₂) ⟨x, hx, rfl⟩

/-- `MetricSpace` structure on `SquaredSeminorm X` with `dist = squaredSeminormDist`. -/
noncomputable instance : MetricSpace (SquaredSeminorm X) where
  dist := squaredSeminormDist
  dist_self p := by
    apply le_antisymm
    · refine csSup_le (squaredSeminormDist_nonempty p p) ?_
      rintro r ⟨x, _, rfl⟩
      simp
    · simpa using abs_sub_le_squaredSeminormDist p p (Metric.mem_closedBall_self zero_le_one)
  dist_comm p₁ p₂ := by
    simp only [squaredSeminormDist, abs_sub_comm]
  dist_triangle p₁ p₂ p₃ := by
    refine csSup_le (squaredSeminormDist_nonempty p₁ p₃) ?_
    rintro r ⟨x, hx, rfl⟩
    calc |p₁ x - p₃ x| ≤ |p₁ x - p₂ x| + |p₂ x - p₃ x| := abs_sub_le _ _ _
      _ ≤ squaredSeminormDist p₁ p₂ + squaredSeminormDist p₂ p₃ :=
        add_le_add (abs_sub_le_squaredSeminormDist p₁ p₂ hx)
          (abs_sub_le_squaredSeminormDist p₂ p₃ hx)
  eq_of_dist_eq_zero {p₁ p₂} h := by
    ext x
    change p₁ x = p₂ x
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hu : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
      have habs : |p₁ (‖x‖⁻¹ • x) - p₂ (‖x‖⁻¹ • x)| ≤ 0 := by
        rw [← h]
        exact abs_sub_le_squaredSeminormDist p₁ p₂ hu
      have heq_u : p₁ (‖x‖⁻¹ • x) = p₂ (‖x‖⁻¹ • x) :=
        sub_eq_zero.mp (abs_nonpos_iff.mp habs)
      have hx_eq : x = ‖x‖ • (‖x‖⁻¹ • x) := by
        rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
      rw [hx_eq, p₁.map_smul, p₂.map_smul, heq_u]

theorem SquaredSeminorm.dist_def (p₁ p₂ : SquaredSeminorm X) :
    dist p₁ p₂ = sSup {r : ℝ | ∃ x ∈ Metric.closedBall (0 : X) 1, r = |p₁ x - p₂ x|} := rfl

theorem SquaredSeminorm.abs_sub_le_dist (p₁ p₂ : SquaredSeminorm X) {x : X}
    (hx : x ∈ Metric.closedBall (0 : X) 1) :
    |p₁ x - p₂ x| ≤ dist p₁ p₂ :=
  abs_sub_le_squaredSeminormDist p₁ p₂ hx

theorem SquaredSeminorm.apply_le_dist_zero_mul_norm_sq (p : SquaredSeminorm X) (x : X) :
    p x ≤ dist p 0 * ‖x‖ ^ 2 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
    have hpu : p (‖x‖⁻¹ • x) ≤ dist p 0 := by
      have h1 := p.abs_sub_le_dist 0 hu
      simpa [abs_of_nonneg (p.nonneg _)] using h1
    have hx_eq : x = ‖x‖ • (‖x‖⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
    calc p x = p (‖x‖ • (‖x‖⁻¹ • x)) := by rw [← hx_eq]
      _ = ‖x‖ ^ 2 * p (‖x‖⁻¹ • x) := p.map_smul ‖x‖ _
      _ ≤ ‖x‖ ^ 2 * dist p 0 := mul_le_mul_of_nonneg_left hpu (sq_nonneg _)
      _ = dist p 0 * ‖x‖ ^ 2 := mul_comm _ _

theorem SquaredSeminorm.dist_add_left (p h₁ h₂ : SquaredSeminorm X) :
    dist (p + h₁) (p + h₂) = dist h₁ h₂ := by
  simp only [SquaredSeminorm.dist_def, SquaredSeminorm.add_apply, add_sub_add_left_eq_sub]

end SquaredSeminorm

section LiftedSquaredSeminorm

/-- The lifted perturbation cone `𝒫` of integral functionals `𝔭(v) = ∫₀¹ p(v(t)) dt` on
`L2Unit X`, equipped with the lifted metric `ρ(𝔭₁, 𝔭₂) = ρ̄(p₁, p₂)`. -/
@[ext]
structure LiftedSquaredSeminorm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The underlying squared continuous seminorm `p ∈ P`. -/
  base : SquaredSeminorm X

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable instance : FunLike (LiftedSquaredSeminorm X) (L2Unit X) ℝ where
  coe p v := ∫ t in (0 : ℝ)..1, p.base (v t)
  coe_injective p₁ p₂ h := by
    ext x
    let c : L2Unit X := (memLp_const x).toLp (fun _ => x)
    have hc : (c : ℝ → X) =ᵐ[unitIntervalMeasure] fun _ => x := MemLp.coeFn_toLp _
    have heq := congr_fun h c
    dsimp only at heq
    have h1 : (∫ t in (0 : ℝ)..1, p₁.base (c t)) = p₁.base x := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hae : (fun t => p₁.base (c t)) =ᵐ[unitIntervalMeasure] fun _ => p₁.base x :=
        hc.mono fun t ht => by simp [ht]
      change ∫ t, p₁.base (c t) ∂unitIntervalMeasure = p₁.base x
      rw [integral_congr_ae hae, integral_const]
      simp [Measure.real]
    have h2 : (∫ t in (0 : ℝ)..1, p₂.base (c t)) = p₂.base x := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hae : (fun t => p₂.base (c t)) =ᵐ[unitIntervalMeasure] fun _ => p₂.base x :=
        hc.mono fun t ht => by simp [ht]
      change ∫ t, p₂.base (c t) ∂unitIntervalMeasure = p₂.base x
      rw [integral_congr_ae hae, integral_const]
      simp [Measure.real]
    rw [h1, h2] at heq
    exact heq

theorem LiftedSquaredSeminorm.apply_def (p : LiftedSquaredSeminorm X) (v : L2Unit X) :
    p v = ∫ t in (0 : ℝ)..1, p.base (v t) := rfl

instance : Zero (LiftedSquaredSeminorm X) where
  zero := ⟨0⟩

instance : Add (LiftedSquaredSeminorm X) where
  add p₁ p₂ := ⟨p₁.base + p₂.base⟩

@[simp]
theorem LiftedSquaredSeminorm.zero_base : (0 : LiftedSquaredSeminorm X).base = 0 := rfl

@[simp]
theorem LiftedSquaredSeminorm.add_base (p₁ p₂ : LiftedSquaredSeminorm X) :
    (p₁ + p₂).base = p₁.base + p₂.base := rfl

instance : AddCommMonoid (LiftedSquaredSeminorm X) where
  add_assoc a b c := by
    ext1
    exact add_assoc a.base b.base c.base
  zero_add a := by
    ext1
    exact zero_add a.base
  add_zero a := by
    ext1
    exact add_zero a.base
  add_comm a b := by
    ext1
    exact add_comm a.base b.base
  nsmul := nsmulRec

noncomputable instance : MetricSpace (LiftedSquaredSeminorm X) where
  dist p₁ p₂ := dist p₁.base p₂.base
  dist_self p := dist_self p.base
  dist_comm p₁ p₂ := dist_comm p₁.base p₂.base
  dist_triangle p₁ p₂ p₃ := dist_triangle p₁.base p₂.base p₃.base
  eq_of_dist_eq_zero h := by
    ext1
    exact eq_of_dist_eq_zero h

theorem LiftedSquaredSeminorm.dist_def (p₁ p₂ : LiftedSquaredSeminorm X) :
    dist p₁ p₂ = dist p₁.base p₂.base := rfl

theorem LiftedSquaredSeminorm.dist_add_left (p h₁ h₂ : LiftedSquaredSeminorm X) :
    dist (p + h₁) (p + h₂) = dist h₁ h₂ :=
  SquaredSeminorm.dist_add_left p.base h₁.base h₂.base

/-- Integrability of `t ↦ p(v(t))` on `(0, 1]` for `p : SquaredSeminorm X` and `v : L2Unit X`. -/
theorem integrableOn_squaredSeminorm_comp (p : SquaredSeminorm X) (v : L2Unit X) :
    IntegrableOn (fun t => p (v t)) (Ioc (0 : ℝ) 1) volume := by
  have hv2 : MemLp (v : ℝ → X) 2 unitIntervalMeasure := Lp.memLp v
  have hnorm_sq : Integrable (fun t => ‖(v : ℝ → X) t‖ ^ 2) unitIntervalMeasure :=
    hv2.integrable_norm_pow (by norm_num)
  have haes : AEStronglyMeasurable (fun t => p (v t)) unitIntervalMeasure :=
    p.continuous.comp_aestronglyMeasurable hv2.aestronglyMeasurable
  refine (hnorm_sq.const_mul (dist p 0)).mono haes ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (p.nonneg _),
    Real.norm_of_nonneg (mul_nonneg dist_nonneg (sq_nonneg _))]
  exact p.apply_le_dist_zero_mul_norm_sq _

theorem intervalIntegrable_squaredSeminorm_comp (p : SquaredSeminorm X) (v : L2Unit X) :
    IntervalIntegrable (fun t => p (v t)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact integrableOn_squaredSeminorm_comp p v

theorem LiftedSquaredSeminorm.nonneg (p : LiftedSquaredSeminorm X) (v : L2Unit X) :
    0 ≤ p v := by
  rw [LiftedSquaredSeminorm.apply_def, intervalIntegral.integral_of_le zero_le_one]
  exact integral_nonneg fun t => p.base.nonneg _

@[simp]
theorem LiftedSquaredSeminorm.map_zero (p : LiftedSquaredSeminorm X) :
    p 0 = 0 := by
  rw [LiftedSquaredSeminorm.apply_def, intervalIntegral.integral_of_le zero_le_one]
  have hae : (fun t => p.base (((0 : L2Unit X) : ℝ → X) t)) =ᵐ[unitIntervalMeasure] fun _ => 0 := by
    filter_upwards [Lp.coeFn_zero X 2 unitIntervalMeasure] with t ht
    rw [ht, Pi.zero_apply, SquaredSeminorm.map_zero]
  change ∫ t, p.base (((0 : L2Unit X) : ℝ → X) t) ∂unitIntervalMeasure = 0
  rw [integral_congr_ae hae, integral_zero]

@[simp]
theorem LiftedSquaredSeminorm.zero_apply (v : L2Unit X) :
    (0 : LiftedSquaredSeminorm X) v = 0 := by
  simp [LiftedSquaredSeminorm.apply_def]

theorem LiftedSquaredSeminorm.add_apply (p₁ p₂ : LiftedSquaredSeminorm X) (v : L2Unit X) :
    (p₁ + p₂) v = p₁ v + p₂ v := by
  simp only [LiftedSquaredSeminorm.apply_def, LiftedSquaredSeminorm.add_base,
    SquaredSeminorm.add_apply]
  exact intervalIntegral.integral_add
    (intervalIntegrable_squaredSeminorm_comp p₁.base v)
    (intervalIntegrable_squaredSeminorm_comp p₂.base v)

end LiftedSquaredSeminorm

section Functionals

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The perturbed kinetic energy `K_p(v) = ∫₀¹ ‖v(t)‖² dt + ∫₀¹ p(v(t)) dt`. -/
@[expose]
noncomputable def kinetic (p : SquaredSeminorm X) (v : L2Unit X) : ℝ :=
  (∫ t in (0 : ℝ)..1, ‖(v : ℝ → X) t‖ ^ 2) + (∫ t in (0 : ℝ)..1, p (v t))

theorem kinetic_def (p : SquaredSeminorm X) (v : L2Unit X) :
    kinetic p v = (∫ t in (0 : ℝ)..1, ‖(v : ℝ → X) t‖ ^ 2) + (∫ t in (0 : ℝ)..1, p (v t)) := rfl

theorem kinetic_eq_norm_sq_add_lifted (p : SquaredSeminorm X) (v : L2Unit X) :
    kinetic p v = ‖v‖ ^ 2 + (⟨p⟩ : LiftedSquaredSeminorm X) v := by
  rw [kinetic_def, LiftedSquaredSeminorm.apply_def]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, Lp.norm_def]
  have hv2 : MemLp (v : ℝ → X) 2 unitIntervalMeasure := Lp.memLp v
  have hint : Integrable (fun t => ‖(v : ℝ → X) t‖ ^ 2) unitIntervalMeasure :=
    hv2.integrable_norm_pow (by norm_num)
  change ∫ t, ‖(v : ℝ → X) t‖ ^ 2 ∂unitIntervalMeasure =
    (eLpNorm (v : ℝ → X) 2 unitIntervalMeasure).toReal ^ 2
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun t => sq_nonneg _) hint.aestronglyMeasurable]
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
  · simp only [eLpNorm', ENNReal.toReal_ofNat, one_div]
    have h1 : (∫⁻ t, ENNReal.ofReal (‖(v : ℝ → X) t‖ ^ 2) ∂unitIntervalMeasure) =
        ∫⁻ t, ‖(v : ℝ → X) t‖ₑ ^ (2 : ℝ) ∂unitIntervalMeasure := by
      refine lintegral_congr fun t => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      norm_num
    rw [h1, ← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  · exact hv2.aestronglyMeasurable

@[simp]
theorem kinetic_zero_arg (p : SquaredSeminorm X) :
    kinetic p 0 = 0 := by
  rw [kinetic_eq_norm_sq_add_lifted, norm_zero, sq, zero_mul, LiftedSquaredSeminorm.map_zero,
    add_zero]

theorem kinetic_nonneg (p : SquaredSeminorm X) (v : L2Unit X) :
    0 ≤ kinetic p v := by
  rw [kinetic_eq_norm_sq_add_lifted]
  exact add_nonneg (sq_nonneg _) (LiftedSquaredSeminorm.nonneg ⟨p⟩ v)

/-- The potential integral functional `F(v) = ∫₀¹ f(φ(v)(t)) dt` in `EReal`, defined by shifting
by a lower bound `c : ℝ` of `f` so that the integrand is nonnegative. -/
noncomputable def potential (f : X → EReal) (v : L2Unit X) : EReal := by
  classical
  exact if h : ∃ c : ℝ, ∀ x : X, (c : EReal) ≤ f x then
    let c := Classical.choose h
    (c : EReal) +
      (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c : EReal)).toENNReal).toEReal
  else ⊤

/-- Explicit evaluation of `potential f v` using any lower bound `c : ℝ` of `f`. -/
theorem potential_eq_of_lowerBound {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    (v : L2Unit X) :
    potential f v =
      (c : EReal) +
        (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c : EReal)).toENNReal).toEReal := by
  classical
  have hex : ∃ c : ℝ, ∀ x : X, (c : EReal) ≤ f x := ⟨c, hc⟩
  set c₀ : ℝ := Classical.choose hex
  have hc₀ : ∀ x : X, (c₀ : EReal) ≤ f x := Classical.choose_spec hex
  have hdef : potential f v =
      (c₀ : EReal) +
        (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c₀ : EReal)).toENNReal).toEReal := by
    unfold potential
    simp only [hex, ↓reduceDIte, c₀]
  rw [hdef]
  have hshift : ∀ t : ℝ,
      (f (volterraPt v t) - (c₀ : EReal)).toENNReal + ENNReal.ofReal (c₀ - c) =
        (f (volterraPt v t) - (c : EReal)).toENNReal + ENNReal.ofReal (c - c₀) := by
    intro t
    cases hft : f (volterraPt v t) with
    | bot =>
      exfalso
      have := hc (volterraPt v t)
      rw [hft] at this
      exact not_le_of_gt (EReal.bot_lt_coe c) this
    | top => simp
    | coe y =>
      have hyc : c ≤ y := EReal.coe_le_coe_iff.mp (hft ▸ hc _)
      have hyc₀ : c₀ ≤ y := EReal.coe_le_coe_iff.mp (hft ▸ hc₀ _)
      have h1 : ((y : EReal) - (c₀ : EReal)).toENNReal = ENNReal.ofReal (y - c₀) := by
        rw [← EReal.coe_sub y c₀, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hyc₀)]
        exact EReal.toENNReal_coe (x := NNReal.mk (y - c₀) (sub_nonneg.mpr hyc₀))
      have h2 : ((y : EReal) - (c : EReal)).toENNReal = ENNReal.ofReal (y - c) := by
        rw [← EReal.coe_sub y c, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hyc)]
        exact EReal.toENNReal_coe (x := NNReal.mk (y - c) (sub_nonneg.mpr hyc))
      rw [h1, h2]
      by_cases hcc₀ : c ≤ c₀
      · have hle0 : c - c₀ ≤ 0 := sub_nonpos.mpr hcc₀
        rw [ENNReal.ofReal_of_nonpos hle0, add_zero,
          ← ENNReal.ofReal_add (sub_nonneg.mpr hyc₀) (sub_nonneg.mpr hcc₀)]
        ring_nf
      · push Not at hcc₀
        have hle0 : c₀ - c ≤ 0 := sub_nonpos.mpr hcc₀.le
        rw [ENNReal.ofReal_of_nonpos hle0, add_zero,
          ← ENNReal.ofReal_add (sub_nonneg.mpr hyc) (sub_nonneg.mpr hcc₀.le)]
        ring_nf
  have hlint :
      (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c₀ : EReal)).toENNReal) +
        ENNReal.ofReal (c₀ - c) =
      (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c : EReal)).toENNReal) +
        ENNReal.ofReal (c - c₀) := by
    have hconst1 : (∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (c₀ - c)) = ENNReal.ofReal (c₀ - c) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    have hconst2 : (∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (c - c₀)) = ENNReal.ofReal (c - c₀) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    calc (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c₀ : EReal)).toENNReal) +
          ENNReal.ofReal (c₀ - c)
        = (∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (c₀ - c)) +
            (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c₀ : EReal)).toENNReal) := by
          rw [hconst1, add_comm]
      _ = ∫⁻ t in Ioc (0 : ℝ) 1,
            (ENNReal.ofReal (c₀ - c) + (f (volterraPt v t) - (c₀ : EReal)).toENNReal) :=
          (lintegral_add_left measurable_const _).symm
      _ = ∫⁻ t in Ioc (0 : ℝ) 1,
            (ENNReal.ofReal (c - c₀) + (f (volterraPt v t) - (c : EReal)).toENNReal) :=
          lintegral_congr fun t => by simpa [add_comm] using hshift t
      _ = (∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (c - c₀)) +
            (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c : EReal)).toENNReal) :=
          lintegral_add_left measurable_const _
      _ = (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c : EReal)).toENNReal) +
            ENNReal.ofReal (c - c₀) := by
          rw [hconst2, add_comm]
  generalize (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c₀ : EReal)).toENNReal) = I₀ at hlint ⊢
  generalize (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c : EReal)).toENNReal) = I₁ at hlint ⊢
  cases I₀ using ENNReal.recTopCoe with
  | top =>
    cases I₁ using ENNReal.recTopCoe with
    | top => simp
    | coe r₁ =>
      exfalso
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩ hlint.symm
  | coe r₀ =>
    cases I₁ using ENNReal.recTopCoe with
    | top =>
      exfalso
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩ hlint
    | coe r₁ =>
      have hreal : (r₀ : ℝ) + (ENNReal.ofReal (c₀ - c)).toReal =
          (r₁ : ℝ) + (ENNReal.ofReal (c - c₀)).toReal := by
        have := congr_arg ENNReal.toReal hlint
        simpa [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top] using this
      have he0 : ((r₀ : ℝ≥0∞)).toEReal = ((r₀ : ℝ) : EReal) := rfl
      have he1 : ((r₁ : ℝ≥0∞)).toEReal = ((r₁ : ℝ) : EReal) := rfl
      rw [he0, he1, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      by_cases hcc₀ : c ≤ c₀
      · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hcc₀),
          ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hcc₀), ENNReal.toReal_zero] at hreal
        linarith
      · push Not at hcc₀
        rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hcc₀.le), ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hcc₀.le)] at hreal
        linarith

theorem potential_eq_of_nonneg {f : X → EReal} (hf : ∀ x : X, 0 ≤ f x) (v : L2Unit X) :
    potential f v = (∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t)).toENNReal).toEReal := by
  have h := potential_eq_of_lowerBound (c := 0) (fun x => by simpa using hf x) v
  simpa using h

theorem potential_zero_arg {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x) :
    potential f 0 = f 0 := by
  rw [potential_eq_of_lowerBound hc]
  have hae : (fun t => (f (volterraPt (0 : L2Unit X) t) - (c : EReal)).toENNReal) =ᵐ[
      unitIntervalMeasure]
      fun _ => (f 0 - (c : EReal)).toENNReal := by
    change ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      (f (volterraPt (0 : L2Unit X) t) - (c : EReal)).toENNReal = (f 0 - (c : EReal)).toENNReal
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht => by
      rw [volterraPt_zero (mem_Ioc.mp ht).1.le (mem_Ioc.mp ht).2]
  change (c : EReal) +
    (∫⁻ t, (f (volterraPt (0 : L2Unit X) t) - (c : EReal)).toENNReal ∂unitIntervalMeasure).toEReal =
    f 0
  rw [lintegral_congr_ae hae, lintegral_const, unitIntervalMeasure_univ, mul_one]
  cases hf0 : f 0 with
  | bot =>
    exfalso
    have := hc 0
    rw [hf0] at this
    exact not_le_of_gt (EReal.bot_lt_coe c) this
  | top => simp
  | coe y =>
    have hyc : c ≤ y := EReal.coe_le_coe_iff.mp (hf0 ▸ hc 0)
    have hdiff : ((y : EReal) - (c : EReal)).toENNReal = ENNReal.ofReal (y - c) := by
      rw [← EReal.coe_sub y c, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hyc)]
      exact EReal.toENNReal_coe (x := NNReal.mk (y - c) (sub_nonneg.mpr hyc))
    have he : (ENNReal.ofReal (y - c)).toEReal = ((y - c : ℝ) : EReal) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hyc)]
      rfl
    rw [hdiff, he, ← EReal.coe_add, add_sub_cancel]

theorem coe_le_potential {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    (v : L2Unit X) :
    (c : EReal) ≤ potential f v := by
  rw [potential_eq_of_lowerBound hc]
  set I := ∫⁻ t in Ioc (0 : ℝ) 1, (f (volterraPt v t) - (c : EReal)).toENNReal
  cases I using ENNReal.recTopCoe with
  | top => simp
  | coe r =>
    have he : ((r : ℝ≥0∞)).toEReal = ((r : ℝ) : EReal) := rfl
    rw [he, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_right r.coe_nonneg

/-- The total variational objective `H_p(v) = K_p(v) + F(v)`. -/
@[expose]
noncomputable def objective (f : X → EReal) (p : SquaredSeminorm X) (v : L2Unit X) : EReal :=
  (kinetic p v : EReal) + potential f v

theorem objective_def (f : X → EReal) (p : SquaredSeminorm X) (v : L2Unit X) :
    objective f p v = (kinetic p v : EReal) + potential f v := rfl

theorem objective_zero_arg {f : X → EReal} {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    (p : SquaredSeminorm X) :
    objective f p 0 = f 0 := by
  rw [objective_def, kinetic_zero_arg, potential_zero_arg hc]
  simp

theorem objective_add_squaredSeminorm (f : X → EReal) (p h : SquaredSeminorm X) (v : L2Unit X) :
    objective f (p + h) v = objective f p v + ((⟨h⟩ : LiftedSquaredSeminorm X) v : EReal) := by
  simp only [objective_def, kinetic_eq_norm_sq_add_lifted]
  have h1 : (⟨p + h⟩ : LiftedSquaredSeminorm X) v =
      (⟨p⟩ : LiftedSquaredSeminorm X) v + (⟨h⟩ : LiftedSquaredSeminorm X) v :=
    LiftedSquaredSeminorm.add_apply ⟨p⟩ ⟨h⟩ v
  rw [h1, EReal.coe_add, EReal.coe_add, EReal.coe_add]
  ac_rfl

end Functionals

section TopologyAndPerturbation

/-- The intermediate topology `τ` on `L2Unit X`, induced by the graph embedding
`v ↦ (v_w, φ(v))` into `(L2Unit X, weak) × (L2Unit X, norm)`. -/
@[expose, instance_reducible]
noncomputable def tauTopology (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    TopologicalSpace (L2Unit X) :=
  TopologicalSpace.induced
    (fun v : L2Unit X => (toWeakSpace ℝ (L2Unit X) v, volterraOp v))
    inferInstance

theorem tauTopology_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    tauTopology X = TopologicalSpace.induced
      (fun v : L2Unit X => (toWeakSpace ℝ (L2Unit X) v, volterraOp v))
      inferInstance := rfl

/-- The closed `ε`-thickening `V_ε = {x : α | ∃ y ∈ V, d(x, y) ≤ ε}` with respect to `d`. -/
@[expose]
def metricThickening {α : Type*} (d : α → α → ℝ) (V : Set α) (ε : ℝ) : Set α :=
  {x : α | ∃ y ∈ V, d x y ≤ ε}

theorem mem_metricThickening_iff {α : Type*} {d : α → α → ℝ} {V : Set α} {ε : ℝ} {x : α} :
    x ∈ metricThickening d V ε ↔ ∃ y ∈ V, d x y ≤ ε := Iff.rfl

/-- Measure of sequential `τ̄`-non-compactness
`μ̄(A) = inf {ε ≥ 0 : ∃ C sequentially τ̄-compact, A ⊆ C_ε}` in `ℝ≥0∞`. -/
@[expose]
noncomputable def seqNoncompactness {α : Type*} (τ : TopologicalSpace α) (d : α → α → ℝ)
    (A : Set α) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ ε : ℝ, 0 ≤ ε ∧ ENNReal.ofReal ε = r ∧
    ∃ C : Set α, @IsSeqCompact α τ C ∧ A ⊆ metricThickening d C ε}

theorem seqNoncompactness_def {α : Type*} (τ : TopologicalSpace α) (d : α → α → ℝ)
    (A : Set α) :
    seqNoncompactness τ d A =
      sInf {r : ℝ≥0∞ | ∃ ε : ℝ, 0 ≤ ε ∧ ENNReal.ofReal ε = r ∧
        ∃ C : Set α, @IsSeqCompact α τ C ∧ A ⊆ metricThickening d C ε} := rfl

theorem seqNoncompactness_le {α : Type*} {τ : TopologicalSpace α} {d : α → α → ℝ}
    {A C : Set α} {ε : ℝ} (hε : 0 ≤ ε) (hC : @IsSeqCompact α τ C)
    (hAC : A ⊆ metricThickening d C ε) :
    seqNoncompactness τ d A ≤ ENNReal.ofReal ε :=
  sInf_le ⟨ε, hε, rfl, C, hC, hAC⟩

theorem seqNoncompactness_mono {α : Type*} {τ : TopologicalSpace α} {d : α → α → ℝ}
    {A B : Set α} (hAB : A ⊆ B) :
    seqNoncompactness τ d A ≤ seqNoncompactness τ d B := by
  refine le_sInf ?_
  rintro r ⟨ε, hε, hr, C, hC, hBC⟩
  exact sInf_le ⟨ε, hε, hr, C, hC, hAB.trans hBC⟩

theorem exists_isSeqCompact_of_seqNoncompactness_lt {α : Type*} {τ : TopologicalSpace α}
    {d : α → α → ℝ} {A : Set α} {b : ℝ} (hb : 0 < b)
    (hlt : seqNoncompactness τ d A < ENNReal.ofReal b) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε < b ∧ ∃ C : Set α, @IsSeqCompact α τ C ∧ A ⊆ metricThickening d C ε := by
  obtain ⟨r, ⟨ε, hε, rfl, C, hC, hAC⟩, hr⟩ := sInf_lt_iff.mp hlt
  refine ⟨ε, hε, ?_, C, hC, hAC⟩
  exact (ENNReal.ofReal_lt_ofReal_iff hb).mp hr

/-- The `δ`-approximate minimizer set `Ω_φ^S(δ) = {v ∈ S : φ(v) ≤ inf_S φ + δ}`. -/
@[expose]
noncomputable def deltaArgmin {α : Type*} (φ : α → EReal) (S : Set α) (δ : ℝ) : Set α :=
  {v ∈ S | φ v ≤ sInf (φ '' S) + (δ : EReal)}

theorem mem_deltaArgmin_iff {α : Type*} {φ : α → EReal} {S : Set α} {δ : ℝ} {v : α} :
    v ∈ deltaArgmin φ S δ ↔ v ∈ S ∧ φ v ≤ sInf (φ '' S) + (δ : EReal) := Iff.rfl

/-- The perturbed norm `|x| = √(‖x‖² + p(x))` associated to `p : SquaredSeminorm X`. -/
@[expose, instance_reducible]
noncomputable def perturbedNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : SquaredSeminorm X) : Norm X where
  norm x := Real.sqrt (‖x‖ ^ 2 + p x)

theorem perturbedNorm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : SquaredSeminorm X) (x : X) :
    (perturbedNorm p).norm x = Real.sqrt (‖x‖ ^ 2 + p x) := rfl

/-- The subspace `Y₁ = L²([0, 1], X₁) ⊆ L²([0, 1], X)` of functions taking values almost
everywhere in a linear subspace `X₁ ⊆ X`. -/
@[expose]
def subspaceL2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (X₁ : Submodule ℝ X) :
    Set (L2Unit X) :=
  {v : L2Unit X | ∀ᵐ t ∂unitIntervalMeasure, (v : ℝ → X) t ∈ X₁}

theorem mem_subspaceL2_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {X₁ : Submodule ℝ X} {v : L2Unit X} :
    v ∈ subspaceL2 X₁ ↔ ∀ᵐ t ∂unitIntervalMeasure, (v : ℝ → X) t ∈ X₁ := Iff.rfl

theorem zero_mem_subspaceL2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (X₁ : Submodule ℝ X) :
    (0 : L2Unit X) ∈ subspaceL2 X₁ := by
  rw [mem_subspaceL2_iff]
  filter_upwards [Lp.coeFn_zero X 2 unitIntervalMeasure] with t ht
  rw [ht, Pi.zero_apply]
  exact X₁.zero_mem

theorem subspaceL2_nonempty {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (X₁ : Submodule ℝ X) :
    (subspaceL2 X₁).Nonempty :=
  ⟨0, zero_mem_subspaceL2 X₁⟩

theorem add_mem_subspaceL2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {X₁ : Submodule ℝ X} {v w : L2Unit X} (hv : v ∈ subspaceL2 X₁) (hw : w ∈ subspaceL2 X₁) :
    v + w ∈ subspaceL2 X₁ := by
  rw [mem_subspaceL2_iff] at hv hw ⊢
  filter_upwards [Lp.coeFn_add v w, hv, hw] with t hvw hvt hwt
  rw [hvw, Pi.add_apply]
  exact X₁.add_mem hvt hwt

theorem smul_mem_subspaceL2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {X₁ : Submodule ℝ X} (c : ℝ) {v : L2Unit X} (hv : v ∈ subspaceL2 X₁) :
    c • v ∈ subspaceL2 X₁ := by
  rw [mem_subspaceL2_iff] at hv ⊢
  filter_upwards [Lp.coeFn_smul c v, hv] with t hcv hvt
  rw [hcv, Pi.smul_apply]
  exact X₁.smul_mem c hvt

end TopologyAndPerturbation

end Papers.arxiv_2606_09053
