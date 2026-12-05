module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2609_14947.AbelOperators
public import Papers.arxiv_2609_14947.Kernels
public import Papers.arxiv_2609_14947.Riemann

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Backstepping Volterra Operators and Eigenfunction Intertwining

Formalizes the Hilbert–Schmidt Volterra and multiplier operators of Lemma `lem:HS`
(\eqref{eq:transf}, \eqref{eq:HScalc}) on `L2RiemannPair` and proves the eigenfunction
intertwining identity $\mathcal{T}_\lambda \Psi_s = \Psi_{s+\lambda}$ of \eqref{eq:inverse}
pointwise on $[0, 2]$ and in $L^2(0, 2)^2$. Density of $\{\Psi_s\}$, the group inverse
$\mathcal{T}_\lambda^{-1} = \mathcal{T}_{-\lambda}$, single-kernel symmetry (`sec:onekernel`),
and the feedback gains (`eq:rapidfb`, `eq:gain1`--`eq:gain2`) live in `KernelGains`.

## Main declarations

- `volterraKernelXX`, `volterraKernelXY`, `volterraKernelYX`, `volterraKernelYY`,
  `volterraOpXX`, `volterraOpXY`, `volterraOpYX`, `volterraOpYY`, `backstepVolterraCLM`,
  `expMultCLM`, `backstepTransform`, `backstepCondConst`: Hilbert–Schmidt Volterra and multiplier
  operators on `L2RiemannPair` (`lem:HS`, `eq:HScalc`).
- `backstepTransformPointwise`, `riemannSpatialOp_backstepTransformPointwise_radialEigenPsi`,
  `backstepTransformPointwise_radialEigenPsi`, `radialEigenPsiLp`,
  `backstepTransform_radialEigenPsiLp`: eigenfunction shift
  $\mathcal{T}_\lambda \Psi_s = \Psi_{s+\lambda}$ pointwise and in `L2RiemannPair`.

## Source correspondence

- `\label{lem:HS}`, `\label{eq:transf}`, `\label{eq:HScalc}`: `backstepVolterraCLM`,
  `isCompactOperator_backstepVolterraCLM`, `memLp_and_norm_sq_volterraKernels`, `expMultCLM`,
  `backstepTransform`, `backstepCondConst`.
- `\label{eq:inverse}` (eigenfunction intertwining): `backstepTransformPointwise_radialEigenPsi`,
  `backstepTransform_radialEigenPsiLp`.

## Formalization notes

None in this module (see `Papers/arxiv-2609.14947/KernelGains.lean` for the
`\eqref{eq:gain1}`--`\eqref{eq:gain2}` feedback gain erratum).
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction Interval

namespace Papers.arxiv_2609_14947

/-! ### Section 1: Hilbert–Schmidt Volterra Operators and Bounded Multiplier (`lem:HS`) -/

/-- Volterra integral kernel `1_{ŷ < x̂} K^{ξξ}_λ(x̂, ŷ)` on `(0, 2)^2`. -/
@[expose] def volterraKernelXX (lam xh yh : ℝ) : ℝ :=
  if yh < xh then kernelXX lam xh yh else 0

/-- Volterra integral kernel `1_{ŷ < x̂} K^{ξη}_λ(x̂, ŷ)` on `(0, 2)^2`. -/
@[expose] def volterraKernelXY (lam xh yh : ℝ) : ℝ :=
  if yh < xh then kernelXY lam xh yh else 0

/-- Volterra integral kernel `1_{ŷ < x̂} K^{ηξ}_λ(x̂, ŷ)` on `(0, 2)^2`. -/
@[expose] def volterraKernelYX (lam xh yh : ℝ) : ℝ :=
  if yh < xh then kernelYX lam xh yh else 0

/-- Volterra integral kernel `1_{ŷ < x̂} K^{ηη}_λ(x̂, ŷ)` on `(0, 2)^2`. -/
@[expose] def volterraKernelYY (lam xh yh : ℝ) : ℝ :=
  if yh < xh then kernelYY lam xh yh else 0

@[simp] theorem volterraKernelXX_def (lam xh yh : ℝ) :
    volterraKernelXX lam xh yh = if yh < xh then kernelXX lam xh yh else 0 := rfl

@[simp] theorem volterraKernelXY_def (lam xh yh : ℝ) :
    volterraKernelXY lam xh yh = if yh < xh then kernelXY lam xh yh else 0 := rfl

@[simp] theorem volterraKernelYX_def (lam xh yh : ℝ) :
    volterraKernelYX lam xh yh = if yh < xh then kernelYX lam xh yh else 0 := rfl

@[simp] theorem volterraKernelYY_def (lam xh yh : ℝ) :
    volterraKernelYY lam xh yh = if yh < xh then kernelYY lam xh yh else 0 := rfl

private theorem μ02_Ioo_eq_two : μ02 Set.univ = 2 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

private theorem μ02_ne_top : μ02 Set.univ ≠ ∞ := by
  rw [μ02_Ioo_eq_two]
  exact ENNReal.ofNat_ne_top

private lemma measurable_physicalKernel (sk : ℝ → ℝ → ℝ)
    (hsk : ContDiff ℝ 1 (Function.uncurry sk)) (lam : ℝ) :
    Measurable (Function.uncurry fun xh yh ↦
      if 0 < xh ∧ 0 ≤ yh then Real.sqrt (yh / xh) / xh * sk (lam * xh) (yh / xh) else 0) := by
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  · have hσ : Measurable (fun p : ℝ × ℝ ↦ p.2 / p.1) := measurable_snd.div measurable_fst
    have hpref : Measurable (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 / p.1) / p.1) :=
      (Real.continuous_sqrt.measurable.comp hσ).div measurable_fst
    have hsk_meas : Measurable (fun p : ℝ × ℝ ↦ sk (lam * p.1) (p.2 / p.1)) :=
      hsk.continuous.measurable.comp ((measurable_const.mul measurable_fst).prodMk hσ)
    exact hpref.mul hsk_meas

private lemma measurable_kernelXX (lam : ℝ) : Measurable (Function.uncurry (kernelXX lam)) :=
  measurable_physicalKernel scaledKXX scaledK_contDiff_one.1 lam

private lemma measurable_kernelXY (lam : ℝ) : Measurable (Function.uncurry (kernelXY lam)) :=
  measurable_physicalKernel scaledKXY scaledK_contDiff_one.2.1 lam

private lemma measurable_kernelYX (lam : ℝ) : Measurable (Function.uncurry (kernelYX lam)) :=
  measurable_physicalKernel scaledKYX scaledK_contDiff_one.2.2.1 lam

private lemma measurable_kernelYY (lam : ℝ) : Measurable (Function.uncurry (kernelYY lam)) :=
  measurable_physicalKernel scaledKYY scaledK_contDiff_one.2.2.2 lam

/-- Exact triangle integral $\int_0^2 \int_0^{\hat{x}} (\hat{y}/\hat{x})\,d\hat{y}\,d\hat{x} = 1$
of \eqref{eq:HScalc}. -/
theorem integral_volterra_weight_eq_one :
    ∫ xh in (0 : ℝ)..2, ∫ yh in (0 : ℝ)..xh, yh / xh = 1 := by
  have hinner : ∀ xh : ℝ, xh ≠ 0 → ∫ yh in (0 : ℝ)..xh, yh / xh = xh / 2 := fun xh hxh ↦ by
    rw [intervalIntegral.integral_div, integral_id]
    field_simp [hxh]; ring
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun xh hxh ↦ hinner xh hxh.1.ne'),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    intervalIntegral.integral_div, integral_id]
  norm_num

private lemma lintegral_volterra_weight_eq_one :
    ∫⁻ xh, ∫⁻ yh, (if yh < xh then ENNReal.ofReal (yh / xh) else 0) ∂μ02 ∂μ02 = 1 := by
  have hinner : ∀ xh ∈ Set.Ioo (0 : ℝ) 2,
      ∫⁻ yh, (if yh < xh then ENNReal.ofReal (yh / xh) else 0) ∂μ02 =
        ENNReal.ofReal (xh / 2) := fun xh hxh ↦ by
    have hind : (fun yh : ℝ ↦ if yh < xh then ENNReal.ofReal (yh / xh) else 0) =
        (Set.Iio xh).indicator (fun yh ↦ ENNReal.ofReal (yh / xh)) := by
      ext yh; by_cases hy : yh < xh <;> simp [hy]
    rw [hind, lintegral_indicator measurableSet_Iio,
      show μ02.restrict (Set.Iio xh) = volume.restrict (Set.Iio xh ∩ Set.Ioo 0 2) from
        Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio xh ∩ Set.Ioo (0 : ℝ) 2 = Set.Ioo (0 : ℝ) xh := by
      ext yh; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hxh.2⟩
    rw [hinter]
    have hint_real : IntegrableOn (fun yh : ℝ ↦ yh / xh) (Set.Ioo (0 : ℝ) xh) volume :=
      (continuous_id.div_const xh).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hnn : ∀ᵐ yh ∂(volume.restrict (Set.Ioo (0 : ℝ) xh)), 0 ≤ yh / xh := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with yh hyh
      exact div_nonneg hyh.1.le hxh.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_real hnn,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hxh.1.le, intervalIntegral.integral_div, integral_id]
    congr 1; field_simp [hxh.1.ne']; ring
  calc ∫⁻ xh, ∫⁻ yh, (if yh < xh then ENNReal.ofReal (yh / xh) else 0) ∂μ02 ∂μ02
      = ∫⁻ xh in Set.Ioo (0 : ℝ) 2, ENNReal.ofReal (xh / 2) ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioo hinner
    _ = ENNReal.ofReal (∫ xh in Set.Ioo (0 : ℝ) 2, xh / 2) := by
        have hint2 : IntegrableOn (fun xh : ℝ ↦ xh / 2) (Set.Ioo (0 : ℝ) 2) volume :=
          (continuous_id.div_const 2).continuousOn.integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self
        have hnn2 : ∀ᵐ xh ∂(volume.restrict (Set.Ioo (0 : ℝ) 2)), 0 ≤ xh / 2 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with xh hxh; linarith [hxh.1]
        rw [← ofReal_integral_eq_lintegral_ofReal hint2 hnn2]
    _ = 1 := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
          intervalIntegral.integral_div, integral_id]
        norm_num

private lemma isHilleTamarkin_and_bound_of_volterra {K : ℝ → ℝ → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) {C : ℝ} (_hC : 0 ≤ C)
    (hK_bnd : ∀ xh yh : ℝ, 0 < xh → xh ≤ 2 → 0 ≤ yh → yh ≤ xh →
      |K xh yh| ≤ C * Real.sqrt (yh / xh)) :
    let VK : ℝ → ℝ → ℝ := fun xh yh ↦ if yh < xh then K xh yh else 0
    IsHilleTamarkinKernel μ02 μ02 2 2 VK ∧
      ∫⁻ xh, ∫⁻ yh, ‖VK xh yh‖ₑ ^ (2 : ℝ) ∂μ02 ∂μ02 ≤ ENNReal.ofReal (C ^ 2) := by
  intro VK
  have hVK_meas : Measurable (Function.uncurry VK) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hK_meas measurable_const
  have hrow : ∀ xh ∈ Set.Ioo (0 : ℝ) 2,
      ∫⁻ yh, ‖VK xh yh‖ₑ ^ (2 : ℝ) ∂μ02 ≤
        ENNReal.ofReal (C ^ 2) *
          ∫⁻ yh, (if yh < xh then ENNReal.ofReal (yh / xh) else 0) ∂μ02 := by
    intro xh hxh
    have hm : Measurable (fun yh : ℝ ↦ if yh < xh then ENNReal.ofReal (yh / xh) else 0) :=
      Measurable.ite measurableSet_Iio
        (ENNReal.measurable_ofReal.comp (measurable_id.div_const xh)) measurable_const
    rw [← lintegral_const_mul'' _ hm.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with yh hyh
    rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _) 2]
    dsimp only [VK]
    split_ifs with hyx
    · rw [← ENNReal.ofReal_mul (sq_nonneg C)]
      apply ENNReal.ofReal_le_ofReal
      have h1 := hK_bnd xh yh hxh.1 hxh.2.le hyh.1.le hyx.le
      have hsq : (C * Real.sqrt (yh / xh)) ^ 2 = C ^ 2 * (yh / xh) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hyh.1.le hxh.1.le)]
      calc |K xh yh| ^ 2 ≤ (C * Real.sqrt (yh / xh)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = C ^ 2 * (yh / xh) := hsq
    · simp
  have hdouble : ∫⁻ xh, ∫⁻ yh, ‖VK xh yh‖ₑ ^ (2 : ℝ) ∂μ02 ∂μ02 ≤ ENNReal.ofReal (C ^ 2) := by
    calc ∫⁻ xh, ∫⁻ yh, ‖VK xh yh‖ₑ ^ (2 : ℝ) ∂μ02 ∂μ02
        ≤ ∫⁻ xh, ENNReal.ofReal (C ^ 2) *
            ∫⁻ yh, (if yh < xh then ENNReal.ofReal (yh / xh) else 0) ∂μ02 ∂μ02 := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with xh hxh
          exact hrow xh hxh
      _ = ENNReal.ofReal (C ^ 2) *
            ∫⁻ xh, ∫⁻ yh, (if yh < xh then ENNReal.ofReal (yh / xh) else 0) ∂μ02 ∂μ02 := by
          refine lintegral_const_mul'' _ ?_
          have hm : Measurable (Function.uncurry fun xh yh : ℝ ↦
              if yh < xh then ENNReal.ofReal (yh / xh) else 0) :=
            Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
              (ENNReal.measurable_ofReal.comp (measurable_snd.div measurable_fst))
              measurable_const
          exact hm.aemeasurable.lintegral_prod_right'
      _ = ENNReal.ofReal (C ^ 2) := by rw [lintegral_volterra_weight_eq_one, mul_one]
  refine ⟨?_, hdouble⟩
  rw [isHilleTamarkinKernel_iff]
  refine ⟨Real.HolderConjugate.two_two, hVK_meas.aestronglyMeasurable, ?_⟩
  rw [show (2 : ℝ) / 2 = 1 by norm_num]
  simpa only [ENNReal.rpow_one] using hdouble.trans_lt ENNReal.ofReal_lt_top

private lemma l2_sq_bound_of_lintegral {VK : ℝ → ℝ → ℝ}
    (hHT : IsHilleTamarkinKernel μ02 μ02 2 2 VK) {C : ℝ} (_hC : 0 ≤ C)
    (hbnd : ∫⁻ xh, ∫⁻ yh, ‖VK xh yh‖ₑ ^ (2 : ℝ) ∂μ02 ∂μ02 ≤ ENNReal.ofReal (C ^ 2)) :
    MemLp (Function.uncurry VK) 2 (μ02.prod μ02) ∧
      ∫ z, (Function.uncurry VK z) ^ 2 ∂(μ02.prod μ02) ≤ C ^ 2 := by
  have hmem := isHilleTamarkinKernel_two_iff_memLp.mpr hHT
  refine ⟨hmem, ?_⟩
  have hint : Integrable (fun z ↦ (Function.uncurry VK z) ^ 2) (μ02.prod μ02) := by
    have hsq := hmem.integrable_sq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hl : ∫⁻ z, ENNReal.ofReal ((Function.uncurry VK z) ^ 2) ∂(μ02.prod μ02) ≤
      ENNReal.ofReal (C ^ 2) := by
    have hcongr : (fun z ↦ ENNReal.ofReal ((Function.uncurry VK z) ^ 2)) =
        fun z ↦ ‖Function.uncurry VK z‖ₑ ^ (2 : ℝ) := by
      ext z
      rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    rw [hcongr, lintegral_prod _ (hmem.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
    exact hbnd
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg C),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  exact hl

private lemma volterraKernels_ht_and_bound (lam : ℝ) :
    ∃ C > 0,
      IsHilleTamarkinKernel μ02 μ02 2 2 (volterraKernelXX lam) ∧
      IsHilleTamarkinKernel μ02 μ02 2 2 (volterraKernelXY lam) ∧
      IsHilleTamarkinKernel μ02 μ02 2 2 (volterraKernelYX lam) ∧
      IsHilleTamarkinKernel μ02 μ02 2 2 (volterraKernelYY lam) ∧
      ∫⁻ xh, ∫⁻ yh, ‖volterraKernelXX lam xh yh‖ₑ ^ (2 : ℝ) ∂μ02 ∂μ02 ≤
        ENNReal.ofReal (C ^ 2) ∧
      ∫⁻ xh, ∫⁻ yh, ‖volterraKernelXY lam xh yh‖ₑ ^ (2 : ℝ) ∂μ02 ∂μ02 ≤
        ENNReal.ofReal (C ^ 2) ∧
      ∫⁻ xh, ∫⁻ yh, ‖volterraKernelYX lam xh yh‖ₑ ^ (2 : ℝ) ∂μ02 ∂μ02 ≤
        ENNReal.ofReal (C ^ 2) ∧
      ∫⁻ xh, ∫⁻ yh, ‖volterraKernelYY lam xh yh‖ₑ ^ (2 : ℝ) ∂μ02 ∂μ02 ≤
        ENNReal.ofReal (C ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := kernel_abs_le_sqrt lam
  have hxx := isHilleTamarkin_and_bound_of_volterra (measurable_kernelXX lam) hC_pos.le
    fun xh yh h1 h2 h3 h4 ↦ by
      have h := hC xh yh h1 h2 h3 h4; linarith [abs_nonneg (kernelXY lam xh yh),
        abs_nonneg (kernelYX lam xh yh), abs_nonneg (kernelYY lam xh yh)]
  have hxy := isHilleTamarkin_and_bound_of_volterra (measurable_kernelXY lam) hC_pos.le
    fun xh yh h1 h2 h3 h4 ↦ by
      have h := hC xh yh h1 h2 h3 h4; linarith [abs_nonneg (kernelXX lam xh yh),
        abs_nonneg (kernelYX lam xh yh), abs_nonneg (kernelYY lam xh yh)]
  have hyx := isHilleTamarkin_and_bound_of_volterra (measurable_kernelYX lam) hC_pos.le
    fun xh yh h1 h2 h3 h4 ↦ by
      have h := hC xh yh h1 h2 h3 h4; linarith [abs_nonneg (kernelXX lam xh yh),
        abs_nonneg (kernelXY lam xh yh), abs_nonneg (kernelYY lam xh yh)]
  have hyy := isHilleTamarkin_and_bound_of_volterra (measurable_kernelYY lam) hC_pos.le
    fun xh yh h1 h2 h3 h4 ↦ by
      have h := hC xh yh h1 h2 h3 h4; linarith [abs_nonneg (kernelXX lam xh yh),
        abs_nonneg (kernelXY lam xh yh), abs_nonneg (kernelYX lam xh yh)]
  exact ⟨C, hC_pos, hxx.1, hxy.1, hyx.1, hyy.1, hxx.2, hxy.2, hyx.2, hyy.2⟩

/-- Squared $L^2((0, 2)^2)$ Hilbert–Schmidt bound \eqref{eq:HScalc} and `MemLp` membership for
all four Volterra kernels. -/
theorem memLp_and_norm_sq_volterraKernels (lam : ℝ) :
    ∃ C > 0,
      MemLp (Function.uncurry (volterraKernelXX lam)) 2 (μ02.prod μ02) ∧
      MemLp (Function.uncurry (volterraKernelXY lam)) 2 (μ02.prod μ02) ∧
      MemLp (Function.uncurry (volterraKernelYX lam)) 2 (μ02.prod μ02) ∧
      MemLp (Function.uncurry (volterraKernelYY lam)) 2 (μ02.prod μ02) ∧
      ∫ z, (Function.uncurry (volterraKernelXX lam) z) ^ 2 ∂(μ02.prod μ02) ≤ C ^ 2 ∧
      ∫ z, (Function.uncurry (volterraKernelXY lam) z) ^ 2 ∂(μ02.prod μ02) ≤ C ^ 2 ∧
      ∫ z, (Function.uncurry (volterraKernelYX lam) z) ^ 2 ∂(μ02.prod μ02) ≤ C ^ 2 ∧
      ∫ z, (Function.uncurry (volterraKernelYY lam) z) ^ 2 ∂(μ02.prod μ02) ≤ C ^ 2 := by
  obtain ⟨C, hC_pos, h1, h2, h3, h4, b1, b2, b3, b4⟩ := volterraKernels_ht_and_bound lam
  have r1 := l2_sq_bound_of_lintegral h1 hC_pos.le b1
  have r2 := l2_sq_bound_of_lintegral h2 hC_pos.le b2
  have r3 := l2_sq_bound_of_lintegral h3 hC_pos.le b3
  have r4 := l2_sq_bound_of_lintegral h4 hC_pos.le b4
  exact ⟨C, hC_pos, r1.1, r2.1, r3.1, r4.1, r1.2, r2.2, r3.2, r4.2⟩

private lemma volterraKernelXX_isRegular (lam : ℝ) :
    IsRegularKernelLp μ02 2 (volterraKernelXX lam) :=
  isRegularKernelLp_two_of_memLp (memLp_and_norm_sq_volterraKernels lam).choose_spec.2.1

private lemma volterraKernelXY_isRegular (lam : ℝ) :
    IsRegularKernelLp μ02 2 (volterraKernelXY lam) :=
  isRegularKernelLp_two_of_memLp (memLp_and_norm_sq_volterraKernels lam).choose_spec.2.2.1

private lemma volterraKernelYX_isRegular (lam : ℝ) :
    IsRegularKernelLp μ02 2 (volterraKernelYX lam) :=
  isRegularKernelLp_two_of_memLp (memLp_and_norm_sq_volterraKernels lam).choose_spec.2.2.2.1

private lemma volterraKernelYY_isRegular (lam : ℝ) :
    IsRegularKernelLp μ02 2 (volterraKernelYY lam) :=
  isRegularKernelLp_two_of_memLp (memLp_and_norm_sq_volterraKernels lam).choose_spec.2.2.2.2.1

/-- Volterra integral operator `ξ̄ ↦ (x̂ ↦ ∫_0^{x̂} K^{ξξ}_λ(x̂, ŷ) ξ̄(ŷ) dŷ)` on
`L2Riemann`. -/
def volterraOpXX (lam : ℝ) : L2Riemann →L[ℝ] L2Riemann :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  regularKernelCLM (volterraKernelXX lam) 2 (volterraKernelXX_isRegular lam)

/-- Volterra integral operator `η̄ ↦ (x̂ ↦ ∫_0^{x̂} K^{ξη}_λ(x̂, ŷ) η̄(ŷ) dŷ)` on
`L2Riemann`. -/
def volterraOpXY (lam : ℝ) : L2Riemann →L[ℝ] L2Riemann :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  regularKernelCLM (volterraKernelXY lam) 2 (volterraKernelXY_isRegular lam)

/-- Volterra integral operator `ξ̄ ↦ (x̂ ↦ ∫_0^{x̂} K^{ηξ}_λ(x̂, ŷ) ξ̄(ŷ) dŷ)` on
`L2Riemann`. -/
def volterraOpYX (lam : ℝ) : L2Riemann →L[ℝ] L2Riemann :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  regularKernelCLM (volterraKernelYX lam) 2 (volterraKernelYX_isRegular lam)

/-- Volterra integral operator `η̄ ↦ (x̂ ↦ ∫_0^{x̂} K^{ηη}_λ(x̂, ŷ) η̄(ŷ) dŷ)` on
`L2Riemann`. -/
def volterraOpYY (lam : ℝ) : L2Riemann →L[ℝ] L2Riemann :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  regularKernelCLM (volterraKernelYY lam) 2 (volterraKernelYY_isRegular lam)

theorem isCompactOperator_volterraOpXX (lam : ℝ) : IsCompactOperator (volterraOpXX lam) :=
  isCompactOperator_regularKernelCLM_two
    (memLp_and_norm_sq_volterraKernels lam).choose_spec.2.1
    (volterraKernelXX_isRegular lam)

theorem isCompactOperator_volterraOpXY (lam : ℝ) : IsCompactOperator (volterraOpXY lam) :=
  isCompactOperator_regularKernelCLM_two
    (memLp_and_norm_sq_volterraKernels lam).choose_spec.2.2.1
    (volterraKernelXY_isRegular lam)

theorem isCompactOperator_volterraOpYX (lam : ℝ) : IsCompactOperator (volterraOpYX lam) :=
  isCompactOperator_regularKernelCLM_two
    (memLp_and_norm_sq_volterraKernels lam).choose_spec.2.2.2.1
    (volterraKernelYX_isRegular lam)

theorem isCompactOperator_volterraOpYY (lam : ℝ) : IsCompactOperator (volterraOpYY lam) :=
  isCompactOperator_regularKernelCLM_two
    (memLp_and_norm_sq_volterraKernels lam).choose_spec.2.2.2.2.1
    (volterraKernelYY_isRegular lam)

private lemma volterraOp_ae_eq_helper {K : ℝ → ℝ → ℝ}
    (hreg : IsRegularKernelLp μ02 2 (fun xh yh ↦ if yh < xh then K xh yh else 0))
    (f : L2Riemann) :
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    (regularKernelCLM (fun xh yh ↦ if yh < xh then K xh yh else 0) 2 hreg f : ℝ → ℝ) =ᵐ[μ02]
      fun xh ↦ ∫ yh in Set.Ioo (0 : ℝ) xh, K xh yh * f yh := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  filter_upwards [coeFn_regularKernelCLM hreg f, ae_restrict_mem measurableSet_Ioo]
    with xh hcoe hxh
  rw [hcoe]
  have hmul : ∀ yh ∈ Set.Ioo (0 : ℝ) 2,
      (if yh < xh then K xh yh else 0) * f yh =
        (Set.Ioo 0 xh).indicator (fun s ↦ K xh s * f s) yh := fun yh hyh ↦ by
    by_cases hyx : yh < xh <;> simp [hyx, hyh.1, Set.mem_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo hmul, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hxh.2.le)]

theorem volterraOpXX_ae_eq (lam : ℝ) (f : L2Riemann) :
    (volterraOpXX lam f : ℝ → ℝ) =ᵐ[μ02]
      fun xh ↦ ∫ yh in Set.Ioo (0 : ℝ) xh, kernelXX lam xh yh * f yh :=
  volterraOp_ae_eq_helper (volterraKernelXX_isRegular lam) f

theorem volterraOpXY_ae_eq (lam : ℝ) (f : L2Riemann) :
    (volterraOpXY lam f : ℝ → ℝ) =ᵐ[μ02]
      fun xh ↦ ∫ yh in Set.Ioo (0 : ℝ) xh, kernelXY lam xh yh * f yh :=
  volterraOp_ae_eq_helper (volterraKernelXY_isRegular lam) f

theorem volterraOpYX_ae_eq (lam : ℝ) (f : L2Riemann) :
    (volterraOpYX lam f : ℝ → ℝ) =ᵐ[μ02]
      fun xh ↦ ∫ yh in Set.Ioo (0 : ℝ) xh, kernelYX lam xh yh * f yh :=
  volterraOp_ae_eq_helper (volterraKernelYX_isRegular lam) f

theorem volterraOpYY_ae_eq (lam : ℝ) (f : L2Riemann) :
    (volterraOpYY lam f : ℝ → ℝ) =ᵐ[μ02]
      fun xh ↦ ∫ yh in Set.Ioo (0 : ℝ) xh, kernelYY lam xh yh * f yh :=
  volterraOp_ae_eq_helper (volterraKernelYY_isRegular lam) f


/-- $2 \times 2$ block Volterra operator $\mathcal{K}_\lambda$ on `L2RiemannPair`
(\eqref{eq:transf}). -/
def backstepVolterraCLM (lam : ℝ) : L2RiemannPair →L[ℝ] L2RiemannPair :=
  ContinuousLinearMap.blockOp (volterraOpXX lam) (volterraOpXY lam)
    (volterraOpYX lam) (volterraOpYY lam)

theorem backstepVolterraCLM_apply (lam : ℝ) (p : L2RiemannPair) :
    backstepVolterraCLM lam p =
      WithLp.toLp 2 (volterraOpXX lam p.fst + volterraOpXY lam p.snd,
        volterraOpYX lam p.fst + volterraOpYY lam p.snd) := by
  unfold backstepVolterraCLM
  exact ContinuousLinearMap.blockOp_apply _ _ _ _ p

/-- Compactness of the Hilbert–Schmidt Volterra operator $\mathcal{K}_\lambda$ (`lem:HS`). -/
theorem isCompactOperator_backstepVolterraCLM (lam : ℝ) :
    IsCompactOperator (backstepVolterraCLM lam) := by
  rw [backstepVolterraCLM, ContinuousLinearMap.blockOp_def]
  have h1 := ((isCompactOperator_volterraOpXX lam).comp_clm
    (WithLp.fstL 2 ℝ L2Riemann L2Riemann)).add
    ((isCompactOperator_volterraOpXY lam).comp_clm (WithLp.sndL 2 ℝ L2Riemann L2Riemann))
  have h2 := ((isCompactOperator_volterraOpYX lam).comp_clm
    (WithLp.fstL 2 ℝ L2Riemann L2Riemann)).add
    ((isCompactOperator_volterraOpYY lam).comp_clm (WithLp.sndL 2 ℝ L2Riemann L2Riemann))
  exact (h1.clm_comp (WithLp.inlL 2 ℝ L2Riemann L2Riemann)).add
    (h2.clm_comp (WithLp.inrL 2 ℝ L2Riemann L2Riemann))

private lemma exp_mul_abs_le_on_Ioo02 (c : ℝ) {xh : ℝ} (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) :
    Real.exp (c * xh) ≤ Real.exp (2 * |c|) := by
  apply Real.exp_le_exp.mpr
  calc c * xh ≤ |c * xh| := le_abs_self _
    _ = |c| * |xh| := abs_mul c xh
    _ = |c| * xh := by rw [abs_of_pos hxh.1]
    _ ≤ |c| * 2 := mul_le_mul_of_nonneg_left hxh.2.le (abs_nonneg c)
    _ = 2 * |c| := mul_comm _ _

private lemma exp_mul_ae_bound (c : ℝ) (f : L2Riemann) :
    ∀ᵐ xh ∂μ02, ‖Real.exp (c * xh) * f xh‖ ≤ Real.exp (2 * |c|) * ‖f xh‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with xh hxh
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (exp_mul_abs_le_on_Ioo02 c hxh) (abs_nonneg _)

private lemma memLp_exp_mul (c : ℝ) (f : L2Riemann) :
    MemLp (fun xh ↦ Real.exp (c * xh) * f xh) 2 μ02 :=
  (Lp.memLp f).of_le_mul
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id : Continuous fun x : ℝ ↦ x))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f))
    (exp_mul_ae_bound c f)

/-- Scalar exponential multiplier $f \mapsto e^{c \hat{x}} f$ on $L^2(0, 2)$. -/
def expScalarMultCLM (c : ℝ) : L2Riemann →L[ℝ] L2Riemann :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_exp_mul c f).toLp (fun xh ↦ Real.exp (c * xh) * f xh)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with xh hxh
        simp only [Pi.add_apply] at hxh ⊢
        rw [hxh, mul_add]
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul r f] with xh hxh
        simp only [Pi.smul_apply, smul_eq_mul] at hxh ⊢
        rw [hxh]; ring }
    (Real.exp (2 * |c|))
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp _ (memLp_exp_mul c f), Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((Real.continuous_exp.comp
          (continuous_const.mul
            (continuous_id : Continuous fun x : ℝ ↦ x))).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable f))
        (exp_mul_ae_bound c f) 2)

theorem expScalarMultCLM_ae_eq (c : ℝ) (f : L2Riemann) :
    (expScalarMultCLM c f : ℝ → ℝ) =ᵐ[μ02] fun xh ↦ Real.exp (c * xh) * f xh :=
  MemLp.coeFn_toLp (memLp_exp_mul c f)

theorem norm_expScalarMultCLM_le (c : ℝ) : ‖expScalarMultCLM c‖ ≤ Real.exp (2 * |c|) :=
  LinearMap.mkContinuous_norm_le _ (Real.exp_pos _).le _

theorem expScalarMultCLM_comp (c₁ c₂ : ℝ) :
    (expScalarMultCLM c₁).comp (expScalarMultCLM c₂) = expScalarMultCLM (c₁ + c₂) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [expScalarMultCLM_ae_eq c₁ (expScalarMultCLM c₂ f),
    expScalarMultCLM_ae_eq c₂ f, expScalarMultCLM_ae_eq (c₁ + c₂) f] with xh h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3, add_mul, Real.exp_add, mul_assoc]

theorem expScalarMultCLM_zero : expScalarMultCLM 0 = ContinuousLinearMap.id ℝ L2Riemann := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [expScalarMultCLM_ae_eq 0 f] with xh h1
  rw [ContinuousLinearMap.id_apply, h1, zero_mul, Real.exp_zero, one_mul]

/-- Diagonal exponential multiplier $M_\lambda(\alpha, \beta) =
(e^{\lambda \hat{x}} \alpha, e^{-\lambda \hat{x}} \beta)$ on `L2RiemannPair`. -/
def expMultCLM (lam : ℝ) : L2RiemannPair →L[ℝ] L2RiemannPair :=
  ContinuousLinearMap.blockOp (expScalarMultCLM lam) 0 0 (expScalarMultCLM (-lam))

theorem expMultCLM_apply (lam : ℝ) (p : L2RiemannPair) :
    expMultCLM lam p =
      WithLp.toLp 2 (expScalarMultCLM lam p.fst, expScalarMultCLM (-lam) p.snd) := by
  unfold expMultCLM
  simp [ContinuousLinearMap.blockOp_apply]

theorem expMultCLM_comp_neg (lam : ℝ) :
    (expMultCLM lam).comp (expMultCLM (-lam)) = 1 := by
  rw [expMultCLM, expMultCLM, ContinuousLinearMap.blockOp_comp_blockOp]
  simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero, zero_add,
    expScalarMultCLM_comp, add_neg_cancel, neg_neg, neg_add_cancel, expScalarMultCLM_zero]
  exact ContinuousLinearMap.blockOp_one

theorem expMultCLM_neg_comp (lam : ℝ) :
    (expMultCLM (-lam)).comp (expMultCLM lam) = 1 := by
  simpa using expMultCLM_comp_neg (-lam)

theorem norm_expMultCLM_le (lam : ℝ) : ‖expMultCLM lam‖ ≤ Real.exp (2 * |lam|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun p ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [expMultCLM_apply, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have h1 : ‖expScalarMultCLM lam p.fst‖ ≤ Real.exp (2 * |lam|) * ‖p.fst‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_expScalarMultCLM_le lam) (norm_nonneg _))
  have h2 : ‖expScalarMultCLM (-lam) p.snd‖ ≤ Real.exp (2 * |lam|) * ‖p.snd‖ := by
    simpa [abs_neg] using (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_expScalarMultCLM_le (-lam)) (norm_nonneg _))
  have h1sq : ‖expScalarMultCLM lam p.fst‖ ^ 2 ≤ (Real.exp (2 * |lam|) * ‖p.fst‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2sq : ‖expScalarMultCLM (-lam) p.snd‖ ^ 2 ≤ (Real.exp (2 * |lam|) * ‖p.snd‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith

/-- Backstepping transformation $\mathcal{T}_\lambda = M_\lambda (I - \mathcal{K}_\lambda)$
on `L2RiemannPair` (`\label{lem:HS}`, `\label{eq:transf}`). -/
def backstepTransform (lam : ℝ) : L2RiemannPair →L[ℝ] L2RiemannPair :=
  (expMultCLM lam).comp (1 - backstepVolterraCLM lam)

theorem backstepTransform_def (lam : ℝ) :
    backstepTransform lam = (expMultCLM lam).comp (1 - backstepVolterraCLM lam) := by
  unfold backstepTransform; rfl

theorem backstepTransform_apply (lam : ℝ) (p : L2RiemannPair) :
    backstepTransform lam p = expMultCLM lam (p - backstepVolterraCLM lam p) := by
  unfold backstepTransform; rfl

/-- Condition number constant $M_\lambda = \|\mathcal{T}_\lambda\|\,\|\mathcal{T}_{-\lambda}\|$
of Lemma `lem:HS`. -/
def backstepCondConst (lam : ℝ) : ℝ :=
  ‖backstepTransform lam‖ * ‖backstepTransform (-lam)‖

theorem backstepCondConst_def (lam : ℝ) :
    backstepCondConst lam = ‖backstepTransform lam‖ * ‖backstepTransform (-lam)‖ := by
  unfold backstepCondConst; rfl

/-! ### Section 2: Eigenfunction Shift $\mathcal{T}_\lambda \Psi_s = \Psi_{s+\lambda}$ -/

/-- Pointwise backstepping transformation $(\mathcal{T}_\lambda \Phi)(\hat{x})$ of
\eqref{eq:transf} on $\mathbb{R} \to \mathbb{R} \times \mathbb{R}$. -/
@[expose] def backstepTransformPointwise (lam : ℝ) (Φ : ℝ → ℝ × ℝ) (xh : ℝ) : ℝ × ℝ :=
  (Real.exp (lam * xh) * ((Φ xh).1 - ∫ yh in (0 : ℝ)..xh,
     kernelXX lam xh yh * (Φ yh).1 + kernelXY lam xh yh * (Φ yh).2),
   Real.exp (-lam * xh) * ((Φ xh).2 - ∫ yh in (0 : ℝ)..xh,
     kernelYX lam xh yh * (Φ yh).1 + kernelYY lam xh yh * (Φ yh).2))

theorem backstepTransformPointwise_def (lam : ℝ) (Φ : ℝ → ℝ × ℝ) (xh : ℝ) :
    backstepTransformPointwise lam Φ xh =
      (Real.exp (lam * xh) * ((Φ xh).1 - ∫ yh in (0 : ℝ)..xh,
         kernelXX lam xh yh * (Φ yh).1 + kernelXY lam xh yh * (Φ yh).2),
       Real.exp (-lam * xh) * ((Φ xh).2 - ∫ yh in (0 : ℝ)..xh,
         kernelYX lam xh yh * (Φ yh).1 + kernelYY lam xh yh * (Φ yh).2)) := rfl

private def phiEigen1 (s r : ℝ) : ℝ := (Real.besselI 0 (s * r) + Real.besselI 1 (s * r)) / 2
private def phiEigen2 (s r : ℝ) : ℝ := (Real.besselI 1 (s * r) - Real.besselI 0 (s * r)) / 2

private lemma phiEigen1_zero (s : ℝ) : phiEigen1 s 0 = 1 / 2 := by
  simp [phiEigen1, Real.besselI_zero]

private lemma phiEigen2_zero (s : ℝ) : phiEigen2 s 0 = -1 / 2 := by
  simp [phiEigen2, Real.besselI_zero]

private lemma phiEigen1_neg (s r : ℝ) : phiEigen1 (-s) r = -phiEigen2 s r := by
  simp only [phiEigen1, phiEigen2, neg_mul]
  have h0 := Real.besselI_int_neg 0 (s * r)
  have h1 := Real.besselI_int_neg 1 (s * r)
  norm_num at h0 h1
  rw [h0, h1]; ring

private lemma phiEigen2_neg (s r : ℝ) : phiEigen2 (-s) r = -phiEigen1 s r := by
  have h := phiEigen1_neg (-s) r
  rw [neg_neg] at h
  linarith

private lemma contDiff_besselI_mul (n : ℤ) (s : ℝ) :
    ContDiff ℝ 1 (fun r : ℝ ↦ Real.besselI (n : ℝ) (s * r)) :=
  ((Real.contDiff_besselI_int n).of_le (by simp)).comp (contDiff_const.mul contDiff_id)

private lemma continuous_besselI_mul (n : ℤ) (s : ℝ) :
    Continuous (fun r : ℝ ↦ Real.besselI (n : ℝ) (s * r)) :=
  (contDiff_besselI_mul n s).continuous

private lemma contDiff_phiEigen1 (s : ℝ) : ContDiff ℝ 1 (phiEigen1 s) := by
  have h0 : ContDiff ℝ 1 (fun r : ℝ ↦ Real.besselI 0 (s * r)) := by
    simpa using contDiff_besselI_mul 0 s
  have h1 : ContDiff ℝ 1 (fun r : ℝ ↦ Real.besselI 1 (s * r)) := by
    simpa using contDiff_besselI_mul 1 s
  exact (h0.add h1).div_const 2

private lemma contDiff_phiEigen2 (s : ℝ) : ContDiff ℝ 1 (phiEigen2 s) := by
  have h0 : ContDiff ℝ 1 (fun r : ℝ ↦ Real.besselI 0 (s * r)) := by
    simpa using contDiff_besselI_mul 0 s
  have h1 : ContDiff ℝ 1 (fun r : ℝ ↦ Real.besselI 1 (s * r)) := by
    simpa using contDiff_besselI_mul 1 s
  exact (h1.sub h0).div_const 2

private lemma hasDerivAt_besselI0_mul (s r : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.besselI 0 (s * y)) (s * Real.besselI 1 (s * r)) r := by
  have h0 := HasDerivAt.comp r (Real.hasDerivAt_besselI_int 0 (s * r))
    (by simpa using (hasDerivAt_id r).const_mul s)
  have hn : Real.besselI (-1 : ℝ) (s * r) = Real.besselI 1 (s * r) := by
    simpa using Real.besselI_neg_int 1 (s * r)
  norm_num at h0
  exact (by rw [hn]; ring : (Real.besselI (-1) (s * r) + Real.besselI 1 (s * r)) / 2 * s =
    s * Real.besselI 1 (s * r)) ▸ h0

private lemma hasDerivAt_besselI1_mul (s r : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.besselI 1 (s * y))
      (s * (Real.besselI 0 (s * r) + Real.besselI 2 (s * r)) / 2) r := by
  have h1 := HasDerivAt.comp r (Real.hasDerivAt_besselI_int 1 (s * r))
    (by simpa using (hasDerivAt_id r).const_mul s)
  norm_num at h1
  exact (by ring : (Real.besselI 0 (s * r) + Real.besselI 2 (s * r)) / 2 * s =
    s * (Real.besselI 0 (s * r) + Real.besselI 2 (s * r)) / 2) ▸ h1

private lemma phiEigen_ode (s r : ℝ) :
    (2 * r * deriv (phiEigen1 s) r + phiEigen1 s r + phiEigen2 s r =
      2 * s * r * phiEigen1 s r) ∧
    (-2 * r * deriv (phiEigen2 s) r - phiEigen1 s r - phiEigen2 s r =
      2 * s * r * phiEigen2 s r) := by
  have hd1 := ((hasDerivAt_besselI0_mul s r).add (hasDerivAt_besselI1_mul s r)).div_const 2
  have hd2 := ((hasDerivAt_besselI1_mul s r).sub (hasDerivAt_besselI0_mul s r)).div_const 2
  change HasDerivAt (phiEigen1 s) _ r at hd1
  change HasDerivAt (phiEigen2 s) _ r at hd2
  have hrec : s * r * Real.besselI 2 (s * r) =
      s * r * Real.besselI 0 (s * r) - 2 * Real.besselI 1 (s * r) := by
    have h := Real.two_mul_self_mul_besselI 1 (s * r)
    norm_num at h; linarith
  rw [hd1.deriv, hd2.deriv]
  simp only [phiEigen1, phiEigen2]
  constructor
  · linear_combination hrec / 2
  · linear_combination -hrec / 2

private def qEigen1 (lam s r : ℝ) : ℝ :=
  phiEigen1 s r - ∫ σ in (0 : ℝ)..1,
    σ * (scaledKXX (lam * r) σ * phiEigen1 s (r * σ) +
      scaledKXY (lam * r) σ * phiEigen2 s (r * σ))

private def qEigen2 (lam s r : ℝ) : ℝ :=
  phiEigen2 s r - ∫ σ in (0 : ℝ)..1,
    σ * (scaledKYX (lam * r) σ * phiEigen1 s (r * σ) +
      scaledKYY (lam * r) σ * phiEigen2 s (r * σ))

private def pEigen1 (lam s r : ℝ) : ℝ := Real.exp (lam * r) * qEigen1 lam s r
private def pEigen2 (lam s r : ℝ) : ℝ := Real.exp (-lam * r) * qEigen2 lam s r

private lemma pEigen1_zero (lam s : ℝ) : pEigen1 lam s 0 = 1 / 2 := by
  simp [pEigen1, qEigen1, phiEigen1_zero, scaledK_zero_left]

private lemma pEigen2_eq_neg_pEigen1 (lam s r : ℝ) :
    pEigen2 lam s r = -pEigen1 (-lam) (-s) r := by
  simp only [pEigen2, pEigen1, qEigen2, qEigen1, neg_mul]
  have hcongr : (fun σ ↦ σ * (scaledKXX (-(lam * r)) σ * phiEigen1 (-s) (r * σ) +
      scaledKXY (-(lam * r)) σ * phiEigen2 (-s) (r * σ))) =
      fun σ ↦ -(σ * (scaledKYX (lam * r) σ * phiEigen1 s (r * σ) +
        scaledKYY (lam * r) σ * phiEigen2 s (r * σ))) := by
    ext σ
    rw [phiEigen1_neg, phiEigen2_neg, ← scaledKYX_eq_scaledKXY_neg, ← scaledKYY_eq_scaledKXX_neg]
    ring
  rw [phiEigen1_neg, hcongr, intervalIntegral.integral_neg]
  ring

private lemma pEigen2_zero (lam s : ℝ) : pEigen2 lam s 0 = -1 / 2 := by
  rw [pEigen2_eq_neg_pEigen1, pEigen1_zero]; ring

private lemma volterra_radialEigenPsi_subst {K₁ K₂ sk₁ sk₂ : ℝ → ℝ → ℝ} {lam s xh : ℝ}
    (hpos : 0 < xh)
    (hK₁ : ∀ yh, 0 ≤ yh → K₁ xh yh = √(yh / xh) / xh * sk₁ (lam * xh) (yh / xh))
    (hK₂ : ∀ yh, 0 ≤ yh → K₂ xh yh = √(yh / xh) / xh * sk₂ (lam * xh) (yh / xh)) :
    (∫ yh in (0 : ℝ)..xh,
        K₁ xh yh * (radialEigenPsi s yh).1 + K₂ xh yh * (radialEigenPsi s yh).2) =
      √xh * ∫ σ in (0 : ℝ)..1,
        σ * (sk₁ (lam * xh) σ * phiEigen1 s (xh * σ) +
          sk₂ (lam * xh) σ * phiEigen2 s (xh * σ)) := by
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (fun yh ↦ K₁ xh yh * (radialEigenPsi s yh).1 + K₂ xh yh * (radialEigenPsi s yh).2)
    (a := 0) (b := 1) xh
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hL := intervalIntegral.integral_const_mul (a := 0) (b := 1) (μ := volume) xh
    (fun σ ↦ K₁ xh (xh * σ) * (radialEigenPsi s (xh * σ)).1 +
      K₂ xh (xh * σ) * (radialEigenPsi s (xh * σ)).2)
  have hR := intervalIntegral.integral_const_mul (a := 0) (b := 1) (μ := volume) √xh
    (fun σ ↦ σ * (sk₁ (lam * xh) σ * phiEigen1 s (xh * σ) +
      sk₂ (lam * xh) σ * phiEigen2 s (xh * σ)))
  rw [← hsub, ← hL, ← hR]
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hσ
  have hyh : 0 ≤ xh * σ := mul_nonneg hpos.le hσ.1
  rw [hK₁ _ hyh, hK₂ _ hyh, mul_div_cancel_left₀ σ hpos.ne',
    radialEigenPsi_def, Real.sqrt_mul hpos.le]
  have hsq : √σ * √σ = σ := Real.mul_self_sqrt hσ.1
  dsimp only [phiEigen1, phiEigen2]
  calc xh * ((√σ / xh * sk₁ (lam * xh) σ) *
        (√xh * √σ / 2 * (Real.besselI 0 (s * (xh * σ)) + Real.besselI 1 (s * (xh * σ)))) +
        (√σ / xh * sk₂ (lam * xh) σ) *
        (√xh * √σ / 2 * (Real.besselI 1 (s * (xh * σ)) - Real.besselI 0 (s * (xh * σ)))))
      = √xh * ((√σ * √σ) * (sk₁ (lam * xh) σ *
          ((Real.besselI 0 (s * (xh * σ)) + Real.besselI 1 (s * (xh * σ))) / 2) +
        sk₂ (lam * xh) σ *
          ((Real.besselI 1 (s * (xh * σ)) - Real.besselI 0 (s * (xh * σ))) / 2))) := by
        field_simp [hpos.ne']
    _ = √xh * (σ * _) := by rw [hsq]

private lemma backstepTransformPointwise_radialEigenPsi_eq_pEigen (lam s : ℝ)
    {xh : ℝ} (hxh : 0 ≤ xh) :
    backstepTransformPointwise lam (radialEigenPsi s) xh =
      (√xh * pEigen1 lam s xh, √xh * pEigen2 lam s xh) := by
  rcases eq_or_lt_of_le hxh with rfl | hpos
  · simp [backstepTransformPointwise, radialEigenPsi_def]
  · have h1 := volterra_radialEigenPsi_subst (K₁ := kernelXX lam) (K₂ := kernelXY lam)
      (sk₁ := scaledKXX) (sk₂ := scaledKXY) (lam := lam) (s := s) hpos
      (fun yh hyh ↦ by
        change (if 0 < xh ∧ 0 ≤ yh then _ else 0) = _
        exact ite_eq_left ⟨hpos, hyh⟩)
      (fun yh hyh ↦ by
        change (if 0 < xh ∧ 0 ≤ yh then _ else 0) = _
        exact ite_eq_left ⟨hpos, hyh⟩)
    have h2 := volterra_radialEigenPsi_subst (K₁ := kernelYX lam) (K₂ := kernelYY lam)
      (sk₁ := scaledKYX) (sk₂ := scaledKYY) (lam := lam) (s := s) hpos
      (fun yh hyh ↦ by
        change (if 0 < xh ∧ 0 ≤ yh then _ else 0) = _
        exact ite_eq_left ⟨hpos, hyh⟩)
      (fun yh hyh ↦ by
        change (if 0 < xh ∧ 0 ≤ yh then _ else 0) = _
        exact ite_eq_left ⟨hpos, hyh⟩)
    rw [backstepTransformPointwise_def, h1, h2, radialEigenPsi_def]
    dsimp only [pEigen1, pEigen2, qEigen1, qEigen2, phiEigen1, phiEigen2]
    ext <;> ring

private def skDerivZ (sk : ℝ → ℝ → ℝ) (z σ : ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry sk) (z, σ) (1, 0)

private def skDerivS (sk : ℝ → ℝ → ℝ) (z σ : ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry sk) (z, σ) (0, 1)

private lemma continuous_skDerivZ {sk : ℝ → ℝ → ℝ} (hsk : ContDiff ℝ 1 (Function.uncurry sk)) :
    Continuous (Function.uncurry (skDerivZ sk)) :=
  (hsk.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_skDerivS {sk : ℝ → ℝ → ℝ} (hsk : ContDiff ℝ 1 (Function.uncurry sk)) :
    Continuous (Function.uncurry (skDerivS sk)) :=
  (hsk.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasDerivAt_sk_z {sk : ℝ → ℝ → ℝ} (hsk : ContDiff ℝ 1 (Function.uncurry sk))
    (z σ : ℝ) : HasDerivAt (fun w ↦ sk w σ) (skDerivZ sk z σ) z := by
  have hc := ((hsk.differentiable one_ne_zero (z, σ)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const σ z))).hasDerivAt
  convert hc using 1 <;> rfl

private lemma hasDerivAt_sk_sigma {sk : ℝ → ℝ → ℝ} (hsk : ContDiff ℝ 1 (Function.uncurry sk))
    (z σ : ℝ) : HasDerivAt (fun t ↦ sk z t) (skDerivS sk z σ) σ := by
  have hc := ((hsk.differentiable one_ne_zero (z, σ)).hasFDerivAt.comp σ
    ((hasFDerivAt_const z σ).prodMk (hasFDerivAt_id σ))).hasDerivAt
  convert hc using 1 <;> rfl

private lemma skDerivZ_scaledKXX (z σ : ℝ) :
    skDerivZ scaledKXX z σ = ∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (polyA n).eval σ :=
  (hasDerivAt_sk_z scaledK_contDiff_one.1 z σ).unique (hasDerivAt_scaledKXX_z z σ)

private lemma skDerivZ_scaledKXY (z σ : ℝ) :
    skDerivZ scaledKXY z σ = ∑' n : ℕ, (n : ℝ) * z ^ (n - 1) * (polyB n).eval σ :=
  (hasDerivAt_sk_z scaledK_contDiff_one.2.1 z σ).unique (hasDerivAt_scaledKXY_z z σ)

private lemma skDerivS_scaledKXX (z σ : ℝ) :
    skDerivS scaledKXX z σ = ∑' n : ℕ, z ^ n * (polyA n).derivative.eval σ :=
  (hasDerivAt_sk_sigma scaledK_contDiff_one.1 z σ).unique (hasDerivAt_scaledKXX_sigma z σ)

private lemma skDerivS_scaledKXY (z σ : ℝ) :
    skDerivS scaledKXY z σ = ∑' n : ℕ, z ^ n * (polyB n).derivative.eval σ :=
  (hasDerivAt_sk_sigma scaledK_contDiff_one.2.1 z σ).unique (hasDerivAt_scaledKXY_sigma z σ)

private lemma continuous_integral01 {F : ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2) :
    Continuous fun x ↦ ∫ σ in (0 : ℝ)..1, F x σ := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact (ContDiff.parametric_integral (𝕜 := ℝ) (f := F) (k := Set.Icc 0 1) isCompact_Icc
    Set.Ioc_subset_Icc_self (by simp) (n := 0) (contDiff_zero.mpr hF)).continuous

private lemma hasDerivAt_integral01 {F F' : ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (hF' : Continuous fun p : ℝ × ℝ ↦ F' p.1 p.2)
    (hderiv : ∀ x σ, HasDerivAt (fun z ↦ F z σ) (F' x σ) x) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ σ in (0 : ℝ)..1, F x σ) (∫ σ in (0 : ℝ)..1, F' x₀ σ) x₀ := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hF'.continuousOn
  have h_bound : ∀ᵐ σ ∂μ, ∀ x ∈ Set.Icc (x₀ - 1) (x₀ + 1), ‖F' x σ‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ x hx
    exact hC (x, σ) ⟨hx, Set.Ioc_subset_Icc_self hσ⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x ↦ (hF.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    ((hF.comp (Continuous.prodMk_right x₀)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
    (hF'.comp (Continuous.prodMk_right x₀)).aestronglyMeasurable
    h_bound (integrable_const C) (Eventually.of_forall fun σ x _ ↦ hderiv x σ)).2

private def qEigen1Integrand (lam s r σ : ℝ) : ℝ :=
  σ * (scaledKXX (lam * r) σ * phiEigen1 s (r * σ) +
    scaledKXY (lam * r) σ * phiEigen2 s (r * σ))

private def qEigen1IntegrandDr (lam s r σ : ℝ) : ℝ :=
  σ * (lam * skDerivZ scaledKXX (lam * r) σ * phiEigen1 s (r * σ) +
    scaledKXX (lam * r) σ * (σ * deriv (phiEigen1 s) (r * σ)) +
    lam * skDerivZ scaledKXY (lam * r) σ * phiEigen2 s (r * σ) +
    scaledKXY (lam * r) σ * (σ * deriv (phiEigen2 s) (r * σ)))

private lemma continuous_qEigen1Integrand (lam s : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ qEigen1Integrand lam s p.1 p.2 := by
  have hk1 := scaledK_contDiff_one.1.continuous
  have hk2 := scaledK_contDiff_one.2.1.continuous
  have hp1 := (contDiff_phiEigen1 s).continuous
  have hp2 := (contDiff_phiEigen2 s).continuous
  have ha1 : Continuous fun p : ℝ × ℝ ↦ (lam * p.1, p.2) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  have ha2 : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2 := continuous_fst.mul continuous_snd
  exact continuous_snd.mul
    (((hk1.comp ha1).mul (hp1.comp ha2)).add ((hk2.comp ha1).mul (hp2.comp ha2)))

private lemma continuous_qEigen1IntegrandDr (lam s : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ qEigen1IntegrandDr lam s p.1 p.2 := by
  have hk1 := scaledK_contDiff_one.1.continuous
  have hk2 := scaledK_contDiff_one.2.1.continuous
  have hkz1 := continuous_skDerivZ scaledK_contDiff_one.1
  have hkz2 := continuous_skDerivZ scaledK_contDiff_one.2.1
  have hp1 := (contDiff_phiEigen1 s).continuous
  have hp2 := (contDiff_phiEigen2 s).continuous
  have hdp1 := (contDiff_phiEigen1 s).continuous_deriv le_rfl
  have hdp2 := (contDiff_phiEigen2 s).continuous_deriv le_rfl
  have ha1 : Continuous fun p : ℝ × ℝ ↦ (lam * p.1, p.2) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  have ha2 : Continuous fun p : ℝ × ℝ ↦ p.1 * p.2 := continuous_fst.mul continuous_snd
  exact continuous_snd.mul
    ((((((continuous_const.mul (hkz1.comp ha1)).mul (hp1.comp ha2)).add
      ((hk1.comp ha1).mul (continuous_snd.mul (hdp1.comp ha2)))).add
      ((continuous_const.mul (hkz2.comp ha1)).mul (hp2.comp ha2))).add
      ((hk2.comp ha1).mul (continuous_snd.mul (hdp2.comp ha2)))))

private lemma hasDerivAt_qEigen1 (lam s r : ℝ) :
    HasDerivAt (qEigen1 lam s)
      (deriv (phiEigen1 s) r - ∫ σ in (0 : ℝ)..1, qEigen1IntegrandDr lam s r σ) r := by
  have hphi1 := ((contDiff_phiEigen1 s).differentiable one_ne_zero r).hasDerivAt
  have hder : ∀ x σ, HasDerivAt (fun z ↦ qEigen1Integrand lam s z σ)
      (qEigen1IntegrandDr lam s x σ) x := fun x σ ↦ by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hk1 : HasDerivAt (fun z ↦ scaledKXX (lam * z) σ)
        (lam * skDerivZ scaledKXX (lam * x) σ) x :=
      ((hasDerivAt_sk_z scaledK_contDiff_one.1 (lam * x) σ).comp x
        (hid.const_mul lam)).congr_deriv (by ring)
    have hk2 : HasDerivAt (fun z ↦ scaledKXY (lam * z) σ)
        (lam * skDerivZ scaledKXY (lam * x) σ) x :=
      ((hasDerivAt_sk_z scaledK_contDiff_one.2.1 (lam * x) σ).comp x
        (hid.const_mul lam)).congr_deriv (by ring)
    have hp1 : HasDerivAt (fun z ↦ phiEigen1 s (z * σ)) (σ * deriv (phiEigen1 s) (x * σ)) x :=
      by
        have h := ((contDiff_phiEigen1 s).differentiable one_ne_zero (x * σ)).hasDerivAt.comp x
          (hid.mul_const σ)
        exact h.congr_deriv (by ring)
    have hp2 : HasDerivAt (fun z ↦ phiEigen2 s (z * σ)) (σ * deriv (phiEigen2 s) (x * σ)) x :=
      by
        have h := ((contDiff_phiEigen2 s).differentiable one_ne_zero (x * σ)).hasDerivAt.comp x
          (hid.mul_const σ)
        exact h.congr_deriv (by ring)
    exact (((hk1.fun_mul hp1).fun_add (hk2.fun_mul hp2)).const_mul σ).congr_deriv
      (by dsimp only [qEigen1IntegrandDr]; ring)
  have hint := hasDerivAt_integral01 (continuous_qEigen1Integrand lam s)
    (continuous_qEigen1IntegrandDr lam s) hder r
  convert hphi1.sub hint using 1
  ext x; simp [qEigen1, qEigen1Integrand]

private lemma contDiff_one_pEigen1 (lam s : ℝ) : ContDiff ℝ 1 (pEigen1 lam s) := by
  let p' : ℝ → ℝ := fun r ↦ Real.exp (lam * r) *
    (lam * qEigen1 lam s r +
      (deriv (phiEigen1 s) r - ∫ σ in (0 : ℝ)..1, qEigen1IntegrandDr lam s r σ))
  have hcont_q : Continuous (qEigen1 lam s) :=
    (contDiff_phiEigen1 s).continuous.sub
      (continuous_integral01 (continuous_qEigen1Integrand lam s))
  have hcont_p' : Continuous p' :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul hcont_q).add
        (((contDiff_phiEigen1 s).continuous_deriv le_rfl).sub
          (continuous_integral01 (continuous_qEigen1IntegrandDr lam s))))
  have hder : ∀ r, HasDerivAt (pEigen1 lam s) (p' r) r := fun r ↦ by
    have hexp : HasDerivAt (fun z ↦ Real.exp (lam * z)) (lam * Real.exp (lam * r)) r :=
      ((Real.hasDerivAt_exp (lam * r)).comp r
        ((hasDerivAt_id r).const_mul lam)).congr_deriv (by ring)
    exact (hexp.fun_mul (hasDerivAt_qEigen1 lam s r)).congr_deriv (by dsimp only [p']; ring)
  refine contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hder r).differentiableAt, ?_⟩
  rwa [show deriv (pEigen1 lam s) = p' from funext fun r ↦ (hder r).deriv]

private lemma pEigen1_ode (lam s r : ℝ) :
    2 * r * deriv (pEigen1 lam s) r + pEigen1 lam s r + pEigen2 lam s r =
      2 * (s + lam) * r * pEigen1 lam s r := by
  have hexp : HasDerivAt (fun z ↦ Real.exp (lam * z)) (lam * Real.exp (lam * r)) r :=
    ((Real.hasDerivAt_exp (lam * r)).comp r
      ((hasDerivAt_id r).const_mul lam)).congr_deriv (by ring)
  have hp_deriv : deriv (pEigen1 lam s) r = Real.exp (lam * r) *
      (lam * qEigen1 lam s r +
        (deriv (phiEigen1 s) r - ∫ σ in (0 : ℝ)..1, qEigen1IntegrandDr lam s r σ)) :=
    ((hexp.fun_mul (hasDerivAt_qEigen1 lam s r)).congr_deriv (by ring)).deriv
  let F : ℝ → ℝ := fun σ ↦
    2 * σ * (1 - σ) * scaledKXX (lam * r) σ * phiEigen1 s (r * σ) -
      2 * σ * (1 + σ) * scaledKXY (lam * r) σ * phiEigen2 s (r * σ)
  let F' : ℝ → ℝ := fun σ ↦
    (2 * (1 - 2 * σ) * scaledKXX (lam * r) σ +
      2 * σ * (1 - σ) * skDerivS scaledKXX (lam * r) σ) * phiEigen1 s (r * σ) +
      2 * σ * (1 - σ) * scaledKXX (lam * r) σ * (r * deriv (phiEigen1 s) (r * σ)) -
    ((2 * (1 + 2 * σ) * scaledKXY (lam * r) σ +
      2 * σ * (1 + σ) * skDerivS scaledKXY (lam * r) σ) * phiEigen2 s (r * σ) +
      2 * σ * (1 + σ) * scaledKXY (lam * r) σ * (r * deriv (phiEigen2 s) (r * σ)))
  have hF_deriv : ∀ σ, HasDerivAt F (F' σ) σ := fun σ ↦ by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 σ := hasDerivAt_id σ
    have hs1 : HasDerivAt (fun t ↦ 2 * t * (1 - t)) (2 * (1 - 2 * σ)) σ :=
      ((hid.const_mul 2).fun_mul ((hasDerivAt_const σ 1).fun_sub hid)).congr_deriv (by ring)
    have hs2 : HasDerivAt (fun t ↦ 2 * t * (1 + t)) (2 * (1 + 2 * σ)) σ :=
      ((hid.const_mul 2).fun_mul ((hasDerivAt_const σ 1).fun_add hid)).congr_deriv (by ring)
    have hk1 := hasDerivAt_sk_sigma scaledK_contDiff_one.1 (lam * r) σ
    have hk2 := hasDerivAt_sk_sigma scaledK_contDiff_one.2.1 (lam * r) σ
    have hp1 : HasDerivAt (fun t ↦ phiEigen1 s (r * t)) (r * deriv (phiEigen1 s) (r * σ)) σ :=
      by
        have h := ((contDiff_phiEigen1 s).differentiable one_ne_zero (r * σ)).hasDerivAt.comp σ
          (hid.const_mul r)
        exact h.congr_deriv (by ring)
    have hp2 : HasDerivAt (fun t ↦ phiEigen2 s (r * t)) (r * deriv (phiEigen2 s) (r * σ)) σ :=
      by
        have h := ((contDiff_phiEigen2 s).differentiable one_ne_zero (r * σ)).hasDerivAt.comp σ
          (hid.const_mul r)
        exact h.congr_deriv (by ring)
    exact (((hs1.fun_mul hk1).fun_mul hp1).fun_sub ((hs2.fun_mul hk2).fun_mul hp2)).congr_deriv
      (by dsimp only [F'])
  have hF'_cont : Continuous F' := by
    have hk1 : Continuous (fun σ ↦ scaledKXX (lam * r) σ) :=
      scaledK_contDiff_one.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hk2 : Continuous (fun σ ↦ scaledKXY (lam * r) σ) :=
      scaledK_contDiff_one.2.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hks1 : Continuous (fun σ ↦ skDerivS scaledKXX (lam * r) σ) :=
      (continuous_skDerivS scaledK_contDiff_one.1).comp (continuous_const.prodMk continuous_id)
    have hks2 : Continuous (fun σ ↦ skDerivS scaledKXY (lam * r) σ) :=
      (continuous_skDerivS scaledK_contDiff_one.2.1).comp (continuous_const.prodMk continuous_id)
    have hp1 : Continuous (fun σ ↦ phiEigen1 s (r * σ)) :=
      (contDiff_phiEigen1 s).continuous.comp (continuous_const.mul continuous_id)
    have hp2 : Continuous (fun σ ↦ phiEigen2 s (r * σ)) :=
      (contDiff_phiEigen2 s).continuous.comp (continuous_const.mul continuous_id)
    have hdp1 : Continuous (fun σ ↦ deriv (phiEigen1 s) (r * σ)) :=
      ((contDiff_phiEigen1 s).continuous_deriv le_rfl).comp (continuous_const.mul continuous_id)
    have hdp2 : Continuous (fun σ ↦ deriv (phiEigen2 s) (r * σ)) :=
      ((contDiff_phiEigen2 s).continuous_deriv le_rfl).comp (continuous_const.mul continuous_id)
    have hc1m : Continuous (fun σ : ℝ ↦ 1 - 2 * σ) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hc1p : Continuous (fun σ : ℝ ↦ 1 + 2 * σ) :=
      continuous_const.add (continuous_const.mul continuous_id)
    have hs1m : Continuous (fun σ : ℝ ↦ 2 * σ * (1 - σ)) :=
      (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
    have hs1p : Continuous (fun σ : ℝ ↦ 2 * σ * (1 + σ)) :=
      (continuous_const.mul continuous_id).mul (continuous_const.add continuous_id)
    exact (((hc1m.const_mul 2 |>.mul hk1).add (hs1m.mul hks1)).mul hp1 |>.add
      ((hs1m.mul hk1).mul ((continuous_const (y := r)).mul hdp1))).sub
      ((((hc1p.const_mul 2 |>.mul hk2).add (hs1p.mul hks2)).mul hp2).add
      ((hs1p.mul hk2).mul ((continuous_const (y := r)).mul hdp2)))
  have hftc : ∫ σ in (0 : ℝ)..1, F' σ = (1 - Real.exp (-2 * lam * r)) * phiEigen2 s r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hF_deriv σ)
      (hF'_cont.intervalIntegrable 0 1)]
    dsimp only [F]
    rw [(scaledK_eval_one (lam * r)).2.1, mul_one, mul_zero,
      show -2 * (lam * r) = -2 * lam * r by ring]
    ring_nf
  let I : ℝ → ℝ := fun σ ↦
    2 * r * qEigen1IntegrandDr lam s r σ +
      σ * (scaledKXX (lam * r) σ * phiEigen1 s (r * σ) +
        scaledKXY (lam * r) σ * phiEigen2 s (r * σ)) +
      Real.exp (-2 * lam * r) * σ * (scaledKYX (lam * r) σ * phiEigen1 s (r * σ) +
        scaledKYY (lam * r) σ * phiEigen2 s (r * σ)) -
      2 * s * r * (σ * (scaledKXX (lam * r) σ * phiEigen1 s (r * σ) +
        scaledKXY (lam * r) σ * phiEigen2 s (r * σ)))
  have hI_ae : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, I σ = -F' σ := fun σ hσ ↦ by
    have hpde := scaledK_pde (lam * r) σ hσ.1.ne'
    rw [← skDerivS_scaledKXX, ← skDerivZ_scaledKXX, ← skDerivS_scaledKXY, ← skDerivZ_scaledKXY]
      at hpde
    have hphi := phiEigen_ode s (r * σ)
    dsimp only [I, F', qEigen1IntegrandDr]
    have hp1_mul : lam * r * skDerivZ scaledKXX (lam * r) σ =
        -(1 - σ) * skDerivS scaledKXX (lam * r) σ + (3 / 2 : ℝ) * scaledKXX (lam * r) σ -
          (scaledKXX (lam * r) σ + scaledKXY (lam * r) σ) / (2 * σ) -
          (Real.exp (-2 * lam * r) / 2) * scaledKYX (lam * r) σ := by
      have hp1 := hpde.1; rw [show -2 * (lam * r) = -2 * lam * r by ring] at hp1; linarith
    have hp2_mul : lam * r * skDerivZ scaledKXY (lam * r) σ =
        (1 + σ) * skDerivS scaledKXY (lam * r) σ + (3 / 2 : ℝ) * scaledKXY (lam * r) σ +
          (scaledKXX (lam * r) σ + scaledKXY (lam * r) σ) / (2 * σ) -
          (Real.exp (-2 * lam * r) / 2) * scaledKYY (lam * r) σ := by
      have hp2 := hpde.2.1; rw [show -2 * (lam * r) = -2 * lam * r by ring] at hp2; linarith
    have hsig1 : 2 * σ * ((scaledKXX (lam * r) σ + scaledKXY (lam * r) σ) / (2 * σ)) =
        scaledKXX (lam * r) σ + scaledKXY (lam * r) σ := by field_simp [hσ.1.ne']
    have hphi1_rw : 2 * r * σ * deriv (phiEigen1 s) (r * σ) =
        2 * s * r * σ * phiEigen1 s (r * σ) - phiEigen1 s (r * σ) - phiEigen2 s (r * σ) := by
      linarith [hphi.1]
    have hphi2_rw : -2 * r * σ * deriv (phiEigen2 s) (r * σ) =
        2 * s * r * σ * phiEigen2 s (r * σ) + phiEigen1 s (r * σ) + phiEigen2 s (r * σ) := by
      linarith [hphi.2]
    linear_combination 2 * σ * phiEigen1 s (r * σ) * hp1_mul +
      2 * σ * phiEigen2 s (r * σ) * hp2_mul +
      scaledKXX (lam * r) σ * hphi1_rw + scaledKXY (lam * r) σ * hphi2_rw +
      (phiEigen2 s (r * σ) - phiEigen1 s (r * σ)) * hsig1
  have hI_int : ∫ σ in (0 : ℝ)..1, I σ = -(1 - Real.exp (-2 * lam * r)) * phiEigen2 s r := by
    rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hI_ae,
      intervalIntegral.integral_neg, hftc]
    ring
  have hI1 : IntervalIntegrable (fun σ ↦ qEigen1IntegrandDr lam s r σ) volume 0 1 :=
    ((continuous_qEigen1IntegrandDr lam s).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hI2 : IntervalIntegrable (fun σ ↦ σ * (scaledKXX (lam * r) σ * phiEigen1 s (r * σ) +
      scaledKXY (lam * r) σ * phiEigen2 s (r * σ))) volume 0 1 :=
    ((continuous_qEigen1Integrand lam s).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hI3 : IntervalIntegrable (fun σ ↦ σ * (scaledKYX (lam * r) σ * phiEigen1 s (r * σ) +
      scaledKYY (lam * r) σ * phiEigen2 s (r * σ))) volume 0 1 := by
    have hk3 : Continuous (fun σ ↦ scaledKYX (lam * r) σ) :=
      scaledK_contDiff_one.2.2.1.continuous.comp (continuous_const.prodMk continuous_id)
    have hk4 : Continuous (fun σ ↦ scaledKYY (lam * r) σ) :=
      scaledK_contDiff_one.2.2.2.continuous.comp (continuous_const.prodMk continuous_id)
    have hp1 : Continuous (fun σ ↦ phiEigen1 s (r * σ)) :=
      (contDiff_phiEigen1 s).continuous.comp (continuous_const.mul continuous_id)
    have hp2 : Continuous (fun σ ↦ phiEigen2 s (r * σ)) :=
      (contDiff_phiEigen2 s).continuous.comp (continuous_const.mul continuous_id)
    exact (continuous_id.mul ((hk3.mul hp1).add (hk4.mul hp2))).intervalIntegrable 0 1
  have hI_split : ∫ σ in (0 : ℝ)..1, I σ =
      2 * r * (∫ σ in (0 : ℝ)..1, qEigen1IntegrandDr lam s r σ) +
        (1 - 2 * s * r) * (phiEigen1 s r - qEigen1 lam s r) +
        Real.exp (-2 * lam * r) * (phiEigen2 s r - qEigen2 lam s r) := by
    have hrew : I = fun σ ↦ (2 * r) * qEigen1IntegrandDr lam s r σ +
        (1 - 2 * s * r) * (σ * (scaledKXX (lam * r) σ * phiEigen1 s (r * σ) +
          scaledKXY (lam * r) σ * phiEigen2 s (r * σ))) +
        Real.exp (-2 * lam * r) * (σ * (scaledKYX (lam * r) σ * phiEigen1 s (r * σ) +
          scaledKYY (lam * r) σ * phiEigen2 s (r * σ))) := by
      ext σ; dsimp only [I]; ring
    rw [hrew, intervalIntegral.integral_add
        ((hI1.const_mul _).add (hI2.const_mul _)) (hI3.const_mul _),
      intervalIntegral.integral_add (hI1.const_mul _) (hI2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    dsimp only [qEigen1, qEigen2]; ring
  have hq_rel :
      2 * r * (deriv (phiEigen1 s) r - ∫ σ in (0 : ℝ)..1, qEigen1IntegrandDr lam s r σ) +
        qEigen1 lam s r + Real.exp (-2 * lam * r) * qEigen2 lam s r -
        2 * s * r * qEigen1 lam s r = 0 := by
    have hphi := (phiEigen_ode s r).1
    linarith [hI_int, hI_split]
  have hexp_mul : Real.exp (lam * r) * Real.exp (-2 * lam * r) = Real.exp (-lam * r) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [pEigen1, pEigen2]
  rw [hp_deriv]
  calc 2 * r * (Real.exp (lam * r) * (lam * qEigen1 lam s r +
        (deriv (phiEigen1 s) r - ∫ σ in (0 : ℝ)..1, qEigen1IntegrandDr lam s r σ))) +
        Real.exp (lam * r) * qEigen1 lam s r + Real.exp (-lam * r) * qEigen2 lam s r
      = Real.exp (lam * r) * (2 * r * (deriv (phiEigen1 s) r -
          ∫ σ in (0 : ℝ)..1, qEigen1IntegrandDr lam s r σ) + qEigen1 lam s r +
          Real.exp (-2 * lam * r) * qEigen2 lam s r - 2 * s * r * qEigen1 lam s r) +
        2 * (s + lam) * r * (Real.exp (lam * r) * qEigen1 lam s r) := by
        rw [← hexp_mul]; ring
    _ = 2 * (s + lam) * r * (Real.exp (lam * r) * qEigen1 lam s r) := by
        rw [hq_rel, mul_zero, zero_add]

private lemma pEigen2_ode (lam s r : ℝ) :
    -2 * r * deriv (pEigen2 lam s) r - pEigen1 lam s r - pEigen2 lam s r =
      2 * (s + lam) * r * pEigen2 lam s r := by
  have h1 := pEigen1_ode (-lam) (-s) r
  have hp2 : pEigen2 lam s = fun y ↦ -pEigen1 (-lam) (-s) y :=
    funext (pEigen2_eq_neg_pEigen1 lam s)
  have hp1 : pEigen1 (-lam) (-s) r = -pEigen2 lam s r := by
    rw [pEigen2_eq_neg_pEigen1, neg_neg]
  have h2 : pEigen2 (-lam) (-s) r = -pEigen1 lam s r := by
    rw [pEigen2_eq_neg_pEigen1, neg_neg, neg_neg]
  have hd2 : deriv (pEigen2 lam s) r = -deriv (pEigen1 (-lam) (-s)) r := by
    rw [hp2]
    exact (((contDiff_one_pEigen1 (-lam) (-s)).differentiable one_ne_zero r).hasDerivAt.neg).deriv
  rw [hp1, h2] at h1
  rw [hd2]
  linarith

/-- Eigenfunction differential equation $A (\mathcal{T}_\lambda \Psi_s) = (s + \lambda)
\mathcal{T}_\lambda \Psi_s$ on $(0, 2]$ (and all $\hat{x} > 0$). -/
theorem riemannSpatialOp_backstepTransformPointwise_radialEigenPsi (lam s : ℝ) {xh : ℝ}
    (hxh : 0 < xh) :
    riemannSpatialOp (backstepTransformPointwise lam (radialEigenPsi s)) xh =
      ((s + lam) * (backstepTransformPointwise lam (radialEigenPsi s) xh).1,
       (s + lam) * (backstepTransformPointwise lam (radialEigenPsi s) xh).2) := by
  have hp1_diff : DifferentiableAt ℝ (pEigen1 lam s) xh :=
    (contDiff_one_pEigen1 lam s).differentiable one_ne_zero xh
  have hp2_eq : pEigen2 lam s = fun y ↦ -pEigen1 (-lam) (-s) y :=
    funext (pEigen2_eq_neg_pEigen1 lam s)
  have hp2_diff : DifferentiableAt ℝ (pEigen2 lam s) xh := by
    rw [hp2_eq]; exact ((contDiff_one_pEigen1 (-lam) (-s)).differentiable one_ne_zero xh).neg
  have hsq_diff := (Real.hasDerivAt_sqrt hxh.ne').differentiableAt
  have hev1 : (fun y ↦ (backstepTransformPointwise lam (radialEigenPsi s) y).1) =ᶠ[𝓝 xh]
      fun y ↦ √y * pEigen1 lam s y := by
    filter_upwards [Ioi_mem_nhds hxh] with y (hy : 0 < y)
    rw [backstepTransformPointwise_radialEigenPsi_eq_pEigen lam s hy.le]
  have hev2 : (fun y ↦ (backstepTransformPointwise lam (radialEigenPsi s) y).2) =ᶠ[𝓝 xh]
      fun y ↦ √y * pEigen2 lam s y := by
    filter_upwards [Ioi_mem_nhds hxh] with y (hy : 0 < y)
    rw [backstepTransformPointwise_radialEigenPsi_eq_pEigen lam s hy.le]
  have hd1 : deriv (fun y ↦ (backstepTransformPointwise lam (radialEigenPsi s) y).1) xh =
      1 / (2 * √xh) * pEigen1 lam s xh + √xh * deriv (pEigen1 lam s) xh := by
    rw [hev1.deriv_eq, deriv_fun_mul hsq_diff hp1_diff, (Real.hasDerivAt_sqrt hxh.ne').deriv]
  have hd2 : deriv (fun y ↦ (backstepTransformPointwise lam (radialEigenPsi s) y).2) xh =
      1 / (2 * √xh) * pEigen2 lam s xh + √xh * deriv (pEigen2 lam s) xh := by
    rw [hev2.deriv_eq, deriv_fun_mul hsq_diff hp2_diff, (Real.hasDerivAt_sqrt hxh.ne').deriv]
  rw [riemannSpatialOp_def, hd1, hd2,
    backstepTransformPointwise_radialEigenPsi_eq_pEigen lam s hxh.le]
  have hsq_pos : 0 < √xh := Real.sqrt_pos.mpr hxh
  have hxh_sq : √xh ^ 2 = xh := Real.sq_sqrt hxh.le
  have hode1 := pEigen1_ode lam s xh
  have hode2 := pEigen2_ode lam s xh
  set p1 := pEigen1 lam s xh
  set p2 := pEigen2 lam s xh
  set dp1 := deriv (pEigen1 lam s) xh
  set dp2 := deriv (pEigen2 lam s) xh
  have h1_frac : 1 / (2 * √xh) * p1 + √xh * dp1 + √xh * p2 / (2 * xh) =
      (2 * xh * dp1 + p1 + p2) / (2 * √xh) := by
    apply mul_right_cancel₀ (b := 2 * √xh) (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)]
    have ha : (1 / (2 * √xh) * p1) * (2 * √xh) = p1 := by
      rw [mul_assoc, one_div, mul_comm p1, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hb : (√xh * p2 / (2 * xh)) * (2 * √xh) = p2 := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination 2 * p2 * hxh_sq
    rw [add_mul, add_mul, ha, hb]
    linear_combination 2 * dp1 * hxh_sq
  have h2_frac : -(1 / (2 * √xh) * p2 + √xh * dp2) - √xh * p1 / (2 * xh) =
      (-2 * xh * dp2 - p1 - p2) / (2 * √xh) := by
    apply mul_right_cancel₀ (b := 2 * √xh) (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)]
    have ha : (1 / (2 * √xh) * p2) * (2 * √xh) = p2 := by
      rw [mul_assoc, one_div, mul_comm p2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hb : (√xh * p1 / (2 * xh)) * (2 * √xh) = p1 := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination 2 * p1 * hxh_sq
    rw [sub_mul, neg_mul, add_mul, ha, hb]
    linear_combination -2 * dp2 * hxh_sq
  ext
  · dsimp only
    calc 1 / (2 * √xh) * p1 + √xh * dp1 + √xh * p2 / (2 * xh)
        = (2 * xh * dp1 + p1 + p2) / (2 * √xh) := h1_frac
      _ = (2 * (s + lam) * xh * p1) / (2 * √xh) := by rw [hode1]
      _ = (s + lam) * (√xh * p1) := by
          rw [div_eq_iff (by positivity)]
          linear_combination -2 * (s + lam) * p1 * hxh_sq
  · dsimp only
    calc -(1 / (2 * √xh) * p2 + √xh * dp2) - √xh * p1 / (2 * xh)
        = (-2 * xh * dp2 - p1 - p2) / (2 * √xh) := h2_frac
      _ = (2 * (s + lam) * xh * p2) / (2 * √xh) := by rw [hode2]
      _ = (s + lam) * (√xh * p2) := by
          rw [div_eq_iff (by positivity)]
          linear_combination -2 * (s + lam) * p2 * hxh_sq

private lemma pEigen_eq_phiEigen (lam s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    pEigen1 lam s r = phiEigen1 (s + lam) r ∧ pEigen2 lam s r = phiEigen2 (s + lam) r := by
  let μ := s + lam
  let uT : ℝ → ℝ := fun y ↦ pEigen1 lam s y - pEigen2 lam s y
  let uR : ℝ → ℝ := fun y ↦ pEigen1 lam s y + pEigen2 lam s y
  let w : ℝ → ℝ := fun y ↦ uT y - Real.besselI 0 (μ * y)
  let z : ℝ → ℝ := fun y ↦ uR y - Real.besselI 1 (μ * y)
  have hp1_c1 := contDiff_one_pEigen1 lam s
  have hp2_eq : pEigen2 lam s = fun y ↦ -pEigen1 (-lam) (-s) y :=
    funext (pEigen2_eq_neg_pEigen1 lam s)
  have hp2_c1 : ContDiff ℝ 1 (pEigen2 lam s) := by
    rw [hp2_eq]; exact (contDiff_one_pEigen1 (-lam) (-s)).neg
  have hb0 : Continuous fun y : ℝ ↦ Real.besselI 0 (μ * y) := by
    simpa using continuous_besselI_mul 0 μ
  have hb1 : Continuous fun y : ℝ ↦ Real.besselI 1 (μ * y) := by
    simpa using continuous_besselI_mul 1 μ
  have hw_cont : Continuous w := (hp1_c1.continuous.sub hp2_c1.continuous).sub hb0
  have hz_cont : Continuous z := (hp1_c1.continuous.add hp2_c1.continuous).sub hb1
  have hw0 : w 0 = 0 := by
    simp [w, uT, pEigen1_zero, pEigen2_zero, Real.besselI_zero]; norm_num
  have hz0 : z 0 = 0 := by
    simp [z, uR, pEigen1_zero, pEigen2_zero, Real.besselI_zero]; norm_num
  have hw_deriv : ∀ y > 0, HasDerivAt w (μ * z y) y := fun y hy ↦ by
    have hd1 := (hp1_c1.differentiable one_ne_zero y).hasDerivAt
    have hd2 := (hp2_c1.differentiable one_ne_zero y).hasDerivAt
    have hdb0 := hasDerivAt_besselI0_mul μ y
    have hode : deriv (pEigen1 lam s) y - deriv (pEigen2 lam s) y = μ * uR y := by
      have h1 := pEigen1_ode lam s y
      have h2 := pEigen2_ode lam s y
      have hmul : 2 * y * (deriv (pEigen1 lam s) y - deriv (pEigen2 lam s) y) =
          2 * y * (μ * uR y) := by
        dsimp only [μ, uR]; linarith
      exact mul_left_cancel₀ (by positivity : 2 * y ≠ 0) hmul
    have huT : HasDerivAt uT (μ * uR y) y := by
      rw [← hode, hd1.deriv, hd2.deriv]; exact hd1.fun_sub hd2
    exact (huT.fun_sub hdb0).congr_deriv (by dsimp only [z]; ring)
  have hz_deriv : ∀ y : ℝ, HasDerivAt (fun t ↦ t * z t) (μ * y * w y) y := fun y ↦ by
    have hd1 := (hp1_c1.differentiable one_ne_zero y).hasDerivAt
    have hd2 := (hp2_c1.differentiable one_ne_zero y).hasDerivAt
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
    have huR_prod : HasDerivAt (fun t ↦ t * uR t) (μ * y * uT y) y := by
      have h := hid.fun_mul (hd1.fun_add hd2)
      have h1 := pEigen1_ode lam s y
      have h2 := pEigen2_ode lam s y
      exact h.congr_deriv (by dsimp only [μ, uR, uT]; linarith)
    have hb_prod : HasDerivAt (fun t ↦ t * Real.besselI 1 (μ * t))
        (μ * y * Real.besselI 0 (μ * y)) y := by
      have h := hid.fun_mul (hasDerivAt_besselI1_mul μ y)
      have hrec : μ * y * Real.besselI 2 (μ * y) =
          μ * y * Real.besselI 0 (μ * y) - 2 * Real.besselI 1 (μ * y) := by
        have h' := Real.two_mul_self_mul_besselI 1 (μ * y); norm_num at h'; linarith
      exact h.congr_deriv (by dsimp only [μ] at hrec ⊢; linarith)
    exact ((huR_prod.fun_sub hb_prod).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp only [z]; ring)).congr_deriv
      (by dsimp only [w]; ring)
  have hw_bnd : ∀ y ≥ 0, |w y| ≤ |μ| * ∫ τ in (0 : ℝ)..y, |z τ| := fun y hy ↦ by
    have heq : w y = ∫ τ in (0 : ℝ)..y, μ * z τ := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy hw_cont.continuousOn
        (fun τ hτ ↦ hw_deriv τ hτ.1) ((continuous_const.mul hz_cont).intervalIntegrable 0 y)
      linarith [hw0]
    rw [heq, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hy).trans ?_
    rw [show (fun τ ↦ ‖μ * z τ‖) = fun τ ↦ |μ| * |z τ| by
        ext τ; rw [Real.norm_eq_abs, abs_mul],
      intervalIntegral.integral_const_mul]
  have hz_bnd : ∀ y ≥ 0, |z y| ≤ |μ| * ∫ τ in (0 : ℝ)..y, |w τ| := fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp [hz0]
    · have heq : y * z y = ∫ τ in (0 : ℝ)..y, μ * τ * w τ := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy_pos.le
          (continuous_id.mul hz_cont).continuousOn (fun τ _ ↦ hz_deriv τ)
          (((continuous_const.mul continuous_id).mul hw_cont).intervalIntegrable 0 y)
        simpa [hw0] using hftc.symm
      have h1 : y * |z y| ≤ ∫ τ in (0 : ℝ)..y, |μ| * y * |w τ| := by
        calc y * |z y| = |y * z y| := by rw [abs_mul, abs_of_pos hy_pos]
          _ = ‖∫ τ in (0 : ℝ)..y, μ * τ * w τ‖ := by rw [heq, Real.norm_eq_abs]
          _ ≤ ∫ τ in (0 : ℝ)..y, ‖μ * τ * w τ‖ :=
              intervalIntegral.norm_integral_le_integral_norm hy_pos.le
          _ ≤ ∫ τ in (0 : ℝ)..y, |μ| * y * |w τ| := by
              refine intervalIntegral.integral_mono_on hy_pos.le
                (((continuous_const.mul continuous_id).mul hw_cont).norm.intervalIntegrable 0 y)
                ((continuous_const.mul hw_cont.abs).intervalIntegrable 0 y) fun τ hτ ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hτ.1]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg μ)) (abs_nonneg _)
      rw [intervalIntegral.integral_const_mul, mul_comm |μ| y, mul_assoc] at h1
      exact le_of_mul_le_mul_left h1 hy_pos
  let S : ℝ → ℝ := fun y ↦ ∫ τ in (0 : ℝ)..y, (|w τ| + |z τ|)
  have hS_cont : Continuous fun y ↦ |w y| + |z y| := hw_cont.abs.add hz_cont.abs
  have hS_deriv : ∀ y, HasDerivAt S (|w y| + |z y|) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hS_cont.intervalIntegrable 0 y)
      (hS_cont.stronglyMeasurableAtFilter _ _) hS_cont.continuousAt
  have hS_nn : ∀ y ≥ 0, 0 ≤ S y := fun y hy ↦
    intervalIntegral.integral_nonneg hy fun τ _ ↦ by positivity
  have hS_gron : ∀ y ≥ 0, |w y| + |z y| ≤ |μ| * S y := fun y hy ↦ by
    have h := add_le_add (hw_bnd y hy) (hz_bnd y hy)
    rw [← mul_add, ← intervalIntegral.integral_add
      (hz_cont.abs.intervalIntegrable 0 y) (hw_cont.abs.intervalIntegrable 0 y)] at h
    dsimp only [S]
    simp_rw [add_comm |z _| |w _|] at h
    exact h
  let E : ℝ → ℝ := fun y ↦ Real.exp (-|μ| * y) * S y
  have hE_cont : Continuous E :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_iff_continuousAt.mpr fun y ↦ (hS_deriv y).continuousAt)
  have hE_deriv : ∀ y, HasDerivAt E (Real.exp (-|μ| * y) * (|w y| + |z y| - |μ| * S y)) y :=
    fun y ↦ by
      have hexp : HasDerivAt (fun t ↦ Real.exp (-|μ| * t)) (-|μ| * Real.exp (-|μ| * y)) y :=
        ((Real.hasDerivAt_exp (-|μ| * y)).comp y
          ((hasDerivAt_id y).const_mul (-|μ|))).congr_deriv (by ring)
      exact (hexp.fun_mul (hS_deriv y)).congr_deriv (by ring)
  have hS_zero : S r = 0 := by
    refine le_antisymm ?_ (hS_nn r hr)
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [S]
    · have hE_le : E r ≤ 0 := by
        by_contra! hE_pos
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope E
          (fun y ↦ Real.exp (-|μ| * y) * (|w y| + |z y| - |μ| * S y)) hr_pos
          hE_cont.continuousOn fun y _ ↦ hE_deriv y
        have hneg : Real.exp (-|μ| * c) * (|w c| + |z c| - |μ| * S c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hS_gron c hc.1.le))
        rw [hslope, show E 0 = 0 by simp [E, S], sub_zero, sub_zero] at hneg
        linarith [div_pos hE_pos hr_pos]
      dsimp only [E] at hE_le
      exact nonpos_of_mul_nonpos_right hE_le (Real.exp_pos _)
  have hwz0 : |w r| + |z r| = 0 :=
    le_antisymm (by simpa [hS_zero] using hS_gron r hr) (by positivity)
  have hw_eq : w r = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (w r), abs_nonneg (z r)])
  have hz_eq : z r = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (w r), abs_nonneg (z r)])
  dsimp only [w, z, uT, uR] at hw_eq hz_eq
  dsimp only [phiEigen1, phiEigen2, μ]
  constructor <;> linarith

/-- Pointwise eigenfunction shift $\mathcal{T}_\lambda \Psi_s(\hat{x}) =
\Psi_{s + \lambda}(\hat{x})$ for all $\hat{x} \ge 0$ (`lem:HS`, `eq:inverse`). -/
theorem backstepTransformPointwise_radialEigenPsi (lam s : ℝ) {xh : ℝ} (hxh : 0 ≤ xh) :
    backstepTransformPointwise lam (radialEigenPsi s) xh = radialEigenPsi (s + lam) xh := by
  rw [backstepTransformPointwise_radialEigenPsi_eq_pEigen lam s hxh,
    (pEigen_eq_phiEigen lam s hxh).1, (pEigen_eq_phiEigen lam s hxh).2, radialEigenPsi_def]
  dsimp only [phiEigen1, phiEigen2]
  ext <;> ring

private def clamp02Bcf (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 2)) : ℝ →ᵇ ℝ where
  toFun x := f (Set.projIcc (0 : ℝ) 2 zero_le_two x)
  continuous_toFun := hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun x ↦ (Set.projIcc (0 : ℝ) 2 zero_le_two x).2
  map_bounded' := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf.abs
    refine ⟨2 * max M 0, fun x y ↦ ?_⟩
    have hx : |f (Set.projIcc (0 : ℝ) 2 zero_le_two x)| ≤ max M 0 :=
      (hM ⟨_, (Set.projIcc 0 2 zero_le_two x).2, rfl⟩).trans (le_max_left _ _)
    have hy : |f (Set.projIcc (0 : ℝ) 2 zero_le_two y)| ≤ max M 0 :=
      (hM ⟨_, (Set.projIcc 0 2 zero_le_two y).2, rfl⟩).trans (le_max_left _ _)
    rw [Real.dist_eq]
    linarith [abs_sub (f (Set.projIcc (0 : ℝ) 2 zero_le_two x))
      (f (Set.projIcc (0 : ℝ) 2 zero_le_two y))]

private lemma clamp02Bcf_ae_eq (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 2)) :
    (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02Bcf f hf) : ℝ → ℝ) =ᵐ[μ02] f := by
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ02) (𝕜 := ℝ)
      (clamp02Bcf f hf), ae_restrict_mem measurableSet_Ioo] with x hcoe hx
  rw [hcoe]
  dsimp only [clamp02Bcf, BoundedContinuousFunction.coe_mk]
  rw [Set.projIcc_of_mem zero_le_two (Set.Ioo_subset_Icc_self hx)]

private lemma continuous_radialEigenPsi (s : ℝ) : Continuous (radialEigenPsi s) := by
  have hb0 : Continuous fun r : ℝ ↦ Real.besselI 0 (s * r) := by
    simpa using continuous_besselI_mul 0 s
  have hb1 : Continuous fun r : ℝ ↦ Real.besselI 1 (s * r) := by
    simpa using continuous_besselI_mul 1 s
  have h1 : Continuous fun r : ℝ ↦ (radialEigenPsi s r).1 := by
    simp only [radialEigenPsi_def]; exact (Real.continuous_sqrt.div_const 2).mul (hb0.add hb1)
  have h2 : Continuous fun r : ℝ ↦ (radialEigenPsi s r).2 := by
    simp only [radialEigenPsi_def]; exact (Real.continuous_sqrt.div_const 2).mul (hb1.sub hb0)
  exact h1.prodMk h2

/-- Radial Bessel eigenfunction $\Psi_s$ embedded into `L2RiemannPair`. -/
def radialEigenPsiLp (s : ℝ) : L2RiemannPair :=
  WithLp.toLp 2
    (BoundedContinuousFunction.toLp 2 μ02 ℝ
      (clamp02Bcf (fun r ↦ (radialEigenPsi s r).1)
        ((continuous_radialEigenPsi s).fst.continuousOn)),
     BoundedContinuousFunction.toLp 2 μ02 ℝ
      (clamp02Bcf (fun r ↦ (radialEigenPsi s r).2)
        ((continuous_radialEigenPsi s).snd.continuousOn)))

theorem radialEigenPsiLp_fst_ae (s : ℝ) :
    ((radialEigenPsiLp s).fst : ℝ → ℝ) =ᵐ[μ02] fun r ↦ (radialEigenPsi s r).1 := by
  dsimp only [radialEigenPsiLp]; exact clamp02Bcf_ae_eq _ _

theorem radialEigenPsiLp_snd_ae (s : ℝ) :
    ((radialEigenPsiLp s).snd : ℝ → ℝ) =ᵐ[μ02] fun r ↦ (radialEigenPsi s r).2 := by
  dsimp only [radialEigenPsiLp]; exact clamp02Bcf_ae_eq _ _

private lemma integrableOn_kernel_mul_psi {xh : ℝ} {K sk f : ℝ → ℝ}
    (_hxh : xh ∈ Set.Ioo (0 : ℝ) 2) (hsk : Continuous sk) (hf : Continuous f)
    (hK : ∀ yh, 0 ≤ yh → K yh = √(yh / xh) / xh * sk (yh / xh)) :
    IntegrableOn (fun yh ↦ K yh * f yh) (Set.Ioo (0 : ℝ) xh) volume := by
  have hk_cont : ContinuousOn K (Set.Icc 0 xh) :=
    (((Real.continuous_sqrt.comp (continuous_id.div_const xh)).div_const xh).mul
      (hsk.comp (continuous_id.div_const xh))).continuousOn.congr fun yh hyh ↦ hK yh hyh.1
  exact ((hk_cont.mul hf.continuousOn).integrableOn_Icc.mono_set
    Set.Ioo_subset_Icc_self).mono_set subset_rfl

private lemma ae_sub_Ioo_mul {xh : ℝ} {K : ℝ → ℝ} {g : L2Riemann} {f : ℝ → ℝ}
    (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) (hg : (g : ℝ → ℝ) =ᵐ[μ02] f) :
    ∀ᵐ yh ∂(volume.restrict (Set.Ioo (0 : ℝ) xh)), K yh * g yh = K yh * f yh := by
  filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hxh.2.le) le_rfl) hg]
    with yh hyh
  rw [hyh]

/-- Eigenfunction intertwining $\mathcal{T}_\lambda \Psi_s = \Psi_{s + \lambda}$ in
`L2RiemannPair`. -/
theorem backstepTransform_radialEigenPsiLp (lam s : ℝ) :
    backstepTransform lam (radialEigenPsiLp s) = radialEigenPsiLp (s + lam) := by
  rw [backstepTransform_apply, expMultCLM_apply, backstepVolterraCLM_apply]
  refine WithLp.ofLp_injective 2 (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
  · have h1 := expScalarMultCLM_ae_eq lam
      ((radialEigenPsiLp s).fst -
        (volterraOpXX lam (radialEigenPsiLp s).fst + volterraOpXY lam (radialEigenPsiLp s).snd))
    have h2 := Lp.coeFn_sub (radialEigenPsiLp s).fst
      (volterraOpXX lam (radialEigenPsiLp s).fst + volterraOpXY lam (radialEigenPsiLp s).snd)
    have h3 := Lp.coeFn_add (volterraOpXX lam (radialEigenPsiLp s).fst)
      (volterraOpXY lam (radialEigenPsiLp s).snd)
    filter_upwards [h1, h2, h3, volterraOpXX_ae_eq lam (radialEigenPsiLp s).fst,
      volterraOpXY_ae_eq lam (radialEigenPsiLp s).snd, radialEigenPsiLp_fst_ae s,
      radialEigenPsiLp_fst_ae (s + lam), ae_restrict_mem measurableSet_Ioo]
      with xh he1 he2 he3 hexx hexy hef het hxh
    have hint1 := integrableOn_kernel_mul_psi (K := kernelXX lam xh)
      (sk := scaledKXX (lam * xh)) hxh
      (scaledK_contDiff_one.1.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_radialEigenPsi s).fst
      fun yh hyh ↦ by
        change (if 0 < xh ∧ 0 ≤ yh then _ else 0) = _
        exact ite_eq_left ⟨hxh.1, hyh⟩
    have hint2 := integrableOn_kernel_mul_psi (K := kernelXY lam xh)
      (sk := scaledKXY (lam * xh)) hxh
      (scaledK_contDiff_one.2.1.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_radialEigenPsi s).snd
      fun yh hyh ↦ by
        change (if 0 < xh ∧ 0 ≤ yh then _ else 0) = _
        exact ite_eq_left ⟨hxh.1, hyh⟩
    change (expScalarMultCLM lam ((radialEigenPsiLp s).fst -
      (volterraOpXX lam (radialEigenPsiLp s).fst +
        volterraOpXY lam (radialEigenPsiLp s).snd)) : ℝ → ℝ) xh =
      ((radialEigenPsiLp (s + lam)).fst : ℝ → ℝ) xh
    rw [he1, he2, Pi.sub_apply, he3, Pi.add_apply, hexx, hexy, hef, het,
      integral_congr_ae (ae_sub_Ioo_mul hxh (radialEigenPsiLp_fst_ae s)),
      integral_congr_ae (ae_sub_Ioo_mul hxh (radialEigenPsiLp_snd_ae s)),
      ← integral_add hint1 hint2, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hxh.1.le]
    simpa [backstepTransformPointwise_def] using
      congrArg Prod.fst (backstepTransformPointwise_radialEigenPsi lam s hxh.1.le)
  · have h1 := expScalarMultCLM_ae_eq (-lam)
      ((radialEigenPsiLp s).snd -
        (volterraOpYX lam (radialEigenPsiLp s).fst + volterraOpYY lam (radialEigenPsiLp s).snd))
    have h2 := Lp.coeFn_sub (radialEigenPsiLp s).snd
      (volterraOpYX lam (radialEigenPsiLp s).fst + volterraOpYY lam (radialEigenPsiLp s).snd)
    have h3 := Lp.coeFn_add (volterraOpYX lam (radialEigenPsiLp s).fst)
      (volterraOpYY lam (radialEigenPsiLp s).snd)
    filter_upwards [h1, h2, h3, volterraOpYX_ae_eq lam (radialEigenPsiLp s).fst,
      volterraOpYY_ae_eq lam (radialEigenPsiLp s).snd, radialEigenPsiLp_snd_ae s,
      radialEigenPsiLp_snd_ae (s + lam), ae_restrict_mem measurableSet_Ioo]
      with xh he1 he2 he3 heyx heyy heg het hxh
    have hint1 := integrableOn_kernel_mul_psi (K := kernelYX lam xh)
      (sk := scaledKYX (lam * xh)) hxh
      (scaledK_contDiff_one.2.2.1.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_radialEigenPsi s).fst
      fun yh hyh ↦ by
        change (if 0 < xh ∧ 0 ≤ yh then _ else 0) = _
        exact ite_eq_left ⟨hxh.1, hyh⟩
    have hint2 := integrableOn_kernel_mul_psi (K := kernelYY lam xh)
      (sk := scaledKYY (lam * xh)) hxh
      (scaledK_contDiff_one.2.2.2.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_radialEigenPsi s).snd
      fun yh hyh ↦ by
        change (if 0 < xh ∧ 0 ≤ yh then _ else 0) = _
        exact ite_eq_left ⟨hxh.1, hyh⟩
    change (expScalarMultCLM (-lam) ((radialEigenPsiLp s).snd -
      (volterraOpYX lam (radialEigenPsiLp s).fst +
        volterraOpYY lam (radialEigenPsiLp s).snd)) : ℝ → ℝ) xh =
      ((radialEigenPsiLp (s + lam)).snd : ℝ → ℝ) xh
    rw [he1, he2, Pi.sub_apply, he3, Pi.add_apply, heyx, heyy, heg, het,
      integral_congr_ae (ae_sub_Ioo_mul hxh (radialEigenPsiLp_fst_ae s)),
      integral_congr_ae (ae_sub_Ioo_mul hxh (radialEigenPsiLp_snd_ae s)),
      ← integral_add hint1 hint2, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hxh.1.le]
    simpa [backstepTransformPointwise_def] using
      congrArg Prod.snd (backstepTransformPointwise_radialEigenPsi lam s hxh.1.le)

end Papers.arxiv_2609_14947
