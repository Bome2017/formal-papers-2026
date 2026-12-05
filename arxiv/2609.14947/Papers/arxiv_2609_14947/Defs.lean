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

public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2609_14947.ChainSpaces

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral Operators, Poincaré Bound, and Pointwise Coordinate Maps

Defines the compact Hilbert–Schmidt Poincaré and weighted impulse integral operators on
$L^2(0, 1)$, the continuous embedding $V \hookrightarrow L^2(0, 1)$ satisfying the Poincaré bound
\eqref{eq:poincare}, and the pointwise coordinate and Riemann transformations.

## Main declarations

- `poincareKernel`, `impulseKernel`, `poincareIntegralOp`, `impulseWeightedOp`,
  `norm_poincareIntegralOp_le_one`, `norm_impulseWeightedOp_le_one`,
  `isCompactOperator_poincareIntegralOp`, `isCompactOperator_impulseWeightedOp`: compact
  Hilbert–Schmidt integral operators for \eqref{eq:wdef} and \eqref{eq:B0inv}.
- `chainVToL2`, `poincare_bound`, `chainVToL2_toChainV`, `chainVToL2_injective`: continuous
  embedding $V \hookrightarrow L^2(0, 1)$ and Poincaré inequality \eqref{eq:poincare}.
- `xhCoord`, `xFromXh`, `riemannXiBarPointwise`, `riemannEtaBarPointwise`,
  `riemannXiBarXhPointwise`, `riemannEtaBarXhPointwise`, `riemannDispXiBarPointwise`,
  `riemannDispEtaBarPointwise`, `targetDispFromRiemann`, `targetCompanionFromRiemann`: pointwise
  coordinate, Riemann, and target displacement recovery maps.

## Source correspondence

- `\label{eq:xhdef}`, `\label{eq:riemanndef}`, `\label{eq:riemanndisp}`,
  `\label{eq:psiomegadef}`: pointwise coordinate and Riemann maps.
- `\label{eq:wdef}`, `\label{eq:poincare}`, `\label{eq:B0inv}`: `impulseWeightedOp`,
  `poincareIntegralOp`, `chainVToL2`, `poincare_bound`.

-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction Interval

namespace Papers.arxiv_2609_14947

private theorem μ01_Ioo_eq_one : μ01 Set.univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

private theorem μ01_ne_top : μ01 Set.univ ≠ ∞ := by
  rw [μ01_Ioo_eq_one]
  exact ENNReal.one_ne_top

/-! ### Poincaré and impulse Hilbert–Schmidt operators (`eq:wdef`, `eq:poincare`, `eq:B0inv`) -/

/-- Integral kernel $K_1(x, s) = \mathbf{1}_{0 < s \land x < s} / \sqrt{s}$ for the Poincaré
lift $f \mapsto \int_x^1 (f(s)/\sqrt{s})\,ds$. -/
@[expose] def poincareKernel (x s : ℝ) : ℝ :=
  if 0 < s ∧ x < s then 1 / √s else 0

/-- Integral kernel $K_2(x, s) = \mathbf{1}_{0 < x \land s < x} / \sqrt{x}$ for the impulse
companion operator $g \mapsto \frac{1}{\sqrt{x}} \int_0^x g(s)\,ds$. -/
@[expose] def impulseKernel (x s : ℝ) : ℝ :=
  if 0 < x ∧ s < x then 1 / √x else 0

/-- Definitional unfolding of `poincareKernel`. -/
theorem poincareKernel_def (x s : ℝ) :
    poincareKernel x s = if 0 < s ∧ x < s then 1 / √s else 0 := rfl

/-- Definitional unfolding of `impulseKernel`. -/
theorem impulseKernel_def (x s : ℝ) :
    impulseKernel x s = if 0 < x ∧ s < x then 1 / √x else 0 := rfl

private theorem measurable_impulseKernel : Measurable (Function.uncurry impulseKernel) := by
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_snd measurable_fst)
  · exact measurable_const.div (Real.continuous_sqrt.measurable.comp measurable_fst)

private theorem measurable_poincareKernel : Measurable (Function.uncurry poincareKernel) := by
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_fst measurable_snd)
  · exact measurable_const.div (Real.continuous_sqrt.measurable.comp measurable_snd)

private theorem lintegral_impulseKernel_sq_eq_one :
    ∫⁻ x, (∫⁻ s, ‖impulseKernel x s‖ₑ ^ (2 : ℝ) ∂μ01) ^ ((2 : ℝ) / 2) ∂μ01 = 1 := by
  have h_inner : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ s, ‖impulseKernel x s‖ₑ ^ (2 : ℝ) ∂μ01 = 1 := fun x hx ↦ by
    have h_eq : ∀ s : ℝ, ‖impulseKernel x s‖ₑ ^ (2 : ℝ) =
        (Set.Iio x).indicator (fun _ ↦ ENNReal.ofReal (1 / x)) s := fun s ↦ by
      by_cases hs : s < x
      · rw [Set.indicator_of_mem hs]
        simp only [impulseKernel, hx.1, hs, and_self, ↓reduceIte, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg x))]
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (one_div_nonneg.mpr (Real.sqrt_nonneg x)),
          div_pow, one_pow, Real.sq_sqrt hx.1.le]
      · rw [Set.indicator_of_notMem hs]
        simp [impulseKernel, hs]
    simp_rw [h_eq]
    rw [lintegral_indicator measurableSet_Iio, setLIntegral_const,
      Measure.restrict_apply measurableSet_Iio]
    have hinter : Set.Iio x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) x := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      constructor
      · rintro ⟨hsx, hs0, _⟩; exact ⟨hs0, hsx⟩
      · rintro ⟨hs0, hsx⟩; exact ⟨hsx, hs0, hsx.trans hx.2⟩
    rw [hinter, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (one_div_nonneg.mpr hx.1.le),
      one_div_mul_cancel hx.1.ne', ENNReal.ofReal_one]
  rw [show ((2 : ℝ) / 2) = 1 by norm_num]
  simp_rw [ENNReal.rpow_one]
  calc ∫⁻ x, ∫⁻ s, ‖impulseKernel x s‖ₑ ^ (2 : ℝ) ∂μ01 ∂μ01
      = ∫⁻ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ ?_)
        simpa using h_inner x hx
    _ = 1 := by
        rw [setLIntegral_const, one_mul, Real.volume_Ioo]
        norm_num

private theorem lintegral_poincareKernel_sq_eq_one :
    ∫⁻ x, (∫⁻ s, ‖poincareKernel x s‖ₑ ^ (2 : ℝ) ∂μ01) ^ ((2 : ℝ) / 2) ∂μ01 = 1 := by
  rw [show ((2 : ℝ) / 2) = 1 by norm_num]
  simp_rw [ENNReal.rpow_one]
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ01) (ν := μ01)
    (f := fun x s ↦ ‖poincareKernel x s‖ₑ ^ (2 : ℝ))
    ((measurable_poincareKernel.eNorm.pow_const (2 : ℝ)).aemeasurable)
  rw [hswap]
  simpa [poincareKernel, impulseKernel] using lintegral_impulseKernel_sq_eq_one

/-- `impulseKernel` is a Hilbert–Schmidt kernel on $L^2(0, 1) \times L^2(0, 1)$. -/
theorem impulseKernel_isHilleTamarkin :
    IsHilleTamarkinKernel μ01 μ01 2 2 impulseKernel := by
  rw [isHilleTamarkinKernel_iff]
  refine ⟨Real.HolderConjugate.two_two, measurable_impulseKernel.aestronglyMeasurable, ?_⟩
  rw [lintegral_impulseKernel_sq_eq_one]
  exact ENNReal.one_lt_top

/-- `poincareKernel` is a Hilbert–Schmidt kernel on $L^2(0, 1) \times L^2(0, 1)$. -/
theorem poincareKernel_isHilleTamarkin :
    IsHilleTamarkinKernel μ01 μ01 2 2 poincareKernel := by
  rw [isHilleTamarkinKernel_iff]
  refine ⟨Real.HolderConjugate.two_two, measurable_poincareKernel.aestronglyMeasurable, ?_⟩
  rw [lintegral_poincareKernel_sq_eq_one]
  exact ENNReal.one_lt_top

private theorem impulseKernel_isRegularKernel : IsRegularKernelLp μ01 2 impulseKernel :=
  isRegularKernelLp_two_of_memLp (isHilleTamarkinKernel_two_iff_memLp.mpr
    impulseKernel_isHilleTamarkin)

private theorem poincareKernel_isRegularKernel : IsRegularKernelLp μ01 2 poincareKernel :=
  isRegularKernelLp_two_of_memLp (isHilleTamarkinKernel_two_iff_memLp.mpr
    poincareKernel_isHilleTamarkin)

/-- Poincaré integral operator $f \mapsto \int_x^1 \frac{f(s)}{\sqrt{s}}\,ds$ on $L^2(0, 1)$. -/
def poincareIntegralOp : L2Chain →L[ℝ] L2Chain :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  regularKernelCLM poincareKernel 2 poincareKernel_isRegularKernel

/-- Weighted impulse companion operator $g \mapsto \frac{1}{\sqrt{x}} \int_0^x g(s)\,ds$ on
$L^2(0, 1)$. -/
def impulseWeightedOp : L2Chain →L[ℝ] L2Chain :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  regularKernelCLM impulseKernel 2 impulseKernel_isRegularKernel

/-- Operator norm bound $\|f \mapsto \int_x^1 (f(s)/\sqrt{s})\,ds\| \le 1$ on $L^2(0, 1)$. -/
theorem norm_poincareIntegralOp_le_one : ‖poincareIntegralOp‖ ≤ 1 := by
  unfold poincareIntegralOp
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine (norm_regularKernelCLM_le poincareKernel_isRegularKernel (C := 1) fun g hg ↦ ?_).trans
    (by norm_num)
  have h := eLpNorm_lintegral_mul_le_hilleTamarkin poincareKernel_isHilleTamarkin hg
  rw [ENNReal.ofReal_ofNat, lintegral_poincareKernel_sq_eq_one, ENNReal.one_rpow, one_mul] at h
  simpa using h

/-- Operator norm bound $\|g \mapsto x^{-1/2} \int_0^x g(s)\,ds\| \le 1$ on $L^2(0, 1)$. -/
theorem norm_impulseWeightedOp_le_one : ‖impulseWeightedOp‖ ≤ 1 := by
  unfold impulseWeightedOp
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine (norm_regularKernelCLM_le impulseKernel_isRegularKernel (C := 1) fun g hg ↦ ?_).trans
    (by norm_num)
  have h := eLpNorm_lintegral_mul_le_hilleTamarkin impulseKernel_isHilleTamarkin hg
  rw [ENNReal.ofReal_ofNat, lintegral_impulseKernel_sq_eq_one, ENNReal.one_rpow, one_mul] at h
  simpa using h

/-- Compactness of `poincareIntegralOp` on $L^2(0, 1)$. -/
theorem isCompactOperator_poincareIntegralOp : IsCompactOperator poincareIntegralOp := by
  unfold poincareIntegralOp
  exact isCompactOperator_regularKernelCLM_two
    (isHilleTamarkinKernel_two_iff_memLp.mpr poincareKernel_isHilleTamarkin)
    poincareKernel_isRegularKernel

/-- Compactness of `impulseWeightedOp` on $L^2(0, 1)$. -/
theorem isCompactOperator_impulseWeightedOp : IsCompactOperator impulseWeightedOp := by
  unfold impulseWeightedOp
  exact isCompactOperator_regularKernelCLM_two
    (isHilleTamarkinKernel_two_iff_memLp.mpr impulseKernel_isHilleTamarkin)
    impulseKernel_isRegularKernel

/-- Pointwise Poincaré integral $\int_{(x, 1]} \frac{f(s)}{\sqrt{s}}\,ds$. -/
@[expose] def poincareIntegralVal (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Set.Ioc x 1, f s / √s

/-- Pointwise impulse companion $\frac{1}{\sqrt{x}} \int_0^x g(s)\,ds$ for $x > 0$. -/
@[expose] def impulseWeightedVal (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then (1 / √x) * ∫ s in Set.Ioo 0 x, g s else 0

/-- Almost-everywhere formula for `poincareIntegralOp`. -/
theorem poincareIntegralOp_ae_eq (f : L2Chain) :
    (poincareIntegralOp f : ℝ → ℝ) =ᵐ[μ01] poincareIntegralVal f := by
  unfold poincareIntegralOp
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  filter_upwards [coeFn_regularKernelCLM poincareKernel_isRegularKernel f,
    ae_restrict_mem measurableSet_Ioo] with x hcoe hx
  rw [hcoe]
  simp only [poincareIntegralVal]
  have hmul : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      poincareKernel x s * f s = (Set.Ioc x 1).indicator (fun t ↦ f t / √t) s := fun s hs ↦ by
    by_cases hxs : x < s
    · simp [poincareKernel, hs.1, hxs, hs.2.le, div_eq_mul_inv, mul_comm]
    · simp [poincareKernel, hxs]
  rw [setIntegral_congr_fun measurableSet_Ioo hmul, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Set.Ioc x 1 ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo x 1 := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, ⟨lt_trans hx.1 h1, h2⟩⟩
  rw [hinter, ← integral_Ioc_eq_integral_Ioo]

/-- Almost-everywhere formula for `impulseWeightedOp`. -/
theorem impulseWeightedOp_ae_eq (g : L2Chain) :
    (impulseWeightedOp g : ℝ → ℝ) =ᵐ[μ01] impulseWeightedVal g := by
  unfold impulseWeightedOp
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  filter_upwards [coeFn_regularKernelCLM impulseKernel_isRegularKernel g,
    ae_restrict_mem measurableSet_Ioo] with x hcoe hx
  rw [hcoe]
  simp only [impulseWeightedVal, hx.1, ↓reduceIte]
  have hmul : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      impulseKernel x s * g s =
        (Set.Ioo 0 x).indicator (fun t ↦ (1 / √x) * g t) s := fun s hs ↦ by
    by_cases hsx : s < x
    · simp [impulseKernel, hx.1, hsx, hs.1]
    · simp [impulseKernel, hsx, Set.mem_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo hmul, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Set.Ioo 0 x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 x :=
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hx.2.le)
  rw [hinter, ← integral_const_mul]

/-- Pointwise Cauchy–Schwarz bound $|\int_0^x g(s)\,ds| \le \sqrt{x}\,\|g\|_{L^2(0,1)}$. -/
theorem abs_integral_L2Chain_Ioo_le (g : L2Chain) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |∫ s in Set.Ioo 0 x, g s| ≤ √x * ‖g‖ := by
  have hμx : μ01 (Set.Ioo 0 x) ≠ ∞ :=
    ne_top_of_le_ne_top μ01_ne_top (measure_mono (Set.subset_univ _))
  let indLp : L2Chain := indicatorConstLp (2 : ℝ≥0∞) (measurableSet_Ioo (α := ℝ)) hμx (1 : ℝ)
  have hcoe : (indLp : ℝ → ℝ) =ᵐ[μ01] (Set.Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := measurableSet_Ioo) (hμs := hμx) (c := (1 : ℝ))
  have hinner : ⟪indLp, g⟫_ℝ = ∫ s in Set.Ioo 0 x, g s := by
    rw [MeasureTheory.L2.inner_def]
    have h_ae : (fun s ↦ ⟪indLp s, g s⟫_ℝ) =ᵐ[μ01]
        (Set.Ioo 0 x).indicator (g : ℝ → ℝ) := by
      filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioo] with s hs _
      rw [hs, real_inner_eq_re_inner, RCLike.re_to_real]
      by_cases hmemx : s ∈ Set.Ioo 0 x <;> simp [hmemx]
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hx1)]
  have hcs := abs_real_inner_le_norm indLp g
  rw [hinner] at hcs
  have hnorm_ind : ‖indLp‖ = √x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg x)).mp ?_
    rw [Real.sq_sqrt hx0, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have h_ae : (fun s ↦ ⟪indLp s, indLp s⟫_ℝ) =ᵐ[μ01]
        (Set.Ioo 0 x).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hcoe] with s hs
      rw [hs, real_inner_eq_re_inner, RCLike.re_to_real]
      by_cases hmemx : s ∈ Set.Ioo 0 x <;> simp [hmemx]
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hx1), setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hx0]
  rwa [hnorm_ind] at hcs

/-- Pointwise bound $|w(x)| \le \|g\|_{L^2(0, 1)}$ for the impulse companion \eqref{eq:wdef}. -/
theorem abs_impulseWeightedVal_le (g : L2Chain) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    |impulseWeightedVal g x| ≤ ‖g‖ := by
  simp only [impulseWeightedVal, hx.1, ↓reduceIte, abs_mul, abs_div, abs_one,
    abs_of_nonneg (Real.sqrt_nonneg x)]
  have hle := abs_integral_L2Chain_Ioo_le g hx.1.le hx.2
  calc (1 / √x) * |∫ s in Set.Ioo 0 x, g s|
      ≤ (1 / √x) * (√x * ‖g‖) := by gcongr
    _ = ‖g‖ := by
        have hsqrt : √x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
        field_simp [hsqrt]

/-- Trolley impulse bound $|\int_0^1 g(s)\,ds| \le \|g\|_{L^2(0, 1)}$. -/
theorem abs_integral_L2Chain_Ioo_one_le (g : L2Chain) :
    |∫ s in Set.Ioo 0 1, g s| ≤ ‖g‖ := by
  simpa using abs_integral_L2Chain_Ioo_le g zero_le_one le_rfl

/-- Embedding $V \to L^2(0, 1)$ sending $u$ to $u(1) - \int_x^1 (f(s)/\sqrt{s})\,ds$ where
$f = \sqrt{x}\,u_x$. -/
def chainVToL2 (c₀ : ℝ) (hc₀ : 0 < c₀) : ChainV c₀ hc₀ →L[ℝ] L2Chain :=
  let constL2 : ℝ →L[ℝ] L2Chain :=
    { toFun := fun a ↦ BoundedContinuousFunction.toLp 2 μ01 ℝ (BoundedContinuousFunction.const ℝ a)
      map_add' := fun a b ↦ by
        change BoundedContinuousFunction.toLp 2 μ01 ℝ (BoundedContinuousFunction.const ℝ (a + b)) =
          BoundedContinuousFunction.toLp 2 μ01 ℝ (BoundedContinuousFunction.const ℝ a) +
            BoundedContinuousFunction.toLp 2 μ01 ℝ (BoundedContinuousFunction.const ℝ b)
        rw [← map_add]; rfl
      map_smul' := fun r a ↦ by
        change BoundedContinuousFunction.toLp 2 μ01 ℝ (BoundedContinuousFunction.const ℝ (r * a)) =
          r • BoundedContinuousFunction.toLp 2 μ01 ℝ (BoundedContinuousFunction.const ℝ a)
        rw [← map_smul]; rfl
      cont := by
        have hconst : Continuous (fun a : ℝ ↦ BoundedContinuousFunction.const ℝ a) :=
          Metric.continuous_iff.mpr fun a ε hε ↦ ⟨ε, hε, fun b hb ↦ by
            rw [dist_eq_norm]
            have hsub : BoundedContinuousFunction.const ℝ b - BoundedContinuousFunction.const ℝ a =
                BoundedContinuousFunction.const ℝ (b - a) := rfl
            rw [hsub]
            refine ((BoundedContinuousFunction.norm_le (abs_nonneg (b - a))).mpr fun _ ↦ by
              simp [BoundedContinuousFunction.const_apply]).trans_lt ?_
            simpa [Real.dist_eq] using hb⟩
        exact (BoundedContinuousFunction.toLp 2 μ01 ℝ).continuous.comp hconst }
  constL2.comp (chainVTrace c₀ hc₀) - poincareIntegralOp.comp (chainVGrad c₀ hc₀)

/-- Formula for `chainVToL2` in terms of `chainVTrace` and `poincareIntegralOp`. -/
theorem chainVToL2_apply (c₀ : ℝ) (hc₀ : 0 < c₀) (u : ChainV c₀ hc₀) :
    chainVToL2 c₀ hc₀ u =
      BoundedContinuousFunction.toLp 2 μ01 ℝ
          (BoundedContinuousFunction.const ℝ (chainVTrace c₀ hc₀ u)) -
        poincareIntegralOp (chainVGrad c₀ hc₀ u) := by
  unfold chainVToL2
  rfl

/-- Almost-everywhere evaluation of `chainVToL2 u`. -/
theorem chainVToL2_ae_eq (c₀ : ℝ) (hc₀ : 0 < c₀) (u : ChainV c₀ hc₀) :
    (chainVToL2 c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ chainVTrace c₀ hc₀ u - poincareIntegralVal (chainVGrad c₀ hc₀ u) x := by
  rw [chainVToL2_apply]
  filter_upwards [Lp.coeFn_sub
      (BoundedContinuousFunction.toLp 2 μ01 ℝ
        (BoundedContinuousFunction.const ℝ (chainVTrace c₀ hc₀ u)))
      (poincareIntegralOp (chainVGrad c₀ hc₀ u)),
    BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ01) (𝕜 := ℝ)
      (BoundedContinuousFunction.const ℝ (chainVTrace c₀ hc₀ u)),
    poincareIntegralOp_ae_eq (chainVGrad c₀ hc₀ u)] with x hsub hconst hpoin
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hconst, BoundedContinuousFunction.const_apply, hpoin]

/-- Poincaré inequality \eqref{eq:poincare}:
$\|u\|_{L^2}^2 \le 2 u(1)^2 + 2 \|\sqrt{x}\,u_x\|_{L^2}^2$. -/
theorem poincare_bound (c₀ : ℝ) (hc₀ : 0 < c₀) (u : ChainV c₀ hc₀) :
    ‖chainVToL2 c₀ hc₀ u‖ ^ 2 ≤
      2 * (chainVTrace c₀ hc₀ u) ^ 2 + 2 * ‖chainVGrad c₀ hc₀ u‖ ^ 2 := by
  let c := BoundedContinuousFunction.toLp 2 μ01 ℝ
    (BoundedContinuousFunction.const ℝ (chainVTrace c₀ hc₀ u))
  have hc_norm : ‖c‖ ≤ |chainVTrace c₀ hc₀ u| := by
    refine norm_toLp_le_sup_Ioo (abs_nonneg _) fun x _ ↦ ?_
    simp [BoundedContinuousFunction.const_apply]
  have hp_norm : ‖poincareIntegralOp (chainVGrad c₀ hc₀ u)‖ ≤ ‖chainVGrad c₀ hc₀ u‖ := by
    calc ‖poincareIntegralOp (chainVGrad c₀ hc₀ u)‖
        ≤ ‖poincareIntegralOp‖ * ‖chainVGrad c₀ hc₀ u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖chainVGrad c₀ hc₀ u‖ := by gcongr; exact norm_poincareIntegralOp_le_one
      _ = ‖chainVGrad c₀ hc₀ u‖ := one_mul _
  have hnorm : ‖chainVToL2 c₀ hc₀ u‖ ≤ |chainVTrace c₀ hc₀ u| + ‖chainVGrad c₀ hc₀ u‖ := by
    rw [chainVToL2_apply]
    exact (norm_sub_le _ _).trans (add_le_add hc_norm hp_norm)
  have hsq : ‖chainVToL2 c₀ hc₀ u‖ ^ 2 ≤
      (|chainVTrace c₀ hc₀ u| + ‖chainVGrad c₀ hc₀ u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [sq_abs (chainVTrace c₀ hc₀ u),
    sq_nonneg (|chainVTrace c₀ hc₀ u| - ‖chainVGrad c₀ hc₀ u‖)]

/-- On the dense smooth subspace $C^\infty[0, 1]$, `chainVToL2` agrees a.e. with $\varphi$. -/
theorem chainVToL2_toChainV (c₀ : ℝ) (hc₀ : 0 < c₀) (φ : ChainPreV c₀ hc₀) :
    (chainVToL2 c₀ hc₀ (toChainV c₀ hc₀ φ) : ℝ → ℝ) =ᵐ[μ01] φ.eval := by
  obtain ⟨F, hF, hEq⟩ := φ.exists_smooth
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hFcont : Continuous (deriv F) := hF.continuous_deriv (by simp)
  filter_upwards [chainVToL2_ae_eq c₀ hc₀ (toChainV c₀ hc₀ φ),
    ae_restrict_mem measurableSet_Ioo] with x hx hx01
  rw [hx, chainVTrace_toChainV]
  have h_ae : (fun s ↦ (chainVGrad c₀ hc₀ (toChainV c₀ hc₀ φ) s) / √s) =ᵐ[
      volume.restrict (Set.Ioo x 1)] deriv F := by
    have hsub : volume.restrict (Set.Ioo x 1) ≤ μ01 :=
      Measure.restrict_mono (Set.Ioo_subset_Ioo_left hx01.1.le) le_rfl
    filter_upwards [ae_mono hsub (chainVGrad_toChainV_ae c₀ hc₀ φ),
      ae_restrict_mem measurableSet_Ioo] with s hs hsm
    rw [hs, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (lt_trans hx01.1 hsm.1)).ne',
      φ.chainPreVDeriv_eq_deriv hFd hEq
        (Set.Ioo_subset_Icc_self ⟨lt_trans hx01.1 hsm.1, hsm.2⟩)]
  have hpoin : poincareIntegralVal (chainVGrad c₀ hc₀ (toChainV c₀ hc₀ φ)) x =
      φ.eval 1 - φ.eval x := by
    rw [poincareIntegralVal, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp h_ae),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx01.2.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (hFd y).hasDerivAt) (hFcont.intervalIntegrable x 1),
      hEq 1 (Set.right_mem_Icc.mpr zero_le_one), hEq x (Set.Ioo_subset_Icc_self hx01)]
  rw [hpoin]
  ring

private theorem integrableOn_div_sqrt_Ioc (f : L2Chain) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s ↦ f s / √s) (Set.Ioc x 1) volume := by
  have hf1 : IntegrableOn (f : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp f).integrable (by norm_num)
  have hf_ioc : IntegrableOn (f : ℝ → ℝ) (Set.Ioc x 1) volume :=
    (hf1.mono_set (Set.Ioo_subset_Ioo_left hx.le)).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hbd : ∀ᵐ s ∂(volume.restrict (Set.Ioc x 1)), ‖f s / √s‖ ≤ (1 / √x) * ‖f s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hpos : 0 < √s := Real.sqrt_pos.mpr (lt_trans hx hs.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv, one_div,
      mul_comm]
    have hsqrt : √x ≤ √s := Real.sqrt_le_sqrt hs.1.le
    gcongr
  have h_eq : (fun s ↦ f s / √s) = fun s ↦ f s * (√s)⁻¹ := by ext s; rw [div_eq_mul_inv]
  rw [h_eq]
  exact (hf_ioc.norm.const_mul (1 / √x)).mono'
    (hf_ioc.aestronglyMeasurable.mul Real.continuous_sqrt.measurable.inv.aestronglyMeasurable)
    (by
      filter_upwards [hbd] with s hs
      simpa [div_eq_mul_inv, Real.norm_eq_abs] using hs)

private theorem continuousOn_poincareIntegralVal (f : L2Chain) :
    ContinuousOn (poincareIntegralVal f) (Set.Ioc (0 : ℝ) 1) := by
  intro x hx
  have hδ : 0 < x / 2 := half_pos hx.1
  have hδ1 : x / 2 ≤ 1 := by linarith [hx.1, hx.2]
  have hf_int : IntegrableOn (fun s ↦ f s / √s) (Set.Ioc (x / 2) 1) volume :=
    integrableOn_div_sqrt_Ioc f hδ
  have h_eq : ∀ y ∈ Set.Ioc (x / 2) 1, poincareIntegralVal f y =
      poincareIntegralVal f (x / 2) - ∫ s in (x / 2)..y, f s / √s := fun y hy ↦ by
    have hsplit : ∫ s in Set.Ioc (x / 2) 1, f s / √s =
        (∫ s in Set.Ioc (x / 2) y, f s / √s) + ∫ s in Set.Ioc y 1, f s / √s := by
      have hdisj : Disjoint (Set.Ioc (x / 2) y) (Set.Ioc y 1) := by
        rw [Set.disjoint_iff]; intro s ⟨hs1, hs2⟩; linarith [hs1.2, hs2.1]
      have hunion : Set.Ioc (x / 2) y ∪ Set.Ioc y 1 = Set.Ioc (x / 2) 1 :=
        Set.Ioc_union_Ioc_eq_Ioc hy.1.le hy.2
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
        (hf_int.mono_set (Set.Ioc_subset_Ioc_right hy.2))
        (hf_int.mono_set (Set.Ioc_subset_Ioc_left hy.1.le))]
    rw [poincareIntegralVal, poincareIntegralVal, intervalIntegral.integral_of_le hy.1.le]
    linarith
  have hcont_int : ContinuousOn
      (fun y ↦ poincareIntegralVal f (x / 2) - ∫ s in (x / 2)..y, f s / √s)
      (Set.Icc (x / 2) 1) := by
    refine continuousOn_const.sub ?_
    have hint : IntervalIntegrable (fun s ↦ f s / √s) volume (x / 2) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ1).mpr hf_int
    have hc := intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [Set.uIcc_of_le hδ1]; exact ⟨le_rfl, hδ1⟩)
    simpa [Set.uIcc_of_le hδ1] using hc
  have hnhds : Set.Ioc (x / 2) 1 ∈ 𝓝[Set.Ioc (0 : ℝ) 1] x :=
    mem_nhdsWithin.mpr ⟨Set.Ioi (x / 2), isOpen_Ioi, by simp [hx.1],
      fun y ⟨hy_ioi, hy_ioc⟩ ↦ ⟨hy_ioi, hy_ioc.2⟩⟩
  have hcont_y : ContinuousWithinAt
      (fun y ↦ poincareIntegralVal f (x / 2) - ∫ s in (x / 2)..y, f s / √s)
      (Set.Ioc (x / 2) 1) x :=
    (hcont_int x ⟨by linarith [hx.1], hx.2⟩).mono Set.Ioc_subset_Icc_self
  have hcont_z : ContinuousWithinAt
      (fun y ↦ poincareIntegralVal f (x / 2) - ∫ s in (x / 2)..y, f s / √s)
      (Set.Ioc (0 : ℝ) 1) x :=
    hcont_y.mono_left (nhdsWithin_le_of_mem hnhds)
  exact hcont_z.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds h_eq)
    (h_eq x ⟨by linarith [hx.1], hx.2⟩)

private theorem l2Chain_eq_zero_of_poincareIntegralVal_eq_zero {f : L2Chain}
    (hzero : ∀ x ∈ Set.Ioc (0 : ℝ) 1, poincareIntegralVal f x = 0) :
    f = 0 := by
  have hloc : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo δ 1)] 0 := by
    intro δ hδ
    let h₀ : ℝ → ℝ := (Set.Ioc δ 1).indicator fun s ↦ f s / √s
    have hh₀_int : Integrable h₀ volume := by
      have hint : IntegrableOn (fun s ↦ f s / √s) (Set.Ioc δ 1) volume :=
        integrableOn_div_sqrt_Ioc f hδ.1
      exact (integrable_indicator_iff measurableSet_Ioc).mpr hint
    let h : ℝ → ℝ := hh₀_int.aestronglyMeasurable.mk h₀
    have hh_ae : h₀ =ᵐ[volume] h := hh₀_int.aestronglyMeasurable.ae_eq_mk
    have hh_meas : Measurable h := hh₀_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hh_int : Integrable h volume := hh₀_int.congr hh_ae
    have h_ioc_zero : ∀ a b : ℝ, a < b → ∫ s in Set.Ioc a b, h s = 0 := by
      intro a b hab
      rw [setIntegral_congr_ae measurableSet_Ioc (hh_ae.symm.mono fun s hs _ ↦ hs)]
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm, Set.Ioc_inter_Ioc]
      set u := max δ a
      set v := min 1 b
      by_cases huv : u < v
      · have hu_mem : u ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le hδ.1 (le_max_left _ _), (huv.trans_le (min_le_left _ _)).le⟩
        have hv_mem : v ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨lt_trans hu_mem.1 huv, min_le_left _ _⟩
        have hdisj : Disjoint (Set.Ioc u v) (Set.Ioc v 1) := by
          rw [Set.disjoint_iff]; intro s ⟨hs1, hs2⟩; linarith [hs1.2, hs2.1]
        have hunion : Set.Ioc u v ∪ Set.Ioc v 1 = Set.Ioc u 1 :=
          Set.Ioc_union_Ioc_eq_Ioc huv.le hv_mem.2
        have hint_u : IntegrableOn (fun s ↦ f s / √s) (Set.Ioc u 1) volume :=
          integrableOn_div_sqrt_Ioc f hu_mem.1
        have hadd := setIntegral_union hdisj measurableSet_Ioc
          (hint_u.mono_set (Set.Ioc_subset_Ioc_right hv_mem.2))
          (hint_u.mono_set (Set.Ioc_subset_Ioc_left huv.le))
        rw [hunion] at hadd
        have hu0 : ∫ s in Set.Ioc u 1, f s / √s = 0 := hzero u hu_mem
        have hv0 : ∫ s in Set.Ioc v 1, f s / √s = 0 := hzero v hv_mem
        linarith
      · rw [Set.Ioc_eq_empty huv, setIntegral_empty]
    let hPos : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (max (h s) 0)
    let hNeg : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (max (-h s) 0)
    have hmPos : Measurable hPos := ENNReal.measurable_ofReal.comp (hh_meas.max measurable_const)
    have hmNeg : Measurable hNeg :=
      ENNReal.measurable_ofReal.comp (hh_meas.neg.max measurable_const)
    let μPos : Measure ℝ := volume.withDensity hPos
    let μNeg : Measure ℝ := volume.withDensity hNeg
    have hPos_int : Integrable (fun s ↦ max (h s) 0) volume := hh_int.pos_part
    have hNeg_int : Integrable (fun s ↦ max (-h s) 0) volume := hh_int.neg_part
    have hPos_fin : ∫⁻ s, hPos s < ∞ := by
      calc ∫⁻ s, hPos s ≤ ∫⁻ s, ‖h s‖ₑ := lintegral_mono fun s ↦ by
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
        _ < ∞ := hh_int.hasFiniteIntegral
    have hNeg_fin : ∫⁻ s, hNeg s < ∞ := by
      calc ∫⁻ s, hNeg s ≤ ∫⁻ s, ‖h s‖ₑ := lintegral_mono fun s ↦ by
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
        _ < ∞ := hh_int.hasFiniteIntegral
    have _ : IsFiniteMeasure μPos :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hPos_fin⟩
    have _ : IsFiniteMeasure μNeg :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hNeg_fin⟩
    have hμ_eq : μPos = μNeg := by
      refine Measure.ext_of_Ioc μPos μNeg fun a b hab ↦ ?_
      rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc]
      have h_int_pos : (∫⁻ s in Set.Ioc a b, hPos s) =
          ENNReal.ofReal (∫ s in Set.Ioc a b, max (h s) 0) :=
        (ofReal_integral_eq_lintegral_ofReal hPos_int.integrableOn
          (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
      have h_int_neg : (∫⁻ s in Set.Ioc a b, hNeg s) =
          ENNReal.ofReal (∫ s in Set.Ioc a b, max (-h s) 0) :=
        (ofReal_integral_eq_lintegral_ofReal hNeg_int.integrableOn
          (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
      rw [h_int_pos, h_int_neg]
      have hsub : ∫ s in Set.Ioc a b, max (h s) 0 - max (-h s) 0 = ∫ s in Set.Ioc a b, h s :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ max_zero_sub_max_neg_zero_eq_self _
      have heq_int : ∫ s in Set.Ioc a b, max (h s) 0 = ∫ s in Set.Ioc a b, max (-h s) 0 := by
        linarith [integral_sub (μ := volume.restrict (Set.Ioc a b))
          (hPos_int.integrableOn (s := Set.Ioc a b))
          (hNeg_int.integrableOn (s := Set.Ioc a b)), hsub, h_ioc_zero a b hab]
      rw [heq_int]
    have hm_pos_set : MeasurableSet {s : ℝ | 0 < h s} := measurableSet_lt measurable_const hh_meas
    have hm_neg_set : MeasurableSet {s : ℝ | h s < 0} := measurableSet_lt hh_meas measurable_const
    have hμPos_zero : ∫⁻ s in {s : ℝ | 0 < h s}, hPos s = 0 := by
      have hEq := congrArg (fun ν : Measure ℝ ↦ ν {s : ℝ | 0 < h s}) hμ_eq
      rw [withDensity_apply _ hm_pos_set, withDensity_apply _ hm_pos_set] at hEq
      have hNeg0 : ∫⁻ s in {s : ℝ | 0 < h s}, hNeg s = 0 := by
        rw [setLIntegral_congr_fun (g := fun _ ↦ (0 : ℝ≥0∞)) hm_pos_set (fun s hs ↦ by
          have hs' : 0 < h s := Set.mem_ofPred.mp hs
          dsimp [hNeg]
          rw [max_eq_right (by linarith : -h s ≤ 0), ENNReal.ofReal_zero])]
        exact lintegral_zero
      exact hEq.trans hNeg0
    have hμNeg_zero : ∫⁻ s in {s : ℝ | h s < 0}, hNeg s = 0 := by
      have hEq := congrArg (fun ν : Measure ℝ ↦ ν {s : ℝ | h s < 0}) hμ_eq
      rw [withDensity_apply _ hm_neg_set, withDensity_apply _ hm_neg_set] at hEq
      have hPos0 : ∫⁻ s in {s : ℝ | h s < 0}, hPos s = 0 := by
        rw [setLIntegral_congr_fun (g := fun _ ↦ (0 : ℝ≥0∞)) hm_neg_set (fun s hs ↦ by
          have hs' : h s < 0 := Set.mem_ofPred.mp hs
          dsimp [hPos]
          rw [max_eq_right hs'.le, ENNReal.ofReal_zero])]
        exact lintegral_zero
      exact hEq.symm.trans hPos0
    have h_ae_le : h ≤ᵐ[volume] 0 := by
      have hae1 := (lintegral_eq_zero_iff' (hmPos.aemeasurable.restrict)).mp hμPos_zero
      filter_upwards [(ae_restrict_iff' hm_pos_set).mp hae1] with s hs
      change h s ≤ 0
      by_contra hgt
      push Not at hgt
      have h0 : hPos s = 0 := by simpa using hs hgt
      simp only [hPos, ENNReal.ofReal_eq_zero] at h0
      linarith [le_max_left (h s) 0]
    have h_ae_ge : 0 ≤ᵐ[volume] h := by
      have hae2 := (lintegral_eq_zero_iff' (hmNeg.aemeasurable.restrict)).mp hμNeg_zero
      filter_upwards [(ae_restrict_iff' hm_neg_set).mp hae2] with s hs
      change 0 ≤ h s
      by_contra hlt
      push Not at hlt
      have h0 : hNeg s = 0 := by simpa using hs hlt
      simp only [hNeg, ENNReal.ofReal_eq_zero] at h0
      linarith [le_max_left (-h s) 0]
    have hh_zero : h =ᵐ[volume] 0 := h_ae_le.antisymm h_ae_ge
    have hh₀_zero : h₀ =ᵐ[volume] 0 := hh_ae.trans hh_zero
    filter_upwards [ae_restrict_of_ae hh₀_zero, ae_restrict_mem measurableSet_Ioo] with s hs hsm
    have hs_mem : s ∈ Set.Ioc δ 1 := Set.Ioo_subset_Ioc_self hsm
    simp only [h₀, Set.indicator_of_mem hs_mem, Pi.zero_apply] at hs
    have hsqrt_ne : √s ≠ 0 := (Real.sqrt_pos.mpr (lt_trans hδ.1 hsm.1)).ne'
    exact (div_eq_zero_iff.mp hs).resolve_right hsqrt_ne
  have hiUnion : Set.Ioo (0 : ℝ) 1 = ⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) 1 := by
    ext x
    simp only [Set.mem_Ioo, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx.1
      refine ⟨n, lt_of_le_of_lt ?_ hn, hx.2⟩
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rintro ⟨n, hx1, hx2⟩
      exact ⟨lt_trans (by positivity) hx1, hx2⟩
  have hae_all : (f : ℝ → ℝ) =ᵐ[μ01] 0 := by
    change ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), f x = 0
    rw [hiUnion, ae_restrict_iUnion_iff]
    intro n
    exact hloc (1 / ((n : ℝ) + 2)) ⟨by positivity, by
      have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_lt_one (by positivity)).mpr (by linarith)⟩
  exact Lp.ext (hae_all.trans (Lp.coeFn_zero ℝ 2 μ01).symm)

/-- Injectivity of the continuous embedding $V \hookrightarrow L^2(0, 1)$. -/
theorem chainVToL2_injective (c₀ : ℝ) (hc₀ : 0 < c₀) :
    Function.Injective (chainVToL2 c₀ hc₀) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hzero_u : (chainVToL2 c₀ hc₀ u : ℝ → ℝ) =ᵐ[μ01] 0 := by
    rw [hu]
    exact Lp.coeFn_zero ℝ 2 μ01
  have hae : (fun x ↦ chainVTrace c₀ hc₀ u - poincareIntegralVal (chainVGrad c₀ hc₀ u) x) =ᵐ[
      μ01] 0 := by
    filter_upwards [chainVToL2_ae_eq c₀ hc₀ u, hzero_u] with x hx hz
    exact hx.symm.trans hz
  have hcont : ContinuousOn
      (fun x ↦ chainVTrace c₀ hc₀ u - poincareIntegralVal (chainVGrad c₀ hc₀ u) x)
      (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_const.sub
      ((continuousOn_poincareIntegralVal (chainVGrad c₀ hc₀ u)).mono Set.Ioo_subset_Ioc_self)
  have hEqOn := Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hcont continuousOn_const
  have hcont_Ioc : ContinuousOn
      (fun x ↦ chainVTrace c₀ hc₀ u - poincareIntegralVal (chainVGrad c₀ hc₀ u) x)
      (Set.Ioc (0 : ℝ) 1) :=
    continuousOn_const.sub (continuousOn_poincareIntegralVal (chainVGrad c₀ hc₀ u))
  have h1_lim : Tendsto
      (fun x ↦ chainVTrace c₀ hc₀ u - poincareIntegralVal (chainVGrad c₀ hc₀ u) x)
      (𝓝[<] 1) (𝓝 (chainVTrace c₀ hc₀ u - poincareIntegralVal (chainVGrad c₀ hc₀ u) 1)) :=
    (hcont_Ioc 1 (Set.right_mem_Ioc.mpr zero_lt_one)).mono_left
      (nhdsWithin_le_of_mem (Ioc_mem_nhdsLT zero_lt_one))
  have h1_zero : Tendsto
      (fun x ↦ chainVTrace c₀ hc₀ u - poincareIntegralVal (chainVGrad c₀ hc₀ u) x)
      (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact (hEqOn hx).symm)
  have hdiff1 : chainVTrace c₀ hc₀ u - poincareIntegralVal (chainVGrad c₀ hc₀ u) 1 = 0 :=
    tendsto_nhds_unique h1_lim h1_zero
  have hpoin1 : poincareIntegralVal (chainVGrad c₀ hc₀ u) 1 = 0 := by
    simp [poincareIntegralVal]
  have htr0 : chainVTrace c₀ hc₀ u = 0 := by linarith
  have hpoin_zero : ∀ x ∈ Set.Ioc (0 : ℝ) 1, poincareIntegralVal (chainVGrad c₀ hc₀ u) x = 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hpoin1
    · have h0 := hEqOn ⟨hx.1, hlt⟩
      simp only [Pi.zero_apply, htr0, zero_sub, neg_eq_zero] at h0
      exact h0
  have hgrad0 : chainVGrad c₀ hc₀ u = 0 :=
    l2Chain_eq_zero_of_poincareIntegralVal_eq_zero hpoin_zero
  have hnorm0 : ‖u‖ ^ 2 = 0 := by
    rw [norm_sq_chainV c₀ hc₀ u, hgrad0, htr0]
    norm_num
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm0)

/-! ### Pointwise coordinate maps and Riemann variables (`eq:xhdef`, `eq:riemanndef`) -/

/-- Transit-time coordinate $\hat{x}(x) = 2\sqrt{x} \in (0, 2)$ of \eqref{eq:xhdef}. -/
@[expose] def xhCoord (x : ℝ) : ℝ := 2 * √x

/-- Definitional unfolding of `xhCoord`. -/
theorem xhCoord_def (x : ℝ) : xhCoord x = 2 * √x := rfl

/-- Physical height $x(\hat{x}) = \hat{x}^2 / 4$ inverse to $\hat{x} = 2\sqrt{x}$. -/
@[expose] def xFromXh (xh : ℝ) : ℝ := xh ^ 2 / 4

/-- Definitional unfolding of `xFromXh`. -/
theorem xFromXh_def (xh : ℝ) : xFromXh xh = xh ^ 2 / 4 := rfl

@[simp]
theorem xFromXh_xhCoord {x : ℝ} (hx : 0 ≤ x) : xFromXh (xhCoord x) = x := by
  simp only [xFromXh, xhCoord]
  rw [mul_pow, Real.sq_sqrt hx]
  ring

@[simp]
theorem xhCoord_xFromXh {xh : ℝ} (hxh : 0 ≤ xh) : xhCoord (xFromXh xh) = xh := by
  simp only [xhCoord, xFromXh, Real.sqrt_div (sq_nonneg xh), Real.sqrt_sq hxh]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  ring

/-- Pointwise Riemann variable $\bar{\xi}$ of \eqref{eq:riemanndef} in terms of $(x, y, v)$ where
$y = \sqrt{x}\,u_x$ and $v = u_t$. -/
@[expose] def riemannXiBarPointwise (x y v : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / 4) / √2 * (y + v)

/-- Pointwise Riemann variable $\bar{\eta}$ of \eqref{eq:riemanndef} in terms of $(x, y, v)$ where
$y = \sqrt{x}\,u_x$ and $v = u_t$. -/
@[expose] def riemannEtaBarPointwise (x y v : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / 4) / √2 * (y - v)

/-- Pointwise Riemann variable $\bar{\xi}$ of \eqref{eq:riemannxh} in terms of
$(\hat{x}, u_{\hat{x}}, u_t)$. -/
@[expose] def riemannXiBarXhPointwise (xh ux ut : ℝ) : ℝ :=
  √xh / 2 * (ux + ut)

/-- Pointwise Riemann variable $\bar{\eta}$ of \eqref{eq:riemannxh} in terms of
$(\hat{x}, u_{\hat{x}}, u_t)$. -/
@[expose] def riemannEtaBarXhPointwise (xh ux ut : ℝ) : ℝ :=
  √xh / 2 * (ux - ut)

/-- Equivalence of \eqref{eq:riemanndef} and \eqref{eq:riemannxh} for $\bar{\xi}$. -/
theorem riemannXiBarPointwise_eq_xh {x y v : ℝ} (hx : 0 ≤ x) :
    riemannXiBarPointwise x y v = riemannXiBarXhPointwise (xhCoord x) y v := by
  simp only [riemannXiBarPointwise, riemannXiBarXhPointwise, xhCoord, Real.sqrt_mul zero_le_two]
  have hq : √(√x) = x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    norm_num
  rw [hq]
  have h2 : √2 / 2 = 1 / √2 := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  calc x ^ ((1 : ℝ) / 4) / √2 * (y + v)
      = (x ^ ((1 : ℝ) / 4) * (1 / √2)) * (y + v) := by ring
    _ = (x ^ ((1 : ℝ) / 4) * (√2 / 2)) * (y + v) := by rw [h2]
    _ = √2 * x ^ ((1 : ℝ) / 4) / 2 * (y + v) := by ring

/-- Equivalence of \eqref{eq:riemanndef} and \eqref{eq:riemannxh} for $\bar{\eta}$. -/
theorem riemannEtaBarPointwise_eq_xh {x y v : ℝ} (hx : 0 ≤ x) :
    riemannEtaBarPointwise x y v = riemannEtaBarXhPointwise (xhCoord x) y v := by
  simp only [riemannEtaBarPointwise, riemannEtaBarXhPointwise, xhCoord, Real.sqrt_mul zero_le_two]
  have hq : √(√x) = x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    norm_num
  rw [hq]
  have h2 : √2 / 2 = 1 / √2 := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  calc x ^ ((1 : ℝ) / 4) / √2 * (y - v)
      = (x ^ ((1 : ℝ) / 4) * (1 / √2)) * (y - v) := by ring
    _ = (x ^ ((1 : ℝ) / 4) * (√2 / 2)) * (y - v) := by rw [h2]
    _ = √2 * x ^ ((1 : ℝ) / 4) / 2 * (y - v) := by ring

/-- Pointwise displacement Riemann variable $\bar{\xi}_d$ of \eqref{eq:riemanndisp} in terms of
$(x, u, w)$ where $w = x^{-1/2} \int_0^x u_t\,ds$. -/
@[expose] def riemannDispXiBarPointwise (x u w : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / 4) / √2 * (u + w)

/-- Pointwise displacement Riemann variable $\bar{\eta}_d$ of \eqref{eq:riemanndisp} in terms of
$(x, u, w)$ where $w = x^{-1/2} \int_0^x u_t\,ds$. -/
@[expose] def riemannDispEtaBarPointwise (x u w : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / 4) / √2 * (-u + w)

/-- Displacement Riemann variable $\bar{\xi}_d(x, u, w) = \bar{\xi}(x, w, u)$. -/
theorem riemannDispXiBarPointwise_eq (x u w : ℝ) :
    riemannDispXiBarPointwise x u w = riemannXiBarPointwise x w u := by
  simp [riemannDispXiBarPointwise, riemannXiBarPointwise, add_comm]

/-- Displacement Riemann variable $\bar{\eta}_d(x, u, w) = \bar{\eta}(x, w, u)$. -/
theorem riemannDispEtaBarPointwise_eq (x u w : ℝ) :
    riemannDispEtaBarPointwise x u w = riemannEtaBarPointwise x w u := by
  simp [riemannDispEtaBarPointwise, riemannEtaBarPointwise, sub_eq_add_neg, add_comm]

/-- Pointwise target displacement recovery $\psi = (\alpha_d - \beta_d) / \sqrt{\hat{x}}$
of \eqref{eq:psiomegadef}. -/
@[expose] def targetDispFromRiemann (xh alphaD betaD : ℝ) : ℝ :=
  (alphaD - betaD) / √xh

/-- Pointwise target companion recovery $\omega = (\alpha_d + \beta_d) / \sqrt{\hat{x}}$
of \eqref{eq:psiomegadef}. -/
@[expose] def targetCompanionFromRiemann (xh alphaD betaD : ℝ) : ℝ :=
  (alphaD + betaD) / √xh

/-- Definitional unfolding of `targetDispFromRiemann`. -/
theorem targetDispFromRiemann_def (xh alphaD betaD : ℝ) :
    targetDispFromRiemann xh alphaD betaD = (alphaD - betaD) / √xh := rfl

/-- Definitional unfolding of `targetCompanionFromRiemann`. -/
theorem targetCompanionFromRiemann_def (xh alphaD betaD : ℝ) :
    targetCompanionFromRiemann xh alphaD betaD = (alphaD + betaD) / √xh := rfl

/-- Round-trip recovery of $u$ from $(\bar{\xi}_d, \bar{\eta}_d)$ at $\lambda = 0$. -/
theorem targetDispFromRiemann_riemannDisp {x u w : ℝ} (hx : 0 < x) :
    targetDispFromRiemann (xhCoord x) (riemannDispXiBarPointwise x u w)
      (riemannDispEtaBarPointwise x u w) = u := by
  rw [riemannDispXiBarPointwise_eq, riemannDispEtaBarPointwise_eq,
    riemannXiBarPointwise_eq_xh hx.le, riemannEtaBarPointwise_eq_xh hx.le,
    targetDispFromRiemann, riemannXiBarXhPointwise, riemannEtaBarXhPointwise]
  have hpos : 0 < √(xhCoord x) := Real.sqrt_pos.mpr (by simp [xhCoord, hx])
  field_simp [hpos.ne']
  ring

/-- Round-trip recovery of $w$ from $(\bar{\xi}_d, \bar{\eta}_d)$ at $\lambda = 0$. -/
theorem targetCompanionFromRiemann_riemannDisp {x u w : ℝ} (hx : 0 < x) :
    targetCompanionFromRiemann (xhCoord x) (riemannDispXiBarPointwise x u w)
      (riemannDispEtaBarPointwise x u w) = w := by
  rw [riemannDispXiBarPointwise_eq, riemannDispEtaBarPointwise_eq,
    riemannXiBarPointwise_eq_xh hx.le, riemannEtaBarPointwise_eq_xh hx.le,
    targetCompanionFromRiemann, riemannXiBarXhPointwise, riemannEtaBarXhPointwise]
  have hpos : 0 < √(xhCoord x) := Real.sqrt_pos.mpr (by simp [xhCoord, hx])
  field_simp [hpos.ne']
  ring

end Papers.arxiv_2609_14947
