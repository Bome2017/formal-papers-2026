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

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_34516.Primitives

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Orthogonal Projection onto `\mathcal{P}_2`, Operators `A` and `A^*`, and Reduction to `\|A\|`

This module defines the quadratic polynomial subspace
`\mathcal{P}_2 = \mathrm{span}\{1, t, t^2\}` of `L^2(-1, 1)`, the orthogonal projection
`\Pi_2` onto `\mathcal{P}_2`, the truncated ramp functions `\phi_x(t) = (x - t)_+` and their
projections `r_x = (I - \Pi_2)\phi_x`, the integral operator
`A : L^2(-1, 1) \toL[\mathbb{R}] L^1(-1, 1)`, its adjoint
`A^* : L^\infty(-1, 1) \toL[\mathbb{R}] L^2(-1, 1)`, and proves Lemma 2.2(i)--(ii): `D^2 : X \to
\mathcal{P}_2^\perp` is bijective with inverse
`A|_{\mathcal{P}_2^\perp}` and `C_* = \|A\|_{2\to 1} = \|A^*\|_{\infty\to 2}`.

## Main declarations

* `Papers.arxiv_2609_34516.poly2Submodule`: `\mathcal{P}_2 = \mathrm{span}\{1, t, t^2\}`.
* `Papers.arxiv_2609_34516.projPoly2`, `Papers.arxiv_2609_34516.orthProjPoly2`: `\Pi_2` and
  `I - \Pi_2`.
* `Papers.arxiv_2609_34516.projPoly2_eq_explicit`: explicit orthogonal basis expansion of `\Pi_2`.
* `Papers.arxiv_2609_34516.rampPhi`, `Papers.arxiv_2609_34516.projRampR`: `\phi_x` and `r_x`.
* `Papers.arxiv_2609_34516.operatorA`, `Papers.arxiv_2609_34516.operatorAStar`: the bounded
  operators `A` and `A^*` (`\label{lem:A-bounded}`, `\eqref{eq:A-star}`).
* `Papers.arxiv_2609_34516.opNorm_operatorAStar_eq_opNorm_operatorA`:
  `\|A^*\|_{\infty\to 2} = \|A\|_{2\to 1}`.
* `Papers.arxiv_2609_34516.operatorD2_bijective_onto_orthogonal`,
  `Papers.arxiv_2609_34516.operatorA_eq_inv_operatorD2`,
  `Papers.arxiv_2609_34516.constantCStar_eq_opNorm_operatorA`: Lemma 2.2(i)--(ii).

## Source correspondence

* `article.tex` (`arXiv:2609.34516v1`):
  * `\eqref{eq:phi-x}`, `\eqref{eq:rx}`, `\eqref{eq:A}`: `rampPhi`, `projRampR`, `operatorA`.
  * `\label{lem:A-bounded}`, `\eqref{est:norm-rx}`: `norm_projRampR_le`, `operatorA`.
  * `\eqref{eq:A-star}`: `operatorAStar`, `inner_operatorAStar_eq`.
  * `\label{lem:reduction}` (parts (i)--(ii)): `operatorD2_bijective_onto_orthogonal`,
    `operatorA_eq_inv_operatorD2`, `constantCStar_eq_opNorm_operatorA`,
    `opNorm_operatorAStar_eq_opNorm_operatorA`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2609_34516

open TauCeti

local instance instIsFiniteMeasureIooOp :
    IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩

private lemma l2_norm_sq_eq_integral_op (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ‖f‖ ^ 2 = ∫ x in Ioo (-1 : ℝ) 1, ‖(f : ℝ → ℝ) x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, sq]

private lemma ae_norm_coeFn_le_norm_top {μ : Measure ℝ} (g : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, ‖(g : ℝ → ℝ) x‖ ≤ ‖g‖ := by
  have hle : eLpNormEssSup (g : ℝ → ℝ) μ ≤ ENNReal.ofReal ‖g‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable g), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
  filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := (g : ℝ → ℝ)) (μ := μ)] with x hx
  have hx' : ‖(g : ℝ → ℝ) x‖ₑ ≤ ENNReal.ofReal ‖g‖ := hx.trans hle
  rw [← ofReal_norm] at hx'
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg g)).1 hx'

/-! ### The subspace `\mathcal{P}_2 = \mathrm{span}\{1, t, t^2\}` and `\Pi_2` -/

/-- The quadratic polynomial function `t ↦ a + b * t + c * t ^ 2`. -/
@[expose] def poly2Fn (a b c : ℝ) (t : ℝ) : ℝ := a + b * t + c * t ^ 2

theorem poly2Fn_apply (a b c t : ℝ) : poly2Fn a b c t = a + b * t + c * t ^ 2 :=
  rfl

theorem memLp_poly2Fn (a b c : ℝ) :
    MemLp (poly2Fn a b c) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  refine MemLp.of_bound
    (by unfold poly2Fn; fun_prop : Continuous (poly2Fn a b c)).aestronglyMeasurable
    (|a| + |b| + |c|) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht ↦ ?_))
  rw [Real.norm_eq_abs]
  have ht1 : |t| ≤ 1 := abs_le.2 ⟨(mem_Ioo.1 ht).1.le, (mem_Ioo.1 ht).2.le⟩
  have ht2 : |t ^ 2| ≤ 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg t]
  calc |poly2Fn a b c t|
      = |a + b * t + c * t ^ 2| := rfl
    _ ≤ |a + b * t| + |c * t ^ 2| := abs_add_le _ _
    _ ≤ |a| + |b * t| + |c * t ^ 2| := by gcongr; exact abs_add_le _ _
    _ = |a| + |b| * |t| + |c| * |t ^ 2| := by rw [abs_mul, abs_mul]
    _ ≤ |a| + |b| * 1 + |c| * 1 := by gcongr
    _ = |a| + |b| + |c| := by ring

/-- The quadratic polynomial `t ↦ a + b * t + c * t ^ 2` as an element of `L^2(-1, 1)`. -/
def poly2Lp (a b c : ℝ) : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  (memLp_poly2Fn a b c).toLp (poly2Fn a b c)

theorem poly2Lp_coeFn_ae (a b c : ℝ) :
    (poly2Lp a b c : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] poly2Fn a b c :=
  (memLp_poly2Fn a b c).coeFn_toLp

theorem poly2Lp_linear (a b c : ℝ) :
    poly2Lp a b c =
      a • poly2Lp 1 0 0 + b • poly2Lp 0 1 0 + c • poly2Lp 0 0 1 := by
  apply Lp.ext
  filter_upwards [poly2Lp_coeFn_ae a b c,
    Lp.coeFn_add (a • poly2Lp 1 0 0 + b • poly2Lp 0 1 0) (c • poly2Lp 0 0 1),
    Lp.coeFn_add (a • poly2Lp 1 0 0) (b • poly2Lp 0 1 0),
    Lp.coeFn_smul a (poly2Lp 1 0 0), Lp.coeFn_smul b (poly2Lp 0 1 0),
    Lp.coeFn_smul c (poly2Lp 0 0 1),
    poly2Lp_coeFn_ae 1 0 0, poly2Lp_coeFn_ae 0 1 0, poly2Lp_coeFn_ae 0 0 1] with
    t h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, Pi.smul_apply,
    h6, Pi.smul_apply, h7, h8, h9]
  simp only [poly2Fn, smul_eq_mul]
  ring

/-- The subspace `\mathcal{P}_2 = \mathrm{span}\{1, t, t^2\}` of `L^2(-1, 1)`. -/
def poly2Submodule : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :=
  Submodule.span ℝ {poly2Lp 1 0 0, poly2Lp 0 1 0, poly2Lp 0 0 1}

theorem poly2Lp_mem_poly2Submodule (a b c : ℝ) : poly2Lp a b c ∈ poly2Submodule := by
  rw [poly2Lp_linear]
  refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

instance instFiniteDimensionalPoly2Submodule : FiniteDimensional ℝ poly2Submodule :=
  FiniteDimensional.span_of_finite ℝ (by simp)

/-- The orthogonal projection `\Pi_2 : L^2(-1, 1) \toL[\mathbb{R}] L^2(-1, 1)` onto
`\mathcal{P}_2`. -/
@[expose] def projPoly2 :
    Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  poly2Submodule.starProjection

/-- The orthogonal projection `I - \Pi_2 : L^2(-1, 1) \toL[\mathbb{R}] L^2(-1, 1)` onto
`\mathcal{P}_2^\perp`. -/
@[expose] def orthProjPoly2 :
    Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  ContinuousLinearMap.id ℝ _ - projPoly2

theorem orthProjPoly2_apply (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    orthProjPoly2 f = f - projPoly2 f :=
  rfl

theorem projPoly2_mem (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    projPoly2 f ∈ poly2Submodule :=
  Submodule.starProjection_apply_mem poly2Submodule f

theorem orthProjPoly2_mem_orthogonal (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    orthProjPoly2 f ∈ poly2Submoduleᗮ :=
  Submodule.sub_starProjection_mem_orthogonal f

theorem orthProjPoly2_eq_zero_of_mem {f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))}
    (hf : f ∈ poly2Submodule) : orthProjPoly2 f = 0 := by
  change f - poly2Submodule.starProjection f = 0
  rw [Submodule.starProjection_eq_self_iff.2 hf, sub_self]

theorem norm_orthProjPoly2_le (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ‖orthProjPoly2 f‖ ≤ ‖f‖ := by
  have horth : ⟪projPoly2 f, orthProjPoly2 f⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).1 (orthProjPoly2_mem_orthogonal f) _ (projPoly2_mem f)
  have hsum : projPoly2 f + orthProjPoly2 f = f := add_sub_cancel _ _
  have hpyth : ‖f‖ ^ 2 = ‖projPoly2 f‖ ^ 2 + ‖orthProjPoly2 f‖ ^ 2 := by
    conv_lhs => rw [← hsum]
    rw [norm_add_sq_real, horth]
    ring
  nlinarith [norm_nonneg (projPoly2 f), norm_nonneg (orthProjPoly2 f), norm_nonneg f]

theorem inner_orthProjPoly2_eq_left {f h : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))}
    (hh : h ∈ poly2Submoduleᗮ) : ⟪orthProjPoly2 f, h⟫_ℝ = ⟪f, h⟫_ℝ := by
  change ⟪f - projPoly2 f, h⟫_ℝ = ⟪f, h⟫_ℝ
  have hp : ⟪projPoly2 f, h⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (projPoly2_mem f) hh
  rw [inner_sub_left, hp, sub_zero]

theorem inner_poly2Lp_left (a b c : ℝ) (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ⟪poly2Lp a b c, f⟫_ℝ = ∫ t in (-1 : ℝ)..1, poly2Fn a b c t * (f : ℝ → ℝ) t := by
  rw [L2.inner_def]
  have hae : (fun t ↦ ⟪(poly2Lp a b c : ℝ → ℝ) t, (f : ℝ → ℝ) t⟫_ℝ) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ poly2Fn a b c t * (f : ℝ → ℝ) t := by
    filter_upwards [poly2Lp_coeFn_ae a b c] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

theorem inner_poly2Lp_right (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) (a b c : ℝ) :
    ⟪f, poly2Lp a b c⟫_ℝ = ∫ t in (-1 : ℝ)..1, (f : ℝ → ℝ) t * poly2Fn a b c t := by
  rw [real_inner_comm, inner_poly2Lp_left]
  refine intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _

theorem inner_poly2Lp_poly2Lp (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪poly2Lp a₁ b₁ c₁, poly2Lp a₂ b₂ c₂⟫_ℝ =
      ∫ t in (-1 : ℝ)..1, poly2Fn a₁ b₁ c₁ t * poly2Fn a₂ b₂ c₂ t := by
  rw [inner_poly2Lp_left, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume)]
  refine integral_congr_ae ?_
  filter_upwards [poly2Lp_coeFn_ae a₂ b₂ c₂] with t ht
  rw [ht]

private lemma inner_e0_e0 : ⟪poly2Lp 1 0 0, poly2Lp 1 0 0⟫_ℝ = 2 := by
  rw [inner_poly2Lp_poly2Lp]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s) (poly2Fn 1 0 0 t * poly2Fn 1 0 0 t) t := by
    intro t _
    refine (hasDerivAt_id t).congr_deriv ?_
    simp [poly2Fn]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold poly2Fn; apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma inner_e1_e1 : ⟪poly2Lp 0 1 0, poly2Lp 0 1 0⟫_ℝ = 2 / 3 := by
  rw [inner_poly2Lp_poly2Lp]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (poly2Fn 0 1 0 t * poly2Fn 0 1 0 t) t := by
    intro t _
    refine ((hasDerivAt_pow 3 t).div_const (3 : ℝ)).congr_deriv ?_
    simp only [poly2Fn]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold poly2Fn; apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma inner_e2_e2 : ⟪poly2Lp (-1 / 3) 0 1, poly2Lp (-1 / 3) 0 1⟫_ℝ = 8 / 45 := by
  rw [inner_poly2Lp_poly2Lp]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5 - 2 * s ^ 3 / 9 + s / 9)
        (poly2Fn (-1 / 3) 0 1 t * poly2Fn (-1 / 3) 0 1 t) t := by
    intro t _
    refine ((((hasDerivAt_pow 5 t).div_const (5 : ℝ)).sub
      (((hasDerivAt_pow 3 t).const_mul (2 : ℝ)).div_const (9 : ℝ))).add
      ((hasDerivAt_id t).div_const (9 : ℝ))).congr_deriv ?_
    simp only [poly2Fn]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold poly2Fn; apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma inner_e0_e1 : ⟪poly2Lp 1 0 0, poly2Lp 0 1 0⟫_ℝ = 0 := by
  rw [inner_poly2Lp_poly2Lp]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (poly2Fn 1 0 0 t * poly2Fn 0 1 0 t) t := by
    intro t _
    refine ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv ?_
    simp only [poly2Fn]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold poly2Fn; apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma inner_e0_e2 : ⟪poly2Lp 1 0 0, poly2Lp (-1 / 3) 0 1⟫_ℝ = 0 := by
  rw [inner_poly2Lp_poly2Lp]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - s / 3) (poly2Fn 1 0 0 t * poly2Fn (-1 / 3) 0 1 t) t := by
    intro t _
    refine (((hasDerivAt_pow 3 t).div_const (3 : ℝ)).sub
      ((hasDerivAt_id t).div_const (3 : ℝ))).congr_deriv ?_
    simp only [poly2Fn]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold poly2Fn; apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

private lemma inner_e1_e2 : ⟪poly2Lp 0 1 0, poly2Lp (-1 / 3) 0 1⟫_ℝ = 0 := by
  rw [inner_poly2Lp_poly2Lp]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4 - s ^ 2 / 6)
        (poly2Fn 0 1 0 t * poly2Fn (-1 / 3) 0 1 t) t := by
    intro t _
    refine (((hasDerivAt_pow 4 t).div_const (4 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const (6 : ℝ))).congr_deriv ?_
    simp only [poly2Fn]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by unfold poly2Fn; apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

/-- Explicit expansion of `\Pi_2 f` in the orthogonal basis `{1, t, t^2 - 1/3}` of
`\mathcal{P}_2`. -/
theorem projPoly2_eq_explicit (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    projPoly2 f =
      ((1 / 2 : ℝ) * ⟪f, poly2Lp 1 0 0⟫_ℝ) • poly2Lp 1 0 0 +
      ((3 / 2 : ℝ) * ⟪f, poly2Lp 0 1 0⟫_ℝ) • poly2Lp 0 1 0 +
      ((45 / 8 : ℝ) * ⟪f, poly2Lp (-1 / 3) 0 1⟫_ℝ) • poly2Lp (-1 / 3) 0 1 := by
  set p :=
    ((1 / 2 : ℝ) * ⟪f, poly2Lp 1 0 0⟫_ℝ) • poly2Lp 1 0 0 +
    ((3 / 2 : ℝ) * ⟪f, poly2Lp 0 1 0⟫_ℝ) • poly2Lp 0 1 0 +
    ((45 / 8 : ℝ) * ⟪f, poly2Lp (-1 / 3) 0 1⟫_ℝ) • poly2Lp (-1 / 3) 0 1
  have hp_mem : p ∈ poly2Submodule :=
    add_mem (add_mem (Submodule.smul_mem _ _ (poly2Lp_mem_poly2Submodule _ _ _))
      (Submodule.smul_mem _ _ (poly2Lp_mem_poly2Submodule _ _ _)))
      (Submodule.smul_mem _ _ (poly2Lp_mem_poly2Submodule _ _ _))
  have h10 : ⟪poly2Lp 0 1 0, poly2Lp 1 0 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_e0_e1
  have h20 : ⟪poly2Lp (-1 / 3) 0 1, poly2Lp 1 0 0⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_e0_e2
  have h21 : ⟪poly2Lp (-1 / 3) 0 1, poly2Lp 0 1 0⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_e1_e2
  have horth_e0 : ⟪f - p, poly2Lp 1 0 0⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left]
    simp only [conj_trivial, inner_e0_e0, h10, h20]
    ring
  have horth_e1 : ⟪f - p, poly2Lp 0 1 0⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left]
    simp only [conj_trivial, inner_e0_e1, inner_e1_e1, h21]
    ring
  have horth_e2 : ⟪f - p, poly2Lp (-1 / 3) 0 1⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left]
    simp only [conj_trivial, inner_e0_e2, inner_e1_e2, inner_e2_e2]
    ring
  have horth_t2 : ⟪f - p, poly2Lp 0 0 1⟫_ℝ = 0 := by
    have ht2 : poly2Lp 0 0 1 = poly2Lp (-1 / 3) 0 1 + (1 / 3 : ℝ) • poly2Lp 1 0 0 := by
      apply Lp.ext
      filter_upwards [poly2Lp_coeFn_ae 0 0 1,
        Lp.coeFn_add (poly2Lp (-1 / 3) 0 1) ((1 / 3 : ℝ) • poly2Lp 1 0 0),
        Lp.coeFn_smul (1 / 3 : ℝ) (poly2Lp 1 0 0),
        poly2Lp_coeFn_ae (-1 / 3) 0 1, poly2Lp_coeFn_ae 1 0 0] with t h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]
      simp only [poly2Fn, smul_eq_mul]
      ring
    rw [ht2, inner_add_right, inner_smul_right, horth_e2, horth_e0, mul_zero, add_zero]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun u hu ↦ by
    refine Submodule.span_induction (fun v hv ↦ ?_) (inner_zero_right _)
      (fun v w _ _ hv hw ↦ by rw [inner_add_right, hv, hw, add_zero])
      (fun c v _ hv ↦ by rw [inner_smul_right, hv, mul_zero]) hu
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact horth_e0
    · exact horth_e1
    · exact horth_t2

/-! ### Truncated ramp functions `\phi_x`, projections `r_x`, and operators `A`, `A^*` -/

/-- The truncated ramp function `\phi_x(t) = (x - t)_+` (`\eqref{eq:phi-x}`). -/
@[expose] def rampPhiFn (x t : ℝ) : ℝ := max (x - t) 0

theorem rampPhiFn_apply (x t : ℝ) : rampPhiFn x t = max (x - t) 0 :=
  rfl

theorem memLp_rampPhiFn (x : ℝ) :
    MemLp (rampPhiFn x) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  refine MemLp.of_bound
    (by unfold rampPhiFn; fun_prop : Continuous (rampPhiFn x)).aestronglyMeasurable
    (|x| + 1) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht ↦ ?_))
  rw [Real.norm_eq_abs, rampPhiFn]
  have ht1 : |t| ≤ 1 := abs_le.2 ⟨(mem_Ioo.1 ht).1.le, (mem_Ioo.1 ht).2.le⟩
  rcases le_total (x - t) 0 with h | h
  · rw [max_eq_right h, abs_zero]
    linarith [abs_nonneg x]
  · rw [max_eq_left h, abs_of_nonneg h]
    linarith [le_abs_self x, neg_le_abs t]

/-- The truncated ramp function `\phi_x \in L^2(-1, 1)` (`\eqref{eq:phi-x}`). -/
def rampPhi (x : ℝ) : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  (memLp_rampPhiFn x).toLp (rampPhiFn x)

theorem rampPhi_coeFn_ae (x : ℝ) :
    (rampPhi x : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] rampPhiFn x :=
  (memLp_rampPhiFn x).coeFn_toLp

/-- The projected kernel `r_x = (I - \Pi_2)\phi_x \in \mathcal{P}_2^\perp` (`\eqref{eq:rx}`). -/
@[expose] def projRampR (x : ℝ) : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  orthProjPoly2 (rampPhi x)

theorem projRampR_def (x : ℝ) : projRampR x = orthProjPoly2 (rampPhi x) :=
  rfl

theorem projRampR_mem_orthogonal (x : ℝ) : projRampR x ∈ poly2Submoduleᗮ :=
  orthProjPoly2_mem_orthogonal (rampPhi x)

theorem norm_rampPhi_sq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖rampPhi x‖ ^ 2 = (x + 1) ^ 3 / 3 := by
  rw [l2_norm_sq_eq_integral_op]
  have hae : (fun t ↦ ‖(rampPhi x : ℝ → ℝ) t‖ ^ 2) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun t ↦ rampPhiFn x t ^ 2 := by
    filter_upwards [rampPhi_coeFn_ae x] with t ht
    rw [ht, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (b := x) (by apply Continuous.intervalIntegrable; unfold rampPhiFn; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold rampPhiFn; fun_prop)]
  have hleft : ∫ t in (-1 : ℝ)..x, rampPhiFn x t ^ 2 = (x + 1) ^ 3 / 3 := by
    have hcongr : ∫ t in (-1 : ℝ)..x, rampPhiFn x t ^ 2 = ∫ t in (-1 : ℝ)..x, (x - t) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (mem_Icc.1 hx).1] at ht
      simp only [rampPhiFn, max_eq_left (sub_nonneg.2 ht.2)]
    rw [hcongr]
    have hd : ∀ t ∈ uIcc (-1 : ℝ) x, HasDerivAt (fun s : ℝ ↦ -(x - s) ^ 3 / 3) ((x - t) ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_sub x
      convert (((h1.pow 3).neg).div_const (3 : ℝ)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  have hright : ∫ t in x..1, rampPhiFn x t ^ 2 = 0 := by
    have hcongr : ∫ t in x..1, rampPhiFn x t ^ 2 = ∫ _ in x..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (mem_Icc.1 hx).2] at ht
      simp only [rampPhiFn, max_eq_right (sub_nonpos.2 ht.1), ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hleft, hright, add_zero]

/-- Pointwise `L^2` norm bound `\|r_x\|_{L^2(-1, 1)} \le \sqrt{8 / 3}` (`\eqref{est:norm-rx}`). -/
theorem norm_projRampR_le {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖projRampR x‖ ≤ Real.sqrt (8 / 3) := by
  have h1 : ‖projRampR x‖ ≤ ‖rampPhi x‖ := norm_orthProjPoly2_le (rampPhi x)
  have h2 : ‖rampPhi x‖ ^ 2 ≤ 8 / 3 := by
    rw [norm_rampPhi_sq hx]
    have hx1 : 0 ≤ x + 1 := by linarith [(mem_Icc.1 hx).1]
    have hx2 : x + 1 ≤ 2 := by linarith [(mem_Icc.1 hx).2]
    nlinarith [sq_nonneg (x + 1)]
  exact h1.trans (Real.le_sqrt_of_sq_le h2)

theorem continuous_projRampR : Continuous projRampR := by
  have hphi : Continuous rampPhi := by
    refine Metric.continuous_iff.2 fun x ε hε ↦ ⟨ε / 2, half_pos hε, fun y hxy ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev] at hxy ⊢
    have hsq : ‖rampPhi x - rampPhi y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral_op]
      have hae : (fun t ↦ ‖(rampPhi x - rampPhi y) t‖ ^ 2) =ᵐ[
          volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ (rampPhiFn x t - rampPhiFn y t) ^ 2 := by
        have h1 : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1),
            (rampPhi x - rampPhi y : ℝ → ℝ) t = rampPhiFn x t - rampPhiFn y t := by
          filter_upwards [rampPhi_coeFn_ae x, rampPhi_coeFn_ae y] with t hx hy
          rw [Pi.sub_apply, hx, hy]
        filter_upwards [Lp.coeFn_sub (rampPhi x) (rampPhi y), h1] with t hsub ht
        rw [hsub, ht, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae]
      have hbound : ∫ t in Ioo (-1 : ℝ) 1, (rampPhiFn x t - rampPhiFn y t) ^ 2 ≤
          ∫ _ in Ioo (-1 : ℝ) 1, ‖x - y‖ ^ 2 := by
        refine setIntegral_mono_on
          ((by unfold rampPhiFn; fun_prop : Continuous _).integrableOn_Ioc.mono_set
            Ioo_subset_Ioc_self)
          (integrableOn_const (by simp)) measurableSet_Ioo fun t _ ↦ ?_
        have hlip : |rampPhiFn x t - rampPhiFn y t| ≤ |x - y| := by
          unfold rampPhiFn
          rcases le_total (x - t) 0 with hx | hx <;> rcases le_total (y - t) 0 with hy | hy
          · simp [max_eq_right hx, max_eq_right hy]
          · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
            rw [abs_of_nonpos (by linarith)]
            linarith
          · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
            rw [abs_of_nonneg (by linarith)]
            linarith
          · rw [max_eq_left hx, max_eq_left hy]
            have hsub : (x - t) - (y - t) = x - y := by ring
            rw [hsub]
        have hsq' : (rampPhiFn x t - rampPhiFn y t) ^ 2 ≤ |x - y| ^ 2 := by
          nlinarith [abs_nonneg (rampPhiFn x t - rampPhiFn y t), abs_nonneg (x - y),
            sq_abs (rampPhiFn x t - rampPhiFn y t)]
        simpa [Real.norm_eq_abs] using hsq'
      refine hbound.trans ?_
      simp
      ring_nf
      exact le_rfl
    have hnorm : ‖rampPhi x - rampPhi y‖ ≤ Real.sqrt 2 * ‖x - y‖ := by
      have hmul : (Real.sqrt 2 * ‖x - y‖) ^ 2 = 2 * ‖x - y‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hsq.trans_eq hmul.symm)
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (x - y), norm_nonneg (rampPhi x - rampPhi y)]
  exact orthProjPoly2.continuous.comp hphi

private lemma memLp_inner_projRampR (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    MemLp (fun x ↦ ⟪projRampR x, f⟫_ℝ) 1 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hcont : Continuous (fun x ↦ ⟪projRampR x, f⟫_ℝ) :=
    continuous_projRampR.inner continuous_const
  refine MemLp.of_bound hcont.aestronglyMeasurable (Real.sqrt (8 / 3) * ‖f‖)
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx ↦ ?_))
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_projRampR_le (Ioo_subset_Icc_self hx)) (norm_nonneg f))

/-- The bounded linear integral operator `A : L^2(-1, 1) \toL[\mathbb{R}] L^1(-1, 1)` defined by
`(Af)(x) = \langle r_x, f\rangle_{L^2(-1, 1)}` (`\eqref{eq:A}`). -/
def operatorA :
    Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) →L[ℝ]
      Lp ℝ 1 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_inner_projRampR f).toLp (fun x ↦ ⟪projRampR x, f⟫_ℝ)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_inner_projRampR (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_inner_projRampR f).toLp _) ((memLp_inner_projRampR g).toLp _),
          (memLp_inner_projRampR f).coeFn_toLp, (memLp_inner_projRampR g).coeFn_toLp] with
          x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, inner_add_right]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_inner_projRampR (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_inner_projRampR f).toLp _),
          (memLp_inner_projRampR f).coeFn_toLp] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, inner_smul_right, smul_eq_mul] }
    (2 * Real.sqrt (8 / 3)) fun f ↦ by
      rw [L1.norm_eq_integral_norm]
      change ∫ x in Ioo (-1 : ℝ) 1,
        ‖((memLp_inner_projRampR f).toLp (fun y ↦ ⟪projRampR y, f⟫_ℝ) : ℝ → ℝ) x‖ ≤ _
      have hae : (fun x ↦ ‖((memLp_inner_projRampR f).toLp (fun y ↦ ⟪projRampR y, f⟫_ℝ) :
          ℝ → ℝ) x‖) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun x ↦ |⟪projRampR x, f⟫_ℝ| := by
        filter_upwards [(memLp_inner_projRampR f).coeFn_toLp] with x hx
        rw [hx, Real.norm_eq_abs]
      rw [integral_congr_ae hae]
      have hle : ∫ x in Ioo (-1 : ℝ) 1, |⟪projRampR x, f⟫_ℝ| ≤
          ∫ _ in Ioo (-1 : ℝ) 1, Real.sqrt (8 / 3) * ‖f‖ := by
        refine setIntegral_mono_on
          ((memLp_inner_projRampR f).integrable (le_refl 1)).norm
          (integrableOn_const (by simp)) measurableSet_Ioo fun x hx ↦ ?_
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_projRampR_le (Ioo_subset_Icc_self hx)) (norm_nonneg f))
      refine hle.trans ?_
      simp
      ring_nf
      exact le_rfl

theorem operatorA_coeFn_ae (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    (operatorA f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun x ↦ ⟪projRampR x, f⟫_ℝ :=
  (memLp_inner_projRampR f).coeFn_toLp

theorem norm_operatorA_le : ‖operatorA‖ ≤ 2 * Real.sqrt (8 / 3) :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) _

private lemma integrableOn_smul_projRampR (g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) :
    IntegrableOn (fun x ↦ (g : ℝ → ℝ) x • projRampR x) (Ioo (-1 : ℝ) 1) volume := by
  have haes : AEStronglyMeasurable (fun x ↦ (g : ℝ → ℝ) x • projRampR x)
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    (Lp.aestronglyMeasurable g).smul continuous_projRampR.aestronglyMeasurable
  refine Integrable.mono' (g := fun _ ↦ ‖g‖ * Real.sqrt (8 / 3))
    (integrableOn_const (by simp)) haes ?_
  have hg := ae_norm_coeFn_le_norm_top (μ := volume.restrict (Ioo (-1 : ℝ) 1)) g
  have hx : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 1), x ∈ Ioo (-1 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hg, hx] with x hg hx
  rw [norm_smul]
  exact mul_le_mul hg (norm_projRampR_le (Ioo_subset_Icc_self hx)) (norm_nonneg _) (norm_nonneg g)

/-- The adjoint operator `A^* : L^\infty(-1, 1) \toL[\mathbb{R}] L^2(-1, 1)` defined by the
Bochner integral `A^* g = \int_{-1}^1 g(x) r_x \, dx` (`\eqref{eq:A-star}`). -/
@[expose] def operatorAStar :
    Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x in Ioo (-1 : ℝ) 1, (g : ℝ → ℝ) x • projRampR x
      map_add' := fun g h ↦ by
        have hae : (fun x ↦ ((g + h : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) : ℝ → ℝ) x •
            projRampR x) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
            fun x ↦ (g : ℝ → ℝ) x • projRampR x + (h : ℝ → ℝ) x • projRampR x := by
          filter_upwards [Lp.coeFn_add g h] with x hx
          rw [hx, Pi.add_apply, add_smul]
        rw [integral_congr_ae hae,
          integral_add (integrableOn_smul_projRampR g) (integrableOn_smul_projRampR h)]
      map_smul' := fun c g ↦ by
        have hae : (fun x ↦ ((c • g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) : ℝ → ℝ) x •
            projRampR x) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
            fun x ↦ c • ((g : ℝ → ℝ) x • projRampR x) := by
          filter_upwards [Lp.coeFn_smul c g] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [integral_congr_ae hae, RingHom.id_apply, MeasureTheory.integral_smul] }
    (2 * Real.sqrt (8 / 3)) fun g ↦ by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hle : ∫ x in Ioo (-1 : ℝ) 1, ‖(g : ℝ → ℝ) x • projRampR x‖ ≤
          ∫ _ in Ioo (-1 : ℝ) 1, ‖g‖ * Real.sqrt (8 / 3) := by
        refine setIntegral_mono_ae_restrict
          (integrableOn_smul_projRampR g).norm (integrableOn_const (by simp)) ?_
        have hg := ae_norm_coeFn_le_norm_top (μ := volume.restrict (Ioo (-1 : ℝ) 1)) g
        have hx : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 1), x ∈ Ioo (-1 : ℝ) 1 :=
          ae_restrict_mem measurableSet_Ioo
        exact (hg.and hx).mono fun x ⟨hg, hx⟩ ↦ by
          dsimp only
          rw [norm_smul]
          exact mul_le_mul hg (norm_projRampR_le (Ioo_subset_Icc_self hx)) (norm_nonneg _)
            (norm_nonneg g)
      refine hle.trans ?_
      simp
      ring_nf
      exact le_rfl

theorem operatorAStar_apply (g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) :
    operatorAStar g = ∫ x in Ioo (-1 : ℝ) 1, (g : ℝ → ℝ) x • projRampR x :=
  rfl

/-- Adjoint duality `\langle A^* g, f\rangle_{L^2(-1, 1)} = \int_{-1}^1 g(x) (Af)(x)\,dx`. -/
theorem inner_operatorAStar_eq (g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1)))
    (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ⟪operatorAStar g, f⟫_ℝ = ∫ x in Ioo (-1 : ℝ) 1, (g : ℝ → ℝ) x * (operatorA f : ℝ → ℝ) x := by
  let L : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) →L[ℝ] ℝ :=
    (innerSL ℝ f).comp (ContinuousLinearMap.id ℝ _)
  have hL : ∀ v, L v = ⟪v, f⟫_ℝ := fun v ↦ (real_inner_comm f v).symm
  rw [← hL (operatorAStar g), operatorAStar_apply,
    ← ContinuousLinearMap.integral_comp_comm L (integrableOn_smul_projRampR g)]
  refine integral_congr_ae ?_
  filter_upwards [operatorA_coeFn_ae f] with x hx
  rw [hL, inner_smul_left, conj_trivial, hx]

/-- Equality of operator norms `\|A^*\|_{\infty\to 2} = \|A\|_{2\to 1}`
(`\label{lem:reduction}`(ii)). -/
theorem opNorm_operatorAStar_eq_opNorm_operatorA :
    ‖operatorAStar‖ = ‖operatorA‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
    by_cases hg0 : ‖operatorAStar g‖ = 0
    · rw [hg0]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hsq : ‖operatorAStar g‖ ^ 2 ≤ ‖operatorA‖ * ‖g‖ * ‖operatorAStar g‖ := by
        rw [← real_inner_self_eq_norm_sq, inner_operatorAStar_eq]
        have hint : ∫ x in Ioo (-1 : ℝ) 1, (g : ℝ → ℝ) x * (operatorA (operatorAStar g) : ℝ → ℝ) x ≤
            ∫ x in Ioo (-1 : ℝ) 1, ‖g‖ * ‖(operatorA (operatorAStar g) : ℝ → ℝ) x‖ := by
          have hg := ae_norm_coeFn_le_norm_top (μ := volume.restrict (Ioo (-1 : ℝ) 1)) g
          refine setIntegral_mono_ae_restrict ?_ ?_ ?_
          · refine Integrable.mono' (g := fun x ↦ ‖g‖ * ‖(operatorA (operatorAStar g) : ℝ → ℝ) x‖)
              (((Lp.memLp _).integrable (le_refl 1)).norm.const_mul ‖g‖) ?_ ?_
            · exact (Lp.aestronglyMeasurable g).mul (Lp.aestronglyMeasurable _)
            · exact hg.mono fun x hx ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
          · exact ((Lp.memLp _).integrable (le_refl 1)).norm.const_mul ‖g‖
          · exact hg.mono fun x hx ↦
              (le_abs_self ((g : ℝ → ℝ) x * (operatorA (operatorAStar g) : ℝ → ℝ) x)).trans
                (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
        refine hint.trans ?_
        rw [MeasureTheory.integral_const_mul, ← L1.norm_eq_integral_norm]
        calc ‖g‖ * ‖operatorA (operatorAStar g)‖
            ≤ ‖g‖ * (‖operatorA‖ * ‖operatorAStar g‖) :=
              mul_le_mul_of_nonneg_left (operatorA.le_opNorm _) (norm_nonneg g)
          _ = ‖operatorA‖ * ‖g‖ * ‖operatorAStar g‖ := by ring
      have hpos : 0 < ‖operatorAStar g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
      nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    let sgnFn : ℝ → ℝ := fun x ↦ Real.sign ((operatorA f : ℝ → ℝ) x)
    have hmeas_sign : Measurable Real.sign := by
      change Measurable fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0
      exact Measurable.ite measurableSet_Iio measurable_const
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
    have hsgn_mem : MemLp sgnFn ∞ (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      refine MemLp.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
      · exact (hmeas_sign.comp_aemeasurable
          (Lp.aestronglyMeasurable _).aemeasurable).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        rcases lt_trichotomy ((operatorA f : ℝ → ℝ) x) 0 with h | h | h
        · simp [sgnFn, Real.sign_of_neg h]
        · simp [sgnFn, h]
        · simp [sgnFn, Real.sign_of_pos h]
    let g := hsgn_mem.toLp sgnFn
    have hg_norm : ‖g‖ ≤ 1 := by
      refine (Lp.norm_le_of_ae_bound zero_le_one ?_).trans (by simp)
      filter_upwards [hsgn_mem.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs]
      rcases lt_trichotomy ((operatorA f : ℝ → ℝ) x) 0 with h | h | h
      · simp [sgnFn, Real.sign_of_neg h]
      · simp [sgnFn, h]
      · simp [sgnFn, Real.sign_of_pos h]
    have hL1 : ‖operatorA f‖ = ⟪operatorAStar g, f⟫_ℝ := by
      rw [L1.norm_eq_integral_norm, inner_operatorAStar_eq]
      refine integral_congr_ae ?_
      filter_upwards [hsgn_mem.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs]
      rcases lt_trichotomy ((operatorA f : ℝ → ℝ) x) 0 with h | h | h
      · simp [sgnFn, Real.sign_of_neg h, abs_of_neg h]
      · simp [sgnFn, h]
      · simp [sgnFn, Real.sign_of_pos h, abs_of_pos h]
    calc ‖operatorA f‖
        = ⟪operatorAStar g, f⟫_ℝ := hL1
      _ ≤ ‖operatorAStar g‖ * ‖f‖ := real_inner_le_norm _ _
      _ ≤ (‖operatorAStar‖ * ‖g‖) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (operatorAStar.le_opNorm g) (norm_nonneg f)
      _ ≤ (‖operatorAStar‖ * 1) * ‖f‖ := by
          gcongr
      _ = ‖operatorAStar‖ * ‖f‖ := by ring

/-! ### Lemma 2.2(i)--(ii): `D^2 : X \to \mathcal{P}_2^\perp` and `C_*` -/

/-! ### Iterated Fubini lemmas on intervals -/

private lemma integral_integral_left_eq {a x : ℝ} (hax : a ≤ x) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a x) volume) :
    ∫ t in a..x, ∫ s in a..t, f s = ∫ s in a..x, (x - s) * f s := by
  let μ := volume.restrict (Ioc a x)
  have : IsFiniteMeasure μ := ⟨by simp⟩
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  let g : ℝ × ℝ → ℝ := S.indicator (fun p ↦ f p.2)
  have hg_int : Integrable g (μ.prod μ) := by
    refine Integrable.indicator ?_ hS
    have h1 : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * f p.2) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod hf
    simpa only [one_mul] using h1
  have hswap := MeasureTheory.integral_integral_swap (f := Function.curry g) hg_int
  have hlhs : ∫ t, ∫ s, g (t, s) ∂μ ∂μ = ∫ t in a..x, ∫ s in a..t, f s := by
    rw [intervalIntegral.integral_of_le hax]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_))
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1.le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hst : s ≤ t
    · by_cases has : a < s
      · have hs2 : s ∈ Ioc a x := ⟨has, hst.trans ht.2⟩
        have hs3 : s ∈ Ioc a t := ⟨has, hst⟩
        simp [g, S, hs2, hs3, not_lt.2 hst]
      · have hs2 : s ∉ Ioc a x := fun h ↦ has h.1
        have hs3 : s ∉ Ioc a t := fun h ↦ has h.1
        simp [g, S, hs2, hs3]
    · have hs1 : (t, s) ∉ S := hst
      have hs2 : s ∉ Ioc a t := fun h ↦ hst h.2
      simp [g, S, hs1, hs2]
  have hrhs : ∫ s, ∫ t, g (t, s) ∂μ ∂μ = ∫ s in a..x, (x - s) * f s := by
    rw [intervalIntegral.integral_of_le hax]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_))
    dsimp only
    have hind : (fun t ↦ g (t, s)) = (Ici s).indicator (fun _ ↦ f s) := by
      ext t
      by_cases hst : s ≤ t
      · have hs1 : (t, s) ∈ S := hst
        simp [g, S, hs1, hst]
      · have hs1 : (t, s) ∉ S := hst
        simp [g, S, hs1, hst]
    have hinter : Ioc a x ∩ Ici s = Icc s x := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, htx⟩, hst⟩
        exact ⟨hst, htx⟩
      · rintro ⟨hst, htx⟩
        exact ⟨⟨hs.1.trans_le hst, htx⟩, hst⟩
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, inter_comm, hinter,
      MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hs.2, smul_eq_mul]
  rw [← hlhs, ← hrhs]
  exact hswap

private lemma integral_ramp_integral_left_eq {a x : ℝ} (hax : a ≤ x) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a x) volume) :
    ∫ t in a..x, ∫ s in a..t, (t - s) * f s = ∫ s in a..x, ((x - s) ^ 2 / 2) * f s := by
  let μ := volume.restrict (Ioc a x)
  have : IsFiniteMeasure μ := ⟨by simp⟩
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  let g : ℝ × ℝ → ℝ := S.indicator (fun p ↦ (p.1 - p.2) * f p.2)
  have hg_int : Integrable g (μ.prod μ) := by
    refine Integrable.indicator ?_ hS
    have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 * f p.2) (μ.prod μ) :=
      (continuous_id.integrableOn_Ioc (a := a) (b := x)).mul_prod hf
    have hsf : Integrable (fun s ↦ s * f s) μ := by
      refine hf.bdd_mul (c := |a| + |x|) (continuous_id.aestronglyMeasurable) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.1, neg_abs_le a, abs_nonneg x],
        by linarith [hs.2, le_abs_self x, abs_nonneg a]⟩
    have h2 : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (p.2 * f p.2)) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod hsf
    have hsub : (fun p : ℝ × ℝ ↦ (p.1 - p.2) * f p.2) =
        fun p ↦ p.1 * f p.2 - (1 : ℝ) * (p.2 * f p.2) := by
      ext p; ring
    rw [hsub]
    exact h1.sub h2
  have hswap := MeasureTheory.integral_integral_swap (f := Function.curry g) hg_int
  have hlhs : ∫ t, ∫ s, g (t, s) ∂μ ∂μ = ∫ t in a..x, ∫ s in a..t, (t - s) * f s := by
    rw [intervalIntegral.integral_of_le hax]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_))
    dsimp only
    rw [intervalIntegral.integral_of_le ht.1.le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    by_cases hst : s ≤ t
    · by_cases has : a < s
      · have hs2 : s ∈ Ioc a x := ⟨has, hst.trans ht.2⟩
        have hs3 : s ∈ Ioc a t := ⟨has, hst⟩
        simp [g, S, hs2, hs3, not_lt.2 hst]
      · have hs2 : s ∉ Ioc a x := fun h ↦ has h.1
        have hs3 : s ∉ Ioc a t := fun h ↦ has h.1
        simp [g, S, hs2, hs3]
    · have hs1 : (t, s) ∉ S := hst
      have hs2 : s ∉ Ioc a t := fun h ↦ hst h.2
      simp [g, S, hs1, hs2]
  have hrhs : ∫ s, ∫ t, g (t, s) ∂μ ∂μ = ∫ s in a..x, ((x - s) ^ 2 / 2) * f s := by
    rw [intervalIntegral.integral_of_le hax]
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_))
    dsimp only
    have hind : (fun t ↦ g (t, s)) = (Ici s).indicator (fun t ↦ (t - s) * f s) := by
      ext t
      by_cases hst : s ≤ t
      · have hs1 : (t, s) ∈ S := hst
        simp [g, S, hs1, hst]
      · have hs1 : (t, s) ∉ S := hst
        simp [g, S, hs1, hst]
    have hinter : Ioc a x ∩ Ici s = Icc s x := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, htx⟩, hst⟩
        exact ⟨hst, htx⟩
      · rintro ⟨hst, htx⟩
        exact ⟨⟨hs.1.trans_le hst, htx⟩, hst⟩
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, inter_comm, hinter,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const]
    have hd : ∀ t ∈ uIcc s x, HasDerivAt (fun r : ℝ ↦ (r - s) ^ 2 / 2) (t - s) t := by
      intro t _
      have h1 : HasDerivAt (fun r : ℝ ↦ r - s) 1 t := (hasDerivAt_id t).sub_const s
      convert ((h1.pow 2).div_const (2 : ℝ)) using 1
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  rw [← hlhs, ← hrhs]
  exact hswap

private lemma integrableOn_operatorD2_Ioc (V : spaceX) :
    IntegrableOn (operatorD2 V : ℝ → ℝ) (Ioc (-1 : ℝ) 1) volume := by
  have hint : IntegrableOn (operatorD2 V : ℝ → ℝ) (Ioo (-1 : ℝ) 1) volume :=
    (Lp.memLp _).integrable one_le_two
  exact hint.congr_set_ae (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := (1 : ℝ))).symm

private lemma spaceX_ftc_equations (V : spaceX) :
    (∫ t in (-1 : ℝ)..1, (operatorD2 V : ℝ → ℝ) t = 0) ∧
    (∫ t in (-1 : ℝ)..1, (1 - t) * (operatorD2 V : ℝ → ℝ) t = 0) ∧
    (∫ t in (-1 : ℝ)..1, ((1 - t) ^ 2 / 2) * (operatorD2 V : ℝ → ℝ) t = 0) := by
  have hV0_trace := V.2.1
  rw [W1p.intervalTraceL_apply] at hV0_trace
  have hV0_L : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.firstOrderL 1 V.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 := congrArg Prod.fst hV0_trace
  have hV0_R : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.firstOrderL 1 V.1) ⟨1, right_mem_Icc.2 (by norm_num)⟩ = 0 := congrArg Prod.snd hV0_trace
  have hV1_trace := V.2.2.1
  rw [W1p.intervalTraceL_apply] at hV1_trace
  have hV1_L : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.derivW1pL (-1) 1 2 V.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 :=
    congrArg Prod.fst hV1_trace
  have hV1_R : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.derivW1pL (-1) 1 2 V.1) ⟨1, right_mem_Icc.2 (by norm_num)⟩ = 0 :=
    congrArg Prod.snd hV1_trace
  let v0 : ℝ → ℝ := fun t ↦
    W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.firstOrderL 1 V.1) (projIcc (-1) 1 (by norm_num) t)
  let v1 : ℝ → ℝ := fun t ↦
    W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.derivW1pL (-1) 1 2 V.1) (projIcc (-1) 1 (by norm_num) t)
  have hv1_ftc : ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 →
      ∫ t in a..b, (operatorD2 V : ℝ → ℝ) t = v1 b - v1 a := by
    intro a b ha hb
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub (by norm_num : (-1 : ℝ) < 1)
      (Wkp.derivW1pL (-1) 1 2 V.1) ⟨a, ha⟩ ⟨b, hb⟩
    have hgrad : (W1p.gradient (Wkp.derivW1pL (-1) 1 2 V.1) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)] (operatorD2 V : ℝ → ℝ) := by
      filter_upwards [Wkp.gradient_derivW1pL_ae V.1, sobolevDerivL_two_two_ae (-1) 1 2 V.1] with
        t ht1 ht2
      rw [ht1, ← ht2]
      rfl
    have hcongr : ∫ t in a..b, (operatorD2 V : ℝ → ℝ) t =
        ∫ t in a..b, (W1p.gradient (Wkp.derivW1pL (-1) 1 2 V.1) : ℝ → ℝ) t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.2 (by simp)
      have ha1 : -1 ≤ min a b := le_min (mem_Icc.1 ha).1 (mem_Icc.1 hb).1
      have hb1 : max a b ≤ 1 := max_le (mem_Icc.1 ha).2 (mem_Icc.1 hb).2
      filter_upwards [hae, hne1] with t ht ht1 htI
      rw [uIoc] at htI
      have ht' := mem_Ioc.1 htI
      exact (ht ⟨ha1.trans_lt ht'.1, lt_of_le_of_ne (ht'.2.trans hb1) ht1⟩).symm
    rw [hcongr, hftc]
    simp only [v1, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) ha,
      projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hb]
  have hv0_ftc : ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 →
      ∫ t in a..b, v1 t = v0 b - v0 a := by
    intro a b ha hb
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub (by norm_num : (-1 : ℝ) < 1)
      (Wkp.firstOrderL 1 V.1) ⟨a, ha⟩ ⟨b, hb⟩
    have hgrad : (W1p.gradient (Wkp.firstOrderL 1 V.1) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)] v1 := by
      rw [Wkp.firstOrderL_apply, Wkp.firstOrder_one]
      filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL
        (by norm_num : (-1 : ℝ) < 1) V.1] with t ht
      rw [ht, Wkp.derivIntervalRepresentativeL_def]
    have hcongr : ∫ t in a..b, v1 t =
        ∫ t in a..b, (W1p.gradient (Wkp.firstOrderL 1 V.1) : ℝ → ℝ) t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.2 (by simp)
      have ha1 : -1 ≤ min a b := le_min (mem_Icc.1 ha).1 (mem_Icc.1 hb).1
      have hb1 : max a b ≤ 1 := max_le (mem_Icc.1 ha).2 (mem_Icc.1 hb).2
      filter_upwards [hae, hne1] with t ht ht1 htI
      rw [uIoc] at htI
      have ht' := mem_Ioc.1 htI
      exact (ht ⟨ha1.trans_lt ht'.1, lt_of_le_of_ne (ht'.2.trans hb1) ht1⟩).symm
    rw [hcongr, hftc]
    simp only [v0, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) ha,
      projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hb]
  have hv0_m1 : v0 (-1) = 0 := by simp [v0, hV0_L]
  have hv0_p1 : v0 1 = 0 := by simp [v0, hV0_R]
  have hv1_m1 : v1 (-1) = 0 := by simp [v1, hV1_L]
  have hv1_p1 : v1 1 = 0 := by simp [v1, hV1_R]
  have h1 : ∫ t in (-1 : ℝ)..1, (operatorD2 V : ℝ → ℝ) t = 0 := by
    rw [hv1_ftc (-1) 1 (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)),
      hv1_p1, hv1_m1, sub_zero]
  have hv1_eq : ∀ t ∈ Icc (-1 : ℝ) 1, v1 t = ∫ s in (-1 : ℝ)..t, (operatorD2 V : ℝ → ℝ) s := by
    intro t ht
    rw [hv1_ftc (-1) t (left_mem_Icc.2 (by norm_num)) ht, hv1_m1, sub_zero]
  have h2 : ∫ t in (-1 : ℝ)..1, (1 - t) * (operatorD2 V : ℝ → ℝ) t = 0 := by
    rw [← integral_integral_left_eq (by norm_num : (-1 : ℝ) ≤ 1) (integrableOn_operatorD2_Ioc V)]
    have hcongr : ∫ t in (-1 : ℝ)..1, ∫ s in (-1 : ℝ)..t, (operatorD2 V : ℝ → ℝ) s =
        ∫ t in (-1 : ℝ)..1, v1 t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      exact (hv1_eq t ht).symm
    rw [hcongr, hv0_ftc (-1) 1 (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)),
      hv0_p1, hv0_m1, sub_zero]
  have hv0_eq : ∀ t ∈ Icc (-1 : ℝ) 1,
      v0 t = ∫ s in (-1 : ℝ)..t, (t - s) * (operatorD2 V : ℝ → ℝ) s := by
    intro t ht
    rw [← integral_integral_left_eq (mem_Icc.1 ht).1
      ((integrableOn_operatorD2_Ioc V).mono_set (Ioc_subset_Ioc_right (mem_Icc.1 ht).2))]
    have hcongr : ∫ r in (-1 : ℝ)..t, ∫ s in (-1 : ℝ)..r, (operatorD2 V : ℝ → ℝ) s =
        ∫ r in (-1 : ℝ)..t, v1 r := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (mem_Icc.1 ht).1] at hr
      exact (hv1_eq r (mem_Icc.2 ⟨hr.1, hr.2.trans (mem_Icc.1 ht).2⟩)).symm
    rw [hcongr, hv0_ftc (-1) t (left_mem_Icc.2 (by norm_num)) ht, hv0_m1, sub_zero]
  have h3 : ∫ t in (-1 : ℝ)..1, ((1 - t) ^ 2 / 2) * (operatorD2 V : ℝ → ℝ) t = 0 := by
    rw [← integral_ramp_integral_left_eq (by norm_num : (-1 : ℝ) ≤ 1)
      (integrableOn_operatorD2_Ioc V)]
    have hcongr : ∫ t in (-1 : ℝ)..1, ∫ s in (-1 : ℝ)..t, (t - s) * (operatorD2 V : ℝ → ℝ) s =
        ∫ t in (-1 : ℝ)..1, v0 t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      exact (hv0_eq t ht).symm
    rw [hcongr, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume)]
    have hae : v0 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (Wkp.value 2 V.1 : ℝ → ℝ) := by
      rw [← Wkp.value_firstOrder 1 V.1, ← Wkp.firstOrderL_apply]
      exact (W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 V.1)).symm
    rw [integral_congr_ae hae, V.2.2.2]
  exact ⟨h1, h2, h3⟩

theorem operatorD2_mem_orthogonal (V : spaceX) :
    operatorD2 V ∈ poly2Submoduleᗮ := by
  obtain ⟨h1, h2, h3⟩ := spaceX_ftc_equations V
  have hint_const : IntervalIntegrable (operatorD2 V : ℝ → ℝ) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).2
      (integrableOn_operatorD2_Ioc V)
  have hint_id : IntervalIntegrable (fun t : ℝ ↦ t * (operatorD2 V : ℝ → ℝ) t) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine (integrableOn_operatorD2_Ioc V).bdd_mul (c := 1) continuous_id.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨ht.1.le, ht.2⟩
  have hint_sq :
      IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * (operatorD2 V : ℝ → ℝ) t) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine (integrableOn_operatorD2_Ioc V).bdd_mul (c := 1)
      (by fun_prop : Continuous (fun t : ℝ ↦ t ^ 2)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    nlinarith [ht.1, ht.2]
  have he0 : ⟪operatorD2 V, poly2Lp 1 0 0⟫_ℝ = 0 := by
    rw [inner_poly2Lp_right]
    simpa [poly2Fn] using h1
  have he1 : ⟪operatorD2 V, poly2Lp 0 1 0⟫_ℝ = 0 := by
    rw [inner_poly2Lp_right]
    have hsub : ∫ t in (-1 : ℝ)..1, (1 - t) * (operatorD2 V : ℝ → ℝ) t =
        (∫ t in (-1 : ℝ)..1, (operatorD2 V : ℝ → ℝ) t) -
        (∫ t in (-1 : ℝ)..1, t * (operatorD2 V : ℝ → ℝ) t) := by
      have hfn : ∀ t : ℝ, (1 - t) * (operatorD2 V : ℝ → ℝ) t =
          (operatorD2 V : ℝ → ℝ) t - t * (operatorD2 V : ℝ → ℝ) t := fun t ↦ by ring
      simp_rw [hfn]
      exact intervalIntegral.integral_sub hint_const hint_id
    rw [hsub, h1, zero_sub, neg_eq_zero] at h2
    simpa [poly2Fn, mul_comm] using h2
  have he2 : ⟪operatorD2 V, poly2Lp 0 0 1⟫_ℝ = 0 := by
    rw [inner_poly2Lp_right]
    have hsub : ∫ t in (-1 : ℝ)..1, ((1 - t) ^ 2 / 2) * (operatorD2 V : ℝ → ℝ) t =
        (1 / 2 : ℝ) * (∫ t in (-1 : ℝ)..1, (operatorD2 V : ℝ → ℝ) t) -
        (∫ t in (-1 : ℝ)..1, t * (operatorD2 V : ℝ → ℝ) t) +
        (1 / 2 : ℝ) * (∫ t in (-1 : ℝ)..1, t ^ 2 * (operatorD2 V : ℝ → ℝ) t) := by
      have hfn : ∀ t : ℝ, ((1 - t) ^ 2 / 2) * (operatorD2 V : ℝ → ℝ) t =
          (1 / 2 : ℝ) * (operatorD2 V : ℝ → ℝ) t - t * (operatorD2 V : ℝ → ℝ) t +
          (1 / 2 : ℝ) * (t ^ 2 * (operatorD2 V : ℝ → ℝ) t) := fun t ↦ by ring
      simp_rw [hfn]
      rw [intervalIntegral.integral_add (hint_const.const_mul (1 / 2) |>.sub hint_id)
        (hint_sq.const_mul (1 / 2)),
        intervalIntegral.integral_sub (hint_const.const_mul (1 / 2)) hint_id,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have ht1 : ∫ t in (-1 : ℝ)..1, t * (operatorD2 V : ℝ → ℝ) t = 0 := by
      rw [inner_poly2Lp_right] at he1
      simpa [poly2Fn, mul_comm] using he1
    rw [hsub, h1, ht1] at h3
    have ht2 : ∫ t in (-1 : ℝ)..1, t ^ 2 * (operatorD2 V : ℝ → ℝ) t = 0 := by linarith
    simpa [poly2Fn, mul_comm] using ht2
  rw [Submodule.mem_orthogonal']
  intro u hu
  refine Submodule.span_induction (fun v hv ↦ ?_) (inner_zero_right _)
    (fun v w _ _ hv hw ↦ by rw [inner_add_right, hv, hw, add_zero])
    (fun c v _ hv ↦ by rw [inner_smul_right, hv, mul_zero]) hu
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · exact he0
  · exact he1
  · exact he2

/-- Lemma 2.2(i): `D^2` maps `X` bijectively onto `\mathcal{P}_2^\perp`
with `(D^2)^{-1} = A|_{\mathcal{P}_2^\perp}`. -/
theorem operatorD2_bijective_onto_orthogonal :
    Set.BijOn operatorD2 Set.univ (poly2Submoduleᗮ : Set _) := by
  refine ⟨fun V _ ↦ operatorD2_mem_orthogonal V, ?_, ?_⟩
  · intro U _ V _ hUV
    have hker : operatorD2 (U - V) = 0 := by rw [map_sub, hUV, sub_self]
    suffices h0 : ∀ W : spaceX, operatorD2 W = 0 → W = 0 by
      exact sub_eq_zero.1 (h0 (U - V) hker)
    intro W hW
    have hW1_trace := W.2.2.1
    rw [W1p.intervalTraceL_apply] at hW1_trace
    have hV1_L : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.derivW1pL (-1) 1 2 W.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 :=
      congrArg Prod.fst hW1_trace
    have hW0_trace := W.2.1
    rw [W1p.intervalTraceL_apply] at hW0_trace
    have hV0_L : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 W.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 :=
      congrArg Prod.fst hW0_trace
    have hv1_zero : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.derivW1pL (-1) 1 2 W.1) = 0 := by
      ext t
      rw [ContinuousMap.zero_apply]
      have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub (by norm_num : (-1 : ℝ) < 1)
        (Wkp.derivW1pL (-1) 1 2 W.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ t
      have hW_ae : (sobolevDerivL (-1) 1 2 2 2 le_rfl W.1 : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo (-1 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
        rw [← operatorD2_apply, hW]
        exact Lp.coeFn_zero ℝ 2 _
      have hgrad : (W1p.gradient (Wkp.derivW1pL (-1) 1 2 W.1) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo (-1 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Wkp.gradient_derivW1pL_ae W.1, sobolevDerivL_two_two_ae (-1) 1 2 W.1,
          hW_ae] with s hs1 hs2 hs3
        rw [hs1, ← hs2, hs3]
      have hint0 : ∫ s in (-1 : ℝ)..t.1,
          (W1p.gradient (Wkp.derivW1pL (-1) 1 2 W.1) : ℝ → ℝ) s = 0 := by
        rw [intervalIntegral.integral_congr_ae ?_, intervalIntegral.integral_zero]
        have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad
        have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.2 (by simp)
        filter_upwards [hae, hne1] with s hs hs1 hsI
        rw [uIoc_of_le (mem_Icc.1 t.2).1] at hsI
        have hs' := mem_Ioc.1 hsI
        exact hs ⟨hs'.1, lt_of_le_of_ne (hs'.2.trans (mem_Icc.1 t.2).2) hs1⟩
      rw [hint0, hV1_L, sub_zero] at hftc
      exact hftc.symm
    have hv0_zero : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 W.1) = 0 := by
      ext t
      rw [ContinuousMap.zero_apply]
      have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 W.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ t
      have hgrad : (W1p.gradient (Wkp.firstOrderL 1 W.1) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo (-1 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
        rw [Wkp.firstOrderL_apply, Wkp.firstOrder_one]
        filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL
          (by norm_num : (-1 : ℝ) < 1) W.1] with s hs
        rw [hs, Wkp.derivIntervalRepresentativeL_def, hv1_zero, ContinuousMap.zero_apply]
      have hint0 : ∫ s in (-1 : ℝ)..t.1,
          (W1p.gradient (Wkp.firstOrderL 1 W.1) : ℝ → ℝ) s = 0 := by
        rw [intervalIntegral.integral_congr_ae ?_, intervalIntegral.integral_zero]
        have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad
        have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.2 (by simp)
        filter_upwards [hae, hne1] with s hs hs1 hsI
        rw [uIoc_of_le (mem_Icc.1 t.2).1] at hsI
        have hs' := mem_Ioc.1 hsI
        exact hs ⟨hs'.1, lt_of_le_of_ne (hs'.2.trans (mem_Icc.1 t.2).2) hs1⟩
      rw [hint0, hV0_L, sub_zero] at hftc
      exact hftc.symm
    have hw1 : Wkp.firstOrderL 1 W.1 = 0 :=
      W1p.intervalRepresentativeL_injective (by norm_num : (-1 : ℝ) < 1)
        (hv0_zero.trans (map_zero _).symm)
    have hval : Wkp.value 2 W.1 = Wkp.value 2 (0 : Wkp volume symmIoo 2 2) := by
      rw [← Wkp.value_firstOrder 1 W.1, ← Wkp.firstOrderL_apply, hw1, ← W1p.valueL_apply, map_zero,
        ← Wkp.valueL_apply, map_zero]
    exact Subtype.ext (Wkp.ext 2 hval)
  · intro f hf
    obtain ⟨V0, hV0_rep, hV1_rep, hV2_eq⟩ :=
      exists_wkp2_of_primitive (by norm_num : (-1 : ℝ) < 1) (Lp.memLp f)
    have hf_ioc : IntegrableOn (f : ℝ → ℝ) (Ioc (-1 : ℝ) 1) volume := by
      have hint : IntegrableOn (f : ℝ → ℝ) (Ioo (-1 : ℝ) 1) volume :=
        (Lp.memLp f).integrable one_le_two
      exact hint.congr_set_ae (Ioo_ae_eq_Ioc (a := (-1 : ℝ)) (b := (1 : ℝ))).symm
    have hf_0 : ∫ s in (-1 : ℝ)..1, (f : ℝ → ℝ) s = 0 := by
      have h0 : ⟪poly2Lp 1 0 0, f⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (poly2Lp_mem_poly2Submodule 1 0 0) hf
      rw [real_inner_comm, inner_poly2Lp_right] at h0
      simpa [poly2Fn] using h0
    have hf_1 : ∫ s in (-1 : ℝ)..1, s * (f : ℝ → ℝ) s = 0 := by
      have h1 : ⟪poly2Lp 0 1 0, f⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (poly2Lp_mem_poly2Submodule 0 1 0) hf
      rw [real_inner_comm, inner_poly2Lp_right] at h1
      simpa [poly2Fn, mul_comm] using h1
    have hf_2 : ∫ s in (-1 : ℝ)..1, s ^ 2 * (f : ℝ → ℝ) s = 0 := by
      have h2 : ⟪poly2Lp 0 0 1, f⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (poly2Lp_mem_poly2Submodule 0 0 1) hf
      rw [real_inner_comm, inner_poly2Lp_right] at h2
      simpa [poly2Fn, mul_comm] using h2
    have hf_ii : IntervalIntegrable (f : ℝ → ℝ) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hf_ioc
    have hV0_mem : V0 ∈ spaceX := by
      refine ⟨?_, ?_, ?_⟩
      · rw [W1p.intervalTraceL_apply]
        refine Prod.ext ?_ ?_
        · rw [hV0_rep ⟨-1, left_mem_Icc.2 (by norm_num)⟩, intervalIntegral.integral_same]
        · rw [hV0_rep ⟨1, right_mem_Icc.2 (by norm_num)⟩,
            integral_integral_left_eq (by norm_num : (-1 : ℝ) ≤ 1) hf_ioc]
          have hfn : ∀ s : ℝ, (1 - s) * (f : ℝ → ℝ) s = (f : ℝ → ℝ) s - s * (f : ℝ → ℝ) s :=
            fun s ↦ by ring
          simp_rw [hfn]
          have hint1 : IntervalIntegrable (fun s ↦ s * (f : ℝ → ℝ) s) volume (-1) 1 := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
            refine hf_ioc.bdd_mul (c := 1) continuous_id.aestronglyMeasurable ?_
            refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨hs.1.le, hs.2⟩
          rw [intervalIntegral.integral_sub hf_ii hint1, hf_0, hf_1, sub_zero]
      · rw [W1p.intervalTraceL_apply]
        refine Prod.ext ?_ ?_
        · rw [hV1_rep ⟨-1, left_mem_Icc.2 (by norm_num)⟩, intervalIntegral.integral_same]
        · rw [hV1_rep ⟨1, right_mem_Icc.2 (by norm_num)⟩, hf_0]
      · have hae : (Wkp.value 2 V0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
            fun t ↦ ∫ s in (-1 : ℝ)..t, ∫ r in (-1 : ℝ)..s, (f : ℝ → ℝ) r := by
          rw [← Wkp.value_firstOrder 1 V0, ← Wkp.firstOrderL_apply]
          filter_upwards [W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
            (Wkp.firstOrderL 1 V0), ae_restrict_mem measurableSet_Ioo] with t ht hmem
          rw [ht, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem),
            hV0_rep ⟨t, Ioo_subset_Icc_self hmem⟩]
        rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have hcongr : ∫ t in (-1 : ℝ)..1, ∫ s in (-1 : ℝ)..t, ∫ r in (-1 : ℝ)..s, (f : ℝ → ℝ) r =
            ∫ t in (-1 : ℝ)..1, ∫ r in (-1 : ℝ)..t, (t - r) * (f : ℝ → ℝ) r := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
          exact integral_integral_left_eq (mem_Icc.1 ht).1
            (hf_ioc.mono_set (Ioc_subset_Ioc_right (mem_Icc.1 ht).2))
        rw [hcongr, integral_ramp_integral_left_eq (by norm_num : (-1 : ℝ) ≤ 1) hf_ioc]
        have hfn : ∀ s : ℝ, ((1 - s) ^ 2 / 2) * (f : ℝ → ℝ) s =
            (1 / 2 : ℝ) * (f : ℝ → ℝ) s - s * (f : ℝ → ℝ) s +
            (1 / 2 : ℝ) * (s ^ 2 * (f : ℝ → ℝ) s) := fun s ↦ by ring
        simp_rw [hfn]
        have hint1 : IntervalIntegrable (fun s ↦ s * (f : ℝ → ℝ) s) volume (-1) 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          refine hf_ioc.bdd_mul (c := 1) continuous_id.aestronglyMeasurable ?_
          refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨hs.1.le, hs.2⟩
        have hint2 : IntervalIntegrable (fun s ↦ s ^ 2 * (f : ℝ → ℝ) s) volume (-1) 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          refine hf_ioc.bdd_mul (c := 1)
            (by fun_prop : Continuous (fun s : ℝ ↦ s ^ 2)).aestronglyMeasurable ?_
          refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
          nlinarith [hs.1, hs.2]
        rw [intervalIntegral.integral_add
          ((hf_ii.const_mul (1 / 2)).sub hint1)
          (hint2.const_mul (1 / 2)),
          intervalIntegral.integral_sub (hf_ii.const_mul (1 / 2)) hint1,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hf_0, hf_1, hf_2]
        ring
    refine ⟨⟨V0, hV0_mem⟩, trivial, ?_⟩
    change sobolevDerivL (-1) 1 2 2 2 le_rfl V0 = f
    rw [hV2_eq, Lp.toLp_coeFn]

/-- Lemma 2.2(i): for every `V \in X`, `A(D^2 V) = V` in `L^1(-1, 1)`. -/
theorem operatorA_comp_operatorD2 (V : spaceX) :
    (operatorA (operatorD2 V) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      (Wkp.value 2 V.1 : ℝ → ℝ) := by
  have hD2_orth : operatorD2 V ∈ poly2Submoduleᗮ := operatorD2_mem_orthogonal V
  have hV0_trace := V.2.1
  rw [W1p.intervalTraceL_apply] at hV0_trace
  have hV0_L : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.firstOrderL 1 V.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 := congrArg Prod.fst hV0_trace
  have hV1_trace := V.2.2.1
  rw [W1p.intervalTraceL_apply] at hV1_trace
  have hV1_L : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.derivW1pL (-1) 1 2 V.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 :=
    congrArg Prod.fst hV1_trace
  rw [← Wkp.value_firstOrder 1 V.1, ← Wkp.firstOrderL_apply]
  filter_upwards [operatorA_coeFn_ae (operatorD2 V),
    W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.firstOrderL 1 V.1), ae_restrict_mem measurableSet_Ioo] with x hxA hxV hxI
  rw [hxA, hxV, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hxI)]
  have hinner : ⟪projRampR x, operatorD2 V⟫_ℝ = ⟪rampPhi x, operatorD2 V⟫_ℝ :=
    inner_orthProjPoly2_eq_left hD2_orth
  rw [hinner, L2.inner_def]
  have hae_phi : (fun t ↦ ⟪(rampPhi x : ℝ → ℝ) t, (operatorD2 V : ℝ → ℝ) t⟫_ℝ) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ rampPhiFn x t * (operatorD2 V : ℝ → ℝ) t := by
    filter_upwards [rampPhi_coeFn_ae x] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae_phi, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (b := x) (by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (mem_Ioo.1 hxI).1.le]
        refine ((integrableOn_operatorD2_Ioc V).mono_set
          (Ioc_subset_Ioc_right (mem_Ioo.1 hxI).2.le)).bdd_mul (c := 2)
          (by unfold rampPhiFn; fun_prop : Continuous (rampPhiFn x)).aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_)
        rw [Real.norm_eq_abs, rampPhiFn, abs_le]
        exact ⟨by linarith [ht.2, le_max_right (x - t) 0],
          max_le (by linarith [ht.1, (mem_Ioo.1 hxI).2]) (by norm_num)⟩)
      (by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (mem_Ioo.1 hxI).2.le]
        refine ((integrableOn_operatorD2_Ioc V).mono_set
          (Ioc_subset_Ioc_left (mem_Ioo.1 hxI).1.le)).bdd_mul (c := 0)
          (by unfold rampPhiFn; fun_prop : Continuous (rampPhiFn x)).aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_)
        rw [Real.norm_eq_abs, rampPhiFn, max_eq_right (sub_nonpos.2 ht.1.le), abs_zero])]
  have hright0 : ∫ t in x..1, rampPhiFn x t * (operatorD2 V : ℝ → ℝ) t = 0 := by
    have hcongr : ∫ t in x..1, rampPhiFn x t * (operatorD2 V : ℝ → ℝ) t = ∫ _ in x..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (mem_Ioo.1 hxI).2.le] at ht
      simp [rampPhiFn, max_eq_right (sub_nonpos.2 ht.1)]
    rw [hcongr, intervalIntegral.integral_zero]
  have hleft_eq : ∫ t in (-1 : ℝ)..x, rampPhiFn x t * (operatorD2 V : ℝ → ℝ) t =
      ∫ t in (-1 : ℝ)..x, (x - t) * (operatorD2 V : ℝ → ℝ) t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (mem_Ioo.1 hxI).1.le] at ht
    simp [rampPhiFn, max_eq_left (sub_nonneg.2 ht.2)]
  rw [hright0, add_zero, hleft_eq,
    ← integral_integral_left_eq (mem_Ioo.1 hxI).1.le
      ((integrableOn_operatorD2_Ioc V).mono_set (Ioc_subset_Ioc_right (mem_Ioo.1 hxI).2.le))]
  have hinner_v1 : ∀ t ∈ uIcc (-1 : ℝ) x,
      ∫ s in (-1 : ℝ)..t, (operatorD2 V : ℝ → ℝ) s =
        W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
          (Wkp.derivW1pL (-1) 1 2 V.1) (projIcc (-1) 1 (by norm_num) t) := by
    intro t ht
    rw [uIcc_of_le (mem_Ioo.1 hxI).1.le] at ht
    have htIcc : t ∈ Icc (-1 : ℝ) 1 := mem_Icc.2 ⟨ht.1, ht.2.trans (mem_Ioo.1 hxI).2.le⟩
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub (by norm_num : (-1 : ℝ) < 1)
      (Wkp.derivW1pL (-1) 1 2 V.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩ ⟨t, htIcc⟩
    have hgrad : (W1p.gradient (Wkp.derivW1pL (-1) 1 2 V.1) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (-1 : ℝ) 1)] (operatorD2 V : ℝ → ℝ) := by
      filter_upwards [Wkp.gradient_derivW1pL_ae V.1, sobolevDerivL_two_two_ae (-1) 1 2 V.1] with
        s hs1 hs2
      rw [hs1, ← hs2]
      rfl
    have hcongr : ∫ s in (-1 : ℝ)..t, (operatorD2 V : ℝ → ℝ) s =
        ∫ s in (-1 : ℝ)..t, (W1p.gradient (Wkp.derivW1pL (-1) 1 2 V.1) : ℝ → ℝ) s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad
      filter_upwards [hae] with s hs hsI
      rw [uIoc_of_le ht.1] at hsI
      have hs' := mem_Ioc.1 hsI
      exact (hs ⟨hs'.1, hs'.2.trans_lt (ht.2.trans_lt (mem_Ioo.1 hxI).2)⟩).symm
    rw [hcongr, hftc, hV1_L, sub_zero, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) htIcc]
  rw [intervalIntegral.integral_congr hinner_v1]
  have hftc0 := W1p.integral_gradient_eq_intervalRepresentativeL_sub (by norm_num : (-1 : ℝ) < 1)
    (Wkp.firstOrderL 1 V.1) ⟨-1, left_mem_Icc.2 (by norm_num)⟩
    ⟨x, Ioo_subset_Icc_self hxI⟩
  have hgrad0 : (W1p.gradient (Wkp.firstOrderL 1 V.1) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)]
      fun t ↦ W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.derivW1pL (-1) 1 2 V.1) (projIcc (-1) 1 (by norm_num) t) := by
    rw [Wkp.firstOrderL_apply, Wkp.firstOrder_one]
    filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL
      (by norm_num : (-1 : ℝ) < 1) V.1] with t ht
    rw [ht, Wkp.derivIntervalRepresentativeL_def]
  have hcongr0 : ∫ t in (-1 : ℝ)..x,
      W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.derivW1pL (-1) 1 2 V.1) (projIcc (-1) 1 (by norm_num) t) =
      ∫ t in (-1 : ℝ)..x, (W1p.gradient (Wkp.firstOrderL 1 V.1) : ℝ → ℝ) t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 hgrad0
    filter_upwards [hae] with t ht htI
    rw [uIoc_of_le (mem_Ioo.1 hxI).1.le] at htI
    have ht' := mem_Ioc.1 htI
    exact (ht ⟨ht'.1, ht'.2.trans_lt (mem_Ioo.1 hxI).2⟩).symm
  rw [hcongr0, hftc0, hV0_L, sub_zero]

theorem operatorA_comp_orthProjPoly2 (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    operatorA (orthProjPoly2 f) = operatorA f := by
  apply Lp.ext
  filter_upwards [operatorA_coeFn_ae (orthProjPoly2 f), operatorA_coeFn_ae f] with x hx1 hx2
  rw [hx1, hx2]
  change ⟪projRampR x, f - projPoly2 f⟫_ℝ = ⟪projRampR x, f⟫_ℝ
  have hp : ⟪projRampR x, projPoly2 f⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (projPoly2_mem f) (projRampR_mem_orthogonal x)
  rw [inner_sub_right, hp, sub_zero]

/-- Lemma 2.2(ii): `C_* = \|A\|_{2\to 1}`. -/
theorem constantCStar_eq_opNorm_operatorA :
    constantCStar = ‖operatorA‖ := by
  have hquot_eq : ∀ V : spaceX,
      (∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 V.1 t|) / ‖operatorD2 V‖ =
        ‖operatorA (operatorD2 V)‖ / ‖operatorD2 V‖ := by
    intro V
    congr 1
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [operatorA_comp_operatorD2 V] with t ht
    rw [Real.norm_eq_abs, ht]
  refine le_antisymm ?_ ?_
  · rw [constantCStar_def]
    refine csSup_le ?_ ?_
    · obtain ⟨V, _, hV⟩ := operatorD2_bijective_onto_orthogonal.2.2
        (orthProjPoly2_mem_orthogonal (rampPhi 0))
      have hne : operatorD2 V ≠ 0 := by
        rw [hV]
        intro h0
        have hp : rampPhi 0 ∈ poly2Submodule := by
          have : rampPhi 0 - projPoly2 (rampPhi 0) = 0 := h0
          rw [sub_eq_zero] at this
          rw [this]
          exact projPoly2_mem (rampPhi 0)
        rcases Submodule.mem_span_insert.1 hp with ⟨a, z1, hz1, ha⟩
        rcases Submodule.mem_span_insert.1 hz1 with ⟨b, z2, hz2, hb⟩
        rw [Submodule.mem_span_singleton] at hz2
        rcases hz2 with ⟨c, rfl⟩
        have hae : (rampPhi 0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
            poly2Fn a b c := by
          rw [ha, hb]
          filter_upwards [Lp.coeFn_add (a • poly2Lp 1 0 0) (b • poly2Lp 0 1 0 + c • poly2Lp 0 0 1),
            Lp.coeFn_add (b • poly2Lp 0 1 0) (c • poly2Lp 0 0 1),
            Lp.coeFn_smul a (poly2Lp 1 0 0), Lp.coeFn_smul b (poly2Lp 0 1 0),
            Lp.coeFn_smul c (poly2Lp 0 0 1),
            poly2Lp_coeFn_ae 1 0 0, poly2Lp_coeFn_ae 0 1 0, poly2Lp_coeFn_ae 0 0 1] with
            t h2 h3 h4 h5 h6 h7 h8 h9
          rw [h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, Pi.smul_apply,
            h6, Pi.smul_apply, h7, h8, h9]
          simp only [poly2Fn, smul_eq_mul]
          ring
        have hcont : ContinuousOn (rampPhiFn 0) (Ioo (-1 : ℝ) 1) :=
          (by unfold rampPhiFn; fun_prop : Continuous (rampPhiFn 0)).continuousOn
        have hcont2 : ContinuousOn (poly2Fn a b c) (Ioo (-1 : ℝ) 1) :=
          (by unfold poly2Fn; fun_prop : Continuous (poly2Fn a b c)).continuousOn
        have heq_on : EqOn (rampPhiFn 0) (poly2Fn a b c) (Ioo (-1 : ℝ) 1) :=
          Measure.eqOn_open_of_ae_eq (rampPhi_coeFn_ae 0 |>.symm.trans hae) isOpen_Ioo hcont hcont2
        have hm := heq_on (by norm_num : (-1 / 2 : ℝ) ∈ Ioo (-1) 1)
        have h0' := heq_on (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)
        have hq := heq_on (by norm_num : (1 / 4 : ℝ) ∈ Ioo (-1) 1)
        have hp' := heq_on (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1) 1)
        simp only [rampPhiFn, poly2Fn] at hm h0' hq hp'
        norm_num at hm h0' hq hp'
        linarith
      have hVne : V ≠ 0 := fun h ↦ hne (by rw [h, map_zero])
      exact ⟨_, ⟨V, hVne, rfl⟩⟩
    · rintro r ⟨V, hV, rfl⟩
      rw [hquot_eq V]
      by_cases hD0 : ‖operatorD2 V‖ = 0
      · simp [hD0, norm_nonneg]
      · rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hD0))]
        exact operatorA.le_opNorm (operatorD2 V)
  · refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun f ↦ ?_
    · rw [constantCStar_def]
      refine Real.sSup_nonneg ?_
      rintro r ⟨V, _, rfl⟩
      exact div_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _) (norm_nonneg _)
    · have horth_mem : orthProjPoly2 f ∈ poly2Submoduleᗮ := orthProjPoly2_mem_orthogonal f
      obtain ⟨V, _, hV⟩ := operatorD2_bijective_onto_orthogonal.2.2 horth_mem
      have hAf : ‖operatorA f‖ = ‖operatorA (operatorD2 V)‖ := by
        rw [← operatorA_comp_orthProjPoly2 f, ← hV]
      by_cases hV0 : V = 0
      · have horth0 : orthProjPoly2 f = 0 := by rw [← hV, hV0, map_zero]
        rw [← operatorA_comp_orthProjPoly2 f, horth0, map_zero, norm_zero]
        exact mul_nonneg (Real.sSup_nonneg (by
          rintro r ⟨W, _, rfl⟩
          exact div_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
            (norm_nonneg _))) (norm_nonneg f)
      · have hDne : ‖operatorD2 V‖ ≠ 0 := by
          intro h0
          have hD0 : operatorD2 V = 0 := norm_eq_zero.1 h0
          exact hV0 (operatorD2_bijective_onto_orthogonal.2.1 trivial trivial
            (hD0.trans (map_zero _).symm))
        have hle_sup : (∫ t in Ioo (-1 : ℝ) 1, |Wkp.value 2 V.1 t|) / ‖operatorD2 V‖ ≤
            constantCStar := by
          rw [constantCStar_def]
          refine le_csSup ?_ ⟨V, hV0, rfl⟩
          refine ⟨2 * Real.sqrt (8 / 3), ?_⟩
          rintro r ⟨W, _, rfl⟩
          rw [hquot_eq W]
          by_cases hW0 : ‖operatorD2 W‖ = 0
          · rw [hW0, div_zero]
            positivity
          · rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hW0))]
            exact (operatorA.le_opNorm (operatorD2 W)).trans
              (mul_le_mul_of_nonneg_right norm_operatorA_le (norm_nonneg _))
        rw [hquot_eq V, div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hDne))] at hle_sup
        calc ‖operatorA f‖
            = ‖operatorA (operatorD2 V)‖ := hAf
          _ ≤ constantCStar * ‖operatorD2 V‖ := hle_sup
          _ = constantCStar * ‖orthProjPoly2 f‖ := by rw [hV]
          _ ≤ constantCStar * ‖f‖ :=
              mul_le_mul_of_nonneg_left (norm_orthProjPoly2_le f)
                (Real.sSup_nonneg (by
                  rintro r ⟨W, _, rfl⟩
                  exact div_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
                    (norm_nonneg _)))

end Papers.arxiv_2609_34516

end
