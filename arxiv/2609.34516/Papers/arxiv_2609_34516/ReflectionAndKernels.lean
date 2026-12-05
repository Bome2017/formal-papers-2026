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

public import Papers.arxiv_2609_34516.OperatorReduction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Reflection Symmetry, Odd--Even Decomposition of `A^*`, and Kernel Identities

This module defines the reflection operators `R_2 : L^2(-1, 1) \toL[\mathbb{R}] L^2(-1, 1)` and
`R_\infty : L^\infty(-1, 1) \toL[\mathbb{R}] L^\infty(-1, 1)`, proves Lemma 2.3, establishes the
orthogonal odd--even decomposition of `A^* g`, defines the Gram kernels `K`, `K_-`, `K_+` and
the
functions `\kappa_-`, `\kappa_+`, and proves the exact polynomial identities of Lemma 2.5.

## Main declarations

* `Papers.arxiv_2609_34516.reflectL2`, `Papers.arxiv_2609_34516.reflectLInfty`: reflection
  operators `R_2` and `R_\infty`.
* `Papers.arxiv_2609_34516.projPoly2_comm_reflectL2`,
  `Papers.arxiv_2609_34516.projRampR_neg`: Lemma 2.3.
* `Papers.arxiv_2609_34516.oddPart`, `Papers.arxiv_2609_34516.evenPart`,
  `Papers.arxiv_2609_34516.operatorAStar_comm_reflect`,
  `Papers.arxiv_2609_34516.norm_sq_operatorAStar_decomp`: Lemma 2.4.
* `Papers.arxiv_2609_34516.gramKernel`, `Papers.arxiv_2609_34516.gramKernelMinus`,
  `Papers.arxiv_2609_34516.gramKernelPlus`, `Papers.arxiv_2609_34516.kappaMinus`,
  `Papers.arxiv_2609_34516.kappaPlus`, `Papers.arxiv_2609_34516.polyP`: kernels and
  auxiliary polynomial (`\eqref{eq:K}`--`\eqref{eq:P}`).
* `Papers.arxiv_2609_34516.gramKernelMinus_eq`, `Papers.arxiv_2609_34516.gramKernelMinus_pos`,
  `Papers.arxiv_2609_34516.kappaMinus_eq`, `Papers.arxiv_2609_34516.kappaPlus_sq_eq`:
  Lemma 2.5.

## Source correspondence

* `article.tex` (`arXiv:2609.34516v1`):
  * `\eqref{eq:R2}`, `\eqref{eq:Rinfty}`, `\label{lem:reflection}`: `reflectL2`,
    `reflectLInfty`, `reflectL2_involutive`, `projPoly2_comm_reflectL2`, `projRampR_neg`.
  * `\eqref{eq:ag-bg}`, `\label{lem:adjoint-decomposition}`: `oddPart`, `evenPart`,
    `operatorAStar_comm_reflect`, `norm_sq_operatorAStar_decomp`.
  * `\eqref{eq:K}`, `\eqref{eq:Kpm}`, `\eqref{eq:kappa-pm}`, `\eqref{eq:P}`,
    `\label{lem:kernel-properties}`: `gramKernel`, `gramKernelMinus`, `gramKernelPlus`,
    `kappaMinus`, `kappaPlus`, `polyP`, `gramKernelMinus_eq`, `gramKernelMinus_pos`,
    `kappaMinus_eq`, `kappaPlus_sq_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2609_34516

open TauCeti

local instance instIsFiniteMeasureIooRefl :
    IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩

local instance instIsFiniteMeasureIooPos :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

private lemma ae_norm_coeFn_le_norm_top {μ : Measure ℝ} (g : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, ‖(g : ℝ → ℝ) x‖ ≤ ‖g‖ := by
  have hle : eLpNormEssSup (g : ℝ → ℝ) μ ≤ ENNReal.ofReal ‖g‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable g), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
  filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := (g : ℝ → ℝ)) (μ := μ)] with x hx
  have hx' : ‖(g : ℝ → ℝ) x‖ₑ ≤ ENNReal.ofReal ‖g‖ := hx.trans hle
  rw [← ofReal_norm] at hx'
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg g)).1 hx'

/-! ### Reflection operators `R_2` and `R_\infty` -/

private lemma volume_map_neg : Measure.map (Neg.neg : ℝ → ℝ) volume = volume := by
  have : IsLocallyFiniteMeasure (Measure.map (Neg.neg : ℝ → ℝ) volume) := by
    refine ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1),
      Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1), ?_⟩⟩
    rw [Measure.map_apply measurable_neg measurableSet_Ioo]
    have hpre' : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (x - 1) (x + 1) = Ioo (-x - 1) (-x + 1) := by
      ext t
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ht <;> constructor <;> linarith
    rw [hpre', Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
  rw [Measure.map_apply measurable_neg measurableSet_Ioc]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioc a b = Ico (-b) (-a) := by
    ext x
    simp only [mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> intro hx <;> constructor <;> linarith
  rw [hpre, Real.volume_Ico, Real.volume_Ioc]
  congr 1
  ring

private lemma measurePreserving_neg_IooM11 :
    MeasurePreserving (Neg.neg : ℝ → ℝ) (volume.restrict (Ioo (-1 : ℝ) 1))
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro ht <;> constructor <;> linarith
  refine ⟨measurable_neg, ?_⟩
  conv_lhs => rw [← hpre]
  rw [← Measure.restrict_map measurable_neg measurableSet_Ioo, volume_map_neg]

private lemma measurePreserving_neg_equiv_IooM11 :
    MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict (Ioo (-1 : ℝ) 1))
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  measurePreserving_neg_IooM11

/-- The reflection operator `(R_2 f)(t) = f(-t)` on `L^2(-1, 1)` (`\eqref{eq:R2}`). -/
def reflectL2 :
    Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((Lp.memLp f).comp_measurePreserving measurePreserving_neg_IooM11).toLp
          ((f : ℝ → ℝ) ∘ Neg.neg)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).comp_measurePreserving
            measurePreserving_neg_IooM11).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).comp_measurePreserving
            measurePreserving_neg_IooM11).toLp ((f : ℝ → ℝ) ∘ Neg.neg))
            (((Lp.memLp g).comp_measurePreserving
              measurePreserving_neg_IooM11).toLp ((g : ℝ → ℝ) ∘ Neg.neg)),
          ((Lp.memLp f).comp_measurePreserving measurePreserving_neg_IooM11).coeFn_toLp,
          ((Lp.memLp g).comp_measurePreserving measurePreserving_neg_IooM11).coeFn_toLp,
          measurePreserving_neg_IooM11.quasiMeasurePreserving.ae (Lp.coeFn_add f g)] with
          t h1 h4 h2 h3 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        simp only [Function.comp_apply]
        exact h5
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).comp_measurePreserving
            measurePreserving_neg_IooM11).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).comp_measurePreserving
            measurePreserving_neg_IooM11).toLp ((f : ℝ → ℝ) ∘ Neg.neg)),
          ((Lp.memLp f).comp_measurePreserving measurePreserving_neg_IooM11).coeFn_toLp,
          measurePreserving_neg_IooM11.quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with
          t h1 h4 h2 h3
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply]
        simp only [Function.comp_apply]
        rw [h3, Pi.smul_apply, h2, Function.comp_apply] }
    1 fun f ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, L2.inner_def,
        ← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun t ↦ ⟪(((Lp.memLp f).comp_measurePreserving
          measurePreserving_neg_IooM11).toLp ((f : ℝ → ℝ) ∘ Neg.neg) : ℝ → ℝ) t,
          (((Lp.memLp f).comp_measurePreserving
          measurePreserving_neg_IooM11).toLp ((f : ℝ → ℝ) ∘ Neg.neg) : ℝ → ℝ) t⟫_ℝ) =ᵐ[
          volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ ⟪(f : ℝ → ℝ) (-t), (f : ℝ → ℝ) (-t)⟫_ℝ := by
        filter_upwards [((Lp.memLp f).comp_measurePreserving
          measurePreserving_neg_IooM11).coeFn_toLp] with t ht
        rw [ht]
        rfl
      have hcomp := measurePreserving_neg_equiv_IooM11.integral_comp'
        (g := fun t ↦ ⟪(f : ℝ → ℝ) t, (f : ℝ → ℝ) t⟫_ℝ)
      simp only [MeasurableEquiv.neg_apply] at hcomp
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [integral_congr_ae hae, hcomp]

theorem reflectL2_coeFn_ae (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    (reflectL2 f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ (f : ℝ → ℝ) (-t) :=
  ((Lp.memLp f).comp_measurePreserving measurePreserving_neg_IooM11).coeFn_toLp

/-- Lemma 2.3(i): `R_2^2 = I`. -/
theorem reflectL2_involutive (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    reflectL2 (reflectL2 f) = f := by
  apply Lp.ext
  filter_upwards [reflectL2_coeFn_ae (reflectL2 f),
    measurePreserving_neg_IooM11.quasiMeasurePreserving.ae (reflectL2_coeFn_ae f)] with t h1 h2
  rw [h1, h2, neg_neg]

/-- Lemma 2.3(i): `\|R_2 f\|_{L^2(-1, 1)} = \|f\|_{L^2(-1, 1)}`. -/
theorem norm_reflectL2 (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ‖reflectL2 f‖ = ‖f‖ := by
  have hnorm : ‖reflectL2‖ ≤ 1 := by
    unfold reflectL2
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hle : ∀ u, ‖reflectL2 u‖ ≤ ‖u‖ := fun u ↦
    (reflectL2.le_opNorm u).trans (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))
  refine le_antisymm (hle f) ?_
  conv_lhs => rw [← reflectL2_involutive f]
  exact hle (reflectL2 f)

/-- Lemma 2.3(i): `R_2^* = R_2`. -/
theorem inner_reflectL2_left (f h : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ⟪reflectL2 f, h⟫_ℝ = ⟪f, reflectL2 h⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hae1 : (fun t ↦ ⟪(reflectL2 f : ℝ → ℝ) t, (h : ℝ → ℝ) t⟫_ℝ) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ (f : ℝ → ℝ) (-t) * (h : ℝ → ℝ) t := by
    filter_upwards [reflectL2_coeFn_ae f] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
  have hae2 : (fun t ↦ ⟪(f : ℝ → ℝ) t, (reflectL2 h : ℝ → ℝ) t⟫_ℝ) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ (f : ℝ → ℝ) t * (h : ℝ → ℝ) (-t) := by
    filter_upwards [reflectL2_coeFn_ae h] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae1, integral_congr_ae hae2,
    ← measurePreserving_neg_equiv_IooM11.integral_comp'
      (g := fun t ↦ (f : ℝ → ℝ) t * (h : ℝ → ℝ) (-t))]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp [MeasurableEquiv.neg_apply, neg_neg]

theorem reflectL2_poly2Lp (a b c : ℝ) :
    reflectL2 (poly2Lp a b c) = poly2Lp a (-b) c := by
  apply Lp.ext
  filter_upwards [reflectL2_coeFn_ae (poly2Lp a b c),
    measurePreserving_neg_IooM11.quasiMeasurePreserving.ae (poly2Lp_coeFn_ae a b c),
    poly2Lp_coeFn_ae a (-b) c] with t h1 h2 h3
  rw [h1, h2, h3]
  simp only [poly2Fn_apply]
  ring

theorem reflectL2_mem_poly2Submodule {g : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))}
    (hg : g ∈ poly2Submodule) : reflectL2 g ∈ poly2Submodule := by
  have hproj : projPoly2 g = g := Submodule.starProjection_eq_self_iff.2 hg
  rw [← hproj, projPoly2_eq_explicit, map_add, map_add, map_smul, map_smul, map_smul,
    reflectL2_poly2Lp, reflectL2_poly2Lp, reflectL2_poly2Lp]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (poly2Lp_mem_poly2Submodule _ _ _))
    (Submodule.smul_mem _ _ (poly2Lp_mem_poly2Submodule _ _ _)))
    (Submodule.smul_mem _ _ (poly2Lp_mem_poly2Submodule _ _ _))

theorem reflectL2_mem_orthogonal {h : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))}
    (hh : h ∈ poly2Submoduleᗮ) : reflectL2 h ∈ poly2Submoduleᗮ := by
  rw [Submodule.mem_orthogonal']
  intro g hg
  rw [inner_reflectL2_left]
  exact (Submodule.mem_orthogonal' _ _).1 hh _ (reflectL2_mem_poly2Submodule hg)

/-- Lemma 2.3(ii): `\Pi_2 R_2 = R_2 \Pi_2`. -/
theorem projPoly2_comm_reflectL2 (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    projPoly2 (reflectL2 f) = reflectL2 (projPoly2 f) := by
  have hmem : reflectL2 (projPoly2 f) ∈ poly2Submodule :=
    reflectL2_mem_poly2Submodule (projPoly2_mem f)
  have horth : ∀ u ∈ poly2Submodule, ⟪reflectL2 f - reflectL2 (projPoly2 f), u⟫_ℝ = 0 := by
    intro u hu
    rw [← map_sub, inner_reflectL2_left]
    have hf_orth : f - projPoly2 f ∈ poly2Submoduleᗮ := orthProjPoly2_mem_orthogonal f
    exact (Submodule.mem_orthogonal' _ _).1 hf_orth _ (reflectL2_mem_poly2Submodule hu)
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth

theorem orthProjPoly2_comm_reflectL2 (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    orthProjPoly2 (reflectL2 f) = reflectL2 (orthProjPoly2 f) := by
  change reflectL2 f - projPoly2 (reflectL2 f) = reflectL2 (f - projPoly2 f)
  rw [projPoly2_comm_reflectL2, map_sub]

/-- Lemma 2.3(iii): `r_{-x} = R_2 r_x` for all `x \in (-1, 1)`. -/
theorem projRampR_neg (x : ℝ) : projRampR (-x) = reflectL2 (projRampR x) := by
  rw [projRampR_def, projRampR_def, ← orthProjPoly2_comm_reflectL2]
  have hdiff : reflectL2 (rampPhi x) - rampPhi (-x) = poly2Lp x 1 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (reflectL2 (rampPhi x)) (rampPhi (-x)),
      reflectL2_coeFn_ae (rampPhi x),
      measurePreserving_neg_IooM11.quasiMeasurePreserving.ae (rampPhi_coeFn_ae x),
      rampPhi_coeFn_ae (-x), poly2Lp_coeFn_ae x 1 0] with t hsub h1 h2 h3 h4
    rw [hsub, Pi.sub_apply, h1, h2, h3, h4]
    simp only [rampPhiFn_apply, poly2Fn_apply]
    rcases le_total (x + t) 0 with h | h
    · have h1' : x - -t ≤ 0 := by linarith
      have h2' : 0 ≤ -x - t := by linarith
      rw [max_eq_right h1', max_eq_left h2']
      ring
    · have h1' : 0 ≤ x - -t := by linarith
      have h2' : -x - t ≤ 0 := by linarith
      rw [max_eq_left h1', max_eq_right h2']
      ring
  have hsub0 : orthProjPoly2 (reflectL2 (rampPhi x) - rampPhi (-x)) = 0 := by
    rw [hdiff]
    exact orthProjPoly2_eq_zero_of_mem (poly2Lp_mem_poly2Submodule x 1 0)
  rw [map_sub, sub_eq_zero] at hsub0
  exact hsub0.symm

/-- The reflection operator `(R_\infty g)(t) = g(-t)` on `L^\infty(-1, 1)` (`\eqref{eq:Rinfty}`). -/
def reflectLInfty :
    Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1)) →L[ℝ]
      Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ((Lp.memLp g).comp_measurePreserving measurePreserving_neg_IooM11).toLp
          ((g : ℝ → ℝ) ∘ Neg.neg)
      map_add' := fun g h ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (g + h)).comp_measurePreserving
            measurePreserving_neg_IooM11).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp g).comp_measurePreserving
            measurePreserving_neg_IooM11).toLp ((g : ℝ → ℝ) ∘ Neg.neg))
            (((Lp.memLp h).comp_measurePreserving
              measurePreserving_neg_IooM11).toLp ((h : ℝ → ℝ) ∘ Neg.neg)),
          ((Lp.memLp g).comp_measurePreserving measurePreserving_neg_IooM11).coeFn_toLp,
          ((Lp.memLp h).comp_measurePreserving measurePreserving_neg_IooM11).coeFn_toLp,
          measurePreserving_neg_IooM11.quasiMeasurePreserving.ae (Lp.coeFn_add g h)] with
          t h1 h5 h2 h3 h4
        rw [h1, h5, Pi.add_apply, h2, h3]
        simp only [Function.comp_apply]
        exact h4
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • g)).comp_measurePreserving
            measurePreserving_neg_IooM11).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp g).comp_measurePreserving
            measurePreserving_neg_IooM11).toLp ((g : ℝ → ℝ) ∘ Neg.neg)),
          ((Lp.memLp g).comp_measurePreserving measurePreserving_neg_IooM11).coeFn_toLp,
          measurePreserving_neg_IooM11.quasiMeasurePreserving.ae (Lp.coeFn_smul c g)] with
          t h1 h4 h2 h3
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply]
        simp only [Function.comp_apply]
        rw [h3, Pi.smul_apply, h2, Function.comp_apply] }
    1 fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg g) (eLpNormEssSup_le_of_ae_bound ?_)
      filter_upwards [((Lp.memLp g).comp_measurePreserving
          measurePreserving_neg_IooM11).coeFn_toLp,
        measurePreserving_neg_IooM11.quasiMeasurePreserving.ae
          (ae_norm_coeFn_le_norm_top g)] with t h1 h2
      rw [h1]
      exact h2

theorem reflectLInfty_coeFn_ae (g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) :
    (reflectLInfty g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun t ↦ (g : ℝ → ℝ) (-t) :=
  ((Lp.memLp g).comp_measurePreserving measurePreserving_neg_IooM11).coeFn_toLp

/-! ### Odd--even decomposition of `A^*` -/

private lemma memLp_restrict_Ioo01 {f : ℝ → ℝ}
    (hf : MemLp f ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) :
    MemLp f ∞ (volume.restrict (Ioo (0 : ℝ) 1)) :=
  hf.mono_measure (Measure.restrict_mono (fun _ hx ↦ mem_Ioo.2
    ⟨by linarith [(mem_Ioo.1 hx).1], (mem_Ioo.1 hx).2⟩) le_rfl)

/-- The odd part `a_g(x) = (g(x) - g(-x)) / 2` on `(0, 1)` (`\eqref{eq:ag-bg}`). -/
def oddPart (g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) :
    Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1)) :=
  let h1 := memLp_restrict_Ioo01 (Lp.memLp g)
  let h2 := memLp_restrict_Ioo01 (Lp.memLp (reflectLInfty g))
  ((h1.sub h2).const_mul (1 / 2 : ℝ)).toLp
    (fun x ↦ (1 / 2 : ℝ) * ((g : ℝ → ℝ) x - (reflectLInfty g : ℝ → ℝ) x))

/-- The even part `b_g(x) = (g(x) + g(-x)) / 2` on `(0, 1)` (`\eqref{eq:ag-bg}`). -/
def evenPart (g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) :
    Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1)) :=
  let h1 := memLp_restrict_Ioo01 (Lp.memLp g)
  let h2 := memLp_restrict_Ioo01 (Lp.memLp (reflectLInfty g))
  ((h1.add h2).const_mul (1 / 2 : ℝ)).toLp
    (fun x ↦ (1 / 2 : ℝ) * ((g : ℝ → ℝ) x + (reflectLInfty g : ℝ → ℝ) x))

theorem oddPart_coeFn_ae (g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) :
    (oddPart g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ((g : ℝ → ℝ) x - (g : ℝ → ℝ) (-x)) / 2 := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun _ hx ↦
    mem_Ioo.2 ⟨by linarith [(mem_Ioo.1 hx).1], (mem_Ioo.1 hx).2⟩
  let h1 := memLp_restrict_Ioo01 (Lp.memLp g)
  let h2 := memLp_restrict_Ioo01 (Lp.memLp (reflectLInfty g))
  filter_upwards [MemLp.coeFn_toLp ((h1.sub h2).const_mul (1 / 2 : ℝ)),
    ae_restrict_of_ae_restrict_of_subset hsub (reflectLInfty_coeFn_ae g)] with x hx1 hx2
  simp only [Pi.sub_apply] at hx1
  dsimp only [oddPart]
  rw [hx1, hx2]
  ring

theorem evenPart_coeFn_ae (g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) :
    (evenPart g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ((g : ℝ → ℝ) x + (g : ℝ → ℝ) (-x)) / 2 := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun _ hx ↦
    mem_Ioo.2 ⟨by linarith [(mem_Ioo.1 hx).1], (mem_Ioo.1 hx).2⟩
  let h1 := memLp_restrict_Ioo01 (Lp.memLp g)
  let h2 := memLp_restrict_Ioo01 (Lp.memLp (reflectLInfty g))
  filter_upwards [MemLp.coeFn_toLp ((h1.add h2).const_mul (1 / 2 : ℝ)),
    ae_restrict_of_ae_restrict_of_subset hsub (reflectLInfty_coeFn_ae g)] with x hx1 hx2
  simp only [Pi.add_apply] at hx1
  dsimp only [evenPart]
  rw [hx1, hx2]
  ring

/-- Lemma 2.4(i): `A^* R_\infty = R_2 A^*`. -/
theorem operatorAStar_comm_reflect (g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) :
    operatorAStar (reflectLInfty g) = reflectL2 (operatorAStar g) := by
  rw [operatorAStar_apply]
  change (∫ x in Ioo (-1 : ℝ) 1, (reflectLInfty g : ℝ → ℝ) x • projRampR x) =
    reflectL2 (∫ x in Ioo (-1 : ℝ) 1, (g : ℝ → ℝ) x • projRampR x)
  have hae : (fun x ↦ (reflectLInfty g : ℝ → ℝ) x • projRampR x) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)]
      fun x ↦ (g : ℝ → ℝ) (-x) • projRampR x := by
    filter_upwards [reflectLInfty_coeFn_ae g] with x hx
    rw [hx]
  have hint : Integrable (fun x ↦ (g : ℝ → ℝ) x • projRampR x)
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have haes : AEStronglyMeasurable (fun x ↦ (g : ℝ → ℝ) x • projRampR x)
        (volume.restrict (Ioo (-1 : ℝ) 1)) :=
      (Lp.aestronglyMeasurable g).smul continuous_projRampR.aestronglyMeasurable
    refine Integrable.mono' (g := fun _ ↦ ‖g‖ * Real.sqrt (8 / 3))
      (integrableOn_const (by simp)) haes ?_
    filter_upwards [ae_norm_coeFn_le_norm_top g, ae_restrict_mem measurableSet_Ioo] with x hg hx
    rw [norm_smul]
    exact mul_le_mul hg (norm_projRampR_le (Ioo_subset_Icc_self hx)) (norm_nonneg _) (norm_nonneg g)
  rw [integral_congr_ae hae,
    ← measurePreserving_neg_equiv_IooM11.integral_comp'
      (g := fun x ↦ (g : ℝ → ℝ) (-x) • projRampR x)]
  refine (MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans
    (reflectL2.integral_comp_comm hint)
  simp only [MeasurableEquiv.neg_apply, neg_neg, projRampR_neg, map_smul]

/-- Bochner integrability of `x ↦ a(x) • (r_x - r_{-x})` on `(0, 1)`. -/
theorem integrableOn_smul_diff_projRampR (a : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ (a : ℝ → ℝ) x • (projRampR x - projRampR (-x)))
      (Ioo (0 : ℝ) 1) volume := by
  have hcont : Continuous (fun x : ℝ ↦ projRampR x - projRampR (-x)) :=
    continuous_projRampR.sub (continuous_projRampR.comp continuous_neg)
  refine Integrable.mono' (g := fun _ ↦ ‖a‖ * (2 * Real.sqrt (8 / 3)))
    (integrableOn_const (by simp))
    ((Lp.aestronglyMeasurable a).smul hcont.aestronglyMeasurable) ?_
  filter_upwards [ae_norm_coeFn_le_norm_top a, ae_restrict_mem measurableSet_Ioo] with x ha hx
  rw [norm_smul]
  have h1 : x ∈ Icc (-1 : ℝ) 1 := mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hx).1], (mem_Ioo.1 hx).2.le⟩
  have h2 : -x ∈ Icc (-1 : ℝ) 1 :=
    mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hx).2], by linarith [(mem_Ioo.1 hx).1]⟩
  have hn : ‖projRampR x - projRampR (-x)‖ ≤ 2 * Real.sqrt (8 / 3) := by
    calc ‖projRampR x - projRampR (-x)‖
        ≤ ‖projRampR x‖ + ‖projRampR (-x)‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (8 / 3) + Real.sqrt (8 / 3) :=
          add_le_add (norm_projRampR_le h1) (norm_projRampR_le h2)
      _ = 2 * Real.sqrt (8 / 3) := by ring
  exact mul_le_mul ha hn (norm_nonneg _) (norm_nonneg a)

/-- Bochner integrability of `x ↦ b(x) • (r_x + r_{-x})` on `(0, 1)`. -/
theorem integrableOn_smul_add_projRampR (b : Lp ℝ ∞ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ (b : ℝ → ℝ) x • (projRampR x + projRampR (-x)))
      (Ioo (0 : ℝ) 1) volume := by
  have hcont : Continuous (fun x : ℝ ↦ projRampR x + projRampR (-x)) :=
    continuous_projRampR.add (continuous_projRampR.comp continuous_neg)
  refine Integrable.mono' (g := fun _ ↦ ‖b‖ * (2 * Real.sqrt (8 / 3)))
    (integrableOn_const (by simp))
    ((Lp.aestronglyMeasurable b).smul hcont.aestronglyMeasurable) ?_
  filter_upwards [ae_norm_coeFn_le_norm_top b, ae_restrict_mem measurableSet_Ioo] with x hb hx
  rw [norm_smul]
  have h1 : x ∈ Icc (-1 : ℝ) 1 := mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hx).1], (mem_Ioo.1 hx).2.le⟩
  have h2 : -x ∈ Icc (-1 : ℝ) 1 :=
    mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hx).2], by linarith [(mem_Ioo.1 hx).1]⟩
  have hn : ‖projRampR x + projRampR (-x)‖ ≤ 2 * Real.sqrt (8 / 3) := by
    calc ‖projRampR x + projRampR (-x)‖
        ≤ ‖projRampR x‖ + ‖projRampR (-x)‖ := norm_add_le _ _
      _ ≤ Real.sqrt (8 / 3) + Real.sqrt (8 / 3) :=
          add_le_add (norm_projRampR_le h1) (norm_projRampR_le h2)
      _ = 2 * Real.sqrt (8 / 3) := by ring
  exact mul_le_mul hb hn (norm_nonneg _) (norm_nonneg b)

/-- Odd--even expansion `\eqref{eq2:A-star}` of `A^* g`. -/
theorem operatorAStar_decomp (g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) :
    operatorAStar g =
      (∫ x in Ioo (0 : ℝ) 1, (oddPart g : ℝ → ℝ) x • (projRampR x - projRampR (-x))) +
      (∫ x in Ioo (0 : ℝ) 1, (evenPart g : ℝ → ℝ) x • (projRampR x + projRampR (-x))) := by
  rw [operatorAStar_apply]
  have hint : IntegrableOn (fun x ↦ (g : ℝ → ℝ) x • projRampR x) (Ioo (-1 : ℝ) 1) volume := by
    refine Integrable.mono' (g := fun _ ↦ ‖g‖ * Real.sqrt (8 / 3))
      (integrableOn_const (by simp))
      ((Lp.aestronglyMeasurable g).smul continuous_projRampR.aestronglyMeasurable) ?_
    filter_upwards [ae_norm_coeFn_le_norm_top g, ae_restrict_mem measurableSet_Ioo] with x hg hx
    rw [norm_smul]
    exact mul_le_mul hg (norm_projRampR_le (Ioo_subset_Icc_self hx)) (norm_nonneg _) (norm_nonneg g)
  have hint_icc : IntegrableOn (fun x ↦ (g : ℝ → ℝ) x • projRampR x) (Icc (-1) 1) volume :=
    hint.congr_set_ae Ioo_ae_eq_Icc.symm
  have hint_m10 : IntegrableOn (fun x ↦ (g : ℝ → ℝ) x • projRampR x) (uIcc (-1) 0) volume := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact hint_icc.mono_set (Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 1))
  have hint_01 : IntegrableOn (fun x ↦ (g : ℝ → ℝ) x • projRampR x) (uIcc 0 1) volume := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hint_icc.mono_set (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0))
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      hint_m10.intervalIntegrable hint_01.intervalIntegrable]
  have hleft : ∫ x in (-1 : ℝ)..0, (g : ℝ → ℝ) x • projRampR x =
      ∫ x in Ioo (0 : ℝ) 1, (g : ℝ → ℝ) (-x) • projRampR (-x) := by
    conv_rhs =>
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_neg (f := fun x ↦ (g : ℝ → ℝ) x • projRampR x)]
    norm_num
  have hright : ∫ x in (0 : ℝ)..1, (g : ℝ → ℝ) x • projRampR x =
      ∫ x in Ioo (0 : ℝ) 1, (g : ℝ → ℝ) x • projRampR x := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume)]
  have hint_pos : IntegrableOn (fun x ↦ (g : ℝ → ℝ) x • projRampR x) (Ioo (0 : ℝ) 1) volume :=
    hint.mono_set (fun _ hx ↦ mem_Ioo.2 ⟨by linarith [(mem_Ioo.1 hx).1], (mem_Ioo.1 hx).2⟩)
  have hint_neg :
      IntegrableOn (fun x ↦ (g : ℝ → ℝ) (-x) • projRampR (-x)) (Ioo (0 : ℝ) 1) volume := by
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Ioo (0 : ℝ) 1))
        (volume.restrict (Ioo (-1 : ℝ) 0)) := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 := by
        ext t
        simp only [mem_preimage, mem_Ioo]
        constructor <;> intro ht <;> constructor <;> linarith
      refine ⟨measurable_neg, ?_⟩
      rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Ioo, volume_map_neg]
    exact hmp.integrable_comp_of_integrable
      (hint.mono_set (fun _ hx ↦ mem_Ioo.2 ⟨(mem_Ioo.1 hx).1, by linarith [(mem_Ioo.1 hx).2]⟩))
  rw [hleft, hright, ← integral_add hint_neg hint_pos,
    ← integral_add (integrableOn_smul_diff_projRampR (oddPart g))
      (integrableOn_smul_add_projRampR (evenPart g))]
  refine integral_congr_ae ?_
  filter_upwards [oddPart_coeFn_ae g, evenPart_coeFn_ae g] with x ha hb
  rw [ha, hb]
  module

/-- Lemma 2.4(ii): Pythagorean decomposition of
`\|A^* g\|_{L^2(-1, 1)}^2` into odd and even components. -/
theorem norm_sq_operatorAStar_decomp (g : Lp ℝ ∞ (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ‖operatorAStar g‖ ^ 2 =
      ‖∫ x in Ioo (0 : ℝ) 1, (oddPart g : ℝ → ℝ) x • (projRampR x - projRampR (-x))‖ ^ 2 +
      ‖∫ x in Ioo (0 : ℝ) 1, (evenPart g : ℝ → ℝ) x • (projRampR x + projRampR (-x))‖ ^ 2 := by
  set u := ∫ x in Ioo (0 : ℝ) 1, (oddPart g : ℝ → ℝ) x • (projRampR x - projRampR (-x))
  set v := ∫ x in Ioo (0 : ℝ) 1, (evenPart g : ℝ → ℝ) x • (projRampR x + projRampR (-x))
  have hu_odd : reflectL2 u = -u := by
    have hcomm := reflectL2.integral_comp_comm (integrableOn_smul_diff_projRampR (oddPart g))
    rw [← hcomm, ← MeasureTheory.integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [map_smul, map_sub, projRampR_neg, ← reflectL2_involutive (projRampR x),
      reflectL2_involutive]
    module
  have hv_even : reflectL2 v = v := by
    have hcomm := reflectL2.integral_comp_comm (integrableOn_smul_add_projRampR (evenPart g))
    rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [map_smul, map_add, projRampR_neg, ← reflectL2_involutive (projRampR x),
      reflectL2_involutive]
    module
  have horth : ⟪u, v⟫_ℝ = 0 := by
    have h1 : ⟪u, v⟫_ℝ = ⟪reflectL2 u, reflectL2 v⟫_ℝ := by
      rw [inner_reflectL2_left, reflectL2_involutive]
    rw [hu_odd, hv_even, inner_neg_left] at h1
    linarith
  rw [operatorAStar_decomp g]
  change ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2
  rw [norm_add_sq_real, horth]
  ring

/-! ### Gram kernels `K`, `K_-`, `K_+`, `\kappa_-`, `\kappa_+` -/

/-- The Gram kernel `K(x, y) = \langle r_x, r_y\rangle_{L^2(-1, 1)}` (`\eqref{eq:K}`). -/
@[expose] def gramKernel (x y : ℝ) : ℝ := ⟪projRampR x, projRampR y⟫_ℝ

/-- The odd kernel `K_-(x, y) = K(x, y) - K(x, -y)` (`\eqref{eq:Kpm}`). -/
@[expose] def gramKernelMinus (x y : ℝ) : ℝ := gramKernel x y - gramKernel x (-y)

/-- The even kernel `K_+(x, y) = K(x, y) + K(x, -y)` (`\eqref{eq:Kpm}`). -/
@[expose] def gramKernelPlus (x y : ℝ) : ℝ := gramKernel x y + gramKernel x (-y)

/-- The integrated odd kernel `\kappa_-(x) = \int_0^1 K_-(x, y)\,dy` (`\eqref{eq:kappa-pm}`). -/
@[expose] def kappaMinus (x : ℝ) : ℝ := ∫ y in Ioo (0 : ℝ) 1, gramKernelMinus x y

/-- The even norm weight `\kappa_+(x) = \frac{1}{\sqrt{2}} \|r_x + r_{-x}\|_{L^2(-1, 1)}`
(`\eqref{eq:kappa-pm}`). -/
@[expose] def kappaPlus (x : ℝ) : ℝ := (1 / Real.sqrt 2) * ‖projRampR x + projRampR (-x)‖

/-- The auxiliary polynomial `P(x) = 15x^5 + 45x^4 + 30x^3 - 30x^2 + 3x + 1` (`\eqref{eq:P}`). -/
@[expose] def polyP (x : ℝ) : ℝ :=
  15 * x ^ 5 + 45 * x ^ 4 + 30 * x ^ 3 - 30 * x ^ 2 + 3 * x + 1

theorem gramKernel_apply (x y : ℝ) : gramKernel x y = ⟪projRampR x, projRampR y⟫_ℝ := rfl

theorem gramKernelMinus_apply (x y : ℝ) :
    gramKernelMinus x y = gramKernel x y - gramKernel x (-y) := rfl

theorem kappaMinus_apply (x : ℝ) : kappaMinus x = ∫ y in Ioo (0 : ℝ) 1, gramKernelMinus x y := rfl

theorem kappaPlus_apply (x : ℝ) :
    kappaPlus x = (1 / Real.sqrt 2) * ‖projRampR x + projRampR (-x)‖ := rfl

theorem polyP_apply (x : ℝ) :
    polyP x = 15 * x ^ 5 + 45 * x ^ 4 + 30 * x ^ 3 - 30 * x ^ 2 + 3 * x + 1 := rfl

/-- Lemma 2.5(i): `K(-x, -y) = K(x, y)`. -/
theorem gramKernel_neg_neg (x y : ℝ) : gramKernel (-x) (-y) = gramKernel x y := by
  unfold gramKernel
  rw [projRampR_neg x, projRampR_neg y, inner_reflectL2_left, reflectL2_involutive]

/-- Lemma 2.5(i): `K(-x, y) = K(x, -y)`. -/
theorem gramKernel_neg_left (x y : ℝ) : gramKernel (-x) y = gramKernel x (-y) := by
  unfold gramKernel
  rw [projRampR_neg x, projRampR_neg y, inner_reflectL2_left]

/-- Lemma 2.5(i): `K_-(x, y) = K_-(y, x)`. -/
theorem gramKernelMinus_symm (x y : ℝ) : gramKernelMinus x y = gramKernelMinus y x := by
  have h : gramKernel x (-y) = gramKernel y (-x) := by
    rw [← gramKernel_neg_left x y]
    unfold gramKernel
    exact real_inner_comm (projRampR y) (projRampR (-x))
  unfold gramKernelMinus
  rw [h]
  unfold gramKernel
  rw [real_inner_comm (projRampR x) (projRampR y)]

/-- Lemma 2.5(i): `K_+(x, y) = K_+(y, x)`. -/
theorem gramKernelPlus_symm (x y : ℝ) : gramKernelPlus x y = gramKernelPlus y x := by
  have h : gramKernel x (-y) = gramKernel y (-x) := by
    rw [← gramKernel_neg_left x y]
    unfold gramKernel
    exact real_inner_comm (projRampR y) (projRampR (-x))
  unfold gramKernelPlus
  rw [h]
  unfold gramKernel
  rw [real_inner_comm (projRampR x) (projRampR y)]

theorem gramKernelMinus_eq_half_inner_diff (x y : ℝ) :
    gramKernelMinus x y = (1 / 2 : ℝ) * ⟪projRampR x - projRampR (-x),
      projRampR y - projRampR (-y)⟫_ℝ := by
  have h1 : ⟪projRampR (-x), projRampR y - projRampR (-y)⟫_ℝ =
      -⟪projRampR x, projRampR y - projRampR (-y)⟫_ℝ := by
    rw [projRampR_neg x, inner_reflectL2_left, map_sub, projRampR_neg y,
      ← reflectL2_involutive (projRampR y), reflectL2_involutive, inner_sub_right,
      inner_sub_right]
    ring
  rw [inner_sub_left, h1]
  unfold gramKernelMinus gramKernel
  rw [inner_sub_right]
  ring

private def diffOddFn (z t : ℝ) : ℝ :=
  let β := z * (3 - z ^ 2) / 2
  if |t| ≤ z then (β - 1) * t
  else if 0 ≤ t then β * t - z
  else β * t + z

private lemma projRampR_diff_coeFn_ae {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (projRampR z - projRampR (-z) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] diffOddFn z := by
  let ψFn : ℝ → ℝ := fun t ↦ rampPhiFn z t - rampPhiFn (-z) t - poly2Fn z 0 0 t
  have hψ_mem : MemLp ψFn 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ((memLp_rampPhiFn z).sub (memLp_rampPhiFn (-z))).sub (memLp_poly2Fn z 0 0)
  let ψ : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := hψ_mem.toLp ψFn
  have hψ_coe : (ψ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ψFn := hψ_mem.coeFn_toLp
  have hdiff_eq : projRampR z - projRampR (-z) = orthProjPoly2 ψ := by
    have hlin : rampPhi z - rampPhi (-z) - poly2Lp z 0 0 = ψ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (rampPhi z - rampPhi (-z)) (poly2Lp z 0 0),
        Lp.coeFn_sub (rampPhi z) (rampPhi (-z)),
        rampPhi_coeFn_ae z, rampPhi_coeFn_ae (-z), poly2Lp_coeFn_ae z 0 0, hψ_coe] with
        t h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5, h6]
    have hp0 : orthProjPoly2 (poly2Lp z 0 0) = 0 :=
      orthProjPoly2_eq_zero_of_mem (poly2Lp_mem_poly2Submodule z 0 0)
    rw [projRampR_def, projRampR_def, ← hlin, map_sub, map_sub, hp0, sub_zero]
  have hψ_e0 : ⟪ψ, poly2Lp 1 0 0⟫_ℝ = 0 := by
    rw [inner_poly2Lp_right]
    have hcongr : ∫ t in (-1 : ℝ)..1, (ψ : ℝ → ℝ) t * poly2Fn 1 0 0 t =
        ∫ t in (-1 : ℝ)..1, ψFn t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hψ_coe
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hae, hne1] with t ht ht1 htI
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at htI
      rw [ht (mem_Ioo.2 ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩)]
      simp only [poly2Fn_apply, zero_mul, add_zero, mul_one]
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (b := z)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop),
      ← intervalIntegral.integral_add_adjacent_intervals (b := -z)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop)]
    have hL : ∫ t in (-1 : ℝ)..(-z), ψFn t = z * (-z - (-1)) := by
      have hc : ∫ t in (-1 : ℝ)..(-z), ψFn t = ∫ _ in (-1 : ℝ)..(-z), z := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith [(mem_Ioo.1 hz).2])] at ht
        simp only [ψFn, rampPhiFn_apply, poly2Fn_apply, zero_mul, add_zero,
          max_eq_left (by linarith [ht.2, (mem_Ioo.1 hz).1] : 0 ≤ z - t),
          max_eq_left (by linarith [ht.2] : 0 ≤ -z - t)]
        ring
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hM : ∫ t in (-z)..z, ψFn t = 0 := by
      have hc : ∫ t in (-z)..z, ψFn t = ∫ t in (-z)..z, (-t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith [(mem_Ioo.1 hz).1])] at ht
        simp only [ψFn, rampPhiFn_apply, poly2Fn_apply, zero_mul, add_zero,
          max_eq_left (by linarith [ht.2] : 0 ≤ z - t),
          max_eq_right (by linarith [ht.1] : -z - t ≤ 0)]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc (-z) z, HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t := by
        intro t _
        refine ((hasDerivAt_pow 2 t).neg.div_const (2 : ℝ)).congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
      ring
    have hR : ∫ t in z..1, ψFn t = (-z) * (1 - z) := by
      have hc : ∫ t in z..1, ψFn t = ∫ _ in z..1, (-z) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (mem_Ioo.1 hz).2.le] at ht
        simp only [ψFn, rampPhiFn_apply, poly2Fn_apply, zero_mul, add_zero,
          max_eq_right (by linarith [ht.1] : z - t ≤ 0),
          max_eq_right (by linarith [ht.1, (mem_Ioo.1 hz).1] : -z - t ≤ 0)]
        ring
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hL, hM, hR]
    ring
  have hψ_e1 : ⟪ψ, poly2Lp 0 1 0⟫_ℝ = (z ^ 3 - 3 * z) / 3 := by
    rw [inner_poly2Lp_right]
    have hcongr : ∫ t in (-1 : ℝ)..1, (ψ : ℝ → ℝ) t * poly2Fn 0 1 0 t =
        ∫ t in (-1 : ℝ)..1, ψFn t * t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hψ_coe
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hae, hne1] with t ht ht1 htI
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at htI
      rw [ht (mem_Ioo.2 ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩)]
      simp only [poly2Fn_apply, zero_add, one_mul, zero_mul, add_zero]
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (b := z)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop),
      ← intervalIntegral.integral_add_adjacent_intervals (b := -z)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop)]
    have hL : ∫ t in (-1 : ℝ)..(-z), ψFn t * t = z * (z ^ 2 - 1) / 2 := by
      have hc : ∫ t in (-1 : ℝ)..(-z), ψFn t * t = ∫ t in (-1 : ℝ)..(-z), z * t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith [(mem_Ioo.1 hz).2])] at ht
        simp only [ψFn, rampPhiFn_apply, poly2Fn_apply, zero_mul, add_zero,
          max_eq_left (by linarith [ht.2, (mem_Ioo.1 hz).1] : 0 ≤ z - t),
          max_eq_left (by linarith [ht.2] : 0 ≤ -z - t)]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc (-1 : ℝ) (-z), HasDerivAt (fun s : ℝ ↦ z * s ^ 2 / 2) (z * t) t := by
        intro t _
        refine (((hasDerivAt_pow 2 t).const_mul z).div_const (2 : ℝ)).congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
      ring
    have hM : ∫ t in (-z)..z, ψFn t * t = -2 * z ^ 3 / 3 := by
      have hc : ∫ t in (-z)..z, ψFn t * t = ∫ t in (-z)..z, (-t ^ 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith [(mem_Ioo.1 hz).1])] at ht
        simp only [ψFn, rampPhiFn_apply, poly2Fn_apply, zero_mul, add_zero,
          max_eq_left (by linarith [ht.2] : 0 ≤ z - t),
          max_eq_right (by linarith [ht.1] : -z - t ≤ 0)]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc (-z) z, HasDerivAt (fun s : ℝ ↦ -s ^ 3 / 3) (-t ^ 2) t := by
        intro t _
        refine ((hasDerivAt_pow 3 t).neg.div_const (3 : ℝ)).congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
      ring
    have hR : ∫ t in z..1, ψFn t * t = -z * (1 - z ^ 2) / 2 := by
      have hc : ∫ t in z..1, ψFn t * t = ∫ t in z..1, (-z * t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (mem_Ioo.1 hz).2.le] at ht
        simp only [ψFn, rampPhiFn_apply, poly2Fn_apply, zero_mul, add_zero,
          max_eq_right (by linarith [ht.1] : z - t ≤ 0),
          max_eq_right (by linarith [ht.1, (mem_Ioo.1 hz).1] : -z - t ≤ 0)]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc z 1, HasDerivAt (fun s : ℝ ↦ -z * s ^ 2 / 2) (-z * t) t := by
        intro t _
        refine (((hasDerivAt_pow 2 t).const_mul (-z)).div_const (2 : ℝ)).congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
      ring
    rw [hL, hM, hR]
    ring
  have hψ_e2 : ⟪ψ, poly2Lp (-1 / 3) 0 1⟫_ℝ = 0 := by
    rw [inner_poly2Lp_right]
    have hcongr : ∫ t in (-1 : ℝ)..1, (ψ : ℝ → ℝ) t * poly2Fn (-1 / 3) 0 1 t =
        ∫ t in (-1 : ℝ)..1, ψFn t * (t ^ 2 - 1 / 3) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hψ_coe
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hae, hne1] with t ht ht1 htI
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at htI
      rw [ht (mem_Ioo.2 ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩)]
      simp only [poly2Fn_apply, zero_mul, add_zero, one_mul]
      ring
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (b := z)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop),
      ← intervalIntegral.integral_add_adjacent_intervals (b := -z)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop)
      (by apply Continuous.intervalIntegrable
          simp only [ψFn, rampPhiFn_apply, poly2Fn_apply]; fun_prop)]
    have hL : ∫ t in (-1 : ℝ)..(-z), ψFn t * (t ^ 2 - 1 / 3) = z * (z - z ^ 3) / 3 := by
      have hc : ∫ t in (-1 : ℝ)..(-z), ψFn t * (t ^ 2 - 1 / 3) =
          ∫ t in (-1 : ℝ)..(-z), z * (t ^ 2 - 1 / 3) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith [(mem_Ioo.1 hz).2])] at ht
        simp only [ψFn, rampPhiFn_apply, poly2Fn_apply, zero_mul, add_zero,
          max_eq_left (by linarith [ht.2, (mem_Ioo.1 hz).1] : 0 ≤ z - t),
          max_eq_left (by linarith [ht.2] : 0 ≤ -z - t)]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc (-1 : ℝ) (-z),
          HasDerivAt (fun s : ℝ ↦ z * (s ^ 3 / 3 - s / 3)) (z * (t ^ 2 - 1 / 3)) t := by
        intro t _
        refine ((((hasDerivAt_pow 3 t).div_const (3 : ℝ)).sub
          ((hasDerivAt_id t).div_const (3 : ℝ))).const_mul z).congr_deriv ?_
        norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
      ring
    have hM : ∫ t in (-z)..z, ψFn t * (t ^ 2 - 1 / 3) = 0 := by
      have hc : ∫ t in (-z)..z, ψFn t * (t ^ 2 - 1 / 3) =
          ∫ t in (-z)..z, (-t ^ 3 + t / 3) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by linarith [(mem_Ioo.1 hz).1])] at ht
        simp only [ψFn, rampPhiFn_apply, poly2Fn_apply, zero_mul, add_zero,
          max_eq_left (by linarith [ht.2] : 0 ≤ z - t),
          max_eq_right (by linarith [ht.1] : -z - t ≤ 0)]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc (-z) z,
          HasDerivAt (fun s : ℝ ↦ -s ^ 4 / 4 + s ^ 2 / 6) (-t ^ 3 + t / 3) t := by
        intro t _
        refine (((hasDerivAt_pow 4 t).neg.div_const (4 : ℝ)).add
          ((hasDerivAt_pow 2 t).div_const (6 : ℝ))).congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
      ring
    have hR : ∫ t in z..1, ψFn t * (t ^ 2 - 1 / 3) = -z * (z - z ^ 3) / 3 := by
      have hc : ∫ t in z..1, ψFn t * (t ^ 2 - 1 / 3) =
          ∫ t in z..1, (-z * (t ^ 2 - 1 / 3)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (mem_Ioo.1 hz).2.le] at ht
        simp only [ψFn, rampPhiFn_apply, poly2Fn_apply, zero_mul, add_zero,
          max_eq_right (by linarith [ht.1] : z - t ≤ 0),
          max_eq_right (by linarith [ht.1, (mem_Ioo.1 hz).1] : -z - t ≤ 0)]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc z 1,
          HasDerivAt (fun s : ℝ ↦ -z * (s ^ 3 / 3 - s / 3)) (-z * (t ^ 2 - 1 / 3)) t := by
        intro t _
        refine ((((hasDerivAt_pow 3 t).div_const (3 : ℝ)).sub
          ((hasDerivAt_id t).div_const (3 : ℝ))).const_mul (-z)).congr_deriv ?_
        norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
      ring
    rw [hL, hM, hR]
    ring
  have hproj : projPoly2 ψ = ((z ^ 3 - 3 * z) / 2) • poly2Lp 0 1 0 := by
    rw [projPoly2_eq_explicit, hψ_e0, hψ_e1, hψ_e2]
    simp only [mul_zero, zero_smul, zero_add, add_zero]
    congr 1
    ring
  have hvec : projRampR z - projRampR (-z) = ψ - ((z ^ 3 - 3 * z) / 2) • poly2Lp 0 1 0 := by
    rw [hdiff_eq, orthProjPoly2_apply, hproj]
  filter_upwards [Lp.coeFn_sub (projRampR z) (projRampR (-z)),
    Lp.coeFn_sub ψ (((z ^ 3 - 3 * z) / 2) • poly2Lp 0 1 0),
    Lp.coeFn_smul ((z ^ 3 - 3 * z) / 2) (poly2Lp 0 1 0),
    hψ_coe, poly2Lp_coeFn_ae 0 1 0] with t hsubL hsubR hsmul hψt he1t
  have hpt : (projRampR z - projRampR (-z)) t =
      (ψ - ((z ^ 3 - 3 * z) / 2) • poly2Lp 0 1 0) t :=
    congrFun (congrArg (fun v : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) ↦ (v : ℝ → ℝ)) hvec) t
  have hpt' : ((projRampR z : ℝ → ℝ) - (projRampR (-z) : ℝ → ℝ)) t =
      (ψ : ℝ → ℝ) t - ((((z ^ 3 - 3 * z) / 2) • poly2Lp 0 1 0 :
        Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) : ℝ → ℝ) t := by
    rw [← hsubL, hpt, hsubR, Pi.sub_apply]
  rw [hpt', hsmul, Pi.smul_apply, hψt, he1t]
  simp only [ψFn, rampPhiFn_apply, poly2Fn_apply, diffOddFn, smul_eq_mul, abs_le, zero_mul,
    add_zero]
  by_cases hzt : -z ≤ t ∧ t ≤ z
  · rw [ite_eq_left hzt, max_eq_left (by linarith [hzt.2]), max_eq_right (by linarith [hzt.1])]
    ring
  · rw [ite_eq_right hzt]
    push Not at hzt
    by_cases ht0 : 0 ≤ t
    · have htz : z < t := hzt (by linarith [(mem_Ioo.1 hz).1])
      rw [ite_eq_left ht0, max_eq_right (by linarith),
        max_eq_right (by linarith [(mem_Ioo.1 hz).1])]
      ring
    · have htmz : t < -z := by
        by_contra h
        push Not at h
        exact ht0 (by linarith [hzt h])
      rw [ite_eq_right ht0, max_eq_left (by linarith [(mem_Ioo.1 hz).1]), max_eq_left (by linarith)]
      ring

private lemma diffOddFn_neg {z : ℝ} (hz : 0 ≤ z) (t : ℝ) : diffOddFn z (-t) = -diffOddFn z t := by
  simp only [diffOddFn, abs_neg]
  by_cases hzt : |t| ≤ z
  · rw [ite_eq_left hzt, ite_eq_left hzt]
    ring
  · rw [ite_eq_right hzt, ite_eq_right hzt]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h1 : 0 ≤ -t := by linarith
      have h2 : ¬ 0 ≤ t := by linarith
      rw [ite_eq_left h1, ite_eq_right h2]
      ring
    · simp [hz] at hzt
    · have h1 : ¬ 0 ≤ -t := by linarith
      have h2 : 0 ≤ t := by linarith
      rw [ite_eq_right h1, ite_eq_left h2]
      ring

private lemma diffOddFn_eq_of_mem_Icc_left {z t : ℝ} (ht0 : 0 ≤ t) (htz : t ≤ z) :
    diffOddFn z t = (z * (3 - z ^ 2) / 2 - 1) * t := by
  simp only [diffOddFn, abs_of_nonneg ht0, ite_eq_left htz]

private lemma diffOddFn_eq_of_gt_right {z t : ℝ} (hz0 : 0 < z) (hzt : z < t) :
    diffOddFn z t = (z * (3 - z ^ 2) / 2) * t - z := by
  have ht0 : 0 ≤ t := by linarith
  have hnot : ¬ |t| ≤ z := by rw [abs_of_nonneg ht0]; linarith
  simp only [diffOddFn, ite_eq_right hnot, ite_eq_left ht0]

private lemma diffOddFn_eq_of_ge_right {z t : ℝ} (hz0 : 0 < z) (hzt : z ≤ t) :
    diffOddFn z t = (z * (3 - z ^ 2) / 2) * t - z := by
  have ht0 : 0 ≤ t := by linarith
  by_cases hle : |t| ≤ z
  · rw [abs_of_nonneg ht0] at hle
    have htz : t = z := le_antisymm hle hzt
    subst htz
    simp only [diffOddFn, abs_of_pos hz0, le_rfl, ↓reduceIte]
    ring
  · simp only [diffOddFn, ite_eq_right hle, ite_eq_left ht0]

private lemma diffOddFn_continuous {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    Continuous (diffOddFn z) := by
  have heq : diffOddFn z = fun t ↦ rampPhiFn z t - rampPhiFn (-z) t - z -
      ((z ^ 3 - 3 * z) / 2) * t := by
    ext t
    simp only [diffOddFn, rampPhiFn_apply, abs_le]
    by_cases hzt : -z ≤ t ∧ t ≤ z
    · rw [ite_eq_left hzt, max_eq_left (by linarith [hzt.2]), max_eq_right (by linarith [hzt.1])]
      ring
    · rw [ite_eq_right hzt]
      push Not at hzt
      by_cases ht0 : 0 ≤ t
      · have htz : z < t := hzt (by linarith [(mem_Ioo.1 hz).1])
        rw [ite_eq_left ht0, max_eq_right (by linarith),
          max_eq_right (by linarith [(mem_Ioo.1 hz).1])]
        ring
      · have htmz : t < -z := by
          by_contra h
          push Not at h
          exact ht0 (by linarith [hzt h])
        rw [ite_eq_right ht0, max_eq_left (by linarith [(mem_Ioo.1 hz).1]),
          max_eq_left (by linarith)]
        ring
  rw [heq]
  simp only [rampPhiFn_apply]
  fun_prop

/-- Lemma 2.5(ii): closed-form expression for `K_-(x, y)` when
`0 < x \le y < 1`. -/
theorem gramKernelMinus_eq {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    gramKernelMinus x y = x * (1 - y) ^ 2 * (3 * y - x ^ 2 * (y + 2)) / 12 := by
  have hxI : x ∈ Ioo (0 : ℝ) 1 := mem_Ioo.2 ⟨hx, hxy.trans_lt hy⟩
  have hyI : y ∈ Ioo (0 : ℝ) 1 := mem_Ioo.2 ⟨hx.trans_le hxy, hy⟩
  have hprod_cont : Continuous (fun t ↦ diffOddFn x t * diffOddFn y t) :=
    (diffOddFn_continuous hxI).mul (diffOddFn_continuous hyI)
  rw [gramKernelMinus_eq_half_inner_diff, L2.inner_def]
  have hae : (fun t ↦ ⟪(projRampR x - projRampR (-x)) t,
      (projRampR y - projRampR (-y)) t⟫_ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun t ↦ diffOddFn x t * diffOddFn y t := by
    filter_upwards [Lp.coeFn_sub (projRampR x) (projRampR (-x)),
      Lp.coeFn_sub (projRampR y) (projRampR (-y)),
      projRampR_diff_coeFn_ae hxI, projRampR_diff_coeFn_ae hyI] with t hs1 hs2 h1 h2
    rw [hs1, hs2, h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hprod_cont.intervalIntegrable _ _) (hprod_cont.intervalIntegrable _ _)]
  have hsymm_int : ∫ t in (-1 : ℝ)..0, diffOddFn x t * diffOddFn y t =
      ∫ t in (0 : ℝ)..1, diffOddFn x t * diffOddFn y t := by
    have hneg : ∀ t : ℝ, diffOddFn x (-t) * diffOddFn y (-t) = diffOddFn x t * diffOddFn y t :=
      fun t ↦ by rw [diffOddFn_neg hx.le, diffOddFn_neg (hx.trans_le hxy).le]; ring
    conv_rhs =>
      rw [show (0 : ℝ) = -(-0) by norm_num, show (1 : ℝ) = -(-1) by norm_num,
        ← intervalIntegral.integral_comp_neg]
    simp only [neg_zero]
    exact intervalIntegral.integral_congr fun t _ ↦ (hneg t).symm
  rw [hsymm_int,
    ← intervalIntegral.integral_add_adjacent_intervals (b := y)
      (hprod_cont.intervalIntegrable _ _) (hprod_cont.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (hprod_cont.intervalIntegrable _ _) (hprod_cont.intervalIntegrable _ _)]
  set α := x * (3 - x ^ 2) / 2
  set β := y * (3 - y ^ 2) / 2
  have h1 : ∫ t in (0 : ℝ)..x, diffOddFn x t * diffOddFn y t =
      (α - 1) * (β - 1) * x ^ 3 / 3 := by
    have hc : ∫ t in (0 : ℝ)..x, diffOddFn x t * diffOddFn y t =
        ∫ t in (0 : ℝ)..x, (α - 1) * (β - 1) * t ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.le] at ht
      rw [diffOddFn_eq_of_mem_Icc_left ht.1 ht.2,
        diffOddFn_eq_of_mem_Icc_left ht.1 (ht.2.trans hxy)]
      dsimp only [α, β]
      ring
    rw [hc]
    have hd : ∀ t ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ (α - 1) * (β - 1) * s ^ 3 / 3) ((α - 1) * (β - 1) * t ^ 2) t := by
      intro t _
      refine (((hasDerivAt_pow 3 t).const_mul ((α - 1) * (β - 1))).div_const (3 : ℝ)).congr_deriv ?_
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  have h2 : ∫ t in x..y, diffOddFn x t * diffOddFn y t =
      α * (β - 1) * (y ^ 3 - x ^ 3) / 3 - x * (β - 1) * (y ^ 2 - x ^ 2) / 2 := by
    have hc : ∫ t in x..y, diffOddFn x t * diffOddFn y t =
        ∫ t in x..y, (α * (β - 1) * t ^ 2 - x * (β - 1) * t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hxy] at ht
      rw [diffOddFn_eq_of_ge_right hx ht.1,
        diffOddFn_eq_of_mem_Icc_left (hx.le.trans ht.1) ht.2]
      dsimp only [α, β]
      ring
    rw [hc]
    have hd : ∀ t ∈ uIcc x y,
        HasDerivAt (fun s : ℝ ↦ α * (β - 1) * s ^ 3 / 3 - x * (β - 1) * s ^ 2 / 2)
          (α * (β - 1) * t ^ 2 - x * (β - 1) * t) t := by
      intro t _
      refine ((((hasDerivAt_pow 3 t).const_mul (α * (β - 1))).div_const (3 : ℝ)).sub
        (((hasDerivAt_pow 2 t).const_mul (x * (β - 1))).div_const (2 : ℝ))).congr_deriv ?_
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  have h3 : ∫ t in y..1, diffOddFn x t * diffOddFn y t =
      α * β * (1 - y ^ 3) / 3 - (α * y + β * x) * (1 - y ^ 2) / 2 + x * y * (1 - y) := by
    have hc : ∫ t in y..1, diffOddFn x t * diffOddFn y t =
        ∫ t in y..1, (α * β * t ^ 2 - (α * y + β * x) * t + x * y) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hy.le] at ht
      rw [diffOddFn_eq_of_ge_right hx (hxy.trans ht.1),
        diffOddFn_eq_of_ge_right (hx.trans_le hxy) ht.1]
      dsimp only [α, β]
      ring
    rw [hc]
    have hd : ∀ t ∈ uIcc y 1,
        HasDerivAt (fun s : ℝ ↦ α * β * s ^ 3 / 3 - (α * y + β * x) * s ^ 2 / 2 + x * y * s)
          (α * β * t ^ 2 - (α * y + β * x) * t + x * y) t := by
      intro t _
      refine (((((hasDerivAt_pow 3 t).const_mul (α * β)).div_const (3 : ℝ)).sub
        (((hasDerivAt_pow 2 t).const_mul (α * y + β * x)).div_const (2 : ℝ))).add
        ((hasDerivAt_id t).const_mul (x * y))).congr_deriv ?_
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  rw [h1, h2, h3]
  dsimp only [α, β]
  ring

/-- Lemma 2.5(ii): strict positivity `K_-(x, y) > 0` for all
`(x, y) \in (0, 1)^2`. -/
theorem gramKernelMinus_pos {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    0 < gramKernelMinus x y := by
  have hpos_of_le : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 1 → 0 < gramKernelMinus a b := by
    intro a b ha0 hab hb1
    rw [gramKernelMinus_eq ha0 hab hb1]
    have hb0 : 0 < b := ha0.trans_le hab
    have h1b : 0 < 1 - b := sub_pos.2 hb1
    have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
    have hfac : 0 < 3 * b - a ^ 2 * (b + 2) := by
      have h1 : a ^ 2 * (b + 2) ≤ b ^ 2 * (b + 2) := by nlinarith
      have h2 : 0 < b * (1 - b) * (b + 3) := by positivity
      linarith [show 3 * b - b ^ 2 * (b + 2) = b * (1 - b) * (b + 3) by ring]
    have hpre : 0 < a * (1 - b) ^ 2 := by positivity
    positivity
  rcases le_total x y with hxy | hyx
  · exact hpos_of_le hx0 hxy hy1
  · rw [gramKernelMinus_symm]
    exact hpos_of_le hy0 hyx hx1

/-- Lemma 2.5(iii): closed-form expression for `\kappa_-(x)` on
`(0, 1)`. -/
theorem kappaMinus_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    kappaMinus x = x * (1 - x) ^ 2 * (2 * x + 1) / 48 := by
  let pL : ℝ → ℝ := fun y ↦ y * (1 - x) ^ 2 * (3 * x - y ^ 2 * (x + 2)) / 12
  let pR : ℝ → ℝ := fun y ↦ x * (1 - y) ^ 2 * (3 * y - x ^ 2 * (y + 2)) / 12
  have hL_ae : gramKernelMinus x =ᵐ[volume.restrict (uIoc (0 : ℝ) x)] pL := by
    rw [uIoc_of_le hx0.le]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
    rw [gramKernelMinus_symm, gramKernelMinus_eq (mem_Ioc.1 hy).1 (mem_Ioc.1 hy).2 hx1]
  have hR_ae : gramKernelMinus x =ᵐ[volume.restrict (uIoc x 1)] pR := by
    rw [uIoc_of_le hx1.le]
    have hne1 : ∀ᵐ y ∂volume.restrict (Ioc x 1), y ≠ (1 : ℝ) := ae_iff.2 (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with y hy hyne
    exact gramKernelMinus_eq hx0 (mem_Ioc.1 hy).1.le (lt_of_le_of_ne (mem_Ioc.1 hy).2 hyne)
  have hL_int : IntervalIntegrable (gramKernelMinus x) volume 0 x :=
    (Continuous.intervalIntegrable (by unfold pL; fun_prop) 0 x).congr_ae hL_ae.symm
  have hR_int : IntervalIntegrable (gramKernelMinus x) volume x 1 :=
    (Continuous.intervalIntegrable (by unfold pR; fun_prop) x 1).congr_ae hR_ae.symm
  unfold kappaMinus
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hL_int hR_int,
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hL_ae),
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hR_ae)]
  have hL_val : ∫ y in (0 : ℝ)..x, pL y =
      (1 - x) ^ 2 * (3 * x ^ 3 / 2 - (x + 2) * x ^ 4 / 4) / 12 := by
    have hd : ∀ y ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ (1 - x) ^ 2 * (3 * x * s ^ 2 / 2 - (x + 2) * s ^ 4 / 4) / 12)
          (pL y) y := by
      intro y _
      refine (((((hasDerivAt_pow 2 y).const_mul (3 * x)).div_const (2 : ℝ)).sub
        (((hasDerivAt_pow 4 y).const_mul (x + 2)).div_const (4 : ℝ))).const_mul
        ((1 - x) ^ 2)).div_const (12 : ℝ) |>.congr_deriv ?_
      dsimp only [pL]
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; unfold pL; fun_prop)]
    ring
  have hR_val : ∫ y in x..1, pR y = x * ((1 - x) ^ 3 * (3 * x + 1) / 4 -
      x ^ 2 * ((1 - x) ^ 3 * (x + 3) / 4)) / 12 := by
    have hd : ∀ y ∈ uIcc x 1,
        HasDerivAt (fun s : ℝ ↦ x * (-(1 - s) ^ 3 * (3 * s + 1) / 4 -
          x ^ 2 * (-(1 - s) ^ 3 * (s + 3) / 4)) / 12) (pR y) y := by
      intro y _
      have h1 : HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 3 * (3 * s + 1) / 4)
          ((1 - y) ^ 2 * (3 * y)) y := by
        have hp : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (3 * (1 - y) ^ 2 * (-1)) y :=
          (((hasDerivAt_id y).const_sub 1).pow 3).congr_deriv (by norm_num)
        refine ((hp.neg.mul (((hasDerivAt_id y).const_mul 3).add_const 1)).div_const 4).congr_deriv
          ?_
        simp only [Pi.neg_apply, id_eq]
        ring
      have h2 : HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 3 * (s + 3) / 4)
          ((1 - y) ^ 2 * (y + 2)) y := by
        have hp : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (3 * (1 - y) ^ 2 * (-1)) y :=
          (((hasDerivAt_id y).const_sub 1).pow 3).congr_deriv (by norm_num)
        refine ((hp.neg.mul ((hasDerivAt_id y).add_const 3)).div_const 4).congr_deriv ?_
        simp only [Pi.neg_apply, id_eq]
        ring
      refine (((h1.sub (h2.const_mul (x ^ 2))).const_mul x).div_const 12).congr_deriv ?_
      dsimp only [pR]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; unfold pR; fun_prop)]
    ring
  rw [hL_val, hR_val]
  ring

/-- Lemma 2.5(iv): closed-form expression for `\kappa_+(x)^2` on
`(0, 1)`. -/
theorem kappaPlus_sq_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    kappaPlus x ^ 2 = (1 - x) ^ 3 * polyP x / 192 := by
  let ηFn : ℝ → ℝ := fun t ↦ max (|t| - x) 0
  have hη_mem : MemLp ηFn 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have hcont : Continuous ηFn := ((continuous_abs.sub continuous_const).max continuous_const)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t (Ioo_subset_Icc_self ht)
  let η : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := hη_mem.toLp ηFn
  have hη_coe : (η : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ηFn := hη_mem.coeFn_toLp
  have hsum_eq : projRampR x + projRampR (-x) = orthProjPoly2 η := by
    have hlin : rampPhi x + reflectL2 (rampPhi x) = poly2Lp (2 * x) 0 0 + η := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (rampPhi x) (reflectL2 (rampPhi x)),
        Lp.coeFn_add (poly2Lp (2 * x) 0 0) η,
        rampPhi_coeFn_ae x, reflectL2_coeFn_ae (rampPhi x),
        measurePreserving_neg_IooM11.quasiMeasurePreserving.ae (rampPhi_coeFn_ae x),
        poly2Lp_coeFn_ae (2 * x) 0 0, hη_coe] with t h1 h2 h3 h4 h5 h6 h7
      rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, h6, h7]
      simp only [rampPhiFn_apply, poly2Fn_apply, ηFn, zero_mul, add_zero]
      rcases le_total t (-x) with ht1 | ht1
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith),
          max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rcases le_total t x with ht2 | ht2
        · have habs : |t| ≤ x := abs_le.2 ⟨ht1, ht2⟩
          rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
          ring
        · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
          ring
    have hp0 : orthProjPoly2 (poly2Lp (2 * x) 0 0) = 0 :=
      orthProjPoly2_eq_zero_of_mem (poly2Lp_mem_poly2Submodule (2 * x) 0 0)
    rw [projRampR_neg x]
    rw [projRampR_def]
    rw [← orthProjPoly2_comm_reflectL2, ← map_add, hlin, map_add, hp0, zero_add]
  have hη_e0 : ⟪η, poly2Lp 1 0 0⟫_ℝ = (1 - x) ^ 2 := by
    rw [inner_poly2Lp_right]
    have hcongr : ∫ t in (-1 : ℝ)..1, (η : ℝ → ℝ) t * poly2Fn 1 0 0 t =
        ∫ t in (-1 : ℝ)..1, ηFn t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hη_coe
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hae, hne1] with t ht ht1 htI
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at htI
      rw [ht (mem_Ioo.2 ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩)]
      simp only [poly2Fn_apply, zero_mul, add_zero, mul_one]
    have hη_cont : Continuous ηFn := (continuous_abs.sub continuous_const).max continuous_const
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hη_cont.intervalIntegrable _ _) (hη_cont.intervalIntegrable _ _)]
    have hneg : ∫ t in (-1 : ℝ)..0, ηFn t = ∫ t in (0 : ℝ)..1, ηFn t := by
      conv_rhs =>
        rw [show (0 : ℝ) = -(-0) by norm_num, show (1 : ℝ) = -(-1) by norm_num,
          ← intervalIntegral.integral_comp_neg]
      simp only [neg_zero]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [ηFn, abs_neg]
    rw [hneg, ← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (hη_cont.intervalIntegrable _ _) (hη_cont.intervalIntegrable _ _)]
    have h0x : ∫ t in (0 : ℝ)..x, ηFn t = 0 := by
      have hc : ∫ t in (0 : ℝ)..x, ηFn t = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hx0.le] at ht
        simp [ηFn, abs_of_nonneg ht.1, ht.2]
      rw [hc, intervalIntegral.integral_zero]
    have hx1_int : ∫ t in x..1, ηFn t = (1 - x) ^ 2 / 2 := by
      have hc : ∫ t in x..1, ηFn t = ∫ t in x..1, (t - x) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hx1.le] at ht
        simp [ηFn, abs_of_nonneg (hx0.le.trans ht.1), ht.1]
      rw [hc]
      have hd : ∀ t ∈ uIcc x 1, HasDerivAt (fun s : ℝ ↦ (s - x) ^ 2 / 2) (t - x) t := by
        intro t _
        refine ((((hasDerivAt_id t).sub_const x).pow 2).div_const 2).congr_deriv ?_
        norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
      ring
    rw [h0x, hx1_int]
    ring
  have hη_e1 : ⟪η, poly2Lp 0 1 0⟫_ℝ = 0 := by
    rw [inner_poly2Lp_right]
    have hcongr : ∫ t in (-1 : ℝ)..1, (η : ℝ → ℝ) t * poly2Fn 0 1 0 t =
        ∫ t in (-1 : ℝ)..1, ηFn t * t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hη_coe
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hae, hne1] with t ht ht1 htI
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at htI
      rw [ht (mem_Ioo.2 ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩)]
      simp only [poly2Fn_apply, zero_add, one_mul, zero_mul, add_zero]
    have hcont : Continuous (fun t : ℝ ↦ ηFn t * t) :=
      ((continuous_abs.sub continuous_const).max continuous_const).mul continuous_id
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hneg : ∫ t in (-1 : ℝ)..0, ηFn t * t = -∫ t in (0 : ℝ)..1, ηFn t * t := by
      conv_rhs =>
        rw [show (0 : ℝ) = -(-0) by norm_num, show (1 : ℝ) = -(-1) by norm_num,
          ← intervalIntegral.integral_comp_neg, ← intervalIntegral.integral_neg]
      simp only [neg_zero]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [ηFn, abs_neg]
      ring
    rw [hneg]
    ring
  have hη_e2 : ⟪η, poly2Lp (-1 / 3) 0 1⟫_ℝ = (1 - x ^ 2) ^ 2 / 6 := by
    rw [inner_poly2Lp_right]
    have hcongr : ∫ t in (-1 : ℝ)..1, (η : ℝ → ℝ) t * poly2Fn (-1 / 3) 0 1 t =
        ∫ t in (-1 : ℝ)..1, ηFn t * (t ^ 2 - 1 / 3) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hη_coe
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hae, hne1] with t ht ht1 htI
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at htI
      rw [ht (mem_Ioo.2 ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩)]
      simp only [poly2Fn_apply, zero_mul, add_zero, one_mul]
      ring
    have hcont : Continuous (fun t : ℝ ↦ ηFn t * (t ^ 2 - 1 / 3)) :=
      ((continuous_abs.sub continuous_const).max continuous_const).mul (by fun_prop)
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hneg : ∫ t in (-1 : ℝ)..0, ηFn t * (t ^ 2 - 1 / 3) =
        ∫ t in (0 : ℝ)..1, ηFn t * (t ^ 2 - 1 / 3) := by
      conv_rhs =>
        rw [show (0 : ℝ) = -(-0) by norm_num, show (1 : ℝ) = -(-1) by norm_num,
          ← intervalIntegral.integral_comp_neg]
      simp only [neg_zero]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [ηFn, abs_neg]
      ring
    rw [hneg, ← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have h0x : ∫ t in (0 : ℝ)..x, ηFn t * (t ^ 2 - 1 / 3) = 0 := by
      have hc : ∫ t in (0 : ℝ)..x, ηFn t * (t ^ 2 - 1 / 3) = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hx0.le] at ht
        simp [ηFn, abs_of_nonneg ht.1, ht.2]
      rw [hc, intervalIntegral.integral_zero]
    have hx1_int : ∫ t in x..1, ηFn t * (t ^ 2 - 1 / 3) = (1 - x ^ 2) ^ 2 / 12 := by
      have hc : ∫ t in x..1, ηFn t * (t ^ 2 - 1 / 3) =
          ∫ t in x..1, (t ^ 3 - x * t ^ 2 - t / 3 + x / 3) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hx1.le] at ht
        simp only [ηFn, abs_of_nonneg (hx0.le.trans (mem_Icc.1 ht).1),
          max_eq_left (sub_nonneg.2 (mem_Icc.1 ht).1)]
        ring
      rw [hc]
      have hd : ∀ t ∈ uIcc x 1,
          HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4 - x * s ^ 3 / 3 - s ^ 2 / 6 + x * s / 3)
            (t ^ 3 - x * t ^ 2 - t / 3 + x / 3) t := by
        intro t _
        refine (((((hasDerivAt_pow 4 t).div_const 4).sub
          (((hasDerivAt_pow 3 t).const_mul x).div_const 3)).sub
          (((hasDerivAt_pow 2 t).div_const 6))).add
          (((hasDerivAt_id t).const_mul x).div_const 3)).congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
      ring
    rw [h0x, hx1_int]
    ring
  have hη_norm : ‖η‖ ^ 2 = 2 * (1 - x) ^ 3 / 3 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ t in Ioo (-1 : ℝ) 1, ⟪(η : ℝ → ℝ) t, (η : ℝ → ℝ) t⟫_ℝ =
        ∫ t in (-1 : ℝ)..1, ηFn t ^ 2 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 hη_coe
      have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.2 (by simp)
      filter_upwards [hae, hne1] with t ht ht1 htI
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at htI
      rw [ht (mem_Ioo.2 ⟨htI.1, lt_of_le_of_ne htI.2 ht1⟩), RCLike.inner_apply, conj_trivial, sq]
    have hcont : Continuous (fun t : ℝ ↦ ηFn t ^ 2) :=
      ((continuous_abs.sub continuous_const).max continuous_const).pow 2
    rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hneg : ∫ t in (-1 : ℝ)..0, ηFn t ^ 2 = ∫ t in (0 : ℝ)..1, ηFn t ^ 2 := by
      conv_rhs =>
        rw [show (0 : ℝ) = -(-0) by norm_num, show (1 : ℝ) = -(-1) by norm_num,
          ← intervalIntegral.integral_comp_neg]
      simp only [neg_zero]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [ηFn, abs_neg]
    rw [hneg, ← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have h0x : ∫ t in (0 : ℝ)..x, ηFn t ^ 2 = 0 := by
      have hc : ∫ t in (0 : ℝ)..x, ηFn t ^ 2 = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hx0.le] at ht
        simp [ηFn, abs_of_nonneg ht.1, ht.2]
      rw [hc, intervalIntegral.integral_zero]
    have hx1_int : ∫ t in x..1, ηFn t ^ 2 = (1 - x) ^ 3 / 3 := by
      have hc : ∫ t in x..1, ηFn t ^ 2 = ∫ t in x..1, (t - x) ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hx1.le] at ht
        simp [ηFn, abs_of_nonneg (hx0.le.trans ht.1), ht.1]
      rw [hc]
      have hd : ∀ t ∈ uIcc x 1, HasDerivAt (fun s : ℝ ↦ (s - x) ^ 3 / 3) ((t - x) ^ 2) t := by
        intro t _
        refine ((((hasDerivAt_id t).sub_const x).pow 3).div_const 3).congr_deriv ?_
        norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by apply Continuous.intervalIntegrable; fun_prop)]
      ring
    rw [h0x, hx1_int]
    ring
  have he00 : ⟪poly2Lp 1 0 0, poly2Lp 1 0 0⟫_ℝ = 2 := by
    rw [inner_poly2Lp_poly2Lp]
    have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s) (poly2Fn 1 0 0 t * poly2Fn 1 0 0 t) t := by
      intro t _
      refine (hasDerivAt_id t).congr_deriv ?_
      simp [poly2Fn_apply]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by simp only [poly2Fn_apply]; apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  have he22 : ⟪poly2Lp (-1 / 3) 0 1, poly2Lp (-1 / 3) 0 1⟫_ℝ = 8 / 45 := by
    rw [inner_poly2Lp_poly2Lp]
    have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5 - 2 * s ^ 3 / 9 + s / 9)
          (poly2Fn (-1 / 3) 0 1 t * poly2Fn (-1 / 3) 0 1 t) t := by
      intro t _
      refine ((((hasDerivAt_pow 5 t).div_const (5 : ℝ)).sub
        (((hasDerivAt_pow 3 t).const_mul (2 : ℝ)).div_const (9 : ℝ))).add
        ((hasDerivAt_id t).div_const (9 : ℝ))).congr_deriv ?_
      simp only [poly2Fn_apply]
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by simp only [poly2Fn_apply]; apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  have he02 : ⟪poly2Lp 1 0 0, poly2Lp (-1 / 3) 0 1⟫_ℝ = 0 := by
    rw [inner_poly2Lp_poly2Lp]
    have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - s / 3)
          (poly2Fn 1 0 0 t * poly2Fn (-1 / 3) 0 1 t) t := by
      intro t _
      refine (((hasDerivAt_pow 3 t).div_const (3 : ℝ)).sub
        ((hasDerivAt_id t).div_const (3 : ℝ))).congr_deriv ?_
      simp only [poly2Fn_apply]
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by simp only [poly2Fn_apply]; apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  have hproj_norm : ‖projPoly2 η‖ ^ 2 = (1 - x) ^ 4 / 2 + 5 * (1 - x ^ 2) ^ 4 / 32 := by
    rw [projPoly2_eq_explicit, hη_e0, hη_e1, hη_e2]
    simp only [mul_zero, zero_smul, add_zero]
    set c0 := (1 / 2 : ℝ) * (1 - x) ^ 2
    set c2 := (45 / 8 : ℝ) * ((1 - x ^ 2) ^ 2 / 6)
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      conj_trivial, he02, mul_zero, mul_zero, mul_zero, add_zero,
      mul_pow, mul_pow, ← real_inner_self_eq_norm_sq (poly2Lp 1 0 0),
      ← real_inner_self_eq_norm_sq (poly2Lp (-1 / 3) 0 1), he00, he22,
      Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    dsimp only [c0, c2]
    ring
  have horth_norm : ‖orthProjPoly2 η‖ ^ 2 = ‖η‖ ^ 2 - ‖projPoly2 η‖ ^ 2 := by
    have hdecomp : η = orthProjPoly2 η + projPoly2 η := (sub_add_cancel η (projPoly2 η)).symm
    have horth : ⟪orthProjPoly2 η, projPoly2 η⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).1 (orthProjPoly2_mem_orthogonal η) _ (projPoly2_mem η)
    have hsq : ‖η‖ ^ 2 = ‖orthProjPoly2 η‖ ^ 2 + ‖projPoly2 η‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, horth]
      ring
    linarith
  unfold kappaPlus
  rw [hsum_eq, mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two, horth_norm, hη_norm,
    hproj_norm]
  unfold polyP
  ring

end Papers.arxiv_2609_34516

end
