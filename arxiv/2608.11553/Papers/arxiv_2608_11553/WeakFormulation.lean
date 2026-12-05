module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.CylinderIBP

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Convective Cancellation and Leray--Hopf Weak Formulation

Weak--strong convective difference cancellation on $H$, Hilbert--Schmidt strain bounds, admissible
space-time test fields, and the Leray--Hopf weak solution predicate for `\eqref{eq:weak-form}`.

## Main declarations

* `abs_convPairing_le_velGradNorm_mul_norm_sq`
* `setIntegral_convectiveDifference_eq_neg_convPairing`
* `abs_setIntegral_convPairing_le_eLpNorm_top`
* `IsAdmissibleTestField`, `IsLerayHopfSolution`

## Source correspondence (`main.tex`)

* Section 2 (`\label{sec:LH}`, `\eqref{eq:weak-form}`): `IsAdmissibleTestField`,
  `IsLerayHopfSolution`.
* Section 4 (`\label{prop:extension}` weak--strong convective estimate `\eqref{eq:weak-strong}`):
  `setIntegral_convectiveDifference_eq_neg_convPairing`,
  `abs_setIntegral_convPairing_le_eLpNorm_top`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Convective difference identity and Hilbert--Schmidt strain bound -/

theorem abs_convPairing_le_velGradNorm_mul_norm_sq (w : Vec3) (G : VelGrad3) :
    |convPairing w G| ≤ velGradNorm G * ‖w‖ ^ 2 := by
  have hwn : ∑ i : Fin 3, w i ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hrow (i : Fin 3) : (∑ j : Fin 3, G i j * w j) ^ 2 ≤ (∑ j : Fin 3, G i j ^ 2) * ‖w‖ ^ 2 := by
    rw [← hwn]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ G i j) (fun j ↦ w j)
  have houter :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |w i|) (fun i ↦ |∑ j : Fin 3, G i j * w j|)
  have hsq : |convPairing w G| ^ 2 ≤ (velGradNorm G * ‖w‖ ^ 2) ^ 2 := by
    have hstep1 : |convPairing w G| ≤ ∑ i : Fin 3, |w i| * |∑ j : Fin 3, G i j * w j| := by
      calc |convPairing w G|
          = |∑ i : Fin 3, w i * ∑ j : Fin 3, G i j * w j| := by
            congr 1; simp_rw [convPairing_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ i : Fin 3, |w i * ∑ j : Fin 3, G i j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin 3, |w i| * |∑ j : Fin 3, G i j * w j| := by simp_rw [abs_mul]
    have hstep2 : (∑ i : Fin 3, |w i| * |∑ j : Fin 3, G i j * w j|) ^ 2 ≤
        (velGradNorm G * ‖w‖ ^ 2) ^ 2 := by
      refine houter.trans ?_
      simp only [sq_abs, hwn]
      have hsum_row :
          ∑ i : Fin 3, (∑ j : Fin 3, G i j * w j) ^ 2 ≤ velGradNormSq G * ‖w‖ ^ 2 := by
        calc ∑ i : Fin 3, (∑ j : Fin 3, G i j * w j) ^ 2
            ≤ ∑ i : Fin 3, (∑ j : Fin 3, G i j ^ 2) * ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
          _ = velGradNormSq G * ‖w‖ ^ 2 := by rw [← Finset.sum_mul, velGradNormSq_apply]
      calc ‖w‖ ^ 2 * ∑ i : Fin 3, (∑ j : Fin 3, G i j * w j) ^ 2
          ≤ ‖w‖ ^ 2 * (velGradNormSq G * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_row (sq_nonneg _)
        _ = (velGradNorm G) ^ 2 * (‖w‖ ^ 2) ^ 2 := by rw [velGradNorm_sq]; ring
        _ = (velGradNorm G * ‖w‖ ^ 2) ^ 2 := by ring
    exact (pow_le_pow_left₀ (abs_nonneg _) hstep1 2).trans hstep2
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (velGradNorm_nonneg _) (sq_nonneg _))).mp hsq

/-- Weak--strong convective difference identity on $H$: for $u \in H$ and $v \in \mathscr{V}$,
$\int_D \bigl(u \cdot (v \cdot \nabla)v - (u \otimes u) : \nabla v\bigr)\,dx = -\int_D
((u - v) \otimes (u - v)) : \nabla v\,dx$. -/
theorem setIntegral_convectiveDifference_eq_neg_convPairing (u : CylH) (v : scriptV) :
    (∫ x in cylinderSet,
        ⟪(u.1 : Vec3 → Vec3) x, TauCeti.PDE.directionalConvection (v : Vec3 → Vec3) v x⟫_ℝ) -
      (∫ x in cylinderSet,
        convPairing ((u.1 : Vec3 → Vec3) x) (velGradOfField (v : Vec3 → Vec3) x)) =
      -∫ x in cylinderSet,
        convPairing ((u.1 : Vec3 → Vec3) x - (v : Vec3 → Vec3) x)
          (velGradOfField (v : Vec3 → Vec3) x) := by
  obtain ⟨⟨U, hU, hc, hv_cd⟩, -, -, -⟩ := v.2
  have hv1 : ContDiffOn ℝ 1 (v : Vec3 → Vec3) U := hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  let w : CylH := ⟨u.1 - toCylL2ₗ v, HSubmodule.sub_mem u.2
    (Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨v, rfl⟩))⟩
  let q : Vec3 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖(v : Vec3 → Vec3) x‖ ^ 2
  have hq : ContDiffOn ℝ 1 q U := contDiffOn_const.mul (hv1.norm_sq ℝ)
  have horth := setIntegral_inner_gradient_eq_zero_of_mem_H w hU hc hq
  have hw_ae : (w.1 : Vec3 → Vec3) =ᵐ[cylDomainMeas]
      fun x ↦ (u.1 : Vec3 → Vec3) x - (v : Vec3 → Vec3) x := by
    filter_upwards [Lp.coeFn_sub u.1 (toCylL2ₗ v), toCylL2ₗ_coeFn_ae v] with x hx1 hx2
    change (u.1 - toCylL2ₗ v) x = _
    rw [hx1, Pi.sub_apply, hx2]
  have horth' :
      ∫ x in cylinderSet, ⟪(u.1 : Vec3 → Vec3) x - (v : Vec3 → Vec3) x, ∇ q x⟫_ℝ = 0 := by
    rw [← horth]
    refine (integral_congr_ae ?_).symm
    filter_upwards [hw_ae] with x hx
    rw [hx]
  have hptwise : ∀ x ∈ cylinderSet,
      ⟪(u.1 : Vec3 → Vec3) x, TauCeti.PDE.directionalConvection (v : Vec3 → Vec3) v x⟫_ℝ -
          convPairing ((u.1 : Vec3 → Vec3) x) (velGradOfField (v : Vec3 → Vec3) x) +
          convPairing ((u.1 : Vec3 → Vec3) x - (v : Vec3 → Vec3) x)
            (velGradOfField (v : Vec3 → Vec3) x) =
        -⟪(u.1 : Vec3 → Vec3) x - (v : Vec3 → Vec3) x, ∇ q x⟫_ℝ := by
    intro x hx
    have hvx : DifferentiableAt ℝ (v : Vec3 → Vec3) x :=
      (hv1.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hc (cylinderSet_subset_cylinderClosure hx)))
    have hgrad_q : ∇ q x = WithLp.toLp 2 fun j : Fin 3 ↦
        ∑ i : Fin 3, (v : Vec3 → Vec3) x i * velGradOfField (v : Vec3 → Vec3) x i j := by
      have hfd_q : HasFDerivAt q (innerSL ℝ (WithLp.toLp 2 fun j : Fin 3 ↦
          ∑ i : Fin 3, (v : Vec3 → Vec3) x i * velGradOfField (v : Vec3 → Vec3) x i j)) x := by
        refine (hvx.hasFDerivAt.norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
        ext z
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
        have hinner_v : ⟪(v : Vec3 → Vec3) x, fderiv ℝ (v : Vec3 → Vec3) x z⟫_ℝ =
            ∑ i : Fin 3, (v : Vec3 → Vec3) x i *
              ∑ j : Fin 3, velGradOfField (v : Vec3 → Vec3) x i j * z j := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.inner_apply, conj_trivial]
          have hf_i : fderiv ℝ (v : Vec3 → Vec3) x z i =
              ⟪∇ (fun y ↦ (v : Vec3 → Vec3) y i) x, z⟫_ℝ := by
            rw [inner_gradient_left]
            have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hvx.hasFDerivAt
            exact (congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L z) hcomp.fderiv).symm
          rw [hf_i, PiLp.inner_apply]
          simp only [velGradOfField_def, RCLike.inner_apply, conj_trivial]
          rw [mul_comm]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hsum_swap :
            ∑ j : Fin 3, (∑ i : Fin 3, (v : Vec3 → Vec3) x i *
                velGradOfField (v : Vec3 → Vec3) x i j) * z j =
              ∑ i : Fin 3, (v : Vec3 → Vec3) x i *
                ∑ j : Fin 3, velGradOfField (v : Vec3 → Vec3) x i j * z j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hsum_eq : ∑ j : Fin 3, ((fderiv ℝ (v : Vec3 → Vec3) x) z) j * (v : Vec3 → Vec3) x j =
            ⟪(v : Vec3 → Vec3) x, fderiv ℝ (v : Vec3 → Vec3) x z⟫_ℝ := by
          rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
        have hlhs : (1 / 2 : ℝ) * ((2 : ℕ) * ∑ j : Fin 3,
            ((fderiv ℝ (v : Vec3 → Vec3) x) z) j * (v : Vec3 → Vec3) x j) =
            ⟪(v : Vec3 → Vec3) x, fderiv ℝ (v : Vec3 → Vec3) x z⟫_ℝ := by
          rw [Nat.cast_ofNat, ← hsum_eq]; ring
        have hrhs : ⟪z, WithLp.toLp 2 fun j : Fin 3 ↦
            ∑ i : Fin 3, (v : Vec3 → Vec3) x i * velGradOfField (v : Vec3 → Vec3) x i j⟫_ℝ =
            ∑ j : Fin 3, (∑ i : Fin 3, (v : Vec3 → Vec3) x i *
              velGradOfField (v : Vec3 → Vec3) x i j) * z j := by
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial]
        change (1 / 2 : ℝ) * ((2 : ℕ) * ∑ j : Fin 3, ((fderiv ℝ (v : Vec3 → Vec3) x) z) j *
          (v : Vec3 → Vec3) x j) = ⟪WithLp.toLp 2 fun j : Fin 3 ↦
            ∑ i : Fin 3, (v : Vec3 → Vec3) x i * velGradOfField (v : Vec3 → Vec3) x i j, z⟫_ℝ
        rw [real_inner_comm, hlhs, hrhs, hsum_swap, hinner_v]
      rw [gradient, hfd_q.fderiv]
      exact (toDual ℝ Vec3).symm_apply_apply _
    have hconv_v (a : Vec3) :
        ⟪a, TauCeti.PDE.directionalConvection (v : Vec3 → Vec3) v x⟫_ℝ =
          ∑ i : Fin 3, ∑ j : Fin 3, a i * (v : Vec3 → Vec3) x j *
            velGradOfField (v : Vec3 → Vec3) x i j := by
      rw [TauCeti.PDE.directionalConvection_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]
      have hf_i : fderiv ℝ (v : Vec3 → Vec3) x ((v : Vec3 → Vec3) x) i =
          ⟪∇ (fun y ↦ (v : Vec3 → Vec3) y i) x, (v : Vec3 → Vec3) x⟫_ℝ := by
        rw [inner_gradient_left]
        have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hvx.hasFDerivAt
        exact (congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L ((v : Vec3 → Vec3) x)) hcomp.fderiv).symm
      rw [hf_i, PiLp.inner_apply]
      simp only [velGradOfField_def, RCLike.inner_apply, conj_trivial]
      rw [mul_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (mul_assoc _ _ _).symm
    rw [hconv_v ((u.1 : Vec3 → Vec3) x), hgrad_q, PiLp.inner_apply]
    simp only [convPairing_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      Finset.sum_mul]
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hgrad_cont := (velGradOfField_contDiffOn_zero hU hv1).continuousOn
  have hgnorm_cont := continuousOn_velGradNorm_of_contDiffOn hU hv1
  obtain ⟨M, hM⟩ := isCompact_cylinderClosure.exists_bound_of_continuousOn (hgnorm_cont.mono hc)
  have hu_memLp : MemLp (u.1 : Vec3 → Vec3) 2 cylDomainMeas := Lp.memLp u.1
  have hv_memLp : MemLp (v : Vec3 → Vec3) 2 cylDomainMeas :=
    memLp_of_contDiffOn_open_cylinderClosure hU hc (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top))
  have hdc_memLp : MemLp (TauCeti.PDE.directionalConvection (v : Vec3 → Vec3) v) 2 cylDomainMeas :=
    memLp_of_contDiffOn_open_cylinderClosure hU hc
      ((hv1.fderiv_of_isOpen hU le_rfl).clm_apply (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)))
  have hint1 : IntegrableOn
      (fun x ↦ ⟪(u.1 : Vec3 → Vec3) x, TauCeti.PDE.directionalConvection (v : Vec3 → Vec3) v x⟫_ℝ)
      cylinderSet volume := by
    refine (L2.integrable_inner u.1 (hdc_memLp.toLp _)).congr ?_
    filter_upwards [hdc_memLp.coeFn_toLp] with x hx
    rw [hx]
  have hint_conv (z : Vec3 → Vec3) (hz : MemLp z 2 cylDomainMeas) :
      IntegrableOn (fun x ↦ convPairing (z x) (velGradOfField (v : Vec3 → Vec3) x))
        cylinderSet volume := by
    have haes_z := hz.aestronglyMeasurable
    have haes_g : AEStronglyMeasurable (fun x i j ↦ velGradOfField (v : Vec3 → Vec3) x i j)
        cylDomainMeas :=
      (hgrad_cont.aestronglyMeasurable hU.measurableSet).mono_measure
        (Measure.restrict_mono (cylinderSet_subset_cylinderClosure.trans hc) le_rfl)
    have haes_pair : AEStronglyMeasurable
        (fun x ↦ convPairing (z x) (velGradOfField (v : Vec3 → Vec3) x)) cylDomainMeas := by
      change AEStronglyMeasurable
        (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          z x i * z x j * velGradOfField (v : Vec3 → Vec3) x i j) cylDomainMeas
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hzi : AEStronglyMeasurable (fun x : Vec3 ↦ z x i) cylDomainMeas :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable haes_z
      have hzj : AEStronglyMeasurable (fun x : Vec3 ↦ z x j) cylDomainMeas :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable haes_z
      have hgij : AEStronglyMeasurable
          (fun x : Vec3 ↦ velGradOfField (v : Vec3 → Vec3) x i j) cylDomainMeas :=
        ((continuous_apply (A := fun _ : Fin 3 ↦ ℝ) j).comp
          (continuous_apply (A := fun _ : Fin 3 ↦ Fin 3 → ℝ) i)).comp_aestronglyMeasurable haes_g
      exact (hzi.mul hzj).mul hgij
    refine Integrable.mono' ((hz.integrable_norm_pow two_ne_zero).const_mul M) haes_pair ?_
    filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
    rw [Real.norm_eq_abs]
    have hMx : velGradNorm (velGradOfField (v : Vec3 → Vec3) x) ≤ M := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (velGradNorm_nonneg _)] using
        hM x (cylinderSet_subset_cylinderClosure hx)
    exact (abs_convPairing_le_velGradNorm_mul_norm_sq (z x) _).trans
      (mul_le_mul_of_nonneg_right hMx (sq_nonneg _))
  have hint2 := hint_conv _ hu_memLp
  have hint3 := hint_conv _ (hu_memLp.sub hv_memLp)
  have hsum_zero :
      (∫ x in cylinderSet,
          ⟪(u.1 : Vec3 → Vec3) x, TauCeti.PDE.directionalConvection (v : Vec3 → Vec3) v x⟫_ℝ) -
        (∫ x in cylinderSet, convPairing ((u.1 : Vec3 → Vec3) x)
          (velGradOfField (v : Vec3 → Vec3) x)) +
        (∫ x in cylinderSet, convPairing ((u.1 : Vec3 → Vec3) x - (v : Vec3 → Vec3) x)
          (velGradOfField (v : Vec3 → Vec3) x)) = 0 := by
    rw [← integral_sub (f := fun x ↦ ⟪(u.1 : Vec3 → Vec3) x,
        TauCeti.PDE.directionalConvection (v : Vec3 → Vec3) v x⟫_ℝ)
      (g := fun x ↦ convPairing ((u.1 : Vec3 → Vec3) x) (velGradOfField (v : Vec3 → Vec3) x))
      hint1 hint2,
      ← integral_add (f := fun x ↦ ⟪(u.1 : Vec3 → Vec3) x,
        TauCeti.PDE.directionalConvection (v : Vec3 → Vec3) v x⟫_ℝ -
        convPairing ((u.1 : Vec3 → Vec3) x) (velGradOfField (v : Vec3 → Vec3) x))
      (g := fun x ↦ convPairing ((u.1 : Vec3 → Vec3) x - (v : Vec3 → Vec3) x)
        (velGradOfField (v : Vec3 → Vec3) x)) (hint1.sub hint2) hint3,
      setIntegral_congr_fun measurableSet_cylinderSet hptwise, integral_neg, horth', neg_zero]
  linarith

/-- Spatial $L^\infty$--$L^2$--$L^2$ convective bound
$\left|\int_D (w \otimes w) : \nabla v\,dx\right| \le \|\nabla v\|_{L^\infty(D)}
\|w\|_{L^2(D)}^2$. -/
theorem abs_setIntegral_convPairing_le_eLpNorm_top {w v : Vec3 → Vec3} {U : Set Vec3}
    (hU : IsOpen U) (hc : cylinderClosure ⊆ U) (hv : ContDiffOn ℝ 1 v U)
    (hw : MemLp w 2 cylDomainMeas) :
    |∫ x in cylinderSet, convPairing (w x) (velGradOfField v x)| ≤
      (eLpNorm (fun x ↦ velGradNorm (velGradOfField v x)) (∞ : ℝ≥0∞) cylDomainMeas).toReal *
        ∫ x in cylinderSet, ‖w x‖ ^ 2 := by
  have hgnorm_cont := continuousOn_velGradNorm_of_contDiffOn hU hv
  have hgnorm_aes : AEStronglyMeasurable (fun x ↦ velGradNorm (velGradOfField v x)) cylDomainMeas :=
    (hgnorm_cont.aestronglyMeasurable hU.measurableSet).mono_measure
      (Measure.restrict_mono (cylinderSet_subset_cylinderClosure.trans hc) le_rfl)
  obtain ⟨M, hM⟩ := isCompact_cylinderClosure.exists_bound_of_continuousOn (hgnorm_cont.mono hc)
  have hlt_top : eLpNorm (fun x ↦ velGradNorm (velGradOfField v x)) (∞ : ℝ≥0∞) cylDomainMeas <
      (∞ : ℝ≥0∞) := by
    rw [eLpNorm_exponent_top hgnorm_aes]
    refine (eLpNormEssSup_le_of_ae_bound (C := M) ?_).trans_lt ENNReal.ofReal_lt_top
    filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
    simpa [Real.norm_eq_abs] using hM x (cylinderSet_subset_cylinderClosure hx)
  let K : ℝ := (eLpNorm (fun x ↦ velGradNorm (velGradOfField v x)) (∞ : ℝ≥0∞) cylDomainMeas).toReal
  have hae_K : ∀ᵐ x ∂cylDomainMeas, velGradNorm (velGradOfField v x) ≤ K := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun x ↦ velGradNorm (velGradOfField v x))
        (μ := cylDomainMeas)] with x hx
    rw [← eLpNorm_exponent_top hgnorm_aes] at hx
    have h1 : ENNReal.ofReal (velGradNorm (velGradOfField v x)) ≤
        eLpNorm (fun x ↦ velGradNorm (velGradOfField v x)) (∞ : ℝ≥0∞) cylDomainMeas := by
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (velGradNorm_nonneg _)] using hx
    rwa [← ENNReal.ofReal_toReal hlt_top.ne,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hw.integrable_norm_pow two_ne_zero).const_mul K) ?_
  filter_upwards [hae_K] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_convPairing_le_velGradNorm_mul_norm_sq (w x) (velGradOfField v x)).trans
    (mul_le_mul_of_nonneg_right hx (sq_nonneg _))

/-! ### 2. Admissible test fields and Leray--Hopf solutions (`\eqref{eq:weak-form}`) -/

/-- Admissible smooth solenoidal space-time test field $\varphi$ on $\overline{D} \times [0, T]$
vanishing at $t = T$ and belonging slicewise to $\mathscr{V}$. -/
def IsAdmissibleTestField (T : ℝ) (φ : Spacetime3 → Vec3) : Prop :=
  (∃ (U : Set Vec3) (I : Set ℝ),
    IsOpen U ∧ cylinderClosure ⊆ U ∧ IsOpen I ∧ Icc 0 T ⊆ I ∧ ContDiffOn ℝ ∞ φ (U ×ˢ I)) ∧
  (∀ t ∈ Icc 0 T, (fun x ↦ φ (x, t)) ∈ scriptV) ∧
  (∀ x ∈ cylinderClosure, φ (x, T) = 0)

theorem isAdmissibleTestField_def (T : ℝ) (φ : Spacetime3 → Vec3) :
    IsAdmissibleTestField T φ =
      ((∃ (U : Set Vec3) (I : Set ℝ),
        IsOpen U ∧ cylinderClosure ⊆ U ∧ IsOpen I ∧ Icc 0 T ⊆ I ∧ ContDiffOn ℝ ∞ φ (U ×ˢ I)) ∧
      (∀ t ∈ Icc 0 T, (fun x ↦ φ (x, t)) ∈ scriptV) ∧
      (∀ x ∈ cylinderClosure, φ (x, T) = 0)) := rfl

/-- Leray--Hopf weak solution $u \in L^\infty(0, T; H) \cap L^2(0, T; V) \cap C_{\rm w}([0, T]; H)$
on $D \times (0, T)$ with initial datum $v_0 \in H$, force $f$, mixed boundary conditions
`\eqref{eq:boundary}`, weak formulation `\eqref{eq:weak-form}`, and energy inequality. -/
def IsLerayHopfSolution (T : ℝ) (v₀ : Vec3 → Vec3) (f u : Spacetime3 → Vec3) : Prop :=
  0 < T ∧
  MemLp v₀ 2 cylDomainMeas ∧
  (∃ hv₀ : CylH, (hv₀.1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] v₀) ∧
  AEStronglyMeasurable u (cylDomainMeas.prod (timeIntervalMeas T)) ∧
  (∃ C : ℝ, ∀ t ∈ Icc 0 T,
    ∃ ht : CylH, ((ht.1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ u (x, t)) ∧ ‖ht‖ ≤ C) ∧
  (∀ ψ : CylH,
    ContinuousOn (fun t ↦ ∫ x in cylinderSet, ⟪u (x, t), (ψ.1 : Vec3 → Vec3) x⟫_ℝ) (Icc 0 T)) ∧
  ((fun x ↦ u (x, 0)) =ᵐ[cylDomainMeas] v₀) ∧
  ∃ w : ℝ → CylV,
    AEStronglyMeasurable w (timeIntervalMeas T) ∧
    Integrable (fun t ↦ ‖w t‖ ^ 2) (timeIntervalMeas T) ∧
    (∀ᵐ t ∂timeIntervalMeas T,
      ((h1ToL2 (w t)).1 : Vec3 → Vec3) =ᵐ[cylDomainMeas] fun x ↦ u (x, t)) ∧
    (∀ φ : Spacetime3 → Vec3, IsAdmissibleTestField T φ →
      Integrable (fun z ↦ ⟪f z, φ z⟫_ℝ) (cylDomainMeas.prod (timeIntervalMeas T)) ∧
      -(∫ t in Ioo 0 T, ∫ x in cylinderSet, ⟪u (x, t), deriv (fun s ↦ φ (x, s)) t⟫_ℝ) +
        (∫ t in Ioo 0 T, ∫ x in cylinderSet,
          velGradPairing (weakGrad (w t).1 x) (velGradOfField (fun y ↦ φ (y, t)) x)) -
        (∫ t in Ioo 0 T, ∫ x in cylinderSet,
          convPairing (u (x, t)) (velGradOfField (fun y ↦ φ (y, t)) x)) =
        (∫ x in cylinderSet, ⟪v₀ x, φ (x, 0)⟫_ℝ) +
        (∫ t in Ioo 0 T, ∫ x in cylinderSet, ⟪f (x, t), φ (x, t)⟫_ℝ)) ∧
    Integrable (fun z ↦ ⟪f z, u z⟫_ℝ) (cylDomainMeas.prod (timeIntervalMeas T)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖u (x, t)‖ ^ 2) +
        (∫ s in Ioo 0 t, cylH1GradSq (w s).1) ≤
      (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖v₀ x‖ ^ 2) +
        (∫ s in Ioo 0 t, ∫ x in cylinderSet, ⟪f (x, s), u (x, s)⟫_ℝ))

end Papers.arxiv_2608_11553
