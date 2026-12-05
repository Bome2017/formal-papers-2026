module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahat Pandapotan Nainggolan, Julius Fergy
   Tiongson Rabago, Hirofumi Notsu, "Numerical methods for diffusion coefficient recovery",
   arXiv:2602.01656 (v1), https://arxiv.org/abs/2602.01656. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01656.Defs
public import PaperLib.Analysis.InnerProductSpace.ComplexGarding

import PaperLib.Analysis.EllipticBoundarySystems.ShearChart
import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import all TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Forward and Adjoint Well-Posedness, Gauss--Green IBP, and Equivalence for `arxiv-2602.01656`

This module formalizes Section 2.1 (Lemma 2.4, Problem 1.1 ↔ Problem 2.1 equivalence, and the
forward parameter-to-state map `F`) and Section 2.4 (Problem 2.16 adjoint well-posedness) of
Nainggolan, Rabago, and Notsu, *Numerical methods for diffusion coefficient recovery*
(`arXiv:2602.01656v1`).

## Main results

* `convectionRealForm_self_eq`: Gauss--Green integration by parts for `b ∈ W^{1,∞}(Ω)^d` on a
  bounded Lipschitz domain `Ω ⊂ ℝ^d`, establishing
  `(b · ∇u, u)_{0,Ω} = -(1/2) ((∇ · b) u, u)_{0,Ω} + (1/2) ⟨(b · n) u, u⟩_Γ` (`main.tex:457-463`).
* `lemma_2_4_coercivity`, `lemma_2_4_wellPosed`, `lemma_2_4_stability`: **Lemma 2.4**
  (`lem:coercivity`, `eq:uniform_estimate`), proving uniform coercivity `Re B(v, v; α) ≥ αMin ‖v‖²`,
  existence and uniqueness of weak solutions to Problem 2.3, and the uniform stability bound
  `‖u‖_{1,Ω} ≤ (1 / αMin) (‖Q‖_{0,Ω} + ‖f‖_{-1/2,Γ} + ‖g‖_{-1/2,Γ})`.
* `isWeakSolution_im_eq_zero_iff_isCauchySolution`,
  `isCauchySolution_iff_forwardMap_im_eq_zero`: full equivalence between Problem 1.1 and
  Problem 2.1 (`main.tex:388-411`).
* `forwardMap`: the parameter-to-state map `F : L^∞(Ω) → H¹(Ω; ℂ)` (`eq:mapping_F`), defined on
  the open positive cone `{α | IsPosCoeff Ω α} ⊃ 𝒜̄`, together with its uniform bounds and
  stability with respect to `H^{-1/2}(Γ)` and `L²(Γ)` Neumann data (`eq:stability_noisy`).
* `problem_2_16_adjoint_wellPosed`, `adjointSolution`: well-posedness and stability of the adjoint
  Problem 2.16 (`prob:adjoint_weak_form`, `main.tex:968-984`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_01656

/-! ### 1. Surface Measure Finiteness, Outward Normal Bounds, and `W^{1,∞}` Trace Boundedness -/

section BoundaryBounds

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The `(d - 1)`-dimensional Euclidean surface measure on `∂Ω` of a bounded Lipschitz domain is
finite. -/
theorem isFiniteMeasure_euclideanSurfaceMeasure
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  TauCeti.PDE.isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ

/-- The Borel outward unit normal satisfies `‖outwardNormal Ω y‖ ≤ 1` everywhere. -/
theorem norm_outwardNormal_le_one (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : ‖outwardNormal Ω y‖ ≤ 1 := by
  rw [outwardNormal_def, TauCeti.outerNormalBorel_def]
  by_cases hy : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens _) (Ω : Set _)
  · rw [Set.indicator_of_mem hy, TauCeti.norm_outerNormal hy]
  · rw [Set.indicator_of_notMem hy, norm_zero]
    exact zero_le_one

/-- Each coordinate of `outwardNormal Ω` has absolute value at most `1`. -/
theorem abs_outwardNormal_apply_le_one (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |outwardNormal Ω y i| ≤ 1 := by
  have h1 : |outwardNormal Ω y i| ≤ ‖outwardNormal Ω y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (outwardNormal Ω y) i
  exact h1.trans (norm_outwardNormal_le_one Ω y)

private lemma exists_continuousOn_closure_of_w1Infty (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : TauCeti.W1p volume Ω ⊤) :
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        volume_lt_top_of_isBoundedLipschitzDomain hΩ⟩
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      TauCeti.W1p.value (TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) w)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f ∧
      TauCeti.PDE.frontierTraceEuclidL hd hΩ
          (TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) w)
        =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      volume_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  let p : ℝ≥0 := (d : ℝ≥0) + 1
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by
    change (1 : ℝ≥0∞) ≤ ((d : ℝ≥0) + 1 : ℝ≥0)
    have h1 : (1 : ℝ≥0) ≤ (d : ℝ≥0) + 1 := by exact_mod_cast Nat.le_add_left 1 d
    exact_mod_cast h1
  have : Fact ((1 : ℝ≥0∞) ≤ (p : ℝ≥0∞)) := ⟨hp1⟩
  let wp : TauCeti.W1p volume Ω (p : ℝ≥0∞) :=
    TauCeti.W1p.ofExponentLE (le_top : (p : ℝ≥0∞) ≤ ⊤) w
  obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e := (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'_eq : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x'
    exact ⟨fun ⟨x, hx, hxx'⟩ ↦ by
        simpa only [← hxx', Set.mem_preimage, e.symm_apply_apply] using hx,
      fun hx ↦ ⟨e.symm x', hx, e.apply_symm_apply x'⟩⟩
  let wp' : TauCeti.W1p volume Ω' (p : ℝ≥0∞) :=
    TauCeti.W1p.compAffineIsometryEquivL e.symm hΩ'_eq wp
  have hdim_lt :
      (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0) < p := by
    have hfin : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) = d := by
      rw [← (TauCeti.PDE.euclideanSplitEquiv hd).toLinearEquiv.finrank_eq,
        finrank_euclideanSpace_fin]
    rw [hfin]
    exact lt_add_one (d : ℝ≥0)
  obtain ⟨f', hf'cont, hf'ae⟩ :=
    TauCeti.W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomainWith hdim_lt hLD hbdd wp'
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f' (e x)
  have hcl_maps :
      MapsTo e (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) (closure (Ω' : Set _)) := by
    intro x hx
    change e x ∈ closure (e.toHomeomorph '' (Ω : Set _))
    rw [← e.toHomeomorph.image_closure]
    exact ⟨x, hx, rfl⟩
  have hfcont : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hf'cont.comp e.continuous.continuousOn hcl_maps
  have hpre : e ⁻¹' (Ω' : Set _) = (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hΩ'_eq]
    ext x
    simp only [Set.mem_preimage, e.symm_apply_apply]
  have hmp_e : MeasurePreserving e
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set _)) := by
    have h1 := e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    rwa [hpre] at h1
  have hval_p : TauCeti.W1p.value wp
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
    have h1 := hmp_e.quasiMeasurePreserving.ae
      (TauCeti.W1p.value_compAffineIsometryEquivL_ae e.symm hΩ'_eq wp)
    have h2 := hmp_e.quasiMeasurePreserving.ae hf'ae
    filter_upwards [h1, h2] with x hx1 hx2
    have hsymm : e.symm (e x) = x := e.symm_apply_apply x
    change TauCeti.W1p.value wp x = f' (e x)
    rw [← hx2]
    simpa only [hsymm] using hx1.symm
  have hval2 : TauCeti.W1p.value (TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) w)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f :=
    Filter.EventuallyEq.trans
      (TauCeti.W1p.value_apply_ae (TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) w))
      (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm (TauCeti.W1p.value_apply_ae wp)) hval_p)
  have htr := TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hfcont hval2
  exact ⟨f, hfcont, hval2, htr⟩

/-- Every `w ∈ W^{1,∞}(Ω)` has an essentially bounded boundary trace on `∂Ω`. -/
theorem exists_ae_abs_frontierTrace_le_of_w1Infty (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : TauCeti.W1p volume Ω ⊤) :
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        volume_lt_top_of_isBoundedLipschitzDomain hΩ⟩
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |TauCeti.PDE.frontierTraceEuclidL hd hΩ
          (TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) w) y| ≤ M := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      volume_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  obtain ⟨f, hfcont, _, htr⟩ := exists_continuousOn_closure_of_w1Infty hd hΩ w
  have hcpt : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isBounded_of_isBoundedLipschitzDomain hΩ).isCompact_closure
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hfcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  have hfr : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [htr, hfr] with y hy hmem
  rw [hy]
  have hcl : y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := frontier_subset_closure hmem
  exact ((Real.norm_eq_abs _).symm.trans_le (hC y hcl)).trans (le_max_left _ _)

/-- The boundary normal flux `b · n` of `b ∈ W^{1,∞}(Ω)^d` is essentially bounded on `∂Ω`. -/
theorem exists_ae_abs_inner_convectionTrace_outwardNormal_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ| ≤ M := by
  have hcomp : ∀ i : Fin d, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |convectionTrace hd hΩ b y i| ≤ M := fun i ↦ by
    obtain ⟨M, hM, htr⟩ := exists_ae_abs_frontierTrace_le_of_w1Infty hd hΩ (b i)
    exact ⟨M, hM, htr.mono fun y hy ↦ by rw [convectionTrace_apply_coord]; exact hy⟩
  choose M hM htr using hcomp
  refine ⟨∑ i : Fin d, M i, Finset.sum_nonneg fun i _ ↦ hM i, ?_⟩
  filter_upwards [ae_all_iff.mpr htr] with y hy
  rw [PiLp.inner_apply]
  calc
    |∑ i : Fin d, ⟪convectionTrace hd hΩ b y i, outwardNormal Ω y i⟫_ℝ|
      ≤ ∑ i : Fin d, |⟪convectionTrace hd hΩ b y i, outwardNormal Ω y i⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, M i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, abs_mul]
        calc
          |outwardNormal Ω y i| * |convectionTrace hd hΩ b y i|
            ≤ 1 * M i :=
              mul_le_mul (abs_outwardNormal_apply_le_one Ω y i) (hy i) (abs_nonneg _) zero_le_one
          _ = M i := one_mul _

end BoundaryBounds

/-! ### 2. Gauss--Green Integration by Parts for the Convection Form -/

section ConvectionIBP

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma gradient_apply_eq_fderiv_single {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∇ g x) i = fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
  have h1 : (∇ g x) i = ⟪∇ g x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
  rw [h1, inner_gradient_left]

private lemma setIntegral_gradient_coord_eq_surfaceIntegral
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (i : Fin d) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (∇ g x) i =
      ∫ y, g y * outwardNormal Ω y i
        ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ g x • e_i
  have hφ : ContDiff ℝ 1 φ := hg.smul contDiff_const
  have hφc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hgc.isCompact fun x hx ↦
      subset_tsupport g (by
        intro h0
        apply hx
        simp [φ, h0])
  have hgg := hΩ.hasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal
    hφ hφc (Set.subset_univ _)
  have hlhs :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (∇ g x) i := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    have hdiff : DifferentiableAt ℝ g x := (hg.differentiable (by simp)).differentiableAt
    rw [TauCeti.trace_fderiv_smul_const hdiff e_i]
    exact (gradient_apply_eq_fderiv_single x i).symm
  have hrhs :
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens _) (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens _) (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ
          ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        ∫ y, g y * outwardNormal Ω y i
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [finrank_euclideanSpace_fin, TauCeti.PDE.euclideanSurfaceMeasure_def]
    have hsub : TauCeti.reducedBoundary volume (⊤ : Opens _) (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
        frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      TauCeti.reducedBoundary_subset_frontier
    have hind :
        ∫ y in frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
            g y * outwardNormal Ω y i ∂μHE[d - 1] =
          ∫ y in frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.reducedBoundary volume (⊤ : Opens _)
              (Ω : Set (EuclideanSpace ℝ (Fin d)))).indicator
                (fun y ↦ g y * TauCeti.outerNormal volume (⊤ : Opens _)
                  (Ω : Set (EuclideanSpace ℝ (Fin d))) y i) y ∂μHE[d - 1] := by
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
      rw [outwardNormal_def, TauCeti.outerNormalBorel_def]
      by_cases hy : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens _)
          (Ω : Set (EuclideanSpace ℝ (Fin d)))
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, PiLp.zero_apply, mul_zero]
    rw [hind, setIntegral_indicator TauCeti.measurableSet_reducedBoundary_measurability,
      Set.inter_eq_right.mpr hsub]
    refine setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability fun y _ ↦ ?_
    simp [φ, e_i, inner_smul_left, EuclideanSpace.inner_single_left]
  rw [← hlhs, ← hrhs]
  exact hgg

private lemma convection_ibp_smooth_pair
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (i : Fin d) :
    2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ψ x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * (χ x) ^ 2) +
        ∫ y, ψ y * (χ y) ^ 2 * outwardNormal Ω y i
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ψ x * (χ x) ^ 2
  have hψ1 : ContDiff ℝ 1 (ψ : EuclideanSpace ℝ (Fin d) → ℝ) := ψ.contDiff.of_le (by simp)
  have hχ1 : ContDiff ℝ 1 (χ : EuclideanSpace ℝ (Fin d) → ℝ) := χ.contDiff.of_le (by simp)
  have hg1 : ContDiff ℝ 1 g := hψ1.mul (hχ1.pow 2)
  have hgc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact fun x hx ↦
      subset_tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (by
        intro h0
        apply hx
        simp [g, h0])
  have hgg := setIntegral_gradient_coord_eq_surfaceIntegral hΩ hg1 hgc i
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin d),
      (∇ g x) i = (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * (χ x) ^ 2 +
        2 * (ψ x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x) := fun x ↦ by
    have hdψ : HasFDerivAt (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
        (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) x :=
      (hψ1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hdχ : HasFDerivAt (χ : EuclideanSpace ℝ (Fin d) → ℝ)
        (fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x) x :=
      (hχ1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hdχ2 : HasFDerivAt (fun y ↦ (χ y) ^ 2)
        ((2 * χ x) • fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x) x := by
      have hmul := hdχ.mul hdχ
      convert hmul using 1
      · funext y; rw [Pi.mul_apply, sq]
      · ext v; simp; ring
    have hdg : HasFDerivAt g
        (ψ x • ((2 * χ x) • fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x) +
          (χ x) ^ 2 • fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) x :=
      hdψ.mul hdχ2
    have hfg : fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) =
        ψ x * (2 * χ x * fderiv ℝ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ))) +
        (χ x) ^ 2 * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ)) := by
      rw [hdg.fderiv]
      simp [smul_eq_mul]
    rw [gradient_apply_eq_fderiv_single, hfg,
      ← gradient_apply_eq_fderiv_single (g := (ψ : EuclideanSpace ℝ (Fin d) → ℝ)) x i,
      ← gradient_apply_eq_fderiv_single (g := (χ : EuclideanSpace ℝ (Fin d) → ℝ)) x i]
    ring
  have hvol_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    volume_lt_top_of_isBoundedLipschitzDomain hΩ
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hvol_fin⟩
  have hcont_gψ : Continuous (fun x ↦ (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * (χ x) ^ 2) := by
    have hgrad_cont : Continuous (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hψ1.continuous_fderiv one_ne_zero)
    exact ((EuclideanSpace.proj i).continuous.comp hgrad_cont).mul (χ.continuous.pow 2)
  have hcont_gχ : Continuous (fun x ↦ ψ x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x) := by
    have hgrad_cont : Continuous (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hχ1.continuous_fderiv one_ne_zero)
    exact (ψ.continuous.mul ((EuclideanSpace.proj i).continuous.comp hgrad_cont)).mul χ.continuous
  have hcpt : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isBounded_of_isBoundedLipschitzDomain hΩ).isCompact_closure
  have hint1 : Integrable (fun x ↦ (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * (χ x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hcont_gψ.continuousOn
    refine Integrable.mono' (integrable_const (max M 0)) hcont_gψ.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (hM x (subset_closure hx)).trans (le_max_left _ _)
  have hint2 : Integrable (fun x ↦ ψ x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hcont_gχ.continuousOn
    refine Integrable.mono' (integrable_const (max M 0)) hcont_gχ.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (hM x (subset_closure hx)).trans (le_max_left _ _)
  have hsplit : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (∇ g x) i =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * (χ x) ^ 2) +
        2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ψ x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x := by
    rw [← integral_const_mul, ← integral_add hint1 (hint2.const_mul 2)]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ hgrad x
  linarith [hgg, hsplit]

private lemma convection_ibp_w12_smooth (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : RealH1 Ω) (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (i : Fin d) :
    2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value w x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.gradient w x i * (χ x) ^ 2) +
        ∫ y, TauCeti.PDE.frontierTraceEuclidL hd hΩ w y * (χ y) ^ 2 * outwardNormal Ω y i
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let μΓ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μΩ :=
    ⟨by
      dsimp only [μΩ]
      simpa only [Measure.restrict_apply_univ] using volume_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  have : IsFiniteMeasure μΓ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  have hcpt : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isBounded_of_isBoundedLipschitzDomain hΩ).isCompact_closure
  have hχ1 : ContDiff ℝ 1 (χ : EuclideanSpace ℝ (Fin d) → ℝ) := χ.contDiff.of_le (by simp)
  have hgrad_cont : Continuous (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hχ1.continuous_fderiv one_ne_zero)
  have hf1_cont : Continuous (fun x ↦ (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x) :=
    ((EuclideanSpace.proj i).continuous.comp hgrad_cont).mul χ.continuous
  obtain ⟨M1, hM1⟩ := hcpt.exists_bound_of_continuousOn hf1_cont.continuousOn
  have hf1_mem : MemLp (fun x ↦ (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x) 2 μΩ :=
    MemLp.of_bound hf1_cont.aestronglyMeasurable (max M1 0) (by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact (hM1 x (subset_closure hx)).trans (le_max_left _ _))
  let g1 : Lp ℝ 2 μΩ := hf1_mem.toLp _
  have hf2_cont : Continuous (fun x ↦ (χ x) ^ 2 • EuclideanSpace.single i (1 : ℝ)) :=
    (χ.continuous.pow 2).smul continuous_const
  obtain ⟨M2, hM2⟩ := hcpt.exists_bound_of_continuousOn hf2_cont.continuousOn
  have hf2_mem : MemLp (fun x ↦ (χ x) ^ 2 • EuclideanSpace.single i (1 : ℝ)) 2 μΩ :=
    MemLp.of_bound hf2_cont.aestronglyMeasurable (max M2 0) (by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact (hM2 x (subset_closure hx)).trans (le_max_left _ _))
  let g2 : Lp (EuclideanSpace ℝ (Fin d)) 2 μΩ := hf2_mem.toLp _
  obtain ⟨M3, hM3⟩ := hcpt.exists_bound_of_continuousOn (χ.continuous.pow 2).continuousOn
  have hf3_meas : AEStronglyMeasurable (fun y ↦ (χ y) ^ 2 * outwardNormal Ω y i) μΓ := by
    rw [outwardNormal_def]
    exact ((χ.continuous.pow 2).measurable.mul
      ((EuclideanSpace.proj i).continuous.measurable.comp
        TauCeti.measurable_outerNormalBorel)).aestronglyMeasurable
  have hf3_mem : MemLp (fun y ↦ (χ y) ^ 2 * outwardNormal Ω y i) 2 μΓ := by
    refine MemLp.of_bound hf3_meas (max M3 0) ?_
    have hfr : ∀ᵐ y ∂μΓ, y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      dsimp only [μΓ]
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [hfr] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    have hχb : |(χ y) ^ 2| ≤ max M3 0 :=
      ((Real.norm_eq_abs _).symm.trans_le (hM3 y (frontier_subset_closure hy))).trans
        (le_max_left _ _)
    calc
      |(χ y) ^ 2| * |outwardNormal Ω y i|
        ≤ max M3 0 * 1 := mul_le_mul hχb (abs_outwardNormal_apply_le_one Ω y i)
          (abs_nonneg _) (le_max_right _ _)
      _ = max M3 0 := mul_one _
  let g3 : Lp ℝ 2 μΓ := hf3_mem.toLp _
  let F1 : RealH1 Ω →L[ℝ] ℝ := (2 : ℝ) • ((innerSL ℝ g1).comp TauCeti.W1p.valueL)
  let F2 : RealH1 Ω →L[ℝ] ℝ :=
    -((innerSL ℝ g2).comp TauCeti.W1p.gradientL) +
      (innerSL ℝ g3).comp (TauCeti.PDE.frontierTraceEuclidL hd hΩ)
  have hF1_eval : ∀ v : RealH1 Ω, F1 v =
      2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value v x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x := fun v ↦ by
    simp only [F1, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf1_mem.coeFn_toLp] with x hx
    rw [TauCeti.W1p.valueL_apply, hx, RCLike.inner_apply, conj_trivial]; ring
  have hF2_eval : ∀ v : RealH1 Ω, F2 v =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.gradient v x i * (χ x) ^ 2) +
        ∫ y, TauCeti.PDE.frontierTraceEuclidL hd hΩ v y * (χ y) ^ 2 * outwardNormal Ω y i ∂μΓ :=
    fun v ↦ by
    simp only [F2, FunLike.coe_add, FunLike.coe_neg, Pi.add_apply, Pi.neg_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
    congr 1
    · congr 1
      refine integral_congr_ae ?_
      filter_upwards [hf2_mem.coeFn_toLp] with x hx
      rw [TauCeti.W1p.gradientL_apply, hx, inner_smul_left, EuclideanSpace.inner_single_left]
      simp [mul_comm]
    · refine integral_congr_ae ?_
      filter_upwards [hf3_mem.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial]; ring
  have hdense := TauCeti.PDE.denseRange_restrictL_ofTestFunctionₗ_euclid hd hΩ
  have heq_fun : (F1 : RealH1 Ω → ℝ) = F2 := by
    refine hdense.equalizer F1.continuous F2.continuous ?_
    funext ψ
    dsimp only [Function.comp_apply]
    set vψ : RealH1 Ω :=
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
    rw [hF1_eval vψ, hF2_eval vψ]
    have hv_ae : TauCeti.W1p.value vψ =ᵐ[μΩ] (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) ψ
    have hg_ae : TauCeti.W1p.gradient vψ =ᵐ[μΩ] ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans
        (ae_restrict_of_ae (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae ψ))
    have htr_ae : TauCeti.PDE.frontierTraceEuclidL hd hΩ vψ =ᵐ[μΓ]
        (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ ψ.continuous.continuousOn hv_ae
    have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value vψ x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ψ x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x :=
      integral_congr_ae (hv_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.gradient vψ x i * (χ x) ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * (χ x) ^ 2 :=
      integral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have h3 : ∫ y, TauCeti.PDE.frontierTraceEuclidL hd hΩ vψ y * (χ y) ^ 2 *
          outwardNormal Ω y i ∂μΓ =
        ∫ y, ψ y * (χ y) ^ 2 * outwardNormal Ω y i ∂μΓ :=
      integral_congr_ae (htr_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [h1, h2, h3]
    exact convection_ibp_smooth_pair hΩ ψ χ i
  have h := congrFun heq_fun w
  rwa [hF1_eval w, hF2_eval w] at h

/-- Essential boundedness of `convectionDiv b` on `Ω` for `b ∈ W^{1,∞}(Ω)^d`. -/
theorem exists_ae_abs_convectionDiv_le (b : W1InftyVec Ω) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |convectionDiv b x| ≤ M := by
  refine ⟨∑ i : Fin d, ‖TauCeti.W1p.gradient (b i)‖,
    Finset.sum_nonneg fun i _ ↦ norm_nonneg _, ?_⟩
  have hall : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d, ‖TauCeti.W1p.gradient (b i) x‖ ≤ ‖TauCeti.W1p.gradient (b i)‖ :=
    ae_all_iff.mpr fun i ↦ ae_norm_le_norm_top (TauCeti.W1p.gradient (b i))
  filter_upwards [hall] with x hx
  rw [convectionDiv_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hcoord : |TauCeti.W1p.gradient (b i) x i| ≤ ‖TauCeti.W1p.gradient (b i) x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient (b i) x) i
  exact hcoord.trans (hx i)

private lemma aestronglyMeasurable_convectionDiv (b : W1InftyVec Ω) :
    AEStronglyMeasurable (convectionDiv b)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hfun : convectionDiv b =
      ∑ i : Fin d, fun x ↦ (EuclideanSpace.proj i) (TauCeti.W1p.gradient (b i) x) := by
    funext x
    rw [Finset.sum_apply, convectionDiv_apply]
    rfl
  rw [hfun]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (b i)))

private lemma integrable_convectionDiv_sq (b : W1InftyVec Ω) (u : RealH1 Ω) :
    Integrable (fun x ↦ convectionDiv b x * (TauCeti.W1p.value u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨M, _, hdiv⟩ := exists_ae_abs_convectionDiv_le b
  have hsq : Integrable (fun x ↦ (TauCeti.W1p.value u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (TauCeti.W1p.value u)).integrable_sq
  refine (hsq.norm.const_mul M).mono'
    ((aestronglyMeasurable_convectionDiv b).mul hsq.aestronglyMeasurable) ?_
  filter_upwards [hdiv] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

private lemma aestronglyMeasurable_convectionTrace (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (b : W1InftyVec Ω) :
    AEStronglyMeasurable (convectionTrace hd hΩ b)
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      volume_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  have hsum_eq : convectionTrace hd hΩ b = ∑ i : Fin d, fun y ↦
      TauCeti.PDE.frontierTraceEuclidL hd hΩ
        (TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) (b i)) y •
        EuclideanSpace.single i (1 : ℝ) := by
    funext y
    rw [Finset.sum_apply]
    ext j
    rw [convectionTrace_apply_coord]
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [hsum_eq]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    (Lp.aestronglyMeasurable _).smul_const _

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hboth : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a t hat ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert hat
      obtain ⟨ht_int, ht_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have ha : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
      rw [hsum]
      exact ⟨ha.add ht_int, by rw [integral_add ha ht_int, ht_eq, Finset.sum_insert hat]⟩
  exact hboth.2

private lemma convectionRealForm_self_eq_testFunction (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    let vχ : RealH1 Ω :=
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 χ)
    convectionRealForm b vχ vχ =
      -(1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          convectionDiv b x * (TauCeti.W1p.value vχ x) ^ 2) +
        (1 / 2 : ℝ) * (∫ y,
          ⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ *
            (TauCeti.PDE.frontierTraceEuclidL hd hΩ vχ y) ^ 2
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  intro vχ
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let μΓ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μΩ :=
    ⟨by
      dsimp only [μΩ]
      simpa only [Measure.restrict_apply_univ] using volume_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  have : IsFiniteMeasure μΓ := isFiniteMeasure_euclideanSurfaceMeasure hΩ
  have hcpt : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isBounded_of_isBoundedLipschitzDomain hΩ).isCompact_closure
  rw [convectionRealForm_apply]
  have hv_ae : TauCeti.W1p.value vχ =ᵐ[μΩ] (χ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) χ
  have hg_ae : TauCeti.W1p.gradient vχ =ᵐ[μΩ] ∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans
      (ae_restrict_of_ae (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae χ))
  have htr_ae : TauCeti.PDE.frontierTraceEuclidL hd hΩ vχ =ᵐ[μΓ]
      (χ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ χ.continuous.continuousOn hv_ae
  have hcoord : ∀ i : Fin d,
      2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value (b i) x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x =
        -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.gradient (b i) x i * (χ x) ^ 2) +
          ∫ y, convectionTrace hd hΩ b y i * (χ y) ^ 2 * outwardNormal Ω y i ∂μΓ := fun i ↦ by
    let bi2 : RealH1 Ω := TauCeti.W1p.ofExponentLE (le_top : (2 : ℝ≥0∞) ≤ ⊤) (b i)
    have hstep := convection_ibp_w12_smooth hd hΩ bi2 χ i
    have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value bi2 x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value (b i) x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x :=
      integral_congr_ae (Filter.Eventually.mono
        (Filter.EventuallyEq.trans (TauCeti.W1p.value_apply_ae bi2)
          (Filter.EventuallyEq.symm (TauCeti.W1p.value_apply_ae (b i))))
        fun x hx ↦ by dsimp only [bi2]; rw [hx])
    have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.gradient bi2 x i * (χ x) ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.gradient (b i) x i * (χ x) ^ 2 :=
      integral_congr_ae (Filter.Eventually.mono
        (Filter.EventuallyEq.trans (TauCeti.W1p.gradient_apply_ae bi2)
          (Filter.EventuallyEq.symm (TauCeti.W1p.gradient_apply_ae (b i))))
        fun x hx ↦ by dsimp only [bi2]; rw [hx])
    rw [h1, h2] at hstep
    simpa only [convectionTrace_apply_coord, bi2, μΓ] using hstep
  have hχ1 : ContDiff ℝ 1 (χ : EuclideanSpace ℝ (Fin d) → ℝ) := χ.contDiff.of_le (by simp)
  have hgrad_cont : Continuous (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hχ1.continuous_fderiv one_ne_zero)
  have hint_lhs : ∀ i : Fin d,
      Integrable (fun x ↦ TauCeti.W1p.value (b i) x *
        (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x) μΩ := fun i ↦ by
    have hc : Continuous (fun x ↦ (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x) :=
      ((EuclideanSpace.proj i).continuous.comp hgrad_cont).mul χ.continuous
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hc.continuousOn
    refine (integrable_const (‖TauCeti.W1p.value (b i)‖ * max M 0)).mono'
      (((Lp.aestronglyMeasurable (TauCeti.W1p.value (b i))).mul
        ((EuclideanSpace.proj i).continuous.comp hgrad_cont).aestronglyMeasurable).mul
        χ.continuous.aestronglyMeasurable) ?_
    filter_upwards [ae_abs_le_norm_top (TauCeti.W1p.value (b i)),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hbx hxΩ
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    have hcb : |(∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x| ≤ max M 0 :=
      ((Real.norm_eq_abs _).symm.trans_le (hM x (subset_closure hxΩ))).trans (le_max_left _ _)
    exact mul_le_mul hbx hcb (abs_nonneg _) (norm_nonneg _)
  have hint_div : ∀ i : Fin d,
      Integrable (fun x ↦ TauCeti.W1p.gradient (b i) x i * (χ x) ^ 2) μΩ := fun i ↦ by
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn (χ.continuous.pow 2).continuousOn
    refine (integrable_const (‖TauCeti.W1p.gradient (b i)‖ * max M 0)).mono'
      (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (b i)))).mul
        (χ.continuous.pow 2).aestronglyMeasurable) ?_
    filter_upwards [ae_norm_le_norm_top (TauCeti.W1p.gradient (b i)),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hgx hxΩ
    rw [Real.norm_eq_abs, abs_mul]
    have hcoord_b : |TauCeti.W1p.gradient (b i) x i| ≤ ‖TauCeti.W1p.gradient (b i)‖ :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ i)).trans hgx
    have hχb : |(χ x) ^ 2| ≤ max M 0 :=
      ((Real.norm_eq_abs _).symm.trans_le (hM x (subset_closure hxΩ))).trans (le_max_left _ _)
    exact mul_le_mul hcoord_b hχb (abs_nonneg _) (norm_nonneg _)
  have hint_bdy : ∀ i : Fin d,
      Integrable (fun y ↦ convectionTrace hd hΩ b y i * (χ y) ^ 2 * outwardNormal Ω y i) μΓ :=
    fun i ↦ by
    obtain ⟨M, hM, htrb⟩ := exists_ae_abs_frontierTrace_le_of_w1Infty hd hΩ (b i)
    obtain ⟨Mχ, hMχ⟩ := hcpt.exists_bound_of_continuousOn (χ.continuous.pow 2).continuousOn
    have hmeas : AEStronglyMeasurable
        (fun y ↦ convectionTrace hd hΩ b y i * (χ y) ^ 2 * outwardNormal Ω y i) μΓ := by
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using
          volume_lt_top_of_isBoundedLipschitzDomain hΩ⟩
      simp_rw [convectionTrace_apply_coord, outwardNormal_def]
      exact (((Lp.aestronglyMeasurable _).mul (χ.continuous.pow 2).aestronglyMeasurable).mul
        ((EuclideanSpace.proj i).continuous.measurable.comp
          TauCeti.measurable_outerNormalBorel).aestronglyMeasurable)
    refine (integrable_const (M * max Mχ 0)).mono' hmeas ?_
    have hfr : ∀ᵐ y ∂μΓ, y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      dsimp only [μΓ]
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact ae_restrict_mem isClosed_frontier.measurableSet
    filter_upwards [htrb, hfr] with y hy hmem
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hbi : |convectionTrace hd hΩ b y i| ≤ M := by rw [convectionTrace_apply_coord]; exact hy
    have hχb : |(χ y) ^ 2| ≤ max Mχ 0 :=
      ((Real.norm_eq_abs _).symm.trans_le (hMχ y (frontier_subset_closure hmem))).trans
        (le_max_left _ _)
    calc
      |convectionTrace hd hΩ b y i| * |(χ y) ^ 2| * |outwardNormal Ω y i|
        ≤ M * max Mχ 0 * 1 :=
          mul_le_mul (mul_le_mul hbi hχb (abs_nonneg _) hM)
            (abs_outwardNormal_apply_le_one Ω y i) (abs_nonneg _) (mul_nonneg hM (le_max_right _ _))
      _ = M * max Mχ 0 := mul_one _
  have hsum :
      2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (∑ i : Fin d, TauCeti.W1p.value (b i) x *
            (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i)) * χ x =
        -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            convectionDiv b x * (χ x) ^ 2) +
          ∫ y, ⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ * (χ y) ^ 2 ∂μΓ := by
    have hL :
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (∑ i : Fin d, TauCeti.W1p.value (b i) x *
              (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i)) * χ x =
          ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.value (b i) x * (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * χ x := by
      rw [← integral_finset_sum_real Finset.univ (fun i _ ↦ hint_lhs i)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [Finset.sum_mul])
    have hD :
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), convectionDiv b x * (χ x) ^ 2 =
          ∑ i : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.gradient (b i) x i * (χ x) ^ 2 := by
      rw [← integral_finset_sum_real Finset.univ (fun i _ ↦ hint_div i)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [convectionDiv_apply, Finset.sum_mul])
    have hB :
        ∫ y, ⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ * (χ y) ^ 2 ∂μΓ =
          ∑ i : Fin d, ∫ y, convectionTrace hd hΩ b y i * (χ y) ^ 2 *
            outwardNormal Ω y i ∂μΓ := by
      rw [← integral_finset_sum_real Finset.univ (fun i _ ↦ hint_bdy i)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]; ring
    rw [hL, hD, hB, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i
  have hL_eq :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (∑ i : Fin d, TauCeti.W1p.value (b i) x * TauCeti.W1p.gradient vχ x i) *
            TauCeti.W1p.value vχ x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (∑ i : Fin d, TauCeti.W1p.value (b i) x *
            (∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x i)) * χ x :=
    integral_congr_ae (hv_ae.and hg_ae |>.mono fun x ⟨hxv, hxg⟩ ↦ by dsimp only; rw [hxv, hxg])
  have hD_eq :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          convectionDiv b x * (TauCeti.W1p.value vχ x) ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), convectionDiv b x * (χ x) ^ 2 :=
    integral_congr_ae (hv_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hB_eq :
      ∫ y, ⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ *
          (TauCeti.PDE.frontierTraceEuclidL hd hΩ vχ y) ^ 2 ∂μΓ =
        ∫ y, ⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ * (χ y) ^ 2 ∂μΓ :=
    integral_congr_ae (htr_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hL_eq, hD_eq, hB_eq]
  linarith [hsum]

private lemma continuous_integral_mul_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hw_meas : AEStronglyMeasurable w μ)
    (hw_bdd : ∀ᵐ x ∂μ, |w x| ≤ M) :
    Continuous (fun g : Lp ℝ 2 μ ↦ ∫ x, w x * (g x) ^ 2 ∂μ) := by
  have hint : ∀ g : Lp ℝ 2 μ, Integrable (fun x ↦ w x * (g x) ^ 2) μ := fun g ↦ by
    have hsq := (Lp.memLp g).integrable_sq
    refine (hsq.norm.const_mul M).mono' (hw_meas.mul hsq.aestronglyMeasurable) ?_
    filter_upwards [hw_bdd] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hdiff : ∀ g₁ g₂ : Lp ℝ 2 μ,
      |(∫ x, w x * (g₁ x) ^ 2 ∂μ) - ∫ x, w x * (g₂ x) ^ 2 ∂μ| ≤
        M * ‖g₁ - g₂‖ * (‖g₁‖ + ‖g₂‖) := fun g₁ g₂ ↦ by
    rw [← integral_sub (hint g₁) (hint g₂)]
    have heq : (fun x ↦ w x * (g₁ x) ^ 2 - w x * (g₂ x) ^ 2) =ᵐ[μ]
        fun x ↦ w x * ((g₁ - g₂) x * (g₁ + g₂) x) := by
      filter_upwards [Lp.coeFn_sub g₁ g₂, Lp.coeFn_add g₁ g₂] with x hs ha
      rw [hs, ha, Pi.sub_apply, Pi.add_apply]; ring
    rw [integral_congr_ae heq]
    have hprod := (Lp.memLp (g₁ - g₂)).norm.integrable_mul (Lp.memLp (g₁ + g₂)).norm
    have h1a : |∫ x, w x * ((g₁ - g₂) x * (g₁ + g₂) x) ∂μ| ≤
        ∫ x, ‖w x * ((g₁ - g₂) x * (g₁ + g₂) x)‖ ∂μ := by
      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    have h1 : |∫ x, w x * ((g₁ - g₂) x * (g₁ + g₂) x) ∂μ| ≤
        ∫ x, M * (‖(g₁ - g₂) x‖ * ‖(g₁ + g₂) x‖) ∂μ :=
      h1a.trans (integral_mono_ae (((hint g₁).sub (hint g₂)).congr heq).norm (hprod.const_mul M)
        (hw_bdd.mono fun x hx ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hx (mul_nonneg (abs_nonneg _) (abs_nonneg _))))
    rw [integral_const_mul] at h1
    have h2 := integral_norm_mul_norm_le_mul_norm (g₁ - g₂) (g₁ + g₂)
    have h3 : ‖g₁ - g₂‖ * ‖g₁ + g₂‖ ≤ ‖g₁ - g₂‖ * (‖g₁‖ + ‖g₂‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le g₁ g₂) (norm_nonneg _)
    nlinarith [h1, h2, h3]
  rw [Metric.continuous_iff]
  intro g₀ ε hε
  let B : ℝ := M * (2 * ‖g₀‖ + 1) + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  have hδ_pos : 0 < min 1 (ε / B) := lt_min zero_lt_one (div_pos hε hB)
  refine ⟨min 1 (ε / B), hδ_pos, fun g hg ↦ ?_⟩
  rw [Real.dist_eq]
  have hg1 : ‖g - g₀‖ < min 1 (ε / B) := by simpa only [dist_eq_norm] using hg
  have htri : ‖g‖ ≤ ‖g - g₀‖ + ‖g₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (g - g₀) g₀
  have hsum_le : ‖g‖ + ‖g₀‖ ≤ 2 * ‖g₀‖ + 1 := by
    linarith [hg1.trans_le (min_le_left 1 (ε / B))]
  have hstep1 : |(∫ x, w x * (g x) ^ 2 ∂μ) - ∫ x, w x * (g₀ x) ^ 2 ∂μ| ≤
      M * (2 * ‖g₀‖ + 1) * min 1 (ε / B) := by
    have hA : M * ‖g - g₀‖ * (‖g‖ + ‖g₀‖) ≤ M * ‖g - g₀‖ * (2 * ‖g₀‖ + 1) :=
      mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hM (norm_nonneg _))
    have hB' : M * (2 * ‖g₀‖ + 1) * ‖g - g₀‖ ≤ M * (2 * ‖g₀‖ + 1) * min 1 (ε / B) :=
      mul_le_mul_of_nonneg_left hg1.le (by positivity)
    have hcomm : M * (2 * ‖g₀‖ + 1) * ‖g - g₀‖ = M * ‖g - g₀‖ * (2 * ‖g₀‖ + 1) := by ring
    linarith [hdiff g g₀]
  have hstep2 : M * (2 * ‖g₀‖ + 1) * min 1 (ε / B) < B * min 1 (ε / B) :=
    mul_lt_mul_of_pos_right (lt_add_one (M * (2 * ‖g₀‖ + 1))) hδ_pos
  have hstep3 : B * min 1 (ε / B) ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right 1 (ε / B)) hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
  linarith

/-- **Gauss--Green integration by parts for the convection form (`main.tex:457-463`)**:
for any `b ∈ W^{1,∞}(Ω)^d` and any `u ∈ H¹(Ω; ℝ)`,
`(b · ∇u, u)_{0,Ω} = -(1/2) ∫_Ω (∇ · b) u² + (1/2) ∫_Γ (b · n) u²`. -/
theorem convectionRealForm_self_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (u : RealH1 Ω) :
    convectionRealForm b u u =
      -(1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          convectionDiv b x * (TauCeti.W1p.value u x) ^ 2) +
        (1 / 2 : ℝ) * (∫ y,
          ⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ *
            (TauCeti.PDE.frontierTraceEuclidL hd hΩ u y) ^ 2
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨Md, hMd, hdiv_b⟩ := exists_ae_abs_convectionDiv_le b
  obtain ⟨Mb, hMb, hbn_b⟩ := exists_ae_abs_inner_convectionTrace_outwardNormal_le hd hΩ b
  have hbn_meas : AEStronglyMeasurable
      (fun y ↦ ⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ)
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [outwardNormal_def]
    exact continuous_inner.comp_aestronglyMeasurable
      ((aestronglyMeasurable_convectionTrace hd hΩ b).prodMk
        TauCeti.measurable_outerNormalBorel.aestronglyMeasurable)
  have hF1_cont : Continuous (fun v : RealH1 Ω ↦ convectionRealForm b v v) :=
    (convectionRealForm b).continuous₂.comp (continuous_id.prodMk continuous_id)
  have hdiv_cont : Continuous (fun v : RealH1 Ω ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        convectionDiv b x * (TauCeti.W1p.value v x) ^ 2) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      (continuous_integral_mul_sq hMd (aestronglyMeasurable_convectionDiv b) hdiv_b).comp
        (TauCeti.W1p.valueL : RealH1 Ω →L[ℝ] L2Domain Ω).continuous
  have hbn_cont : Continuous (fun v : RealH1 Ω ↦
      ∫ y, ⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ *
          (TauCeti.PDE.frontierTraceEuclidL hd hΩ v y) ^ 2
        ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (continuous_integral_mul_sq hMb hbn_meas hbn_b).comp
      (TauCeti.PDE.frontierTraceEuclidL hd hΩ).continuous
  have hF2_cont : Continuous (fun v : RealH1 Ω ↦
      -(1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          convectionDiv b x * (TauCeti.W1p.value v x) ^ 2) +
        (1 / 2 : ℝ) * (∫ y,
          ⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ *
            (TauCeti.PDE.frontierTraceEuclidL hd hΩ v y) ^ 2
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    (continuous_const.mul hdiv_cont).add (continuous_const.mul hbn_cont)
  have hdense := TauCeti.PDE.denseRange_restrictL_ofTestFunctionₗ_euclid hd hΩ
  have heq : (fun v : RealH1 Ω ↦ convectionRealForm b v v) =
      fun v : RealH1 Ω ↦
        -(1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            convectionDiv b x * (TauCeti.W1p.value v x) ^ 2) +
          (1 / 2 : ℝ) * (∫ y,
            ⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ *
              (TauCeti.PDE.frontierTraceEuclidL hd hΩ v y) ^ 2
            ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine hdense.equalizer hF1_cont hF2_cont ?_
    funext χ
    exact convectionRealForm_self_eq_testFunction hd hΩ b χ
  exact congrFun heq u

/-- Under Assumption 2.2 (`CoeffAssumption`), the combined convection--reaction quadratic form
satisfies `αMin * ‖u‖_{0,Ω}² ≤ (b · ∇u, u)_{0,Ω} + (c u, u)_{0,Ω}` (`main.tex:464-472`). -/
theorem convectionRealForm_self_add_reactionRealForm_ge (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c) (u : RealH1 Ω) :
    αMin * ‖TauCeti.W1p.value u‖ ^ 2 ≤ convectionRealForm b u u + reactionRealForm c u u := by
  obtain ⟨_, hbn, hcdiv⟩ := hCoeff
  rw [convectionRealForm_self_eq hd hΩ b u, reactionRealForm_apply]
  have hbdy_nonneg :
      0 ≤ ∫ y, ⟪convectionTrace hd hΩ b y, outwardNormal Ω y⟫_ℝ *
          (TauCeti.PDE.frontierTraceEuclidL hd hΩ u y) ^ 2
        ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hbn] with y hy
    exact mul_nonneg hy (sq_nonneg _)
  have hsq : Integrable (fun x ↦ (TauCeti.W1p.value u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (TauCeti.W1p.value u)).integrable_sq
  have hint_c : Integrable (fun x ↦ c x * (TauCeti.W1p.value u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine (hsq.norm.const_mul ‖c‖).mono'
      ((Lp.aestronglyMeasurable c).mul hsq.aestronglyMeasurable) ?_
    filter_upwards [ae_abs_le_norm_top c] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hint_div : Integrable (fun x ↦ convectionDiv b x * (TauCeti.W1p.value u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    integrable_convectionDiv_sq b u
  have hint_low : Integrable (fun x ↦ αMin * (TauCeti.W1p.value u x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hsq.const_mul αMin
  have hcomb :
      -(1 / 2 : ℝ) * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            convectionDiv b x * (TauCeti.W1p.value u x) ^ 2) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            c x * TauCeti.W1p.value u x * TauCeti.W1p.value u x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (c x - (1 / 2 : ℝ) * convectionDiv b x) * (TauCeti.W1p.value u x) ^ 2 := by
    have hre : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          c x * TauCeti.W1p.value u x * TauCeti.W1p.value u x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          c x * (TauCeti.W1p.value u x) ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [hre, ← integral_const_mul, ← integral_add (hint_div.const_mul _) hint_c]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  have hge :
      αMin * ‖TauCeti.W1p.value u‖ ^ 2 ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (c x - (1 / 2 : ℝ) * convectionDiv b x) * (TauCeti.W1p.value u x) ^ 2 := by
    have hnorm_sq : ‖TauCeti.W1p.value u‖ ^ 2 =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (TauCeti.W1p.value u x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq, ← integral_const_mul]
    have hint_rhs : Integrable
        (fun x ↦ (c x - (1 / 2 : ℝ) * convectionDiv b x) * (TauCeti.W1p.value u x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      have : (fun x ↦ (c x - (1 / 2 : ℝ) * convectionDiv b x) * (TauCeti.W1p.value u x) ^ 2) =
          fun x ↦ c x * (TauCeti.W1p.value u x) ^ 2 +
            (-(1 / 2 : ℝ)) * (convectionDiv b x * (TauCeti.W1p.value u x) ^ 2) := by
        funext x; ring
      rw [this]
      exact hint_c.add (hint_div.const_mul _)
    refine integral_mono_ae hint_low hint_rhs ?_
    filter_upwards [hcdiv] with x hx
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  linarith [hcomb, hge, hbdy_nonneg]

end ConvectionIBP

/-! ### 3. General Coercive PDE-Order Complex Lax--Milgram Solver -/

section ComplexLaxMilgram

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Any uniformly coercive PDE-order sesquilinear form `A : ComplexH1 Ω →L[ℂ] ComplexH1 Ω →L⋆[ℂ] ℂ`
has trivial kernel. -/
private lemma ker_eq_zero_of_coercive {A : ComplexH1 Ω →L[ℂ] ComplexH1 Ω →L⋆[ℂ] ℂ} {c : ℝ}
    (hc : 0 < c) (hA : ∀ v : ComplexH1 Ω, c * ‖v‖ ^ 2 ≤ (A v v).re)
    {u : ComplexH1 Ω} (hu : ∀ v : ComplexH1 Ω, A u v = 0) : u = 0 := by
  have h := hA u
  rw [hu u, Complex.zero_re] at h
  have hsq : ‖u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h hc
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- Continuous linear equivalence induced by a coercive PDE-order sesquilinear form on
`ComplexH1 Ω`. -/
def coerciveSesqEquiv {A : ComplexH1 Ω →L[ℂ] ComplexH1 Ω →L⋆[ℂ] ℂ} {c : ℝ}
    (hc : 0 < c) (hA : ∀ v : ComplexH1 Ω, c * ‖v‖ ^ 2 ≤ (A v v).re) :
    ComplexH1 Ω ≃L[ℂ] ComplexH1 Ω :=
  InnerProductSpace.continuousLinearEquivOfGardingConjLinear
    (J := (0 : ComplexH1 Ω →L[ℂ] ComplexH1 Ω)) (β := 0) isCompactOperator_zero hc
    (fun w ↦ by simpa only [zero_mul, add_zero, RCLike.re_to_complex] using hA w)
    (fun _ hu ↦ ker_eq_zero_of_coercive hc hA hu)

/-- Unique solution `u ∈ ComplexH1 Ω` of `∀ v, A u v = φ v` for a coercive PDE-order
sesquilinear form `A` and continuous conjugate-linear forcing `φ`. -/
def solveSesqOfCoercive {A : ComplexH1 Ω →L[ℂ] ComplexH1 Ω →L⋆[ℂ] ℂ} {c : ℝ}
    (hc : 0 < c) (hA : ∀ v : ComplexH1 Ω, c * ‖v‖ ^ 2 ≤ (A v v).re)
    (φ : ComplexH1 Ω →L⋆[ℂ] ℂ) : ComplexH1 Ω :=
  (coerciveSesqEquiv hc hA).symm (ContinuousLinearMap.conjDualRep φ)

/-- Defining variational identity for `solveSesqOfCoercive`. -/
theorem solveSesqOfCoercive_spec {A : ComplexH1 Ω →L[ℂ] ComplexH1 Ω →L⋆[ℂ] ℂ} {c : ℝ}
    (hc : 0 < c) (hA : ∀ v : ComplexH1 Ω, c * ‖v‖ ^ 2 ≤ (A v v).re)
    (φ : ComplexH1 Ω →L⋆[ℂ] ℂ) (v : ComplexH1 Ω) :
    A (solveSesqOfCoercive hc hA φ) v = φ v := by
  have h := InnerProductSpace.inner_continuousLinearEquivOfGardingConjLinear_apply
    (J := (0 : ComplexH1 Ω →L[ℂ] ComplexH1 Ω)) (β := 0) isCompactOperator_zero hc
    (fun w ↦ by simpa only [zero_mul, add_zero, RCLike.re_to_complex] using hA w)
    (fun _ hu ↦ ker_eq_zero_of_coercive hc hA hu)
    (solveSesqOfCoercive hc hA φ) v
  rw [← h]
  unfold solveSesqOfCoercive coerciveSesqEquiv
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.inner_conjDualRep]

/-- Uniqueness for `solveSesqOfCoercive`. -/
theorem solveSesqOfCoercive_unique {A : ComplexH1 Ω →L[ℂ] ComplexH1 Ω →L⋆[ℂ] ℂ} {c : ℝ}
    (hc : 0 < c) (hA : ∀ v : ComplexH1 Ω, c * ‖v‖ ^ 2 ≤ (A v v).re)
    {φ : ComplexH1 Ω →L⋆[ℂ] ℂ} {u : ComplexH1 Ω} (hu : ∀ v : ComplexH1 Ω, A u v = φ v) :
    u = solveSesqOfCoercive hc hA φ := by
  refine sub_eq_zero.mp (ker_eq_zero_of_coercive hc hA fun v ↦ ?_)
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, hu v, solveSesqOfCoercive_spec hc hA φ v, sub_self]

/-- Existence and uniqueness for any coercive PDE-order sesquilinear form on `ComplexH1 Ω`. -/
theorem existsUnique_solveSesqOfCoercive {A : ComplexH1 Ω →L[ℂ] ComplexH1 Ω →L⋆[ℂ] ℂ} {c : ℝ}
    (hc : 0 < c) (hA : ∀ v : ComplexH1 Ω, c * ‖v‖ ^ 2 ≤ (A v v).re)
    (φ : ComplexH1 Ω →L⋆[ℂ] ℂ) :
    ∃! u : ComplexH1 Ω, ∀ v : ComplexH1 Ω, A u v = φ v :=
  ⟨solveSesqOfCoercive hc hA φ, solveSesqOfCoercive_spec hc hA φ,
    fun _ hu ↦ solveSesqOfCoercive_unique hc hA hu⟩

/-- A priori stability estimate `‖u‖ ≤ ‖φ‖ / c` for any solution of `∀ v, A u v = φ v`. -/
theorem norm_le_of_coercive_eq {A : ComplexH1 Ω →L[ℂ] ComplexH1 Ω →L⋆[ℂ] ℂ} {c : ℝ}
    (hc : 0 < c) (hA : ∀ v : ComplexH1 Ω, c * ‖v‖ ^ 2 ≤ (A v v).re)
    {φ : ComplexH1 Ω →L⋆[ℂ] ℂ} {u : ComplexH1 Ω} (hu : ∀ v : ComplexH1 Ω, A u v = φ v) :
    ‖u‖ ≤ ‖φ‖ / c := by
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; exact div_nonneg (norm_nonneg _) hc.le
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have h1 : c * ‖u‖ ^ 2 ≤ ‖φ‖ * ‖u‖ := by
      calc
        c * ‖u‖ ^ 2 ≤ (A u u).re := hA u
        _ = (φ u).re := by rw [hu u]
        _ ≤ ‖φ u‖ := Complex.re_le_norm (φ u)
        _ ≤ ‖φ‖ * ‖u‖ := φ.le_opNorm u
    have h2 : c * ‖u‖ ≤ ‖φ‖ := by
      nlinarith [h1, hu_pos]
    exact (le_div_iff₀' hc).mpr h2

end ComplexLaxMilgram

/-! ### 4. Lemma 2.4 (`lem:coercivity`), Forward Map `F`, and Problem 1.1 ↔ Problem 2.1 -/

section ForwardProblem

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Real-part coercivity of `ccbmForm` for any uniformly positive coefficient `α ≥ δ > 0` a.e. -/
theorem ccbmForm_re_self_ge_min (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin δ : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x)
    (v : ComplexH1 Ω) :
    min αMin δ * ‖v‖ ^ 2 ≤ (ccbmForm hd hΩ b c α v v).re := by
  have hreal : (ccbmForm hd hΩ b c α v v).re =
      ellipticRealForm b c α v.re v.re + ellipticRealForm b c α v.im v.im := by
    rw [ccbmForm_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      sesqOfRealBilin_re, sesqOfRealBilin_im, zero_mul, one_mul, zero_sub]
    have hsymm : boundaryRealForm hd hΩ v.im v.re - boundaryRealForm hd hΩ v.re v.im = 0 := by
      rw [boundaryRealForm_apply, boundaryRealForm_apply, real_inner_comm, sub_self]
    linarith [hsymm]
  have hell : ∀ w : RealH1 Ω, min αMin δ * ‖w‖ ^ 2 ≤ ellipticRealForm b c α w w := fun w ↦ by
    have hdiff : δ * ‖TauCeti.W1p.gradient w‖ ^ 2 ≤ diffusionRealForm α w w := by
      have hgnorm_sq : ‖TauCeti.W1p.gradient w‖ ^ 2 =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        exact real_inner_self_eq_norm_sq (TauCeti.W1p.gradient w x)
      rw [diffusionRealForm_apply, hgnorm_sq, ← integral_const_mul]
      have hint_low : Integrable (fun x ↦ δ * ‖TauCeti.W1p.gradient w x‖ ^ 2)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        (Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq.const_mul δ
      have hint_rhs : Integrable
          (fun x ↦ α x * ⟪TauCeti.W1p.gradient w x, TauCeti.W1p.gradient w x⟫_ℝ)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
        have hin := L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p.gradient w) (TauCeti.W1p.gradient w)
        refine (hin.norm.const_mul ‖α‖).mono'
          ((Lp.aestronglyMeasurable α).mul hin.aestronglyMeasurable) ?_
        filter_upwards [ae_abs_le_norm_top α] with x hx
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      refine integral_mono_ae hint_low hint_rhs ?_
      filter_upwards [hα] with x hx
      rw [real_inner_self_eq_norm_sq (TauCeti.W1p.gradient w x)]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    have hcr := convectionRealForm_self_add_reactionRealForm_ge hd hΩ hCoeff w
    have hsum : ellipticRealForm b c α w w =
        diffusionRealForm α w w + (convectionRealForm b w w + reactionRealForm c w w) := by
      rw [ellipticRealForm_apply]; ring
    rw [hsum, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    nlinarith [min_le_left αMin δ, min_le_right αMin δ,
      sq_nonneg ‖TauCeti.W1p.value w‖, sq_nonneg ‖TauCeti.W1p.gradient w‖]
  rw [hreal, TauCeti.W12Complex.norm_sq_eq]
  linarith [hell v.re, hell v.im]

/-- **Lemma 2.4 (`lem:coercivity`, coercivity part, `main.tex:415-426`)**:
under Assumption 2.2, for any `α ∈ 𝒜̄` (or more generally `α ≥ αMin` a.e. in `Ω`),
the CCBM sesquilinear form `B(·, ·; α)` is uniformly coercive with constant `c_B = αMin > 0`. -/
theorem lemma_2_4_coercivity (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x)
    (v : ComplexH1 Ω) :
    αMin * ‖v‖ ^ 2 ≤ (ccbmForm hd hΩ b c α v v).re := by
  simpa only [min_self] using ccbmForm_re_self_ge_min hd hΩ hCoeff hα v

/-- **Lemma 2.4 (`lem:coercivity`, well-posedness part, `main.tex:427-428`)**:
under Assumption 2.2, for every uniformly positive diffusion coefficient `α` (in particular every
`α ∈ 𝒜̄`), Problem 2.3 admits a unique weak solution `u ∈ H¹(Ω; ℂ)`. -/
theorem lemma_2_4_wellPosed (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c) (hα : IsPosCoeff Ω α)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    ∃! u : ComplexH1 Ω, IsWeakSolution hd hΩ b c α Q f g u := by
  obtain ⟨δ, hδ, hαδ⟩ := hα
  exact existsUnique_solveSesqOfCoercive (lt_min hCoeff.1 hδ)
    (ccbmForm_re_self_ge_min hd hΩ hCoeff hαδ) (ccbmRhs Q f g)

/-- **Lemma 2.4 (`lem:coercivity`, uniform stability estimate `eq:uniform_estimate`,
`main.tex:429-440`)**: any solution `u` of Problem 2.3 with `α ≥ αMin` a.e. satisfies
`‖u‖_{1,Ω} ≤ (1 / αMin) * (‖Q‖_{0,Ω} + ‖f‖_{-1/2,Γ} + ‖g‖_{-1/2,Γ})`. -/
theorem lemma_2_4_stability (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x)
    {Q : L2Domain Ω} {f g : HNegHalfBoundary Ω} {u : ComplexH1 Ω}
    (hu : IsWeakSolution hd hΩ b c α Q f g u) :
    ‖u‖ ≤ (1 / αMin) * (‖Q‖ + ‖f‖ + ‖g‖) := by
  have h1 := norm_le_of_coercive_eq hCoeff.1 (lemma_2_4_coercivity hd hΩ hCoeff hα) hu
  have h2 : ‖ccbmRhs Q f g‖ ≤ ‖Q‖ + ‖f‖ + ‖g‖ := norm_ccbmRhs_le Q f g
  rw [one_div_mul_eq_div]
  exact h1.trans (div_le_div_of_nonneg_right h2 hCoeff.1.le)

/-- **Forward (parameter-to-state) map `F` (`eq:mapping_F`, `main.tex:509-516`)**:
maps every uniformly positive diffusion coefficient `α ∈ L^∞(Ω)` (in particular every `α ∈ 𝒜̄`) to
the unique weak solution `u(α) ∈ H¹(Ω; ℂ)` of Problem 2.3, and `0` outside `{α | IsPosCoeff Ω α}`.
Defining `F` on the open cone `{α | IsPosCoeff Ω α} ⊃ 𝒜̄` makes Fréchet differentiability
meaningful at every `α ∈ 𝒜` and every boundary point `α ∈ ∂𝒜̄`. -/
def forwardMap (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) (α : LInftyDomain Ω) : ComplexH1 Ω :=
  by
    classical
    exact if h : IsPosCoeff Ω α then
      (lemma_2_4_wellPosed hd hΩ hCoeff h Q f g).choose
    else 0

/-- For every uniformly positive `α`, `forwardMap ... α` solves Problem 2.3. -/
theorem forwardMap_isWeakSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) :
    IsWeakSolution hd hΩ b c α Q f g (forwardMap hd hΩ hCoeff Q f g α) := by
  classical
  unfold forwardMap
  simp only [hα, ↓reduceDIte]
  exact (lemma_2_4_wellPosed hd hΩ hCoeff hα Q f g).choose_spec.1

/-- Any weak solution of Problem 2.3 coincides with `forwardMap ... α`. -/
theorem forwardMap_eq_of_isWeakSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    {Q : L2Domain Ω} {f g : HNegHalfBoundary Ω} {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α)
    {u : ComplexH1 Ω} (hu : IsWeakSolution hd hΩ b c α Q f g u) :
    u = forwardMap hd hΩ hCoeff Q f g α := by
  classical
  unfold forwardMap
  simp only [hα, ↓reduceDIte]
  exact (lemma_2_4_wellPosed hd hΩ hCoeff hα Q f g).choose_spec.2 u hu

/-- Uniform stability bound for `forwardMap` on `{α | α ≥ αMin a.e.}` (`eq:uniform_estimate`). -/
theorem norm_forwardMap_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x) :
    ‖forwardMap hd hΩ hCoeff Q f g α‖ ≤ (1 / αMin) * (‖Q‖ + ‖f‖ + ‖g‖) :=
  lemma_2_4_stability hd hΩ hCoeff hα
    (forwardMap_isWeakSolution hd hΩ hCoeff Q f g ⟨αMin, hCoeff.1, hα⟩)

/-- Stability of the forward map with respect to `H^{-1/2}(Γ)` perturbations of Neumann data `g`
(`main.tex:1192`): `‖F(α; g₁) - F(α; g₂)‖_{1,Ω} ≤ (1 / αMin) ‖g₁ - g₂‖_{-1/2,Γ}`. -/
theorem norm_forwardMap_sub_neumann_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g₁ g₂ : HNegHalfBoundary Ω) {α : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x) :
    ‖forwardMap hd hΩ hCoeff Q f g₁ α - forwardMap hd hΩ hCoeff Q f g₂ α‖ ≤
      (1 / αMin) * ‖g₁ - g₂‖ := by
  have hpos : IsPosCoeff Ω α := ⟨αMin, hCoeff.1, hα⟩
  have h1 := forwardMap_isWeakSolution hd hΩ hCoeff Q f g₁ hpos
  have h2 := forwardMap_isWeakSolution hd hΩ hCoeff Q f g₂ hpos
  have hdiff : ∀ v : ComplexH1 Ω,
      ccbmForm hd hΩ b c α
        (forwardMap hd hΩ hCoeff Q f g₁ α - forwardMap hd hΩ hCoeff Q f g₂ α) v =
        conjLinearOfReal ((g₁ - g₂).comp (TauCeti.PDE.boundaryTraceQuotL Ω)) v := fun v ↦ by
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply, h1 v, h2 v, ← Pi.sub_apply, ← FunLike.coe_sub,
      ccbmRhs_sub_neumann]
  have hle := norm_le_of_coercive_eq hCoeff.1 (lemma_2_4_coercivity hd hΩ hCoeff hα) hdiff
  have hrhs : ‖conjLinearOfReal ((g₁ - g₂).comp (TauCeti.PDE.boundaryTraceQuotL Ω))‖ ≤
      ‖g₁ - g₂‖ := by
    calc
      ‖conjLinearOfReal ((g₁ - g₂).comp (TauCeti.PDE.boundaryTraceQuotL Ω))‖
        ≤ ‖(g₁ - g₂).comp (TauCeti.PDE.boundaryTraceQuotL Ω)‖ := norm_conjLinearOfReal_le _
      _ ≤ ‖g₁ - g₂‖ * ‖TauCeti.PDE.boundaryTraceQuotL Ω‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖g₁ - g₂‖ * 1 := mul_le_mul_of_nonneg_left norm_boundaryTraceQuotL_le (norm_nonneg _)
      _ = ‖g₁ - g₂‖ := mul_one _
  rw [one_div_mul_eq_div]
  exact hle.trans (div_le_div_of_nonneg_right hrhs hCoeff.1.le)

/-- Stability of the forward map with respect to `L²(Γ)` Neumann noise (`eq:stability_noisy`,
`main.tex:1046-1048`): for `g₁, g₂ ∈ L²(Γ)`,
`‖F(α; g₁) - F(α; g₂)‖_{1,Ω} ≤ (‖traceQuotToL2L‖ / αMin) ‖g₁ - g₂‖_{0,Γ}`. -/
theorem norm_forwardMap_sub_neumann_l2_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f : HNegHalfBoundary Ω) (g₁ g₂ : L2Boundary Ω) {α : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x) :
    ‖forwardMap hd hΩ hCoeff Q f (l2BoundaryToHNegHalfL hd hΩ g₁) α -
        forwardMap hd hΩ hCoeff Q f (l2BoundaryToHNegHalfL hd hΩ g₂) α‖ ≤
      (‖traceQuotToL2L hd hΩ‖ / αMin) * ‖g₁ - g₂‖ := by
  have h1 := norm_forwardMap_sub_neumann_le hd hΩ hCoeff Q f
    (l2BoundaryToHNegHalfL hd hΩ g₁) (l2BoundaryToHNegHalfL hd hΩ g₂) hα
  rw [← map_sub] at h1
  have h2 := norm_l2BoundaryToHNegHalfL_apply_le hd hΩ (g₁ - g₂)
  exact (h1.trans
    (mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr hCoeff.1.le))).trans_eq (by ring)

/-- Coupled real-and-imaginary weak formulation equivalent to Problem 2.3 (`main.tex:388-404`). -/
theorem isWeakSolution_iff_real_imag (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (Q : L2Domain Ω)
    (f g : HNegHalfBoundary Ω) (u : ComplexH1 Ω) :
    IsWeakSolution hd hΩ b c α Q f g u ↔
      (∀ φ : RealH1 Ω,
        ellipticRealForm b c α u.re φ - boundaryRealForm hd hΩ u.im φ =
          sourceRealFunctional Q φ + g (TauCeti.PDE.boundaryTraceQuotL Ω φ)) ∧
      (∀ φ : RealH1 Ω,
        ellipticRealForm b c α u.im φ + boundaryRealForm hd hΩ u.re φ =
          f (TauCeti.PDE.boundaryTraceQuotL Ω φ)) := by
  constructor
  · intro hu
    constructor
    · intro φ
      have h := congrArg Complex.re (hu (TauCeti.W12Complex.mk φ 0))
      rw [ccbmForm_apply, ccbmRhs_apply] at h
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        sesqOfRealBilin_re, sesqOfRealBilin_im, conjLinearOfReal_re, conjLinearOfReal_im,
        TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, map_zero, zero_mul, one_mul,
        ContinuousLinearMap.comp_apply] at h
      linarith
    · intro φ
      have h := congrArg Complex.im (hu (TauCeti.W12Complex.mk φ 0))
      rw [ccbmForm_apply, ccbmRhs_apply] at h
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        sesqOfRealBilin_re, sesqOfRealBilin_im, conjLinearOfReal_re, conjLinearOfReal_im,
        TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, map_zero, zero_mul, one_mul,
        ContinuousLinearMap.comp_apply] at h
      linarith
  · rintro ⟨hre, him⟩ v
    rw [ccbmForm_apply, ccbmRhs_apply]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        sesqOfRealBilin_re, sesqOfRealBilin_im, conjLinearOfReal_re, conjLinearOfReal_im,
        ContinuousLinearMap.comp_apply]
      linarith [hre v.re, him v.im]
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        sesqOfRealBilin_re, sesqOfRealBilin_im, conjLinearOfReal_re, conjLinearOfReal_im,
        ContinuousLinearMap.comp_apply]
      linarith [him v.re, hre v.im]

private lemma realBilin_zero_left (a : RealH1 Ω →L[ℝ] RealH1 Ω →L[ℝ] ℝ) (φ : RealH1 Ω) :
    a 0 φ = 0 := by
  rw [map_zero, FunLike.coe_zero, Pi.zero_apply]

private lemma ellipticRealForm_coercive_of_posCoeff (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c) (hα : IsPosCoeff Ω α) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : RealH1 Ω, c₀ * ‖w‖ ^ 2 ≤ ellipticRealForm b c α w w := by
  obtain ⟨δ, hδ, hαδ⟩ := hα
  refine ⟨min αMin δ, lt_min hCoeff.1 hδ, fun w ↦ ?_⟩
  have h := ccbmForm_re_self_ge_min hd hΩ hCoeff hαδ (TauCeti.W12Complex.mk w 0)
  have hnorm : ‖TauCeti.W12Complex.mk w 0‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [TauCeti.W12Complex.norm_sq_eq, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk,
      norm_zero, zero_pow two_ne_zero, add_zero]
  have hre_form : (ccbmForm hd hΩ b c α (TauCeti.W12Complex.mk w 0)
      (TauCeti.W12Complex.mk w 0)).re = ellipticRealForm b c α w w := by
    rw [ccbmForm_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      sesqOfRealBilin_re, sesqOfRealBilin_im, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk,
      map_zero, FunLike.coe_zero, Pi.zero_apply, zero_mul, one_mul, add_zero, sub_zero]
  rwa [hnorm, hre_form] at h

private lemma isCauchySolution_of_im_eq_zero (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {b : W1InftyVec Ω} {c α : LInftyDomain Ω} {Q : L2Domain Ω}
    {f g : HNegHalfBoundary Ω} {u : ComplexH1 Ω}
    (hre : ∀ φ : RealH1 Ω,
      ellipticRealForm b c α u.re φ - boundaryRealForm hd hΩ u.im φ =
        sourceRealFunctional Q φ + g (TauCeti.PDE.boundaryTraceQuotL Ω φ))
    (him : ∀ φ : RealH1 Ω,
      ellipticRealForm b c α u.im φ + boundaryRealForm hd hΩ u.re φ =
        f (TauCeti.PDE.boundaryTraceQuotL Ω φ))
    (him0 : u.im = 0) :
    IsCauchySolution hd hΩ b c α Q f g u.re := by
  have hdir : ∀ φ : RealH1 Ω,
      boundaryRealForm hd hΩ u.re φ = f (TauCeti.PDE.boundaryTraceQuotL Ω φ) := fun φ ↦ by
    have h := him φ
    have h0 : ellipticRealForm b c α u.im φ = 0 := by rw [him0]; exact realBilin_zero_left _ φ
    linarith
  refine ⟨fun φ ↦ ?_, ContinuousLinearMap.ext fun q ↦ ?_⟩
  · have h := hre φ
    have h0 : boundaryRealForm hd hΩ u.im φ = 0 := by rw [him0]; exact realBilin_zero_left _ φ
    linarith
  · obtain ⟨φ, rfl⟩ := TauCeti.PDE.boundaryTraceQuotL_surjective Ω q
    rw [l2BoundaryToHNegHalfL_apply_quot, ← boundaryRealForm_apply hd hΩ]
    exact hdir φ

/-- **Equivalence of Problem 1.1 and Problem 2.1 (`main.tex:407-411`)**:
for a weak solution `u` of Problem 2.3 under Assumption 2.2, `u_i = 0` in `H¹(Ω)` if and only if
`u_r` solves the Cauchy inverse Problem 1.1. -/
theorem isWeakSolution_im_eq_zero_iff_isCauchySolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c) (hα : IsPosCoeff Ω α)
    {Q : L2Domain Ω} {f g : HNegHalfBoundary Ω} {u : ComplexH1 Ω}
    (hu : IsWeakSolution hd hΩ b c α Q f g u) :
    u.im = 0 ↔ IsCauchySolution hd hΩ b c α Q f g u.re := by
  obtain ⟨hre, him⟩ := (isWeakSolution_iff_real_imag hd hΩ b c α Q f g u).mp hu
  constructor
  · exact isCauchySolution_of_im_eq_zero hd hΩ hre him
  · rintro ⟨_, hdir⟩
    obtain ⟨c₀, hc₀, hcoer⟩ := ellipticRealForm_coercive_of_posCoeff hd hΩ hCoeff hα
    have him_zero : ellipticRealForm b c α u.im u.im = 0 := by
      have h := him u.im
      have hdir_apply : boundaryRealForm hd hΩ u.re u.im =
          f (TauCeti.PDE.boundaryTraceQuotL Ω u.im) := by
        rw [boundaryRealForm_apply, ← l2BoundaryToHNegHalfL_apply_quot hd hΩ, hdir]
      linarith
    have hle := hcoer u.im
    rw [him_zero] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc₀)
      (sq_nonneg _)))

/-- Full characterization of Problem 1.1 in terms of the forward map `F`:
`(u_r, α)` solves the Cauchy inverse problem iff `u_r = Re(F(α))` and `Im(F(α)) = 0`. -/
theorem isCauchySolution_iff_forwardMap_im_eq_zero (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    {Q : L2Domain Ω} {f g : HNegHalfBoundary Ω} {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α)
    (u_r : RealH1 Ω) :
    IsCauchySolution hd hΩ b c α Q f g u_r ↔
      u_r = (forwardMap hd hΩ hCoeff Q f g α).re ∧
      (forwardMap hd hΩ hCoeff Q f g α).im = 0 := by
  constructor
  · intro hcauchy
    have hw : IsWeakSolution hd hΩ b c α Q f g (TauCeti.W12Complex.mk u_r 0) := by
      rw [isWeakSolution_iff_real_imag]
      refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
      · simp only [TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, map_zero,
          FunLike.coe_zero, Pi.zero_apply, sub_zero]
        exact hcauchy.1 φ
      · simp only [TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, map_zero,
          FunLike.coe_zero, Pi.zero_apply, zero_add]
        rw [boundaryRealForm_apply, ← l2BoundaryToHNegHalfL_apply_quot hd hΩ, hcauchy.2]
    have heq := forwardMap_eq_of_isWeakSolution hd hΩ hCoeff hα hw
    rw [← heq]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, him0⟩
    exact (isWeakSolution_im_eq_zero_iff_isCauchySolution hd hΩ hCoeff hα
      (forwardMap_isWeakSolution hd hΩ hCoeff Q f g hα)).mp him0

end ForwardProblem

/-! ### 5. Problem 2.16 (`prob:adjoint_weak_form`): Adjoint Well-Posedness and Stability -/

section AdjointProblem

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Coercivity of the adjoint sesquilinear form `B*(·, ·; α)` (`main.tex:984`). -/
theorem ccbmAdjointForm_re_self_ge_min (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin δ : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x)
    (v : ComplexH1 Ω) :
    min αMin δ * ‖v‖ ^ 2 ≤ (ccbmAdjointForm hd hΩ b c α v v).re := by
  have hre : (ccbmAdjointForm hd hΩ b c α v v).re = (ccbmForm hd hΩ b c α v v).re := by
    have hstar := star_ccbmAdjointForm_eq_ccbmForm hd hΩ b c α v v
    have h := congrArg Complex.re hstar
    simpa only [Complex.star_def, Complex.conj_re] using h
  rw [hre]
  exact ccbmForm_re_self_ge_min hd hΩ hCoeff hα v

/-- **Problem 2.16 (`prob:adjoint_weak_form`, `main.tex:981-984`)**:
under Assumption 2.2, for every uniformly positive `α` and every `u ∈ H¹(Ω; ℂ)`, the adjoint
variational problem `B*(p, v; α) = l*(v)` admits a unique solution `p ∈ H¹(Ω; ℂ)`. -/
theorem problem_2_16_adjoint_wellPosed (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c) (hα : IsPosCoeff Ω α)
    (w₀ w₁ : ℝ) (u : ComplexH1 Ω) :
    ∃! p : ComplexH1 Ω, IsAdjointSolution hd hΩ b c α w₀ w₁ u p := by
  obtain ⟨δ, hδ, hαδ⟩ := hα
  exact existsUnique_solveSesqOfCoercive (lt_min hCoeff.1 hδ)
    (ccbmAdjointForm_re_self_ge_min hd hΩ hCoeff hαδ) (adjointRhs w₀ w₁ u)

/-- The unique adjoint solution `p ∈ H¹(Ω; ℂ)` of Problem 2.16. -/
def adjointSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c) (hα : IsPosCoeff Ω α)
    (w₀ w₁ : ℝ) (u : ComplexH1 Ω) : ComplexH1 Ω :=
  (problem_2_16_adjoint_wellPosed hd hΩ hCoeff hα w₀ w₁ u).choose

/-- Defining property of `adjointSolution`. -/
theorem adjointSolution_isAdjointSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c) (hα : IsPosCoeff Ω α)
    (w₀ w₁ : ℝ) (u : ComplexH1 Ω) :
    IsAdjointSolution hd hΩ b c α w₀ w₁ u (adjointSolution hd hΩ hCoeff hα w₀ w₁ u) :=
  (problem_2_16_adjoint_wellPosed hd hΩ hCoeff hα w₀ w₁ u).choose_spec.1

/-- Uniqueness characterization of `adjointSolution`. -/
theorem adjointSolution_eq_of_isAdjointSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c) (hα : IsPosCoeff Ω α)
    {w₀ w₁ : ℝ} {u p : ComplexH1 Ω}
    (hp : IsAdjointSolution hd hΩ b c α w₀ w₁ u p) :
    p = adjointSolution hd hΩ hCoeff hα w₀ w₁ u :=
  (problem_2_16_adjoint_wellPosed hd hΩ hCoeff hα w₀ w₁ u).choose_spec.2 p hp

/-- Stability bound for the adjoint solution `p` when `α ≥ αMin` a.e. -/
theorem norm_adjointSolution_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c α : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x)
    (w₀ w₁ : ℝ) (u : ComplexH1 Ω) :
    ‖adjointSolution hd hΩ hCoeff ⟨αMin, hCoeff.1, hα⟩ w₀ w₁ u‖ ≤
      ((|w₀| + |w₁|) / αMin) * ‖u.im‖ := by
  have hcoer : ∀ v : ComplexH1 Ω, αMin * ‖v‖ ^ 2 ≤ (ccbmAdjointForm hd hΩ b c α v v).re :=
    fun v ↦ by simpa only [min_self] using ccbmAdjointForm_re_self_ge_min hd hΩ hCoeff hα v
  have hle := norm_le_of_coercive_eq hCoeff.1 hcoer
    (adjointSolution_isAdjointSolution hd hΩ hCoeff ⟨αMin, hCoeff.1, hα⟩ w₀ w₁ u)
  have hrhs : ‖adjointRhs w₀ w₁ u‖ ≤ (|w₀| + |w₁|) * ‖u.im‖ := by
    rw [adjointRhs_def]
    have h1 := norm_conjLinearOfReal_le
      (w₀ • (innerSL ℝ (TauCeti.W1p.value u.im)).comp TauCeti.W1p.valueL +
        w₁ • (innerSL ℝ (TauCeti.W1p.gradient u.im)).comp TauCeti.W1p.gradientL)
    refine h1.trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.gradientL_apply, smul_eq_mul, Real.norm_eq_abs]
    have ha : |w₀ * ⟪TauCeti.W1p.value u.im, TauCeti.W1p.value v⟫_ℝ| ≤ |w₀| * ‖u.im‖ * ‖v‖ := by
      rw [abs_mul]
      have hcs := abs_real_inner_le_norm (TauCeti.W1p.value u.im) (TauCeti.W1p.value v)
      have hmul := mul_le_mul (TauCeti.W1p.norm_value_le u.im) (TauCeti.W1p.norm_value_le v)
        (norm_nonneg _) (norm_nonneg _)
      nlinarith [abs_nonneg w₀]
    have hb : |w₁ * ⟪TauCeti.W1p.gradient u.im, TauCeti.W1p.gradient v⟫_ℝ| ≤
        |w₁| * ‖u.im‖ * ‖v‖ := by
      rw [abs_mul]
      have hcs := abs_real_inner_le_norm (TauCeti.W1p.gradient u.im) (TauCeti.W1p.gradient v)
      have hmul := mul_le_mul (TauCeti.W1p.norm_gradient_le u.im) (TauCeti.W1p.norm_gradient_le v)
        (norm_nonneg _) (norm_nonneg _)
      nlinarith [abs_nonneg w₁]
    exact (abs_add_le _ _).trans (by linarith)
  exact (hle.trans (div_le_div_of_nonneg_right hrhs hCoeff.1.le)).trans_eq (by ring)

end AdjointProblem

end Papers.arxiv_2602_01656
