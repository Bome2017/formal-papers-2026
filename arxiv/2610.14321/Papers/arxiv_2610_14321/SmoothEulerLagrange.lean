module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "The
   Liouville property for entire local minimizers from the space $BV_{\mathrm{loc}}(\R^2,\R^N)$
   of variational integrals with linear growth", arXiv:2610.14321,
   https://arxiv.org/abs/2610.14321. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.14321/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2610_14321.FirstVariation
public import Papers.arxiv_2610_14321.Functional
public import Papers.arxiv_2610_14321.Integrand
public import Papers.arxiv_2610_14321.MeasureHelpers

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Smooth `BV_loc` Maps, Classical Euler–Lagrange Equation, and `BV` Gauss–Green Pairing

This module establishes the smooth-map calculus and `BV` integration-by-parts identities needed in
Section 2 of Bildhauer–Fuchs (`arXiv:2610.14321`):

* Every `u ∈ C²(ℝ², ℝᴺ)` belongs to `BV_loc(ℝ², ℝᴺ)` with purely absolutely continuous
  distributional gradient `gradMatrix u · volumeΩ Ω`, vanishing singular part, and relaxed energy
  `relaxedEnergy f Ω u = ∫ x in Ω, f (gradMatrix u x)`.
* Every `C²` entire local minimizer `u₂` satisfies the weak Euler–Lagrange equation
  `∫_Ω Df(∇u₂)(∇ψ) dx = 0` (`eulerLagrange_contDiff`) and the pointwise divergence equation
  `div (Df(∇u₂)) = 0` (`div_fderiv_gradMatrix_eq_zero`).
* Pairing any `u₁ ∈ BV_loc(ℝ², ℝᴺ)` against `η Df(∇u₂)` gives the `BV` Gauss–Green identity
  `bv_gauss_green_gradMatrix` used in Equation `(2.14)` of Bildhauer–Fuchs.

## Main declarations

* `Papers.«arxiv-2610.14321».continuous_gradMatrix`,
  `Papers.«arxiv-2610.14321».hasDistributionalDeriv_of_contDiff`,
  `Papers.«arxiv-2610.14321».memBVLoc_of_contDiff`,
  `Papers.«arxiv-2610.14321».gradMeasure_of_contDiff`,
  `Papers.«arxiv-2610.14321».acGrad_ae_eq_gradMatrix_of_contDiff`,
  `Papers.«arxiv-2610.14321».singularGrad_eq_zero_of_contDiff`,
  `Papers.«arxiv-2610.14321».singularGradVar_eq_zero_of_contDiff`,
  `Papers.«arxiv-2610.14321».relaxedEnergy_of_contDiff`.
* `Papers.«arxiv-2610.14321».eulerLagrange_contDiff`,
  `Papers.«arxiv-2610.14321».div_fderiv_gradMatrix_eq_zero`,
  `Papers.«arxiv-2610.14321».bv_gauss_green_gradMatrix`.

## Source correspondence

Read against `main.tex`:
* Equation `(2.9)` (`Ĵ[u₂, Ω] = J[u₂, Ω]` for `u₂ ∈ C²`, line 160):
  `relaxedEnergy_of_contDiff`.
* Divergence equation `div (∇f(∇u₂)) = 0` and Gauss theorem in `BV` (Giusti [2], Theorem 2.10,
  Equation `(2.14)`, lines 172–175): `eulerLagrange_contDiff`, `div_fderiv_gradMatrix_eq_zero`,
  `bv_gauss_green_gradMatrix`.

-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2610_14321

/-! ### 1. `C²` Maps in `BV_loc(ℝ², ℝᴺ)` -/

section SmoothMaps

private lemma integrable_coe_volumeΩ' {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : IntegrableOn g Ω volume) :
    Integrable (fun x : Ω ↦ g x.1) (MeasureTheory.volumeΩ Ω) := by
  have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ Ω] at hg
  exact hincl.integrable_map_iff.1 hg

private lemma abs_matrix_entry_le_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin m) (k : Fin n) : |M j k| ≤ ‖M‖ := by
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j' : Fin n, |M i j'| ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (M j k) ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.norm_eq_abs, Real.rpow_two]
    refine le_trans ?_ (Real.sq_sqrt hnonneg).ge
    simp only [sq_abs]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  exact (abs_le_of_sq_le_sq' (by simpa only [sq_abs] using hsq) (norm_nonneg M)).2

private lemma integrable_finset_sum_univ_of_forall {α E ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [Fintype ι]
    (f : ι → α → E) (hf : ∀ i : ι, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : ι, f i x) μ := by
  classical
  have hgen : ∀ s : Finset ι, Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a).add ih
  exact hgen Finset.univ

private lemma integral_finset_sum_univ {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (f : ι → α → E) (hf : ∀ i : ι, Integrable (f i) μ) :
    (∫ x, ∑ i : ι, f i x ∂μ) = ∑ i : ι, ∫ x, f i x ∂μ := by
  classical
  have hsub : ∀ s : Finset ι, Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a).add ih
  have hgen : ∀ s : Finset ι, (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add (hf a) (hsub s), ih]
  exact hgen Finset.univ

/-- Continuity of the classical Jacobian matrix `gradMatrix u` for `u ∈ C²(ℝ², ℝᴺ)`. -/
theorem continuous_gradMatrix {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : ContDiff ℝ 2 u) :
    Continuous (gradMatrix u) := by
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv two_ne_zero
  refine continuous_pi_iff.2 fun j ↦ continuous_pi_iff.2 fun k ↦ ?_
  have h1 : Continuous (fun x ↦ fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) :=
    hfd.clm_apply continuous_const
  exact (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).comp h1

/-- Every `C²` map `u : ℝ² → ℝᴺ` admits `gradMatrix u` as its purely absolutely continuous
distributional derivative on every bounded open set `Ω ⊂ ℝ²`. -/
theorem hasDistributionalDeriv_of_contDiff {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : ContDiff ℝ 2 u)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    MeasureTheory.HasDistributionalDeriv Ω u
      (((MeasureTheory.volumeΩ Ω).withDensityᵥ
        (fun x : Ω ↦ gradMatrix u x.1)).matrixTranspose) := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.closedBall 0 R :=
    hR.trans Metric.ball_subset_closedBall
  have hu_int : IntegrableOn u Ω volume :=
    (hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hsub
  have hgm_int : Integrable (fun x : Ω ↦ gradMatrix u x.1) (MeasureTheory.volumeΩ Ω) :=
    integrable_coe_volumeΩ'
      (((continuous_gradMatrix hu).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set hsub)
  refine MeasureTheory.hasDistributionalDeriv_def.2 ⟨hu_int, fun φ k j ↦ ?_⟩
  let uk : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u x k
  have huk_cd : ContDiff ℝ 2 uk :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.comp hu
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ uk x * φ x
  have hg_cd : ContDiff ℝ 1 g := (huk_cd.of_le (by norm_num)).mul φ.contDiff
  have hg_supp : HasCompactSupport g := φ.hasCompactSupport.mul_left
  have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
    (hg_cd.of_le le_rfl) hg_supp (EuclideanSpace.single j (1 : ℝ))
  have hpt : ∀ x, fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) =
      u x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j (1 : ℝ)) +
        φ x * gradMatrix u x j k := fun x ↦ by
    have hd1 : DifferentiableAt ℝ uk x := (huk_cd.differentiable two_ne_zero) x
    have hd2 : DifferentiableAt ℝ (⇑φ) x := (φ.contDiff.differentiable one_ne_zero) x
    have hm := hd1.hasFDerivAt.mul hd2.hasFDerivAt
    have huk_fd : fderiv ℝ uk x (EuclideanSpace.single j (1 : ℝ)) = gradMatrix u x j k := by
      have hcomp : uk = (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ∘ u := rfl
      rw [hcomp, fderiv_comp x (ContinuousLinearMap.differentiableAt _)
        ((hu.differentiable two_ne_zero) x), ContinuousLinearMap.fderiv,
        ContinuousLinearMap.comp_apply]
      rfl
    have hg_eq : g = uk * ⇑φ := rfl
    rw [hg_eq, hm.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, huk_fd,
      hd2.lineDeriv_eq_fderiv]
  have hset : ∫ x in Ω, fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    have heq : ∫ x in Ω, fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) =
        ∫ x, fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hx (φ.tsupport_subset hm)
      have hg_ev : g =ᶠ[𝓝 x] 0 := hev.mono fun y hy ↦ by simp [g, hy]
      rw [hg_ev.fderiv_eq, fderiv_zero]
      simp
    exact heq.trans h0
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨Cφ', hCφ'⟩ :=
    ((φ.contDiff.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).bounded_above_of_compact_support
      ((φ.hasCompactSupport.fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j (1 : ℝ)))
        (zero_apply (EuclideanSpace.single j (1 : ℝ))))
  have hint1 : IntegrableOn
      (fun x ↦ u x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j (1 : ℝ))) Ω volume := by
    have huk_int : IntegrableOn uk Ω volume :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).integrable_comp hu_int
    have hcont : Continuous (fun x ↦ lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j (1 : ℝ))) := by
      have heq : (fun x ↦ lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j (1 : ℝ))) =
          fun x ↦ fderiv ℝ (⇑φ) x (EuclideanSpace.single j (1 : ℝ)) :=
        funext fun x ↦ (φ.contDiff.differentiable one_ne_zero x).lineDeriv_eq_fderiv
      rw [heq]
      exact (φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine (huk_int.bdd_mul (c := Cφ') hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)).congr
      (ae_of_all _ fun x ↦ mul_comm _ _)
    rw [(φ.contDiff.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
    exact hCφ' x
  have hint2 : IntegrableOn (fun x ↦ φ x * gradMatrix u x j k) Ω volume := by
    have hgm_jk : IntegrableOn (fun x ↦ gradMatrix u x j k) Ω volume := by
      have hcont : Continuous (fun x ↦ gradMatrix u x j k) :=
        (continuous_apply k).comp ((continuous_apply j).comp (continuous_gradMatrix hu))
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hsub
    exact hgm_jk.bdd_mul φ.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ hCφ x)
  have hsplit : ∫ x in Ω, fderiv ℝ g x (EuclideanSpace.single j (1 : ℝ)) =
      (∫ x in Ω, u x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j (1 : ℝ))) +
        ∫ x in Ω, φ x * gradMatrix u x j k := by
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ hpt x
  have hrhs :
      ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
          (((MeasureTheory.volumeΩ Ω).withDensityᵥ
            (fun x : Ω ↦ gradMatrix u x.1)).matrixTranspose).matrixEntry k j] =
        ∫ x in Ω, φ x * gradMatrix u x j k := by
    have h1 : Integrable (fun x : Ω ↦ gradMatrix u x.1 j k) (MeasureTheory.volumeΩ Ω) :=
      integrable_coe_volumeΩ'
        (((continuous_apply k).comp ((continuous_apply j).comp
          (continuous_gradMatrix hu))).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R) |>.mono_set hsub)
    have hvm1 : ((MeasureTheory.volumeΩ Ω).withDensityᵥ
        (fun x : Ω ↦ gradMatrix u x.1 j k)).Integrable (fun x : Ω ↦ φ x.1) := by
      have : IsFiniteMeasure ((MeasureTheory.volumeΩ Ω).withDensity
          fun x : Ω ↦ ‖gradMatrix u x.1 j k‖ₑ) :=
        isFiniteMeasure_withDensity h1.2.ne
      rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ h1]
      exact Integrable.of_bound
        (φ.continuous.comp continuous_subtype_val).stronglyMeasurable.aestronglyMeasurable Cφ
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hCφ x.1)
    have hm :
        (((MeasureTheory.volumeΩ Ω).withDensityᵥ
          (fun x : Ω ↦ gradMatrix u x.1)).matrixTranspose).matrixEntry k j =
        (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ gradMatrix u x.1 j k) := by
      rw [VectorMeasure.matrixEntry_matrixTranspose]
      exact VectorMeasure.matrixEntry_withDensityᵥ hgm_int j k
    rw [hm, VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.mul ℝ ℝ) h1 hvm1]
    simp only [ContinuousLinearMap.mul_apply']
    have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
    rw [← MeasureTheory.map_subtype_val_volumeΩ Ω, hincl.integral_map]
  rw [hsplit] at hset
  linarith

/-- Every `C²` map `u : ℝ² → ℝᴺ` belongs to `BV_loc(ℝ², ℝᴺ)`. -/
theorem memBVLoc_of_contDiff {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : ContDiff ℝ 2 u) :
    MemBVLoc u :=
  fun _ hΩ ↦ (hasDistributionalDeriv_of_contDiff hu hΩ).memBVVec

/-- On any bounded open set `Ω`, `gradMeasure Ω u` for `u ∈ C²` equals `(volumeΩ Ω).withDensityᵥ
(gradMatrix u)`. -/
theorem gradMeasure_of_contDiff {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : ContDiff ℝ 2 u)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    gradMeasure Ω u =
      (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ gradMatrix u x.1) := by
  rw [gradMeasure_def,
    MeasureTheory.distributionalDeriv_eq (hasDistributionalDeriv_of_contDiff hu hΩ)]
  ext s
  by_cases hs : MeasurableSet s
  · simp [VectorMeasure.matrixTranspose_apply]
  · simp [VectorMeasure.not_measurable _ hs]

/-- On any bounded open set `Ω`, `acGrad Ω u` agrees `volume`-almost everywhere with `gradMatrix u`
for `u ∈ C²`. -/
theorem acGrad_ae_eq_gradMatrix_of_contDiff {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : ContDiff ℝ 2 u)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    acGrad Ω u =ᵐ[volume.restrict Ω] gradMatrix u := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  have hgm_int : Integrable (fun x : Ω ↦ gradMatrix u x.1) (MeasureTheory.volumeΩ Ω) :=
    integrable_coe_volumeΩ'
      (((continuous_gradMatrix hu).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set (hR.trans Metric.ball_subset_closedBall))
  have hgrad := gradMeasure_of_contDiff hu hΩ
  have hall : ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω,
      ∀ (j : Fin 2) (k : Fin N), acGrad Ω u x.1 j k = gradMatrix u x.1 j k := by
    rw [eventually_all]; intro j; rw [eventually_all]; intro k
    have hj : Integrable (fun x : Ω ↦ gradMatrix u x.1 j k) (MeasureTheory.volumeΩ Ω) :=
      integrable_coe_volumeΩ'
        (((continuous_apply k).comp ((continuous_apply j).comp
          (continuous_gradMatrix hu))).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R) |>.mono_set (hR.trans Metric.ball_subset_closedBall))
    have hsum : (gradMeasure Ω u).matrixEntry j k =
        (0 : SignedMeasure Ω) +
          (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ gradMatrix u x.1 j k) := by
      rw [zero_add, hgrad]
      exact VectorMeasure.matrixEntry_withDensityᵥ hgm_int j k
    have hrn := SignedMeasure.eq_rnDeriv _ _ hj VectorMeasure.MutuallySingular.zero_left hsum
    filter_upwards [hrn] with x hx
    rw [acGrad_coe_apply]
    exact hx.symm
  have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  rw [← MeasureTheory.map_subtype_val_volumeΩ Ω, Filter.EventuallyEq]
  refine hincl.ae_map_iff.2 ?_
  filter_upwards [hall] with x hx
  ext j k
  exact hx j k

/-- On any bounded open set `Ω`, the singular gradient measure `singularGrad Ω u` vanishes for
`u ∈ C²`. -/
theorem singularGrad_eq_zero_of_contDiff {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : ContDiff ℝ 2 u)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    singularGrad Ω u = 0 := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  have hgm_int : Integrable (fun x : Ω ↦ gradMatrix u x.1) (MeasureTheory.volumeΩ Ω) :=
    integrable_coe_volumeΩ'
      (((continuous_gradMatrix hu).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set (hR.trans Metric.ball_subset_closedBall))
  have hgrad := gradMeasure_of_contDiff hu hΩ
  refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
  rw [matrixEntry_singularGrad, VectorMeasure.matrixEntry_zero]
  have hsum : (gradMeasure Ω u).matrixEntry j k =
      (0 : SignedMeasure Ω) +
        (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ gradMatrix u x.1 j k) := by
    rw [zero_add, hgrad]
    exact VectorMeasure.matrixEntry_withDensityᵥ hgm_int j k
  exact (SignedMeasure.eq_singularPart _ _ VectorMeasure.MutuallySingular.zero_left hsum).symm

/-- On any bounded open set `Ω`, the singular total variation `singularGradVar Ω u` vanishes for
`u ∈ C²`. -/
theorem singularGradVar_eq_zero_of_contDiff {N : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : ContDiff ℝ 2 u)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    singularGradVar Ω u = 0 := by
  rw [singularGradVar_def, singularGrad_eq_zero_of_contDiff hu hΩ, VectorMeasure.variation_zero]

/-- On any bounded open set `Ω`, the relaxed energy `relaxedEnergy f Ω u` of a `C²` map reduces
to the classical variational integral `∫ x in Ω, f (gradMatrix u x)`. -/
theorem relaxedEnergy_of_contDiff {N : ℕ} (f : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu : ContDiff ℝ 2 u)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    relaxedEnergy f Ω u = ∫ x in Ω, f (gradMatrix u x) := by
  rw [relaxedEnergy_def, singularGradVar_eq_zero_of_contDiff hu hΩ, integral_zero_measure, add_zero]
  exact integral_congr_ae
    ((acGrad_ae_eq_gradMatrix_of_contDiff hu hΩ).mono fun x hx ↦ by dsimp only; rw [hx])

end SmoothMaps

/-! ### 2. Smooth Euler–Lagrange Equation and `BV` Gauss–Green Pairing -/

section SmoothEulerLagrange

/-- Classical Euler–Lagrange equation for a `C²` entire local minimizer `u₂`:
`∫_Ω Df(∇u₂)(∇ψ) dx = 0` for every compactly supported `C²` variation `ψ` in `Ω`. -/
theorem eulerLagrange_contDiff {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu₂_cd : ContDiff ℝ 2 u₂) (hu₂_min : IsEntireLocalMinimizer f u₂)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ω) :
    ∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x) (gradMatrix ψ x) = 0 := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 R :=
    hR.trans Metric.ball_subset_closedBall
  have hge : ∀ ψ' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 2 ψ' → HasCompactSupport ψ' → tsupport ψ' ⊆ Ω →
      0 ≤ ∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x) (gradMatrix ψ' x) := by
    intro ψ' hψ'_cd hψ'_supp hψ'_sub
    have hgm_ψ'_int : IntegrableOn (gradMatrix ψ') Ω volume :=
      ((continuous_gradMatrix hψ'_cd).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set hsub
    have hgm_lin' : ∀ (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
        gradMatrix (fun y ↦ u₂ y + ε • ψ' y) x = gradMatrix u₂ x + ε • gradMatrix ψ' x :=
      fun ε x ↦ by
        ext j k
        have hd1 := ((hu₂_cd.differentiable two_ne_zero) x).hasFDerivAt
        have hd2 := ((hψ'_cd.differentiable two_ne_zero) x).hasFDerivAt.const_smul ε
        have hsum := hd1.add hd2
        have hfun : (fun y ↦ u₂ y + ε • ψ' y) = u₂ + ε • ψ' := rfl
        rw [gradMatrix_apply, hfun, hsum.fderiv]
        simp [gradMatrix_apply]
    have hnonneg : ∀ ε : ℝ, 0 < ε →
        0 ≤ (∫ x in Ω, f (gradMatrix u₂ x + ε • gradMatrix ψ' x) - f (gradMatrix u₂ x)) / ε := by
      intro ε hε
      let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := fun x ↦ u₂ x + ε • ψ' x
      have hv_cd : ContDiff ℝ 2 v := hu₂_cd.add (hψ'_cd.const_smul ε)
      have hmin := ((isEntireLocalMinimizer_iff_isBounded (f := f) u₂).1 hu₂_min).2 Ω hΩ v
        (memBVLoc_of_contDiff hv_cd) (tsupport ψ') hψ'_supp.isCompact hψ'_sub fun x hx ↦ by
          have h0 : ψ' x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [v, h0]
      rw [relaxedEnergy_of_contDiff f hu₂_cd hΩ, relaxedEnergy_of_contDiff f hv_cd hΩ] at hmin
      have hint_v : IntegrableOn (fun x ↦ f (gradMatrix u₂ x + ε • gradMatrix ψ' x)) Ω volume := by
        have hcont : Continuous (fun x ↦ f (gradMatrix u₂ x + ε • gradMatrix ψ' x)) :=
          hf.contDiff.continuous.comp
            ((continuous_gradMatrix hu₂_cd).add ((continuous_gradMatrix hψ'_cd).const_smul ε))
        exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hsub
      have hint_u₂ : IntegrableOn (fun x ↦ f (gradMatrix u₂ x)) Ω volume := by
        have hcont : Continuous (fun x ↦ f (gradMatrix u₂ x)) :=
          hf.contDiff.continuous.comp (continuous_gradMatrix hu₂_cd)
        exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hsub
      have hsub_eq : (∫ x in Ω, f (gradMatrix u₂ x + ε • gradMatrix ψ' x)) -
          (∫ x in Ω, f (gradMatrix u₂ x)) =
          ∫ x in Ω, f (gradMatrix u₂ x + ε • gradMatrix ψ' x) - f (gradMatrix u₂ x) :=
        (integral_sub hint_v hint_u₂).symm
      have hv_eq : (∫ x in Ω, f (gradMatrix v x)) =
          ∫ x in Ω, f (gradMatrix u₂ x + ε • gradMatrix ψ' x) :=
        setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by
          dsimp only [v]
          rw [hgm_lin' ε x]
      rw [hv_eq] at hmin
      exact div_nonneg (by linarith) hε.le
    obtain ⟨A, hA, hlip⟩ := hf.lipschitzWith
    have hlim : Tendsto
        (fun ε : ℝ ↦
          (∫ x in Ω, f (gradMatrix u₂ x + ε • gradMatrix ψ' x) - f (gradMatrix u₂ x)) / ε)
        (𝓝[>] 0) (𝓝 (∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x) (gradMatrix ψ' x))) := by
      have heq_int : (fun ε : ℝ ↦
          (∫ x in Ω, f (gradMatrix u₂ x + ε • gradMatrix ψ' x) - f (gradMatrix u₂ x)) / ε) =
          fun ε : ℝ ↦
            ∫ x in Ω, ε⁻¹ * (f (gradMatrix u₂ x + ε • gradMatrix ψ' x) - f (gradMatrix u₂ x)) := by
        ext ε
        rw [div_eq_inv_mul, ← integral_const_mul]
      rw [heq_int]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ (A : ℝ) * ‖gradMatrix ψ' x‖)
        (Eventually.of_forall fun ε ↦ by
          refine AEStronglyMeasurable.const_mul ?_ ε⁻¹
          exact (hf.contDiff.continuous.comp_aestronglyMeasurable
            (((continuous_gradMatrix hu₂_cd).add
              ((continuous_gradMatrix hψ'_cd).const_smul ε)).aestronglyMeasurable)).sub
            (hf.contDiff.continuous.comp_aestronglyMeasurable
              (continuous_gradMatrix hu₂_cd).aestronglyMeasurable))
        (by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          refine ae_of_all _ fun x ↦ ?_
          rw [norm_mul, norm_inv, Real.norm_of_nonneg hε.le, Real.norm_eq_abs]
          have hdist : |f (gradMatrix u₂ x + ε • gradMatrix ψ' x) - f (gradMatrix u₂ x)| ≤
              (A : ℝ) * ‖ε • gradMatrix ψ' x‖ := by
            have hed := hlip (gradMatrix u₂ x + ε • gradMatrix ψ' x) (gradMatrix u₂ x)
            rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
              ENNReal.coe_nnreal_eq A, ← ENNReal.ofReal_mul (NNReal.coe_nonneg A),
              ENNReal.ofReal_le_ofReal_iff
                (mul_nonneg (NNReal.coe_nonneg A) (norm_nonneg _))] at hed
            exact hed
          rw [norm_smul, Real.norm_of_nonneg hε.le] at hdist
          calc ε⁻¹ * |f (gradMatrix u₂ x + ε • gradMatrix ψ' x) - f (gradMatrix u₂ x)|
              ≤ ε⁻¹ * ((A : ℝ) * (ε * ‖gradMatrix ψ' x‖)) :=
                mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 hε.le)
            _ = (ε⁻¹ * ε) * ((A : ℝ) * ‖gradMatrix ψ' x‖) := by ring
            _ = (A : ℝ) * ‖gradMatrix ψ' x‖ := by rw [inv_mul_cancel₀ hε.ne', one_mul])
        (hgm_ψ'_int.norm.const_mul (A : ℝ))
        (ae_of_all _ fun x ↦ ?_)
      have hfd : HasFDerivAt f (fderiv ℝ f (gradMatrix u₂ x))
          (gradMatrix u₂ x + (0 : ℝ) • gradMatrix ψ' x) := by
        simpa only [zero_smul, add_zero] using
          ((hf.contDiff.differentiable two_ne_zero) (gradMatrix u₂ x)).hasFDerivAt
      have haff : HasDerivAt (fun t : ℝ ↦ gradMatrix u₂ x + t • gradMatrix ψ' x)
          (gradMatrix ψ' x) 0 := by
        have h2 : HasDerivAt (fun t : ℝ ↦ id t • gradMatrix ψ' x)
            ((1 : ℝ) • gradMatrix ψ' x) 0 :=
          (hasDerivAt_id (0 : ℝ)).smul_const (gradMatrix ψ' x)
        simpa only [id_eq, one_smul] using h2.const_add (gradMatrix u₂ x)
      have hslope := (hfd.comp_hasDerivAt 0 haff).tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ hx ↦ ne_of_gt hx)
      refine hslope.congr fun t ↦ ?_
      simp [smul_eq_mul]
    exact ge_of_tendsto hlim (Filter.Eventually.mono self_mem_nhdsWithin hnonneg)
  have h1 := hge ψ hψ_cd hψ_supp hψ_sub
  have h2 := hge (-ψ) hψ_cd.neg hψ_supp.neg (by simpa [tsupport_neg] using hψ_sub)
  have hneg : (∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x) (gradMatrix (-ψ) x)) =
      -(∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x) (gradMatrix ψ x)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    have hgm_neg : gradMatrix (-ψ) x = -gradMatrix ψ x := by
      ext j k
      have hd := ((hψ_cd.differentiable two_ne_zero) x).hasFDerivAt.neg
      rw [gradMatrix_apply, hd.fderiv]
      simp [gradMatrix_apply]
    rw [hgm_neg, ContinuousLinearMap.map_neg]
  linarith

private lemma eq_zero_on_of_forall_testFunction_inf_integral_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cont : Continuous g)
    (hint : ∀ φ : TestFunction Ω ℝ (⊤ : ℕ∞), ∫ x in Ω, φ x * g x = 0) :
    ∀ x ∈ Ω, g x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have habs : 0 < |g x₀| := abs_pos.2 hne
  have hcont_sub : Continuous (fun x ↦ |g x - g x₀|) := (hg_cont.sub continuous_const).abs
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.isOpen_iff.1
    (isOpen_lt hcont_sub continuous_const) x₀
    (by simpa only [Set.mem_ofPred_eq, sub_self, abs_zero] using habs)
  let r : ℝ := min (r₁ / 2) r₂
  have hr_pos : 0 < r := lt_min (by positivity) hr₂_pos
  let b : ContDiffBump (x₀ : EuclideanSpace ℝ (Fin 2)) :=
    { rIn := r / 2, rOut := r, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hb_supp : tsupport b ⊆ Ω :=
    (b.tsupport_eq.subset).trans ((Metric.closedBall_subset_ball (by
      have : r ≤ r₁ / 2 := min_le_left _ _
      linarith)).trans hr₁_ball)
  let φ : TestFunction Ω ℝ (⊤ : ℕ∞) :=
    { toFun := b, contDiff' := b.contDiff,
      hasCompactSupport' := b.hasCompactSupport, tsupport_subset' := hb_supp }
  have h0 := hint φ
  have hU_sub : Metric.ball x₀ (r / 2) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (Metric.ball_subset_ball (by
      have : r ≤ r₁ / 2 := min_le_left _ _
      linarith)).trans hr₁_ball
  have hU_pos : 0 < r / 2 := by positivity
  have hne_ae : NeBot (ae (volume.restrict (Metric.ball x₀ (r / 2)))) :=
    ae_neBot.2 fun h0 ↦ (Metric.measure_ball_pos volume x₀ hU_pos).ne'
      (by simpa using congrArg (fun m : Measure _ ↦ m (Metric.ball x₀ (r / 2))) h0)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg_on : ∀ x, φ x * g x ≤ 0 := fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ r
      · have h2 := hr₂_ball ((Metric.ball_subset_ball (min_le_right _ _)) hx)
        simp only [mem_ofPred_eq] at h2
        have hg_neg : g x < 0 := by linarith [(abs_lt.1 h2).2, abs_of_neg hlt]
        exact mul_nonpos_of_nonneg_of_nonpos b.nonneg hg_neg.le
      · have hb0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
          b.zero_of_le_dist (not_lt.1 (by simpa [Metric.mem_ball, dist_comm] using hx))
        simp [hb0]
    have hcont_prod : Continuous (fun x ↦ -(φ x * g x)) := (φ.continuous.mul hg_cont).neg
    have hint_neg : IntegrableOn (fun x ↦ -(φ x * g x)) Ω volume :=
      (hcont_prod.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right.neg).integrableOn
    have hae0 : (fun x ↦ -(φ x * g x)) =ᵐ[volume.restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x ↦ neg_nonneg.2 (hneg_on x)) hint_neg).1
        (by rw [integral_neg, h0, neg_zero])
    have haeU := ae_restrict_of_ae_restrict_of_subset hU_sub hae0
    obtain ⟨x, hx0, hxU⟩ := (haeU.and (ae_restrict_mem Metric.isOpen_ball.measurableSet)).exists
    have hb1 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 1 :=
      b.one_of_mem_closedBall (Metric.ball_subset_closedBall hxU)
    have hx_ball : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (by linarith) hxU
    have h2 := hr₂_ball ((Metric.ball_subset_ball (min_le_right _ _)) hx_ball)
    simp only [mem_ofPred_eq] at h2
    have hg_neg : g x < 0 := by linarith [(abs_lt.1 h2).2, abs_of_neg hlt]
    dsimp only [Pi.zero_apply] at hx0
    rw [hb1, one_mul] at hx0
    linarith
  · have hpos_on : ∀ x, 0 ≤ φ x * g x := fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ r
      · have h2 := hr₂_ball ((Metric.ball_subset_ball (min_le_right _ _)) hx)
        simp only [mem_ofPred_eq] at h2
        have hg_pos : 0 < g x := by linarith [(abs_lt.1 h2).1, abs_of_pos hgt]
        exact mul_nonneg b.nonneg hg_pos.le
      · have hb0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
          b.zero_of_le_dist (not_lt.1 (by simpa [Metric.mem_ball, dist_comm] using hx))
        simp [hb0]
    have hcont_prod : Continuous (fun x ↦ φ x * g x) := φ.continuous.mul hg_cont
    have hint_pos : IntegrableOn (fun x ↦ φ x * g x) Ω volume :=
      (hcont_prod.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right).integrableOn
    have hae0 : (fun x ↦ φ x * g x) =ᵐ[volume.restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x ↦ hpos_on x) hint_pos).1 h0
    have haeU := ae_restrict_of_ae_restrict_of_subset hU_sub hae0
    obtain ⟨x, hx0, hxU⟩ := (haeU.and (ae_restrict_mem Metric.isOpen_ball.measurableSet)).exists
    have hb1 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 1 :=
      b.one_of_mem_closedBall (Metric.ball_subset_closedBall hxU)
    have hx_ball : x ∈ Metric.ball x₀ r := Metric.ball_subset_ball (by linarith) hxU
    have h2 := hr₂_ball ((Metric.ball_subset_ball (min_le_right _ _)) hx_ball)
    simp only [mem_ofPred_eq] at h2
    have hg_pos : 0 < g x := by linarith [(abs_lt.1 h2).1, abs_of_pos hgt]
    dsimp only [Pi.zero_apply] at hx0
    rw [hb1, one_mul] at hx0
    linarith

private lemma contDiff_finset_sum_univ {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} (g : ι → E → F) (hg : ∀ i, ContDiff ℝ n (g i)) :
    ContDiff ℝ n (fun x ↦ ∑ i : ι, g i x) := by
  classical
  have hgen : ∀ s : Finset ι, ContDiff ℝ n (fun x ↦ ∑ i ∈ s, g i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
        simpa only [Finset.sum_insert ha] using (hg a).add ih
  exact hgen Finset.univ

private lemma contDiff_fderiv_gradMatrix_single {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu₂_cd : ContDiff ℝ 2 u₂)
    (j : Fin 2) (k : Fin N) :
    ContDiff ℝ 1 (fun x ↦ fderiv ℝ f (gradMatrix u₂ x) (Matrix.single j k 1)) := by
  have hfd_u₂ : ContDiff ℝ 1 (fderiv ℝ u₂) :=
    hu₂_cd.fderiv_right (m := 1) (by norm_num)
  have hgm_cd : ContDiff ℝ 1 (gradMatrix u₂) := by
    have hgm_eq : gradMatrix u₂ = fun x ↦
        ∑ j₀ : Fin 2, ∑ k₀ : Fin N,
          (fderiv ℝ u₂ x (EuclideanSpace.single j₀ (1 : ℝ)) k₀) • Matrix.single j₀ k₀ (1 : ℝ) := by
      ext x j₁ k₁
      fin_cases j₁ <;> simp [gradMatrix_apply, Matrix.sum_apply, Matrix.single_apply]
    rw [hgm_eq]
    refine contDiff_finset_sum_univ _ fun j₀ ↦ contDiff_finset_sum_univ _ fun k₀ ↦ ?_
    have h1 : ContDiff ℝ 1 (fun x ↦ fderiv ℝ u₂ x (EuclideanSpace.single j₀ (1 : ℝ))) :=
      hfd_u₂.clm_apply contDiff_const
    exact ((EuclideanSpace.proj k₀ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.comp h1).smul
      contDiff_const
  have hfd_f : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.contDiff.fderiv_right (m := 1) (by norm_num)
  exact (hfd_f.comp hgm_cd).clm_apply contDiff_const

/-- Pointwise divergence equation `div (Df(∇u₂)) = 0` for a `C²` entire local minimizer `u₂`. -/
theorem div_fderiv_gradMatrix_eq_zero {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu₂_cd : ContDiff ℝ 2 u₂) (hu₂_min : IsEntireLocalMinimizer f u₂)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (k : Fin N) :
    ∑ j : Fin 2,
      lineDeriv ℝ (fun x ↦ fderiv ℝ f (gradMatrix u₂ x) (Matrix.single j k 1)) x₀
        (EuclideanSpace.single j 1) = 0 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball x₀ 1, Metric.isOpen_ball⟩
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j x ↦
    fderiv ℝ f (gradMatrix u₂ x) (Matrix.single j k 1)
  have hF_cd : ∀ j : Fin 2, ContDiff ℝ 1 (F j) :=
    fun j ↦ contDiff_fderiv_gradMatrix_single hu₂_cd j k
  have hdiv_cont : Continuous (fun x ↦ ∑ j : Fin 2,
      lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) := by
    have hterm : ∀ j : Fin 2,
        Continuous (fun x ↦ lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) := by
      intro j
      have heq : (fun x ↦ lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) =
          fun x ↦ fderiv ℝ (F j) x (EuclideanSpace.single j 1) :=
        funext fun x ↦ ((hF_cd j).differentiable one_ne_zero x).lineDeriv_eq_fderiv
      rw [heq]
      exact ((hF_cd j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsum_fn : (fun x ↦ ∑ j : Fin 2, lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) =
        (fun x ↦ lineDeriv ℝ (F 0) x (EuclideanSpace.single 0 1)) +
          fun x ↦ lineDeriv ℝ (F 1) x (EuclideanSpace.single 1 1) :=
      funext fun x ↦ Fin.sum_univ_two _
    rw [hsum_fn]
    exact (hterm 0).add (hterm 1)
  have hx₀_mem : x₀ ∈ Ω := Metric.mem_ball_self zero_lt_one
  refine eq_zero_on_of_forall_testFunction_inf_integral_eq_zero hdiv_cont (fun φ ↦ ?_) x₀ hx₀_mem
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ φ x • EuclideanSpace.single k (1 : ℝ)
  have hψ_cd : ContDiff ℝ 2 ψ := (φ.contDiff.of_le (by simp)).smul contDiff_const
  have hψ_supp : HasCompactSupport ψ := φ.hasCompactSupport.smul_right
  have hψ_sub : tsupport ψ ⊆ Ω :=
    (tsupport_smul_subset_left (⇑φ) (fun _ ↦ EuclideanSpace.single k (1 : ℝ))).trans
      φ.tsupport_subset
  have hel := eulerLagrange_contDiff hu₂_cd hu₂_min Metric.isBounded_ball hψ_cd hψ_supp hψ_sub
  have hgm_ψ : ∀ x, gradMatrix ψ x =
      ∑ j : Fin 2, lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) • Matrix.single j k 1 := by
    intro x
    ext j₀ k₀
    have hdφ : DifferentiableAt ℝ (⇑φ) x := (φ.contDiff.differentiable (by simp)) x
    have hfd : fderiv ℝ ψ x =
        (fderiv ℝ (⇑φ) x).smulRight (EuclideanSpace.single k (1 : ℝ)) :=
      (hdφ.hasFDerivAt.smul_const (EuclideanSpace.single k (1 : ℝ))).fderiv
    rw [gradMatrix_apply, hfd, ContinuousLinearMap.smulRight_apply]
    simp_rw [hdφ.lineDeriv_eq_fderiv]
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hk : k₀ = k
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  have hel_sum : (∫ x in Ω, ∑ j : Fin 2,
      lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) * F j x) = 0 := by
    rw [← hel]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [hgm_ψ x, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hibp : ∀ j : Fin 2,
      (∫ x in Ω, lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) * F j x) +
        (∫ x in Ω, φ x * lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) = 0 := by
    intro j
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ φ x * F j x
    have hg_cd : ContDiff ℝ 1 g := (φ.contDiff.of_le (by simp)).mul (hF_cd j)
    have hg_supp : HasCompactSupport g := φ.hasCompactSupport.mul_right
    have h0 := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
      hg_cd hg_supp (EuclideanSpace.single j (1 : ℝ))
    have hset : ∫ x in Ω, fderiv ℝ g x (EuclideanSpace.single j 1) = 0 := by
      have heq : ∫ x in Ω, fderiv ℝ g x (EuclideanSpace.single j 1) =
          ∫ x, fderiv ℝ g x (EuclideanSpace.single j 1) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hx (φ.tsupport_subset hm)
        have hg_ev : g =ᶠ[𝓝 x] 0 := hev.mono fun y hy ↦ by simp [g, hy]
        rw [hg_ev.fderiv_eq, fderiv_zero]; simp
      exact heq.trans h0
    have hdφ : Continuous (fun x ↦ lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) := by
      have heq : (fun x ↦ lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) =
          fun x ↦ fderiv ℝ (⇑φ) x (EuclideanSpace.single j 1) :=
        funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      rw [heq]; exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdF : Continuous (fun x ↦ lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) := by
      have heq : (fun x ↦ lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) =
          fun x ↦ fderiv ℝ (F j) x (EuclideanSpace.single j 1) :=
        funext fun x ↦ ((hF_cd j).differentiable one_ne_zero x).lineDeriv_eq_fderiv
      rw [heq]; exact ((hF_cd j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hint1 : IntegrableOn
        (fun x ↦ lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) * F j x) Ω volume :=
      ((hdφ.mul (hF_cd j).continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ 1)).mono_set Metric.ball_subset_closedBall
    have hint2 : IntegrableOn
        (fun x ↦ φ x * lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) Ω volume :=
      ((φ.continuous.mul hdF).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ 1)).mono_set Metric.ball_subset_closedBall
    rw [← integral_add hint1 hint2, ← hset]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    have hd1 : DifferentiableAt ℝ (⇑φ) x := (φ.contDiff.differentiable (by simp)) x
    have hd2 : DifferentiableAt ℝ (F j) x := ((hF_cd j).differentiable one_ne_zero) x
    have hg_eq : g = ⇑φ * F j := rfl
    rw [hg_eq, (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hd1.lineDeriv_eq_fderiv, hd2.lineDeriv_eq_fderiv]
    ring
  have hint_sum1 : (∫ x in Ω, ∑ j : Fin 2,
      lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) * F j x) =
      ∑ j : Fin 2, ∫ x in Ω, lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) * F j x := by
    refine integral_finset_sum_univ _ fun j ↦ ?_
    have hdφ : Continuous (fun x ↦ lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) := by
      have heq : (fun x ↦ lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) =
          fun x ↦ fderiv ℝ (⇑φ) x (EuclideanSpace.single j 1) :=
        funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      rw [heq]; exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((hdφ.mul (hF_cd j).continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ 1)).mono_set Metric.ball_subset_closedBall
  have hint_sum2 : (∫ x in Ω, φ x * ∑ j : Fin 2,
      lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) =
      ∑ j : Fin 2, ∫ x in Ω, φ x * lineDeriv ℝ (F j) x (EuclideanSpace.single j 1) := by
    have hmul : (fun x ↦ φ x * ∑ j : Fin 2, lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) =
        fun x ↦ ∑ j : Fin 2, φ x * lineDeriv ℝ (F j) x (EuclideanSpace.single j 1) := by
      ext x; rw [Finset.mul_sum]
    rw [hmul]
    refine integral_finset_sum_univ _ fun j ↦ ?_
    have hdF : Continuous (fun x ↦ lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) := by
      have heq : (fun x ↦ lineDeriv ℝ (F j) x (EuclideanSpace.single j 1)) =
          fun x ↦ fderiv ℝ (F j) x (EuclideanSpace.single j 1) :=
        funext fun x ↦ ((hF_cd j).differentiable one_ne_zero x).lineDeriv_eq_fderiv
      rw [heq]; exact ((hF_cd j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((φ.continuous.mul hdF).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ 1)).mono_set Metric.ball_subset_closedBall
  have hsum_all := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ ↦ hibp j
  rw [Finset.sum_add_distrib, Finset.sum_const_zero, ← hint_sum1, hel_sum, zero_add,
    ← hint_sum2] at hsum_all
  exact hsum_all

private lemma bv_gauss_green_gradMatrix_entry {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu₁ : MemBVLoc u₁)
    {u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu₂_cd : ContDiff ℝ 2 u₂)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ Ω)
    (j : Fin 2) (k : Fin N) :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ fderiv ℝ f (gradMatrix u₂ x) (Matrix.single j k 1)
    (∫ x in Ω, u₁ x k * lineDeriv ℝ η x (EuclideanSpace.single j 1) * F x) +
    (∫ x in Ω, u₁ x k * η x * lineDeriv ℝ F x (EuclideanSpace.single j 1)) +
    ((∫ x in Ω, η x * F x * acGrad Ω u₁ x j k) +
      ∫ x : Ω, η x.1 * F x.1 * singularPolar Ω u₁ x j k ∂(singularGradVar Ω u₁)) = 0 := by
  intro F
  have hu₁_bv := hu₁ Ω hΩ
  obtain ⟨hu₁_int, hdist⟩ :=
    MeasureTheory.hasDistributionalDeriv_def.1 hu₁_bv.hasDistributionalDeriv
  have hF_cd : ContDiff ℝ 1 F := contDiff_fderiv_gradMatrix_single hu₂_cd j k
  have hsupp_ld_η : HasCompactSupport (fun x ↦ lineDeriv ℝ η x (EuclideanSpace.single j 1)) := by
    have heq : (fun x ↦ lineDeriv ℝ η x (EuclideanSpace.single j 1)) =
        (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) ∘ fderiv ℝ η :=
      funext fun x ↦ (hη_cd.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    rw [heq]
    exact (hη_supp.fderiv ℝ).comp_left (zero_apply _)
  let φ : TestFunction Ω ℝ 1 :=
    { toFun := fun x ↦ η x * F x,
      contDiff' := hη_cd.mul hF_cd,
      hasCompactSupport' := hη_supp.mul_right,
      tsupport_subset' :=
        (tsupport_mul_subset_left (f := η) (g := F)).trans hη_sub }
  have h0 := hdist φ k j
  have huk_int : IntegrableOn (fun x ↦ u₁ x k) Ω volume :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).integrable_comp hu₁_int
  have hld_η_cont : Continuous (fun x ↦ lineDeriv ℝ η x (EuclideanSpace.single j 1)) := by
    have heq : (fun x ↦ lineDeriv ℝ η x (EuclideanSpace.single j 1)) =
        fun x ↦ fderiv ℝ η x (EuclideanSpace.single j 1) :=
      funext fun x ↦ (hη_cd.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    rw [heq]; exact (hη_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hld_F_cont : Continuous (fun x ↦ lineDeriv ℝ F x (EuclideanSpace.single j 1)) := by
    have heq : (fun x ↦ lineDeriv ℝ F x (EuclideanSpace.single j 1)) =
        fun x ↦ fderiv ℝ F x (EuclideanSpace.single j 1) :=
      funext fun x ↦ (hF_cd.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    rw [heq]; exact (hF_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C1, hC1⟩ := (hld_η_cont.mul hF_cd.continuous).bounded_above_of_compact_support
    hsupp_ld_η.mul_right
  obtain ⟨C2, hC2⟩ := (hη_cd.continuous.mul hld_F_cont).bounded_above_of_compact_support
    hη_supp.mul_right
  have hint_a : IntegrableOn
      (fun x ↦ u₁ x k * lineDeriv ℝ η x (EuclideanSpace.single j 1) * F x) Ω volume := by
    refine (huk_int.bdd_mul (hld_η_cont.mul hF_cd.continuous).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hC1 x)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.mul_apply]; ring
  have hint_b : IntegrableOn
      (fun x ↦ u₁ x k * η x * lineDeriv ℝ F x (EuclideanSpace.single j 1)) Ω volume := by
    refine (huk_int.bdd_mul (hη_cd.continuous.mul hld_F_cont).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hC2 x)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.mul_apply]; ring
  have hterm1 : (∫ x in Ω, u₁ x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) =
      (∫ x in Ω, u₁ x k * lineDeriv ℝ η x (EuclideanSpace.single j 1) * F x) +
        ∫ x in Ω, u₁ x k * η x * lineDeriv ℝ F x (EuclideanSpace.single j 1) := by
    rw [← integral_add hint_a hint_b]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    have hd1 : DifferentiableAt ℝ η x := (hη_cd.differentiable one_ne_zero) x
    have hd2 : DifferentiableAt ℝ F x := (hF_cd.differentiable one_ne_zero) x
    have hld : lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) =
        lineDeriv ℝ η x (EuclideanSpace.single j 1) * F x +
          η x * lineDeriv ℝ F x (EuclideanSpace.single j 1) := by
      change lineDeriv ℝ (fun y ↦ η y * F y) x (EuclideanSpace.single j 1) = _
      have hfn : (fun y ↦ η y * F y) = η * F := rfl
      rw [hfn, (hd1.hasFDerivAt.mul hd2.hasFDerivAt).differentiableAt.lineDeriv_eq_fderiv,
        (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv,
        hd1.lineDeriv_eq_fderiv, hd2.lineDeriv_eq_fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hld]; ring
  have hgm_entry : (MeasureTheory.distributionalDeriv Ω u₁).matrixEntry k j =
      (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u₁ x.1 j k) +
        (singularGradVar Ω u₁).withDensityᵥ (fun x : Ω ↦ singularPolar Ω u₁ x j k) := by
    have hgm : (MeasureTheory.distributionalDeriv Ω u₁).matrixEntry k j =
        (gradMeasure Ω u₁).matrixEntry j k := by
      rw [gradMeasure_def, VectorMeasure.matrixEntry_matrixTranspose]
    rw [hgm, gradMeasure_eq_add Ω u₁, VectorMeasure.matrixEntry_add,
      singularGrad_eq_withDensityᵥ Ω u₁]
    congr 1
    · exact VectorMeasure.matrixEntry_withDensityᵥ
        (integrable_coe_volumeΩ' (integrableOn_acGrad Ω u₁)) j k
    · exact VectorMeasure.matrixEntry_withDensityᵥ (integrable_singularPolar Ω u₁) j k
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hφ_bdd : ∀ x : Ω, |φ x.1| ≤ Cφ := fun x ↦ hCφ x.1
  have hφ_meas : StronglyMeasurable (fun x : Ω ↦ φ x.1) :=
    (φ.continuous.comp continuous_subtype_val).stronglyMeasurable
  have hac_jk_int :
      Integrable (fun x : Ω ↦ acGrad Ω u₁ x.1 j k) (MeasureTheory.volumeΩ Ω) := by
    have h1 : IntegrableOn (fun x ↦ acGrad Ω u₁ x j k) Ω volume :=
      (integrableOn_acGrad Ω u₁).norm.mono'
        ((measurable_pi_iff.1 ((measurable_pi_iff.1
          (measurable_acGrad Ω u₁)) j) k).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm (acGrad Ω u₁ x) j k)
    have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
    rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ Ω] at h1
    exact hincl.integrable_map_iff.1 h1
  have hsing_jk_int :
      Integrable (fun x : Ω ↦ singularPolar Ω u₁ x j k) (singularGradVar Ω u₁) :=
    (integrable_singularPolar Ω u₁).norm.mono'
      ((measurable_pi_iff.1 ((measurable_pi_iff.1
        (measurable_singularPolar Ω u₁)) j) k).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm (singularPolar Ω u₁ x) j k)
  have hvm_int1 : ((MeasureTheory.volumeΩ Ω).withDensityᵥ
      (fun x : Ω ↦ acGrad Ω u₁ x.1 j k)).Integrable (fun x : Ω ↦ φ x.1) := by
    have : IsFiniteMeasure ((MeasureTheory.volumeΩ Ω).withDensity
        fun x : Ω ↦ ‖acGrad Ω u₁ x.1 j k‖ₑ) :=
      isFiniteMeasure_withDensity hac_jk_int.2.ne
    rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ hac_jk_int]
    exact Integrable.of_bound hφ_meas.aestronglyMeasurable Cφ
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hφ_bdd x)
  have hvm_int2 : ((singularGradVar Ω u₁).withDensityᵥ
      (fun x : Ω ↦ singularPolar Ω u₁ x j k)).Integrable (fun x : Ω ↦ φ x.1) := by
    have : IsFiniteMeasure ((singularGradVar Ω u₁).withDensity
        fun x : Ω ↦ ‖singularPolar Ω u₁ x j k‖ₑ) :=
      isFiniteMeasure_withDensity hsing_jk_int.2.ne
    rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ hsing_jk_int]
    exact Integrable.of_bound hφ_meas.aestronglyMeasurable Cφ
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hφ_bdd x)
  have hterm2 :
      (∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ;
        (MeasureTheory.distributionalDeriv Ω u₁).matrixEntry k j]) =
      (∫ x in Ω, η x * F x * acGrad Ω u₁ x j k) +
        ∫ x : Ω, η x.1 * F x.1 * singularPolar Ω u₁ x j k ∂(singularGradVar Ω u₁) := by
    have hadd := VectorMeasure.integral_add_vectorMeasure (B := ContinuousLinearMap.mul ℝ ℝ)
      hvm_int1 hvm_int2
    rw [hgm_entry, hadd,
      VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.mul ℝ ℝ) hac_jk_int hvm_int1,
      VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.mul ℝ ℝ) hsing_jk_int hvm_int2]
    simp only [ContinuousLinearMap.mul_apply', φ, TestFunction.coe_mk]
    have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
    rw [← MeasureTheory.map_subtype_val_volumeΩ Ω, hincl.integral_map]
  rw [hterm1, hterm2] at h0
  linarith

/-- `BV` Gauss–Green pairing for `u₁ ∈ BV_loc(ℝ², ℝᴺ)` against `η Df(∇u₂)` when `u₂ ∈ C²` is an
entire local minimizer (see Giusti [2], Theorem 2.10, used in Equation `(2.14)` of
Bildhauer–Fuchs). -/
theorem bv_gauss_green_gradMatrix {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu₁ : MemBVLoc u₁)
    {u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu₂_cd : ContDiff ℝ 2 u₂) (hu₂_min : IsEntireLocalMinimizer f u₂)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη_cd : ContDiff ℝ 1 η)
    (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ Ω) :
    (∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x) (outerProd (scalarGrad η x) (u₁ x))) +
      (∫ x in Ω, η x * fderiv ℝ f (gradMatrix u₂ x) (acGrad Ω u₁ x)) +
      ∫ x : Ω, η x.1 * fderiv ℝ f (gradMatrix u₂ x.1) (singularPolar Ω u₁ x)
        ∂(singularGradVar Ω u₁) = 0 := by
  have hu₁_bv := hu₁ Ω hΩ
  obtain ⟨hu₁_int, _⟩ := MeasureTheory.hasDistributionalDeriv_def.1 hu₁_bv.hasDistributionalDeriv
  let F : Fin 2 → Fin N → EuclideanSpace ℝ (Fin 2) → ℝ := fun j k x ↦
    fderiv ℝ f (gradMatrix u₂ x) (Matrix.single j k 1)
  have hF_cd : ∀ j k, ContDiff ℝ 1 (F j k) :=
    fun j k ↦ contDiff_fderiv_gradMatrix_single hu₂_cd j k
  have hsupp_ld_η : ∀ j : Fin 2,
      HasCompactSupport (fun x ↦ lineDeriv ℝ η x (EuclideanSpace.single j 1)) := by
    intro j
    have heq : (fun x ↦ lineDeriv ℝ η x (EuclideanSpace.single j 1)) =
        (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) ∘ fderiv ℝ η :=
      funext fun x ↦ (hη_cd.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    rw [heq]
    exact (hη_supp.fderiv ℝ).comp_left (zero_apply _)
  have hsum_all : ∑ j : Fin 2, ∑ k : Fin N,
      ((∫ x in Ω, u₁ x k * lineDeriv ℝ η x (EuclideanSpace.single j 1) * F j k x) +
      (∫ x in Ω, u₁ x k * η x * lineDeriv ℝ (F j k) x (EuclideanSpace.single j 1)) +
      ((∫ x in Ω, η x * F j k x * acGrad Ω u₁ x j k) +
        ∫ x : Ω, η x.1 * F j k x.1 * singularPolar Ω u₁ x j k ∂(singularGradVar Ω u₁))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦
      bv_gauss_green_gradMatrix_entry hu₁ hu₂_cd hΩ hη_cd hη_supp hη_sub j k
  have hlin_decomp : ∀ (L : Matrix (Fin 2) (Fin N) ℝ →L[ℝ] ℝ)
      (M : Matrix (Fin 2) (Fin N) ℝ),
      L M = ∑ j : Fin 2, ∑ k : Fin N, M j k * L (Matrix.single j k 1) := by
    intro L M
    have hM : M = ∑ j : Fin 2, ∑ k : Fin N, M j k • Matrix.single j k (1 : ℝ) := by
      ext j₀ k₀
      fin_cases j₀ <;> simp [Matrix.sum_apply, Matrix.single_apply]
    conv_lhs => rw [hM]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have htermA : (∑ j : Fin 2, ∑ k : Fin N,
      ∫ x in Ω, u₁ x k * lineDeriv ℝ η x (EuclideanSpace.single j 1) * F j k x) =
      ∫ x in Ω, fderiv ℝ f (gradMatrix u₂ x) (outerProd (scalarGrad η x) (u₁ x)) := by
    have hint_jk : ∀ (j : Fin 2) (k : Fin N), IntegrableOn
        (fun x ↦ u₁ x k * lineDeriv ℝ η x (EuclideanSpace.single j 1) * F j k x) Ω volume := by
      intro j k
      have huk_int : IntegrableOn (fun x ↦ u₁ x k) Ω volume :=
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).integrable_comp hu₁_int
      have hld_η_cont : Continuous (fun x ↦ lineDeriv ℝ η x (EuclideanSpace.single j 1)) := by
        have heq : (fun x ↦ lineDeriv ℝ η x (EuclideanSpace.single j 1)) =
            fun x ↦ fderiv ℝ η x (EuclideanSpace.single j 1) :=
          funext fun x ↦ (hη_cd.differentiable one_ne_zero x).lineDeriv_eq_fderiv
        rw [heq]; exact (hη_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
      obtain ⟨C1, hC1⟩ :=
        (hld_η_cont.mul (hF_cd j k).continuous).bounded_above_of_compact_support
          (hsupp_ld_η j).mul_right
      refine (huk_int.bdd_mul (hld_η_cont.mul (hF_cd j k).continuous).aestronglyMeasurable
        (ae_of_all _ fun x ↦ hC1 x)).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.mul_apply]; ring
    simp_rw [← integral_finset_sum_univ _ fun k ↦ hint_jk _ k]
    rw [← integral_finset_sum_univ _ fun j ↦
      integrable_finset_sum_univ_of_forall _ fun k ↦ hint_jk j k]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [hlin_decomp]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [outerProd_apply, scalarGrad_apply, F]
    ring
  have htermB : (∑ j : Fin 2, ∑ k : Fin N,
      ∫ x in Ω, u₁ x k * η x * lineDeriv ℝ (F j k) x (EuclideanSpace.single j 1)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hint_jk : ∀ j : Fin 2, IntegrableOn
        (fun x ↦ u₁ x k * η x * lineDeriv ℝ (F j k) x (EuclideanSpace.single j 1)) Ω volume := by
      intro j
      have huk_int : IntegrableOn (fun x ↦ u₁ x k) Ω volume :=
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).integrable_comp hu₁_int
      have hld_F_cont :
          Continuous (fun x ↦ lineDeriv ℝ (F j k) x (EuclideanSpace.single j 1)) := by
        have heq : (fun x ↦ lineDeriv ℝ (F j k) x (EuclideanSpace.single j 1)) =
            fun x ↦ fderiv ℝ (F j k) x (EuclideanSpace.single j 1) :=
          funext fun x ↦ ((hF_cd j k).differentiable one_ne_zero x).lineDeriv_eq_fderiv
        rw [heq]; exact ((hF_cd j k).continuous_fderiv one_ne_zero).clm_apply continuous_const
      obtain ⟨C2, hC2⟩ := (hη_cd.continuous.mul hld_F_cont).bounded_above_of_compact_support
        hη_supp.mul_right
      refine (huk_int.bdd_mul (hη_cd.continuous.mul hld_F_cont).aestronglyMeasurable
        (ae_of_all _ fun x ↦ hC2 x)).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.mul_apply]; ring
    rw [← integral_finset_sum_univ _ hint_jk]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    have hfac : (∑ j : Fin 2, u₁ x k * η x * lineDeriv ℝ (F j k) x (EuclideanSpace.single j 1)) =
        u₁ x k * η x * ∑ j : Fin 2, lineDeriv ℝ (F j k) x (EuclideanSpace.single j 1) := by
      rw [Finset.mul_sum]
    have hdiv0 : ∑ j : Fin 2, lineDeriv ℝ (F j k) x (EuclideanSpace.single j 1) = 0 :=
      div_fderiv_gradMatrix_eq_zero hu₂_cd hu₂_min x k
    rw [hfac, hdiv0, mul_zero]
  have htermC : (∑ j : Fin 2, ∑ k : Fin N,
      ∫ x in Ω, η x * F j k x * acGrad Ω u₁ x j k) =
      ∫ x in Ω, η x * fderiv ℝ f (gradMatrix u₂ x) (acGrad Ω u₁ x) := by
    have hint_jk : ∀ (j : Fin 2) (k : Fin N), IntegrableOn
        (fun x ↦ η x * F j k x * acGrad Ω u₁ x j k) Ω volume := by
      intro j k
      obtain ⟨Cjk, hCjk⟩ :=
        (hη_cd.continuous.mul (hF_cd j k).continuous).bounded_above_of_compact_support
          hη_supp.mul_right
      have hac_jk : IntegrableOn (fun x ↦ acGrad Ω u₁ x j k) Ω volume :=
        (integrableOn_acGrad Ω u₁).norm.mono'
          ((measurable_pi_iff.1 ((measurable_pi_iff.1
            (measurable_acGrad Ω u₁)) j) k).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm (acGrad Ω u₁ x) j k)
      refine (hac_jk.bdd_mul (hη_cd.continuous.mul (hF_cd j k).continuous).aestronglyMeasurable
        (ae_of_all _ fun x ↦ hCjk x)).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.mul_apply]
    simp_rw [← integral_finset_sum_univ _ fun k ↦ hint_jk _ k]
    rw [← integral_finset_sum_univ _ fun j ↦
      integrable_finset_sum_univ_of_forall _ fun k ↦ hint_jk j k]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [hlin_decomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [F]; ring
  have htermD : (∑ j : Fin 2, ∑ k : Fin N,
      ∫ x : Ω, η x.1 * F j k x.1 * singularPolar Ω u₁ x j k ∂(singularGradVar Ω u₁)) =
      ∫ x : Ω, η x.1 * fderiv ℝ f (gradMatrix u₂ x.1) (singularPolar Ω u₁ x)
        ∂(singularGradVar Ω u₁) := by
    have hint_jk : ∀ (j : Fin 2) (k : Fin N), Integrable
        (fun x : Ω ↦ η x.1 * F j k x.1 * singularPolar Ω u₁ x j k) (singularGradVar Ω u₁) := by
      intro j k
      obtain ⟨Cjk, hCjk⟩ :=
        (hη_cd.continuous.mul (hF_cd j k).continuous).bounded_above_of_compact_support
          hη_supp.mul_right
      have hsing_jk :
          Integrable (fun x : Ω ↦ singularPolar Ω u₁ x j k) (singularGradVar Ω u₁) :=
        (integrable_singularPolar Ω u₁).norm.mono'
          ((measurable_pi_iff.1 ((measurable_pi_iff.1
            (measurable_singularPolar Ω u₁)) j) k).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm (singularPolar Ω u₁ x) j k)
      refine (hsing_jk.bdd_mul
        ((hη_cd.continuous.mul
          (hF_cd j k).continuous).comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun x ↦ hCjk x.1)).congr (ae_of_all _ fun x ↦ ?_)
      simp only [Function.comp_apply, Pi.mul_apply]
    simp_rw [← integral_finset_sum_univ _ fun k ↦ hint_jk _ k]
    rw [← integral_finset_sum_univ _ fun j ↦
      integrable_finset_sum_univ_of_forall _ fun k ↦ hint_jk j k]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hlin_decomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [F]; ring
  simp only [Finset.sum_add_distrib] at hsum_all
  rw [htermA, htermB, htermC, htermD] at hsum_all
  linarith

/-- Product rule for the classical Jacobian `gradMatrix (η • u₂)`. -/
theorem gradMatrix_smul_cutoff {N : ℕ}
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    {u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)} (hu₂ : ContDiff ℝ 2 u₂)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradMatrix (fun y ↦ η y • u₂ y) x =
      η x • gradMatrix u₂ x + outerProd (scalarGrad η x) (u₂ x) := by
  ext j k
  have hdη : DifferentiableAt ℝ η x := (hη.differentiable one_ne_zero) x
  have hdu₂ : DifferentiableAt ℝ u₂ x := (hu₂.differentiable two_ne_zero) x
  have hm := hdη.hasFDerivAt.smul hdu₂.hasFDerivAt
  have hfun : (fun y ↦ η y • u₂ y) = η • u₂ := rfl
  rw [gradMatrix_apply, hfun, hm.fderiv, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    Matrix.add_apply, Matrix.smul_apply, outerProd_apply, scalarGrad_apply,
    gradMatrix_apply, hdη.lineDeriv_eq_fderiv]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma singularGrad_withDensity_one {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)) :
    singularGrad Ω u =
      (singularGrad Ω u).withDensity (fun _ : Ω ↦ (1 : ℝ)) (ContinuousLinearMap.lsmul ℝ ℝ) := by
  have hpol := integrable_singularPolar Ω u
  have h1_int : (singularGrad Ω u).Integrable (fun _ : Ω ↦ (1 : ℝ)) := by
    rw [VectorMeasure.Integrable, ← singularGradVar_def]
    exact integrable_const (1 : ℝ)
  refine VectorMeasure.ext fun s hs ↦ ?_
  rw [singularGrad_eq_withDensityᵥ Ω u, VectorMeasure.withDensity_apply,
    withDensityᵥ_apply hpol hs, VectorMeasure.restrict_withDensityᵥ hpol hs,
    VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.lsmul ℝ ℝ) hpol.restrict]
  · simp only [ContinuousLinearMap.lsmul_apply, one_smul]
  · have : IsFiniteMeasure (((singularGradVar Ω u).restrict s).withDensity
        fun x ↦ ‖singularPolar Ω u x‖ₑ) :=
      isFiniteMeasure_withDensity hpol.restrict.2.ne
    rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ hpol.restrict]
    exact integrable_const (1 : ℝ)
  · rwa [← singularGrad_eq_withDensityᵥ Ω u]

/-- Weak Euler–Lagrange equation tested against smooth compactly supported variations `ψ ∈ C²_c(Ω)`
for a general `BV_loc` entire local minimizer `u₁`. -/
theorem eulerLagrange_nonSmooth_test {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu₁ : IsEntireLocalMinimizer f u₁)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ω) :
    ∫ x in Ω, fderiv ℝ f (acGrad Ω u₁ x) (gradMatrix ψ x) = 0 := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 R :=
    hR.trans Metric.ball_subset_closedBall
  have hge : ∀ ψ' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 2 ψ' → HasCompactSupport ψ' → tsupport ψ' ⊆ Ω →
      0 ≤ ∫ x in Ω, fderiv ℝ f (acGrad Ω u₁ x) (gradMatrix ψ' x) := by
    intro ψ' hψ'_cd hψ'_supp hψ'_sub
    have hgm'_int : IntegrableOn (gradMatrix ψ') Ω volume :=
      ((continuous_gradMatrix hψ'_cd).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set hsub
    have hnonneg : ∀ ε : ℝ, 0 < ε →
        0 ≤ (∫ x in Ω, f (acGrad Ω u₁ x + ε • gradMatrix ψ' x) - f (acGrad Ω u₁ x)) / ε := by
      intro ε hε
      let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := fun x ↦ u₁ x + ε • ψ' x
      have hv_bv : MemBVLoc v := hu₁.memBVLoc.add ((memBVLoc_of_contDiff hψ'_cd).smul ε)
      have hmin := ((isEntireLocalMinimizer_iff_isBounded (f := f) u₁).1 hu₁).2 Ω hΩ v hv_bv
        (tsupport ψ') hψ'_supp.isCompact hψ'_sub fun x hx ↦ by
          have h0 : ψ' x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [v, h0]
      have hgrad_v : gradMeasure Ω v =
          (MeasureTheory.volumeΩ Ω).withDensityᵥ
            (fun x : Ω ↦ acGrad Ω u₁ x.1 + ε • gradMatrix ψ' x.1) +
            (singularGrad Ω u₁).withDensity (fun _ : Ω ↦ (1 : ℝ))
              (ContinuousLinearMap.lsmul ℝ ℝ) := by
        have hv_eq : v = u₁ + ε • ψ' := rfl
        have h1 : gradMeasure Ω v = gradMeasure Ω u₁ + ε • gradMeasure Ω ψ' := by
          have hgm_ψ' := gradMeasure_of_contDiff hψ'_cd hΩ
          rw [gradMeasure_def, gradMeasure_def, gradMeasure_def, hv_eq,
            MeasureTheory.distributionalDeriv_eq
              ((hu₁.memBVLoc Ω hΩ).hasDistributionalDeriv.add
                ((hasDistributionalDeriv_of_contDiff hψ'_cd hΩ).smul ε))]
          ext s hs j k
          have hjk := congrFun (congrFun
            (congrArg (fun m : VectorMeasure Ω (Matrix (Fin 2) (Fin N) ℝ) ↦ m s) hgm_ψ') j) k
          rw [gradMeasure_def, VectorMeasure.matrixTranspose_apply, Matrix.transpose_apply] at hjk
          simp [VectorMeasure.matrixTranspose_apply, hjk]
        have hF1 : Integrable (fun x : Ω ↦ acGrad Ω u₁ x.1) (MeasureTheory.volumeΩ Ω) :=
          integrable_coe_volumeΩ' (integrableOn_acGrad Ω u₁)
        have hF2 : Integrable (fun x : Ω ↦ gradMatrix ψ' x.1) (MeasureTheory.volumeΩ Ω) :=
          integrable_coe_volumeΩ' hgm'_int
        rw [h1, gradMeasure_eq_add Ω u₁, gradMeasure_of_contDiff hψ'_cd hΩ,
          ← withDensityᵥ_smul _ ε, add_right_comm _ (singularGrad Ω u₁),
          ← withDensityᵥ_add hF1 (hF2.smul ε)]
        congr 1
        exact singularGrad_withDensity_one Ω u₁
      have hF_int : Integrable (fun x : Ω ↦ acGrad Ω u₁ x.1 + ε • gradMatrix ψ' x.1)
          (MeasureTheory.volumeΩ Ω) :=
        integrable_coe_volumeΩ' ((integrableOn_acGrad Ω u₁).add (Integrable.smul ε hgm'_int))
      have henergy := relaxedEnergy_withDensity_nonneg_eq (f := f) Ω u₁ v hF_int
        continuous_const ⟨1, fun _ ↦ by simp⟩ (fun _ ↦ zero_le_one) hgrad_v
      have hac_v_eq : (∫ x : Ω, f (acGrad Ω u₁ x.1 + ε • gradMatrix ψ' x.1)
          ∂MeasureTheory.volumeΩ Ω) =
          ∫ x in Ω, f (acGrad Ω u₁ x + ε • gradMatrix ψ' x) := by
        have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
          MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
        rw [← MeasureTheory.map_subtype_val_volumeΩ Ω, hincl.integral_map]
      simp only [one_mul] at henergy
      rw [henergy, hac_v_eq, relaxedEnergy_def] at hmin
      have hint1 : IntegrableOn (fun x ↦ f (acGrad Ω u₁ x + ε • gradMatrix ψ' x)) Ω volume := by
        obtain ⟨_, _, _, _, A, _, B, _, hgr⟩ := hf.linearGrowth
        have hintF := (integrableOn_acGrad Ω u₁).add (Integrable.smul ε hgm'_int)
        refine ((hintF.norm.const_mul A).add
          (integrableOn_const (C := B) (hs := hΩ.measure_lt_top.ne))).mono'
          (hf.contDiff.continuous.comp_aestronglyMeasurable hintF.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg _)]
        exact (hgr _).2
      have hsub_eq := integral_sub hint1 (integrableOn_comp_acGrad (f := f) hΩ u₁)
      exact div_nonneg (by linarith) hε.le
    obtain ⟨A, hA, hlip⟩ := hf.lipschitzWith
    have hlim : Tendsto
        (fun ε : ℝ ↦ (∫ x in Ω, f (acGrad Ω u₁ x + ε • gradMatrix ψ' x) - f (acGrad Ω u₁ x)) / ε)
        (𝓝[>] 0) (𝓝 (∫ x in Ω, fderiv ℝ f (acGrad Ω u₁ x) (gradMatrix ψ' x))) := by
      have heq_int : (fun ε : ℝ ↦
          (∫ x in Ω, f (acGrad Ω u₁ x + ε • gradMatrix ψ' x) - f (acGrad Ω u₁ x)) / ε) =
          fun ε : ℝ ↦
            ∫ x in Ω, ε⁻¹ * (f (acGrad Ω u₁ x + ε • gradMatrix ψ' x) - f (acGrad Ω u₁ x)) := by
        ext ε; rw [div_eq_inv_mul, ← integral_const_mul]
      rw [heq_int]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ (A : ℝ) * ‖gradMatrix ψ' x‖)
        (Eventually.of_forall fun ε ↦ by
          refine AEStronglyMeasurable.const_mul ?_ ε⁻¹
          exact (hf.contDiff.continuous.comp_aestronglyMeasurable
            ((measurable_acGrad Ω u₁).aestronglyMeasurable.add
              (hgm'_int.aestronglyMeasurable.const_smul ε))).sub
            (hf.contDiff.continuous.comp_aestronglyMeasurable
              (measurable_acGrad Ω u₁).aestronglyMeasurable))
        (by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          refine ae_of_all _ fun x ↦ ?_
          rw [norm_mul, norm_inv, Real.norm_of_nonneg hε.le, Real.norm_eq_abs]
          have hdist : |f (acGrad Ω u₁ x + ε • gradMatrix ψ' x) - f (acGrad Ω u₁ x)| ≤
              (A : ℝ) * ‖ε • gradMatrix ψ' x‖ := by
            have hed := hlip (acGrad Ω u₁ x + ε • gradMatrix ψ' x) (acGrad Ω u₁ x)
            rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
              ENNReal.coe_nnreal_eq A, ← ENNReal.ofReal_mul (NNReal.coe_nonneg A),
              ENNReal.ofReal_le_ofReal_iff
                (mul_nonneg (NNReal.coe_nonneg A) (norm_nonneg _))] at hed
            exact hed
          rw [norm_smul, Real.norm_of_nonneg hε.le] at hdist
          calc ε⁻¹ * |f (acGrad Ω u₁ x + ε • gradMatrix ψ' x) - f (acGrad Ω u₁ x)|
              ≤ ε⁻¹ * ((A : ℝ) * (ε * ‖gradMatrix ψ' x‖)) :=
                mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 hε.le)
            _ = (ε⁻¹ * ε) * ((A : ℝ) * ‖gradMatrix ψ' x‖) := by ring
            _ = (A : ℝ) * ‖gradMatrix ψ' x‖ := by rw [inv_mul_cancel₀ hε.ne', one_mul])
        (hgm'_int.norm.const_mul (A : ℝ))
        (ae_of_all _ fun x ↦ ?_)
      have hfd : HasFDerivAt f (fderiv ℝ f (acGrad Ω u₁ x))
          (acGrad Ω u₁ x + (0 : ℝ) • gradMatrix ψ' x) := by
        simpa only [zero_smul, add_zero] using
          ((hf.contDiff.differentiable two_ne_zero) (acGrad Ω u₁ x)).hasFDerivAt
      have haff : HasDerivAt (fun t : ℝ ↦ acGrad Ω u₁ x + t • gradMatrix ψ' x)
          (gradMatrix ψ' x) 0 := by
        have h2 : HasDerivAt (fun t : ℝ ↦ id t • gradMatrix ψ' x) ((1 : ℝ) • gradMatrix ψ' x) 0 :=
          (hasDerivAt_id (0 : ℝ)).smul_const (gradMatrix ψ' x)
        simpa only [id_eq, one_smul] using h2.const_add (acGrad Ω u₁ x)
      have hslope := (hfd.comp_hasDerivAt 0 haff).tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ hx ↦ ne_of_gt hx)
      refine hslope.congr fun t ↦ ?_
      simp [smul_eq_mul]
    exact ge_of_tendsto hlim (Filter.Eventually.mono self_mem_nhdsWithin hnonneg)
  have h1 := hge ψ hψ_cd hψ_supp hψ_sub
  have h2 := hge (-ψ) hψ_cd.neg hψ_supp.neg (by simpa [tsupport_neg] using hψ_sub)
  have hneg : (∫ x in Ω, fderiv ℝ f (acGrad Ω u₁ x) (gradMatrix (-ψ) x)) =
      -(∫ x in Ω, fderiv ℝ f (acGrad Ω u₁ x) (gradMatrix ψ x)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    have hgm_neg : gradMatrix (-ψ) x = -gradMatrix ψ x := by
      ext j k
      have hd := ((hψ_cd.differentiable two_ne_zero) x).hasFDerivAt.neg
      rw [gradMatrix_apply, hd.fderiv]
      simp [gradMatrix_apply]
    rw [hgm_neg, ContinuousLinearMap.map_neg]
  linarith

end SmoothEulerLagrange

end Papers.arxiv_2610_14321

end
