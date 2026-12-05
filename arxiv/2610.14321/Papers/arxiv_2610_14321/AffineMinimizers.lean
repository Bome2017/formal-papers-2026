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

public import Papers.arxiv_2610_14321.FirstVariation
public import Papers.arxiv_2610_14321.Functional
public import Papers.arxiv_2610_14321.Integrand
public import Papers.arxiv_2610_14321.MeasureHelpers
public import Papers.arxiv_2610_14321.SmoothEulerLagrange
public import Papers.arxiv_2610_14321.Uniqueness

import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Affine Entire Local Minimizers and Rigidity in the Scalar Case (`N = 1`)

This module formalizes **Remark 2.3** of Bildhauer–Fuchs (`arXiv:2610.14321`): in the scalar
case `N = 1`, every affine function `v(x) = c₀ + ⟪a, x⟫` is an entire local minimizer of
`relaxedEnergy f`, and any entire local minimizer `u ∈ BV_loc(ℝ², ℝ¹)` at finite `L^∞`-distance
from `v` differs from `v` almost everywhere by a constant.

## Main declarations

* `Papers.«arxiv-2610.14321».isEntireLocalMinimizer_const`: every constant function
  `x ↦ c : ℝᴺ` is an entire local minimizer for any `N : ℕ` and admissible integrand `f`.
* `Papers.«arxiv-2610.14321».isEntireLocalMinimizer_affine_fin_one`: every scalar affine plane
  `x ↦ EuclideanSpace.single 0 (c₀ + ⟪a, x⟫)` is an entire local minimizer.
* `Papers.«arxiv-2610.14321».uniqueness_near_affine_fin_one`: in the scalar case `N = 1`, if
  `u ∈ BV_loc` is an entire local minimizer at finite `L^∞`-distance from an affine plane `v`,
  then `u - v` is almost everywhere constant.

## Source correspondence

Read against `main.tex`:
* Constant minimizers (joint non-vacuity for general `N`): `isEntireLocalMinimizer_const`.
* Remark `2.3` (line 180): `isEntireLocalMinimizer_affine_fin_one`,
  `uniqueness_near_affine_fin_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2610_14321

section ScalarAffineMinimizers

private lemma abs_matrix_entry_le_norm'' {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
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

private lemma integrable_finset_sum_univ_of_forall'' {α E ι : Type*} [MeasurableSpace α]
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

private lemma integral_finset_sum_univ'' {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma convex_supporting_ineq {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    (A₀ p : Matrix (Fin 2) (Fin N) ℝ) :
    f A₀ + fderiv ℝ f A₀ (p - A₀) ≤ f p := by
  let h : Matrix (Fin 2) (Fin N) ℝ := p - A₀
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (A₀ + t • h)) (fderiv ℝ f A₀ h) 0 := by
    have hd1 : HasFDerivAt (fun t : ℝ ↦ A₀ + t • h) ((1 : ℝ →L[ℝ] ℝ).smulRight h) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const h).const_add A₀
    have hd2 : HasFDerivAt f (fderiv ℝ f (A₀ + (0 : ℝ) • h)) (A₀ + (0 : ℝ) • h) :=
      (hf.contDiff.differentiable two_ne_zero _).hasFDerivAt
    have hd3 : HasDerivAt (fun t : ℝ ↦ f (A₀ + t • h))
        (fderiv ℝ f (A₀ + (0 : ℝ) • h) (((1 : ℝ →L[ℝ] ℝ).smulRight h) 1)) 0 :=
      (hd2.comp (0 : ℝ) hd1).hasDerivAt
    simpa only [zero_smul, add_zero, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul] using hd3
  have hslope : Tendsto (fun t : ℝ ↦ (f (A₀ + t • h) - f A₀) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f A₀ h)) := by
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] using
      (hasDerivAt_iff_tendsto_slope_zero.1 hderiv).mono_left
        (nhdsWithin_mono 0 fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦
          Set.mem_compl_singleton_iff.2 (ne_of_gt ht))
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (f (A₀ + t • h) - f A₀) / t ≤ f p - f A₀ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : A₀ + t • h = (1 - t) • A₀ + t • p := by simp only [h]; module
    have hconv := hf.convexOn.2 (Set.mem_univ A₀) (Set.mem_univ p)
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
    rw [div_le_iff₀ ht.1]; linarith
  have hlim := le_of_tendsto hslope hle
  linarith

/-- **Remark 2.3 (part 1) of Bildhauer–Fuchs (`arXiv:2610.14321`)**: In the scalar case `N = 1`,
every affine function `v(x) = c₀ + ⟪a, x⟫` is an entire local minimizer of `relaxedEnergy f`. -/
theorem isEntireLocalMinimizer_affine_fin_one
    {f : Matrix (Fin 2) (Fin 1) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    (c₀ : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    IsEntireLocalMinimizer f
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single (0 : Fin 1) (c₀ + ⟪a, x⟫_ℝ)) := by
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ EuclideanSpace.single (0 : Fin 1) (c₀ + ⟪a, x⟫_ℝ)
  let A₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ a j
  have hv_cd : ContDiff ℝ 2 v := by
    have hlin : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ c₀ + ⟪a, x⟫_ℝ) :=
      contDiff_const.add (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) a).contDiff
    have hsingle : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm ∘ fun r : ℝ ↦ fun _ : Fin 1 ↦ r := by
      ext r k; fin_cases k; simp
    rw [show v = (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) ∘
        (fun x ↦ c₀ + ⟪a, x⟫_ℝ) from rfl, hsingle]
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.2 fun _ ↦ contDiff_id)).comp hlin
  have hgm_v : ∀ x, gradMatrix v x = A₀ := fun x ↦ by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
    have hvL : v = L ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + ⟪a, y⟫_ℝ := by
      ext y k; fin_cases k; simp [v, L]
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + ⟪a, y⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) a) x :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) a).hasFDerivAt).const_add c₀
    have hd_v : HasFDerivAt v
        (L.comp (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) a)) x := by
      rw [hvL]
      exact L.hasFDerivAt.comp x hd1
    ext j k; fin_cases k
    rw [gradMatrix_apply, hd_v.fderiv]
    simp [L, A₀, PiLp.inner_apply, PiLp.single_apply]
  rw [isEntireLocalMinimizer_iff_ball]
  refine ⟨memBVLoc_of_contDiff hv_cd, fun R hR w hw K hK hK_sub heq ↦ ?_⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball⟩
  have hΩ_sub_B : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ B :=
    Metric.ball_subset_ball (by linarith)
  let d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ w x - v x
  have hd_bv : MemBVLoc d := hw.sub (memBVLoc_of_contDiff hv_cd)
  let η := radialCutoff R
  obtain ⟨hd_int, hdist⟩ :=
    MeasureTheory.hasDistributionalDeriv_def.1
      (hd_bv B Metric.isBounded_ball).hasDistributionalDeriv
  let U : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨(B : Set (EuclideanSpace ℝ (Fin 2))) \ K, B.isOpen.sdiff hK.isClosed⟩
  have hU_sub_B : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ B := Set.sdiff_subset
  have hgm_U : gradMeasure U d = 0 := by
    have hd_U : ∀ x ∈ U, d x = 0 := fun x hx ↦ sub_eq_zero.2 (heq x hx.2).symm
    have hd0 : MeasureTheory.HasDistributionalDeriv U d 0 :=
      MeasureTheory.hasDistributionalDeriv_def.2 ⟨by
        have heq0 : Set.EqOn d 0 U := fun x hx ↦ hd_U x hx
        exact (integrableOn_zero : IntegrableOn
          (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) U volume).congr_fun
          heq0.symm U.isOpen.measurableSet,
        fun φ k j ↦ by
          have h1 : (∫ x in U, d x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hd_U x hx]
          simp [h1]⟩
    rw [gradMeasure_def, MeasureTheory.distributionalDeriv_eq hd0]; ext s; simp
  have hae_out : ∀ᵐ x ∂volume, x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) \ K → acGrad B d x = 0 := by
    have h0_eq : (0 : SignedMeasure (↥U)) =
        0 + (MeasureTheory.volumeΩ U).withDensityᵥ 0 := by
      ext s hs; simp
    have hrn0 : ∀ (j : Fin 2) (k : Fin 1),
        ∀ᵐ x : U ∂MeasureTheory.volumeΩ U, acGrad U d x.1 j k = 0 := by
      intro j k
      have h1 := SignedMeasure.eq_rnDeriv (0 : SignedMeasure (↥U)) (0 : ↥U → ℝ)
        (integrable_zero _ _ _) VectorMeasure.MutuallySingular.zero_left h0_eq
      filter_upwards [h1] with x hx
      simp only [acGrad_coe_apply, hgm_U, VectorMeasure.matrixEntry_zero]
      exact hx.symm
    have hinclU : MeasurableEmbedding (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
    have haeU : acGrad U d =ᵐ[volume.restrict U] 0 := by
      rw [← MeasureTheory.map_subtype_val_volumeΩ U, Filter.EventuallyEq]
      refine hinclU.ae_map_iff.2 ?_
      filter_upwards [hrn0 0 0, hrn0 1 0] with x h00 h10
      ext j k; fin_cases j <;> fin_cases k <;> simp [h00, h10]
    have hac_rest : acGrad U d =ᵐ[volume.restrict U] acGrad B d :=
      (globalAcGrad_ae_eq_acGrad (Metric.isBounded_ball.subset hU_sub_B) hd_bv).symm.trans
        (ae_restrict_of_ae_restrict_of_subset hU_sub_B
          (globalAcGrad_ae_eq_acGrad Metric.isBounded_ball hd_bv))
    have hdiff_ae : ∀ᵐ x ∂volume.restrict ↑U, acGrad B d x = 0 := hac_rest.symm.trans haeU
    rwa [ae_restrict_iff' U.isOpen.measurableSet] at hdiff_ae
  have hsing_supp : ∀ᵐ x : B ∂singularGradVar B d, x.1 ∈ K := by
    have hsing_U0 : singularGradVar U d = 0 := by
      rw [singularGradVar_def, singularGrad_def, hgm_U]
      have hs0 : matrixSingularPart (0 : VectorMeasure U (Matrix (Fin 2) (Fin 1) ℝ))
          (MeasureTheory.volumeΩ U) = 0 := by
        refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
        rw [matrixEntry_matrixSingularPart, VectorMeasure.matrixEntry_zero]
        exact SignedMeasure.singularPart_zero (MeasureTheory.volumeΩ U)
      rw [hs0, VectorMeasure.variation_zero]
    have hvar_rest :=
      singularGradVar_eq_comap_of_le hU_sub_B (hd_bv B Metric.isBounded_ball)
    have hU_null :
        singularGradVar B d {x : B | x.1 ∈ (U : Set (EuclideanSpace ℝ (Fin 2)))} = 0 := by
      have h1 := congrArg (fun m : Measure U ↦ m Set.univ) hvar_rest
      rw [hsing_U0, FunLike.coe_zero, Pi.zero_apply,
        Measure.comap_apply (Set.inclusion hU_sub_B) (Set.inclusion_injective hU_sub_B)
          (fun t ht ↦ (measurableEmbedding_opens_inclusion hU_sub_B).measurableSet_image.2 ht)
          _ MeasurableSet.univ] at h1
      have himg : (Set.inclusion hU_sub_B '' (Set.univ : Set U)) =
          {x : B | x.1 ∈ (U : Set (EuclideanSpace ℝ (Fin 2)))} := by
        ext x
        constructor
        · rintro ⟨y, _, rfl⟩; exact y.2
        · intro hx; exact ⟨⟨x.1, hx⟩, trivial, rfl⟩
      rw [himg] at h1
      exact h1.symm
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hU_null
    simp only [mem_ofPred_eq] at hx ⊢; exact ⟨x.2, hx⟩
  have hpairing_zero :
      (∫ x in B, fderiv ℝ f A₀ (acGrad B d x)) +
        ∫ x : B, fderiv ℝ f A₀ (singularPolar B d x) ∂(singularGradVar B d) = 0 := by
    have hlin_decomp : ∀ (M : Matrix (Fin 2) (Fin 1) ℝ),
        fderiv ℝ f A₀ M =
          ∑ j : Fin 2, ∑ k : Fin 1, M j k * fderiv ℝ f A₀ (Matrix.single j k 1) := by
      intro M
      have hM : M = ∑ j : Fin 2, ∑ k : Fin 1, M j k • Matrix.single j k (1 : ℝ) := by
        ext j₀ k₀
        fin_cases j₀ <;> fin_cases k₀ <;> simp [Fin.sum_univ_two]
      conv_lhs => rw [hM]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hjk : ∀ (j : Fin 2) (k : Fin 1),
        (∫ x in B, η x * fderiv ℝ f A₀ (Matrix.single j k 1) * acGrad B d x j k) +
          (∫ x : B, η x.1 * fderiv ℝ f A₀ (Matrix.single j k 1) * singularPolar B d x j k
            ∂(singularGradVar B d)) = 0 := by
      intro j k
      let c_jk : ℝ := fderiv ℝ f A₀ (Matrix.single j k 1)
      let φ : TestFunction B ℝ 1 :=
        { toFun := fun x ↦ η x * c_jk,
          contDiff' := ((contDiff_radialCutoff R).of_le (by simp)).mul contDiff_const,
          hasCompactSupport' := (hasCompactSupport_radialCutoff hR).mul_right,
          tsupport_subset' :=
            show tsupport (η * fun _ ↦ c_jk) ⊆ Metric.ball 0 (2 * R) from
              (tsupport_mul_subset_left (f := η) (g := fun _ ↦ c_jk)).trans
                (tsupport_radialCutoff_subset hR) }
      have h0 := hdist φ k j
      have hterm1 : (∫ x in B, d x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
        by_cases hxK : x ∈ K
        · have hx_ball : x ∈ Metric.ball 0 R := hK_sub hxK
          have hev : (⇑φ) =ᶠ[𝓝 x] fun _ ↦ c_jk := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
            simp [φ, η, radialCutoff_eq_one_of_mem_ball hR hy]
          have hld0 : lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) = 0 := by
            have hdφ : DifferentiableAt ℝ (⇑φ) x := (φ.contDiff.differentiable one_ne_zero) x
            rw [hdφ.lineDeriv_eq_fderiv, hev.fderiv_eq]; simp
          rw [hld0, mul_zero]
        · have hdv : d x = 0 := sub_eq_zero.2 (heq x hxK).symm
          simp [hdv]
      have hincl : MeasurableEmbedding (Subtype.val : B → EuclideanSpace ℝ (Fin 2)) :=
        MeasurableEmbedding.subtype_coe B.isOpen.measurableSet
      have hac_mat : Integrable (fun x : B ↦ acGrad B d x.1) (MeasureTheory.volumeΩ B) := by
        have h1 := integrableOn_acGrad B d
        rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ B] at h1
        exact hincl.integrable_map_iff.1 h1
      have hgm_entry : (MeasureTheory.distributionalDeriv B d).matrixEntry k j =
          (MeasureTheory.volumeΩ B).withDensityᵥ (fun x : B ↦ acGrad B d x.1 j k) +
            (singularGradVar B d).withDensityᵥ (fun x : B ↦ singularPolar B d x j k) := by
        have hgm : (MeasureTheory.distributionalDeriv B d).matrixEntry k j =
            (gradMeasure B d).matrixEntry j k := by
          rw [gradMeasure_def, VectorMeasure.matrixEntry_matrixTranspose]
        rw [hgm, gradMeasure_eq_add B d, VectorMeasure.matrixEntry_add,
          singularGrad_eq_withDensityᵥ B d]
        congr 1
        · exact VectorMeasure.matrixEntry_withDensityᵥ hac_mat j k
        · exact VectorMeasure.matrixEntry_withDensityᵥ (integrable_singularPolar B d) j k
      obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
      have hφ_bdd : ∀ x : B, |φ x.1| ≤ Cφ := fun x ↦ hCφ x.1
      have hφ_meas : StronglyMeasurable (fun x : B ↦ φ x.1) :=
        (φ.continuous.comp continuous_subtype_val).stronglyMeasurable
      have hac_jk : Integrable (fun x : B ↦ acGrad B d x.1 j k) (MeasureTheory.volumeΩ B) :=
        hac_mat.norm.mono'
          ((measurable_pi_iff.1 ((measurable_pi_iff.1
            (measurable_acGrad B d)) j) k).comp
              continuous_subtype_val.measurable).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm'' (acGrad B d x.1) j k)
      have hsing_jk : Integrable (fun x : B ↦ singularPolar B d x j k) (singularGradVar B d) :=
        (integrable_singularPolar B d).norm.mono'
          ((measurable_pi_iff.1 ((measurable_pi_iff.1
            (measurable_singularPolar B d)) j) k).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm'' (singularPolar B d x) j k)
      have hvm_int1 : ((MeasureTheory.volumeΩ B).withDensityᵥ
          (fun x : B ↦ acGrad B d x.1 j k)).Integrable (fun x : B ↦ φ x.1) := by
        have : IsFiniteMeasure ((MeasureTheory.volumeΩ B).withDensity
            fun x : B ↦ ‖acGrad B d x.1 j k‖ₑ) :=
          isFiniteMeasure_withDensity hac_jk.2.ne
        rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ hac_jk]
        exact Integrable.of_bound hφ_meas.aestronglyMeasurable Cφ
          (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hφ_bdd x)
      have hvm_int2 : ((singularGradVar B d).withDensityᵥ
          (fun x : B ↦ singularPolar B d x j k)).Integrable (fun x : B ↦ φ x.1) := by
        have : IsFiniteMeasure ((singularGradVar B d).withDensity
            fun x : B ↦ ‖singularPolar B d x j k‖ₑ) :=
          isFiniteMeasure_withDensity hsing_jk.2.ne
        rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ hsing_jk]
        exact Integrable.of_bound hφ_meas.aestronglyMeasurable Cφ
          (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hφ_bdd x)
      have hadd := VectorMeasure.integral_add_vectorMeasure (B := ContinuousLinearMap.mul ℝ ℝ)
        hvm_int1 hvm_int2
      rw [hterm1, hgm_entry] at h0
      rw [hadd, VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.mul ℝ ℝ) hac_jk hvm_int1,
        VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.mul ℝ ℝ) hsing_jk hvm_int2] at h0
      simp only [ContinuousLinearMap.mul_apply', φ, TestFunction.coe_mk, c_jk] at h0
      rw [← hincl.integral_map
          (fun x ↦ η x * fderiv ℝ f A₀ (Matrix.single j k 1) * acGrad B d x j k),
        MeasureTheory.map_subtype_val_volumeΩ B] at h0
      linarith
    have hsum : ∑ j : Fin 2, ∑ k : Fin 1,
        ((∫ x in B, η x * fderiv ℝ f A₀ (Matrix.single j k 1) * acGrad B d x j k) +
          (∫ x : B, η x.1 * fderiv ℝ f A₀ (Matrix.single j k 1) * singularPolar B d x j k
            ∂(singularGradVar B d))) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ hjk j k
    have hac_eta : (∑ j : Fin 2, ∑ k : Fin 1,
        ∫ x in B, η x * fderiv ℝ f A₀ (Matrix.single j k 1) * acGrad B d x j k) =
        ∫ x in B, fderiv ℝ f A₀ (acGrad B d x) := by
      have hint_jk : ∀ (j : Fin 2) (k : Fin 1), IntegrableOn
          (fun x ↦ η x * fderiv ℝ f A₀ (Matrix.single j k 1) * acGrad B d x j k) B volume := by
        intro j k
        obtain ⟨Cη, hCη⟩ := (contDiff_radialCutoff R).continuous.bounded_above_of_compact_support
          (hasCompactSupport_radialCutoff hR)
        have hac_jk : IntegrableOn (fun x ↦ acGrad B d x j k) B volume :=
          (integrableOn_acGrad B d).norm.mono'
            ((measurable_pi_iff.1 ((measurable_pi_iff.1
              (measurable_acGrad B d)) j) k).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm'' (acGrad B d x) j k)
        refine ((hac_jk.bdd_mul (contDiff_radialCutoff R).continuous.aestronglyMeasurable
          (ae_of_all _ fun x ↦ hCη x)).const_mul (fderiv ℝ f A₀ (Matrix.single j k 1))).congr
          (ae_of_all _ fun x ↦ ?_)
        dsimp only; ring
      simp_rw [← integral_finset_sum_univ'' _ fun k ↦ hint_jk _ k]
      rw [← integral_finset_sum_univ'' _ fun j ↦
        integrable_finset_sum_univ_of_forall'' _ fun k ↦ hint_jk j k]
      refine setIntegral_congr_ae B.isOpen.measurableSet ?_
      filter_upwards [hae_out] with x hx_out hxB
      rw [hlin_decomp]
      by_cases hxK : x ∈ K
      · have hη1 : η x = 1 := radialCutoff_eq_one_of_mem_ball hR (hK_sub hxK)
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hη1, one_mul]; ring
      · have hac0 := hx_out ⟨hxB, hxK⟩; simp [hac0]
    have hsing_eta : (∑ j : Fin 2, ∑ k : Fin 1,
        ∫ x : B, η x.1 * fderiv ℝ f A₀ (Matrix.single j k 1) * singularPolar B d x j k
          ∂(singularGradVar B d)) =
        ∫ x : B, fderiv ℝ f A₀ (singularPolar B d x) ∂(singularGradVar B d) := by
      have hint_jk : ∀ (j : Fin 2) (k : Fin 1), Integrable
          (fun x : B ↦ η x.1 * fderiv ℝ f A₀ (Matrix.single j k 1) * singularPolar B d x j k)
          (singularGradVar B d) := by
        intro j k
        obtain ⟨Cη, hCη⟩ := (contDiff_radialCutoff R).continuous.bounded_above_of_compact_support
          (hasCompactSupport_radialCutoff hR)
        have hsing_jk : Integrable (fun x : B ↦ singularPolar B d x j k) (singularGradVar B d) :=
          (integrable_singularPolar B d).norm.mono'
            ((measurable_pi_iff.1 ((measurable_pi_iff.1
              (measurable_singularPolar B d)) j) k).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs]; exact abs_matrix_entry_le_norm'' (singularPolar B d x) j k)
        refine ((hsing_jk.bdd_mul
          ((contDiff_radialCutoff R).continuous.comp continuous_subtype_val).aestronglyMeasurable
          (ae_of_all _ fun x ↦ hCη x.1)).const_mul (fderiv ℝ f A₀ (Matrix.single j k 1))).congr
          (ae_of_all _ fun x ↦ ?_)
        dsimp only [Function.comp_apply]; ring
      simp_rw [← integral_finset_sum_univ'' _ fun k ↦ hint_jk _ k]
      rw [← integral_finset_sum_univ'' _ fun j ↦
        integrable_finset_sum_univ_of_forall'' _ fun k ↦ hint_jk j k]
      refine integral_congr_ae ?_
      filter_upwards [hsing_supp] with x hxK
      have hη1 : η x.1 = 1 := radialCutoff_eq_one_of_mem_ball hR (hK_sub hxK)
      rw [hlin_decomp]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hη1, one_mul]; ring
    simp only [Finset.sum_add_distrib] at hsum
    rw [hac_eta, hsing_eta] at hsum
    exact hsum
  have hgm_d : gradMeasure B d = gradMeasure B w - gradMeasure B v := by
    have hd_fn : d = w - v := rfl
    rw [gradMeasure_def, hd_fn, MeasureTheory.distributionalDeriv_eq
      ((hw B Metric.isBounded_ball).hasDistributionalDeriv.sub
        (hasDistributionalDeriv_of_contDiff hv_cd Metric.isBounded_ball))]
    refine VectorMeasure.ext fun s hs ↦ ?_
    rw [VectorMeasure.matrixTranspose_apply, sub_apply, Matrix.transpose_sub]
    have h1 : ((MeasureTheory.distributionalDeriv B w) s)ᵀ = gradMeasure B w s := by
      rw [gradMeasure_def, VectorMeasure.matrixTranspose_apply]
    have h2 : (((MeasureTheory.volumeΩ B).withDensityᵥ
        (fun x : B ↦ gradMatrix v x.1)).matrixTranspose s)ᵀ = gradMeasure B v s := by
      rw [VectorMeasure.matrixTranspose_apply, Matrix.transpose_transpose,
        ← gradMeasure_of_contDiff hv_cd (Ω := B) Metric.isBounded_ball]
    rw [h1, h2, sub_apply]
  have hac_d : acGrad B d =ᵐ[volume.restrict B] fun x ↦ acGrad B w x - A₀ := by
    have hac_v := acGrad_ae_eq_gradMatrix_of_contDiff hv_cd (Ω := B) Metric.isBounded_ball
    have hall : ∀ᵐ x : B ∂MeasureTheory.volumeΩ B,
        ∀ (j : Fin 2) (k : Fin 1), acGrad B d x.1 j k = (acGrad B w x.1 - acGrad B v x.1) j k := by
      rw [eventually_all]; intro j; rw [eventually_all]; intro k
      simp only [acGrad_coe_apply, Matrix.sub_apply, hgm_d, VectorMeasure.matrixEntry_sub]
      exact SignedMeasure.rnDeriv_sub ((gradMeasure B w).matrixEntry j k)
        ((gradMeasure B v).matrixEntry j k) (MeasureTheory.volumeΩ B)
    have hincl : MeasurableEmbedding (Subtype.val : B → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe B.isOpen.measurableSet
    have hae_sub : acGrad B d =ᵐ[volume.restrict B] fun x ↦ acGrad B w x - acGrad B v x := by
      rw [← MeasureTheory.map_subtype_val_volumeΩ B, Filter.EventuallyEq]
      refine hincl.ae_map_iff.2 ?_
      filter_upwards [hall] with x hx; ext j k; exact hx j k
    filter_upwards [hae_sub, hac_v] with x h1 h2
    rw [h1, h2, hgm_v x]
  have hsing_d_eq : singularGrad B d = singularGrad B w := by
    refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
    rw [matrixEntry_singularGrad, matrixEntry_singularGrad, hgm_d, VectorMeasure.matrixEntry_sub]
    have hsv_jk : (gradMeasure B v).matrixEntry j k =
        (MeasureTheory.volumeΩ B).withDensityᵥ (fun x : B ↦ gradMatrix v x.1 j k) := by
      rw [gradMeasure_of_contDiff hv_cd Metric.isBounded_ball]
      refine VectorMeasure.matrixEntry_withDensityᵥ ?_ j k
      have hincl : MeasurableEmbedding (Subtype.val : B → EuclideanSpace ℝ (Fin 2)) :=
        MeasurableEmbedding.subtype_coe B.isOpen.measurableSet
      have hgm_int : IntegrableOn (gradMatrix v) B volume :=
        ((continuous_gradMatrix hv_cd).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall
      rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ B] at hgm_int
      exact hincl.integrable_map_iff.1 hgm_int
    have hsum : (gradMeasure B w).matrixEntry j k - (gradMeasure B v).matrixEntry j k =
        ((gradMeasure B w).matrixEntry j k).singularPart (MeasureTheory.volumeΩ B) +
          (MeasureTheory.volumeΩ B).withDensityᵥ
            (fun x : B ↦
              ((gradMeasure B w).matrixEntry j k).rnDeriv (MeasureTheory.volumeΩ B) x -
                gradMatrix v x.1 j k) := by
      have hincl : MeasurableEmbedding (Subtype.val : B → EuclideanSpace ℝ (Fin 2)) :=
        MeasurableEmbedding.subtype_coe B.isOpen.measurableSet
      have hgm_int : Integrable (fun x : B ↦ gradMatrix v x.1 j k) (MeasureTheory.volumeΩ B) := by
        have h0 : IntegrableOn (fun x ↦ gradMatrix v x j k) B volume :=
          (((continuous_apply k).comp (continuous_apply j)).comp
            (continuous_gradMatrix hv_cd) |>.continuousOn.integrableOn_compact
            (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall
        rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ B] at h0
        exact hincl.integrable_map_iff.1 h0
      have hfn : (fun x : B ↦
          ((gradMeasure B w).matrixEntry j k).rnDeriv (MeasureTheory.volumeΩ B) x -
            gradMatrix v x.1 j k) =
          ((gradMeasure B w).matrixEntry j k).rnDeriv (MeasureTheory.volumeΩ B) -
            fun x : B ↦ gradMatrix v x.1 j k := rfl
      rw [hsv_jk, hfn, withDensityᵥ_sub
        (((gradMeasure B w).matrixEntry j k).integrable_rnDeriv (MeasureTheory.volumeΩ B))
        hgm_int]
      conv_lhs =>
        rw [← ((gradMeasure B w).matrixEntry j k).singularPart_add_withDensity_rnDeriv_eq
          (MeasureTheory.volumeΩ B)]
      abel
    exact (SignedMeasure.eq_singularPart _ _
      (SignedMeasure.mutuallySingular_singularPart _ _) hsum).symm
  have hvar_d : singularGradVar B d = singularGradVar B w := by
    rw [singularGradVar_def, singularGradVar_def, hsing_d_eq]
  have hpol_d : singularPolar B d =ᵐ[singularGradVar B w] singularPolar B w := by
    have heq_pol : singularPolar B d = singularPolar B w := by
      ext x j k
      simp only [singularPolar_apply, hvar_d, hsing_d_eq]
    exact heq_pol.eventuallyEq
  have hpair_w :
      (∫ x in B, fderiv ℝ f A₀ (acGrad B w x - A₀)) +
        ∫ x : B, fderiv ℝ f A₀ (singularPolar B w x) ∂(singularGradVar B w) = 0 := by
    have h1 : (∫ x in B, fderiv ℝ f A₀ (acGrad B d x)) =
        ∫ x in B, fderiv ℝ f A₀ (acGrad B w x - A₀) :=
      integral_congr_ae (hac_d.mono fun x hx ↦ by dsimp only; rw [hx])
    have h2 : (∫ x : B, fderiv ℝ f A₀ (singularPolar B d x) ∂(singularGradVar B d)) =
        ∫ x : B, fderiv ℝ f A₀ (singularPolar B w x) ∂(singularGradVar B w) := by
      rw [hvar_d]
      exact integral_congr_ae (hpol_d.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [← h1, ← h2]
    exact hpairing_zero
  have hB_le : relaxedEnergy f B v ≤ relaxedEnergy f B w := by
    rw [relaxedEnergy_of_contDiff f hv_cd (Ω := B) Metric.isBounded_ball, relaxedEnergy_def]
    have hv_const_int :
        (∫ x in B, f (gradMatrix v x)) = ∫ _ : EuclideanSpace ℝ (Fin 2) in B, f A₀ :=
      setIntegral_congr_fun (μ := volume) (f := fun x ↦ f (gradMatrix v x))
        (g := fun _ ↦ f A₀) B.isOpen.measurableSet fun x _ ↦ by dsimp only; rw [hgm_v x]
    rw [hv_const_int]
    have hconst_B : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ f A₀) (B : Set _) volume :=
      integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)
    have hlin_int : IntegrableOn (fun x ↦ fderiv ℝ f A₀ (acGrad B w x - A₀)) B volume := by
      have hd_sub_int : IntegrableOn (fun x ↦ acGrad B w x - A₀) B volume :=
        (integrableOn_acGrad B w).sub
          (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne))
      exact (fderiv ℝ f A₀).integrable_comp hd_sub_int
    have hac_ineq :
        (∫ _ : EuclideanSpace ℝ (Fin 2) in B, f A₀) +
            (∫ x in B, fderiv ℝ f A₀ (acGrad B w x - A₀)) ≤
          ∫ x in B, f (acGrad B w x) := by
      rw [← integral_add hconst_B hlin_int]
      exact setIntegral_mono_on (hconst_B.add hlin_int)
        (integrableOn_comp_acGrad (f := f) Metric.isBounded_ball w)
        B.isOpen.measurableSet fun x _ ↦ convex_supporting_ineq A₀ (acGrad B w x)
    have hsing_ineq :
        (∫ x : B, fderiv ℝ f A₀ (singularPolar B w x) ∂(singularGradVar B w)) ≤
          ∫ x : B, recessionIntegrand f (singularPolar B w x) ∂(singularGradVar B w) := by
      have hint_l :
          Integrable (fun x : B ↦ fderiv ℝ f A₀ (singularPolar B w x)) (singularGradVar B w) :=
        (fderiv ℝ f A₀).integrable_comp (integrable_singularPolar B w)
      refine integral_mono hint_l (integrable_comp_singularPolar (f := f) B w) fun x ↦ ?_
      by_cases hp : singularPolar B w x = 0
      · simp [hp]
      · exact (fderiv_lt_recessionIntegrand A₀ hp).le
    linarith
  have hB_split : (B : Set (EuclideanSpace ℝ (Fin 2))) =
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∪ ((B : Set (EuclideanSpace ℝ (Fin 2))) \ Ω) :=
    (Set.union_sdiff_cancel hΩ_sub_B).symm
  have hdisj : Disjoint (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      ((B : Set (EuclideanSpace ℝ (Fin 2))) \ Ω) := disjoint_sdiff_self_right
  have hdiff_meas : MeasurableSet ((B : Set (EuclideanSpace ℝ (Fin 2))) \ Ω) :=
    B.isOpen.measurableSet.diff Ω.isOpen.measurableSet
  have hv_Ω : relaxedEnergy f Ω v = ∫ _ : EuclideanSpace ℝ (Fin 2) in Ω, f A₀ := by
    rw [relaxedEnergy_of_contDiff f hv_cd (Ω := Ω) (Metric.isBounded_ball.subset hΩ_sub_B)]
    exact setIntegral_congr_fun (μ := volume) (f := fun x ↦ f (gradMatrix v x))
      (g := fun _ ↦ f A₀) Ω.isOpen.measurableSet fun x _ ↦ by dsimp only; rw [hgm_v x]
  have hv_B : relaxedEnergy f B v =
      (∫ _ : EuclideanSpace ℝ (Fin 2) in Ω, f A₀) +
        ∫ _ : EuclideanSpace ℝ (Fin 2) in (B : Set _) \ Ω, f A₀ := by
    rw [relaxedEnergy_of_contDiff f hv_cd (Ω := B) Metric.isBounded_ball,
      setIntegral_congr_fun (μ := volume) (f := fun x ↦ f (gradMatrix v x))
        (g := fun _ ↦ f A₀) B.isOpen.measurableSet fun x _ ↦ by dsimp only; rw [hgm_v x]]
    conv_lhs =>
      rw [hB_split, setIntegral_union hdisj hdiff_meas
        (integrableOn_const (hs := (Metric.isBounded_ball.subset hΩ_sub_B).measure_lt_top.ne))
        (integrableOn_const
          (hs := (Metric.isBounded_ball.subset Set.sdiff_subset).measure_lt_top.ne))]
  have hw_B : relaxedEnergy f B w =
      relaxedEnergy f Ω w + ∫ _ : EuclideanSpace ℝ (Fin 2) in (B : Set _) \ Ω, f A₀ := by
    have hac_B_split : (∫ x in B, f (acGrad B w x)) =
        (∫ x in Ω, f (acGrad Ω w x)) +
          ∫ _ : EuclideanSpace ℝ (Fin 2) in (B : Set _) \ Ω, f A₀ := by
      have hu := setIntegral_union hdisj hdiff_meas
        ((integrableOn_comp_acGrad (f := f) Metric.isBounded_ball w).mono_set hΩ_sub_B)
        ((integrableOn_comp_acGrad (f := f) Metric.isBounded_ball w).mono_set Set.sdiff_subset)
      rw [← hB_split] at hu
      have h1 : (∫ x in Ω, f (acGrad B w x)) = ∫ x in Ω, f (acGrad Ω w x) :=
        integral_congr_ae
          ((acGrad_ae_eq_of_le hΩ_sub_B (hw B Metric.isBounded_ball)).symm.mono fun x hx ↦ by
            dsimp only; rw [hx])
      have h2 : (∫ x in (B : Set _) \ Ω, f (acGrad B w x)) =
          ∫ _ : EuclideanSpace ℝ (Fin 2) in (B : Set _) \ Ω, f A₀ := by
        refine integral_congr_ae ?_
        have hd0 : acGrad B d =ᵐ[volume.restrict ((B : Set _) \ Ω)] 0 := by
          have hae_out_diff :
              ∀ᵐ x ∂volume.restrict ((B : Set _) \ Ω), x ∈ (B : Set _) \ K → acGrad B d x = 0 :=
            ae_restrict_of_ae hae_out
          have hmem_diff :
              ∀ᵐ x ∂volume.restrict ((B : Set (EuclideanSpace ℝ (Fin 2))) \ Ω),
                x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) \ Ω :=
            ae_restrict_mem hdiff_meas
          filter_upwards [hae_out_diff, hmem_diff] with x hx_out hmem
          exact hx_out ⟨hmem.1, fun hxK ↦ hmem.2 (hK_sub hxK)⟩
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hac_d, hd0] with
          x h1 h2
        rw [sub_eq_zero.1 (h1.symm.trans h2)]
      linarith
    let ι : Ω → B := Set.inclusion hΩ_sub_B
    have hι : MeasurableEmbedding ι := measurableEmbedding_opens_inclusion hΩ_sub_B
    have hsing_B_split :
        (∫ x : B, recessionIntegrand f (singularPolar B w x) ∂(singularGradVar B w)) =
          ∫ x : Ω, recessionIntegrand f (singularPolar Ω w x) ∂(singularGradVar Ω w) := by
      have hcompl0 : singularGradVar B w (Set.range ι)ᶜ = 0 := by
        have hsub_compl : (Set.range ι)ᶜ ⊆ {x : B | x.1 ∉ K} := by
          rintro ⟨x, hxB⟩ hx hxK
          exact hx ⟨⟨x, hK_sub hxK⟩, rfl⟩
        refine measure_mono_null hsub_compl ?_
        rw [← hvar_d]
        exact hsing_supp
      rw [← integral_add_compl hι.measurableSet_range
          (integrable_comp_singularPolar (f := f) B w),
        setIntegral_measure_zero _ hcompl0, add_zero,
        ← map_singularGradVar_eq_restrict hΩ_sub_B (hw B Metric.isBounded_ball),
        hι.integral_map
          (fun x : B ↦ recessionIntegrand f (singularPolar B w x))]
      exact integral_congr_ae
        (Filter.Eventually.mono (singularPolar_ae_eq_of_le hΩ_sub_B (hw B Metric.isBounded_ball))
          fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [relaxedEnergy_def, relaxedEnergy_def, hac_B_split, hsing_B_split]
    ring
  linarith

/-- **Remark 2.3 (part 2) of Bildhauer–Fuchs (`arXiv:2610.14321`, generalized)**: In the scalar
case `N = 1`, any entire local minimizer `u ∈ BV_loc(ℝ²)` at finite `L^∞`-distance from an affine
plane `v(x) = c₀ + ⟪a, x⟫` must differ from `v` almost everywhere by a constant. -/
theorem uniqueness_near_affine_fin_one
    {f : Matrix (Fin 2) (Fin 1) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    (c₀ : ℝ) (a : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : IsEntireLocalMinimizer f u)
    {M : ℝ}
    (hnear : ∀ᵐ x ∂volume,
      ‖u x - EuclideanSpace.single (0 : Fin 1) (c₀ + ⟪a, x⟫_ℝ)‖ ≤ M) :
    ∃ c : EuclideanSpace ℝ (Fin 1),
      (fun x ↦ u x - EuclideanSpace.single (0 : Fin 1) (c₀ + ⟪a, x⟫_ℝ)) =ᵐ[volume]
        fun _ ↦ c := by
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ EuclideanSpace.single (0 : Fin 1) (c₀ + ⟪a, x⟫_ℝ)
  have hv_cd : ContDiff ℝ 2 v := by
    have hlin : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ c₀ + ⟪a, x⟫_ℝ) :=
      contDiff_const.add (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) a).contDiff
    have hsingle : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm ∘ fun r : ℝ ↦ fun _ : Fin 1 ↦ r := by
      ext r k; fin_cases k; simp
    rw [show v = (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) ∘
        (fun x ↦ c₀ + ⟪a, x⟫_ℝ) from rfl, hsingle]
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.2 fun _ ↦ contDiff_id)).comp hlin
  exact uniqueness_of_isEntireLocalMinimizer hu
    (isEntireLocalMinimizer_affine_fin_one c₀ a) hnear (Or.inr hv_cd)

/-- Every constant function `x ↦ c` is an entire local minimizer of `relaxedEnergy f` for any
target dimension `N` and admissible integrand `f` (establishing joint non-vacuity of
`IsEntireLocalMinimizer` together with `isAdmissibleIntegrand_areaIntegrand` and
`isAdmissibleIntegrand_anisotropicAreaIntegrand`). -/
theorem isEntireLocalMinimizer_const {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    (c : EuclideanSpace ℝ (Fin N)) :
    IsEntireLocalMinimizer f (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) := by
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := fun _ ↦ c
  have hu_cd : ContDiff ℝ 2 u := contDiff_const
  have hgm_u : ∀ x, gradMatrix u x = 0 := fun x ↦ by
    ext j k; simp [u, gradMatrix_apply]
  rw [isEntireLocalMinimizer_iff_isBounded]
  refine ⟨memBVLoc_of_contDiff hu_cd, fun Ω hΩ w _ _ _ _ _ ↦ ?_⟩
  rw [relaxedEnergy_of_contDiff f hu_cd hΩ, relaxedEnergy_def]
  have hu_int_eq : (∫ x in Ω, f (gradMatrix u x)) = ∫ _ : EuclideanSpace ℝ (Fin 2) in Ω, f 0 :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by rw [hgm_u x]
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ f 0) Ω volume :=
    integrableOn_const (hs := hΩ.measure_lt_top.ne)
  have hac_le : (∫ _ : EuclideanSpace ℝ (Fin 2) in Ω, f 0) ≤ ∫ x in Ω, f (acGrad Ω w x) := by
    refine setIntegral_mono_on hconst (integrableOn_comp_acGrad (f := f) hΩ w)
      Ω.isOpen.measurableSet fun x _ ↦ ?_
    have hsup := convex_supporting_ineq (f := f) 0 (acGrad Ω w x)
    rwa [hf.deriv_zero, zero_apply, add_zero] at hsup
  have hsing_nn :
      0 ≤ ∫ x : Ω, recessionIntegrand f (singularPolar Ω w x) ∂(singularGradVar Ω w) :=
    integral_nonneg fun x ↦ recessionIntegrand_nonneg _
  linarith

end ScalarAffineMinimizers

end Papers.arxiv_2610_14321

end
