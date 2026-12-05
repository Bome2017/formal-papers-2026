module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05862.HighDimensional

import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Dependence of Gaussian Blurred Total Variation on Effective Dimension

This module formalizes Section 4.2 (`main.tex:635-657`, proof `main.tex:1817-1869`) of
`arXiv:2602.05862v3`:

1. Exact-support invariance (`thm_blurred_tv_depends_on_eff_dimension_exact`): when `P` and `Q` are
   supported on the `k`-dimensional range of an orthonormal matrix `A ∈ ℝ^{d × k}`,
   `\dtv^{h, \psi_d}(P, Q) = \dtv^{h, \psi_k}(A^\top_\# P, A^\top_\# Q)`.
2. General approximate-support bound (`thm_blurred_tv_depends_on_eff_dimension`): for arbitrary
   distributions `P, Q` with finite projection-residual first moments,
   `|\dtv^{h, \psi_d}(P, Q) - \dtv^{h, \psi_k}(A^\top_\# P, A^\top_\# Q)| ≤
   (\mathbb{E}_P\|X - AA^\top X\|_2 + \mathbb{E}_Q\|Y - AA^\top Y\|_2) / (\sqrt{2\pi} h)`.
3. Empirical effective-dimension invariance (`blurredTvDist_empMeasure_eff_dimension`).
4. Concrete non-vacuity witness (`thm_blurred_tv_depends_on_eff_dimension_witness`).

## Main declarations

- `Papers.«arxiv-2602.05862».thm_blurred_tv_depends_on_eff_dimension_exact`
- `Papers.«arxiv-2602.05862».thm_blurred_tv_depends_on_eff_dimension`
- `Papers.«arxiv-2602.05862».blurredTvDist_empMeasure_eff_dimension`
- `Papers.«arxiv-2602.05862».thm_blurred_tv_depends_on_eff_dimension_witness`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `\label{thm:blurred_tv_depends_on_eff_dimension}` (`main.tex:640-646`, proof
    `main.tex:1838-1869`): `thm_blurred_tv_depends_on_eff_dimension`,
    `thm_blurred_tv_depends_on_eff_dimension_witness`.
  - Exact-support identity (`main.tex:648-651`, proof `main.tex:1817-1836`):
    `thm_blurred_tv_depends_on_eff_dimension_exact`.
  - Empirical invariance (`main.tex:652-654`): `blurredTvDist_empMeasure_eff_dimension`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_05862

section EffectiveDimension

private lemma toEuclideanLin_transpose_mul_self {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (hA : Aᵀ * A = 1) (u : EuclideanSpace ℝ (Fin k)) :
    Aᵀ.toEuclideanLin (A.toEuclideanLin u) = u := by
  change (Matrix.toLpLin 2 2 Aᵀ ∘ₗ Matrix.toLpLin 2 2 A) u = u
  rw [← Matrix.toLpLin_mul 2 2 2 Aᵀ A, hA, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_mul_transpose {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * Aᵀ).toEuclideanLin x = A.toEuclideanLin (Aᵀ.toEuclideanLin x) := by
  change (Matrix.toLpLin 2 2 (A * Aᵀ)) x = (Matrix.toLpLin 2 2 A ∘ₗ Matrix.toLpLin 2 2 Aᵀ) x
  rw [Matrix.toLpLin_mul 2 2 2 A Aᵀ]

private lemma inner_toEuclideanLin {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    ⟪x, A.toEuclideanLin u⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, u⟫_ℝ := by
  change ⟪x, Matrix.toLpLin 2 2 A u⟫_ℝ = ⟪Matrix.toLpLin 2 2 Aᵀ x, u⟫_ℝ
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [dotProduct_comm _ x.ofLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm u.ofLp]

private lemma map_conv_of_addMonoidHom {α β : Type*} [MeasurableSpace α] [AddCommMonoid α]
    [MeasurableAdd₂ α] [MeasurableSpace β] [AddCommMonoid β] [MeasurableAdd₂ β]
    (f : α →+ β) (hf : Measurable f) (μ ν : Measure α) [SFinite ν] :
    (μ ∗ ν).map f = (μ.map f) ∗ (ν.map f) := by
  rw [Measure.conv, Measure.conv, Measure.map_map hf measurable_add]
  have hcomp : (f ∘ fun p : α × α ↦ p.1 + p.2) =
      (fun p : β × β ↦ p.1 + p.2) ∘ Prod.map f f := by ext p; simp [map_add]
  rw [hcomp, ← Measure.map_map measurable_add (hf.prodMap hf), Measure.map_prod_map _ _ hf hf]

private lemma conv_prod_conv {α β : Type*} [MeasurableSpace α] [AddCommMonoid α]
    [MeasurableAdd₂ α] [MeasurableSpace β] [AddCommMonoid β] [MeasurableAdd₂ β]
    (μ₁ μ₂ : Measure α) (ν₁ ν₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    (μ₁.prod ν₁) ∗ (μ₂.prod ν₂) = (μ₁ ∗ μ₂).prod (ν₁ ∗ ν₂) := by
  have hadd : Measurable fun p : (α × β) × (α × β) ↦ p.1 + p.2 :=
    (measurable_fst.fst.add measurable_snd.fst).prodMk (measurable_fst.snd.add measurable_snd.snd)
  refine Measure.ext_prod fun {S T} hS hT ↦ ?_
  have hm1 : Measurable fun a₁ : α ↦ μ₂ ((a₁ + ·) ⁻¹' S) :=
    measurable_measure_prodMk_right ((hS.preimage measurable_add).preimage measurable_swap)
  have hm2 : Measurable fun b₁ : β ↦ ν₂ ((b₁ + ·) ⁻¹' T) :=
    measurable_measure_prodMk_right ((hT.preimage measurable_add).preimage measurable_swap)
  rw [Measure.conv, Measure.map_apply hadd (hS.prod hT),
    Measure.prod_apply ((hS.prod hT).preimage hadd), Measure.prod_prod, Measure.conv,
    Measure.map_apply measurable_add hS, Measure.prod_apply (hS.preimage measurable_add),
    Measure.conv, Measure.map_apply measurable_add hT,
    Measure.prod_apply (hT.preimage measurable_add)]
  have heq (p : α × β) :
      (μ₂.prod ν₂) ((Prod.mk p) ⁻¹' ((fun q : (α × β) × (α × β) ↦ q.1 + q.2) ⁻¹' (S ×ˢ T))) =
        μ₂ ((p.1 + ·) ⁻¹' S) * ν₂ ((p.2 + ·) ⁻¹' T) :=
    Measure.prod_prod ((p.1 + ·) ⁻¹' S) ((p.2 + ·) ⁻¹' T)
  simp_rw [heq]; exact lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable

/-- Exact-support effective-dimension invariance of Gaussian blurred total variation: if `P, Q`
are supported on the `k`-dimensional range of an orthonormal matrix `A`, then
`\dtv^{h, \psi_d}(P, Q) = \dtv^{h, \psi_k}(A^\top_\# P, A^\top_\# Q)`. -/
theorem thm_blurred_tv_depends_on_eff_dimension_exact {d k : ℕ}
    (A : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P (LinearMap.range (Matrix.toEuclideanLin A) : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0)
    (hQ : Q (LinearMap.range (Matrix.toEuclideanLin A) : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0)
    {h : ℝ} (hh : 0 < h) :
    blurredTvDist P Q (gaussianKernel d) h =
      blurredTvDist (P.map Aᵀ.toEuclideanLin) (Q.map Aᵀ.toEuclideanLin) (gaussianKernel k) h := by
  let E := EuclideanSpace ℝ (Fin d); let F := EuclideanSpace ℝ (Fin k)
  let L : F →ₗ[ℝ] E := A.toEuclideanLin; let Lt : E →ₗ[ℝ] F := Aᵀ.toEuclideanLin
  let K : Submodule ℝ E := L.range
  have hLt_meas : Measurable Lt := Lt.continuous_of_finiteDimensional.measurable
  let heK : F ≃ₗᵢ[ℝ] K :=
    { toFun := fun u ↦ ⟨L u, LinearMap.mem_range_self L u⟩
      invFun := fun v ↦ Lt (v : E)
      left_inv := fun u ↦ toEuclideanLin_transpose_mul_self A hA u
      right_inv := fun v ↦ Subtype.ext (by
        rcases v.2 with ⟨u, hu⟩; change L (Lt (v : E)) = (v : E)
        rw [← hu, toEuclideanLin_transpose_mul_self A hA])
      map_add' := fun u₁ u₂ ↦ Subtype.ext (L.map_add u₁ u₂)
      map_smul' := fun r u ↦ Subtype.ext (L.map_smul r u)
      norm_map' := fun u ↦ by
        change ‖L u‖ = ‖u‖
        have hsq : ‖L u‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            inner_toEuclideanLin, toEuclideanLin_transpose_mul_self A hA]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }
  have hK_proj (x : E) : K.starProjection x = L (Lt x) :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self L _)
      fun _ ⟨u, hu⟩ ↦ hu ▸ by rw [inner_sub_left, inner_toEuclideanLin, inner_toEuclideanLin,
        toEuclideanLin_transpose_mul_self A hA, sub_self]
  have hLt_orth (w : Kᗮ) : Lt (w : E) = 0 := by
    have hnorm : ‖Lt (w : E)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin, real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self L _) w.2
    simpa using hnorm
  let φₗ : E ≃ₗ[ℝ] F × Kᗮ :=
    { toFun := fun x ↦ (Lt x, Kᗮ.orthogonalProjectionOnto x)
      invFun := fun p ↦ L p.1 + (p.2 : E)
      left_inv := fun x ↦ by
        dsimp only
        rw [← hK_proj x, Submodule.starProjection_apply, ← Submodule.starProjection_apply K,
          ← Submodule.starProjection_apply Kᗮ,
          Submodule.starProjection_add_starProjection_orthogonal]
      right_inv := fun ⟨u, w⟩ ↦ Prod.ext
        (by dsimp only; rw [map_add, toEuclideanLin_transpose_mul_self A hA, hLt_orth w, add_zero])
        (Subtype.ext (by
          dsimp only
          have hK0 : Kᗮ.starProjection (L u) = 0 :=
            Submodule.eq_starProjection_of_mem_of_inner_eq_zero Kᗮ.zero_mem fun z hz ↦ by
              rw [sub_zero]; exact Submodule.inner_right_of_mem_orthogonal
                (LinearMap.mem_range_self L u) hz
          rw [← Submodule.starProjection_apply Kᗮ, map_add, hK0,
            Submodule.starProjection_eq_self_iff.2 w.2, zero_add]))
      map_add' := fun x y ↦ Prod.ext (Lt.map_add x y) (Kᗮ.orthogonalProjectionOnto.map_add x y)
      map_smul' := fun r x ↦
        Prod.ext (Lt.map_smul r x) (Kᗮ.orthogonalProjectionOnto.map_smul r x) }
  let φ : E ≃ᵐ F × Kᗮ := φₗ.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hcomp_Lt : (Lt : E → F) = (heK.symm : K → F) ∘ K.orthogonalProjectionOnto := by
    ext1 x
    have hproj : K.orthogonalProjectionOnto x = heK (Lt x) := Subtype.ext (by
      change (K.orthogonalProjectionOnto x : E) = L (Lt x)
      rw [← Submodule.starProjection_apply, hK_proj x])
    exact (congrArg (fun v : K ↦ heK.symm v) hproj |>.trans (heK.symm_apply_apply (Lt x))).symm
  have hstd_map : (stdGaussian E).map φ = (stdGaussian F).prod (stdGaussian Kᗮ) := by
    let KK : Fin 2 → Submodule ℝ E := ![K, Kᗮ]
    have hKK : Pairwise fun i j ↦ KK i ⟂ KK j := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
        exact Submodule.isOrtho_orthogonal_right K | exact Submodule.isOrtho_orthogonal_left K
    have hind : IndepFun (fun x : E ↦ Lt x) (fun x : E ↦ Kᗮ.orthogonalProjectionOnto x)
        (stdGaussian E) := by
      rw [hcomp_Lt]
      exact ((TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian
        KK hKK).indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp
          heK.symm.continuous.measurable measurable_id
    have hmp := (indepFun_iff_map_prod_eq_prod_map_map hLt_meas.aemeasurable
      Kᗮ.orthogonalProjectionOnto.continuous.measurable.aemeasurable).1 hind
    have hLt_std : (stdGaussian E).map Lt = stdGaussian F := by
      rw [hcomp_Lt, ← Measure.map_map heK.symm.continuous.measurable
        K.orthogonalProjectionOnto.continuous.measurable,
        Submodule.map_orthogonalProjectionOnto_stdGaussian K, stdGaussian_map heK.symm]
    rw [hLt_std, Submodule.map_orthogonalProjectionOnto_stdGaussian Kᗮ] at hmp; exact hmp
  let ν_orth : Measure Kᗮ := (stdGaussian Kᗮ).map (h • ·)
  have hprob_ν : IsProbabilityMeasure ν_orth :=
    (Measure.isProbabilityMeasure_map_iff (continuous_const_smul h).measurable.aemeasurable).2
      inferInstance
  have hρd_map : (scaledKernelMeasure (gaussianKernel d) h).map φ =
      (scaledKernelMeasure (gaussianKernel k) h).prod ν_orth := by
    rw [scaledKernelMeasure_def, kernelMeasure_gaussianKernel,
      scaledKernelMeasure_def, kernelMeasure_gaussianKernel,
      Measure.map_map φ.measurable (continuous_const_smul h).measurable]
    have hcomm : (φ : E → F × Kᗮ) ∘ (h • ·) = Prod.map (h • ·) (h • ·) ∘ φ := by
      ext1 x
      exact Prod.ext (Lt.map_smul h x) (Subtype.ext
        (congrArg Subtype.val (Kᗮ.orthogonalProjectionOnto.map_smul h x)))
    rw [hcomm, ← Measure.map_map ((continuous_const_smul h).measurable.prodMap
      (continuous_const_smul h).measurable) φ.measurable, hstd_map,
      ← Measure.map_prod_map _ _ (continuous_const_smul h).measurable
        (continuous_const_smul h).measurable]
  have hR_map (R : Measure E) [IsProbabilityMeasure R] (hR : R (K : Set E)ᶜ = 0) :
      R.map φ = (R.map Lt).prod (Measure.dirac (0 : Kᗮ)) := by
    have hae : ∀ᵐ x ∂R, φ x = (Lt x, (0 : Kᗮ)) := by
      filter_upwards [ae_iff.2 hR] with x hx
      refine Prod.ext rfl (Subtype.ext ?_)
      change (Kᗮ.orthogonalProjectionOnto x : E) = 0
      rw [← Submodule.starProjection_apply Kᗮ]
      exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero Kᗮ.zero_mem fun w hw ↦ by
        rw [sub_zero]; exact Submodule.inner_right_of_mem_orthogonal hx hw
    rw [Measure.map_congr hae]
    refine (Measure.ext_prod fun {S T} hS hT ↦ ?_).symm
    rw [Measure.prod_prod, Measure.map_apply (hLt_meas.prodMk measurable_const) (hS.prod hT),
      Measure.map_apply hLt_meas hS, Measure.dirac_apply' _ hT]
    by_cases h0 : (0 : Kᗮ) ∈ T
    · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one]; congr 1; ext x; simp [h0]
    · rw [Set.indicator_of_notMem h0, mul_zero,
        show (fun x : E ↦ (Lt x, (0 : Kᗮ))) ⁻¹' (S ×ˢ T) = ∅ by ext x; simp [h0], measure_empty]
  have := (isKernel_gaussianKernel d).isProbabilityMeasure_scaledKernelMeasure h
  have := (isKernel_gaussianKernel k).isProbabilityMeasure_scaledKernelMeasure h
  have := (Measure.isProbabilityMeasure_map_iff hLt_meas.aemeasurable).2 ‹IsProbabilityMeasure P›
  have := (Measure.isProbabilityMeasure_map_iff hLt_meas.aemeasurable).2 ‹IsProbabilityMeasure Q›
  have hφ_coe : (φ : E → F × Kᗮ) = φₗ.toLinearMap.toAddMonoidHom := rfl
  rw [blurredTvDist_of_pos _ _ _ hh, blurredTvDist_of_pos _ _ _ hh,
    ← probTvDist_map_eq_of_measurableEquiv φ]
  simp_rw [hφ_coe]
  rw [map_conv_of_addMonoidHom φₗ.toLinearMap.toAddMonoidHom φ.measurable P _,
    map_conv_of_addMonoidHom φₗ.toLinearMap.toAddMonoidHom φ.measurable Q _]
  simp_rw [← hφ_coe]
  rw [hR_map P hP, hR_map Q hQ, hρd_map, conv_prod_conv, conv_prod_conv,
    Measure.dirac_zero_conv, probTvDist_prod_right]

private lemma map_proj_support_null {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (R : Measure (EuclideanSpace ℝ (Fin d))) :
    (R.map (A * Aᵀ).toEuclideanLin)
      (LinearMap.range (Matrix.toEuclideanLin A) : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let K : Submodule ℝ E := LinearMap.range (Matrix.toEuclideanLin A)
  have hproj : Measurable ((A * Aᵀ).toEuclideanLin : E → E) :=
    (A * Aᵀ).toEuclideanLin.continuous_of_finiteDimensional.measurable
  rw [Measure.map_apply hproj K.isClosed_of_finiteDimensional.measurableSet.compl]
  have hempty : ((A * Aᵀ).toEuclideanLin : E → E) ⁻¹' (K : Set E)ᶜ = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, Set.mem_empty_iff_false,
      iff_false, not_not, K]
    rw [toEuclideanLin_mul_transpose]
    exact LinearMap.mem_range_self _ _
  rw [hempty, measure_empty]

private lemma map_transpose_map_proj {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1)
    (R : Measure (EuclideanSpace ℝ (Fin d))) :
    (R.map (A * Aᵀ).toEuclideanLin).map Aᵀ.toEuclideanLin = R.map Aᵀ.toEuclideanLin := by
  have hproj : Measurable (A * Aᵀ).toEuclideanLin :=
    (A * Aᵀ).toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hLt : Measurable Aᵀ.toEuclideanLin :=
    Aᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  rw [Measure.map_map hLt hproj]
  congr 1; ext1 x
  change Aᵀ.toEuclideanLin ((A * Aᵀ).toEuclideanLin x) = Aᵀ.toEuclideanLin x
  rw [toEuclideanLin_mul_transpose, toEuclideanLin_transpose_mul_self A hA]

private lemma blurredTvDist_map_proj_le {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R]
    (hR_int : Integrable (fun x ↦ ‖x - (A * Aᵀ).toEuclideanLin x‖) R)
    {h : ℝ} (hh : 0 < h) :
    blurredTvDist R (R.map (A * Aᵀ).toEuclideanLin) (gaussianKernel d) h ≤
      (∫ x, ‖x - (A * Aᵀ).toEuclideanLin x‖ ∂R) / (√(2 * Real.pi) * h) := by
  let E := EuclideanSpace ℝ (Fin d)
  let proj : E →ₗ[ℝ] E := (A * Aᵀ).toEuclideanLin
  have hproj : Measurable proj := proj.continuous_of_finiteDimensional.measurable
  have hψ := isKernel_gaussianKernel d
  let ρ := scaledKernelMeasure (gaussianKernel d) h
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have := (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).2 ‹IsProbabilityMeasure R›
  let g : E → E × E := fun x ↦ (x, proj x)
  have hg : Measurable g := measurable_id.prodMk hproj
  let π : Measure (E × E) := R.map g
  have hπ1 : π.fst = R := by
    rw [Measure.fst, Measure.map_map measurable_fst hg]; exact Measure.map_id
  have hπ2 : π.snd = R.map proj := by
    rw [Measure.snd, Measure.map_map measurable_snd hg]; rfl
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 ‹IsProbabilityMeasure R›
  have hint_π : Integrable (fun p : E × E ↦
      probTvDist (Measure.dirac p.1 ∗ ρ) (Measure.dirac p.2 ∗ ρ)) π := by
    rw [show (fun p : E × E ↦ probTvDist (Measure.dirac p.1 ∗ ρ) (Measure.dirac p.2 ∗ ρ)) =
        fun p ↦ shiftModulus (gaussianKernel d) (h⁻¹ • (p.1 - p.2)) by
      ext p; rw [← blurredTvDist_of_pos (Measure.dirac p.1) (Measure.dirac p.2) _ hh,
        blurredTvDist_dirac_dirac hψ hh p.1 p.2]]
    refine Integrable.of_bound ((measurable_shiftModulus hψ).comp
      ((continuous_const_smul h⁻¹).measurable.comp
        (measurable_fst.sub measurable_snd))).aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (shiftModulus_nonneg _ _)]; exact shiftModulus_le_one hψ _
  have hsm_meas : AEStronglyMeasurable
      (fun p : E × E ↦ shiftModulus (gaussianKernel d) (h⁻¹ • (p.1 - p.2))) π :=
    ((measurable_shiftModulus hψ).comp
      ((continuous_const_smul h⁻¹).measurable.comp
        (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  have hsm_int_R : Integrable
      (fun x : E ↦ shiftModulus (gaussianKernel d) (h⁻¹ • (x - proj x))) R := by
    refine Integrable.of_bound ((measurable_shiftModulus hψ).comp
      ((continuous_const_smul h⁻¹).measurable.comp
        (measurable_id.sub hproj))).aestronglyMeasurable 1 (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (shiftModulus_nonneg _ _)]; exact shiftModulus_le_one hψ _
  have hrhs_eq : (fun x : E ↦ ‖h⁻¹ • (x - proj x)‖ / √(2 * Real.pi)) =
      fun x : E ↦ (√(2 * Real.pi) * h)⁻¹ * ‖x - proj x‖ := by
    ext x
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hh).le]
    ring
  have hrhs_int : Integrable (fun x : E ↦ ‖h⁻¹ • (x - proj x)‖ / √(2 * Real.pi)) R := by
    rw [hrhs_eq]
    exact hR_int.const_mul _
  rw [blurredTvDist_of_pos _ _ _ hh]
  calc probTvDist (R ∗ ρ) ((R.map proj) ∗ ρ)
      ≤ ∫ p : E × E, probTvDist (Measure.dirac p.1 ∗ ρ) (Measure.dirac p.2 ∗ ρ) ∂π :=
        probTvDist_conv_le_integral_coupling R (R.map proj) ρ π hπ1 hπ2 hint_π
    _ = ∫ p : E × E, shiftModulus (gaussianKernel d) (h⁻¹ • (p.1 - p.2)) ∂π := by
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only
        rw [← blurredTvDist_of_pos (Measure.dirac p.1) (Measure.dirac p.2) _ hh,
          blurredTvDist_dirac_dirac hψ hh p.1 p.2]
    _ = ∫ x, shiftModulus (gaussianKernel d) (h⁻¹ • (x - proj x)) ∂R :=
        integral_map hg.aemeasurable hsm_meas
    _ ≤ ∫ x, ‖h⁻¹ • (x - proj x)‖ / √(2 * Real.pi) ∂R :=
        integral_mono hsm_int_R hrhs_int fun x ↦ shiftModulus_gaussianKernel_le d _
    _ = (∫ x, ‖x - proj x‖ ∂R) / (√(2 * Real.pi) * h) := by
        rw [hrhs_eq, integral_const_mul, div_eq_inv_mul, mul_comm]

/-- Effective-dimension approximation theorem (`\label{thm:blurred_tv_depends_on_eff_dimension}`):
for any `h > 0`, probability measures `P, Q` on `ℝ^d` with integrable projection residuals, and
orthonormal matrix `A ∈ ℝ^{d × k}`,
`|\dtv^{h,\psi_d}(P, Q) - \dtv^{h,\psi_k}(A^\top_\# P, A^\top_\# Q)| ≤
(\mathbb{E}_P\|X - AA^\top X\|_2 + \mathbb{E}_Q\|Y - AA^\top Y\|_2) / (\sqrt{2\pi} h)`. -/
theorem thm_blurred_tv_depends_on_eff_dimension {d k : ℕ}
    (A : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP_int : Integrable (fun x ↦ ‖x - (A * Aᵀ).toEuclideanLin x‖) P)
    (hQ_int : Integrable (fun y ↦ ‖y - (A * Aᵀ).toEuclideanLin y‖) Q)
    {h : ℝ} (hh : 0 < h) :
    |blurredTvDist P Q (gaussianKernel d) h -
        blurredTvDist (P.map Aᵀ.toEuclideanLin) (Q.map Aᵀ.toEuclideanLin) (gaussianKernel k) h| ≤
      ((∫ x, ‖x - (A * Aᵀ).toEuclideanLin x‖ ∂P) +
        (∫ y, ‖y - (A * Aᵀ).toEuclideanLin y‖ ∂Q)) / (√(2 * Real.pi) * h) := by
  let E := EuclideanSpace ℝ (Fin d)
  let proj : E →ₗ[ℝ] E := (A * Aᵀ).toEuclideanLin
  have hproj : Measurable proj := proj.continuous_of_finiteDimensional.measurable
  let P' : Measure E := P.map proj
  let Q' : Measure E := Q.map proj
  have := (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).2 ‹IsProbabilityMeasure P›
  have := (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).2 ‹IsProbabilityMeasure Q›
  have hψ := isKernel_gaussianKernel d
  have hexact : blurredTvDist P' Q' (gaussianKernel d) h =
      blurredTvDist (P.map Aᵀ.toEuclideanLin) (Q.map Aᵀ.toEuclideanLin) (gaussianKernel k) h := by
    rw [thm_blurred_tv_depends_on_eff_dimension_exact A hA P' Q'
      (map_proj_support_null A P) (map_proj_support_null A Q) hh,
      map_transpose_map_proj A hA P, map_transpose_map_proj A hA Q]
  have htri1 : blurredTvDist P Q (gaussianKernel d) h - blurredTvDist P' Q' (gaussianKernel d) h ≤
      blurredTvDist P P' (gaussianKernel d) h + blurredTvDist Q Q' (gaussianKernel d) h := by
    have h1 := blurredTvDist_triangle P P' Q hψ h
    have h2 := blurredTvDist_triangle P' Q' Q hψ h
    rw [blurredTvDist_comm Q' Q] at h2
    linarith
  have htri2 : blurredTvDist P' Q' (gaussianKernel d) h - blurredTvDist P Q (gaussianKernel d) h ≤
      blurredTvDist P P' (gaussianKernel d) h + blurredTvDist Q Q' (gaussianKernel d) h := by
    have h1 := blurredTvDist_triangle P' P Q' hψ h
    have h2 := blurredTvDist_triangle P Q Q' hψ h
    rw [blurredTvDist_comm P' P] at h1
    linarith
  rw [← hexact, abs_le]
  have hbd : blurredTvDist P P' (gaussianKernel d) h + blurredTvDist Q Q' (gaussianKernel d) h ≤
      ((∫ x, ‖x - proj x‖ ∂P) + (∫ y, ‖y - proj y‖ ∂Q)) / (√(2 * Real.pi) * h) := by
    rw [add_div]
    exact add_le_add (blurredTvDist_map_proj_le A P hP_int hh)
      (blurredTvDist_map_proj_le A Q hQ_int hh)
  exact ⟨by linarith, by linarith⟩

/-- Empirical effective-dimension invariance: if samples `x, y` lie in the `k`-dimensional range of
an orthonormal matrix `A`, then
`\dtv^{h,\psi_d}(\Ph_n, \Qh_m) = \dtv^{h,\psi_k}(A^\top \Ph_n, A^\top \Qh_m)`. -/
theorem blurredTvDist_empMeasure_eff_dimension {d k n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (A : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin m → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i, x i ∈ LinearMap.range (Matrix.toEuclideanLin A))
    (hy : ∀ j, y j ∈ LinearMap.range (Matrix.toEuclideanLin A))
    {h : ℝ} (hh : 0 < h) :
    blurredTvDist (empMeasure x) (empMeasure y) (gaussianKernel d) h =
      blurredTvDist (empMeasure (fun i ↦ Aᵀ.toEuclideanLin (x i)))
        (empMeasure (fun j ↦ Aᵀ.toEuclideanLin (y j))) (gaussianKernel k) h := by
  let E := EuclideanSpace ℝ (Fin d)
  have := isProbabilityMeasure_empMeasure hn x; have := isProbabilityMeasure_empMeasure hm y
  let K : Submodule ℝ E := LinearMap.range (Matrix.toEuclideanLin A)
  have hK_null {r : ℕ} (hr : 1 ≤ r) (z : Fin r → E) (hz : ∀ i, z i ∈ K) :
      (empMeasure z) (K : Set E)ᶜ = 0 := by
    have := isProbabilityMeasure_empMeasure hr z
    have hind : ∫ w, (K : Set E)ᶜ.indicator (1 : E → ℝ) w ∂empMeasure z = 0 := by
      rw [integral_empMeasure]
      simp [fun i ↦ Set.indicator_of_notMem (Set.notMem_compl_iff.2 (hz i)) (1 : E → ℝ)]
    rw [integral_indicator_one K.isClosed_of_finiteDimensional.measurableSet.compl,
      measureReal_def] at hind
    exact (ENNReal.toReal_eq_zero_iff _).1 hind |>.resolve_right (measure_ne_top _ _)
  have hmap_emp {r : ℕ} (z : Fin r → E) :
      (empMeasure z).map Aᵀ.toEuclideanLin = empMeasure (fun i ↦ Aᵀ.toEuclideanLin (z i)) := by
    rw [empMeasure_def, empMeasure_def, ← MeasureTheory.FiniteMeasure.toMeasure_map,
      TauCeti.Probability.map_empiricalFiniteMeasure
        Aᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable z]
    rfl
  rw [thm_blurred_tv_depends_on_eff_dimension_exact A hA (empMeasure x) (empMeasure y)
    (hK_null hn x hx) (hK_null hm y hy) hh, hmap_emp x, hmap_emp y]

/-- Non-vacuity witness for `thm_blurred_tv_depends_on_eff_dimension`: projection from `ℝ²` onto
the first coordinate axis with `P = \delta_{e_0}` and `Q = \delta_{e_0 + e_1}` at `h = 1`. -/
theorem thm_blurred_tv_depends_on_eff_dimension_witness :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q),
      Aᵀ * A = 1 ∧ P ≠ Q ∧
        Integrable (fun x ↦ ‖x - (A * Aᵀ).toEuclideanLin x‖) P ∧
        Integrable (fun y ↦ ‖y - (A * Aᵀ).toEuclideanLin y‖) Q ∧
        |blurredTvDist P Q (gaussianKernel 2) 1 -
          blurredTvDist (P.map Aᵀ.toEuclideanLin) (Q.map Aᵀ.toEuclideanLin)
            (gaussianKernel 1) 1| ≤
          ((∫ x, ‖x - (A * Aᵀ).toEuclideanLin x‖ ∂P) +
            (∫ y, ‖y - (A * Aᵀ).toEuclideanLin y‖ ∂Q)) / (√(2 * Real.pi) * 1) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : E := EuclideanSpace.single (1 : Fin 2) 1
  let P : Measure E := Measure.dirac e₀
  let Q : Measure E := Measure.dirac (e₀ + e₁)
  have hA : Aᵀ * A = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply]
  have hne_pt : e₀ ≠ e₀ + e₁ := by
    intro h
    have h1 : e₀ 1 = (e₀ + e₁) 1 := congrArg (fun x : E ↦ x 1) h
    have hadd : (e₀ + e₁) 1 = e₀ 1 + e₁ 1 := rfl
    rw [hadd] at h1
    simp [e₀, e₁] at h1
  have hPQ : P ≠ Q := by
    intro h
    have h0 := congrArg (fun μ : Measure E ↦ μ {e₀}) h
    simp [P, Q, Measure.dirac_apply', hne_pt] at h0
  have hP_int : Integrable (fun x ↦ ‖x - (A * Aᵀ).toEuclideanLin x‖) P :=
    integrable_dirac (by simp)
  have hQ_int : Integrable (fun y ↦ ‖y - (A * Aᵀ).toEuclideanLin y‖) Q :=
    integrable_dirac (by simp)
  exact ⟨A, P, Q, inferInstance, inferInstance, hA, hPQ, hP_int, hQ_int,
    thm_blurred_tv_depends_on_eff_dimension A hA P Q hP_int hQ_int one_pos⟩

end EffectiveDimension

end Papers.arxiv_2602_05862
