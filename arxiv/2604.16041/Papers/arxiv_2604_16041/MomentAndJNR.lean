module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Alejandro Varela, "Best
   approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials",
   arXiv:2604.16041, https://arxiv.org/abs/2604.16041. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2604_16041.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Subspace Moments, Joint Numerical Ranges, and Basis Change

Distance formulation of $\mathcal{B}$-minimality, equivalent characterizations of the subspace
moment $m_S$, basic convexity/compactness/non-vanishing properties of $m_S$, its exposed-face
relation to the compressed joint numerical range, and orthogonal basis-change covariance for
`arXiv:2604.16041` (*Best approximants relative to a C$^*$-subalgebra, joint numerical range and
subdifferentials* by Tamara Bottazzi and Alejandro Varela).

## Main declarations

- **Section 1 distance and Hermitian reduction**: `isMinimal_iff_metric_infDist`,
  `metric_infDist_eq_isHermitian`.
- **Orthogonal projection helpers**: `projMatrix_top`, `projMatrix_bot`, `projMatrix_orthogonal`,
  `projMatrix_add_projMatrix_orthogonal`, `projMatrix_mul_projMatrix_orthogonal`,
  `projMatrix_orthogonal_mul_projMatrix`.
- **Equivalent formulas and exposed-face property for `subspaceMoment`**:
  `subspaceMoment_eq_image_subspaceDensityMatrices`,
  `subspaceMoment_eq_image_subspaceDensityMatrices_left`,
  `subspaceMoment_eq_convexHull_rankOneDensity`, `subspaceMoment_eq_convexHull_inner`,
  `jointNumericalRangeDensity_proj_eq_unitInterval_smul_subspaceMoment`,
  `sum_re_trace_mul_le_one_of_mem_jointNumericalRangeDensity_proj`,
  `subspaceMoment_eq_jointNumericalRangeDensity_proj_inter_hyperplane`,
  `subspaceMoment_exposed_face`, `subspaceMoment_isExtreme`.
- **Properties of `subspaceMoment`**: `subspaceMoment_subset_jointNumericalRangeDensity`,
  `zero_not_mem_subspaceMoment_iff`, `zero_not_mem_subspaceMoment_of_one_mem`,
  `convex_subspaceMoment`, `isCompact_subspaceMoment`.
- **Basis change**: `subspaceMoment_basisChange`, `jointNumericalRangeDensity_proj_basisChange`,
  `jointNumericalRangeDensity_basisChange`.

## Source correspondence

Corresponds to `JNR_general_10_unificado.tex`, Sections 1--2:
- Section 1 distance identity and Hermitian reduction (`dist(A, ℬ) = ‖A‖`, `dist(A, ℬ) =
  dist(A, ℬ^h)`).
- Lemma 1 (`\label{lema properties of ms}`), items 1--3 (with item 2 repaired to require
  `∀ x ∈ S, x ≠ 0 → ∃ C ∈ ℬ, C x ≠ 0`).
- Proposition 1 (`\label{prop 1}`), items 1--6, and the Remark following it (with item 5
  repaired by `S ≠ ⊤` and item 6 repaired by `1 ∈ ℬ` and `∑ Re(tr(B_k)) x_k = 1`).
- Proposition 2 (`\label{propo: change of basis moment}`), equations
  `\label{change of basis moment}` and `\label{change of basis jnr}` (proved unconditionally for
  every subspace `S`, including `S = ⊥` and `S = ⊤`).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2604_16041

/-! ### 1. Distance Formulation and Hermitian Reduction -/

section DistanceAndHermitian

open scoped Matrix.Norms.L2Operator

private lemma hermitianPart_neg {ι : Type*} (B : Matrix ι ι ℂ) :
    hermitianPart (-B) = -hermitianPart B := by
  ext i j
  simp only [hermitianPart_apply, Matrix.neg_apply, star_neg]
  ring

/-- A matrix `A` is `ℬ`-minimal if and only if its spectral distance to `ℬ` equals `‖A‖`. -/
theorem isMinimal_iff_metric_infDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {A : Matrix ι ι ℂ} :
    IsMinimal ℬ A ↔ Metric.infDist A (ℬ : Set (Matrix ι ι ℂ)) = ‖A‖ := by
  have hne : (ℬ : Set (Matrix ι ι ℂ)).Nonempty := ⟨0, zero_mem ℬ⟩
  have hle : Metric.infDist A (ℬ : Set (Matrix ι ι ℂ)) ≤ ‖A‖ := by
    simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := A) (zero_mem ℬ)
  rw [IsMinimal_def]
  constructor
  · intro hmin
    refine le_antisymm hle ((Metric.le_infDist hne).mpr fun B hB ↦ ?_)
    have hneg : ‖A‖ ≤ ‖A + (-B)‖ := hmin (-B) (neg_mem hB)
    simpa [dist_eq_norm, sub_eq_add_neg] using hneg
  · intro hdist B hB
    have hB_le : Metric.infDist A (ℬ : Set (Matrix ι ι ℂ)) ≤ dist A (-B) :=
      Metric.infDist_le_dist_of_mem (x := A) (neg_mem hB)
    rw [hdist, dist_eq_norm, sub_neg_eq_add] at hB_le
    exact hB_le

/-- For Hermitian `A`, the spectral distance from `A` to `ℬ` equals the distance from `A` to the
Hermitian elements of `ℬ`. -/
theorem metric_infDist_eq_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Metric.infDist A (ℬ : Set (Matrix ι ι ℂ)) =
      Metric.infDist A {B ∈ ℬ | B.IsHermitian} := by
  have hneℬ : (ℬ : Set (Matrix ι ι ℂ)).Nonempty := ⟨0, zero_mem ℬ⟩
  have hneH : ({B ∈ ℬ | B.IsHermitian} : Set (Matrix ι ι ℂ)).Nonempty :=
    ⟨0, zero_mem ℬ, isHermitian_zero⟩
  refine le_antisymm ?_ ?_
  · exact Metric.infDist_le_infDist_of_subset (fun _ h ↦ h.1) hneH
  · refine (Metric.le_infDist hneℬ).mpr fun B hB ↦ ?_
    have hmem : hermitianPart B ∈ {C ∈ ℬ | C.IsHermitian} :=
      ⟨hermitianPart_mem hB, isHermitian_hermitianPart B⟩
    have hdist_le : dist A (hermitianPart B) ≤ dist A B := by
      have hnorm := l2_opNorm_add_hermitianPart_le hA (-B)
      simpa [dist_eq_norm, sub_eq_add_neg, hermitianPart_neg] using hnorm
    exact (Metric.infDist_le_dist_of_mem hmem).trans hdist_le

end DistanceAndHermitian

/-! ### 2. Orthogonal Projection Matrix Helpers -/

section ProjMatrixHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The projection matrix onto the whole space `⊤` is `1`. -/
@[simp, grind =]
theorem projMatrix_top : projMatrix (⊤ : Submodule ℂ (EuclideanSpace ℂ ι)) = 1 := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι))
  rw [toEuclideanCLM_projMatrix, map_one]
  exact ContinuousLinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top

/-- The projection matrix onto `⊥` is `0`. -/
@[simp, grind =]
theorem projMatrix_bot : projMatrix (⊥ : Submodule ℂ (EuclideanSpace ℂ ι)) = 0 := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι))
  rw [toEuclideanCLM_projMatrix, map_zero]
  exact ContinuousLinearMap.ext fun x ↦ by simp

/-- The projection matrix onto the orthogonal complement `Sᗮ` is `1 - projMatrix S`. -/
theorem projMatrix_orthogonal (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    projMatrix Sᗮ = 1 - projMatrix S := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι))
  rw [toEuclideanCLM_projMatrix, map_sub, map_one, toEuclideanCLM_projMatrix]
  exact Submodule.starProjection_orthogonal' S

/-- Complementary orthogonal projections sum to `1`. -/
theorem projMatrix_add_projMatrix_orthogonal (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    projMatrix S + projMatrix Sᗮ = 1 := by
  rw [projMatrix_orthogonal S, add_sub_cancel]

/-- `projMatrix S * projMatrix Sᗮ = 0`. -/
@[simp]
theorem projMatrix_mul_projMatrix_orthogonal (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    projMatrix S * projMatrix Sᗮ = 0 := by
  rw [projMatrix_orthogonal S, mul_sub, mul_one, projMatrix_mul_self, sub_self]

/-- `projMatrix Sᗮ * projMatrix S = 0`. -/
@[simp]
theorem projMatrix_orthogonal_mul_projMatrix (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    projMatrix Sᗮ * projMatrix S = 0 := by
  rw [projMatrix_orthogonal S, sub_mul, one_mul, projMatrix_mul_self, sub_self]

private lemma coordProjMap_proj {t : ℕ} (S : Submodule ℂ (EuclideanSpace ℂ ι))
    (B : Fin t → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    coordProjMap (fun k ↦ projMatrix S * B k * projMatrix S) ρ =
      coordProjMap B (projMatrix S * ρ * projMatrix S) := by
  ext k
  simp only [coordProjMap_apply]
  have htr : (ρ * (projMatrix S * B k * projMatrix S)).trace =
      (projMatrix S * ρ * projMatrix S * B k).trace := by
    rw [show ρ * (projMatrix S * B k * projMatrix S) = (ρ * projMatrix S * B k) * projMatrix S
        by simp [Matrix.mul_assoc], trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [htr]

private lemma posSemidef_projMatrix_mul_mul_projMatrix
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (projMatrix S * ρ * projMatrix S).PosSemidef := by
  have hP : (projMatrix S)ᴴ = projMatrix S := (projMatrix_isHermitian S).eq
  have hrew : projMatrix S * ρ * projMatrix S = (projMatrix S)ᴴ * ρ * projMatrix S := by
    rw [hP]
  rw [hrew]
  exact hρ.conjTranspose_mul_mul_same (projMatrix S)

private lemma projMatrix_mul_mul_projMatrix_trace_mem_Icc
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ densityMatrices ι) :
    ((projMatrix S * ρ * projMatrix S).trace).re ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hρ_psd, hρ_tr⟩ := mem_densityMatrices_iff.mp hρ
  have hS_psd := posSemidef_projMatrix_mul_mul_projMatrix S hρ_psd
  have hO_psd := posSemidef_projMatrix_mul_mul_projMatrix Sᗮ hρ_psd
  have hS_nonneg : 0 ≤ ((projMatrix S * ρ * projMatrix S).trace).re :=
    (RCLike.nonneg_iff.mp hS_psd.trace_nonneg).1
  have hO_nonneg : 0 ≤ ((projMatrix Sᗮ * ρ * projMatrix Sᗮ).trace).re :=
    (RCLike.nonneg_iff.mp hO_psd.trace_nonneg).1
  have hsum : (projMatrix S * ρ * projMatrix S).trace +
      (projMatrix Sᗮ * ρ * projMatrix Sᗮ).trace = 1 := by
    have h1 : (projMatrix S * ρ * projMatrix S).trace = (projMatrix S * ρ).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, projMatrix_mul_self]
    have h2 : (projMatrix Sᗮ * ρ * projMatrix Sᗮ).trace = (projMatrix Sᗮ * ρ).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, projMatrix_mul_self]
    rw [h1, h2, ← trace_add, ← add_mul, projMatrix_add_projMatrix_orthogonal, one_mul, hρ_tr]
  have hsum_re : ((projMatrix S * ρ * projMatrix S).trace).re +
      ((projMatrix Sᗮ * ρ * projMatrix Sᗮ).trace).re = 1 := by
    simpa [Complex.add_re] using congrArg Complex.re hsum
  exact ⟨hS_nonneg, by linarith⟩

end ProjMatrixHelpers

/-! ### 3. Equivalent Formulas for `subspaceMoment` and Exposed Face Property -/

section PropOne

/-- Equivalence between the orthonormal-basis definition of `subspaceMoment` and the image of
`subspaceDensityMatrices S` under `coordProjMap B`. -/
theorem subspaceMoment_eq_image_subspaceDensityMatrices {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Fin t → Matrix ι ι ℂ) :
    subspaceMoment S B = coordProjMap B '' subspaceDensityMatrices S := by
  apply Set.Subset.antisymm
  · rw [subspaceMoment_def]
    refine Set.iUnion_subset fun b ↦ ?_
    have hconv : Convex ℝ (coordProjMap B '' subspaceDensityMatrices S) := by
      simpa [coordProjLinearMap_apply] using
        (convex_subspaceDensityMatrices S).linear_image (coordProjLinearMap B)
    refine convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩
    refine ⟨rankOneDensity (b i : EuclideanSpace ℂ ι), ?_, rfl⟩
    exact rankOneDensity_mem_subspaceDensityMatrices (b i).2 (b.norm_eq_one i)
  · rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨b, lam, hlam_nonneg, hlam_sum, hρ_eq⟩ :=
      exists_orthonormalBasis_spectral_subspaceDensityMatrices hρ
    rw [mem_subspaceMoment_iff]
    refine ⟨b, ?_⟩
    have hcoord : coordProjMap B ρ =
        ∑ i, lam i • coordProjMap B (rankOneDensity (b i : EuclideanSpace ℂ ι)) := by
      ext k
      rw [coordProjMap_apply, hρ_eq, Finset.sum_mul, trace_sum, Complex.re_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordProjMap_apply, smul_mul_assoc,
        trace_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.real_smul, Complex.smul_re, smul_eq_mul]
    rw [hcoord]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hlam_nonneg i) hlam_sum
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩

/-- Left-multiplication trace form of `subspaceMoment_eq_image_subspaceDensityMatrices`. -/
theorem subspaceMoment_eq_image_subspaceDensityMatrices_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Fin t → Matrix ι ι ℂ) :
    subspaceMoment S B =
      (fun Y : Matrix ι ι ℂ ↦ fun k ↦ ((B k * Y).trace).re) '' subspaceDensityMatrices S := by
  rw [subspaceMoment_eq_image_subspaceDensityMatrices]
  ext w
  simp only [Set.mem_image]
  constructor <;> rintro ⟨Y, hY, rfl⟩ <;> refine ⟨Y, hY, funext fun k ↦ ?_⟩
  · rw [coordProjMap_apply, trace_mul_comm]
  · rw [coordProjMap_apply, trace_mul_comm]

/-- `subspaceMoment S B` is convex over `ℝ`. -/
theorem convex_subspaceMoment {ι : Type*} [Fintype ι] {t : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Fin t → Matrix ι ι ℂ) :
    Convex ℝ (subspaceMoment S B) := by
  classical
  rw [subspaceMoment_eq_image_subspaceDensityMatrices]
  simpa [coordProjLinearMap_apply] using
    (convex_subspaceDensityMatrices S).linear_image (coordProjLinearMap B)

/-- `subspaceMoment S B` is compact. -/
theorem isCompact_subspaceMoment {ι : Type*} [Fintype ι] {t : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Fin t → Matrix ι ι ℂ) :
    IsCompact (subspaceMoment S B) := by
  classical
  rw [subspaceMoment_eq_image_subspaceDensityMatrices]
  have heq : coordProjMap B '' subspaceDensityMatrices S =
      coordProjCLM B '' subspaceDensityMatrices S := by
    ext w
    simp [coordProjCLM_apply]
  rw [heq]
  exact (isCompact_subspaceDensityMatrices S).image (coordProjCLM B).continuous

/-- `subspaceMoment S B` equals the convex hull of the images of rank-one density matrices of
unit vectors in `S`. -/
theorem subspaceMoment_eq_convexHull_rankOneDensity {ι : Type*} [Fintype ι] {t : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Fin t → Matrix ι ι ℂ) :
    subspaceMoment S B =
      convexHull ℝ ((coordProjMap B ∘ rankOneDensity) ''
        {v : EuclideanSpace ℂ ι | v ∈ S ∧ ‖v‖ = 1}) := by
  classical
  apply Set.Subset.antisymm
  · rw [subspaceMoment_def]
    refine Set.iUnion_subset fun b ↦ convexHull_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨(b i : EuclideanSpace ℂ ι), ⟨(b i).2, b.norm_eq_one i⟩, rfl⟩
  · refine convexHull_min ?_ (convex_subspaceMoment S B)
    rintro _ ⟨v, ⟨hvS, hv1⟩, rfl⟩
    rw [subspaceMoment_eq_image_subspaceDensityMatrices]
    exact ⟨rankOneDensity v, rankOneDensity_mem_subspaceDensityMatrices hvS hv1, rfl⟩

/-- `subspaceMoment S B` equals the convex hull of the real parts of quadratic forms
`⟪v, (B k).toEuclideanLin v⟫_ℂ` on unit vectors `v ∈ S`. -/
theorem subspaceMoment_eq_convexHull_inner {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Fin t → Matrix ι ι ℂ) :
    subspaceMoment S B =
      convexHull ℝ {w : Fin t → ℝ |
        ∃ v ∈ S, ‖v‖ = 1 ∧ ∀ k, w k = (⟪v, (B k).toEuclideanLin v⟫_ℂ).re} := by
  rw [subspaceMoment_eq_convexHull_rankOneDensity]
  congr 1
  ext w
  simp only [Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, ⟨hvS, hv1⟩, rfl⟩
    refine ⟨v, hvS, hv1, fun k ↦ ?_⟩
    rw [coordProjMap_apply, re_trace_rankOneDensity_mul]
  · rintro ⟨v, hvS, hv1, hw⟩
    refine ⟨v, ⟨hvS, hv1⟩, funext fun k ↦ ?_⟩
    rw [coordProjMap_apply, re_trace_rankOneDensity_mul, hw k]

/-- For a nontrivial proper subspace `S` (`0 < finrank ℂ S` and `S ≠ ⊤`), the compressed joint
numerical range equals `{ε • m | ε ∈ [0, 1], m ∈ subspaceMoment S B}`. -/
theorem jointNumericalRangeDensity_proj_eq_unitInterval_smul_subspaceMoment
    {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} {S : Submodule ℂ (EuclideanSpace ℂ ι)}
    (hSpos : 0 < Module.finrank ℂ S) (hSne : S ≠ ⊤) (B : Fin t → Matrix ι ι ℂ) :
    jointNumericalRangeDensity (fun k ↦ projMatrix S * B k * projMatrix S) =
      {w | ∃ ε ∈ Set.Icc (0 : ℝ) 1, ∃ m ∈ subspaceMoment S B, w = ε • m} := by
  obtain ⟨⟨v₀, hv₀S⟩, hv₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hSpos
  have hv₀_ne' : v₀ ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
  let u₀ : EuclideanSpace ℂ ι := (‖v₀‖ : ℂ)⁻¹ • v₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hpos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne'
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']
  have hu₀S : u₀ ∈ S := S.smul_mem _ hv₀S
  have hm₀ : coordProjMap B (rankOneDensity u₀) ∈ subspaceMoment S B := by
    rw [subspaceMoment_eq_image_subspaceDensityMatrices]
    exact ⟨rankOneDensity u₀, rankOneDensity_mem_subspaceDensityMatrices hu₀S hu₀_norm, rfl⟩
  apply Set.Subset.antisymm
  · intro w hw
    rw [mem_jointNumericalRangeDensity_iff] at hw
    obtain ⟨ρ, hρ, hw⟩ := hw
    have hw_eq : w = coordProjMap B (projMatrix S * ρ * projMatrix S) := by
      ext k
      rw [coordProjMap_apply]
      have h1 := congrFun (coordProjMap_proj S B ρ) k
      simp only [coordProjMap_apply] at h1
      exact (hw k).symm.trans h1
    let σ : Matrix ι ι ℂ := projMatrix S * ρ * projMatrix S
    have hρ_psd : ρ.PosSemidef := (mem_densityMatrices_iff.mp hρ).1
    have hσ_psd : σ.PosSemidef := posSemidef_projMatrix_mul_mul_projMatrix S hρ_psd
    let ε : ℝ := (σ.trace).re
    have hε_mem : ε ∈ Set.Icc (0 : ℝ) 1 := projMatrix_mul_mul_projMatrix_trace_mem_Icc S hρ
    have hσ_im : (σ.trace).im = 0 := (RCLike.nonneg_iff.mp hσ_psd.trace_nonneg).2
    rcases eq_or_lt_of_le hε_mem.1 with hε0 | hεpos
    · have hσ_tr0 : σ.trace = 0 := Complex.ext hε0.symm hσ_im
      have hσ0 : σ = 0 := hσ_psd.trace_eq_zero_iff.mp hσ_tr0
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, coordProjMap B (rankOneDensity u₀), hm₀, ?_⟩
      rw [hw_eq, zero_smul]
      change coordProjMap B σ = 0
      rw [hσ0]
      ext k
      simp [coordProjMap_apply]
    · let ρS : Matrix ι ι ℂ := ((ε⁻¹ : ℝ) : ℂ) • σ
      have hρS_psd : ρS.PosSemidef := by
        change ((ε⁻¹ : ℝ) • σ).PosSemidef
        exact hσ_psd.smul (inv_nonneg.mpr hεpos.le)
      have hρS_tr : ρS.trace = 1 := by
        have hσ_tr : σ.trace = (ε : ℂ) := Complex.ext rfl hσ_im
        rw [trace_smul, hσ_tr, smul_eq_mul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hεpos.ne', Complex.ofReal_one]
      have hρS_proj : projMatrix S * ρS = ρS := by
        simp only [ρS, σ, mul_smul_comm, ← Matrix.mul_assoc, projMatrix_mul_self]
      have hρS_mem : ρS ∈ subspaceDensityMatrices S :=
        mem_subspaceDensityMatrices_iff_projMatrix_mul.mpr
          ⟨mem_densityMatrices_iff.mpr ⟨hρS_psd, hρS_tr⟩, hρS_proj⟩
      have hm : coordProjMap B ρS ∈ subspaceMoment S B := by
        rw [subspaceMoment_eq_image_subspaceDensityMatrices]
        exact ⟨ρS, hρS_mem, rfl⟩
      refine ⟨ε, hε_mem, coordProjMap B ρS, hm, ?_⟩
      rw [hw_eq]
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, coordProjMap_apply, ρS, smul_mul_assoc, trace_smul]
      rw [← Complex.real_smul, Complex.smul_re, smul_eq_mul, mul_inv_cancel_left₀ hεpos.ne']
  · rintro w ⟨ε, hε, m, hm, rfl⟩
    rw [subspaceMoment_eq_image_subspaceDensityMatrices] at hm
    obtain ⟨Y, hY, rfl⟩ := hm
    have hO_ne_bot : Sᗮ ≠ ⊥ := by rwa [ne_eq, Submodule.orthogonal_eq_bot_iff]
    obtain ⟨v₁, hv₁S, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hO_ne_bot
    let u₁ : EuclideanSpace ℂ ι := (‖v₁‖ : ℂ)⁻¹ • v₁
    have hu₁_norm : ‖u₁‖ = 1 := by
      have hpos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
    have hu₁S : u₁ ∈ Sᗮ := Sᗮ.smul_mem _ hv₁S
    let τ : Matrix ι ι ℂ := rankOneDensity u₁
    have hτ_mem : τ ∈ subspaceDensityMatrices Sᗮ :=
      rankOneDensity_mem_subspaceDensityMatrices hu₁S hu₁_norm
    let ρ : Matrix ι ι ℂ := ε • Y + (1 - ε) • τ
    have hρ_mem : ρ ∈ densityMatrices ι :=
      convex_densityMatrices ι (subspaceDensityMatrices_subset_densityMatrices S hY)
        (subspaceDensityMatrices_subset_densityMatrices Sᗮ hτ_mem)
        hε.1 (sub_nonneg.mpr hε.2) (add_sub_cancel ε 1)
    have hPτ : projMatrix S * τ = 0 := by
      have hOτ : projMatrix Sᗮ * τ = τ := projMatrix_mul_of_mem_subspaceDensityMatrices hτ_mem
      calc projMatrix S * τ
          = projMatrix S * (projMatrix Sᗮ * τ) := by rw [hOτ]
        _ = (projMatrix S * projMatrix Sᗮ) * τ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [projMatrix_mul_projMatrix_orthogonal, Matrix.zero_mul]
    have hPρP : projMatrix S * ρ * projMatrix S = (ε : ℂ) • Y := by
      change projMatrix S * (ε • Y + (1 - ε) • τ) * projMatrix S = (ε : ℂ) • Y
      rw [← IsScalarTower.algebraMap_smul ℂ ε Y, ← IsScalarTower.algebraMap_smul ℂ (1 - ε) τ,
        Complex.coe_algebraMap]
      simp only [mul_add, mul_smul_comm, smul_mul_assoc, hPτ, smul_zero, add_zero]
      rw [projMatrix_mul_mul_projMatrix_of_mem_subspaceDensityMatrices hY]
    rw [mem_jointNumericalRangeDensity_iff]
    refine ⟨ρ, hρ_mem, fun k ↦ ?_⟩
    have hproj := congrFun (coordProjMap_proj S B ρ) k
    rw [coordProjMap_apply, coordProjMap_apply, hPρP, smul_mul_assoc, trace_smul, smul_eq_mul,
      ← Complex.real_smul, Complex.smul_re, smul_eq_mul] at hproj
    rw [Pi.smul_apply, smul_eq_mul, coordProjMap_apply]
    exact hproj

private lemma one_eq_sum_re_trace_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {B : Fin t → Matrix ι ι ℂ}
    (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ) (hB : IsOrthonormalHermitianBasis ℬ B) :
    (1 : Matrix ι ι ℂ) = ∑ k, (((B k).trace).re : ℂ) • B k := by
  have hexp := eq_sum_re_trace_mul_of_isOrthonormalHermitianBasis hB h1 isHermitian_one
  simpa using hexp

private lemma sum_re_trace_mul_coordProjMap_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {B : Fin t → Matrix ι ι ℂ}
    (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ) (hB : IsOrthonormalHermitianBasis ℬ B) (M : Matrix ι ι ℂ) :
    ∑ k, ((B k).trace).re * coordProjMap B M k = (M.trace).re := by
  have hone := one_eq_sum_re_trace_mul h1 hB
  have htr : M.trace = ∑ k, (((B k).trace).re : ℂ) • (M * B k).trace := by
    calc M.trace
        = (M * (1 : Matrix ι ι ℂ)).trace := by rw [Matrix.mul_one]
      _ = (M * ∑ k, (((B k).trace).re : ℂ) • B k).trace := by nth_rw 1 [hone]
      _ = ∑ k, (((B k).trace).re : ℂ) • (M * B k).trace := by
          rw [Matrix.mul_sum, trace_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, trace_smul]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, ← Complex.real_smul, Complex.smul_re, coordProjMap_apply, smul_eq_mul]

/-- Halfspace bound for the compressed joint numerical range: when `1 ∈ ℬ` and `B` is an
orthonormal Hermitian basis of `ℬ`, every point `w` in the compressed joint numerical range
satisfies `∑ k, ((B k).trace).re * w k ≤ 1`. -/
theorem sum_re_trace_mul_le_one_of_mem_jointNumericalRangeDensity_proj
    {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    {B : Fin t → Matrix ι ι ℂ} (hB : IsOrthonormalHermitianBasis ℬ B)
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) {w : Fin t → ℝ}
    (hw : w ∈ jointNumericalRangeDensity (fun k ↦ projMatrix S * B k * projMatrix S)) :
    ∑ k, ((B k).trace).re * w k ≤ 1 := by
  rw [mem_jointNumericalRangeDensity_iff] at hw
  obtain ⟨ρ, hρ, hρw⟩ := hw
  have hw_eq : w = coordProjMap B (projMatrix S * ρ * projMatrix S) := by
    ext k
    rw [coordProjMap_apply]
    have hproj := congrFun (coordProjMap_proj S B ρ) k
    simp only [coordProjMap_apply] at hproj
    exact (hρw k).symm.trans hproj
  rw [hw_eq, sum_re_trace_mul_coordProjMap_eq h1 hB]
  exact (projMatrix_mul_mul_projMatrix_trace_mem_Icc S hρ).2

/-- When `1 ∈ ℬ` and `B` is an orthonormal Hermitian basis of `ℬ`, `subspaceMoment S B` is the
hyperplane slice `{x | ∑ k, ((B k).trace).re * x k = 1}` of the compressed joint numerical
range. -/
theorem subspaceMoment_eq_jointNumericalRangeDensity_proj_inter_hyperplane
    {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    {B : Fin t → Matrix ι ι ℂ} (hB : IsOrthonormalHermitianBasis ℬ B)
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    subspaceMoment S B =
      jointNumericalRangeDensity (fun k ↦ projMatrix S * B k * projMatrix S) ∩
        {x : Fin t → ℝ | ∑ k, ((B k).trace).re * x k = 1} := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [subspaceMoment_eq_image_subspaceDensityMatrices] at hx
    obtain ⟨Y, hY, rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · rw [mem_jointNumericalRangeDensity_iff]
      refine ⟨Y, subspaceDensityMatrices_subset_densityMatrices S hY, fun k ↦ ?_⟩
      have hproj := congrFun (coordProjMap_proj S B Y) k
      rw [coordProjMap_apply, coordProjMap_apply,
        projMatrix_mul_mul_projMatrix_of_mem_subspaceDensityMatrices hY] at hproj
      rw [coordProjMap_apply]
      exact hproj
    · change ∑ k, ((B k).trace).re * coordProjMap B Y k = 1
      rw [sum_re_trace_mul_coordProjMap_eq h1 hB, (mem_densityMatrices_iff.mp
        (subspaceDensityMatrices_subset_densityMatrices S hY)).2, Complex.one_re]
  · rintro x ⟨hxW, hx_sum⟩
    rw [mem_jointNumericalRangeDensity_iff] at hxW
    obtain ⟨ρ, hρ, hρx⟩ := hxW
    let Y : Matrix ι ι ℂ := projMatrix S * ρ * projMatrix S
    have hx_eq : x = coordProjMap B Y := by
      ext k
      rw [coordProjMap_apply]
      have hproj := congrFun (coordProjMap_proj S B ρ) k
      simp only [coordProjMap_apply] at hproj
      exact (hρx k).symm.trans hproj
    have hY_psd : Y.PosSemidef :=
      posSemidef_projMatrix_mul_mul_projMatrix S (mem_densityMatrices_iff.mp hρ).1
    have hY_im : (Y.trace).im = 0 := (RCLike.nonneg_iff.mp hY_psd.trace_nonneg).2
    have hY_re : (Y.trace).re = 1 := by
      rw [← sum_re_trace_mul_coordProjMap_eq h1 hB Y, ← hx_eq]
      exact hx_sum
    have hY_tr : Y.trace = 1 := Complex.ext hY_re hY_im
    have hY_proj : projMatrix S * Y = Y := by
      simp only [Y, ← Matrix.mul_assoc, projMatrix_mul_self]
    have hY_mem : Y ∈ subspaceDensityMatrices S :=
      mem_subspaceDensityMatrices_iff_projMatrix_mul.mpr
        ⟨mem_densityMatrices_iff.mpr ⟨hY_psd, hY_tr⟩, hY_proj⟩
    rw [subspaceMoment_eq_image_subspaceDensityMatrices]
    exact ⟨Y, hY_mem, hx_eq.symm⟩

/-- `subspaceMoment S B` is an exposed face of the compressed joint numerical range when `1 ∈ ℬ`
and `B` is an orthonormal Hermitian basis of `ℬ`. -/
theorem subspaceMoment_exposed_face
    {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    {B : Fin t → Matrix ι ι ℂ} (hB : IsOrthonormalHermitianBasis ℬ B)
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    IsExposed ℝ (jointNumericalRangeDensity (fun k ↦ projMatrix S * B k * projMatrix S))
      (subspaceMoment S B) := by
  rintro ⟨x₀, hx₀⟩
  let ℓ : StrongDual ℝ (Fin t → ℝ) :=
    ∑ k, ((B k).trace).re • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin t ↦ ℝ) k
  have hℓ (x : Fin t → ℝ) : ℓ x = ∑ k, ((B k).trace).re * x k := by
    simp [ℓ, smul_eq_mul]
  refine ⟨ℓ, ?_⟩
  rw [subspaceMoment_eq_jointNumericalRangeDensity_proj_inter_hyperplane h1 hB S]
  have hx₀' := hx₀
  rw [subspaceMoment_eq_jointNumericalRangeDensity_proj_inter_hyperplane h1 hB S] at hx₀'
  have hx₀_sum : ∑ k, ((B k).trace).re * x₀ k = 1 := hx₀'.2
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hℓ]
  refine ⟨fun ⟨hxW, hxsum⟩ ↦ ⟨hxW, fun y hyW ↦ ?_⟩, fun ⟨hxW, hmax⟩ ↦ ⟨hxW, ?_⟩⟩
  · rw [hxsum]
    exact sum_re_trace_mul_le_one_of_mem_jointNumericalRangeDensity_proj h1 hB S hyW
  · have hle1 : ∑ k, ((B k).trace).re * x k ≤ 1 :=
      sum_re_trace_mul_le_one_of_mem_jointNumericalRangeDensity_proj h1 hB S hxW
    have hge1 : 1 ≤ ∑ k, ((B k).trace).re * x k := by
      have h0 := hmax x₀ hx₀'.1
      linarith
    exact le_antisymm hle1 hge1

/-- `subspaceMoment S B` is an extreme subset (face) of the compressed joint numerical range when
`1 ∈ ℬ` and `B` is an orthonormal Hermitian basis of `ℬ`. -/
theorem subspaceMoment_isExtreme
    {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    {B : Fin t → Matrix ι ι ℂ} (hB : IsOrthonormalHermitianBasis ℬ B)
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    IsExtreme ℝ (jointNumericalRangeDensity (fun k ↦ projMatrix S * B k * projMatrix S))
      (subspaceMoment S B) :=
  (subspaceMoment_exposed_face h1 hB S).isExtreme

end PropOne

/-! ### 4. Properties of `subspaceMoment` -/

section LemmaOne

/-- `subspaceMoment S B` is contained in `jointNumericalRangeDensity B`. -/
theorem subspaceMoment_subset_jointNumericalRangeDensity {ι : Type*} [Fintype ι] {t : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Fin t → Matrix ι ι ℂ) :
    subspaceMoment S B ⊆ jointNumericalRangeDensity B := by
  classical
  rw [subspaceMoment_eq_image_subspaceDensityMatrices, jointNumericalRangeDensity_eq_image]
  rintro w ⟨ρ, hρ, rfl⟩
  exact ⟨ρ, subspaceDensityMatrices_subset_densityMatrices S hρ, coordProjLinearMap_apply B ρ⟩

/-- `0 ∉ subspaceMoment S B` if and only if no nonzero vector in `S` is annihilated by every
matrix in `ℬ`. -/
theorem zero_not_mem_subspaceMoment_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (0 : Fin t → ℝ) ∉ subspaceMoment S B ↔
      ∀ x ∈ S, x ≠ 0 → ∃ C ∈ ℬ, C.toEuclideanLin x ≠ 0 := by
  constructor
  · intro h0 x hxS hxne
    by_contra! hkill
    let v : EuclideanSpace ℂ ι := (‖x‖ : ℂ)⁻¹ • x
    have hv_norm : ‖v‖ = 1 := by
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
    have hvS : v ∈ S := S.smul_mem _ hxS
    have hm : coordProjMap B (rankOneDensity v) ∈ subspaceMoment S B := by
      rw [subspaceMoment_eq_image_subspaceDensityMatrices]
      exact ⟨rankOneDensity v, rankOneDensity_mem_subspaceDensityMatrices hvS hv_norm, rfl⟩
    have hm0 : coordProjMap B (rankOneDensity v) = 0 := by
      ext k
      rw [coordProjMap_apply, re_trace_rankOneDensity_mul]
      have hBk : (B k).toEuclideanLin v = 0 := by
        simp only [v, map_smul, hkill (B k) (hB.mem k), smul_zero]
      simp [hBk]
    rw [hm0] at hm
    exact h0 hm
  · intro hno h0
    rw [subspaceMoment_eq_image_subspaceDensityMatrices] at h0
    obtain ⟨ρ, hρ, hρ0⟩ := h0
    have hρ_psd : ρ.PosSemidef :=
      (mem_densityMatrices_iff.mp (subspaceDensityMatrices_subset_densityMatrices S hρ)).1
    have hρ_orth : ρ ∈ traceOrth ℬ := by
      rw [mem_traceOrth_iff_forall_trace_mul_eq_zero hB]
      intro k
      have hre : ((ρ * B k).trace).re = 0 := by
        have hk := congrFun hρ0 k
        rwa [coordProjMap_apply, Pi.zero_apply] at hk
      have him : ((ρ * B k).trace).im = 0 := by
        have hconj : star (ρ * B k).trace = (ρ * B k).trace := by
          rw [← trace_conjTranspose, conjTranspose_mul, (hB.isHermitian k).eq,
            hρ_psd.isHermitian.eq, trace_mul_comm]
        exact Complex.conj_eq_iff_im.mp hconj
      exact Complex.ext hre him
    obtain ⟨b, w, hw_nonneg, hw_sum, hρ_eq⟩ :=
      exists_orthonormalBasis_spectral_subspaceDensityMatrices hρ
    have hex : ∃ i₀, 0 < w i₀ := by
      by_contra! hle
      have hw0 : ∀ i, w i = 0 := fun i ↦ le_antisymm (hle i) (hw_nonneg i)
      simp [hw0] at hw_sum
    obtain ⟨i₀, hi₀_pos⟩ := hex
    have hbi_ne : (b i₀ : EuclideanSpace ℂ ι) ≠ 0 := by
      intro h0'
      have hn := b.norm_eq_one i₀
      have hb0 : b i₀ = 0 := Subtype.ext h0'
      rw [hb0, norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨C, hC_mem, hC_ne⟩ := hno (b i₀ : EuclideanSpace ℂ ι) (b i₀).2 hbi_ne
    have hCC_mem : Cᴴ * C ∈ ℬ := mul_mem (star_mem hC_mem) hC_mem
    have htr0 : (ρ * (Cᴴ * C)).trace = 0 := (mem_traceOrth_iff.mp hρ_orth) (Cᴴ * C) hCC_mem
    have hsum_eq : ∑ i, w i * ‖C.toEuclideanLin (b i : EuclideanSpace ℂ ι)‖ ^ 2 = 0 := by
      have hC_eq : (ρ * (Cᴴ * C)).trace =
          ∑ i, (w i : ℂ) * (‖C.toEuclideanLin (b i : EuclideanSpace ℂ ι)‖ : ℂ) ^ 2 := by
        conv_lhs => rw [hρ_eq, Finset.sum_mul, trace_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_assoc, trace_smul, smul_eq_mul, trace_rankOneDensity_mul]
        congr 1
        have hmul : (Cᴴ * C).toEuclideanLin (b i : EuclideanSpace ℂ ι) =
            Cᴴ.toEuclideanLin (C.toEuclideanLin (b i : EuclideanSpace ℂ ι)) := by
          rw [← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]
          simp [coe_toEuclideanCLM_eq_toEuclideanLin]
        rw [hmul, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]
        rfl
      rw [hC_eq] at htr0
      have hre0 := congrArg Complex.re htr0
      rw [Complex.re_sum, Complex.zero_re] at hre0
      rw [← hre0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hw_nonneg i) (sq_nonneg _)).mp hsum_eq i₀ (Finset.mem_univ i₀)
    rcases mul_eq_zero.mp hterm_zero with hw0 | hnorm0
    · linarith
    · exact hC_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- If `1 ∈ ℬ` and `B` is an orthonormal Hermitian basis of `ℬ`, then `0 ∉ subspaceMoment S B`. -/
theorem zero_not_mem_subspaceMoment_of_one_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ)
    {B : Fin t → Matrix ι ι ℂ} (hB : IsOrthonormalHermitianBasis ℬ B)
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (0 : Fin t → ℝ) ∉ subspaceMoment S B :=
  (zero_not_mem_subspaceMoment_iff hB S).mpr fun x _ hx ↦ ⟨1, h1, by simpa using hx⟩

end LemmaOne

/-! ### 5. Basis Change in `ℬ` -/

section BasisChange

/-- Change of orthonormal Hermitian basis in `ℬ` transforms `subspaceMoment S` by the orthogonal
matrix `basisChangeMatrix E B`. -/
theorem subspaceMoment_basisChange {ι : Type*} [Fintype ι] {t : ℕ}
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {E B : Fin t → Matrix ι ι ℂ}
    (hE : IsOrthonormalHermitianBasis ℬ E) (hB : IsOrthonormalHermitianBasis ℬ B)
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    subspaceMoment S B = (fun x ↦ basisChangeMatrix E B *ᵥ x) '' subspaceMoment S E := by
  classical
  rw [subspaceMoment_eq_image_subspaceDensityMatrices S B,
    subspaceMoment_eq_image_subspaceDensityMatrices S E, Set.image_image]
  congr 1
  ext ρ k
  exact congrFun (coordProjMap_eq_mulVec_basisChangeMatrix hE hB ρ) k

/-- Change of orthonormal Hermitian basis in `ℬ` transforms the compressed joint numerical range
by the orthogonal matrix `basisChangeMatrix E B`, unconditionally for every subspace `S`. -/
theorem jointNumericalRangeDensity_proj_basisChange {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {E B : Fin t → Matrix ι ι ℂ}
    (hE : IsOrthonormalHermitianBasis ℬ E) (hB : IsOrthonormalHermitianBasis ℬ B)
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    jointNumericalRangeDensity (fun k ↦ projMatrix S * B k * projMatrix S) =
      (fun x ↦ basisChangeMatrix E B *ᵥ x) ''
        jointNumericalRangeDensity (fun k ↦ projMatrix S * E k * projMatrix S) := by
  rw [jointNumericalRangeDensity_eq_image, jointNumericalRangeDensity_eq_image, Set.image_image]
  congr 1
  ext ρ k
  rw [coordProjLinearMap_apply, coordProjLinearMap_apply, coordProjMap_proj, coordProjMap_proj]
  exact congrFun
    (coordProjMap_eq_mulVec_basisChangeMatrix hE hB (projMatrix S * ρ * projMatrix S)) k

/-- Change of orthonormal Hermitian basis in `ℬ` transforms `jointNumericalRangeDensity` by the
orthogonal matrix `basisChangeMatrix E B`. -/
theorem jointNumericalRangeDensity_basisChange {ι : Type*} [Fintype ι] {t : ℕ}
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {E B : Fin t → Matrix ι ι ℂ}
    (hE : IsOrthonormalHermitianBasis ℬ E) (hB : IsOrthonormalHermitianBasis ℬ B) :
    jointNumericalRangeDensity B =
      (fun x ↦ basisChangeMatrix E B *ᵥ x) '' jointNumericalRangeDensity E := by
  classical
  simpa using jointNumericalRangeDensity_proj_basisChange hE hB ⊤

end BasisChange

end Papers.arxiv_2604_16041

end
