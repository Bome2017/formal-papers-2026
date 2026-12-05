module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Nie, "(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces",
arXiv:2610.12165, https://arxiv.org/abs/2610.12165. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.PDE.AlexandrovDirichlet.ExtremalSlope
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import PaperLib.Optimization.Conic.ProperCone
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Shared Geometric Definitions, Cones, Slopes, Transport, and Two-Cones Estimate

Foundational definitions and geometric lemmas for the formalization of Xin Nie, *(In)finiteness of
slopes for Monge-Ampère equations at flat boundary pieces* (arXiv:2610.12165):

1. **Affine isometric splitting and Aleksandrov Monge–Ampère transport**: splitting
   `EuclideanSpace ℝ (Fin n)` orthogonally along a `d`-dimensional affine subspace `L` into
   `WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)))`, together with transport
   of `volume`, `TauCeti.relSubdiff`, `TauCeti.mongeAmpereMeasure`, and Aleksandrov density
   comparison inequalities under arbitrary affine isometries `Φ : E ≃ᵃⁱ[ℝ] F`.
2. **Convex domains, flat boundary pieces, and boundary slopes**: `IsConvexDomain`,
   `IsBoundedConvexDomain`, relative interior `relInterior`, `IsFlatBoundaryPiece`, and
   `HasFiniteSlope` / `HasInfiniteSlope` / `HasFiniteSlopeOn` built on `TauCeti.relSubdiff`.
3. **Convex cones, ridges, proper cones, and Lemma 3.5**: `IsConvexCone`, `coneRidge`,
   `coneRidgeSubmodule`, `IsProperConvexCone`, `IsAffineConvexCone`, separating unit functionals,
   compact hyperplane cross-sections, product splitting, volume-preserving shears into the positive
   orthant, the two-cones distance estimate, and the interior product
   cone construction near a flat boundary piece.

## Main declarations

* `Papers.arxiv_2610_12165.splitAffineIsometryEquiv`,
  `Papers.arxiv_2610_12165.splitAffineIsometryEquiv_apply_base`,
  `Papers.arxiv_2610_12165.splitAffineIsometryEquiv_mem_subspace_iff`,
  `Papers.arxiv_2610_12165.splitAffineIsometryEquiv_image_subspace`,
  `Papers.arxiv_2610_12165.infDist_subspace_eq_norm_snd`.
* `Papers.arxiv_2610_12165.measurePreserving_affineIsometryEquiv`,
  `Papers.arxiv_2610_12165.relSubdiff_comp_affineIsometryEquiv`,
  `Papers.arxiv_2610_12165.mongeAmpereMeasure_comp_affineIsometryEquiv`,
  `Papers.arxiv_2610_12165.withDensity_le_mongeAmpereMeasure_iff_affineIsometryEquiv`,
  `Papers.arxiv_2610_12165.mongeAmpereMeasure_le_withDensity_iff_affineIsometryEquiv`,
  `Papers.arxiv_2610_12165.mongeAmpereMeasure_eq_withDensity_iff_affineIsometryEquiv`.
* `Papers.arxiv_2610_12165.IsConvexDomain`,
  `Papers.arxiv_2610_12165.IsBoundedConvexDomain`,
  `Papers.arxiv_2610_12165.relInterior`,
  `Papers.arxiv_2610_12165.IsFlatBoundaryPiece`,
  `Papers.arxiv_2610_12165.HasFiniteSlope`,
  `Papers.arxiv_2610_12165.HasInfiniteSlope`,
  `Papers.arxiv_2610_12165.HasFiniteSlopeOn`.
* `Papers.arxiv_2610_12165.IsConvexCone`,
  `Papers.arxiv_2610_12165.coneRidge`,
  `Papers.arxiv_2610_12165.coneRidgeSubmodule`,
  `Papers.arxiv_2610_12165.IsProperConvexCone`,
  `Papers.arxiv_2610_12165.IsAffineConvexCone`,
  `Papers.arxiv_2610_12165.exists_mul_norm_le_infEdist_frontier_of_properCone`,
  `Papers.arxiv_2610_12165.exists_mul_norm_le_infDist_frontier_of_properCone`,
  `Papers.arxiv_2610_12165.IsProperConvexCone.exists_mul_norm_le_inner`,
  `Papers.arxiv_2610_12165.exists_open_convex_properCone_subset`.

## Source correspondence

* `Infiniteness_of_slopes.tex`, Section 1 (lines 263–291),
  Section 2.1 (`\label{def_slopes}`, lines 507–586), Section 2.3 (`\label{subsec_coordinates}`,
  lines 687–731), Section 3.1 (`\label{lemma_twocones}`, lines 830–836), and Section 3.2
  (lines 937–943).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_12165

open MeasureTheory Measure Set Filter Metric Module Bornology TauCeti
open scoped Topology ENNReal InnerProductSpace Pointwise

/-! ### 1. Product Euclidean Space, Affine Isometric Splitting, and Measure Transport -/

section Splitting

private def prodLinearIsometryEquiv {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℝ] F₁) (e₂ : E₂ ≃ₗᵢ[ℝ] F₂) :
    WithLp 2 (E₁ × E₂) ≃ₗᵢ[ℝ] WithLp 2 (F₁ × F₂) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).trans
      ((e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv).trans
        (WithLp.linearEquiv 2 ℝ (F₁ × F₂)).symm)
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [e₁.norm_map, e₂.norm_map]

private def splitLinearPart {n d : ℕ} (hd : d ≤ n)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hL : Module.finrank ℝ L.direction = d) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) :=
  have hL_orth : Module.finrank ℝ L.directionᗮ = n - d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L.direction
    rw [finrank_euclideanSpace_fin, hL] at hsum; omega
  L.direction.orthogonalDecomposition.trans (prodLinearIsometryEquiv
    ((stdOrthonormalBasis ℝ L.direction).reindex (finCongr hL)).repr
    ((stdOrthonormalBasis ℝ L.directionᗮ).reindex (finCongr hL_orth)).repr)

/-- Affine isometric equivalence splitting `EuclideanSpace ℝ (Fin n)` along the direction of a
`d`-dimensional affine subspace `L` centered at `x₀` into
`WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d)))`, sending `x₀ ↦ 0` and (for
`x₀ ∈ L`) `L ↦ {p | p.snd = 0}`. -/
def splitAffineIsometryEquiv {n d : ℕ} (hd : d ≤ n)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hL : Module.finrank ℝ L.direction = d) (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (n - d))) :=
  (AffineIsometryEquiv.vaddConst ℝ (-x₀)).trans (splitLinearPart hd L hL).toAffineIsometryEquiv

private lemma splitAffineIsometryEquiv_apply {n d : ℕ} (hd : d ≤ n)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hL : Module.finrank ℝ L.direction = d) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    splitAffineIsometryEquiv hd L hL x₀ x = splitLinearPart hd L hL (x - x₀) := by
  change splitLinearPart hd L hL (x +ᵥ (-x₀)) = splitLinearPart hd L hL (x - x₀)
  rw [vadd_eq_add, sub_eq_add_neg]

/-- The splitting affine isometry sends the base point `x₀` to `0`. -/
@[simp]
theorem splitAffineIsometryEquiv_apply_base {n d : ℕ} (hd : d ≤ n)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hL : Module.finrank ℝ L.direction = d) (x₀ : EuclideanSpace ℝ (Fin n)) :
    splitAffineIsometryEquiv hd L hL x₀ x₀ = 0 := by
  rw [splitAffineIsometryEquiv_apply, sub_self, map_zero]

/-- A point `x` lies in `L` if and only if its transverse coordinate under
`splitAffineIsometryEquiv` vanishes (when centered at `x₀ ∈ L`). -/
theorem splitAffineIsometryEquiv_mem_subspace_iff {n d : ℕ} (hd : d ≤ n)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hL : Module.finrank ℝ L.direction = d) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ L)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ L ↔ (splitAffineIsometryEquiv hd L hL x₀ x).snd = 0 := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, vsub_eq_sub,
    splitAffineIsometryEquiv_apply]
  have hL_orth : Module.finrank ℝ L.directionᗮ = n - d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L.direction
    rw [finrank_euclideanSpace_fin, hL] at hsum; omega
  let e₂ : L.directionᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - d)) :=
    ((stdOrthonormalBasis ℝ L.directionᗮ).reindex (finCongr hL_orth)).repr
  have hsnd : (splitLinearPart hd L hL (x - x₀)).snd =
      e₂ (L.directionᗮ.orthogonalProjectionOnto (x - x₀)) := by
    simp [splitLinearPart, prodLinearIsometryEquiv, e₂]
  rw [hsnd, ← map_zero e₂, e₂.injective.eq_iff, Subtype.ext_iff, Submodule.coe_zero]
  change x - x₀ ∈ L.direction ↔ L.directionᗮ.starProjection (x - x₀) = 0
  rw [Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]

/-- Under `splitAffineIsometryEquiv` centered at `x₀ ∈ L`, the image of `L` is `{p | p.snd = 0}`. -/
theorem splitAffineIsometryEquiv_image_subspace {n d : ℕ} (hd : d ≤ n)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hL : Module.finrank ℝ L.direction = d) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ L) :
    splitAffineIsometryEquiv hd L hL x₀ '' (L : Set (EuclideanSpace ℝ (Fin n))) =
      {p | p.snd = 0} := by
  let e := splitAffineIsometryEquiv hd L hL x₀
  ext p; constructor
  · rintro ⟨x, hx, rfl⟩; exact (splitAffineIsometryEquiv_mem_subspace_iff hd L hL hx₀ x).1 hx
  · intro hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    rw [SetLike.mem_coe, splitAffineIsometryEquiv_mem_subspace_iff hd L hL hx₀]
    simpa [e] using hp

/-- The Euclidean distance from `x` to the affine subspace `L` equals the norm of the transverse
component of `x` under `splitAffineIsometryEquiv` centered at `x₀ ∈ L`. -/
theorem infDist_subspace_eq_norm_snd {n d : ℕ} (hd : d ≤ n)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hL : Module.finrank ℝ L.direction = d) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ L)
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) =
      ‖(splitAffineIsometryEquiv hd L hL x₀ x).snd‖ := by
  let e := splitAffineIsometryEquiv hd L hL x₀
  rw [← Metric.infDist_image e.isometry, splitAffineIsometryEquiv_image_subspace hd L hL hx₀]
  set p := e x
  apply le_antisymm
  · calc Metric.infDist p {q | q.snd = 0}
        ≤ dist p (WithLp.toLp 2 (p.fst, 0)) := Metric.infDist_le_dist_of_mem rfl
      _ = ‖p.snd‖ := by
          rw [WithLp.prod_dist_eq_of_L2]; simp [dist_zero_right, Real.sqrt_sq (norm_nonneg _)]
  · rw [Metric.le_infDist ⟨0, rfl⟩]
    rintro q hq
    rw [WithLp.prod_dist_eq_of_L2, hq, dist_zero_right]
    calc ‖p.snd‖ = √(0 + ‖p.snd‖ ^ 2) := by rw [zero_add, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ √(dist p.fst q.fst ^ 2 + ‖p.snd‖ ^ 2) :=
          Real.sqrt_le_sqrt (add_le_add_left (sq_nonneg _) _)

end Splitting

section TransportSubdiff

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma subdifferential_comp_affineIsometryEquiv (Φ : E ≃ᵃⁱ[ℝ] F) (f : E → EReal)
    (g : F → EReal) (hgf : ∀ y, g y = f (Φ.symm y)) (x : E) :
    TauCeti.subdifferential (innerₗ F) g (Φ x) =
      Φ.linearIsometryEquiv '' TauCeti.subdifferential (innerₗ E) f x := by
  have hlin (a b : E) : Φ.linearIsometryEquiv (a - b) = Φ a - Φ b := by
    simpa [vsub_eq_sub] using Φ.map_vsub a b
  ext q
  simp only [TauCeti.mem_subdifferential_iff, Set.mem_image]
  constructor
  · intro ⟨hbot, htop, hle⟩
    refine ⟨Φ.linearIsometryEquiv.symm q,
      ⟨by simpa [hgf] using hbot, by simpa [hgf] using htop, fun x' ↦ ?_⟩,
      Φ.linearIsometryEquiv.apply_symm_apply q⟩
    have h := hle (Φ x')
    rw [hgf, hgf, Φ.symm_apply_apply, Φ.symm_apply_apply] at h
    have hinner : innerₗ F (Φ x' - Φ x) q = innerₗ E (x' - x) (Φ.linearIsometryEquiv.symm q) := by
      simp only [innerₗ_apply_apply, ← hlin x' x]
      simpa using Φ.linearIsometryEquiv.inner_map_map (x' - x) (Φ.linearIsometryEquiv.symm q)
    rwa [hinner] at h
  · rintro ⟨p, ⟨hbot, htop, hle⟩, rfl⟩
    refine ⟨by simpa [hgf] using hbot, by simpa [hgf] using htop, fun y' ↦ ?_⟩
    rw [hgf, hgf, Φ.symm_apply_apply]
    have hinner : innerₗ F (y' - Φ x) (Φ.linearIsometryEquiv p) = innerₗ E (Φ.symm y' - x) p := by
      simp only [innerₗ_apply_apply]
      rw [show y' - Φ x = Φ.linearIsometryEquiv (Φ.symm y' - x) by rw [hlin, Φ.apply_symm_apply],
        Φ.linearIsometryEquiv.inner_map_map]
    have h := hle (Φ.symm y')
    rwa [hinner]

private lemma lscConvexExt_comp_affineIsometryEquiv (Φ : E ≃ᵃⁱ[ℝ] F) (Ω : Set E) (u : E → ℝ)
    (y : F) :
    TauCeti.lscConvexExt (Φ '' Ω) (u ∘ Φ.symm) y = TauCeti.lscConvexExt Ω u (Φ.symm y) := by
  have hmem (z : F) : z ∈ Φ '' Ω ↔ Φ.symm z ∈ Ω :=
    ⟨fun ⟨x, hx, hzx⟩ ↦ hzx ▸ by simpa using hx, fun hx ↦ ⟨Φ.symm z, hx, Φ.apply_symm_apply z⟩⟩
  have hpre : Φ '' Ω = Φ.symm.toHomeomorph ⁻¹' Ω := Set.ext hmem
  have hfr : y ∈ frontier (Φ '' Ω) ↔ Φ.symm y ∈ frontier Ω := by
    rw [hpre, ← Φ.symm.toHomeomorph.preimage_frontier]; rfl
  by_cases hy : y ∈ Φ '' Ω
  · rw [TauCeti.lscConvexExt_eq_of_mem hy, TauCeti.lscConvexExt_eq_of_mem ((hmem y).1 hy)]; rfl
  · by_cases hyf : y ∈ frontier (Φ '' Ω)
    · rw [TauCeti.lscConvexExt_eq_liminf_of_mem_frontier hy hyf,
        TauCeti.lscConvexExt_eq_liminf_of_mem_frontier (mt (hmem y).2 hy) (hfr.1 hyf)]
      have hmap : Filter.map Φ.symm (𝓝[Φ '' Ω] y) = 𝓝[Ω] (Φ.symm y) := by
        rw [hpre]; exact Φ.symm.toHomeomorph.isOpenEmbedding.map_nhdsWithin_preimage_eq Ω y
      rw [← hmap]
      exact (Filter.liminf_comp (f := 𝓝[Φ '' Ω] y) (u := fun x ↦ (u x : EReal)) (v := Φ.symm)).symm
    · have hcl : y ∉ closure (Φ '' Ω) := fun h ↦ by
        by_cases hint : y ∈ interior (Φ '' Ω)
        · exact hy (interior_subset hint)
        · exact hyf ⟨h, hint⟩
      have hcl' : Φ.symm y ∉ closure Ω := fun h ↦
        hcl (by rw [hpre, ← Φ.symm.toHomeomorph.preimage_closure]; exact h)
      rw [TauCeti.lscConvexExt_eq_top_of_notMem_closure hcl,
        TauCeti.lscConvexExt_eq_top_of_notMem_closure hcl']

/-- Transport of the relative boundary subdifferential `TauCeti.relSubdiff` under an affine
isometric equivalence `Φ : E ≃ᵃⁱ[ℝ] F`. -/
theorem relSubdiff_comp_affineIsometryEquiv (Φ : E ≃ᵃⁱ[ℝ] F) (Ω : Set E) (u : E → ℝ) (x : E) :
    TauCeti.relSubdiff (Φ '' Ω) (u ∘ Φ.symm) (Φ x) =
      Φ.linearIsometryEquiv '' TauCeti.relSubdiff Ω u x := by
  have h := subdifferential_comp_affineIsometryEquiv Φ (TauCeti.lscConvexExt Ω u)
    (TauCeti.lscConvexExt (Φ '' Ω) (u ∘ Φ.symm)) (lscConvexExt_comp_affineIsometryEquiv Φ Ω u) x
  ext q
  simp only [TauCeti.mem_relSubdiff_iff, Set.mem_image]
  simpa only [Set.mem_image] using Set.ext_iff.1 h q

private lemma measure_le_iff_map_affineIsometryEquiv
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (Φ : E ≃ᵃⁱ[ℝ] F) (μ ν : Measure E) :
    μ.map Φ ≤ ν.map Φ ↔ μ ≤ ν := by
  have hΦ := Φ.continuous.measurable
  have hΦ' := Φ.symm.continuous.measurable
  refine ⟨fun h ↦ ?_, fun h ↦ Measure.map_mono h hΦ⟩
  have h' : (μ.map Φ).map Φ.symm ≤ (ν.map Φ).map Φ.symm := Measure.map_mono h hΦ'
  rwa [Measure.map_map hΦ' hΦ, Measure.map_map hΦ' hΦ,
    show (Φ.symm ∘ Φ) = id from funext Φ.symm_apply_apply, Measure.map_id, Measure.map_id] at h'

end TransportSubdiff

section TransportMeasure

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every affine isometric equivalence between finite-dimensional real inner product spaces
preserves Lebesgue volume. -/
theorem measurePreserving_affineIsometryEquiv
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (Φ : E ≃ᵃⁱ[ℝ] F) : MeasurePreserving Φ volume volume :=
  Φ.measurePreserving

private lemma volume_image_affineIsometryEquiv
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (Φ : E ≃ᵃⁱ[ℝ] F) (s : Set E) :
    volume (Φ '' s) = volume s := by
  have hpre : Φ.symm ⁻¹' s = Φ '' s := by
    ext y; constructor
    · intro hy; exact ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  rw [← hpre]
  refine le_antisymm ?_ ?_
  · calc volume (Φ.symm ⁻¹' s)
        ≤ (volume.map Φ.symm) s := Measure.le_map_apply Φ.symm.continuous.measurable.aemeasurable s
      _ = volume s := by rw [Φ.symm.measurePreserving.map_eq]
  · calc volume s
        = volume (Φ ⁻¹' (Φ.symm ⁻¹' s)) := by rw [show Φ ⁻¹' (Φ.symm ⁻¹' s) = s by ext x; simp]
      _ ≤ (volume.map Φ) (Φ.symm ⁻¹' s) :=
          Measure.le_map_apply Φ.continuous.measurable.aemeasurable _
      _ = volume (Φ.symm ⁻¹' s) := by rw [Φ.measurePreserving.map_eq]

/-- Transport of the Aleksandrov Monge–Ampère measure under an affine isometric equivalence
`Φ : E ≃ᵃⁱ[ℝ] F` between finite-dimensional real inner product spaces. -/
theorem mongeAmpereMeasure_comp_affineIsometryEquiv
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (Φ : E ≃ᵃⁱ[ℝ] F) (Ω : Set E) [DecidablePred (· ∈ Ω)] [DecidablePred (· ∈ Φ '' Ω)]
    (u : E → ℝ) :
    TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ Φ '' Ω then (u (Φ.symm y) : EReal) else ⊤) =
      (TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)).map Φ := by
  set f : E → EReal := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤
  set g : F → EReal := fun y ↦ if y ∈ Φ '' Ω then (u (Φ.symm y) : EReal) else ⊤
  have hgf : ∀ y, g y = f (Φ.symm y) := fun y ↦ by
    by_cases hy : Φ.symm y ∈ Ω
    · simp [f, g, hy, show y ∈ Φ '' Ω from ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩]
    · simp [f, g, hy, show y ∉ Φ '' Ω by rintro ⟨x, hx, rfl⟩; exact hy (by simpa using hx)]
  have hconv : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2} ↔ Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
    refine ⟨fun hg p hp q hq a b ha hb hab ↦ ?_, fun hf p hp q hq a b ha hb hab ↦ ?_⟩
    · have h := hg (x := (Φ p.1, p.2)) (by simpa [hgf] using hp)
        (y := (Φ q.1, q.2)) (by simpa [hgf] using hq) ha hb hab
      have hcomb : Φ (a • p.1 + b • q.1) = a • Φ p.1 + b • Φ q.1 :=
        Convex.combo_affine_apply (f := (Φ : E →ᵃ[ℝ] F)) hab
      simpa [hgf, ← hcomb] using h
    · have h := hf (x := (Φ.symm p.1, p.2)) (by simpa [hgf] using hp)
        (y := (Φ.symm q.1, q.2)) (by simpa [hgf] using hq) ha hb hab
      have hcomb : Φ.symm (a • p.1 + b • q.1) = a • Φ.symm p.1 + b • Φ.symm q.1 :=
        Convex.combo_affine_apply (f := (Φ.symm : F →ᵃ[ℝ] E)) hab
      simpa [hgf, ← hcomb] using h
  have hfbot : ∀ x, f x ≠ ⊥ := fun x ↦ by dsimp only [f]; split_ifs <;> simp
  have hgbot : ∀ y, g y ≠ ⊥ := fun y ↦ hgf y ▸ hfbot _
  by_cases hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}
  swap
  · rw [TauCeti.mongeAmpereMeasure_eq_zero_of_not_convex volume hf,
      TauCeti.mongeAmpereMeasure_eq_zero_of_not_convex volume (mt hconv.1 hf), Measure.map_zero]
  have hΦ_meas : Measurable Φ := Φ.continuous.measurable
  ext s hs
  rw [Measure.map_apply hΦ_meas hs,
    TauCeti.mongeAmpereMeasure_apply volume (hconv.2 hf) hgbot Measure.AbsolutelyContinuous.rfl hs,
    TauCeti.mongeAmpereMeasure_apply volume hf hfbot Measure.AbsolutelyContinuous.rfl (hΦ_meas hs)]
  have hint : interior {y | g y ≠ ⊤} = Φ '' interior {x | f x ≠ ⊤} := by
    rw [show {y | g y ≠ ⊤} = Φ.symm.toHomeomorph ⁻¹' {x | f x ≠ ⊤} by ext y; simp [hgf],
      ← Φ.symm.toHomeomorph.preimage_interior]
    ext y; exact ⟨fun hy ↦ ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx⟩
  have hsub := subdifferential_comp_affineIsometryEquiv Φ f g hgf
  have himg : TauCeti.subgradientImage (innerₗ F) g (s ∩ interior {y | g y ≠ ⊤}) =
      Φ.linearIsometryEquiv ''
        TauCeti.subgradientImage (innerₗ E) f (Φ ⁻¹' s ∩ interior {x | f x ≠ ⊤}) := by
    rw [hint]; ext q
    simp only [TauCeti.mem_subgradientImage_iff, Set.mem_image, Set.mem_inter_iff,
      Set.mem_preimage]
    constructor
    · rintro ⟨y, ⟨hys, ⟨x, hx, rfl⟩⟩, hq⟩
      obtain ⟨p, hp, rfl⟩ := (hsub x) ▸ hq
      exact ⟨p, ⟨x, ⟨hys, hx⟩, hp⟩, rfl⟩
    · rintro ⟨p, ⟨x, ⟨hxs, hx⟩, hp⟩, rfl⟩
      exact ⟨Φ x, ⟨hxs, ⟨x, hx, rfl⟩⟩, (hsub x).symm ▸ ⟨p, hp, rfl⟩⟩
  rw [himg]
  exact volume_image_affineIsometryEquiv Φ.linearIsometryEquiv.toAffineIsometryEquiv _

private lemma map_restrict_withDensity_affineIsometryEquiv
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (Φ : E ≃ᵃⁱ[ℝ] F) (Ω : Set E) (g : E → ℝ≥0∞) :
    ((volume.restrict Ω).withDensity g).map Φ =
      (volume.restrict (Φ '' Ω)).withDensity (fun y ↦ g (Φ.symm y)) := by
  have hme : MeasurableEmbedding Φ := Φ.toHomeomorph.measurableEmbedding
  have hres : (volume.restrict Ω).map Φ = volume.restrict (Φ '' Ω) := by
    ext s hs
    rw [Measure.map_apply hme.measurable hs, Measure.restrict_apply hs,
      Measure.restrict_apply (hme.measurable hs)]
    have himg : Φ '' (Φ ⁻¹' s ∩ Ω) = s ∩ Φ '' Ω := by
      ext y; constructor
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, ⟨x, h2, rfl⟩⟩
      · rintro ⟨h1, ⟨x, h2, rfl⟩⟩; exact ⟨x, ⟨h1, h2⟩, rfl⟩
    rw [← himg, volume_image_affineIsometryEquiv]
  conv_lhs => rw [show g = (fun y ↦ g (Φ.symm y)) ∘ Φ by funext x; simp]
  rw [hme.map_withDensity_comp, hres]

/-- Transport of an Aleksandrov Monge–Ampère lower density inequality `g dV ≤ MA_u` under an
affine isometric equivalence `Φ : E ≃ᵃⁱ[ℝ] F`. -/
theorem withDensity_le_mongeAmpereMeasure_iff_affineIsometryEquiv
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (Φ : E ≃ᵃⁱ[ℝ] F) (Ω : Set E) [DecidablePred (· ∈ Ω)] [DecidablePred (· ∈ Φ '' Ω)]
    (u : E → ℝ) (g : E → ℝ≥0∞) :
    (volume.restrict (Φ '' Ω)).withDensity (fun y ↦ g (Φ.symm y)) ≤
        TauCeti.mongeAmpereMeasure volume
          (fun y ↦ if y ∈ Φ '' Ω then (u (Φ.symm y) : EReal) else ⊤) ↔
      (volume.restrict Ω).withDensity g ≤
        TauCeti.mongeAmpereMeasure volume
          (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) := by
  rw [mongeAmpereMeasure_comp_affineIsometryEquiv Φ Ω u,
    ← map_restrict_withDensity_affineIsometryEquiv Φ Ω g,
    measure_le_iff_map_affineIsometryEquiv]

/-- Transport of an Aleksandrov Monge–Ampère upper density inequality `MA_u ≤ g dV` under an
affine isometric equivalence `Φ : E ≃ᵃⁱ[ℝ] F`. -/
theorem mongeAmpereMeasure_le_withDensity_iff_affineIsometryEquiv
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (Φ : E ≃ᵃⁱ[ℝ] F) (Ω : Set E) [DecidablePred (· ∈ Ω)] [DecidablePred (· ∈ Φ '' Ω)]
    (u : E → ℝ) (g : E → ℝ≥0∞) :
    TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ Φ '' Ω then (u (Φ.symm y) : EReal) else ⊤) ≤
        (volume.restrict (Φ '' Ω)).withDensity (fun y ↦ g (Φ.symm y)) ↔
      TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
        (volume.restrict Ω).withDensity g := by
  rw [mongeAmpereMeasure_comp_affineIsometryEquiv Φ Ω u,
    ← map_restrict_withDensity_affineIsometryEquiv Φ Ω g,
    measure_le_iff_map_affineIsometryEquiv]

/-- Transport of an Aleksandrov Monge–Ampère density equality `MA_u = g dV` under an affine
isometric equivalence `Φ : E ≃ᵃⁱ[ℝ] F`. -/
theorem mongeAmpereMeasure_eq_withDensity_iff_affineIsometryEquiv
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (Φ : E ≃ᵃⁱ[ℝ] F) (Ω : Set E) [DecidablePred (· ∈ Ω)] [DecidablePred (· ∈ Φ '' Ω)]
    (u : E → ℝ) (g : E → ℝ≥0∞) :
    TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ Φ '' Ω then (u (Φ.symm y) : EReal) else ⊤) =
        (volume.restrict (Φ '' Ω)).withDensity (fun y ↦ g (Φ.symm y)) ↔
      TauCeti.mongeAmpereMeasure volume
        (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) =
        (volume.restrict Ω).withDensity g := by
  rw [le_antisymm_iff, le_antisymm_iff,
    mongeAmpereMeasure_le_withDensity_iff_affineIsometryEquiv,
    withDensity_le_mongeAmpereMeasure_iff_affineIsometryEquiv]

end TransportMeasure

/-! ### 2. Convex Domains, Flat Boundary Pieces, and Boundary Slopes -/

section DomainsAndSlopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A *convex domain* in `E` is a nonempty open convex subset. -/
def IsConvexDomain (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty

lemma isConvexDomain_def (Ω : Set E) :
    IsConvexDomain Ω = (IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty) := by rw [IsConvexDomain]

@[simp]
lemma isConvexDomain_iff {Ω : Set E} :
    IsConvexDomain Ω ↔ IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty := by rw [IsConvexDomain]

/-- A *bounded convex domain* in `E` is a bounded nonempty open convex subset. -/
def IsBoundedConvexDomain (Ω : Set E) : Prop :=
  IsConvexDomain Ω ∧ Bornology.IsBounded Ω

lemma isBoundedConvexDomain_def (Ω : Set E) :
    IsBoundedConvexDomain Ω = (IsConvexDomain Ω ∧ Bornology.IsBounded Ω) := by
  rw [IsBoundedConvexDomain]

@[simp]
lemma isBoundedConvexDomain_iff {Ω : Set E} :
    IsBoundedConvexDomain Ω ↔ IsConvexDomain Ω ∧ Bornology.IsBounded Ω := by
  rw [IsBoundedConvexDomain]

/-- The relative interior of `F ⊆ E` inside an affine subspace `L`, consisting of points of
`F ∩ L` admitting an open ball intersected with `L` inside `F`. -/
def relInterior (F : Set E) (L : AffineSubspace ℝ E) : Set E :=
  {x ∈ F | x ∈ (L : Set E) ∧ ∃ r > 0, Metric.ball x r ∩ (L : Set E) ⊆ F}

lemma relInterior_def (F : Set E) (L : AffineSubspace ℝ E) :
    relInterior F L =
      {x ∈ F | x ∈ (L : Set E) ∧ ∃ r > 0, Metric.ball x r ∩ (L : Set E) ⊆ F} := by
  rw [relInterior]

@[simp]
lemma mem_relInterior_iff {F : Set E} {L : AffineSubspace ℝ E} {x : E} :
    x ∈ relInterior F L ↔
      x ∈ F ∧ x ∈ (L : Set E) ∧ ∃ r > 0, Metric.ball x r ∩ (L : Set E) ⊆ F := by
  rw [relInterior_def]; rfl

lemma relInterior_subset (F : Set E) (L : AffineSubspace ℝ E) :
    relInterior F L ⊆ F := fun _ hx ↦ (mem_relInterior_iff.1 hx).1

lemma relInterior_subset_subspace (F : Set E) (L : AffineSubspace ℝ E) :
    relInterior F L ⊆ (L : Set E) := fun _ hx ↦ (mem_relInterior_iff.1 hx).2.1

/-- A subset `F ⊆ ∂Ω` is a *`d`-dimensional flat boundary piece* of `Ω` supported by the affine
subspace `L` if `L` is nonempty of dimension `d`, `F = frontier Ω ∩ L`, and `relInterior F L` is
nonempty. -/
def IsFlatBoundaryPiece (Ω F : Set E) (L : AffineSubspace ℝ E) (d : ℕ) : Prop :=
  (L : Set E).Nonempty ∧ Module.finrank ℝ L.direction = d ∧
    F = frontier Ω ∩ (L : Set E) ∧ (relInterior F L).Nonempty

lemma isFlatBoundaryPiece_def (Ω F : Set E) (L : AffineSubspace ℝ E) (d : ℕ) :
    IsFlatBoundaryPiece Ω F L d =
      ((L : Set E).Nonempty ∧ Module.finrank ℝ L.direction = d ∧
        F = frontier Ω ∩ (L : Set E) ∧ (relInterior F L).Nonempty) := by
  rw [IsFlatBoundaryPiece]

@[simp]
lemma isFlatBoundaryPiece_iff {Ω F : Set E} {L : AffineSubspace ℝ E} {d : ℕ} :
    IsFlatBoundaryPiece Ω F L d ↔
      (L : Set E).Nonempty ∧ Module.finrank ℝ L.direction = d ∧
        F = frontier Ω ∩ (L : Set E) ∧ (relInterior F L).Nonempty := by
  rw [IsFlatBoundaryPiece]

/-- The affine hull of a flat boundary piece `F = frontier Ω ∩ L` equals `L`. -/
theorem IsFlatBoundaryPiece.affineSpan_eq {Ω F : Set E} {L : AffineSubspace ℝ E} {d : ℕ}
    (hF : IsFlatBoundaryPiece Ω F L d) : affineSpan ℝ F = L := by
  obtain ⟨_, _, hFeq, ⟨x₀, hx₀F, hx₀L, r, hr, hball⟩⟩ := isFlatBoundaryPiece_iff.1 hF
  refine le_antisymm (affineSpan_le.2 (hFeq ▸ Set.inter_subset_right)) fun x hxL ↦ ?_
  by_cases hxx₀ : x = x₀
  · exact hxx₀ ▸ subset_affineSpan ℝ F hx₀F
  · have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx₀)
    let t : ℝ := r / (2 * ‖x - x₀‖)
    have ht : 0 < t := by positivity
    let y : E := t • (x - x₀) +ᵥ x₀
    have hyL : y ∈ L := AffineSubspace.vadd_mem_of_mem_direction
      (L.direction.smul_mem t (by simpa [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction hxL hx₀L)) hx₀L
    have hyB : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, (show y - x₀ = t • (x - x₀) by simp [y, vadd_eq_add]),
        norm_smul, Real.norm_of_nonneg ht.le]
      have : t * ‖x - x₀‖ = r / 2 := by dsimp only [t]; field_simp
      linarith
    have hyF : y ∈ F := hball ⟨hyB, hyL⟩
    have hsub : y - x₀ ∈ (affineSpan ℝ F).direction := by
      simpa [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F hyF) (subset_affineSpan ℝ F hx₀F)
    have hv : t⁻¹ • (y - x₀) ∈ (affineSpan ℝ F).direction :=
      (affineSpan ℝ F).direction.smul_mem t⁻¹ hsub
    have hx_eq : t⁻¹ • (y - x₀) +ᵥ x₀ = x := by
      simp [y, vadd_eq_add, smul_smul, inv_mul_cancel₀ ht.ne']
    exact hx_eq ▸ AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ F hx₀F)

/-- Any affine subspace supporting a flat boundary piece of a convex domain `Ω` is disjoint
from `Ω`. -/
theorem IsFlatBoundaryPiece.disjoint_domain {Ω F : Set E} {L : AffineSubspace ℝ E} {d : ℕ}
    (hF : IsFlatBoundaryPiece Ω F L d) (hΩ : IsConvexDomain Ω) :
    Disjoint (L : Set E) Ω := by
  obtain ⟨_, _, hFeq, ⟨x₀, hx₀F, hx₀L, r, hr, hball⟩⟩ := isFlatBoundaryPiece_iff.1 hF
  obtain ⟨hΩo, hΩc, _⟩ := isConvexDomain_iff.1 hΩ
  rw [Set.disjoint_left]
  intro y hyL hyΩ
  by_cases hyx₀ : y = x₀
  · exact (hFeq ▸ hx₀F).1.2 (hΩo.interior_eq.symm ▸ (hyx₀ ▸ hyΩ))
  · have hpos : 0 < ‖y - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx₀)
    let t : ℝ := min (1 / 2) (r / (2 * ‖y - x₀‖))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let w : E := (1 - t) • x₀ + t • y
    have hw_eq : w - x₀ = t • (y - x₀) := by dsimp only [w]; module
    have hwL : w ∈ L := by
      have hv : t • (y - x₀) ∈ L.direction := L.direction.smul_mem t
        (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hyL hx₀L)
      rw [show w = t • (y - x₀) +ᵥ x₀ by rw [vadd_eq_add, ← hw_eq]; abel]
      exact AffineSubspace.vadd_mem_of_mem_direction hv hx₀L
    have hwB : w ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, hw_eq, norm_smul, Real.norm_of_nonneg ht0.le]
      calc t * ‖y - x₀‖ ≤ (r / (2 * ‖y - x₀‖)) * ‖y - x₀‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
        _ = r / 2 := by field_simp
        _ < r := half_lt_self hr
    exact (hFeq ▸ hball ⟨hwB, hwL⟩).1.2
      (hΩc.combo_closure_interior_mem_interior (frontier_subset_closure (hFeq ▸ hx₀F).1)
        (hΩo.interior_eq.symm ▸ hyΩ) (sub_nonneg.2 ht1.le) ht0 (by ring))

/-- Every point of a convex domain `Ω` has strictly positive distance to any affine subspace `L`
supporting a flat boundary piece of `Ω`. -/
theorem IsFlatBoundaryPiece.infDist_subspace_pos [FiniteDimensional ℝ E]
    {Ω F : Set E} {L : AffineSubspace ℝ E} {d : ℕ}
    (hF : IsFlatBoundaryPiece Ω F L d) (hΩ : IsConvexDomain Ω) {x : E} (hx : x ∈ Ω) :
    0 < Metric.infDist x (L : Set E) := by
  rw [← L.isClosed_of_finiteDimensional.notMem_iff_infDist_pos (isFlatBoundaryPiece_iff.1 hF).1]
  exact fun hxL ↦ Set.disjoint_left.1 (hF.disjoint_domain hΩ) hxL hx

/-- For every point `x` in a convex domain `Ω` with flat boundary piece `F = frontier Ω ∩ L`,
`dist(x, frontier Ω) ≤ dist(x, L)`. -/
theorem IsFlatBoundaryPiece.infDist_frontier_le_infDist_subspace
    {Ω F : Set E} {L : AffineSubspace ℝ E} {d : ℕ}
    (hF : IsFlatBoundaryPiece Ω F L d) (hΩ : IsConvexDomain Ω) {x : E} (hx : x ∈ Ω) :
    Metric.infDist x (frontier Ω) ≤ Metric.infDist x (L : Set E) := by
  rw [Metric.le_infDist (isFlatBoundaryPiece_iff.1 hF).1]
  intro y hyL
  have hy_not_Ω : y ∉ Ω := Set.disjoint_left.1 (hF.disjoint_domain hΩ) hyL
  have hseg : ∃ z ∈ segment ℝ x y, z ∈ frontier Ω := by
    by_contra hno
    push Not at hno
    have hsub : segment ℝ x y ⊆ Ω ∪ (closure Ω)ᶜ := fun z hz ↦ by
      by_cases hzcl : z ∈ closure Ω
      · left; exact interior_subset (by_contra fun hznot ↦ hno z hz ⟨hzcl, hznot⟩)
      · right; exact hzcl
    have hdisj : segment ℝ x y ∩ (Ω ∩ (closure Ω)ᶜ) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, hzΩ, hzc⟩ ↦ hzc (subset_closure hzΩ)
    rcases isPreconnected_iff_subset_of_disjoint.1
      ((convex_segment x y).isConnected ⟨x, left_mem_segment ℝ x y⟩).isPreconnected
      Ω (closure Ω)ᶜ (isConvexDomain_iff.1 hΩ).1 isClosed_closure.isOpen_compl hsub hdisj with
      hΩsub | hcsub
    · exact hy_not_Ω (hΩsub (right_mem_segment ℝ x y))
    · exact hcsub (left_mem_segment ℝ x y) (subset_closure hx)
  obtain ⟨z, ⟨a, b, ha, hb, hab, hzeq⟩, hz_fr⟩ := hseg
  calc Metric.infDist x (frontier Ω)
      ≤ dist x z := Metric.infDist_le_dist_of_mem hz_fr
    _ = ‖b • (x - y)‖ := by
        rw [dist_eq_norm, ← hzeq, show a = 1 - b by linarith]; congr 1; module
    _ = b * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
    _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = dist x y := by rw [one_mul, dist_eq_norm]

/-- Transport of a flat boundary piece under an affine isometric equivalence `Φ : E ≃ᵃⁱ[ℝ] G`. -/
theorem IsFlatBoundaryPiece.transport {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (Φ : E ≃ᵃⁱ[ℝ] G) {Ω F : Set E} {L : AffineSubspace ℝ E} {d : ℕ}
    (hF : IsFlatBoundaryPiece Ω F L d) :
    IsFlatBoundaryPiece (Φ '' Ω) (Φ '' F) (L.map Φ.toAffineMap) d := by
  obtain ⟨hLne, hdim, hFeq, ⟨x₀, hx₀F, hx₀L, r, hr, hball⟩⟩ := isFlatBoundaryPiece_iff.1 hF
  have hLcoe : ((L.map Φ.toAffineMap : AffineSubspace ℝ G) : Set G) = Φ '' (L : Set E) := rfl
  have hfr : frontier (Φ '' Ω) = Φ '' frontier Ω := by
    simpa using (Φ.toHomeomorph.image_frontier Ω).symm
  rw [isFlatBoundaryPiece_iff]
  refine ⟨hLcoe ▸ hLne.image Φ, ?_, by rw [hFeq, hfr, hLcoe, Set.image_inter Φ.injective], ?_⟩
  · rw [AffineSubspace.map_direction]
    exact (Submodule.equivMapOfInjective Φ.toAffineMap.linear Φ.linear.injective
      L.direction).finrank_eq.symm.trans hdim
  · refine ⟨Φ x₀, mem_relInterior_iff.2 ⟨⟨x₀, hx₀F, rfl⟩, hLcoe ▸ ⟨x₀, hx₀L, rfl⟩, r, hr, ?_⟩⟩
    rintro y ⟨hyB, hyL⟩
    rw [hLcoe] at hyL
    obtain ⟨x, hxL, rfl⟩ := hyL
    rw [Metric.mem_ball, Φ.isometry.dist_eq] at hyB
    exact ⟨x, hball ⟨hyB, hxL⟩, rfl⟩

/-- `u` has *finite slope* on `Ω` at `x₀` if its relative boundary subdifferential
`TauCeti.relSubdiff Ω u x₀` is nonempty. -/
def HasFiniteSlope (Ω : Set E) (u : E → ℝ) (x₀ : E) : Prop :=
  (TauCeti.relSubdiff Ω u x₀).Nonempty

lemma hasFiniteSlope_def (Ω : Set E) (u : E → ℝ) (x₀ : E) :
    HasFiniteSlope Ω u x₀ = (TauCeti.relSubdiff Ω u x₀).Nonempty := by rw [HasFiniteSlope]

@[simp]
lemma hasFiniteSlope_iff {Ω : Set E} {u : E → ℝ} {x₀ : E} :
    HasFiniteSlope Ω u x₀ ↔ (TauCeti.relSubdiff Ω u x₀).Nonempty := by rw [HasFiniteSlope]

/-- For `u` continuous on `closure Ω` and `x₀ ∈ closure Ω`, `u` has finite slope at `x₀` if and
only if there exists a supporting slope `a : E` with `u x₀ + ⟪a, x - x₀⟫_ℝ ≤ u x` on `Ω`. -/
theorem hasFiniteSlope_iff_forall_mem {Ω : Set E} {u : E → ℝ}
    (hu : ContinuousOn u (closure Ω)) {x₀ : E} (hx₀ : x₀ ∈ closure Ω) :
    HasFiniteSlope Ω u x₀ ↔ ∃ a : E, ∀ x ∈ Ω, u x₀ + ⟪a, x - x₀⟫_ℝ ≤ u x := by
  rw [hasFiniteSlope_iff, Set.Nonempty]
  exact exists_congr fun a ↦ TauCeti.mem_relSubdiff_iff_forall_mem_of_continuousOn hu hx₀

/-- Transport of `HasFiniteSlope` under an affine isometric equivalence `Φ : E ≃ᵃⁱ[ℝ] G`. -/
theorem hasFiniteSlope_comp_affineIsometryEquiv {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (Φ : E ≃ᵃⁱ[ℝ] G) (Ω : Set E) (u : E → ℝ) (x₀ : E) :
    HasFiniteSlope (Φ '' Ω) (u ∘ Φ.symm) (Φ x₀) ↔ HasFiniteSlope Ω u x₀ := by
  rw [hasFiniteSlope_iff, hasFiniteSlope_iff, relSubdiff_comp_affineIsometryEquiv]
  exact Set.image_nonempty

/-- `u` has *infinite slope* on `Ω` at `x₀` if it does not have finite slope at `x₀`. -/
def HasInfiniteSlope (Ω : Set E) (u : E → ℝ) (x₀ : E) : Prop :=
  ¬ HasFiniteSlope Ω u x₀

lemma hasInfiniteSlope_def (Ω : Set E) (u : E → ℝ) (x₀ : E) :
    HasInfiniteSlope Ω u x₀ = ¬ HasFiniteSlope Ω u x₀ := by rw [HasInfiniteSlope]

@[simp]
lemma hasInfiniteSlope_iff {Ω : Set E} {u : E → ℝ} {x₀ : E} :
    HasInfiniteSlope Ω u x₀ ↔ ¬ HasFiniteSlope Ω u x₀ := by rw [HasInfiniteSlope]

/-- `u` has *finite slope on `F`* if it has finite slope at every point of `F`. -/
def HasFiniteSlopeOn (Ω F : Set E) (u : E → ℝ) : Prop :=
  ∀ x₀ ∈ F, HasFiniteSlope Ω u x₀

lemma hasFiniteSlopeOn_def (Ω F : Set E) (u : E → ℝ) :
    HasFiniteSlopeOn Ω F u = ∀ x₀ ∈ F, HasFiniteSlope Ω u x₀ := by rw [HasFiniteSlopeOn]

@[simp]
lemma hasFiniteSlopeOn_iff {Ω F : Set E} {u : E → ℝ} :
    HasFiniteSlopeOn Ω F u ↔ ∀ x₀ ∈ F, HasFiniteSlope Ω u x₀ := by rw [HasFiniteSlopeOn]

end DomainsAndSlopes

/-! ### 3. Convex Cones, Ridges, Proper Cones, Lemma 3.5, and Product Cone Construction -/

section ConeRidgeBasic

variable {E : Type*} [AddCommGroup E]

/-- The *ridge* (lineality space) of a subset `Γ ⊆ E` is `Γ ∩ (-Γ)`. -/
def coneRidge (Γ : Set E) : Set E := Γ ∩ (-Γ)

lemma coneRidge_def (Γ : Set E) : coneRidge Γ = Γ ∩ (-Γ) := by rw [coneRidge]

@[simp]
lemma mem_coneRidge_iff {Γ : Set E} {x : E} :
    x ∈ coneRidge Γ ↔ x ∈ Γ ∧ -x ∈ Γ := by rw [coneRidge_def]; rfl

end ConeRidgeBasic

section ConvexCones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A *convex cone* (in the sense of Section 2.3) is a closed convex subset with nonempty interior
invariant under positive scalar multiplication. -/
def IsConvexCone (Γ : Set E) : Prop :=
  IsClosed Γ ∧ Convex ℝ Γ ∧ (interior Γ).Nonempty ∧ ∀ x ∈ Γ, ∀ t : ℝ, 0 < t → t • x ∈ Γ

lemma isConvexCone_def (Γ : Set E) :
    IsConvexCone Γ = (IsClosed Γ ∧ Convex ℝ Γ ∧ (interior Γ).Nonempty ∧
      ∀ x ∈ Γ, ∀ t : ℝ, 0 < t → t • x ∈ Γ) := by rw [IsConvexCone]

@[simp]
lemma isConvexCone_iff {Γ : Set E} :
    IsConvexCone Γ ↔ IsClosed Γ ∧ Convex ℝ Γ ∧ (interior Γ).Nonempty ∧
      ∀ x ∈ Γ, ∀ t : ℝ, 0 < t → t • x ∈ Γ := by rw [IsConvexCone]

/-- Every convex cone contains the origin `0`. -/
theorem IsConvexCone.zero_mem {Γ : Set E} (hΓ : IsConvexCone Γ) : (0 : E) ∈ Γ := by
  obtain ⟨hcl, _, ⟨x, hx⟩, hscale⟩ := isConvexCone_iff.1 hΓ
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 ((0 : ℝ) • x)) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul_const x
  rw [zero_smul] at htend
  exact hcl.mem_of_tendsto htend
    (Eventually.of_forall fun n ↦ hscale x (interior_subset hx) _ (inv_pos.2 (by positivity)))

/-- A convex cone is closed under nonnegative scalar multiplication. -/
theorem IsConvexCone.smul_mem_of_nonneg {Γ : Set E} (hΓ : IsConvexCone Γ)
    {x : E} (hx : x ∈ Γ) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ Γ := by
  rcases ht.eq_or_lt with rfl | hpos
  · simpa using hΓ.zero_mem
  · exact (isConvexCone_iff.1 hΓ).2.2.2 x hx t hpos

/-- A convex cone is closed under vector addition. -/
theorem IsConvexCone.add_mem {Γ : Set E} (hΓ : IsConvexCone Γ)
    {x y : E} (hx : x ∈ Γ) (hy : y ∈ Γ) : x + y ∈ Γ := by
  obtain ⟨_, hconv, _, hscale⟩ := isConvexCone_iff.1 hΓ
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Γ :=
    hconv hx hy (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_add, smul_smul] using hscale _ hmid 2 zero_lt_two

/-- The ridge `coneRidge Γ` of a convex cone `Γ` is a linear subspace of `E`, and is the largest
linear subspace contained in `Γ`. -/
def coneRidgeSubmodule {Γ : Set E} (hΓ : IsConvexCone Γ) : Submodule ℝ E where
  carrier := coneRidge Γ
  zero_mem' := mem_coneRidge_iff.2 ⟨hΓ.zero_mem, by simpa using hΓ.zero_mem⟩
  add_mem' := fun hx hy ↦ mem_coneRidge_iff.2
    ⟨hΓ.add_mem (mem_coneRidge_iff.1 hx).1 (mem_coneRidge_iff.1 hy).1,
      by rw [neg_add]; exact hΓ.add_mem (mem_coneRidge_iff.1 hx).2 (mem_coneRidge_iff.1 hy).2⟩
  smul_mem' := fun c {_} hx ↦ by
    obtain ⟨hx1, hx2⟩ := mem_coneRidge_iff.1 hx
    rcases le_total 0 c with hc | hc
    · exact mem_coneRidge_iff.2
        ⟨hΓ.smul_mem_of_nonneg hx1 hc, by rw [← smul_neg]; exact hΓ.smul_mem_of_nonneg hx2 hc⟩
    · exact mem_coneRidge_iff.2
        ⟨by simpa [smul_neg, neg_smul] using hΓ.smul_mem_of_nonneg hx2 (neg_nonneg.2 hc),
          by simpa [neg_smul] using hΓ.smul_mem_of_nonneg hx1 (neg_nonneg.2 hc)⟩

@[simp]
lemma coe_coneRidgeSubmodule {Γ : Set E} (hΓ : IsConvexCone Γ) :
    (coneRidgeSubmodule hΓ : Set E) = coneRidge Γ := by rw [coneRidgeSubmodule]; rfl

/-- Any linear subspace contained in a convex cone `Γ` is contained in `coneRidgeSubmodule hΓ`. -/
theorem le_coneRidgeSubmodule_of_subset {Γ : Set E} (hΓ : IsConvexCone Γ)
    {W : Submodule ℝ E} (hW : (W : Set E) ⊆ Γ) : W ≤ coneRidgeSubmodule hΓ :=
  fun _ hx ↦ mem_coneRidge_iff.2 ⟨hW hx, hW (W.neg_mem hx)⟩

/-- A convex cone `Γ` is *proper* if its ridge is `{0}`. -/
def IsProperConvexCone (Γ : Set E) : Prop :=
  IsConvexCone Γ ∧ coneRidge Γ = {0}

lemma isProperConvexCone_def (Γ : Set E) :
    IsProperConvexCone Γ = (IsConvexCone Γ ∧ coneRidge Γ = {0}) := by rw [IsProperConvexCone]

@[simp]
lemma isProperConvexCone_iff {Γ : Set E} :
    IsProperConvexCone Γ ↔ IsConvexCone Γ ∧ coneRidge Γ = {0} := by rw [IsProperConvexCone]

/-- An *affine convex cone* with `d`-dimensional ridge `L` is a translate of a linear convex cone
whose ridge is `L.direction`. -/
def IsAffineConvexCone (Γ : Set E) (L : AffineSubspace ℝ E) (d : ℕ) : Prop :=
  (L : Set E).Nonempty ∧ Module.finrank ℝ L.direction = d ∧
    ∃ x₀ ∈ L, IsConvexCone ((-x₀) +ᵥ Γ) ∧ coneRidge ((-x₀) +ᵥ Γ) = (L.direction : Set E)

lemma isAffineConvexCone_def (Γ : Set E) (L : AffineSubspace ℝ E) (d : ℕ) :
    IsAffineConvexCone Γ L d =
      ((L : Set E).Nonempty ∧ Module.finrank ℝ L.direction = d ∧
        ∃ x₀ ∈ L, IsConvexCone ((-x₀) +ᵥ Γ) ∧
          coneRidge ((-x₀) +ᵥ Γ) = (L.direction : Set E)) := by rw [IsAffineConvexCone]

@[simp]
lemma isAffineConvexCone_iff {Γ : Set E} {L : AffineSubspace ℝ E} {d : ℕ} :
    IsAffineConvexCone Γ L d ↔
      (L : Set E).Nonempty ∧ Module.finrank ℝ L.direction = d ∧
        ∃ x₀ ∈ L, IsConvexCone ((-x₀) +ᵥ Γ) ∧
          coneRidge ((-x₀) +ᵥ Γ) = (L.direction : Set E) := by rw [IsAffineConvexCone]

/-- Translation invariance of an affine convex cone along its ridge `L`: shifting by any two points
of `L` yields the exact same linear cone. -/
theorem IsAffineConvexCone.vadd_eq_of_mem {Γ : Set E} {L : AffineSubspace ℝ E} {d : ℕ}
    (hΓ : IsAffineConvexCone Γ L d) {x₀ x₁ : E} (hx₀ : x₀ ∈ L) (hx₁ : x₁ ∈ L) :
    (-x₁) +ᵥ Γ = (-x₀) +ᵥ Γ := by
  obtain ⟨_, _, x₂, hx₂, hcone, hridge⟩ := isAffineConvexCone_iff.1 hΓ
  have hshift (x : E) (hx : x ∈ L) : (-x) +ᵥ Γ = (-x₂) +ᵥ Γ := by
    have hv : x - x₂ ∈ coneRidge ((-x₂) +ᵥ Γ) :=
      hridge.symm ▸ (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hx₂)
    ext y
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hadd := hcone.add_mem (show y + (x - x₂) ∈ (-x₂) +ᵥ Γ by
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add,
          show x₂ + (y + (x - x₂)) = x + y by abel]; exact hy) (mem_coneRidge_iff.1 hv).2
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add,
        show x₂ + (y + (x - x₂) + -(x - x₂)) = x₂ + y by abel] at hadd
      exact hadd
    · have hadd := hcone.add_mem (show y ∈ (-x₂) +ᵥ Γ by
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]; exact hy)
        (mem_coneRidge_iff.1 hv).1
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add,
        show x₂ + (y + (x - x₂)) = x + y by abel] at hadd
      exact hadd
  rw [hshift x₁ hx₁, hshift x₀ hx₀]

/-- If the ridge `L` of an affine convex cone `Γ` has strictly smaller dimension than `E`, then
`L` is disjoint from `interior Γ`. -/
theorem IsAffineConvexCone.disjoint_interior_of_lt_finrank
    {Γ : Set E} {L : AffineSubspace ℝ E} {d : ℕ}
    (hΓ : IsAffineConvexCone Γ L d) (hd : d < Module.finrank ℝ E) :
    Disjoint (L : Set E) (interior Γ) := by
  rw [Set.disjoint_left]
  intro x hxL hxint
  obtain ⟨_, hdim, x₀, hx₀, hcone, hridge⟩ := isAffineConvexCone_iff.1 hΓ
  have hshift := hΓ.vadd_eq_of_mem hx₀ hxL
  have hcone' : IsConvexCone ((-x) +ᵥ Γ) := hshift ▸ hcone
  have hridge' : coneRidge ((-x) +ᵥ Γ) = (L.direction : Set E) := hshift ▸ hridge
  have h0int : (0 : E) ∈ interior ((-x) +ᵥ Γ) := by
    rw [show (-x) +ᵥ Γ = (Homeomorph.addLeft (-x)) '' Γ from rfl,
      ← (Homeomorph.addLeft (-x)).image_interior]
    exact ⟨x, hxint, neg_add_cancel x⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0int)
  have hall (v : E) : v ∈ (-x) +ᵥ Γ := by
    by_cases hv : v = 0
    · exact hv ▸ hcone'.zero_mem
    · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      let t : ℝ := r / (2 * ‖v‖)
      have ht : 0 < t := by positivity
      have htv : t • v ∈ (-x) +ᵥ Γ := hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
        have : t * ‖v‖ = r / 2 := by dsimp only [t]; field_simp
        linarith)
      simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using
        (isConvexCone_iff.1 hcone').2.2.2 _ htv t⁻¹ (inv_pos.2 ht)
  have htop : L.direction = ⊤ := by
    ext v; simp only [Submodule.mem_top, iff_true]
    change v ∈ (L.direction : Set E)
    rw [← hridge']; exact mem_coneRidge_iff.2 ⟨hall v, hall (-v)⟩
  rw [htop, finrank_top] at hdim; omega

private def IsConvexCone.toProperCone {Γ : Set E} (hΓ : IsConvexCone Γ) : ProperCone ℝ E where
  toSubmodule :=
    { carrier := Γ
      add_mem' := fun hx hy ↦ hΓ.add_mem hx hy
      zero_mem' := hΓ.zero_mem
      smul_mem' := fun c {_} hx ↦ hΓ.smul_mem_of_nonneg hx c.2 }
  isClosed' := (isConvexCone_iff.1 hΓ).1

private lemma IsConvexCone.exists_nonzero_mem [Nontrivial E] {Γ : Set E} (hΓ : IsConvexCone Γ) :
    ∃ u ∈ Γ, u ≠ 0 := by
  obtain ⟨w, hw⟩ := (isConvexCone_iff.1 hΓ).2.2.1
  by_cases hw0 : w = 0
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hw)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine ⟨(r / (2 * ‖v‖)) • v, hball (by
      rw [Metric.mem_ball, hw0, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
      linarith), smul_ne_zero (by positivity) hv⟩
  · exact ⟨w, interior_subset hw, hw0⟩

/-- Every proper convex cone in a finite-dimensional nontrivial real inner product space admits a
unit vector `ξ` whose inner product with every nonzero element of `Γ` is strictly positive. -/
theorem IsProperConvexCone.exists_unit_inner_pos [FiniteDimensional ℝ E] [Nontrivial E]
    {Γ : Set E} (hΓ : IsProperConvexCone Γ) :
    ∃ ξ : E, ‖ξ‖ = 1 ∧ ∀ z ∈ Γ, z ≠ 0 → 0 < ⟪ξ, z⟫_ℝ := by
  obtain ⟨hΓc, hΓr⟩ := isProperConvexCone_iff.1 hΓ
  let K : ProperCone ℝ E := hΓc.toProperCone
  have hsal : K.IsSalient := ProperCone.isSalient_iff_inter_neg_eq_singleton.2 hΓr
  obtain ⟨ξ₀, hξ₀⟩ := (ProperCone.isSolid_innerDual_iff_isSalient.2 hsal).interior_nonempty
  have hξ₀_pos : ∀ z ∈ Γ, z ≠ 0 → 0 < ⟪ξ₀, z⟫_ℝ := fun z hz hz0 ↦
    ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hξ₀
      (by rw [ProperCone.innerDual_innerDual]; exact hz) hz0
  obtain ⟨u, huΓ, hu0⟩ := hΓc.exists_nonzero_mem
  have hnorm_pos : 0 < ‖ξ₀‖ := norm_pos_iff.2 fun h0 ↦ by
    have := hξ₀_pos u huΓ hu0; simp [h0] at this
  refine ⟨‖ξ₀‖⁻¹ • ξ₀, ?_, fun z hz hz0 ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  · rw [real_inner_smul_left]; exact mul_pos (inv_pos.2 hnorm_pos) (hξ₀_pos z hz hz0)

/-- The cross-section `Γ ∩ {z | ⟪ξ, z⟫_ℝ = 1}` of a proper convex cone by a strictly separating
hyperplane is nonempty and compact. -/
theorem IsProperConvexCone.isCompact_hyperplane_inter [FiniteDimensional ℝ E] [Nontrivial E]
    {Γ : Set E} (hΓ : IsProperConvexCone Γ) {ξ : E}
    (hξ : ∀ z ∈ Γ, z ≠ 0 → 0 < ⟪ξ, z⟫_ℝ) :
    IsCompact (Γ ∩ {z : E | ⟪ξ, z⟫_ℝ = 1}) ∧ (Γ ∩ {z : E | ⟪ξ, z⟫_ℝ = 1}).Nonempty := by
  obtain ⟨hΓc, _⟩ := isProperConvexCone_iff.1 hΓ
  let K : ProperCone ℝ E := hΓc.toProperCone
  have hpos_dual : ∀ z ∈ ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E),
      z ≠ 0 → 0 < ⟪ξ, z⟫_ℝ := fun z hz hz0 ↦
    hξ z (by rwa [ProperCone.innerDual_innerDual] at hz) hz0
  obtain ⟨δ, hδ, hbound⟩ :=
    ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hpos_dual
  have hclosed : IsClosed (Γ ∩ {z : E | ⟪ξ, z⟫_ℝ = 1}) :=
    (isConvexCone_iff.1 hΓc).1.inter (isClosed_eq (continuous_const.inner continuous_id)
      continuous_const)
  have hbdd : Bornology.IsBounded (Γ ∩ {z : E | ⟪ξ, z⟫_ℝ = 1}) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨δ⁻¹, fun z ⟨hzΓ, hz1⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle := hbound z (by rw [ProperCone.innerDual_innerDual]; exact hzΓ)
    rw [show ⟪ξ, z⟫_ℝ = 1 from hz1] at hle
    rw [← one_div, le_div_iff₀ hδ]; linarith
  obtain ⟨u, huΓ, hu0⟩ := hΓc.exists_nonzero_mem
  have hpos := hξ u huΓ hu0
  refine ⟨Metric.isCompact_of_isClosed_isBounded hclosed hbdd,
    ⟨(⟪ξ, u⟫_ℝ)⁻¹ • u, (isConvexCone_iff.1 hΓc).2.2.2 u huΓ _ (inv_pos.2 hpos), ?_⟩⟩
  change ⟪ξ, (⟪ξ, u⟫_ℝ)⁻¹ • u⟫_ℝ = 1
  rw [real_inner_smul_right, inv_mul_cancel₀ hpos.ne']

/-- Under `splitAffineIsometryEquiv`, an affine convex cone `Γ` with `d`-dimensional ridge `L`
splits as a product `ℝ^d × Γ₀` for a proper convex cone `Γ₀` in `EuclideanSpace ℝ (Fin (n - d))`. -/
theorem IsAffineConvexCone.split_eq_prod {n d : ℕ} (hd : d ≤ n)
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsAffineConvexCone Γ L d) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ L) :
    ∃ Γ₀ : Set (EuclideanSpace ℝ (Fin (n - d))),
      IsProperConvexCone Γ₀ ∧
        splitAffineIsometryEquiv hd L (isAffineConvexCone_iff.1 hΓ).2.1 x₀ '' Γ =
          {p | p.snd ∈ Γ₀} := by
  have hdim : Module.finrank ℝ L.direction = d := (isAffineConvexCone_iff.1 hΓ).2.1
  let e := splitAffineIsometryEquiv hd L hdim x₀
  obtain ⟨_, _, x₁, hx₁, hcone₁, hridge₁⟩ := isAffineConvexCone_iff.1 hΓ
  have hshift := hΓ.vadd_eq_of_mem hx₁ hx₀
  have hcone : IsConvexCone ((-x₀) +ᵥ Γ) := hshift ▸ hcone₁
  have hridge : coneRidge ((-x₀) +ᵥ Γ) = (L.direction : Set _) := hshift ▸ hridge₁
  let eLin := splitLinearPart hd L hdim
  have he_img : e '' Γ = eLin '' ((-x₀) +ᵥ Γ) := by
    ext p
    simp only [Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    refine ⟨fun ⟨x, hx, hxp⟩ ↦ ⟨x - x₀, by simpa [add_sub_cancel] using hx,
        hxp ▸ (splitAffineIsometryEquiv_apply hd L hdim x₀ x).symm⟩,
      fun ⟨v, hv, hvp⟩ ↦ ⟨x₀ + v, hv, ?_⟩⟩
    rw [splitAffineIsometryEquiv_apply, add_sub_cancel_left]; exact hvp
  have hconeP : IsConvexCone (e '' Γ) := by
    rw [he_img, isConvexCone_iff]
    obtain ⟨hcl, hcv, hint, hsc⟩ := isConvexCone_iff.1 hcone
    refine ⟨eLin.toHomeomorph.isClosed_image.2 hcl, hcv.linear_image eLin.toLinearMap, ?_, ?_⟩
    · change (interior (eLin.toHomeomorph '' ((-x₀) +ᵥ Γ))).Nonempty
      rw [← eLin.toHomeomorph.image_interior]; exact hint.image eLin
    · rintro _ ⟨v, hv, rfl⟩ t ht; exact ⟨t • v, hsc v hv t ht, map_smul eLin t v⟩
  have hridgeP : coneRidge (e '' Γ) = {p | p.snd = 0} := by
    have hL_eq : eLin '' (L.direction : Set _) = {p | p.snd = 0} := by
      rw [← splitAffineIsometryEquiv_image_subspace hd L hdim hx₀]
      ext p; simp only [Set.mem_image, SetLike.mem_coe]
      exact ⟨fun ⟨v, hv, hvp⟩ ↦ ⟨x₀ + v, by simpa [add_comm, vadd_eq_add] using
          AffineSubspace.vadd_mem_of_mem_direction hv hx₀,
          by rw [splitAffineIsometryEquiv_apply, add_sub_cancel_left]; exact hvp⟩,
        fun ⟨x, hx, hxp⟩ ↦ ⟨x - x₀, by simpa [vsub_eq_sub] using
          AffineSubspace.vsub_mem_direction hx hx₀,
          hxp ▸ (splitAffineIsometryEquiv_apply hd L hdim x₀ x).symm⟩⟩
    rw [← hL_eq, ← hridge, he_img]
    ext p; simp only [mem_coneRidge_iff, Set.mem_image]
    exact ⟨fun ⟨⟨v, hv, hvp⟩, ⟨w, hw, hwp⟩⟩ ↦
        ⟨v, ⟨hv, (eLin.injective (hwp.trans (hvp ▸ map_neg eLin v).symm)) ▸ hw⟩, hvp⟩,
      fun ⟨v, ⟨hv, hnv⟩, hvp⟩ ↦ ⟨⟨v, hv, hvp⟩, ⟨-v, hnv, (map_neg eLin v).trans (congrArg _ hvp)⟩⟩⟩
  let Γ₀ : Set (EuclideanSpace ℝ (Fin (n - d))) := {z | WithLp.toLp 2 (0, z) ∈ e '' Γ}
  have hprod : e '' Γ = {p | p.snd ∈ Γ₀} := by
    ext p; simp only [Set.mem_ofPred_eq, Γ₀]
    have hfst : WithLp.toLp 2 (p.fst, (0 : EuclideanSpace ℝ (Fin (n - d)))) ∈ coneRidge (e '' Γ) :=
      hridgeP.symm ▸ rfl
    have hdecomp : p = WithLp.toLp 2 (p.fst, 0) + WithLp.toLp 2 (0, p.snd) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
    refine ⟨fun hp ↦ ?_, fun hp ↦ hdecomp ▸ hconeP.add_mem (mem_coneRidge_iff.1 hfst).1 hp⟩
    have hadd := hconeP.add_mem hp (mem_coneRidge_iff.1 hfst).2
    have heq : p + -WithLp.toLp 2 (p.fst, 0) = WithLp.toLp 2 (0, p.snd) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
    rwa [heq] at hadd
  refine ⟨Γ₀, isProperConvexCone_iff.2 ⟨isConvexCone_iff.2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩, hprod⟩
  · exact (isConvexCone_iff.1 hconeP).1.preimage
      ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have heq : a • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), z₁) +
        b • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), z₂) =
        WithLp.toLp 2 (0, a • z₁ + b • z₂) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
    simpa [Γ₀, heq] using (isConvexCone_iff.1 hconeP).2.1 hz₁ hz₂ ha hb hab
  · obtain ⟨p, hp⟩ := (isConvexCone_iff.1 hconeP).2.2.1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
    refine ⟨p.snd, mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨r, hr, fun z hz ↦ ?_⟩)⟩
    have hq : WithLp.toLp 2 (p.fst, z) ∈ e '' Γ := hball (by
      rw [Metric.mem_ball, WithLp.prod_dist_eq_of_L2]
      simpa [dist_self, Real.sqrt_sq dist_nonneg] using hz)
    rw [hprod] at hq; exact hq
  · intro z hz t ht
    have heq : t • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), z) =
        WithLp.toLp 2 (0, t • z) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
    simpa [Γ₀, heq] using (isConvexCone_iff.1 hconeP).2.2.2 _ hz t ht
  · ext z; simp only [mem_coneRidge_iff, Set.mem_singleton_iff, Γ₀, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hnz⟩
      have hneg : -WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), z) = WithLp.toLp 2 (0, -z) := by
        apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
      have hmem : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), z) ∈ coneRidge (e '' Γ) :=
        mem_coneRidge_iff.2 ⟨hz, hneg.symm ▸ hnz⟩
      rw [hridgeP] at hmem; exact hmem
    · rintro rfl
      have h0 : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin (n - d))))
          = 0 := by apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
      rw [h0, neg_zero]
      exact ⟨hconeP.zero_mem, hconeP.zero_mem⟩

/-- Every proper convex cone `Γ₀ ⊆ EuclideanSpace ℝ (Fin m)` (`0 < m`) can be mapped strictly
inside the positive orthant `{w | ∀ i, 0 < w i}` (on `Γ₀ \ {0}`) by a volume-preserving linear
automorphism `|det T| = 1`. -/
theorem IsProperConvexCone.exists_det_abs_one_linearEquiv_posOrthant {m : ℕ} (hm : 0 < m)
    {Γ₀ : Set (EuclideanSpace ℝ (Fin m))} (hΓ₀ : IsProperConvexCone Γ₀) :
    ∃ T : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m),
      |LinearMap.det (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))| = 1 ∧
        ∀ z ∈ Γ₀, z ≠ 0 → ∀ i : Fin m, 0 < (T z) i := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hm⟩ 1, 0, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, hm⟩) h; simp at this⟩⟩
  obtain ⟨ξ, hξ_norm, hξ_pos⟩ := hΓ₀.exists_unit_inner_pos
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ {ξ}
  have hU_dim : Module.finrank ℝ U = 1 :=
    finrank_span_singleton fun h ↦ by simp [h] at hξ_norm
  have hUorth_dim : Module.finrank ℝ Uᗮ = m - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal U
    rw [finrank_euclideanSpace_fin, hU_dim] at hsum; omega
  let e_orth : OrthonormalBasis (Fin (m - 1)) ℝ Uᗮ :=
    (stdOrthonormalBasis ℝ Uᗮ).reindex (finCongr hUorth_dim)
  let f_vec : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦
    if _ : i.1 = 0 then ξ else (e_orth ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin m))
  have hf_orth : Orthonormal ℝ f_vec := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [f_vec]; split_ifs
      · exact hξ_norm
      · exact e_orth.orthonormal.1 _
    · dsimp only [f_vec]; split_ifs with hi hj
      · exact absurd (Fin.ext (hi.trans hj.symm)) hij
      · rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' U _).1 (e_orth _).2 ξ (Submodule.subset_span rfl)
      · exact (Submodule.mem_orthogonal' U _).1 (e_orth _).2 ξ (Submodule.subset_span rfl)
      · exact e_orth.orthonormal.2 fun h ↦
          hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hf_orth (by
      rw [Submodule.orthogonal_eq_bot_iff]
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hf_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])
  let Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := b.repr
  have hQ_det :
      |LinearMap.det (Q : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))| = 1 := by
    rw [← LinearMap.normDet_eq_abs_det]
    exact Q.toLinearIsometry.normDet_eq_one
  have hQ_zero (z : EuclideanSpace ℝ (Fin m)) : (Q z) ⟨0, hm⟩ = ⟪ξ, z⟫_ℝ := by
    change b.repr z ⟨0, hm⟩ = ⟪ξ, z⟫_ℝ
    rw [b.repr_apply_apply]
    have hb0 : b ⟨0, hm⟩ = ξ := by
      change (⇑(OrthonormalBasis.mkOfOrthogonalEqBot hf_orth _)) ⟨0, hm⟩ = ξ
      rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]; simp [f_vec]
    rw [hb0]
  obtain ⟨hcomp, _⟩ := hΓ₀.isCompact_hyperplane_inter hξ_pos
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  let c : ℝ := max R 0 + 1
  let Sfun : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun w ↦
    WithLp.toLp 2 fun i : Fin m ↦ w i + if i.1 = 0 then 0 else c * w ⟨0, hm⟩
  let Sinv : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun w ↦
    WithLp.toLp 2 fun i : Fin m ↦ w i - if i.1 = 0 then 0 else c * w ⟨0, hm⟩
  let S : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := Sfun
      map_add' := fun x y ↦ by
        ext i; simp only [Sfun, PiLp.add_apply]
        by_cases hi : i.1 = 0 <;> simp [hi]; ring
      map_smul' := fun r x ↦ by
        ext i; simp only [Sfun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        by_cases hi : i.1 = 0 <;> simp [hi]; ring
      invFun := Sinv
      left_inv := fun w ↦ by
        ext i; simp only [Sfun, Sinv]
        by_cases hi : i.1 = 0 <;> simp [hi]
      right_inv := fun w ↦ by
        ext i; simp only [Sfun, Sinv]
        by_cases hi : i.1 = 0 <;> simp [hi] }
  have hS_det :
      LinearMap.det (S : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = 1 := by
    let stdB := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    rw [← LinearMap.det_toMatrix stdB]
    let M := LinearMap.toMatrix stdB stdB (S : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _)
    have hM_entry (i j : Fin m) :
        M i j = (if i = j then 1 else 0) + if i.1 ≠ 0 ∧ j.1 = 0 then c else 0 := by
      simp only [M, LinearMap.toMatrix_apply, stdB, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr]
      change (Sfun (EuclideanSpace.single j 1)) i = _
      simp only [Sfun, EuclideanSpace.single, PiLp.single_apply]
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · by_cases hj0 : j.1 = 0
        · simp [hi0, hj0, show (⟨0, hm⟩ : Fin m) = j from Fin.ext hj0.symm]
        · simp [hi0, hj0, show (⟨0, hm⟩ : Fin m) ≠ j from fun h ↦ hj0 (congrArg Fin.val h).symm]
    have htri : M.IsLowerTriangular := fun i j hij ↦ by
      have hlt : i.1 < j.1 := hij
      rw [hM_entry]
      simp [show i ≠ j from fun h ↦ by subst h; exact lt_irrefl _ hlt, show j.1 ≠ 0 by omega]
    rw [Matrix.det_of_isLowerTriangular M htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [hM_entry]; simp [show ¬ (i.1 ≠ 0 ∧ i.1 = 0) by omega]
  refine ⟨Q.toLinearEquiv.trans S, ?_, fun z hz hz0 i ↦ ?_⟩
  · change |LinearMap.det ((S : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _).comp
      (Q : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] _))| = 1
    rw [LinearMap.det_comp, hS_det, one_mul, hQ_det]
  · change (Sfun (Q z)) i > 0
    have hξz : 0 < ⟪ξ, z⟫_ℝ := hξ_pos z hz hz0
    simp only [Sfun]
    split_ifs with hi0
    · rw [show i = ⟨0, hm⟩ from Fin.ext hi0, add_zero, hQ_zero]; exact hξz
    · have hunit : (⟪ξ, z⟫_ℝ)⁻¹ • z ∈ Γ₀ ∩ {w | ⟪ξ, w⟫_ℝ = 1} :=
        ⟨(isConvexCone_iff.1 (isProperConvexCone_iff.1 hΓ₀).1).2.2.2 z hz _ (inv_pos.2 hξz), by
          change ⟪ξ, (⟪ξ, z⟫_ℝ)⁻¹ • z⟫_ℝ = 1
          rw [real_inner_smul_right, inv_mul_cancel₀ hξz.ne']⟩
      have hnorm_le : ‖(⟪ξ, z⟫_ℝ)⁻¹ • z‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hunit
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hξz.le), inv_mul_le_iff₀ hξz] at hnorm_le
      have hcoord : |(Q z) i| ≤ ‖z‖ :=
        (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le (Q z) i).trans_eq (Q.norm_map z))
      have hneg_le : -‖z‖ ≤ (Q z) i := by linarith [(abs_le.1 hcoord).1]
      have hlt : ‖z‖ < c * ⟪ξ, z⟫_ℝ := by
        calc ‖z‖ ≤ R * ⟪ξ, z⟫_ℝ := by linarith
          _ ≤ max R 0 * ⟪ξ, z⟫_ℝ := mul_le_mul_of_nonneg_right (le_max_left R 0) hξz.le
          _ < (max R 0 + 1) * ⟪ξ, z⟫_ℝ := by nlinarith
      rw [hQ_zero]; linarith

/-- **Lemma 3.5 (`\label{lemma_twocones}`, extended-distance version).** If `Γ` is a proper convex
cone and `Γ'` is a convex cone whose interior contains `Γ \ {0}`, then there exists `c > 0` such
that `ENNReal.ofReal (c * ‖x‖) ≤ Metric.infEDist x (frontier Γ')` for all `x ∈ Γ`. -/
theorem exists_mul_norm_le_infEdist_frontier_of_properCone [FiniteDimensional ℝ E]
    {Γ Γ' : Set E} (hΓ : IsProperConvexCone Γ) (hΓ' : IsConvexCone Γ')
    (hsub : Γ \ {0} ⊆ interior Γ') :
    ∃ c > 0, ∀ x ∈ Γ, ENNReal.ofReal (c * ‖x‖) ≤ Metric.infEDist x (frontier Γ') := by
  by_cases hnt : Nontrivial E
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
    rw [Subsingleton.eq_zero x, norm_zero, mul_zero, ENNReal.ofReal_zero]; exact zero_le
  obtain ⟨ξ, _, hξ_pos⟩ := hΓ.exists_unit_inner_pos
  obtain ⟨hcomp, hne⟩ := hΓ.isCompact_hyperplane_inter hξ_pos
  by_cases hfr_empty : frontier Γ' = ∅
  · exact ⟨1, zero_lt_one, fun x _ ↦ by rw [hfr_empty, Metric.infEDist_empty]; exact le_top⟩
  have hfr_ne : (frontier Γ').Nonempty := Set.nonempty_iff_ne_empty.2 hfr_empty
  have hcont : ContinuousOn (fun x : E ↦ Metric.infDist x (frontier Γ') / ‖x‖)
      (Γ ∩ {z | ⟪ξ, z⟫_ℝ = 1}) :=
    (Metric.continuous_infDist_pt (frontier Γ')).continuousOn.div continuous_norm.continuousOn
      fun x hx h0 ↦ by
        rw [norm_eq_zero] at h0; have h1 : ⟪ξ, x⟫_ℝ = 1 := hx.2; simp [h0] at h1
  obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by have h1 : ⟪ξ, x₀⟫_ℝ = 1 := hx₀.2; simp [h0] at h1
  have hdist_pos : 0 < Metric.infDist x₀ (frontier Γ') := by
    rw [← isClosed_frontier.notMem_iff_infDist_pos hfr_ne]
    exact fun h ↦ h.2 (hsub ⟨hx₀.1, hx₀_ne⟩)
  refine ⟨Metric.infDist x₀ (frontier Γ') / ‖x₀‖, div_pos hdist_pos (norm_pos_iff.2 hx₀_ne),
    fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  let t : ℝ := ⟪ξ, x⟫_ℝ
  have ht_pos : 0 < t := hξ_pos x hx hx0
  let y : E := t⁻¹ • x
  have hx_eq : x = t • y := by dsimp only [y]; rw [smul_inv_smul₀ ht_pos.ne']
  have hy_mem : y ∈ Γ ∩ {z | ⟪ξ, z⟫_ℝ = 1} :=
    ⟨(isConvexCone_iff.1 (isProperConvexCone_iff.1 hΓ).1).2.2.2 x hx t⁻¹ (inv_pos.2 ht_pos), by
      change ⟪ξ, t⁻¹ • x⟫_ℝ = 1; rw [real_inner_smul_right, inv_mul_cancel₀ ht_pos.ne']⟩
  have hmul : (Metric.infDist x₀ (frontier Γ') / ‖x₀‖) * ‖y‖ ≤ Metric.infDist y (frontier Γ') :=
    (le_div_iff₀ (norm_pos_iff.2 (smul_ne_zero (inv_ne_zero ht_pos.ne') hx0))).1 (hmin hy_mem)
  have hfr_scale : (Homeomorph.smulOfNeZero t ht_pos.ne') '' frontier Γ' = frontier Γ' := by
    rw [(Homeomorph.smulOfNeZero t ht_pos.ne').image_frontier]
    congr 1; ext z; simp only [Set.mem_image, Homeomorph.smulOfNeZero_apply]
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (isConvexCone_iff.1 hΓ').2.2.2 w hw t ht_pos,
      fun hz ↦ ⟨t⁻¹ • z, (isConvexCone_iff.1 hΓ').2.2.2 z hz t⁻¹ (inv_pos.2 ht_pos),
        smul_inv_smul₀ ht_pos.ne' z⟩⟩
  have hdist_scale : Metric.infDist x (frontier Γ') = t * Metric.infDist y (frontier Γ') := by
    have hbij (w : E) : dist x w = t * dist y (t⁻¹ • w) := by
      rw [hx_eq, dist_eq_norm, dist_eq_norm,
        (show t • y - w = t • (y - t⁻¹ • w) by rw [smul_sub, smul_inv_smul₀ ht_pos.ne' w]),
        norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmem_inv (w : E) (hw : w ∈ frontier Γ') : t⁻¹ • w ∈ frontier Γ' := by
      obtain ⟨v, hv, rfl⟩ := hfr_scale ▸ hw
      simpa [Homeomorph.smulOfNeZero_apply, inv_smul_smul₀ ht_pos.ne'] using hv
    have hmem_fwd (w : E) (hw : w ∈ frontier Γ') : t • w ∈ frontier Γ' := hfr_scale ▸ ⟨w, hw, rfl⟩
    have _ : Nonempty (frontier Γ') := hfr_ne.to_subtype
    rw [Metric.infDist_eq_iInf, Metric.infDist_eq_iInf, Real.mul_iInf_of_nonneg ht_pos.le]
    refine le_antisymm (le_ciInf fun w ↦ ?_) (le_ciInf fun w ↦ ?_)
    · calc ⨅ u : frontier Γ', dist x u
          ≤ dist x (⟨t • (w : E), hmem_fwd w w.2⟩ : frontier Γ') :=
            ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ dist_nonneg⟩ _
        _ = t * dist y w := by rw [hbij, inv_smul_smul₀ ht_pos.ne']
    · calc ⨅ u : frontier Γ', t * dist y u
          ≤ t * dist y (⟨t⁻¹ • (w : E), hmem_inv w w.2⟩ : frontier Γ') :=
            ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ mul_nonneg ht_pos.le dist_nonneg⟩ _
        _ = dist x w := (hbij w).symm
  rw [ENNReal.ofReal_le_iff_le_toReal (Metric.infEDist_ne_top hfr_ne)]
  change (Metric.infDist x₀ (frontier Γ') / ‖x₀‖) * ‖x‖ ≤ Metric.infDist x (frontier Γ')
  rw [hdist_scale, hx_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
  calc (Metric.infDist x₀ (frontier Γ') / ‖x₀‖) * (t * ‖y‖)
      = t * ((Metric.infDist x₀ (frontier Γ') / ‖x₀‖) * ‖y‖) := by ring
    _ ≤ t * Metric.infDist y (frontier Γ') := mul_le_mul_of_nonneg_left hmul ht_pos.le

/-- **Lemma 3.5 (`\label{lemma_twocones}`, real-distance version).** If `Γ` is a proper convex cone
and `Γ' ≠ Set.univ` is a convex cone whose interior contains `Γ \ {0}`, then there exists `c > 0`
such that `c * ‖x‖ ≤ Metric.infDist x (frontier Γ')` for all `x ∈ Γ`. -/
theorem exists_mul_norm_le_infDist_frontier_of_properCone [FiniteDimensional ℝ E]
    {Γ Γ' : Set E} (hΓ : IsProperConvexCone Γ) (hΓ' : IsConvexCone Γ')
    (hsub : Γ \ {0} ⊆ interior Γ') (hΓ'_ne : Γ' ≠ Set.univ) :
    ∃ c > 0, ∀ x ∈ Γ, c * ‖x‖ ≤ Metric.infDist x (frontier Γ') := by
  obtain ⟨c, hc, hle⟩ := exists_mul_norm_le_infEdist_frontier_of_properCone hΓ hΓ' hsub
  have hfr_ne : (frontier Γ').Nonempty := by
    rw [nonempty_frontier_iff]
    obtain ⟨w, hw⟩ := (isConvexCone_iff.1 hΓ').2.2.1
    exact ⟨⟨w, interior_subset hw⟩, hΓ'_ne⟩
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal (Metric.infEDist_ne_top hfr_ne)).1 (hle x hx)

/-- Coercive inner-product bound on a proper convex cone: for any unit vector `ξ` strictly positive
on `Γ \ {0}`, there exists `c ∈ (0, 1)` with `c * ‖z‖ ≤ ⟪ξ, z⟫_ℝ ≤ ‖z‖` for all `z ∈ Γ`. -/
theorem IsProperConvexCone.exists_mul_norm_le_inner [FiniteDimensional ℝ E]
    {Γ : Set E} (hΓ : IsProperConvexCone Γ) {ξ : E} (hξ_norm : ‖ξ‖ = 1)
    (hξ_pos : ∀ z ∈ Γ, z ≠ 0 → 0 < ⟪ξ, z⟫_ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Γ, c * ‖z‖ ≤ ⟪ξ, z⟫_ℝ ∧ ⟪ξ, z⟫_ℝ ≤ ‖z‖ := by
  let H : Set E := {z | 0 ≤ ⟪ξ, z⟫_ℝ}
  have hH_open_sub : {z : E | 0 < ⟪ξ, z⟫_ℝ} ⊆ interior H :=
    interior_maximal (fun _ hz ↦ show 0 ≤ ⟪ξ, _⟫_ℝ from le_of_lt hz)
      (isOpen_lt continuous_const (continuous_const.inner continuous_id))
  have hH_cone : IsConvexCone H := isConvexCone_iff.2
    ⟨isClosed_le continuous_const (continuous_const.inner continuous_id),
      fun x hx y hy a b ha hb _ ↦ by
        change 0 ≤ ⟪ξ, a • x + b • y⟫_ℝ
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy),
      ⟨ξ, hH_open_sub (by change 0 < ⟪ξ, ξ⟫_ℝ; rw [real_inner_self_eq_norm_sq, hξ_norm]; norm_num)⟩,
      fun x hx t ht ↦ by
        change 0 ≤ ⟪ξ, t • x⟫_ℝ; rw [real_inner_smul_right]; exact mul_nonneg ht.le hx⟩
  have hH_ne_univ : H ≠ Set.univ := fun h ↦ by
    have hmem : -ξ ∈ H := h ▸ Set.mem_univ (-ξ)
    change 0 ≤ ⟪ξ, -ξ⟫_ℝ at hmem
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hξ_norm] at hmem; linarith
  obtain ⟨c₀, hc₀, hdist⟩ := exists_mul_norm_le_infDist_frontier_of_properCone hΓ hH_cone
    (fun z ⟨hzΓ, hz0⟩ ↦ hH_open_sub (hξ_pos z hzΓ hz0)) hH_ne_univ
  refine ⟨min c₀ (1 / 2), ⟨lt_min hc₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun z hz ↦ ⟨?_, ?_⟩⟩
  · have hz_nonneg : 0 ≤ ⟪ξ, z⟫_ℝ := by
      by_cases hz0 : z = 0
      · simp [hz0]
      · exact (hξ_pos z hz hz0).le
    let w : E := z - ⟪ξ, z⟫_ℝ • ξ
    have hw_fr : w ∈ frontier H := by
      have hw_eq : ⟪ξ, w⟫_ℝ = 0 := by
        simp [w, inner_sub_right, real_inner_smul_right, hξ_norm]
      refine ⟨subset_closure (show 0 ≤ ⟪ξ, w⟫_ℝ by linarith), fun hw_int ↦ ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hw_int)
      have hmem : 0 ≤ ⟪ξ, w - (r / 2) • ξ⟫_ℝ := hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, hξ_norm, mul_one]; exact half_lt_self hr)
      rw [inner_sub_right, hw_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hξ_norm] at hmem
      linarith
    calc min c₀ (1 / 2) * ‖z‖
        ≤ c₀ * ‖z‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg z)
      _ ≤ Metric.infDist z (frontier H) := hdist z hz
      _ ≤ dist z w := Metric.infDist_le_dist_of_mem hw_fr
      _ = ⟪ξ, z⟫_ℝ := by
          rw [dist_eq_norm, show z - w = ⟪ξ, z⟫_ℝ • ξ by simp [w], norm_smul,
            Real.norm_of_nonneg hz_nonneg, hξ_norm, mul_one]
  · calc ⟪ξ, z⟫_ℝ ≤ |⟪ξ, z⟫_ℝ| := le_abs_self _
      _ ≤ ‖ξ‖ * ‖z‖ := abs_real_inner_le_norm ξ z
      _ = ‖z‖ := by rw [hξ_norm, one_mul]

private lemma isProperConvexCone_iceCreamCone {e : E} (he : ‖e‖ = 1) {θ : ℝ} (hθ : 0 < θ) :
    IsProperConvexCone {z : E | ‖z - ⟪e, z⟫_ℝ • e‖ ≤ θ * ⟪e, z⟫_ℝ} := by
  have hcont_lhs : Continuous fun z : E ↦ ‖z - ⟪e, z⟫_ℝ • e‖ := by fun_prop
  have hcont_rhs : Continuous fun z : E ↦ θ * ⟪e, z⟫_ℝ := by fun_prop
  refine isProperConvexCone_iff.2 ⟨isConvexCone_iff.2 ⟨isClosed_le hcont_lhs hcont_rhs,
    ?_, ?_, ?_⟩, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ a b ha hb _
    change ‖(a • z₁ + b • z₂) - ⟪e, a • z₁ + b • z₂⟫_ℝ • e‖ ≤ θ * ⟪e, a • z₁ + b • z₂⟫_ℝ
    have heq : (a • z₁ + b • z₂) - ⟪e, a • z₁ + b • z₂⟫_ℝ • e =
        a • (z₁ - ⟪e, z₁⟫_ℝ • e) + b • (z₂ - ⟪e, z₂⟫_ℝ • e) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; module
    rw [heq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc ‖a • (z₁ - ⟪e, z₁⟫_ℝ • e) + b • (z₂ - ⟪e, z₂⟫_ℝ • e)‖
        ≤ ‖a • (z₁ - ⟪e, z₁⟫_ℝ • e)‖ + ‖b • (z₂ - ⟪e, z₂⟫_ℝ • e)‖ := norm_add_le _ _
      _ = a * ‖z₁ - ⟪e, z₁⟫_ℝ • e‖ + b * ‖z₂ - ⟪e, z₂⟫_ℝ • e‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (θ * ⟪e, z₁⟫_ℝ) + b * (θ * ⟪e, z₂⟫_ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
      _ = θ * (a * ⟪e, z₁⟫_ℝ + b * ⟪e, z₂⟫_ℝ) := by ring
  · refine ⟨e, interior_maximal (fun _ hz ↦ le_of_lt hz) (isOpen_lt hcont_lhs hcont_rhs) ?_⟩
    change ‖e - ⟪e, e⟫_ℝ • e‖ < θ * ⟪e, e⟫_ℝ
    rw [real_inner_self_eq_norm_sq, he, one_pow, one_smul, sub_self, norm_zero, mul_one]
    exact hθ
  · intro z hz t ht
    change ‖t • z - ⟪e, t • z⟫_ℝ • e‖ ≤ θ * ⟪e, t • z⟫_ℝ
    rw [(show t • z - ⟪e, t • z⟫_ℝ • e = t • (z - ⟪e, z⟫_ℝ • e) by
        rw [real_inner_smul_right]; module),
      norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right]
    have := mul_le_mul_of_nonneg_left hz ht.le; linarith
  · ext z; simp only [mem_coneRidge_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hz, hnz⟩ ↦ ?_, fun h ↦ by simp [h]⟩
    have h1 : 0 ≤ ⟪e, z⟫_ℝ := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hz) hθ
    have h2 : 0 ≤ ⟪e, -z⟫_ℝ := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hnz) hθ
    rw [inner_neg_right, neg_nonneg] at h2
    rw [le_antisymm h2 h1, zero_smul, sub_zero, mul_zero] at hz
    exact norm_le_zero_iff.1 hz

/-- **Shared flat-piece interior cone construction (Sections 3 & 4).** Given an open convex nonempty
`Ω` in `WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))`, and an open neighborhood
`U'` of `0` in `EuclideanSpace ℝ (Fin d)` such that `U' × {0} ⊆ frontier Ω` (which forces `m ≥ 1`),
there exist an open convex neighborhood `U ⊆ U'` of `0`, a proper convex cone `Γ₀` in
`EuclideanSpace ℝ (Fin m)`, and `ε > 0` such that `U × (Γ₀ ∩ B_ε \ {0}) ⊆ Ω`. -/
theorem exists_open_convex_properCone_subset {d m : ℕ}
    {Ω : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    {U' : Set (EuclideanSpace ℝ (Fin d))} (hU'o : IsOpen U')
    (h0U' : (0 : EuclideanSpace ℝ (Fin d)) ∈ U')
    (hfr : ∀ y ∈ U', WithLp.toLp 2 (y, (0 : EuclideanSpace ℝ (Fin m))) ∈ frontier Ω) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin d))) (Γ₀ : Set (EuclideanSpace ℝ (Fin m))) (ε : ℝ),
      IsOpen U ∧ Convex ℝ U ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ U ∧ U ⊆ U' ∧
        IsProperConvexCone Γ₀ ∧ 0 < ε ∧
        ∀ y ∈ U, ∀ z ∈ Γ₀, 0 < ‖z‖ → ‖z‖ < ε → WithLp.toLp 2 (y, z) ∈ Ω := by
  obtain ⟨r₀, hr₀, hr₀U'⟩ := Metric.mem_nhds_iff.1 (hU'o.mem_nhds h0U')
  obtain ⟨p₁, hp₁⟩ := hΩne
  let s : ℝ := min (1 / 2) (r₀ / (2 * (‖p₁.fst‖ + 1)))
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have h1s : 0 < 1 - s := sub_pos.2 ((min_le_left _ _).trans_lt (by norm_num))
  let y₂ : EuclideanSpace ℝ (Fin d) := (-(s / (1 - s))) • p₁.fst
  have hy₂_U' : y₂ ∈ U' := hr₀U' (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hs0 h1s)]
    have h12 : (1 / 2 : ℝ) ≤ 1 - s := by
      linarith [min_le_left (1 / 2 : ℝ) (r₀ / (2 * (‖p₁.fst‖ + 1)))]
    have hs_le : s ≤ r₀ / (2 * (‖p₁.fst‖ + 1)) := min_le_right _ _
    have hdiv : s / (1 - s) ≤ 2 * s := by rw [div_le_iff₀ h1s]; nlinarith
    calc (s / (1 - s)) * ‖p₁.fst‖
        ≤ (2 * s) * ‖p₁.fst‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
      _ ≤ 2 * (r₀ / (2 * (‖p₁.fst‖ + 1))) * ‖p₁.fst‖ := by nlinarith [norm_nonneg p₁.fst]
      _ = r₀ * (‖p₁.fst‖ / (‖p₁.fst‖ + 1)) := by field_simp
      _ < r₀ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hr₀
      _ = r₀ := mul_one r₀)
  let p₀ := (1 - s) • WithLp.toLp 2 (y₂, (0 : EuclideanSpace ℝ (Fin m))) + s • p₁
  have hp₀_int : p₀ ∈ Ω := interior_subset (hΩc.combo_closure_interior_mem_interior
    (frontier_subset_closure (hfr y₂ hy₂_U')) (hΩo.interior_eq.symm ▸ hp₁) h1s.le hs0 (by ring))
  have hp₀_fst : p₀.fst = 0 := by
    simp only [p₀, y₂, WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst, smul_smul]
    rw [show (1 - s) * -(s / (1 - s)) = -s by field_simp, neg_smul, neg_add_cancel]
  set z₀ : EuclideanSpace ℝ (Fin m) := p₀.snd
  have hz₀_mem : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), z₀) ∈ Ω := by
    have heq : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), z₀) = p₀ := by
      apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [hp₀_fst, z₀]
    rwa [heq]
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ (hfr 0 h0U').2 (hΩo.interior_eq.symm ▸ (h0 ▸ hz₀_mem))
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.2 hz₀_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hΩo.mem_nhds hz₀_mem)
  let ρ : ℝ := min (δ / 2) (min (‖z₀‖ / 2) (r₀ / 2))
  have hρ_pos : 0 < ρ := lt_min (half_pos hδ) (lt_min (half_pos hz₀_pos) (half_pos hr₀))
  have hρ_le_δ : ρ ≤ δ / 2 := min_le_left _ _
  have hρ_le_r₀ : ρ ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let e : EuclideanSpace ℝ (Fin m) := ‖z₀‖⁻¹ • z₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz₀_pos.le), inv_mul_cancel₀ hz₀_pos.ne']
  let θ : ℝ := ρ / (4 * ‖z₀‖)
  have hθ_pos : 0 < θ := by positivity
  let Γ₀ : Set (EuclideanSpace ℝ (Fin m)) := {z | ‖z - ⟪e, z⟫_ℝ • e‖ ≤ θ * ⟪e, z⟫_ℝ}
  refine ⟨Metric.ball 0 (ρ / 2), Γ₀, ‖z₀‖ / 2, Metric.isOpen_ball, convex_ball 0 (ρ / 2),
    Metric.mem_ball_self (half_pos hρ_pos),
    fun _ hy ↦ hr₀U' (Metric.ball_subset_ball (by linarith) hy),
    isProperConvexCone_iceCreamCone he_norm hθ_pos, half_pos hz₀_pos, ?_⟩
  intro y hy z hz hzn_pos hzn_lt
  have hz' : ‖z - ⟪e, z⟫_ℝ • e‖ ≤ θ * ⟪e, z⟫_ℝ := hz
  have hez_pos : 0 < ⟪e, z⟫_ℝ := by
    rcases (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hz') hθ_pos).eq_or_lt with h0 | h
    · rw [← h0, zero_smul, sub_zero, mul_zero] at hz'
      simp [norm_le_zero_iff.1 hz'] at hzn_pos
    · exact h
  let t : ℝ := ⟪e, z⟫_ℝ / ‖z₀‖
  have ht0 : 0 < t := div_pos hez_pos hz₀_pos
  have hez_le : ⟪e, z⟫_ℝ ≤ ‖z‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm e z).trans_eq (by rw [he_norm, one_mul]))
  have h1t_pos : 0 < 1 - t := by
    have : t < 1 / 2 := (div_lt_iff₀ hz₀_pos).2 (by linarith)
    linarith
  let y' : EuclideanSpace ℝ (Fin d) := (1 - t)⁻¹ • y
  have hy'_U' : y' ∈ U' := hr₀U' (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 h1t_pos.le)]
    have hy_lt : ‖y‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hinv_lt : (1 - t)⁻¹ < 2 := by
      rw [inv_lt_iff_one_lt_mul₀ h1t_pos]
      have : t < 1 / 2 := (div_lt_iff₀ hz₀_pos).2 (by linarith)
      linarith
    calc (1 - t)⁻¹ * ‖y‖ ≤ 2 * ‖y‖ := mul_le_mul_of_nonneg_right hinv_lt.le (norm_nonneg _)
      _ < 2 * (ρ / 2) := mul_lt_mul_of_pos_left hy_lt zero_lt_two
      _ = ρ := by ring
      _ < r₀ := by linarith)
  let w : EuclideanSpace ℝ (Fin m) := t⁻¹ • z
  have hteq : t⁻¹ * ⟪e, z⟫_ℝ = ‖z₀‖ := by dsimp only [t]; field_simp [hez_pos.ne', hz₀_pos.ne']
  have hw_z₀ : ‖w - z₀‖ < δ := by
    have hsub_eq : w - z₀ = t⁻¹ • (z - ⟪e, z⟫_ℝ • e) := by
      dsimp only [w]
      rw [smul_sub, smul_smul, hteq]; simp [e, smul_inv_smul₀ hz₀_pos.ne']
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    calc t⁻¹ * ‖z - ⟪e, z⟫_ℝ • e‖
        ≤ t⁻¹ * (θ * ⟪e, z⟫_ℝ) := mul_le_mul_of_nonneg_left hz' (inv_nonneg.2 ht0.le)
      _ = θ * (t⁻¹ * ⟪e, z⟫_ℝ) := by ring
      _ = ρ / 4 := by rw [hteq]; dsimp only [θ]; field_simp [hz₀_pos.ne']
      _ < δ := by linarith
  have hw_Ω : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), w) ∈ Ω := hball (by
    rw [Metric.mem_ball, WithLp.prod_dist_eq_of_L2]
    simpa [dist_self, dist_eq_norm, Real.sqrt_sq (norm_nonneg _)] using hw_z₀)
  have hcomb : (1 - t) • WithLp.toLp 2 (y', (0 : EuclideanSpace ℝ (Fin m))) +
      t • WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), w) = WithLp.toLp 2 (y, z) := by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · simp [y', smul_smul, mul_inv_cancel₀ h1t_pos.ne']
    · simp [w, smul_smul, mul_inv_cancel₀ ht0.ne']
  rw [← hcomb]
  exact interior_subset (hΩc.combo_closure_interior_mem_interior
    (frontier_subset_closure (hfr y' hy'_U')) (hΩo.interior_eq.symm ▸ hw_Ω)
    h1t_pos.le ht0 (by ring))

end ConvexCones

end Papers.arxiv_2610_12165
end
