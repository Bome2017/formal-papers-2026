module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Travis Dillon, "Small lattice polytopes
   have few vertices", arXiv:2606.30856, https://arxiv.org/abs/2606.30856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30856.Basic
public import Papers.arxiv_2606_30856.ParallelotopeNormal
public import Papers.arxiv_2606_30856.IrredundantFacets
public import Papers.arxiv_2606_30856.RestrictedTowers
public import Papers.arxiv_2606_30856.SimplexAndReverseIso

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Outward Facet Normals, Critical Subspace Index, and Linear Image Reductions

This module establishes the linear-algebraic and facet-enumeration infrastructure used in
Sections 2.1 and 3 of Travis Dillon's paper *Small lattice polytopes have few vertices*
(`arXiv:2606.30856v1`):

* `norm_invAdjoint_ordered_ge_of_span_top`: lower bound on `‖A^{-\top} h_ℓ‖` when `|det A| = 1`,
  `h_0, …, h_ℓ` are distinct nonzero vectors in `ℤ^d` with nondecreasing `‖A^{-\top} h_i‖`, and
  `A^{-\top} h_0, …, A^{-\top} h_ℓ` span `ℝ^d` (`\label{eq:m_i-upper-bound}`).
* `SortedFacetSetup` and `exists_sorted_facet_setup`: constructs outward-oriented integer facet
  normals `h_i ∈ ℤ^d \ {0}` sorted so that `‖A^{-\top} h_i‖` is nondecreasing, together with the
  largest index `r ≤ k` for which `A^{-\top} h_0, …, A^{-\top} h_{r - 1}` lie in a proper
  subspace of `ℝ^d`, and the sublattice pullbacks `F_tilde i ⊆ ℝ^{d - 1}`.
* `restricted_vertex_sum_after_linearEquiv`, `restricted_tower_sum_after_linearEquiv`, and
  `volume_latticePolytope_ge_inv_factorial`: restricted vertex/tower sums on `A '' P` and the
  `(m!)⁻¹` volume lower bound for full-dimensional lattice polytopes.
-/

@[expose] public section

namespace Papers.arxiv_2606_30856

open scoped EuclideanGeometry ENNReal Matrix Pointwise RealInnerProductSpace
open Convex MeasureTheory Metric Set TauCeti

/-- A nonempty convex subset `P ⊆ EuclideanSpace ℝ (Fin d)` with `affineDim P = d` has nonempty
interior. -/
theorem nonempty_interior_of_affineDim_eq {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP_conv : Convex ℝ P) (hPne : P.Nonempty) (hdim : affineDim P = d) :
    (interior P).Nonempty := by
  have hspan : affineSpan ℝ P = ⊤ := by
    have hvsp : vectorSpan ℝ P = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [← affineDim_def, hdim, finrank_euclideanSpace_fin])
    obtain ⟨p₁, hp₁⟩ := hPne
    exact AffineSubspace.ext_of_direction_eq
      (by rw [direction_affineSpan, hvsp, AffineSubspace.direction_top])
      ⟨p₁, subset_affineSpan ℝ P hp₁, trivial⟩
  exact hP_conv.interior_nonempty_iff_affineSpan_eq_top.mpr hspan

/-! ### 1. Lower bound on `‖A^{-\top} h_ℓ‖` (`eq:m_i-upper-bound`) -/

section InvAdjointOrderedBound

/-- If `|det A| = 1`, then `|det (A^{-\top})| = 1`. -/
theorem abs_det_invAdjoint {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hdet : |LinearMap.det A.toLinearMap| = 1) :
    |LinearMap.det (invAdjoint A).toLinearMap| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M_A := LinearMap.toMatrix b b A.toLinearMap
  let M_T := LinearMap.toMatrix b b (invAdjoint A).toLinearMap
  have hprod : M_Tᵀ * M_A = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hinner : inner ℝ ((invAdjoint A) (EuclideanSpace.basisFun (Fin d) ℝ i))
        (A (EuclideanSpace.basisFun (Fin d) ℝ j)) = ∑ k : Fin d, M_T k i * M_A k j := by
      rw [← (EuclideanSpace.basisFun (Fin d) ℝ).repr.inner_map_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [M_T, M_A, b, LinearMap.toMatrix_apply, RCLike.inner_apply, mul_comm]
    rw [← hinner, inner_invAdjoint_apply,
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal]
  have hdet_mul : |M_T.det| * |M_A.det| = 1 := by
    rw [← abs_mul, ← Matrix.det_transpose, ← Matrix.det_mul, hprod, Matrix.det_one, abs_one]
  rw [← LinearMap.det_toMatrix b A.toLinearMap] at hdet
  rw [← LinearMap.det_toMatrix b (invAdjoint A).toLinearMap]
  nlinarith [abs_nonneg M_T.det]

/-- Any linear equivalence `T` with `|det T| = 1` preserves `volume.real`. -/
theorem volume_real_image_linearEquiv_of_abs_det_eq_one {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hdet : |LinearMap.det T.toLinearMap| = 1) (S : Set (EuclideanSpace ℝ (Fin d))) :
    volume.real (T '' S) = volume.real S := by
  change volume.real (T.toLinearMap '' S) = volume.real S
  rw [measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), hdet, one_mul, measureReal_def]

/-- Lower bound on `‖A^{-\top} h_ℓ‖` (`\label{eq:m_i-upper-bound}`, Section 2.1): when
`|det A| = 1`, `h` is injective into `ℤ^d \ {0}`, `i ↦ ‖A^{-\top} h_i‖` is monotone, and
`A^{-\top} h_0, …, A^{-\top} h_ℓ` span `ℝ^d`, we have
`((ℓ + 2 - d) / (d! · Vol(B_1)))^{1/d} ≤ ‖A^{-\top} h_ℓ‖`. -/
theorem norm_invAdjoint_ordered_ge_of_span_top {d k ℓ : ℕ} (hd : 1 ≤ d) (hℓ : ℓ < k)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hdet : |LinearMap.det A.toLinearMap| = 1)
    (h : Fin k → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective h)
    (hlat : ∀ i, h i ∈ (zLattice d : Set (EuclideanSpace ℝ (Fin d))))
    (hne : ∀ i, h i ≠ 0) (hmono : Monotone (fun i ↦ ‖invAdjoint A (h i)‖))
    (hspan : Submodule.span ℝ
      (Set.range (fun j : Fin (ℓ + 1) ↦ invAdjoint A (h ⟨j.val, by omega⟩))) = ⊤) :
    (((ℓ + 2 - d : ℕ) : ℝ) / ((Nat.factorial d : ℝ) *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) ^ ((1 : ℝ) / d) ≤
      ‖invAdjoint A (h ⟨ℓ, hℓ⟩)‖ := by
  classical
  let f : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ h ⟨j.val, by omega⟩
  have hfinj : Function.Injective f := fun i j hij ↦ Fin.ext (Fin.mk.inj (hinj hij))
  let X : Finset (EuclideanSpace ℝ (Fin d)) := insert 0 (Finset.univ.image f)
  have h0_not : (0 : EuclideanSpace ℝ (Fin d)) ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; intro j; exact hne _
  have hX_card : X.card = ℓ + 2 := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hfinj,
      Finset.card_fin]
  have hX_coe : (X : Set (EuclideanSpace ℝ (Fin d))) = insert 0 (Set.range f) := by ext x; simp [X]
  have hX_lat : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (zLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hX_coe]; rintro _ (rfl | ⟨j, rfl⟩); · exact (zLattice d).zero_mem
    · exact hlat _
  have hf_span : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.map_injective_of_injective (invAdjoint A).injective
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range]
    convert hspan using 2
    ext y; simp [f]
  have hX_dim : affineDim (X : Set (EuclideanSpace ℝ (Fin d))) = d := by
    rw [affineDim_def, hX_coe, vectorSpan_eq_span_vsub_set_right ℝ (mem_insert 0 _),
      show (fun x ↦ x -ᵥ (0 : EuclideanSpace ℝ (Fin d))) '' insert 0 (Set.range f) =
        insert 0 (Set.range f) by ext x; simp [vsub_eq_sub],
      Submodule.span_insert_zero, hf_span, finrank_top, finrank_euclideanSpace_fin]
  have hlow := volume_convexHull_zLattice_ge hX_lat hX_dim
  rw [hX_card, hX_coe] at hlow
  let Tf : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ invAdjoint A (f j)
  have himg_hull : (invAdjoint A) '' convexHull ℝ (insert 0 (Set.range f)) =
      convexHull ℝ (insert 0 (Set.range Tf)) := by
    change (invAdjoint A).toLinearMap '' convexHull ℝ (insert 0 (Set.range f)) = _
    rw [LinearMap.image_convexHull]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_range, LinearEquiv.coe_coe, Tf]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      · exact Or.inl (map_zero _)
      · exact Or.inr ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, Or.inl rfl, map_zero _⟩
      · exact ⟨f j, Or.inr ⟨j, rfl⟩, rfl⟩
  have hup := volume_convexHull_insert_zero_le Tf (norm_nonneg (invAdjoint A (h ⟨ℓ, hℓ⟩)))
    fun j ↦ hmono (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ j.2))
  have hvol_eq : volume.real (convexHull ℝ (insert 0 (Set.range f))) =
      volume.real (convexHull ℝ (insert 0 (Set.range Tf))) := by
    rw [← himg_hull, volume_real_image_linearEquiv_of_abs_det_eq_one (invAdjoint A)
      (abs_det_invAdjoint A hdet)]
  have hvolB_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hchain : ((ℓ + 2 - d : ℕ) : ℝ) / ((Nat.factorial d : ℝ) *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤
      ‖invAdjoint A (h ⟨ℓ, hℓ⟩)‖ ^ d := by
    rw [div_mul_eq_div_div, div_le_iff₀ hvolB_pos, mul_comm]
    exact hlow.trans (hvol_eq ▸ hup)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (((ℓ + 2 - d : ℕ) : ℝ) / ((Nat.factorial d : ℝ) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) ^ ((1 : ℝ) / d)
      ≤ (‖invAdjoint A (h ⟨ℓ, hℓ⟩)‖ ^ d) ^ ((1 : ℝ) / d) :=
        Real.rpow_le_rpow (by positivity) hchain (by positivity)
    _ = ‖invAdjoint A (h ⟨ℓ, hℓ⟩)‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div,
          mul_inv_cancel₀ hd_ne, Real.rpow_one]

end InvAdjointOrderedBound

/-! ### 2. Outward facet normals, sorting, and critical index `r` -/

section SortedFacetData

/-- Sorted facet enumeration, outward lattice normal vectors `h_i`, critical subspace index `r`,
and `(d - 1)`-dimensional sublattice pullbacks `F_tilde i` for a `d`-dimensional lattice polytope
`P` and volume-preserving linear transformation `A`. -/
structure SortedFacetSetup (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d)))
    (hP : IsLatticePolytope P) (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) where
  /-- Number of facets of `P`. -/
  k : ℕ
  /-- Facets of `P` ordered by `‖A^{-\top} h_i‖`. -/
  F : Fin k → Set (EuclideanSpace ℝ (Fin d))
  /-- Each `F i` is a facet of `P`. -/
  hF_mem : ∀ i, F i ∈ facetsFinset hP.isPolytope
  /-- `F` enumerates `facetsFinset hP.isPolytope` bijectively. -/
  hF_bij : Function.Bijective fun i : Fin k ↦ (⟨F i, hF_mem i⟩ : facetsFinset hP.isPolytope)
  /-- Outward lattice normal vector of length equal to the fundamental parallelotope volume. -/
  h : Fin k → EuclideanSpace ℝ (Fin d)
  /-- Distinct facets have distinct outward lattice normals. -/
  hh_inj : Function.Injective h
  /-- Each `h i` belongs to `ℤ^d`. -/
  hh_lat : ∀ i, h i ∈ (zLattice d : Set (EuclideanSpace ℝ (Fin d)))
  /-- Each `h i` is nonzero. -/
  hh_ne : ∀ i, h i ≠ 0
  /-- Each `h i` is orthogonal to `vectorSpan ℝ (F i)`. -/
  hh_orth : ∀ (i : Fin k) (u : EuclideanSpace ℝ (Fin d)), u ∈ vectorSpan ℝ (F i) →
    inner ℝ (h i) (u) = 0
  /-- Norms `‖A^{-\top} h_i‖` are nondecreasing. -/
  hh_mono : Monotone fun i ↦ ‖invAdjoint A (h i)‖
  /-- Largest index `r ≤ k` such that `A^{-\top} h_0, …, A^{-\top} h_{r - 1}` lie in a proper
  subspace of `ℝ^d`. -/
  r : ℕ
  /-- `r ≤ k`. -/
  hr_le : r ≤ k
  /-- `A^{-\top} h_0, …, A^{-\top} h_{r - 1}` span a proper subspace of `ℝ^d`. -/
  hr_sub : Submodule.span ℝ
    (Set.range (fun j : Fin r ↦ invAdjoint A (h ⟨j.val, by omega⟩))) ≠ ⊤
  /-- Whenever `r < k`, at least `d - 1` vectors lie in the proper subspace. -/
  hr_ge_of_lt : r < k → d - 1 ≤ r
  /-- For every `i ≥ r`, `A^{-\top} h_0, …, A^{-\top} h_i` span `ℝ^d`. -/
  hr_span_top : ∀ i : Fin k, r ≤ i.val →
    Submodule.span ℝ (Set.range (fun j : Fin (i.val + 1) ↦ invAdjoint A (h ⟨j.val, by omega⟩))) = ⊤
  /-- Sublattice pullback of `F i` in `ℝ^{d - 1}`. -/
  F_tilde : Fin k → Set (EuclideanSpace ℝ (Fin (d - 1)))
  /-- Each `F_tilde i` is a lattice polytope. -/
  hFt_lat : ∀ i, IsLatticePolytope (F_tilde i)
  /-- Each `F_tilde i` has affine dimension `d - 1`. -/
  hFt_dim : ∀ i, affineDim (F_tilde i) = d - 1
  /-- `F_tilde i` has the same vertex count as `F i`. -/
  hFt_vert : ∀ i, vertexCount (F_tilde i) = vertexCount (F i)
  /-- `F_tilde i` has the same tower count as `F i`. -/
  hFt_tower : ∀ i, towerCount (d - 1) (F_tilde i) = towerCount (d - 1) (F i)
  /-- Normalized `(d - 1)`-volume identity
  `(Vol_{d-1}(A(F_i))) / ‖A^{-\top} h_i‖ = Vol(F_tilde i)`. -/
  hFt_vol : ∀ i,
    (μHE[d - 1] (A '' F i)).toReal / ‖invAdjoint A (h i)‖ = volume.real (F_tilde i)

/-- Constructs a `SortedFacetSetup` for any full-dimensional lattice polytope `P` (`1 ≤ d`) and
volume-preserving linear equivalence `A`. -/
theorem exists_sorted_facet_setup {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsLatticePolytope P) (hdim : affineDim P = d)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hdet : |LinearMap.det A.toLinearMap| = 1) :
    Nonempty (SortedFacetSetup d P hP A) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hPne : P.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hdim
  obtain ⟨xP, hxP⟩ := nonempty_interior_of_affineDim_eq hP.isPolytope.convex hPne hdim
  let k : ℕ := (facetsFinset hP.isPolytope).card
  let eF : Fin k ≃ facetsFinset hP.isPolytope := (Finset.equivFin _).symm
  let F₀ : Fin k → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun idx ↦ (eF idx).1
  have hF₀_mem : ∀ idx, F₀ idx ∈ facetsFinset hP.isPolytope := fun idx ↦ (eF idx).2
  have hex_sub (idx : Fin k) := exists_facet_sublattice_basis hP hdim (hF₀_mem idx)
  choose x₀ b₀ hx₀ hb₀_lin hb₀_lat hb₀_span _ hFt₀_spec using hex_sub
  let h_raw : Fin k → EuclideanSpace ℝ (Fin (m + 1)) := fun idx ↦ cofactorNormal (b₀ idx)
  have hh_raw_ne : ∀ idx, h_raw idx ≠ 0 := fun idx ↦
    cofactorNormal_ne_zero_of_linearIndependent (hb₀_lin idx)
  have hh_raw_orth : ∀ (idx : Fin k) (u : EuclideanSpace ℝ (Fin (m + 1))),
      u ∈ vectorSpan ℝ (F₀ idx) → inner ℝ (h_raw idx) (u) = 0 := by
    intro idx u hu
    rw [← hb₀_span idx, Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right, inner_cofactorNormal_eq_zero, mul_zero]
  have houtward : ∀ idx : Fin k, ∃ l : StrongDual ℝ (EuclideanSpace ℝ (Fin (m + 1))),
      F₀ idx = {x ∈ P | ∀ y ∈ P, l y ≤ l x} ∧ ∀ y ∈ P, l y ≤ l (x₀ idx) := by
    intro idx
    have hfac : IsFacet P (F₀ idx) := (mem_facetsFinset_iff hP.isPolytope).mp (hF₀_mem idx)
    obtain ⟨l₀, hl₀⟩ := hfac.1 ⟨x₀ idx, (hx₀ idx).1⟩
    have hx₀_max : ∀ y ∈ P, l₀ y ≤ l₀ (x₀ idx) := by
      have hx₀_mem : x₀ idx ∈ {x ∈ P | ∀ y ∈ P, l₀ y ≤ l₀ x} := hl₀ ▸ (hx₀ idx).1
      exact hx₀_mem.2
    exact ⟨l₀, hl₀, hx₀_max⟩
  let h₀ : Fin k → EuclideanSpace ℝ (Fin (m + 1)) := fun idx ↦
    if 0 < inner ℝ (h_raw idx) (x₀ idx - xP) then h_raw idx else -h_raw idx
  have hh₀_pos : ∀ idx : Fin k, 0 < inner ℝ (h₀ idx) (x₀ idx - xP) := by
    intro idx
    obtain ⟨l₀, hl₀, hx₀_max⟩ := houtward idx
    let u₀ : EuclideanSpace ℝ (Fin (m + 1)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm l₀
    have hu₀_orth : ∀ u ∈ vectorSpan ℝ (F₀ idx), inner ℝ (u₀) (u) = 0 := by
      intro u hu
      have hu' : u ∈ Submodule.span ℝ (F₀ idx -ᵥ F₀ idx) := by rwa [← vectorSpan_def]
      refine Submodule.span_induction (fun _ hx ↦ ?_) (inner_zero_right _)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hu'
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      dsimp only
      rw [vsub_eq_sub, inner_sub_right]
      have ha_mem : a ∈ {x ∈ P | ∀ y ∈ P, l₀ y ≤ l₀ x} := hl₀ ▸ ha
      have hb_mem : b ∈ {x ∈ P | ∀ y ∈ P, l₀ y ≤ l₀ x} := hl₀ ▸ hb
      have hx₀_in_P : x₀ idx ∈ P :=
        ((mem_facetsFinset_iff hP.isPolytope).mp (hF₀_mem idx)).1.subset (hx₀ idx).1
      have h1 : l₀ a = l₀ (x₀ idx) :=
        le_antisymm (hx₀_max a ha_mem.1) (ha_mem.2 (x₀ idx) hx₀_in_P)
      have h2 : l₀ b = l₀ (x₀ idx) :=
        le_antisymm (hx₀_max b hb_mem.1) (hb_mem.2 (x₀ idx) hx₀_in_P)
      have hdu (z : EuclideanSpace ℝ (Fin (m + 1))) : inner ℝ (u₀) (z) = l₀ z := by
        dsimp [u₀]; rw [InnerProductSpace.toDual_symm_apply]
      rw [hdu a, hdu b, h1, h2, sub_self]
    have hfac : IsFacet P (F₀ idx) := (mem_facetsFinset_iff hP.isPolytope).mp (hF₀_mem idx)
    have hfr_span : Module.finrank ℝ (vectorSpan ℝ (F₀ idx)) = m := by
      rw [← affineDim_def]
      have := IsFacet.affineDim_add_one hfac
      omega
    have hfr_orth : Module.finrank ℝ (vectorSpan ℝ (F₀ idx))ᗮ = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ (F₀ idx))
      rw [hfr_span, finrank_euclideanSpace_fin] at hsum
      omega
    have hh_mem_orth : h_raw idx ∈ (vectorSpan ℝ (F₀ idx))ᗮ := fun u hu ↦ by
      rw [real_inner_comm]; exact hh_raw_orth idx u hu
    have hu_mem_orth : u₀ ∈ (vectorSpan ℝ (F₀ idx))ᗮ := fun u hu ↦ by
      rw [real_inner_comm]; exact hu₀_orth u hu
    obtain ⟨α, hα⟩ := ((finrank_eq_one_iff_of_ne_zero' ⟨h_raw idx, hh_mem_orth⟩
      (Subtype.coe_ne_coe.mp (hh_raw_ne idx))).mp hfr_orth) ⟨u₀, hu_mem_orth⟩
    have hα_vec : α • h_raw idx = u₀ := congrArg Subtype.val hα
    have hα_ne : α ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hα_vec
      apply hh_raw_ne idx
      have hu₀_ne : u₀ ≠ 0 := by
        intro hu0
        have : l₀ = 0 := by
          have := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))) hu0
          simpa [u₀] using this
        exact hfac.2.2.1 (by simp [hl₀, this])
      exact absurd hα_vec.symm hu₀_ne
    have hinner_u₀ : inner ℝ (u₀) (x₀ idx - xP) ≠ 0 := by
      have hdu (z : EuclideanSpace ℝ (Fin (m + 1))) : inner ℝ (u₀) (z) = l₀ z := by
        dsimp [u₀]; rw [InnerProductSpace.toDual_symm_apply]
      rw [inner_sub_right, hdu, hdu]
      intro hsub0
      have hsame : l₀ xP = l₀ (x₀ idx) := by linarith
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxP)
      let ε : ℝ := δ / (2 * ‖h_raw idx‖)
      have hε : 0 < ε := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr (hh_raw_ne idx)))
      have hxP2 : xP + ε • h_raw idx ∈ P := interior_subset (hball (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
        dsimp [ε]
        calc (δ / (2 * ‖h_raw idx‖)) * ‖h_raw idx‖ = δ / 2 := by
              field_simp [norm_ne_zero_iff.mpr (hh_raw_ne idx)]
          _ < δ := half_lt_self hδ))
      have hle2 := hx₀_max (xP + ε • h_raw idx) hxP2
      rw [← hsame, map_add, map_smul, smul_eq_mul] at hle2
      have hlu : l₀ (h_raw idx) = inner ℝ (u₀) (h_raw idx) := (hdu _).symm
      rw [hlu, ← hα_vec, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hle2
      have hsq_pos : 0 < ‖h_raw idx‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hh_raw_ne idx))
      have hα_le : α ≤ 0 := by nlinarith [mul_pos hε hsq_pos]
      have hge0 := hx₀_max (xP + ε • (-h_raw idx)) (interior_subset (hball (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg,
          Real.norm_of_nonneg hε.le]
        dsimp [ε]
        calc (δ / (2 * ‖h_raw idx‖)) * ‖h_raw idx‖ = δ / 2 := by
              field_simp [norm_ne_zero_iff.mpr (hh_raw_ne idx)]
          _ < δ := half_lt_self hδ)))
      rw [← hsame, map_add, map_smul, map_neg, smul_eq_mul] at hge0
      rw [hlu, ← hα_vec, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hge0
      have hα_ge : 0 ≤ α := by nlinarith [mul_pos hε hsq_pos]
      exact hα_ne (le_antisymm hα_le hα_ge)
    have hinner_raw_ne : inner ℝ (h_raw idx) (x₀ idx - xP) ≠ 0 := by
      intro h0
      apply hinner_u₀
      rw [← hα_vec, inner_smul_left, RCLike.conj_to_real, h0, mul_zero]
    dsimp only [h₀]
    split_ifs with hp
    · exact hp
    · rw [inner_neg_left]
      have hlt0 : inner ℝ (h_raw idx) (x₀ idx - xP) < 0 :=
        lt_of_le_of_ne (not_lt.mp hp) hinner_raw_ne
      linarith
  have hh₀_prop : ∀ i : Fin k, ∀ y ∈ P, inner ℝ (h₀ i) (y) ≤ inner ℝ (h₀ i) (x₀ i) ∧
      (inner ℝ (h₀ i) (y) = inner ℝ (h₀ i) (x₀ i) ↔ y ∈ F₀ i) := by
    intro i y hy
    obtain ⟨li, hli, hxi_max⟩ := houtward i
    let ui : EuclideanSpace ℝ (Fin (m + 1)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm li
    have hdu_i (z : EuclideanSpace ℝ (Fin (m + 1))) : inner ℝ (ui) (z) = li z := by
      dsimp [ui]; rw [InnerProductSpace.toDual_symm_apply]
    have hspan_i : vectorSpan ℝ (F₀ i) = (ℝ ∙ h₀ i)ᗮ := by
      have hle : vectorSpan ℝ (F₀ i) ≤ (ℝ ∙ h₀ i)ᗮ := fun u hu ↦ by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
        dsimp only [h₀]
        split_ifs
        · exact hh_raw_orth i u hu
        · rw [inner_neg_left, hh_raw_orth i u hu, neg_zero]
      have hfr1 : Module.finrank ℝ (vectorSpan ℝ (F₀ i)) = m := by
        rw [← affineDim_def]
        have := IsFacet.affineDim_add_one ((mem_facetsFinset_iff hP.isPolytope).mp (hF₀_mem i))
        omega
      have hfr2 : Module.finrank ℝ (ℝ ∙ h₀ i)ᗮ = m := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ h₀ i)
        have hne_i : h₀ i ≠ 0 := fun h0 ↦ by simpa [h0] using hh₀_pos i
        rw [finrank_span_singleton hne_i, finrank_euclideanSpace_fin] at hsum
        omega
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hx₀_P : ∀ idx : Fin k, x₀ idx ∈ P := fun idx ↦
      ((mem_facetsFinset_iff hP.isPolytope).mp (hF₀_mem idx)).1.subset (hx₀ idx).1
    have hu_orth : ui ∈ (ℝ ∙ h₀ i)ᗮᗮ := by
      rw [← hspan_i]
      intro u hu
      have hu' : u ∈ Submodule.span ℝ (F₀ i -ᵥ F₀ i) := by rwa [← vectorSpan_def]
      rw [real_inner_comm, hdu_i]
      refine Submodule.span_induction (fun _ hx ↦ ?_) (map_zero _)
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hu'
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      dsimp only
      have ha_mem : a ∈ {x ∈ P | ∀ z ∈ P, li z ≤ li x} := hli ▸ ha
      have hb_mem : b ∈ {x ∈ P | ∀ z ∈ P, li z ≤ li x} := hli ▸ hb
      rw [vsub_eq_sub, map_sub]
      have h1 := le_antisymm (hxi_max a ha_mem.1) (ha_mem.2 (x₀ i) (hx₀_P i))
      have h2 := le_antisymm (hxi_max b hb_mem.1) (hb_mem.2 (x₀ i) (hx₀_P i))
      linarith
    have horth_orth : (ℝ ∙ h₀ i)ᗮᗮ = ℝ ∙ h₀ i := Submodule.orthogonal_orthogonal _
    have hui_mem : ui ∈ ℝ ∙ h₀ i := horth_orth ▸ hu_orth
    rw [Submodule.mem_span_singleton] at hui_mem
    obtain ⟨c, hc⟩ := hui_mem
    have hc_pos : 0 < c := by
      have hpos1 := hh₀_pos i
      have h1 : inner ℝ (ui) (x₀ i - xP) = c * inner ℝ (h₀ i) (x₀ i - xP) := by
        rw [← hc, inner_smul_left, RCLike.conj_to_real]
      have h2 : 0 < inner ℝ (ui) (x₀ i - xP) := by
        rw [inner_sub_right, hdu_i, hdu_i]
        have hle_xp := hxi_max xP (interior_subset hxP)
        by_contra hnot
        have hsame : li xP = li (x₀ i) := by linarith
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxP)
        let ε : ℝ := δ / (2 * ‖h₀ i‖)
        have hne_i : h₀ i ≠ 0 := fun h0 ↦ by simpa [h0] using hh₀_pos i
        have hε : 0 < ε := div_pos hδ (by positivity)
        have hxP2 : xP + ε • h₀ i ∈ P := interior_subset (hball (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
          dsimp [ε]
          calc (δ / (2 * ‖h₀ i‖)) * ‖h₀ i‖ = δ / 2 := by
                field_simp [norm_ne_zero_iff.mpr hne_i]
            _ < δ := half_lt_self hδ))
        have hle2 := hxi_max (xP + ε • h₀ i) hxP2
        rw [← hsame, ← hdu_i, ← hc, inner_smul_left, RCLike.conj_to_real, inner_add_right,
          inner_smul_right, real_inner_self_eq_norm_sq] at hle2
        have hsq : 0 < ‖h₀ i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_i)
        have hcc : c ≠ 0 := fun hc0 ↦ by
          have hui0 : ui = 0 := by rw [← hc, hc0, zero_smul]
          have hli0 : li = 0 := ContinuousLinearMap.ext fun z ↦ by
            rw [← hdu_i, hui0, inner_zero_left, zero_apply]
          exact ((mem_facetsFinset_iff hP.isPolytope).mp (hF₀_mem i)).2.2.1 (by simp [hli, hli0])
        have hli_xp : li xP = c * inner ℝ (h₀ i) xP := by
          rw [← hdu_i, ← hc, inner_smul_left, RCLike.conj_to_real]
        have hle3 : c * (ε * ‖h₀ i‖ ^ 2) ≤ 0 :=
          (add_le_iff_nonpos_right (c * inner ℝ (h₀ i) xP)).mp
            (by rw [← mul_add, ← hli_xp]; exact hle2)
        have hxP3 : xP + ε • (-h₀ i) ∈ P := interior_subset (hball (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg,
            Real.norm_of_nonneg hε.le]
          dsimp [ε]
          calc (δ / (2 * ‖h₀ i‖)) * ‖h₀ i‖ = δ / 2 := by
                field_simp [norm_ne_zero_iff.mpr hne_i]
            _ < δ := half_lt_self hδ))
        have hge3 := hxi_max (xP + ε • (-h₀ i)) hxP3
        rw [← hsame, ← hdu_i, ← hc, inner_smul_left, RCLike.conj_to_real, inner_add_right,
          inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq] at hge3
        have hstep4 : c * inner ℝ (h₀ i) xP - c * (ε * ‖h₀ i‖ ^ 2) ≤
            c * inner ℝ (h₀ i) xP := by
          have heq4 : c * inner ℝ (h₀ i) xP - c * (ε * ‖h₀ i‖ ^ 2) =
              c * (inner ℝ (h₀ i) xP + ε * -‖h₀ i‖ ^ 2) := by ring
          rw [heq4, ← hli_xp]
          exact hge3
        have hge4 : 0 ≤ c * (ε * ‖h₀ i‖ ^ 2) :=
          (sub_le_self_iff (c * inner ℝ (h₀ i) xP)).mp hstep4
        have hzero : c * (ε * ‖h₀ i‖ ^ 2) = 0 := le_antisymm hle3 hge4
        rcases mul_eq_zero.mp hzero with hc0 | hrest
        · exact hcc hc0
        · linarith [mul_pos hε hsq]
      nlinarith
    have hrel (z : EuclideanSpace ℝ (Fin (m + 1))) : li z = c * inner ℝ (h₀ i) (z) := by
      rw [← hdu_i, ← hc, inner_smul_left, RCLike.conj_to_real]
    refine ⟨?_, ?_⟩
    · have hle := hxi_max y hy
      rw [hrel y, hrel (x₀ i)] at hle
      exact le_of_mul_le_mul_left hle hc_pos
    · constructor
      · intro heq
        rw [hli]
        refine ⟨hy, fun z hz ↦ ?_⟩
        rw [hrel z, hrel y, heq]
        exact mul_le_mul_of_nonneg_left
          (le_of_mul_le_mul_left (by rw [← hrel z, ← hrel (x₀ i)]; exact hxi_max z hz) hc_pos)
          hc_pos.le
      · intro hyF
        have hy_mem : y ∈ {x ∈ P | ∀ z ∈ P, li z ≤ li x} := hli ▸ hyF
        have heq_l : li y = li (x₀ i) :=
          le_antisymm (hxi_max y hy) (hy_mem.2 (x₀ i) (hx₀_P i))
        rw [hrel y, hrel (x₀ i)] at heq_l
        exact mul_left_cancel₀ hc_pos.ne' heq_l
  have hx₀_P : ∀ idx : Fin k, x₀ idx ∈ P := fun idx ↦
    ((mem_facetsFinset_iff hP.isPolytope).mp (hF₀_mem idx)).1.subset (hx₀ idx).1
  have hh₀_inj : Function.Injective h₀ := by
    intro i j hij
    have h1 := (hh₀_prop i (x₀ j) (hx₀_P j)).1
    have h2 : inner ℝ (h₀ i) (x₀ i) ≤ inner ℝ (h₀ i) (x₀ j) := by
      rw [hij]; exact (hh₀_prop j (x₀ i) (hx₀_P i)).1
    have hsame_val : inner ℝ (h₀ i) (x₀ i) = inner ℝ (h₀ i) (x₀ j) := le_antisymm h2 h1
    have hFeq : F₀ i = F₀ j := by
      ext y
      refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · have hyP : y ∈ P := ((mem_facetsFinset_iff hP.isPolytope).mp (hF₀_mem i)).1.subset hy
        rw [← (hh₀_prop j y hyP).2, ← hij, ← hsame_val, (hh₀_prop i y hyP).2]
        exact hy
      · have hyP : y ∈ P := ((mem_facetsFinset_iff hP.isPolytope).mp (hF₀_mem j)).1.subset hy
        rw [← (hh₀_prop i y hyP).2, hsame_val, hij, (hh₀_prop j y hyP).2]
        exact hy
    exact eF.injective (Subtype.ext hFeq)
  let σ : Equiv.Perm (Fin k) := Tuple.sort fun idx ↦ ‖invAdjoint A (h₀ idx)‖
  let F : Fin k → Set (EuclideanSpace ℝ (Fin (m + 1))) := F₀ ∘ σ
  let b : Fin k → Fin m → EuclideanSpace ℝ (Fin (m + 1)) := b₀ ∘ σ
  let h : Fin k → EuclideanSpace ℝ (Fin (m + 1)) := h₀ ∘ σ
  have hF_mem : ∀ i, F i ∈ facetsFinset hP.isPolytope := fun i ↦ hF₀_mem (σ i)
  have hF_bij : Function.Bijective fun i : Fin k ↦ (⟨F i, hF_mem i⟩ : facetsFinset hP.isPolytope) :=
    eF.bijective.comp σ.bijective
  have hh_lat : ∀ i, h i ∈ (zLattice (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    intro i; dsimp only [h, h₀, h_raw, Function.comp_apply]
    split_ifs
    · exact cofactorNormal_mem_zLattice (hb₀_lat (σ i))
    · exact (zLattice (m + 1)).neg_mem (cofactorNormal_mem_zLattice (hb₀_lat (σ i)))
  have hh_ne : ∀ i, h i ≠ 0 := by
    intro i h0
    have hp : 0 < inner ℝ (h i) (x₀ (σ i) - xP) := hh₀_pos (σ i)
    rw [h0, inner_zero_left] at hp
    exact lt_irrefl 0 hp
  have hh_orth : ∀ (i : Fin k) (u : EuclideanSpace ℝ (Fin (m + 1))),
      u ∈ vectorSpan ℝ (F i) → inner ℝ (h i) (u) = 0 := by
    intro i u hu; dsimp only [h, h₀, Function.comp_apply]
    split_ifs
    · exact hh_raw_orth (σ i) u hu
    · rw [inner_neg_left, hh_raw_orth (σ i) u hu, neg_zero]
  have hh_norm : ∀ i : Fin k, ‖h i‖ = (μHE[m] (parallelepiped (b i))).toReal := by
    intro i; dsimp only [h, h₀, h_raw, b, Function.comp_apply]
    split_ifs <;> simp [norm_cofactorNormal_eq_hausdorffMeasure_parallelepiped]
  let badR : Finset (Fin (k + 1)) := Finset.univ.filter fun r : Fin (k + 1) ↦
    Submodule.span ℝ (Set.range (fun j : Fin r.val ↦ invAdjoint A (h ⟨j.val, by omega⟩))) ≠ ⊤
  have h0_bad : (0 : Fin (k + 1)) ∈ badR := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Fin.val_zero, Set.range_eq_empty, Submodule.span_empty]
    intro hbot
    have hfr : Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1)))) =
        Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1)))) := by rw [hbot]
    rw [finrank_bot, finrank_top, finrank_euclideanSpace_fin] at hfr
    omega
  let rFin : Fin (k + 1) := badR.max' ⟨0, h0_bad⟩
  let r : ℕ := rFin.val
  have hr_le : r ≤ k := Nat.le_of_lt_succ rFin.2
  have hr_sub : Submodule.span ℝ
      (Set.range (fun j : Fin r ↦ invAdjoint A (h ⟨j.val, by omega⟩))) ≠ ⊤ :=
    (Finset.mem_filter.mp (Finset.max'_mem badR ⟨0, h0_bad⟩)).2
  have hr_ge_of_lt : r < k → m ≤ r := by
    intro hrk
    have hr1_not_bad : (⟨r + 1, Nat.succ_lt_succ hrk⟩ : Fin (k + 1)) ∉ badR := fun hmem ↦ by
      have hle := Finset.le_max' badR ⟨r + 1, Nat.succ_lt_succ hrk⟩ hmem
      change r + 1 ≤ r at hle
      omega
    have htop : Submodule.span ℝ
        (Set.range (fun j : Fin (r + 1) ↦ invAdjoint A (h ⟨j.val, by omega⟩))) = ⊤ := by
      by_contra hne
      exact hr1_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hfr := finrank_span_le_card (R := ℝ)
      (Set.range (fun j : Fin (r + 1) ↦ invAdjoint A (h ⟨j.val, by omega⟩)))
    have hcard_le :
        (Set.range (fun j : Fin (r + 1) ↦ invAdjoint A (h ⟨j.val, by omega⟩))).toFinset.card ≤
          r + 1 := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfr
    omega
  have hr_span_top : ∀ i : Fin k, r ≤ i.val →
      Submodule.span ℝ
        (Set.range (fun j : Fin (i.val + 1) ↦ invAdjoint A (h ⟨j.val, by omega⟩))) = ⊤ := by
    intro i hi
    by_contra hnot
    have hi_bad : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) ∈ badR :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have hle := Finset.le_max' badR ⟨i.val + 1, by omega⟩ hi_bad
    change i.val + 1 ≤ r at hle
    omega
  let F_tilde : Fin k → Set (EuclideanSpace ℝ (Fin m)) := fun i ↦
    (linOfCols (b i)) ⁻¹' ((fun y ↦ y - x₀ (σ i)) '' (F i))
  refine ⟨⟨k, F, hF_mem, hF_bij, h, hh₀_inj.comp σ.injective, hh_lat, hh_ne, hh_orth,
    Tuple.monotone_sort fun idx ↦ ‖invAdjoint A (h₀ idx)‖, r, hr_le, hr_sub, hr_ge_of_lt,
    hr_span_top, F_tilde,
    fun i ↦ (hFt₀_spec (σ i)).1, fun i ↦ (hFt₀_spec (σ i)).2.1,
    fun i ↦ (hFt₀_spec (σ i)).2.2.1, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hspec := hFt₀_spec (σ i)
    obtain ⟨hFt_lat, _, _, hvol_eq, _⟩ := hspec
    have hF_fac : IsFacet P (F i) := (mem_facetsFinset_iff hP.isPolytope).mp (hF_mem i)
    have hF_dim : affineDim (F i) = m := by
      have := IsFacet.affineDim_add_one hF_fac
      omega
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := vectorSpan ℝ (F i)
    let Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := linOfCols (b i)
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      ext j
      exact Fintype.linearIndependent_iff.mp (hb₀_lin (σ i)) z
        (by simpa [Φ, b, linOfCols_apply] using hz) j
    have hΦ_range : LinearMap.range Φ = V := by
      change LinearMap.range Φ = vectorSpan ℝ (F₀ (σ i))
      rw [← hb₀_span (σ i)]
      ext y
      rw [LinearMap.mem_range, Finsupp.mem_span_range_iff_exists_finsupp]
      refine ⟨fun ⟨z, hz⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm z, ?_⟩,
        fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 c, ?_⟩⟩
      · rw [Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm z) (fun j a ↦ a • b₀ (σ i) j)
          (fun _ ↦ zero_smul ℝ _)]
        simpa [Φ, b, linOfCols_apply] using hz
      · rw [Finsupp.sum_fintype c (fun j a ↦ a • b₀ (σ i) j) (fun _ ↦ zero_smul ℝ _)] at hc
        simpa [Φ, b, linOfCols_apply] using hc
    let ψ_lin : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] V :=
      (LinearEquiv.ofInjective Φ hΦ_inj).trans (LinearEquiv.ofEq (LinearMap.range Φ) V hΦ_range)
    let τ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      AffineEquiv.vaddConst ℝ (-x₀ (σ i))
    let F_V : Set V := V.subtype ⁻¹' (τ '' F i)
    have hFV_img : V.subtype '' F_V = τ '' F i := by
      rw [Set.image_preimage_eq_inter_range, Submodule.coe_subtype, Subtype.range_coe,
        Set.inter_eq_left]
      rintro _ ⟨y, hyF, rfl⟩
      simpa [τ, vadd_eq_add, sub_eq_add_neg, add_comm] using
        vsub_mem_vectorSpan ℝ hyF (hx₀ (σ i)).1
    have hψ_img : ψ_lin '' F_tilde i = F_V := by
      ext ⟨y, hy⟩
      simp only [F_tilde, F_V, τ, Set.mem_image, Set.mem_preimage, Submodule.coe_subtype,
        AffineEquiv.vaddConst_apply, vadd_eq_add, sub_eq_add_neg]
      refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hyF ↦ ?_⟩
      · have hy_eq : Φ z = y := congrArg Subtype.val hzy
        change Φ z ∈ (fun y ↦ y + -x₀ (σ i)) '' F i at hz
        rwa [hy_eq] at hz
      · obtain ⟨z, hz⟩ := hΦ_range.ge hy
        exact ⟨z, by rwa [hz], Subtype.ext hz⟩
    let inclA : V →ᵃ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := V.subtype.toAffineMap
    have hisFace_iff : ∀ S₁ S₂ : Set V, IsFace S₁ S₂ ↔ IsFace (inclA '' S₁) (inclA '' S₂) := by
      intro S₁ S₂
      constructor
      · intro hFace hz
        have hz' : S₂.Nonempty := by
          obtain ⟨_, y, hy, rfl⟩ := hz
          exact ⟨y, hy⟩
        obtain ⟨l, hl⟩ := hFace hz'
        obtain ⟨l_ext, hl_ext⟩ := l.toLinearMap.exists_extend
        let L : StrongDual ℝ (EuclideanSpace ℝ (Fin (m + 1))) := l_ext.toContinuousLinearMap
        have hL : ∀ w : V, L (inclA w) = l w := fun w ↦ by
          change l_ext (V.subtype w) = l w
          exact LinearMap.congr_fun hl_ext w
        refine ⟨L, Subset.antisymm ?_ ?_⟩
        · rintro _ ⟨w, hw, rfl⟩
          have hw' : w ∈ {x ∈ S₁ | ∀ u ∈ S₁, l u ≤ l x} := hl ▸ hw
          rw [Set.mem_ofPred_eq] at hw'
          refine ⟨⟨w, hw'.1, rfl⟩, ?_⟩
          rintro _ ⟨u, hu, rfl⟩
          rw [hL u, hL w]
          exact hw'.2 u hu
        · rintro _ ⟨⟨w, hw, rfl⟩, hmax⟩
          have hw' : w ∈ {x ∈ S₁ | ∀ u ∈ S₁, l u ≤ l x} := by
            rw [Set.mem_ofPred_eq]
            refine ⟨hw, fun u hu ↦ ?_⟩
            rw [← hL u, ← hL w]
            exact hmax (inclA u) ⟨u, hu, rfl⟩
          have hw'' : w ∈ S₂ := hl.symm ▸ hw'
          exact ⟨w, hw'', rfl⟩
      · intro hFace hx
        obtain ⟨l, hl⟩ := hFace (hx.image inclA)
        refine ⟨l.comp V.subtype.toContinuousLinearMap, Subset.antisymm ?_ ?_⟩
        · intro w hw
          have hw' : inclA w ∈ {y ∈ inclA '' S₁ | ∀ u ∈ inclA '' S₁, l u ≤ l y} :=
            hl ▸ ⟨w, hw, rfl⟩
          refine ⟨?_, fun u hu ↦ hw'.2 (inclA u) ⟨u, hu, rfl⟩⟩
          rcases hw'.1 with ⟨u, hu, hueq⟩
          exact Subtype.ext hueq ▸ hu
        · rintro w ⟨hw, hmax⟩
          have hw' : inclA w ∈ {y ∈ inclA '' S₁ | ∀ u ∈ inclA '' S₁, l u ≤ l y} := by
            refine ⟨⟨w, hw, rfl⟩, ?_⟩
            rintro _ ⟨u, hu, rfl⟩
            exact hmax u hu
          have hw'' : inclA w ∈ inclA '' S₂ := hl.symm ▸ hw'
          obtain ⟨u, hu, hueq⟩ := hw''
          exact Subtype.ext hueq ▸ hu
    have hdim_img : ∀ S : Set V, affineDim (inclA '' S) = affineDim S := by
      intro S
      rw [affineDim_def, affineDim_def]
      have hspan : Submodule.map V.subtype (vectorSpan ℝ S) = vectorSpan ℝ (inclA '' S) := by
        apply le_antisymm
        · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact Submodule.mem_comap.mpr (vsub_mem_vectorSpan ℝ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
        · rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a -ᵥ b, vsub_mem_vectorSpan ℝ ha hb, rfl⟩
      rw [← hspan]
      exact ((vectorSpan ℝ S).equivMapOfInjective V.subtype Subtype.coe_injective).finrank_eq.symm
    have hT_FV : towerCount m (inclA '' F_V) = towerCount m F_V := by
      let φ : (Fin (m + 1) → Set V) → (Fin (m + 1) → Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
        fun G j ↦ inclA '' G j
      have hinjφ : Function.Injective φ := fun G₁ G₂ h ↦ funext fun j ↦
        Set.image_injective.mpr Subtype.coe_injective (congrFun h j)
      have himgφ : {H | IsTower m (inclA '' F_V) H} = φ '' {G | IsTower m F_V G} := by
        ext H
        refine ⟨fun hH ↦ ?_, ?_⟩
        · refine ⟨fun j ↦ inclA ⁻¹' H j, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, funext fun j ↦ ?_⟩
          · have hsub : H j ⊆ inclA '' F_V := (hH.1 j).1.subset
            have himg_j : inclA '' (inclA ⁻¹' H j) = H j := by
              rw [Set.image_preimage_eq_inter_range, Set.inter_eq_left]
              exact hsub.trans (Set.image_subset_range _ _)
            refine ⟨(hisFace_iff _ _).mpr (himg_j.symm ▸ (hH.1 j).1), ?_, ?_⟩
            · obtain ⟨y, hy⟩ := (hH.1 j).2.1
              rw [← himg_j] at hy; obtain ⟨z, hz, _⟩ := hy; exact ⟨z, hz⟩
            · have hd := (hH.1 j).2.2; rw [← himg_j, hdim_img] at hd; exact hd
          · have hss := hH.2 j
            refine ⟨Set.preimage_mono hss.subset, fun hsub ↦ hss.not_subset fun y hy ↦ ?_⟩
            have hyS : y ∈ inclA '' F_V := (hH.1 j.succ).1.subset hy
            obtain ⟨z, _, rfl⟩ := hyS
            exact hsub hy
          · dsimp only [φ]
            rw [Set.image_preimage_eq_inter_range, Set.inter_eq_left]
            exact (hH.1 j).1.subset.trans (Set.image_subset_range _ _)
        · rintro ⟨G, hG, rfl⟩
          refine ⟨fun j ↦ ⟨(hisFace_iff _ _).mp (hG.1 j).1,
            (hG.1 j).2.1.image inclA, (hdim_img (G j)).trans (hG.1 j).2.2⟩, fun j ↦ ?_⟩
          have hss := hG.2 j
          refine ⟨Set.image_mono hss.subset, fun hsub ↦ hss.not_subset fun z hz ↦ ?_⟩
          obtain ⟨z', hz', heq⟩ := hsub ⟨z, hz, rfl⟩
          exact Subtype.coe_injective heq ▸ hz'
      rw [towerCount_def, towerCount_def, himgφ, Set.ncard_image_of_injective _ hinjφ]
    have h1 : towerCount m (F_tilde i) = towerCount m F_V := by
      rw [← hψ_img]
      exact (towerCount_image_affineEquiv m ψ_lin.toAffineEquiv (F_tilde i)).symm
    have h2 : towerCount m F_V = towerCount m (τ '' F i) := by
      rw [← hFV_img]
      exact hT_FV.symm
    change towerCount m (F_tilde i) = towerCount m (F i)
    rw [h1, h2, towerCount_image_affineEquiv]
  · have hnorm_eq : ‖invAdjoint A (h i)‖ = (μHE[m] (parallelepiped (A ∘ b i))).toReal :=
      (norm_invAdjoint_eq_hausdorffMeasure_image_parallelepiped A (b i) (h i) hdet
        (fun j ↦ hh_orth i (b i j) (by
          change b₀ (σ i) j ∈ vectorSpan ℝ (F₀ (σ i))
          rw [← hb₀_span (σ i)]
          exact Submodule.subset_span ⟨j, rfl⟩))
        (hh_norm i)).2
    rw [hnorm_eq]
    exact (hFt₀_spec (σ i)).2.2.2.2 A

/-! ### 3. Linear image polytope and restricted sum reductions -/

/-- Image of a polytope under a linear equivalence is a polytope. -/
theorem image_linearEquiv_isPolytope {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsPolytope P) :
    IsPolytope (A '' P) := by
  classical
  obtain ⟨S, hS⟩ := hP
  subst hS
  refine ⟨S.image A, ?_⟩
  rw [Finset.coe_image]
  exact (A.toLinearMap.image_convexHull (S : Set _)).symm

/-- Image of a facet under a linear equivalence is a facet. -/
theorem image_linearEquiv_isFacet {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {P F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsFacet P F) :
    IsFacet (A '' P) (A '' F) := by
  refine ⟨fun _ ↦ ?_, hF.2.1.image A,
    fun hEq ↦ hF.2.2.1 (Set.image_injective.mpr A.injective hEq), ?_⟩
  · obtain ⟨l, hl⟩ := hF.1 hF.2.1
    refine ⟨l.comp A.symm.toContinuousLinearMap, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : w ∈ {z ∈ P | ∀ u ∈ P, l u ≤ l z} := hl ▸ hw
      rw [Set.mem_ofPred_eq] at hw'
      refine ⟨⟨w, hw'.1, rfl⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      simpa using hw'.2 u hu
    · rintro _ ⟨⟨w, hw, rfl⟩, hmax⟩
      have hw' : w ∈ {z ∈ P | ∀ u ∈ P, l u ≤ l z} := by
        rw [Set.mem_ofPred_eq]
        refine ⟨hw, fun u hu ↦ ?_⟩
        simpa using hmax (A u) ⟨u, hu, rfl⟩
      have hw'' : w ∈ F := hl.symm ▸ hw'
      exact ⟨w, hw'', rfl⟩
  · change affineDim (A.toAffineEquiv '' F) + 1 = affineDim (A.toAffineEquiv '' P)
    rw [affineDim_image_affineEquiv A.toAffineEquiv F,
      affineDim_image_affineEquiv A.toAffineEquiv P]
    exact hF.2.2.2

/-- Restricted vertex sum bound applied to `A '' P` and the sorted facets `S.F`. -/
theorem restricted_vertex_sum_after_linearEquiv {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsLatticePolytope P) (hdim : affineDim P = d)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : SortedFacetSetup d P hP A) :
    vertexCount P ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin S.k ↦ S.r ≤ i.val), vertexCount (S.F i) := by
  have hAP : IsPolytope (A '' P) := image_linearEquiv_isPolytope A hP.isPolytope
  have hAdim : affineDim (A '' P) = d :=
    (affineDim_image_affineEquiv A.toAffineEquiv P).trans hdim
  have hAF_mem : ∀ i, A '' S.F i ∈ facetsFinset hAP := fun i ↦
    (mem_facetsFinset_iff hAP).mpr
      (image_linearEquiv_isFacet A ((mem_facetsFinset_iff hP.isPolytope).mp (S.hF_mem i)))
  have hAF_surj : ∀ G ∈ facetsFinset hAP, ∃ i, A '' S.F i = G := by
    intro G hG
    have hPre : A.symm '' G ∈ facetsFinset hP.isPolytope := by
      have hfac := image_linearEquiv_isFacet A.symm ((mem_facetsFinset_iff hAP).mp hG)
      have himgP : A.symm '' (A '' P) = P := by ext x; simp
      rw [himgP] at hfac
      exact (mem_facetsFinset_iff hP.isPolytope).mpr hfac
    obtain ⟨i, hi⟩ := S.hF_bij.2 ⟨A.symm '' G, hPre⟩
    have hFi : S.F i = A.symm '' G := congrArg Subtype.val hi
    refine ⟨i, ?_⟩
    rw [hFi]
    ext y; simp
  have hhA_ne : ∀ i, invAdjoint A (S.h i) ≠ 0 := fun i h0 ↦
    S.hh_ne i ((invAdjoint A).injective (by simpa using h0))
  have hhA_orth : ∀ (i : Fin S.k) (u : EuclideanSpace ℝ (Fin d)),
      u ∈ vectorSpan ℝ (A '' S.F i) → inner ℝ (invAdjoint A (S.h i)) u = 0 := by
    intro i u hu
    rw [vectorSpan_def, Submodule.mem_span_set] at hu
    obtain ⟨c, hc_supp, rfl⟩ := hu
    rw [Finsupp.sum, inner_sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv_mem := hc_supp hv
    rw [Set.mem_ofPred_eq] at hv_mem
    rcases hv_mem with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, ← map_sub, inner_smul_right, inner_invAdjoint_apply,
      S.hh_orth i (a - b) (by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ ha hb), mul_zero]
  have hsum := sum_vertices_restricted_ge hd hAP hAdim (fun i ↦ A '' S.F i) hAF_mem hAF_surj
    (fun i ↦ invAdjoint A (S.h i)) hhA_ne hhA_orth S.hr_le S.hr_sub
  have hvcP : vertexCount (A '' P) = vertexCount P :=
    vertexCount_image_affineEquiv A.toAffineEquiv P
  rw [hvcP] at hsum
  refine hsum.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact vertexCount_image_affineEquiv A.toAffineEquiv (S.F i)

/-- Restricted tower sum bound applied to `A '' P` and the sorted facets `S.F`. -/
theorem restricted_tower_sum_after_linearEquiv {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : IsLatticePolytope P) (hdim : affineDim P = d)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : SortedFacetSetup d P hP A) :
    towerCount d P ≤ d *
      ∑ i ∈ Finset.univ.filter (fun i : Fin S.k ↦ S.r ≤ i.val), towerCount (d - 1) (S.F i) := by
  have hAP : IsPolytope (A '' P) := image_linearEquiv_isPolytope A hP.isPolytope
  have hAdim : affineDim (A '' P) = d :=
    (affineDim_image_affineEquiv A.toAffineEquiv P).trans hdim
  have hAF_mem : ∀ i, A '' S.F i ∈ facetsFinset hAP := fun i ↦
    (mem_facetsFinset_iff hAP).mpr
      (image_linearEquiv_isFacet A ((mem_facetsFinset_iff hP.isPolytope).mp (S.hF_mem i)))
  have hAF_surj : ∀ G ∈ facetsFinset hAP, ∃ i, A '' S.F i = G := by
    intro G hG
    have hPre : A.symm '' G ∈ facetsFinset hP.isPolytope := by
      have hfac := image_linearEquiv_isFacet A.symm ((mem_facetsFinset_iff hAP).mp hG)
      have himgP : A.symm '' (A '' P) = P := by ext x; simp
      rw [himgP] at hfac
      exact (mem_facetsFinset_iff hP.isPolytope).mpr hfac
    obtain ⟨i, hi⟩ := S.hF_bij.2 ⟨A.symm '' G, hPre⟩
    have hFi : S.F i = A.symm '' G := congrArg Subtype.val hi
    refine ⟨i, ?_⟩
    rw [hFi]
    ext y; simp
  have hhA_ne : ∀ i, invAdjoint A (S.h i) ≠ 0 := fun i h0 ↦
    S.hh_ne i ((invAdjoint A).injective (by simpa using h0))
  have hhA_orth : ∀ (i : Fin S.k) (u : EuclideanSpace ℝ (Fin d)),
      u ∈ vectorSpan ℝ (A '' S.F i) → inner ℝ (invAdjoint A (S.h i)) u = 0 := by
    intro i u hu
    rw [vectorSpan_def, Submodule.mem_span_set] at hu
    obtain ⟨c, hc_supp, rfl⟩ := hu
    rw [Finsupp.sum, inner_sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv_mem := hc_supp hv
    rw [Set.mem_ofPred_eq] at hv_mem
    rcases hv_mem with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, ← map_sub, inner_smul_right, inner_invAdjoint_apply,
      S.hh_orth i (a - b) (by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ ha hb), mul_zero]
  have hsum := sum_towers_restricted_ge hd hAP hAdim (fun i ↦ A '' S.F i) hAF_mem hAF_surj
    (fun i ↦ invAdjoint A (S.h i)) hhA_ne hhA_orth S.hr_le S.hr_sub
  have htcP : towerCount d (A '' P) = towerCount d P :=
    towerCount_image_affineEquiv d A.toAffineEquiv P
  rw [htcP] at hsum
  refine hsum.trans_eq (congrArg (d * ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
  exact towerCount_image_affineEquiv (d - 1) A.toAffineEquiv (S.F i)

/-- Every nonempty `m`-dimensional lattice polytope in `ℝ^m` has volume at least `(m!)⁻¹`. -/
theorem volume_latticePolytope_ge_inv_factorial {m : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin m))} (hQ : IsLatticePolytope Q) (hQne : Q.Nonempty)
    (hdim : affineDim Q = m) :
    ((Nat.factorial m : ℝ))⁻¹ ≤ volume.real Q := by
  classical
  let X : Finset (EuclideanSpace ℝ (Fin m)) := hQ.isPolytope.extremePoints_finite.toFinset
  have hX_coe : (X : Set (EuclideanSpace ℝ (Fin m))) = Q.extremePoints ℝ :=
    Set.Finite.coe_toFinset _
  have hX_lat : (X : Set (EuclideanSpace ℝ (Fin m))) ⊆
      (zLattice m : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [hX_coe]; exact hQ.extremePoints_subset
  have hX_hull : convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin m))) = Q := by
    rw [hX_coe]; exact hQ.isPolytope.convexHull_extremePoints.symm
  have hX_dim : affineDim (X : Set (EuclideanSpace ℝ (Fin m))) = m := by
    have h1 : affineDim (X : Set (EuclideanSpace ℝ (Fin m))) =
        affineDim (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin m)))) := by
      rw [affineDim_def, affineDim_def, ← direction_affineSpan, ← direction_affineSpan,
        affineSpan_convexHull]
    rw [h1, hX_hull, hdim]
  have hlow := volume_convexHull_zLattice_ge hX_lat hX_dim
  rw [hX_hull] at hlow
  have hcard_ge : m + 1 ≤ X.card := by
    by_cases hemp : (X : Set (EuclideanSpace ℝ (Fin m))) = ∅
    · exfalso
      rw [hemp, convexHull_empty] at hX_hull
      exact hQne.ne_empty hX_hull.symm
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hfr : Module.finrank ℝ (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin m)))) = m :=
      (affineDim_def _).symm.trans hX_dim
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx₀] at hfr
    have hspan_erase :
        Submodule.span ℝ ((fun x ↦ x -ᵥ x₀) '' (X : Set (EuclideanSpace ℝ (Fin m)))) =
          Submodule.span ℝ ((fun x ↦ x -ᵥ x₀) '' ((X.erase x₀ : Finset _) : Set _)) := by
      have himg_ins :
          (fun x ↦ x -ᵥ x₀) '' (X : Set (EuclideanSpace ℝ (Fin m))) =
            insert 0 ((fun x ↦ x -ᵥ x₀) '' ((X.erase x₀ : Finset _) : Set _)) := by
        ext v
        simp only [Finset.coe_erase, Set.mem_image, Finset.mem_coe, Set.mem_insert_iff,
          Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨fun ⟨x, hx, hxv⟩ ↦ ?_, ?_⟩
        · by_cases hxx₀ : x = x₀
          · exact Or.inl (by rw [← hxv, hxx₀, vsub_self])
          · exact Or.inr ⟨x, ⟨hx, hxx₀⟩, hxv⟩
        · rintro (rfl | ⟨x, ⟨hx, _⟩, hxv⟩)
          · exact ⟨x₀, Finset.mem_coe.mp hx₀, vsub_self x₀⟩
          · exact ⟨x, hx, hxv⟩
      rw [himg_ins, Submodule.span_insert_zero]
    rw [hspan_erase] at hfr
    have hle := finrank_span_le_card (R := ℝ)
      ((fun x ↦ x -ᵥ x₀) '' ((X.erase x₀ : Finset _) : Set _))
    rw [hfr, Set.toFinset_image, Finset.toFinset_coe] at hle
    have hcard_le : ((X.erase x₀).image (fun x ↦ x -ᵥ x₀)).card ≤ (X.erase x₀).card :=
      Finset.card_image_le
    have herase_card : (X.erase x₀).card + 1 = X.card :=
      Finset.card_erase_add_one (Finset.mem_coe.mp hx₀)
    omega
  have hnum : (1 : ℝ) ≤ ((X.card - m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ X.card - m)
  have hfac_pos : (0 : ℝ) < Nat.factorial m := Nat.cast_pos.mpr (Nat.factorial_pos m)
  calc ((Nat.factorial m : ℝ))⁻¹
      = (1 : ℝ) / (Nat.factorial m : ℝ) := (one_div _).symm
    _ ≤ ((X.card - m : ℕ) : ℝ) / (Nat.factorial m : ℝ) :=
        div_le_div_of_nonneg_right hnum hfac_pos.le
    _ ≤ volume.real Q := hlow

end SortedFacetData

end Papers.arxiv_2606_30856
