module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Boissonnat, Hana Dal Poz
   Kourimska, Arijit Ghosh, Mathijs Wintraecken, "Simplicial subdivision of simplices of
   arbitrary dimension in spaces of constant curvature with bounded quality", arXiv:2607.06801
   (v1), https://arxiv.org/abs/2607.06801v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Geometry.Euclidean.Simplex
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Freudenthal–Kuhn Triangulations and Fatness of Euclidean Simplices

This module formalizes Section 2 (simplex fatness, Freudenthal–Kuhn triangulations, Freudenthal's
subdivision theorem, and Euclidean simplex subdivision fatness bounds) and Appendix A (fatness
loss in Freudenthal–Kuhn subdivision of the 3D regular tetrahedron) of Boissonnat, Dal Poz
Kourimska, Ghosh, and Wintraecken (arXiv:2607.06801v1).

## Main declarations

* `longestEdgeLength`, `simplexFatness`: longest edge length and fatness
  $\mathrm{vol}(\Delta) / \mathrm{length}(e_\Delta)^d$ of a Euclidean $d$-simplex.
* `fkVectors`, `fkHyperplaneArrangement`, `IsCoxeterFreudenthalKuhnArrangement`: the
  Freudenthal–Kuhn hyperplane arrangement $\mathcal{H}_{E_{FK}}$ and its affine images.
* `kuhnSimplex`, `fkSimplex`, `fkSubSimplex`: unit-cube Kuhn simplices, lattice-translated
  Freudenthal–Kuhn simplices, and factor-$k$ rescaled subdivision simplices.
* `freudenthal_subdivision_similar_and_fatness_eq`: Freudenthal's subdivision theorem.
* `euclideanSubdivisionSimplex_volume_eq`, `euclideanSubdivisionSimplex_longestEdgeLength_le`,
  `euclideanSubdivisionSimplex_fatness_ge`: volume, longest-edge, and fatness bounds for the
  induced factor-$k$ subdivision of an arbitrary Euclidean simplex.
* `regularTetrahedron3D`, `regularTetLinearEquiv`, `card_perm_fin3_fatness_loss`,
  `exists_subsimplex_fatness_lt_regularTetrahedron3D`: 3D regular tetrahedron construction and
  proof of strict fatness loss ($1/24 < 1/(6\sqrt{2})$) under Freudenthal–Kuhn subdivision.

## Source correspondence

* `\label{def:fatness}` -> `longestEdgeLength`, `simplexFatness`
* Definition 2.2 -> `fkVectors`, `fkHyperplaneArrangement`,
  `IsCoxeterFreudenthalKuhnArrangement`, `kuhnSimplex`, `fkSimplex`
* `\label{thm:Freudenthal}` -> `freudenthal_subdivision_similar_and_fatness_eq`
* `\label{lemma:example_fatness_loss}`, `\label{sec:proof_fatness_loss}` ->
  `regularTetrahedron3D`, `regularTetLinearEquiv`, `card_perm_fin3_fatness_loss`,
  `exists_subsimplex_fatness_lt_regularTetrahedron3D`
* `\label{lem:fatness_bounds}` -> `euclideanSubdivisionSimplex_volume_eq`,
  `euclideanSubdivisionSimplex_longestEdgeLength_le`, `euclideanSubdivisionSimplex_fatness_ge`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Function MeasureTheory Measure Module AffineSubspace EuclideanGeometry
open scoped Real InnerProductSpace Pointwise

namespace Papers.arxiv_2607_06801

/-! ### Affine transformation helpers on Euclidean simplices -/

section AffineMapSimplex

variable {d : ℕ}

/-- The affine map `x ↦ v₀ + M x` on `EuclideanSpace ℝ (Fin d)` associated to a translation vector
`v₀` and a linear map `M`. -/
def affineMapOfLinear (v₀ : EuclideanSpace ℝ (Fin d))
    (M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := v₀ + M x
  linear := M
  map_vadd' p v := by simp only [vadd_eq_add, map_add]; abel
@[simp, grind =] theorem affineMapOfLinear_apply (v₀ : EuclideanSpace ℝ (Fin d))
    (M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : affineMapOfLinear v₀ M x = v₀ + M x := rfl
@[simp, grind =] theorem affineMapOfLinear_linear (v₀ : EuclideanSpace ℝ (Fin d))
    (M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (affineMapOfLinear v₀ M).linear = M := rfl
theorem affineMapOfLinear_injective (v₀ : EuclideanSpace ℝ (Fin d))
    {M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} (hM : Function.Injective M) :
    Function.Injective (affineMapOfLinear v₀ M) := fun _ _ hxy ↦
  hM (by simpa [affineMapOfLinear] using hxy)

/-- Mapping a Euclidean $d$-simplex in $\mathbb{R}^d$ by an injective affine map $f$ scales its
volume by $|\det f_{\mathrm{linear}}|$. -/
theorem volume_map_affineMap (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (hf : Function.Injective f) :
    (Δ.map f hf).volume = |LinearMap.det f.linear| * Δ.volume := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [Affine.Simplex.volume_eq_volume_real_closedInterior hfin,
    Affine.Simplex.volume_eq_volume_real_closedInterior hfin,
    Affine.Simplex.closedInterior_map Δ hf]
  have hf_eq : (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      (fun x ↦ f 0 + x) ∘ f.linear := by
    funext x; simpa [vadd_eq_add, add_comm] using f.map_vadd 0 x
  rw [hf_eq, Set.image_comp, Measure.real_def, Measure.real_def]
  have htrans : volume ((fun x ↦ f 0 + x) '' (f.linear '' Δ.closedInterior)) =
      volume (f.linear '' Δ.closedInterior) := by rw [Set.image_add_left, measure_preimage_add]
  rw [htrans, Measure.addHaar_image_linearMap volume f.linear Δ.closedInterior,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Translate a Euclidean $d$-simplex by a vector `v`. -/
def translateSimplex (v : EuclideanSpace ℝ (Fin d))
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  Δ.map (affineMapOfLinear v LinearMap.id) (affineMapOfLinear_injective v Function.injective_id)
@[simp, grind =] theorem translateSimplex_points (v : EuclideanSpace ℝ (Fin d))
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    (translateSimplex v Δ).points i = v + Δ.points i := rfl
@[simp] theorem volume_translateSimplex (v : EuclideanSpace ℝ (Fin d))
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (translateSimplex v Δ).volume = Δ.volume := by simp [translateSimplex, volume_map_affineMap]

/-- Scale a Euclidean $d$-simplex from the origin by a nonzero scalar `c`. -/
def scaleSimplex (c : ℝ) (hc : c ≠ 0) (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  Δ.map (affineMapOfLinear 0 (c • LinearMap.id))
    (affineMapOfLinear_injective 0 (smul_right_injective _ hc))
@[simp, grind =] theorem scaleSimplex_points (c : ℝ) (hc : c ≠ 0)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    (scaleSimplex c hc Δ).points i = c • Δ.points i := by simp [scaleSimplex]
@[simp] theorem volume_scaleSimplex (c : ℝ) (hc : c ≠ 0)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (scaleSimplex c hc Δ).volume = |c| ^ d * Δ.volume := by
  rw [scaleSimplex, volume_map_affineMap]; simp [abs_pow]

/-- Inclusion of the vertices of a simplex `T` into `Δ.closedInterior` is equivalent to inclusion
of `T.closedInterior` into `Δ.closedInterior`. -/
theorem closedInterior_subset_closedInterior_iff
    {Δ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} :
    T.closedInterior ⊆ Δ.closedInterior ↔ Set.range T.points ⊆ Δ.closedInterior := by
  rw [← T.convexHull_eq_closedInterior, ← Δ.convexHull_eq_closedInterior]
  exact ⟨(subset_convexHull ℝ (Set.range T.points)).trans,
    fun h ↦ convexHull_min h (convex_convexHull ℝ _)⟩

end AffineMapSimplex

/-! ### Longest edge length and fatness of a Euclidean simplex -/

section Fatness

variable {d : ℕ}

/-- The length of the longest edge of a Euclidean $d$-simplex $\Delta$, defined as the maximum
pairwise distance between its vertices. -/
def longestEdgeLength (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun ij : Fin (d + 1) × Fin (d + 1) ↦ dist (Δ.points ij.1) (Δ.points ij.2))
theorem longestEdgeLength_def (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    longestEdgeLength Δ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun ij : Fin (d + 1) × Fin (d + 1) ↦ dist (Δ.points ij.1) (Δ.points ij.2)) := rfl

/-- Every pairwise distance between vertices of $\Delta$ is bounded above by
`longestEdgeLength Δ`. -/
theorem dist_points_le_longestEdgeLength (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i j : Fin (d + 1)) : dist (Δ.points i) (Δ.points j) ≤ longestEdgeLength Δ :=
  Finset.le_sup' (f := fun ij : Fin (d + 1) × Fin (d + 1) ↦ dist (Δ.points ij.1) (Δ.points ij.2))
    (Finset.mem_univ (i, j))

/-- Upper bound criterion for `longestEdgeLength Δ`. -/
theorem longestEdgeLength_le_iff (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {B : ℝ} :
    longestEdgeLength Δ ≤ B ↔ ∀ i j : Fin (d + 1), dist (Δ.points i) (Δ.points j) ≤ B := by
  rw [longestEdgeLength_def, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h ⟨i, j⟩ _ ↦ h i j⟩
@[simp] theorem longestEdgeLength_zero_dim (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 0)) 0) :
    longestEdgeLength Δ = 0 := by
  apply le_antisymm
  · rw [longestEdgeLength_le_iff]; intro i j; fin_cases i; fin_cases j; simp
  · simpa using dist_points_le_longestEdgeLength Δ 0 0

/-- The longest edge length of a simplex is non-negative. -/
theorem longestEdgeLength_nonneg (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 ≤ longestEdgeLength Δ := by simpa using dist_points_le_longestEdgeLength Δ 0 0

/-- For $d \ge 1$, the longest edge length of a $d$-simplex is strictly positive. -/
theorem longestEdgeLength_pos [NeZero d] (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < longestEdgeLength Δ := by
  let i₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩
  have hne : (0 : Fin (d + 1)) ≠ i₁ := by simp [i₁, Fin.ext_iff]
  exact (dist_pos.mpr (Δ.independent.injective.ne hne)).trans_le
    (dist_points_le_longestEdgeLength Δ 0 i₁)

/-- For $d \ge 1$, there exists a pair of distinct vertices attaining `longestEdgeLength Δ`. -/
theorem exists_edge_eq_longestEdgeLength [NeZero d]
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∃ i j : Fin (d + 1), i ≠ j ∧ dist (Δ.points i) (Δ.points j) = longestEdgeLength Δ := by
  obtain ⟨⟨i, j⟩, _, hij_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun ij : Fin (d + 1) × Fin (d + 1) ↦ dist (Δ.points ij.1) (Δ.points ij.2))
  refine ⟨i, j, ?_, hij_eq.symm⟩
  rintro rfl
  have hpos := longestEdgeLength_pos Δ
  rw [longestEdgeLength_def, hij_eq, dist_self] at hpos
  exact lt_irrefl 0 hpos

/-- If an equilateral simplex has edge length $r \ge 0$ for $d \ge 1$, its longest edge length is
$r$. -/
theorem longestEdgeLength_eq_of_dist_eq [NeZero d]
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {r : ℝ} (hr : 0 ≤ r)
    (hdist : ∀ i j : Fin (d + 1), i ≠ j → dist (Δ.points i) (Δ.points j) = r) :
    longestEdgeLength Δ = r := by
  apply le_antisymm
  · rw [longestEdgeLength_le_iff]; intro i j
    by_cases hij : i = j
    · subst hij; simpa using hr
    · rw [hdist i j hij]
  · let i₁ : Fin (d + 1) := ⟨1, Nat.succ_lt_succ (NeZero.pos d)⟩
    have hne : (0 : Fin (d + 1)) ≠ i₁ := by simp [i₁, Fin.ext_iff]
    rw [← hdist 0 i₁ hne]; exact dist_points_le_longestEdgeLength Δ 0 i₁
@[simp] theorem longestEdgeLength_reindex_perm (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : Equiv.Perm (Fin (d + 1))) : longestEdgeLength (Δ.reindex e) = longestEdgeLength Δ := by
  apply le_antisymm
  · rw [longestEdgeLength_le_iff]; intro i j
    exact dist_points_le_longestEdgeLength Δ (e.symm i) (e.symm j)
  · rw [longestEdgeLength_le_iff]; intro i j
    simpa using dist_points_le_longestEdgeLength (Δ.reindex e) (e i) (e j)
@[simp] theorem longestEdgeLength_map_affineIsometry
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    longestEdgeLength (Δ.map f.toAffineMap f.injective) = longestEdgeLength Δ := by
  simp [longestEdgeLength_def]
@[simp] theorem longestEdgeLength_translateSimplex (v : EuclideanSpace ℝ (Fin d))
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    longestEdgeLength (translateSimplex v Δ) = longestEdgeLength Δ := by
  simp [longestEdgeLength_def, translateSimplex]
@[simp] theorem longestEdgeLength_scaleSimplex (c : ℝ) (hc : c ≠ 0)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    longestEdgeLength (scaleSimplex c hc Δ) = |c| * longestEdgeLength Δ := by
  apply le_antisymm
  · rw [longestEdgeLength_le_iff]; intro i j
    rw [scaleSimplex_points, scaleSimplex_points, dist_smul₀]
    exact mul_le_mul_of_nonneg_left (dist_points_le_longestEdgeLength Δ i j) (abs_nonneg c)
  · obtain ⟨⟨i, j⟩, _, hij⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun ij : Fin (d + 1) × Fin (d + 1) ↦ dist (Δ.points ij.1) (Δ.points ij.2))
    rw [longestEdgeLength_def, hij]
    simpa [scaleSimplex_points, dist_smul₀] using
      dist_points_le_longestEdgeLength (scaleSimplex c hc Δ) i j

/-- The fatness of a Euclidean $d$-simplex $\Delta$, defined as its volume divided by the $d$-th
power of the length of its longest edge:
$\mathrm{fatness}(\Delta) = \mathrm{vol}(\Delta) / \mathrm{length}(e_\Delta)^d$. -/
def simplexFatness (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  Δ.volume / (longestEdgeLength Δ) ^ d
theorem simplexFatness_def (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexFatness Δ = Δ.volume / (longestEdgeLength Δ) ^ d := rfl

/-- For $d \ge 1$, the fatness of any Euclidean $d$-simplex is strictly positive. -/
theorem simplexFatness_pos [NeZero d] (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < simplexFatness Δ := div_pos Δ.volume_pos (pow_pos (longestEdgeLength_pos Δ) d)
@[simp] theorem simplexFatness_reindex_perm (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : Equiv.Perm (Fin (d + 1))) : simplexFatness (Δ.reindex e) = simplexFatness Δ := by
  simp [simplexFatness_def]
@[simp] theorem simplexFatness_map_affineIsometry
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    simplexFatness (Δ.map f.toAffineMap f.injective) = simplexFatness Δ := by
  simp [simplexFatness_def]
@[simp] theorem simplexFatness_translateSimplex (v : EuclideanSpace ℝ (Fin d))
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexFatness (translateSimplex v Δ) = simplexFatness Δ := by simp [simplexFatness_def]
@[simp] theorem simplexFatness_scaleSimplex (c : ℝ) (hc : c ≠ 0)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexFatness (scaleSimplex c hc Δ) = simplexFatness Δ := by
  rw [simplexFatness_def, volume_scaleSimplex, longestEdgeLength_scaleSimplex, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero d (abs_ne_zero.mpr hc)), ← simplexFatness_def]

end Fatness

/-! ### Freudenthal–Kuhn hyperplane arrangement and Kuhn simplices -/

section FreudenthalKuhn

variable {d : ℕ}
private lemma euclideanSpace_sum_apply {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin d)) (k : Fin d) : (∑ a ∈ s, f a) k = ∑ a ∈ s, f a k := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
@[simp] private lemma perm_one_symm_apply {n : ℕ} (x : Fin n) :
    (Equiv.symm (1 : Equiv.Perm (Fin n))) x = x := rfl

/-- The $i$-th standard unit basis vector $e_i$ in $\mathbb{R}^d$. -/
def stdBasisVec (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
theorem stdBasisVec_def (i : Fin d) : stdBasisVec i = EuclideanSpace.single i (1 : ℝ) := rfl
@[simp, grind =] theorem stdBasisVec_apply (i j : Fin d) :
    stdBasisVec i j = if j = i then 1 else 0 := by simp [stdBasisVec, EuclideanSpace.single]
@[simp] theorem norm_stdBasisVec (i : Fin d) : ‖stdBasisVec i‖ = 1 := by simp [stdBasisVec]
@[simp] theorem inner_stdBasisVec_left (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪stdBasisVec i, x⟫_ℝ = x i := by simp [stdBasisVec, EuclideanSpace.inner_single_left]
@[simp] theorem inner_stdBasisVec_right (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪x, stdBasisVec i⟫_ℝ = x i := by rw [real_inner_comm, inner_stdBasisVec_left]

/-- The set $E_{FK} = \{e_1, \dots, e_d\} \cup \{e_j - e_i \mid 1 \le i < j \le d\}$ of normal
vectors defining the Freudenthal–Kuhn hyperplane arrangement in $\mathbb{R}^d$. -/
def fkVectors (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (stdBasisVec (d := d)) ∪
    {u | ∃ i j : Fin d, i < j ∧ u = stdBasisVec j - stdBasisVec i}
theorem fkVectors_def (d : ℕ) :
    fkVectors d =
      Set.range (stdBasisVec (d := d)) ∪
        {u | ∃ i j : Fin d, i < j ∧ u = stdBasisVec j - stdBasisVec i} := rfl
@[simp, grind =] theorem mem_fkVectors_iff (u : EuclideanSpace ℝ (Fin d)) :
    u ∈ fkVectors d ↔
      (∃ i : Fin d, u = stdBasisVec i) ∨
        ∃ i j : Fin d, i < j ∧ u = stdBasisVec j - stdBasisVec i := by simp [fkVectors, eq_comm]
theorem stdBasisVec_mem_fkVectors (i : Fin d) : stdBasisVec i ∈ fkVectors d := Or.inl ⟨i, rfl⟩
theorem sub_stdBasisVec_mem_fkVectors {i j : Fin d} (hij : i < j) :
    stdBasisVec j - stdBasisVec i ∈ fkVectors d := Or.inr ⟨i, j, hij, rfl⟩

/-- The Freudenthal–Kuhn hyperplane arrangement
$\mathcal{H}_{E_{FK}} = \{x \in \mathbb{R}^d \mid \exists u \in E_{FK},\ \langle x, u \rangle \in
\mathbb{Z}\}$. -/
def fkHyperplaneArrangement (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ u ∈ fkVectors d, ∃ z : ℤ, ⟪x, u⟫_ℝ = (z : ℝ)}
theorem fkHyperplaneArrangement_def (d : ℕ) :
    fkHyperplaneArrangement d = {x | ∃ u ∈ fkVectors d, ∃ z : ℤ, ⟪x, u⟫_ℝ = (z : ℝ)} := rfl
@[simp, grind =] theorem mem_fkHyperplaneArrangement_iff (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ fkHyperplaneArrangement d ↔ ∃ u ∈ fkVectors d, ∃ z : ℤ, ⟪x, u⟫_ℝ = (z : ℝ) := Iff.rfl

/-- A subset of $\mathbb{R}^d$ is a Coxeter–Freudenthal–Kuhn hyperplane arrangement if it is the
image of the Freudenthal–Kuhn hyperplane arrangement under an invertible affine transformation of
$\mathbb{R}^d$. -/
def IsCoxeterFreudenthalKuhnArrangement (d : ℕ) (H : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
    H = f '' fkHyperplaneArrangement d
@[simp, grind =] theorem isCoxeterFreudenthalKuhnArrangement_iff
    (H : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoxeterFreudenthalKuhnArrangement d H ↔
      ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        H = f '' fkHyperplaneArrangement d := Iff.rfl
theorem isCoxeterFreudenthalKuhnArrangement_fkHyperplaneArrangement (d : ℕ) :
    IsCoxeterFreudenthalKuhnArrangement d (fkHyperplaneArrangement d) :=
  ⟨AffineEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)), by simp⟩

/-- The $i$-th vertex ($0 \le i \le d$) of the Kuhn simplex $T_\sigma$ in the unit cube $[0, 1]^d$
associated with a permutation $\sigma \in S_d$, given by $v_i = \sum_{j < i} e_{\sigma(j)}$. -/
def kuhnVertex (σ : Equiv.Perm (Fin d)) (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1), stdBasisVec (σ j)
theorem kuhnVertex_def (σ : Equiv.Perm (Fin d)) (i : Fin (d + 1)) :
    kuhnVertex σ i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1), stdBasisVec (σ j) := rfl
@[simp, grind =] theorem kuhnVertex_apply (σ : Equiv.Perm (Fin d)) (i : Fin (d + 1)) (k : Fin d) :
    kuhnVertex σ i k = if (σ.symm k).1 < i.1 then 1 else 0 := by
  rw [kuhnVertex_def, euclideanSpace_sum_apply]
  simp_rw [stdBasisVec_apply, ← σ.symm_apply_eq]
  simp [Finset.sum_ite_eq]
@[simp] theorem kuhnVertex_zero (σ : Equiv.Perm (Fin d)) : kuhnVertex σ 0 = 0 := by ext k; simp
theorem kuhnVertex_succ (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    kuhnVertex σ i.succ = kuhnVertex σ i.castSucc + stdBasisVec (σ i) := by
  ext k
  change kuhnVertex σ i.succ k = kuhnVertex σ i.castSucc k + stdBasisVec (σ i) k
  rw [kuhnVertex_apply, kuhnVertex_apply, stdBasisVec_apply]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq, ← σ.symm_apply_eq]
  by_cases hlt : (σ.symm k).1 < i.1
  · have hne : σ.symm k ≠ i := Fin.ne_of_lt hlt
    simp [hlt, hne]
  · by_cases heq : σ.symm k = i
    · simp [heq]
    · have hneval : (σ.symm k).1 ≠ i.1 := fun h ↦ heq (Fin.ext h)
      simp [hlt, heq, hneval]
theorem kuhnVertex_last_apply (σ : Equiv.Perm (Fin d)) (k : Fin d) :
    kuhnVertex σ (Fin.last d) k = 1 := by simp [(σ.symm k).is_lt]
theorem kuhnVertex_last (σ : Equiv.Perm (Fin d)) :
    kuhnVertex σ (Fin.last d) = ∑ k : Fin d, stdBasisVec k := by
  ext k; rw [kuhnVertex_last_apply, euclideanSpace_sum_apply]; simp
theorem kuhnVertex_mem_Icc (σ : Equiv.Perm (Fin d)) (i : Fin (d + 1)) (k : Fin d) :
    kuhnVertex σ i k ∈ Set.Icc (0 : ℝ) 1 := by rw [kuhnVertex_apply]; split_ifs <;> simp

/-- The coordinate-permutation linear isometry equivalence on $\mathbb{R}^d$ associated with a
permutation $\rho \in S_d$, mapping $e_i \mapsto e_{\rho(i)}$. -/
def permIsometry (ρ : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (fun k ↦ x (ρ.symm k))
  invFun x := WithLp.toLp 2 (fun k ↦ x (ρ k))
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  left_inv _ := by ext k; simp
  right_inv _ := by ext k; simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]; congr 1
    exact Equiv.sum_comp ρ.symm (fun k ↦ ‖x k‖ ^ 2)
@[simp, grind =] theorem permIsometry_apply (ρ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) : permIsometry ρ x k = x (ρ.symm k) := rfl
@[simp, grind =] theorem permIsometry_symm (ρ : Equiv.Perm (Fin d)) :
    (permIsometry ρ).symm = permIsometry ρ.symm := rfl
@[simp] theorem permIsometry_stdBasisVec (ρ : Equiv.Perm (Fin d)) (i : Fin d) :
    permIsometry ρ (stdBasisVec i) = stdBasisVec (ρ i) := by
  ext k; simp [stdBasisVec_apply, Equiv.symm_apply_eq]
@[simp] theorem permIsometry_kuhnVertex (ρ σ : Equiv.Perm (Fin d)) (i : Fin (d + 1)) :
    permIsometry ρ (kuhnVertex σ i) = kuhnVertex (ρ * σ) i := by
  ext k; simp only [permIsometry_apply, kuhnVertex_apply]; rfl

/-- The vertices $v_0, \dots, v_d$ of the Kuhn simplex $T_\sigma$ are affinely independent in
$\mathbb{R}^d$. -/
theorem affineIndependent_kuhnVertex (σ : Equiv.Perm (Fin d)) :
    AffineIndependent ℝ (kuhnVertex σ) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (kuhnVertex σ) 0]
  let e : Fin d ≃ {x : Fin (d + 1) // x ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x ↦ x.1.pred x.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
  rw [← linearIndependent_equiv e, Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ m : ℕ, ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ m ≤ i.1), c i = 0 := by
    intro m
    by_cases hm : m < d
    · have hval := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v (σ ⟨m, hm⟩)) hc
      simp only [e, Function.comp_apply, vsub_eq_sub, kuhnVertex_zero, sub_zero,
        euclideanSpace_sum_apply, PiLp.zero_apply] at hval
      rw [← hval, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if m ≤ i.1 then c i else 0) = (c i • kuhnVertex σ i.succ) (σ ⟨m, hm⟩)
      simp only [PiLp.smul_apply, smul_eq_mul, kuhnVertex_apply, Equiv.symm_apply_apply,
        Fin.val_succ, Nat.lt_succ_iff, mul_ite, mul_one, mul_zero]
    · have hemp : Finset.univ.filter (fun i : Fin d ↦ m ≤ i.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _; omega
      simp [hemp]
  intro k
  have hsplit : Finset.univ.filter (fun i : Fin d ↦ k.1 ≤ i.1) =
      insert k (Finset.univ.filter (fun i : Fin d ↦ k.1 + 1 ≤ i.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  have hk := hsum k.1
  rw [hsplit, Finset.sum_insert (by simp), hsum (k.1 + 1), add_zero] at hk
  exact hk

/-- The Kuhn simplex $T_\sigma$ in the unit cube $[0, 1]^d$ associated with a permutation
$\sigma \in S_d$. -/
def kuhnSimplex (σ : Equiv.Perm (Fin d)) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d where
  points := kuhnVertex σ
  independent := affineIndependent_kuhnVertex σ
@[simp, grind =] theorem kuhnSimplex_points (σ : Equiv.Perm (Fin d)) (i : Fin (d + 1)) :
    (kuhnSimplex σ).points i = kuhnVertex σ i := rfl

/-- The Kuhn simplex $T_\tau$ is the image of $T_\sigma$ under the permutation matrix
`permIsometry (τ * σ⁻¹)`. -/
theorem kuhnSimplex_map_permIsometry (σ τ : Equiv.Perm (Fin d)) :
    (kuhnSimplex σ).map
      (permIsometry (τ * σ⁻¹)).toLinearIsometry.toAffineIsometry.toAffineMap
      (permIsometry (τ * σ⁻¹)).toLinearIsometry.toAffineIsometry.injective = kuhnSimplex τ := by
  apply Affine.Simplex.ext; intro i; simp [kuhnSimplex]

/-- Any two Kuhn simplices in the unit cube have the same volume. -/
theorem volume_kuhnSimplex_eq_volume_one (σ : Equiv.Perm (Fin d)) :
    (kuhnSimplex σ).volume = (kuhnSimplex (1 : Equiv.Perm (Fin d))).volume := by
  rw [← kuhnSimplex_map_permIsometry (1 : Equiv.Perm (Fin d)) σ, Affine.Simplex.volume_map]

/-- The squared distance between vertices $i$ and $j$ of `kuhnSimplex σ`. -/
theorem dist_sq_kuhnVertex (σ : Equiv.Perm (Fin d)) (i j : Fin (d + 1)) :
    dist (kuhnVertex σ i) (kuhnVertex σ j) ^ 2 =
      ∑ k : Fin d, (kuhnVertex σ i k - kuhnVertex σ j k) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.dist_eq, sq_abs]
theorem dist_kuhnVertex_le_sqrt (σ : Equiv.Perm (Fin d)) (i j : Fin (d + 1)) :
    dist (kuhnVertex σ i) (kuhnVertex σ j) ≤ Real.sqrt d := by
  rw [← Real.sqrt_sq dist_nonneg]
  apply Real.sqrt_le_sqrt
  rw [dist_sq_kuhnVertex]
  calc
    ∑ k : Fin d, (kuhnVertex σ i k - kuhnVertex σ j k) ^ 2
      ≤ ∑ _k : Fin d, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        rw [kuhnVertex_apply, kuhnVertex_apply]; split_ifs <;> norm_num
    _ = (d : ℝ) := by simp
theorem dist_kuhnVertex_zero_last (σ : Equiv.Perm (Fin d)) :
    dist (kuhnVertex σ 0) (kuhnVertex σ (Fin.last d)) = Real.sqrt d := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_kuhnVertex]
  congr 1
  calc
    ∑ k : Fin d, (kuhnVertex σ 0 k - kuhnVertex σ (Fin.last d) k) ^ 2
      = ∑ _k : Fin d, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ by simp
    _ = (d : ℝ) := by simp

/-- The longest edge of the Kuhn simplex $T_\sigma$ is the spatial diagonal of the unit cube,
having length $\sqrt{d}$. -/
@[simp] theorem longestEdgeLength_kuhnSimplex (σ : Equiv.Perm (Fin d)) :
    longestEdgeLength (kuhnSimplex σ) = Real.sqrt d := by
  apply le_antisymm
  · rw [longestEdgeLength_le_iff]; exact dist_kuhnVertex_le_sqrt σ
  · rw [← dist_kuhnVertex_zero_last σ]
    exact dist_points_le_longestEdgeLength (kuhnSimplex σ) 0 (Fin.last d)
private def snocZeroIsometry (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (0 : ℝ))
  map_add' x y := by
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · change Fin.snoc (α := fun _ ↦ ℝ) (x + y).ofLp (0 : ℝ) (Fin.last d) =
        Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (0 : ℝ) (Fin.last d) +
        Fin.snoc (α := fun _ ↦ ℝ) y.ofLp (0 : ℝ) (Fin.last d); simp
    · change Fin.snoc (α := fun _ ↦ ℝ) (x + y).ofLp (0 : ℝ) i.castSucc =
        Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (0 : ℝ) i.castSucc +
        Fin.snoc (α := fun _ ↦ ℝ) y.ofLp (0 : ℝ) i.castSucc; simp
  map_smul' c x := by
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · change Fin.snoc (α := fun _ ↦ ℝ) (c • x).ofLp (0 : ℝ) (Fin.last d) =
        c * Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (0 : ℝ) (Fin.last d); simp
    · change Fin.snoc (α := fun _ ↦ ℝ) (c • x).ofLp (0 : ℝ) i.castSucc =
        c * Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (0 : ℝ) i.castSucc; simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    change √((∑ i : Fin d, ‖Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (0 : ℝ) i.castSucc‖ ^ 2) +
      ‖Fin.snoc (α := fun _ ↦ ℝ) x.ofLp (0 : ℝ) (Fin.last d)‖ ^ 2) = _; simp
private lemma faceOpposite_last_kuhnSimplex_one (d : ℕ) :
    (kuhnSimplex (1 : Equiv.Perm (Fin (d + 1)))).faceOpposite (Fin.last (d + 1)) =
      (kuhnSimplex (1 : Equiv.Perm (Fin d))).map
        (snocZeroIsometry d).toAffineIsometry.toAffineMap
        (snocZeroIsometry d).toAffineIsometry.injective := by
  apply Affine.Simplex.ext; intro j
  rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove, Affine.Simplex.map_points,
    Function.comp_apply, kuhnSimplex_points, kuhnSimplex_points]
  have hcast : Fin.succAbove (Fin.last (d + 1))
      (Fin.cast (Nat.sub_one_add_one (Nat.succ_ne_zero d)) j) = j.castSucc := by
    rw [Fin.succAbove_last]; rfl
  rw [hcast]
  ext k; refine Fin.lastCases ?_ (fun m ↦ ?_) k
  · change kuhnVertex (1 : Equiv.Perm (Fin (d + 1))) j.castSucc (Fin.last d) =
      Fin.snoc (α := fun _ ↦ ℝ) (kuhnVertex (1 : Equiv.Perm (Fin d)) j).ofLp (0 : ℝ) (Fin.last d)
    have hnot : ¬ (d < j.1) := Nat.not_lt.mpr (Nat.le_of_lt_succ j.is_lt)
    simp [kuhnVertex_apply, hnot]
  · change kuhnVertex (1 : Equiv.Perm (Fin (d + 1))) j.castSucc m.castSucc =
      Fin.snoc (α := fun _ ↦ ℝ) (kuhnVertex (1 : Equiv.Perm (Fin d)) j).ofLp (0 : ℝ) m.castSucc
    simp only [kuhnVertex_apply, perm_one_symm_apply, Fin.val_castSucc, Fin.snoc_castSucc]; rfl
private lemma height_last_kuhnSimplex_one (d : ℕ) :
    (kuhnSimplex (1 : Equiv.Perm (Fin (d + 1)))).height (Fin.last (d + 1)) = 1 := by
  let s := kuhnSimplex (1 : Equiv.Perm (Fin (d + 1)))
  let face := s.faceOpposite (Fin.last (d + 1))
  let q := s.points (Fin.castSucc (Fin.last d))
  have hq_face : q = face.points (Fin.last d) := by
    dsimp [q, face, s]
    rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove_last]; rfl
  have hsub : s.points (Fin.last (d + 1)) -ᵥ q = stdBasisVec (Fin.last d) := by
    ext k
    change kuhnVertex (1 : Equiv.Perm (Fin (d + 1))) (Fin.last (d + 1)) k -
      kuhnVertex (1 : Equiv.Perm (Fin (d + 1))) (Fin.castSucc (Fin.last d)) k =
      stdBasisVec (Fin.last d) k
    refine Fin.lastCases ?_ (fun m ↦ ?_) k
    · simp [kuhnVertex_apply]
    · simp [kuhnVertex_apply, Fin.castSucc_ne_last m, m.is_lt]
  have hfoot : s.altitudeFoot (Fin.last (d + 1)) = q := by
    dsimp [Affine.Simplex.altitudeFoot, Affine.Simplex.orthogonalProjectionSpan]
    rw [coe_orthogonalProjection_eq_iff_mem]
    refine ⟨hq_face ▸ mem_affineSpan ℝ (Set.mem_range_self (Fin.last d)), ?_⟩
    rw [hsub, direction_affineSpan, vectorSpan_def, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨a, ⟨i₁, rfl⟩, b, ⟨i₂, rfl⟩, rfl⟩
    change ⟪face.points i₁ - face.points i₂, stdBasisVec (Fin.last d)⟫_ℝ = 0
    rw [inner_sub_left, inner_stdBasisVec_right, inner_stdBasisVec_right]
    have h0 : ∀ i : Fin (d + 1), face.points i (Fin.last d) = 0 := fun i ↦ by
      dsimp [face, s]
      rw [faceOpposite_last_kuhnSimplex_one d, Affine.Simplex.map_points, Function.comp_apply]
      change Fin.snoc (α := fun _ ↦ ℝ) (kuhnVertex (1 : Equiv.Perm (Fin d)) i).ofLp
        (0 : ℝ) (Fin.last d) = 0; simp
    rw [h0 i₁, h0 i₂, sub_self]
  change dist (s.points (Fin.last (d + 1))) (s.altitudeFoot (Fin.last (d + 1))) = 1
  rw [hfoot, dist_eq_norm_vsub, hsub, norm_stdBasisVec]
private lemma volume_kuhnSimplex_one (d : ℕ) :
    (kuhnSimplex (1 : Equiv.Perm (Fin d))).volume = (d.factorial : ℝ)⁻¹ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Affine.Simplex.volume_eq (kuhnSimplex (1 : Equiv.Perm (Fin (d + 1)))) (Fin.last (d + 1)),
      height_last_kuhnSimplex_one d, faceOpposite_last_kuhnSimplex_one d,
      Affine.Simplex.volume_map, ih, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_one]

/-- The volume of the Kuhn simplex $T_\sigma$ in $[0, 1]^d$ is $1 / d!$. -/
@[simp] theorem volume_kuhnSimplex (σ : Equiv.Perm (Fin d)) :
    (kuhnSimplex σ).volume = (d.factorial : ℝ)⁻¹ := by
  rw [volume_kuhnSimplex_eq_volume_one σ, volume_kuhnSimplex_one d]

/-- The sum of the volumes of the $d!$ Kuhn simplices in the unit cube $[0, 1]^d$ equals $1$. -/
theorem sum_volume_kuhnSimplex :
    ∑ σ : Equiv.Perm (Fin d), (kuhnSimplex σ).volume = 1 := by
  simp only [volume_kuhnSimplex, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))

/-- The fatness of any Kuhn simplex $T_\sigma$ is $(d! \cdot (\sqrt{d})^d)^{-1}$. -/
@[simp] theorem simplexFatness_kuhnSimplex (σ : Equiv.Perm (Fin d)) :
    simplexFatness (kuhnSimplex σ) = ((d.factorial : ℝ) * (Real.sqrt d) ^ d)⁻¹ := by
  rw [simplexFatness_def, volume_kuhnSimplex, longestEdgeLength_kuhnSimplex, div_eq_mul_inv,
    mul_inv]

/-- Embedding of an integer lattice vector $z \in \mathbb{Z}^d$ into $\mathbb{R}^d$. -/
def intLatticeVec (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (z i : ℝ))
@[simp, grind =] theorem intLatticeVec_apply (z : Fin d → ℤ) (i : Fin d) :
    intLatticeVec z i = (z i : ℝ) := rfl
@[simp] theorem intLatticeVec_zero : intLatticeVec (0 : Fin d → ℤ) = 0 := by ext i; simp
theorem intLatticeVec_add (z₁ z₂ : Fin d → ℤ) :
    intLatticeVec (z₁ + z₂) = intLatticeVec z₁ + intLatticeVec z₂ := by
  ext i; change ((z₁ i + z₂ i : ℤ) : ℝ) = (z₁ i : ℝ) + (z₂ i : ℝ); push_cast; rfl

/-- The Freudenthal–Kuhn simplex $\Delta_{z, \sigma} = z + T_\sigma$ obtained by translating the
unit-cube Kuhn simplex $T_\sigma$ by the integer lattice vector $z \in \mathbb{Z}^d$. -/
def fkSimplex (z : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  translateSimplex (intLatticeVec z) (kuhnSimplex σ)
theorem fkSimplex_def (z : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    fkSimplex z σ = translateSimplex (intLatticeVec z) (kuhnSimplex σ) := rfl
@[simp, grind =] theorem fkSimplex_points (z : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    (i : Fin (d + 1)) : (fkSimplex z σ).points i = intLatticeVec z + kuhnVertex σ i := rfl
@[simp] theorem fkSimplex_zero (σ : Equiv.Perm (Fin d)) : fkSimplex 0 σ = kuhnSimplex σ := by
  apply Affine.Simplex.ext; intro i; simp [fkSimplex]
@[simp] theorem volume_fkSimplex (z : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    (fkSimplex z σ).volume = (d.factorial : ℝ)⁻¹ := by simp [fkSimplex]
@[simp] theorem longestEdgeLength_fkSimplex (z : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    longestEdgeLength (fkSimplex z σ) = Real.sqrt d := by simp [fkSimplex]
@[simp] theorem simplexFatness_fkSimplex (z : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    simplexFatness (fkSimplex z σ) = ((d.factorial : ℝ) * (Real.sqrt d) ^ d)⁻¹ := by
  simp [fkSimplex]
theorem simplexFatness_fkSimplex_eq_kuhnSimplex (z : Fin d → ℤ) (σ τ : Equiv.Perm (Fin d)) :
    simplexFatness (fkSimplex z σ) = simplexFatness (kuhnSimplex τ) := by simp

end FreudenthalKuhn

/-! ### Factor-$k$ subdivision of a Freudenthal–Kuhn simplex (Freudenthal's theorem) -/

section FreudenthalSubdivision

variable {d : ℕ}

/-- A simplex in the factor-$k$ rescaled Freudenthal–Kuhn triangulation $\frac{1}{k}(z + T_\tau)$
for $k \ge 1$, $z \in \mathbb{Z}^d$, and $\tau \in S_d$. -/
def fkSubSimplex (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  scaleSimplex (k : ℝ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')) (fkSimplex z τ)
theorem fkSubSimplex_def (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)) :
    fkSubSimplex k hk z τ =
      scaleSimplex (k : ℝ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')) (fkSimplex z τ) := rfl
@[simp, grind =] theorem fkSubSimplex_points (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ)
    (τ : Equiv.Perm (Fin d)) (i : Fin (d + 1)) :
    (fkSubSimplex k hk z τ).points i = (k : ℝ)⁻¹ • (intLatticeVec z + kuhnVertex τ i) := by
  simp [fkSubSimplex]
@[simp] theorem volume_fkSubSimplex (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ)
    (τ : Equiv.Perm (Fin d)) :
    (fkSubSimplex k hk z τ).volume = ((d.factorial : ℝ)⁻¹) / (k : ℝ) ^ d := by
  rw [fkSubSimplex_def, volume_scaleSimplex, volume_fkSimplex,
    abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hk)), inv_pow, div_eq_inv_mul]
@[simp] theorem longestEdgeLength_fkSubSimplex (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ)
    (τ : Equiv.Perm (Fin d)) :
    longestEdgeLength (fkSubSimplex k hk z τ) = Real.sqrt d / (k : ℝ) := by
  rw [fkSubSimplex_def, longestEdgeLength_scaleSimplex, longestEdgeLength_fkSimplex,
    abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hk)), div_eq_inv_mul]
@[simp] theorem simplexFatness_fkSubSimplex (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ)
    (τ : Equiv.Perm (Fin d)) :
    simplexFatness (fkSubSimplex k hk z τ) = ((d.factorial : ℝ) * (Real.sqrt d) ^ d)⁻¹ := by
  simp [fkSubSimplex_def]

/-- Predicate characterizing simplices $T$ belonging to the factor-$k$ Freudenthal–Kuhn
subdivision of a simplex $\Delta \subseteq \mathbb{R}^d$: $T$ is a factor-$k$ rescaled
Freudenthal–Kuhn simplex $\frac{1}{k}(z + T_\tau)$ whose vertices (and hence closed interior) lie
inside $\Delta$. -/
def IsFKSubdivisionSimplex (k : ℕ) (hk : 0 < k)
    (Δ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : Prop :=
  ∃ (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)),
    T = fkSubSimplex k hk z τ ∧ Set.range T.points ⊆ Δ.closedInterior
@[simp, grind =] theorem isFKSubdivisionSimplex_iff (k : ℕ) (hk : 0 < k)
    (Δ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsFKSubdivisionSimplex k hk Δ T ↔
      ∃ (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)),
        T = fkSubSimplex k hk z τ ∧ Set.range T.points ⊆ Δ.closedInterior := Iff.rfl
theorem IsFKSubdivisionSimplex.closedInterior_subset {k : ℕ} {hk : 0 < k}
    {Δ T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hT : IsFKSubdivisionSimplex k hk Δ T) : T.closedInterior ⊆ Δ.closedInterior := by
  rcases hT with ⟨_, _, _, hsub⟩
  exact closedInterior_subset_closedInterior_iff.mpr hsub

/-- **Freudenthal's Subdivision Theorem**: Every simplex $T$ in the factor-$k$ subdivision of a
Freudenthal–Kuhn simplex $\Delta = z_0 + T_\sigma$ is similar to $\Delta$ with scaling factor
$1/k$ (via an orthogonal permutation matrix and a lattice translation), has volume
$\mathrm{vol}(\Delta) / k^d$ and longest edge length $\mathrm{length}(e_\Delta) / k$, and has the
exact same fatness as $\Delta$ (independent of $k$). -/
theorem freudenthal_subdivision_similar_and_fatness_eq {k : ℕ} (hk : 0 < k)
    (z₀ : Fin d → ℤ) (σ : Equiv.Perm (Fin d))
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hT : IsFKSubdivisionSimplex k hk (fkSimplex z₀ σ) T) :
    (∃ (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)),
      ∀ i : Fin (d + 1),
        T.points i =
          (k : ℝ)⁻¹ •
            (permIsometry (τ * σ⁻¹) ((fkSimplex z₀ σ).points i - intLatticeVec z₀) +
              intLatticeVec z)) ∧
    T.volume = (fkSimplex z₀ σ).volume / (k : ℝ) ^ d ∧
    longestEdgeLength T = longestEdgeLength (fkSimplex z₀ σ) / (k : ℝ) ∧
    simplexFatness T = simplexFatness (fkSimplex z₀ σ) := by
  rcases hT with ⟨z, τ, rfl, _⟩
  exact ⟨⟨z, τ, fun i ↦ by simp [add_comm]⟩, by simp, by simp, by simp⟩
private lemma closedInterior_convex (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Convex ℝ Δ.closedInterior :=
  Δ.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
private lemma two_point_combination_mem_closedInterior {k : ℕ} (hk2 : 2 ≤ k)
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (a b : Fin (d + 1)) :
    (1 - 2 * (k : ℝ)⁻¹) • Δ.points 0 +
      (k : ℝ)⁻¹ • (Δ.points a + Δ.points b) ∈ Δ.closedInterior := by
  have hconv := closedInterior_convex Δ
  have hmid : (2⁻¹ : ℝ) • Δ.points a + (2⁻¹ : ℝ) • Δ.points b ∈ Δ.closedInterior :=
    hconv (Δ.point_mem_closedInterior a) (Δ.point_mem_closedInterior b)
      (by norm_num) (by norm_num) (by norm_num)
  have hk_ge_two : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hw1 : 0 ≤ 1 - 2 * (k : ℝ)⁻¹ := by
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hk_pos]; exact hk_ge_two
  have hmem := hconv (Δ.point_mem_closedInterior 0) hmid hw1 (by positivity)
    (sub_add_cancel 1 (2 * (k : ℝ)⁻¹))
  convert hmem using 2
  rw [smul_add, smul_add, smul_smul, smul_smul]
  have hcancel : (2 * (k : ℝ)⁻¹) * 2⁻¹ = (k : ℝ)⁻¹ := by ring
  rw [hcancel]

/-- For every subdivision factor $k \ge 1$, the corner subsimplex at $k z_0$ belongs to the
factor-$k$ subdivision of the Freudenthal–Kuhn simplex $z_0 + T_\sigma$. -/
theorem isFKSubdivisionSimplex_corner (k : ℕ) (hk : 0 < k)
    (z₀ : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    IsFKSubdivisionSimplex k hk (fkSimplex z₀ σ)
      (fkSubSimplex k hk (fun j ↦ (k : ℤ) * z₀ j) σ) := by
  refine ⟨fun j ↦ (k : ℤ) * z₀ j, σ, rfl, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hconv := closedInterior_convex (fkSimplex z₀ σ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hw1 : 0 ≤ 1 - (k : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk))
  have hmem := hconv ((fkSimplex z₀ σ).point_mem_closedInterior 0)
    ((fkSimplex z₀ σ).point_mem_closedInterior i) hw1 (inv_nonneg.mpr hk_pos.le)
    (sub_add_cancel 1 (k : ℝ)⁻¹)
  convert hmem using 1; ext j
  change ((fkSubSimplex k hk (fun m ↦ (k : ℤ) * z₀ m) σ).points i) j =
    ((1 - (k : ℝ)⁻¹) • (fkSimplex z₀ σ).points 0 + (k : ℝ)⁻¹ • (fkSimplex z₀ σ).points i) j
  simp only [fkSubSimplex_points, PiLp.smul_apply, PiLp.add_apply, intLatticeVec_apply,
    Int.cast_mul, Int.cast_natCast, smul_eq_mul, fkSimplex_points, kuhnVertex_zero, add_zero]
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  field_simp [hk_ne]; ring

/-- For every subdivision factor $k \ge 2$, the shifted subsimplex at $k z_0 + (1, \dots, 1)$
also belongs to the factor-$k$ subdivision of $z_0 + T_\sigma$. -/
theorem isFKSubdivisionSimplex_shifted {k : ℕ} (hk2 : 2 ≤ k)
    (z₀ : Fin d → ℤ) (σ : Equiv.Perm (Fin d)) :
    IsFKSubdivisionSimplex k (by omega) (fkSimplex z₀ σ)
      (fkSubSimplex k (by omega) (fun j ↦ (k : ℤ) * z₀ j + 1) σ) := by
  have hk : 0 < k := by omega
  refine ⟨fun j ↦ (k : ℤ) * z₀ j + 1, σ, rfl, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hmem := two_point_combination_mem_closedInterior hk2 (fkSimplex z₀ σ) (Fin.last d) i
  convert hmem using 1; ext j
  change ((fkSubSimplex k hk (fun m ↦ (k : ℤ) * z₀ m + 1) σ).points i) j =
    ((1 - 2 * (k : ℝ)⁻¹) • (fkSimplex z₀ σ).points 0 +
      (k : ℝ)⁻¹ • ((fkSimplex z₀ σ).points (Fin.last d) + (fkSimplex z₀ σ).points i)) j
  simp only [fkSubSimplex_points, PiLp.smul_apply, PiLp.add_apply, intLatticeVec_apply,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, smul_eq_mul, fkSimplex_points,
    kuhnVertex_zero, add_zero, kuhnVertex_last_apply]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  field_simp [hk_ne]; ring

end FreudenthalSubdivision

/-! ### Subdivision of an arbitrary Euclidean simplex and fatness bounds -/

section EuclideanSimplexSubdivision

variable {d : ℕ}

/-- The $d$ edge vectors $v_1 - v_0, \dots, v_d - v_0$ of a Euclidean $d$-simplex
$\Delta = \{v_0, \dots, v_d\} \subseteq \mathbb{R}^d$ are linearly independent. -/
theorem simplexEdgeLinearIndependent (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    LinearIndependent ℝ (fun i : Fin d ↦ Δ.points i.succ - Δ.points 0) := by
  have hind := (affineIndependent_iff_linearIndependent_vsub ℝ Δ.points 0).mp Δ.independent
  exact hind.comp (fun i : Fin d ↦ ⟨i.succ, Fin.succ_ne_zero i⟩)
    (fun _ _ h ↦ Fin.succ_inj.mp (Subtype.mk.inj h))

/-- The basis of $\mathbb{R}^d$ formed by the edge vectors $v_{i+1} - v_0$ of a Euclidean
$d$-simplex $\Delta$. -/
def simplexEdgeBasis (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin d ↦ Δ.points i.succ - Δ.points 0)
    (simplexEdgeLinearIndependent Δ) (by simp)
@[simp] theorem simplexEdgeBasis_apply (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin d) : simplexEdgeBasis Δ i = Δ.points i.succ - Δ.points 0 := by simp [simplexEdgeBasis]

/-- The canonical continuous linear equivalence $M : \mathbb{R}^d \simeq_L \mathbb{R}^d$ mapping
$e_i \mapsto v_{i+1} - v_i$ and mapping the identity Kuhn simplex $T_1 = \{0, e_1, e_1 + e_2,
\dots, e_1 + \dots + e_d\}$ (shifted by $v_0$) onto a Euclidean $d$-simplex
$\Delta = \{v_0, \dots, v_d\}$. -/
def simplexFromKuhnLinearEquiv (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((simplexEdgeBasis (kuhnSimplex (1 : Equiv.Perm (Fin d)))).equiv
    (simplexEdgeBasis Δ) (Equiv.refl (Fin d))).toContinuousLinearEquiv
theorem simplexFromKuhnLinearEquiv_kuhnVertex_one
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    simplexFromKuhnLinearEquiv Δ ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points i) =
      Δ.points i - Δ.points 0 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · have hbasis : (kuhnSimplex (1 : Equiv.Perm (Fin d))).points j.succ =
        simplexEdgeBasis (kuhnSimplex (1 : Equiv.Perm (Fin d))) j := by simp [simplexEdgeBasis]
    rw [hbasis]
    change ((simplexEdgeBasis (kuhnSimplex (1 : Equiv.Perm (Fin d)))).equiv
      (simplexEdgeBasis Δ) (Equiv.refl (Fin d)))
      (simplexEdgeBasis (kuhnSimplex (1 : Equiv.Perm (Fin d))) j) = _
    rw [Basis.equiv_apply, Equiv.refl_apply, simplexEdgeBasis_apply]
theorem add_simplexFromKuhnLinearEquiv_kuhnVertex_one
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    Δ.points 0 + simplexFromKuhnLinearEquiv Δ ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points i) =
      Δ.points i := by rw [simplexFromKuhnLinearEquiv_kuhnVertex_one, add_sub_cancel]
theorem simplexFromKuhnLinearEquiv_kuhnVertex_one_of_zero
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (h0 : Δ.points 0 = 0) (i : Fin (d + 1)) :
    simplexFromKuhnLinearEquiv Δ ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points i) =
      Δ.points i := by rw [simplexFromKuhnLinearEquiv_kuhnVertex_one, h0, sub_zero]
@[simp] theorem simplexFromKuhnLinearEquiv_stdBasisVec
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin d) :
    simplexFromKuhnLinearEquiv Δ (stdBasisVec i) = Δ.points i.succ - Δ.points i.castSucc := by
  have hstd : stdBasisVec i =
      (kuhnSimplex (1 : Equiv.Perm (Fin d))).points i.succ -
        (kuhnSimplex (1 : Equiv.Perm (Fin d))).points i.castSucc := by simp [kuhnVertex_succ]
  rw [hstd, map_sub, simplexFromKuhnLinearEquiv_kuhnVertex_one,
    simplexFromKuhnLinearEquiv_kuhnVertex_one, sub_sub_sub_cancel_right]

/-- A simplex in the factor-$k$ Freudenthal–Kuhn subdivision of a Euclidean simplex with base
vertex $v_0$ induced by a continuous linear equivalence $M : \mathbb{R}^d \simeq_L \mathbb{R}^d$,
obtained as the image of `fkSubSimplex k hk z τ` under $x \mapsto v_0 + M x$. -/
def euclideanSubdivisionSimplex (v₀ : EuclideanSpace ℝ (Fin d))
    (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  (fkSubSimplex k hk z τ).map (affineMapOfLinear v₀ M.toLinearEquiv.toLinearMap)
    (affineMapOfLinear_injective v₀ M.injective)
@[simp, grind =] theorem euclideanSubdivisionSimplex_points (v₀ : EuclideanSpace ℝ (Fin d))
    (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)) (i : Fin (d + 1)) :
    (euclideanSubdivisionSimplex v₀ M k hk z τ).points i =
      v₀ + (k : ℝ)⁻¹ • M (intLatticeVec z + kuhnVertex τ i) := by simp [euclideanSubdivisionSimplex]

/-- If $M$ maps `kuhnSimplex 1` (shifted by $\Delta_0$) onto $\Delta$, then every simplex in the
factor-$k$ subdivision of $\Delta$ induced by $M$ has volume $\mathrm{vol}(\Delta) / k^d$. -/
theorem euclideanSubdivisionSimplex_volume_eq
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hM : ∀ i : Fin (d + 1),
      Δ.points i = Δ.points 0 + M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points i))
    (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)) :
    (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ).volume = Δ.volume / (k : ℝ) ^ d := by
  have hΔ : Δ = (kuhnSimplex (1 : Equiv.Perm (Fin d))).map
      (affineMapOfLinear (Δ.points 0) M.toLinearEquiv.toLinearMap)
      (affineMapOfLinear_injective (Δ.points 0) M.injective) := Affine.Simplex.ext hM
  have hvolΔ : Δ.volume =
      |LinearMap.det M.toLinearEquiv.toLinearMap| * ((d.factorial : ℝ)⁻¹) := by
    conv_lhs => rw [hΔ]
    rw [volume_map_affineMap, affineMapOfLinear_linear, volume_kuhnSimplex]
  rw [euclideanSubdivisionSimplex, volume_map_affineMap, affineMapOfLinear_linear,
    volume_fkSubSimplex, hvolΔ, mul_div_assoc]

/-- If $M$ maps the spatial diagonal of `kuhnSimplex 1` to an edge of $\Delta$ attaining
`longestEdgeLength Δ`, then the longest edge of any simplex in the factor-$k$ subdivision induced
by $M$ is at most $\frac{1}{k} \|M\| \|M^{-1}\| \mathrm{length}(e_\Delta)$. -/
theorem euclideanSubdivisionSimplex_longestEdgeLength_le
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hDiag : ‖M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points (Fin.last d))‖ =
      longestEdgeLength Δ)
    (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)) :
    longestEdgeLength (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ) ≤
      (k : ℝ)⁻¹ *
        ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        longestEdgeLength Δ := by
  have hsqrt_le : Real.sqrt d ≤
      ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
        longestEdgeLength Δ := by
    have hdiag_norm : ‖(kuhnSimplex (1 : Equiv.Perm (Fin d))).points (Fin.last d)‖ =
        Real.sqrt d := by
      have hdist := dist_kuhnVertex_zero_last (1 : Equiv.Perm (Fin d))
      rwa [kuhnVertex_zero, dist_zero_left] at hdist
    rw [← hdiag_norm, ← hDiag]
    simpa using (M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm
      (M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points (Fin.last d)))
  rw [longestEdgeLength_le_iff]; intro i j
  have hsub : (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ).points i -
      (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ).points j =
      M ((fkSubSimplex k hk z τ).points i - (fkSubSimplex k hk z τ).points j) := by
    simp [euclideanSubdivisionSimplex, map_sub]
  rw [dist_eq_norm, hsub]
  calc
    ‖M ((fkSubSimplex k hk z τ).points i - (fkSubSimplex k hk z τ).points j)‖
      ≤ ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
          ‖(fkSubSimplex k hk z τ).points i - (fkSubSimplex k hk z τ).points j‖ :=
        (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm _
    _ ≤ ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
          longestEdgeLength (fkSubSimplex k hk z τ) := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left
          (dist_points_le_longestEdgeLength (fkSubSimplex k hk z τ) i j) (norm_nonneg _)
    _ = (k : ℝ)⁻¹ * ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
          Real.sqrt d := by rw [longestEdgeLength_fkSubSimplex]; ring
    _ ≤ (k : ℝ)⁻¹ *
          ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
          ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
          longestEdgeLength Δ := by
        rw [mul_assoc ((k : ℝ)⁻¹ * ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖)]
        exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)

/-- For $d \ge 1$, if $M$ maps `kuhnSimplex 1` (shifted by $\Delta_0$) onto $\Delta$ and maps the
spatial diagonal of `kuhnSimplex 1` to a longest edge of $\Delta$, then every simplex in the
factor-$k$ subdivision of $\Delta$ induced by $M$ has fatness bounded below by
$(\|M\|^d \|M^{-1}\|^d)^{-1} \mathrm{fatness}(\Delta)$, independently of $k$. -/
theorem euclideanSubdivisionSimplex_fatness_ge [NeZero d]
    (Δ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (M : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hM : ∀ i : Fin (d + 1),
      Δ.points i = Δ.points 0 + M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points i))
    (hDiag : ‖M ((kuhnSimplex (1 : Equiv.Perm (Fin d))).points (Fin.last d))‖ =
      longestEdgeLength Δ)
    (k : ℕ) (hk : 0 < k) (z : Fin d → ℤ) (τ : Equiv.Perm (Fin d)) :
    (‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d *
      ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d)⁻¹ *
      simplexFatness Δ ≤
    simplexFatness (euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ) := by
  let T := euclideanSubdivisionSimplex (Δ.points 0) M k hk z τ
  have hvol := euclideanSubdivisionSimplex_volume_eq Δ M hM k hk z τ
  have hedge := euclideanSubdivisionSimplex_longestEdgeLength_le Δ M hDiag k hk z τ
  have hT_edge_pos : 0 < longestEdgeLength T := longestEdgeLength_pos T
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow_le := pow_le_pow_left₀ hT_edge_pos.le hedge d
  rw [simplexFatness_def T, hvol]
  calc
    (‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d *
      ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ^ d)⁻¹ *
      simplexFatness Δ
      = (Δ.volume / (k : ℝ) ^ d) /
          (((k : ℝ)⁻¹ *
            ‖(M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ‖(M.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            longestEdgeLength Δ) ^ d) := by
        rw [simplexFatness_def Δ, mul_pow, mul_pow, mul_pow, inv_pow]
        have hk_pow_ne : (k : ℝ) ^ d ≠ 0 := pow_ne_zero d hk_pos.ne'
        field_simp [hk_pow_ne]
    _ ≤ (Δ.volume / (k : ℝ) ^ d) / (longestEdgeLength T) ^ d :=
        div_le_div_of_nonneg_left (div_nonneg Δ.volume_pos.le (pow_nonneg hk_pos.le d))
          (pow_pos hT_edge_pos d) hpow_le

end EuclideanSimplexSubdivision

/-! ### Fatness loss for the 3D regular tetrahedron (Lemma 2.4 & Appendix A) -/

section RegularTetrahedron3D

/-- The four vertices $v_0, v_1, v_2, v_3 \in \mathbb{R}^3$ of the unit-edge regular tetrahedron:
$v_0 = (0, 0, 0)$, $v_1 = (1, 0, 0)$, $v_2 = (1/2, \sqrt{3}/2, 0)$, and
$v_3 = (1/2, \sqrt{3}/6, \sqrt{2/3})$. -/
def regTetVertex : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => 0
  | 1 => WithLp.toLp 2 ![1, 0, 0]
  | 2 => WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2, 0]
  | 3 => WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 6, Real.sqrt (2 / 3)]
@[simp] theorem regTetVertex_zero : regTetVertex 0 = 0 := rfl
theorem affineIndependent_regTetVertex : AffineIndependent ℝ regTetVertex := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ regTetVertex 0]
  let e : Fin 3 ≃ {x : Fin 4 // x ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, invFun := fun x ↦ x.1.pred x.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
  rw [← linearIndependent_equiv e, Fintype.linearIndependent_iff]
  intro c hc
  have hval (j : Fin 3) :
      c 0 * regTetVertex 1 j + c 1 * regTetVertex 2 j + c 2 * regTetVertex 3 j = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) hc
    simp only [Function.comp_apply, vsub_eq_sub, regTetVertex_zero, sub_zero,
      Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h
    exact h
  have h2 : c 2 = 0 := by
    have h := hval 2; change c 0 * 0 + c 1 * 0 + c 2 * Real.sqrt (2 / 3) = 0 at h
    exact (mul_eq_zero.mp (by linarith : c 2 * Real.sqrt (2 / 3) = 0)).resolve_right
      (Real.sqrt_ne_zero'.mpr (by norm_num))
  have h1 : c 1 = 0 := by
    have h := hval 1; change c 0 * 0 + c 1 * (Real.sqrt 3 / 2) + c 2 * (Real.sqrt 3 / 6) = 0 at h
    rw [h2, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp (by linarith : c 1 * (Real.sqrt 3 / 2) = 0)).resolve_right
      (div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num))
  have h0 : c 0 = 0 := by
    have h := hval 0; change c 0 * 1 + c 1 * (1 / 2) + c 2 * (1 / 2) = 0 at h; linarith
  intro i; fin_cases i <;> assumption

/-- The regular tetrahedron $\Delta \subseteq \mathbb{R}^3$ with unit edge length and vertices
$v_0 = (0, 0, 0)$, $v_1 = (1, 0, 0)$, $v_2 = (1/2, \sqrt{3}/2, 0)$, and
$v_3 = (1/2, \sqrt{3}/6, \sqrt{2/3})$. -/
def regularTetrahedron3D : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 where
  points := regTetVertex
  independent := affineIndependent_regTetVertex
@[simp, grind =] theorem regularTetrahedron3D_points (i : Fin 4) :
    regularTetrahedron3D.points i = regTetVertex i := rfl

/-- The linear equivalence $M \circ P : \mathbb{R}^3 \simeq_L \mathbb{R}^3$ from Appendix A mapping
the identity Kuhn simplex $T_1$ onto `regularTetrahedron3D`, represented in the standard basis by
$$\begin{pmatrix} 1 & -1/2 & 0 \\ 0 & \sqrt{3}/2 & -\sqrt{3}/3 \\ 0 & 0 & \sqrt{2/3}
\end{pmatrix}.$$ -/
def regularTetLinearEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  simplexFromKuhnLinearEquiv regularTetrahedron3D
@[simp] theorem regularTetLinearEquiv_kuhnVertex_one (i : Fin 4) :
    regularTetLinearEquiv (kuhnVertex (1 : Equiv.Perm (Fin 3)) i) = regTetVertex i := by
  simpa [regularTetLinearEquiv] using
    simplexFromKuhnLinearEquiv_kuhnVertex_one_of_zero regularTetrahedron3D rfl i
theorem regularTetLinearEquiv_stdBasisVec (i : Fin 3) :
    regularTetLinearEquiv (stdBasisVec i) = regTetVertex i.succ - regTetVertex i.castSucc :=
  simplexFromKuhnLinearEquiv_stdBasisVec regularTetrahedron3D i
private lemma regularTetLinearEquiv_apply_aux (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    regularTetLinearEquiv x j =
      x 0 * (regTetVertex 1 j - regTetVertex 0 j) +
        x 1 * (regTetVertex 2 j - regTetVertex 1 j) +
        x 2 * (regTetVertex 3 j - regTetVertex 2 j) := by
  have hx : x = x 0 • stdBasisVec 0 + x 1 • stdBasisVec 1 + x 2 • stdBasisVec 2 := by
    ext i; fin_cases i <;> simp [stdBasisVec_apply]
  conv_lhs => rw [hx]
  simp [regularTetLinearEquiv_stdBasisVec]
@[simp, grind =] theorem regularTetLinearEquiv_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    regularTetLinearEquiv x 0 = x 0 - (1 / 2) * x 1 := by
  rw [regularTetLinearEquiv_apply_aux]
  change x 0 * (1 - 0) + x 1 * (1 / 2 - 1) + x 2 * (1 / 2 - 1 / 2) = _; ring
@[simp, grind =] theorem regularTetLinearEquiv_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    regularTetLinearEquiv x 1 = (Real.sqrt 3 / 2) * x 1 - (Real.sqrt 3 / 3) * x 2 := by
  rw [regularTetLinearEquiv_apply_aux]
  change x 0 * (0 - 0) + x 1 * (Real.sqrt 3 / 2 - 0) +
    x 2 * (Real.sqrt 3 / 6 - Real.sqrt 3 / 2) = _; ring
@[simp, grind =] theorem regularTetLinearEquiv_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    regularTetLinearEquiv x 2 = Real.sqrt (2 / 3) * x 2 := by
  rw [regularTetLinearEquiv_apply_aux]
  change x 0 * (0 - 0) + x 1 * (0 - 0) + x 2 * (Real.sqrt (2 / 3) - 0) = _; ring

/-- The norm of `regularTetLinearEquiv x` expressed via a rational quadratic form in the
coordinates of `x`. -/
theorem norm_regularTetLinearEquiv (x : EuclideanSpace ℝ (Fin 3)) :
    ‖regularTetLinearEquiv x‖ =
      Real.sqrt ((x 0 - (1 / 2) * x 1) ^ 2 +
        3 * ((1 / 2) * x 1 - (1 / 3) * x 2) ^ 2 + (2 / 3) * x 2 ^ 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; congr 1
  simp only [Real.norm_eq_abs, sq_abs, regularTetLinearEquiv_apply_zero,
    regularTetLinearEquiv_apply_one, regularTetLinearEquiv_apply_two]
  calc
    (x 0 - 1 / 2 * x 1) ^ 2 + (Real.sqrt 3 / 2 * x 1 - Real.sqrt 3 / 3 * x 2) ^ 2 +
        (Real.sqrt (2 / 3) * x 2) ^ 2
      = (x 0 - 1 / 2 * x 1) ^ 2 + Real.sqrt 3 ^ 2 * (1 / 2 * x 1 - 1 / 3 * x 2) ^ 2 +
          Real.sqrt (2 / 3) ^ 2 * x 2 ^ 2 := by ring
    _ = (x 0 - 1 / 2 * x 1) ^ 2 + 3 * (1 / 2 * x 1 - 1 / 3 * x 2) ^ 2 +
          2 / 3 * x 2 ^ 2 := by rw [h3, h23]

/-- The images under $M \circ P$ of the unit-cube edges and diagonals $e_1, e_2, e_3, e_1 + e_2,
e_2 + e_3, e_1 + e_2 + e_3$ all have length $1$, whereas the diagonal $e_1 + e_3$ maps to
$(1, -1/\sqrt{3}, \sqrt{2/3})$ of length $\sqrt{2}$. -/
@[simp] theorem norm_regularTetLinearEquiv_e0 : ‖regularTetLinearEquiv (stdBasisVec 0)‖ = 1 := by
  rw [norm_regularTetLinearEquiv]; norm_num [stdBasisVec_apply]
@[simp] theorem norm_regularTetLinearEquiv_e1 : ‖regularTetLinearEquiv (stdBasisVec 1)‖ = 1 := by
  rw [norm_regularTetLinearEquiv]; norm_num [stdBasisVec_apply]
@[simp] theorem norm_regularTetLinearEquiv_e2 : ‖regularTetLinearEquiv (stdBasisVec 2)‖ = 1 := by
  rw [norm_regularTetLinearEquiv]; norm_num [stdBasisVec_apply]
theorem norm_regularTetLinearEquiv_e0_add_e1 :
    ‖regularTetLinearEquiv (stdBasisVec 0 + stdBasisVec 1)‖ = 1 := by
  rw [norm_regularTetLinearEquiv]; norm_num [stdBasisVec_apply]
theorem norm_regularTetLinearEquiv_e1_add_e2 :
    ‖regularTetLinearEquiv (stdBasisVec 1 + stdBasisVec 2)‖ = 1 := by
  rw [norm_regularTetLinearEquiv]; norm_num [stdBasisVec_apply]
theorem norm_regularTetLinearEquiv_e0_add_e1_add_e2 :
    ‖regularTetLinearEquiv (stdBasisVec 0 + stdBasisVec 1 + stdBasisVec 2)‖ = 1 := by
  rw [norm_regularTetLinearEquiv]; norm_num [stdBasisVec_apply]
theorem regularTetLinearEquiv_e0_add_e2 :
    regularTetLinearEquiv (stdBasisVec 0 + stdBasisVec 2) =
      WithLp.toLp 2 ![1, -Real.sqrt 3 / 3, Real.sqrt (2 / 3)] := by
  ext i; fin_cases i <;> simp [stdBasisVec_apply]; ring
theorem norm_regularTetLinearEquiv_e0_add_e2 :
    ‖regularTetLinearEquiv (stdBasisVec 0 + stdBasisVec 2)‖ = Real.sqrt 2 := by
  rw [norm_regularTetLinearEquiv]; norm_num [stdBasisVec_apply]

/-- The determinant of `regularTetLinearEquiv` equals $1 / \sqrt{2}$. -/
theorem det_regularTetLinearEquiv :
    LinearMap.det regularTetLinearEquiv.toLinearEquiv.toLinearMap = (Real.sqrt 2)⁻¹ := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b b regularTetLinearEquiv.toLinearEquiv.toLinearMap i j =
        regularTetLinearEquiv (stdBasisVec j) i := by
    intro i j; dsimp [b]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]; rfl
  simp only [hentry, regularTetLinearEquiv_apply_zero, regularTetLinearEquiv_apply_one,
    regularTetLinearEquiv_apply_two, stdBasisVec_apply, Fin.isValue]
  norm_num
  calc
    Real.sqrt 2 / 2 = Real.sqrt 2 / (Real.sqrt 2 * Real.sqrt 2) := by
      rw [Real.mul_self_sqrt (by norm_num)]
    _ = (Real.sqrt 2)⁻¹ := by
      rw [div_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
theorem regularTetrahedron3D_eq_map_kuhnSimplex_one :
    regularTetrahedron3D =
      (kuhnSimplex (1 : Equiv.Perm (Fin 3))).map
        (affineMapOfLinear 0 regularTetLinearEquiv.toLinearEquiv.toLinearMap)
        (affineMapOfLinear_injective 0 regularTetLinearEquiv.injective) := by
  apply Affine.Simplex.ext; intro i; simp [regularTetrahedron3D]

/-- Every pair of distinct vertices of `regularTetrahedron3D` has distance $1$. -/
theorem dist_regTetVertex_of_ne {i j : Fin 4} (hij : i ≠ j) :
    dist (regTetVertex i) (regTetVertex j) = 1 := by
  rw [dist_eq_norm, ← regularTetLinearEquiv_kuhnVertex_one i,
    ← regularTetLinearEquiv_kuhnVertex_one j, ← map_sub, norm_regularTetLinearEquiv]
  fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [kuhnVertex_apply]

/-- The 3D regular tetrahedron is equilateral with edge length $1$. -/
theorem regularTetrahedron3D_equilateral : regularTetrahedron3D.Equilateral :=
  ⟨1, fun _ _ hij ↦ dist_regTetVertex_of_ne hij⟩
@[simp] theorem longestEdgeLength_regularTetrahedron3D :
    longestEdgeLength regularTetrahedron3D = 1 :=
  longestEdgeLength_eq_of_dist_eq regularTetrahedron3D zero_le_one
    (fun _ _ hij ↦ dist_regTetVertex_of_ne hij)
@[simp] theorem volume_regularTetrahedron3D :
    regularTetrahedron3D.volume = 1 / (6 * Real.sqrt 2) := by
  rw [regularTetrahedron3D_eq_map_kuhnSimplex_one, volume_map_affineMap,
    affineMapOfLinear_linear, det_regularTetLinearEquiv, volume_kuhnSimplex,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))]
  norm_num [Nat.factorial]
@[simp] theorem simplexFatness_regularTetrahedron3D :
    simplexFatness regularTetrahedron3D = 1 / (6 * Real.sqrt 2) := by simp [simplexFatness_def]

/-- The image of a unit-cube Kuhn simplex $T_\sigma$ ($\sigma \in S_3$) under
`regularTetLinearEquiv`. -/
def regularTetKuhnImage (σ : Equiv.Perm (Fin 3)) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  (kuhnSimplex σ).map (affineMapOfLinear 0 regularTetLinearEquiv.toLinearEquiv.toLinearMap)
    (affineMapOfLinear_injective 0 regularTetLinearEquiv.injective)
@[simp, grind =] theorem regularTetKuhnImage_points (σ : Equiv.Perm (Fin 3)) (i : Fin 4) :
    (regularTetKuhnImage σ).points i = regularTetLinearEquiv (kuhnVertex σ i) := by
  simp [regularTetKuhnImage]
@[simp] theorem volume_regularTetKuhnImage (σ : Equiv.Perm (Fin 3)) :
    (regularTetKuhnImage σ).volume = 1 / (6 * Real.sqrt 2) := by
  rw [regularTetKuhnImage, volume_map_affineMap, affineMapOfLinear_linear,
    det_regularTetLinearEquiv, volume_kuhnSimplex,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))]
  norm_num [Nat.factorial]
private lemma kuhnVertex_sub_eq_zero_or_one_of_le (σ : Equiv.Perm (Fin 3))
    {i j : Fin 4} (hji : j ≤ i) (k : Fin 3) :
    kuhnVertex σ i k - kuhnVertex σ j k = 0 ∨ kuhnVertex σ i k - kuhnVertex σ j k = 1 := by
  rw [kuhnVertex_apply, kuhnVertex_apply]
  by_cases hj : (σ.symm k).1 < j.1
  · simp [hj, lt_of_lt_of_le hj hji]
  · by_cases hi : (σ.symm k).1 < i.1 <;> simp [hi, hj]
private lemma dist_regularTetKuhnImage_le_sqrt_two (σ : Equiv.Perm (Fin 3)) (i j : Fin 4) :
    dist ((regularTetKuhnImage σ).points i) ((regularTetKuhnImage σ).points j) ≤ Real.sqrt 2 := by
  wlog hji : j ≤ i generalizing i j
  · rw [dist_comm]; exact this j i (le_of_not_ge hji)
  rw [regularTetKuhnImage_points, regularTetKuhnImage_points, dist_eq_norm, ← map_sub,
    norm_regularTetLinearEquiv]
  apply Real.sqrt_le_sqrt
  change ((kuhnVertex σ i 0 - kuhnVertex σ j 0) -
        1 / 2 * (kuhnVertex σ i 1 - kuhnVertex σ j 1)) ^ 2 +
      3 * (1 / 2 * (kuhnVertex σ i 1 - kuhnVertex σ j 1) -
        1 / 3 * (kuhnVertex σ i 2 - kuhnVertex σ j 2)) ^ 2 +
      2 / 3 * (kuhnVertex σ i 2 - kuhnVertex σ j 2) ^ 2 ≤ 2
  rcases kuhnVertex_sub_eq_zero_or_one_of_le σ hji 0 with h0 | h0 <;>
    rcases kuhnVertex_sub_eq_zero_or_one_of_le σ hji 1 with h1 | h1 <;>
    rcases kuhnVertex_sub_eq_zero_or_one_of_le σ hji 2 with h2 | h2 <;>
    rw [h0, h1, h2] <;> norm_num

/-- Four of the six Kuhn simplices in the unit cube $[0, 1]^3$ contain either the vertex $e_2$ or
the vertex $e_1 + e_3$. -/
theorem card_perm_fin3_fatness_loss :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦
      σ 0 = 1 ∨ (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0))).card = 4 := by decide
private lemma kuhnVertex_fin3_one (σ : Equiv.Perm (Fin 3)) :
    kuhnVertex σ 1 = stdBasisVec (σ 0) := by
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, kuhnVertex_succ,
    Fin.castSucc_zero, kuhnVertex_zero, zero_add]
private lemma kuhnVertex_fin3_two (σ : Equiv.Perm (Fin 3)) :
    kuhnVertex σ 2 = stdBasisVec (σ 0) + stdBasisVec (σ 1) := by
  rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, kuhnVertex_succ,
    show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl, kuhnVertex_fin3_one]

/-- Any Kuhn simplex $T_\sigma$ in $[0, 1]^3$ containing either the vertex $e_2$ ($\sigma(0) = 1$)
or the vertex $e_1 + e_3$ ($\{\sigma(0), \sigma(1)\} = \{0, 2\}$) is mapped by $M \circ P$ to a
tetrahedron with longest edge length $\sqrt{2}$. -/
theorem longestEdgeLength_regularTetKuhnImage {σ : Equiv.Perm (Fin 3)}
    (hσ : σ 0 = 1 ∨ (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0)) :
    longestEdgeLength (regularTetKuhnImage σ) = Real.sqrt 2 := by
  apply le_antisymm
  · rw [longestEdgeLength_le_iff]; exact dist_regularTetKuhnImage_le_sqrt_two σ
  · have ⟨i, j, hdiff⟩ : ∃ i j : Fin 4,
        kuhnVertex σ i - kuhnVertex σ j = stdBasisVec 0 + stdBasisVec 2 := by
      rcases hσ with h1 | ⟨h0, h2⟩ | ⟨h2, h0⟩
      · refine ⟨3, 1, ?_⟩
        rw [show (3 : Fin 4) = Fin.last 3 from rfl, kuhnVertex_last,
          kuhnVertex_fin3_one, h1, Fin.sum_univ_three]; abel
      · refine ⟨2, 0, ?_⟩; rw [kuhnVertex_zero, sub_zero, kuhnVertex_fin3_two, h0, h2]
      · refine ⟨2, 0, ?_⟩; rw [kuhnVertex_zero, sub_zero, kuhnVertex_fin3_two, h2, h0, add_comm]
    have hdist : dist ((regularTetKuhnImage σ).points i) ((regularTetKuhnImage σ).points j) =
        Real.sqrt 2 := by
      rw [regularTetKuhnImage_points, regularTetKuhnImage_points, dist_eq_norm, ← map_sub,
        hdiff, norm_regularTetLinearEquiv_e0_add_e2]
    rw [← hdist]; exact dist_points_le_longestEdgeLength (regularTetKuhnImage σ) i j
private lemma one_div_six_sqrt_two_div_sqrt_two_cubed :
    (1 / (6 * Real.sqrt 2)) / (Real.sqrt 2) ^ 3 = 1 / 24 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpow : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc
      Real.sqrt 2 ^ 3 = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hsq]
  rw [hpow, div_div, show 6 * Real.sqrt 2 * (2 * Real.sqrt 2) = 12 * (Real.sqrt 2 * Real.sqrt 2)
    by ring, hsq]; norm_num

/-- For the four permutations $\sigma \in S_3$ with $\sigma(0) = 1$ or
$\{\sigma(0), \sigma(1)\} = \{0, 2\}$, the image of $T_\sigma$ under `regularTetLinearEquiv` has
fatness $1 / 24$. -/
theorem simplexFatness_regularTetKuhnImage {σ : Equiv.Perm (Fin 3)}
    (hσ : σ 0 = 1 ∨ (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0)) :
    simplexFatness (regularTetKuhnImage σ) = 1 / 24 := by
  rw [simplexFatness_def, volume_regularTetKuhnImage, longestEdgeLength_regularTetKuhnImage hσ,
    one_div_six_sqrt_two_div_sqrt_two_cubed]

/-- The fatness $1 / 24$ of the non-regular subsimplices in the Freudenthal–Kuhn subdivision is
strictly smaller than the fatness $1 / (6 \sqrt{2})$ of the regular tetrahedron. -/
theorem one_div_twenty_four_lt_simplexFatness_regularTetrahedron3D :
    (1 / 24 : ℝ) < simplexFatness regularTetrahedron3D := by
  rw [simplexFatness_regularTetrahedron3D]
  have hsqrt : Real.sqrt 2 < 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < 6 * Real.sqrt 2 := by
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2); linarith
  exact one_div_lt_one_div_of_lt hpos (by linarith)
private lemma norm_add_sub_sq_of_inner (u v w : EuclideanSpace ℝ (Fin 3)) :
    ‖u + w - v‖ ^ 2 =
      ‖u‖ ^ 2 + ‖w‖ ^ 2 - ‖v‖ ^ 2 + ‖u - v‖ ^ 2 + ‖w - v‖ ^ 2 - ‖u - w‖ ^ 2 := by
  have h1 : ‖u + w - v‖ ^ 2 = ‖(u - v) + w‖ ^ 2 := by congr 1; abel_nf
  rw [h1, norm_add_sq_real, norm_sub_sq_real u w, norm_sub_sq_real w v,
    inner_sub_left, real_inner_comm v w]; ring
private lemma norm_opposite_midpoint_vec_regTet (ρ : Equiv.Perm (Fin 4)) :
    ‖(regTetVertex (ρ 1) + regTetVertex (ρ 3)) -
      (regTetVertex (ρ 0) + regTetVertex (ρ 2))‖ = Real.sqrt 2 := by
  let u := regTetVertex (ρ 1) - regTetVertex (ρ 0)
  let v := regTetVertex (ρ 2) - regTetVertex (ρ 0)
  let w := regTetVertex (ρ 3) - regTetVertex (ρ 0)
  have heq : (regTetVertex (ρ 1) + regTetVertex (ρ 3)) -
      (regTetVertex (ρ 0) + regTetVertex (ρ 2)) = u + w - v := by dsimp [u, v, w]; abel
  have hd (a b : Fin 4) (hab : a ≠ b) : ‖regTetVertex (ρ a) - regTetVertex (ρ b)‖ = 1 := by
    rw [← dist_eq_norm]; exact dist_regTetVertex_of_ne (ρ.injective.ne hab)
  have h12 : u - v = regTetVertex (ρ 1) - regTetVertex (ρ 2) := by dsimp [u, v]; abel
  have h32 : w - v = regTetVertex (ρ 3) - regTetVertex (ρ 2) := by dsimp [v, w]; abel
  have h13 : u - w = regTetVertex (ρ 1) - regTetVertex (ρ 3) := by dsimp [u, w]; abel
  rw [heq, ← Real.sqrt_sq (norm_nonneg _), norm_add_sub_sq_of_inner, h12, h32, h13,
    hd 1 0 (by decide), hd 2 0 (by decide), hd 3 0 (by decide),
    hd 1 2 (by decide), hd 3 2 (by decide), hd 1 3 (by decide)]; norm_num
private def witnessIndexPair : Fin 4 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (1, 2) | 3 => (1, 3)
private lemma fkSimplex_witness_point_eq_add_kuhnVertex
    (σ : Equiv.Perm (Fin 3)) (i : Fin 4) :
    intLatticeVec (fun j : Fin 3 ↦ if j = σ 0 then (1 : ℤ) else 0) +
      kuhnVertex (σ * Equiv.swap 0 1) i =
    kuhnVertex σ (witnessIndexPair i).1 + kuhnVertex σ (witnessIndexPair i).2 := by
  ext k; obtain ⟨m, rfl⟩ : ∃ m : Fin 3, σ m = k := ⟨σ.symm k, σ.apply_symm_apply k⟩
  have hsymm : (σ * Equiv.swap 0 1).symm (σ m) = Equiv.swap 0 1 m := by
    change (Equiv.swap 0 1).symm (σ.symm (σ m)) = _; simp
  change (intLatticeVec (fun j : Fin 3 ↦ if j = σ 0 then (1 : ℤ) else 0)) (σ m) +
      kuhnVertex (σ * Equiv.swap 0 1) i (σ m) =
    kuhnVertex σ (witnessIndexPair i).1 (σ m) + kuhnVertex σ (witnessIndexPair i).2 (σ m)
  rw [intLatticeVec_apply, kuhnVertex_apply, kuhnVertex_apply, kuhnVertex_apply,
    hsymm, σ.symm_apply_apply]
  simp only [σ.injective.eq_iff]
  fin_cases i <;> fin_cases m <;> simp [witnessIndexPair, Equiv.swap_apply_def]

/-- For any $\sigma \in S_3$ and any subdivision factor $k \ge 2$, the subsimplex
$\frac{1}{k}(e_{\sigma(0)} + T_{\sigma \circ (0\,1)})$ belongs to the factor-$k$ Freudenthal–Kuhn
subdivision of $T_\sigma$. -/
theorem isFKSubdivisionSimplex_witness_kuhnSimplex {k : ℕ} (hk2 : 2 ≤ k)
    (σ : Equiv.Perm (Fin 3)) :
    IsFKSubdivisionSimplex k (by omega) (kuhnSimplex σ)
      (fkSubSimplex k (by omega) (fun j : Fin 3 ↦ if j = σ 0 then (1 : ℤ) else 0)
        (σ * Equiv.swap 0 1)) := by
  refine ⟨fun j : Fin 3 ↦ if j = σ 0 then (1 : ℤ) else 0, σ * Equiv.swap 0 1, rfl, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hmem := two_point_combination_mem_closedInterior hk2 (kuhnSimplex σ)
    (witnessIndexPair i).1 (witnessIndexPair i).2
  convert hmem using 1
  rw [fkSubSimplex_points, fkSimplex_witness_point_eq_add_kuhnVertex, kuhnSimplex_points,
    kuhnSimplex_points, kuhnSimplex_points, kuhnVertex_zero, smul_zero, zero_add]
private lemma norm_sub_regTetVertex_le_sqrt_two (a b : Fin 4) :
    ‖regTetVertex a - regTetVertex b‖ ≤ Real.sqrt 2 := by
  rw [← dist_eq_norm]
  by_cases hab : a = b
  · subst hab; rw [dist_self]; positivity
  · rw [dist_regTetVertex_of_ne hab, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
private lemma norm_sub_witness_regTetVertex_le (ρ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    ‖(regTetVertex (ρ (witnessIndexPair i).1) + regTetVertex (ρ (witnessIndexPair i).2)) -
      (regTetVertex (ρ (witnessIndexPair j).1) + regTetVertex (ρ (witnessIndexPair j).2))‖ ≤
      Real.sqrt 2 := by
  fin_cases i <;> fin_cases j <;> simp only [witnessIndexPair]
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 0) (ρ 0) using 2; abel
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 1) (ρ 2) using 2; abel
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 0) (ρ 2) using 2; abel
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 0) (ρ 3) using 2; abel
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 2) (ρ 1) using 2; abel
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 0) (ρ 0) using 2; abel
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 0) (ρ 1) using 2; abel
  · rw [← norm_neg, neg_sub, norm_opposite_midpoint_vec_regTet ρ]
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 2) (ρ 0) using 2; abel
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 1) (ρ 0) using 2; abel
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 0) (ρ 0) using 2; abel
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 2) (ρ 3) using 2; abel
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 3) (ρ 0) using 2; abel
  · rw [norm_opposite_midpoint_vec_regTet ρ]
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 3) (ρ 2) using 2; abel
  · convert norm_sub_regTetVertex_le_sqrt_two (ρ 0) (ρ 0) using 2; abel

/-- For any permutation $\sigma \in S_3$, any vertex permutation $\rho \in S_4$, any affine
transformation $f : \mathbb{R}^3 \to \mathbb{R}^3$ mapping the Kuhn simplex $T_\sigma$ onto the
regular tetrahedron $\Delta$ ($f(v_i) = \Delta_{\rho(i)}$), and any subdivision factor $k \ge 2$,
there exists a subsimplex $S$ in the factor-$k$ Freudenthal–Kuhn subdivision of $T_\sigma$ whose
image $T = f(S)$ in the induced subdivision of $\Delta$ satisfies $T \subseteq \Delta$ and has
fatness $\mathrm{fatness}(T) = 1/24 < 1/(6\sqrt{2}) = \mathrm{fatness}(\Delta)$. -/
theorem exists_subsimplex_fatness_lt_regularTetrahedron3D
    (σ : Equiv.Perm (Fin 3)) (ρ : Equiv.Perm (Fin 4))
    (f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hf_inj : Function.Injective f)
    (hf : ∀ i : Fin 4, f ((kuhnSimplex σ).points i) = regularTetrahedron3D.points (ρ i))
    {k : ℕ} (hk2 : 2 ≤ k) :
    ∃ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3,
      IsFKSubdivisionSimplex k (by omega) (kuhnSimplex σ) S ∧
      (S.map f hf_inj).closedInterior ⊆ regularTetrahedron3D.closedInterior ∧
      (S.map f hf_inj).volume = regularTetrahedron3D.volume / (k : ℝ) ^ 3 ∧
      longestEdgeLength (S.map f hf_inj) = Real.sqrt 2 / (k : ℝ) ∧
      simplexFatness (S.map f hf_inj) = 1 / 24 ∧
      simplexFatness (S.map f hf_inj) < simplexFatness regularTetrahedron3D := by
  have hk : 0 < k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let S := fkSubSimplex k hk (fun j : Fin 3 ↦ if j = σ 0 then 1 else 0) (σ * Equiv.swap 0 1)
  let T := S.map f hf_inj
  have hf_map : (kuhnSimplex σ).map f hf_inj = regularTetrahedron3D.reindex ρ.symm := by
    apply Affine.Simplex.ext; intro i; simpa using hf i
  have hsub : T.closedInterior ⊆ regularTetrahedron3D.closedInterior := by
    rw [Affine.Simplex.closedInterior_map S hf_inj]
    have hK_eq : f '' (kuhnSimplex σ).closedInterior = regularTetrahedron3D.closedInterior := by
      rw [← Affine.Simplex.closedInterior_map (kuhnSimplex σ) hf_inj, hf_map,
        Affine.Simplex.closedInterior_reindex]
    rw [← hK_eq]
    exact Set.image_mono (isFKSubdivisionSimplex_witness_kuhnSimplex hk2 σ).closedInterior_subset
  have hvolT : T.volume = regularTetrahedron3D.volume / (k : ℝ) ^ 3 := by
    have h1 := congrArg Affine.Simplex.volume hf_map
    rw [volume_map_affineMap, volume_kuhnSimplex, Affine.Simplex.volume_reindex] at h1
    change (S.map f hf_inj).volume = _
    rw [volume_map_affineMap, volume_fkSubSimplex, ← h1, mul_div_assoc]
  have hf0 : f 0 = regTetVertex (ρ 0) := by simpa using hf 0
  have hflin : ∀ i : Fin 4, f.linear (kuhnVertex σ i) =
      regTetVertex (ρ i) - regTetVertex (ρ 0) := fun i ↦ by
    have h := f.map_vadd 0 (kuhnVertex σ i)
    rw [vadd_eq_add, add_zero, vadd_eq_add, hf0, show f (kuhnVertex σ i) = regTetVertex (ρ i)
      from hf i] at h
    exact eq_sub_of_add_eq h.symm
  have hT_sub : ∀ i j : Fin 4, T.points i - T.points j =
      (k : ℝ)⁻¹ •
        ((regTetVertex (ρ (witnessIndexPair i).1) + regTetVertex (ρ (witnessIndexPair i).2)) -
          (regTetVertex (ρ (witnessIndexPair j).1) + regTetVertex (ρ (witnessIndexPair j).2))) := by
    intro i j
    have hpt (m : Fin 4) : T.points m =
        regTetVertex (ρ 0) + (k : ℝ)⁻¹ •
          ((regTetVertex (ρ (witnessIndexPair m).1) - regTetVertex (ρ 0)) +
            (regTetVertex (ρ (witnessIndexPair m).2) - regTetVertex (ρ 0))) := by
      change f (S.points m) = _
      have h := f.map_vadd 0 (S.points m)
      rw [vadd_eq_add, add_zero, vadd_eq_add, hf0] at h
      rw [h, add_comm _ (regTetVertex (ρ 0))]; congr 1; dsimp [S]
      rw [fkSubSimplex_points, fkSimplex_witness_point_eq_add_kuhnVertex,
        map_smul, map_add, hflin, hflin]
    rw [hpt i, hpt j, add_sub_add_left_eq_sub, ← smul_sub]; congr 1; abel
  have hdist_31 : dist (T.points 3) (T.points 1) = Real.sqrt 2 / (k : ℝ) := by
    rw [dist_eq_norm, hT_sub 3 1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le),
      div_eq_inv_mul]; congr 1; exact norm_opposite_midpoint_vec_regTet ρ
  have hedgeT : longestEdgeLength T = Real.sqrt 2 / (k : ℝ) := by
    apply le_antisymm
    · rw [longestEdgeLength_le_iff]; intro i j
      rw [dist_eq_norm, hT_sub i j, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le),
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_sub_witness_regTetVertex_le ρ i j)
        (inv_nonneg.mpr hk_pos.le)
    · rw [← hdist_31]; exact dist_points_le_longestEdgeLength T 3 1
  have hfatT : simplexFatness T = 1 / 24 := by
    rw [simplexFatness_def, hvolT, volume_regularTetrahedron3D, hedgeT, div_pow,
      div_div_div_cancel_right₀ (pow_ne_zero 3 hk_pos.ne'),
      one_div_six_sqrt_two_div_sqrt_two_cubed]
  refine ⟨S, isFKSubdivisionSimplex_witness_kuhnSimplex hk2 σ, hsub, hvolT, hedgeT, hfatT, ?_⟩
  rw [hfatT]; exact one_div_twenty_four_lt_simplexFatness_regularTetrahedron3D

end RegularTetrahedron3D
end Papers.arxiv_2607_06801
