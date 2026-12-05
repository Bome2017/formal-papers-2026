module

/- Source paper attribution (adapted work):
Title: Validating Hexahedra through their Boundaries
Authors: Paul Zhang
Source: arXiv:2609.19926 (v1), https://arxiv.org/abs/2609.19926v1
Copyright: Copyright (c) 2026 Paul Zhang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-!
# Preliminaries for Trilinear Hexahedra and Planar Coordinate Slices

This module formalizes the geometric and analytic preliminaries for trilinear hexahedral finite
elements $F : [0, 1]^3 \to \mathbb{R}^3$, the 3D column determinant and cross product, the
counterexample to non-strict boundary positivity, and the two sub-lemmas governing planar
coordinate slices and singular Jacobian critical points.

## Main declarations

* `Papers.arxiv_2609_19926.vec3`, `updateCoord`, `unitCube`, `coordSquare`,
  `coordSquarePerimeter`, `IsPlanarSet`: 3D coordinates, $Q = [0, 1]^3$, coordinate squares,
  perimeters, and planar image sets.
* `Papers.arxiv_2609_19926.det3`, `cross3`: 3D column determinant and cross product.
* `Papers.arxiv_2609_19926.IsTrilinearHexMap`, `partialVec`, `mixedPartialVec`,
  `jacobianMatrix3D`, `jacobianDet`, `partialJacDet`, `cycleCoords`, `hexahedronElement`,
  `IsValidHexahedron`: trilinear maps, partial derivatives, Jacobian determinant, cyclic
  permutations, and element validity.
* `Papers.arxiv_2609_19926.nonStrictCounterexampleMap`,
  `exists_nonneg_frontier_neg_interior`: trilinear map with $J \ge 0$ on $\partial Q$ and
  $J(1/2, 1/2, 1/2) = -1/4 < 0$.
* `Papers.arxiv_2609_19926.jacobianDet_pos_on_coordSquare_of_isPlanarSet`,
  `partialJacDet_zero_eq_neg_two_mul`, `exists_planar_coordSquare_of_jacobianDet_eq_zero`,
  `exists_planar_coordSquare_of_mem_interior`: Sub-lemma 1a,
  $\partial_x J(p) = -2\alpha\beta\kappa$, and Sub-lemma 1b.

## Source correspondence

* `\label{sec:preliminaries}`,
  `\label{web-equation-03}`: `unitCube`, `IsTrilinearHexMap`, `partialVec`, `jacobianMatrix3D`,
  `jacobianDet`, `hexahedronElement`, `IsValidHexahedron`.
* `\label{sec:non-strict-counterexample}`, `\label{eq:non-strict-center}`:
  `nonStrictCounterexampleMap`, `isTrilinearHexMap_nonStrictCounterexampleMap`,
  `jacobianDet_nonStrictCounterexampleMap`, `jacobianDet_nonStrictCounterexampleMap_x_zero`,
  `jacobianDet_nonStrictCounterexampleMap_x_one`,
  `jacobianDet_nonStrictCounterexampleMap_nonneg_on_frontier`,
  `jacobianDet_nonStrictCounterexampleMap_center`, `exists_nonneg_frontier_neg_interior`.
* `\label{lemma-1a}`, `\label{planar-slice-factorization}`:
  `jacobianDet_pos_on_coordSquare_of_isPlanarSet`.
* `\label{lemma-1b}`, `\label{beta-determinant-expansion}`:
  `partialJacDet_zero`, `partialJacDet_one`, `partialJacDet_two`,
  `det3_zero_two_mixed_eq_mul`, `det3_one_zero_mixed_eq_mul`,
  `partialJacDet_zero_eq_neg_two_mul`, `exists_planar_coordSquare_of_jacobianDet_eq_zero`,
  `exists_planar_coordSquare_of_mem_interior`.

## Formalization Notes

None.
-/
@[expose] public section

namespace Papers.arxiv_2609_19926

open InnerProductSpace Matrix Module Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Reference Cube, Coordinate Squares, and Affine Planes -/
/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from its three coordinates `(x, y, z)`. -/
noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]
lemma vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := rfl
@[simp, grind =] lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp, grind =] lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp, grind =] lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl
/-- Coordinatewise extensionality in `EuclideanSpace ℝ (Fin 3)`. -/
lemma ext_vec3 {p q : EuclideanSpace ℝ (Fin 3)} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 ∧ p 2 = q 2 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩
@[simp, grind =] lemma eta_vec3 (p : EuclideanSpace ℝ (Fin 3)) : vec3 (p 0) (p 1) (p 2) = p := by
  rw [ext_vec3]; simp
private lemma inner_eq_sum_three (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
private lemma continuous_vec3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x ↦ vec3 (f x) (g x) (h x)) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
    fin_cases i <;> [simpa using hf; simpa using hg; simpa using hh]
/-- Replace the `i`-th coordinate of `p : EuclideanSpace ℝ (Fin 3)` with `t`. -/
noncomputable def updateCoord (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Function.update p.ofLp i t)
lemma updateCoord_def (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    updateCoord p i t = WithLp.toLp 2 (Function.update p.ofLp i t) := rfl
@[simp, grind =] lemma updateCoord_same (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    updateCoord p i t i = t := by simp [updateCoord_def]
@[simp, grind =] lemma updateCoord_ne (p : EuclideanSpace ℝ (Fin 3)) {i j : Fin 3} (t : ℝ)
    (h : j ≠ i) : updateCoord p i t j = p j := by simp [updateCoord_def, h]
@[simp, grind =] lemma updateCoord_self (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    updateCoord p i (p i) = p := by ext j; by_cases h : j = i <;> [subst h; skip] <;> simp [*]
/-- Updating coordinate `i` to `t` shifts `p` along the `i`-th standard basis vector. -/
lemma updateCoord_eq_add_smul_single (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    updateCoord p i t = p + (t - p i) • EuclideanSpace.single i 1 := by
  ext j; by_cases h : j = i <;> [subst h; skip] <;> simp [*]
/-- Derivative of the coordinate-line parameterization `t ↦ updateCoord p i t`. -/
lemma hasDerivAt_updateCoord (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    HasDerivAt (updateCoord p i) (EuclideanSpace.single i 1) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ p + (s - p i) • EuclideanSpace.single i (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single i 1) t := by
    simpa using (((hasDerivAt_id t).sub_const (p i)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add p
  rw [one_smul] at h2
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (updateCoord_eq_add_smul_single p i))
/-- The unit reference cube $Q = [0, 1]^3 \subset \mathbb{R}^3$. -/
def unitCube : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ i : Fin 3, p i ∈ Icc 0 1}
lemma unitCube_def : unitCube = {p : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, p i ∈ Icc 0 1} := rfl
@[simp, grind =] lemma mem_unitCube_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ unitCube ↔ ∀ i : Fin 3, p i ∈ Icc 0 1 := Iff.rfl
/-- The reference cube $Q = [0, 1]^3$ is closed. -/
lemma isClosed_unitCube : IsClosed unitCube := by
  rw [show unitCube = ⋂ i : Fin 3, (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) ⁻¹' Icc 0 1 by
    ext p; simp [unitCube_def]]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
/-- The reference cube $Q = [0, 1]^3$ is compact. -/
lemma isCompact_unitCube : IsCompact unitCube := by
  rw [show unitCube = (EuclideanSpace.equiv (Fin 3) ℝ).symm ''
      (univ.pi fun _ : Fin 3 ↦ Icc (0 : ℝ) 1) by
    ext p; exact ⟨fun hp ↦ ⟨EuclideanSpace.equiv (Fin 3) ℝ p, fun i _ ↦ hp i,
      (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply p⟩, fun ⟨_, hq, h⟩ i ↦ h ▸ hq i trivial⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
/-- The reference cube $Q = [0, 1]^3$ is convex. -/
lemma convex_unitCube : Convex ℝ unitCube :=
  fun _ hp _ hq _ _ ha hb hab i ↦ convex_Icc (0 : ℝ) 1 (hp i) (hq i) ha hb hab
/-- The reference cube $Q = [0, 1]^3$ is nonempty. -/
lemma unitCube_nonempty : unitCube.Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
/-- The reference cube $Q = [0, 1]^3$ is connected. -/
lemma isConnected_unitCube : IsConnected unitCube :=
  (convex_unitCube.isPathConnected unitCube_nonempty).isConnected
/-- The interior of $Q = [0, 1]^3$ is the open cube $(0, 1)^3$. -/
lemma interior_unitCube_eq :
    interior unitCube = {p : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, p i ∈ Ioo 0 1} := by
  have heq : unitCube = (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹'
      (univ.pi fun _ : Fin 3 ↦ Icc (0 : ℝ) 1) := by
    ext p; simp only [mem_unitCube_iff, mem_preimage, mem_univ_pi, mem_Icc]; rfl
  rw [heq, ← (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.preimage_interior,
    interior_pi_set finite_univ]
  ext p; simp only [mem_preimage, mem_univ_pi, interior_Icc, mem_Ioo]; rfl
@[simp] lemma mem_interior_unitCube_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ interior unitCube ↔ ∀ i : Fin 3, p i ∈ Ioo 0 1 := by rw [interior_unitCube_eq]; rfl
/-- The boundary $\partial Q$ consists of points in $Q$ with some coordinate in $\{0, 1\}$. -/
lemma mem_frontier_unitCube_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ frontier unitCube ↔ p ∈ unitCube ∧ ∃ i : Fin 3, p i = 0 ∨ p i = 1 := by
  rw [frontier, isClosed_unitCube.closure_eq, mem_sdiff, mem_interior_unitCube_iff,
    mem_unitCube_iff]
  refine ⟨fun ⟨hp, hnot⟩ ↦ ⟨hp, ?_⟩, ?_⟩
  · push Not at hnot; obtain ⟨i, hi⟩ := hnot; rw [mem_Ioo, not_and] at hi
    rcases hp i with ⟨h0, h1⟩
    by_cases h0' : p i = 0
    · exact ⟨i, Or.inl h0'⟩
    · exact ⟨i, Or.inr (le_antisymm h1 (not_lt.mp (hi (lt_of_le_of_ne h0 (Ne.symm h0')))))⟩
  · rintro ⟨hp, i, hi0 | hi1⟩ <;> exact ⟨hp, fun hint ↦ by linarith [(hint i).1, (hint i).2]⟩
/-- The boundary $\partial Q$ is a subset of the closed cube $Q$. -/
lemma frontier_unitCube_subset_unitCube : frontier unitCube ⊆ unitCube :=
  fun _ hp ↦ (mem_frontier_unitCube_iff.mp hp).1
/-- The boundary $\partial Q$ is compact. -/
lemma isCompact_frontier_unitCube : IsCompact (frontier unitCube) :=
  isCompact_unitCube.of_isClosed_subset isClosed_frontier frontier_unitCube_subset_unitCube
/-- The boundary $\partial Q$ is nonempty. -/
lemma frontier_unitCube_nonempty : (frontier unitCube).Nonempty :=
  ⟨0, mem_frontier_unitCube_iff.mpr ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, 0, Or.inl rfl⟩⟩
/-- Coordinate square in $Q$ obtained by fixing coordinate `i` to `t`. -/
def coordSquare (i : Fin 3) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {p ∈ unitCube | p i = t}
lemma coordSquare_def (i : Fin 3) (t : ℝ) : coordSquare i t = {p ∈ unitCube | p i = t} := rfl
@[simp, grind =] lemma mem_coordSquare_iff {i : Fin 3} {t : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ coordSquare i t ↔ p ∈ unitCube ∧ p i = t := Iff.rfl
/-- Every coordinate square is contained in the reference cube $Q$. -/
lemma coordSquare_subset_unitCube (i : Fin 3) (t : ℝ) : coordSquare i t ⊆ unitCube :=
  fun _ hp ↦ hp.1
/-- Perimeter of `coordSquare i t`, where another coordinate equals `0` or `1`. -/
def coordSquarePerimeter (i : Fin 3) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p ∈ coordSquare i t | ∃ j : Fin 3, j ≠ i ∧ (p j = 0 ∨ p j = 1)}
lemma coordSquarePerimeter_def (i : Fin 3) (t : ℝ) :
    coordSquarePerimeter i t =
      {p ∈ coordSquare i t | ∃ j : Fin 3, j ≠ i ∧ (p j = 0 ∨ p j = 1)} := rfl
@[simp, grind =] lemma mem_coordSquarePerimeter_iff {i : Fin 3} {t : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ coordSquarePerimeter i t ↔
      p ∈ coordSquare i t ∧ ∃ j : Fin 3, j ≠ i ∧ (p j = 0 ∨ p j = 1) := Iff.rfl
/-- The perimeter of a coordinate square is contained in the coordinate square itself. -/
lemma coordSquarePerimeter_subset_coordSquare (i : Fin 3) (t : ℝ) :
    coordSquarePerimeter i t ⊆ coordSquare i t := fun _ hp ↦ hp.1
/-- The perimeter of any coordinate square lies in the boundary $\partial Q$ of the unit cube. -/
lemma coordSquarePerimeter_subset_frontier_unitCube (i : Fin 3) (t : ℝ) :
    coordSquarePerimeter i t ⊆ frontier unitCube :=
  fun _ ⟨⟨hp, _⟩, j, _, hj⟩ ↦ mem_frontier_unitCube_iff.mpr ⟨hp, j, hj⟩
/-- Cyclic coordinate permutation `(x, y, z) ↦ (y, z, x)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cycleCoords (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (p 1) (p 2) (p 0)
lemma cycleCoords_def (p : EuclideanSpace ℝ (Fin 3)) : cycleCoords p = vec3 (p 1) (p 2) (p 0) := rfl
@[simp, grind =] lemma cycleCoords_zero (p : EuclideanSpace ℝ (Fin 3)) :
    cycleCoords p 0 = p 1 := rfl
@[simp, grind =] lemma cycleCoords_one (p : EuclideanSpace ℝ (Fin 3)) :
    cycleCoords p 1 = p 2 := rfl
@[simp, grind =] lemma cycleCoords_two (p : EuclideanSpace ℝ (Fin 3)) :
    cycleCoords p 2 = p 0 := rfl

private noncomputable def uncycleCoords (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := vec3 (p 2) (p 0) (p 1)
private lemma cycleCoords_uncycleCoords (p : EuclideanSpace ℝ (Fin 3)) :
    cycleCoords (uncycleCoords p) = p := by rw [ext_vec3]; simp [uncycleCoords]
lemma continuous_cycleCoords : Continuous cycleCoords :=
  continuous_vec3 (PiLp.continuous_apply 2 _ 1) (PiLp.continuous_apply 2 _ 2)
    (PiLp.continuous_apply 2 _ 0)
@[grind =] lemma cycleCoords_mem_unitCube_iff {p : EuclideanSpace ℝ (Fin 3)} :
    cycleCoords p ∈ unitCube ↔ p ∈ unitCube :=
  ⟨fun h i ↦ by fin_cases i <;> [exact h 2; exact h 0; exact h 1],
    fun h i ↦ by fin_cases i <;> [exact h 1; exact h 2; exact h 0]⟩
private lemma uncycleCoords_mem_unitCube_iff {p : EuclideanSpace ℝ (Fin 3)} :
    uncycleCoords p ∈ unitCube ↔ p ∈ unitCube := by
  rw [← cycleCoords_mem_unitCube_iff, cycleCoords_uncycleCoords]
private lemma image_cycleCoords_coordSquare_zero (t : ℝ) :
    cycleCoords '' coordSquare 0 t = coordSquare 2 t := by
  ext p; exact ⟨fun ⟨_, ⟨hq, ht⟩, h⟩ ↦ h ▸ ⟨cycleCoords_mem_unitCube_iff.mpr hq, ht⟩,
    fun ⟨hp, ht⟩ ↦ ⟨uncycleCoords p, ⟨uncycleCoords_mem_unitCube_iff.mpr hp, ht⟩,
      cycleCoords_uncycleCoords p⟩⟩
private lemma image_cycleCoords_coordSquare_two (t : ℝ) :
    cycleCoords '' coordSquare 2 t = coordSquare 1 t := by
  ext p; exact ⟨fun ⟨_, ⟨hq, ht⟩, h⟩ ↦ h ▸ ⟨cycleCoords_mem_unitCube_iff.mpr hq, ht⟩,
    fun ⟨hp, ht⟩ ↦ ⟨uncycleCoords p, ⟨uncycleCoords_mem_unitCube_iff.mpr hp, ht⟩,
      cycleCoords_uncycleCoords p⟩⟩
private lemma image_cycleCoords_coordSquarePerimeter_zero (t : ℝ) :
    cycleCoords '' coordSquarePerimeter 0 t = coordSquarePerimeter 2 t := by
  ext p; refine ⟨?_, ?_⟩
  · rintro ⟨q, ⟨⟨hq, rfl⟩, j, hj, hqj⟩, rfl⟩
    refine ⟨⟨cycleCoords_mem_unitCube_iff.mpr hq, rfl⟩, ?_⟩
    fin_cases j <;> [exact absurd rfl hj; exact ⟨0, by decide, hqj⟩; exact ⟨1, by decide, hqj⟩]
  · rintro ⟨⟨hp, rfl⟩, j, hj, hpj⟩
    refine ⟨uncycleCoords p, ⟨⟨uncycleCoords_mem_unitCube_iff.mpr hp, rfl⟩, ?_⟩,
      cycleCoords_uncycleCoords p⟩
    fin_cases j <;> [exact ⟨1, by decide, hpj⟩; exact ⟨2, by decide, hpj⟩; exact absurd rfl hj]
private lemma image_cycleCoords_coordSquarePerimeter_two (t : ℝ) :
    cycleCoords '' coordSquarePerimeter 2 t = coordSquarePerimeter 1 t := by
  ext p; refine ⟨?_, ?_⟩
  · rintro ⟨q, ⟨⟨hq, rfl⟩, j, hj, hqj⟩, rfl⟩
    refine ⟨⟨cycleCoords_mem_unitCube_iff.mpr hq, rfl⟩, ?_⟩
    fin_cases j <;> [exact ⟨2, by decide, hqj⟩; exact ⟨0, by decide, hqj⟩; exact absurd rfl hj]
  · rintro ⟨⟨hp, rfl⟩, j, hj, hpj⟩
    refine ⟨uncycleCoords p, ⟨⟨uncycleCoords_mem_unitCube_iff.mpr hp, rfl⟩, ?_⟩,
      cycleCoords_uncycleCoords p⟩
    fin_cases j <;> [exact ⟨1, by decide, hpj⟩; exact absurd rfl hj; exact ⟨0, by decide, hpj⟩]
private lemma isConnected_coordSquarePerimeter_zero {t : ℝ} (ht : t ∈ Icc 0 1) :
    IsConnected (coordSquarePerimeter 0 t) := by
  let eB : Set (EuclideanSpace ℝ (Fin 3)) := (fun s : ℝ ↦ vec3 t s 0) '' Icc 0 1
  let eR : Set (EuclideanSpace ℝ (Fin 3)) := (fun s : ℝ ↦ vec3 t 1 s) '' Icc 0 1
  let eT : Set (EuclideanSpace ℝ (Fin 3)) := (fun s : ℝ ↦ vec3 t s 1) '' Icc 0 1
  let eL : Set (EuclideanSpace ℝ (Fin 3)) := (fun s : ℝ ↦ vec3 t 0 s) '' Icc 0 1
  have hcB : IsConnected eB := (isConnected_Icc zero_le_one).image _
    (continuous_vec3 continuous_const continuous_id continuous_const).continuousOn
  have hcR : IsConnected eR := (isConnected_Icc zero_le_one).image _
    (continuous_vec3 continuous_const continuous_const continuous_id).continuousOn
  have hcT : IsConnected eT := (isConnected_Icc zero_le_one).image _
    (continuous_vec3 continuous_const continuous_id continuous_const).continuousOn
  have hcL : IsConnected eL := (isConnected_Icc zero_le_one).image _
    (continuous_vec3 continuous_const continuous_const continuous_id).continuousOn
  have hBR : (eB ∩ eR).Nonempty :=
    ⟨vec3 t 1 0, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hBRT : ((eB ∪ eR) ∩ eT).Nonempty :=
    ⟨vec3 t 1 1, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  have hBRTL : ((eB ∪ eR ∪ eT) ∩ eL).Nonempty :=
    ⟨vec3 t 0 1, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  have hunion : IsConnected (eB ∪ eR ∪ eT ∪ eL) :=
    ((hcB.union hBR hcR).union hBRT hcT).union hBRTL hcL
  have heq : coordSquarePerimeter 0 t = eB ∪ eR ∪ eT ∪ eL := by
    ext p; refine ⟨?_, ?_⟩
    · rintro ⟨⟨hp, rfl⟩, j, hj, hpj⟩; fin_cases j
      · exact absurd rfl hj
      · rcases hpj with h0 | h1
        · exact Or.inr ⟨p 2, hp 2, by rw [ext_vec3]; exact ⟨rfl, h0.symm, rfl⟩⟩
        · exact Or.inl (Or.inl (Or.inr ⟨p 2, hp 2, by rw [ext_vec3]; exact ⟨rfl, h1.symm, rfl⟩⟩))
      · rcases hpj with h0 | h1
        · exact Or.inl (Or.inl (Or.inl ⟨p 1, hp 1, by rw [ext_vec3]; exact ⟨rfl, rfl, h0.symm⟩⟩))
        · exact Or.inl (Or.inr ⟨p 1, hp 1, by rw [ext_vec3]; exact ⟨rfl, rfl, h1.symm⟩⟩)
    · have h0_mem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      have h1_mem : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
      rintro (((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
      · exact ⟨⟨fun k ↦ by fin_cases k <;> assumption, rfl⟩, 2, by decide, Or.inl rfl⟩
      · exact ⟨⟨fun k ↦ by fin_cases k <;> assumption, rfl⟩, 1, by decide, Or.inr rfl⟩
      · exact ⟨⟨fun k ↦ by fin_cases k <;> assumption, rfl⟩, 2, by decide, Or.inr rfl⟩
      · exact ⟨⟨fun k ↦ by fin_cases k <;> assumption, rfl⟩, 1, by decide, Or.inl rfl⟩
  rwa [heq]
/-- For `t ∈ [0, 1]`, the perimeter of the coordinate square `coordSquare i t` is connected. -/
theorem isConnected_coordSquarePerimeter {i : Fin 3} {t : ℝ} (ht : t ∈ Icc 0 1) :
    IsConnected (coordSquarePerimeter i t) := by
  fin_cases i
  · exact isConnected_coordSquarePerimeter_zero ht
  · change IsConnected (coordSquarePerimeter 1 t)
    rw [← image_cycleCoords_coordSquarePerimeter_two t,
      ← image_cycleCoords_coordSquarePerimeter_zero t]
    exact ((isConnected_coordSquarePerimeter_zero ht).image _
      continuous_cycleCoords.continuousOn).image _ continuous_cycleCoords.continuousOn
  · change IsConnected (coordSquarePerimeter 2 t)
    rw [← image_cycleCoords_coordSquarePerimeter_zero t]
    exact (isConnected_coordSquarePerimeter_zero ht).image _ continuous_cycleCoords.continuousOn
/-- A subset $S \subset \mathbb{R}^3$ is planar if it is contained in a two-dimensional affine
plane in $\mathbb{R}^3$. -/
def IsPlanarSet (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
    (P : Set (EuclideanSpace ℝ (Fin 3))).Nonempty ∧ finrank ℝ P.direction = 2 ∧
      S ⊆ (P : Set (EuclideanSpace ℝ (Fin 3)))
lemma isPlanarSet_def (S : Set (EuclideanSpace ℝ (Fin 3))) :
    IsPlanarSet S ↔
      ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
        (P : Set (EuclideanSpace ℝ (Fin 3))).Nonempty ∧ finrank ℝ P.direction = 2 ∧
          S ⊆ (P : Set (EuclideanSpace ℝ (Fin 3))) := Iff.rfl
/-- A set $S \subset \mathbb{R}^3$ is contained in an affine plane if and only if there exist a
base point $p_0$ and a unit normal vector $n$ orthogonal to $y - p_0$ for all $y \in S$. -/
theorem isPlanarSet_iff_exists_unit_normal {S : Set (EuclideanSpace ℝ (Fin 3))} :
    IsPlanarSet S ↔
      ∃ p₀ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 ∧ ∀ y ∈ S, ⟪y - p₀, n⟫_ℝ = 0 := by
  constructor
  · rintro ⟨P, ⟨p₀, hp₀⟩, hdim, hSP⟩
    have hdim3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    have horth : finrank ℝ P.directionᗮ = 1 := by
      have hsum := P.direction.finrank_add_finrank_orthogonal; omega
    have hne : P.directionᗮ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at horth; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨p₀, ‖v‖⁻¹ • v, ?_, fun y hy ↦ ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    · have hv_orth : ⟪y - p₀, v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' P.direction v).mp hv_mem (y - p₀)
          (AffineSubspace.vsub_mem_direction (hSP hy) hp₀)
      rw [inner_smul_right, hv_orth, mul_zero]
  · rintro ⟨p₀, n, hn, hS⟩
    have hn_ne : n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn; norm_num at hn
    have _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ n)ᗮ
    refine ⟨AffineSubspace.mk' p₀ K, ⟨p₀, AffineSubspace.self_mem_mk' p₀ K⟩, ?_, fun y hy ↦ ?_⟩
    · rw [AffineSubspace.direction_mk']
      exact Submodule.finrank_orthogonal_span_singleton (n := 2) hn_ne
    · rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk',
        Submodule.mem_orthogonal_singleton_iff_inner_left]
      simpa [vsub_eq_sub] using hS y hy

/-! ### 2. 3D Column Determinant and Cross Product -/
/-- Determinant $\det([u \mid v \mid w])$ of the $3 \times 3$ matrix with columns $u, v, w$. -/
noncomputable def det3 (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Matrix.of fun r (c : Fin 3) ↦ match c with | 0 => u r | 1 => v r | 2 => w r).det
lemma det3_def (u v w : EuclideanSpace ℝ (Fin 3)) :
    det3 u v w =
      (Matrix.of fun r (c : Fin 3) ↦ match c with | 0 => u r | 1 => v r | 2 => w r).det := rfl
/-- Explicit polynomial formula for `det3` in terms of vector coordinates. -/
lemma det3_eq_coords (u v w : EuclideanSpace ℝ (Fin 3)) :
    det3 u v w = u 0 * (v 1 * w 2 - v 2 * w 1) + u 1 * (v 2 * w 0 - v 0 * w 2) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := by
  rw [det3_def, Matrix.det_fin_three]; simp only [Matrix.of_apply]; ring
lemma det3_swap_01 (u v w : EuclideanSpace ℝ (Fin 3)) : det3 v u w = -det3 u v w := by
  simp only [det3_eq_coords]; ring
lemma det3_swap_12 (u v w : EuclideanSpace ℝ (Fin 3)) : det3 u w v = -det3 u v w := by
  simp only [det3_eq_coords]; ring
lemma det3_swap_02 (u v w : EuclideanSpace ℝ (Fin 3)) : det3 w v u = -det3 u v w := by
  simp only [det3_eq_coords]; ring
lemma det3_cyclic (u v w : EuclideanSpace ℝ (Fin 3)) : det3 v w u = det3 u v w := by
  simp only [det3_eq_coords]; ring
lemma det3_add_left (u₁ u₂ v w : EuclideanSpace ℝ (Fin 3)) :
    det3 (u₁ + u₂) v w = det3 u₁ v w + det3 u₂ v w := by
  simp only [det3_eq_coords, PiLp.add_apply]; ring
lemma det3_add_mid (u v₁ v₂ w : EuclideanSpace ℝ (Fin 3)) :
    det3 u (v₁ + v₂) w = det3 u v₁ w + det3 u v₂ w := by
  simp only [det3_eq_coords, PiLp.add_apply]; ring
@[simp, grind =] lemma det3_smul_left (c : ℝ) (u v w : EuclideanSpace ℝ (Fin 3)) :
    det3 (c • u) v w = c * det3 u v w := by
  simp only [det3_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
@[simp, grind =] lemma det3_smul_mid (c : ℝ) (u v w : EuclideanSpace ℝ (Fin 3)) :
    det3 u (c • v) w = c * det3 u v w := by
  simp only [det3_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring
@[simp, grind =] lemma det3_zero_left (v w : EuclideanSpace ℝ (Fin 3)) : det3 0 v w = 0 := by
  simp [det3_eq_coords]
@[simp, grind =] lemma det3_zero_mid (u w : EuclideanSpace ℝ (Fin 3)) : det3 u 0 w = 0 := by
  simp [det3_eq_coords]
@[simp, grind =] lemma det3_zero_right (u v : EuclideanSpace ℝ (Fin 3)) : det3 u v 0 = 0 := by
  simp [det3_eq_coords]
@[simp, grind =] lemma det3_self_01 (u w : EuclideanSpace ℝ (Fin 3)) : det3 u u w = 0 := by
  simp only [det3_eq_coords]; ring
@[simp, grind =] lemma det3_self_02 (u v : EuclideanSpace ℝ (Fin 3)) : det3 u v u = 0 := by
  simp only [det3_eq_coords]; ring
/-- `det3 u v w` vanishes if and only if `u, v, w` are linearly dependent over `ℝ`. -/
theorem det3_eq_zero_iff_not_linearIndependent {u v w : EuclideanSpace ℝ (Fin 3)} :
    det3 u v w = 0 ↔ ¬ LinearIndependent ℝ ![u, v, w] := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r (c : Fin 3) ↦ match c with | 0 => u r | 1 => v r | 2 => w r
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  have hcol : (e.toLinearMap ∘ A.col) = ![u, v, w] := by
    ext c r; fin_cases c <;> simp [e, A]
  rw [det3_def, show LinearIndependent ℝ ![u, v, w] ↔ LinearIndependent ℝ A.col by
      rw [← hcol]; exact LinearMap.linearIndependent_iff e.toLinearMap e.ker,
    Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
/-- Cross product $u \times v$ in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)
lemma cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) := rfl
@[simp, grind =] lemma cross3_zero_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp, grind =] lemma cross3_one_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp, grind =] lemma cross3_two_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl
/-- Scalar triple product formula $\det([u \mid v \mid w]) = \langle u, v \times w \rangle$. -/
lemma det3_eq_inner_cross3 (u v w : EuclideanSpace ℝ (Fin 3)) :
    det3 u v w = ⟪u, cross3 v w⟫_ℝ := by
  rw [det3_eq_coords, inner_eq_sum_three]; simp [cross3_def]
@[simp, grind =] lemma cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  rw [ext_vec3]; simp only [cross3_zero_apply, cross3_one_apply, cross3_two_apply, PiLp.zero_apply]
  exact ⟨by ring, by ring, by ring⟩
lemma cross3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  rw [ext_vec3]; simp only [cross3_zero_apply, cross3_one_apply, cross3_two_apply, PiLp.add_apply]
  exact ⟨by ring, by ring, by ring⟩
lemma cross3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  rw [ext_vec3]; simp only [cross3_zero_apply, cross3_one_apply, cross3_two_apply, PiLp.add_apply]
  exact ⟨by ring, by ring, by ring⟩
@[simp, grind =] lemma cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by
  rw [ext_vec3]
  simp only [cross3_zero_apply, cross3_one_apply, cross3_two_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by ring, by ring, by ring⟩
@[simp, grind =] lemma cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by
  rw [ext_vec3]
  simp only [cross3_zero_apply, cross3_one_apply, cross3_two_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by ring, by ring, by ring⟩
/-- If `u` and `v` are both orthogonal to a unit vector `n`, then `cross3 u v` is parallel to `n`
with proportionality scalar `⟪cross3 u v, n⟫_ℝ`. -/
theorem cross3_eq_inner_smul_of_ortho {u v n : EuclideanSpace ℝ (Fin 3)}
    (hu : ⟪u, n⟫_ℝ = 0) (hv : ⟪v, n⟫_ℝ = 0) (hn : ‖n‖ = 1) :
    cross3 u v = ⟪cross3 u v, n⟫_ℝ • n := by
  rw [inner_eq_sum_three] at hu hv ⊢
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  rw [ext_vec3]
  simp only [cross3_zero_apply, cross3_one_apply, cross3_two_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by linear_combination (u 1 * v 2 - u 2 * v 1) * hn_sq.symm +
      (v 2 * n 1 - v 1 * n 2) * hu - (u 2 * n 1 - u 1 * n 2) * hv,
    by linear_combination (u 2 * v 0 - u 0 * v 2) * hn_sq.symm +
      (v 0 * n 2 - v 2 * n 0) * hu - (u 0 * n 2 - u 2 * n 0) * hv,
    by linear_combination (u 0 * v 1 - u 1 * v 0) * hn_sq.symm +
      (v 1 * n 0 - v 0 * n 1) * hu - (u 1 * n 0 - u 0 * n 1) * hv⟩
private lemma hasFDerivAt_det3_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v w : E → EuclideanSpace ℝ (Fin 3)}
    {u' v' w' : E →L[ℝ] EuclideanSpace ℝ (Fin 3)} {p h : E}
    (hu : HasFDerivAt u u' p) (hv : HasFDerivAt v v' p) (hw : HasFDerivAt w w' p) :
    fderiv ℝ (fun q ↦ det3 (u q) (v q) (w q)) p h =
      det3 (u' h) (v p) (w p) + det3 (u p) (v' h) (w p) + det3 (u p) (v p) (w' h) := by
  have cf : ∀ {f : E → EuclideanSpace ℝ (Fin 3)} {f' : E →L[ℝ] EuclideanSpace ℝ (Fin 3)},
      HasFDerivAt f f' p → ∀ i : Fin 3, HasFDerivAt (fun q ↦ f q i)
        ((EuclideanSpace.proj i).comp f') p :=
    fun hf i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hf
  have hsum := (((cf hu 0).fun_mul (((cf hv 1).fun_mul (cf hw 2)).fun_sub
      ((cf hv 2).fun_mul (cf hw 1)))).fun_add
    ((cf hu 1).fun_mul (((cf hv 2).fun_mul (cf hw 0)).fun_sub
      ((cf hv 0).fun_mul (cf hw 2))))).fun_add
    ((cf hu 2).fun_mul (((cf hv 0).fun_mul (cf hw 1)).fun_sub
      ((cf hv 1).fun_mul (cf hw 0))))
  rw [show (fun q ↦ det3 (u q) (v q) (w q)) = fun q ↦
      u q 0 * (v q 1 * w q 2 - v q 2 * w q 1) + u q 1 * (v q 2 * w q 0 - v q 0 * w q 2) +
        u q 2 * (v q 0 * w q 1 - v q 1 * w q 0) from
    funext fun q ↦ det3_eq_coords (u q) (v q) (w q), hsum.fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    EuclideanSpace.proj, PiLp.proj_apply, det3_eq_coords, smul_eq_mul]
  ring

/-! ### 3. Trilinear Hexahedral Maps and Jacobian Determinant -/
/-- A map $F : \mathbb{R}^3 \to \mathbb{R}^3$ is a trilinear hexahedral map if it is affine in
each reference coordinate $(x, y, z)$ separately when the other two coordinates are held fixed. -/
def IsTrilinearHexMap (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
    ∃ a b : EuclideanSpace ℝ (Fin 3), ∀ t : ℝ, F (updateCoord p i t) = a + t • b
lemma isTrilinearHexMap_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsTrilinearHexMap F =
      ∀ (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
        ∃ a b : EuclideanSpace ℝ (Fin 3), ∀ t : ℝ, F (updateCoord p i t) = a + t • b := rfl
@[simp, grind =] lemma isTrilinearHexMap_iff
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    IsTrilinearHexMap F ↔
      ∀ (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
        ∃ a b : EuclideanSpace ℝ (Fin 3), ∀ t : ℝ, F (updateCoord p i t) = a + t • b := Iff.rfl

private noncomputable def trilinearPoly
    (c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  c₀ + p 0 • c₁ + p 1 • c₂ + p 2 • c₃ + (p 0 * p 1) • c₁₂ + (p 0 * p 2) • c₁₃ +
    (p 1 * p 2) • c₂₃ + (p 0 * p 1 * p 2) • c₁₂₃
private lemma affine_interp_line {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    F (updateCoord p i t) =
      F (updateCoord p i 0) + t • (F (updateCoord p i 1) - F (updateCoord p i 0)) := by
  obtain ⟨a, b, hab⟩ := hF p i
  rw [hab t, show F (updateCoord p i 0) = a by simpa using hab 0,
    show F (updateCoord p i 1) = a + b by simpa using hab 1, add_sub_cancel_left]
private lemma trilinearPoly_updateCoord_zero
    (c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ (updateCoord p 0 t) =
      (c₀ + p 1 • c₂ + p 2 • c₃ + (p 1 * p 2) • c₂₃) +
        t • (c₁ + p 1 • c₁₂ + p 2 • c₁₃ + (p 1 * p 2) • c₁₂₃) := by
  have h0 := updateCoord_same p 0 t
  have h1 : updateCoord p 0 t 1 = p 1 := updateCoord_ne p t (by decide)
  have h2 : updateCoord p 0 t 2 = p 2 := updateCoord_ne p t (by decide)
  ext k; simp only [trilinearPoly, h0, h1, h2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
private lemma trilinearPoly_updateCoord_one
    (c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ (updateCoord p 1 t) =
      (c₀ + p 0 • c₁ + p 2 • c₃ + (p 0 * p 2) • c₁₃) +
        t • (c₂ + p 0 • c₁₂ + p 2 • c₂₃ + (p 0 * p 2) • c₁₂₃) := by
  have h0 : updateCoord p 1 t 0 = p 0 := updateCoord_ne p t (by decide)
  have h1 := updateCoord_same p 1 t
  have h2 : updateCoord p 1 t 2 = p 2 := updateCoord_ne p t (by decide)
  ext k; simp only [trilinearPoly, h0, h1, h2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
private lemma trilinearPoly_updateCoord_two
    (c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ (updateCoord p 2 t) =
      (c₀ + p 0 • c₁ + p 1 • c₂ + (p 0 * p 1) • c₁₂) +
        t • (c₃ + p 0 • c₁₃ + p 1 • c₂₃ + (p 0 * p 1) • c₁₂₃) := by
  have h0 : updateCoord p 2 t 0 = p 0 := updateCoord_ne p t (by decide)
  have h1 : updateCoord p 2 t 1 = p 1 := updateCoord_ne p t (by decide)
  have h2 := updateCoord_same p 2 t
  ext k; simp only [trilinearPoly, h0, h1, h2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
private lemma isTrilinearHexMap_trilinearPoly
    (c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ : EuclideanSpace ℝ (Fin 3)) :
    IsTrilinearHexMap (trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃) := fun p i ↦ by
  fin_cases i
  · exact ⟨_, _, trilinearPoly_updateCoord_zero c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ p⟩
  · exact ⟨_, _, trilinearPoly_updateCoord_one c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ p⟩
  · exact ⟨_, _, trilinearPoly_updateCoord_two c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ p⟩
/-- Exact eight-monomial polynomial characterization of trilinear hexahedral maps. -/
theorem isTrilinearHexMap_iff_exists_coeffs
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    IsTrilinearHexMap F ↔
      ∃ c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ : EuclideanSpace ℝ (Fin 3),
        ∀ p : EuclideanSpace ℝ (Fin 3),
          F p = c₀ + p 0 • c₁ + p 1 • c₂ + p 2 • c₃ +
            (p 0 * p 1) • c₁₂ + (p 0 * p 2) • c₁₃ + (p 1 * p 2) • c₂₃ +
            (p 0 * p 1 * p 2) • c₁₂₃ := by
  constructor
  · intro hF
    let f := fun x y z : ℝ ↦ F (vec3 x y z)
    refine ⟨f 0 0 0, f 1 0 0 - f 0 0 0, f 0 1 0 - f 0 0 0, f 0 0 1 - f 0 0 0,
      f 1 1 0 - f 1 0 0 - f 0 1 0 + f 0 0 0, f 1 0 1 - f 1 0 0 - f 0 0 1 + f 0 0 0,
      f 0 1 1 - f 0 1 0 - f 0 0 1 + f 0 0 0,
      f 1 1 1 - f 1 1 0 - f 1 0 1 - f 0 1 1 + f 1 0 0 + f 0 1 0 + f 0 0 1 - f 0 0 0, fun p ↦ ?_⟩
    have hx := affine_interp_line hF p 0 (p 0); rw [updateCoord_self] at hx
    have u0 : ∀ t, updateCoord p 0 t = vec3 t (p 1) (p 2) := fun t ↦ by rw [ext_vec3]; simp
    rw [u0 0, u0 1] at hx
    have hy0 := affine_interp_line hF (vec3 0 (p 1) (p 2)) 1 (p 1)
    have hy1 := affine_interp_line hF (vec3 1 (p 1) (p 2)) 1 (p 1)
    have u1 : ∀ x t, updateCoord (vec3 x (p 1) (p 2)) 1 t = vec3 x t (p 2) := fun x t ↦ by
      rw [ext_vec3]; simp
    rw [u1 0 (p 1), u1 0 0, u1 0 1] at hy0; rw [u1 1 (p 1), u1 1 0, u1 1 1] at hy1
    have hz : ∀ x y : ℝ, F (vec3 x y (p 2)) = f x y 0 + p 2 • (f x y 1 - f x y 0) := fun x y ↦ by
      have h := affine_interp_line hF (vec3 x y (p 2)) 2 (p 2)
      have u2 : ∀ t, updateCoord (vec3 x y (p 2)) 2 t = vec3 x y t := fun t ↦ by
        rw [ext_vec3]; simp
      rwa [u2 (p 2), u2 0, u2 1] at h
    rw [hx, hy0, hy1, hz 0 0, hz 0 1, hz 1 0, hz 1 1]
    ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rintro ⟨c₀, c₁, c₂, c₃, c₁₂, c₁₃, c₂₃, c₁₂₃, hF⟩
    rw [show F = trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ from funext hF]
    exact isTrilinearHexMap_trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃
/-- Every trilinear hexahedral map is smooth ($C^\infty$). -/
theorem IsTrilinearHexMap.contDiff {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) {n : ℕ∞ω} : ContDiff ℝ n F := by
  obtain ⟨c₀, c₁, c₂, c₃, c₁₂, c₁₃, c₂₃, c₁₂₃, hF_eq⟩ :=
    isTrilinearHexMap_iff_exists_coeffs.mp hF
  rw [show F = trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ from funext hF_eq]
  have hp : ∀ i : Fin 3, ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) :=
    fun i ↦ contDiff_piLp_apply (p := 2) (i := i)
  exact (((((((contDiff_const.add ((hp 0).smul contDiff_const)).add
    ((hp 1).smul contDiff_const)).add ((hp 2).smul contDiff_const)).add
    (((hp 0).mul (hp 1)).smul contDiff_const)).add (((hp 0).mul (hp 2)).smul contDiff_const)).add
    (((hp 1).mul (hp 2)).smul contDiff_const)).add
    ((((hp 0).mul (hp 1)).mul (hp 2)).smul contDiff_const))
/-- Every trilinear hexahedral map is Fréchet differentiable everywhere. -/
theorem IsTrilinearHexMap.differentiable {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) : Differentiable ℝ F :=
  (hF.contDiff (n := ∞)).differentiable (by simp)
/-- Partial derivative vector $\partial_{x_i} F(p) = DF(p)(e_i)$ in coordinate direction `i`. -/
noncomputable def partialVec (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ F p (EuclideanSpace.single i 1)
lemma partialVec_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    partialVec F i p = fderiv ℝ F p (EuclideanSpace.single i 1) := rfl
/-- Mixed second partial derivative vector $\partial_{x_i} \partial_{x_j} F(p)$. -/
noncomputable def mixedPartialVec (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  partialVec (partialVec F j) i p
lemma mixedPartialVec_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    mixedPartialVec F i j p = partialVec (partialVec F j) i p := rfl
/-- Partial derivative vectors of a smooth map are smooth. -/
theorem contDiff_partialVec {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiff ℝ ∞ F) (i : Fin 3) : ContDiff ℝ ∞ (partialVec F i) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const
private lemma partialVec_of_line_affine {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p a b : EuclideanSpace ℝ (Fin 3)} {i : Fin 3} (hF : DifferentiableAt ℝ F p)
    (hline : ∀ t : ℝ, F (updateCoord p i t) = a + t • b) : partialVec F i p = b := by
  have hFp : HasFDerivAt F (fderiv ℝ F p) (updateCoord p i (p i)) := by
    rw [updateCoord_self]; exact hF.hasFDerivAt
  have hcomp : HasDerivAt (F ∘ updateCoord p i) (partialVec F i p) (p i) := by
    rw [partialVec_def]; exact hFp.comp_hasDerivAt (p i) (hasDerivAt_updateCoord p i (p i))
  have hlin : HasDerivAt (F ∘ updateCoord p i) b (p i) := by
    rw [show F ∘ updateCoord p i = fun t : ℝ ↦ a + t • b from funext hline]
    simpa [one_smul] using ((hasDerivAt_id (p i)).smul_const b).const_add a
  exact hcomp.unique hlin
private lemma partialVec_trilinearPoly_zero
    (c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ : EuclideanSpace ℝ (Fin 3)) :
    partialVec (trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃) 0 =
      trilinearPoly c₁ 0 c₁₂ c₁₃ 0 0 c₁₂₃ 0 := by
  ext p k
  rw [partialVec_of_line_affine
    ((isTrilinearHexMap_trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃).differentiable p)
    (trilinearPoly_updateCoord_zero c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ p)]
  simp [trilinearPoly]
private lemma partialVec_trilinearPoly_one
    (c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ : EuclideanSpace ℝ (Fin 3)) :
    partialVec (trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃) 1 =
      trilinearPoly c₂ c₁₂ 0 c₂₃ 0 c₁₂₃ 0 0 := by
  ext p k
  rw [partialVec_of_line_affine
    ((isTrilinearHexMap_trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃).differentiable p)
    (trilinearPoly_updateCoord_one c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ p)]
  simp [trilinearPoly]
private lemma partialVec_trilinearPoly_two
    (c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ : EuclideanSpace ℝ (Fin 3)) :
    partialVec (trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃) 2 =
      trilinearPoly c₃ c₁₃ c₂₃ 0 c₁₂₃ 0 0 0 := by
  ext p k
  rw [partialVec_of_line_affine
    ((isTrilinearHexMap_trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃).differentiable p)
    (trilinearPoly_updateCoord_two c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ p)]
  simp [trilinearPoly]
/-- Every partial derivative vector of a trilinear hexahedral map is itself trilinear. -/
lemma IsTrilinearHexMap.partialVec_isTrilinearHexMap
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (i : Fin 3) : IsTrilinearHexMap (partialVec F i) := by
  obtain ⟨c₀, c₁, c₂, c₃, c₁₂, c₁₃, c₂₃, c₁₂₃, hF_eq⟩ :=
    isTrilinearHexMap_iff_exists_coeffs.mp hF
  rw [show F = trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ from funext hF_eq]
  fin_cases i
  · change IsTrilinearHexMap (partialVec (trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃) 0)
    rw [partialVec_trilinearPoly_zero]; exact isTrilinearHexMap_trilinearPoly _ _ _ _ _ _ _ _
  · change IsTrilinearHexMap (partialVec (trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃) 1)
    rw [partialVec_trilinearPoly_one]; exact isTrilinearHexMap_trilinearPoly _ _ _ _ _ _ _ _
  · change IsTrilinearHexMap (partialVec (trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃) 2)
    rw [partialVec_trilinearPoly_two]; exact isTrilinearHexMap_trilinearPoly _ _ _ _ _ _ _ _
/-- Pure second partial derivatives of a trilinear hexahedral map vanish identically. -/
@[grind =] theorem IsTrilinearHexMap.partialVec_self_eq_zero
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    partialVec (partialVec F i) i p = 0 := by
  obtain ⟨c₀, c₁, c₂, c₃, c₁₂, c₁₃, c₂₃, c₁₂₃, hF_eq⟩ :=
    isTrilinearHexMap_iff_exists_coeffs.mp hF
  rw [show F = trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ from funext hF_eq]
  fin_cases i <;> simp [partialVec_trilinearPoly_zero, partialVec_trilinearPoly_one,
    partialVec_trilinearPoly_two, trilinearPoly]
/-- Symmetry of mixed second partial derivative vectors for trilinear hexahedral maps. -/
theorem IsTrilinearHexMap.mixedPartialVec_comm
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (i j : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    mixedPartialVec F i j p = mixedPartialVec F j i p := by
  obtain ⟨c₀, c₁, c₂, c₃, c₁₂, c₁₃, c₂₃, c₁₂₃, hF_eq⟩ :=
    isTrilinearHexMap_iff_exists_coeffs.mp hF
  rw [show F = trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ from funext hF_eq]
  fin_cases i <;> fin_cases j <;>
    simp [mixedPartialVec_def, partialVec_trilinearPoly_zero, partialVec_trilinearPoly_one,
      partialVec_trilinearPoly_two, trilinearPoly]
/-- Exact finite Taylor expansion of a trilinear hexahedral map around `p` with displacement `h`. -/
theorem IsTrilinearHexMap.apply_add
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p h : EuclideanSpace ℝ (Fin 3)) :
    F (p + h) = F p + h 0 • partialVec F 0 p + h 1 • partialVec F 1 p + h 2 • partialVec F 2 p +
      (h 0 * h 1) • mixedPartialVec F 0 1 p + (h 0 * h 2) • mixedPartialVec F 0 2 p +
      (h 1 * h 2) • mixedPartialVec F 1 2 p +
      (h 0 * h 1 * h 2) • partialVec (mixedPartialVec F 1 2) 0 p := by
  obtain ⟨c₀, c₁, c₂, c₃, c₁₂, c₁₃, c₂₃, c₁₂₃, hF_eq⟩ :=
    isTrilinearHexMap_iff_exists_coeffs.mp hF
  rw [show F = trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ from funext hF_eq]
  have hm12 : mixedPartialVec (trilinearPoly c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃) 1 2 =
      trilinearPoly c₂₃ c₁₂₃ 0 0 0 0 0 0 := by
    ext q k; rw [mixedPartialVec_def, partialVec_trilinearPoly_two, partialVec_trilinearPoly_one]
  rw [hm12, partialVec_trilinearPoly_zero, mixedPartialVec_def, mixedPartialVec_def,
    partialVec_trilinearPoly_zero, partialVec_trilinearPoly_one, partialVec_trilinearPoly_two,
    partialVec_trilinearPoly_zero, partialVec_trilinearPoly_zero]
  ext k; simp only [trilinearPoly, PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul]
  ring
/-- Exact coordinate-line expansion of partial derivative vectors of a trilinear map. -/
theorem IsTrilinearHexMap.partialVec_add_smul_single
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) (t : ℝ) :
    partialVec F j (p + t • EuclideanSpace.single i 1) =
      partialVec F j p + (if i = j then 0 else t • mixedPartialVec F i j p) := by
  have hj := (hF.partialVec_isTrilinearHexMap j).apply_add p (t • EuclideanSpace.single i 1)
  fin_cases i <;> fin_cases j <;> simpa [mixedPartialVec_def, hF.partialVec_self_eq_zero] using hj
/-- Exact bilinear expansion of a trilinear map on the fixed-$x$ coordinate slice through `p`. -/
theorem IsTrilinearHexMap.slice_zero_expansion
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    F (vec3 (p 0) (p 1 + s) (p 2 + t)) =
      F p + s • partialVec F 1 p + t • partialVec F 2 p + (s * t) • mixedPartialVec F 1 2 p := by
  rw [show vec3 (p 0) (p 1 + s) (p 2 + t) = p + vec3 0 s t by rw [ext_vec3]; simp,
    hF.apply_add p (vec3 0 s t)]; simp
/-- Exact bilinear expansion of a trilinear map on the fixed-$y$ coordinate slice through `p`. -/
theorem IsTrilinearHexMap.slice_one_expansion
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    F (vec3 (p 0 + s) (p 1) (p 2 + t)) =
      F p + s • partialVec F 0 p + t • partialVec F 2 p + (s * t) • mixedPartialVec F 0 2 p := by
  rw [show vec3 (p 0 + s) (p 1) (p 2 + t) = p + vec3 s 0 t by rw [ext_vec3]; simp,
    hF.apply_add p (vec3 s 0 t)]; simp
/-- Exact bilinear expansion of a trilinear map on the fixed-$z$ coordinate slice through `p`. -/
theorem IsTrilinearHexMap.slice_two_expansion
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    F (vec3 (p 0 + s) (p 1 + t) (p 2)) =
      F p + s • partialVec F 0 p + t • partialVec F 1 p + (s * t) • mixedPartialVec F 0 1 p := by
  rw [show vec3 (p 0 + s) (p 1 + t) (p 2) = p + vec3 s t 0 by rw [ext_vec3]; simp,
    hF.apply_add p (vec3 s t 0)]; simp
/-- The $3 \times 3$ Jacobian matrix $DF(p) = [U \mid V \mid W]$ with columns `partialVec F c p`. -/
noncomputable def jacobianMatrix3D (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ partialVec F c p r
lemma jacobianMatrix3D_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix3D F p = Matrix.of fun r c ↦ partialVec F c p r := rfl
@[simp, grind =] lemma jacobianMatrix3D_apply
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) (r c : Fin 3) :
    jacobianMatrix3D F p r c = partialVec F c p r := rfl
/-- The Jacobian determinant $J(p) = \det(DF(p))$ of $F : \mathbb{R}^3 \to \mathbb{R}^3$. -/
noncomputable def jacobianDet (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ := (jacobianMatrix3D F p).det
lemma jacobianDet_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) : jacobianDet F p = (jacobianMatrix3D F p).det := rfl
/-- The Jacobian determinant equals `det3` of the three partial derivative vectors $U, V, W$. -/
lemma jacobianDet_eq_det3 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) :
    jacobianDet F p = det3 (partialVec F 0 p) (partialVec F 1 p) (partialVec F 2 p) := by
  rw [jacobianDet_def, det3_def]; congr 1; ext r c; fin_cases c <;> rfl
/-- The Jacobian determinant agrees with the intrinsic linear-map determinant of `fderiv ℝ F p`. -/
theorem jacobianDet_eq_linearMap_det (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) :
    jacobianDet F p = LinearMap.det (fderiv ℝ F p).toLinearMap := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b (fderiv ℝ F p).toLinearMap, jacobianDet_def]
  refine congrArg Matrix.det (Matrix.ext fun r c ↦ ?_)
  have hbc : b c = EuclideanSpace.single c 1 := by simp [b, EuclideanSpace.basisFun_toBasis]
  rw [jacobianMatrix3D_apply, LinearMap.toMatrix_apply, hbc, ContinuousLinearMap.coe_coe,
    partialVec_def]
  rfl
/-- The Jacobian determinant of a trilinear hexahedral map is smooth ($C^\infty$). -/
theorem IsTrilinearHexMap.contDiff_jacobianDet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) : ContDiff ℝ ∞ (jacobianDet F) := by
  rw [show jacobianDet F = fun p ↦
      partialVec F 0 p 0 * (partialVec F 1 p 1 * partialVec F 2 p 2 -
          partialVec F 1 p 2 * partialVec F 2 p 1) +
        partialVec F 0 p 1 * (partialVec F 1 p 2 * partialVec F 2 p 0 -
          partialVec F 1 p 0 * partialVec F 2 p 2) +
        partialVec F 0 p 2 * (partialVec F 1 p 0 * partialVec F 2 p 1 -
          partialVec F 1 p 1 * partialVec F 2 p 0) from
    funext fun p ↦ (jacobianDet_eq_det3 F p).trans
      (det3_eq_coords (partialVec F 0 p) (partialVec F 1 p) (partialVec F 2 p))]
  have hc : ∀ c r : Fin 3, ContDiff ℝ ∞ (fun p ↦ partialVec F c p r) := fun c r ↦
    (contDiff_piLp_apply (p := 2) (i := r)).comp (contDiff_partialVec hF.contDiff c)
  exact (((hc 0 0).mul (((hc 1 1).mul (hc 2 2)).sub ((hc 1 2).mul (hc 2 1)))).add
    ((hc 0 1).mul (((hc 1 2).mul (hc 2 0)).sub ((hc 1 0).mul (hc 2 2))))).add
    ((hc 0 2).mul (((hc 1 0).mul (hc 2 1)).sub ((hc 1 1).mul (hc 2 0))))
/-- Directional derivative $\partial_{x_i} J(p)$ of the Jacobian determinant in direction `i`. -/
noncomputable def partialJacDet (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (jacobianDet F) p (EuclideanSpace.single i 1)
lemma partialJacDet_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    partialJacDet F i p = fderiv ℝ (jacobianDet F) p (EuclideanSpace.single i 1) := rfl
/-- `partialJacDet F i p` agrees with the `i`-th coordinate of `gradient (jacobianDet F) p`. -/
theorem partialJacDet_eq_gradient_apply
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    partialJacDet F i p = gradient (jacobianDet F) p i := by
  rw [partialJacDet_def, ← inner_gradient_left, inner_eq_sum_three]; fin_cases i <;> simp
/-- `fderiv ℝ (jacobianDet F) p = 0` iff all three partial derivatives vanish. -/
theorem fderiv_jacobianDet_eq_zero_iff
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)} :
    fderiv ℝ (jacobianDet F) p = 0 ↔ ∀ i : Fin 3, partialJacDet F i p = 0 := by
  refine ⟨fun h i ↦ by simp [partialJacDet_def, h], fun h ↦ ?_⟩
  ext v
  rw [show v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
    v 2 • EuclideanSpace.single 2 (1 : ℝ) by rw [ext_vec3]; simp,
    map_add, map_add, map_smul, map_smul, map_smul]
  simp [← partialJacDet_def, h 0, h 1, h 2]
/-- `gradient (jacobianDet F) p = 0` iff all three partial derivatives vanish. -/
theorem gradient_jacobianDet_eq_zero_iff
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)} :
    gradient (jacobianDet F) p = 0 ↔ ∀ i : Fin 3, partialJacDet F i p = 0 := by
  rw [ext_vec3]; simp only [PiLp.zero_apply, ← partialJacDet_eq_gradient_apply]
  exact ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
/-- Determinant-derivative expansion $\partial_x J(p) = \det([U \mid A \mid W]) +
\det([U \mid V \mid B])$. -/
theorem IsTrilinearHexMap.partialJacDet_zero
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) :
    partialJacDet F 0 p =
      det3 (partialVec F 0 p) (mixedPartialVec F 0 1 p) (partialVec F 2 p) +
        det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 0 2 p) := by
  have hd : ∀ c : Fin 3, DifferentiableAt ℝ (partialVec F c) p := fun c ↦
    ((contDiff_partialVec hF.contDiff c).differentiable (by simp)) p
  rw [partialJacDet_def, funext (jacobianDet_eq_det3 F),
    hasFDerivAt_det3_apply (hd 0).hasFDerivAt (hd 1).hasFDerivAt (hd 2).hasFDerivAt]
  change det3 (partialVec (partialVec F 0) 0 p) (partialVec F 1 p) (partialVec F 2 p) +
    det3 (partialVec F 0 p) (mixedPartialVec F 0 1 p) (partialVec F 2 p) +
    det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 0 2 p) = _
  rw [hF.partialVec_self_eq_zero 0 p, det3_zero_left, zero_add]
/-- Determinant-derivative expansion $\partial_y J(p) = \det([A \mid V \mid W]) +
\det([U \mid V \mid C])$. -/
theorem IsTrilinearHexMap.partialJacDet_one
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) :
    partialJacDet F 1 p =
      det3 (mixedPartialVec F 0 1 p) (partialVec F 1 p) (partialVec F 2 p) +
        det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 1 2 p) := by
  have hd : ∀ c : Fin 3, DifferentiableAt ℝ (partialVec F c) p := fun c ↦
    ((contDiff_partialVec hF.contDiff c).differentiable (by simp)) p
  rw [partialJacDet_def, funext (jacobianDet_eq_det3 F),
    hasFDerivAt_det3_apply (hd 0).hasFDerivAt (hd 1).hasFDerivAt (hd 2).hasFDerivAt]
  change det3 (mixedPartialVec F 1 0 p) (partialVec F 1 p) (partialVec F 2 p) +
    det3 (partialVec F 0 p) (partialVec (partialVec F 1) 1 p) (partialVec F 2 p) +
    det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 1 2 p) = _
  rw [hF.mixedPartialVec_comm 1 0 p, hF.partialVec_self_eq_zero 1 p, det3_zero_mid, add_zero]
/-- Determinant-derivative expansion $\partial_z J(p) = \det([B \mid V \mid W]) +
\det([U \mid C \mid W])$. -/
theorem IsTrilinearHexMap.partialJacDet_two
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) :
    partialJacDet F 2 p =
      det3 (mixedPartialVec F 0 2 p) (partialVec F 1 p) (partialVec F 2 p) +
        det3 (partialVec F 0 p) (mixedPartialVec F 1 2 p) (partialVec F 2 p) := by
  have hd : ∀ c : Fin 3, DifferentiableAt ℝ (partialVec F c) p := fun c ↦
    ((contDiff_partialVec hF.contDiff c).differentiable (by simp)) p
  rw [partialJacDet_def, funext (jacobianDet_eq_det3 F),
    hasFDerivAt_det3_apply (hd 0).hasFDerivAt (hd 1).hasFDerivAt (hd 2).hasFDerivAt]
  change det3 (mixedPartialVec F 2 0 p) (partialVec F 1 p) (partialVec F 2 p) +
    det3 (partialVec F 0 p) (mixedPartialVec F 2 1 p) (partialVec F 2 p) +
    det3 (partialVec F 0 p) (partialVec F 1 p) (partialVec (partialVec F 2) 2 p) = _
  rw [hF.mixedPartialVec_comm 2 0 p, hF.mixedPartialVec_comm 2 1 p,
    hF.partialVec_self_eq_zero 2 p, det3_zero_right, add_zero]
/-- Precomposing a trilinear hexahedral map with `cycleCoords` preserves trilinearity. -/
theorem IsTrilinearHexMap.comp_cycleCoords
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) : IsTrilinearHexMap (F ∘ cycleCoords) := by
  intro p i; fin_cases i
  · obtain ⟨a, b, hab⟩ := hF (cycleCoords p) 2
    exact ⟨a, b, fun t ↦ by
      simpa [show cycleCoords (updateCoord p 0 t) = updateCoord (cycleCoords p) 2 t by
        rw [ext_vec3]; simp] using hab t⟩
  · obtain ⟨a, b, hab⟩ := hF (cycleCoords p) 0
    exact ⟨a, b, fun t ↦ by
      simpa [show cycleCoords (updateCoord p 1 t) = updateCoord (cycleCoords p) 0 t by
        rw [ext_vec3]; simp] using hab t⟩
  · obtain ⟨a, b, hab⟩ := hF (cycleCoords p) 1
    exact ⟨a, b, fun t ↦ by
      simpa [show cycleCoords (updateCoord p 2 t) = updateCoord (cycleCoords p) 1 t by
        rw [ext_vec3]; simp] using hab t⟩
/-- Precomposing a differentiable map with `cycleCoords` preserves the Jacobian determinant. -/
theorem jacobianDet_comp_cycleCoords
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F (cycleCoords p)) :
    jacobianDet (F ∘ cycleCoords) p = jacobianDet F (cycleCoords p) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => EuclideanSpace.proj 1 | 1 => EuclideanSpace.proj 2 | 2 => EuclideanSpace.proj 0
  have hL_apply : ∀ q : EuclideanSpace ℝ (Fin 3), L q = cycleCoords q := fun q ↦ by
    ext i; fin_cases i <;> rfl
  have hcomp_fderiv : fderiv ℝ (F ∘ cycleCoords) p = (fderiv ℝ F (cycleCoords p)).comp L :=
    (hF.hasFDerivAt.comp p ((funext hL_apply) ▸ L.hasFDerivAt)).fderiv
  have hLs : ∀ i j : Fin 3, cycleCoords (EuclideanSpace.single i 1) = EuclideanSpace.single j 1 →
      partialVec (F ∘ cycleCoords) i p = partialVec F j (cycleCoords p) := fun i j hij ↦ by
    rw [partialVec_def, hcomp_fderiv, ContinuousLinearMap.comp_apply, hL_apply, hij, partialVec_def]
  rw [jacobianDet_eq_det3, hLs 0 2 (by rw [ext_vec3]; simp), hLs 1 0 (by rw [ext_vec3]; simp),
    hLs 2 1 (by rw [ext_vec3]; simp), jacobianDet_eq_det3,
    ← det3_cyclic (partialVec F 0 (cycleCoords p)), ← det3_cyclic (partialVec F 1 (cycleCoords p))]
/-- The physical hexahedral mesh element $\mathcal{H} := F(Q)$ associated with a map $F$. -/
def hexahedronElement (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) := F '' unitCube
lemma hexahedronElement_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    hexahedronElement F = F '' unitCube := rfl
/-- A hexahedron with map $F$ is valid if $J(p) > 0$ for all $p \in Q$. -/
def IsValidHexahedron (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ p ∈ unitCube, 0 < jacobianDet F p
lemma isValidHexahedron_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    IsValidHexahedron F = ∀ p ∈ unitCube, 0 < jacobianDet F p := rfl
@[simp, grind =] lemma isValidHexahedron_iff
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    IsValidHexahedron F ↔ ∀ p ∈ unitCube, 0 < jacobianDet F p := Iff.rfl

/-! ### 4. Counterexample to Non-Strict Boundary Positivity -/
/-- Explicit trilinear map $F(x, y, z) = (x(1 - y - z), y(1 - x - z), z(1 - x - y))$ whose
Jacobian determinant is nonnegative on $\partial Q$ yet strictly negative at the cube center. -/
noncomputable def nonStrictCounterexampleMap
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (p 0 * (1 - p 1 - p 2)) (p 1 * (1 - p 0 - p 2)) (p 2 * (1 - p 0 - p 1))
lemma nonStrictCounterexampleMap_def (p : EuclideanSpace ℝ (Fin 3)) :
    nonStrictCounterexampleMap p =
      vec3 (p 0 * (1 - p 1 - p 2)) (p 1 * (1 - p 0 - p 2)) (p 2 * (1 - p 0 - p 1)) := rfl
private lemma nonStrictCounterexampleMap_eq_trilinearPoly :
    nonStrictCounterexampleMap =
      trilinearPoly 0 (vec3 1 0 0) (vec3 0 1 0) (vec3 0 0 1)
        (vec3 (-1) (-1) 0) (vec3 (-1) 0 (-1)) (vec3 0 (-1) (-1)) 0 := by
  funext p; rw [ext_vec3]
  simp only [nonStrictCounterexampleMap_def, trilinearPoly, vec3_zero, vec3_one, vec3_two,
    PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by ring, by ring, by ring⟩
/-- `nonStrictCounterexampleMap` is a trilinear hexahedral map. -/
theorem isTrilinearHexMap_nonStrictCounterexampleMap :
    IsTrilinearHexMap nonStrictCounterexampleMap := by
  rw [nonStrictCounterexampleMap_eq_trilinearPoly]
  exact isTrilinearHexMap_trilinearPoly _ _ _ _ _ _ _ _
/-- Closed-form Jacobian determinant of `nonStrictCounterexampleMap`:
$J(x, y, z) = (1 - x - y - z)^2 - 4xyz$. -/
theorem jacobianDet_nonStrictCounterexampleMap (p : EuclideanSpace ℝ (Fin 3)) :
    jacobianDet nonStrictCounterexampleMap p =
      (1 - p 0 - p 1 - p 2) ^ 2 - 4 * p 0 * p 1 * p 2 := by
  rw [jacobianDet_eq_det3, nonStrictCounterexampleMap_eq_trilinearPoly,
    partialVec_trilinearPoly_zero, partialVec_trilinearPoly_one, partialVec_trilinearPoly_two,
    det3_eq_coords]
  simp only [trilinearPoly, PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply,
    vec3_zero, vec3_one, vec3_two, smul_eq_mul]
  ring
/-- On the face $x = 0$, the counterexample Jacobian determinant equals $(1 - y - z)^2$. -/
theorem jacobianDet_nonStrictCounterexampleMap_x_zero (y z : ℝ) :
    jacobianDet nonStrictCounterexampleMap (vec3 0 y z) = (1 - y - z) ^ 2 := by
  rw [jacobianDet_nonStrictCounterexampleMap, vec3_zero, vec3_one, vec3_two]; ring
/-- On the face $x = 1$, the counterexample Jacobian determinant equals $(y - z)^2$. -/
theorem jacobianDet_nonStrictCounterexampleMap_x_one (y z : ℝ) :
    jacobianDet nonStrictCounterexampleMap (vec3 1 y z) = (y - z) ^ 2 := by
  rw [jacobianDet_nonStrictCounterexampleMap, vec3_zero, vec3_one, vec3_two]; ring
/-- `nonStrictCounterexampleMap` has nonnegative Jacobian determinant everywhere on $\partial Q$. -/
theorem jacobianDet_nonStrictCounterexampleMap_nonneg_on_frontier :
    ∀ p ∈ frontier unitCube, 0 ≤ jacobianDet nonStrictCounterexampleMap p := by
  intro p hp
  obtain ⟨_, i, hi⟩ := mem_frontier_unitCube_iff.mp hp
  rw [jacobianDet_nonStrictCounterexampleMap]
  fin_cases i <;> rcases hi with h0 | h1
  · change p 0 = 0 at h0; rw [h0]; nlinarith [sq_nonneg (1 - p 1 - p 2)]
  · change p 0 = 1 at h1; rw [h1]; nlinarith [sq_nonneg (p 1 - p 2)]
  · change p 1 = 0 at h0; rw [h0]; nlinarith [sq_nonneg (1 - p 0 - p 2)]
  · change p 1 = 1 at h1; rw [h1]; nlinarith [sq_nonneg (p 0 - p 2)]
  · change p 2 = 0 at h0; rw [h0]; nlinarith [sq_nonneg (1 - p 0 - p 1)]
  · change p 2 = 1 at h1; rw [h1]; nlinarith [sq_nonneg (p 0 - p 1)]
/-- At the center $(1/2, 1/2, 1/2)$ of $Q$, the counterexample Jacobian determinant is $-1/4$. -/
theorem jacobianDet_nonStrictCounterexampleMap_center :
    jacobianDet nonStrictCounterexampleMap (vec3 (1 / 2) (1 / 2) (1 / 2)) = -(1 / 4) := by
  rw [jacobianDet_nonStrictCounterexampleMap]; simp; norm_num
/-- Nonnegativity of $J$ on $\partial Q$ does not imply nonnegativity of $J$ on $Q$: there exists
a trilinear hexahedral map with $J \ge 0$ on $\partial Q$ and $J(p) < 0$ at a point $p \in Q$. -/
theorem exists_nonneg_frontier_neg_interior :
    ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsTrilinearHexMap F ∧
        (∀ p ∈ frontier unitCube, 0 ≤ jacobianDet F p) ∧
        ∃ p ∈ unitCube, jacobianDet F p < 0 := by
  refine ⟨nonStrictCounterexampleMap, isTrilinearHexMap_nonStrictCounterexampleMap,
    jacobianDet_nonStrictCounterexampleMap_nonneg_on_frontier,
    vec3 (1 / 2) (1 / 2) (1 / 2), fun i ↦ by fin_cases i <;> simp <;> norm_num, ?_⟩
  rw [jacobianDet_nonStrictCounterexampleMap_center]; norm_num

/-! ### 5. Planar Coordinate Slices and Critical Zeros of the Jacobian Determinant -/
private lemma biaffine_pos_on_square {g : ℝ → ℝ → ℝ}
    (hg : ∀ y z : ℝ, g y z = (1 - y) * (1 - z) * g 0 0 + y * (1 - z) * g 1 0 +
      (1 - y) * z * g 0 1 + y * z * g 1 1)
    (h00 : 0 < g 0 0) (h10 : 0 < g 1 0) (h01 : 0 < g 0 1) (h11 : 0 < g 1 1)
    {y z : ℝ} (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) : 0 < g y z := by
  have t1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hz.2)) h00.le
  have t2 := mul_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr hz.2)) h10.le
  have t3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) hz.1) h01.le
  have t4 := mul_nonneg (mul_nonneg hy.1 hz.1) h11.le
  rw [hg y z]
  by_cases hy_half : y ≤ 1 / 2 <;> by_cases hz_half : z ≤ 1 / 2
  · linarith [mul_pos (mul_pos (by linarith : 0 < 1 - y) (by linarith : 0 < 1 - z)) h00]
  · linarith [mul_pos (mul_pos (by linarith : 0 < 1 - y) (by linarith : 0 < z)) h01]
  · linarith [mul_pos (mul_pos (by linarith : 0 < y) (by linarith : 0 < 1 - z)) h10]
  · linarith [mul_pos (mul_pos (by linarith : 0 < y) (by linarith : 0 < z)) h11]
private lemma mem_coordSquarePerimeter_zero_corner {t y z : ℝ} (ht : t ∈ Icc 0 1)
    (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1) :
    vec3 t y z ∈ coordSquarePerimeter 0 t := by
  refine ⟨⟨fun k ↦ ?_, rfl⟩, 1, by decide, by simpa using hy⟩
  fin_cases k
  · exact ht
  · rcases hy with rfl | rfl <;> [exact ⟨le_rfl, zero_le_one⟩; exact ⟨zero_le_one, le_rfl⟩]
  · rcases hz with rfl | rfl <;> [exact ⟨le_rfl, zero_le_one⟩; exact ⟨zero_le_one, le_rfl⟩]
private lemma jacobianDet_pos_on_coordSquare_zero_of_isPlanarSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    {t : ℝ} (ht : t ∈ Icc 0 1) (hplan : IsPlanarSet (F '' coordSquare 0 t))
    (hperim : ∀ p ∈ coordSquarePerimeter 0 t, 0 < jacobianDet F p) :
    ∀ p ∈ coordSquare 0 t, 0 < jacobianDet F p := by
  obtain ⟨p₀, n₀, hn₀_norm, hn₀_orth⟩ := isPlanarSet_iff_exists_unit_normal.mp hplan
  let q00 := vec3 t 0 0
  have h00_perim := mem_coordSquarePerimeter_zero_corner ht (Or.inl rfl) (Or.inl rfl)
  have h10_perim := mem_coordSquarePerimeter_zero_corner ht (Or.inr rfl) (Or.inl rfl)
  have h01_perim := mem_coordSquarePerimeter_zero_corner ht (Or.inl rfl) (Or.inr rfl)
  have h11_perim := mem_coordSquarePerimeter_zero_corner ht (Or.inr rfl) (Or.inr rfl)
  let a := partialVec F 1 q00; let b := partialVec F 2 q00; let c := mixedPartialVec F 1 2 q00
  have h_corner_orth : ∀ y z : ℝ, (y = 0 ∨ y = 1) → (z = 0 ∨ z = 1) →
      ⟪F (vec3 t y z) - p₀, n₀⟫_ℝ = 0 := fun y z hy hz ↦
    hn₀_orth _ ⟨vec3 t y z,
      coordSquarePerimeter_subset_coordSquare 0 t (mem_coordSquarePerimeter_zero_corner ht hy hz),
      rfl⟩
  have hF10 : F (vec3 t 1 0) = F q00 + a := by
    simpa [q00, a] using hF.slice_zero_expansion q00 1 0
  have hF01 : F (vec3 t 0 1) = F q00 + b := by
    simpa [q00, b] using hF.slice_zero_expansion q00 0 1
  have hF11 : F (vec3 t 1 1) = F q00 + a + b + c := by
    simpa [q00, a, b, c] using hF.slice_zero_expansion q00 1 1
  have ha_orth : ∀ m : EuclideanSpace ℝ (Fin 3),
      (∀ y z : ℝ, (y = 0 ∨ y = 1) → (z = 0 ∨ z = 1) → ⟪F (vec3 t y z) - p₀, m⟫_ℝ = 0) →
      ⟪a, m⟫_ℝ = 0 ∧ ⟪b, m⟫_ℝ = 0 ∧ ⟪c, m⟫_ℝ = 0 := fun m hm ↦
    ⟨by rw [show a = (F (vec3 t 1 0) - p₀) - (F q00 - p₀) by rw [hF10]; abel, inner_sub_left,
        hm 1 0 (Or.inr rfl) (Or.inl rfl), hm 0 0 (Or.inl rfl) (Or.inl rfl), sub_zero],
      by rw [show b = (F (vec3 t 0 1) - p₀) - (F q00 - p₀) by rw [hF01]; abel, inner_sub_left,
        hm 0 1 (Or.inl rfl) (Or.inr rfl), hm 0 0 (Or.inl rfl) (Or.inl rfl), sub_zero],
      by rw [show c = (F (vec3 t 1 1) - p₀) - (F (vec3 t 1 0) - p₀) -
          (F (vec3 t 0 1) - p₀) + (F q00 - p₀) by rw [hF10, hF01, hF11]; abel,
        inner_add_left, inner_sub_left, inner_sub_left, hm 1 1 (Or.inr rfl) (Or.inr rfl),
        hm 1 0 (Or.inr rfl) (Or.inl rfl), hm 0 1 (Or.inl rfl) (Or.inr rfl),
        hm 0 0 (Or.inl rfl) (Or.inl rfl)]; ring⟩
  have hPV1 : ∀ y z : ℝ, partialVec F 1 (vec3 t y z) = a + z • c := fun y z ↦ by
    have h1 : partialVec F 1 (q00 + y • EuclideanSpace.single 1 1) = a := by
      simpa [a] using hF.partialVec_add_smul_single q00 1 1 y
    have h2 : partialVec F 1
        (q00 + y • EuclideanSpace.single 1 1 + z • EuclideanSpace.single 2 1) =
        partialVec F 1 (q00 + y • EuclideanSpace.single 1 1) +
          z • mixedPartialVec F 2 1 (q00 + y • EuclideanSpace.single 1 1) := by
      simpa using hF.partialVec_add_smul_single (q00 + y • EuclideanSpace.single 1 1) 2 1 z
    have hm : mixedPartialVec F 2 1 (q00 + y • EuclideanSpace.single 1 1) = c := by
      rw [hF.mixedPartialVec_comm 2 1, mixedPartialVec_def]
      simpa [c, mixedPartialVec_def, (hF.partialVec_isTrilinearHexMap 2).partialVec_self_eq_zero]
        using (hF.partialVec_isTrilinearHexMap 2).partialVec_add_smul_single q00 1 1 y
    rw [show vec3 t y z = q00 + y • EuclideanSpace.single 1 1 + z • EuclideanSpace.single 2 1 by
      rw [ext_vec3]; simp [q00], h2, h1, hm]
  have hPV2 : ∀ y z : ℝ, partialVec F 2 (vec3 t y z) = b + y • c := fun y z ↦ by
    have h1 : partialVec F 2 (q00 + y • EuclideanSpace.single 1 1) = b + y • c := by
      simpa [b, c] using hF.partialVec_add_smul_single q00 1 2 y
    have h2 : partialVec F 2
        (q00 + y • EuclideanSpace.single 1 1 + z • EuclideanSpace.single 2 1) =
        partialVec F 2 (q00 + y • EuclideanSpace.single 1 1) := by
      simpa using hF.partialVec_add_smul_single (q00 + y • EuclideanSpace.single 1 1) 2 2 z
    rw [show vec3 t y z = q00 + y • EuclideanSpace.single 1 1 + z • EuclideanSpace.single 2 1 by
      rw [ext_vec3]; simp [q00], h2, h1]
  have hJ_fact : ∀ (m : EuclideanSpace ℝ (Fin 3)), ‖m‖ = 1 →
      (∀ y z : ℝ, (y = 0 ∨ y = 1) → (z = 0 ∨ z = 1) → ⟪F (vec3 t y z) - p₀, m⟫_ℝ = 0) →
      ∀ y z : ℝ, jacobianDet F (vec3 t y z) =
        ⟪cross3 (partialVec F 1 (vec3 t y z)) (partialVec F 2 (vec3 t y z)), m⟫_ℝ *
          ⟪partialVec F 0 (vec3 t y z), m⟫_ℝ := by
    intro m hm_norm hm_orth y z
    obtain ⟨ham, hbm, hcm⟩ := ha_orth m hm_orth
    have hv_orth : ⟪partialVec F 1 (vec3 t y z), m⟫_ℝ = 0 := by
      rw [hPV1, inner_add_left, inner_smul_left, ham, hcm]; simp
    have hw_orth : ⟪partialVec F 2 (vec3 t y z), m⟫_ℝ = 0 := by
      rw [hPV2, inner_add_left, inner_smul_left, hbm, hcm]; simp
    rw [jacobianDet_eq_det3, det3_eq_inner_cross3,
      cross3_eq_inner_smul_of_ortho hv_orth hw_orth hm_norm, real_inner_smul_right,
      real_inner_comm]
    have hm1 : ⟪m, m⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hm_norm, one_pow]
    rw [real_inner_smul_left, hm1, mul_one, mul_comm]
  have h_ell0_ne : ⟪cross3 (partialVec F 1 q00) (partialVec F 2 q00), n₀⟫_ℝ ≠ 0 := by
    intro hzero
    have hJ0 := hperim q00 h00_perim
    rw [show q00 = vec3 t 0 0 from rfl, hJ_fact n₀ hn₀_norm h_corner_orth 0 0] at hJ0
    change 0 < ⟪cross3 (partialVec F 1 q00) (partialVec F 2 q00), n₀⟫_ℝ * _ at hJ0
    rw [hzero, zero_mul] at hJ0; exact lt_irrefl 0 hJ0
  let sgn : ℝ := if 0 < ⟪cross3 (partialVec F 1 q00) (partialVec F 2 q00), n₀⟫_ℝ then 1 else -1
  let n : EuclideanSpace ℝ (Fin 3) := sgn • n₀
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, (by dsimp [sgn]; split_ifs <;> norm_num : |sgn| = 1),
      one_mul, hn₀_norm]
  have hn_orth : ∀ y z : ℝ, (y = 0 ∨ y = 1) → (z = 0 ∨ z = 1) →
      ⟪F (vec3 t y z) - p₀, n⟫_ℝ = 0 := fun y z hy hz ↦ by
    rw [inner_smul_right, h_corner_orth y z hy hz, mul_zero]
  let ell : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦
    ⟪cross3 (partialVec F 1 p) (partialVec F 2 p), n⟫_ℝ
  have hell_q00_pos : 0 < ell q00 := by
    dsimp [ell, n, sgn]; rw [inner_smul_right]
    split_ifs with hpos <;> [linarith; linarith [lt_of_le_of_ne (not_lt.mp hpos) h_ell0_ne]]
  have hell_cont : Continuous ell := by
    have h1 := (contDiff_partialVec hF.contDiff 1).continuous
    have h2 := (contDiff_partialVec hF.contDiff 2).continuous
    have c1 := fun i : Fin 3 ↦ (PiLp.continuous_apply 2 _ i).comp h1
    have c2 := fun i : Fin 3 ↦ (PiLp.continuous_apply 2 _ i).comp h2
    exact (continuous_vec3 ((c1 1).mul (c2 2) |>.sub ((c1 2).mul (c2 1)))
      ((c1 2).mul (c2 0) |>.sub ((c1 0).mul (c2 2)))
      ((c1 0).mul (c2 1) |>.sub ((c1 1).mul (c2 0)))).inner continuous_const
  have hell_ne_perim : ∀ p ∈ coordSquarePerimeter 0 t, ell p ≠ 0 := by
    intro p hp hzero
    have hp_eq : p = vec3 t (p 1) (p 2) := by rw [ext_vec3]; exact ⟨hp.1.2, rfl, rfl⟩
    have hJp := hperim p hp
    rw [hp_eq, hJ_fact n hn_norm hn_orth (p 1) (p 2), ← hp_eq] at hJp
    change 0 < ell p * _ at hJp
    rw [hzero, zero_mul] at hJp; exact lt_irrefl 0 hJp
  have hell_pos_perim : ∀ p ∈ coordSquarePerimeter 0 t, 0 < ell p := by
    intro p hp; by_contra hle
    have hneg : ell p < 0 := lt_of_le_of_ne (not_lt.mp hle) (hell_ne_perim p hp)
    obtain ⟨r, hr_perim, hr_zero⟩ :=
      (isConnected_coordSquarePerimeter ht).isPreconnected.intermediate_value
        hp h00_perim hell_cont.continuousOn ⟨hneg.le, hell_q00_pos.le⟩
    exact hell_ne_perim r hr_perim hr_zero
  let ell2 : ℝ → ℝ → ℝ := fun y z ↦ ell (vec3 t y z)
  let q2 : ℝ → ℝ → ℝ := fun y z ↦ ⟪partialVec F 0 (vec3 t y z), n⟫_ℝ
  have hell2_affine : ∀ y z : ℝ,
      ell2 y z = ⟪cross3 a b, n⟫_ℝ + y * ⟪cross3 a c, n⟫_ℝ + z * ⟪cross3 c b, n⟫_ℝ := by
    intro y z; dsimp [ell2, ell]
    rw [hPV1, hPV2, cross3_add_left, cross3_add_right, cross3_add_right,
      cross3_smul_right, cross3_smul_left, cross3_smul_left, cross3_smul_right,
      cross3_self, smul_zero, smul_zero, add_zero,
      inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
  have hell2_biaffine : ∀ y z : ℝ,
      ell2 y z = (1 - y) * (1 - z) * ell2 0 0 + y * (1 - z) * ell2 1 0 +
        (1 - y) * z * ell2 0 1 + y * z * ell2 1 1 := fun y z ↦ by simp only [hell2_affine]; ring
  have hPV0_biaffine : ∀ y z : ℝ,
      partialVec F 0 (vec3 t y z) = partialVec F 0 q00 +
        y • partialVec (partialVec F 0) 1 q00 + z • partialVec (partialVec F 0) 2 q00 +
        (y * z) • mixedPartialVec (partialVec F 0) 1 2 q00 := fun y z ↦ by
    simpa [q00] using (hF.partialVec_isTrilinearHexMap 0).slice_zero_expansion q00 y z
  have hq2_biaffine : ∀ y z : ℝ,
      q2 y z = (1 - y) * (1 - z) * q2 0 0 + y * (1 - z) * q2 1 0 +
        (1 - y) * z * q2 0 1 + y * z * q2 1 1 := fun y z ↦ by
    dsimp [q2]; simp only [hPV0_biaffine, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hq2_corner_pos : ∀ y z : ℝ, (y = 0 ∨ y = 1) → (z = 0 ∨ z = 1) → 0 < q2 y z := by
    intro y z hy hz
    have hmem := mem_coordSquarePerimeter_zero_corner ht hy hz
    have hJpos := hperim (vec3 t y z) hmem
    rw [hJ_fact n hn_norm hn_orth y z] at hJpos
    exact pos_of_mul_pos_right hJpos (hell_pos_perim (vec3 t y z) hmem).le
  intro p hp
  rw [show p = vec3 t (p 1) (p 2) by rw [ext_vec3]; exact ⟨hp.2, rfl, rfl⟩,
    hJ_fact n hn_norm hn_orth (p 1) (p 2)]
  exact mul_pos
    (biaffine_pos_on_square hell2_biaffine (hell_pos_perim _ h00_perim)
      (hell_pos_perim _ h10_perim) (hell_pos_perim _ h01_perim) (hell_pos_perim _ h11_perim)
      (hp.1 1) (hp.1 2))
    (biaffine_pos_on_square hq2_biaffine
      (hq2_corner_pos 0 0 (Or.inl rfl) (Or.inl rfl)) (hq2_corner_pos 1 0 (Or.inr rfl) (Or.inl rfl))
      (hq2_corner_pos 0 1 (Or.inl rfl) (Or.inr rfl)) (hq2_corner_pos 1 1 (Or.inr rfl) (Or.inr rfl))
      (hp.1 1) (hp.1 2))
private lemma jacobianDet_pos_on_coordSquare_two_of_isPlanarSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    {t : ℝ} (ht : t ∈ Icc 0 1) (hplan : IsPlanarSet (F '' coordSquare 2 t))
    (hperim : ∀ p ∈ coordSquarePerimeter 2 t, 0 < jacobianDet F p) :
    ∀ p ∈ coordSquare 2 t, 0 < jacobianDet F p := by
  have himg_sq : (F ∘ cycleCoords) '' coordSquare 0 t = F '' coordSquare 2 t := by
    rw [Set.image_comp, image_cycleCoords_coordSquare_zero]
  have hG_perim : ∀ q ∈ coordSquarePerimeter 0 t, 0 < jacobianDet (F ∘ cycleCoords) q := by
    intro q hq
    rw [jacobianDet_comp_cycleCoords (hF.differentiable (cycleCoords q))]
    exact hperim _ (image_cycleCoords_coordSquarePerimeter_zero t ▸ ⟨q, hq, rfl⟩)
  have hG_pos := jacobianDet_pos_on_coordSquare_zero_of_isPlanarSet hF.comp_cycleCoords ht
    (himg_sq ▸ hplan) hG_perim
  intro p hp
  have hpos := hG_pos (uncycleCoords p) ⟨uncycleCoords_mem_unitCube_iff.mpr hp.1, hp.2⟩
  rwa [jacobianDet_comp_cycleCoords (hF.differentiable (cycleCoords (uncycleCoords p))),
    cycleCoords_uncycleCoords] at hpos
/-- **Sub-lemma 1a**: If a coordinate square $R \subset Q$ has a planar image under a trilinear
hexahedral map $F$ and $J > 0$ on the perimeter of $R$, then $J > 0$ everywhere on $R$. -/
theorem jacobianDet_pos_on_coordSquare_of_isPlanarSet
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    {i : Fin 3} {t : ℝ} (ht : t ∈ Icc 0 1) (hplan : IsPlanarSet (F '' coordSquare i t))
    (hperim : ∀ p ∈ coordSquarePerimeter i t, 0 < jacobianDet F p) :
    ∀ p ∈ coordSquare i t, 0 < jacobianDet F p := by
  fin_cases i
  · exact jacobianDet_pos_on_coordSquare_zero_of_isPlanarSet hF ht hplan hperim
  · change ∀ p ∈ coordSquare 1 t, 0 < jacobianDet F p
    have himg_sq : (F ∘ cycleCoords) '' coordSquare 2 t = F '' coordSquare 1 t := by
      rw [Set.image_comp, image_cycleCoords_coordSquare_two]
    have hG_perim : ∀ q ∈ coordSquarePerimeter 2 t, 0 < jacobianDet (F ∘ cycleCoords) q := by
      intro q hq
      rw [jacobianDet_comp_cycleCoords (hF.differentiable (cycleCoords q))]
      exact hperim _ (image_cycleCoords_coordSquarePerimeter_two t ▸ ⟨q, hq, rfl⟩)
    have hG_pos := jacobianDet_pos_on_coordSquare_two_of_isPlanarSet hF.comp_cycleCoords ht
      (himg_sq ▸ hplan) hG_perim
    intro p hp
    have hpos := hG_pos (uncycleCoords p) ⟨uncycleCoords_mem_unitCube_iff.mpr hp.1, hp.2⟩
    rwa [jacobianDet_comp_cycleCoords (hF.differentiable (cycleCoords (uncycleCoords p))),
      cycleCoords_uncycleCoords] at hpos
  · exact jacobianDet_pos_on_coordSquare_two_of_isPlanarSet hF ht hplan hperim
/-- Column-determinant identity $\det([U \mid W \mid C]) = \alpha \det([V \mid W \mid C])$ under
$U = \alpha V + \beta W$. -/
theorem det3_zero_two_mixed_eq_mul
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} {α β : ℝ}
    (hU : partialVec F 0 p = α • partialVec F 1 p + β • partialVec F 2 p) :
    det3 (partialVec F 0 p) (partialVec F 2 p) (mixedPartialVec F 1 2 p) =
      α * det3 (partialVec F 1 p) (partialVec F 2 p) (mixedPartialVec F 1 2 p) := by
  rw [hU, det3_add_left, det3_smul_left, det3_smul_left, det3_self_01, mul_zero, add_zero]
/-- Column-determinant identity $\det([V \mid U \mid C]) = \beta \det([V \mid W \mid C])$ under
$U = \alpha V + \beta W$. -/
theorem det3_one_zero_mixed_eq_mul
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} {α β : ℝ}
    (hU : partialVec F 0 p = α • partialVec F 1 p + β • partialVec F 2 p) :
    det3 (partialVec F 1 p) (partialVec F 0 p) (mixedPartialVec F 1 2 p) =
      β * det3 (partialVec F 1 p) (partialVec F 2 p) (mixedPartialVec F 1 2 p) := by
  rw [hU, det3_add_mid, det3_smul_mid, det3_smul_mid, det3_self_01, mul_zero, zero_add]
/-- Factorization $\partial_x J(p) = -2\alpha\beta \det([V \mid W \mid C])$ for a trilinear
hexahedral map whenever $U = \alpha V + \beta W$ and $\partial_y J(p) = \partial_z J(p) = 0$. -/
theorem partialJacDet_zero_eq_neg_two_mul
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) {p : EuclideanSpace ℝ (Fin 3)} {α β : ℝ}
    (hU : partialVec F 0 p = α • partialVec F 1 p + β • partialVec F 2 p)
    (hy : partialJacDet F 1 p = 0) (hz : partialJacDet F 2 p = 0) :
    partialJacDet F 0 p =
      -2 * α * β * det3 (partialVec F 1 p) (partialVec F 2 p) (mixedPartialVec F 1 2 p) := by
  have hUVC : det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 1 2 p) =
      -β * det3 (partialVec F 1 p) (partialVec F 2 p) (mixedPartialVec F 1 2 p) := by
    rw [det3_swap_01 (partialVec F 1 p) (partialVec F 0 p) (mixedPartialVec F 1 2 p),
      det3_one_zero_mixed_eq_mul hU]; ring
  have hAVW : det3 (mixedPartialVec F 0 1 p) (partialVec F 1 p) (partialVec F 2 p) =
      β * det3 (partialVec F 1 p) (partialVec F 2 p) (mixedPartialVec F 1 2 p) := by
    have h1 := hF.partialJacDet_one p; rw [hy] at h1; linarith
  have hUCW : det3 (partialVec F 0 p) (mixedPartialVec F 1 2 p) (partialVec F 2 p) =
      -α * det3 (partialVec F 1 p) (partialVec F 2 p) (mixedPartialVec F 1 2 p) := by
    rw [det3_swap_12 (partialVec F 0 p) (partialVec F 2 p) (mixedPartialVec F 1 2 p),
      det3_zero_two_mixed_eq_mul hU]; ring
  have hBVW : det3 (mixedPartialVec F 0 2 p) (partialVec F 1 p) (partialVec F 2 p) =
      α * det3 (partialVec F 1 p) (partialVec F 2 p) (mixedPartialVec F 1 2 p) := by
    have h2 := hF.partialJacDet_two p; rw [hz] at h2; linarith
  have hUAW : det3 (partialVec F 0 p) (mixedPartialVec F 0 1 p) (partialVec F 2 p) =
      -α * det3 (mixedPartialVec F 0 1 p) (partialVec F 1 p) (partialVec F 2 p) := by
    rw [hU, det3_add_left, det3_smul_left, det3_smul_left, det3_self_02, mul_zero, add_zero,
      det3_swap_01]; ring
  have hUVB : det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 0 2 p) =
      -β * det3 (mixedPartialVec F 0 2 p) (partialVec F 1 p) (partialVec F 2 p) := by
    rw [hU, det3_add_left, det3_smul_left, det3_smul_left, det3_self_01, mul_zero, zero_add,
      det3_swap_02 (partialVec F 2 p), det3_swap_12]; ring
  rw [hF.partialJacDet_zero p, hUAW, hUVB, hAVW, hBVW]; ring
private lemma isPlanarSet_of_subset_vadd_span_dependent
    {p₀ u v w : EuclideanSpace ℝ (Fin 3)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hdep : ¬ LinearIndependent ℝ ![u, v, w])
    (hS : ∀ y ∈ S, y - p₀ ∈ Submodule.span ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 3)))) :
    IsPlanarSet S := by
  have hdet : det3 u v w = 0 := det3_eq_zero_iff_not_linearIndependent.mpr hdep
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r (c : Fin 3) ↦ match c with | 0 => u r | 1 => v r | 2 => w r
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show Mᵀ.det = 0 by rw [Matrix.det_transpose]; exact hdet)
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 c
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hc_ne (congrArg WithLp.ofLp h0)
  let n : EuclideanSpace ℝ (Fin 3) := ‖v₀‖⁻¹ • v₀
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  have horth_col : ∀ col : Fin 3,
      ⟪match col with | 0 => u | 1 => v | 2 => w, v₀⟫_ℝ = 0 := fun col ↦ by
    have hrow := congrFun hc_mul col
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Pi.zero_apply] at hrow
    rw [inner_eq_sum_three]; fin_cases col <;> simpa [M, v₀] using hrow
  have hu_n : ⟪u, n⟫_ℝ = 0 := by rw [inner_smul_right, horth_col 0, mul_zero]
  have hv_n : ⟪v, n⟫_ℝ = 0 := by rw [inner_smul_right, horth_col 1, mul_zero]
  have hw_n : ⟪w, n⟫_ℝ = 0 := by rw [inner_smul_right, horth_col 2, mul_zero]
  rw [isPlanarSet_iff_exists_unit_normal]
  refine ⟨p₀, n, hn_norm, fun y hy ↦ ?_⟩
  have hspan : Submodule.span ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 3))) ≤ (ℝ ∙ n)ᗮ := by
    rw [Submodule.span_le]; intro z hz
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    rcases hz with rfl | rfl | rfl <;> assumption
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hspan (hS y hy))
private lemma mem_span_triple_comb {u v w : EuclideanSpace ℝ (Fin 3)} (s t : ℝ) :
    s • u + t • v + (s * t) • w ∈
      Submodule.span ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 3))) :=
  Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
private lemma isPlanarSet_coordSquare_zero_of_dep
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hdep : ¬ LinearIndependent ℝ ![partialVec F 1 p, partialVec F 2 p, mixedPartialVec F 1 2 p]) :
    IsPlanarSet (F '' coordSquare 0 (p 0)) := by
  refine isPlanarSet_of_subset_vadd_span_dependent (p₀ := F p) hdep ?_
  rintro _ ⟨q, ⟨_, hq0⟩, rfl⟩
  rw [show q = vec3 (p 0) (p 1 + (q 1 - p 1)) (p 2 + (q 2 - p 2)) by
      rw [ext_vec3]; simp only [vec3_zero, vec3_one, vec3_two]; exact ⟨hq0, by ring, by ring⟩,
    hF.slice_zero_expansion p (q 1 - p 1) (q 2 - p 2)]
  convert mem_span_triple_comb (q 1 - p 1) (q 2 - p 2) using 1; abel
private lemma isPlanarSet_coordSquare_one_of_dep
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hdep : ¬ LinearIndependent ℝ ![partialVec F 0 p, partialVec F 2 p, mixedPartialVec F 0 2 p]) :
    IsPlanarSet (F '' coordSquare 1 (p 1)) := by
  refine isPlanarSet_of_subset_vadd_span_dependent (p₀ := F p) hdep ?_
  rintro _ ⟨q, ⟨_, hq1⟩, rfl⟩
  rw [show q = vec3 (p 0 + (q 0 - p 0)) (p 1) (p 2 + (q 2 - p 2)) by
      rw [ext_vec3]; simp only [vec3_zero, vec3_one, vec3_two]; exact ⟨by ring, hq1, by ring⟩,
    hF.slice_one_expansion p (q 0 - p 0) (q 2 - p 2)]
  convert mem_span_triple_comb (q 0 - p 0) (q 2 - p 2) using 1; abel
private lemma isPlanarSet_coordSquare_two_of_dep
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsTrilinearHexMap F)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hdep : ¬ LinearIndependent ℝ ![partialVec F 0 p, partialVec F 1 p, mixedPartialVec F 0 1 p]) :
    IsPlanarSet (F '' coordSquare 2 (p 2)) := by
  refine isPlanarSet_of_subset_vadd_span_dependent (p₀ := F p) hdep ?_
  rintro _ ⟨q, ⟨_, hq2⟩, rfl⟩
  rw [show q = vec3 (p 0 + (q 0 - p 0)) (p 1 + (q 1 - p 1)) (p 2) by
      rw [ext_vec3]; simp only [vec3_zero, vec3_one, vec3_two]; exact ⟨by ring, by ring, hq2⟩,
    hF.slice_two_expansion p (q 0 - p 0) (q 1 - p 1)]
  convert mem_span_triple_comb (q 0 - p 0) (q 1 - p 1) using 1; abel
/-- **Sub-lemma 1b** (general critical-zero form): For any trilinear hexahedral map $F$ and any
point $p \in \mathbb{R}^3$ satisfying $J(p) = 0$ and $DF_J(p) = 0$, at least one of the three
coordinate squares `coordSquare i (p i)` has a planar image under $F$. -/
theorem exists_planar_coordSquare_of_jacobianDet_eq_zero
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) {p : EuclideanSpace ℝ (Fin 3)}
    (hJ : jacobianDet F p = 0) (hgrad : fderiv ℝ (jacobianDet F) p = 0) :
    ∃ i : Fin 3, IsPlanarSet (F '' coordSquare i (p i)) := by
  have hp_grad := fderiv_jacobianDet_eq_zero_iff.mp hgrad
  by_cases hVW : LinearIndependent ℝ ![partialVec F 1 p, partialVec F 2 p]
  · have hUVW_dep : ¬ LinearIndependent ℝ
        ![partialVec F 0 p, partialVec F 1 p, partialVec F 2 p] := by
      rw [← det3_eq_zero_iff_not_linearIndependent, ← jacobianDet_eq_det3]; exact hJ
    rw [Fintype.not_linearIndependent_iff] at hUVW_dep
    obtain ⟨g, hg_sum, i, hgi⟩ := hUVW_dep
    rw [Fin.sum_univ_three] at hg_sum
    change g 0 • partialVec F 0 p + g 1 • partialVec F 1 p + g 2 • partialVec F 2 p = 0 at hg_sum
    have hg0 : g 0 ≠ 0 := by
      intro h0; rw [h0, zero_smul, zero_add] at hg_sum
      have hvw_rel := Fintype.linearIndependent_iff.mp hVW ![g 1, g 2]
        (by rw [Fin.sum_univ_two]; exact hg_sum)
      fin_cases i <;> [exact hgi h0; exact hgi (hvw_rel 0); exact hgi (hvw_rel 1)]
    let α : ℝ := -g 1 / g 0; let β : ℝ := -g 2 / g 0
    have hU_eq : partialVec F 0 p = α • partialVec F 1 p + β • partialVec F 2 p := by
      ext k
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) hg_sum
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hk ⊢
      dsimp [α, β]; field_simp [hg0]; linarith
    by_cases hα : α = 0
    · refine ⟨1, isPlanarSet_coordSquare_one_of_dep hF fun hli ↦ ?_⟩
      have hsum0 : ∑ j : Fin 3, (![1, -β, (0 : ℝ)] j) •
          ![partialVec F 0 p, partialVec F 2 p, mixedPartialVec F 0 2 p] j = 0 := by
        rw [Fin.sum_univ_three]
        change (1 : ℝ) • partialVec F 0 p + (-β) • partialVec F 2 p +
          (0 : ℝ) • mixedPartialVec F 0 2 p = 0
        rw [hU_eq, hα, zero_smul, zero_add]; module
      have hrel := Fintype.linearIndependent_iff.mp hli ![1, -β, 0] hsum0 0
      norm_num at hrel
    · by_cases hβ : β = 0
      · refine ⟨2, isPlanarSet_coordSquare_two_of_dep hF fun hli ↦ ?_⟩
        have hsum0 : ∑ j : Fin 3, (![1, -α, (0 : ℝ)] j) •
            ![partialVec F 0 p, partialVec F 1 p, mixedPartialVec F 0 1 p] j = 0 := by
          rw [Fin.sum_univ_three]
          change (1 : ℝ) • partialVec F 0 p + (-α) • partialVec F 1 p +
            (0 : ℝ) • mixedPartialVec F 0 1 p = 0
          rw [hU_eq, hβ, zero_smul, add_zero]; module
        have hrel := Fintype.linearIndependent_iff.mp hli ![1, -α, 0] hsum0 0
        norm_num at hrel
      · have hfact := partialJacDet_zero_eq_neg_two_mul hF hU_eq (hp_grad 1) (hp_grad 2)
        rw [hp_grad 0] at hfact
        have hκ : det3 (partialVec F 1 p) (partialVec F 2 p) (mixedPartialVec F 1 2 p) = 0 := by
          rcases mul_eq_zero.mp hfact.symm with hcoef | hdet
          · exact absurd hcoef (mul_ne_zero (mul_ne_zero (by norm_num) hα) hβ)
          · exact hdet
        exact ⟨0, isPlanarSet_coordSquare_zero_of_dep hF
          (det3_eq_zero_iff_not_linearIndependent.mp hκ)⟩
  · refine ⟨0, isPlanarSet_coordSquare_zero_of_dep hF fun hli ↦ hVW ?_⟩
    have hcomp := hli.comp (![0, 1] : Fin 2 → Fin 3) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have heq_fn : (![partialVec F 1 p, partialVec F 2 p, mixedPartialVec F 1 2 p] ∘ ![0, 1]) =
        ![partialVec F 1 p, partialVec F 2 p] := by ext i; fin_cases i <;> rfl
    rwa [heq_fn] at hcomp
/-- **Sub-lemma 1b** (interior cube statement): If $p \in (0, 1)^3$ satisfies $J(p) = 0$ and
$\nabla J(p) = 0$, then at least one of the three coordinate squares through $p$ in $Q$ contains
$p$, has slice coordinate in $(0, 1)$, and has planar image under $F$. -/
theorem exists_planar_coordSquare_of_mem_interior
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ interior unitCube) (hJ : jacobianDet F p = 0)
    (hgrad : gradient (jacobianDet F) p = 0) :
    ∃ i : Fin 3, p i ∈ Ioo 0 1 ∧ p ∈ coordSquare i (p i) ∧
      IsPlanarSet (F '' coordSquare i (p i)) := by
  have hfderiv : fderiv ℝ (jacobianDet F) p = 0 :=
    fderiv_jacobianDet_eq_zero_iff.mpr (gradient_jacobianDet_eq_zero_iff.mp hgrad)
  obtain ⟨i, hplan⟩ := exists_planar_coordSquare_of_jacobianDet_eq_zero hF hJ hfderiv
  have hp_oo : ∀ j : Fin 3, p j ∈ Ioo 0 1 := mem_interior_unitCube_iff.mp hp
  exact ⟨i, hp_oo i, ⟨fun j ↦ ⟨(hp_oo j).1.le, (hp_oo j).2.le⟩, rfl⟩, hplan⟩

end Papers.arxiv_2609_19926
