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

public import Papers.arxiv_2609_19926.Preliminaries

/-!
# Boundary Attainment of the Minimum Jacobian Determinant

This module formalizes the boundary-minimum theory from Zhang's *Validating Hexahedra through
their Boundaries*: the common-column $3 \times 3$ determinant product identity, the exact
quadratic expansions of the Jacobian determinant $J(p + t e_i)$ along the three coordinate lines,
the curvature product factorizations $J(p) q_i$ at critical points, the coordinate-line
constancy of positive interior local minima, and the boundary-minimum theorem establishing that
for any valid trilinear hexahedron, the global minimum of $J$ over $Q = [0, 1]^3$ is attained on
$\partial Q$.

## Main declarations

* `Papers.arxiv_2609_19926.det3_mul_det3_common_col`: common-column determinant product identity
  $\det([u \mid v \mid w]) \det([u \mid a \mid b]) =
  \det([u \mid a \mid w]) \det([u \mid v \mid b]) -
  \det([u \mid v \mid a]) \det([u \mid b \mid w])$.
* `Papers.arxiv_2609_19926.axisCurvatureCoeff`: quadratic curvature coefficients $q_1, q_2, q_3$
  along the three coordinate lines through $p$.
* `Papers.arxiv_2609_19926.IsTrilinearHexMap.jacobianDet_add_smul_single_zero`,
  `Papers.arxiv_2609_19926.IsTrilinearHexMap.jacobianDet_add_smul_single_one`,
  `Papers.arxiv_2609_19926.IsTrilinearHexMap.jacobianDet_add_smul_single_two`,
  `Papers.arxiv_2609_19926.IsTrilinearHexMap.jacobianDet_add_smul_single`: exact quadratic
  polynomial expansions of $J(p + t e_i)$.
* `Papers.arxiv_2609_19926.jacobianDet_mul_axisCurvatureCoeff_zero`,
  `Papers.arxiv_2609_19926.jacobianDet_mul_axisCurvatureCoeff_one`,
  `Papers.arxiv_2609_19926.jacobianDet_mul_axisCurvatureCoeff_two`,
  `Papers.arxiv_2609_19926.exists_axisCurvatureCoeff_mul_nonpos`: critical-point curvature
  factorizations and existence of a nonpositive product $J(p) q_i \le 0$.
* `Papers.arxiv_2609_19926.exists_coord_line_const_of_isLocalMin_interior`,
  `Papers.arxiv_2609_19926.exists_frontier_eq_of_isLocalMin_interior`: constancy of $J$ along
  at least one coordinate line through a positive interior local minimum.
* `Papers.arxiv_2609_19926.exists_frontier_minimizer_of_isValidHexahedron`,
  `Papers.arxiv_2609_19926.sInf_jacobianDet_unitCube_eq_frontier`: boundary attainment of the
  minimum Jacobian determinant of a valid hexahedron.

## Source correspondence

* `\label{derivation:determinant-identity}`,
  `\label{app:determinant-expansion}`: `det3_mul_det3_common_col`.
* `\label{coordinate-line-derivative-matrices}`, `\label{z-axis-jacobian-polynomial}`:
  `axisCurvatureCoeff`, `IsTrilinearHexMap.jacobianDet_add_smul_single_zero`,
  `IsTrilinearHexMap.jacobianDet_add_smul_single_one`,
  `IsTrilinearHexMap.jacobianDet_add_smul_single_two`,
  `IsTrilinearHexMap.jacobianDet_add_smul_single`.
* `\label{shared-curvature-determinants}`,
  `\label{web-equation-64}`: `jacobianDet_mul_axisCurvatureCoeff_zero`,
  `jacobianDet_mul_axisCurvatureCoeff_one`, `jacobianDet_mul_axisCurvatureCoeff_two`,
  `exists_axisCurvatureCoeff_mul_nonpos`.
* `\label{local-minimum-conditions}`,
  `\label{constant-minimum-coordinate-line}`: `exists_coord_line_const_of_isLocalMin_interior`,
  `exists_frontier_eq_of_isLocalMin_interior`.
* `\label{thm:boundary-minimum}`, `\label{web-equation-67}`:
  `exists_frontier_minimizer_of_isValidHexahedron`, `sInf_jacobianDet_unitCube_eq_frontier`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19926

open InnerProductSpace Matrix Set
open scoped ContDiff Topology

/-! ### 1. Common-Column Determinant Product Identity -/

/-- Common-column $3 \times 3$ determinant product identity
$\det([u \mid v \mid w]) \det([u \mid a \mid b]) =
\det([u \mid a \mid w]) \det([u \mid v \mid b]) -
\det([u \mid v \mid a]) \det([u \mid b \mid w])$,
holding identically without any invertibility assumption on $[u \mid v \mid w]$. -/
theorem det3_mul_det3_common_col (u v w a b : EuclideanSpace ℝ (Fin 3)) :
    det3 u v w * det3 u a b =
      det3 u a w * det3 u v b - det3 u v a * det3 u b w := by
  simp only [det3_eq_coords]
  ring

/-! ### 2. Coordinate-Line Quadratic Expansions of the Jacobian Determinant -/

private lemma det3_add_smul_mid_right (u v w a b : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    det3 u (v + t • a) (w + t • b) =
      det3 u v w + t * (det3 u a w + det3 u v b) + t ^ 2 * det3 u a b := by
  simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det3_add_smul_left_right (u v w a b : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    det3 (u + t • a) v (w + t • b) =
      det3 u v w + t * (det3 a v w + det3 u v b) + t ^ 2 * det3 a v b := by
  simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det3_add_smul_left_mid (u v w a b : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    det3 (u + t • a) (v + t • b) w =
      det3 u v w + t * (det3 a v w + det3 u b w) + t ^ 2 * det3 a b w := by
  simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Quadratic curvature coefficient $q_{i+1}$ of the Jacobian determinant $J$ along the
$i$-th coordinate line through $p$. -/
@[expose] noncomputable def axisCurvatureCoeff
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match i with
  | 0 => det3 (partialVec F 0 p) (mixedPartialVec F 0 1 p) (mixedPartialVec F 0 2 p)
  | 1 => det3 (mixedPartialVec F 0 1 p) (partialVec F 1 p) (mixedPartialVec F 1 2 p)
  | 2 => det3 (mixedPartialVec F 0 2 p) (mixedPartialVec F 1 2 p) (partialVec F 2 p)

lemma axisCurvatureCoeff_def
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    axisCurvatureCoeff F i p =
      match i with
      | 0 => det3 (partialVec F 0 p) (mixedPartialVec F 0 1 p) (mixedPartialVec F 0 2 p)
      | 1 => det3 (mixedPartialVec F 0 1 p) (partialVec F 1 p) (mixedPartialVec F 1 2 p)
      | 2 => det3 (mixedPartialVec F 0 2 p) (mixedPartialVec F 1 2 p) (partialVec F 2 p) := rfl

@[simp, grind =] lemma axisCurvatureCoeff_zero
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) :
    axisCurvatureCoeff F 0 p =
      det3 (partialVec F 0 p) (mixedPartialVec F 0 1 p) (mixedPartialVec F 0 2 p) := rfl

@[simp, grind =] lemma axisCurvatureCoeff_one
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) :
    axisCurvatureCoeff F 1 p =
      det3 (mixedPartialVec F 0 1 p) (partialVec F 1 p) (mixedPartialVec F 1 2 p) := rfl

@[simp, grind =] lemma axisCurvatureCoeff_two
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) :
    axisCurvatureCoeff F 2 p =
      det3 (mixedPartialVec F 0 2 p) (mixedPartialVec F 1 2 p) (partialVec F 2 p) := rfl

/-- Exact quadratic expansion of $J(p + t e_1)$ along the $x$-coordinate line through $p$. -/
theorem IsTrilinearHexMap.jacobianDet_add_smul_single_zero
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    jacobianDet F (p + t • EuclideanSpace.single 0 1) =
      jacobianDet F p +
        t * (det3 (partialVec F 0 p) (mixedPartialVec F 0 1 p) (partialVec F 2 p) +
          det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 0 2 p)) +
        t ^ 2 * det3 (partialVec F 0 p) (mixedPartialVec F 0 1 p) (mixedPartialVec F 0 2 p) := by
  have h0 := hF.partialVec_add_smul_single p 0 0 t
  have h1 := hF.partialVec_add_smul_single p 0 1 t
  have h2 := hF.partialVec_add_smul_single p 0 2 t
  simp only [ite_true, add_zero, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, ite_false] at h0 h1 h2
  rw [jacobianDet_eq_det3, jacobianDet_eq_det3, h0, h1, h2]
  exact det3_add_smul_mid_right _ _ _ _ _ t

/-- Exact quadratic expansion of $J(p + t e_2)$ along the $y$-coordinate line through $p$. -/
theorem IsTrilinearHexMap.jacobianDet_add_smul_single_one
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    jacobianDet F (p + t • EuclideanSpace.single 1 1) =
      jacobianDet F p +
        t * (det3 (mixedPartialVec F 0 1 p) (partialVec F 1 p) (partialVec F 2 p) +
          det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 1 2 p)) +
        t ^ 2 * det3 (mixedPartialVec F 0 1 p) (partialVec F 1 p) (mixedPartialVec F 1 2 p) := by
  have h0 := hF.partialVec_add_smul_single p 1 0 t
  have h1 := hF.partialVec_add_smul_single p 1 1 t
  have h2 := hF.partialVec_add_smul_single p 1 2 t
  simp only [ite_true, add_zero, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, ite_false] at h0 h1 h2
  rw [hF.mixedPartialVec_comm 1 0 p] at h0
  rw [jacobianDet_eq_det3, jacobianDet_eq_det3, h0, h1, h2]
  exact det3_add_smul_left_right _ _ _ _ _ t

/-- Exact quadratic expansion of $J(p + t e_3)$ along the $z$-coordinate line through $p$. -/
theorem IsTrilinearHexMap.jacobianDet_add_smul_single_two
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    jacobianDet F (p + t • EuclideanSpace.single 2 1) =
      jacobianDet F p +
        t * (det3 (mixedPartialVec F 0 2 p) (partialVec F 1 p) (partialVec F 2 p) +
          det3 (partialVec F 0 p) (mixedPartialVec F 1 2 p) (partialVec F 2 p)) +
        t ^ 2 * det3 (mixedPartialVec F 0 2 p) (mixedPartialVec F 1 2 p) (partialVec F 2 p) := by
  have h0 := hF.partialVec_add_smul_single p 2 0 t
  have h1 := hF.partialVec_add_smul_single p 2 1 t
  have h2 := hF.partialVec_add_smul_single p 2 2 t
  simp only [ite_true, add_zero, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ite_false] at h0 h1 h2
  rw [hF.mixedPartialVec_comm 2 0 p] at h0
  rw [hF.mixedPartialVec_comm 2 1 p] at h1
  rw [jacobianDet_eq_det3, jacobianDet_eq_det3, h0, h1, h2]
  exact det3_add_smul_left_mid _ _ _ _ _ t

/-- Unified quadratic expansion $J(p + t e_i) = J(p) + t \partial_{x_i} J(p) + t^2 q_{i+1}$
along any coordinate direction `i : Fin 3`. -/
theorem IsTrilinearHexMap.jacobianDet_add_smul_single
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    jacobianDet F (p + t • EuclideanSpace.single i 1) =
      jacobianDet F p + t * partialJacDet F i p + t ^ 2 * axisCurvatureCoeff F i p := by
  fin_cases i
  · dsimp
    rw [hF.jacobianDet_add_smul_single_zero, hF.partialJacDet_zero]
  · dsimp
    rw [hF.jacobianDet_add_smul_single_one, hF.partialJacDet_one]
  · dsimp
    rw [hF.jacobianDet_add_smul_single_two, hF.partialJacDet_two]

/-! ### 3. Critical-Point Curvature Product Factorizations -/

/-- Critical-point factorization of $J(p) q_1$ when $\partial_x J(p) = 0$. -/
theorem jacobianDet_mul_axisCurvatureCoeff_zero
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) {p : EuclideanSpace ℝ (Fin 3)}
    (hx : partialJacDet F 0 p = 0) :
    jacobianDet F p * axisCurvatureCoeff F 0 p =
      -(det3 (partialVec F 0 p) (mixedPartialVec F 0 1 p) (partialVec F 2 p)) ^ 2 -
        det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 0 1 p) *
          det3 (partialVec F 0 p) (mixedPartialVec F 0 2 p) (partialVec F 2 p) := by
  have hlin : det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 0 2 p) =
      -det3 (partialVec F 0 p) (mixedPartialVec F 0 1 p) (partialVec F 2 p) := by
    have h0 := hF.partialJacDet_zero p
    rw [hx] at h0
    linarith
  rw [jacobianDet_eq_det3, axisCurvatureCoeff_zero, det3_mul_det3_common_col, hlin]
  ring

/-- Critical-point factorization of $J(p) q_2$ when $\partial_y J(p) = 0$. -/
theorem jacobianDet_mul_axisCurvatureCoeff_one
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) {p : EuclideanSpace ℝ (Fin 3)}
    (hy : partialJacDet F 1 p = 0) :
    jacobianDet F p * axisCurvatureCoeff F 1 p =
      -(det3 (mixedPartialVec F 0 1 p) (partialVec F 1 p) (partialVec F 2 p)) ^ 2 -
        det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 0 1 p) *
          det3 (mixedPartialVec F 1 2 p) (partialVec F 1 p) (partialVec F 2 p) := by
  have hlin : det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 1 2 p) =
      -det3 (mixedPartialVec F 0 1 p) (partialVec F 1 p) (partialVec F 2 p) := by
    have h1 := hF.partialJacDet_one p
    rw [hy] at h1
    linarith
  rw [jacobianDet_eq_det3, axisCurvatureCoeff_one,
    ← det3_cyclic (partialVec F 0 p) (partialVec F 1 p) (partialVec F 2 p),
    ← det3_cyclic (mixedPartialVec F 0 1 p) (partialVec F 1 p) (mixedPartialVec F 1 2 p),
    det3_mul_det3_common_col,
    det3_cyclic (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 1 2 p),
    det3_cyclic (mixedPartialVec F 0 1 p) (partialVec F 1 p) (partialVec F 2 p),
    det3_cyclic (mixedPartialVec F 1 2 p) (partialVec F 1 p) (partialVec F 2 p),
    det3_cyclic (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 0 1 p),
    hlin]
  ring

/-- Critical-point factorization of $J(p) q_3$ when $\partial_z J(p) = 0$. -/
theorem jacobianDet_mul_axisCurvatureCoeff_two
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) {p : EuclideanSpace ℝ (Fin 3)}
    (hz : partialJacDet F 2 p = 0) :
    jacobianDet F p * axisCurvatureCoeff F 2 p =
      -(det3 (mixedPartialVec F 0 2 p) (partialVec F 1 p) (partialVec F 2 p)) ^ 2 -
        det3 (partialVec F 0 p) (mixedPartialVec F 0 2 p) (partialVec F 2 p) *
          det3 (mixedPartialVec F 1 2 p) (partialVec F 1 p) (partialVec F 2 p) := by
  have hlin : det3 (partialVec F 0 p) (mixedPartialVec F 1 2 p) (partialVec F 2 p) =
      -det3 (mixedPartialVec F 0 2 p) (partialVec F 1 p) (partialVec F 2 p) := by
    have h2 := hF.partialJacDet_two p
    rw [hz] at h2
    linarith
  rw [jacobianDet_eq_det3, axisCurvatureCoeff_two,
    ← det3_cyclic (partialVec F 0 p) (partialVec F 1 p) (partialVec F 2 p),
    ← det3_cyclic (partialVec F 1 p) (partialVec F 2 p) (partialVec F 0 p),
    ← det3_cyclic (mixedPartialVec F 0 2 p) (mixedPartialVec F 1 2 p) (partialVec F 2 p),
    ← det3_cyclic (mixedPartialVec F 1 2 p) (partialVec F 2 p) (mixedPartialVec F 0 2 p),
    det3_mul_det3_common_col,
    det3_swap_01 (mixedPartialVec F 0 2 p) (partialVec F 2 p) (partialVec F 1 p),
    det3_swap_12 (mixedPartialVec F 0 2 p) (partialVec F 1 p) (partialVec F 2 p),
    det3_cyclic (mixedPartialVec F 1 2 p) (partialVec F 2 p) (partialVec F 0 p),
    det3_swap_12 (mixedPartialVec F 1 2 p) (partialVec F 0 p) (partialVec F 2 p),
    det3_swap_01 (partialVec F 0 p) (mixedPartialVec F 1 2 p) (partialVec F 2 p),
    det3_cyclic (mixedPartialVec F 0 2 p) (partialVec F 2 p) (partialVec F 0 p),
    det3_swap_12 (mixedPartialVec F 0 2 p) (partialVec F 0 p) (partialVec F 2 p),
    det3_swap_01 (partialVec F 0 p) (mixedPartialVec F 0 2 p) (partialVec F 2 p),
    det3_swap_01 (mixedPartialVec F 1 2 p) (partialVec F 2 p) (partialVec F 1 p),
    det3_swap_12 (mixedPartialVec F 1 2 p) (partialVec F 1 p) (partialVec F 2 p),
    hlin]
  ring

/-- At any critical point $\nabla J(p) = 0$ of a trilinear hexahedral map, at least one of the
three curvature products $J(p) q_i$ ($i \in \{0, 1, 2\}$) is nonpositive. -/
theorem exists_axisCurvatureCoeff_mul_nonpos
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) {p : EuclideanSpace ℝ (Fin 3)}
    (hgrad : ∀ i : Fin 3, partialJacDet F i p = 0) :
    ∃ i : Fin 3, jacobianDet F p * axisCurvatureCoeff F i p ≤ 0 := by
  set s₁ := det3 (partialVec F 0 p) (partialVec F 1 p) (mixedPartialVec F 0 1 p)
  set s₂ := det3 (partialVec F 0 p) (mixedPartialVec F 0 2 p) (partialVec F 2 p)
  set s₃ := det3 (mixedPartialVec F 1 2 p) (partialVec F 1 p) (partialVec F 2 p)
  have hprod : 0 ≤ (s₁ * s₂) * (s₁ * s₃) * (s₂ * s₃) := by
    have hsq : (s₁ * s₂) * (s₁ * s₃) * (s₂ * s₃) = (s₁ * s₂ * s₃) ^ 2 := by ring
    rw [hsq]
    exact sq_nonneg _
  by_cases h12 : 0 ≤ s₁ * s₂
  · refine ⟨0, ?_⟩
    rw [jacobianDet_mul_axisCurvatureCoeff_zero hF (hgrad 0)]
    nlinarith [sq_nonneg (det3 (partialVec F 0 p) (mixedPartialVec F 0 1 p) (partialVec F 2 p))]
  · by_cases h13 : 0 ≤ s₁ * s₃
    · refine ⟨1, ?_⟩
      rw [jacobianDet_mul_axisCurvatureCoeff_one hF (hgrad 1)]
      nlinarith [sq_nonneg (det3 (mixedPartialVec F 0 1 p) (partialVec F 1 p) (partialVec F 2 p))]
    · have h23 : 0 ≤ s₂ * s₃ := by
        push Not at h12 h13
        by_contra h23_lt
        push Not at h23_lt
        have hneg : (s₁ * s₂) * (s₁ * s₃) * (s₂ * s₃) < 0 := by
          have hpos12 : 0 < -(s₁ * s₂) := neg_pos.mpr h12
          have hpos13 : 0 < -(s₁ * s₃) := neg_pos.mpr h13
          have hpos23 : 0 < -(s₂ * s₃) := neg_pos.mpr h23_lt
          have hmul : 0 < (-(s₁ * s₂)) * (-(s₁ * s₃)) * (-(s₂ * s₃)) :=
            mul_pos (mul_pos hpos12 hpos13) hpos23
          linarith
        linarith
      refine ⟨2, ?_⟩
      rw [jacobianDet_mul_axisCurvatureCoeff_two hF (hgrad 2)]
      nlinarith [sq_nonneg (det3 (mixedPartialVec F 0 2 p) (partialVec F 1 p) (partialVec F 2 p))]

/-! ### 4. Coordinate-Line Constancy of Positive Interior Local Minima -/

private lemma quadratic_coeff_of_isLocalMin_zero {c₀ c₁ c₂ : ℝ}
    (hmin : ∀ᶠ t in 𝓝 (0 : ℝ), c₀ ≤ c₀ + c₁ * t + c₂ * t ^ 2) :
    c₁ = 0 ∧ 0 ≤ c₂ := by
  rw [Metric.eventually_nhds_iff] at hmin
  obtain ⟨δ, hδ_pos, hδ⟩ := hmin
  have hc₁ : c₁ = 0 := by
    by_contra hne
    rcases lt_trichotomy c₁ 0 with hlt | rfl | hgt
    · set t := min (δ / 2) ((-c₁) / (2 * (|c₂| + 1)))
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos)
        (div_pos (neg_pos.mpr hlt) (by positivity))
      have ht_lt : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have hquad := hδ ht_lt
      have hstep : 0 ≤ c₁ + c₂ * t := by
        have hmul : 0 ≤ t * (c₁ + c₂ * t) := by linear_combination hquad
        exact nonneg_of_mul_nonneg_right hmul ht_pos
      have hc₂_bound : c₂ * t ≤ (-c₁) / 2 := by
        have h1 : c₂ * t ≤ (|c₂| + 1) * t := by
          nlinarith [le_abs_self c₂]
        have h2 : (|c₂| + 1) * t ≤ (-c₁) / 2 := by
          have hle : t ≤ (-c₁) / (2 * (|c₂| + 1)) := min_le_right _ _
          have hpos : (0 : ℝ) < |c₂| + 1 := by positivity
          calc
            (|c₂| + 1) * t ≤ (|c₂| + 1) * ((-c₁) / (2 * (|c₂| + 1))) :=
              mul_le_mul_of_nonneg_left hle hpos.le
            _ = (-c₁) / 2 := by field_simp [hpos.ne']
        linarith
      linarith
    · exact hne rfl
    · set t := min (δ / 2) (c₁ / (2 * (|c₂| + 1)))
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos)
        (div_pos hgt (by positivity))
      have ht_lt : dist (-t) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have hquad := hδ ht_lt
      have hstep : 0 ≤ -c₁ + c₂ * t := by
        have hmul : 0 ≤ t * (-c₁ + c₂ * t) := by linear_combination hquad
        exact nonneg_of_mul_nonneg_right hmul ht_pos
      have hc₂_bound : c₂ * t ≤ c₁ / 2 := by
        have h1 : c₂ * t ≤ (|c₂| + 1) * t := by
          nlinarith [le_abs_self c₂]
        have h2 : (|c₂| + 1) * t ≤ c₁ / 2 := by
          have hle : t ≤ c₁ / (2 * (|c₂| + 1)) := min_le_right _ _
          have hpos : (0 : ℝ) < |c₂| + 1 := by positivity
          calc
            (|c₂| + 1) * t ≤ (|c₂| + 1) * (c₁ / (2 * (|c₂| + 1))) :=
              mul_le_mul_of_nonneg_left hle hpos.le
            _ = c₁ / 2 := by field_simp [hpos.ne']
        linarith
      linarith
  refine ⟨hc₁, ?_⟩
  have ht_pos : 0 < δ / 2 := half_pos hδ_pos
  have ht_lt : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos
  have hquad := hδ ht_lt
  rw [hc₁, zero_mul, add_zero] at hquad
  have hmul : 0 ≤ (δ / 2) ^ 2 * c₂ := by linear_combination hquad
  exact nonneg_of_mul_nonneg_right hmul (sq_pos_of_pos ht_pos)

private lemma exists_coord_line_const_of_isLocalMin
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) {p : EuclideanSpace ℝ (Fin 3)}
    (hJp : 0 < jacobianDet F p) (hmin : IsLocalMin (jacobianDet F) p) :
    ∃ i : Fin 3, ∀ t : ℝ, jacobianDet F (updateCoord p i t) = jacobianDet F p := by
  have h1d : ∀ i : Fin 3,
      partialJacDet F i p = 0 ∧ 0 ≤ axisCurvatureCoeff F i p := by
    intro i
    have hcont : Continuous (fun t : ℝ ↦ p + t • EuclideanSpace.single i 1) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ p + t • EuclideanSpace.single i 1) (𝓝 0) (𝓝 p) := by
      simpa using hcont.tendsto 0
    have hmin_line : ∀ᶠ t in 𝓝 (0 : ℝ),
        jacobianDet F p ≤ jacobianDet F (p + t • EuclideanSpace.single i 1) :=
      ht0.eventually hmin
    have hmin_quad : ∀ᶠ t in 𝓝 (0 : ℝ),
        jacobianDet F p ≤
          jacobianDet F p + partialJacDet F i p * t + axisCurvatureCoeff F i p * t ^ 2 := by
      refine hmin_line.mono fun t ht ↦ ?_
      rw [hF.jacobianDet_add_smul_single] at ht
      linarith
    exact quadratic_coeff_of_isLocalMin_zero hmin_quad
  obtain ⟨i, hprod_nonpos⟩ := exists_axisCurvatureCoeff_mul_nonpos hF fun i ↦ (h1d i).1
  have hprod_nonneg : 0 ≤ jacobianDet F p * axisCurvatureCoeff F i p :=
    mul_nonneg hJp.le (h1d i).2
  have hprod_zero : jacobianDet F p * axisCurvatureCoeff F i p = 0 :=
    le_antisymm hprod_nonpos hprod_nonneg
  have hq_zero : axisCurvatureCoeff F i p = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_left hJp.ne'
  refine ⟨i, fun t ↦ ?_⟩
  rw [updateCoord_eq_add_smul_single, hF.jacobianDet_add_smul_single, (h1d i).1, hq_zero]
  ring

/-- At any interior local minimizer $p \in (0, 1)^3$ of $J$ with $J(p) > 0$ (`IsMinOn` on the
interior or `IsLocalMin`), there exists a coordinate direction `i : Fin 3` along which $J$ is
constant and whose endpoints `updateCoord p i 0` and `updateCoord p i 1` lie on $\partial Q$. -/
theorem exists_coord_line_const_of_isLocalMin_interior
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ interior unitCube) (hJp : 0 < jacobianDet F p)
    (hmin : IsLocalMin (jacobianDet F) p) :
    ∃ i : Fin 3, updateCoord p i 0 ∈ frontier unitCube ∧
      updateCoord p i 1 ∈ frontier unitCube ∧
      ∀ t : ℝ, jacobianDet F (updateCoord p i t) = jacobianDet F p := by
  obtain ⟨i, hconst⟩ := exists_coord_line_const_of_isLocalMin hF hJp hmin
  have hp_oo : ∀ j : Fin 3, p j ∈ Ioo 0 1 := mem_interior_unitCube_iff.mp hp
  refine ⟨i, mem_frontier_unitCube_iff.mpr ⟨fun j ↦ ?_, i, Or.inl (by simp)⟩,
    mem_frontier_unitCube_iff.mpr ⟨fun j ↦ ?_, i, Or.inr (by simp)⟩, hconst⟩
  · by_cases hj : j = i
    · subst hj; simp
    · rw [updateCoord_ne p 0 hj]; exact ⟨(hp_oo j).1.le, (hp_oo j).2.le⟩
  · by_cases hj : j = i
    · subst hj; simp
    · rw [updateCoord_ne p 1 hj]; exact ⟨(hp_oo j).1.le, (hp_oo j).2.le⟩

/-- Every interior local minimizer $p \in (0, 1)^3$ of $J$ with $J(p) > 0$ shares its value with
at least one boundary point $r \in \partial Q$ (the endpoint of a constant coordinate line). -/
theorem exists_frontier_eq_of_isLocalMin_interior
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ interior unitCube) (hJp : 0 < jacobianDet F p)
    (hmin : IsLocalMin (jacobianDet F) p) :
    ∃ r ∈ frontier unitCube, jacobianDet F r = jacobianDet F p := by
  obtain ⟨i, h0, _, hconst⟩ := exists_coord_line_const_of_isLocalMin_interior hF hp hJp hmin
  exact ⟨updateCoord p i 0, h0, hconst 0⟩

/-! ### 5. Boundary Attainment of the Minimum Jacobian -/

/-- For any valid trilinear hexahedral map $F$ ($J > 0$ on $Q$), there exists a boundary point
$r \in \partial Q$ minimizing $J$ globally over $Q = [0, 1]^3$, with $J(r) > 0$. -/
theorem exists_frontier_minimizer_of_isValidHexahedron
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hvalid : IsValidHexahedron F) :
    ∃ r ∈ frontier unitCube,
      (∀ q ∈ unitCube, jacobianDet F r ≤ jacobianDet F q) ∧ 0 < jacobianDet F r := by
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := isCompact_unitCube.exists_isMinOn unitCube_nonempty
    hF.contDiff_jacobianDet.continuous.continuousOn
  have hJp₀ : 0 < jacobianDet F p₀ := hvalid p₀ hp₀_mem
  by_cases hp₀_front : p₀ ∈ frontier unitCube
  · exact ⟨p₀, hp₀_front, fun q hq ↦ hp₀_min hq, hJp₀⟩
  · have hp₀_int : p₀ ∈ interior unitCube := by
      by_contra hnot_int
      exact hp₀_front ⟨subset_closure hp₀_mem, hnot_int⟩
    have hlocal : IsLocalMin (jacobianDet F) p₀ :=
      Filter.eventually_of_mem
        (mem_nhds_iff.mpr ⟨interior unitCube, interior_subset, isOpen_interior, hp₀_int⟩)
        fun q hq ↦ hp₀_min hq
    obtain ⟨r, hr_front, hr_eq⟩ := exists_frontier_eq_of_isLocalMin_interior hF hp₀_int hJp₀ hlocal
    refine ⟨r, hr_front, fun q hq ↦ ?_, hr_eq ▸ hJp₀⟩
    rw [hr_eq]
    exact hp₀_min hq

/-- For any valid trilinear hexahedral map $F$, the infimum of $J$ over $Q = [0, 1]^3$ equals its
infimum over $\partial Q$, and both are strictly positive. -/
theorem sInf_jacobianDet_unitCube_eq_frontier
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hvalid : IsValidHexahedron F) :
    sInf (jacobianDet F '' unitCube) = sInf (jacobianDet F '' frontier unitCube) ∧
      0 < sInf (jacobianDet F '' frontier unitCube) := by
  obtain ⟨r, hr_front, hr_min, hr_pos⟩ :=
    exists_frontier_minimizer_of_isValidHexahedron hF hvalid
  have hr_cube : r ∈ unitCube := frontier_unitCube_subset_unitCube hr_front
  have hbdd_cube : BddBelow (jacobianDet F '' unitCube) :=
    ⟨jacobianDet F r, by rintro _ ⟨q, hq, rfl⟩; exact hr_min q hq⟩
  have hbdd_front : BddBelow (jacobianDet F '' frontier unitCube) :=
    ⟨jacobianDet F r, by
      rintro _ ⟨q, hq, rfl⟩
      exact hr_min q (frontier_unitCube_subset_unitCube hq)⟩
  have hcube_eq : sInf (jacobianDet F '' unitCube) = jacobianDet F r :=
    le_antisymm (csInf_le hbdd_cube ⟨r, hr_cube, rfl⟩)
      (le_csInf ⟨jacobianDet F r, ⟨r, hr_cube, rfl⟩⟩ fun _ ⟨q, hq, h⟩ ↦ h ▸ hr_min q hq)
  have hfront_eq : sInf (jacobianDet F '' frontier unitCube) = jacobianDet F r :=
    le_antisymm (csInf_le hbdd_front ⟨r, hr_front, rfl⟩)
      (le_csInf ⟨jacobianDet F r, ⟨r, hr_front, rfl⟩⟩ fun _ ⟨q, hq, h⟩ ↦
        h ▸ hr_min q (frontier_unitCube_subset_unitCube hq))
  rw [hcube_eq, hfront_eq]
  exact ⟨rfl, hr_pos⟩

end Papers.arxiv_2609_19926
