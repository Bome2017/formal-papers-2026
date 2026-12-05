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

public import Papers.arxiv_2609_19926.BoundaryMinimum
public import Papers.arxiv_2609_19926.FaceQuarticAlgorithm
public import Papers.arxiv_2609_19926.KnuppConjecture
public import Papers.arxiv_2609_19926.Preliminaries

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# End-to-End Boundary Validation and Minimum Certification for Trilinear Hexahedra

This module combines Knupp's conjecture (`KnuppConjecture`), boundary attainment of the global
minimum Jacobian determinant (`BoundaryMinimum`), and quartic-candidate boundary minimization
with Bernstein face bounds (`FaceQuarticAlgorithm`) into the paper's complete boundary-based
validation and minimum-search theorems, together with a concrete non-degenerate benchmark on the
identity cube.

## Main declarations

* `Papers.arxiv_2609_19926.exists_frontier_minimizer_of_frontier_pos`,
  `Papers.arxiv_2609_19926.boundary_minimum_eq_volume_minimum`: Theorem 2 stated directly
  under strict boundary positivity $J > 0$ on $\partial Q$.
* `Papers.arxiv_2609_19926.isValidHexahedron_iff_boundaryMinimum_pos`,
  `Papers.arxiv_2609_19926.sInf_jacobianDet_unitCube_eq_boundaryMinimum`: end-to-end equivalence
  between hexahedron validity and positivity of the finite-candidate boundary minimum
  `boundaryMinimum F`, and equality with the volume minimum when positive.
* `Papers.arxiv_2609_19926.isTrilinearHexMap_id`,
  `Papers.arxiv_2609_19926.isValidHexahedron_id`,
  `Papers.arxiv_2609_19926.boundaryMinimum_id_snd`: non-degenerate benchmark witness on the
  identity cube $F = \mathrm{id}$.

## Source correspondence

* `\label{thm:boundary-minimum}`, `\label{web-equation-67}`:
  `exists_frontier_minimizer_of_frontier_pos`, `boundary_minimum_eq_volume_minimum`.
* `\label{sec:algorithm}`, `\label{alg:face-minimum}`:
  `isValidHexahedron_iff_boundaryMinimum_pos`, `sInf_jacobianDet_unitCube_eq_boundaryMinimum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19926

open Set

/-- **Theorem 2 (Boundary minimum, existence form)**: For any trilinear hexahedral map $F$
satisfying $J > 0$ on $\partial Q$, there exists a boundary point $r_* \in \partial Q$ that
minimizes $J$ over the entire reference cube $Q$ with $J(r_*) > 0$. -/
theorem exists_frontier_minimizer_of_frontier_pos
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F)
    (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p) :
    ∃ r ∈ frontier unitCube,
      (∀ q ∈ unitCube, jacobianDet F r ≤ jacobianDet F q) ∧ 0 < jacobianDet F r :=
  exists_frontier_minimizer_of_isValidHexahedron hF (knupp_conjecture hF hpos)

/-- **Theorem 2 (Boundary minimum)**: If $F$ is a trilinear hexahedral map with $J > 0$ on
$\partial Q$, then $\inf_{r \in Q} J(r) = \inf_{r \in \partial Q} J(r) > 0$. -/
theorem boundary_minimum_eq_volume_minimum
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F)
    (hpos : ∀ p ∈ frontier unitCube, 0 < jacobianDet F p) :
    sInf (jacobianDet F '' unitCube) = sInf (jacobianDet F '' frontier unitCube) ∧
      0 < sInf (jacobianDet F '' frontier unitCube) :=
  sInf_jacobianDet_unitCube_eq_frontier hF (knupp_conjecture hF hpos)

/-- **Algorithmic boundary validation criterion**: A trilinear hexahedral map $F$ is valid on
$Q = [0, 1]^3$ if and only if the minimum boundary value `(boundaryMinimum F).2` computed from
the finite edge and quartic-root face candidates is strictly positive. -/
theorem isValidHexahedron_iff_boundaryMinimum_pos
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) :
    IsValidHexahedron F ↔ 0 < (boundaryMinimum F).2 := by
  have hspec := boundaryMinimum_spec hF
  exact ⟨fun hvalid ↦ hspec.2.2.2.mp fun r hr ↦ hvalid r (frontier_unitCube_subset_unitCube hr),
    fun hpos ↦ knupp_conjecture hF (hspec.2.2.2.mpr hpos)⟩

/-- When the finite-candidate boundary minimum `(boundaryMinimum F).2` is strictly positive, it
equals the global volume minimum $\inf_{r \in Q} J(r)$. -/
theorem sInf_jacobianDet_unitCube_eq_boundaryMinimum
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsTrilinearHexMap F) (hpos : 0 < (boundaryMinimum F).2) :
    sInf (jacobianDet F '' unitCube) = (boundaryMinimum F).2 := by
  have hvalid : IsValidHexahedron F := (isValidHexahedron_iff_boundaryMinimum_pos hF).mpr hpos
  have hspec := boundaryMinimum_spec hF
  have heq_fr : sInf (jacobianDet F '' frontier unitCube) = (boundaryMinimum F).2 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨(boundaryMinimum F).2, by rintro _ ⟨r, hr, rfl⟩; exact hspec.2.2.1 r hr⟩
        ⟨(boundaryMinimum F).1, hspec.1, hspec.2.1⟩
    · refine le_csInf (frontier_unitCube_nonempty.image _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact hspec.2.2.1 r hr
  exact (sInf_jacobianDet_unitCube_eq_frontier hF hvalid).1.trans heq_fr

/-- The identity map on $\mathbb{R}^3$ is a trilinear hexahedral map. -/
theorem isTrilinearHexMap_id :
    IsTrilinearHexMap (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := by
  intro p i
  refine ⟨updateCoord p i 0, EuclideanSpace.single i 1, fun t ↦ ?_⟩
  rw [id_eq, updateCoord_eq_add_smul_single p i t, updateCoord_eq_add_smul_single p i 0]
  simp only [sub_eq_add_neg, add_smul, zero_add]; abel

/-- The identity cube $F = \mathrm{id}$ has Jacobian determinant identically $1$ and is valid. -/
theorem isValidHexahedron_id :
    IsValidHexahedron (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := by
  have hJ : ∀ p : EuclideanSpace ℝ (Fin 3),
      jacobianDet (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) p = 1 := by
    intro p
    rw [jacobianDet_eq_linearMap_det]
    have hf : fderiv ℝ (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) p =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.fderiv
    rw [hf, ContinuousLinearMap.coe_id, LinearMap.det_id]
  intro p _
  rw [hJ p]
  exact zero_lt_one

/-- On the identity cube $F = \mathrm{id}$, `boundaryMinimum` returns minimum value $1$. -/
theorem boundaryMinimum_id_snd :
    (boundaryMinimum (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))).2 = 1 := by
  have hspec := boundaryMinimum_spec isTrilinearHexMap_id
  have hJ : ∀ p : EuclideanSpace ℝ (Fin 3),
      jacobianDet (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) p = 1 := by
    intro p
    rw [jacobianDet_eq_linearMap_det]
    have hf : fderiv ℝ (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) p =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.fderiv
    rw [hf, ContinuousLinearMap.coe_id, LinearMap.det_id]
  rw [← hspec.2.1, hJ]

end Papers.arxiv_2609_19926
