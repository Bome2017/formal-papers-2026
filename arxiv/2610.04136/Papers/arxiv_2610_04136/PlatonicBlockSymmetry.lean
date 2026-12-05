module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.PlatonicSymmetryBase

import Papers.arxiv_2610_04136.PlatonicDodecahedronSymmetry
import Papers.arxiv_2610_04136.PlatonicIcosahedronSymmetry

/-!
# Platonic Solid All-$\sigma$ Centrality via Orthogonal Symmetry

Formalization of the Platonic solid single-block symmetry results from Section 1.6
(`\label{eq:symmetric-block-force-equivariance}`, lines 786--836) of `arXiv:2610.04136v1`
(*Continuous Families of Central Configurations for Even-Power Homogeneous Potentials* by Paweł
Nurowski): every Platonic solid (`tetrahedron`, `cube`, `octahedron`, `dodecahedron`,
`icosahedron`) with equal vertex masses $\mu \in \mathbb{R}$ and radius $R > 0$ in $\mathbb{R}^3$
is a homogeneous central configuration for **all** exponents $\sigma \in \mathbb{R}$, proved via
vertex-transitive orthogonal symmetry and one-dimensional stabilizer fixed spaces (using
`PlatonicSymmetryBase`, `PlatonicDodecahedronSymmetry`, and `PlatonicIcosahedronSymmetry`).

## Main declarations

* `Papers.arxiv_2610_04136.isHomogeneousCentralConfig_platonicVertices_unit`,
  `Papers.arxiv_2610_04136.isHomogeneousCentralConfig_platonicVertices`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{eq:symmetric-block-force-equivariance}` and Section 1.6 (lines 786--836).

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open Finset Set
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics
open Papers.arxiv_2610_04136.PlatonicSymmetry
open scoped RealInnerProductSpace

/-! ### 1. The five Platonic solids for every homogeneous exponent $\sigma \in \mathbb{R}$ -/

section PlatonicSolidsSymmetry

private lemma isHomogeneousCentralConfig_tetrahedron_one (σ : ℝ) :
    IsHomogeneousCentralConfig σ (fun _ : Fin 4 ↦ (1 : ℝ))
      (platonicVertices .tetrahedron 1) := by
  let q : Fin 4 → EuclideanSpace ℝ (Fin 3) := platonicVertices .tetrahedron 1
  have hcol : IsCollisionFree q := isCollisionFree_platonicVertices .tetrahedron one_pos
  have hq_eq (i : Fin 4) : q i = ((Real.sqrt 3)⁻¹) •
      ![vec3 1 1 1, vec3 1 (-1) (-1), vec3 (-1) 1 (-1), vec3 (-1) (-1) 1] i := by
    have h := platonicVertices_tetrahedron_one i
    simpa [q, vec3_eq] using h
  let G := vertexSymmSubgroup q
  let g1 := fy3 * fz3
  let g2 := fx3 * fz3
  let g3 := fx3 * fy3
  have hg1 : g1 ∈ G := ⟨permOfInvol ![1, 0, 3, 2] (by decide), fun i ↦ by
    fin_cases i <;>
      simp [g1, hq_eq, permOfInvol_apply, map_smul, fy3_apply_vec3, fz3_apply_vec3]⟩
  have hg2 : g2 ∈ G := ⟨permOfInvol ![2, 3, 0, 1] (by decide), fun i ↦ by
    fin_cases i <;>
      simp [g2, hq_eq, permOfInvol_apply, map_smul, fx3_apply_vec3, fz3_apply_vec3]⟩
  have hbar : barycenter (fun _ : Fin 4 ↦ (1 : ℝ)) q = 0 :=
    barycenter_unit_eq_zero_of_fyz_fxz hg1 hg2
  have hg3 : g3 ∈ G := ⟨permOfInvol ![3, 2, 1, 0] (by decide), fun i ↦ by
    fin_cases i <;>
      simp [g3, hq_eq, permOfInvol_apply, map_smul, fx3_apply_vec3, fy3_apply_vec3]⟩
  have hs01 : swap01 ∈ G := ⟨permOfInvol ![0, 2, 1, 3] (by decide), fun i ↦ by
    fin_cases i <;> simp [hq_eq, permOfInvol_apply, map_smul, swap01_apply_vec3]⟩
  have hs02 : swap02 ∈ G := ⟨permOfInvol ![0, 3, 2, 1] (by decide), fun i ↦ by
    fin_cases i <;> simp [hq_eq, permOfInvol_apply, map_smul, swap02_apply_vec3]⟩
  refine isHomogeneousCentralConfig_unit_of_orbit_stabilizer hcol hbar 0 (fun j ↦ ?_)
    (fun v hv ↦ ?_) σ
  · fin_cases j
    · exact ⟨1, G.one_mem, rfl⟩
    · exact ⟨g1, hg1, by simp [g1, hq_eq, map_smul, fy3_apply_vec3, fz3_apply_vec3]⟩
    · exact ⟨g2, hg2, by simp [g2, hq_eq, map_smul, fx3_apply_vec3, fz3_apply_vec3]⟩
    · exact ⟨g3, hg3, by simp [g3, hq_eq, map_smul, fx3_apply_vec3, fy3_apply_vec3]⟩
  · have hfix01 := hv swap01 hs01 (by simp [hq_eq, map_smul, swap01_apply_vec3])
    have hfix02 := hv swap02 hs02 (by simp [hq_eq, map_smul, swap02_apply_vec3])
    exact mem_span_sqrt3_diag (by simpa using hq_eq 0) (coord_eq_of_swap01 hfix01)
      (coord_eq_of_swap02 hfix02)

private lemma isHomogeneousCentralConfig_cube_one (σ : ℝ) :
    IsHomogeneousCentralConfig σ (fun _ : Fin 8 ↦ (1 : ℝ)) (platonicVertices .cube 1) := by
  let q : Fin 8 → EuclideanSpace ℝ (Fin 3) := platonicVertices .cube 1
  have hcol : IsCollisionFree q := isCollisionFree_platonicVertices .cube one_pos
  have hq_eq (i : Fin 8) : q i = cube8 (Real.sqrt 3)⁻¹ i := by
    have h := platonicVertices_cube_one i
    simpa [q, cube8_eq, vec3_eq] using h
  let G := vertexSymmSubgroup q
  have hfx : fx3 ∈ G := ⟨_, fun i ↦ by rw [hq_eq, hq_eq, cube8_fx3]⟩
  have hfy : fy3 ∈ G := ⟨_, fun i ↦ by rw [hq_eq, hq_eq, cube8_fy3]⟩
  have hfz : fz3 ∈ G := ⟨_, fun i ↦ by rw [hq_eq, hq_eq, cube8_fz3]⟩
  have hbar : barycenter (fun _ : Fin 8 ↦ (1 : ℝ)) q = 0 :=
    barycenter_unit_eq_zero_of_fx3_fy3_fz3 hfx hfy hfz
  have hs01 : swap01 ∈ G := ⟨permOfInvol ![0, 1, 4, 5, 2, 3, 6, 7] (by decide), fun i ↦ by
    fin_cases i <;> simp [hq_eq, cube8_eq, permOfInvol_apply, map_smul, swap01_apply_vec3]⟩
  have hs02 : swap02 ∈ G := ⟨permOfInvol ![0, 4, 2, 6, 1, 5, 3, 7] (by decide), fun i ↦ by
    fin_cases i <;> simp [hq_eq, cube8_eq, permOfInvol_apply, map_smul, swap02_apply_vec3]⟩
  refine isHomogeneousCentralConfig_unit_of_orbit_stabilizer hcol hbar 0 (fun j ↦ ?_)
    (fun v hv ↦ ?_) σ
  · fin_cases j
    · exact ⟨1, G.one_mem, rfl⟩
    · exact ⟨fz3, hfz, by simp [hq_eq, cube8_eq, map_smul, fz3_apply_vec3]⟩
    · exact ⟨fy3, hfy, by simp [hq_eq, cube8_eq, map_smul, fy3_apply_vec3]⟩
    · exact ⟨fy3 * fz3, G.mul_mem hfy hfz,
        by simp [hq_eq, cube8_eq, map_smul, fy3_apply_vec3, fz3_apply_vec3]⟩
    · exact ⟨fx3, hfx, by simp [hq_eq, cube8_eq, map_smul, fx3_apply_vec3]⟩
    · exact ⟨fx3 * fz3, G.mul_mem hfx hfz,
        by simp [hq_eq, cube8_eq, map_smul, fx3_apply_vec3, fz3_apply_vec3]⟩
    · exact ⟨fx3 * fy3, G.mul_mem hfx hfy,
        by simp [hq_eq, cube8_eq, map_smul, fx3_apply_vec3, fy3_apply_vec3]⟩
    · exact ⟨fx3 * fy3 * fz3, G.mul_mem (G.mul_mem hfx hfy) hfz,
        by simp [hq_eq, cube8_eq, map_smul, fx3_apply_vec3, fy3_apply_vec3, fz3_apply_vec3]⟩
  · have hfix01 := hv swap01 hs01 (by simp [hq_eq, cube8_eq, map_smul, swap01_apply_vec3])
    have hfix02 := hv swap02 hs02 (by simp [hq_eq, cube8_eq, map_smul, swap02_apply_vec3])
    exact mem_span_sqrt3_diag (by simp [hq_eq, cube8_eq]) (coord_eq_of_swap01 hfix01)
      (coord_eq_of_swap02 hfix02)

private lemma isHomogeneousCentralConfig_octahedron_one (σ : ℝ) :
    IsHomogeneousCentralConfig σ (fun _ : Fin 6 ↦ (1 : ℝ)) (platonicVertices .octahedron 1) := by
  let q : Fin 6 → EuclideanSpace ℝ (Fin 3) := platonicVertices .octahedron 1
  have hcol : IsCollisionFree q := isCollisionFree_platonicVertices .octahedron one_pos
  have hq_eq (i : Fin 6) : q i =
      ![vec3 1 0 0, vec3 0 1 0, vec3 0 0 1, vec3 (-1) 0 0, vec3 0 (-1) 0, vec3 0 0 (-1)] i := by
    dsimp only [q]
    rw [platonicVertices_octahedron]
    revert i
    refine Fin.addCases (m := 3) (n := 3) (fun α ↦ ?_) (fun α ↦ ?_)
    · rw [crossPolytopeVertices_castAdd, one_smul]
      fin_cases α <;> (apply vec3_ext <;> simp [vec3_eq, EuclideanSpace.basisFun_apply])
    · rw [crossPolytopeVertices_natAdd, one_smul]
      fin_cases α <;> (apply vec3_ext <;> simp [vec3_eq, EuclideanSpace.basisFun_apply])
  let G := vertexSymmSubgroup q
  have hfx : fx3 ∈ G := ⟨permOfInvol ![3, 1, 2, 0, 4, 5] (by decide), fun i ↦ by
    fin_cases i <;> simp [hq_eq, permOfInvol_apply, fx3_apply_vec3]⟩
  have hfy : fy3 ∈ G := ⟨permOfInvol ![0, 4, 2, 3, 1, 5] (by decide), fun i ↦ by
    fin_cases i <;> simp [hq_eq, permOfInvol_apply, fy3_apply_vec3]⟩
  have hfz : fz3 ∈ G := ⟨permOfInvol ![0, 1, 5, 3, 4, 2] (by decide), fun i ↦ by
    fin_cases i <;> simp [hq_eq, permOfInvol_apply, fz3_apply_vec3]⟩
  have hbar : barycenter (fun _ : Fin 6 ↦ (1 : ℝ)) q = 0 :=
    barycenter_unit_eq_zero_of_fx3_fy3_fz3 hfx hfy hfz
  have hs01 : swap01 ∈ G := ⟨permOfInvol ![1, 0, 2, 4, 3, 5] (by decide), fun i ↦ by
    fin_cases i <;> simp [hq_eq, permOfInvol_apply, swap01_apply_vec3]⟩
  have hs02 : swap02 ∈ G := ⟨permOfInvol ![2, 1, 0, 5, 4, 3] (by decide), fun i ↦ by
    fin_cases i <;> simp [hq_eq, permOfInvol_apply, swap02_apply_vec3]⟩
  refine isHomogeneousCentralConfig_unit_of_orbit_stabilizer hcol hbar 0 (fun j ↦ ?_)
    (fun v hv ↦ ?_) σ
  · fin_cases j
    · exact ⟨1, G.one_mem, rfl⟩
    · exact ⟨swap01, hs01, by simp [hq_eq, swap01_apply_vec3]⟩
    · exact ⟨swap02, hs02, by simp [hq_eq, swap02_apply_vec3]⟩
    · exact ⟨fx3, hfx, by simp [hq_eq, fx3_apply_vec3]⟩
    · exact ⟨fy3 * swap01, G.mul_mem hfy hs01,
        by simp [hq_eq, swap01_apply_vec3, fy3_apply_vec3]⟩
    · exact ⟨fz3 * swap02, G.mul_mem hfz hs02,
        by simp [hq_eq, swap02_apply_vec3, fz3_apply_vec3]⟩
  · have hfix_y := hv fy3 hfy (by simp [hq_eq, fy3_apply_vec3])
    have hfix_z := hv fz3 hfz (by simp [hq_eq, fz3_apply_vec3])
    have hv1 : v 1 = 0 := @coord_one_of_fy3 v hfix_y
    have hv2 : v 2 = 0 := @coord_two_of_fz3 v hfix_z
    refine Submodule.mem_span_singleton.mpr ⟨v 0, ?_⟩
    rw [hq_eq 0]
    apply vec3_ext <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two, hv1, hv2]

/-- Every unit-radius equal-mass Platonic solid `platonicVertices P 1` is a homogeneous central
configuration for **every** $\sigma \in \mathbb{R}$. -/
theorem isHomogeneousCentralConfig_platonicVertices_unit (P : PlatonicSolid) (σ : ℝ) :
    IsHomogeneousCentralConfig σ (fun _ : Fin P.numVertices ↦ (1 : ℝ))
      (platonicVertices P 1) := by
  cases P
  · exact isHomogeneousCentralConfig_tetrahedron_one σ
  · exact isHomogeneousCentralConfig_cube_one σ
  · exact isHomogeneousCentralConfig_octahedron_one σ
  · exact isHomogeneousCentralConfig_dodecahedron_one σ
  · exact isHomogeneousCentralConfig_icosahedron_one σ

/-- Every Platonic solid `platonicVertices P R` on the sphere of radius $R > 0$ with equal vertex
masses $\mu \in \mathbb{R}$ is a homogeneous central configuration for **every**
$\sigma \in \mathbb{R}$. -/
theorem isHomogeneousCentralConfig_platonicVertices (P : PlatonicSolid) (σ : ℝ)
    {μ R : ℝ} (hR : 0 < R) :
    IsHomogeneousCentralConfig σ (fun _ : Fin P.numVertices ↦ μ) (platonicVertices P R) := by
  have hscale : platonicVertices P R = fun i ↦ R • platonicVertices P 1 i :=
    funext (platonicVertices_smul P R)
  rw [hscale]
  exact isHomogeneousCentralConfig_const_mass μ
    (isHomogeneousCentralConfig_smul hR (isHomogeneousCentralConfig_platonicVertices_unit P σ))

end PlatonicSolidsSymmetry

end Papers.arxiv_2610_04136
