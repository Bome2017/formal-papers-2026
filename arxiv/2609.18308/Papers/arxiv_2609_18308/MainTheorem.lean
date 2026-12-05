module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicun Zhen, Shouxian Zhu, Shipeng Mao, "An
   efficient and rigorous criterion for the admissible time step of deforming grids in
   generalized Lagrangian and ALE methods", arXiv:2609.18308, https://arxiv.org/abs/2609.18308.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18308.TwistWitness
public import Papers.arxiv_2609_18308.VertexGluing

/-!
# Main Grid-Deformation Isomorphism Criterion and Joint Non-Vacuity Witness

This module completes the formalization of Zhen, Zhu, and Mao (`arXiv:2609.18308`) under standard
Lean axioms by assembling the interior, interface, boundary-face, edge, and vertex local
homeomorphism cases across dimensions $d \le 3$:

1. `isLocalHomeomorph_of_isGridDeformation`: any regular-grid deformation
   (`IsRegularGrid K` and `IsGridDeformation K s₀ ϕ ϕElem`) induces a local homeomorphism
   `ϕ s₀ : Ω → Ω` everywhere on the compact domain `Ω`;
2. `criterion_isHomeomorph` (Theorem 1): combining the global
   local-homeomorphism step with Corollary 1 (`cor_prokhorova_isHomeomorph`), `ϕ s₀ : Ω → Ω` is a
   global homeomorphism;
3. `hemisphereTwist_isHomeomorph`: instantiating `criterion_isHomeomorph` on the 3D two-hemisphere
   piecewise-smooth equatorial twist deformation (`TwistWitness`), proving joint non-vacuity of all
   hypotheses on a genuinely non-differentiable regular-grid deformation.

## Main declarations

- `Papers.arxiv_2609_18308.isLocalHomeomorph_of_isGridDeformation`
- `Papers.arxiv_2609_18308.criterion_isHomeomorph`
- `Papers.arxiv_2609_18308.hemisphereTwist_isHomeomorph`

## Source correspondence

Corresponds to `cas-sc-sample.tex` (`arXiv:2609.18308`):

- Section 1, Theorem 1 (`\label{thm: criterion}`, lines 128–137) and Section 2, Proof of Theorem 1
  (lines 188–235): `isLocalHomeomorph_of_isGridDeformation`, `criterion_isHomeomorph`.
- Joint non-vacuity witness on a non-differentiable 3D grid deformation:
  `hemisphereTwist_isHomeomorph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Set Topology

/-- Given a compact domain `Ω ⊆ ℝ^d` (`d ≤ 3`), a regular grid decomposition `K` of `Ω`
(`IsRegularGrid K`), and a boundary-preserving grid deformation `ϕ` with positive elementwise
Jacobian determinant at `s₀ > 0` (`IsGridDeformation K s₀ ϕ ϕElem`), the deformed map `ϕ s₀`
restricts to a local homeomorphism `Ω → Ω`. -/
theorem isLocalHomeomorph_of_isGridDeformation {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition d Ω ι} (hReg : IsRegularGrid K)
    {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d} {ϕElem : ι → ℝ → Euc d → Euc d}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem) :
    IsLocalHomeomorph (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  rintro ⟨x, hxΩ⟩
  suffices hloc : IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω) {⟨x, hxΩ⟩} by
    exact (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mp hloc ⟨x, hxΩ⟩
      (Set.mem_singleton _)
  rcases d with _ | _ | _ | _ | _
  · have hNull0 : K.skeleton = ∅ := hasNullSkeleton_zero_iff.mp hReg.hasNullSkeleton
    have hxS : x ∉ K.skeleton := by rw [hNull0]; exact Set.notMem_empty x
    obtain ⟨i, hi, _⟩ := K.existsUnique_mem_interior_of_notMem_skeleton hxΩ hxS
    exact isLocalHomeomorphOn_of_mem_interior_elem hϕ hi
  · rcases (isRegularGrid_one_iff.mp hReg).2 x hxΩ with ⟨i, hi⟩ | hintf | hface
    · exact isLocalHomeomorphOn_of_mem_interior_elem hϕ hi
    · exact isLocalHomeomorphOn_of_isInteriorInterfacePoint hϕ hxΩ hintf
    · exact isLocalHomeomorphOn_of_isBoundaryFacePoint hReg hϕ hxΩ hface
  · rcases (isRegularGrid_two_iff.mp hReg).2 x hxΩ with
      ⟨i, hi⟩ | hintf | hface | ⟨hx_int, r, hr, hcb_int, hpunct⟩ |
      ⟨hx_fr, ε, U, Φ, hε, hU, _, hΦ_bij, hΦ_cont, hΦ0, hΦ_Ω, _, hΦ_fr, hpunct⟩
    · exact isLocalHomeomorphOn_of_mem_interior_elem hϕ hi
    · exact isLocalHomeomorphOn_of_isInteriorInterfacePoint hϕ hxΩ hintf
    · exact isLocalHomeomorphOn_of_isBoundaryFacePoint hReg hϕ hxΩ hface
    · exact isLocalHomeomorphOn_of_interior_vertex_2D hΩ hReg.hasNullSkeleton hϕ hx_int hr hcb_int
        hpunct
    · exact isLocalHomeomorphOn_of_boundary_vertex_2D hΩ hReg hϕ hx_fr hε hU hΦ_bij hΦ_cont hΦ0
        hΦ_Ω hΦ_fr hpunct
  · rcases (isRegularGrid_three_iff.mp hReg).2 x hxΩ with
      ⟨i, hi⟩ | hintf | hface | hedge_int | hedge_bdry | ⟨hx_int, r, hr, hcb_int, hpunct⟩ |
      ⟨hx_fr, ε, U, Φ, hε, hU, _, hΦ_bij, hΦ_cont, hΦ0, hΦ_Ω, _, hΦ_fr, hpunct_pos, hpunct_zero⟩
    · exact isLocalHomeomorphOn_of_mem_interior_elem hϕ hi
    · exact isLocalHomeomorphOn_of_isInteriorInterfacePoint hϕ hxΩ hintf
    · exact isLocalHomeomorphOn_of_isBoundaryFacePoint hReg hϕ hxΩ hface
    · exact isLocalHomeomorphOn_of_isInteriorEdgePoint3D hΩ hReg.hasNullSkeleton hϕ hedge_int
    · exact isLocalHomeomorphOn_of_isBoundaryEdgePoint3D hΩ hReg hϕ hedge_bdry
    · exact isLocalHomeomorphOn_of_interior_vertex_3D hΩ hReg.hasNullSkeleton hϕ hx_int hr hcb_int
        hpunct
    · exact isLocalHomeomorphOn_of_boundary_vertex_3D hΩ hReg hϕ hx_fr hε hU hΦ_bij hΦ_cont hΦ0
        hΦ_Ω hΦ_fr hpunct_pos hpunct_zero
  · exact hReg.not_add_four.elim

/-- On a compact domain `Ω ⊆ ℝ^d` equipped with a regular grid decomposition `K` (which enforces
`d ≤ 3`), any boundary-preserving grid deformation `ϕ` starting at `id` on `Ω` whose elementwise
$C^1$ extensions have strictly positive Jacobian determinant on every closed element `K.elem i` at
`s₀ > 0` restricts to a global homeomorphism `Ω → Ω` at time `s₀`. -/
theorem criterion_isHomeomorph {d : ℕ} {Ω : Set (Euc d)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition d Ω ι} (hReg : IsRegularGrid K)
    {s₀ : ℝ} {ϕ : ℝ → Euc d → Euc d} {ϕElem : ι → ℝ → Euc d → Euc d}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem) :
    IsHomeomorph (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω) :=
  cor_prokhorova_isHomeomorph hΩ hϕ.s₀_pos hϕ.continuousOn_homotopy hϕ.mapsTo_domain
    hϕ.mapsTo_frontier hϕ.id_at_zero (isLocalHomeomorph_of_isGridDeformation hΩ hReg hϕ)

/-- Applying `criterion_isHomeomorph` to `hemisphereGrid` and `hemisphereTwist` yields a global
homeomorphism `hemisphereOmega → hemisphereOmega` at `s₀ = 1` for a genuinely piecewise-smooth
non-differentiable 3D grid deformation. -/
theorem hemisphereTwist_isHomeomorph :
    IsHomeomorph
      (hemisphereTwist_isGridDeformation.mapsTo_domain_s₀.restrict
        (hemisphereTwist 1) hemisphereOmega hemisphereOmega) :=
  criterion_isHomeomorph hemisphereCompactDomain hemisphereGrid_isRegular
    hemisphereTwist_isGridDeformation

end Papers.arxiv_2609_18308
