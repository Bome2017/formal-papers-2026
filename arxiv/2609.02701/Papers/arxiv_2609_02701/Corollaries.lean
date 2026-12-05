module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Harlander, Maizie Quatrone, "Circuit
   Decomposition for Triangulations of Surfaces", arXiv:2609.02701v1,
   https://arxiv.org/abs/2609.02701v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02701.Cohomology
public import Papers.arxiv_2609_02701.SphereSimpleConn
public import Papers.arxiv_2609_02701.Witnesses

/-!
# Corollaries 1 and 2 and Witness Applications

Formalization of Corollary 1 ($3$-divisible $2$-spheres) and Corollary 2 ($3$-divisible projective
planes) from Jens Harlander and Maizie Quatrone, *Circuit Decompositions for Triangulations of
Surfaces* (`arXiv:2609.02701`), together with concrete witness applications on `rp2Div3` and
`torus12`, under standard Lean axioms.

## Source correspondence

- Corollary 1 (`main.tex`, lines 279--284,
  `\label{j_sphere_corollary}`): `exists_twoCircuitDecomposition_of_isSphereTriangulation`,
  `exists_isWeakSurfaceLabeling_of_isSphereTriangulation`,
  `thetaCohomologyClass_eq_zero_of_isSphereTriangulation`.
- Corollary 2 (`main.tex`, lines 325--330):
  `exists_twoCircuitDecomposition_of_isProjectivePlaneTriangulation`,
  `exists_isWeakSurfaceLabeling_of_isProjectivePlaneTriangulation`.
- Witness corollaries: `exists_twoCircuitDecomposition_rp2Div3`,
  `thetaCohomologyClass_torus12_ne_zero`.
-/

public section

namespace Papers.arxiv_2609_02701

open AbstractSimplicialComplex

/-! ### 1. Corollary 1: $3$-Divisible $2$-Spheres -/

section Corollary1

variable {ι : Type*}

/-- On a $3$-divisible combinatorial $2$-sphere triangulation `K` equipped with an orientation `o`,
the singular cohomology obstruction $\theta(K) \in H^1(|K|; \mathbb{Z}_3)$ vanishes. -/
theorem thetaCohomologyClass_eq_zero_of_isSphereTriangulation {ι : Type} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (hS : K.IsSphereTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (v₀ : ι) :
    thetaCohomologyClass (isSphereTriangulation_iff.mp hS).1 hdiv ho v₀ = 0 :=
  (thetaCohomologyClass_eq_zero_iff_thetaHom_eq_one (isSphereTriangulation_iff.mp hS).1 hdiv ho
    v₀).mpr (thetaHom_eq_one_of_isSphereTriangulation hS hdiv ho v₀)

/-- **Corollary 1** (`main.tex`, lines 279--284,
`\label{j_sphere_corollary}`): Every $3$-divisible combinatorial $2$-sphere triangulation admits a
$2$-circuit decomposition. -/
theorem exists_twoCircuitDecomposition_of_isSphereTriangulation {K : AbstractSimplicialComplex ι}
    (hS : K.IsSphereTriangulation) (hdiv : IsDivisibleInDim K 3 2) :
    ∃ C : Set (CyclicVertexSeq ι), IsKCircuitDecomposition K 2 C := by
  obtain ⟨hK, hori, -⟩ := isSphereTriangulation_iff.mp hS
  obtain ⟨o, ho⟩ := (isCombinatoriallyOrientable_iff_exists_isCombOrientation K).mp hori
  let v₀ : ι := hK.isSurfaceTriangulation.nonempty.some
  exact (thetaHom_eq_one_iff_exists_twoCircuitDecomposition hK hdiv ho v₀).mp
    (thetaHom_eq_one_of_isSphereTriangulation hS hdiv ho v₀)

/-- Every $3$-divisible combinatorial $2$-sphere triangulation admits a weak surface labeling. -/
theorem exists_isWeakSurfaceLabeling_of_isSphereTriangulation {K : AbstractSimplicialComplex ι}
    (hS : K.IsSphereTriangulation) (hdiv : IsDivisibleInDim K 3 2) :
    ∃ lam : Sym2 ι → ZMod 3, IsWeakSurfaceLabeling K lam :=
  (exists_twoCircuitDecomposition_iff_exists_isWeakSurfaceLabeling
    (isSphereTriangulation_iff.mp hS).1 hdiv).mp
    (exists_twoCircuitDecomposition_of_isSphereTriangulation hS hdiv)

end Corollary1

/-! ### 2. Corollary 2: $3$-Divisible Projective Planes -/

section Corollary2

variable {ι : Type*}

/-- **Corollary 2** (`main.tex`, lines 325--330):
Every $3$-divisible combinatorial projective plane triangulation admits a $2$-circuit
decomposition. -/
theorem exists_twoCircuitDecomposition_of_isProjectivePlaneTriangulation
    {K : AbstractSimplicialComplex ι} (hP : K.IsProjectivePlaneTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) :
    ∃ C : Set (CyclicVertexSeq ι), IsKCircuitDecomposition K 2 C := by
  obtain ⟨hK, hnon, -⟩ := isProjectivePlaneTriangulation_iff.mp hP
  obtain ⟨hS, hdivCov⟩ := isSphereTriangulation_and_divisible_orientableDoubleCover hP hdiv
  exact (exists_twoCircuitDecomposition_iff_orientableDoubleCover hK hnon hdiv).mpr
    (exists_twoCircuitDecomposition_of_isSphereTriangulation hS hdivCov)

/-- Every $3$-divisible combinatorial projective plane triangulation admits a weak surface
labeling. -/
theorem exists_isWeakSurfaceLabeling_of_isProjectivePlaneTriangulation
    {K : AbstractSimplicialComplex ι} (hP : K.IsProjectivePlaneTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) :
    ∃ lam : Sym2 ι → ZMod 3, IsWeakSurfaceLabeling K lam :=
  (exists_twoCircuitDecomposition_iff_exists_isWeakSurfaceLabeling
    (isProjectivePlaneTriangulation_iff.mp hP).1 hdiv).mp
    (exists_twoCircuitDecomposition_of_isProjectivePlaneTriangulation hP hdiv)

end Corollary2

/-! ### 3. Concrete Witness Corollaries -/

section WitnessCorollaries

/-- The concrete $11$-vertex $3$-divisible projective plane triangulation `rp2Div3` admits a
$2$-circuit decomposition (by Corollary 2), jointly witnessing the hypotheses of Theorem 1,
Theorem 6, and Corollary 2 on a non-orientable surface. -/
theorem exists_twoCircuitDecomposition_rp2Div3 :
    ∃ C : Set (CyclicVertexSeq (Fin 11)), IsKCircuitDecomposition rp2Div3 2 C :=
  exists_twoCircuitDecomposition_of_isProjectivePlaneTriangulation
    isProjectivePlaneTriangulation_rp2Div3 isDivisibleInDim_rp2Div3

/-- The singular cohomology obstruction class $\theta(\mathrm{torus12}) \in
H^1(|\mathrm{torus12}|; \mathbb{Z}_3)$ is nonzero, witnessing a genuine $3$-divisible torus with
nontrivial cohomological obstruction. -/
theorem thetaCohomologyClass_torus12_ne_zero :
    thetaCohomologyClass isClosedSurfaceTriangulation_torus12 isDivisibleInDim_torus12
      isCombOrientation_torus12Orient 0 ≠ 0 :=
  mt (thetaCohomologyClass_eq_zero_iff_thetaHom_eq_one isClosedSurfaceTriangulation_torus12
    isDivisibleInDim_torus12 isCombOrientation_torus12Orient 0).mp thetaHom_torus12_ne_one

end WitnessCorollaries

end Papers.arxiv_2609_02701
