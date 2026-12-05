/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zeng, "Single Lie Brackets on Closed
   Manifolds", arXiv:2609.05958, https://arxiv.org/abs/2609.05958. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05958.CotangentFiberwise
public import Papers.arxiv_2609_05958.MainTheorem
public import TauCeti.Geometry.Manifold.Instances.AddCircle

/-!
# Cotangent-Bundle Poisson Bracket Representation and Closed-Manifold Examples

Formalization of Corollary 7.1 (`\label{cor:cotangent}`, lines 876–883) of Zeyu Zeng,
*Single Lie Brackets on Closed Manifolds* (`arXiv:2609.05958`,
`main.tex`), together with concrete closed-manifold instantiations
verifying that the standing hypotheses of Theorem 1.1 and Corollary 7.1 hold jointly on genuine
closed smooth manifolds in dimension one (`S¹`), dimension two (`T² = S¹ × S¹`), and disconnected
closed manifolds (`S¹ ⊔ S¹`).

## Main declarations

- `Cotangent.exists_poissonBracket_eq`: Corollary 7.1 (`\label{cor:cotangent}`): every smooth
  fiberwise linear function `F` on `T*M` over a closed smooth manifold `M` is a Poisson bracket
  `{G, H}` of two smooth fiberwise linear functions `G, H` on `T*M`.
- `Cotangent.exists_mlieBracket_eq_addCircle`,
  `Cotangent.exists_poissonBracket_eq_addCircle`: concrete specialization to the circle
  `AddCircle (2 * Real.pi)` (dimension `1`).
- `Cotangent.exists_mlieBracket_eq_torus2`,
  `Cotangent.exists_poissonBracket_eq_torus2`: concrete specialization to the two-torus
  `AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)` (dimension `2`).
- `Cotangent.exists_mlieBracket_eq_disjointUnion_addCircle`: concrete specialization to the
  disconnected two-component manifold `AddCircle (2 * Real.pi) ⊕ AddCircle (2 * Real.pi)`.

## Source correspondence

- Section 7, Corollary 7.1 (`\label{cor:cotangent}`, lines 876–883):
  `Cotangent.exists_poissonBracket_eq`.
-/

public section

open Filter Function Manifold Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_05958

open _root_.Manifold _root_.VectorField TauCeti TauCeti.CotangentBundle

namespace Cotangent

section Corollary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Corollary 7.1 (`\label{cor:cotangent}`):** Let `M` be a closed smooth manifold (compact and
without boundary, with no orientability or connectedness assumption). Every smooth fiberwise linear
function `F` on `T*M` can be written as `F = {G, H}`, where `G` and `H` are smooth fiberwise linear
functions on `T*M`. -/
theorem exists_poissonBracket_eq
    {F : CotangentBundle I M → ℝ}
    (hF_smooth : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F)
    (hF_lin : IsFiberwiseLinear F) :
    ∃ G H : CotangentBundle I M → ℝ,
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ G ∧ IsFiberwiseLinear G ∧
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ H ∧ IsFiberwiseLinear H ∧
      (symplecticForm I M).poissonBracket G H = F := by
  obtain ⟨X, hX⟩ := (isFiberwiseLinear_iff_exists_vectorField_of_compactSpace hF_smooth).1 hF_lin
  obtain ⟨Y, Z, hYZ⟩ := Papers.arxiv_2609_05958.exists_mlieBracket_eq X
  refine ⟨cotangentEval Z, cotangentEval Y,
    contMDiff_cotangentEval Z.contMDiff, isFiberwiseLinear_cotangentEval Z,
    contMDiff_cotangentEval Y.contMDiff, isFiberwiseLinear_cotangentEval Y, ?_⟩
  rw [← cotangentEval_mlieBracket_eq_poissonBracket_of_compactSpace Y Z, hYZ, hX]

end Corollary

section ClosedManifoldWitnesses

local instance instFactTwoPiPos : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩

/-- Concrete instantiation of Theorem 1.1 on the closed 1-manifold `S¹ = AddCircle (2 * π)`. -/
theorem exists_mlieBracket_eq_addCircle
    (X : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := AddCircle (2 * Real.pi))⟯) :
    ∃ Y Z : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := AddCircle (2 * Real.pi))⟯,
      VectorField.mlieBracket 𝓘(ℝ, ℝ) Y Z = ⇑X :=
  Papers.arxiv_2609_05958.exists_mlieBracket_eq X

/-- Concrete instantiation of Corollary 7.1 on `T*S¹` for `S¹ = AddCircle (2 * π)`. -/
theorem exists_poissonBracket_eq_addCircle
    {F : CotangentBundle 𝓘(ℝ, ℝ) (AddCircle (2 * Real.pi)) → ℝ}
    (hF_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F)
    (hF_lin : IsFiberwiseLinear F) :
    ∃ G H : CotangentBundle 𝓘(ℝ, ℝ) (AddCircle (2 * Real.pi)) → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞ G ∧ IsFiberwiseLinear G ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ) ∞ H ∧ IsFiberwiseLinear H ∧
      (symplecticForm 𝓘(ℝ, ℝ) (AddCircle (2 * Real.pi))).poissonBracket G H = F :=
  exists_poissonBracket_eq hF_smooth hF_lin

/-- Concrete instantiation of Theorem 1.1 on the closed connected 2-manifold
`T² = AddCircle (2 * π) × AddCircle (2 * π)` (`dim T² = 2`). -/
theorem exists_mlieBracket_eq_torus2
    (X : Cₛ^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ); ℝ × ℝ,
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (M := AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))⟯) :
    ∃ Y Z : Cₛ^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ); ℝ × ℝ,
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (M := AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))⟯,
      VectorField.mlieBracket (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) Y Z = ⇑X :=
  Papers.arxiv_2609_05958.exists_mlieBracket_eq X

/-- Concrete instantiation of Corollary 7.1 on `T*T²` for the closed 2-torus
`T² = AddCircle (2 * π) × AddCircle (2 * π)`. -/
theorem exists_poissonBracket_eq_torus2
    {F : CotangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) → ℝ}
    (hF_smooth : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ) ∞ F)
    (hF_lin : IsFiberwiseLinear F) :
    ∃ G H : CotangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) → ℝ,
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ) ∞ G ∧
      IsFiberwiseLinear G ∧
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)) 𝓘(ℝ) ∞ H ∧
      IsFiberwiseLinear H ∧
      (symplecticForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi))).poissonBracket G H = F :=
  exists_poissonBracket_eq hF_smooth hF_lin

/-- Concrete instantiation of Theorem 1.1 on the disconnected closed 1-manifold `S¹ ⊔ S¹`. -/
theorem exists_mlieBracket_eq_disjointUnion_addCircle
    (X : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ,
      TangentSpace 𝓘(ℝ, ℝ) (M := AddCircle (2 * Real.pi) ⊕ AddCircle (2 * Real.pi))⟯) :
    ∃ Y Z : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ,
      TangentSpace 𝓘(ℝ, ℝ) (M := AddCircle (2 * Real.pi) ⊕ AddCircle (2 * Real.pi))⟯,
      VectorField.mlieBracket 𝓘(ℝ, ℝ) Y Z = ⇑X :=
  Papers.arxiv_2609_05958.exists_mlieBracket_eq X

end ClosedManifoldWitnesses

end Cotangent

end Papers.arxiv_2609_05958
