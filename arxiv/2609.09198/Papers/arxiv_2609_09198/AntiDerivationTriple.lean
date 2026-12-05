module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import PaperLib.Algebra.NonAssociative.LeftAlia.Basic
public import Papers.arxiv_2609_09198.DeltaDerivations

/-!
# Lie Triple System Structure on Antiderivations

Formalization of the Lie triple system statement in Remark 2.9 (L258–261) of
Zeyu Hao and Liangyun Chen, *Local derivations is a Lie algebra* (`arXiv:2609.09198`, Israel J.
Math., 2026):
- the Lie triple bracket $[D_1, D_2, D_3] = [[D_1, D_2], D_3]$ on $\mathrm{End}_R(A)$;
- the Lie triple system structure on antiderivations $\mathrm{Der}_{-1}(A)$ under the restricted
  bracket $[[D_1, D_2], D_3]$.

All results in this file are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_09198.endLieTripleBracket`
- `Papers.arxiv_2609_09198.endLieTripleBracket_apply`
- `Papers.arxiv_2609_09198.isLieTripleSystem_endLieTripleBracket`
- `Papers.arxiv_2609_09198.endLieTripleBracket_mem_antiDerivationSubmodule`
- `Papers.arxiv_2609_09198.antiDerivationTripleBracket`
- `Papers.arxiv_2609_09198.coe_antiDerivationTripleBracket`
- `Papers.arxiv_2609_09198.isLieTripleSystem_antiDerivationTripleBracket`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Remark 2.9 (unlabeled `\begin{rem}`, Section 2.2, L258–261) —
    `endLieTripleBracket`, `isLieTripleSystem_endLieTripleBracket`,
    `endLieTripleBracket_mem_antiDerivationSubmodule`, `antiDerivationTripleBracket`,
    `isLieTripleSystem_antiDerivationTripleBracket`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

open PaperLib

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Lie triple system structure on antiderivations -/

section AntiDerivationTriple

/-- The Lie triple bracket $(x, y, z) \mapsto [[x, y], z]$ on `Module.End R A`. -/
def endLieTripleBracket (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    Module.End R A →ₗ[R] Module.End R A →ₗ[R] Module.End R A →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦ ⁅⁅x, y⁆, z⁆
        map_add' := fun _ _ ↦ lie_add _ _ _
        map_smul' := fun _ _ ↦ lie_smul _ _ _ })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_lie])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_lie])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [lie_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [lie_smul])

/-- Evaluation of `endLieTripleBracket`. -/
@[simp]
theorem endLieTripleBracket_apply (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    (x y z : Module.End R A) :
    endLieTripleBracket R A x y z = ⁅⁅x, y⁆, z⁆ :=
  (rfl)

/-- The Lie triple bracket $[[x, y], z]$ on `Module.End R A` defines a Lie triple system. -/
theorem isLieTripleSystem_endLieTripleBracket (R A : Type*) [CommRing R] [AddCommGroup A]
    [Module R A] :
    LeftAlia.IsLieTripleSystem (endLieTripleBracket R A) := by
  rw [LeftAlia.isLieTripleSystem_def]
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun a b x y z ↦ ?_⟩
  · simp [lie_self]
  · simp only [endLieTripleBracket_apply]
    have hj := lie_jacobi x y z
    rw [← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y, ← lie_skew ⁅x, y⁆ z]
    rw [← neg_add, ← neg_add, neg_eq_zero]
    simpa [add_comm, add_left_comm, add_assoc] using hj
  · simp only [endLieTripleBracket_apply]
    rw [leibniz_lie ⁅a, b⁆ ⁅x, y⁆ z, leibniz_lie ⁅a, b⁆ x y, add_lie]

/-- Closure of the antiderivation submodule $\mathrm{Der}_{-1}(A)$ under the Lie triple bracket
`endLieTripleBracket`. -/
theorem endLieTripleBracket_mem_antiDerivationSubmodule {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {D₁ D₂ D₃ : Module.End R A}
    (h₁ : D₁ ∈ NonAssocRing.deltaDerivationSubmodule R A (-1))
    (h₂ : D₂ ∈ NonAssocRing.deltaDerivationSubmodule R A (-1))
    (h₃ : D₃ ∈ NonAssocRing.deltaDerivationSubmodule R A (-1)) :
    endLieTripleBracket R A D₁ D₂ D₃ ∈ NonAssocRing.deltaDerivationSubmodule R A (-1) :=
  lieTriple_mem_antiDerivationSubmodule h₁ h₂ h₃

/-- The restricted Lie triple bracket $(D_1, D_2, D_3) \mapsto [[D_1, D_2], D_3]$ on the
submodule of antiderivations $\mathrm{Der}_{-1}(A)$. -/
def antiDerivationTripleBracket (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    NonAssocRing.deltaDerivationSubmodule R A (-1) →ₗ[R]
      NonAssocRing.deltaDerivationSubmodule R A (-1) →ₗ[R]
      NonAssocRing.deltaDerivationSubmodule R A (-1) →ₗ[R]
      NonAssocRing.deltaDerivationSubmodule R A (-1) :=
  LinearMap.mk₂ R
    (fun x y ↦
      { toFun := fun z ↦
          ⟨⁅⁅x.1, y.1⁆, z.1⁆,
            lieTriple_mem_antiDerivationSubmodule x.2 y.2 z.2⟩
        map_add' := fun _ _ ↦ Subtype.ext <| by simp [lie_add]
        map_smul' := fun _ _ ↦ Subtype.ext <| by simp [lie_smul] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by simp [add_lie])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by simp [smul_lie])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by simp [lie_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by simp [lie_smul])

/-- Coercion of `antiDerivationTripleBracket` to `Module.End R A`. -/
@[simp]
theorem coe_antiDerivationTripleBracket (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (x y z : NonAssocRing.deltaDerivationSubmodule R A (-1)) :
    ((antiDerivationTripleBracket R A x y z : Module.End R A)) =
      ⁅⁅(x : Module.End R A), (y : Module.End R A)⁆, (z : Module.End R A)⁆ :=
  (rfl)

/-- The antiderivation submodule $\mathrm{Der}_{-1}(A)$ forms a Lie triple system under the
bracket $[[D_1, D_2], D_3]$. -/
theorem isLieTripleSystem_antiDerivationTripleBracket (R A : Type*) [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    LeftAlia.IsLieTripleSystem (antiDerivationTripleBracket R A) := by
  have h := (LeftAlia.isLieTripleSystem_def (endLieTripleBracket R A)).mp
    (isLieTripleSystem_endLieTripleBracket R A)
  rw [LeftAlia.isLieTripleSystem_def]
  refine ⟨fun x y ↦ Subtype.ext ?_, fun x y z ↦ Subtype.ext ?_,
    fun a b x y z ↦ Subtype.ext ?_⟩
  · simp
  · simpa using h.2.1 x.1 y.1 z.1
  · simpa using h.2.2 a.1 b.1 x.1 y.1 z.1

end AntiDerivationTriple

end Papers.arxiv_2609_09198
