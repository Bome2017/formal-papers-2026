module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import Papers.arxiv_2609_09198.DeltaDerivations
public import Papers.arxiv_2609_09198.LocalDerivations

/-!
# Local $\delta$-Derivations and Local Antiderivations

Formalization of the local $\delta$-derivation Lie subalgebra applications in Remark 2.9
(L250–257) of Zeyu Hao and Liangyun Chen, *Local derivations is a Lie algebra*
(`arXiv:2609.09198`, Israel J. Math., 2026):
- $\mathrm{Ref}_a(\mathrm{Der}(A) + \mathrm{Der}_{-1}(A))$ as a Lie subalgebra of
  $\mathrm{End}_{\mathbb{C}}(A)$;
- $\mathrm{Ref}_a\bigl(\sum_{\delta \in \mathbb{C}} \mathrm{Der}_\delta(A)\bigr)$ as a Lie
  subalgebra of $\mathrm{End}_{\mathbb{C}}(A)$.

All results in this file are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_09198.locDerAddAntiDerLieSubalgebra`
- `Papers.arxiv_2609_09198.toSubmodule_locDerAddAntiDerLieSubalgebra`
- `Papers.arxiv_2609_09198.mem_locDerAddAntiDerLieSubalgebra_iff`
- `Papers.arxiv_2609_09198.locSumDeltaDerLieSubalgebra`
- `Papers.arxiv_2609_09198.toSubmodule_locSumDeltaDerLieSubalgebra`
- `Papers.arxiv_2609_09198.mem_locSumDeltaDerLieSubalgebra_iff`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Remark 2.9 (unlabeled `\begin{rem}`, Section 2.2, L250–257) —
    `locDerAddAntiDerLieSubalgebra`, `locSumDeltaDerLieSubalgebra`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Local $\delta$-derivations and local antiderivations -/

section LocalDeltaDerivations

/-- The local version $\mathrm{Ref}_a(\mathrm{Der}(A) + \mathrm{Der}_{-1}(A))$ as a Lie
subalgebra of $\mathrm{End}_{\mathbb{C}}(A)$ for any finite-dimensional complex algebra `A`. -/
def locDerAddAntiDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A] :
    LieSubalgebra ℂ (Module.End ℂ A) :=
  reflexiveHullLieSubalgebra (derAddAntiDerLieSubalgebra ℂ A)

/-- Underlying submodule of `locDerAddAntiDerLieSubalgebra`. -/
theorem toSubmodule_locDerAddAntiDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A]
    [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A] :
    (locDerAddAntiDerLieSubalgebra A).toSubmodule =
      reflexiveHullSubmodule (derAddAntiDerLieSubalgebra ℂ A).toSubmodule :=
  toSubmodule_reflexiveHullLieSubalgebra (derAddAntiDerLieSubalgebra ℂ A)

/-- Membership characterization for `locDerAddAntiDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_locDerAddAntiDerLieSubalgebra_iff {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {Δ : Module.End ℂ A} :
    Δ ∈ locDerAddAntiDerLieSubalgebra A ↔
      Δ ∈ reflexiveHullSubmodule (derAddAntiDerLieSubalgebra ℂ A).toSubmodule :=
  mem_reflexiveHullLieSubalgebra_iff (derAddAntiDerLieSubalgebra ℂ A)

/-- The local version $\mathrm{Ref}_a\bigl(\sum_{\delta \in \mathbb{C}}
\mathrm{Der}_\delta(A)\bigr)$ as a Lie subalgebra of $\mathrm{End}_{\mathbb{C}}(A)$ for any
finite-dimensional complex algebra `A`. -/
def locSumDeltaDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A] :
    LieSubalgebra ℂ (Module.End ℂ A) :=
  reflexiveHullLieSubalgebra (sumDeltaDerLieSubalgebra ℂ A)

/-- Underlying submodule of `locSumDeltaDerLieSubalgebra`. -/
theorem toSubmodule_locSumDeltaDerLieSubalgebra (A : Type*) [NonUnitalNonAssocRing A]
    [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A] :
    (locSumDeltaDerLieSubalgebra A).toSubmodule =
      reflexiveHullSubmodule (sumDeltaDerLieSubalgebra ℂ A).toSubmodule :=
  toSubmodule_reflexiveHullLieSubalgebra (sumDeltaDerLieSubalgebra ℂ A)

/-- Membership characterization for `locSumDeltaDerLieSubalgebra`. -/
@[simp, grind =]
theorem mem_locSumDeltaDerLieSubalgebra_iff {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [SMulCommClass ℂ A A] [IsScalarTower ℂ A A] [FiniteDimensional ℂ A]
    {Δ : Module.End ℂ A} :
    Δ ∈ locSumDeltaDerLieSubalgebra A ↔
      Δ ∈ reflexiveHullSubmodule (sumDeltaDerLieSubalgebra ℂ A).toSubmodule :=
  mem_reflexiveHullLieSubalgebra_iff (sumDeltaDerLieSubalgebra ℂ A)

end LocalDeltaDerivations

end Papers.arxiv_2609_09198
