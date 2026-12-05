module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import PaperLib.Algebra.NonAssociative.InvertibleLeibniz
public import Papers.arxiv_2609_09198.InvertibleMappings
import Mathlib.Algebra.CharZero.Infinite

/-!
# Nilpotency Criteria from Invertible Local and Leibniz Derivations

Formalization of the nilpotency criteria and literature syntheses in Remark 2.23 of
Zeyu Hao and Liangyun Chen, *Local derivations is a Lie algebra* (`arXiv:2609.09198`,
Israel J. Math., 2026), together with characteristic-`2` sharpness recalls.

Combining Theorem 2.18 (`exists_isUnit_localDerivation_iff`) and Theorem 2.22
(`exists_isUnit_localLeibnizDer_iff`, `exists_isUnit_localLeftLeibnizDer_iff`) from
`Papers.arxiv_2609_09198.InvertibleMappings` with the characteristic-zero literature criteria
in `PaperLib.Algebra.NonAssociative.InvertibleLeibniz`:
1. **Lie algebras**: Jacobson (1955) for ordinary and local derivations, and Moens (2013) for
   Leibniz and local Leibniz derivations.
2. **Malcev, commutative Jordan, and `(-1, 1)`-algebras**: Kaygorodov–Popov (2016) for left
   Leibniz and local left Leibniz derivations.
3. **Characteristic-`2` sharpness**: characteristic-`2` sharpness recalls showing `CharZero K` is
   necessary in the Lie, Malcev, commutative Jordan, and `(-1, 1)` criteria.

Jacobson's 1955 theorem, Moens' 2013 theorem for Lie algebras, the Kaygorodov–Popov (2016)
theorems for commutative Jordan and `(-1, 1)`-algebras, and the characteristic-`2` sharpness
recalls are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`); only the Malcev algebra case of Kaygorodov–Popov (2016) invokes the registered
published `megatheorem` `MalcevAlgebra.isNilpotent_of_exists_isUnit_leftLeibnizDer` in
`PaperLib.Algebra.NonAssociative.InvertibleLeibniz`.

## Main declarations (in `Papers.arxiv_2609_09198`)

- `jacobson_isNilpotent_of_exists_isUnit_derivation`
- `isNilpotent_of_exists_isUnit_localDerivation_lie`
- `isNilpotent_of_exists_isUnit_localLieDer`
- `moens_isNilpotent_iff_exists_isUnit_leibnizDer`
- `isNilpotent_iff_exists_isUnit_localLeibnizDer`
- `kaygorodovPopov_malcev_isNilpotent_iff_exists_isUnit_leftLeibnizDer`
- `malcev_isNilpotent_iff_exists_isUnit_localLeftLeibnizDer`
- `kaygorodovPopov_commJordan_isNilpotent_iff_exists_isUnit_leftLeibnizDer`
- `commJordan_isNilpotent_iff_exists_isUnit_localLeftLeibnizDer`
- `kaygorodovPopov_isMinusOneOne_isNilpotent_iff_exists_isUnit_leftLeibnizDer`
- `isMinusOneOne_isNilpotent_iff_exists_isUnit_localLeftLeibnizDer`
- `charTwoNonNilp_exists_isUnit_leibnizDer_and_not_isNilpotent`
- `charTwoNonNilp_malcev_sharpness`
- `zmod2_jordan_minusOneOne_sharpness`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Remark 2.23 (L608–614) — Jacobson (1955), Moens (2013), and Kaygorodov–Popov (2016)
    nilpotency criteria for invertible derivations, Leibniz derivations, and local Leibniz
    derivations, together with characteristic-`2` sharpness recalls.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

open PaperLib

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Jacobson (1955) and Moens (2013) for Lie algebras (Remark 2.23) -/

section LieNilpotencyCriteria

private def commutatorRingLinearEquiv (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    CommutatorRing L ≃ₗ[K] L where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Jacobson (1955)** for `TauCeti.derivationLieAlgebra`: a finite-dimensional Lie algebra `L`
over a characteristic-zero field `K` admitting an invertible derivation is nilpotent. -/
theorem jacobson_isNilpotent_of_exists_isUnit_derivation {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : ∃ D ∈ TauCeti.derivationLieAlgebra K (CommutatorRing L), IsUnit D) :
    LieRing.IsNilpotent L :=
  LieAlgebra.isNilpotent_of_exists_isUnit_derivationLieAlgebra h

/-- Combining Theorem 2.18 (`exists_isUnit_localDerivation_iff`) with Jacobson (1955): a
finite-dimensional Lie algebra `L` over a characteristic-zero field `K` admitting an invertible
local derivation is nilpotent. -/
theorem isNilpotent_of_exists_isUnit_localDerivation_lie {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : ∃ Δ ∈ NonAssocRing.localDerivationSubmodule K (CommutatorRing L), IsUnit Δ) :
    LieRing.IsNilpotent L := by
  have _ : FiniteDimensional K (CommutatorRing L) :=
    Module.Finite.equiv (commutatorRingLinearEquiv K L).symm
  exact jacobson_isNilpotent_of_exists_isUnit_derivation
    ((exists_isUnit_localDerivation_iff (K := K) (A := CommutatorRing L)).mp h)

/-- Combining Theorem 2.18 (`exists_isUnit_localLieDer_iff`) with Jacobson (1955): a
finite-dimensional Lie algebra `L` over a characteristic-zero field `K` admitting an invertible
local Lie derivation in `reflexiveHullSubmodule (lieDerSubalgebra K L).toSubmodule` is
nilpotent. -/
theorem isNilpotent_of_exists_isUnit_localLieDer {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (h : ∃ Δ ∈ reflexiveHullSubmodule (lieDerSubalgebra K L).toSubmodule, IsUnit Δ) :
    LieRing.IsNilpotent L := by
  obtain ⟨D, hD, hDu⟩ := exists_isUnit_localLieDer_iff.mp h
  exact jacobson_isNilpotent_of_exists_isUnit_derivation
    ⟨D, mem_lieDerSubalgebra_iff_mem_derivationLieAlgebra_commutatorRing.mp hD, hDu⟩

/-- **Moens (2013)**: a finite-dimensional Lie algebra `L` over a characteristic-zero field `K` is
nilpotent if and only if `CommutatorRing L` admits an invertible Leibniz derivation. -/
theorem moens_isNilpotent_iff_exists_isUnit_leibnizDer {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    LieRing.IsNilpotent L ↔ ∃ D ∈ leibnizDerSet K (CommutatorRing L), IsUnit D :=
  LieAlgebra.isNilpotent_iff_exists_isUnit_leibnizDer

/-- Combining Moens (2013) with Theorem 2.22 (`exists_isUnit_localLeibnizDer_iff`): a
finite-dimensional Lie algebra `L` over a characteristic-zero field `K` is nilpotent if and only if
it admits an invertible local Leibniz derivation of some order $n \ge 2$. -/
theorem isNilpotent_iff_exists_isUnit_localLeibnizDer {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    LieRing.IsNilpotent L ↔ ∃ Δ ∈ localLeibnizDerSet K (CommutatorRing L), IsUnit Δ := by
  have _ : FiniteDimensional K (CommutatorRing L) :=
    Module.Finite.equiv (commutatorRingLinearEquiv K L).symm
  exact moens_isNilpotent_iff_exists_isUnit_leibnizDer.trans
    (exists_isUnit_localLeibnizDer_iff (K := K) (A := CommutatorRing L)).symm

end LieNilpotencyCriteria

/-! ### 2. Kaygorodov–Popov (2016) for Malcev, commutative Jordan, and `(-1, 1)`-algebras -/

section NonAssociativeNilpotencyCriteria

private def malcevBracketRingLinearEquiv (K M : Type*) [CommRing K] [MalcevRing M]
    [MalcevAlgebra K M] : MalcevBracketRing M ≃ₗ[K] M where
  toFun := MalcevBracketRing.toMalcev
  invFun := MalcevBracketRing.of
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Kaygorodov–Popov (2016), Malcev case**: a finite-dimensional Malcev algebra `M` over a
characteristic-zero field `K` is nilpotent if and only if `MalcevBracketRing M` admits an
invertible left Leibniz derivation. -/
theorem kaygorodovPopov_malcev_isNilpotent_iff_exists_isUnit_leftLeibnizDer
    {K M : Type*} [Field K] [CharZero K] [MalcevRing M] [MalcevAlgebra K M]
    [FiniteDimensional K M] :
    NonAssocAlgebra.IsNilpotent K (MalcevBracketRing M) ↔
      ∃ D ∈ leftLeibnizDerSet K (MalcevBracketRing M), IsUnit D :=
  MalcevAlgebra.isNilpotent_iff_exists_isUnit_leftLeibnizDer

/-- Combining Kaygorodov–Popov (2016) with Theorem 2.22 (`exists_isUnit_localLeftLeibnizDer_iff`):
a finite-dimensional Malcev algebra `M` over a characteristic-zero field `K` is nilpotent if and
only if `MalcevBracketRing M` admits an invertible local left Leibniz derivation of some order
$n \ge 2$. -/
theorem malcev_isNilpotent_iff_exists_isUnit_localLeftLeibnizDer
    {K M : Type*} [Field K] [CharZero K] [MalcevRing M] [MalcevAlgebra K M]
    [FiniteDimensional K M] :
    NonAssocAlgebra.IsNilpotent K (MalcevBracketRing M) ↔
      ∃ Δ ∈ localLeftLeibnizDerSet K (MalcevBracketRing M), IsUnit Δ := by
  have _ : FiniteDimensional K (MalcevBracketRing M) :=
    Module.Finite.equiv (malcevBracketRingLinearEquiv K M).symm
  exact kaygorodovPopov_malcev_isNilpotent_iff_exists_isUnit_leftLeibnizDer.trans
    (exists_isUnit_localLeftLeibnizDer_iff (K := K) (A := MalcevBracketRing M)).symm

/-- **Kaygorodov–Popov (2016), commutative Jordan case**: a finite-dimensional commutative Jordan
algebra `J` over a characteristic-zero field `K` is nilpotent if and only if `J` admits an
invertible left Leibniz derivation. -/
theorem kaygorodovPopov_commJordan_isNilpotent_iff_exists_isUnit_leftLeibnizDer
    {K J : Type*} [Field K] [CharZero K] [NonUnitalNonAssocCommRing J] [Module K J]
    [SMulCommClass K J J] [IsScalarTower K J J] [IsCommJordan J] [FiniteDimensional K J] :
    NonAssocAlgebra.IsNilpotent K J ↔ ∃ D ∈ leftLeibnizDerSet K J, IsUnit D :=
  CommJordan.isNilpotent_iff_exists_isUnit_leftLeibnizDer

/-- Combining Kaygorodov–Popov (2016) with Theorem 2.22 (`exists_isUnit_localLeftLeibnizDer_iff`):
a finite-dimensional commutative Jordan algebra `J` over a characteristic-zero field `K` is
nilpotent if and only if it admits an invertible local left Leibniz derivation of some order
$n \ge 2$. -/
theorem commJordan_isNilpotent_iff_exists_isUnit_localLeftLeibnizDer
    {K J : Type*} [Field K] [CharZero K] [NonUnitalNonAssocCommRing J] [Module K J]
    [SMulCommClass K J J] [IsScalarTower K J J] [IsCommJordan J] [FiniteDimensional K J] :
    NonAssocAlgebra.IsNilpotent K J ↔ ∃ Δ ∈ localLeftLeibnizDerSet K J, IsUnit Δ :=
  kaygorodovPopov_commJordan_isNilpotent_iff_exists_isUnit_leftLeibnizDer.trans
    (exists_isUnit_localLeftLeibnizDer_iff (K := K) (A := J)).symm

/-- **Kaygorodov–Popov (2016), `(-1, 1)` case**: a finite-dimensional `(-1, 1)`-algebra `A` over a
characteristic-zero field `K` is nilpotent if and only if `A` admits an invertible left Leibniz
derivation. -/
theorem
    kaygorodovPopov_isMinusOneOne_isNilpotent_iff_exists_isUnit_leftLeibnizDer
    {K A : Type*} [Field K] [CharZero K] [NonUnitalNonAssocRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A] [FiniteDimensional K A]
    (hA : NonAssocRing.IsMinusOneOne A) :
    NonAssocAlgebra.IsNilpotent K A ↔ ∃ D ∈ leftLeibnizDerSet K A, IsUnit D :=
  NonAssocRing.isNilpotent_iff_exists_isUnit_leftLeibnizDer_of_isMinusOneOne hA

/-- Combining Kaygorodov–Popov (2016) with Theorem 2.22 (`exists_isUnit_localLeftLeibnizDer_iff`):
a finite-dimensional `(-1, 1)`-algebra `A` over a characteristic-zero field `K` is nilpotent if and
only if it admits an invertible local left Leibniz derivation of some order $n \ge 2$. -/
theorem isMinusOneOne_isNilpotent_iff_exists_isUnit_localLeftLeibnizDer
    {K A : Type*} [Field K] [CharZero K] [NonUnitalNonAssocRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A] [FiniteDimensional K A]
    (hA : NonAssocRing.IsMinusOneOne A) :
    NonAssocAlgebra.IsNilpotent K A ↔ ∃ Δ ∈ localLeftLeibnizDerSet K A, IsUnit Δ :=
  (kaygorodovPopov_isMinusOneOne_isNilpotent_iff_exists_isUnit_leftLeibnizDer hA).trans
    (exists_isUnit_localLeftLeibnizDer_iff (K := K) (A := A)).symm

end NonAssociativeNilpotencyCriteria

/-! ### 3. Characteristic-`2` sharpness recalls -/

section CharacteristicTwoSharpness

/-- Characteristic-`2` sharpness recall for Lie algebras: `LieAlgebra.CharTwoNonNilp` over `ZMod 2`
admits an invertible Leibniz derivation on `CommutatorRing` yet is not nilpotent. -/
theorem charTwoNonNilp_exists_isUnit_leibnizDer_and_not_isNilpotent :
    (∃ D ∈ leibnizDerSet (ZMod 2) (CommutatorRing LieAlgebra.CharTwoNonNilp), IsUnit D) ∧
      ¬ LieRing.IsNilpotent LieAlgebra.CharTwoNonNilp :=
  LieAlgebra.charTwoNonNilp_exists_isUnit_leibnizDer_and_not_isNilpotent

section CharTwoMalcevRecall

attribute [local instance] MalcevAlgebra.instMalcevRingCharTwoNonNilp
  MalcevAlgebra.instMalcevAlgebraCharTwoNonNilp

/-- Characteristic-`2` sharpness recall for Malcev algebras: `LieAlgebra.CharTwoNonNilp` viewed as a
Malcev algebra over `ZMod 2` admits an invertible left Leibniz derivation yet is not nilpotent. -/
theorem charTwoNonNilp_malcev_sharpness :
    (∃ D ∈ leftLeibnizDerSet (ZMod 2) (MalcevBracketRing LieAlgebra.CharTwoNonNilp), IsUnit D) ∧
      ¬ NonAssocAlgebra.IsNilpotent (ZMod 2) (MalcevBracketRing LieAlgebra.CharTwoNonNilp) :=
  MalcevAlgebra.charTwoNonNilp_exists_isUnit_leftLeibnizDer_and_not_isNilpotent

end CharTwoMalcevRecall

/-- Characteristic-`2` sharpness recall for commutative Jordan and `(-1, 1)`-algebras: `ZMod 2`
is commutative Jordan and `(-1, 1)`, admits an invertible left Leibniz derivation, and is not
nilpotent. -/
theorem zmod2_jordan_minusOneOne_sharpness :
    IsCommJordan (ZMod 2) ∧
      NonAssocRing.IsMinusOneOne (ZMod 2) ∧
      (∃ D ∈ leftLeibnizDerSet (ZMod 2) (ZMod 2), IsUnit D) ∧
      ¬ NonAssocAlgebra.IsNilpotent (ZMod 2) (ZMod 2) :=
  NonAssocRing.zmod2_jordan_minusOneOne_sharpness

end CharacteristicTwoSharpness

end Papers.arxiv_2609_09198
