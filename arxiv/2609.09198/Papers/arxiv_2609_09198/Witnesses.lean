module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Hao, Liangyun Chen, "Local derivations
   is a Lie algebra", arXiv:2609.09198, https://arxiv.org/abs/2609.09198. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_09198/README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.Malcev.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2609_09198.LeibnizDefs
public import TauCeti.Algebra.Lie.Heisenberg.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Complex Non-Vacuity Witnesses for Section 2.4 and Remark 2.23

Unconditional finite-dimensional complex intended-domain non-vacuity witnesses for Section 2.4 and
Remark 2.23 of Zeyu Hao and Liangyun Chen, *Local derivations is a Lie algebra*
(`arXiv:2609.09198`, Israel J. Math., 2026), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Lie case**: `TauCeti.heisenberg ℂ` is finite-dimensional, non-abelian, nilpotent, and admits
   an invertible grading derivation (and hence an invertible local derivation and an invertible
   local Leibniz derivation).
2. **Malcev case**: viewing `TauCeti.heisenberg ℂ` as a complex Malcev algebra,
   `MalcevBracketRing (TauCeti.heisenberg ℂ)` is nontrivial, finite-dimensional, has nonzero
   multiplication, is nilpotent, and admits an invertible local left Leibniz derivation.
3. **Commutative Jordan and `(-1, 1)` cases**: the two-dimensional complex evolution algebra
   `EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)` is nontrivial,
   finite-dimensional, has nonzero multiplication, is associative, commutative Jordan, `(-1, 1)`,
   and nilpotent, and admits both an invertible grading derivation (`e₀ ↦ e₀, e₁ ↦ 2 e₁`) and an
   invertible local left Leibniz derivation.

## Main declarations (in `Papers.arxiv_2609_09198`)

- `heisenberg_complex_nilpotent_localDerivation_witness`
- `heisenberg_complex_malcev_localLeftLeibniz_witness`
- `nilpotentPathTwo_complex_jordan_minusOneOne_witness`

## Source correspondence

- `Local_derivations_is_a_Lie_algebra_final.tex`
  (`arXiv:2609.09198`):
  - Non-vacuity witnesses for Section 2.4 and Remark 2.23 (L608–614) —
    `heisenberg_complex_nilpotent_localDerivation_witness`,
    `heisenberg_complex_malcev_localLeftLeibniz_witness`,
    `nilpotentPathTwo_complex_jordan_minusOneOne_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09198

open PaperLib

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Complex Heisenberg Lie algebra witness -/

section HeisenbergLieWitness

private def commutatorRingLinearEquiv (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    CommutatorRing L ≃ₗ[K] L where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def heisenbergZShift (c : ℂ) : Module.End ℂ (TauCeti.heisenberg ℂ) where
  toFun A := A + (c * (A : Matrix (Fin 3) (Fin 3) ℂ) 0 2) • TauCeti.heisenbergZ ℂ
  map_add' A B := Subtype.ext (Matrix.ext fun i j ↦ by
    simp [Matrix.single_apply]; split_ifs <;> ring)
  map_smul' r A := Subtype.ext (Matrix.ext fun i j ↦ by simp; ring)

private noncomputable def heisenbergGradingDeriv :
    Module.End ℂ (CommutatorRing (TauCeti.heisenberg ℂ)) :=
  (commutatorRingLinearEquiv ℂ (TauCeti.heisenberg ℂ)).symm.conj (heisenbergZShift 1)

private theorem heisenbergGradingDeriv_mem_derivationLieAlgebra :
    heisenbergGradingDeriv ∈
      TauCeti.derivationLieAlgebra ℂ (CommutatorRing (TauCeti.heisenberg ℂ)) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  intro A B
  let A' : TauCeti.heisenberg ℂ := A
  let B' : TauCeti.heisenberg ℂ := B
  change heisenbergZShift 1 ⁅A', B'⁆ =
    ⁅heisenbergZShift 1 A', B'⁆ + ⁅A', heisenbergZShift 1 B'⁆
  have hL : ⁅heisenbergZShift 1 A', B'⁆ = ⁅A', B'⁆ := by
    change ⁅A' + (1 * (A' : Matrix (Fin 3) (Fin 3) ℂ) 0 2) • TauCeti.heisenbergZ ℂ, B'⁆ = _
    rw [add_lie, smul_lie, TauCeti.heisenbergZ_lie, smul_zero, add_zero]
  have hR : ⁅A', heisenbergZShift 1 B'⁆ = ⁅A', B'⁆ := by
    change ⁅A', B' + (1 * (B' : Matrix (Fin 3) (Fin 3) ℂ) 0 2) • TauCeti.heisenbergZ ℂ⁆ = _
    rw [lie_add, lie_smul, TauCeti.lie_heisenbergZ, smul_zero, add_zero]
  rw [hL, hR, TauCeti.lie_eq_smul_heisenbergZ A' B']
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  simp [heisenbergZShift]

private theorem isUnit_heisenbergGradingDeriv : IsUnit heisenbergGradingDeriv := by
  let Dinv : Module.End ℂ (CommutatorRing (TauCeti.heisenberg ℂ)) :=
    (commutatorRingLinearEquiv ℂ (TauCeti.heisenberg ℂ)).symm.conj (heisenbergZShift (-2⁻¹))
  refine ⟨⟨heisenbergGradingDeriv, Dinv, ?_, ?_⟩, rfl⟩
  · ext A
    let A' : TauCeti.heisenberg ℂ := A
    change heisenbergZShift 1 (heisenbergZShift (-2⁻¹) A') = A'
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    simp [heisenbergZShift, Matrix.single_apply]
    split_ifs <;> ring
  · ext A
    let A' : TauCeti.heisenberg ℂ := A
    change heisenbergZShift (-2⁻¹) (heisenbergZShift 1 A') = A'
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    simp [heisenbergZShift, Matrix.single_apply]
    split_ifs <;> ring

/-- Unconditional intended-domain non-vacuity witness for Section 2.4 and Remark 2.23 (Lie case):
the complex Heisenberg Lie algebra `TauCeti.heisenberg ℂ` is finite-dimensional, non-abelian,
nilpotent, and admits an invertible derivation (and hence an invertible local derivation and an
invertible local Leibniz derivation). -/
theorem heisenberg_complex_nilpotent_localDerivation_witness :
    FiniteDimensional ℂ (TauCeti.heisenberg ℂ) ∧
      ¬ IsLieAbelian (TauCeti.heisenberg ℂ) ∧
      LieRing.IsNilpotent (TauCeti.heisenberg ℂ) ∧
      (∃ D ∈ TauCeti.derivationLieAlgebra ℂ (CommutatorRing (TauCeti.heisenberg ℂ)), IsUnit D) ∧
      (∃ Δ ∈ NonAssocRing.localDerivationSubmodule ℂ (CommutatorRing (TauCeti.heisenberg ℂ)),
        IsUnit Δ) ∧
      (∃ Δ ∈ localLeibnizDerSet ℂ (CommutatorRing (TauCeti.heisenberg ℂ)), IsUnit Δ) := by
  have hD_mem := heisenbergGradingDeriv_mem_derivationLieAlgebra
  have hD_unit := isUnit_heisenbergGradingDeriv
  have hD_loc : heisenbergGradingDeriv ∈
      NonAssocRing.localDerivationSubmodule ℂ (CommutatorRing (TauCeti.heisenberg ℂ)) :=
    NonAssocRing.derivationLieAlgebra_toSubmodule_le_localDerivationSubmodule _ _ hD_mem
  have hD_leib2 : heisenbergGradingDeriv ∈
      leibnizDerSubmodule ℂ (CommutatorRing (TauCeti.heisenberg ℂ)) 2 :=
    (NonAssocRing.leibnizDerSubmodule_two_eq_derivation ℂ _).ge hD_mem
  have hD_locLeib : heisenbergGradingDeriv ∈
      localLeibnizDerSet ℂ (CommutatorRing (TauCeti.heisenberg ℂ)) := by
    refine (mem_localLeibnizDerSet_iff ℂ _).mpr ⟨2, le_rfl, ?_⟩
    rw [localLeibnizDerSubmodule_def]; exact le_reflexiveHullSubmodule _ hD_leib2
  exact ⟨inferInstance, TauCeti.not_isLieAbelian_heisenberg ℂ, inferInstance,
    ⟨heisenbergGradingDeriv, hD_mem, hD_unit⟩,
    ⟨heisenbergGradingDeriv, hD_loc, hD_unit⟩,
    ⟨heisenbergGradingDeriv, hD_locLeib, hD_unit⟩⟩

end HeisenbergLieWitness

/-! ### 2. Complex Heisenberg Malcev witness -/

section HeisenbergMalcevWitness

private def malcevBracketRingLinearEquiv (K M : Type*) [CommRing K] [MalcevRing M]
    [MalcevAlgebra K M] : MalcevBracketRing M ≃ₗ[K] M where
  toFun := MalcevBracketRing.toMalcev
  invFun := MalcevBracketRing.of
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Local `MalcevRing` instance viewing `TauCeti.heisenberg ℂ` as a Malcev ring. -/
local instance instMalcevRingHeisenbergComplex : MalcevRing (TauCeti.heisenberg ℂ) :=
  LieRing.toMalcevRing (TauCeti.heisenberg ℂ)

/-- Local `MalcevAlgebra` instance viewing `TauCeti.heisenberg ℂ` as a complex Malcev algebra. -/
local instance instMalcevAlgebraHeisenbergComplex :
    MalcevAlgebra ℂ (TauCeti.heisenberg ℂ) :=
  LieAlgebra.toMalcevAlgebra ℂ (TauCeti.heisenberg ℂ)

/-- Unconditional intended-domain non-vacuity witness for Remark 2.23 (Malcev case):
viewing `TauCeti.heisenberg ℂ` as a complex Malcev algebra, `MalcevBracketRing` is nontrivial,
finite-dimensional, has nonzero multiplication, is nilpotent (`lowerPower` vanishes at order `3`),
and admits an invertible local left Leibniz derivation. -/
theorem heisenberg_complex_malcev_localLeftLeibniz_witness :
    Nontrivial (MalcevBracketRing (TauCeti.heisenberg ℂ)) ∧
      FiniteDimensional ℂ (MalcevBracketRing (TauCeti.heisenberg ℂ)) ∧
      (∃ x y : MalcevBracketRing (TauCeti.heisenberg ℂ), x * y ≠ 0) ∧
      NonAssocAlgebra.IsNilpotent ℂ (MalcevBracketRing (TauCeti.heisenberg ℂ)) ∧
      (∃ Δ ∈ localLeftLeibnizDerSet ℂ (MalcevBracketRing (TauCeti.heisenberg ℂ)), IsUnit Δ) := by
  let M := MalcevBracketRing (TauCeti.heisenberg ℂ)
  have hnt : Nontrivial M :=
    ⟨⟨MalcevBracketRing.of (TauCeti.heisenbergZ ℂ), 0, TauCeti.heisenbergZ_ne_zero⟩⟩
  have hfd : FiniteDimensional ℂ M :=
    Module.Finite.equiv (malcevBracketRingLinearEquiv ℂ (TauCeti.heisenberg ℂ)).symm
  have hmul_nz : ∃ x y : M, x * y ≠ 0 :=
    ⟨MalcevBracketRing.of (TauCeti.heisenbergX ℂ),
      MalcevBracketRing.of (TauCeti.heisenbergY ℂ), by
      change MalcevBracketRing.of ⁅TauCeti.heisenbergX ℂ, TauCeti.heisenbergY ℂ⁆ ≠ 0
      rw [TauCeti.lie_heisenbergX_heisenbergY]; exact TauCeti.heisenbergZ_ne_zero⟩
  let zSpan : Submodule ℂ M := ℂ ∙ MalcevBracketRing.of (TauCeti.heisenbergZ ℂ)
  have hsq : NonAssocAlgebra.squareSubmodule ℂ M ≤ zSpan := by
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _
    change MalcevBracketRing.of ⁅MalcevBracketRing.toMalcev x, MalcevBracketRing.toMalcev y⁆ ∈
      zSpan
    rw [TauCeti.lie_eq_smul_heisenbergZ, MalcevBracketRing.of_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hleft_z : ∀ x ∈ zSpan, ∀ y : M, x * y = 0 := by
    intro x hx y; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change MalcevBracketRing.of
      ⁅MalcevBracketRing.toMalcev (c • MalcevBracketRing.of (TauCeti.heisenbergZ ℂ)),
        MalcevBracketRing.toMalcev y⁆ = 0
    rw [MalcevBracketRing.toMalcev_smul, MalcevBracketRing.toMalcev_of, smul_lie,
      TauCeti.heisenbergZ_lie, smul_zero, MalcevBracketRing.of_zero]
  have hright_z : ∀ x : M, ∀ y ∈ zSpan, x * y = 0 := by
    intro x y hy; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change MalcevBracketRing.of
      ⁅MalcevBracketRing.toMalcev x,
        MalcevBracketRing.toMalcev (c • MalcevBracketRing.of (TauCeti.heisenbergZ ℂ))⁆ = 0
    rw [MalcevBracketRing.toMalcev_smul, MalcevBracketRing.toMalcev_of, lie_smul,
      TauCeti.lie_heisenbergZ, smul_zero, MalcevBracketRing.of_zero]
  have hnilp : NonAssocAlgebra.IsNilpotent ℂ M := by
    refine ⟨3, by omega, le_bot_iff.mp ?_⟩
    rw [NonAssocAlgebra.lowerPower_eq_iSup _ _ (by omega)]
    refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
    rw [NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy; rw [Submodule.mem_bot]
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · rw [NonAssocAlgebra.lowerPower_two] at hy; exact hright_z x y (hsq hy)
    · rw [NonAssocAlgebra.lowerPower_two] at hx; exact hleft_z x (hsq hx) y
  obtain ⟨D, hD_mem, hD_unit⟩ := NonAssocRing.exists_isUnit_leftLeibnizDer_of_isNilpotent hnilp
  obtain ⟨n, hn, hDn⟩ := (mem_leftLeibnizDerSet_iff ℂ _).mp hD_mem
  have hΔ_mem : D ∈ localLeftLeibnizDerSet ℂ M := by
    refine (mem_localLeftLeibnizDerSet_iff ℂ _).mpr ⟨n, hn, ?_⟩
    rw [localLeftLeibnizDerSubmodule_def, localFLeibnizDerSubmodule_def]
    rw [leftLeibnizDerSubmodule_def] at hDn; exact le_reflexiveHullSubmodule _ hDn
  exact ⟨hnt, hfd, hmul_nz, hnilp, ⟨D, hΔ_mem, hD_unit⟩⟩

end HeisenbergMalcevWitness

/-! ### 3. Complex evolution-algebra commutative Jordan and `(-1, 1)` witness -/

section NilpotentPathTwoWitness

private theorem nilpotentPathTwo_mul_zero_coord
    (x y : EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)) :
    (x * y) 0 = 0 := by
  rw [EvolutionAlgebra.ofMatrix_mul_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    fin_cases i <;> simp [EvolutionAlgebra.nilpotentPathMatrix_apply]

private theorem nilpotentPathTwo_mul_one_coord
    (x y : EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)) :
    (x * y) 1 = x 0 * y 0 := by
  rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two]
  simp [EvolutionAlgebra.nilpotentPathMatrix_apply]

private theorem nilpotentPathTwo_mul_eq_zero_of_zero_left
    {x y : EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)}
    (hx : x 0 = 0) : x * y = 0 := by
  funext j
  rw [EvolutionAlgebra.ofMatrix_mul_apply, EvolutionAlgebra.ofMatrix_zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  fin_cases i
  · simp [EvolutionAlgebra.nilpotentPathMatrix_apply, hx]
  · simp only [EvolutionAlgebra.nilpotentPathMatrix_apply, Nat.reduceAdd]
    split_ifs with hj
    · exact absurd hj (by have := j.isLt; omega)
    · simp

private theorem nilpotentPathTwo_mul_eq_zero_of_zero_right
    {x y : EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)}
    (hy : y 0 = 0) : x * y = 0 := by
  rw [(EvolutionAlgebra.isNaturalBasis_stdBasis
    (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)).comm x y]
  exact nilpotentPathTwo_mul_eq_zero_of_zero_left hy

private theorem nilpotentPathTwo_triple_left_eq_zero
    (x y z : EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)) :
    (x * y) * z = 0 :=
  nilpotentPathTwo_mul_eq_zero_of_zero_left (nilpotentPathTwo_mul_zero_coord x y)

private theorem nilpotentPathTwo_triple_right_eq_zero
    (x y z : EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)) :
    x * (y * z) = 0 :=
  nilpotentPathTwo_mul_eq_zero_of_zero_right (nilpotentPathTwo_mul_zero_coord y z)

private noncomputable def fin2ScaleEnd (c : ℂ) : Module.End ℂ (Fin 2 → ℂ) where
  toFun x i := if i = 0 then x 0 else c * x 1
  map_add' x y := funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]; ring
  map_smul' r x := funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]; ring

private noncomputable def nilpotentPathTwoGradingDeriv :
    Module.End ℂ (EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)) :=
  (EvolutionAlgebra.ofMatrixEquiv (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)).symm.conj
    (fin2ScaleEnd 2)

private theorem nilpotentPathTwoGradingDeriv_mem_derivationLieAlgebra :
    nilpotentPathTwoGradingDeriv ∈ TauCeti.derivationLieAlgebra ℂ
      (EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  intro x y
  have hzero (z : EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)) :
      nilpotentPathTwoGradingDeriv z 0 = z 0 := rfl
  have hone (z : EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)) :
      nilpotentPathTwoGradingDeriv z 1 = 2 * z 1 := by
    change (if (1 : Fin 2) = 0 then z 0 else 2 * z 1) = 2 * z 1; simp
  funext j
  by_cases hj : j = 0
  · subst hj
    rw [EvolutionAlgebra.ofMatrix_add_apply, hzero, nilpotentPathTwo_mul_zero_coord,
      nilpotentPathTwo_mul_zero_coord, nilpotentPathTwo_mul_zero_coord, add_zero]
  · have hj1 : j = 1 := by omega
    subst hj1
    rw [EvolutionAlgebra.ofMatrix_add_apply, hone, nilpotentPathTwo_mul_one_coord,
      nilpotentPathTwo_mul_one_coord, nilpotentPathTwo_mul_one_coord, hzero, hzero]
    ring

private theorem isUnit_nilpotentPathTwoGradingDeriv : IsUnit nilpotentPathTwoGradingDeriv := by
  let Dinv :
      Module.End ℂ (EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)) :=
    (EvolutionAlgebra.ofMatrixEquiv (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)).symm.conj
      (fin2ScaleEnd 2⁻¹)
  refine ⟨⟨nilpotentPathTwoGradingDeriv, Dinv, ?_, ?_⟩, rfl⟩
  · ext x; funext i; change fin2ScaleEnd 2 (fin2ScaleEnd 2⁻¹ x) i = x i
    by_cases hi : i = 0
    · simp [fin2ScaleEnd, hi]
    · have hi1 : i = 1 := by omega
      simp [fin2ScaleEnd, hi1]
  · ext x; funext i; change fin2ScaleEnd 2⁻¹ (fin2ScaleEnd 2 x) i = x i
    by_cases hi : i = 0
    · simp [fin2ScaleEnd, hi]
    · have hi1 : i = 1 := by omega
      simp [fin2ScaleEnd, hi1]

/-- Unconditional intended-domain non-vacuity witness for Remark 2.23 (commutative Jordan and
`(-1, 1)` cases): `EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)` is
nontrivial, finite-dimensional, has nonzero multiplication, is associative, commutative Jordan,
`(-1, 1)`, and nilpotent, and admits both an invertible derivation (`e₀ ↦ e₀, e₁ ↦ 2 e₁`) and an
invertible local left Leibniz derivation. -/
theorem nilpotentPathTwo_complex_jordan_minusOneOne_witness :
    let J := EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nilpotentPathMatrix 2 ℂ)
    Nontrivial J ∧
      FiniteDimensional ℂ J ∧
      (∃ x y : J, x * y ≠ 0) ∧
      (∀ x y z : J, (x * y) * z = x * (y * z)) ∧
      IsCommJordan J ∧
      NonAssocRing.IsMinusOneOne J ∧
      NonAssocAlgebra.IsNilpotent ℂ J ∧
      (∃ D ∈ TauCeti.derivationLieAlgebra ℂ J, IsUnit D) ∧
      (∃ Δ ∈ localLeftLeibnizDerSet ℂ J, IsUnit Δ) := by
  let ω := EvolutionAlgebra.nilpotentPathMatrix 2 ℂ
  let J := EvolutionAlgebra.OfMatrix ω
  have hnt : Nontrivial J := ⟨⟨EvolutionAlgebra.stdBasis ω 0, 0,
    (EvolutionAlgebra.stdBasis ω).ne_zero 0⟩⟩
  have hfd : FiniteDimensional ℂ J := Module.Finite.equiv (EvolutionAlgebra.ofMatrixEquiv ω).symm
  have hmul_nz : ∃ x y : J, x * y ≠ 0 := by
    refine ⟨EvolutionAlgebra.stdBasis ω 0, EvolutionAlgebra.stdBasis ω 0, fun h0 ↦ ?_⟩
    have h1 := congrArg (fun z : J ↦ z 1) h0
    rw [EvolutionAlgebra.stdBasis_mul_self, EvolutionAlgebra.ofMatrix_zero_apply] at h1
    simp [ω, EvolutionAlgebra.nilpotentPathMatrix_apply] at h1
  have hassoc : ∀ x y z : J, (x * y) * z = x * (y * z) := fun x y z ↦
    (nilpotentPathTwo_triple_left_eq_zero x y z).trans
      (nilpotentPathTwo_triple_right_eq_zero x y z).symm
  have hjordan : IsCommJordan J := ⟨fun a b ↦
    (nilpotentPathTwo_triple_left_eq_zero a b (a * a)).trans
      (nilpotentPathTwo_triple_right_eq_zero a b (a * a)).symm⟩
  have hm11 : NonAssocRing.IsMinusOneOne J := by
    rw [NonAssocRing.isMinusOneOne_iff]
    refine ⟨⟨fun x y ↦ (nilpotentPathTwo_triple_left_eq_zero x y y).trans
      (nilpotentPathTwo_triple_right_eq_zero x y y).symm⟩, fun x y z ↦ ?_⟩
    dsimp only [J, ω]
    rw [associator_apply, associator_apply, associator_apply,
      nilpotentPathTwo_triple_left_eq_zero, nilpotentPathTwo_triple_right_eq_zero,
      nilpotentPathTwo_triple_left_eq_zero, nilpotentPathTwo_triple_right_eq_zero,
      nilpotentPathTwo_triple_left_eq_zero, nilpotentPathTwo_triple_right_eq_zero]
    simp only [sub_zero, add_zero]
  have hsq0 : ∀ z ∈ NonAssocAlgebra.squareSubmodule ℂ J, z 0 = 0 := by
    let φ : J →ₗ[ℂ] ℂ :=
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2)).comp
        (EvolutionAlgebra.ofMatrixEquiv ω).toLinearMap
    have hle : NonAssocAlgebra.squareSubmodule ℂ J ≤ LinearMap.ker φ := by
      rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
      intro x _ y _; exact nilpotentPathTwo_mul_zero_coord x y
    exact fun z hz ↦ hle hz
  have hnilp : NonAssocAlgebra.IsNilpotent ℂ J := by
    refine ⟨3, by omega, le_bot_iff.mp ?_⟩
    rw [NonAssocAlgebra.lowerPower_eq_iSup _ _ (by omega)]
    refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
    rw [NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy; rw [Submodule.mem_bot]
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · rw [NonAssocAlgebra.lowerPower_two] at hy
      exact nilpotentPathTwo_mul_eq_zero_of_zero_right (hsq0 y hy)
    · rw [NonAssocAlgebra.lowerPower_two] at hx
      exact nilpotentPathTwo_mul_eq_zero_of_zero_left (hsq0 x hx)
  have hD_mem := nilpotentPathTwoGradingDeriv_mem_derivationLieAlgebra
  have hD_unit := isUnit_nilpotentPathTwoGradingDeriv
  have hD_left2 : nilpotentPathTwoGradingDeriv ∈
      leftLeibnizDerSubmodule ℂ J (by omega : 1 ≤ 2) :=
    (NonAssocRing.leftLeibnizDerSubmodule_two_eq_derivation ℂ J).ge hD_mem
  have hΔ_mem : nilpotentPathTwoGradingDeriv ∈ localLeftLeibnizDerSet ℂ J := by
    refine (mem_localLeftLeibnizDerSet_iff ℂ _).mpr ⟨2, le_rfl, ?_⟩
    rw [localLeftLeibnizDerSubmodule_def, localFLeibnizDerSubmodule_def]
    rw [leftLeibnizDerSubmodule_def] at hD_left2; exact le_reflexiveHullSubmodule _ hD_left2
  exact ⟨hnt, hfd, hmul_nz, hassoc, hjordan, hm11, hnilp,
    ⟨nilpotentPathTwoGradingDeriv, hD_mem, hD_unit⟩,
    ⟨nilpotentPathTwoGradingDeriv, hΔ_mem, hD_unit⟩⟩

end NilpotentPathTwoWitness

end Papers.arxiv_2609_09198
