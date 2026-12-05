module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xerxes D. Arsiwalla, Fernando Olivie
   Méndez Méndez, "Pre-Lie Structures for Semisimple Lie Algebras", arXiv:2603.11218 (v1),
   https://arxiv.org/abs/2603.11218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Papers.arxiv_2603_11218.CyclicAndSymmetric
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Semisimple $A_3$/$S_3$-Associative Structures and Universality of $S_3$-Associativity

Formalization of Section 5.2 (Examples 5.3 and 5.4, and Theorem 5.1 on the universality of
$S_3$-associative structures for Lie algebras) of Xerxes D. Arsiwalla and Fernando Olivie Méndez
Méndez, *Pre-Lie Structures for Semisimple Lie Algebras* (`arXiv:2603.11218v1`).

## Main declarations

- `crossProduct_basis_products`, `isA3Associative_crossProduct`,
  `soThreeCrossProductLieEquiv`, `soThreeA3Mul`, `admitsA3AssociativeStructure_soThree`:
  $A_3$-associative structure on `LieAlgebra.Orthogonal.so (Fin 3) ℝ` induced by the
  3-dimensional cross product (Example 5.3).
- `soThreeS3FamilyLieEquiv`, `soThreeS3Mul`, `soThreeS3Mul_exclusively_s3`,
  `admitsS3AssociativeStructure_soThree`: exclusively $S_3$-associative structure on
  `LieAlgebra.Orthogonal.so (Fin 3) ℝ` obtained by rescaling `s3FamilyMul α β` for `α ≠ β`
  (Example 5.4).
- `IsPreAlgebraicStructure.isS3Associative`, `halfBracketMul`,
  `admitsS3AssociativeStructure_of_invertible_two`, `hamelTriangularMul`,
  `admitsS3AssociativeStructure_of_field`: universality of $S_3$-associative structures for all
  Lie algebras over `ℂ` and over arbitrary fields (Theorem 5.1).

## Source correspondence

- `csa1.tex` (`arXiv:2603.11218v1`):
  - Example 5.3 (lines 826–838) — `crossProduct_basis_products`, `isA3Associative_crossProduct`,
    `soThreeCrossProductLieEquiv`, `soThreeA3Mul`, `admitsA3AssociativeStructure_soThree`
  - Example 5.4 (lines 840–842) — `soThreeS3FamilyLieEquiv`, `soThreeS3Mul`,
    `soThreeS3Mul_exclusively_s3`, `admitsS3AssociativeStructure_soThree`
  - Theorem 5.1 (lines 845–849) — `IsPreAlgebraicStructure.isS3Associative`, `halfBracketMul`,
    `admitsS3AssociativeStructure_of_invertible_two`, `hamelTriangularMul`,
    `admitsS3AssociativeStructure_of_field`
-/

@[expose] public section

namespace Papers.arxiv_2603_11218

open LinearMap LieAlgebra

/-! ### 1. Example 5.3: $A_3$-Associative Structure on $\mathfrak{so}(3, \mathbb{R})$ -/

section Example53

/-- All nine basis products of the 3-dimensional cross product on `Fin 3 → R` (Example 5.3). -/
theorem crossProduct_basis_products {R : Type*} [CommRing R] :
    let X₁ : Fin 3 → R := ![1, 0, 0]
    let X₂ : Fin 3 → R := ![0, 1, 0]
    let X₃ : Fin 3 → R := ![0, 0, 1]
    crossProduct X₁ X₁ = 0 ∧ crossProduct X₂ X₂ = 0 ∧ crossProduct X₃ X₃ = 0 ∧
      crossProduct X₁ X₂ = X₃ ∧ crossProduct X₂ X₃ = X₁ ∧ crossProduct X₃ X₁ = X₂ ∧
      crossProduct X₂ X₁ = -X₃ ∧ crossProduct X₃ X₂ = -X₁ ∧ crossProduct X₁ X₃ = -X₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [crossProduct]

/-- Example 5.3: the 3-dimensional cross product on `Fin 3 → R` is $A_3$-associative over any
commutative ring `R`. -/
theorem isA3Associative_crossProduct {R : Type*} [CommRing R] :
    IsA3Associative (crossProduct (R := R)) := by
  intro u v w
  ext i
  fin_cases i <;> simp [mulAssociator_apply, crossProduct, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Example 5.3: the Lie algebra `BilinLie (commBracket (crossProduct (R := ℝ)))` induced by the
3-dimensional cross product is isomorphic as a real Lie algebra to
`LieAlgebra.Orthogonal.so (Fin 3) ℝ` via `x ↦ TauCeti.soThreeEquiv ℝ ((2 : ℝ) • x)`. -/
noncomputable def soThreeCrossProductLieEquiv :
    let hself : ∀ x : Fin 3 → ℝ, commBracket (crossProduct (R := ℝ)) x x = 0 :=
      fun _ ↦ commBracket_self _ _
    let hjac : ∀ x y z : Fin 3 → ℝ,
        commBracket (crossProduct (R := ℝ)) x (commBracket (crossProduct (R := ℝ)) y z) +
          commBracket (crossProduct (R := ℝ)) y (commBracket (crossProduct (R := ℝ)) z x) +
          commBracket (crossProduct (R := ℝ)) z (commBracket (crossProduct (R := ℝ)) x y) = 0 :=
      isA3Associative_crossProduct.isLieAdmissible
    let : LieRing (BilinLie (commBracket (crossProduct (R := ℝ)))) := BilinLie.lieRing hself hjac
    let : LieAlgebra ℝ (BilinLie (commBracket (crossProduct (R := ℝ)))) :=
      BilinLie.lieAlgebra hself hjac
    BilinLie (commBracket (crossProduct (R := ℝ))) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  intro hself hjac
  let _ : LieRing (BilinLie (commBracket (crossProduct (R := ℝ)))) := BilinLie.lieRing hself hjac
  let _ : LieAlgebra ℝ (BilinLie (commBracket (crossProduct (R := ℝ)))) :=
    BilinLie.lieAlgebra hself hjac
  exact
    { (ofBilinLie _).trans
        ((LinearEquiv.smulOfNeZero ℝ (Fin 3 → ℝ) (2 : ℝ) (by norm_num)).trans
          (TauCeti.soThreeEquiv ℝ)) with
      map_lie' := fun {x y} ↦ by
        change (TauCeti.soThreeEquiv ℝ)
            ((2 : ℝ) • commBracket (crossProduct (R := ℝ)) x.val y.val) =
          ⁅(TauCeti.soThreeEquiv ℝ) ((2 : ℝ) • x.val),
            (TauCeti.soThreeEquiv ℝ) ((2 : ℝ) • y.val)⁆
        rw [TauCeti.lie_soThreeEquiv]
        congr 1
        ext i
        fin_cases i <;>
          simp [commBracket_apply, crossProduct, Matrix.vecHead, Matrix.vecTail] <;> ring }

/-- Explicit $A_3$-associative structure on `LieAlgebra.Orthogonal.so (Fin 3) ℝ` induced by
transporting `(1 / 2 : ℝ) • crossProduct` along `TauCeti.soThreeEquiv ℝ`. -/
noncomputable def soThreeA3Mul :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ[ℝ]
      LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  LinearMap.mk₂ ℝ
    (fun A B ↦ TauCeti.soThreeEquiv ℝ
      ((1 / 2 : ℝ) • crossProduct ((TauCeti.soThreeEquiv ℝ).symm A)
        ((TauCeti.soThreeEquiv ℝ).symm B)))
    (fun A₁ A₂ B ↦ by simp [smul_add])
    (fun c A B ↦ by simp [smul_smul, mul_comm])
    (fun A B₁ B₂ ↦ by simp [smul_add])
    (fun c A B ↦ by simp [smul_smul, mul_comm])

/-- Example 5.3: `soThreeA3Mul` is an $A_3$-associative structure on
`LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
theorem isA3AssociativeStructure_soThreeA3Mul :
    IsA3AssociativeStructure soThreeA3Mul := by
  refine ⟨fun A B C ↦ ?_, fun A B ↦ ?_⟩
  · simp only [mulAssociator_apply, soThreeA3Mul, LinearMap.mk₂_apply,
      LinearEquiv.symm_apply_apply]
    rw [← map_sub, ← map_sub, ← map_sub, ← map_add, ← map_add, ← map_zero (TauCeti.soThreeEquiv ℝ)]
    congr 1
    ext i
    fin_cases i <;> simp [crossProduct] <;> ring
  · have hAB := (TauCeti.soThreeEquiv ℝ).apply_symm_apply A
    have hBB := (TauCeti.soThreeEquiv ℝ).apply_symm_apply B
    conv_rhs => rw [← hAB, ← hBB, TauCeti.lie_soThreeEquiv]
    simp only [soThreeA3Mul, LinearMap.mk₂_apply, ← map_sub]
    congr 1
    ext i
    fin_cases i <;> simp [crossProduct] <;> ring

/-- Example 5.3: `LieAlgebra.Orthogonal.so (Fin 3) ℝ` admits an $A_3$-associative structure. -/
theorem admitsA3AssociativeStructure_soThree :
    AdmitsA3AssociativeStructure ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) :=
  ⟨soThreeA3Mul, isA3AssociativeStructure_soThreeA3Mul⟩

end Example53

/-! ### 2. Example 5.4: Exclusively $S_3$-Associative Structure on $\mathfrak{so}(3, \mathbb{R})$ -/

section Example54

/-- Example 5.4: for `α ≠ β` in `ℝ`, the Lie algebra `BilinLie (commBracket (s3FamilyMul α β))`
is isomorphic as a real Lie algebra to `LieAlgebra.Orthogonal.so (Fin 3) ℝ` via
`x ↦ TauCeti.soThreeEquiv ℝ ((α - β) • x)`. -/
noncomputable def soThreeS3FamilyLieEquiv (α β : ℝ) (hne : α ≠ β) :
    let hself : ∀ x : Fin 3 → ℝ, commBracket (s3FamilyMul α β) x x = 0 :=
      fun _ ↦ commBracket_self _ _
    let hjac : ∀ x y z : Fin 3 → ℝ,
        commBracket (s3FamilyMul α β) x (commBracket (s3FamilyMul α β) y z) +
          commBracket (s3FamilyMul α β) y (commBracket (s3FamilyMul α β) z x) +
          commBracket (s3FamilyMul α β) z (commBracket (s3FamilyMul α β) x y) = 0 :=
      (isS3Associative_iff_isLieAdmissible _).mp (isS3Associative_s3FamilyMul α β)
    let : LieRing (BilinLie (commBracket (s3FamilyMul α β))) := BilinLie.lieRing hself hjac
    let : LieAlgebra ℝ (BilinLie (commBracket (s3FamilyMul α β))) :=
      BilinLie.lieAlgebra hself hjac
    BilinLie (commBracket (s3FamilyMul α β)) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  intro hself hjac
  let _ : LieRing (BilinLie (commBracket (s3FamilyMul α β))) := BilinLie.lieRing hself hjac
  let _ : LieAlgebra ℝ (BilinLie (commBracket (s3FamilyMul α β))) :=
    BilinLie.lieAlgebra hself hjac
  exact
    { (ofBilinLie _).trans
        ((LinearEquiv.smulOfNeZero ℝ (Fin 3 → ℝ) (α - β) (sub_ne_zero.mpr hne)).trans
          (TauCeti.soThreeEquiv ℝ)) with
      map_lie' := fun {x y} ↦ by
        change (TauCeti.soThreeEquiv ℝ)
            ((α - β) • commBracket (s3FamilyMul α β) x.val y.val) =
          ⁅(TauCeti.soThreeEquiv ℝ) ((α - β) • x.val),
            (TauCeti.soThreeEquiv ℝ) ((α - β) • y.val)⁆
        rw [TauCeti.lie_soThreeEquiv]
        refine congrArg (TauCeti.soThreeEquiv ℝ) ?_
        ext i
        fin_cases i
        · change (α - β) * ((x.val 0 * y.val 0 + α * (x.val 1 * y.val 2) +
              β * (x.val 2 * y.val 1)) -
              (y.val 0 * x.val 0 + α * (y.val 1 * x.val 2) + β * (y.val 2 * x.val 1))) =
            ((α - β) * x.val 1) * ((α - β) * y.val 2) -
              ((α - β) * x.val 2) * ((α - β) * y.val 1)
          ring
        · change (α - β) * ((x.val 1 * y.val 1 + α * (x.val 2 * y.val 0) +
              β * (x.val 0 * y.val 2)) -
              (y.val 1 * x.val 1 + α * (y.val 2 * x.val 0) + β * (y.val 0 * x.val 2))) =
            ((α - β) * x.val 2) * ((α - β) * y.val 0) -
              ((α - β) * x.val 0) * ((α - β) * y.val 2)
          ring
        · change (α - β) * ((x.val 2 * y.val 2 + α * (x.val 0 * y.val 1) +
              β * (x.val 1 * y.val 0)) -
              (y.val 2 * x.val 2 + α * (y.val 0 * x.val 1) + β * (y.val 1 * x.val 0))) =
            ((α - β) * x.val 0) * ((α - β) * y.val 1) -
              ((α - β) * x.val 1) * ((α - β) * y.val 0)
          ring }

/-- Explicit exclusively $S_3$-associative structure on `LieAlgebra.Orthogonal.so (Fin 3) ℝ`
obtained by transporting `s3FamilyMul 1 0` along `TauCeti.soThreeEquiv ℝ`. -/
noncomputable def soThreeS3Mul :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ →ₗ[ℝ]
      LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  LinearMap.mk₂ ℝ
    (fun A B ↦ TauCeti.soThreeEquiv ℝ
      (s3FamilyMul (1 : ℝ) (0 : ℝ) ((TauCeti.soThreeEquiv ℝ).symm A)
        ((TauCeti.soThreeEquiv ℝ).symm B)))
    (fun A₁ A₂ B ↦ by simp only [map_add, LinearMap.add_apply])
    (fun c A B ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun A B₁ B₂ ↦ by simp only [map_add])
    (fun c A B ↦ by simp only [map_smul])

/-- Example 5.4: `soThreeS3Mul` is an exclusively $S_3$-associative structure on
`LieAlgebra.Orthogonal.so (Fin 3) ℝ` (neither associative, left-symmetric, right-symmetric,
anti-flexible, nor $A_3$-associative). -/
theorem soThreeS3Mul_exclusively_s3 :
    IsS3AssociativeStructure soThreeS3Mul ∧
      ¬ IsAssociative soThreeS3Mul ∧
      ¬ IsLeftSymmetric soThreeS3Mul ∧
      ¬ IsRightSymmetric soThreeS3Mul ∧
      ¬ IsAntiFlexible soThreeS3Mul ∧
      ¬ IsA3Associative soThreeS3Mul := by
  have ⟨hs3, hnot_ass, hnot_lsa, hnot_rsa, hnot_afa, hnot_a3⟩ :=
    exclusively_s3Associative_s3FamilyMul (by norm_num : (2 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0)
  have hassoc_eq : ∀ A B C : LieAlgebra.Orthogonal.so (Fin 3) ℝ,
      mulAssociator soThreeS3Mul A B C =
        TauCeti.soThreeEquiv ℝ
          (mulAssociator (s3FamilyMul (1 : ℝ) (0 : ℝ))
            ((TauCeti.soThreeEquiv ℝ).symm A)
            ((TauCeti.soThreeEquiv ℝ).symm B)
            ((TauCeti.soThreeEquiv ℝ).symm C)) := by
    intro A B C
    simp only [mulAssociator_apply, soThreeS3Mul, LinearMap.mk₂_apply,
      LinearEquiv.symm_apply_apply, ← map_sub]
  refine ⟨⟨fun A B C ↦ ?_, fun A B ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hassoc_eq, ← map_add]
    exact congrArg (TauCeti.soThreeEquiv ℝ) (hs3 _ _ _)
  · have hAB := (TauCeti.soThreeEquiv ℝ).apply_symm_apply A
    have hBB := (TauCeti.soThreeEquiv ℝ).apply_symm_apply B
    conv_rhs => rw [← hAB, ← hBB, TauCeti.lie_soThreeEquiv]
    simp only [soThreeS3Mul, LinearMap.mk₂_apply, ← map_sub]
    congr 1
    ext i
    fin_cases i <;> simp [crossProduct] <;> ring
  · intro hass
    apply hnot_ass
    rw [isAssociative_iff_mulAssociator_eq_zero] at hass ⊢
    intro x y z
    have h0 := hass (TauCeti.soThreeEquiv ℝ x) (TauCeti.soThreeEquiv ℝ y) (TauCeti.soThreeEquiv ℝ z)
    rw [hassoc_eq] at h0
    simpa using (TauCeti.soThreeEquiv ℝ).injective (h0.trans (map_zero _).symm)
  · intro hlsa
    apply hnot_lsa
    intro x y z
    have h0 := hlsa (TauCeti.soThreeEquiv ℝ x) (TauCeti.soThreeEquiv ℝ y) (TauCeti.soThreeEquiv ℝ z)
    simp only [hassoc_eq] at h0
    simpa using (TauCeti.soThreeEquiv ℝ).injective h0
  · intro hrsa
    apply hnot_rsa
    intro x y z
    have h0 := hrsa (TauCeti.soThreeEquiv ℝ x) (TauCeti.soThreeEquiv ℝ y) (TauCeti.soThreeEquiv ℝ z)
    simp only [hassoc_eq] at h0
    simpa using (TauCeti.soThreeEquiv ℝ).injective h0
  · intro hafa
    apply hnot_afa
    intro x y z
    have h0 := hafa (TauCeti.soThreeEquiv ℝ x) (TauCeti.soThreeEquiv ℝ y) (TauCeti.soThreeEquiv ℝ z)
    simp only [hassoc_eq] at h0
    simpa using (TauCeti.soThreeEquiv ℝ).injective h0
  · intro ha3
    apply hnot_a3
    intro x y z
    have h0 := ha3 (TauCeti.soThreeEquiv ℝ x) (TauCeti.soThreeEquiv ℝ y) (TauCeti.soThreeEquiv ℝ z)
    simp only [hassoc_eq, ← map_add] at h0
    simpa using (TauCeti.soThreeEquiv ℝ).injective (h0.trans (map_zero _).symm)

/-- Example 5.4: `LieAlgebra.Orthogonal.so (Fin 3) ℝ` admits an $S_3$-associative structure. -/
theorem admitsS3AssociativeStructure_soThree :
    AdmitsS3AssociativeStructure ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) :=
  ⟨soThreeS3Mul, soThreeS3Mul_exclusively_s3.1⟩

end Example54

/-! ### 3. Theorem 5.1: Universality of $S_3$-Associative Structures -/

section Theorem51

section ArbitraryLieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **Theorem 5.1 (proof body)**: every pre-algebraic structure `mul` on a Lie algebra `L` over a
commutative ring `R` is automatically $S_3$-associative, because the signed $S_3$-sum of
associators equals the Jacobinator `⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0`. -/
theorem IsPreAlgebraicStructure.isS3Associative {mul : L →ₗ[R] L →ₗ[R] L}
    (hpre : IsPreAlgebraicStructure mul) :
    IsS3Associative mul := by
  rw [isS3Associative_iff_isSubgroupAssociative]
  intro v
  have hjac : ⁅v 0, ⁅v 1, v 2⁆⁆ + ⁅v 1, ⁅v 2, v 0⁆⁆ + ⁅v 2, ⁅v 0, v 1⁆⁆ = 0 :=
    lie_jacobi (v 0) (v 1) (v 2)
  have hpre' : ∀ a b : L, commBracket mul a b = ⁅a, b⁆ := hpre
  have hid := akivis_jacobi_identity mul v
  simp only [hpre'] at hid
  rw [hid, neg_eq_zero] at hjac
  simpa only [Subgroup.mem_top, ↓reduceIte] using hjac

/-- Canonical half-bracket product `x · y = (⅟ 2) • ⁅x, y⁆` on a Lie algebra `L` over a
commutative ring `R` in which `2` is invertible (for example `ℂ`, `ℝ`, or any field of
characteristic `≠ 2`). -/
def halfBracketMul [Invertible (2 : R)] : L →ₗ[R] L →ₗ[R] L :=
  (⅟ (2 : R)) • LieAlgebra.lieBracket R L

/-- `halfBracketMul` is an $S_3$-associative structure on `L` whenever `2` is invertible in `R`. -/
theorem isS3AssociativeStructure_halfBracketMul [Invertible (2 : R)] :
    IsS3AssociativeStructure (halfBracketMul (R := R) (L := L)) := by
  have hpre : IsPreAlgebraicStructure (halfBracketMul (R := R) (L := L)) := by
    intro x y
    simp only [halfBracketMul, LinearMap.smul_apply, LieAlgebra.lieBracket_apply]
    calc
      (⅟ (2 : R)) • ⁅x, y⁆ - (⅟ (2 : R)) • ⁅y, x⁆ =
          (⅟ (2 : R)) • (⁅x, y⁆ - (-⁅x, y⁆)) := by rw [← smul_sub, lie_skew]
      _ = (⅟ (2 : R)) • ((2 : R) • ⁅x, y⁆) := by congr 1; module
      _ = ⁅x, y⁆ := by rw [smul_smul, invOf_mul_self, one_smul]
  exact ⟨hpre.isS3Associative, hpre⟩

/-- Every Lie algebra over a commutative ring with invertible `2` (in particular over `ℂ`) admits
an $S_3$-associative structure. -/
theorem admitsS3AssociativeStructure_of_invertible_two [Invertible (2 : R)] :
    AdmitsS3AssociativeStructure R L :=
  ⟨halfBracketMul, isS3AssociativeStructure_halfBracketMul⟩

end ArbitraryLieAlgebra

section FieldUniversality

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Strictly upper-triangular bracket multiplication `b i · b j = if WellOrderingRel i j then
⁅b i, b j⁆ else 0` with respect to a Hamel basis `b := Module.Basis.ofVectorSpace K L` and a
well-ordering of the basis index type, realizing an $S_3$-associative structure over any field
`K` (including characteristic `2`). -/
noncomputable def hamelTriangularMul : L →ₗ[K] L →ₗ[K] L := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  exact b.constr K fun i ↦ b.constr K fun j ↦
    if WellOrderingRel i j then ⁅b i, b j⁆ else 0

/-- `hamelTriangularMul` is an $S_3$-associative structure on any Lie algebra `L` over any field
`K`. -/
theorem isS3AssociativeStructure_hamelTriangularMul :
    IsS3AssociativeStructure (hamelTriangularMul (K := K) (L := L)) := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  have hbasis : ∀ i j,
      hamelTriangularMul (K := K) (L := L) (b i) (b j) -
        hamelTriangularMul (K := K) (L := L) (b j) (b i) = ⁅b i, b j⁆ := by
    intro i j
    dsimp only [hamelTriangularMul]
    rw [Module.Basis.constr_basis, Module.Basis.constr_basis,
      Module.Basis.constr_basis, Module.Basis.constr_basis]
    split_ifs with hij hji hji2
    · exact absurd hji (asymm hij)
    · exact sub_zero _
    · rw [zero_sub, lie_skew]
    · rcases trichotomous_of WellOrderingRel i j with h1 | rfl | h2
      · exact absurd h1 hij
      · rw [sub_self, lie_self]
      · exact absurd h2 hji2
  have hpre : IsPreAlgebraicStructure (hamelTriangularMul (K := K) (L := L)) := by
    have heq : commBracket (hamelTriangularMul (K := K) (L := L)) = LieAlgebra.lieBracket K L :=
      b.ext fun i ↦ b.ext fun j ↦ hbasis i j
    intro x y
    exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y
  exact ⟨hpre.isS3Associative, hpre⟩

variable (K L) in
/-- **Theorem 5.1**: every Lie algebra `L` over any field `K` (and in particular over `ℂ`,
without any finite-dimensionality assumption) admits an $S_3$-associative structure. -/
theorem admitsS3AssociativeStructure_of_field :
    AdmitsS3AssociativeStructure K L :=
  ⟨hamelTriangularMul, isS3AssociativeStructure_hamelTriangularMul⟩

end FieldUniversality

end Theorem51

end Papers.arxiv_2603_11218
