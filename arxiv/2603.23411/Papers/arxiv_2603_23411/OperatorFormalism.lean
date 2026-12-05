module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing-Sheng Lin, Tai-Hua Heng, "Deformation
   quantization for systems with second-class constraints in deformed fermionic phase space",
   arXiv:2603.23411, https://arxiv.org/abs/2603.23411, DOI:
   https://doi.org/10.1142/S0217732322501073. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.SuperPoisson
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Mode Fermionic Hilbert Space, Wigner Operator, and Weyl Correspondence

This module formalizes the Hilbert-space operator formalism for a single fermionic mode, the
fermionic Wigner operator and Weyl correspondence over a four-generator holomorphic Grassmann
algebra, and the reduced oscillator density matrix and entanglement entropy under standard Lean
axioms:

1. **Single-mode fermionic Fock space and CAR operators**: the vacuum state `|0⟩ = ![1, 0]` and
   excited state `|1⟩ = ![0, 1]` in `Fin 2 → ℂ`, the annihilation and creation matrices `â` and
   `â†` in `Matrix (Fin 2) (Fin 2) ℂ`, the canonical anticommutation relations `{â, â†} = 1` and
   `â^2 = (â†)^2 = 0`, Fock-space ladder and number-operator actions, and `ZMod 2`-parity
   assignments in `Superalgebra.checkerboardGrading ℂ`.
2. **Fermionic Wigner operator and Weyl correspondence**: the four-generator holomorphic Grassmann
   algebra `(η, η^*, ξ, ξ^*)` realized on `ExteriorAlgebra ℂ (Fin 4 → ℂ)`, the `ZMod 2`-graded
   super-tensor product on `Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ))`, Berezin
   integration `berezinXi` and `berezinEta` via left interior contraction and augmentation, the
   exact nilpotency `X^3 = 0` of the Wigner exponent `X = ξ^*(â - η) - (â† - η^*)ξ`, the closed
   form `Δ̂_f(η^*, η) = 1/2 - (â† - η^*)(â - η)`, and the Weyl correspondences `1 ↦ 1`, `η ↦ â`,
   `η^* ↦ â†`, and `η^* η ↦ â† â - 1/2`.
3. **Reduced oscillator density matrix and operator entanglement entropy**: the holomorphic
   reduced Wigner function `W_{++}^{(1)}(η^*, η)`, its Weyl operator realization `Ŵ_{++}^{(1)}`
   as a diagonal matrix with eigenvalues `λ₁, λ₂`, eigenvector equations on `|0⟩` and `|1⟩`,
   the strict bounds `λ₂ < 0 < 1 < λ₁` for `|c|, |d| < ħ` with `(c, d) ≠ (0, 0)`, and the
   absolute-value von Neumann entropy `S(W) = -(|p₁| log |p₁| + |p₂| log |p₂|)`.

## Main declarations

- `Papers.arxiv_2603_23411.fermionVacuum`, `Papers.arxiv_2603_23411.fermionExcited`,
  `Papers.arxiv_2603_23411.fermionAnnihilate`, `Papers.arxiv_2603_23411.fermionCreate`,
  `Papers.arxiv_2603_23411.fermionNumberOp`: single-mode fermionic Fock states and CAR matrices.
- `Papers.arxiv_2603_23411.fermionAnnihilate_mul_create_add_create_mul_annihilate`,
  `Papers.arxiv_2603_23411.fermionAnnihilate_sq`, `Papers.arxiv_2603_23411.fermionCreate_sq`,
  `Papers.arxiv_2603_23411.fermionAnnihilate_mem_checkerboardGrading_one`,
  `Papers.arxiv_2603_23411.fermionCreate_mem_checkerboardGrading_one`,
  `Papers.arxiv_2603_23411.fermionNumberOp_mem_checkerboardGrading_zero`: CAR identities, Fock
  ladder actions, and checkerboard `ZMod 2`-parity memberships.
- `Papers.arxiv_2603_23411.etaVar`, `Papers.arxiv_2603_23411.etaStarVar`,
  `Papers.arxiv_2603_23411.xiVar`, `Papers.arxiv_2603_23411.xiStarVar`,
  `Papers.arxiv_2603_23411.superGrassmannMul`, `Papers.arxiv_2603_23411.berezinXi`,
  `Papers.arxiv_2603_23411.berezinEta`: holomorphic Grassmann generators, super-tensor
  matrix product, and Berezin integrals.
- `Papers.arxiv_2603_23411.fermionWignerGenerator`, `Papers.arxiv_2603_23411.fermionWignerOp`,
  `Papers.arxiv_2603_23411.fermionWignerOpExp`, `Papers.arxiv_2603_23411.fermionWignerOpExp_eq`,
  `Papers.arxiv_2603_23411.fermionWeylOp`: fermionic Wigner operator and Weyl quantization map.
- `Papers.arxiv_2603_23411.chiralScalePlus`, `Papers.arxiv_2603_23411.chiralScaleMinus`,
  `Papers.arxiv_2603_23411.reducedOscillatorWignerHolomorphic`,
  `Papers.arxiv_2603_23411.reducedEigenval1`, `Papers.arxiv_2603_23411.reducedEigenval2`,
  `Papers.arxiv_2603_23411.reducedOscillatorDensityOp_eq`,
  `Papers.arxiv_2603_23411.reducedEigenval_bounds`,
  `Papers.arxiv_2603_23411.absVonNeumannEntropy2`: reduced state Wigner operator, spectral
  bounds, and absolute-value von Neumann entropy.

## Source correspondence

- `DeformNAC.tex`, Section 5:
  - CAR algebra, Fock states, and matrix representation: Eqs. (43), (45)–(46), lines 713–734,
    790–804.
  - Fermionic Wigner operator and Weyl correspondence: Eqs. (44)–(45), lines 736–758.
  - Holomorphic reduced Wigner function, reduced density operator, eigenvalues, and operator
    entanglement entropy: Eqs. (46)–(50), lines 760–814.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23411

/-! ### Single-mode fermionic Fock space and CAR operators -/

section SingleModeFock

/-- Single-mode fermionic vacuum state `|0⟩ = (1, 0)ᵀ` in `Fin 2 → ℂ`. -/
def fermionVacuum : Fin 2 → ℂ := ![1, 0]

/-- Single-mode fermionic excited state `|1⟩ = (0, 1)ᵀ` in `Fin 2 → ℂ`. -/
def fermionExcited : Fin 2 → ℂ := ![0, 1]

/-- Single-mode fermionic annihilation matrix `â = |0⟩⟨1| = [[0, 1], [0, 0]]`. -/
def fermionAnnihilate : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Single-mode fermionic creation matrix `â† = |1⟩⟨0| = [[0, 0], [1, 0]]`. -/
def fermionCreate : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Single-mode fermionic number operator `N̂ = â† â = [[0, 0], [0, 1]]`. -/
def fermionNumberOp : Matrix (Fin 2) (Fin 2) ℂ :=
  fermionCreate * fermionAnnihilate

/-- Definitional unfolding of `fermionVacuum`. -/
theorem fermionVacuum_def : fermionVacuum = ![1, 0] := rfl

/-- Definitional unfolding of `fermionExcited`. -/
theorem fermionExcited_def : fermionExcited = ![0, 1] := rfl

/-- Definitional unfolding of `fermionAnnihilate`. -/
theorem fermionAnnihilate_def :
    fermionAnnihilate = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Definitional unfolding of `fermionCreate`. -/
theorem fermionCreate_def :
    fermionCreate = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 := rfl

/-- Definitional unfolding of `fermionNumberOp`. -/
theorem fermionNumberOp_def : fermionNumberOp = fermionCreate * fermionAnnihilate := rfl

@[simp, grind =] theorem fermionVacuum_zero : fermionVacuum 0 = 1 := rfl
@[simp, grind =] theorem fermionVacuum_one : fermionVacuum 1 = 0 := rfl
@[simp, grind =] theorem fermionExcited_zero : fermionExcited 0 = 0 := rfl
@[simp, grind =] theorem fermionExcited_one : fermionExcited 1 = 1 := rfl

@[simp, grind =]
theorem fermionAnnihilate_apply (i j : Fin 2) :
    fermionAnnihilate i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

@[simp, grind =]
theorem fermionCreate_apply (i j : Fin 2) :
    fermionCreate i j = if i = 1 ∧ j = 0 then 1 else 0 := rfl

/-- Canonical anticommutation relation `{â, â†} = â â† + â† â = 1` for a single fermionic mode. -/
theorem fermionAnnihilate_mul_create_add_create_mul_annihilate :
    fermionAnnihilate * fermionCreate + fermionCreate * fermionAnnihilate = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Nilpotency `â ^ 2 = 0` of the single-mode fermionic annihilation operator. -/
@[simp, grind =]
theorem fermionAnnihilate_sq : fermionAnnihilate ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Nilpotency `(â†) ^ 2 = 0` of the single-mode fermionic creation operator. -/
@[simp, grind =]
theorem fermionCreate_sq : fermionCreate ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Annihilation annihilates the vacuum state: `â |0⟩ = 0`. -/
@[simp, grind =]
theorem fermionAnnihilate_mulVec_vacuum : fermionAnnihilate.mulVec fermionVacuum = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Creation maps the vacuum state to the excited state: `â† |0⟩ = |1⟩`. -/
@[simp, grind =]
theorem fermionCreate_mulVec_vacuum : fermionCreate.mulVec fermionVacuum = fermionExcited := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Annihilation maps the excited state back to the vacuum state: `â |1⟩ = |0⟩`. -/
@[simp, grind =]
theorem fermionAnnihilate_mulVec_excited :
    fermionAnnihilate.mulVec fermionExcited = fermionVacuum := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Creation annihilates the singly-occupied state: `â† |1⟩ = 0`. -/
@[simp, grind =]
theorem fermionCreate_mulVec_excited : fermionCreate.mulVec fermionExcited = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- The number operator `â† â` vanishes on the vacuum state `|0⟩`. -/
@[simp, grind =]
theorem fermionNumberOp_mulVec_vacuum : fermionNumberOp.mulVec fermionVacuum = 0 := by
  rw [fermionNumberOp_def, ← Matrix.mulVec_mulVec, fermionAnnihilate_mulVec_vacuum,
    Matrix.mulVec_zero]

/-- The number operator `â† â` fixes the excited state `|1⟩`. -/
@[simp, grind =]
theorem fermionNumberOp_mulVec_excited :
    fermionNumberOp.mulVec fermionExcited = fermionExcited := by
  rw [fermionNumberOp_def, ← Matrix.mulVec_mulVec, fermionAnnihilate_mulVec_excited,
    fermionCreate_mulVec_vacuum]

/-- `fermionAnnihilate` is odd (degree `1`) in `Superalgebra.checkerboardGrading ℂ`. -/
theorem fermionAnnihilate_mem_checkerboardGrading_one :
    fermionAnnihilate ∈ Superalgebra.checkerboardGrading ℂ 1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- `fermionCreate` is odd (degree `1`) in `Superalgebra.checkerboardGrading ℂ`. -/
theorem fermionCreate_mem_checkerboardGrading_one :
    fermionCreate ∈ Superalgebra.checkerboardGrading ℂ 1 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- `fermionNumberOp` is even (degree `0`) in `Superalgebra.checkerboardGrading ℂ`. -/
theorem fermionNumberOp_mem_checkerboardGrading_zero :
    fermionNumberOp ∈ Superalgebra.checkerboardGrading ℂ 0 := by
  rw [fermionNumberOp_def]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [← h11]
  exact SetLike.mul_mem_graded fermionCreate_mem_checkerboardGrading_one
    fermionAnnihilate_mem_checkerboardGrading_one

end SingleModeFock

/-! ### Holomorphic Grassmann algebra, Berezin integration, and fermionic Wigner operator -/

section FermionicWignerAndWeyl

/-- First holomorphic Grassmann coordinate `η` in `ExteriorAlgebra ℂ (Fin 4 → ℂ)`. -/
def etaVar : ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  ExteriorAlgebra.ι ℂ (Pi.single 0 1)

/-- Conjugate holomorphic Grassmann coordinate `η^*` in `ExteriorAlgebra ℂ (Fin 4 → ℂ)`. -/
def etaStarVar : ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  ExteriorAlgebra.ι ℂ (Pi.single 1 1)

/-- Holomorphic Grassmann integration variable `ξ` in `ExteriorAlgebra ℂ (Fin 4 → ℂ)`. -/
def xiVar : ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  ExteriorAlgebra.ι ℂ (Pi.single 2 1)

/-- Conjugate Grassmann integration variable `ξ^*` in `ExteriorAlgebra ℂ (Fin 4 → ℂ)`. -/
def xiStarVar : ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  ExteriorAlgebra.ι ℂ (Pi.single 3 1)

private lemma grassmann_gen_mul_self (k : Fin 4) :
    ExteriorAlgebra.ι ℂ (Pi.single k (1 : ℂ) : Fin 4 → ℂ) *
      ExteriorAlgebra.ι ℂ (Pi.single k (1 : ℂ) : Fin 4 → ℂ) = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private lemma grassmann_gen_anticomm (j k : Fin 4) :
    ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ) : Fin 4 → ℂ) *
      ExteriorAlgebra.ι ℂ (Pi.single k (1 : ℂ) : Fin 4 → ℂ) =
      -(ExteriorAlgebra.ι ℂ (Pi.single k (1 : ℂ) : Fin 4 → ℂ) *
        ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ) : Fin 4 → ℂ)) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := ℂ)
    ((Pi.single j (1 : ℂ) : Fin 4 → ℂ) + (Pi.single k (1 : ℂ) : Fin 4 → ℂ))
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero (R := ℂ),
    ExteriorAlgebra.ι_sq_zero (R := ℂ), zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

@[simp, grind =] theorem etaVar_mul_etaVar : etaVar * etaVar = 0 := grassmann_gen_mul_self 0
@[simp, grind =] theorem etaStarVar_mul_etaStarVar : etaStarVar * etaStarVar = 0 :=
  grassmann_gen_mul_self 1
@[simp, grind =] theorem xiVar_mul_xiVar : xiVar * xiVar = 0 := grassmann_gen_mul_self 2
@[simp, grind =] theorem xiStarVar_mul_xiStarVar : xiStarVar * xiStarVar = 0 :=
  grassmann_gen_mul_self 3

theorem etaVar_mul_etaStarVar : etaVar * etaStarVar = -(etaStarVar * etaVar) :=
  grassmann_gen_anticomm 0 1

theorem etaStarVar_mul_etaVar : etaStarVar * etaVar = -(etaVar * etaStarVar) :=
  grassmann_gen_anticomm 1 0

theorem xiVar_mul_xiStarVar : xiVar * xiStarVar = -(xiStarVar * xiVar) :=
  grassmann_gen_anticomm 2 3

theorem xiStarVar_mul_xiVar : xiStarVar * xiVar = -(xiVar * xiStarVar) :=
  grassmann_gen_anticomm 3 2

theorem etaVar_mul_xiVar : etaVar * xiVar = -(xiVar * etaVar) :=
  grassmann_gen_anticomm 0 2

theorem xiVar_mul_etaVar : xiVar * etaVar = -(etaVar * xiVar) :=
  grassmann_gen_anticomm 2 0

theorem etaStarVar_mul_xiVar : etaStarVar * xiVar = -(xiVar * etaStarVar) :=
  grassmann_gen_anticomm 1 2

theorem xiVar_mul_etaStarVar : xiVar * etaStarVar = -(etaStarVar * xiVar) :=
  grassmann_gen_anticomm 2 1

theorem etaVar_mul_xiStarVar : etaVar * xiStarVar = -(xiStarVar * etaVar) :=
  grassmann_gen_anticomm 0 3

theorem xiStarVar_mul_etaVar : xiStarVar * etaVar = -(etaVar * xiStarVar) :=
  grassmann_gen_anticomm 3 0

theorem etaStarVar_mul_xiStarVar : etaStarVar * xiStarVar = -(xiStarVar * etaStarVar) :=
  grassmann_gen_anticomm 1 3

theorem xiStarVar_mul_etaStarVar : xiStarVar * etaStarVar = -(etaStarVar * xiStarVar) :=
  grassmann_gen_anticomm 3 1

private lemma etaVar_mul_etaStarVar_mul_etaVar : etaVar * (etaStarVar * etaVar) = 0 := by
  rw [etaStarVar_mul_etaVar, mul_neg, ← mul_assoc, etaVar_mul_etaVar, zero_mul, neg_zero]

private lemma etaStarVar_mul_etaStarVar_mul_etaVar :
    etaStarVar * (etaStarVar * etaVar) = 0 := by
  rw [← mul_assoc, etaStarVar_mul_etaStarVar, zero_mul]

private lemma etaStarVar_mul_etaVar_mul_etaStarVar :
    etaStarVar * (etaVar * etaStarVar) = 0 := by
  rw [← mul_assoc, etaStarVar_mul_etaVar, neg_mul, mul_assoc, etaStarVar_mul_etaStarVar, mul_zero,
    neg_zero]

private lemma xiStarVar_mul_xiVar_mul_xiStarVar :
    xiStarVar * (xiVar * xiStarVar) = 0 := by
  rw [← mul_assoc, xiStarVar_mul_xiVar, neg_mul, mul_assoc, xiStarVar_mul_xiStarVar, mul_zero,
    neg_zero]

/-- Entrywise embedding of a complex `2 × 2` matrix into
`Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ))`. -/
def liftComplexMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ)) :=
  M.map (algebraMap ℂ (ExteriorAlgebra ℂ (Fin 4 → ℂ)))

@[simp, grind =]
theorem liftComplexMatrix_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    liftComplexMatrix M i j = algebraMap ℂ (ExteriorAlgebra ℂ (Fin 4 → ℂ)) (M i j) := rfl

/-- Multiplication in the `ZMod 2`-graded super-tensor product
`ExteriorAlgebra ℂ (Fin 4 → ℂ) ⊗̂ Matrix (Fin 2) (Fin 2) ℂ`: off-diagonal matrix entries
`(i ≠ k)` anticommute with odd Grassmann coefficients via `CliffordAlgebra.involute`. -/
def superGrassmannMul
    (A B : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ))) :
    Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ)) :=
  Matrix.of fun i j ↦
    ∑ k : Fin 2,
      A i k * (if i = k then B k j
        else CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ))) (B k j))

/-- Definitional unfolding of `superGrassmannMul`. -/
theorem superGrassmannMul_def
    (A B : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ))) :
    superGrassmannMul A B =
      Matrix.of fun i j ↦
        ∑ k : Fin 2,
          A i k * (if i = k then B k j
            else CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ))) (B k j)) := rfl

@[simp, grind =]
theorem superGrassmannMul_apply
    (A B : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ))) (i j : Fin 2) :
    superGrassmannMul A B i j =
      ∑ k : Fin 2,
        A i k * (if i = k then B k j
          else CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ))) (B k j)) := rfl

/-- Left unit law for `superGrassmannMul`. -/
@[simp, grind =]
theorem superGrassmannMul_one_left
    (A : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ))) :
    superGrassmannMul 1 A = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Right unit law for `superGrassmannMul`. -/
@[simp, grind =]
theorem superGrassmannMul_one_right
    (A : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ))) :
    superGrassmannMul A 1 = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Berezin integral `∫ dξ^* dξ` on `ExteriorAlgebra ℂ (Fin 4 → ℂ)`, implemented as
`contractLeft (LinearMap.proj 3) ∘ₗ contractLeft (LinearMap.proj 2)`. -/
def berezinXi :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ))) (LinearMap.proj 3)).comp
    (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ))) (LinearMap.proj 2))

/-- Definitional unfolding of `berezinXi`. -/
theorem berezinXi_def :
    berezinXi =
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ)))
        (LinearMap.proj 3)).comp
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ)))
          (LinearMap.proj 2)) := rfl

/-- Berezin integral `∫ dη^* dη : ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ℂ`, extracting the scalar
coefficient of `η η^*` via left interior contractions and `Superalgebra.exteriorAugmentation`. -/
def berezinEta : ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
  (Superalgebra.exteriorAugmentation ℂ (Fin 4 → ℂ)).toLinearMap.comp
    ((CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ)))
      (LinearMap.proj 1)).comp
      (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ))) (LinearMap.proj 0)))

/-- Definitional unfolding of `berezinEta`. -/
theorem berezinEta_def :
    berezinEta =
      (Superalgebra.exteriorAugmentation ℂ (Fin 4 → ℂ)).toLinearMap.comp
        ((CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ)))
          (LinearMap.proj 1)).comp
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ)))
            (LinearMap.proj 0))) := rfl

private lemma proj_single_eq (j k : Fin 4) :
    (LinearMap.proj j : Module.Dual ℂ (Fin 4 → ℂ)) (Pi.single k (1 : ℂ)) =
      if j = k then 1 else 0 := by
  simp only [LinearMap.proj_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

private lemma contractLeft_proj_gen (j k : Fin 4) :
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ))) (LinearMap.proj j)
      (ExteriorAlgebra.ι ℂ (Pi.single k (1 : ℂ) : Fin 4 → ℂ)) =
      if j = k then 1 else 0 := by
  rw [CliffordAlgebra.contractLeft_ι, proj_single_eq]
  split_ifs <;> simp

@[simp, grind =]
theorem berezinXi_one : berezinXi 1 = 0 := by
  simp [berezinXi_def, CliffordAlgebra.contractLeft_one]

@[simp, grind =]
theorem berezinXi_etaVar : berezinXi etaVar = 0 := by
  simp [berezinXi_def, etaVar]

@[simp, grind =]
theorem berezinXi_etaStarVar : berezinXi etaStarVar = 0 := by
  simp [berezinXi_def, etaStarVar]

@[simp, grind =]
theorem berezinXi_etaStarVar_mul_etaVar : berezinXi (etaStarVar * etaVar) = 0 := by
  simp [berezinXi_def, etaStarVar, etaVar, CliffordAlgebra.contractLeft_ι_mul]

@[simp, grind =]
theorem berezinXi_xiVar : berezinXi xiVar = 0 := by
  simp [berezinXi_def, xiVar, CliffordAlgebra.contractLeft_one]

@[simp, grind =]
theorem berezinXi_xiStarVar : berezinXi xiStarVar = 0 := by
  simp [berezinXi_def, xiStarVar]

@[simp, grind =]
theorem berezinXi_xiStarVar_mul_etaVar : berezinXi (xiStarVar * etaVar) = 0 := by
  simp [berezinXi_def, xiStarVar, etaVar, CliffordAlgebra.contractLeft_ι_mul]

@[simp, grind =]
theorem berezinXi_etaStarVar_mul_xiVar : berezinXi (etaStarVar * xiVar) = 0 := by
  simp [berezinXi_def, etaStarVar, xiVar, CliffordAlgebra.contractLeft_ι_mul]

@[simp, grind =]
theorem berezinXi_xiVar_mul_xiStarVar : berezinXi (xiVar * xiStarVar) = 1 := by
  simp [berezinXi_def, xiVar, xiStarVar, CliffordAlgebra.contractLeft_ι_mul]

@[simp, grind =]
theorem berezinXi_xiVar_mul_xiStarVar_mul_etaVar :
    berezinXi (xiVar * xiStarVar * etaVar) = etaVar := by
  rw [mul_assoc]
  simp [berezinXi_def, xiVar, xiStarVar, etaVar, CliffordAlgebra.contractLeft_ι_mul]

@[simp, grind =]
theorem berezinXi_xiVar_mul_xiStarVar_mul_etaStarVar :
    berezinXi (xiVar * xiStarVar * etaStarVar) = etaStarVar := by
  rw [mul_assoc]
  simp [berezinXi_def, xiVar, xiStarVar, etaStarVar, CliffordAlgebra.contractLeft_ι_mul]

@[simp, grind =]
theorem berezinXi_xiVar_mul_xiStarVar_mul_etaStarVar_mul_etaVar :
    berezinXi (xiVar * xiStarVar * (etaStarVar * etaVar)) = etaStarVar * etaVar := by
  rw [mul_assoc]
  simp [berezinXi_def, xiVar, xiStarVar, etaStarVar, etaVar, CliffordAlgebra.contractLeft_ι_mul]

@[simp, grind =]
theorem berezinEta_one : berezinEta 1 = 0 := by
  simp [berezinEta_def, CliffordAlgebra.contractLeft_one]

@[simp, grind =]
theorem berezinEta_etaVar : berezinEta etaVar = 0 := by
  simp [berezinEta_def, etaVar, CliffordAlgebra.contractLeft_one]

@[simp, grind =]
theorem berezinEta_etaStarVar : berezinEta etaStarVar = 0 := by
  simp [berezinEta_def, etaStarVar]

@[simp, grind =]
theorem berezinEta_etaVar_mul_etaStarVar : berezinEta (etaVar * etaStarVar) = 1 := by
  simp [berezinEta_def, etaVar, etaStarVar, CliffordAlgebra.contractLeft_ι_mul]

@[simp, grind =]
theorem berezinEta_etaStarVar_mul_etaVar : berezinEta (etaStarVar * etaVar) = -1 := by
  rw [etaStarVar_mul_etaVar, map_neg, berezinEta_etaVar_mul_etaStarVar]

/-- The Wigner exponent `X = ξ^*(â - η) - (â† - η^*)ξ` in the super-tensor matrix algebra. -/
def fermionWignerGenerator :
    Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ)) :=
  xiStarVar • liftComplexMatrix fermionAnnihilate -
    (xiStarVar * etaVar) • (1 : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ))) -
    superGrassmannMul (liftComplexMatrix fermionCreate) (xiVar • 1) +
    (etaStarVar * xiVar) • (1 : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ)))

/-- Super-tensor square `X ⋆ X` of `fermionWignerGenerator`. -/
def fermionWignerGeneratorSq :
    Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ)) :=
  superGrassmannMul fermionWignerGenerator fermionWignerGenerator

private lemma fermionWignerGenerator_entries :
    fermionWignerGenerator 0 0 = -(xiStarVar * etaVar) + etaStarVar * xiVar ∧
    fermionWignerGenerator 0 1 = xiStarVar ∧
    fermionWignerGenerator 1 0 = xiVar ∧
    fermionWignerGenerator 1 1 = -(xiStarVar * etaVar) + etaStarVar * xiVar := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [fermionWignerGenerator, superGrassmannMul_apply, xiVar, CliffordAlgebra.involute_ι,
      sub_eq_add_neg, add_assoc, add_comm]

private lemma grassmann_aux_prod1 :
    xiStarVar * etaVar * (etaStarVar * xiVar) = xiVar * xiStarVar * (etaStarVar * etaVar) := by
  calc
    xiStarVar * etaVar * (etaStarVar * xiVar)
      = xiStarVar * (etaVar * etaStarVar) * xiVar := by simp only [mul_assoc]
    _ = -(xiStarVar * (etaStarVar * etaVar) * xiVar) := by
          rw [etaVar_mul_etaStarVar, mul_neg, neg_mul]
    _ = -(xiStarVar * (etaStarVar * (etaVar * xiVar))) := by simp only [mul_assoc]
    _ = xiStarVar * (etaStarVar * (xiVar * etaVar)) := by
          rw [etaVar_mul_xiVar, mul_neg, mul_neg, neg_neg]
    _ = xiStarVar * ((etaStarVar * xiVar) * etaVar) := by simp only [mul_assoc]
    _ = -(xiStarVar * ((xiVar * etaStarVar) * etaVar)) := by
          rw [etaStarVar_mul_xiVar, neg_mul, mul_neg]
    _ = -(xiStarVar * xiVar * (etaStarVar * etaVar)) := by simp only [mul_assoc]
    _ = xiVar * xiStarVar * (etaStarVar * etaVar) := by
          rw [xiStarVar_mul_xiVar, neg_mul, neg_neg]

private lemma grassmann_aux_prod2 :
    etaStarVar * xiVar * (xiStarVar * etaVar) = xiVar * xiStarVar * (etaStarVar * etaVar) := by
  calc
    etaStarVar * xiVar * (xiStarVar * etaVar)
      = -(xiVar * etaStarVar) * (xiStarVar * etaVar) := by rw [etaStarVar_mul_xiVar]
    _ = -(xiVar * (etaStarVar * xiStarVar) * etaVar) := by simp only [mul_assoc, neg_mul]
    _ = xiVar * xiStarVar * (etaStarVar * etaVar) := by
          rw [etaStarVar_mul_xiStarVar, mul_neg, neg_mul, neg_neg]
          simp only [mul_assoc]

private lemma grassmann_aux_prod3 :
    xiStarVar * (etaStarVar * xiVar) = xiVar * xiStarVar * etaStarVar := by
  calc
    xiStarVar * (etaStarVar * xiVar)
      = -(xiStarVar * (xiVar * etaStarVar)) := by rw [etaStarVar_mul_xiVar, mul_neg]
    _ = -(xiStarVar * xiVar) * etaStarVar := by simp only [mul_assoc, neg_mul]
    _ = xiVar * xiStarVar * etaStarVar := by rw [xiStarVar_mul_xiVar, neg_neg]

private lemma grassmann_aux_prod4 :
    etaStarVar * xiVar * xiStarVar = xiVar * xiStarVar * etaStarVar := by
  calc
    etaStarVar * xiVar * xiStarVar
      = -(xiVar * etaStarVar) * xiStarVar := by rw [etaStarVar_mul_xiVar]
    _ = -(xiVar * (etaStarVar * xiStarVar)) := by simp only [mul_assoc, neg_mul]
    _ = xiVar * xiStarVar * etaStarVar := by
          rw [etaStarVar_mul_xiStarVar, mul_neg, neg_neg, mul_assoc]

private lemma grassmann_aux_prod5 :
    xiStarVar * etaVar * xiVar = xiVar * xiStarVar * etaVar := by
  calc
    xiStarVar * etaVar * xiVar
      = xiStarVar * (etaVar * xiVar) := by simp only [mul_assoc]
    _ = -(xiStarVar * (xiVar * etaVar)) := by rw [etaVar_mul_xiVar, mul_neg]
    _ = -(xiStarVar * xiVar) * etaVar := by simp only [mul_assoc, neg_mul]
    _ = xiVar * xiStarVar * etaVar := by rw [xiStarVar_mul_xiVar, neg_neg]

private lemma grassmann_aux_sq_diag :
    (-(xiStarVar * etaVar) + etaStarVar * xiVar) * (-(xiStarVar * etaVar) + etaStarVar * xiVar) =
      -((2 : ℂ) • (xiVar * xiStarVar * (etaStarVar * etaVar))) := by
  have hsq1 : xiStarVar * etaVar * (xiStarVar * etaVar) = 0 := by
    calc
      xiStarVar * etaVar * (xiStarVar * etaVar)
        = xiStarVar * (etaVar * xiStarVar) * etaVar := by simp only [mul_assoc]
      _ = -(xiStarVar * (xiStarVar * etaVar) * etaVar) := by
            rw [etaVar_mul_xiStarVar, mul_neg, neg_mul]
      _ = 0 := by rw [← mul_assoc, xiStarVar_mul_xiStarVar, zero_mul, zero_mul, neg_zero]
  have hsq2 : etaStarVar * xiVar * (etaStarVar * xiVar) = 0 := by
    calc
      etaStarVar * xiVar * (etaStarVar * xiVar)
        = etaStarVar * (xiVar * etaStarVar) * xiVar := by simp only [mul_assoc]
      _ = -(etaStarVar * (etaStarVar * xiVar) * xiVar) := by
            rw [xiVar_mul_etaStarVar, mul_neg, neg_mul]
      _ = 0 := by rw [← mul_assoc, etaStarVar_mul_etaStarVar, zero_mul, zero_mul, neg_zero]
  have hexp :
      (-(xiStarVar * etaVar) + etaStarVar * xiVar) *
          (-(xiStarVar * etaVar) + etaStarVar * xiVar) =
        xiStarVar * etaVar * (xiStarVar * etaVar) - xiStarVar * etaVar * (etaStarVar * xiVar) -
          etaStarVar * xiVar * (xiStarVar * etaVar) +
          etaStarVar * xiVar * (etaStarVar * xiVar) := by
    rw [add_mul, mul_add, mul_add, neg_mul, mul_neg, neg_mul, mul_neg, neg_neg]
    abel
  rw [hexp, hsq1, hsq2, grassmann_aux_prod1, grassmann_aux_prod2, two_smul]
  abel

private lemma fermionWignerGeneratorSq_entries :
    fermionWignerGeneratorSq 0 0 =
      xiVar * xiStarVar - (2 : ℂ) • (xiVar * xiStarVar * (etaStarVar * etaVar)) ∧
    fermionWignerGeneratorSq 0 1 = (2 : ℂ) • (xiVar * xiStarVar * etaStarVar) ∧
    fermionWignerGeneratorSq 1 0 = -((2 : ℂ) • (xiVar * xiStarVar * etaVar)) ∧
    fermionWignerGeneratorSq 1 1 =
      -(xiVar * xiStarVar) - (2 : ℂ) • (xiVar * xiStarVar * (etaStarVar * etaVar)) := by
  obtain ⟨g00, g01, g10, g11⟩ := fermionWignerGenerator_entries
  have hinv_diag :
      CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ)))
        (-(xiStarVar * etaVar) + etaStarVar * xiVar) =
      -(xiStarVar * etaVar) + etaStarVar * xiVar := by
    simp [etaVar, etaStarVar, xiVar, xiStarVar, CliffordAlgebra.involute_ι]
  have hinv_xi :
      CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ))) xiVar = -xiVar := by
    simp [xiVar, CliffordAlgebra.involute_ι]
  have hinv_xiStar :
      CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ))) xiStarVar = -xiStarVar := by
    simp [xiStarVar, CliffordAlgebra.involute_ι]
  have h01_a : xiStarVar * etaVar * xiStarVar = 0 := by
    rw [mul_assoc, etaVar_mul_xiStarVar, mul_neg, ← mul_assoc, xiStarVar_mul_xiStarVar, zero_mul,
      neg_zero]
  have h01_b : xiStarVar * (xiStarVar * etaVar) = 0 := by
    rw [← mul_assoc, xiStarVar_mul_xiStarVar, zero_mul]
  have h10_a : etaStarVar * xiVar * xiVar = 0 := by
    rw [mul_assoc, xiVar_mul_xiVar, mul_zero]
  have h10_b : xiVar * (etaStarVar * xiVar) = 0 := by
    rw [etaStarVar_mul_xiVar, mul_neg, ← mul_assoc, xiVar_mul_xiVar, zero_mul, neg_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fermionWignerGeneratorSq, superGrassmannMul_apply, Fin.sum_univ_two, g00, g01, g10,
      ↓reduceIte, zero_ne_one, hinv_xi, mul_neg]
    rw [grassmann_aux_sq_diag, xiStarVar_mul_xiVar]
    abel
  · simp only [fermionWignerGeneratorSq, superGrassmannMul_apply, Fin.sum_univ_two, g00, g01, g11,
      ↓reduceIte, zero_ne_one, hinv_diag, add_mul, mul_add, neg_mul, mul_neg, h01_a, h01_b,
      neg_zero, zero_add]
    rw [grassmann_aux_prod3, grassmann_aux_prod4, two_smul]
  · simp only [fermionWignerGeneratorSq, superGrassmannMul_apply, Fin.sum_univ_two, g00, g10, g11,
      ↓reduceIte, one_ne_zero, hinv_diag, add_mul, mul_add, neg_mul, mul_neg, h10_a, h10_b,
      add_zero]
    rw [grassmann_aux_prod5, mul_assoc, two_smul]
    abel
  · simp only [fermionWignerGeneratorSq, superGrassmannMul_apply, Fin.sum_univ_two, g01, g10, g11,
      ↓reduceIte, one_ne_zero, hinv_xiStar, mul_neg]
    rw [grassmann_aux_sq_diag]
    abel

/-- Exact cubic nilpotency `X ⋆ (X ⋆ X) = 0` of the fermionic Wigner exponent, ensuring the
truncated second-order exponential `1 + X + (1/2) X^2` is exact. -/
theorem fermionWignerGenerator_cube_eq_zero :
    superGrassmannMul fermionWignerGenerator fermionWignerGeneratorSq = 0 := by
  obtain ⟨g00, g01, g10, g11⟩ := fermionWignerGenerator_entries
  obtain ⟨s00, s01, s10, s11⟩ := fermionWignerGeneratorSq_entries
  have hinv_xx :
      CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ)))
        (xiVar * xiStarVar) = xiVar * xiStarVar := by
    simp [xiVar, xiStarVar, CliffordAlgebra.involute_ι]
  have hinv_xxe :
      CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ)))
        (xiVar * xiStarVar * etaStarVar) = -(xiVar * xiStarVar * etaStarVar) := by
    simp [xiVar, xiStarVar, etaStarVar, CliffordAlgebra.involute_ι]
  have hinv_xxe_eta :
      CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ)))
        (xiVar * xiStarVar * etaVar) = -(xiVar * xiStarVar * etaVar) := by
    simp [xiVar, xiStarVar, etaVar, CliffordAlgebra.involute_ι]
  have hinv_xxee :
      CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ)))
        (xiVar * xiStarVar * (etaStarVar * etaVar)) =
      xiVar * xiStarVar * (etaStarVar * etaVar) := by
    simp [xiVar, xiStarVar, etaStarVar, etaVar, CliffordAlgebra.involute_ι]
  have hk2_0 : xiVar * (xiVar * xiStarVar) = 0 := by
    rw [← mul_assoc, xiVar_mul_xiVar, zero_mul]
  have hk3_0 : xiStarVar * (xiVar * xiStarVar) = 0 :=
    xiStarVar_mul_xiVar_mul_xiStarVar
  have hk2 : ∀ y : ExteriorAlgebra ℂ (Fin 4 → ℂ),
      xiVar * (xiVar * xiStarVar * y) = 0 := fun y ↦ by
    rw [← mul_assoc, hk2_0, zero_mul]
  have hk3 : ∀ y : ExteriorAlgebra ℂ (Fin 4 → ℂ),
      xiStarVar * (xiVar * xiStarVar * y) = 0 := fun y ↦ by
    rw [← mul_assoc, hk3_0, zero_mul]
  have heta_xx : etaVar * (xiVar * xiStarVar) = xiVar * xiStarVar * etaVar := by
    calc
      etaVar * (xiVar * xiStarVar)
        = (etaVar * xiVar) * xiStarVar := by rw [mul_assoc]
      _ = -(xiVar * etaVar) * xiStarVar := by rw [etaVar_mul_xiVar]
      _ = -(xiVar * (etaVar * xiStarVar)) := by rw [neg_mul, mul_assoc]
      _ = xiVar * (xiStarVar * etaVar) := by rw [etaVar_mul_xiStarVar, mul_neg, neg_neg]
      _ = xiVar * xiStarVar * etaVar := by rw [mul_assoc]
  have hk30_0 : xiStarVar * etaVar * (xiVar * xiStarVar) = 0 := by
    rw [mul_assoc, heta_xx, ← mul_assoc, hk3_0, zero_mul]
  have hk12_0 : etaStarVar * xiVar * (xiVar * xiStarVar) = 0 := by
    rw [mul_assoc, hk2_0, mul_zero]
  have hk30 : ∀ y : ExteriorAlgebra ℂ (Fin 4 → ℂ),
      xiStarVar * etaVar * (xiVar * xiStarVar * y) = 0 := fun y ↦ by
    rw [← mul_assoc, hk30_0, zero_mul]
  have hk12 : ∀ y : ExteriorAlgebra ℂ (Fin 4 → ℂ),
      etaStarVar * xiVar * (xiVar * xiStarVar * y) = 0 := fun y ↦ by
    rw [← mul_assoc, hk12_0, zero_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [superGrassmannMul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      g00, g01, g10, g11, s00, s01, s10, s11, hinv_xx, hinv_xxe, hinv_xxe_eta, hinv_xxee,
      Matrix.zero_apply, ↓reduceIte, zero_ne_one, one_ne_zero, map_sub, map_neg, map_smul,
      add_mul, mul_sub, neg_mul, mul_neg, mul_smul_comm, hk2_0, hk3_0, hk2, hk3,
      hk30_0, hk12_0, hk30, hk12, smul_zero, neg_zero, add_zero, sub_zero]

/-- Single-mode fermionic Wigner operator defined via the Berezin integral
`∫ dξ^* dξ exp(ξ^*(â - η) - (â† - η^*)ξ)` of the exact second-order exponential. -/
noncomputable def fermionWignerOpExp :
    Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ)) :=
  ((1 : Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ))) +
    fermionWignerGenerator + (1 / 2 : ℂ) • fermionWignerGeneratorSq).map berezinXi

/-- Closed algebraic form of the single-mode fermionic Wigner operator
`Δ̂_f(η^*, η) = 1/2 - (â† - η^*)(â - η)`. -/
noncomputable def fermionWignerOp :
    Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℂ (Fin 4 → ℂ)) :=
  (1 / 2 : ℂ) • 1 -
    superGrassmannMul (liftComplexMatrix fermionCreate - etaStarVar • 1)
      (liftComplexMatrix fermionAnnihilate - etaVar • 1)

private lemma fermionWignerOp_entries :
    fermionWignerOp 0 0 = (1 / 2 : ℂ) • 1 - etaStarVar * etaVar ∧
    fermionWignerOp 0 1 = etaStarVar ∧
    fermionWignerOp 1 0 = -etaVar ∧
    fermionWignerOp 1 1 = -(1 / 2 : ℂ) • 1 - etaStarVar * etaVar := by
  have hinv_eta :
      CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Fin 4 → ℂ))) etaVar = -etaVar := by
    simp [etaVar, CliffordAlgebra.involute_ι]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [fermionWignerOp, superGrassmannMul_apply, hinv_eta, sub_eq_add_neg]
  module

/-- Exact evaluation of the Berezin-integral Wigner operator `fermionWignerOpExp` as
`1/2 - (â† - η^*)(â - η)`. -/
theorem fermionWignerOpExp_eq : fermionWignerOpExp = fermionWignerOp := by
  obtain ⟨g00, g01, g10, g11⟩ := fermionWignerGenerator_entries
  obtain ⟨s00, s01, s10, s11⟩ := fermionWignerGeneratorSq_entries
  obtain ⟨w00, w01, w10, w11⟩ := fermionWignerOp_entries
  have hhalf2 : ∀ x : ExteriorAlgebra ℂ (Fin 4 → ℂ),
      (1 / 2 : ℂ) • ((2 : ℂ) • x) = x := fun x ↦ by
    rw [smul_smul]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fermionWignerOpExp, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero,
      g00, g01, g10, g11, s00, s01, s10, s11, w00, w01, w10, w11,
      map_add, map_sub, map_neg, map_smul, berezinXi_one, berezinXi_xiStarVar_mul_etaVar,
      berezinXi_etaStarVar_mul_xiVar, berezinXi_xiVar, berezinXi_xiStarVar,
      berezinXi_xiVar_mul_xiStarVar, berezinXi_xiVar_mul_xiStarVar_mul_etaVar,
      berezinXi_xiVar_mul_xiStarVar_mul_etaStarVar,
      berezinXi_xiVar_mul_xiStarVar_mul_etaStarVar_mul_etaVar,
      smul_sub, smul_neg, neg_smul, hhalf2, zero_add, add_zero] <;>
    abel

/-- Single-mode fermionic Weyl correspondence
`Ĥ(â†, â) = ∫ dη^* dη h(η^*, η) Δ̂_f(η^*, η)` mapping a holomorphic Grassmann function `h` to
an operator in `Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def fermionWeylOp :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun h := Matrix.of fun i j ↦ berezinEta (h * fermionWignerOp i j)
  map_add' h₁ h₂ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, add_mul, map_add]
  map_smul' c h := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_mul_assoc, map_smul]

/-- Definitional unfolding of `fermionWeylOp`. -/
theorem fermionWeylOp_def :
    (fermionWeylOp : ExteriorAlgebra ℂ (Fin 4 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) =
      fun h ↦ Matrix.of fun i j ↦ berezinEta (h * fermionWignerOp i j) := rfl

@[simp, grind =]
theorem fermionWeylOp_apply (h : ExteriorAlgebra ℂ (Fin 4 → ℂ)) (i j : Fin 2) :
    fermionWeylOp h i j = berezinEta (h * fermionWignerOp i j) := rfl

/-- Weyl quantization of the unit constant `1` is the identity matrix `1`. -/
@[simp, grind =]
theorem fermionWeylOp_one : fermionWeylOp 1 = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := fermionWignerOp_entries
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fermionWeylOp_apply, h00, h01, h10, h11]

/-- Weyl quantization of `η` is the fermionic annihilation operator `â`. -/
@[simp, grind =]
theorem fermionWeylOp_eta : fermionWeylOp etaVar = fermionAnnihilate := by
  obtain ⟨h00, h01, h10, h11⟩ := fermionWignerOp_entries
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fermionWeylOp_apply, h00, h01, h10, h11, mul_sub, etaVar_mul_etaStarVar_mul_etaVar]

/-- Weyl quantization of `η^*` is the fermionic creation operator `â†`. -/
@[simp, grind =]
theorem fermionWeylOp_etaStar : fermionWeylOp etaStarVar = fermionCreate := by
  obtain ⟨h00, h01, h10, h11⟩ := fermionWignerOp_entries
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fermionWeylOp_apply, h00, h01, h10, h11, mul_sub, etaStarVar_mul_etaStarVar_mul_etaVar]

/-- Weyl quantization of `η^* η` is `â† â - (1 / 2) I`. -/
@[simp, grind =]
theorem fermionWeylOp_etaStar_mul_eta :
    fermionWeylOp (etaStarVar * etaVar) = fermionNumberOp - (1 / 2 : ℂ) • 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := fermionWignerOp_entries
  have hsq : etaStarVar * etaVar * (etaStarVar * etaVar) = 0 := by
    rw [mul_assoc, etaVar_mul_etaStarVar_mul_etaVar, mul_zero]
  have h3a : etaStarVar * etaVar * etaStarVar = 0 := by
    rw [mul_assoc, etaStarVar_mul_etaVar_mul_etaStarVar]
  have h3b : etaStarVar * etaVar * etaVar = 0 := by
    rw [mul_assoc, etaVar_mul_etaVar, mul_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fermionWeylOp_apply, fermionNumberOp_def, h00, h01, h10, h11, mul_sub, hsq, h3a, h3b,
      Matrix.mul_apply] ;
    norm_num

end FermionicWignerAndWeyl

/-! ### Reduced oscillator density matrix, eigenvalues, and operator entanglement entropy -/

section ReducedOscillatorDensity

/-- Positive-chirality effective frequency scale `h_+ = √((ħ + c)(ħ + d))`. -/
noncomputable def chiralScalePlus (ħ c d : ℝ) : ℝ :=
  Real.sqrt ((ħ + c) * (ħ + d))

/-- Definitional unfolding of `chiralScalePlus ħ c d`. -/
theorem chiralScalePlus_def (ħ c d : ℝ) :
    chiralScalePlus ħ c d = Real.sqrt ((ħ + c) * (ħ + d)) := rfl

/-- Negative-chirality effective frequency scale `h_- = √((ħ - c)(ħ - d))`. -/
noncomputable def chiralScaleMinus (ħ c d : ℝ) : ℝ :=
  Real.sqrt ((ħ - c) * (ħ - d))

/-- Definitional unfolding of `chiralScaleMinus ħ c d`. -/
theorem chiralScaleMinus_def (ħ c d : ℝ) :
    chiralScaleMinus ħ c d = Real.sqrt ((ħ - c) * (ħ - d)) := rfl

/-- Holomorphic reduced-state Wigner function
`W_{++}^{(1)}(η^*, η) = 1/2 - ħ (h_+ + h_-) / (2 h_+ h_-) η^* η`. -/
noncomputable def reducedOscillatorWignerHolomorphic (ħ c d : ℝ) :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  ((1 / 2 : ℝ) : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) -
    ((ħ * (chiralScalePlus ħ c d + chiralScaleMinus ħ c d) /
      (2 * chiralScalePlus ħ c d * chiralScaleMinus ħ c d) : ℝ) : ℂ) • (etaStarVar * etaVar)

/-- First reduced density matrix eigenvalue `λ₁ = 1/2 + ħ (h_+ + h_-) / (4 h_+ h_-)`. -/
noncomputable def reducedEigenval1 (ħ c d : ℝ) : ℝ :=
  1 / 2 + ħ * (chiralScalePlus ħ c d + chiralScaleMinus ħ c d) /
    (4 * chiralScalePlus ħ c d * chiralScaleMinus ħ c d)

/-- Definitional unfolding of `reducedEigenval1 ħ c d`. -/
theorem reducedEigenval1_def (ħ c d : ℝ) :
    reducedEigenval1 ħ c d =
      1 / 2 + ħ * (chiralScalePlus ħ c d + chiralScaleMinus ħ c d) /
        (4 * chiralScalePlus ħ c d * chiralScaleMinus ħ c d) := rfl

/-- Second reduced density matrix eigenvalue `λ₂ = 1/2 - ħ (h_+ + h_-) / (4 h_+ h_-)`. -/
noncomputable def reducedEigenval2 (ħ c d : ℝ) : ℝ :=
  1 / 2 - ħ * (chiralScalePlus ħ c d + chiralScaleMinus ħ c d) /
    (4 * chiralScalePlus ħ c d * chiralScaleMinus ħ c d)

/-- Definitional unfolding of `reducedEigenval2 ħ c d`. -/
theorem reducedEigenval2_def (ħ c d : ℝ) :
    reducedEigenval2 ħ c d =
      1 / 2 - ħ * (chiralScalePlus ħ c d + chiralScaleMinus ħ c d) /
        (4 * chiralScalePlus ħ c d * chiralScaleMinus ħ c d) := rfl

/-- Weyl quantization of the reduced holomorphic Wigner function `W_{++}^{(1)}(η^*, η)`
equals the diagonal matrix `diag(λ₁, λ₂)`. -/
theorem reducedOscillatorDensityOp_eq (ħ c d : ℝ) :
    fermionWeylOp (reducedOscillatorWignerHolomorphic ħ c d) =
      Matrix.diagonal
        ![((reducedEigenval1 ħ c d : ℝ) : ℂ), ((reducedEigenval2 ħ c d : ℝ) : ℂ)] := by
  rw [reducedOscillatorWignerHolomorphic, map_sub, map_smul, map_smul, fermionWeylOp_one,
    fermionWeylOp_etaStar_mul_eta]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reducedEigenval1, reducedEigenval2, fermionNumberOp_def, Matrix.mul_apply] <;>
    ring

/-- The vacuum state `|0⟩` is an eigenvector of `Ŵ_{++}^{(1)}` with eigenvalue `λ₁`. -/
theorem reducedOscillatorDensityOp_mulVec_vacuum (ħ c d : ℝ) :
    (fermionWeylOp (reducedOscillatorWignerHolomorphic ħ c d)).mulVec fermionVacuum =
      ((reducedEigenval1 ħ c d : ℝ) : ℂ) • fermionVacuum := by
  rw [reducedOscillatorDensityOp_eq]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- The excited state `|1⟩` is an eigenvector of `Ŵ_{++}^{(1)}` with eigenvalue `λ₂`. -/
theorem reducedOscillatorDensityOp_mulVec_excited (ħ c d : ℝ) :
    (fermionWeylOp (reducedOscillatorWignerHolomorphic ħ c d)).mulVec fermionExcited =
      ((reducedEigenval2 ħ c d : ℝ) : ℂ) • fermionExcited := by
  rw [reducedOscillatorDensityOp_eq]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Trace normalization `λ₁ + λ₂ = 1` of the reduced density matrix eigenvalues. -/
theorem reducedEigenval_sum_eq_one (ħ c d : ℝ) :
    reducedEigenval1 ħ c d + reducedEigenval2 ħ c d = 1 := by
  unfold reducedEigenval1 reducedEigenval2
  ring

private lemma chiralScalePlus_pos {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ) :
    0 < chiralScalePlus ħ c d := by
  rw [abs_lt] at hc hd
  exact Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))

private lemma chiralScaleMinus_pos {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ) :
    0 < chiralScaleMinus ħ c d := by
  rw [abs_lt] at hc hd
  exact Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))

private lemma two_mul_chiralScalePlus_le {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ) :
    2 * chiralScalePlus ħ c d ≤ 2 * ħ + (c + d) := by
  rw [abs_lt] at hc hd
  have h1 : 0 ≤ ħ + c := by linarith
  have h2 : 0 ≤ ħ + d := by linarith
  have hsq : 0 ≤ (Real.sqrt (ħ + c) - Real.sqrt (ħ + d)) ^ 2 := sq_nonneg _
  dsimp only [chiralScalePlus]
  rw [Real.sqrt_mul h1]
  rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
  linarith

private lemma two_mul_chiralScaleMinus_le {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ) :
    2 * chiralScaleMinus ħ c d ≤ 2 * ħ - (c + d) := by
  rw [abs_lt] at hc hd
  have h1 : 0 ≤ ħ - c := by linarith
  have h2 : 0 ≤ ħ - d := by linarith
  have hsq : 0 ≤ (Real.sqrt (ħ - c) - Real.sqrt (ħ - d)) ^ 2 := sq_nonneg _
  dsimp only [chiralScaleMinus]
  rw [Real.sqrt_mul h1]
  rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
  linarith

private lemma chiral_ratio_ge_half {ħ c d : ℝ} (hħ : 0 < ħ) (hc : |c| < ħ) (hd : |d| < ħ) :
    1 / 2 ≤ ħ * (chiralScalePlus ħ c d + chiralScaleMinus ħ c d) /
      (4 * chiralScalePlus ħ c d * chiralScaleMinus ħ c d) := by
  have hp : 0 < chiralScalePlus ħ c d := chiralScalePlus_pos hc hd
  have hm : 0 < chiralScaleMinus ħ c d := chiralScaleMinus_pos hc hd
  have hple : 2 * chiralScalePlus ħ c d ≤ 2 * ħ + (c + d) := two_mul_chiralScalePlus_le hc hd
  have hmle : 2 * chiralScaleMinus ħ c d ≤ 2 * ħ - (c + d) := two_mul_chiralScaleMinus_le hc hd
  rw [abs_lt] at hc hd
  set s := c + d
  have hden1 : 0 < 2 * ħ + s := by linarith
  have hden2 : 0 < 2 * ħ - s := by linarith
  have hinv1 : 2 / (2 * ħ + s) ≤ 1 / chiralScalePlus ħ c d := by
    rw [div_le_div_iff₀ hden1 hp]
    linarith
  have hinv2 : 2 / (2 * ħ - s) ≤ 1 / chiralScaleMinus ħ c d := by
    rw [div_le_div_iff₀ hden2 hm]
    linarith
  have hden3 : 0 < 4 * ħ ^ 2 - s ^ 2 := by
    have : 4 * ħ ^ 2 - s ^ 2 = (2 * ħ + s) * (2 * ħ - s) := by ring
    rw [this]
    exact mul_pos hden1 hden2
  have hcomb : 2 / (2 * ħ + s) + 2 / (2 * ħ - s) = 8 * ħ / (4 * ħ ^ 2 - s ^ 2) := by
    rw [div_add_div _ _ hden1.ne' hden2.ne',
      div_eq_div_iff (mul_ne_zero hden1.ne' hden2.ne') hden3.ne']
    ring
  have hden4 : 0 < 4 * ħ ^ 2 := by positivity
  have hge2 : 2 / ħ ≤ 8 * ħ / (4 * ħ ^ 2 - s ^ 2) := by
    have hstep1 : 2 / ħ = 8 * ħ / (4 * ħ ^ 2) := by
      field_simp [hħ.ne']
      ring
    rw [hstep1, div_le_div_iff₀ hden4 hden3]
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith
  have hsum_inv : 2 / ħ ≤ 1 / chiralScalePlus ħ c d + 1 / chiralScaleMinus ħ c d := by
    linarith
  have hrewrite :
      ħ * (chiralScalePlus ħ c d + chiralScaleMinus ħ c d) /
        (4 * chiralScalePlus ħ c d * chiralScaleMinus ħ c d) =
      (ħ / 4) * (1 / chiralScalePlus ħ c d + 1 / chiralScaleMinus ħ c d) := by
    field_simp [hp.ne', hm.ne']
    ring
  rw [hrewrite]
  have hhalf : 1 / 2 = (ħ / 4) * (2 / ħ) := by
    field_simp [hħ.ne']
    ring
  rw [hhalf]
  exact mul_le_mul_of_nonneg_left hsum_inv (by positivity)

private lemma chiral_ratio_gt_half {ħ c d : ℝ} (hħ : 0 < ħ) (hc : |c| < ħ) (hd : |d| < ħ)
    (hne : c ≠ 0 ∨ d ≠ 0) :
    1 / 2 < ħ * (chiralScalePlus ħ c d + chiralScaleMinus ħ c d) /
      (4 * chiralScalePlus ħ c d * chiralScaleMinus ħ c d) := by
  have hp : 0 < chiralScalePlus ħ c d := chiralScalePlus_pos hc hd
  have hm : 0 < chiralScaleMinus ħ c d := chiralScaleMinus_pos hc hd
  have hple : 2 * chiralScalePlus ħ c d ≤ 2 * ħ + (c + d) := two_mul_chiralScalePlus_le hc hd
  have hmle : 2 * chiralScaleMinus ħ c d ≤ 2 * ħ - (c + d) := two_mul_chiralScaleMinus_le hc hd
  rw [abs_lt] at hc hd
  set s := c + d
  have hden1 : 0 < 2 * ħ + s := by linarith
  have hden2 : 0 < 2 * ħ - s := by linarith
  have hinv1 : 2 / (2 * ħ + s) ≤ 1 / chiralScalePlus ħ c d := by
    rw [div_le_div_iff₀ hden1 hp]; linarith
  have hinv2 : 2 / (2 * ħ - s) ≤ 1 / chiralScaleMinus ħ c d := by
    rw [div_le_div_iff₀ hden2 hm]; linarith
  have hden3 : 0 < 4 * ħ ^ 2 - s ^ 2 := by
    have : 4 * ħ ^ 2 - s ^ 2 = (2 * ħ + s) * (2 * ħ - s) := by ring
    rw [this]; exact mul_pos hden1 hden2
  have hcomb : 2 / (2 * ħ + s) + 2 / (2 * ħ - s) = 8 * ħ / (4 * ħ ^ 2 - s ^ 2) := by
    rw [div_add_div _ _ hden1.ne' hden2.ne',
      div_eq_div_iff (mul_ne_zero hden1.ne' hden2.ne') hden3.ne']
    ring
  have hden4 : 0 < 4 * ħ ^ 2 := by positivity
  have hgt2 : 2 / ħ < 1 / chiralScalePlus ħ c d + 1 / chiralScaleMinus ħ c d := by
    by_cases hcd : c = d
    · subst hcd
      have hc_ne : c ≠ 0 := by rcases hne with hc0 | hc0 <;> exact hc0
      have hs_ne : s ≠ 0 := by
        dsimp [s]
        rw [← two_mul]
        exact mul_ne_zero two_ne_zero hc_ne
      have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
      have hstrict : 2 / ħ < 8 * ħ / (4 * ħ ^ 2 - s ^ 2) := by
        have hstep1 : 2 / ħ = 8 * ħ / (4 * ħ ^ 2) := by
          field_simp [hħ.ne']
          ring
        rw [hstep1, div_lt_div_iff₀ hden4 hden3]
        nlinarith
      linarith
    · have h1 : 0 ≤ ħ + c := by linarith
      have h2 : 0 ≤ ħ + d := by linarith
      have hsqrt_ne : Real.sqrt (ħ + c) ≠ Real.sqrt (ħ + d) := fun h ↦ hcd <| by
        have hsq := congrArg (fun x ↦ x ^ 2) h
        rw [Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
        linarith
      have hsq : 0 < (Real.sqrt (ħ + c) - Real.sqrt (ħ + d)) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hsqrt_ne)
      rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
      have hmul : Real.sqrt ((ħ + c) * (ħ + d)) = Real.sqrt (ħ + c) * Real.sqrt (ħ + d) :=
        Real.sqrt_mul h1 _
      have hplt : 2 * chiralScalePlus ħ c d < 2 * ħ + s := by
        dsimp only [chiralScalePlus, s]
        rw [hmul]
        linarith
      have hinv1_lt : 2 / (2 * ħ + s) < 1 / chiralScalePlus ħ c d := by
        rw [div_lt_div_iff₀ hden1 hp]; linarith
      have hge2 : 2 / ħ ≤ 8 * ħ / (4 * ħ ^ 2 - s ^ 2) := by
        have hstep1 : 2 / ħ = 8 * ħ / (4 * ħ ^ 2) := by
          field_simp [hħ.ne']
          ring
        rw [hstep1, div_le_div_iff₀ hden4 hden3]
        have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
        nlinarith
      linarith
  have hrewrite :
      ħ * (chiralScalePlus ħ c d + chiralScaleMinus ħ c d) /
        (4 * chiralScalePlus ħ c d * chiralScaleMinus ħ c d) =
      (ħ / 4) * (1 / chiralScalePlus ħ c d + 1 / chiralScaleMinus ħ c d) := by
    field_simp [hp.ne', hm.ne']
    ring
  rw [hrewrite]
  have hhalf : 1 / 2 = (ħ / 4) * (2 / ħ) := by
    field_simp [hħ.ne']
    ring
  rw [hhalf]
  exact mul_lt_mul_of_pos_left hgt2 (by positivity)

/-- Spectral bounds for the reduced density matrix eigenvalues `λ₁, λ₂`: for `0 < ħ` and
`|c|, |d| < ħ`, we always have `λ₂ ≤ 0` and `1 ≤ λ₁`, and whenever `c ≠ 0 ∨ d ≠ 0`
(in particular when `c ≠ 0 ∧ d ≠ 0`), strict inequalities `λ₂ < 0` and `1 < λ₁` hold. -/
theorem reducedEigenval_bounds {ħ c d : ℝ} (hħ : 0 < ħ) (hc : |c| < ħ) (hd : |d| < ħ) :
    reducedEigenval2 ħ c d ≤ 0 ∧ 1 ≤ reducedEigenval1 ħ c d ∧
      ((c ≠ 0 ∨ d ≠ 0) → reducedEigenval2 ħ c d < 0 ∧ 1 < reducedEigenval1 ħ c d) := by
  have hge := chiral_ratio_ge_half hħ hc hd
  refine ⟨?_, ?_, fun hne ↦ ?_⟩
  · unfold reducedEigenval2; linarith
  · unfold reducedEigenval1; linarith
  · have hgt := chiral_ratio_gt_half hħ hc hd hne
    exact ⟨by unfold reducedEigenval2; linarith, by unfold reducedEigenval1; linarith⟩

/-- Operator entanglement entropy `S(W) = -(|p₁| log |p₁| + |p₂| log |p₂|)` defined using the
absolute values of the quasi-probability eigenvalues `p₁, p₂`. -/
noncomputable def absVonNeumannEntropy2 (p₁ p₂ : ℝ) : ℝ :=
  -(|p₁| * Real.log |p₁| + |p₂| * Real.log |p₂|)

/-- Definitional unfolding of `absVonNeumannEntropy2`. -/
theorem absVonNeumannEntropy2_def (p₁ p₂ : ℝ) :
    absVonNeumannEntropy2 p₁ p₂ = -(|p₁| * Real.log |p₁| + |p₂| * Real.log |p₂|) := rfl

/-- Simplified form of `absVonNeumannEntropy2 p₁ p₂` when `1 ≤ p₁` and `p₂ ≤ 0`. -/
theorem absVonNeumannEntropy2_of_one_le_of_nonpos {p₁ p₂ : ℝ} (hp₁ : 1 ≤ p₁) (hp₂ : p₂ ≤ 0) :
    absVonNeumannEntropy2 p₁ p₂ = -(p₁ * Real.log p₁ + (-p₂) * Real.log (-p₂)) := by
  rw [absVonNeumannEntropy2_def, abs_of_nonneg (by linarith), abs_of_nonpos hp₂]

/-- Simplified operator entanglement entropy of the reduced fermionic oscillator state
`Ŵ_{++}^{(1)}` for `0 < ħ` and `|c|, |d| < ħ`. -/
theorem absVonNeumannEntropy2_reducedEigenvals {ħ c d : ℝ}
    (hħ : 0 < ħ) (hc : |c| < ħ) (hd : |d| < ħ) :
    absVonNeumannEntropy2 (reducedEigenval1 ħ c d) (reducedEigenval2 ħ c d) =
      -(reducedEigenval1 ħ c d * Real.log (reducedEigenval1 ħ c d) +
        (-reducedEigenval2 ħ c d) * Real.log (-reducedEigenval2 ħ c d)) := by
  obtain ⟨h2, h1, _⟩ := reducedEigenval_bounds hħ hc hd
  exact absVonNeumannEntropy2_of_one_le_of_nonpos h1 h2

/-- In the undeformed commutative limit `c = d = 0` with `0 < ħ`, the reduced oscillator state is
unentangled (`S(Ŵ_{++}^{(1)}) = 0`). -/
theorem absVonNeumannEntropy2_reducedEigenvals_zero {ħ : ℝ} (hħ : 0 < ħ) :
    absVonNeumannEntropy2 (reducedEigenval1 ħ 0 0) (reducedEigenval2 ħ 0 0) = 0 := by
  have hp : chiralScalePlus ħ 0 0 = ħ := by
    dsimp only [chiralScalePlus]
    rw [add_zero, ← sq, Real.sqrt_sq hħ.le]
  have hm : chiralScaleMinus ħ 0 0 = ħ := by
    dsimp only [chiralScaleMinus]
    rw [sub_zero, ← sq, Real.sqrt_sq hħ.le]
  have h1 : reducedEigenval1 ħ 0 0 = 1 := by
    unfold reducedEigenval1
    rw [hp, hm]
    field_simp [hħ.ne']
    ring
  have h2 : reducedEigenval2 ħ 0 0 = 0 := by
    unfold reducedEigenval2
    rw [hp, hm]
    field_simp [hħ.ne']
    ring
  rw [absVonNeumannEntropy2_def, h1, h2]
  simp

end ReducedOscillatorDensity

end Papers.arxiv_2603_23411
