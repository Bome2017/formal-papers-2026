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

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2603_23411.DiracAndMoyal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Second-Class Constraints, NAC Dirac Bracket, and Deformed Star Product

This module formalizes Section 3.1–3.2 (`\label{sec3}`, Eqs. (18)–(30)) of Bing-Sheng Lin and
Tai-Hua Heng, *Deformation quantization for systems with second-class constraints in deformed
fermionic phase space* (`arXiv:2603.23411`), under standard Lean axioms:

1. **Constrained 8-generator phase space and Dirac bracket (Eqs. (18)–(25))**:
   - In the 8-generator Grassmann phase space `ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)` with canonical
     coordinates `θ_α` and momenta `π_α` (`α ∈ Fin 4`), the second-class constraints
     `χ_α = π_α + (i/2) θ_α` have non-degenerate NAC Poisson bracket matrix `C_{αβ} = {χ_α, χ_β}`
     for `C^2 ≠ 16`.
   - We invert `C_{αβ}` explicitly (`nacConstraintMatrixInv`), prove that the resulting Dirac
     bracket `nacDiracBracket C` is a `ZMod 2`-graded super-Poisson bracket annihilating all
     constraints `χ_α`, and compute the exact coordinate Dirac brackets `{θ_α, θ_β}_D`. We also
     record a compiling counterexample showing that Eq. (25) of the paper carries an extraneous
     factor of `-4` relative to the general Dirac bracket formula Eq. (9).
2. **Deformed Moyal star product on the 4-Grassmann NAC space (Eqs. (26)–(30))**:
   - On `ExteriorAlgebra ℂ (Fin 4 → ℂ)` with generators `θ₁, θ₂, θ₃, θ₄`, `nacStar ħ c d`
     realizes the Clifford anticommutators `{θ_i, θ_i}_* = ħ`, `{θ_1, θ_2}_* = c`, and
     `{θ_3, θ_4}_* = d`, together with explicit left star multiplication formulas.

## Main declarations

- `Papers.arxiv_2603_23411.nacConstraint`, `Papers.arxiv_2603_23411.nacPoissonMatrix`,
  `Papers.arxiv_2603_23411.nacPoissonBracket`, `Papers.arxiv_2603_23411.nacConstraintMatrix`,
  `Papers.arxiv_2603_23411.nacConstraintMatrixInv`, `Papers.arxiv_2603_23411.nacDiracBracket`,
  `Papers.arxiv_2603_23411.nacDiracBracket_theta_theta`,
  `Papers.arxiv_2603_23411.paper_eq25_diracBracket_counterexample`: constrained NAC phase space,
  Dirac bracket, and counterexample to Eq. (25).
- `Papers.arxiv_2603_23411.theta1`, `Papers.arxiv_2603_23411.theta2`,
  `Papers.arxiv_2603_23411.theta3`, `Papers.arxiv_2603_23411.theta4`,
  `Papers.arxiv_2603_23411.nacStarMatrix`, `Papers.arxiv_2603_23411.nacStar`,
  `Papers.arxiv_2603_23411.nacStar_anticomm_diag`,
  `Papers.arxiv_2603_23411.nacStar_anticomm_theta1_theta2`,
  `Papers.arxiv_2603_23411.nacStar_anticomm_theta3_theta4`: 4-Grassmann NAC generators and
  deformed Moyal star product.

## Source correspondence

- `DeformNAC.tex`, Section 3:
  - Lagrangian, second-class constraints, NAC Poisson bracket, constraint matrix `C_{αβ}`, and
    inverse `C^{-1}_{αβ}`: Eqs. (18)–(24), lines 290–350.
  - Dirac bracket and Eq. (25) discrepancy: lines 351–371.
  - Deformed star product and Clifford anticommutators: Eqs. (26)–(30),
    lines 377–437.

## Formalization Notes

- In Section 3, Eq. (25) (lines 352–371) states the Dirac bracket `{F, G}_D` with overall
  coefficients `4 i / (1 - C^2 / 16)` and `i C / (1 - C^2 / 16)`. Evaluating Eq. (9) with
  `C^{-1}_{αβ}` from Eq. (24) yields `{θ_1, θ_1}_D = i / (1 - C^2 / 16)`
  and `{θ_1, θ_2}_D = (i C / 4) / (1 - C^2 / 16)` (an operator coefficient `-i / (1 - C^2 / 16)`
  and `-(i C / 4) / (1 - C^2 / 16)` under `θ_α ←∂_{θ_α} = -1`). At `C = 0`,
  `nacDiracBracket_theta_theta` gives `{θ_1, θ_1}_D = i`, contradicting Eq. (25)
  (`paper_eq25_diracBracket_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2603_23411

open PaperLib

/-! ### 1. Constrained 8-generator NAC phase space and Dirac bracket (Eqs. (18)–(25)) -/

section ConstrainedNACPhaseSpace

/-- Second-class fermionic constraints `χ_α = π_α + (i / 2) θ_α` (`α ∈ Fin 4`) in the 8-generator
phase space `ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)` (Eq. (19)). -/
noncomputable def nacConstraint (α : Fin 4) : ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ) :=
  oddPhasePi ℂ α + (Complex.I / 2) • oddPhaseTheta ℂ α

/-- Definitional unfolding of `nacConstraint α`. -/
theorem nacConstraint_def (α : Fin 4) :
    nacConstraint α = oddPhasePi ℂ α + (Complex.I / 2) • oddPhaseTheta ℂ α := rfl

/-- Each second-class constraint `χ_α` is homogeneous of odd parity `1`. -/
theorem nacConstraint_mem_odd (α : Fin 4) :
    nacConstraint α ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin (4 + 4) → ℂ)) 1 :=
  add_mem (grassmannGen_mem_evenOdd_one (finSumFinEquiv (Sum.inr α)))
    (Submodule.smul_mem _ _ (grassmannGen_mem_evenOdd_one (finSumFinEquiv (Sum.inl α))))

/-- Off-diagonal NAC deformation block on `(θ_1, θ_2)` and `(θ_3, θ_4)`. -/
def nacDeformationMatrix (C : ℂ) : Matrix (Fin (4 + 4)) (Fin (4 + 4)) ℂ :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl α, Sum.inl β =>
      if (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0) ∨ (α = 2 ∧ β = 3) ∨ (α = 3 ∧ β = 2)
      then C else 0
    | _, _ => 0

/-- Symmetry of `nacDeformationMatrix C`. -/
theorem nacDeformationMatrix_isSymm (C : ℂ) : (nacDeformationMatrix C).IsSymm := by
  ext i j
  simp only [nacDeformationMatrix, Matrix.transpose_apply, Matrix.of_apply]
  cases finSumFinEquiv.symm i with
  | inl α =>
    cases finSumFinEquiv.symm j with
    | inl β => fin_cases α <;> fin_cases β <;> rfl
    | inr β => rfl
  | inr α =>
    cases finSumFinEquiv.symm j <;> rfl

/-- The symmetric `8 × 8` NAC Poisson structure matrix combining the canonical odd symplectic
form with the non-anticommutative deformation `i C` on `(θ_1, θ_2)` and `(θ_3, θ_4)` (Eq. (21)). -/
def nacPoissonMatrix (C : ℂ) : Matrix (Fin (4 + 4)) (Fin (4 + 4)) ℂ :=
  canonicalOddPoissonMatrix ℂ 4 + Complex.I • nacDeformationMatrix C

/-- Symmetry of `nacPoissonMatrix C`. -/
theorem nacPoissonMatrix_isSymm (C : ℂ) : (nacPoissonMatrix C).IsSymm := by
  ext i j
  simp only [nacPoissonMatrix, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [(canonicalOddPoissonMatrix_isSymm ℂ 4).apply i j, (nacDeformationMatrix_isSymm C).apply i j]

/-- The NAC odd Poisson bracket `{F, G}_{nac}` on `ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)`
(Eq. (21)). -/
noncomputable def nacPoissonBracket (C : ℂ) :
    ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ) →ₗ[ℂ]
      ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ) →ₗ[ℂ]
      ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ) :=
  symmetricOddBracket (nacPoissonMatrix C)

/-- `nacPoissonBracket C` is a `ZMod 2`-graded super-Poisson bracket for every `C : ℂ`. -/
theorem isSuperPoissonBracket_nacPoissonBracket (C : ℂ) :
    Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin (4 + 4) → ℂ)))
      (nacPoissonBracket C) :=
  isSuperPoissonBracket_symmetricOddBracket (nacPoissonMatrix_isSymm C)

private lemma nacPoissonBracket_theta_theta (C : ℂ) (α β : Fin 4) :
    nacPoissonBracket C (oddPhaseTheta ℂ α) (oddPhaseTheta ℂ β) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ))
        (Complex.I *
          (if (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0) ∨ (α = 2 ∧ β = 3) ∨ (α = 3 ∧ β = 2)
           then C else 0)) := by
  rw [nacPoissonBracket, oddPhaseTheta_def, oddPhaseTheta_def, symmetricOddBracket_gen]
  simp only [nacPoissonMatrix, canonicalOddPoissonMatrix_def, nacDeformationMatrix,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    smul_eq_mul, zero_add]

private lemma nacPoissonBracket_theta_pi (C : ℂ) (α β : Fin 4) :
    nacPoissonBracket C (oddPhaseTheta ℂ α) (oddPhasePi ℂ β) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)) (if α = β then 1 else 0) := by
  rw [nacPoissonBracket, oddPhaseTheta_def, oddPhasePi_def, symmetricOddBracket_gen]
  simp only [nacPoissonMatrix, canonicalOddPoissonMatrix_def, nacDeformationMatrix,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    smul_eq_mul, mul_zero, add_zero]

private lemma nacPoissonBracket_pi_theta (C : ℂ) (α β : Fin 4) :
    nacPoissonBracket C (oddPhasePi ℂ α) (oddPhaseTheta ℂ β) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)) (if α = β then 1 else 0) := by
  rw [nacPoissonBracket, oddPhasePi_def, oddPhaseTheta_def, symmetricOddBracket_gen]
  simp only [nacPoissonMatrix, canonicalOddPoissonMatrix_def, nacDeformationMatrix,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    smul_eq_mul, mul_zero, add_zero]

private lemma nacPoissonBracket_pi_pi (C : ℂ) (α β : Fin 4) :
    nacPoissonBracket C (oddPhasePi ℂ α) (oddPhasePi ℂ β) = 0 := by
  rw [nacPoissonBracket, oddPhasePi_def, oddPhasePi_def, symmetricOddBracket_gen]
  simp only [nacPoissonMatrix, canonicalOddPoissonMatrix_def, nacDeformationMatrix,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    smul_eq_mul, mul_zero, add_zero, map_zero]

/-- The `4 × 4` constraint Poisson-bracket matrix `C_{αβ} = {χ_α, χ_β}_{nac}` (Eqs. (22)–(23)). -/
noncomputable def nacConstraintMatrix (C : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β ↦
    if α = β then Complex.I
    else if (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0) ∨ (α = 2 ∧ β = 3) ∨ (α = 3 ∧ β = 2)
      then -(Complex.I * C / 4)
    else 0

/-- Evaluation of `{χ_α, χ_β}_{nac} = C_{αβ}` (Eqs. (22)–(23)). -/
theorem nacPoissonBracket_constraint (C : ℂ) (α β : Fin 4) :
    nacPoissonBracket C (nacConstraint α) (nacConstraint β) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)) (nacConstraintMatrix C α β) := by
  unfold nacConstraint
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    nacPoissonBracket_pi_pi, nacPoissonBracket_pi_theta, nacPoissonBracket_theta_pi,
    nacPoissonBracket_theta_theta, nacConstraintMatrix, Matrix.of_apply,
    Algebra.algebraMap_eq_smul_one, smul_smul, zero_add, ← add_smul]
  fin_cases α <;> fin_cases β <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, and_false,
      or_self, or_false, or_true, ↓reduceIte] <;>
    congr 1 <;>
    ring_nf <;>
    simp <;>
    ring

/-- The inverse constraint matrix `C^{-1}_{αβ}` for `C^2 ≠ 16` (Eq. (24)). -/
noncomputable def nacConstraintMatrixInv (C : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-Complex.I / (1 - C ^ 2 / 16)) •
    Matrix.of fun α β : Fin 4 ↦
      if α = β then (1 : ℂ)
      else if (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0) ∨ (α = 2 ∧ β = 3) ∨ (α = 3 ∧ β = 2)
        then C / 4
      else 0

/-- Symmetry of `nacConstraintMatrixInv C`. -/
theorem nacConstraintMatrixInv_isSymm (C : ℂ) : (nacConstraintMatrixInv C).IsSymm := by
  ext α β
  simp only [nacConstraintMatrixInv, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  fin_cases α <;> fin_cases β <;> rfl

/-- Left inverse property `C^{-1} * C = 1` when `C^2 ≠ 16`. -/
theorem nacConstraintMatrixInv_mul {C : ℂ} (hC : C ^ 2 ≠ 16) :
    nacConstraintMatrixInv C * nacConstraintMatrix C = 1 := by
  have hden : 1 - C ^ 2 / 16 ≠ 0 := by
    intro h0
    apply hC
    linear_combination -16 * h0
  ext α β
  simp only [Matrix.mul_apply, nacConstraintMatrixInv, nacConstraintMatrix, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases α <;> fin_cases β <;>
    simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      and_self, and_false, or_self, or_false, or_true, ↓reduceIte] <;>
    field_simp [hden] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Right inverse property `C * C^{-1} = 1` when `C^2 ≠ 16`. -/
theorem mul_nacConstraintMatrixInv {C : ℂ} (hC : C ^ 2 ≠ 16) :
    nacConstraintMatrix C * nacConstraintMatrixInv C = 1 := by
  have hden : 1 - C ^ 2 / 16 ≠ 0 := by
    intro h0
    apply hC
    linear_combination -16 * h0
  ext α β
  simp only [Matrix.mul_apply, nacConstraintMatrixInv, nacConstraintMatrix, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases α <;> fin_cases β <;>
    simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      and_self, and_false, or_self, or_false, or_true, ↓reduceIte] <;>
    field_simp [hden] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- The NAC Dirac bracket `{F, G}_D` on `ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)` implementing
the second-class constraints `χ_α` strongly (Eq. (9) applied to Eqs. (19)–(24)). -/
noncomputable def nacDiracBracket (C : ℂ) :
    ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ) →ₗ[ℂ]
      ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ) →ₗ[ℂ]
      ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ) :=
  diracBracket (nacPoissonBracket C) nacConstraint (nacConstraintMatrixInv C)

/-- `nacDiracBracket C` is a `ZMod 2`-graded super-Poisson bracket. -/
theorem isSuperPoissonBracket_nacDiracBracket (C : ℂ) :
    Superalgebra.IsSuperPoissonBracket
      (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin (4 + 4) → ℂ)))
      (nacDiracBracket C) :=
  isSuperPoissonBracket_diracBracket (isSuperPoissonBracket_nacPoissonBracket C)
    nacConstraint_mem_odd (nacPoissonBracket_constraint C) (nacConstraintMatrixInv_isSymm C)

/-- Strong right constraint annihilation `{F, χ_γ}_D = 0` for `C^2 ≠ 16`. -/
theorem nacDiracBracket_constraint_right {C : ℂ} (hC : C ^ 2 ≠ 16)
    (F : ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)) (γ : Fin 4) :
    nacDiracBracket C F (nacConstraint γ) = 0 :=
  diracBracket_constraint_right (nacPoissonBracket_constraint C)
    (nacConstraintMatrixInv_mul hC) F γ

/-- Strong left constraint annihilation `{χ_γ, G}_D = 0` for `C^2 ≠ 16`. -/
theorem nacDiracBracket_constraint_left {C : ℂ} (hC : C ^ 2 ≠ 16)
    (γ : Fin 4) (G : ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)) :
    nacDiracBracket C (nacConstraint γ) G = 0 :=
  diracBracket_constraint_left (nacPoissonBracket_constraint C)
    (mul_nacConstraintMatrixInv hC) γ G

/-- Exact Dirac bracket `{θ_α, θ_β}_D` of the Grassmann coordinates derived from Eq. (9):
`{θ_α, θ_β}_D = (i / (1 - C^2 / 16)) *`
`(δ_{αβ} + (C / 4)(δ_{α1}δ_{β2} + δ_{α2}δ_{β1} + δ_{α3}δ_{β4} + δ_{α4}δ_{β3}))`. -/
theorem nacDiracBracket_theta_theta {C : ℂ} (hC : C ^ 2 ≠ 16) (α β : Fin 4) :
    nacDiracBracket C (oddPhaseTheta ℂ α) (oddPhaseTheta ℂ β) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ))
        ((Complex.I / (1 - C ^ 2 / 16)) *
          (if α = β then 1
           else if (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0) ∨ (α = 2 ∧ β = 3) ∨ (α = 3 ∧ β = 2)
             then C / 4
           else 0)) := by
  have hden : 1 - C ^ 2 / 16 ≠ 0 := by
    intro h0
    apply hC
    linear_combination -16 * h0
  have hden16 : 16 - C ^ 2 ≠ 0 := by
    intro h0
    apply hC
    linear_combination -h0
  unfold nacDiracBracket nacConstraint nacConstraintMatrixInv
  simp only [diracBracket_def, LinearMap.mk₂_apply, Fin.sum_univ_four, map_add,
    LinearMap.add_apply, map_smul, LinearMap.smul_apply, nacPoissonBracket_theta_theta,
    nacPoissonBracket_theta_pi, nacPoissonBracket_pi_theta, Matrix.smul_apply, Matrix.of_apply]
  simp only [Algebra.smul_def, ← map_mul, ← map_add, ← map_sub]
  fin_cases α <;> fin_cases β <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, and_false,
      or_self, or_false, or_true, ↓reduceIte] <;>
    congr 1 <;>
    field_simp [hden, hden16] <;>
    ring_nf <;>
    simp <;>
    field_simp [hden16] <;>
    ring

/-- Compiling counterexample to Eq. (25) of `arXiv:2603.23411`: at `C = 0`, Eq. (9) yields
`{θ_1, θ_1}_D = i`, whereas Eq. (25) asserts `{θ_1, θ_1}_D = 4 i (θ_1 ←∂_{θ_1})(→∂_{θ_1} θ_1)`
(`= -4 i` under Eq. (6), or `+4 i` without the right-derivative sign). -/
theorem paper_eq25_diracBracket_counterexample :
    (0 : ℂ) ^ 2 ≠ 16 ∧
    nacDiracBracket 0 (oddPhaseTheta ℂ 0) (oddPhaseTheta ℂ 0) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)) Complex.I ∧
    nacDiracBracket 0 (oddPhaseTheta ℂ 0) (oddPhaseTheta ℂ 0) ≠
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)) (4 * Complex.I) ∧
    nacDiracBracket 0 (oddPhaseTheta ℂ 0) (oddPhaseTheta ℂ 0) ≠
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)) (-4 * Complex.I) := by
  have hC : (0 : ℂ) ^ 2 ≠ 16 := by norm_num
  have hval : nacDiracBracket 0 (oddPhaseTheta ℂ 0) (oddPhaseTheta ℂ 0) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ)) Complex.I := by
    rw [nacDiracBracket_theta_theta hC 0 0]
    simp
  have hinj : Function.Injective
      (algebraMap ℂ (ExteriorAlgebra ℂ (Fin (4 + 4) → ℂ))) := by
    intro r₁ r₂ h
    have := congrArg (Superalgebra.exteriorAugmentation ℂ (Fin (4 + 4) → ℂ)) h
    simpa using this
  refine ⟨hC, hval, ?_, ?_⟩
  · intro heq
    have h1 := hinj (hval.symm.trans heq)
    have h2 := congrArg Complex.im h1
    norm_num at h2
  · intro heq
    have h1 := hinj (hval.symm.trans heq)
    have h2 := congrArg Complex.im h1
    norm_num at h2

end ConstrainedNACPhaseSpace

/-! ### 2. Four-generator NAC Grassmann algebra and deformed star product (Eqs. (26)–(30)) -/

section NACStarAlgebra

/-- First Grassmann coordinate `θ₁` in `ExteriorAlgebra ℂ (Fin 4 → ℂ)`. -/
noncomputable def theta1 : ExteriorAlgebra ℂ (Fin 4 → ℂ) := grassmannGen ℂ (0 : Fin 4)

/-- Definitional unfolding of `theta1`. -/
theorem theta1_def : theta1 = grassmannGen ℂ (0 : Fin 4) := rfl

/-- Second Grassmann coordinate `θ₂` in `ExteriorAlgebra ℂ (Fin 4 → ℂ)`. -/
noncomputable def theta2 : ExteriorAlgebra ℂ (Fin 4 → ℂ) := grassmannGen ℂ (1 : Fin 4)

/-- Definitional unfolding of `theta2`. -/
theorem theta2_def : theta2 = grassmannGen ℂ (1 : Fin 4) := rfl

/-- Third Grassmann coordinate `θ₃` in `ExteriorAlgebra ℂ (Fin 4 → ℂ)`. -/
noncomputable def theta3 : ExteriorAlgebra ℂ (Fin 4 → ℂ) := grassmannGen ℂ (2 : Fin 4)

/-- Definitional unfolding of `theta3`. -/
theorem theta3_def : theta3 = grassmannGen ℂ (2 : Fin 4) := rfl

/-- Fourth Grassmann coordinate `θ₄` in `ExteriorAlgebra ℂ (Fin 4 → ℂ)`. -/
noncomputable def theta4 : ExteriorAlgebra ℂ (Fin 4 → ℂ) := grassmannGen ℂ (3 : Fin 4)

/-- Definitional unfolding of `theta4`. -/
theorem theta4_def : theta4 = grassmannGen ℂ (3 : Fin 4) := rfl

@[simp] lemma theta1_mul_theta1 : theta1 * theta1 = 0 := grassmannGen_mul_self 0
@[simp] lemma theta2_mul_theta2 : theta2 * theta2 = 0 := grassmannGen_mul_self 1
@[simp] lemma theta3_mul_theta3 : theta3 * theta3 = 0 := grassmannGen_mul_self 2
@[simp] lemma theta4_mul_theta4 : theta4 * theta4 = 0 := grassmannGen_mul_self 3

lemma theta2_mul_theta1 : theta2 * theta1 = -(theta1 * theta2) := grassmannGen_mul_comm 1 0
lemma theta3_mul_theta1 : theta3 * theta1 = -(theta1 * theta3) := grassmannGen_mul_comm 2 0
lemma theta4_mul_theta1 : theta4 * theta1 = -(theta1 * theta4) := grassmannGen_mul_comm 3 0
lemma theta3_mul_theta2 : theta3 * theta2 = -(theta2 * theta3) := grassmannGen_mul_comm 2 1
lemma theta4_mul_theta2 : theta4 * theta2 = -(theta2 * theta4) := grassmannGen_mul_comm 3 1
lemma theta4_mul_theta3 : theta4 * theta3 = -(theta3 * theta4) := grassmannGen_mul_comm 3 2

/-- The symmetric `4 × 4` deformation matrix `A` with diagonal `ħ`, `(1,2)`-entry `c`, and
`(3,4)`-entry `d` (Eqs. (27)–(30)). -/
def nacStarMatrix (ħ c d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = j then ħ
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then c
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then d
    else 0

/-- Symmetry of `nacStarMatrix ħ c d`. -/
theorem nacStarMatrix_isSymm (ħ c d : ℂ) : (nacStarMatrix ħ c d).IsSymm := by
  ext i j
  simp only [nacStarMatrix, Matrix.transpose_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- The deformed Moyal star product `F * G` on `ExteriorAlgebra ℂ (Fin 4 → ℂ)` for parameters
`(ħ, c, d)` (Eqs. (26)–(30)). -/
noncomputable def nacStar (ħ c d : ℂ) :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ]
      ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ]
      ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  moyalStar (nacStarMatrix ħ c d)

/-- Associativity of `nacStar ħ c d`. -/
theorem nacStar_assoc (ħ c d : ℂ) (F G H : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    nacStar ħ c d (nacStar ħ c d F G) H = nacStar ħ c d F (nacStar ħ c d G H) :=
  moyalStar_assoc (nacStarMatrix ħ c d) F G H

/-- Right unit law `F * 1 = F` for `nacStar`. -/
@[simp]
theorem nacStar_one (ħ c d : ℂ) (F : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    nacStar ħ c d F 1 = F :=
  moyalStar_one (nacStarMatrix ħ c d) F

/-- Left unit law `1 * G = G` for `nacStar`. -/
@[simp]
theorem one_nacStar (ħ c d : ℂ) (G : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    nacStar ħ c d 1 G = G :=
  one_moyalStar (nacStarMatrix ħ c d) G

/-- Clifford anticommutation relations `{θ_i, θ_i}_* = ħ`, `{θ_1, θ_2}_* = c`,
`{θ_3, θ_4}_* = d` (Eq. (29)). -/
theorem nacStar_anticomm_diag (ħ c d : ℂ) (i : Fin 4) :
    nacStar ħ c d (grassmannGen ℂ i) (grassmannGen ℂ i) +
      nacStar ħ c d (grassmannGen ℂ i) (grassmannGen ℂ i) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin 4 → ℂ)) ħ := by
  rw [nacStar, moyalStar_anticomm_gen (nacStarMatrix_isSymm ħ c d)]
  simp [nacStarMatrix]

theorem nacStar_anticomm_theta1_theta2 (ħ c d : ℂ) :
    nacStar ħ c d theta1 theta2 + nacStar ħ c d theta2 theta1 =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin 4 → ℂ)) c := by
  rw [nacStar, theta1, theta2, moyalStar_anticomm_gen (nacStarMatrix_isSymm ħ c d)]
  simp [nacStarMatrix]

theorem nacStar_anticomm_theta3_theta4 (ħ c d : ℂ) :
    nacStar ħ c d theta3 theta4 + nacStar ħ c d theta4 theta3 =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin 4 → ℂ)) d := by
  rw [nacStar, theta3, theta4, moyalStar_anticomm_gen (nacStarMatrix_isSymm ħ c d)]
  simp [nacStarMatrix]

/-- Explicit left star multiplication by `θ₁`, `θ₂`, `θ₃`, `θ₄`. -/
lemma nacStar_theta1_mul (ħ c d : ℂ) (G : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    nacStar ħ c d theta1 G =
      theta1 * G + (1 / 2 : ℂ) •
        (ħ • grassmannLeftDeriv ℂ 0 G + c • grassmannLeftDeriv ℂ 1 G) := by
  rw [nacStar, theta1, moyalStar_grassmannGen_mul (nacStarMatrix_isSymm ħ c d)]
  simp [Fin.sum_univ_four, nacStarMatrix, invOf_eq_inv]

lemma nacStar_theta2_mul (ħ c d : ℂ) (G : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    nacStar ħ c d theta2 G =
      theta2 * G + (1 / 2 : ℂ) •
        (c • grassmannLeftDeriv ℂ 0 G + ħ • grassmannLeftDeriv ℂ 1 G) := by
  rw [nacStar, theta2, moyalStar_grassmannGen_mul (nacStarMatrix_isSymm ħ c d)]
  simp [Fin.sum_univ_four, nacStarMatrix, invOf_eq_inv]

lemma nacStar_theta3_mul (ħ c d : ℂ) (G : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    nacStar ħ c d theta3 G =
      theta3 * G + (1 / 2 : ℂ) •
        (ħ • grassmannLeftDeriv ℂ 2 G + d • grassmannLeftDeriv ℂ 3 G) := by
  rw [nacStar, theta3, moyalStar_grassmannGen_mul (nacStarMatrix_isSymm ħ c d)]
  simp [Fin.sum_univ_four, nacStarMatrix, invOf_eq_inv]

lemma nacStar_theta4_mul (ħ c d : ℂ) (G : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    nacStar ħ c d theta4 G =
      theta4 * G + (1 / 2 : ℂ) •
        (d • grassmannLeftDeriv ℂ 2 G + ħ • grassmannLeftDeriv ℂ 3 G) := by
  rw [nacStar, theta4, moyalStar_grassmannGen_mul (nacStarMatrix_isSymm ħ c d)]
  simp [Fin.sum_univ_four, nacStarMatrix, invOf_eq_inv]

lemma grassmannLeftDeriv_fin4_gen (i j : Fin 4) :
    grassmannLeftDeriv ℂ i (grassmannGen ℂ j) =
      (if i = j then (1 : ℂ) else 0) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) := by
  rw [grassmannLeftDeriv_grassmannGen, Algebra.algebraMap_eq_smul_one]

lemma grassmannLeftDeriv_fin4_one (i : Fin 4) :
    grassmannLeftDeriv ℂ i (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) = 0 := by
  rw [grassmannLeftDeriv_apply]
  simp

lemma grassmannLeftDeriv_fin4_mul_gen (i j : Fin 4)
    (b : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    grassmannLeftDeriv ℂ i (grassmannGen ℂ j * b) =
      (if i = j then (1 : ℂ) else 0) • b - grassmannGen ℂ j * grassmannLeftDeriv ℂ i b := by
  rw [grassmannLeftDeriv_mul i (grassmannGen_mem_evenOdd_one j) b,
    grassmannLeftDeriv_grassmannGen, Superalgebra.koszulSign_one_one, Units.neg_smul,
    one_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← sub_eq_add_neg]

end NACStarAlgebra

end Papers.arxiv_2603_23411
