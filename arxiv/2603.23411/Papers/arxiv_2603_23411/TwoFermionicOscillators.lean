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

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Papers.arxiv_2603_23411.NACDiracQuantization
public import Papers.arxiv_2603_23411.OperatorFormalism

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two Fermionic Oscillators in Deformed Non-Anticommutative (NAC) Phase Space

This module formalizes Section 3.3–3.4 (`\label{sec3}`, Eqs. (20), (31)–(40)) of Bing-Sheng Lin
and Tai-Hua Heng, *Deformation quantization for systems with second-class constraints in deformed
fermionic phase space* (`arXiv:2603.23411`), under standard Lean axioms:

1. **Hamiltonian chiral splitting and star algebra (Eqs. (20), (31)–(34))**:
   - Splitting `H = -i ω (θ₁ θ₃ + θ₂ θ₄) = H_+ + H_-`, we prove `[H_+, H_-]_* = 0` and
     `H_± * H_± = h_±^2 ω^2 / 4` where `h_± = √((ħ ± c)(ħ ± d))`.
2. **Chiral and total Wigner functions and time evolution (Eqs. (35)–(39))**:
   - We construct the four chiral Wigner idempotents `W_±^±`, verify the `*`-eigenvalue equations
     `H_± * W_±^i = E_±^i W_±^i`, spectral decompositions, time-evolution exponentials
     `Exp(-i H_± t / h_±)` solving `i h_± d/dt Exp = H_± * Exp`, the four orthogonal total Wigner
     functions `W_{ij} = W_+^i * W_-^j`, and their Grassmann monomial expansions (Eq. (39)).
3. **4D Hodge dual and full Berezin trace (Eq. (40))**:
   - Defining `hodgeStar4`, `berezinInt1`, and `nacTrace4`, we prove `Tr(W_{ij}) = 1` for all four
     energy eigenstates `W_{++}, W_{+-}, W_{-+}, W_{--}` (Eq. (40)).

## Main declarations

- `Papers.arxiv_2603_23411.nacHamiltonian`, `Papers.arxiv_2603_23411.nacHamiltonianPlus`,
  `Papers.arxiv_2603_23411.nacHamiltonianMinus`, `Papers.arxiv_2603_23411.chiralEnergy`,
  `Papers.arxiv_2603_23411.chiralWigner`, `Papers.arxiv_2603_23411.chiralStarExp`,
  `Papers.arxiv_2603_23411.totalWigner`: two-oscillator Hamiltonian, chiral and total Wigner
  functions, and chiral star-exponential time evolution.
- `Papers.arxiv_2603_23411.coeff0`, `Papers.arxiv_2603_23411.coeff1`,
  `Papers.arxiv_2603_23411.coeff2`, `Papers.arxiv_2603_23411.coeff3`,
  `Papers.arxiv_2603_23411.coeff4`, `Papers.arxiv_2603_23411.hodgeStar4`,
  `Papers.arxiv_2603_23411.berezinInt1`, `Papers.arxiv_2603_23411.nacTrace4`,
  `Papers.arxiv_2603_23411.nacTrace4_totalWigner`: 4D Hodge dual, Berezin integration, and unit
  trace of total Wigner states.

## Source correspondence

- `DeformNAC.tex`, Section 3:
  - Two-oscillator Hamiltonian and chiral decomposition: Eqs. (20), (31)–(34),
    lines 310–316 and 441–460.
  - Chiral Wigner idempotents, spectral decomposition, and star-exponential evolution: Eqs.
    (35)–(36), lines 461–496.
  - Total Wigner states and Grassmann monomial expansions: Eqs. (37)–(39), lines 498–524.
  - 4D Hodge dual and Berezin trace: Eq. (40), lines 526–536.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23411

/-! ### 1. Two-oscillator Hamiltonian, chiral splitting, Wigner states, and time evolution -/

section TwoOscillatorWignerStates

/-- Total Hamiltonian `H = -i ω (θ₁ θ₃ + θ₂ θ₄)` of two fermionic oscillators in NAC space
(Eq. (20)). -/
noncomputable def nacHamiltonian (ω : ℂ) : ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  (-Complex.I * ω) • (theta1 * theta3 + theta2 * theta4)

/-- Positive-chirality Hamiltonian component
`H_+ = -(i ω / 2) (θ₁ θ₃ + θ₂ θ₄ + θ₁ θ₄ + θ₂ θ₃)` (Eq. (32)). -/
noncomputable def nacHamiltonianPlus (ω : ℂ) : ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  (-(Complex.I * ω / 2)) • (theta1 * theta3 + theta2 * theta4 + theta1 * theta4 + theta2 * theta3)

/-- Negative-chirality Hamiltonian component
`H_- = -(i ω / 2) (θ₁ θ₃ + θ₂ θ₄ - θ₁ θ₄ - θ₂ θ₃)` (Eq. (32)). -/
noncomputable def nacHamiltonianMinus (ω : ℂ) : ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  (-(Complex.I * ω / 2)) • (theta1 * theta3 + theta2 * theta4 - theta1 * theta4 - theta2 * theta3)

/-- Additive chiral decomposition `H = H_+ + H_-` (Eq. (31)). -/
theorem nacHamiltonian_eq_add (ω : ℂ) :
    nacHamiltonian ω = nacHamiltonianPlus ω + nacHamiltonianMinus ω := by
  unfold nacHamiltonian nacHamiltonianPlus nacHamiltonianMinus
  have h1 : (-Complex.I * ω) • (theta1 * theta3 + theta2 * theta4) =
      (-(Complex.I * ω / 2) + -(Complex.I * ω / 2)) • (theta1 * theta3 + theta2 * theta4) := by
    congr 1
    ring
  rw [h1, add_smul]
  module

private lemma nacStar_theta13_mul (ħ c d : ℂ) (G : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    nacStar ħ c d (theta1 * theta3) G =
      nacStar ħ c d theta1 (nacStar ħ c d theta3 G) := by
  have h13 : theta1 * theta3 = nacStar ħ c d theta1 theta3 := by
    rw [nacStar_theta1_mul]
    simp only [theta3_def, grassmannLeftDeriv_fin4_gen, Fin.reduceEq, ↓reduceIte,
      zero_smul, smul_zero, add_zero]
  rw [h13, nacStar_assoc]

private lemma nacStar_theta24_mul (ħ c d : ℂ) (G : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    nacStar ħ c d (theta2 * theta4) G =
      nacStar ħ c d theta2 (nacStar ħ c d theta4 G) := by
  have h24 : theta2 * theta4 = nacStar ħ c d theta2 theta4 := by
    rw [nacStar_theta2_mul]
    simp only [theta4_def, grassmannLeftDeriv_fin4_gen, Fin.reduceEq, ↓reduceIte,
      zero_smul, smul_zero, add_zero]
  rw [h24, nacStar_assoc]

private lemma nacStar_theta14_mul (ħ c d : ℂ) (G : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    nacStar ħ c d (theta1 * theta4) G =
      nacStar ħ c d theta1 (nacStar ħ c d theta4 G) := by
  have h14 : theta1 * theta4 = nacStar ħ c d theta1 theta4 := by
    rw [nacStar_theta1_mul]
    simp only [theta4_def, grassmannLeftDeriv_fin4_gen, Fin.reduceEq, ↓reduceIte,
      zero_smul, smul_zero, add_zero]
  rw [h14, nacStar_assoc]

private lemma nacStar_theta23_mul (ħ c d : ℂ) (G : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    nacStar ħ c d (theta2 * theta3) G =
      nacStar ħ c d theta2 (nacStar ħ c d theta3 G) := by
  have h23 : theta2 * theta3 = nacStar ħ c d theta2 theta3 := by
    rw [nacStar_theta2_mul]
    simp only [theta3_def, grassmannLeftDeriv_fin4_gen, Fin.reduceEq, ↓reduceIte,
      zero_smul, smul_zero, add_zero]
  rw [h23, nacStar_assoc]

private lemma nacStar_quadratic_basis (ħ c d : ℂ) :
    (nacStar ħ c d (theta1 * theta3) (theta1 * theta3) =
      algebraMap ℂ _ (-((ħ ^ 2) / 4))) ∧
    (nacStar ħ c d (theta2 * theta4) (theta2 * theta4) =
      algebraMap ℂ _ (-((ħ ^ 2) / 4))) ∧
    (nacStar ħ c d (theta1 * theta4) (theta1 * theta4) =
      algebraMap ℂ _ (-((ħ ^ 2) / 4))) ∧
    (nacStar ħ c d (theta2 * theta3) (theta2 * theta3) =
      algebraMap ℂ _ (-((ħ ^ 2) / 4))) ∧
    (nacStar ħ c d (theta1 * theta3) (theta2 * theta4) =
      theta1 * (theta3 * (theta2 * theta4)) - (d / 2) • (theta1 * theta2) -
        (c / 2) • (theta3 * theta4) + algebraMap ℂ _ (-((c * d) / 4))) ∧
    (nacStar ħ c d (theta2 * theta4) (theta1 * theta3) =
      theta1 * (theta3 * (theta2 * theta4)) + (d / 2) • (theta1 * theta2) +
        (c / 2) • (theta3 * theta4) + algebraMap ℂ _ (-((c * d) / 4))) ∧
    (nacStar ħ c d (theta1 * theta4) (theta2 * theta3) =
      -(theta1 * (theta3 * (theta2 * theta4))) - (d / 2) • (theta1 * theta2) +
        (c / 2) • (theta3 * theta4) + algebraMap ℂ _ (-((c * d) / 4))) ∧
    (nacStar ħ c d (theta2 * theta3) (theta1 * theta4) =
      -(theta1 * (theta3 * (theta2 * theta4))) + (d / 2) • (theta1 * theta2) -
        (c / 2) • (theta3 * theta4) + algebraMap ℂ _ (-((c * d) / 4))) ∧
    (nacStar ħ c d (theta1 * theta3) (theta1 * theta4) =
      (1 / 2 * ħ) • -(theta3 * theta4) + algebraMap ℂ _ (-((ħ * d) / 4))) ∧
    (nacStar ħ c d (theta1 * theta4) (theta1 * theta3) =
      (1 / 2 * ħ) • (theta3 * theta4) + algebraMap ℂ _ (-((ħ * d) / 4))) ∧
    (nacStar ħ c d (theta2 * theta4) (theta2 * theta3) =
      (1 / 2 * ħ) • (theta3 * theta4) + algebraMap ℂ _ (-((ħ * d) / 4))) ∧
    (nacStar ħ c d (theta2 * theta3) (theta2 * theta4) =
      (1 / 2 * ħ) • -(theta3 * theta4) + algebraMap ℂ _ (-((ħ * d) / 4))) ∧
    (nacStar ħ c d (theta1 * theta3) (theta2 * theta3) =
      (1 / 2 * ħ) • -(theta1 * theta2) + algebraMap ℂ _ (-((c * ħ) / 4))) ∧
    (nacStar ħ c d (theta2 * theta3) (theta1 * theta3) =
      (1 / 2 * ħ) • (theta1 * theta2) + algebraMap ℂ _ (-((c * ħ) / 4))) ∧
    (nacStar ħ c d (theta2 * theta4) (theta1 * theta4) =
      (1 / 2 * ħ) • (theta1 * theta2) + algebraMap ℂ _ (-((c * ħ) / 4))) ∧
    (nacStar ħ c d (theta1 * theta4) (theta2 * theta4) =
      (1 / 2 * ħ) • -(theta1 * theta2) + algebraMap ℂ _ (-((c * ħ) / 4))) := by
  simp only [nacStar_theta13_mul, nacStar_theta24_mul, nacStar_theta14_mul, nacStar_theta23_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nacStar_theta3_mul, nacStar_theta1_mul]
    simp only [theta1_def, theta3_def, grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen,
      Algebra.algebraMap_eq_smul_one, Fin.reduceEq, ↓reduceIte, mul_one,
      one_smul, zero_smul, map_add, map_neg, map_smul, mul_add, mul_smul_comm, mul_neg,
      grassmannGen_mul_self, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero,
      smul_zero, add_zero, zero_add]
    rw [← mul_assoc (grassmannGen ℂ 2) (grassmannGen ℂ 0), grassmannGen_mul_comm 2 0,
      neg_mul, mul_neg, mul_assoc, ← mul_assoc (grassmannGen ℂ 0) (grassmannGen ℂ 0),
      grassmannGen_mul_self, zero_mul, neg_zero, zero_add]
    module
  · rw [nacStar_theta4_mul, nacStar_theta2_mul]
    simp only [theta2_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen,
      Algebra.algebraMap_eq_smul_one, Fin.reduceEq, ↓reduceIte, mul_one,
      one_smul, zero_smul, map_add, map_neg, map_smul, mul_add, mul_smul_comm, mul_neg,
      grassmannGen_mul_self, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero,
      smul_zero, add_zero, zero_add]
    rw [← mul_assoc (grassmannGen ℂ 3) (grassmannGen ℂ 1), grassmannGen_mul_comm 3 1,
      neg_mul, mul_neg, mul_assoc, ← mul_assoc (grassmannGen ℂ 1) (grassmannGen ℂ 1),
      grassmannGen_mul_self, zero_mul, neg_zero, zero_add]
    module
  · rw [nacStar_theta4_mul, nacStar_theta1_mul]
    simp only [theta1_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen,
      Algebra.algebraMap_eq_smul_one, Fin.reduceEq, ↓reduceIte, mul_one,
      one_smul, zero_smul, map_add, map_neg, map_smul, mul_add, mul_smul_comm, mul_neg,
      grassmannGen_mul_self, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero,
      smul_zero, add_zero, zero_add]
    rw [← mul_assoc (grassmannGen ℂ 3) (grassmannGen ℂ 0), grassmannGen_mul_comm 3 0,
      neg_mul, mul_neg, mul_assoc, ← mul_assoc (grassmannGen ℂ 0) (grassmannGen ℂ 0),
      grassmannGen_mul_self, zero_mul, neg_zero, zero_add]
    module
  · rw [nacStar_theta3_mul, nacStar_theta2_mul]
    simp only [theta2_def, theta3_def, grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen,
      Algebra.algebraMap_eq_smul_one, Fin.reduceEq, ↓reduceIte, mul_one,
      one_smul, zero_smul, map_add, map_neg, map_smul, mul_add, mul_smul_comm, mul_neg,
      grassmannGen_mul_self, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero,
      smul_zero, add_zero, zero_add]
    rw [← mul_assoc (grassmannGen ℂ 2) (grassmannGen ℂ 1), grassmannGen_mul_comm 2 1,
      neg_mul, mul_neg, mul_assoc, ← mul_assoc (grassmannGen ℂ 1) (grassmannGen ℂ 1),
      grassmannGen_mul_self, zero_mul, neg_zero, zero_add]
    module
  · rw [nacStar_theta3_mul, nacStar_theta1_mul]
    simp only [theta1_def, theta2_def, theta3_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      smul_add, smul_neg, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero,
      smul_zero, add_zero, zero_add]
    rw [mul_add, mul_neg, mul_smul_comm]
    module
  · rw [nacStar_theta4_mul, nacStar_theta2_mul]
    simp only [theta1_def, theta2_def, theta3_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      smul_add, smul_neg, smul_smul, sub_zero, zero_sub, neg_zero, add_zero,
      mul_zero, smul_zero]
    have h413 :
        grassmannGen ℂ (1 : Fin 4) * (grassmannGen ℂ 3 * (grassmannGen ℂ 0 * grassmannGen ℂ 2)) =
          grassmannGen ℂ (0 : Fin 4) *
            (grassmannGen ℂ 2 * (grassmannGen ℂ 1 * grassmannGen ℂ 3)) := by
      rw [← mul_assoc (grassmannGen ℂ 3) (grassmannGen ℂ 0) (grassmannGen ℂ 2),
        grassmannGen_mul_comm 3 0, neg_mul, mul_neg, mul_assoc, grassmannGen_mul_comm 3 2,
        mul_neg, mul_neg, neg_neg, ← mul_assoc (grassmannGen ℂ 1) (grassmannGen ℂ 0),
        grassmannGen_mul_comm 1 0, neg_mul, mul_assoc,
        ← mul_assoc (grassmannGen ℂ 1) (grassmannGen ℂ 2), grassmannGen_mul_comm 1 2,
        neg_mul, mul_neg, neg_neg, mul_assoc]
    rw [mul_add, h413, mul_neg, mul_smul_comm, grassmannGen_mul_comm 1 0, smul_neg,
      grassmannGen_mul_comm 3 2, smul_neg, neg_neg]
    module
  · rw [nacStar_theta4_mul, nacStar_theta1_mul]
    simp only [theta1_def, theta2_def, theta3_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      smul_add, smul_neg, smul_smul, sub_zero, zero_sub, neg_zero, add_zero, zero_add,
      mul_zero, smul_zero]
    have h423 :
        grassmannGen ℂ (0 : Fin 4) * (grassmannGen ℂ 3 * (grassmannGen ℂ 1 * grassmannGen ℂ 2)) =
          -(grassmannGen ℂ (0 : Fin 4) *
            (grassmannGen ℂ 2 * (grassmannGen ℂ 1 * grassmannGen ℂ 3))) := by
      rw [← mul_assoc (grassmannGen ℂ 3) (grassmannGen ℂ 1) (grassmannGen ℂ 2),
        grassmannGen_mul_comm 3 1, neg_mul, mul_neg, mul_assoc, grassmannGen_mul_comm 3 2,
        mul_neg, mul_neg, neg_neg, ← mul_assoc (grassmannGen ℂ 1) (grassmannGen ℂ 2),
        grassmannGen_mul_comm 1 2, neg_mul, mul_neg, mul_assoc]
    rw [mul_add, h423, mul_neg, mul_smul_comm, grassmannGen_mul_comm 3 2, smul_neg, neg_neg]
    module
  · rw [nacStar_theta3_mul, nacStar_theta2_mul]
    simp only [theta1_def, theta2_def, theta3_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      smul_add, smul_neg, smul_smul, sub_zero, zero_sub, neg_zero, zero_add,
      mul_zero, smul_zero]
    have h314 :
        grassmannGen ℂ (1 : Fin 4) * (grassmannGen ℂ 2 * (grassmannGen ℂ 0 * grassmannGen ℂ 3)) =
          -(grassmannGen ℂ (0 : Fin 4) *
            (grassmannGen ℂ 2 * (grassmannGen ℂ 1 * grassmannGen ℂ 3))) := by
      rw [← mul_assoc (grassmannGen ℂ 2) (grassmannGen ℂ 0) (grassmannGen ℂ 3),
        grassmannGen_mul_comm 2 0, neg_mul, mul_neg, mul_assoc,
        ← mul_assoc (grassmannGen ℂ 1) (grassmannGen ℂ 0),
        grassmannGen_mul_comm 1 0, neg_mul, neg_neg, mul_assoc,
        ← mul_assoc (grassmannGen ℂ 1) (grassmannGen ℂ 2),
        grassmannGen_mul_comm 1 2, neg_mul, mul_neg, mul_assoc]
    rw [mul_add, h314, mul_neg, mul_smul_comm, grassmannGen_mul_comm 1 0, smul_neg]
    module
  · rw [nacStar_theta3_mul, nacStar_theta1_mul]
    simp only [theta1_def, theta3_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      mul_add, mul_smul_comm, mul_neg, grassmannGen_mul_self,
      smul_add, smul_neg, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero,
      smul_zero, add_zero, zero_add]
    rw [← mul_assoc (grassmannGen ℂ 2) (grassmannGen ℂ 0), grassmannGen_mul_comm 2 0,
      neg_mul, mul_neg, mul_assoc, ← mul_assoc (grassmannGen ℂ 0) (grassmannGen ℂ 0),
      grassmannGen_mul_self, zero_mul, neg_zero, zero_add]
    module
  · rw [nacStar_theta4_mul, nacStar_theta1_mul]
    simp only [theta1_def, theta3_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      mul_add, mul_smul_comm, mul_neg, grassmannGen_mul_self,
      smul_add, smul_neg, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero,
      smul_zero, add_zero]
    rw [← mul_assoc (grassmannGen ℂ 3) (grassmannGen ℂ 0), grassmannGen_mul_comm 3 0,
      neg_mul, mul_neg, mul_assoc, ← mul_assoc (grassmannGen ℂ 0) (grassmannGen ℂ 0),
      grassmannGen_mul_self, zero_mul, neg_zero, zero_add, grassmannGen_mul_comm 3 2]
    module
  · rw [nacStar_theta4_mul, nacStar_theta2_mul]
    simp only [theta2_def, theta3_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      mul_add, mul_smul_comm, mul_neg, grassmannGen_mul_self,
      smul_add, smul_neg, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero,
      smul_zero, add_zero, zero_add]
    rw [← mul_assoc (grassmannGen ℂ 3) (grassmannGen ℂ 1), grassmannGen_mul_comm 3 1,
      neg_mul, mul_neg, mul_assoc, ← mul_assoc (grassmannGen ℂ 1) (grassmannGen ℂ 1),
      grassmannGen_mul_self, zero_mul, neg_zero, zero_add, grassmannGen_mul_comm 3 2]
    module
  · rw [nacStar_theta3_mul, nacStar_theta2_mul]
    simp only [theta2_def, theta3_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      mul_add, mul_smul_comm, mul_neg, grassmannGen_mul_self,
      smul_add, smul_neg, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero,
      smul_zero, add_zero, zero_add]
    rw [← mul_assoc (grassmannGen ℂ 2) (grassmannGen ℂ 1), grassmannGen_mul_comm 2 1,
      neg_mul, mul_neg, mul_assoc, ← mul_assoc (grassmannGen ℂ 1) (grassmannGen ℂ 1),
      grassmannGen_mul_self, zero_mul, neg_zero, zero_add]
    module
  · rw [nacStar_theta3_mul, nacStar_theta1_mul]
    simp only [theta1_def, theta2_def, theta3_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      mul_add, mul_smul_comm, mul_neg, grassmannGen_mul_self,
      smul_neg, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero, smul_zero,
      add_zero, zero_add]
    rw [← mul_assoc (grassmannGen ℂ 2) (grassmannGen ℂ 1), grassmannGen_mul_comm 2 1,
      neg_mul, mul_assoc, grassmannGen_mul_self, mul_zero, neg_zero, mul_zero, zero_add]
    module
  · rw [nacStar_theta3_mul, nacStar_theta2_mul]
    simp only [theta1_def, theta2_def, theta3_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      mul_add, mul_smul_comm, mul_neg, grassmannGen_mul_self,
      smul_neg, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero, smul_zero,
      add_zero, zero_add]
    rw [← mul_assoc (grassmannGen ℂ 2) (grassmannGen ℂ 0), grassmannGen_mul_comm 2 0,
      neg_mul, mul_assoc, grassmannGen_mul_self, mul_zero, neg_zero, mul_zero, zero_add,
      grassmannGen_mul_comm 1 0]
    module
  · rw [nacStar_theta4_mul, nacStar_theta2_mul]
    simp only [theta1_def, theta2_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      mul_add, mul_smul_comm, mul_neg, grassmannGen_mul_self,
      smul_neg, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero, smul_zero,
      add_zero, zero_add]
    rw [← mul_assoc (grassmannGen ℂ 3) (grassmannGen ℂ 0), grassmannGen_mul_comm 3 0,
      neg_mul, mul_assoc, grassmannGen_mul_self, mul_zero, neg_zero, mul_zero, zero_add,
      grassmannGen_mul_comm 1 0]
    module
  · rw [nacStar_theta4_mul, nacStar_theta1_mul]
    simp only [theta1_def, theta2_def, theta4_def, grassmannLeftDeriv_fin4_mul_gen,
      grassmannLeftDeriv_fin4_gen, Algebra.algebraMap_eq_smul_one,
      Fin.reduceEq, ↓reduceIte, mul_one, one_smul, zero_smul, map_add, map_neg, map_smul,
      mul_add, mul_smul_comm, mul_neg, grassmannGen_mul_self,
      smul_neg, smul_smul, sub_zero, zero_sub, mul_zero, neg_zero, smul_zero,
      add_zero, zero_add]
    rw [← mul_assoc (grassmannGen ℂ 3) (grassmannGen ℂ 1), grassmannGen_mul_comm 3 1,
      neg_mul, mul_assoc, grassmannGen_mul_self, mul_zero, neg_zero, mul_zero, zero_add]
    module

private lemma exterior_quadratic_basis :
    ((theta1 * theta3) * (theta1 * theta3) = 0) ∧
    ((theta2 * theta4) * (theta2 * theta4) = 0) ∧
    ((theta1 * theta4) * (theta1 * theta4) = 0) ∧
    ((theta2 * theta3) * (theta2 * theta3) = 0) ∧
    ((theta1 * theta3) * (theta2 * theta4) = theta1 * (theta3 * (theta2 * theta4))) ∧
    ((theta2 * theta4) * (theta1 * theta3) = theta1 * (theta3 * (theta2 * theta4))) ∧
    ((theta1 * theta4) * (theta2 * theta3) = -(theta1 * (theta3 * (theta2 * theta4)))) ∧
    ((theta2 * theta3) * (theta1 * theta4) = -(theta1 * (theta3 * (theta2 * theta4)))) ∧
    ((theta1 * theta3) * (theta1 * theta4) = 0) ∧
    ((theta1 * theta4) * (theta1 * theta3) = 0) ∧
    ((theta2 * theta4) * (theta2 * theta3) = 0) ∧
    ((theta2 * theta3) * (theta2 * theta4) = 0) ∧
    ((theta1 * theta3) * (theta2 * theta3) = 0) ∧
    ((theta2 * theta3) * (theta1 * theta3) = 0) ∧
    ((theta2 * theta4) * (theta1 * theta4) = 0) ∧
    ((theta1 * theta4) * (theta2 * theta4) = 0) := by
  have theta2_mul_theta3 : theta2 * theta3 = -(theta3 * theta2) := grassmannGen_mul_comm 1 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc theta3 theta1 theta3, theta3_mul_theta1, neg_mul, mul_assoc,
      theta3_mul_theta3, mul_zero, neg_zero, mul_zero]
  · rw [mul_assoc, ← mul_assoc theta4 theta2 theta4, theta4_mul_theta2, neg_mul, mul_assoc,
      theta4_mul_theta4, mul_zero, neg_zero, mul_zero]
  · rw [mul_assoc, ← mul_assoc theta4 theta1 theta4, theta4_mul_theta1, neg_mul, mul_assoc,
      theta4_mul_theta4, mul_zero, neg_zero, mul_zero]
  · rw [mul_assoc, ← mul_assoc theta3 theta2 theta3, theta3_mul_theta2, neg_mul, mul_assoc,
      theta3_mul_theta3, mul_zero, neg_zero, mul_zero]
  · rw [mul_assoc]
  · rw [mul_assoc, ← mul_assoc theta4 theta1 theta3, theta4_mul_theta1, neg_mul, mul_assoc,
      theta4_mul_theta3, mul_neg, mul_neg, mul_neg, neg_neg, ← mul_assoc theta2 theta1,
      theta2_mul_theta1, neg_mul, mul_assoc, ← mul_assoc theta2 theta3 theta4, theta2_mul_theta3,
      neg_mul, mul_neg, neg_neg, mul_assoc]
  · rw [mul_assoc, ← mul_assoc theta4 theta2 theta3, theta4_mul_theta2, neg_mul, mul_assoc,
      theta4_mul_theta3, mul_neg, mul_neg, mul_neg, neg_neg, ← mul_assoc theta2 theta3 theta4,
      theta2_mul_theta3, neg_mul, mul_neg, mul_assoc]
  · rw [mul_assoc, ← mul_assoc theta3 theta1 theta4, theta3_mul_theta1, neg_mul, mul_neg,
      mul_assoc, ← mul_assoc theta2 theta1, theta2_mul_theta1, neg_mul, neg_neg,
      mul_assoc, ← mul_assoc theta2 theta3 theta4, theta2_mul_theta3, neg_mul, mul_neg, mul_assoc]
  · rw [mul_assoc, ← mul_assoc theta3 theta1 theta4, theta3_mul_theta1, neg_mul, mul_assoc,
      mul_neg, ← mul_assoc theta1 theta1 (theta3 * theta4), theta1_mul_theta1, zero_mul, neg_zero]
  · rw [mul_assoc, ← mul_assoc theta4 theta1 theta3, theta4_mul_theta1, neg_mul, mul_assoc,
      mul_neg, ← mul_assoc theta1 theta1 (theta4 * theta3), theta1_mul_theta1, zero_mul, neg_zero]
  · rw [mul_assoc, ← mul_assoc theta4 theta2 theta3, theta4_mul_theta2, neg_mul, mul_assoc,
      mul_neg, ← mul_assoc theta2 theta2 (theta4 * theta3), theta2_mul_theta2, zero_mul, neg_zero]
  · rw [mul_assoc, ← mul_assoc theta3 theta2 theta4, theta3_mul_theta2, neg_mul, mul_assoc,
      mul_neg, ← mul_assoc theta2 theta2 (theta3 * theta4), theta2_mul_theta2, zero_mul, neg_zero]
  · rw [mul_assoc, ← mul_assoc theta3 theta2 theta3, theta3_mul_theta2, neg_mul, mul_assoc,
      mul_neg, theta3_mul_theta3, mul_zero, mul_zero, neg_zero]
  · rw [mul_assoc, ← mul_assoc theta3 theta1 theta3, theta3_mul_theta1, neg_mul, mul_assoc,
      mul_neg, theta3_mul_theta3, mul_zero, mul_zero, neg_zero]
  · rw [mul_assoc, ← mul_assoc theta4 theta1 theta4, theta4_mul_theta1, neg_mul, mul_assoc,
      mul_neg, theta4_mul_theta4, mul_zero, mul_zero, neg_zero]
  · rw [mul_assoc, ← mul_assoc theta4 theta2 theta4, theta4_mul_theta2, neg_mul, mul_assoc,
      mul_neg, theta4_mul_theta4, mul_zero, mul_zero, neg_zero]

/-- Star-product `H_+ * H_- = H_+ ∧ H_-` for arbitrary deformation parameters `(ħ, c, d)`
(Eq. (33)). -/
theorem nacHamiltonianPlus_star_minus_eq (ħ c d ω : ℂ) :
    nacStar ħ c d (nacHamiltonianPlus ω) (nacHamiltonianMinus ω) =
      nacHamiltonianPlus ω * nacHamiltonianMinus ω := by
  obtain ⟨h13_13, h24_24, h14_14, h23_23, h13_24, h24_13, h14_23, h23_14,
    h13_14, h14_13, h24_23, h23_24, h13_23, h23_13, h24_14, h14_24⟩ :=
    nacStar_quadratic_basis ħ c d
  obtain ⟨e13_13, e24_24, e14_14, e23_23, e13_24, e24_13, e14_23, e23_14,
    e13_14, e14_13, e24_23, e23_24, e13_23, e23_13, e24_14, e14_24⟩ :=
    exterior_quadratic_basis
  unfold nacHamiltonianPlus nacHamiltonianMinus
  simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_sub,
    h13_13, h24_24, h14_14, h23_23, h13_24, h24_13, h14_23, h23_14,
    h13_14, h14_13, h24_23, h23_24, h13_23, h23_13, h24_14, h14_24,
    smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub,
    smul_add, smul_sub, smul_neg, Algebra.algebraMap_eq_smul_one, smul_smul,
    e13_13, e24_24, e14_14, e23_23, e13_24, e24_13, e14_23, e23_14,
    e13_14, e14_13, e24_23, e23_24, e13_23, e23_13, e24_14, e14_24]
  module

theorem nacHamiltonianPlus_mul_minus_comm (ω : ℂ) :
    nacHamiltonianPlus ω * nacHamiltonianMinus ω =
      nacHamiltonianMinus ω * nacHamiltonianPlus ω := by
  obtain ⟨e13_13, e24_24, e14_14, e23_23, e13_24, e24_13, e14_23, e23_14,
    e13_14, e14_13, e24_23, e23_24, e13_23, e23_13, e24_14, e14_24⟩ :=
    exterior_quadratic_basis
  unfold nacHamiltonianPlus nacHamiltonianMinus
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul,
    smul_add, smul_sub, smul_neg,
    e13_13, e24_24, e14_14, e23_23, e13_24, e24_13, e14_23, e23_14,
    e13_14, e14_13, e24_23, e23_24, e13_23, e23_13, e24_14, e14_24]
  module

/-- Star-product `H_- * H_+ = H_- ∧ H_+` for arbitrary deformation parameters `(ħ, c, d)`
(Eq. (33)). -/
theorem nacHamiltonianMinus_star_plus_eq (ħ c d ω : ℂ) :
    nacStar ħ c d (nacHamiltonianMinus ω) (nacHamiltonianPlus ω) =
      nacHamiltonianMinus ω * nacHamiltonianPlus ω := by
  obtain ⟨h13_13, h24_24, h14_14, h23_23, h13_24, h24_13, h14_23, h23_14,
    h13_14, h14_13, h24_23, h23_24, h13_23, h23_13, h24_14, h14_24⟩ :=
    nacStar_quadratic_basis ħ c d
  obtain ⟨e13_13, e24_24, e14_14, e23_23, e13_24, e24_13, e14_23, e23_14,
    e13_14, e14_13, e24_23, e23_24, e13_23, e23_13, e24_14, e14_24⟩ :=
    exterior_quadratic_basis
  unfold nacHamiltonianPlus nacHamiltonianMinus
  simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_sub,
    LinearMap.sub_apply, h13_13, h24_24, h14_14, h23_23, h13_24, h24_13, h14_23, h23_14,
    h13_14, h14_13, h24_23, h23_24, h13_23, h23_13, h24_14, h14_24,
    smul_mul_assoc, mul_smul_comm, mul_add, add_mul, sub_mul,
    smul_add, smul_sub, smul_neg, Algebra.algebraMap_eq_smul_one, smul_smul,
    e13_13, e24_24, e14_14, e23_23, e13_24, e24_13, e14_23, e23_14,
    e13_14, e14_13, e24_23, e23_24, e13_23, e23_13, e24_14, e14_24]
  module

/-- Star-square of `H_+` for arbitrary deformation parameters `(ħ, c, d)`:
`H_+ * H_+ = ((ħ + c)(ħ + d) ω^2 / 4) • 1` (Eq. (34)). -/
theorem nacHamiltonianPlus_star_sq_exact (ħ c d ω : ℂ) :
    nacStar ħ c d (nacHamiltonianPlus ω) (nacHamiltonianPlus ω) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin 4 → ℂ)) (((ħ + c) * (ħ + d) * ω ^ 2) / 4) := by
  obtain ⟨h13_13, h24_24, h14_14, h23_23, h13_24, h24_13, h14_23, h23_14,
    h13_14, h14_13, h24_23, h23_24, h13_23, h23_13, h24_14, h14_24⟩ :=
    nacStar_quadratic_basis ħ c d
  unfold nacHamiltonianPlus
  simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply,
    h13_13, h24_24, h14_14, h23_23, h13_24, h24_13, h14_23, h23_14,
    h13_14, h14_13, h24_23, h23_24, h13_23, h23_13, h24_14, h14_24,
    Algebra.algebraMap_eq_smul_one, smul_add, smul_neg, smul_smul]
  have hcoeff :
      (-(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ ^ 2 / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * d / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ * d / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * ħ / 4))) +
      (-(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * d / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ ^ 2 / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * ħ / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ * d / 4))) +
      (-(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ * d / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * ħ / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ ^ 2 / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * d / 4))) +
      (-(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * ħ / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ * d / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * d / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ ^ 2 / 4))) =
      ((ħ + c) * (ħ + d) * ω ^ 2) / 4 := by
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [← hcoeff]
  module

/-- Star-square of `H_-` for arbitrary deformation parameters `(ħ, c, d)`:
`H_- * H_- = ((ħ - c)(ħ - d) ω^2 / 4) • 1` (Eq. (34)). -/
theorem nacHamiltonianMinus_star_sq_exact (ħ c d ω : ℂ) :
    nacStar ħ c d (nacHamiltonianMinus ω) (nacHamiltonianMinus ω) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin 4 → ℂ)) (((ħ - c) * (ħ - d) * ω ^ 2) / 4) := by
  obtain ⟨h13_13, h24_24, h14_14, h23_23, h13_24, h24_13, h14_23, h23_14,
    h13_14, h14_13, h24_23, h23_24, h13_23, h23_13, h24_14, h14_24⟩ :=
    nacStar_quadratic_basis ħ c d
  unfold nacHamiltonianMinus
  simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_sub,
    LinearMap.sub_apply, h13_13, h24_24, h14_14, h23_23, h13_24, h24_13, h14_23, h23_14,
    h13_14, h14_13, h24_23, h23_24, h13_23, h23_13, h24_14, h14_24,
    Algebra.algebraMap_eq_smul_one, smul_add, smul_sub, smul_neg, smul_smul]
  have hcoeff :
      (-(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ ^ 2 / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * d / 4)) -
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ * d / 4)) -
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * ħ / 4))) +
      (-(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * d / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ ^ 2 / 4)) -
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * ħ / 4)) -
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ * d / 4))) -
      (-(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ * d / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * ħ / 4)) -
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ ^ 2 / 4)) -
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * d / 4))) -
      (-(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * ħ / 4)) +
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ * d / 4)) -
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(c * d / 4)) -
        -(Complex.I * ω / 2) * -(Complex.I * ω / 2) * (-(ħ ^ 2 / 4))) =
      ((ħ - c) * (ħ - d) * ω ^ 2) / 4 := by
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [← hcoeff]
  module

/-- Star-square of `H_+`: `H_+ * H_+ = (h_+^2 ω^2 / 4) • 1` under `|c|, |d| < ħ` (Eq. (34)). -/
theorem nacHamiltonianPlus_star_sq {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ) (ω : ℂ) :
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ) (nacHamiltonianPlus ω) (nacHamiltonianPlus ω) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin 4 → ℂ))
        (((chiralScalePlus ħ c d : ℂ) ^ 2 * ω ^ 2) / 4) := by
  rw [nacHamiltonianPlus_star_sq_exact]
  congr 2
  rw [abs_lt] at hc hd
  have hsq : (chiralScalePlus ħ c d : ℂ) ^ 2 = ((ħ : ℂ) + c) * ((ħ : ℂ) + d) := by
    have hr : chiralScalePlus ħ c d ^ 2 = (ħ + c) * (ħ + d) :=
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
    exact_mod_cast hr
  rw [hsq]

/-- Star-square of `H_-`: `H_- * H_- = (h_-^2 ω^2 / 4) • 1` under `|c|, |d| < ħ` (Eq. (34)). -/
theorem nacHamiltonianMinus_star_sq {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ) (ω : ℂ) :
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ) (nacHamiltonianMinus ω) (nacHamiltonianMinus ω) =
      algebraMap ℂ (ExteriorAlgebra ℂ (Fin 4 → ℂ))
        (((chiralScaleMinus ħ c d : ℂ) ^ 2 * ω ^ 2) / 4) := by
  rw [nacHamiltonianMinus_star_sq_exact]
  congr 2
  rw [abs_lt] at hc hd
  have hsq : (chiralScaleMinus ħ c d : ℂ) ^ 2 = ((ħ : ℂ) - c) * ((ħ : ℂ) - d) := by
    have hr : chiralScaleMinus ħ c d ^ 2 = (ħ - c) * (ħ - d) :=
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
    exact_mod_cast hr
  rw [hsq]

/-- Chiral energy levels `E_±^± = ± h_± ω / 2` indexed by `s : Bool` (`true` for `+`, `false`
for `-`) and `e : Bool` (`true` for `+`, `false` for `-`) (Eq. (35)). -/
noncomputable def chiralEnergy (s e : Bool) (ħ c d : ℝ) (ω : ℂ) : ℂ :=
  (if e then (1 : ℂ) else -1) *
    ((if s then (chiralScalePlus ħ c d : ℂ) else (chiralScaleMinus ħ c d : ℂ)) * ω / 2)

/-- Chiral Wigner idempotents `W_±^± = 1/2 ± H_± / (h_± ω)` indexed by `s, e : Bool`
(Eq. (36)). -/
noncomputable def chiralWigner (s e : Bool) (ħ c d : ℝ) (ω : ℂ) :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  algebraMap ℂ (ExteriorAlgebra ℂ (Fin 4 → ℂ)) (1 / 2) +
    ((if e then (1 : ℂ) else -1) /
      ((if s then (chiralScalePlus ħ c d : ℂ) else (chiralScaleMinus ħ c d : ℂ)) * ω)) •
      (if s then nacHamiltonianPlus ω else nacHamiltonianMinus ω)

private lemma chiralScalePlus_ne_zero_c {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ) :
    (chiralScalePlus ħ c d : ℂ) ≠ 0 := by
  rw [abs_lt] at hc hd
  have hp : 0 < chiralScalePlus ħ c d :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  exact_mod_cast hp.ne'

private lemma chiralScaleMinus_ne_zero_c {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ) :
    (chiralScaleMinus ħ c d : ℂ) ≠ 0 := by
  rw [abs_lt] at hc hd
  have hm : 0 < chiralScaleMinus ħ c d :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  exact_mod_cast hm.ne'

private lemma chiral_eig_match {a₁ b₁ a₂ b₂ : ℂ} {H : ExteriorAlgebra ℂ (Fin 4 → ℂ)}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    b₁ • H + a₁ • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) =
      a₂ • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) + b₂ • H := by
  rw [ha, hb, add_comm]

/-- Left and right `*`-eigenvalue equations `H_± * W_±^e = E_±^e W_±^e = W_±^e * H_±` (Eq. (35)). -/
theorem chiralHamiltonian_star_chiralWigner {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) (s e : Bool) :
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
        (if s then nacHamiltonianPlus ω else nacHamiltonianMinus ω)
        (chiralWigner s e ħ c d ω) =
      chiralEnergy s e ħ c d ω • chiralWigner s e ħ c d ω ∧
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
        (chiralWigner s e ħ c d ω)
        (if s then nacHamiltonianPlus ω else nacHamiltonianMinus ω) =
      chiralEnergy s e ħ c d ω • chiralWigner s e ħ c d ω := by
  have hp : (chiralScalePlus ħ c d : ℂ) ≠ 0 := chiralScalePlus_ne_zero_c hc hd
  have hm : (chiralScaleMinus ħ c d : ℂ) ≠ 0 := chiralScaleMinus_ne_zero_c hc hd
  cases s <;> cases e <;>
    simp only [chiralWigner, chiralEnergy, Bool.false_eq_true, ↓reduceIte, map_add,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply, nacStar_one, one_nacStar,
      nacHamiltonianPlus_star_sq hc hd, nacHamiltonianMinus_star_sq hc hd,
      Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
  · refine ⟨chiral_eig_match (by field_simp [hm, hω]; ring) (by field_simp [hm, hω]),
      chiral_eig_match (by field_simp [hm, hω]; ring) (by field_simp [hm, hω])⟩
  · refine ⟨chiral_eig_match (by field_simp [hm, hω]; ring) (by field_simp [hm, hω]),
      chiral_eig_match (by field_simp [hm, hω]; ring) (by field_simp [hm, hω])⟩
  · refine ⟨chiral_eig_match (by field_simp [hp, hω]; ring) (by field_simp [hp, hω]),
      chiral_eig_match (by field_simp [hp, hω]; ring) (by field_simp [hp, hω])⟩
  · refine ⟨chiral_eig_match (by field_simp [hp, hω]; ring) (by field_simp [hp, hω]),
      chiral_eig_match (by field_simp [hp, hω]; ring) (by field_simp [hp, hω])⟩

/-- Spectral decomposition `H_± = E_±^+ W_±^+ + E_±^- W_±^-` (Eq. (36a)). -/
theorem chiralHamiltonian_spectral_decomp {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) (s : Bool) :
    (if s then nacHamiltonianPlus ω else nacHamiltonianMinus ω) =
      chiralEnergy s true ħ c d ω • chiralWigner s true ħ c d ω +
        chiralEnergy s false ħ c d ω • chiralWigner s false ħ c d ω := by
  have hp : (chiralScalePlus ħ c d : ℂ) ≠ 0 := chiralScalePlus_ne_zero_c hc hd
  have hm : (chiralScaleMinus ħ c d : ℂ) ≠ 0 := chiralScaleMinus_ne_zero_c hc hd
  cases s <;>
    simp only [chiralEnergy, chiralWigner, Bool.false_eq_true, ↓reduceIte,
      Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
  · have h1 : (1 * ((chiralScaleMinus ħ c d : ℂ) * ω / 2) * (1 / 2) +
        -1 * ((chiralScaleMinus ħ c d : ℂ) * ω / 2) * (1 / 2)) = 0 := by ring
    have h2 : (1 * ((chiralScaleMinus ħ c d : ℂ) * ω / 2) *
          (1 / ((chiralScaleMinus ħ c d : ℂ) * ω)) +
        -1 * ((chiralScaleMinus ħ c d : ℂ) * ω / 2) *
          (-1 / ((chiralScaleMinus ħ c d : ℂ) * ω))) = 1 := by
      field_simp [hm, hω]
      ring
    calc
      nacHamiltonianMinus ω
        = (0 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) + (1 : ℂ) • nacHamiltonianMinus ω := by
            simp
      _ = (1 * ((chiralScaleMinus ħ c d : ℂ) * ω / 2) * (1 / 2) +
            -1 * ((chiralScaleMinus ħ c d : ℂ) * ω / 2) * (1 / 2)) •
              (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
          (1 * ((chiralScaleMinus ħ c d : ℂ) * ω / 2) *
              (1 / ((chiralScaleMinus ħ c d : ℂ) * ω)) +
            -1 * ((chiralScaleMinus ħ c d : ℂ) * ω / 2) *
              (-1 / ((chiralScaleMinus ħ c d : ℂ) * ω))) • nacHamiltonianMinus ω := by
            rw [h1, h2]
      _ = _ := by module
  · have h1 : (1 * ((chiralScalePlus ħ c d : ℂ) * ω / 2) * (1 / 2) +
        -1 * ((chiralScalePlus ħ c d : ℂ) * ω / 2) * (1 / 2)) = 0 := by ring
    have h2 : (1 * ((chiralScalePlus ħ c d : ℂ) * ω / 2) *
          (1 / ((chiralScalePlus ħ c d : ℂ) * ω)) +
        -1 * ((chiralScalePlus ħ c d : ℂ) * ω / 2) *
          (-1 / ((chiralScalePlus ħ c d : ℂ) * ω))) = 1 := by
      field_simp [hp, hω]
      ring
    calc
      nacHamiltonianPlus ω
        = (0 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) + (1 : ℂ) • nacHamiltonianPlus ω := by
            simp
      _ = (1 * ((chiralScalePlus ħ c d : ℂ) * ω / 2) * (1 / 2) +
            -1 * ((chiralScalePlus ħ c d : ℂ) * ω / 2) * (1 / 2)) •
              (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
          (1 * ((chiralScalePlus ħ c d : ℂ) * ω / 2) *
              (1 / ((chiralScalePlus ħ c d : ℂ) * ω)) +
            -1 * ((chiralScalePlus ħ c d : ℂ) * ω / 2) *
              (-1 / ((chiralScalePlus ħ c d : ℂ) * ω))) • nacHamiltonianPlus ω := by
            rw [h1, h2]
      _ = _ := by module

/-- Completeness `W_±^+ + W_±^- = 1` of the chiral Wigner functions (Eq. (36b)). -/
theorem chiralWigner_sum_eq_one (ħ c d : ℝ) (ω : ℂ) (s : Bool) :
    chiralWigner s true ħ c d ω + chiralWigner s false ħ c d ω = 1 := by
  cases s <;>
    simp only [chiralWigner, Bool.false_eq_true, ↓reduceIte, Algebra.algebraMap_eq_smul_one] <;>
    module

private lemma smul_one_add_smul_eq_zero {u v : ℂ} (X : ExteriorAlgebra ℂ (Fin 4 → ℂ))
    (hu : u = 0) (hv : v = 0) :
    u • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) + v • X = 0 := by
  simp [hu, hv]

private lemma chiral_quad_rearrange (a b c d : ℂ) (H : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    (a • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) + b • H) + (c • H + d • 1) =
      (a + d) • 1 + (b + c) • H := by
  module

/-- Idempotency and orthogonality `W_±^i * W_±^j = δ_{ij} W_±^i` (Eq. (36b)). -/
theorem chiralWigner_star_mul {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) (s i j : Bool) :
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
        (chiralWigner s i ħ c d ω) (chiralWigner s j ħ c d ω) =
      if i = j then chiralWigner s i ħ c d ω else 0 := by
  have hp : (chiralScalePlus ħ c d : ℂ) ≠ 0 := chiralScalePlus_ne_zero_c hc hd
  have hm : (chiralScaleMinus ħ c d : ℂ) ≠ 0 := chiralScaleMinus_ne_zero_c hc hd
  cases s <;> cases i <;> cases j <;>
    simp only [chiralWigner, Bool.false_eq_true, ↓reduceIte, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, nacStar_one, one_nacStar,
      nacHamiltonianPlus_star_sq hc hd, nacHamiltonianMinus_star_sq hc hd,
      Algebra.algebraMap_eq_smul_one, smul_add, smul_smul] <;>
    rw [chiral_quad_rearrange]
  · congr 1
    · congr 1; field_simp [hm, hω]; ring
    · congr 1; field_simp [hm, hω]; ring
  · refine smul_one_add_smul_eq_zero _ ?_ ?_
    · field_simp [hm, hω]; ring
    · field_simp [hm, hω]; ring
  · refine smul_one_add_smul_eq_zero _ ?_ ?_
    · field_simp [hm, hω]; ring
    · field_simp [hm, hω]; ring
  · congr 1
    · congr 1; field_simp [hm, hω]; ring
    · congr 1; field_simp [hm, hω]; ring
  · congr 1
    · congr 1; field_simp [hp, hω]; ring
    · congr 1; field_simp [hp, hω]; ring
  · refine smul_one_add_smul_eq_zero _ ?_ ?_
    · field_simp [hp, hω]; ring
    · field_simp [hp, hω]; ring
  · refine smul_one_add_smul_eq_zero _ ?_ ?_
    · field_simp [hp, hω]; ring
    · field_simp [hp, hω]; ring
  · congr 1
    · congr 1; field_simp [hp, hω]; ring
    · congr 1; field_simp [hp, hω]; ring

private lemma cross_rearrange (a b c : ℂ) (X Y Z : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    (a * a) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) + (a * b) • X +
      ((c * a) • Y + (c * b) • Z) =
    (a * a) • 1 + (a * c) • Y + ((b * a) • X + (b * c) • Z) := by
  have h1 : a * b = b * a := mul_comm a b
  have h2 : c * a = a * c := mul_comm c a
  have h3 : c * b = b * c := mul_comm c b
  rw [h1, h2, h3]
  module

/-- Cross-commutativity `W_+^i * W_-^j = W_+^i ∧ W_-^j = W_-^j ∧ W_+^i = W_-^j * W_+^i`
(Eq. (36c)). -/
theorem chiralWigner_cross_star_eq_mul (ħ c d : ℝ) (ω : ℂ) (i j : Bool) :
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
        (chiralWigner true i ħ c d ω) (chiralWigner false j ħ c d ω) =
      chiralWigner true i ħ c d ω * chiralWigner false j ħ c d ω ∧
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
        (chiralWigner false j ħ c d ω) (chiralWigner true i ħ c d ω) =
      chiralWigner true i ħ c d ω * chiralWigner false j ħ c d ω := by
  cases i <;> cases j <;>
    refine ⟨by
      simp only [chiralWigner, Bool.false_eq_true, ↓reduceIte, map_add, LinearMap.add_apply,
        map_smul, LinearMap.smul_apply, nacStar_one, one_nacStar, one_mul, mul_one,
        nacHamiltonianPlus_star_minus_eq,
        nacHamiltonianPlus_mul_minus_comm, Algebra.algebraMap_eq_smul_one,
        mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul], by
      simp only [chiralWigner, Bool.false_eq_true, ↓reduceIte, map_add, LinearMap.add_apply,
        map_smul, LinearMap.smul_apply, nacStar_one, one_nacStar, one_mul, mul_one,
        nacHamiltonianMinus_star_plus_eq,
        nacHamiltonianPlus_mul_minus_comm, Algebra.algebraMap_eq_smul_one,
        mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [cross_rearrange]⟩

/-- Chiral star-exponential time-evolution functions
`Exp(-i H_± t / h_±) = W_±^+ e^{-i ω t / 2} + W_±^- e^{i ω t / 2}` (Eqs. (35a)–(35b),
lines 465–473). -/
noncomputable def chiralStarExp (s : Bool) (ħ c d : ℝ) (ω t : ℂ) :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  Complex.exp (-Complex.I * ω * t / 2) • chiralWigner s true ħ c d ω +
    Complex.exp (Complex.I * ω * t / 2) • chiralWigner s false ħ c d ω

/-- Complex derivative identities for the chiral time-evolution amplitudes
`t ↦ e^{-i ω t / 2}` and `t ↦ e^{i ω t / 2}`. -/
theorem chiralStarExp_coeff_hasDerivAt (ω t : ℂ) :
    HasDerivAt (fun τ : ℂ ↦ Complex.exp (-Complex.I * ω * τ / 2))
      (Complex.exp (-Complex.I * ω * t / 2) * (-Complex.I * ω / 2)) t ∧
    HasDerivAt (fun τ : ℂ ↦ Complex.exp (Complex.I * ω * τ / 2))
      (Complex.exp (Complex.I * ω * t / 2) * (Complex.I * ω / 2)) t := by
  have h1 : HasDerivAt (fun τ : ℂ ↦ -Complex.I * ω * τ / 2) (-Complex.I * ω / 2) t := by
    simpa using (((hasDerivAt_id t).const_mul (-Complex.I * ω)).div_const (2 : ℂ))
  have h2 : HasDerivAt (fun τ : ℂ ↦ Complex.I * ω * τ / 2) (Complex.I * ω / 2) t := by
    simpa using (((hasDerivAt_id t).const_mul (Complex.I * ω)).div_const (2 : ℂ))
  exact ⟨h1.cexp, h2.cexp⟩

/-- Time-evolution star-product differential equation
`i h_± d/dt Exp(-i H_± t / h_±) = H_± * Exp(-i H_± t / h_±)` (line 465). -/
theorem chiralStarExp_evolution_eq {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) (s : Bool) (t : ℂ) :
    (Complex.I *
        (if s then (chiralScalePlus ħ c d : ℂ) else (chiralScaleMinus ħ c d : ℂ))) •
      ((Complex.exp (-Complex.I * ω * t / 2) * (-Complex.I * ω / 2)) •
          chiralWigner s true ħ c d ω +
        (Complex.exp (Complex.I * ω * t / 2) * (Complex.I * ω / 2)) •
          chiralWigner s false ħ c d ω) =
      nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
        (if s then nacHamiltonianPlus ω else nacHamiltonianMinus ω)
        (chiralStarExp s ħ c d ω t) := by
  have heig_t := (chiralHamiltonian_star_chiralWigner hc hd hω s true).1
  have heig_f := (chiralHamiltonian_star_chiralWigner hc hd hω s false).1
  unfold chiralStarExp
  rw [map_add, map_smul, map_smul, heig_t, heig_f, smul_add, smul_smul, smul_smul, smul_smul,
    smul_smul]
  cases s <;>
    simp only [chiralEnergy, Bool.false_eq_true, ↓reduceIte] <;>
    congr 1 <;>
    congr 1
  · ring_nf; simp [Complex.I_sq]; ring
  · ring_nf; simp [Complex.I_sq]; ring
  · ring_nf; simp [Complex.I_sq]; ring
  · ring_nf; simp [Complex.I_sq]; ring

/-- Total Wigner functions `W_{ij} = W_+^i * W_-^j` (`i, j ∈ {true, false}`) (Eq. (37)). -/
noncomputable def totalWigner (i j : Bool) (ħ c d : ℝ) (ω : ℂ) :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
    (chiralWigner true i ħ c d ω) (chiralWigner false j ħ c d ω)

/-- Orthonormality and idempotency `W_{ij} * W_{kl} = δ_{ik} δ_{jl} W_{ij}` (Eq. (37)). -/
theorem totalWigner_star_mul {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) (i j k l : Bool) :
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
        (totalWigner i j ħ c d ω) (totalWigner k l ħ c d ω) =
      if i = k ∧ j = l then totalWigner i j ħ c d ω else 0 := by
  unfold totalWigner
  rw [nacStar_assoc, ← nacStar_assoc (ħ : ℂ) (c : ℂ) (d : ℂ)
      (chiralWigner false j ħ c d ω) (chiralWigner true k ħ c d ω),
    (chiralWigner_cross_star_eq_mul ħ c d ω k j).2,
    ← (chiralWigner_cross_star_eq_mul ħ c d ω k j).1,
    nacStar_assoc, ← nacStar_assoc (ħ : ℂ) (c : ℂ) (d : ℂ)
      (chiralWigner true i ħ c d ω) (chiralWigner true k ħ c d ω),
    chiralWigner_star_mul hc hd hω true i k,
    chiralWigner_star_mul hc hd hω false j l]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- Completeness `W_{++} + W_{+-} + W_{-+} + W_{--} = 1` of the total Wigner states. -/
theorem totalWigner_sum_eq_one (ħ c d : ℝ) (ω : ℂ) :
    totalWigner true true ħ c d ω + totalWigner true false ħ c d ω +
      totalWigner false true ħ c d ω + totalWigner false false ħ c d ω = 1 := by
  have h1 : totalWigner true true ħ c d ω + totalWigner true false ħ c d ω =
      chiralWigner true true ħ c d ω := by
    unfold totalWigner
    rw [← map_add, chiralWigner_sum_eq_one, nacStar_one]
  have h2 : totalWigner false true ħ c d ω + totalWigner false false ħ c d ω =
      chiralWigner true false ħ c d ω := by
    unfold totalWigner
    rw [← map_add, chiralWigner_sum_eq_one, nacStar_one]
  calc
    totalWigner true true ħ c d ω + totalWigner true false ħ c d ω +
        totalWigner false true ħ c d ω + totalWigner false false ħ c d ω
      = (totalWigner true true ħ c d ω + totalWigner true false ħ c d ω) +
          (totalWigner false true ħ c d ω + totalWigner false false ħ c d ω) := by abel
    _ = chiralWigner true true ħ c d ω + chiralWigner true false ħ c d ω := by rw [h1, h2]
    _ = 1 := chiralWigner_sum_eq_one ħ c d ω true

/-- Star-eigenvalue equation `H * W_{ij} = (E_+^i + E_-^j) W_{ij} = W_{ij} * H` (Eq. (38)). -/
theorem nacHamiltonian_star_totalWigner {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) (i j : Bool) :
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ) (nacHamiltonian ω) (totalWigner i j ħ c d ω) =
      (chiralEnergy true i ħ c d ω + chiralEnergy false j ħ c d ω) •
        totalWigner i j ħ c d ω ∧
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ) (totalWigner i j ħ c d ω) (nacHamiltonian ω) =
      (chiralEnergy true i ħ c d ω + chiralEnergy false j ħ c d ω) •
        totalWigner i j ħ c d ω := by
  have hp := (chiralHamiltonian_star_chiralWigner hc hd hω true i).1
  have hpr := (chiralHamiltonian_star_chiralWigner hc hd hω true i).2
  have hm := (chiralHamiltonian_star_chiralWigner hc hd hω false j).1
  have hmr := (chiralHamiltonian_star_chiralWigner hc hd hω false j).2
  simp only [Bool.false_eq_true, ↓reduceIte] at hp hpr hm hmr
  have hcomm : nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
      (chiralWigner true i ħ c d ω) (chiralWigner false j ħ c d ω) =
    nacStar (ħ : ℂ) (c : ℂ) (d : ℂ)
      (chiralWigner false j ħ c d ω) (chiralWigner true i ħ c d ω) :=
    (chiralWigner_cross_star_eq_mul ħ c d ω i j).1.trans
      (chiralWigner_cross_star_eq_mul ħ c d ω i j).2.symm
  refine ⟨?_, ?_⟩
  · unfold totalWigner
    rw [nacHamiltonian_eq_add, map_add, LinearMap.add_apply,
      ← nacStar_assoc, hp, map_smul, LinearMap.smul_apply,
      hcomm, ← nacStar_assoc, hm, map_smul, LinearMap.smul_apply, ← hcomm, add_smul]
  · unfold totalWigner
    rw [nacHamiltonian_eq_add, map_add,
      nacStar_assoc (ħ : ℂ) (c : ℂ) (d : ℂ) (chiralWigner true i ħ c d ω)
        (chiralWigner false j ħ c d ω) (nacHamiltonianMinus ω),
      hmr, map_smul, hcomm, nacStar_assoc, hpr, map_smul, ← hcomm, add_smul]

private lemma nacHamiltonianPlus_mul_minus (ω : ℂ) :
    nacHamiltonianPlus ω * nacHamiltonianMinus ω =
      (ω ^ 2) • (theta1 * theta2 * theta3 * theta4) := by
  obtain ⟨e13_13, e24_24, e14_14, e23_23, e13_24, e24_13, e14_23, e23_14,
    e13_14, e14_13, e24_23, e23_24, e13_23, e23_13, e24_14, e14_24⟩ :=
    exterior_quadratic_basis
  unfold nacHamiltonianPlus nacHamiltonianMinus
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub,
    e13_13, e24_24, e14_14, e23_23, e13_24, e24_13, e14_23, e23_14,
    e13_14, e14_13, e24_23, e23_24, e13_23, e23_13, e24_14, e14_24]
  have h4 : theta1 * (theta3 * (theta2 * theta4)) =
      -(theta1 * (theta2 * (theta3 * theta4))) := by
    rw [← mul_assoc theta3 theta2 theta4, theta3_mul_theta2, neg_mul, mul_neg, mul_assoc]
  have hsum4 :
      theta1 * (theta3 * (theta2 * theta4)) +
        theta1 * (theta3 * (theta2 * theta4)) -
        -(theta1 * (theta3 * (theta2 * theta4))) -
        -(theta1 * (theta3 * (theta2 * theta4))) =
      (-4 : ℂ) • (theta1 * (theta2 * (theta3 * theta4))) := by
    rw [h4]
    module
  calc
    _ = ((-(Complex.I * ω / 2)) * (-(Complex.I * ω / 2))) •
          (theta1 * (theta3 * (theta2 * theta4)) +
            theta1 * (theta3 * (theta2 * theta4)) -
            -(theta1 * (theta3 * (theta2 * theta4))) -
            -(theta1 * (theta3 * (theta2 * theta4)))) := by module
    _ = ((-(Complex.I * ω / 2)) * (-(Complex.I * ω / 2)) * (-4 : ℂ)) •
          (theta1 * (theta2 * (theta3 * theta4))) := by
          rw [hsum4, smul_smul]
    _ = (ω ^ 2) • (theta1 * theta2 * theta3 * theta4) := by
          simp only [mul_assoc]
          congr 1
          ring_nf
          simp [Complex.I_sq]

/-- Explicit Grassmann monomial expansion of `W_{++}` (Eq. (39)):
`W_{++} = 1/4 - i (h_+ + h_-)/(4 h_+ h_-)(θ₁θ₃ + θ₂θ₄)`
`+ i (h_+ - h_-)/(4 h_+ h_-)(θ₁θ₄ + θ₂θ₃) + θ₁θ₂θ₃θ₄ / (h_+ h_-)`. -/
theorem totalWigner_pp_eq {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    totalWigner true true ħ c d ω =
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) -
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3 + theta2 * theta4) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta4 + theta2 * theta3) +
        (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta2 * theta3 * theta4) := by
  have hp : (chiralScalePlus ħ c d : ℂ) ≠ 0 := chiralScalePlus_ne_zero_c hc hd
  have hm : (chiralScaleMinus ħ c d : ℂ) ≠ 0 := chiralScaleMinus_ne_zero_c hc hd
  have h1 : totalWigner true true ħ c d ω =
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω)) • nacHamiltonianPlus ω +
        (1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω)) • nacHamiltonianMinus ω +
        (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ) * ω ^ 2)) •
          (nacHamiltonianPlus ω * nacHamiltonianMinus ω) := by
    unfold totalWigner chiralWigner
    simp only [Bool.false_eq_true, ite_true, ite_false, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, nacStar_one, one_nacStar, Algebra.algebraMap_eq_smul_one,
      smul_add, smul_smul]
    have c1 : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by ring
    have c2 : (1 / 2 : ℂ) * (1 / ((chiralScalePlus ħ c d : ℂ) * ω)) =
        1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω) := by ring
    have c3 : (1 / ((chiralScaleMinus ħ c d : ℂ) * ω)) * (1 / 2) =
        1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω) := by ring
    have c4 : (1 / ((chiralScaleMinus ħ c d : ℂ) * ω)) *
        (1 / ((chiralScalePlus ħ c d : ℂ) * ω)) =
        1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ) * ω ^ 2) := by
      field_simp [hp, hm, hω]
    rw [c1, c2, c3, c4, nacHamiltonianPlus_star_minus_eq]
    abel
  rw [h1, nacHamiltonianPlus_mul_minus]
  unfold nacHamiltonianPlus nacHamiltonianMinus
  simp only [smul_add, smul_sub, smul_smul]
  have s13 :
      (1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) +
        (1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) =
      -(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
        (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) := by
    field_simp [hp, hm, hω]
    ring
  have s14 :
      (1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) -
        (1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) =
      Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
        (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)) := by
    field_simp [hp, hm, hω]
    ring
  have s1234 :
      (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ) * ω ^ 2)) * ω ^ 2 =
      1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)) := by
    field_simp [hp, hm, hω]
  rw [s1234]
  calc
    _ = (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
          ((1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) +
            (1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2)) •
            (theta1 * theta3 + theta2 * theta4) +
          ((1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) -
            (1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2)) •
            (theta1 * theta4 + theta2 * theta3) +
          (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
            (theta1 * theta2 * theta3 * theta4) := by module
    _ = _ := by
      rw [s13, s14, neg_smul, ← sub_eq_add_neg]
      module

/-- Explicit Grassmann monomial expansion of `W_{--}`. -/
theorem totalWigner_mm_eq {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    totalWigner false false ħ c d ω =
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3 + theta2 * theta4) -
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta4 + theta2 * theta3) +
        (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta2 * theta3 * theta4) := by
  have hp : (chiralScalePlus ħ c d : ℂ) ≠ 0 := chiralScalePlus_ne_zero_c hc hd
  have hm : (chiralScaleMinus ħ c d : ℂ) ≠ 0 := chiralScaleMinus_ne_zero_c hc hd
  have h1 : totalWigner false false ħ c d ω =
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) -
        (1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω)) • nacHamiltonianPlus ω -
        (1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω)) • nacHamiltonianMinus ω +
        (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ) * ω ^ 2)) •
          (nacHamiltonianPlus ω * nacHamiltonianMinus ω) := by
    unfold totalWigner chiralWigner
    simp only [Bool.false_eq_true, ite_true, ite_false, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, nacStar_one, one_nacStar, Algebra.algebraMap_eq_smul_one,
      smul_add, smul_smul]
    have c1 : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by ring
    have c2 : (-1 / ((chiralScaleMinus ħ c d : ℂ) * ω)) * (1 / 2) =
        -(1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω)) := by ring
    have c3 : (1 / 2 : ℂ) * (-1 / ((chiralScalePlus ħ c d : ℂ) * ω)) =
        -(1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω)) := by ring
    have c4 : (-1 / ((chiralScaleMinus ħ c d : ℂ) * ω)) *
        (-1 / ((chiralScalePlus ħ c d : ℂ) * ω)) =
        1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ) * ω ^ 2) := by
      field_simp [hp, hm, hω]
    rw [c1, c2, c3, c4, nacHamiltonianPlus_star_minus_eq]
    module
  rw [h1, nacHamiltonianPlus_mul_minus]
  unfold nacHamiltonianPlus nacHamiltonianMinus
  simp only [smul_add, smul_sub, smul_smul]
  have s13 :
      -((1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2)) -
        (1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) =
      Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
        (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)) := by
    field_simp [hp, hm, hω]
    ring
  have s14 :
      -((1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2)) +
        (1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) =
      -(Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
        (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) := by
    field_simp [hp, hm, hω]
    ring
  have s1234 :
      (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ) * ω ^ 2)) * ω ^ 2 =
      1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)) := by
    field_simp [hp, hm, hω]
  rw [s1234]
  calc
    _ = (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
          (-((1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2)) -
            (1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2)) •
            (theta1 * theta3 + theta2 * theta4) +
          (-((1 / (2 * (chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2)) +
            (1 / (2 * (chiralScaleMinus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2)) •
            (theta1 * theta4 + theta2 * theta3) +
          (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
            (theta1 * theta2 * theta3 * theta4) := by module
    _ = _ := by
      rw [s13, s14, neg_smul, ← sub_eq_add_neg]
      module

/-- Explicit Grassmann monomial expansion of `W_{+-}`. -/
theorem totalWigner_pm_eq {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    totalWigner true false ħ c d ω =
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3 + theta2 * theta4) -
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta4 + theta2 * theta3) -
        (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta2 * theta3 * theta4) := by
  have hp : (chiralScalePlus ħ c d : ℂ) ≠ 0 := chiralScalePlus_ne_zero_c hc hd
  have hm : (chiralScaleMinus ħ c d : ℂ) ≠ 0 := chiralScaleMinus_ne_zero_c hc hd
  have h1 : totalWigner true true ħ c d ω + totalWigner true false ħ c d ω =
      chiralWigner true true ħ c d ω := by
    unfold totalWigner
    rw [← map_add, chiralWigner_sum_eq_one, nacStar_one]
  rw [eq_sub_of_add_eq' h1, totalWigner_pp_eq hc hd hω]
  unfold chiralWigner nacHamiltonianPlus
  simp only [↓reduceIte, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
  have s13 :
      (1 / ((chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) -
        -(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) =
      Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
        (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)) := by
    field_simp [hp, hm, hω]
    ring
  have s14 :
      (1 / ((chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) -
        Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)) =
      -(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
        (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) := by
    field_simp [hp, hm, hω]
    ring
  calc
    _ = (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
          ((1 / ((chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) -
            -(Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
              (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ)))) •
            (theta1 * theta3 + theta2 * theta4) +
          ((1 / ((chiralScalePlus ħ c d : ℂ) * ω)) * -(Complex.I * ω / 2) -
            Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
              (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
            (theta1 * theta4 + theta2 * theta3) -
          (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
            (theta1 * theta2 * theta3 * theta4) := by module
    _ = _ := by
      rw [s13, s14, neg_smul, ← sub_eq_add_neg]
      module

/-- Explicit Grassmann monomial expansion of `W_{-+}`. -/
theorem totalWigner_mp_eq {ħ c d : ℝ} (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) :
    totalWigner false true ħ c d ω =
      (1 / 4 : ℂ) • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) -
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) - (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta3 + theta2 * theta4) +
        (Complex.I * ((chiralScalePlus ħ c d : ℂ) + (chiralScaleMinus ħ c d : ℂ)) /
          (4 * (chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta4 + theta2 * theta3) -
        (1 / ((chiralScalePlus ħ c d : ℂ) * (chiralScaleMinus ħ c d : ℂ))) •
          (theta1 * theta2 * theta3 * theta4) := by
  have hsum := totalWigner_sum_eq_one ħ c d ω
  have hmp : totalWigner false true ħ c d ω =
      1 - totalWigner true true ħ c d ω - totalWigner true false ħ c d ω -
        totalWigner false false ħ c d ω := by
    rw [← hsum]
    abel
  rw [hmp, totalWigner_pp_eq hc hd hω, totalWigner_pm_eq hc hd hω,
    totalWigner_mm_eq hc hd hω]
  module

/-! ### 2. 4D Hodge dual and full Berezin trace (Eq. (40)) -/

/-- Scalar augmentation extractor on `ExteriorAlgebra ℂ (Fin 4 → ℂ)`. -/
noncomputable def coeff0 : ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
  (Superalgebra.exteriorAugmentation ℂ (Fin 4 → ℂ)).toLinearMap

/-- Definitional unfolding of `coeff0`. -/
theorem coeff0_def :
    coeff0 = (Superalgebra.exteriorAugmentation ℂ (Fin 4 → ℂ)).toLinearMap := rfl

/-- Single-index Berezin coefficient extractor `(F ↦ aug(→∂_{θ_i} F))`. -/
noncomputable def coeff1 (i : Fin 4) : ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
  coeff0.comp (grassmannLeftDeriv ℂ i)

/-- Definitional unfolding of `coeff1 i`. -/
theorem coeff1_def (i : Fin 4) :
    coeff1 i = coeff0.comp (grassmannLeftDeriv ℂ i) := rfl

/-- Two-index Berezin coefficient extractor `(F ↦ aug(→∂_{θ_j} →∂_{θ_i} F))` extracting the
coefficient of `θ_i θ_j`. -/
noncomputable def coeff2 (i j : Fin 4) : ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
  coeff0.comp ((grassmannLeftDeriv ℂ j).comp (grassmannLeftDeriv ℂ i))

/-- Definitional unfolding of `coeff2 i j`. -/
theorem coeff2_def (i j : Fin 4) :
    coeff2 i j = coeff0.comp ((grassmannLeftDeriv ℂ j).comp (grassmannLeftDeriv ℂ i)) := rfl

/-- Three-index Berezin coefficient extractor extracting the coefficient of `θ_i θ_j θ_k`. -/
noncomputable def coeff3 (i j k : Fin 4) : ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
  coeff0.comp ((grassmannLeftDeriv ℂ k).comp
    ((grassmannLeftDeriv ℂ j).comp (grassmannLeftDeriv ℂ i)))

/-- Definitional unfolding of `coeff3 i j k`. -/
theorem coeff3_def (i j k : Fin 4) :
    coeff3 i j k = coeff0.comp ((grassmannLeftDeriv ℂ k).comp
      ((grassmannLeftDeriv ℂ j).comp (grassmannLeftDeriv ℂ i))) := rfl

/-- Four-index Berezin coefficient extractor extracting the top coefficient of `θ₁ θ₂ θ₃ θ₄`. -/
noncomputable def coeff4 : ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
  coeff0.comp ((grassmannLeftDeriv ℂ 3).comp ((grassmannLeftDeriv ℂ 2).comp
    ((grassmannLeftDeriv ℂ 1).comp (grassmannLeftDeriv ℂ 0))))

/-- Definitional unfolding of `coeff4`. -/
theorem coeff4_def :
    coeff4 = coeff0.comp ((grassmannLeftDeriv ℂ 3).comp ((grassmannLeftDeriv ℂ 2).comp
      ((grassmannLeftDeriv ℂ 1).comp (grassmannLeftDeriv ℂ 0)))) := rfl

/-- 4-dimensional Euclidean Hodge star operator `⋆` on `ExteriorAlgebra ℂ (Fin 4 → ℂ)` mapping
each Grassmann basis monomial `θ_{i₁}⋯θ_{i_r}` to
`(1/(4-r)!) ε^{i_{r+1}⋯i_4}_{i_1⋯i_r} θ_{i_{r+1}}⋯θ_{i_4}` (lines 529–534). -/
noncomputable def hodgeStar4 :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  coeff0.smulRight (theta1 * theta2 * theta3 * theta4) +
  (coeff1 0).smulRight (theta2 * theta3 * theta4) -
  (coeff1 1).smulRight (theta1 * theta3 * theta4) +
  (coeff1 2).smulRight (theta1 * theta2 * theta4) -
  (coeff1 3).smulRight (theta1 * theta2 * theta3) +
  (coeff2 0 1).smulRight (theta3 * theta4) -
  (coeff2 0 2).smulRight (theta2 * theta4) +
  (coeff2 0 3).smulRight (theta2 * theta3) +
  (coeff2 1 2).smulRight (theta1 * theta4) -
  (coeff2 1 3).smulRight (theta1 * theta3) +
  (coeff2 2 3).smulRight (theta1 * theta2) +
  (coeff3 0 1 2).smulRight theta4 -
  (coeff3 0 1 3).smulRight theta3 +
  (coeff3 0 2 3).smulRight theta2 -
  (coeff3 1 2 3).smulRight theta1 +
  coeff4.smulRight (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ))

/-- Definitional unfolding of `hodgeStar4`. -/
theorem hodgeStar4_def :
    hodgeStar4 =
      coeff0.smulRight (theta1 * theta2 * theta3 * theta4) +
      (coeff1 0).smulRight (theta2 * theta3 * theta4) -
      (coeff1 1).smulRight (theta1 * theta3 * theta4) +
      (coeff1 2).smulRight (theta1 * theta2 * theta4) -
      (coeff1 3).smulRight (theta1 * theta2 * theta3) +
      (coeff2 0 1).smulRight (theta3 * theta4) -
      (coeff2 0 2).smulRight (theta2 * theta4) +
      (coeff2 0 3).smulRight (theta2 * theta3) +
      (coeff2 1 2).smulRight (theta1 * theta4) -
      (coeff2 1 3).smulRight (theta1 * theta3) +
      (coeff2 2 3).smulRight (theta1 * theta2) +
      (coeff3 0 1 2).smulRight theta4 -
      (coeff3 0 1 3).smulRight theta3 +
      (coeff3 0 2 3).smulRight theta2 -
      (coeff3 1 2 3).smulRight theta1 +
      coeff4.smulRight (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) := rfl

/-- Single-variable Berezin integration `∫ dθ_i F` with convention `∫ dθ_i θ_j = ħ δ_{ij}`
(line 535). -/
noncomputable def berezinInt1 (ħ : ℂ) (i : Fin 4) :
    ExteriorAlgebra ℂ (Fin 4 → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (Fin 4 → ℂ) :=
  ħ • grassmannLeftDeriv ℂ i

/-- Definitional unfolding of `berezinInt1 ħ i`. -/
theorem berezinInt1_def (ħ : ℂ) (i : Fin 4) :
    berezinInt1 ħ i = ħ • grassmannLeftDeriv ℂ i := rfl

@[simp]
lemma berezinInt1_gen (ħ : ℂ) (i j : Fin 4) :
    berezinInt1 ħ i (grassmannGen ℂ j) =
      if i = j then algebraMap ℂ (ExteriorAlgebra ℂ (Fin 4 → ℂ)) ħ else 0 := by
  rw [berezinInt1, LinearMap.smul_apply, grassmannLeftDeriv_fin4_gen]
  by_cases h : i = j
  · subst h; simp [Algebra.algebraMap_eq_smul_one]
  · simp [h]

/-- Full 4D phase-space Berezin trace `Tr(F) = (4 / ħ^4) ∫ dθ_4 dθ_3 dθ_2 dθ_1 (⋆ F)`
(Eq. (40), line 527). -/
noncomputable def nacTrace4 (ħ : ℂ) (F : ExteriorAlgebra ℂ (Fin 4 → ℂ)) : ℂ :=
  (4 / ħ ^ 4) *
    coeff0 (berezinInt1 ħ 3 (berezinInt1 ħ 2 (berezinInt1 ħ 1 (berezinInt1 ħ 0 (hodgeStar4 F)))))

private lemma coeff0_gen (i : Fin 4) : coeff0 (grassmannGen ℂ i) = 0 := by
  simp [coeff0, grassmannGen_def]

private lemma coeff0_mul (x y : ExteriorAlgebra ℂ (Fin 4 → ℂ)) :
    coeff0 (x * y) = coeff0 x * coeff0 y :=
  map_mul (Superalgebra.exteriorAugmentation ℂ (Fin 4 → ℂ)) x y

private lemma coeff0_one : coeff0 1 = 1 :=
  map_one (Superalgebra.exteriorAugmentation ℂ (Fin 4 → ℂ))

private lemma berezinInt4_basis (ħ : ℂ) :
    let I4 := coeff0.comp ((berezinInt1 ħ 3).comp ((berezinInt1 ħ 2).comp
      ((berezinInt1 ħ 1).comp (berezinInt1 ħ 0))))
    I4 1 = 0 ∧
    (∀ i : Fin 4, I4 (grassmannGen ℂ i) = 0) ∧
    (∀ i j : Fin 4, I4 (grassmannGen ℂ i * grassmannGen ℂ j) = 0) ∧
    (∀ i j k : Fin 4, I4 (grassmannGen ℂ i * grassmannGen ℂ j * grassmannGen ℂ k) = 0) ∧
    I4 (theta1 * theta2 * theta3 * theta4) = ħ ^ 4 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [LinearMap.comp_apply, berezinInt1, LinearMap.smul_apply,
      grassmannLeftDeriv_fin4_one, map_zero, smul_zero]
  · intro i
    simp only [LinearMap.comp_apply, berezinInt1, LinearMap.smul_apply, map_smul,
      grassmannLeftDeriv_fin4_gen, grassmannLeftDeriv_fin4_one, map_zero, smul_zero]
  · intro i j
    simp only [LinearMap.comp_apply, berezinInt1, LinearMap.smul_apply, map_smul,
      grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen, grassmannLeftDeriv_fin4_one,
      map_sub, map_zero, smul_zero, zero_sub, neg_zero, mul_zero]
  · intro i j k
    simp only [LinearMap.comp_apply, berezinInt1, LinearMap.smul_apply, map_smul, mul_assoc,
      grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen, grassmannLeftDeriv_fin4_one,
      map_sub, map_zero, smul_zero, mul_zero, sub_self]
  · have d0 : berezinInt1 ħ 0 (theta1 * theta2 * theta3 * theta4) =
        ħ • (theta2 * theta3 * theta4) := by
      simp only [berezinInt1, LinearMap.smul_apply, theta1_def, theta2_def, theta3_def, theta4_def,
        mul_assoc, grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen,
        Fin.reduceEq, ↓reduceIte, one_smul, zero_smul, mul_zero, sub_self, sub_zero]
    have d1 : berezinInt1 ħ 1 (theta2 * theta3 * theta4) =
        ħ • (theta3 * theta4) := by
      simp only [berezinInt1, LinearMap.smul_apply, theta2_def, theta3_def, theta4_def, mul_assoc,
        grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen,
        Fin.reduceEq, ↓reduceIte, one_smul, zero_smul, mul_zero, sub_self, sub_zero]
    have d2 : berezinInt1 ħ 2 (theta3 * theta4) =
        ħ • theta4 := by
      simp only [berezinInt1, LinearMap.smul_apply, theta3_def, theta4_def,
        grassmannLeftDeriv_fin4_mul_gen, grassmannLeftDeriv_fin4_gen,
        Fin.reduceEq, ↓reduceIte, one_smul, zero_smul, mul_zero, sub_zero]
    have d3 : berezinInt1 ħ 3 theta4 =
        ħ • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) := by
      simp only [berezinInt1, LinearMap.smul_apply, theta4_def,
        grassmannLeftDeriv_fin4_gen, ↓reduceIte, one_smul]
    simp only [LinearMap.comp_apply, d0, d1, d2, d3, map_smul, coeff0_one, smul_eq_mul]
    ring

/-- Every total Wigner state `W_{ij}` has unit Berezin trace `Tr(W_{ij}) = 1` (Eq. (40)). -/
theorem nacTrace4_totalWigner {ħ c d : ℝ} (hħ : ħ ≠ 0) (hc : |c| < ħ) (hd : |d| < ħ)
    {ω : ℂ} (hω : ω ≠ 0) (i j : Bool) :
    nacTrace4 (ħ : ℂ) (totalWigner i j ħ c d ω) = 1 := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  obtain ⟨hI0, hI1, hI2, hI3, hI4⟩ := berezinInt4_basis (ħ : ℂ)
  have h_eval : ∀ (a0 a13 a24 a14 a23 a1234 : ℂ),
      nacTrace4 (ħ : ℂ)
        (a0 • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
         a13 • (theta1 * theta3) + a24 • (theta2 * theta4) +
         a14 • (theta1 * theta4) + a23 • (theta2 * theta3) +
         a1234 • (theta1 * theta2 * theta3 * theta4)) = 4 * a0 := by
    intro a0 a13 a24 a14 a23 a1234
    set x := a0 • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
      a13 • (theta1 * theta3) + a24 • (theta2 * theta4) +
      a14 • (theta1 * theta4) + a23 • (theta2 * theta3) +
      a1234 • (theta1 * theta2 * theta3 * theta4)
    have hcx : coeff0 x = a0 := by
      simp [x, theta1_def, theta2_def, theta3_def, theta4_def, coeff0_mul, coeff0_gen, coeff0_one]
    have htr :
        coeff0 (berezinInt1 (ħ : ℂ) 3 (berezinInt1 (ħ : ℂ) 2
          (berezinInt1 (ħ : ℂ) 1 (berezinInt1 (ħ : ℂ) 0 (hodgeStar4 x))))) =
        a0 * (ħ : ℂ) ^ 4 := by
      unfold hodgeStar4
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
        map_add, map_sub, map_smul, smul_eq_mul]
      have h1_0 : coeff0 (berezinInt1 (ħ : ℂ) 3 (berezinInt1 (ħ : ℂ) 2
          (berezinInt1 (ħ : ℂ) 1 (berezinInt1 (ħ : ℂ) 0 (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)))))) =
          0 := hI0
      have hgen : ∀ k : Fin 4,
          coeff0 (berezinInt1 (ħ : ℂ) 3 (berezinInt1 (ħ : ℂ) 2
            (berezinInt1 (ħ : ℂ) 1 (berezinInt1 (ħ : ℂ) 0 (grassmannGen ℂ k))))) = 0 := hI1
      have hmul2 : ∀ k l : Fin 4,
          coeff0 (berezinInt1 (ħ : ℂ) 3 (berezinInt1 (ħ : ℂ) 2
            (berezinInt1 (ħ : ℂ) 1 (berezinInt1 (ħ : ℂ) 0
              (grassmannGen ℂ k * grassmannGen ℂ l))))) = 0 := hI2
      have hmul3 : ∀ k l m : Fin 4,
          coeff0 (berezinInt1 (ħ : ℂ) 3 (berezinInt1 (ħ : ℂ) 2
            (berezinInt1 (ħ : ℂ) 1 (berezinInt1 (ħ : ℂ) 0
              (grassmannGen ℂ k * grassmannGen ℂ l * grassmannGen ℂ m))))) = 0 := hI3
      have hmul4 : coeff0 (berezinInt1 (ħ : ℂ) 3 (berezinInt1 (ħ : ℂ) 2
          (berezinInt1 (ħ : ℂ) 1 (berezinInt1 (ħ : ℂ) 0
            (theta1 * theta2 * theta3 * theta4))))) = (ħ : ℂ) ^ 4 := hI4
      rw [hmul4]
      simp only [theta1_def, theta2_def, theta3_def, theta4_def]
      rw [h1_0, hgen, hgen, hgen, hgen,
        hmul2, hmul2, hmul2, hmul2, hmul2, hmul2,
        hmul3, hmul3, hmul3, hmul3, hcx]
      ring
    rw [nacTrace4, htr]
    field_simp [hħc]
  have h_eval_pair : ∀ (a0 a b c4 : ℂ),
      nacTrace4 (ħ : ℂ)
        (a0 • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
         a • (theta1 * theta3 + theta2 * theta4) +
         b • (theta1 * theta4 + theta2 * theta3) +
         c4 • (theta1 * theta2 * theta3 * theta4)) = 4 * a0 := by
    intro a0 a b c4
    have hrw :
        a0 • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
          a • (theta1 * theta3 + theta2 * theta4) +
          b • (theta1 * theta4 + theta2 * theta3) +
          c4 • (theta1 * theta2 * theta3 * theta4) =
        a0 • (1 : ExteriorAlgebra ℂ (Fin 4 → ℂ)) +
          a • (theta1 * theta3) + a • (theta2 * theta4) +
          b • (theta1 * theta4) + b • (theta2 * theta3) +
          c4 • (theta1 * theta2 * theta3 * theta4) := by module
    rw [hrw, h_eval]
  cases i <;> cases j
  · rw [totalWigner_mm_eq hc hd hω, sub_eq_add_neg, ← neg_smul, h_eval_pair]
    norm_num
  · rw [totalWigner_mp_eq hc hd hω, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul,
      h_eval_pair]
    norm_num
  · rw [totalWigner_pm_eq hc hd hω, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul,
      h_eval_pair]
    norm_num
  · rw [totalWigner_pp_eq hc hd hω, sub_eq_add_neg, ← neg_smul, h_eval_pair]
    norm_num

end TwoOscillatorWignerStates

end Papers.arxiv_2603_23411
