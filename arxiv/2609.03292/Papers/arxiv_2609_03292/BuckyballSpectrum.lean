module

/- Source paper attribution (adapted work):
   Adapted from: George Henderson-Walshe (G. Henderson-Walshe), "The Buckyball Spectrum",
   arXiv:2609.03292v1 (2026-09-03), https://arxiv.org/abs/2609.03292v1.
   Copyright (c) 2026 George Henderson-Walshe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2609_03292.A5Characters
public import Papers.arxiv_2609_03292.BuckyballCharpolys
public import Papers.arxiv_2609_03292.Defs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Full Buckminsterfullerene Spectrum and Exact Ground State Energy

This module formalizes the complete real eigenvalue spectrum of Buckminsterfullerene (`C₆₀`) at
`α = 0, β = -1, γ = -1` (and of its adjacency matrix `M`), together with the exact closed-form
ground state energy and its `-93.16` numerical bracket from George Henderson-Walshe, *The Buckyball
Spectrum* (`arXiv:2609.03292`, `buckyball_collated.tex`, Section 6,
lines 330–341). All proofs use only standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_03292`:

- **Real Hückel matrix `H` and adjacency matrix `M`**: `buckyNegHuckelMatrix`,
  `buckyNegHuckelMatrix_def`, `buckyNegHuckelMatrix_eq_huckelMatrix`,
  `buckyNegHuckelMatrix_eq_neg_adjMatrix`, `buckyGraph_adjMatrix_eq_twoBondHuckelMatrix`,
  `isHermitian_buckyNegHuckelMatrix`, `isHermitian_buckyGraph_adjMatrix`.
- **Exact orbital energy levels and multisets**: `buckyEvalYNeg`, `buckyEvalYPos`,
  `buckyEvalYZero`, `buckyEvalZNeg`, `buckyEvalZPos`, `buckyEvalZZero`, `buckyEvalsU`,
  `buckyEvalsY`, `buckyEvalsZ`, `buckyEvalsV`, `buckyEvalsW`, `buckyHuckelEvals`,
  `buckyAdjEvals`, `card_buckyHuckelEvals`, `card_buckyAdjEvals`.
- **Linear-factor decompositions of the 5 irrep characteristic polynomials at `r = 1`**:
  `charpoly_buckyRepEnd_U_one`, `charpoly_buckyRepEnd_Y_one`, `charpoly_buckyRepEnd_Z_one`,
  `charpoly_buckyRepEnd_V_one`, `charpoly_buckyRepEnd_W_one`.
- **Full `60`-vertex real characteristic polynomial, roots, and Hermitian eigenvalues**:
  `charpoly_buckyGraph_adjMatrix`, `charpoly_buckyNegHuckelMatrix`,
  `roots_charpoly_buckyGraph_adjMatrix`, `roots_charpoly_buckyNegHuckelMatrix`,
  `eigenvalues_buckyGraph_adjMatrix`, `eigenvalues_buckyNegHuckelMatrix`.
- **Signs, exact ground state energy, and `-93.16` numerical bounds**:
  `buckyHuckelEvals_filter_neg`, `card_buckyHuckelEvals_filter_neg`,
  `card_buckyHuckelEvals_filter_pos`, `groundStateEnergy_buckyHuckelEvals_exact`,
  `groundStateEnergy_buckyball_exact`, `groundStateEnergy_buckyball_eigenvalues_exact`,
  `groundStateEnergy_buckyball_bounds`, `groundStateEnergy_buckyball_approx`,
  `groundStateEnergy_buckyball_eigenvalues_bounds`,
  `groundStateEnergy_buckyball_eigenvalues_approx`.

## Source correspondence

Corresponds to `buckyball_collated.tex`, Section 6 (`lines 330–341`):
- Lines 330–338 (exact roots of `f_U, f_Y, f_Z, f_V, f_W` at `r = 1`):
  `charpoly_buckyRepEnd_{U,Y,Z,V,W}_one`, `charpoly_buckyGraph_adjMatrix`,
  `charpoly_buckyNegHuckelMatrix`, `roots_charpoly_buckyNegHuckelMatrix`,
  `eigenvalues_buckyNegHuckelMatrix`.
- Line 340 (ground state energy `-93.16` at `α = 0, β = -1, γ = -1`):
  `groundStateEnergy_buckyball_exact`, `groundStateEnergy_buckyball_eigenvalues_exact`,
  `groundStateEnergy_buckyball_bounds`, `groundStateEnergy_buckyball_approx`.

## Formalization Notes

None (the `f_Y`/`f_Z` label swap in lines 334–335 leaves the combined spectrum and ground state
energy invariant; it is documented and disproved in `BuckyballCharpolys.lean`).
-/

public section

namespace Papers.arxiv_2609_03292

open Matrix Polynomial
open scoped BigOperators Polynomial

/-! ### 1. Real Buckminsterfullerene Hückel Matrix (`α = 0, β = -1, γ = -1`) -/

section RealMatrices

/-- The real `60 × 60` Hückel Hamiltonian of Buckminsterfullerene at `α = 0, β = -1, γ = -1`. -/
def buckyNegHuckelMatrix :
    Matrix (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5)) ℝ :=
  twoBondHuckelMatrix (0 : ℝ) (-1) (-1) buckySingleGraph buckyDoubleGraph

/-- Definitional expansion of `buckyNegHuckelMatrix`. -/
theorem buckyNegHuckelMatrix_def :
    buckyNegHuckelMatrix =
      twoBondHuckelMatrix (0 : ℝ) (-1) (-1) buckySingleGraph buckyDoubleGraph := by
  rfl

/-- At `β = γ = -1`, `buckyNegHuckelMatrix` equals the single-graph Hückel matrix of
`buckyGraph`. -/
theorem buckyNegHuckelMatrix_eq_huckelMatrix :
    buckyNegHuckelMatrix = huckelMatrix (0 : ℝ) (-1) buckyGraph := by
  ext i j
  rw [buckyNegHuckelMatrix_def, twoBondHuckelMatrix_apply, huckelMatrix_apply]
  have hiff : buckyGraph.Adj i j ↔ buckySingleGraph.Adj i j ∨ buckyDoubleGraph.Adj i j := by
    rw [← buckySingleGraph_sup_buckyDoubleGraph, SimpleGraph.sup_adj]
  by_cases h₁ : buckySingleGraph.Adj i j <;> by_cases h₂ : buckyDoubleGraph.Adj i j
  · exact absurd ⟨h₁, h₂⟩ (buckySingleGraph_buckyDoubleGraph_disjoint i j)
  · simp only [hiff, h₁, h₂, true_or, ↓reduceIte, add_zero]
  · simp only [hiff, h₁, h₂, or_true, ↓reduceIte, add_zero]
  · simp only [hiff, h₁, h₂, or_self, ↓reduceIte, add_zero]

/-- At `α = 0, β = -1, γ = -1`, `buckyNegHuckelMatrix` is the negation of the adjacency matrix of
`buckyGraph`. -/
theorem buckyNegHuckelMatrix_eq_neg_adjMatrix :
    buckyNegHuckelMatrix = -(buckyGraph.adjMatrix ℝ) := by
  rw [buckyNegHuckelMatrix_eq_huckelMatrix, huckelMatrix_def]
  simp

/-- The adjacency matrix of `buckyGraph` equals the two-bond Hückel matrix at `α = 0, β = 1,
γ = 1`. -/
theorem buckyGraph_adjMatrix_eq_twoBondHuckelMatrix :
    buckyGraph.adjMatrix ℝ = twoBondHuckelMatrix (0 : ℝ) 1 1 buckySingleGraph buckyDoubleGraph := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply, twoBondHuckelMatrix_apply]
  have hiff : buckyGraph.Adj i j ↔ buckySingleGraph.Adj i j ∨ buckyDoubleGraph.Adj i j := by
    rw [← buckySingleGraph_sup_buckyDoubleGraph, SimpleGraph.sup_adj]
  by_cases h₁ : buckySingleGraph.Adj i j <;> by_cases h₂ : buckyDoubleGraph.Adj i j
  · exact absurd ⟨h₁, h₂⟩ (buckySingleGraph_buckyDoubleGraph_disjoint i j)
  · simp only [hiff, h₁, h₂, true_or, ↓reduceIte, ite_self, zero_add, add_zero]
  · simp only [hiff, h₁, h₂, or_true, ↓reduceIte, ite_self, zero_add, add_zero]
  · simp only [hiff, h₁, h₂, or_self, ↓reduceIte, ite_self, add_zero]

/-- The real Buckminsterfullerene Hückel matrix `buckyNegHuckelMatrix` is Hermitian (symmetric). -/
theorem isHermitian_buckyNegHuckelMatrix : buckyNegHuckelMatrix.IsHermitian := by
  rw [buckyNegHuckelMatrix_def]
  exact isHermitian_twoBondHuckelMatrix 0 (-1) (-1) buckySingleGraph buckyDoubleGraph

/-- The real adjacency matrix of `buckyGraph` is Hermitian (symmetric). -/
theorem isHermitian_buckyGraph_adjMatrix : (buckyGraph.adjMatrix ℝ).IsHermitian := by
  rw [buckyGraph_adjMatrix_eq_twoBondHuckelMatrix]
  exact isHermitian_twoBondHuckelMatrix 0 1 1 buckySingleGraph buckyDoubleGraph

end RealMatrices

/-! ### 2. Exact Real Eigenvalues and Multiplicities -/

section ExactEigenvalues

/-- The negative orbital energy `(-3 - √5 - √(38 - 2√5)) / 4` of the `Y` irrep
(multiplicity `3`). -/
noncomputable def buckyEvalYNeg : ℝ :=
  (-3 - Real.sqrt 5 - Real.sqrt (38 - 2 * Real.sqrt 5)) / 4

/-- Definitional expansion of `buckyEvalYNeg`. -/
theorem buckyEvalYNeg_def :
    buckyEvalYNeg = (-3 - Real.sqrt 5 - Real.sqrt (38 - 2 * Real.sqrt 5)) / 4 := by
  rfl

/-- The smaller positive orbital energy `(-3 - √5 + √(38 - 2√5)) / 4` of the `Y` irrep
(multiplicity `3`). -/
noncomputable def buckyEvalYPos : ℝ :=
  (-3 - Real.sqrt 5 + Real.sqrt (38 - 2 * Real.sqrt 5)) / 4

/-- Definitional expansion of `buckyEvalYPos`. -/
theorem buckyEvalYPos_def :
    buckyEvalYPos = (-3 - Real.sqrt 5 + Real.sqrt (38 - 2 * Real.sqrt 5)) / 4 := by
  rfl

/-- The positive orbital energy `(3 - √5) / 2` of the `Y` irrep (multiplicity `3`). -/
noncomputable def buckyEvalYZero : ℝ :=
  (3 - Real.sqrt 5) / 2

/-- Definitional expansion of `buckyEvalYZero`. -/
theorem buckyEvalYZero_def : buckyEvalYZero = (3 - Real.sqrt 5) / 2 := by
  rfl

/-- The negative orbital energy `(-3 + √5 - √(38 + 2√5)) / 4` of the `Z` irrep
(multiplicity `3`). -/
noncomputable def buckyEvalZNeg : ℝ :=
  (-3 + Real.sqrt 5 - Real.sqrt (38 + 2 * Real.sqrt 5)) / 4

/-- Definitional expansion of `buckyEvalZNeg`. -/
theorem buckyEvalZNeg_def :
    buckyEvalZNeg = (-3 + Real.sqrt 5 - Real.sqrt (38 + 2 * Real.sqrt 5)) / 4 := by
  rfl

/-- The smaller positive orbital energy `(-3 + √5 + √(38 + 2√5)) / 4` of the `Z` irrep
(multiplicity `3`). -/
noncomputable def buckyEvalZPos : ℝ :=
  (-3 + Real.sqrt 5 + Real.sqrt (38 + 2 * Real.sqrt 5)) / 4

/-- Definitional expansion of `buckyEvalZPos`. -/
theorem buckyEvalZPos_def :
    buckyEvalZPos = (-3 + Real.sqrt 5 + Real.sqrt (38 + 2 * Real.sqrt 5)) / 4 := by
  rfl

/-- The larger positive orbital energy `(3 + √5) / 2` of the `Z` irrep (multiplicity `3`). -/
noncomputable def buckyEvalZZero : ℝ :=
  (3 + Real.sqrt 5) / 2

/-- Definitional expansion of `buckyEvalZZero`. -/
theorem buckyEvalZZero_def : buckyEvalZZero = (3 + Real.sqrt 5) / 2 := by
  rfl

/-- Eigenvalue multiset of the `1`-dimensional `U` block of `buckyNegHuckelMatrix`. -/
def buckyEvalsU : Multiset ℝ :=
  {-3}

/-- Definitional expansion of `buckyEvalsU`. -/
theorem buckyEvalsU_def : buckyEvalsU = {-3} := by rfl

/-- Eigenvalue multiset of the `3`-dimensional `Y` block of `buckyNegHuckelMatrix`. -/
noncomputable def buckyEvalsY : Multiset ℝ :=
  {buckyEvalYNeg, buckyEvalYPos, buckyEvalYZero}

/-- Definitional expansion of `buckyEvalsY`. -/
theorem buckyEvalsY_def : buckyEvalsY = {buckyEvalYNeg, buckyEvalYPos, buckyEvalYZero} := by rfl

/-- Eigenvalue multiset of the `3`-dimensional `Z` block of `buckyNegHuckelMatrix`. -/
noncomputable def buckyEvalsZ : Multiset ℝ :=
  {buckyEvalZNeg, buckyEvalZPos, buckyEvalZZero}

/-- Definitional expansion of `buckyEvalsZ`. -/
theorem buckyEvalsZ_def : buckyEvalsZ = {buckyEvalZNeg, buckyEvalZPos, buckyEvalZZero} := by rfl

/-- Eigenvalue multiset of the `4`-dimensional `V` block of `buckyNegHuckelMatrix`. -/
noncomputable def buckyEvalsV : Multiset ℝ :=
  {(1 - Real.sqrt 17) / 2, -1, 2, (1 + Real.sqrt 17) / 2}

/-- Definitional expansion of `buckyEvalsV`. -/
theorem buckyEvalsV_def :
    buckyEvalsV = {(1 - Real.sqrt 17) / 2, -1, 2, (1 + Real.sqrt 17) / 2} := by
  rfl

/-- Eigenvalue multiset of the `5`-dimensional `W` block of `buckyNegHuckelMatrix`. -/
noncomputable def buckyEvalsW : Multiset ℝ :=
  {(-1 - Real.sqrt 13) / 2, -1, (1 - Real.sqrt 5) / 2, (-1 + Real.sqrt 13) / 2,
    (1 + Real.sqrt 5) / 2}

/-- Definitional expansion of `buckyEvalsW`. -/
theorem buckyEvalsW_def :
    buckyEvalsW =
      {(-1 - Real.sqrt 13) / 2, -1, (1 - Real.sqrt 5) / 2, (-1 + Real.sqrt 13) / 2,
        (1 + Real.sqrt 5) / 2} := by
  rfl

/-- The exact `60`-element eigenvalue multiset of `buckyNegHuckelMatrix` (`α = 0, β = -1, γ = -1`),
assembled from the five `A₅` irreducible representations with multiplicities `1, 4, 5, 3, 3`. -/
noncomputable def buckyHuckelEvals : Multiset ℝ :=
  1 • buckyEvalsU + 4 • buckyEvalsV + 5 • buckyEvalsW + 3 • buckyEvalsY + 3 • buckyEvalsZ

/-- Definitional expansion of `buckyHuckelEvals`. -/
theorem buckyHuckelEvals_def :
    buckyHuckelEvals =
      1 • buckyEvalsU + 4 • buckyEvalsV + 5 • buckyEvalsW + 3 • buckyEvalsY + 3 • buckyEvalsZ := by
  rfl

/-- The exact `60`-element eigenvalue multiset of the Buckminsterfullerene adjacency matrix
`buckyGraph.adjMatrix ℝ`, obtained by negating `buckyHuckelEvals`. -/
noncomputable def buckyAdjEvals : Multiset ℝ :=
  buckyHuckelEvals.map (- ·)

/-- Definitional expansion of `buckyAdjEvals`. -/
theorem buckyAdjEvals_def : buckyAdjEvals = buckyHuckelEvals.map (- ·) := by rfl

/-- `buckyHuckelEvals` has cardinality `60 = 1·1 + 4·4 + 5·5 + 3·3 + 3·3`. -/
theorem card_buckyHuckelEvals : buckyHuckelEvals.card = 60 := by
  simp [buckyHuckelEvals_def, buckyEvalsU_def, buckyEvalsV_def, buckyEvalsW_def, buckyEvalsY_def,
    buckyEvalsZ_def]

/-- `buckyAdjEvals` has cardinality `60`. -/
theorem card_buckyAdjEvals : buckyAdjEvals.card = 60 := by
  rw [buckyAdjEvals_def, Multiset.card_map, card_buckyHuckelEvals]

end ExactEigenvalues

/-! ### 3. Linear-Factor Decompositions of the Irrep Characteristic Polynomials at `r = 1` -/

section IrrepLinearFactors

private lemma sqrt5_sq_real : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt13_sq_real : Real.sqrt 13 ^ 2 = 13 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt17_sq_real : Real.sqrt 17 ^ 2 = 17 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h1 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith [sqrt5_sq_real]

private lemma radicand38m_pos : 0 < 38 - 2 * Real.sqrt 5 := by
  linarith [sqrt5_lt_three]

private lemma radicand38p_pos : 0 < 38 + 2 * Real.sqrt 5 := by
  linarith [Real.sqrt_nonneg 5]

private lemma sqrt38m_sq_real : Real.sqrt (38 - 2 * Real.sqrt 5) ^ 2 = 38 - 2 * Real.sqrt 5 :=
  Real.sq_sqrt radicand38m_pos.le

private lemma sqrt38p_sq_real : Real.sqrt (38 + 2 * Real.sqrt 5) ^ 2 = 38 + 2 * Real.sqrt 5 :=
  Real.sq_sqrt radicand38p_pos.le

private lemma sqrt5_sq_c : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
  exact_mod_cast sqrt5_sq_real

private lemma sqrt13_sq_c : (Real.sqrt 13 : ℂ) ^ 2 = 13 := by
  exact_mod_cast sqrt13_sq_real

private lemma sqrt17_sq_c : (Real.sqrt 17 : ℂ) ^ 2 = 17 := by
  exact_mod_cast sqrt17_sq_real

private lemma sqrt38m_sq_c :
    (Real.sqrt (38 - 2 * Real.sqrt 5) : ℂ) ^ 2 = 38 - 2 * (Real.sqrt 5 : ℂ) := by
  exact_mod_cast sqrt38m_sq_real

private lemma sqrt38p_sq_c :
    (Real.sqrt (38 + 2 * Real.sqrt 5) : ℂ) ^ 2 = 38 + 2 * (Real.sqrt 5 : ℂ) := by
  exact_mod_cast sqrt38p_sq_real

/-- Linear factorization of the `U`-block characteristic polynomial at `r = 1`. -/
theorem charpoly_buckyRepEnd_U_one :
    (buckyRepEnd .U 0 1 1).charpoly =
      (buckyEvalsU.map fun lam : ℝ ↦ X - C ((-lam : ℝ) : ℂ)).prod := by
  rw [charpoly_buckyRepEnd_U, buckyEvalsU_def]
  apply Polynomial.funext; intro t
  simp only [eval_neg, eval_buckySignedPolyU, Multiset.map_singleton, Multiset.prod_singleton,
    eval_sub, eval_X, eval_C]
  push_cast
  ring

/-- Linear factorization of the `Y`-block characteristic polynomial at `r = 1`. -/
theorem charpoly_buckyRepEnd_Y_one :
    (buckyRepEnd .Y 0 1 1).charpoly =
      (buckyEvalsY.map fun lam : ℝ ↦ X - C ((-lam : ℝ) : ℂ)).prod := by
  rw [charpoly_buckyRepEnd_Y, buckySignedPolyY_factor, buckyEvalsY_def]
  apply Polynomial.funext; intro t
  simp only [buckyEvalYNeg_def, buckyEvalYPos_def, buckyEvalYZero_def,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, eval_neg, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  push_cast
  have hq :
      (t - -((-3 - (Real.sqrt 5 : ℂ) - (Real.sqrt (38 - 2 * Real.sqrt 5) : ℂ)) / 4)) *
        (t - -((-3 - (Real.sqrt 5 : ℂ) + (Real.sqrt (38 - 2 * Real.sqrt 5) : ℂ)) / 4)) =
      t ^ 2 - ((3 + (Real.sqrt 5 : ℂ)) / 2) * t - (3 - (Real.sqrt 5 : ℂ)) / 2 := by
    linear_combination (-1 / 16 : ℂ) * sqrt38m_sq_c + (1 / 16 : ℂ) * sqrt5_sq_c
  linear_combination -(t + (3 - (Real.sqrt 5 : ℂ)) / 2) * hq

/-- Linear factorization of the `Z`-block characteristic polynomial at `r = 1`. -/
theorem charpoly_buckyRepEnd_Z_one :
    (buckyRepEnd .Z 0 1 1).charpoly =
      (buckyEvalsZ.map fun lam : ℝ ↦ X - C ((-lam : ℝ) : ℂ)).prod := by
  rw [charpoly_buckyRepEnd_Z, buckySignedPolyZ_factor, buckyEvalsZ_def]
  apply Polynomial.funext; intro t
  simp only [buckyEvalZNeg_def, buckyEvalZPos_def, buckyEvalZZero_def,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, eval_neg, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  push_cast
  have hq :
      (t - -((-3 + (Real.sqrt 5 : ℂ) - (Real.sqrt (38 + 2 * Real.sqrt 5) : ℂ)) / 4)) *
        (t - -((-3 + (Real.sqrt 5 : ℂ) + (Real.sqrt (38 + 2 * Real.sqrt 5) : ℂ)) / 4)) =
      t ^ 2 - ((3 - (Real.sqrt 5 : ℂ)) / 2) * t - (3 + (Real.sqrt 5 : ℂ)) / 2 := by
    linear_combination (-1 / 16 : ℂ) * sqrt38p_sq_c + (1 / 16 : ℂ) * sqrt5_sq_c
  linear_combination -(t + (3 + (Real.sqrt 5 : ℂ)) / 2) * hq

/-- Linear factorization of the `V`-block characteristic polynomial at `r = 1`. -/
theorem charpoly_buckyRepEnd_V_one :
    (buckyRepEnd .V 0 1 1).charpoly =
      (buckyEvalsV.map fun lam : ℝ ↦ X - C ((-lam : ℝ) : ℂ)).prod := by
  rw [charpoly_buckyRepEnd_V, buckyEvalsV_def]
  apply Polynomial.funext; intro t
  simp only [eval_buckySignedPolyV, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, eval_mul, eval_sub,
    eval_X, eval_C]
  push_cast
  have hq :
      (t - -((1 - (Real.sqrt 17 : ℂ)) / 2)) * (t - -((1 + (Real.sqrt 17 : ℂ)) / 2)) =
        t ^ 2 + t - 4 := by
    linear_combination (-1 / 4 : ℂ) * sqrt17_sq_c
  linear_combination -((t - 1) * (t + 2)) * hq

/-- Linear factorization of the `W`-block characteristic polynomial at `r = 1`. -/
theorem charpoly_buckyRepEnd_W_one :
    (buckyRepEnd .W 0 1 1).charpoly =
      (buckyEvalsW.map fun lam : ℝ ↦ X - C ((-lam : ℝ) : ℂ)).prod := by
  rw [charpoly_buckyRepEnd_W, buckyEvalsW_def]
  apply Polynomial.funext; intro t
  simp only [eval_neg, eval_buckySignedPolyW, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, eval_mul, eval_sub,
    eval_X, eval_C]
  push_cast
  have hq1 :
      (t - -((-1 - (Real.sqrt 13 : ℂ)) / 2)) * (t - -((-1 + (Real.sqrt 13 : ℂ)) / 2)) =
        t ^ 2 - t - 3 := by
    linear_combination (-1 / 4 : ℂ) * sqrt13_sq_c
  have hq2 :
      (t - -((1 - (Real.sqrt 5 : ℂ)) / 2)) * (t - -((1 + (Real.sqrt 5 : ℂ)) / 2)) =
        t ^ 2 + t - 1 := by
    linear_combination (-1 / 4 : ℂ) * sqrt5_sq_c
  rw [show (t - -((-1 - (Real.sqrt 13 : ℂ)) / 2)) *
        ((t - -(-1 : ℂ)) *
          ((t - -((1 - (Real.sqrt 5 : ℂ)) / 2)) *
            ((t - -((-1 + (Real.sqrt 13 : ℂ)) / 2)) *
              (t - -((1 + (Real.sqrt 5 : ℂ)) / 2))))) =
      (t - 1) * ((t - -((-1 - (Real.sqrt 13 : ℂ)) / 2)) *
          (t - -((-1 + (Real.sqrt 13 : ℂ)) / 2))) *
        ((t - -((1 - (Real.sqrt 5 : ℂ)) / 2)) *
          (t - -((1 + (Real.sqrt 5 : ℂ)) / 2))) by ring, hq1, hq2]
  ring

end IrrepLinearFactors

/-! ### 4. Full 60-Vertex Characteristic Polynomial, Roots, and Hermitian Eigenvalues -/

section FullSpectrum

private lemma map_prod_X_sub_C_ofReal (s : Multiset ℝ) :
    ((s.map fun lam : ℝ ↦ (X - C lam : ℝ[X])).prod).map (algebraMap ℝ ℂ) =
      (s.map fun lam : ℝ ↦ (X - C (lam : ℂ) : ℂ[X])).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun lam _ ↦ ?_
  simp

private lemma comp_neg_X_prod_X_sub_C_neg (s : Multiset ℝ) :
    ((s.map fun lam : ℝ ↦ (X - C (-lam) : ℝ[X])).prod).comp (-X) =
      (-1 : ℝ[X]) ^ s.card * (s.map fun lam : ℝ ↦ (X - C lam : ℝ[X])).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Polynomial.mul_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, ih, pow_succ]
    have hlin : (-X - C (-a) : ℝ[X]) = (-1 : ℝ[X]) * (X - C a) := by
      simp only [map_neg]; ring
    rw [hlin]
    ring

/-- Full linear factorization of the characteristic polynomial of `buckyGraph.adjMatrix ℝ`. -/
theorem charpoly_buckyGraph_adjMatrix :
    (buckyGraph.adjMatrix ℝ).charpoly =
      (buckyAdjEvals.map fun mu : ℝ ↦ (X - C mu : ℝ[X])).prod := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [← Matrix.charpoly_map, buckyGraph_adjMatrix_eq_twoBondHuckelMatrix, twoBondHuckelMatrix_map,
    map_zero, map_one, charpoly_twoBondHuckelMatrix_bucky_param 1,
    charpoly_buckyRepEnd_U_one, charpoly_buckyRepEnd_V_one, charpoly_buckyRepEnd_W_one,
    charpoly_buckyRepEnd_Y_one, charpoly_buckyRepEnd_Z_one,
    map_prod_X_sub_C_ofReal, buckyAdjEvals_def, buckyHuckelEvals_def]
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.prod_add, Multiset.prod_nsmul,
    Multiset.map_map, Function.comp_def]

/-- Full linear factorization of the characteristic polynomial of `buckyNegHuckelMatrix`. -/
theorem charpoly_buckyNegHuckelMatrix :
    buckyNegHuckelMatrix.charpoly =
      (buckyHuckelEvals.map fun lam ↦ (X - C lam : ℝ[X])).prod := by
  rw [buckyNegHuckelMatrix_eq_neg_adjMatrix, Matrix.charpoly_neg, card_alternatingGroup_five,
    charpoly_buckyGraph_adjMatrix, buckyAdjEvals_def, Multiset.map_map]
  have hcomp :
      ((buckyHuckelEvals.map ((fun mu ↦ (X - C mu : ℝ[X])) ∘ (- ·))).prod).comp (-X) =
        (-1 : ℝ[X]) ^ buckyHuckelEvals.card *
          (buckyHuckelEvals.map fun lam ↦ (X - C lam : ℝ[X])).prod :=
    comp_neg_X_prod_X_sub_C_neg buckyHuckelEvals
  rw [hcomp, card_buckyHuckelEvals]
  have hsign : (-1 : ℝ[X]) ^ 60 = 1 := by norm_num
  rw [hsign, one_mul, one_mul]

/-- The multiset of real roots of `(buckyGraph.adjMatrix ℝ).charpoly` is `buckyAdjEvals`. -/
theorem roots_charpoly_buckyGraph_adjMatrix :
    (buckyGraph.adjMatrix ℝ).charpoly.roots = buckyAdjEvals := by
  rw [charpoly_buckyGraph_adjMatrix, Polynomial.roots_multiset_prod_X_sub_C]

/-- The multiset of real roots of `buckyNegHuckelMatrix.charpoly` is `buckyHuckelEvals`. -/
theorem roots_charpoly_buckyNegHuckelMatrix :
    buckyNegHuckelMatrix.charpoly.roots = buckyHuckelEvals := by
  rw [charpoly_buckyNegHuckelMatrix, Polynomial.roots_multiset_prod_X_sub_C]

/-- The Hermitian eigenvalue multiset of `buckyGraph.adjMatrix ℝ` equals `buckyAdjEvals`. -/
theorem eigenvalues_buckyGraph_adjMatrix :
    Finset.univ.val.map isHermitian_buckyGraph_adjMatrix.eigenvalues = buckyAdjEvals := by
  have h := isHermitian_buckyGraph_adjMatrix.roots_charpoly_eq_eigenvalues
  rw [roots_charpoly_buckyGraph_adjMatrix] at h
  simpa using h.symm

/-- The Hermitian eigenvalue multiset of `buckyNegHuckelMatrix` equals `buckyHuckelEvals`. -/
theorem eigenvalues_buckyNegHuckelMatrix :
    Finset.univ.val.map isHermitian_buckyNegHuckelMatrix.eigenvalues = buckyHuckelEvals := by
  have h := isHermitian_buckyNegHuckelMatrix.roots_charpoly_eq_eigenvalues
  rw [roots_charpoly_buckyNegHuckelMatrix] at h
  simpa using h.symm

end FullSpectrum

/-! ### 5. Signs of All 16 Eigenvalues and Exact Ground State Energy -/

section GroundStateEnergy

private lemma sqrt5_pos : 0 < Real.sqrt 5 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt13_gt_one : 1 < Real.sqrt 13 := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
  nlinarith [sqrt13_sq_real]

private lemma sqrt17_gt_one : 1 < Real.sqrt 17 := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  nlinarith [sqrt17_sq_real]

private lemma sqrt5_gt_one : 1 < Real.sqrt 5 := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith [sqrt5_sq_real]

/-- `buckyEvalYNeg < 0`. -/
theorem buckyEvalYNeg_neg : buckyEvalYNeg < 0 := by
  rw [buckyEvalYNeg_def]
  have h1 : 0 < Real.sqrt 5 := sqrt5_pos
  have h2 : 0 < Real.sqrt (38 - 2 * Real.sqrt 5) := Real.sqrt_pos.mpr radicand38m_pos
  linarith

/-- `0 < buckyEvalYPos`. -/
theorem buckyEvalYPos_pos : 0 < buckyEvalYPos := by
  rw [buckyEvalYPos_def]
  have h1 : 0 < Real.sqrt (38 - 2 * Real.sqrt 5) := Real.sqrt_pos.mpr radicand38m_pos
  have hsq : (3 + Real.sqrt 5) ^ 2 < Real.sqrt (38 - 2 * Real.sqrt 5) ^ 2 := by
    rw [sqrt38m_sq_real]
    nlinarith [sqrt5_sq_real, sqrt5_lt_three]
  nlinarith [sqrt5_pos]

/-- `0 < buckyEvalYZero`. -/
theorem buckyEvalYZero_pos : 0 < buckyEvalYZero := by
  rw [buckyEvalYZero_def]
  linarith [sqrt5_lt_three]

/-- `buckyEvalZNeg < 0`. -/
theorem buckyEvalZNeg_neg : buckyEvalZNeg < 0 := by
  rw [buckyEvalZNeg_def]
  have h2 : 0 < Real.sqrt (38 + 2 * Real.sqrt 5) := Real.sqrt_pos.mpr radicand38p_pos
  linarith [sqrt5_lt_three]

/-- `0 < buckyEvalZPos`. -/
theorem buckyEvalZPos_pos : 0 < buckyEvalZPos := by
  rw [buckyEvalZPos_def]
  have h1 : 0 < Real.sqrt (38 + 2 * Real.sqrt 5) := Real.sqrt_pos.mpr radicand38p_pos
  have hsq : (3 - Real.sqrt 5) ^ 2 < Real.sqrt (38 + 2 * Real.sqrt 5) ^ 2 := by
    rw [sqrt38p_sq_real]
    nlinarith [sqrt5_sq_real, sqrt5_pos]
  nlinarith [sqrt5_lt_three]

/-- `0 < buckyEvalZZero`. -/
theorem buckyEvalZZero_pos : 0 < buckyEvalZZero := by
  rw [buckyEvalZZero_def]
  linarith [sqrt5_pos]

private lemma evalV_neg_lt_zero : (1 - Real.sqrt 17) / 2 < 0 := by
  linarith [sqrt17_gt_one]

private lemma evalV_pos_gt_zero : 0 < (1 + Real.sqrt 17) / 2 := by
  linarith [sqrt17_gt_one]

private lemma evalW_neg1_lt_zero : (-1 - Real.sqrt 13) / 2 < 0 := by
  linarith [sqrt13_gt_one]

private lemma evalW_neg2_lt_zero : (1 - Real.sqrt 5) / 2 < 0 := by
  linarith [sqrt5_gt_one]

private lemma evalW_pos1_gt_zero : 0 < (-1 + Real.sqrt 13) / 2 := by
  linarith [sqrt13_gt_one]

private lemma evalW_pos2_gt_zero : 0 < (1 + Real.sqrt 5) / 2 := by
  linarith [sqrt5_gt_one]

/-- Exact multiset of strictly negative eigenvalues of `buckyNegHuckelMatrix` (total count `30`). -/
theorem buckyHuckelEvals_filter_neg :
    buckyHuckelEvals.filter (· < 0) =
      1 • ({-3} : Multiset ℝ) +
      4 • ({(1 - Real.sqrt 17) / 2, -1} : Multiset ℝ) +
      5 • ({(-1 - Real.sqrt 13) / 2, -1, (1 - Real.sqrt 5) / 2} : Multiset ℝ) +
      3 • ({buckyEvalYNeg} : Multiset ℝ) +
      3 • ({buckyEvalZNeg} : Multiset ℝ) := by
  classical
  rw [buckyHuckelEvals_def, buckyEvalsU_def, buckyEvalsV_def, buckyEvalsW_def, buckyEvalsY_def,
    buckyEvalsZ_def]
  simp only [Multiset.filter_add, Multiset.filter_nsmul, Multiset.insert_eq_cons,
    Multiset.filter_cons, Multiset.filter_singleton]
  have h1 : ¬ ((2 : ℝ) < 0) := by norm_num
  have h2 : ¬ ((1 + Real.sqrt 17) / 2 < 0) := not_lt_of_ge evalV_pos_gt_zero.le
  have h3 : ¬ ((-1 + Real.sqrt 13) / 2 < 0) := not_lt_of_ge evalW_pos1_gt_zero.le
  have h4 : ¬ ((1 + Real.sqrt 5) / 2 < 0) := not_lt_of_ge evalW_pos2_gt_zero.le
  have h5 : ¬ (buckyEvalYPos < 0) := not_lt_of_ge buckyEvalYPos_pos.le
  have h6 : ¬ (buckyEvalYZero < 0) := not_lt_of_ge buckyEvalYZero_pos.le
  have h7 : ¬ (buckyEvalZPos < 0) := not_lt_of_ge buckyEvalZPos_pos.le
  have h8 : ¬ (buckyEvalZZero < 0) := not_lt_of_ge buckyEvalZZero_pos.le
  have h9 : (-3 : ℝ) < 0 := by norm_num
  have h10 : (-1 : ℝ) < 0 := by norm_num
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, evalV_neg_lt_zero, evalW_neg1_lt_zero,
    evalW_neg2_lt_zero, buckyEvalYNeg_neg, buckyEvalZNeg_neg, ↓reduceIte]
  rfl

/-- `buckyNegHuckelMatrix` has exactly `30` strictly negative eigenvalues (counting
multiplicity). -/
theorem card_buckyHuckelEvals_filter_neg :
    (buckyHuckelEvals.filter (· < 0)).card = 30 := by
  rw [buckyHuckelEvals_filter_neg]
  simp

/-- `buckyNegHuckelMatrix` has exactly `30` strictly positive eigenvalues (counting
multiplicity). -/
theorem card_buckyHuckelEvals_filter_pos :
    (buckyHuckelEvals.filter (0 < ·)).card = 30 := by
  classical
  rw [buckyHuckelEvals_def, buckyEvalsU_def, buckyEvalsV_def, buckyEvalsW_def, buckyEvalsY_def,
    buckyEvalsZ_def]
  simp only [Multiset.filter_add, Multiset.filter_nsmul, Multiset.insert_eq_cons,
    Multiset.filter_cons, Multiset.filter_singleton]
  have h1 : ¬ (0 < (-3 : ℝ)) := by norm_num
  have h2 : ¬ (0 < (-1 : ℝ)) := by norm_num
  have h3 : ¬ (0 < (1 - Real.sqrt 17) / 2) := not_lt_of_ge evalV_neg_lt_zero.le
  have h4 : ¬ (0 < (-1 - Real.sqrt 13) / 2) := not_lt_of_ge evalW_neg1_lt_zero.le
  have h5 : ¬ (0 < (1 - Real.sqrt 5) / 2) := not_lt_of_ge evalW_neg2_lt_zero.le
  have h6 : ¬ (0 < buckyEvalYNeg) := not_lt_of_ge buckyEvalYNeg_neg.le
  have h7 : ¬ (0 < buckyEvalZNeg) := not_lt_of_ge buckyEvalZNeg_neg.le
  have h8 : (0 : ℝ) < 2 := by norm_num
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, evalV_pos_gt_zero, evalW_pos1_gt_zero,
    evalW_pos2_gt_zero, buckyEvalYPos_pos, buckyEvalYZero_pos, buckyEvalZPos_pos,
    buckyEvalZZero_pos, ↓reduceIte]
  simp

/-- Exact closed-form ground state energy of `buckyHuckelEvals` for `60` π-electrons. -/
theorem groundStateEnergy_buckyHuckelEvals_exact :
    groundStateEnergy buckyHuckelEvals 60 =
      -29 - 5 * Real.sqrt 5 - 5 * Real.sqrt 13 - 4 * Real.sqrt 17 -
        (3 / 2) * Real.sqrt (38 - 2 * Real.sqrt 5) -
        (3 / 2) * Real.sqrt (38 + 2 * Real.sqrt 5) := by
  have h60 : (60 : ℕ) = 2 * 30 := by norm_num
  rw [h60, groundStateEnergy_two_mul_of_card_neg buckyHuckelEvals card_buckyHuckelEvals_filter_neg,
    buckyHuckelEvals_filter_neg]
  simp only [Multiset.sum_add, Multiset.sum_nsmul, Multiset.insert_eq_cons, Multiset.sum_cons,
    Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one,
    buckyEvalYNeg_def, buckyEvalZNeg_def]
  ring

/-- Exact closed-form ground state energy of Buckminsterfullerene (`C₆₀`) at `α = 0, β = -1,
γ = -1`, stated on the characteristic polynomial roots of `buckyNegHuckelMatrix`. -/
theorem groundStateEnergy_buckyball_exact :
    groundStateEnergy buckyNegHuckelMatrix.charpoly.roots 60 =
      -29 - 5 * Real.sqrt 5 - 5 * Real.sqrt 13 - 4 * Real.sqrt 17 -
        (3 / 2) * Real.sqrt (38 - 2 * Real.sqrt 5) -
        (3 / 2) * Real.sqrt (38 + 2 * Real.sqrt 5) := by
  rw [roots_charpoly_buckyNegHuckelMatrix, groundStateEnergy_buckyHuckelEvals_exact]

/-- Exact closed-form ground state energy of Buckminsterfullerene (`C₆₀`), stated on the Hermitian
eigenvalues of `buckyNegHuckelMatrix`. -/
theorem groundStateEnergy_buckyball_eigenvalues_exact :
    groundStateEnergy (Finset.univ.val.map isHermitian_buckyNegHuckelMatrix.eigenvalues) 60 =
      -29 - 5 * Real.sqrt 5 - 5 * Real.sqrt 13 - 4 * Real.sqrt 17 -
        (3 / 2) * Real.sqrt (38 - 2 * Real.sqrt 5) -
        (3 / 2) * Real.sqrt (38 + 2 * Real.sqrt 5) := by
  rw [eigenvalues_buckyNegHuckelMatrix, groundStateEnergy_buckyHuckelEvals_exact]

end GroundStateEnergy

/-! ### 6. Numerical Bracket Confirming `-93.16` -/

section NumericalBounds

private lemma sqrt_bounds {x lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ^ 2 < x) (hhi : x < hi ^ 2)
    (hhi0 : 0 ≤ hi) :
    lo < Real.sqrt x ∧ Real.sqrt x < hi := by
  have hx : 0 ≤ x := by nlinarith
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  constructor <;> nlinarith

private lemma sqrt5_bounds : (2.23606 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.23607 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt13_bounds : (3.60555 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 3.60556 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt17_bounds : (4.12310 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < 4.12311 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt38m_bounds :
    (5.79032 : ℝ) < Real.sqrt (38 - 2 * Real.sqrt 5) ∧
      Real.sqrt (38 - 2 * Real.sqrt 5) < 5.79033 := by
  rcases sqrt5_bounds with ⟨h5l, h5u⟩
  exact sqrt_bounds (by norm_num) (by linarith) (by linarith) (by norm_num)

private lemma sqrt38p_bounds :
    (6.51706 : ℝ) < Real.sqrt (38 + 2 * Real.sqrt 5) ∧
      Real.sqrt (38 + 2 * Real.sqrt 5) < 6.51707 := by
  rcases sqrt5_bounds with ⟨h5l, h5u⟩
  exact sqrt_bounds (by norm_num) (by linarith) (by linarith) (by norm_num)

/-- Tight numerical bracket on the Buckminsterfullerene ground state energy:
`-93.162 < E < -93.161`. -/
theorem groundStateEnergy_buckyball_bounds :
    -93.162 < groundStateEnergy buckyNegHuckelMatrix.charpoly.roots 60 ∧
      groundStateEnergy buckyNegHuckelMatrix.charpoly.roots 60 < -93.161 := by
  rw [groundStateEnergy_buckyball_exact]
  rcases sqrt5_bounds with ⟨h5l, h5u⟩
  rcases sqrt13_bounds with ⟨h13l, h13u⟩
  rcases sqrt17_bounds with ⟨h17l, h17u⟩
  rcases sqrt38m_bounds with ⟨hml, hmu⟩
  rcases sqrt38p_bounds with ⟨hpl, hpu⟩
  constructor <;> linarith

/-- Numerical approximation confirming the source value `-93.16` to two decimal places. -/
theorem groundStateEnergy_buckyball_approx :
    |groundStateEnergy buckyNegHuckelMatrix.charpoly.roots 60 - (-93.16)| < (2 / 1000 : ℝ) := by
  rcases groundStateEnergy_buckyball_bounds with ⟨hl, hu⟩
  rw [abs_lt]
  constructor <;> linarith

/-- Tight numerical bracket on the ground state energy computed from the Hermitian eigenvalues of
`buckyNegHuckelMatrix`. -/
theorem groundStateEnergy_buckyball_eigenvalues_bounds :
    -93.162 <
        groundStateEnergy (Finset.univ.val.map isHermitian_buckyNegHuckelMatrix.eigenvalues) 60 ∧
      groundStateEnergy (Finset.univ.val.map isHermitian_buckyNegHuckelMatrix.eigenvalues) 60 <
        -93.161 := by
  rw [eigenvalues_buckyNegHuckelMatrix, ← roots_charpoly_buckyNegHuckelMatrix]
  exact groundStateEnergy_buckyball_bounds

/-- Numerical approximation confirming `-93.16` for the Hermitian eigenvalue multiset of
`buckyNegHuckelMatrix`. -/
theorem groundStateEnergy_buckyball_eigenvalues_approx :
    |groundStateEnergy (Finset.univ.val.map isHermitian_buckyNegHuckelMatrix.eigenvalues) 60 -
        (-93.16)| < (2 / 1000 : ℝ) := by
  rw [eigenvalues_buckyNegHuckelMatrix, ← roots_charpoly_buckyNegHuckelMatrix]
  exact groundStateEnergy_buckyball_approx

end NumericalBounds

end Papers.arxiv_2609_03292
