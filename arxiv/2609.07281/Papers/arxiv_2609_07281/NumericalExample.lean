module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.NestedPLE

import PaperLib.Optimization.Control.Controllability.Hautus
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Numerical Example: The 4th-Order Sirisena System and Explicit Polynomial Nested PLE Solution

This module formalizes the 4th-order Sirisena benchmark system and its explicit closed-form
polynomial nested parametric Lyapunov equation (PLE) solution $P(\gamma) = Y(\gamma) - X(\gamma)$
from Section IV of Xie–Zhou (`arXiv:2609.07281v1`):

1. **System matrices, controllability, and spectrum**: `sirisenaA`, `sirisenaB`, Kalman
   controllability via the Popov–Belevitch–Hautus test, characteristic polynomial
   $\chi_A(\lambda) = \lambda^2 (\lambda^2 + 2\lambda + 2)$, exact complex eigenvalue multiset
   $\{0, 0, -1 + \mathrm{i}, -1 - \mathrm{i}\}$, spectral abscissa $0$, minimum eigenvalue real
   part $-1$, verification of `IsControllableClosedLHP`, failure of `IsControllableImagAxis`, and
   nonexistence of single-PLE solutions for $\gamma \le 2$.
2. **Explicit polynomial matrices**: the eight scalar entry polynomials `sirisenaP11` through
   `sirisenaP33`, the symmetric polynomial matrix `sirisenaP`, and the explicit nested PLE
   constituent matrices `sirisenaX` and `sirisenaY`.
3. **Algebraic verification and identification with `nestedX`, `nestedY`, `nestedP`**: exact
   difference $Y(\gamma) - X(\gamma) = P(\gamma)$, exact first and second nested PLE identities,
   factored strictly positive determinants on $(0, \infty)$, linear Lyapunov uniqueness for
   $X(\gamma)^{-1}$ and $Y(\gamma)^{-1}$, and exact equality `nestedP sirisenaA sirisenaB γ =
   sirisenaP γ` for every $\gamma > 0$.
4. **Structural corollaries**: positive definiteness of `sirisenaX`, `sirisenaY`, and `sirisenaP`,
   coupled algebraic Riccati identity, scalar input-channel trace
   $(B^{\mathrm{T}} P(\gamma) B)_{0,0} = \mathrm{tr}(B^{\mathrm{T}} P(\gamma) B) = 8\gamma$,
   closed-loop spectrum $\{-2\gamma, -2\gamma, -1 + \mathrm{i} - 2\gamma,
   -1 - \mathrm{i} - 2\gamma\}$, and Hurwitz stability of $A - B B^{\mathrm{T}} P(\gamma)$.

## Main declarations

- `sirisenaA`, `sirisenaB`, `isControllable_sirisena`, `charpoly_sirisenaA`,
  `eigenvalueMultiset_sirisenaA`, `spectralAbscissa_sirisenaA`, `minEigenvalueRe_sirisenaA`,
  `isControllableClosedLHP_sirisena`, `not_isControllableImagAxis_sirisena`,
  `not_exists_isSinglePLESolution_sirisena`.
- `sirisenaP11`, `sirisenaP12`, `sirisenaP13`, `sirisenaP14`, `sirisenaP22`, `sirisenaP23`,
  `sirisenaP24`, `sirisenaP33`, `sirisenaP`, `sirisenaX`, `sirisenaY`.
- `sirisenaY_sub_sirisenaX`, `sirisenaX_ple`, `sirisenaY_ple`, `det_sirisenaX`,
  `det_sirisenaX_pos`, `det_sirisenaY`, `det_sirisenaY_pos`, `nestedX_sirisena_eq`,
  `nestedY_sirisena_eq`, `nestedP_sirisena_eq`.
- `posDef_sirisenaX`, `posDef_sirisenaY`, `posDef_sirisenaP`, `sirisenaP_riccati`,
  `transpose_mul_sirisenaP_mul_apply`, `trace_transpose_mul_sirisenaP_mul`,
  `eigenvalueMultiset_sub_mul_sirisenaP`, `isHurwitzStable_sub_mul_sirisenaP`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Section IV, `\label{syssi}` (lines 605–623): `sirisenaA`, `sirisenaB`,
  `isControllable_sirisena`, `charpoly_sirisenaA`, `eigenvalueMultiset_sirisenaA`,
  `isControllableClosedLHP_sirisena`, `not_isControllableImagAxis_sirisena`.
- Section IV, explicit polynomial matrix $P(\gamma) = Y(\gamma) - X(\gamma)$ (lines 635–673):
  `sirisenaP11`–`sirisenaP33`, `sirisenaP`, `sirisenaX`, `sirisenaY`, `sirisenaY_sub_sirisenaX`,
  `sirisenaX_ple`, `sirisenaY_ple`, `nestedX_sirisena_eq`, `nestedY_sirisena_eq`,
  `nestedP_sirisena_eq`, `posDef_sirisenaP`, `trace_transpose_mul_sirisenaP_mul`.

## Formalization notes

None.
-/

public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2609_07281

/-! ### 1. Sirisena 4th-Order System Matrices, Controllability, and Spectrum -/

section SirisenaSystem

/-- Drift matrix $A \in \mathbb{R}^{4 \times 4}$ of the 4th-order Sirisena system:
`[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, -2, -2]]`. -/
def sirisenaA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 3 => 1
    | 3, 2 => -2
    | 3, 3 => -2
    | _, _ => 0

/-- Entrywise evaluation of `Papers.«arxiv-2609.07281».sirisenaA`. -/
@[simp]
theorem sirisenaA_apply (i j : Fin 4) :
    sirisenaA i j =
      match i, j with
      | 0, 1 => (1 : ℝ)
      | 1, 2 => 1
      | 2, 3 => 1
      | 3, 2 => -2
      | 3, 3 => -2
      | _, _ => 0 := by rfl

/-- Input matrix $B = [0, 0, 0, 1]^{\mathrm{T}} \in \mathbb{R}^{4 \times 1}$ of the 4th-order
Sirisena system. -/
def sirisenaB : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 3 then 1 else 0

/-- Entrywise evaluation of `Papers.«arxiv-2609.07281».sirisenaB`. -/
@[simp]
theorem sirisenaB_apply (i : Fin 4) (j : Fin 1) :
    sirisenaB i j = if i = 3 then 1 else 0 := by rfl

/-- The 4th-order Sirisena pair `(sirisenaA, sirisenaB)` is Kalman controllable. -/
theorem isControllable_sirisena : Matrix.IsControllable sirisenaA sirisenaB := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam v hv hAv hBv
  have hv3 : v 3 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hBv 0
  have hv2 : v 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv3] using congrFun hAv 3
  have hv1 : v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv3, hv2] using congrFun hAv 2
  have hv0 : v 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv1] using congrFun hAv 1
  exact hv (funext fun i ↦ by fin_cases i <;> assumption)

/-- Characteristic polynomial of `sirisenaA`:
$\det(\lambda I_4 - A) = \lambda^2 (\lambda^2 + 2\lambda + 2)$. -/
theorem charpoly_sirisenaA :
    sirisenaA.charpoly = X ^ 2 * (X ^ 2 + C 2 * X + C 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_four]
  simp [Matrix.charmatrix, Matrix.scalar_apply]
  ring

/-- Complex eigenvalue multiset of `sirisenaA`:
$\lambda(A) = \{0, 0, -1 + \mathrm{i}, -1 - \mathrm{i}\}$. -/
theorem eigenvalueMultiset_sirisenaA :
    eigenvalueMultiset sirisenaA = {0, 0, -1 + Complex.I, -1 - Complex.I} := by
  rw [eigenvalueMultiset_def, Matrix.charpoly_map, charpoly_sirisenaA]
  have hfac :
      (X ^ 2 * (X ^ 2 + C (2 : ℝ) * X + C 2)).map (algebraMap ℝ ℂ) =
        (({0, 0, -1 + Complex.I, -1 - Complex.I} : Multiset ℂ).map (X - C ·)).prod := by
    have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hprod : (-1 + Complex.I) * (-1 - Complex.I) = (2 : ℂ) := by linear_combination -hI
    have hsum : (-1 + Complex.I) + (-1 - Complex.I) = (-2 : ℂ) := by ring
    have hquad :
        (X - C (-1 + Complex.I)) * (X - C (-1 - Complex.I)) = X ^ 2 + C (2 : ℂ) * X + C 2 := by
      calc
        (X - C (-1 + Complex.I)) * (X - C (-1 - Complex.I)) =
            X ^ 2 - (C (-1 + Complex.I) + C (-1 - Complex.I)) * X +
              C (-1 + Complex.I) * C (-1 - Complex.I) := by ring
        _ = X ^ 2 - C ((-1 + Complex.I) + (-1 - Complex.I)) * X +
              C ((-1 + Complex.I) * (-1 - Complex.I)) := by rw [← map_add, ← map_mul]
        _ = X ^ 2 + C (2 : ℂ) * X + C 2 := by rw [hsum, hprod, map_neg]; ring
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, map_zero, sub_zero]
    rw [map_ofNat, hquad]
    ring
  rw [hfac, Polynomial.roots_multiset_prod_X_sub_C]

/-- Membership characterization for `eigenvalueMultiset sirisenaA`. -/
theorem mem_eigenvalueMultiset_sirisenaA_iff {μ : ℂ} :
    μ ∈ eigenvalueMultiset sirisenaA ↔ μ = 0 ∨ μ = -1 + Complex.I ∨ μ = -1 - Complex.I := by
  rw [eigenvalueMultiset_sirisenaA]
  simp

/-- The spectral abscissa of `sirisenaA` is `0`. -/
theorem spectralAbscissa_sirisenaA : spectralAbscissa sirisenaA = 0 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨μ, hμ, hre⟩ := (isGreatest_spectralAbscissa sirisenaA).1
    rw [← mem_eigenvalueMultiset_iff_mem_spectrum, mem_eigenvalueMultiset_sirisenaA_iff] at hμ
    rcases hμ with rfl | rfl | rfl <;> norm_num at hre <;> linarith
  · have h0 : (0 : ℂ) ∈ eigenvalueMultiset sirisenaA :=
      mem_eigenvalueMultiset_sirisenaA_iff.mpr (Or.inl rfl)
    simpa using re_le_spectralAbscissa_of_mem_eigenvalueMultiset h0

/-- The minimum eigenvalue real part of `sirisenaA` is `-1`. -/
theorem minEigenvalueRe_sirisenaA : minEigenvalueRe sirisenaA = -1 := by
  refine le_antisymm ?_ ?_
  · have hmem : (-1 + Complex.I) ∈ eigenvalueMultiset sirisenaA :=
      mem_eigenvalueMultiset_sirisenaA_iff.mpr (Or.inr (Or.inl rfl))
    simpa using minEigenvalueRe_le_re_of_mem_eigenvalueMultiset hmem
  · obtain ⟨μ, hμ, hre⟩ := (isLeast_minEigenvalueRe sirisenaA).1
    rw [← mem_eigenvalueMultiset_iff_mem_spectrum, mem_eigenvalueMultiset_sirisenaA_iff] at hμ
    rcases hμ with rfl | rfl | rfl <;> norm_num at hre <;> linarith

/-- The Sirisena system `(sirisenaA, sirisenaB)` satisfies Assumption 1
(`IsControllableClosedLHP`). -/
theorem isControllableClosedLHP_sirisena : IsControllableClosedLHP sirisenaA sirisenaB := by
  rw [isControllableClosedLHP_iff_spectralAbscissa]
  exact ⟨isControllable_sirisena, spectralAbscissa_sirisenaA.le⟩

/-- The Sirisena system `(sirisenaA, sirisenaB)` does not satisfy the imaginary-axis assumption
(`IsControllableImagAxis`), because `-1 + I` has real part `-1 ≠ 0`. -/
theorem not_isControllableImagAxis_sirisena : ¬ IsControllableImagAxis sirisenaA sirisenaB := by
  rw [isControllableImagAxis_iff]
  rintro ⟨_, himag⟩
  have hmem : (-1 + Complex.I) ∈ eigenvalueMultiset sirisenaA :=
    mem_eigenvalueMultiset_sirisenaA_iff.mpr (Or.inr (Or.inl rfl))
  have h := himag (-1 + Complex.I) hmem
  norm_num at h

/-- Because `minEigenvalueRe sirisenaA = -1`, the single PLE has no positive-definite solution for
any `γ ≤ 2` (in contrast to the nested PLE, which is solvable for every `γ > 0`). -/
theorem not_exists_isSinglePLESolution_sirisena {γ : ℝ} (hγ : γ ≤ 2) :
    ¬ ∃ P₀, IsSinglePLESolution sirisenaA sirisenaB γ P₀ := by
  rw [exists_isSinglePLESolution_iff isControllable_sirisena, minEigenvalueRe_sirisenaA]
  linarith

end SirisenaSystem

/-! ### 2. Explicit Polynomial Matrices $P(\gamma)$, $X(\gamma)$, and $Y(\gamma)$ -/

section ExplicitPolynomialMatrices

/-- Entry factor $p_{11}(\gamma) = 127\gamma^4 + 252\gamma^3 + 248\gamma^2 + 120\gamma + 28$. -/
def sirisenaP11 (γ : ℝ) : ℝ :=
  127 * γ ^ 4 + 252 * γ ^ 3 + 248 * γ ^ 2 + 120 * γ + 28

/-- Definitional expansion of `Papers.«arxiv-2609.07281».sirisenaP11`. -/
theorem sirisenaP11_def (γ : ℝ) :
    sirisenaP11 γ = 127 * γ ^ 4 + 252 * γ ^ 3 + 248 * γ ^ 2 + 120 * γ + 28 := by rfl

/-- Entry factor $p_{12}(\gamma) = 66\gamma^4 + 103\gamma^3 + 76\gamma^2 + 26\gamma + 4$. -/
def sirisenaP12 (γ : ℝ) : ℝ :=
  66 * γ ^ 4 + 103 * γ ^ 3 + 76 * γ ^ 2 + 26 * γ + 4

/-- Definitional expansion of `Papers.«arxiv-2609.07281».sirisenaP12`. -/
theorem sirisenaP12_def (γ : ℝ) :
    sirisenaP12 γ = 66 * γ ^ 4 + 103 * γ ^ 3 + 76 * γ ^ 2 + 26 * γ + 4 := by rfl

/-- Entry factor $p_{13}(\gamma) = 57\gamma^3 + 74\gamma^2 + 46\gamma + 8$. -/
def sirisenaP13 (γ : ℝ) : ℝ :=
  57 * γ ^ 3 + 74 * γ ^ 2 + 46 * γ + 8

/-- Definitional expansion of `Papers.«arxiv-2609.07281».sirisenaP13`. -/
theorem sirisenaP13_def (γ : ℝ) :
    sirisenaP13 γ = 57 * γ ^ 3 + 74 * γ ^ 2 + 46 * γ + 8 := by rfl

/-- Entry factor $p_{14}(\gamma) = 2\gamma^2 + 2\gamma + 1$. -/
def sirisenaP14 (γ : ℝ) : ℝ :=
  2 * γ ^ 2 + 2 * γ + 1

/-- Definitional expansion of `Papers.«arxiv-2609.07281».sirisenaP14`. -/
theorem sirisenaP14_def (γ : ℝ) :
    sirisenaP14 γ = 2 * γ ^ 2 + 2 * γ + 1 := by rfl

/-- Entry factor $p_{22}(\gamma) = 119\gamma^4 + 164\gamma^3 + 102\gamma^2 + 32\gamma + 4$. -/
def sirisenaP22 (γ : ℝ) : ℝ :=
  119 * γ ^ 4 + 164 * γ ^ 3 + 102 * γ ^ 2 + 32 * γ + 4

/-- Definitional expansion of `Papers.«arxiv-2609.07281».sirisenaP22`. -/
theorem sirisenaP22_def (γ : ℝ) :
    sirisenaP22 γ = 119 * γ ^ 4 + 164 * γ ^ 3 + 102 * γ ^ 2 + 32 * γ + 4 := by rfl

/-- Entry factor $p_{23}(\gamma) = 50\gamma^3 + 51\gamma^2 + 22\gamma + 4$. -/
def sirisenaP23 (γ : ℝ) : ℝ :=
  50 * γ ^ 3 + 51 * γ ^ 2 + 22 * γ + 4

/-- Definitional expansion of `Papers.«arxiv-2609.07281».sirisenaP23`. -/
theorem sirisenaP23_def (γ : ℝ) :
    sirisenaP23 γ = 50 * γ ^ 3 + 51 * γ ^ 2 + 22 * γ + 4 := by rfl

/-- Entry factor $p_{24}(\gamma) = 4\gamma^2 + 3\gamma + 1$. -/
def sirisenaP24 (γ : ℝ) : ℝ :=
  4 * γ ^ 2 + 3 * γ + 1

/-- Definitional expansion of `Papers.«arxiv-2609.07281».sirisenaP24`. -/
theorem sirisenaP24_def (γ : ℝ) :
    sirisenaP24 γ = 4 * γ ^ 2 + 3 * γ + 1 := by rfl

/-- Entry factor $p_{33}(\gamma) = 37\gamma^2 + 30\gamma + 8$. -/
def sirisenaP33 (γ : ℝ) : ℝ :=
  37 * γ ^ 2 + 30 * γ + 8

/-- Definitional expansion of `Papers.«arxiv-2609.07281».sirisenaP33`. -/
theorem sirisenaP33_def (γ : ℝ) :
    sirisenaP33 γ = 37 * γ ^ 2 + 30 * γ + 8 := by rfl

/-- Explicit symmetric polynomial matrix $P(\gamma)$ for the 4th-order Sirisena system. -/
def sirisenaP (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2 * γ ^ 3 * sirisenaP11 γ
    | 0, 1 | 1, 0 => 4 * γ ^ 2 * sirisenaP12 γ
    | 0, 2 | 2, 0 => 2 * γ ^ 2 * sirisenaP13 γ
    | 0, 3 | 3, 0 => 8 * γ ^ 2 * sirisenaP14 γ
    | 1, 1 => 4 * γ * sirisenaP22 γ
    | 1, 2 | 2, 1 => 4 * γ * sirisenaP23 γ
    | 1, 3 | 3, 1 => 8 * γ * sirisenaP24 γ
    | 2, 2 => 4 * γ * sirisenaP33 γ
    | 2, 3 | 3, 2 => 12 * γ * (2 * γ + 1)
    | 3, 3 => 8 * γ

/-- Entrywise evaluation of `Papers.«arxiv-2609.07281».sirisenaP`. -/
@[simp]
theorem sirisenaP_apply (γ : ℝ) (i j : Fin 4) :
    sirisenaP γ i j =
      match i, j with
      | 0, 0 => 2 * γ ^ 3 * sirisenaP11 γ
      | 0, 1 | 1, 0 => 4 * γ ^ 2 * sirisenaP12 γ
      | 0, 2 | 2, 0 => 2 * γ ^ 2 * sirisenaP13 γ
      | 0, 3 | 3, 0 => 8 * γ ^ 2 * sirisenaP14 γ
      | 1, 1 => 4 * γ * sirisenaP22 γ
      | 1, 2 | 2, 1 => 4 * γ * sirisenaP23 γ
      | 1, 3 | 3, 1 => 8 * γ * sirisenaP24 γ
      | 2, 2 => 4 * γ * sirisenaP33 γ
      | 2, 3 | 3, 2 => 12 * γ * (2 * γ + 1)
      | 3, 3 => 8 * γ := by rfl

/-- Explicit symmetric polynomial matrix $X(\gamma)$ solving the first nested PLE for the 4th-order
Sirisena system. -/
def sirisenaX (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 4 * γ ^ 3 + 8 * γ ^ 4 + 8 * γ ^ 5 + 4 * γ ^ 6 + γ ^ 7
    | 0, 1 | 1, 0 => -4 * γ ^ 2 - 12 * γ ^ 3 - 16 * γ ^ 4 - 10 * γ ^ 5 - 3 * γ ^ 6
    | 0, 2 | 2, 0 => 4 * γ ^ 2 + 10 * γ ^ 3 + 8 * γ ^ 4 + 3 * γ ^ 5
    | 0, 3 | 3, 0 => -2 * γ ^ 2 - 2 * γ ^ 3 - γ ^ 4
    | 1, 1 => 8 * γ + 24 * γ ^ 2 + 36 * γ ^ 3 + 28 * γ ^ 4 + 10 * γ ^ 5
    | 1, 2 | 2, 1 => -8 * γ - 22 * γ ^ 2 - 24 * γ ^ 3 - 11 * γ ^ 4
    | 1, 3 | 3, 1 => 4 * γ + 6 * γ ^ 2 + 4 * γ ^ 3
    | 2, 2 => 8 + 16 * γ + 24 * γ ^ 2 + 14 * γ ^ 3
    | 2, 3 | 3, 2 => -6 * γ - 6 * γ ^ 2
    | 3, 3 => 4 + 4 * γ

/-- Entrywise evaluation of `Papers.«arxiv-2609.07281».sirisenaX`. -/
@[simp]
theorem sirisenaX_apply (γ : ℝ) (i j : Fin 4) :
    sirisenaX γ i j =
      match i, j with
      | 0, 0 => 4 * γ ^ 3 + 8 * γ ^ 4 + 8 * γ ^ 5 + 4 * γ ^ 6 + γ ^ 7
      | 0, 1 | 1, 0 => -4 * γ ^ 2 - 12 * γ ^ 3 - 16 * γ ^ 4 - 10 * γ ^ 5 - 3 * γ ^ 6
      | 0, 2 | 2, 0 => 4 * γ ^ 2 + 10 * γ ^ 3 + 8 * γ ^ 4 + 3 * γ ^ 5
      | 0, 3 | 3, 0 => -2 * γ ^ 2 - 2 * γ ^ 3 - γ ^ 4
      | 1, 1 => 8 * γ + 24 * γ ^ 2 + 36 * γ ^ 3 + 28 * γ ^ 4 + 10 * γ ^ 5
      | 1, 2 | 2, 1 => -8 * γ - 22 * γ ^ 2 - 24 * γ ^ 3 - 11 * γ ^ 4
      | 1, 3 | 3, 1 => 4 * γ + 6 * γ ^ 2 + 4 * γ ^ 3
      | 2, 2 => 8 + 16 * γ + 24 * γ ^ 2 + 14 * γ ^ 3
      | 2, 3 | 3, 2 => -6 * γ - 6 * γ ^ 2
      | 3, 3 => 4 + 4 * γ := by rfl

/-- Explicit symmetric polynomial matrix $Y(\gamma)$ solving the second nested PLE for the 4th-order
Sirisena system. -/
def sirisenaY (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 60 * γ ^ 3 + 248 * γ ^ 4 + 504 * γ ^ 5 + 508 * γ ^ 6 + 255 * γ ^ 7
    | 0, 1 | 1, 0 => 12 * γ ^ 2 + 92 * γ ^ 3 + 288 * γ ^ 4 + 402 * γ ^ 5 + 261 * γ ^ 6
    | 0, 2 | 2, 0 => 20 * γ ^ 2 + 102 * γ ^ 3 + 156 * γ ^ 4 + 117 * γ ^ 5
    | 0, 3 | 3, 0 => 6 * γ ^ 2 + 14 * γ ^ 3 + 15 * γ ^ 4
    | 1, 1 => 24 * γ + 152 * γ ^ 2 + 444 * γ ^ 3 + 684 * γ ^ 4 + 486 * γ ^ 5
    | 1, 2 | 2, 1 => 8 * γ + 66 * γ ^ 2 + 180 * γ ^ 3 + 189 * γ ^ 4
    | 1, 3 | 3, 1 => 12 * γ + 30 * γ ^ 2 + 36 * γ ^ 3
    | 2, 2 => 8 + 48 * γ + 144 * γ ^ 2 + 162 * γ ^ 3
    | 2, 3 | 3, 2 => 6 * γ + 18 * γ ^ 2
    | 3, 3 => 4 + 12 * γ

/-- Entrywise evaluation of `Papers.«arxiv-2609.07281».sirisenaY`. -/
@[simp]
theorem sirisenaY_apply (γ : ℝ) (i j : Fin 4) :
    sirisenaY γ i j =
      match i, j with
      | 0, 0 => 60 * γ ^ 3 + 248 * γ ^ 4 + 504 * γ ^ 5 + 508 * γ ^ 6 + 255 * γ ^ 7
      | 0, 1 | 1, 0 => 12 * γ ^ 2 + 92 * γ ^ 3 + 288 * γ ^ 4 + 402 * γ ^ 5 + 261 * γ ^ 6
      | 0, 2 | 2, 0 => 20 * γ ^ 2 + 102 * γ ^ 3 + 156 * γ ^ 4 + 117 * γ ^ 5
      | 0, 3 | 3, 0 => 6 * γ ^ 2 + 14 * γ ^ 3 + 15 * γ ^ 4
      | 1, 1 => 24 * γ + 152 * γ ^ 2 + 444 * γ ^ 3 + 684 * γ ^ 4 + 486 * γ ^ 5
      | 1, 2 | 2, 1 => 8 * γ + 66 * γ ^ 2 + 180 * γ ^ 3 + 189 * γ ^ 4
      | 1, 3 | 3, 1 => 12 * γ + 30 * γ ^ 2 + 36 * γ ^ 3
      | 2, 2 => 8 + 48 * γ + 144 * γ ^ 2 + 162 * γ ^ 3
      | 2, 3 | 3, 2 => 6 * γ + 18 * γ ^ 2
      | 3, 3 => 4 + 12 * γ := by rfl

/-- `sirisenaP γ` is symmetric for every `γ : ℝ`. -/
theorem isSymm_sirisenaP (γ : ℝ) : (sirisenaP γ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `sirisenaX γ` is symmetric for every `γ : ℝ`. -/
theorem isSymm_sirisenaX (γ : ℝ) : (sirisenaX γ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `sirisenaY γ` is symmetric for every `γ : ℝ`. -/
theorem isSymm_sirisenaY (γ : ℝ) : (sirisenaY γ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

end ExplicitPolynomialMatrices

/-! ### 3. Polynomial Nested PLE Verification and Identification with `nestedP` -/

section NestedPLEIdentification

/-- Exact difference identity $Y(\gamma) - X(\gamma) = P(\gamma)$ for all $\gamma \in \mathbb{R}$.
-/
theorem sirisenaY_sub_sirisenaX (γ : ℝ) : sirisenaY γ - sirisenaX γ = sirisenaP γ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sirisenaP11_def, sirisenaP12_def, sirisenaP13_def, sirisenaP14_def,
      sirisenaP22_def, sirisenaP23_def, sirisenaP24_def, sirisenaP33_def] <;> ring

/-- Exact first nested PLE identity for `sirisenaX γ`:
$A^{\mathrm{T}} X(\gamma) + X(\gamma) A + X(\gamma) B B^{\mathrm{T}} X(\gamma) =
\gamma X(\gamma)$. -/
theorem sirisenaX_ple (γ : ℝ) :
    sirisenaAᵀ * sirisenaX γ + sirisenaX γ * sirisenaA +
        sirisenaX γ * sirisenaB * sirisenaBᵀ * sirisenaX γ =
      γ • sirisenaX γ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Exact second nested PLE identity for `sirisenaY γ`:
$(A + B B^{\mathrm{T}} X(\gamma))^{\mathrm{T}} Y(\gamma) +
Y(\gamma) (A + B B^{\mathrm{T}} X(\gamma)) - Y(\gamma) B B^{\mathrm{T}} Y(\gamma) =
-\gamma Y(\gamma)$. -/
theorem sirisenaY_ple (γ : ℝ) :
    (sirisenaA + sirisenaB * sirisenaBᵀ * sirisenaX γ)ᵀ * sirisenaY γ +
        sirisenaY γ * (sirisenaA + sirisenaB * sirisenaBᵀ * sirisenaX γ) -
        sirisenaY γ * sirisenaB * sirisenaBᵀ * sirisenaY γ =
      -(γ • sirisenaY γ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Factored determinant of `sirisenaX γ`:
$\det X(\gamma) = \gamma^4 (\gamma + 2)^2 (\gamma^2 + 2\gamma + 2)^4 (\gamma^2 + 4\gamma + 8)$. -/
theorem det_sirisenaX (γ : ℝ) :
    (sirisenaX γ).det =
      γ ^ 4 * (γ + 2) ^ 2 * (γ ^ 2 + 2 * γ + 2) ^ 4 * (γ ^ 2 + 4 * γ + 8) := by
  rw [Matrix.det_fin_four]
  simp only [sirisenaX_apply]
  ring

/-- For every `γ > 0`, `sirisenaX γ` has strictly positive determinant. -/
theorem det_sirisenaX_pos {γ : ℝ} (hγ : 0 < γ) : 0 < (sirisenaX γ).det := by
  rw [det_sirisenaX]
  positivity

/-- Factored determinant of `sirisenaY γ`:
$\det Y(\gamma) = 81 \gamma^4 (3\gamma + 2)^2 (9\gamma^2 + 6\gamma + 2)^4
(9\gamma^2 + 12\gamma + 8)$. -/
theorem det_sirisenaY (γ : ℝ) :
    (sirisenaY γ).det =
      81 * γ ^ 4 * (3 * γ + 2) ^ 2 * (9 * γ ^ 2 + 6 * γ + 2) ^ 4 *
        (9 * γ ^ 2 + 12 * γ + 8) := by
  rw [Matrix.det_fin_four]
  simp only [sirisenaY_apply]
  ring

/-- For every `γ > 0`, `sirisenaY γ` has strictly positive determinant. -/
theorem det_sirisenaY_pos {γ : ℝ} (hγ : 0 < γ) : 0 < (sirisenaY γ).det := by
  rw [det_sirisenaY]
  positivity

private lemma inv_lyapunov_of_first_ple {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A X : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ} (hunit : IsUnit X.det)
    (hple : Aᵀ * X + X * A + X * B * Bᵀ * X = γ • X) :
    X⁻¹ * (A - (γ / 2) • (1 : Matrix n n ℝ))ᵀ +
      (A - (γ / 2) • (1 : Matrix n n ℝ)) * X⁻¹ = -(B * Bᵀ) := by
  have hXR : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hunit
  have hXL : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hunit
  have hmul : X⁻¹ * (Aᵀ * X + X * A + X * B * Bᵀ * X) * X⁻¹ = X⁻¹ * (γ • X) * X⁻¹ :=
    congrArg (fun M ↦ X⁻¹ * M * X⁻¹) hple
  have hlhs : X⁻¹ * (Aᵀ * X + X * A + X * B * Bᵀ * X) * X⁻¹ =
      X⁻¹ * Aᵀ + A * X⁻¹ + B * Bᵀ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hXR, Matrix.mul_one]
    rw [← Matrix.mul_assoc X⁻¹ X (A * X⁻¹), hXL, Matrix.one_mul,
      ← Matrix.mul_assoc X⁻¹ X (B * Bᵀ), hXL, Matrix.one_mul]
  have hrhs : X⁻¹ * (γ • X) * X⁻¹ = γ • X⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hXL, Matrix.one_mul]
  have hlin : X⁻¹ * Aᵀ + A * X⁻¹ + B * Bᵀ = γ • X⁻¹ := by rwa [hlhs, hrhs] at hmul
  have hhalf : (γ / 2) • X⁻¹ + (γ / 2) • X⁻¹ = γ • X⁻¹ := by
    rw [← add_smul]; congr 1; ring
  calc
    X⁻¹ * (A - (γ / 2) • (1 : Matrix n n ℝ))ᵀ + (A - (γ / 2) • (1 : Matrix n n ℝ)) * X⁻¹ =
        (X⁻¹ * Aᵀ + A * X⁻¹) - ((γ / 2) • X⁻¹ + (γ / 2) • X⁻¹) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
      abel
    _ = (X⁻¹ * Aᵀ + A * X⁻¹) - γ • X⁻¹ := by rw [hhalf]
    _ = -(B * Bᵀ) := by rw [← hlin]; abel

private lemma inv_lyapunov_of_second_ple {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {F Y : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ} (hunit : IsUnit Y.det)
    (hple : Fᵀ * Y + Y * F - Y * B * Bᵀ * Y = -(γ • Y)) :
    Y⁻¹ * (F + (γ / 2) • (1 : Matrix n n ℝ))ᵀ +
      (F + (γ / 2) • (1 : Matrix n n ℝ)) * Y⁻¹ = B * Bᵀ := by
  have hYR : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hunit
  have hYL : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y hunit
  have hmul : Y⁻¹ * (Fᵀ * Y + Y * F - Y * B * Bᵀ * Y) * Y⁻¹ = Y⁻¹ * (-(γ • Y)) * Y⁻¹ :=
    congrArg (fun M ↦ Y⁻¹ * M * Y⁻¹) hple
  have hlhs : Y⁻¹ * (Fᵀ * Y + Y * F - Y * B * Bᵀ * Y) * Y⁻¹ =
      Y⁻¹ * Fᵀ + F * Y⁻¹ - B * Bᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc, hYR, Matrix.mul_one]
    rw [← Matrix.mul_assoc Y⁻¹ Y (F * Y⁻¹), hYL, Matrix.one_mul,
      ← Matrix.mul_assoc Y⁻¹ Y (B * Bᵀ), hYL, Matrix.one_mul]
  have hrhs : Y⁻¹ * (-(γ • Y)) * Y⁻¹ = -(γ • Y⁻¹) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hYL, Matrix.one_mul]
  have hlin : Y⁻¹ * Fᵀ + F * Y⁻¹ - B * Bᵀ = -(γ • Y⁻¹) := by rwa [hlhs, hrhs] at hmul
  have hhalf : (γ / 2) • Y⁻¹ + (γ / 2) • Y⁻¹ = γ • Y⁻¹ := by
    rw [← add_smul]; congr 1; ring
  calc
    Y⁻¹ * (F + (γ / 2) • (1 : Matrix n n ℝ))ᵀ + (F + (γ / 2) • (1 : Matrix n n ℝ)) * Y⁻¹ =
        (Y⁻¹ * Fᵀ + F * Y⁻¹) + ((γ / 2) • Y⁻¹ + (γ / 2) • Y⁻¹) := by
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
      abel
    _ = (Y⁻¹ * Fᵀ + F * Y⁻¹) + γ • Y⁻¹ := by rw [hhalf]
    _ = B * Bᵀ := by rw [sub_eq_iff_eq_add] at hlin; rw [hlin]; abel

/-- For every `γ > 0`, `(sirisenaX γ)⁻¹ = nestedXInv sirisenaA sirisenaB γ`. -/
theorem inv_sirisenaX_eq_nestedXInv {γ : ℝ} (hγ : 0 < γ) :
    (sirisenaX γ)⁻¹ = nestedXInv sirisenaA sirisenaB γ := by
  set F : Matrix (Fin 4) (Fin 4) ℝ := sirisenaA - (γ / 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hunit : IsUnit (sirisenaX γ).det := isUnit_iff_ne_zero.mpr (det_sirisenaX_pos hγ).ne'
  have hXinv : (sirisenaX γ)⁻¹ * Fᵀ + F * (sirisenaX γ)⁻¹ = -(sirisenaB * sirisenaBᵀ) :=
    inv_lyapunov_of_first_ple hunit (sirisenaX_ple γ)
  have hNinv : nestedXInv sirisenaA sirisenaB γ * Fᵀ +
      F * nestedXInv sirisenaA sirisenaB γ = -(sirisenaB * sirisenaBᵀ) :=
    nestedXInv_lyapunov isControllableClosedLHP_sirisena hγ
  have hHurw : F.IsHurwitzStable :=
    isHurwitzStable_sub_half_smul_one_iff.mpr (by rw [spectralAbscissa_sirisenaA]; linarith)
  have hdiff : F * ((sirisenaX γ)⁻¹ - nestedXInv sirisenaA sirisenaB γ) +
      ((sirisenaX γ)⁻¹ - nestedXInv sirisenaA sirisenaB γ) * Fᵀ = 0 := by
    calc
      F * ((sirisenaX γ)⁻¹ - nestedXInv sirisenaA sirisenaB γ) +
          ((sirisenaX γ)⁻¹ - nestedXInv sirisenaA sirisenaB γ) * Fᵀ =
          ((sirisenaX γ)⁻¹ * Fᵀ + F * (sirisenaX γ)⁻¹) -
            (nestedXInv sirisenaA sirisenaB γ * Fᵀ +
              F * nestedXInv sirisenaA sirisenaB γ) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = 0 := by rw [hXinv, hNinv, sub_self]
  exact sub_eq_zero.mp (hHurw.eq_zero_of_mul_add_mul_transpose_eq_zero hdiff)

/-- For every `γ > 0`, the canonical first nested PLE solution `nestedX sirisenaA sirisenaB γ`
equals the explicit polynomial matrix `sirisenaX γ`. -/
theorem nestedX_sirisena_eq {γ : ℝ} (hγ : 0 < γ) :
    nestedX sirisenaA sirisenaB γ = sirisenaX γ := by
  have hunit : IsUnit (sirisenaX γ).det := isUnit_iff_ne_zero.mpr (det_sirisenaX_pos hγ).ne'
  rw [nestedX_eq_inv_nestedXInv, ← inv_sirisenaX_eq_nestedXInv hγ,
    Matrix.nonsing_inv_nonsing_inv _ hunit]

/-- For every `γ > 0`, `(sirisenaY γ)⁻¹ = nestedYInv sirisenaA sirisenaB γ`. -/
theorem inv_sirisenaY_eq_nestedYInv {γ : ℝ} (hγ : 0 < γ) :
    (sirisenaY γ)⁻¹ = nestedYInv sirisenaA sirisenaB γ := by
  have hXeq : nestedX sirisenaA sirisenaB γ = sirisenaX γ := nestedX_sirisena_eq hγ
  set AX : Matrix (Fin 4) (Fin 4) ℝ :=
    sirisenaA + sirisenaB * sirisenaBᵀ * nestedX sirisenaA sirisenaB γ
  set F : Matrix (Fin 4) (Fin 4) ℝ := AX + (γ / 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hunit : IsUnit (sirisenaY γ).det := isUnit_iff_ne_zero.mpr (det_sirisenaY_pos hγ).ne'
  have hYple : AXᵀ * sirisenaY γ + sirisenaY γ * AX -
      sirisenaY γ * sirisenaB * sirisenaBᵀ * sirisenaY γ = -(γ • sirisenaY γ) := by
    simpa only [AX, hXeq] using sirisenaY_ple γ
  have hYinv : (sirisenaY γ)⁻¹ * Fᵀ + F * (sirisenaY γ)⁻¹ = sirisenaB * sirisenaBᵀ :=
    inv_lyapunov_of_second_ple hunit hYple
  have hNinv : nestedYInv sirisenaA sirisenaB γ * Fᵀ +
      F * nestedYInv sirisenaA sirisenaB γ = sirisenaB * sirisenaBᵀ :=
    nestedYInv_lyapunov isControllableClosedLHP_sirisena hγ
  have hnegF : -F = -AX - (γ / 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    dsimp only [F]; abel
  have hHurw : (-F).IsHurwitzStable := by
    rw [hnegF]
    exact isHurwitzStable_neg_sub_half_smul_one_iff.mpr
      (neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt isControllableClosedLHP_sirisena hγ)
  have hdiff : (-F) * ((sirisenaY γ)⁻¹ - nestedYInv sirisenaA sirisenaB γ) +
      ((sirisenaY γ)⁻¹ - nestedYInv sirisenaA sirisenaB γ) * (-F)ᵀ = 0 := by
    have hdiffF : F * ((sirisenaY γ)⁻¹ - nestedYInv sirisenaA sirisenaB γ) +
        ((sirisenaY γ)⁻¹ - nestedYInv sirisenaA sirisenaB γ) * Fᵀ = 0 := by
      calc
        F * ((sirisenaY γ)⁻¹ - nestedYInv sirisenaA sirisenaB γ) +
            ((sirisenaY γ)⁻¹ - nestedYInv sirisenaA sirisenaB γ) * Fᵀ =
            ((sirisenaY γ)⁻¹ * Fᵀ + F * (sirisenaY γ)⁻¹) -
              (nestedYInv sirisenaA sirisenaB γ * Fᵀ +
                F * nestedYInv sirisenaA sirisenaB γ) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        _ = 0 := by rw [hYinv, hNinv, sub_self]
    rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, ← neg_add, hdiffF, neg_zero]
  exact sub_eq_zero.mp (hHurw.eq_zero_of_mul_add_mul_transpose_eq_zero hdiff)

/-- For every `γ > 0`, the canonical second nested PLE solution `nestedY sirisenaA sirisenaB γ`
equals the explicit polynomial matrix `sirisenaY γ`. -/
theorem nestedY_sirisena_eq {γ : ℝ} (hγ : 0 < γ) :
    nestedY sirisenaA sirisenaB γ = sirisenaY γ := by
  have hunit : IsUnit (sirisenaY γ).det := isUnit_iff_ne_zero.mpr (det_sirisenaY_pos hγ).ne'
  rw [nestedY_eq_inv_nestedYInv, ← inv_sirisenaY_eq_nestedYInv hγ,
    Matrix.nonsing_inv_nonsing_inv _ hunit]

/-- For every `γ > 0`, the canonical nested PLE solution `nestedP sirisenaA sirisenaB γ` equals the
explicit polynomial matrix `sirisenaP γ` from Section IV. -/
theorem nestedP_sirisena_eq {γ : ℝ} (hγ : 0 < γ) :
    nestedP sirisenaA sirisenaB γ = sirisenaP γ := by
  rw [nestedP_def, nestedY_sirisena_eq hγ, nestedX_sirisena_eq hγ, sirisenaY_sub_sirisenaX]

end NestedPLEIdentification

/-! ### 4. Positive Definiteness, Algebraic Riccati Identity, Trace, and Closed-Loop Stability -/

section SirisenaProperties

/-- For every `γ > 0`, `sirisenaX γ` is positive definite. -/
theorem posDef_sirisenaX {γ : ℝ} (hγ : 0 < γ) : (sirisenaX γ).PosDef := by
  rw [← nestedX_sirisena_eq hγ]
  exact posDef_nestedX isControllableClosedLHP_sirisena hγ

/-- For every `γ > 0`, `sirisenaY γ` is positive definite. -/
theorem posDef_sirisenaY {γ : ℝ} (hγ : 0 < γ) : (sirisenaY γ).PosDef := by
  rw [← nestedY_sirisena_eq hγ]
  exact posDef_nestedY isControllableClosedLHP_sirisena hγ

/-- For every `γ > 0`, the explicit polynomial matrix `sirisenaP γ` is positive definite. -/
theorem posDef_sirisenaP {γ : ℝ} (hγ : 0 < γ) : (sirisenaP γ).PosDef := by
  rw [← nestedP_sirisena_eq hγ]
  exact posDef_nestedP isControllableClosedLHP_sirisena hγ

/-- For every `γ > 0`, `sirisenaX γ` is the unique positive-definite solution of the first nested
PLE for `(sirisenaA, sirisenaB)`. -/
theorem isFirstNestedPLESolution_sirisenaX {γ : ℝ} (hγ : 0 < γ) :
    IsFirstNestedPLESolution sirisenaA sirisenaB γ (sirisenaX γ) :=
  ⟨posDef_sirisenaX hγ, sirisenaX_ple γ⟩

/-- For every `γ > 0`, `sirisenaY γ` is the unique positive-definite solution of the second nested
PLE for `(sirisenaA, sirisenaB)` with parameter matrix `sirisenaX γ`. -/
theorem isSecondNestedPLESolution_sirisenaY {γ : ℝ} (hγ : 0 < γ) :
    IsSecondNestedPLESolution sirisenaA sirisenaB γ (sirisenaX γ) (sirisenaY γ) :=
  ⟨posDef_sirisenaY hγ, sirisenaY_ple γ⟩

/-- Coupled algebraic Riccati equation satisfied by `sirisenaP γ` for every `γ : ℝ`:
$A^{\mathrm{T}} P(\gamma) + P(\gamma) A - P(\gamma) B B^{\mathrm{T}} P(\gamma) =
-\gamma (X(\gamma) + Y(\gamma))$. -/
theorem sirisenaP_riccati (γ : ℝ) :
    sirisenaAᵀ * sirisenaP γ + sirisenaP γ * sirisenaA -
        sirisenaP γ * sirisenaB * sirisenaBᵀ * sirisenaP γ =
      -(γ • (sirisenaX γ + sirisenaY γ)) := by
  have hXsym : (sirisenaX γ)ᵀ = sirisenaX γ := isSymm_sirisenaX γ
  have hYexp : sirisenaAᵀ * sirisenaY γ + sirisenaY γ * sirisenaA +
      sirisenaX γ * sirisenaB * sirisenaBᵀ * sirisenaY γ +
      sirisenaY γ * sirisenaB * sirisenaBᵀ * sirisenaX γ -
      sirisenaY γ * sirisenaB * sirisenaBᵀ * sirisenaY γ = -(γ • sirisenaY γ) := by
    have h := sirisenaY_ple γ
    have htr : (sirisenaA + sirisenaB * sirisenaBᵀ * sirisenaX γ)ᵀ =
        sirisenaAᵀ + sirisenaX γ * sirisenaB * sirisenaBᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hXsym, Matrix.mul_assoc]
    rw [htr, Matrix.add_mul, Matrix.mul_add] at h
    rw [← h]
    simp only [Matrix.mul_assoc]
    abel
  have hXple := sirisenaX_ple γ
  rw [← sirisenaY_sub_sirisenaX γ]
  calc
    sirisenaAᵀ * (sirisenaY γ - sirisenaX γ) + (sirisenaY γ - sirisenaX γ) * sirisenaA -
        (sirisenaY γ - sirisenaX γ) * sirisenaB * sirisenaBᵀ * (sirisenaY γ - sirisenaX γ) =
        (sirisenaAᵀ * sirisenaY γ + sirisenaY γ * sirisenaA +
          sirisenaX γ * sirisenaB * sirisenaBᵀ * sirisenaY γ +
          sirisenaY γ * sirisenaB * sirisenaBᵀ * sirisenaX γ -
          sirisenaY γ * sirisenaB * sirisenaBᵀ * sirisenaY γ) -
        (sirisenaAᵀ * sirisenaX γ + sirisenaX γ * sirisenaA +
          sirisenaX γ * sirisenaB * sirisenaBᵀ * sirisenaX γ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    _ = -(γ • sirisenaY γ) - γ • sirisenaX γ := by rw [hYexp, hXple]
    _ = -(γ • (sirisenaX γ + sirisenaY γ)) := by rw [smul_add]; abel

/-- Explicit scalar entry `(sirisenaBᵀ * sirisenaP γ * sirisenaB) 0 0 = 8 * γ` for every `γ : ℝ`.
-/
theorem transpose_mul_sirisenaP_mul_apply (γ : ℝ) :
    (sirisenaBᵀ * sirisenaP γ * sirisenaB) 0 0 = 8 * γ := by
  simp [Matrix.mul_apply]

/-- Explicit trace identity `(sirisenaBᵀ * sirisenaP γ * sirisenaB).trace = 8 * γ` for every
`γ : ℝ`, matching `2 * n * γ` at `n = 4`. -/
theorem trace_transpose_mul_sirisenaP_mul (γ : ℝ) :
    (sirisenaBᵀ * sirisenaP γ * sirisenaB).trace = 8 * γ := by
  simpa [Matrix.trace] using transpose_mul_sirisenaP_mul_apply γ

/-- Closed-loop spectrum of `sirisenaA - sirisenaB * sirisenaBᵀ * sirisenaP γ` for `γ > 0`:
every eigenvalue of `sirisenaA` is shifted left by `2 * γ`. -/
theorem eigenvalueMultiset_sub_mul_sirisenaP {γ : ℝ} (hγ : 0 < γ) :
    eigenvalueMultiset (sirisenaA - sirisenaB * sirisenaBᵀ * sirisenaP γ) =
      {-(2 * (γ : ℂ)), -(2 * (γ : ℂ)), -1 + Complex.I - 2 * (γ : ℂ),
        -1 - Complex.I - 2 * (γ : ℂ)} := by
  rw [← nestedP_sirisena_eq hγ,
    eigenvalueMultiset_sub_mul_nestedP isControllableClosedLHP_sirisena hγ,
    eigenvalueMultiset_sirisenaA]
  simp

/-- For every `γ > 0`, the closed-loop drift matrix
`sirisenaA - sirisenaB * sirisenaBᵀ * sirisenaP γ` is Hurwitz stable. -/
theorem isHurwitzStable_sub_mul_sirisenaP {γ : ℝ} (hγ : 0 < γ) :
    (sirisenaA - sirisenaB * sirisenaBᵀ * sirisenaP γ).IsHurwitzStable := by
  rw [← nestedP_sirisena_eq hγ]
  exact isHurwitzStable_sub_mul_nestedP isControllableClosedLHP_sirisena hγ

end SirisenaProperties

end Papers.arxiv_2609_07281
