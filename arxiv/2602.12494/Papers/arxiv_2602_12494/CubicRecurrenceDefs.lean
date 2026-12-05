module
/- Source paper attribution (adapted work):
   Adapted from: Mario DeFranco, "On recurrence relations arising from NRS(2)
   applied to a cubic polynomial", arXiv:2602.12494 (v1),
   https://arxiv.org/abs/2602.12494. Copyright (c) 2026 Mario DeFranco,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization; no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions for NRS(2) Recurrence Relations Applied to a Cubic Polynomial

This module defines the algebraic objects for Section 2 of Mario DeFranco, *On recurrence relations
arising from NRS(2) applied to a cubic polynomial* (`arXiv:2602.12494v1`), under standard Lean
axioms.

For a cubic polynomial $f(z) = (1 - u_1 z)(1 - u_2 z)(1 - u_3 z) = \sum_{i=0}^3 a_i z^i$ with
$a_0 = 1$, we define the NRS(2) auxiliary functions $f_0, f_1$, their $2 \times 2$ Jacobian matrix
(together with a formal partial-derivative bridge to `MvPolynomial.pderiv`), and the Newton
iteration starting from $(-a_1 / a_2, -a_1 / a_2)$. We then define the original polynomial error
recurrences, the modified polynomial error recurrences under the polynomial change of variables
$u_3 \mapsto u_1 u_2 u_3$ together with their exact factorization identities, and the modified
leading coefficient sequences in $\mathbb{Z}[u_1, u_2]$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2602_12494`:

- **Cubic polynomial from reciprocal zeros**:
  - `cubicFromRecipZeros`, `cubicFromRecipZeros_def`, `coeff_cubicFromRecipZeros_zero`,
    `coeff_cubicFromRecipZeros_one`, `coeff_cubicFromRecipZeros_two`,
    `coeff_cubicFromRecipZeros_three`, `coeff_cubicFromRecipZeros_of_three_lt`,
    `cubicFromRecipZeros_eq_sum`.
- **NRS(2) auxiliary functions, Jacobian, and Newton iteration**:
  - `nrs2Aux0`, `nrs2Aux0_def`, `nrs2Aux1`, `nrs2Aux1_def`, `nrs2AuxPoly0`, `nrs2AuxPoly0_def`,
    `nrs2AuxPoly1`, `nrs2AuxPoly1_def`, `nrs2AuxPoly`, `nrs2AuxPoly_def`, `nrs2AuxPoly_zero`,
    `nrs2AuxPoly_one`, `eval_nrs2AuxPoly0`, `eval_nrs2AuxPoly1`, `nrs2Jacobian`,
    `nrs2Jacobian_def`, `nrs2Jacobian_zero_zero`, `nrs2Jacobian_zero_one`,
    `nrs2Jacobian_one_zero`, `nrs2Jacobian_one_one`, `nrs2Jacobian_eq_eval_pderiv`,
    `nrs2Jacobian_eq_of_eval_pderiv`, `nrs2Step`, `nrs2Step_def`, `nrs2Step_apply`, `nrs2Iter`,
    `nrs2Iter_def`, `nrs2Iter_zero`, `nrs2Iter_succ`, `nrs2Iter_zero_zero`, `nrs2Iter_zero_one`.
- **Original and modified error recurrences, change of variables, and leading coefficients**:
  - `nrs2ErrOrigZero`, `nrs2ErrOrigOne`, `nrs2ErrOrigNegOne`, and their `_zero`/`_succ` lemmas.
  - `nrs2ErrModZero`, `nrs2ErrModOne`, `nrs2ErrModNegOne`, and their `_zero`/`_succ` lemmas.
  - `substU`, `substU_def`, `substU_C`, `substU_X_zero`, `substU_X_one`, `substU_X_two`,
    `substU_nrs2ErrOrigZero`, `substU_nrs2ErrOrigOne`, `substU_nrs2ErrOrigNegOne`.
  - `nrs2ErrLeadZero`, `nrs2ErrLeadZero_def`, `nrs2ErrLeadOne`, `nrs2ErrLeadOne_def`,
    `nrs2ErrLeadNegOne`, `nrs2ErrLeadNegOne_def`.

## Source correspondence

- Section 2 (`\label{rr}`, `lines 68–205` of `NRS_m=2_deg_3_leading_coeff-2.tex`):
  - Cubic polynomial expansion (`lines 69–73`): `cubicFromRecipZeros`,
    `cubicFromRecipZeros_eq_sum`.
  - Auxiliary functions and NRS(2) iteration (`\label{NRS2 rr}`, `lines 80–97`):
    `nrs2Aux0`, `nrs2Aux1`, `nrs2Jacobian`, `nrs2Jacobian_eq_eval_pderiv`, `nrs2Step`, `nrs2Iter`.
  - Original recurrence relations (`\label{orr}`, `lines 105–128`):
    `nrs2ErrOrigZero`, `nrs2ErrOrigOne`, `nrs2ErrOrigNegOne`.
  - Variable substitutions and modified recurrence relations (`\label{mrr}`, `lines 130–175`):
    `substU_nrs2ErrOrigZero`, `substU_nrs2ErrOrigOne`, `substU_nrs2ErrOrigNegOne`,
    `nrs2ErrModZero`, `nrs2ErrModOne`, `nrs2ErrModNegOne`.
  - Leading coefficients (`\label{mlcr}`, `lines 189–205`):
    `nrs2ErrLeadZero`, `nrs2ErrLeadOne`, `nrs2ErrLeadNegOne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12494

section Cubic

open Polynomial

variable {R : Type*} [CommRing R]

/-- The cubic polynomial $(1 - u_1 X)(1 - u_2 X)(1 - u_3 X)$ with constant term $1$ and reciprocal
zeros $u_1, u_2, u_3$. -/
noncomputable def cubicFromRecipZeros (u₁ u₂ u₃ : R) : Polynomial R :=
  (1 - C u₁ * X) * (1 - C u₂ * X) * (1 - C u₃ * X)

/-- Definitional unfolding of `cubicFromRecipZeros`. -/
theorem cubicFromRecipZeros_def (u₁ u₂ u₃ : R) :
    cubicFromRecipZeros u₁ u₂ u₃ = (1 - C u₁ * X) * (1 - C u₂ * X) * (1 - C u₃ * X) := by rfl

private lemma cubicFromRecipZeros_expand (u₁ u₂ u₃ : R) :
    cubicFromRecipZeros u₁ u₂ u₃ =
      C 1 + C (-(u₁ + u₂ + u₃)) * X + C (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) * X ^ 2 +
        C (-(u₁ * u₂ * u₃)) * X ^ 3 := by
  rw [cubicFromRecipZeros_def]; simp only [map_one, map_neg, map_add, map_mul]; ring

@[simp, grind =]
theorem coeff_cubicFromRecipZeros_zero (u₁ u₂ u₃ : R) :
    (cubicFromRecipZeros u₁ u₂ u₃).coeff 0 = 1 := by
  rw [cubicFromRecipZeros_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp

@[simp, grind =]
theorem coeff_cubicFromRecipZeros_one (u₁ u₂ u₃ : R) :
    (cubicFromRecipZeros u₁ u₂ u₃).coeff 1 = -(u₁ + u₂ + u₃) := by
  rw [cubicFromRecipZeros_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp

@[simp, grind =]
theorem coeff_cubicFromRecipZeros_two (u₁ u₂ u₃ : R) :
    (cubicFromRecipZeros u₁ u₂ u₃).coeff 2 = u₁ * u₂ + u₁ * u₃ + u₂ * u₃ := by
  rw [cubicFromRecipZeros_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp

@[simp, grind =]
theorem coeff_cubicFromRecipZeros_three (u₁ u₂ u₃ : R) :
    (cubicFromRecipZeros u₁ u₂ u₃).coeff 3 = -(u₁ * u₂ * u₃) := by
  rw [cubicFromRecipZeros_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp

@[simp, grind =]
theorem coeff_cubicFromRecipZeros_of_three_lt (u₁ u₂ u₃ : R) {n : ℕ} (hn : 3 < n) :
    (cubicFromRecipZeros u₁ u₂ u₃).coeff n = 0 := by
  rw [cubicFromRecipZeros_expand]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have h0 : n ≠ 0 := by omega
  have h1 : 1 ≠ n := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  simp [h0, h1, h2, h3]

/-- Expansion of `cubicFromRecipZeros u₁ u₂ u₃` into $\sum_{i=0}^3 a_i X^i$. -/
theorem cubicFromRecipZeros_eq_sum (u₁ u₂ u₃ : R) :
    cubicFromRecipZeros u₁ u₂ u₃ =
      ∑ i ∈ Finset.range 4, C ((cubicFromRecipZeros u₁ u₂ u₃).coeff i) * X ^ i := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [coeff_cubicFromRecipZeros_zero, coeff_cubicFromRecipZeros_one,
    coeff_cubicFromRecipZeros_two, coeff_cubicFromRecipZeros_three, pow_zero, mul_one, pow_one]
  exact cubicFromRecipZeros_expand u₁ u₂ u₃

end Cubic

section NRS2

variable {K : Type*} [Field K]

/-- First NRS(2) auxiliary function $f_0(x_0, x_1) = x_0 + \frac{a_1}{a_2} + x_0^2 \frac{a_3}{a_2}
+ x_1 \frac{a_0 a_3}{a_1 a_2}$ for a cubic polynomial. -/
def nrs2Aux0 (a₀ a₁ a₂ a₃ x₀ x₁ : K) : K :=
  x₀ + a₁ / a₂ + x₀ ^ 2 * (a₃ / a₂) + x₁ * ((a₀ * a₃) / (a₁ * a₂))

/-- Definitional unfolding of `nrs2Aux0`. -/
theorem nrs2Aux0_def (a₀ a₁ a₂ a₃ x₀ x₁ : K) :
    nrs2Aux0 a₀ a₁ a₂ a₃ x₀ x₁ =
      x₀ + a₁ / a₂ + x₀ ^ 2 * (a₃ / a₂) + x₁ * ((a₀ * a₃) / (a₁ * a₂)) := by rfl

/-- Second NRS(2) auxiliary function $f_1(x_0, x_1) = x_1 + \frac{a_1}{a_2}
+ x_0 x_1 \frac{a_3}{a_2}$ for a cubic polynomial. -/
def nrs2Aux1 (a₁ a₂ a₃ x₀ x₁ : K) : K :=
  x₁ + a₁ / a₂ + x₀ * x₁ * (a₃ / a₂)

/-- Definitional unfolding of `nrs2Aux1`. -/
theorem nrs2Aux1_def (a₁ a₂ a₃ x₀ x₁ : K) :
    nrs2Aux1 a₁ a₂ a₃ x₀ x₁ = x₁ + a₁ / a₂ + x₀ * x₁ * (a₃ / a₂) := by rfl

/-- Bivariate polynomial representation of $f_0$ in `MvPolynomial (Fin 2) K`. -/
noncomputable def nrs2AuxPoly0 (a₀ a₁ a₂ a₃ : K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 + MvPolynomial.C (a₁ / a₂) + MvPolynomial.X 0 ^ 2 * MvPolynomial.C (a₃ / a₂) +
    MvPolynomial.X 1 * MvPolynomial.C ((a₀ * a₃) / (a₁ * a₂))

/-- Definitional unfolding of `nrs2AuxPoly0`. -/
theorem nrs2AuxPoly0_def (a₀ a₁ a₂ a₃ : K) :
    nrs2AuxPoly0 a₀ a₁ a₂ a₃ =
      MvPolynomial.X 0 + MvPolynomial.C (a₁ / a₂) +
        MvPolynomial.X 0 ^ 2 * MvPolynomial.C (a₃ / a₂) +
        MvPolynomial.X 1 * MvPolynomial.C ((a₀ * a₃) / (a₁ * a₂)) := by rfl

/-- Bivariate polynomial representation of $f_1$ in `MvPolynomial (Fin 2) K`. -/
noncomputable def nrs2AuxPoly1 (a₁ a₂ a₃ : K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 1 + MvPolynomial.C (a₁ / a₂) +
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.C (a₃ / a₂)

/-- Definitional unfolding of `nrs2AuxPoly1`. -/
theorem nrs2AuxPoly1_def (a₁ a₂ a₃ : K) :
    nrs2AuxPoly1 a₁ a₂ a₃ =
      MvPolynomial.X 1 + MvPolynomial.C (a₁ / a₂) +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.C (a₃ / a₂) := by rfl

/-- Indexed pair `(nrs2AuxPoly0, nrs2AuxPoly1)` in `MvPolynomial (Fin 2) K`. -/
noncomputable def nrs2AuxPoly (a₀ a₁ a₂ a₃ : K) : Fin 2 → MvPolynomial (Fin 2) K
  | 0 => nrs2AuxPoly0 a₀ a₁ a₂ a₃
  | 1 => nrs2AuxPoly1 a₁ a₂ a₃

/-- Definitional unfolding of `nrs2AuxPoly`. -/
theorem nrs2AuxPoly_def (a₀ a₁ a₂ a₃ : K) (i : Fin 2) :
    nrs2AuxPoly a₀ a₁ a₂ a₃ i =
      match i with | 0 => nrs2AuxPoly0 a₀ a₁ a₂ a₃ | 1 => nrs2AuxPoly1 a₁ a₂ a₃ := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem nrs2AuxPoly_zero (a₀ a₁ a₂ a₃ : K) :
    nrs2AuxPoly a₀ a₁ a₂ a₃ 0 = nrs2AuxPoly0 a₀ a₁ a₂ a₃ := by rfl

@[simp, grind =]
theorem nrs2AuxPoly_one (a₀ a₁ a₂ a₃ : K) :
    nrs2AuxPoly a₀ a₁ a₂ a₃ 1 = nrs2AuxPoly1 a₁ a₂ a₃ := by rfl

@[simp, grind =]
theorem eval_nrs2AuxPoly0 (a₀ a₁ a₂ a₃ x₀ x₁ : K) :
    MvPolynomial.eval ![x₀, x₁] (nrs2AuxPoly0 a₀ a₁ a₂ a₃) = nrs2Aux0 a₀ a₁ a₂ a₃ x₀ x₁ := by
  simp [nrs2AuxPoly0_def, nrs2Aux0_def]

@[simp, grind =]
theorem eval_nrs2AuxPoly1 (a₁ a₂ a₃ x₀ x₁ : K) :
    MvPolynomial.eval ![x₀, x₁] (nrs2AuxPoly1 a₁ a₂ a₃) = nrs2Aux1 a₁ a₂ a₃ x₀ x₁ := by
  simp [nrs2AuxPoly1_def, nrs2Aux1_def]

/-- The $2 \times 2$ Jacobian matrix of the NRS(2) auxiliary functions $(f_0, f_1)$ evaluated at
$(x_0, x_1)$. -/
def nrs2Jacobian (a₀ a₁ a₂ a₃ x₀ x₁ : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 + 2 * x₀ * (a₃ / a₂)
    | 0, 1 => (a₀ * a₃) / (a₁ * a₂)
    | 1, 0 => x₁ * (a₃ / a₂)
    | 1, 1 => 1 + x₀ * (a₃ / a₂)

/-- Definitional unfolding of `nrs2Jacobian`. -/
theorem nrs2Jacobian_def (a₀ a₁ a₂ a₃ x₀ x₁ : K) :
    nrs2Jacobian a₀ a₁ a₂ a₃ x₀ x₁ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 + 2 * x₀ * (a₃ / a₂)
        | 0, 1 => (a₀ * a₃) / (a₁ * a₂)
        | 1, 0 => x₁ * (a₃ / a₂)
        | 1, 1 => 1 + x₀ * (a₃ / a₂) := by rfl

@[simp, grind =]
theorem nrs2Jacobian_zero_zero (a₀ a₁ a₂ a₃ x₀ x₁ : K) :
    nrs2Jacobian a₀ a₁ a₂ a₃ x₀ x₁ 0 0 = 1 + 2 * x₀ * (a₃ / a₂) := by rfl

@[simp, grind =]
theorem nrs2Jacobian_zero_one (a₀ a₁ a₂ a₃ x₀ x₁ : K) :
    nrs2Jacobian a₀ a₁ a₂ a₃ x₀ x₁ 0 1 = (a₀ * a₃) / (a₁ * a₂) := by rfl

@[simp, grind =]
theorem nrs2Jacobian_one_zero (a₀ a₁ a₂ a₃ x₀ x₁ : K) :
    nrs2Jacobian a₀ a₁ a₂ a₃ x₀ x₁ 1 0 = x₁ * (a₃ / a₂) := by rfl

@[simp, grind =]
theorem nrs2Jacobian_one_one (a₀ a₁ a₂ a₃ x₀ x₁ : K) :
    nrs2Jacobian a₀ a₁ a₂ a₃ x₀ x₁ 1 1 = 1 + x₀ * (a₃ / a₂) := by rfl

/-- Every entry $(i, j)$ of `nrs2Jacobian` equals the formal partial derivative
`MvPolynomial.pderiv j` of the $i$-th bivariate NRS(2) auxiliary polynomial evaluated at
$(x_0, x_1)$. -/
theorem nrs2Jacobian_eq_eval_pderiv (a₀ a₁ a₂ a₃ x₀ x₁ : K) (i j : Fin 2) :
    nrs2Jacobian a₀ a₁ a₂ a₃ x₀ x₁ i j =
      MvPolynomial.eval ![x₀, x₁] (MvPolynomial.pderiv j (nrs2AuxPoly a₀ a₁ a₂ a₃ i)) := by
  fin_cases i <;> fin_cases j <;> simp [nrs2AuxPoly0_def, nrs2AuxPoly1_def] <;> ring

/-- Matrix-level identity expressing `nrs2Jacobian` as the evaluated formal Jacobian matrix of
`nrs2AuxPoly`. -/
theorem nrs2Jacobian_eq_of_eval_pderiv (a₀ a₁ a₂ a₃ x₀ x₁ : K) :
    nrs2Jacobian a₀ a₁ a₂ a₃ x₀ x₁ =
      Matrix.of fun i j ↦
        MvPolynomial.eval ![x₀, x₁] (MvPolynomial.pderiv j (nrs2AuxPoly a₀ a₁ a₂ a₃ i)) := by
  ext i j; exact nrs2Jacobian_eq_eval_pderiv a₀ a₁ a₂ a₃ x₀ x₁ i j

/-- One step of the NRS(2) Newton iteration for a cubic polynomial:
$c \mapsto c - J(c_0, c_1)^{-1} (f_0(c_0, c_1), f_1(c_0, c_1))$. -/
noncomputable def nrs2Step (a₀ a₁ a₂ a₃ : K) (c : Fin 2 → K) : Fin 2 → K :=
  c - (nrs2Jacobian a₀ a₁ a₂ a₃ (c 0) (c 1))⁻¹.mulVec
    ![nrs2Aux0 a₀ a₁ a₂ a₃ (c 0) (c 1), nrs2Aux1 a₁ a₂ a₃ (c 0) (c 1)]

/-- Definitional unfolding of `nrs2Step`. -/
theorem nrs2Step_def (a₀ a₁ a₂ a₃ : K) (c : Fin 2 → K) :
    nrs2Step a₀ a₁ a₂ a₃ c =
      c - (nrs2Jacobian a₀ a₁ a₂ a₃ (c 0) (c 1))⁻¹.mulVec
        ![nrs2Aux0 a₀ a₁ a₂ a₃ (c 0) (c 1), nrs2Aux1 a₁ a₂ a₃ (c 0) (c 1)] := by rfl

@[simp, grind =]
theorem nrs2Step_apply (a₀ a₁ a₂ a₃ : K) (c : Fin 2 → K) (i : Fin 2) :
    nrs2Step a₀ a₁ a₂ a₃ c i =
      c i - (nrs2Jacobian a₀ a₁ a₂ a₃ (c 0) (c 1))⁻¹.mulVec
        ![nrs2Aux0 a₀ a₁ a₂ a₃ (c 0) (c 1), nrs2Aux1 a₁ a₂ a₃ (c 0) (c 1)] i := by rfl

/-- Sequence of NRS(2) Newton iterates starting from $(-a_1 / a_2, -a_1 / a_2)$. -/
noncomputable def nrs2Iter (a₀ a₁ a₂ a₃ : K) : ℕ → Fin 2 → K
  | 0 => ![-a₁ / a₂, -a₁ / a₂]
  | n + 1 => nrs2Step a₀ a₁ a₂ a₃ (nrs2Iter a₀ a₁ a₂ a₃ n)

/-- Definitional unfolding of `nrs2Iter` by cases on the iteration index. -/
theorem nrs2Iter_def (a₀ a₁ a₂ a₃ : K) (n : ℕ) :
    nrs2Iter a₀ a₁ a₂ a₃ n =
      match n with
      | 0 => ![-a₁ / a₂, -a₁ / a₂]
      | m + 1 => nrs2Step a₀ a₁ a₂ a₃ (nrs2Iter a₀ a₁ a₂ a₃ m) := by cases n <;> rfl

@[simp, grind =]
theorem nrs2Iter_zero (a₀ a₁ a₂ a₃ : K) :
    nrs2Iter a₀ a₁ a₂ a₃ 0 = ![-a₁ / a₂, -a₁ / a₂] := by rfl

@[simp, grind =]
theorem nrs2Iter_succ (a₀ a₁ a₂ a₃ : K) (n : ℕ) :
    nrs2Iter a₀ a₁ a₂ a₃ (n + 1) = nrs2Step a₀ a₁ a₂ a₃ (nrs2Iter a₀ a₁ a₂ a₃ n) := by rfl

/-- Zeroth coordinate of the initial NRS(2) iterate `nrs2Iter a₀ a₁ a₂ a₃ 0`. -/
theorem nrs2Iter_zero_zero (a₀ a₁ a₂ a₃ : K) : nrs2Iter a₀ a₁ a₂ a₃ 0 0 = -a₁ / a₂ := by rfl

/-- First coordinate of the initial NRS(2) iterate `nrs2Iter a₀ a₁ a₂ a₃ 0`. -/
theorem nrs2Iter_zero_one (a₀ a₁ a₂ a₃ : K) : nrs2Iter a₀ a₁ a₂ a₃ 0 1 = -a₁ / a₂ := by rfl

end NRS2

section Recurrences

open MvPolynomial

/-! ### Original Recurrence Relations -/

private noncomputable def nrs2ErrOrigTuple :
    ℕ → MvPolynomial (Fin 3) ℤ × MvPolynomial (Fin 3) ℤ × MvPolynomial (Fin 3) ℤ
  | 0 =>
    ((X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) * X 2,
      (X 0 + X 1) * X 2 * (X 0 + X 1 + X 2),
      X 0 * X 1 * (X 0 * X 1 + X 0 * X 2 + X 1 * X 2))
  | n + 1 =>
    let t := nrs2ErrOrigTuple n
    let e₀ := t.1; let e₁ := t.2.1; let eₘ₁ := t.2.2
    (-X 0 * X 1 * X 2 ^ 2 * e₀ * eₘ₁ * e₁ +
        X 0 * X 1 * X 2 * (X 0 + X 1 + X 2) * e₀ ^ 2 * eₘ₁ +
        X 0 * X 1 * X 2 ^ 2 * (X 0 + X 1 + X 2) * e₀ ^ 3,
      X 2 * (X 0 + X 1 + X 2) * (X 0 * X 1 - X 0 * X 2 - X 1 * X 2) * e₀ * e₁ * eₘ₁ +
        X 2 ^ 2 * (X 0 + X 1 + X 2) ^ 2 * e₀ ^ 2 * eₘ₁ +
        X 0 * X 1 * X 2 ^ 2 * (X 0 + X 1 + X 2) * e₀ ^ 2 * e₁,
      eₘ₁ * ((X 0 - X 2) * (X 1 - X 2) * (X 0 + X 1 + X 2) * eₘ₁ ^ 2 -
        X 0 * X 1 * X 2 ^ 2 * e₁ * eₘ₁ +
        X 2 * (X 0 + X 1 + X 2) * (3 * X 0 * X 1 - X 0 * X 2 - X 1 * X 2) * e₀ * eₘ₁ +
        2 * X 0 * X 1 * X 2 ^ 2 * (X 0 + X 1 + X 2) * e₀ ^ 2))

/-- Original numerator polynomial $\mathrm{err}(n, 0) \in \mathbb{Z}[u_1, u_2, u_3]$. -/
noncomputable def nrs2ErrOrigZero (n : ℕ) : MvPolynomial (Fin 3) ℤ := (nrs2ErrOrigTuple n).1

/-- Original numerator polynomial $\mathrm{err}(n, 1) \in \mathbb{Z}[u_1, u_2, u_3]$. -/
noncomputable def nrs2ErrOrigOne (n : ℕ) : MvPolynomial (Fin 3) ℤ := (nrs2ErrOrigTuple n).2.1

/-- Original denominator polynomial $\mathrm{err}(n, -1) \in \mathbb{Z}[u_1, u_2, u_3]$. -/
noncomputable def nrs2ErrOrigNegOne (n : ℕ) : MvPolynomial (Fin 3) ℤ := (nrs2ErrOrigTuple n).2.2

@[simp, grind =]
theorem nrs2ErrOrigZero_zero : nrs2ErrOrigZero 0 = (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) * X 2 := by rfl

@[simp, grind =]
theorem nrs2ErrOrigOne_zero : nrs2ErrOrigOne 0 = (X 0 + X 1) * X 2 * (X 0 + X 1 + X 2) := by rfl

@[simp, grind =]
theorem nrs2ErrOrigNegOne_zero :
    nrs2ErrOrigNegOne 0 = X 0 * X 1 * (X 0 * X 1 + X 0 * X 2 + X 1 * X 2) := by rfl

@[simp, grind =]
theorem nrs2ErrOrigZero_succ (n : ℕ) :
    nrs2ErrOrigZero (n + 1) =
      -X 0 * X 1 * X 2 ^ 2 * nrs2ErrOrigZero n * nrs2ErrOrigNegOne n * nrs2ErrOrigOne n +
        X 0 * X 1 * X 2 * (X 0 + X 1 + X 2) * nrs2ErrOrigZero n ^ 2 * nrs2ErrOrigNegOne n +
        X 0 * X 1 * X 2 ^ 2 * (X 0 + X 1 + X 2) * nrs2ErrOrigZero n ^ 3 := by rfl

@[simp, grind =]
theorem nrs2ErrOrigOne_succ (n : ℕ) :
    nrs2ErrOrigOne (n + 1) =
      X 2 * (X 0 + X 1 + X 2) * (X 0 * X 1 - X 0 * X 2 - X 1 * X 2) *
          nrs2ErrOrigZero n * nrs2ErrOrigOne n * nrs2ErrOrigNegOne n +
        X 2 ^ 2 * (X 0 + X 1 + X 2) ^ 2 * nrs2ErrOrigZero n ^ 2 * nrs2ErrOrigNegOne n +
        X 0 * X 1 * X 2 ^ 2 * (X 0 + X 1 + X 2) * nrs2ErrOrigZero n ^ 2 * nrs2ErrOrigOne n := by
  rfl

@[simp, grind =]
theorem nrs2ErrOrigNegOne_succ (n : ℕ) :
    nrs2ErrOrigNegOne (n + 1) =
      nrs2ErrOrigNegOne n *
        ((X 0 - X 2) * (X 1 - X 2) * (X 0 + X 1 + X 2) * nrs2ErrOrigNegOne n ^ 2 -
          X 0 * X 1 * X 2 ^ 2 * nrs2ErrOrigOne n * nrs2ErrOrigNegOne n +
          X 2 * (X 0 + X 1 + X 2) * (3 * X 0 * X 1 - X 0 * X 2 - X 1 * X 2) *
            nrs2ErrOrigZero n * nrs2ErrOrigNegOne n +
          2 * X 0 * X 1 * X 2 ^ 2 * (X 0 + X 1 + X 2) * nrs2ErrOrigZero n ^ 2) := by rfl

/-! ### Modified Recurrence Relations and Change of Variables -/

private noncomputable def nrs2ErrModTuple :
    ℕ → Polynomial (MvPolynomial (Fin 2) ℤ) ×
      Polynomial (MvPolynomial (Fin 2) ℤ) × Polynomial (MvPolynomial (Fin 2) ℤ)
  | 0 =>
    (Polynomial.C (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2),
      Polynomial.C (X 0 + X 1),
      1 + Polynomial.X * Polynomial.C (X 0 + X 1))
  | n + 1 =>
    let t := nrs2ErrModTuple n
    let e₀ := t.1; let e₁ := t.2.1; let eₘ₁ := t.2.2
    (e₀ * (eₘ₁ * e₀ - eₘ₁ * e₁ * Polynomial.C (X 0 * X 1) * Polynomial.X +
        e₀ ^ 2 * Polynomial.X ^ (2 ^ (1 + n))),
      e₀ * (eₘ₁ * e₁ + eₘ₁ * e₀ * Polynomial.X -
        eₘ₁ * e₁ * Polynomial.C (X 0 + X 1) * Polynomial.X +
        e₀ * e₁ * Polynomial.X ^ (2 ^ (1 + n))),
      eₘ₁ * (eₘ₁ ^ 2 - eₘ₁ ^ 2 * Polynomial.C (X 0 + X 1) * Polynomial.X +
        eₘ₁ ^ 2 * Polynomial.C (X 0 * X 1) * Polynomial.X ^ 2 +
        3 * eₘ₁ * e₀ * Polynomial.X ^ (2 ^ (1 + n)) +
        2 * e₀ ^ 2 * Polynomial.X ^ (2 ^ (2 + n)) -
        eₘ₁ * e₀ * Polynomial.C (X 0 + X 1) * Polynomial.X ^ (1 + 2 ^ (1 + n)) -
        eₘ₁ * e₁ * Polynomial.C (X 0 * X 1) * Polynomial.X ^ (1 + 2 ^ (1 + n))))

/-- Modified polynomial $\mathrm{err}'(n, 0) \in \mathbb{Z}[u_1, u_2][u_3]$. -/
noncomputable def nrs2ErrModZero (n : ℕ) : Polynomial (MvPolynomial (Fin 2) ℤ) :=
  (nrs2ErrModTuple n).1

/-- Modified polynomial $\mathrm{err}'(n, 1) \in \mathbb{Z}[u_1, u_2][u_3]$. -/
noncomputable def nrs2ErrModOne (n : ℕ) : Polynomial (MvPolynomial (Fin 2) ℤ) :=
  (nrs2ErrModTuple n).2.1

/-- Modified polynomial $\mathrm{err}'(n, -1) \in \mathbb{Z}[u_1, u_2][u_3]$. -/
noncomputable def nrs2ErrModNegOne (n : ℕ) : Polynomial (MvPolynomial (Fin 2) ℤ) :=
  (nrs2ErrModTuple n).2.2

@[simp, grind =]
theorem nrs2ErrModZero_zero :
    nrs2ErrModZero 0 = Polynomial.C (X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2) := by rfl

@[simp, grind =]
theorem nrs2ErrModOne_zero : nrs2ErrModOne 0 = Polynomial.C (X 0 + X 1) := by rfl

@[simp, grind =]
theorem nrs2ErrModNegOne_zero :
    nrs2ErrModNegOne 0 = 1 + Polynomial.X * Polynomial.C (X 0 + X 1) := by rfl

@[simp, grind =]
theorem nrs2ErrModZero_succ (n : ℕ) :
    nrs2ErrModZero (n + 1) =
      nrs2ErrModZero n *
        (nrs2ErrModNegOne n * nrs2ErrModZero n -
          nrs2ErrModNegOne n * nrs2ErrModOne n * Polynomial.C (X 0 * X 1) * Polynomial.X +
          nrs2ErrModZero n ^ 2 * Polynomial.X ^ (2 ^ (1 + n))) := by rfl

@[simp, grind =]
theorem nrs2ErrModOne_succ (n : ℕ) :
    nrs2ErrModOne (n + 1) =
      nrs2ErrModZero n *
        (nrs2ErrModNegOne n * nrs2ErrModOne n +
          nrs2ErrModNegOne n * nrs2ErrModZero n * Polynomial.X -
          nrs2ErrModNegOne n * nrs2ErrModOne n * Polynomial.C (X 0 + X 1) * Polynomial.X +
          nrs2ErrModZero n * nrs2ErrModOne n * Polynomial.X ^ (2 ^ (1 + n))) := by rfl

@[simp, grind =]
theorem nrs2ErrModNegOne_succ (n : ℕ) :
    nrs2ErrModNegOne (n + 1) =
      nrs2ErrModNegOne n *
        (nrs2ErrModNegOne n ^ 2 -
          nrs2ErrModNegOne n ^ 2 * Polynomial.C (X 0 + X 1) * Polynomial.X +
          nrs2ErrModNegOne n ^ 2 * Polynomial.C (X 0 * X 1) * Polynomial.X ^ 2 +
          3 * nrs2ErrModNegOne n * nrs2ErrModZero n * Polynomial.X ^ (2 ^ (1 + n)) +
          2 * nrs2ErrModZero n ^ 2 * Polynomial.X ^ (2 ^ (2 + n)) -
          nrs2ErrModNegOne n * nrs2ErrModZero n *
            Polynomial.C (X 0 + X 1) * Polynomial.X ^ (1 + 2 ^ (1 + n)) -
          nrs2ErrModNegOne n * nrs2ErrModOne n *
            Polynomial.C (X 0 * X 1) * Polynomial.X ^ (1 + 2 ^ (1 + n))) := by rfl

/-- Ring homomorphism $\mathbb{Z}[u_1, u_2, u_3] \to \mathbb{Z}[u_1, u_2][u_3]$ implementing the
change of variables $u_1 \mapsto u_1$, $u_2 \mapsto u_2$, $u_3 \mapsto u_1 u_2 u_3$. -/
noncomputable def substU : MvPolynomial (Fin 3) ℤ →+* Polynomial (MvPolynomial (Fin 2) ℤ) :=
  eval₂Hom (Polynomial.C.comp C)
    ![Polynomial.C (X 0), Polynomial.C (X 1), Polynomial.C (X 0 * X 1) * Polynomial.X]

/-- Definitional unfolding of `substU`. -/
theorem substU_def :
    substU =
      eval₂Hom (Polynomial.C.comp C)
        ![Polynomial.C (X 0), Polynomial.C (X 1), Polynomial.C (X 0 * X 1) * Polynomial.X] := by
  rfl

/-- Action of `substU` on integer constants. -/
@[grind =]
theorem substU_C (c : ℤ) : substU (C c) = Polynomial.C (C c) := by simp [substU_def]

@[simp, grind =]
theorem substU_X_zero : substU (X 0) = Polynomial.C (X 0) := by simp [substU_def]

@[simp, grind =]
theorem substU_X_one : substU (X 1) = Polynomial.C (X 1) := by simp [substU_def]

@[simp, grind =]
theorem substU_X_two : substU (X 2) = Polynomial.C (X 0 * X 1) * Polynomial.X := by
  simp [substU_def]

private lemma two_mul_three_pow_sub_one_div_two (n : ℕ) : 2 * ((3 ^ n - 1) / 2) + 1 = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega

private lemma two_pow_pos_aux (n : ℕ) : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)

private theorem substU_nrs2ErrOrig_all (n : ℕ) :
    let S : Polynomial (MvPolynomial (Fin 2) ℤ) :=
      Polynomial.C (X 0 + X 1) + Polynomial.C (X 0 * X 1) * Polynomial.X
    let P : Polynomial (MvPolynomial (Fin 2) ℤ) := Polynomial.C (X 0 * X 1)
    substU (nrs2ErrOrigZero n) =
        S ^ ((3 ^ n - 1) / 2) * P ^ ((5 * 3 ^ n - 3) / 2) *
          Polynomial.X ^ (2 ^ (n + 1) - 1) * nrs2ErrModZero n ∧
      substU (nrs2ErrOrigOne n) =
        S ^ ((3 ^ n + 1) / 2) * P ^ ((5 * 3 ^ n - 3) / 2) *
          Polynomial.X ^ (2 ^ (n + 1) - 1) * nrs2ErrModOne n ∧
      substU (nrs2ErrOrigNegOne n) =
        S ^ ((3 ^ n - 1) / 2) * P ^ ((5 * 3 ^ n - 1) / 2) * nrs2ErrModNegOne n := by
  intro S P
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [S, P, nrs2ErrOrigZero_zero, nrs2ErrOrigOne_zero, nrs2ErrOrigNegOne_zero,
        nrs2ErrModZero_zero, nrs2ErrModOne_zero, nrs2ErrModNegOne_zero, map_mul, map_add,
        map_pow, substU_X_zero, substU_X_one, substU_X_two] <;>
      ring
  | succ n ih =>
    obtain ⟨ih0, ih1, ihm1⟩ := ih
    set a := (3 ^ n - 1) / 2
    set m := 2 ^ n - 1
    have h3 : 3 ^ n = 2 * a + 1 := (two_mul_three_pow_sub_one_div_two n).symm
    have h3s : 3 ^ (n + 1) = 6 * a + 3 := by have : 3 ^ (n + 1) = 3 * 3 ^ n := (by ring); omega
    have h2 : 2 ^ n = m + 1 := by have := two_pow_pos_aux n; omega
    have ha1 : (3 ^ n + 1) / 2 = a + 1 := by omega
    have hc : (5 * 3 ^ n - 3) / 2 = a * 5 + 1 := by omega
    have hd : (5 * 3 ^ n - 1) / 2 = a * 5 + 2 := by omega
    have ha_s : (3 ^ (n + 1) - 1) / 2 = a * 3 + 1 := by omega
    have hb_s : (3 ^ (n + 1) + 1) / 2 = a * 3 + 2 := by omega
    have hc_s : (5 * 3 ^ (n + 1) - 3) / 2 = a * 15 + 6 := by omega
    have hd_s : (5 * 3 ^ (n + 1) - 1) / 2 = a * 15 + 7 := by omega
    have hp : 2 ^ (n + 1) - 1 = m * 2 + 1 := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := (by ring); omega
    have hp_s : 2 ^ (n + 1 + 1) - 1 = m * 4 + 3 := by
      have : 2 ^ (n + 1 + 1) = 4 * 2 ^ n := (by ring); omega
    have hq1 : 2 ^ (1 + n) = m * 2 + 2 := by
      have : 2 ^ (1 + n) = 2 * 2 ^ n := (by ring); omega
    have hq2 : 2 ^ (2 + n) = m * 4 + 4 := by
      have : 2 ^ (2 + n) = 4 * 2 ^ n := (by ring); omega
    have hq3 : 1 + 2 ^ (1 + n) = m * 2 + 3 := by omega
    have hS_def : S = Polynomial.C (X 0) + Polynomial.C (X 1) +
        Polynomial.C (X 0) * Polynomial.C (X 1) * Polynomial.X := by simp only [S, map_add, map_mul]
    have hP_def : P = Polynomial.C (X 0) * Polynomial.C (X 1) := by simp only [P, map_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [nrs2ErrOrigZero_succ, nrs2ErrModZero_succ]
      simp only [map_add, map_neg, map_mul, map_pow, substU_X_zero, substU_X_one, substU_X_two]
      rw [ih0, ih1, ihm1, ha1, hc, hd, ha_s, hc_s, hp, hp_s, hq1]
      simp only [pow_add, pow_mul, pow_one]
      set SA := S ^ a; set PA := P ^ a
      set XM := (Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℤ)) ^ m
      rw [hS_def, hP_def]; ring
    · rw [nrs2ErrOrigOne_succ, nrs2ErrModOne_succ]
      simp only [map_add, map_sub, map_mul, map_pow, substU_X_zero, substU_X_one, substU_X_two]
      rw [ih0, ih1, ihm1, ha1, hc, hd, hb_s, hc_s, hp, hp_s, hq1]
      simp only [pow_add, pow_mul, pow_one]
      set SA := S ^ a; set PA := P ^ a
      set XM := (Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℤ)) ^ m
      rw [hS_def, hP_def]; ring
    · rw [nrs2ErrOrigNegOne_succ, nrs2ErrModNegOne_succ]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, substU_X_zero, substU_X_one,
        substU_X_two]
      rw [ih0, ih1, ihm1, ha1, hc, hd, ha_s, hd_s, hp, hq3, hq1, hq2]
      simp only [pow_add, pow_mul, pow_one]
      set SA := S ^ a; set PA := P ^ a
      set XM := (Polynomial.X : Polynomial (MvPolynomial (Fin 2) ℤ)) ^ m
      rw [hS_def, hP_def]; ring

/-- Exact polynomial change-of-variables factorization expressing `substU (nrs2ErrOrigZero n)` in
terms of `nrs2ErrModZero n`. -/
theorem substU_nrs2ErrOrigZero (n : ℕ) :
    substU (nrs2ErrOrigZero n) =
      (Polynomial.C (X 0 + X 1) + Polynomial.C (X 0 * X 1) * Polynomial.X) ^ ((3 ^ n - 1) / 2) *
        Polynomial.C (X 0 * X 1) ^ ((5 * 3 ^ n - 3) / 2) *
        Polynomial.X ^ (2 ^ (n + 1) - 1) * nrs2ErrModZero n :=
  (substU_nrs2ErrOrig_all n).1

/-- Exact polynomial change-of-variables factorization expressing `substU (nrs2ErrOrigOne n)` in
terms of `nrs2ErrModOne n`. -/
theorem substU_nrs2ErrOrigOne (n : ℕ) :
    substU (nrs2ErrOrigOne n) =
      (Polynomial.C (X 0 + X 1) + Polynomial.C (X 0 * X 1) * Polynomial.X) ^ ((3 ^ n + 1) / 2) *
        Polynomial.C (X 0 * X 1) ^ ((5 * 3 ^ n - 3) / 2) *
        Polynomial.X ^ (2 ^ (n + 1) - 1) * nrs2ErrModOne n :=
  (substU_nrs2ErrOrig_all n).2.1

/-- Exact polynomial change-of-variables factorization expressing `substU (nrs2ErrOrigNegOne n)` in
terms of `nrs2ErrModNegOne n`. -/
theorem substU_nrs2ErrOrigNegOne (n : ℕ) :
    substU (nrs2ErrOrigNegOne n) =
      (Polynomial.C (X 0 + X 1) + Polynomial.C (X 0 * X 1) * Polynomial.X) ^ ((3 ^ n - 1) / 2) *
        Polynomial.C (X 0 * X 1) ^ ((5 * 3 ^ n - 1) / 2) * nrs2ErrModNegOne n :=
  (substU_nrs2ErrOrig_all n).2.2

/-! ### Leading Coefficients in $u_3$ -/

/-- Leading coefficient $\mathrm{err}_0(n, 0) \in \mathbb{Z}[u_1, u_2]$ of `nrs2ErrModZero n`
with respect to $u_3$. -/
noncomputable def nrs2ErrLeadZero (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (nrs2ErrModZero n).leadingCoeff

/-- Definitional unfolding of `nrs2ErrLeadZero`. -/
theorem nrs2ErrLeadZero_def (n : ℕ) : nrs2ErrLeadZero n = (nrs2ErrModZero n).leadingCoeff := by rfl

/-- Leading coefficient $\mathrm{err}_0(n, 1) \in \mathbb{Z}[u_1, u_2]$ of `nrs2ErrModOne n`
with respect to $u_3$. -/
noncomputable def nrs2ErrLeadOne (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (nrs2ErrModOne n).leadingCoeff

/-- Definitional unfolding of `nrs2ErrLeadOne`. -/
theorem nrs2ErrLeadOne_def (n : ℕ) : nrs2ErrLeadOne n = (nrs2ErrModOne n).leadingCoeff := by rfl

/-- Leading coefficient $\mathrm{err}_0(n, -1) \in \mathbb{Z}[u_1, u_2]$ of `nrs2ErrModNegOne n`
with respect to $u_3$. -/
noncomputable def nrs2ErrLeadNegOne (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (nrs2ErrModNegOne n).leadingCoeff

/-- Definitional unfolding of `nrs2ErrLeadNegOne`. -/
theorem nrs2ErrLeadNegOne_def (n : ℕ) :
    nrs2ErrLeadNegOne n = (nrs2ErrModNegOne n).leadingCoeff := by rfl

end Recurrences

end Papers.arxiv_2602_12494

end
