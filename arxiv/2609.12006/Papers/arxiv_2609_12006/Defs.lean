module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Generalized Polynomial KdV Polynomial Primitives and PDE Operators

Foundational algebraic and differential definitions for the polynomial generalized Korteweg--de
Vries (pgKdV) equation `u_t + P(u) u_x + κ u_{xxx} = 0` (`κ ≠ 0`), where
`P(u) = ∑_{j=0}^m a_j u^j` is a polynomial of degree `m ≥ 1`.

## Main declarations

* **Polynomial primitives**:
  * `Papers.arxiv_2609_12006.charPoly`, `charPoly_def`, `eval_charPoly`, `coeff_charPoly`,
    `charPoly_natDegree_eq`: degree-`m` characteristic speed polynomial `P_m(u) = ∑ j, a_j u^j`.
  * `Papers.arxiv_2609_12006.potentialPoly`, `potentialPoly_def`, `potentialPoly_eval_zero`,
    `derivative_potentialPoly`, `potentialPoly_natDegree_eq`, `potentialPoly_charPoly`: first
    antiderivative `A(u)` with `A'(u) = P(u)` and `A(0) = 0`.
  * `Papers.arxiv_2609_12006.superPotentialPoly`, `superPotentialPoly_def`,
    `superPotentialPoly_eval_zero`, `derivative_superPotentialPoly`,
    `second_derivative_superPotentialPoly`, `superPotentialPoly_natDegree_eq`,
    `superPotentialPoly_charPoly`: second antiderivative `Q(u)` with `Q'(u) = A(u)`,
    `Q''(u) = P(u)`, and `Q(0) = 0`.
  * `Papers.arxiv_2609_12006.travelingPotential`, `travelingPotential_def`,
    `derivative_travelingPotential`, `second_derivative_travelingPotential`,
    `travelingPotential_natDegree_eq`, `travelingPotential_charPoly`: traveling-wave potential
    `W_s(U) = Q(U) - (s / 2) U^2 - C U`.
  * `Papers.arxiv_2609_12006.travelingCurvePoly`, `travelingCurvePoly_def`,
    `travelingCurvePoly_natDegree_eq`, `derivative_travelingCurvePoly`: traveling-wave curve
    polynomial `R_{m+2}(U) = (2 / κ) (E - W_s(U))`.
* **Partial derivatives and PDE solution predicate**:
  * `Papers.arxiv_2609_12006.partialT`, `partialX`, `partialXX`, `partialXXX`,
    `IsPgKdVSolution`, `isPgKdVSolution_def`, `isPgKdVSolution_iff`: partial derivatives up to
    order 3 and `C^3` classical solution predicate for `u_t + P(u) u_x + κ u_{xxx} = 0`.
  * `Papers.arxiv_2609_12006.hasDerivAt_partialT`, `hasDerivAt_partialX`,
    `hasDerivAt_partialX_eq_partialXX`, `hasDerivAt_partialXX_eq_partialXXX`,
    `deriv_partialX_time_comm`: regularity, derivative, and Clairaut symmetry lemmas.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 1: `charPoly`, `IsPgKdVSolution`.
  * Section 2.1: `potentialPoly`, `superPotentialPoly`.
  * Section 5: `travelingPotential`,
    `travelingCurvePoly`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial
open scoped ContDiff Topology

namespace Papers.arxiv_2609_12006

/-! ### 1. Polynomial Primitives -/

section PolynomialPrimitives

section CommRing

variable {k : Type*} [CommRing k]

/-- Characteristic speed polynomial `P_m(u) = ∑_{j=0}^m a_j u^j`. -/
@[expose] def charPoly {m : ℕ} (a : Fin (m + 1) → k) : Polynomial k :=
  ∑ j : Fin (m + 1), C (a j) * X ^ (j : ℕ)

/-- Definitional expansion of `charPoly`. -/
theorem charPoly_def {m : ℕ} (a : Fin (m + 1) → k) :
    charPoly a = ∑ j : Fin (m + 1), C (a j) * X ^ (j : ℕ) := rfl

@[simp] theorem eval_charPoly {m : ℕ} (a : Fin (m + 1) → k) (u : k) :
    (charPoly a).eval u = ∑ j : Fin (m + 1), a j * u ^ (j : ℕ) := by
  rw [charPoly, eval_finsetSum]; exact Finset.sum_congr rfl fun j _ ↦ by simp

@[simp] theorem coeff_charPoly {m : ℕ} (a : Fin (m + 1) → k) (n : ℕ) :
    (charPoly a).coeff n = if h : n < m + 1 then a ⟨n, h⟩ else 0 := by
  rw [charPoly, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hj (Fin.ext heq.symm)))
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]; simp
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (h (heq ▸ j.isLt))

/-- Explicit affine expansion `P₁(u) = a₀ + a₁ u` for `m = 1`. -/
theorem charPoly_fin_two (a : Fin 2 → k) :
    charPoly a = C (a 0) + C (a 1) * X := by
  rw [charPoly_def, Fin.sum_univ_two]
  simp

/-- Explicit quadratic expansion `P₂(u) = a₀ + a₁ u + a₂ u^2` for `m = 2`. -/
theorem charPoly_fin_three (a : Fin 3 → k) :
    charPoly a = C (a 0) + C (a 1) * X + C (a 2) * X ^ 2 := by
  rw [charPoly_def, Fin.sum_univ_three]
  simp [add_assoc]

/-- If the top coefficient `a_m` is nonzero, then `charPoly a` has `natDegree = m`. -/
theorem charPoly_natDegree_eq {m : ℕ} {a : Fin (m + 1) → k}
    (hm : a ⟨m, Nat.lt_succ_self m⟩ ≠ 0) : (charPoly a).natDegree = m := by
  have hcoeff : (charPoly a).coeff m ≠ 0 := by simpa [Nat.lt_succ_self m] using hm
  refine le_antisymm ?_ (le_natDegree_of_ne_zero hcoeff)
  rw [charPoly]; exact natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le (a j) (j : ℕ)).trans (Nat.lt_succ_iff.mp j.isLt)

end CommRing

section Field

variable {k : Type*} [Field k]

/-- First polynomial antiderivative `A(u)` with `A'(u) = P(u)` and `A(0) = 0`. -/
@[expose] def potentialPoly (P : Polynomial k) : Polynomial k :=
  P.sum fun j c ↦ C (c / ((j : k) + 1)) * X ^ (j + 1)

/-- Definitional expansion of `potentialPoly`. -/
theorem potentialPoly_def (P : Polynomial k) :
    potentialPoly P = P.sum fun j c ↦ C (c / ((j : k) + 1)) * X ^ (j + 1) := rfl

@[simp] theorem coeff_potentialPoly_zero (P : Polynomial k) : (potentialPoly P).coeff 0 = 0 := by
  rw [potentialPoly, Polynomial.sum_def, finsetSum_coeff]
  exact Finset.sum_eq_zero fun j _ ↦ by simp

@[simp] theorem coeff_potentialPoly_succ (P : Polynomial k) (n : ℕ) :
    (potentialPoly P).coeff (n + 1) = P.coeff n / ((n : k) + 1) := by
  rw [potentialPoly, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Nat.succ_inj]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hj heq.symm))
      (fun h ↦ False.elim (h hn))]; simp
  · rw [notMem_support_iff.mp hn, zero_div]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hn (heq ▸ hj))

@[simp] theorem potentialPoly_eval_zero (P : Polynomial k) :
    (potentialPoly P).eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, coeff_potentialPoly_zero]

@[simp] theorem potentialPoly_zero :
    potentialPoly (0 : Polynomial k) = 0 := by ext n; cases n <;> simp

@[simp] theorem potentialPoly_add (P Q : Polynomial k) :
    potentialPoly (P + Q) = potentialPoly P + potentialPoly Q := by
  ext n; cases n <;> simp [add_div]

@[simp] theorem potentialPoly_sub (P Q : Polynomial k) :
    potentialPoly (P - Q) = potentialPoly P - potentialPoly Q := by
  ext n; cases n <;> simp [sub_div]

@[simp] theorem potentialPoly_neg (P : Polynomial k) :
    potentialPoly (-P) = -potentialPoly P := by ext n; cases n <;> simp [neg_div]

@[simp] theorem potentialPoly_C_mul (c : k) (P : Polynomial k) :
    potentialPoly (C c * P) = C c * potentialPoly P := by ext n; cases n <;> simp [mul_div_assoc]

@[simp] theorem potentialPoly_X_pow (m : ℕ) :
    potentialPoly (X ^ m : Polynomial k) = C (1 / ((m : k) + 1)) * X ^ (m + 1) := by
  ext n; rcases n with _ | n
  · simp
  · simp only [coeff_potentialPoly_succ, coeff_X_pow, coeff_C_mul_X_pow, Nat.succ_inj]
    by_cases h : m = n <;> simp [h, eq_comm]

/-- Linearity of `potentialPoly` over finite sums. -/
theorem potentialPoly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial k) :
    potentialPoly (∑ i ∈ s, f i) = ∑ i ∈ s, potentialPoly (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Polynomial expansion of `potentialPoly (charPoly a)`. -/
theorem potentialPoly_charPoly_eq {m : ℕ} (a : Fin (m + 1) → k) :
    potentialPoly (charPoly a) =
      ∑ j : Fin (m + 1), C (a j / ((j : k) + 1)) * X ^ ((j : ℕ) + 1) := by
  rw [charPoly_def, potentialPoly_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [potentialPoly_C_mul, potentialPoly_X_pow, ← mul_assoc, ← C_mul, mul_one_div]

/-- Explicit evaluation formula `A(u) = ∑_{j=0}^m (a_j / (j + 1)) u^{j+1}` for
`potentialPoly (charPoly a)`. -/
theorem potentialPoly_charPoly {m : ℕ} (a : Fin (m + 1) → k) (u : k) :
    (potentialPoly (charPoly a)).eval u =
      ∑ j : Fin (m + 1), (a j / ((j : k) + 1)) * u ^ ((j : ℕ) + 1) := by
  rw [potentialPoly_charPoly_eq, eval_finsetSum]; exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Second polynomial antiderivative `Q(u)` with `Q'(u) = A(u)` and `Q(0) = 0`. -/
@[expose]
def superPotentialPoly (P : Polynomial k) : Polynomial k := potentialPoly (potentialPoly P)

/-- Definitional expansion of `superPotentialPoly`. -/
theorem superPotentialPoly_def (P : Polynomial k) :
    superPotentialPoly P = potentialPoly (potentialPoly P) := rfl

@[simp] theorem superPotentialPoly_eval_zero (P : Polynomial k) :
    (superPotentialPoly P).eval 0 = 0 := by rw [superPotentialPoly_def, potentialPoly_eval_zero]

@[simp] theorem superPotentialPoly_zero :
    superPotentialPoly (0 : Polynomial k) = 0 := by simp [superPotentialPoly_def]

@[simp] theorem superPotentialPoly_add (P Q : Polynomial k) :
    superPotentialPoly (P + Q) =
      superPotentialPoly P + superPotentialPoly Q := by simp [superPotentialPoly_def]

@[simp] theorem superPotentialPoly_sub (P Q : Polynomial k) :
    superPotentialPoly (P - Q) =
      superPotentialPoly P - superPotentialPoly Q := by simp [superPotentialPoly_def]

@[simp] theorem superPotentialPoly_neg (P : Polynomial k) :
    superPotentialPoly (-P) = -superPotentialPoly P := by simp [superPotentialPoly_def]

@[simp] theorem superPotentialPoly_C_mul (c : k) (P : Polynomial k) :
    superPotentialPoly (C c * P) = C c * superPotentialPoly P := by simp [superPotentialPoly_def]

/-- Linearity of `superPotentialPoly` over finite sums. -/
theorem superPotentialPoly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial k) :
    superPotentialPoly (∑ i ∈ s, f i) =
      ∑ i ∈ s, superPotentialPoly (f i) := by simp [superPotentialPoly_def, potentialPoly_sum]

/-- Traveling-wave effective potential `W_s(U) = Q(U) - (s / 2) U^2 - C U` for wave speed `s`
and first integration constant `C_const`. -/
@[expose] def travelingPotential (P : Polynomial k) (s C_const : k) : Polynomial k :=
  superPotentialPoly P - C (s / 2) * X ^ 2 - C C_const * X

/-- Definitional expansion of `travelingPotential`. -/
theorem travelingPotential_def (P : Polynomial k) (s C_const : k) :
    travelingPotential P s C_const =
      superPotentialPoly P - C (s / 2) * X ^ 2 - C C_const * X := rfl

/-- Evaluation of `travelingPotential P s C_const` at `0`. -/
theorem travelingPotential_eval_zero (P : Polynomial k) (s C_const : k) :
    (travelingPotential P s C_const).eval 0 = 0 := by simp [travelingPotential_def]

@[simp] theorem travelingPotential_eval (P : Polynomial k) (s C_const u : k) :
    (travelingPotential P s C_const).eval u =
      (superPotentialPoly P).eval u - (s / 2) * u ^ 2 - C_const * u := by
  simp [travelingPotential_def]

/-- Traveling-wave algebraic curve polynomial `R_{m+2}(U) = (2 / κ) (E - W_s(U))` governing
`(U')^2 = R_{m+2}(U)`. -/
@[expose] def travelingCurvePoly (P : Polynomial k) (κ s C_const E : k) : Polynomial k :=
  C (2 / κ) * (C E - travelingPotential P s C_const)

/-- Definitional expansion of `travelingCurvePoly`. -/
theorem travelingCurvePoly_def (P : Polynomial k) (κ s C_const E : k) :
    travelingCurvePoly P κ s C_const E = C (2 / κ) * (C E - travelingPotential P s C_const) := rfl

@[simp] theorem travelingCurvePoly_eval (P : Polynomial k) (κ s C_const E u : k) :
    (travelingCurvePoly P κ s C_const E).eval u =
      (2 / κ) * (E - (travelingPotential P s C_const).eval u) := by simp [travelingCurvePoly_def]

end Field

section FieldCharZero

variable {k : Type*} [Field k] [CharZero k]

@[simp] theorem derivative_potentialPoly (P : Polynomial k) : (potentialPoly P).derivative = P := by
  ext n; rw [coeff_derivative, coeff_potentialPoly_succ]
  exact div_mul_cancel₀ (P.coeff n) (Nat.cast_add_one_ne_zero n)

@[simp] theorem potentialPoly_C (c : k) :
    potentialPoly (C c) = C c * X := by ext n; rcases n with _ | _ | n <;> simp

/-- If `P` is nonzero, then `potentialPoly P` is nonzero. -/
theorem potentialPoly_ne_zero {P : Polynomial k} (hP : P ≠ 0) : potentialPoly P ≠ 0 := fun h ↦
  hP (by rw [← derivative_potentialPoly P, h, derivative_zero])

/-- If `P` is nonzero, then `(potentialPoly P).natDegree = P.natDegree + 1`. -/
theorem potentialPoly_natDegree_eq {P : Polynomial k} (hP : P ≠ 0) :
    (potentialPoly P).natDegree = P.natDegree + 1 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (le_natDegree_of_ne_zero (by
      rw [coeff_potentialPoly_succ]
      exact div_ne_zero (leadingCoeff_ne_zero.mpr hP) (Nat.cast_add_one_ne_zero _)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [coeff_potentialPoly_succ, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]

@[simp] theorem derivative_superPotentialPoly (P : Polynomial k) :
    (superPotentialPoly P).derivative = potentialPoly P := by
  rw [superPotentialPoly_def, derivative_potentialPoly]

/-- Second derivative of `superPotentialPoly P` recovers `P`. -/
theorem second_derivative_superPotentialPoly (P : Polynomial k) :
    (superPotentialPoly P).derivative.derivative = P := by simp

@[simp] theorem superPotentialPoly_C (c : k) : superPotentialPoly (C c) = C (c / 2) * X ^ 2 := by
  rw [superPotentialPoly_def, potentialPoly_C, potentialPoly_C_mul,
    (by simpa using potentialPoly_X_pow (k := k) 1 :
      potentialPoly (X : Polynomial k) = C (1 / ((1 : k) + 1)) * X ^ 2), ← mul_assoc, ← C_mul]
  congr 2; ring

@[simp] theorem superPotentialPoly_X_pow (m : ℕ) :
    superPotentialPoly (X ^ m : Polynomial k) =
      C (1 / (((m : k) + 1) * ((m : k) + 2))) * X ^ (m + 2) := by
  rw [superPotentialPoly_def, potentialPoly_X_pow, potentialPoly_C_mul, potentialPoly_X_pow,
    ← mul_assoc, ← C_mul]
  congr 2; push_cast; field_simp; ring

/-- If `P` is nonzero, then `superPotentialPoly P` is nonzero. -/
theorem superPotentialPoly_ne_zero {P : Polynomial k} (hP : P ≠ 0) : superPotentialPoly P ≠ 0 :=
  potentialPoly_ne_zero (potentialPoly_ne_zero hP)

/-- If `P` is nonzero, then `(superPotentialPoly P).natDegree = P.natDegree + 2`. -/
theorem superPotentialPoly_natDegree_eq {P : Polynomial k} (hP : P ≠ 0) :
    (superPotentialPoly P).natDegree = P.natDegree + 2 := by
  rw [superPotentialPoly_def, potentialPoly_natDegree_eq (potentialPoly_ne_zero hP),
    potentialPoly_natDegree_eq hP]

/-- Polynomial expansion of `superPotentialPoly (charPoly a)`. -/
theorem superPotentialPoly_charPoly_eq {m : ℕ} (a : Fin (m + 1) → k) :
    superPotentialPoly (charPoly a) =
      ∑ j : Fin (m + 1), C (a j / (((j : k) + 1) * ((j : k) + 2))) * X ^ ((j : ℕ) + 2) := by
  rw [charPoly_def, superPotentialPoly_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [superPotentialPoly_C_mul, superPotentialPoly_X_pow, ← mul_assoc, ← C_mul, mul_one_div]

/-- Explicit evaluation formula `Q(u) = ∑_{j=0}^m (a_j / ((j + 1)(j + 2))) u^{j+2}`. -/
theorem superPotentialPoly_charPoly {m : ℕ} (a : Fin (m + 1) → k) (u : k) :
    (superPotentialPoly (charPoly a)).eval u =
      ∑ j : Fin (m + 1), (a j / (((j : k) + 1) * ((j : k) + 2))) * u ^ ((j : ℕ) + 2) := by
  rw [superPotentialPoly_charPoly_eq, eval_finsetSum]; exact Finset.sum_congr rfl fun j _ ↦ by simp

@[simp] theorem derivative_travelingPotential (P : Polynomial k) (s C_const : k) :
    (travelingPotential P s C_const).derivative = potentialPoly P - C s * X - C C_const := by
  rw [travelingPotential_def, derivative_sub, derivative_sub, derivative_superPotentialPoly,
    derivative_C_mul_X_sq, derivative_C_mul_X, div_mul_cancel₀ s two_ne_zero]

/-- Second derivative of `travelingPotential P s C_const` equals `P - C s`. -/
theorem second_derivative_travelingPotential (P : Polynomial k) (s C_const : k) :
    (travelingPotential P s C_const).derivative.derivative = P - C s := by simp

/-- Third derivative of `travelingPotential P s C_const` equals `P.derivative`. -/
theorem third_derivative_travelingPotential (P : Polynomial k) (s C_const : k) :
    (travelingPotential P s C_const).derivative.derivative.derivative = P.derivative := by simp

/-- When `1 ≤ P.natDegree`, `travelingPotential P s C_const` has `natDegree = P.natDegree + 2`. -/
theorem travelingPotential_natDegree_eq {P : Polynomial k} (hP : 1 ≤ P.natDegree)
    (s C_const : k) : (travelingPotential P s C_const).natDegree = P.natDegree + 2 := by
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP
  rw [travelingPotential_def, sub_sub]
  have hdegLow : (C (s / 2) * X ^ 2 + C C_const * X).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ 2)
      (by simpa using (natDegree_C_mul_X_pow_le C_const 1).trans (by norm_num)))
  rw [natDegree_sub_eq_left_of_natDegree_lt
    (by rw [superPotentialPoly_natDegree_eq hP0]; omega), superPotentialPoly_natDegree_eq hP0]

/-- Polynomial expansion of `travelingPotential (charPoly a) s C_const`. -/
theorem travelingPotential_charPoly_eq {m : ℕ} (a : Fin (m + 1) → k) (s C_const : k) :
    travelingPotential (charPoly a) s C_const =
      (∑ j : Fin (m + 1), C (a j / (((j : k) + 1) * ((j : k) + 2))) * X ^ ((j : ℕ) + 2)) -
        C (s / 2) * X ^ 2 - C C_const * X := by
  rw [travelingPotential_def, superPotentialPoly_charPoly_eq]

/-- Explicit evaluation formula for `W_s(U)` when `P = charPoly a`. -/
theorem travelingPotential_charPoly {m : ℕ} (a : Fin (m + 1) → k) (s C_const u : k) :
    (travelingPotential (charPoly a) s C_const).eval u =
      (∑ j : Fin (m + 1), (a j / (((j : k) + 1) * ((j : k) + 2))) * u ^ ((j : ℕ) + 2)) -
        (s / 2) * u ^ 2 - C_const * u := by
  rw [travelingPotential_eval, superPotentialPoly_charPoly]

/-- When `1 ≤ P.natDegree` and `κ ≠ 0`, `travelingCurvePoly P κ s C_const E` has
`natDegree = P.natDegree + 2`. -/
theorem travelingCurvePoly_natDegree_eq {P : Polynomial k} (hP : 1 ≤ P.natDegree)
    {κ : k} (hκ : κ ≠ 0) (s C_const E : k) :
    (travelingCurvePoly P κ s C_const E).natDegree = P.natDegree + 2 := by
  rw [travelingCurvePoly_def]
  have hdegW := travelingPotential_natDegree_eq hP s C_const
  have hdegSub : (C E - travelingPotential P s C_const).natDegree = P.natDegree + 2 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt]; · exact hdegW
    · rw [natDegree_C, hdegW]; omega
  rw [natDegree_C_mul (div_ne_zero two_ne_zero hκ), hdegSub]

@[simp] theorem derivative_travelingCurvePoly (P : Polynomial k) (κ s C_const E : k) :
    (travelingCurvePoly P κ s C_const E).derivative =
      C (2 / κ) * (C C_const + C s * X - potentialPoly P) := by
  rw [travelingCurvePoly_def, derivative_C_mul, derivative_sub, derivative_C, zero_sub,
    derivative_travelingPotential]; ring

/-- Second derivative of `travelingCurvePoly P κ s C_const E`. -/
theorem second_derivative_travelingCurvePoly (P : Polynomial k) (κ s C_const E : k) :
    (travelingCurvePoly P κ s C_const E).derivative.derivative = C (2 / κ) * (C s - P) := by
  simp only [derivative_travelingCurvePoly, derivative_C_mul, derivative_sub, derivative_add,
    derivative_C, zero_add, derivative_X, mul_one, derivative_potentialPoly]

/-- Third derivative of `travelingCurvePoly P κ s C_const E`. -/
theorem third_derivative_travelingCurvePoly (P : Polynomial k) (κ s C_const E : k) :
    (travelingCurvePoly P κ s C_const E).derivative.derivative.derivative =
      -C (2 / κ) * P.derivative := by
  simp only [second_derivative_travelingCurvePoly, derivative_C_mul, derivative_sub, derivative_C,
    zero_sub]; ring

/-- Fourth derivative of `travelingCurvePoly P κ s C_const E`. -/
theorem fourth_derivative_travelingCurvePoly (P : Polynomial k) (κ s C_const E : k) :
    (travelingCurvePoly P κ s C_const E).derivative.derivative.derivative.derivative =
      -C (2 / κ) * P.derivative.derivative := by
  rw [third_derivative_travelingCurvePoly, neg_mul, derivative_neg, derivative_C_mul, neg_mul]

end FieldCharZero

end PolynomialPrimitives

/-! ### 2. Partial Differential Operators and PDE Solution Predicate -/

section PDEOperators

/-- Partial time derivative `∂_t u(x, t)` of a field `u : ℝ × ℝ → ℝ`. -/
@[expose] def partialT (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun τ ↦ u (x, τ)) t

/-- Definitional expansion of `partialT`. -/
theorem partialT_def (u : ℝ × ℝ → ℝ) (x t : ℝ) : partialT u x t = deriv (fun τ ↦ u (x, τ)) t := rfl

/-- First partial spatial derivative `∂_x u(x, t)` of a field `u : ℝ × ℝ → ℝ`. -/
@[expose] def partialX (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun y ↦ u (y, t)) x

/-- Definitional expansion of `partialX`. -/
theorem partialX_def (u : ℝ × ℝ → ℝ) (x t : ℝ) : partialX u x t = deriv (fun y ↦ u (y, t)) x := rfl

/-- Second partial spatial derivative `∂_x^2 u(x, t)` of a field `u : ℝ × ℝ → ℝ`. -/
@[expose] def partialXX (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ := iteratedDeriv 2 (fun y ↦ u (y, t)) x

/-- Definitional expansion of `partialXX`. -/
theorem partialXX_def (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = iteratedDeriv 2 (fun y ↦ u (y, t)) x := rfl

/-- Third partial spatial derivative `∂_x^3 u(x, t)` of a field `u : ℝ × ℝ → ℝ`. -/
@[expose] def partialXXX (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ := iteratedDeriv 3 (fun y ↦ u (y, t)) x

/-- Definitional expansion of `partialXXX`. -/
theorem partialXXX_def (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialXXX u x t = iteratedDeriv 3 (fun y ↦ u (y, t)) x := rfl

/-- Predicate stating that `u : ℝ × ℝ → ℝ` is a `C^3` classical solution of the polynomial
generalized KdV equation `u_t + P(u) u_x + κ u_{xxx} = 0`. -/
@[expose] def IsPgKdVSolution (P : Polynomial ℝ) (κ : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 u ∧
    ∀ x t : ℝ, partialT u x t + P.eval (u (x, t)) * partialX u x t + κ * partialXXX u x t = 0

/-- Definitional expansion of `IsPgKdVSolution`. -/
theorem isPgKdVSolution_def (P : Polynomial ℝ) (κ : ℝ) (u : ℝ × ℝ → ℝ) :
    IsPgKdVSolution P κ u ↔ ContDiff ℝ 3 u ∧
      ∀ x t : ℝ, partialT u x t + P.eval (u (x, t)) * partialX u x t + κ * partialXXX u x t = 0 :=
  Iff.rfl

@[simp] theorem isPgKdVSolution_iff (P : Polynomial ℝ) (κ : ℝ) (u : ℝ × ℝ → ℝ) :
    IsPgKdVSolution P κ u ↔ ContDiff ℝ 3 u ∧
      ∀ x t : ℝ, partialT u x t + P.eval (u (x, t)) * partialX u x t + κ * partialXXX u x t = 0 :=
  Iff.rfl

/-- Spatial slice `x ↦ u (x, t)` of a `C^n` function is `C^n`. -/
theorem contDiff_sliceX {n : ℕ∞ω} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ n u) (t : ℝ) :
    ContDiff ℝ n (fun x ↦ u (x, t)) := hu.comp (contDiff_id.prodMk contDiff_const)

/-- Temporal slice `t ↦ u (x, t)` of a `C^n` function is `C^n`. -/
theorem contDiff_sliceT {n : ℕ∞ω} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ n u) (x : ℝ) :
    ContDiff ℝ n (fun t ↦ u (x, t)) := hu.comp (contDiff_const.prodMk contDiff_id)

private lemma partialT_eq_fderiv {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (x t : ℝ) :
    partialT u x t = fderiv ℝ u (x, t) ((0 : ℝ), (1 : ℝ)) :=
  (((hu.differentiable one_ne_zero (x, t)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).deriv

private lemma partialX_eq_fderiv {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (x t : ℝ) :
    partialX u x t = fderiv ℝ u (x, t) ((1 : ℝ), (0 : ℝ)) :=
  (((hu.differentiable one_ne_zero (x, t)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).deriv

/-- If `u` is `C^n` and `m + 1 ≤ n`, then `(x, t) ↦ partialT u x t` is `C^m`. -/
theorem contDiff_partialT (m : ℕ∞ω) {n : ℕ∞ω} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ n u)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (fun p : ℝ × ℝ ↦ partialT u p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ partialT u p.1 p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ u p ((0 : ℝ), (1 : ℝ)) from
    funext fun ⟨x, t⟩ ↦ partialT_eq_fderiv (hu.of_le (le_add_self.trans hmn)) x t]
  exact (hu.fderiv_right hmn).clm_apply contDiff_const

/-- If `u` is `C^n` and `m + 1 ≤ n`, then `(x, t) ↦ partialX u x t` is `C^m`. -/
theorem contDiff_partialX (m : ℕ∞ω) {n : ℕ∞ω} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ n u)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (fun p : ℝ × ℝ ↦ partialX u p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ partialX u p.1 p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ u p ((1 : ℝ), (0 : ℝ)) from
    funext fun ⟨x, t⟩ ↦ partialX_eq_fderiv (hu.of_le (le_add_self.trans hmn)) x t]
  exact (hu.fderiv_right hmn).clm_apply contDiff_const

/-- If `u` is `C^n` and `m + 2 ≤ n`, then `(x, t) ↦ partialXX u x t` is `C^m`. -/
theorem contDiff_partialXX (m : ℕ∞ω) {n : ℕ∞ω} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ n u)
    (hmn : m + 2 ≤ n) : ContDiff ℝ m (fun p : ℝ × ℝ ↦ partialXX u p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ partialXX u p.1 p.2) =
      fun p : ℝ × ℝ ↦ partialX (fun q : ℝ × ℝ ↦ partialX u q.1 q.2) p.1 p.2 from
    funext fun ⟨x, t⟩ ↦ by simp only [partialXX_def, partialX_def, iteratedDeriv_succ,
      iteratedDeriv_zero]]
  exact contDiff_partialX m (contDiff_partialX (m + 1) hu
    (by simpa [add_assoc, one_add_one_eq_two] using hmn)) le_rfl

/-- If `u` is `C^n` and `m + 3 ≤ n`, then `(x, t) ↦ partialXXX u x t` is `C^m`. -/
theorem contDiff_partialXXX (m : ℕ∞ω) {n : ℕ∞ω} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ n u)
    (hmn : m + 3 ≤ n) : ContDiff ℝ m (fun p : ℝ × ℝ ↦ partialXXX u p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ partialXXX u p.1 p.2) =
      fun p : ℝ × ℝ ↦ partialX (fun q : ℝ × ℝ ↦ partialXX u q.1 q.2) p.1 p.2 from
    funext fun ⟨x, t⟩ ↦ by simp only [partialXXX_def, partialXX_def, partialX_def,
      iteratedDeriv_succ, iteratedDeriv_zero]]
  exact contDiff_partialX m (contDiff_partialXX (m + 1) hu
    (by have h23 : (1 : ℕ∞ω) + 2 = 3 := by norm_num
        simpa [add_assoc, h23] using hmn)) le_rfl

/-- `HasDerivAt` for `τ ↦ u (x, τ)` when `1 ≤ n` and `ContDiff ℝ n u`. -/
theorem hasDerivAt_partialT {n : ℕ∞ω} (hn : 1 ≤ n) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ n u)
    (x t : ℝ) : HasDerivAt (fun τ ↦ u (x, τ)) (partialT u x t) t :=
  ((contDiff_sliceT hu x).differentiable (by positivity) t).hasDerivAt

/-- `HasDerivAt` for `y ↦ u (y, t)` when `1 ≤ n` and `ContDiff ℝ n u`. -/
theorem hasDerivAt_partialX {n : ℕ∞ω} (hn : 1 ≤ n) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ n u)
    (x t : ℝ) : HasDerivAt (fun y ↦ u (y, t)) (partialX u x t) x :=
  ((contDiff_sliceX hu t).differentiable (by positivity) x).hasDerivAt

/-- `HasDerivAt` for `y ↦ partialX u y t` with derivative `partialXX u x t` when `2 ≤ n`. -/
theorem hasDerivAt_partialX_eq_partialXX {n : ℕ∞ω} (hn : 2 ≤ n) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ n u) (x t : ℝ) :
    HasDerivAt (fun y ↦ partialX u y t) (partialXX u x t) x := by
  simpa [partialXX_def, partialX_def, iteratedDeriv_succ, iteratedDeriv_one] using
    ((by simpa [partialX_def, iteratedDeriv_one] using (contDiff_sliceX hu
      t).differentiable_iteratedDeriv 1 (lt_of_lt_of_le (by norm_num) hn) :
      Differentiable ℝ (fun y ↦ partialX u y t)) x).hasDerivAt

/-- `deriv` of `y ↦ partialX u y t` equals `partialXX u x t` when `2 ≤ n`. -/
theorem deriv_partialX_eq_partialXX {n : ℕ∞ω} (hn : 2 ≤ n) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ n u) (x t : ℝ) : deriv (fun y ↦ partialX u y t) x = partialXX u x t :=
  (hasDerivAt_partialX_eq_partialXX hn hu x t).deriv

/-- `HasDerivAt` for `y ↦ partialXX u y t` with derivative `partialXXX u x t` when `3 ≤ n`. -/
theorem hasDerivAt_partialXX_eq_partialXXX {n : ℕ∞ω} (hn : 3 ≤ n) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ n u) (x t : ℝ) :
    HasDerivAt (fun y ↦ partialXX u y t) (partialXXX u x t) x := by
  simpa [partialXXX_def, partialXX_def, iteratedDeriv_succ] using
    (((contDiff_sliceX hu t).differentiable_iteratedDeriv 2
      (lt_of_lt_of_le (by norm_num) hn)) x).hasDerivAt

/-- `deriv` of `y ↦ partialXX u y t` equals `partialXXX u x t` when `3 ≤ n`. -/
theorem deriv_partialXX_eq_partialXXX {n : ℕ∞ω} (hn : 3 ≤ n) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ n u) (x t : ℝ) : deriv (fun y ↦ partialXX u y t) x = partialXXX u x t :=
  (hasDerivAt_partialXX_eq_partialXXX hn hu x t).deriv

/-- Clairaut symmetry of mixed second partial derivatives `∂_t (∂_x u) = ∂_x (∂_t u)` for `C^2`
functions. -/
theorem hasDerivAt_partialX_time {n : ℕ∞ω} (hn : 2 ≤ n) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ n u)
    (x t : ℝ) :
    HasDerivAt (fun τ ↦ partialX u x τ) (deriv (fun y ↦ partialT u y t) x) t := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le hn
  have hu1 : ContDiff ℝ 1 u := hu2.of_le (by norm_num)
  have hD := ((hu2.fderiv_right le_rfl).differentiable one_ne_zero (x, t)).hasFDerivAt
  have h_xt : HasDerivAt (fun τ ↦ partialX u x τ)
      (fderiv ℝ (fderiv ℝ u) (x, t) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))) t := by
    convert ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, t)
      hD).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)) using 1
    · ext τ; exact partialX_eq_fderiv hu1 x τ
    · rfl
  have h_tx : HasDerivAt (fun y ↦ partialT u y t)
      (fderiv ℝ (fderiv ℝ u) (x, t) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) x := by
    convert ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, t)
      hD).comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)) using 1
    · ext y; exact partialT_eq_fderiv hu1 y t
    · rfl
  rw [h_tx.deriv, ← ((hu2.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by simp)).eq
    ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))]
  exact h_xt

/-- Equality of mixed partial derivatives `∂_t (∂_x u)(x, t) = ∂_x (∂_t u)(x, t)` for `C^2`
functions. -/
theorem deriv_partialX_time_comm {n : ℕ∞ω} (hn : 2 ≤ n) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ n u)
    (x t : ℝ) : deriv (fun τ ↦ partialX u x τ) t = deriv (fun y ↦ partialT u y t) x :=
  (hasDerivAt_partialX_time hn hu x t).deriv

/-- Spatial periodicity is preserved under spatial differentiation. -/
theorem periodic_deriv {f : ℝ → ℝ} {L : ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x ↦ by rw [← deriv_comp_add_const, funext hf]

/-- Spatial periodicity is preserved under iterated spatial differentiation. -/
theorem periodic_iteratedDeriv {f : ℝ → ℝ} {L : ℝ} (hf : Function.Periodic f L) (n : ℕ) :
    Function.Periodic (iteratedDeriv n f) L := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => simp_rw [iteratedDeriv_succ']; exact ih (periodic_deriv hf)

/-- Leibniz differentiation under an interval integral for `C^1` kernels. -/
theorem hasDerivAt_intervalIntegral_of_contDiff
    {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ F p.1 p.2)) (a b t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in a..b, F τ x) (∫ x in a..b, deriv (fun τ ↦ F τ x) t) t := by
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (x₀ := t) (a := a) (b := b) univ_mem
    (hF.contDiffOn.mono (Set.subset_univ _))
  have hint : IntervalIntegrable (fun x ↦ fderiv ℝ (fun τ ↦ F τ x) t) volume a b := by
    have hcomp : (fun x ↦ fderiv ℝ (fun τ ↦ F τ x) t) =
        fun x ↦ (fderiv ℝ (fun p : ℝ × ℝ ↦ F p.1 p.2) (t, x)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
      funext x; exact ContinuousLinearMap.ext fun v ↦ by
        have h1 := ((hF.differentiable one_ne_zero (t, x)).hasFDerivAt).comp t
          ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) (E := ℝ) x t))
        exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) h1.fderiv
    rw [hcomp]; exact (((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp ((hF.continuous_fderiv (by norm_num)).comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable a b
  have hderiv := hfderiv.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply hint (1 : ℝ)] at hderiv; simpa using hderiv

end PDEOperators

end Papers.arxiv_2609_12006
