module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Karatarakis, Sumandeep Kaur,
   "Monogenity of the irreducible factors of $(k,t)$-Fibonacci and $(k,t)$-Lucas polynomials",
   arXiv:2609.38844, https://arxiv.org/abs/2609.38844. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas

/-!
# Core Definitions for $(k,t)$-Fibonacci and $(k,t)$-Lucas Polynomials

This module provides the core definitions for the formalization of Karatarakis and Kaur's paper on
the monogenity of the irreducible factors of $(k,t)$-Fibonacci and $(k,t)$-Lucas polynomials:
monogenic polynomials over $\mathbb{Z}$, generalized $(k,t)$-Fibonacci and $(k,t)$-Lucas
polynomials, Dickson and Chebyshev polynomials, roots of unity $\zeta_n$, and characteristic
polynomials $\chi_{x,a}$.

All definitions and theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_38844

open Polynomial
open scoped IntermediateField

/-- A monic irreducible polynomial $f \in \mathbb{Z}[X]$ is **monogenic** if it has a root
$\alpha \in \mathbb{C}$ such that $\mathbb{Z}[\alpha] = \mathcal{O}_{\mathbb{Q}(\alpha)}$. -/
def IsMonogenicPoly (f : Polynomial ℤ) : Prop :=
  f.Monic ∧ Irreducible f ∧ ∃ α : ℂ, aeval α f = 0 ∧
    integralClosure ℤ ℚ⟮α⟯ =
      Algebra.adjoin ℤ ({⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩} : Set ℚ⟮α⟯)

/-- Definitional characterization of `IsMonogenicPoly`. -/
@[simp]
theorem isMonogenicPoly_def (f : Polynomial ℤ) :
    IsMonogenicPoly f ↔
      f.Monic ∧ Irreducible f ∧ ∃ α : ℂ, aeval α f = 0 ∧
        integralClosure ℤ ℚ⟮α⟯ =
          Algebra.adjoin ℤ
            ({⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩} : Set ℚ⟮α⟯) := by
  rw [IsMonogenicPoly]

/-- Generalized $(k,t)$-Fibonacci polynomials $F_n^{(k,t)} \in \mathbb{Z}[X]$, defined recursively
by $F_0^{(k,t)} = 0$, $F_1^{(k,t)} = 1$, and
$F_{n+2}^{(k,t)} = k X F_{n+1}^{(k,t)} + t F_n^{(k,t)}$. -/
@[expose]
noncomputable def genFibonacciPoly (k t : ℤ) : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => C k * X * genFibonacciPoly k t (n + 1) + C t * genFibonacciPoly k t n

/-- Base value $F_0^{(k,t)} = 0$. -/
@[simp, grind =]
theorem genFibonacciPoly_zero (k t : ℤ) : genFibonacciPoly k t 0 = 0 := rfl

/-- Base value $F_1^{(k,t)} = 1$. -/
@[simp, grind =]
theorem genFibonacciPoly_one (k t : ℤ) : genFibonacciPoly k t 1 = 1 := rfl

/-- Recurrence relation $F_{n+2}^{(k,t)} = k X F_{n+1}^{(k,t)} + t F_n^{(k,t)}$. -/
@[simp, grind =]
theorem genFibonacciPoly_add_two (k t : ℤ) (n : ℕ) :
    genFibonacciPoly k t (n + 2) =
      C k * X * genFibonacciPoly k t (n + 1) + C t * genFibonacciPoly k t n :=
  rfl

/-- Specialization $(k,t) = (1,1)$ recovers the classical Fibonacci polynomials. -/
theorem genFibonacciPoly_one_one (n : ℕ) :
    genFibonacciPoly 1 1 n = fibonacciPoly ℤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp [ih0, ih1]

/-- Generalized $(k,t)$-Lucas polynomials $L_n^{(k,t)} \in \mathbb{Z}[X]$, defined recursively by
$L_0^{(k,t)} = 2$, $L_1^{(k,t)} = k X$, and
$L_{n+2}^{(k,t)} = k X L_{n+1}^{(k,t)} + t L_n^{(k,t)}$. -/
@[expose]
noncomputable def genLucasPoly (k t : ℤ) : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => C k * X
  | n + 2 => C k * X * genLucasPoly k t (n + 1) + C t * genLucasPoly k t n

/-- Base value $L_0^{(k,t)} = 2$. -/
@[simp, grind =]
theorem genLucasPoly_zero (k t : ℤ) : genLucasPoly k t 0 = 2 := rfl

/-- Base value $L_1^{(k,t)} = k X$. -/
@[simp, grind =]
theorem genLucasPoly_one (k t : ℤ) : genLucasPoly k t 1 = C k * X := rfl

/-- Recurrence relation $L_{n+2}^{(k,t)} = k X L_{n+1}^{(k,t)} + t L_n^{(k,t)}$. -/
@[simp, grind =]
theorem genLucasPoly_add_two (k t : ℤ) (n : ℕ) :
    genLucasPoly k t (n + 2) =
      C k * X * genLucasPoly k t (n + 1) + C t * genLucasPoly k t n :=
  rfl

/-- Specialization $(k,t) = (1,1)$ recovers the classical Lucas polynomials. -/
theorem genLucasPoly_one_one (n : ℕ) :
    genLucasPoly 1 1 n = lucasPoly ℤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp [ih0, ih1]

/-- Dickson polynomial $D_n^{(1)}(X; a)$ of the first kind with parameter $a$. -/
noncomputable abbrev dicksonFirst {R : Type*} [CommRing R] (a : R) (n : ℕ) : Polynomial R :=
  dickson 1 a n

/-- Definitional formula for `dicksonFirst`. -/
theorem dicksonFirst_def {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    dicksonFirst a n = dickson 1 a n :=
  rfl

/-- Dickson polynomial $D_n^{(2)}(X; a)$ of the second kind with parameter $a$. -/
noncomputable abbrev dicksonSecond {R : Type*} [CommRing R] (a : R) (n : ℕ) : Polynomial R :=
  dickson 2 a n

/-- Definitional formula for `dicksonSecond`. -/
theorem dicksonSecond_def {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    dicksonSecond a n = dickson 2 a n :=
  rfl

/-- Chebyshev polynomial $T_n \in \mathbb{Z}[X]$ of the first kind. -/
noncomputable abbrev chebyshevT (n : ℕ) : Polynomial ℤ :=
  Chebyshev.T ℤ (n : ℤ)

/-- Chebyshev polynomial $U_n \in \mathbb{Z}[X]$ of the second kind. -/
noncomputable abbrev chebyshevU (n : ℕ) : Polynomial ℤ :=
  Chebyshev.U ℤ (n : ℤ)

/-- Monic rescaled Chebyshev polynomial $C_n = D_n^{(1)}(X; 1) \in \mathbb{Z}[X]$. -/
noncomputable abbrev chebyshevC (n : ℕ) : Polynomial ℤ :=
  Chebyshev.C ℤ (n : ℤ)

/-- Monic rescaled Chebyshev polynomial $S_n = D_n^{(2)}(X; 1) \in \mathbb{Z}[X]$. -/
noncomputable abbrev chebyshevS (n : ℕ) : Polynomial ℤ :=
  Chebyshev.S ℤ (n : ℤ)

/-- Standard root of unity $\zeta_n = e^{2\pi i / n} \in \mathbb{C}$. -/
noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

/-- Definitional formula for `zeta`. -/
theorem zeta_def (n : ℕ) : zeta n = Complex.exp (2 * Real.pi * Complex.I / n) := by
  rw [zeta]

/-- Characteristic polynomial $\chi_{x,a}(Y) = Y^2 - x Y + a \in \mathbb{C}[Y]$ of the Dickson
recurrence at $x$ with parameter $a$. -/
noncomputable def charPoly (x a : ℂ) : Polynomial ℂ :=
  X ^ 2 - C x * X + C a

/-- Definitional formula for `charPoly`. -/
theorem charPoly_def (x a : ℂ) : charPoly x a = X ^ 2 - C x * X + C a := by
  rw [charPoly]

end Papers.arxiv_2609_38844
