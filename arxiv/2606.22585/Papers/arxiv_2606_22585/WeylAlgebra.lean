module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Lahcen Oussi, Matthias
   Schork, "Normal ordering in the $(p,q)$-deformed generalized Weyl algebra. I: Algebraic
   Framework and Combinatorial Identities", arXiv:2606.22585 (v3),
   https://arxiv.org/abs/2606.22585v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2606_22585.Basic

import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# General $(p, q)$-Commutation Relations, Generalized Weyl Algebras, and Representations

This module formalizes the general $(p, q)$-commutation relations, the $(p, q)$-deformed
generalized Weyl algebra $A_{s; h \mid p, q}$, and concrete polynomial operator representations
(including PBW linear independence of normal-ordered monomials for $s = 0$) from Toufik Mansour,
Lahcen Oussi, and Matthias Schork, *Normal ordering in the $(p,q)$-deformed generalized Weyl
algebra. I: Algebraic Framework and Combinatorial Identities* (`arXiv:2606.22585v3`).

## Main declarations

- `IsPQCommTriple`: general $(p, q)$-commutation relations $X Y - q Y X = h f(Y) Z_p$,
  $Z_p Y = p Y Z_p$, $X Z_p = p Z_p X$ and specialization `isPQCommTriple_one_iff`.
- `IsPQCommTriple.X_mul_Y_pow`, `IsPQCommTriple.X_mul_aeval_Y`, `IsPQCommTriple.X_sq_mul_Y`:
  basic normal ordering formulas for $X Y^k$, $X L(Y)$, and $X^2 Y$.
- `IsPQGenWeylTriple`, `IsPQGenWeylTriple.overlap_zero`,
  `IsPQGenWeylTriple.X_mul_Z_mul_Y_eq_left`, `IsPQGenWeylTriple.X_mul_Z_mul_Y_eq_right`,
  `IsPQGenWeylTriple.overlap_consistency_iff`, `IsPQGenWeylTriple.pow_s_eq_one_of_overlap`,
  `PQGenWeylAlgebra`, `PQGenWeylAlgebra.lift`: the $(p, q)$-deformed generalized Weyl relations
  at $f(Y) = Y^s$, associativity overlap computation for $X Z_p Y$ yielding the consistency
  obstruction $p (p^s - 1) h \cdot Y^s Z_p^2 = 0$ (and $p^s = 1$ in nondegenerate domains), and
  the universal algebra $A_{s; h \mid p, q}$.
- `mulXOp`, `pqDerivOp`, `fibOp`, `qDerivShiftOp`: univariate polynomial representations for
  $s = 0$ (all $p, q, h$) and arbitrary $s$ (at $p = 1$).
- `bivXOp`, `bivYOp`, `bivZOp`, `linearIndependent_bivOp_monomials`: bivariate polynomial
  representation of $A_{0; h \mid p, q}$ establishing PBW linear independence of normal-ordered
  monomials $Y^r Z_p^u X^t$.
- `truncBivXOp`, `truncBivYOp`, `truncBivZOp`, `isPQGenWeylTriple_truncBivOp`: general-degree
  bivariate operator representation of $A_{s; h \mid p, q}$ for arbitrary $s \in \mathbb{N}$ and
  all $p, q, h \in R$.

## Source correspondence

- Section 1 & Section 2.1:
  - Eq. `\label{pqcr1}`--`\label{pqcr4}`: `IsPQCommTriple`, `isPQCommTriple_one_iff`.
  - Eq. `\label{p2no}`: `IsPQCommTriple.X_sq_mul_Y_step`.
  - Lemma 2.1 (`\label{lem1}`, eq. `\label{eq1}`): `IsPQCommTriple.X_mul_Y_pow`.
  - Proposition 2.2 (`\label{pqcrp}`, eq. `\label{polyrelation}`):
    `IsPQCommTriple.X_mul_aeval_Y`.
  - Eq. `\label{p2no2}`: `IsPQCommTriple.X_sq_mul_Y`.
  - Definition (`\label{DefpqGenWeyl}`, eq. `\label{pqdefgenWeyl}`, noting the `v3` consistency
    condition $p^s = 1$) & Remark (`TLM_Part_I_arXiv_v3.tex:383-393`): `IsPQGenWeylTriple`,
    `IsPQGenWeylTriple.X_mul_Z_mul_Y_eq_left`, `IsPQGenWeylTriple.X_mul_Z_mul_Y_eq_right`,
    `IsPQGenWeylTriple.overlap_consistency_iff`, `IsPQGenWeylTriple.pow_s_eq_one_of_overlap`,
    `IsPQGenWeylTriple.overlap_zero`, `PQGenWeylAlgebra`, `isPQGenWeylTriple_polyOp`,
    `isPQGenWeylTriple_bivOp`, `linearIndependent_bivOp_monomials`,
    `isPQGenWeylTriple_truncBivOp`.

## Implementation notes

`PaperLib.RingTheory.QWeylAlgebra.Basic` is not imported for $p = 1$ specialization bridges
because its upstream dependency `PaperLib.RingTheory.HabiroRing.QFallingFactorial` fails to
build under Lean `v4.36.0` on `HEAD` and `PaperLib/` is add-only.

## Formalization notes

None recorded in this module; see `Papers/arxiv_2606_22585/README.md` (`## Formalization Notes`)
for source discrepancies and operator-level counterexamples.
-/

public section

namespace Papers.arxiv_2606_22585

open scoped Polynomial

section PQCommAndGeneralizedWeyl

section CommTriple

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- General $(p, q)$-commutation relations for elements $X, Y, Z_p$ in an $R$-algebra `A`:
$X Y - q Y X = h f(Y) Z_p$, $Z_p Y = p Y Z_p$, and $X Z_p = p Z_p X$. -/
def IsPQCommTriple (p q h : R) (f : R[X]) (X Y Z : A) : Prop :=
  X * Y - q • (Y * X) = h • (Polynomial.aeval Y f * Z) ∧
    Z * Y = p • (Y * Z) ∧ X * Z = p • (Z * X)

/-- Explicit unfolding of `IsPQCommTriple`. -/
lemma isPQCommTriple_def (p q h : R) (f : R[X]) (X Y Z : A) :
    IsPQCommTriple p q h f X Y Z ↔
      X * Y - q • (Y * X) = h • (Polynomial.aeval Y f * Z) ∧
        Z * Y = p • (Y * Z) ∧ X * Z = p • (Z * X) := Iff.rfl

/-- Characterization of `IsPQCommTriple` in the form of its three defining equations. -/
@[simp, grind =] lemma isPQCommTriple_iff (p q h : R) (f : R[X]) (X Y Z : A) :
    IsPQCommTriple p q h f X Y Z ↔
      X * Y - q • (Y * X) = h • (Polynomial.aeval Y f * Z) ∧
        Z * Y = p • (Y * Z) ∧ X * Z = p • (Z * X) := Iff.rfl

/-- Specialization $Z_1 = I$ at $p = 1$: `IsPQCommTriple 1 q h f X Y 1` reduces to the single
$q$-commutation relation $X Y - q Y X = h f(Y)$. -/
lemma isPQCommTriple_one_iff (q h : R) (f : R[X]) (X Y : A) :
    IsPQCommTriple (1 : R) q h f X Y (1 : A) ↔
      X * Y - q • (Y * X) = h • Polynomial.aeval Y f := by
  simp [IsPQCommTriple]

namespace IsPQCommTriple

variable {p q h : R} {f : R[X]} {X Y Z : A}

lemma X_mul_Y_sub (ht : IsPQCommTriple p q h f X Y Z) :
    X * Y - q • (Y * X) = h • (Polynomial.aeval Y f * Z) := ht.1

lemma X_mul_Y (ht : IsPQCommTriple p q h f X Y Z) :
    X * Y = q • (Y * X) + h • (Polynomial.aeval Y f * Z) :=
  eq_add_of_sub_eq' ht.1

lemma Z_mul_Y (ht : IsPQCommTriple p q h f X Y Z) :
    Z * Y = p • (Y * Z) := ht.2.1

lemma X_mul_Z (ht : IsPQCommTriple p q h f X Y Z) :
    X * Z = p • (Z * X) := ht.2.2

/-- Power commutation $Z_p^a Y^b = p^{a b} Y^b Z_p^a$. -/
lemma Z_pow_mul_Y_pow (ht : IsPQCommTriple p q h f X Y Z) (a b : ℕ) :
    Z ^ a * Y ^ b = p ^ (a * b) • (Y ^ b * Z ^ a) :=
  pow_mul_pow_of_skewCommute ht.Z_mul_Y a b

/-- Power commutation $X^a Z_p^b = p^{a b} Z_p^b X^a$. -/
lemma X_pow_mul_Z_pow (ht : IsPQCommTriple p q h f X Y Z) (a b : ℕ) :
    X ^ a * Z ^ b = p ^ (a * b) • (Z ^ b * X ^ a) :=
  pow_mul_pow_of_skewCommute ht.X_mul_Z a b

/-- Commutation of $Z_p$ past any polynomial in $Y$: $Z_p L(Y) = L(p Y) Z_p$. -/
lemma Z_mul_aeval_Y (ht : IsPQCommTriple p q h f X Y Z) (L : R[X]) :
    Z * Polynomial.aeval Y L = Polynomial.aeval (p • Y) L * Z := by
  induction L using Polynomial.induction_on' with
  | add L₁ L₂ ih₁ ih₂ =>
    rw [map_add, map_add, mul_add, add_mul, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, smul_pow, mul_smul_comm]
    have hZY : Z * Y ^ n = p ^ n • (Y ^ n * Z) := by
      simpa [pow_one, one_mul] using ht.Z_pow_mul_Y_pow 1 n
    rw [hZY, smul_mul_assoc, smul_mul_assoc]

/-- Commutativity of $Y^k$ with $L(Y)$. -/
lemma Y_pow_mul_aeval_Y_comm (k : ℕ) (L : R[X]) :
    Y ^ k * Polynomial.aeval Y L = Polynomial.aeval Y L * Y ^ k := by
  induction L using Polynomial.induction_on' with
  | add L₁ L₂ ih₁ ih₂ => rw [map_add, mul_add, add_mul, ih₁, ih₂]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, smul_mul_assoc, ← pow_add, ← pow_add, add_comm k n]

/-- Normal ordering of $X Y^k$ for any $k \in \mathbb{N}$:
$X Y^k = q^k Y^k X + h [k]_{p, q} f(Y) Y^{k - 1} Z_p$. -/
theorem X_mul_Y_pow (ht : IsPQCommTriple p q h f X Y Z) (k : ℕ) :
    X * Y ^ k = q ^ k • (Y ^ k * X) +
      (h * pqInt p q k) • (Polynomial.aeval Y f * Y ^ (k - 1) * Z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simpa using ht.X_mul_Y
    | succ m =>
      rw [Nat.add_sub_cancel] at ih ⊢
      have hpow : Y ^ m * Y = Y ^ (m + 1) := (pow_succ Y m).symm
      calc
        X * Y ^ (m + 2) = (X * Y ^ (m + 1)) * Y := by rw [pow_succ, mul_assoc]
        _ = (q ^ (m + 1) • (Y ^ (m + 1) * X) +
              (h * pqInt p q (m + 1)) • (Polynomial.aeval Y f * Y ^ m * Z)) * Y := by rw [ih]
        _ = q ^ (m + 1) • (Y ^ (m + 1) * (X * Y)) +
              (h * pqInt p q (m + 1)) • (Polynomial.aeval Y f * Y ^ m * (Z * Y)) := by
              rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc]
        _ = q ^ (m + 1) • (Y ^ (m + 1) * (q • (Y * X) + h • (Polynomial.aeval Y f * Z))) +
              (h * pqInt p q (m + 1)) • (Polynomial.aeval Y f * Y ^ m * (p • (Y * Z))) := by
              rw [ht.X_mul_Y, ht.Z_mul_Y]
        _ = (q ^ (m + 1) * q) • (Y ^ (m + 2) * X) +
              ((h * q ^ (m + 1)) • (Polynomial.aeval Y f * Y ^ (m + 1) * Z) +
                (h * (p * pqInt p q (m + 1))) • (Polynomial.aeval Y f * Y ^ (m + 1) * Z)) := by
              rw [mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul, smul_smul,
                mul_smul_comm, smul_smul, pow_succ Y (m + 1), mul_assoc (Y ^ (m + 1)) Y X,
                ← mul_assoc (Y ^ (m + 1)) (Polynomial.aeval Y f) Z, Y_pow_mul_aeval_Y_comm,
                add_assoc]
              congr 1
              · congr 1
                · rw [mul_comm (q ^ (m + 1)) h, mul_assoc (Polynomial.aeval Y f) (Y ^ (m + 1)) Z]
                · rw [mul_assoc (Polynomial.aeval Y f) (Y ^ m) (Y * Z),
                    ← mul_assoc (Y ^ m) Y Z, hpow,
                    ← mul_assoc (Polynomial.aeval Y f) (Y ^ (m + 1)) Z]
                  congr 1
                  ring
        _ = q ^ (m + 2) • (Y ^ (m + 2) * X) +
              (h * pqInt p q (m + 2)) • (Polynomial.aeval Y f * Y ^ (m + 1) * Z) := by
              rw [← pow_succ, ← add_smul, ← mul_add, ← pqInt_succ]

/-- Normal ordering of $X L(Y)$ for any polynomial $L \in R[X]$:
$X L(Y) = L(q Y) X + h f(Y) (D_{p, q} L)(Y) Z_p$. -/
theorem X_mul_aeval_Y (ht : IsPQCommTriple p q h f X Y Z) (L : R[X]) :
    X * Polynomial.aeval Y L =
      Polynomial.aeval (q • Y) L * X +
        h • (Polynomial.aeval Y f * Polynomial.aeval Y (pqDeriv p q L) * Z) := by
  induction L using Polynomial.induction_on' with
  | add L₁ L₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, mul_add, ih₁, ih₂, add_mul, map_add, mul_add, add_mul,
      smul_add]
    abel
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, pqDeriv_monomial,
      Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, smul_pow, mul_smul_comm]
    rw [ht.X_mul_Y_pow n, smul_add, smul_smul, smul_smul]
    congr 1
    · rw [smul_mul_assoc, smul_smul, mul_comm a (q ^ n)]
    · rw [one_mul, smul_mul_assoc (a * pqInt p q n), smul_smul]
      congr 1
      ring

/-- Specialization of `X_mul_aeval_Y` to $L = f$:
$X f(Y) = f(q Y) X + h f(Y) (D_{p, q} f)(Y) Z_p$. -/
theorem X_mul_aeval_self (ht : IsPQCommTriple p q h f X Y Z) :
    X * Polynomial.aeval Y f =
      Polynomial.aeval (q • Y) f * X +
        h • (Polynomial.aeval Y f * Polynomial.aeval Y (pqDeriv p q f) * Z) :=
  ht.X_mul_aeval_Y f

/-- Intermediate expansion $X^2 Y = q^2 Y X^2 + q h f(Y) Z_p X + h X f(Y) Z_p$. -/
theorem X_sq_mul_Y_step (ht : IsPQCommTriple p q h f X Y Z) :
    X ^ 2 * Y =
      q ^ 2 • (Y * X ^ 2) + (q * h) • (Polynomial.aeval Y f * Z * X) +
        h • (X * Polynomial.aeval Y f * Z) := by
  calc
    X ^ 2 * Y = X * (X * Y) := by rw [sq, mul_assoc]
    _ = X * (q • (Y * X) + h • (Polynomial.aeval Y f * Z)) := by rw [ht.X_mul_Y]
    _ = q • ((X * Y) * X) + h • (X * Polynomial.aeval Y f * Z) := by
          rw [mul_add, mul_smul_comm, mul_smul_comm, mul_assoc, mul_assoc]
    _ = q • ((q • (Y * X) + h • (Polynomial.aeval Y f * Z)) * X) +
          h • (X * Polynomial.aeval Y f * Z) := by rw [ht.X_mul_Y]
    _ = (q * q) • (Y * (X * X)) + (q * h) • (Polynomial.aeval Y f * Z * X) +
          h • (X * Polynomial.aeval Y f * Z) := by
          rw [add_mul, smul_add, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul, mul_assoc]
    _ = q ^ 2 • (Y * X ^ 2) + (q * h) • (Polynomial.aeval Y f * Z * X) +
          h • (X * Polynomial.aeval Y f * Z) := by rw [← sq, ← sq]

/-- Normal ordered form of $X^2 Y$:
$X^2 Y = q^2 Y X^2 + h (q f(Y) + p f(q Y)) Z_p X + h^2 f(Y) (D_{p, q} f)(Y) Z_p^2$. -/
theorem X_sq_mul_Y (ht : IsPQCommTriple p q h f X Y Z) :
    X ^ 2 * Y =
      q ^ 2 • (Y * X ^ 2) +
        h • ((q • Polynomial.aeval Y f + p • Polynomial.aeval (q • Y) f) * Z * X) +
        h ^ 2 • (Polynomial.aeval Y f * Polynomial.aeval Y (pqDeriv p q f) * Z ^ 2) := by
  rw [ht.X_sq_mul_Y_step, ht.X_mul_aeval_self]
  have hZ : h • ((Polynomial.aeval (q • Y) f * X +
        h • (Polynomial.aeval Y f * Polynomial.aeval Y (pqDeriv p q f) * Z)) * Z) =
      (h * p) • (Polynomial.aeval (q • Y) f * Z * X) +
        h ^ 2 • (Polynomial.aeval Y f * Polynomial.aeval Y (pqDeriv p q f) * Z ^ 2) := by
    rw [add_mul, smul_mul_assoc, smul_add, smul_smul, ← sq,
      mul_assoc (Polynomial.aeval (q • Y) f), ht.X_mul_Z, mul_smul_comm, smul_smul,
      mul_assoc (Polynomial.aeval (q • Y) f) Z X, mul_assoc _ Z Z, ← sq]
  rw [hZ, ← add_assoc]
  congr 1
  rw [add_assoc, add_mul, add_mul, smul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, smul_smul, smul_smul, mul_comm q h]

end IsPQCommTriple

/-- The $(p, q)$-deformed generalized Weyl relations $A_{s; h \mid p, q}$ at $f(Y) = Y^s$. -/
def IsPQGenWeylTriple (s : ℕ) (h p q : R) (X Y Z : A) : Prop :=
  IsPQCommTriple p q h ((Polynomial.X : R[X]) ^ s) X Y Z

/-- Explicit unfolding of `IsPQGenWeylTriple`. -/
lemma isPQGenWeylTriple_def (s : ℕ) (h p q : R) (X Y Z : A) :
    IsPQGenWeylTriple s h p q X Y Z ↔
      X * Y - q • (Y * X) = h • (Y ^ s * Z) ∧ Z * Y = p • (Y * Z) ∧ X * Z = p • (Z * X) := by
  simp [IsPQGenWeylTriple, IsPQCommTriple]

/-- Characterization of `IsPQGenWeylTriple` by its three commutation equations. -/
@[simp, grind =] lemma isPQGenWeylTriple_iff (s : ℕ) (h p q : R) (X Y Z : A) :
    IsPQGenWeylTriple s h p q X Y Z ↔
      X * Y - q • (Y * X) = h • (Y ^ s * Z) ∧ Z * Y = p • (Y * Z) ∧ X * Z = p • (Z * X) :=
  isPQGenWeylTriple_def s h p q X Y Z

namespace IsPQGenWeylTriple

variable {s : ℕ} {h p q : R} {X Y Z : A}

lemma toCommTriple (ht : IsPQGenWeylTriple s h p q X Y Z) :
    IsPQCommTriple p q h ((Polynomial.X : R[X]) ^ s) X Y Z := ht

lemma X_mul_Y (ht : IsPQGenWeylTriple s h p q X Y Z) :
    X * Y = q • (Y * X) + h • (Y ^ s * Z) := by
  simpa using ht.toCommTriple.X_mul_Y

lemma Z_mul_Y (ht : IsPQGenWeylTriple s h p q X Y Z) : Z * Y = p • (Y * Z) :=
  ht.toCommTriple.Z_mul_Y

lemma X_mul_Z (ht : IsPQGenWeylTriple s h p q X Y Z) : X * Z = p • (Z * X) :=
  ht.toCommTriple.X_mul_Z

lemma Z_pow_mul_Y_pow (ht : IsPQGenWeylTriple s h p q X Y Z) (a b : ℕ) :
    Z ^ a * Y ^ b = p ^ (a * b) • (Y ^ b * Z ^ a) :=
  ht.toCommTriple.Z_pow_mul_Y_pow a b

lemma X_pow_mul_Z_pow (ht : IsPQGenWeylTriple s h p q X Y Z) (a b : ℕ) :
    X ^ a * Z ^ b = p ^ (a * b) • (Z ^ b * X ^ a) :=
  ht.toCommTriple.X_pow_mul_Z_pow a b

lemma X_mul_Y_pow (ht : IsPQGenWeylTriple s h p q X Y Z) (k : ℕ) :
    X * Y ^ k = q ^ k • (Y ^ k * X) + (h * pqInt p q k) • (Y ^ s * Y ^ (k - 1) * Z) := by
  simpa using ht.toCommTriple.X_mul_Y_pow k

/-- Associativity overlap identity in any realization of `IsPQGenWeylTriple`:
evaluating `(X * Z) * Y = X * (Z * Y)` yields $p (p^s - 1) h \cdot Y^s Z_p^2 = 0$. -/
theorem overlap_zero (ht : IsPQGenWeylTriple s h p q X Y Z) :
    (p * (p ^ s - 1) * h) • (Y ^ s * Z ^ 2) = 0 := by
  have hZY : Z * Y ^ s = p ^ s • (Y ^ s * Z) := by
    simpa [pow_one, one_mul] using ht.Z_pow_mul_Y_pow 1 s
  have h1 : (X * Z) * Y =
      (p * p * q) • (Y * Z * X) + (p * h * p ^ s) • (Y ^ s * Z ^ 2) := by
    rw [ht.X_mul_Z, smul_mul_assoc, mul_assoc, ht.X_mul_Y, mul_add, mul_smul_comm,
      mul_smul_comm, smul_add, smul_smul, smul_smul, ← mul_assoc, ht.Z_mul_Y, smul_mul_assoc,
      smul_smul, ← mul_assoc Z (Y ^ s) Z, hZY, smul_mul_assoc, smul_smul, mul_assoc _ Z Z, ← sq]
    congr 2
    ring
  have h2 : X * (Z * Y) =
      (p * p * q) • (Y * Z * X) + (p * h) • (Y ^ s * Z ^ 2) := by
    rw [ht.Z_mul_Y, mul_smul_comm, ← mul_assoc, ht.X_mul_Y, add_mul, smul_mul_assoc,
      smul_mul_assoc, smul_add, smul_smul, smul_smul, mul_assoc Y X Z, ht.X_mul_Z, mul_smul_comm,
      smul_smul, ← mul_assoc Y Z X, mul_assoc (Y ^ s) Z Z, ← sq]
    congr 2
    ring
  have heq : (X * Z) * Y = X * (Z * Y) := mul_assoc X Z Y
  rw [h1, h2] at heq
  have hsub := congrArg (· - (p * p * q) • (Y * Z * X)) heq
  rw [add_comm ((p * p * q) • (Y * Z * X)), add_sub_cancel_right,
    add_comm ((p * p * q) • (Y * Z * X)), add_sub_cancel_right] at hsub
  have hsub0 : (p * h * p ^ s) • (Y ^ s * Z ^ 2) - (p * h) • (Y ^ s * Z ^ 2) = 0 :=
    sub_eq_zero.mpr hsub
  rw [← sub_smul] at hsub0
  convert hsub0 using 2
  ring

/-- Left-parenthesized expansion of $X Z_p Y$ in `IsPQGenWeylTriple`:
$(X Z_p) Y = p^2 q Y Z_p X + p^{s + 1} h Y^s Z_p^2$. -/
theorem X_mul_Z_mul_Y_eq_left (ht : IsPQGenWeylTriple s h p q X Y Z) :
    (X * Z) * Y = (p * p * q) • (Y * Z * X) + (p ^ (s + 1) * h) • (Y ^ s * Z ^ 2) := by
  have hZY : Z * Y ^ s = p ^ s • (Y ^ s * Z) := by
    simpa [pow_one, one_mul] using ht.Z_pow_mul_Y_pow 1 s
  rw [ht.X_mul_Z, smul_mul_assoc, mul_assoc, ht.X_mul_Y, mul_add, mul_smul_comm,
    mul_smul_comm, smul_add, smul_smul, smul_smul, ← mul_assoc, ht.Z_mul_Y, smul_mul_assoc,
    smul_smul, ← mul_assoc Z (Y ^ s) Z, hZY, smul_mul_assoc, smul_smul, mul_assoc _ Z Z, ← sq]
  congr 2 <;> ring

/-- Right-parenthesized expansion of $X Z_p Y$ in `IsPQGenWeylTriple`:
$X (Z_p Y) = p^2 q Y Z_p X + p h Y^s Z_p^2$. -/
theorem X_mul_Z_mul_Y_eq_right (ht : IsPQGenWeylTriple s h p q X Y Z) :
    X * (Z * Y) = (p * p * q) • (Y * Z * X) + (p * h) • (Y ^ s * Z ^ 2) := by
  rw [ht.Z_mul_Y, mul_smul_comm, ← mul_assoc, ht.X_mul_Y, add_mul, smul_mul_assoc,
    smul_mul_assoc, smul_add, smul_smul, smul_smul, mul_assoc Y X Z, ht.X_mul_Z, mul_smul_comm,
    smul_smul, ← mul_assoc Y Z X, mul_assoc (Y ^ s) Z Z, ← sq]
  congr 2; ring

/-- Equivalence between coincidence of the $Y^s Z_p^2$ coefficients in the two $X Z_p Y$ expansions
and the overlap vanishing $p (p^s - 1) h \cdot Y^s Z_p^2 = 0$. -/
theorem overlap_consistency_iff (ht : IsPQGenWeylTriple s h p q X Y Z) :
    (p ^ (s + 1) * h) • (Y ^ s * Z ^ 2) = (p * h) • (Y ^ s * Z ^ 2) ↔
      (p * (p ^ s - 1) * h) • (Y ^ s * Z ^ 2) = 0 := by
  have hlhs : (p ^ (s + 1) * h) • (Y ^ s * Z ^ 2) = (p * h) • (Y ^ s * Z ^ 2) := by
    have heq : (X * Z) * Y = X * (Z * Y) := mul_assoc X Z Y
    rw [ht.X_mul_Z_mul_Y_eq_left, ht.X_mul_Z_mul_Y_eq_right] at heq
    have hsub := congrArg (· - (p * p * q) • (Y * Z * X)) heq
    simpa [add_comm ((p * p * q) • (Y * Z * X))] using hsub
  exact iff_of_true hlhs ht.overlap_zero

/-- Necessity of the consistency condition $p^s = 1$: in any realization of `IsPQGenWeylTriple`
over an integral domain `R` with `NoZeroSMulDivisors R A`, if $p \neq 0$, $h \neq 0$, and
$Y^s Z_p^2 \neq 0$, then $p^s = 1$. -/
theorem pow_s_eq_one_of_overlap [IsDomain R] [NoZeroSMulDivisors R A]
    (ht : IsPQGenWeylTriple s h p q X Y Z) (hp : p ≠ 0) (hh : h ≠ 0)
    (hYZ : Y ^ s * Z ^ 2 ≠ 0) : p ^ s = 1 := by
  have hcoincide : (p ^ (s + 1) * h) • (Y ^ s * Z ^ 2) = (p * h) • (Y ^ s * Z ^ 2) := by
    have heq : (X * Z) * Y = X * (Z * Y) := mul_assoc X Z Y
    rw [ht.X_mul_Z_mul_Y_eq_left, ht.X_mul_Z_mul_Y_eq_right] at heq
    have hsub := congrArg (· - (p * p * q) • (Y * Z * X)) heq
    simpa [add_comm ((p * p * q) • (Y * Z * X))] using hsub
  have hzero : p * (p ^ s - 1) * h = 0 := by
    have hsmul := (ht.overlap_consistency_iff).mp hcoincide
    rw [smul_eq_zero] at hsmul
    exact hsmul.resolve_right hYZ
  rcases mul_eq_zero.mp hzero with hp0 | hh0
  · rcases mul_eq_zero.mp hp0 with hp0' | hps
    · exact absurd hp0' hp
    · exact sub_eq_zero.mp hps
  · exact absurd hh0 hh

end IsPQGenWeylTriple

end CommTriple

section UniversalAlgebra

/-- Defining relation on `FreeAlgebra R (Fin 3)` (`0 ↦ X`, `1 ↦ Y`, `2 ↦ Z_p`) generating
$A_{s; h \mid p, q}$, including the normalization $Z_1 = I$ at $p = 1$. -/
inductive PQGenWeylRel (R : Type*) [CommRing R] (s : ℕ) (h p q : R) :
    FreeAlgebra R (Fin 3) → FreeAlgebra R (Fin 3) → Prop
  | xy : PQGenWeylRel R s h p q
      (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 - q • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0))
      (h • (FreeAlgebra.ι R 1 ^ s * FreeAlgebra.ι R 2))
  | zy : PQGenWeylRel R s h p q
      (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) (p • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2))
  | xz : PQGenWeylRel R s h p q
      (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) (p • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0))
  | z_one (hp : p = 1) : PQGenWeylRel R s h p q (FreeAlgebra.ι R 2) 1

/-- Universal $(p, q)$-deformed generalized Weyl algebra $A_{s; h \mid p, q}$ over `R`. -/
@[expose] def PQGenWeylAlgebra (R : Type*) [CommRing R] (s : ℕ) (h p q : R) : Type _ :=
  RingQuot (PQGenWeylRel R s h p q)

namespace PQGenWeylAlgebra

variable (R : Type*) [CommRing R] {s : ℕ} {h p q : R}

instance : Ring (PQGenWeylAlgebra R s h p q) :=
  inferInstanceAs (Ring (RingQuot (PQGenWeylRel R s h p q)))

instance : Algebra R (PQGenWeylAlgebra R s h p q) :=
  inferInstanceAs (Algebra R (RingQuot (PQGenWeylRel R s h p q)))

instance : Inhabited (PQGenWeylAlgebra R s h p q) := ⟨0⟩

/-- Canonical quotient algebra map `FreeAlgebra R (Fin 3) →ₐ[R] PQGenWeylAlgebra R s h p q`. -/
noncomputable def mkAlg (s : ℕ) (h p q : R) :
    FreeAlgebra R (Fin 3) →ₐ[R] PQGenWeylAlgebra R s h p q :=
  RingQuot.mkAlgHom R (PQGenWeylRel R s h p q)

/-- Canonical generator $X$ of $A_{s; h \mid p, q}$. -/
noncomputable def X (s : ℕ) (h p q : R) : PQGenWeylAlgebra R s h p q :=
  mkAlg R s h p q (FreeAlgebra.ι R 0)

/-- Canonical generator $Y$ of $A_{s; h \mid p, q}$. -/
noncomputable def Y (s : ℕ) (h p q : R) : PQGenWeylAlgebra R s h p q :=
  mkAlg R s h p q (FreeAlgebra.ι R 1)

/-- Canonical generator $Z_p$ of $A_{s; h \mid p, q}$. -/
noncomputable def Z (s : ℕ) (h p q : R) : PQGenWeylAlgebra R s h p q :=
  mkAlg R s h p q (FreeAlgebra.ι R 2)

variable {R} {s : ℕ} {h p q : R}

/-- The canonical generators `(X, Y, Z)` satisfy `IsPQGenWeylTriple s h p q`. -/
lemma isPQGenWeylTriple_generators :
    IsPQGenWeylTriple s h p q (X R s h p q) (Y R s h p q) (Z R s h p q) := by
  rw [isPQGenWeylTriple_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hrel := RingQuot.mkAlgHom_rel R
        (PQGenWeylRel.xy (R := R) (s := s) (h := h) (p := p) (q := q))
    change mkAlg R s h p q _ = mkAlg R s h p q _ at hrel
    simpa only [X, Y, Z, map_sub, map_mul, map_smul, map_pow] using hrel
  · have hrel := RingQuot.mkAlgHom_rel R
        (PQGenWeylRel.zy (R := R) (s := s) (h := h) (p := p) (q := q))
    change mkAlg R s h p q _ = mkAlg R s h p q _ at hrel
    simpa only [X, Y, Z, map_mul, map_smul] using hrel
  · have hrel := RingQuot.mkAlgHom_rel R
        (PQGenWeylRel.xz (R := R) (s := s) (h := h) (p := p) (q := q))
    change mkAlg R s h p q _ = mkAlg R s h p q _ at hrel
    simpa only [X, Y, Z, map_mul, map_smul] using hrel

/-- Normalization $Z_1 = I$: at $p = 1$, the canonical generator `Z R s h p q` equals `1`. -/
lemma Z_eq_one (hp : p = 1) : Z R s h p q = 1 := by
  have hrel := RingQuot.mkAlgHom_rel R
    (PQGenWeylRel.z_one (R := R) (s := s) (h := h) (p := p) (q := q) hp)
  change mkAlg R s h p q (FreeAlgebra.ι R 2) = mkAlg R s h p q 1 at hrel
  simpa only [Z, map_one] using hrel

/-- At $p = 1$, `Z R s h 1 q = 1`. -/
@[simp] lemma Z_one_eq_one : Z R s h (1 : R) q = 1 :=
  Z_eq_one rfl

/-- Maps `0, 1, 2 : Fin 3` to the triple of algebra elements `a, b, c`. -/
def tripleToFun {A : Type*} (a b c : A) : Fin 3 → A
  | 0 => a
  | 1 => b
  | 2 => c

/-- Underlying `R`-algebra homomorphism induced by a triple satisfying `IsPQGenWeylTriple` and
`p = 1 → c = 1`. -/
noncomputable def liftHom {A : Type*} [Ring A] [Algebra R A]
    (t : {t : A × A × A // IsPQGenWeylTriple s h p q t.1 t.2.1 t.2.2 ∧ (p = 1 → t.2.2 = 1)}) :
    PQGenWeylAlgebra R s h p q →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (tripleToFun t.1.1 t.1.2.1 t.1.2.2), by
      rintro _ _ hr
      cases hr with
      | xy =>
        simpa [tripleToFun, map_sub, map_mul, map_smul, map_pow] using
          t.2.1.toCommTriple.X_mul_Y_sub
      | zy =>
        simpa [tripleToFun, map_mul, map_smul] using t.2.1.Z_mul_Y
      | xz =>
        simpa [tripleToFun, map_mul, map_smul] using t.2.1.X_mul_Z
      | z_one hp =>
        simpa [tripleToFun, map_one] using t.2.2 hp⟩

lemma liftHom_mkAlg {A : Type*} [Ring A] [Algebra R A]
    (t : {t : A × A × A // IsPQGenWeylTriple s h p q t.1 t.2.1 t.2.2 ∧ (p = 1 → t.2.2 = 1)})
    (w : FreeAlgebra R (Fin 3)) :
    liftHom t (mkAlg R s h p q w) = FreeAlgebra.lift R (tripleToFun t.1.1 t.1.2.1 t.1.2.2) w :=
  RingQuot.liftAlgHom_mkAlgHom_apply R _ _ w

/-- Universal mapping property of `PQGenWeylAlgebra R s h p q`: `R`-algebra homomorphisms into
`A` correspond bijectively to triples `(a, b, c) : A × A × A` satisfying
`IsPQGenWeylTriple s h p q a b c` and `p = 1 → c = 1`. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra R A] :
    {t : A × A × A // IsPQGenWeylTriple s h p q t.1 t.2.1 t.2.2 ∧ (p = 1 → t.2.2 = 1)} ≃
      (PQGenWeylAlgebra R s h p q →ₐ[R] A) where
  toFun := liftHom
  invFun F :=
    ⟨(F (X R s h p q), F (Y R s h p q), F (Z R s h p q)), ⟨by
      rw [isPQGenWeylTriple_iff]
      refine ⟨?_, ?_, ?_⟩
      · have hgen := congrArg F isPQGenWeylTriple_generators.X_mul_Y
        rw [map_mul, map_add, map_smul, map_mul, map_smul, map_mul, map_pow] at hgen
        exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hgen)
      · simpa only [← map_mul, ← map_smul] using
          congrArg F isPQGenWeylTriple_generators.Z_mul_Y
      · simpa only [← map_mul, ← map_smul] using
          congrArg F isPQGenWeylTriple_generators.X_mul_Z,
      fun hp ↦ by
        simpa [map_one] using congrArg F (Z_eq_one (R := R) (s := s) (h := h) (q := q) hp)⟩⟩
  left_inv t := by
    ext <;> simp [X, Y, Z, liftHom_mkAlg, tripleToFun]
  right_inv F := by
    refine RingQuot.ringQuot_ext' R _ F ?_
    apply FreeAlgebra.hom_ext
    ext i
    fin_cases i <;>
    · change liftHom _ (mkAlg R s h p q (FreeAlgebra.ι R _)) = F (mkAlg R s h p q _)
      simp [liftHom_mkAlg, X, Y, Z, tripleToFun]

@[simp] lemma lift_X {A : Type*} [Ring A] [Algebra R A]
    (t : {t : A × A × A // IsPQGenWeylTriple s h p q t.1 t.2.1 t.2.2 ∧ (p = 1 → t.2.2 = 1)}) :
    lift t (X R s h p q) = t.1.1 := by
  change liftHom t (mkAlg R s h p q (FreeAlgebra.ι R 0)) = t.1.1
  simp [liftHom_mkAlg, tripleToFun]

@[simp] lemma lift_Y {A : Type*} [Ring A] [Algebra R A]
    (t : {t : A × A × A // IsPQGenWeylTriple s h p q t.1 t.2.1 t.2.2 ∧ (p = 1 → t.2.2 = 1)}) :
    lift t (Y R s h p q) = t.1.2.1 := by
  change liftHom t (mkAlg R s h p q (FreeAlgebra.ι R 1)) = t.1.2.1
  simp [liftHom_mkAlg, tripleToFun]

@[simp] lemma lift_Z {A : Type*} [Ring A] [Algebra R A]
    (t : {t : A × A × A // IsPQGenWeylTriple s h p q t.1 t.2.1 t.2.2 ∧ (p = 1 → t.2.2 = 1)}) :
    lift t (Z R s h p q) = t.1.2.2 := by
  change liftHom t (mkAlg R s h p q (FreeAlgebra.ι R 2)) = t.1.2.2
  simp [liftHom_mkAlg, tripleToFun]

/-- Two `R`-algebra homomorphisms out of `PQGenWeylAlgebra R s h p q` agree if they agree on the
three generators `X`, `Y`, and `Z`. -/
@[ext] lemma algHom_ext {A : Type*} [Ring A] [Algebra R A]
    {F G : PQGenWeylAlgebra R s h p q →ₐ[R] A}
    (hX : F (X R s h p q) = G (X R s h p q))
    (hY : F (Y R s h p q) = G (Y R s h p q))
    (hZ : F (Z R s h p q) = G (Z R s h p q)) : F = G := by
  refine RingQuot.ringQuot_ext' R F G ?_
  apply FreeAlgebra.hom_ext
  ext i
  fin_cases i <;> assumption

end PQGenWeylAlgebra

end UniversalAlgebra

end PQCommAndGeneralizedWeyl

section ConcreteRepresentations

section UnivariatePolyRep

variable {R : Type*} [CommRing R]

/-- Multiplication by `Polynomial.X` on `R[X]`, representing the generator `Y`. -/
noncomputable def mulXOp : Module.End R R[X] :=
  LinearMap.mulLeft R (Polynomial.X : R[X])

/-- Scaled $(p, q)$-derivative $h D_{p, q}$ on `R[X]` ($s = 0$ generator `X`). -/
noncomputable def pqDerivOp (p q h : R) : Module.End R R[X] :=
  h • pqDeriv p q

/-- The $p$-scaling Fibonacci operator $\sigma_p$ on `R[X]`, representing the generator $Z_p$. -/
noncomputable def fibOp (p : R) : Module.End R R[X] :=
  (pqScale p).toLinearMap

@[simp] lemma mulXOp_apply (g : R[X]) : mulXOp g = Polynomial.X * g := by rfl

@[simp] lemma pqDerivOp_apply (p q h : R) (g : R[X]) :
    pqDerivOp p q h g = h • pqDeriv p q g := by rfl

@[simp] lemma fibOp_apply (p : R) (g : R[X]) :
    fibOp p g = pqScale p g := by rfl

/-- The univariate polynomial operators `(h D_{p, q}, M_x, \sigma_p)` realize
`IsPQGenWeylTriple 0 h p q` on `R[X]`. -/
theorem isPQGenWeylTriple_polyOp (p q h : R) :
    IsPQGenWeylTriple 0 h p q (pqDerivOp p q h) mulXOp (fibOp p) := by
  rw [isPQGenWeylTriple_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine LinearMap.ext fun g ↦ ?_
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
        map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | monomial n a =>
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, pow_zero,
        one_mul, pqDerivOp_apply, mulXOp_apply, fibOp_apply, Polynomial.X_mul_monomial,
        pqDeriv_monomial, pqScale_monomial, Nat.add_sub_cancel, pqInt_succ']
      cases n with
      | zero =>
        simp [smul_eq_mul]
      | succ n =>
        rw [Nat.add_sub_cancel, Polynomial.smul_monomial, Polynomial.smul_monomial,
          Polynomial.X_mul_monomial, Polynomial.smul_monomial, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, sub_eq_add_neg, ← map_neg (Polynomial.monomial (n + 1)),
          ← map_add (Polynomial.monomial (n + 1)), Polynomial.smul_monomial, smul_eq_mul]
        congr 1
        ring
  · refine LinearMap.ext fun g ↦ ?_
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [mul_apply_eq_comp, LinearMap.smul_apply, map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | monomial n a =>
      simp only [mul_apply_eq_comp, LinearMap.smul_apply, fibOp_apply, mulXOp_apply,
        Polynomial.X_mul_monomial, pqScale_monomial, Polynomial.smul_monomial,
        smul_eq_mul, pow_succ]
      congr 1
      ring
  · refine LinearMap.ext fun g ↦ ?_
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [mul_apply_eq_comp, LinearMap.smul_apply, map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | monomial n a =>
      simp only [mul_apply_eq_comp, LinearMap.smul_apply, pqDerivOp_apply, fibOp_apply,
        pqScale_monomial, pqDeriv_monomial, Polynomial.smul_monomial, smul_eq_mul]
      cases n with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel, pow_succ]
        congr 1
        ring

/-- For $p = 1$ and arbitrary $s \in \mathbb{N}$, the operators `(h X^s \partial_q, M_x, 1)` on
`R[X]` realize `IsPQGenWeylTriple s h 1 q`. -/
noncomputable def qDerivShiftOp (s : ℕ) (q h : R) : Module.End R R[X] :=
  h • ((mulXOp ^ s) * pqDeriv (1 : R) q)

@[simp] lemma qDerivShiftOp_apply (s : ℕ) (q h : R) (g : R[X]) :
    qDerivShiftOp s q h g = h • (Polynomial.X ^ s * pqDeriv (1 : R) q g) := by
  change h • ((mulXOp ^ s) (pqDeriv (1 : R) q g)) = _
  congr 1
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp, mulXOp_apply, ih, pow_succ', mul_assoc]

theorem isPQGenWeylTriple_qDerivShiftOp (s : ℕ) (q h : R) :
    IsPQGenWeylTriple s h (1 : R) q (qDerivShiftOp s q h) mulXOp (1 : Module.End R R[X]) := by
  rw [isPQGenWeylTriple_iff]
  refine ⟨?_, by simp, by simp⟩
  refine LinearMap.ext fun g ↦ ?_
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ =>
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_add] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
  | monomial n a =>
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, mul_one,
      qDerivShiftOp_apply, mulXOp_apply, Polynomial.X_mul_monomial, pqDeriv_monomial,
      pqInt_one_left, Nat.add_sub_cancel]
    have hXmul : ∀ (m k : ℕ) (b : R), Polynomial.X ^ m * Polynomial.monomial k b =
        Polynomial.monomial (m + k) b := by
      intro m k b
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add,
        Polynomial.C_mul_X_pow_eq_monomial]
    have hpowOp : (mulXOp ^ s : Module.End R R[X]) (Polynomial.monomial n a) =
        Polynomial.monomial (s + n) a := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, mulXOp_apply, Polynomial.X_mul_monomial,
          show s + n + 1 = s + 1 + n by omega]
    change _ - _ = h • (mulXOp ^ s) ((1 : Module.End R R[X]) (Polynomial.monomial n a))
    rw [one_apply_eq_self, hXmul, hXmul, hpowOp, Polynomial.smul_monomial, smul_eq_mul]
    cases n with
    | zero =>
      simp [QAnalogue.qInt_one_right, Polynomial.smul_monomial, smul_eq_mul]
    | succ n =>
      rw [Nat.add_sub_cancel, Polynomial.smul_monomial, Polynomial.X_mul_monomial,
        Polynomial.smul_monomial, sub_eq_add_neg, ← map_neg (Polynomial.monomial (s + n + 1)),
        show s + (n + 1) = s + n + 1 by omega, ← map_add (Polynomial.monomial (s + n + 1)),
        Polynomial.smul_monomial, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      congr 1
      rw [QAnalogue.qInt_succ']
      ring

end UnivariatePolyRep

section BivariatePBWRep

variable (R : Type*) [CommRing R]

/-- Unique `R`-linear endomorphism of `MvPolynomial (Fin 2) R` prescribed by its values on
basis monomials `MvPolynomial.monomial e 1`. -/
noncomputable def mvMonomialLinear
    (fn : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) R) :
    Module.End R (MvPolynomial (Fin 2) R) :=
  (Finsupp.lsum R fun e : Fin 2 →₀ ℕ ↦
    (LinearMap.ringLmapEquivSelf R R (MvPolynomial (Fin 2) R)).symm (fn e)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

private lemma mvMonomialLinear_monomial
    (fn : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) R) (e : Fin 2 →₀ ℕ) (c : R) :
    mvMonomialLinear R fn (MvPolynomial.monomial e c) = c • fn e := by
  change (Finsupp.lsum R _ (AddMonoidAlgebra.coeffLinearEquiv R (AddMonoidAlgebra.single e c))) = _
  rw [AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.lsum_single]
  rfl

/-- Bivariate multiplication operator $Y(x^a z^b) = x^{a+1} z^b$ on `MvPolynomial (Fin 2) R`. -/
noncomputable def bivYOp :
    Module.End R (MvPolynomial (Fin 2) R) :=
  LinearMap.mulLeft R (MvPolynomial.X 0)

variable {R}

/-- Bivariate scaling-shift operator $Z_p(x^a z^b) = p^a x^a z^{b+1}$ on `MvPolynomial (Fin 2) R`.
-/
noncomputable def bivZOp (p : R) : Module.End R (MvPolynomial (Fin 2) R) :=
  mvMonomialLinear R fun e ↦
    MvPolynomial.monomial (e + Finsupp.single 1 1) (p ^ (e 0))

/-- Bivariate $(p, q)$-derivative operator $X(x^a z^b) = h [a]_{p, q} x^{a-1} z^{b+1}$ on
`MvPolynomial (Fin 2) R`. -/
noncomputable def bivXOp (p q h : R) : Module.End R (MvPolynomial (Fin 2) R) :=
  mvMonomialLinear R fun e ↦
    if 0 < e 0 then
      MvPolynomial.monomial (e - Finsupp.single 0 1 + Finsupp.single 1 1) (h * pqInt p q (e 0))
    else
      0

lemma bivYOp_monomial (a b : ℕ) (c : R) :
    bivYOp R (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c) =
      MvPolynomial.monomial (Finsupp.single 0 (a + 1) + Finsupp.single 1 b) c := by
  change (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) *
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c = _
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← add_assoc,
    ← Finsupp.single_add, add_comm 1 a]

lemma bivZOp_monomial (p : R) (a b : ℕ) (c : R) :
    bivZOp p (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 (b + 1)) (c * p ^ a) := by
  rw [bivZOp, mvMonomialLinear_monomial]
  have h0 : (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) 0 = a := by simp
  have he : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b + Finsupp.single 1 1 =
      Finsupp.single 0 a + Finsupp.single 1 (b + 1) := by
    rw [add_assoc, ← Finsupp.single_add]
  rw [h0, he, MvPolynomial.smul_monomial, smul_eq_mul]

lemma bivXOp_monomial_zero (p q h : R) (b : ℕ) (c : R) :
    bivXOp p q h (MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 b) c) = 0 := by
  rw [bivXOp, mvMonomialLinear_monomial]
  have h0 : ((Finsupp.single (0 : Fin 2) 0 + Finsupp.single (1 : Fin 2) b) : Fin 2 →₀ ℕ) 0 = 0 := by
    simp
  rw [h0, ite_eq_right (Nat.lt_irrefl 0), smul_zero]

lemma bivXOp_monomial_succ (p q h : R) (a b : ℕ) (c : R) :
    bivXOp p q h (MvPolynomial.monomial (Finsupp.single 0 (a + 1) + Finsupp.single 1 b) c) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 (b + 1))
        (c * (h * pqInt p q (a + 1))) := by
  rw [bivXOp, mvMonomialLinear_monomial]
  have h0 : (Finsupp.single (0 : Fin 2) (a + 1) + Finsupp.single (1 : Fin 2) b) 0 = a + 1 := by
    simp
  have he : Finsupp.single (0 : Fin 2) (a + 1) + Finsupp.single 1 b - Finsupp.single 0 1 +
      Finsupp.single 1 1 = Finsupp.single 0 a + Finsupp.single 1 (b + 1) := by
    ext i
    fin_cases i <;> simp
  rw [h0, ite_eq_left (Nat.succ_pos a), he, MvPolynomial.smul_monomial, smul_eq_mul]

private lemma mvPoly_ext_op {F G : Module.End R (MvPolynomial (Fin 2) R)}
    (h : ∀ a b : ℕ,
      F (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1) =
        G (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1)) : F = G := by
  refine LinearMap.ext fun f ↦ ?_
  induction f using MvPolynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | monomial e c =>
    have he : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
      ext i
      fin_cases i <;> simp
    rw [he, ← mul_one c, ← MvPolynomial.C_mul_monomial, MvPolynomial.C_mul', map_smul, map_smul, h]

/-- The bivariate polynomial operators `(bivXOp p q h, bivYOp R, bivZOp p)` realize
`IsPQGenWeylTriple 0 h p q` on `MvPolynomial (Fin 2) R` for ALL parameters $p, q, h \in R$. -/
theorem isPQGenWeylTriple_bivOp (p q h : R) :
    IsPQGenWeylTriple 0 h p q (bivXOp p q h) (bivYOp R) (bivZOp p) := by
  rw [isPQGenWeylTriple_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine mvPoly_ext_op fun a b ↦ ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, pow_zero, one_mul,
      bivYOp_monomial, bivZOp_monomial, MvPolynomial.smul_monomial, smul_eq_mul]
    cases a with
    | zero =>
      rw [bivXOp_monomial_succ, bivXOp_monomial_zero, map_zero, smul_zero, sub_zero, pqInt_one,
        mul_one, one_mul, pow_zero, mul_one]
    | succ a =>
      rw [bivXOp_monomial_succ, bivXOp_monomial_succ, bivYOp_monomial, MvPolynomial.smul_monomial,
        smul_eq_mul, sub_eq_add_neg, ← map_neg, ← map_add]
      congr 1
      rw [pqInt_succ']
      ring
  · refine mvPoly_ext_op fun a b ↦ ?_
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, bivYOp_monomial, bivZOp_monomial,
      MvPolynomial.smul_monomial, smul_eq_mul, pow_succ']
    congr 1
    ring
  · refine mvPoly_ext_op fun a b ↦ ?_
    simp only [mul_apply_eq_comp, LinearMap.smul_apply]
    cases a with
    | zero =>
      rw [bivZOp_monomial, bivXOp_monomial_zero, bivXOp_monomial_zero, map_zero, smul_zero]
    | succ a =>
      rw [bivZOp_monomial, bivXOp_monomial_succ, bivXOp_monomial_succ, bivZOp_monomial,
        MvPolynomial.smul_monomial, smul_eq_mul, pow_succ']
      congr 1
      ring

lemma bivYOp_pow_monomial (r a b : ℕ) (c : R) :
    (bivYOp R ^ r) (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c) =
      MvPolynomial.monomial (Finsupp.single 0 (a + r) + Finsupp.single 1 b) c := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, bivYOp_monomial, add_assoc]

lemma bivZOp_pow_monomial (p : R) (u a b : ℕ) (c : R) :
    (bivZOp p ^ u) (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 (b + u)) (c * (p ^ a) ^ u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, bivZOp_monomial, add_assoc, mul_assoc, pow_succ']
    congr 2
    ring

lemma bivXOp_pow_monomial (p q h : R) (t m : ℕ) :
    (bivXOp p q h ^ t) (MvPolynomial.monomial (Finsupp.single 0 m + Finsupp.single 1 0) 1) =
      if t ≤ m then
        MvPolynomial.monomial (Finsupp.single 0 (m - t) + Finsupp.single 1 t)
          (h ^ t * pqStepProd p q 0 m t)
      else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    rcases le_or_gt (t + 1) m with htm | hlt
    · have ht0 : t ≤ m := Nat.le_of_succ_le htm
      have hsub : m - t = (m - (t + 1)) + 1 := by omega
      rw [ite_eq_left ht0, hsub, bivXOp_monomial_succ, ← hsub, pqStepProd_zero, ite_eq_left ht0]
      simp only [pqStepProd_zero, ite_eq_left htm, Finset.prod_range_succ, pow_succ']
      congr 1
      ring
    · rw [ite_eq_right (not_le.mpr hlt)]
      rcases le_or_gt t m with ht0 | htgt
      · rw [ite_eq_left ht0]
        obtain rfl : t = m := by omega
        rw [Nat.sub_self, bivXOp_monomial_zero]
      · rw [ite_eq_right (not_le.mpr htgt), map_zero]

/-- PBW linear independence of the normal-ordered monomials $Y^r Z_p^u X^t$ in the bivariate
operator representation of $A_{0; h \mid p, q}$ whenever `h` and every `[n]_{p, q}` ($n > 0$) are
nonzero in an integral domain `R`. -/
theorem linearIndependent_bivOp_monomials [IsDomain R] {p q h : R}
    (hh : h ≠ 0) (hpq : ∀ n : ℕ, 0 < n → pqInt p q n ≠ 0) :
    LinearIndependent R
      (fun k : ℕ × ℕ × ℕ ↦ (bivYOp R ^ k.1) * (bivZOp p ^ k.2.1) * (bivXOp p q h ^ k.2.2)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg k hk
  by_contra hgk
  let sNe : Finset (ℕ × ℕ × ℕ) := s.filter (fun x ↦ g x ≠ 0)
  have hkNe : k ∈ sNe := Finset.mem_filter.mpr ⟨hk, hgk⟩
  have hne : sNe.Nonempty := ⟨k, hkNe⟩
  let t0 : ℕ := (sNe.image fun x ↦ x.2.2).min' (hne.image _)
  have ht0_mem : t0 ∈ sNe.image fun x ↦ x.2.2 := Finset.min'_mem _ _
  have ht0_min : ∀ x ∈ sNe, t0 ≤ x.2.2 := fun x hx ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
  obtain ⟨k0, hk0_mem, hk0_t⟩ := Finset.mem_image.mp ht0_mem
  have hk0_s : k0 ∈ s := (Finset.mem_filter.mp hk0_mem).1
  have hk0_ne : g k0 ≠ 0 := (Finset.mem_filter.mp hk0_mem).2
  let v0 : MvPolynomial (Fin 2) R :=
    MvPolynomial.monomial (Finsupp.single 0 t0 + Finsupp.single 1 0) 1
  have hsum0 : (∑ i ∈ s, g i • ((bivYOp R ^ i.1) * (bivZOp p ^ i.2.1) *
      (bivXOp p q h ^ i.2.2))) v0 = 0 := by rw [hg]; rfl
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp] at hsum0
  have hterm : ∀ i ∈ s,
      g i • (bivYOp R ^ i.1) ((bivZOp p ^ i.2.1) ((bivXOp p q h ^ i.2.2) v0)) =
        if i.2.2 = t0 then
          MvPolynomial.monomial (Finsupp.single 0 i.1 + Finsupp.single 1 (t0 + i.2.1))
            (g i * (h ^ t0 * pqStepProd p q 0 t0 t0))
        else 0 := by
    intro i hi
    by_cases hgi : g i = 0
    · rw [hgi, zero_smul]
      split_ifs <;> simp
    · have hiNe : i ∈ sNe := Finset.mem_filter.mpr ⟨hi, hgi⟩
      have hle : t0 ≤ i.2.2 := ht0_min i hiNe
      by_cases heq : i.2.2 = t0
      · rw [ite_eq_left heq]
        dsimp only [v0]
        rw [heq, bivXOp_pow_monomial, ite_eq_left (le_refl t0), Nat.sub_self,
          bivZOp_pow_monomial, pow_zero, one_pow, mul_one, bivYOp_pow_monomial, zero_add,
          MvPolynomial.smul_monomial, smul_eq_mul]
      · have hgt : t0 < i.2.2 := lt_of_le_of_ne hle (Ne.symm heq)
        rw [ite_eq_right heq]
        dsimp only [v0]
        rw [bivXOp_pow_monomial, ite_eq_right (not_le.mpr hgt), map_zero, map_zero, smul_zero]
  have hcoeff0 :
      (∑ i ∈ s, g i • (bivYOp R ^ i.1) ((bivZOp p ^ i.2.1) ((bivXOp p q h ^ i.2.2) v0))).coeff
        (Finsupp.single 0 k0.1 + Finsupp.single 1 (t0 + k0.2.1)) =
      g k0 * (h ^ t0 * pqStepProd p q 0 t0 t0) := by
    rw [Finset.sum_congr rfl hterm, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single k0]
    · rw [ite_eq_left hk0_t, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro i _ hik
      split_ifs with hit
      · rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hik
        have hr : i.1 = k0.1 := by
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
          simpa using h0
        have hu : i.2.1 = k0.2.1 := by
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
          simpa using h1
        exact Prod.ext hr (Prod.ext hu (hit.trans hk0_t.symm))
      · simp
    · intro hk0n
      exact absurd hk0_s hk0n
  rw [hsum0, AddMonoidAlgebra.coeff_zero] at hcoeff0
  have hstep_ne : pqStepProd p q 0 t0 t0 ≠ 0 := by
    rw [pqStepProd_zero, ite_eq_left (le_refl t0)]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ hpq (t0 - j) ?_
    have hjlt : j < t0 := Finset.mem_range.mp hj
    omega
  have hprod_ne : g k0 * (h ^ t0 * pqStepProd p q 0 t0 t0) ≠ 0 :=
    mul_ne_zero hk0_ne (mul_ne_zero (pow_ne_zero t0 hh) hstep_ne)
  exact hprod_ne hcoeff0.symm

end BivariatePBWRep

section GeneralDegreeRep

variable (R : Type*) [CommRing R]

/-- Multiplication by the first variable $x_0$ on both components of
`MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R`, realizing $Y$ for arbitrary $s \in \mathbb{N}$.
-/
noncomputable def truncBivYOp :
    Module.End R (MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R) :=
  LinearMap.prodMap (bivYOp R) (bivYOp R)

variable {R}

private noncomputable def zDiagScaleOp (p : R) : Module.End R (MvPolynomial (Fin 2) R) :=
  mvMonomialLinear R fun e ↦ MvPolynomial.monomial e (p ^ (e 0 + e 1))

private noncomputable def xShiftStepOp (α q : R) : Module.End R (MvPolynomial (Fin 2) R) :=
  mvMonomialLinear R fun e ↦
    MvPolynomial.monomial (e + Finsupp.single 1 1) (α * q ^ (e 0))

private noncomputable def xCrossDerivOp (s : ℕ) (p q h : R) :
    Module.End R (MvPolynomial (Fin 2) R) :=
  mvMonomialLinear R fun e ↦
    if 0 < e 0 then
      MvPolynomial.monomial (e - Finsupp.single 0 1 + Finsupp.single 0 s)
        (h * p ^ (e 1) * pqInt p q (e 0))
    else
      0

/-- Nilpotent-degree-two scaling operator $(f, g) \mapsto (0, \sigma_p(f))$ realizing $Z_p$ on
`MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R` for arbitrary $s, p, q, h$. -/
noncomputable def truncBivZOp (p : R) :
    Module.End R (MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R) :=
  LinearMap.inr R _ _ ∘ₗ zDiagScaleOp p ∘ₗ LinearMap.fst R _ _

/-- Upper-triangular $(p, q)$-shift-derivative operator realizing $X$ on
`MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R` for arbitrary $s \in \mathbb{N}$ and
$p, q, h \in R$. -/
noncomputable def truncBivXOp (s : ℕ) (p q h : R) :
    Module.End R (MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R) :=
  (xShiftStepOp 1 q ∘ₗ LinearMap.fst R _ _).prod
    (xCrossDerivOp s p q h ∘ₗ LinearMap.fst R _ _ +
      xShiftStepOp (p ^ 2) q ∘ₗ LinearMap.snd R _ _)

private lemma zDiagScaleOp_monomial (p : R) (a b : ℕ) (c : R) :
    zDiagScaleOp p (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) (c * p ^ (a + b)) := by
  rw [zDiagScaleOp, mvMonomialLinear_monomial]
  have he0 : (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) 0 = a := by simp
  have he1 : (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) 1 = b := by simp
  rw [he0, he1, MvPolynomial.smul_monomial, smul_eq_mul]

private lemma xShiftStepOp_monomial (α q : R) (a b : ℕ) (c : R) :
    xShiftStepOp α q (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 (b + 1))
        (c * (α * q ^ a)) := by
  rw [xShiftStepOp, mvMonomialLinear_monomial]
  have he0 : (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) 0 = a := by simp
  have he : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b + Finsupp.single 1 1 =
      Finsupp.single 0 a + Finsupp.single 1 (b + 1) := by
    rw [add_assoc, ← Finsupp.single_add]
  rw [he0, he, MvPolynomial.smul_monomial, smul_eq_mul]

private lemma xCrossDerivOp_monomial_zero (s : ℕ) (p q h : R) (b : ℕ) (c : R) :
    xCrossDerivOp s p q h (MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 b) c) =
      0 := by
  rw [xCrossDerivOp, mvMonomialLinear_monomial]
  have he0 : ((Finsupp.single (0 : Fin 2) 0 + Finsupp.single (1 : Fin 2) b) : Fin 2 →₀ ℕ) 0 =
      0 := by simp
  rw [he0, ite_eq_right (Nat.lt_irrefl 0), smul_zero]

private lemma xCrossDerivOp_monomial_succ (s : ℕ) (p q h : R) (a b : ℕ) (c : R) :
    xCrossDerivOp s p q h
        (MvPolynomial.monomial (Finsupp.single 0 (a + 1) + Finsupp.single 1 b) c) =
      MvPolynomial.monomial (Finsupp.single 0 (a + s) + Finsupp.single 1 b)
        (c * (h * p ^ b * pqInt p q (a + 1))) := by
  rw [xCrossDerivOp, mvMonomialLinear_monomial]
  have he0 : (Finsupp.single (0 : Fin 2) (a + 1) + Finsupp.single (1 : Fin 2) b) 0 = a + 1 := by
    simp
  have he1 : (Finsupp.single (0 : Fin 2) (a + 1) + Finsupp.single (1 : Fin 2) b) 1 = b := by
    simp
  have he : Finsupp.single (0 : Fin 2) (a + 1) + Finsupp.single 1 b - Finsupp.single 0 1 +
      Finsupp.single 0 s = Finsupp.single 0 (a + s) + Finsupp.single 1 b := by
    ext i
    fin_cases i <;> simp [Nat.add_comm]
  rw [he0, he1, ite_eq_left (Nat.succ_pos a), he, MvPolynomial.smul_monomial, smul_eq_mul]

private lemma prod_mvPoly_ext_op
    {F G : Module.End R (MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R)}
    (hl : ∀ a b : ℕ,
      F (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1, 0) =
        G (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1, 0))
    (hr : ∀ a b : ℕ,
      F (0, MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1) =
        G (0, MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1)) : F = G := by
  have h1 : F ∘ₗ LinearMap.inl R _ _ = G ∘ₗ LinearMap.inl R _ _ := by
    refine LinearMap.ext fun f ↦ ?_
    induction f using MvPolynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | monomial e c =>
      have he : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
        ext i; fin_cases i <;> simp
      rw [he, ← mul_one c, ← MvPolynomial.C_mul_monomial, MvPolynomial.C_mul', map_smul, map_smul]
      exact congrArg (c • ·) (hl (e 0) (e 1))
  have h2 : F ∘ₗ LinearMap.inr R _ _ = G ∘ₗ LinearMap.inr R _ _ := by
    refine LinearMap.ext fun f ↦ ?_
    induction f using MvPolynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | monomial e c =>
      have he : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
        ext i; fin_cases i <;> simp
      rw [he, ← mul_one c, ← MvPolynomial.C_mul_monomial, MvPolynomial.C_mul', map_smul, map_smul]
      exact congrArg (c • ·) (hr (e 0) (e 1))
  refine LinearMap.ext fun x ↦ ?_
  have hx : x = LinearMap.inl R _ _ x.1 + LinearMap.inr R _ _ x.2 := by ext <;> simp
  rw [hx, map_add, map_add]
  exact congrArg₂ (· + ·) (LinearMap.congr_fun h1 x.1) (LinearMap.congr_fun h2 x.2)

@[simp] lemma truncBivYOp_apply (f g : MvPolynomial (Fin 2) R) :
    truncBivYOp R (f, g) = (bivYOp R f, bivYOp R g) := by rfl

private lemma truncBivZOp_apply (p : R) (f g : MvPolynomial (Fin 2) R) :
    truncBivZOp p (f, g) = (0, zDiagScaleOp p f) := by rfl

private lemma truncBivXOp_apply (s : ℕ) (p q h : R) (f g : MvPolynomial (Fin 2) R) :
    truncBivXOp s p q h (f, g) =
      (xShiftStepOp 1 q f, xCrossDerivOp s p q h f + xShiftStepOp (p ^ 2) q g) := by rfl

/-- For every $s \in \mathbb{N}$ and all parameters $p, q, h \in R$, the operators
`(truncBivXOp s p q h, truncBivYOp R, truncBivZOp p)` realize `IsPQGenWeylTriple s h p q` on
`MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R`. -/
theorem isPQGenWeylTriple_truncBivOp (s : ℕ) (p q h : R) :
    IsPQGenWeylTriple s h p q (truncBivXOp s p q h) (truncBivYOp R) (truncBivZOp p) := by
  have hYpow : ∀ (r a b : ℕ) (c : R),
      (truncBivYOp R ^ r)
        (0, MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c) =
      (0, MvPolynomial.monomial (Finsupp.single 0 (a + r) + Finsupp.single 1 b) c) := by
    intro r a b c
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, truncBivYOp_apply, map_zero, bivYOp_monomial, add_assoc]
  rw [isPQGenWeylTriple_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine prod_mvPoly_ext_op (fun a b ↦ ?_) (fun a b ↦ ?_)
    · simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply]
      rw [truncBivYOp_apply, map_zero, bivYOp_monomial, truncBivXOp_apply, map_zero, add_zero,
        xShiftStepOp_monomial, truncBivXOp_apply, map_zero, add_zero, xShiftStepOp_monomial,
        truncBivYOp_apply, bivYOp_monomial, truncBivZOp_apply, zDiagScaleOp_monomial, hYpow]
      apply Prod.ext
      · simp only [Prod.fst_sub, Prod.smul_mk, smul_zero, MvPolynomial.smul_monomial,
          smul_eq_mul, one_mul, pow_succ', sub_eq_zero]
      · simp only [Prod.snd_sub, Prod.smul_mk, MvPolynomial.smul_monomial, smul_eq_mul]
        cases a with
        | zero =>
          rw [xCrossDerivOp_monomial_succ, xCrossDerivOp_monomial_zero, map_zero, smul_zero,
            sub_zero, pqInt_one, mul_one, one_mul, zero_add]
          congr 1
          ring
        | succ a =>
          rw [xCrossDerivOp_monomial_succ, xCrossDerivOp_monomial_succ, bivYOp_monomial,
            MvPolynomial.smul_monomial, smul_eq_mul, sub_eq_add_neg,
            show a + s + 1 = a + 1 + s by omega, ← map_neg, ← map_add]
          congr 1
          rw [pqInt_succ', show a + 1 + b = (a + 1) + b by rfl, pow_add]
          ring
    · simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply]
      rw [truncBivYOp_apply, map_zero, bivYOp_monomial, truncBivXOp_apply, map_zero, map_zero,
        zero_add, xShiftStepOp_monomial, truncBivXOp_apply, map_zero, map_zero, zero_add,
        xShiftStepOp_monomial, truncBivYOp_apply, map_zero, bivYOp_monomial, truncBivZOp_apply,
        map_zero]
      have h0pow : (truncBivYOp R ^ s) (0, 0) = 0 := map_zero _
      rw [h0pow, smul_zero]
      apply Prod.ext
      · simp
      · simp only [Prod.snd_sub, Prod.smul_mk, Prod.snd_zero, MvPolynomial.smul_monomial,
          smul_eq_mul, pow_succ', sub_eq_zero]
        congr 1
        ring
  · refine prod_mvPoly_ext_op (fun a b ↦ ?_) (fun a b ↦ ?_)
    · simp only [mul_apply_eq_comp, LinearMap.smul_apply]
      rw [truncBivYOp_apply, map_zero, bivYOp_monomial, truncBivZOp_apply, zDiagScaleOp_monomial,
        truncBivZOp_apply, zDiagScaleOp_monomial, truncBivYOp_apply, map_zero, bivYOp_monomial,
        Prod.smul_mk, smul_zero, MvPolynomial.smul_monomial, smul_eq_mul]
      congr 2
      rw [show a + 1 + b = (a + b) + 1 by omega, pow_succ]
      ring
    · simp only [mul_apply_eq_comp, LinearMap.smul_apply]
      rw [truncBivYOp_apply, map_zero, truncBivZOp_apply, map_zero, truncBivZOp_apply, map_zero,
        truncBivYOp_apply, map_zero]
      simp
  · refine prod_mvPoly_ext_op (fun a b ↦ ?_) (fun a b ↦ ?_)
    · simp only [mul_apply_eq_comp, LinearMap.smul_apply]
      rw [truncBivZOp_apply, zDiagScaleOp_monomial, truncBivXOp_apply, map_zero, map_zero, zero_add,
        xShiftStepOp_monomial, truncBivXOp_apply, map_zero, add_zero, xShiftStepOp_monomial,
        truncBivZOp_apply, zDiagScaleOp_monomial, Prod.smul_mk, smul_zero,
        MvPolynomial.smul_monomial, smul_eq_mul]
      congr 2
      rw [show a + (b + 1) = (a + b) + 1 by omega, pow_succ]
      ring
    · simp [mul_apply_eq_comp, truncBivZOp_apply, truncBivXOp_apply]

/-- Action of $Y^r Z_p X^t$ on $(1, 0)$ in the general-degree representation `truncBivOp`,
evaluating to $(0, p^t x_0^r x_1^t)$ and witnessing linear independence of first-order $Z_p$
monomials for all $s \in \mathbb{N}$. -/
lemma truncBivOp_Y_pow_Z_X_pow_apply (s : ℕ) (p q h : R) (r t : ℕ) :
    ((truncBivYOp R ^ r) * truncBivZOp p * (truncBivXOp s p q h ^ t)) (1, 0) =
      (0, MvPolynomial.monomial (Finsupp.single 0 r + Finsupp.single 1 t) (p ^ t)) := by
  have h1 : (1 : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 0) 1 := by simp
  have hX : (truncBivXOp s p q h ^ t) (1, 0) =
      (MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 t) 1, 0) := by
    induction t with
    | zero => rw [h1]; rfl
    | succ t ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, truncBivXOp_apply, xShiftStepOp_monomial,
        xCrossDerivOp_monomial_zero, map_zero, add_zero, pow_zero, mul_one, mul_one]
  have hZ : truncBivZOp p ((truncBivXOp s p q h ^ t) (1, 0)) =
      (0, MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 t) (p ^ t)) := by
    rw [hX, truncBivZOp_apply, zDiagScaleOp_monomial, zero_add, one_mul]
  rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, hZ]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, truncBivYOp_apply, map_zero, bivYOp_monomial]

/-- Action of $Y^r X^t$ on $(1, 0)$ in the general-degree representation `truncBivOp`,
evaluating to $(x_0^r x_1^t, 0)$. -/
lemma truncBivOp_Y_pow_X_pow_apply (s : ℕ) (p q h : R) (r t : ℕ) :
    ((truncBivYOp R ^ r) * (truncBivXOp s p q h ^ t)) (1, 0) =
      (MvPolynomial.monomial (Finsupp.single 0 r + Finsupp.single 1 t) 1, 0) := by
  have h1 : (1 : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 0) 1 := by simp
  have hX : (truncBivXOp s p q h ^ t) (1, 0) =
      (MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 t) 1, 0) := by
    induction t with
    | zero => rw [h1]; rfl
    | succ t ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, truncBivXOp_apply, xShiftStepOp_monomial,
        xCrossDerivOp_monomial_zero, map_zero, add_zero, pow_zero, mul_one, mul_one]
  rw [mul_apply_eq_comp, hX]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, truncBivYOp_apply, map_zero, bivYOp_monomial]

end GeneralDegreeRep

end ConcreteRepresentations

end Papers.arxiv_2606_22585
