module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Lahcen Oussi, Matthias
   Schork, "Normal ordering in the $(p,q)$-deformed generalized Weyl algebra. I: Algebraic
   Framework and Combinatorial Identities", arXiv:2606.22585 (v3),
   https://arxiv.org/abs/2606.22585v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Twin-Basic Numbers, Factorials, Binomials, and the $(p, q)$-Derivative

This module develops the twin-basic $(p, q)$-combinatorial functions and algebraic
$(p, q)$-derivative for Toufik Mansour, Lahcen Oussi, and Matthias Schork, *Normal ordering in
the $(p,q)$-deformed generalized Weyl algebra. I: Algebraic Framework and Combinatorial
Identities* (`arXiv:2606.22585v3`), building on `PaperLib.RingTheory.HabiroRing.QAnalogue`
(`QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.qBinom`).

## Main declarations

- `pqInt`, `pqIntZ`: twin-basic $(p, q)$-numbers $[n]_{p, q}$ and signed integer extensions
  $[m]_{p, q}$ over units $p, q \in R^\times$.
- `pqFactorial`, `pqBinom`, `pqGenFactorial`, `pqStepProd`: $(p, q)$-factorials $[n]_{p, q}!$,
  $(p, q)$-binomial coefficients $\binom{n}{k}_{p, q}$, generalized factorials
  $[x \mid z]_{n \mid p, q}$, and step-shifted rising/falling products $a_{s; p, q}(n, k)$.
- `add_pow_of_skewCommute`, `smul_add_smul_pow_of_skewCommute`: Potter--Sch\"utzenberger
  skew-commutative binomial theorem.
- `pqDeriv`, `sub_mul_X_mul_pqDeriv`, `eval_pqDeriv_eq_div`, `pqDeriv_mul`,
  `pqDeriv_one_left_X_pow`, `one_sub_mul_X_mul_pqDeriv_one_left`, `eval_pqDeriv_one_left_eq_div`:
  the algebraic $(p, q)$-derivative $D_{p, q}$ on $R[X]$, its difference equation, its
  $(p, q)$-Leibniz rule, and its $p = 1$ Jackson specialization $D_{1, q} = D_q$.

## Source correspondence

- Section 1 & Section 2 (`TLM_Part_I_arXiv_v3.tex`, `arXiv:2606.22585v3`): twin-basic numbers
  `[n]_{p,q}`, factorials `[n]_{p,q}!`, binomials `\binom{n}{k}_{p,q}` (`pqInt`, `pqFactorial`,
  `pqBinom`, `pqBinom_mul_pqFactorial_mul_pqFactorial`), algebraic $(p, q)$-derivative `D_{p, q}`
  (`pqDeriv`, `sub_mul_X_mul_pqDeriv`, `eval_pqDeriv_eq_div`), and $D_{1, q} = D_q$
  specialization (`coeff_pqDeriv_one_left`, `pqDeriv_one_left_X_pow`,
  `one_sub_mul_X_mul_pqDeriv_one_left`, `eval_pqDeriv_one_left_eq_div`).
- Section 2.2 (`[x | z]_{n | p, q}`) & Section 3.1 (`a_{s; p, q}(n, k)`):
  `pqGenFactorial`, `pqStepProd`, `pqGenFactorial_eq_pqStepProd`, `add_pow_of_skewCommute`.

## Implementation notes

`pqInt`, `pqFactorial`, `pqBinom`, `pqScale`, and `pqDeriv` remain defined locally on top of
`PaperLib.RingTheory.HabiroRing.QAnalogue` for two reasons:
- `PaperLib.Combinatorics.Enumerative.PQAnalogue`,
  `PaperLib.RingTheory.HabiroRing.QFallingFactorial`, and
  `PaperLib.RingTheory.HabiroRing.PQAnalogue` currently fail to build under Lean `v4.36.0` on
  `HEAD` (while `PaperLib/` is strictly add-only in this revisit); and
- `PaperLib.Analysis.QCalculus.TwinNumber` imports
  `Mathlib.Analysis.SpecialFunctions.Pow.Real`, whose full `Mathlib.Analysis` dependency cone
  exceeds the workspace `runLinter` (`importAll := true`) memory budget on downstream modules.

## Formalization notes

None recorded in this module; see `Papers/arxiv_2606_22585/README.md` (`## Formalization Notes`)
for source discrepancies and operator-level counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2606_22585

open scoped Polynomial

section TwinBasicNumbers

section Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Twin-basic $(p, q)$-number $[n]_{p, q} = \sum_{i = 0}^{n - 1} p^{n - 1 - i} q^i$ in any
commutative semiring `R`. -/
def pqInt (p q : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, p ^ (n - 1 - i) * q ^ i

/-- Explicit finite-sum unfolding of `pqInt`. -/
lemma pqInt_def (p q : R) (n : ℕ) :
    pqInt p q n = ∑ i ∈ Finset.range n, p ^ (n - 1 - i) * q ^ i := rfl

/-- Base case $[0]_{p, q} = 0$. -/
@[simp, grind =] lemma pqInt_zero (p q : R) : pqInt p q 0 = 0 := by
  simp [pqInt_def]

/-- Evaluation $[1]_{p, q} = 1$. -/
@[simp, grind =] lemma pqInt_one (p q : R) : pqInt p q 1 = 1 := by
  simp [pqInt_def]

/-- Evaluation $[2]_{p, q} = p + q$. -/
lemma pqInt_two (p q : R) : pqInt p q 2 = p + q := by
  simp [pqInt_def, Finset.sum_range_succ]

/-- Step recurrence $[n + 1]_{p, q} = q^n + p [n]_{p, q}$. -/
@[grind =] lemma pqInt_succ (p q : R) (n : ℕ) :
    pqInt p q (n + 1) = q ^ n + p * pqInt p q n := by
  rw [pqInt_def, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
    pqInt_def, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  cases n with
  | zero => exact absurd (Finset.mem_range.mp hi) (Nat.not_lt_zero _)
  | succ m =>
    have hm : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub' : m + 1 - i = (m - i) + 1 := by omega
    rw [Nat.add_sub_cancel, hsub', pow_succ', mul_assoc]

/-- Symmetry of twin-basic numbers: $[n]_{p, q} = [n]_{q, p}$. -/
lemma pqInt_comm (p q : R) (n : ℕ) : pqInt p q n = pqInt q p n := by
  rw [pqInt_def, pqInt_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt : i < n := Finset.mem_range.mp hi
  have h1 : n - 1 - (n - 1 - i) = i := by omega
  rw [h1, mul_comm]

/-- Symmetric step recurrence $[n + 1]_{p, q} = p^n + q [n]_{p, q}$. -/
lemma pqInt_succ' (p q : R) (n : ℕ) :
    pqInt p q (n + 1) = p ^ n + q * pqInt p q n := by
  rw [pqInt_comm, pqInt_succ, pqInt_comm]

/-- Addition identity $[m + n]_{p, q} = p^n [m]_{p, q} + q^m [n]_{p, q}$. -/
lemma pqInt_add (p q : R) (m n : ℕ) :
    pqInt p q (m + n) = p ^ n * pqInt p q m + q ^ m * pqInt p q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, pqInt_succ, ih, pqInt_succ, pow_add, pow_succ p]
    ring

/-- Specialization $[n]_{1, q} = [n]_q$ to `QAnalogue.qInt`. -/
@[simp, grind =] lemma pqInt_one_left (q : R) (n : ℕ) :
    pqInt (1 : R) q n = QAnalogue.qInt q n := by
  simp [pqInt_def, QAnalogue.qInt_def]

/-- Specialization $[n]_{p, 1} = [n]_p$ to `QAnalogue.qInt`. -/
@[simp, grind =] lemma pqInt_one_right (p : R) (n : ℕ) :
    pqInt p (1 : R) n = QAnalogue.qInt p n := by
  rw [pqInt_comm, pqInt_one_left]

/-- Classical specialization $[n]_{1, 1} = n$. -/
@[grind =] lemma pqInt_one_one (n : ℕ) : pqInt (1 : R) 1 n = (n : R) := by
  rw [pqInt_one_left, QAnalogue.qInt_one_left]

/-- Homogeneous scaling $[n]_{c p, c q} = c^{n - 1} [n]_{p, q}$ for $n \ge 1$ ($0$ at $n = 0$). -/
lemma pqInt_mul_scale (c p q : R) (n : ℕ) :
    pqInt (c * p) (c * q) n = c ^ (n - 1) * pqInt p q n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pqInt_def, pqInt_def, Finset.mul_sum, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_pow, mul_pow]
    calc
      c ^ (n - i) * p ^ (n - i) * (c ^ i * q ^ i)
        = (c ^ (n - i) * c ^ i) * (p ^ (n - i) * q ^ i) := by ring
      _ = c ^ n * (p ^ (n - i) * q ^ i) := by rw [← pow_add, Nat.sub_add_cancel hi']

/-- Ring homomorphisms preserve `pqInt`. -/
lemma map_pqInt (f : R →+* S) (p q : R) (n : ℕ) :
    f (pqInt p q n) = pqInt (f p) (f q) n := by
  simp [pqInt_def]

/-- Relation to `QAnalogue.qInt` when $p$ is a unit:
$[n]_{p, q} = p^{n - 1} [n]_{q p^{-1}}$ (both sides vanish at $n = 0$). -/
lemma pqInt_eq_unit_pow_mul_qInt_left (p : Rˣ) (q : R) (n : ℕ) :
    pqInt (p : R) q n = (p : R) ^ (n - 1) * QAnalogue.qInt (q * ((p⁻¹ : Rˣ) : R)) n := by
  have hsc : pqInt (p : R) q n =
      pqInt ((p : R) * 1) ((p : R) * (q * ((p⁻¹ : Rˣ) : R))) n := by
    rw [mul_one, mul_left_comm, Units.mul_inv, mul_one]
  rw [hsc, pqInt_mul_scale, pqInt_one_left]

/-- Relation to `QAnalogue.qInt` when $q$ is a unit:
$[n]_{p, q} = q^{n - 1} [n]_{p q^{-1}}$ (both sides vanish at $n = 0$). -/
lemma pqInt_eq_unit_pow_mul_qInt_right (p : R) (q : Rˣ) (n : ℕ) :
    pqInt p (q : R) n = (q : R) ^ (n - 1) * QAnalogue.qInt (p * ((q⁻¹ : Rˣ) : R)) n := by
  rw [pqInt_comm, pqInt_eq_unit_pow_mul_qInt_left q p n]

end Semiring

section Ring

variable {R : Type*} [CommRing R]

/-- Telescoping identity $(p - q) [n]_{p, q} = p^n - q^n$ in any commutative ring `R`. -/
lemma sub_mul_pqInt (p q : R) (n : ℕ) : (p - q) * pqInt p q n = p ^ n - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pqInt_succ, mul_add, mul_left_comm (p - q) p, ih, pow_succ p, pow_succ q]
    ring

/-- Integer-indexed twin-basic number $[m]_{p, q}$ for units $p, q \in R^\times$ in a commutative
ring `R`, defined on negative integers by $[-(k + 1)]_{p, q} = -(p q)^{-(k + 1)} [k + 1]_{p, q}$. -/
def pqIntZ (p q : Rˣ) : ℤ → R
  | Int.ofNat k => pqInt (p : R) (q : R) k
  | Int.negSucc k => -((((p⁻¹ : Rˣ) * (q⁻¹ : Rˣ) : Rˣ) : R) ^ (k + 1) *
      pqInt (p : R) (q : R) (k + 1))

/-- Explicit structural unfolding of `pqIntZ`. -/
lemma pqIntZ_def (p q : Rˣ) (m : ℤ) :
    pqIntZ p q m =
      match m with
      | Int.ofNat k => pqInt (p : R) (q : R) k
      | Int.negSucc k => -((((p⁻¹ : Rˣ) * (q⁻¹ : Rˣ) : Rˣ) : R) ^ (k + 1) *
          pqInt (p : R) (q : R) (k + 1)) := rfl

/-- On natural numbers, `pqIntZ` agrees with `pqInt`. -/
@[simp, grind =] lemma pqIntZ_natCast (p q : Rˣ) (k : ℕ) :
    pqIntZ p q (k : ℤ) = pqInt (p : R) (q : R) k := rfl

/-- Base case $[0]_{p, q} = 0$ for `pqIntZ`. -/
@[simp, grind =] lemma pqIntZ_zero (p q : Rˣ) : pqIntZ p q 0 = 0 := pqInt_zero _ _

/-- Evaluation $[1]_{p, q} = 1$ for `pqIntZ`. -/
@[simp, grind =] lemma pqIntZ_one (p q : Rˣ) : pqIntZ p q 1 = 1 := pqInt_one _ _

/-- Negative integer evaluation for `pqIntZ`. -/
@[simp, grind =] lemma pqIntZ_negSucc (p q : Rˣ) (k : ℕ) :
    pqIntZ p q (Int.negSucc k) = -((((p⁻¹ : Rˣ) * (q⁻¹ : Rˣ) : Rˣ) : R) ^ (k + 1) *
      pqInt (p : R) (q : R) (k + 1)) := rfl

/-- Telescoping identity $(p - q) [m]_{p, q} = p^m - q^m$ for all $m \in \mathbb{Z}$ and units
$p, q \in R^\times$. -/
lemma sub_mul_pqIntZ (p q : Rˣ) (m : ℤ) :
    ((p : R) - (q : R)) * pqIntZ p q m = ((p ^ m : Rˣ) : R) - ((q ^ m : Rˣ) : R) := by
  cases m with
  | ofNat k =>
    simpa [pqIntZ_natCast] using sub_mul_pqInt (p : R) (q : R) k
  | negSucc k =>
    have hp : ((p ^ Int.negSucc k : Rˣ) : R) = ((p⁻¹ : Rˣ) : R) ^ (k + 1) := by
      have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [hneg, zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
    have hq : ((q ^ Int.negSucc k : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) ^ (k + 1) := by
      have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [hneg, zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [pqIntZ_negSucc, hp, hq, mul_neg, mul_left_comm, sub_mul_pqInt]
    have hcalc :
        ((((p⁻¹ : Rˣ) * (q⁻¹ : Rˣ) : Rˣ) : R) ^ (k + 1)) *
          ((p : R) ^ (k + 1) - (q : R) ^ (k + 1)) =
        ((q⁻¹ : Rˣ) : R) ^ (k + 1) - ((p⁻¹ : Rˣ) : R) ^ (k + 1) := by
      rw [Units.val_mul, mul_pow, mul_sub]
      congr 1
      · calc
          ((p⁻¹ : Rˣ) : R) ^ (k + 1) * ((q⁻¹ : Rˣ) : R) ^ (k + 1) * (p : R) ^ (k + 1)
            = (((p⁻¹ : Rˣ) : R) * (p : R)) ^ (k + 1) * ((q⁻¹ : Rˣ) : R) ^ (k + 1) := by
                rw [mul_pow]; ring
          _ = ((q⁻¹ : Rˣ) : R) ^ (k + 1) := by rw [Units.inv_mul, one_pow, one_mul]
      · calc
          ((p⁻¹ : Rˣ) : R) ^ (k + 1) * ((q⁻¹ : Rˣ) : R) ^ (k + 1) * (q : R) ^ (k + 1)
            = (((q⁻¹ : Rˣ) : R) * (q : R)) ^ (k + 1) * ((p⁻¹ : Rˣ) : R) ^ (k + 1) := by
                rw [mul_pow]; ring
          _ = ((p⁻¹ : Rˣ) : R) ^ (k + 1) := by rw [Units.inv_mul, one_pow, one_mul]
    rw [hcalc, neg_sub]

end Ring

section Field

variable {K : Type*} [Field K]

/-- Quotient formula $[n]_{p, q} = \frac{p^n - q^n}{p - q}$ over a field `K` when $p \neq q$. -/
lemma pqInt_eq_div {p q : K} (hpq : p ≠ q) (n : ℕ) :
    pqInt p q n = (p ^ n - q ^ n) / (p - q) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hpq) (by rw [mul_comm, sub_mul_pqInt])

/-- Quotient formula $[m]_{p, q} = \frac{p^m - q^m}{p - q}$ for integer indices $m \in \mathbb{Z}$
and nonzero $p \neq q$ in a field `K`. -/
lemma pqIntZ_eq_div (p q : Kˣ) (hpq : (p : K) ≠ (q : K)) (m : ℤ) :
    pqIntZ p q m = (((p ^ m : Kˣ) : K) - ((q ^ m : Kˣ) : K)) / ((p : K) - (q : K)) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hpq) (by rw [mul_comm, sub_mul_pqIntZ])

end Field

end TwinBasicNumbers

section FactorialsBinomialsAndSteps

section Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The $(p, q)$-factorial $[n]_{p, q}! = \prod_{i = 1}^n [i]_{p, q}$ defined recursively in a
commutative semiring `R`. -/
def pqFactorial (p q : R) : ℕ → R
  | 0 => 1
  | n + 1 => pqFactorial p q n * pqInt p q (n + 1)

/-- Base case $[0]_{p, q}! = 1$. -/
@[simp, grind =] lemma pqFactorial_zero (p q : R) : pqFactorial p q 0 = 1 := rfl

/-- Step recurrence $[n + 1]_{p, q}! = [n]_{p, q}! [n + 1]_{p, q}$. -/
@[grind =] lemma pqFactorial_succ (p q : R) (n : ℕ) :
    pqFactorial p q (n + 1) = pqFactorial p q n * pqInt p q (n + 1) := rfl

/-- Evaluation $[1]_{p, q}! = 1$. -/
@[simp, grind =] lemma pqFactorial_one (p q : R) : pqFactorial p q 1 = 1 := by
  simp [pqFactorial_succ]

/-- Product representation $[n]_{p, q}! = \prod_{i = 0}^{n - 1} [i + 1]_{p, q}$. -/
lemma pqFactorial_def (p q : R) (n : ℕ) :
    pqFactorial p q n = ∏ i ∈ Finset.range n, pqInt p q (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pqFactorial_succ, ih, Finset.prod_range_succ]

/-- Symmetry $[n]_{p, q}! = [n]_{q, p}!$. -/
lemma pqFactorial_comm (p q : R) (n : ℕ) : pqFactorial p q n = pqFactorial q p n := by
  simp only [pqFactorial_def, pqInt_comm]

/-- Specialization $[n]_{1, q}! = [n]_q!$ to `QAnalogue.qFactorial`. -/
@[simp, grind =] lemma pqFactorial_one_left (q : R) (n : ℕ) :
    pqFactorial (1 : R) q n = QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pqFactorial_succ, ih, pqInt_one_left, QAnalogue.qFactorial_succ]

/-- Specialization $[n]_{p, 1}! = [n]_p!$ to `QAnalogue.qFactorial`. -/
@[simp, grind =] lemma pqFactorial_one_right (p : R) (n : ℕ) :
    pqFactorial p (1 : R) n = QAnalogue.qFactorial p n := by
  rw [pqFactorial_comm, pqFactorial_one_left]

/-- Classical specialization $[n]_{1, 1}! = n!$. -/
@[grind =] lemma pqFactorial_one_one (n : ℕ) :
    pqFactorial (1 : R) 1 n = (n.factorial : R) := by
  rw [pqFactorial_one_left, QAnalogue.qFactorial_one_left]

/-- Ring homomorphisms preserve `pqFactorial`. -/
lemma map_pqFactorial (f : R →+* S) (p q : R) (n : ℕ) :
    f (pqFactorial p q n) = pqFactorial (f p) (f q) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pqFactorial_succ, ih, map_pqInt]

/-- Characteristic-free $(p, q)$-binomial coefficient $\binom{n}{k}_{p, q}$ defined recursively in
any commutative semiring `R`. -/
def pqBinom (p q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * pqBinom p q n (k + 1) + p ^ (n - k) * pqBinom p q n k

/-- Explicit structural unfolding of `pqBinom`. -/
lemma pqBinom_def (p q : R) (n k : ℕ) :
    pqBinom p q n k =
      match n, k with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, k + 1 => q ^ (k + 1) * pqBinom p q n (k + 1) + p ^ (n - k) * pqBinom p q n k := by
  cases n <;> cases k <;> rfl

/-- Boundary value $\binom{n}{0}_{p, q} = 1$. -/
@[simp, grind =] lemma pqBinom_zero_right (p q : R) (n : ℕ) : pqBinom p q n 0 = 1 := by
  cases n <;> rfl

/-- Boundary value $\binom{0}{k + 1}_{p, q} = 0$. -/
@[simp, grind =] lemma pqBinom_zero_left_succ (p q : R) (k : ℕ) :
    pqBinom p q 0 (k + 1) = 0 := rfl

/-- Primary $(p, q)$-Pascal recurrence for `pqBinom`. -/
@[grind =] lemma pqBinom_succ_succ (p q : R) (n k : ℕ) :
    pqBinom p q (n + 1) (k + 1) =
      q ^ (k + 1) * pqBinom p q n (k + 1) + p ^ (n - k) * pqBinom p q n k := rfl

/-- Vanishing $\binom{n}{k}_{p, q} = 0$ for $n < k$. -/
@[simp, grind =] lemma pqBinom_eq_zero_of_lt (p q : R) {n k : ℕ} (h : n < k) :
    pqBinom p q n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => exact pqBinom_zero_left_succ p q k
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [pqBinom_succ_succ, ih (Nat.lt_succ_of_lt hnk), ih hnk, mul_zero, mul_zero, add_zero]

/-- Diagonal evaluation $\binom{n}{n}_{p, q} = 1$. -/
@[simp, grind =] lemma pqBinom_self (p q : R) (n : ℕ) : pqBinom p q n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pqBinom_succ_succ, pqBinom_eq_zero_of_lt p q (Nat.lt_succ_self n), mul_zero, zero_add,
      Nat.sub_self, pow_zero, one_mul, ih]

/-- Evaluation $\binom{n}{1}_{p, q} = [n]_{p, q}$. -/
@[simp, grind =] lemma pqBinom_one_right (p q : R) (n : ℕ) :
    pqBinom p q n 1 = pqInt p q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pqBinom_succ_succ, ih, pqBinom_zero_right, pow_one, Nat.sub_zero, mul_one,
      add_comm, pqInt_succ']

/-- Specialization $\binom{n}{k}_{1, q} = \binom{n}{k}_q$ to `QAnalogue.qBinom`. -/
@[simp, grind =] lemma pqBinom_one_left (q : R) (n k : ℕ) :
    pqBinom (1 : R) q n k = QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pqBinom_succ_succ, ih (k + 1), ih k, one_pow, one_mul, QAnalogue.qBinom_succ_succ]

/-- Ring homomorphisms preserve `pqBinom`. -/
lemma map_pqBinom (f : R →+* S) (p q : R) (n k : ℕ) :
    f (pqBinom p q n k) = pqBinom (f p) (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [pqBinom_succ_succ, ih]

/-- Homogeneous scaling of $(p, q)$-binomial coefficients:
$\binom{n}{k}_{c p, c q} = c^{k (n - k)} \binom{n}{k}_{p, q}$. -/
lemma pqBinom_mul_scale (c p q : R) (n k : ℕ) :
    pqBinom (c * p) (c * q) n k = c ^ (k * (n - k)) * pqBinom p q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases le_or_gt (k + 1) (n + 1) with _ | hlt
      · rw [pqBinom_succ_succ, pqBinom_succ_succ, ih (k + 1), ih k, mul_add]
        congr 1
        · rcases le_or_gt (k + 1) n with _ | hkgt
          · have hexp1 : k + 1 + (k + 1) * (n - (k + 1)) = (k + 1) * (n + 1 - (k + 1)) := by
              have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
              rw [hsub, mul_add, mul_one, add_comm]
            rw [mul_pow, ← hexp1, pow_add]
            ring
          · rw [pqBinom_eq_zero_of_lt p q hkgt, mul_zero, mul_zero, mul_zero, mul_zero]
        · have hexp2 : n - k + k * (n - k) = (k + 1) * (n + 1 - (k + 1)) := by
            rw [Nat.add_sub_add_right, add_mul, one_mul, add_comm]
          rw [mul_pow, ← hexp2, pow_add]
          ring
      · rw [pqBinom_eq_zero_of_lt _ _ hlt, pqBinom_eq_zero_of_lt _ _ hlt, mul_zero]

/-- Relation to `QAnalogue.qBinom` when $p$ is a unit:
$\binom{n}{k}_{p, q} = p^{k (n - k)} \binom{n}{k}_{q p^{-1}}$. -/
lemma pqBinom_eq_unit_pow_mul_qBinom_left (p : Rˣ) (q : R) (n k : ℕ) :
    pqBinom (p : R) q n k =
      (p : R) ^ (k * (n - k)) * QAnalogue.qBinom (q * ((p⁻¹ : Rˣ) : R)) n k := by
  have hsc : pqBinom (p : R) q n k =
      pqBinom ((p : R) * 1) ((p : R) * (q * ((p⁻¹ : Rˣ) : R))) n k := by
    rw [mul_one, mul_left_comm, Units.mul_inv, mul_one]
  rw [hsc, pqBinom_mul_scale, pqBinom_one_left]

/-- Symmetrized Pascal recurrence for `pqBinom`. -/
theorem pqBinom_succ_succ' (p q : R) (n k : ℕ) :
    pqBinom p q (n + 1) (k + 1) =
      p ^ (k + 1) * pqBinom p q n (k + 1) + q ^ (n - k) * pqBinom p q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    rcases le_or_gt (n + 1) k with hge | hlt
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · simp
      · have hgt1 : n + 1 < k + 1 := by omega
        have hgt2 : n + 2 < k + 1 := by omega
        rw [pqBinom_eq_zero_of_lt p q hgt2, pqBinom_eq_zero_of_lt p q hgt1,
          pqBinom_eq_zero_of_lt p q hgt, mul_zero, mul_zero, add_zero]
    · cases k with
      | zero =>
        rw [pqBinom_one_right, pqBinom_one_right, pqBinom_zero_right, Nat.sub_zero, mul_one,
          pow_one, pqInt_succ]
        ring
      | succ r =>
        have hexp1 : (r + 2) + (n - (r + 1)) = n + 1 := by omega
        have hexp2 : (n - r) + (r + 1) = n + 1 := by omega
        have hsub : n + 1 - (r + 1) = n - r := by omega
        calc
          pqBinom p q (n + 2) (r + 2)
            = q ^ (r + 2) * pqBinom p q (n + 1) (r + 2) +
                p ^ (n + 1 - (r + 1)) * pqBinom p q (n + 1) (r + 1) :=
              pqBinom_succ_succ p q (n + 1) (r + 1)
          _ = q ^ (r + 2) *
                (p ^ (r + 2) * pqBinom p q n (r + 2) + q ^ (n - (r + 1)) * pqBinom p q n (r + 1)) +
                p ^ (n - r) *
                  (p ^ (r + 1) * pqBinom p q n (r + 1) + q ^ (n - r) * pqBinom p q n r) := by
              rw [ih (r + 1), ih r, hsub]
          _ = p ^ (r + 2) * (q ^ (r + 2) * pqBinom p q n (r + 2)) +
                q ^ (n + 1) * pqBinom p q n (r + 1) +
                p ^ (n + 1) * pqBinom p q n (r + 1) +
                q ^ (n - r) * (p ^ (n - r) * pqBinom p q n r) := by
              have hq1 : q ^ (r + 2) * (q ^ (n - (r + 1)) * pqBinom p q n (r + 1)) =
                  q ^ (n + 1) * pqBinom p q n (r + 1) := by
                rw [← mul_assoc, ← pow_add, hexp1]
              have hp1 : p ^ (n - r) * (p ^ (r + 1) * pqBinom p q n (r + 1)) =
                  p ^ (n + 1) * pqBinom p q n (r + 1) := by
                rw [← mul_assoc, ← pow_add, hexp2]
              rw [mul_add, mul_add, hq1, hp1]
              ring
          _ = p ^ (r + 2) *
                (q ^ (r + 2) * pqBinom p q n (r + 2) + p ^ (n - (r + 1)) * pqBinom p q n (r + 1)) +
                q ^ (n - r) *
                  (q ^ (r + 1) * pqBinom p q n (r + 1) + p ^ (n - r) * pqBinom p q n r) := by
              have hp2 : p ^ (r + 2) * (p ^ (n - (r + 1)) * pqBinom p q n (r + 1)) =
                  p ^ (n + 1) * pqBinom p q n (r + 1) := by
                rw [← mul_assoc, ← pow_add, hexp1]
              have hq2 : q ^ (n - r) * (q ^ (r + 1) * pqBinom p q n (r + 1)) =
                  q ^ (n + 1) * pqBinom p q n (r + 1) := by
                rw [← mul_assoc, ← pow_add, hexp2]
              rw [mul_add, mul_add, hp2, hq2]
              ring
          _ = p ^ (r + 2) * pqBinom p q (n + 1) (r + 2) +
                q ^ (n + 1 - (r + 1)) * pqBinom p q (n + 1) (r + 1) := by
              rw [← pqBinom_succ_succ p q n (r + 1), ← pqBinom_succ_succ p q n r, hsub]

/-- Symmetry of $(p, q)$-binomial coefficients in the parameters:
$\binom{n}{k}_{p, q} = \binom{n}{k}_{q, p}$. -/
lemma pqBinom_comm (p q : R) (n k : ℕ) : pqBinom p q n k = pqBinom q p n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => rw [pqBinom_succ_succ, ih (k + 1), ih k, ← pqBinom_succ_succ']

/-- Specialization $\binom{n}{k}_{p, 1} = \binom{n}{k}_p$ to `QAnalogue.qBinom`. -/
@[simp, grind =] lemma pqBinom_one_right_param (p : R) (n k : ℕ) :
    pqBinom p (1 : R) n k = QAnalogue.qBinom p n k := by
  rw [pqBinom_comm, pqBinom_one_left]

/-- Classical specialization $\binom{n}{k}_{1, 1} = \binom{n}{k}$. -/
@[grind =] lemma pqBinom_one_one (n k : ℕ) :
    pqBinom (1 : R) 1 n k = (Nat.choose n k : R) := by
  rw [pqBinom_one_left, QAnalogue.qBinom_one_left]

/-- Symmetry $\binom{n}{n - k}_{p, q} = \binom{n}{k}_{p, q}$ for $k \le n$. -/
theorem pqBinom_sub_self (p q : R) {n k : ℕ} (h : k ≤ n) :
    pqBinom p q n (n - k) = pqBinom p q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ r =>
      rcases eq_or_lt_of_le h with heq | hlt
      · obtain rfl : r = n := Nat.succ.inj heq
        simp
      · have hr1 : r + 1 ≤ n := by omega
        have hr0 : r ≤ n := Nat.le_of_succ_le hr1
        have hsub : n + 1 - (r + 1) = (n - (r + 1)) + 1 := by omega
        have hsub2 : n - (r + 1) + 1 = n - r := by omega
        have hsub3 : n - (n - (r + 1)) = r + 1 := by omega
        rw [hsub, pqBinom_succ_succ', hsub2, ih hr0, ih hr1, hsub3, add_comm, ← pqBinom_succ_succ]

/-- Relation to `QAnalogue.qBinom` when $q$ is a unit:
$\binom{n}{k}_{p, q} = q^{k (n - k)} \binom{n}{k}_{p q^{-1}}$. -/
lemma pqBinom_eq_unit_pow_mul_qBinom_right (p : R) (q : Rˣ) (n k : ℕ) :
    pqBinom p (q : R) n k =
      (q : R) ^ (k * (n - k)) * QAnalogue.qBinom (p * ((q⁻¹ : Rˣ) : R)) n k := by
  rw [pqBinom_comm, pqBinom_eq_unit_pow_mul_qBinom_left q p n k]

/-- Unit-inversion identity for `QAnalogue.qBinom`:
$\binom{m}{k}_{q^{-1}} = (q^{-1})^{k (m - k)} \binom{m}{k}_q$. -/
lemma qBinom_inv_eq_pow_mul_qBinom (q : Rˣ) (m k : ℕ) :
    QAnalogue.qBinom ((q⁻¹ : Rˣ) : R) m k =
      ((q⁻¹ : Rˣ) : R) ^ (k * (m - k)) * QAnalogue.qBinom (q : R) m k := by
  have h1 := pqBinom_eq_unit_pow_mul_qBinom_left q (1 : R) m k
  rw [pqBinom_one_right_param, one_mul] at h1
  have hmul := congrArg (((q⁻¹ : Rˣ) : R) ^ (k * (m - k)) * ·) h1
  rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul] at hmul
  exact hmul.symm

/-- Denominator-cleared $(p, q)$-factorial identity for `pqBinom`:
$\binom{n}{k}_{p, q} [k]_{p, q}! [n - k]_{p, q}! = [n]_{p, q}!$ for $k \le n$. -/
theorem pqBinom_mul_pqFactorial_mul_pqFactorial (p q : R) {n k : ℕ} (h : k ≤ n) :
    pqBinom p q n k * pqFactorial p q k * pqFactorial p q (n - k) = pqFactorial p q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le h with heq | hlt
      · obtain rfl : k = n := by omega
        simp
      · have hk1 : k + 1 ≤ n := by omega
        have hk0 : k ≤ n := Nat.le_of_succ_le hk1
        have hsub1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hsub2 : n - (k + 1) + 1 = n - k := by omega
        have hfk : pqFactorial p q (k + 1) = pqFactorial p q k * pqInt p q (k + 1) :=
          pqFactorial_succ p q k
        have hfnk : pqFactorial p q (n + 1 - (k + 1)) =
            pqFactorial p q (n - (k + 1)) * pqInt p q (n - k) := by
          rw [hsub1, pqFactorial_succ, hsub2]
        calc
          pqBinom p q (n + 1) (k + 1) * pqFactorial p q (k + 1) *
              pqFactorial p q (n + 1 - (k + 1))
            = q ^ (k + 1) *
                (pqBinom p q n (k + 1) * pqFactorial p q (k + 1) *
                  pqFactorial p q (n - (k + 1))) *
                pqInt p q (n - k) +
              p ^ (n - k) *
                (pqBinom p q n k * pqFactorial p q k * pqFactorial p q (n - k)) *
                pqInt p q (k + 1) := by
              rw [pqBinom_succ_succ, add_mul, add_mul]
              congr 1
              · rw [hfnk]
                ring
              · rw [show n + 1 - (k + 1) = n - k by omega, hfk]
                ring
          _ = pqFactorial p q n * (p ^ (n - k) * pqInt p q (k + 1) +
                q ^ (k + 1) * pqInt p q (n - k)) := by
              rw [ih hk1, ih hk0]
              ring
          _ = pqFactorial p q (n + 1) := by
              rw [← pqInt_add, show k + 1 + (n - k) = n + 1 by omega, pqFactorial_succ]

/-- Generalized $(p, q)$-factorial $[x \mid z]_{n \mid p, q} = \prod_{k = 0}^{n - 1}
[x - k z]_{p, q}$ for units $p, q \in A^\times$ in a commutative ring `A`. -/
def pqGenFactorial {A : Type*} [CommRing A] (p q : Aˣ) (x z : ℤ) (n : ℕ) : A :=
  ∏ k ∈ Finset.range n, pqIntZ p q (x - (k : ℤ) * z)

/-- Explicit finite-product unfolding of `pqGenFactorial`. -/
lemma pqGenFactorial_def {A : Type*} [CommRing A] (p q : Aˣ) (x z : ℤ) (n : ℕ) :
    pqGenFactorial p q x z n = ∏ k ∈ Finset.range n, pqIntZ p q (x - (k : ℤ) * z) := rfl

/-- Base case $[x \mid z]_{0 \mid p, q} = 1$. -/
@[simp, grind =] lemma pqGenFactorial_zero {A : Type*} [CommRing A] (p q : Aˣ) (x z : ℤ) :
    pqGenFactorial p q x z 0 = 1 := by simp [pqGenFactorial_def]

/-- Right-step recurrence for `pqGenFactorial`. -/
lemma pqGenFactorial_succ {A : Type*} [CommRing A] (p q : Aˣ) (x z : ℤ) (n : ℕ) :
    pqGenFactorial p q x z (n + 1) =
      pqGenFactorial p q x z n * pqIntZ p q (x - (n : ℤ) * z) :=
  Finset.prod_range_succ (fun k ↦ pqIntZ p q (x - (k : ℤ) * z)) n

/-- Characteristic-free rising/falling $(p, q)$-step product $a_{s; p, q}(n, k)$ over any
commutative semiring `R`. For $s \ge 1$ this is $\prod_{j = 0}^{k - 1} [n + (s - 1) j]_{p, q}$;
for $s = 0$ it is $\prod_{j = 0}^{k - 1} [n - j]_{p, q}$ when $k \le n$ and $0$ when $k > n$. -/
def pqStepProd (p q : R) (s n k : ℕ) : R :=
  if s = 0 then
    if k ≤ n then ∏ j ∈ Finset.range k, pqInt p q (n - j) else 0
  else
    ∏ j ∈ Finset.range k, pqInt p q (n + (s - 1) * j)

/-- Unfolding of `pqStepProd` for $s \ge 1$. -/
lemma pqStepProd_of_pos (p q : R) {s : ℕ} (hs : 0 < s) (n k : ℕ) :
    pqStepProd p q s n k = ∏ j ∈ Finset.range k, pqInt p q (n + (s - 1) * j) := by
  simp [pqStepProd, hs.ne']

/-- Unfolding of `pqStepProd` for $s = 0$. -/
lemma pqStepProd_zero (p q : R) (n k : ℕ) :
    pqStepProd p q 0 n k = if k ≤ n then ∏ j ∈ Finset.range k, pqInt p q (n - j) else 0 := by
  simp [pqStepProd]

/-- Base case $a_{s; p, q}(n, 0) = 1$. -/
@[simp, grind =] lemma pqStepProd_zero_right (p q : R) (s n : ℕ) : pqStepProd p q s n 0 = 1 := by
  by_cases hs : s = 0 <;> simp [pqStepProd, hs]

/-- Length-one evaluation $a_{s; p, q}(n, 1) = [n]_{p, q}$. -/
@[simp, grind =] lemma pqStepProd_one_right (p q : R) (s n : ℕ) :
    pqStepProd p q s n 1 = pqInt p q n := by
  by_cases hs : s = 0
  · subst hs
    rw [pqStepProd_zero]
    cases n with
    | zero => simp
    | succ n => simp
  · rw [pqStepProd_of_pos p q (Nat.pos_of_ne_zero hs)]
    simp

/-- Evaluation $a_{1; p, q}(n, k) = [n]_{p, q}^k$. -/
lemma pqStepProd_one_param (p q : R) (n k : ℕ) :
    pqStepProd p q 1 n k = pqInt p q n ^ k := by
  rw [pqStepProd_of_pos p q Nat.one_pos]
  simp

/-- Factorial identity $a_{0; p, q}(n, k) [n - k]_{p, q}! = [n]_{p, q}!$ for $k \le n$. -/
lemma pqStepProd_zero_mul_pqFactorial (p q : R) {n k : ℕ} (hk : k ≤ n) :
    pqStepProd p q 0 n k * pqFactorial p q (n - k) = pqFactorial p q n := by
  rw [pqStepProd_zero, ite_eq_left hk]
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [Finset.prod_range_succ]
    calc
      (∏ j ∈ Finset.range k, pqInt p q (n - j)) * pqInt p q (n - k) *
          pqFactorial p q (n - (k + 1))
        = (∏ j ∈ Finset.range k, pqInt p q (n - j)) *
            (pqFactorial p q (n - (k + 1)) * pqInt p q (n - k)) := by ring
      _ = (∏ j ∈ Finset.range k, pqInt p q (n - j)) * pqFactorial p q (n - k) := by
            conv_rhs => rw [hsub, pqFactorial_succ, ← hsub]
      _ = pqFactorial p q n := ih hkn

private lemma pqStepProd_zero_eq_pqBinom_mul_pqFactorial_poly (n k : ℕ) :
    pqStepProd (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) (MvPolynomial.X 1) 0 n k =
      pqBinom (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) (MvPolynomial.X 1) n k *
        pqFactorial (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) (MvPolynomial.X 1) k := by
  rcases le_or_gt k n with hkn | hlt
  · have hnz : pqFactorial (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ)
        (MvPolynomial.X 1) (n - k) ≠ 0 := by
      let ev : MvPolynomial (Fin 2) ℕ →+* ℕ :=
        MvPolynomial.eval₂Hom (RingHom.id ℕ) (fun _ ↦ (1 : ℕ))
      intro h0
      have h1 : ev (pqFactorial (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ)
          (MvPolynomial.X 1) (n - k)) = 0 := by rw [h0, map_zero]
      rw [map_pqFactorial] at h1
      simp only [ev, MvPolynomial.eval₂Hom_X', pqFactorial_one_one] at h1
      exact Nat.factorial_ne_zero _ h1
    apply mul_right_cancel₀ hnz
    rw [pqStepProd_zero_mul_pqFactorial _ _ hkn, pqBinom_mul_pqFactorial_mul_pqFactorial _ _ hkn]
  · rw [pqStepProd_zero, ite_eq_right (not_le.mpr hlt), pqBinom_eq_zero_of_lt _ _ hlt,
      zero_mul]

/-- Ring homomorphisms preserve `pqStepProd`. -/
lemma map_pqStepProd (f : R →+* S) (p q : R) (s n k : ℕ) :
    f (pqStepProd p q s n k) = pqStepProd (f p) (f q) s n k := by
  by_cases hs : s = 0
  · subst hs
    rw [pqStepProd_zero, pqStepProd_zero]
    split_ifs
    · simp [map_pqInt]
    · simp
  · rw [pqStepProd_of_pos p q (Nat.pos_of_ne_zero hs),
      pqStepProd_of_pos (f p) (f q) (Nat.pos_of_ne_zero hs)]
    simp [map_pqInt]

/-- Binomial-factorial formula $a_{0; p, q}(n, k) = \binom{n}{k}_{p, q} [k]_{p, q}!$ for all
$n, k \in \mathbb{N}$ (when $k > n$, both sides are $0$). -/
lemma pqStepProd_zero_eq_pqBinom_mul_pqFactorial (p q : R) (n k : ℕ) :
    pqStepProd p q 0 n k = pqBinom p q n k * pqFactorial p q k := by
  let φ : MvPolynomial (Fin 2) ℕ →+* R :=
    MvPolynomial.eval₂Hom (Nat.castRingHom R) (fun i : Fin 2 ↦ if i = 0 then p else q)
  have h0 : φ (MvPolynomial.X 0) = p := by
    simp [φ, MvPolynomial.eval₂Hom_X']
  have h1 : φ (MvPolynomial.X 1) = q := by
    simp [φ, MvPolynomial.eval₂Hom_X']
  have h := congrArg φ (pqStepProd_zero_eq_pqBinom_mul_pqFactorial_poly n k)
  simpa only [φ, map_mul, map_pqStepProd, map_pqBinom, map_pqFactorial, h0, h1] using h

/-- Equivalence between the integer-indexed generalized factorial `[n | 1 - s]_{k | p, q}` and
the characteristic-free step product `pqStepProd p q s n k` over units $p, q \in A^\times$. -/
lemma pqGenFactorial_eq_pqStepProd {A : Type*} [CommRing A] (p q : Aˣ) (s n k : ℕ) :
    pqGenFactorial p q (n : ℤ) (1 - (s : ℤ)) k = pqStepProd (p : A) (q : A) s n k := by
  by_cases hs : s = 0
  · subst hs
    rw [pqGenFactorial_def, pqStepProd_zero]
    rcases le_or_gt k n with hkn | hlt
    · rw [ite_eq_left hkn]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.le_trans (Nat.lt_succ_iff.mp
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) hkn
      have hz : (n : ℤ) - (j : ℤ) * (1 - ((0 : ℕ) : ℤ)) = ((n - j : ℕ) : ℤ) := by omega
      rw [hz, pqIntZ_natCast]
    · rw [ite_eq_right (not_le.mpr hlt)]
      have hmem : n ∈ Finset.range k := Finset.mem_range.mpr hlt
      refine Finset.prod_eq_zero hmem ?_
      have hz : (n : ℤ) - (n : ℤ) * (1 - ((0 : ℕ) : ℤ)) = 0 := by omega
      rw [hz, pqIntZ_zero]
  · rw [pqGenFactorial_def, pqStepProd_of_pos (p : A) (q : A) (Nat.pos_of_ne_zero hs)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hz : (n : ℤ) - (j : ℤ) * (1 - (s : ℤ)) = ((n + (s - 1) * j : ℕ) : ℤ) := by
      have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs
      zify [hs1]
      ring
    rw [hz, pqIntZ_natCast]

/-- Generalized factorial expression for `s = 3` at `z = -2`:
`pqGenFactorial p q (n : ℤ) (-2) k = pqStepProd (p : A) (q : A) 3 n k`. -/
lemma pqGenFactorial_neg_two_eq_pqStepProd_three {A : Type*} [CommRing A] (p q : Aˣ) (n k : ℕ) :
    pqGenFactorial p q (n : ℤ) (-2) k = pqStepProd (p : A) (q : A) 3 n k := by
  simpa using pqGenFactorial_eq_pqStepProd p q 3 n k

end Semiring

section Field

variable {K : Type*} [Field K]

/-- Quotient formula $\binom{n}{k}_{p, q} = \frac{[n]_{p, q}!}{[n - k]_{p, q}! [k]_{p, q}!}$ over
a field `K` when the denominator factorials are nonzero. -/
lemma pqBinom_eq_div {p q : K} {n k : ℕ} (hk : k ≤ n)
    (h1 : pqFactorial p q (n - k) ≠ 0) (h2 : pqFactorial p q k ≠ 0) :
    pqBinom p q n k = pqFactorial p q n / (pqFactorial p q (n - k) * pqFactorial p q k) := by
  refine eq_div_of_mul_eq (mul_ne_zero h1 h2) ?_
  calc
    pqBinom p q n k * (pqFactorial p q (n - k) * pqFactorial p q k)
      = pqBinom p q n k * pqFactorial p q k * pqFactorial p q (n - k) := by ring
    _ = pqFactorial p q n := pqBinom_mul_pqFactorial_mul_pqFactorial p q hk

/-- Quotient formula $a_{0; p, q}(n, k) = \frac{[n]_{p, q}!}{[n - k]_{p, q}!}$ for $k \le n$
when $[n - k]_{p, q}! \neq 0$ over a field `K`. -/
lemma pqStepProd_zero_eq_div {p q : K} {n k : ℕ} (hk : k ≤ n) (h : pqFactorial p q (n - k) ≠ 0) :
    pqStepProd p q 0 n k = pqFactorial p q n / pqFactorial p q (n - k) :=
  eq_div_of_mul_eq h (pqStepProd_zero_mul_pqFactorial p q hk)

end Field

end FactorialsBinomialsAndSteps

section PotterSchutzenberger

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Skew-commutation step lemma: if $u v = p \cdot v u$, then $u^k v = p^k \cdot v u^k$. -/
lemma pow_mul_of_skewCommute {p : R} {u v : A} (h : u * v = p • (v * u)) (k : ℕ) :
    u ^ k * v = p ^ k • (v * u ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      u ^ (k + 1) * v = u * (u ^ k * v) := by rw [pow_succ', mul_assoc]
      _ = u * (p ^ k • (v * u ^ k)) := by rw [ih]
      _ = p ^ k • ((u * v) * u ^ k) := by rw [mul_smul_comm, mul_assoc]
      _ = p ^ k • ((p • (v * u)) * u ^ k) := by rw [h]
      _ = (p ^ k * p) • (v * (u * u ^ k)) := by rw [smul_mul_assoc, smul_smul, mul_assoc]
      _ = p ^ (k + 1) • (v * u ^ (k + 1)) := by rw [← pow_succ, ← pow_succ']

/-- Skew-commutation of powers: if $u v = p \cdot v u$, then $u^a v^b = p^{a b} \cdot v^b u^a$. -/
lemma pow_mul_pow_of_skewCommute {p : R} {u v : A} (h : u * v = p • (v * u)) (a b : ℕ) :
    u ^ a * v ^ b = p ^ (a * b) • (v ^ b * u ^ a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    calc
      u ^ a * v ^ (b + 1) = (u ^ a * v ^ b) * v := by rw [pow_succ, mul_assoc]
      _ = (p ^ (a * b) • (v ^ b * u ^ a)) * v := by rw [ih]
      _ = p ^ (a * b) • (v ^ b * (u ^ a * v)) := by rw [smul_mul_assoc, mul_assoc]
      _ = p ^ (a * b) • (v ^ b * (p ^ a • (v * u ^ a))) := by
            rw [pow_mul_of_skewCommute h]
      _ = (p ^ (a * b) * p ^ a) • ((v ^ b * v) * u ^ a) := by
            rw [mul_smul_comm, smul_smul, mul_assoc]
      _ = p ^ (a * (b + 1)) • (v ^ (b + 1) * u ^ a) := by
            rw [← pow_add, ← pow_succ, mul_add, mul_one]

/-- Potter--Sch\"utzenberger skew-commutative binomial theorem: if $u v = p \cdot v u$, then
$(u + v)^m = \sum_{k = 0}^m \binom{m}{k}_p \cdot v^k u^{m - k}$. -/
theorem add_pow_of_skewCommute {p : R} {u v : A} (h : u * v = p • (v * u)) (m : ℕ) :
    (u + v) ^ m =
      ∑ k ∈ Finset.range (m + 1), QAnalogue.qBinom p m k • (v ^ k * u ^ (m - k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (u + v) ^ (m + 1) = (u + v) * (u + v) ^ m := pow_succ' (u + v) m
    rw [hsplit, ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 :
        ∑ k ∈ Finset.range (m + 1), u * (QAnalogue.qBinom p m k • (v ^ k * u ^ (m - k))) =
          ∑ k ∈ Finset.range (m + 1),
            (p ^ k * QAnalogue.qBinom p m k) • (v ^ k * u ^ (m + 1 - k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      have hsk : u * v ^ k = p ^ k • (v ^ k * u) := by
        simpa [pow_one] using pow_mul_pow_of_skewCommute h 1 k
      rw [mul_smul_comm, ← mul_assoc, hsk, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ',
        ← hsub, mul_comm (p ^ k)]
    have h2 :
        ∑ k ∈ Finset.range (m + 1), v * (QAnalogue.qBinom p m k • (v ^ k * u ^ (m - k))) =
          ∑ k ∈ Finset.range (m + 1),
            QAnalogue.qBinom p m k • (v ^ (k + 1) * u ^ (m - k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul_comm, ← mul_assoc, ← pow_succ']
    rw [h1, h2]
    rw [Finset.sum_range_succ' (fun k ↦
      (p ^ k * QAnalogue.qBinom p m k) • (v ^ k * u ^ (m + 1 - k))) m]
    rw [Finset.sum_range_succ (fun k ↦
      QAnalogue.qBinom p m k • (v ^ (k + 1) * u ^ (m - k))) m]
    rw [Finset.sum_range_succ' (fun k ↦
      QAnalogue.qBinom p (m + 1) k • (v ^ k * u ^ (m + 1 - k))) (m + 1)]
    rw [Finset.sum_range_succ (fun k ↦
      QAnalogue.qBinom p (m + 1) (k + 1) • (v ^ (k + 1) * u ^ (m + 1 - (k + 1)))) m]
    simp only [pow_zero, one_mul, QAnalogue.qBinom_zero_right, Nat.sub_zero, one_smul,
      Nat.sub_self, QAnalogue.qBinom_self, Nat.add_sub_add_right, mul_one]
    have hmid :
        ∑ k ∈ Finset.range m,
          (p ^ (k + 1) * QAnalogue.qBinom p m (k + 1)) • (v ^ (k + 1) * u ^ (m - k)) +
        ∑ k ∈ Finset.range m,
          QAnalogue.qBinom p m k • (v ^ (k + 1) * u ^ (m - k)) =
        ∑ k ∈ Finset.range m,
          QAnalogue.qBinom p (m + 1) (k + 1) • (v ^ (k + 1) * u ^ (m - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, QAnalogue.qBinom_succ_succ]
    calc
      (∑ k ∈ Finset.range m,
          (p ^ (k + 1) * QAnalogue.qBinom p m (k + 1)) • (v ^ (k + 1) * u ^ (m - k)) +
          u ^ (m + 1)) +
        (∑ k ∈ Finset.range m,
          QAnalogue.qBinom p m k • (v ^ (k + 1) * u ^ (m - k)) + v ^ (m + 1))
        = (∑ k ∈ Finset.range m,
            (p ^ (k + 1) * QAnalogue.qBinom p m (k + 1)) • (v ^ (k + 1) * u ^ (m - k)) +
          ∑ k ∈ Finset.range m,
            QAnalogue.qBinom p m k • (v ^ (k + 1) * u ^ (m - k))) +
          v ^ (m + 1) + u ^ (m + 1) := by abel
      _ = ∑ k ∈ Finset.range m,
            QAnalogue.qBinom p (m + 1) (k + 1) • (v ^ (k + 1) * u ^ (m - k)) +
          v ^ (m + 1) + u ^ (m + 1) := by rw [hmid]

/-- Scaled Potter--Sch\"utzenberger binomial expansion: if $u v = p \cdot v u$, then for all
$\alpha, \beta \in R$,
$(\alpha \cdot u + \beta \cdot v)^m =
\sum_{k = 0}^m (\alpha^{m - k} \beta^k \binom{m}{k}_p) \cdot v^k u^{m - k}$. -/
theorem smul_add_smul_pow_of_skewCommute {p : R} {u v : A} (h : u * v = p • (v * u))
    (α β : R) (m : ℕ) :
    (α • u + β • v) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        (α ^ (m - k) * β ^ k * QAnalogue.qBinom p m k) • (v ^ k * u ^ (m - k)) := by
  have hscaled : (α • u) * (β • v) = p • ((β • v) * (α • u)) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h, smul_comm, mul_comm α β]
  rw [add_pow_of_skewCommute hscaled m]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, smul_pow, smul_mul_smul_comm, smul_smul]
  congr 1
  ring

end PotterSchutzenberger

section PQDerivative

section Semiring

variable {R : Type*} [CommSemiring R]

/-- The algebraic $q$-scaling endomorphism $\sigma_q(f)(X) = f(q X)$ on `R[X]`. -/
noncomputable def pqScale (q : R) : R[X] →ₐ[R] R[X] :=
  Polynomial.aeval (Polynomial.C q * Polynomial.X)

/-- Explicit `Polynomial.aeval` unfolding of `pqScale`. -/
lemma pqScale_def (q : R) (f : R[X]) :
    pqScale q f = Polynomial.aeval (Polynomial.C q * Polynomial.X) f := rfl

/-- Action of `pqScale` on `Polynomial.X`. -/
@[simp, grind =] lemma pqScale_X (q : R) :
    pqScale q (Polynomial.X : R[X]) = Polynomial.C q * Polynomial.X := by
  simp [pqScale_def]

/-- Action of `pqScale` on constants `Polynomial.C a`. -/
@[simp, grind =] lemma pqScale_C (q a : R) : pqScale q (Polynomial.C a) = Polynomial.C a := by
  simp [pqScale_def]

/-- Action of `pqScale` on monomials `Polynomial.monomial n a`. -/
@[simp, grind =] lemma pqScale_monomial (q : R) (n : ℕ) (a : R) :
    pqScale q (Polynomial.monomial n a) = Polynomial.monomial n (a * q ^ n) := by
  rw [pqScale_def, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
    map_pow, Polynomial.aeval_X, Polynomial.algebraMap_eq, mul_pow, ← Polynomial.C_pow,
    ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]

/-- Pointwise evaluation `(pqScale q f).eval x = f.eval (q * x)`. -/
@[simp, grind =] lemma eval_pqScale (q x : R) (f : R[X]) :
    (pqScale q f).eval x = f.eval (q * x) := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh => simp [map_add, ihg, ihh]
  | monomial n a =>
    simp [pqScale_monomial, Polynomial.eval_monomial, mul_pow, mul_assoc]

/-- Identity specialization $\sigma_1(f) = f$. -/
@[simp, grind =] lemma pqScale_one (f : R[X]) : pqScale (1 : R) f = f := by
  simp [pqScale_def]

/-- The algebraic $(p, q)$-derivative $D_{p, q} : R[X] \to_R R[X]$ sending $a X^n$ to
$a [n]_{p, q} X^{n - 1}$. -/
noncomputable def pqDeriv (p q : R) : R[X] →ₗ[R] R[X] where
  toFun f := f.sum fun n a ↦ Polynomial.monomial (n - 1) (a * pqInt p q n)
  map_add' f g := by
    rw [Polynomial.sum_add_index] <;>
      simp only [add_mul, forall_const, map_add, zero_mul, map_zero]
  map_smul' r f := by
    dsimp
    rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Polynomial.smul_monomial, smul_eq_mul, mul_assoc]
    · intro n
      simp

/-- Explicit `Polynomial.sum` unfolding of `pqDeriv`. -/
lemma pqDeriv_def (p q : R) (f : R[X]) :
    pqDeriv p q f = f.sum (fun n a ↦ Polynomial.monomial (n - 1) (a * pqInt p q n)) := rfl

/-- Action of `pqDeriv` on monomials `Polynomial.monomial n a`. -/
@[simp, grind =] lemma pqDeriv_monomial (p q : R) (n : ℕ) (a : R) :
    pqDeriv p q (Polynomial.monomial n a) = Polynomial.monomial (n - 1) (a * pqInt p q n) := by
  rw [pqDeriv_def, Polynomial.sum_monomial_index]
  simp

/-- Constant polynomials have zero $(p, q)$-derivative. -/
@[simp, grind =] lemma pqDeriv_C (p q a : R) : pqDeriv p q (Polynomial.C a) = 0 := by
  rw [← Polynomial.monomial_zero_left, pqDeriv_monomial, pqInt_zero, mul_zero,
    Polynomial.monomial_zero_right]

/-- The $(p, q)$-derivative of `1` vanishes. -/
@[simp, grind =] lemma pqDeriv_one (p q : R) : pqDeriv p q (1 : R[X]) = 0 := by
  simpa using pqDeriv_C p q (1 : R)

/-- The $(p, q)$-derivative of `Polynomial.X` is `1`. -/
@[simp, grind =] lemma pqDeriv_X (p q : R) : pqDeriv p q (Polynomial.X : R[X]) = 1 := by
  rw [← Polynomial.monomial_one_one_eq_X, pqDeriv_monomial, pqInt_one, mul_one,
    Nat.sub_self, Polynomial.monomial_zero_left, map_one]

/-- The $(p, q)$-derivative of $X^n$ is $[n]_{p, q} X^{n - 1}$. -/
@[simp, grind =] lemma pqDeriv_X_pow (p q : R) (n : ℕ) :
    pqDeriv p q ((Polynomial.X : R[X]) ^ n) =
      Polynomial.C (pqInt p q n) * Polynomial.X ^ (n - 1) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, pqDeriv_monomial, one_mul,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- Coefficient formula `(pqDeriv p q f).coeff n = f.coeff (n + 1) * [n + 1]_{p, q}`. -/
@[simp, grind =] lemma coeff_pqDeriv (p q : R) (f : R[X]) (n : ℕ) :
    (pqDeriv p q f).coeff n = f.coeff (n + 1) * pqInt p q (n + 1) := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihg, ihh, add_mul]
  | monomial m a =>
    rw [pqDeriv_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      by_cases h : m = n
      · subst h
        simp
      · simp [h]

/-- Symmetry $D_{p, q} = D_{q, p}$. -/
lemma pqDeriv_comm (p q : R) (f : R[X]) : pqDeriv p q f = pqDeriv q p f := by
  ext n
  rw [coeff_pqDeriv, coeff_pqDeriv, pqInt_comm]

/-- Symmetry of the $p = 1$ and $q = 1$ Jackson derivatives: $D_{p, 1} = D_{1, p}$. -/
lemma pqDeriv_one_right_eq_one_left (p : R) (f : R[X]) :
    pqDeriv p (1 : R) f = pqDeriv (1 : R) p f :=
  pqDeriv_comm p (1 : R) f

/-- Classical specialization $D_{1, 1} = \frac{d}{dX}$. -/
@[grind =] lemma pqDeriv_one_one (f : R[X]) :
    pqDeriv (1 : R) 1 f = Polynomial.derivative f := by
  ext n
  rw [coeff_pqDeriv, Polynomial.coeff_derivative, pqInt_one_one, Nat.cast_add, Nat.cast_one]

/-- Coefficient formula for the Jackson derivative $D_{1, q} = D_q$:
`(pqDeriv (1 : R) q f).coeff n = f.coeff (n + 1) * [n + 1]_q`. -/
lemma coeff_pqDeriv_one_left (q : R) (f : R[X]) (n : ℕ) :
    (pqDeriv (1 : R) q f).coeff n = f.coeff (n + 1) * QAnalogue.qInt q (n + 1) := by
  rw [coeff_pqDeriv, pqInt_one_left]

/-- Action of the Jackson derivative $D_{1, q} = D_q$ on $X^n$:
$D_{1, q}(X^n) = [n]_q X^{n - 1}$. -/
lemma pqDeriv_one_left_X_pow (q : R) (n : ℕ) :
    pqDeriv (1 : R) q ((Polynomial.X : R[X]) ^ n) =
      Polynomial.C (QAnalogue.qInt q n) * Polynomial.X ^ (n - 1) := by
  rw [pqDeriv_X_pow, pqInt_one_left]

/-- Twisted $(p, q)$-Leibniz rule:
$D_{p, q}(f g) = D_{p, q}(f) \sigma_q(g) + \sigma_p(f) D_{p, q}(g)$. -/
theorem pqDeriv_mul (p q : R) (f g : R[X]) :
    pqDeriv p q (f * g) =
      pqDeriv p q f * pqScale q g + pqScale p f * pqDeriv p q g := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, map_add, ih₁, ih₂]
    ring
  | monomial m a =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ jh₁ jh₂ =>
      rw [mul_add, map_add, map_add, map_add, jh₁, jh₂]
      ring
    | monomial n b =>
      rw [Polynomial.monomial_mul_monomial, pqDeriv_monomial, pqDeriv_monomial,
        pqScale_monomial, pqScale_monomial, pqDeriv_monomial,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]
      cases m with
      | zero => simp [mul_assoc]
      | succ m =>
        cases n with
        | zero => simp [mul_right_comm]
        | succ n =>
          have hsub1 : m + 1 + (n + 1) - 1 = m + (n + 1) := by omega
          have hsub2 : m + 1 + n = m + (n + 1) := by omega
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hsub1, hsub2,
            ← map_add (Polynomial.monomial (m + (n + 1))), pqInt_comm p q (m + 1 + (n + 1)),
            pqInt_add q p (m + 1) (n + 1), pqInt_comm q p (m + 1), pqInt_comm q p (n + 1)]
          congr 1
          ring

/-- Symmetric twisted $(p, q)$-Leibniz rule:
$D_{p, q}(f g) = D_{p, q}(f) \sigma_p(g) + \sigma_q(f) D_{p, q}(g)$. -/
theorem pqDeriv_mul' (p q : R) (f g : R[X]) :
    pqDeriv p q (f * g) =
      pqDeriv p q f * pqScale p g + pqScale q f * pqDeriv p q g := by
  rw [pqDeriv_comm p q (f * g), pqDeriv_mul, pqDeriv_comm, pqDeriv_comm q p g]

end Semiring

section Ring

variable {R : Type*} [CommRing R]

/-- Fundamental $(p, q)$-difference relation:
$(p - q) X D_{p, q}(f) = \sigma_p(f) - \sigma_q(f)$. -/
theorem sub_mul_X_mul_pqDeriv (p q : R) (f : R[X]) :
    Polynomial.C (p - q) * Polynomial.X * pqDeriv p q f =
      pqScale p f - pqScale q f := by
  induction f using Polynomial.induction_on' with
  | add g h ihg ihh =>
    rw [map_add, map_add, map_add, mul_add, ihg, ihh]
    ring
  | monomial n a =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pqDeriv_monomial, pqScale_monomial, pqScale_monomial,
        Nat.add_sub_cancel, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      calc
        Polynomial.C (p - q) * Polynomial.X *
            (Polynomial.C (a * pqInt p q (n + 1)) * Polynomial.X ^ n)
          = (Polynomial.C (p - q) * Polynomial.C (a * pqInt p q (n + 1))) *
              (Polynomial.X ^ n * Polynomial.X) := by ring
        _ = Polynomial.C (a * ((p - q) * pqInt p q (n + 1))) * Polynomial.X ^ (n + 1) := by
              rw [← Polynomial.C_mul, ← pow_succ]
              congr 2
              ring
        _ = Polynomial.C (a * (p ^ (n + 1) - q ^ (n + 1))) * Polynomial.X ^ (n + 1) := by
              rw [sub_mul_pqInt]
        _ = Polynomial.C (a * p ^ (n + 1)) * Polynomial.X ^ (n + 1) -
              Polynomial.C (a * q ^ (n + 1)) * Polynomial.X ^ (n + 1) := by
              rw [mul_sub, map_sub, sub_mul]

/-- Jackson $q$-difference identity $(1 - q) X D_{1, q}(f) = f - \sigma_q(f)$. -/
theorem one_sub_mul_X_mul_pqDeriv_one_left (q : R) (f : R[X]) :
    Polynomial.C (1 - q) * Polynomial.X * pqDeriv (1 : R) q f = f - pqScale q f := by
  rw [sub_mul_X_mul_pqDeriv, pqScale_one]

end Ring

section Field

variable {K : Type*} [Field K]

/-- Evaluation identity $(D_{p, q} f)(x) = \frac{f(p x) - f(q x)}{(p - q) x}$ over a field `K`
for $p \neq q$ and $x \neq 0$. -/
theorem eval_pqDeriv_eq_div {p q x : K} (hpq : p ≠ q) (hx : x ≠ 0) (f : K[X]) :
    (pqDeriv p q f).eval x = (f.eval (p * x) - f.eval (q * x)) / ((p - q) * x) := by
  have hden : (p - q) * x ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hpq) hx
  refine eq_div_of_mul_eq hden ?_
  have hev := congrArg (Polynomial.eval x) (sub_mul_X_mul_pqDeriv p q f)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
    eval_pqScale] at hev
  rw [mul_comm, hev]

/-- Evaluation identity for the Jackson derivative $D_{1, q} = D_q$:
$(D_{1, q} f)(x) = \frac{f(x) - f(q x)}{(1 - q) x}$ over a field `K` for $q \neq 1$ and
$x \neq 0$. -/
theorem eval_pqDeriv_one_left_eq_div {q x : K} (hq : q ≠ 1) (hx : x ≠ 0) (f : K[X]) :
    (pqDeriv (1 : K) q f).eval x = (f.eval x - f.eval (q * x)) / ((1 - q) * x) := by
  rw [eval_pqDeriv_eq_div hq.symm hx f, one_mul]

end Field

end PQDerivative

end Papers.arxiv_2606_22585
