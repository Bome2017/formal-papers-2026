module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Area, "Bernstein-type bases on
   $q$-quadratic lattices and Askey--Wilson\slash $q$-Racah connection coefficients",
   arXiv:2608.04802, https://arxiv.org/abs/2608.04802. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import PaperLib.Analysis.Complex.QuadraticRecurrence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Joukowsky Lattice Map, Nonuniform Lattices, and Polynomial $q$-Quadratic Operators

This module formalizes Section 2.2 of `arXiv:2608.04802v2`, providing the Joukowsky map,
pointwise lattice
divided-difference and averaging operators, the quadratic and $q$-quadratic nonuniform lattice step
identities, and the polynomial-level $q$-quadratic operators `qQuadAvg` and `qQuadDivDiff` under
standard Lean axioms.

## Main declarations

* `joukowsky`: the Joukowsky lattice map $x_0(z) = \frac{1}{2}(z + z^{-1})$ over a field $K$.
* `latticeDivDiff`, `latticeAvg`, `latticeStepSq`: pointwise central divided-difference,
  averaging, and squared lattice-step operators.
* `quadraticLattice`, `qQuadraticLattice`, `latticeStepSq_quadraticLattice`,
  `qQuadraticLattice_step_sq`: quadratic and $q$-quadratic nonuniform lattices and their
  degree-$\le 2$ polynomial step-square identities.
* `qQuadMonoAvg`, `qQuadMonoDivDiff`, `qQuadAvg`, `qQuadDivDiff`: the polynomial-level
  $q$-quadratic averaging and divided-difference linear operators on $K[X]$, together with their
  Joukowsky intertwining and uniqueness theorems.

## Source correspondence

`Bernstein_qquadratic_v2.tex`:
* Section 2.2

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04802

open Polynomial

section LatticeOperators

/-- The Joukowsky lattice map $x_0(z) = \frac{1}{2}(z + z^{-1})$ over a field $K$. -/
noncomputable def joukowsky {K : Type*} [Field K] (z : K) : K := (z + z⁻¹) / 2

theorem joukowsky_def {K : Type*} [Field K] (z : K) :
    joukowsky z = (z + z⁻¹) / 2 := by rw [joukowsky]

@[simp]
theorem joukowsky_zero {K : Type*} [Field K] : joukowsky (0 : K) = 0 := by
  simp [joukowsky_def]

@[simp]
theorem joukowsky_inv {K : Type*} [Field K] (z : K) : joukowsky z⁻¹ = joukowsky z := by
  simp [joukowsky_def, add_comm]

@[simp]
theorem joukowsky_neg {K : Type*} [Field K] (z : K) : joukowsky (-z) = -joukowsky z := by
  rw [joukowsky_def, joukowsky_def, inv_neg]
  ring

@[simp]
theorem joukowsky_one {K : Type*} [Field K] [NeZero (2 : K)] : joukowsky (1 : K) = 1 := by
  rw [joukowsky_def, inv_one, ← two_mul, mul_div_cancel_left₀ _ (NeZero.ne (2 : K))]

theorem joukowsky_neg_one {K : Type*} [Field K] [NeZero (2 : K)] : joukowsky (-1 : K) = -1 := by
  rw [joukowsky_neg, joukowsky_one]

theorem joukowsky_sub_one {K : Type*} [Field K] [NeZero (2 : K)] {z : K} (hz : z ≠ 0) :
    joukowsky z - 1 = (z - 1) ^ 2 / (2 * z) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [joukowsky_def]
  field_simp [hz, h2]
  ring

theorem joukowsky_add_one {K : Type*} [Field K] [NeZero (2 : K)] {z : K} (hz : z ≠ 0) :
    joukowsky z + 1 = (z + 1) ^ 2 / (2 * z) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [joukowsky_def]
  field_simp [hz, h2]
  ring

@[simp]
theorem joukowsky_eq_one_iff {K : Type*} [Field K] [NeZero (2 : K)] {z : K} (hz : z ≠ 0) :
    joukowsky z = 1 ↔ z = 1 := by
  have h2z : 2 * z ≠ 0 := mul_ne_zero (NeZero.ne (2 : K)) hz
  rw [← sub_eq_zero, joukowsky_sub_one hz, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]
  exact or_iff_left h2z

@[simp]
theorem joukowsky_eq_neg_one_iff {K : Type*} [Field K] [NeZero (2 : K)] {z : K} (hz : z ≠ 0) :
    joukowsky z = -1 ↔ z = -1 := by
  have h2z : 2 * z ≠ 0 := mul_ne_zero (NeZero.ne (2 : K)) hz
  rw [← sub_eq_zero, sub_neg_eq_add, joukowsky_add_one hz, div_eq_zero_iff, sq_eq_zero_iff,
    add_eq_zero_iff_eq_neg]
  exact or_iff_left h2z

theorem joukowsky_eq_joukowsky_iff {K : Type*} [Field K] [NeZero (2 : K)] {z w : K}
    (hz : z ≠ 0) (hw : w ≠ 0) :
    joukowsky z = joukowsky w ↔ z = w ∨ z * w = 1 := by
  have h2zw : 2 * z * w ≠ 0 := mul_ne_zero (mul_ne_zero (NeZero.ne (2 : K)) hz) hw
  have hdiff : joukowsky z - joukowsky w = (z - w) * (z * w - 1) / (2 * z * w) := by
    rw [joukowsky_def, joukowsky_def]
    field_simp [hz, hw, NeZero.ne (2 : K)]
    ring
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_iff_left h2zw

/-- Every complex number lies in the image of `ℂ \ {0}` under `joukowsky`. -/
theorem exists_joukowsky_eq (x : ℂ) : ∃ z : ℂ, z ≠ 0 ∧ joukowsky z = x := by
  obtain ⟨r₁, r₂, hfac, _, hprod⟩ := Complex.exists_quadratic_roots one_ne_zero (-2 * x) 1
  have hr₁ : r₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hprod
    exact one_ne_zero hprod
  have hq : r₁ ^ 2 - 2 * x * r₁ + 1 = 0 := by
    have h1 := hfac r₁
    simp only [sub_self, mul_zero, zero_mul, one_mul] at h1
    linear_combination h1
  refine ⟨r₁, hr₁, ?_⟩
  rw [joukowsky_def]
  have hx : 2 * x * r₁ = r₁ ^ 2 + 1 := by linear_combination -hq
  field_simp [hr₁]
  linear_combination -hx

theorem joukowsky_mul_sub_joukowsky_div {K : Type*} [Field K] {r z : K}
    (hr : r ≠ 0) (hz : z ≠ 0) :
    joukowsky (r * z) - joukowsky (z / r) = (r - r⁻¹) * (z - z⁻¹) / 2 := by
  rw [joukowsky_def, joukowsky_def]
  field_simp [hr, hz]
  ring

theorem joukowsky_mul_add_joukowsky_div {K : Type*} [Field K] {r z : K}
    (hr : r ≠ 0) (hz : z ≠ 0) :
    joukowsky (r * z) + joukowsky (z / r) = (r + r⁻¹) * joukowsky z := by
  rw [joukowsky_def, joukowsky_def, joukowsky_def]
  field_simp [hr, hz]
  ring

theorem joukowsky_mul_mul_joukowsky_div {K : Type*} [Field K] [NeZero (2 : K)] {r z : K}
    (hr : r ≠ 0) (hz : z ≠ 0) :
    joukowsky (r * z) * joukowsky (z / r) = joukowsky z ^ 2 + (r - r⁻¹) ^ 2 / 4 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hr1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hdiff : (joukowsky (r * z) - joukowsky (z / r)) ^ 2 =
      (r - r⁻¹) ^ 2 * (joukowsky z ^ 2 - 1) := by
    rw [joukowsky_mul_sub_joukowsky_div hr hz, joukowsky_def]
    apply mul_right_cancel₀ h4
    have hL : ((r - r⁻¹) * (z - z⁻¹) / 2) ^ 2 * 4 = (r - r⁻¹) ^ 2 * (z - z⁻¹) ^ 2 := by
      rw [div_pow, show (2 : K) ^ 2 = 4 by norm_num, div_mul_cancel₀ _ h4]; ring
    have hR : (r - r⁻¹) ^ 2 * (((z + z⁻¹) / 2) ^ 2 - 1) * 4 =
        (r - r⁻¹) ^ 2 * ((z + z⁻¹) ^ 2 - 4) := by
      rw [div_pow, show (2 : K) ^ 2 = 4 by norm_num]
      calc
        (r - r⁻¹) ^ 2 * ((z + z⁻¹) ^ 2 / 4 - 1) * 4
            = (r - r⁻¹) ^ 2 * (((z + z⁻¹) ^ 2 / 4) * 4 - 4) := by ring
        _ = (r - r⁻¹) ^ 2 * ((z + z⁻¹) ^ 2 - 4) := by rw [div_mul_cancel₀ _ h4]
    rw [hL, hR, show (z - z⁻¹) ^ 2 = (z + z⁻¹) ^ 2 - 4 by linear_combination -4 * hz1]
  apply mul_right_cancel₀ h4
  calc
    joukowsky (r * z) * joukowsky (z / r) * 4
        = (joukowsky (r * z) + joukowsky (z / r)) ^ 2 -
            (joukowsky (r * z) - joukowsky (z / r)) ^ 2 := by ring
    _ = ((r + r⁻¹) * joukowsky z) ^ 2 - (r - r⁻¹) ^ 2 * (joukowsky z ^ 2 - 1) := by
          rw [joukowsky_mul_add_joukowsky_div hr hz, hdiff]
    _ = ((r + r⁻¹) ^ 2 - (r - r⁻¹) ^ 2) * joukowsky z ^ 2 + (r - r⁻¹) ^ 2 := by ring
    _ = 4 * joukowsky z ^ 2 + (r - r⁻¹) ^ 2 := by
          rw [show (r + r⁻¹) ^ 2 - (r - r⁻¹) ^ 2 = 4 by linear_combination 4 * hr1]
    _ = (joukowsky z ^ 2 + (r - r⁻¹) ^ 2 / 4) * 4 := by
          rw [add_mul, div_mul_cancel₀ _ h4]; ring

/-- Central lattice divided-difference operator `\Dx f(s)`. -/
noncomputable def latticeDivDiff {K : Type*} [Field K] (x f : K → K) (s : K) : K :=
  (f (s + 1 / 2) - f (s - 1 / 2)) / (x (s + 1 / 2) - x (s - 1 / 2))

theorem latticeDivDiff_def {K : Type*} [Field K] (x f : K → K) (s : K) :
    latticeDivDiff x f s = (f (s + 1 / 2) - f (s - 1 / 2)) / (x (s + 1 / 2) - x (s - 1 / 2)) := by
  rw [latticeDivDiff]

/-- Central lattice averaging operator `\Sx f(s)`. -/
noncomputable def latticeAvg {K : Type*} [Field K] (f : K → K) (s : K) : K :=
  (f (s + 1 / 2) + f (s - 1 / 2)) / 2

theorem latticeAvg_def {K : Type*} [Field K] (f : K → K) (s : K) :
    latticeAvg f s = (f (s + 1 / 2) + f (s - 1 / 2)) / 2 := by
  rw [latticeAvg]

/-- Squared lattice step `U(s) = (x(s + 1/2) - x(s - 1/2)) ^ 2`. -/
noncomputable def latticeStepSq {K : Type*} [Field K] (x : K → K) (s : K) : K :=
  (x (s + 1 / 2) - x (s - 1 / 2)) ^ 2

theorem latticeStepSq_def {K : Type*} [Field K] (x : K → K) (s : K) :
    latticeStepSq x s = (x (s + 1 / 2) - x (s - 1 / 2)) ^ 2 := by
  rw [latticeStepSq]

/-- General quadratic nonuniform lattice `x(s) = c₂ s^2 + c₁ s + c₀`. -/
noncomputable def quadraticLattice {K : Type*} [Field K] (c₂ c₁ c₀ s : K) : K :=
  c₂ * s ^ 2 + c₁ * s + c₀

theorem quadraticLattice_def {K : Type*} [Field K] (c₂ c₁ c₀ s : K) :
    quadraticLattice c₂ c₁ c₀ s = c₂ * s ^ 2 + c₁ * s + c₀ := by rfl

/-- On the quadratic lattice `x(s) = c₂ s^2 + c₁ s + c₀`, the squared step `U(s)` equals
`4 c₂ x(s) + (c₁^2 - 4 c₂ c₀)`, a polynomial of degree `≤ 1` (hence `≤ 2`) in `x(s)`. -/
theorem latticeStepSq_quadraticLattice {K : Type*} [Field K] [NeZero (2 : K)]
    (c₂ c₁ c₀ s : K) :
    latticeStepSq (quadraticLattice c₂ c₁ c₀) s =
      (C (4 * c₂) * X + C (c₁ ^ 2 - 4 * c₂ * c₀) : K[X]).eval (quadraticLattice c₂ c₁ c₀ s) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  simp only [latticeStepSq_def, quadraticLattice_def, eval_add, eval_mul, eval_C, eval_X]
  field_simp [h2]
  ring

/-- General $q$-quadratic nonuniform lattice `x(z) = c₁ z + c₂ z⁻¹ + c₀` in the multiplicative
variable `z = q^s`. -/
noncomputable def qQuadraticLattice {K : Type*} [Field K] (c₁ c₂ c₀ z : K) : K :=
  c₁ * z + c₂ * z⁻¹ + c₀

theorem qQuadraticLattice_def {K : Type*} [Field K] (c₁ c₂ c₀ z : K) :
    qQuadraticLattice c₁ c₂ c₀ z = c₁ * z + c₂ * z⁻¹ + c₀ := by rfl

/-- On the $q$-quadratic lattice `x(z) = c₁ z + c₂ z⁻¹ + c₀` (`r = q^{1/2}`), the squared step
`(x(r z) - x(z / r))^2` equals `(r - r⁻¹)^2 ((x(z) - c₀)^2 - 4 c₁ c₂)`, a polynomial of degree
`≤ 2` in `x(z)`. -/
theorem qQuadraticLattice_step_sq {K : Type*} [Field K] (c₁ c₂ c₀ : K) {r z : K}
    (hr : r ≠ 0) (hz : z ≠ 0) :
    (qQuadraticLattice c₁ c₂ c₀ (r * z) - qQuadraticLattice c₁ c₂ c₀ (z / r)) ^ 2 =
      (C ((r - r⁻¹) ^ 2) * ((X - C c₀) ^ 2 - C (4 * c₁ * c₂)) : K[X]).eval
        (qQuadraticLattice c₁ c₂ c₀ z) := by
  simp only [qQuadraticLattice_def, eval_mul, eval_sub, eval_pow, eval_C, eval_X]
  field_simp [hr, hz]
  ring

/-- Leibniz product rule for `latticeDivDiff`. -/
theorem latticeDivDiff_mul {K : Type*} [Field K] [NeZero (2 : K)] {x : K → K} {s : K}
    (hx : x (s + 1 / 2) ≠ x (s - 1 / 2)) (f g : K → K) :
    latticeDivDiff x (fun t ↦ f t * g t) s =
      latticeAvg f s * latticeDivDiff x g s + latticeDivDiff x f s * latticeAvg g s := by
  simp only [latticeDivDiff_def, latticeAvg_def]
  set f1 := f (s + 1 / 2); set f2 := f (s - 1 / 2)
  set g1 := g (s + 1 / 2); set g2 := g (s - 1 / 2)
  set x1 := x (s + 1 / 2); set x2 := x (s - 1 / 2)
  have hdx : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  field_simp [hdx, h2]
  ring

/-- Leibniz product rule for `latticeAvg`. -/
theorem latticeAvg_mul {K : Type*} [Field K] [NeZero (2 : K)] {x : K → K} {s : K}
    (hx : x (s + 1 / 2) ≠ x (s - 1 / 2)) (f g : K → K) :
    latticeAvg (fun t ↦ f t * g t) s =
      latticeAvg f s * latticeAvg g s +
        (latticeStepSq x s / 4) * latticeDivDiff x f s * latticeDivDiff x g s := by
  simp only [latticeAvg_def, latticeStepSq_def, latticeDivDiff_def]
  set f1 := f (s + 1 / 2); set f2 := f (s - 1 / 2)
  set g1 := g (s + 1 / 2); set g2 := g (s - 1 / 2)
  set x1 := x (s + 1 / 2); set x2 := x (s - 1 / 2)
  have hdx : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  field_simp [hdx, h2, h4]
  ring

/-! #### Polynomial-level $q$-quadratic operators `qQuadAvg` and `qQuadDivDiff` -/

/-- Simultaneous monomial recursion for `(qQuadAvg r (X ^ n), qQuadDivDiff r (X ^ n))`. -/
private noncomputable def qQuadMonoPair {K : Type*} [Field K] (r : K) : ℕ → K[X] × K[X]
  | 0 => (1, 0)
  | n + 1 =>
    let p := qQuadMonoPair r n
    (p.1 * (C ((r + r⁻¹) / 2) * X) + C ((r - r⁻¹) ^ 2 / 4) * (X ^ 2 - 1) * p.2,
      p.1 + p.2 * (C ((r + r⁻¹) / 2) * X))

/-- Monomial-level $q$-quadratic averaging polynomial `qQuadAvg r (X ^ n)`. -/
noncomputable def qQuadMonoAvg {K : Type*} [Field K] (r : K) (n : ℕ) : K[X] :=
  (qQuadMonoPair r n).1

/-- Monomial-level $q$-quadratic divided-difference polynomial `qQuadDivDiff r (X ^ n)`. -/
noncomputable def qQuadMonoDivDiff {K : Type*} [Field K] (r : K) (n : ℕ) : K[X] :=
  (qQuadMonoPair r n).2

theorem qQuadMonoAvg_zero {K : Type*} [Field K] (r : K) :
    qQuadMonoAvg r 0 = 1 := by
  rw [qQuadMonoAvg, qQuadMonoPair]

theorem qQuadMonoDivDiff_zero {K : Type*} [Field K] (r : K) :
    qQuadMonoDivDiff r 0 = 0 := by
  rw [qQuadMonoDivDiff, qQuadMonoPair]

theorem qQuadMonoAvg_succ {K : Type*} [Field K] (r : K) (n : ℕ) :
    qQuadMonoAvg r (n + 1) =
      qQuadMonoAvg r n * (C ((r + r⁻¹) / 2) * X) +
        C ((r - r⁻¹) ^ 2 / 4) * (X ^ 2 - 1) * qQuadMonoDivDiff r n := by
  rw [qQuadMonoAvg, qQuadMonoPair]; rfl

theorem qQuadMonoDivDiff_succ {K : Type*} [Field K] (r : K) (n : ℕ) :
    qQuadMonoDivDiff r (n + 1) =
      qQuadMonoAvg r n + qQuadMonoDivDiff r n * (C ((r + r⁻¹) / 2) * X) := by
  rw [qQuadMonoDivDiff, qQuadMonoPair]; rfl

private lemma eval_qQuadMonoPair_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    {r : K} (hr : r ≠ 0) {z : K} (hz : z ≠ 0) (n : ℕ) :
    (qQuadMonoAvg r n).eval (joukowsky z) =
        (joukowsky (r * z) ^ n + joukowsky (z / r) ^ n) / 2 ∧
      (qQuadMonoDivDiff r n).eval (joukowsky z) * (joukowsky (r * z) - joukowsky (z / r)) =
        joukowsky (r * z) ^ n - joukowsky (z / r) ^ n := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  induction n with
  | zero =>
    simp only [qQuadMonoAvg_zero, qQuadMonoDivDiff_zero, eval_one, eval_zero, zero_mul, pow_zero,
      sub_self, and_true]
    field_simp [h2]; ring
  | succ n ih =>
    rcases ih with ⟨ihA, ihD⟩
    have hsum : joukowsky (r * z) + joukowsky (z / r) = (r + r⁻¹) * joukowsky z :=
      joukowsky_mul_add_joukowsky_div hr hz
    have hdiff_sq : (joukowsky (r * z) - joukowsky (z / r)) ^ 2 =
        (r - r⁻¹) ^ 2 * (joukowsky z ^ 2 - 1) := by
      rw [joukowsky_mul_sub_joukowsky_div hr hz, joukowsky_def]
      field_simp [h2, hz]; ring
    constructor
    · rw [qQuadMonoAvg_succ]
      simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one]
      have hstep :
          (r - r⁻¹) ^ 2 / 4 * (joukowsky z ^ 2 - 1) *
              (qQuadMonoDivDiff r n).eval (joukowsky z) * 4 =
            ((qQuadMonoDivDiff r n).eval (joukowsky z) *
                (joukowsky (r * z) - joukowsky (z / r))) *
              (joukowsky (r * z) - joukowsky (z / r)) := by
        have h4div : (r - r⁻¹) ^ 2 / 4 * (joukowsky z ^ 2 - 1) *
            (qQuadMonoDivDiff r n).eval (joukowsky z) * 4 =
            ((r - r⁻¹) ^ 2 * (joukowsky z ^ 2 - 1)) *
              (qQuadMonoDivDiff r n).eval (joukowsky z) := by
          field_simp [h4]
        rw [h4div, ← hdiff_sq]
        ring
      apply mul_right_cancel₀ h4
      calc
        ((qQuadMonoAvg r n).eval (joukowsky z) * ((r + r⁻¹) / 2 * joukowsky z) +
            (r - r⁻¹) ^ 2 / 4 * (joukowsky z ^ 2 - 1) *
              (qQuadMonoDivDiff r n).eval (joukowsky z)) * 4
            = (qQuadMonoAvg r n).eval (joukowsky z) * ((r + r⁻¹) * joukowsky z) * 2 +
                (r - r⁻¹) ^ 2 / 4 * (joukowsky z ^ 2 - 1) *
                  (qQuadMonoDivDiff r n).eval (joukowsky z) * 4 := by
                field_simp [h2]; ring
        _ = (joukowsky (r * z) ^ n + joukowsky (z / r) ^ n) *
                (joukowsky (r * z) + joukowsky (z / r)) +
              (joukowsky (r * z) ^ n - joukowsky (z / r) ^ n) *
                (joukowsky (r * z) - joukowsky (z / r)) := by
              rw [ihA, hsum, hstep, ihD]; field_simp [h2]
        _ = (joukowsky (r * z) ^ (n + 1) + joukowsky (z / r) ^ (n + 1)) / 2 * 4 := by
          field_simp [h2]; simp only [pow_succ]; ring
    · rw [qQuadMonoDivDiff_succ]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      rw [add_mul, ihA, mul_assoc,
        mul_comm ((r + r⁻¹) / 2 * joukowsky z) (joukowsky (r * z) - joukowsky (z / r)),
        ← mul_assoc, ihD]
      have hh : (r + r⁻¹) / 2 * joukowsky z = (joukowsky (r * z) + joukowsky (z / r)) / 2 := by
        rw [hsum]; ring
      rw [hh]; simp only [pow_succ]; field_simp [h2]; ring

/-- Polynomial-level $q$-quadratic averaging operator `S_x : K[X] →ₗ[K] K[X]`. -/
noncomputable def qQuadAvg {K : Type*} [Field K] (r : K) : K[X] →ₗ[K] K[X] where
  toFun P := P.sum fun n a ↦ C a * qQuadMonoAvg r n
  map_add' P Q := Polynomial.sum_add_index P Q (fun n a ↦ C a * qQuadMonoAvg r n)
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul])
  map_smul' c P := by
    change (c • P).sum (fun n a ↦ C a * qQuadMonoAvg r n) =
      c • P.sum (fun n a ↦ C a * qQuadMonoAvg r n)
    rw [Polynomial.sum_smul_index _ _ _ (fun _ ↦ by simp), Polynomial.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [smul_eq_C_mul, mul_assoc]

/-- Polynomial-level $q$-quadratic divided-difference operator `D_x : K[X] →ₗ[K] K[X]`. -/
noncomputable def qQuadDivDiff {K : Type*} [Field K] (r : K) : K[X] →ₗ[K] K[X] where
  toFun P := P.sum fun n a ↦ C a * qQuadMonoDivDiff r n
  map_add' P Q := Polynomial.sum_add_index P Q (fun n a ↦ C a * qQuadMonoDivDiff r n)
    (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul])
  map_smul' c P := by
    change (c • P).sum (fun n a ↦ C a * qQuadMonoDivDiff r n) =
      c • P.sum (fun n a ↦ C a * qQuadMonoDivDiff r n)
    rw [Polynomial.sum_smul_index _ _ _ (fun _ ↦ by simp), Polynomial.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [smul_eq_C_mul, mul_assoc]

private lemma qQuadAvg_def_aux {K : Type*} [Field K] (r : K) (P : K[X]) :
    qQuadAvg r P = P.sum fun n a ↦ C a * qQuadMonoAvg r n := rfl

private lemma qQuadDivDiff_def_aux {K : Type*} [Field K] (r : K) (P : K[X]) :
    qQuadDivDiff r P = P.sum fun n a ↦ C a * qQuadMonoDivDiff r n := rfl

theorem qQuadAvg_X_pow {K : Type*} [Field K] (r : K) (n : ℕ) :
    qQuadAvg r (X ^ n) = qQuadMonoAvg r n := by
  rw [qQuadAvg_def_aux, ← monomial_one_one_eq_X, monomial_pow, one_pow, one_mul,
    Polynomial.sum_monomial_index _ _ (by simp), C_1, one_mul]

theorem qQuadDivDiff_X_pow {K : Type*} [Field K] (r : K) (n : ℕ) :
    qQuadDivDiff r (X ^ n) = qQuadMonoDivDiff r n := by
  rw [qQuadDivDiff_def_aux, ← monomial_one_one_eq_X, monomial_pow, one_pow, one_mul,
    Polynomial.sum_monomial_index _ _ (by simp), C_1, one_mul]

theorem qQuadAvg_def {K : Type*} [Field K] (r : K) (P : K[X]) :
    qQuadAvg r P = P.sum fun n a ↦ C a * qQuadAvg r (X ^ n) := by
  simp_rw [qQuadAvg_X_pow]
  exact qQuadAvg_def_aux r P

theorem qQuadDivDiff_def {K : Type*} [Field K] (r : K) (P : K[X]) :
    qQuadDivDiff r P = P.sum fun n a ↦ C a * qQuadDivDiff r (X ^ n) := by
  simp_rw [qQuadDivDiff_X_pow]
  exact qQuadDivDiff_def_aux r P

theorem qQuadAvg_X_pow_succ {K : Type*} [Field K] (r : K) (n : ℕ) :
    qQuadAvg r (X ^ (n + 1)) =
      qQuadAvg r (X ^ n) * (C ((r + r⁻¹) / 2) * X) +
        C ((r - r⁻¹) ^ 2 / 4) * (X ^ 2 - 1) * qQuadDivDiff r (X ^ n) := by
  simp only [qQuadAvg_X_pow, qQuadDivDiff_X_pow, qQuadMonoAvg_succ]

theorem qQuadDivDiff_X_pow_succ {K : Type*} [Field K] (r : K) (n : ℕ) :
    qQuadDivDiff r (X ^ (n + 1)) =
      qQuadAvg r (X ^ n) + qQuadDivDiff r (X ^ n) * (C ((r + r⁻¹) / 2) * X) := by
  simp only [qQuadAvg_X_pow, qQuadDivDiff_X_pow, qQuadMonoDivDiff_succ]

@[simp]
theorem qQuadAvg_C {K : Type*} [Field K] (r a : K) :
    qQuadAvg r (C a) = C a := by
  rw [qQuadAvg_def_aux, Polynomial.sum_C_index (by simp), qQuadMonoAvg_zero, mul_one]

@[simp]
theorem qQuadDivDiff_C {K : Type*} [Field K] (r a : K) :
    qQuadDivDiff r (C a) = 0 := by
  rw [qQuadDivDiff_def_aux, Polynomial.sum_C_index (by simp), qQuadMonoDivDiff_zero, mul_zero]

@[simp]
theorem qQuadAvg_one {K : Type*} [Field K] (r : K) : qQuadAvg r 1 = 1 := by
  simpa using qQuadAvg_C r (1 : K)

@[simp]
theorem qQuadDivDiff_one {K : Type*} [Field K] (r : K) : qQuadDivDiff r 1 = 0 := by
  simpa using qQuadDivDiff_C r (1 : K)

@[simp]
theorem qQuadAvg_X {K : Type*} [Field K] (r : K) :
    qQuadAvg r X = C ((r + r⁻¹) / 2) * X := by
  rw [qQuadAvg_def_aux, Polynomial.sum_X_index (by simp), qQuadMonoAvg_succ, qQuadMonoAvg_zero,
    qQuadMonoDivDiff_zero, C_1, one_mul, mul_zero, add_zero, one_mul]

@[simp]
theorem qQuadDivDiff_X {K : Type*} [Field K] (r : K) :
    qQuadDivDiff r X = 1 := by
  rw [qQuadDivDiff_def_aux, Polynomial.sum_X_index (by simp), qQuadMonoDivDiff_succ,
    qQuadMonoAvg_zero, qQuadMonoDivDiff_zero, zero_mul, add_zero, C_1, one_mul]

theorem eval_qQuadAvg_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    {r : K} (hr : r ≠ 0) (P : K[X]) {z : K} (hz : z ≠ 0) :
    (qQuadAvg r P).eval (joukowsky z) =
      (P.eval (joukowsky (r * z)) + P.eval (joukowsky (z / r))) / 2 := by
  rw [qQuadAvg_def_aux, eval_sum]
  conv_rhs => rw [eval_eq_sum, eval_eq_sum, sum_def, sum_def]
  simp_rw [eval_mul, eval_C, (eval_qQuadMonoPair_joukowsky hr hz _).1]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

theorem eval_qQuadDivDiff_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    {r : K} (hr : r ≠ 0) (P : K[X]) {z : K} (hz : z ≠ 0) :
    (qQuadDivDiff r P).eval (joukowsky z) * (joukowsky (r * z) - joukowsky (z / r)) =
      P.eval (joukowsky (r * z)) - P.eval (joukowsky (z / r)) := by
  rw [qQuadDivDiff_def_aux, eval_sum, Polynomial.sum_def, Finset.sum_mul]
  conv_rhs => rw [eval_eq_sum, eval_eq_sum, sum_def, sum_def]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [eval_mul, eval_C, mul_assoc, (eval_qQuadMonoPair_joukowsky hr hz n).2]
  ring

/-- Helper: `joukowsky '' {z : K | z ≠ 0}` is infinite over any infinite field. -/
private lemma infinite_joukowsky_image {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K] :
    Set.Infinite (joukowsky '' {z : K | z ≠ 0}) := by
  have hinj : ∀ y : K, Set.Finite {z : K | z ≠ 0 ∧ joukowsky z = y} := by
    intro y
    let p : K[X] := X ^ 2 - C (2 * y) * X + 1
    have hp : p ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : K[X] ↦ q.coeff 2) h0
      simp only [p, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_one] at hc
      norm_num at hc
    refine (Polynomial.finite_setOfPred_isRoot hp).subset fun z ⟨hz, hy⟩ ↦ ?_
    rw [Set.mem_ofPred_eq, IsRoot.def]
    simp only [p, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    have hzy : z + z⁻¹ = 2 * y := by
      have := congrArg (· * 2) hy
      rw [joukowsky_def, div_mul_cancel₀ _ (NeZero.ne (2 : K))] at this
      exact this.trans (mul_comm y 2)
    have hz2 : z ^ 2 + 1 = 2 * y * z := by
      calc
        z ^ 2 + 1 = (z + z⁻¹) * z := by field_simp [hz]
        _ = 2 * y * z := by rw [hzy]
    linear_combination hz2
  have hinf : Set.Infinite {z : K | z ≠ 0} :=
    (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun z hz ↦ by simpa using hz
  by_contra hfin
  have himg_fin : (joukowsky '' {z : K | z ≠ 0}).Finite := Set.not_infinite.mp hfin
  have hsub : {z : K | z ≠ 0} ⊆
      ⋃ y ∈ joukowsky '' {z : K | z ≠ 0}, {z : K | z ≠ 0 ∧ joukowsky z = y} := by
    intro z hz
    exact Set.mem_biUnion ⟨z, hz, rfl⟩ ⟨hz, rfl⟩
  exact hinf ((himg_fin.biUnion fun y _ ↦ hinj y).subset hsub)

/-- Helper: `joukowsky '' {z : K | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1}` is infinite over an infinite field.
-/
private lemma infinite_joukowsky_image_ne_pm_one {K : Type*} [Field K] [NeZero (2 : K)]
    [Infinite K] :
    Set.Infinite (joukowsky '' {z : K | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1}) := by
  have h1 : (joukowsky '' {z : K | z ≠ 0}) \ {1, -1} ⊆
      joukowsky '' {z : K | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1} := by
    rintro y ⟨⟨z, hz0, rfl⟩, hy⟩
    refine ⟨z, ⟨hz0, ?_, ?_⟩, rfl⟩
    · intro h
      subst h
      exact hy (by simp)
    · intro h
      subst h
      exact hy (by simp)
  exact ((infinite_joukowsky_image).sdiff (Set.toFinite ({1, -1} : Set K))).mono h1

theorem eq_of_eval_joukowsky_eq {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K]
    {P Q : K[X]} (h : ∀ z : K, z ≠ 0 → P.eval (joukowsky z) = Q.eval (joukowsky z)) :
    P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q ?_
  refine infinite_joukowsky_image.mono ?_
  rintro y ⟨z, hz, rfl⟩
  exact h z hz

/-- Uniqueness of `qQuadAvg r P` via its Joukowsky evaluation formula. -/
theorem eq_qQuadAvg_of_eval_joukowsky {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K]
    {r : K} (hr : r ≠ 0) {P Q : K[X]}
    (hQ : ∀ z : K, z ≠ 0 →
      Q.eval (joukowsky z) = (P.eval (joukowsky (r * z)) + P.eval (joukowsky (z / r))) / 2) :
    Q = qQuadAvg r P :=
  eq_of_eval_joukowsky_eq fun z hz ↦ by rw [hQ z hz, eval_qQuadAvg_joukowsky hr P hz]

/-- Uniqueness of `qQuadDivDiff r P` via its Joukowsky evaluation formula when `r ^ 2 ≠ 1`. -/
theorem eq_qQuadDivDiff_of_eval_joukowsky {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K]
    {r : K} (hr0 : r ≠ 0) (hr1 : r ^ 2 ≠ 1) {P Q : K[X]}
    (hQ : ∀ z : K, z ≠ 0 →
      Q.eval (joukowsky z) * (joukowsky (r * z) - joukowsky (z / r)) =
        P.eval (joukowsky (r * z)) - P.eval (joukowsky (z / r))) :
    Q = qQuadDivDiff r P := by
  refine Polynomial.eq_of_infinite_eval_eq Q (qQuadDivDiff r P) ?_
  refine (infinite_joukowsky_image_ne_pm_one).mono ?_
  rintro y ⟨z, ⟨hz0, hz1, hzm1⟩, rfl⟩
  have hrr : r - r⁻¹ ≠ 0 := by
    intro h
    have h2 : r ^ 2 = 1 := by
      have := congrArg (· * r) h
      rw [sub_mul, inv_mul_cancel₀ hr0, zero_mul] at this
      linear_combination this
    exact hr1 h2
  have hzz : z - z⁻¹ ≠ 0 := by
    intro h
    have h2 : z ^ 2 = 1 := by
      have := congrArg (· * z) h
      rw [sub_mul, inv_mul_cancel₀ hz0, zero_mul] at this
      linear_combination this
    rcases sq_eq_one_iff.mp h2 with rfl | rfl
    · exact hz1 rfl
    · exact hzm1 rfl
  have hstep : joukowsky (r * z) - joukowsky (z / r) ≠ 0 := by
    rw [joukowsky_mul_sub_joukowsky_div hr0 hz0]
    exact div_ne_zero (mul_ne_zero hrr hzz) (NeZero.ne (2 : K))
  apply mul_right_cancel₀ hstep
  rw [hQ z hz0, eval_qQuadDivDiff_joukowsky hr0 P hz0]

end LatticeOperators

end Papers.arxiv_2608_04802
