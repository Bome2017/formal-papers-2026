module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "Graph Energy Maximisation
   for Integral Circulant Graphs of Order $n = p^2q^3$", arXiv:2604.09491,
   https://arxiv.org/abs/2604.09491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09491.Defs

import Papers.arxiv_2604_09491.ClosedFormEnergy
import Papers.arxiv_2604_09491.KroneckerFactorisation

/-!
# Bivariate Polynomial Certificates and Divisor-Mask Infrastructure

This module develops the bivariate polynomial machinery (`(u, v) : ℕ × ℕ`) and divisor-subset
bitmask bijection used to certify Conjecture 1.3 (`conj:universal`) of `arXiv:2604.09491`
unconditionally across both odd-prime cones:
`p = 3 + u, q = 5 + u + v` and `q = 3 + u, p = 5 + u + v`:

1. **Bivariate degree-`≤ 5` polynomial arithmetic**: `UVPoly` (integer coefficients), `UVNat`
   (nonnegative coefficients), `CellSums` (12-cell spectral accumulators), exact triangle-inequality
   bounds `abs_eval_le_absNat`, and strict positivity criterion `eval_lt_of_strictLt`.
2. **Exact cone parametrization of Ramanujan cells**: `P2`, `P3`, `mulP2P3`, `coneP2`, `coneQ3`,
   connecting each `(a, b, c, f)` polynomial directly to `totient * pRamFactor` and
   `totient * qRamFactor` on both cones.
3. **Bitmask bijection**: bijective correspondence between nonzero bitmasks `m < 2048` (`m ≠ 1445`)
   and nonempty proper-divisor subsets `S ⊆ properExpPairs` (`S ≠ dStarExpPairs`).

## Main declarations

* `Papers.arxiv_2604_09491.UVPoly`, `Papers.arxiv_2604_09491.UVNat`,
  `Papers.arxiv_2604_09491.CellSums`: bivariate polynomial structures and triangle-inequality
  lemmas.
* `Papers.arxiv_2604_09491.coneP2`, `Papers.arxiv_2604_09491.coneQ3`,
  `Papers.arxiv_2604_09491.itemCell`: exact algebraic parametrization of `(a, b)` cells.
* `Papers.arxiv_2604_09491.expPairArr`, `Papers.arxiv_2604_09491.maskToFinset`,
  `Papers.arxiv_2604_09491.exists_mask_of_subset`: bitmask enumeration of proper-divisor subsets.
* `Papers.arxiv_2604_09491.eStarCone1Nat`, `Papers.arxiv_2604_09491.eStarCone2Nat`,
  `Papers.arxiv_2604_09491.checkTreeAcc`, `Papers.arxiv_2604_09491.checkTreeAcc_sound`:
  closed-form cone polynomials and binary-tree universality certificate soundness.

## Source correspondence

`icg_p2q3_arxiv__1_.tex` (`arXiv:2604.09491`):
* Supporting algebraic infrastructure for `\label{conj:universal}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_09491

/-! ### 1. Bivariate Polynomial Structures (`UVPoly`, `UVNat`, `CellSums`) -/

/-- Bivariate integer polynomial of total degree `≤ 5` and `v`-degree `≤ 3` in `(u, v)`. -/
structure UVPoly where
  /-- Coefficient of `u^0 v^0`. -/ c00 : ℤ
  /-- Coefficient of `u^1 v^0`. -/ c10 : ℤ
  /-- Coefficient of `u^2 v^0`. -/ c20 : ℤ
  /-- Coefficient of `u^3 v^0`. -/ c30 : ℤ
  /-- Coefficient of `u^4 v^0`. -/ c40 : ℤ
  /-- Coefficient of `u^5 v^0`. -/ c50 : ℤ
  /-- Coefficient of `u^0 v^1`. -/ c01 : ℤ
  /-- Coefficient of `u^1 v^1`. -/ c11 : ℤ
  /-- Coefficient of `u^2 v^1`. -/ c21 : ℤ
  /-- Coefficient of `u^3 v^1`. -/ c31 : ℤ
  /-- Coefficient of `u^4 v^1`. -/ c41 : ℤ
  /-- Coefficient of `u^0 v^2`. -/ c02 : ℤ
  /-- Coefficient of `u^1 v^2`. -/ c12 : ℤ
  /-- Coefficient of `u^2 v^2`. -/ c22 : ℤ
  /-- Coefficient of `u^3 v^2`. -/ c32 : ℤ
  /-- Coefficient of `u^0 v^3`. -/ c03 : ℤ
  /-- Coefficient of `u^1 v^3`. -/ c13 : ℤ
  /-- Coefficient of `u^2 v^3`. -/ c23 : ℤ
  deriving DecidableEq

/-- Bivariate natural-number polynomial of total degree `≤ 5` and `v`-degree `≤ 3` in `(u, v)`. -/
structure UVNat where
  /-- Coefficient of `u^0 v^0`. -/ c00 : ℕ
  /-- Coefficient of `u^1 v^0`. -/ c10 : ℕ
  /-- Coefficient of `u^2 v^0`. -/ c20 : ℕ
  /-- Coefficient of `u^3 v^0`. -/ c30 : ℕ
  /-- Coefficient of `u^4 v^0`. -/ c40 : ℕ
  /-- Coefficient of `u^5 v^0`. -/ c50 : ℕ
  /-- Coefficient of `u^0 v^1`. -/ c01 : ℕ
  /-- Coefficient of `u^1 v^1`. -/ c11 : ℕ
  /-- Coefficient of `u^2 v^1`. -/ c21 : ℕ
  /-- Coefficient of `u^3 v^1`. -/ c31 : ℕ
  /-- Coefficient of `u^4 v^1`. -/ c41 : ℕ
  /-- Coefficient of `u^0 v^2`. -/ c02 : ℕ
  /-- Coefficient of `u^1 v^2`. -/ c12 : ℕ
  /-- Coefficient of `u^2 v^2`. -/ c22 : ℕ
  /-- Coefficient of `u^3 v^2`. -/ c32 : ℕ
  /-- Coefficient of `u^0 v^3`. -/ c03 : ℕ
  /-- Coefficient of `u^1 v^3`. -/ c13 : ℕ
  /-- Coefficient of `u^2 v^3`. -/ c23 : ℕ
  deriving DecidableEq

/-- The zero `UVPoly`. -/
def UVPoly.zero : UVPoly :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Componentwise sum of two `UVPoly`s. -/
def UVPoly.add (x y : UVPoly) : UVPoly :=
  ⟨x.c00 + y.c00, x.c10 + y.c10, x.c20 + y.c20, x.c30 + y.c30, x.c40 + y.c40, x.c50 + y.c50,
   x.c01 + y.c01, x.c11 + y.c11, x.c21 + y.c21, x.c31 + y.c31, x.c41 + y.c41,
   x.c02 + y.c02, x.c12 + y.c12, x.c22 + y.c22, x.c32 + y.c32,
   x.c03 + y.c03, x.c13 + y.c13, x.c23 + y.c23⟩

/-- Componentwise absolute value of a `UVPoly`, yielding a `UVNat`. -/
def UVPoly.absNat (x : UVPoly) : UVNat :=
  ⟨x.c00.natAbs, x.c10.natAbs, x.c20.natAbs, x.c30.natAbs, x.c40.natAbs, x.c50.natAbs,
   x.c01.natAbs, x.c11.natAbs, x.c21.natAbs, x.c31.natAbs, x.c41.natAbs,
   x.c02.natAbs, x.c12.natAbs, x.c22.natAbs, x.c32.natAbs,
   x.c03.natAbs, x.c13.natAbs, x.c23.natAbs⟩

/-- Evaluation of `UVPoly` at `(u, v) : ℕ × ℕ` in `ℤ`. -/
def UVPoly.eval (x : UVPoly) (u v : ℕ) : ℤ :=
  (x.c00 + x.c10 * u + x.c20 * u ^ 2 + x.c30 * u ^ 3 + x.c40 * u ^ 4 + x.c50 * u ^ 5) +
  ((x.c01 + x.c11 * u + x.c21 * u ^ 2 + x.c31 * u ^ 3 + x.c41 * u ^ 4) * v) +
  ((x.c02 + x.c12 * u + x.c22 * u ^ 2 + x.c32 * u ^ 3) * v ^ 2) +
  ((x.c03 + x.c13 * u + x.c23 * u ^ 2) * v ^ 3)

/-- The zero `UVNat`. -/
def UVNat.zero : UVNat :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Componentwise sum of two `UVNat`s. -/
def UVNat.add (x y : UVNat) : UVNat :=
  ⟨x.c00 + y.c00, x.c10 + y.c10, x.c20 + y.c20, x.c30 + y.c30, x.c40 + y.c40, x.c50 + y.c50,
   x.c01 + y.c01, x.c11 + y.c11, x.c21 + y.c21, x.c31 + y.c31, x.c41 + y.c41,
   x.c02 + y.c02, x.c12 + y.c12, x.c22 + y.c22, x.c32 + y.c32,
   x.c03 + y.c03, x.c13 + y.c13, x.c23 + y.c23⟩

/-- Strict constant-term dominance and coefficientwise `≤` check between `UVNat`s. -/
def UVNat.strictLt (x y : UVNat) : Bool :=
  x.c00 < y.c00 && x.c10 ≤ y.c10 && x.c20 ≤ y.c20 && x.c30 ≤ y.c30 &&
  x.c40 ≤ y.c40 && x.c50 ≤ y.c50 && x.c01 ≤ y.c01 && x.c11 ≤ y.c11 &&
  x.c21 ≤ y.c21 && x.c31 ≤ y.c31 && x.c41 ≤ y.c41 && x.c02 ≤ y.c02 &&
  x.c12 ≤ y.c12 && x.c22 ≤ y.c22 && x.c32 ≤ y.c32 && x.c03 ≤ y.c03 &&
  x.c13 ≤ y.c13 && x.c23 ≤ y.c23

/-- Evaluation of `UVNat` at `(u, v) : ℕ × ℕ`. -/
def UVNat.eval (x : UVNat) (u v : ℕ) : ℕ :=
  (x.c00 + x.c10 * u + x.c20 * u ^ 2 + x.c30 * u ^ 3 + x.c40 * u ^ 4 + x.c50 * u ^ 5) +
  ((x.c01 + x.c11 * u + x.c21 * u ^ 2 + x.c31 * u ^ 3 + x.c41 * u ^ 4) * v) +
  ((x.c02 + x.c12 * u + x.c22 * u ^ 2 + x.c32 * u ^ 3) * v ^ 2) +
  ((x.c03 + x.c13 * u + x.c23 * u ^ 2) * v ^ 3)

@[simp]
theorem UVPoly.eval_zero (u v : ℕ) : UVPoly.zero.eval u v = 0 := by
  simp [UVPoly.eval, UVPoly.zero]

@[simp]
theorem UVPoly.eval_add (x y : UVPoly) (u v : ℕ) :
    (x.add y).eval u v = x.eval u v + y.eval u v := by
  simp only [UVPoly.eval, UVPoly.add]
  ring

@[simp]
theorem UVNat.eval_add (x y : UVNat) (u v : ℕ) :
    (x.add y).eval u v = x.eval u v + y.eval u v := by
  simp only [UVNat.eval, UVNat.add]
  ring

private lemma abs_add6_le (a b c d e f : ℤ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs_add_le (a + b + c + d + e) f
  have h2 := abs_add_le (a + b + c + d) e
  have h3 := abs_add_le (a + b + c) d
  have h4 := abs_add_le (a + b) c
  have h5 := abs_add_le a b
  linarith

private lemma abs_add5_le (a b c d e : ℤ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 := abs_add_le (a + b + c + d) e
  have h2 := abs_add_le (a + b + c) d
  have h3 := abs_add_le (a + b) c
  have h4 := abs_add_le a b
  linarith

private lemma abs_add4_le (a b c d : ℤ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b + c) d
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le a b
  linarith

private lemma abs_add3_le (a b c : ℤ) :
    |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith

private lemma abs_z_mul_natCast (z : ℤ) (n : ℕ) : |z * (n : ℤ)| = (z.natAbs : ℤ) * n := by
  rw [abs_mul, Int.abs_natCast, Int.abs_eq_natAbs]

private lemma abs_z_mul_natCast_pow (z : ℤ) (n k : ℕ) :
    |z * (n : ℤ) ^ k| = (z.natAbs : ℤ) * (n : ℤ) ^ k := by
  rw [abs_mul, abs_pow, Int.abs_natCast, Int.abs_eq_natAbs]

/-- Triangle inequality bound for `UVPoly.eval` at nonnegative integer coordinates `(u, v)`. -/
theorem UVPoly.abs_eval_le_absNat (x : UVPoly) (u v : ℕ) :
    |x.eval u v| ≤ (x.absNat.eval u v : ℤ) := by
  simp only [UVPoly.eval, UVNat.eval, UVPoly.absNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  have h0 := abs_add4_le
    (x.c00 + x.c10 * u + x.c20 * u ^ 2 + x.c30 * u ^ 3 + x.c40 * u ^ 4 + x.c50 * u ^ 5)
    ((x.c01 + x.c11 * u + x.c21 * u ^ 2 + x.c31 * u ^ 3 + x.c41 * u ^ 4) * v)
    ((x.c02 + x.c12 * u + x.c22 * u ^ 2 + x.c32 * u ^ 3) * v ^ 2)
    ((x.c03 + x.c13 * u + x.c23 * u ^ 2) * v ^ 3)
  have hv0 := abs_add6_le x.c00 (x.c10 * u) (x.c20 * u ^ 2) (x.c30 * u ^ 3)
    (x.c40 * u ^ 4) (x.c50 * u ^ 5)
  have hv1 : |(x.c01 + x.c11 * u + x.c21 * u ^ 2 + x.c31 * u ^ 3 + x.c41 * u ^ 4) * v| ≤
      (|x.c01| + |x.c11 * u| + |x.c21 * u ^ 2| + |x.c31 * u ^ 3| + |x.c41 * u ^ 4|) * v := by
    rw [abs_mul, Int.abs_natCast]
    exact mul_le_mul_of_nonneg_right
      (abs_add5_le x.c01 (x.c11 * u) (x.c21 * u ^ 2) (x.c31 * u ^ 3) (x.c41 * u ^ 4))
      (Int.natCast_nonneg v)
  have hv2 : |(x.c02 + x.c12 * u + x.c22 * u ^ 2 + x.c32 * u ^ 3) * v ^ 2| ≤
      (|x.c02| + |x.c12 * u| + |x.c22 * u ^ 2| + |x.c32 * u ^ 3|) * v ^ 2 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (Int.natCast_nonneg v) 2)]
    exact mul_le_mul_of_nonneg_right
      (abs_add4_le x.c02 (x.c12 * u) (x.c22 * u ^ 2) (x.c32 * u ^ 3))
      (pow_nonneg (Int.natCast_nonneg v) 2)
  have hv3 : |(x.c03 + x.c13 * u + x.c23 * u ^ 2) * v ^ 3| ≤
      (|x.c03| + |x.c13 * u| + |x.c23 * u ^ 2|) * v ^ 3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (Int.natCast_nonneg v) 3)]
    exact mul_le_mul_of_nonneg_right
      (abs_add3_le x.c03 (x.c13 * u) (x.c23 * u ^ 2))
      (pow_nonneg (Int.natCast_nonneg v) 3)
  simp only [abs_z_mul_natCast_pow, abs_z_mul_natCast] at h0 hv0 hv1 hv2 hv3
  simp only [Int.abs_eq_natAbs] at h0 hv0 hv1 hv2 hv3 ⊢
  linarith

/-- Strict positivity certification for `UVNat.eval` from `UVNat.strictLt`. -/
theorem UVNat.eval_lt_of_strictLt {x y : UVNat} (h : x.strictLt y = true) (u v : ℕ) :
    x.eval u v < y.eval u v := by
  simp only [UVNat.strictLt, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00, h10⟩, h20⟩, h30⟩, h40⟩, h50⟩, h01⟩, h11⟩, h21⟩, h31⟩,
    h41⟩, h02⟩, h12⟩, h22⟩, h32⟩, h03⟩, h13⟩, h23⟩
  have r0 : x.c00 + x.c10 * u + x.c20 * u ^ 2 + x.c30 * u ^ 3 + x.c40 * u ^ 4 +
      x.c50 * u ^ 5 <
      y.c00 + y.c10 * u + y.c20 * u ^ 2 + y.c30 * u ^ 3 + y.c40 * u ^ 4 + y.c50 * u ^ 5 := by
    have m1 := Nat.mul_le_mul_right u h10
    have m2 := Nat.mul_le_mul_right (u ^ 2) h20
    have m3 := Nat.mul_le_mul_right (u ^ 3) h30
    have m4 := Nat.mul_le_mul_right (u ^ 4) h40
    have m5 := Nat.mul_le_mul_right (u ^ 5) h50
    omega
  have r1 : (x.c01 + x.c11 * u + x.c21 * u ^ 2 + x.c31 * u ^ 3 + x.c41 * u ^ 4) * v ≤
      (y.c01 + y.c11 * u + y.c21 * u ^ 2 + y.c31 * u ^ 3 + y.c41 * u ^ 4) * v := by
    refine Nat.mul_le_mul_right v ?_
    have m1 := Nat.mul_le_mul_right u h11
    have m2 := Nat.mul_le_mul_right (u ^ 2) h21
    have m3 := Nat.mul_le_mul_right (u ^ 3) h31
    have m4 := Nat.mul_le_mul_right (u ^ 4) h41
    omega
  have r2 : (x.c02 + x.c12 * u + x.c22 * u ^ 2 + x.c32 * u ^ 3) * v ^ 2 ≤
      (y.c02 + y.c12 * u + y.c22 * u ^ 2 + y.c32 * u ^ 3) * v ^ 2 := by
    refine Nat.mul_le_mul_right (v ^ 2) ?_
    have m1 := Nat.mul_le_mul_right u h12
    have m2 := Nat.mul_le_mul_right (u ^ 2) h22
    have m3 := Nat.mul_le_mul_right (u ^ 3) h32
    omega
  have r3 : (x.c03 + x.c13 * u + x.c23 * u ^ 2) * v ^ 3 ≤
      (y.c03 + y.c13 * u + y.c23 * u ^ 2) * v ^ 3 := by
    refine Nat.mul_le_mul_right (v ^ 3) ?_
    have m1 := Nat.mul_le_mul_right u h13
    have m2 := Nat.mul_le_mul_right (u ^ 2) h23
    omega
  simp only [UVNat.eval]
  omega

/-- Twelve-cell accumulator holding one `UVPoly` per `(a, b) ∈ {0, 1, 2} × {0, 1, 2, 3}`. -/
structure CellSums where
  /-- Cell `(0, 0)`. -/ s00 : UVPoly
  /-- Cell `(0, 1)`. -/ s01 : UVPoly
  /-- Cell `(0, 2)`. -/ s02 : UVPoly
  /-- Cell `(0, 3)`. -/ s03 : UVPoly
  /-- Cell `(1, 0)`. -/ s10 : UVPoly
  /-- Cell `(1, 1)`. -/ s11 : UVPoly
  /-- Cell `(1, 2)`. -/ s12 : UVPoly
  /-- Cell `(1, 3)`. -/ s13 : UVPoly
  /-- Cell `(2, 0)`. -/ s20 : UVPoly
  /-- Cell `(2, 1)`. -/ s21 : UVPoly
  /-- Cell `(2, 2)`. -/ s22 : UVPoly
  /-- Cell `(2, 3)`. -/ s23 : UVPoly
  deriving DecidableEq

/-- The zero `CellSums`. -/
def CellSums.zero : CellSums :=
  ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Componentwise sum of two `CellSums`. -/
def CellSums.add (x y : CellSums) : CellSums :=
  ⟨x.s00.add y.s00, x.s01.add y.s01, x.s02.add y.s02, x.s03.add y.s03,
   x.s10.add y.s10, x.s11.add y.s11, x.s12.add y.s12, x.s13.add y.s13,
   x.s20.add y.s20, x.s21.add y.s21, x.s22.add y.s22, x.s23.add y.s23⟩

/-- Sum of `UVPoly.absNat` across all 12 `(a, b)` cells. -/
def CellSums.totalAbs (x : CellSums) : UVNat :=
  x.s00.absNat |>.add x.s01.absNat |>.add x.s02.absNat |>.add x.s03.absNat |>.add
  x.s10.absNat |>.add x.s11.absNat |>.add x.s12.absNat |>.add x.s13.absNat |>.add
  x.s20.absNat |>.add x.s21.absNat |>.add x.s22.absNat |>.add x.s23.absNat

/-- Projection selecting cell `(a, b)` from `CellSums`. -/
def CellSums.at (x : CellSums) : ℕ → ℕ → UVPoly
  | 0, 0 => x.s00 | 0, 1 => x.s01 | 0, 2 => x.s02 | 0, 3 => x.s03
  | 1, 0 => x.s10 | 1, 1 => x.s11 | 1, 2 => x.s12 | 1, 3 => x.s13
  | 2, 0 => x.s20 | 2, 1 => x.s21 | 2, 2 => x.s22 | 2, 3 => x.s23
  | _, _ => UVPoly.zero

@[simp]
theorem CellSums.at_zero (a b : ℕ) : CellSums.zero.at a b = UVPoly.zero := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | b <;> rfl

@[simp]
theorem CellSums.at_add (x y : CellSums) (a b : ℕ) :
    (x.add y).at a b = (x.at a b).add (y.at a b) := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | b <;> rfl

/-- Sum of `|(x.at a b).eval u v|` over `(a, b) ∈ range 3 × range 4` is bounded by
`(x.totalAbs.eval u v : ℤ)`. -/
theorem CellSums.sum_abs_le_totalAbs (x : CellSums) (u v : ℕ) :
    ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 4, |(x.at a b).eval u v| ≤
      (x.totalAbs.eval u v : ℤ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, CellSums.at,
    CellSums.totalAbs, UVNat.eval_add, Nat.cast_add]
  have h00 := x.s00.abs_eval_le_absNat u v
  have h01 := x.s01.abs_eval_le_absNat u v
  have h02 := x.s02.abs_eval_le_absNat u v
  have h03 := x.s03.abs_eval_le_absNat u v
  have h10 := x.s10.abs_eval_le_absNat u v
  have h11 := x.s11.abs_eval_le_absNat u v
  have h12 := x.s12.abs_eval_le_absNat u v
  have h13 := x.s13.abs_eval_le_absNat u v
  have h20 := x.s20.abs_eval_le_absNat u v
  have h21 := x.s21.abs_eval_le_absNat u v
  have h22 := x.s22.abs_eval_le_absNat u v
  have h23 := x.s23.abs_eval_le_absNat u v
  linarith

/-! ### 2. Exact Cone Parametrization via `P2` × `P3` Multiplication -/

/-- Bivariate degree-`≤ 2` polynomial in `(u, v)`. -/
structure P2 where
  /-- `u^0 v^0`. -/ c00 : ℤ
  /-- `u^1 v^0`. -/ c10 : ℤ
  /-- `u^2 v^0`. -/ c20 : ℤ
  /-- `u^0 v^1`. -/ c01 : ℤ
  /-- `u^1 v^1`. -/ c11 : ℤ
  /-- `u^0 v^2`. -/ c02 : ℤ

/-- Bivariate degree-`≤ 3` polynomial in `(u, v)`. -/
structure P3 where
  /-- `u^0 v^0`. -/ c00 : ℤ
  /-- `u^1 v^0`. -/ c10 : ℤ
  /-- `u^2 v^0`. -/ c20 : ℤ
  /-- `u^3 v^0`. -/ c30 : ℤ
  /-- `u^0 v^1`. -/ c01 : ℤ
  /-- `u^1 v^1`. -/ c11 : ℤ
  /-- `u^2 v^1`. -/ c21 : ℤ
  /-- `u^0 v^2`. -/ c02 : ℤ
  /-- `u^1 v^2`. -/ c12 : ℤ
  /-- `u^0 v^3`. -/ c03 : ℤ

/-- Evaluation of `P2` at `(u, v) : ℕ × ℕ`. -/
def P2.eval (x : P2) (u v : ℕ) : ℤ :=
  x.c00 + x.c10 * u + x.c20 * u ^ 2 + (x.c01 + x.c11 * u) * v + x.c02 * v ^ 2

/-- Evaluation of `P3` at `(u, v) : ℕ × ℕ`. -/
def P3.eval (y : P3) (u v : ℕ) : ℤ :=
  y.c00 + y.c10 * u + y.c20 * u ^ 2 + y.c30 * u ^ 3 +
  (y.c01 + y.c11 * u + y.c21 * u ^ 2) * v + (y.c02 + y.c12 * u) * v ^ 2 + y.c03 * v ^ 3

/-- Exact product of a `P2` and a `P3` polynomial as a `UVPoly`. -/
def mulP2P3 (x : P2) (y : P3) : UVPoly :=
  ⟨x.c00 * y.c00,
   x.c00 * y.c10 + x.c10 * y.c00,
   x.c00 * y.c20 + x.c10 * y.c10 + x.c20 * y.c00,
   x.c00 * y.c30 + x.c10 * y.c20 + x.c20 * y.c10,
   x.c10 * y.c30 + x.c20 * y.c20,
   x.c20 * y.c30,
   x.c00 * y.c01 + x.c01 * y.c00,
   x.c00 * y.c11 + x.c10 * y.c01 + x.c01 * y.c10 + x.c11 * y.c00,
   x.c00 * y.c21 + x.c10 * y.c11 + x.c20 * y.c01 + x.c01 * y.c20 + x.c11 * y.c10,
   x.c10 * y.c21 + x.c20 * y.c11 + x.c01 * y.c30 + x.c11 * y.c20,
   x.c20 * y.c21 + x.c11 * y.c30,
   x.c00 * y.c02 + x.c01 * y.c01 + x.c02 * y.c00,
   x.c00 * y.c12 + x.c10 * y.c02 + x.c01 * y.c11 + x.c11 * y.c01 + x.c02 * y.c10,
   x.c10 * y.c12 + x.c20 * y.c02 + x.c01 * y.c21 + x.c11 * y.c11 + x.c02 * y.c20,
   x.c20 * y.c12 + x.c11 * y.c21 + x.c02 * y.c30,
   x.c00 * y.c03 + x.c01 * y.c02 + x.c02 * y.c01,
   x.c10 * y.c03 + x.c01 * y.c12 + x.c11 * y.c02 + x.c02 * y.c11,
   x.c20 * y.c03 + x.c11 * y.c12 + x.c02 * y.c21⟩

theorem UVPoly.eval_mulP2P3 (x : P2) (y : P3) (u v : ℕ)
    (hxy : (x.c01 = 0 ∧ x.c11 = 0 ∧ x.c02 = 0) ∨
      (y.c02 = 0 ∧ y.c12 = 0 ∧ y.c03 = 0)) :
    (mulP2P3 x y).eval u v = x.eval u v * y.eval u v := by
  rcases hxy with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    simp only [UVPoly.eval, mulP2P3, P2.eval, P3.eval, h1, h2, h3] <;>
    ring

/-- Polynomial in `P` representing `φ(p^{2-a}) * A_{a,c}` for `0 ≤ a, c ≤ 2`. -/
def pFactorPoly (a c : Fin 3) (P : ℤ) : ℤ :=
  match a, c with
  | 0, 0 => 0
  | 0, 1 => -(P * (P - 1))
  | 0, 2 => P * (P - 1)
  | 1, 0 => -(P * (P - 1))
  | 1, 1 => (P - 1) ^ 2
  | 1, 2 => P - 1
  | 2, 0 => P * (P - 1)
  | 2, 1 => P - 1
  | 2, 2 => 1

/-- Polynomial in `Q` representing `φ(q^{3-b}) * B_{b,f}` for `0 ≤ b, f ≤ 3`. -/
def qFactorPoly (b f : Fin 4) (Q : ℤ) : ℤ :=
  match b, f with
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, 2 => -(Q ^ 2 * (Q - 1))
  | 0, 3 => Q ^ 2 * (Q - 1)
  | 1, 0 => 0
  | 1, 1 => -(Q ^ 2 * (Q - 1))
  | 1, 2 => Q * (Q - 1) ^ 2
  | 1, 3 => Q * (Q - 1)
  | 2, 0 => -(Q ^ 2 * (Q - 1))
  | 2, 1 => Q * (Q - 1) ^ 2
  | 2, 2 => (Q - 1) ^ 2
  | 2, 3 => Q - 1
  | 3, 0 => Q ^ 2 * (Q - 1)
  | 3, 1 => Q * (Q - 1)
  | 3, 2 => Q - 1
  | 3, 3 => 1

theorem pFactorPoly_eq {p : ℕ} (hp : p.Prime) (a c : Fin 3) :
    pFactorPoly a c (p : ℤ) = ((p ^ (2 - a.val)).totient : ℤ) * pRamFactor p a.val c.val := by
  rcases pRamFactor_eval hp with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  have ht2 : ((p ^ 2).totient : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
    rw [Nat.totient_prime_pow_succ hp 1]; push_cast [Nat.cast_sub hp.pos]; ring
  have ht1 : ((p ^ 1).totient : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.totient_prime_pow_succ hp 0]; push_cast [Nat.cast_sub hp.pos]; ring
  have ht0 : ((p ^ 0).totient : ℤ) = 1 := by simp
  fin_cases a <;> fin_cases c <;>
    simp only [pFactorPoly, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, h00, h01, h02,
      h10, h11, h12, h20, h21, h22, ht2, ht1, ht0] <;>
    ring

theorem qFactorPoly_eq {q : ℕ} (hq : q.Prime) (b f : Fin 4) :
    qFactorPoly b f (q : ℤ) = ((q ^ (3 - b.val)).totient : ℤ) * qRamFactor q b.val f.val := by
  rcases qRamFactor_eval hq with
    ⟨⟨h00, h01, h02, h03⟩, ⟨h10, h11, h12, h13⟩, ⟨h20, h21, h22, h23⟩, ⟨h30, h31, h32, h33⟩⟩
  have ht3 : ((q ^ 3).totient : ℤ) = (q : ℤ) ^ 2 * ((q : ℤ) - 1) := by
    rw [Nat.totient_prime_pow_succ hq 2]; push_cast [Nat.cast_sub hq.pos]; ring
  have ht2 : ((q ^ 2).totient : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
    rw [Nat.totient_prime_pow_succ hq 1]; push_cast [Nat.cast_sub hq.pos]; ring
  have ht1 : ((q ^ 1).totient : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.totient_prime_pow_succ hq 0]; push_cast [Nat.cast_sub hq.pos]; ring
  have ht0 : ((q ^ 0).totient : ℤ) = 1 := by simp
  fin_cases b <;> fin_cases f <;>
    simp only [qFactorPoly, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, h00, h01, h02, h03,
      h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, ht3, ht2, ht1, ht0] <;>
    ring

/-- Explicit `P2` coefficients of `pFactorPoly a c` on Cone 1 (`P = 3 + u`) and
Cone 2 (`P = 5 + u + v`). -/
def coneP2 (isCone1 : Bool) (a c : Fin 3) : P2 :=
  if isCone1 then
    match a, c with
    | 0, 1 => ⟨-6, -5, -1, 0, 0, 0⟩
    | 0, 2 => ⟨6, 5, 1, 0, 0, 0⟩
    | 1, 0 => ⟨-6, -5, -1, 0, 0, 0⟩
    | 1, 1 => ⟨4, 4, 1, 0, 0, 0⟩
    | 1, 2 => ⟨2, 1, 0, 0, 0, 0⟩
    | 2, 0 => ⟨6, 5, 1, 0, 0, 0⟩
    | 2, 1 => ⟨2, 1, 0, 0, 0, 0⟩
    | 2, 2 => ⟨1, 0, 0, 0, 0, 0⟩
    | _, _ => ⟨0, 0, 0, 0, 0, 0⟩
  else
    match a, c with
    | 0, 1 => ⟨-20, -9, -1, -9, -2, -1⟩
    | 0, 2 => ⟨20, 9, 1, 9, 2, 1⟩
    | 1, 0 => ⟨-20, -9, -1, -9, -2, -1⟩
    | 1, 1 => ⟨16, 8, 1, 8, 2, 1⟩
    | 1, 2 => ⟨4, 1, 0, 1, 0, 0⟩
    | 2, 0 => ⟨20, 9, 1, 9, 2, 1⟩
    | 2, 1 => ⟨4, 1, 0, 1, 0, 0⟩
    | 2, 2 => ⟨1, 0, 0, 0, 0, 0⟩
    | _, _ => ⟨0, 0, 0, 0, 0, 0⟩

/-- Explicit `P3` coefficients of `qFactorPoly b f` on Cone 1 (`Q = 5 + u + v`) and
Cone 2 (`Q = 3 + u`). -/
def coneQ3 (isCone1 : Bool) (b f : Fin 4) : P3 :=
  if isCone1 then
    match b, f with
    | 0, 2 => ⟨-100, -65, -14, -1, -65, -28, -3, -14, -3, -1⟩
    | 0, 3 => ⟨100, 65, 14, 1, 65, 28, 3, 14, 3, 1⟩
    | 1, 1 => ⟨-100, -65, -14, -1, -65, -28, -3, -14, -3, -1⟩
    | 1, 2 => ⟨80, 56, 13, 1, 56, 26, 3, 13, 3, 1⟩
    | 1, 3 => ⟨20, 9, 1, 0, 9, 2, 0, 1, 0, 0⟩
    | 2, 0 => ⟨-100, -65, -14, -1, -65, -28, -3, -14, -3, -1⟩
    | 2, 1 => ⟨80, 56, 13, 1, 56, 26, 3, 13, 3, 1⟩
    | 2, 2 => ⟨16, 8, 1, 0, 8, 2, 0, 1, 0, 0⟩
    | 2, 3 => ⟨4, 1, 0, 0, 1, 0, 0, 0, 0, 0⟩
    | 3, 0 => ⟨100, 65, 14, 1, 65, 28, 3, 14, 3, 1⟩
    | 3, 1 => ⟨20, 9, 1, 0, 9, 2, 0, 1, 0, 0⟩
    | 3, 2 => ⟨4, 1, 0, 0, 1, 0, 0, 0, 0, 0⟩
    | 3, 3 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | _, _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else
    match b, f with
    | 0, 2 => ⟨-18, -21, -8, -1, 0, 0, 0, 0, 0, 0⟩
    | 0, 3 => ⟨18, 21, 8, 1, 0, 0, 0, 0, 0, 0⟩
    | 1, 1 => ⟨-18, -21, -8, -1, 0, 0, 0, 0, 0, 0⟩
    | 1, 2 => ⟨12, 16, 7, 1, 0, 0, 0, 0, 0, 0⟩
    | 1, 3 => ⟨6, 5, 1, 0, 0, 0, 0, 0, 0, 0⟩
    | 2, 0 => ⟨-18, -21, -8, -1, 0, 0, 0, 0, 0, 0⟩
    | 2, 1 => ⟨12, 16, 7, 1, 0, 0, 0, 0, 0, 0⟩
    | 2, 2 => ⟨4, 4, 1, 0, 0, 0, 0, 0, 0, 0⟩
    | 2, 3 => ⟨2, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | 3, 0 => ⟨18, 21, 8, 1, 0, 0, 0, 0, 0, 0⟩
    | 3, 1 => ⟨6, 5, 1, 0, 0, 0, 0, 0, 0, 0⟩
    | 3, 2 => ⟨2, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | 3, 3 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | _, _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem eval_coneP2 (isCone1 : Bool) (a c : Fin 3) (u v : ℕ) :
    (coneP2 isCone1 a c).eval u v =
      pFactorPoly a c (if isCone1 then 3 + (u : ℤ) else 5 + u + v) := by
  cases isCone1 <;> fin_cases a <;> fin_cases c <;>
    simp [coneP2, pFactorPoly, P2.eval] <;> ring

theorem eval_coneQ3 (isCone1 : Bool) (b f : Fin 4) (u v : ℕ) :
    (coneQ3 isCone1 b f).eval u v =
      qFactorPoly b f (if isCone1 then 5 + (u : ℤ) + v else 3 + u) := by
  cases isCone1 <;> fin_cases b <;> fin_cases f <;>
    simp [coneQ3, qFactorPoly, P3.eval] <;> ring

/-- 12-cell contribution of a single `(c, f)` exponent pair on Cone 1 (`isCone1 = true`) or
Cone 2 (`isCone1 = false`). -/
def itemCell (isCone1 : Bool) (c : Fin 3) (f : Fin 4) : CellSums :=
  let p0 := coneP2 isCone1 0 c
  let p1 := coneP2 isCone1 1 c
  let p2 := coneP2 isCone1 2 c
  let q0 := coneQ3 isCone1 0 f
  let q1 := coneQ3 isCone1 1 f
  let q2 := coneQ3 isCone1 2 f
  let q3 := coneQ3 isCone1 3 f
  ⟨mulP2P3 p0 q0, mulP2P3 p0 q1, mulP2P3 p0 q2, mulP2P3 p0 q3,
   mulP2P3 p1 q0, mulP2P3 p1 q1, mulP2P3 p1 q2, mulP2P3 p1 q3,
   mulP2P3 p2 q0, mulP2P3 p2 q1, mulP2P3 p2 q2, mulP2P3 p2 q3⟩

private lemma coneP2_or_coneQ3_pureU (isCone1 : Bool) (a c : Fin 3) (b f : Fin 4) :
    ((coneP2 isCone1 a c).c01 = 0 ∧ (coneP2 isCone1 a c).c11 = 0 ∧
      (coneP2 isCone1 a c).c02 = 0) ∨
    ((coneQ3 isCone1 b f).c02 = 0 ∧ (coneQ3 isCone1 b f).c12 = 0 ∧
      (coneQ3 isCone1 b f).c03 = 0) := by
  cases isCone1
  · right; fin_cases b <;> fin_cases f <;> decide
  · left; fin_cases a <;> fin_cases c <;> decide

private lemma itemCell_at (isCone1 : Bool) (c : Fin 3) (f : Fin 4) (a : Fin 3) (b : Fin 4) :
    (itemCell isCone1 c f).at a.val b.val = mulP2P3 (coneP2 isCone1 a c) (coneQ3 isCone1 b f) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem eval_at_itemCell (isCone1 : Bool) (c : Fin 3) (f : Fin 4) (a : Fin 3) (b : Fin 4)
    (u v : ℕ) :
    ((itemCell isCone1 c f).at a.val b.val).eval u v =
      pFactorPoly a c (if isCone1 then 3 + (u : ℤ) else 5 + u + v) *
        qFactorPoly b f (if isCone1 then 5 + (u : ℤ) + v else 3 + u) := by
  rw [itemCell_at, UVPoly.eval_mulP2P3 _ _ _ _ (coneP2_or_coneQ3_pureU isCone1 a c b f),
    eval_coneP2, eval_coneQ3]

/-! ### 3. Bitmask Bijection for Proper-Divisor Subsets -/

/-- Canonical 11-element indexing of `properExpPairs`. -/
def expPairArr : Fin 11 → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (0, 3)
  | 4 => (1, 0)
  | 5 => (1, 1)
  | 6 => (1, 2)
  | 7 => (1, 3)
  | 8 => (2, 0)
  | 9 => (2, 1)
  | 10 => (2, 2)

/-- The bitmask (`1445`) corresponding to `dStarExpPairs`. -/
def dStarMask : ℕ := 1445

/-- The subset of `properExpPairs` encoded by bitmask `m : ℕ`. -/
def maskToFinset (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun i : Fin 11 ↦ m.testBit i.val).image expPairArr

/-- Definitional expansion of `maskToFinset`. -/
theorem maskToFinset_def (m : ℕ) :
    maskToFinset m = (Finset.univ.filter fun i : Fin 11 ↦ m.testBit i.val).image expPairArr :=
  rfl

theorem expPairArr_injective : Function.Injective expPairArr := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [expPairArr] at hij ⊢

theorem expPairArr_mem_properExpPairs (i : Fin 11) : expPairArr i ∈ properExpPairs := by
  fin_cases i <;> decide

theorem mem_properExpPairs_exists_fin (x : ℕ × ℕ) (hx : x ∈ properExpPairs) :
    ∃ i : Fin 11, expPairArr i = x := by
  have hx' : x ∈ (List.ofFn expPairArr).toFinset := by
    have heq : (List.ofFn expPairArr).toFinset = properExpPairs := by decide
    rw [heq]; exact hx
  rw [List.mem_toFinset, List.mem_ofFn] at hx'
  exact hx'

theorem maskToFinset_dStarMask : maskToFinset dStarMask = dStarExpPairs := by decide

theorem maskToFinset_zero : maskToFinset 0 = ∅ := by decide

private def listToMask : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * listToMask bs

private lemma listToMask_lt (bs : List Bool) : listToMask bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [listToMask, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma testBit_listToMask (bs : List Bool) (k : ℕ) :
    (listToMask bs).testBit k = bs[k]?.getD false := by
  induction bs generalizing k with
  | nil => simp [listToMask]
  | cons b bs ih =>
    cases k with
    | zero =>
      cases b <;> simp [listToMask, Nat.testBit_zero]
    | succ k =>
      have hsucc : (listToMask (b :: bs)).testBit (k + 1) = (listToMask bs).testBit k := by
        rw [Nat.testBit_succ]
        congr 1
        cases b
        · simp [listToMask]
        · simp [listToMask, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      rw [hsucc, ih]
      rfl

/-- Every nonempty subset `S ⊆ properExpPairs` with `S ≠ dStarExpPairs` is `maskToFinset m`
for a bitmask `m < 2048` with `m ≠ 0` and `m ≠ dStarMask`. -/
theorem exists_mask_of_subset {S : Finset (ℕ × ℕ)} (hS : S ⊆ properExpPairs)
    (hSne : S.Nonempty) (hSnd : S ≠ dStarExpPairs) :
    ∃ m : ℕ, m < 2048 ∧ m ≠ 0 ∧ m ≠ dStarMask ∧ maskToFinset m = S := by
  let bs : List Bool := List.ofFn fun i : Fin 11 ↦ decide (expPairArr i ∈ S)
  let m : ℕ := listToMask bs
  have hm_lt : m < 2048 := by
    simpa [m, bs, List.length_ofFn] using listToMask_lt bs
  have htest (i : Fin 11) : m.testBit i.val = decide (expPairArr i ∈ S) := by
    rw [testBit_listToMask]
    fin_cases i <;> rfl
  have heq : maskToFinset m = S := by
    ext x
    simp only [maskToFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, htest, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := mem_properExpPairs_exists_fin x (hS hx)
      exact ⟨i, hx, rfl⟩
  refine ⟨m, hm_lt, ?_, ?_, heq⟩
  · intro hm0
    rw [hm0, maskToFinset_zero] at heq
    exact hSne.ne_empty heq.symm
  · intro hmd
    rw [hmd, maskToFinset_dStarMask] at heq
    exact hSnd heq.symm

/-! ### 4. Cone Closed-Form Polynomials and Tree Certificate Infrastructure -/

/-- The `p`-exponent (`Fin 3`) of the `i`-th proper divisor exponent pair. -/
def expPairC : Fin 11 → Fin 3
  | 0 | 1 | 2 | 3 => 0
  | 4 | 5 | 6 | 7 => 1
  | 8 | 9 | 10 => 2

/-- The `q`-exponent (`Fin 4`) of the `i`-th proper divisor exponent pair. -/
def expPairF : Fin 11 → Fin 4
  | 0 | 4 | 8 => 0
  | 1 | 5 | 9 => 1
  | 2 | 6 | 10 => 2
  | 3 | 7 => 3

theorem expPairArr_eq_cf (i : Fin 11) :
    expPairArr i = ((expPairC i).val, (expPairF i).val) := by
  fin_cases i <;> rfl

/-- Closed-form energy `closedFormEnergy (3 + u) (5 + u + v)` on Cone 1 (`p < q`) as a `UVNat`. -/
def eStarCone1Nat : UVNat :=
  ⟨8200, 12596, 7588, 2230, 320, 18,
   5500, 7228, 3482, 720, 54,
   1230, 1344, 480, 54,
   92, 80, 18⟩

/-- Closed-form energy `closedFormEnergy (5 + u + v) (3 + u)` on Cone 2 (`q < p`) as a `UVNat`. -/
def eStarCone2Nat : UVNat :=
  ⟨4832, 8156, 5408, 1766, 284, 18,
   2256, 3292, 1768, 416, 36,
   266, 326, 132, 18,
   0, 0, 0⟩

theorem eStarCone1Nat_eval (u v : ℕ) :
    (eStarCone1Nat.eval u v : ℤ) = closedFormEnergy (3 + u) (5 + u + v) := by
  simp only [eStarCone1Nat, UVNat.eval, closedFormEnergy_def]
  push_cast
  ring

theorem eStarCone2Nat_eval (u v : ℕ) :
    (eStarCone2Nat.eval u v : ℤ) = closedFormEnergy (5 + u + v) (3 + u) := by
  simp only [eStarCone2Nat, UVNat.eval, closedFormEnergy_def]
  push_cast
  ring

/-- Binary-tree accumulator checking `acc.totalAbs.strictLt eStar` at every nonzero bitmask
`m < 2^k` other than `dStarMask`. -/
def checkTreeAcc (items : ℕ → CellSums) (eStar : UVNat) : ℕ → ℕ → CellSums → Bool
  | 0, m, acc =>
    if m == 0 || m == dStarMask then true
    else acc.totalAbs.strictLt eStar
  | k + 1, m, acc =>
    checkTreeAcc items eStar k m acc &&
      checkTreeAcc items eStar k (m + 2 ^ k) (acc.add (items k))

theorem checkTreeAcc_of_both {items : ℕ → CellSums} {eStar : UVNat} {k m mR : ℕ}
    {acc accR : CellSums} (hm : m + 2 ^ k = mR) (hacc : acc.add (items k) = accR)
    (hL : checkTreeAcc items eStar k m acc = true)
    (hR : checkTreeAcc items eStar k mR accR = true) :
    checkTreeAcc items eStar (k + 1) m acc = true := by
  subst hm
  subst hacc
  simp [checkTreeAcc, hL, hR]

/-- Leaf accumulator obtained by descending the depth-`k` binary tree along bitmask `r`. -/
def leafAcc (items : ℕ → CellSums) : ℕ → ℕ → CellSums → CellSums
  | 0, _, acc => acc
  | k + 1, r, acc =>
    if r < 2 ^ k then leafAcc items k r acc
    else leafAcc items k (r - 2 ^ k) (acc.add (items k))

private lemma testBit_eq_decide_div_pow (n k : ℕ) :
    n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, Nat.div_one]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h]
  | succ k ih =>
    rw [Nat.testBit_succ, ih, Nat.div_div_eq_div_mul, ← pow_succ']

private lemma testBit_add_two_pow_self {r' k : ℕ} (hr' : r' < 2 ^ k) :
    (r' + 2 ^ k).testBit k = true := by
  rw [testBit_eq_decide_div_pow, Nat.add_div_right _ (pow_pos (by decide) k),
    Nat.div_eq_of_lt hr', zero_add]
  decide

private lemma testBit_add_two_pow_lt {r' k i : ℕ} (hi : i < k) :
    (r' + 2 ^ k).testBit i = r'.testBit i := by
  rw [testBit_eq_decide_div_pow, testBit_eq_decide_div_pow]
  have hdiv : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel hi.le]
  have hpos : 0 < 2 ^ i := pow_pos (by decide) i
  have heven : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
  rcases heven with ⟨t, ht⟩
  rw [hdiv, ht, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_left]

private lemma checkTreeAcc_sound_aux (items : ℕ → CellSums) (eStar : UVNat) :
    ∀ k m₀ r : ℕ, ∀ acc : CellSums,
      r < 2 ^ k → m₀ + r ≠ 0 → m₀ + r ≠ dStarMask →
      checkTreeAcc items eStar k m₀ acc = true →
      (leafAcc items k r acc).totalAbs.strictLt eStar = true := by
  intro k
  induction k with
  | zero =>
    intro m₀ r acc hr hm0 hmd hchk
    have hr0 : r = 0 := Nat.lt_one_iff.mp hr
    subst hr0
    simp only [Nat.add_zero] at hm0 hmd
    simp only [checkTreeAcc, Bool.or_eq_true, beq_iff_eq] at hchk
    split_ifs at hchk with hbad
    · exact absurd hbad (not_or.mpr ⟨hm0, hmd⟩)
    · exact hchk
  | succ k ih =>
    intro m₀ r acc hr hm0 hmd hchk
    simp only [checkTreeAcc, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hL, hR⟩
    by_cases hrlt : r < 2 ^ k
    · simp only [leafAcc, hrlt, ↓reduceIte]
      exact ih m₀ r acc hrlt hm0 hmd hL
    · have hrge : 2 ^ k ≤ r := Nat.le_of_not_lt hrlt
      have hr'lt : r - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hr; omega
      have hadd : m₀ + 2 ^ k + (r - 2 ^ k) = m₀ + r := by omega
      simp only [leafAcc, hrlt, ↓reduceIte]
      exact ih (m₀ + 2 ^ k) (r - 2 ^ k) (acc.add (items k)) hr'lt
        (hadd.symm ▸ hm0) (hadd.symm ▸ hmd) hR

/-- If `checkTreeAcc items eStar 11 0 CellSums.zero = true`, then every nonzero `m < 2048`
different from `dStarMask` satisfies
`(leafAcc items 11 m CellSums.zero).totalAbs.strictLt eStar = true`. -/
theorem checkTreeAcc_sound {items : ℕ → CellSums} {eStar : UVNat}
    (hchk : checkTreeAcc items eStar 11 0 CellSums.zero = true)
    {m : ℕ} (hm_lt : m < 2048) (hm0 : m ≠ 0) (hmd : m ≠ dStarMask) :
    (leafAcc items 11 m CellSums.zero).totalAbs.strictLt eStar = true :=
  checkTreeAcc_sound_aux items eStar 11 0 m CellSums.zero hm_lt
    (by simpa using hm0) (by simpa using hmd) hchk

private lemma eval_at_leafAcc_aux (items : ℕ → CellSums) (a b u v : ℕ) :
    ∀ k r : ℕ, ∀ acc : CellSums, r < 2 ^ k →
      ((leafAcc items k r acc).at a b).eval u v =
        (acc.at a b).eval u v +
          ∑ i ∈ (Finset.range k).filter (fun i ↦ r.testBit i),
            ((items i).at a b).eval u v := by
  intro k
  induction k with
  | zero =>
    intro r acc _
    simp [leafAcc]
  | succ k ih =>
    intro r acc hr
    rw [leafAcc]
    split_ifs with hrlt
    · have hbit : r.testBit k = false := by
        rw [testBit_eq_decide_div_pow, Nat.div_eq_of_lt hrlt]; decide
      rw [ih r acc hrlt, Finset.sum_filter (s := Finset.range (k + 1)),
        Finset.sum_range_succ, hbit, ← Finset.sum_filter]
      simp
    · have hrge : 2 ^ k ≤ r := Nat.le_of_not_lt hrlt
      have hr'lt : r - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hr; omega
      have hreq : r = (r - 2 ^ k) + 2 ^ k := (Nat.sub_add_cancel hrge).symm
      have hbit : r.testBit k = true := hreq ▸ testBit_add_two_pow_self hr'lt
      have hfilt : (Finset.range k).filter (fun i ↦ (r - 2 ^ k).testBit i) =
          (Finset.range k).filter (fun i ↦ r.testBit i) := by
        refine Finset.filter_congr fun i hi ↦ ?_
        rw [← testBit_add_two_pow_lt (r' := r - 2 ^ k) (Finset.mem_range.mp hi),
          Nat.sub_add_cancel hrge]
      rw [ih (r - 2 ^ k) (acc.add (items k)) hr'lt, CellSums.at_add, UVPoly.eval_add,
        hfilt, Finset.sum_filter (s := Finset.range (k + 1)), Finset.sum_range_succ, hbit]
      simp only [↓reduceIte, ← Finset.sum_filter]
      ring

/-- Evaluation of cell `(a, b)` of `leafAcc items 11 m CellSums.zero` matches the `Fin 11`
filtered sum. -/
theorem eval_at_leafAcc (items : ℕ → CellSums) {m : ℕ} (hm : m < 2048) (a b u v : ℕ) :
    ((leafAcc items 11 m CellSums.zero).at a b).eval u v =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 11 ↦ m.testBit i.val),
        ((items i.val).at a b).eval u v := by
  rw [eval_at_leafAcc_aux items a b u v 11 m CellSums.zero hm, CellSums.at_zero,
    UVPoly.eval_zero, zero_add, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range,
    ← Finset.sum_filter]

end Papers.arxiv_2604_09491
