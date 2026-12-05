module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Liu, "Two Legendre-symbol determinants
   of Sun and Bernoulli numbers", arXiv:2609.23684, https://arxiv.org/abs/2609.23684. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23684.BernoulliMatrixCongruence
public import Papers.arxiv_2609_23684.ScalingFactor
public import Papers.arxiv_2609_23684.SymmetricDeterminant

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Congruences Modulo $p$ for Sun's Legendre-Symbol Determinants $D_p^{\pm}$

This module completes the formalization, under standard Lean axioms, of the explicit congruences
modulo an odd prime $p$ for Zhi-Wei Sun's Legendre-symbol determinants
$$D_p^{\pm} := \det\!\left[(i \pm j)\left(\frac{i \pm j}{p}\right)\right]_{1 \le i, j \le (p-1)/2}$$
in terms of classical Bernoulli numbers $B_m$ and the class number $h(-p)$ of the imaginary
quadratic field $\mathbb{Q}(\sqrt{-p})$.

Combining Euler's criterion with the symmetric determinantal reduction (`det_add_pow_succ`,
`det_add_pow_sub_succ`) and the Mordell--Dirichlet scaling-factor congruence
(`scalingFactor_modEq_epsilonSign`) reduces $D_p^{\pm} \pmod{p}$ for every prime $p > 3$ to the
$2 \times 2$ unsigned Stirling determinants $\det A_p^{\pm}$. Substituting the generating-series
congruences for $A_p^{\pm}$ (`stirlingMatrixPlus_qModEq`, `stirlingMatrixMinus_qModEq`), the
vanishing of odd Bernoulli numbers $B_m$ for $m > 1$, the half-evaluation identity
$B_m(1/2) = (2^{1-m} - 1) B_m$, and the quadratic character of $2$ modulo $p$ yields all seven
residue-class formulas modulo $8$ for primes $p > 5$, together with the unified piecewise statements
in $\mathbb{Q}$ (`Rat.QModEq p`) and in $\mathrm{ZMod}\, p$, the divisibility consequence when
$p \equiv 1 \pmod{4}$ and $p \mid B_{(p-1)/2}$, concrete intended-domain benchmarks across all four
odd residue classes modulo $8$ ($p = 7, 11, 13, 17$), and the sharpness of the hypothesis $5 < p$
at $p = 5$.

## Main declarations

* `Papers.arxiv_2609_23684.sunMatrixPlus`, `Papers.arxiv_2609_23684.sunDetPlus`,
  `Papers.arxiv_2609_23684.sunMatrixMinus`, `Papers.arxiv_2609_23684.sunDetMinus`,
  `Papers.arxiv_2609_23684.sunDetPlus_eq_det_icc`,
  `Papers.arxiv_2609_23684.sunDetMinus_eq_det_icc`: Sun's matrices and determinants $D_p^{\pm}$
  on `Fin ((p - 1) / 2)` and their reindexing equivalence with `Finset.Icc 1 ((p - 1) / 2)`.
* `Papers.arxiv_2609_23684.sunDetPlus_qModEq_stirling`,
  `Papers.arxiv_2609_23684.sunDetMinus_qModEq_stirling`,
  `Papers.arxiv_2609_23684.sunDetPlus_cast_zmod_eq_stirling`,
  `Papers.arxiv_2609_23684.sunDetMinus_cast_zmod_eq_stirling`: reduction of $D_p^{\pm} \pmod{p}$
  to the $2 \times 2$ unsigned Stirling determinants $\det A_p^{\pm}$ for primes $p > 3$.
* `Papers.arxiv_2609_23684.sunDetPlus_qModEq_of_mod_eight_eq_one`,
  `Papers.arxiv_2609_23684.sunDetPlus_qModEq_of_mod_eight_eq_five`,
  `Papers.arxiv_2609_23684.sunDetPlus_qModEq_of_mod_four_eq_three`,
  `Papers.arxiv_2609_23684.sunDetMinus_qModEq_of_mod_eight_eq_one`,
  `Papers.arxiv_2609_23684.sunDetMinus_qModEq_of_mod_eight_eq_three`,
  `Papers.arxiv_2609_23684.sunDetMinus_qModEq_of_mod_eight_eq_five`,
  `Papers.arxiv_2609_23684.sunDetMinus_qModEq_of_mod_eight_eq_seven`: individual residue-class
  congruences for $D_p^+$ and $D_p^-$ modulo $p$ for primes $p > 5$.
* `Papers.arxiv_2609_23684.sunDetPlus_qModEq`,
  `Papers.arxiv_2609_23684.sunDetMinus_qModEq`,
  `Papers.arxiv_2609_23684.sunDetPlus_cast_zmod`,
  `Papers.arxiv_2609_23684.sunDetMinus_cast_zmod`: unified congruences for $D_p^{\pm}$ modulo $p$
  in `Rat.QModEq p` and `ZMod p` for primes $p > 5$.
* `Papers.arxiv_2609_23684.dvd_sunDetPlus_and_sunDetMinus_of_qModEq_bernoulli_zero`: simultaneous
  divisibility $p \mid D_p^+$ and $p \mid D_p^-$ for primes $p > 5$ with $p \equiv 1 \pmod{4}$ and
  $B_{(p-1)/2} \equiv 0 \pmod{p}$.
* `Papers.arxiv_2609_23684.sunDet_seven_benchmark`,
  `Papers.arxiv_2609_23684.sunDet_eleven_benchmark`,
  `Papers.arxiv_2609_23684.sunDet_thirteen_benchmark`,
  `Papers.arxiv_2609_23684.sunDet_seventeen_benchmark`,
  `Papers.arxiv_2609_23684.sunDet_five_values`,
  `Papers.arxiv_2609_23684.not_sunDetPlus_qModEq_five`,
  `Papers.arxiv_2609_23684.sunDetMinus_qModEq_five`: concrete intended-domain evaluations across
  all odd residue classes modulo $8$ and boundary behavior / sharpness of $5 < p$ at $p = 5$.

## Source correspondence

* `article.tex`, Section 1 (lines 59--110):
  - Definitions of $D_p^{\pm}$ (lines 60--62) -> `sunMatrixPlus`, `sunDetPlus`, `sunMatrixMinus`,
    `sunDetMinus`, `sunDetPlus_eq_det_icc`, `sunDetMinus_eq_det_icc`.
  - `\label{thm:Dp}` (lines 67--100) -> `sunDetPlus_qModEq_of_mod_eight_eq_one`,
    `sunDetPlus_qModEq_of_mod_eight_eq_five`, `sunDetPlus_qModEq_of_mod_four_eq_three`,
    `sunDetMinus_qModEq_of_mod_eight_eq_one`, `sunDetMinus_qModEq_of_mod_eight_eq_three`,
    `sunDetMinus_qModEq_of_mod_eight_eq_five`, `sunDetMinus_qModEq_of_mod_eight_eq_seven`,
    `sunDetPlus_qModEq`, `sunDetMinus_qModEq`, `sunDetPlus_cast_zmod`, `sunDetMinus_cast_zmod`.
  - Ankeny--Artin--Chowla / Sun divisibility consequence for $p \equiv 1 \pmod{4}$ (lines 102--110)
    -> `dvd_sunDetPlus_and_sunDetMinus_of_qModEq_bernoulli_zero`.
* `article.tex`, `\label{cor:sun-det-stirling}` (lines 424--508) ->
  `sunDetPlus_qModEq_stirling`, `sunDetMinus_qModEq_stirling`,
  `sunDetPlus_cast_zmod_eq_stirling`, `sunDetMinus_cast_zmod_eq_stirling`.
* `article.tex`, Section 4 (lines 850--896) -> Bernoulli-number and
  $B_m(1/2)$ determinant evaluations modulo $p$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23684

/-! ### 1. Sun's Legendre-Symbol Matrices and Determinants $D_p^{\pm}$ -/

/-- Sun's $(p - 1) / 2 \times (p - 1) / 2$ additive Legendre-symbol matrix with entries
$(i + 1 + (j + 1)) \left(\frac{i + 1 + (j + 1)}{p}\right)$ for `i, j : Fin ((p - 1) / 2)`. -/
def sunMatrixPlus (p : ℕ) [Fact p.Prime] :
    Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
  Matrix.of fun i j ↦
    (((i : ℕ) + 1 + ((j : ℕ) + 1) : ℤ) *
      legendreSym p ((i : ℕ) + 1 + ((j : ℕ) + 1) : ℤ))

/-- Definitional unfolding of `sunMatrixPlus`. -/
theorem sunMatrixPlus_def (p : ℕ) [Fact p.Prime] :
    sunMatrixPlus p =
      Matrix.of fun (i j : Fin ((p - 1) / 2)) ↦
        (((i : ℕ) + 1 + ((j : ℕ) + 1) : ℤ) *
          legendreSym p ((i : ℕ) + 1 + ((j : ℕ) + 1) : ℤ)) := by
  rfl

/-- Entry formula for `sunMatrixPlus`. -/
@[simp, grind =]
theorem sunMatrixPlus_apply (p : ℕ) [Fact p.Prime] (i j : Fin ((p - 1) / 2)) :
    sunMatrixPlus p i j =
      (((i : ℕ) + 1 + ((j : ℕ) + 1) : ℤ) *
        legendreSym p ((i : ℕ) + 1 + ((j : ℕ) + 1) : ℤ)) := by
  rfl

/-- Sun's additive Legendre-symbol determinant
$D_p^+ = \det\bigl[(i + j)\left(\frac{i + j}{p}\right)\bigr]_{1 \le i, j \le (p - 1) / 2}$. -/
def sunDetPlus (p : ℕ) [Fact p.Prime] : ℤ :=
  (sunMatrixPlus p).det

/-- Definitional unfolding of `sunDetPlus`. -/
theorem sunDetPlus_def (p : ℕ) [Fact p.Prime] :
    sunDetPlus p = (sunMatrixPlus p).det := by
  rfl

/-- Sun's $(p - 1) / 2 \times (p - 1) / 2$ subtractive Legendre-symbol matrix with entries
$((i + 1) - (j + 1)) \left(\frac{(i + 1) - (j + 1)}{p}\right)$ for `i, j : Fin ((p - 1) / 2)`. -/
def sunMatrixMinus (p : ℕ) [Fact p.Prime] :
    Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
  Matrix.of fun i j ↦
    ((((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) *
      legendreSym p (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)))

/-- Definitional unfolding of `sunMatrixMinus`. -/
theorem sunMatrixMinus_def (p : ℕ) [Fact p.Prime] :
    sunMatrixMinus p =
      Matrix.of fun (i j : Fin ((p - 1) / 2)) ↦
        ((((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) *
          legendreSym p (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ))) := by
  rfl

/-- Entry formula for `sunMatrixMinus`. -/
@[simp, grind =]
theorem sunMatrixMinus_apply (p : ℕ) [Fact p.Prime] (i j : Fin ((p - 1) / 2)) :
    sunMatrixMinus p i j =
      ((((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) *
        legendreSym p (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ))) := by
  rfl

/-- Sun's subtractive Legendre-symbol determinant
$D_p^- = \det\bigl[(i - j)\left(\frac{i - j}{p}\right)\bigr]_{1 \le i, j \le (p - 1) / 2}$. -/
def sunDetMinus (p : ℕ) [Fact p.Prime] : ℤ :=
  (sunMatrixMinus p).det

/-- Definitional unfolding of `sunDetMinus`. -/
theorem sunDetMinus_def (p : ℕ) [Fact p.Prime] :
    sunDetMinus p = (sunMatrixMinus p).det := by
  rfl

/-- Order-preserving bijection shifting `0`-based `Fin n` indices to $1$-based `Finset.Icc 1 n`
indices. -/
private def finEquivIccOne (n : ℕ) : Fin n ≃ Finset.Icc 1 n where
  toFun k := ⟨(k : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨x.1 - 1, by have := Finset.mem_Icc.mp x.2; omega⟩
  left_inv k := by ext; simp
  right_inv x := by
    ext
    have := Finset.mem_Icc.mp x.2
    dsimp only
    omega

/-- Reindexing equivalence identifying `sunDetPlus p` with the $1$-indexed determinant on
`Finset.Icc 1 ((p - 1) / 2)`. -/
theorem sunDetPlus_eq_det_icc (p : ℕ) [Fact p.Prime] :
    sunDetPlus p =
      (Matrix.of fun (i j : Finset.Icc 1 ((p - 1) / 2)) ↦
        ((i.1 : ℤ) + (j.1 : ℤ)) * legendreSym p ((i.1 : ℤ) + (j.1 : ℤ))).det := by
  let M : Matrix (Finset.Icc 1 ((p - 1) / 2)) (Finset.Icc 1 ((p - 1) / 2)) ℤ :=
    Matrix.of fun i j ↦ ((i.1 : ℤ) + (j.1 : ℤ)) * legendreSym p ((i.1 : ℤ) + (j.1 : ℤ))
  have hsub : sunMatrixPlus p = M.submatrix (finEquivIccOne ((p - 1) / 2))
      (finEquivIccOne ((p - 1) / 2)) := by
    ext i j
    simp [M, finEquivIccOne, add_assoc]
  rw [sunDetPlus_def, hsub, Matrix.det_submatrix_equiv_self]

/-- Reindexing equivalence identifying `sunDetMinus p` with the $1$-indexed determinant on
`Finset.Icc 1 ((p - 1) / 2)`. -/
theorem sunDetMinus_eq_det_icc (p : ℕ) [Fact p.Prime] :
    sunDetMinus p =
      (Matrix.of fun (i j : Finset.Icc 1 ((p - 1) / 2)) ↦
        ((i.1 : ℤ) - (j.1 : ℤ)) * legendreSym p ((i.1 : ℤ) - (j.1 : ℤ))).det := by
  let M : Matrix (Finset.Icc 1 ((p - 1) / 2)) (Finset.Icc 1 ((p - 1) / 2)) ℤ :=
    Matrix.of fun i j ↦ ((i.1 : ℤ) - (j.1 : ℤ)) * legendreSym p ((i.1 : ℤ) - (j.1 : ℤ))
  have hsub : sunMatrixMinus p = M.submatrix (finEquivIccOne ((p - 1) / 2))
      (finEquivIccOne ((p - 1) / 2)) := by
    ext i j
    simp [M, finEquivIccOne]
  rw [sunDetMinus_def, hsub, Matrix.det_submatrix_equiv_self]

/-! ### 2. `ZMod p` Projection Helpers for $p$-Integral Rationals -/

private lemma ratCast_zmod_eq_zmodOf {p : ℕ} [Fact p.Prime] (x : ℚ) :
    (x : ZMod p) = Rat.zmodOf p x := by
  rw [Rat.cast_def, div_eq_mul_inv, Rat.zmodOf_def]

private lemma qModEq_iff_ratCast_zmod_eq {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : Rat.IsModIntegral p x) (hy : Rat.IsModIntegral p y) :
    Rat.QModEq p x y ↔ (x : ZMod p) = (y : ZMod p) := by
  rw [ratCast_zmod_eq_zmodOf, ratCast_zmod_eq_zmodOf, Rat.qModEq_iff_zmodOf_eq hx hy]

private lemma den_cast_zmod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : Rat.IsModIntegral p x) : (x.den : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  exact (Fact.out : p.Prime).not_dvd_one
    (hx.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl p))

private lemma ratCast_zmod_mul_den {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : Rat.IsModIntegral p x) : (x : ZMod p) * (x.den : ZMod p) = (x.num : ZMod p) := by
  rw [Rat.cast_def, div_mul_cancel₀ _ (den_cast_zmod_ne_zero hx)]

private lemma ratCast_zmod_add {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : Rat.IsModIntegral p x) (hy : Rat.IsModIntegral p y) :
    ((x + y : ℚ) : ZMod p) = (x : ZMod p) + (y : ZMod p) := by
  set z := x + y
  have hz : Rat.IsModIntegral p z := hx.add hy
  have hQ : (z.num : ℚ) * (x.den : ℚ) * (y.den : ℚ) =
      ((x.num : ℚ) * (y.den : ℚ) + (y.num : ℚ) * (x.den : ℚ)) * (z.den : ℚ) := by
    have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
    have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
    have hz0 : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_ne_zero
    have hsum : (z.num : ℚ) / (z.den : ℚ) =
        (x.num : ℚ) / (x.den : ℚ) + (y.num : ℚ) / (y.den : ℚ) := by
      simp only [Rat.num_div_den, z]
    rw [div_add_div _ _ hx0 hy0, div_eq_div_iff hz0 (mul_ne_zero hx0 hy0)] at hsum
    linarith
  have hZ : z.num * (x.den : ℤ) * (y.den : ℤ) =
      (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * (z.den : ℤ) := by exact_mod_cast hQ
  have hM := congrArg (Int.cast : ℤ → ZMod p) hZ
  push_cast at hM
  rw [← ratCast_zmod_mul_den hz, ← ratCast_zmod_mul_den hx, ← ratCast_zmod_mul_den hy] at hM
  have hden : (x.den : ZMod p) * (y.den : ZMod p) * (z.den : ZMod p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (den_cast_zmod_ne_zero hx) (den_cast_zmod_ne_zero hy))
      (den_cast_zmod_ne_zero hz)
  apply mul_right_cancel₀ hden
  linear_combination hM

private lemma ratCast_zmod_neg {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : Rat.IsModIntegral p x) : ((-x : ℚ) : ZMod p) = -(x : ZMod p) := by
  have h0 : (((-x) + x : ℚ) : ZMod p) = 0 := by simp
  rw [ratCast_zmod_add hx.neg hx] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma ratCast_zmod_sub {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : Rat.IsModIntegral p x) (hy : Rat.IsModIntegral p y) :
    ((x - y : ℚ) : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
  rw [sub_eq_add_neg, ratCast_zmod_add hx hy.neg, ratCast_zmod_neg hy, sub_eq_add_neg]

private lemma ratCast_zmod_mul {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : Rat.IsModIntegral p x) (hy : Rat.IsModIntegral p y) :
    ((x * y : ℚ) : ZMod p) = (x : ZMod p) * (y : ZMod p) := by
  set z := x * y
  have hz : Rat.IsModIntegral p z := hx.mul hy
  have hQ : (z.num : ℚ) * (x.den : ℚ) * (y.den : ℚ) =
      (x.num : ℚ) * (y.num : ℚ) * (z.den : ℚ) := by
    have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
    have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
    have hz0 : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_ne_zero
    have hprod : (z.num : ℚ) / (z.den : ℚ) =
        ((x.num : ℚ) * (y.num : ℚ)) / ((x.den : ℚ) * (y.den : ℚ)) := by
      rw [← div_mul_div_comm]
      simp only [Rat.num_div_den, z]
    have hcross := (div_eq_div_iff hz0 (mul_ne_zero hx0 hy0)).mp hprod
    linarith
  have hZ : z.num * (x.den : ℤ) * (y.den : ℤ) =
      x.num * y.num * (z.den : ℤ) := by exact_mod_cast hQ
  have hM := congrArg (Int.cast : ℤ → ZMod p) hZ
  push_cast at hM
  rw [← ratCast_zmod_mul_den hz, ← ratCast_zmod_mul_den hx, ← ratCast_zmod_mul_den hy] at hM
  have hden : (x.den : ZMod p) * (y.den : ZMod p) * (z.den : ZMod p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (den_cast_zmod_ne_zero hx) (den_cast_zmod_ne_zero hy))
      (den_cast_zmod_ne_zero hz)
  apply mul_right_cancel₀ hden
  linear_combination hM

private lemma isModIntegral_neg_one (p : ℕ) : Rat.IsModIntegral p (-1 : ℚ) :=
  (Rat.isModIntegral_one p).neg

private lemma ratCast_zmod_neg_one {p : ℕ} [Fact p.Prime] :
    ((-1 : ℚ) : ZMod p) = (-1 : ZMod p) := by
  simp [ratCast_zmod_neg (p := p) (Rat.isModIntegral_one p)]

private lemma ratCast_zmod_pow {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : Rat.IsModIntegral p x) (k : ℕ) :
    ((x ^ k : ℚ) : ZMod p) = (x : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ratCast_zmod_mul (hx.pow k) hx, ih]

private lemma ratCast_zmod_div_natCast {p : ℕ} [Fact p.Prime] (a : ℕ) {b : ℕ}
    (hb0 : b ≠ 0) (hb : b.Coprime p) :
    (((a : ℚ) / (b : ℚ) : ℚ) : ZMod p) = (a : ZMod p) / (b : ZMod p) := by
  have hdiv_int : Rat.IsModIntegral p ((a : ℚ) / (b : ℚ)) :=
    (Rat.isModIntegral_natCast p a).div_natCast hb0 hb
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hbZ : (b : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact (Fact.out : p.Prime).not_dvd_one (hb.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl p))
  have hmul : (((a : ℚ) / (b : ℚ)) * (b : ℚ) : ℚ) = (a : ℚ) := div_mul_cancel₀ _ hbQ
  have hcast := congrArg (Rat.cast : ℚ → ZMod p) hmul
  rw [ratCast_zmod_mul hdiv_int (Rat.isModIntegral_natCast p b), Rat.cast_natCast,
    Rat.cast_natCast] at hcast
  exact (eq_div_iff hbZ).mpr hcast

/-! ### 3. Reduction of $D_p^{\pm} \pmod{p}$ to Unsigned Stirling Determinants -/

private lemma mul_legendreSym_cast_zmod {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) :
    (((a * legendreSym p a : ℤ) : ZMod p)) = (a : ZMod p) ^ ((p - 1) / 2 + 1) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hn : p / 2 = (p - 1) / 2 := by obtain ⟨k, hk⟩ := hp_odd; omega
  rw [Int.cast_mul, legendreSym.eq_pow, hn, ← pow_succ']

private lemma cMatrix_succ_eq_stirlingMatrixPlus (p : ℕ) :
    cMatrix (fun k : Fin ((p - 1) / 2) ↦ ((k : ℕ) + 1 : ℚ))
        (fun k : Fin ((p - 1) / 2) ↦ ((k : ℕ) + 1 : ℚ)) =
      stirlingMatrixPlus p := by
  set n := (p - 1) / 2
  ext i j
  rw [cMatrix_succ_apply, stirlingMatrixPlus_apply]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrlt : r < n + 2 := Finset.mem_range.mp hr
  have hjlt : (j : ℕ) < 2 := j.isLt
  have h1 : (n : ℤ) - (r : ℤ) + (i : ℤ) + 1 = ((n + 1 + (i : ℕ) - r : ℕ) : ℤ) := by omega
  have h2 : (r : ℤ) - (j : ℤ) + 1 = ((r + 1 - (j : ℕ) : ℕ) : ℤ) := by omega
  rw [h1, h2, stirlingFirstInt_natCast, stirlingFirstInt_natCast, Algebra.algebraMap_self,
    RingHom.id_apply, div_eq_inv_mul]

private lemma cMatrix_neg_succ_eq_stirlingMatrixMinus (p : ℕ) :
    cMatrix (fun k : Fin ((p - 1) / 2) ↦ ((k : ℕ) + 1 : ℚ))
        (fun k : Fin ((p - 1) / 2) ↦ -((k : ℕ) + 1 : ℚ)) =
      stirlingMatrixMinus p := by
  set n := (p - 1) / 2
  ext i j
  rw [cMatrix_neg_succ_apply_field, stirlingMatrixMinus_apply]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrlt : r < n + 2 := Finset.mem_range.mp hr
  have hjlt : (j : ℕ) < 2 := j.isLt
  have h1 : (n : ℤ) - (r : ℤ) + (i : ℤ) + 1 = ((n + 1 + (i : ℕ) - r : ℕ) : ℤ) := by omega
  have h2 : (r : ℤ) - (j : ℤ) + 1 = ((r + 1 - (j : ℕ) : ℕ) : ℤ) := by omega
  rw [h1, h2, stirlingFirstInt_natCast, stirlingFirstInt_natCast, Algebra.algebraMap_self,
    RingHom.id_apply, div_eq_inv_mul]

private lemma isModIntegral_det_fin_two {M : ℕ} {A : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : ∀ i j : Fin 2, Rat.IsModIntegral M (A i j)) :
    Rat.IsModIntegral M A.det := by
  rw [Matrix.det_fin_two]
  exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

private lemma qModEq_det_fin_two {M : ℕ} {A B : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : ∀ i j : Fin 2, Rat.IsModIntegral M (A i j))
    (hB : ∀ i j : Fin 2, Rat.IsModIntegral M (B i j))
    (hAB : ∀ i j : Fin 2, Rat.QModEq M (A i j) (B i j)) :
    Rat.QModEq M A.det B.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  exact ((hAB 0 0).mul (hA 0 0) (hB 1 1) (hAB 1 1)).sub
    ((hAB 0 1).mul (hA 0 1) (hB 1 0) (hAB 1 0))

/-- For every prime $p > 3$ and $n = (p - 1) / 2$, Sun's additive determinant $D_p^+$ is congruent
modulo $p$ in $\mathbb{Q}$ to $(-1)^{n(n-1)/2} \varepsilon_p \det A_p^+$. -/
theorem sunDetPlus_qModEq_stirling {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Rat.QModEq p (sunDetPlus p : ℚ)
      ((-1 : ℚ) ^ (((p - 1) / 2) * (((p - 1) / 2) - 1) / 2) *
        (epsilonSign p : ℚ) * (stirlingMatrixPlus p).det) := by
  set n := (p - 1) / 2
  let PMat : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ^ (n + 1)
  have hmap_zmod : (sunMatrixPlus p).map (Int.castRingHom (ZMod p)) =
      PMat.map (Int.castRingHom (ZMod p)) := by
    ext i j
    simp only [Matrix.map_apply, sunMatrixPlus_apply, PMat, Matrix.of_apply, Int.coe_castRingHom]
    rw [show ((i : ℕ) + 1 + ((j : ℕ) + 1) : ℤ) = (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) by
      ring]
    rw [mul_legendreSym_cast_zmod (by omega : 2 < p), Int.cast_pow]
  have hzmod_det : (sunDetPlus p : ZMod p) = (PMat.det : ZMod p) := by
    rw [sunDetPlus_def]
    change Int.castRingHom (ZMod p) (sunMatrixPlus p).det = Int.castRingHom (ZMod p) PMat.det
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, hmap_zmod,
      RingHom.mapMatrix_apply]
  have hmod_int : sunDetPlus p ≡ PMat.det [ZMOD p] :=
    (ZMod.intCast_eq_intCast_iff (sunDetPlus p) PMat.det p).mp hzmod_det
  have hq1 : Rat.QModEq p (sunDetPlus p : ℚ) (PMat.det : ℚ) :=
    Rat.qModEq_intCast_iff.mpr hmod_int
  have hPMat_rat : (PMat.det : ℚ) =
      (-1 : ℚ) ^ (n * (n - 1) / 2) * (scalingFactor n : ℚ) * (stirlingMatrixPlus p).det := by
    have hmap_rat : (PMat.det : ℚ) =
        (Matrix.of fun i j : Fin n ↦ (((i : ℕ) + 1 : ℚ) + ((j : ℕ) + 1 : ℚ)) ^ (n + 1)).det := by
      change Int.castRingHom ℚ PMat.det = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [PMat]
    have hsf_rat :
        ((∏ j ∈ Finset.Icc 1 (n - 1), (j.factorial : ℚ)) ^ 2 *
          ∏ r ∈ Finset.range (n + 2), ((n + 1).choose r : ℚ)) = (scalingFactor n : ℚ) := by
      rw [scalingFactor_def]
      push_cast
      rfl
    rw [hmap_rat, det_add_pow_succ (R := ℚ) n, hsf_rat, cMatrix_succ_eq_stirlingMatrixPlus]
  rw [hPMat_rat] at hq1
  have hscale : Rat.QModEq p (scalingFactor n : ℚ) (epsilonSign p : ℚ) := by
    rw [← Int.cast_natCast]
    exact Rat.qModEq_intCast_iff.mpr (scalingFactor_modEq_epsilonSign hp)
  have hsign_int : Rat.IsModIntegral p ((-1 : ℚ) ^ (n * (n - 1) / 2)) :=
    (isModIntegral_neg_one p).pow _
  have hdet_int : Rat.IsModIntegral p (stirlingMatrixPlus p).det :=
    isModIntegral_det_fin_two (isModIntegral_stirlingMatrixPlus hp)
  exact hq1.trans ((hscale.mul_left hsign_int).mul_right hdet_int)

/-- For every prime $p > 3$, Sun's subtractive determinant $D_p^-$ is congruent modulo $p$ in
$\mathbb{Q}$ to $\varepsilon_p \det A_p^-$. -/
theorem sunDetMinus_qModEq_stirling {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Rat.QModEq p (sunDetMinus p : ℚ)
      ((epsilonSign p : ℚ) * (stirlingMatrixMinus p).det) := by
  set n := (p - 1) / 2
  let PMat : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ^ (n + 1)
  have hmap_zmod : (sunMatrixMinus p).map (Int.castRingHom (ZMod p)) =
      PMat.map (Int.castRingHom (ZMod p)) := by
    ext i j
    simp only [Matrix.map_apply, sunMatrixMinus_apply, PMat, Matrix.of_apply, Int.coe_castRingHom]
    rw [mul_legendreSym_cast_zmod (by omega : 2 < p), Int.cast_pow]
  have hzmod_det : (sunDetMinus p : ZMod p) = (PMat.det : ZMod p) := by
    rw [sunDetMinus_def]
    change Int.castRingHom (ZMod p) (sunMatrixMinus p).det = Int.castRingHom (ZMod p) PMat.det
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, hmap_zmod,
      RingHom.mapMatrix_apply]
  have hmod_int : sunDetMinus p ≡ PMat.det [ZMOD p] :=
    (ZMod.intCast_eq_intCast_iff (sunDetMinus p) PMat.det p).mp hzmod_det
  have hq1 : Rat.QModEq p (sunDetMinus p : ℚ) (PMat.det : ℚ) :=
    Rat.qModEq_intCast_iff.mpr hmod_int
  have hPMat_rat : (PMat.det : ℚ) = (scalingFactor n : ℚ) * (stirlingMatrixMinus p).det := by
    have hmap_rat : (PMat.det : ℚ) =
        (Matrix.of fun i j : Fin n ↦ (((i : ℕ) + 1 : ℚ) - ((j : ℕ) + 1 : ℚ)) ^ (n + 1)).det := by
      change Int.castRingHom ℚ PMat.det = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [PMat]
    have hsf_rat :
        ((∏ j ∈ Finset.Icc 1 (n - 1), (j.factorial : ℚ)) ^ 2 *
          ∏ r ∈ Finset.range (n + 2), ((n + 1).choose r : ℚ)) = (scalingFactor n : ℚ) := by
      rw [scalingFactor_def]
      push_cast
      rfl
    rw [hmap_rat, det_add_pow_sub_succ (R := ℚ) n, hsf_rat, cMatrix_neg_succ_eq_stirlingMatrixMinus]
  rw [hPMat_rat] at hq1
  have hscale : Rat.QModEq p (scalingFactor n : ℚ) (epsilonSign p : ℚ) := by
    rw [← Int.cast_natCast]
    exact Rat.qModEq_intCast_iff.mpr (scalingFactor_modEq_epsilonSign hp)
  have hdet_int : Rat.IsModIntegral p (stirlingMatrixMinus p).det :=
    isModIntegral_det_fin_two (isModIntegral_stirlingMatrixMinus hp)
  exact hq1.trans (hscale.mul_right hdet_int)

/-- `ZMod p` form of the unsigned Stirling reduction for $D_p^+$: for every prime $p > 3$ and
$n = (p - 1) / 2$,
$(D_p^+ : \mathrm{ZMod}\, p) = (-1)^{n(n-1)/2} (\varepsilon_p : \mathrm{ZMod}\, p)
((\det A_p^+) : \mathrm{ZMod}\, p)$. -/
theorem sunDetPlus_cast_zmod_eq_stirling {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (sunDetPlus p : ZMod p) =
      (-1 : ZMod p) ^ (((p - 1) / 2) * (((p - 1) / 2) - 1) / 2) *
        (epsilonSign p : ZMod p) * ((stirlingMatrixPlus p).det : ZMod p) := by
  set k := ((p - 1) / 2) * (((p - 1) / 2) - 1) / 2
  have hsign_int : Rat.IsModIntegral p ((-1 : ℚ) ^ k) :=
    (isModIntegral_neg_one p).pow k
  have heps_int : Rat.IsModIntegral p (epsilonSign p : ℚ) :=
    Rat.isModIntegral_intCast p (epsilonSign p)
  have hdet_int : Rat.IsModIntegral p (stirlingMatrixPlus p).det :=
    isModIntegral_det_fin_two (isModIntegral_stirlingMatrixPlus hp)
  have hcast := (qModEq_iff_ratCast_zmod_eq (Rat.isModIntegral_intCast p (sunDetPlus p))
    ((hsign_int.mul heps_int).mul hdet_int)).mp (sunDetPlus_qModEq_stirling hp)
  rw [Rat.cast_intCast, ratCast_zmod_mul (hsign_int.mul heps_int) hdet_int,
    ratCast_zmod_mul hsign_int heps_int, ratCast_zmod_pow (isModIntegral_neg_one p) k,
    ratCast_zmod_neg_one, Rat.cast_intCast] at hcast
  exact hcast

/-- `ZMod p` form of the signed Stirling reduction for $D_p^-$: for every prime $p > 3$,
$(D_p^- : \mathrm{ZMod}\, p) = (\varepsilon_p : \mathrm{ZMod}\, p)
((\det A_p^-) : \mathrm{ZMod}\, p)$. -/
theorem sunDetMinus_cast_zmod_eq_stirling {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (sunDetMinus p : ZMod p) =
      (epsilonSign p : ZMod p) * ((stirlingMatrixMinus p).det : ZMod p) := by
  have heps_int : Rat.IsModIntegral p (epsilonSign p : ℚ) :=
    Rat.isModIntegral_intCast p (epsilonSign p)
  have hdet_int : Rat.IsModIntegral p (stirlingMatrixMinus p).det :=
    isModIntegral_det_fin_two (isModIntegral_stirlingMatrixMinus hp)
  have hcast := (qModEq_iff_ratCast_zmod_eq (Rat.isModIntegral_intCast p (sunDetMinus p))
    (heps_int.mul hdet_int)).mp (sunDetMinus_qModEq_stirling hp)
  rw [Rat.cast_intCast, ratCast_zmod_mul heps_int hdet_int, Rat.cast_intCast] at hcast
  exact hcast

/-! ### 4. Bernoulli-Number Congruences for $D_p^{\pm}$ Modulo $p$ -/

private lemma coprime_two_pow_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : 2 < p) (e : ℕ) :
    ((2 ^ e : ℕ)).Coprime p := by
  have hpPrime : p.Prime := Fact.out
  have h2 : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := hpPrime.eq_one_or_self_of_dvd 2 hd
    omega
  exact h2.pow_left e

private lemma two_zpow_one_sub_half_qModEq {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    let n := (p - 1) / 2
    let s : ℚ := (legendreSym p 2 : ℚ)
    Rat.QModEq p ((2 : ℚ) ^ (1 - (n : ℤ))) (2 * s) ∧
      Rat.QModEq p ((2 : ℚ) ^ (1 - ((n - 1 : ℕ) : ℤ))) (4 * s) ∧
      Rat.QModEq p ((2 : ℚ) ^ (1 - ((n + 1 : ℕ) : ℤ))) s := by
  set n := (p - 1) / 2
  set s : ℚ := (legendreSym p 2 : ℚ)
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hn_pos : 1 ≤ n := by obtain ⟨k, hk⟩ := hp_odd; omega
  have hp_div : p / 2 = n := by obtain ⟨k, hk⟩ := hp_odd; omega
  have h2_nz : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [show ((2 : ℤ) : ZMod p) = (2 : ℕ) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hs_sq : s * s = 1 := by
    dsimp only [s]
    rw [← Int.cast_mul, ← sq, legendreSym.sq_one p h2_nz, Int.cast_one]
  have hs_int : Rat.IsModIntegral p s := Rat.isModIntegral_intCast p (legendreSym p 2)
  have heuler_zmod : (((2 : ℤ) ^ n : ℤ) : ZMod p) = (legendreSym p 2 : ZMod p) := by
    rw [legendreSym.eq_pow, hp_div, Int.cast_pow]
  have heuler_q : Rat.QModEq p ((2 : ℚ) ^ n) s := by
    have hmod : (2 : ℤ) ^ n ≡ legendreSym p 2 [ZMOD p] :=
      (ZMod.intCast_eq_intCast_iff ((2 : ℤ) ^ n) (legendreSym p 2) p).mp heuler_zmod
    have hq := Rat.qModEq_intCast_iff.mpr hmod
    simpa [s] using hq
  have hz_int : Rat.IsModIntegral p ((2 : ℚ) ^ (1 - (n : ℤ))) :=
    isModIntegral_two_zpow hp (1 - (n : ℤ))
  have hmul1 : ((2 : ℚ) ^ n) * ((2 : ℚ) ^ (1 - (n : ℤ))) = 2 := by
    rw [← zpow_natCast (2 : ℚ) n, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    have hexp : (n : ℤ) + (1 - (n : ℤ)) = 1 := by ring
    rw [hexp, zpow_one]
  have h1 : Rat.QModEq p ((2 : ℚ) ^ (1 - (n : ℤ))) (2 * s) := by
    have hstep := (heuler_q.symm.mul_right hz_int).mul_left hs_int
    rw [hmul1, ← mul_assoc, hs_sq, one_mul, mul_comm s 2] at hstep
    exact hstep
  have h2 : Rat.QModEq p ((2 : ℚ) ^ (1 - ((n - 1 : ℕ) : ℤ))) (4 * s) := by
    have hexp : (2 : ℚ) ^ (1 - ((n - 1 : ℕ) : ℤ)) = 2 * (2 : ℚ) ^ (1 - (n : ℤ)) := by
      have hid : (1 - ((n - 1 : ℕ) : ℤ)) = 1 + (1 - (n : ℤ)) := by omega
      rw [hid, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
    rw [hexp, show (4 : ℚ) * s = 2 * (2 * s) by ring]
    exact h1.mul_left (Rat.isModIntegral_natCast p 2)
  have h3 : Rat.QModEq p ((2 : ℚ) ^ (1 - ((n + 1 : ℕ) : ℤ))) s := by
    have hexp : (2 : ℚ) ^ (1 - ((n + 1 : ℕ) : ℤ)) = (1 / 2 : ℚ) * (2 : ℚ) ^ (1 - (n : ℤ)) := by
      have hid : (1 - ((n + 1 : ℕ) : ℤ)) = (-1 : ℤ) + (1 - (n : ℤ)) := by omega
      rw [hid, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_neg_one, one_div]
    have hhalf_int : Rat.IsModIntegral p (1 / 2 : ℚ) := by
      rw [show (1 / 2 : ℚ) = (1 : ℤ) / (2 : ℚ) ^ 1 by norm_num]
      exact isModIntegral_const_div_two_pow hp 1 1
    rw [hexp, show s = (1 / 2 : ℚ) * (2 * s) by ring]
    exact h1.mul_left hhalf_int
  exact ⟨h1, h2, h3⟩

private lemma det_bernoulliMatrixMinus_qModEq {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    let n := (p - 1) / 2
    let s : ℚ := (legendreSym p 2 : ℚ)
    Rat.QModEq p (bernoulliMatrixMinus n).det
      ((9 / 4 : ℚ) * ((2 * s - 1) * _root_.bernoulli n) ^ 2 +
        (3 / 8 : ℚ) * ((4 * s - 1) * _root_.bernoulli (n - 1)) *
          ((s - 1) * _root_.bernoulli (n + 1)) -
        (1 / 32 : ℚ) * ((4 * s - 1) * _root_.bernoulli (n - 1)) ^ 2) := by
  dsimp only
  set n := (p - 1) / 2
  set s : ℚ := (legendreSym p 2 : ℚ)
  set C := fun k : ℕ ↦ (Polynomial.bernoulli k).eval (1 / 2 : ℚ)
  have hdet_alg : (bernoulliMatrixMinus n).det =
      (9 / 4 : ℚ) * C n ^ 2 + (3 / 8 : ℚ) * C (n - 1) * C (n + 1) -
        (1 / 32 : ℚ) * C (n - 1) ^ 2 := by
    rw [Matrix.det_fin_two, bernoulliMatrixMinus_zero_zero, bernoulliMatrixMinus_zero_one,
      bernoulliMatrixMinus_one_zero, bernoulliMatrixMinus_one_one]
    dsimp only [C]
    ring
  rw [hdet_alg]
  obtain ⟨hp_n, hp_sub, hp_add⟩ := two_zpow_one_sub_half_qModEq hp
  have hb_n_int := isModIntegral_bernoulli_of_le_half_succ hp (by omega : n ≤ n + 1)
  have hb_sub_int := isModIntegral_bernoulli_of_le_half_succ hp (by omega : n - 1 ≤ n + 1)
  have hb_add_int := isModIntegral_bernoulli_of_le_half_succ hp (le_refl (n + 1))
  have hs_int : Rat.IsModIntegral p s := Rat.isModIntegral_intCast p (legendreSym p 2)
  have hCn : Rat.QModEq p (C n) ((2 * s - 1) * _root_.bernoulli n) := by
    dsimp only [C]
    rw [bernoulli_eval_one_half]
    exact (hp_n.sub (Rat.QModEq.refl p 1)).mul_right hb_n_int
  have hCsub : Rat.QModEq p (C (n - 1)) ((4 * s - 1) * _root_.bernoulli (n - 1)) := by
    dsimp only [C]
    rw [bernoulli_eval_one_half]
    exact (hp_sub.sub (Rat.QModEq.refl p 1)).mul_right hb_sub_int
  have hCadd : Rat.QModEq p (C (n + 1)) ((s - 1) * _root_.bernoulli (n + 1)) := by
    dsimp only [C]
    rw [bernoulli_eval_one_half]
    exact (hp_add.sub (Rat.QModEq.refl p 1)).mul_right hb_add_int
  have hCn_int := isModIntegral_bernoulli_eval_one_half hp (by omega : n ≤ n + 1)
  have hCsub_int := isModIntegral_bernoulli_eval_one_half hp (by omega : n - 1 ≤ n + 1)
  have h94_int : Rat.IsModIntegral p (9 / 4 : ℚ) := by
    rw [show (9 / 4 : ℚ) = (9 : ℤ) / (2 : ℚ) ^ 2 by norm_num]
    exact isModIntegral_const_div_two_pow hp 9 2
  have h38_int : Rat.IsModIntegral p (3 / 8 : ℚ) := by
    rw [show (3 / 8 : ℚ) = (3 : ℤ) / (2 : ℚ) ^ 3 by norm_num]
    exact isModIntegral_const_div_two_pow hp 3 3
  have h132_int : Rat.IsModIntegral p (1 / 32 : ℚ) := by
    rw [show (1 / 32 : ℚ) = (1 : ℤ) / (2 : ℚ) ^ 5 by norm_num]
    exact isModIntegral_const_div_two_pow hp 1 5
  have hrhs_add_int : Rat.IsModIntegral p ((s - 1) * _root_.bernoulli (n + 1)) :=
    (hs_int.sub (Rat.isModIntegral_one p)).mul hb_add_int
  have ht1 := (hCn.pow hCn_int 2).mul_left h94_int
  have ht2 : Rat.QModEq p ((3 / 8 : ℚ) * C (n - 1) * C (n + 1))
      ((3 / 8 : ℚ) * ((4 * s - 1) * _root_.bernoulli (n - 1)) *
        ((s - 1) * _root_.bernoulli (n + 1))) :=
    (hCsub.mul_left h38_int).mul (h38_int.mul hCsub_int) hrhs_add_int hCadd
  have ht3 := (hCsub.pow hCsub_int 2).mul_left h132_int
  exact (ht1.add ht2).sub ht3

private lemma sunDetPlus_qModEq_bernoulliMatrixPlus {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Rat.QModEq p (sunDetPlus p : ℚ)
      ((-1 : ℚ) ^ (((p - 1) / 2) * (((p - 1) / 2) - 1) / 2) *
        (epsilonSign p : ℚ) * (bernoulliMatrixPlus ((p - 1) / 2)).det) := by
  have hdet := qModEq_det_fin_two (isModIntegral_stirlingMatrixPlus hp)
    (isModIntegral_bernoulliMatrixPlus hp) (stirlingMatrixPlus_qModEq hp)
  have hcoef_int : Rat.IsModIntegral p
      ((-1 : ℚ) ^ (((p - 1) / 2) * (((p - 1) / 2) - 1) / 2) * (epsilonSign p : ℚ)) :=
    ((Rat.isModIntegral_intCast p (-1)).pow _).mul (Rat.isModIntegral_intCast p (epsilonSign p))
  exact (sunDetPlus_qModEq_stirling hp).trans (hdet.mul_left hcoef_int)

private lemma sunDetMinus_qModEq_bernoulliMatrixMinus {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    Rat.QModEq p (sunDetMinus p : ℚ)
      ((epsilonSign p : ℚ) * (bernoulliMatrixMinus ((p - 1) / 2)).det) := by
  have hdet := qModEq_det_fin_two (isModIntegral_stirlingMatrixMinus hp)
    (isModIntegral_bernoulliMatrixMinus hp) (stirlingMatrixMinus_qModEq hp)
  exact (sunDetMinus_qModEq_stirling hp).trans
    (hdet.mul_left (Rat.isModIntegral_intCast p (epsilonSign p)))

private lemma bernoulli_sub_and_add_eq_zero_of_mod_four_eq_one {p : ℕ} (hp : 5 < p)
    (hp4 : p % 4 = 1) :
    _root_.bernoulli ((p - 1) / 2 - 1) = 0 ∧ _root_.bernoulli ((p - 1) / 2 + 1) = 0 := by
  have hodd_sub : Odd ((p - 1) / 2 - 1) := Nat.odd_iff.mpr (by omega)
  have hodd_add : Odd ((p - 1) / 2 + 1) := Nat.odd_iff.mpr (by omega)
  exact ⟨_root_.bernoulli_eq_zero_of_odd hodd_sub (by omega),
    _root_.bernoulli_eq_zero_of_odd hodd_add (by omega)⟩

private lemma bernoulli_half_eq_zero_of_mod_four_eq_three {p : ℕ} (hp : 5 < p)
    (hp4 : p % 4 = 3) :
    _root_.bernoulli ((p - 1) / 2) = 0 := by
  have hodd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
  exact _root_.bernoulli_eq_zero_of_odd hodd (by omega)

/-- For every prime $p > 5$ with $p \equiv 1 \pmod{8}$ and $n = (p - 1) / 2$,
$D_p^+ \equiv -\frac{9}{4} B_n^2 \pmod{p}$. -/
theorem sunDetPlus_qModEq_of_mod_eight_eq_one {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (hp8 : p % 8 = 1) :
    Rat.QModEq p (sunDetPlus p : ℚ)
      (-(9 / 4 : ℚ) * _root_.bernoulli ((p - 1) / 2) ^ 2) := by
  set n := (p - 1) / 2
  have hp4 : p % 4 = 1 := by omega
  obtain ⟨hb_sub, hb_add⟩ := bernoulli_sub_and_add_eq_zero_of_mod_four_eq_one hp hp4
  have heven : Even (n * (n - 1) / 2) := by
    have hn_eq : n = 4 * (p / 8) := by omega
    have hprod : n * (n - 1) = 2 * (2 * ((p / 8) * (n - 1))) := by
      conv_lhs => lhs; rw [hn_eq]
      ring
    rw [hprod, Nat.mul_div_right _ (by decide : 0 < 2)]
    exact ⟨(p / 8) * (n - 1), by ring⟩
  have hbase := sunDetPlus_qModEq_bernoulliMatrixPlus (by omega : 3 < p)
  have hrhs : (-1 : ℚ) ^ (n * (n - 1) / 2) * (epsilonSign p : ℚ) *
      (bernoulliMatrixPlus n).det = -(9 / 4 : ℚ) * _root_.bernoulli n ^ 2 := by
    rw [heven.neg_one_pow, epsilonSign_of_mod_four_eq_one hp4, Matrix.det_fin_two,
      bernoulliMatrixPlus_zero_zero, bernoulliMatrixPlus_zero_one,
      bernoulliMatrixPlus_one_zero, bernoulliMatrixPlus_one_one, hb_sub, hb_add]
    push_cast
    ring
  rwa [hrhs] at hbase

/-- For every prime $p > 5$ with $p \equiv 5 \pmod{8}$ and $n = (p - 1) / 2$,
$D_p^+ \equiv \frac{9}{4} B_n^2 \pmod{p}$. -/
theorem sunDetPlus_qModEq_of_mod_eight_eq_five {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (hp8 : p % 8 = 5) :
    Rat.QModEq p (sunDetPlus p : ℚ)
      ((9 / 4 : ℚ) * _root_.bernoulli ((p - 1) / 2) ^ 2) := by
  set n := (p - 1) / 2
  have hp4 : p % 4 = 1 := by omega
  obtain ⟨hb_sub, hb_add⟩ := bernoulli_sub_and_add_eq_zero_of_mod_four_eq_one hp hp4
  have hodd : Odd (n * (n - 1) / 2) := by
    set q := p / 8
    have hn_eq : n = 4 * q + 2 := by omega
    have hn1_eq : n - 1 = 4 * q + 1 := by omega
    have hprod : n * (n - 1) = 2 * (2 * (4 * q ^ 2 + 3 * q) + 1) := by
      rw [hn1_eq, hn_eq]; ring
    rw [hprod, Nat.mul_div_right _ (by decide : 0 < 2)]
    exact ⟨4 * q ^ 2 + 3 * q, rfl⟩
  have hbase := sunDetPlus_qModEq_bernoulliMatrixPlus (by omega : 3 < p)
  have hrhs : (-1 : ℚ) ^ (n * (n - 1) / 2) * (epsilonSign p : ℚ) *
      (bernoulliMatrixPlus n).det = (9 / 4 : ℚ) * _root_.bernoulli n ^ 2 := by
    rw [hodd.neg_one_pow, epsilonSign_of_mod_four_eq_one hp4, Matrix.det_fin_two,
      bernoulliMatrixPlus_zero_zero, bernoulliMatrixPlus_zero_one,
      bernoulliMatrixPlus_one_zero, bernoulliMatrixPlus_one_one, hb_sub, hb_add]
    push_cast
    ring
  rwa [hrhs] at hbase

/-- For every prime $p > 5$ with $p \equiv 3 \pmod{4}$ and $n = (p - 1) / 2$,
$D_p^+ \equiv (-1)^{(h(-p) - 1)/2} \frac{3}{8} B_{n-1} B_{n+1} \pmod{p}$, where $h(-p)$ is the
class number of $\mathbb{Q}(\sqrt{-p})$. -/
theorem sunDetPlus_qModEq_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (hp4 : p % 4 = 3) :
    Rat.QModEq p (sunDetPlus p : ℚ)
      ((-1 : ℚ) ^
        ((NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) - 1) / 2) *
        (3 / 8 : ℚ) * _root_.bernoulli ((p - 1) / 2 - 1) *
        _root_.bernoulli ((p - 1) / 2 + 1)) := by
  set n := (p - 1) / 2
  set cn := NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0)
  have hb_n := bernoulli_half_eq_zero_of_mod_four_eq_three hp hp4
  have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨_, _, hcn_sign⟩ := classNumber_imagQuad_div_two_add_one (by omega : 3 < p) hp4
  have hsign_prod : (-1 : ℚ) ^ (n * (n - 1) / 2) * (legendreSym p 2 : ℚ) = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    set q := p / 8
    rcases hp8 with h3 | h7
    · have heven : Even (n * (n - 1) / 2) := by
        have hn_eq : n = 4 * q + 1 := by omega
        have hn1_eq : n - 1 = 4 * q := by omega
        have hprod : n * (n - 1) = 2 * (2 * (q * (4 * q + 1))) := by
          rw [hn1_eq, hn_eq]; ring
        rw [hprod, Nat.mul_div_right _ (by decide : 0 < 2)]
        exact ⟨q * (4 * q + 1), by ring⟩
      rw [heven.neg_one_pow]
      simp [h3, show p % 2 = 1 by omega]
    · have hodd : Odd (n * (n - 1) / 2) := by
        have hn_eq : n = 4 * q + 3 := by omega
        have hn1_eq : n - 1 = 4 * q + 2 := by omega
        have hprod : n * (n - 1) = 2 * (2 * (4 * q ^ 2 + 5 * q + 1) + 1) := by
          rw [hn1_eq, hn_eq]; ring
        rw [hprod, Nat.mul_div_right _ (by decide : 0 < 2)]
        exact ⟨4 * q ^ 2 + 5 * q + 1, rfl⟩
      rw [hodd.neg_one_pow]
      simp [h7, show p % 2 = 1 by omega]
  have hbase := sunDetPlus_qModEq_bernoulliMatrixPlus (by omega : 3 < p)
  have hrhs : (-1 : ℚ) ^ (n * (n - 1) / 2) * (epsilonSign p : ℚ) *
      (bernoulliMatrixPlus n).det =
      (-1 : ℚ) ^ ((cn - 1) / 2) * (3 / 8 : ℚ) * _root_.bernoulli (n - 1) *
        _root_.bernoulli (n + 1) := by
    rw [epsilonSign_of_mod_four_eq_three hp4, Int.cast_mul, hcn_sign, Int.cast_neg,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Matrix.det_fin_two,
      bernoulliMatrixPlus_zero_zero, bernoulliMatrixPlus_zero_one,
      bernoulliMatrixPlus_one_zero, bernoulliMatrixPlus_one_one, hb_n, hn_odd.neg_one_pow]
    calc (-1 : ℚ) ^ (n * (n - 1) / 2) * ((legendreSym p 2 : ℚ) * -(-1 : ℚ) ^ ((cn - 1) / 2)) *
          ((3 / 2 : ℚ) * 0 * ((3 / 2 : ℚ) * 0) -
            (3 / 8 : ℚ) * (_root_.bernoulli (n + 1) - 0) * (-1 * _root_.bernoulli (n - 1)))
        = ((-1 : ℚ) ^ (n * (n - 1) / 2) * (legendreSym p 2 : ℚ)) *
            (-(-1 : ℚ) ^ ((cn - 1) / 2)) *
            ((3 / 8 : ℚ) * _root_.bernoulli (n - 1) * _root_.bernoulli (n + 1)) := by ring
      _ = (-1 : ℚ) ^ ((cn - 1) / 2) * (3 / 8 : ℚ) * _root_.bernoulli (n - 1) *
            _root_.bernoulli (n + 1) := by rw [hsign_prod]; ring
  rwa [hrhs] at hbase

private lemma legendreSym_two_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    legendreSym p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
    ite_eq_right (show p % 2 ≠ 0 by omega)]

private lemma sunDetMinus_qModEq_of_rhs_eq {p : ℕ} [Fact p.Prime] (hp : 3 < p) {rhs : ℚ}
    (hrhs :
      let n := (p - 1) / 2
      let s : ℚ := (legendreSym p 2 : ℚ)
      (epsilonSign p : ℚ) *
        ((9 / 4 : ℚ) * ((2 * s - 1) * _root_.bernoulli n) ^ 2 +
          (3 / 8 : ℚ) * ((4 * s - 1) * _root_.bernoulli (n - 1)) *
            ((s - 1) * _root_.bernoulli (n + 1)) -
          (1 / 32 : ℚ) * ((4 * s - 1) * _root_.bernoulli (n - 1)) ^ 2) = rhs) :
    Rat.QModEq p (sunDetMinus p : ℚ) rhs := by
  have hbase := (sunDetMinus_qModEq_bernoulliMatrixMinus hp).trans
    ((det_bernoulliMatrixMinus_qModEq hp).mul_left (Rat.isModIntegral_intCast p (epsilonSign p)))
  rwa [hrhs] at hbase

/-- For every prime $p > 5$ with $p \equiv 1 \pmod{8}$ and $n = (p - 1) / 2$,
$D_p^- \equiv -\frac{9}{4} B_n^2 \pmod{p}$. -/
theorem sunDetMinus_qModEq_of_mod_eight_eq_one {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (hp8 : p % 8 = 1) :
    Rat.QModEq p (sunDetMinus p : ℚ)
      (-(9 / 4 : ℚ) * _root_.bernoulli ((p - 1) / 2) ^ 2) := by
  have hp4 : p % 4 = 1 := by omega
  obtain ⟨hb_sub, hb_add⟩ := bernoulli_sub_and_add_eq_zero_of_mod_four_eq_one hp hp4
  refine sunDetMinus_qModEq_of_rhs_eq (by omega) ?_
  dsimp only
  rw [epsilonSign_of_mod_four_eq_one hp4, legendreSym_two_of_odd_prime (by omega),
    ite_eq_left (Or.inl hp8), hb_sub, hb_add]
  push_cast
  ring

/-- For every prime $p > 5$ with $p \equiv 3 \pmod{8}$ and $n = (p - 1) / 2$,
$D_p^- \equiv (-1)^{(h(-p) - 1)/2} \frac{5}{32} B_{n-1} (24 B_{n+1} - 5 B_{n-1}) \pmod{p}$, where
$h(-p)$ is the class number of $\mathbb{Q}(\sqrt{-p})$. -/
theorem sunDetMinus_qModEq_of_mod_eight_eq_three {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (hp8 : p % 8 = 3) :
    Rat.QModEq p (sunDetMinus p : ℚ)
      ((-1 : ℚ) ^
        ((NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) - 1) / 2) *
        (5 / 32 : ℚ) * _root_.bernoulli ((p - 1) / 2 - 1) *
        (24 * _root_.bernoulli ((p - 1) / 2 + 1) - 5 * _root_.bernoulli ((p - 1) / 2 - 1))) := by
  have hp4 : p % 4 = 3 := by omega
  have hb_n := bernoulli_half_eq_zero_of_mod_four_eq_three hp hp4
  obtain ⟨_, _, hcn_sign⟩ := classNumber_imagQuad_div_two_add_one (by omega : 3 < p) hp4
  refine sunDetMinus_qModEq_of_rhs_eq (by omega) ?_
  dsimp only
  rw [epsilonSign_of_mod_four_eq_three hp4, Int.cast_mul, hcn_sign, Int.cast_neg,
    Int.cast_pow, Int.cast_neg, Int.cast_one, legendreSym_two_of_odd_prime (by omega),
    ite_eq_right (by omega), Int.cast_neg, Int.cast_one, hb_n]
  ring

/-- For every prime $p > 5$ with $p \equiv 5 \pmod{8}$ and $n = (p - 1) / 2$,
$D_p^- \equiv -\frac{81}{4} B_n^2 \pmod{p}$. -/
theorem sunDetMinus_qModEq_of_mod_eight_eq_five {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (hp8 : p % 8 = 5) :
    Rat.QModEq p (sunDetMinus p : ℚ)
      (-(81 / 4 : ℚ) * _root_.bernoulli ((p - 1) / 2) ^ 2) := by
  have hp4 : p % 4 = 1 := by omega
  obtain ⟨hb_sub, hb_add⟩ := bernoulli_sub_and_add_eq_zero_of_mod_four_eq_one hp hp4
  refine sunDetMinus_qModEq_of_rhs_eq (by omega) ?_
  dsimp only
  rw [epsilonSign_of_mod_four_eq_one hp4, legendreSym_two_of_odd_prime (by omega),
    ite_eq_right (by omega), hb_sub, hb_add]
  push_cast
  ring

/-- For every prime $p > 5$ with $p \equiv 7 \pmod{8}$ and $n = (p - 1) / 2$,
$D_p^- \equiv (-1)^{(h(-p) - 1)/2} \frac{9}{32} B_{n-1}^2 \pmod{p}$, where $h(-p)$ is the class
number of $\mathbb{Q}(\sqrt{-p})$. -/
theorem sunDetMinus_qModEq_of_mod_eight_eq_seven {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (hp8 : p % 8 = 7) :
    Rat.QModEq p (sunDetMinus p : ℚ)
      ((-1 : ℚ) ^
        ((NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) - 1) / 2) *
        (9 / 32 : ℚ) * _root_.bernoulli ((p - 1) / 2 - 1) ^ 2) := by
  have hp4 : p % 4 = 3 := by omega
  have hb_n := bernoulli_half_eq_zero_of_mod_four_eq_three hp hp4
  obtain ⟨_, _, hcn_sign⟩ := classNumber_imagQuad_div_two_add_one (by omega : 3 < p) hp4
  refine sunDetMinus_qModEq_of_rhs_eq (by omega) ?_
  dsimp only
  rw [epsilonSign_of_mod_four_eq_three hp4, Int.cast_mul, hcn_sign, Int.cast_neg,
    Int.cast_pow, Int.cast_neg, Int.cast_one, legendreSym_two_of_odd_prime (by omega),
    ite_eq_left (Or.inr hp8), Int.cast_one, hb_n]
  ring

/-- Unified congruence modulo $p$ in $\mathbb{Q}$ for Sun's additive determinant $D_p^+$ at every
prime $p > 5$, governed by $p \bmod 8$, Bernoulli numbers, and $h(-p)$. -/
theorem sunDetPlus_qModEq {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    let n := (p - 1) / 2
    let h := NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0)
    Rat.QModEq p (sunDetPlus p : ℚ)
      (if p % 8 = 1 then -(9 / 4 : ℚ) * _root_.bernoulli n ^ 2
       else if p % 8 = 5 then (9 / 4 : ℚ) * _root_.bernoulli n ^ 2
       else (-1 : ℚ) ^ ((h - 1) / 2) * (3 / 8 : ℚ) *
         _root_.bernoulli (n - 1) * _root_.bernoulli (n + 1)) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hp_odd; omega
  rcases hp8 with h1 | h5 | h3
  · simp only [h1, ↓reduceIte]
    exact sunDetPlus_qModEq_of_mod_eight_eq_one hp h1
  · simp only [h5, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact sunDetPlus_qModEq_of_mod_eight_eq_five hp h5
  · have hne1 : p % 8 ≠ 1 := by omega
    have hne5 : p % 8 ≠ 5 := by omega
    simp only [hne1, hne5, ↓reduceIte]
    exact sunDetPlus_qModEq_of_mod_four_eq_three hp h3

/-- Unified congruence modulo $p$ in $\mathbb{Q}$ for Sun's subtractive determinant $D_p^-$ at every
prime $p > 5$, governed by $p \bmod 8$, Bernoulli numbers, and $h(-p)$. -/
theorem sunDetMinus_qModEq {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    let n := (p - 1) / 2
    let h := NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0)
    Rat.QModEq p (sunDetMinus p : ℚ)
      (if p % 8 = 1 then -(9 / 4 : ℚ) * _root_.bernoulli n ^ 2
       else if p % 8 = 3 then
         (-1 : ℚ) ^ ((h - 1) / 2) * (5 / 32 : ℚ) * _root_.bernoulli (n - 1) *
           (24 * _root_.bernoulli (n + 1) - 5 * _root_.bernoulli (n - 1))
       else if p % 8 = 5 then -(81 / 4 : ℚ) * _root_.bernoulli n ^ 2
       else (-1 : ℚ) ^ ((h - 1) / 2) * (9 / 32 : ℚ) * _root_.bernoulli (n - 1) ^ 2) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    obtain ⟨k, hk⟩ := hp_odd; omega
  rcases hp8 with h1 | h3 | h5 | h7
  · simp only [h1, ↓reduceIte]
    exact sunDetMinus_qModEq_of_mod_eight_eq_one hp h1
  · simp only [h3, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact sunDetMinus_qModEq_of_mod_eight_eq_three hp h3
  · simp only [h5, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 3 by decide, ↓reduceIte]
    exact sunDetMinus_qModEq_of_mod_eight_eq_five hp h5
  · simp only [h7, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 3 by decide,
      show (7 : ℕ) ≠ 5 by decide, ↓reduceIte]
    exact sunDetMinus_qModEq_of_mod_eight_eq_seven hp h7

/-- Unified `ZMod p` evaluation of Sun's additive determinant $D_p^+$ for every prime $p > 5$. -/
theorem sunDetPlus_cast_zmod {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    let n := (p - 1) / 2
    let h := NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0)
    (sunDetPlus p : ZMod p) =
      if p % 8 = 1 then -(9 / 4 : ZMod p) * (_root_.bernoulli n : ZMod p) ^ 2
      else if p % 8 = 5 then (9 / 4 : ZMod p) * (_root_.bernoulli n : ZMod p) ^ 2
      else (-1 : ZMod p) ^ ((h - 1) / 2) * (3 / 8 : ZMod p) *
        (_root_.bernoulli (n - 1) : ZMod p) * (_root_.bernoulli (n + 1) : ZMod p) := by
  set n := (p - 1) / 2
  set h := NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0)
  have hp3 : 3 < p := by omega
  have hb_n_int := isModIntegral_bernoulli_of_le_half_succ hp3 (by omega : n ≤ n + 1)
  have hb_sub_int := isModIntegral_bernoulli_of_le_half_succ hp3 (by omega : n - 1 ≤ n + 1)
  have hb_add_int := isModIntegral_bernoulli_of_le_half_succ hp3 (le_refl (n + 1))
  have h94_int : Rat.IsModIntegral p (9 / 4 : ℚ) := by
    rw [show (9 / 4 : ℚ) = (9 : ℤ) / (2 : ℚ) ^ 2 by norm_num]
    exact isModIntegral_const_div_two_pow hp3 9 2
  have h38_int : Rat.IsModIntegral p (3 / 8 : ℚ) := by
    rw [show (3 / 8 : ℚ) = (3 : ℤ) / (2 : ℚ) ^ 3 by norm_num]
    exact isModIntegral_const_div_two_pow hp3 3 3
  have h94_cast : ((9 / 4 : ℚ) : ZMod p) = (9 / 4 : ZMod p) := by
    simpa using ratCast_zmod_div_natCast (p := p) 9 (b := 4) (by decide)
      (coprime_two_pow_of_odd_prime (p := p) (by omega) 2)
  have h38_cast : ((3 / 8 : ℚ) : ZMod p) = (3 / 8 : ZMod p) := by
    simpa using ratCast_zmod_div_natCast (p := p) 3 (b := 8) (by decide)
      (coprime_two_pow_of_odd_prime (p := p) (by omega) 3)
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 ∨ p % 4 = 3 := by obtain ⟨k, hk⟩ := hp_odd; omega
  rcases hp8 with h1 | h5 | h3
  · simp only [h1, ↓reduceIte]
    have hq := (qModEq_iff_ratCast_zmod_eq (Rat.isModIntegral_intCast p (sunDetPlus p))
      (h94_int.neg.mul (hb_n_int.pow 2))).mp (sunDetPlus_qModEq_of_mod_eight_eq_one hp h1)
    rw [Rat.cast_intCast, ratCast_zmod_mul h94_int.neg (hb_n_int.pow 2),
      ratCast_zmod_neg h94_int, h94_cast, ratCast_zmod_pow hb_n_int 2] at hq
    exact hq
  · simp only [h5, show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hq := (qModEq_iff_ratCast_zmod_eq (Rat.isModIntegral_intCast p (sunDetPlus p))
      (h94_int.mul (hb_n_int.pow 2))).mp (sunDetPlus_qModEq_of_mod_eight_eq_five hp h5)
    rw [Rat.cast_intCast, ratCast_zmod_mul h94_int (hb_n_int.pow 2), h94_cast,
      ratCast_zmod_pow hb_n_int 2] at hq
    exact hq
  · have hne1 : p % 8 ≠ 1 := by omega
    have hne5 : p % 8 ≠ 5 := by omega
    simp only [hne1, hne5, ↓reduceIte]
    have hsign_int : Rat.IsModIntegral p ((-1 : ℚ) ^ ((h - 1) / 2)) :=
      (isModIntegral_neg_one p).pow _
    have hq := (qModEq_iff_ratCast_zmod_eq (Rat.isModIntegral_intCast p (sunDetPlus p))
      (((hsign_int.mul h38_int).mul hb_sub_int).mul hb_add_int)).mp
      (sunDetPlus_qModEq_of_mod_four_eq_three hp h3)
    rw [Rat.cast_intCast, ratCast_zmod_mul ((hsign_int.mul h38_int).mul hb_sub_int) hb_add_int,
      ratCast_zmod_mul (hsign_int.mul h38_int) hb_sub_int, ratCast_zmod_mul hsign_int h38_int,
      ratCast_zmod_pow (isModIntegral_neg_one p) ((h - 1) / 2), ratCast_zmod_neg_one, h38_cast]
      at hq
    exact hq

/-- Unified `ZMod p` evaluation of Sun's subtractive determinant $D_p^-$ for every prime $p > 5$. -/
theorem sunDetMinus_cast_zmod {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    let n := (p - 1) / 2
    let h := NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0)
    (sunDetMinus p : ZMod p) =
      if p % 8 = 1 then -(9 / 4 : ZMod p) * (_root_.bernoulli n : ZMod p) ^ 2
      else if p % 8 = 3 then
        (-1 : ZMod p) ^ ((h - 1) / 2) * (5 / 32 : ZMod p) *
          (_root_.bernoulli (n - 1) : ZMod p) *
          (24 * (_root_.bernoulli (n + 1) : ZMod p) -
            5 * (_root_.bernoulli (n - 1) : ZMod p))
      else if p % 8 = 5 then -(81 / 4 : ZMod p) * (_root_.bernoulli n : ZMod p) ^ 2
      else (-1 : ZMod p) ^ ((h - 1) / 2) * (9 / 32 : ZMod p) *
        (_root_.bernoulli (n - 1) : ZMod p) ^ 2 := by
  set n := (p - 1) / 2
  set h := NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0)
  have hp3 : 3 < p := by omega
  have hb_n_int := isModIntegral_bernoulli_of_le_half_succ hp3 (by omega : n ≤ n + 1)
  have hb_sub_int := isModIntegral_bernoulli_of_le_half_succ hp3 (by omega : n - 1 ≤ n + 1)
  have hb_add_int := isModIntegral_bernoulli_of_le_half_succ hp3 (le_refl (n + 1))
  have hsign_int : Rat.IsModIntegral p ((-1 : ℚ) ^ ((h - 1) / 2)) :=
    (isModIntegral_neg_one p).pow _
  have h94_int : Rat.IsModIntegral p (9 / 4 : ℚ) := by
    rw [show (9 / 4 : ℚ) = (9 : ℤ) / (2 : ℚ) ^ 2 by norm_num]
    exact isModIntegral_const_div_two_pow hp3 9 2
  have h532_int : Rat.IsModIntegral p (5 / 32 : ℚ) := by
    rw [show (5 / 32 : ℚ) = (5 : ℤ) / (2 : ℚ) ^ 5 by norm_num]
    exact isModIntegral_const_div_two_pow hp3 5 5
  have h814_int : Rat.IsModIntegral p (81 / 4 : ℚ) := by
    rw [show (81 / 4 : ℚ) = (81 : ℤ) / (2 : ℚ) ^ 2 by norm_num]
    exact isModIntegral_const_div_two_pow hp3 81 2
  have h932_int : Rat.IsModIntegral p (9 / 32 : ℚ) := by
    rw [show (9 / 32 : ℚ) = (9 : ℤ) / (2 : ℚ) ^ 5 by norm_num]
    exact isModIntegral_const_div_two_pow hp3 9 5
  have h94_cast : ((9 / 4 : ℚ) : ZMod p) = (9 / 4 : ZMod p) := by
    simpa using ratCast_zmod_div_natCast (p := p) 9 (b := 4) (by decide)
      (coprime_two_pow_of_odd_prime (p := p) (by omega) 2)
  have h532_cast : ((5 / 32 : ℚ) : ZMod p) = (5 / 32 : ZMod p) := by
    simpa using ratCast_zmod_div_natCast (p := p) 5 (b := 32) (by decide)
      (coprime_two_pow_of_odd_prime (p := p) (by omega) 5)
  have h814_cast : ((81 / 4 : ℚ) : ZMod p) = (81 / 4 : ZMod p) := by
    simpa using ratCast_zmod_div_natCast (p := p) 81 (b := 4) (by decide)
      (coprime_two_pow_of_odd_prime (p := p) (by omega) 2)
  have h932_cast : ((9 / 32 : ℚ) : ZMod p) = (9 / 32 : ZMod p) := by
    simpa using ratCast_zmod_div_natCast (p := p) 9 (b := 32) (by decide)
      (coprime_two_pow_of_odd_prime (p := p) (by omega) 5)
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    obtain ⟨k, hk⟩ := hp_odd; omega
  rcases hp8 with h1 | h3 | h5 | h7
  · simp only [h1, ↓reduceIte]
    have hq := (qModEq_iff_ratCast_zmod_eq (Rat.isModIntegral_intCast p (sunDetMinus p))
      (h94_int.neg.mul (hb_n_int.pow 2))).mp (sunDetMinus_qModEq_of_mod_eight_eq_one hp h1)
    rw [Rat.cast_intCast, ratCast_zmod_mul h94_int.neg (hb_n_int.pow 2),
      ratCast_zmod_neg h94_int, h94_cast, ratCast_zmod_pow hb_n_int 2] at hq
    exact hq
  · simp only [h3, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have h24_int : Rat.IsModIntegral p (24 : ℚ) := by
      exact_mod_cast Rat.isModIntegral_natCast p 24
    have h5_int : Rat.IsModIntegral p (5 : ℚ) := by
      exact_mod_cast Rat.isModIntegral_natCast p 5
    have h24_cast : ((24 : ℚ) : ZMod p) = (24 : ZMod p) := by
      exact_mod_cast Rat.cast_natCast (α := ZMod p) 24
    have h5_cast : ((5 : ℚ) : ZMod p) = (5 : ZMod p) := by
      exact_mod_cast Rat.cast_natCast (α := ZMod p) 5
    have hlin_int : Rat.IsModIntegral p
        (24 * _root_.bernoulli (n + 1) - 5 * _root_.bernoulli (n - 1)) :=
      (h24_int.mul hb_add_int).sub (h5_int.mul hb_sub_int)
    have hq := (qModEq_iff_ratCast_zmod_eq (Rat.isModIntegral_intCast p (sunDetMinus p))
      (((hsign_int.mul h532_int).mul hb_sub_int).mul hlin_int)).mp
      (sunDetMinus_qModEq_of_mod_eight_eq_three hp h3)
    rw [Rat.cast_intCast, ratCast_zmod_mul ((hsign_int.mul h532_int).mul hb_sub_int) hlin_int,
      ratCast_zmod_mul (hsign_int.mul h532_int) hb_sub_int, ratCast_zmod_mul hsign_int h532_int,
      ratCast_zmod_pow (isModIntegral_neg_one p) ((h - 1) / 2), ratCast_zmod_neg_one, h532_cast,
      ratCast_zmod_sub (h24_int.mul hb_add_int) (h5_int.mul hb_sub_int),
      ratCast_zmod_mul h24_int hb_add_int, ratCast_zmod_mul h5_int hb_sub_int,
      h24_cast, h5_cast] at hq
    exact hq
  · simp only [h5, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 3 by decide, ↓reduceIte]
    have hq := (qModEq_iff_ratCast_zmod_eq (Rat.isModIntegral_intCast p (sunDetMinus p))
      (h814_int.neg.mul (hb_n_int.pow 2))).mp (sunDetMinus_qModEq_of_mod_eight_eq_five hp h5)
    rw [Rat.cast_intCast, ratCast_zmod_mul h814_int.neg (hb_n_int.pow 2),
      ratCast_zmod_neg h814_int, h814_cast, ratCast_zmod_pow hb_n_int 2] at hq
    exact hq
  · simp only [h7, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 3 by decide,
      show (7 : ℕ) ≠ 5 by decide, ↓reduceIte]
    have hq := (qModEq_iff_ratCast_zmod_eq (Rat.isModIntegral_intCast p (sunDetMinus p))
      ((hsign_int.mul h932_int).mul (hb_sub_int.pow 2))).mp
      (sunDetMinus_qModEq_of_mod_eight_eq_seven hp h7)
    rw [Rat.cast_intCast, ratCast_zmod_mul (hsign_int.mul h932_int) (hb_sub_int.pow 2),
      ratCast_zmod_mul hsign_int h932_int,
      ratCast_zmod_pow (isModIntegral_neg_one p) ((h - 1) / 2), ratCast_zmod_neg_one, h932_cast,
      ratCast_zmod_pow hb_sub_int 2] at hq
    exact hq

/-! ### 5. Divisibility Consequence for $p \equiv 1 \pmod{4}$ -/

/-- If $p > 5$ is a prime with $p \equiv 1 \pmod{4}$ and $B_{(p - 1) / 2} \equiv 0 \pmod{p}$ (such
as at counterexamples to the Ankeny--Artin--Chowla conjecture), then $p$ divides both $D_p^+$ and
$D_p^-$, refuting Sun's non-vanishing conjecture modulo $p$. -/
theorem dvd_sunDetPlus_and_sunDetMinus_of_qModEq_bernoulli_zero {p : ℕ} [Fact p.Prime]
    (hp : 5 < p) (hp4 : p % 4 = 1) (hB : Rat.QModEq p (_root_.bernoulli ((p - 1) / 2)) 0) :
    (p : ℤ) ∣ sunDetPlus p ∧ (p : ℤ) ∣ sunDetMinus p := by
  set n := (p - 1) / 2
  have hp3 : 3 < p := by omega
  have hb_int := isModIntegral_bernoulli_of_le_half_succ hp3 (by omega : n ≤ n + 1)
  have hb_sq : Rat.QModEq p (_root_.bernoulli n ^ 2) 0 := by
    simpa using hB.pow hb_int 2
  have h94_int : Rat.IsModIntegral p (9 / 4 : ℚ) := by
    rw [show (9 / 4 : ℚ) = (9 : ℤ) / (2 : ℚ) ^ 2 by norm_num]
    exact isModIntegral_const_div_two_pow hp3 9 2
  have h814_int : Rat.IsModIntegral p (81 / 4 : ℚ) := by
    rw [show (81 / 4 : ℚ) = (81 : ℤ) / (2 : ℚ) ^ 2 by norm_num]
    exact isModIntegral_const_div_two_pow hp3 81 2
  have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  have hplus_zero : Rat.QModEq p (sunDetPlus p : ℚ) ((0 : ℤ) : ℚ) := by
    rcases hp8 with h1 | h5
    · exact (sunDetPlus_qModEq_of_mod_eight_eq_one hp h1).trans
        (by simpa using hb_sq.mul_left h94_int.neg)
    · exact (sunDetPlus_qModEq_of_mod_eight_eq_five hp h5).trans
        (by simpa using hb_sq.mul_left h94_int)
  have hminus_zero : Rat.QModEq p (sunDetMinus p : ℚ) ((0 : ℤ) : ℚ) := by
    rcases hp8 with h1 | h5
    · exact (sunDetMinus_qModEq_of_mod_eight_eq_one hp h1).trans
        (by simpa using hb_sq.mul_left h94_int.neg)
    · exact (sunDetMinus_qModEq_of_mod_eight_eq_five hp h5).trans
        (by simpa using hb_sq.mul_left h814_int.neg)
  exact ⟨Int.modEq_zero_iff_dvd.mp (Rat.qModEq_intCast_iff.mp hplus_zero),
    Int.modEq_zero_iff_dvd.mp (Rat.qModEq_intCast_iff.mp hminus_zero)⟩

/-! ### 6. Concrete Intended-Domain Benchmarks and Sharpness at $p = 5$ -/

private lemma bernoulli_four_eq : _root_.bernoulli 4 = -1 / 30 := by
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide), _root_.bernoulli'_four]

private lemma bernoulli_six_eq : _root_.bernoulli 6 = 1 / 42 := by
  have h := _root_.sum_bernoulli 7
  have h3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h5 : _root_.bernoulli 5 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show (7 : ℕ) ≠ 1 by decide,
    ↓reduceIte] at h
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, h3, bernoulli_four_eq,
    h5] at h
  have hc0 : (Nat.choose 7 0 : ℚ) = 1 := by decide
  have hc1 : (Nat.choose 7 1 : ℚ) = 7 := by decide
  have hc2 : (Nat.choose 7 2 : ℚ) = 21 := by decide
  have hc4 : (Nat.choose 7 4 : ℚ) = 35 := by decide
  have hc6 : (Nat.choose 7 6 : ℚ) = 7 := by decide
  rw [hc0, hc1, hc2, hc4, hc6] at h
  linarith

private lemma bernoulli_eight_eq : _root_.bernoulli 8 = -1 / 30 := by
  have h := _root_.sum_bernoulli 9
  have h3 : _root_.bernoulli 3 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h5 : _root_.bernoulli 5 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h7 : _root_.bernoulli 7 = 0 := _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show (9 : ℕ) ≠ 1 by decide,
    ↓reduceIte] at h
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, h3, bernoulli_four_eq,
    h5, bernoulli_six_eq, h7] at h
  have hc0 : (Nat.choose 9 0 : ℚ) = 1 := by decide
  have hc1 : (Nat.choose 9 1 : ℚ) = 9 := by decide
  have hc2 : (Nat.choose 9 2 : ℚ) = 36 := by decide
  have hc4 : (Nat.choose 9 4 : ℚ) = 126 := by decide
  have hc6 : (Nat.choose 9 6 : ℚ) = 84 := by decide
  have hc8 : (Nat.choose 9 8 : ℚ) = 9 := by decide
  rw [hc0, hc1, hc2, hc4, hc6, hc8] at h
  linarith

/-- Concrete benchmark at $p = 7$ ($7 \equiv 7 \pmod{8}$, $7 \equiv 3 \pmod{4}$):
$D_7^+ = 12 \equiv 5 \pmod{7}$, $D_7^- = 4 \equiv 4 \pmod{7}$, and $h(-7) = 1$, matching
$(-1)^0 \frac{3}{8} B_2 B_4 = -\frac{1}{480} \equiv 5 \pmod{7}$ and
$(-1)^0 \frac{9}{32} B_2^2 = \frac{1}{128} \equiv 4 \pmod{7}$. -/
theorem sunDet_seven_benchmark :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    sunDetPlus 7 = 12 ∧
      sunDetPlus 7 % 7 = 5 ∧
      sunDetMinus 7 = 4 ∧
      sunDetMinus 7 % 7 = 4 ∧
      NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-((7 : ℕ) : ℤ))) 0) = 1 ∧
      Rat.QModEq 7 (sunDetPlus 7 : ℚ) (-1 / 480 : ℚ) ∧
      Rat.QModEq 7 (sunDetMinus 7 : ℚ) (1 / 128 : ℚ) := by
  intro _
  have hhalf := dirichlet_imagQuad_half_sum (p := 7) (by decide) (by decide)
  have hleg2 : legendreSym 7 2 = 1 := by decide
  have hsum : ∑ a ∈ Finset.Icc (1 : ℕ) ((7 - 1) / 2), legendreSym 7 (a : ℤ) = 1 := by decide
  rw [hleg2, hsum] at hhalf
  have hcn : NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-((7 : ℕ) : ℤ))) 0) = 1 := by
    have hcn_cast :
        (NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-((7 : ℕ) : ℤ))) 0) : ℤ) = 1 := by
      linarith
    exact_mod_cast hcn_cast
  have hplus_thm := sunDetPlus_qModEq_of_mod_four_eq_three (p := 7) (by decide) (by decide)
  have hminus_thm := sunDetMinus_qModEq_of_mod_eight_eq_seven (p := 7) (by decide) (by decide)
  rw [show (7 - 1) / 2 - 1 = 2 by decide, show (7 - 1) / 2 + 1 = 4 by decide,
    hcn, _root_.bernoulli_two, bernoulli_four_eq,
    show (-1 : ℚ) ^ ((1 - 1) / 2) * (3 / 8 : ℚ) * 6⁻¹ * (-1 / 30) = -1 / 480 by norm_num]
    at hplus_thm
  rw [show (7 - 1) / 2 - 1 = 2 by decide, hcn, _root_.bernoulli_two,
    show (-1 : ℚ) ^ ((1 - 1) / 2) * (9 / 32 : ℚ) * (6⁻¹ : ℚ) ^ 2 = 1 / 128 by norm_num]
    at hminus_thm
  exact ⟨by decide, by decide, by decide, by decide, hcn, hplus_thm, hminus_thm⟩

/-- Concrete benchmark at $p = 11$ ($11 \equiv 3 \pmod{8}$, $h(-11) = 1$):
$D_{11}^+ \equiv -\frac{1}{3360} \equiv 2 \pmod{11}$ and
$D_{11}^- \equiv -\frac{31}{8064} \equiv 2 \pmod{11}$. -/
theorem sunDet_eleven_benchmark :
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-((11 : ℕ) : ℤ))) 0) = 1 ∧
      Rat.QModEq 11 (sunDetPlus 11 : ℚ) (-1 / 3360 : ℚ) ∧
      Rat.QModEq 11 (sunDetMinus 11 : ℚ) (-31 / 8064 : ℚ) ∧
      sunDetPlus 11 % 11 = 2 ∧
      sunDetMinus 11 % 11 = 2 := by
  intro _
  have hhalf := dirichlet_imagQuad_half_sum (p := 11) (by decide) (by decide)
  have hleg2 : legendreSym 11 2 = -1 := by decide
  have hsum : ∑ a ∈ Finset.Icc (1 : ℕ) ((11 - 1) / 2), legendreSym 11 (a : ℤ) = 3 := by decide
  rw [hleg2, hsum] at hhalf
  have hcn : NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-((11 : ℕ) : ℤ))) 0) = 1 := by
    have hcn_cast :
        (NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-((11 : ℕ) : ℤ))) 0) : ℤ) = 1 := by
      linarith
    exact_mod_cast hcn_cast
  have hplus := sunDetPlus_qModEq_of_mod_four_eq_three (p := 11) (by decide) (by decide)
  have hminus := sunDetMinus_qModEq_of_mod_eight_eq_three (p := 11) (by decide) (by decide)
  rw [show (11 - 1) / 2 - 1 = 4 by decide, show (11 - 1) / 2 + 1 = 6 by decide,
    hcn, bernoulli_four_eq, bernoulli_six_eq,
    show (-1 : ℚ) ^ ((1 - 1) / 2) * (3 / 8 : ℚ) * (-1 / 30) * (1 / 42) = -1 / 3360 by norm_num]
    at hplus
  rw [show (11 - 1) / 2 - 1 = 4 by decide, show (11 - 1) / 2 + 1 = 6 by decide,
    hcn, bernoulli_four_eq, bernoulli_six_eq,
    show (-1 : ℚ) ^ ((1 - 1) / 2) * (5 / 32 : ℚ) * (-1 / 30) *
      (24 * (1 / 42 : ℚ) - 5 * (-1 / 30)) = -31 / 8064 by norm_num] at hminus
  have hp2 : Rat.QModEq 11 (-1 / 3360 : ℚ) ((2 : ℤ) : ℚ) := by norm_num [Rat.qModEq_iff]
  have hm2 : Rat.QModEq 11 (-31 / 8064 : ℚ) ((2 : ℤ) : ℚ) := by norm_num [Rat.qModEq_iff]
  have hp_rem : sunDetPlus 11 % 11 = (2 : ℤ) % 11 :=
    Rat.qModEq_intCast_iff.mp (Rat.QModEq.trans hplus hp2)
  have hm_rem : sunDetMinus 11 % 11 = (2 : ℤ) % 11 :=
    Rat.qModEq_intCast_iff.mp (Rat.QModEq.trans hminus hm2)
  exact ⟨hcn, hplus, hminus, by simpa using hp_rem, by simpa using hm_rem⟩

/-- Concrete benchmark at $p = 13$ ($13 \equiv 5 \pmod{8}$):
$D_{13}^+ \equiv \frac{1}{784} \equiv 10 \pmod{13}$ and
$D_{13}^- \equiv -\frac{9}{784} \equiv 1 \pmod{13}$. -/
theorem sunDet_thirteen_benchmark :
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    Rat.QModEq 13 (sunDetPlus 13 : ℚ) (1 / 784 : ℚ) ∧
      Rat.QModEq 13 (sunDetMinus 13 : ℚ) (-9 / 784 : ℚ) ∧
      sunDetPlus 13 % 13 = 10 ∧
      sunDetMinus 13 % 13 = 1 := by
  intro _
  have hplus := sunDetPlus_qModEq_of_mod_eight_eq_five (p := 13) (by decide) (by decide)
  have hminus := sunDetMinus_qModEq_of_mod_eight_eq_five (p := 13) (by decide) (by decide)
  rw [show (13 - 1) / 2 = 6 by decide, bernoulli_six_eq,
    show (9 / 4 : ℚ) * (1 / 42 : ℚ) ^ 2 = 1 / 784 by norm_num] at hplus
  rw [show (13 - 1) / 2 = 6 by decide, bernoulli_six_eq,
    show -(81 / 4 : ℚ) * (1 / 42 : ℚ) ^ 2 = -9 / 784 by norm_num] at hminus
  have hp10 : Rat.QModEq 13 (1 / 784 : ℚ) ((10 : ℤ) : ℚ) := by norm_num [Rat.qModEq_iff]
  have hm1 : Rat.QModEq 13 (-9 / 784 : ℚ) ((1 : ℤ) : ℚ) := by norm_num [Rat.qModEq_iff]
  have hp_rem : sunDetPlus 13 % 13 = (10 : ℤ) % 13 :=
    Rat.qModEq_intCast_iff.mp (Rat.QModEq.trans hplus hp10)
  have hm_rem : sunDetMinus 13 % 13 = (1 : ℤ) % 13 :=
    Rat.qModEq_intCast_iff.mp (Rat.QModEq.trans hminus hm1)
  exact ⟨hplus, hminus, by simpa using hp_rem, by simpa using hm_rem⟩

/-- Concrete benchmark at $p = 17$ ($17 \equiv 1 \pmod{8}$):
$D_{17}^+ \equiv -\frac{1}{400} \equiv 15 \pmod{17}$ and
$D_{17}^- \equiv -\frac{1}{400} \equiv 15 \pmod{17}$. -/
theorem sunDet_seventeen_benchmark :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    Rat.QModEq 17 (sunDetPlus 17 : ℚ) (-1 / 400 : ℚ) ∧
      Rat.QModEq 17 (sunDetMinus 17 : ℚ) (-1 / 400 : ℚ) ∧
      sunDetPlus 17 % 17 = 15 ∧
      sunDetMinus 17 % 17 = 15 := by
  intro _
  have hplus := sunDetPlus_qModEq_of_mod_eight_eq_one (p := 17) (by decide) (by decide)
  have hminus := sunDetMinus_qModEq_of_mod_eight_eq_one (p := 17) (by decide) (by decide)
  rw [show (17 - 1) / 2 = 8 by decide, bernoulli_eight_eq,
    show -(9 / 4 : ℚ) * (-1 / 30 : ℚ) ^ 2 = -1 / 400 by norm_num] at hplus hminus
  have h15 : Rat.QModEq 17 (-1 / 400 : ℚ) ((15 : ℤ) : ℚ) := by norm_num [Rat.qModEq_iff]
  have hp_rem : sunDetPlus 17 % 17 = (15 : ℤ) % 17 :=
    Rat.qModEq_intCast_iff.mp (Rat.QModEq.trans hplus h15)
  have hm_rem : sunDetMinus 17 % 17 = (15 : ℤ) % 17 :=
    Rat.qModEq_intCast_iff.mp (Rat.QModEq.trans hminus h15)
  exact ⟨hplus, hminus, by simpa using hp_rem, by simpa using hm_rem⟩

/-- Exact values at the boundary prime $p = 5$ ($5 \equiv 5 \pmod{8}$, $n = 2$):
$D_5^+ = -17 \equiv 3 \pmod{5}$ while $\frac{9}{4} B_2^2 = \frac{1}{16} \equiv 1 \pmod{5}$
(because $B_{n-1} = B_1 = -1/2 \ne 0$ when $n = 2$), whereas $D_5^- = 1$ and
$-\frac{81}{4} B_2^2 = -\frac{9}{16} \equiv 1 \pmod{5}$ (since $B_1(1/2) = 0$). -/
theorem sunDet_five_values :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    sunDetPlus 5 = -17 ∧
      sunDetPlus 5 % 5 = 3 ∧
      (9 / 4 : ℚ) * _root_.bernoulli ((5 - 1) / 2) ^ 2 = 1 / 16 ∧
      sunDetMinus 5 = 1 ∧
      -(81 / 4 : ℚ) * _root_.bernoulli ((5 - 1) / 2) ^ 2 = -9 / 16 := by
  intro _
  refine ⟨by decide, by decide, ?_, by decide, ?_⟩
  · rw [show (5 - 1) / 2 = 2 by decide, _root_.bernoulli_two]
    norm_num
  · rw [show (5 - 1) / 2 = 2 by decide, _root_.bernoulli_two]
    norm_num

/-- Sharpness of the hypothesis $5 < p$ for $D_p^+$: at $p = 5$ ($5 \equiv 5 \pmod{8}$),
$D_5^+ = -17 \equiv 3 \pmod{5}$ whereas $\frac{9}{4} B_{(5-1)/2}^2 = \frac{1}{16} \equiv 1
\pmod{5}$, so $D_5^+ \not\equiv \frac{9}{4} B_{(5-1)/2}^2 \pmod{5}$. -/
theorem not_sunDetPlus_qModEq_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ¬ Rat.QModEq 5 (sunDetPlus 5 : ℚ)
      ((9 / 4 : ℚ) * _root_.bernoulli ((5 - 1) / 2) ^ 2) := by
  intro _
  obtain ⟨hp, -, hb, -, -⟩ := sunDet_five_values
  rw [hp, hb]
  norm_num [Rat.qModEq_iff]

/-- At the boundary prime $p = 5$ ($5 \equiv 5 \pmod{8}$, $n = 2$), $B_1(1/2) = 0$ still holds so
$D_5^- = 1 \equiv -\frac{9}{16} = -\frac{81}{4} B_{(5-1)/2}^2 \pmod{5}$. -/
theorem sunDetMinus_qModEq_five :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    Rat.QModEq 5 (sunDetMinus 5 : ℚ)
      (-(81 / 4 : ℚ) * _root_.bernoulli ((5 - 1) / 2) ^ 2) := by
  intro _
  obtain ⟨-, -, -, hm, hb⟩ := sunDet_five_values
  rw [hm, hb]
  norm_num [Rat.qModEq_iff]

end Papers.arxiv_2609_23684
