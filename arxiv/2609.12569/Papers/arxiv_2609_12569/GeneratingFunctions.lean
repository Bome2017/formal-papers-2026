module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Abdelaidoum, El-Mehdi Mehiri, Hacène
   Belbachir, "Rotating-Memory Fibonacci Numbers and Periodic Tilings", arXiv:2609.12569,
   https://arxiv.org/abs/2609.12569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12569.Growth
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Generating Functions of Rotating-Memory Fibonacci Numbers (`arXiv:2609.12569`)

Rational ordinary generating functions for the rotating-memory Fibonacci sequences $R_n^{(k)}$
and complete complex factorization of the collapsed characteristic polynomial
$\chi_k(z) = z^k - c_k$ from Section 4.2 of `main.tex`
(`arXiv:2609.12569`).

Using the period-collapse recurrence $R_{n+k}^{(k)} = c_k R_n^{(k)}$ ($n \ge k$, $k \ge 2$) with
$c_k = 3 \cdot 2^{k-2}$, multiplying the formal generating series
$G_k(X) = \sum_{n \ge 0} R_n^{(k)} X^n$ by $1 - c_k X^k$ annihilates all coefficients of degree
at least $2k$, leaving the explicit numerator polynomial $P_k(X)$ of degree at most $2k - 1$. This
yields exact rational formulas in `PowerSeries`, `LaurentSeries`, and analytically on the disk
$\|z\| < \rho_k^{-1}$ over $\mathbb{C}$ (and $|x| < \rho_k^{-1}$ over $\mathbb{R}$), explicit
formulas for $k = 2, 3$ and $k \ge 4$ (both expanded and geometric-quotient forms), and the
factorization of $\chi_k$ over $\mathbb{C}$ into linear factors at the roots
$\rho_k e^{2\pi i j / k}$.

## Main declarations

* `RotatingMemoryFib.rmGeneratingSeries`, `RotatingMemoryFib.rmGeneratingSeries_def`,
  `RotatingMemoryFib.coeff_rmGeneratingSeries`,
  `RotatingMemoryFib.constantCoeff_rmGeneratingSeries`,
  `RotatingMemoryFib.map_rmGeneratingSeries`: ordinary generating series $G_k(X)$ and its
  coefficient and functoriality API.
* `RotatingMemoryFib.rmNumeratorPoly`, `RotatingMemoryFib.rmNumeratorPoly_def`,
  `RotatingMemoryFib.coeff_rmNumeratorPoly`, `RotatingMemoryFib.map_rmNumeratorPoly`,
  `RotatingMemoryFib.eval_rmNumeratorPoly`: numerator polynomial $P_k(X)$ and its coefficients.
* `RotatingMemoryFib.one_sub_periodMultiplier_mul_X_pow_mul_rmGeneratingSeries`,
  `RotatingMemoryFib.rmGeneratingSeries_eq_numerator_mul_invOfUnit`,
  `RotatingMemoryFib.rmGeneratingSeries_eq_numerator_mul_inv`,
  `RotatingMemoryFib.coe_rmGeneratingSeries_eq_div`,
  `RotatingMemoryFib.summable_rotatingMemoryFib_mul_pow_complex`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_complex`,
  `RotatingMemoryFib.tsum_rotatingMemoryFib_complex`,
  `RotatingMemoryFib.summable_rotatingMemoryFib_mul_pow_real`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_real`,
  `RotatingMemoryFib.tsum_rotatingMemoryFib_real`: algebraic and analytic rational generating
  function $G_k(x) = P_k(x) / (1 - c_k x^k)$ for all $k \ge 2$.
* `RotatingMemoryFib.rmNumeratorPoly_two`, `RotatingMemoryFib.rmNumeratorPoly_three`,
  `RotatingMemoryFib.rmGeneratingSeries_two`, `RotatingMemoryFib.rmGeneratingSeries_three`,
  `RotatingMemoryFib.coe_rmGeneratingSeries_two`, `RotatingMemoryFib.coe_rmGeneratingSeries_three`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_two_complex`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_two_real`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_three_complex`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_three_real`: small-period specializations for
  $k = 2$ and $k = 3$.
* `RotatingMemoryFib.rmNumeratorPoly_of_four_le`,
  `RotatingMemoryFib.one_sub_two_mul_X_mul_rmNumeratorPoly_of_four_le`,
  `RotatingMemoryFib.rmGeneratingSeries_of_four_le`,
  `RotatingMemoryFib.rmGeneratingSeries_of_four_le_geom`,
  `RotatingMemoryFib.coe_rmGeneratingSeries_of_four_le`,
  `RotatingMemoryFib.coe_rmGeneratingSeries_of_four_le_geom`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_of_four_le_complex`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_of_four_le_geom_complex`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_of_four_le_real`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_of_four_le_geom_real`: simplified rational
  generating functions for $k \ge 4$ in expanded and geometric-quotient forms.
* `RotatingMemoryFib.rmCollapsePoly_map_eq_prod`,
  `RotatingMemoryFib.rmFullPoly_map_eq_prod`: complete linear factorization of the collapsed and
  full characteristic polynomials over $\mathbb{C}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.12569`, Section 4.2, lines
697–874):
* Ordinary generating function $G_k(x)$: `RotatingMemoryFib.rmGeneratingSeries`.
* Theorem `\label{thm:general-gf}`:
  `RotatingMemoryFib.rmNumeratorPoly`,
  `RotatingMemoryFib.one_sub_periodMultiplier_mul_X_pow_mul_rmGeneratingSeries`,
  `RotatingMemoryFib.rmGeneratingSeries_eq_numerator_mul_invOfUnit`,
  `RotatingMemoryFib.rmGeneratingSeries_eq_numerator_mul_inv`,
  `RotatingMemoryFib.coe_rmGeneratingSeries_eq_div`,
  `RotatingMemoryFib.summable_rotatingMemoryFib_mul_pow_complex`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_complex`,
  `RotatingMemoryFib.summable_rotatingMemoryFib_mul_pow_real`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_real`,
  `RotatingMemoryFib.tsum_rotatingMemoryFib_real`.
* Corollary `\label{cor:gf-small}`:
  `RotatingMemoryFib.rmNumeratorPoly_two`, `RotatingMemoryFib.rmNumeratorPoly_three`,
  `RotatingMemoryFib.rmGeneratingSeries_two`, `RotatingMemoryFib.rmGeneratingSeries_three`,
  `RotatingMemoryFib.coe_rmGeneratingSeries_two`, `RotatingMemoryFib.coe_rmGeneratingSeries_three`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_two_complex`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_two_real`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_three_complex`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_three_real`.
* Theorem `\label{thm:gf-explicit}`:
  `RotatingMemoryFib.rmNumeratorPoly_of_four_le`,
  `RotatingMemoryFib.one_sub_two_mul_X_mul_rmNumeratorPoly_of_four_le`,
  `RotatingMemoryFib.rmGeneratingSeries_of_four_le`,
  `RotatingMemoryFib.rmGeneratingSeries_of_four_le_geom`,
  `RotatingMemoryFib.coe_rmGeneratingSeries_of_four_le`,
  `RotatingMemoryFib.coe_rmGeneratingSeries_of_four_le_geom`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_of_four_le_complex`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_of_four_le_geom_complex`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_of_four_le_real`,
  `RotatingMemoryFib.hasSum_rotatingMemoryFib_of_four_le_geom_real`.
* Equation `\eqref{eq:characteristic}` and complex root factorization (lines 851–874):
  `RotatingMemoryFib.rmCollapsePoly_map_eq_prod`, `RotatingMemoryFib.rmFullPoly_map_eq_prod`
  (complementing root-modulus results in `Papers.arxiv_2609_12569.Growth`).
-/

@[expose] public section

namespace Papers.arxiv_2609_12569.RotatingMemoryFib

/-! ### Ordinary Generating Series and Numerator Polynomial -/

section Definitions

/-- The ordinary generating function `∑ n ≥ 0, R_n^(k) * X ^ n` of the period-`k`
rotating-memory Fibonacci sequence as a formal power series over `R`. -/
def rmGeneratingSeries (R : Type*) [Semiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (rotatingMemoryFib k n : R)

/-- Explicit formula for `rmGeneratingSeries`. -/
theorem rmGeneratingSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    rmGeneratingSeries R k = PowerSeries.mk fun n ↦ (rotatingMemoryFib k n : R) :=
  rfl

/-- The `n`-th coefficient of `rmGeneratingSeries R k` is `(R_n^(k) : R)`. -/
@[simp, grind =]
theorem coeff_rmGeneratingSeries {R : Type*} [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n (rmGeneratingSeries R k) = (rotatingMemoryFib k n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `rmGeneratingSeries R k` is `0`. -/
@[simp, grind =]
theorem constantCoeff_rmGeneratingSeries {R : Type*} [Semiring R] (k : ℕ) :
    PowerSeries.constantCoeff (rmGeneratingSeries R k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rmGeneratingSeries,
    rotatingMemoryFib_zero, Nat.cast_zero]

/-- Pushing `rmGeneratingSeries R k` forward along a ring homomorphism `f : R →+* S` yields
`rmGeneratingSeries S k`. -/
@[simp]
theorem map_rmGeneratingSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k : ℕ) :
    (rmGeneratingSeries R k).map f = rmGeneratingSeries S k := by
  ext n
  simp

/-- The numerator polynomial
`P_k(X) = ∑ n ∈ range k, R_n^(k) * X ^ n + ∑ r ∈ range k, (R_{k+r}^(k) - c_k * R_r^(k)) * X ^ (k+r)`
appearing in the rational generating function `G_k(X) = P_k(X) / (1 - c_k * X ^ k)`. -/
noncomputable def rmNumeratorPoly (R : Type*) [CommRing R] (k : ℕ) : Polynomial R :=
  ∑ n ∈ Finset.range k, Polynomial.C (rotatingMemoryFib k n : R) * Polynomial.X ^ n +
    ∑ r ∈ Finset.range k,
      Polynomial.C
        ((rotatingMemoryFib k (k + r) : R) - periodMultiplier k * (rotatingMemoryFib k r : R)) *
        Polynomial.X ^ (k + r)

/-- Explicit formula for `rmNumeratorPoly`. -/
theorem rmNumeratorPoly_def (R : Type*) [CommRing R] (k : ℕ) :
    rmNumeratorPoly R k =
      ∑ n ∈ Finset.range k, Polynomial.C (rotatingMemoryFib k n : R) * Polynomial.X ^ n +
        ∑ r ∈ Finset.range k,
          Polynomial.C
            ((rotatingMemoryFib k (k + r) : R) -
              periodMultiplier k * (rotatingMemoryFib k r : R)) *
            Polynomial.X ^ (k + r) :=
  rfl

/-- The `m`-th coefficient of `rmNumeratorPoly R k` is `R_m^(k)` for `m < k`,
`R_m^(k) - c_k * R_{m - k}^(k)` for `k ≤ m < 2 * k`, and `0` for `2 * k ≤ m`. -/
@[simp, grind =]
theorem coeff_rmNumeratorPoly {R : Type*} [CommRing R] (k m : ℕ) :
    (rmNumeratorPoly R k).coeff m =
      if m < k then (rotatingMemoryFib k m : R)
      else if m < 2 * k then
        (rotatingMemoryFib k m : R) -
          (periodMultiplier k : R) * (rotatingMemoryFib k (m - k) : R)
      else 0 := by
  rw [rmNumeratorPoly_def, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff]
  have h1 :
      ∑ n ∈ Finset.range k,
          (Polynomial.C (rotatingMemoryFib k n : R) * Polynomial.X ^ n).coeff m =
        if m < k then (rotatingMemoryFib k m : R) else 0 := by
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have h2 :
      ∑ r ∈ Finset.range k,
          (Polynomial.C
              ((rotatingMemoryFib k (k + r) : R) -
                periodMultiplier k * (rotatingMemoryFib k r : R)) *
            Polynomial.X ^ (k + r)).coeff m =
        if k ≤ m ∧ m < 2 * k then
          (rotatingMemoryFib k m : R) -
            (periodMultiplier k : R) * (rotatingMemoryFib k (m - k) : R)
        else 0 := by
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hm
    · have hmem : m - k ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (m - k)]
      · have hmk : k + (m - k) = m := Nat.add_sub_of_le hm.1
        simp [hmk]
      · intro r _ hne
        have hne' : m ≠ k + r := by omega
        simp [hne']
      · intro hnot
        exact False.elim (hnot hmem)
    · refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrk : r < k := Finset.mem_range.mp hr
      have hne : m ≠ k + r := by omega
      simp [hne]
  rw [h1, h2]
  rcases lt_or_ge m k with hmk | hkm
  · have hnot : ¬ (k ≤ m ∧ m < 2 * k) := by omega
    simp [hmk, hnot]
  · rcases lt_or_ge m (2 * k) with hm2k | h2km
    · have hnot : ¬ m < k := by omega
      simp [hnot, hkm, hm2k]
    · have hnot1 : ¬ m < k := by omega
      have hnot2 : ¬ m < 2 * k := by omega
      simp [hnot1, hnot2]

/-- Mapping `rmNumeratorPoly R k` along a ring homomorphism `f : R →+* S` yields
`rmNumeratorPoly S k`. -/
@[simp]
theorem map_rmNumeratorPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (rmNumeratorPoly R k).map f = rmNumeratorPoly S k := by
  ext m
  simp only [Polynomial.coeff_map, coeff_rmNumeratorPoly]
  split_ifs <;> simp

/-- Evaluation formula for `rmNumeratorPoly R k` at `x : R`. -/
theorem eval_rmNumeratorPoly {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (rmNumeratorPoly R k).eval x =
      ∑ n ∈ Finset.range k, (rotatingMemoryFib k n : R) * x ^ n +
        ∑ r ∈ Finset.range k,
          ((rotatingMemoryFib k (k + r) : R) -
            (periodMultiplier k : R) * (rotatingMemoryFib k r : R)) * x ^ (k + r) := by
  simp only [rmNumeratorPoly_def, Polynomial.eval_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

end Definitions

/-! ### General Rational Generating Function -/

section GeneralGF

/-- Algebraic clearing identity in `PowerSeries R` for `k ≥ 2`:
`(1 - c_k * X ^ k) * G_k(X) = P_k(X)`. -/
theorem one_sub_periodMultiplier_mul_X_pow_mul_rmGeneratingSeries
    {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    (1 - PowerSeries.C (periodMultiplier k : R) * PowerSeries.X ^ k) *
        rmGeneratingSeries R k =
      (rmNumeratorPoly R k : PowerSeries R) := by
  ext m
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', coeff_rmGeneratingSeries, Polynomial.coeff_coe,
    coeff_rmNumeratorPoly]
  rcases lt_or_ge m k with hmk | hkm
  · have hnot : ¬ k ≤ m := by omega
    simp [hmk, hnot]
  · rcases lt_or_ge m (2 * k) with hm2k | h2km
    · have hnot : ¬ m < k := by omega
      simp [hkm, hnot, hm2k]
    · have hnot1 : ¬ m < k := by omega
      have hnot2 : ¬ m < 2 * k := by omega
      have hkm_ge : k ≤ m - k := by omega
      have hadd : (m - k) + k = m := Nat.sub_add_cancel hkm
      have hnat : rotatingMemoryFib k m = periodMultiplier k * rotatingMemoryFib k (m - k) := by
        simpa [hadd] using rotatingMemoryFib_add_period hk hkm_ge
      have hcast : (rotatingMemoryFib k m : R) =
          (periodMultiplier k : R) * (rotatingMemoryFib k (m - k) : R) := by
        rw [hnat, Nat.cast_mul]
      simp [hkm, hnot1, hnot2, hcast]

/-- Exact rational generating function in `PowerSeries R` over any commutative ring `R` for
`k ≥ 2`, using `PowerSeries.invOfUnit`. -/
theorem rmGeneratingSeries_eq_numerator_mul_invOfUnit
    {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    rmGeneratingSeries R k =
      (rmNumeratorPoly R k : PowerSeries R) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C (periodMultiplier k : R) * PowerSeries.X ^ k) 1 := by
  have hconst :
      PowerSeries.constantCoeff
          (1 - PowerSeries.C (periodMultiplier k : R) * PowerSeries.X ^ k) =
        ((1 : Rˣ) : R) := by
    simp [show k ≠ 0 by omega]
  have h :=
    congrArg
      (· * PowerSeries.invOfUnit
        (1 - PowerSeries.C (periodMultiplier k : R) * PowerSeries.X ^ k) 1)
      (one_sub_periodMultiplier_mul_X_pow_mul_rmGeneratingSeries (R := R) hk)
  rw [mul_right_comm, PowerSeries.mul_invOfUnit _ 1 hconst, one_mul] at h
  exact h

/-- Rational generating function in `PowerSeries K` over any field `K` for `k ≥ 2`. -/
theorem rmGeneratingSeries_eq_numerator_mul_inv
    {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) :
    rmGeneratingSeries K k =
      (rmNumeratorPoly K k : PowerSeries K) *
        (1 - PowerSeries.C (periodMultiplier k : K) * PowerSeries.X ^ k)⁻¹ := by
  have hk0 : k ≠ 0 := by omega
  have hconst :
      PowerSeries.constantCoeff
          (1 - PowerSeries.C (periodMultiplier k : K) * PowerSeries.X ^ k) ≠ 0 := by
    simp [hk0]
  refine (PowerSeries.eq_mul_inv_iff_mul_eq hconst).mpr ?_
  rw [mul_comm]
  exact one_sub_periodMultiplier_mul_X_pow_mul_rmGeneratingSeries hk

private lemma coe_one_sub_mul_X_pow_ne_zero {K : Type*} [Field K] (c : K) {k : ℕ} (hk : 1 ≤ k) :
    ((1 - PowerSeries.C c * PowerSeries.X ^ k : PowerSeries K) : LaurentSeries K) ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun f : LaurentSeries K ↦ f.coeff 0) h0
  have hk0 : k ≠ 0 := by omega
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
    HahnSeries.coeff_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hcoeff
  simp [hk0] at hcoeff

/-- Fraction-field rational generating function in `LaurentSeries K` over any field `K` for
`k ≥ 2`. -/
theorem coe_rmGeneratingSeries_eq_div
    {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) :
    (rmGeneratingSeries K k : LaurentSeries K) =
      ((rmNumeratorPoly K k : PowerSeries K) : LaurentSeries K) /
        ((1 - PowerSeries.C (periodMultiplier k : K) * PowerSeries.X ^ k : PowerSeries K) :
          LaurentSeries K) := by
  have hden :
      ((1 - PowerSeries.C (periodMultiplier k : K) * PowerSeries.X ^ k : PowerSeries K) :
        LaurentSeries K) ≠ 0 :=
    coe_one_sub_mul_X_pow_ne_zero _ (by omega)
  refine (eq_div_iff hden).mpr ?_
  rw [mul_comm, ← PowerSeries.coe_mul,
    one_sub_periodMultiplier_mul_X_pow_mul_rmGeneratingSeries hk]

private lemma norm_periodMultiplier_mul_pow_lt_one {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ‖z‖ < (growthRate k)⁻¹) :
    ‖(periodMultiplier k : ℂ) * z ^ k‖ < 1 := by
  have hrho_pos : 0 < growthRate k := growthRate_pos (by omega)
  have hmul_lt : growthRate k * ‖z‖ < 1 := by
    calc
      growthRate k * ‖z‖ < growthRate k * (growthRate k)⁻¹ :=
        mul_lt_mul_of_pos_left hz hrho_pos
      _ = 1 := mul_inv_cancel₀ hrho_pos.ne'
  have hnorm_eq : ‖(periodMultiplier k : ℂ) * z ^ k‖ = (growthRate k * ‖z‖) ^ k := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_natCast, norm_pow,
      ← growthRate_pow (by omega), mul_pow]
  rw [hnorm_eq]
  exact pow_lt_one₀ (mul_nonneg hrho_pos.le (norm_nonneg z)) hmul_lt (by omega)

private lemma one_sub_periodMultiplier_mul_pow_ne_zero_complex {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ‖z‖ < (growthRate k)⁻¹) :
    1 - (periodMultiplier k : ℂ) * z ^ k ≠ 0 := by
  intro h0
  have hlt := norm_periodMultiplier_mul_pow_lt_one hk hz
  have h1 : (periodMultiplier k : ℂ) * z ^ k = 1 := (sub_eq_zero.mp h0).symm
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- For `k ≥ 2` and `‖z‖ < (growthRate k)⁻¹`, the power series `∑ R_n^(k) * z ^ n` is summable
over `ℂ`. -/
theorem summable_rotatingMemoryFib_mul_pow_complex {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ‖z‖ < (growthRate k)⁻¹) :
    Summable fun n : ℕ ↦ (rotatingMemoryFib k n : ℂ) * z ^ n := by
  have hrho_pos : 0 < growthRate k := growthRate_pos (by omega)
  have hmul_lt : growthRate k * ‖z‖ < 1 := by
    calc growthRate k * ‖z‖ < growthRate k * (growthRate k)⁻¹ := mul_lt_mul_of_pos_left hz hrho_pos
      _ = 1 := mul_inv_cancel₀ hrho_pos.ne'
  let C : ℝ := (2 : ℝ) ^ k * rotatingMemoryFib k k / periodMultiplier k
  have hgeom : Summable fun n : ℕ ↦ C * (growthRate k * ‖z‖) ^ n :=
    (summable_geometric_of_lt_one (mul_nonneg hrho_pos.le (norm_nonneg z)) hmul_lt).mul_left C
  refine hgeom.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  refine (Filter.eventually_ge_atTop k).mono fun n hn ↦ ?_
  have hq : 1 ≤ n / k := Nat.div_pos hn (by omega)
  have hr : n % k < k := Nat.mod_lt n (by omega)
  have hdiv : n / k * k + n % k = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n k
  have hmod := rotatingMemoryFib_mul_add_eq_mul_growthRate_pow hk hq hr
  rw [hdiv] at hmod
  have hc_pos : (0 : ℝ) < periodMultiplier k := Nat.cast_pos.mpr (periodMultiplier_pos k)
  have hR_nonneg : (0 : ℝ) ≤ rotatingMemoryFib k k := Nat.cast_nonneg _
  have hC_bound :
      (2 : ℝ) ^ (n % k) * rotatingMemoryFib k k / (periodMultiplier k * growthRate k ^ (n % k)) ≤
        C := by
    rw [div_le_div_iff₀ (mul_pos hc_pos (pow_pos hrho_pos _)) hc_pos]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr.le) hR_nonneg)
      (le_mul_of_one_le_right hc_pos.le (one_le_pow₀ (one_le_growthRate k))) hc_pos.le
      (mul_nonneg (by positivity) hR_nonneg)
  have hfib_le : (rotatingMemoryFib k n : ℝ) ≤ C * growthRate k ^ n := by
    rw [hmod]; exact mul_le_mul_of_nonneg_right hC_bound (pow_nonneg hrho_pos.le n)
  calc
    ‖(rotatingMemoryFib k n : ℂ) * z ^ n‖ = (rotatingMemoryFib k n : ℝ) * ‖z‖ ^ n := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_natCast, norm_pow]
    _ ≤ (C * growthRate k ^ n) * ‖z‖ ^ n :=
      mul_le_mul_of_nonneg_right hfib_le (pow_nonneg (norm_nonneg z) n)
    _ = C * (growthRate k * ‖z‖) ^ n := by rw [mul_pow, mul_assoc]

/-- Analytic rational generating function over `ℂ`: for `k ≥ 2` and `‖z‖ < (growthRate k)⁻¹`,
`∑ R_n^(k) * z ^ n` converges to `(rmNumeratorPoly ℂ k).eval z / (1 - c_k * z ^ k)`. -/
theorem hasSum_rotatingMemoryFib_complex {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ‖z‖ < (growthRate k)⁻¹) :
    HasSum (fun n : ℕ ↦ (rotatingMemoryFib k n : ℂ) * z ^ n)
      ((rmNumeratorPoly ℂ k).eval z / (1 - (periodMultiplier k : ℂ) * z ^ k)) := by
  have hs := summable_rotatingMemoryFib_mul_pow_complex hk hz
  set f : ℕ → ℂ := fun n ↦ (rotatingMemoryFib k n : ℂ) * z ^ n
  set S : ℂ := ∑' n : ℕ, f n
  have hf : HasSum f S := hs.hasSum
  let g : ℕ → ℂ := fun m ↦
    if k ≤ m then (periodMultiplier k : ℂ) * (rotatingMemoryFib k (m - k) : ℂ) * z ^ m else 0
  have hshift : HasSum (fun n : ℕ ↦ g (n + k)) ((periodMultiplier k : ℂ) * z ^ k * S) := by
    have hg_eq :
        (fun n : ℕ ↦ g (n + k)) = fun n : ℕ ↦ ((periodMultiplier k : ℂ) * z ^ k) * f n := by
      ext n; simp only [g, f, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]; ring
    rw [hg_eq]; exact hf.mul_left _
  have hg_sum0 : ∑ m ∈ Finset.range k, g m = 0 := Finset.sum_eq_zero fun m hm ↦ by
    have hmk : ¬ k ≤ m := by simp only [Finset.mem_range] at hm; omega
    simp [g, hmk]
  have hg : HasSum g ((periodMultiplier k : ℂ) * z ^ k * S) := by
    rw [← hasSum_nat_add_iff' k, hg_sum0, sub_zero]; exact hshift
  have hdiff : HasSum (fun m ↦ f m - g m) ((1 - (periodMultiplier k : ℂ) * z ^ k) * S) := by
    have hS :
        S - (periodMultiplier k : ℂ) * z ^ k * S = (1 - (periodMultiplier k : ℂ) * z ^ k) * S :=
      by ring
    rw [← hS]; exact hf.sub hg
  have hfin : HasSum (fun m ↦ f m - g m) (∑ m ∈ Finset.range (2 * k), (f m - g m)) := by
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    have hkm : k ≤ m := by omega
    have hadd : (m - k) + k = m := Nat.sub_add_cancel hkm
    have hnat : rotatingMemoryFib k m = periodMultiplier k * rotatingMemoryFib k (m - k) := by
      simpa [hadd] using rotatingMemoryFib_add_period hk (by omega : k ≤ m - k)
    have hcast : (rotatingMemoryFib k m : ℂ) =
        (periodMultiplier k : ℂ) * (rotatingMemoryFib k (m - k) : ℂ) := by exact_mod_cast hnat
    simp [f, g, hkm, hcast]
  have heq : (1 - (periodMultiplier k : ℂ) * z ^ k) * S =
      ∑ m ∈ Finset.range (2 * k), (f m - g m) := hdiff.unique hfin
  have hpoly : ∑ m ∈ Finset.range (2 * k), (f m - g m) = (rmNumeratorPoly ℂ k).eval z := by
    rw [two_mul, Finset.sum_range_add, eval_rmNumeratorPoly]
    congr 1
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [f, g, show ¬ k ≤ n by simp only [Finset.mem_range] at hn; omega]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [f, g, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]; ring
  have hS_eq : S = (rmNumeratorPoly ℂ k).eval z / (1 - (periodMultiplier k : ℂ) * z ^ k) := by
    rw [hpoly] at heq
    exact eq_div_of_mul_eq (one_sub_periodMultiplier_mul_pow_ne_zero_complex hk hz)
      (by rw [mul_comm, heq])
  rwa [← hS_eq]

/-- `tsum` form of the analytic rational generating function over `ℂ` for `k ≥ 2` and
`‖z‖ < (growthRate k)⁻¹`. -/
theorem tsum_rotatingMemoryFib_complex {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ‖z‖ < (growthRate k)⁻¹) :
    ∑' n : ℕ, (rotatingMemoryFib k n : ℂ) * z ^ n =
      (rmNumeratorPoly ℂ k).eval z / (1 - (periodMultiplier k : ℂ) * z ^ k) :=
  (hasSum_rotatingMemoryFib_complex hk hz).tsum_eq

/-- Analytic rational generating function over `ℝ`: for `k ≥ 2` and `|x| < (growthRate k)⁻¹`,
`∑ R_n^(k) * x ^ n` converges to `(rmNumeratorPoly ℝ k).eval x / (1 - c_k * x ^ k)`. -/
theorem hasSum_rotatingMemoryFib_real {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : |x| < (growthRate k)⁻¹) :
    HasSum (fun n : ℕ ↦ (rotatingMemoryFib k n : ℝ) * x ^ n)
      ((rmNumeratorPoly ℝ k).eval x / (1 - (periodMultiplier k : ℝ) * x ^ k)) := by
  have hz : ‖(x : ℂ)‖ < (growthRate k)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hs := hasSum_rotatingMemoryFib_complex hk hz
  have hnum : (rmNumeratorPoly ℂ k).eval (x : ℂ) = (((rmNumeratorPoly ℝ k).eval x : ℝ) : ℂ) := by
    rw [← map_rmNumeratorPoly (algebraMap ℝ ℂ) k, Polynomial.eval_map, ← Complex.coe_algebraMap,
      Polynomial.eval₂_hom, Complex.coe_algebraMap]
  have hcast :
      (rmNumeratorPoly ℂ k).eval (x : ℂ) / (1 - (periodMultiplier k : ℂ) * (x : ℂ) ^ k) =
        (((rmNumeratorPoly ℝ k).eval x / (1 - (periodMultiplier k : ℝ) * x ^ k) : ℝ) : ℂ) := by
    rw [hnum]
    push_cast
    rfl
  rw [hcast] at hs
  have hre := Complex.reCLM.hasSum hs
  have hfn :
      (fun n : ℕ ↦ Complex.reCLM ((rotatingMemoryFib k n : ℂ) * (x : ℂ) ^ n)) =
        fun n : ℕ ↦ (rotatingMemoryFib k n : ℝ) * x ^ n := by
    ext n
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.reCLM_apply, Complex.ofReal_re]
  rw [hfn, Complex.reCLM_apply, Complex.ofReal_re] at hre
  exact hre

/-- For `k ≥ 2` and `|x| < (growthRate k)⁻¹`, the power series `∑ R_n^(k) * x ^ n` is summable
over `ℝ`. -/
theorem summable_rotatingMemoryFib_mul_pow_real {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : |x| < (growthRate k)⁻¹) :
    Summable fun n : ℕ ↦ (rotatingMemoryFib k n : ℝ) * x ^ n :=
  (hasSum_rotatingMemoryFib_real hk hx).summable

/-- `tsum` form of the analytic rational generating function over `ℝ` for `k ≥ 2` and
`|x| < (growthRate k)⁻¹`. -/
theorem tsum_rotatingMemoryFib_real {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx : |x| < (growthRate k)⁻¹) :
    ∑' n : ℕ, (rotatingMemoryFib k n : ℝ) * x ^ n =
      (rmNumeratorPoly ℝ k).eval x / (1 - (periodMultiplier k : ℝ) * x ^ k) :=
  (hasSum_rotatingMemoryFib_real hk hx).tsum_eq

end GeneralGF

/-! ### Small-Period Rational Generating Functions (`k = 2` and `k = 3`) -/

section SmallPeriodsGF

private lemma rotatingMemoryFib_two_val_three : rotatingMemoryFib 2 3 = 2 := by
  rw [rotatingMemoryFib_two_odd le_rfl (by decide)]
  simp

private lemma rotatingMemoryFib_three_val_two : rotatingMemoryFib 3 2 = 1 := by
  simpa using rotatingMemoryFib_initial_lt (k := 3) (n := 2) le_rfl le_rfl (by omega)

private lemma rotatingMemoryFib_three_val_four : rotatingMemoryFib 3 4 = 4 := by
  rw [rotatingMemoryFib_eq_two_mul_pred (by omega) (by omega) (by decide),
    rotatingMemoryFib_three_three]

private lemma rotatingMemoryFib_three_val_five : rotatingMemoryFib 3 5 = 8 := by
  rw [rotatingMemoryFib_eq_two_mul_pred (by omega) (by omega) (by decide),
    rotatingMemoryFib_three_val_four]

/-- Numerator polynomial for `k = 2`: `P_2(X) = X + X ^ 2 - X ^ 3`. -/
theorem rmNumeratorPoly_two {R : Type*} [CommRing R] :
    rmNumeratorPoly R 2 = Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 := by
  rw [rmNumeratorPoly_def, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceAdd, rotatingMemoryFib_zero, Nat.cast_zero, pow_zero, pow_one,
    rotatingMemoryFib_one, Nat.cast_one, rotatingMemoryFib_two_two, periodMultiplier_two,
    rotatingMemoryFib_two_val_three, Nat.cast_ofNat, mul_zero, mul_one, sub_zero, map_zero,
    map_one, one_mul, zero_add, add_zero, map_sub, Polynomial.C_ofNat]
  ring

/-- Numerator polynomial for `k = 3`:
`P_3(X) = X + X ^ 2 + 2 * X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5`. -/
theorem rmNumeratorPoly_three {R : Type*} [CommRing R] :
    rmNumeratorPoly R 3 =
      Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 4 +
        2 * Polynomial.X ^ 5 := by
  rw [rmNumeratorPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceAdd, rotatingMemoryFib_zero, Nat.cast_zero, pow_zero, pow_one,
    rotatingMemoryFib_one, Nat.cast_one, rotatingMemoryFib_three_val_two,
    rotatingMemoryFib_three_three, rotatingMemoryFib_three_val_four,
    rotatingMemoryFib_three_val_five, periodMultiplier_three, Nat.cast_ofNat, mul_zero, mul_one,
    sub_zero, map_zero, map_one, one_mul, zero_add, add_zero, map_sub, Polynomial.C_ofNat]
  ring

/-- Explicit rational generating function for `k = 2` in `PowerSeries K`. -/
theorem rmGeneratingSeries_two {K : Type*} [Field K] :
    rmGeneratingSeries K 2 =
      (PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3) *
        (1 - 3 * PowerSeries.X ^ 2)⁻¹ := by
  rw [rmGeneratingSeries_eq_numerator_mul_inv (K := K) le_rfl, rmNumeratorPoly_two,
    periodMultiplier_two]
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_pow,
    Nat.cast_ofNat, map_ofNat]

/-- Explicit rational generating function for `k = 3` in `PowerSeries K`. -/
theorem rmGeneratingSeries_three {K : Type*} [Field K] :
    rmGeneratingSeries K 3 =
      (PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4 +
          2 * PowerSeries.X ^ 5) *
        (1 - 6 * PowerSeries.X ^ 3)⁻¹ := by
  rw [rmGeneratingSeries_eq_numerator_mul_inv (K := K) (by omega), rmNumeratorPoly_three,
    periodMultiplier_three]
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X,
    Polynomial.coe_pow, Nat.cast_ofNat, map_ofNat]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_ofNat]

/-- Explicit fraction-field rational generating function for `k = 2` in `LaurentSeries K`. -/
theorem coe_rmGeneratingSeries_two {K : Type*} [Field K] :
    (rmGeneratingSeries K 2 : LaurentSeries K) =
      ((PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries K) :
          LaurentSeries K) /
        ((1 - 3 * PowerSeries.X ^ 2 : PowerSeries K) : LaurentSeries K) := by
  rw [coe_rmGeneratingSeries_eq_div (K := K) le_rfl, rmNumeratorPoly_two, periodMultiplier_two]
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_pow,
    Nat.cast_ofNat, map_ofNat]

/-- Explicit fraction-field rational generating function for `k = 3` in `LaurentSeries K`. -/
theorem coe_rmGeneratingSeries_three {K : Type*} [Field K] :
    (rmGeneratingSeries K 3 : LaurentSeries K) =
      ((PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4 +
          2 * PowerSeries.X ^ 5 : PowerSeries K) : LaurentSeries K) /
        ((1 - 6 * PowerSeries.X ^ 3 : PowerSeries K) : LaurentSeries K) := by
  rw [coe_rmGeneratingSeries_eq_div (K := K) (by omega), rmNumeratorPoly_three,
    periodMultiplier_three]
  simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X,
    Polynomial.coe_pow, Nat.cast_ofNat, map_ofNat]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_ofNat]

/-- Analytic rational generating function for `k = 2` over `ℂ` on `‖z‖ < (Real.sqrt 3)⁻¹`. -/
theorem hasSum_rotatingMemoryFib_two_complex {z : ℂ} (hz : ‖z‖ < (Real.sqrt 3)⁻¹) :
    HasSum (fun n : ℕ ↦ (rotatingMemoryFib 2 n : ℂ) * z ^ n)
      ((z + z ^ 2 - z ^ 3) / (1 - 3 * z ^ 2)) := by
  have hz' : ‖z‖ < (growthRate 2)⁻¹ := by
    rwa [growthRate_two_eq_sqrt_three]
  have hs := hasSum_rotatingMemoryFib_complex le_rfl hz'
  rw [rmNumeratorPoly_two, periodMultiplier_two] at hs
  simpa using hs

/-- Analytic rational generating function for `k = 2` over `ℝ` on `|x| < (Real.sqrt 3)⁻¹`. -/
theorem hasSum_rotatingMemoryFib_two_real {x : ℝ} (hx : |x| < (Real.sqrt 3)⁻¹) :
    HasSum (fun n : ℕ ↦ (rotatingMemoryFib 2 n : ℝ) * x ^ n)
      ((x + x ^ 2 - x ^ 3) / (1 - 3 * x ^ 2)) := by
  have hx' : |x| < (growthRate 2)⁻¹ := by
    rwa [growthRate_two_eq_sqrt_three]
  have hs := hasSum_rotatingMemoryFib_real le_rfl hx'
  rw [rmNumeratorPoly_two, periodMultiplier_two] at hs
  simpa using hs

/-- Analytic rational generating function for `k = 3` over `ℂ` on `‖z‖ < (growthRate 3)⁻¹`. -/
theorem hasSum_rotatingMemoryFib_three_complex {z : ℂ} (hz : ‖z‖ < (growthRate 3)⁻¹) :
    HasSum (fun n : ℕ ↦ (rotatingMemoryFib 3 n : ℂ) * z ^ n)
      ((z + z ^ 2 + 2 * z ^ 3 - 2 * z ^ 4 + 2 * z ^ 5) / (1 - 6 * z ^ 3)) := by
  have hs := hasSum_rotatingMemoryFib_complex (by omega) hz
  rw [rmNumeratorPoly_three, periodMultiplier_three] at hs
  simpa using hs

/-- Analytic rational generating function for `k = 3` over `ℝ` on `|x| < (growthRate 3)⁻¹`. -/
theorem hasSum_rotatingMemoryFib_three_real {x : ℝ} (hx : |x| < (growthRate 3)⁻¹) :
    HasSum (fun n : ℕ ↦ (rotatingMemoryFib 3 n : ℝ) * x ^ n)
      ((x + x ^ 2 + 2 * x ^ 3 - 2 * x ^ 4 + 2 * x ^ 5) / (1 - 6 * x ^ 3)) := by
  have hs := hasSum_rotatingMemoryFib_real (by omega) hx
  rw [rmNumeratorPoly_three, periodMultiplier_three] at hs
  simpa using hs

end SmallPeriodsGF

/-! ### Explicit Rational Generating Functions for `k ≥ 4` -/

section ExplicitGF

/-- Explicit numerator polynomial for `k ≥ 4`:
`P_k(X) = X + ∑ j ∈ Ico 2 k, 2^(j-2) X^j + 3*2^(k-4) X^k - 3*2^(k-3) X^(k+1)`. -/
theorem rmNumeratorPoly_of_four_le {R : Type*} [CommRing R] {k : ℕ} (hk : 4 ≤ k) :
    rmNumeratorPoly R k =
      Polynomial.X +
        ∑ j ∈ Finset.Ico 2 k, Polynomial.C ((2 : R) ^ (j - 2)) * Polynomial.X ^ j +
        Polynomial.C ((3 * 2 ^ (k - 4) : ℕ) : R) * Polynomial.X ^ k -
        Polynomial.C ((3 * 2 ^ (k - 3) : ℕ) : R) * Polynomial.X ^ (k + 1) := by
  rw [rmNumeratorPoly_def]
  have hrange0 : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hrange1 : Finset.Ico 1 k = insert 1 (Finset.Ico 2 k) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hsum1 :
      ∑ n ∈ Finset.range k, Polynomial.C (rotatingMemoryFib k n : R) * Polynomial.X ^ n =
        Polynomial.X +
          ∑ j ∈ Finset.Ico 2 k, Polynomial.C ((2 : R) ^ (j - 2)) * Polynomial.X ^ j := by
    rw [hrange0, Finset.sum_insert (by simp), hrange1, Finset.sum_insert (by simp)]
    simp only [rotatingMemoryFib_zero, Nat.cast_zero, map_zero, zero_mul, pow_zero, pow_one,
      rotatingMemoryFib_one, Nat.cast_one, map_one, one_mul, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjb := Finset.mem_Ico.mp hj
    rw [rotatingMemoryFib_initial_lt (k := k) (n := j) (by omega) hjb.1 (by omega)]
    push_cast; rfl
  have hsum2 :
      ∑ r ∈ Finset.range k,
          Polynomial.C
            ((rotatingMemoryFib k (k + r) : R) -
              periodMultiplier k * (rotatingMemoryFib k r : R)) *
            Polynomial.X ^ (k + r) =
        Polynomial.C ((3 * 2 ^ (k - 4) : ℕ) : R) * Polynomial.X ^ k -
          Polynomial.C ((3 * 2 ^ (k - 3) : ℕ) : R) * Polynomial.X ^ (k + 1) := by
    rw [hrange0, Finset.sum_insert (by simp), hrange1, Finset.sum_insert (by simp)]
    have htail :
        ∑ r ∈ Finset.Ico 2 k,
            Polynomial.C
              ((rotatingMemoryFib k (k + r) : R) -
                periodMultiplier k * (rotatingMemoryFib k r : R)) *
              Polynomial.X ^ (k + r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrb := Finset.mem_Ico.mp hr
      have hnat : rotatingMemoryFib k (k + r) = periodMultiplier k * rotatingMemoryFib k r := by
        rw [rotatingMemoryFib_period_add (by omega) hrb.2,
          rotatingMemoryFib_initial_lt (k := k) (n := r) (by omega) hrb.1 (by omega),
          periodMultiplier_eq_four_mul hk]
        conv_lhs => rw [show r = 2 + (r - 2) by omega, pow_add]
        ring
      have hcast : (rotatingMemoryFib k (k + r) : R) =
          (periodMultiplier k : R) * (rotatingMemoryFib k r : R) := by rw [hnat, Nat.cast_mul]
      rw [sub_eq_zero.mpr hcast, map_zero, zero_mul]
    have hr0 : (rotatingMemoryFib k k : R) -
        (periodMultiplier k : R) * (rotatingMemoryFib k 0 : R) = ((3 * 2 ^ (k - 4) : ℕ) : R) := by
      simp [rotatingMemoryFib_self_of_four_le hk]
    have hr1 : (rotatingMemoryFib k (k + 1) : R) -
        (periodMultiplier k : R) * (rotatingMemoryFib k 1 : R) = -((3 * 2 ^ (k - 3) : ℕ) : R) := by
      have hnat : rotatingMemoryFib k (k + 1) + 3 * 2 ^ (k - 3) = periodMultiplier k := by
        rw [rotatingMemoryFib_period_add (by omega) (by omega : 1 < k),
          periodMultiplier_eq_four_mul hk, rotatingMemoryFib_self_of_four_le hk,
          show k - 3 = (k - 4) + 1 by omega, pow_succ']
        ring
      have hcast : (rotatingMemoryFib k (k + 1) : R) + ((3 * 2 ^ (k - 3) : ℕ) : R) =
          (periodMultiplier k : R) := by rw [← Nat.cast_add, hnat]
      rw [rotatingMemoryFib_one, Nat.cast_one, mul_one]; linear_combination hcast
    rw [htail, add_zero, add_zero, hr0, hr1, map_neg, neg_mul, ← sub_eq_add_neg]
  rw [hsum1, hsum2]; ring

/-- Polynomial clearing identity for the geometric-quotient form (`k ≥ 4`):
`(1 - 2 * X) * P_k(X) = (1 - 2 * X) * X + X ^ 2 * (1 - (2 * X) ^ (k - 2)) +
  3 * 2 ^ (k - 4) * X ^ k * (1 - 2 * X) ^ 2`. -/
theorem one_sub_two_mul_X_mul_rmNumeratorPoly_of_four_le
    {R : Type*} [CommRing R] {k : ℕ} (hk : 4 ≤ k) :
    (1 - 2 * Polynomial.X) * rmNumeratorPoly R k =
      (1 - 2 * Polynomial.X) * Polynomial.X +
        Polynomial.X ^ 2 * (1 - (2 * Polynomial.X) ^ (k - 2)) +
        Polynomial.C ((3 * 2 ^ (k - 4) : ℕ) : R) * Polynomial.X ^ k *
          (1 - 2 * Polynomial.X) ^ 2 := by
  rw [rmNumeratorPoly_of_four_le hk]
  have hsum_eq :
      ∑ j ∈ Finset.Ico 2 k, Polynomial.C ((2 : R) ^ (j - 2)) * Polynomial.X ^ j =
        Polynomial.X ^ 2 * ∑ m ∈ Finset.range (k - 2), (2 * Polynomial.X) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - 2) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h₁ := Finset.mem_Ico.mp hj₁; have h₂ := Finset.mem_Ico.mp hj₂; omega
    · intro m hm
      exact ⟨m + 2, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩,
        by omega⟩
    · intro j hj
      have hj2 : j = 2 + (j - 2) := by have := Finset.mem_Ico.mp hj; omega
      conv_lhs => rw [hj2, pow_add, Nat.add_sub_cancel_left, map_pow, Polynomial.C_ofNat]
      rw [mul_pow]; ring
  have hgeom :
      (1 - 2 * (Polynomial.X : Polynomial R)) *
          ∑ m ∈ Finset.range (k - 2), (2 * (Polynomial.X : Polynomial R)) ^ m =
        1 - (2 * (Polynomial.X : Polynomial R)) ^ (k - 2) := by
    have h := geom_sum_mul (2 * (Polynomial.X : Polynomial R)) (k - 2)
    rw [show (1 - 2 * (Polynomial.X : Polynomial R)) *
          ∑ m ∈ Finset.range (k - 2), (2 * (Polynomial.X : Polynomial R)) ^ m =
        -((∑ m ∈ Finset.range (k - 2), (2 * (Polynomial.X : Polynomial R)) ^ m) *
          (2 * (Polynomial.X : Polynomial R) - 1)) by ring, h]
    ring
  have htail_eq :
      Polynomial.C ((3 * 2 ^ (k - 4) : ℕ) : R) * Polynomial.X ^ k -
          Polynomial.C ((3 * 2 ^ (k - 3) : ℕ) : R) * Polynomial.X ^ (k + 1) =
        Polynomial.C ((3 * 2 ^ (k - 4) : ℕ) : R) * Polynomial.X ^ k * (1 - 2 * Polynomial.X) := by
    have hnat : 3 * 2 ^ (k - 3) = 2 * (3 * 2 ^ (k - 4)) := by
      rw [show k - 3 = (k - 4) + 1 by omega, pow_succ']; ring
    have hcast : ((3 * 2 ^ (k - 3) : ℕ) : R) = 2 * ((3 * 2 ^ (k - 4) : ℕ) : R) := by
      rw [hnat, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast, map_mul, Polynomial.C_ofNat, pow_succ']; ring
  calc
    (1 - 2 * Polynomial.X) *
        (Polynomial.X +
          ∑ j ∈ Finset.Ico 2 k, Polynomial.C ((2 : R) ^ (j - 2)) * Polynomial.X ^ j +
          Polynomial.C ((3 * 2 ^ (k - 4) : ℕ) : R) * Polynomial.X ^ k -
          Polynomial.C ((3 * 2 ^ (k - 3) : ℕ) : R) * Polynomial.X ^ (k + 1))
        = (1 - 2 * Polynomial.X) * Polynomial.X +
            Polynomial.X ^ 2 *
              ((1 - 2 * Polynomial.X) * ∑ m ∈ Finset.range (k - 2), (2 * Polynomial.X) ^ m) +
            (1 - 2 * Polynomial.X) *
              (Polynomial.C ((3 * 2 ^ (k - 4) : ℕ) : R) * Polynomial.X ^ k -
                Polynomial.C ((3 * 2 ^ (k - 3) : ℕ) : R) * Polynomial.X ^ (k + 1)) := by
          rw [hsum_eq]; ring
    _ = (1 - 2 * Polynomial.X) * Polynomial.X +
          Polynomial.X ^ 2 * (1 - (2 * Polynomial.X) ^ (k - 2)) +
          Polynomial.C ((3 * 2 ^ (k - 4) : ℕ) : R) * Polynomial.X ^ k *
            (1 - 2 * Polynomial.X) ^ 2 := by rw [hgeom, htail_eq]; ring

private lemma coe_rmNumeratorPoly_of_four_le {R : Type*} [CommRing R] {k : ℕ} (hk : 4 ≤ k) :
    ((rmNumeratorPoly R k : Polynomial R) : PowerSeries R) =
      PowerSeries.X +
        ∑ j ∈ Finset.Ico 2 k, PowerSeries.C ((2 : R) ^ (j - 2)) * PowerSeries.X ^ j +
        PowerSeries.C ((3 * 2 ^ (k - 4) : ℕ) : R) * PowerSeries.X ^ k -
        PowerSeries.C ((3 * 2 ^ (k - 3) : ℕ) : R) * PowerSeries.X ^ (k + 1) := by
  rw [rmNumeratorPoly_of_four_le hk, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sub,
    map_add, map_add, map_sum, map_mul, map_mul, map_pow, map_pow]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C,
    Polynomial.coe_mul, Polynomial.coe_pow]

private lemma coe_rmNumeratorPoly_of_four_le_geom_powerSeries
    {K : Type*} [Field K] {k : ℕ} (hk : 4 ≤ k) :
    ((rmNumeratorPoly K k : Polynomial K) : PowerSeries K) =
      PowerSeries.X +
        PowerSeries.X ^ 2 * (1 - (2 * PowerSeries.X) ^ (k - 2)) *
          (1 - 2 * PowerSeries.X)⁻¹ +
        PowerSeries.C ((3 * 2 ^ (k - 4) : ℕ) : K) * PowerSeries.X ^ k *
          (1 - 2 * PowerSeries.X) := by
  have hconst : PowerSeries.constantCoeff (1 - 2 * (PowerSeries.X : PowerSeries K)) ≠ 0 := by simp
  have hcancel :
      (1 - 2 * (PowerSeries.X : PowerSeries K)) * (1 - 2 * (PowerSeries.X : PowerSeries K))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hconst
  have hmul :
      (1 - 2 * (PowerSeries.X : PowerSeries K)) *
          ((rmNumeratorPoly K k : Polynomial K) : PowerSeries K) =
        (1 - 2 * PowerSeries.X) *
          (PowerSeries.X +
            PowerSeries.X ^ 2 * (1 - (2 * PowerSeries.X) ^ (k - 2)) * (1 - 2 * PowerSeries.X)⁻¹ +
            PowerSeries.C ((3 * 2 ^ (k - 4) : ℕ) : K) * PowerSeries.X ^ k *
              (1 - 2 * PowerSeries.X)) := by
    have hpoly :
        (1 - 2 * (PowerSeries.X : PowerSeries K)) *
            ((rmNumeratorPoly K k : Polynomial K) : PowerSeries K) =
          (((1 - 2 * Polynomial.X) * rmNumeratorPoly K k : Polynomial K) : PowerSeries K) := by
      simp_rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      rw [map_mul, map_sub, map_one, map_mul, map_ofNat]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [hpoly, one_sub_two_mul_X_mul_rmNumeratorPoly_of_four_le hk,
      ← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [map_add, map_mul, map_sub, map_one, map_pow, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]
    have hmid :
        (PowerSeries.X : PowerSeries K) ^ 2 *
            (1 - (2 * (PowerSeries.X : PowerSeries K)) ^ (k - 2)) =
          (PowerSeries.X : PowerSeries K) ^ 2 *
              (1 - (2 * (PowerSeries.X : PowerSeries K)) ^ (k - 2)) *
            ((1 - 2 * (PowerSeries.X : PowerSeries K)) *
              (1 - 2 * (PowerSeries.X : PowerSeries K))⁻¹) := by
      rw [hcancel, mul_one]
    conv_lhs => rw [hmid]
    ring
  have hinv := congrArg ((1 - 2 * (PowerSeries.X : PowerSeries K))⁻¹ * ·) hmul
  simpa only [← mul_assoc, PowerSeries.inv_mul_cancel _ hconst, one_mul] using hinv

/-- Explicit rational generating function for `k ≥ 4` in `PowerSeries K` (expanded numerator). -/
theorem rmGeneratingSeries_of_four_le {K : Type*} [Field K] {k : ℕ} (hk : 4 ≤ k) :
    rmGeneratingSeries K k =
      (PowerSeries.X +
          ∑ j ∈ Finset.Ico 2 k, PowerSeries.C ((2 : K) ^ (j - 2)) * PowerSeries.X ^ j +
          PowerSeries.C ((3 * 2 ^ (k - 4) : ℕ) : K) * PowerSeries.X ^ k -
          PowerSeries.C ((3 * 2 ^ (k - 3) : ℕ) : K) * PowerSeries.X ^ (k + 1)) *
        (1 - PowerSeries.C ((3 * 2 ^ (k - 2) : ℕ) : K) * PowerSeries.X ^ k)⁻¹ := by
  rw [rmGeneratingSeries_eq_numerator_mul_inv (K := K) (by omega),
    coe_rmNumeratorPoly_of_four_le hk, periodMultiplier_def]

/-- Explicit rational generating function for `k ≥ 4` in `PowerSeries K` (geometric-quotient
numerator). -/
theorem rmGeneratingSeries_of_four_le_geom {K : Type*} [Field K] {k : ℕ} (hk : 4 ≤ k) :
    rmGeneratingSeries K k =
      (PowerSeries.X +
          PowerSeries.X ^ 2 * (1 - (2 * PowerSeries.X) ^ (k - 2)) *
            (1 - 2 * PowerSeries.X)⁻¹ +
          PowerSeries.C ((3 * 2 ^ (k - 4) : ℕ) : K) * PowerSeries.X ^ k *
            (1 - 2 * PowerSeries.X)) *
        (1 - PowerSeries.C ((3 * 2 ^ (k - 2) : ℕ) : K) * PowerSeries.X ^ k)⁻¹ := by
  rw [rmGeneratingSeries_eq_numerator_mul_inv (K := K) (by omega),
    coe_rmNumeratorPoly_of_four_le_geom_powerSeries hk, periodMultiplier_def]

/-- Explicit fraction-field rational generating function for `k ≥ 4` in `LaurentSeries K`
(expanded numerator). -/
theorem coe_rmGeneratingSeries_of_four_le {K : Type*} [Field K] {k : ℕ} (hk : 4 ≤ k) :
    (rmGeneratingSeries K k : LaurentSeries K) =
      ((PowerSeries.X +
            ∑ j ∈ Finset.Ico 2 k, PowerSeries.C ((2 : K) ^ (j - 2)) * PowerSeries.X ^ j +
            PowerSeries.C ((3 * 2 ^ (k - 4) : ℕ) : K) * PowerSeries.X ^ k -
            PowerSeries.C ((3 * 2 ^ (k - 3) : ℕ) : K) * PowerSeries.X ^ (k + 1) :
            PowerSeries K) : LaurentSeries K) /
        ((1 - PowerSeries.C ((3 * 2 ^ (k - 2) : ℕ) : K) * PowerSeries.X ^ k :
            PowerSeries K) : LaurentSeries K) := by
  rw [coe_rmGeneratingSeries_eq_div (K := K) (by omega), coe_rmNumeratorPoly_of_four_le hk,
    periodMultiplier_def]

/-- Explicit fraction-field rational generating function for `k ≥ 4` in `LaurentSeries K`
(geometric-quotient numerator). -/
theorem coe_rmGeneratingSeries_of_four_le_geom {K : Type*} [Field K] {k : ℕ} (hk : 4 ≤ k) :
    (rmGeneratingSeries K k : LaurentSeries K) =
      (((PowerSeries.X : PowerSeries K) : LaurentSeries K) +
          ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ 2 *
            ((1 - (2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K)) ^ (k - 2)) /
              (1 - 2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K))) +
          HahnSeries.C ((3 * 2 ^ (k - 4) : ℕ) : K) *
            ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ k *
            (1 - 2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K))) /
        (1 - HahnSeries.C ((3 * 2 ^ (k - 2) : ℕ) : K) *
          ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ k) := by
  have hconst2 : PowerSeries.constantCoeff (1 - 2 * (PowerSeries.X : PowerSeries K)) ≠ 0 := by
    simp
  have hinv2 :
      (((1 - 2 * (PowerSeries.X : PowerSeries K))⁻¹ : PowerSeries K) : LaurentSeries K) =
        (1 - 2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K))⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    have h1 :
        ((1 - 2 * (PowerSeries.X : PowerSeries K) : PowerSeries K) : LaurentSeries K) =
          1 - 2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K) := by
      rw [PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul, map_ofNat]
    rw [← h1, ← PowerSeries.coe_mul, PowerSeries.mul_inv_cancel _ hconst2, PowerSeries.coe_one]
  rw [coe_rmGeneratingSeries_eq_div (K := K) (by omega),
    coe_rmNumeratorPoly_of_four_le_geom_powerSeries hk, periodMultiplier_def]
  simp only [PowerSeries.coe_add, PowerSeries.coe_sub, PowerSeries.coe_mul, PowerSeries.coe_pow,
    PowerSeries.coe_one, PowerSeries.coe_C, map_ofNat]
  rw [hinv2,
    div_eq_mul_inv (1 - (2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K)) ^ (k - 2)),
    mul_assoc]

private lemma eval_rmNumeratorPoly_of_four_le_geom {K : Type*} [Field K] {k : ℕ} (hk : 4 ≤ k)
    {x : K} (hx2 : 1 - 2 * x ≠ 0) :
    (rmNumeratorPoly K k).eval x =
      x + x ^ 2 * ((1 - (2 * x) ^ (k - 2)) / (1 - 2 * x)) +
        ((3 * 2 ^ (k - 4) : ℕ) : K) * x ^ k * (1 - 2 * x) := by
  have hev :=
    congrArg (Polynomial.eval x) (one_sub_two_mul_X_mul_rmNumeratorPoly_of_four_le (R := K) hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C] at hev
  rw [← mul_right_inj' hx2, hev]
  field_simp [hx2]

/-- Analytic rational generating function over `ℂ` for `k ≥ 4` and `‖z‖ < (growthRate k)⁻¹`
(expanded numerator). -/
theorem hasSum_rotatingMemoryFib_of_four_le_complex {k : ℕ} (hk : 4 ≤ k) {z : ℂ}
    (hz : ‖z‖ < (growthRate k)⁻¹) :
    HasSum (fun n : ℕ ↦ (rotatingMemoryFib k n : ℂ) * z ^ n)
      ((z + ∑ j ∈ Finset.Ico 2 k, (2 : ℂ) ^ (j - 2) * z ^ j +
          ((3 * 2 ^ (k - 4) : ℕ) : ℂ) * z ^ k -
          ((3 * 2 ^ (k - 3) : ℕ) : ℂ) * z ^ (k + 1)) /
        (1 - ((3 * 2 ^ (k - 2) : ℕ) : ℂ) * z ^ k)) := by
  have hs := hasSum_rotatingMemoryFib_complex (by omega) hz
  rw [rmNumeratorPoly_of_four_le hk, periodMultiplier_def] at hs
  simpa only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hs

/-- Analytic rational generating function over `ℂ` for `k ≥ 4`, `‖z‖ < (growthRate k)⁻¹`, and
`1 - 2 * z ≠ 0` (geometric-quotient numerator). -/
theorem hasSum_rotatingMemoryFib_of_four_le_geom_complex {k : ℕ} (hk : 4 ≤ k) {z : ℂ}
    (hz : ‖z‖ < (growthRate k)⁻¹) (hz2 : 1 - 2 * z ≠ 0) :
    HasSum (fun n : ℕ ↦ (rotatingMemoryFib k n : ℂ) * z ^ n)
      ((z + z ^ 2 * ((1 - (2 * z) ^ (k - 2)) / (1 - 2 * z)) +
          ((3 * 2 ^ (k - 4) : ℕ) : ℂ) * z ^ k * (1 - 2 * z)) /
        (1 - ((3 * 2 ^ (k - 2) : ℕ) : ℂ) * z ^ k)) := by
  have hs := hasSum_rotatingMemoryFib_complex (by omega) hz
  rwa [eval_rmNumeratorPoly_of_four_le_geom hk hz2, periodMultiplier_def] at hs

/-- Analytic rational generating function over `ℝ` for `k ≥ 4` and `|x| < (growthRate k)⁻¹`
(expanded numerator). -/
theorem hasSum_rotatingMemoryFib_of_four_le_real {k : ℕ} (hk : 4 ≤ k) {x : ℝ}
    (hx : |x| < (growthRate k)⁻¹) :
    HasSum (fun n : ℕ ↦ (rotatingMemoryFib k n : ℝ) * x ^ n)
      ((x + ∑ j ∈ Finset.Ico 2 k, (2 : ℝ) ^ (j - 2) * x ^ j +
          ((3 * 2 ^ (k - 4) : ℕ) : ℝ) * x ^ k -
          ((3 * 2 ^ (k - 3) : ℕ) : ℝ) * x ^ (k + 1)) /
        (1 - ((3 * 2 ^ (k - 2) : ℕ) : ℝ) * x ^ k)) := by
  have hs := hasSum_rotatingMemoryFib_real (by omega) hx
  rw [rmNumeratorPoly_of_four_le hk, periodMultiplier_def] at hs
  simpa only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hs

/-- Analytic rational generating function over `ℝ` for `k ≥ 4`, `|x| < (growthRate k)⁻¹`, and
`1 - 2 * x ≠ 0` (geometric-quotient numerator). -/
theorem hasSum_rotatingMemoryFib_of_four_le_geom_real {k : ℕ} (hk : 4 ≤ k) {x : ℝ}
    (hx : |x| < (growthRate k)⁻¹) (hx2 : 1 - 2 * x ≠ 0) :
    HasSum (fun n : ℕ ↦ (rotatingMemoryFib k n : ℝ) * x ^ n)
      ((x + x ^ 2 * ((1 - (2 * x) ^ (k - 2)) / (1 - 2 * x)) +
          ((3 * 2 ^ (k - 4) : ℕ) : ℝ) * x ^ k * (1 - 2 * x)) /
        (1 - ((3 * 2 ^ (k - 2) : ℕ) : ℝ) * x ^ k)) := by
  have hs := hasSum_rotatingMemoryFib_real (by omega) hx
  rwa [eval_rmNumeratorPoly_of_four_le_geom hk hx2, periodMultiplier_def] at hs

end ExplicitGF

/-! ### Characteristic Polynomial Factorization Over `ℂ` -/

section CharacteristicFactorization

/-- Complete linear factorization of the collapsed characteristic polynomial
`rmCollapsePoly k = X ^ k - C c_k` over `ℂ` for `1 ≤ k`:
`χ_k(X) = ∏ j ∈ range k, (X - C (ρ_k * exp (2πi j / k)))`. -/
theorem rmCollapsePoly_map_eq_prod {k : ℕ} (hk : 1 ≤ k) :
    (rmCollapsePoly k).map (algebraMap ℤ ℂ) =
      ∏ j ∈ Finset.range k,
        (Polynomial.X -
          Polynomial.C ((growthRate k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j / k))) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / k)) k :=
    Complex.isPrimitiveRoot_exp k (by omega)
  have he : ((growthRate k : ℂ)) ^ k = (periodMultiplier k : ℂ) := by
    rw [← Complex.ofReal_pow, growthRate_pow hk, Complex.ofReal_natCast]
  have hprod := X_pow_sub_C_eq_prod hζ (by omega : 0 < k) he
  rw [rmCollapsePoly_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, map_natCast, hprod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_nat_mul, mul_comm]
  congr 2
  ring_nf

/-- Complete linear factorization of the full characteristic polynomial
`rmFullPoly k = X ^ k * rmCollapsePoly k` over `ℂ` for `1 ≤ k`. -/
theorem rmFullPoly_map_eq_prod {k : ℕ} (hk : 1 ≤ k) :
    (rmFullPoly k).map (algebraMap ℤ ℂ) =
      Polynomial.X ^ k *
        ∏ j ∈ Finset.range k,
          (Polynomial.X -
            Polynomial.C
              ((growthRate k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j / k))) := by
  rw [rmFullPoly_def, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    rmCollapsePoly_map_eq_prod hk]

end CharacteristicFactorization

end Papers.arxiv_2609_12569.RotatingMemoryFib
