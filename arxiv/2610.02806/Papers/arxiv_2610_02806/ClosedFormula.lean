module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio A. Agustín-Aquino, "The
   Wang--Sun Sum over Affine Derangements", arXiv:2610.02806, https://arxiv.org/abs/2610.02806.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.02806/README.md.
-/

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2610_02806.CotangentEvaluation
public import Papers.arxiv_2610_02806.Defs
public import Papers.arxiv_2610_02806.SubgroupsAndReduction

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed Expression for the Affine Wang--Sun Sum

This module formalizes Section 7 of Agustín-Aquino's paper on the Wang--Sun sum over affine
derangements: defining the Liu--Xin generating coefficients `rCoeff q t` via formal power series,
proving the closed cotangent block identity `cotSum_eq_closed` (and its real and rational versions
`cotSumReal_eq_closed`, `cotSumRat_eq_closed`) together with Liu--Xin's alternating cotangent
identity `altCotPowSum_two_mul_eq_closed`, and deducing the closed formula for the affine
Wang--Sun sum (`wangSunSum_eq_closed_formula` and `wangSunSumRat_eq_closed_formula`).

The closed-form proof of `cotSum_eq_closed` proceeds purely algebraically via partial fraction
decomposition in `ℂ[X]`, residue evaluation at primitive `σ`-th roots of unity, and coefficient
extraction in `ℂ⟦X⟧` against the Bernoulli polynomial generating function and `dSeries`.

## Main declarations

- `dSeries`, `uSeries`, `rCoeff`: the exponential divided-difference series `(exp A - 1) / X`,
  the even generating series `(1 / 2) * (exp ℚ + 1) / dSeries ℚ`, and the Liu--Xin coefficients
  `rCoeff q t` with `rCoeff_zero_right`, `uSeries_evalNegHom`, `rCoeff_generating`, and
  `eq_rCoeff_of_generating`.
- `cotSum_eq_closed`, `cotSumRat_eq_closed`, `cotSumReal_eq_closed`: closed formula for
  `C_\sigma` (`\sigma > 0` even) in `ℂ`, `ℚ`, and `ℝ`.
- `altCotPowSum_two_mul_eq_closed`: Liu--Xin's alternating cotangent identity for `\sigma = 2m`
  (`m ≥ 1`).
- `wangSunSum_eq_closed_formula`, `wangSunSumRat_eq_closed_formula`: closed formula for the
  affine Wang--Sun sum `S_n` over even `n`.

## Source correspondence

Formalizes Section 7 (lines 508--554) of Octavio A. Agustín-Aquino, *The Wang--Sun Sum over
Affine Derangements* (`arXiv:2610.02806`) under standard Lean axioms. Notice that the boundary
index `\sigma = 0` has `cotSum 0 = 0` whereas the closed-form sum evaluates to `-1`; all divisors
`\sigma \mid n` of positive even `n` satisfy `0 < \sigma`, so the closed-form cotangent lemmas
are stated for `0 < \sigma` and `Even \sigma`.
-/

@[expose] public section

namespace Papers.arxiv_2610_02806

open Polynomial

/-! ### Liu--Xin generating series and coefficients `rCoeff` -/

/-- The divided-difference exponential power series
`dSeries A = (exp A - 1) / X = \sum_{k \ge 0} \frac{1}{(k + 1)!} X^k`. -/
noncomputable def dSeries (A : Type*) [CommRing A] [Algebra ℚ A] : PowerSeries A :=
  PowerSeries.mk fun k ↦ algebraMap ℚ A (1 / ((k + 1).factorial : ℚ))

/-- Definitional unfolding of `dSeries`. -/
theorem dSeries_def (A : Type*) [CommRing A] [Algebra ℚ A] :
    dSeries A = PowerSeries.mk fun k ↦ algebraMap ℚ A (1 / ((k + 1).factorial : ℚ)) := rfl

/-- Coefficients of `dSeries A`. -/
@[simp]
theorem coeff_dSeries (A : Type*) [CommRing A] [Algebra ℚ A] (k : ℕ) :
    PowerSeries.coeff k (dSeries A) = algebraMap ℚ A (1 / ((k + 1).factorial : ℚ)) :=
  PowerSeries.coeff_mk k _

/-- The constant coefficient of `dSeries A` is `1`. -/
@[simp]
theorem constantCoeff_dSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.constantCoeff (dSeries A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dSeries]
  simp

/-- `dSeries A` is a unit in `PowerSeries A`. -/
theorem isUnit_dSeries (A : Type*) [CommRing A] [Algebra ℚ A] : IsUnit (dSeries A) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Fundamental relation `X * dSeries A = exp A - 1`. -/
theorem X_mul_dSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.X * dSeries A = PowerSeries.exp A - 1 := by
  ext n
  cases n with
  | zero =>
    simp
  | succ n =>
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_exp]

/-- Mapping `dSeries ℚ` along `algebraMap ℚ A` gives `dSeries A`. -/
theorem map_algebraMap_dSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    (dSeries ℚ).map (algebraMap ℚ A) = dSeries A := by
  ext k
  simp

/-- Over any `ℚ`-algebra field `A`, `dSeries A * (dSeries A)⁻¹ = 1`. -/
theorem mul_inv_dSeries (A : Type*) [Field A] [Algebra ℚ A] :
    dSeries A * (dSeries A)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel (dSeries A) (by simp)

/-- Over any `ℚ`-algebra field `A`, `(dSeries A)⁻¹ * dSeries A = 1`. -/
theorem inv_mul_dSeries (A : Type*) [Field A] [Algebra ℚ A] :
    (dSeries A)⁻¹ * dSeries A = 1 :=
  PowerSeries.inv_mul_cancel (dSeries A) (by simp)

/-- Mapping `(dSeries ℚ)⁻¹` along `algebraMap ℚ A` yields `(dSeries A)⁻¹` for a field `A`. -/
theorem map_inv_dSeries (A : Type*) [Field A] [Algebra ℚ A] :
    (dSeries ℚ)⁻¹.map (algebraMap ℚ A) = (dSeries A)⁻¹ := by
  have hmul : (dSeries ℚ)⁻¹.map (algebraMap ℚ A) * dSeries A = 1 := by
    rw [← map_algebraMap_dSeries A, ← map_mul, inv_mul_dSeries ℚ, map_one]
  calc
    (dSeries ℚ)⁻¹.map (algebraMap ℚ A)
        = (dSeries ℚ)⁻¹.map (algebraMap ℚ A) * (dSeries A * (dSeries A)⁻¹) := by
      rw [mul_inv_dSeries A, mul_one]
    _ = ((dSeries ℚ)⁻¹.map (algebraMap ℚ A) * dSeries A) * (dSeries A)⁻¹ := by ring
    _ = (dSeries A)⁻¹ := by rw [hmul, one_mul]

/-- The even generating series `uSeries = \frac{1}{2} (e^X + 1) / dSeries ℚ`. -/
noncomputable def uSeries : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.exp ℚ + 1) * (dSeries ℚ)⁻¹

/-- Definitional unfolding of `uSeries`. -/
theorem uSeries_def :
    uSeries = PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.exp ℚ + 1) * (dSeries ℚ)⁻¹ := rfl

/-- The constant coefficient of `uSeries` is `1`. -/
@[simp]
theorem constantCoeff_uSeries : PowerSeries.constantCoeff uSeries = 1 := by
  rw [uSeries_def, map_mul, map_mul, PowerSeries.constantCoeff_C, map_add,
    PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_inv,
    constantCoeff_dSeries]
  norm_num

private theorem evalNegHom_C (a : ℚ) :
    PowerSeries.evalNegHom (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · subst h
    simp
  · simp

private theorem evalNegHom_dSeries :
    PowerSeries.evalNegHom (dSeries ℚ) =
      dSeries ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
  have hexp := PowerSeries.exp_mul_exp_neg_eq_one (A := ℚ)
  have h1 : PowerSeries.X * (-PowerSeries.evalNegHom (dSeries ℚ)) =
      PowerSeries.X * (-(dSeries ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ))) := by
    calc
      PowerSeries.X * (-PowerSeries.evalNegHom (dSeries ℚ))
          = PowerSeries.evalNegHom (PowerSeries.X * dSeries ℚ) := by
        rw [map_mul, PowerSeries.evalNegHom_X]
        ring
      _ = PowerSeries.evalNegHom (PowerSeries.exp ℚ - 1) := by rw [X_mul_dSeries]
      _ = PowerSeries.evalNegHom (PowerSeries.exp ℚ) - 1 := by simp
      _ = PowerSeries.evalNegHom (PowerSeries.exp ℚ) -
            PowerSeries.exp ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by rw [hexp]
      _ = -(PowerSeries.exp ℚ - 1) * PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by ring
      _ = -(PowerSeries.X * dSeries ℚ) * PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
        rw [X_mul_dSeries]
      _ = PowerSeries.X * (-(dSeries ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ))) := by ring
  have h2 := PowerSeries.X_mul_cancel h1
  simpa using congrArg Neg.neg h2

private theorem evalNegHom_inv_dSeries :
    PowerSeries.evalNegHom ((dSeries ℚ)⁻¹) = PowerSeries.exp ℚ * (dSeries ℚ)⁻¹ := by
  have h1 : PowerSeries.evalNegHom (dSeries ℚ) * PowerSeries.evalNegHom ((dSeries ℚ)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_dSeries ℚ, map_one]
  rw [evalNegHom_dSeries] at h1
  have hexp : PowerSeries.exp ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ) = 1 :=
    PowerSeries.exp_mul_exp_neg_eq_one
  calc
    PowerSeries.evalNegHom ((dSeries ℚ)⁻¹)
        = (PowerSeries.exp ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ)) *
            ((dSeries ℚ)⁻¹ * dSeries ℚ) * PowerSeries.evalNegHom ((dSeries ℚ)⁻¹) := by
      rw [hexp, inv_mul_dSeries ℚ, one_mul, one_mul]
    _ = PowerSeries.exp ℚ * (dSeries ℚ)⁻¹ *
          (dSeries ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ) *
            PowerSeries.evalNegHom ((dSeries ℚ)⁻¹)) := by ring
    _ = PowerSeries.exp ℚ * (dSeries ℚ)⁻¹ := by rw [h1, mul_one]

/-- `uSeries` is an even formal power series: `evalNegHom uSeries = uSeries`. -/
theorem uSeries_evalNegHom : PowerSeries.evalNegHom uSeries = uSeries := by
  have hsum : PowerSeries.evalNegHom (PowerSeries.exp ℚ + 1) =
      (PowerSeries.exp ℚ + 1) * PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
    have hexp : PowerSeries.exp ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ) = 1 :=
      PowerSeries.exp_mul_exp_neg_eq_one
    rw [map_add, map_one]
    calc
      PowerSeries.evalNegHom (PowerSeries.exp ℚ) + 1
          = PowerSeries.evalNegHom (PowerSeries.exp ℚ) +
              PowerSeries.exp ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by rw [hexp]
      _ = (PowerSeries.exp ℚ + 1) * PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by ring
  rw [uSeries_def, map_mul, map_mul, evalNegHom_C, hsum, evalNegHom_inv_dSeries]
  have hexp : PowerSeries.exp ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ) = 1 :=
    PowerSeries.exp_mul_exp_neg_eq_one
  calc
    PowerSeries.C (1 / 2 : ℚ) * ((PowerSeries.exp ℚ + 1) *
        PowerSeries.evalNegHom (PowerSeries.exp ℚ)) * (PowerSeries.exp ℚ * (dSeries ℚ)⁻¹)
        = PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.exp ℚ + 1) * (dSeries ℚ)⁻¹ *
            (PowerSeries.exp ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ)) := by ring
    _ = PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.exp ℚ + 1) * (dSeries ℚ)⁻¹ := by
      rw [hexp, mul_one]

/-- All odd-degree coefficients of `uSeries ^ q` vanish. -/
theorem coeff_uSeries_pow_of_odd (q : ℕ) {k : ℕ} (hk : Odd k) :
    PowerSeries.coeff k (uSeries ^ q) = 0 := by
  have hev : PowerSeries.evalNegHom (uSeries ^ q) = uSeries ^ q := by
    rw [map_pow, uSeries_evalNegHom]
  have hcoeff := congrArg (PowerSeries.coeff k) hev
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, hk.neg_one_pow, neg_one_mul] at hcoeff
  linarith

/-- The Liu--Xin generating coefficients `r_{q,t}`, defined by
`(e^s + 1)^q / (e^s - 1)^q = 2^q \sum_{t \ge 0} r_{q,t} s^{2t - q}`. -/
noncomputable def rCoeff (q t : ℕ) : ℚ :=
  PowerSeries.coeff (2 * t) (uSeries ^ q)

/-- Definitional unfolding of `rCoeff`. -/
theorem rCoeff_def (q t : ℕ) :
    rCoeff q t = PowerSeries.coeff (2 * t) (uSeries ^ q) := rfl

/-- `rCoeff q 0 = 1` for every `q`. -/
@[simp]
theorem rCoeff_zero_right (q : ℕ) : rCoeff q 0 = 1 := by
  rw [rCoeff_def, mul_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    constantCoeff_uSeries, one_pow]

/-- `rCoeff 0 t` equals `1` at `t = 0` and `0` for `t ≥ 1`. -/
@[simp]
theorem rCoeff_zero_left (t : ℕ) : rCoeff 0 t = if t = 0 then 1 else 0 := by
  rw [rCoeff_def, pow_zero, PowerSeries.coeff_one]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- Explicit power series representation of `uSeries ^ q` in terms of `rCoeff q`. -/
theorem uSeries_pow_eq_mk (q : ℕ) :
    uSeries ^ q = PowerSeries.mk fun k ↦ if Even k then rCoeff q (k / 2) else 0 := by
  ext k
  rw [PowerSeries.coeff_mk]
  by_cases hk : Even k
  · rw [ite_eq_left hk, rCoeff_def, Nat.two_mul_div_two_of_even hk]
  · rw [ite_eq_right hk, coeff_uSeries_pow_of_odd q (Nat.not_even_iff_odd.mp hk)]

/-- Cleared-denominator generating identity for the Liu--Xin coefficients `rCoeff q t`:
`X^q (e^X + 1)^q = 2^q (\sum_{t \ge 0} r_{q,t} X^{2t}) (e^X - 1)^q`. -/
theorem rCoeff_generating (q : ℕ) :
    PowerSeries.X ^ q * (PowerSeries.exp ℚ + 1) ^ q =
      (2 : ℚ) ^ q •
        ((PowerSeries.mk fun k ↦ if Even k then rCoeff q (k / 2) else 0) *
          (PowerSeries.exp ℚ - 1) ^ q) := by
  rw [← uSeries_pow_eq_mk q, uSeries_def, ← X_mul_dSeries ℚ, PowerSeries.smul_eq_C_mul]
  have hhalf : PowerSeries.C ((2 : ℚ) ^ q) * (PowerSeries.C (1 / 2 : ℚ)) ^ q = 1 := by
    rw [← map_pow, ← map_mul]
    have hq : (2 : ℚ) ^ q * (1 / 2 : ℚ) ^ q = 1 := by
      rw [← mul_pow]
      norm_num
    rw [hq, map_one]
  have hdd : (dSeries ℚ)⁻¹ ^ q * dSeries ℚ ^ q = 1 := by
    rw [← mul_pow, inv_mul_dSeries ℚ, one_pow]
  calc
    PowerSeries.X ^ q * (PowerSeries.exp ℚ + 1) ^ q
        = (PowerSeries.C ((2 : ℚ) ^ q) * (PowerSeries.C (1 / 2 : ℚ)) ^ q) *
            ((dSeries ℚ)⁻¹ ^ q * (dSeries ℚ) ^ q) *
            (PowerSeries.X ^ q * (PowerSeries.exp ℚ + 1) ^ q) := by
      rw [hhalf, hdd, one_mul, one_mul]
    _ = PowerSeries.C ((2 : ℚ) ^ q) *
          ((PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.exp ℚ + 1) * (dSeries ℚ)⁻¹) ^ q *
            (PowerSeries.X * dSeries ℚ) ^ q) := by
      simp only [mul_pow]
      ring

/-- Uniqueness of `rCoeff q t`: any even power series satisfying the cleared generating relation
with `(e^X - 1)^q` has `2t`-th coefficient equal to `rCoeff q t`. -/
theorem eq_rCoeff_of_generating {q : ℕ} {f : PowerSeries ℚ}
    (hf : PowerSeries.X ^ q * (PowerSeries.exp ℚ + 1) ^ q =
      (2 : ℚ) ^ q • (f * (PowerSeries.exp ℚ - 1) ^ q)) (t : ℕ) :
    PowerSeries.coeff (2 * t) f = rCoeff q t := by
  have hgen := (rCoeff_generating q).symm.trans hf
  rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul] at hgen
  have h2ne : (2 : ℚ) ^ q ≠ 0 := pow_ne_zero q two_ne_zero
  have hC' := congrArg (PowerSeries.C ((2 : ℚ) ^ q)⁻¹ * ·) hgen
  simp only [← mul_assoc] at hC'
  rw [← map_mul, inv_mul_cancel₀ h2ne, map_one, one_mul, one_mul, ← X_mul_dSeries ℚ,
    mul_pow] at hC'
  have hd :
      ((PowerSeries.mk fun k ↦ if Even k then rCoeff q (k / 2) else 0) *
        (PowerSeries.X ^ q * dSeries ℚ ^ q)) * (dSeries ℚ)⁻¹ ^ q =
      (f * (PowerSeries.X ^ q * dSeries ℚ ^ q)) * (dSeries ℚ)⁻¹ ^ q :=
    congrArg (· * (dSeries ℚ)⁻¹ ^ q) hC'
  have hdd : dSeries ℚ ^ q * (dSeries ℚ)⁻¹ ^ q = 1 := by
    rw [← mul_pow, mul_inv_dSeries ℚ, one_pow]
  have hX : PowerSeries.X ^ q *
      (PowerSeries.mk fun k ↦ if Even k then rCoeff q (k / 2) else 0) =
      PowerSeries.X ^ q * f := by
    calc
      PowerSeries.X ^ q * (PowerSeries.mk fun k ↦ if Even k then rCoeff q (k / 2) else 0)
          = (PowerSeries.mk fun k ↦ if Even k then rCoeff q (k / 2) else 0) *
              PowerSeries.X ^ q * (dSeries ℚ ^ q * (dSeries ℚ)⁻¹ ^ q) := by
        rw [hdd, mul_one, mul_comm (PowerSeries.X ^ q)]
      _ = ((PowerSeries.mk fun k ↦ if Even k then rCoeff q (k / 2) else 0) *
            (PowerSeries.X ^ q * dSeries ℚ ^ q)) * (dSeries ℚ)⁻¹ ^ q := by ring
      _ = (f * (PowerSeries.X ^ q * dSeries ℚ ^ q)) * (dSeries ℚ)⁻¹ ^ q := hd
      _ = f * PowerSeries.X ^ q * (dSeries ℚ ^ q * (dSeries ℚ)⁻¹ ^ q) := by ring
      _ = PowerSeries.X ^ q * f := by rw [hdd, mul_one, mul_comm]
  have hfeq := PowerSeries.X_pow_mul_cancel hX
  rw [← hfeq, PowerSeries.coeff_mk, ite_eq_left (even_two_mul t), Nat.mul_div_right t zero_lt_two]

/-- Benchmark evaluation `rCoeff 2 1 = 1 / 6`. -/
theorem rCoeff_two_one : rCoeff 2 1 = 1 / 6 := by
  have hgen := congrArg (PowerSeries.coeff 4) (rCoeff_generating 2)
  have hanti2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hL : PowerSeries.coeff 4 (PowerSeries.X ^ 2 * (PowerSeries.exp ℚ + 1) ^ 2) = 3 := by
    have hsh := PowerSeries.coeff_X_pow_mul ((PowerSeries.exp ℚ + 1) ^ 2) 2 2
    rw [show 2 + 2 = 4 from rfl] at hsh
    rw [hsh, sq, PowerSeries.coeff_mul, hanti2]
    simp [PowerSeries.coeff_exp]
    norm_num
  have hR :
      PowerSeries.coeff 4
          ((2 : ℚ) ^ 2 •
            ((PowerSeries.mk fun k ↦ if Even k then rCoeff 2 (k / 2) else 0) *
              (PowerSeries.exp ℚ - 1) ^ 2)) =
        4 * (rCoeff 2 1 + 7 / 12) := by
    rw [PowerSeries.coeff_smul, smul_eq_mul, ← X_mul_dSeries ℚ, mul_pow, mul_left_comm]
    have hsh := PowerSeries.coeff_X_pow_mul
      ((PowerSeries.mk fun k ↦ if Even k then rCoeff 2 (k / 2) else 0) * dSeries ℚ ^ 2) 2 2
    rw [show 2 + 2 = 4 from rfl] at hsh
    rw [hsh, PowerSeries.coeff_mul, hanti2]
    have hc0 : PowerSeries.coeff 0 (dSeries ℚ ^ 2) = 1 := by
      simp [sq, PowerSeries.coeff_mul]
    have hc2 : PowerSeries.coeff 2 (dSeries ℚ ^ 2) = 7 / 12 := by
      rw [sq, PowerSeries.coeff_mul, hanti2]
      simp
      norm_num
    simp [hc0, hc2]
    ring
  rw [hL, hR] at hgen
  linarith

/-! ### Power-series identities for the closed cotangent block -/

private theorem X_mul_derivative_dSeries :
    PowerSeries.X * PowerSeries.derivative (dSeries ℂ) = PowerSeries.exp ℂ - dSeries ℂ := by
  have hd := congrArg PowerSeries.derivative (X_mul_dSeries ℂ)
  rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, map_sub,
    PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero] at hd
  have hsub : PowerSeries.X * PowerSeries.derivative (dSeries ℂ) + dSeries ℂ - dSeries ℂ =
      PowerSeries.exp ℂ - dSeries ℂ := congrArg (· - dSeries ℂ) hd
  simpa using hsub

private theorem coeff_exp_mul_inv_dSeries_pow_succ {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.exp ℂ * (dSeries ℂ)⁻¹ ^ (n + 1)) = 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv :
      PowerSeries.X * PowerSeries.derivative ((dSeries ℂ)⁻¹ ^ n) =
        -(n : ℂ) • (PowerSeries.exp ℂ * (dSeries ℂ)⁻¹ ^ (n + 1) - (dSeries ℂ)⁻¹ ^ n) := by
    rw [PowerSeries.derivative_pow, PowerSeries.derivative_inv']
    have hn_sub : n - 1 + 2 = n + 1 := by omega
    have hpow : (dSeries ℂ)⁻¹ ^ (n - 1) * ((dSeries ℂ)⁻¹ ^ 2) = (dSeries ℂ)⁻¹ ^ (n + 1) := by
      rw [← pow_add, hn_sub]
    have hpow_mul : (dSeries ℂ)⁻¹ ^ (n + 1) * dSeries ℂ = (dSeries ℂ)⁻¹ ^ n := by
      rw [pow_succ, mul_assoc, inv_mul_dSeries ℂ, mul_one]
    calc
      PowerSeries.X *
          ((n : PowerSeries ℂ) * (dSeries ℂ)⁻¹ ^ (n - 1) *
            (-(dSeries ℂ)⁻¹ ^ 2 * PowerSeries.derivative (dSeries ℂ)))
          = -(n : ℂ) •
              (((dSeries ℂ)⁻¹ ^ (n - 1) * (dSeries ℂ)⁻¹ ^ 2) *
                (PowerSeries.X * PowerSeries.derivative (dSeries ℂ))) := by
        rw [PowerSeries.smul_eq_C_mul]
        simp only [map_neg, map_natCast]
        ring
      _ = -(n : ℂ) • ((dSeries ℂ)⁻¹ ^ (n + 1) * (PowerSeries.exp ℂ - dSeries ℂ)) := by
        rw [hpow, X_mul_derivative_dSeries]
      _ = -(n : ℂ) • (PowerSeries.exp ℂ * (dSeries ℂ)⁻¹ ^ (n + 1) - (dSeries ℂ)⁻¹ ^ n) := by
        rw [mul_sub, hpow_mul, mul_comm ((dSeries ℂ)⁻¹ ^ (n + 1)) (PowerSeries.exp ℂ)]
  have hid :
      PowerSeries.exp ℂ * (dSeries ℂ)⁻¹ ^ (n + 1) =
        (dSeries ℂ)⁻¹ ^ n -
          (1 / (n : ℂ)) • (PowerSeries.X * PowerSeries.derivative ((dSeries ℂ)⁻¹ ^ n)) := by
    have hscale := congrArg (fun p : PowerSeries ℂ ↦ -(1 / (n : ℂ)) • p) hderiv
    rw [smul_smul, neg_mul, mul_neg, neg_neg, one_div_mul_cancel hnC, one_smul] at hscale
    calc
      PowerSeries.exp ℂ * (dSeries ℂ)⁻¹ ^ (n + 1)
          = (dSeries ℂ)⁻¹ ^ n +
              (PowerSeries.exp ℂ * (dSeries ℂ)⁻¹ ^ (n + 1) - (dSeries ℂ)⁻¹ ^ n) := by ring
      _ = (dSeries ℂ)⁻¹ ^ n +
            (-(1 / (n : ℂ))) • (PowerSeries.X * PowerSeries.derivative ((dSeries ℂ)⁻¹ ^ n)) := by
        rw [hscale]
      _ = (dSeries ℂ)⁻¹ ^ n -
            (1 / (n : ℂ)) • (PowerSeries.X * PowerSeries.derivative ((dSeries ℂ)⁻¹ ^ n)) := by
        rw [neg_smul, sub_eq_add_neg]
  rw [hid, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
  have hn_succ : n = (n - 1) + 1 := by omega
  conv_lhs =>
    arg 2
    arg 2
    rw [hn_succ, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
  have hadd : n - 1 + 1 = n := by omega
  rw [hadd, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  calc
    PowerSeries.coeff n ((dSeries ℂ)⁻¹ ^ n) -
        1 / (n : ℂ) * (PowerSeries.coeff n ((dSeries ℂ)⁻¹ ^ n) * (n : ℂ))
        = PowerSeries.coeff n ((dSeries ℂ)⁻¹ ^ n) -
            ((n : ℂ) * (1 / (n : ℂ))) * PowerSeries.coeff n ((dSeries ℂ)⁻¹ ^ n) := by ring
    _ = PowerSeries.coeff n ((dSeries ℂ)⁻¹ ^ n) - 1 * PowerSeries.coeff n ((dSeries ℂ)⁻¹ ^ n) := by
      rw [mul_one_div_cancel hnC]
    _ = 0 := by ring

private theorem aeval_bernoulli_eq_rat (j : ℕ) :
    Polynomial.aeval (1 / 2 : ℂ) ((1 / (j.factorial : ℚ)) • Polynomial.bernoulli j) =
      (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ℂ) / (j.factorial : ℂ) := by
  have hhalf : (1 / 2 : ℂ) = algebraMap ℚ ℂ (1 / 2 : ℚ) := by norm_num
  rw [map_smul, hhalf, Polynomial.aeval_algebraMap_apply, Algebra.smul_def, map_div₀, map_one,
    map_natCast, Polynomial.coe_aeval_eq_eval]
  simp only [eq_ratCast]
  ring

private theorem rescale_half_exp_mul_inv_dSeries :
    PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) * (dSeries ℂ)⁻¹ =
      PowerSeries.mk fun j ↦
        (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ℂ) / (j.factorial : ℂ) := by
  let B : PowerSeries ℂ :=
    PowerSeries.mk fun j ↦ Polynomial.aeval (1 / 2 : ℂ)
      ((1 / (j.factorial : ℚ)) • Polynomial.bernoulli j)
  have hbg := Polynomial.bernoulli_generating_function (A := ℂ) (1 / 2 : ℂ)
  change B * (PowerSeries.exp ℂ - 1) = PowerSeries.X * PowerSeries.rescale (1 / 2 : ℂ)
    (PowerSeries.exp ℂ) at hbg
  rw [← X_mul_dSeries ℂ] at hbg
  have hcancel : PowerSeries.X * (B * dSeries ℂ) =
      PowerSeries.X * PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) := by
    calc
      PowerSeries.X * (B * dSeries ℂ) = B * (PowerSeries.X * dSeries ℂ) := by ring
      _ = PowerSeries.X * PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) := hbg
  have hmul : B * dSeries ℂ = PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) :=
    PowerSeries.X_mul_cancel hcancel
  calc
    PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) * (dSeries ℂ)⁻¹
        = (B * dSeries ℂ) * (dSeries ℂ)⁻¹ := by rw [hmul]
    _ = B * (dSeries ℂ * (dSeries ℂ)⁻¹) := by ring
    _ = B := by rw [mul_inv_dSeries ℂ, mul_one]
    _ = PowerSeries.mk fun j ↦
          (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ℂ) / (j.factorial : ℂ) := by
      ext j
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, aeval_bernoulli_eq_rat]

private theorem exp_pow_div_two_mul_inv_rescale_dSeries {σ : ℕ} (hσ : Even σ) :
    PowerSeries.exp ℂ ^ (σ / 2) * (PowerSeries.rescale (σ : ℂ) (dSeries ℂ))⁻¹ =
      PowerSeries.mk fun j ↦
        (σ : ℂ) ^ j *
          ((((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ℂ) / (j.factorial : ℂ)) := by
  obtain ⟨m, hm⟩ := hσ
  have hm_half : σ / 2 = m := by omega
  have hσ_eq : (σ : ℂ) * (1 / 2 : ℂ) = (m : ℂ) := by
    have hnat : σ = 2 * m := by omega
    rw [hnat]
    push_cast
    ring
  have hexp : PowerSeries.exp ℂ ^ (σ / 2) =
      PowerSeries.rescale (σ : ℂ) (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ)) := by
    rw [hm_half, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale,
      mul_comm (1 / 2 : ℂ), hσ_eq]
  have hconst_res : PowerSeries.constantCoeff (PowerSeries.rescale (σ : ℂ) (dSeries ℂ)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_dSeries]
    exact one_ne_zero
  have hinv_res : (PowerSeries.rescale (σ : ℂ) (dSeries ℂ))⁻¹ =
      PowerSeries.rescale (σ : ℂ) ((dSeries ℂ)⁻¹) := by
    have hmul : PowerSeries.rescale (σ : ℂ) (dSeries ℂ) *
        PowerSeries.rescale (σ : ℂ) ((dSeries ℂ)⁻¹) = 1 := by
      rw [← map_mul, mul_inv_dSeries ℂ, map_one]
    calc
      (PowerSeries.rescale (σ : ℂ) (dSeries ℂ))⁻¹
          = (PowerSeries.rescale (σ : ℂ) (dSeries ℂ))⁻¹ *
              (PowerSeries.rescale (σ : ℂ) (dSeries ℂ) *
                PowerSeries.rescale (σ : ℂ) ((dSeries ℂ)⁻¹)) := by rw [hmul, mul_one]
      _ = ((PowerSeries.rescale (σ : ℂ) (dSeries ℂ))⁻¹ *
            PowerSeries.rescale (σ : ℂ) (dSeries ℂ)) *
            PowerSeries.rescale (σ : ℂ) ((dSeries ℂ)⁻¹) := by ring
      _ = PowerSeries.rescale (σ : ℂ) ((dSeries ℂ)⁻¹) := by
        rw [PowerSeries.inv_mul_cancel _ hconst_res, one_mul]
  rw [hexp, hinv_res, ← map_mul, rescale_half_exp_mul_inv_dSeries, PowerSeries.rescale_mk]

private theorem exp_add_one_pow_mul_inv_dSeries_pow (σ : ℕ) :
    (PowerSeries.exp ℂ + 1) ^ σ * (dSeries ℂ ^ σ)⁻¹ =
      (2 : ℂ) ^ σ • (uSeries ^ σ).map (algebraMap ℚ ℂ) := by
  have hpow_inv : (dSeries ℂ ^ σ)⁻¹ = (dSeries ℂ)⁻¹ ^ σ := (PowerSeries.inv_pow (dSeries ℂ) σ).symm
  have hu_map : uSeries.map (algebraMap ℚ ℂ) =
      PowerSeries.C (1 / 2 : ℂ) * (PowerSeries.exp ℂ + 1) * (dSeries ℂ)⁻¹ := by
    rw [uSeries_def, map_mul, map_mul, map_add, map_one, PowerSeries.map_C, PowerSeries.map_exp,
      map_inv_dSeries ℂ]
    norm_num
  rw [hpow_inv, map_pow, hu_map, PowerSeries.smul_eq_C_mul]
  have h2half : PowerSeries.C ((2 : ℂ) ^ σ) * (PowerSeries.C (1 / 2 : ℂ)) ^ σ = 1 := by
    rw [← map_pow, ← map_mul]
    have hq : (2 : ℂ) ^ σ * (1 / 2 : ℂ) ^ σ = 1 := by
      rw [← mul_pow]
      norm_num
    rw [hq, map_one]
  calc
    (PowerSeries.exp ℂ + 1) ^ σ * (dSeries ℂ)⁻¹ ^ σ
        = (PowerSeries.C ((2 : ℂ) ^ σ) * (PowerSeries.C (1 / 2 : ℂ)) ^ σ) *
            ((PowerSeries.exp ℂ + 1) ^ σ * (dSeries ℂ)⁻¹ ^ σ) := by rw [h2half, one_mul]
    _ = PowerSeries.C ((2 : ℂ) ^ σ) *
          (PowerSeries.C (1 / 2 : ℂ) * (PowerSeries.exp ℂ + 1) * (dSeries ℂ)⁻¹) ^ σ := by
      simp only [mul_pow]
      ring

/-! ### Partial fraction decomposition and closed cotangent block -/

private theorem X_pow_sub_one_eq_prod {σ : ℕ} (hσ_pos : 0 < σ) {ω : ℂ}
    (hω : IsPrimitiveRoot ω σ) :
    (Polynomial.X : ℂ[X]) ^ σ - 1 =
      ∏ r ∈ Finset.range σ, (Polynomial.X - Polynomial.C (ω ^ r)) := by
  let P : ℂ[X] := Polynomial.X ^ σ - 1
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 1 hσ_pos.ne'
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = σ := by
    dsimp [P]
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  let S : Finset ℂ := (Finset.range σ).image (fun r ↦ ω ^ r)
  have hinj : Set.InjOn (fun r ↦ ω ^ r) (Finset.range σ : Set ℕ) := hω.injOn_pow
  have hS_card : S.card = σ := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hS_roots : ∀ z ∈ S, P.eval z = 0 := by
    intro z hz
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
    dsimp [P]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      ← pow_mul, mul_comm r σ, pow_mul, hω.pow_eq_one, one_pow, sub_self]
  have hP_roots : P.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS_roots (by rw [hP_deg, hS_card]) hP_ne
  have hroots_card : P.roots.card = P.natDegree := by
    rw [hP_roots, Finset.card_val, hS_card, hP_deg]
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots_card
  rw [hP_monic.leadingCoeff, map_one, one_mul, hP_roots] at hfac
  have hprod_eq : (S.val.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
      ∏ r ∈ Finset.range σ, (Polynomial.X - Polynomial.C (ω ^ r)) := by
    rw [← Finset.prod_eq_multiset_prod, Finset.prod_image (fun a ha b hb h ↦ hinj ha hb h)]
  rw [← hprod_eq]
  exact hfac.symm

private theorem prod_Ico_eq_X_pow_sub_one {σ : ℕ} (hσ_pos : 0 < σ) {ω : ℂ}
    (hω : IsPrimitiveRoot ω σ) :
    (Polynomial.X - 1) * ∏ r ∈ Finset.Ico 1 σ, (Polynomial.X - Polynomial.C (ω ^ r)) =
      (Polynomial.X : ℂ[X]) ^ σ - 1 := by
  have hrange : Finset.range σ = insert 0 (Finset.Ico 1 σ) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [X_pow_sub_one_eq_prod hσ_pos hω, hrange, Finset.prod_insert (by simp)]
  simp

private theorem cotSum_eq_neg_coeff_partialFraction {σ : ℕ} (hσ_pos : 0 < σ) (hσ : Even σ) :
    ∃ A : ℂ[X], ∃ c : ℕ → ℂ,
      A.natDegree ≤ σ ∧
      cotSum σ = -A.coeff σ ∧
      Polynomial.C (σ : ℂ) * Polynomial.X ^ (σ / 2 - 1) * (Polynomial.X + 1) ^ σ =
        A * ∏ r ∈ Finset.Ico 1 σ,
              (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I / σ) ^ r)) +
          ∑ r ∈ Finset.Ico 1 σ,
            Polynomial.C (c r) * (Polynomial.X - 1) ^ (σ + 1) *
              ∏ j ∈ (Finset.Ico 1 σ).erase r,
                (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I / σ) ^ j)) := by
  let m : ℕ := σ / 2
  have hm_pos : 1 ≤ m := by
    obtain ⟨k, hk⟩ := hσ
    omega
  have hσ_eq : σ = 2 * m := by
    obtain ⟨k, hk⟩ := hσ
    omega
  have hσ2 : 2 ≤ σ := by omega
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / σ)
  have hω : IsPrimitiveRoot ω σ := Complex.isPrimitiveRoot_exp σ hσ_pos.ne'
  have hω_m : ω ^ m = -1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (2 * Real.pi * Complex.I / σ) = Real.pi * Complex.I := by
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hσ_cast : (σ : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hσ_eq
      rw [hσ_cast]
      field_simp [hmC]
    rw [harg, Complex.exp_pi_mul_I]
  let g : ℕ → ℂ[X] := fun r ↦
    if r = 0 then (Polynomial.X - 1) ^ (σ + 1) else Polynomial.X - Polynomial.C (ω ^ r)
  let s : Finset ℕ := Finset.range σ
  have hg_monic : ∀ r ∈ s, (g r).Monic := by
    intro r _
    dsimp [g]
    split_ifs
    · exact (Polynomial.monic_X_sub_C 1).pow (σ + 1)
    · exact Polynomial.monic_X_sub_C (ω ^ r)
  have hg_cop : Set.Pairwise (s : Set ℕ) fun i j ↦ IsCoprime (g i) (g j) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hpow_ne : ω ^ i ≠ ω ^ j := fun h ↦ hij (hω.pow_inj hi hj h)
    have cop_lin (a b : ℂ) (hab : a ≠ b) :
        IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
    dsimp [g]
    split_ifs with hi0 hj0 hj0
    · exact absurd (hi0.trans hj0.symm) hij
    · subst hi0
      rw [pow_zero] at hpow_ne
      simpa using (cop_lin 1 (ω ^ j) hpow_ne).pow_left
    · subst hj0
      rw [pow_zero] at hpow_ne
      simpa using (cop_lin (ω ^ i) 1 hpow_ne).pow_right
    · exact cop_lin (ω ^ i) (ω ^ j) hpow_ne
  let f : ℂ[X] := Polynomial.C (σ : ℂ) * Polynomial.X ^ (m - 1) * (Polynomial.X + 1) ^ σ
  obtain ⟨q, rem, hrem_deg, hdecomp⟩ :=
    Polynomial.eq_quo_mul_prod_add_sum_rem_mul_prod (s := s) f hg_monic hg_cop
  have hs_erase0 : s.erase 0 = Finset.Ico 1 σ := by
    ext r
    simp only [s, Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  have hs_insert : s = insert 0 (Finset.Ico 1 σ) := by
    ext r
    simp only [s, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hg_deg : ∀ r ∈ s, (g r).degree = if r = 0 then ((σ + 1 : ℕ) : WithBot ℕ) else 1 := by
    intro r _
    dsimp [g]
    split_ifs
    · have hX1 : (Polynomial.X - 1 : ℂ[X]) = Polynomial.X - Polynomial.C 1 := by simp
      rw [hX1, Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one]
    · rw [Polynomial.degree_X_sub_C]
  have hprod_monic : (∏ r ∈ s, g r).Monic := Polynomial.monic_prod_of_monic s g hg_monic
  have hprod_eq : ∏ r ∈ s, g r = (Polynomial.X - 1) ^ σ * (Polynomial.X ^ σ - 1) := by
    rw [hs_insert, Finset.prod_insert (by simp)]
    have hrest : (∏ r ∈ Finset.Ico 1 σ, g r) =
        ∏ r ∈ Finset.Ico 1 σ, (Polynomial.X - Polynomial.C (ω ^ r)) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr0 : r ≠ 0 := by rw [Finset.mem_Ico] at hr; omega
      simp [g, hr0]
    have hg0 : g 0 = (Polynomial.X - 1) ^ (σ + 1) := by simp [g]
    rw [hg0, hrest, pow_succ, mul_assoc, prod_Ico_eq_X_pow_sub_one hσ_pos hω]
  have hprod_deg : (∏ r ∈ s, g r).natDegree = 2 * σ := by
    rw [hprod_eq]
    have hm1 : ((Polynomial.X - 1 : ℂ[X]) ^ σ).Monic := (Polynomial.monic_X_sub_C 1).pow σ
    have hm2 : ((Polynomial.X : ℂ[X]) ^ σ - 1).Monic :=
      Polynomial.monic_X_pow_sub_C 1 hσ_pos.ne'
    rw [hm1.natDegree_mul hm2]
    have hX1 : (Polynomial.X - 1 : ℂ[X]) = Polynomial.X - Polynomial.C 1 := by simp
    rw [hX1, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
      ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, two_mul]
  have hprod_degree : (∏ r ∈ s, g r).degree = ((2 * σ : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hprod_monic.ne_zero, hprod_deg]
  have hterm_deg : ∀ r ∈ s,
      (rem r * ∏ j ∈ s.erase r, g j).degree < ((2 * σ : ℕ) : WithBot ℕ) := by
    intro r hr
    have herase_monic : (∏ j ∈ s.erase r, g j).Monic :=
      Polynomial.monic_prod_of_monic (s.erase r) g
        (fun j hj ↦ hg_monic j (Finset.mem_of_mem_erase hj))
    have herase_ne : (∏ j ∈ s.erase r, g j).degree ≠ ⊥ :=
      Polynomial.degree_ne_bot.mpr herase_monic.ne_zero
    have hsplit : g r * ∏ j ∈ s.erase r, g j = ∏ j ∈ s, g j := Finset.mul_prod_erase s g hr
    have hdeg_sum : (g r).degree + (∏ j ∈ s.erase r, g j).degree = ((2 * σ : ℕ) : WithBot ℕ) := by
      rw [← Polynomial.degree_mul, hsplit, hprod_degree]
    refine (Polynomial.degree_mul_le (rem r) (∏ j ∈ s.erase r, g j)).trans_lt ?_
    rw [← hdeg_sum]
    exact WithBot.add_lt_add_right herase_ne (hrem_deg r hr)
  have hsum_deg : (∑ r ∈ s, rem r * ∏ j ∈ s.erase r, g j).degree < ((2 * σ : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le s _).trans_lt ((Finset.sup_lt_iff ?_).mpr hterm_deg)
    exact WithBot.bot_lt_coe (2 * σ)
  have hf_natDeg : f.natDegree ≤ (m - 1) + σ := by
    dsimp [f]
    have h1 : (Polynomial.C (σ : ℂ) * Polynomial.X ^ (m - 1)).natDegree ≤ m - 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
    have h2 : ((Polynomial.X + 1 : ℂ[X]) ^ σ).natDegree ≤ σ := by
      have hX1 : (Polynomial.X + 1 : ℂ[X]) = Polynomial.X + Polynomial.C 1 := by simp
      rw [Polynomial.natDegree_pow, hX1, Polynomial.natDegree_X_add_C, mul_one]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)
  have hf_deg : f.degree < ((2 * σ : ℕ) : WithBot ℕ) := by
    have hlt : f.natDegree < 2 * σ := by omega
    refine (Polynomial.degree_le_natDegree).trans_lt ?_
    exact_mod_cast hlt
  have hq0 : q = 0 := by
    by_contra hq_ne
    have hqprod : q * ∏ r ∈ s, g r = f - ∑ r ∈ s, rem r * ∏ j ∈ s.erase r, g j :=
      eq_sub_of_add_eq hdecomp.symm
    have hdeg_rhs : (q * ∏ r ∈ s, g r).degree < ((2 * σ : ℕ) : WithBot ℕ) := by
      rw [hqprod]
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hf_deg hsum_deg)
    have hqp_ne : q * ∏ r ∈ s, g r ≠ 0 := mul_ne_zero hq_ne hprod_monic.ne_zero
    rw [Polynomial.degree_eq_natDegree hqp_ne] at hdeg_rhs
    have hlt_nat : (q * ∏ r ∈ s, g r).natDegree < 2 * σ := by exact_mod_cast hdeg_rhs
    have hge_nat : 2 * σ ≤ (q * ∏ r ∈ s, g r).natDegree := by
      rw [Polynomial.natDegree_mul hq_ne hprod_monic.ne_zero, hprod_deg]
      omega
    omega
  rw [hq0, zero_mul, zero_add] at hdecomp
  let A : ℂ[X] := rem 0
  let c : ℕ → ℂ := fun r ↦ (rem r).coeff 0
  have hA_deg : A.natDegree ≤ σ := by
    have h0 : 0 ∈ s := Finset.mem_range.mpr hσ_pos
    have hAd := hrem_deg 0 h0
    rw [hg_deg 0 h0, ite_eq_left rfl] at hAd
    by_cases hA0 : A = 0
    · simp [hA0]
    · rw [Polynomial.degree_eq_natDegree hA0] at hAd
      have hAd_lt : A.natDegree < σ + 1 := by exact_mod_cast hAd
      omega
  have hrem_c : ∀ r ∈ Finset.Ico 1 σ, rem r = Polynomial.C (c r) := by
    intro r hr
    have hrs : r ∈ s := by
      rw [Finset.mem_Ico] at hr
      exact Finset.mem_range.mpr hr.2
    have hr0 : r ≠ 0 := by rw [Finset.mem_Ico] at hr; omega
    have hrd := hrem_deg r hrs
    rw [hg_deg r hrs, ite_eq_right hr0] at hrd
    have hle : (rem r).degree ≤ 0 := by
      rcases hdeg : (rem r).degree with _ | d
      · exact bot_le
      · rw [hdeg] at hrd
        have hd0 : d = 0 := by
          have : d < 1 := WithBot.coe_lt_coe.mp hrd
          omega
        subst hd0
        exact le_rfl
    exact Polynomial.eq_C_of_degree_le_zero hle
  have hdecomp' :
      f = A * ∏ r ∈ Finset.Ico 1 σ, (Polynomial.X - Polynomial.C (ω ^ r)) +
        ∑ r ∈ Finset.Ico 1 σ,
          Polynomial.C (c r) * (Polynomial.X - 1) ^ (σ + 1) *
            ∏ j ∈ (Finset.Ico 1 σ).erase r, (Polynomial.X - Polynomial.C (ω ^ j)) := by
    rw [hdecomp, hs_insert, Finset.sum_insert (by simp)]
    congr 1
    · have hprod0 : ∏ j ∈ (insert 0 (Finset.Ico 1 σ)).erase 0, g j =
          ∏ r ∈ Finset.Ico 1 σ, (Polynomial.X - Polynomial.C (ω ^ r)) := by
        have her : (insert 0 (Finset.Ico 1 σ)).erase 0 = Finset.Ico 1 σ := by
          ext k
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [her]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hr0 : r ≠ 0 := by rw [Finset.mem_Ico] at hr; omega
        simp [g, hr0]
      rw [hprod0]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr0 : r ≠ 0 := by rw [Finset.mem_Ico] at hr; omega
      have her : (insert 0 (Finset.Ico 1 σ)).erase r = insert 0 ((Finset.Ico 1 σ).erase r) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hrem_c r hr, her, Finset.prod_insert (by simp [Finset.mem_erase])]
      have hg0 : g 0 = (Polynomial.X - 1) ^ (σ + 1) := by simp [g]
      have hrest : (∏ j ∈ (Finset.Ico 1 σ).erase r, g j) =
          ∏ j ∈ (Finset.Ico 1 σ).erase r, (Polynomial.X - Polynomial.C (ω ^ j)) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ 0 := by rw [Finset.mem_erase, Finset.mem_Ico] at hj; omega
        simp [g, hj0]
      rw [hg0, hrest, mul_assoc]
  -- Extract `[X ^ (2 * σ - 1)]`
  have hf_coeff : f.coeff (2 * σ - 1) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  let P : ℂ[X] := ∏ r ∈ Finset.Ico 1 σ, (Polynomial.X - Polynomial.C (ω ^ r))
  have hP_monic : P.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hP_deg : P.natDegree = σ - 1 := by
    dsimp [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ ↦ Polynomial.monic_X_sub_C (ω ^ r))]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico]
  have hAP_coeff : (A * P).coeff (2 * σ - 1) = A.coeff σ := by
    have hsplit : 2 * σ - 1 = σ + (σ - 1) := by omega
    rw [hsplit, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (σ, σ - 1)]
    · rw [← hP_deg, hP_monic.coeff_natDegree, mul_one]
    · rintro ⟨a, b⟩ hab hne
      dsimp only
      rw [Finset.mem_antidiagonal] at hab
      rcases lt_or_ge σ a with ha | ha
      · have hA_lt : A.natDegree < a := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hA_lt, zero_mul]
      · have hb : P.natDegree < b := by
          rw [hP_deg]
          by_contra hle
          apply hne
          ext <;> dsimp <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb, mul_zero]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h
  have hterm_coeff : ∀ r ∈ Finset.Ico 1 σ,
      (Polynomial.C (c r) * (Polynomial.X - 1) ^ (σ + 1) *
        ∏ j ∈ (Finset.Ico 1 σ).erase r, (Polynomial.X - Polynomial.C (ω ^ j))).coeff (2 * σ - 1) =
        c r := by
    intro r hr
    let Q := (Polynomial.X - 1 : ℂ[X]) ^ (σ + 1) *
      ∏ j ∈ (Finset.Ico 1 σ).erase r, (Polynomial.X - Polynomial.C (ω ^ j))
    have hm1 : ((Polynomial.X - 1 : ℂ[X]) ^ (σ + 1)).Monic :=
      (Polynomial.monic_X_sub_C 1).pow (σ + 1)
    have hm2 : (∏ j ∈ (Finset.Ico 1 σ).erase r, (Polynomial.X - Polynomial.C (ω ^ j))).Monic :=
      Polynomial.monic_prod_X_sub_C _ _
    have hQ_monic : Q.Monic := hm1.mul hm2
    have hQ_deg : Q.natDegree = 2 * σ - 1 := by
      dsimp [Q]
      rw [hm1.natDegree_mul hm2]
      have hX1 : (Polynomial.X - 1 : ℂ[X]) = Polynomial.X - Polynomial.C 1 := by simp
      have hdeg1 : ((Polynomial.X - 1 : ℂ[X]) ^ (σ + 1)).natDegree = σ + 1 := by
        rw [hX1, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hdeg2 : (∏ j ∈ (Finset.Ico 1 σ).erase r,
          (Polynomial.X - Polynomial.C (ω ^ j))).natDegree = σ - 2 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C _)]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem hr, Nat.card_Ico]
        omega
      rw [hdeg1, hdeg2]
      omega
    rw [mul_assoc, Polynomial.coeff_C_mul, ← hQ_deg, hQ_monic.coeff_natDegree, mul_one]
  have hsum_coeff : 0 = A.coeff σ + ∑ r ∈ Finset.Ico 1 σ, c r := by
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff (2 * σ - 1)) hdecomp'
    rw [hf_coeff, Polynomial.coeff_add, hAP_coeff, Polynomial.finsetSum_coeff] at hc
    rw [Finset.sum_congr rfl hterm_coeff] at hc
    exact hc
  -- Evaluate at `ω ^ r` for `r ∈ Ico 1 σ` to determine `c r`
  have hc_eval : ∀ r ∈ Finset.Ico 1 σ,
      c r = (-1 : ℂ) ^ r * (Complex.I * (Real.cot (Real.pi * r / σ) : ℂ)) ^ σ := by
    intro r hr
    have hr_mem : r ∈ Finset.Ico 1 σ := hr
    rw [Finset.mem_Ico] at hr
    have hev := congrArg (Polynomial.eval (ω ^ r)) hdecomp'
    have hP_eval : (∏ j ∈ Finset.Ico 1 σ, (Polynomial.X - Polynomial.C (ω ^ j))).eval (ω ^ r) =
        0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hr_mem (by simp)
    have hsum_eval :
        (∑ k ∈ Finset.Ico 1 σ,
          (Polynomial.C (c k) * (Polynomial.X - 1) ^ (σ + 1) *
            ∏ j ∈ (Finset.Ico 1 σ).erase k, (Polynomial.X - Polynomial.C (ω ^ j))).eval (ω ^ r)) =
        c r * (ω ^ r - 1) ^ (σ + 1) *
          ∏ j ∈ (Finset.Ico 1 σ).erase r, (ω ^ r - ω ^ j) := by
      rw [Finset.sum_eq_single_of_mem r hr_mem]
      · simp [Polynomial.eval_prod]
      · intro k hk hkr
        have hr_er : r ∈ (Finset.Ico 1 σ).erase k := Finset.mem_erase.mpr ⟨hkr.symm, hr_mem⟩
        have hp0 : (∏ j ∈ (Finset.Ico 1 σ).erase k,
            (Polynomial.X - Polynomial.C (ω ^ j))).eval (ω ^ r) = 0 := by
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hr_er (by simp)
        rw [Polynomial.eval_mul, hp0, mul_zero]
    have hlhs_eval : f.eval (ω ^ r) = (σ : ℂ) * (ω ^ r) ^ (m - 1) * (ω ^ r + 1) ^ σ := by
      simp [f]
    rw [hlhs_eval, Polynomial.eval_add, Polynomial.eval_mul, hP_eval, mul_zero, zero_add,
      Polynomial.eval_finsetSum, hsum_eval] at hev
    -- Compute `(ω^r - 1) * ∏ j ∈ (Ico 1 σ).erase r, (ω^r - ω^j)` via differentiating `X^σ - 1`
    have hprod_deriv :
        (ω ^ r - 1) * ∏ j ∈ (Finset.Ico 1 σ).erase r, (ω ^ r - ω ^ j) =
          (σ : ℂ) * (ω ^ r) ^ (σ - 1) := by
      have hfac := prod_Ico_eq_X_pow_sub_one hσ_pos hω
      rw [← Finset.mul_prod_erase _ _ hr_mem] at hfac
      have hfac' : (Polynomial.X - Polynomial.C (ω ^ r)) *
          ((Polynomial.X - 1) *
            ∏ j ∈ (Finset.Ico 1 σ).erase r, (Polynomial.X - Polynomial.C (ω ^ j))) =
          Polynomial.X ^ σ - 1 := by
        rw [← hfac]
        ring
      have hder := congrArg Polynomial.derivative hfac'
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.derivative_X_pow,
        Polynomial.derivative_one] at hder
      have hder_eval := congrArg (Polynomial.eval (ω ^ r)) hder
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_one, Polynomial.eval_prod,
        Polynomial.eval_pow] at hder_eval
      exact hder_eval
    have hrhs_rew :
        c r * (ω ^ r - 1) ^ (σ + 1) * ∏ j ∈ (Finset.Ico 1 σ).erase r, (ω ^ r - ω ^ j) =
          c r * (ω ^ r - 1) ^ σ * ((σ : ℂ) * (ω ^ r) ^ (σ - 1)) := by
      calc
        c r * (ω ^ r - 1) ^ (σ + 1) * ∏ j ∈ (Finset.Ico 1 σ).erase r, (ω ^ r - ω ^ j)
            = c r * (ω ^ r - 1) ^ σ *
                ((ω ^ r - 1) * ∏ j ∈ (Finset.Ico 1 σ).erase r, (ω ^ r - ω ^ j)) := by
          rw [pow_succ]; ring
        _ = c r * (ω ^ r - 1) ^ σ * ((σ : ℂ) * (ω ^ r) ^ (σ - 1)) := by rw [hprod_deriv]
    rw [hrhs_rew] at hev
    have hωr_pow_m : (ω ^ r) ^ m = (-1 : ℂ) ^ r := by
      rw [← pow_mul, mul_comm r m, pow_mul, hω_m]
    have hσ_sub : σ - 1 = (m - 1) + m := by omega
    have hωr_pow_sub : (ω ^ r) ^ (σ - 1) = (ω ^ r) ^ (m - 1) * (-1 : ℂ) ^ r := by
      rw [hσ_sub, pow_add, hωr_pow_m]
    rw [hωr_pow_sub] at hev
    have hσC_ne : (σ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hσ_pos.ne'
    have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
    have hωrm_ne : (ω ^ r) ^ (m - 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hω_ne)
    have hcancel : (ω ^ r + 1) ^ σ = c r * (ω ^ r - 1) ^ σ * (-1 : ℂ) ^ r := by
      have hev' : ((σ : ℂ) * (ω ^ r) ^ (m - 1)) * (ω ^ r + 1) ^ σ =
          ((σ : ℂ) * (ω ^ r) ^ (m - 1)) * (c r * (ω ^ r - 1) ^ σ * (-1 : ℂ) ^ r) := by
        rw [hev]
        ring
      exact mul_left_cancel₀ (mul_ne_zero hσC_ne hωrm_ne) hev'
    have hωr_ne1 : ω ^ r - 1 ≠ 0 := by
      intro h0
      have h1 : ω ^ r = ω ^ 0 := by rw [pow_zero]; exact sub_eq_zero.mp h0
      have h0r := hω.pow_inj hr.2 hσ_pos h1
      omega
    have hsign_sq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
      rw [← pow_add, ← two_mul, (even_two_mul r).neg_one_pow]
    have hcr_div : c r = (-1 : ℂ) ^ r * ((ω ^ r + 1) / (ω ^ r - 1)) ^ σ := by
      have hmul := congrArg (· * (-1 : ℂ) ^ r / (ω ^ r - 1) ^ σ) hcancel
      have hpow_ne : (ω ^ r - 1) ^ σ ≠ 0 := pow_ne_zero σ hωr_ne1
      calc
        c r = (c r * (ω ^ r - 1) ^ σ * (-1 : ℂ) ^ r) * (-1 : ℂ) ^ r / (ω ^ r - 1) ^ σ := by
          rw [mul_assoc (c r * (ω ^ r - 1) ^ σ), hsign_sq, mul_one,
            mul_div_cancel_right₀ _ hpow_ne]
        _ = (ω ^ r + 1) ^ σ * (-1 : ℂ) ^ r / (ω ^ r - 1) ^ σ := by rw [← hmul]
        _ = (-1 : ℂ) ^ r * ((ω ^ r + 1) / (ω ^ r - 1)) ^ σ := by
          rw [div_pow]; ring
    have hcot : (ω ^ r + 1) / (ω ^ r - 1) = -(Complex.I * (Real.cot (Real.pi * r / σ) : ℂ)) := by
      have harg : Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / (σ : ℂ))) = ω ^ r := by
        dsimp [ω]
        rw [← Complex.exp_nat_mul]
        congr 1
        ring
      have hcotC := Complex.cot_pi_eq_exp_ratio ((r : ℂ) / (σ : ℂ))
      rw [harg] at hcotC
      have hreal_cast : (Real.cot (Real.pi * r / σ) : ℂ) =
          Complex.cot (Real.pi * ((r : ℂ) / (σ : ℂ))) := by
        rw [Complex.ofReal_cot]
        congr 1
        push_cast
        ring
      rw [hreal_cast, hcotC]
      have h1sub : (1 - ω ^ r) ≠ 0 := sub_ne_zero.mpr fun h ↦ hωr_ne1 (sub_eq_zero.mpr h.symm)
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      field_simp [hI, h1sub, hωr_ne1]
      ring
    rw [hcr_div, hcot, hσ.neg_pow]
  have hcot_eq : cotSum σ = -A.coeff σ := by
    rw [cotSum_def]
    have hsum_c : (∑ r ∈ Finset.Ico 1 σ, c r) =
        ∑ r ∈ Finset.Ico 1 σ, (-1 : ℂ) ^ r * (Complex.I * (Real.cot (Real.pi * r / σ) : ℂ)) ^ σ :=
      Finset.sum_congr rfl hc_eval
    rw [← hsum_c]
    exact eq_neg_of_add_eq_zero_right hsum_coeff.symm
  exact ⟨A, c, hA_deg, hcot_eq, hdecomp'⟩

/-- Closed cotangent block (complex version): for every positive even `σ`,
`C_σ = -2^σ \sum_{t=0}^{σ/2} r_{σ,t} \frac{B_{σ-2t}(1/2)}{(σ-2t)!} σ^{σ-2t}`. -/
theorem cotSum_eq_closed {σ : ℕ} (hσ_pos : 0 < σ) (hσ : Even σ) :
    cotSum σ =
      -(2 : ℂ) ^ σ *
        ∑ t ∈ Finset.range (σ / 2 + 1),
          (rCoeff σ t : ℂ) *
            ((((Polynomial.bernoulli (σ - 2 * t)).eval (1 / 2 : ℚ) : ℚ) : ℂ) /
              ((σ - 2 * t).factorial : ℂ)) *
            (σ : ℂ) ^ (σ - 2 * t) := by
  obtain ⟨A, c, hA_deg, hcot_eq, hdecomp⟩ := cotSum_eq_neg_coeff_partialFraction hσ_pos hσ
  have hm_pos : 1 ≤ σ / 2 := by
    obtain ⟨k, hk⟩ := hσ
    omega
  have hσ_eq : σ = 2 * (σ / 2) := (Nat.two_mul_div_two_of_even hσ).symm
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / σ)
  have hω : IsPrimitiveRoot ω σ := Complex.isPrimitiveRoot_exp σ hσ_pos.ne'
  let E : PowerSeries ℂ := PowerSeries.exp ℂ
  let D : PowerSeries ℂ := dSeries ℂ
  let R : PowerSeries ℂ := PowerSeries.rescale (σ : ℂ) D
  let Φ : PowerSeries ℂ := E * (E - 1) * (D ^ (σ + 1))⁻¹ * R⁻¹
  have hconst_R : PowerSeries.constantCoeff R ≠ 0 := by
    dsimp [R]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_dSeries]
    exact one_ne_zero
  have hR_inv : R * R⁻¹ = 1 := PowerSeries.mul_inv_cancel R hconst_R
  have hD_pow_inv : ∀ k : ℕ, D ^ k * (D ^ k)⁻¹ = 1 :=
    fun k ↦ PowerSeries.mul_inv_cancel (D ^ k) (by simp [D])
  have hE_pow_sub : E ^ σ - 1 = PowerSeries.C (σ : ℂ) * PowerSeries.X * R := by
    calc
      E ^ σ - 1 = PowerSeries.rescale (σ : ℂ) E - 1 := by rw [PowerSeries.exp_pow_eq_rescale_exp]
      _ = PowerSeries.rescale (σ : ℂ) (E - 1) := by rw [map_sub, map_one]
      _ = PowerSeries.rescale (σ : ℂ) (PowerSeries.X * D) := by rw [X_mul_dSeries ℂ]
      _ = PowerSeries.C (σ : ℂ) * PowerSeries.X * R := by
        rw [map_mul, PowerSeries.rescale_X]
  -- Apply `aeval E` to the polynomial identity and multiply by `Φ`
  have haeval := congrArg (fun p : ℂ[X] ↦ Polynomial.aeval E p * Φ) hdecomp
  simp only [map_add, map_mul, map_pow, map_sub, map_one, map_natCast, map_sum, map_prod,
    Polynomial.aeval_C, Polynomial.aeval_X] at haeval
  -- Simplify LHS * Φ
  let B : PowerSeries ℂ := E ^ (σ / 2) * R⁻¹
  let U : PowerSeries ℂ := (E + 1) ^ σ * (D ^ σ)⁻¹
  have hlhs_eq :
      (PowerSeries.C (σ : ℂ) * E ^ (σ / 2 - 1) * (E + 1) ^ σ) * Φ =
        PowerSeries.C (σ : ℂ) * PowerSeries.X * (B * U) := by
    have hEm : E ^ (σ / 2 - 1) * E = E ^ (σ / 2) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hD_step : D * (D ^ (σ + 1))⁻¹ = (D ^ σ)⁻¹ := by
      calc
        D * (D ^ (σ + 1))⁻¹ = (D * (D ^ (σ + 1))⁻¹) * (D ^ σ * (D ^ σ)⁻¹) := by
          rw [hD_pow_inv σ, mul_one]
        _ = (D ^ (σ + 1) * (D ^ (σ + 1))⁻¹) * (D ^ σ)⁻¹ := by
          rw [pow_succ']
          ring
        _ = (D ^ σ)⁻¹ := by rw [hD_pow_inv (σ + 1), one_mul]
    calc
      (PowerSeries.C (σ : ℂ) * E ^ (σ / 2 - 1) * (E + 1) ^ σ) * Φ
          = PowerSeries.C (σ : ℂ) * (E ^ (σ / 2 - 1) * E) * (E + 1) ^ σ *
              ((PowerSeries.X * D) * (D ^ (σ + 1))⁻¹) * R⁻¹ := by
        dsimp [Φ]
        rw [← X_mul_dSeries ℂ]
        ring
      _ = PowerSeries.C (σ : ℂ) * PowerSeries.X * (E ^ (σ / 2) * R⁻¹) *
            ((E + 1) ^ σ * (D ^ σ)⁻¹) := by
        rw [hEm, mul_assoc PowerSeries.X D, hD_step]
        ring
      _ = PowerSeries.C (σ : ℂ) * PowerSeries.X * (B * U) := by ring
  -- Simplify first RHS term
  have hprod_aeval :
      (E - 1) * ∏ r ∈ Finset.Ico 1 σ, (E - PowerSeries.C (ω ^ r)) = E ^ σ - 1 := by
    have hpol := congrArg (Polynomial.aeval E) (prod_Ico_eq_X_pow_sub_one hσ_pos hω)
    simpa [map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_prod] using hpol
  have hrhs1_eq :
      Polynomial.aeval E A * (∏ r ∈ Finset.Ico 1 σ, (E - PowerSeries.C (ω ^ r))) * Φ =
        PowerSeries.C (σ : ℂ) * PowerSeries.X * (E * Polynomial.aeval E A * (D ^ (σ + 1))⁻¹) := by
    calc
      Polynomial.aeval E A * (∏ r ∈ Finset.Ico 1 σ, (E - PowerSeries.C (ω ^ r))) * Φ
          = E * Polynomial.aeval E A *
              ((E - 1) * ∏ r ∈ Finset.Ico 1 σ, (E - PowerSeries.C (ω ^ r))) *
              (D ^ (σ + 1))⁻¹ * R⁻¹ := by
        dsimp [Φ]
        ring
      _ = E * Polynomial.aeval E A * (PowerSeries.C (σ : ℂ) * PowerSeries.X * R) *
            (D ^ (σ + 1))⁻¹ * R⁻¹ := by rw [hprod_aeval, hE_pow_sub]
      _ = PowerSeries.C (σ : ℂ) * PowerSeries.X * (E * Polynomial.aeval E A * (D ^ (σ + 1))⁻¹) *
            (R * R⁻¹) := by ring
      _ = PowerSeries.C (σ : ℂ) * PowerSeries.X *
            (E * Polynomial.aeval E A * (D ^ (σ + 1))⁻¹) := by rw [hR_inv, mul_one]
  -- Simplify second RHS term: divisible by `X ^ (σ + 2)`
  have hrhs2_eq :
      (∑ r ∈ Finset.Ico 1 σ,
          PowerSeries.C (c r) * (E - 1) ^ (σ + 1) *
            ∏ j ∈ (Finset.Ico 1 σ).erase r, (E - PowerSeries.C (ω ^ j))) * Φ =
        PowerSeries.X ^ (σ + 2) *
          (D ^ (σ + 2) * E * (D ^ (σ + 1))⁻¹ * R⁻¹ *
            ∑ r ∈ Finset.Ico 1 σ,
              PowerSeries.C (c r) *
                ∏ j ∈ (Finset.Ico 1 σ).erase r, (E - PowerSeries.C (ω ^ j))) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hEpow : (E - 1) ^ (σ + 1) * (E - 1) = PowerSeries.X ^ (σ + 2) * D ^ (σ + 2) := by
      rw [← pow_succ, ← X_mul_dSeries ℂ, mul_pow]
    calc
      PowerSeries.C (c r) * (E - 1) ^ (σ + 1) *
            (∏ j ∈ (Finset.Ico 1 σ).erase r, (E - PowerSeries.C (ω ^ j))) * Φ
          = ((E - 1) ^ (σ + 1) * (E - 1)) * E * (D ^ (σ + 1))⁻¹ * R⁻¹ *
              (PowerSeries.C (c r) *
                ∏ j ∈ (Finset.Ico 1 σ).erase r, (E - PowerSeries.C (ω ^ j))) := by
        dsimp [Φ]
        ring
      _ = PowerSeries.X ^ (σ + 2) *
            (D ^ (σ + 2) * E * (D ^ (σ + 1))⁻¹ * R⁻¹ *
              (PowerSeries.C (c r) *
                ∏ j ∈ (Finset.Ico 1 σ).erase r, (E - PowerSeries.C (ω ^ j)))) := by
        rw [hEpow]
        ring
  -- Combine and extract `[X ^ (σ + 1)]`
  have hseries :
      PowerSeries.C (σ : ℂ) * PowerSeries.X * (B * U) =
        PowerSeries.C (σ : ℂ) * PowerSeries.X * (E * Polynomial.aeval E A * (D ^ (σ + 1))⁻¹) +
          PowerSeries.X ^ (σ + 2) *
            (D ^ (σ + 2) * E * (D ^ (σ + 1))⁻¹ * R⁻¹ *
              ∑ r ∈ Finset.Ico 1 σ,
                PowerSeries.C (c r) *
                  ∏ j ∈ (Finset.Ico 1 σ).erase r, (E - PowerSeries.C (ω ^ j))) := by
    rw [← hlhs_eq, ← hrhs1_eq, ← hrhs2_eq]
    simpa [add_mul] using haeval
  have hcoeff := congrArg (PowerSeries.coeff (σ + 1)) hseries
  have hrhs2_coeff :
      PowerSeries.coeff (σ + 1)
          (PowerSeries.X ^ (σ + 2) *
            (D ^ (σ + 2) * E * (D ^ (σ + 1))⁻¹ * R⁻¹ *
              ∑ r ∈ Finset.Ico 1 σ,
                PowerSeries.C (c r) *
                  ∏ j ∈ (Finset.Ico 1 σ).erase r, (E - PowerSeries.C (ω ^ j)))) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ (σ + 2 ≤ σ + 1))]
  rw [map_add, hrhs2_coeff, add_zero] at hcoeff
  simp only [mul_assoc] at hcoeff
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul] at hcoeff
  have hσC_ne : (σ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hσ_pos.ne'
  have hBU_eq : PowerSeries.coeff σ (B * U) =
      PowerSeries.coeff σ (E * Polynomial.aeval E A * (D ^ (σ + 1))⁻¹) := by
    have hcoeff' : (σ : ℂ) * PowerSeries.coeff σ (B * U) =
        (σ : ℂ) * PowerSeries.coeff σ (E * Polynomial.aeval E A * (D ^ (σ + 1))⁻¹) := by
      simpa only [← mul_assoc] using hcoeff
    exact mul_left_cancel₀ hσC_ne hcoeff'
  -- Compute RHS coefficient via Taylor expansion of `A` at `1`
  have hA_taylor :
      A = ∑ i ∈ Finset.range (σ + 1),
        Polynomial.C ((Polynomial.taylor 1 A).coeff i) * (Polynomial.X - 1) ^ i := by
    have ht := (Polynomial.sum_taylor_eq A 1).symm
    rw [Polynomial.sum_def] at ht
    simp only [Polynomial.C_1] at ht
    conv_lhs => rw [ht]
    apply Finset.sum_subset
    · intro i hi
      rw [Finset.mem_range]
      have hdeg := Polynomial.le_natDegree_of_mem_supp i hi
      rw [Polynomial.natDegree_taylor] at hdeg
      omega
    · intro i _ hi
      have h0 : (Polynomial.taylor 1 A).coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [h0]
  have hA_aeval :
      E * Polynomial.aeval E A * (D ^ (σ + 1))⁻¹ =
        ∑ i ∈ Finset.range (σ + 1),
          PowerSeries.C ((Polynomial.taylor 1 A).coeff i) *
            (PowerSeries.X ^ i * (E * (D ^ (σ + 1 - i))⁻¹)) := by
    conv_lhs => rw [hA_taylor]
    simp only [map_sum, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ σ + 1 := by omega
    have hD_cancel : D ^ i * (D ^ (σ + 1))⁻¹ = (D ^ (σ + 1 - i))⁻¹ := by
      have hsplit : σ + 1 = i + (σ + 1 - i) := by omega
      calc
        D ^ i * (D ^ (σ + 1))⁻¹
            = (D ^ i * (D ^ (σ + 1))⁻¹) * (D ^ (σ + 1 - i) * (D ^ (σ + 1 - i))⁻¹) := by
          rw [hD_pow_inv (σ + 1 - i), mul_one]
        _ = (D ^ (i + (σ + 1 - i)) * (D ^ (σ + 1))⁻¹) * (D ^ (σ + 1 - i))⁻¹ := by
          rw [pow_add]
          ring
        _ = (D ^ (σ + 1 - i))⁻¹ := by
          rw [← hsplit, hD_pow_inv (σ + 1), one_mul]
    calc
      E * (PowerSeries.C ((Polynomial.taylor 1 A).coeff i) * (E - 1) ^ i) * (D ^ (σ + 1))⁻¹
          = PowerSeries.C ((Polynomial.taylor 1 A).coeff i) *
              (PowerSeries.X ^ i * (E * (D ^ i * (D ^ (σ + 1))⁻¹))) := by
        rw [← X_mul_dSeries ℂ, mul_pow]
        ring
      _ = PowerSeries.C ((Polynomial.taylor 1 A).coeff i) *
            (PowerSeries.X ^ i * (E * (D ^ (σ + 1 - i))⁻¹)) := by
        rw [hD_cancel]
  have hrhs_val : PowerSeries.coeff σ (E * Polynomial.aeval E A * (D ^ (σ + 1))⁻¹) = A.coeff σ := by
    rw [hA_aeval, map_sum, Finset.sum_range_succ]
    have hlt_zero :
        (∑ i ∈ Finset.range σ,
          PowerSeries.coeff σ
            (PowerSeries.C ((Polynomial.taylor 1 A).coeff i) *
              (PowerSeries.X ^ i * (E * (D ^ (σ + 1 - i))⁻¹)))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [PowerSeries.coeff_C_mul]
      have hsub1 : σ + 1 - i = (σ - i) + 1 := by omega
      have hpos : 1 ≤ σ - i := by omega
      have hshift : PowerSeries.coeff σ (PowerSeries.X ^ i * (E * (D ^ (σ + 1 - i))⁻¹)) =
          PowerSeries.coeff (σ - i) (E * (D ^ (σ + 1 - i))⁻¹) := by
        have hc := PowerSeries.coeff_X_pow_mul (E * (D ^ (σ + 1 - i))⁻¹) i (σ - i)
        rwa [Nat.sub_add_cancel (by omega : i ≤ σ)] at hc
      rw [hshift, hsub1, ← PowerSeries.inv_pow, coeff_exp_mul_inv_dSeries_pow_succ hpos, mul_zero]
    rw [hlt_zero, zero_add, PowerSeries.coeff_C_mul]
    have h0 : σ + 1 - σ = 1 := by omega
    have htail : PowerSeries.coeff σ (PowerSeries.X ^ σ * (E * (D ^ (σ + 1 - σ))⁻¹)) = 1 := by
      have hc := PowerSeries.coeff_X_pow_mul (E * (D ^ (σ + 1 - σ))⁻¹) σ 0
      rw [zero_add] at hc
      rw [hc, h0, pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_mul, PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_inv,
        constantCoeff_dSeries]
      norm_num
    rw [htail, mul_one]
    rcases lt_or_eq_of_le hA_deg with hlt | heq
    · have h1 : (Polynomial.taylor 1 A).coeff σ = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [Polynomial.natDegree_taylor]
        exact hlt
      have h2 : A.coeff σ = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [h1, h2]
    · rw [← heq, Polynomial.coeff_taylor_natDegree, Polynomial.leadingCoeff]
  -- Compute LHS coefficient `coeff σ (B * U)`
  have hB_mk : B = PowerSeries.mk fun j ↦
      (σ : ℂ) ^ j *
        ((((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ℂ) / (j.factorial : ℂ)) :=
    exp_pow_div_two_mul_inv_rescale_dSeries hσ
  have hU_mk : U = (2 : ℂ) ^ σ •
      PowerSeries.mk fun k ↦ if Even k then (rCoeff σ (k / 2) : ℂ) else 0 := by
    dsimp [U]
    rw [exp_add_one_pow_mul_inv_dSeries_pow σ, uSeries_pow_eq_mk σ]
    congr 1
    ext k
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp [eq_ratCast]
  have hlhs_val :
      PowerSeries.coeff σ (B * U) =
        (2 : ℂ) ^ σ *
          ∑ t ∈ Finset.range (σ / 2 + 1),
            (rCoeff σ t : ℂ) *
              ((((Polynomial.bernoulli (σ - 2 * t)).eval (1 / 2 : ℚ) : ℚ) : ℂ) /
                ((σ - 2 * t).factorial : ℂ)) *
              (σ : ℂ) ^ (σ - 2 * t) := by
    rw [hU_mk, mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul]
    congr 1
    rw [Finset.sum_congr rfl fun p _ ↦ by rw [hB_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal σ) (fun p ↦ Even p.2)]
    have hodd0 :
        (∑ p ∈ (Finset.antidiagonal σ).filter (fun p ↦ ¬ Even p.2),
          ((σ : ℂ) ^ p.1 *
            ((((Polynomial.bernoulli p.1).eval (1 / 2 : ℚ) : ℚ) : ℂ) / (p.1.factorial : ℂ))) *
            (if Even p.2 then (rCoeff σ (p.2 / 2) : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [ite_eq_right (Finset.mem_filter.mp hp).2, mul_zero]
    rw [hodd0, add_zero]
    refine Finset.sum_nbij' (fun p ↦ p.2 / 2) (fun t ↦ (σ - 2 * t, 2 * t)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      rw [Finset.mem_range]
      omega
    · intro t ht
      rw [Finset.mem_range] at ht
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨by omega, even_two_mul t⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have hp2 : 2 * (p.2 / 2) = p.2 := Nat.two_mul_div_two_of_even hp.2
      ext <;> dsimp <;> omega
    · intro t _
      exact Nat.mul_div_right t zero_lt_two
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have hp2 : 2 * (p.2 / 2) = p.2 := Nat.two_mul_div_two_of_even hp.2
      have hp1 : p.1 = σ - p.2 := by omega
      rw [ite_eq_left hp.2, hp2, hp1]
      ring
  rw [hcot_eq, ← hrhs_val, ← hBU_eq, hlhs_val]
  ring

/-- Closed cotangent block (rational version): for every positive even `σ`,
`cotSumRat σ` equals the closed-form rational expression in `ℚ`. -/
theorem cotSumRat_eq_closed {σ : ℕ} (hσ_pos : 0 < σ) (hσ : Even σ) :
    cotSumRat σ =
      -(2 : ℚ) ^ σ *
        ∑ t ∈ Finset.range (σ / 2 + 1),
          rCoeff σ t *
            ((Polynomial.bernoulli (σ - 2 * t)).eval (1 / 2 : ℚ) /
              ((σ - 2 * t).factorial : ℚ)) *
            (σ : ℚ) ^ (σ - 2 * t) := by
  apply Rat.cast_injective (α := ℂ)
  rw [← cotSum_eq_cotSumRat hσ, cotSum_eq_closed hσ_pos hσ]
  push_cast
  rfl

/-- Closed cotangent block (real version): for every positive even `σ`,
`cotSumReal σ` equals the closed-form expression in `ℝ`. -/
theorem cotSumReal_eq_closed {σ : ℕ} (hσ_pos : 0 < σ) (hσ : Even σ) :
    cotSumReal σ =
      -(2 : ℝ) ^ σ *
        ∑ t ∈ Finset.range (σ / 2 + 1),
          (rCoeff σ t : ℝ) *
            ((((Polynomial.bernoulli (σ - 2 * t)).eval (1 / 2 : ℚ) : ℚ) : ℝ) /
              ((σ - 2 * t).factorial : ℝ)) *
            (σ : ℝ) ^ (σ - 2 * t) := by
  rw [cotSumReal_eq_cotSumRat hσ, cotSumRat_eq_closed hσ_pos hσ]
  push_cast
  rfl

/-- Liu--Xin's alternating cotangent identity for `σ = 2 * m` (`m ≥ 1`):
`\sum_{r=1}^{2m-1} (-1)^r \cot^{2m}(\pi r / (2m)) =`
`(-1)^{m+1} 2^{2m} \sum_{t=0}^m r_{2m, t} \frac{B_{2(m-t)}(1/2)}{(2(m-t))!} (2m)^{2(m-t)}`. -/
theorem altCotPowSum_two_mul_eq_closed {m : ℕ} (hm : 1 ≤ m) :
    (∑ r ∈ Finset.Ico 1 (2 * m),
        (-1 : ℝ) ^ r * (Real.cot (Real.pi * r / (2 * m))) ^ (2 * m)) =
      (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m) *
        ∑ t ∈ Finset.range (m + 1),
          (rCoeff (2 * m) t : ℝ) *
            ((((Polynomial.bernoulli (2 * (m - t))).eval (1 / 2 : ℚ) : ℚ) : ℝ) /
              ((2 * (m - t)).factorial : ℝ)) *
            (2 * m : ℝ) ^ (2 * (m - t)) := by
  have hclosed := cotSumReal_eq_closed (σ := 2 * m) (by omega) (even_two_mul m)
  rw [cotSumReal_def, Nat.mul_div_right m zero_lt_two] at hclosed
  have hmul := congrArg ((-1 : ℝ) ^ m * ·) hclosed
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, (even_two_mul m).neg_one_pow]
  rw [← mul_assoc ((-1 : ℝ) ^ m), hsq, one_mul] at hmul
  have harg :
      (∑ r ∈ Finset.Ico 1 (2 * m),
        (-1 : ℝ) ^ r * (Real.cot (Real.pi * r / (2 * m))) ^ (2 * m)) =
      ∑ r ∈ Finset.Ico 1 (2 * m),
        (-1 : ℝ) ^ r * (Real.cot (Real.pi * r / ((2 * m : ℕ) : ℝ))) ^ (2 * m) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast
    rfl
  rw [harg, hmul]
  have hsum :
      (∑ t ∈ Finset.range (m + 1),
        (rCoeff (2 * m) t : ℝ) *
          ((((Polynomial.bernoulli (2 * m - 2 * t)).eval (1 / 2 : ℚ) : ℚ) : ℝ) /
            ((2 * m - 2 * t).factorial : ℝ)) *
          ((2 * m : ℕ) : ℝ) ^ (2 * m - 2 * t)) =
      ∑ t ∈ Finset.range (m + 1),
        (rCoeff (2 * m) t : ℝ) *
          ((((Polynomial.bernoulli (2 * (m - t))).eval (1 / 2 : ℚ) : ℚ) : ℝ) /
            ((2 * (m - t)).factorial : ℝ)) *
          (2 * m : ℝ) ^ (2 * (m - t)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Nat.mul_sub_left_distrib]
    push_cast
    rfl
  rw [hsum, pow_succ]
  ring

/-! ### Closed formula for the affine Wang--Sun sum -/

/-- Closed formula for the affine Wang--Sun sum `S_n` when `n ≠ 0` is even:
`S_n = - \sum_{\sigma \mid n,\, \sigma\ \mathrm{even}} \epsilon_n(\sigma) N_n(\sigma)`
`\frac{n}{\sigma} ([2 \mid n/\sigma] + [2 \nmid n/\sigma] 2^\sigma \sum_{t=0}^{\sigma/2}`
`r_{\sigma,t} \frac{B_{\sigma-2t}(1/2)}{(\sigma-2t)!} \sigma^{\sigma-2t})`. -/
theorem wangSunSum_eq_closed_formula (n : ℕ) [NeZero n] (hn : Even n) :
    wangSunSum n =
      -∑ σ ∈ n.divisors.filter Even,
        (epsSign n σ : ℂ) * (localCount n σ : ℂ) * ((n / σ : ℕ) : ℂ) *
          if Even (n / σ) then 1
          else
            (2 : ℂ) ^ σ *
              ∑ t ∈ Finset.range (σ / 2 + 1),
                (rCoeff σ t : ℂ) *
                  ((((Polynomial.bernoulli (σ - 2 * t)).eval (1 / 2 : ℚ) : ℚ) : ℂ) /
                    ((σ - 2 * t).factorial : ℂ)) *
                  (σ : ℂ) ^ (σ - 2 * t) := by
  rw [wangSunSum_eq_sum_even_divisors n hn, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [Finset.mem_filter] at hσ
  have hσ_pos : 0 < σ := Nat.pos_of_mem_divisors hσ.1
  rw [jBlock_def]
  split_ifs with hN
  · ring
  · rw [cotSum_eq_closed hσ_pos hσ.2]
    ring

/-- Closed formula for the computable rational affine Wang--Sun sum `wangSunSumRat n` when `n > 0`
is even. -/
theorem wangSunSumRat_eq_closed_formula {n : ℕ} (hn_pos : 0 < n) (hn : Even n) :
    wangSunSumRat n =
      -∑ σ ∈ n.divisors.filter Even,
        (epsSign n σ : ℚ) * (localCount n σ : ℚ) * ((n / σ : ℕ) : ℚ) *
          if Even (n / σ) then 1
          else
            (2 : ℚ) ^ σ *
              ∑ t ∈ Finset.range (σ / 2 + 1),
                rCoeff σ t *
                  ((Polynomial.bernoulli (σ - 2 * t)).eval (1 / 2 : ℚ) /
                    ((σ - 2 * t).factorial : ℚ)) *
                  (σ : ℚ) ^ (σ - 2 * t) := by
  have : NeZero n := ⟨hn_pos.ne'⟩
  apply Rat.cast_injective (α := ℂ)
  rw [← wangSunSum_eq_wangSunSumRat n hn, wangSunSum_eq_closed_formula n hn]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs <;> push_cast <;> rfl

end Papers.arxiv_2610_02806
