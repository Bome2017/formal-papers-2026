module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Linear recurrences and
   rational Lambert series", arXiv:2604.25151v1, https://arxiv.org/abs/2604.25151v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.SkolemMahlerLech
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2604_25151.LinearRecurrence
public import TauCeti.Algebra.LinearRecurrence.Nondegenerate

import PaperLib.Algebra.LinearRecurrence.Closure

/-!
# Rational Power Series and the Skolem–Mahler–Lech Viewpoint

This module formalizes rational formal power series via the canonical Laurent-series embedding
`K⟦X⟧ → K⸨X⸩ ← RatFunc K`, regularity at `0`, proper-power substitution `X ↦ X ^ d`, the
equivalence between rational generating functions and eventual linear recurrences, the
Skolem–Mahler–Lech theorem for rational power series, and the nondegenerate refinement.

## Main declarations

* `Papers.«arxiv-2604.25151».IsRationalSeries`,
  `Papers.«arxiv-2604.25151».IsRegularAtZero`,
  `Papers.«arxiv-2604.25151».toPowerSeriesAtZero`,
  `Papers.«arxiv-2604.25151».substXPow`: rational formal power series, regularity at `0`, power
  series expansion at `0`, and proper-power substitution `X ↦ X ^ d` compatible with
  `PowerSeries.expand`.
* `Papers.«arxiv-2604.25151».isRationalSeries_mk_iff_isEventuallyRecurrent`,
  `Papers.«arxiv-2604.25151».isRationalSeries_mk_iff_isEventuallyRecurrent_complex`: equivalence
  between rationality of the ordinary generating function and eventual linear recurrence.
* `Papers.«arxiv-2604.25151».isSkolemZeroSet_eventually_periodic`,
  `Papers.«arxiv-2604.25151».IsRationalSeries.isSkolemZeroSet_zeroSet`,
  `Papers.«arxiv-2604.25151».IsRationalSeries.eventually_periodic_zeroSet`,
  `Papers.«arxiv-2604.25151».isSkolemZeroSet_zeroSet_of_coe_mk_eq_complex`,
  `Papers.«arxiv-2604.25151».eventually_periodic_zeroSet_of_coe_mk_eq_complex`:
  Skolem–Mahler–Lech zero-set structure and eventual periodicity for rational power series.
* `Papers.«arxiv-2604.25151».finite_zeroSet_of_isNondegenerate`,
  `Papers.«arxiv-2604.25151».finite_zeroSet_of_isNondegenerate_complex`: finiteness of the zero
  set of any nonzero solution to a nondegenerate linear recurrence over a characteristic-zero field.

## Source correspondence

* `\label{lem:rational-recurrence}` (rationality equivalence):
  `isRationalSeries_mk_iff_isEventuallyRecurrent`,
  `isRationalSeries_mk_iff_isEventuallyRecurrent_complex`
* `\label{thm:SML-rational}`: `isSkolemZeroSet_eventually_periodic`,
  `IsRationalSeries.isSkolemZeroSet_zeroSet`, `IsRationalSeries.eventually_periodic_zeroSet`,
  `isSkolemZeroSet_zeroSet_of_coe_mk_eq`, `eventually_periodic_zeroSet_of_coe_mk_eq`,
  `isSkolemZeroSet_zeroSet_of_coe_mk_eq_complex`,
  `eventually_periodic_zeroSet_of_coe_mk_eq_complex`
* `\label{rem:SML-nondegenerate}`: `finite_zeroSet_of_isNondegenerate`,
  `finite_zeroSet_of_isNondegenerate_complex`
-/

public section

namespace Papers.arxiv_2604_25151

open Finset LinearRecurrence Polynomial
open scoped PowerSeries LaurentSeries RatFunc nonZeroDivisors

/-! ### 1. Rational formal power series and the `RatFunc` / `LaurentSeries` bridge -/

/-- Expanding a coerced polynomial `(P : R⟦X⟧)` by a nonzero exponent `d` agrees with coercing
`Polynomial.expand R d P`. -/
theorem powerSeries_expand_coe {R : Type*} [CommRing R] (d : ℕ) (hd : d ≠ 0) (P : R[X]) :
    PowerSeries.expand d hd (P : R⟦X⟧) = ((Polynomial.expand R d P : R[X]) : R⟦X⟧) := by
  ext n
  rw [PowerSeries.coeff_expand, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_expand (Nat.pos_of_ne_zero hd)]

section Field

variable {K : Type*} [Field K]

/-- A formal power series `F : K⟦X⟧` over a field `K` is rational if its coercion in the formal
Laurent series field `K⸨X⸩` equals the coercion of some rational function `R : RatFunc K`. -/
def IsRationalSeries (F : K⟦X⟧) : Prop :=
  ∃ R : RatFunc K, (F : K⸨X⸩) = (R : K⸨X⸩)

/-- Definitional unfolding of `IsRationalSeries`. -/
theorem isRationalSeries_def (F : K⟦X⟧) :
    IsRationalSeries F = ∃ R : RatFunc K, (F : K⸨X⸩) = (R : K⸨X⸩) := by
  rfl

@[simp, grind =]
theorem isRationalSeries_iff (F : K⟦X⟧) :
    IsRationalSeries F ↔ ∃ R : RatFunc K, (F : K⸨X⸩) = (R : K⸨X⸩) := by
  rfl

/-- Every polynomial coerced into `K⟦X⟧` is a rational power series. -/
theorem isRationalSeries_coe (P : K[X]) : IsRationalSeries (P : K⟦X⟧) :=
  ⟨algebraMap K[X] (RatFunc K) P, RatFunc.coe_coe P⟩

/-- The zero formal power series is rational. -/
theorem IsRationalSeries.zero : IsRationalSeries (0 : K⟦X⟧) :=
  ⟨0, by simp [PowerSeries.coe_zero]⟩

/-- The multiplicative identity `1 : K⟦X⟧` is a rational power series. -/
theorem IsRationalSeries.one : IsRationalSeries (1 : K⟦X⟧) :=
  ⟨1, by simp [PowerSeries.coe_one]⟩

/-- Sum of two rational formal power series is rational. -/
theorem IsRationalSeries.add {F G : K⟦X⟧} (hF : IsRationalSeries F) (hG : IsRationalSeries G) :
    IsRationalSeries (F + G) := by
  obtain ⟨R₁, h₁⟩ := hF
  obtain ⟨R₂, h₂⟩ := hG
  exact ⟨R₁ + R₂, by rw [PowerSeries.coe_add, h₁, h₂, ← map_add]⟩

/-- Difference of two rational formal power series is rational. -/
theorem IsRationalSeries.sub {F G : K⟦X⟧} (hF : IsRationalSeries F) (hG : IsRationalSeries G) :
    IsRationalSeries (F - G) := by
  obtain ⟨R₁, h₁⟩ := hF
  obtain ⟨R₂, h₂⟩ := hG
  exact ⟨R₁ - R₂, by rw [PowerSeries.coe_sub, h₁, h₂, ← map_sub]⟩

/-- Negation of a rational formal power series is rational. -/
theorem IsRationalSeries.neg {F : K⟦X⟧} (hF : IsRationalSeries F) : IsRationalSeries (-F) := by
  obtain ⟨R, h⟩ := hF
  exact ⟨-R, by rw [PowerSeries.coe_neg, h, ← map_neg]⟩

/-- Product of two rational formal power series is rational. -/
theorem IsRationalSeries.mul {F G : K⟦X⟧} (hF : IsRationalSeries F) (hG : IsRationalSeries G) :
    IsRationalSeries (F * G) := by
  obtain ⟨R₁, h₁⟩ := hF
  obtain ⟨R₂, h₂⟩ := hG
  exact ⟨R₁ * R₂, by rw [PowerSeries.coe_mul, h₁, h₂, ← map_mul]⟩

/-- Scalar multiple of a rational formal power series is rational. -/
theorem IsRationalSeries.smul (c : K) {F : K⟦X⟧} (hF : IsRationalSeries F) :
    IsRationalSeries (c • F) := by
  obtain ⟨R, h⟩ := hF
  refine ⟨c • R, ?_⟩
  have hcF : c • F = PowerSeries.C c * F := PowerSeries.smul_eq_C_mul F c
  have hcR : c • R = RatFunc.C c * R := RatFunc.smul_eq_C_mul c R
  have hC : ((PowerSeries.C c : K⟦X⟧) : K⸨X⸩) = ((RatFunc.C c : RatFunc K) : K⸨X⸩) := by
    rw [← Polynomial.coe_C, RatFunc.coe_coe, RatFunc.coePolynomial_eq_algebraMap,
      RatFunc.algebraMap_C]
  rw [hcF, hcR, PowerSeries.coe_mul, hC, h, ← map_mul]

/-- A rational function `R : RatFunc K` over a field `K` is regular at `0` if its normalized monic
denominator `R.denom` has nonzero constant coefficient. -/
def IsRegularAtZero (R : RatFunc K) : Prop :=
  R.denom.coeff 0 ≠ 0

/-- Definitional unfolding of `IsRegularAtZero`. -/
theorem isRegularAtZero_def (R : RatFunc K) :
    IsRegularAtZero R = (R.denom.coeff 0 ≠ 0) := by
  rfl

@[simp, grind =]
theorem isRegularAtZero_iff (R : RatFunc K) :
    IsRegularAtZero R ↔ R.denom.coeff 0 ≠ 0 := by
  rfl

/-- Every polynomial `P : K[X]` viewed in `RatFunc K` is regular at `0`. -/
theorem isRegularAtZero_algebraMap (P : K[X]) :
    IsRegularAtZero (algebraMap K[X] (RatFunc K) P) := by
  simp [IsRegularAtZero]

/-- The zero rational function is regular at `0`. -/
theorem isRegularAtZero_zero : IsRegularAtZero (0 : RatFunc K) := by
  simp [IsRegularAtZero]

/-- The rational function `1` is regular at `0`. -/
theorem isRegularAtZero_one : IsRegularAtZero (1 : RatFunc K) := by
  simp [IsRegularAtZero]

/-- Every constant rational function `RatFunc.C c` is regular at `0`. -/
theorem isRegularAtZero_C (c : K) : IsRegularAtZero (RatFunc.C c) := by
  simp [IsRegularAtZero]

/-- The indeterminate `RatFunc.X` is regular at `0`. -/
theorem isRegularAtZero_X : IsRegularAtZero (RatFunc.X : RatFunc K) := by
  simp [IsRegularAtZero]

/-- Formal power series expansion at `0` of a rational function `R : RatFunc K`, defined as
`(R.num : K⟦X⟧) * Ring.inverse (R.denom : K⟦X⟧)`. -/
noncomputable def toPowerSeriesAtZero (R : RatFunc K) : K⟦X⟧ :=
  (R.num : K⟦X⟧) * Ring.inverse (R.denom : K⟦X⟧)

/-- Definitional unfolding of `toPowerSeriesAtZero`. -/
theorem toPowerSeriesAtZero_def (R : RatFunc K) :
    toPowerSeriesAtZero R = (R.num : K⟦X⟧) * Ring.inverse (R.denom : K⟦X⟧) := by
  rfl

/-- If `R : RatFunc K` is regular at `0`, then `(R.denom : K⟦X⟧)` is a unit in `K⟦X⟧`. -/
theorem IsRegularAtZero.isUnit_coe_denom {R : RatFunc K} (hR : IsRegularAtZero R) :
    IsUnit (R.denom : K⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, isUnit_iff_ne_zero]
  exact hR

/-- If `R : RatFunc K` is regular at `0`, then `(R.denom : K⟦X⟧) * toPowerSeriesAtZero R` equals
`(R.num : K⟦X⟧)`. -/
theorem IsRegularAtZero.coe_denom_mul_toPowerSeriesAtZero {R : RatFunc K}
    (hR : IsRegularAtZero R) :
    (R.denom : K⟦X⟧) * toPowerSeriesAtZero R = (R.num : K⟦X⟧) := by
  rw [toPowerSeriesAtZero_def, mul_left_comm, Ring.mul_inverse_cancel _ hR.isUnit_coe_denom,
    mul_one]

private lemma coe_ratFunc_div (P Q : K[X]) :
    ((algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q : RatFunc K) : K⸨X⸩) =
      ((P : K⟦X⟧) : K⸨X⸩) / ((Q : K⟦X⟧) : K⸨X⸩) := by
  change algebraMap (RatFunc K) K⸨X⸩ (algebraMap K[X] (RatFunc K) P /
    algebraMap K[X] (RatFunc K) Q) = _
  rw [map_div₀, ← RatFunc.coePolynomial_eq_algebraMap,
    ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe, ← RatFunc.coe_coe]

private lemma coe_poly_laurent_ne_zero {Q : K[X]} (hQ : Q ≠ 0) :
    ((Q : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
  intro h0
  rw [← PowerSeries.coe_zero] at h0
  exact hQ (Polynomial.coe_eq_zero_iff.mp (HahnSeries.ofPowerSeries_injective h0))

/-- A formal power series `F : K⟦X⟧` and a rational function `R : RatFunc K` have the same
Laurent series in `K⸨X⸩` if and only if `R` is regular at `0` and
`(R.denom : K⟦X⟧) * F = (R.num : K⟦X⟧)`. -/
theorem coe_powerSeries_eq_coe_iff_mul_eq {F : K⟦X⟧} {R : RatFunc K} :
    (F : K⸨X⸩) = (R : K⸨X⸩) ↔ IsRegularAtZero R ∧ (R.denom : K⟦X⟧) * F = (R.num : K⟦X⟧) := by
  have hR_eq : (R : K⸨X⸩) = ((R.num : K⟦X⟧) : K⸨X⸩) / ((R.denom : K⟦X⟧) : K⸨X⸩) := by
    conv_lhs => rw [← R.num_div_denom]
    exact coe_ratFunc_div R.num R.denom
  have hden_ne : ((R.denom : K⟦X⟧) : K⸨X⸩) ≠ 0 := coe_poly_laurent_ne_zero R.denom_ne_zero
  have hmul_iff : (F : K⸨X⸩) = (R : K⸨X⸩) ↔ (R.denom : K⟦X⟧) * F = (R.num : K⟦X⟧) := by
    rw [hR_eq, eq_div_iff hden_ne, mul_comm, ← PowerSeries.coe_mul]
    exact HahnSeries.ofPowerSeries_injective.eq_iff
  rw [hmul_iff]
  refine ⟨fun hmul ↦ ⟨?_, hmul⟩, And.right⟩
  rw [isRegularAtZero_iff]
  intro h0
  have hnum0 : R.num.coeff 0 = 0 := by
    have hc := congrArg (PowerSeries.constantCoeff (R := K)) hmul
    rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe, h0, zero_mul] at hc
    exact hc.symm
  have hX_denom : Polynomial.X ∣ R.denom := Polynomial.X_dvd_iff.mpr h0
  have hX_num : Polynomial.X ∣ R.num := Polynomial.X_dvd_iff.mpr hnum0
  exact Polynomial.not_isUnit_X (R.isCoprime_num_denom.isUnit_of_dvd' hX_num hX_denom)

/-- A formal power series `F : K⟦X⟧` and a rational function `R : RatFunc K` have the same Laurent
series in `K⸨X⸩` if and only if `R` is regular at `0` and `toPowerSeriesAtZero R = F`. -/
theorem coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq {F : K⟦X⟧} {R : RatFunc K} :
    (F : K⸨X⸩) = (R : K⸨X⸩) ↔ IsRegularAtZero R ∧ toPowerSeriesAtZero R = F := by
  rw [coe_powerSeries_eq_coe_iff_mul_eq]
  refine and_congr_right fun hR ↦ ⟨fun hmul ↦ ?_, fun hEq ↦ ?_⟩
  · rw [toPowerSeriesAtZero_def, ← hmul, mul_right_comm,
      Ring.mul_inverse_cancel _ hR.isUnit_coe_denom, one_mul]
  · rw [← hEq]
    exact hR.coe_denom_mul_toPowerSeriesAtZero

/-- When `R : RatFunc K` is regular at `0`, coercing `toPowerSeriesAtZero R` to `K⸨X⸩` recovers
`(R : K⸨X⸩)`. -/
theorem IsRegularAtZero.coe_toPowerSeriesAtZero {R : RatFunc K} (hR : IsRegularAtZero R) :
    ((toPowerSeriesAtZero R : K⟦X⟧) : K⸨X⸩) = (R : K⸨X⸩) :=
  coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mpr ⟨hR, rfl⟩

/-- When `R : RatFunc K` is regular at `0`, `toPowerSeriesAtZero R` is a rational power series. -/
theorem IsRegularAtZero.isRationalSeries_toPowerSeriesAtZero {R : RatFunc K}
    (hR : IsRegularAtZero R) :
    IsRationalSeries (toPowerSeriesAtZero R) :=
  ⟨R, hR.coe_toPowerSeriesAtZero⟩

/-- For any polynomial `P : K[X]`, `toPowerSeriesAtZero (algebraMap K[X] (RatFunc K) P)` equals
`(P : K⟦X⟧)`. -/
@[simp, grind =]
theorem toPowerSeriesAtZero_algebraMap (P : K[X]) :
    toPowerSeriesAtZero (algebraMap K[X] (RatFunc K) P) = (P : K⟦X⟧) :=
  (coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp
    ((RatFunc.coe_coe P).trans (congrArg (algebraMap (RatFunc K) K⸨X⸩)
      (RatFunc.coePolynomial_eq_algebraMap P)))).2

/-! ### 2. Proper-power substitution `X ↦ X ^ d` on `RatFunc` -/

private lemma expand_nonZeroDivisors (d : ℕ) (hd : d ≠ 0) :
    K[X]⁰ ≤ K[X]⁰.comap (Polynomial.expand K d) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (Polynomial.expand_injective (Nat.pos_of_ne_zero hd))

/-- The `K`-algebra endomorphism `H(X) ↦ H(X ^ d)` on `RatFunc K` induced by `Polynomial.expand K d`
for `d ≠ 0`. -/
noncomputable def substXPow (d : ℕ) (hd : d ≠ 0) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.mapAlgHom (Polynomial.expand K d) (expand_nonZeroDivisors d hd)

/-- Definitional unfolding of `substXPow`. -/
theorem substXPow_def (d : ℕ) (hd : d ≠ 0) :
    substXPow (K := K) d hd =
      RatFunc.mapAlgHom (Polynomial.expand K d)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.expand_injective (Nat.pos_of_ne_zero hd))) := by
  rfl

/-- `substXPow d hd` acts on polynomials `algebraMap K[X] (RatFunc K) P` via
`Polynomial.expand K d`. -/
@[simp, grind =]
theorem substXPow_algebraMap (d : ℕ) (hd : d ≠ 0) (P : K[X]) :
    substXPow d hd (algebraMap K[X] (RatFunc K) P) =
      algebraMap K[X] (RatFunc K) (Polynomial.expand K d P) := by
  have h1 : algebraMap K[X] (RatFunc K) P =
      algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) 1 := by
    simp
  have h2 : (substXPow (K := K) d hd : RatFunc K → RatFunc K) =
      RatFunc.map (Polynomial.expand K d) (expand_nonZeroDivisors d hd) := by
    rw [substXPow_def]
    exact RatFunc.coe_mapAlgHom_eq_coe_map _ _
  rw [h1, congrFun h2, RatFunc.map_apply_div, map_one, map_one, div_one]

/-- `substXPow d hd` maps ratios of polynomials by applying `Polynomial.expand K d` to numerator
and denominator. -/
theorem substXPow_div (d : ℕ) (hd : d ≠ 0) (P Q : K[X]) :
    substXPow d hd (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) =
      algebraMap K[X] (RatFunc K) (Polynomial.expand K d P) /
        algebraMap K[X] (RatFunc K) (Polynomial.expand K d Q) := by
  rw [map_div₀, substXPow_algebraMap, substXPow_algebraMap]

/-- `substXPow d hd` maps `RatFunc.X` to `RatFunc.X ^ d`. -/
@[simp, grind =]
theorem substXPow_X (d : ℕ) (hd : d ≠ 0) :
    substXPow d hd (RatFunc.X : RatFunc K) = RatFunc.X ^ d := by
  rw [← RatFunc.algebraMap_X, substXPow_algebraMap, Polynomial.expand_X, map_pow,
    RatFunc.algebraMap_X]

/-- `substXPow d hd` fixes constants `RatFunc.C c`. -/
@[simp, grind =]
theorem substXPow_C (d : ℕ) (hd : d ≠ 0) (c : K) :
    substXPow d hd (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_eq_C, AlgHom.commutes]

/-- For `d ≠ 0`, `substXPow d hd` is injective. -/
theorem substXPow_injective (d : ℕ) (hd : d ≠ 0) :
    Function.Injective (substXPow d hd : RatFunc K →ₐ[K] RatFunc K) :=
  RatFunc.map_injective (Polynomial.expand K d) (expand_nonZeroDivisors d hd)
    (Polynomial.expand_injective (Nat.pos_of_ne_zero hd))

/-- Compatibility of `PowerSeries.expand` and `substXPow` inside `K⸨X⸩`: if `F : K⟦X⟧`
represents `H : RatFunc K`, then `PowerSeries.expand d hd F` represents `substXPow d hd H`. -/
theorem coe_expand_eq_coe_substXPow (d : ℕ) (hd : d ≠ 0) {F : K⟦X⟧} {H : RatFunc K}
    (hFH : (F : K⸨X⸩) = (H : K⸨X⸩)) :
    ((PowerSeries.expand d hd F : K⟦X⟧) : K⸨X⸩) = ((substXPow d hd H : RatFunc K) : K⸨X⸩) := by
  obtain ⟨_, hmul⟩ := coe_powerSeries_eq_coe_iff_mul_eq.mp hFH
  have hexp := congrArg (PowerSeries.expand d hd) hmul
  rw [map_mul, powerSeries_expand_coe, powerSeries_expand_coe] at hexp
  have hQ_ne : Polynomial.expand K d H.denom ≠ 0 :=
    (Polynomial.expand_ne_zero (Nat.pos_of_ne_zero hd)).mpr H.denom_ne_zero
  have hQ_laurent_ne : (((Polynomial.expand K d H.denom : K[X]) : K⟦X⟧) : K⸨X⸩) ≠ 0 :=
    coe_poly_laurent_ne_zero hQ_ne
  have hH_sub : substXPow d hd H =
      algebraMap K[X] (RatFunc K) (Polynomial.expand K d H.num) /
        algebraMap K[X] (RatFunc K) (Polynomial.expand K d H.denom) := by
    conv_lhs => rw [← H.num_div_denom]
    exact substXPow_div d hd H.num H.denom
  rw [hH_sub, coe_ratFunc_div, eq_div_iff hQ_laurent_ne, mul_comm, ← PowerSeries.coe_mul, hexp]

/-- Regularity at `0` is preserved by `substXPow d hd` for `d ≠ 0`. -/
theorem IsRegularAtZero.map_substXPow {H : RatFunc K} (hH : IsRegularAtZero H) (d : ℕ)
    (hd : d ≠ 0) :
    IsRegularAtZero (substXPow d hd H) :=
  (coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp
    (coe_expand_eq_coe_substXPow d hd hH.coe_toPowerSeriesAtZero)).1

/-- For `H : RatFunc K` regular at `0` and `d ≠ 0`, the power series at `0` of `substXPow d hd H`
equals `PowerSeries.expand d hd (toPowerSeriesAtZero H)`. -/
theorem IsRegularAtZero.toPowerSeriesAtZero_substXPow {H : RatFunc K} (hH : IsRegularAtZero H)
    (d : ℕ) (hd : d ≠ 0) :
    toPowerSeriesAtZero (substXPow d hd H) = PowerSeries.expand d hd (toPowerSeriesAtZero H) :=
  (coe_powerSeries_eq_coe_iff_toPowerSeriesAtZero_eq.mp
    (coe_expand_eq_coe_substXPow d hd hH.coe_toPowerSeriesAtZero)).2

/-- A formal power series `F : K⟦X⟧` over a field `K` is rational if and only if there exist
polynomials `P, Q : K[X]` with `Q.coeff 0 ≠ 0` such that `(Q : K⟦X⟧) * F = (P : K⟦X⟧)`. -/
theorem isRationalSeries_iff_exists_mul_eq (F : K⟦X⟧) :
    IsRationalSeries F ↔ ∃ P Q : K[X], Q.coeff 0 ≠ 0 ∧ (Q : K⟦X⟧) * F = (P : K⟦X⟧) := by
  constructor
  · rintro ⟨R, hR⟩
    obtain ⟨hreg, hmul⟩ := coe_powerSeries_eq_coe_iff_mul_eq.mp hR
    exact ⟨R.num, R.denom, hreg, hmul⟩
  · rintro ⟨P, Q, hQ0, hmul⟩
    have hQ_ne : Q ≠ 0 := fun h ↦ hQ0 (by simp [h])
    have hQ_laurent : ((Q : K⟦X⟧) : K⸨X⸩) ≠ 0 := coe_poly_laurent_ne_zero hQ_ne
    refine ⟨algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q, ?_⟩
    change (F : K⸨X⸩) = algebraMap (RatFunc K) K⸨X⸩ _
    rw [map_div₀, ← RatFunc.coePolynomial_eq_algebraMap,
      ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe, ← RatFunc.coe_coe,
      eq_div_iff hQ_laurent, mul_comm, ← PowerSeries.coe_mul, hmul]

/-- Expanding a rational formal power series `F` by a nonzero exponent `d` yields a rational formal
power series. -/
theorem IsRationalSeries.expand {F : K⟦X⟧} (hF : IsRationalSeries F) (d : ℕ) (hd : d ≠ 0) :
    IsRationalSeries (PowerSeries.expand d hd F) := by
  obtain ⟨H, hH⟩ := hF
  exact ⟨substXPow d hd H, coe_expand_eq_coe_substXPow d hd hH⟩

/-- Over any field `K`, the formal power series generating function `PowerSeries.mk u` of a
sequence `u : ℕ → K` is rational if and only if `u` is eventually linearly recurrent. -/
theorem isRationalSeries_mk_iff_isEventuallyRecurrent (u : ℕ → K) :
    IsRationalSeries (PowerSeries.mk u) ↔ IsEventuallyRecurrent u := by
  rw [isRationalSeries_iff_exists_mul_eq, isEventuallyRecurrent_iff_isCFinite,
    LinearRecurrence.isCFinite_iff_exists_isUnit_coeff_zero_mul_mk_eq]
  simp_rw [isUnit_iff_ne_zero]

/-- For a complex sequence `u : ℕ → ℂ`, the formal power series generating function
`PowerSeries.mk u` is rational if and only if `u` is eventually linearly recurrent. -/
theorem isRationalSeries_mk_iff_isEventuallyRecurrent_complex (u : ℕ → ℂ) :
    IsRationalSeries (PowerSeries.mk u) ↔ IsEventuallyRecurrent u :=
  isRationalSeries_mk_iff_isEventuallyRecurrent u

end Field

/-! ### 3. Skolem–Mahler–Lech for rational power series and nondegenerate refinement -/

/-- Every Skolem zero set `S ⊆ ℕ` is eventually periodic: there exist `M > 0` and `N₀ : ℕ` such
that `n + M ∈ S ↔ n ∈ S` for all `n ≥ N₀`. -/
theorem isSkolemZeroSet_eventually_periodic {S : Set ℕ} (hS : IsSkolemZeroSet S) :
    ∃ M N₀ : ℕ, 0 < M ∧ ∀ n ≥ N₀, n + M ∈ S ↔ n ∈ S := by
  obtain ⟨M, N₀, hM, hdich⟩ := hS.exists_common_modulus_dichotomy
  refine ⟨M, N₀, hM, fun n hn ↦ ?_⟩
  let r : ℕ := n % M
  let k : ℕ := n / M
  have hr : r < M := Nat.mod_lt n hM
  have hn_eq : r + M * k = n := Nat.mod_add_div n M
  have hnM_eq : r + M * (k + 1) = n + M := by
    calc r + M * (k + 1) = r + M * k + M := by ring
      _ = n + M := by rw [hn_eq]
  rcases hdich r hr with hall_in | hall_out
  · have h1 : n ∈ S := hn_eq ▸ hall_in k (hn_eq.symm ▸ hn)
    have h2 : n + M ∈ S := hnM_eq ▸ hall_in (k + 1) (by omega)
    exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
  · have h1 : n ∉ S := hn_eq ▸ hall_out k (hn_eq.symm ▸ hn)
    have h2 : n + M ∉ S := hnM_eq ▸ hall_out (k + 1) (by omega)
    exact ⟨fun h ↦ (h2 h).elim, fun h ↦ (h1 h).elim⟩

/-- Backward uniqueness for solutions of a linear recurrence over a field `K` with nonzero constant
characteristic coefficient: if `u` solves `E`, `E.charPoly.coeff 0 ≠ 0`, and a forward shift
`n ↦ u (n + a)` vanishes identically, then `u = 0`. -/
theorem eq_zero_of_shift_eq_zero {K : Type*} [Field K] {E : LinearRecurrence K}
    (h0 : E.charPoly.coeff 0 ≠ 0) {u : ℕ → K} (hu : E.IsSolution u) {a : ℕ}
    (ha : ∀ n : ℕ, u (n + a) = 0) :
    u = 0 := by
  induction a with
  | zero =>
    ext n
    simpa using ha n
  | succ m ih =>
    refine ih fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rcases Nat.eq_zero_or_pos E.order with hord0 | hord_pos
      · have hm := hu m
        have : IsEmpty (Fin E.order) := hord0 ▸ inferInstance
        simp only [Finset.univ_eq_empty, Finset.sum_empty, hord0, add_zero] at hm
        simpa using hm
      · have hc0 : E.coeffs ⟨0, hord_pos⟩ ≠ 0 := by
          intro hc
          apply h0
          rw [charPoly_coeff_zero_of_order_pos hord_pos, hc, neg_zero]
        have hm := hu m
        have hlhs : u (m + E.order) = 0 := by
          have hidx : m + E.order = (E.order - 1) + (m + 1) := by omega
          rw [hidx]
          exact ha (E.order - 1)
        rw [hlhs, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hord_pos⟩)] at hm
        have herase : ∑ i ∈ Finset.univ.erase ⟨0, hord_pos⟩, E.coeffs i * u (m + i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi_ne : (i : ℕ) ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hval)
          have hidx : m + (i : ℕ) = ((i : ℕ) - 1) + (m + 1) := by omega
          rw [hidx, ha ((i : ℕ) - 1), mul_zero]
        rw [herase, add_zero] at hm
        have hum : u (m + 0) = 0 := (mul_eq_zero.mp hm.symm).resolve_left hc0
        simpa using hum
    · have hidx : n + m = (n - 1) + (m + 1) := by omega
      rw [hidx]
      exact ha (n - 1)

/-- **Nondegenerate Skolem–Mahler–Lech theorem.** Over a field `K` of characteristic zero, every
nonzero solution `u` of a nondegenerate linear recurrence `E` has only finitely many zeros. -/
theorem finite_zeroSet_of_isNondegenerate {K : Type*} [Field K] [CharZero K]
    {E : LinearRecurrence K} (hE : E.IsNondegenerate) {u : ℕ → K} (hu : E.IsSolution u)
    (hu0 : u ≠ 0) :
    {n : ℕ | u n = 0}.Finite := by
  classical
  by_contra hinf
  obtain ⟨F, P, hP, hEq⟩ := (isSkolemZeroSet_iff _).mp hu.isSkolemZeroSet_zeroSet
  have hP_ne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hinf
    rw [hEq]
    simp
  obtain ⟨⟨a, M⟩, hpP⟩ := hP_ne
  have hM : 0 < M := hP (a, M) hpP
  have hprog : ∀ k : ℕ, u (a + M * k) = 0 := fun k ↦ by
    have hmem : a + M * k ∈ {n : ℕ | u n = 0} := by
      rw [hEq]
      exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨(a, M), hpP, ⟨k, rfl⟩⟩)
    exact hmem
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let w : ℕ → K := fun n ↦ u (n + a)
  have hw : E.IsSolution w := hu.shift a
  let E_L : LinearRecurrence L := E.map ι
  let w_L : ℕ → L := ι ∘ w
  have hw_L : E_L.IsSolution w_L := hw.map ι
  have hE_L0 : E_L.charPoly.coeff 0 ≠ 0 := by
    rw [charPoly_map, Polynomial.coeff_map]
    exact fun h ↦ hE.coeff_zero_ne_zero (ι.injective (h.trans (map_zero ι).symm))
  obtain ⟨P_poly, -, hclosed⟩ :=
    E_L.exists_eq_sum_eval_mul_pow (IsAlgClosed.splits E_L.charPoly) hE_L0 hw_L
  set R : Finset L := E_L.charPoly.roots.toFinset
  have hR_root : ∀ θ ∈ R, θ ∈ E.charPoly.rootSet L := fun θ hθ ↦ by
    have hmem : θ ∈ (E.charPoly.map ι).roots := by
      rw [← charPoly_map]
      exact Multiset.mem_toFinset.mp hθ
    rw [mem_rootSet_of_ne E.charPoly_monic.ne_zero, Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots ((E.charPoly_monic.map ι).ne_zero)).mp hmem
  obtain ⟨_, hpow_sep⟩ := (isNondegenerate_iff_pow E).mp hE
  have hinj : Set.InjOn (fun θ : L ↦ θ ^ M) (R : Set L) :=
    fun θ₁ h₁ θ₂ h₂ heq ↦ by_contra fun hne ↦
      hpow_sep (hR_root θ₁ h₁) (hR_root θ₂ h₂) hne M hM heq
  let S : Finset L := R.image (fun θ ↦ θ ^ M)
  have hS_ne : ∀ μ ∈ S, μ ≠ 0 := by
    intro μ hμ
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hμ
    exact pow_ne_zero M (hE.root_ne_zero (hR_root θ hθ))
  let aff : L[X] := Polynomial.C (M : L) * Polynomial.X
  let Q : L → L[X] := fun μ ↦ ∑ θ ∈ R with θ ^ M = μ, (P_poly θ).comp aff
  have hQ_single : ∀ θ ∈ R, Q (θ ^ M) = (P_poly θ).comp aff := fun θ hθ ↦ by
    dsimp only [Q]
    rw [Finset.sum_eq_single θ]
    · intro θ' hθ' hne
      obtain ⟨hθ'R, hpow_eq⟩ := Finset.mem_filter.mp hθ'
      exact (hne (hinj hθ'R hθ hpow_eq)).elim
    · intro hnot
      exact (hnot (Finset.mem_filter.mpr ⟨hθ, rfl⟩)).elim
  have hsum_zero : ∀ k : ℕ, ∑ μ ∈ S, (Q μ).eval (k : L) * μ ^ k = 0 := fun k ↦ by
    rw [Finset.sum_image hinj]
    calc ∑ θ ∈ R, (Q (θ ^ M)).eval (k : L) * (θ ^ M) ^ k
        = ∑ θ ∈ R, (P_poly θ).eval ((M * k : ℕ) : L) * θ ^ (M * k) := by
          refine Finset.sum_congr rfl fun θ hθ ↦ ?_
          rw [hQ_single θ hθ, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Nat.cast_mul, pow_mul]
      _ = w_L (M * k) := (hclosed (M * k)).symm
      _ = ι (u (a + M * k)) := by simp [w_L, w, add_comm]
      _ = 0 := by rw [hprog k, map_zero]
  have hQ_zero : ∀ μ ∈ S, Q μ = 0 :=
    TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero hS_ne hsum_zero
  have hM_L : (M : L) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hP_zero : ∀ θ ∈ R, P_poly θ = 0 := fun θ hθ ↦ by
    have hcomp0 : (P_poly θ).comp aff = 0 := by
      rw [← hQ_single θ hθ]
      exact hQ_zero (θ ^ M) (Finset.mem_image_of_mem _ hθ)
    have hinv : aff.comp (Polynomial.C (M : L)⁻¹ * Polynomial.X) = Polynomial.X := by
      dsimp only [aff]
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
        ← Polynomial.C_mul, mul_inv_cancel₀ hM_L, Polynomial.C_1, one_mul]
    calc P_poly θ = (P_poly θ).comp Polynomial.X := (P_poly θ).comp_X.symm
      _ = (P_poly θ).comp (aff.comp (Polynomial.C (M : L)⁻¹ * Polynomial.X)) := by
          nth_rw 1 [← hinv]
      _ = ((P_poly θ).comp aff).comp (Polynomial.C (M : L)⁻¹ * Polynomial.X) :=
          (Polynomial.comp_assoc _ _ _).symm
      _ = 0 := by rw [hcomp0, Polynomial.zero_comp]
  have hw_zero : ∀ n : ℕ, u (n + a) = 0 := fun n ↦ by
    have hwL0 : w_L n = 0 := by
      rw [hclosed n]
      exact Finset.sum_eq_zero fun θ hθ ↦ by simp [hP_zero θ hθ]
    exact ι.injective (hwL0.trans (map_zero ι).symm)
  exact hu0 (eq_zero_of_shift_eq_zero hE.coeff_zero_ne_zero hu hw_zero)

/-- Every nonzero complex solution `u : ℕ → ℂ` of a nondegenerate linear recurrence `E` has only
finitely many zeros. -/
theorem finite_zeroSet_of_isNondegenerate_complex {E : LinearRecurrence ℂ}
    (hE : E.IsNondegenerate) {u : ℕ → ℂ} (hu : E.IsSolution u) (hu0 : u ≠ 0) :
    {n : ℕ | u n = 0}.Finite :=
  finite_zeroSet_of_isNondegenerate hE hu hu0

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

/-- **Skolem–Mahler–Lech theorem for rational power series.** Over a field `K` of characteristic
zero, if `PowerSeries.mk a` is a rational power series, then `{n : ℕ | a n = 0}` is a Skolem zero
set (the union of a finite set and finitely many arithmetic progressions). -/
theorem IsRationalSeries.isSkolemZeroSet_zeroSet {a : ℕ → K}
    (ha : IsRationalSeries (PowerSeries.mk a)) :
    IsSkolemZeroSet {n : ℕ | a n = 0} := by
  have hcf : IsCFinite a :=
    isEventuallyRecurrent_iff_isCFinite.mp ((isRationalSeries_mk_iff_isEventuallyRecurrent a).mp ha)
  exact hcf.isSkolemZeroSet_zeroSet

/-- Over a field `K` of characteristic zero, the zero set `{n : ℕ | a n = 0}` of any rational
formal power series `PowerSeries.mk a` is eventually periodic. -/
theorem IsRationalSeries.eventually_periodic_zeroSet {a : ℕ → K}
    (ha : IsRationalSeries (PowerSeries.mk a)) :
    ∃ M N₀ : ℕ, 0 < M ∧ ∀ n ≥ N₀, a (n + M) = 0 ↔ a n = 0 :=
  isSkolemZeroSet_eventually_periodic ha.isSkolemZeroSet_zeroSet

/-- Over a characteristic-zero field `K`, if the formal power series `PowerSeries.mk a` represents a
rational function `F : RatFunc K` in `K⸨X⸩`, then `{n : ℕ | a n = 0}` is a Skolem zero set. -/
theorem isSkolemZeroSet_zeroSet_of_coe_mk_eq {a : ℕ → K} {F : RatFunc K}
    (hF : ((PowerSeries.mk a : K⟦X⟧) : K⸨X⸩) = (F : K⸨X⸩)) :
    IsSkolemZeroSet {n : ℕ | a n = 0} :=
  IsRationalSeries.isSkolemZeroSet_zeroSet ⟨F, hF⟩

/-- Over a characteristic-zero field `K`, if `PowerSeries.mk a` represents `F : RatFunc K` in
`K⸨X⸩`, then the zero set `{n : ℕ | a n = 0}` is eventually periodic. -/
theorem eventually_periodic_zeroSet_of_coe_mk_eq {a : ℕ → K} {F : RatFunc K}
    (hF : ((PowerSeries.mk a : K⟦X⟧) : K⸨X⸩) = (F : K⸨X⸩)) :
    ∃ M N₀ : ℕ, 0 < M ∧ ∀ n ≥ N₀, a (n + M) = 0 ↔ a n = 0 :=
  isSkolemZeroSet_eventually_periodic (isSkolemZeroSet_zeroSet_of_coe_mk_eq hF)

end CharZeroField

/-- **Skolem–Mahler–Lech for complex rational power series.** If `PowerSeries.mk a` represents
`F : RatFunc ℂ` in `ℂ⸨X⸩`, then `Z(F) = {n : ℕ | a n = 0}` is a finite union of arithmetic
progressions together with a finite set. -/
theorem isSkolemZeroSet_zeroSet_of_coe_mk_eq_complex {a : ℕ → ℂ} {F : RatFunc ℂ}
    (hF : ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩)) :
    IsSkolemZeroSet {n : ℕ | a n = 0} :=
  isSkolemZeroSet_zeroSet_of_coe_mk_eq hF

/-- Eventual periodicity of the zero set `Z(F) = {n : ℕ | a n = 0}` of a complex rational power
series `F : RatFunc ℂ`. -/
theorem eventually_periodic_zeroSet_of_coe_mk_eq_complex {a : ℕ → ℂ} {F : RatFunc ℂ}
    (hF : ((PowerSeries.mk a : ℂ⟦X⟧) : ℂ⸨X⸩) = (F : ℂ⸨X⸩)) :
    ∃ M N₀ : ℕ, 0 < M ∧ ∀ n ≥ N₀, a (n + M) = 0 ↔ a n = 0 :=
  eventually_periodic_zeroSet_of_coe_mk_eq hF

/-! ### 4. Intended-domain non-vacuity check on `ℂ` -/

/-- Non-vacuity witness on `ℂ`: the geometric series `∑ (2 : ℂ) ^ n X ^ n` represents
`(1 - 2 * RatFunc.X)⁻¹ ∈ RatFunc ℂ`, is regular at `0`, satisfies a nondegenerate order-`1`
recurrence from the start, and has empty (hence finite) zero set. -/
theorem geom_two_nonvacuity_witness :
    let u : ℕ → ℂ := fun n ↦ (2 : ℂ) ^ n
    let R : RatFunc ℂ := (1 - RatFunc.C 2 * RatFunc.X)⁻¹
    IsRegularAtZero R ∧
      ((PowerSeries.mk u : ℂ⟦X⟧) : ℂ⸨X⸩) = (R : ℂ⸨X⸩) ∧
      IsRationalSeries (PowerSeries.mk u) ∧
      IsRecurrentFromStart u ∧
      IsEventuallyRecurrent u ∧
      {n : ℕ | u n = 0}.Finite := by
  intro u R
  let Q : ℂ[X] := 1 - Polynomial.C 2 * Polynomial.X
  have hQ0 : Q.coeff 0 = 1 := by simp [Q]
  have hmul : (Q : ℂ⟦X⟧) * PowerSeries.mk u = (1 : ℂ⟦X⟧) := by
    ext n
    cases n with
    | zero =>
      simp [Q, u]
    | succ m =>
      have hcoe : (Q : ℂ⟦X⟧) = 1 - PowerSeries.C (2 : ℂ) * PowerSeries.X := by
        simp [Q]
      rw [hcoe, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
      dsimp only [u]
      rw [pow_succ, mul_comm, sub_self]
  have hR_eq : R = algebraMap ℂ[X] (RatFunc ℂ) 1 / algebraMap ℂ[X] (RatFunc ℂ) Q := by
    simp [R, Q, one_div]
  have hQ_laurent : ((Q : ℂ⟦X⟧) : ℂ⸨X⸩) ≠ 0 := by
    apply coe_poly_laurent_ne_zero
    intro h0
    have := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h0
    simp [hQ0] at this
  have hcoe : ((PowerSeries.mk u : ℂ⟦X⟧) : ℂ⸨X⸩) = (R : ℂ⸨X⸩) := by
    rw [hR_eq, coe_ratFunc_div, eq_div_iff hQ_laurent, mul_comm, ← PowerSeries.coe_mul, hmul,
      Polynomial.coe_one]
  have hreg : IsRegularAtZero R := (coe_powerSeries_eq_coe_iff_mul_eq.mp hcoe).1
  have hrat : IsRationalSeries (PowerSeries.mk u) := ⟨R, hcoe⟩
  let E : LinearRecurrence ℂ := ⟨1, ![2]⟩
  have hsol : E.IsSolution u := fun n ↦ by simp [E, u, pow_succ, mul_comm]
  have hstart : IsRecurrentFromStart u :=
    (isRecurrentFromStart_iff u).mpr ⟨E, le_rfl, by simp [E], hsol⟩
  have hndeg : E.IsNondegenerate := by
    apply LinearRecurrence.isNondegenerate_of_order_le_one _ le_rfl
    rw [LinearRecurrence.charPoly_coeff_zero_of_order_pos zero_lt_one]
    simp [E]
  have hu0 : u ≠ 0 := fun h ↦ one_ne_zero (α := ℂ) (by simpa [u] using congrFun h 0)
  exact ⟨hreg, hcoe, hrat, hstart, hstart.isEventuallyRecurrent,
    finite_zeroSet_of_isNondegenerate_complex hndeg hsol hu0⟩

end Papers.arxiv_2604_25151

end
