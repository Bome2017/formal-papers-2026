module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mubin Shaikh, "Rationality and
   Quasipolynomiality of Restricted Rectangle Partitions", arXiv:2609.13305v1,
   https://arxiv.org/abs/2609.13305v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import Papers.arxiv_2609_13305.SlabTiling
public import Papers.arxiv_2609_13305.UpperSetSeries

import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Rational Generating Series and Exact Quasipolynomiality of Restricted Rectangle Partitions

Assembly of the rational generating function, reduced-denominator divisibility, expanded binomial
coefficient formula, elementary counting bounds, exact quasipolynomial degree, minimal eventual
quasiperiod divisibility, convention invariance at `n = 0`, and concrete benchmarks for restricted
rectangle partitions of a `2 × n` rectangle into bars of sizes `1 × j` (`1 ≤ j ≤ k`), completing
the formalization of Mubin Shaikh, *Rationality and Quasipolynomiality of Restricted Rectangle
Partitions* (`arXiv:2609.13305v1`).

## Main declarations

- `rectPartGenSeries`, `rectPartDenomPoly`, `rectPartNumPoly`,
  `rectPartGenSeries_eq_sum_evenParityVecs`, `coe_rectPartDenomPoly_mul_rectPartGenSeries`,
  `rectPartGenSeries_int_eq_mul_invOfUnit`, `rectPartGenSeries_rat_eq_div`,
  `exists_int_poly_rectPartGenSeries`: generating series, product denominator
  $\prod_{j=1}^k (1 - X^j)$, parity-slice numerator $P_k(X)$, and rational identities.
- `dvd_rectPartDenomPoly_of_isRelPrime`, `dvd_map_rectPartDenomPoly_of_isCoprime`,
  `exists_reduced_int_fraction_rectPartGenSeries`, `exists_reduced_rat_fraction_rectPartGenSeries`:
  reduced-denominator divisibility and normalized coprime fractions over $\mathbb{Z}[X]$ and
  $\mathbb{Q}[X]$.
- `lcmPeriod`, `expandedNumPoly`, `rectPartDenomPoly_mul_geom_prod`,
  `one_sub_X_pow_lcmPeriod_mul_rectPartGenSeries`, `rectPartGenSeries_rat_eq_expandedNumPoly_div`,
  `rectPartCount_eq_sum_mod_choose`: period $L = \mathrm{lcm}(1,\dots,k)$, expanded numerator
  $B_k(X)$ over $(1 - X^L)^k$, and exact binomial coefficient formula.
- `tailWeightSum`, `rectPartCount_lower_bound`, `rectPartCount_upper_bound`: elementary bounds
  $(\lfloor n / W \rfloor + 1)^{k-1} \le f_k(n) \le (2n + 1)^{k-1}$.
- `EventuallyIsQuasiPolynomialOfPeriodAndDegree`, `exists_constituents_lcmPeriod_degree_eq`,
  `eventuallyIsQuasiPolynomialOfPeriodAndDegree_lcmPeriod`,
  `minEventualQuasiPeriod_rectPartCount_dvd_lcmPeriod`,
  `eventuallyIsQuasiPolynomialOfPeriodAndDegree_minPeriod`,
  `rectPartCount_rational_and_eventuallyQuasiPolynomial`, `mk_sub_rectPartGenSeries_of_eq_pos`,
  `rational_and_eventuallyQuasiPolynomial_of_eq_pos`: exact degree $k - 1$ on every residue class,
  quasiperiod divisibility, main theorem, and `n = 0` convention invariance.

## Source correspondence

Source file: `rectangle_partition_quasipolynomial.tex`:
- Section 1 (`\label{thm:main}`, `\label{eq:gf}`, lines 43–58): `rectPartGenSeries`,
  `rectPartDenomPoly`, `exists_int_poly_rectPartGenSeries`, `dvd_rectPartDenomPoly_of_isRelPrime`,
  `dvd_map_rectPartDenomPoly_of_isCoprime`, `exists_reduced_int_fraction_rectPartGenSeries`,
  `exists_reduced_rat_fraction_rectPartGenSeries`, `EventuallyIsQuasiPolynomialOfPeriodAndDegree`,
  `rectPartCount_rational_and_eventuallyQuasiPolynomial`, `mk_sub_rectPartGenSeries_of_eq_pos`,
  `rational_and_eventuallyQuasiPolynomial_of_eq_pos`.
- Section 3 (lines 150–163): `dotWeight_barWeights_eq_barArea`, `rectPartNumPoly`,
  `rectPartGenSeries_eq_sum_evenParityVecs`, `coe_rectPartDenomPoly_mul_rectPartGenSeries`,
  `rectPartGenSeries_int_eq_mul_invOfUnit`, `rectPartGenSeries_rat_eq_div`.
- Section 4 (`\label{eq:quasi}`, lines 165–203): `lcmPeriod`, `expandedNumPoly`,
  `rectPartDenomPoly_mul_geom_prod`, `one_sub_X_pow_lcmPeriod_mul_rectPartGenSeries`,
  `rectPartGenSeries_rat_eq_expandedNumPoly_div`, `rectPartCount_eq_sum_mod_choose`,
  `tailWeightSum`, `rectPartCount_lower_bound`, `rectPartCount_upper_bound`,
  `exists_constituents_lcmPeriod_degree_eq`,
  `eventuallyIsQuasiPolynomialOfPeriodAndDegree_lcmPeriod`,
  `minEventualQuasiPeriod_rectPartCount_dvd_lcmPeriod`,
  `eventuallyIsQuasiPolynomialOfPeriodAndDegree_minPeriod`.
-/

@[expose] public section

open Combinatorics Finset Polynomial

namespace Papers.arxiv_2609_13305

/-! ### Generating Series, Denominator Product, and Parity-Slice Rationality -/

section GeneratingSeries

/-- Ordinary generating formal power series $\sum_{n \ge 0} f_k(n) X^n \in R\llbracket X \rrbracket$
counting feasible bar-length multisets tiling a `2 × n` rectangle with bar lengths at most `k`. -/
noncomputable def rectPartGenSeries (R : Type*) [Semiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n : ℕ ↦ (rectPartCount k n : R)

/-- Definitional unfolding of `Papers.arxiv_2609_13305.rectPartGenSeries`. -/
theorem rectPartGenSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    rectPartGenSeries R k = PowerSeries.mk fun n : ℕ ↦ (rectPartCount k n : R) := rfl

@[simp, grind =] theorem coeff_rectPartGenSeries (R : Type*) [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n (rectPartGenSeries R k) = (rectPartCount k n : R) := by
  simp [rectPartGenSeries_def]

@[simp] theorem constantCoeff_rectPartGenSeries (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.constantCoeff (rectPartGenSeries R k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rectPartGenSeries, rectPartCount_zero,
    Nat.cast_one]

/-- Mapping `rectPartGenSeries R k` along any semiring homomorphism yields
`rectPartGenSeries S k`. -/
theorem map_rectPartGenSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (rectPartGenSeries R k) = rectPartGenSeries S k := by
  ext n; rw [PowerSeries.coeff_map, coeff_rectPartGenSeries, coeff_rectPartGenSeries, map_natCast]

/-- Product denominator polynomial $\prod_{j=1}^k (1 - X^j) \in \mathbb{Z}[X]$. -/
noncomputable def rectPartDenomPoly (k : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Icc 1 k, (1 - Polynomial.X ^ j)

/-- Definitional unfolding of `Papers.arxiv_2609_13305.rectPartDenomPoly`. -/
theorem rectPartDenomPoly_def (k : ℕ) :
    rectPartDenomPoly k = ∏ j ∈ Finset.Icc 1 k, (1 - Polynomial.X ^ j) := rfl

/-- Identification of `rectPartDenomPoly k` with `weightDenomPoly (barWeights k)`. -/
theorem rectPartDenomPoly_eq_weightDenomPoly (k : ℕ) :
    rectPartDenomPoly k = weightDenomPoly (barWeights k) := by
  rw [rectPartDenomPoly_def, weightDenomPoly_def]; symm
  refine Finset.prod_bij (fun (i : Fin k) _ ↦ i.val + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i.val, Nat.succ_le_of_lt i.isLt⟩)
    (fun _ _ _ _ hEq ↦ Fin.ext (Nat.succ.inj hEq)) (fun j hj ↦ ?_)
    (fun i _ ↦ by rw [barWeights_apply])
  rcases Finset.mem_Icc.mp hj with ⟨hj₁, hjk⟩
  exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

/-- Coercing `rectPartDenomPoly k` into `PowerSeries ℤ` yields $\prod_{j=1}^k (1 - X^j)$. -/
theorem coe_rectPartDenomPoly (k : ℕ) : (rectPartDenomPoly k : PowerSeries ℤ) =
    ∏ j ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) := by
  rw [rectPartDenomPoly_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- The constant coefficient of `rectPartDenomPoly k` in `PowerSeries ℤ` is `1`. -/
theorem constantCoeff_coe_rectPartDenomPoly (k : ℕ) :
    PowerSeries.constantCoeff (rectPartDenomPoly k : PowerSeries ℤ) = 1 := by
  rw [rectPartDenomPoly_eq_weightDenomPoly]
  exact constantCoeff_coe_weightDenomPoly (barWeights_pos k)

@[simp] theorem rectPartDenomPoly_coeff_zero (k : ℕ) : (rectPartDenomPoly k).coeff 0 = 1 := by
  rw [← Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_coe_rectPartDenomPoly]

/-- The denominator polynomial `rectPartDenomPoly k` is nonzero for every `k`. -/
theorem rectPartDenomPoly_ne_zero (k : ℕ) : rectPartDenomPoly k ≠ 0 := by
  intro hzero; have h0 : (rectPartDenomPoly k).coeff 0 = 0 := by simp [hzero]
  exact one_ne_zero (rectPartDenomPoly_coeff_zero k ▸ h0)

/-- When coerced into `PowerSeries ℤ`, `rectPartDenomPoly k` is a unit. -/
theorem isUnit_coe_rectPartDenomPoly (k : ℕ) : IsUnit (rectPartDenomPoly k : PowerSeries ℤ) := by
  rw [rectPartDenomPoly_eq_weightDenomPoly]; exact isUnit_coe_weightDenomPoly (barWeights_pos k)

/-- Weighted dot product against `barWeights k` coincides with `barArea`. -/
theorem dotWeight_barWeights_eq_barArea {k : ℕ} (m : Fin k → ℕ) :
    dotWeight (barWeights k) m = barArea m := by
  rw [dotWeight_def, barArea_def]; exact Finset.sum_congr rfl fun i _ ↦ by rw [barWeights_apply]

/-- Explicit integer numerator polynomial
$P_k(X) = \sum_{\varepsilon \in E_k} X^{b_\varepsilon} A_{U_\varepsilon}(X) \in \mathbb{Z}[X]$. -/
noncomputable def rectPartNumPoly (k : ℕ) : Polynomial ℤ :=
  ∑ ε ∈ evenParityVecs k,
    Polynomial.X ^ parityHalfArea ε * upperSetNumerator (barWeights k) (paritySlice k ε)

/-- Definitional unfolding of `Papers.arxiv_2609_13305.rectPartNumPoly`. -/
theorem rectPartNumPoly_def (k : ℕ) : rectPartNumPoly k = ∑ ε ∈ evenParityVecs k,
    Polynomial.X ^ parityHalfArea ε * upperSetNumerator (barWeights k) (paritySlice k ε) := rfl

private lemma card_filter_vecParity_eq {k n : ℕ} {ε : Fin k → ℕ} (hε : ε ∈ evenParityVecs k) :
    #((feasibleVecsOfWidth k n).filter (fun m ↦ vecParity m = ε)) =
      if parityHalfArea ε ≤ n then
        Set.ncard {u ∈ paritySlice k ε | dotWeight (barWeights k) u = n - parityHalfArea ε}
      else 0 := by
  have hε_le : ∀ i, ε i ≤ 1 := (mem_evenParityVecs_iff.mp hε).1
  split_ifs with hbn
  · let φ : (Fin k → ℕ) → (Fin k → ℕ) := fun u ↦ ε + 2 • u
    have hinj : Function.Injective φ :=
      Function.LeftInverse.injective (g := vecHalf) (fun u ↦ vecHalf_add_two_smul (u := u) hε_le)
    have himg : φ '' {u ∈ paritySlice k ε | dotWeight (barWeights k) u = n - parityHalfArea ε} =
        (((feasibleVecsOfWidth k n).filter (fun m ↦ vecParity m = ε) : Finset (Fin k → ℕ)) :
          Set (Fin k → ℕ)) := by
      ext m; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        mem_feasibleVecsOfWidth_iff, mem_paritySlice_iff, dotWeight_barWeights_eq_barArea]
      refine ⟨fun ⟨u, ⟨hu_feas, hu_area⟩, hEq⟩ ↦ ?_, fun ⟨⟨hm_feas, hm_area⟩, hEq⟩ ↦ ?_⟩
      · subst hEq; refine ⟨⟨hu_feas, ?_⟩, vecParity_add_two_smul hε_le⟩
        rw [barArea_add_two_smul_eq_two_mul hε, hu_area, Nat.add_sub_of_le hbn]
      · subst hEq; refine ⟨vecHalf m, ⟨by rwa [← eq_vecParity_add_two_smul_vecHalf m], ?_⟩,
          (eq_vecParity_add_two_smul_vecHalf m).symm⟩
        have hdecomp : barArea m = 2 * (parityHalfArea (vecParity m) + barArea (vecHalf m)) := by
          conv_lhs => rw [eq_vecParity_add_two_smul_vecHalf m]
          exact barArea_add_two_smul_eq_two_mul hε (vecHalf m)
        omega
    rw [← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ hinj]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro m hm hpar; subst hpar
    have hm_area : barArea m = 2 * n := (mem_feasibleVecsOfWidth_iff.mp hm).2
    have hdecomp : barArea m = 2 * (parityHalfArea (vecParity m) + barArea (vecHalf m)) := by
      conv_lhs => rw [eq_vecParity_add_two_smul_vecHalf m]
      exact barArea_add_two_smul_eq_two_mul hε (vecHalf m)
    omega

/-- Parity-slice decomposition of the generating series in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem rectPartGenSeries_eq_sum_evenParityVecs (k : ℕ) :
    rectPartGenSeries ℤ k = ∑ ε ∈ evenParityVecs k,
      (PowerSeries.X : PowerSeries ℤ) ^ parityHalfArea ε *
        upperSetSeries (barWeights k) (paritySlice k ε) := by
  ext n; rw [coeff_rectPartGenSeries, rectPartCount_eq_card_feasibleVecsOfWidth, map_sum]
  have hpart : #(feasibleVecsOfWidth k n) =
      ∑ ε ∈ evenParityVecs k, #((feasibleVecsOfWidth k n).filter (fun m ↦ vecParity m = ε)) :=
    Finset.card_eq_sum_card_fiberwise fun m hm ↦
      vecParity_mem_evenParityVecs_of_mem_feasibleVecs (mem_feasibleVecsOfWidth_iff.mp hm).1
  rw [hpart, Nat.cast_sum]; refine Finset.sum_congr rfl fun ε hε ↦ ?_
  rw [card_filter_vecParity_eq hε, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> [rw [coeff_upperSetSeries]; rfl]

/-- Cleared-denominator rational generating-series identity in $\mathbb{Z}\llbracket X \rrbracket$:
$(\prod_{j=1}^k (1 - X^j)) \sum_{n \ge 0} f_k(n) X^n = P_k(X)$. -/
theorem coe_rectPartDenomPoly_mul_rectPartGenSeries (k : ℕ) :
    (rectPartDenomPoly k : PowerSeries ℤ) * rectPartGenSeries ℤ k =
      (rectPartNumPoly k : PowerSeries ℤ) := by
  rw [rectPartGenSeries_eq_sum_evenParityVecs, rectPartDenomPoly_eq_weightDenomPoly, Finset.mul_sum]
  conv_rhs => rw [rectPartNumPoly_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [← mul_assoc, mul_comm (weightDenomPoly (barWeights k) : PowerSeries ℤ), mul_assoc,
    coe_weightDenomPoly_mul_upperSetSeries (barWeights_pos k) (isUpperSet_paritySlice k ε)]; simp

/-- Unit-inverse rational generating-series identity in $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem rectPartGenSeries_int_eq_mul_invOfUnit (k : ℕ) :
    rectPartGenSeries ℤ k = (rectPartNumPoly k : PowerSeries ℤ) *
      PowerSeries.invOfUnit (rectPartDenomPoly k : PowerSeries ℤ) 1 := by
  have hunit : PowerSeries.constantCoeff (rectPartDenomPoly k : PowerSeries ℤ) = (1 : ℤˣ) := by simp
  calc rectPartGenSeries ℤ k = rectPartGenSeries ℤ k * ((rectPartDenomPoly k : PowerSeries ℤ) *
          PowerSeries.invOfUnit (rectPartDenomPoly k : PowerSeries ℤ) 1) := by
        rw [PowerSeries.mul_invOfUnit _ 1 hunit, mul_one]
    _ = ((rectPartDenomPoly k : PowerSeries ℤ) * rectPartGenSeries ℤ k) *
        PowerSeries.invOfUnit (rectPartDenomPoly k : PowerSeries ℤ) 1 := by ring
    _ = (rectPartNumPoly k : PowerSeries ℤ) *
        PowerSeries.invOfUnit (rectPartDenomPoly k : PowerSeries ℤ) 1 := by
          rw [coe_rectPartDenomPoly_mul_rectPartGenSeries]

/-- Cleared-denominator rational generating-series identity in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem coe_map_rectPartDenomPoly_mul_rectPartGenSeries_rat (k : ℕ) :
    ((rectPartDenomPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ) * rectPartGenSeries ℚ k =
      ((rectPartNumPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ) := by
  rw [← map_rectPartGenSeries (algebraMap ℤ ℚ) k, Polynomial.polynomial_map_coe,
    Polynomial.polynomial_map_coe, ← map_mul, coe_rectPartDenomPoly_mul_rectPartGenSeries]

/-- Fraction form of the rational generating series in $\mathbb{Q}\llbracket X \rrbracket$:
$\sum_{n \ge 0} f_k(n) X^n = P_k(X) / \prod_{j=1}^k (1 - X^j)$. -/
theorem rectPartGenSeries_rat_eq_div (k : ℕ) :
    rectPartGenSeries ℚ k = ((rectPartNumPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ) *
      ((rectPartDenomPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ)⁻¹ := by
  have hconst : PowerSeries.constantCoeff
      ((rectPartDenomPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_map, rectPartDenomPoly_coeff_zero, map_one]; exact one_ne_zero
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm,
    coe_map_rectPartDenomPoly_mul_rectPartGenSeries_rat]

/-- Existence of an integer numerator polynomial $P_k(X) \in \mathbb{Z}[X]$ expressing the
generating series of `rectPartCount k` over $\prod_{j=1}^k (1 - X^j)$ in both
$\mathbb{Z}\llbracket X \rrbracket$ and $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem exists_int_poly_rectPartGenSeries (k : ℕ) :
    ∃ P_k : Polynomial ℤ,
      (rectPartDenomPoly k : PowerSeries ℤ) * rectPartGenSeries ℤ k = (P_k : PowerSeries ℤ) ∧
      rectPartGenSeries ℚ k = (P_k.map (algebraMap ℤ ℚ) : PowerSeries ℚ) *
        ((rectPartDenomPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ)⁻¹ :=
  ⟨rectPartNumPoly k, coe_rectPartDenomPoly_mul_rectPartGenSeries k, rectPartGenSeries_rat_eq_div k⟩

/-- Over $\mathbb{Z}$, the formal power series `rectPartGenSeries ℤ k` is rational. -/
theorem isRational_rectPartGenSeries_int (k : ℕ) : (rectPartGenSeries ℤ k).IsRational :=
  PowerSeries.isRational_def.mpr ⟨rectPartNumPoly k, rectPartDenomPoly k, by simp,
    coe_rectPartDenomPoly_mul_rectPartGenSeries k⟩

/-- Over $\mathbb{Q}$, the formal power series `rectPartGenSeries ℚ k` is rational. -/
theorem isRational_rectPartGenSeries_rat (k : ℕ) : (rectPartGenSeries ℚ k).IsRational :=
  PowerSeries.isRational_def.mpr
    ⟨(rectPartNumPoly k).map (algebraMap ℤ ℚ), (rectPartDenomPoly k).map (algebraMap ℤ ℚ),
      by simp, coe_map_rectPartDenomPoly_mul_rectPartGenSeries_rat k⟩

/-! ### Reduced Denominator Divisibility -/

private lemma dvd_of_isRelPrime_mul_series {P Q A B : Polynomial ℤ} {F : PowerSeries ℤ}
    (hcop : IsRelPrime P Q) (hBF : (B : PowerSeries ℤ) * F = (A : PowerSeries ℤ))
    (hQF : (Q : PowerSeries ℤ) * F = (P : PowerSeries ℤ)) : Q ∣ B := by
  have hcross_ps : ((Q * A : Polynomial ℤ) : PowerSeries ℤ) =
      ((P * B : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hBF, ← mul_assoc,
      mul_comm (Q : PowerSeries ℤ) (B : PowerSeries ℤ), mul_assoc, hQF, mul_comm]
  rcases gcd_isUnit_iff_isRelPrime.mpr hcop.symm with ⟨u, hu⟩
  rcases dvd_gcd_mul_of_dvd_mul ⟨A, (Polynomial.coe_inj.mp hcross_ps).symm⟩ with ⟨c, hc⟩
  exact ⟨↑u⁻¹ * c, by
    calc B = ↑u⁻¹ * (↑u * B) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * (Q * c) := by rw [hu, hc]
      _ = Q * (↑u⁻¹ * c) := by ring⟩

private lemma dvd_of_isCoprime_mul_series {P Q A B : Polynomial ℚ} {F : PowerSeries ℚ}
    (hcop : IsCoprime P Q) (hBF : (B : PowerSeries ℚ) * F = (A : PowerSeries ℚ))
    (hQF : (Q : PowerSeries ℚ) * F = (P : PowerSeries ℚ)) : Q ∣ B := by
  have hcross_ps : ((Q * A : Polynomial ℚ) : PowerSeries ℚ) =
      ((P * B : Polynomial ℚ) : PowerSeries ℚ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hBF, ← mul_assoc,
      mul_comm (Q : PowerSeries ℚ) (B : PowerSeries ℚ), mul_assoc, hQF, mul_comm]
  exact hcop.symm.dvd_of_dvd_mul_left ⟨A, (Polynomial.coe_inj.mp hcross_ps).symm⟩

/-- Any polynomial $Q \in \mathbb{Z}[X]$ relatively prime to $P \in \mathbb{Z}[X]$ satisfying
$Q(X) \sum_{n \ge 0} f_k(n) X^n = P(X)$ divides $\prod_{j=1}^k (1 - X^j)$ in $\mathbb{Z}[X]$. -/
theorem dvd_rectPartDenomPoly_of_isRelPrime {k : ℕ} {P Q : Polynomial ℤ} (hcop : IsRelPrime P Q)
    (hPQ : (Q : PowerSeries ℤ) * rectPartGenSeries ℤ k = (P : PowerSeries ℤ)) :
    Q ∣ rectPartDenomPoly k :=
  dvd_of_isRelPrime_mul_series hcop (coe_rectPartDenomPoly_mul_rectPartGenSeries k) hPQ

/-- Any polynomial $Q \in \mathbb{Q}[X]$ coprime to $P \in \mathbb{Q}[X]$ satisfying
$Q(X) \sum_{n \ge 0} f_k(n) X^n = P(X)$ divides $\prod_{j=1}^k (1 - X^j)$ in $\mathbb{Q}[X]$. -/
theorem dvd_map_rectPartDenomPoly_of_isCoprime {k : ℕ} {P Q : Polynomial ℚ} (hcop : IsCoprime P Q)
    (hPQ : (Q : PowerSeries ℚ) * rectPartGenSeries ℚ k = (P : PowerSeries ℚ)) :
    Q ∣ (rectPartDenomPoly k).map (algebraMap ℤ ℚ) :=
  dvd_of_isCoprime_mul_series hcop (coe_map_rectPartDenomPoly_mul_rectPartGenSeries_rat k) hPQ

/-- Existence of a reduced fraction representation $P(X) / Q(X)$ over $\mathbb{Z}[X]$ with
`IsRelPrime P Q`, constant term `Q.coeff 0 = 1`, and `Q ∣ rectPartDenomPoly k`. -/
theorem exists_reduced_int_fraction_rectPartGenSeries (k : ℕ) :
    ∃ P Q : Polynomial ℤ, IsRelPrime P Q ∧ Q.coeff 0 = 1 ∧ Q ∣ rectPartDenomPoly k ∧
      (Q : PowerSeries ℤ) * rectPartGenSeries ℤ k = (P : PowerSeries ℤ) := by
  obtain ⟨P₀, Q₀, hnum, hden, hunit⟩ := extract_gcd (rectPartNumPoly k) (rectPartDenomPoly k)
  set g : Polynomial ℤ := gcd (rectPartNumPoly k) (rectPartDenomPoly k)
  have hg_ne : g ≠ 0 := fun hg ↦ rectPartDenomPoly_ne_zero k (by rw [hden, hg, zero_mul])
  have hP₀Q₀ : (Q₀ : PowerSeries ℤ) * rectPartGenSeries ℤ k = (P₀ : PowerSeries ℤ) := by
    apply mul_left_cancel₀ (Polynomial.coe_eq_zero_iff.not.mpr hg_ne)
    calc (g : PowerSeries ℤ) * ((Q₀ : PowerSeries ℤ) * rectPartGenSeries ℤ k)
        = (rectPartDenomPoly k : PowerSeries ℤ) * rectPartGenSeries ℤ k := by
          rw [hden, Polynomial.coe_mul, mul_assoc]
      _ = (g : PowerSeries ℤ) * (P₀ : PowerSeries ℤ) := by
          rw [coe_rectPartDenomPoly_mul_rectPartGenSeries, hnum, Polynomial.coe_mul]
  have hrel : IsRelPrime P₀ Q₀ := gcd_isUnit_iff_isRelPrime.mp hunit
  have hcoeff_prod : g.coeff 0 * Q₀.coeff 0 = 1 := by
    have h0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hden
    rwa [rectPartDenomPoly_coeff_zero, Polynomial.mul_coeff_zero, eq_comm] at h0
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hcoeff_prod with ⟨_, hQ₀⟩ | ⟨_, hQ₀⟩
  · exact ⟨P₀, Q₀, hrel, hQ₀, ⟨g, by rw [hden, mul_comm]⟩, hP₀Q₀⟩
  · exact ⟨-P₀, -Q₀, hrel.neg_neg, by simp [hQ₀], ⟨-g, by rw [hden]; ring⟩,
      by rw [Polynomial.coe_neg, Polynomial.coe_neg, neg_mul, hP₀Q₀]⟩

/-- Existence of a reduced fraction representation $P(X) / Q(X)$ over $\mathbb{Q}[X]$ with
`IsCoprime P Q`, constant term `Q.coeff 0 = 1`, and
`Q ∣ (rectPartDenomPoly k).map (algebraMap ℤ ℚ)`. -/
theorem exists_reduced_rat_fraction_rectPartGenSeries (k : ℕ) :
    ∃ P Q : Polynomial ℚ, IsCoprime P Q ∧ Q.coeff 0 = 1 ∧
      Q ∣ (rectPartDenomPoly k).map (algebraMap ℤ ℚ) ∧
      (Q : PowerSeries ℚ) * rectPartGenSeries ℚ k = (P : PowerSeries ℚ) := by
  classical
  set N₀ : Polynomial ℚ := (rectPartNumPoly k).map (algebraMap ℤ ℚ)
  set D₀ : Polynomial ℚ := (rectPartDenomPoly k).map (algebraMap ℤ ℚ)
  have hD₀_coeff : D₀.coeff 0 = 1 := by simp [D₀]
  have hD₀_ne : D₀ ≠ 0 := fun h ↦ by simp [h] at hD₀_coeff
  obtain ⟨⟨P₁, hN₀⟩, ⟨Q₁, hD₀⟩⟩ := EuclideanDomain.gcd_dvd N₀ D₀
  set g : Polynomial ℚ := EuclideanDomain.gcd N₀ D₀
  have hg_ne : g ≠ 0 := fun hg ↦ hD₀_ne (by rw [hD₀, hg, zero_mul])
  have hAB : EuclideanDomain.gcdA N₀ D₀ * P₁ + EuclideanDomain.gcdB N₀ D₀ * Q₁ = 1 := by
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA N₀ D₀ * P₁ + EuclideanDomain.gcdB N₀ D₀ * Q₁)
        = (g * P₁) * EuclideanDomain.gcdA N₀ D₀ + (g * Q₁) * EuclideanDomain.gcdB N₀ D₀ := by ring
      _ = g * 1 := by rw [← hN₀, ← hD₀, mul_one, ← EuclideanDomain.gcd_eq_gcd_ab N₀ D₀]
  have hP₁Q₁ : (Q₁ : PowerSeries ℚ) * rectPartGenSeries ℚ k = (P₁ : PowerSeries ℚ) := by
    apply mul_left_cancel₀ (Polynomial.coe_eq_zero_iff.not.mpr hg_ne)
    calc (g : PowerSeries ℚ) * ((Q₁ : PowerSeries ℚ) * rectPartGenSeries ℚ k)
        = (D₀ : PowerSeries ℚ) * rectPartGenSeries ℚ k := by rw [hD₀, Polynomial.coe_mul, mul_assoc]
      _ = (N₀ : PowerSeries ℚ) := coe_map_rectPartDenomPoly_mul_rectPartGenSeries_rat k
      _ = (g : PowerSeries ℚ) * (P₁ : PowerSeries ℚ) := by rw [hN₀, Polynomial.coe_mul]
  have hc_prod : g.coeff 0 * Q₁.coeff 0 = 1 := by
    have h0 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hD₀
    rwa [hD₀_coeff, Polynomial.mul_coeff_zero, eq_comm] at h0
  set c : ℚ := Q₁.coeff 0; have hc_ne : c ≠ 0 := right_ne_zero_of_mul_eq_one hc_prod
  refine ⟨Polynomial.C c⁻¹ * P₁, Polynomial.C c⁻¹ * Q₁,
    ⟨EuclideanDomain.gcdA N₀ D₀ * Polynomial.C c, EuclideanDomain.gcdB N₀ D₀ * Polynomial.C c, ?_⟩,
    by rw [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero]; exact inv_mul_cancel₀ hc_ne,
    ⟨Polynomial.C c * g, ?_⟩, by rw [Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc, hP₁Q₁]⟩
  · calc EuclideanDomain.gcdA N₀ D₀ * Polynomial.C c * (Polynomial.C c⁻¹ * P₁) +
          EuclideanDomain.gcdB N₀ D₀ * Polynomial.C c * (Polynomial.C c⁻¹ * Q₁)
      = (Polynomial.C c * Polynomial.C c⁻¹) *
          (EuclideanDomain.gcdA N₀ D₀ * P₁ + EuclideanDomain.gcdB N₀ D₀ * Q₁) := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one, hAB, mul_one]
  · calc D₀ = (Polynomial.C c * Polynomial.C c⁻¹) * (g * Q₁) := by
          rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul, ← hD₀]
      _ = Polynomial.C c⁻¹ * Q₁ * (Polynomial.C c * g) := by ring

end GeneratingSeries

/-! ### LCM Period, Expanded Numerator $B_k(X)$, and Binomial Formula -/

section ExpandedNumeratorAndBinomial

/-- Least common multiple $L = \mathrm{lcm}(1, \dots, k)$ of the positive bar lengths up to `k`
(equal to `1` when `k = 0`). -/
def lcmPeriod (k : ℕ) : ℕ := (Finset.Icc 1 k).lcm id

/-- Definitional unfolding of `Papers.arxiv_2609_13305.lcmPeriod`. -/
theorem lcmPeriod_def (k : ℕ) : lcmPeriod k = (Finset.Icc 1 k).lcm id := rfl

/-- Every integer `j` with `1 ≤ j ≤ k` divides `lcmPeriod k`. -/
theorem dvd_lcmPeriod {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) : j ∣ lcmPeriod k :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)

/-- The period `lcmPeriod k` is strictly positive for every `k : ℕ`. -/
theorem lcmPeriod_pos (k : ℕ) : 0 < lcmPeriod k := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [lcmPeriod_def, Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨j, hj, hj0⟩; change j = 0 at hj0; have := (Finset.mem_Icc.mp hj).1; omega

@[simp] theorem lcmPeriod_zero : lcmPeriod 0 = 1 := rfl
@[simp] theorem lcmPeriod_one : lcmPeriod 1 = 1 := by rw [lcmPeriod_def]; decide

/-- Expanded integer numerator polynomial
$B_k(X) = P_k(X) \prod_{j=1}^k \sum_{t=0}^{L/j - 1} X^{t j} \in \mathbb{Z}[X]$. -/
noncomputable def expandedNumPoly (k : ℕ) : Polynomial ℤ :=
  rectPartNumPoly k *
    ∏ j ∈ Finset.Icc 1 k, ∑ t ∈ Finset.range (lcmPeriod k / j), Polynomial.X ^ (t * j)

/-- Definitional unfolding of `Papers.arxiv_2609_13305.expandedNumPoly`. -/
theorem expandedNumPoly_def (k : ℕ) : expandedNumPoly k = rectPartNumPoly k *
    ∏ j ∈ Finset.Icc 1 k, ∑ t ∈ Finset.range (lcmPeriod k / j), Polynomial.X ^ (t * j) := rfl

private lemma one_sub_mul_geom_sum {R : Type*} [CommRing R] (y : R) (m : ℕ) :
    (1 - y) * ∑ t ∈ Finset.range m, y ^ t = 1 - y ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Multiplying $\prod_{j=1}^k (1 - X^j)$ by $\prod_{j=1}^k \sum_{t=0}^{L/j - 1} X^{t j}$ yields
$(1 - X^L)^k$ in $\mathbb{Z}[X]$. -/
theorem rectPartDenomPoly_mul_geom_prod (k : ℕ) :
    rectPartDenomPoly k * (∏ j ∈ Finset.Icc 1 k,
      ∑ t ∈ Finset.range (lcmPeriod k / j), (Polynomial.X : Polynomial ℤ) ^ (t * j)) =
      (1 - Polynomial.X ^ lcmPeriod k) ^ k := by
  rw [rectPartDenomPoly_def, ← Finset.prod_mul_distrib]
  calc ∏ j ∈ Finset.Icc 1 k, ((1 - (Polynomial.X : Polynomial ℤ) ^ j) *
        ∑ t ∈ Finset.range (lcmPeriod k / j), (Polynomial.X : Polynomial ℤ) ^ (t * j))
      = ∏ _j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : Polynomial ℤ) ^ lcmPeriod k) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_; rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
        have hpow : ∑ t ∈ Finset.range (lcmPeriod k / j), (Polynomial.X : Polynomial ℤ) ^ (t * j) =
            ∑ t ∈ Finset.range (lcmPeriod k / j), ((Polynomial.X : Polynomial ℤ) ^ j) ^ t :=
          Finset.sum_congr rfl fun t _ ↦ by rw [← pow_mul, mul_comm]
        rw [hpow, one_sub_mul_geom_sum, ← pow_mul, mul_comm,
          Nat.div_mul_cancel (dvd_lcmPeriod hj1 hjk)]
    _ = (1 - Polynomial.X ^ lcmPeriod k) ^ k := by
        rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- Common-denominator identity $(1 - X^L)^k \sum_{n \ge 0} f_k(n) X^n = B_k(X)$ in
$\mathbb{Z}\llbracket X \rrbracket$. -/
theorem one_sub_X_pow_lcmPeriod_mul_rectPartGenSeries (k : ℕ) :
    (((1 - Polynomial.X ^ lcmPeriod k) ^ k : Polynomial ℤ) : PowerSeries ℤ) *
        rectPartGenSeries ℤ k = (expandedNumPoly k : PowerSeries ℤ) := by
  rw [← rectPartDenomPoly_mul_geom_prod k, Polynomial.coe_mul,
    mul_comm (rectPartDenomPoly k : PowerSeries ℤ), mul_assoc,
    coe_rectPartDenomPoly_mul_rectPartGenSeries, mul_comm, ← Polynomial.coe_mul,
    ← expandedNumPoly_def]

/-- Expanded fraction representation $\sum_{n \ge 0} f_k(n) X^n = B_k(X) / (1 - X^L)^k$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem rectPartGenSeries_rat_eq_expandedNumPoly_div (k : ℕ) :
    rectPartGenSeries ℚ k = ((expandedNumPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ) *
      (((1 - Polynomial.X ^ lcmPeriod k) ^ k : Polynomial ℚ) : PowerSeries ℚ)⁻¹ := by
  have hmap : (((1 - Polynomial.X ^ lcmPeriod k) ^ k : Polynomial ℤ).map (algebraMap ℤ ℚ)) =
      ((1 - Polynomial.X ^ lcmPeriod k) ^ k : Polynomial ℚ) := by simp
  have hconst : PowerSeries.constantCoeff
      (((1 - Polynomial.X ^ lcmPeriod k) ^ k : Polynomial ℚ) : PowerSeries ℚ) ≠ 0 := by
    rw [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, map_pow, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (lcmPeriod_pos k).ne', sub_zero, one_pow]; exact one_ne_zero
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, ← hmap, ← map_rectPartGenSeries (algebraMap ℤ ℚ) k,
    Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul, mul_comm,
    one_sub_X_pow_lcmPeriod_mul_rectPartGenSeries]

private def negBinomSeries (L r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦ if L ∣ m then (Nat.choose (m / L + r) r : ℤ) else 0

private lemma one_sub_X_pow_mul_negBinomSeries_zero {L : ℕ} (hL : 0 < L) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ L) * negBinomSeries L 0 = 1 := by
  ext m; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [negBinomSeries, PowerSeries.coeff_mk, add_zero, Nat.choose_zero_right, Nat.cast_one]
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [show ¬ L ≤ 0 by omega]
  · simp only [hm.ne', ↓reduceIte]; by_cases hdvd : L ∣ m
    · simp [hdvd, Nat.le_of_dvd hm hdvd, Nat.dvd_sub hdvd dvd_rfl]
    · simp only [hdvd, ↓reduceIte, zero_sub, neg_eq_zero, ite_eq_right_iff]; exact fun hle hs ↦
        absurd (by simpa [Nat.sub_add_cancel hle] using dvd_add hs dvd_rfl) hdvd

private lemma one_sub_X_pow_mul_negBinomSeries_succ {L : ℕ} (hL : 0 < L) (r : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ L) * negBinomSeries L (r + 1) = negBinomSeries L r := by
  ext m; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [negBinomSeries, PowerSeries.coeff_mk]
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [show ¬ L ≤ 0 by omega]
  · by_cases hdvd : L ∣ m
    · have hle : L ≤ m := Nat.le_of_dvd hm hdvd
      simp only [hdvd, ↓reduceIte, hle, Nat.dvd_sub hdvd dvd_rfl]
      have hq : m / L = (m - L) / L + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hle, Nat.add_div_right _ hL]
      rw [show Nat.choose (m / L + (r + 1)) (r + 1) =
          Nat.choose (m / L + r) r + Nat.choose ((m - L) / L + (r + 1)) (r + 1) by
        rw [hq, show (m - L) / L + 1 + (r + 1) = ((m - L) / L + r + 1) + 1 by omega,
          show (m - L) / L + 1 + r = (m - L) / L + r + 1 by omega,
          show (m - L) / L + (r + 1) = (m - L) / L + r + 1 by omega, Nat.choose_succ_succ],
        Nat.cast_add, add_sub_cancel_right]
    · simp only [hdvd, ↓reduceIte, zero_sub, neg_eq_zero, ite_eq_right_iff]; exact fun hle hs ↦
        absurd (by simpa [Nat.sub_add_cancel hle] using dvd_add hs dvd_rfl) hdvd

private lemma one_sub_X_pow_pow_mul_negBinomSeries {L : ℕ} (hL : 0 < L) (r : ℕ) :
    ((1 - (PowerSeries.X : PowerSeries ℤ) ^ L) ^ (r + 1)) * negBinomSeries L r = 1 := by
  induction r with
  | zero => simpa [pow_one] using one_sub_X_pow_mul_negBinomSeries_zero hL
  | succ r ih => rw [pow_succ, mul_assoc, one_sub_X_pow_mul_negBinomSeries_succ hL r, ih]

/-- Explicit binomial coefficient formula for $f_k(n)$ when $n \ge D \ge \deg B_k$ and $k \ge 1$:
$f_k(n) = \sum_{0 \le a \le D,\; a \equiv n \pmod L} \beta_a \binom{(n - a)/L + k - 1}{k - 1}$. -/
theorem rectPartCount_eq_sum_mod_choose {k D n : ℕ} (hk : 1 ≤ k)
    (hD : (expandedNumPoly k).natDegree ≤ D) (hn : D ≤ n) :
    (rectPartCount k n : ℤ) = ∑ a ∈ (Finset.Icc 0 D).filter (fun a ↦ a ≡ n [MOD lcmPeriod k]),
      (expandedNumPoly k).coeff a *
        (Nat.choose ((n - a) / lcmPeriod k + (k - 1)) (k - 1) : ℤ) := by
  set L : ℕ := lcmPeriod k
  have hpow : (((1 - Polynomial.X ^ L) ^ k : Polynomial ℤ) : PowerSeries ℤ) *
      negBinomSeries L (k - 1) = 1 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    simpa [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X] using
      one_sub_X_pow_pow_mul_negBinomSeries (lcmPeriod_pos k) (k - 1)
  have hgen : rectPartGenSeries ℤ k =
      (expandedNumPoly k : PowerSeries ℤ) * negBinomSeries L (k - 1) := by
    calc rectPartGenSeries ℤ k = rectPartGenSeries ℤ k *
          ((((1 - Polynomial.X ^ L) ^ k : Polynomial ℤ) : PowerSeries ℤ) *
            negBinomSeries L (k - 1)) := by rw [hpow, mul_one]
      _ = ((((1 - Polynomial.X ^ L) ^ k : Polynomial ℤ) : PowerSeries ℤ) *
            rectPartGenSeries ℤ k) * negBinomSeries L (k - 1) := by ring
      _ = (expandedNumPoly k : PowerSeries ℤ) * negBinomSeries L (k - 1) := by
          rw [one_sub_X_pow_lcmPeriod_mul_rectPartGenSeries]
  have hcoeff := congrArg (PowerSeries.coeff n) hgen
  rw [coeff_rectPartGenSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (expandedNumPoly k : PowerSeries ℤ) *
      PowerSeries.coeff j (negBinomSeries L (k - 1)))] at hcoeff
  rw [hcoeff]
  have hsub_range : Finset.Icc 0 D ⊆ Finset.range (n + 1) := fun a ha ↦
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp ha).2; omega)
  rw [← Finset.sum_subset hsub_range]
  · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    have han : a ≤ n := ((Finset.mem_Icc.mp ha).2).trans hn
    rw [Polynomial.coeff_coe]; simp only [negBinomSeries, PowerSeries.coeff_mk, mul_ite, mul_zero]
    exact if_congr (Nat.modEq_iff_dvd' han).symm rfl rfl
  · intro a _ hnotMem
    have hgt : D < a := by
      by_contra hle; exact hnotMem (Finset.mem_Icc.mpr ⟨Nat.zero_le a, Nat.le_of_not_lt hle⟩)
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (hD.trans_lt hgt), zero_mul]

end ExpandedNumeratorAndBinomial

/-! ### Elementary Counting Bounds -/

section ElementaryBounds

/-- Sum of bar lengths $W = \sum_{j=2}^k j$ above length `1` (equal to `0` when `k ≤ 1`). -/
def tailWeightSum (k : ℕ) : ℕ := ∑ j ∈ Finset.Icc 2 k, j

/-- Definitional unfolding of `Papers.arxiv_2609_13305.tailWeightSum`. -/
theorem tailWeightSum_def (k : ℕ) : tailWeightSum k = ∑ j ∈ Finset.Icc 2 k, j := rfl

/-- For `k ≥ 2`, `tailWeightSum k` is strictly positive. -/
theorem tailWeightSum_pos {k : ℕ} (hk : 2 ≤ k) : 0 < tailWeightSum k := by
  have hle : 2 ≤ tailWeightSum k := by
    rw [tailWeightSum_def]
    exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le j) (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
  omega

private lemma barArea_cons {r : ℕ} (a₀ : ℕ) (a : Fin r → ℕ) :
    barArea (Fin.cons a₀ a) = a₀ + ∑ i : Fin r, (i.val + 2) * a i := by
  rw [barArea_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, Nat.zero_add, Nat.one_mul]
  exact congrArg (a₀ + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.cons_succ, Fin.val_succ])

private lemma sum_fin_add_two_eq_tailWeightSum (r : ℕ) :
    (∑ i : Fin r, (i.val + 2)) = tailWeightSum (r + 1) := by
  rw [tailWeightSum_def]
  refine Finset.sum_bij (fun (i : Fin r) _ ↦ i.val + 2)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩)
    (fun _ _ _ _ hEq ↦ Fin.ext (by omega)) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  rcases Finset.mem_Icc.mp hj with ⟨hj2, hjr⟩
  exact ⟨⟨j - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

/-- Elementary lower bound $(\lfloor n / W \rfloor + 1)^{k-1} \le f_k(n)$ for `k ≥ 2`. -/
theorem rectPartCount_lower_bound {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (n / tailWeightSum k + 1) ^ (k - 1) ≤ rectPartCount k n := by
  set r : ℕ := k - 1; have hrk : r + 1 = k := by omega
  rw [← hrk, rectPartCount_eq_card_feasibleVecsOfWidth]
  set B : ℕ := n / tailWeightSum (r + 1)
  let Box : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r ↦ Finset.Iic B
  let embed : (Fin r → ℕ) → (Fin (r + 1) → ℕ) :=
    fun a ↦ 2 • Fin.cons (n - ∑ i : Fin r, (i.val + 2) * a i) a
  have hcard_box : #Box = (B + 1) ^ r := by simp [Box, Fintype.card_piFinset, Nat.card_Iic]
  rw [← hcard_box]
  refine Finset.card_le_card_of_injOn embed (fun a ha ↦ ?_) (fun a₁ _ a₂ _ hEq ↦ ?_)
  · have ha_le : ∀ i : Fin r, a i ≤ B := fun i ↦
      Finset.mem_Iic.mp ((Fintype.mem_piFinset.mp (Finset.mem_coe.mp ha)) i)
    have hsum_le : (∑ i : Fin r, (i.val + 2) * a i) ≤ n := by
      calc ∑ i : Fin r, (i.val + 2) * a i ≤ ∑ i : Fin r, (i.val + 2) * B :=
            Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (i.val + 2) (ha_le i)
        _ = tailWeightSum (r + 1) * B := by rw [← Finset.sum_mul, sum_fin_add_two_eq_tailWeightSum]
        _ ≤ n := Nat.mul_div_le n (tailWeightSum (r + 1))
    rw [Finset.mem_coe, mem_feasibleVecsOfWidth_iff]
    refine ⟨two_smul_mem_feasibleVecs (r + 1) _, ?_⟩
    dsimp only [embed]; rw [barArea_smul, barArea_cons, Nat.sub_add_cancel hsum_le]
  · ext i; have hi : embed a₁ i.succ = embed a₂ i.succ := congrFun hEq i.succ
    change 2 * a₁ i = 2 * a₂ i at hi; omega

/-- Elementary upper bound $f_k(n) \le (2n + 1)^{k-1}$ for `k ≥ 1`. -/
theorem rectPartCount_upper_bound {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    rectPartCount k n ≤ (2 * n + 1) ^ (k - 1) := by
  set r : ℕ := k - 1; have hrk : r + 1 = k := by omega
  rw [← hrk, rectPartCount_eq_card_feasibleVecsOfWidth]
  let UpperBox : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r ↦ Finset.Iic (2 * n)
  have hcard_box : #UpperBox = (2 * n + 1) ^ r := by
    simp [UpperBox, Fintype.card_piFinset, Nat.card_Iic]
  rw [← hcard_box]
  refine Finset.card_le_card_of_injOn Fin.tail (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ hEq ↦ ?_)
  · have harea : barArea m = 2 * n := (mem_feasibleVecsOfWidth_iff.mp (Finset.mem_coe.mp hm)).2
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i; rw [Finset.mem_Iic]; change m i.succ ≤ 2 * n
    have hterm : (i.succ.val + 1) * m i.succ ≤ barArea m := by
      rw [barArea_def]; exact Finset.single_le_sum (f := fun j : Fin (r + 1) ↦ (j.val + 1) * m j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i.succ)
    calc m i.succ = 1 * m i.succ := (Nat.one_mul _).symm
      _ ≤ (i.succ.val + 1) * m i.succ := Nat.mul_le_mul_right _ (Nat.succ_pos _)
      _ ≤ 2 * n := hterm.trans_eq harea
  · have harea₁ : barArea m₁ = 2 * n := (mem_feasibleVecsOfWidth_iff.mp (Finset.mem_coe.mp hm₁)).2
    have harea₂ : barArea m₂ = 2 * n := (mem_feasibleVecsOfWidth_iff.mp (Finset.mem_coe.mp hm₂)).2
    rw [← Fin.cons_self_tail m₁, barArea_cons] at harea₁
    rw [← Fin.cons_self_tail m₂, barArea_cons, ← hEq] at harea₂
    rw [← Fin.cons_self_tail m₁, ← Fin.cons_self_tail m₂, show m₁ 0 = m₂ 0 by omega, hEq]

end ElementaryBounds

/-! ### Exact Quasipolynomial Degree, Quasiperiod Divisibility, and Main Theorem -/

section ExactDegreeAndMainTheorem

/-- A sequence `f : ℕ → R` is *eventually a quasipolynomial of period `T` and degree `d`* if
`0 < T` and there exist an onset threshold `N : ℕ` and constituent polynomials
`P : Fin T → Polynomial R` whose maximum `Polynomial.degree` across all residue classes modulo `T`
equals `d`, with `f n = (P (n % T)).eval (n : R)` for every `n ≥ N`. -/
def EventuallyIsQuasiPolynomialOfPeriodAndDegree (R : Type*) [Semiring R]
    (T : ℕ) (d : WithBot ℕ) (f : ℕ → R) : Prop :=
  ∃ hT : 0 < T, ∃ N : ℕ, ∃ P : Fin T → Polynomial R,
    (Finset.univ : Finset (Fin T)).sup (fun r ↦ (P r).degree) = d ∧
    ∀ n : ℕ, N ≤ n → f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R)

/-- Unfolding characterization of `EventuallyIsQuasiPolynomialOfPeriodAndDegree`. -/
theorem eventuallyIsQuasiPolynomialOfPeriodAndDegree_def {R : Type*} [Semiring R]
    {T : ℕ} {d : WithBot ℕ} {f : ℕ → R} :
    EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f ↔
      ∃ hT : 0 < T, ∃ N : ℕ, ∃ P : Fin T → Polynomial R,
        (Finset.univ : Finset (Fin T)).sup (fun r ↦ (P r).degree) = d ∧
        ∀ n : ℕ, N ≤ n → f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R) := Iff.rfl

/-- Positivity of the period `T` in `EventuallyIsQuasiPolynomialOfPeriodAndDegree`. -/
theorem EventuallyIsQuasiPolynomialOfPeriodAndDegree.pos {R : Type*} [Semiring R]
    {T : ℕ} {d : WithBot ℕ} {f : ℕ → R}
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f) : 0 < T := hf.1

/-- Forgetting the degree recovers `EventuallyIsQuasiPolynomialOfPeriod R T f`. -/
theorem EventuallyIsQuasiPolynomialOfPeriodAndDegree.eventuallyIsQuasiPolynomialOfPeriod
    {R : Type*} [Semiring R] {T : ℕ} {d : WithBot ℕ} {f : ℕ → R}
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f) :
    EventuallyIsQuasiPolynomialOfPeriod R T f :=
  let ⟨hT, N, P, _, hP⟩ := hf; (eventuallyIsQuasiPolynomialOfPeriod_def R).mpr ⟨hT, N, P, hP⟩

/-- Forgetting both period and degree recovers `EventuallyIsQuasiPolynomial R f`. -/
theorem EventuallyIsQuasiPolynomialOfPeriodAndDegree.eventuallyIsQuasiPolynomial
    {R : Type*} [Semiring R] {T : ℕ} {d : WithBot ℕ} {f : ℕ → R}
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f) :
    EventuallyIsQuasiPolynomial R f :=
  hf.eventuallyIsQuasiPolynomialOfPeriod.eventuallyIsQuasiPolynomial

/-- Eventual agreement preserves `EventuallyIsQuasiPolynomialOfPeriodAndDegree`. -/
theorem EventuallyIsQuasiPolynomialOfPeriodAndDegree.congr_eventually
    {R : Type*} [Semiring R] {T M : ℕ} {d : WithBot ℕ} {f g : ℕ → R}
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f)
    (hfg : ∀ n : ℕ, M ≤ n → f n = g n) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d g := by
  rcases hf with ⟨hT, N, P, hdeg, hP⟩
  exact ⟨hT, max N M, P, hdeg, fun n hn ↦ by
    rw [← hfg n (le_of_max_le_right hn), hP n (le_of_max_le_left hn)]⟩

/-- Over a characteristic-zero integral domain, if `f` has eventual quasipolynomial period `T'`
with degree `d` and also has a divisor period `T ∣ T'`, then `f` has degree `d` at period `T`. -/
theorem EventuallyIsQuasiPolynomialOfPeriodAndDegree.of_dvd_period
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {T T' : ℕ} {d : WithBot ℕ} {f : ℕ → R}
    (hf' : EventuallyIsQuasiPolynomialOfPeriodAndDegree R T' d f)
    (hf : EventuallyIsQuasiPolynomialOfPeriod R T f) (hdvd : T ∣ T') :
    EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f := by
  rcases hf' with ⟨hT', N', P', hdeg', hP'⟩
  rcases (eventuallyIsQuasiPolynomialOfPeriod_def R).mp hf with ⟨hT, N, P, hP⟩
  have hEq : (fun r : Fin T' ↦ P ⟨r.val % T, Nat.mod_lt _ hT⟩) = P' :=
    EventuallyIsQuasiPolynomialOfPeriod.unique_constituents hT'
      (fun r : Fin T' ↦ P ⟨r.val % T, Nat.mod_lt _ hT⟩) P'
      (fun n hn ↦ by simpa [Nat.mod_mod_of_dvd n hdvd] using hP n hn) hP'
  refine ⟨hT, N, P, ?_, hP⟩; rw [← hdeg']; apply le_antisymm
  · refine Finset.sup_le fun s _ ↦ ?_
    let r : Fin T' := ⟨s.val, lt_of_lt_of_le s.isLt (Nat.le_of_dvd hT' hdvd)⟩
    have hPs : P s = P' r := by simpa [r, Nat.mod_eq_of_lt s.isLt] using congrFun hEq r
    rw [hPs]; exact Finset.le_sup (f := fun x : Fin T' ↦ (P' x).degree) (Finset.mem_univ r)
  · refine Finset.sup_le fun r _ ↦ ?_; rw [← congrFun hEq r]
    exact Finset.le_sup (f := fun s : Fin T ↦ (P s).degree)
      (Finset.mem_univ (⟨r.val % T, Nat.mod_lt _ hT⟩ : Fin T))

private noncomputable def binomPoly (m : ℕ) : Polynomial ℚ :=
  Polynomial.C ((m.factorial : ℚ)⁻¹) *
    (descPochhammer ℚ m).comp (Polynomial.X + Polynomial.C (m : ℚ))

private lemma eval_binomPoly (m h : ℕ) :
    (binomPoly m).eval (h : ℚ) = (Nat.choose (h + m) m : ℚ) := by
  rw [binomPoly, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]

private lemma natDegree_binomPoly_le (m : ℕ) : (binomPoly m).natDegree ≤ m := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hlin : (Polynomial.X + Polynomial.C (m : ℚ)).natDegree ≤ 1 := by
    simpa using (Polynomial.natDegree_add_C (p := (Polynomial.X : Polynomial ℚ)) (a := (m : ℚ))).le
  calc ((descPochhammer ℚ m).comp (Polynomial.X + Polynomial.C (m : ℚ))).natDegree
      ≤ (descPochhammer ℚ m).natDegree * (Polynomial.X + Polynomial.C (m : ℚ)).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ m * 1 := by rw [descPochhammer_natDegree]; exact Nat.mul_le_mul_left m hlin
    _ = m := Nat.mul_one m

private lemma exists_constituents_lcmPeriod_degree_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ (N : ℕ) (P : Fin (lcmPeriod k) → Polynomial ℚ),
      (∀ r : Fin (lcmPeriod k), (P r).degree ≤ ((k - 1 : ℕ) : WithBot ℕ)) ∧
      ∀ n : ℕ, N ≤ n → (rectPartCount k n : ℚ) =
        (P ⟨n % lcmPeriod k, Nat.mod_lt n (lcmPeriod_pos k)⟩).eval (n : ℚ) := by
  set L : ℕ := lcmPeriod k; have hL : 0 < L := lcmPeriod_pos k
  set D : ℕ := (expandedNumPoly k).natDegree
  let termPoly : ℕ → Polynomial ℚ := fun a ↦
    Polynomial.C ((expandedNumPoly k).coeff a : ℚ) *
      (binomPoly (k - 1)).comp (Polynomial.C ((L : ℚ)⁻¹) * (Polynomial.X - Polynomial.C (a : ℚ)))
  let P : Fin L → Polynomial ℚ := fun r ↦
    ∑ a ∈ (Finset.Icc 0 D).filter (fun a ↦ a % L = r.val), termPoly a
  refine ⟨D, P, fun r ↦ Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr ?_), fun n hn ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have hlin :
        (Polynomial.C ((L : ℚ)⁻¹) * (Polynomial.X - Polynomial.C (a : ℚ))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_; rw [Polynomial.natDegree_X_sub_C]
    calc ((binomPoly (k - 1)).comp
          (Polynomial.C ((L : ℚ)⁻¹) * (Polynomial.X - Polynomial.C (a : ℚ)))).natDegree
        ≤ (binomPoly (k - 1)).natDegree *
            (Polynomial.C ((L : ℚ)⁻¹) * (Polynomial.X - Polynomial.C (a : ℚ))).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ (k - 1) * 1 := Nat.mul_le_mul (natDegree_binomPoly_le (k - 1)) hlin
      _ = k - 1 := Nat.mul_one (k - 1)
  · have hint := congrArg (Int.cast (R := ℚ)) (rectPartCount_eq_sum_mod_choose hk le_rfl hn)
    rw [Int.cast_natCast, Int.cast_sum] at hint; rw [hint]; dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum,
      show (Finset.Icc 0 D).filter (fun a ↦ a ≡ n [MOD L]) =
        (Finset.Icc 0 D).filter (fun a ↦ a % L = n % L) from rfl]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Polynomial.coe_evalRingHom]; rcases Finset.mem_filter.mp ha with ⟨haIcc, hmod⟩
    have han : a ≤ n := (Finset.mem_Icc.mp haIcc).2.trans hn
    have hquot : (Polynomial.C ((L : ℚ)⁻¹) * (Polynomial.X - Polynomial.C (a : ℚ))).eval (n : ℚ) =
        (((n - a) / L : ℕ) : ℚ) := by
      have hmul : (((n - a) / L : ℕ) : ℚ) * (L : ℚ) = (n : ℚ) - (a : ℚ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel ((Nat.modEq_iff_dvd' han).mp hmod), Nat.cast_sub han]
      simp only [eval_mul, eval_C, eval_sub, eval_X, ← hmul]
      field_simp [Nat.cast_ne_zero.mpr hL.ne']
    simp only [termPoly, eval_mul, eval_C, eval_comp, hquot, eval_binomPoly, Int.cast_mul,
      Int.cast_natCast, L]

private lemma eval_le_sum_abs_coeff_mul_pow {p : Polynomial ℚ} {m : ℕ} (hm : p.natDegree ≤ m)
    {x : ℚ} (hx : 1 ≤ x) :
    p.eval x ≤ (∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j|) * x ^ m := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (le_abs_self _).trans
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_))
  rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hx) j)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hm)) (abs_nonneg _)

private lemma le_degree_of_lower_bound_on_ap {L r W d N : ℕ} (hL : 0 < L) (hr : r < L)
    (hW : 0 < W) (hd : 1 ≤ d) {p : Polynomial ℚ}
    (hbound : ∀ q : ℕ, N ≤ r + q * L →
      (((r + q * L) / W + 1 : ℕ) ^ d : ℚ) ≤ p.eval ((r + q * L : ℕ) : ℚ)) :
    ((d : ℕ) : WithBot ℕ) ≤ p.degree := by
  by_cases hp0 : p = 0
  · subst hp0; have hb := hbound N (by have := Nat.le_mul_of_pos_right N hL; omega)
    rw [eval_zero] at hb; exact absurd hb (not_le_of_gt (by positivity))
  · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_le]; by_contra hlt
    have hnat : p.natDegree ≤ d - 1 := by omega
    set C_p : ℚ := ∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j|
    have hCp_nonneg : 0 ≤ C_p := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    set M : ℕ := L * W; set B_rat : ℚ := C_p * (M : ℚ) ^ (d - 1)
    have hB_nonneg : 0 ≤ B_rat := mul_nonneg hCp_nonneg (by positivity)
    set K : ℕ := B_rat.num.toNat
    have hB_le_K : B_rat ≤ (K : ℚ) := by
      have hnum_eq : (K : ℚ) = (B_rat.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hB_nonneg)
      rw [← Rat.num_div_den B_rat, ← hnum_eq]
      exact div_le_self (Nat.cast_nonneg K) (Nat.one_le_cast.mpr B_rat.den_pos)
    set q : ℕ := max N (max 1 K)
    have hqN : N ≤ q := le_max_left _ _
    have hq1 : 1 ≤ q := (le_max_left 1 K).trans (le_max_right N _)
    have hqK : K ≤ q := (le_max_right 1 K).trans (le_max_right N _)
    set n : ℕ := r + (q * W) * L
    have hn_ge_N : N ≤ n := by
      have : q ≤ (q * W) * L := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_right q (Nat.mul_pos hW hL)
      omega
    have hdiv_ge : q + 1 ≤ n / W + 1 := by
      have hmul_le : (q * L) * W ≤ n := by
        dsimp only [n]; have : (q * L) * W = (q * W) * L := by ring
        omega
      have hqL : q * L ≤ n / W := by
        have := Nat.div_le_div_right (c := W) hmul_le; rwa [Nat.mul_div_cancel _ hW] at this
      have := Nat.le_mul_of_pos_right q hL; omega
    have hn_le : n ≤ (q + 1) * M := by
      have hrM : r ≤ M := (Nat.le_of_lt hr).trans (Nat.le_mul_of_pos_right L hW)
      dsimp only [n, M]
      calc r + (q * W) * L ≤ M + q * (L * W) := by
            have : (q * W) * L = q * (L * W) := by ring
            dsimp only [M]; omega
        _ = (q + 1) * (L * W) := by ring
    have hn1 : (1 : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast (show 1 ≤ n by have := Nat.mul_pos (Nat.mul_pos hq1 hW) hL; omega)
    have hlow : ((q + 1 : ℚ) ^ d) ≤ p.eval (n : ℚ) := by
      calc (q + 1 : ℚ) ^ d = ((q + 1 : ℕ) ^ d : ℚ) := by push_cast; rfl
        _ ≤ (((n / W + 1 : ℕ) ^ d : ℕ) : ℚ) := by exact_mod_cast Nat.pow_le_pow_left hdiv_ge d
        _ ≤ p.eval (n : ℚ) := by simpa [n] using hbound (q * W) hn_ge_N
    have hhigh : p.eval (n : ℚ) ≤ B_rat * (q + 1 : ℚ) ^ (d - 1) := by
      calc p.eval (n : ℚ) ≤ C_p * (n : ℚ) ^ (d - 1) := eval_le_sum_abs_coeff_mul_pow hnat hn1
        _ ≤ C_p * (((q + 1) * M : ℕ) : ℚ) ^ (d - 1) := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn_le) (d - 1)) hCp_nonneg
        _ = B_rat * (q + 1 : ℚ) ^ (d - 1) := by dsimp only [B_rat]; push_cast; rw [mul_pow]; ring
    have hcomb : (q + 1 : ℚ) * (q + 1 : ℚ) ^ (d - 1) ≤ B_rat * (q + 1 : ℚ) ^ (d - 1) := by
      rw [show (q + 1 : ℚ) * (q + 1 : ℚ) ^ (d - 1) = (q + 1 : ℚ) ^ d by
        rw [← pow_succ', show d - 1 + 1 = d by omega]]
      exact hlow.trans hhigh
    have hq_le_B : (q + 1 : ℚ) ≤ B_rat := le_of_mul_le_mul_right hcomb (by positivity)
    have hK_le_q : (K : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqK
    linarith

/-- For every `k ≥ 1`, there exist an onset index `N` and constituent polynomials
`P : Fin (lcmPeriod k) → Polynomial ℚ` such that **every** constituent polynomial `P r` has exact
degree `k - 1` (`((k - 1 : ℕ) : WithBot ℕ)`) and evaluates to `f_k(n)` for all `n ≥ N` in residue
class `r` modulo `lcmPeriod k`. -/
theorem exists_constituents_lcmPeriod_degree_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (N : ℕ) (P : Fin (lcmPeriod k) → Polynomial ℚ),
      (∀ r : Fin (lcmPeriod k), (P r).degree = ((k - 1 : ℕ) : WithBot ℕ)) ∧
      ∀ n : ℕ, N ≤ n → (rectPartCount k n : ℚ) =
        (P ⟨n % lcmPeriod k, Nat.mod_lt n (lcmPeriod_pos k)⟩).eval (n : ℚ) := by
  obtain ⟨N, P, hdeg_le, hP⟩ := exists_constituents_lcmPeriod_degree_le hk
  refine ⟨N, P, fun r ↦ le_antisymm (hdeg_le r) ?_, hP⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hL : 0 < lcmPeriod 1 := lcmPeriod_pos 1
    have hn : N ≤ r.val + N * lcmPeriod 1 := by have := Nat.le_mul_of_pos_right N hL; omega
    have hmod : (⟨(r.val + N * lcmPeriod 1) % lcmPeriod 1, Nat.mod_lt _ hL⟩ : Fin (lcmPeriod 1)) =
        r := Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt])
    have heval := hP (r.val + N * lcmPeriod 1) hn
    rw [rectPartCount_one, Nat.cast_one, hmod] at heval
    have hp_ne : P r ≠ 0 := fun hp0 ↦ by rw [hp0, eval_zero] at heval; exact one_ne_zero heval
    rw [Nat.sub_self, Polynomial.degree_eq_natDegree hp_ne, Nat.cast_le]; exact Nat.zero_le _
  · have hL : 0 < lcmPeriod k := lcmPeriod_pos k
    refine le_degree_of_lower_bound_on_ap (N := N) hL r.isLt (tailWeightSum_pos hk2) (by omega)
      fun q hq ↦ ?_
    have hmod : (⟨(r.val + q * lcmPeriod k) % lcmPeriod k, Nat.mod_lt _ hL⟩ : Fin (lcmPeriod k)) =
        r := Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt])
    have heval := hP (r.val + q * lcmPeriod k) hq; rw [hmod] at heval; rw [← heval]
    exact_mod_cast rectPartCount_lower_bound hk2 (r.val + q * lcmPeriod k)

/-- For every `k ≥ 1`, `n ↦ (rectPartCount k n : ℚ)` is eventually a quasipolynomial of period
`lcmPeriod k` and exact degree `k - 1`. -/
theorem eventuallyIsQuasiPolynomialOfPeriodAndDegree_lcmPeriod {k : ℕ} (hk : 1 ≤ k) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegree ℚ (lcmPeriod k) ((k - 1 : ℕ) : WithBot ℕ)
      (fun n ↦ (rectPartCount k n : ℚ)) := by
  obtain ⟨N, P, hdeg, hP⟩ := exists_constituents_lcmPeriod_degree_eq hk
  have hL : 0 < lcmPeriod k := lcmPeriod_pos k
  have hne : (Finset.univ : Finset (Fin (lcmPeriod k))).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  refine ⟨hL, N, P, ?_, hP⟩
  calc (Finset.univ : Finset (Fin (lcmPeriod k))).sup (fun r ↦ (P r).degree)
      = (Finset.univ : Finset (Fin (lcmPeriod k))).sup (fun _ ↦ ((k - 1 : ℕ) : WithBot ℕ)) :=
        Finset.sup_congr rfl fun r _ ↦ hdeg r
    _ = ((k - 1 : ℕ) : WithBot ℕ) := Finset.sup_const hne _

/-- For every `k ≥ 1`, the minimal eventual quasiperiod of `n ↦ (rectPartCount k n : ℚ)` divides
$\mathrm{lcm}(1, \dots, k)$. -/
theorem minEventualQuasiPeriod_rectPartCount_dvd_lcmPeriod {k : ℕ} (hk : 1 ≤ k) :
    minEventualQuasiPeriod ℚ (fun n ↦ (rectPartCount k n : ℚ)) ∣ lcmPeriod k :=
  minEventualQuasiPeriod_dvd_of_period
    (eventuallyIsQuasiPolynomialOfPeriodAndDegree_lcmPeriod hk).eventuallyIsQuasiPolynomialOfPeriod

/-- For every `k ≥ 1`, `n ↦ (rectPartCount k n : ℚ)` is eventually a quasipolynomial of exact
degree `k - 1` at its minimal eventual quasiperiod. -/
theorem eventuallyIsQuasiPolynomialOfPeriodAndDegree_minPeriod {k : ℕ} (hk : 1 ≤ k) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegree ℚ
      (minEventualQuasiPeriod ℚ (fun n ↦ (rectPartCount k n : ℚ)))
      ((k - 1 : ℕ) : WithBot ℕ) (fun n ↦ (rectPartCount k n : ℚ)) := by
  have hlcm := eventuallyIsQuasiPolynomialOfPeriodAndDegree_lcmPeriod hk
  exact hlcm.of_dvd_period (minEventualQuasiPeriod_spec hlcm.eventuallyIsQuasiPolynomial)
    (minEventualQuasiPeriod_rectPartCount_dvd_lcmPeriod hk)

/-- **Rationality and Quasipolynomiality of Restricted Rectangle Partitions**: for every integer
`k ≥ 1`,
1. there exists an integer polynomial $P_k(X) \in \mathbb{Z}[X]$ such that
   $\sum_{n \ge 0} f_k(n) X^n = P_k(X) / \prod_{j=1}^k (1 - X^j)$ over $\mathbb{Z}$ and
   $\mathbb{Q}$;
2. every reduced denominator of $\sum_{n \ge 0} f_k(n) X^n$ over $\mathbb{Z}[X]$ or
   $\mathbb{Q}[X]$ divides $\prod_{j=1}^k (1 - X^j)$;
3. $f_k(n)$ is eventually quasipolynomial of exact degree $k - 1$ with minimal eventual
   quasiperiod dividing $\mathrm{lcm}(1, \dots, k)$. -/
theorem rectPartCount_rational_and_eventuallyQuasiPolynomial {k : ℕ} (hk : 1 ≤ k) :
    (∃ P_k : Polynomial ℤ,
      (rectPartDenomPoly k : PowerSeries ℤ) * rectPartGenSeries ℤ k = (P_k : PowerSeries ℤ) ∧
      rectPartGenSeries ℚ k = (P_k.map (algebraMap ℤ ℚ) : PowerSeries ℚ) *
        ((rectPartDenomPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ)⁻¹) ∧
    ((∀ P Q : Polynomial ℤ, IsRelPrime P Q →
        (Q : PowerSeries ℤ) * rectPartGenSeries ℤ k = (P : PowerSeries ℤ) →
        Q ∣ rectPartDenomPoly k) ∧
     (∀ P Q : Polynomial ℚ, IsCoprime P Q →
        (Q : PowerSeries ℚ) * rectPartGenSeries ℚ k = (P : PowerSeries ℚ) →
        Q ∣ (rectPartDenomPoly k).map (algebraMap ℤ ℚ))) ∧
    minEventualQuasiPeriod ℚ (fun n ↦ (rectPartCount k n : ℚ)) ∣ lcmPeriod k ∧
    EventuallyIsQuasiPolynomialOfPeriodAndDegree ℚ
      (minEventualQuasiPeriod ℚ (fun n ↦ (rectPartCount k n : ℚ)))
      ((k - 1 : ℕ) : WithBot ℕ) (fun n ↦ (rectPartCount k n : ℚ)) ∧
    (∃ T : ℕ, T ∣ lcmPeriod k ∧
      EventuallyIsQuasiPolynomialOfPeriodAndDegree ℚ T
        ((k - 1 : ℕ) : WithBot ℕ) (fun n ↦ (rectPartCount k n : ℚ))) :=
  ⟨exists_int_poly_rectPartGenSeries k,
    ⟨fun _ _ hcop hPQ ↦ dvd_rectPartDenomPoly_of_isRelPrime hcop hPQ,
     fun _ _ hcop hPQ ↦ dvd_map_rectPartDenomPoly_of_isCoprime hcop hPQ⟩,
    minEventualQuasiPeriod_rectPartCount_dvd_lcmPeriod hk,
    eventuallyIsQuasiPolynomialOfPeriodAndDegree_minPeriod hk,
    ⟨minEventualQuasiPeriod ℚ (fun n ↦ (rectPartCount k n : ℚ)),
      minEventualQuasiPeriod_rectPartCount_dvd_lcmPeriod hk,
      eventuallyIsQuasiPolynomialOfPeriodAndDegree_minPeriod hk⟩⟩

/-! ### Invariance Under Changing the `n = 0` Convention -/

/-- Modifying the value of `rectPartCount k` only at `n = 0` changes its formal power series in
$\mathbb{Z}\llbracket X \rrbracket$ by the constant integer polynomial $g(0) - 1$. -/
theorem mk_sub_rectPartGenSeries_of_eq_pos {k : ℕ} {g : ℕ → ℕ}
    (hg : ∀ n : ℕ, 1 ≤ n → g n = rectPartCount k n) :
    PowerSeries.mk (fun n : ℕ ↦ (g n : ℤ)) - rectPartGenSeries ℤ k =
      ((Polynomial.C ((g 0 : ℤ) - 1) : Polynomial ℤ) : PowerSeries ℤ) := by
  ext n; rw [map_sub, PowerSeries.coeff_mk, coeff_rectPartGenSeries, Polynomial.coeff_coe,
    Polynomial.coeff_C]
  rcases n with _ | m
  · simp [rectPartCount_zero]
  · simp [hg (m + 1) (Nat.succ_pos m)]

private lemma minEventualQuasiPeriod_congr_eventually {R : Type*} [Semiring R]
    {M : ℕ} {f h : ℕ → R} (hfh : ∀ n : ℕ, M ≤ n → f n = h n) :
    minEventualQuasiPeriod R f = minEventualQuasiPeriod R h := by
  by_cases hf : EventuallyIsQuasiPolynomial R f
  · have hh : EventuallyIsQuasiPolynomial R h := hf.congr_eventually hfh
    exact le_antisymm
      (minEventualQuasiPeriod_le_of_period
        ((minEventualQuasiPeriod_spec hh).congr_eventually fun n hn ↦ (hfh n hn).symm))
      (minEventualQuasiPeriod_le_of_period ((minEventualQuasiPeriod_spec hf).congr_eventually hfh))
  · have hh : ¬ EventuallyIsQuasiPolynomial R h :=
      fun hh ↦ hf (hh.congr_eventually fun n hn ↦ (hfh n hn).symm)
    rw [minEventualQuasiPeriod_eq_zero_of_not hf, minEventualQuasiPeriod_eq_zero_of_not hh]

/-- Changing only the convention at `n = 0` leaves all conclusions of the main theorem intact. -/
theorem rational_and_eventuallyQuasiPolynomial_of_eq_pos {k : ℕ} (hk : 1 ≤ k)
    {g : ℕ → ℕ} (hg : ∀ n : ℕ, 1 ≤ n → g n = rectPartCount k n) :
    (∃ P_g : Polynomial ℤ,
      (rectPartDenomPoly k : PowerSeries ℤ) * PowerSeries.mk (fun n : ℕ ↦ (g n : ℤ)) =
        (P_g : PowerSeries ℤ) ∧
      PowerSeries.mk (fun n : ℕ ↦ (g n : ℚ)) = (P_g.map (algebraMap ℤ ℚ) : PowerSeries ℚ) *
        ((rectPartDenomPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ)⁻¹) ∧
    ((∀ P Q : Polynomial ℤ, IsRelPrime P Q →
        (Q : PowerSeries ℤ) * PowerSeries.mk (fun n : ℕ ↦ (g n : ℤ)) = (P : PowerSeries ℤ) →
        Q ∣ rectPartDenomPoly k) ∧
     (∀ P Q : Polynomial ℚ, IsCoprime P Q →
        (Q : PowerSeries ℚ) * PowerSeries.mk (fun n : ℕ ↦ (g n : ℚ)) = (P : PowerSeries ℚ) →
        Q ∣ (rectPartDenomPoly k).map (algebraMap ℤ ℚ))) ∧
    minEventualQuasiPeriod ℚ (fun n ↦ (g n : ℚ)) ∣ lcmPeriod k ∧
    EventuallyIsQuasiPolynomialOfPeriodAndDegree ℚ
      (minEventualQuasiPeriod ℚ (fun n ↦ (g n : ℚ)))
      ((k - 1 : ℕ) : WithBot ℕ) (fun n ↦ (g n : ℚ)) := by
  set GZ : PowerSeries ℤ := PowerSeries.mk fun n : ℕ ↦ (g n : ℤ)
  set GQ : PowerSeries ℚ := PowerSeries.mk fun n : ℕ ↦ (g n : ℚ)
  set Pg : Polynomial ℤ := rectPartNumPoly k + Polynomial.C ((g 0 : ℤ) - 1) * rectPartDenomPoly k
  have hGZ_eq : GZ = rectPartGenSeries ℤ k +
      ((Polynomial.C ((g 0 : ℤ) - 1) : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [← mk_sub_rectPartGenSeries_of_eq_pos hg]; ring
  have hclearZ : (rectPartDenomPoly k : PowerSeries ℤ) * GZ = (Pg : PowerSeries ℤ) := by
    rw [hGZ_eq, mul_add, coe_rectPartDenomPoly_mul_rectPartGenSeries]
    simp only [Pg, Polynomial.coe_add, Polynomial.coe_mul]; ring
  have hmap_GQ : PowerSeries.map (algebraMap ℤ ℚ) GZ = GQ := by ext n; simp [GZ, GQ]
  have hclearQ : ((rectPartDenomPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ) * GQ =
      (Pg.map (algebraMap ℤ ℚ) : PowerSeries ℚ) := by
    rw [← hmap_GQ, Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul, hclearZ]
  have hdivQ : GQ = (Pg.map (algebraMap ℤ ℚ) : PowerSeries ℚ) *
      ((rectPartDenomPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ)⁻¹ := by
    have hconst : PowerSeries.constantCoeff
        ((rectPartDenomPoly k).map (algebraMap ℤ ℚ) : PowerSeries ℚ) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_map, rectPartDenomPoly_coeff_zero, map_one]; exact one_ne_zero
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm, hclearQ]
  have hcongrQ : ∀ n : ℕ, 1 ≤ n → (rectPartCount k n : ℚ) = (g n : ℚ) :=
    fun n hn ↦ by rw [hg n hn]
  have hmin_eq : minEventualQuasiPeriod ℚ (fun n ↦ (g n : ℚ)) =
      minEventualQuasiPeriod ℚ (fun n ↦ (rectPartCount k n : ℚ)) :=
    (minEventualQuasiPeriod_congr_eventually hcongrQ).symm
  refine ⟨⟨Pg, hclearZ, hdivQ⟩,
    ⟨fun _ _ hcop hPQ ↦ dvd_of_isRelPrime_mul_series hcop hclearZ hPQ,
     fun _ _ hcop hPQ ↦ dvd_of_isCoprime_mul_series hcop hclearQ hPQ⟩, ?_, ?_⟩
  · rw [hmin_eq]; exact minEventualQuasiPeriod_rectPartCount_dvd_lcmPeriod hk
  · rw [hmin_eq]
    exact (eventuallyIsQuasiPolynomialOfPeriodAndDegree_minPeriod hk).congr_eventually hcongrQ

end ExactDegreeAndMainTheorem

/-! ### Concrete Non-Degenerate Benchmarks (`k = 2` and `k = 3`) -/

section ConcreteBenchmarks

@[simp] theorem lcmPeriod_two : lcmPeriod 2 = 2 := by rw [lcmPeriod_def]; decide
@[simp] theorem lcmPeriod_three : lcmPeriod 3 = 6 := by rw [lcmPeriod_def]; decide
@[simp] theorem tailWeightSum_two : tailWeightSum 2 = 2 := by rw [tailWeightSum_def]; decide
@[simp] theorem tailWeightSum_three : tailWeightSum 3 = 5 := by rw [tailWeightSum_def]; decide

/-- Non-degenerate specialization at `k = 2`: `rectPartCount 2 1 = 2`, `f_2` is eventually
quasipolynomial of exact degree `1` with minimal eventual quasiperiod dividing `2`, and
`2 ≤ f_2(2) ≤ 5`. -/
theorem rectPartCount_two_benchmark :
    rectPartCount 2 1 = 2 ∧ (2 ≤ rectPartCount 2 2 ∧ rectPartCount 2 2 ≤ 5) ∧
    minEventualQuasiPeriod ℚ (fun n ↦ (rectPartCount 2 n : ℚ)) ∣ 2 ∧
    EventuallyIsQuasiPolynomialOfPeriodAndDegree ℚ
      (minEventualQuasiPeriod ℚ (fun n ↦ (rectPartCount 2 n : ℚ)))
      1 (fun n ↦ (rectPartCount 2 n : ℚ)) := by
  have hmain := rectPartCount_rational_and_eventuallyQuasiPolynomial (k := 2) (by decide)
  have hlow := rectPartCount_lower_bound (k := 2) (by decide) 2
  have hhigh := rectPartCount_upper_bound (k := 2) (by decide) 2
  rw [tailWeightSum_two] at hlow
  refine ⟨rectPartCount_two_one, ⟨by omega, by omega⟩, ?_, ?_⟩
  · simpa [lcmPeriod_two] using hmain.2.2.1
  · simpa using hmain.2.2.2.1

/-- Non-degenerate specialization at `k = 3`: `f_3` is eventually quasipolynomial of exact degree
`2` with minimal eventual quasiperiod dividing `6`, and `4 ≤ f_3(5) ≤ 121` at width `n = 5`. -/
theorem rectPartCount_three_benchmark :
    (4 ≤ rectPartCount 3 5 ∧ rectPartCount 3 5 ≤ 121) ∧
    minEventualQuasiPeriod ℚ (fun n ↦ (rectPartCount 3 n : ℚ)) ∣ 6 ∧
    EventuallyIsQuasiPolynomialOfPeriodAndDegree ℚ
      (minEventualQuasiPeriod ℚ (fun n ↦ (rectPartCount 3 n : ℚ)))
      2 (fun n ↦ (rectPartCount 3 n : ℚ)) := by
  have hmain := rectPartCount_rational_and_eventuallyQuasiPolynomial (k := 3) (by decide)
  have hlow := rectPartCount_lower_bound (k := 3) (by decide) 5
  have hhigh := rectPartCount_upper_bound (k := 3) (by decide) 5
  rw [tailWeightSum_three] at hlow
  refine ⟨⟨by norm_num at hlow; exact hlow, by norm_num at hhigh; exact hhigh⟩, ?_, ?_⟩
  · simpa [lcmPeriod_three] using hmain.2.2.1
  · simpa using hmain.2.2.2.1

end ConcreteBenchmarks

end Papers.arxiv_2609_13305
