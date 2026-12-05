module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy Ionin, Artem Semidetnov, "An
   explicit non-elementary matrix over a bivariate Laurent polynomial ring", arXiv:2609.04275,
   https://arxiv.org/abs/2609.04275. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_04275/README.md.
-/

public import PaperLib.GroupTheory.ArithmeticLattice.SerreAmalgam
public import PaperLib.LinearAlgebra.GeneralLinearGroup.SpecialLinearElementary
public import PaperLib.RingTheory.Valuation.BivariateLaurentGauss
public import PaperLib.RingTheory.Valuation.LaurentGauss

/-!
# Explicit Non-Elementary Matrix, Factorization, and Elementary Bound over Bivariate Laurent Rings

This module provides the foundational definitions and structural lemmas for the formalization of
Vasiliy Ionin and Artem Semidetnov, *An explicit non-elementary matrix over a bivariate Laurent
polynomial ring* (`arXiv:2609.04275`, distributed under CC0 1.0):

1. **The explicit non-elementary matrix `M_u` and uniformizer unit**:
   `bivariateNonElemMatrix`, its entrywise evaluation formulas, functoriality under
   `LaurentPolynomial.bivariateMap`, and `bivariateUniformizerUnit`.
2. **Fraction-field factorization and valuations**: the rational element `bivariateQElement`, the
   transvection factors `bivariateFactorA` and `bivariateFactorB`, the conjugation factorization
   `bivariateNonElemMatrix_eq_conj`, the Gauss valuation of `bivariateQElement` and
   `bivariateFactorB`, and conjugation of `bivariateFactorB` by `diag(u, 1)`.
3. **Abramenko's elementary bound**: clearing denominators by even uniformizer powers
   (`bivariateLaurent_exists_even_pow_mul_mem`), the six-transvection word for `diag(u⁻¹, u)`
   (`diag2nUnit_inv_bivariateC_eq_transvection_word`), and `elementary_bivariateLaurent_le_sup`
   together with its pushforward `map_elementary_bivariateLaurent_le_sup`.
4. **Abramenko's Theorem 1.3 hypotheses**: domain and non-Bézout properties of
   `((A ⧸ Ideal.span {π})[T;T⁻¹])[T;T⁻¹]` and `(A[T;T⁻¹])[T;T⁻¹] ⧸ Ideal.span {bivariateC π}`
   together with primality and Krull intersection triviality of `bivariateC π`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2609_04275`.

* `bivariateNonElemMatrix`, `bivariateNonElemMatrix_def`, `map_bivariateNonElemMatrix`:
  the explicit `2 × 2` matrix `M_u ∈ SL_2((R[T;T⁻¹])[T;T⁻¹])` and its functoriality.
* `bivariateUniformizerUnit`:
  unit in `Fˣ` attached to an irreducible element `π` of a commutative ring `A`.
* `bivariateQElement`, `algebraMap_bivariateY_sub_one_ne_zero`, `bivariateQElement_mul_sub_one`,
  `bivariateFracGaussValuation_bivariateQElement`:
  the element `(X - 1) / (Y - 1)` in a fraction field of `(R[T;T⁻¹])[T;T⁻¹]`.
* `bivariateFactorA`, `bivariateFactorB`, `bivariateNonElemMatrix_eq_conj`,
  `conjGL_diagGL_bivariateFactorB`:
  the factorization `M_u = a * b * a⁻¹` in `SL_2(K)` and diagonal conjugation of `b`.
* `bivariateLaurent_exists_even_pow_mul_mem`,
  `diag2nUnit_inv_bivariateC_eq_transvection_word`,
  `elementary_bivariateLaurent_le_sup`, `map_elementary_bivariateLaurent_le_sup`:
  Abramenko's elementary bound over `(F[T;T⁻¹])[T;T⁻¹]` and pushed into `SL_2(K)`.
* `bivariateQuotientModPi_isDomain`, `bivariateQuotientModPi_not_isBezout`,
  `quotientSpanBivariateC_isDomain`, `quotientSpanBivariateC_not_isBezout`,
  `bivariateLaurent_abramenko_conditions`:
  verification of Abramenko's non-elementarity criterion hypotheses for `(A[T;T⁻¹])[T;T⁻¹]`.

## Source correspondence

* `SL2vsE2.tex` (`arXiv:2609.04275`):
  - Section 1: `bivariateNonElemMatrix`, `bivariateUniformizerUnit`.
  - Subsection `\label{subsec:novelty}`: `bivariateQuotientModPi_isDomain`,
    `bivariateQuotientModPi_not_isBezout`, `quotientSpanBivariateC_isDomain`,
    `quotientSpanBivariateC_not_isBezout`, `bivariateLaurent_abramenko_conditions`.
  - Section `\label{sec:proof}`: `bivariateQElement`,
    `bivariateFactorA`, `bivariateFactorB`, `bivariateNonElemMatrix_eq_conj`,
    `bivariateFracGaussValuation_bivariateQElement`, `conjGL_diagGL_bivariateFactorB`.
  - Subsection `\label{subsec:elementary-bound-proof}`:
    `bivariateLaurent_exists_even_pow_mul_mem`,
    `diag2nUnit_inv_bivariateC_eq_transvection_word`,
    `elementary_bivariateLaurent_le_sup`, `map_elementary_bivariateLaurent_le_sup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04275

open Matrix LaurentPolynomial PaperLib.LaurentPolynomial Matrix.SpecialLinearGroup
open scoped LaurentPolynomial WithZero

section FractionElement

/-- For a commutative ring `R` and a field `K` receiving `(R[T;T⁻¹])[T;T⁻¹]`, the fraction-field
element `(X - 1) / (Y - 1)` in `K`. -/
noncomputable def bivariateQElement (R K : Type*) [CommRing R] [Field K]
    [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] : K :=
  algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (varX R - 1) /
    algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (varY R - 1)

/-- Definitional unfolding of `bivariateQElement`. -/
theorem bivariateQElement_def (R K : Type*) [CommRing R] [Field K]
    [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] :
    bivariateQElement R K =
      algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (varX R - 1) /
        algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (varY R - 1) := by
  rfl

/-- Over an integral domain `R`, the image of `varY R - 1` in any fraction field `K` of
`(R[T;T⁻¹])[T;T⁻¹]` is nonzero. -/
theorem algebraMap_bivariateY_sub_one_ne_zero (R K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((R[T;T⁻¹])[T;T⁻¹]) K] :
    algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (varY R - 1) ≠ 0 := by
  have hne : (varY R - 1 : (R[T;T⁻¹])[T;T⁻¹]) ≠ 0 := by
    rw [varY_def, ← T_zero]
    exact T_sub_T_ne_zero (by decide : (1 : ℤ) ≠ 0)
  exact (_root_.map_ne_zero_iff (algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K)
    (IsFractionRing.injective ((R[T;T⁻¹])[T;T⁻¹]) K)).mpr hne

/-- Clearing the denominator of `bivariateQElement R K` yields `algebraMap _ K (varX R - 1)`. -/
@[grind =]
theorem bivariateQElement_mul_sub_one (R K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((R[T;T⁻¹])[T;T⁻¹]) K] :
    bivariateQElement R K * algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (varY R - 1) =
      algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (varX R - 1) := by
  rw [bivariateQElement_def, div_mul_cancel₀ _ (algebraMap_bivariateY_sub_one_ne_zero R K)]

/-- For any valuation `v : Valuation R Γ₀` with trivial support on an integral domain `R`,
`bivariateQElement R K` has fraction-field Gauss valuation `1`. -/
@[simp, grind =]
theorem bivariateFracGaussValuation_bivariateQElement
    {R Γ₀ : Type*} [CommRing R] [IsDomain R] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) (hv : v.supp = ⊥)
    (K : Type*) [Field K] [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K]
    [IsFractionRing ((R[T;T⁻¹])[T;T⁻¹]) K] :
    bivariateFracGaussValuation v hv K (bivariateQElement R K) = 1 := by
  rw [bivariateQElement_def, map_div₀, bivariateFracGaussValuation_varX_sub_one,
    bivariateFracGaussValuation_varY_sub_one, div_one]

end FractionElement

section ElementaryBoundHelpers

/-- Over the fraction field `F` of a discrete valuation ring `A` with uniformizer `π`, every
`r : (F[T;T⁻¹])[T;T⁻¹]` becomes integral after multiplication by `bivariateC π ^ (2 * n)` for some
`n : ℕ`. -/
theorem bivariateLaurent_exists_even_pow_mul_mem
    {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π)
    (r : (F[T;T⁻¹])[T;T⁻¹]) :
    ∃ (n : ℕ) (b : (A[T;T⁻¹])[T;T⁻¹]),
      bivariateMap (algebraMap A F) (bivariateC π ^ (2 * n)) * r =
        bivariateMap (algebraMap A F) b := by
  by_cases hr : r = 0
  · subst hr
    exact ⟨0, 0, by simp⟩
  let v := (IsDiscreteValuationRing.maximalIdeal A).valuation F
  have hv0 : ∀ x : F, v x = 0 → x = 0 := fun x hx ↦ (Valuation.zero_iff v).mp hx
  have hvr_ne : bivariateGaussValuation v r ≠ 0 :=
    fun h ↦ hr ((bivariateGaussValuation_eq_zero_iff hv0).mp h)
  let k : ℤ := WithZero.log (bivariateGaussValuation v r)
  have hvr_eq : bivariateGaussValuation v r = WithZero.exp k := (WithZero.exp_log hvr_ne).symm
  have hvπ : v (algebraMap A F π) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      (IsDiscreteValuationRing.maximalIdeal A).intValuation_singleton hπ.ne_zero hπ.maximalIdeal_eq]
  refine ⟨k.natAbs, ?_⟩
  have hle : bivariateGaussValuation v
      (bivariateMap (algebraMap A F) (bivariateC π ^ (2 * k.natAbs)) * r) ≤ 1 := by
    rw [_root_.map_pow, bivariateMap_bivariateC, Valuation.map_mul, map_pow,
      bivariateGaussValuation_bivariateC, hvπ, hvr_eq, ← WithZero.exp_nsmul, nsmul_eq_mul,
      ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  obtain ⟨b, hb⟩ := (bivariateGaussValuation_le_one_iff_mem_bivariateMap _).mp hle
  exact ⟨b, hb.symm⟩

end ElementaryBoundHelpers

section NoveltyConditions

/-- Over a discrete valuation ring `A` with uniformizer `π`, the quotient bivariate Laurent ring
`((A ⧸ Ideal.span {π})[T;T⁻¹])[T;T⁻¹]` is an integral domain. -/
theorem bivariateQuotientModPi_isDomain
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {π : A} (hπ : Irreducible π) :
    IsDomain (((A ⧸ Ideal.span ({π} : Set A))[T;T⁻¹])[T;T⁻¹]) := by
  have hdom : IsDomain (A ⧸ Ideal.span ({π} : Set A)) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr
      ((Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime)
  let _ : IsDomain (A ⧸ Ideal.span ({π} : Set A)) := hdom
  infer_instance

/-- Over a discrete valuation ring `A` with uniformizer `π`, the quotient bivariate Laurent ring
`((A ⧸ Ideal.span {π})[T;T⁻¹])[T;T⁻¹]` is not a Bézout domain. -/
theorem bivariateQuotientModPi_not_isBezout
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {π : A} (hπ : Irreducible π) :
    ¬ IsBezout (((A ⧸ Ideal.span ({π} : Set A))[T;T⁻¹])[T;T⁻¹]) := by
  have hdom : IsDomain (A ⧸ Ideal.span ({π} : Set A)) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr
      ((Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime)
  exact @not_isBezout_bivariateLaurent _ _ hdom

/-- Over a discrete valuation ring `A` with uniformizer `π`, the ideal `(X - 1, Y - 1)` in
`((A ⧸ Ideal.span {π})[T;T⁻¹])[T;T⁻¹]` is not principal. -/
theorem bivariateQuotientModPi_not_isPrincipal_span_sub_one
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {π : A} (hπ : Irreducible π) :
    ¬ (Ideal.span ({varX _ - 1, varY _ - 1} :
      Set (((A ⧸ Ideal.span ({π} : Set A))[T;T⁻¹])[T;T⁻¹]))).IsPrincipal := by
  have hdom : IsDomain (A ⧸ Ideal.span ({π} : Set A)) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr
      ((Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime)
  exact @not_isPrincipal_span_varX_varY_sub_one _ _ hdom

/-- Over a discrete valuation ring `A` with uniformizer `π`, the quotient
`(A[T;T⁻¹])[T;T⁻¹] ⧸ Ideal.span {bivariateC π}` is an integral domain. -/
theorem quotientSpanBivariateC_isDomain
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {π : A} (hπ : Irreducible π) :
    IsDomain ((A[T;T⁻¹])[T;T⁻¹] ⧸ Ideal.span ({bivariateC π} : Set (A[T;T⁻¹])[T;T⁻¹])) := by
  let _ : IsDomain (((A ⧸ Ideal.span ({π} : Set A))[T;T⁻¹])[T;T⁻¹]) :=
    bivariateQuotientModPi_isDomain hπ
  exact (quotientSpanBivariateCEquiv π).toMulEquiv.isDomain _

/-- Over a discrete valuation ring `A` with uniformizer `π`, the quotient
`(A[T;T⁻¹])[T;T⁻¹] ⧸ Ideal.span {bivariateC π}` is not a Bézout ring. -/
theorem quotientSpanBivariateC_not_isBezout
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {π : A} (hπ : Irreducible π) :
    ¬ IsBezout ((A[T;T⁻¹])[T;T⁻¹] ⧸ Ideal.span ({bivariateC π} : Set (A[T;T⁻¹])[T;T⁻¹])) := by
  intro hB
  let e := quotientSpanBivariateCEquiv π
  have hB' := Function.Surjective.isBezout
    (S := BivariateLaurent (A ⧸ Ideal.span ({π} : Set A)))
    e.toRingHom (fun y ↦ ⟨e.symm y, e.apply_symm_apply y⟩)
  exact bivariateQuotientModPi_not_isBezout hπ hB'

/-- Verification of Abramenko's non-elementarity criterion hypotheses for `(A[T;T⁻¹])[T;T⁻¹]` and
`bivariateC π` over a discrete valuation ring `A` with uniformizer `π`. -/
theorem bivariateLaurent_abramenko_conditions
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {π : A} (hπ : Irreducible π) :
    Prime (bivariateC π : (A[T;T⁻¹])[T;T⁻¹]) ∧
      (⨅ n : ℕ, Ideal.span ({bivariateC π ^ n} : Set (A[T;T⁻¹])[T;T⁻¹])) = ⊥ ∧
      ¬ IsBezout (((A ⧸ Ideal.span ({π} : Set A))[T;T⁻¹])[T;T⁻¹]) ∧
      ¬ (Ideal.span ({varX _ - 1, varY _ - 1} :
        Set (((A ⧸ Ideal.span ({π} : Set A))[T;T⁻¹])[T;T⁻¹]))).IsPrincipal :=
  ⟨prime_bivariateC_of_irreducible hπ, iInf_pow_bivariateC_span_eq_bot hπ,
    bivariateQuotientModPi_not_isBezout hπ,
    bivariateQuotientModPi_not_isPrincipal_span_sub_one hπ⟩

end NoveltyConditions

section ExplicitMatrix

/-- The explicit non-elementary matrix `M_u ∈ SL_2((R[T;T⁻¹])[T;T⁻¹])` attached to a unit
`u : Rˣ`, with entries `1 - C(u⁻¹)(X - 1)(Y - 1)`, `C(u⁻¹)(Y - 1)^2`, `-C(u⁻¹)(X - 1)^2`, and
`1 + C(u⁻¹)(X - 1)(Y - 1)`. -/
noncomputable def bivariateNonElemMatrix {R : Type*} [CommRing R] (u : Rˣ) :
    SpecialLinearGroup (Fin 2) ((R[T;T⁻¹])[T;T⁻¹]) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      (if j = 0 then 1 - bivariateC ((u⁻¹ : Rˣ) : R) * (varX R - 1) * (varY R - 1)
       else bivariateC ((u⁻¹ : Rˣ) : R) * (varY R - 1) ^ 2)
    else
      (if j = 0 then -(bivariateC ((u⁻¹ : Rˣ) : R) * (varX R - 1) ^ 2)
       else 1 + bivariateC ((u⁻¹ : Rˣ) : R) * (varX R - 1) * (varY R - 1)),
    by rw [Matrix.det_fin_two]; simp; ring⟩

/-- Definitional unfolding of the matrix underlying `bivariateNonElemMatrix`. -/
theorem bivariateNonElemMatrix_def {R : Type*} [CommRing R] (u : Rˣ) :
    (bivariateNonElemMatrix u : Matrix (Fin 2) (Fin 2) ((R[T;T⁻¹])[T;T⁻¹])) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          (if j = 0 then 1 - bivariateC ((u⁻¹ : Rˣ) : R) * (varX R - 1) * (varY R - 1)
           else bivariateC ((u⁻¹ : Rˣ) : R) * (varY R - 1) ^ 2)
        else
          (if j = 0 then -(bivariateC ((u⁻¹ : Rˣ) : R) * (varX R - 1) ^ 2)
           else 1 + bivariateC ((u⁻¹ : Rˣ) : R) * (varX R - 1) * (varY R - 1)) := by
  rfl

@[simp, grind =]
theorem bivariateNonElemMatrix_apply_zero_zero {R : Type*} [CommRing R] (u : Rˣ) :
    bivariateNonElemMatrix u 0 0 =
      1 - bivariateC ((u⁻¹ : Rˣ) : R) * (varX R - 1) * (varY R - 1) := by
  simp [bivariateNonElemMatrix_def]

@[simp, grind =]
theorem bivariateNonElemMatrix_apply_zero_one {R : Type*} [CommRing R] (u : Rˣ) :
    bivariateNonElemMatrix u 0 1 =
      bivariateC ((u⁻¹ : Rˣ) : R) * (varY R - 1) ^ 2 := by
  simp [bivariateNonElemMatrix_def]

@[simp, grind =]
theorem bivariateNonElemMatrix_apply_one_zero {R : Type*} [CommRing R] (u : Rˣ) :
    bivariateNonElemMatrix u 1 0 =
      -(bivariateC ((u⁻¹ : Rˣ) : R) * (varX R - 1) ^ 2) := by
  simp [bivariateNonElemMatrix_def]

@[simp, grind =]
theorem bivariateNonElemMatrix_apply_one_one {R : Type*} [CommRing R] (u : Rˣ) :
    bivariateNonElemMatrix u 1 1 =
      1 + bivariateC ((u⁻¹ : Rˣ) : R) * (varX R - 1) * (varY R - 1) := by
  simp [bivariateNonElemMatrix_def]

/-- Applying `bivariateMap φ` entrywise to `bivariateNonElemMatrix u` yields
`bivariateNonElemMatrix (Units.map φ u)`. -/
@[simp, grind =]
theorem map_bivariateNonElemMatrix {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (u : Rˣ) :
    SpecialLinearGroup.map (bivariateMap φ) (bivariateNonElemMatrix u) =
      bivariateNonElemMatrix (Units.map φ u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [map_apply_coe, Matrix.map_apply]

/-- The unit in the fraction field `F` of a commutative ring `A` attached to an irreducible element
`π : A`. -/
noncomputable def bivariateUniformizerUnit {A : Type*} (F : Type*) [CommRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π) : Fˣ :=
  Units.mk0 (algebraMap A F π)
    ((map_ne_zero_iff (algebraMap A F) (IsFractionRing.injective A F)).mpr hπ.ne_zero)

/-- Definitional unfolding of `bivariateUniformizerUnit`. -/
theorem bivariateUniformizerUnit_def {A : Type*} (F : Type*) [CommRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π) :
    bivariateUniformizerUnit F hπ =
      Units.mk0 (algebraMap A F π)
        ((map_ne_zero_iff (algebraMap A F) (IsFractionRing.injective A F)).mpr hπ.ne_zero) := by
  rfl

@[simp, grind =]
theorem coe_bivariateUniformizerUnit {A : Type*} (F : Type*) [CommRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π) :
    ((bivariateUniformizerUnit F hπ : Fˣ) : F) = algebraMap A F π := by
  rfl

@[grind =]
theorem coe_inv_bivariateUniformizerUnit {A : Type*} (F : Type*) [CommRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π) :
    (((bivariateUniformizerUnit F hπ)⁻¹ : Fˣ) : F) = (algebraMap A F π)⁻¹ := by
  simp

end ExplicitMatrix

section Factorization

/-- The lower-triangular transvection factor `e₂₁((X - 1) / (Y - 1)) ∈ SL_2(K)` in the
factorization of `bivariateNonElemMatrix`. -/
noncomputable def bivariateFactorA (R K : Type*) [CommRing R] [Field K]
    [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] : SpecialLinearGroup (Fin 2) K :=
  transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (bivariateQElement R K)

/-- Definitional unfolding of `bivariateFactorA`. -/
theorem bivariateFactorA_def (R K : Type*) [CommRing R] [Field K]
    [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] :
    bivariateFactorA R K =
      transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (bivariateQElement R K) := by
  rfl

@[simp, grind =]
theorem bivariateFactorA_apply_zero_zero (R K : Type*) [CommRing R] [Field K]
    [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] : bivariateFactorA R K 0 0 = 1 := by
  simp [bivariateFactorA_def, transvection_coe]

@[simp, grind =]
theorem bivariateFactorA_apply_zero_one (R K : Type*) [CommRing R] [Field K]
    [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] : bivariateFactorA R K 0 1 = 0 := by
  simp [bivariateFactorA_def, transvection_coe]

@[simp, grind =]
theorem bivariateFactorA_apply_one_zero (R K : Type*) [CommRing R] [Field K]
    [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] : bivariateFactorA R K 1 0 = bivariateQElement R K := by
  simp [bivariateFactorA_def, transvection_coe]

@[simp, grind =]
theorem bivariateFactorA_apply_one_one (R K : Type*) [CommRing R] [Field K]
    [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] : bivariateFactorA R K 1 1 = 1 := by
  simp [bivariateFactorA_def, transvection_coe]

/-- The upper-triangular transvection factor `e₁₂(u⁻¹ * (Y - 1)^2) ∈ SL_2(K)` attached to a unit
`u : Rˣ` in the factorization of `bivariateNonElemMatrix u`. -/
noncomputable def bivariateFactorB {R : Type*} [CommRing R] (u : Rˣ) (K : Type*) [CommRing K]
    [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] : SpecialLinearGroup (Fin 2) K :=
  transvection (zero_ne_one : (0 : Fin 2) ≠ 1)
    (algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (bivariateC ((u⁻¹ : Rˣ) : R) * (varY R - 1) ^ 2))

/-- Definitional unfolding of `bivariateFactorB`. -/
theorem bivariateFactorB_def {R : Type*} [CommRing R] (u : Rˣ) (K : Type*) [CommRing K]
    [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] :
    bivariateFactorB u K =
      transvection (zero_ne_one : (0 : Fin 2) ≠ 1)
        (algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K
          (bivariateC ((u⁻¹ : Rˣ) : R) * (varY R - 1) ^ 2)) := by
  rfl

@[simp, grind =]
theorem bivariateFactorB_apply_zero_zero {R : Type*} [CommRing R] (u : Rˣ) (K : Type*)
    [CommRing K] [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] : bivariateFactorB u K 0 0 = 1 := by
  simp [bivariateFactorB_def, transvection_coe]

@[simp, grind =]
theorem bivariateFactorB_apply_zero_one {R : Type*} [CommRing R] (u : Rˣ) (K : Type*)
    [CommRing K] [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] :
    bivariateFactorB u K 0 1 =
      algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (bivariateC ((u⁻¹ : Rˣ) : R) * (varY R - 1) ^ 2) := by
  simp [bivariateFactorB_def, transvection_coe]

@[simp, grind =]
theorem bivariateFactorB_apply_one_zero {R : Type*} [CommRing R] (u : Rˣ) (K : Type*)
    [CommRing K] [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] : bivariateFactorB u K 1 0 = 0 := by
  simp [bivariateFactorB_def, transvection_coe]

@[simp, grind =]
theorem bivariateFactorB_apply_one_one {R : Type*} [CommRing R] (u : Rˣ) (K : Type*)
    [CommRing K] [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] : bivariateFactorB u K 1 1 = 1 := by
  simp [bivariateFactorB_def, transvection_coe]

/-- Factorization of `bivariateNonElemMatrix u` in `SL_2(K)` as
`e₂₁(q) * e₁₂(u⁻¹ * (Y - 1)^2) * e₂₁(q)⁻¹`. -/
theorem bivariateNonElemMatrix_eq_conj {R : Type*} [CommRing R] [IsDomain R] {u : Rˣ} {K : Type*}
    [Field K] [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K]
    [IsFractionRing ((R[T;T⁻¹])[T;T⁻¹]) K] :
    bivariateFactorA R K * bivariateFactorB u K * (bivariateFactorA R K)⁻¹ =
      SpecialLinearGroup.map (algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K) (bivariateNonElemMatrix u) := by
  let x : K := algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (varX R - 1)
  let y : K := algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (varY R - 1)
  let c : K := algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K (bivariateC ((u⁻¹ : Rˣ) : R))
  let q : K := bivariateQElement R K
  have hqy : q * y = x := bivariateQElement_mul_sub_one R K
  have hb : algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K
      (bivariateC ((u⁻¹ : Rˣ) : R) * (varY R - 1) ^ 2) = c * y ^ 2 := by
    rw [_root_.map_mul, _root_.map_pow]
  have hqb : q * (c * y ^ 2) = c * x * y := by
    calc q * (c * y ^ 2) = c * (q * y) * y := by ring
      _ = c * x * y := by rw [hqy]
  have hAB :
      ((bivariateFactorA R K * bivariateFactorB u K : SpecialLinearGroup (Fin 2) K) :
          Matrix (Fin 2) (Fin 2) K) =
        (1 : Matrix (Fin 2) (Fin 2) K) + Matrix.single 0 1 (c * y ^ 2) +
          Matrix.single 1 0 q + Matrix.single 1 1 (q * (c * y ^ 2)) := by
    rw [coe_mul, bivariateFactorA_def, bivariateFactorB_def, transvection_coe, transvection_coe,
      hb]
    change (1 + Matrix.single 1 0 q) * (1 + Matrix.single 0 1 (c * y ^ 2)) = _
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
      Matrix.single_mul_single_same]
    abel
  have hL :
      ((bivariateFactorA R K * bivariateFactorB u K * (bivariateFactorA R K)⁻¹ :
          SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        (1 : Matrix (Fin 2) (Fin 2) K) + Matrix.single 0 0 (-(c * x * y)) +
          Matrix.single 0 1 (c * y ^ 2) + Matrix.single 1 0 (-(c * x ^ 2)) +
          Matrix.single 1 1 (c * x * y) := by
    rw [coe_mul, hAB, bivariateFactorA_def, transvection_inv, transvection_coe]
    change (1 + Matrix.single 0 1 (c * y ^ 2) + Matrix.single 1 0 q +
        Matrix.single 1 1 (q * (c * y ^ 2))) * (1 + Matrix.single 1 0 (-q)) = _
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.one_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (zero_ne_one : (0 : Fin 2) ≠ 1),
      Matrix.single_mul_single_same, add_zero, hqb,
      show (c * y ^ 2) * -q = -(c * x * y) from by linear_combination -hqb,
      show (c * x * y) * -q = -(c * x ^ 2) from by
        calc (c * x * y) * -q = -(c * x * (q * y)) := by ring
          _ = -(c * x ^ 2) := by rw [hqy]; ring]
    have hcancel : Matrix.single (1 : Fin 2) (0 : Fin 2) q + Matrix.single 1 0 (-q) = 0 := by
      rw [← Matrix.single_add, add_neg_cancel, Matrix.single_zero]
    calc
      (1 : Matrix (Fin 2) (Fin 2) K) + Matrix.single 0 1 (c * y ^ 2) + Matrix.single 1 0 q +
          Matrix.single 1 1 (c * x * y) + (Matrix.single 1 0 (-q) +
          Matrix.single 0 0 (-(c * x * y)) + Matrix.single 1 0 (-(c * x ^ 2)))
        = (1 : Matrix (Fin 2) (Fin 2) K) + Matrix.single 0 0 (-(c * x * y)) +
            Matrix.single 0 1 (c * y ^ 2) + Matrix.single 1 0 (-(c * x ^ 2)) +
            Matrix.single 1 1 (c * x * y) + (Matrix.single 1 0 q + Matrix.single 1 0 (-q)) := by
          abel
      _ = (1 : Matrix (Fin 2) (Fin 2) K) + Matrix.single 0 0 (-(c * x * y)) +
            Matrix.single 0 1 (c * y ^ 2) + Matrix.single 1 0 (-(c * x ^ 2)) +
            Matrix.single 1 1 (c * x * y) := by
          rw [hcancel, add_zero]
  apply Subtype.ext
  rw [hL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c, x, y, sub_eq_add_neg, mul_assoc]

/-- Conjugating `bivariateFactorB u K` by `diag(u, 1)` recovers
`SpecialLinearGroup.map (algebraMap _ K) (transvection zero_ne_one ((varY R - 1) ^ 2))`. -/
theorem conjGL_diagGL_bivariateFactorB {R : Type*} [CommRing R] (u : Rˣ) (K : Type*)
    [CommRing K] [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K] :
    conjGL (TauCeti.diagGL
        (Fin.cases (Units.map ((algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K).comp
          (bivariateC : R →+* (R[T;T⁻¹])[T;T⁻¹])).toMonoidHom u)
          (fun _ : Fin 1 ↦ (1 : Kˣ))))
        (bivariateFactorB u K) =
      SpecialLinearGroup.map (algebraMap ((R[T;T⁻¹])[T;T⁻¹]) K)
        (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) ((varY R - 1) ^ 2)) := by
  rw [bivariateFactorB_def, conjGL_transvection_zero_one_diag, map_transvection]
  congr 1
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.comp_apply]
  rw [← _root_.map_mul, ← mul_assoc, ← _root_.map_mul, Units.mul_inv, _root_.map_one, one_mul]

/-- For any valuation `v : Valuation R Γ₀` with trivial support, the `(0, 1)`-entry of
`bivariateFactorB u K` has fraction-field Gauss valuation `v ((u⁻¹ : Rˣ) : R)`. -/
@[grind =]
theorem bivariateFracGaussValuation_bivariateFactorB_zero_one
    {R Γ₀ : Type*} [CommRing R] [IsDomain R] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) (hv : v.supp = ⊥) (u : Rˣ)
    (K : Type*) [Field K] [Algebra ((R[T;T⁻¹])[T;T⁻¹]) K]
    [IsFractionRing ((R[T;T⁻¹])[T;T⁻¹]) K] :
    bivariateFracGaussValuation v hv K (bivariateFactorB u K 0 1) = v ((u⁻¹ : Rˣ) : R) := by
  rw [bivariateFactorB_apply_zero_one, bivariateFracGaussValuation_algebraMap,
    Valuation.map_mul, bivariateGaussValuation_bivariateC, map_pow,
    bivariateGaussValuation_varY_sub_one, one_pow, mul_one]

/-- Over the fraction field `F` of a discrete valuation ring `A` with uniformizer `π`, the
`(0, 1)`-entry of `bivariateFactorB (bivariateUniformizerUnit F hπ) K` has bivariate Gauss
valuation `WithZero.exp (1 : ℤ)`. -/
theorem bivariateFracGaussValuation_bivariateFactorB_uniformizer_zero_one
    {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π)
    (K : Type*) [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K]
    [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K] :
    bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation F)
        dvrValuation_supp_eq_bot K (bivariateFactorB (bivariateUniformizerUnit F hπ) K 0 1) =
      WithZero.exp (1 : ℤ) := by
  rw [bivariateFracGaussValuation_bivariateFactorB_zero_one,
    coe_inv_bivariateUniformizerUnit, map_inv₀,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    (IsDiscreteValuationRing.maximalIdeal A).intValuation_singleton hπ.ne_zero hπ.maximalIdeal_eq,
    WithZero.inv_exp, neg_neg]

end Factorization

section ElementaryBound

/-- Explicit six-transvection word for `diag(u⁻¹, u)` in `SL_2((R[T;T⁻¹])[T;T⁻¹])` attached to a
unit `u : Rˣ`. -/
theorem diag2nUnit_inv_bivariateC_eq_transvection_word {R : Type*} [CommRing R] (u : Rˣ) :
    diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1)
        (Units.map (bivariateC : R →+* (R[T;T⁻¹])[T;T⁻¹]).toMonoidHom u)⁻¹ =
      (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (bivariateC ((u⁻¹ : Rˣ) : R)) *
        transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (-bivariateC (u : R)) *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (bivariateC ((u⁻¹ : Rˣ) : R))) *
      (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-1) *
        transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1 *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-1)) := by
  simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    ← _root_.map_inv] using
    diag2nUnit_inv_eq_transvection_word (zero_ne_one : (0 : Fin 2) ≠ 1)
      (Units.map (bivariateC : R →+* (R[T;T⁻¹])[T;T⁻¹]).toMonoidHom u)

/-- Abramenko's elementary bound in `SL_2((F[T;T⁻¹])[T;T⁻¹])`: over the fraction field `F` of a
discrete valuation ring `A` with uniformizer `π`, `elementaryGroup (Fin 2) ((F[T;T⁻¹])[T;T⁻¹])` is
contained in the join of `SL_2((A[T;T⁻¹])[T;T⁻¹])` and its conjugate by `diag(π, 1)⁻¹`. -/
theorem elementary_bivariateLaurent_le_sup
    {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π) :
    elementaryGroup (Fin 2) ((F[T;T⁻¹])[T;T⁻¹]) ≤
      (SpecialLinearGroup.map (bivariateMap (algebraMap A F))).range ⊔
        ((SpecialLinearGroup.map (bivariateMap (algebraMap A F))).range).map
          (conjGL (TauCeti.diagGL
            (Fin.cases (Units.map (bivariateC : F →+* (F[T;T⁻¹])[T;T⁻¹]).toMonoidHom
              (bivariateUniformizerUnit F hπ))
              (fun _ : Fin 1 ↦ (1 : ((F[T;T⁻¹])[T;T⁻¹])ˣ))))⁻¹).toMonoidHom :=
  elementaryGroup_le_sup_conjGL_of_even_pow_mul_mem (bivariateMap (algebraMap A F))
    (bivariateC π) _ (by simp) (bivariateLaurent_exists_even_pow_mul_mem hπ)

/-- Pushforward of `elementary_bivariateLaurent_le_sup` into `SL_2(K)` for any commutative ring `K`
equipped with an `(F[T;T⁻¹])[T;T⁻¹]`-algebra structure. -/
theorem map_elementary_bivariateLaurent_le_sup
    {A F : Type*} (K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [CommRing K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] {π : A} (hπ : Irreducible π) :
    (elementaryGroup (Fin 2) ((F[T;T⁻¹])[T;T⁻¹])).map
        (SpecialLinearGroup.map (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K)) ≤
      (SpecialLinearGroup.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
        (bivariateMap (algebraMap A F)))).range ⊔
        ((SpecialLinearGroup.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
          (bivariateMap (algebraMap A F)))).range).map
          (conjGL (TauCeti.diagGL
            (Fin.cases (Units.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
              (bivariateC : F →+* (F[T;T⁻¹])[T;T⁻¹])).toMonoidHom
                (bivariateUniformizerUnit F hπ))
              (fun _ : Fin 1 ↦ (1 : Kˣ))))⁻¹).toMonoidHom := by
  have hunit :
      Units.map (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).toMonoidHom
          (Units.map (bivariateC : F →+* (F[T;T⁻¹])[T;T⁻¹]).toMonoidHom
            (bivariateUniformizerUnit F hπ)) =
        Units.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
          (bivariateC : F →+* (F[T;T⁻¹])[T;T⁻¹])).toMonoidHom
          (bivariateUniformizerUnit F hπ) :=
    Units.ext rfl
  rw [← hunit]
  exact map_elementaryGroup_le_sup_conjGL_of_even_pow_mul_mem
    (bivariateMap (algebraMap A F)) (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K)
    (bivariateC π) _ (by simp) (bivariateLaurent_exists_even_pow_mul_mem hπ)

end ElementaryBound

end Papers.arxiv_2609_04275
