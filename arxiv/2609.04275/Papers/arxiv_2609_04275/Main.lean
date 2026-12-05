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

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2609_04275.Coset

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime
import TauCeti.RingTheory.Localization.AtPrime

/-!
# Main Theorem, Discrete-Valuation Corollaries, and Concrete Rational Examples

This module completes the formalization of Vasiliy Ionin and Artem Semidetnov, *An explicit
non-elementary matrix over a bivariate Laurent polynomial ring* (`arXiv:2609.04275`, distributed
under CC0 1.0):

1. **Theorem A**:
   - `bivariateNonElemMatrix_notMem_sup_amalgam`: the matrix `M_π` pushed into `SL_2(K)` lies
     outside `⟨SL_2(A[X±1,Y±1]), SL_2(A[X±1,Y±1])^d⟩`.
   - `bivariateNonElemMatrix_notMem_elementaryGroup`: `M_π ∉ E_2(F[X±1,Y±1])`.
   - `elementaryGroup_bivariateLaurent_ne_top_of_dvr` and `not_isGE2Ring_bivariateLaurent_of_dvr`:
     `E_2(F[X±1,Y±1]) ≠ SL_2(F[X±1,Y±1])` and `F[X±1,Y±1]` is not a `GE_2`-ring.
2. **Fields with nontrivial discrete valuations (`Valuation.IsRankOneDiscrete`)**:
   - `bivariateNonElemMatrix_notMem_elementaryGroup_of_isUniformizer` and
     `not_isGE2Ring_bivariateLaurent_of_isRankOneDiscrete`.
3. **Concrete examples (`\label{thm:main}` and `\label{fig:landscape}`)**:
   - For every prime `p`, taking `A = ℤ_{(p)}` yields
     `M_p ∈ SL_2(ℚ[X±1,Y±1]) \ E_2(ℚ[X±1,Y±1])`
     (`bivariateNonElemMatrix_prime_rat_notMem_elementaryGroup`,
     `bivariateNonElemMatrix_two_rat_notMem_elementaryGroup`), so `ℚ[X±1,Y±1]` is not a `GE_2`-ring
     (`not_isGE2Ring_bivariateLaurent_rat`), contrasting with `ℚ[T;T⁻¹]`
     (`isGE2Ring_laurentPolynomial_rat_contrast`).
   - Additional DVR fraction-field instances `ℚ_p`, `k(t)` (`RatFunc k`), and `k((t))`
     (`LaurentSeries k`).
4. **Joint hypothesis non-vacuity**: `standingHypotheses_nonvacuous` exhibits a genuine domain
   witness (`A = ℤ_{(2)}`, `F = ℚ`, `π = 2`, `K = FractionRing (ℚ[X±1,Y±1])`) satisfying all
   standing and local assumptions of the paper simultaneously.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2609_04275`.

* `bivariateNonElemMatrix_notMem_sup_amalgam`, `bivariateNonElemMatrix_notMem_elementaryGroup`:
  Theorem A.
* `elementaryGroup_bivariateLaurent_ne_top_of_dvr`, `not_isGE2Ring_bivariateLaurent_of_dvr`:
  non-elementary generation and non-`GE_2` conclusion for `F[X±1,Y±1]`.
* `bivariateNonElemMatrix_notMem_elementaryGroup_of_isUniformizer`,
  `not_isGE2Ring_bivariateLaurent_of_isRankOneDiscrete`:
  equivalent formulation for any field admitting a nontrivial discrete valuation.
* `bivariateNonElemMatrix_prime_rat_notMem_elementaryGroup`,
  `bivariateNonElemMatrix_two_rat_notMem_elementaryGroup`, `not_isGE2Ring_bivariateLaurent_rat`,
  `isGE2Ring_laurentPolynomial_rat_contrast`:
  the rational examples `A = ℤ_{(p)}` and the `(1, 0)` vs `(2, 0)` contrast.
* `not_isGE2Ring_bivariateLaurent_laurentSeries`, `not_isGE2Ring_bivariateLaurent_ratFunc`,
  `not_isGE2Ring_bivariateLaurent_padic`:
  concrete non-`GE_2` instances over `k((t))`, `k(t)`, and `ℚ_p`.
* `standingHypotheses_nonvacuous`:
  joint satisfiability witness on `ℤ_{(2)}` and `ℚ`.

## Source correspondence

* `SL2vsE2.tex` (`arXiv:2609.04275`):
  - Theorem `\label{thm:main}` and Section `\label{sec:proof}` (proof of Theorem A):
    `bivariateNonElemMatrix_notMem_sup_amalgam`, `bivariateNonElemMatrix_notMem_elementaryGroup`,
    `elementaryGroup_bivariateLaurent_ne_top_of_dvr`, `not_isGE2Ring_bivariateLaurent_of_dvr`.
  - Section 1 (discrete valuation reformulation and examples `ℚ`, `ℚ_p`, `𝔽_p(t)`, `𝔽_p((t))`):
    `bivariateNonElemMatrix_notMem_elementaryGroup_of_isUniformizer`,
    `not_isGE2Ring_bivariateLaurent_of_isRankOneDiscrete`,
    `not_isGE2Ring_bivariateLaurent_laurentSeries`, `not_isGE2Ring_bivariateLaurent_ratFunc`,
    `not_isGE2Ring_bivariateLaurent_padic`.
  - Section 1 (`A = ℤ_{(p)}` example `M_p ∈ SL_2(ℚ[X±1,Y±1]) \ E_2(ℚ[X±1,Y±1])` and
    Figure `\label{fig:landscape}`):
    `bivariateNonElemMatrix_prime_rat_notMem_elementaryGroup`,
    `bivariateNonElemMatrix_two_rat_notMem_elementaryGroup`,
    `not_isGE2Ring_bivariateLaurent_rat`, `isGE2Ring_laurentPolynomial_rat_contrast`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04275

open Matrix LaurentPolynomial PaperLib.LaurentPolynomial Matrix.SpecialLinearGroup
open scoped LaurentPolynomial Pointwise WithZero

section MainTheorem

universe u

/-- Intermediate amalgam exclusion in the proof of Theorem `\label{thm:main}`:
`M_π ∉ ⟨SL_2(A[X±1,Y±1]), SL_2(A[X±1,Y±1])^d⟩` inside `SL_2(K)`. -/
theorem bivariateNonElemMatrix_notMem_sup_amalgam
    {A F : Type*} {K : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra ((F[T;T⁻¹])[T;T⁻¹]) K] [IsFractionRing ((F[T;T⁻¹])[T;T⁻¹]) K]
    {π : A} (hπ : Irreducible π) :
    SpecialLinearGroup.map (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K)
        (bivariateNonElemMatrix (bivariateUniformizerUnit F hπ)) ∉
      (SpecialLinearGroup.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
        (bivariateMap (algebraMap A F)))).range ⊔
      ((SpecialLinearGroup.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
        (bivariateMap (algebraMap A F)))).range).map
          (conjGL (TauCeti.diagGL
            (Fin.cases (Units.map ((algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K).comp
              (bivariateC : F →+* (F[T;T⁻¹])[T;T⁻¹])).toMonoidHom
                (bivariateUniformizerUnit F hπ))
              (fun _ : Fin 1 ↦ (1 : Kˣ))))⁻¹).toMonoidHom := by
  have hcrit := bivariate_amalgam_criterion (A := A) (F := F) (K := K) hπ
    (bivariateFactorA_mem_dvrIntegralSubgroup (A := A) (F := F) (K := K))
    (bivariateFactorB_mem_dvrConjSubgroup (A := A) (F := F) (K := K) hπ)
    (bivariateFactorA_notMem_range_mul_dvrConjSubgroup K hπ)
    (bivariateFactorB_notMem_dvrIntegralSubgroup (A := A) (F := F) (K := K) hπ)
  rwa [bivariateNonElemMatrix_eq_conj] at hcrit

/-- Theorem `\label{thm:main}`: for any discrete valuation ring `A` with fraction field `F` and
uniformizer `π`, the explicit matrix `bivariateNonElemMatrix (bivariateUniformizerUnit F hπ)`
in `SL_2((F[T;T⁻¹])[T;T⁻¹])` does not belong to `elementaryGroup (Fin 2) ((F[T;T⁻¹])[T;T⁻¹])`. -/
theorem bivariateNonElemMatrix_notMem_elementaryGroup
    {A F : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] {π : A} (hπ : Irreducible π) :
    bivariateNonElemMatrix (bivariateUniformizerUnit F hπ) ∉
      elementaryGroup (Fin 2) ((F[T;T⁻¹])[T;T⁻¹]) := by
  let K := FractionRing ((F[T;T⁻¹])[T;T⁻¹])
  intro hmem
  have hmap :
      SpecialLinearGroup.map (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K)
          (bivariateNonElemMatrix (bivariateUniformizerUnit F hπ)) ∈
        (elementaryGroup (Fin 2) ((F[T;T⁻¹])[T;T⁻¹])).map
          (SpecialLinearGroup.map (algebraMap ((F[T;T⁻¹])[T;T⁻¹]) K)) :=
    Subgroup.mem_map_of_mem _ hmem
  exact bivariateNonElemMatrix_notMem_sup_amalgam (K := K) hπ
    (map_elementary_bivariateLaurent_le_sup K hπ hmap)

/-- Over the fraction field `F` of a discrete valuation ring `A`,
`E_2(F[X±1,Y±1]) ≠ SL_2(F[X±1,Y±1])`. -/
theorem elementaryGroup_bivariateLaurent_ne_top_of_dvr
    (A F : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] :
    elementaryGroup (Fin 2) ((F[T;T⁻¹])[T;T⁻¹]) ≠ ⊤ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := A)
  intro htop
  exact bivariateNonElemMatrix_notMem_elementaryGroup (F := F) hπ (htop ▸ Subgroup.mem_top _)

/-- Over the fraction field `F` of a discrete valuation ring `A`, `F[X±1,Y±1]` is not a
`GE_2`-ring. -/
theorem not_isGE2Ring_bivariateLaurent_of_dvr
    (A F : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] :
    ¬ Ring.IsGE2Ring ((F[T;T⁻¹])[T;T⁻¹]) := by
  rw [Ring.isGE2Ring_iff_elementaryGroup_eq_top]
  exact elementaryGroup_bivariateLaurent_ne_top_of_dvr A F

end MainTheorem

section DiscreteValuationFormulation

private lemma nontrivial_valueGroup_of_isRankOneDiscrete
    {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) [hv : v.IsRankOneDiscrete] :
    Nontrivial v.valueGroup := by
  refine ⟨⟨Valuation.IsRankOneDiscrete.generator' v, 1, ?_⟩⟩
  intro h
  have hval : Valuation.IsRankOneDiscrete.generator v = 1 := congrArg Subtype.val h
  exact Valuation.IsRankOneDiscrete.generator_ne_one v hval

/-- Discrete-valuation reformulation of Theorem `\label{thm:main}`: for any field `F` equipped with
a nontrivial rank-one discrete valuation `v` and uniformizer `π : F`, the explicit matrix `M_π`
does not lie in `E_2(F[X±1,Y±1])`. -/
theorem bivariateNonElemMatrix_notMem_elementaryGroup_of_isUniformizer
    {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) [v.IsRankOneDiscrete] {π : F} (hπ : v.IsUniformizer π) :
    bivariateNonElemMatrix (Units.mk0 π hπ.ne_zero) ∉
      elementaryGroup (Fin 2) ((F[T;T⁻¹])[T;T⁻¹]) := by
  let _ : Nontrivial v.valueGroup := nontrivial_valueGroup_of_isRankOneDiscrete v
  let A := v.valuationSubring
  let π₀ : A := ⟨π, le_of_lt hπ.val_lt_one⟩
  have hmax : IsLocalRing.maximalIdeal A = Ideal.span {π₀} := hπ.is_generator
  have hπ₀ : Irreducible π₀ :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π₀).mpr hmax
  have hu : bivariateUniformizerUnit F hπ₀ = Units.mk0 π hπ.ne_zero := by
    apply Units.ext
    simp [coe_bivariateUniformizerUnit, π₀]
  rw [← hu]
  exact bivariateNonElemMatrix_notMem_elementaryGroup hπ₀

/-- Any field `F` admitting a nontrivial rank-one discrete valuation fails to make `F[X±1,Y±1]`
a `GE_2`-ring. -/
theorem not_isGE2Ring_bivariateLaurent_of_isRankOneDiscrete
    {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) [v.IsRankOneDiscrete] :
    ¬ Ring.IsGE2Ring ((F[T;T⁻¹])[T;T⁻¹]) := by
  let _ : Nontrivial v.valueGroup := nontrivial_valueGroup_of_isRankOneDiscrete v
  exact not_isGE2Ring_bivariateLaurent_of_dvr v.valuationSubring F

end DiscreteValuationFormulation

section ConcreteExamples

/-- Concrete rational example from Section 1: taking `A = ℤ_{(p)}` gives, for every prime `p : ℕ`,
`M_p ∈ SL_2(ℚ[X±1,Y±1]) \ E_2(ℚ[X±1,Y±1])`. -/
theorem bivariateNonElemMatrix_prime_rat_notMem_elementaryGroup
    (p : ℕ) (hp : p.Prime) :
    bivariateNonElemMatrix (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) ∉
      elementaryGroup (Fin 2) ((ℚ[T;T⁻¹])[T;T⁻¹]) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hp0 : (p : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.subset_span rfl
    exact Int.natCast_ne_zero.mpr hp.ne_zero (Ideal.mem_bot.mp hp0)
  let v : IsDedekindDomain.HeightOneSpectrum ℤ := ⟨P, hP_prime, hP_ne_bot⟩
  let _ : Algebra (Localization.AtPrime v.asIdeal) ℚ :=
    Localization.AtPrime.algebraOfIsFractionRing (K := ℚ) v.asIdeal
  let _ : IsFractionRing (Localization.AtPrime v.asIdeal) ℚ :=
    Localization.AtPrime.isFractionRing (K := ℚ) v.asIdeal
  let _ : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.isDiscreteValuationRing_localizationAtPrime v
  have hπ : Irreducible (p : Localization.AtPrime v.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.irreducible_natCast_localizationAtPrime v hp
      (Ideal.subset_span rfl)
  have hu : bivariateUniformizerUnit ℚ hπ =
      Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) := by
    apply Units.ext
    simp only [coe_bivariateUniformizerUnit, Units.val_mk0]
    exact map_natCast (algebraMap (Localization.AtPrime v.asIdeal) ℚ) p
  rw [← hu]
  exact bivariateNonElemMatrix_notMem_elementaryGroup hπ

/-- Explicit rational matrix at `p = 2`: `M_2 ∈ SL_2(ℚ[X±1,Y±1]) \ E_2(ℚ[X±1,Y±1])`. -/
theorem bivariateNonElemMatrix_two_rat_notMem_elementaryGroup :
    bivariateNonElemMatrix (Units.mk0 (2 : ℚ) two_ne_zero) ∉
      elementaryGroup (Fin 2) ((ℚ[T;T⁻¹])[T;T⁻¹]) := by
  simpa using bivariateNonElemMatrix_prime_rat_notMem_elementaryGroup 2 Nat.prime_two

/-- `ℚ[X±1,Y±1]` is not a `GE_2`-ring. -/
theorem not_isGE2Ring_bivariateLaurent_rat :
    ¬ Ring.IsGE2Ring ((ℚ[T;T⁻¹])[T;T⁻¹]) := by
  intro h
  rw [Ring.isGE2Ring_iff_elementaryGroup_eq_top] at h
  exact bivariateNonElemMatrix_two_rat_notMem_elementaryGroup (h ▸ Subgroup.mem_top _)

/-- Contrast with Figure `\label{fig:landscape}` at `(n, m) = (1, 0)`: the univariate Laurent ring
`ℚ[T;T⁻¹]` is a `GE_2`-ring, whereas the bivariate ring `(ℚ[T;T⁻¹])[T;T⁻¹]` is not. -/
theorem isGE2Ring_laurentPolynomial_rat_contrast :
    Ring.IsGE2Ring (LaurentPolynomial ℚ) :=
  Ring.isGE2Ring_laurentPolynomial_rat

/-- Example over a Laurent series field `k((t))` (`LaurentSeries k`): `k((t))[X±1,Y±1]` is not a
`GE_2`-ring. -/
theorem not_isGE2Ring_bivariateLaurent_laurentSeries (k : Type*) [Field k] :
    ¬ Ring.IsGE2Ring ((((LaurentSeries k)[T;T⁻¹])[T;T⁻¹])) :=
  not_isGE2Ring_bivariateLaurent_of_dvr (PowerSeries k) (LaurentSeries k)

/-- Example over a rational function field `k(t)` (`RatFunc k`, in particular `𝔽_p(t)`):
`k(t)[X±1,Y±1]` is not a `GE_2`-ring. -/
theorem not_isGE2Ring_bivariateLaurent_ratFunc (k : Type*) [Field k] :
    ¬ Ring.IsGE2Ring ((((RatFunc k)[T;T⁻¹])[T;T⁻¹])) := by
  let P : Ideal (Polynomial k) := Ideal.span {(Polynomial.X : Polynomial k)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hX0 : (Polynomial.X : Polynomial k) ∈ (⊥ : Ideal (Polynomial k)) :=
      hbot ▸ Ideal.subset_span rfl
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX0)
  let v : IsDedekindDomain.HeightOneSpectrum (Polynomial k) := ⟨P, hP_prime, hP_ne_bot⟩
  let _ : Algebra (Localization.AtPrime v.asIdeal) (RatFunc k) :=
    Localization.AtPrime.algebraOfIsFractionRing (K := RatFunc k) v.asIdeal
  let _ : IsFractionRing (Localization.AtPrime v.asIdeal) (RatFunc k) :=
    Localization.AtPrime.isFractionRing (K := RatFunc k) v.asIdeal
  let _ : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.isDiscreteValuationRing_localizationAtPrime v
  exact not_isGE2Ring_bivariateLaurent_of_dvr (Localization.AtPrime v.asIdeal) (RatFunc k)

/-- Example over the `p`-adic numbers `ℚ_p` (`Padic p`): `ℚ_p[X±1,Y±1]` is not a `GE_2`-ring. -/
theorem not_isGE2Ring_bivariateLaurent_padic (p : ℕ) [Fact p.Prime] :
    ¬ Ring.IsGE2Ring ((((ℚ_[p])[T;T⁻¹])[T;T⁻¹])) :=
  not_isGE2Ring_bivariateLaurent_of_dvr ℤ_[p] ℚ_[p]

end ConcreteExamples

section NonVacuity

/-- Joint satisfiability of all standing hypotheses and local paper assertions on a genuine domain
witness (`A = ℤ_{(2)}`, `F = ℚ`, `π = 2`, `K = FractionRing (ℚ[X±1,Y±1])`). -/
theorem standingHypotheses_nonvacuous :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A)
      (_ : Algebra A ℚ) (_ : IsFractionRing A ℚ) (π : A) (hπ : Irreducible π),
      let K := FractionRing ((ℚ[T;T⁻¹])[T;T⁻¹])
      let O :=
        (bivariateFracGaussValuation ((IsDiscreteValuationRing.maximalIdeal A).valuation ℚ)
          dvrValuation_supp_eq_bot K).valuationSubring
      bivariateNonElemMatrix (bivariateUniformizerUnit ℚ hπ) ∉
        elementaryGroup (Fin 2) ((ℚ[T;T⁻¹])[T;T⁻¹]) ∧
      bivariateFactorA ℚ K ∈ dvrIntegralSubgroup O K ∧
      bivariateFactorA ℚ K ∉
        ((SpecialLinearGroup.map (n := Fin 2)
          (algebraMap ((ℚ[T;T⁻¹])[T;T⁻¹]) K)).range : Set (SpecialLinearGroup (Fin 2) K)) *
        (dvrConjSubgroup O K (irreducible_bivariateValUniformizer ℚ hπ K).ne_zero :
          Set (SpecialLinearGroup (Fin 2) K)) ∧
      bivariateFactorB (bivariateUniformizerUnit ℚ hπ) K ∈
        dvrConjSubgroup O K (irreducible_bivariateValUniformizer ℚ hπ K).ne_zero ∧
      bivariateFactorB (bivariateUniformizerUnit ℚ hπ) K ∉ dvrIntegralSubgroup O K ∧
      Prime (bivariateC π : (A[T;T⁻¹])[T;T⁻¹]) ∧
      ¬ IsBezout (((A ⧸ Ideal.span ({π} : Set A))[T;T⁻¹])[T;T⁻¹]) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have h20 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.subset_span rfl
    exact (by decide : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp h20)
  let v : IsDedekindDomain.HeightOneSpectrum ℤ := ⟨P, hP_prime, hP_ne_bot⟩
  let _ : Algebra (Localization.AtPrime v.asIdeal) ℚ :=
    Localization.AtPrime.algebraOfIsFractionRing (K := ℚ) v.asIdeal
  let _ : IsFractionRing (Localization.AtPrime v.asIdeal) ℚ :=
    Localization.AtPrime.isFractionRing (K := ℚ) v.asIdeal
  let _ : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.isDiscreteValuationRing_localizationAtPrime v
  have hπ : Irreducible (2 : Localization.AtPrime v.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.irreducible_natCast_localizationAtPrime v Nat.prime_two
      (Ideal.subset_span rfl)
  let K := FractionRing ((ℚ[T;T⁻¹])[T;T⁻¹])
  refine ⟨Localization.AtPrime v.asIdeal, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (2 : Localization.AtPrime v.asIdeal), hπ, ?_⟩
  dsimp only
  exact ⟨bivariateNonElemMatrix_notMem_elementaryGroup hπ,
    bivariateFactorA_mem_dvrIntegralSubgroup,
    bivariateFactorA_notMem_range_mul_dvrConjSubgroup K hπ,
    bivariateFactorB_mem_dvrConjSubgroup hπ,
    bivariateFactorB_notMem_dvrIntegralSubgroup hπ,
    (bivariateLaurent_abramenko_conditions hπ).1,
    (bivariateLaurent_abramenko_conditions hπ).2.2.1⟩

end NonVacuity

end Papers.arxiv_2609_04275
