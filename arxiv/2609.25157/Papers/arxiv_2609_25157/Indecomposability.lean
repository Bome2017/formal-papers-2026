module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Nikandish, "Ideal Structures in
   Idealizations and Cardinalities of Annihilating Ideals", arXiv:2609.25157,
   https://arxiv.org/abs/2609.25157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.DiscreteValuationRing.IdealLattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# General DVR Separation Criterion and Indecomposability of `ℝ⟦X⟧ ⋉ ℝ⟦X⟧`

This module formalizes Section 4 ("Further Remarks") of Reza Nikandish,
*Ideal Structures in Idealizations and Cardinalities of Annihilating Ideals* (`arXiv:2609.25157`),
establishing the general discrete valuation ring separation criterion and showing that the
trivial square-zero extension `TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧` is an indecomposable non-domain
counterexample to the Behboodi–Rakeei equicardinality property.

Specifically:
- Over any discrete valuation ring `D` with uncountable residue field
  (`ℵ₀ < #(IsLocalRing.ResidueField D)`), the idealization `TrivSqZeroExt D D` has countably
  infinite annihilating ideal family (`#(CommRing.annihilatingNonzeroProperIdeals _) = ℵ₀`),
  strictly fewer annihilating ideals than total nonzero proper ideals, is not an integral domain,
  violates `CommRing.BehboodiRakeeiProperty`, and admits no nontrivial direct product
  decomposition (`dvr_uncountable_residue_idealization_separation`).
- Because `ℝ⟦X⟧` is an integral domain, its only idempotents are `0` and `1`, so every idempotent
  of `TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧` is either `0` or `1` (`realPowerSeries_tsze_isIdempotentElem_iff`,
  `realPowerSeries_tsze_eq_zero_or_one_of_isIdempotentElem`).
- Consequently, `TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧` is indecomposable as a nontrivial direct product of
  rings (`realPowerSeries_tsze_indecomposable`), demonstrating that the failure of
  `CommRing.BehboodiRakeeiProperty` does not require decomposability
  (`exists_indecomposable_nonDomain_not_behboodiRakeeiProperty`).

## Main declarations

- `Papers.arxiv_2609_25157.dvr_uncountable_residue_idealization_separation`: simultaneous
  annihilator countability, ideal-lattice cardinality separation, non-domain status, failure of
  `CommRing.BehboodiRakeeiProperty`, and direct-product indecomposability of `TrivSqZeroExt D D`
  for any discrete valuation ring `D` with uncountable residue field.
- `Papers.arxiv_2609_25157.realPowerSeries_tsze_isIdempotentElem_iff`: full characterization
  `IsIdempotentElem e ↔ e = 0 ∨ e = 1` in `TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧`.
- `Papers.arxiv_2609_25157.realPowerSeries_tsze_eq_zero_or_one_of_isIdempotentElem`: idempotent
  rigidity in `TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧`.
- `Papers.arxiv_2609_25157.realPowerSeries_tsze_indecomposable`: nonexistence of a ring
  isomorphism `TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧ ≃+* A × B` for nontrivial rings `A` and `B`.
- `Papers.arxiv_2609_25157.exists_indecomposable_nonDomain_not_behboodiRakeeiProperty`:
  existence of an indecomposable commutative non-domain in `Type` violating
  `CommRing.BehboodiRakeeiProperty`.

## Source correspondence

- `counter_example3.tex`, Section 4 ("Further Remarks"):
  - General discrete valuation ring criterion: `dvr_uncountable_residue_idealization_separation`.
  - Idempotent rigidity of `ℝ[[t]] ⋉ ℝ[[t]]`: `realPowerSeries_tsze_isIdempotentElem_iff`,
    `realPowerSeries_tsze_eq_zero_or_one_of_isIdempotentElem`.
  - Direct-product indecomposability of `ℝ[[t]] ⋉ ℝ[[t]]`:
    `realPowerSeries_tsze_indecomposable`.
  - Indecomposable non-domain counterexample to the Behboodi–Rakeei property:
    `exists_indecomposable_nonDomain_not_behboodiRakeeiProperty`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

open Cardinal PaperLib PowerSeries

namespace Papers.arxiv_2609_25157

private lemma not_isDomain_trivSqZeroExt (D : Type u) [CommRing D] [Nontrivial D] :
    ¬ IsDomain (TrivSqZeroExt D D) := by
  intro hdom
  have hmul : (TrivSqZeroExt.inr (1 : D)) * (TrivSqZeroExt.inr (1 : D)) =
      (0 : TrivSqZeroExt D D) := by
    ext <;> simp
  have hzero : (TrivSqZeroExt.inr (1 : D)) = 0 := mul_self_eq_zero.mp hmul
  exact one_ne_zero (congrArg (TrivSqZeroExt.snd : TrivSqZeroExt D D → D) hzero)

/-- For any discrete valuation ring `D` whose residue field `IsLocalRing.ResidueField D` is
uncountable (`ℵ₀ < #(IsLocalRing.ResidueField D)`), the trivial square-zero extension
`TrivSqZeroExt D D` has countably infinite annihilating ideal family
`CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D D)` of cardinality `ℵ₀`, strictly fewer
annihilating ideals than total nonzero proper ideals, is not an integral domain, fails
`CommRing.BehboodiRakeeiProperty`, and admits no nontrivial direct product decomposition. -/
theorem dvr_uncountable_residue_idealization_separation (D : Type u) [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] (hres : ℵ₀ < #(IsLocalRing.ResidueField D)) :
    #(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D D)) = ℵ₀ ∧
      #(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D D)) <
        #(CommRing.nonzeroProperIdeals (TrivSqZeroExt D D)) ∧
      ¬ IsDomain (TrivSqZeroExt D D) ∧
      ¬ CommRing.BehboodiRakeeiProperty (TrivSqZeroExt D D) ∧
      ∀ (A B : Type v) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B],
        IsEmpty (TrivSqZeroExt D D ≃+* A × B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact IsDiscreteValuationRing.card_annihilatingNonzeroProperIdeals_trivSqZeroExt D
  · exact IsDiscreteValuationRing.card_annihilating_lt_card_nonzeroProperIdeals_trivSqZeroExt D hres
  · exact not_isDomain_trivSqZeroExt D
  · exact IsDiscreteValuationRing.not_behboodiRakeeiProperty_trivSqZeroExt D hres
  · intro A B _ _ _ _
    exact TrivSqZeroExt.not_ringEquiv_prod (fun _ ha ↦ IsIdempotentElem.iff_eq_zero_or_one.mp ha)

/-- An element `e` of the trivial square-zero extension `TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧` is idempotent if
and only if `e = 0` or `e = 1`. -/
theorem realPowerSeries_tsze_isIdempotentElem_iff (e : TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧) :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 := by
  refine ⟨TrivSqZeroExt.eq_zero_or_one_of_isIdempotentElem
    (fun _ ha ↦ IsIdempotentElem.iff_eq_zero_or_one.mp ha) e, ?_⟩
  rintro (rfl | rfl)
  · exact IsIdempotentElem.zero
  · exact IsIdempotentElem.one

/-- Every idempotent element of `TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧` is either `0` or `1`. -/
theorem realPowerSeries_tsze_eq_zero_or_one_of_isIdempotentElem
    (e : TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 :=
  (realPowerSeries_tsze_isIdempotentElem_iff e).mp he

/-- The trivial square-zero extension `TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧` admits no nontrivial direct
product decomposition `TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧ ≃+* A × B` with `Nontrivial A` and
`Nontrivial B`. -/
theorem realPowerSeries_tsze_indecomposable (A B : Type u) [Ring A] [Ring B]
    [Nontrivial A] [Nontrivial B] :
    IsEmpty (TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧ ≃+* A × B) :=
  CommRing.not_ringEquiv_prod_of_isIdempotentElem_eq_zero_or_one
    realPowerSeries_tsze_eq_zero_or_one_of_isIdempotentElem

/-- There exists a commutative ring `R` which is not an integral domain, admits no nontrivial
direct product decomposition `R ≃+* A × B` with `Nontrivial A` and `Nontrivial B`, and violates
`CommRing.BehboodiRakeeiProperty`, namely `TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧`. -/
theorem exists_indecomposable_nonDomain_not_behboodiRakeeiProperty :
    ∃ R : Type, ∃ _ : CommRing R,
      ¬ IsDomain R ∧
      (∀ (A B : Type) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B], IsEmpty (R ≃+* A × B)) ∧
      ¬ CommRing.BehboodiRakeeiProperty R := by
  have hres : ℵ₀ < #(IsLocalRing.ResidueField ℝ⟦X⟧) := by
    rw [Cardinal.mk_congr (PowerSeries.residueFieldOfPowerSeries (k := ℝ)).toEquiv,
      Cardinal.mk_real]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨_, _, hnotdom, hnotBR, hindecomp⟩ :=
    dvr_uncountable_residue_idealization_separation.{0, 0} ℝ⟦X⟧ hres
  exact ⟨TrivSqZeroExt ℝ⟦X⟧ ℝ⟦X⟧, inferInstance, hnotdom, hindecomp, hnotBR⟩

end Papers.arxiv_2609_25157
