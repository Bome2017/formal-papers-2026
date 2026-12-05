module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuolin Liu, Salvatore Tringali,
   "Kobayashi's problem for power semigroups of inverse semigroups", arXiv:2610.29525,
   https://arxiv.org/abs/2610.29525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29525.Localizers
public import Papers.arxiv_2610_29525.Infinitary
public import Papers.arxiv_2610_29525.Finitary

/-!
# Kobayashi's Problem for Power Semigroups of Inverse Semigroups

This umbrella module exports the complete Lean 4 formalization of Shuolin Liu and Salvatore
Tringali, *"Kobayashi's problem for power semigroups of inverse semigroups"*
(`arXiv:2610.29525`, submitted 2026-10-21), proved in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **`Papers.arxiv_2610_29525.Localizers` (Sections 1–3)**:
   - Augmentations of semigroup isomorphisms (`augmentation`, `finAugmentation`), Tamura–Shafer
     and Kobayashi global determination predicates (`IsGloballyDetermined`,
     `IsStronglyGloballyDetermined`, `IsFinitaryGloballyDetermined`,
     `IsFinitaryStronglyGloballyDetermined`), hereditary and union-closed power-semigroup families
     (`IsHereditary`, `IsUnionClosed`).
   - Semigroup localizers (`lLoc`, `rLoc`, `Loc`) and fixed-point sets (`lFix`, `rFix`, `Fix`),
     isomorphism equivariance (`iso_preserve_lLoc`, `iso_preserve_rLoc`, `iso_preserve_Loc`),
     localizer absorption (`prop_localizer_and_inclusion`, `prop_localizer_and_inclusion_right`),
     gauge antitonicity (`rem_two_gauge_functions_eq`, `rem_two_gauge_functions_mono`),
     hereditariness (`prop_localizer_and_inclusion_hereditary`,
     `cor_localizer_and_inclusion_hereditary`), sharpness counterexamples
     (`example_non_union_closed_localizer`, `example_non_monotone_gauge_localizer`), right-zero
     band rigidity (`prop_key_property_of_left_localizers`, `cor_key_property_of_left_localizers`),
     singleton idempotent collapse (`prop_key_property_of_localizers`,
     `cor_key_property_of_localizers`), and uniqueness (`lem_uniqueness_of_localizing_idempotent`).
2. **`Papers.arxiv_2610_29525.Infinitary` (Section 4)**:
   - Existence of two-sided localizers at idempotents in inverse semigroups
     (`lem_localizers_in_power_semigroups_of_semilattices`), strict-inclusion counterexample on the
     three-element semilattice (`example_strict_inclusion_in_localizer`), sandwich-product
     singleton extraction (`rem_singleton_from_sandwich_product`), singleton homomorphism extension
     for regular semigroups (`prop_singleton_idempotents_and_regularity`), and affirmative solutions
     to Kobayashi's problem and the Tamura–Shafer problem for large power semigroups of inverse
     semigroups (`thm_kobayashi_theorem`, `cor_kobayashi_theorem`,
     `cor_tamura_shafer_inverse_semigroups`).
3. **`Papers.arxiv_2610_29525.Finitary` (Section 5 and Intended-Domain Witnesses)**:
   - Finite localizer separation (`lem_finite_separation`), finitary Kobayashi theorem for inverse
     semigroups (`thm_finitary_kobayashi_theorem`, `cor_finitary_kobayashi_for_inverse_semigroups`,
     `cor_finitary_tamura_shafer_for_inverse_semigroups`), and non-vacuity witnesses on the
     infinite non-Clifford Brandt semigroup `Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)`
     (`brandtFlip`, `brandtIntFin2_kobayashi_witness`, `brandtIntFin2_finitary_kobayashi_witness`).

## Source correspondence

- `main.tex` (compiled sections `sec_01.tex` through `sec_05.tex`,
  stopping at `\end{document}`):
  - Problem 1.1: `tamura_shafer_problem_inverse_semigroups`
  - Problem 1.2: `kobayashi_problem_inverse_semigroups`
  - Problem 1.3(i):
    `finitary_tamura_shafer_problem_inverse_semigroups`
  - Problem 1.3(ii):
    `finitary_kobayashi_problem_inverse_semigroups`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29525

universe u

/-- Affirmative solution to Kobayashi's problem for the class of inverse semigroups: every
isomorphism $\mathcal{P}(H) \simeq^\ast \mathcal{P}(K)$ between the large power semigroups of
inverse semigroups $H$ and $K$ maps singletons bijectively onto singletons. -/
theorem kobayashi_problem_inverse_semigroups :
    IsStronglyGloballyDetermined (Semigroup.HasUniqueInverses.{u}) := by
  intro H K _ _ hH hK Φ
  let instH : InverseSemigroup H := Semigroup.HasUniqueInverses.toInverseSemigroup hH
  let instK : InverseSemigroup K := Semigroup.HasUniqueInverses.toInverseSemigroup hK
  exact @cor_kobayashi_theorem H K instH instK Φ

/-- Affirmative solution to the Tamura–Shafer problem for the class of inverse semigroups: the
class of inverse semigroups is globally determined. -/
theorem tamura_shafer_problem_inverse_semigroups :
    IsGloballyDetermined (Semigroup.HasUniqueInverses.{u}) :=
  kobayashi_problem_inverse_semigroups.isGloballyDetermined

/-- Affirmative solution to the finitary Kobayashi problem for the class of inverse semigroups:
every isomorphism $\mathcal{P}_{\mathrm{fin}}(H) \simeq^\ast \mathcal{P}_{\mathrm{fin}}(K)$ between
the finitary power semigroups of inverse semigroups $H$ and $K$ maps singletons bijectively onto
singletons. -/
theorem finitary_kobayashi_problem_inverse_semigroups :
    IsFinitaryStronglyGloballyDetermined (Semigroup.HasUniqueInverses.{u}) := by
  intro H K _ _ hH hK Φ
  let instH : InverseSemigroup H := Semigroup.HasUniqueInverses.toInverseSemigroup hH
  let instK : InverseSemigroup K := Semigroup.HasUniqueInverses.toInverseSemigroup hK
  exact @cor_finitary_kobayashi_for_inverse_semigroups H K instH instK Φ

/-- Affirmative solution to the finitary Tamura–Shafer problem for the class of inverse semigroups:
the class of inverse semigroups is finitary globally determined. -/
theorem finitary_tamura_shafer_problem_inverse_semigroups :
    IsFinitaryGloballyDetermined (Semigroup.HasUniqueInverses.{u}) :=
  finitary_kobayashi_problem_inverse_semigroups.isFinitaryGloballyDetermined

end Papers.arxiv_2610_29525
