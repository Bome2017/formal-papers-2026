module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ao Xiao, "Positive solutions to
   semipositone problems with mean curvature operator in Minkowski space", arXiv:2608.05711,
   https://arxiv.org/abs/2608.05711v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ao Xiao, "Positive solutions to semipositone
problems with mean curvature operator in Minkowski space", arXiv:2608.05711 (v1),
https://arxiv.org/abs/2608.05711v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2608_05711/README.md.
-/

public import Papers.arxiv_2608_05711.ExamplesAndErrata
public import Papers.arxiv_2608_05711.MainTheorems

/-!
# Application of Theorem 1.1 to Example 3.1

This module combines the verified hypotheses of Example 3.1 (`ExamplesAndErrata`) with Theorem 1.1
(`MainTheorems`) to deduce the existence of at least one positive classical solution to the
sign-changing Minkowski mean-curvature boundary value problem `(3.27)` under standard Lean axioms,
following Section 3 (`lines 682–779`) of Ao Xiao, *Positive solutions to semipositone problems
with mean curvature operator in Minkowski space* (`arXiv:2608.05711v1`,
https://arxiv.org/abs/2608.05711v1).

## Main declarations

* `example31_exists_positive_solution`: existence of a positive classical solution to `(3.27)` for
  the sign-changing nonlinearity `example31F`.

## Source correspondence

* Section 3, Example 3.1 (`(3.27)` and lines 777–779): `example31_exists_positive_solution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_05711

/-- Existence of at least one positive classical solution to the sign-changing Minkowski
mean-curvature mixed boundary value problem `(3.27)` in Example 3.1, deduced by applying
Theorem 1.1 (`exists_positiveMinkowskiMixedSol_of_originSuperlinear_unitSublinear`). -/
theorem example31_exists_positive_solution :
    ∃ u : ℝ → ℝ, IsPositiveMinkowskiMixedSol example31F u :=
  exists_positiveMinkowskiMixedSol_of_originSuperlinear_unitSublinear
    isSemipositoneNonlinearity_example31F
    hasOriginSuperlinearBound_example31F
    hasUnitSublinearBound_example31F
    (ρ := 9 / 10) ⟨by norm_num, by norm_num⟩
    example31_eig_b0_lt
    example31_eig_b1_gt
    (C₀ := 231 / 1000) (by norm_num)
    example31_offset_bound
    example31_ineq_15

end Papers.arxiv_2608_05711

end
