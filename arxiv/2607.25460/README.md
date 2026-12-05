# Initial algebras from constructive ordinals (`arXiv:2607.25460`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Benno van den Berg, *Initial algebras from constructive ordinals* (`arXiv:2607.25460`).

## Source & Attribution

- **Title**: *Initial algebras from constructive ordinals*
- **Author(s)**: Benno van den Berg
- **Copyright**: Copyright © 2026 Benno van den Berg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25460 (`arXiv:2607.25460`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of the compiled preprint (`ordinals.tex`, `arXiv:2607.25460`) are formalized in `namespace Papers.arxiv_2607_25460` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Constructive ordinals (`Ord.{u}`)**: Built as an extensional quotient of Aczel pre-sets (`PSet.{u}`), satisfying small-supremum induction (`Ord.induction`), the ancestor recursion law (`Ord.ancestors_sup`), ancestor extensionality (`Ord.ext`), and the decomposition of `sup` into successor `s` and joined supremum `⋎`.
- **Constructive Adámek theorems**: Proved without linearity of ordinals, trichotomy, or least-element principles for ordinary endofunctors `F` (Section 3), pointed endofunctors `(F, η)` (Section 4), and special endofunctors `(F, G, η, σ, τ)` (Section 5) via progressive iterations over `⇓ λ`.
- **Monadicity and constructive small object argument**: Beck's monadicity theorem (Appendix B) is proved for `Endofunctor.Algebra.forget F` (Corollary 3.11), `PointedAlgebra.forget F η` (Corollary 4.10), `SpecialAlgebra.forget F G η σ τ` (Corollary 5.9), and `RightLiftingAlg.forget A` for a small double functor `A : StrictDoubleFunctor J (SquareDouble C)` with `λ`-small object components (Theorem 6.2), producing Garner's algebraic weak factorization system `(L, R)` with mixed distributive law `L ∘ R ⟶ R ∘ L`.
- **Algebraic set theory equivalence**: Appendix A establishes both directions of the equivalence between constructive ordinals and initial ZF-algebras with a progressive successor in the sense of Joyal and Moerdijk.

## Formalization Notes

- **Inhabitedness of `⇓ λ` for monadicity and the small object argument** (`ordinals.tex:191`, `ordinals.tex:346`, `ordinals.tex:520`, `ordinals.tex:667`, `ordinals.tex:691`, `arXiv:2607.25460`): Definition 3.3 (, `ordinals.tex:191`) defines a limit ordinal `λ` by `∀ α < λ, ∀ β < λ, ∃ γ < λ, α < γ ∧ β < γ` without requiring `⇓ λ` to be inhabited (`∃ α, α < λ`). Under this literal definition, `λ = 0` (`Ord.zero`) vacuously satisfies `Ord.IsLimitOrdinal Ord.zero` (`isLimitOrdinal_zero`) with `IsEmpty (Ord.Downset Ord.zero)` (`isEmpty_downset_zero`). While the initial-algebra theorems (Theorems 3.2/3.10, 4.9, and 5.8) hold unconditionally at `λ = 0`, the step in Corollaries 3.11, 4.10, and 5.9 claiming that `X ↦ A ⨿ F X` preserves `⇓ λ`-colimits requires `Nonempty (Ord.Downset lam)` (since a constant functor `X ↦ A` does not preserve empty colimits unless `A` is initial). `Papers/arxiv_2607_25460/ZeroLimitCounterexamples.lean` proves under standard Lean axioms that all four literal statements fail at `λ = Ord.zero.{0}`:
  - Corollary 3.11 (, `ordinals.tex:346`): `Papers.arxiv_2607_25460.not_isRightAdjoint_forget_nonemptySubset` and `Papers.arxiv_2607_25460.not_monadicRightAdjoint_forget_nonemptySubset` (via `nonemptySubsetFunctor` on `Type 0`).
  - Corollary 4.10 (, `ordinals.tex:520`): `Papers.arxiv_2607_25460.not_isRightAdjoint_forget_pointed_nonemptySubset` and `Papers.arxiv_2607_25460.not_monadicRightAdjoint_forget_pointed_nonemptySubset`.
  - Corollary 5.9 (, `ordinals.tex:667`): `Papers.arxiv_2607_25460.not_isRightAdjoint_forget_special_nonemptySubset` and `Papers.arxiv_2607_25460.not_monadicRightAdjoint_forget_special_nonemptySubset`.
  - Theorem 6.2 (, `ordinals.tex:691`): `Papers.arxiv_2607_25460.not_exists_cofibrantlyGeneratedAWFS_zero` (on `ZeroCounterCatᵒᵖ` with `zcDoubleFunctor`).
  - Adding the sharp hypothesis `Nonempty (Ord.Downset lam)` restores Corollaries 3.11, 4.10, 5.9 (`monadicRightAdjoint_forget_algebra`, `monadicRightAdjoint_forget_pointedAlgebra`, `monadicRightAdjoint_forget_specialAlgebra`) and Theorem 6.2 (`exists_cofibrantlyGeneratedAWFS`), with concrete non-vacuity witness `exists_cofibrantlyGeneratedAWFS_emptyToUnit_omega_type` at `λ = Ord.omega.{0}`.

## Section-to-Module Map

| Source Section | Source Labels | Lean Module |
| :--- | :--- | :--- |
| Section 2 & Def. 3.3 (Theory of ordinals & limit ordinals) | , , , ,  | `Papers/arxiv_2607_25460/ConstructiveOrdinals.lean` |
| Section 3 (Initial algebras for endofunctors) | , , , , , , ,  | `Papers/arxiv_2607_25460/AdamekTheorem.lean` |
| Appendix B & Cor. 3.11 (Criteria for monadicity) | , ,  | `Papers/arxiv_2607_25460/Monadicity.lean` |
| Section 4 (Initial algebras for pointed endofunctors) | , , , , , , , ,  | `Papers/arxiv_2607_25460/PointedEndofunctor.lean` |
| Section 5 (Initial algebras for special endofunctors) | , , , , , , ,  | `Papers/arxiv_2607_25460/SpecialEndofunctor.lean` |
| Corollaries 4.10 & 5.9 (Monadicity of pointed/special algebras) | ,  | `Papers/arxiv_2607_25460/PointedSpecialMonadicity.lean` |
| Section 6 (`λ`-small objects & AWFS foundations) | ,  | `Papers/arxiv_2607_25460/AlgebraicWFS.lean` |
| Section 6 (Garner special-endofunctor presentation) |  | `Papers/arxiv_2607_25460/GarnerPresentation.lean` |
| Section 6 (`⇓ λ`-cocontinuity & monadicity) |  | `Papers/arxiv_2607_25460/GarnerCocontinuity.lean` |
| Section 6 (Constructive double-categorical small object argument) |  | `Papers/arxiv_2607_25460/SmallObjectArgument.lean` |
| Appendix A (Comparison with Algebraic Set Theory) | , , , , , ,  | `Papers/arxiv_2607_25460/AlgebraicSetTheory.lean` |
| Zero-ordinal boundary counterexamples | , , , ,  | `Papers/arxiv_2607_25460/ZeroLimitCounterexamples.lean` |
