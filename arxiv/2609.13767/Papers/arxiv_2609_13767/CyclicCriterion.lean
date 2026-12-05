module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Plakosh, O. O. Pypka, "Dedekind
   Poisson Algebras over Arbitrary Fields", arXiv:2609.13767, https://arxiv.org/abs/2609.13767.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonUnitalPoisson.Basic
public import PaperLib.Algebra.NonUnitalPoisson.Structure

/-!
# Preliminaries and the Cyclic Criterion (Section 2)

Formalization of Section 2 of *Dedekind Poisson Algebras over
Arbitrary Fields* (`arXiv:2609.13767`) by A. I. Plakosh and O. O. Pypka.

## Main declarations

- `Papers.arxiv_2609_13767.lemma_p2_and_ann_isNonUnitalPoissonIdeal`: $P^2$ and
  $\mathrm{Ann}(P(+,\cdot))$ are Poisson ideals of every Poisson algebra $P$.
- `Papers.arxiv_2609_13767.prop_one_generated`: every one-generated Poisson subalgebra
  $\langle a\rangle_P$ equals $\mathrm{span}_F\{a, a^2, a^3, \ldots\}$ and has trivial Lie bracket.
- `Papers.arxiv_2609_13767.lemma_cyclic_criterion`: a Poisson algebra $P$ is Dedekind iff every
  cyclic Poisson subalgebra $\langle a\rangle_P$ is a Poisson ideal.
- `Papers.arxiv_2609_13767.lemma_quotients`: quotients of Dedekind Poisson algebras by Poisson
  ideals are Dedekind.
- `Papers.arxiv_2609_13767.prop_derived_in_square`: every Dedekind Poisson algebra satisfies
  $[P, P] \subseteq P^2$.
- `Papers.arxiv_2609_13767.cor_p2_zero`: if $P$ is Dedekind and $P^2 = 0$, then $[P, P] = 0$.

## Source correspondence

From `dedekind_poisson_algebras.tex`:
- `\label{def:dedekind}`: `LinearMap.IsDedekindPoisson`.
- `\label{lem:p2-ann}`: `Papers.arxiv_2609_13767.lemma_p2_and_ann_isNonUnitalPoissonIdeal`.
- `\label{prop:one-generated}`: `Papers.arxiv_2609_13767.prop_one_generated`.
- `\label{lem:cyclic-criterion}`: `Papers.arxiv_2609_13767.lemma_cyclic_criterion`.
- `\label{lem:quotients}`: `Papers.arxiv_2609_13767.lemma_quotients`.
- `\label{prop:derived-in-square}`: `Papers.arxiv_2609_13767.prop_derived_in_square`.
- `\label{cor:p2zero}`: `Papers.arxiv_2609_13767.cor_p2_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13767

section BasicIdealsAndOneGenerated

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [SMulCommClass F P P]

/-- For every Poisson algebra `P` over an arbitrary field `F`, both `P^2`
(`NonAssocAlgebra.squareSubmodule F P`) and `Ann(P(+,\cdot))` (`NonAssocAlgebra.annihilator F P`)
are Poisson ideals of `P`. -/
theorem lemma_p2_and_ann_isNonUnitalPoissonIdeal {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) :
    B.IsNonUnitalPoissonIdeal (NonAssocAlgebra.squareSubmodule F P) ∧
      B.IsNonUnitalPoissonIdeal (NonAssocAlgebra.annihilator F P) :=
  ⟨hB.isNonUnitalPoissonIdeal_squareSubmodule, hB.isNonUnitalPoissonIdeal_annihilator⟩

/-- For every element `a : P` of a Poisson algebra `(P, B)`, the one-generated Poisson subalgebra
`B.poissonAdjoin {a}` equals `span_F {a, a^2, a^3, ...}` and satisfies
`[⟨a⟩_P, ⟨a⟩_P] = 0`. -/
theorem prop_one_generated {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket) (a : P) :
    B.poissonAdjoin {a} =
        Submodule.span F {z : P | ∃ n ≥ 1, NonAssocAlgebra.principalPow a n = z} ∧
      ∀ x ∈ B.poissonAdjoin {a}, ∀ y ∈ B.poissonAdjoin {a}, B x y = 0 :=
  ⟨hB.poissonAdjoin_singleton_eq_span_principalPow a,
   fun _ hx _ hy ↦ hB.apply_eq_zero_of_mem_poissonAdjoin_singleton a hx hy⟩

end BasicIdealsAndOneGenerated

section CyclicAndQuotient

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]

/-- **Cyclic criterion**: a Poisson algebra `(P, B)` is Dedekind if and only if every cyclic
Poisson subalgebra `B.poissonAdjoin {a}` is a Poisson ideal of `P`. -/
theorem lemma_cyclic_criterion (B : P →ₗ[F] P →ₗ[F] P) :
    B.IsDedekindPoisson ↔ ∀ a : P, B.IsNonUnitalPoissonIdeal (B.poissonAdjoin {a}) :=
  LinearMap.isDedekindPoisson_iff_forall_poissonAdjoin_singleton B

/-- If `(P, B)` is a Dedekind Poisson algebra and `I` is a Poisson ideal of `P`, then `P ⧸ I`
with the quotient Poisson bracket is a Dedekind Poisson algebra. -/
theorem lemma_quotients {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) (I : Submodule F P) (hI : B.IsNonUnitalPoissonIdeal I) :
    (hB.quotient hI.toTwoSidedIdeal
        (fun x y hy ↦ hI.mem_toTwoSidedIdeal.mpr
          (hI.2 x y (hI.mem_toTwoSidedIdeal.mp hy)))).IsNonUnitalPoissonBracket ∧
      (hB.quotient hI.toTwoSidedIdeal
        (fun x y hy ↦ hI.mem_toTwoSidedIdeal.mpr
          (hI.2 x y (hI.mem_toTwoSidedIdeal.mp hy)))).IsDedekindPoisson :=
  ⟨hB.isNonUnitalPoissonBracket_quotient hI.toTwoSidedIdeal
      (fun x y hy ↦ hI.mem_toTwoSidedIdeal.mpr (hI.2 x y (hI.mem_toTwoSidedIdeal.mp hy))),
    hD.quotient hB I hI⟩

end CyclicAndQuotient

section DerivedInclusion

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P] [SMulCommClass F P P]

/-- Every Dedekind Poisson algebra `(P, B)` over an arbitrary field `F` satisfies
`[P, P] ≤ P^2`. -/
theorem prop_derived_in_square {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) :
    B.derivedSubmodule ≤ NonAssocAlgebra.squareSubmodule F P :=
  hD.derivedSubmodule_le_squareSubmodule hB

/-- If `(P, B)` is Dedekind and `P^2 = 0`, then `[P, P] = 0` (and `B x y = 0` for all `x, y`). -/
theorem cor_p2_zero {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) (hsq : NonAssocAlgebra.squareSubmodule F P = ⊥) :
    B.derivedSubmodule = ⊥ ∧ ∀ x y : P, B x y = 0 := by
  have hbot := hD.derivedSubmodule_eq_bot_of_squareSubmodule_eq_bot hB hsq
  exact ⟨hbot, LinearMap.derivedSubmodule_eq_bot_iff.mp hbot⟩

end DerivedInclusion

end Papers.arxiv_2609_13767

end
