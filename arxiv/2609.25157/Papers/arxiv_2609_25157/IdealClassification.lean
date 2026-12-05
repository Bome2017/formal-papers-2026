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

public import PaperLib.RingTheory.Ideal.TrivSqZeroExt.IdealStructure

/-!
# Ideal Classification and Annihilating Ideals in Idealizations

This module formalizes Section 2 of Reza Nikandish,
*Ideal Structures in Idealizations and Cardinalities of Annihilating Ideals* (`arXiv:2609.25157`),
under standard Lean axioms.

For a commutative ring `D` and a symmetric `D`-bimodule `M`, the trivial square-zero extension
`TrivSqZeroExt D M` (`D ⋉ M`) has underlying additive group `D ⊕ M` and multiplication
`(d, m) * (d', m') = (d * d', d • m' + d' • m)`. We formalize:
1. The square-zero augmentation ideal `0 ⋉ M = TrivSqZeroExt.kerIdeal D M`.
2. The complete classification of ideals of `TrivSqZeroExt D M` in terms of triples `(I, N, φ)`,
   where `I` is an ideal of `D`, `N` is a `D`-submodule of `M` satisfying `I • M ≤ N`, and
   `φ : I →ₗ[D] (M ⧸ N)` is a `D`-linear map.
3. The specialization to homogeneous ideals `I ⋉ N` when `φ = 0` and the left-multiplication
   closure criterion `I • M ≤ N`.
4. The characterization of nonzero proper ideals with nonzero annihilator `𝒜*(D ⋉ M)` when `D` is an
   integral domain and `M` is torsion-free, together with the general cardinality comparison
   criterion `#(𝒜*(D ⋉ M)) < #(ℐ*(D ⋉ M))`.

## Main declarations

- `Papers.arxiv_2609_25157.kerIdeal_eq_set`, `Papers.arxiv_2609_25157.kerIdeal_eq_set_inr`,
  `Papers.arxiv_2609_25157.kerIdeal_sq_zero`: coordinate characterizations and square-zero
  vanishing of `TrivSqZeroExt.kerIdeal D M`.
- `Papers.arxiv_2609_25157.ideal_existsUnique_graphHom`,
  `Papers.arxiv_2609_25157.graphIdeal_spec`, `Papers.arxiv_2609_25157.idealTripleEquiv`,
  `Papers.arxiv_2609_25157.ideal_classification`: existence, uniqueness, projection/kernel
  recovery, and full bijection classifying ideals of `TrivSqZeroExt D M`.
- `Papers.arxiv_2609_25157.homogeneous_subset_ideal_iff`,
  `Papers.arxiv_2609_25157.graphIdeal_zero_eq_homogeneous`: homogeneous subsets `I ⋉ N` and
  coincidence with `graphIdeal I N hIN 0`.
- `Papers.arxiv_2609_25157.annihilator_eq_zero_of_projIdeal_ne_bot`,
  `Papers.arxiv_2609_25157.annihilatingNonzeroProperIdeals_eq`,
  `Papers.arxiv_2609_25157.annihilatingNonzeroProperIdeals_eq_prodIdeal`: triviality of
  annihilators for non-kernel ideals and characterization of `𝒜*(D ⋉ M)` over a domain `D` and
  torsion-free module `M`.
- `Papers.arxiv_2609_25157.card_annihilating_lt_card_nonzeroProperIdeals`,
  `Papers.arxiv_2609_25157.card_annihilating_lt_card_nonzeroProperIdeals'`: general cardinality
  comparison criterion separating `#(𝒜*(D ⋉ M))` from `#(ℐ*(D ⋉ M))`.

## Source correspondence

- `counter_example3.tex` (Section 2):
  - Augmentation ideal `0 ⋉ M`: `kerIdeal_eq_set`, `kerIdeal_eq_set_inr`, `kerIdeal_sq_zero`.
  - Theorem `\label{thm:classification}`: `ideal_existsUnique_graphHom`, `graphIdeal_spec`,
    `idealTripleEquiv`, `ideal_classification`.
  - Remark `\label{rem:literature}`: `homogeneous_subset_ideal_iff`,
    `graphIdeal_zero_eq_homogeneous`.
  - Proposition `\label{prop:ann}`: `annihilator_eq_zero_of_projIdeal_ne_bot`,
    `annihilatingNonzeroProperIdeals_eq`, `annihilatingNonzeroProperIdeals_eq_prodIdeal`.
  - Proposition `\label{prop:criterion}`: `card_annihilating_lt_card_nonzeroProperIdeals`,
    `card_annihilating_lt_card_nonzeroProperIdeals'`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

open Cardinal PaperLib

namespace Papers.arxiv_2609_25157

section AugmentationIdeal

variable {D : Type u} {M : Type v} [CommRing D] [AddCommGroup M] [Module D M] [Module Dᵐᵒᵖ M]
  [IsCentralScalar D M]

/-- The augmentation ideal `0 ⋉ M` (`TrivSqZeroExt.kerIdeal D M`) has underlying set
`{x | x.fst = 0}`. -/
theorem kerIdeal_eq_set :
    (TrivSqZeroExt.kerIdeal D M : Set (TrivSqZeroExt D M)) = {x | x.fst = 0} := by
  ext x
  exact TrivSqZeroExt.mem_kerIdeal_iff

/-- The augmentation ideal `0 ⋉ M` (`TrivSqZeroExt.kerIdeal D M`) has underlying set
`{x | ∃ m : M, x = TrivSqZeroExt.inr m}`. -/
theorem kerIdeal_eq_set_inr :
    (TrivSqZeroExt.kerIdeal D M : Set (TrivSqZeroExt D M)) =
      {x | ∃ m : M, x = TrivSqZeroExt.inr m} := by
  ext x
  rw [SetLike.mem_coe, TrivSqZeroExt.mem_kerIdeal_iff_inr]
  exact ⟨fun hx ↦ ⟨x.snd, hx⟩, fun ⟨m, hm⟩ ↦ by subst hm; simp⟩

/-- The augmentation ideal `0 ⋉ M` (`TrivSqZeroExt.kerIdeal D M`) is a square-zero ideal. -/
theorem kerIdeal_sq_zero :
    TrivSqZeroExt.kerIdeal D M * TrivSqZeroExt.kerIdeal D M = ⊥ :=
  TrivSqZeroExt.kerIdeal_mul_kerIdeal D M

end AugmentationIdeal

section Classification

variable {D : Type u} {M : Type v} [CommRing D] [AddCommGroup M] [Module D M] [Module Dᵐᵒᵖ M]
  [IsCentralScalar D M]

/-- For any ideal `J` of `TrivSqZeroExt D M`, setting `I := TrivSqZeroExt.projIdeal J` and
`N := TrivSqZeroExt.kerSubmodule J`, we have `∀ d ∈ I, ∀ m : M, d • m ∈ N` and there exists a
unique `D`-linear map `φ : I →ₗ[D] (M ⧸ N)` such that `J` consists of all `(d, m)` with `d ∈ I`
and `m + N = φ d`. -/
theorem ideal_existsUnique_graphHom (J : Ideal (TrivSqZeroExt D M)) :
    (∀ d ∈ TrivSqZeroExt.projIdeal J, ∀ m : M, d • m ∈ TrivSqZeroExt.kerSubmodule J) ∧
      ∃! φ : TrivSqZeroExt.projIdeal J →ₗ[D] (M ⧸ TrivSqZeroExt.kerSubmodule J),
        (J : Set (TrivSqZeroExt D M)) =
          {x | ∃ hx : x.fst ∈ TrivSqZeroExt.projIdeal J,
            Submodule.Quotient.mk x.snd = φ ⟨x.fst, hx⟩} := by
  refine ⟨fun _ hd m ↦ TrivSqZeroExt.smul_mem_kerSubmodule J hd m,
    TrivSqZeroExt.idealGraphHom J, Set.ext (TrivSqZeroExt.mem_ideal_iff_idealGraphHom J), ?_⟩
  intro φ hφ
  exact TrivSqZeroExt.eq_idealGraphHom_of_forall_mem_iff J φ fun x ↦ Set.ext_iff.mp hφ x

/-- Conversely, every triple `(I, N, φ)` with `I : Ideal D`, `N : Submodule D M`,
`hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N`, and `φ : I →ₗ[D] (M ⧸ N)` determines the ideal
`J_φ := TrivSqZeroExt.graphIdeal I N hIN φ` whose underlying set is
`{x | ∃ hx : x.fst ∈ I, Submodule.Quotient.mk x.snd = φ ⟨x.fst, hx⟩}`, whose projection onto `D`
is `I`, and whose kernel submodule in `M` is `N`. -/
theorem graphIdeal_spec (I : Ideal D) (N : Submodule D M)
    (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N) (φ : I →ₗ[D] (M ⧸ N)) :
    (TrivSqZeroExt.graphIdeal I N hIN φ : Set (TrivSqZeroExt D M)) =
        {x | ∃ hx : x.fst ∈ I, Submodule.Quotient.mk x.snd = φ ⟨x.fst, hx⟩} ∧
      TrivSqZeroExt.projIdeal (TrivSqZeroExt.graphIdeal I N hIN φ) = I ∧
      TrivSqZeroExt.kerSubmodule (TrivSqZeroExt.graphIdeal I N hIN φ) = N :=
  ⟨TrivSqZeroExt.graphIdeal_def I N hIN φ,
   TrivSqZeroExt.projIdeal_graphIdeal I N hIN φ,
   TrivSqZeroExt.kerSubmodule_graphIdeal I N hIN φ⟩

/-- Bijection between ideals of `TrivSqZeroExt D M` and triples `(I, N, φ)` where `I` is an ideal
of `D`, `N` is a `D`-submodule of `M` satisfying `∀ d ∈ I, ∀ m : M, d • m ∈ N`, and
`φ : I →ₗ[D] (M ⧸ N)`. -/
noncomputable def idealTripleEquiv :
    Ideal (TrivSqZeroExt D M) ≃
      Σ p : {p : Ideal D × Submodule D M // ∀ d ∈ p.1, ∀ m : M, d • m ∈ p.2},
        (↥p.1.1 →ₗ[D] (M ⧸ p.1.2)) :=
  TrivSqZeroExt.idealTripleEquiv

/-- Definitional unfolding of `Papers.arxiv_2609_25157.idealTripleEquiv`. -/
theorem idealTripleEquiv_def :
    idealTripleEquiv (D := D) (M := M) = TrivSqZeroExt.idealTripleEquiv :=
  rfl

/-- Applying `Papers.arxiv_2609_25157.idealTripleEquiv` to an ideal `J` produces the triple
`(TrivSqZeroExt.projIdeal J, TrivSqZeroExt.kerSubmodule J, TrivSqZeroExt.idealGraphHom J)`. -/
@[simp, grind =]
theorem idealTripleEquiv_apply (J : Ideal (TrivSqZeroExt D M)) :
    idealTripleEquiv J =
      ⟨⟨(TrivSqZeroExt.projIdeal J, TrivSqZeroExt.kerSubmodule J),
        fun _ hd m ↦ TrivSqZeroExt.smul_mem_kerSubmodule J hd m⟩,
       TrivSqZeroExt.idealGraphHom J⟩ :=
  rfl

/-- Applying the inverse of `Papers.arxiv_2609_25157.idealTripleEquiv` to a triple `(I, N, φ)`
produces `TrivSqZeroExt.graphIdeal I N hIN φ`. -/
@[simp, grind =]
theorem idealTripleEquiv_symm_apply
    (t : Σ p : {p : Ideal D × Submodule D M // ∀ d ∈ p.1, ∀ m : M, d • m ∈ p.2},
      (↥p.1.1 →ₗ[D] (M ⧸ p.1.2))) :
    (idealTripleEquiv (D := D) (M := M)).symm t =
      TrivSqZeroExt.graphIdeal t.1.1.1 t.1.1.2 t.1.2 t.2 :=
  rfl

/-- Complete classification of ideals of the idealization `TrivSqZeroExt D M`: every ideal `J`
uniquely determines `(I, N, φ)` with `I = TrivSqZeroExt.projIdeal J`,
`N = TrivSqZeroExt.kerSubmodule J`, `I • M ≤ N`, and `φ : I →ₗ[D] (M ⧸ N)` representing `J` as a
graph; conversely every such triple `(I, N, φ)` defines an ideal `J_φ` with projection `I` and
kernel submodule `N`, establishing a bijection between ideals of `TrivSqZeroExt D M` and such
triples. -/
theorem ideal_classification :
    (∀ J : Ideal (TrivSqZeroExt D M),
      (∀ d ∈ TrivSqZeroExt.projIdeal J, ∀ m : M, d • m ∈ TrivSqZeroExt.kerSubmodule J) ∧
        ∃! φ : TrivSqZeroExt.projIdeal J →ₗ[D] (M ⧸ TrivSqZeroExt.kerSubmodule J),
          (J : Set (TrivSqZeroExt D M)) =
            {x | ∃ hx : x.fst ∈ TrivSqZeroExt.projIdeal J,
              Submodule.Quotient.mk x.snd = φ ⟨x.fst, hx⟩}) ∧
    (∀ (I : Ideal D) (N : Submodule D M) (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N)
        (φ : I →ₗ[D] (M ⧸ N)),
      (TrivSqZeroExt.graphIdeal I N hIN φ : Set (TrivSqZeroExt D M)) =
          {x | ∃ hx : x.fst ∈ I, Submodule.Quotient.mk x.snd = φ ⟨x.fst, hx⟩} ∧
        TrivSqZeroExt.projIdeal (TrivSqZeroExt.graphIdeal I N hIN φ) = I ∧
        TrivSqZeroExt.kerSubmodule (TrivSqZeroExt.graphIdeal I N hIN φ) = N) ∧
    Nonempty
      (Ideal (TrivSqZeroExt D M) ≃
        Σ p : {p : Ideal D × Submodule D M // ∀ d ∈ p.1, ∀ m : M, d • m ∈ p.2},
          (↥p.1.1 →ₗ[D] (M ⧸ p.1.2))) :=
  ⟨ideal_existsUnique_graphHom, graphIdeal_spec, ⟨idealTripleEquiv⟩⟩

end Classification

section HomogeneousIdeals

variable {D : Type u} {M : Type v} [CommRing D] [AddCommGroup M] [Module D M] [Module Dᵐᵒᵖ M]
  [IsCentralScalar D M]

/-- For an ideal `I` of `D` and a `D`-submodule `N` of `M`, the homogeneous subset
`{x : TrivSqZeroExt D M | x.fst ∈ I ∧ x.snd ∈ N}` is closed under left multiplication by all
elements of `TrivSqZeroExt D M` if and only if `∀ d ∈ I, ∀ m : M, d • m ∈ N`. -/
theorem homogeneous_subset_ideal_iff (I : Ideal D) (N : Submodule D M) :
    (∀ c x : TrivSqZeroExt D M,
      x ∈ ({x : TrivSqZeroExt D M | x.fst ∈ I ∧ x.snd ∈ N} : Set (TrivSqZeroExt D M)) →
      c * x ∈ ({x : TrivSqZeroExt D M | x.fst ∈ I ∧ x.snd ∈ N} : Set (TrivSqZeroExt D M))) ↔
      ∀ d ∈ I, ∀ m : M, d • m ∈ N := by
  constructor
  · intro h d hd m
    have hinl :
        (TrivSqZeroExt.inl d : TrivSqZeroExt D M) ∈
          ({x : TrivSqZeroExt D M | x.fst ∈ I ∧ x.snd ∈ N} : Set (TrivSqZeroExt D M)) :=
      ⟨by simpa using hd, by simp⟩
    have hmul := h (TrivSqZeroExt.inr m) (TrivSqZeroExt.inl d) hinl
    have hsnd : (TrivSqZeroExt.inr m * TrivSqZeroExt.inl d : TrivSqZeroExt D M).snd ∈ N := hmul.2
    have heq : (TrivSqZeroExt.inr m * TrivSqZeroExt.inl d : TrivSqZeroExt D M).snd = d • m := by
      simp [op_smul_eq_smul]
    rwa [heq] at hsnd
  · intro hIN c x hx
    rw [Set.mem_ofPred_eq, ← TrivSqZeroExt.mem_prodIdeal_iff (hJN := hIN)] at hx ⊢
    exact (TrivSqZeroExt.prodIdeal I N hIN).mul_mem_left c hx

/-- When `φ = 0`, `TrivSqZeroExt.graphIdeal I N hIN 0` coincides with the homogeneous split ideal
`TrivSqZeroExt.prodIdeal I N hIN`. -/
theorem graphIdeal_zero_eq_homogeneous (I : Ideal D) (N : Submodule D M)
    (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N) :
    TrivSqZeroExt.graphIdeal I N hIN 0 = TrivSqZeroExt.prodIdeal I N hIN :=
  TrivSqZeroExt.graphIdeal_zero_eq_prodIdeal I N hIN

end HomogeneousIdeals

section AnnihilatingIdeals

variable {D : Type u} {M : Type v} [CommRing D] [AddCommGroup M] [Module D M] [Module Dᵐᵒᵖ M]
  [IsCentralScalar D M]

/-- If `D` is an integral domain and `M` is a torsion-free `D`-module, any ideal `J` of
`TrivSqZeroExt D M` whose projection `TrivSqZeroExt.projIdeal J` onto `D` is nonzero has trivial
annihilator `J.annihilator = ⊥`. -/
theorem annihilator_eq_zero_of_projIdeal_ne_bot [IsDomain D] [Module.IsTorsionFree D M]
    {J : Ideal (TrivSqZeroExt D M)} (hJ : TrivSqZeroExt.projIdeal J ≠ ⊥) :
    J.annihilator = ⊥ :=
  TrivSqZeroExt.annihilator_eq_bot_of_projIdeal_ne_bot hJ

/-- If `D` is an integral domain and `M` is a torsion-free `D`-module, the nonzero proper ideals of
`TrivSqZeroExt D M` with nonzero annihilator are precisely those of the form `0 ⋉ N`
(`TrivSqZeroExt.graphIdeal ⊥ N (TrivSqZeroExt.bot_smul_mem N) 0`) for nonzero `D`-submodules `N` of
`M`. -/
theorem annihilatingNonzeroProperIdeals_eq [IsDomain D] [Module.IsTorsionFree D M] :
    CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M) =
      {J | ∃ N : Submodule D M,
        N ≠ ⊥ ∧ J = TrivSqZeroExt.graphIdeal ⊥ N (TrivSqZeroExt.bot_smul_mem N) 0} :=
  TrivSqZeroExt.annihilatingNonzeroProperIdeals_eq

/-- If `D` is an integral domain and `M` is a torsion-free `D`-module, the nonzero proper ideals of
`TrivSqZeroExt D M` with nonzero annihilator are precisely the homogeneous split ideals
`TrivSqZeroExt.prodIdeal ⊥ N (TrivSqZeroExt.bot_smul_mem N)` for nonzero `D`-submodules `N` of `M`.
-/
theorem annihilatingNonzeroProperIdeals_eq_prodIdeal [IsDomain D] [Module.IsTorsionFree D M] :
    CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M) =
      {J | ∃ N : Submodule D M,
        N ≠ ⊥ ∧ J = TrivSqZeroExt.prodIdeal ⊥ N (TrivSqZeroExt.bot_smul_mem N)} := by
  rw [annihilatingNonzeroProperIdeals_eq]
  ext J
  simp [TrivSqZeroExt.graphIdeal_zero_eq_prodIdeal]

end AnnihilatingIdeals

section CardinalityCriterion

/-- Universe-polymorphic cardinality criterion: for an integral domain `D : Type u` and a
torsion-free `D`-module `M : Type v`, if there exist an ideal `I` of `D` and a `D`-submodule `N` of
`M` with `I ≠ ⊥`, `I ≠ ⊤`, `∀ d ∈ I, ∀ m : M, d • m ∈ N`, and
`Cardinal.lift.{u} #{N' : Submodule D M // N' ≠ ⊥} < #(I →ₗ[D] (M ⧸ N))`, then
`#(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M))` is strictly less than
`#(CommRing.nonzeroProperIdeals (TrivSqZeroExt D M))`. -/
theorem card_annihilating_lt_card_nonzeroProperIdeals {D : Type u} {M : Type v}
    [CommRing D] [IsDomain D] [AddCommGroup M] [Module D M] [Module Dᵐᵒᵖ M]
    [IsCentralScalar D M] [Module.IsTorsionFree D M]
    (I : Ideal D) (N : Submodule D M) (hI_bot : I ≠ ⊥) (hI_top : I ≠ ⊤)
    (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N)
    (hcard : Cardinal.lift.{u} #{N' : Submodule D M // N' ≠ ⊥} < #(I →ₗ[D] (M ⧸ N))) :
    #(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)) <
      #(CommRing.nonzeroProperIdeals (TrivSqZeroExt D M)) :=
  TrivSqZeroExt.card_annihilating_lt_card_nonzeroProperIdeals I N hI_bot hI_top hIN hcard

/-- Same-universe cardinality criterion: for an integral domain `D : Type u` and a torsion-free
`D`-module `M : Type u`, if there exist an ideal `I` of `D` and a `D`-submodule `N` of `M` with
`I ≠ ⊥`, `I ≠ ⊤`, `∀ d ∈ I, ∀ m : M, d • m ∈ N`, and
`#{N' : Submodule D M // N' ≠ ⊥} < #(I →ₗ[D] (M ⧸ N))`, then
`#(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M))` is strictly less than
`#(CommRing.nonzeroProperIdeals (TrivSqZeroExt D M))`. -/
theorem card_annihilating_lt_card_nonzeroProperIdeals' {D M : Type u}
    [CommRing D] [IsDomain D] [AddCommGroup M] [Module D M] [Module Dᵐᵒᵖ M]
    [IsCentralScalar D M] [Module.IsTorsionFree D M]
    (I : Ideal D) (N : Submodule D M) (hI_bot : I ≠ ⊥) (hI_top : I ≠ ⊤)
    (hIN : ∀ d ∈ I, ∀ m : M, d • m ∈ N)
    (hcard : #{N' : Submodule D M // N' ≠ ⊥} < #(I →ₗ[D] (M ⧸ N))) :
    #(CommRing.annihilatingNonzeroProperIdeals (TrivSqZeroExt D M)) <
      #(CommRing.nonzeroProperIdeals (TrivSqZeroExt D M)) :=
  TrivSqZeroExt.card_annihilating_lt_card_nonzeroProperIdeals' I N hI_bot hI_top hIN hcard

end CardinalityCriterion

end Papers.arxiv_2609_25157
