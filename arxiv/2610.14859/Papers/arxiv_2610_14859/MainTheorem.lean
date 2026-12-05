module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
   "A Countable Three-Generated Orthomodular Lattice with No $\sigma$-Complete
   Embedding", arXiv:2610.14859, https://arxiv.org/abs/2610.14859. Original paper
   copyright (c) 2026 Joaquim Reizi Higuchi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2610_14859/README.md. -/

public import Papers.arxiv_2610_14859.Obstruction
public import Papers.arxiv_2610_14859.CofiniteSource

/-!
# Main Non-Embeddability Theorem and Literature Counterexample

This module completes the formalization of Joaquim Reizi Higuchi, *A Countable Three-Generated
Orthomodular Lattice with No $\sigma$-Complete Embedding* (`arXiv:2610.14859`,
`oml_negative_preprint.tex`), under standard Lean axioms.

Combining the countable orbit obstruction from `Papers.arxiv_2610_14859.Obstruction` with the
explicit cofinite reduced-product source `SourceOML` from
`Papers.arxiv_2610_14859.CofiniteSource`, we establish the local single-orbit-supremum
obstruction on `SourceOML`, non-embeddability into arbitrary set-sized $\sigma$-complete,
pairwise-orthogonal $\sigma$-complete, and complete orthomodular lattices across every target
universe `Type u`, and the bundled existential main theorem. We also record
the Section 8 alternative-quotient non-embeddability theorems for arbitrary proper filters below
`Filter.cofinite` (including every nonprincipal ultraproduct of the Euclidean factors) and the
Section 7 ultrafilter Boolean homomorphism `Set ℕ → Set (Option ℕ)` witnessing that a Boolean
subalgebra complete in its induced order need not retain countable joins in an ambient Boolean
algebra.

## Main declarations

- `countable_sasakiOrbit_sourceT`, `sourceTriple_closure_eq_top`,
  `sourceOML_local_orbit_obstruction`, `sourceOML_exists_local_orbit_obstruction`: countability of
  the Sasaki orbit on `SourceOML` and the local single-supremum obstruction forcing
  `f sourceA = ⊥`.
- `sourceOML_no_injective_sigmaComplete`, `sourceOML_no_injective_orthogonalSigmaComplete`,
  `sourceOML_no_injective_nonzeroOrthogonalSigmaComplete`,
  `sourceOML_no_injective_completeLattice`, `sourceOML_no_injective_forall_isLUB`,
  `main_theorem`, `main_theorem_with_local_obstruction`: universe-polymorphic non-embeddability of
  `SourceOML` and bundled existential statements of the main theorem.
- `filterSourceOML_properties_of_le_cofinite`, `filterSourceOML_local_orbit_obstruction`,
  `filterSourceOML_no_injective_sigmaComplete`, `filterSourceOML_no_injective_completeLattice`,
  `ultraproductSourceOML_no_injective_sigmaComplete`,
  `ultraproductSourceOML_no_injective_completeLattice`,
  `exists_ultraproductSourceOML_counterexample`: alternative-quotient persistence and
  non-embeddability for proper filters and nonprincipal ultrafilters below `Filter.cofinite`.
- `ultrafilterAmbientMap`, `ultrafilterAmbientOrtholatticeHom`,
  `ultrafilterAmbientMap_injective`, `ultrafilterAmbientMap_singleton_of_le_cofinite`,
  `isLUB_ultrafilterAmbientMap_singletons`, `ultrafilterAmbientMap_univ`,
  `isLUB_singletons_set_nat`, `exists_nonprincipal_ultrafilter_nat`,
  `ultrafilter_ambient_sup_counterexample`, `ultrafilterAmbientRange_iso_set_nat`,
  `ultrafilterAmbientRange_internal_vs_ambient_sup`: injective Boolean homomorphism from
  `Set ℕ` to `Set (Option ℕ)` separating induced-order completeness from ambient leastness.

## Source correspondence

Corresponds to Section 1, Section 6, Section 7,
and Section 8 (, "Alternative quotients") of
`oml_negative_preprint.tex`:

-  and Section 6 proof of :
  `sourceTriple_closure_eq_top`, `sourceOML_local_orbit_obstruction`,
  `sourceOML_exists_local_orbit_obstruction`, `sourceOML_no_injective_sigmaComplete`,
  `sourceOML_no_injective_orthogonalSigmaComplete`,
  `sourceOML_no_injective_nonzeroOrthogonalSigmaComplete`,
  `sourceOML_no_injective_completeLattice`, `sourceOML_no_injective_forall_isLUB`,
  `main_theorem`, `main_theorem_with_local_obstruction`.
- Section 7  (ultrafilter Boolean subalgebra example):
  `ultrafilterAmbientMap`, `ultrafilterAmbientOrtholatticeHom`,
  `ultrafilterAmbientMap_injective`, `ultrafilterAmbientMap_singleton_of_le_cofinite`,
  `isLUB_ultrafilterAmbientMap_singletons`, `ultrafilterAmbientMap_univ`,
  `isLUB_singletons_set_nat`, `exists_nonprincipal_ultrafilter_nat`,
  `ultrafilter_ambient_sup_counterexample`, `ultrafilterAmbientRange_iso_set_nat`,
  `ultrafilterAmbientRange_internal_vs_ambient_sup`.
- Section 8  ("Alternative quotients"):
  `filterSourceOML_properties_of_le_cofinite`, `filterSourceOML_local_orbit_obstruction`,
  `filterSourceOML_no_injective_sigmaComplete`, `filterSourceOML_no_injective_completeLattice`,
  `ultraproductSourceOML_no_injective_sigmaComplete`,
  `ultraproductSourceOML_no_injective_completeLattice`,
  `exists_ultraproductSourceOML_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14859

open Ortholattice

section MainResult

universe u

/-- The Sasaki orbit `sasakiOrbit sourceGenSet sourceT` inside `SourceOML` is countable. -/
theorem countable_sasakiOrbit_sourceT :
    (sasakiOrbit sourceGenSet sourceT).Countable :=
  countable_sasakiOrbit sourceGenSet_countable sourceT

/-- The explicit triple `{sourceP, sourceQ, sourceR}` generates `SourceOML` as a bounded
ortholattice. -/
theorem sourceTriple_closure_eq_top :
    Subalgebra.closure ({sourceP, sourceQ, sourceR} : Set SourceOML) = ⊤ := by
  rw [← sourceGenSet_eq_triple]
  exact sourceGenSet_closure_eq_top

/-- Local single-orbit-supremum obstruction on `SourceOML`: for any ortholattice homomorphism
`f : Hom SourceOML C` into an orthomodular lattice `C`, if `f '' sasakiOrbit sourceGenSet sourceT`
admits a least upper bound `c` in `C`, then `f sourceA = ⊥`. -/
theorem sourceOML_local_orbit_obstruction {C : Type u} [ComplOrthomodularLattice C]
    (f : Hom SourceOML C) (c : C)
    (hc : IsLUB (f '' sasakiOrbit sourceGenSet sourceT) c) :
    f sourceA = ⊥ :=
  map_eq_bot_of_sasakiOrbit_le sourceGenSet_closure_eq_top sasakiProj_sourceA_sourceX_sourceT
    (fun _ ho ↦ sasakiOrbit_sourceT_le_compl_sourceA ho) hc

/-- Existential local orbit obstruction on `SourceOML`: there exist a nonzero element
`a : SourceOML` and a countable subset `O : Set SourceOML` such that every homomorphism
`f : Hom SourceOML C` into an orthomodular lattice `C` kills `a` whenever `f '' O` has a
supremum in `C`. -/
theorem sourceOML_exists_local_orbit_obstruction :
    ∃ a ≠ (⊥ : SourceOML), ∃ O : Set SourceOML, O.Countable ∧
      ∀ (C : Type u) [ComplOrthomodularLattice C] (f : Hom SourceOML C) (c : C),
        IsLUB (f '' O) c → f a = ⊥ :=
  ⟨sourceA, sourceA_ne_bot, sasakiOrbit sourceGenSet sourceT, countable_sasakiOrbit_sourceT,
    fun _ _ f c hc ↦ sourceOML_local_orbit_obstruction f c hc⟩

/-- `SourceOML` admits no injective ortholattice homomorphism into any $\sigma$-complete
orthomodular lattice `C : Type u`. -/
theorem sourceOML_no_injective_sigmaComplete {C : Type u} [ComplOrthomodularLattice C]
    [IsSigmaComplete C] (f : Hom SourceOML C) :
    ¬ Function.Injective f :=
  not_injective_of_orbit_obstruction_sigmaComplete sourceGenSet_closure_eq_top
    sourceGenSet_countable sourceA_ne_bot sasakiProj_sourceA_sourceX_sourceT
    sasakiWord_sourceT_le_compl_sourceA f

/-- `SourceOML` admits no injective ortholattice homomorphism into any pairwise-orthogonal
$\sigma$-complete orthomodular lattice `C : Type u`. -/
theorem sourceOML_no_injective_orthogonalSigmaComplete {C : Type u}
    [ComplOrthomodularLattice C] (horth : IsOrthogonalSigmaComplete C)
    (f : Hom SourceOML C) :
    ¬ Function.Injective f :=
  not_injective_of_orbit_obstruction_orthogonalSigmaComplete horth sourceGenSet_closure_eq_top
    sourceGenSet_countable sourceA_ne_bot sasakiProj_sourceA_sourceX_sourceT
    sasakiWord_sourceT_le_compl_sourceA f

/-- `SourceOML` admits no injective ortholattice homomorphism into any nonzero pairwise-orthogonal
$\sigma$-complete orthomodular lattice `C : Type u`. -/
theorem sourceOML_no_injective_nonzeroOrthogonalSigmaComplete {C : Type u}
    [ComplOrthomodularLattice C] (horth : IsNonzeroOrthogonalSigmaComplete C)
    (f : Hom SourceOML C) :
    ¬ Function.Injective f :=
  not_injective_of_orbit_obstruction_nonzeroOrthogonalSigmaComplete horth
    sourceGenSet_closure_eq_top sourceGenSet_countable sourceA_ne_bot
    sasakiProj_sourceA_sourceX_sourceT sasakiWord_sourceT_le_compl_sourceA f

/-- `SourceOML` admits no injective ortholattice homomorphism into any complete orthomodular
lattice `C : Type u`. -/
theorem sourceOML_no_injective_completeLattice {C : Type u} [hC : ComplOrthomodularLattice C]
    (hCL : CompleteLattice C) (hle : hCL.toPartialOrder = hC.toPartialOrder)
    (f : Hom SourceOML C) :
    ¬ Function.Injective f :=
  not_injective_of_orbit_obstruction_completeLattice hCL hle sourceGenSet_closure_eq_top
    sourceGenSet_countable sourceA_ne_bot sasakiProj_sourceA_sourceX_sourceT
    sasakiWord_sourceT_le_compl_sourceA f

/-- `SourceOML` admits no injective ortholattice homomorphism into any orthomodular lattice
`C : Type u` in which every subset admits a least upper bound. -/
theorem sourceOML_no_injective_forall_isLUB {C : Type u} [ComplOrthomodularLattice C]
    (hLUB : ∀ U : Set C, ∃ c : C, IsLUB U c) (f : Hom SourceOML C) :
    ¬ Function.Injective f :=
  not_injective_of_orbit_obstruction_forall_isLUB hLUB sourceGenSet_closure_eq_top
    sourceGenSet_countable sourceA_ne_bot sasakiProj_sourceA_sourceX_sourceT
    sasakiWord_sourceT_le_compl_sourceA f

/-- Main result: there exists a set-sized, countably infinite orthomodular lattice `L` generated
by three specified elements `p, q, r` that admits no injective ortholattice homomorphism into any
$\sigma$-complete orthomodular lattice `C : Type u` and consequently no injective ortholattice
homomorphism into any complete orthomodular lattice `C : Type u`. -/
theorem main_theorem :
    ∃ (L : Type) (_ : ComplOrthomodularLattice L) (p q r : L),
      Countable L ∧ Infinite L ∧
        Subalgebra.closure ({p, q, r} : Set L) = ⊤ ∧
        (∀ (C : Type u) [ComplOrthomodularLattice C] [IsSigmaComplete C] (f : Hom L C),
          ¬ Function.Injective f) ∧
        (∀ (C : Type u) [hC : ComplOrthomodularLattice C] (hCL : CompleteLattice C),
          hCL.toPartialOrder = hC.toPartialOrder →
            ∀ f : Hom L C, ¬ Function.Injective f) :=
  ⟨SourceOML, inferInstance, sourceP, sourceQ, sourceR, sourceOML_countable, sourceOML_infinite,
    sourceTriple_closure_eq_top,
    fun _ _ _ f ↦ sourceOML_no_injective_sigmaComplete f,
    fun _ _ hCL hle f ↦ sourceOML_no_injective_completeLattice hCL hle f⟩

/-- Strengthened bundled form of the main result including the local countable-orbit supremum
obstruction witness `(a, O)` alongside countability, infinitude, three-generation, and
non-embeddability. -/
theorem main_theorem_with_local_obstruction :
    ∃ (L : Type) (_ : ComplOrthomodularLattice L) (p q r : L),
      Countable L ∧ Infinite L ∧
        Subalgebra.closure ({p, q, r} : Set L) = ⊤ ∧
        (∃ a ≠ (⊥ : L), ∃ O : Set L, O.Countable ∧
          ∀ (C : Type u) [ComplOrthomodularLattice C] (f : Hom L C) (c : C),
            IsLUB (f '' O) c → f a = ⊥) ∧
        (∀ (C : Type u) [ComplOrthomodularLattice C] [IsSigmaComplete C] (f : Hom L C),
          ¬ Function.Injective f) ∧
        (∀ (C : Type u) [hC : ComplOrthomodularLattice C] (hCL : CompleteLattice C),
          hCL.toPartialOrder = hC.toPartialOrder →
            ∀ f : Hom L C, ¬ Function.Injective f) :=
  ⟨SourceOML, inferInstance, sourceP, sourceQ, sourceR, sourceOML_countable, sourceOML_infinite,
    sourceTriple_closure_eq_top, sourceOML_exists_local_orbit_obstruction,
    fun _ _ _ f ↦ sourceOML_no_injective_sigmaComplete f,
    fun _ _ hCL hle f ↦ sourceOML_no_injective_completeLattice hCL hle f⟩

end MainResult

section AlternativeQuotients

universe u

/-- For every proper filter `F : Filter ℕ+` refining `Filter.cofinite`, the generated reduced
product subalgebra `FilterSourceOML F` is countably infinite, generated by
`{srcP F, srcQ F, srcR F}`, and satisfies all source obstruction hypotheses. -/
theorem filterSourceOML_properties_of_le_cofinite {F : Filter ℕ+} [F.NeBot]
    (hF : F ≤ Filter.cofinite) :
    Countable (FilterSourceOML F) ∧ Infinite (FilterSourceOML F) ∧
      Subalgebra.closure ({srcP F, srcQ F, srcR F} : Set (FilterSourceOML F)) = ⊤ ∧
      filterTermA F ≠ ⊥ ∧
      sasakiProj (filterTermA F) (sasakiProj (filterTermX F) (filterTermT F)) =
        filterTermA F ∧
      ∀ o ∈ sasakiOrbit (srcGenSet F) (filterTermT F), o ≤ (filterTermA F)ᶜ := by
  refine ⟨countable_filterSourceOML F, infinite_filterSourceOML hF, ?_,
    filterTermA_ne_bot, sasakiProj_filterTermA_filterTermX_filterTermT F,
    fun _ ho ↦ sasakiOrbit_filterTermT_le_compl_filterTermA hF ho⟩
  rw [← srcGenSet_def]
  exact srcGenSet_closure_eq_top F

/-- Local orbit obstruction for `FilterSourceOML F` whenever `F ≤ Filter.cofinite`. -/
theorem filterSourceOML_local_orbit_obstruction {F : Filter ℕ+} (hF : F ≤ Filter.cofinite)
    {C : Type u} [ComplOrthomodularLattice C] (f : Hom (FilterSourceOML F) C) (c : C)
    (hc : IsLUB (f '' sasakiOrbit (srcGenSet F) (filterTermT F)) c) :
    f (filterTermA F) = ⊥ :=
  map_eq_bot_of_sasakiOrbit_le (srcGenSet_closure_eq_top F)
    (sasakiProj_filterTermA_filterTermX_filterTermT F)
    (fun _ ho ↦ sasakiOrbit_filterTermT_le_compl_filterTermA hF ho) hc

/-- For any proper filter `F ≤ Filter.cofinite` on `ℕ+`, `FilterSourceOML F` admits no injective
ortholattice homomorphism into any $\sigma$-complete orthomodular lattice `C : Type u`. -/
theorem filterSourceOML_no_injective_sigmaComplete {F : Filter ℕ+} [F.NeBot]
    (hF : F ≤ Filter.cofinite) {C : Type u} [ComplOrthomodularLattice C] [IsSigmaComplete C]
    (f : Hom (FilterSourceOML F) C) :
    ¬ Function.Injective f :=
  not_injective_of_orbit_obstruction_sigmaComplete (srcGenSet_closure_eq_top F)
    (srcGenSet_countable F) filterTermA_ne_bot
    (sasakiProj_filterTermA_filterTermX_filterTermT F)
    (sasakiWord_filterTermT_le_compl_filterTermA hF) f

/-- For any proper filter `F ≤ Filter.cofinite` on `ℕ+`, `FilterSourceOML F` admits no injective
ortholattice homomorphism into any complete orthomodular lattice `C : Type u`. -/
theorem filterSourceOML_no_injective_completeLattice {F : Filter ℕ+} [F.NeBot]
    (hF : F ≤ Filter.cofinite) {C : Type u} [hC : ComplOrthomodularLattice C]
    (hCL : CompleteLattice C) (hle : hCL.toPartialOrder = hC.toPartialOrder)
    (f : Hom (FilterSourceOML F) C) :
    ¬ Function.Injective f :=
  not_injective_of_orbit_obstruction_completeLattice hCL hle (srcGenSet_closure_eq_top F)
    (srcGenSet_countable F) filterTermA_ne_bot
    (sasakiProj_filterTermA_filterTermX_filterTermT F)
    (sasakiWord_filterTermT_le_compl_filterTermA hF) f

/-- Every nonprincipal ultraproduct source `FilterSourceOML (U : Filter ℕ+)` (`U ≤ cofinite`)
admits no injective ortholattice homomorphism into any $\sigma$-complete orthomodular lattice
`C : Type u`. -/
theorem ultraproductSourceOML_no_injective_sigmaComplete (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) {C : Type u} [ComplOrthomodularLattice C]
    [IsSigmaComplete C] (f : Hom (FilterSourceOML (U : Filter ℕ+)) C) :
    ¬ Function.Injective f :=
  filterSourceOML_no_injective_sigmaComplete hU f

/-- Every nonprincipal ultraproduct source `FilterSourceOML (U : Filter ℕ+)` (`U ≤ cofinite`)
admits no injective ortholattice homomorphism into any complete orthomodular lattice
`C : Type u`. -/
theorem ultraproductSourceOML_no_injective_completeLattice (U : Ultrafilter ℕ+)
    (hU : (U : Filter ℕ+) ≤ Filter.cofinite) {C : Type u} [hC : ComplOrthomodularLattice C]
    (hCL : CompleteLattice C) (hle : hCL.toPartialOrder = hC.toPartialOrder)
    (f : Hom (FilterSourceOML (U : Filter ℕ+)) C) :
    ¬ Function.Injective f :=
  filterSourceOML_no_injective_completeLattice hU hCL hle f

/-- Non-vacuity witness for alternative ultraproduct quotients: there exists a nonprincipal
ultrafilter `U : Ultrafilter ℕ+` whose generated ultraproduct subOML is countably infinite,
three-generated, surjective image of `SourceOML`, and unembeddable into any $\sigma$-complete
orthomodular lattice `C : Type u`. -/
theorem exists_ultraproductSourceOML_counterexample :
    ∃ (U : Ultrafilter ℕ+) (hU : (U : Filter ℕ+) ≤ Filter.cofinite),
      Function.Surjective (cofiniteToUltraproduct U hU) ∧
        Countable (FilterSourceOML (U : Filter ℕ+)) ∧
        Infinite (FilterSourceOML (U : Filter ℕ+)) ∧
        Subalgebra.closure
          ({srcP (U : Filter ℕ+), srcQ (U : Filter ℕ+), srcR (U : Filter ℕ+)} :
            Set (FilterSourceOML (U : Filter ℕ+))) = ⊤ ∧
        ∀ (C : Type u) [ComplOrthomodularLattice C] [IsSigmaComplete C]
          (f : Hom (FilterSourceOML (U : Filter ℕ+)) C), ¬ Function.Injective f := by
  obtain ⟨U, hU⟩ := exists_nonprincipal_ultrafilter_pnat
  obtain ⟨hcount, hinf, hclo, -⟩ := filterSourceOML_properties_of_le_cofinite hU
  exact ⟨U, hU, cofiniteToUltraproduct_surjective U hU, hcount, hinf, hclo,
    fun _ _ _ f ↦ ultraproductSourceOML_no_injective_sigmaComplete U hU f⟩

end AlternativeQuotients

section LiteratureCounterexample

/-- Underlying function `Set ℕ → Set (Option ℕ)` adjoining `none` (`∞`) precisely when a subset
belongs to the ultrafilter `U`. -/
private noncomputable def ultrafilterAmbientRaw (U : Ultrafilter ℕ) (A : Set ℕ) :
    Set (Option ℕ) := by
  classical
  exact if A ∈ U then insert none (Option.some '' A) else Option.some '' A

private lemma none_mem_ultrafilterAmbientRaw (U : Ultrafilter ℕ) (A : Set ℕ) :
    none ∈ ultrafilterAmbientRaw U A ↔ A ∈ U := by
  dsimp [ultrafilterAmbientRaw]
  split_ifs with hA <;> simp [hA]

private lemma some_mem_ultrafilterAmbientRaw (U : Ultrafilter ℕ) (A : Set ℕ) (n : ℕ) :
    some n ∈ ultrafilterAmbientRaw U A ↔ n ∈ A := by
  dsimp [ultrafilterAmbientRaw]
  split_ifs <;> simp

/-- Bounded lattice homomorphism `Set ℕ → Set (Option ℕ)` sending `A ↦ A ∪ {∞}` when `A ∈ U`
and `A ↦ A` when `A ∉ U`, where `Option.some n` represents `n ∈ ℕ` and `none` represents `∞`. -/
noncomputable def ultrafilterAmbientMap (U : Ultrafilter ℕ) :
    BoundedLatticeHom (Set ℕ) (Set (Option ℕ)) where
  toFun := ultrafilterAmbientRaw U
  map_sup' A B := by
    ext x
    cases x with
    | none =>
      simp only [Set.mem_union, none_mem_ultrafilterAmbientRaw, Ultrafilter.union_mem_iff]
    | some n =>
      simp only [Set.mem_union, some_mem_ultrafilterAmbientRaw]
  map_inf' A B := by
    ext x
    cases x with
    | none =>
      simp only [Set.mem_inter_iff, none_mem_ultrafilterAmbientRaw, ← Ultrafilter.mem_coe,
        Filter.inter_mem_iff]
    | some n =>
      simp only [Set.mem_inter_iff, some_mem_ultrafilterAmbientRaw]
  map_top' := by
    ext x
    cases x with
    | none =>
      simp only [Set.top_eq_univ, Set.mem_univ, iff_true, none_mem_ultrafilterAmbientRaw]
      exact Filter.univ_mem
    | some n =>
      simp only [Set.top_eq_univ, Set.mem_univ, some_mem_ultrafilterAmbientRaw]
  map_bot' := by
    ext x
    cases x with
    | none =>
      simp only [Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false,
        none_mem_ultrafilterAmbientRaw]
      exact Filter.empty_notMem _
    | some n =>
      simp only [Set.bot_eq_empty, Set.mem_empty_iff_false, some_mem_ultrafilterAmbientRaw]

/-- Definitional equality unfolding `ultrafilterAmbientMap` as a function. -/
theorem ultrafilterAmbientMap_def (U : Ultrafilter ℕ) [DecidablePred (· ∈ U)] :
    (ultrafilterAmbientMap U : Set ℕ → Set (Option ℕ)) =
      fun A ↦ if A ∈ U then insert none (Option.some '' A) else Option.some '' A := by
  funext A
  change ultrafilterAmbientRaw U A = _
  dsimp [ultrafilterAmbientRaw]
  split_ifs <;> rfl

/-- Evaluation formula for `ultrafilterAmbientMap U A`. -/
theorem ultrafilterAmbientMap_apply (U : Ultrafilter ℕ) (A : Set ℕ) [Decidable (A ∈ U)] :
    ultrafilterAmbientMap U A =
      if A ∈ U then insert none (Option.some '' A) else Option.some '' A := by
  change ultrafilterAmbientRaw U A = _
  dsimp [ultrafilterAmbientRaw]
  split_ifs <;> rfl

/-- When `A ∈ U`, `ultrafilterAmbientMap U A` adjoins `none` to `Option.some '' A`. -/
@[simp, grind =]
theorem ultrafilterAmbientMap_apply_of_mem {U : Ultrafilter ℕ} {A : Set ℕ} (hA : A ∈ U) :
    ultrafilterAmbientMap U A = insert none (Option.some '' A) := by
  classical
  rw [ultrafilterAmbientMap_apply, ite_eq_left_iff.mpr fun h ↦ absurd hA h]

/-- When `A ∉ U`, `ultrafilterAmbientMap U A` equals `Option.some '' A`. -/
@[simp, grind =]
theorem ultrafilterAmbientMap_apply_of_notMem {U : Ultrafilter ℕ} {A : Set ℕ} (hA : A ∉ U) :
    ultrafilterAmbientMap U A = Option.some '' A := by
  classical
  rw [ultrafilterAmbientMap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hA]

/-- The point at infinity `none` lies in `ultrafilterAmbientMap U A` iff `A ∈ U`. -/
@[simp, grind =]
theorem none_mem_ultrafilterAmbientMap (U : Ultrafilter ℕ) (A : Set ℕ) :
    none ∈ ultrafilterAmbientMap U A ↔ A ∈ U :=
  none_mem_ultrafilterAmbientRaw U A

/-- A finite point `some n` lies in `ultrafilterAmbientMap U A` iff `n ∈ A`. -/
@[simp, grind =]
theorem some_mem_ultrafilterAmbientMap (U : Ultrafilter ℕ) (A : Set ℕ) (n : ℕ) :
    some n ∈ ultrafilterAmbientMap U A ↔ n ∈ A :=
  some_mem_ultrafilterAmbientRaw U A n

/-- `ultrafilterAmbientMap U` preserves Boolean complements (`h(Aᶜ) = h(A)ᶜ`). -/
theorem ultrafilterAmbientMap_compl (U : Ultrafilter ℕ) (A : Set ℕ) :
    ultrafilterAmbientMap U Aᶜ = (ultrafilterAmbientMap U A)ᶜ := by
  ext x
  cases x with
  | none =>
    simp only [Set.mem_compl_iff, none_mem_ultrafilterAmbientMap,
      Ultrafilter.compl_mem_iff_notMem]
  | some n =>
    simp only [Set.mem_compl_iff, some_mem_ultrafilterAmbientMap]

/-- `ultrafilterAmbientMap U` viewed as an ortholattice homomorphism
`Hom (Set ℕ) (Set (Option ℕ))` via `BooleanAlgebra.toOrtholatticeHom`. -/
noncomputable def ultrafilterAmbientOrtholatticeHom (U : Ultrafilter ℕ) :
    Hom (Set ℕ) (Set (Option ℕ)) :=
  BooleanAlgebra.toOrtholatticeHom (ultrafilterAmbientMap U)

/-- Definitional equality unfolding `ultrafilterAmbientOrtholatticeHom`. -/
theorem ultrafilterAmbientOrtholatticeHom_def (U : Ultrafilter ℕ) :
    ultrafilterAmbientOrtholatticeHom U =
      BooleanAlgebra.toOrtholatticeHom (ultrafilterAmbientMap U) := by
  rfl

/-- Evaluation of `ultrafilterAmbientOrtholatticeHom` agrees with `ultrafilterAmbientMap`. -/
@[simp, grind =]
theorem ultrafilterAmbientOrtholatticeHom_apply (U : Ultrafilter ℕ) (A : Set ℕ) :
    ultrafilterAmbientOrtholatticeHom U A = ultrafilterAmbientMap U A := by
  rw [ultrafilterAmbientOrtholatticeHom_def, BooleanAlgebra.toOrtholatticeHom_apply]

/-- Pulling back `ultrafilterAmbientMap U A` along `Option.some : ℕ → Option ℕ` recovers `A`
(`h(A) ∩ ℕ = A`). -/
@[simp]
theorem preimage_some_ultrafilterAmbientMap (U : Ultrafilter ℕ) (A : Set ℕ) :
    Option.some ⁻¹' ultrafilterAmbientMap U A = A := by
  ext n
  simp

/-- Intersecting `ultrafilterAmbientMap U A` with the embedded copy `Set.range Option.some` of `ℕ`
yields `Option.some '' A`. -/
theorem ultrafilterAmbientMap_inter_range_some (U : Ultrafilter ℕ) (A : Set ℕ) :
    ultrafilterAmbientMap U A ∩ Set.range Option.some = Option.some '' A := by
  ext x
  cases x with
  | none => simp
  | some n => simp

/-- `ultrafilterAmbientMap U` is injective for every ultrafilter `U : Ultrafilter ℕ`. -/
theorem ultrafilterAmbientMap_injective (U : Ultrafilter ℕ) :
    Function.Injective (ultrafilterAmbientMap U) := by
  intro A B hAB
  rw [← preimage_some_ultrafilterAmbientMap U A, ← preimage_some_ultrafilterAmbientMap U B, hAB]

/-- `ultrafilterAmbientOrtholatticeHom U` is injective for every `U : Ultrafilter ℕ`. -/
theorem ultrafilterAmbientOrtholatticeHom_injective (U : Ultrafilter ℕ) :
    Function.Injective (ultrafilterAmbientOrtholatticeHom U) := by
  intro A B hAB
  rw [ultrafilterAmbientOrtholatticeHom_apply, ultrafilterAmbientOrtholatticeHom_apply] at hAB
  exact ultrafilterAmbientMap_injective U hAB

/-- For a nonprincipal ultrafilter `U` (`(U : Filter ℕ) ≤ Filter.cofinite`), every singleton `{n}`
lies outside `U`, so `ultrafilterAmbientMap U {n} = {some n}`. -/
theorem ultrafilterAmbientMap_singleton_of_le_cofinite {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (n : ℕ) :
    ultrafilterAmbientMap U {n} = {some n} := by
  have hnotMem : ({n} : Set ℕ) ∉ U := by
    intro hn
    have hcompl : ({n} : Set ℕ)ᶜ ∈ (U : Filter ℕ) :=
      hU (Set.Finite.compl_mem_cofinite (Set.finite_singleton n))
    exact Filter.empty_notMem (U : Filter ℕ)
      (by simpa using Filter.inter_mem hn hcompl)
  rw [ultrafilterAmbientMap_apply_of_notMem hnotMem, Set.image_singleton]

/-- In `Set (Option ℕ)`, the ambient least upper bound of `{ultrafilterAmbientMap U {n} | n : ℕ}`
for any nonprincipal ultrafilter `U` is `Set.range Option.some` (the copy of `ℕ` without `∞`). -/
theorem isLUB_ultrafilterAmbientMap_singletons {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    IsLUB (Set.range fun n : ℕ ↦ ultrafilterAmbientMap U {n}) (Set.range Option.some) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    dsimp only
    rw [ultrafilterAmbientMap_singleton_of_le_cofinite hU]
    rintro _ rfl
    exact ⟨n, rfl⟩
  · intro B hB
    rintro _ ⟨n, rfl⟩
    have hn : ultrafilterAmbientMap U {n} ⊆ B := hB ⟨n, rfl⟩
    rw [ultrafilterAmbientMap_singleton_of_le_cofinite hU] at hn
    exact hn rfl

/-- `ultrafilterAmbientMap U` maps `Set.univ : Set ℕ` to `Set.univ : Set (Option ℕ)`
(`ℕ ∪ {∞}`). -/
theorem ultrafilterAmbientMap_univ (U : Ultrafilter ℕ) :
    ultrafilterAmbientMap U Set.univ = Set.univ :=
  map_top (ultrafilterAmbientMap U)

/-- In `Set ℕ`, the singletons `{n}` have least upper bound `Set.univ`. -/
theorem isLUB_singletons_set_nat :
    IsLUB (Set.range fun n : ℕ ↦ ({n} : Set ℕ)) Set.univ := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ _ _
    trivial
  · intro B hB n _
    exact hB ⟨n, rfl⟩ rfl

/-- The ambient supremum `Set.range Option.some` is strictly smaller than (in particular distinct
from) `ultrafilterAmbientMap U Set.univ = Set.univ` since `none ∉ Set.range Option.some`. -/
theorem range_some_ne_ultrafilterAmbientMap_univ (U : Ultrafilter ℕ) :
    Set.range Option.some ≠ ultrafilterAmbientMap U Set.univ := by
  rw [ultrafilterAmbientMap_univ]
  intro heq
  have hmem : (none : Option ℕ) ∈ Set.range Option.some := by
    rw [heq]
    trivial
  rcases hmem with ⟨n, hn⟩
  cases hn

/-- Nonprincipal ultrafilters on `ℕ` exist below `Filter.cofinite`. -/
theorem exists_nonprincipal_ultrafilter_nat :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite :=
  ⟨Ultrafilter.of Filter.cofinite, Ultrafilter.of_le Filter.cofinite⟩

private lemma rangeRestrict_ultrafilterAmbientOrtholatticeHom_bijective (U : Ultrafilter ℕ) :
    Function.Bijective (ultrafilterAmbientOrtholatticeHom U).rangeRestrict := by
  refine ⟨fun A B hAB ↦ ?_, (ultrafilterAmbientOrtholatticeHom U).rangeRestrict_surjective⟩
  have hval := congrArg Subtype.val hAB
  rw [Hom.coe_rangeRestrict, Hom.coe_rangeRestrict] at hval
  exact ultrafilterAmbientOrtholatticeHom_injective U hval

/-- The image subalgebra `(ultrafilterAmbientOrtholatticeHom U).range` inside `Set (Option ℕ)` is
isomorphic as an ortholattice (hence order-isomorphic) to `Set ℕ`. -/
noncomputable def ultrafilterAmbientRange_iso_set_nat (U : Ultrafilter ℕ) :
    Iso (Set ℕ) (ultrafilterAmbientOrtholatticeHom U).range :=
  Iso.ofBijective (rangeRestrict_ultrafilterAmbientOrtholatticeHom_bijective U)

/-- Evaluation of `ultrafilterAmbientRange_iso_set_nat U` agrees with `Hom.rangeRestrict`. -/
@[simp]
theorem ultrafilterAmbientRange_iso_set_nat_apply (U : Ultrafilter ℕ) (A : Set ℕ) :
    ultrafilterAmbientRange_iso_set_nat U A =
      (ultrafilterAmbientOrtholatticeHom U).rangeRestrict A := by
  change Iso.ofBijective (rangeRestrict_ultrafilterAmbientOrtholatticeHom_bijective U) A = _
  exact Iso.ofBijective_apply _ A

/-- Inside the Boolean subalgebra `(ultrafilterAmbientOrtholatticeHom U).range` equipped with its
induced order, every subset admits a least upper bound and the singletons have internal supremum
`⊤` (`Set.univ`), whereas in the ambient algebra `Set (Option ℕ)` their supremum is
`Set.range Option.some ≠ Set.univ`. -/
theorem ultrafilterAmbientRange_internal_vs_ambient_sup {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    let S := (ultrafilterAmbientOrtholatticeHom U).range
    (∀ T : Set S, ∃ s : S, IsLUB T s) ∧
      IsLUB (Set.range fun n : ℕ ↦ (ultrafilterAmbientOrtholatticeHom U).rangeRestrict {n})
        ((ultrafilterAmbientOrtholatticeHom U).rangeRestrict Set.univ) ∧
      IsLUB (Set.range fun n : ℕ ↦ ultrafilterAmbientMap U {n}) (Set.range Option.some) ∧
      Set.range Option.some ≠
        ((ultrafilterAmbientOrtholatticeHom U).rangeRestrict Set.univ : Set (Option ℕ)) := by
  intro S
  let e : Set ℕ ≃o S := (ultrafilterAmbientRange_iso_set_nat U).toOrderIso
  have he_apply : ∀ A : Set ℕ,
      e A = (ultrafilterAmbientOrtholatticeHom U).rangeRestrict A := by
    intro A
    change (ultrafilterAmbientRange_iso_set_nat U).toOrderIso A = _
    rw [Iso.coe_toOrderIso, ultrafilterAmbientRange_iso_set_nat_apply]
  refine ⟨fun T ↦ ?_, ?_, isLUB_ultrafilterAmbientMap_singletons hU, ?_⟩
  · let A₀ : Set ℕ := sSup (e.symm '' T)
    refine ⟨e A₀, ?_⟩
    have hlub : IsLUB (e.symm '' T) A₀ := isLUB_sSup (e.symm '' T)
    have himg : e '' (e.symm '' T) = T := by
      ext x
      simp
    rw [← himg]
    exact e.isLUB_image'.mpr hlub
  · have hrange :
        (Set.range fun n : ℕ ↦ (ultrafilterAmbientOrtholatticeHom U).rangeRestrict {n}) =
          e '' Set.range (fun n : ℕ ↦ ({n} : Set ℕ)) := by
      ext x
      simp [he_apply]
    rw [hrange, ← he_apply Set.univ]
    exact e.isLUB_image'.mpr isLUB_singletons_set_nat
  · rw [Hom.coe_rangeRestrict, ultrafilterAmbientOrtholatticeHom_apply]
    exact range_some_ne_ultrafilterAmbientMap_univ U

/-- Bundled counterexample from the literature comparison: there exists a nonprincipal ultrafilter
`U` on `ℕ` such that `ultrafilterAmbientMap U : BoundedLatticeHom (Set ℕ) (Set (Option ℕ))` is
injective, `Set ℕ` has internal join `Set.univ` of singletons `{n}`, the ambient join of
`ultrafilterAmbientMap U {n}` in `Set (Option ℕ)` is `Set.range Option.some`, and
`Set.range Option.some ≠ ultrafilterAmbientMap U Set.univ = Set.univ`. -/
theorem ultrafilter_ambient_sup_counterexample :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite ∧
      Function.Injective (ultrafilterAmbientMap U) ∧
      Function.Injective (ultrafilterAmbientOrtholatticeHom U) ∧
      IsLUB (Set.range fun n : ℕ ↦ ({n} : Set ℕ)) Set.univ ∧
      IsLUB (Set.range fun n : ℕ ↦ ultrafilterAmbientMap U {n}) (Set.range Option.some) ∧
      ultrafilterAmbientMap U Set.univ = Set.univ ∧
      Set.range Option.some ≠ ultrafilterAmbientMap U Set.univ := by
  obtain ⟨U, hU⟩ := exists_nonprincipal_ultrafilter_nat
  exact ⟨U, hU, ultrafilterAmbientMap_injective U, ultrafilterAmbientOrtholatticeHom_injective U,
    isLUB_singletons_set_nat, isLUB_ultrafilterAmbientMap_singletons hU,
    ultrafilterAmbientMap_univ U, range_some_ne_ultrafilterAmbientMap_univ U⟩

end LiteratureCounterexample

end Papers.arxiv_2610_14859
