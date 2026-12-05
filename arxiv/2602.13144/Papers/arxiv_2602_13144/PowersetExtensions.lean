module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Goncharov, Dirk Hofmann, Pedro Nora,
   Lutz Schröder, Paul Wild, "The Only Distributive Law Over the Powerset Monad Is the One You
   Know", arXiv:2602.13144, https://arxiv.org/abs/2602.13144. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13144.MonadExtensions

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Lattice.Image

/-!
# Section 4 (Part 2): Complete Classification of Relational Extensions of Powerset

This module completes the formalization of Proposition 4.3 (`pro:3-laws`) of
Goncharov–Hofmann–Nora–Schröder–Wild (`arXiv:2602.13144`), proving that the full powerset functor
`𝒫 : Type u ⥤ Type u` admits *exactly three* relational extensions (equivalently, Kleisli
distributive laws `𝒫 𝒫 ⟶ 𝒫 𝒫` over the powerset monad).

## Main results

* `powerset_relExtension_classification`: every `E : RelExtension powersetFunctor.{u}` equals
  `powersetBarrExtension`, `powersetRelImageExtension`, or `powersetRestrictedRelImageExtension`.
* `powerset_relExtension_equiv_fin3`: explicit bijection `RelExtension powersetFunctor.{u} ≃ Fin 3`.
* `powerset_kleisliLaw_classification`: every `σ : KleisliLaw powersetFunctor.{u} powersetMonad.{u}`
  is one of the three corresponding Kleisli distributive laws.
* `powerset_kleisliLaw_equiv_fin3`: explicit bijection
  `KleisliLaw powersetFunctor.{u} powersetMonad.{u} ≃ Fin 3`.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits ConcreteCategory
open scoped SetRel

namespace Papers.arxiv_2602_13144

section ClassificationProof

/-- Under the Barr law on `FinU 3`, `{0} ∈ δ {{0, 1}}` on `FinU 2`. -/
private lemma kl_barr_pair_singleton
    (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u})
    (hB : powersetKleisliApp δ (FinU.{u} 3) {{⟨0⟩, ⟨1⟩}, {⟨2⟩}} =
        {{⟨0⟩, ⟨2⟩}, {⟨1⟩, ⟨2⟩}, {⟨0⟩, ⟨1⟩, ⟨2⟩}}) :
    ({⟨0⟩} : Set (FinU.{u} 2)) ∈ powersetKleisliApp δ (FinU.{u} 2) {{⟨0⟩, ⟨1⟩}} := by
  let g : FinU.{u} 3 → FinU.{u} 2 := fun ⟨i⟩ ↦ if i = 1 then ⟨1⟩ else ⟨0⟩
  have hgp : (g '' ·) '' ({{⟨0⟩, ⟨1⟩}, {⟨2⟩}} : Set (Set (FinU.{u} 3))) =
      {{⟨0⟩, ⟨1⟩}, {⟨0⟩}} := by
    ext T
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨U, rfl | rfl, rfl⟩
      · left; ext ⟨i⟩; fin_cases i <;> simp [g]
      · right; ext ⟨i⟩; fin_cases i <;> simp [g]
    · rintro (rfl | rfl)
      · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [g]⟩
      · exact ⟨{⟨2⟩}, Or.inr rfl, by ext ⟨i⟩; fin_cases i <;> simp [g]⟩
  have h0_mem : ({⟨0⟩} : Set (FinU.{u} 2)) ∈
      powersetKleisliApp δ (FinU.{u} 2) {{⟨0⟩, ⟨1⟩}, {⟨0⟩}} := by
    rw [← hgp, powersetKleisliApp_nat δ g, hB]
    exact ⟨{⟨0⟩, ⟨2⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [g]⟩
  let k : FinU.{u} 3 → Set (FinU.{u} 2) := fun ⟨i⟩ ↦
    if i = 0 then {⟨0⟩} else if i = 1 then {⟨1⟩} else {⟨0⟩, ⟨1⟩}
  let W : Set (Set (Set (FinU.{u} 2))) := (k '' ·) '' {{⟨0⟩, ⟨1⟩}, {⟨2⟩}}
  have hWunion : Set.sUnion '' W = {{⟨0⟩, ⟨1⟩}} := by
    ext T
    simp only [W, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨U, rfl | rfl, rfl⟩, rfl⟩
      · ext ⟨i⟩; fin_cases i <;> simp [k]
      · ext ⟨i⟩; fin_cases i <;> simp [k]
    · rintro rfl
      exact ⟨k '' {⟨2⟩}, ⟨{⟨2⟩}, Or.inr rfl, rfl⟩, by ext ⟨i⟩; fin_cases i <;> simp [k]⟩
  have hV_mem : ({{⟨0⟩, ⟨1⟩}, {⟨0⟩}} : Set (Set (FinU.{u} 2))) ∈
      powersetKleisliApp δ (Set (FinU.{u} 2)) W := by
    rw [powersetKleisliApp_nat δ k, hB]
    refine ⟨{⟨0⟩, ⟨2⟩}, Or.inl rfl, ?_⟩
    ext U
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨i⟩, h | h, rfl⟩
      · rw [h]; right; simp [k]
      · rw [h]; left; simp [k]
    · rintro (rfl | rfl)
      · exact ⟨⟨2⟩, Or.inr rfl, by simp [k]⟩
      · exact ⟨⟨0⟩, Or.inl rfl, by simp [k]⟩
  rw [← hWunion, powersetKleisliApp_mul δ W]
  exact ⟨_, ⟨_, hV_mem, rfl⟩, h0_mem⟩

/-- Under the Barr law on `FinU 3`, any selector over a mutually disjoint covering family of
nonempty sets lies in `δ T`. -/
private lemma kl_barr_selector_mem
    (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u})
    (hB : powersetKleisliApp δ (FinU.{u} 3) {{⟨0⟩, ⟨1⟩}, {⟨2⟩}} =
        {{⟨0⟩, ⟨2⟩}, {⟨1⟩, ⟨2⟩}, {⟨0⟩, ⟨1⟩, ⟨2⟩}})
    {E : Type u} {T : Set (Set E)}
    (hUne : ∀ U ∈ T, U.Nonempty) (hdisj : T.PairwiseDisjoint id)
    (hcov : ⋃₀ T = Set.univ) (φ : T → E) (hφ : ∀ U : T, φ U ∈ U.1) :
    Set.range φ ∈ powersetKleisliApp δ E T := by
  classical
  have huniq : ∀ e : E, ∃! U : T, e ∈ U.1 := fun e ↦ by
    have he : e ∈ ⋃₀ T := hcov.symm ▸ trivial
    obtain ⟨U, hUT, heU⟩ := he
    refine ⟨⟨U, hUT⟩, heU, fun ⟨V, hVT⟩ heV ↦ Subtype.ext ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hVT hUT hne) heV heU
  let owner : E → T := fun e ↦ (huniq e).choose
  have howner_mem : ∀ e : E, e ∈ (owner e).1 := fun e ↦ (huniq e).choose_spec.1
  have howner_eq : ∀ {e : E} {U : T}, e ∈ U.1 → owner e = U :=
    fun {e U} heU ↦ ((huniq e).choose_spec.2 U heU).symm
  let T₁ : Set T := {U | U.1 ≠ {φ U}}
  let T₂ : Set T := {U | U.1 = {φ U}}
  by_cases hT₁ : T₁.Nonempty
  · by_cases hT₂ : T₂.Nonempty
    · let f : E → FinU.{u} 3 := fun e ↦
        if owner e ∈ T₂ then ⟨2⟩ else if e = φ (owner e) then ⟨0⟩ else ⟨1⟩
      have hfT : (f '' ·) '' T = {{⟨0⟩, ⟨1⟩}, {⟨2⟩}} := by
        ext W
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨U, hUT, rfl⟩
          let U' : T := ⟨U, hUT⟩
          by_cases hU2 : U' ∈ T₂
          · right
            ext w
            simp only [Set.mem_image, Set.mem_singleton_iff]
            constructor
            · rintro ⟨e, heU, rfl⟩
              have ho : owner e = U' := howner_eq heU
              simp [f, ho, hU2]
            · rintro rfl
              refine ⟨φ U', hφ U', ?_⟩
              have ho : owner (φ U') = U' := howner_eq (hφ U')
              simp [f, ho, hU2]
          · left
            have hU1 : U' ∈ T₁ := hU2
            have hex_other : ∃ e ∈ U, e ≠ φ U' := by
              by_contra hall
              push Not at hall
              apply hU1
              ext e
              exact ⟨fun he ↦ hall e he, fun he ↦ he.symm ▸ hφ U'⟩
            ext w
            simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨e, heU, rfl⟩
              have ho : owner e = U' := howner_eq heU
              simp only [f, ho, hU2, ↓reduceIte]
              split_ifs <;> simp
            · rintro (rfl | rfl)
              · refine ⟨φ U', hφ U', ?_⟩
                have ho : owner (φ U') = U' := howner_eq (hφ U')
                simp [f, ho, hU2]
              · obtain ⟨e, heU, hene⟩ := hex_other
                refine ⟨e, heU, ?_⟩
                have ho : owner e = U' := howner_eq heU
                simp [f, ho, hU2, hene]
        · rintro (rfl | rfl)
          · obtain ⟨U', hU1⟩ := hT₁
            have hU2 : U' ∉ T₂ := hU1
            have hex_other : ∃ e ∈ U'.1, e ≠ φ U' := by
              by_contra hall
              push Not at hall
              apply hU1
              ext e
              exact ⟨fun he ↦ hall e he, fun he ↦ he.symm ▸ hφ U'⟩
            refine ⟨U'.1, U'.2, ?_⟩
            ext w
            simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨e, heU, rfl⟩
              have ho : owner e = U' := howner_eq heU
              simp only [f, ho, hU2, ↓reduceIte]
              split_ifs <;> simp
            · rintro (rfl | rfl)
              · refine ⟨φ U', hφ U', ?_⟩
                have ho : owner (φ U') = U' := howner_eq (hφ U')
                simp [f, ho, hU2]
              · obtain ⟨e, heU, hene⟩ := hex_other
                refine ⟨e, heU, ?_⟩
                have ho : owner e = U' := howner_eq heU
                simp [f, ho, hU2, hene]
          · obtain ⟨U', hU2⟩ := hT₂
            refine ⟨U'.1, U'.2, ?_⟩
            ext w
            simp only [Set.mem_image, Set.mem_singleton_iff]
            constructor
            · rintro ⟨e, heU, rfl⟩
              have ho : owner e = U' := howner_eq heU
              simp [f, ho, hU2]
            · rintro rfl
              refine ⟨φ U', hφ U', ?_⟩
              have ho : owner (φ U') = U' := howner_eq (hφ U')
              simp [f, ho, hU2]
      have h02 : ({⟨0⟩, ⟨2⟩} : Set (FinU.{u} 3)) ∈
          (f '' ·) '' (powersetKleisliApp δ E T) := by
        rw [← powersetKleisliApp_nat δ f T, hfT, hB]
        exact Or.inl rfl
      obtain ⟨Y, hY, hfY⟩ := h02
      have hYeq : Y = Set.range φ := by
        ext e
        constructor
        · intro heY
          have hfe : f e ∈ ({⟨0⟩, ⟨2⟩} : Set (FinU.{u} 3)) := hfY ▸ ⟨e, heY, rfl⟩
          by_cases ho2 : owner e ∈ T₂
          · have he_eq : e = φ (owner e) := by
              have hmem : e ∈ ({φ (owner e)} : Set E) := ho2 ▸ howner_mem e
              exact hmem
            exact ⟨owner e, he_eq.symm⟩
          · simp only [f, ho2, ↓reduceIte] at hfe
            by_cases heq : e = φ (owner e)
            · exact ⟨owner e, heq.symm⟩
            · simp [heq] at hfe
        · rintro ⟨U, rfl⟩
          obtain ⟨e, heY, heU⟩ :=
            powersetKleisliApp_mem_inter_nonempty_disjoint δ hUne hdisj hY U.2
          have ho : owner e = U := howner_eq heU
          by_cases ho2 : U ∈ T₂
          · have he_eq : e = φ U := by
              have hmem : e ∈ ({φ U} : Set E) := ho2 ▸ heU
              exact hmem
            rwa [← he_eq]
          · have hfe : f e ∈ ({⟨0⟩, ⟨2⟩} : Set (FinU.{u} 3)) := hfY ▸ ⟨e, heY, rfl⟩
            simp only [f, ho, ho2, ↓reduceIte] at hfe
            by_cases heq : e = φ U
            · rwa [← heq]
            · simp [heq] at hfe
      rwa [← hYeq]
    · have hT₂_empty : ∀ U : T, U ∉ T₂ := fun U hU ↦ hT₂ ⟨U, hU⟩
      let f : E → FinU.{u} 2 := fun e ↦ if e = φ (owner e) then ⟨0⟩ else ⟨1⟩
      have hfT : (f '' ·) '' T = {{⟨0⟩, ⟨1⟩}} := by
        ext W
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨U, hUT, rfl⟩
          let U' : T := ⟨U, hUT⟩
          have hU1 : U' ∈ T₁ := hT₂_empty U'
          have hex_other : ∃ e ∈ U, e ≠ φ U' := by
            by_contra hall
            push Not at hall
            apply hU1
            ext e
            exact ⟨fun he ↦ hall e he, fun he ↦ he.symm ▸ hφ U'⟩
          ext w
          simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨e, _, rfl⟩
            simp only [f]; split_ifs <;> simp
          · rintro (rfl | rfl)
            · refine ⟨φ U', hφ U', ?_⟩
              have ho : owner (φ U') = U' := howner_eq (hφ U')
              simp [f, ho]
            · obtain ⟨e, heU, hene⟩ := hex_other
              refine ⟨e, heU, ?_⟩
              have ho : owner e = U' := howner_eq heU
              simp [f, ho, hene]
        · rintro rfl
          obtain ⟨U', hU1⟩ := hT₁
          have hex_other : ∃ e ∈ U'.1, e ≠ φ U' := by
            by_contra hall
            push Not at hall
            apply hU1
            ext e
            exact ⟨fun he ↦ hall e he, fun he ↦ he.symm ▸ hφ U'⟩
          refine ⟨U'.1, U'.2, ?_⟩
          ext w
          simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨e, _, rfl⟩
            simp only [f]; split_ifs <;> simp
          · rintro (rfl | rfl)
            · refine ⟨φ U', hφ U', ?_⟩
              have ho : owner (φ U') = U' := howner_eq (hφ U')
              simp [f, ho]
            · obtain ⟨e, heU, hene⟩ := hex_other
              refine ⟨e, heU, ?_⟩
              have ho : owner e = U' := howner_eq heU
              simp [f, ho, hene]
      have h0 : ({⟨0⟩} : Set (FinU.{u} 2)) ∈ (f '' ·) '' (powersetKleisliApp δ E T) := by
        rw [← powersetKleisliApp_nat δ f T, hfT]
        exact kl_barr_pair_singleton δ hB
      obtain ⟨Y, hY, hfY⟩ := h0
      have hYeq : Y = Set.range φ := by
        ext e
        constructor
        · intro heY
          have hfe : f e = ⟨0⟩ := Set.mem_singleton_iff.mp (hfY ▸ ⟨e, heY, rfl⟩)
          by_cases heq : e = φ (owner e)
          · exact ⟨owner e, heq.symm⟩
          · simp [f, heq] at hfe
        · rintro ⟨U, rfl⟩
          obtain ⟨e, heY, heU⟩ :=
            powersetKleisliApp_mem_inter_nonempty_disjoint δ hUne hdisj hY U.2
          have ho : owner e = U := howner_eq heU
          have hfe : f e = ⟨0⟩ := Set.mem_singleton_iff.mp (hfY ▸ ⟨e, heY, rfl⟩)
          by_cases heq : e = φ U
          · rwa [← heq]
          · simp [f, ho, heq] at hfe
      rwa [← hYeq]
  · have hTeq : T = (fun x ↦ ({x} : Set E)) '' Set.range φ := by
      ext U
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · intro hUT
        have hnot1 : (⟨U, hUT⟩ : T) ∉ T₁ := fun h ↦ hT₁ ⟨⟨U, hUT⟩, h⟩
        have hsing : U = {φ ⟨U, hUT⟩} := not_not.mp hnot1
        exact ⟨φ ⟨U, hUT⟩, ⟨⟨U, hUT⟩, rfl⟩, hsing.symm⟩
      · rintro ⟨_, ⟨U', rfl⟩, rfl⟩
        have hnot1 : U' ∉ T₁ := fun h ↦ hT₁ ⟨U', h⟩
        have hsing : U'.1 = {φ U'} := not_not.mp hnot1
        rw [← hsing]
        exact U'.2
    have hu := powersetKleisliApp_unit δ (Set.range φ)
    rw [← hTeq] at hu
    rw [hu]
    rfl

/-- Under the Barr law on `FinU 3`, if `∅ ∈ S` then `δ S = ∅` (`main.tex:1314-1328`). -/
private lemma kl_barr_empty_mem
    (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u})
    (hB : powersetKleisliApp δ (FinU.{u} 3) {{⟨0⟩, ⟨1⟩}, {⟨2⟩}} =
        {{⟨0⟩, ⟨2⟩}, {⟨1⟩, ⟨2⟩}, {⟨0⟩, ⟨1⟩, ⟨2⟩}})
    {X : Type u} {S : Set (Set X)} (h0 : (∅ : Set X) ∈ S) :
    powersetKleisliApp δ X S = ∅ := by
  have hempty0 : powersetKleisliApp δ (FinU.{u} 2) {∅, {⟨0⟩}} = ∅ := by
    let k : FinU.{u} 3 → Set (FinU.{u} 2) := fun ⟨i⟩ ↦
      if i = 0 then ∅ else if i = 1 then {⟨1⟩} else {⟨0⟩}
    let W : Set (Set (Set (FinU.{u} 2))) := (k '' ·) '' {{⟨0⟩, ⟨1⟩}, {⟨2⟩}}
    have hWunion : Set.sUnion '' W = {{⟨1⟩}, {⟨0⟩}} := by
      ext T
      simp only [W, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨U, rfl | rfl, rfl⟩, rfl⟩
        · left; ext ⟨i⟩; fin_cases i <;> simp [k]
        · right; ext ⟨i⟩; fin_cases i <;> simp [k]
      · rintro (rfl | rfl)
        · exact ⟨k '' {⟨0⟩, ⟨1⟩}, ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, rfl⟩,
            by ext ⟨i⟩; fin_cases i <;> simp [k]⟩
        · exact ⟨k '' {⟨2⟩}, ⟨{⟨2⟩}, Or.inr rfl, rfl⟩,
            by ext ⟨i⟩; fin_cases i <;> simp [k]⟩
    have hsub : powersetKleisliApp δ (FinU.{u} 2) {∅, {⟨0⟩}} ⊆ {{⟨0⟩, ⟨1⟩}} := by
      have hV : ({∅, {⟨0⟩}} : Set (Set (FinU.{u} 2))) ∈
          powersetKleisliApp δ (Set (FinU.{u} 2)) W := by
        rw [powersetKleisliApp_nat δ k, hB]
        refine ⟨{⟨0⟩, ⟨2⟩}, Or.inl rfl, ?_⟩
        ext U
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨i⟩, h | h, rfl⟩
          · rw [h]; left; simp [k]
          · rw [h]; right; simp [k]
        · rintro (rfl | rfl)
          · exact ⟨⟨0⟩, Or.inl rfl, by simp [k]⟩
          · exact ⟨⟨2⟩, Or.inr rfl, by simp [k]⟩
      have hmul := powersetKleisliApp_mul δ W
      rw [hWunion] at hmul
      have hu : powersetKleisliApp δ (FinU.{u} 2) {{⟨1⟩}, {⟨0⟩}} = {{⟨0⟩, ⟨1⟩}} := by
        have h := powersetKleisliApp_unit δ ({⟨0⟩, ⟨1⟩} : Set (FinU.{u} 2))
        have hpair : (fun x : FinU.{u} 2 ↦ ({x} : Set (FinU.{u} 2))) '' {⟨0⟩, ⟨1⟩} =
            {{⟨1⟩}, {⟨0⟩}} := by
          ext T; simp [or_comm]
        rw [← hpair]; exact h
      rw [hu] at hmul
      intro Y hY
      rw [hmul]
      exact ⟨_, ⟨_, hV, rfl⟩, hY⟩
    ext Y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hY
    have hYeq : Y = {⟨0⟩, ⟨1⟩} := hsub hY
    let c0 : FinU.{u} 2 → FinU.{u} 2 := fun _ ↦ ⟨0⟩
    have hc0S : (c0 '' ·) '' ({∅, {⟨0⟩}} : Set (Set (FinU.{u} 2))) = {∅, {⟨0⟩}} := by
      ext T
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨U, rfl | rfl, rfl⟩
        · left; simp
        · right; ext ⟨i⟩; fin_cases i <;> simp [c0]
      · rintro (rfl | rfl)
        · exact ⟨∅, Or.inl rfl, Set.image_empty c0⟩
        · exact ⟨{⟨0⟩}, Or.inr rfl, by ext ⟨i⟩; fin_cases i <;> simp [c0]⟩
    have hc0Y : c0 '' Y ∈ powersetKleisliApp δ (FinU.{u} 2) {∅, {⟨0⟩}} := by
      rw [← hc0S, powersetKleisliApp_nat δ c0]
      exact ⟨Y, hY, rfl⟩
    have h1 : c0 '' Y = {⟨0⟩, ⟨1⟩} := hsub hc0Y
    have hmem1 : (⟨1⟩ : FinU.{u} 2) ∈ c0 '' Y := h1.symm ▸ Or.inr rfl
    obtain ⟨_, _, hcontra⟩ := hmem1
    simp [c0] at hcontra
  have hempty_only : powersetKleisliApp δ (FinU.{u} 2) {∅} = ∅ := by
    let k : FinU.{u} 2 → Set (FinU.{u} 2) := fun ⟨i⟩ ↦ if i = 0 then ∅ else {⟨0⟩}
    let W : Set (Set (Set (FinU.{u} 2))) := (k '' ·) '' {{⟨0⟩, ⟨1⟩}}
    have hWunion : Set.sUnion '' W = {{⟨0⟩}} := by
      ext T
      simp only [W, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨U, rfl, rfl⟩, rfl⟩
        ext ⟨i⟩; fin_cases i <;> simp [k]
      · rintro rfl
        exact ⟨k '' {⟨0⟩, ⟨1⟩}, ⟨{⟨0⟩, ⟨1⟩}, rfl, rfl⟩, by ext ⟨i⟩; fin_cases i <;> simp [k]⟩
    have hsub : powersetKleisliApp δ (FinU.{u} 2) {∅} ⊆ {{⟨0⟩}} := by
      have hV : ({∅} : Set (Set (FinU.{u} 2))) ∈ powersetKleisliApp δ (Set (FinU.{u} 2)) W := by
        rw [powersetKleisliApp_nat δ k]
        refine ⟨{⟨0⟩}, kl_barr_pair_singleton δ hB, ?_⟩
        ext U; simp [k]
      have hmul := powersetKleisliApp_mul δ W
      rw [hWunion] at hmul
      have hu : powersetKleisliApp δ (FinU.{u} 2) {{⟨0⟩}} = {{⟨0⟩}} := by
        have h := powersetKleisliApp_unit δ ({⟨0⟩} : Set (FinU.{u} 2))
        simpa using h
      rw [hu] at hmul
      intro Y hY
      rw [hmul]
      exact ⟨_, ⟨_, hV, rfl⟩, hY⟩
    ext Y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hY
    have hYeq : Y = {⟨0⟩} := hsub hY
    let c1 : FinU.{u} 2 → FinU.{u} 2 := fun _ ↦ ⟨1⟩
    have hc1S : (c1 '' ·) '' ({∅} : Set (Set (FinU.{u} 2))) = {∅} := by
      ext T; simp
    have hc1Y : c1 '' Y ∈ powersetKleisliApp δ (FinU.{u} 2) {∅} := by
      rw [← hc1S, powersetKleisliApp_nat δ c1]
      exact ⟨Y, hY, rfl⟩
    have h1 : c1 '' Y = {⟨0⟩} := hsub hc1Y
    have hmem : (⟨1⟩ : FinU.{u} 2) ∈ c1 '' Y := ⟨⟨0⟩, hYeq.symm ▸ rfl, rfl⟩
    rw [h1] at hmem
    simp at hmem
  let c : X → FinU.{u} 2 := fun _ ↦ ⟨0⟩
  have himg : (c '' ·) '' S = {∅} ∨ (c '' ·) '' S = {∅, {⟨0⟩}} := by
    by_cases hne : ∃ U ∈ S, U.Nonempty
    · right
      ext T
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨U, _, rfl⟩
        by_cases hU : U.Nonempty
        · right
          ext w
          simp only [Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, _, rfl⟩; rfl
          · rintro rfl; obtain ⟨x, hx⟩ := hU; exact ⟨x, hx, rfl⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hU
          left; rw [hU, Set.image_empty]
      · rintro (rfl | rfl)
        · exact ⟨∅, h0, Set.image_empty c⟩
        · obtain ⟨U, hU, x, hx⟩ := hne
          refine ⟨U, hU, ?_⟩
          ext w
          simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hi ↦ ⟨x, hx, hi.symm⟩⟩
    · left
      push Not at hne
      ext T
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨U, hU, rfl⟩
        rw [hne U hU, Set.image_empty]
      · rintro rfl
        exact ⟨∅, h0, Set.image_empty c⟩
  ext Y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hY
  have hcY : c '' Y ∈ powersetKleisliApp δ (FinU.{u} 2) ((c '' ·) '' S) := by
    rw [powersetKleisliApp_nat δ c S]
    exact ⟨Y, hY, rfl⟩
  rcases himg with h | h
  · rw [h, hempty_only] at hcY; exact hcY
  · rw [h, hempty0] at hcY; exact hcY

/-- Case 1 of Proposition 4.3: Under the Barr law on `FinU 3`, `δ` is the Barr law. -/
private lemma kl_eq_barr_of_fin3
    (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u})
    (hB : powersetKleisliApp δ (FinU.{u} 3) {{⟨0⟩, ⟨1⟩}, {⟨2⟩}} =
        {{⟨0⟩, ⟨2⟩}, {⟨1⟩, ⟨2⟩}, {⟨0⟩, ⟨1⟩, ⟨2⟩}}) :
    relExtensionOfKleisliLaw δ = powersetBarrExtension.{u} := by
  have hformula : ∀ (X : Type u) (S : Set (Set X)),
      powersetKleisliApp δ X S =
        {Y : Set X | Y ⊆ ⋃₀ S ∧ ∀ U ∈ S, (Y ∩ U).Nonempty} := by
    intro X S
    by_cases hS0 : S = ∅
    · subst hS0
      rw [powersetKleisliApp_empty]
      ext Y
      simp [Set.subset_empty_iff]
    · by_cases h0 : (∅ : Set X) ∈ S
      · rw [kl_barr_empty_mem δ hB h0]
        ext Y
        simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
        intro _ hall
        obtain ⟨_, _, hx⟩ := hall ∅ h0
        exact hx
      · have hUne : ∀ U ∈ S, U.Nonempty := fun U hU ↦
          Set.nonempty_iff_ne_empty.mpr (fun h ↦ h0 (h ▸ hU))
        ext Y
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hY
          let X' : Type u := Σ U : S, U.1
          let p : X' → X := fun q ↦ q.2.1
          let S' : Set (Set X') := Set.range fun U : S ↦ {q : X' | q.1 = U}
          have hpS' : (p '' ·) '' S' = S := by
            ext U
            simp only [S', Set.mem_image, Set.mem_range]
            constructor
            · rintro ⟨_, ⟨U', rfl⟩, rfl⟩
              have hEq : p '' {q : X' | q.1 = U'} = U'.1 := by
                ext x
                simp only [Set.mem_image, Set.mem_ofPred_eq]
                exact ⟨fun ⟨q, hq, hqx⟩ ↦ hqx ▸ hq ▸ q.2.2,
                  fun hx ↦ ⟨⟨U', ⟨x, hx⟩⟩, rfl, rfl⟩⟩
              rw [hEq]
              exact U'.2
            · intro hU
              refine ⟨{q : X' | q.1 = ⟨U, hU⟩}, ⟨⟨U, hU⟩, rfl⟩, ?_⟩
              ext x
              simp only [Set.mem_image, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨⟨W, w⟩, hq, rfl⟩
                dsimp only at hq
                subst hq
                exact w.2
              · intro hx
                exact ⟨⟨⟨U, hU⟩, ⟨x, hx⟩⟩, rfl, rfl⟩
          rw [← hpS', powersetKleisliApp_nat δ p S'] at hY
          obtain ⟨Y', hY', rfl⟩ := hY
          have hS'Une : ∀ V ∈ S', V.Nonempty := by
            rintro _ ⟨U', rfl⟩
            obtain ⟨x, hx⟩ := hUne U'.1 U'.2
            exact ⟨⟨U', ⟨x, hx⟩⟩, rfl⟩
          have hS'disj : S'.PairwiseDisjoint id := by
            rintro _ ⟨U₁, rfl⟩ _ ⟨U₂, rfl⟩ hne
            rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
            rintro q h1 h2
            exact hne (congrArg (fun U : S ↦ {q : X' | q.1 = U}) (h1.symm.trans h2))
          refine ⟨?_, fun U hU ↦ ?_⟩
          · rintro _ ⟨q, _, rfl⟩
            exact ⟨q.1.1, q.1.2, q.2.2⟩
          · obtain ⟨⟨W, w⟩, hqY', hqU⟩ :=
              powersetKleisliApp_mem_inter_nonempty_disjoint δ hS'Une hS'disj hY'
                (⟨⟨U, hU⟩, rfl⟩ : {q : X' | q.1 = ⟨U, hU⟩} ∈ S')
            have hqeq : W = ⟨U, hU⟩ := hqU
            subst hqeq
            exact ⟨p ⟨⟨U, hU⟩, w⟩, ⟨⟨⟨U, hU⟩, w⟩, hqY', rfl⟩, w.2⟩
        · rintro ⟨hYsub, hYhit⟩
          classical
          let E : Type u := Σ (U : S), U.1 × U.1
          let T : Set (Set E) := Set.range fun p : (Σ U : S, U.1) ↦
            {e : E | e.1 = p.1 ∧ e.2.1.1 = p.2.1}
          have hTUne : ∀ V ∈ T, V.Nonempty := by
            rintro _ ⟨⟨U, x⟩, rfl⟩
            exact ⟨⟨U, x, x⟩, rfl, rfl⟩
          have hTdisj : T.PairwiseDisjoint id := by
            rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
            rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
            rintro e ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
            apply hne
            have hp : p₁ = p₂ := by
              rcases p₁ with ⟨U₁, x₁⟩
              rcases p₂ with ⟨U₂, x₂⟩
              dsimp at h1a h1b h2a h2b
              have hU : U₁ = U₂ := h1a.symm.trans h2a
              subst hU
              have hx : x₁ = x₂ := Subtype.ext (h1b.symm.trans h2b)
              subst hx
              rfl
            rw [hp]
          have hTcov : ⋃₀ T = Set.univ := by
            ext ⟨U, x, y⟩
            simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
            exact ⟨_, ⟨⟨U, x⟩, rfl⟩, rfl, rfl⟩
          choose yhit hyhit_Y hyhit_U using fun U : S ↦ hYhit U.1 U.2
          let φ : T → E := fun V ↦
            let p := V.2.choose
            ⟨p.1, p.2, if p.2.1 ∈ Y then p.2 else ⟨yhit p.1, hyhit_U p.1⟩⟩
          have hφ : ∀ V : T, φ V ∈ V.1 := fun V ↦ by
            have hspec : {e : E | e.1 = V.2.choose.1 ∧ e.2.1.1 = V.2.choose.2.1} = V.1 :=
              V.2.choose_spec
            rw [← hspec]
            exact ⟨rfl, rfl⟩
          have hZ : Set.range φ ∈ powersetKleisliApp δ E T :=
            kl_barr_selector_mem δ hB hTUne hTdisj hTcov φ hφ
          let proj : E → X := fun e ↦ e.2.2.1
          have hprojT : (proj '' ·) '' T = S := by
            ext U
            simp only [T, Set.mem_image, Set.mem_range]
            constructor
            · rintro ⟨_, ⟨⟨U', x'⟩, rfl⟩, rfl⟩
              have hEq : proj '' {e : E | e.1 = U' ∧ e.2.1.1 = x'.1} = U'.1 := by
                ext z
                simp only [Set.mem_image, Set.mem_ofPred_eq]
                constructor
                · rintro ⟨⟨W, w₁, w₂⟩, ⟨he1, _⟩, rfl⟩
                  dsimp only at he1
                  subst he1
                  exact w₂.2
                · intro hz
                  exact ⟨⟨U', x', ⟨z, hz⟩⟩, ⟨rfl, rfl⟩, rfl⟩
              rw [hEq]
              exact U'.2
            · intro hU
              obtain ⟨x, hx⟩ := hUne U hU
              refine ⟨{e : E | e.1 = ⟨U, hU⟩ ∧ e.2.1.1 = x},
                ⟨⟨⟨U, hU⟩, ⟨x, hx⟩⟩, rfl⟩, ?_⟩
              ext z
              simp only [Set.mem_image, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨⟨W, w₁, w₂⟩, ⟨he1, _⟩, rfl⟩
                dsimp only at he1
                subst he1
                exact w₂.2
              · intro hz
                exact ⟨⟨⟨U, hU⟩, ⟨x, hx⟩, ⟨z, hz⟩⟩, ⟨rfl, rfl⟩, rfl⟩
          have hprojZ : proj '' Set.range φ = Y := by
            ext y
            simp only [Set.mem_image, Set.mem_range]
            constructor
            · rintro ⟨_, ⟨V, rfl⟩, rfl⟩
              dsimp only [proj, φ]
              split_ifs with h
              · exact h
              · exact hyhit_Y V.2.choose.1
            · intro hyY
              obtain ⟨U, hU, hyU⟩ := hYsub hyY
              let V : T := ⟨{e : E | e.1 = ⟨U, hU⟩ ∧ e.2.1.1 = y},
                ⟨⟨⟨U, hU⟩, ⟨y, hyU⟩⟩, rfl⟩⟩
              refine ⟨φ V, ⟨V, rfl⟩, ?_⟩
              have hspec := V.2.choose_spec
              have hp : V.2.choose = ⟨⟨U, hU⟩, ⟨y, hyU⟩⟩ := by
                have hmem : (⟨⟨U, hU⟩, ⟨y, hyU⟩, ⟨y, hyU⟩⟩ : E) ∈ V.1 := ⟨rfl, rfl⟩
                rw [← hspec] at hmem
                rcases hch : V.2.choose with ⟨U', x'⟩
                rw [hch] at hmem
                rcases hmem with ⟨h1, h2⟩
                dsimp only at h1 h2
                have hU' : U' = ⟨U, hU⟩ := h1.symm
                subst hU'
                have hx' : x' = ⟨y, hyU⟩ := Subtype.ext h2.symm
                subst hx'
                rfl
              dsimp only [proj, φ]
              rw [hp]
              simp [hyY]
          rw [← hprojT, powersetKleisliApp_nat δ proj T]
          exact ⟨Set.range φ, hZ, hprojZ⟩
  ext X Y r ⟨(A : Set X), (B : Set Y)⟩
  change B ∈ powersetKleisliApp δ Y (relToKleisliFun r '' A) ↔
    B ⊆ r.image A ∧ A ⊆ r.preimage B
  rw [hformula Y (relToKleisliFun r '' A)]
  simp only [Set.mem_ofPred_eq]
  have hsU : ⋃₀ (relToKleisliFun r '' A) = r.image A := by
    ext y; simp [SetRel.mem_image]
  rw [hsU]
  constructor
  · rintro ⟨hB, hhit⟩
    refine ⟨hB, fun x hxA ↦ ?_⟩
    obtain ⟨y, hyB, hxy⟩ := hhit (relToKleisliFun r x) ⟨x, hxA, rfl⟩
    exact ⟨y, hyB, hxy⟩
  · rintro ⟨hB, hA⟩
    refine ⟨hB, ?_⟩
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨y, hyB, hxy⟩ := hA hxA
    exact ⟨y, hyB, hxy⟩

/-- Case 2 of Proposition 4.3: Under `δ {{0, 1}, {2}} = {{0, 1, 2}}`, `δ` induces either the
relational image extension or the restricted relational image extension. -/
private lemma kl_eq_relImage_or_restricted_of_fin3
    (δ : KleisliLaw powersetFunctor.{u} powersetMonad.{u})
    (hE : powersetKleisliApp δ (FinU.{u} 3) {{⟨0⟩, ⟨1⟩}, {⟨2⟩}} = {{⟨0⟩, ⟨1⟩, ⟨2⟩}}) :
    relExtensionOfKleisliLaw δ = powersetRelImageExtension.{u} ∨
    relExtensionOfKleisliLaw δ = powersetRestrictedRelImageExtension.{u} := by
  have h01_0 : powersetKleisliApp δ (FinU.{u} 2) {{⟨0⟩, ⟨1⟩}, {⟨0⟩}} = {{⟨0⟩, ⟨1⟩}} := by
    let g : FinU.{u} 3 → FinU.{u} 2 := fun ⟨i⟩ ↦ if i = 1 then ⟨1⟩ else ⟨0⟩
    have hg : (g '' ·) '' ({{⟨0⟩, ⟨1⟩}, {⟨2⟩}} : Set (Set (FinU.{u} 3))) =
        {{⟨0⟩, ⟨1⟩}, {⟨0⟩}} := by
      ext T
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨U, rfl | rfl, rfl⟩
        · left; ext ⟨i⟩; fin_cases i <;> simp [g]
        · right; ext ⟨i⟩; fin_cases i <;> simp [g]
      · rintro (rfl | rfl)
        · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [g]⟩
        · exact ⟨{⟨2⟩}, Or.inr rfl, by ext ⟨i⟩; fin_cases i <;> simp [g]⟩
    rw [← hg, powersetKleisliApp_nat δ g, hE]
    ext T
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, rfl⟩; ext ⟨i⟩; fin_cases i <;> simp [g]
    · rintro rfl; exact ⟨{⟨0⟩, ⟨1⟩, ⟨2⟩}, rfl, by ext ⟨i⟩; fin_cases i <;> simp [g]⟩
  have h01_1 : powersetKleisliApp δ (FinU.{u} 2) {{⟨0⟩, ⟨1⟩}, {⟨1⟩}} = {{⟨0⟩, ⟨1⟩}} := by
    let sw : FinU.{u} 2 → FinU.{u} 2 := fun ⟨i⟩ ↦ if i = 0 then ⟨1⟩ else ⟨0⟩
    have hsw : (sw '' ·) '' ({{⟨0⟩, ⟨1⟩}, {⟨0⟩}} : Set (Set (FinU.{u} 2))) =
        {{⟨0⟩, ⟨1⟩}, {⟨1⟩}} := by
      ext T
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨U, rfl | rfl, rfl⟩
        · left; ext ⟨i⟩; fin_cases i <;> simp [sw]
        · right; ext ⟨i⟩; fin_cases i <;> simp [sw]
      · rintro (rfl | rfl)
        · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [sw]⟩
        · exact ⟨{⟨0⟩}, Or.inr rfl, by ext ⟨i⟩; fin_cases i <;> simp [sw]⟩
    rw [← hsw, powersetKleisliApp_nat δ sw, h01_0]
    ext T
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, rfl⟩; ext ⟨i⟩; fin_cases i <;> simp [sw]
    · rintro rfl; exact ⟨{⟨0⟩, ⟨1⟩}, rfl, by ext ⟨i⟩; fin_cases i <;> simp [sw]⟩
  have h4 : powersetKleisliApp δ (FinU.{u} 4) {{⟨0⟩, ⟨1⟩}, {⟨2⟩}, {⟨3⟩}} =
      {{⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}} := by
    let q : Set (Set (FinU.{u} 4)) := {{⟨0⟩, ⟨1⟩}, {⟨2⟩}, {⟨3⟩}}
    let Q := powersetKleisliApp δ (FinU.{u} 4) q
    let g1 : FinU.{u} 4 → FinU.{u} 3 := fun ⟨i⟩ ↦
      if i = 0 ∨ i = 1 then ⟨0⟩ else if i = 2 then ⟨1⟩ else ⟨2⟩
    have hg1 : (g1 '' ·) '' Q = {{⟨0⟩, ⟨1⟩, ⟨2⟩}} := by
      dsimp only [Q]
      rw [← powersetKleisliApp_nat δ g1 q]
      have hg1q : (g1 '' ·) '' q = {{⟨0⟩}, {⟨1⟩}, {⟨2⟩}} := by
        ext T
        simp only [q, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨U, rfl | rfl | rfl, rfl⟩
          · left; ext ⟨i⟩; fin_cases i <;> simp [g1]
          · right; left; ext ⟨i⟩; fin_cases i <;> simp [g1]
          · right; right; ext ⟨i⟩; fin_cases i <;> simp [g1]
        · rintro (rfl | rfl | rfl)
          · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [g1]⟩
          · exact ⟨{⟨2⟩}, Or.inr (Or.inl rfl), by ext ⟨i⟩; fin_cases i <;> simp [g1]⟩
          · exact ⟨{⟨3⟩}, Or.inr (Or.inr rfl), by ext ⟨i⟩; fin_cases i <;> simp [g1]⟩
      rw [hg1q]
      have hu := powersetKleisliApp_unit δ ({⟨0⟩, ⟨1⟩, ⟨2⟩} : Set (FinU.{u} 3))
      simpa using hu
    let g2 : FinU.{u} 4 → FinU.{u} 3 := fun ⟨i⟩ ↦
      if i = 0 then ⟨0⟩ else if i = 1 then ⟨1⟩ else ⟨2⟩
    have hg2 : (g2 '' ·) '' Q = {{⟨0⟩, ⟨1⟩, ⟨2⟩}} := by
      dsimp only [Q]
      rw [← powersetKleisliApp_nat δ g2 q]
      have hg2q : (g2 '' ·) '' q = {{⟨0⟩, ⟨1⟩}, {⟨2⟩}} := by
        ext T
        simp only [q, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨U, rfl | rfl | rfl, rfl⟩
          · left; ext ⟨i⟩; fin_cases i <;> simp [g2]
          · right; ext ⟨i⟩; fin_cases i <;> simp [g2]
          · right; ext ⟨i⟩; fin_cases i <;> simp [g2]
        · rintro (rfl | rfl)
          · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [g2]⟩
          · exact ⟨{⟨2⟩}, Or.inr (Or.inl rfl), by ext ⟨i⟩; fin_cases i <;> simp [g2]⟩
      rw [hg2q]
      exact hE
    have hQsub : ∀ t ∈ Q, t = {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩} := by
      intro t ht
      have h1 : g1 '' t = {⟨0⟩, ⟨1⟩, ⟨2⟩} := by
        have : g1 '' t ∈ (g1 '' ·) '' Q := ⟨t, ht, rfl⟩
        rwa [hg1, Set.mem_singleton_iff] at this
      have h2 : g2 '' t = {⟨0⟩, ⟨1⟩, ⟨2⟩} := by
        have : g2 '' t ∈ (g2 '' ·) '' Q := ⟨t, ht, rfl⟩
        rwa [hg2, Set.mem_singleton_iff] at this
      have hm0 : (⟨0⟩ : FinU.{u} 4) ∈ t := by
        have : (⟨0⟩ : FinU.{u} 3) ∈ g2 '' t := h2.symm ▸ Or.inl rfl
        obtain ⟨⟨i⟩, hi, hgi⟩ := this; fin_cases i <;> simp [g2] at hgi; exact hi
      have hm1 : (⟨1⟩ : FinU.{u} 4) ∈ t := by
        have : (⟨1⟩ : FinU.{u} 3) ∈ g2 '' t := h2.symm ▸ Or.inr (Or.inl rfl)
        obtain ⟨⟨i⟩, hi, hgi⟩ := this; fin_cases i <;> simp [g2] at hgi; exact hi
      have hm2 : (⟨2⟩ : FinU.{u} 4) ∈ t := by
        have : (⟨1⟩ : FinU.{u} 3) ∈ g1 '' t := h1.symm ▸ Or.inr (Or.inl rfl)
        obtain ⟨⟨i⟩, hi, hgi⟩ := this; fin_cases i <;> simp [g1] at hgi; exact hi
      have hm3 : (⟨3⟩ : FinU.{u} 4) ∈ t := by
        have : (⟨2⟩ : FinU.{u} 3) ∈ g1 '' t := h1.symm ▸ Or.inr (Or.inr rfl)
        obtain ⟨⟨i⟩, hi, hgi⟩ := this; fin_cases i <;> simp [g1] at hgi; exact hi
      ext ⟨i⟩; fin_cases i <;> simp [hm0, hm1, hm2, hm3]
    have hQne : Q.Nonempty := by
      have : ({⟨0⟩, ⟨1⟩, ⟨2⟩} : Set (FinU.{u} 3)) ∈ (g1 '' ·) '' Q := hg1.symm ▸ rfl
      obtain ⟨t, ht, _⟩ := this
      exact ⟨t, ht⟩
    ext t
    simp only [Set.mem_singleton_iff]
    exact ⟨hQsub t, fun h ↦ by obtain ⟨t', ht'⟩ := hQne; rw [h, ← hQsub t' ht']; exact ht'⟩
  have h01_0_1 : powersetKleisliApp δ (FinU.{u} 2) {{⟨0⟩, ⟨1⟩}, {⟨0⟩}, {⟨1⟩}} =
      {{⟨0⟩, ⟨1⟩}} := by
    let h : FinU.{u} 4 → FinU.{u} 2 := fun ⟨i⟩ ↦ if i = 0 ∨ i = 2 then ⟨0⟩ else ⟨1⟩
    have hhq : (h '' ·) '' ({{⟨0⟩, ⟨1⟩}, {⟨2⟩}, {⟨3⟩}} : Set (Set (FinU.{u} 4))) =
        {{⟨0⟩, ⟨1⟩}, {⟨0⟩}, {⟨1⟩}} := by
      ext T
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨U, rfl | rfl | rfl, rfl⟩
        · left; ext ⟨i⟩; fin_cases i <;> simp [h]
        · right; left; ext ⟨i⟩; fin_cases i <;> simp [h]
        · right; right; ext ⟨i⟩; fin_cases i <;> simp [h]
      · rintro (rfl | rfl | rfl)
        · exact ⟨{⟨0⟩, ⟨1⟩}, Or.inl rfl, by ext ⟨i⟩; fin_cases i <;> simp [h]⟩
        · exact ⟨{⟨2⟩}, Or.inr (Or.inl rfl), by ext ⟨i⟩; fin_cases i <;> simp [h]⟩
        · exact ⟨{⟨3⟩}, Or.inr (Or.inr rfl), by ext ⟨i⟩; fin_cases i <;> simp [h]⟩
    rw [← hhq, powersetKleisliApp_nat δ h, h4]
    ext T
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, rfl, rfl⟩; ext ⟨i⟩; fin_cases i <;> simp [h]
    · rintro rfl; exact ⟨{⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}, rfl, by ext ⟨i⟩; fin_cases i <;> simp [h]⟩
  have h01_only : powersetKleisliApp δ (FinU.{u} 2) {{⟨0⟩, ⟨1⟩}} = {{⟨0⟩, ⟨1⟩}} := by
    let k : FinU.{u} 3 → Set (FinU.{u} 2) := fun ⟨i⟩ ↦
      if i = 0 then {⟨0⟩} else if i = 1 then {⟨1⟩} else {⟨0⟩, ⟨1⟩}
    let W : Set (Set (Set (FinU.{u} 2))) := (k '' ·) '' {{⟨0⟩, ⟨1⟩}, {⟨2⟩}}
    have hWunion : Set.sUnion '' W = {{⟨0⟩, ⟨1⟩}} := by
      ext T
      simp only [W, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨U, rfl | rfl, rfl⟩, rfl⟩ <;> (ext ⟨i⟩; fin_cases i <;> simp [k])
      · rintro rfl
        exact ⟨k '' {⟨2⟩}, ⟨{⟨2⟩}, Or.inr rfl, rfl⟩, by ext ⟨i⟩; fin_cases i <;> simp [k]⟩
    have hδW : powersetKleisliApp δ (Set (FinU.{u} 2)) W =
        {{{⟨0⟩, ⟨1⟩}, {⟨0⟩}, {⟨1⟩}}} := by
      rw [powersetKleisliApp_nat δ k, hE]
      ext V
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl, rfl⟩
        ext U
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨i⟩, hi, rfl⟩
          fin_cases i
          · right; left; simp [k]
          · right; right; simp [k]
          · left; simp [k]
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨2⟩, Or.inr (Or.inr rfl), by simp [k]⟩
          · exact ⟨⟨0⟩, Or.inl rfl, by simp [k]⟩
          · exact ⟨⟨1⟩, Or.inr (Or.inl rfl), by simp [k]⟩
      · rintro rfl
        refine ⟨{⟨0⟩, ⟨1⟩, ⟨2⟩}, rfl, ?_⟩
        ext U
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨i⟩, hi, rfl⟩
          fin_cases i
          · right; left; simp [k]
          · right; right; simp [k]
          · left; simp [k]
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨2⟩, Or.inr (Or.inr rfl), by simp [k]⟩
          · exact ⟨⟨0⟩, Or.inl rfl, by simp [k]⟩
          · exact ⟨⟨1⟩, Or.inr (Or.inl rfl), by simp [k]⟩
    calc
      powersetKleisliApp δ (FinU.{u} 2) {{⟨0⟩, ⟨1⟩}}
        = powersetKleisliApp δ (FinU.{u} 2) (Set.sUnion '' W) := by rw [hWunion]
      _ = ⋃₀ (powersetKleisliApp δ (FinU.{u} 2) '' powersetKleisliApp δ (Set (FinU.{u} 2)) W) :=
            powersetKleisliApp_mul δ W
      _ = {{⟨0⟩, ⟨1⟩}} := by
            rw [hδW, Set.image_singleton, Set.sUnion_singleton]
            exact h01_0_1
  have h1_only : powersetKleisliApp δ (FinU.{u} 2) {{⟨1⟩}} = {{⟨1⟩}} := by
    have h := powersetKleisliApp_unit δ ({⟨1⟩} : Set (FinU.{u} 2))
    simpa using h
  have h0_1 : powersetKleisliApp δ (FinU.{u} 2) {{⟨0⟩}, {⟨1⟩}} = {{⟨0⟩, ⟨1⟩}} := by
    have h := powersetKleisliApp_unit δ ({⟨0⟩, ⟨1⟩} : Set (FinU.{u} 2))
    simpa [Set.image_pair] using h
  have hnonempty_family : ∀ {X : Type u} {S : Set (Set X)}, S.Nonempty → (∀ U ∈ S, U.Nonempty) →
      powersetKleisliApp δ X S = {⋃₀ S} := by
    intro X S hSne hUne
    classical
    have hδne : (powersetKleisliApp δ X S).Nonempty := by
      let c : X → FinU.{u} 2 := fun _ ↦ ⟨1⟩
      have hcS : (c '' ·) '' S = {{⟨1⟩}} := by
        ext T
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨U, hU, rfl⟩
          ext ⟨i⟩; simp only [Set.mem_image, Set.mem_singleton_iff]
          obtain ⟨x, hx⟩ := hUne U hU
          exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hi ↦ ⟨x, hx, hi.symm⟩⟩
        · rintro rfl
          obtain ⟨U, hU⟩ := hSne
          obtain ⟨x, hx⟩ := hUne U hU
          refine ⟨U, hU, ?_⟩
          ext ⟨i⟩; simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hi ↦ ⟨x, hx, hi.symm⟩⟩
      have hmem : ({⟨1⟩} : Set (FinU.{u} 2)) ∈ (c '' ·) '' (powersetKleisliApp δ X S) := by
        rw [← powersetKleisliApp_nat δ c S, hcS, h1_only]; rfl
      obtain ⟨Y, hY, _⟩ := hmem
      exact ⟨Y, hY⟩
    have hall : ∀ Y ∈ powersetKleisliApp δ X S, Y = ⋃₀ S := by
      intro Y hY
      apply Set.Subset.antisymm (powersetKleisliApp_subset_sUnion δ hSne hUne hY)
      intro x hx
      obtain ⟨U₀, hU₀, hxU₀⟩ := hx
      let f : X → FinU.{u} 2 := fun z ↦ if z = x then ⟨1⟩ else ⟨0⟩
      let T := (f '' ·) '' S
      have hTsub : T ⊆ {{⟨0⟩}, {⟨1⟩}, {⟨0⟩, ⟨1⟩}} := by
        rintro _ ⟨U, hU, rfl⟩
        by_cases hxU : x ∈ U
        · by_cases hother : ∃ z ∈ U, z ≠ x
          · right; right
            ext w
            simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨z, _, rfl⟩; dsimp only [f]; split_ifs <;> simp
            · rintro (rfl | rfl)
              · obtain ⟨z, hzU, hzx⟩ := hother
                exact ⟨z, hzU, by simp [f, hzx]⟩
              · exact ⟨x, hxU, by simp [f]⟩
          · push Not at hother
            right; left
            ext w
            simp only [Set.mem_image, Set.mem_singleton_iff]
            constructor
            · rintro ⟨z, hzU, rfl⟩
              rw [hother z hzU]; simp [f]
            · rintro rfl
              exact ⟨x, hxU, by simp [f]⟩
        · left
          obtain ⟨z, hzU⟩ := hUne U hU
          ext w
          simp only [Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨y', hy'U, rfl⟩
            have hyx : y' ≠ x := fun h ↦ hxU (h ▸ hy'U)
            simp [f, hyx]
          · rintro rfl
            have hzx : z ≠ x := fun h ↦ hxU (h ▸ hzU)
            exact ⟨z, hzU, by simp [f, hzx]⟩
      have hThit : ({⟨1⟩} : Set (FinU.{u} 2)) ∈ T ∨ ({⟨0⟩, ⟨1⟩} : Set (FinU.{u} 2)) ∈ T := by
        have hU₀img : f '' U₀ ∈ T := ⟨U₀, hU₀, rfl⟩
        rcases hTsub hU₀img with h | h | h
        · exfalso
          have h1 : (⟨1⟩ : FinU.{u} 2) ∈ f '' U₀ := ⟨x, hxU₀, by simp [f]⟩
          rw [h] at h1; simp at h1
        · exact Or.inl (h ▸ hU₀img)
        · exact Or.inr (h ▸ hU₀img)
      have hfY : f '' Y ∈ powersetKleisliApp δ (FinU.{u} 2) T := by
        rw [powersetKleisliApp_nat δ f S]; exact ⟨Y, hY, rfl⟩
      have h1in : (⟨1⟩ : FinU.{u} 2) ∈ f '' Y := by
        by_cases hm0 : ({⟨0⟩} : Set (FinU.{u} 2)) ∈ T <;>
        by_cases hm1 : ({⟨1⟩} : Set (FinU.{u} 2)) ∈ T <;>
        by_cases hm01 : ({⟨0⟩, ⟨1⟩} : Set (FinU.{u} 2)) ∈ T
        · have hTeq : T = {{⟨0⟩, ⟨1⟩}, {⟨0⟩}, {⟨1⟩}} := by
            ext W; constructor
            · intro hW; rcases hTsub hW with rfl | rfl | rfl <;> simp
            · rintro (rfl | rfl | rfl) <;> assumption
          rw [hTeq, h01_0_1, Set.mem_singleton_iff] at hfY
          exact hfY.symm ▸ Or.inr rfl
        · have hTeq : T = {{⟨0⟩}, {⟨1⟩}} := by
            ext W; constructor
            · intro hW; rcases hTsub hW with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hW hm01
            · rintro (rfl | rfl) <;> assumption
          rw [hTeq, h0_1, Set.mem_singleton_iff] at hfY
          exact hfY.symm ▸ Or.inr rfl
        · have hTeq : T = {{⟨0⟩, ⟨1⟩}, {⟨0⟩}} := by
            ext W; constructor
            · intro hW; rcases hTsub hW with rfl | rfl | rfl
              · exact Or.inr rfl
              · exact absurd hW hm1
              · exact Or.inl rfl
            · rintro (rfl | rfl) <;> assumption
          rw [hTeq, h01_0, Set.mem_singleton_iff] at hfY
          exact hfY.symm ▸ Or.inr rfl
        · rcases hThit with h | h <;> contradiction
        · have hTeq : T = {{⟨0⟩, ⟨1⟩}, {⟨1⟩}} := by
            ext W; constructor
            · intro hW; rcases hTsub hW with rfl | rfl | rfl
              · exact absurd hW hm0
              · exact Or.inr rfl
              · exact Or.inl rfl
            · rintro (rfl | rfl) <;> assumption
          rw [hTeq, h01_1, Set.mem_singleton_iff] at hfY
          exact hfY.symm ▸ Or.inr rfl
        · have hTeq : T = {{⟨1⟩}} := by
            ext W; constructor
            · intro hW; rcases hTsub hW with rfl | rfl | rfl
              · exact absurd hW hm0
              · exact rfl
              · exact absurd hW hm01
            · rintro rfl; exact hm1
          rw [hTeq, h1_only, Set.mem_singleton_iff] at hfY
          exact hfY.symm ▸ rfl
        · have hTeq : T = {{⟨0⟩, ⟨1⟩}} := by
            ext W; constructor
            · intro hW; rcases hTsub hW with rfl | rfl | rfl
              · exact absurd hW hm0
              · exact absurd hW hm1
              · exact rfl
            · rintro rfl; exact hm01
          rw [hTeq, h01_only, Set.mem_singleton_iff] at hfY
          exact hfY.symm ▸ Or.inr rfl
        · rcases hThit with h | h <;> contradiction
      obtain ⟨z, hzY, hfz⟩ := h1in
      by_cases hzx : z = x
      · rwa [← hzx]
      · simp [f, hzx] at hfz
    ext Y
    simp only [Set.mem_singleton_iff]
    exact ⟨hall Y, fun h ↦ by obtain ⟨Y', hY'⟩ := hδne; rw [h, ← hall Y' hY']; exact hY'⟩
  have hwith_empty : ∀ {X : Type u} {S : Set (Set X)},
      (∅ : Set X) ∈ S → S ≠ {∅} → powersetKleisliApp δ X S = {⋃₀ S} := by
    intro X S h0 hne
    let S' : Set (Set X) := S \ {∅}
    have hS'ne : S'.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      apply hne
      ext U
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hU
        by_contra hU0
        have : U ∈ S' := ⟨hU, hU0⟩
        rw [h] at this
        exact this
      · rintro rfl; exact h0
    have hS'Une : ∀ U ∈ S', U.Nonempty := fun U hU ↦ Set.nonempty_iff_ne_empty.mpr hU.2
    let W : Set (Set (Set X)) := (fun U : Set X ↦ ({U, ∅} : Set (Set X))) '' S'
    have hWne : W.Nonempty := hS'ne.image _
    have hWUne : ∀ V ∈ W, V.Nonempty := by
      rintro _ ⟨U, _, rfl⟩
      exact ⟨U, Or.inl rfl⟩
    have hWunion : Set.sUnion '' W = S' := by
      ext U
      simp only [W, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
        have : ⋃₀ ({V, ∅} : Set (Set X)) = V := by simp
        rwa [this]
      · intro hU
        refine ⟨{U, ∅}, ⟨U, hU, rfl⟩, by simp⟩
    have hWsUnion : ⋃₀ W = S := by
      ext U
      simp only [W, Set.mem_sUnion, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨V, hV, rfl⟩, rfl | rfl⟩
        · exact hV.1
        · exact h0
      · intro hU
        by_cases hU0 : U = ∅
        · obtain ⟨V, hV⟩ := hS'ne
          exact ⟨{V, ∅}, ⟨V, hV, rfl⟩, Or.inr hU0⟩
        · exact ⟨{U, ∅}, ⟨U, ⟨hU, hU0⟩, rfl⟩, Or.inl rfl⟩
    have hmul := powersetKleisliApp_mul δ W
    rw [hWunion, hnonempty_family hS'ne hS'Une, hnonempty_family hWne hWUne, hWsUnion,
      Set.image_singleton, Set.sUnion_singleton] at hmul
    have hsUeq : ⋃₀ S' = ⋃₀ S := by
      ext x
      simp only [S', Set.mem_sUnion, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨U, ⟨hU, _⟩, hx⟩; exact ⟨U, hU, hx⟩
      · rintro ⟨U, hU, hx⟩
        exact ⟨U, ⟨hU, fun h ↦ by subst h; exact hx⟩, hx⟩
    rw [← hmul, hsUeq]
  have hpe_sub : ∀ Y : Set PEmpty.{u + 1}, Y = ∅ := fun Y ↦ Set.eq_empty_of_isEmpty Y
  by_cases hpe : (∅ : Set PEmpty.{u + 1}) ∈ powersetKleisliApp δ PEmpty.{u + 1} {∅}
  · left
    have hpe_eq : powersetKleisliApp δ PEmpty.{u + 1} {∅} = {∅} := by
      ext Y; simp only [Set.mem_singleton_iff]
      exact ⟨fun _ ↦ hpe_sub Y, fun h ↦ h.symm ▸ hpe⟩
    have hsing_empty : ∀ X : Type u, powersetKleisliApp δ X {∅} = {∅} := by
      intro X
      have himg : ((PEmpty.elim : PEmpty.{u + 1} → X) '' ·) '' ({∅} : Set (Set PEmpty.{u + 1})) =
          {∅} := by ext T; simp
      rw [← himg, powersetKleisliApp_nat δ PEmpty.elim, hpe_eq]
    have hformula : ∀ (X : Type u) (S : Set (Set X)), powersetKleisliApp δ X S = {⋃₀ S} := by
      intro X S
      by_cases hS0 : S = ∅
      · subst hS0; rw [powersetKleisliApp_empty]; simp
      · by_cases h0 : (∅ : Set X) ∈ S
        · by_cases hSeq : S = {∅}
          · subst hSeq; rw [hsing_empty]; simp
          · exact hwith_empty h0 hSeq
        · exact hnonempty_family (Set.nonempty_iff_ne_empty.mpr hS0)
            (fun U hU ↦ Set.nonempty_iff_ne_empty.mpr (fun h ↦ h0 (h ▸ hU)))
    ext X Y r ⟨A, B⟩
    let A' : Set X := A
    let B' : Set Y := B
    change B' ∈ powersetKleisliApp δ Y (relToKleisliFun r '' A') ↔
      A' ~[powersetRelImageExtension.mapRel r] B'
    rw [powersetRelImageExtension_mapRel, hformula Y (relToKleisliFun r '' A'),
      Set.mem_singleton_iff]
    have hsU : ⋃₀ (relToKleisliFun r '' A') = r.image A' := by ext y; simp [SetRel.mem_image]
    rw [hsU]
  · right
    have hpe_eq : powersetKleisliApp δ PEmpty.{u + 1} {∅} = ∅ := by
      ext Y; simp only [Set.mem_empty_iff_false, iff_false]
      intro hY; exact hpe (hpe_sub Y ▸ hY)
    have hsing_empty : ∀ X : Type u, powersetKleisliApp δ X {∅} = ∅ := by
      intro X
      have himg : ((PEmpty.elim : PEmpty.{u + 1} → X) '' ·) '' ({∅} : Set (Set PEmpty.{u + 1})) =
          {∅} := by ext T; simp
      rw [← himg, powersetKleisliApp_nat δ PEmpty.elim, hpe_eq]
      simp
    ext X Y r ⟨(A : Set X), (B : Set Y)⟩
    change B ∈ powersetKleisliApp δ Y (relToKleisliFun r '' A) ↔
      (B = r.image A ∧ B.Nonempty) ∨ (A = ∅ ∧ B = ∅)
    have hsU : ⋃₀ (relToKleisliFun r '' A) = r.image A := by ext y; simp [SetRel.mem_image]
    by_cases hA : A = ∅
    · subst hA
      rw [Set.image_empty, powersetKleisliApp_empty, Set.mem_singleton_iff,
        SetRel.image_empty_right]
      constructor
      · intro hB; exact Or.inr ⟨rfl, hB⟩
      · rintro (⟨hB, _⟩ | ⟨_, hB⟩) <;> exact hB
    · by_cases himg : (r.image A).Nonempty
      · have hne_sing : relToKleisliFun r '' A ≠ {∅} := by
          intro h
          rw [h, Set.sUnion_singleton] at hsU
          exact himg.ne_empty hsU.symm
        have hval : powersetKleisliApp δ Y (relToKleisliFun r '' A) = {r.image A} := by
          rw [← hsU]
          by_cases h0 : (∅ : Set Y) ∈ relToKleisliFun r '' A
          · exact hwith_empty h0 hne_sing
          · exact hnonempty_family ((Set.nonempty_iff_ne_empty.mpr hA).image _)
              (fun U hU ↦ Set.nonempty_iff_ne_empty.mpr (fun h ↦ h0 (h ▸ hU)))
        rw [hval, Set.mem_singleton_iff]
        constructor
        · rintro rfl; exact Or.inl ⟨rfl, himg⟩
        · rintro (⟨hB, _⟩ | ⟨hA0, _⟩)
          · exact hB
          · exact absurd hA0 hA
      · rw [Set.not_nonempty_iff_eq_empty] at himg
        have hSsing : relToKleisliFun r '' A = {∅} := by
          ext U
          simp only [Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, hxA, rfl⟩
            ext y
            simp only [mem_relToKleisliFun, Set.mem_empty_iff_false, iff_false]
            intro hxy
            have : y ∈ r.image A := ⟨x, hxA, hxy⟩
            rw [himg] at this
            exact this
          · rintro rfl
            obtain ⟨x, hxA⟩ := Set.nonempty_iff_ne_empty.mpr hA
            refine ⟨x, hxA, ?_⟩
            ext y
            simp only [mem_relToKleisliFun, Set.mem_empty_iff_false, iff_false]
            intro hxy
            have : y ∈ r.image A := ⟨x, hxA, hxy⟩
            rw [himg] at this
            exact this
        rw [hSsing, hsing_empty, himg]
        constructor
        · intro h; exact h.elim
        · rintro (⟨rfl, hne⟩ | ⟨hA0, _⟩)
          · exact Set.not_nonempty_empty hne
          · exact hA hA0

end ClassificationProof

/-- Proposition 4.3 (`pro:3-laws`): Every relational extension of the powerset functor is one of
exactly three extensions: the Barr extension, the relational image extension, or the restricted
relational image extension. -/
theorem powerset_relExtension_classification (E : RelExtension powersetFunctor.{u}) :
    E = powersetBarrExtension.{u} ∨
    E = powersetRelImageExtension.{u} ∨
    E = powersetRestrictedRelImageExtension.{u} := by
  let δ := kleisliLawOfRelExtension E
  have hE : relExtensionOfKleisliLaw δ = E :=
    (relExtensionEquivKleisliLaw powersetFunctor.{u}).left_inv E
  rcases powersetKleisliApp_dichotomy_fin3 δ with hB | hIm
  · left
    rw [← hE]
    exact kl_eq_barr_of_fin3 δ hB
  · right
    rw [← hE]
    exact kl_eq_relImage_or_restricted_of_fin3 δ hIm

/-- Proposition 4.3 (`pro:3-laws`), cardinality form: There is a bijection between
`RelExtension powersetFunctor.{u}` and `Fin 3`. -/
noncomputable def powerset_relExtension_equiv_fin3 :
    RelExtension powersetFunctor.{u} ≃ Fin 3 := by
  classical
  let f : Fin 3 → RelExtension powersetFunctor.{u} := fun i ↦
    if i = 0 then powersetBarrExtension.{u}
    else if i = 1 then powersetRelImageExtension.{u}
    else powersetRestrictedRelImageExtension.{u}
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      obtain ⟨h12, h13, h23⟩ := powerset_three_extensions_pairwise_ne.{u}
      fin_cases i <;> fin_cases j <;> try rfl
      · exact absurd (by simpa [f] using hij) h12
      · exact absurd (by simpa [f] using hij) h13
      · exact absurd (by simpa [f] using hij.symm) h12
      · exact absurd (by simpa [f] using hij) h23
      · exact absurd (by simpa [f] using hij.symm) h13
      · exact absurd (by simpa [f] using hij.symm) h23
    · intro E
      rcases powerset_relExtension_classification E with rfl | rfl | rfl
      · exact ⟨0, by simp [f]⟩
      · exact ⟨1, by simp [f]⟩
      · exact ⟨2, by simp [f]⟩
  exact (Equiv.ofBijective f hf_bij).symm

/-- Proposition 4.3 (`pro:3-laws`), Kleisli distributive law form: There are exactly three
Kleisli distributive laws of the powerset functor over the powerset monad. -/
theorem powerset_kleisliLaw_classification
    (σ : KleisliLaw powersetFunctor.{u} powersetMonad.{u}) :
    σ = kleisliLawOfRelExtension powersetBarrExtension.{u} ∨
    σ = kleisliLawOfRelExtension powersetRelImageExtension.{u} ∨
    σ = kleisliLawOfRelExtension powersetRestrictedRelImageExtension.{u} := by
  have h := powerset_relExtension_classification (relExtensionOfKleisliLaw σ)
  have hσ : kleisliLawOfRelExtension (relExtensionOfKleisliLaw σ) = σ :=
    (relExtensionEquivKleisliLaw powersetFunctor.{u}).right_inv σ
  rcases h with h1 | h2 | h3
  · left; rw [← hσ, h1]
  · right; left; rw [← hσ, h2]
  · right; right; rw [← hσ, h3]

/-- Proposition 4.3 (`pro:3-laws`), bijection between Kleisli distributive laws `𝒫 𝒫 ⟶ 𝒫 𝒫`
and `Fin 3`. -/
noncomputable def powerset_kleisliLaw_equiv_fin3 :
    KleisliLaw powersetFunctor.{u} powersetMonad.{u} ≃ Fin 3 :=
  (relExtensionEquivKleisliLaw powersetFunctor.{u}).symm.trans powerset_relExtension_equiv_fin3

end Papers.arxiv_2602_13144
