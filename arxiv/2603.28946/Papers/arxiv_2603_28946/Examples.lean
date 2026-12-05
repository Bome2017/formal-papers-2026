module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Ramírez Ovalle, "From categorized
   neural architectures to subexponential proof theory", arXiv:2603.28946,
   https://arxiv.org/abs/2603.28946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.FGModuleCat.Limits
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Papers.arxiv_2603_28946.Soundness

import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Concrete Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes Examples `exa:three-zones` and `exa:two-block-neural` of Carlos Ramírez
Ovalle, *From Categorized Neural Architectures to Subexponential Proof Theory*
(`arXiv:2603.28946`), together with non-degenerate intended-domain witnesses (including a
strictly ordered 3-zone discipline and both `Type` and `FGModuleCat ℝ` neural instantiations).

## Main definitions

* `Papers.arxiv_2603_28946.ThreeZone`: the three-zone label type `{p, r, ℓ}` (persistent,
  relevant, linear) (`exa:three-zones`).
* `Papers.arxiv_2603_28946.threeZoneDiscipline`: the discrete-preorder coherent zone
  discipline with `W = {p}` and `C = {p, r}` over any category `C` with finite products
  (`exa:three-zones`).
* `Papers.arxiv_2603_28946.orderedThreeZoneDiscipline`: a non-discrete chain-ordered
  (`ℓ ≤ r ≤ p`) coherent zone discipline with `W = {p}` and `C = {p, r}`, witnessing joint
  non-vacuity of all coercion and upward-closure coherence axioms.
* `Papers.arxiv_2603_28946.TwoBlockNeuralData`, `Papers.arxiv_2603_28946.neuralBlockF`,
  `Papers.arxiv_2603_28946.neuralBlockG`, `Papers.arxiv_2603_28946.twoBlockWiring`, and
  `Papers.arxiv_2603_28946.twoBlockComposite`: the two-block neural architecture over real
  coordinate spaces (`exa:two-block-neural`), plus `linearTwoBlockFinVectComposite` in
  `FGModuleCat ℝ`.

## Main results

* `Papers.arxiv_2603_28946.threeZone_extractedSignature`: the extracted signature is
  `({p, r, ℓ}, =, {p}, {p, r})`.
* `Papers.arxiv_2603_28946.threeZone_resource_separation`: in `TZ`, `p : X ⊢ I` and
  `r : X ⊢ X ⊗ X` are derivable, whereas `r : X ⊢ I` and `ℓ : X ⊢ X ⊗ X` are not derivable.
* `Papers.arxiv_2603_28946.threeZone_literal_cut_counterexample`: concrete disproof of cut
  elimination for the literal unguarded `cut` rule of `def:tz` on `ThreeZone`.
* `Papers.arxiv_2603_28946.twoBlockWiring_mem_diagLic`: the persistent-memory duplication
  wiring of the two-block neural architecture belongs to `DiagLic`.
-/

public section

universe uZ uA uC vC

namespace Papers.arxiv_2603_28946

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ### Minimal three-zone discipline (`exa:three-zones`) -/

/-- The three-zone label set `Z = {p, r, ℓ}`: persistent (`p`), relevant (`r`), and linear (`l`)
(`exa:three-zones`). -/
inductive ThreeZone : Type where
  /-- Persistent zone `p` (admits weakening and contraction). -/
  | p : ThreeZone
  /-- Relevant zone `r` (admits contraction, forbids weakening). -/
  | r : ThreeZone
  /-- Linear zone `ℓ` (forbids both weakening and contraction). -/
  | l : ThreeZone
  deriving DecidableEq

/-- The discrete preorder `z ⪯ z' ↔ z = z'` on any type `α`. -/
@[expose, instance_reducible]
def discretePreorder (α : Type uZ) : Preorder α where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans

/-- The linear chain preorder `ℓ ≤ r ≤ p` on `ThreeZone`. -/
@[expose, instance_reducible]
def chainPreorderThreeZone : Preorder ThreeZone where
  le a b :=
    match a, b with
    | .l, _ => True
    | .r, .r => True
    | .r, .p => True
    | .p, .p => True
    | _, _ => False
  le_refl a := by cases a <;> trivial
  le_trans a b c h₁ h₂ := by cases a <;> cases b <;> cases c <;> simp_all

section ThreeZoneDisciplines

variable (C : Type uC) [Category.{vC} C] [HasFiniteProducts C]

private lemma carrierTensorIso_singleton_singleton {Z : Type uZ} (z₁ z₂ : Z) (A B : C) :
    (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom = 𝟙 (A ⨯ B) := by
  apply Limits.prod.hom_ext
  · have h := ctxCarrierTensorIso_hom_fst_proj [(z₁, A)] [(z₂, B)] ⟨0, by simp⟩
    simp only [eqToHom_refl] at h
    have h' :
        (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.fst ≫ 𝟙 A =
          Limits.prod.fst ≫ 𝟙 A := h
    have h1 :
        (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.fst =
          (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.fst ≫ 𝟙 A :=
      congrArg ((carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫ ·)
        (Category.comp_id Limits.prod.fst).symm
    exact h1.trans <| h'.trans <| (Category.comp_id Limits.prod.fst).trans
      (Category.id_comp Limits.prod.fst).symm
  · have h := ctxCarrierTensorIso_hom_snd_proj [(z₁, A)] [(z₂, B)] ⟨0, by simp⟩
    simp only [eqToHom_refl] at h
    have h' :
        (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.snd ≫ 𝟙 B =
          (Limits.prod.snd ≫ 𝟙 B) ≫ 𝟙 B := h
    have h1 :
        (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.snd =
          (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫
            Limits.prod.snd ≫ 𝟙 B :=
      congrArg ((carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom ≫ ·)
        (Category.comp_id Limits.prod.snd).symm
    exact h1.trans <| h'.trans <|
      ((Category.comp_id (Limits.prod.snd ≫ 𝟙 B)).trans (Category.comp_id Limits.prod.snd)).trans
        (Category.id_comp Limits.prod.snd).symm

private lemma carrierTensorIso_singleton_singleton_inv {Z : Type uZ} (z₁ z₂ : Z) (A B : C) :
    (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).inv = 𝟙 (A ⨯ B) := by
  apply (cancel_epi (carrierTensorIso (Arch.singleton z₁ A) (Arch.singleton z₂ B)).hom).mp
  rw [Iso.hom_inv_id, carrierTensorIso_singleton_singleton C z₁ z₂ A B]
  exact (Category.id_comp _).symm

private lemma singleton_coercion_natural {z z' : ThreeZone} {A B : C} (f : A ⟶ B) :
    (oneZoneEmbedding ThreeZone C z).map f ≫
        ofCarrierHom (Γ := Arch.singleton z B) (Δ := Arch.singleton z' B) (𝟙 B) =
      ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A) (𝟙 A) ≫
        (oneZoneEmbedding ThreeZone C z').map f :=
  (ofCarrierHom_comp (Γ := Arch.singleton z A) (Δ := Arch.singleton z B)
      (Θ := Arch.singleton z' B) f (𝟙 B)).symm.trans <|
    (congrArg (ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' B))
      ((Category.comp_id f).trans (Category.id_comp f).symm)).trans <|
    ofCarrierHom_comp (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A)
      (Θ := Arch.singleton z' B) (𝟙 A) f

private lemma singleton_coercion_comp {z z' z'' : ThreeZone} (A : C) :
    ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A) (𝟙 A) ≫
        ofCarrierHom (Γ := Arch.singleton z' A) (Δ := Arch.singleton z'' A) (𝟙 A) =
      ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z'' A) (𝟙 A) :=
  (ofCarrierHom_comp (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A)
      (Θ := Arch.singleton z'' A) (𝟙 A) (𝟙 A)).symm.trans <|
    congrArg (ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z'' A))
      (Category.id_comp (𝟙 A))

private lemma singleton_discard_natural {z : ThreeZone} {A B : C} (f : A ⟶ B) :
    (oneZoneEmbedding ThreeZone C z).map f ≫
        ofCarrierHom (Γ := Arch.singleton z B) (Δ := Arch.empty) (terminal.from B) =
      ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.empty) (terminal.from A) :=
  (ofCarrierHom_comp (Γ := Arch.singleton z A) (Δ := Arch.singleton z B)
      (Θ := Arch.empty) f (terminal.from B)).symm.trans <|
    congrArg (ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.empty))
      (terminal.hom_ext _ _)

private lemma singleton_discard_coherence {z z' : ThreeZone} (A : C) :
    ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A) (𝟙 A) ≫
        ofCarrierHom (Γ := Arch.singleton z' A) (Δ := Arch.empty) (terminal.from A) =
      ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.empty) (terminal.from A) :=
  (ofCarrierHom_comp (Γ := Arch.singleton z A) (Δ := Arch.singleton z' A)
      (Θ := Arch.empty) (𝟙 A) (terminal.from A)).symm.trans <|
    congrArg (ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.empty))
      (Category.id_comp (terminal.from A))

private lemma singleton_diagonal_map {z z' : ThreeZone} {A B : C} (f : A ⟶ B) :
    ofCarrierHom (Γ := Arch.singleton z A)
        (Δ := (Arch.singleton z A).append (Arch.singleton z A))
        (Limits.prod.lift (𝟙 A) (𝟙 A)) ≫
        (ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' B) f ⊗ₘ
          ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' B) f) =
      ofCarrierHom (Γ := Arch.singleton z A) (Δ := Arch.singleton z' B) f ≫
        ofCarrierHom (Γ := Arch.singleton z' B)
          (Δ := (Arch.singleton z' B).append (Arch.singleton z' B))
          (Limits.prod.lift (𝟙 B) (𝟙 B)) := by
  have hT := archTensorHom_ofCarrierHom
    (Γ := Arch.singleton z A) (Γ' := Arch.singleton z' B)
    (Δ := Arch.singleton z A) (Δ' := Arch.singleton z' B) f f
  have hL := ofCarrierHom_comp
    (Γ := Arch.singleton z A)
    (Δ := (Arch.singleton z A).append (Arch.singleton z A))
    (Θ := (Arch.singleton z' B).append (Arch.singleton z' B))
    (Limits.prod.lift (𝟙 A) (𝟙 A))
    ((carrierTensorIso (Arch.singleton z A) (Arch.singleton z A)).hom ≫
      Limits.prod.map f f ≫
      (carrierTensorIso (Arch.singleton z' B) (Arch.singleton z' B)).inv)
  have hR := ofCarrierHom_comp
    (Γ := Arch.singleton z A) (Δ := Arch.singleton z' B)
    (Θ := (Arch.singleton z' B).append (Arch.singleton z' B))
    f (Limits.prod.lift (𝟙 B) (𝟙 B))
  have hmid :
      Limits.prod.lift (𝟙 A) (𝟙 A) ≫
          (carrierTensorIso (Arch.singleton z A) (Arch.singleton z A)).hom ≫
          Limits.prod.map f f ≫
          (carrierTensorIso (Arch.singleton z' B) (Arch.singleton z' B)).inv =
        f ≫ Limits.prod.lift (𝟙 B) (𝟙 B) := by
    rw [carrierTensorIso_singleton_singleton C z z A A,
      carrierTensorIso_singleton_singleton_inv C z' z' B B]
    change Limits.prod.lift (𝟙 A) (𝟙 A) ≫ 𝟙 (A ⨯ A) ≫ Limits.prod.map f f ≫ 𝟙 (B ⨯ B) =
      f ≫ Limits.prod.lift (𝟙 B) (𝟙 B)
    apply Limits.prod.hom_ext <;> simp
  exact (congrArg (_ ≫ ·) hT).trans <| hL.symm.trans <|
    (congrArg (ofCarrierHom (Γ := Arch.singleton z A)
      (Δ := (Arch.singleton z' B).append (Arch.singleton z' B))) hmid).trans hR

/-- The minimal three-zone coherent discipline of `exa:three-zones` on any category `C` with
finite products: discrete preorder `=`, `W = {p}`, `C = {p, r}`, canonical terminal discards,
and canonical diagonal maps. -/
noncomputable def threeZoneDiscipline : ZoneDiscipline ThreeZone C where
  preorder := discretePreorder ThreeZone
  coercion {_ _} _ A := ofCarrierHom (𝟙 A)
  coercion_natural {_ _} _ {_ _} f := singleton_coercion_natural C f
  coercion_id z A := ofCarrierHom_id (Arch.singleton z A)
  coercion_comp {_ _ _} _ _ A := singleton_coercion_comp C A
  W := {ThreeZone.p}
  C := {ThreeZone.p, ThreeZone.r}
  W_upper {_ _} h hz := by cases h; exact hz
  C_upper {_ _} h hz := by cases h; exact hz
  discard {_} _ A := ofCarrierHom (terminal.from A)
  discard_natural {_} _ {_ _} f := singleton_discard_natural C f
  discard_coherence {_ _} _ _ A := singleton_discard_coherence C A
  diagonal {_} _ A := ofCarrierHom (Limits.prod.lift (𝟙 A) (𝟙 A))
  diagonal_natural {_} _ {_ _} f := singleton_diagonal_map C f
  diagonal_coherence {_ _} _ _ A := singleton_diagonal_map C (𝟙 A)

/-- A non-discrete coherent zone discipline on `ThreeZone` with the strict chain preorder
`ℓ < r < p`, `W = {p}`, and `C = {p, r}`, witnessing joint non-vacuity of all coercion,
discard, diagonal, and upward-closure axioms. -/
noncomputable def orderedThreeZoneDiscipline : ZoneDiscipline ThreeZone C where
  preorder := chainPreorderThreeZone
  coercion {_ _} _ A := ofCarrierHom (𝟙 A)
  coercion_natural {_ _} _ {_ _} f := singleton_coercion_natural C f
  coercion_id z A := ofCarrierHom_id (Arch.singleton z A)
  coercion_comp {_ _ _} _ _ A := singleton_coercion_comp C A
  W := {ThreeZone.p}
  C := {ThreeZone.p, ThreeZone.r}
  W_upper {z z'} h hz := by
    simp only [Set.mem_singleton_iff] at hz ⊢
    subst hz
    cases z' with
    | p => rfl
    | r => exact False.elim h
    | l => exact False.elim h
  C_upper {z z'} h hz := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl
    · cases z' with
      | p => exact Or.inl rfl
      | r => exact False.elim h
      | l => exact False.elim h
    · cases z' with
      | p => exact Or.inl rfl
      | r => exact Or.inr rfl
      | l => exact False.elim h
  discard {_} _ A := ofCarrierHom (terminal.from A)
  discard_natural {_} _ {_ _} f := singleton_discard_natural C f
  discard_coherence {_ _} _ _ A := singleton_discard_coherence C A
  diagonal {_} _ A := ofCarrierHom (Limits.prod.lift (𝟙 A) (𝟙 A))
  diagonal_natural {_} _ {_ _} f := singleton_diagonal_map C f
  diagonal_coherence {_ _} _ _ A := singleton_diagonal_map C (𝟙 A)

/-- In `exa:three-zones`, the extracted subexponential signature has weakening set `{p}` and
contraction set `{p, r}`. -/
theorem threeZone_extractedSignature :
    (extractedSignature (threeZoneDiscipline C)).W = {ThreeZone.p} ∧
    (extractedSignature (threeZoneDiscipline C)).C = {ThreeZone.p, ThreeZone.r} := by
  have h := faithful_reconstruction (threeZoneDiscipline C)
  exact ⟨h.1, h.2.1⟩

/-- The non-discrete discipline `orderedThreeZoneDiscipline` has strict chain order `ℓ < r < p`
and extracted structural classes `W = {p}`, `C = {p, r}`, witnessing joint non-vacuity of all
coercion and upward-closure axioms. -/
theorem orderedThreeZone_strict_chain :
    (orderedThreeZoneDiscipline C).preorder.le .l .r ∧
    (orderedThreeZoneDiscipline C).preorder.le .r .p ∧
    ¬ (orderedThreeZoneDiscipline C).preorder.le .p .r ∧
    ¬ (orderedThreeZoneDiscipline C).preorder.le .r .l ∧
    (extractedSignature (orderedThreeZoneDiscipline C)).W = {ThreeZone.p} ∧
    (extractedSignature (orderedThreeZoneDiscipline C)).C = {ThreeZone.p, ThreeZone.r} := by
  have h := faithful_reconstruction (orderedThreeZoneDiscipline C)
  exact ⟨trivial, trivial, not_false, not_false, h.1, h.2.1⟩

/-- Sharpness of the preorder hypothesis in `thm:invariance`: `threeZoneDiscipline C` and
`orderedThreeZoneDiscipline C` have the exact same licensed structural family `Str(Lic)`
yet distinct extracted subexponential signatures because their zone preorders differ. -/
theorem threeZone_vs_orderedThreeZone_invariance_sharp :
    licensedFamily (threeZoneDiscipline C) = licensedFamily (orderedThreeZoneDiscipline C) ∧
    extractedSignature (threeZoneDiscipline C) ≠
      extractedSignature (orderedThreeZoneDiscipline C) := by
  refine ⟨?_, ?_⟩
  · ext Γ Δ f
    constructor
    · intro hf
      cases hf with
      | discard hu B => exact licensedFamily.discard (Lic := orderedThreeZoneDiscipline C) hu B
      | diagonal hu B => exact licensedFamily.diagonal (Lic := orderedThreeZoneDiscipline C) hu B
    · intro hf
      cases hf with
      | discard hu B => exact licensedFamily.discard (Lic := threeZoneDiscipline C) hu B
      | diagonal hu B => exact licensedFamily.diagonal (Lic := threeZoneDiscipline C) hu B
  · intro heq
    have hpre := congrArg SubexpSignature.preorder heq
    have hle : (discretePreorder ThreeZone).le .l .r ↔ chainPreorderThreeZone.le .l .r := by
      have h' : (extractedSignature (threeZoneDiscipline C)).preorder.le .l .r ↔
          (extractedSignature (orderedThreeZoneDiscipline C)).preorder.le .l .r := by
        rw [hpre]
      exact h'
    have hlr : (discretePreorder ThreeZone).le .l .r := hle.mpr trivial
    cases hlr

/-- Resource separation in `exa:three-zones` for the extracted calculus `TZ`:
1. `p : X ⊢ I` is derivable (weakening in `p`);
2. `r : X ⊢ I` is NOT derivable (`r ∉ W`);
3. `ℓ : X ⊢ X ⊗ X` is NOT derivable (`ℓ ∉ C`);
4. `r : X ⊢ X ⊗ X` IS derivable (contraction in `r`). -/
theorem threeZone_resource_separation {At : Type uA} (x : At) :
    Nonempty (TZ (extractedSignature (threeZoneDiscipline C)) {(.p, .atom x)} .unit) ∧
    IsEmpty (TZ (extractedSignature (threeZoneDiscipline C)) {(.r, .atom x)} .unit) ∧
    IsEmpty (TZ (extractedSignature (threeZoneDiscipline C))
      {(.l, .atom x)} (.tensor (.atom x) (.atom x))) ∧
    Nonempty (TZ (extractedSignature (threeZoneDiscipline C))
      {(.r, .atom x)} (.tensor (.atom x) (.atom x))) := by
  set S := extractedSignature (threeZoneDiscipline C)
  have hSig := threeZone_extractedSignature C
  have hpW : ThreeZone.p ∈ S.W := by rw [hSig.1]; simp
  have hrW : ThreeZone.r ∉ S.W := by rw [hSig.1]; simp
  have hrC : ThreeZone.r ∈ S.C := by rw [hSig.2]; simp
  have hlC : ThreeZone.l ∉ S.C := by rw [hSig.2]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by simpa using TZ.weak hpW (.atom x) (TZ.unitR (S := S))⟩
  · refine ⟨fun π ↦ ?_⟩
    have hcf := cut_elimination π
    have hemp : IsEmpty (TZCutFree S {(.r, .atom x)} .unit) := by
      apply isEmpty_cutFree_unit_of_atoms_no_weak (by simp)
      intro y hy
      simp only [Multiset.mem_singleton] at hy
      subst hy
      exact ⟨hrW, x, rfl⟩
    exact hemp.false hcf
  · refine ⟨fun π ↦ ?_⟩
    have hcf := cut_elimination π
    have hle := atomCount_le_of_cutFree_no_contr hcf (by
      intro y hy
      simp only [Multiset.mem_singleton] at hy
      subst hy
      exact hlC)
    simp at hle
  · refine ⟨?_⟩
    have h1 : TZ S ({(ThreeZone.r, .atom x)} + {(ThreeZone.r, .atom x)})
        (.tensor (.atom x) (.atom x)) :=
      .tensorR (.ax ThreeZone.r (.atom x)) (.ax ThreeZone.r (.atom x))
    have h1' : TZ S ((.r, .atom x) ::ₘ (.r, .atom x) ::ₘ 0) (.tensor (.atom x) (.atom x)) := by
      simpa using h1
    simpa using TZ.contr hrC (.atom x) h1'

/-- Concrete disproof of cut elimination for the literal unguarded `cut` rule (`def:tz`) on the
paper's own three-zone discipline (`exa:three-zones`): both `r : X ⊢ I` and `ℓ : X ⊢ X ⊗ X`
become derivable in `TZLiteral`, while neither admits a cut-free derivation. -/
theorem threeZone_literal_cut_counterexample {At : Type uA} (x : At) :
    (Nonempty (TZLiteral (extractedSignature (threeZoneDiscipline C)) {(.r, .atom x)} .unit) ∧
      IsEmpty (TZCutFree (extractedSignature (threeZoneDiscipline C)) {(.r, .atom x)} .unit)) ∧
    (Nonempty (TZLiteral (extractedSignature (threeZoneDiscipline C))
        {(.l, .atom x)} (.tensor (.atom x) (.atom x))) ∧
      IsEmpty (TZCutFree (extractedSignature (threeZoneDiscipline C))
        {(.l, .atom x)} (.tensor (.atom x) (.atom x)))) := by
  set S := extractedSignature (threeZoneDiscipline C)
  have hSig := threeZone_extractedSignature C
  have hpW : ThreeZone.p ∈ S.W := by rw [hSig.1]; simp
  have hrW : ThreeZone.r ∉ S.W := by rw [hSig.1]; simp
  have hrC : ThreeZone.r ∈ S.C := by rw [hSig.2]; simp
  have hlC : ThreeZone.l ∉ S.C := by rw [hSig.2]; simp
  exact ⟨literal_cut_not_admissible_of_weak S hpW hrW x,
    literal_cut_not_admissible_of_contr S hrC hlC x⟩

end ThreeZoneDisciplines

/-! ### Two-block neural architecture (`exa:two-block-neural`) -/

/-- Parameters of the two-block neural architecture of `exa:two-block-neural`:
linear weight maps `W_M, W_R, W_X, V_H, V_M`, biases `b, c`, and componentwise activations
`σ, τ : ℝ → ℝ` on real coordinate spaces `ℝ^m, ℝ^r, ℝ^d, ℝ^h, ℝ^k`. -/
structure TwoBlockNeuralData (m r d h k : ℕ) where
  /-- Persistent-memory weight matrix `W_M : ℝ^m →ₗ[ℝ] ℝ^h`. -/
  W_M : (Fin m → ℝ) →ₗ[ℝ] (Fin h → ℝ)
  /-- Retrieved-context weight matrix `W_R : ℝ^r →ₗ[ℝ] ℝ^h`. -/
  W_R : (Fin r → ℝ) →ₗ[ℝ] (Fin h → ℝ)
  /-- Current-observation weight matrix `W_X : ℝ^d →ₗ[ℝ] ℝ^h`. -/
  W_X : (Fin d → ℝ) →ₗ[ℝ] (Fin h → ℝ)
  /-- First-layer bias `b ∈ ℝ^h`. -/
  b : Fin h → ℝ
  /-- First-layer componentwise activation `σ : ℝ → ℝ`. -/
  σ : ℝ → ℝ
  /-- Hidden-state weight matrix `V_H : ℝ^h →ₗ[ℝ] ℝ^k`. -/
  V_H : (Fin h → ℝ) →ₗ[ℝ] (Fin k → ℝ)
  /-- Second-layer persistent-memory weight matrix `V_M : ℝ^m →ₗ[ℝ] ℝ^k`. -/
  V_M : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)
  /-- Second-layer bias `c ∈ ℝ^k`. -/
  c : Fin k → ℝ
  /-- Second-layer componentwise activation `τ : ℝ → ℝ`. -/
  τ : ℝ → ℝ

section TwoBlockType

variable {m r d h k : ℕ} (N : TwoBlockNeuralData m r d h k)

/-- First neural block `f(m, r, x) = σ(W_M m + W_R r + W_X x + b)` as a morphism
`J_p(ℝ^m) ⊗ J_r(ℝ^r) ⊗ J_ℓ(ℝ^d) ⟶ J_ℓ(ℝ^h)` in `Arch (OutputZone ThreeZone) (Type 0)`
(`exa:two-block-neural`). -/
noncomputable def neuralBlockF :
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ) ⟶
      (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ) :=
  let projM : carrier
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
      (Fin m → ℝ) := Limits.prod.fst
  let projR : carrier
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
      (Fin r → ℝ) := Limits.prod.snd ≫ Limits.prod.fst
  let projX : carrier
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
      (Fin d → ℝ) := Limits.prod.snd ≫ Limits.prod.snd
  ofCarrierHom <| TypeCat.ofHom fun u ↦ fun i ↦
    N.σ ((N.W_M (projM u) + N.W_R (projR u) + N.W_X (projX u) + N.b) i)

/-- Second neural block `g(h, m) = τ(V_H h + V_M m + c)` as a morphism
`J_ℓ(ℝ^h) ⊗ J_p(ℝ^m) ⟶ Out(ℝ^k)` in `Arch (OutputZone ThreeZone) (Type 0)`
(`exa:two-block-neural`). -/
noncomputable def neuralBlockG :
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⟶
      (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) none).obj (Fin k → ℝ) :=
  let projH : carrier
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ)) ⟶
      (Fin h → ℝ) := Limits.prod.fst
  let projM : carrier
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin h → ℝ) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ)) ⟶
      (Fin m → ℝ) := Limits.prod.snd
  ofCarrierHom <| TypeCat.ofHom fun u ↦ fun i ↦
    N.τ ((N.V_H (projH u) + N.V_M (projM u) + N.c) i)

/-- Licensed persistent-memory duplication and routing morphism
`J_p(M) ⊗ (J_r(R) ⊗ J_ℓ(X)) ⟶ (J_p(M) ⊗ (J_r(R) ⊗ J_ℓ(X))) ⊗ J_p(M)` built solely from the
licensed diagonal `δ_{p,M}` and symmetric monoidal structural isomorphisms
(`exa:two-block-neural`). -/
noncomputable def twoBlockWiring (m r d : ℕ) :
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
      ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
          ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
            (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ))) ⊗
        (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) :=
  let M := (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ)
  let RX := (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)
  have hpC : ThreeZone.p ∈ (threeZoneDiscipline (Type 0)).C := by
    simp [threeZoneDiscipline]
  (((embedOutputFunctor ThreeZone (Type 0)).map
      ((threeZoneDiscipline (Type 0)).diagonal hpC (Fin m → ℝ))) ⊗ₘ 𝟙 RX) ≫
    (α_ M M RX).hom ≫
    (𝟙 M ⊗ₘ (β_ M RX).hom) ≫
    (α_ M RX M).inv

/-- The persistent-memory duplication wiring `twoBlockWiring` belongs to the licensed diagram
class `DiagLic` (`exa:two-block-neural`). -/
theorem twoBlockWiring_mem_diagLic {At : Type uA} (ρ : At → Type 0) (m r d : ℕ) :
    DiagLic (threeZoneDiscipline (Type 0)) ρ (twoBlockWiring m r d) := by
  have hpC : ThreeZone.p ∈ (threeZoneDiscipline (Type 0)).C := by
    simp [threeZoneDiscipline]
  exact DiagLic.comp
    (DiagLic.tensor (DiagLic.diagonal hpC (Fin m → ℝ)) (DiagLic.id _))
    (DiagLic.comp (DiagLic.assocHom _ _ _)
      (DiagLic.comp (DiagLic.tensor (DiagLic.id _) (DiagLic.braidHom _ _))
        (DiagLic.assocInv _ _ _)))

/-- Composite morphism `J_p(M) ⊗ J_r(R) ⊗ J_ℓ(X) ⟶ Out(Y)` of the two-block neural
architecture (`exa:two-block-neural`), routing persistent memory `M` to both blocks via
`twoBlockWiring`. -/
noncomputable def twoBlockComposite :
    (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj (Fin m → ℝ) ⊗
        ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .r)).obj (Fin r → ℝ) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .l)).obj (Fin d → ℝ)) ⟶
      (oneZoneEmbedding (OutputZone ThreeZone) (Type 0) none).obj (Fin k → ℝ) :=
  twoBlockWiring m r d ≫
    (neuralBlockF N ⊗ₘ 𝟙 ((oneZoneEmbedding (OutputZone ThreeZone) (Type 0) (some .p)).obj
      (Fin m → ℝ))) ≫
    neuralBlockG N

end TwoBlockType

section LinearTwoBlockFinVect

/-- Linear two-block instantiation directly in `FGModuleCat ℝ` (`FinVect_ℝ`), where
`σ = id`, `τ = id`, and `b = c = 0`, showing that `threeZoneDiscipline (FGModuleCat ℝ)`
genuinely instantiates the framework on `FinVect_ℝ` (`exa:two-block-neural`). -/
noncomputable def linearTwoBlockFinVectComposite {m r d h k : ℕ}
    (W_M : (Fin m → ℝ) →ₗ[ℝ] (Fin h → ℝ))
    (W_R : (Fin r → ℝ) →ₗ[ℝ] (Fin h → ℝ))
    (W_X : (Fin d → ℝ) →ₗ[ℝ] (Fin h → ℝ))
    (V_H : (Fin h → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (V_M : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)) :
    (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .p)).obj
          (FGModuleCat.of ℝ (Fin m → ℝ)) ⊗
        ((oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .r)).obj
            (FGModuleCat.of ℝ (Fin r → ℝ)) ⊗
          (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj
            (FGModuleCat.of ℝ (Fin d → ℝ))) ⟶
      (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) none).obj
        (FGModuleCat.of ℝ (Fin k → ℝ)) :=
  let M_obj := FGModuleCat.of ℝ (Fin m → ℝ)
  let R_obj := FGModuleCat.of ℝ (Fin r → ℝ)
  let X_obj := FGModuleCat.of ℝ (Fin d → ℝ)
  let H_obj := FGModuleCat.of ℝ (Fin h → ℝ)
  let Y_obj := FGModuleCat.of ℝ (Fin k → ℝ)
  let M := (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .p)).obj M_obj
  let RX := (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .r)).obj R_obj ⊗
    (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj X_obj
  let fMap : (M_obj ⨯ (R_obj ⨯ X_obj)) ⟶ H_obj :=
    Limits.prod.fst ≫ FGModuleCat.ofHom W_M +
      Limits.prod.snd ≫ Limits.prod.fst ≫ FGModuleCat.ofHom W_R +
      Limits.prod.snd ≫ Limits.prod.snd ≫ FGModuleCat.ofHom W_X
  let gMap : (H_obj ⨯ M_obj) ⟶ Y_obj :=
    Limits.prod.fst ≫ FGModuleCat.ofHom V_H +
      Limits.prod.snd ≫ FGModuleCat.ofHom V_M
  let blockF : M ⊗ RX ⟶
      (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj H_obj :=
    ofCarrierHom fMap
  let blockG :
      (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) (some .l)).obj H_obj ⊗ M ⟶
        (oneZoneEmbedding (OutputZone ThreeZone) (FGModuleCat ℝ) none).obj Y_obj :=
    ofCarrierHom gMap
  have hpC : ThreeZone.p ∈ (threeZoneDiscipline (FGModuleCat ℝ)).C := by
    simp [threeZoneDiscipline]
  let wire : M ⊗ RX ⟶ (M ⊗ RX) ⊗ M :=
    (((embedOutputFunctor ThreeZone (FGModuleCat ℝ)).map
        ((threeZoneDiscipline (FGModuleCat ℝ)).diagonal hpC M_obj)) ⊗ₘ 𝟙 RX) ≫
      (α_ M M RX).hom ≫
      (𝟙 M ⊗ₘ (β_ M RX).hom) ≫
      (α_ M RX M).inv
  wire ≫ (blockF ⊗ₘ 𝟙 M) ≫ blockG

end LinearTwoBlockFinVect

end Papers.arxiv_2603_28946
