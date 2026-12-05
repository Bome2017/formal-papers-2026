module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, "Initial algebras from
   constructive ordinals", arXiv:2607.25460, https://arxiv.org/abs/2607.25460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Papers.arxiv_2607_25460.ConstructiveOrdinals
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Constructive Adámek Theorem for Endofunctors

This module formalizes Section 3 (excluding Corollary 3.11, which appears alongside Beck's
monadicity verification in `Monadicity.lean`) of Benno van den Berg, *Initial algebras from
constructive ordinals* (`arXiv:2607.25460`), proving the constructive Adámek initial-algebra
theorem via algebraic chains and progressive iterations over constructive ordinals.

## Main declarations

- `Papers.arxiv_2607_25460.SmallDownset`: `w`-small model of the downset poset `⇓ α`
  (`Shrink.{w} (Ord.Downset α)`), enabling colimit formation in `HasColimitsOfSize.{w, w}`
  categories.
- `Papers.arxiv_2607_25460.AlgebraicChain`, `Papers.arxiv_2607_25460.AlgebraicChain.Hom`,
  `Papers.arxiv_2607_25460.AlgebraicChain.instCategory`: algebraic chains of length `α` for an
  endofunctor `F` and their morphisms (Definition ).
- `Papers.arxiv_2607_25460.AlgebraicChain.stepDiagram`,
  `Papers.arxiv_2607_25460.AlgebraicChain.stepCocone`: the diagram `⇓ β ⥤ C` and cocone with
  vertex `X_β` associated to an algebraic chain (Lemma ).
- `Papers.arxiv_2607_25460.AlgebraicChain.IsProgressiveIteration`: progressive iterations of `F`
  over `α` (Definition ).
- `Papers.arxiv_2607_25460.AlgebraicChain.restrict`,
  `Papers.arxiv_2607_25460.AlgebraicChain.IsProgressiveIteration.restrict`: restriction of
  algebraic chains and progressive iterations to initial segments `β ≤ α`
  (Lemma ).
- `Papers.arxiv_2607_25460.AlgebraicChain.isInitial_of_isProgressiveIteration`: every
  progressive iteration over `α` is initial in the category of algebraic chains of length `α`
  (Proposition ).
- `Papers.arxiv_2607_25460.globalProgressiveChain`,
  `Papers.arxiv_2607_25460.existsUnique_progressiveIteration`: existence and uniqueness up to
  unique isomorphism of progressive iterations of `F` over any ordinal `α`
  (Proposition ).
- `Papers.arxiv_2607_25460.exists_isInitial_algebra`: Constructive Adámek Theorem — if `λ` is a
  limit ordinal and `F` preserves colimits of shape `⇓ λ`, then `F` has an initial algebra
  (Theorems 3.2 and 3.10,  and ).

## Source correspondence

All labels refer to `ordinals.tex` (`arXiv:2607.25460`):
- : `AlgebraicChain`, `AlgebraicChain.Hom`,
  `AlgebraicChain.instCategory`
- : `AlgebraicChain.stepDiagram`, `AlgebraicChain.stepCocone`
- : `AlgebraicChain.IsProgressiveIteration`
- : `AlgebraicChain.restrict`,
  `AlgebraicChain.IsProgressiveIteration.restrict`
- : `AlgebraicChain.isInitial_of_isProgressiveIteration`
- : `globalProgressiveChain`,
  `existsUnique_progressiveIteration`
- , : `exists_isInitial_algebra`

## Formalization notes

None in this module (Theorems 3.2/3.10 hold unconditionally at `λ = Ord.zero`; see `Monadicity.lean`
and `ZeroLimitCounterexamples.lean` for Corollary 3.11).
-/

public section

universe w v u

namespace Papers.arxiv_2607_25460

open CategoryTheory Limits

/-! ### `w`-small poset model of `⇓ α` -/

/-- A `w`-small copy `Shrink.{w} (Ord.Downset α)` of the downset `⇓ α`, equipped with the
transported partial order so that `HasColimitsOfSize.{w, w} C` provides colimits of shape
`SmallDownset α` directly. -/
abbrev SmallDownset (α : Ord.{w}) : Type w :=
  Shrink.{w} (Ord.Downset α)

namespace SmallDownset

noncomputable instance instPartialOrder (α : Ord.{w}) : PartialOrder (SmallDownset α) :=
  PartialOrder.lift (equivShrink.{w} (Ord.Downset α)).symm
    (equivShrink.{w} (Ord.Downset α)).symm.injective

/-- Order isomorphism between `Ord.Downset α` and `SmallDownset α`. -/
noncomputable def orderIso (α : Ord.{w}) : Ord.Downset α ≃o SmallDownset α where
  toEquiv := equivShrink.{w} (Ord.Downset α)
  map_rel_iff' {a b} := by
    change (equivShrink.{w} (Ord.Downset α)).symm (equivShrink.{w} (Ord.Downset α) a) ≤
      (equivShrink.{w} (Ord.Downset α)).symm (equivShrink.{w} (Ord.Downset α) b) ↔ a ≤ b
    simp

/-- Equivalence of poset categories between `Ord.Downset α` and `SmallDownset α`. -/
noncomputable def equivalence (α : Ord.{w}) : Ord.Downset α ≌ SmallDownset α :=
  (orderIso α).equivalence

theorem hasColimitsOfShape_downset {C : Type u} [Category.{v} C]
    [HasColimitsOfSize.{w, w} C] (α : Ord.{w}) :
    HasColimitsOfShape (Ord.Downset α) C :=
  hasColimitsOfShape_of_equivalence (equivalence α).symm

end SmallDownset

/-! ### Algebraic chains and progressive iterations -/

section AlgebraicChains

variable {C : Type u} [Category.{v} C]

/-- Definition : an *algebraic chain* of length `α` for an
endofunctor `F : C ⥤ C` consists of a functor `X : ⇓ α ⥤ C` together with transition maps
`x_γ^β : F X_γ ⟶ X_β` for `γ < β < α` satisfying the two triangle compatibility laws. -/
structure AlgebraicChain (F : C ⥤ C) (α : Ord.{w}) where
  /-- Objects `X_β` for `β < α`. -/
  obj : ∀ β : Ord.{w}, β < α → C
  /-- Functorial transition morphisms `X_γ^β : X_γ ⟶ X_β` for `γ ≤ β < α`. -/
  map : ∀ {γ β : Ord.{w}} (hγβ : γ ≤ β) (hβ : β < α),
    (obj γ (Ord.lt_of_le_of_lt hγβ hβ) ⟶ obj β hβ)
  /-- Identity preservation for `map`. -/
  map_id : ∀ (β : Ord.{w}) (hβ : β < α), map le_rfl hβ = 𝟙 (obj β hβ)
  /-- Composition preservation for `map`. -/
  map_comp : ∀ {δ γ β : Ord.{w}} (hδγ : δ ≤ γ) (hγβ : γ ≤ β) (hβ : β < α),
    map (le_trans hδγ hγβ) hβ =
      map hδγ (Ord.lt_of_le_of_lt hγβ hβ) ≫ map hγβ hβ
  /-- Algebra step morphisms `x_γ^β : F X_γ ⟶ X_β` for `γ < β < α`. -/
  step : ∀ {γ β : Ord.{w}} (hγβ : γ < β) (hβ : β < α),
    (F.obj (obj γ (Ord.lt_trans hγβ hβ)) ⟶ obj β hβ)
  /-- Left triangle: `F(X_δ^γ) ≫ x_γ^β = x_δ^β` for `δ < γ < β < α`. -/
  step_natural : ∀ {δ γ β : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) (hβ : β < α),
    F.map (map (le_of_lt hδγ) (Ord.lt_trans hγβ hβ)) ≫ step hγβ hβ =
      step (Ord.lt_trans hδγ hγβ) hβ
  /-- Right triangle: `x_δ^γ ≫ X_γ^β = x_δ^β` for `δ < γ < β < α`. -/
  step_comp : ∀ {δ γ β : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) (hβ : β < α),
    step hδγ (Ord.lt_trans hγβ hβ) ≫ map (le_of_lt hγβ) hβ =
      step (Ord.lt_trans hδγ hγβ) hβ

namespace AlgebraicChain

attribute [reassoc (attr := simp)] step_natural step_comp

/-- View the underlying functor `X : ⇓ α ⥤ C` of an algebraic chain. -/
abbrev toFunctor {F : C ⥤ C} {α : Ord.{w}} (X : AlgebraicChain F α) : Ord.Downset α ⥤ C where
  obj β := X.obj β.1 β.2
  map f := X.map (leOfHom f) _
  map_id β := X.map_id β.1 β.2
  map_comp f g := X.map_comp (leOfHom f) (leOfHom g) _

/-- Constant algebraic chain of length `α` induced by an `F`-algebra `(Y, y)`
(proof of Theorem ). -/
abbrev constChain (F : C ⥤ C) (α : Ord.{w}) (Y : Endofunctor.Algebra F) : AlgebraicChain F α where
  obj _ _ := Y.a
  map _ _ := 𝟙 Y.a
  map_id _ _ := rfl
  map_comp _ _ _ := (Category.id_comp _).symm
  step _ _ := Y.str
  step_natural _ _ _ := by rw [F.map_id, Category.id_comp]
  step_comp _ _ _ := Category.comp_id _

/-- Definition : a morphism `φ : (X, x) ⟶ (Y, y)` of algebraic
chains of length `α` is a natural transformation `X ⟶ Y` commuting with the `step` maps. -/
@[ext]
structure Hom {F : C ⥤ C} {α : Ord.{w}} (X Y : AlgebraicChain F α) where
  /-- Component morphisms `φ_β : X_β ⟶ Y_β` for `β < α`. -/
  app : ∀ (β : Ord.{w}) (hβ : β < α), X.obj β hβ ⟶ Y.obj β hβ
  /-- Naturality square `X_γ^β ≫ φ_β = φ_γ ≫ Y_γ^β` for `γ ≤ β < α`. -/
  naturality : ∀ {γ β : Ord.{w}} (hγβ : γ ≤ β) (hβ : β < α),
    X.map hγβ hβ ≫ app β hβ = app γ (Ord.lt_of_le_of_lt hγβ hβ) ≫ Y.map hγβ hβ
  /-- Algebra step compatibility `x_γ^β ≫ φ_β = F(φ_γ) ≫ y_γ^β` for `γ < β < α`. -/
  step_comm : ∀ {γ β : Ord.{w}} (hγβ : γ < β) (hβ : β < α),
    X.step hγβ hβ ≫ app β hβ = F.map (app γ (Ord.lt_trans hγβ hβ)) ≫ Y.step hγβ hβ

attribute [reassoc (attr := simp)] Hom.naturality Hom.step_comm

/-- Category structure on algebraic chains of length `α`
(Definition ). -/
instance instCategory (F : C ⥤ C) (α : Ord.{w}) : Category (AlgebraicChain F α) where
  Hom := Hom
  id X :=
    { app := fun β hβ ↦ 𝟙 (X.obj β hβ)
      naturality := fun _ _ ↦ by simp
      step_comm := fun _ _ ↦ by simp }
  comp f g :=
    { app := fun β hβ ↦ f.app β hβ ≫ g.app β hβ
      naturality := fun hγβ hβ ↦ by
        rw [← Category.assoc, f.naturality hγβ hβ, Category.assoc, g.naturality hγβ hβ,
          Category.assoc]
      step_comm := fun hγβ hβ ↦ by
        rw [← Category.assoc, f.step_comm hγβ hβ, Category.assoc, g.step_comm hγβ hβ,
          F.map_comp, Category.assoc] }
  id_comp _ := by
    ext
    exact Category.id_comp _
  comp_id _ := by
    ext
    exact Category.comp_id _
  assoc _ _ _ := by
    ext
    exact Category.assoc _ _ _

@[simp]
lemma id_app {F : C ⥤ C} {α : Ord.{w}} (X : AlgebraicChain F α) (β : Ord.{w}) (hβ : β < α) :
    (𝟙 X : X ⟶ X).app β hβ = 𝟙 (X.obj β hβ) :=
  rfl

@[simp]
lemma comp_app {F : C ⥤ C} {α : Ord.{w}} {X Y Z : AlgebraicChain F α}
    (f : X ⟶ Y) (g : Y ⟶ Z) (β : Ord.{w}) (hβ : β < α) :
    (f ≫ g).app β hβ = f.app β hβ ≫ g.app β hβ :=
  rfl

/-- Lemma  (diagram): for `β ≤ α`, the functor `⇓ β ⥤ C` sending
`γ ↦ F X_γ` and `(δ ≤ γ) ↦ F(X_δ^γ)`. -/
abbrev stepDiagram {F : C ⥤ C} {α : Ord.{w}} (X : AlgebraicChain F α)
    {β : Ord.{w}} (hβα : β ≤ α) : Ord.Downset β ⥤ C where
  obj γ := F.obj (X.obj γ.1 (Ord.lt_of_lt_of_le γ.2 hβα))
  map f := F.map (X.map (leOfHom f) _)
  map_id γ := by
    rw [X.map_id, F.map_id]
  map_comp f g := by
    rw [X.map_comp, F.map_comp]

/-- Lemma  (cocone): for `β < α`, the cocone on `X.stepDiagram`
with vertex `X_β` and legs `x_γ^β : F X_γ ⟶ X_β`. -/
@[expose, simps]
def stepCocone {F : C ⥤ C} {α : Ord.{w}} (X : AlgebraicChain F α)
    {β : Ord.{w}} (hβα : β < α) : Cocone (X.stepDiagram (le_of_lt hβα)) where
  pt := X.obj β hβα
  ι :=
    { app := fun γ ↦ X.step γ.2 hβα
      naturality := fun {δ γ} f ↦ by
        dsimp
        rw [Category.comp_id]
        rcases (leOfHom f).lt_or_eq with hlt | heq
        · exact X.step_natural hlt γ.2 hβα
        · subst heq
          rw [X.map_id, F.map_id, Category.id_comp] }

/-- Definition : an algebraic chain `(X, x)` of length `α` is
a *progressive iteration* of `F` over `α` if for every `β < α`, `X.stepCocone hβα` is a colimit
cocone of `X.stepDiagram (le_of_lt hβα)`. -/
def IsProgressiveIteration {F : C ⥤ C} {α : Ord.{w}} (X : AlgebraicChain F α) : Prop :=
  ∀ {β : Ord.{w}} (hβα : β < α), Nonempty (IsColimit (X.stepCocone hβα))

/-- Lemma  (restriction of chains): restricting an algebraic
chain `(X, x)` of length `α` along `β ≤ α` yields an algebraic chain of length `β`. -/
abbrev restrict {F : C ⥤ C} {α β : Ord.{w}} (X : AlgebraicChain F α) (hβα : β ≤ α) :
    AlgebraicChain F β where
  obj γ hγ := X.obj γ (Ord.lt_of_lt_of_le hγ hβα)
  map hδγ hγ := X.map hδγ (Ord.lt_of_lt_of_le hγ hβα)
  map_id γ hγ := X.map_id γ (Ord.lt_of_lt_of_le hγ hβα)
  map_comp hδγ hγβ' hβ' := X.map_comp hδγ hγβ' (Ord.lt_of_lt_of_le hβ' hβα)
  step hδγ hγ := X.step hδγ (Ord.lt_of_lt_of_le hγ hβα)
  step_natural hδγ hγβ' hβ' := X.step_natural hδγ hγβ' (Ord.lt_of_lt_of_le hβ' hβα)
  step_comp hδγ hγβ' hβ' := X.step_comp hδγ hγβ' (Ord.lt_of_lt_of_le hβ' hβα)

/-- Restriction of a morphism of algebraic chains along `β ≤ α`. -/
abbrev Hom.restrict {F : C ⥤ C} {α β : Ord.{w}} {X Y : AlgebraicChain F α}
    (φ : X ⟶ Y) (hβα : β ≤ α) : X.restrict hβα ⟶ Y.restrict hβα where
  app γ hγ := φ.app γ (Ord.lt_of_lt_of_le hγ hβα)
  naturality hδγ hγ := φ.naturality hδγ (Ord.lt_of_lt_of_le hγ hβα)
  step_comm hδγ hγ := φ.step_comm hδγ (Ord.lt_of_lt_of_le hγ hβα)

/-- Lemma : restricting a progressive iteration along
`β ≤ α` yields a progressive iteration. -/
theorem IsProgressiveIteration.restrict {F : C ⥤ C} {α β : Ord.{w}}
    {X : AlgebraicChain F α} (hX : X.IsProgressiveIteration) (hβα : β ≤ α) :
    (X.restrict hβα).IsProgressiveIteration :=
  fun hγβ ↦ hX (Ord.lt_of_lt_of_le hγβ hβα)

/-! ### Initiality of progressive iterations -/

private theorem subsingleton_hom_of_isProgressiveIteration {F : C ⥤ C} {α : Ord.{w}}
    {X Y : AlgebraicChain F α} (hX : X.IsProgressiveIteration) :
    Subsingleton (X ⟶ Y) where
  allEq φ ψ :=
    Hom.ext (funext fun β ↦ funext fun hβα ↦
      Ord.lt_induction
        (ψ := fun γ : Ord.{w} ↦ ∀ (hγα : γ < α), φ.app γ hγα = ψ.app γ hγα)
        (fun γ ih hγα ↦ by
          rcases hX hγα with ⟨hc⟩
          refine hc.hom_ext fun δ ↦ ?_
          dsimp [stepCocone]
          rw [φ.step_comm δ.2 hγα, ψ.step_comm δ.2 hγα, ih δ.1 δ.2 (Ord.lt_trans δ.2 hγα)])
        β hβα)

private noncomputable def prefixHom {F : C ⥤ C} {α : Ord.{w}}
    {X Y : AlgebraicChain F α} (hX : X.IsProgressiveIteration) :
    ∀ (β : Ord.{w}) (hβα : β ≤ α), X.restrict hβα ⟶ Y.restrict hβα :=
  WellFounded.fix (C := fun β ↦ ∀ (hβα : β ≤ α), X.restrict hβα ⟶ Y.restrict hβα)
    Ord.wellFounded_lt fun β ih hβα ↦
    let appAt : ∀ (γ : Ord.{w}) (hγβ : γ < β),
        (X.restrict hβα).obj γ hγβ ⟶ (Y.restrict hβα).obj γ hγβ := fun γ hγβ ↦
      let hγα : γ < α := Ord.lt_of_lt_of_le hγβ hβα
      let φγ : X.restrict (le_of_lt hγα) ⟶ Y.restrict (le_of_lt hγα) :=
        ih γ hγβ (le_of_lt hγα)
      let coc : Cocone (X.stepDiagram (le_of_lt hγα)) :=
        { pt := Y.obj γ hγα
          ι :=
            { app := fun δ ↦ F.map (φγ.app δ.1 δ.2) ≫ Y.step δ.2 hγα
              naturality := fun {ε δ} f ↦ by
                dsimp
                rw [Category.comp_id, ← Category.assoc, ← F.map_comp,
                  φγ.naturality (leOfHom f) δ.2, F.map_comp, Category.assoc]
                rcases (leOfHom f).lt_or_eq with hlt | heq
                · rw [Y.step_natural hlt δ.2 hγα]
                · subst heq
                  rw [Y.map_id, F.map_id, Category.id_comp] } }
      (hX hγα).some.desc coc
    have happAt_step : ∀ {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β),
        X.step hδγ (Ord.lt_of_lt_of_le hγβ hβα) ≫ appAt γ hγβ =
          F.map ((ih γ hγβ (le_of_lt (Ord.lt_of_lt_of_le hγβ hβα))).app δ hδγ) ≫
            Y.step hδγ (Ord.lt_of_lt_of_le hγβ hβα) := fun {δ γ} hδγ hγβ ↦
      (hX (Ord.lt_of_lt_of_le hγβ hβα)).some.fac _ ⟨δ, hδγ⟩
    have hcoh : ∀ {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β),
        (ih γ hγβ (le_of_lt (Ord.lt_of_lt_of_le hγβ hβα))).app δ hδγ =
          appAt δ (Ord.lt_trans hδγ hγβ) := by
      intro δ γ hδγ hγβ
      let hγα : γ < α := Ord.lt_of_lt_of_le hγβ hβα
      let hδα : δ < α := Ord.lt_trans hδγ hγα
      have : Subsingleton (X.restrict (le_of_lt hδα) ⟶ Y.restrict (le_of_lt hδα)) :=
        subsingleton_hom_of_isProgressiveIteration (hX.restrict (le_of_lt hδα))
      have heqHom : (ih γ hγβ (le_of_lt hγα)).restrict (le_of_lt hδγ) =
          ih δ (Ord.lt_trans hδγ hγβ) (le_of_lt hδα) :=
        Subsingleton.elim _ _
      rcases hX hδα with ⟨hc⟩
      refine hc.hom_ext fun ε ↦ ?_
      dsimp [stepCocone]
      have h1 : (ih γ hγβ (le_of_lt hγα)).app ε.1 (Ord.lt_trans ε.2 hδγ) =
          (ih δ (Ord.lt_trans hδγ hγβ) (le_of_lt hδα)).app ε.1 ε.2 :=
        congrArg (fun f ↦ f.app ε.1 ε.2) heqHom
      rw [(ih γ hγβ (le_of_lt hγα)).step_comm ε.2 hδγ, h1, happAt_step ε.2 (Ord.lt_trans hδγ hγβ)]
    have hstep : ∀ {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β),
        X.step hδγ (Ord.lt_of_lt_of_le hγβ hβα) ≫ appAt γ hγβ =
          F.map (appAt δ (Ord.lt_trans hδγ hγβ)) ≫
            Y.step hδγ (Ord.lt_of_lt_of_le hγβ hβα) := fun {δ γ} hδγ hγβ ↦ by
      rw [happAt_step hδγ hγβ, hcoh hδγ hγβ]
    { app := appAt
      naturality := fun {δ γ} hδγ hγβ ↦ by
        rcases hδγ.lt_or_eq with hlt | heq
        · let hγα : γ < α := Ord.lt_of_lt_of_le hγβ hβα
          let hδα : δ < α := Ord.lt_trans hlt hγα
          rcases hX hδα with ⟨hc⟩
          refine hc.hom_ext fun ε ↦ ?_
          dsimp [stepCocone]
          rw [← Category.assoc, X.step_comp ε.2 hlt hγα, hstep (Ord.lt_trans ε.2 hlt) hγβ,
            ← Category.assoc, hstep ε.2 (Ord.lt_trans hlt hγβ), Category.assoc,
            Y.step_comp ε.2 hlt hγα]
        · subst heq
          rw [X.map_id, Y.map_id, Category.id_comp, Category.comp_id]
      step_comm := fun hδγ hγβ ↦ hstep hδγ hγβ }

/-- Proposition : every progressive iteration `(X, x)` of `F`
over `α` is initial in the category `AlgebraicChain F α` (`Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y)`
for every algebraic chain `Y` of length `α`). -/
theorem isInitial_of_isProgressiveIteration {F : C ⥤ C} {α : Ord.{w}}
    {X : AlgebraicChain F α} (hX : X.IsProgressiveIteration) (Y : AlgebraicChain F α) :
    Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y) := by
  have : Subsingleton (X ⟶ Y) := subsingleton_hom_of_isProgressiveIteration hX
  let φ : X.restrict le_rfl ⟶ Y.restrict le_rfl := prefixHom hX α le_rfl
  exact ⟨⟨{ app := fun β hβ ↦ φ.app β hβ
            naturality := fun hγβ hβ ↦ φ.naturality hγβ hβ
            step_comm := fun hγβ hβ ↦ φ.step_comm hγβ hβ }⟩, inferInstance⟩

end AlgebraicChain

/-! ### Existence and uniqueness of progressive iterations
(`Proposition `) -/

section Existence

attribute [local instance] Classical.propDecidable

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]

private lemma le_succ (δ : Ord.{w}) : δ ≤ Ord.succ δ :=
  Ord.le_def.mpr (Or.inl (Ord.lt_succ_iff.2 le_rfl))

private lemma lt_succ_of_lt {δ γ : Ord.{w}} (hδγ : δ < γ) : δ ≤ Ord.succ γ :=
  Ord.le_def.mpr (Or.inl (Ord.lt_succ_iff.2 (Or.inl hδγ)))

private noncomputable def chainIsoOfProgressive {F : C ⥤ C} {α : Ord.{w}}
    {X Y : AlgebraicChain F α} (hX : X.IsProgressiveIteration) (hY : Y.IsProgressiveIteration) :
    X ≅ Y := by
  have h1 := AlgebraicChain.isInitial_of_isProgressiveIteration hX Y
  have h2 := AlgebraicChain.isInitial_of_isProgressiveIteration hY X
  have : Subsingleton (X ⟶ X) := (AlgebraicChain.isInitial_of_isProgressiveIteration hX X).2
  have : Subsingleton (Y ⟶ Y) := (AlgebraicChain.isInitial_of_isProgressiveIteration hY Y).2
  exact
    { hom := h1.1.some
      inv := h2.1.some
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }

private abbrev ChainIH (F : C ⥤ C) (β : Ord.{w}) : Type (max u v (w + 1)) :=
  ∀ (γ : Ord.{w}), γ < β → { X : AlgebraicChain F (Ord.succ γ) // X.IsProgressiveIteration }

private abbrev ihObj {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β) {γ : Ord.{w}} (hγβ : γ < β) : C :=
  (ih γ hγβ).1.obj γ (Ord.lt_succ_iff.2 le_rfl)

private noncomputable def ihIso {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    (ih δ (Ord.lt_trans hδγ hγβ)).1.restrict (le_succ δ) ≅
      (ih γ hγβ).1.restrict (lt_succ_of_lt hδγ) :=
  chainIsoOfProgressive
    (AlgebraicChain.IsProgressiveIteration.restrict (ih δ (Ord.lt_trans hδγ hγβ)).2 (le_succ δ))
    (AlgebraicChain.IsProgressiveIteration.restrict (ih γ hγβ).2 (lt_succ_of_lt hδγ))

private noncomputable def ihBridge {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    ihObj ih (Ord.lt_trans hδγ hγβ) ⟶
      (ih γ hγβ).1.obj δ (Ord.lt_succ_iff.2 (Or.inl hδγ)) :=
  let coc : Cocone ((ih δ (Ord.lt_trans hδγ hγβ)).1.stepDiagram
      (le_of_lt (Ord.lt_succ_iff.2 le_rfl))) :=
    { pt := (ih γ hγβ).1.obj δ (Ord.lt_succ_iff.2 (Or.inl hδγ))
      ι :=
        { app := fun ε ↦
            F.map ((ihIso ih hδγ hγβ).hom.app ε.1 ε.2) ≫
              (ih γ hγβ).1.step ε.2 (Ord.lt_succ_iff.2 (Or.inl hδγ))
          naturality := fun {ε₁ ε₂} f ↦ by
            dsimp [AlgebraicChain.stepDiagram]
            rw [Category.comp_id, ← Category.assoc, ← F.map_comp,
              (ihIso ih hδγ hγβ).hom.naturality (leOfHom f) ε₂.2, F.map_comp, Category.assoc]
            rcases (leOfHom f).lt_or_eq with hlt | heq
            · rw [(ih γ hγβ).1.step_natural hlt ε₂.2 (Ord.lt_succ_iff.2 (Or.inl hδγ))]
            · subst heq
              rw [(ih γ hγβ).1.map_id, F.map_id, Category.id_comp] } }
  ((ih δ (Ord.lt_trans hδγ hγβ)).2 (hβα := Ord.lt_succ_iff.2 le_rfl)).some.desc coc

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihBridge_step {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (ih δ (Ord.lt_trans hδγ hγβ)).1.step hεδ (Ord.lt_succ_iff.2 le_rfl) ≫ ihBridge ih hδγ hγβ =
      F.map ((ihIso ih hδγ hγβ).hom.app ε hεδ) ≫
        (ih γ hγβ).1.step hεδ (Ord.lt_succ_iff.2 (Or.inl hδγ)) :=
  ((ih δ (Ord.lt_trans hδγ hγβ)).2 (hβα := Ord.lt_succ_iff.2 le_rfl)).some.fac _ ⟨ε, hεδ⟩

private noncomputable def ihInvAt {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    (ih γ hγβ).1.obj δ (Ord.lt_succ_iff.2 (Or.inl hδγ)) ⟶ ihObj ih (Ord.lt_trans hδγ hγβ) :=
  let coc : Cocone ((ih γ hγβ).1.stepDiagram
      (le_of_lt (Ord.lt_succ_iff.2 (Or.inl hδγ)))) :=
    { pt := ihObj ih (Ord.lt_trans hδγ hγβ)
      ι :=
        { app := fun ε ↦
            F.map ((ihIso ih hδγ hγβ).inv.app ε.1 ε.2) ≫
              (ih δ (Ord.lt_trans hδγ hγβ)).1.step ε.2 (Ord.lt_succ_iff.2 le_rfl)
          naturality := fun {ε₁ ε₂} f ↦ by
            dsimp [AlgebraicChain.stepDiagram]
            rw [Category.comp_id, ← Category.assoc, ← F.map_comp,
              (ihIso ih hδγ hγβ).inv.naturality (leOfHom f) ε₂.2, F.map_comp, Category.assoc]
            rcases (leOfHom f).lt_or_eq with hlt | heq
            · rw [(ih δ (Ord.lt_trans hδγ hγβ)).1.step_natural hlt ε₂.2
                (Ord.lt_succ_iff.2 le_rfl)]
            · subst heq
              rw [(ih δ (Ord.lt_trans hδγ hγβ)).1.map_id, F.map_id, Category.id_comp] } }
  ((ih γ hγβ).2 (hβα := Ord.lt_succ_iff.2 (Or.inl hδγ))).some.desc coc

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihInvAt_step {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (ih γ hγβ).1.step hεδ (Ord.lt_succ_iff.2 (Or.inl hδγ)) ≫ ihInvAt ih hδγ hγβ =
      F.map ((ihIso ih hδγ hγβ).inv.app ε hεδ) ≫
        (ih δ (Ord.lt_trans hδγ hγβ)).1.step hεδ (Ord.lt_succ_iff.2 le_rfl) :=
  ((ih γ hγβ).2 (hβα := Ord.lt_succ_iff.2 (Or.inl hδγ))).some.fac _ ⟨ε, hεδ⟩

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihBridge_invAt {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    ihBridge ih hδγ hγβ ≫ ihInvAt ih hδγ hγβ = 𝟙 (ihObj ih (Ord.lt_trans hδγ hγβ)) := by
  obtain ⟨hc⟩ := (ih δ (Ord.lt_trans hδγ hγβ)).2 (hβα := Ord.lt_succ_iff.2 le_rfl)
  refine hc.hom_ext fun ε ↦ ?_
  dsimp [AlgebraicChain.stepCocone]
  rw [Category.comp_id, ← Category.assoc, ihBridge_step ih ε.2 hδγ hγβ, Category.assoc,
    ihInvAt_step ih ε.2 hδγ hγβ, ← Category.assoc, ← F.map_comp]
  have hid : (ihIso ih hδγ hγβ).hom.app ε.1 ε.2 ≫ (ihIso ih hδγ hγβ).inv.app ε.1 ε.2 = 𝟙 _ :=
    congrArg (fun g ↦ g.app ε.1 ε.2) (ihIso ih hδγ hγβ).hom_inv_id
  rw [hid, F.map_id, Category.id_comp]

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihInvAt_bridge {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    ihInvAt ih hδγ hγβ ≫ ihBridge ih hδγ hγβ =
      𝟙 ((ih γ hγβ).1.obj δ (Ord.lt_succ_iff.2 (Or.inl hδγ))) := by
  obtain ⟨hc⟩ := (ih γ hγβ).2 (hβα := Ord.lt_succ_iff.2 (Or.inl hδγ))
  refine hc.hom_ext fun ε ↦ ?_
  dsimp [AlgebraicChain.stepCocone]
  rw [Category.comp_id, ← Category.assoc, ihInvAt_step ih ε.2 hδγ hγβ, Category.assoc,
    ihBridge_step ih ε.2 hδγ hγβ, ← Category.assoc, ← F.map_comp]
  have hid : (ihIso ih hδγ hγβ).inv.app ε.1 ε.2 ≫ (ihIso ih hδγ hγβ).hom.app ε.1 ε.2 = 𝟙 _ :=
    congrArg (fun g ↦ g.app ε.1 ε.2) (ihIso ih hδγ hγβ).inv_hom_id
  rw [hid, F.map_id, Category.id_comp]

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihBridge_comp {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    ihBridge ih hεδ (Ord.lt_trans hδγ hγβ) ≫
      (ihIso ih hδγ hγβ).hom.app ε hεδ =
      ihBridge ih (Ord.lt_trans hεδ hδγ) hγβ := by
  obtain ⟨hc⟩ := (ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).2
    (hβα := Ord.lt_succ_iff.2 le_rfl)
  refine hc.hom_ext fun ζ ↦ ?_
  dsimp [AlgebraicChain.stepCocone]
  rw [← Category.assoc, ihBridge_step ih ζ.2 hεδ (Ord.lt_trans hδγ hγβ), Category.assoc,
    (ihIso ih hδγ hγβ).hom.step_comm ζ.2 hεδ, ← Category.assoc,
    ← F.map_comp, ihBridge_step ih ζ.2 (Ord.lt_trans hεδ hδγ) hγβ]
  refine congrArg (fun m ↦ F.map m ≫ (ih γ hγβ).1.step ζ.2 _) ?_
  have : Subsingleton
      ((ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).1.restrict (le_succ ε) ⟶
        ((ih γ hγβ).1.restrict (lt_succ_of_lt hδγ)).restrict (le_of_lt hεδ)) :=
    (AlgebraicChain.isInitial_of_isProgressiveIteration
      (AlgebraicChain.IsProgressiveIteration.restrict
        (ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).2 (le_succ ε)) _).2
  have hhom : (ihIso ih hεδ (Ord.lt_trans hδγ hγβ)).hom ≫
      ((ihIso ih hδγ hγβ).hom.restrict (le_of_lt hεδ)) =
      { app := fun ξ hξ ↦ (ihIso ih (Ord.lt_trans hεδ hδγ) hγβ).hom.app ξ hξ
        naturality := fun h1 h2 ↦ (ihIso ih (Ord.lt_trans hεδ hδγ) hγβ).hom.naturality h1 h2
        step_comm := fun h1 h2 ↦ (ihIso ih (Ord.lt_trans hεδ hδγ) hγβ).hom.step_comm h1 h2 } :=
    Subsingleton.elim _ _
  exact congrArg (fun f ↦ f.app ζ.1 ζ.2) hhom

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihBridge_nat {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    ihBridge ih hεδ (Ord.lt_trans hδγ hγβ) ≫
        (ih δ (Ord.lt_trans hδγ hγβ)).1.map (le_of_lt hεδ) (Ord.lt_succ_iff.2 le_rfl) ≫
        ihBridge ih hδγ hγβ =
      ihBridge ih (Ord.lt_trans hεδ hδγ) hγβ ≫
        (ih γ hγβ).1.map (le_of_lt hεδ) (Ord.lt_succ_iff.2 (Or.inl hδγ)) := by
  obtain ⟨hc⟩ := (ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).2
    (hβα := Ord.lt_succ_iff.2 le_rfl)
  refine hc.hom_ext fun ζ ↦ ?_
  dsimp [AlgebraicChain.stepCocone]
  rw [← Category.assoc, ihBridge_step ih ζ.2 hεδ (Ord.lt_trans hδγ hγβ), Category.assoc,
    ← Category.assoc ((ih δ (Ord.lt_trans hδγ hγβ)).1.step ζ.2 _),
    (ih δ (Ord.lt_trans hδγ hγβ)).1.step_comp ζ.2 hεδ (Ord.lt_succ_iff.2 le_rfl),
    ihBridge_step ih (Ord.lt_trans ζ.2 hεδ) hδγ hγβ, ← Category.assoc, ← F.map_comp]
  have hhom : ((ihIso ih hεδ (Ord.lt_trans hδγ hγβ)).hom ≫
      ((ihIso ih hδγ hγβ).hom.restrict (le_of_lt hεδ))) =
      { app := fun ξ hξ ↦ (ihIso ih (Ord.lt_trans hεδ hδγ) hγβ).hom.app ξ hξ
        naturality := fun h1 h2 ↦ (ihIso ih (Ord.lt_trans hεδ hδγ) hγβ).hom.naturality h1 h2
        step_comm := fun h1 h2 ↦ (ihIso ih (Ord.lt_trans hεδ hδγ) hγβ).hom.step_comm h1 h2 } := by
    have : Subsingleton
        ((ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).1.restrict (le_succ ε) ⟶
          ((ih γ hγβ).1.restrict (lt_succ_of_lt hδγ)).restrict (le_of_lt hεδ)) :=
      (AlgebraicChain.isInitial_of_isProgressiveIteration
        (AlgebraicChain.IsProgressiveIteration.restrict
          (ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).2 (le_succ ε)) _).2
    exact Subsingleton.elim _ _
  have happ := congrArg (fun g ↦ g.app ζ.1 ζ.2) hhom
  dsimp [AlgebraicChain.Hom.restrict] at happ
  rw [happ, ← Category.assoc ((ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).1.step ζ.2 _),
    ihBridge_step ih ζ.2 (Ord.lt_trans hεδ hδγ) hγβ, Category.assoc,
    (ih γ hγβ).1.step_comp ζ.2 hεδ (Ord.lt_succ_iff.2 (Or.inl hδγ))]

private noncomputable def ihMapPre {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγβ : γ < β) :
    ihObj ih (Ord.lt_of_le_of_lt hδγ hγβ) ⟶ ihObj ih hγβ :=
  if h : δ = γ then
    eqToHom (by subst h; rfl)
  else
    ihBridge ih (lt_of_le_of_ne hδγ h) hγβ ≫ (ih γ hγβ).1.map hδγ (Ord.lt_succ_iff.2 le_rfl)

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihMapPre_eq {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hlt : δ < γ) (hγβ : γ < β) :
    ihMapPre ih (le_of_lt hlt) hγβ =
      ihBridge ih hlt hγβ ≫ (ih γ hγβ).1.map (le_of_lt hlt) (Ord.lt_succ_iff.2 le_rfl) := by
  simp [ihMapPre, ne_of_lt hlt]

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihMapPre_id {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    (γ : Ord.{w}) (hγβ : γ < β) : ihMapPre ih le_rfl hγβ = 𝟙 (ihObj ih hγβ) := by
  unfold ihMapPre
  rw [dite_eq_left rfl]
  exact eqToHom_refl (ihObj ih hγβ) rfl

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihMapPre_comp {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {ε δ γ : Ord.{w}} (hεδ : ε ≤ δ) (hδγ : δ ≤ γ) (hγβ : γ < β) :
    ihMapPre ih (le_trans hεδ hδγ) hγβ =
      ihMapPre ih hεδ (Ord.lt_of_le_of_lt hδγ hγβ) ≫ ihMapPre ih hδγ hγβ := by
  rcases hεδ.lt_or_eq with h1 | rfl
  · rcases hδγ.lt_or_eq with h2 | rfl
    · rw [ihMapPre_eq ih (Ord.lt_trans h1 h2) hγβ, ihMapPre_eq ih h1 (Ord.lt_of_le_of_lt hδγ hγβ),
        ihMapPre_eq ih h2 hγβ, Category.assoc (ihBridge ih h1 _),
        ← Category.assoc ((ih δ _).1.map _ _), ← Category.assoc (ihBridge ih h1 _),
        ihBridge_nat ih h1 h2 hγβ, Category.assoc, ← (ih γ hγβ).1.map_comp]
    · rw [ihMapPre_id, Category.comp_id]
  · rw [ihMapPre_id, Category.id_comp]

private noncomputable def ihStepPre {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    F.obj (ihObj ih (Ord.lt_trans hδγ hγβ)) ⟶ ihObj ih hγβ :=
  F.map (ihBridge ih hδγ hγβ) ≫ (ih γ hγβ).1.step hδγ (Ord.lt_succ_iff.2 le_rfl)

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihStepPre_nat {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    F.map (ihMapPre ih (le_of_lt hεδ) (Ord.lt_trans hδγ hγβ)) ≫ ihStepPre ih hδγ hγβ =
      ihStepPre ih (Ord.lt_trans hεδ hδγ) hγβ := by
  dsimp [ihStepPre]
  rw [ihMapPre_eq ih hεδ (Ord.lt_trans hδγ hγβ), F.map_comp, ← F.map_comp,
    ← Category.assoc (F.map _), ← F.map_comp, Category.assoc (ihBridge ih hεδ _),
    ihBridge_nat ih hεδ hδγ hγβ, F.map_comp, Category.assoc,
    (ih γ hγβ).1.step_natural hεδ hδγ (Ord.lt_succ_iff.2 le_rfl)]

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihStepPre_comp {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    ihStepPre ih hεδ (Ord.lt_trans hδγ hγβ) ≫ ihMapPre ih (le_of_lt hδγ) hγβ =
      ihStepPre ih (Ord.lt_trans hεδ hδγ) hγβ := by
  dsimp [ihStepPre]
  rw [ihMapPre_eq ih hδγ hγβ, ← Category.assoc, Category.assoc (F.map (ihBridge ih hεδ _)),
    ihBridge_step ih hεδ hδγ hγβ, ← Category.assoc, ← F.map_comp,
    ihBridge_comp ih hεδ hδγ hγβ, Category.assoc,
    (ih γ hγβ).1.step_comp hεδ hδγ (Ord.lt_succ_iff.2 le_rfl)]

private noncomputable def ihDiag {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β) :
    Ord.Downset β ⥤ C where
  obj γ := F.obj (ihObj ih γ.2)
  map f := F.map (ihMapPre ih (leOfHom f) _)
  map_id γ := by simp [ihMapPre_id]
  map_comp f g := by
    rw [← F.map_comp]
    exact congrArg F.map (ihMapPre_comp ih (leOfHom f) (leOfHom g) _)

private noncomputable abbrev ihColimit {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β) : C :=
  have : HasColimitsOfShape (Ord.Downset β) C := SmallDownset.hasColimitsOfShape_downset β
  colimit (ihDiag ih)

private noncomputable def ihStepTo {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {γ : Ord.{w}} (hγβ : γ < β) : F.obj (ihObj ih hγβ) ⟶ ihColimit ih :=
  have : HasColimitsOfShape (Ord.Downset β) C := SmallDownset.hasColimitsOfShape_downset β
  colimit.ι (ihDiag ih) ⟨γ, hγβ⟩

private theorem ihStepTo_nat {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    F.map (ihMapPre ih (le_of_lt hδγ) hγβ) ≫ ihStepTo ih hγβ =
      ihStepTo ih (Ord.lt_trans hδγ hγβ) := by
  have : HasColimitsOfShape (Ord.Downset β) C := SmallDownset.hasColimitsOfShape_downset β
  dsimp [ihStepTo, ihColimit]
  exact colimit.w (ihDiag ih) (homOfLE (le_of_lt hδγ) :
    (⟨δ, Ord.lt_trans hδγ hγβ⟩ : Ord.Downset β) ⟶ ⟨γ, hγβ⟩)

omit [HasColimitsOfSize.{w, w, v, u} C] in
private theorem ihInvAt_nat {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγβ : γ < β) :
    (ih γ hγβ).1.map (le_of_lt hεδ) (Ord.lt_succ_iff.2 (Or.inl hδγ)) ≫ ihInvAt ih hδγ hγβ =
      ihInvAt ih (Ord.lt_trans hεδ hδγ) hγβ ≫
        ihMapPre ih (le_of_lt hεδ) (Ord.lt_trans hδγ hγβ) := by
  obtain ⟨hc⟩ := (ih γ hγβ).2 (hβα := Ord.lt_succ_iff.2 (Or.inl (Ord.lt_trans hεδ hδγ)))
  refine hc.hom_ext fun ζ ↦ ?_
  dsimp [AlgebraicChain.stepCocone]
  rw [← Category.assoc, (ih γ hγβ).1.step_comp ζ.2 hεδ (Ord.lt_succ_iff.2 (Or.inl hδγ)),
    ihInvAt_step ih (Ord.lt_trans ζ.2 hεδ) hδγ hγβ, ← Category.assoc,
    ihInvAt_step ih ζ.2 (Ord.lt_trans hεδ hδγ) hγβ, Category.assoc,
    ihMapPre_eq ih hεδ (Ord.lt_trans hδγ hγβ),
    ← Category.assoc ((ih ε (Ord.lt_trans (Ord.lt_trans hεδ hδγ) hγβ)).1.step ζ.2 _),
    ihBridge_step ih ζ.2 hεδ (Ord.lt_trans hδγ hγβ), Category.assoc,
    (ih δ (Ord.lt_trans hδγ hγβ)).1.step_comp ζ.2 hεδ (Ord.lt_succ_iff.2 le_rfl),
    ← Category.assoc, ← F.map_comp]
  refine congrArg (fun m ↦ F.map m ≫ (ih δ (Ord.lt_trans hδγ hγβ)).1.step _ _) ?_
  have hinv_comp :
      ((ihIso ih (Ord.lt_trans hεδ hδγ) hγβ).inv.restrict (le_rfl : ε ≤ ε)) ≫
        (ihIso ih hεδ (Ord.lt_trans hδγ hγβ)).hom =
        { app := fun ξ hξ ↦ (ihIso ih hδγ hγβ).inv.app ξ (Ord.lt_trans hξ hεδ)
          naturality := fun h1 h2 ↦
            (ihIso ih hδγ hγβ).inv.naturality h1 (Ord.lt_trans h2 hεδ)
          step_comm := fun h1 h2 ↦
            (ihIso ih hδγ hγβ).inv.step_comm h1 (Ord.lt_trans h2 hεδ) } := by
    have : Subsingleton
        (((ih γ hγβ).1.restrict (lt_succ_of_lt (Ord.lt_trans hεδ hδγ))).restrict
            (le_rfl : ε ≤ ε) ⟶
          (ih δ (Ord.lt_trans hδγ hγβ)).1.restrict (lt_succ_of_lt hεδ)) :=
      (AlgebraicChain.isInitial_of_isProgressiveIteration
        (AlgebraicChain.IsProgressiveIteration.restrict
          (AlgebraicChain.IsProgressiveIteration.restrict
            (ih γ hγβ).2 (lt_succ_of_lt (Ord.lt_trans hεδ hδγ)))
          (le_rfl : ε ≤ ε)) _).2
    exact Subsingleton.elim _ _
  exact (congrArg (fun g ↦ g.app ζ.1 ζ.2) hinv_comp).symm

private noncomputable def ihMapTo {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {γ : Ord.{w}} (hγβ : γ < β) : ihObj ih hγβ ⟶ ihColimit ih :=
  let coc : Cocone ((ih γ hγβ).1.stepDiagram (le_of_lt (Ord.lt_succ_iff.2 le_rfl))) :=
    { pt := ihColimit ih
      ι :=
        { app := fun δ ↦ F.map (ihInvAt ih δ.2 hγβ) ≫ ihStepTo ih (Ord.lt_trans δ.2 hγβ)
          naturality := fun {ε δ} f ↦ by
            dsimp [AlgebraicChain.stepDiagram]
            rw [Category.comp_id]
            rcases (leOfHom f).lt_or_eq with hlt | heq
            · rw [← Category.assoc, ← F.map_comp, ihInvAt_nat ih hlt δ.2 hγβ, F.map_comp,
                Category.assoc, ihStepTo_nat ih hlt (Ord.lt_trans δ.2 hγβ)]
            · subst heq
              rw [(ih γ hγβ).1.map_id, F.map_id, Category.id_comp] } }
  ((ih γ hγβ).2 (hβα := Ord.lt_succ_iff.2 le_rfl)).some.desc coc

private theorem ihMapTo_step {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    ihStepPre ih hδγ hγβ ≫ ihMapTo ih hγβ = ihStepTo ih (Ord.lt_trans hδγ hγβ) := by
  have hfac : ((ih γ hγβ).1.stepCocone (Ord.lt_succ_iff.2 le_rfl)).ι.app ⟨δ, hδγ⟩ ≫
      ihMapTo ih hγβ = F.map (ihInvAt ih hδγ hγβ) ≫ ihStepTo ih (Ord.lt_trans hδγ hγβ) :=
    ((ih γ hγβ).2 (hβα := Ord.lt_succ_iff.2 le_rfl)).some.fac _ ⟨δ, hδγ⟩
  dsimp [ihStepPre, AlgebraicChain.stepCocone] at hfac ⊢
  rw [Category.assoc, hfac, ← Category.assoc, ← F.map_comp, ihBridge_invAt ih hδγ hγβ,
    F.map_id, Category.id_comp]

private theorem ihMapTo_comp {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγβ : γ < β) :
    ihMapPre ih (le_of_lt hδγ) hγβ ≫ ihMapTo ih hγβ = ihMapTo ih (Ord.lt_trans hδγ hγβ) := by
  obtain ⟨hc⟩ := (ih δ (Ord.lt_trans hδγ hγβ)).2 (hβα := Ord.lt_succ_iff.2 le_rfl)
  refine hc.hom_ext fun ε ↦ ?_
  dsimp [AlgebraicChain.stepCocone]
  have h1 : (ih δ (Ord.lt_trans hδγ hγβ)).1.step ε.2 (Ord.lt_succ_iff.2 le_rfl) =
      F.map (ihInvAt ih ε.2 (Ord.lt_trans hδγ hγβ)) ≫ ihStepPre ih ε.2 (Ord.lt_trans hδγ hγβ) := by
    dsimp [ihStepPre]
    rw [← Category.assoc, ← F.map_comp, ihInvAt_bridge ih ε.2 (Ord.lt_trans hδγ hγβ), F.map_id,
      Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc, Category.assoc,
    ← Category.assoc (ihStepPre ih ε.2 (Ord.lt_trans hδγ hγβ)),
    ihStepPre_comp ih ε.2 hδγ hγβ, ihMapTo_step ih (Ord.lt_trans ε.2 hδγ) hγβ,
    Category.assoc, ihMapTo_step ih ε.2 (Ord.lt_trans hδγ hγβ)]

private lemma dite_eq {α : Sort*} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by
  split_ifs; rfl

private lemma dite_ne {α : Sort*} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α}
    (h : ¬ p) : (if hp : p then a hp else b hp) = b h := by
  split_ifs; rfl

private noncomputable abbrev extendChainSuccObj {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    (γ : Ord.{w}) (hγ : γ < Ord.succ β) : C :=
  if h : γ = β then ihColimit ih
  else ihObj ih (Or.resolve_right (Ord.lt_succ_iff.1 hγ) h)

private lemma extendChainSuccObj_eq {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {γ : Ord.{w}} (hγ : γ < Ord.succ β) (h : γ = β) :
    extendChainSuccObj ih γ hγ = ihColimit ih :=
  dite_eq h

private lemma extendChainSuccObj_ne {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {γ : Ord.{w}} (hγ : γ < Ord.succ β) (h : γ ≠ β) :
    extendChainSuccObj ih γ hγ = ihObj ih (Or.resolve_right (Ord.lt_succ_iff.1 hγ) h) :=
  dite_ne h

private noncomputable def extendChainSuccMap {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β) :
    extendChainSuccObj ih δ (Ord.lt_of_le_of_lt hδγ hγ) ⟶ extendChainSuccObj ih γ hγ :=
  if hγeq : γ = β then
    if hδeq : δ = β then
      eqToHom (by rw [extendChainSuccObj_eq ih _ hδeq, extendChainSuccObj_eq ih _ hγeq])
    else
      let hδlt : δ < β := Or.resolve_right (Ord.lt_succ_iff.1 (Ord.lt_of_le_of_lt hδγ hγ)) hδeq
      eqToHom (extendChainSuccObj_ne ih _ hδeq) ≫
        ihMapTo ih hδlt ≫ eqToHom (extendChainSuccObj_eq ih _ hγeq).symm
  else
    let hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq
    let hδeq : δ ≠ β := ne_of_lt (Ord.lt_of_le_of_lt hδγ hγlt)
    eqToHom (extendChainSuccObj_ne ih _ hδeq) ≫ ihMapPre ih hδγ hγlt ≫
      eqToHom (extendChainSuccObj_ne ih _ hγeq).symm

private lemma extendChainSuccMap_eq_eq {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β) (hδeq : δ = β) (hγeq : γ = β) :
    extendChainSuccMap ih hδγ hγ =
      eqToHom (by rw [extendChainSuccObj_eq ih _ hδeq, extendChainSuccObj_eq ih _ hγeq]) := by
  dsimp [extendChainSuccMap]
  rw [dite_eq hγeq, dite_eq hδeq]

private lemma extendChainSuccMap_ne_eq {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β) (hδeq : δ ≠ β) (hγeq : γ = β) :
    extendChainSuccMap ih hδγ hγ =
      eqToHom (extendChainSuccObj_ne ih _ hδeq) ≫
        ihMapTo ih (Or.resolve_right (Ord.lt_succ_iff.1 (Ord.lt_of_le_of_lt hδγ hγ)) hδeq) ≫
        eqToHom (extendChainSuccObj_eq ih _ hγeq).symm := by
  dsimp [extendChainSuccMap]
  rw [dite_eq hγeq, dite_ne hδeq]

private lemma extendChainSuccMap_ne_ne {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β) (hγeq : γ ≠ β) :
    extendChainSuccMap ih hδγ hγ =
      eqToHom (extendChainSuccObj_ne ih _ (ne_of_lt (Ord.lt_of_le_of_lt hδγ
        (Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq)))) ≫
        ihMapPre ih hδγ (Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq) ≫
        eqToHom (extendChainSuccObj_ne ih _ hγeq).symm := by
  dsimp [extendChainSuccMap]
  rw [dite_ne hγeq]

private lemma extendChainSuccMap_id {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    (γ : Ord.{w}) (hγ : γ < Ord.succ β) :
    extendChainSuccMap ih (le_refl γ) hγ = 𝟙 (extendChainSuccObj ih γ hγ) := by
  by_cases hγeq : γ = β
  · rw [extendChainSuccMap_eq_eq ih (le_refl γ) hγ hγeq hγeq, eqToHom_refl]
  · rw [extendChainSuccMap_ne_ne ih (le_refl γ) hγ hγeq, ihMapPre_id,
      Category.id_comp, eqToHom_trans, eqToHom_refl]

private lemma extendChainSuccMap_comp {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {ε δ γ : Ord.{w}} (hεδ : ε ≤ δ) (hδγ : δ ≤ γ) (hγ : γ < Ord.succ β) :
    extendChainSuccMap ih (le_trans hεδ hδγ) hγ =
      extendChainSuccMap ih hεδ (Ord.lt_of_le_of_lt hδγ hγ) ≫ extendChainSuccMap ih hδγ hγ := by
  by_cases hγeq : γ = β
  · by_cases hδeq : δ = β
    · by_cases hεeq : ε = β
      · rw [extendChainSuccMap_eq_eq ih _ _ hεeq hδeq, extendChainSuccMap_eq_eq ih _ _ hδeq hγeq,
          extendChainSuccMap_eq_eq ih _ _ hεeq hγeq, eqToHom_trans]
      · rw [extendChainSuccMap_ne_eq ih _ _ hεeq hδeq, extendChainSuccMap_eq_eq ih _ _ hδeq hγeq,
          extendChainSuccMap_ne_eq ih _ _ hεeq hγeq, Category.assoc, Category.assoc, eqToHom_trans]
    · have hεeq : ε ≠ β := by
        intro h
        exact hδeq (le_antisymm (Ord.lt_succ_iff.1 (Ord.lt_of_le_of_lt hδγ hγ)) (h ▸ hεδ))
      have hδlt : δ < β := Or.resolve_right (Ord.lt_succ_iff.1 (Ord.lt_of_le_of_lt hδγ hγ)) hδeq
      rw [extendChainSuccMap_ne_ne ih _ _ hδeq, extendChainSuccMap_ne_eq ih _ _ hδeq hγeq,
        extendChainSuccMap_ne_eq ih _ _ hεeq hγeq]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      congr 1
      rw [← Category.assoc]
      congr 1
      rcases hεδ.lt_or_eq with hlt | heq
      · exact (ihMapTo_comp ih hlt hδlt).symm
      · subst heq
        rw [ihMapPre_id, Category.id_comp]
  · have hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq
    have hδeq : δ ≠ β := ne_of_lt (Ord.lt_of_le_of_lt hδγ hγlt)
    rw [extendChainSuccMap_ne_ne ih _ _ hδeq, extendChainSuccMap_ne_ne ih _ _ hγeq,
      extendChainSuccMap_ne_ne ih _ _ hγeq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    rw [← Category.assoc, ihMapPre_comp]

private noncomputable def extendChainSuccStep {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγ : γ < Ord.succ β) :
    F.obj (extendChainSuccObj ih δ (Ord.lt_trans hδγ hγ)) ⟶ extendChainSuccObj ih γ hγ :=
  if hγeq : γ = β then
    let hδlt : δ < β := hγeq ▸ hδγ
    eqToHom (congrArg F.obj (extendChainSuccObj_ne ih _ (ne_of_lt hδlt))) ≫
      ihStepTo ih hδlt ≫ eqToHom (extendChainSuccObj_eq ih _ hγeq).symm
  else
    let hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq
    let hδlt : δ < β := Ord.lt_trans hδγ hγlt
    eqToHom (congrArg F.obj (extendChainSuccObj_ne ih _ (ne_of_lt hδlt))) ≫
      ihStepPre ih hδγ hγlt ≫ eqToHom (extendChainSuccObj_ne ih _ hγeq).symm

private lemma extendChainSuccStep_eq {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγ : γ < Ord.succ β) (hγeq : γ = β) :
    extendChainSuccStep ih hδγ hγ =
      eqToHom (congrArg F.obj (extendChainSuccObj_ne ih _ (ne_of_lt (hγeq ▸ hδγ)))) ≫
        ihStepTo ih (hγeq ▸ hδγ) ≫ eqToHom (extendChainSuccObj_eq ih _ hγeq).symm := by
  dsimp [extendChainSuccStep]
  rw [dite_eq hγeq]

private lemma extendChainSuccStep_ne {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {δ γ : Ord.{w}} (hδγ : δ < γ) (hγ : γ < Ord.succ β) (hγeq : γ ≠ β) :
    extendChainSuccStep ih hδγ hγ =
      eqToHom (congrArg F.obj (extendChainSuccObj_ne ih _ (ne_of_lt (Ord.lt_trans hδγ
        (Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq))))) ≫
        ihStepPre ih hδγ (Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq) ≫
        eqToHom (extendChainSuccObj_ne ih _ hγeq).symm := by
  dsimp [extendChainSuccStep]
  rw [dite_ne hγeq]

private lemma extendChainSuccStep_natural {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγ : γ < Ord.succ β) :
    F.map (extendChainSuccMap ih (le_of_lt hεδ) (Ord.lt_trans hδγ hγ)) ≫
        extendChainSuccStep ih hδγ hγ =
      extendChainSuccStep ih (Ord.lt_trans hεδ hδγ) hγ := by
  by_cases hγeq : γ = β
  · have hδlt : δ < β := hγeq ▸ hδγ
    have hδeq : δ ≠ β := ne_of_lt hδlt
    rw [extendChainSuccMap_ne_ne ih _ _ hδeq, extendChainSuccStep_eq ih _ _ hγeq,
      extendChainSuccStep_eq ih _ _ hγeq]
    simp only [F.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    congr 1
    rw [← Category.assoc, ihStepTo_nat ih hεδ hδlt]
  · have hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq
    have hδlt : δ < β := Ord.lt_trans hδγ hγlt
    rw [extendChainSuccMap_ne_ne ih _ _ (ne_of_lt hδlt), extendChainSuccStep_ne ih _ _ hγeq,
      extendChainSuccStep_ne ih _ _ hγeq]
    simp only [F.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    congr 1
    rw [← Category.assoc, ihStepPre_nat ih hεδ hδγ hγlt]

private lemma extendChainSuccStep_comp {F : C ⥤ C} {β : Ord.{w}} (ih : ChainIH F β)
    {ε δ γ : Ord.{w}} (hεδ : ε < δ) (hδγ : δ < γ) (hγ : γ < Ord.succ β) :
    extendChainSuccStep ih hεδ (Ord.lt_trans hδγ hγ) ≫ extendChainSuccMap ih (le_of_lt hδγ) hγ =
      extendChainSuccStep ih (Ord.lt_trans hεδ hδγ) hγ := by
  by_cases hγeq : γ = β
  · have hδlt : δ < β := hγeq ▸ hδγ
    have hδeq : δ ≠ β := ne_of_lt hδlt
    rw [extendChainSuccStep_ne ih _ _ hδeq, extendChainSuccMap_ne_eq ih _ _ hδeq hγeq,
      extendChainSuccStep_eq ih _ _ hγeq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    rw [← Category.assoc]
    congr 1
    exact ihMapTo_step ih hεδ hδlt
  · have hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγ) hγeq
    have hδlt : δ < β := Ord.lt_trans hδγ hγlt
    rw [extendChainSuccStep_ne ih _ _ (ne_of_lt hδlt), extendChainSuccMap_ne_ne ih _ _ hγeq,
      extendChainSuccStep_ne ih _ _ hγeq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    rw [← Category.assoc, ihStepPre_comp ih hεδ hδγ hγlt]

private noncomputable abbrev extendChainSucc (F : C ⥤ C) (β : Ord.{w}) (ih : ChainIH F β) :
    AlgebraicChain F (Ord.succ β) where
  obj := extendChainSuccObj ih
  map := extendChainSuccMap ih
  map_id := extendChainSuccMap_id ih
  map_comp := extendChainSuccMap_comp ih
  step := extendChainSuccStep ih
  step_natural := extendChainSuccStep_natural ih
  step_comp := extendChainSuccStep_comp ih

private theorem extendChainSucc_isProgressiveIteration (F : C ⥤ C) (β : Ord.{w})
    (ih : ChainIH F β) : (extendChainSucc F β ih).IsProgressiveIteration := by
  intro γ hγs
  by_cases hγeq : γ = β
  · subst hγeq
    have : HasColimitsOfShape (Ord.Downset γ) C := SmallDownset.hasColimitsOfShape_downset γ
    have hObjEq : ∀ (δ : Ord.Downset γ),
        ihObj ih δ.2 =
          extendChainSuccObj ih δ.1 (Ord.lt_of_lt_of_le δ.2 (le_of_lt hγs)) :=
      fun δ ↦ (extendChainSuccObj_ne ih (Ord.lt_of_lt_of_le δ.2 (le_of_lt hγs))
        (ne_of_lt δ.2)).symm
    let diagIso : ihDiag ih ≅ (extendChainSucc F γ ih).stepDiagram (le_of_lt hγs) :=
      { hom :=
          { app := fun δ ↦ eqToHom (congrArg F.obj (hObjEq δ))
            naturality := fun {ε δ} f ↦ by
              dsimp [ihDiag, AlgebraicChain.stepDiagram, extendChainSucc]
              rw [extendChainSuccMap_ne_ne ih (leOfHom f) _ (ne_of_lt δ.2), F.map_comp,
                F.map_comp, eqToHom_map, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
                Category.id_comp] }
        inv :=
          { app := fun δ ↦ eqToHom (congrArg F.obj (hObjEq δ)).symm
            naturality := fun {ε δ} f ↦ by
              dsimp [ihDiag, AlgebraicChain.stepDiagram, extendChainSucc]
              rw [extendChainSuccMap_ne_ne ih (leOfHom f) _ (ne_of_lt δ.2), F.map_comp,
                F.map_comp, eqToHom_map, eqToHom_map, Category.assoc, Category.assoc,
                eqToHom_trans, eqToHom_refl, Category.comp_id] }
        hom_inv_id := by ext δ; dsimp; exact eqToHom_trans _ _
        inv_hom_id := by ext δ; dsimp; exact eqToHom_trans _ _ }
    have hpt : (colimit.cocone (ihDiag ih)).pt =
        ((extendChainSucc F γ ih).stepCocone hγs).pt :=
      (extendChainSuccObj_eq ih hγs rfl).symm
    let isoCoc : (Cocone.precompose diagIso.inv).obj (colimit.cocone (ihDiag ih)) ≅
        (extendChainSucc F γ ih).stepCocone hγs :=
      Cocone.ext (eqToIso hpt) fun δ ↦ by
        dsimp [ihDiag, Cocone.precompose, colimit.cocone, diagIso, AlgebraicChain.stepCocone,
          extendChainSucc]
        rw [extendChainSuccStep_eq ih δ.2 hγs rfl, Category.assoc]
        rfl
    exact ⟨(IsColimit.equivOfNatIsoOfIso diagIso _ _ isoCoc) (colimit.isColimit (ihDiag ih))⟩
  · have hγlt : γ < β := Or.resolve_right (Ord.lt_succ_iff.1 hγs) hγeq
    obtain ⟨hc⟩ := (ih γ hγlt).2 (hβα := Ord.lt_succ_iff.2 le_rfl)
    have hObjEq : ∀ (δ : Ord.Downset γ),
        ihObj ih (Ord.lt_trans δ.2 hγlt) =
          extendChainSuccObj ih δ.1 (Ord.lt_of_lt_of_le δ.2 (le_of_lt hγs)) :=
      fun δ ↦ (extendChainSuccObj_ne ih (Ord.lt_of_lt_of_le δ.2 (le_of_lt hγs))
        (ne_of_lt (Ord.lt_trans δ.2 hγlt))).symm
    let diagIso : (ih γ hγlt).1.stepDiagram (le_of_lt (Ord.lt_succ_iff.2 le_rfl)) ≅
        (extendChainSucc F β ih).stepDiagram (le_of_lt hγs) :=
      { hom :=
          { app := fun δ ↦ F.map (ihInvAt ih δ.2 hγlt) ≫ eqToHom (congrArg F.obj (hObjEq δ))
            naturality := fun {ε δ} f ↦ by
              dsimp [AlgebraicChain.stepDiagram, extendChainSucc]
              rcases (leOfHom f).lt_or_eq with hlt | heq
              · have hδβ : δ.1 < β := Ord.lt_trans δ.2 hγlt
                rw [extendChainSuccMap_ne_ne ih (le_of_lt hlt) _ (ne_of_lt hδβ), F.map_comp,
                  F.map_comp, eqToHom_map, eqToHom_map,
                  Category.assoc (F.map (ihInvAt ih ε.2 hγlt)), eqToHom_trans_assoc,
                  eqToHom_refl, Category.id_comp, ← Category.assoc (F.map ((ih γ hγlt).1.map _ _)),
                  ← F.map_comp, ihInvAt_nat ih hlt δ.2 hγlt, F.map_comp, Category.assoc]
              · subst heq
                rw [(ih γ hγlt).1.map_id, extendChainSuccMap_id, F.map_id, F.map_id,
                  Category.id_comp, Category.comp_id] }
        inv :=
          { app := fun δ ↦ eqToHom (congrArg F.obj (hObjEq δ)).symm ≫ F.map (ihBridge ih δ.2 hγlt)
            naturality := fun {ε δ} f ↦ by
              dsimp [AlgebraicChain.stepDiagram, extendChainSucc]
              rcases (leOfHom f).lt_or_eq with hlt | heq
              · have hδβ : δ.1 < β := Ord.lt_trans δ.2 hγlt
                rw [extendChainSuccMap_ne_ne ih (le_of_lt hlt) _ (ne_of_lt hδβ), F.map_comp,
                  F.map_comp, eqToHom_map, eqToHom_map, Category.assoc (eqToHom _),
                  Category.assoc (F.map (ihMapPre ih _ _)), eqToHom_trans_assoc, eqToHom_refl,
                  Category.id_comp, ← F.map_comp, ihMapPre_eq ih hlt hδβ,
                  Category.assoc (ihBridge ih hlt hδβ),
                  ihBridge_nat ih hlt δ.2 hγlt, F.map_comp, Category.assoc]
              · subst heq
                rw [(ih γ hγlt).1.map_id, extendChainSuccMap_id, F.map_id, F.map_id,
                  Category.id_comp, Category.comp_id] }
        hom_inv_id := by
          ext δ
          dsimp
          rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            ← F.map_comp, ihInvAt_bridge ih δ.2 hγlt, F.map_id]
        inv_hom_id := by
          ext δ
          dsimp
          rw [Category.assoc, ← Category.assoc (F.map _), ← F.map_comp,
            ihBridge_invAt ih δ.2 hγlt, F.map_id, Category.id_comp, eqToHom_trans,
            eqToHom_refl] }
    have hpt : ((ih γ hγlt).1.stepCocone (Ord.lt_succ_iff.2 le_rfl)).pt =
        ((extendChainSucc F β ih).stepCocone hγs).pt :=
      (extendChainSuccObj_ne ih hγs hγeq).symm
    let isoCoc : (Cocone.precompose diagIso.inv).obj
        ((ih γ hγlt).1.stepCocone (Ord.lt_succ_iff.2 le_rfl)) ≅
        (extendChainSucc F β ih).stepCocone hγs :=
      Cocone.ext (eqToIso hpt) fun δ ↦ by
        dsimp [Cocone.precompose, diagIso, AlgebraicChain.stepCocone, extendChainSucc]
        rw [extendChainSuccStep_ne ih δ.2 hγs hγeq]
        dsimp [ihStepPre]
        simp only [Category.assoc]
        rfl
    exact ⟨(IsColimit.equivOfNatIsoOfIso diagIso _ _ isoCoc) hc⟩

private noncomputable def globalChainSucc (F : C ⥤ C) :
    ∀ (β : Ord.{w}), { X : AlgebraicChain F (Ord.succ β) // X.IsProgressiveIteration } :=
  WellFounded.fix
    (C := fun β ↦ { X : AlgebraicChain F (Ord.succ β) // X.IsProgressiveIteration })
    Ord.wellFounded_lt fun β ih ↦
    ⟨extendChainSucc F β ih, extendChainSucc_isProgressiveIteration F β ih⟩

/-- Canonical progressive iteration of `F` over any constructive ordinal `α : Ord.{w}`
(Proposition ). -/
noncomputable def globalProgressiveChain (F : C ⥤ C) (α : Ord.{w}) : AlgebraicChain F α :=
  (globalChainSucc F α).1.restrict (le_succ α)

theorem isProgressiveIteration_globalProgressiveChain (F : C ⥤ C) (α : Ord.{w}) :
    (globalProgressiveChain F α).IsProgressiveIteration :=
  AlgebraicChain.IsProgressiveIteration.restrict (X := (globalChainSucc F α).1)
    (globalChainSucc F α).2 (le_succ α)

/-- Proposition : for every ordinal `α`, there exists
a progressive iteration of `F` over `α`, and any two progressive iterations over `α` are
uniquely isomorphic. -/
theorem existsUnique_progressiveIteration (F : C ⥤ C) (α : Ord.{w}) :
    (∃ X : AlgebraicChain F α, X.IsProgressiveIteration) ∧
      ∀ {X Y : AlgebraicChain F α}, X.IsProgressiveIteration → Y.IsProgressiveIteration →
        Nonempty (X ≅ Y) ∧ Subsingleton (X ⟶ Y) := by
  refine ⟨⟨globalProgressiveChain F α, isProgressiveIteration_globalProgressiveChain F α⟩, ?_⟩
  intro X Y hX hY
  exact ⟨⟨chainIsoOfProgressive hX hY⟩, (AlgebraicChain.isInitial_of_isProgressiveIteration hX Y).2⟩

end Existence

/-! ### Constructive Adámek Theorem ( & ) -/

section Adamek

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]

/-- Theorems  and  (Constructive Adámek Theorem):
if `λ` is a limit ordinal and `F : C ⥤ C` preserves colimits of shape `⇓ λ`, then `F` admits an
initial algebra. -/
theorem exists_isInitial_algebra (lam : Ord.{w}) (hlam : Ord.IsLimitOrdinal lam)
    (F : C ⥤ C) [PreservesColimitsOfShape (Ord.Downset lam) F] :
    ∃ I : Endofunctor.Algebra F, Nonempty (IsInitial I) := by
  have : HasColimitsOfShape (Ord.Downset lam) C := SmallDownset.hasColimitsOfShape_downset lam
  let X := globalProgressiveChain F lam
  have hX : X.IsProgressiveIteration := isProgressiveIteration_globalProgressiveChain F lam
  let Iobj : C := colimit X.toFunctor
  let colI : IsColimit (colimit.cocone X.toFunctor) := colimit.isColimit X.toFunctor
  let colFI : IsColimit (F.mapCocone (colimit.cocone X.toFunctor)) :=
    isColimitOfPreserves F colI
  let witness : ∀ (β : Ord.Downset lam), { α : Ord.{w} // β.1 < α ∧ α < lam } := fun β ↦
    let hex := hlam β.1 β.2 β.1 β.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).1⟩
  let hLeg : ∀ (β : Ord.Downset lam), F.obj (X.obj β.1 β.2) ⟶ Iobj := fun β ↦
    X.step (witness β).2.1 (witness β).2.2 ≫
      colimit.ι X.toFunctor ⟨(witness β).1, (witness β).2.2⟩
  have hhLeg_eq : ∀ {β α : Ord.{w}} (hβα : β < α) (hal : α < lam),
      hLeg ⟨β, Ord.lt_trans hβα hal⟩ =
        X.step hβα hal ≫ colimit.ι X.toFunctor ⟨α, hal⟩ := by
    intro β α hβα hal
    let w := witness ⟨β, Ord.lt_trans hβα hal⟩
    obtain ⟨α'', ha''l, hwα'', hαα''⟩ := hlam w.1 w.2.2 α hal
    have hw1 : colimit.ι X.toFunctor ⟨w.1, w.2.2⟩ =
        X.map (le_of_lt hwα'') ha''l ≫ colimit.ι X.toFunctor ⟨α'', ha''l⟩ :=
      (colimit.w X.toFunctor (homOfLE (le_of_lt hwα'') :
        (⟨w.1, w.2.2⟩ : Ord.Downset lam) ⟶ ⟨α'', ha''l⟩)).symm
    have hw2 : colimit.ι X.toFunctor ⟨α, hal⟩ =
        X.map (le_of_lt hαα'') ha''l ≫ colimit.ι X.toFunctor ⟨α'', ha''l⟩ :=
      (colimit.w X.toFunctor (homOfLE (le_of_lt hαα'') :
        (⟨α, hal⟩ : Ord.Downset lam) ⟶ ⟨α'', ha''l⟩)).symm
    dsimp [hLeg]
    rw [hw1, hw2, ← Category.assoc, ← Category.assoc,
      X.step_comp w.2.1 hwα'' ha''l, X.step_comp hβα hαα'' ha''l]
  let cocFI : Cocone (X.toFunctor ⋙ F) :=
    { pt := Iobj
      ι :=
        { app := fun β ↦ hLeg β
          naturality := fun {γ β} f ↦ by
            dsimp
            rw [Category.comp_id]
            rcases (leOfHom f).lt_or_eq with hlt | heq
            · let w := witness β
              rw [hhLeg_eq (Ord.lt_trans hlt w.2.1) w.2.2]
              dsimp [hLeg]
              rw [← Category.assoc, X.step_natural hlt w.2.1 w.2.2]
            · subst heq
              rw [X.map_id, F.map_id, Category.id_comp] } }
  let istr : F.obj Iobj ⟶ Iobj := colFI.desc cocFI
  have histr_sq : ∀ {β α : Ord.{w}} (hβα : β < α) (hal : α < lam),
      F.map (colimit.ι X.toFunctor ⟨β, Ord.lt_trans hβα hal⟩) ≫ istr =
        X.step hβα hal ≫ colimit.ι X.toFunctor ⟨α, hal⟩ := by
    intro β α hβα hal
    have hfac := colFI.fac cocFI ⟨β, Ord.lt_trans hβα hal⟩
    dsimp [cocFI] at hfac
    rw [hfac, hhLeg_eq hβα hal]
  let I : Endofunctor.Algebra F := Endofunctor.Algebra.mk Iobj istr
  let descOf : ∀ (Y : Endofunctor.Algebra F), I ⟶ Y := fun Y ↦
    let hInitChain :=
      AlgebraicChain.isInitial_of_isProgressiveIteration hX (AlgebraicChain.constChain F lam Y)
    let φ : X ⟶ AlgebraicChain.constChain F lam Y := hInitChain.1.some
    let cocY : Cocone X.toFunctor :=
      { pt := Y.a
        ι :=
          { app := fun β ↦ φ.app β.1 β.2
            naturality := fun {γ β} f ↦ by
              dsimp
              rw [Category.comp_id]
              have hnat := φ.naturality (leOfHom f) β.2
              dsimp [AlgebraicChain.constChain] at hnat
              rw [Category.comp_id] at hnat
              exact hnat } }
    let homMap : Iobj ⟶ Y.a := colimit.desc X.toFunctor cocY
    { f := homMap
      h := by
        refine colFI.hom_ext fun ⟨β, hβl⟩ ↦ ?_
        dsimp [I]
        obtain ⟨α, hal, hβα, _⟩ := hlam β hβl β hβl
        rw [← Category.assoc, ← Category.assoc (F.map _), histr_sq hβα hal,
          Category.assoc (X.step hβα hal), colimit.ι_desc cocY ⟨α, hal⟩, ← F.map_comp,
          colimit.ι_desc cocY ⟨β, hβl⟩]
        have hst := φ.step_comm hβα hal
        dsimp [AlgebraicChain.constChain] at hst
        exact hst.symm }
  refine ⟨I, ⟨@IsInitial.ofUnique _ _ I fun Y ↦ ⟨⟨descOf Y⟩, fun ψ ↦ ?_⟩⟩⟩
  have hInitChain :=
    AlgebraicChain.isInitial_of_isProgressiveIteration hX (AlgebraicChain.constChain F lam Y)
  let φ : X ⟶ AlgebraicChain.constChain F lam Y := hInitChain.1.some
  let huniqChain : Subsingleton (X ⟶ AlgebraicChain.constChain F lam Y) := hInitChain.2
  ext ⟨β, hβl⟩
  change colimit.ι X.toFunctor ⟨β, hβl⟩ ≫ ψ.f = colimit.ι X.toFunctor ⟨β, hβl⟩ ≫ (descOf Y).f
  dsimp [descOf]
  rw [colimit.ι_desc]
  let ψChain : X ⟶ AlgebraicChain.constChain F lam Y :=
    { app := fun γ hγ ↦ colimit.ι X.toFunctor ⟨γ, hγ⟩ ≫ ψ.f
      naturality := fun {γ β} hδγ hγ ↦ by
        dsimp [AlgebraicChain.constChain]
        rw [Category.comp_id, ← Category.assoc,
          colimit.w X.toFunctor (homOfLE hδγ :
            (⟨γ, Ord.lt_of_le_of_lt hδγ hγ⟩ : Ord.Downset lam) ⟶ ⟨β, hγ⟩)]
      step_comm := fun {γ β} hδγ hγ ↦ by
        dsimp [AlgebraicChain.constChain]
        rw [F.map_comp, Category.assoc, ψ.h, ← Category.assoc]
        dsimp only [I]
        rw [← Category.assoc, histr_sq hδγ hγ] }
  have hψeq : ψChain = φ := huniqChain.allEq ψChain φ
  exact congrArg (fun g ↦ g.app β hβl) hψeq

/-- Non-vacuity witness for `exists_isInitial_algebra`: in `Type 0` (which has small colimits),
for the limit ordinal `Ord.omega` and any `⇓ Ord.omega`-cocontinuous endofunctor
`F : Type 0 ⥤ Type 0` (e.g. `F X = Option X`), the hypotheses of `exists_isInitial_algebra` are
jointly satisfied and yield an initial `F`-algebra. -/
theorem exists_isInitial_algebra_omega_type (F : Type 0 ⥤ Type 0)
    [PreservesColimitsOfShape (Ord.Downset Ord.omega.{0}) F] :
    ∃ I : Endofunctor.Algebra F, Nonempty (IsInitial I) :=
  exists_isInitial_algebra Ord.omega.{0} Ord.isLimitOrdinal_omega.{0} F

end Adamek

end AlgebraicChains

end Papers.arxiv_2607_25460
