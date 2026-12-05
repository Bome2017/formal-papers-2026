module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernst Althaus, Benjamin Merlin Bumpus,
   James Fairbanks, Emilio Minichiello, Daniel Rosiak, "A Parameterized Algorithm for Testing
   whether the Limit of a Diagram is Empty", arXiv:2605.24240 (v1),
   https://arxiv.org/abs/2605.24240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.StepCountedOracle
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
public import Mathlib.CategoryTheory.RegularCategory.Basic
public import Mathlib.Order.Fin.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.FintypeCat

import PaperLib.CategoryTheory.MorphismProperty.RegularFactorization
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# The Initial Limit Problem, Regular Factorization, and the Image Diagram Endofunctor

This module formalizes Section 1 and Section 2 of Althaus, Bumpus, Fairbanks, Minichiello, and
Rosiak (`arXiv:2605.24240`) under standard Lean axioms:

1. **The `InLim` Decision Problem and `FintypeCat` Infrastructure**:
   Defines `InLim d` (`Nonempty (IsInitial (limit d))`) for diagrams `d : J ⥤ E`, establishes
   finite-index limits, initial and strict initial objects, and `Regular FintypeCat.{u}`,
   characterizes monomorphisms and regular epimorphisms in `FintypeCat.{u}` as injections and
   surjections, and equates `InLim d` on `FintypeCat.{u}` with emptiness of `limit d` and of
   `(d ⋙ FintypeCat.incl).sections`.
2. **Discrete Diagrams and Step-Counted Dictionary Algorithm**:
   Defines `IsDiscreteCat J`, proves `InLim d ↔ ∃ j : J, IsEmpty (d.obj j)` for finite discrete
   categories in `FintypeCat.{u}`, and constructs `discreteInLimAlg` in
   `QueryComplexity.OracleAlg` running in at most `2 * n + 2` steps.
3. **Strict Initial Objects, `(- ≅ ∅) : E ⥤ Fin 2`, and Naive Divide-and-Conquer Failure**:
   Proves that morphisms out of strict initial objects are monomorphisms, constructs
   `isInitialFunctor E : E ⥤ Fin 2` and its converse characterizing `HasStrictInitialObjects E`,
   and exhibits `cospanCounterexampleDiagram : WalkingCospan ⥤ FintypeCat.{0}` refuting naive
   commutativity without `\Im`.
4. **Regular Categories, Functorial Factorization, and the Image Diagram `\Im`**:
   Establishes the five regular-category properties (including `Regular (J ⥤ E)` and pointwise
   regular epimorphisms), constructs `factFunctor C : (Fin 2 ⥤ C) ⥤ (Fin 3 ⥤ C)` splitting
   `compFunctor23`, defines `imageDiagramFunctor J E` (`imageDiagram d`), proves
   `limitImageDiagramIso d : limit (imageDiagram d) ≅ limit d`, and proves the commuting-rectangle
   theorem and global-from-local initiality corollary.

## Main declarations

- `Papers.«arxiv-2605.24240».InLim`, `Papers.«arxiv-2605.24240».instHasInitialFintypeCat`,
  `Papers.«arxiv-2605.24240».isInitial_fintypeCat_iff_isEmpty`,
  `Papers.«arxiv-2605.24240».instHasStrictInitialObjectsFintypeCat`,
  `Papers.«arxiv-2605.24240».instRegularFintypeCat`,
  `Papers.«arxiv-2605.24240».isRegularEpi_fintypeCat_iff_surjective`,
  `Papers.«arxiv-2605.24240».mono_fintypeCat_iff_injective`,
  `Papers.«arxiv-2605.24240».inLim_fintypeCat_iff_isEmpty_limit`,
  `Papers.«arxiv-2605.24240».inLim_fintypeCat_iff_isEmpty_sections`.
- `Papers.«arxiv-2605.24240».IsDiscreteCat`,
  `Papers.«arxiv-2605.24240».inLim_fintypeCat_iff_exists_isEmpty_of_isDiscreteCat`,
  `Papers.«arxiv-2605.24240».DiscreteInLimQuery`, `Papers.«arxiv-2605.24240».discreteInLimOracle`,
  `Papers.«arxiv-2605.24240».discreteInLimAlg`,
  `Papers.«arxiv-2605.24240».discreteInLimAlg_run_of_not_isDiscreteCat`,
  `Papers.«arxiv-2605.24240».discreteInLimAlg_run_iff_inLim`,
  `Papers.«arxiv-2605.24240».discreteInLimAlg_steps_le`.
- `Papers.«arxiv-2605.24240».mono_from_isInitial_of_hasStrictInitialObjects`,
  `Papers.«arxiv-2605.24240».isInitialFunctor`,
  `Papers.«arxiv-2605.24240».hasStrictInitialObjects_of_functor_fin2`,
  `Papers.«arxiv-2605.24240».hasStrictInitialObjects_iff_exists_functor_fin2`,
  `Papers.«arxiv-2605.24240».cospanCounterexampleDiagram`,
  `Papers.«arxiv-2605.24240».naive_divide_and_conquer_not_commute`.
- `Papers.«arxiv-2605.24240».isRegularEpi_iff_strongEpi`,
  `Papers.«arxiv-2605.24240».isRegularEpi_comp`, `Papers.«arxiv-2605.24240».isRegularEpi_of_comp`,
  `Papers.«arxiv-2605.24240».isIso_of_isRegularEpi_of_mono`,
  `Papers.«arxiv-2605.24240».isIso_image_ι_of_isRegularEpi`,
  `Papers.«arxiv-2605.24240».existsUnique_image_comp_to_image`,
  `Papers.«arxiv-2605.24240».isRegularEpi_natTrans_iff`,
  `Papers.«arxiv-2605.24240».instRegularFunctorCategory`.
- `Papers.«arxiv-2605.24240».compFunctor23`, `Papers.«arxiv-2605.24240».midFunctor3`,
  `Papers.«arxiv-2605.24240».factFunctor`, `Papers.«arxiv-2605.24240».limitConeArrowFunctor`,
  `Papers.«arxiv-2605.24240».imageDiagramFunctor`, `Papers.«arxiv-2605.24240».imageDiagram`,
  `Papers.«arxiv-2605.24240».limitToImageDiagram`, `Papers.«arxiv-2605.24240».imageDiagramToSelf`,
  `Papers.«arxiv-2605.24240».imageDiagramObjIso`, `Papers.«arxiv-2605.24240».limitImageDiagramIso`,
  `Papers.«arxiv-2605.24240».isInitial_imageDiagram_forall_of_exists`,
  `Papers.«arxiv-2605.24240».inLim_iff_exists_isInitial_imageDiagram`,
  `Papers.«arxiv-2605.24240».inLim_iff_exists_isInitial_imageDiagram_of_not_isInitial_terminal`,
  `Papers.«arxiv-2605.24240».commuting_rectangle_imageDiagram`.

## Source correspondence

References `main.tex` (`arXiv:2605.24240v1`):
- Section 1 (`main.tex:234`): `InLim`, `inLim_fintypeCat_iff_isEmpty_limit`,
  `inLim_fintypeCat_iff_isEmpty_sections`, `instRegularFintypeCat`.
- `\label{lemma: alg discrete case for sets}` (`main.tex:278–292`): `IsDiscreteCat`,
  `inLim_fintypeCat_iff_exists_isEmpty_of_isDiscreteCat`, `DiscreteInLimQuery`,
  `discreteInLimOracle`, `discreteInLimAlg`, `discreteInLimAlg_run_of_not_isDiscreteCat`,
  `discreteInLimAlg_steps_of_not_isDiscreteCat`, `discreteInLimAlg_run_iff_inLim`,
  `discreteInLimAlg_steps_le`.
- `\label{eqn problem as functor}` & `main.tex:311–312`: `isInitialFunctor`,
  `hasStrictInitialObjects_of_functor_fin2`, `hasStrictInitialObjects_iff_exists_functor_fin2`.
- `\label{lem strict initial means unique map from initial is mono}` (`main.tex:314–316`):
  `mono_from_isInitial_of_hasStrictInitialObjects`.
- `\label{eq diag diagram}` & `main.tex:334–335`: `cospanCounterexampleDiagram`,
  `nonempty_cospanCounterexampleDiagram_obj`, `inLim_cospanCounterexampleDiagram`,
  `naive_divide_and_conquer_not_commute`.
- `\label{lem regular epi properties}` (`main.tex:427–437`): `isRegularEpi_iff_strongEpi`,
  `isRegularEpi_comp`, `isRegularEpi_of_comp`, `isIso_of_isRegularEpi_of_mono`,
  `isIso_image_ι_of_isRegularEpi`, `existsUnique_image_comp_to_image`, `isRegularEpi_natTrans_iff`,
  `instRegularFunctorCategory` (scoped within `Papers.«arxiv-2605.24240»`).
- `\label{eq Im functor def}` (`main.tex:416–420, 460–468`): `compFunctor23`, `midFunctor3`,
  `factFunctor`, `factFunctor_comp_compFunctor23`, `factCompIso`, `limitConeArrowFunctor`,
  `imageDiagramFunctor`, `imageDiagram`, `limitToImageDiagram`, `imageDiagramToSelf`,
  `imageDiagramObjIso`, `range_imageDiagramToSelf_app`.
- Unlabeled lemma (`main.tex:470–487`): `limitImageDiagramIso`.
- `\label{th commuting rectangle}` & `\label{diagram: the endofunctor commutes}`
  (`main.tex:494–514`): `inLim_iff_exists_isInitial_imageDiagram`,
  `inLim_iff_exists_isInitial_imageDiagram_of_not_isInitial_terminal`,
  `inLim_fintypeCat_iff_exists_isEmpty_imageDiagram`, `commuting_rectangle_imageDiagram`.
- Corollary 2.8 (`main.tex:516–518`):
  `isInitial_imageDiagram_forall_of_exists`, `inLim_of_isInitial_imageDiagram`,
  `isInitial_imageDiagram_of_inLim`.
-/

public section

universe u v u₁ v₁ u₂ v₂

namespace Papers.arxiv_2605_24240

open CategoryTheory CategoryTheory.Functor Category Limits

/-! ### Part 1: The `InLim` Problem and `FintypeCat` Categorical Infrastructure -/

section InLimProblem

/-- The initial-limit decision predicate for a diagram `d : J ⥤ E` in a category with `J`-shaped
limits: `InLim d` holds when `limit d` is an initial object of `E`. -/
@[expose]
def InLim {J : Type u₁} [Category.{v₁} J] {E : Type u₂} [Category.{v₂} E]
    [HasLimitsOfShape J E] (d : J ⥤ E) : Prop :=
  Nonempty (IsInitial (limit d))

/-- Definitional unfolding of `InLim`. -/
lemma inLim_def {J : Type u₁} [Category.{v₁} J] {E : Type u₂} [Category.{v₂} E]
    [HasLimitsOfShape J E] (d : J ⥤ E) : InLim d = Nonempty (IsInitial (limit d)) := rfl

@[simp, grind =]
lemma inLim_iff {J : Type u₁} [Category.{v₁} J] {E : Type u₂} [Category.{v₂} E]
    [HasLimitsOfShape J E] (d : J ⥤ E) : InLim d ↔ Nonempty (IsInitial (limit d)) := Iff.rfl

/-- `InLim` is invariant under natural isomorphism of diagrams. -/
theorem inLim_iff_of_iso {J : Type u₁} [Category.{v₁} J] {E : Type u₂} [Category.{v₂} E]
    [HasLimitsOfShape J E] {d₁ d₂ : J ⥤ E} (e : d₁ ≅ d₂) : InLim d₁ ↔ InLim d₂ :=
  ⟨fun ⟨h⟩ ↦ ⟨h.ofIso (HasLimit.isoOfNatIso e)⟩,
   fun ⟨h⟩ ↦ ⟨h.ofIso (HasLimit.isoOfNatIso e.symm)⟩⟩

end InLimProblem

section FintypeCatInfrastructure

private lemma small_of_finite (J : Type u₁) [Finite J] : Small.{u} J := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  exact ⟨ULift.{u} (Fin n), ⟨e.trans Equiv.ulift.symm⟩⟩

/-- Finite types in `Type u` are closed under limits of any shape `J` with `[Finite J]`. -/
scoped instance instIsClosedUnderLimitsOfShapeFinite {J : Type u₁} [Category.{v₁} J] [Finite J] :
    ObjectProperty.IsClosedUnderLimitsOfShape (Finite : ObjectProperty (Type u)) J where
  limitsOfShape_le _ := fun ⟨p⟩ ↦ by
    have : ∀ j : J, Finite (p.diag.obj j) := p.prop_diag_obj
    exact Finite.of_equiv _ (Types.isLimitEquivSections p.isLimit).symm

/-- `FintypeCat.{u}` admits limits of any shape `J` whose object type is `Finite`. -/
noncomputable scoped instance instHasLimitsOfShapeFintypeCatOfFinite
    {J : Type u₁} [Category.{v₁} J] [Finite J] : HasLimitsOfShape J FintypeCat.{u} := by
  have : Small.{u} J := small_of_finite J
  infer_instance

/-- `FintypeCat.incl` preserves limits of any shape `J` whose object type is `Finite`. -/
noncomputable scoped instance instPreservesLimitsOfShapeInclOfFinite
    {J : Type u₁} [Category.{v₁} J] [Finite J] :
    PreservesLimitsOfShape J (FintypeCat.incl : FintypeCat.{u} ⥤ Type u) := by
  have : Small.{u} J := small_of_finite J
  have : CreatesLimitsOfShape J (FintypeCat.incl : FintypeCat.{u} ⥤ Type u) :=
    createsLimitsOfShapeFullSubcategoryInclusion J (Finite : ObjectProperty (Type u))
  infer_instance

/-- Explicit equivalence between `limit d` in `FintypeCat.{u}` and the concrete sections of
`d ⋙ FintypeCat.incl` for any finite-object index category `J`. -/
noncomputable def limitFintypeCatEquivSections
    {J : Type u₁} [Category.{v₁} J] [Finite J] (d : J ⥤ FintypeCat.{u}) :
    (limit d : FintypeCat.{u}) ≃ (d ⋙ FintypeCat.incl).sections :=
  Types.isLimitEquivSections (isLimitOfPreserves FintypeCat.incl (limit.isLimit d))

@[simp]
lemma limitFintypeCatEquivSections_apply {J : Type u₁} [Category.{v₁} J] [Finite J]
    (d : J ⥤ FintypeCat.{u}) (x : (limit d : FintypeCat.{u})) (j : J) :
    (limitFintypeCatEquivSections d x).1 j = limit.π d j x := by rfl

@[simp]
lemma limitFintypeCatEquivSections_symm_apply {J : Type u₁} [Category.{v₁} J] [Finite J]
    (d : J ⥤ FintypeCat.{u}) (s : (d ⋙ FintypeCat.incl).sections) (j : J) :
    limit.π d j ((limitFintypeCatEquivSections d).symm s) = s.1 j :=
  Types.isLimitEquivSections_symm_apply (isLimitOfPreserves FintypeCat.incl (limit.isLimit d)) s j

/-- `FintypeCat.of PEmpty` is an initial object in `FintypeCat.{u}`. -/
def isInitialPEmptyFintypeCat : IsInitial (FintypeCat.of PEmpty.{u + 1}) :=
  IsInitial.ofUniqueHom (fun _ ↦ FintypeCat.homMk PEmpty.elim) fun _ _ ↦
    FintypeCat.hom_ext _ _ fun x ↦ x.elim

/-- `FintypeCat.{u}` has an initial object (`FintypeCat.of PEmpty`). -/
scoped instance instHasInitialFintypeCat : HasInitial FintypeCat.{u} :=
  isInitialPEmptyFintypeCat.hasInitial

/-- An object `X : FintypeCat.{u}` is initial if and only if its underlying type is empty. -/
@[scoped simp, scoped grind =]
theorem isInitial_fintypeCat_iff_isEmpty {X : FintypeCat.{u}} :
    Nonempty (IsInitial X) ↔ IsEmpty X := by
  refine ⟨fun ⟨hX⟩ ↦ ⟨fun x ↦ (hX.to (FintypeCat.of PEmpty.{u + 1}) x).elim⟩, fun hX ↦ ⟨?_⟩⟩
  exact IsInitial.ofUniqueHom (fun _ ↦ FintypeCat.homMk isEmptyElim) fun _ _ ↦
    FintypeCat.hom_ext _ _ fun x ↦ isEmptyElim x

/-- Every initial object in `FintypeCat.{u}` is strict. -/
scoped instance instHasStrictInitialObjectsFintypeCat :
    HasStrictInitialObjects FintypeCat.{u} where
  out {I A} f hI := by
    have hEmptyI : IsEmpty I := isInitial_fintypeCat_iff_isEmpty.mp ⟨hI⟩
    have hEmptyA : IsEmpty A := ⟨fun a ↦ isEmptyElim (f a)⟩
    exact ⟨⟨FintypeCat.homMk isEmptyElim, FintypeCat.hom_ext _ _ fun a ↦ isEmptyElim a,
      FintypeCat.hom_ext _ _ fun i ↦ isEmptyElim i⟩⟩

/-- If `E` has an initial object and strict initial objects, then `C ⥤ E` has strict initial
objects. -/
scoped instance instHasStrictInitialObjectsFunctorCategory {C : Type u₁} [Category.{v₁} C]
    {E : Type u₂} [Category.{v₂} E] [HasInitial E] [HasStrictInitialObjects E] :
    HasStrictInitialObjects (C ⥤ E) where
  out {I _} α hI := by
    let botFun : C ⥤ E := (Functor.const C).obj (⊥_ E)
    have hBot : IsInitial botFun :=
      IsInitial.ofUniqueHom (fun G ↦ { app := fun c ↦ initial.to (G.obj c) })
        fun _ _ ↦ NatTrans.ext (funext fun _ ↦ initial.hom_ext _ _)
    let eI : I ≅ botFun := hI.uniqueUpToIso hBot
    have : ∀ c : C, IsIso (α.app c) := fun c ↦
      (initialIsInitial.ofIso (((evaluation C E).obj c).mapIso eI.symm)).isIso_to (α.app c)
    exact NatIso.isIso_of_isIso_app α

/-- A morphism in `FintypeCat.{u}` is a monomorphism if and only if it is injective. -/
theorem mono_fintypeCat_iff_injective {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ h ↦ ?_, fun hf ↦ ⟨fun g₁ g₂ h ↦ FintypeCat.hom_ext _ _ fun z ↦
    hf (congrArg (fun k : _ ⟶ Y ↦ k z) h)⟩⟩
  let g₁ : FintypeCat.of PUnit.{u + 1} ⟶ X := FintypeCat.homMk fun _ ↦ x₁
  let g₂ : FintypeCat.of PUnit.{u + 1} ⟶ X := FintypeCat.homMk fun _ ↦ x₂
  have hcomp : g₁ ≫ f = g₂ ≫ f := FintypeCat.hom_ext _ _ fun _ ↦ h
  exact congrArg (fun k : FintypeCat.of PUnit.{u + 1} ⟶ X ↦ k PUnit.unit)
    ((cancel_mono f).mp hcomp)

/-- A morphism in `FintypeCat.{u}` is a regular epimorphism if and only if it is surjective. -/
theorem isRegularEpi_fintypeCat_iff_surjective {X Y : FintypeCat.{u}} (f : X ⟶ Y) :
    IsRegularEpi f ↔ Function.Surjective f := by
  constructor
  · intro hf y₀
    classical
    by_contra hno
    push Not at hno
    have : Epi f := hf.regularEpi.some.epi
    let m₁ : Y ⟶ FintypeCat.of (ULift.{u} Bool) := FintypeCat.homMk fun _ ↦ ULift.up true
    let m₂ : Y ⟶ FintypeCat.of (ULift.{u} Bool) :=
      FintypeCat.homMk fun y ↦ ULift.up (if y = y₀ then false else true)
    have hm : f ≫ m₁ = f ≫ m₂ := FintypeCat.hom_ext _ _ fun x ↦ by
      change ULift.up true = ULift.up (if f x = y₀ then false else true)
      split_ifs with hx
      · exact (hno x hx).elim
      · rfl
    have heq : m₁ y₀ = m₂ y₀ :=
      congrArg (fun k : Y ⟶ FintypeCat.of (ULift.{u} Bool) ↦ k y₀) ((cancel_epi f).mp hm)
    have hdown : true = (if y₀ = y₀ then false else true) := congrArg ULift.down heq
    simp at hdown
  · intro hf
    let W : FintypeCat.{u} := FintypeCat.of { p : X × X // f p.1 = f p.2 }
    let p₁ : W ⟶ X := FintypeCat.homMk fun p ↦ p.1.1
    let p₂ : W ⟶ X := FintypeCat.homMk fun p ↦ p.1.2
    have hw : p₁ ≫ f = p₂ ≫ f := FintypeCat.hom_ext _ _ fun p ↦ p.2
    refine ⟨⟨{ W := W, left := p₁, right := p₂, w := hw, isColimit := ?_ }⟩⟩
    refine Cofork.IsColimit.mk _ (fun s ↦ FintypeCat.homMk fun y ↦ s.π (hf y).choose)
      (fun s ↦ FintypeCat.hom_ext _ _ fun x ↦
        congrArg (fun k : W ⟶ s.pt ↦ k ⟨((hf (f x)).choose, x), (hf (f x)).choose_spec⟩)
          s.condition)
      (fun s m hm ↦ FintypeCat.hom_ext _ _ fun y ↦ ?_)
    change m y = s.π (hf y).choose
    conv_lhs => rw [← (hf y).choose_spec]
    exact congrArg (fun k : X ⟶ s.pt ↦ k (hf y).choose) hm

/-- `FintypeCat.{u}` is a regular category. -/
scoped instance instRegularFintypeCat : Regular FintypeCat.{u} where
  hasCoequalizer_of_isKernelPair {_ _ Z _ g₁ g₂} _ := by
    let r : _ → _ → Prop := fun x₁ x₂ ↦ ∃ z : Z, g₁ z = x₁ ∧ g₂ z = x₂
    let π : _ ⟶ FintypeCat.of (Quot r) := FintypeCat.homMk (Quot.mk r)
    have hw : g₁ ≫ π = g₂ ≫ π := FintypeCat.hom_ext _ _ fun z ↦ Quot.sound ⟨z, rfl, rfl⟩
    have hresp : ∀ x₁ x₂, r x₁ x₂ → ∀ s : Cofork g₁ g₂, s.π x₁ = s.π x₂ := by
      rintro x₁ x₂ ⟨z, rfl, rfl⟩ s
      exact congrArg (fun k : Z ⟶ s.pt ↦ k z) s.condition
    refine HasColimit.mk ⟨Cofork.ofπ π hw, Cofork.IsColimit.mk _
      (fun s ↦ FintypeCat.homMk (Quot.lift s.π fun x₁ x₂ hr ↦ hresp x₁ x₂ hr s)) (fun _ ↦ rfl)
      (fun s m hm ↦ FintypeCat.hom_ext _ _ fun q ↦
        Quot.ind (β := fun q ↦ m q = Quot.lift s.π (fun x₁ x₂ hr ↦ hresp x₁ x₂ hr s) q)
          (fun x ↦ congrArg (fun k : _ ⟶ s.pt ↦ k x) hm) q)⟩
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback {X Y _ _ f g _ _} sq hg := by
        rw [MorphismProperty.regularEpi_iff, isRegularEpi_fintypeCat_iff_surjective] at hg ⊢
        intro x
        obtain ⟨y, hy⟩ := hg (f x)
        let cx : FintypeCat.of PUnit.{u + 1} ⟶ X := FintypeCat.homMk fun _ ↦ x
        let cy : FintypeCat.of PUnit.{u + 1} ⟶ Y := FintypeCat.homMk fun _ ↦ y
        have hcomm : cy ≫ g = cx ≫ f := FintypeCat.hom_ext _ _ fun _ ↦ hy
        exact ⟨sq.lift cy cx hcomm PUnit.unit,
          congrArg (fun k : FintypeCat.of PUnit.{u + 1} ⟶ X ↦ k PUnit.unit)
            (sq.lift_snd cy cx hcomm)⟩ }

/-- For any diagram `d : J ⥤ FintypeCat.{u}` with a limit, `InLim d ↔ IsEmpty (limit d)`. -/
theorem inLim_fintypeCat_iff_isEmpty_limit {J : Type u₁} [Category.{v₁} J]
    [HasLimitsOfShape J FintypeCat.{u}] (d : J ⥤ FintypeCat.{u}) :
    InLim d ↔ IsEmpty (limit d : FintypeCat.{u}) :=
  isInitial_fintypeCat_iff_isEmpty

/-- For any finite-object diagram `d : J ⥤ FintypeCat.{u}`, `InLim d` holds if and only if
`(d ⋙ FintypeCat.incl).sections` is empty. -/
theorem inLim_fintypeCat_iff_isEmpty_sections {J : Type u₁} [Category.{v₁} J] [Finite J]
    (d : J ⥤ FintypeCat.{u}) : InLim d ↔ IsEmpty (d ⋙ FintypeCat.incl).sections := by
  rw [inLim_fintypeCat_iff_isEmpty_limit]
  exact (limitFintypeCatEquivSections d).isEmpty_congr

end FintypeCatInfrastructure

/-! ### Part 2: Discrete Diagrams and the Step-Counted Dictionary Algorithm -/

section DiscreteAlgorithm

/-- A category `J` is discrete when every morphism in `J` is an `eqToHom` along an object
equality. -/
@[expose]
def IsDiscreteCat (J : Type u₁) [Category.{v₁} J] : Prop :=
  ∀ ⦃i j : J⦄ (f : i ⟶ j), ∃ h : i = j, f = eqToHom h

/-- Definitional unfolding of `IsDiscreteCat`. -/
lemma isDiscreteCat_def (J : Type u₁) [Category.{v₁} J] :
    IsDiscreteCat J = ∀ ⦃i j : J⦄ (f : i ⟶ j), ∃ h : i = j, f = eqToHom h := rfl

@[simp, grind =]
lemma isDiscreteCat_iff (J : Type u₁) [Category.{v₁} J] :
    IsDiscreteCat J ↔ ∀ ⦃i j : J⦄ (f : i ⟶ j), ∃ h : i = j, f = eqToHom h := Iff.rfl

/-- Every category of the form `Discrete α` satisfies `IsDiscreteCat`. -/
theorem isDiscreteCat_discrete (α : Type u₁) : IsDiscreteCat (Discrete α) := by
  intro ⟨i⟩ ⟨j⟩ f
  obtain rfl : i = j := Discrete.eq_of_hom f
  exact ⟨rfl, Subsingleton.elim _ _⟩

/-- For a finite discrete category `J` and `d : J ⥤ FintypeCat.{u}`, `InLim d` holds if and only if
some `d.obj j` is empty. -/
theorem inLim_fintypeCat_iff_exists_isEmpty_of_isDiscreteCat {J : Type u₁} [Category.{v₁} J]
    [Finite J] (hJ : IsDiscreteCat J) (d : J ⥤ FintypeCat.{u}) :
    InLim d ↔ ∃ j : J, IsEmpty (d.obj j) := by
  rw [inLim_fintypeCat_iff_isEmpty_sections]
  refine ⟨fun hEmpty ↦ ?_, fun ⟨j₀, hj₀⟩ ↦ ⟨fun s ↦ hj₀.false (s.1 j₀)⟩⟩
  by_contra hAll
  push Not at hAll
  refine hEmpty.false ⟨fun j ↦ (hAll j).some, fun {i j} f ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := hJ f
  simp

/-- Query alphabet for the discrete-case `InLim` dictionary algorithm on `n` objects. -/
abbrev DiscreteInLimQuery (n : ℕ) : Type := Unit ⊕ Fin n

/-- Dictionary oracle answering `DiscreteInLimQuery n` for `e : J ≃ Fin n` and `d : J ⥤
FintypeCat.{u}`. -/
noncomputable def discreteInLimOracle {n : ℕ} {J : Type u₁} [Category.{v₁} J]
    (e : J ≃ Fin n) (d : J ⥤ FintypeCat.{u}) : DiscreteInLimQuery n → Bool := fun q ↦ by
  classical
  exact match q with
  | Sum.inl () => decide (IsDiscreteCat J)
  | Sum.inr i => decide (IsEmpty (d.obj (e.symm i)))

@[simp, grind =]
lemma discreteInLimOracle_inl {n : ℕ} {J : Type u₁} [Category.{v₁} J]
    (e : J ≃ Fin n) (d : J ⥤ FintypeCat.{u}) :
    discreteInLimOracle e d (Sum.inl ()) = true ↔ IsDiscreteCat J := by
  classical simp [discreteInLimOracle]

@[simp, grind =]
lemma discreteInLimOracle_inr {n : ℕ} {J : Type u₁} [Category.{v₁} J]
    (e : J ≃ Fin n) (d : J ⥤ FintypeCat.{u}) (i : Fin n) :
    discreteInLimOracle e d (Sum.inr i) = true ↔ IsEmpty (d.obj (e.symm i)) := by
  classical simp [discreteInLimOracle]

/-- Step-counted oracle algorithm deciding `InLim` for discrete `n`-object diagrams in `O(n)`
steps, querying discreteness first in `O(1)` time and scanning object emptiness via `foldFin`. -/
def discreteInLimAlg (n : ℕ) :
    QueryComplexity.OracleAlg (DiscreteInLimQuery n) (fun _ ↦ Bool) Bool :=
  (QueryComplexity.OracleAlg.singleQuery (A := fun _ ↦ Bool) (Sum.inl ())).bind fun isDisc ↦
    if isDisc then
      QueryComplexity.OracleAlg.foldFin n
        (fun acc i ↦
          (QueryComplexity.OracleAlg.singleQuery (A := fun _ ↦ Bool) (Sum.inr i)).mapWithCost 1
            (fun b ↦ acc || b))
        false
    else
      .step 1 (.pure false)

private lemma foldl_or_eq_true_iff (n : ℕ) (f : Fin n → Bool) (init : Bool) :
    Fin.foldl n (fun acc i ↦ acc || f i) init = true ↔ init = true ∨ ∃ i : Fin n, f i = true := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ, ih]
    simp only [Bool.or_eq_true]
    refine ⟨?_, ?_⟩
    · rintro ((hinit | h0) | ⟨i, hi⟩)
      · exact Or.inl hinit
      · exact Or.inr ⟨0, h0⟩
      · exact Or.inr ⟨i.succ, hi⟩
    · rintro (hinit | ⟨i, hi⟩)
      · exact Or.inl (Or.inl hinit)
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl (Or.inr hi)
        · exact Or.inr ⟨j, hi⟩

/-- When `J` is not discrete, `discreteInLimAlg n` immediately outputs `false` (`No`). -/
theorem discreteInLimAlg_run_of_not_isDiscreteCat {n : ℕ} {J : Type u₁} [Category.{v₁} J]
    (e : J ≃ Fin n) (d : J ⥤ FintypeCat.{u}) (hJ : ¬ IsDiscreteCat J) :
    (discreteInLimAlg n).run (discreteInLimOracle e d) = false := by
  have hfalse : discreteInLimOracle e d (Sum.inl ()) = false :=
    Bool.eq_false_iff.mpr fun h ↦ hJ ((discreteInLimOracle_inl e d).mp h)
  simp [discreteInLimAlg, hfalse]

/-- When `J` is not discrete, `discreteInLimAlg n` halts in at most `2` steps. -/
theorem discreteInLimAlg_steps_of_not_isDiscreteCat {n : ℕ} {J : Type u₁} [Category.{v₁} J]
    (e : J ≃ Fin n) (d : J ⥤ FintypeCat.{u}) (hJ : ¬ IsDiscreteCat J) :
    (discreteInLimAlg n).steps (discreteInLimOracle e d) ≤ 2 := by
  have hfalse : discreteInLimOracle e d (Sum.inl ()) = false :=
    Bool.eq_false_iff.mpr fun h ↦ hJ ((discreteInLimOracle_inl e d).mp h)
  simp [discreteInLimAlg, hfalse]

/-- When `J` is discrete, `discreteInLimAlg n` outputs `true` if and only if `InLim d` holds. -/
theorem discreteInLimAlg_run_iff_inLim {n : ℕ} {J : Type u₁} [Category.{v₁} J]
    (e : J ≃ Fin n) (d : J ⥤ FintypeCat.{u}) (hJ : IsDiscreteCat J) :
    have : Finite J := Finite.of_equiv (Fin n) e.symm
    (discreteInLimAlg n).run (discreteInLimOracle e d) = true ↔ InLim d := by
  have : Finite J := Finite.of_equiv (Fin n) e.symm
  have htrue : discreteInLimOracle e d (Sum.inl ()) = true := (discreteInLimOracle_inl e d).mpr hJ
  simp only [discreteInLimAlg, QueryComplexity.OracleAlg.run_bind,
    QueryComplexity.OracleAlg.run_singleQuery, htrue, ↓reduceIte,
    QueryComplexity.OracleAlg.run_foldFin, QueryComplexity.OracleAlg.run_mapWithCost,
    foldl_or_eq_true_iff, Bool.false_eq_true, false_or, discreteInLimOracle_inr,
    inLim_fintypeCat_iff_exists_isEmpty_of_isDiscreteCat hJ d]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e j, by simpa using hj⟩⟩

/-- On every `n`-object category `J` and diagram `d`, `discreteInLimAlg n` executes at most
`2 * n + 2` steps (`O(|Obj(J)|)`). -/
theorem discreteInLimAlg_steps_le {n : ℕ} {J : Type u₁} [Category.{v₁} J]
    (e : J ≃ Fin n) (d : J ⥤ FintypeCat.{u}) :
    (discreteInLimAlg n).steps (discreteInLimOracle e d) ≤ 2 * n + 2 := by
  simp only [discreteInLimAlg, QueryComplexity.OracleAlg.steps_bind,
    QueryComplexity.OracleAlg.steps_singleQuery]
  split_ifs
  · have hfold :
        (QueryComplexity.OracleAlg.foldFin n
          (fun acc i ↦
            (QueryComplexity.OracleAlg.singleQuery (A := fun _ ↦ Bool) (Sum.inr i)).mapWithCost 1
              (fun b ↦ acc || b))
          false).steps (discreteInLimOracle e d) ≤ n * 2 :=
      QueryComplexity.OracleAlg.steps_foldFin_le fun _ _ ↦ by simp
    omega
  · simp only [QueryComplexity.OracleAlg.steps_step, QueryComplexity.OracleAlg.steps_pure]
    omega

end DiscreteAlgorithm

/-! ### Part 3: Strict Initial Objects, `(- ≅ ∅) : E ⥤ Fin 2`, and the Cospan Counterexample -/

section StrictInitialAndClassifier

/-- In any category `E` with strict initial objects, the unique morphism out of an initial object
`I` into any object `c` is a monomorphism. -/
theorem mono_from_isInitial_of_hasStrictInitialObjects {E : Type u₂} [Category.{v₂} E]
    [HasStrictInitialObjects E] {I : E} (hI : IsInitial I) (c : E) : Mono (hI.to c) :=
  ⟨fun f g _ ↦ hI.strict_hom_ext f g⟩

/-- The initiality classifier functor `(- ≅ ∅) : E ⥤ Fin 2` on a category with strict initial
objects, sending initial objects to `0` and non-initial objects to `1`. -/
noncomputable def isInitialFunctor (E : Type u₂) [Category.{v₂} E] [HasStrictInitialObjects E] :
    E ⥤ Fin 2 where
  obj X := by classical exact if Nonempty (IsInitial X) then 0 else 1
  map f := homOfLE <| by
    classical
    split_ifs with hX hY hY
    · exact le_rfl
    · exact Fin.zero_le _
    · obtain ⟨hY'⟩ := hY
      exact (hX ⟨hY'.ofStrict f⟩).elim
    · exact le_rfl

/-- Characterization of `isInitialFunctor` on objects. -/
lemma isInitialFunctor_obj_def {E : Type u₂} [Category.{v₂} E] [HasStrictInitialObjects E]
    (X : E) : (isInitialFunctor E).obj X =
      by classical exact if Nonempty (IsInitial X) then 0 else 1 := by rfl

@[simp, grind =]
lemma isInitialFunctor_obj_eq_zero_iff {E : Type u₂} [Category.{v₂} E] [HasStrictInitialObjects E]
    (X : E) : (isInitialFunctor E).obj X = 0 ↔ Nonempty (IsInitial X) := by
  classical simp [isInitialFunctor]

@[simp, grind =]
lemma isInitialFunctor_obj_eq_one_iff {E : Type u₂} [Category.{v₂} E] [HasStrictInitialObjects E]
    (X : E) : (isInitialFunctor E).obj X = 1 ↔ ¬ Nonempty (IsInitial X) := by
  classical simp [isInitialFunctor]

/-- Converse to `isInitialFunctor`: if there exists a functor `F : E ⥤ Fin 2` sending `X` to `0`
precisely when `X` is initial, then `E` has strict initial objects. -/
theorem hasStrictInitialObjects_of_functor_fin2 {E : Type u₂} [Category.{v₂} E] (F : E ⥤ Fin 2)
    (hF : ∀ X : E, F.obj X = 0 ↔ Nonempty (IsInitial X)) : HasStrictInitialObjects E where
  out {I A} f hI := by
    have hle : F.obj A ≤ 0 := (hF I).mpr ⟨hI⟩ ▸ leOfHom (F.map f)
    obtain ⟨hA⟩ := (hF A).mp (Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hle)))
    exact ⟨⟨hI.to A, hA.hom_ext _ _, hI.hom_ext _ _⟩⟩

/-- `E` has strict initial objects if and only if `Nonempty (IsInitial ·)` extends to a functor
`E ⥤ Fin 2` with kernel `0`. -/
theorem hasStrictInitialObjects_iff_exists_functor_fin2 (E : Type u₂) [Category.{v₂} E] :
    HasStrictInitialObjects E ↔ ∃ F : E ⥤ Fin 2, ∀ X : E, F.obj X = 0 ↔ Nonempty (IsInitial X) :=
  ⟨fun _ ↦ ⟨isInitialFunctor E, isInitialFunctor_obj_eq_zero_iff⟩,
   fun ⟨F, hF⟩ ↦ hasStrictInitialObjects_of_functor_fin2 F hF⟩

/-- Cospan diagram `1 --false--> Bool <--true-- 1` in `FintypeCat.{0}` witnessing that nonempty
diagram objects can have an empty limit. -/
noncomputable def cospanCounterexampleDiagram : WalkingCospan ⥤ FintypeCat.{0} :=
  Limits.cospan
    (FintypeCat.homMk (fun _ : PUnit ↦ false) : FintypeCat.of PUnit ⟶ FintypeCat.of Bool)
    (FintypeCat.homMk (fun _ : PUnit ↦ true) : FintypeCat.of PUnit ⟶ FintypeCat.of Bool)

/-- Every object in `cospanCounterexampleDiagram` is nonempty. -/
theorem nonempty_cospanCounterexampleDiagram_obj (j : WalkingCospan) :
    Nonempty (cospanCounterexampleDiagram.obj j) := by
  rcases j with _ | (_ | _)
  · exact ⟨false⟩
  · exact ⟨PUnit.unit⟩
  · exact ⟨PUnit.unit⟩

/-- The limit of `cospanCounterexampleDiagram` is initial (empty). -/
theorem inLim_cospanCounterexampleDiagram : InLim cospanCounterexampleDiagram := by
  rw [inLim_fintypeCat_iff_isEmpty_sections]
  exact ⟨fun s ↦ Bool.false_ne_true
    ((s.2 WalkingCospan.Hom.inl).trans (s.2 WalkingCospan.Hom.inr).symm)⟩

/-- Naive local emptiness testing without `imageDiagramFunctor` fails to commute with `lim` on
`WalkingCospan ⥤ FintypeCat.{0}`, witnessed by `cospanCounterexampleDiagram`. -/
theorem naive_divide_and_conquer_not_commute :
    (lim ⋙ isInitialFunctor FintypeCat.{0} : (WalkingCospan ⥤ FintypeCat.{0}) ⥤ Fin 2) ≠
      ((whiskeringRight WalkingCospan FintypeCat.{0} (Fin 2)).obj
        (isInitialFunctor FintypeCat.{0})) ⋙ lim := by
  intro hEq
  have hEval := congrArg (fun F : (WalkingCospan ⥤ FintypeCat.{0}) ⥤ Fin 2 ↦
    F.obj cospanCounterexampleDiagram) hEq
  have hL : (lim ⋙ isInitialFunctor FintypeCat.{0}).obj cospanCounterexampleDiagram = 0 :=
    (isInitialFunctor_obj_eq_zero_iff _).mpr inLim_cospanCounterexampleDiagram
  have hR : (((whiskeringRight WalkingCospan FintypeCat.{0} (Fin 2)).obj
      (isInitialFunctor FintypeCat.{0})) ⋙ lim).obj cospanCounterexampleDiagram = 1 := by
    change limit (cospanCounterexampleDiagram ⋙ isInitialFunctor FintypeCat.{0}) = 1
    rw [Limits.CompleteLattice.finite_limit_eq_finset_univ_inf]
    have h1 : ∀ j : WalkingCospan,
        (cospanCounterexampleDiagram ⋙ isInitialFunctor FintypeCat.{0}).obj j = 1 := fun j ↦ by
      change (isInitialFunctor FintypeCat.{0}).obj (cospanCounterexampleDiagram.obj j) = 1
      rw [isInitialFunctor_obj_eq_one_iff, isInitial_fintypeCat_iff_isEmpty, not_isEmpty_iff]
      exact nonempty_cospanCounterexampleDiagram_obj j
    have htop : (1 : Fin 2) = ⊤ := Fin.ext (by simp)
    simpa [h1, htop]
  rw [hL, hR] at hEval
  have hv : (0 : ℕ) = 1 := by simpa using congrArg Fin.val hEval
  omega

end StrictInitialAndClassifier

/-! ### Part 4: Regular Categories, Functorial Factorization, and the Image Diagram `\Im` -/

section RegularProperties

/-- In a regular category `E`, `IsRegularEpi f ↔ StrongEpi f`. -/
theorem isRegularEpi_iff_strongEpi {E : Type u₂} [Category.{v₂} E] [Regular E]
    {X Y : E} (f : X ⟶ Y) : IsRegularEpi f ↔ StrongEpi f :=
  (strongEpi_iff_isRegularEpi f).symm

/-- Regular epimorphisms in a regular category are closed under composition. -/
theorem isRegularEpi_comp {E : Type u₂} [Category.{v₂} E] [Regular E]
    {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z) [IsRegularEpi f] [IsRegularEpi g] :
    IsRegularEpi (f ≫ g) :=
  (isRegularEpi_iff_strongEpi (f ≫ g)).mpr (strongEpi_comp f g)

/-- In a regular category, if `f ≫ g` is a regular epimorphism, then so is `g`. -/
theorem isRegularEpi_of_comp {E : Type u₂} [Category.{v₂} E] [Regular E]
    {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z) [hfg : IsRegularEpi (f ≫ g)] : IsRegularEpi g := by
  rw [isRegularEpi_iff_strongEpi] at hfg ⊢
  exact strongEpi_of_strongEpi f g

/-- In any category `E`, a morphism that is both a regular epimorphism and a monomorphism is an
isomorphism. -/
theorem isIso_of_isRegularEpi_of_mono {E : Type u₂} [Category.{v₂} E]
    {X Y : E} (f : X ⟶ Y) [IsRegularEpi f] [Mono f] : IsIso f :=
  isIso_of_mono_of_strongEpi f

/-- In a regular category, if `f : X ⟶ Y` is a regular epimorphism, then `Limits.image.ι f` is an
isomorphism. -/
theorem isIso_image_ι_of_isRegularEpi {E : Type u₂} [Category.{v₂} E] [Regular E]
    {X Y : E} (f : X ⟶ Y) [hf : IsRegularEpi f] : IsIso (Limits.image.ι f) := by
  have hfac : IsRegularEpi (Limits.factorThruImage f ≫ Limits.image.ι f) := by
    rwa [Limits.image.fac f]
  have : IsRegularEpi (Limits.image.ι f) :=
    @isRegularEpi_of_comp _ _ _ _ _ _ (Limits.factorThruImage f) (Limits.image.ι f) hfac
  exact isIso_of_isRegularEpi_of_mono (Limits.image.ι f)

/-- In a regular category, for composable `f : X ⟶ Y` and `g : Y ⟶ Z`, there is a unique morphism
`Limits.image (f ≫ g) ⟶ Limits.image g` commuting with `factorThruImage` and `image.ι`. -/
theorem existsUnique_image_comp_to_image {E : Type u₂} [Category.{v₂} E] [Regular E]
    {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃! h : Limits.image (f ≫ g) ⟶ Limits.image g,
      Limits.factorThruImage (f ≫ g) ≫ h = f ≫ Limits.factorThruImage g ∧
        h ≫ Limits.image.ι g = Limits.image.ι (f ≫ g) := by
  let sq : Arrow.mk (f ≫ g) ⟶ Arrow.mk g := Arrow.homMk' (u := f) (v := 𝟙 Z) (by simp)
  refine ⟨Limits.image.map sq,
    ⟨Limits.image.factor_map sq, by simpa [sq] using Limits.image.map_ι sq⟩, fun h ⟨_, hh₂⟩ ↦ ?_⟩
  apply (cancel_mono (Limits.image.ι g)).mp
  rw [hh₂]
  simpa [sq] using (Limits.image.map_ι sq).symm

private noncomputable def parallelPairFlipObjIso {J : Type u₁} [Category.{v₁} J]
    {E : Type u₂} [Category.{v₂} E] {H F : J ⥤ E} (β₁ β₂ : H ⟶ F) (j : J) :
    (parallelPair β₁ β₂).flip.obj j ≅ parallelPair (β₁.app j) (β₂.app j) :=
  parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)

/-- In `J ⥤ E` with `[Regular E]`, a natural transformation `α : F ⟶ G` is a regular epimorphism
if and only if every component `α.app j` (`j : J`) is a regular epimorphism in `E`. -/
theorem isRegularEpi_natTrans_iff {J : Type u₁} [Category.{v₁} J] {E : Type u₂} [Category.{v₂} E]
    [Regular E] {F G : J ⥤ E} (α : F ⟶ G) : IsRegularEpi α ↔ ∀ j : J, IsRegularEpi (α.app j) := by
  let β₁ : pullback α α ⟶ F := pullback.fst α α
  let β₂ : pullback α α ⟶ F := pullback.snd α α
  have hk : IsKernelPair α β₁ β₂ := IsKernelPair.of_hasPullback α
  have hkj : ∀ j : J, IsKernelPair (α.app j) (β₁.app j) (β₂.app j) := fun j ↦
    hk.map ((evaluation J E).obj j)
  constructor
  · intro _ j
    have hc : IsColimit (Cofork.ofπ α hk.w) := hk.toCoequalizer'
    have : ∀ k : J, HasColimit ((parallelPair β₁ β₂).flip.obj k) := fun k ↦
      have : HasCoequalizer (β₁.app k) (β₂.app k) := Regular.hasCoequalizer_of_isKernelPair (hkj k)
      hasColimit_of_iso (parallelPairFlipObjIso β₁ β₂ k)
    have : PreservesColimit (parallelPair β₁ β₂) ((evaluation J E).obj j) :=
      Limits.evaluation_preservesColimit (parallelPair β₁ β₂) j
    exact ⟨⟨Cofork.IsColimit.regularEpi
      (isColimitCoforkMapOfIsColimit ((evaluation J E).obj j) hk.w hc)⟩⟩
  · intro _
    exact ⟨⟨Cofork.IsColimit.regularEpi
      (evaluationJointlyReflectsColimits (Cofork.ofπ α hk.w) fun j ↦
        (isColimitMapCoconeCoforkEquiv ((evaluation J E).obj j) hk.w).symm
          ((hkj j).toCoequalizer'))⟩⟩

/-- For any category `J` and regular category `E`, the functor category `J ⥤ E` is regular. -/
scoped instance instRegularFunctorCategory {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] : Regular (J ⥤ E) where
  hasCoequalizer_of_isKernelPair {_ _ _ α β₁ β₂} hk := by
    have : ∀ j : J, HasColimit ((parallelPair β₁ β₂).flip.obj j) := fun j ↦
      have : HasCoequalizer (β₁.app j) (β₂.app j) :=
        Regular.hasCoequalizer_of_isKernelPair (hk.map ((evaluation J E).obj j))
      hasColimit_of_iso (parallelPairFlipObjIso β₁ β₂ j)
    exact Limits.functorCategoryHasColimit (parallelPair β₁ β₂)
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback sq hg := by
        rw [MorphismProperty.regularEpi_iff, isRegularEpi_natTrans_iff] at hg ⊢
        exact fun j ↦ Regular.regularEpiIsStableUnderBaseChange.of_isPullback
          (sq.map ((evaluation J E).obj j)) (hg j) }

/-- In `J ⥤ E` where `E` has pullbacks, every monomorphism is objectwise a monomorphism. -/
theorem mono_app_of_mono {J : Type u₁} [Category.{v₁} J] {E : Type u₂} [Category.{v₂} E]
    [HasPullbacks E] {F G : J ⥤ E} (m : F ⟶ G) [Mono m] (j : J) : Mono (m.app j) :=
  IsKernelPair.mono_of_eq_fst_snd ((IsKernelPair.id_of_mono m).map ((evaluation J E).obj j)) rfl

end RegularProperties

section FunctorialFactorization

private lemma fin2_zero_eq : (0 : Fin 2) = ⟨0, by decide⟩ := Fin.ext (by simp)
private lemma fin2_one_eq : (1 : Fin 2) = ⟨1, by decide⟩ := Fin.ext (by simp)
private lemma fin3_zero_eq : (0 : Fin 3) = ⟨0, by decide⟩ := Fin.ext (by simp)
private lemma fin3_one_eq : (1 : Fin 3) = ⟨1, by decide⟩ := Fin.ext (by simp)
private lemma fin3_two_eq : (2 : Fin 3) = ⟨2, by decide⟩ := Fin.ext (by simp)

private def embedFin2ToFin3 : Fin 2 ⥤ Fin 3 :=
  Monotone.functor (f := fun i : Fin 2 ↦ if i.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
    fun i j hij ↦ by
      have hle : i.val ≤ j.val := Fin.le_iff_val_le_val.mp hij
      dsimp only
      split_ifs <;> first | exact le_rfl | exact Fin.le_iff_val_le_val.mpr (by dsimp only; omega)

/-- Composition functor `(Fin 3 ⥤ C) ⥤ (Fin 2 ⥤ C)` sending `a ⟶ b ⟶ c` to `a ⟶ c`. -/
def compFunctor23 {C : Type u} [Category.{v} C] : (Fin 3 ⥤ C) ⥤ (Fin 2 ⥤ C) :=
  (whiskeringLeft (Fin 2) (Fin 3) C).obj embedFin2ToFin3

@[simp, grind =]
lemma compFunctor23_obj_zero {C : Type u} [Category.{v} C] (D : Fin 3 ⥤ C) :
    (compFunctor23.obj D).obj 0 = D.obj 0 := by
  simp [compFunctor23, embedFin2ToFin3, fin3_zero_eq]

@[simp, grind =]
lemma compFunctor23_obj_one {C : Type u} [Category.{v} C] (D : Fin 3 ⥤ C) :
    (compFunctor23.obj D).obj 1 = D.obj 2 := by
  simp [compFunctor23, embedFin2ToFin3, fin3_two_eq]

/-- On `0 ⟶ 1` in `Fin 2`, `compFunctor23` composes `0 ⟶ 1` and `1 ⟶ 2` in `Fin 3`. -/
lemma compFunctor23_obj_map_zero_one {C : Type u} [Category.{v} C] (D : Fin 3 ⥤ C) :
    (compFunctor23.obj D).map (homOfLE (Fin.zero_le 1)) =
      eqToHom (compFunctor23_obj_zero D) ≫
        D.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        D.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫
        eqToHom (compFunctor23_obj_one D).symm := by
  dsimp [compFunctor23]
  have hm : embedFin2ToFin3.map (homOfLE (Fin.zero_le 1)) =
      eqToHom (by simp [embedFin2ToFin3, fin3_zero_eq]) ≫
        homOfLE (by decide : (0 : Fin 3) ≤ 1) ≫ homOfLE (by decide : (1 : Fin 3) ≤ 2) ≫
        eqToHom (by simp [embedFin2ToFin3, fin3_two_eq]) :=
    Subsingleton.elim _ _
  rw [hm, D.map_comp, D.map_comp, D.map_comp, eqToHom_map, eqToHom_map]

/-- Middle-object evaluation functor `(Fin 3 ⥤ C) ⥤ C` sending `a ⟶ b ⟶ c` to `b`. -/
abbrev midFunctor3 {C : Type u} [Category.{v} C] : (Fin 3 ⥤ C) ⥤ C :=
  (evaluation (Fin 3) C).obj 1

/-- Definitional unfolding of `midFunctor3`. -/
lemma midFunctor3_def {C : Type u} [Category.{v} C] :
    (midFunctor3 : (Fin 3 ⥤ C) ⥤ C) = (evaluation (Fin 3) C).obj 1 := rfl

lemma midFunctor3_obj {C : Type u} [Category.{v} C] (D : Fin 3 ⥤ C) :
    midFunctor3.obj D = D.obj 1 := rfl

lemma midFunctor3_map {C : Type u} [Category.{v} C] {D₁ D₂ : Fin 3 ⥤ C} (α : D₁ ⟶ D₂) :
    midFunctor3.map α = α.app 1 := rfl

private abbrev fin2Zero : Fin 2 := ⟨0, by decide⟩
private abbrev fin2One : Fin 2 := ⟨1, by decide⟩
private abbrev fin2Hom01 : fin2Zero ⟶ fin2One := homOfLE (by decide)

private noncomputable def factObj {C : Type u} [Category.{v} C] [Regular C]
    (f : Fin 2 ⥤ C) : Fin 3 ⥤ C where
  obj i :=
    match i with
    | ⟨0, _⟩ => f.obj fin2Zero
    | ⟨1, _⟩ => Limits.image (f.map fin2Hom01)
    | ⟨2, _⟩ => f.obj fin2One
  map {i j} u :=
    let arr := f.map fin2Hom01
    match i, j, Fin.le_iff_val_le_val.mp (leOfHom u) with
    | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 (f.obj fin2Zero)
    | ⟨0, _⟩, ⟨1, _⟩, _ => Limits.factorThruImage arr
    | ⟨0, _⟩, ⟨2, _⟩, _ => arr
    | ⟨1, _⟩, ⟨1, _⟩, _ => 𝟙 (Limits.image arr)
    | ⟨1, _⟩, ⟨2, _⟩, _ => Limits.image.ι arr
    | ⟨2, _⟩, ⟨2, _⟩, _ => 𝟙 (f.obj fin2One)
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd (by dsimp only at h; exact h) (by omega)
    | ⟨2, _⟩, ⟨0, _⟩, h => absurd (by dsimp only at h; exact h) (by omega)
    | ⟨2, _⟩, ⟨1, _⟩, h => absurd (by dsimp only at h; exact h) (by omega)
  map_id i := by rcases i with ⟨_ | _ | _ | n, hi⟩ <;> first | rfl | omega
  map_comp {i j k} u v := by
    have hij : i.val ≤ j.val := Fin.le_iff_val_le_val.mp (leOfHom u)
    have hjk : j.val ≤ k.val := Fin.le_iff_val_le_val.mp (leOfHom v)
    rcases i with ⟨_ | _ | _ | ni, hi⟩ <;> rcases j with ⟨_ | _ | _ | nj, hj⟩ <;>
      rcases k with ⟨_ | _ | _ | nk, hk⟩
    all_goals dsimp only at hij hjk
    all_goals first | omega | simp

private noncomputable def factMap {C : Type u} [Category.{v} C] [Regular C]
    {f g : Fin 2 ⥤ C} (φ : f ⟶ g) : factObj f ⟶ factObj g where
  app i :=
    let sq : Arrow.mk (f.map fin2Hom01) ⟶ Arrow.mk (g.map fin2Hom01) :=
      Arrow.homMk' (u := φ.app fin2Zero) (v := φ.app fin2One) (φ.naturality fin2Hom01).symm
    match i with
    | ⟨0, _⟩ => φ.app fin2Zero
    | ⟨1, _⟩ => Limits.image.map sq
    | ⟨2, _⟩ => φ.app fin2One
  naturality {i j} u := by
    have hij : i.val ≤ j.val := Fin.le_iff_val_le_val.mp (leOfHom u)
    let sq : Arrow.mk (f.map fin2Hom01) ⟶ Arrow.mk (g.map fin2Hom01) :=
      Arrow.homMk' (u := φ.app fin2Zero) (v := φ.app fin2One) (φ.naturality fin2Hom01).symm
    rcases i with ⟨_ | _ | _ | ni, hi⟩ <;> rcases j with ⟨_ | _ | _ | nj, hj⟩
    all_goals dsimp only at hij
    · simp [factObj]
    · exact Limits.image.factor_map sq
    · exact φ.naturality fin2Hom01
    · omega
    · omega
    · simp [factObj]
    · exact (Limits.image.map_ι sq).symm
    all_goals first | omega | simp [factObj]

/-- Functorial regular-epimorphism / monomorphism image factorization functor
`(Fin 2 ⥤ C) ⥤ (Fin 3 ⥤ C)` on a regular category `C`. -/
noncomputable def factFunctor (C : Type u) [Category.{v} C] [Regular C] :
    (Fin 2 ⥤ C) ⥤ (Fin 3 ⥤ C) where
  obj := factObj
  map := factMap
  map_id f := by
    ext i
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · rfl
    · change Limits.image.map (𝟙 (Arrow.mk (f.map fin2Hom01))) = _
      exact Limits.image.map_id _
    · rfl
    · omega
  map_comp {f g h} φ ψ := by
    ext i
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · rfl
    · let sq₁ : Arrow.mk (f.map fin2Hom01) ⟶ Arrow.mk (g.map fin2Hom01) :=
        Arrow.homMk' (u := φ.app fin2Zero) (v := φ.app fin2One) (φ.naturality fin2Hom01).symm
      let sq₂ : Arrow.mk (g.map fin2Hom01) ⟶ Arrow.mk (h.map fin2Hom01) :=
        Arrow.homMk' (u := ψ.app fin2Zero) (v := ψ.app fin2One) (ψ.naturality fin2Hom01).symm
      change Limits.image.map (sq₁ ≫ sq₂) = Limits.image.map sq₁ ≫ Limits.image.map sq₂
      exact Limits.image.map_comp sq₁ sq₂
    · rfl
    · omega

@[simp, grind =]
lemma factFunctor_obj_zero {C : Type u} [Category.{v} C] [Regular C] (f : Fin 2 ⥤ C) :
    ((factFunctor C).obj f).obj 0 = f.obj 0 := by rw [fin3_zero_eq, fin2_zero_eq]; rfl

@[simp, grind =]
lemma factFunctor_obj_two {C : Type u} [Category.{v} C] [Regular C] (f : Fin 2 ⥤ C) :
    ((factFunctor C).obj f).obj 2 = f.obj 1 := by rw [fin3_two_eq, fin2_one_eq]; rfl

/-- Canonical isomorphism between `((factFunctor C).obj f).obj 1` and the categorical image of
`f.map (0 ⟶ 1)`. -/
noncomputable def factFunctorObjOneIso {C : Type u} [Category.{v} C] [Regular C] (f : Fin 2 ⥤ C) :
    ((factFunctor C).obj f).obj 1 ≅ Limits.image (f.map (homOfLE (Fin.zero_le 1))) := by
  have h1 : ((factFunctor C).obj f).obj 1 = Limits.image (f.map fin2Hom01) := by
    rw [fin3_one_eq]; rfl
  have hm : fin2Hom01 =
      eqToHom fin2_zero_eq.symm ≫ homOfLE (Fin.zero_le 1) ≫ eqToHom fin2_one_eq :=
    Subsingleton.elim _ _
  let sq : Arrow.mk (f.map fin2Hom01) ≅ Arrow.mk (f.map (homOfLE (Fin.zero_le 1))) :=
    Arrow.isoMk (eqToIso (congrArg f.obj fin2_zero_eq.symm))
      (eqToIso (congrArg f.obj fin2_one_eq.symm)) (by
        rw [hm, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
        simp)
  exact eqToIso h1 ≪≫ Limits.im.mapIso sq

/-- The first factor `0 ⟶ 1` produced by `factFunctor C` is a regular epimorphism. -/
instance instIsRegularEpiFactFunctorZeroOne {C : Type u} [Category.{v} C] [Regular C]
    (f : Fin 2 ⥤ C) :
    IsRegularEpi (((factFunctor C).obj f).map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) := by
  have hu : (homOfLE (by decide : (0 : Fin 3) ≤ 1)) =
      eqToHom fin3_zero_eq ≫
        homOfLE (by decide : (⟨0, by decide⟩ : Fin 3) ≤ ⟨1, by decide⟩) ≫
        eqToHom fin3_one_eq.symm := Subsingleton.elim _ _
  rw [hu, Functor.map_comp, Functor.map_comp]
  have : IsRegularEpi (((factFunctor C).obj f).map
      (homOfLE (by decide : (⟨0, by decide⟩ : Fin 3) ≤ ⟨1, by decide⟩))) := by
    change IsRegularEpi (Limits.factorThruImage (f.map fin2Hom01))
    rw [isRegularEpi_iff_strongEpi]; infer_instance
  have : IsRegularEpi (((factFunctor C).obj f).map
      (homOfLE (by decide : (⟨0, by decide⟩ : Fin 3) ≤ ⟨1, by decide⟩)) ≫
      ((factFunctor C).obj f).map (eqToHom fin3_one_eq.symm)) := isRegularEpi_comp _ _
  exact isRegularEpi_comp _ _

/-- The second factor `1 ⟶ 2` produced by `factFunctor C` is a monomorphism. -/
instance instMonoFactFunctorOneTwo {C : Type u} [Category.{v} C] [Regular C]
    (f : Fin 2 ⥤ C) :
    Mono (((factFunctor C).obj f).map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) := by
  have hu : (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
      eqToHom fin3_one_eq ≫
        homOfLE (by decide : (⟨1, by decide⟩ : Fin 3) ≤ ⟨2, by decide⟩) ≫
        eqToHom fin3_two_eq.symm := Subsingleton.elim _ _
  rw [hu, Functor.map_comp, Functor.map_comp]
  have : Mono (((factFunctor C).obj f).map
      (homOfLE (by decide : (⟨1, by decide⟩ : Fin 3) ≤ ⟨2, by decide⟩))) := by
    change Mono (Limits.image.ι (f.map fin2Hom01))
    infer_instance
  exact mono_comp _ _

/-- `factFunctor C` is a strict section of `compFunctor23`. -/
theorem factFunctor_comp_compFunctor23 (C : Type u) [Category.{v} C] [Regular C] :
    factFunctor C ⋙ compFunctor23 = 𝟭 (Fin 2 ⥤ C) := by
  refine CategoryTheory.Functor.ext (fun f ↦ ?_) (fun f g φ ↦ ?_)
  · refine CategoryTheory.Functor.ext
      (fun i ↦ by rcases i with ⟨_ | _ | n, hi⟩ <;> first | rfl | omega) (fun i j u ↦ ?_)
    have hij : i.val ≤ j.val := Fin.le_iff_val_le_val.mp (leOfHom u)
    rcases i with ⟨_ | _ | ni, hi⟩ <;> rcases j with ⟨_ | _ | nj, hj⟩
    all_goals dsimp only at hij
    · have hu : u = 𝟙 (⟨0, hi⟩ : Fin 2) := Subsingleton.elim _ _
      subst hu; simp
    · have hu : u = fin2Hom01 := Subsingleton.elim _ _
      subst hu
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · omega
    · omega
    · have hu : u = 𝟙 (⟨1, hi⟩ : Fin 2) := Subsingleton.elim _ _
      subst hu; simp
    all_goals omega
  · ext i
    simp only [NatTrans.comp_app, Functor.id_map, eqToHom_app]
    rcases i with ⟨_ | _ | n, hi⟩
    · exact ((Category.id_comp (φ.app fin2Zero ≫ 𝟙 _)).trans (Category.comp_id _)).symm
    · exact ((Category.id_comp (φ.app fin2One ≫ 𝟙 _)).trans (Category.comp_id _)).symm
    · omega

/-- Natural isomorphism `factFunctor C ⋙ compFunctor23 ≅ 𝟭 (Fin 2 ⥤ C)`. -/
noncomputable def factCompIso (C : Type u) [Category.{v} C] [Regular C] :
    factFunctor C ⋙ compFunctor23 ≅ 𝟭 (Fin 2 ⥤ C) :=
  eqToIso (factFunctor_comp_compFunctor23 C)

end FunctorialFactorization

section ImageDiagramConstruction

/-- Limit-cone arrow functor `(J ⥤ E) ⥤ (Fin 2 ⥤ (J ⥤ E))` sending `d` to
`(Functor.const J).obj (limit d) ⟶ d`. -/
noncomputable def limitConeArrowFunctor
    (J : Type u₁) [Category.{v₁} J] (E : Type u₂) [Category.{v₂} E] [HasLimitsOfShape J E] :
    (J ⥤ E) ⥤ (Fin 2 ⥤ (J ⥤ E)) where
  obj d :=
    { obj := fun i ↦
        match i with
        | ⟨0, _⟩ => (Functor.const J).obj (limit d)
        | ⟨1, _⟩ => d
      map := fun {i j} u ↦
        match i, j, Fin.le_iff_val_le_val.mp (leOfHom u) with
        | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 ((Functor.const J).obj (limit d))
        | ⟨0, _⟩, ⟨1, _⟩, _ => (limit.cone d).π
        | ⟨1, _⟩, ⟨1, _⟩, _ => 𝟙 d
        | ⟨1, _⟩, ⟨0, _⟩, h => absurd (by dsimp only at h; exact h) (by omega)
      map_id := fun i ↦ by rcases i with ⟨_ | _ | n, hi⟩ <;> first | rfl | omega
      map_comp := fun {i j k} u v ↦ by
        have hij : i.val ≤ j.val := Fin.le_iff_val_le_val.mp (leOfHom u)
        have hjk : j.val ≤ k.val := Fin.le_iff_val_le_val.mp (leOfHom v)
        rcases i with ⟨_ | _ | ni, hi⟩ <;> rcases j with ⟨_ | _ | nj, hj⟩ <;>
          rcases k with ⟨_ | _ | nk, hk⟩
        all_goals dsimp only at hij hjk
        all_goals first | omega | simp }
  map {d₁ d₂} α :=
    { app := fun i ↦
        match i with
        | ⟨0, _⟩ => (Functor.const J).map (lim.map α)
        | ⟨1, _⟩ => α
      naturality := fun {i j} u ↦ by
        have hij : i.val ≤ j.val := Fin.le_iff_val_le_val.mp (leOfHom u)
        rcases i with ⟨_ | _ | ni, hi⟩ <;> rcases j with ⟨_ | _ | nj, hj⟩
        all_goals dsimp only at hij
        · simp
        · ext k; exact (limMap_π α k).symm
        · omega
        · omega
        · simp
        all_goals omega }
  map_id d := by
    ext i k
    rcases i with ⟨_ | _ | n, hi⟩
    · dsimp; ext j; simp
    · simp
    · omega
  map_comp α β := by
    ext i k
    rcases i with ⟨_ | _ | n, hi⟩
    · dsimp; ext j; simp
    · simp
    · omega

@[simp, grind =]
lemma limitConeArrowFunctor_obj_zero {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [HasLimitsOfShape J E] (d : J ⥤ E) :
    ((limitConeArrowFunctor J E).obj d).obj 0 = (Functor.const J).obj (limit d) := by
  rw [fin2_zero_eq]; rfl

@[simp, grind =]
lemma limitConeArrowFunctor_obj_one {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [HasLimitsOfShape J E] (d : J ⥤ E) :
    ((limitConeArrowFunctor J E).obj d).obj 1 = d := by
  rw [fin2_one_eq]; rfl

/-- The image diagram endofunctor `\Im : (J ⥤ E) ⥤ (J ⥤ E)` defined as the composite
`limitConeArrowFunctor J E ⋙ factFunctor (J ⥤ E) ⋙ midFunctor3`. -/
@[expose]
noncomputable def imageDiagramFunctor (J : Type u₁) [Category.{v₁} J] (E : Type u₂)
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] : (J ⥤ E) ⥤ (J ⥤ E) :=
  limitConeArrowFunctor J E ⋙ factFunctor (J ⥤ E) ⋙ midFunctor3

/-- Definitional unfolding of `imageDiagramFunctor`. -/
lemma imageDiagramFunctor_def (J : Type u₁) [Category.{v₁} J] (E : Type u₂) [Category.{v₂} E]
    [Regular E] [HasLimitsOfShape J E] :
    imageDiagramFunctor J E = limitConeArrowFunctor J E ⋙ factFunctor (J ⥤ E) ⋙ midFunctor3 := rfl

/-- Shorthand `imageDiagram d` for `(imageDiagramFunctor J E).obj d`. -/
noncomputable abbrev imageDiagram {J : Type u₁} [Category.{v₁} J] {E : Type u₂} [Category.{v₂} E]
    [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) : J ⥤ E :=
  (imageDiagramFunctor J E).obj d

lemma imageDiagram_eq_image_limitCone {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) :
    imageDiagram d = Limits.image ((limit.cone d).π) := by
  change ((factFunctor (J ⥤ E)).obj ((limitConeArrowFunctor J E).obj d)).obj 1 = _
  rw [fin3_one_eq]; rfl

private theorem limitConeFact_eval_zero_eq (J : Type u₁) [Category.{v₁} J] (E : Type u₂)
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] :
    limitConeArrowFunctor J E ⋙ factFunctor (J ⥤ E) ⋙ (evaluation (Fin 3) (J ⥤ E)).obj 0 =
      lim ⋙ Functor.const J := by
  have hobj : ∀ d : J ⥤ E,
      ((factFunctor (J ⥤ E)).obj ((limitConeArrowFunctor J E).obj d)).obj 0 =
        (Functor.const J).obj (limit d) := fun d ↦ by rw [fin3_zero_eq]; rfl
  refine CategoryTheory.Functor.ext hobj (fun d₁ d₂ α ↦ ?_)
  dsimp [evaluation]
  apply (cancel_mono (eqToHom (hobj d₂))).mp
  rw [assoc, assoc, eqToHom_trans, eqToHom_refl, comp_id]
  have hnat := ((factFunctor (J ⥤ E)).map ((limitConeArrowFunctor J E).map α)).naturality
    (eqToHom fin3_zero_eq)
  rw [eqToHom_map, eqToHom_map] at hnat
  exact hnat.symm

private theorem limitConeFact_eval_two_eq (J : Type u₁) [Category.{v₁} J] (E : Type u₂)
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] :
    limitConeArrowFunctor J E ⋙ factFunctor (J ⥤ E) ⋙ (evaluation (Fin 3) (J ⥤ E)).obj 2 =
      𝟭 (J ⥤ E) := by
  have hobj : ∀ d : J ⥤ E,
      ((factFunctor (J ⥤ E)).obj ((limitConeArrowFunctor J E).obj d)).obj 2 = d := fun d ↦ by
    rw [fin3_two_eq]; rfl
  refine CategoryTheory.Functor.ext hobj (fun d₁ d₂ α ↦ ?_)
  dsimp [evaluation]
  apply (cancel_mono (eqToHom (hobj d₂))).mp
  rw [assoc, assoc, eqToHom_trans, eqToHom_refl, comp_id]
  have hnat := ((factFunctor (J ⥤ E)).map ((limitConeArrowFunctor J E).map α)).naturality
    (eqToHom fin3_two_eq)
  rw [eqToHom_map, eqToHom_map] at hnat
  exact hnat.symm

/-- Natural regular epimorphism `lim ⋙ Functor.const J ⟶ imageDiagramFunctor J E` factoring the
limit cone through the image diagram. -/
noncomputable def limitToImageDiagram (J : Type u₁) [Category.{v₁} J] (E : Type u₂)
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] :
    (lim ⋙ Functor.const J : (J ⥤ E) ⥤ (J ⥤ E)) ⟶ imageDiagramFunctor J E :=
  eqToHom (limitConeFact_eval_zero_eq J E).symm ≫
    whiskerLeft (limitConeArrowFunctor J E) (whiskerLeft (factFunctor (J ⥤ E))
      ((evaluation (Fin 3) (J ⥤ E)).map (homOfLE (by decide : (0 : Fin 3) ≤ 1))))

/-- Natural monomorphism `imageDiagramFunctor J E ⟶ 𝟭 (J ⥤ E)` embedding the image diagram into
the original diagram. -/
noncomputable def imageDiagramToSelf (J : Type u₁) [Category.{v₁} J] (E : Type u₂)
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] : imageDiagramFunctor J E ⟶ 𝟭 (J ⥤ E) :=
  whiskerLeft (limitConeArrowFunctor J E) (whiskerLeft (factFunctor (J ⥤ E))
      ((evaluation (Fin 3) (J ⥤ E)).map (homOfLE (by decide : (1 : Fin 3) ≤ 2)))) ≫
    eqToHom (limitConeFact_eval_two_eq J E)

/-- Componentwise regular epimorphism instance for `(limitToImageDiagram J E).app d`. -/
instance instIsRegularEpiLimitToImageDiagramApp {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) :
    IsRegularEpi ((limitToImageDiagram J E).app d) := by
  dsimp only [limitToImageDiagram, imageDiagramFunctor, evaluation]
  simp only [NatTrans.comp_app, eqToHom_app, whiskerLeft_app]
  exact isRegularEpi_comp _ _

/-- Objectwise regular epimorphism instance for `((limitToImageDiagram J E).app d).app j`. -/
instance instIsRegularEpiLimitToImageDiagramAppApp {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) (j : J) :
    IsRegularEpi (((limitToImageDiagram J E).app d).app j) :=
  (isRegularEpi_natTrans_iff ((limitToImageDiagram J E).app d)).mp inferInstance j

/-- Componentwise monomorphism instance for `(imageDiagramToSelf J E).app d`. -/
instance instMonoImageDiagramToSelfApp {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) :
    Mono ((imageDiagramToSelf J E).app d) := by
  dsimp only [imageDiagramToSelf, imageDiagramFunctor, evaluation]
  simp only [NatTrans.comp_app, eqToHom_app, whiskerLeft_app]
  exact mono_comp _ _

/-- Objectwise monomorphism instance for `((imageDiagramToSelf J E).app d).app j`. -/
instance instMonoImageDiagramToSelfAppApp {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) (j : J) :
    Mono (((imageDiagramToSelf J E).app d).app j) :=
  mono_app_of_mono ((imageDiagramToSelf J E).app d) j

/-- `(limitToImageDiagram J E).app d` followed by `(imageDiagramToSelf J E).app d` equals
`(limit.cone d).π`. -/
@[reassoc (attr := simp), grind =]
theorem limitToImageDiagram_comp_imageDiagramToSelf {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) :
    (limitToImageDiagram J E).app d ≫ (imageDiagramToSelf J E).app d = (limit.cone d).π := by
  let F := (factFunctor (J ⥤ E)).obj ((limitConeArrowFunctor J E).obj d)
  dsimp only [limitToImageDiagram, imageDiagramToSelf, imageDiagramFunctor, evaluation]
  simp only [NatTrans.comp_app, eqToHom_app, whiskerLeft_app, assoc]
  rw [← assoc (F.map _), ← F.map_comp]
  have hu : (homOfLE (by decide : (0 : Fin 3) ≤ 1) ≫ homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
      eqToHom fin3_zero_eq ≫
        homOfLE (by decide : (⟨0, by decide⟩ : Fin 3) ≤ ⟨2, by decide⟩) ≫
        eqToHom fin3_two_eq.symm := Subsingleton.elim _ _
  rw [hu, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  simp only [assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Objectwise factorization of `limit.π d j` through `(imageDiagram d).obj j`. -/
@[reassoc (attr := simp), grind =]
theorem limitToImageDiagram_app_comp_imageDiagramToSelf_app {J : Type u₁} [Category.{v₁} J]
    {E : Type u₂} [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) (j : J) :
    ((limitToImageDiagram J E).app d).app j ≫ ((imageDiagramToSelf J E).app d).app j =
      limit.π d j :=
  NatTrans.congr_app (limitToImageDiagram_comp_imageDiagramToSelf d) j

/-- Canonical isomorphism `(imageDiagram d).obj j ≅ Limits.image (limit.π d j)`. -/
noncomputable def imageDiagramObjIso {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) (j : J) :
    (imageDiagram d).obj j ≅ Limits.image (limit.π d j) :=
  Limits.image.isoStrongEpiMono (((limitToImageDiagram J E).app d).app j)
    (((imageDiagramToSelf J E).app d).app j)
    (limitToImageDiagram_app_comp_imageDiagramToSelf_app d j)

@[reassoc (attr := simp), grind =]
lemma imageDiagramObjIso_hom_comp_ι {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) (j : J) :
    (imageDiagramObjIso d j).hom ≫ Limits.image.ι (limit.π d j) =
      ((imageDiagramToSelf J E).app d).app j :=
  Limits.image.isoStrongEpiMono_hom_comp_ι _ _ _

@[reassoc (attr := simp), grind =]
lemma imageDiagramObjIso_inv_comp_toSelf {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) (j : J) :
    (imageDiagramObjIso d j).inv ≫ ((imageDiagramToSelf J E).app d).app j =
      Limits.image.ι (limit.π d j) :=
  Limits.image.isoStrongEpiMono_inv_comp_mono _ _ _

/-- In `FintypeCat.{u}`, the set-theoretic image of `(imageDiagram d).obj j ⟶ d.obj j` equals
`Set.range (limit.π d j)`. -/
theorem range_imageDiagramToSelf_app {J : Type u₁} [Category.{v₁} J]
    [HasLimitsOfShape J FintypeCat.{u}] (d : J ⥤ FintypeCat.{u}) (j : J) :
    Set.range (((imageDiagramToSelf J FintypeCat.{u}).app d).app j) = Set.range (limit.π d j) := by
  have hsurj : Function.Surjective (((limitToImageDiagram J FintypeCat.{u}).app d).app j) :=
    (isRegularEpi_fintypeCat_iff_surjective _).mp inferInstance
  have hcomp : (((imageDiagramToSelf J FintypeCat.{u}).app d).app j) ∘
      (((limitToImageDiagram J FintypeCat.{u}).app d).app j) = limit.π d j :=
    funext fun x ↦ congrArg (fun k : limit d ⟶ d.obj j ↦ k x)
      (limitToImageDiagram_app_comp_imageDiagramToSelf_app d j)
  rw [← hcomp, hsurj.range_comp]

end ImageDiagramConstruction

section LimitInvarianceAndCommutingRectangle

/-- Canonical isomorphism `limit (imageDiagram d) ≅ limit d` for any diagram `d : J ⥤ E` in a
regular category `E` with `J`-shaped limits. -/
noncomputable def limitImageDiagramIso {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) :
    limit (imageDiagram d) ≅ limit d := by
  let e := (limitToImageDiagram J E).app d
  let m := (imageDiagramToSelf J E).app d
  let f : limit d ⟶ limit (imageDiagram d) := limit.lift (imageDiagram d) ⟨limit d, e⟩
  let g : limit (imageDiagram d) ⟶ limit d := limMap m
  have hfg : f ≫ g = 𝟙 (limit d) := by ext j; simp [f, g, e, m]
  have : Mono g := ⟨fun u₁ u₂ hu ↦ by
    ext j
    apply (cancel_mono (m.app j)).mp
    simpa [g, assoc] using hu =≫ limit.π d j⟩
  have hgf : g ≫ f = 𝟙 (limit (imageDiagram d)) := by
    apply (cancel_mono g).mp; rw [assoc, hfg, comp_id, id_comp]
  exact { hom := g, inv := f, hom_inv_id := hgf, inv_hom_id := hfg }

@[simp, grind =]
lemma limitImageDiagramIso_hom {J : Type u₁} [Category.{v₁} J] {E : Type u₂} [Category.{v₂} E]
    [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) :
    (limitImageDiagramIso d).hom = limMap ((imageDiagramToSelf J E).app d) := by rfl

@[simp, grind =]
lemma limitImageDiagramIso_inv {J : Type u₁} [Category.{v₁} J] {E : Type u₂} [Category.{v₂} E]
    [Regular E] [HasLimitsOfShape J E] (d : J ⥤ E) :
    (limitImageDiagramIso d).inv =
      limit.lift (imageDiagram d) ⟨limit d, (limitToImageDiagram J E).app d⟩ := by rfl

/-- If `InLim d` holds in a regular category with strict initial objects, then `(imageDiagram d)`
is initial at every object `j : J`. -/
theorem isInitial_imageDiagram_of_inLim {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasStrictInitialObjects E] [HasLimitsOfShape J E]
    {d : J ⥤ E} (h : InLim d) (j : J) : Nonempty (IsInitial ((imageDiagram d).obj j)) := by
  obtain ⟨hL⟩ := h
  let ej : limit d ⟶ (imageDiagram d).obj j := ((limitToImageDiagram J E).app d).app j
  have : Mono ej :=
    (hL.hom_ext ej (hL.to _)).symm ▸ mono_from_isInitial_of_hasStrictInitialObjects hL _
  have : IsIso ej := isIso_of_isRegularEpi_of_mono ej
  exact ⟨hL.ofIso (asIso ej)⟩

/-- If `(imageDiagram d).obj j₀` is initial for some `j₀ : J` in a regular category with strict
initial objects, then `InLim d` holds. -/
theorem inLim_of_isInitial_imageDiagram {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasStrictInitialObjects E] [HasLimitsOfShape J E]
    {d : J ⥤ E} {j₀ : J} (hj₀ : Nonempty (IsInitial ((imageDiagram d).obj j₀))) : InLim d := by
  obtain ⟨hI⟩ := hj₀
  exact ⟨hI.ofStrict (((limitToImageDiagram J E).app d).app j₀)⟩

/-- Global-from-local initiality of the image diagram: if `(imageDiagram d).obj j₀` is initial for
any `j₀ : J`, then `(imageDiagram d).obj j` is initial for all `j : J`. -/
theorem isInitial_imageDiagram_forall_of_exists {J : Type u₁} [Category.{v₁} J] {E : Type u₂}
    [Category.{v₂} E] [Regular E] [HasStrictInitialObjects E] [HasLimitsOfShape J E]
    {d : J ⥤ E} {j₀ : J} (hj₀ : Nonempty (IsInitial ((imageDiagram d).obj j₀))) :
    ∀ j : J, Nonempty (IsInitial ((imageDiagram d).obj j)) :=
  isInitial_imageDiagram_of_inLim (inLim_of_isInitial_imageDiagram hj₀)

/-- Over any nonempty index category `J` in a regular category `E` with strict initial objects and
`J`-shaped limits, `InLim d` holds if and only if `(imageDiagram d).obj j` is initial for some
`j : J`. -/
theorem inLim_iff_exists_isInitial_imageDiagram {J : Type u₁} [Category.{v₁} J] [Nonempty J]
    {E : Type u₂} [Category.{v₂} E] [Regular E] [HasStrictInitialObjects E] [HasLimitsOfShape J E]
    (d : J ⥤ E) : InLim d ↔ ∃ j : J, Nonempty (IsInitial ((imageDiagram d).obj j)) :=
  ⟨fun h ↦ let ⟨j₀⟩ := ‹Nonempty J›; ⟨j₀, isInitial_imageDiagram_of_inLim h j₀⟩,
   fun ⟨_, hj⟩ ↦ inLim_of_isInitial_imageDiagram hj⟩

/-- Whenever `⊤_ E` is not initial, `InLim d ↔ ∃ j : J, Nonempty (IsInitial ((imageDiagram d).obj
j))` holds for every index category `J` (including empty `J`). -/
theorem inLim_iff_exists_isInitial_imageDiagram_of_not_isInitial_terminal {J : Type u₁}
    [Category.{v₁} J] {E : Type u₂} [Category.{v₂} E] [Regular E] [HasStrictInitialObjects E]
    [HasLimitsOfShape J E] (hT : IsEmpty (IsInitial (⊤_ E))) (d : J ⥤ E) :
    InLim d ↔ ∃ j : J, Nonempty (IsInitial ((imageDiagram d).obj j)) := by
  by_cases hJ : Nonempty J
  · exact inLim_iff_exists_isInitial_imageDiagram d
  · have : IsEmpty J := not_nonempty_iff.mp hJ
    refine ⟨fun ⟨hL⟩ ↦ ?_, fun ⟨j, _⟩ ↦ isEmptyElim j⟩
    let cTerm : Cone d :=
      { pt := ⊤_ E, π := { app := fun j ↦ isEmptyElim j, naturality := fun j ↦ isEmptyElim j } }
    let eTerm : limit d ≅ ⊤_ E :=
      { hom := terminal.from (limit d), inv := limit.lift d cTerm
        hom_inv_id := limit.hom_ext fun j ↦ isEmptyElim j, inv_hom_id := terminal.hom_ext _ _ }
    exact (hT.false (hL.ofIso eTerm)).elim

/-- In `FintypeCat.{u}`, for any finite-object index category `J` (even when `J` is empty),
`InLim d` holds if and only if `(imageDiagram d).obj j` is empty for some `j : J`. -/
theorem inLim_fintypeCat_iff_exists_isEmpty_imageDiagram {J : Type u₁} [Category.{v₁} J]
    [Finite J] (d : J ⥤ FintypeCat.{u}) : InLim d ↔ ∃ j : J, IsEmpty ((imageDiagram d).obj j) := by
  have hT : IsEmpty (IsInitial (⊤_ FintypeCat.{u})) := by
    rw [← not_nonempty_iff, isInitial_fintypeCat_iff_isEmpty, not_isEmpty_iff]
    exact ⟨terminal.from (FintypeCat.of PUnit.{u + 1}) PUnit.unit⟩
  simpa only [isInitial_fintypeCat_iff_isEmpty] using
    inLim_iff_exists_isInitial_imageDiagram_of_not_isInitial_terminal hT d

private lemma fin2_eq_of_eq_zero_iff {a b : Fin 2} (h : a = 0 ↔ b = 0) : a = b := by
  by_cases ha : a = 0
  · exact ha.trans (h.mp ha).symm
  · have hb : b ≠ 0 := mt h.mpr ha
    have ha0 : a.val ≠ 0 := fun hv ↦ ha (Fin.ext (by simpa using hv))
    have hb0 : b.val ≠ 0 := fun hv ↦ hb (Fin.ext (by simpa using hv))
    have := a.isLt; have := b.isLt
    exact Fin.ext (by omega)

private lemma finset_univ_inf_fin2_eq_zero_iff {J : Type u₁} [Fintype J] (g : J → Fin 2) :
    Finset.univ.inf g = 0 ↔ ∃ j : J, g j = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨j₀, hj₀⟩ ↦ Fin.ext (Nat.eq_zero_of_le_zero
    (Fin.le_iff_val_le_val.mp ((Finset.inf_le (f := g) (Finset.mem_univ j₀)).trans_eq hj₀)))⟩
  by_contra hno
  push Not at hno
  have h1 : ∀ j : J, (1 : Fin 2) ≤ g j := fun j ↦ by
    have hj0 : (g j).val ≠ 0 := fun hv ↦ hno j (Fin.ext (by simpa using hv))
    have := (g j).isLt
    rw [Fin.le_iff_val_le_val, Fin.val_one]; omega
  have hle : (1 : Fin 2) ≤ Finset.univ.inf g := Finset.le_inf fun j _ ↦ h1 j
  rw [h0, Fin.le_iff_val_le_val] at hle
  simp only [Fin.val_one, Fin.val_zero] at hle
  omega

private lemma commuting_rectangle_of_iff {J : Type u₁} [SmallCategory J] [FinCategory J]
    {E : Type u₂} [Category.{v₂} E] [Regular E] [HasStrictInitialObjects E]
    (hIff : ∀ d : J ⥤ E, InLim d ↔ ∃ j : J, Nonempty (IsInitial ((imageDiagram d).obj j))) :
    (lim ⋙ isInitialFunctor E : (J ⥤ E) ⥤ Fin 2) =
      imageDiagramFunctor J E ⋙
        ((whiskeringRight J E (Fin 2)).obj (isInitialFunctor E)) ⋙ lim := by
  refine CategoryTheory.Functor.ext (fun d ↦ fin2_eq_of_eq_zero_iff ?_)
    (fun _ _ _ ↦ Subsingleton.elim _ _)
  change (isInitialFunctor E).obj (limit d) = 0 ↔ limit (imageDiagram d ⋙ isInitialFunctor E) = 0
  rw [isInitialFunctor_obj_eq_zero_iff, ← inLim_iff,
    Limits.CompleteLattice.finite_limit_eq_finset_univ_inf, finset_univ_inf_fin2_eq_zero_iff]
  simp only [Functor.comp_obj, isInitialFunctor_obj_eq_zero_iff]
  exact hIff d

/-- **Commuting Rectangle for the Image Diagram Endofunctor**: for any nonempty finite category
`J` and regular category `E` with strict initial objects, testing whether `limit d` is initial
equals passing to `imageDiagram d`, applying `isInitialFunctor E` objectwise, and taking `lim` in
`Fin 2`. -/
theorem commuting_rectangle_imageDiagram {J : Type u₁} [SmallCategory J] [FinCategory J]
    [Nonempty J] {E : Type u₂} [Category.{v₂} E] [Regular E] [HasStrictInitialObjects E] :
    (lim ⋙ isInitialFunctor E : (J ⥤ E) ⥤ Fin 2) =
      imageDiagramFunctor J E ⋙
        ((whiskeringRight J E (Fin 2)).obj (isInitialFunctor E)) ⋙ lim :=
  commuting_rectangle_of_iff inLim_iff_exists_isInitial_imageDiagram

/-- Unconditional commuting rectangle over any finite category `J` (including empty `J`) when
`⊤_ E` is not initial in `E`. -/
theorem commuting_rectangle_imageDiagram_of_not_isInitial_terminal {J : Type u₁} [SmallCategory J]
    [FinCategory J] {E : Type u₂} [Category.{v₂} E] [Regular E] [HasStrictInitialObjects E]
    (hT : IsEmpty (IsInitial (⊤_ E))) :
    (lim ⋙ isInitialFunctor E : (J ⥤ E) ⥤ Fin 2) =
      imageDiagramFunctor J E ⋙
        ((whiskeringRight J E (Fin 2)).obj (isInitialFunctor E)) ⋙ lim :=
  commuting_rectangle_of_iff (inLim_iff_exists_isInitial_imageDiagram_of_not_isInitial_terminal hT)

end LimitInvarianceAndCommutingRectangle

end Papers.arxiv_2605_24240
