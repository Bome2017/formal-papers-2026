module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Reggio, "On implicit operations and
   balanced categories", arXiv:2609.15626 (v1), https://arxiv.org/abs/2609.15626v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Presentable.FinitelyGenerated
public import PaperLib.CategoryTheory.Presentable.WellCopowered
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Papers.arxiv_2609_15626.AmalgamationCoregular
public import Papers.arxiv_2609_15626.BalancedOperations
public import Papers.arxiv_2609_15626.ImplicitOperations
public import Papers.arxiv_2609_15626.Preliminaries
public import Papers.arxiv_2609_15626.StrongESOperations

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Algebraic and Order-Theoretic Witnesses and Sharpness Counterexamples

This module provides concrete non-degenerate algebraic and order-theoretic intended-domain
witnesses and sharpness counterexamples for the main theorems and hypotheses of Luca Reggio's
preprint *On implicit operations and balanced categories* (`arXiv:2609.15626v1`). All results are
proved under standard Lean axioms.

## Main declarations

* **Algebraic intended-domain witness (`AddCommGrpCat.{0}` with `AddCommGrpCat.of ℤ`)**:
  * `Papers.arxiv_2609_15626.extremalEpi_addCommGrpCat_iff_surjective` and
    `surjective_of_extremalEpi_addCommGrpCat`: extremal epimorphisms in `AddCommGrpCat.{0}`
    coincide with surjective group homomorphisms.
  * `Papers.arxiv_2609_15626.isExtremalProjective_int_addCommGrpCat`,
    `isExtremalGenerator_int_addCommGrpCat`, and
    `isExtremalProjectiveGenerator_int_addCommGrpCat`: the free abelian group `AddCommGrpCat.of ℤ`
    on one generator is an extremal projective generator of `AddCommGrpCat.{0}`.
  * `Papers.arxiv_2609_15626.hasSESProperty_addCommGrpCat`,
    `wellCopowered_addCommGrpCat`, and `hasAmalgamationProperty_addCommGrpCat`:
    `AddCommGrpCat.{0}` satisfies `SES`, well-copoweredness, and the amalgamation property (`AP`).
  * `Papers.arxiv_2609_15626.main_characterization_addCommGrpCat` and
    `extendsToTotal_int_addCommGrpCat`: joint instantiation of all hypotheses of
    Theorem 1.1(i)–(iii) on `AddCommGrpCat.{0}`.
* **Non-balanced LFP + AP sharpness witness (`Bool` with `false ≤ true`)**:
  * `Papers.arxiv_2609_15626.hasLimitsOfSize_bool`, `hasColimitsOfSize_bool`,
    `isFinitelyPresentable_bool`, `isCardinalFilteredGenerator_bool`,
    `isLocallyFinitelyPresentable_bool`, `wellCopowered_bool`, and `isFinitelyGenerated_bool`:
    completeness, cocompleteness, local finite presentability, well-copoweredness, and finite
    generation of every object in the thin category `Bool`.
  * `Papers.arxiv_2609_15626.hasAmalgamationProperty_bool` and
    `isExtremalProjectiveGenerator_true_bool`: `Bool` satisfies the amalgamation property (`AP`)
    and `true : Bool` is an extremal projective generator.
  * `Papers.arxiv_2609_15626.not_hasESProperty_bool`, `not_hasSESProperty_bool`,
    `not_forall_continuous_extendsToTotal_bool`, `boolEmptyPartialOp`, and
    `exists_continuous_not_extendsToTotal_bool`: `Bool` fails both `ES` and `SES`, and admits an
    explicit `Empty`-ary representable, continuous, and principal implicit partial operation on
    `Hom(true, -)` that does not extend to an implicit total operation.

## Source correspondence

* Section 1, Theorem 1.1 & algebraic variety discussion (lines 123–166), Section 2.1–2.2, and
  Section 6 (`AP`): `extremalEpi_addCommGrpCat_iff_surjective`,
  `isExtremalProjective_int_addCommGrpCat`, `isExtremalGenerator_int_addCommGrpCat`,
  `isExtremalProjectiveGenerator_int_addCommGrpCat`, `hasSESProperty_addCommGrpCat`,
  `wellCopowered_addCommGrpCat`, `hasAmalgamationProperty_addCommGrpCat`,
  `main_characterization_addCommGrpCat`, `extendsToTotal_int_addCommGrpCat`.
* Section 1, Theorem 1.1(i)–(iii), Section 4, Corollary 4.7, Section 6 (`AP`, `WES`, `SES`), and
  Section 7, Theorem 7.1 sharpness: `hasLimitsOfSize_bool`, `hasColimitsOfSize_bool`,
  `isFinitelyPresentable_bool`, `isCardinalFilteredGenerator_bool`,
  `isLocallyFinitelyPresentable_bool`, `hasAmalgamationProperty_bool`,
  `isExtremalProjectiveGenerator_true_bool`, `not_hasESProperty_bool`, `not_hasSESProperty_bool`,
  `not_forall_continuous_extendsToTotal_bool`, `boolEmptyDelta`, `boolEmptyPartialOp`,
  `not_extendsToTotal_boolEmptyPartialOp`, `exists_continuous_not_extendsToTotal_bool`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_15626

open CategoryTheory CategoryTheory.Limits Opposite PaperLib.CategoryTheory

attribute [local instance] ImplicitPartialOp.mono_inc
attribute [local instance] IsExtremalGenerator.extremalEpi_canonical
/-! ### Algebraic category witness: `AddCommGrpCat.{0}` with generator `AddCommGrpCat.of ℤ` -/

section AddCommGrpCatWitness

/-- In `AddCommGrpCat.{0}`, a morphism is an extremal epimorphism if and only if its underlying
group homomorphism is surjective. -/
theorem extremalEpi_addCommGrpCat_iff_surjective {Y X : AddCommGrpCat.{0}} (e : Y ⟶ X) :
    ExtremalEpi e ↔ Function.Surjective e.hom := by
  refine ⟨fun he ↦ ?_, fun hsurj ↦ ?_⟩
  · let R : AddCommGrpCat.{0} := AddCommGrpCat.of e.hom.range
    let i : R ⟶ X := AddCommGrpCat.ofHom e.hom.range.subtype
    let p : Y ⟶ R := AddCommGrpCat.ofHom e.hom.rangeRestrict
    have hi_mono : Mono i := (AddCommGrpCat.mono_iff_injective i).mpr Subtype.val_injective
    have hfac : p ≫ i = e := by
      ext y
      rfl
    have hi_iso : IsIso i := he.isIso p i hfac
    intro x
    let r : R := (inv i).hom x
    have hr : i.hom r = x := ConcreteCategory.congr_hom (IsIso.inv_hom_id i) x
    obtain ⟨y, hy⟩ := r.2
    exact ⟨y, hy.trans hr⟩
  · have : Epi e := (AddCommGrpCat.epi_iff_surjective e).mpr hsurj
    refine
      { toEpi := inferInstance
        isIso := fun {_} p i fac _ ↦ by
          have : Epi i := epi_of_epi_fac fac
          exact isIso_of_mono_of_epi i }

/-- Every extremal epimorphism in `AddCommGrpCat.{0}` has a surjective underlying homomorphism. -/
theorem surjective_of_extremalEpi_addCommGrpCat {Y X : AddCommGrpCat.{0}} (e : Y ⟶ X)
    [ExtremalEpi e] :
    Function.Surjective e.hom :=
  (extremalEpi_addCommGrpCat_iff_surjective e).mp inferInstance

/-- The free abelian group `AddCommGrpCat.of ℤ` on one generator is extremal projective in
`AddCommGrpCat.{0}`. -/
instance isExtremalProjective_int_addCommGrpCat :
    IsExtremalProjective (AddCommGrpCat.of ℤ) where
  hasLifting {Y _} e _ f := by
    obtain ⟨y, hy⟩ := surjective_of_extremalEpi_addCommGrpCat e (f.hom 1)
    refine ⟨AddCommGrpCat.ofHom (zmultiplesHom Y y), ?_⟩
    apply AddCommGrpCat.int_hom_ext
    simpa using hy

/-- The free abelian group `AddCommGrpCat.of ℤ` is an extremal generator of
`AddCommGrpCat.{0}`. -/
instance isExtremalGenerator_int_addCommGrpCat :
    IsExtremalGenerator (AddCommGrpCat.of ℤ) := by
  refine (isExtremalGenerator_iff_mono (AddCommGrpCat.of ℤ)).mpr fun {S X} m _ hm ↦ ?_
  have hminj : Function.Injective m.hom :=
    (AddCommGrpCat.mono_iff_injective m).mp inferInstance
  have hnot_surj : ¬ Function.Surjective m.hom := fun hmsurj ↦ hm (by
    let eqv : S ≃+ X := AddEquiv.ofBijective m.hom ⟨hminj, hmsurj⟩
    have hm_eq : m = eqv.toAddCommGrpIso.hom := by
      ext s
      rfl
    rw [hm_eq]
    infer_instance)
  have hex : ∃ x : X, x ∉ Set.range m.hom := by
    by_contra! hall
    exact hnot_surj fun x ↦ hall x
  obtain ⟨x, hx⟩ := hex
  refine ⟨AddCommGrpCat.ofHom (zmultiplesHom X x), fun g hg ↦ hx ⟨g.hom 1, ?_⟩⟩
  have h1 := ConcreteCategory.congr_hom hg (1 : ℤ)
  simpa using h1

/-- `AddCommGrpCat.of ℤ` is an extremal projective generator of `AddCommGrpCat.{0}`. -/
instance isExtremalProjectiveGenerator_int_addCommGrpCat :
    IsExtremalProjectiveGenerator (AddCommGrpCat.of ℤ) where

/-- `AddCommGrpCat.{0}` satisfies the strong `ES` property (`SES`), since it is abelian and every
monomorphism is normal hence regular. -/
instance hasSESProperty_addCommGrpCat : HasSESProperty AddCommGrpCat.{0} where
  isRegularMono_of_mono {_ _} m hm := by
    have : NormalMono m := AddCommGrpCat.normalMono m hm
    infer_instance

/-- `AddCommGrpCat.{0}` is well-copowered: quotient objects of `A : AddCommGrpCat.{0}` inject into
`AddSubgroup A : Type 0` via the kernel of their quotient epimorphism. -/
scoped instance wellCopowered_addCommGrpCat : WellCopowered.{0} AddCommGrpCat.{0} := by
  refine ⟨fun X ↦ ?_⟩
  let A : AddCommGrpCat.{0} := unop X
  let kerOf : Subobject X → AddSubgroup A := fun S ↦ S.arrow.unop.hom.ker
  have hle : ∀ (S₁ S₂ : Subobject X), kerOf S₁ ≤ kerOf S₂ → S₂ ≤ S₁ := by
    intro S₁ S₂ hker
    let Q₁ : AddCommGrpCat.{0} := unop (S₁ : (AddCommGrpCat.{0})ᵒᵖ)
    let Q₂ : AddCommGrpCat.{0} := unop (S₂ : (AddCommGrpCat.{0})ᵒᵖ)
    let e₁ : A ⟶ Q₁ := S₁.arrow.unop
    let e₂ : A ⟶ Q₂ := S₂.arrow.unop
    have hsurj : Function.Surjective e₁.hom :=
      (AddCommGrpCat.epi_iff_surjective e₁).mp inferInstance
    let liftFn : Q₁ → Q₂ := fun z ↦ e₂.hom (Classical.choose (hsurj z))
    have hlift_eq : ∀ a : A, liftFn (e₁.hom a) = e₂.hom a := by
      intro a
      let a' : A := Classical.choose (hsurj (e₁.hom a))
      have ha' : e₁.hom a' = e₁.hom a := Classical.choose_spec (hsurj (e₁.hom a))
      have hmem : a' - a ∈ kerOf S₁ := by
        rw [AddMonoidHom.mem_ker, map_sub, ha', sub_self]
      have hmem₂ : a' - a ∈ kerOf S₂ := hker hmem
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at hmem₂
      exact hmem₂
    let qHom : Q₁ →+ Q₂ :=
      { toFun := liftFn
        map_zero' := by
          rw [← map_zero e₁.hom, hlift_eq, map_zero]
        map_add' := fun z₁ z₂ ↦ by
          obtain ⟨a₁, rfl⟩ := hsurj z₁
          obtain ⟨a₂, rfl⟩ := hsurj z₂
          rw [← map_add e₁.hom, hlift_eq, map_add, hlift_eq, hlift_eq] }
    let g : Q₁ ⟶ Q₂ := AddCommGrpCat.ofHom qHom
    have hcomm : g.op ≫ S₁.arrow = S₂.arrow := by
      apply Quiver.Hom.unop_inj
      ext a
      exact hlift_eq a
    exact Subobject.le_of_comm g.op hcomm
  refine small_of_injective (f := kerOf) fun S₁ S₂ hEq ↦
    le_antisymm (hle S₂ S₁ hEq.ge) (hle S₁ S₂ hEq.le)

/-- `AddCommGrpCat.{0}` satisfies the amalgamation property (`AP`): pushouts exist and
monomorphisms are stable under pushouts in any abelian category. -/
instance hasAmalgamationProperty_addCommGrpCat :
    HasAmalgamationProperty AddCommGrpCat.{0} where
  exists_amalgamation {_ _ _} α β _ _ :=
    ⟨pushout α β, pushout.inl α β, pushout.inr α β,
      inferInstance, inferInstance, pushout.condition⟩

/-- Multiplication by `2` on `AddCommGrpCat.of ℤ` is a monomorphism that is not an isomorphism,
confirming that `AddCommGrpCat.{0}` has proper subobjects and non-trivial monomorphisms. -/
theorem mono_and_not_isIso_double_int_addCommGrpCat :
    Mono (AddCommGrpCat.ofHom (zmultiplesHom ℤ (2 : ℤ)) :
        AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) ∧
      ¬ IsIso (AddCommGrpCat.ofHom (zmultiplesHom ℤ (2 : ℤ)) :
        AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) := by
  let d : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
    AddCommGrpCat.ofHom (zmultiplesHom ℤ (2 : ℤ))
  refine ⟨(AddCommGrpCat.mono_iff_injective d).mpr fun a b hab ↦ ?_, fun hiso ↦ ?_⟩
  · exact mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by simpa [d, zsmul_eq_mul] using hab)
  · have h1 : d.hom ((inv d).hom (1 : ℤ)) = 1 :=
      ConcreteCategory.congr_hom (IsIso.inv_hom_id d) (1 : ℤ)
    let k : ℤ := (inv d).hom (1 : ℤ)
    have hk : k * 2 = 1 := by
      simpa [d, k, zsmul_eq_mul] using h1
    omega

/-- Joint instantiation of all three equivalences of the main characterization theorem on the
non-degenerate algebraic category `AddCommGrpCat.{0}` with generator `AddCommGrpCat.of ℤ`. -/
theorem main_characterization_addCommGrpCat :
    (HasESProperty AddCommGrpCat.{0} ↔
      ∀ (I : Type) (p : ImplicitPartialOp (coyoneda.obj (op (AddCommGrpCat.of ℤ))) I),
        p.IsRepresentable → p.ExtendsToTotal) ∧
    (HasSESProperty AddCommGrpCat.{0} ↔
      ∀ (I : Type) (p : ImplicitPartialOp (coyoneda.obj (op (AddCommGrpCat.of ℤ))) I),
        p.IsPrincipal → p.ExtendsToTotal) ∧
    (HasESProperty AddCommGrpCat.{0} ↔
      ∀ (I : Type) (p : ImplicitPartialOp (coyoneda.obj (op (AddCommGrpCat.of ℤ))) I),
        p.IsContinuous → p.ExtendsToTotal) := by
  obtain ⟨h1, h2, h3⟩ := main_characterization (AddCommGrpCat.of ℤ)
  exact ⟨h1, h2, h3 wellCopowered_addCommGrpCat⟩

/-- Every representable, principal, or continuous implicit partial operation on
`Hom(AddCommGrpCat.of ℤ, -)` extends to an implicit total operation. -/
theorem extendsToTotal_int_addCommGrpCat (I : Type)
    (p : ImplicitPartialOp (coyoneda.obj (op (AddCommGrpCat.of ℤ))) I) :
    (p.IsRepresentable → p.ExtendsToTotal) ∧
      (p.IsPrincipal → p.ExtendsToTotal) ∧
      (p.IsContinuous → p.ExtendsToTotal) := by
  obtain ⟨h1, h2, h3⟩ := main_characterization_addCommGrpCat
  have hES : HasESProperty AddCommGrpCat.{0} := HasSESProperty.hasESProperty
  exact ⟨h1.mp hES I p, h2.mp hasSESProperty_addCommGrpCat I p, h3.mp hES I p⟩

end AddCommGrpCatWitness

/-! ### Order-theoretic sharpness witness: `Bool` (`false ≤ true`) -/

section BoolSharpnessWitness

/-- Every morphism in the thin category `Bool` is a monomorphism. -/
theorem mono_of_bool {a b : Bool} (f : a ⟶ b) : Mono f :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Every morphism in the thin category `Bool` is an epimorphism. -/
theorem epi_of_bool {a b : Bool} (f : a ⟶ b) : Epi f :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Every extremal epimorphism in the thin category `Bool` is an isomorphism. -/
theorem isIso_of_extremalEpi_bool {a b : Bool} (e : a ⟶ b) [ExtremalEpi e] : IsIso e := by
  have : Mono e := mono_of_bool e
  exact ExtremalEpi.isIso e (𝟙 a) e (Category.id_comp e)

private lemma exists_isGLB_bool (S : Set Bool) : ∃ x : Bool, IsGLB S x := by
  classical
  refine ⟨if false ∈ S then false else true, ⟨fun b hb ↦ ?_, fun x hx ↦ ?_⟩⟩
  · split_ifs with hf
    · exact Bool.false_le b
    · cases b with
      | false => exact False.elim (hf hb)
      | true => exact le_rfl
  · split_ifs with hf
    · exact hx hf
    · exact Bool.le_true x

private lemma exists_isLUB_bool (S : Set Bool) : ∃ x : Bool, IsLUB S x := by
  classical
  refine ⟨if true ∈ S then true else false, ⟨fun b hb ↦ ?_, fun x hx ↦ ?_⟩⟩
  · split_ifs with ht
    · exact Bool.le_true b
    · cases b with
      | false => exact le_rfl
      | true => exact False.elim (ht hb)
  · split_ifs with ht
    · exact hx ht
    · exact Bool.false_le x

/-- The thin category `Bool` (`false ≤ true`) admits all small limits. -/
scoped instance hasLimitsOfSize_bool : HasLimitsOfSize.{0, 0} Bool where
  has_limits_of_shape _ _ :=
    { has_limit F := (Preorder.hasLimit_iff_hasGLB F).mpr (exists_isGLB_bool _) }

/-- The thin category `Bool` (`false ≤ true`) admits all small colimits. -/
scoped instance hasColimitsOfSize_bool : HasColimitsOfSize.{0, 0} Bool where
  has_colimits_of_shape _ _ :=
    { has_colimit F := (Preorder.hasColimit_iff_hasLUB F).mpr (exists_isLUB_bool _) }

/-- Every object `b : Bool` is finitely presentable in the thin category `Bool`. -/
scoped instance isFinitelyPresentable_bool (b : Bool) : IsFinitelyPresentable.{0} b := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun f ↦ ?_)
    (fun i _ _ _ ↦ ⟨i, 𝟙 i, Subsingleton.elim (α := b ⟶ D.obj i) _ _⟩)⟩
  cases b with
  | false =>
    let j₀ : J := IsFiltered.nonempty.some
    exact ⟨j₀, homOfLE (Bool.false_le (D.obj j₀)),
      Subsingleton.elim (α := false ⟶ c.pt) _ _⟩
  | true =>
    classical
    by_cases hex : ∃ j : J, D.obj j = true
    · obtain ⟨j, hj⟩ := hex
      exact ⟨j, homOfLE (by rw [hj]), Subsingleton.elim (α := true ⟶ c.pt) _ _⟩
    · have hall : ∀ j : J, D.obj j ≤ false := fun j ↦ by
        cases h : D.obj j with
        | false => exact le_rfl
        | true => exact False.elim (hex ⟨j, h⟩)
      let s : Cocone D :=
        { pt := false
          ι := { app j := homOfLE (hall j) } }
      have hle : true ≤ false := (leOfHom f).trans (leOfHom (hc.desc s))
      exact False.elim (by revert hle; decide)

/-- The family of all elements of `Bool` forms an `ℵ₀`-filtered generator of `Bool`. -/
theorem isCardinalFilteredGenerator_bool :
    let _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
    (ObjectProperty.ofObj (id : Bool → Bool)).IsCardinalFilteredGenerator
      Cardinal.aleph0.{0} := by
  let _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine
    { le_isCardinalPresentable := fun X _ ↦
        (isCardinalPresentable_iff _ _).mpr (isFinitelyPresentable_bool X)
      exists_colimitsOfShape := fun X ↦ ?_ }
  have hFiltUnit : IsFiltered Unit :=
    { nonempty := ⟨()⟩
      cocone_objs := fun _ _ ↦ ⟨(), 𝟙 (), 𝟙 (), trivial⟩
      cocone_maps := fun {_ _} _ _ ↦ ⟨(), 𝟙 (), Subsingleton.elim _ _⟩ }
  have hCardFilt : IsCardinalFiltered Unit Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff Unit).mpr hFiltUnit
  refine ⟨Unit, inferInstance, hCardFilt, ⟨?_⟩⟩
  exact
    { diag := (Functor.const Unit).obj X
      ι := 𝟙 ((Functor.const Unit).obj X)
      isColimit :=
        { desc := fun s ↦ s.ι.app ()
          fac := fun _ _ ↦ Subsingleton.elim _ _
          uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }
      prop_diag_obj := fun _ ↦ ObjectProperty.ofObj_apply id X }

/-- The thin category `Bool` (`false ≤ true`) is locally finitely presentable. -/
scoped instance isLocallyFinitelyPresentable_bool : IsLocallyFinitelyPresentable.{0} Bool := by
  let _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hGen : HasCardinalFilteredGenerator Bool Cardinal.aleph0.{0} :=
    isCardinalFilteredGenerator_bool.hasCardinalFilteredGenerator
  exact { toHasCardinalFilteredGenerator := hGen, toHasColimitsOfSize := hasColimitsOfSize_bool }

/-- `Bool` is locally presentable (at universe `0`). -/
scoped instance isLocallyPresentable_bool : IsLocallyPresentable.{0} Bool :=
  ⟨⟨Cardinal.aleph0.{0}, Cardinal.fact_isRegular_aleph0, isLocallyFinitelyPresentable_bool⟩⟩

/-- `Bool` is well-copowered as a locally presentable category. -/
scoped instance wellCopowered_bool : WellCopowered.{0} Bool :=
  wellCopowered_of_isLocallyPresentable Bool

/-- Every object of `Bool` is finitely generated. -/
scoped instance isFinitelyGenerated_bool (b : Bool) : IsFinitelyGenerated.{0} b :=
  instIsFinitelyGeneratedOfIsFinitelyPresentable b

/-- The thin category `Bool` satisfies the amalgamation property (`AP`), since every morphism is a
monomorphism and `true` amalgamates every span. -/
instance hasAmalgamationProperty_bool : HasAmalgamationProperty Bool where
  exists_amalgamation {_ y z} _ _ _ _ :=
    ⟨true, homOfLE (Bool.le_true y), homOfLE (Bool.le_true z),
      mono_of_bool _, mono_of_bool _, Subsingleton.elim _ _⟩

/-- `true : Bool` is extremal projective in `Bool`, since every extremal epimorphism in `Bool` is
an isomorphism. -/
instance isExtremalProjective_true_bool : IsExtremalProjective (true : Bool) where
  hasLifting {_ _} e _ f := by
    have : IsIso e := isIso_of_extremalEpi_bool e
    exact ⟨f ≫ inv e, Subsingleton.elim _ _⟩

/-- `true : Bool` is an extremal generator of `Bool`: for both `false` and `true`, the canonical
copower arrow out of `∐_{true ⟶ X} true` is an isomorphism hence an extremal epimorphism. -/
instance isExtremalGenerator_true_bool : IsExtremalGenerator (true : Bool) where
  hasCopower I := inferInstance
  extremalEpi_canonical X := by
    cases X with
    | false =>
      have hiso : IsIso (canonicalCopowerArrow (true : Bool) false) :=
        ⟨⟨homOfLE (Bool.false_le _), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      infer_instance
    | true =>
      have hiso : IsIso (canonicalCopowerArrow (true : Bool) true) :=
        ⟨⟨Sigma.ι (fun _ : ((true : Bool) ⟶ true) ↦ (true : Bool)) (𝟙 (true : Bool)),
          Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      infer_instance

/-- `true : Bool` is an extremal projective generator of `Bool`. -/
instance isExtremalProjectiveGenerator_true_bool :
    IsExtremalProjectiveGenerator (true : Bool) where

/-- The unique morphism `false ⟶ true` in `Bool`, witnessing a non-isomorphic bimorphism between
finitely generated objects. -/
def boolFalseToTrue : (false : Bool) ⟶ (true : Bool) :=
  homOfLE (Bool.false_le true)

/-- Unfolding identity for `boolFalseToTrue`. -/
theorem boolFalseToTrue_def : boolFalseToTrue = homOfLE (Bool.false_le true) :=
  rfl

/-- `boolFalseToTrue` is both an epimorphism and a monomorphism, yet not an isomorphism. -/
theorem epi_mono_not_isIso_boolFalseToTrue :
    Epi boolFalseToTrue ∧ Mono boolFalseToTrue ∧ ¬ IsIso boolFalseToTrue := by
  refine ⟨epi_of_bool _, mono_of_bool _, fun hiso ↦ ?_⟩
  have hle : true ≤ false := leOfHom (inv boolFalseToTrue)
  revert hle
  decide

/-- The thin category `Bool` is not balanced. -/
theorem not_balanced_bool : ¬ Balanced Bool := by
  intro hBal
  obtain ⟨hEpi, hMono, hNotIso⟩ := epi_mono_not_isIso_boolFalseToTrue
  exact hNotIso (@isIso_of_mono_of_epi _ _ hBal _ _ boolFalseToTrue hMono hEpi)

/-- The thin category `Bool` fails the `ES` property, despite being locally finitely presentable,
satisfying the amalgamation property, and admitting an extremal projective generator. -/
theorem not_hasESProperty_bool : ¬ HasESProperty Bool := by
  rw [hasESProperty_iff_balanced]
  exact not_balanced_bool

/-- The thin category `Bool` fails the strong `ES` property (`SES`). -/
theorem not_hasSESProperty_bool : ¬ HasSESProperty Bool :=
  fun hSES ↦ not_hasESProperty_bool (@HasSESProperty.hasESProperty _ _ hSES)

/-- Deduction from `hasESProperty_iff_continuous_extendsToTotal (true : Bool)` and
`not_hasESProperty_bool` that `Bool` admits a continuous implicit partial operation on
`Hom(true, -)` that does not extend to an implicit total operation. -/
theorem not_forall_continuous_extendsToTotal_bool :
    ∃ (I : Type) (p : ImplicitPartialOp (coyoneda.obj (op (true : Bool))) I),
      p.IsContinuous ∧ ¬ p.ExtendsToTotal := by
  have hnot :
      ¬ ∀ (I : Type) (p : ImplicitPartialOp (coyoneda.obj (op (true : Bool))) I),
          p.IsContinuous → p.ExtendsToTotal :=
    fun hall ↦
      not_hasESProperty_bool
        ((hasESProperty_iff_continuous_extendsToTotal (true : Bool)).mpr hall)
  push Not at hnot
  exact hnot

/-- The epimorphism `δ : (∐ fun _ : Empty ↦ (true : Bool)) ⟶ true` from the empty copower
(`false`) to `true` in `Bool`. -/
noncomputable def boolEmptyDelta : (∐ fun _ : Empty ↦ (true : Bool)) ⟶ (true : Bool) :=
  homOfLE (Bool.le_true _)

/-- Unfolding identity for `boolEmptyDelta`. -/
theorem boolEmptyDelta_def :
    boolEmptyDelta = homOfLE (Bool.le_true (∐ fun _ : Empty ↦ (true : Bool))) :=
  rfl

/-- `boolEmptyDelta` is an epimorphism in `Bool`. -/
instance epi_boolEmptyDelta : Epi boolEmptyDelta :=
  epi_of_bool boolEmptyDelta

/-- `boolEmptyDelta` is not an extremal epimorphism, since the empty copower of `true` in `Bool`
equals `false`. -/
theorem not_extremalEpi_boolEmptyDelta : ¬ ExtremalEpi boolEmptyDelta := by
  intro hext
  have hiso : IsIso boolEmptyDelta := isIso_of_extremalEpi_bool boolEmptyDelta
  let toFalse : (∐ fun _ : Empty ↦ (true : Bool)) ⟶ false := Sigma.desc Empty.elim
  have hle : true ≤ false := leOfHom (inv boolEmptyDelta ≫ toFalse)
  revert hle
  decide

/-- The explicit `Empty`-ary implicit partial operation on `coyoneda.obj (op (true : Bool))` with
corepresentable domain `coyoneda.obj (op (true : Bool))` embedded via `boolEmptyDelta` and
identity operation morphism. -/
@[expose]
noncomputable def boolEmptyPartialOp :
    ImplicitPartialOp (coyoneda.obj (op (true : Bool))) Empty where
  dom := coyoneda.obj (op (true : Bool))
  inc := deltaToPower (true : Bool) Empty boolEmptyDelta
  op := 𝟙 (coyoneda.obj (op (true : Bool)))

@[simp]
theorem boolEmptyPartialOp_dom :
    boolEmptyPartialOp.dom = coyoneda.obj (op (true : Bool)) :=
  rfl

@[simp]
theorem boolEmptyPartialOp_inc :
    boolEmptyPartialOp.inc = deltaToPower (true : Bool) Empty boolEmptyDelta :=
  rfl

@[simp]
theorem boolEmptyPartialOp_op :
    boolEmptyPartialOp.op = 𝟙 (coyoneda.obj (op (true : Bool))) :=
  rfl

/-- `boolEmptyPartialOp` is representable. -/
theorem isRepresentable_boolEmptyPartialOp : boolEmptyPartialOp.IsRepresentable :=
  Functor.IsCorepresentable.mk' (Iso.refl (coyoneda.obj (op (true : Bool))))

/-- `boolEmptyPartialOp` is continuous (preserves all small limits). -/
theorem isContinuous_boolEmptyPartialOp : boolEmptyPartialOp.IsContinuous :=
  isRepresentable_boolEmptyPartialOp.isContinuous

/-- `boolEmptyPartialOp` is principal. -/
theorem isPrincipal_boolEmptyPartialOp : boolEmptyPartialOp.IsPrincipal :=
  isRepresentable_boolEmptyPartialOp.isPrincipal

/-- `boolEmptyPartialOp` does not extend to an implicit total operation, because any `Empty`-ary
total operation on `Hom(true, -)` evaluates at `false` on `Empty.elim` to produce a morphism
`true ⟶ false`. -/
theorem not_extendsToTotal_boolEmptyPartialOp : ¬ boolEmptyPartialOp.ExtendsToTotal := by
  rintro ⟨g, -⟩
  have hle : true ≤ false := leOfHom (g.app false Empty.elim)
  revert hle
  decide

/-- Explicit finitary sharpness witness on `Bool`: there exists a finite-arity (`Empty`) implicit
partial operation on `coyoneda.obj (op (true : Bool))` that is simultaneously representable,
continuous, and principal, yet does not extend to an implicit total operation, while the global
non-extendability criterion of `hasESProperty_iff_continuous_extendsToTotal (true : Bool)` also
holds. -/
theorem exists_continuous_not_extendsToTotal_bool :
    (∃ (I : Type) (_ : Finite I) (p : ImplicitPartialOp (coyoneda.obj (op (true : Bool))) I),
      p.IsRepresentable ∧ p.IsContinuous ∧ p.IsPrincipal ∧ ¬ p.ExtendsToTotal) ∧
      ((HasESProperty Bool ↔
        ∀ (I : Type) (p : ImplicitPartialOp (coyoneda.obj (op (true : Bool))) I),
          p.IsContinuous → p.ExtendsToTotal) ∧
        ¬ ∀ (I : Type) (p : ImplicitPartialOp (coyoneda.obj (op (true : Bool))) I),
          p.IsContinuous → p.ExtendsToTotal) := by
  refine ⟨⟨Empty, inferInstance, boolEmptyPartialOp, isRepresentable_boolEmptyPartialOp,
    isContinuous_boolEmptyPartialOp, isPrincipal_boolEmptyPartialOp,
    not_extendsToTotal_boolEmptyPartialOp⟩,
    hasESProperty_iff_continuous_extendsToTotal (true : Bool),
    fun hall ↦ not_hasESProperty_bool
      ((hasESProperty_iff_continuous_extendsToTotal (true : Bool)).mpr hall)⟩

end BoolSharpnessWitness

end Papers.arxiv_2609_15626
