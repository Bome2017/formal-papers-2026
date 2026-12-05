module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Papers.arxiv_2603_26368.AddSpan
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.RingTheory.LittleWedderburn

/-!
# Finite Additive Functor Category, Subfunctor Lattice, and Socle

Abelian category structure and subobject/socle theory for finite-valued additive functors on
`AddSpan M_fam`:
1. `AddFunctorCat M_fam`: full abelian subcategory of `AddSpan M_fam ⥤ AddCommGrpCat` consisting of
   additive functors taking finite abelian group values, closed under subobjects, quotients, zero,
   and finite biproducts, with finite hom-sets and pointwise `Mono`/`Epi`/`IsIso` criteria.
2. `AddSubfunctor F`: complete modular finite lattice of additive subfunctors of `F`, together with
   functorial `comap`/`map` Galois connections, `ker`, `range`, `toFunctor`, `quotient`, first
   isomorphism theorems, and order isomorphisms `AddSubfunctor F ≃o Subobject F`,
   `AddSubfunctor H.toFunctor ≃o Set.Iic H`, and `AddSubfunctor H.quotient ≃o Set.Ici H`.
3. `Simple`, `IsSemisimpleFunctor`, `socle`: Schur–Wedderburn theorem showing `End S` is a finite
   commutative field for every simple functor `S`, atom/coatom characterizations, socle
   universality, and semisimplicity characterizations via complemented lattices, biproducts of
   simple functors, and intersections of maximal proper subfunctors.

## Source correspondence
* `arXiv:2603.26368v1`, Sections 1–4 (`𝒞_{+1} = Fun(𝒞, Ab)`, subfunctors, quotients, simple
  functors and finite commutative endomorphism fields `End(S)`, semisimple functors, and `soc(F)`).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject

universe w u

/-! ### 1. The finite additive functor category `AddFunctorCat M_fam` -/

section AddFunctorCat

/-- Pointwise evaluation of a finite sum of morphisms in `AddCommGrpCat`. -/
theorem addCommGrpCat_sum_apply.{v} {α : Type*} (s : Finset α)
    {A B : AddCommGrpCat.{v}} (g : α → (A ⟶ B)) (x : A) :
    (∑ a ∈ s, g a) x = ∑ a ∈ s, g a x := by
  classical induction s using Finset.induction_on with
  | empty => rfl | insert a s ha ih => simp [Finset.sum_insert ha, ih]

variable {R : Type u} [Ring R] {ι : Type w} (M_fam : ι → ModuleCat.{u} R)

/-- Object property cutting out additive functors with finite abelian group values. -/
@[expose] def isAddFiniteFunctor : ObjectProperty (AddSpan M_fam ⥤ AddCommGrpCat.{max w u}) :=
  fun F ↦ F.Additive ∧ ∀ X : AddSpan M_fam, Finite (F.obj X)

theorem isAddFiniteFunctor_iff (F : AddSpan M_fam ⥤ AddCommGrpCat.{max w u}) :
    isAddFiniteFunctor M_fam F ↔ F.Additive ∧ ∀ X : AddSpan M_fam, Finite (F.obj X) := by rfl

/-- The category `𝒞_{+1} = AddFunctorCat M_fam` of finite-valued additive functors. -/
abbrev AddFunctorCat : Type (max w u + 1) := (isAddFiniteFunctor M_fam).FullSubcategory

instance instAdditiveObjAddFunctorCat (F : AddFunctorCat M_fam) : F.1.Additive := F.2.1
instance instFiniteObjAddFunctorCat (F : AddFunctorCat M_fam) (X : AddSpan M_fam) :
    Finite (F.1.obj X) := F.2.2 X

section HomAppSimp
variable {M_fam}
@[simp, grind =] theorem AddFunctorCat.hom_id_app_apply (F : AddFunctorCat M_fam)
    (X : AddSpan M_fam) (x : F.1.obj X) : (𝟙 F : F ⟶ F).hom.app X x = x := by rfl
@[simp, grind =] theorem AddFunctorCat.hom_comp_app_apply {F G H : AddFunctorCat M_fam}
    (η₁ : F ⟶ G) (η₂ : G ⟶ H) (X : AddSpan M_fam) (x : F.1.obj X) :
    (η₁ ≫ η₂).hom.app X x = η₂.hom.app X (η₁.hom.app X x) := by rfl
@[simp, grind =] theorem AddFunctorCat.hom_zero_app_apply (F G : AddFunctorCat M_fam)
    (X : AddSpan M_fam) (x : F.1.obj X) : (0 : F ⟶ G).hom.app X x = 0 := by rfl
@[simp, grind =] theorem AddFunctorCat.hom_add_app_apply {F G : AddFunctorCat M_fam}
    (η₁ η₂ : F ⟶ G) (X : AddSpan M_fam) (x : F.1.obj X) :
    (η₁ + η₂).hom.app X x = η₁.hom.app X x + η₂.hom.app X x := by rfl
@[simp, grind =] theorem AddFunctorCat.hom_neg_app_apply {F G : AddFunctorCat M_fam}
    (η : F ⟶ G) (X : AddSpan M_fam) (x : F.1.obj X) :
    (-η).hom.app X x = -η.hom.app X x := by rfl
@[simp, grind =] theorem AddFunctorCat.hom_sub_app_apply {F G : AddFunctorCat M_fam}
    (η₁ η₂ : F ⟶ G) (X : AddSpan M_fam) (x : F.1.obj X) :
    (η₁ - η₂).hom.app X x = η₁.hom.app X x - η₂.hom.app X x := by rfl

/-- Pointwise evaluation of a finite sum of morphisms in `AddFunctorCat M_fam`. -/
theorem hom_sum_app_apply {F G : AddFunctorCat M_fam} {α : Type*} (s : Finset α)
    (g : α → (F ⟶ G)) (X : AddSpan M_fam) (x : F.1.obj X) :
    (∑ a ∈ s, g a).hom.app X x = ∑ a ∈ s, (g a).hom.app X x := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
end HomAppSimp

instance instIsClosedUnderSubobjectsAddFiniteFunctor :
    (isAddFiniteFunctor M_fam).IsClosedUnderSubobjects where
  prop_of_mono {_ G} ι _ hG := by
    have := hG.1; have := hG.2
    refine ⟨{ map_add := fun {_ Y f g} ↦ ?_ }, fun X ↦ Finite.of_injective _
      ((AddCommGrpCat.mono_iff_injective (ι.app X)).mp
        (inferInstanceAs (Mono (((evaluation _ _).obj X).map ι))))⟩
    have : Mono (ι.app Y) := inferInstanceAs (Mono (((evaluation _ _).obj Y).map ι))
    rw [← cancel_mono (ι.app Y), ι.naturality (f + g), G.map_add, Preadditive.comp_add,
      Preadditive.add_comp, ι.naturality f, ι.naturality g]

instance instIsClosedUnderQuotientsAddFiniteFunctor :
    (isAddFiniteFunctor M_fam).IsClosedUnderQuotients where
  prop_of_epi {F _} π _ hF := by
    have := hF.1; have := hF.2
    refine ⟨{ map_add := fun {X _ f g} ↦ ?_ }, fun X ↦ Finite.of_surjective _
      ((AddCommGrpCat.epi_iff_surjective (π.app X)).mp
        (inferInstanceAs (Epi (((evaluation _ _).obj X).map π))))⟩
    have : Epi (π.app X) := inferInstanceAs (Epi (((evaluation _ _).obj X).map π))
    rw [← cancel_epi (π.app X), Preadditive.comp_add, ← π.naturality (f + g),
      ← π.naturality f, ← π.naturality g, F.map_add, Preadditive.add_comp]

instance instContainsZeroAddFiniteFunctor : (isAddFiniteFunctor M_fam).ContainsZero where
  exists_zero := ⟨0, Limits.isZero_zero _,
    ⟨{ map_add := ((Limits.isZero_zero _).obj _).eq_of_src _ _ }, fun X ↦ by
      let Z0 := (0 : AddSpan M_fam ⥤ AddCommGrpCat.{max w u}).obj X
      have hZ : IsZero Z0 := (Limits.isZero_zero _).obj X
      have : Subsingleton Z0 := ⟨fun a b ↦
        (congrArg (fun φ : Z0 ⟶ Z0 ↦ φ a) (hZ.eq_of_src (𝟙 Z0) 0)).trans
          (congrArg (fun φ : Z0 ⟶ Z0 ↦ φ b) (hZ.eq_of_src (𝟙 Z0) 0)).symm⟩
      infer_instance⟩⟩

instance instIsClosedUnderBinaryProductsAddFiniteFunctor :
    (isAddFiniteFunctor M_fam).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro H ⟨p⟩
    let F₁ := p.diag.obj (.mk .left); let F₂ := p.diag.obj (.mk .right)
    have hL := p.prop_diag_obj (.mk .left); have hR := p.prop_diag_obj (.mk .right)
    have := hL.1; have := hR.1; have := hL.2; have := hR.2
    let π₁ : F₁ ⊞ F₂ ⟶ F₁ := biprod.fst; let π₂ : F₁ ⊞ F₂ ⟶ F₂ := biprod.snd
    let ι₁ : F₁ ⟶ F₁ ⊞ F₂ := biprod.inl; let ι₂ : F₂ ⟶ F₁ ⊞ F₂ := biprod.inr
    have htot : ∀ X, π₁.app X ≫ ι₁.app X + π₂.app X ≫ ι₂.app X = 𝟙 ((F₁ ⊞ F₂).obj X) :=
      fun X ↦ congrArg (fun η : F₁ ⊞ F₂ ⟶ F₁ ⊞ F₂ ↦ η.app X) biprod.total
    have hBiprod : isAddFiniteFunctor M_fam (F₁ ⊞ F₂) := by
      refine ⟨{ map_add := fun {_ Y f g} ↦ ?_ }, fun X ↦ ?_⟩
      · have h1 : (F₁ ⊞ F₂).map (f + g) ≫ π₁.app Y =
            ((F₁ ⊞ F₂).map f + (F₁ ⊞ F₂).map g) ≫ π₁.app Y := by
          rw [π₁.naturality (f + g), F₁.map_add, Preadditive.comp_add, Preadditive.add_comp,
            π₁.naturality f, π₁.naturality g]
        have h2 : (F₁ ⊞ F₂).map (f + g) ≫ π₂.app Y =
            ((F₁ ⊞ F₂).map f + (F₁ ⊞ F₂).map g) ≫ π₂.app Y := by
          rw [π₂.naturality (f + g), F₂.map_add, Preadditive.comp_add, Preadditive.add_comp,
            π₂.naturality f, π₂.naturality g]
        calc (F₁ ⊞ F₂).map (f + g)
            = (F₁ ⊞ F₂).map (f + g) ≫ (π₁.app Y ≫ ι₁.app Y + π₂.app Y ≫ ι₂.app Y) := by
              rw [htot Y, Category.comp_id]
          _ = ((F₁ ⊞ F₂).map f + (F₁ ⊞ F₂).map g) ≫
              (π₁.app Y ≫ ι₁.app Y + π₂.app Y ≫ ι₂.app Y) := by
              simp only [Preadditive.comp_add, ← Category.assoc, h1, h2]
          _ = (F₁ ⊞ F₂).map f + (F₁ ⊞ F₂).map g := by rw [htot Y, Category.comp_id]
      · refine Finite.of_injective (fun x ↦ (π₁.app X x, π₂.app X x)) fun x y hxy ↦ ?_
        let W := (F₁ ⊞ F₂).obj X
        have hx : (ι₁.app X).hom ((π₁.app X).hom x) + (ι₂.app X).hom ((π₂.app X).hom x) = x :=
          congrArg (fun φ : W ⟶ W ↦ φ.hom x) (htot X)
        have hy : (ι₁.app X).hom ((π₁.app X).hom y) + (ι₂.app X).hom ((π₂.app X).hom y) = y :=
          congrArg (fun φ : W ⟶ W ↦ φ.hom y) (htot X)
        rw [← hx, ← hy, (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2]
    exact (isAddFiniteFunctor M_fam).prop_of_iso
      (IsLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit _ _)
        ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)) hBiprod

instance instIsClosedUnderFiniteProductsAddFiniteFunctor :
    (isAddFiniteFunctor M_fam).IsClosedUnderFiniteProducts := .mk'
instance instHasFiniteBiproductsAddFunctorCat : HasFiniteBiproducts (AddFunctorCat M_fam) :=
  TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts

/-- Construct an object of `AddFunctorCat M_fam` from an additive functor with finite values. -/
@[expose] def AddFunctorCat.mkOf (F : AddSpan M_fam ⥤ AddCommGrpCat.{max w u}) [F.Additive]
    (hFin : ∀ X, Finite (F.obj X)) : AddFunctorCat M_fam := ⟨F, ⟨inferInstance, hFin⟩⟩

@[simp, grind =] theorem AddFunctorCat.mkOf_obj (F : AddSpan M_fam ⥤ AddCommGrpCat.{max w u})
    [F.Additive] (hFin : ∀ X, Finite (F.obj X)) : (AddFunctorCat.mkOf M_fam F hFin).1 = F := by rfl

variable {M_fam} in
/-- Two morphisms in `AddFunctorCat M_fam` are equal iff they agree at `basicGen M_fam`. -/
theorem AddFunctorCat.hom_ext_basicGen [Finite ι] {F G : AddFunctorCat M_fam} {η₁ η₂ : F ⟶ G}
    (h : η₁.hom.app (basicGen M_fam) = η₂.hom.app (basicGen M_fam)) : η₁ = η₂ := by
  cases nonempty_fintype ι
  ext X x
  have eval_eq : ∀ η : F ⟶ G, η.hom.app X x = ∑ i : ι, ∑ k : Fin (X.mult i),
      G.1.map (πBasic M_fam i ≫ ιCoord M_fam X i k)
        (η.hom.app (basicGen M_fam)
          (F.1.map (πCoord M_fam X i k ≫ ιBasic M_fam i) x)) := fun η ↦ by
    have hx : x = F.1.map (𝟙 X) x := by simp
    conv_lhs => rw [hx, id_eq_sum_through_basicGen M_fam X]
    rw [Functor.map_sum, addCommGrpCat_sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Functor.map_sum, addCommGrpCat_sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using
      congrArg (fun φ ↦ φ (F.1.map (πCoord M_fam X i k ≫ ιBasic M_fam i) x))
        (η.hom.naturality (πBasic M_fam i ≫ ιCoord M_fam X i k))
  rw [eval_eq η₁, eval_eq η₂, h]

instance instFiniteAddFunctorCatHom [Finite ι] (F G : AddFunctorCat M_fam) : Finite (F ⟶ G) :=
  Finite.of_injective (fun η : F ⟶ G ↦ ⇑(η.hom.app (basicGen M_fam))) fun _ _ h ↦
    AddFunctorCat.hom_ext_basicGen (AddCommGrpCat.hom_ext (AddMonoidHom.ext (congrFun h)))
instance instFiniteAddFunctorCatAut [Finite ι] (F : AddFunctorCat M_fam) : Finite (Aut F) :=
  Finite.of_injective (fun e : Aut F ↦ e.asIso.hom) fun _ _ h ↦ Aut.ext (Iso.ext h)

/-- Explicit `Fintype` witness on `Aut F` in `AddFunctorCat M_fam`. -/
@[instance_reducible] noncomputable def fintypeAddFunctorCatAut [Finite ι]
    (F : AddFunctorCat M_fam) : Fintype (Aut F) := Fintype.ofFinite (Aut F)

section MorphismCriteria
variable {M_fam}

/-- Monomorphisms in `AddFunctorCat M_fam` are characterized by pointwise injectivity. -/
theorem AddFunctorCat.mono_iff_injective_app {F G : AddFunctorCat M_fam} (η : F ⟶ G) :
    Mono η ↔ ∀ X : AddSpan M_fam, Function.Injective (η.hom.app X) := by
  have := ObjectProperty.preservesMonomorphisms_ι_of_isNormalEpiCategory (isAddFiniteFunctor M_fam)
  refine ⟨fun _ X ↦ ?_, fun h ↦ ?_⟩
  · have hM : Mono ((isAddFiniteFunctor M_fam).ι.map η) := inferInstance
    exact (AddCommGrpCat.mono_iff_injective (η.hom.app X)).mp
      (inferInstanceAs (Mono (((isAddFiniteFunctor M_fam).ι.map η).app X)))
  · have : ∀ X, Mono (η.hom.app X) := fun X ↦
      (AddCommGrpCat.mono_iff_injective (η.hom.app X)).mpr (h X)
    exact (isAddFiniteFunctor M_fam).ι.mono_of_mono_map (NatTrans.mono_of_mono_app η.hom)

/-- Epimorphisms in `AddFunctorCat M_fam` are characterized by pointwise surjectivity. -/
theorem AddFunctorCat.epi_iff_surjective_app {F G : AddFunctorCat M_fam} (η : F ⟶ G) :
    Epi η ↔ ∀ X : AddSpan M_fam, Function.Surjective (η.hom.app X) := by
  have := ObjectProperty.preservesEpimorphisms_ι_of_isNormalMonoCategory (isAddFiniteFunctor M_fam)
  refine ⟨fun _ X ↦ ?_, fun h ↦ ?_⟩
  · have hE : Epi ((isAddFiniteFunctor M_fam).ι.map η) := inferInstance
    exact (AddCommGrpCat.epi_iff_surjective (η.hom.app X)).mp
      (inferInstanceAs (Epi (((isAddFiniteFunctor M_fam).ι.map η).app X)))
  · have : ∀ X, Epi (η.hom.app X) := fun X ↦
      (AddCommGrpCat.epi_iff_surjective (η.hom.app X)).mpr (h X)
    exact (isAddFiniteFunctor M_fam).ι.epi_of_epi_map (NatTrans.epi_of_epi_app η.hom)

/-- Isomorphisms in `AddFunctorCat M_fam` are characterized by pointwise bijectivity. -/
theorem AddFunctorCat.isIso_iff_bijective_app {F G : AddFunctorCat M_fam} (η : F ⟶ G) :
    IsIso η ↔ ∀ X : AddSpan M_fam, Function.Bijective (η.hom.app X) := by
  rw [isIso_iff_mono_and_epi, AddFunctorCat.mono_iff_injective_app,
    AddFunctorCat.epi_iff_surjective_app]
  exact ⟨fun ⟨hm, he⟩ X ↦ ⟨hm X, he X⟩, fun h ↦ ⟨fun X ↦ (h X).1, fun X ↦ (h X).2⟩⟩
end MorphismCriteria
end AddFunctorCat

/-! ### 2. Subfunctor lattice, simple and semisimple functors, and socle -/

section SubfunctorAndSocle
variable {R : Type u} [Ring R] {κ : Type w} {M_fam : κ → ModuleCat.{u} R}

/-- An additive subfunctor `H` of `F : AddFunctorCat M_fam` assigns an additive subgroup
`H.obj X ≤ F.1.obj X` at each `X : AddSpan M_fam` closed under `F.1.map f`. -/
structure AddSubfunctor (F : AddFunctorCat M_fam) where
  /-- Pointwise additive subgroup at each `X : AddSpan M_fam`. -/
  obj : ∀ X : AddSpan M_fam, AddSubgroup (F.1.obj X)
  /-- Functorial invariance under morphisms of `AddSpan M_fam`. -/
  map_mem : ∀ {X Y : AddSpan M_fam} {x : F.1.obj X} (f : X ⟶ Y),
    x ∈ obj X → F.1.map f x ∈ obj Y

namespace AddSubfunctor

section Lattice
variable {F : AddFunctorCat M_fam}

theorem obj_injective : Function.Injective (obj : AddSubfunctor F → _) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by congr
@[ext] theorem ext {H₁ H₂ : AddSubfunctor F}
    (h : ∀ X (x : F.1.obj X), x ∈ H₁.obj X ↔ x ∈ H₂.obj X) : H₁ = H₂ :=
  obj_injective (funext fun X ↦ SetLike.ext (h X))

instance instPartialOrder : PartialOrder (AddSubfunctor F) := PartialOrder.lift obj obj_injective
theorem le_def {H₁ H₂ : AddSubfunctor F} : H₁ ≤ H₂ ↔ ∀ X, H₁.obj X ≤ H₂.obj X := Iff.rfl

instance instTop : Top (AddSubfunctor F) := ⟨⟨fun _ ↦ ⊤, fun _ _ ↦ trivial⟩⟩
instance instBot : Bot (AddSubfunctor F) :=
  ⟨⟨fun _ ↦ ⊥, fun {_ _ x} _ hx ↦ by
    change x ∈ (⊥ : AddSubgroup _) at hx; rw [AddSubgroup.mem_bot] at hx; simp [hx]⟩⟩
instance instInf : Min (AddSubfunctor F) :=
  ⟨fun H₁ H₂ ↦ ⟨fun X ↦ H₁.obj X ⊓ H₂.obj X, fun f hx ↦ ⟨H₁.map_mem f hx.1, H₂.map_mem f hx.2⟩⟩⟩
instance instSup : Max (AddSubfunctor F) :=
  ⟨fun H₁ H₂ ↦ ⟨fun X ↦ H₁.obj X ⊔ H₂.obj X, fun {X Y _} f hx ↦
    (sup_le (fun _ hy ↦ le_sup_left (a := H₁.obj Y) (H₁.map_mem f hy))
      (fun _ hz ↦ le_sup_right (b := H₂.obj Y) (H₂.map_mem f hz)) :
        H₁.obj X ⊔ H₂.obj X ≤ (H₁.obj Y ⊔ H₂.obj Y).comap (F.1.map f).hom) hx⟩⟩
instance instSupSet : SupSet (AddSubfunctor F) :=
  ⟨fun S ↦ ⟨fun X ↦ ⨆ H ∈ S, H.obj X, fun {X Y _} f hx ↦
    (iSup₂_le fun H hH _ hy ↦
      le_iSup₂ (f := fun (K : AddSubfunctor F) (_ : K ∈ S) ↦ K.obj Y) H hH (H.map_mem f hy) :
        (⨆ H ∈ S, H.obj X) ≤ (⨆ H ∈ S, H.obj Y).comap (F.1.map f).hom) hx⟩⟩
instance instInfSet : InfSet (AddSubfunctor F) :=
  ⟨fun S ↦ ⟨fun X ↦ ⨅ H ∈ S, H.obj X, fun f hx ↦
    AddSubgroup.mem_iInf.mpr fun H ↦ AddSubgroup.mem_iInf.mpr fun hH ↦ H.map_mem f
      (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hx H) hH)⟩⟩

@[simp, grind =] theorem top_obj (X : AddSpan M_fam) : (⊤ : AddSubfunctor F).obj X = ⊤ := by rfl
@[simp, grind =] theorem bot_obj (X : AddSpan M_fam) : (⊥ : AddSubfunctor F).obj X = ⊥ := by rfl
@[simp, grind =] theorem inf_obj (H₁ H₂ : AddSubfunctor F) (X : AddSpan M_fam) :
    (H₁ ⊓ H₂).obj X = H₁.obj X ⊓ H₂.obj X := by rfl
@[simp, grind =] theorem sup_obj (H₁ H₂ : AddSubfunctor F) (X : AddSpan M_fam) :
    (H₁ ⊔ H₂).obj X = H₁.obj X ⊔ H₂.obj X := by rfl
@[simp, grind =] theorem sSup_obj (S : Set (AddSubfunctor F)) (X : AddSpan M_fam) :
    (sSup S).obj X = ⨆ H ∈ S, H.obj X := by rfl
@[simp, grind =] theorem sInf_obj (S : Set (AddSubfunctor F)) (X : AddSpan M_fam) :
    (sInf S).obj X = ⨅ H ∈ S, H.obj X := by rfl

instance instCompleteLattice : CompleteLattice (AddSubfunctor F) :=
  obj_injective.completeLattice obj (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ funext fun _ ↦ by simp [iSup_apply])
    (fun _ ↦ funext fun _ ↦ by simp [iInf_apply]) rfl rfl

@[simp, grind =] theorem iSup_obj {α : Type*} (g : α → AddSubfunctor F) (X : AddSpan M_fam) :
    (⨆ a, g a).obj X = ⨆ a, (g a).obj X := by rw [iSup, sSup_obj, iSup_range]
@[simp, grind =] theorem iInf_obj {α : Type*} (g : α → AddSubfunctor F) (X : AddSpan M_fam) :
    (⨅ a, g a).obj X = ⨅ a, (g a).obj X := by rw [iInf, sInf_obj, iInf_range]

instance instIsModularLattice : IsModularLattice (AddSubfunctor F) where
  sup_inf_le_assoc_of_le {H₁} H₂ {H₃} h₁₃ X w hw := by
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hw.1
    have hb₃ : b ∈ H₃.obj X := by
      simpa using (H₃.obj X).add_mem ((H₃.obj X).neg_mem (h₁₃ X ha)) hw.2
    exact AddSubgroup.mem_sup.mpr ⟨a, ha, b, ⟨hb, hb₃⟩, rfl⟩

/-- A subfunctor is uniquely determined by its subgroup at `basicGen M_fam`. -/
theorem ext_basicGen [Finite κ] {H₁ H₂ : AddSubfunctor F}
    (h : H₁.obj (basicGen M_fam) = H₂.obj (basicGen M_fam)) : H₁ = H₂ := by
  cases nonempty_fintype κ
  have hle : ∀ (A B : AddSubfunctor F),
      A.obj (basicGen M_fam) ≤ B.obj (basicGen M_fam) → A ≤ B := fun A B hab X x hx ↦ by
    have hx' : x = ∑ i : κ, ∑ k : Fin (X.mult i), F.1.map (πBasic M_fam i ≫ ιCoord M_fam X i k)
        (F.1.map (πCoord M_fam X i k ≫ ιBasic M_fam i) x) := by
      calc x = F.1.map (𝟙 X) x := by simp
        _ = _ := by
          rw [id_eq_sum_through_basicGen M_fam X, Functor.map_sum, addCommGrpCat_sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Functor.map_sum, addCommGrpCat_sum_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Functor.map_comp, ConcreteCategory.comp_apply]
    rw [hx']; exact sum_mem fun i _ ↦ sum_mem fun k _ ↦
      B.map_mem _ (hab (A.map_mem (πCoord M_fam X i k ≫ ιBasic M_fam i) hx))
  exact le_antisymm (hle H₁ H₂ h.le) (hle H₂ H₁ h.ge)

instance instFinite [Finite κ] : Finite (AddSubfunctor F) :=
  Finite.of_injective (fun H : AddSubfunctor F ↦ (H.obj (basicGen M_fam)).carrier)
    fun _ _ h ↦ ext_basicGen (SetLike.ext' h)
instance instIsCompactlyGenerated [Finite κ] : IsCompactlyGenerated (AddSubfunctor F) :=
  have : WellFoundedGT (AddSubfunctor F) := Finite.to_wellFoundedGT
  IsCompactlyGenerated.of_wellFoundedGT

/-- Explicit `Fintype` witness on `AddSubfunctor F`. -/
@[instance_reducible] noncomputable def fintypeAddSubfunctor [Finite κ] (F : AddFunctorCat M_fam) :
    Fintype (AddSubfunctor F) := Fintype.ofFinite (AddSubfunctor F)
end Lattice

section FunctorAndQuotient
variable {F G Q : AddFunctorCat M_fam}

/-- Underlying additive functor of `H : AddSubfunctor F`. -/
@[expose] def toFunctorRaw (H : AddSubfunctor F) : AddSpan M_fam ⥤ AddCommGrpCat.{max w u} where
  obj X := AddCommGrpCat.of (H.obj X)
  map f := AddCommGrpCat.ofHom
    { toFun := fun x ↦ ⟨F.1.map f x.1, H.map_mem f x.2⟩,
      map_zero' := Subtype.ext (map_zero _),
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ Subtype.ext (by simp)
  map_comp _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ Subtype.ext (by simp)

instance instAdditiveToFunctorRaw (H : AddSubfunctor F) : (toFunctorRaw H).Additive where
  map_add {_ _ f g} := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ Subtype.ext <| by
    change (F.1.map (f + g)).hom x.1 = (F.1.map f).hom x.1 + (F.1.map g).hom x.1
    rw [F.1.map_add]; rfl

/-- Underlying object of `AddFunctorCat M_fam` associated to `H : AddSubfunctor F`. -/
@[expose] def toFunctor (H : AddSubfunctor F) : AddFunctorCat M_fam :=
  AddFunctorCat.mkOf M_fam (toFunctorRaw H) (fun _ ↦ Subtype.finite)

/-- Canonical monomorphism `H.toFunctor ⟶ F` of an additive subfunctor. -/
@[expose] def ι (H : AddSubfunctor F) : H.toFunctor ⟶ F :=
  ObjectProperty.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom (H.obj X).subtype,
      naturality := fun _ _ _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl }

@[simp, grind =] theorem ι_app_apply (H : AddSubfunctor F) (X : AddSpan M_fam) (x : H.obj X) :
    H.ι.hom.app X x = x.1 := by rfl
instance instMonoι (H : AddSubfunctor F) : Mono H.ι :=
  (AddFunctorCat.mono_iff_injective_app H.ι).mpr fun _ ↦ Subtype.val_injective

/-- Underlying quotient functor `X ↦ F(X) / H(X)`. -/
@[expose] def quotientRaw (H : AddSubfunctor F) : AddSpan M_fam ⥤ AddCommGrpCat.{max w u} where
  obj X := AddCommGrpCat.of (F.1.obj X ⧸ H.obj X)
  map {X Y} f := AddCommGrpCat.ofHom
    (QuotientAddGroup.map (H.obj X) (H.obj Y) (F.1.map f).hom fun _ hx ↦ H.map_mem f hx)
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun q ↦
    QuotientAddGroup.induction_on q fun _ ↦ by simp
  map_comp _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun q ↦
    QuotientAddGroup.induction_on q fun x ↦ by
      change QuotientAddGroup.mk ((F.1.map _).hom x) = QuotientAddGroup.mk _
      rw [F.1.map_comp]; rfl

instance instAdditiveQuotientRaw (H : AddSubfunctor F) : (quotientRaw H).Additive where
  map_add {_ _ f g} := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun q ↦
    QuotientAddGroup.induction_on q fun x ↦ by
      change QuotientAddGroup.mk ((F.1.map (f + g)).hom x) =
        QuotientAddGroup.mk ((F.1.map f).hom x) + QuotientAddGroup.mk ((F.1.map g).hom x)
      rw [F.1.map_add]; rfl

/-- Quotient functor `F / H : AddFunctorCat M_fam` associated to `H : AddSubfunctor F`. -/
@[expose] def quotient (H : AddSubfunctor F) : AddFunctorCat M_fam :=
  AddFunctorCat.mkOf M_fam (quotientRaw H) (fun X ↦ Finite.of_surjective
    (QuotientAddGroup.mk' (H.obj X)) (QuotientAddGroup.mk'_surjective (H.obj X)))

/-- Canonical epimorphism `F ⟶ H.quotient` onto the quotient functor. -/
@[expose] def π (H : AddSubfunctor F) : F ⟶ H.quotient :=
  ObjectProperty.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom (QuotientAddGroup.mk' (H.obj X)),
      naturality := fun _ _ _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl }

@[simp, grind =] theorem π_app_apply (H : AddSubfunctor F) (X : AddSpan M_fam) (x : F.1.obj X) :
    H.π.hom.app X x = (QuotientAddGroup.mk x : F.1.obj X ⧸ H.obj X) := by rfl
instance instEpiπ (H : AddSubfunctor F) : Epi H.π :=
  (AddFunctorCat.epi_iff_surjective_app H.π).mpr fun X ↦ QuotientAddGroup.mk'_surjective (H.obj X)

/-- Preimage of an additive subfunctor along a morphism in `AddFunctorCat M_fam`. -/
def comap (η : G ⟶ F) (H : AddSubfunctor F) : AddSubfunctor G where
  obj X := (H.obj X).comap (η.hom.app X).hom
  map_mem {X Y x} f hx := by
    change η.hom.app Y (G.1.map f x) ∈ H.obj Y
    rw [show η.hom.app Y (G.1.map f x) = F.1.map f (η.hom.app X x) from
      congrArg (fun φ ↦ φ x) (η.hom.naturality f)]
    exact H.map_mem f hx

@[simp, grind =] theorem mem_comap {η : G ⟶ F} {H : AddSubfunctor F} {X : AddSpan M_fam}
    {x : G.1.obj X} : x ∈ (comap η H).obj X ↔ η.hom.app X x ∈ H.obj X := Iff.rfl

/-- Direct image of an additive subfunctor along a morphism in `AddFunctorCat M_fam`. -/
def map (η : G ⟶ F) (K : AddSubfunctor G) : AddSubfunctor F where
  obj X := (K.obj X).map (η.hom.app X).hom
  map_mem {_ _ _} f := by
    rintro ⟨x, hx, rfl⟩
    exact ⟨G.1.map f x, K.map_mem f hx, congrArg (fun φ ↦ φ x) (η.hom.naturality f)⟩

@[simp, grind =] theorem mem_map {η : G ⟶ F} {K : AddSubfunctor G} {X : AddSpan M_fam}
    {y : F.1.obj X} : y ∈ (map η K).obj X ↔ ∃ x ∈ K.obj X, η.hom.app X x = y := Iff.rfl
@[simp] theorem map_id (H : AddSubfunctor F) : map (𝟙 F) H = H := by
  ext X x; simp only [mem_map]; exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
@[simp] theorem map_comp (η₁ : G ⟶ F) (η₂ : F ⟶ Q) (K : AddSubfunctor G) :
    map (η₁ ≫ η₂) K = map η₂ (map η₁ K) := by
  ext X z; simp only [mem_map]
  exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨η₁.hom.app X x, ⟨x, hx, rfl⟩, hxz⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hxz⟩ ↦ ⟨x, hx, hxz⟩⟩

theorem gc_map_comap (η : G ⟶ F) : GaloisConnection (map η) (comap η) :=
  fun _ _ ↦ ⟨fun h X _ hx ↦ h X ⟨_, hx, rfl⟩, fun h X _ ⟨_, hx, hy⟩ ↦ hy ▸ h X hx⟩

/-- Image subfunctor `range η` of a morphism `η : G ⟶ F`. -/
@[expose] def range (η : G ⟶ F) : AddSubfunctor F := map η ⊤
@[simp, grind =] theorem mem_range {η : G ⟶ F} {X : AddSpan M_fam} {y : F.1.obj X} :
    y ∈ (range η).obj X ↔ ∃ x : G.1.obj X, η.hom.app X x = y := by simp [range]

/-- Kernel subfunctor `ker η` of a morphism `η : G ⟶ F`. -/
@[expose] def ker (η : G ⟶ F) : AddSubfunctor G := comap η ⊥
@[simp, grind =] theorem mem_ker {η : G ⟶ F} {X : AddSpan M_fam} {x : G.1.obj X} :
    x ∈ (ker η).obj X ↔ η.hom.app X x = 0 := by simp [ker]

@[simp, grind =] theorem range_ι (H : AddSubfunctor F) : range H.ι = H := by
  ext X x; simp only [mem_range]; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
@[simp, grind =] theorem ker_π (H : AddSubfunctor F) : ker H.π = H := by
  ext X x; exact QuotientAddGroup.eq_zero_iff x

@[simp] theorem ι_comp_π (H : AddSubfunctor F) : H.ι ≫ H.π = 0 := by
  ext X x; exact (QuotientAddGroup.eq_zero_iff x.1).mpr x.2

@[simp] theorem range_eq_top_iff (η : G ⟶ F) : range η = ⊤ ↔ Epi η := by
  rw [AddFunctorCat.epi_iff_surjective_app]
  refine ⟨fun h X y ↦ ?_, fun h ↦ ?_⟩
  · have hy : y ∈ (range η).obj X := by rw [h]; trivial
    exact mem_range.mp hy
  · ext X y; simp [h X y]

@[simp] theorem ker_eq_bot_iff (η : G ⟶ F) : ker η = ⊥ ↔ Mono η := by
  rw [AddFunctorCat.mono_iff_injective_app]
  refine ⟨fun h X x₁ x₂ hx ↦ ?_, fun h ↦ ?_⟩
  · have h0 : x₁ - x₂ ∈ (ker η).obj X := by rw [mem_ker, map_sub, hx, sub_self]
    rw [h, bot_obj, AddSubgroup.mem_bot, sub_eq_zero] at h0; exact h0
  · ext X x; simp only [mem_ker, bot_obj, AddSubgroup.mem_bot]
    exact ⟨fun hx ↦ h X (hx.trans (map_zero _).symm), fun hx ↦ hx ▸ map_zero _⟩

/-- Factor a morphism `η : G ⟶ F` with `range η ≤ H` through `H.toFunctor`. -/
@[expose] def lift (H : AddSubfunctor F) (η : G ⟶ F) (h : range η ≤ H) : G ⟶ H.toFunctor :=
  ObjectProperty.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom
        { toFun := fun x ↦ ⟨η.hom.app X x, h X (mem_range.mpr ⟨x, rfl⟩)⟩,
          map_zero' := Subtype.ext (map_zero _),
          map_add' := fun x y ↦ Subtype.ext (map_add _ x y) },
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
        Subtype.ext (congrArg (fun φ ↦ φ x) (η.hom.naturality f)) }

@[simp, grind =] theorem lift_ι (H : AddSubfunctor F) (η : G ⟶ F) (h : range η ≤ H) :
    H.lift η h ≫ H.ι = η := by ext X x; rfl

@[simp, grind =] theorem lift_app_coe (H : AddSubfunctor F) (η : G ⟶ F) (h : range η ≤ H)
    (X : AddSpan M_fam) (x : G.1.obj X) : ((H.lift η h).hom.app X x).1 = η.hom.app X x := by rfl

/-- Isomorphism `G ≅ (range η).toFunctor` induced by a monomorphism `η : G ⟶ F`. -/
noncomputable def rangeIsoOfMono (η : G ⟶ F) [hM : Mono η] : G ≅ (range η).toFunctor := by
  let u := (range η).lift η le_rfl
  have hu : u ≫ (range η).ι = η := (range η).lift_ι η le_rfl
  have : Mono u := @mono_of_mono _ _ _ _ _ u (range η).ι (hu.symm ▸ hM)
  have : Epi u := (AddFunctorCat.epi_iff_surjective_app u).mpr fun X y ↦ by
    rcases y with ⟨val, hy⟩
    obtain ⟨z, hz⟩ := mem_range.mp hy
    exact ⟨z, Subtype.ext hz⟩
  have := isIso_of_mono_of_epi u; exact asIso u

@[simp] theorem rangeIsoOfMono_hom_ι (η : G ⟶ F) [Mono η] :
    (rangeIsoOfMono η).hom ≫ (range η).ι = η := (range η).lift_ι η le_rfl

/-- Factor a morphism `η : F ⟶ Q` with `H ≤ ker η` through `H.quotient`. -/
@[expose] def desc (H : AddSubfunctor F) (η : F ⟶ Q) (h : H ≤ ker η) : H.quotient ⟶ Q :=
  ObjectProperty.homMk
    { app := fun X ↦ AddCommGrpCat.ofHom
        (QuotientAddGroup.lift (H.obj X) (η.hom.app X).hom fun _ hx ↦ mem_ker.mp (h X hx)),
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun q ↦
        QuotientAddGroup.induction_on q fun x ↦ congrArg (fun φ ↦ φ x) (η.hom.naturality f) }

@[simp, grind =] theorem π_desc (H : AddSubfunctor F) (η : F ⟶ Q) (h : H ≤ ker η) :
    H.π ≫ H.desc η h = η := by ext X x; rfl

/-- First isomorphism theorem for an epimorphism `η : F ⟶ Q`: `(ker η).quotient ≅ Q`. -/
noncomputable def quotientKerIsoOfEpi (η : F ⟶ Q) [Epi η] : (ker η).quotient ≅ Q := by
  let d := (ker η).desc η le_rfl
  have hd_mono : Mono d := by
    rw [← ker_eq_bot_iff]; ext X q
    obtain ⟨x, rfl⟩ := (AddFunctorCat.epi_iff_surjective_app (ker η).π).mp inferInstance X q
    rw [mem_ker, bot_obj, AddSubgroup.mem_bot, ← AddFunctorCat.hom_comp_app_apply, π_desc,
      ← mem_ker, π_app_apply]
    exact (QuotientAddGroup.eq_zero_iff x).symm
  have hd_epi : Epi d := @epi_of_epi _ _ _ _ _ (ker η).π d (by rw [π_desc]; infer_instance)
  have := isIso_of_mono_of_epi d; exact asIso d

/-- Order isomorphism `AddSubfunctor H.toFunctor ≃o Set.Iic H`. -/
def subfunctorOrderIso (H : AddSubfunctor F) : AddSubfunctor H.toFunctor ≃o Set.Iic H where
  toFun K := ⟨map H.ι K, (gc_map_comap H.ι).monotone_l le_top |>.trans H.range_ι.le⟩
  invFun L := comap H.ι L.1
  left_inv K := by
    ext X x; simp only [mem_comap, mem_map]
    exact ⟨fun ⟨_, hy, hyeq⟩ ↦ Subtype.ext hyeq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv L := Subtype.ext <| by
    ext X x; simp only [mem_map, mem_comap]
    exact ⟨fun ⟨_, hy, hyeq⟩ ↦ hyeq ▸ hy, fun hx ↦ ⟨⟨x, L.2 X hx⟩, hx, rfl⟩⟩
  map_rel_iff' := ⟨fun h X x hx ↦ by
      obtain ⟨_, hy, hyeq⟩ := h X ⟨x, hx, rfl⟩; exact Subtype.ext hyeq ▸ hy,
    fun h ↦ (gc_map_comap H.ι).monotone_l h⟩

/-- Order isomorphism `AddSubfunctor H.quotient ≃o Set.Ici H` (lattice correspondence). -/
def quotientOrderIso (H : AddSubfunctor F) : AddSubfunctor H.quotient ≃o Set.Ici H where
  toFun K := ⟨comap H.π K, fun X x hx ↦ by
    change (QuotientAddGroup.mk x : F.1.obj X ⧸ H.obj X) ∈ K.obj X
    rw [(QuotientAddGroup.eq_zero_iff x).mpr hx]; exact (K.obj X).zero_mem⟩
  invFun L := map H.π L.1
  left_inv K := by
    ext X q; simp only [mem_map, mem_comap]
    obtain ⟨x, rfl⟩ := (AddFunctorCat.epi_iff_surjective_app H.π).mp inferInstance X q
    exact ⟨fun ⟨_, hy, hyeq⟩ ↦ hyeq ▸ hy, fun hq ↦ ⟨x, hq, rfl⟩⟩
  right_inv L := Subtype.ext <| by
    ext X x; simp only [mem_comap, mem_map]
    refine ⟨fun ⟨y, hy, hyeq⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hdiff : x - y ∈ H.obj X := QuotientAddGroup.eq_iff_sub_mem.mp hyeq.symm
    simpa using (L.1.obj X).add_mem (L.2 X hdiff) hy
  map_rel_iff' := ⟨fun h X q hq ↦ by
      obtain ⟨x, rfl⟩ := (AddFunctorCat.epi_iff_surjective_app H.π).mp inferInstance X q
      exact h X hq,
    fun h ↦ (gc_map_comap H.π).monotone_u h⟩

/-- Order isomorphism `AddSubfunctor F ≃o Subobject F` identifying additive subfunctors with
categorical subobjects in `AddFunctorCat M_fam`. -/
noncomputable def subobjectOrderIso (F : AddFunctorCat M_fam) :
    AddSubfunctor F ≃o Subobject F where
  toFun H := Subobject.mk H.ι
  invFun S := range S.arrow
  left_inv H := by
    have harrow : (Subobject.mk H.ι).arrow = (Subobject.underlyingIso H.ι).hom ≫ H.ι := by simp
    dsimp only
    rw [harrow, range, map_comp, show map (Subobject.underlyingIso H.ι).hom ⊤ = ⊤ from
      (range_eq_top_iff _).mpr inferInstance, ← range, H.range_ι]
  right_inv S :=
    (Subobject.mk_eq_mk_of_comm (range S.arrow).ι S.arrow (rangeIsoOfMono S.arrow).symm
      (by rw [Iso.symm_hom, Iso.inv_comp_eq, rangeIsoOfMono_hom_ι])).trans (Subobject.mk_arrow S)
  map_rel_iff' {H₁ H₂} := by
    refine ⟨fun hle X x hx ↦ ?_, fun hle ↦
      Subobject.mk_le_mk_of_comm (H₂.lift H₁.ι (by rw [H₁.range_ι]; exact hle)) (H₂.lift_ι _ _)⟩
    have h : x ∈ (range (Subobject.ofMkLEMk H₁.ι H₂.ι hle ≫ H₂.ι)).obj X := by
      rw [Subobject.ofMkLEMk_comp hle, H₁.range_ι]; exact hx
    obtain ⟨z, rfl⟩ := mem_range.mp h
    exact ((Subobject.ofMkLEMk H₁.ι H₂.ι hle).hom.app X z).2

/-- Order isomorphism `AddSubfunctor F ≃o AddSubfunctor G` induced by `e : F ≅ G`. -/
def mapOrderIso (e : F ≅ G) : AddSubfunctor F ≃o AddSubfunctor G where
  toFun := map e.hom
  invFun := map e.inv
  left_inv H := by rw [← map_comp, e.hom_inv_id, map_id]
  right_inv H := by rw [← map_comp, e.inv_hom_id, map_id]
  map_rel_iff' {H₁ H₂} := ⟨fun h ↦ by
      have h' : map e.inv (map e.hom H₁) ≤ map e.inv (map e.hom H₂) :=
        (gc_map_comap e.inv).monotone_l h
      rwa [← map_comp, ← map_comp, e.hom_inv_id, map_id, map_id] at h',
    fun h ↦ (gc_map_comap e.hom).monotone_l h⟩

end FunctorAndQuotient
end AddSubfunctor

/-- Quotient functor alias `AddFunctorCat.quotient F H := H.quotient`. -/
abbrev AddFunctorCat.quotient (F : AddFunctorCat M_fam) (H : AddSubfunctor F) :
    AddFunctorCat M_fam := H.quotient

/-- Alias for `CategoryTheory.Simple F` in `AddFunctorCat M_fam`. -/
abbrev IsSimpleFunctor (F : AddFunctorCat M_fam) : Prop := Simple F

theorem simple_iff_isSimpleOrder_addSubfunctor (F : AddFunctorCat M_fam) :
    Simple F ↔ IsSimpleOrder (AddSubfunctor F) := by
  rw [simple_iff_subobject_isSimpleOrder]
  exact (AddSubfunctor.subobjectOrderIso F).isSimpleOrder_iff.symm

theorem AddSubfunctor.isAtom_iff_simple_toFunctor {F : AddFunctorCat M_fam}
    (H : AddSubfunctor F) : IsAtom H ↔ Simple H.toFunctor := by
  rw [← (AddSubfunctor.subobjectOrderIso F).isAtom_iff H, ← subobject_simple_iff_isAtom]
  exact Simple.iff_of_iso (Subobject.underlyingIso H.ι)

theorem AddSubfunctor.isCoatom_iff_simple_quotient {F : AddFunctorCat M_fam}
    (H : AddSubfunctor F) : IsCoatom H ↔ Simple H.quotient := by
  rw [simple_iff_isSimpleOrder_addSubfunctor, isSimpleOrder_iff_isCoatom_bot,
    ← H.quotientOrderIso.isCoatom_iff ⊥]
  have hbot : H.quotientOrderIso ⊥ = (⟨H, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici H) :=
    Subtype.ext H.ker_π
  rw [hbot]
  exact ⟨fun h ↦ ⟨Subtype.coe_ne_coe.mp h.1, fun b hb ↦ Subtype.ext (h.2 b.1 hb)⟩,
    fun h ↦ ⟨Subtype.coe_ne_coe.mpr h.1, fun B hB ↦
      congrArg Subtype.val (h.2 ⟨B, Set.mem_Ici.mpr (le_of_lt hB)⟩ hB)⟩⟩

/-- Schur's lemma on `AddFunctorCat M_fam`: `End S` of a simple functor `S` is a division ring. -/
@[instance_reducible] noncomputable def simpleEndDivisionRing (S : AddFunctorCat M_fam)
    [Simple S] : DivisionRing (End S) :=
  DivisionRing.ofIsUnitOrEqZero fun φ ↦ by
    by_cases h0 : φ = 0; · exact Or.inr h0
    have hφ : φ.asHom ≠ 0 := fun h ↦ h0 (End.ext h)
    have : Epi φ.asHom := epi_of_ne_zero_to_simple hφ
    have : IsIso φ.asHom := isIso_of_epi_of_ne_zero hφ
    exact Or.inl ⟨⟨φ, End.of (inv φ.asHom), End.ext (IsIso.inv_hom_id φ.asHom),
      End.ext (IsIso.hom_inv_id φ.asHom)⟩, rfl⟩

/-- **Schur–Wedderburn theorem for simple functors**: the endomorphism ring `End S` of any simple
functor `S : AddFunctorCat M_fam` (for `[Finite κ]`) is a finite commutative field. -/
@[instance_reducible] noncomputable def simpleEndField [Finite κ] (S : AddFunctorCat M_fam)
    [Simple S] : Field (End S) :=
  @littleWedderburn (End S) (simpleEndDivisionRing S)
    (Finite.of_injective End.asHom fun _ _ h ↦ End.ext h)

theorem isField_end_of_simple [Finite κ] (S : AddFunctorCat M_fam) [Simple S] :
    IsField (End S) := @Field.toIsField (End S) (simpleEndField S)

/-- The **socle** `socle F : AddSubfunctor F`, defined as the supremum of all simple subfunctors of
`F`. -/
def socle (F : AddFunctorCat M_fam) : AddSubfunctor F :=
  sSup {S : AddSubfunctor F | Simple S.toFunctor}
theorem socle_def (F : AddFunctorCat M_fam) :
    socle F = sSup {S : AddSubfunctor F | Simple S.toFunctor} := by rfl
theorem socle_eq_sSup_atoms (F : AddFunctorCat M_fam) :
    socle F = sSup {S : AddSubfunctor F | IsAtom S} := by
  simp_rw [socle_def, AddSubfunctor.isAtom_iff_simple_toFunctor]

/-- A functor `F : AddFunctorCat M_fam` is **semisimple** if `socle F = ⊤`. -/
def IsSemisimpleFunctor (F : AddFunctorCat M_fam) : Prop := socle F = ⊤
theorem isSemisimpleFunctor_def (F : AddFunctorCat M_fam) :
    IsSemisimpleFunctor F ↔ socle F = ⊤ := Iff.rfl

theorem isSemisimpleFunctor_iff_complementedLattice [Finite κ] (F : AddFunctorCat M_fam) :
    IsSemisimpleFunctor F ↔ ComplementedLattice (AddSubfunctor F) := by
  rw [isSemisimpleFunctor_def, socle_eq_sSup_atoms]
  refine ⟨complementedLattice_of_sSup_atoms_eq_top, fun _ ↦ ?_⟩
  have := isAtomistic_of_complementedLattice (α := AddSubfunctor F)
  obtain ⟨s, hsEq, hsA⟩ := eq_sSup_atoms (⊤ : AddSubfunctor F)
  exact eq_top_iff.mpr (hsEq.le.trans (sSup_le fun a ha ↦ le_sSup (hsA a ha)))

theorem IsSemisimpleFunctor.of_iso {F G : AddFunctorCat M_fam} (hF : IsSemisimpleFunctor F)
    (e : F ≅ G) : IsSemisimpleFunctor G := by
  rw [isSemisimpleFunctor_def, socle_eq_sSup_atoms] at hF ⊢
  let φ := AddSubfunctor.mapOrderIso e
  rw [eq_top_iff, ← φ.map_top, ← hF, φ.map_sSup]
  exact iSup₂_le fun A hA ↦ le_sSup ((φ.isAtom_iff A).mpr hA)

theorem IsSemisimpleFunctor.toFunctor [Finite κ] {F : AddFunctorCat M_fam}
    (hF : IsSemisimpleFunctor F) (H : AddSubfunctor F) : IsSemisimpleFunctor H.toFunctor := by
  rw [isSemisimpleFunctor_iff_complementedLattice] at hF ⊢
  refine ⟨fun K ↦ ?_⟩
  let e := H.subfunctorOrderIso
  let K' := (e K).1; have hK' : K' ≤ H := (e K).2
  obtain ⟨C, hC⟩ := exists_isCompl K'
  let L := e.symm (⟨C ⊓ H, Set.mem_Iic.mpr inf_le_right⟩ : Set.Iic H)
  have hL : (e L).1 = C ⊓ H := congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨L, fun A hAK hAL ↦ ?_, fun A hKA hLA ↦ ?_⟩
  · have h1 : (e A).1 ≤ K' := e.monotone hAK
    have hAL' : (e A).1 ≤ (e L).1 := e.monotone hAL
    rw [hL] at hAL'
    exact e.le_iff_le.mp (Subtype.mk_le_mk.mpr ((hC.1 h1 (hAL'.trans inf_le_left)).trans bot_le))
  · have h1 : K' ≤ (e A).1 := e.monotone hKA
    have h2 : (e L).1 ≤ (e A).1 := e.monotone hLA
    rw [hL] at h2
    have hm : (K' ⊔ C) ⊓ H ≤ K' ⊔ (C ⊓ H) := IsModularLattice.sup_inf_le_assoc_of_le C hK'
    have hsup : H ≤ K' ⊔ (C ⊓ H) := by simpa [hC.codisjoint.eq_top] using hm
    exact e.le_iff_le.mp (Subtype.mk_le_mk.mpr ((e ⊤).2.trans (hsup.trans (sup_le h1 h2))))

theorem IsSemisimpleFunctor.quotient [Finite κ] {F : AddFunctorCat M_fam}
    (hF : IsSemisimpleFunctor F) (H : AddSubfunctor F) : IsSemisimpleFunctor H.quotient := by
  rw [isSemisimpleFunctor_iff_complementedLattice] at hF ⊢
  refine ⟨fun K ↦ ?_⟩
  let e := H.quotientOrderIso
  let K' := (e K).1; have hHK' : H ≤ K' := (e K).2
  obtain ⟨C, hC⟩ := exists_isCompl K'
  let L := e.symm (⟨C ⊔ H, Set.mem_Ici.mpr le_sup_right⟩ : Set.Ici H)
  have hL : (e L).1 = C ⊔ H := congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨L, fun A hAK hAL ↦ ?_, fun A hKA hLA ↦ ?_⟩
  · have h1 : (e A).1 ≤ K' := e.monotone hAK
    have h2 : (e A).1 ≤ (e L).1 := e.monotone hAL
    rw [hL] at h2
    have hm : (H ⊔ C) ⊓ K' ≤ H ⊔ (C ⊓ K') := IsModularLattice.sup_inf_le_assoc_of_le C hHK'
    rw [inf_comm C K', hC.disjoint.eq_bot, sup_bot_eq, sup_comm H C, inf_comm] at hm
    exact e.le_iff_le.mp (Subtype.mk_le_mk.mpr ((le_inf h1 h2).trans (hm.trans H.ker_π.symm.le)))
  · have h1 : K' ≤ (e A).1 := e.monotone hKA
    have h2 : (e L).1 ≤ (e A).1 := e.monotone hLA
    rw [hL] at h2
    have htop : (e ⊤).1 ≤ K' ⊔ (C ⊔ H) := by simp [← sup_assoc, hC.codisjoint.eq_top]
    exact e.le_iff_le.mp (Subtype.mk_le_mk.mpr (htop.trans (sup_le h1 h2)))

/-- `(socle F).toFunctor` is always semisimple. -/
theorem isSemisimpleFunctor_socle (F : AddFunctorCat M_fam) :
    IsSemisimpleFunctor (socle F).toFunctor := by
  rw [isSemisimpleFunctor_def, socle_eq_sSup_atoms (socle F).toFunctor, eq_top_iff]
  let e := (socle F).subfunctorOrderIso
  rw [← e.le_iff_le, Subtype.mk_le_mk]
  change AddSubfunctor.map (socle F).ι ⊤ ≤
    AddSubfunctor.map (socle F).ι (sSup {B | IsAtom B})
  rw [← AddSubfunctor.range, (socle F).range_ι,
    (AddSubfunctor.gc_map_comap (socle F).ι).l_sSup]
  conv_lhs => rw [socle_eq_sSup_atoms F]
  refine sSup_le fun A hA ↦ ?_
  have hAsoc : A ≤ socle F := by rw [socle_eq_sSup_atoms]; exact le_sSup hA
  let A' := e.symm ⟨A, Set.mem_Iic.mpr hAsoc⟩
  have hAtomA' : IsAtom A' := by
    rw [← e.isAtom_iff A', OrderIso.apply_symm_apply]
    exact ⟨Subtype.coe_ne_coe.mp hA.1, fun b hb ↦ Subtype.ext (hA.2 b.1 hb)⟩
  have hmap : AddSubfunctor.map (socle F).ι A' = A :=
    congrArg Subtype.val (e.apply_symm_apply ⟨A, Set.mem_Iic.mpr hAsoc⟩)
  rw [← hmap]
  exact le_iSup₂_of_le A' hAtomA' le_rfl

/-- Every semisimple subfunctor `G` of `F` is contained in `socle F` (`G ≤ socle F`). -/
theorem le_socle_of_isSemisimpleFunctor {F : AddFunctorCat M_fam} {G : AddSubfunctor F}
    (hG : IsSemisimpleFunctor G.toFunctor) : G ≤ socle F := by
  have htop : sSup {A : AddSubfunctor G.toFunctor | IsAtom A} = ⊤ := by
    rwa [isSemisimpleFunctor_def, socle_eq_sSup_atoms] at hG
  rw [← G.range_ι, AddSubfunctor.range, ← htop, (AddSubfunctor.gc_map_comap G.ι).l_sSup,
    socle_eq_sSup_atoms]
  refine iSup₂_le fun A hA ↦ le_sSup ?_
  have hAtomIic : IsAtom (G.subfunctorOrderIso A) := (G.subfunctorOrderIso.isAtom_iff A).mpr hA
  exact ⟨Subtype.coe_ne_coe.mpr hAtomIic.1, fun B hB ↦
    congrArg Subtype.val
      (hAtomIic.2 ⟨B, Set.mem_Iic.mpr (hB.le.trans (G.subfunctorOrderIso A).2)⟩ hB)⟩

/-- Direct-sum decomposition of `F` from an independent finite family of subfunctors spanning
`⊤`. -/
noncomputable def biproductIsoOfiSupIndep {F : AddFunctorCat M_fam} {m : ℕ}
    (H : Fin m → AddSubfunctor F) (hInd : iSupIndep H) (hSup : ⨆ j, H j = ⊤) :
    (⨁ fun j ↦ (H j).toFunctor) ≅ F := by
  let P := fun j ↦ (H j).toFunctor
  let u : ⨁ P ⟶ F := biproduct.desc fun j ↦ (H j).ι
  have huEpi : Epi u := by
    rw [← AddSubfunctor.range_eq_top_iff, eq_top_iff, ← hSup]; refine iSup_le fun j ↦ ?_
    have hj : (H j).ι = biproduct.ι P j ≫ u :=
      (biproduct.ι_desc (fun k ↦ (H k).ι) j).symm
    conv_lhs => rw [← (H j).range_ι, hj]
    exact fun X _ ⟨z, hz⟩ ↦ ⟨(biproduct.ι P j).hom.app X z, hz⟩
  have huMono : Mono u := by
    rw [← AddSubfunctor.ker_eq_bot_iff, eq_bot_iff]; intro X x hx; rw [AddSubfunctor.mem_ker] at hx
    have htot : x = ∑ j, (biproduct.ι P j).hom.app X ((biproduct.π P j).hom.app X x) := by
      have ht := congrArg (fun η : ⨁ P ⟶ ⨁ P ↦ η.hom.app X x) (biproduct.total (f := P)).symm
      rw [hom_sum_app_apply] at ht; exact ht
    let y : ∀ j, (P j).1.obj X := fun j ↦ (biproduct.π P j).hom.app X x
    have hsum0 : ∑ j, (y j : (H j).obj X).1 = 0 := by
      have hu_x := congrArg (u.hom.app X) htot; rw [hx, map_sum] at hu_x
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hu_x.symm
      exact (congrArg (fun η : P j ⟶ F ↦ η.hom.app X (y j))
        (biproduct.ι_desc (fun k ↦ (H k).ι) j)).symm
    have hcoord0 : ∀ i, y i = 0 := fun i ↦ by
      classical
      have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ (y j : (H j).obj X).1)
        (Finset.mem_univ i)
      rw [hsum0] at hadd
      have hy_neg : (y i : (H i).obj X).1 = - ∑ j ∈ Finset.univ.erase i, (y j : (H j).obj X).1 :=
        eq_neg_of_add_eq_zero_left hadd
      have hmem : (y i : (H i).obj X).1 ∈ (⨆ j ≠ i, H j).obj X := by
        rw [hy_neg]; exact neg_mem (sum_mem fun j hj ↦
          (le_iSup₂ (f := fun k (_ : k ≠ i) ↦ H k) j (Finset.ne_of_mem_erase hj)) X
            (y j : (H j).obj X).2)
      exact Subtype.ext (AddSubgroup.mem_bot.mp ((hInd i).le_bot X ⟨(y i : (H i).obj X).2, hmem⟩))
    rw [htot, Finset.sum_eq_zero fun j _ ↦ by
      change (biproduct.ι P j).hom.app X (y j) = 0; rw [hcoord0 j, map_zero]]
    exact AddSubgroup.mem_bot.mpr rfl
  have := isIso_of_mono_of_epi u; exact asIso u

/-- Any semisimple subfunctor `G` of `F` splits off as a direct summand of `(socle F).toFunctor`. -/
theorem exists_biprod_iso_socle_of_isSemisimpleFunctor [Finite κ] {F : AddFunctorCat M_fam}
    {G : AddSubfunctor F} (hG : IsSemisimpleFunctor G.toFunctor) :
    ∃ C : AddSubfunctor (socle F).toFunctor,
      Nonempty (G.toFunctor ⊞ C.toFunctor ≅ (socle F).toFunctor) := by
  have hle : G ≤ socle F := le_socle_of_isSemisimpleFunctor hG
  let G' : AddSubfunctor (socle F).toFunctor :=
    (socle F).subfunctorOrderIso.symm ⟨G, Set.mem_Iic.mpr hle⟩
  have hG'map : AddSubfunctor.map (socle F).ι G' = G :=
    congrArg Subtype.val ((socle F).subfunctorOrderIso.apply_symm_apply ⟨G, Set.mem_Iic.mpr hle⟩)
  have : ComplementedLattice (AddSubfunctor (socle F).toFunctor) :=
    (isSemisimpleFunctor_iff_complementedLattice _).mp (isSemisimpleFunctor_socle F)
  obtain ⟨C, hC⟩ := exists_isCompl G'
  let H : Fin 2 → AddSubfunctor (socle F).toFunctor := ![G', C]
  have hInd : iSupIndep H := fun i ↦ by
    fin_cases i
    · refine hC.disjoint.mono_right (iSup₂_le fun j hj ↦ ?_)
      fin_cases j
      · exact absurd rfl hj
      · exact le_rfl
    · refine hC.disjoint.symm.mono_right (iSup₂_le fun j hj ↦ ?_)
      fin_cases j
      · exact le_rfl
      · exact absurd rfl hj
  have hSup : ⨆ j, H j = ⊤ :=
    eq_top_iff.mpr (hC.codisjoint.eq_top.ge.trans (sup_le (le_iSup H 0) (le_iSup H 1)))
  let P : Fin 2 → AddFunctorCat M_fam := fun j ↦ (H j).toFunctor
  let bic : BinaryBicone G'.toFunctor C.toFunctor :=
    { pt := ⨁ P, fst := biproduct.π P 0, snd := biproduct.π P 1
      inl := biproduct.ι P 0, inr := biproduct.ι P 1
      inl_fst := biproduct.ι_π_self P 0
      inl_snd := biproduct.ι_π_ne P (by decide)
      inr_fst := biproduct.ι_π_ne P (by decide)
      inr_snd := biproduct.ι_π_self P 1 }
  have hbilim : bic.IsBilimit := isBinaryBilimitOfTotal bic
    ((Fin.sum_univ_two fun j ↦ biproduct.π P j ≫ biproduct.ι P j).symm.trans biproduct.total)
  let isoBiprod : G'.toFunctor ⊞ C.toFunctor ≅ ⨁ P :=
    (biprod.uniqueUpToIso _ _ hbilim).symm
  have hRange : AddSubfunctor.range (G'.ι ≫ (socle F).ι) = G := by
    rw [AddSubfunctor.range, AddSubfunctor.map_comp, ← AddSubfunctor.range, G'.range_ι, hG'map]
  let isoG'G : G'.toFunctor ≅ G.toFunctor :=
    AddSubfunctor.rangeIsoOfMono (G'.ι ≫ (socle F).ι) ≪≫
      eqToIso (congrArg AddSubfunctor.toFunctor hRange)
  exact ⟨C, ⟨biprod.mapIso isoG'G.symm (Iso.refl C.toFunctor) ≪≫ isoBiprod ≪≫
    biproductIsoOfiSupIndep H hInd hSup⟩⟩

/-- Characterization of semisimple functors as finite biproducts of simple functors. -/
theorem isSemisimpleFunctor_iff_exists_biproduct_simple [Finite κ] (F : AddFunctorCat M_fam) :
    IsSemisimpleFunctor F ↔
      ∃ (m : ℕ) (S : Fin m → AddFunctorCat M_fam), (∀ j, Simple (S j)) ∧ Nonempty (F ≅ ⨁ S) := by
  classical refine ⟨fun hSS ↦ ?_, fun ⟨m, S, hS, ⟨e⟩⟩ ↦ ?_⟩
  · have hAtoms : sSup {A : AddSubfunctor F | IsAtom A} = ⊤ := by
      rwa [isSemisimpleFunctor_def, socle_eq_sSup_atoms] at hSS
    obtain ⟨s, hsInd, hsSup, hsAtom⟩ := exists_sSupIndep_of_sSup_atoms_eq_top hAtoms
    let fs : Fintype s := Fintype.ofFinite s
    let es : Fin (@Fintype.card s fs) ≃ s := (@Fintype.equivFin s fs).symm
    let H : Fin (@Fintype.card s fs) → AddSubfunctor F := fun j ↦ (es j).1
    have hHInd : iSupIndep H := fun i ↦ (hsInd (es i).2).mono_right (iSup₂_le fun j hj ↦
      le_sSup (Set.mem_sdiff_singleton.mpr ⟨(es j).2, fun h ↦ hj (es.injective (Subtype.ext h))⟩))
    have hHSup : ⨆ j, H j = ⊤ := by
      rw [← hsSup]; exact le_antisymm (iSup_le fun j ↦ le_sSup (es j).2)
        (sSup_le fun a ha ↦ le_iSup_of_le (es.symm ⟨a, ha⟩) (by simp [H]))
    exact ⟨_, fun j ↦ (H j).toFunctor,
      fun j ↦ (H j).isAtom_iff_simple_toFunctor.mp (hsAtom (es j).2),
      ⟨(biproductIsoOfiSupIndep H hHInd hHSup).symm⟩⟩
  · refine IsSemisimpleFunctor.of_iso ?_ e.symm
    rw [isSemisimpleFunctor_def, eq_top_iff]; intro X x _
    have htot : x = ∑ j : Fin m, (biproduct.ι S j).hom.app X ((biproduct.π S j).hom.app X x) := by
      have ht := congrArg (fun η : ⨁ S ⟶ ⨁ S ↦ η.hom.app X x) (biproduct.total (f := S)).symm
      rw [hom_sum_app_apply] at ht; exact ht
    rw [htot]; refine sum_mem fun j _ ↦ ?_; have := hS j
    have hSimple : Simple (AddSubfunctor.range (biproduct.ι S j)).toFunctor :=
      Simple.of_iso (AddSubfunctor.rangeIsoOfMono (biproduct.ι S j)).symm
    have hle : AddSubfunctor.range (biproduct.ι S j) ≤ socle (⨁ S) :=
      le_sSup (s := {K : AddSubfunctor (⨁ S) | Simple K.toFunctor}) hSimple
    exact hle X (AddSubfunctor.mem_range.mpr ⟨(biproduct.π S j).hom.app X x, rfl⟩)

/-- `H.quotient` (`F / H`) is semisimple if and only if `H` is an intersection of maximal proper
subfunctors (`IsCoatom`) of `F`. -/
theorem isSemisimpleFunctor_quotient_iff_sInf_isCoatom [Finite κ] {F : AddFunctorCat M_fam}
    (H : AddSubfunctor F) :
    IsSemisimpleFunctor H.quotient ↔
      ∃ M : Set (AddSubfunctor F), (∀ K ∈ M, IsCoatom K) ∧ sInf M = H := by
  have : WellFoundedGT (AddSubfunctor H.quotient)ᵒᵈ := Finite.to_wellFoundedGT
  have : IsCompactlyGenerated (AddSubfunctor H.quotient)ᵒᵈ := IsCompactlyGenerated.of_wellFoundedGT
  rw [isSemisimpleFunctor_iff_complementedLattice]
  refine ⟨fun hC ↦ ?_, fun ⟨M, hM, hInf⟩ ↦ ?_⟩
  · have : ComplementedLattice (AddSubfunctor H.quotient)ᵒᵈ := inferInstance
    have := isAtomistic_of_complementedLattice (α := (AddSubfunctor H.quotient)ᵒᵈ)
    obtain ⟨s, hsEq, hsA⟩ := eq_sSup_atoms (⊤ : (AddSubfunctor H.quotient)ᵒᵈ)
    have htopD : sSup {a : (AddSubfunctor H.quotient)ᵒᵈ | IsAtom a} = ⊤ :=
      eq_top_iff.mpr (hsEq.le.trans (sSup_le fun a ha ↦ le_sSup (hsA a ha)))
    have hbot : sInf {K : AddSubfunctor H.quotient | IsCoatom K} = ⊥ :=
      congrArg OrderDual.ofDual htopD
    refine ⟨(Subtype.val ∘ H.quotientOrderIso) '' {K | IsCoatom K}, ?_, ?_⟩
    · rintro _ ⟨K, hK, rfl⟩
      have hK' : IsCoatom (H.quotientOrderIso K) := (H.quotientOrderIso.isCoatom_iff K).mpr hK
      exact ⟨fun heq ↦ hK'.1 (Subtype.ext heq), fun B hB ↦
        congrArg Subtype.val (hK'.2 ⟨B, Set.mem_Ici.mpr ((H.quotientOrderIso K).2.trans hB.le)⟩ hB)⟩
    · refine le_antisymm (fun X x hx ↦ ?_)
        (le_sInf fun _ ⟨K, _, hKeq⟩ ↦ hKeq ▸ (H.quotientOrderIso K).2)
      have hq : H.π.hom.app X x ∈ (sInf {K : AddSubfunctor H.quotient | IsCoatom K}).obj X := by
        rw [AddSubfunctor.sInf_obj, AddSubgroup.mem_iInf]; intro K
        rw [AddSubgroup.mem_iInf]; intro hK
        exact AddSubgroup.mem_iInf.mp
          (AddSubgroup.mem_iInf.mp hx ((H.quotientOrderIso K).1)) ⟨K, hK, rfl⟩
      rw [hbot, AddSubfunctor.bot_obj, AddSubgroup.mem_bot] at hq
      exact (QuotientAddGroup.eq_zero_iff x).mp hq
  · have hbot : sInf {K : AddSubfunctor H.quotient | IsCoatom K} = ⊥ := by
      rw [eq_bot_iff]; intro X q hq
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (H.obj X) q
      have hxH : x ∈ H.obj X := by
        rw [← hInf, AddSubfunctor.sInf_obj, AddSubgroup.mem_iInf]
        intro K; rw [AddSubgroup.mem_iInf]; intro hKM
        have hHK : H ≤ K := hInf ▸ sInf_le hKM
        let K' := H.quotientOrderIso.symm ⟨K, Set.mem_Ici.mpr hHK⟩
        have hCK' : IsCoatom K' := by
          rw [← H.quotientOrderIso.isCoatom_iff K', OrderIso.apply_symm_apply]
          exact ⟨Subtype.coe_ne_coe.mp (hM K hKM).1, fun B hB ↦ Subtype.ext ((hM K hKM).2 B.1 hB)⟩
        have hqK' : x ∈ (AddSubfunctor.comap H.π K').obj X :=
          AddSubfunctor.mem_comap.mpr
            (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hq K') hCK')
        have hKeq : AddSubfunctor.comap H.π K' = K :=
          congrArg Subtype.val (H.quotientOrderIso.apply_symm_apply ⟨K, Set.mem_Ici.mpr hHK⟩)
        exact hKeq ▸ hqK'
      exact AddSubgroup.mem_bot.mpr ((QuotientAddGroup.eq_zero_iff x).mpr hxH)
    have hCD : ComplementedLattice (AddSubfunctor H.quotient)ᵒᵈ :=
      complementedLattice_of_sSup_atoms_eq_top (congrArg OrderDual.toDual hbot)
    exact ⟨fun K ↦ by
      obtain ⟨C, hC⟩ := @exists_isCompl (AddSubfunctor H.quotient)ᵒᵈ _ _ hCD (OrderDual.toDual K)
      exact ⟨OrderDual.ofDual C, IsCompl.ofDual hC⟩⟩
end SubfunctorAndSocle

end Papers.arxiv_2603_26368
