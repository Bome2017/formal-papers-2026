module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Wang-Maścianica, "You may implement
   this later: Cofunctors as partial implementations", arXiv:2608.27180,
   https://arxiv.org/abs/2608.27180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2608_27180.Defs
public import Papers.arxiv_2608_27180.CofunctorEquivalence
import Mathlib.Data.Fintype.BigOperators

/-!
# Discrete Opfibrations, Clarke Spans, and Peanut Gallery Factorizations

This module formalizes the remaining categorical results of Section 3 of Vincent
Wang-Maścianica, *You may implement this later: Cofunctors as partial implementations*
(`arXiv:2608.27180`, `main.tex`, lines 102–125):

## Main results

- **Discrete opfibrations and categories of elements** (`main.tex:110`, Lobski & Zanasi 2026b,
  Defs. 2.13–2.14, Thm. 2.15):
  `isDiscreteOpfibration_elements_π`, `elementsFiberEquiv`,
  `IsDiscreteOpfibration.isDiscrete_fiber`, `IsDiscreteOpfibration.isStronglyCocartesian`,
  `isDiscreteOpfibration_iff_exists_cocartesian_and_isDiscrete_fiber`,
  `IsDiscreteOpfibration.fiberFunctor`, `IsDiscreteOpfibration.toElements`,
  `IsDiscreteOpfibration.fromElements`, `fiberFunctor_elements_π_iso`, and
  `fiberFunctor_elements_π_iso_sameUniv`.
- **Clarke's span presentation** (`main.tex:102–110`, Clarke 2021, Lemma 2.6):
  `Cofunctor.toSpan`, `CofunctorSpan.toCofunctor`, `Cofunctor.toSpan_toCofunctor`,
  `CofunctorSpan.toCofunctor_toSpan_iso`, `Cofunctor.toIdentityOnObjectsSpan`,
  `IdentityOnObjectsSpan.toCofunctor`, and `Cofunctor.toIdentityOnObjectsSpan_toCofunctor`.
- **Peanut Gallery factorization** (`main.tex:114–120`):
  every functor `G : Choice.Elements ⥤ C` factors strictly through the comparison functor of a
  partial implementation into `InducedPartialCat G` followed by the fully faithful semantics
  functor `InducedPartialCat.semanticsFunctor G`, keeping distinct obligation states with identical
  behaviour separate in `InducedPartialCat G`; plus the `2^n` obligation-state cardinality results
  `card_optional_fields`, `obligationStatus_surjective`, and `card_obligationStatus`.
-/

public section

namespace Papers.arxiv_2608_27180

open CategoryTheory

universe w v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Private helper lemmas for sigma and `eqToHom` rewrites -/

private lemma sigma_hom_eq_of_eqToHom {C : Type u₁} [Category.{v₁} C]
    {a b b' : C} {u : a ⟶ b} {v : a ⟶ b'} (hb : b = b') (h : u ≫ eqToHom hb = v) :
    (⟨b, u⟩ : (x : C) × (a ⟶ x)) = ⟨b', v⟩ := by
  cases hb
  simp only [eqToHom_refl, Category.comp_id] at h
  cases h
  rfl

private lemma eq_comp_eqToHom_of_sigma_eq {C : Type u₁} [Category.{v₁} C]
    {a b b' : C} {u : a ⟶ b} {v : a ⟶ b'}
    (h : (⟨b, u⟩ : (x : C) × (a ⟶ x)) = ⟨b', v⟩) :
    ∃ hb : b = b', u ≫ eqToHom hb = v := by
  cases h
  exact ⟨rfl, Category.comp_id u⟩

private lemma elements_eqToHom_hom {S : Type u₁} [Category.{v₁} S] {F : S ⥤ Type w}
    {x y : F.Elements} (h : x = y) :
    (eqToHom h : x ⟶ y).hom = eqToHom (congrArg Functor.Elements.obj h) := by
  cases h
  rfl

private lemma eqToHom_comp_eq {C : Type u₁} [Category.{v₁} C] {X Y Z : C}
    (h₁ : X = Y) (h₂ : Y = Z) (h₃ : X = Z) :
    eqToHom h₁ ≫ eqToHom h₂ = eqToHom h₃ := by
  cases h₁
  cases h₂
  simp only [eqToHom_refl, Category.id_comp]

private lemma eqToHom_triple {C : Type u₁} [Category.{v₁} C] {X Y Z : C}
    (h₁ : X = Y) (h₂ : Y = Z) (h₃ : Z = X) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ = 𝟙 X := by
  cases h₁
  cases h₂
  simp only [eqToHom_refl, Category.id_comp]

private lemma comp_eqToHom_triple {C : Type u₁} [Category.{v₁} C]
    {A B X Y : C} (u : A ⟶ B) (h₁ : B = X) (h₂ : X = Y) (h₃ : Y = B) :
    u ≫ eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ = eqToHom rfl ≫ u ≫ eqToHom rfl := by
  cases h₁
  cases h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_chain4_eq_chain2 {C : Type u₁} [Category.{v₁} C]
    {A B₁ B₂ B₃ C₁ C₂ C₃ C₄ D₁ D : C}
    (u : A ⟶ B₁) (v : B₃ ⟶ C₁)
    (h₁ : B₁ = B₃) (k₁ : B₁ = B₂) (k₂ : B₂ = B₃)
    (a₁ : C₁ = C₂) (a₂ : C₂ = C₃) (a₃ : C₃ = C₄) (a₄ : C₄ = D)
    (b₁ : C₁ = D₁) (b₂ : D₁ = D) :
    u ≫ eqToHom h₁ ≫ v ≫ eqToHom a₁ ≫ eqToHom a₂ ≫ eqToHom a₃ ≫ eqToHom a₄ =
      u ≫ eqToHom k₁ ≫ eqToHom k₂ ≫ v ≫ eqToHom b₁ ≫ eqToHom b₂ := by
  cases k₁
  cases k₂
  cases a₁
  cases a₂
  cases a₃
  cases a₄
  cases b₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_comp_hom_comp_eqToHom {C : Type u₁} [Category.{v₁} C] {A B : C}
    (u : A ⟶ B) (h₁ : A = A) (h₂ : B = B) (k₁ : A = A) (k₂ : B = B) :
    eqToHom h₁ ≫ u ≫ eqToHom h₂ = eqToHom k₁ ≫ u ≫ eqToHom k₂ :=
  rfl

private lemma isHomLift_comp_eqToHom {S : Type u₁} [Category.{v₁} S]
    {Λ : Type u₃} [Category.{v₃} Λ] {p : Λ ⥤ S} {R B : S} {a b c : Λ}
    (f : R ⟶ B) (u : a ⟶ b) (hu : p.IsHomLift f u) (h : b = c) :
    p.IsHomLift f (u ≫ eqToHom h) := by
  cases h
  simpa only [eqToHom_refl, Category.comp_id] using hu

/-! ### Section 3: Discrete Opfibrations ↔ Copresheaves (`main.tex:110`, Lobski & Zanasi 2026b) -/

section DiscreteOpfibrationEquivalence

variable {S : Type u₁} [Category.{v₁} S] {Λ : Type u₃} [Category.{v₃} Λ]

/-- The projection `π : F.Elements ⥤ S` out of the category of elements of any copresheaf
`F : S ⥤ Type w` is a discrete opfibration (`main.tex:110`). -/
theorem isDiscreteOpfibration_elements_π (F : S ⥤ Type w) :
    IsDiscreteOpfibration (Functor.Elements.π F) := by
  rw [isDiscreteOpfibration_iff]
  intro x B f
  let u₀ : x ⟶ F.elementsMk B (F.map f x.val) := Functor.Elements.homMk f rfl
  refine ⟨⟨F.elementsMk B (F.map f x.val), u₀⟩, IsHomLift.map (p := Functor.Elements.π F) u₀, ?_⟩
  rintro ⟨y, u⟩ hu
  have hcod : y.obj = B := @IsHomLift.codomain_eq _ _ _ _ (Functor.Elements.π F) _ _ _ _ f u hu
  have hfac : u.hom ≫ eqToHom hcod = f := by
    have h := @IsHomLift.fac' _ _ _ _ (Functor.Elements.π F) _ _ _ _ f u hu
    simp only [Functor.Elements.π_map, eqToHom_refl, Category.id_comp] at h
    rw [h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hy : y = F.elementsMk B (F.map f x.val) := by
    refine Functor.Elements.ext y (F.elementsMk B (F.map f x.val)) hcod ?_
    rw [← u.map_val, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, hfac]
  refine sigma_hom_eq_of_eqToHom hy ?_
  apply Functor.Elements.hom_ext
  simpa only [Functor.Elements.comp_hom, elements_eqToHom_hom hy] using hfac

/-- The fibre of `π : F.Elements ⥤ S` over `A : S` is in canonical bijection with `F.obj A`
(`main.tex:110`). -/
def elementsFiberEquiv (F : S ⥤ Type w) (A : S) :
    { x : F.Elements // (Functor.Elements.π F).obj x = A } ≃ F.obj A where
  toFun x := F.map (eqToHom x.2) x.1.val
  invFun c := ⟨F.elementsMk A c, rfl⟩
  left_inv x := by
    cases x with
    | mk e he =>
      cases e with
      | mk val =>
        cases he
        apply Subtype.ext
        change F.elementsMk _ (F.map (eqToHom rfl) val) = F.elementsMk _ val
        rw [eqToHom_refl, CategoryTheory.Functor.map_id]
        rfl
  right_inv c := by
    change F.map (eqToHom rfl) c = c
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    rfl

/-- Every fibre category `Functor.Fiber p A` of a discrete opfibration `p : Λ ⥤ S` is discrete. -/
theorem IsDiscreteOpfibration.isDiscrete_fiber {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    (A : S) : IsDiscrete (Functor.Fiber p A) := by
  have hfib_lift : ∀ {x y : Functor.Fiber p A} (φ : x ⟶ y),
      p.IsHomLift (𝟙 (p.obj (Functor.Fiber.fiberInclusion.obj x)))
        (Functor.Fiber.fiberInclusion.map φ) := by
    intro x y φ
    have h0 : p.IsHomLift (𝟙 A) (Functor.Fiber.fiberInclusion.map φ) := inferInstance
    exact x.2.symm ▸ h0
  have heq : ∀ {x y : Functor.Fiber p A} (φ : x ⟶ y), x = y := by
    intro x y φ
    have huniq := @IsDiscreteOpfibration.liftPair_unique _ _ _ _ p hp _ _ _
      (𝟙 (p.obj (Functor.Fiber.fiberInclusion.obj x))) (Functor.Fiber.fiberInclusion.map φ)
      (hfib_lift φ)
    rw [hp.liftPair_id] at huniq
    have hobj : y.1 = x.1 := congrArg Sigma.fst huniq
    cases x
    cases y
    dsimp only at hobj
    cases hobj
    rfl
  refine ⟨fun x y ↦ ⟨fun φ ψ ↦ ?_⟩, fun φ ↦ heq φ⟩
  have hu1 := @IsDiscreteOpfibration.liftPair_unique _ _ _ _ p hp _ _ _
    (𝟙 (p.obj (Functor.Fiber.fiberInclusion.obj x))) (Functor.Fiber.fiberInclusion.map φ)
    (hfib_lift φ)
  have hu2 := @IsDiscreteOpfibration.liftPair_unique _ _ _ _ p hp _ _ _
    (𝟙 (p.obj (Functor.Fiber.fiberInclusion.obj x))) (Functor.Fiber.fiberInclusion.map ψ)
    (hfib_lift ψ)
  have hpair :
      (⟨Functor.Fiber.fiberInclusion.obj y, Functor.Fiber.fiberInclusion.map φ⟩ :
        (b : Λ) × (Functor.Fiber.fiberInclusion.obj x ⟶ b)) =
      ⟨Functor.Fiber.fiberInclusion.obj y, Functor.Fiber.fiberInclusion.map ψ⟩ :=
    hu1.trans hu2.symm
  obtain ⟨_, hmap⟩ := eq_comp_eqToHom_of_sigma_eq hpair
  rw [eqToHom_refl, Category.comp_id] at hmap
  exact Functor.Fiber.hom_ext hmap

/-- Every morphism in the total category of a discrete opfibration is strongly cocartesian. -/
theorem IsDiscreteOpfibration.isStronglyCocartesian {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p)
    {a b : Λ} (u : a ⟶ b) : p.IsStronglyCocartesian (p.map u) u where
  universal_property' {b'} g φ' _ := by
    have : p.IsHomLift g (hp.liftHom b g) := hp.liftHom_isHomLift b g
    have : p.IsHomLift (p.map u ≫ g) (u ≫ hp.liftHom b g) := inferInstance
    have h1 := hp.liftPair_unique (p.map u ≫ g) (u ≫ hp.liftHom b g)
    have h2 := hp.liftPair_unique (p.map u ≫ g) φ'
    have hpair : (⟨hp.liftObj b g, u ≫ hp.liftHom b g⟩ : (y : Λ) × (a ⟶ y)) = ⟨b', φ'⟩ :=
      h1.trans h2.symm
    obtain ⟨hb, hfac⟩ := eq_comp_eqToHom_of_sigma_eq hpair
    have hglift' : p.IsHomLift g (hp.liftHom b g ≫ eqToHom hb) :=
      isHomLift_comp_eqToHom g (hp.liftHom b g) (hp.liftHom_isHomLift b g) hb
    refine ⟨hp.liftHom b g ≫ eqToHom hb, ⟨hglift', by simpa only [Category.assoc] using hfac⟩, ?_⟩
    rintro χ ⟨hχ, _⟩
    have h3 := @IsDiscreteOpfibration.liftPair_unique _ _ _ _ p hp _ _ _ g χ hχ
    have h4 := @IsDiscreteOpfibration.liftPair_unique _ _ _ _ p hp _ _ _ g
      (hp.liftHom b g ≫ eqToHom hb) hglift'
    have hpair' : (⟨b', χ⟩ : (y : Λ) × (b ⟶ y)) = ⟨b', hp.liftHom b g ≫ eqToHom hb⟩ :=
      h3.trans h4.symm
    obtain ⟨_, hχeq⟩ := eq_comp_eqToHom_of_sigma_eq hpair'
    rw [eqToHom_refl, Category.comp_id] at hχeq
    exact hχeq

/-- Characterization of discrete opfibrations via Mathlib's cocartesian lifts and discrete fibres:
`p : Λ ⥤ S` is a discrete opfibration iff every morphism `f : p.obj a ⟶ B` admits a cocartesian
lift from `a` and every fibre `Functor.Fiber p A` is discrete. -/
theorem isDiscreteOpfibration_iff_exists_cocartesian_and_isDiscrete_fiber (p : Λ ⥤ S) :
    IsDiscreteOpfibration p ↔
      (∀ (a : Λ) {B : S} (f : p.obj a ⟶ B),
        ∃ (b : Λ) (u : a ⟶ b), p.IsCocartesian f u) ∧
      (∀ A : S, IsDiscrete (Functor.Fiber p A)) := by
  constructor
  · intro hp
    refine ⟨fun a {B} f ↦ ?_, fun A ↦ hp.isDiscrete_fiber A⟩
    have : p.IsHomLift f (hp.liftHom a f) := hp.liftHom_isHomLift a f
    refine ⟨hp.liftObj a f, hp.liftHom a f, ⟨fun {b'} φ' _ ↦ ?_⟩⟩
    have h1 := hp.liftPair_unique f (hp.liftHom a f)
    have h2 := hp.liftPair_unique f φ'
    have hpair : (⟨hp.liftObj a f, hp.liftHom a f⟩ : (y : Λ) × (a ⟶ y)) = ⟨b', φ'⟩ :=
      h1.trans h2.symm
    obtain ⟨hb, hfac⟩ := eq_comp_eqToHom_of_sigma_eq hpair
    refine ⟨eqToHom hb, ⟨?_, hfac⟩, ?_⟩
    · have h0 : p.IsHomLift (𝟙 B) (𝟙 (hp.liftObj a f)) := IsHomLift.id (hp.obj_liftObj a f)
      simpa only [Category.id_comp] using isHomLift_comp_eqToHom (𝟙 B) (𝟙 (hp.liftObj a f)) h0 hb
    · rintro χ ⟨hχ, _⟩
      have := hp.isDiscrete_fiber B
      let x₀ : Functor.Fiber p B := Functor.Fiber.mk (hp.obj_liftObj a f)
      let y₀ : Functor.Fiber p B := Functor.Fiber.mk (IsHomLift.codomain_eq p f φ')
      let χ₀ : x₀ ⟶ y₀ := @Functor.Fiber.homMk _ _ _ _ p B _ _ χ hχ
      cases hb
      have heq : χ₀ = 𝟙 x₀ := Subsingleton.elim _ _
      have hinc := congrArg Functor.Fiber.fiberInclusion.map heq
      rw [Functor.Fiber.fiberInclusion_homMk, CategoryTheory.Functor.map_id] at hinc
      exact hinc
  · rintro ⟨hlifts, hdisc⟩
    rw [isDiscreteOpfibration_iff]
    intro a B f
    obtain ⟨b, u, hcoc⟩ := hlifts a f
    have : p.IsHomLift f u := hcoc.toIsHomLift
    refine ⟨⟨b, u⟩, inferInstance, ?_⟩
    rintro ⟨b', u'⟩ hu'
    obtain ⟨χ, ⟨hχlift, hfac⟩, _⟩ := @Functor.IsCocartesian.universal_property _ _ _ _ p _ _ _ _
      f u hcoc b' u' hu'
    have := hdisc B
    let x₀ : Functor.Fiber p B := Functor.Fiber.mk (IsHomLift.codomain_eq p f u)
    let y₀ : Functor.Fiber p B :=
      Functor.Fiber.mk (@IsHomLift.codomain_eq _ _ _ _ p _ _ _ _ f u' hu')
    let χ₀ : x₀ ⟶ y₀ := @Functor.Fiber.homMk _ _ _ _ p B _ _ χ hχlift
    have hxy : x₀ = y₀ := obj_ext_of_isDiscrete χ₀
    have hbb' : b = b' := congrArg Subtype.val hxy
    cases hbb'
    have hχid : χ₀ = 𝟙 x₀ := Subsingleton.elim _ _
    have hχeq : χ = 𝟙 b := by
      have hinc := congrArg Functor.Fiber.fiberInclusion.map hχid
      rw [Functor.Fiber.fiberInclusion_homMk, CategoryTheory.Functor.map_id] at hinc
      exact hinc
    rw [hχeq, Category.comp_id] at hfac
    cases hfac
    rfl

/-- The copresheaf `Choice : S ⥤ Type u₃` associated to a discrete opfibration `p : Λ ⥤ S`,
assigning to each `A : S` the fibre `{ a : Λ // p.obj a = A }` and transporting along unique
lifts (`main.tex:110`, Lobski & Zanasi 2026b, Theorem 2.15). -/
@[expose]
noncomputable def IsDiscreteOpfibration.fiberFunctor {p : Λ ⥤ S}
    (hp : IsDiscreteOpfibration p) : S ⥤ Type u₃ where
  obj A := { a : Λ // p.obj a = A }
  map {A B} f := TypeCat.ofHom (fun x ↦
    ⟨hp.liftObj x.1 (eqToHom x.2 ≫ f), hp.obj_liftObj x.1 (eqToHom x.2 ≫ f)⟩)
  map_id A := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, ha⟩
    cases ha
    apply Subtype.ext
    change hp.liftObj a (eqToHom rfl ≫ 𝟙 (p.obj a)) = a
    rw [hp.liftObj_congr a (by rw [eqToHom_refl, Category.id_comp]), hp.liftObj_id]
  map_comp {A B C} f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, ha⟩
    cases ha
    apply Subtype.ext
    have hfg : eqToHom (rfl : p.obj a = p.obj a) ≫ (f ≫ g) = f ≫ g := by
      rw [eqToHom_refl, Category.id_comp]
    have hf : eqToHom (rfl : p.obj a = p.obj a) ≫ f = f := by
      rw [eqToHom_refl, Category.id_comp]
    have hstep : ∀ {f₁ f₂ : p.obj a ⟶ B} (h : f₁ = f₂),
        hp.liftObj (hp.liftObj a f₁) (eqToHom (hp.obj_liftObj a f₁) ≫ g) =
          hp.liftObj (hp.liftObj a f₂) (eqToHom (hp.obj_liftObj a f₂) ≫ g) := by
      rintro f₁ _ rfl; rfl
    change hp.liftObj a (eqToHom rfl ≫ f ≫ g) =
      hp.liftObj (hp.liftObj a (eqToHom rfl ≫ f))
        (eqToHom (hp.obj_liftObj a (eqToHom rfl ≫ f)) ≫ g)
    rw [hp.liftObj_congr a hfg, hp.liftObj_comp a f g, hstep hf.symm]

/-- Strict forward functor `Λ ⥤ (fiberFunctor hp).Elements` over `S` (`main.tex:110`). -/
noncomputable def IsDiscreteOpfibration.toElements {p : Λ ⥤ S}
    (hp : IsDiscreteOpfibration p) : Λ ⥤ hp.fiberFunctor.Elements where
  obj a := hp.fiberFunctor.elementsMk (p.obj a) ⟨a, rfl⟩
  map {a b} u :=
    Functor.Elements.homMk (p.map u) (by
      apply Subtype.ext
      change hp.liftObj a (eqToHom rfl ≫ p.map u) = b
      rw [hp.liftObj_congr a (by rw [eqToHom_refl, Category.id_comp])]
      exact (hp.liftObj_unique (p.map u) u).symm)
  map_id a := by
    apply Functor.Elements.hom_ext
    exact p.map_id a
  map_comp u v := by
    apply Functor.Elements.hom_ext
    exact p.map_comp u v

/-- Strict inverse functor `(fiberFunctor hp).Elements ⥤ Λ` over `S` (`main.tex:110`). -/
noncomputable def IsDiscreteOpfibration.fromElements {p : Λ ⥤ S}
    (hp : IsDiscreteOpfibration p) : hp.fiberFunctor.Elements ⥤ Λ where
  obj x := x.val.1
  map {x y} f :=
    have hobj : hp.liftObj x.val.1 (eqToHom x.val.2 ≫ f.hom) = y.val.1 :=
      congrArg Subtype.val f.map_val
    hp.liftHom x.val.1 (eqToHom x.val.2 ≫ f.hom) ≫ eqToHom hobj
  map_id x := by
    cases x with
    | mk val =>
      cases val with
      | mk a ha =>
        cases ha
        change hp.liftHom a (eqToHom rfl ≫ 𝟙 (p.obj a)) ≫ eqToHom _ = 𝟙 a
        rw [hp.liftHom_congr a (by rw [eqToHom_refl, Category.id_comp]), hp.liftHom_id,
          Category.assoc]
        exact eqToHom_triple _ _ _
  map_comp {x y z} f g := by
    cases x with
    | mk vx =>
      cases vx with
      | mk a ha =>
        cases ha
        cases y with
        | mk vy =>
          cases vy with
          | mk b hb =>
            cases hb
            cases z with
            | mk vz =>
              cases vz with
              | mk c hc =>
                cases hc
                have hfg_eq : eqToHom (rfl : p.obj a = p.obj a) ≫ (f.hom ≫ g.hom) = f.hom ≫ g.hom :=
                  by rw [eqToHom_refl, Category.id_comp]
                have hf_eq : eqToHom (rfl : p.obj a = p.obj a) ≫ f.hom = f.hom := by
                  rw [eqToHom_refl, Category.id_comp]
                have hg_eq : eqToHom (rfl : p.obj b = p.obj b) ≫ g.hom = g.hom := by
                  rw [eqToHom_refl, Category.id_comp]
                have hf : hp.liftObj a f.hom = b := by
                  have h := congrArg Subtype.val f.map_val
                  change hp.liftObj a (eqToHom rfl ≫ f.hom) = b at h
                  rwa [hp.liftObj_congr a hf_eq] at h
                change hp.liftHom a (eqToHom rfl ≫ (f.hom ≫ g.hom)) ≫ eqToHom _ =
                  (hp.liftHom a (eqToHom rfl ≫ f.hom) ≫ eqToHom _) ≫
                    (hp.liftHom b (eqToHom rfl ≫ g.hom) ≫ eqToHom _)
                rw [hp.liftHom_congr a hfg_eq, hp.liftHom_congr a hf_eq, hp.liftHom_congr b hg_eq,
                  hp.liftHom_comp a f.hom g.hom, hp.liftHom_eq_of_eq hf g.hom]
                simp only [Category.assoc]
                exact eqToHom_chain4_eq_chain2 (hp.liftHom a f.hom) (hp.liftHom b g.hom)
                  hf _ _ _ _ _ _ _ _

/-- Strict isomorphism law `toElements ⋙ fromElements = 𝟭 Λ` (`main.tex:110`). -/
theorem IsDiscreteOpfibration.toElements_comp_fromElements {p : Λ ⥤ S}
    (hp : IsDiscreteOpfibration p) :
    hp.toElements ⋙ hp.fromElements = 𝟭 Λ := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b u ↦ ?_)
  change hp.liftHom a (eqToHom rfl ≫ p.map u) ≫ eqToHom _ = eqToHom rfl ≫ u ≫ eqToHom rfl
  rw [hp.liftHom_congr a (by rw [eqToHom_refl, Category.id_comp]), hp.liftHom_of_map u,
    Category.assoc, Category.assoc]
  exact comp_eqToHom_triple u _ _ _

/-- Strict isomorphism law `fromElements ⋙ toElements = 𝟭 (fiberFunctor hp).Elements`
(`main.tex:110`). -/
theorem IsDiscreteOpfibration.fromElements_comp_toElements {p : Λ ⥤ S}
    (hp : IsDiscreteOpfibration p) :
    hp.fromElements ⋙ hp.toElements = 𝟭 hp.fiberFunctor.Elements := by
  have hobj : ∀ x : hp.fiberFunctor.Elements, (hp.fromElements ⋙ hp.toElements).obj x = x := by
    rintro ⟨⟨a, ha⟩⟩
    cases ha
    rfl
  refine CategoryTheory.Functor.ext hobj (fun x y f ↦ ?_)
  apply Functor.Elements.hom_ext
  simp only [Functor.comp_map, Functor.id_map, Functor.Elements.comp_hom, elements_eqToHom_hom]
  cases x with
  | mk vx =>
    cases vx with
    | mk a ha =>
      cases ha
      cases y with
      | mk vy =>
        cases vy with
        | mk b hb =>
          cases hb
          have hf_eq : eqToHom (rfl : p.obj a = p.obj a) ≫ f.hom = f.hom := by
            rw [eqToHom_refl, Category.id_comp]
          have hf : hp.liftObj a f.hom = b := by
            have h := congrArg Subtype.val f.map_val
            change hp.liftObj a (eqToHom rfl ≫ f.hom) = b at h
            rwa [hp.liftObj_congr a hf_eq] at h
          have : p.IsHomLift f.hom (hp.liftHom a f.hom) := hp.liftHom_isHomLift a f.hom
          have hfac := IsHomLift.fac' p f.hom (hp.liftHom a f.hom)
          have hlift : hp.liftHom a (eqToHom rfl ≫ f.hom) ≫
              eqToHom (congrArg Subtype.val f.map_val) =
              hp.liftHom a f.hom ≫ eqToHom hf := by
            rw [hp.liftHom_congr a hf_eq, Category.assoc]
            exact congrArg (hp.liftHom a f.hom ≫ ·) (eqToHom_comp_eq _ _ hf)
          refine (congrArg p.map hlift).trans ?_
          rw [p.map_comp, hfac, eqToHom_map, Category.assoc, Category.assoc, eqToHom_trans]
          exact eqToHom_comp_hom_comp_eqToHom f.hom _ _ _ _

/-- Strict commutation of `toElements` with the base projections `π` and `p` (`main.tex:110`). -/
theorem IsDiscreteOpfibration.toElements_comp_π {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p) :
    hp.toElements ⋙ Functor.Elements.π hp.fiberFunctor = p :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
    change p.map _ = eqToHom rfl ≫ p.map _ ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id])

/-- Strict commutation of `fromElements` with the base projections `p` and `π` (`main.tex:110`). -/
theorem IsDiscreteOpfibration.fromElements_comp_proj {p : Λ ⥤ S} (hp : IsDiscreteOpfibration p) :
    hp.fromElements ⋙ p = Functor.Elements.π hp.fiberFunctor := by
  refine CategoryTheory.Functor.ext (fun x ↦ x.val.2) (fun x y f ↦ ?_)
  cases x with
  | mk vx =>
    cases vx with
    | mk a ha =>
      cases ha
      cases y with
      | mk vy =>
        cases vy with
        | mk b hb =>
          cases hb
          have hf_eq : eqToHom (rfl : p.obj a = p.obj a) ≫ f.hom = f.hom := by
            rw [eqToHom_refl, Category.id_comp]
          have hf : hp.liftObj a f.hom = b := by
            have h := congrArg Subtype.val f.map_val
            change hp.liftObj a (eqToHom rfl ≫ f.hom) = b at h
            rwa [hp.liftObj_congr a hf_eq] at h
          have : p.IsHomLift f.hom (hp.liftHom a f.hom) := hp.liftHom_isHomLift a f.hom
          have hfac := IsHomLift.fac' p f.hom (hp.liftHom a f.hom)
          have hlift : hp.liftHom a (eqToHom rfl ≫ f.hom) ≫
              eqToHom (congrArg Subtype.val f.map_val) =
              hp.liftHom a f.hom ≫ eqToHom hf := by
            rw [hp.liftHom_congr a hf_eq, Category.assoc]
            exact congrArg (hp.liftHom a f.hom ≫ ·) (eqToHom_comp_eq _ _ hf)
          refine (congrArg p.map hlift).trans ?_
          rw [p.map_comp, hfac, eqToHom_map, Category.assoc, Category.assoc, eqToHom_trans]
          exact eqToHom_comp_hom_comp_eqToHom f.hom _ _ _ _

private lemma fiberFunctor_elements_π_naturality (F : S ⥤ Type w) {A B : S} (f : A ⟶ B)
    (x : { e : F.Elements // (Functor.Elements.π F).obj e = A }) :
    elementsFiberEquiv F B
        ((isDiscreteOpfibration_elements_π F).fiberFunctor.map f x) =
      F.map f (elementsFiberEquiv F A x) := by
  cases x with
  | mk e hx =>
    cases e with
    | mk val =>
      change _ = A at hx
      cases hx
      let u : F.elementsMk _ val ⟶ F.elementsMk B (F.map f val) :=
        Functor.Elements.homMk f rfl
      have : (Functor.Elements.π F).IsHomLift f u := IsHomLift.map (p := Functor.Elements.π F) u
      have hobj : (isDiscreteOpfibration_elements_π F).liftObj (F.elementsMk _ val) f =
          F.elementsMk B (F.map f val) :=
        ((isDiscreteOpfibration_elements_π F).liftObj_unique f u).symm
      have hf_eq : eqToHom (rfl : (Functor.Elements.π F).obj (F.elementsMk _ val) = _) ≫ f = f :=
        by rw [eqToHom_refl, Category.id_comp]
      have hstep : ∀ {l : F.Elements} (hl : l = F.elementsMk B (F.map f val)),
          F.map (eqToHom (congrArg Functor.Elements.obj hl)) l.val = F.map f val := by
        rintro _ rfl
        rw [eqToHom_refl, CategoryTheory.Functor.map_id]
        rfl
      have hl : (isDiscreteOpfibration_elements_π F).liftObj (F.elementsMk _ val)
          (eqToHom rfl ≫ f) = F.elementsMk B (F.map f val) := by
        rw [(isDiscreteOpfibration_elements_π F).liftObj_congr _ hf_eq]
        exact hobj
      change F.map (eqToHom (congrArg Functor.Elements.obj hl))
          ((isDiscreteOpfibration_elements_π F).liftObj (F.elementsMk _ val)
            (eqToHom rfl ≫ f)).val =
        F.map f (F.map (eqToHom rfl) val)
      rw [hstep hl, eqToHom_refl, CategoryTheory.Functor.map_id]
      rfl

/-- Universe-polymorphic natural isomorphism
`(isDiscreteOpfibration_elements_π F).fiberFunctor ≅ F ⋙ uliftFunctor.{u₁, w}` completing the
correspondence between copresheaves `S ⥤ Type w` and discrete opfibrations over `S`
(`main.tex:110`, Lobski & Zanasi 2026b, Theorem 2.15). -/
noncomputable def fiberFunctor_elements_π_iso (F : S ⥤ Type w) :
    (isDiscreteOpfibration_elements_π F).fiberFunctor ≅ F ⋙ uliftFunctor.{u₁, w} :=
  NatIso.ofComponents (fun A ↦ ((elementsFiberEquiv F A).trans _root_.Equiv.ulift.symm).toIso)
    (fun {A B} f ↦ by
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg ULift.up (fiberFunctor_elements_π_naturality F f x))

/-- Same-universe natural isomorphism `(isDiscreteOpfibration_elements_π F).fiberFunctor ≅ F` for
`F : S ⥤ Type u₁` (`main.tex:110`, Lobski & Zanasi 2026b, Theorem 2.15). -/
noncomputable def fiberFunctor_elements_π_iso_sameUniv (F : S ⥤ Type u₁) :
    (isDiscreteOpfibration_elements_π F).fiberFunctor ≅ F :=
  NatIso.ofComponents (fun A ↦ (elementsFiberEquiv F A).toIso) (fun {A B} f ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    exact fiberFunctor_elements_π_naturality F f x)

end DiscreteOpfibrationEquivalence

/-! ### Section 3: Clarke's Span Presentation of Cofunctors (`main.tex:102–110`) -/

section SpanEquivalence

variable {S : Type u₁} [Category.{v₁} S] {P : Type u₂} [Category.{v₂} P]

/-- Every pointwise cofunctor `Φ : Cofunctor S P` yields a Clarke span
`S ⟵[π] ∫_S Choice ⟶[q] P` whose left leg is a discrete opfibration and whose right leg is
bijective on objects (`main.tex:102–110`, Clarke 2021, Lemma 2.6). -/
@[expose]
def Cofunctor.toSpan (Φ : Cofunctor S P) :
    CofunctorSpan.{v₁, v₂, v₁, u₁, u₂, max u₁ u₂} S P where
  Apex := Φ.toPartialImplementation.choiceFunctor.Elements
  proj := Functor.Elements.π Φ.toPartialImplementation.choiceFunctor
  interp := Φ.toPartialImplementation.comparisonFunctor
  isDiscreteOpfibration_proj := isDiscreteOpfibration_elements_π _
  bijective_interp_obj := Φ.toPartialImplementation.comparisonFunctor_obj_bijective

/-- Every Clarke span `S ⟵[p] Λ ⟶[q] P` induces a pointwise cofunctor `Cofunctor S P`
(`main.tex:102–110`, Clarke 2021, Lemma 2.6). -/
noncomputable def CofunctorSpan.toCofunctor
    (sp : CofunctorSpan.{v₁, v₂, v₃, u₁, u₂, u₃} S P) : Cofunctor S P :=
  let e : sp.Apex ≃ P := Equiv.ofBijective sp.interp.obj sp.bijective_interp_obj
  { obj := fun p ↦ sp.proj.obj (e.symm p)
    cod := fun p {_} f ↦ sp.interp.obj (sp.isDiscreteOpfibration_proj.liftObj (e.symm p) f)
    hom := fun p {_} f ↦
      eqToHom (e.apply_symm_apply p).symm ≫
        sp.interp.map (sp.isDiscreteOpfibration_proj.liftHom (e.symm p) f)
    obj_cod := fun p {_} f ↦ by
      change sp.proj.obj (e.symm (e (sp.isDiscreteOpfibration_proj.liftObj (e.symm p) f))) = _
      rw [e.symm_apply_apply]
      exact sp.isDiscreteOpfibration_proj.obj_liftObj (e.symm p) f
    cod_id := fun p ↦ by
      rw [sp.isDiscreteOpfibration_proj.liftObj_id]
      exact e.apply_symm_apply p
    hom_id := fun p ↦ by
      rw [sp.isDiscreteOpfibration_proj.liftHom_id (e.symm p), eqToHom_map, eqToHom_trans]
    cod_comp := fun p {B C} f g ↦ by
      have hsymm : e.symm (sp.interp.obj (sp.isDiscreteOpfibration_proj.liftObj (e.symm p) f)) =
          sp.isDiscreteOpfibration_proj.liftObj (e.symm p) f := e.symm_apply_apply _
      have hcomp := sp.isDiscreteOpfibration_proj.liftObj_comp (e.symm p) f g
      rw [hcomp]
      refine congrArg sp.interp.obj ?_
      rw [← sp.isDiscreteOpfibration_proj.liftObj_eq_of_eq hsymm
        (eqToHom (sp.isDiscreteOpfibration_proj.obj_liftObj (e.symm p) f) ≫ g)]
      exact sp.isDiscreteOpfibration_proj.liftObj_congr _
        (by rw [← Category.assoc, eqToHom_trans])
    hom_comp := fun p {B C} f g ↦ by
      have hsymm : e.symm (sp.interp.obj (sp.isDiscreteOpfibration_proj.liftObj (e.symm p) f)) =
          sp.isDiscreteOpfibration_proj.liftObj (e.symm p) f := e.symm_apply_apply _
      have hlift := sp.isDiscreteOpfibration_proj.liftHom_comp (e.symm p) f g
      have htr1 := sp.isDiscreteOpfibration_proj.liftHom_congr
        (e.symm (sp.interp.obj (sp.isDiscreteOpfibration_proj.liftObj (e.symm p) f)))
        (show eqToHom (by
            rw [hsymm]
            exact sp.isDiscreteOpfibration_proj.obj_liftObj (e.symm p) f) ≫ g =
          eqToHom (congrArg sp.proj.obj hsymm) ≫
            eqToHom (sp.isDiscreteOpfibration_proj.obj_liftObj (e.symm p) f) ≫ g by
          rw [← Category.assoc, eqToHom_trans])
      have htr := sp.isDiscreteOpfibration_proj.liftHom_eq_of_eq hsymm
        (eqToHom (sp.isDiscreteOpfibration_proj.obj_liftObj (e.symm p) f) ≫ g)
      rw [hlift, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map,
        htr1, CategoryTheory.Functor.map_comp, eqToHom_map,
        htr, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map,
        eqToHom_map]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp] }

private lemma toSpan_toCofunctor_step_aux (Φ : Cofunctor S P) (p : P) {B : S}
    (hqp : Φ.toSpan.interp.obj
      (Φ.toPartialImplementation.choiceFunctor.elementsMk (Φ.obj p) ⟨p, rfl⟩) = p)
    (f : Φ.obj p ⟶ B) :
    (⟨Φ.toSpan.interp.obj (Φ.toSpan.isDiscreteOpfibration_proj.liftObj
          (Φ.toPartialImplementation.choiceFunctor.elementsMk (Φ.obj p) ⟨p, rfl⟩) f),
        eqToHom hqp.symm ≫ Φ.toSpan.interp.map
          (Φ.toSpan.isDiscreteOpfibration_proj.liftHom
            (Φ.toPartialImplementation.choiceFunctor.elementsMk (Φ.obj p) ⟨p, rfl⟩) f)⟩ :
        (r : P) × (p ⟶ r)) =
      Φ.lift p f := by
  have hf : eqToHom (rfl : Φ.obj p = Φ.obj p) ≫ f = f := Category.id_comp f
  have htr : Φ.toPartialImplementation.choiceFunctor.map f ⟨p, rfl⟩ =
      ⟨Φ.cod p f, Φ.obj_cod p f⟩ := by
    apply Subtype.ext
    exact Φ.cod_congr p hf
  let q₀ := Φ.toPartialImplementation.choiceFunctor.elementsMk (Φ.obj p) ⟨p, rfl⟩
  let u : q₀ ⟶ Φ.toPartialImplementation.choiceFunctor.elementsMk B ⟨Φ.cod p f, Φ.obj_cod p f⟩ :=
    Functor.Elements.homMk f htr
  have hobj : Φ.toSpan.isDiscreteOpfibration_proj.liftObj q₀ f =
      Φ.toPartialImplementation.choiceFunctor.elementsMk B ⟨Φ.cod p f, Φ.obj_cod p f⟩ :=
    (@IsDiscreteOpfibration.liftObj_unique _ _ _ _ Φ.toSpan.proj
      Φ.toSpan.isDiscreteOpfibration_proj q₀ _ B f u (IsHomLift.map (p := Φ.toSpan.proj) u)).symm
  have hfac : Φ.toSpan.isDiscreteOpfibration_proj.liftHom q₀ f = u ≫ eqToHom hobj.symm :=
    Φ.toSpan.isDiscreteOpfibration_proj.liftHom_of_map u
  refine sigma_hom_eq_of_eqToHom (congrArg Φ.toSpan.interp.obj hobj) ?_
  have hmap : Φ.toSpan.interp.map (Φ.toSpan.isDiscreteOpfibration_proj.liftHom q₀ f) ≫
      eqToHom (congrArg Φ.toSpan.interp.obj hobj) = Φ.toSpan.interp.map u := by
    refine (congrArg (fun m ↦ Φ.toSpan.interp.map m ≫ eqToHom (congrArg Φ.toSpan.interp.obj hobj))
      hfac).trans ?_
    refine (congrArg (· ≫ eqToHom (congrArg Φ.toSpan.interp.obj hobj))
      ((Φ.toSpan.interp.map_comp u (eqToHom hobj.symm)).trans
        (congrArg (Φ.toSpan.interp.map u ≫ ·) (eqToHom_map Φ.toSpan.interp hobj.symm)))).trans ?_
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine (Category.assoc _ _ _).trans ((congrArg (eqToHom hqp.symm ≫ ·) hmap).trans ?_)
  change eqToHom rfl ≫ Φ.hom p (eqToHom rfl ≫ f) ≫ eqToHom (Φ.cod_congr p hf) = Φ.hom p f
  rw [eqToHom_refl, Category.id_comp, Φ.hom_congr p hf, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

private lemma toSpan_toCofunctor_step (Φ : Cofunctor S P) (p : P) {B : S}
    {q : Φ.toSpan.Apex}
    (hq : q = Φ.toPartialImplementation.choiceFunctor.elementsMk (Φ.obj p) ⟨p, rfl⟩)
    (hqp : Φ.toSpan.interp.obj q = p) (f : Φ.toSpan.proj.obj q ⟶ B) :
    (⟨Φ.toSpan.interp.obj (Φ.toSpan.isDiscreteOpfibration_proj.liftObj q f),
        eqToHom hqp.symm ≫ Φ.toSpan.interp.map
          (Φ.toSpan.isDiscreteOpfibration_proj.liftHom q f)⟩ : (r : P) × (p ⟶ r)) =
      Φ.lift p (eqToHom (congrArg Φ.toSpan.proj.obj hq).symm ≫ f) := by
  cases hq
  exact (toSpan_toCofunctor_step_aux Φ p hqp f).trans
    (congrArg (Φ.lift p) (Category.id_comp (f : Φ.obj p ⟶ B)).symm)

/-- Exact round-trip on cofunctors: `Φ.toSpan.toCofunctor = Φ` (`main.tex:102–110`,
Clarke 2021, Lemma 2.6). -/
theorem Cofunctor.toSpan_toCofunctor (Φ : Cofunctor S P) :
    Φ.toSpan.toCofunctor = Φ := by
  let e := Equiv.ofBijective Φ.toSpan.interp.obj Φ.toSpan.bijective_interp_obj
  have hsymm : ∀ p : P,
      e.symm p = Φ.toPartialImplementation.choiceFunctor.elementsMk (Φ.obj p) ⟨p, rfl⟩ := by
    intro p
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  refine Cofunctor.ext ?_ (fun p {B} f ↦ ?_)
  · funext p
    change (e.symm p).obj = Φ.obj p
    rw [hsymm p]
  · exact toSpan_toCofunctor_step Φ p (hsymm p) (e.apply_symm_apply p) f

/-- Round-trip span isomorphism: every Clarke span `sp` is strictly isomorphic (as a span over `S`
and `P`) to `sp.toCofunctor.toSpan` (`main.tex:102–110`, Clarke 2021, Lemma 2.6). -/
noncomputable def CofunctorSpan.toCofunctor_toSpan_iso
    (sp : CofunctorSpan.{v₁, v₂, v₃, u₁, u₂, u₃} S P) :
    CofunctorSpan.Iso sp sp.toCofunctor.toSpan :=
  let e : sp.Apex ≃ P := Equiv.ofBijective sp.interp.obj sp.bijective_interp_obj
  let hp := sp.isDiscreteOpfibration_proj
  let homF : sp.Apex ⥤ sp.toCofunctor.toPartialImplementation.choiceFunctor.Elements :=
    { obj := fun a ↦
        sp.toCofunctor.toPartialImplementation.choiceFunctor.elementsMk (sp.proj.obj a)
          ⟨sp.interp.obj a, by
            change sp.proj.obj (e.symm (e a)) = sp.proj.obj a
            rw [e.symm_apply_apply]⟩
      map := fun {a b} u ↦
        Functor.Elements.homMk (sp.proj.map u) (by
          apply Subtype.ext
          have he : e.symm (sp.interp.obj a) = a := e.symm_apply_apply a
          have hobj : hp.liftObj a (sp.proj.map u) = b := (hp.liftObj_unique (sp.proj.map u) u).symm
          change sp.interp.obj
              (hp.liftObj (e.symm (sp.interp.obj a))
                (eqToHom (congrArg sp.proj.obj he) ≫ sp.proj.map u)) =
            sp.interp.obj b
          rw [hp.liftObj_eq_of_eq he (sp.proj.map u), hobj])
      map_id := fun a ↦ Functor.Elements.hom_ext (sp.proj.map_id a)
      map_comp := fun u v ↦ Functor.Elements.hom_ext (sp.proj.map_comp u v) }
  let invF : sp.toCofunctor.toPartialImplementation.choiceFunctor.Elements ⥤ sp.Apex :=
    { obj := fun x ↦ e.symm x.val.1
      map := fun {x y} f ↦
        have hlift_eq :
            hp.liftObj (e.symm x.val.1) (eqToHom x.val.2 ≫ f.hom) = e.symm y.val.1 := by
          apply e.injective
          rw [e.apply_symm_apply]
          exact congrArg Subtype.val f.map_val
        hp.liftHom (e.symm x.val.1) (eqToHom x.val.2 ≫ f.hom) ≫ eqToHom hlift_eq
      map_id := fun x ↦ by
        cases x with
        | mk vx =>
          cases vx with
          | mk p hpx =>
            change sp.proj.obj (e.symm p) = _ at hpx
            cases hpx
            change hp.liftHom (e.symm p) (eqToHom rfl ≫ 𝟙 (sp.proj.obj (e.symm p))) ≫
              eqToHom _ = 𝟙 (e.symm p)
            rw [hp.liftHom_congr (e.symm p) (by rw [eqToHom_refl, Category.id_comp]),
              hp.liftHom_id, Category.assoc]
            exact eqToHom_triple _ _ _
      map_comp := fun {x y z} f g ↦ by
        cases x with
        | mk vx =>
          cases vx with
          | mk px hpx =>
            change sp.proj.obj (e.symm px) = _ at hpx
            cases hpx
            cases y with
            | mk vy =>
              cases vy with
              | mk py hpy =>
                change sp.proj.obj (e.symm py) = _ at hpy
                cases hpy
                cases z with
                | mk vz =>
                  cases vz with
                  | mk pz hpz =>
                    change sp.proj.obj (e.symm pz) = _ at hpz
                    cases hpz
                    have hfg_eq :
                        eqToHom (rfl : sp.proj.obj (e.symm px) = sp.proj.obj (e.symm px)) ≫
                          (f.hom ≫ g.hom) = f.hom ≫ g.hom := by
                      rw [eqToHom_refl, Category.id_comp]
                    have hf_eq :
                        eqToHom (rfl : sp.proj.obj (e.symm px) = sp.proj.obj (e.symm px)) ≫
                          f.hom = f.hom := by
                      rw [eqToHom_refl, Category.id_comp]
                    have hg_eq :
                        eqToHom (rfl : sp.proj.obj (e.symm py) = sp.proj.obj (e.symm py)) ≫
                          g.hom = g.hom := by
                      rw [eqToHom_refl, Category.id_comp]
                    have hf : hp.liftObj (e.symm px) f.hom = e.symm py := by
                      apply e.injective
                      rw [e.apply_symm_apply]
                      have h := congrArg Subtype.val f.map_val
                      change e (hp.liftObj (e.symm px) (eqToHom rfl ≫ f.hom)) = py at h
                      rwa [hp.liftObj_congr (e.symm px) hf_eq] at h
                    change hp.liftHom (e.symm px) (eqToHom rfl ≫ (f.hom ≫ g.hom)) ≫ eqToHom _ =
                      (hp.liftHom (e.symm px) (eqToHom rfl ≫ f.hom) ≫ eqToHom _) ≫
                        (hp.liftHom (e.symm py) (eqToHom rfl ≫ g.hom) ≫ eqToHom _)
                    rw [hp.liftHom_congr (e.symm px) hfg_eq, hp.liftHom_congr (e.symm px) hf_eq,
                      hp.liftHom_congr (e.symm py) hg_eq, hp.liftHom_comp (e.symm px) f.hom g.hom,
                      hp.liftHom_eq_of_eq hf g.hom]
                    simp only [Category.assoc]
                    exact eqToHom_chain4_eq_chain2 (hp.liftHom (e.symm px) f.hom)
                      (hp.liftHom (e.symm py) g.hom) hf _ _ _ _ _ _ _ _ }
  { hom := homF
    inv := invF
    hom_inv_id := by
      refine CategoryTheory.Functor.ext (fun a ↦ e.symm_apply_apply a) (fun a b u ↦ ?_)
      have ha : e.symm (sp.interp.obj a) = a := e.symm_apply_apply a
      change hp.liftHom (e.symm (sp.interp.obj a))
          (eqToHom (congrArg sp.proj.obj ha) ≫ sp.proj.map u) ≫ eqToHom _ =
        eqToHom ha ≫ u ≫ eqToHom (e.symm_apply_apply b).symm
      rw [hp.liftHom_eq_of_eq ha (sp.proj.map u), hp.liftHom_of_map u]
      simp only [Category.assoc, eqToHom_trans]
    inv_hom_id := by
      change invF ⋙ homF = 𝟭 sp.toCofunctor.toPartialImplementation.choiceFunctor.Elements
      have hobj : ∀ x : sp.toCofunctor.toPartialImplementation.choiceFunctor.Elements,
          (invF ⋙ homF).obj x = x := by
        rintro ⟨⟨p, hpx⟩⟩
        change sp.proj.obj (e.symm p) = _ at hpx
        cases hpx
        exact congrArg
          (sp.toCofunctor.toPartialImplementation.choiceFunctor.elementsMk
            (sp.proj.obj (e.symm p)))
          (Subtype.ext (e.apply_symm_apply p))
      refine CategoryTheory.Functor.ext hobj (fun x y f ↦ ?_)
      apply Functor.Elements.hom_ext
      rw [Functor.comp_map, Functor.id_map, Functor.Elements.comp_hom,
        Functor.Elements.comp_hom, elements_eqToHom_hom, elements_eqToHom_hom]
      cases x with
      | mk vx =>
        cases vx with
        | mk px hpx =>
          change sp.proj.obj (e.symm px) = _ at hpx
          cases hpx
          cases y with
          | mk vy =>
            cases vy with
            | mk py hpy =>
              change sp.proj.obj (e.symm py) = _ at hpy
              cases hpy
              have hf_eq :
                  eqToHom (rfl : sp.proj.obj (e.symm px) = sp.proj.obj (e.symm px)) ≫ f.hom =
                    f.hom := by
                rw [eqToHom_refl, Category.id_comp]
              have hf : hp.liftObj (e.symm px) f.hom = e.symm py := by
                apply e.injective
                rw [e.apply_symm_apply]
                have h := congrArg Subtype.val f.map_val
                change e (hp.liftObj (e.symm px) (eqToHom rfl ≫ f.hom)) = py at h
                rwa [hp.liftObj_congr (e.symm px) hf_eq] at h
              have : sp.proj.IsHomLift f.hom (hp.liftHom (e.symm px) f.hom) :=
                hp.liftHom_isHomLift _ _
              have hfac := IsHomLift.fac' sp.proj f.hom (hp.liftHom (e.symm px) f.hom)
              have hlift : hp.liftHom (e.symm px) (eqToHom rfl ≫ f.hom) ≫ eqToHom (by
                    apply e.injective
                    rw [e.apply_symm_apply]
                    exact congrArg Subtype.val f.map_val) =
                  hp.liftHom (e.symm px) f.hom ≫ eqToHom hf := by
                rw [hp.liftHom_congr (e.symm px) hf_eq, Category.assoc]
                exact congrArg (hp.liftHom (e.symm px) f.hom ≫ ·) (eqToHom_comp_eq _ _ hf)
              refine (congrArg sp.proj.map hlift).trans ?_
              rw [sp.proj.map_comp, hfac, eqToHom_map, Category.assoc, Category.assoc,
                eqToHom_trans]
    hom_comp_proj := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      change sp.proj.map _ = eqToHom rfl ≫ sp.proj.map _ ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id])
    hom_comp_interp := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b u ↦ ?_)
      have ha : e.symm (sp.interp.obj a) = a := e.symm_apply_apply a
      change (eqToHom _ ≫ sp.interp.map (hp.liftHom (e.symm (sp.interp.obj a))
          (eqToHom (congrArg sp.proj.obj ha) ≫ sp.proj.map u))) ≫ eqToHom _ =
        eqToHom rfl ≫ sp.interp.map u ≫ eqToHom rfl
      rw [hp.liftHom_eq_of_eq ha (sp.proj.map u), hp.liftHom_of_map u,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map, eqToHom_map]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      exact (congrArg (sp.interp.map u ≫ ·) (eqToHom_comp_eq _ _ rfl)).trans
        (by rw [eqToHom_refl, Category.comp_id]) }

end SpanEquivalence

/-! ### Section 3: Identity-on-Objects Span Presentation (`main.tex:109`) -/

section IdentityOnObjectsSpanEquivalence

variable {S : Type u₁} [instS : Category.{v₁} S] {P : Type u₂} [instP : Category.{v₂} P]

private lemma idSpan_map_id (Φ : Cofunctor S P) (p : P) :
    Φ.hom p (𝟙 (Φ.obj p)) ≫ eqToHom (Φ.cod_id p) = 𝟙 p := by
  rw [Φ.hom_id p, eqToHom_trans, eqToHom_refl]

private lemma idSpan_map_comp (Φ : Cofunctor S P) {p q r : P}
    (f : { f : Φ.obj p ⟶ Φ.obj q // Φ.cod p f = q })
    (g : { g : Φ.obj q ⟶ Φ.obj r // Φ.cod q g = r })
    (hfg : Φ.cod p (f.1 ≫ g.1) = r) :
    Φ.hom p (f.1 ≫ g.1) ≫ eqToHom hfg =
      (Φ.hom p f.1 ≫ eqToHom f.2) ≫ (Φ.hom q g.1 ≫ eqToHom g.2) := by
  have hstep : ∀ {q' : P} (hq : q' = q) (hB : Φ.obj q' = Φ.obj q),
      Φ.hom q' (eqToHom hB ≫ g.1) = eqToHom hq ≫ Φ.hom q g.1 ≫ eqToHom (by
        cases hq; rw [eqToHom_refl, Category.id_comp]) := by
    rintro q' rfl _
    refine (Φ.hom_congr q' (by rw [eqToHom_refl, Category.id_comp])).trans ?_
    simp only [eqToHom_refl, Category.id_comp]
  rw [Φ.hom_comp p f.1 g.1, hstep f.2 (Φ.obj_cod p f.1)]
  simp only [Category.assoc, eqToHom_trans]

/-- Identity-on-objects span associated to a pointwise cofunctor `Φ : Cofunctor S P`
(`main.tex`, Section 3, line 109). -/
@[expose]
def Cofunctor.toIdentityOnObjectsSpan (Φ : Cofunctor S P) :
    IdentityOnObjectsSpan.{v₁, v₂, v₁, u₁, u₂} S P :=
  let apexCat : Category.{v₁} P :=
    { Hom := fun p q ↦ { f : Φ.obj p ⟶ Φ.obj q // Φ.cod p f = q }
      id := fun p ↦ ⟨𝟙 (Φ.obj p), Φ.cod_id p⟩
      comp := fun {p q r} f g ↦
        ⟨f.1 ≫ g.1, by
          rw [Φ.cod_comp p f.1 g.1]
          have hstep : ∀ {q' : P} (hq : q' = q) (hB : Φ.obj q' = Φ.obj q),
              Φ.cod q' (eqToHom hB ≫ g.1) = r := by
            rintro _ rfl _
            rw [eqToHom_refl, Category.id_comp]
            exact g.2
          exact hstep f.2 (Φ.obj_cod p f.1)⟩
      id_comp := fun f ↦ Subtype.ext (Category.id_comp f.1)
      comp_id := fun f ↦ Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h ↦ Subtype.ext (Category.assoc f.1 g.1 h.1) }
  let proj : @CategoryTheory.Functor P apexCat S instS :=
    @CategoryTheory.Functor.mk P apexCat S instS Φ.obj (fun f ↦ f.1)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  let interp : @CategoryTheory.Functor P apexCat P instP :=
    @CategoryTheory.Functor.mk P apexCat P instP _root_.id
      (fun {p q} f ↦
        @CategoryStruct.comp P instP.toCategoryStruct p (Φ.cod p f.1) q
          (Φ.hom p f.1) (@eqToHom P instP.toCategoryStruct (Φ.cod p f.1) q f.2))
      (fun p ↦ by exact idSpan_map_id Φ p)
      (fun f g ↦ by exact idSpan_map_comp Φ f g _)
  { apexCat := apexCat
    proj := proj
    interp := interp
    isDiscreteOpfibration_proj := by
      rw [@isDiscreteOpfibration_iff P apexCat S instS proj]
      intro p B f
      change Φ.obj p ⟶ B at f
      have hcod : Φ.cod p (f ≫ eqToHom (Φ.obj_cod p f).symm) = Φ.cod p f :=
        Φ.cod_comp_eqToHom p f (Φ.obj_cod p f).symm
      let u₀ : @Quiver.Hom P apexCat.toQuiver p (Φ.cod p f) :=
        ⟨f ≫ eqToHom (Φ.obj_cod p f).symm, hcod⟩
      refine ⟨⟨Φ.cod p f, u₀⟩, ?_, ?_⟩
      · exact @IsHomLift.of_commsq S P apexCat instS proj
          _ _ _ _ f u₀ rfl (Φ.obj_cod p f) (by
            change (f ≫ eqToHom (Φ.obj_cod p f).symm) ≫ eqToHom (Φ.obj_cod p f) = eqToHom rfl ≫ f
            simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans,
              Category.comp_id])
      · rintro ⟨q, u⟩ hu
        have hcodq : Φ.obj q = B :=
          @IsHomLift.codomain_eq S P apexCat instS proj _ _ _ _ f u hu
        have hfac : u.1 ≫ eqToHom hcodq = f := by
          have h :=
            @IsHomLift.fac' S P apexCat instS proj _ _ _ _ f u hu
          change u.1 = eqToHom rfl ≫ f ≫ eqToHom hcodq.symm at h
          rw [h, eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.comp_id]
        have hq : q = Φ.cod p f := by
          rw [← u.2, ← hfac, Φ.cod_comp_eqToHom]
        cases hq
        have hu1 : u.1 = f ≫ eqToHom (Φ.obj_cod p f).symm := by
          refine (Category.comp_id u.1).symm.trans ?_
          rw [← eqToHom_refl (Φ.obj (Φ.cod p f)) rfl,
            ← eqToHom_trans hcodq (Φ.obj_cod p f).symm, ← Category.assoc, hfac]
        have hueq : u = u₀ := Subtype.ext hu1
        cases hueq
        rfl
    interp_obj_eq_id := rfl }

/-- Viewing an identity-on-objects span as a general Clarke `CofunctorSpan`. -/
@[expose]
def IdentityOnObjectsSpan.toSpan (sp : IdentityOnObjectsSpan.{v₁, v₂, v₃, u₁, u₂} S P) :
    CofunctorSpan.{v₁, v₂, v₃, u₁, u₂, u₂} S P where
  Apex := P
  apexCategory := sp.apexCat
  proj := sp.proj
  interp := sp.interp
  isDiscreteOpfibration_proj := sp.isDiscreteOpfibration_proj
  bijective_interp_obj := by
    rw [sp.interp_obj_eq_id]
    exact Function.bijective_id

/-- Extracting a pointwise cofunctor from an identity-on-objects span (`main.tex:109`). -/
noncomputable def IdentityOnObjectsSpan.toCofunctor
    (sp : IdentityOnObjectsSpan.{v₁, v₂, v₃, u₁, u₂} S P) : Cofunctor S P :=
  sp.toSpan.toCofunctor

private lemma toIdSpan_toCofunctor_step (Φ : Cofunctor S P) (p : P) {B : S}
    {q : Φ.toIdentityOnObjectsSpan.toSpan.Apex} (hq : q = p)
    (hqp : Φ.toIdentityOnObjectsSpan.toSpan.interp.obj q = p)
    (f : Φ.toIdentityOnObjectsSpan.toSpan.proj.obj q ⟶ B) :
    (⟨Φ.toIdentityOnObjectsSpan.toSpan.interp.obj
          (Φ.toIdentityOnObjectsSpan.toSpan.isDiscreteOpfibration_proj.liftObj q f),
        eqToHom hqp.symm ≫ Φ.toIdentityOnObjectsSpan.toSpan.interp.map
          (Φ.toIdentityOnObjectsSpan.toSpan.isDiscreteOpfibration_proj.liftHom q f)⟩ :
        (r : P) × (p ⟶ r)) =
      Φ.lift p (eqToHom (congrArg Φ.toIdentityOnObjectsSpan.toSpan.proj.obj hq).symm ≫ f) := by
  cases hq
  let sp := Φ.toIdentityOnObjectsSpan.toSpan
  have hcod : Φ.cod p (f ≫ eqToHom (Φ.obj_cod p f).symm) = Φ.cod p f :=
    Φ.cod_comp_eqToHom p f (Φ.obj_cod p f).symm
  let u : @Quiver.Hom P sp.apexCategory.toQuiver p (Φ.cod p f) :=
    ⟨f ≫ eqToHom (Φ.obj_cod p f).symm, hcod⟩
  have hlift : sp.proj.IsHomLift f u :=
    @IsHomLift.of_commsq S P sp.apexCategory instS sp.proj _ _ _ _ f u rfl
      (Φ.obj_cod p f) (by
        change (f ≫ eqToHom (Φ.obj_cod p f).symm) ≫ eqToHom (Φ.obj_cod p f) = eqToHom rfl ≫ f
        simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, Category.comp_id])
  have hobj : sp.isDiscreteOpfibration_proj.liftObj p f = Φ.cod p f :=
    (@IsDiscreteOpfibration.liftObj_unique P sp.apexCategory S instS sp.proj
      sp.isDiscreteOpfibration_proj p (Φ.cod p f) B f u hlift).symm
  have hfac : sp.isDiscreteOpfibration_proj.liftHom p f =
      @CategoryStruct.comp P sp.apexCategory.toCategoryStruct p (Φ.cod p f)
        (sp.isDiscreteOpfibration_proj.liftObj p f) u
        (@eqToHom P sp.apexCategory.toCategoryStruct (Φ.cod p f)
          (sp.isDiscreteOpfibration_proj.liftObj p f) hobj.symm) :=
    @IsDiscreteOpfibration.liftHom_unique P sp.apexCategory S instS sp.proj
      sp.isDiscreteOpfibration_proj p (Φ.cod p f) B f u hlift
  have hf : eqToHom (rfl : Φ.obj p = Φ.obj p) ≫ (f : Φ.obj p ⟶ B) = f := Category.id_comp f
  refine (sigma_hom_eq_of_eqToHom (congrArg sp.interp.obj hobj) ?_).trans
    (congrArg (Φ.lift p) hf).symm
  have hmap : sp.interp.map (sp.isDiscreteOpfibration_proj.liftHom p f) ≫
      eqToHom (congrArg sp.interp.obj hobj) = sp.interp.map u := by
    refine (congrArg (fun m ↦ sp.interp.map m ≫ eqToHom (congrArg sp.interp.obj hobj))
      hfac).trans ?_
    refine (congrArg (· ≫ eqToHom (congrArg sp.interp.obj hobj))
      ((@CategoryTheory.Functor.map_comp P sp.apexCategory P instP sp.interp _ _ _ u _).trans
        (congrArg (sp.interp.map u ≫ ·)
          (@eqToHom_map P sp.apexCategory P instP sp.interp _ _ hobj.symm)))).trans ?_
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine (Category.assoc _ _ _).trans ((congrArg (eqToHom hqp.symm ≫ ·) hmap).trans ?_)
  change eqToHom rfl ≫ Φ.hom p (f ≫ eqToHom (Φ.obj_cod p f).symm) ≫ eqToHom hcod = Φ.hom p f
  have h1 := Φ.hom_comp_eqToHom p (f : Φ.obj p ⟶ B) (Φ.obj_cod p f).symm
  refine (Category.id_comp _).trans ((congrArg (· ≫ eqToHom hcod) h1).trans ?_)
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Exact round-trip for identity-on-objects spans: `Φ.toIdentityOnObjectsSpan.toCofunctor = Φ`
(`main.tex:109`). -/
theorem Cofunctor.toIdentityOnObjectsSpan_toCofunctor (Φ : Cofunctor S P) :
    Φ.toIdentityOnObjectsSpan.toCofunctor = Φ := by
  let sp := Φ.toIdentityOnObjectsSpan.toSpan
  let e : sp.Apex ≃ P := Equiv.ofBijective sp.interp.obj sp.bijective_interp_obj
  have he : ∀ p : P, e.symm p = p := by
    intro p
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  refine Cofunctor.ext (funext fun p ↦ congrArg sp.proj.obj (he p)) (fun p {B} f ↦ ?_)
  exact toIdSpan_toCofunctor_step Φ p (he p) (e.apply_symm_apply p) f

end IdentityOnObjectsSpanEquivalence

/-! ### Section 3 Peanut Gallery: Factorization Through a Cofunctor (`main.tex:114–120`) -/

section PeanutGalleryFactorization

variable {S : Type u₁} [Category.{v₁} S] {C : Type u₂} [Category.{v₂} C]

/-- The partial-implementation category `P_G` induced by an eager semantics functor
`G : Choice.Elements ⥤ C` (`main.tex`, Section 3, Peanut Gallery, line 116):

Its objects are the objects of `∫_S Choice` (keeping obligation states distinct even when they have
identical behaviour in `C`), and its morphisms between `x` and `y` are the morphisms
`G.obj x ⟶ G.obj y` in `C`. -/
@[ext]
structure InducedPartialCat {Choice : S ⥤ Type w} (G : Choice.Elements ⥤ C) where
  /-- The underlying object `(A, c)` of `∫_S Choice`. -/
  elem : Choice.Elements

namespace InducedPartialCat

variable {Choice : S ⥤ Type w} (G : Choice.Elements ⥤ C)

/-- Category structure on `InducedPartialCat G` with hom-sets pulled back from `C` along `G`. -/
instance instCategory : Category.{v₂} (InducedPartialCat G) where
  Hom x y := G.obj x.elem ⟶ G.obj y.elem
  id x := 𝟙 (G.obj x.elem)
  comp f g := f ≫ g

/-- The deferred semantics functor `P_G ⥤ C` forgetting obligation labels (`main.tex:116`). -/
@[expose, simps]
def semanticsFunctor : InducedPartialCat G ⥤ C where
  obj x := G.obj x.elem
  map f := f

/-- The semantics functor `P_G ⥤ C` is fully faithful. -/
def semanticsFunctor_fullyFaithful : (semanticsFunctor G).FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

end InducedPartialCat

/-- Every functor `G : Choice.Elements ⥤ C` induces a partial implementation (cofunctor)
`S ⇸ InducedPartialCat G` with choice functor `Choice` (`main.tex`, line 116). -/
@[expose]
def PartialImplementation.ofElementsFunctor {Choice : S ⥤ Type w} (G : Choice.Elements ⥤ C) :
    PartialImplementation.{w} S (InducedPartialCat G) where
  choice A := Choice.obj A
  transport f c := Choice.map f c
  transport_id A c := by
    simp only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  transport_comp f g c := by
    simp only [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
  implObj A c := ⟨Choice.elementsMk A c⟩
  implObj_bijective := by
    refine ⟨?_, ?_⟩
    · rintro ⟨A₁, c₁⟩ ⟨A₂, c₂⟩ h
      have h' := congrArg InducedPartialCat.elem h
      cases h'
      rfl
    · rintro ⟨⟨c⟩⟩
      exact ⟨⟨_, c⟩, rfl⟩
  implement {A B} f c :=
    G.map (Functor.Elements.homMk (F := Choice) (x := Choice.elementsMk A c)
      (y := Choice.elementsMk B (Choice.map f c)) f rfl)
  implement_id A c := by
    have htr : Choice.map (𝟙 A) c = c := by
      simp only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    have hid : Functor.Elements.homMk (F := Choice) (x := Choice.elementsMk A c)
        (y := Choice.elementsMk A (Choice.map (𝟙 A) c)) (𝟙 A) rfl =
      eqToHom (congrArg (Choice.elementsMk A) htr.symm) := by
      apply Functor.Elements.hom_ext
      rw [elements_eqToHom_hom]
      rfl
    have hmap := congrArg G.map hid
    have hcast : ∀ {u v : Choice.Elements} (h : u = v),
        (eqToHom (congrArg InducedPartialCat.mk h) :
          (InducedPartialCat.mk (G := G) u) ⟶ InducedPartialCat.mk (G := G) v) =
        eqToHom (congrArg G.obj h) := by
      rintro u _ rfl
      rfl
    rw [hmap, eqToHom_map]
    exact (hcast (congrArg (Choice.elementsMk A) htr.symm)).symm
  implement_comp {A B D} f g c := by
    have hcomp : Choice.map (f ≫ g) c = Choice.map g (Choice.map f c) := by
      simp only [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    let u₁ : Choice.elementsMk A c ⟶ Choice.elementsMk B (Choice.map f c) :=
      Functor.Elements.homMk f rfl
    let u₂ : Choice.elementsMk B (Choice.map f c) ⟶
        Choice.elementsMk D (Choice.map g (Choice.map f c)) :=
      Functor.Elements.homMk g rfl
    let u₁₂ : Choice.elementsMk A c ⟶ Choice.elementsMk D (Choice.map (f ≫ g) c) :=
      Functor.Elements.homMk (f ≫ g) rfl
    have heq : u₁₂ = u₁ ≫ u₂ ≫ eqToHom (congrArg (Choice.elementsMk D) hcomp.symm) := by
      apply Functor.Elements.hom_ext
      simp only [u₁₂, u₁, u₂, Functor.Elements.comp_hom, elements_eqToHom_hom]
      have hobj : congrArg Functor.Elements.obj (congrArg (Choice.elementsMk D) hcomp.symm) = rfl :=
        rfl
      rw [hobj, eqToHom_refl, Category.comp_id]
    have hmap : G.map u₁₂ =
        G.map u₁ ≫ G.map u₂ ≫
          eqToHom (congrArg G.obj (congrArg (Choice.elementsMk D) hcomp.symm)) :=
      by rw [heq, G.map_comp, G.map_comp, eqToHom_map]
    have hcast : ∀ {u v : Choice.Elements} (h : u = v),
        (eqToHom (congrArg InducedPartialCat.mk h) :
          (InducedPartialCat.mk (G := G) u) ⟶ InducedPartialCat.mk (G := G) v) =
        eqToHom (congrArg G.obj h) := by
      rintro u _ rfl
      rfl
    change G.map u₁₂ = G.map u₁ ≫ G.map u₂ ≫ (eqToHom _ : InducedPartialCat.mk (G := G) _ ⟶ _)
    rw [hcast (congrArg (Choice.elementsMk D) hcomp.symm)]
    exact hmap

/-- Strict identity-on-data isomorphism functor
`Choice.Elements ⥤ (ofElementsFunctor G).choiceFunctor.Elements` commuting with projections. -/
@[expose, simps]
def PartialImplementation.ofElementsFunctorToElements {Choice : S ⥤ Type w}
    (G : Choice.Elements ⥤ C) :
    Choice.Elements ⥤ (PartialImplementation.ofElementsFunctor G).choiceFunctor.Elements where
  obj x := (PartialImplementation.ofElementsFunctor G).choiceFunctor.elementsMk x.obj x.val
  map f := Functor.Elements.homMk f.hom f.map_val

/-- Strict inverse functor
`(ofElementsFunctor G).choiceFunctor.Elements ⥤ Choice.Elements`. -/
@[expose, simps]
def PartialImplementation.ofElementsFunctorFromElements {Choice : S ⥤ Type w}
    (G : Choice.Elements ⥤ C) :
    (PartialImplementation.ofElementsFunctor G).choiceFunctor.Elements ⥤ Choice.Elements where
  obj x := Choice.elementsMk x.obj x.val
  map f := Functor.Elements.homMk f.hom f.map_val

/-- Left inverse law for `ofElementsFunctorToElements` and `ofElementsFunctorFromElements`. -/
theorem PartialImplementation.ofElementsFunctorToElements_comp_from {Choice : S ⥤ Type w}
    (G : Choice.Elements ⥤ C) :
    PartialImplementation.ofElementsFunctorToElements G ⋙
        PartialImplementation.ofElementsFunctorFromElements G =
      𝟭 Choice.Elements :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])

/-- Right inverse law for `ofElementsFunctorToElements` and `ofElementsFunctorFromElements`. -/
theorem PartialImplementation.ofElementsFunctorFromElements_comp_to {Choice : S ⥤ Type w}
    (G : Choice.Elements ⥤ C) :
    PartialImplementation.ofElementsFunctorFromElements G ⋙
        PartialImplementation.ofElementsFunctorToElements G =
      𝟭 (PartialImplementation.ofElementsFunctor G).choiceFunctor.Elements :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])

/-- **Peanut Gallery Factorization Theorem** (`main.tex`, Section 3, line 116):
every functor `G : ∫_S Choice ⥤ C` factors strictly as the comparison functor of a partial
implementation (cofunctor) `S ⇸ P_G` followed by the fully faithful semantics functor
`P_G ⥤ C`. -/
theorem PartialImplementation.ofElementsFunctor_factorization {Choice : S ⥤ Type w}
    (G : Choice.Elements ⥤ C) :
    PartialImplementation.ofElementsFunctorToElements G ⋙
        (PartialImplementation.ofElementsFunctor G).comparisonFunctor ⋙
        InducedPartialCat.semanticsFunctor G =
      G := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y f ↦ ?_)
  have hmv : Choice.map (eqToHom (rfl : y.obj = y.obj)) (Choice.map f.hom x.val) = y.val := by
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    exact f.map_val
  have hext : Choice.elementsMk y.obj (Choice.map f.hom x.val) = y :=
    Functor.Elements.ext (Choice.elementsMk y.obj (Choice.map f.hom x.val)) y rfl hmv
  have hf : f = Functor.Elements.homMk (F := Choice) (x := x)
      (y := Choice.elementsMk y.obj (Choice.map f.hom x.val)) f.hom rfl ≫
      eqToHom hext := by
    apply Functor.Elements.hom_ext
    rw [Functor.Elements.comp_hom, elements_eqToHom_hom]
    have hobj : congrArg Functor.Elements.obj hext = rfl := rfl
    rw [hobj, eqToHom_refl, Category.comp_id]
  have hcast : ∀ {u v : Choice.Elements} (h : u = v),
      (eqToHom (congrArg InducedPartialCat.mk h) :
        (InducedPartialCat.mk (G := G) u) ⟶ InducedPartialCat.mk (G := G) v) =
      eqToHom (congrArg G.obj h) := by
    rintro u _ rfl
    rfl
  have hmap : G.map f =
      G.map (Functor.Elements.homMk (F := Choice) (x := x)
        (y := Choice.elementsMk y.obj (Choice.map f.hom x.val)) f.hom rfl) ≫
      eqToHom (congrArg G.obj hext) :=
    (congrArg G.map hf).trans ((G.map_comp _ _).trans (by rw [eqToHom_map]))
  refine (congrArg (G.map (Functor.Elements.homMk (F := Choice) (x := x)
      (y := Choice.elementsMk y.obj (Choice.map f.hom x.val)) f.hom rfl) ≫ ·) (hcast hext)).trans ?_
  refine hmap.symm.trans ?_
  change G.map f = 𝟙 (G.obj x) ≫ G.map f ≫ 𝟙 (G.obj y)
  rw [Category.id_comp, Category.comp_id]

/-- States with the same behaviour in `C` remain distinct objects in `InducedPartialCat G` and
become equal only under `semanticsFunctor G` (`main.tex`, lines 55 and 116). -/
theorem PartialImplementation.ofElementsFunctor_distinguishes_same_behaviour
    {Choice : S ⥤ Type w} (G : Choice.Elements ⥤ C)
    {x y : Choice.Elements} (hne : x ≠ y) (hbeh : G.obj x = G.obj y) :
    (InducedPartialCat.mk (G := G) x ≠ InducedPartialCat.mk (G := G) y) ∧
      ((InducedPartialCat.semanticsFunctor G).obj ⟨x⟩ =
        (InducedPartialCat.semanticsFunctor G).obj ⟨y⟩) ∧
      Nonempty ((InducedPartialCat.mk (G := G) x) ≅ (InducedPartialCat.mk (G := G) y)) := by
  refine ⟨fun h ↦ hne (congrArg InducedPartialCat.elem h), hbeh, ⟨?_⟩⟩
  exact
    { hom := (eqToHom hbeh : G.obj x ⟶ G.obj y)
      inv := (eqToHom hbeh.symm : G.obj y ⟶ G.obj x)
      hom_inv_id := by
        change (eqToHom hbeh : G.obj x ⟶ G.obj y) ≫ (eqToHom hbeh.symm : G.obj y ⟶ G.obj x) =
          𝟙 (G.obj x)
        rw [eqToHom_trans, eqToHom_refl]
      inv_hom_id := by
        change (eqToHom hbeh.symm : G.obj y ⟶ G.obj x) ≫ (eqToHom hbeh : G.obj x ⟶ G.obj y) =
          𝟙 (G.obj y)
        rw [eqToHom_trans, eqToHom_refl] }

/-- If two states have identical behaviour in `C` (`G.obj x = G.obj y`) but no specification change
in `∫_S Choice` relates `x` to `y`, then the comparison functor `q : ∫_S Choice ⥤ P_G` is not full
(`main.tex`, lines 55 and 116). -/
theorem PartialImplementation.ofElementsFunctor_comparison_not_full
    {Choice : S ⥤ Type w} (G : Choice.Elements ⥤ C)
    {x y : Choice.Elements} (hempty : IsEmpty (x ⟶ y)) (hbeh : G.obj x = G.obj y) :
    ¬ (PartialImplementation.ofElementsFunctor G).comparisonFunctor.Full := by
  intro hfull
  let x' := (PartialImplementation.ofElementsFunctorToElements G).obj x
  let y' := (PartialImplementation.ofElementsFunctorToElements G).obj y
  have hsurj := hfull.map_surjective (X := x') (Y := y') (eqToHom hbeh : G.obj x ⟶ G.obj y)
  obtain ⟨f, _⟩ := hsurj
  exact hempty.false ((PartialImplementation.ofElementsFunctorFromElements G).map f)

/-- Corollary: every eager functor `F : S ⥤ C` factors strictly as a singleton-choice partial
implementation followed by a fully faithful semantics functor (`main.tex`, Sections 1–3). -/
theorem eager_functor_factorization (F : S ⥤ C) :
    ∃ (P : Type u₁) (_ : Category.{v₂} P) (I : PartialImplementation.{0} S P)
      (_ : ∀ A, Unique (I.choice A)) (sem : P ⥤ C),
      Nonempty sem.FullyFaithful ∧ I.toFunctorOfUnique ⋙ sem = F := by
  let Choice : S ⥤ Type 0 := (Functor.const S).obj PUnit
  let G : Choice.Elements ⥤ C := Functor.Elements.π Choice ⋙ F
  let I := PartialImplementation.ofElementsFunctor G
  have huniq : ∀ A, Unique (I.choice A) := fun _ ↦
    { default := PUnit.unit
      uniq := fun a ↦ by cases a; rfl }
  refine ⟨InducedPartialCat G, inferInstance, I, huniq,
    InducedPartialCat.semanticsFunctor G, ⟨InducedPartialCat.semanticsFunctor_fullyFaithful G⟩, ?_⟩
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun A B f ↦ ?_)
  change F.map f ≫ eqToHom rfl = eqToHom rfl ≫ F.map f ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Corollary: every globally parameterised functor `F : S × Discrete Q ⥤ C` factors strictly as a
constant-choice partial implementation followed by a fully faithful semantics functor
(`main.tex:92, 116`). -/
theorem prodDiscrete_functor_factorization {Q : Type w} (F : S × Discrete Q ⥤ C) :
    ∃ (P : Type (max u₁ w)) (_ : Category.{v₂} P) (I : PartialImplementation.{w} S P)
      (e : ∀ A, I.choice A ≃ Q)
      (he : ∀ {A B : S} (f : A ⟶ B) (c : I.choice A), e B (I.transport f c) = e A c)
      (sem : P ⥤ C),
      Nonempty sem.FullyFaithful ∧ I.toProdDiscreteFunctor Q e he ⋙ sem = F := by
  let Choice : S ⥤ Type w := (Functor.const S).obj Q
  let G : Choice.Elements ⥤ C := elementsConstToProdDiscrete S Q ⋙ F
  let I := PartialImplementation.ofElementsFunctor G
  refine ⟨InducedPartialCat G, inferInstance, I, fun _ ↦ _root_.Equiv.refl Q, fun _ _ ↦ rfl,
    InducedPartialCat.semanticsFunctor G, ⟨InducedPartialCat.semanticsFunctor_fullyFaithful G⟩, ?_⟩
  refine CategoryTheory.Functor.ext (fun ⟨A, ⟨q⟩⟩ ↦ rfl) (fun ⟨A, ⟨q₁⟩⟩ ⟨B, ⟨q₂⟩⟩ ⟨f, hq⟩ ↦ ?_)
  cases Discrete.eq_of_hom hq
  have hq' : hq = 𝟙 (Discrete.mk q₁) := Subsingleton.elim _ _
  subst hq'
  change F.map (f, eqToHom rfl) ≫ eqToHom rfl =
    eqToHom rfl ≫ F.map (f, 𝟙 (Discrete.mk q₁)) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Combinatorial observation (`main.tex`, Section 3, Peanut Gallery, line 120):
a record of `n` optional fields has `2^n` obligation-status configurations. -/
theorem card_optional_fields (n : ℕ) :
    Fintype.card (Fin n → Option Unit) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_unit, Fintype.card_fin]

/-- For any family of `n` optional fields with nonempty value types `T i`, the projection recording
whether each field is still open (`false`) or committed (`true`) maps surjectively onto the
`2^n`-element space `Fin n → Bool` (`main.tex:120`). -/
theorem obligationStatus_surjective {n : ℕ} (T : Fin n → Type w) [∀ i, Nonempty (T i)] :
    Function.Surjective (fun (r : ∀ i : Fin n, Option (T i)) (i : Fin n) ↦ (r i).isSome) := by
  intro b
  refine ⟨fun i ↦ if b i then some (Classical.arbitrary (T i)) else none, ?_⟩
  funext i
  cases hb : b i <;> simp [hb]

/-- The target space `Fin n → Bool` of `n` optional-field obligation statuses has cardinality
`2^n` (`main.tex:120`). -/
theorem card_obligationStatus (n : ℕ) :
    Fintype.card (Fin n → Bool) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end PeanutGalleryFactorization

end Papers.arxiv_2608_27180
