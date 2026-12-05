module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manuel Clementino, Andrea Montoli,
   "Algebraic exponentiation and action representability for V-groups", arXiv:2602.09241,
   https://arxiv.org/abs/2602.09241v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SemidirectProduct.MonoidSchreier
public import PaperLib.CategoryTheory.RegularCategory.ActionRepresentable
public import PaperLib.CategoryTheory.SemiAbelian.AlgebraicallyCoherent
public import Mathlib.Algebra.Category.MonCat.Limits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Categorical Preliminaries: LACC, $S$-Protomodularity, $S$-LACC, and $S$-Action Representability

This module formalizes Section 2 of Clementino--Montoli (*Algebraic exponentiation and action
representability for $V$-groups*, `arXiv:2602.09241v1`), building directly on the canonical
`CategoryTheory.PtCat`, `CategoryTheory.IsBournProtomodular`, `CategoryTheory.IsProtomodular`,
`CategoryTheory.IsActionRepresentable`, `CategoryTheory.IsJointlyStronglyEpi`,
`MonCat.IsSchreierPoint`, and `CategoryTheory.ObjectProperty.IsClosedUnderFiniteLimits`
infrastructure.

## Main declarations

- `Papers.arxiv_2602_09241.TotalPtCat`: total category $\mathsf{Pt}(\mathcal{C})$ of points
  and codomain projection `TotalPtCat.cod`, with finite limits inherited from `C`.
- `Papers.arxiv_2602_09241.IsLACC`: Gray's local algebraic cartesian closedness.
- `Papers.arxiv_2602_09241.PointClass`, `Papers.arxiv_2602_09241.allPointClass`,
  `Papers.arxiv_2602_09241.SPtCat`, `Papers.arxiv_2602_09241.STotalPtCat`: pullback-stable
  classes of points and their full subcategories `S-Pt_B(C)` and `S-Pt(C)`.
- `Papers.arxiv_2602_09241.IsStrongPoint`, `Papers.arxiv_2602_09241.IsSProtomodular`,
  `Papers.arxiv_2602_09241.isSProtomodular_allPointClass_of_isBournProtomodular`,
  `Papers.arxiv_2602_09241.isSProtomodular_allPointClass_of_isProtomodular`,
  `Papers.arxiv_2602_09241.IsSLACC`: strong points, $S$-protomodularity, specialization to the
  class of all points in Bourn-protomodular and pointed protomodular categories, and $S$-LACC.
- `Papers.arxiv_2602_09241.IsSchreierPtCat`, `Papers.arxiv_2602_09241.schreierPointClass`:
  Schreier points in `MonCat` via canonical `MonCat.IsSchreierPoint` and their pullback-stable
  `PointClass MonCat`.
- `Papers.arxiv_2602_09241.SSplExtObj`, `Papers.arxiv_2602_09241.SActorRep`,
  `Papers.arxiv_2602_09241.IsSActionRepresentable`: $S$-split extension functor and $S$-action
  representability.

## Source correspondence

- `VGp_SLacc_submitted.tex`, Section 2 (Bourn protomodularity via
  `CategoryTheory.IsBournProtomodular`, `\label{def Schreier split epi}` via
  `MonCat.IsSchreierPoint`,
  `\label{def action representable cat}` via `CategoryTheory.IsActionRepresentable`, and
  `\label{def S-action representable cat}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_09241

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

universe v u

section TotalCategoryOfPoints

variable (C : Type u) [Category.{v} C]

/-- An object of the total category of points $\mathsf{Pt}(\mathcal{C})$ over `C` consists of a
base object `base : C` and a point `pt : PtCat base`. -/
@[ext]
structure TotalPtCat where
  /-- The base (codomain) object `B` of the point. -/
  base : C
  /-- The point `(A, p, s)` over `base`. -/
  pt : PtCat base

variable {C}

namespace TotalPtCat

/-- A morphism in `TotalPtCat C` from `P` to `Q` is a pair `(g : P.pt.obj ⟶ Q.pt.obj,
h : P.base ⟶ Q.base)` commuting with both the projections and sections. -/
@[ext]
structure Hom (P Q : TotalPtCat C) where
  /-- The morphism on total (domain) objects. -/
  domHom : P.pt.obj ⟶ Q.pt.obj
  /-- The morphism on base (codomain) objects. -/
  baseHom : P.base ⟶ Q.base
  /-- Downward square: `domHom ≫ Q.pt.p = P.pt.p ≫ baseHom`. -/
  w_p : domHom ≫ Q.pt.p = P.pt.p ≫ baseHom := by cat_disch
  /-- Upward square: `P.pt.s ≫ domHom = baseHom ≫ Q.pt.s`. -/
  w_s : P.pt.s ≫ domHom = baseHom ≫ Q.pt.s := by cat_disch

attribute [reassoc (attr := simp)] Hom.w_p Hom.w_s

variable (C) in
/-- Total category $\mathsf{Pt}(\mathcal{C})$ of points in `C`. -/
@[simps]
instance instCategory : Category (TotalPtCat C) where
  Hom := Hom
  id P := ⟨𝟙 P.pt.obj, 𝟙 P.base, by simp, by simp⟩
  comp f g := ⟨f.domHom ≫ g.domHom, f.baseHom ≫ g.baseHom, by simp, by simp⟩

/-- Two morphisms in `TotalPtCat C` are equal iff their `domHom` and `baseHom` agree. -/
@[ext]
lemma hom_ext {P Q : TotalPtCat C} {f g : P ⟶ Q}
    (hdom : f.domHom = g.domHom) (hbase : f.baseHom = g.baseHom) : f = g :=
  Hom.ext hdom hbase

/-- Construct an isomorphism in `TotalPtCat C` from component isomorphisms commuting with `p`
and `s`. -/
@[expose, simps]
def isoMk {P Q : TotalPtCat C} (eDom : P.pt.obj ≅ Q.pt.obj) (eBase : P.base ≅ Q.base)
    (hp : eDom.hom ≫ Q.pt.p = P.pt.p ≫ eBase.hom := by cat_disch)
    (hs : P.pt.s ≫ eDom.hom = eBase.hom ≫ Q.pt.s := by cat_disch) : P ≅ Q where
  hom := ⟨eDom.hom, eBase.hom, hp, hs⟩
  inv := ⟨eDom.inv, eBase.inv,
    by rw [Iso.inv_comp_eq, ← Category.assoc, hp, Category.assoc, eBase.hom_inv_id,
      Category.comp_id],
    by rw [Iso.comp_inv_eq, Category.assoc, hs, ← Category.assoc, eBase.inv_hom_id,
      Category.id_comp]⟩
  hom_inv_id := hom_ext (by simp) (by simp)
  inv_hom_id := hom_ext (by simp) (by simp)

variable (C) in
/-- The codomain functor `TotalPtCat C ⥤ C` sending a point to its base object. -/
@[expose, simps]
def cod : TotalPtCat C ⥤ C where
  obj P := P.base
  map f := f.baseHom

variable (C) in
/-- The domain functor `TotalPtCat C ⥤ C` sending a point `(A, p, s)` to `A`. -/
@[expose, simps]
def dom : TotalPtCat C ⥤ C where
  obj P := P.pt.obj
  map f := f.domHom

/-- Embed a fiber point `P : PtCat B` into `TotalPtCat C`. -/
@[expose, simps]
def ofPtCat {B : C} (P : PtCat B) : TotalPtCat C := ⟨B, P⟩

/-- Embed the fiber `PtCat B` into `TotalPtCat C` as points over `B` with identity base map. -/
@[expose, simps]
def fiberIncl (B : C) : PtCat B ⥤ TotalPtCat C where
  obj P := ⟨B, P⟩
  map f := ⟨f.hom, 𝟙 B, by simp, by simp⟩

/-- `TotalPtCat.isoMk` from a fiber isomorphism in `PtCat B`. -/
@[expose, simps!]
def fiberIso {B : C} {P Q : PtCat B} (e : P ≅ Q) : ofPtCat P ≅ ofPtCat Q :=
  (fiberIncl B).mapIso e

/-- `TotalPtCat C` inherits a limit of shape `J` whenever `C` has limits of shape `J`. -/
private noncomputable def limitConeOfShape {J : Type*} [Category* J] [HasLimitsOfShape J C]
    (F : J ⥤ TotalPtCat C) : LimitCone F :=
  let limBase := limit (F ⋙ cod C)
  let limDom := limit (F ⋙ dom C)
  let pCone : Cone (F ⋙ cod C) :=
    { pt := limDom
      π :=
        { app j := limit.π (F ⋙ dom C) j ≫ (F.obj j).pt.p
          naturality i j φ :=
            (Category.id_comp _).trans
              ((congrArg (· ≫ (F.obj j).pt.p) (limit.w (F ⋙ dom C) φ).symm).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (limit.π (F ⋙ dom C) i ≫ ·) (F.map φ).w_p).trans
                    (Category.assoc _ _ _).symm))) } }
  let sCone : Cone (F ⋙ dom C) :=
    { pt := limBase
      π :=
        { app j := limit.π (F ⋙ cod C) j ≫ (F.obj j).pt.s
          naturality i j φ :=
            (Category.id_comp _).trans
              ((congrArg (· ≫ (F.obj j).pt.s) (limit.w (F ⋙ cod C) φ).symm).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (limit.π (F ⋙ cod C) i ≫ ·) (F.map φ).w_s.symm).trans
                    (Category.assoc _ _ _).symm))) } }
  let pLim : limDom ⟶ limBase := limit.lift (F ⋙ cod C) pCone
  let sLim : limBase ⟶ limDom := limit.lift (F ⋙ dom C) sCone
  let hsec : sLim ≫ pLim = 𝟙 limBase := limit.hom_ext fun j ↦
    (Category.assoc _ _ _).trans
      ((congrArg (sLim ≫ ·) (limit.lift_π pCone j)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (F.obj j).pt.p) (limit.lift_π sCone j)).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (limit.π (F ⋙ cod C) j ≫ ·) (F.obj j).pt.sec).trans
                ((Category.comp_id _).trans (Category.id_comp _).symm))))))
  { cone :=
      { pt := ⟨limBase, ⟨limDom, pLim, sLim, hsec⟩⟩
        π :=
          { app j :=
              { domHom := limit.π (F ⋙ dom C) j
                baseHom := limit.π (F ⋙ cod C) j
                w_p := (limit.lift_π pCone j).symm
                w_s := limit.lift_π sCone j }
            naturality i j φ := by
              refine hom_ext ?_ ?_
              · exact (Category.id_comp (limit.π (F ⋙ dom C) j)).trans
                  (limit.w (F ⋙ dom C) φ).symm
              · exact (Category.id_comp (limit.π (F ⋙ cod C) j)).trans
                  (limit.w (F ⋙ cod C) φ).symm } }
    isLimit :=
      { lift c :=
          ⟨limit.lift (F ⋙ dom C) ((dom C).mapCone c),
           limit.lift (F ⋙ cod C) ((cod C).mapCone c),
           limit.hom_ext fun j ↦
             (Category.assoc _ _ _).trans
               ((congrArg (_ ≫ ·) (limit.lift_π pCone j)).trans
                 ((Category.assoc _ _ _).symm.trans
                   ((congrArg (· ≫ (F.obj j).pt.p)
                     (limit.lift_π ((dom C).mapCone c) j)).trans
                     ((c.π.app j).w_p.trans
                       ((congrArg (c.pt.pt.p ≫ ·)
                         (limit.lift_π ((cod C).mapCone c) j).symm).trans
                         (Category.assoc _ _ _).symm))))),
           limit.hom_ext fun j ↦
             (Category.assoc _ _ _).trans
               ((congrArg (_ ≫ ·) (limit.lift_π ((dom C).mapCone c) j)).trans
                 ((c.π.app j).w_s.trans
                   ((congrArg (· ≫ (F.obj j).pt.s)
                     (limit.lift_π ((cod C).mapCone c) j).symm).trans
                     ((Category.assoc _ _ _).trans
                       ((congrArg (_ ≫ ·) (limit.lift_π sCone j).symm).trans
                         (Category.assoc _ _ _).symm)))))⟩
        fac c j := hom_ext (limit.lift_π ((dom C).mapCone c) j)
          (limit.lift_π ((cod C).mapCone c) j)
        uniq c m hm := hom_ext
          (limit.hom_ext fun j ↦
            (congrArg Hom.domHom (hm j)).trans (limit.lift_π ((dom C).mapCone c) j).symm)
          (limit.hom_ext fun j ↦
            (congrArg Hom.baseHom (hm j)).trans (limit.lift_π ((cod C).mapCone c) j).symm) } }

instance instHasLimitsOfShape {J : Type*} [Category* J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J (TotalPtCat C) where
  has_limit F := ⟨⟨limitConeOfShape F⟩⟩

instance instHasFiniteLimits [HasFiniteLimits C] : HasFiniteLimits (TotalPtCat C) where
  out _ _ _ := inferInstance

/-- Both `TotalPtCat.dom` and `TotalPtCat.cod` preserve limits of shape `J` whenever `C` has
limits of shape `J`. -/
lemma preservesLimitsOfShape_dom_cod {J : Type*} [Category* J] [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (dom C) ∧ PreservesLimitsOfShape J (cod C) := by
  have hDom : PreservesLimitsOfShape J (dom C) :=
    ⟨fun {F} ↦ preservesLimit_of_preserves_limit_cone (limitConeOfShape F).isLimit
      (IsLimit.ofIsoLimit (limit.isLimit (F ⋙ dom C))
        (Cone.ext (Iso.refl _) (fun j ↦ (Category.id_comp _).symm)))⟩
  have hCod : PreservesLimitsOfShape J (cod C) :=
    ⟨fun {F} ↦ preservesLimit_of_preserves_limit_cone (limitConeOfShape F).isLimit
      (IsLimit.ofIsoLimit (limit.isLimit (F ⋙ cod C))
        (Cone.ext (Iso.refl _) (fun j ↦ (Category.id_comp _).symm)))⟩
  exact ⟨hDom, hCod⟩

end TotalPtCat

end TotalCategoryOfPoints

section LACCAndSProtomodular

variable (C : Type u) [Category.{v} C]

/-- A finitely complete category `C` is locally algebraically cartesian closed (LACC) if for every
morphism `h : X ⟶ Y`, the pullback change-of-base functor `PtCat.pullback h : PtCat Y ⥤ PtCat X`
admits a right adjoint. -/
def IsLACC [HasFiniteLimits C] : Prop :=
  ∀ ⦃X Y : C⦄ (h : X ⟶ Y), (PtCat.pullback h).IsLeftAdjoint

@[simp, grind =]
lemma isLACC_iff [HasFiniteLimits C] :
    IsLACC C ↔ ∀ ⦃X Y : C⦄ (h : X ⟶ Y), (PtCat.pullback h).IsLeftAdjoint := Iff.rfl

/-- A class `S` of points in `C`, closed under isomorphism in each fiber `PtCat B` and stable under
pullback along arbitrary morphisms in `C`. -/
structure PointClass [HasPullbacks C] where
  /-- Membership predicate on points `P : PtCat B`. -/
  mem : ∀ ⦃B : C⦄, PtCat B → Prop
  /-- Closure under isomorphism in `PtCat B`. -/
  iso_closed : ∀ ⦃B : C⦄ {P Q : PtCat B}, (P ≅ Q) → mem P → mem Q
  /-- Stability under pullback change of base along any morphism `g : E ⟶ B`. -/
  pullback_stable : ∀ ⦃E B : C⦄ (g : E ⟶ B) {P : PtCat B},
    mem P → mem ((PtCat.pullback g).obj P)

variable {C}

namespace PointClass

/-- Membership of `P : PtCat B` in a `PointClass C` transfers across fiber isomorphisms. -/
lemma mem_of_iso [HasPullbacks C] (S : PointClass C) {B : C} {P Q : PtCat B}
    (e : P ≅ Q) (hP : S.mem P) : S.mem Q :=
  S.iso_closed e hP

/-- View a `PointClass C` as an `ObjectProperty (TotalPtCat C)`. -/
@[expose]
def toObjectProperty [HasPullbacks C] (S : PointClass C) : ObjectProperty (TotalPtCat C) :=
  fun P ↦ S.mem P.pt

@[simp, grind =]
lemma toObjectProperty_iff [HasPullbacks C] (S : PointClass C) (P : TotalPtCat C) :
    S.toObjectProperty P ↔ S.mem P.pt := Iff.rfl

/-- View the restriction of `S` to a fiber `PtCat B` as an `ObjectProperty (PtCat B)`. -/
@[expose]
def fiberProperty [HasPullbacks C] (S : PointClass C) (B : C) : ObjectProperty (PtCat B) :=
  fun P ↦ S.mem P

@[simp, grind =]
lemma fiberProperty_iff [HasPullbacks C] (S : PointClass C) {B : C} (P : PtCat B) :
    S.fiberProperty B P ↔ S.mem P := Iff.rfl

instance instIsClosedUnderIsoFiber [HasPullbacks C] (S : PointClass C) (B : C) :
    (S.fiberProperty B).IsClosedUnderIsomorphisms where
  of_iso e h := S.iso_closed e h

end PointClass

/-- The fiber category `S-Pt_B(C)` of points over `B` belonging to `S`. -/
abbrev SPtCat [HasPullbacks C] (S : PointClass C) (B : C) :=
  (S.fiberProperty B).FullSubcategory

/-- The total category `S-Pt(C)` of points belonging to `S`. -/
abbrev STotalPtCat [HasPullbacks C] (S : PointClass C) :=
  S.toObjectProperty.FullSubcategory

namespace SPtCat

variable [HasPullbacks C] (S : PointClass C)

/-- Pullback change-of-base functor `h* : S-Pt_Y(C) ⥤ S-Pt_X(C)` along `h : X ⟶ Y`. -/
@[expose]
noncomputable def pullback {X Y : C} (h : X ⟶ Y) : SPtCat S Y ⥤ SPtCat S X where
  obj P := ⟨(PtCat.pullback h).obj P.obj, S.pullback_stable h P.property⟩
  map f := ObjectProperty.homMk ((PtCat.pullback h).map f.hom)
  map_id P := ObjectProperty.hom_ext _ ((PtCat.pullback h).map_id P.obj)
  map_comp f g := ObjectProperty.hom_ext _ ((PtCat.pullback h).map_comp f.hom g.hom)

@[simp]
lemma pullback_obj_obj {X Y : C} (h : X ⟶ Y) (P : SPtCat S Y) :
    ((pullback S h).obj P).obj = (PtCat.pullback h).obj P.obj := rfl

@[simp]
lemma pullback_map_hom {X Y : C} (h : X ⟶ Y) {P Q : SPtCat S Y} (f : P ⟶ Q) :
    ((pullback S h).map f).hom = (PtCat.pullback h).map f.hom := rfl

/-- Construct an object of `SPtCat S B` from `P : PtCat B` and `hP : S.mem P`. -/
@[expose, simps]
def mk {B : C} (P : PtCat B) (hP : S.mem P) : SPtCat S B := ⟨P, hP⟩

end SPtCat

/-- A point `P : PtCat B` in a category with pullbacks is a *strong point* if in every pullback
diagram of `P.p` along `g : E ⟶ B`, the pair `(pullback.fst P.p g, P.s)` is jointly strongly
(extremally) epimorphic into `P.obj`. -/
def IsStrongPoint [HasPullbacks C] {B : C} (P : PtCat B) : Prop :=
  ∀ ⦃E : C⦄ (g : E ⟶ B), IsJointlyStronglyEpi (Limits.pullback.fst P.p g) P.s

@[simp, grind =]
lemma isStrongPoint_iff [HasPullbacks C] {B : C} (P : PtCat B) :
    IsStrongPoint P ↔ ∀ ⦃E : C⦄ (g : E ⟶ B), IsJointlyStronglyEpi (Limits.pullback.fst P.p g) P.s :=
  Iff.rfl

/-- In a pointed category with kernels and pullbacks, a point `P : PtCat B` is strong whenever its
kernel `k` and section `P.s` are jointly strongly epimorphic. -/
lemma isStrongPoint_of_kernel_section [HasZeroMorphisms C] [HasPullbacks C]
    {B : C} (P : PtCat B) {K : C} (k : K ⟶ P.obj) (hk_w : k ≫ P.p = 0)
    (hJoint : IsJointlyStronglyEpi k P.s) : IsStrongPoint P := by
  intro E g M m _ ⟨u, hu⟩ ⟨v, hv⟩
  let l : K ⟶ Limits.pullback P.p g := Limits.pullback.lift k 0 (by simp [hk_w])
  have hl : l ≫ Limits.pullback.fst P.p g = k := Limits.pullback.lift_fst _ _ _
  exact hJoint m ⟨l ≫ u, by rw [Category.assoc, hu, hl]⟩ ⟨v, hv⟩

/-- Helper establishing `ObjectProperty.IsClosedUnderFiniteLimits` from closure under
isomorphisms, terminal objects, binary products, and equalizers. -/
lemma isClosedUnderFiniteLimits_of_terminal_prod_equalizer
    {D : Type u} [Category.{v} D] [HasFiniteLimits D] (P : ObjectProperty D)
    [P.IsClosedUnderIsomorphisms]
    (hTerm : P (⊤_ D))
    (hProd : ∀ X Y : D, P X → P Y → P (X ⨯ Y))
    (hEq : ∀ ⦃X Y : D⦄ (f g : X ⟶ Y), P X → P Y → P (equalizer f g)) :
    P.IsClosedUnderFiniteLimits := by
  have hEmpty : P.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) :=
    ⟨by
      rintro X ⟨p⟩
      have hX : IsTerminal X :=
        (IsLimit.equivOfNatIsoOfIso p.diag.uniqueFromEmpty p.cone (asEmptyCone X)
          (Cone.ext (Iso.refl _) (by rintro ⟨⟨⟩⟩))).1 p.isLimit
      exact P.prop_of_iso (IsLimit.conePointUniqueUpToIso terminalIsTerminal hX) hTerm⟩
  have hBin : P.IsClosedUnderBinaryProducts :=
    ⟨by
      rintro X ⟨p⟩
      have he := IsLimit.conePointUniqueUpToIso
        (limit.isLimit (pair (p.diag.obj ⟨.left⟩) (p.diag.obj ⟨.right⟩)))
        ((IsLimit.equivOfNatIsoOfIso (diagramIsoPair p.diag) _ _
          (Cone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp))).1 p.isLimit)
      exact P.prop_of_iso he (hProd _ _ (p.prop_diag_obj ⟨.left⟩) (p.prop_diag_obj ⟨.right⟩))⟩
  have hFinProd : P.IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
  have hEqualizer : P.IsClosedUnderLimitsOfShape WalkingParallelPair :=
    ⟨by
      rintro X ⟨p⟩
      let f := p.diag.map WalkingParallelPairHom.left
      let g := p.diag.map WalkingParallelPairHom.right
      have he := IsLimit.conePointUniqueUpToIso
        (limit.isLimit (parallelPair f g))
        ((IsLimit.equivOfNatIsoOfIso (diagramIsoParallelPair p.diag) _ _
          (Cone.ext (Iso.refl _) (by rintro (_ | _) <;> simp))).1 p.isLimit)
      exact P.prop_of_iso he (hEq f g (p.prop_diag_obj .zero) (p.prop_diag_obj .one))⟩
  have := hasFiniteProducts_of_has_binary_and_terminal (C := P.FullSubcategory)
  have := hasFiniteLimits_of_hasEqualizers_and_finite_products (C := P.FullSubcategory)
  have := PreservesFiniteProducts.of_preserves_binary_and_terminal P.ι
  have := preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts P.ι
  exact ⟨fun J _ _ ↦ P.isClosedUnderLimitsOfShape_of_preservesLimitsOfShape_ι J⟩

/-- A finitely complete category `C` is *$S$-protomodular* with respect to a pullback-stable class
`S` of points if every point in `S` is strong and `S-Pt(C)` is closed under finite limits in
`Pt(C)`. -/
def IsSProtomodular (C : Type u) [Category.{v} C] [HasFiniteLimits C] (S : PointClass C) : Prop :=
  (∀ ⦃B : C⦄ (P : PtCat B), S.mem P → IsStrongPoint P) ∧
    S.toObjectProperty.IsClosedUnderFiniteLimits

@[simp, grind =]
lemma isSProtomodular_iff (C : Type u) [Category.{v} C] [HasFiniteLimits C] (S : PointClass C) :
    IsSProtomodular C S ↔
      (∀ ⦃B : C⦄ (P : PtCat B), S.mem P → IsStrongPoint P) ∧
        S.toObjectProperty.IsClosedUnderFiniteLimits :=
  Iff.rfl

/-- An $S$-protomodular category `C` is *$S$-locally algebraically cartesian closed* ($S$-LACC) if
for every morphism `h : X ⟶ Y`, the change-of-base functor `h* : S-Pt_Y(C) ⥤ S-Pt_X(C)` admits a
right adjoint. -/
def IsSLACC (C : Type u) [Category.{v} C] [HasFiniteLimits C] (S : PointClass C) : Prop :=
  IsSProtomodular C S ∧ ∀ ⦃X Y : C⦄ (h : X ⟶ Y), (SPtCat.pullback S h).IsLeftAdjoint

@[simp, grind =]
lemma isSLACC_iff (C : Type u) [Category.{v} C] [HasFiniteLimits C] (S : PointClass C) :
    IsSLACC C S ↔
      IsSProtomodular C S ∧ ∀ ⦃X Y : C⦄ (h : X ⟶ Y), (SPtCat.pullback S h).IsLeftAdjoint :=
  Iff.rfl

/-- In any finitely complete $S$-protomodular category `C`, the change-of-base functors
`SPtCat.pullback S h : SPtCat S Y ⥤ SPtCat S X` are conservative (`ReflectsIsomorphisms`). -/
theorem isSProtomodular_reflectsIsomorphisms_pullback {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] {S : PointClass C}
    (hS : IsSProtomodular C S) {X Y : C} (h : X ⟶ Y) :
    (SPtCat.pullback S h).ReflectsIsomorphisms where
  reflects {P Q} u hu := by
    let φ : Limits.pullback P.obj.p h ⟶ Limits.pullback Q.obj.p h :=
      ((PtCat.pullback h).map u.hom).hom
    have hφ : IsIso φ :=
      inferInstanceAs (IsIso
        (((S.fiberProperty X).ι ⋙ PtCat.forget X).map ((SPtCat.pullback S h).map u)))
    have hφ_fst :
        φ ≫ Limits.pullback.fst Q.obj.p h = Limits.pullback.fst P.obj.p h ≫ u.hom.hom := by
      dsimp [φ]
      rw [PtCat.pullback_map_hom, Limits.pullback.lift_fst]
    have hφ_snd : φ ≫ Limits.pullback.snd Q.obj.p h = Limits.pullback.snd P.obj.p h := by
      dsimp [φ]
      rw [PtCat.pullback_map_hom, Limits.pullback.lift_snd]
    have hMono : Mono u.hom.hom := by
      let P' : TotalPtCat C := ⟨Y, P.obj⟩
      let Q' : TotalPtCat C := ⟨Y, Q.obj⟩
      let u' : P' ⟶ Q' := (TotalPtCat.fiberIncl Y).map u.hom
      let E : TotalPtCat C := Limits.pullback u' u'
      let π₁ : E ⟶ P' := Limits.pullback.fst u' u'
      let π₂ : E ⟶ P' := Limits.pullback.snd u' u'
      let p₁ : E.pt.obj ⟶ P.obj.obj := π₁.domHom
      let p₂ : E.pt.obj ⟶ P.obj.obj := π₂.domHom
      let b₁ : E.base ⟶ Y := π₁.baseHom
      let b₂ : E.base ⟶ Y := π₂.baseHom
      have hp₁_p : p₁ ≫ P.obj.p = E.pt.p ≫ b₁ := π₁.w_p
      have hp₂_p : p₂ ≫ P.obj.p = E.pt.p ≫ b₂ := π₂.w_p
      have hp₁_s : E.pt.s ≫ p₁ = b₁ ≫ P.obj.s := π₁.w_s
      have hp₂_s : E.pt.s ≫ p₂ = b₂ ≫ P.obj.s := π₂.w_s
      have _ : S.toObjectProperty.IsClosedUnderFiniteLimits := hS.2
      have _ : S.toObjectProperty.IsClosedUnderLimitsOfShape WalkingCospan :=
        ObjectProperty.IsClosedUnderFiniteLimits.isClosedUnderLimitsOfShape WalkingCospan
      have hE : S.mem E.pt := by
        refine S.toObjectProperty.prop_limit (cospan u' u') fun j ↦ ?_
        cases j with
        | none => exact Q.property
        | some j =>
          cases j with
          | left => exact P.property
          | right => exact P.property
      have hbase_eq : b₁ = b₂ := by
        have hcond :=
          congrArg TotalPtCat.Hom.baseHom (Limits.pullback.condition (f := u') (g := u'))
        change b₁ ≫ 𝟙 Y = b₂ ≫ 𝟙 Y at hcond
        simpa only [Category.comp_id] using hcond
      have hdom_cond : p₁ ≫ u.hom.hom = p₂ ≫ u.hom.hom :=
        congrArg TotalPtCat.Hom.domHom (Limits.pullback.condition (f := u') (g := u'))
      let δ : P' ⟶ E := Limits.pullback.lift (𝟙 P') (𝟙 P') rfl
      have hδ₁ : δ.baseHom ≫ b₁ = 𝟙 Y := by
        simpa [δ, b₁, π₁, P'] using
          congrArg TotalPtCat.Hom.baseHom (Limits.pullback.lift_fst (𝟙 P') (𝟙 P') rfl)
      have hδ₂ : δ.baseHom ≫ b₂ = 𝟙 Y := by
        simpa [δ, b₂, π₂, P'] using
          congrArg TotalPtCat.Hom.baseHom (Limits.pullback.lift_snd (𝟙 P') (𝟙 P') rfl)
      let h' : X ⟶ E.base := h ≫ δ.baseHom
      have hh'₁ : h' ≫ b₁ = h := by rw [Category.assoc, hδ₁, Category.comp_id]
      have hh'₂ : h' ≫ b₂ = h := by rw [Category.assoc, hδ₂, Category.comp_id]
      let m : equalizer p₁ p₂ ⟶ E.pt.obj := equalizer.ι p₁ p₂
      have hm_iso : IsIso m := by
        apply hS.1 E.pt hE h' m
        · let a : Limits.pullback E.pt.p h' ⟶ E.pt.obj := Limits.pullback.fst E.pt.p h'
          let b : Limits.pullback E.pt.p h' ⟶ X := Limits.pullback.snd E.pt.p h'
          have ha_eq : a ≫ p₁ = a ≫ p₂ := by
            let f₁ : Limits.pullback E.pt.p h' ⟶ Limits.pullback P.obj.p h :=
              Limits.pullback.lift (a ≫ p₁) b (by
                rw [Category.assoc, hp₁_p, ← Category.assoc, Limits.pullback.condition,
                  Category.assoc, hh'₁])
            let f₂ : Limits.pullback E.pt.p h' ⟶ Limits.pullback P.obj.p h :=
              Limits.pullback.lift (a ≫ p₂) b (by
                rw [Category.assoc, hp₂_p, ← Category.assoc, Limits.pullback.condition,
                  Category.assoc, hh'₂])
            have hf_eq : f₁ ≫ φ = f₂ ≫ φ := by
              refine Limits.pullback.hom_ext ?_ ?_
              · rw [Category.assoc, hφ_fst, ← Category.assoc, Limits.pullback.lift_fst,
                  Category.assoc f₂ φ, hφ_fst, ← Category.assoc, Limits.pullback.lift_fst,
                  Category.assoc, Category.assoc, hdom_cond]
              · rw [Category.assoc, hφ_snd, Limits.pullback.lift_snd,
                  Category.assoc, hφ_snd, Limits.pullback.lift_snd]
            have hf : f₁ = f₂ := (cancel_mono φ).mp hf_eq
            calc a ≫ p₁ = f₁ ≫ Limits.pullback.fst P.obj.p h :=
                  (Limits.pullback.lift_fst _ _ _).symm
              _ = f₂ ≫ Limits.pullback.fst P.obj.p h := congrArg (· ≫ _) hf
              _ = a ≫ p₂ := Limits.pullback.lift_fst _ _ _
          exact ⟨equalizer.lift a ha_eq, equalizer.lift_ι a ha_eq⟩
        · have hs_eq : E.pt.s ≫ p₁ = E.pt.s ≫ p₂ := by
            rw [hp₁_s, hp₂_s, hbase_eq]
          exact ⟨equalizer.lift E.pt.s hs_eq, equalizer.lift_ι E.pt.s hs_eq⟩
      have hπ_eq : p₁ = p₂ :=
        (cancel_epi m).mp (equalizer.condition p₁ p₂)
      have _ : PreservesLimitsOfShape WalkingCospan (TotalPtCat.dom C) :=
        (TotalPtCat.preservesLimitsOfShape_dom_cod (C := C) (J := WalkingCospan)).1
      let hLimDom : IsLimit ((TotalPtCat.dom C).mapCone (limit.cone (cospan u' u'))) :=
        isLimitOfPreserves (TotalPtCat.dom C) (limit.isLimit (cospan u' u'))
      refine ⟨fun {W} g₁ g₂ hg ↦ ?_⟩
      let cW : Cone (cospan u' u' ⋙ TotalPtCat.dom C) :=
        { pt := W
          π :=
            { app := fun j ↦ match j with
                | none => g₁ ≫ u.hom.hom
                | some .left => g₁
                | some .right => g₂
              naturality := by
                rintro (_ | (_ | _)) (_ | (_ | _)) f <;> cases f
                · exact (Category.id_comp _).trans (Category.comp_id _).symm
                · exact Category.id_comp _
                · exact (Category.id_comp _).trans (Category.comp_id _).symm
                · exact (Category.id_comp _).trans hg
                · exact (Category.id_comp _).trans (Category.comp_id _).symm } }
      let l : W ⟶ E.pt.obj := hLimDom.lift cW
      have hl₁ : l ≫ p₁ = g₁ := hLimDom.fac cW (some .left)
      have hl₂ : l ≫ p₂ = g₂ := hLimDom.fac cW (some .right)
      calc g₁ = l ≫ p₁ := hl₁.symm
        _ = l ≫ p₂ := by rw [hπ_eq]
        _ = g₂ := hl₂
    have hu_hom_iso : IsIso u.hom.hom := by
      apply hS.1 Q.obj Q.property h u.hom.hom
      · exact ⟨inv φ ≫ Limits.pullback.fst P.obj.p h, by
          rw [Category.assoc, ← hφ_fst, IsIso.inv_hom_id_assoc]⟩
      · exact ⟨P.obj.s, u.hom.w_s⟩
    have _ : IsIso ((S.fiberProperty Y).ι.map u) :=
      @PtCat.isIso_of_isIso_hom _ _ _ _ _ u.hom hu_hom_iso
    exact isIso_of_fully_faithful (S.fiberProperty Y).ι u

end LACCAndSProtomodular

section SActionRepresentability

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasPullbacks C]

/-- A split extension `0 → X → A ⇄ B → 0` belonging to a class `S` of points. -/
@[ext]
structure SSplitExtOverCat (S : PointClass C) (B X : C) where
  /-- The underlying split extension of `B` by `X`. -/
  toSplitExtOverCat : SplitExtOverCat B X
  /-- Witness that the underlying point `(A, α, β)` belongs to `S`. -/
  mem_S : S.mem toSplitExtOverCat.toPtCat

namespace SSplitExtOverCat

variable {S : PointClass C}

/-- Morphisms in `SSplitExtOverCat S B X` are morphisms of the underlying `SplitExtOverCat B X`. -/
@[simps]
instance instCategory (S : PointClass C) (B X : C) : Category (SSplitExtOverCat S B X) where
  Hom E₁ E₂ := E₁.toSplitExtOverCat ⟶ E₂.toSplitExtOverCat
  id E := 𝟙 E.toSplitExtOverCat
  comp f g := f ≫ g

/-- Pull back a split extension in `S` along `f : B' ⟶ B`, landing again in `S`. -/
@[expose]
noncomputable def pullbackObj {B' B X : C} (f : B' ⟶ B) (E : SSplitExtOverCat S B X) :
    SSplitExtOverCat S B' X where
  toSplitExtOverCat := SplitExtOverCat.pullbackObj f E.toSplitExtOverCat
  mem_S := by
    have hIso : SplitExtOverCat.toPtCat (SplitExtOverCat.pullbackObj f E.toSplitExtOverCat) ≅
        (PtCat.pullback f).obj E.toSplitExtOverCat.toPtCat :=
      PtCat.isoMk (Iso.refl _) (Category.id_comp _) (Category.comp_id _)
    exact S.iso_closed hIso (S.pullback_stable f E.mem_S)

end SSplitExtOverCat

/-- Equivalence relation identifying isomorphic split extensions in `SSplitExtOverCat S B X`. -/
@[expose]
def sSplitExtOverSetoid (S : PointClass C) (B X : C) : Setoid (SSplitExtOverCat S B X) where
  r E₁ E₂ := Nonempty (E₁.toSplitExtOverCat ≅ E₂.toSplitExtOverCat)
  iseqv := ⟨fun E ↦ ⟨Iso.refl E.toSplitExtOverCat⟩,
    fun h ↦ Nonempty.map Iso.symm h,
    fun h₁ h₂ ↦ Nonempty.map2 Iso.trans h₁ h₂⟩

/-- Isomorphism classes of split extensions of `B` by `X` belonging to `S`. -/
@[expose]
def SSplExtObj (S : PointClass C) (B X : C) : Type (max u v) :=
  Quotient (sSplitExtOverSetoid S B X)

namespace SSplExtObj

/-- Construct an isomorphism class in `SSplExtObj S B X` from `E : SSplitExtOverCat S B X`. -/
@[expose]
def mk {S : PointClass C} {B X : C} (E : SSplitExtOverCat S B X) : SSplExtObj S B X :=
  Quotient.mk (sSplitExtOverSetoid S B X) E

/-- Induction principle on `SSplExtObj S B X`. -/
lemma ind {S : PointClass C} {B X : C} {motive : SSplExtObj S B X → Prop}
    (h : ∀ E : SSplitExtOverCat S B X, motive (mk E)) (x : SSplExtObj S B X) : motive x :=
  Quotient.ind h x

@[simp, grind =]
lemma mk_eq_mk_iff {S : PointClass C} {B X : C} {E₁ E₂ : SSplitExtOverCat S B X} :
    mk E₁ = mk E₂ ↔ Nonempty (E₁.toSplitExtOverCat ≅ E₂.toSplitExtOverCat) :=
  Quotient.eq (r := sSplitExtOverSetoid S B X)

/-- Pullback change-of-base map `f* : SSplExtObj S B X → SSplExtObj S B' X` along `f : B' ⟶ B`. -/
@[expose]
noncomputable def pullbackMap (S : PointClass C) {B' B : C} (f : B' ⟶ B) (X : C) :
    SSplExtObj S B X → SSplExtObj S B' X :=
  Quotient.map (SSplitExtOverCat.pullbackObj f) fun _ _ h ↦
    Nonempty.map (SplitExtOverCat.pullbackFunctor f X).mapIso h

@[simp]
lemma pullbackMap_mk (S : PointClass C) {B' B : C} (f : B' ⟶ B) (X : C)
    (E : SSplitExtOverCat S B X) :
    pullbackMap S f X (mk E) = mk (SSplitExtOverCat.pullbackObj f E) := rfl

lemma pullbackMap_id (S : PointClass C) (B X : C) (x : SSplExtObj S B X) :
    pullbackMap S (𝟙 B) X x = x := by
  induction x using ind with | h E =>
  rw [pullbackMap_mk, mk_eq_mk_iff]
  exact ⟨SplitExtOverCat.pullbackIdIso E.toSplitExtOverCat⟩

lemma pullbackMap_comp (S : PointClass C) {B'' B' B : C} (g : B'' ⟶ B') (f : B' ⟶ B) (X : C)
    (x : SSplExtObj S B X) :
    pullbackMap S (g ≫ f) X x = pullbackMap S g X (pullbackMap S f X x) := by
  induction x using ind with | h E =>
  rw [pullbackMap_mk, pullbackMap_mk, pullbackMap_mk, mk_eq_mk_iff]
  exact ⟨SplitExtOverCat.pullbackCompIso g f E.toSplitExtOverCat⟩

end SSplExtObj

/-- The contravariant functor `S-Pt(-, X) : Cᵒᵖ ⥤ Type (max u v)` sending `B` to isomorphism
classes of split extensions in `S` with codomain `B` and kernel `X`. -/
@[expose, simps]
noncomputable def sSplExtFunctor (S : PointClass C) (X : C) : Cᵒᵖ ⥤ Type (max u v) where
  obj B := SSplExtObj S (unop B) X
  map f := TypeCat.ofHom (SSplExtObj.pullbackMap S f.unop X)
  map_id _ := ConcreteCategory.hom_ext _ _ (SSplExtObj.pullbackMap_id S _ X)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (SSplExtObj.pullbackMap_comp S _ _ X)

/-- An $S$-actor representation of `X : C` consists of an object `actor : C` and a natural
bijection `SSplExtObj S B X ≃ (B ⟶ actor)` compatible with pullback change of base. -/
structure SActorRep (S : PointClass C) (X : C) where
  /-- The representing object `[X]` for split extensions in `S` with kernel `X`. -/
  actor : C
  /-- Natural bijection `S-Pt(B, X) ≃ (B ⟶ actor)`. -/
  equiv : ∀ B : C, SSplExtObj S B X ≃ (B ⟶ actor)
  /-- Naturality with respect to pullback change of base along `f : B' ⟶ B`. -/
  equiv_pullback : ∀ {B' B : C} (f : B' ⟶ B) (x : SSplExtObj S B X),
    equiv B' (SSplExtObj.pullbackMap S f X x) = f ≫ equiv B x

attribute [local simp] SActorRep.equiv_pullback

namespace SActorRep

/-- An `SActorRep S X` yields a natural isomorphism `sSplExtFunctor S X ≅ yoneda.obj R.actor ⋙
uliftFunctor`. -/
@[expose]
noncomputable def toNatIso {S : PointClass C} {X : C} (R : SActorRep S X) :
    sSplExtFunctor S X ≅ yoneda.obj R.actor ⋙ uliftFunctor.{u, v} :=
  NatIso.ofComponents
    (fun B ↦ ⟨TypeCat.ofHom (fun x ↦ ULift.up (R.equiv (unop B) x)),
      TypeCat.ofHom (fun y ↦ (R.equiv (unop B)).symm y.down),
      by ext x; exact (R.equiv (unop B)).symm_apply_apply x,
      by ext ⟨y⟩; exact congr_arg ULift.up ((R.equiv (unop B)).apply_symm_apply y)⟩)
    (fun f ↦ by ext x; exact congr_arg ULift.up (R.equiv_pullback f.unop x))

end SActorRep

/-- An object `X : C` admits an $S$-actor if `sSplExtFunctor S X` is representable. -/
def HasSActorObj (S : PointClass C) (X : C) : Prop := Nonempty (SActorRep S X)

@[simp, grind =]
lemma hasSActorObj_iff (S : PointClass C) (X : C) :
    HasSActorObj S X ↔ Nonempty (SActorRep S X) := Iff.rfl

end SActionRepresentability

/-- A pointed category `C` with finite limits is *$S$-action representable* if `C` is
$S$-protomodular and every object `X : C` admits an $S$-actor representing `sSplExtFunctor S X`. -/
def IsSActionRepresentable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasFiniteLimits C] (S : PointClass C) : Prop :=
  IsSProtomodular C S ∧ ∀ X : C, HasSActorObj S X

@[simp, grind =]
lemma isSActionRepresentable_iff {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasFiniteLimits C] (S : PointClass C) :
    IsSActionRepresentable C S ↔ IsSProtomodular C S ∧ ∀ X : C, HasSActorObj S X := Iff.rfl

section AllPointsAndSchreier

/-- The class `S` consisting of **all** points in a category `C` with pullbacks. -/
@[expose]
def allPointClass (C : Type u) [Category.{v} C] [HasPullbacks C] : PointClass C where
  mem _ _ := True
  iso_closed := fun ⦃_⦄ {_ _} _ h ↦ h
  pullback_stable := fun ⦃_ _⦄ _ {_} h ↦ h

@[simp, grind =]
lemma allPointClass_mem {C : Type u} [Category.{v} C] [HasPullbacks C] {B : C} (P : PtCat B) :
    (allPointClass C).mem P ↔ True := Iff.rfl

/-- Every Bourn-protomodular category with finite limits is $S$-protomodular with respect to the
class `allPointClass C` of all points. -/
theorem isSProtomodular_allPointClass_of_isBournProtomodular {C : Type u} [Category.{v} C]
    [HasFiniteLimits C] (hC : IsBournProtomodular C) :
    IsSProtomodular C (allPointClass C) := by
  have _ : (allPointClass C).toObjectProperty.IsClosedUnderIsomorphisms :=
    ⟨fun _ _ ↦ trivial⟩
  refine ⟨fun B P _ E g M m hm ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_,
    isClosedUnderFiniteLimits_of_terminal_prod_equalizer (allPointClass C).toObjectProperty
      trivial (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ ↦ trivial)⟩
  let M_pt : PtCat B := ⟨M, m ≫ P.p, v, by rw [← Category.assoc, hv, P.sec]⟩
  let μ : M_pt ⟶ P := ⟨m, rfl, hv⟩
  let σ : Limits.pullback P.p g ⟶ Limits.pullback M_pt.p g :=
    Limits.pullback.lift u (Limits.pullback.snd P.p g)
      (by dsimp [M_pt]; rw [← Category.assoc, hu, Limits.pullback.condition])
  let liftMor : Limits.pullback M_pt.p g ⟶ Limits.pullback P.p g :=
    Limits.pullback.lift (Limits.pullback.fst M_pt.p g ≫ μ.hom) (Limits.pullback.snd M_pt.p g)
      (by rw [Category.assoc, μ.w_p, Limits.pullback.condition])
  have hIsIsoLift : IsIso liftMor := by
    refine ⟨⟨σ, Limits.pullback.hom_ext ?_ ?_, Limits.pullback.hom_ext ?_ ?_⟩⟩
    · apply (cancel_mono m).mp
      simp [liftMor, μ, σ, hu]
    · simp [liftMor, σ]
    · simp [liftMor, μ, σ, hu]
    · simp [liftMor, σ]
  have hIsIsoPull : IsIso (((PtCat.pullback g).map μ).hom) := hIsIsoLift
  have _ : IsIso ((PtCat.pullback g).map μ) :=
    @PtCat.isIso_of_isIso_hom _ _ _ _ _ ((PtCat.pullback g).map μ) hIsIsoPull
  have _ : (PtCat.pullback g).ReflectsIsomorphisms := hC g
  have _ : IsIso μ := isIso_of_reflects_iso μ (PtCat.pullback g)
  exact inferInstanceAs (IsIso ((PtCat.forget B).map μ))

/-- Every pointed protomodular category with finite limits is $S$-protomodular with respect to the
class `allPointClass C` of all points. -/
theorem isSProtomodular_allPointClass_of_isProtomodular {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasFiniteLimits C] (hC : IsProtomodular C) :
    IsSProtomodular C (allPointClass C) :=
  isSProtomodular_allPointClass_of_isBournProtomodular hC.isBournProtomodular

/-- In a pointed category with finite limits satisfying `IsProtomodular C`, $S$-action
representability for `allPointClass C` is equivalent to Borceux--Janelidze--Kelly action
representability (`CategoryTheory.IsActionRepresentable C`). -/
theorem isSActionRepresentable_allPointClass_iff {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [HasFiniteLimits C]
    (hProto : IsProtomodular C) :
    IsSActionRepresentable C (allPointClass C) ↔ IsActionRepresentable C := by
  rw [isSActionRepresentable_iff, isActionRepresentable_iff]
  refine ⟨fun ⟨_, hAct⟩ X ↦ ?_, fun hAct ↦ ⟨isSProtomodular_allPointClass_of_isProtomodular hProto,
    fun X ↦ ?_⟩⟩
  · obtain ⟨R⟩ := (hasSActorObj_iff (allPointClass C) X).mp (hAct X)
    let eB (B : C) : SplExtObj B X ≃ SSplExtObj (allPointClass C) B X :=
      { toFun := Quotient.lift (fun E ↦ SSplExtObj.mk ⟨E, trivial⟩) fun _ _ ⟨i⟩ ↦
          SSplExtObj.mk_eq_mk_iff.mpr ⟨i⟩
        invFun := Quotient.lift (fun E ↦ SplExtObj.mk E.toSplitExtOverCat) fun _ _ ⟨i⟩ ↦
          SplExtObj.mk_eq_mk_iff.mpr ⟨i⟩
        left_inv x := by induction x using SplExtObj.ind; rfl
        right_inv x := by induction x using SSplExtObj.ind; rfl }
    refine (hasActorObj_iff X).mpr ⟨{
      actor := R.actor
      equiv B := (eB B).trans (R.equiv B)
      equiv_pullback f x := by
        induction x using SplExtObj.ind with | h E =>
        exact R.equiv_pullback f (SSplExtObj.mk ⟨E, trivial⟩) }⟩
  · obtain ⟨R⟩ := (hasActorObj_iff X).mp (hAct X)
    let eB (B : C) : SSplExtObj (allPointClass C) B X ≃ SplExtObj B X :=
      { toFun := Quotient.lift (fun E ↦ SplExtObj.mk E.toSplitExtOverCat) fun _ _ ⟨i⟩ ↦
          SplExtObj.mk_eq_mk_iff.mpr ⟨i⟩
        invFun := Quotient.lift (fun E ↦ SSplExtObj.mk ⟨E, trivial⟩) fun _ _ ⟨i⟩ ↦
          SSplExtObj.mk_eq_mk_iff.mpr ⟨i⟩
        left_inv x := by induction x using SSplExtObj.ind; rfl
        right_inv x := by induction x using SplExtObj.ind; rfl }
    refine (hasSActorObj_iff (allPointClass C) X).mpr ⟨{
      actor := R.actor
      equiv B := (eB B).trans (R.equiv B)
      equiv_pullback f x := by
        induction x using SSplExtObj.ind with | h E =>
        exact R.equiv_pullback f (SplExtObj.mk E.toSplitExtOverCat) }⟩

section SchreierPoints

open scoped MonCat

/-- A point `P : PtCat B` in `MonCat` is a *Schreier point* if its underlying projection and
section satisfy `MonCat.IsSchreierPoint P.p P.s`. -/
def IsSchreierPtCat {B : MonCat.{u}} (P : PtCat B) : Prop :=
  MonCat.IsSchreierPoint P.p P.s

@[simp, grind =]
lemma isSchreierPtCat_iff {B : MonCat.{u}} (P : PtCat B) :
    IsSchreierPtCat P ↔ MonCat.IsSchreierPoint P.p P.s := Iff.rfl

/-- Elementwise characterization of `IsSchreierPtCat P`: for every `a : P.obj`, there exists a
unique `α` in `MonCat.kerSubmonoid P.p` such that `a = α * P.s (P.p a)`. -/
theorem isSchreierPtCat_iff_unique_ker {B : MonCat.{u}} (P : PtCat B) :
    IsSchreierPtCat P ↔
      ∀ a : P.obj, ∃! α : MonCat.kerSubmonoid P.p, a = (α : P.obj) * P.s (P.p a) := by
  rw [isSchreierPtCat_iff, MonCat.isSchreierPoint_iff_ker]
  refine ⟨fun ⟨_, q, hq, hq_uniq⟩ a ↦ ⟨q a, hq a, fun α hα ↦ ?_⟩,
    fun hall ↦ ⟨P.sec, fun a ↦ (hall a).choose, fun a ↦ (hall a).choose_spec.1,
      fun q' hq' ↦ funext fun a ↦ (hall a).choose_spec.2 (q' a) (hq' a)⟩⟩
  classical
  let q' : P.obj → MonCat.kerObj P.p := fun z ↦ if z = a then α else q z
  have hq' (z : P.obj) : z = MonCat.kerι P.p (q' z) * P.s (P.p z) := by
    by_cases hza : z = a
    · subst hza
      have hq'z : q' z = α := by simp only [q', ↓reduceIte]; rfl
      rw [hq'z]
      exact hα
    · have hq'z : q' z = q z := by simp only [q', hza, ↓reduceIte]
      rw [hq'z]
      exact hq z
  have heq : q' a = q a := congr_fun (hq_uniq q' hq') a
  have hq'a : q' a = α := by simp only [q', ↓reduceIte]; rfl
  exact hq'a.symm.trans heq

private def monCatPowHom {M : MonCat.{u}} (x : M) :
    MonCat.of (ULift.{u} (Multiplicative ℕ)) ⟶ M :=
  MonCat.ofHom ⟨⟨fun n ↦ x ^ Multiplicative.toAdd n.down, pow_zero x⟩,
    fun _ _ ↦ pow_add x _ _⟩

private lemma monCatPowHom_one {M : MonCat.{u}} (x : M) :
    monCatPowHom x (ULift.up (Multiplicative.ofAdd 1)) = x := by
  change x ^ (1 : ℕ) = x
  exact pow_one x

/-- Pullback-stable class `S` of Schreier points in `MonCat`. -/
noncomputable def schreierPointClass : PointClass MonCat.{u} where
  mem _ P := IsSchreierPtCat P
  iso_closed B P Q e hP := by
    rw [isSchreierPtCat_iff_unique_ker] at hP ⊢
    intro b
    have hp_inv (x : Q.obj) : P.p (e.inv.hom x) = Q.p x :=
      ConcreteCategory.congr_hom e.inv.w_p x
    have hp_hom (x : P.obj) : Q.p (e.hom.hom x) = P.p x :=
      ConcreteCategory.congr_hom e.hom.w_p x
    have hs_hom (y : B) : e.hom.hom (P.s y) = Q.s y :=
      ConcreteCategory.congr_hom e.hom.w_s y
    have hs_inv (y : B) : e.inv.hom (Q.s y) = P.s y :=
      ConcreteCategory.congr_hom e.inv.w_s y
    have hinv_hom (x : Q.obj) : e.hom.hom (e.inv.hom x) = x :=
      ConcreteCategory.congr_hom ((PtCat.forget B).mapIso e).inv_hom_id x
    obtain ⟨α₀, hα₀, huniq₀⟩ := hP (e.inv.hom b)
    refine ⟨⟨e.hom.hom α₀.1, by rw [MonCat.mem_kerSubmonoid, hp_hom]; exact α₀.2⟩, ?_, ?_⟩
    · calc b = e.hom.hom (e.inv.hom b) := (hinv_hom b).symm
        _ = e.hom.hom (α₀.1 * P.s (P.p (e.inv.hom b))) := congrArg e.hom.hom hα₀
        _ = e.hom.hom α₀.1 * Q.s (Q.p b) := by rw [map_mul, hp_inv, hs_hom]
    · rintro ⟨β, hβ_ker⟩ hβ
      ext
      have hβ' : e.inv.hom b = e.inv.hom β * P.s (P.p (e.inv.hom b)) := by
        calc e.inv.hom b = e.inv.hom (β * Q.s (Q.p b)) := congrArg e.inv.hom hβ
          _ = e.inv.hom β * P.s (P.p (e.inv.hom b)) := by rw [map_mul, hp_inv, hs_inv]
      have heq := huniq₀ ⟨e.inv.hom β, by rw [MonCat.mem_kerSubmonoid, hp_inv]; exact hβ_ker⟩ hβ'
      calc β = e.hom.hom (e.inv.hom β) := (hinv_hom β).symm
        _ = e.hom.hom α₀.1 := congrArg (fun k : MonCat.kerSubmonoid P.p ↦ e.hom.hom k.1) heq
  pullback_stable E B g P hP := by
    rw [isSchreierPtCat_iff_unique_ker] at hP ⊢
    let Q := (PtCat.pullback g).obj P
    let π₁ : Q.obj ⟶ P.obj := Limits.pullback.fst P.p g
    let π₂ : Q.obj ⟶ E := Limits.pullback.snd P.p g
    have hjoint_inj {z₁ z₂ : Q.obj} (h₁ : π₁ z₁ = π₁ z₂) (h₂ : π₂ z₁ = π₂ z₂) : z₁ = z₂ := by
      have hm : monCatPowHom z₁ = monCatPowHom z₂ := by
        refine Limits.pullback.hom_ext ?_ ?_
        · ext n
          change π₁ (z₁ ^ _) = π₁ (z₂ ^ _)
          rw [map_pow, map_pow, h₁]
        · ext n
          change π₂ (z₁ ^ _) = π₂ (z₂ ^ _)
          rw [map_pow, map_pow, h₂]
      rw [← monCatPowHom_one z₁, ← monCatPowHom_one z₂, hm]
    have hs₁ (e : E) : π₁ (Q.s e) = P.s (g e) :=
      ConcreteCategory.congr_hom (Limits.pullback.lift_fst (g ≫ P.s) (𝟙 E) _) e
    have hs₂ (e : E) : π₂ (Q.s e) = e :=
      ConcreteCategory.congr_hom (Limits.pullback.lift_snd (g ≫ P.s) (𝟙 E) _) e
    intro z
    have hcond : P.p (π₁ z) = g (π₂ z) :=
      ConcreteCategory.congr_hom Limits.pullback.condition z
    obtain ⟨α₀, hα₀, huniq₀⟩ := hP (π₁ z)
    have hlift_w : monCatPowHom α₀.1 ≫ P.p = monCatPowHom (1 : E) ≫ g := by
      ext n
      change P.p (α₀.1 ^ _) = g ((1 : E) ^ _)
      have hα1 : P.p α₀.1 = 1 := α₀.2
      rw [map_pow, hα1, one_pow, one_pow, g.hom.map_one]
    let liftHom := Limits.pullback.lift (monCatPowHom α₀.1) (monCatPowHom (1 : E)) hlift_w
    let αQ : Q.obj := liftHom (ULift.up (Multiplicative.ofAdd 1))
    have hαQ₁ : π₁ αQ = α₀.1 := by
      calc π₁ αQ = (liftHom ≫ π₁) (ULift.up (Multiplicative.ofAdd 1)) := rfl
        _ = monCatPowHom α₀.1 (ULift.up (Multiplicative.ofAdd 1)) := by
            rw [Limits.pullback.lift_fst]
        _ = α₀.1 := monCatPowHom_one α₀.1
    have hαQ₂ : π₂ αQ = 1 := by
      calc π₂ αQ = (liftHom ≫ π₂) (ULift.up (Multiplicative.ofAdd 1)) := rfl
        _ = monCatPowHom (1 : E) (ULift.up (Multiplicative.ofAdd 1)) := by
            rw [Limits.pullback.lift_snd]
        _ = 1 := monCatPowHom_one (1 : E)
    refine ⟨⟨αQ, hαQ₂⟩, ?_, ?_⟩
    · refine hjoint_inj ?_ ?_
      · rw [map_mul, hαQ₁, hs₁ (Q.p z)]
        change π₁ z = α₀.1 * P.s (g (π₂ z))
        rwa [← hcond]
      · rw [map_mul, hαQ₂, one_mul, hs₂ (Q.p z)]
        rfl
    · rintro ⟨β, hβ_ker⟩ hβ
      ext
      have hβ₂ : π₂ β = 1 := hβ_ker
      have hβ₁ : π₁ z = π₁ β * P.s (P.p (π₁ z)) := by
        calc π₁ z = π₁ (β * Q.s (Q.p z)) := congrArg π₁ hβ
          _ = π₁ β * P.s (g (π₂ z)) := by rw [map_mul, hs₁ (Q.p z)]; rfl
          _ = π₁ β * P.s (P.p (π₁ z)) := by rw [hcond]
      have hβ_kerP : P.p (π₁ β) = 1 := by
        calc P.p (π₁ β) = g (π₂ β) := ConcreteCategory.congr_hom Limits.pullback.condition β
          _ = g 1 := by rw [hβ₂]
          _ = 1 := g.hom.map_one
      have heq := huniq₀ ⟨π₁ β, hβ_kerP⟩ hβ₁
      refine hjoint_inj ?_ (hβ₂.trans hαQ₂.symm)
      exact (congrArg Subtype.val heq).trans hαQ₁.symm

@[simp, grind =]
lemma schreierPointClass_mem_iff {B : MonCat.{u}} (P : PtCat B) :
    schreierPointClass.mem P ↔ IsSchreierPtCat P :=
  Iff.rfl

end SchreierPoints

end AllPointsAndSchreier

end Papers.arxiv_2602_09241
