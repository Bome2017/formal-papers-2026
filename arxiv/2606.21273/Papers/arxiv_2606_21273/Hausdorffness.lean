module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasileios Aravantinos-Sotiropoulos, Panagis
   Karazeris, Joshua Wrigley, "Locales in presheaf toposes vs. presheaves of locales",
   arXiv:2606.21273 (v1), https://arxiv.org/abs/2606.21273v1. Original paper copyright (c) 2026
   the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.Order.Sublocale
public import Papers.arxiv_2606_21273.FreeInternalFrame
public import Papers.arxiv_2606_21273.PointFreeSeparation

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Closed Internal Locale Morphisms, Internal Coproducts, and Internal Hausdorffness

This module formalizes Section 3.4 (*Hausdorffness*) of *Locales in presheaf toposes vs. presheaves
of locales* (Vasileios Aravantinos-Sotiropoulos, Panagis Karazeris, Joshua Wrigley,
`arXiv:2606.21273v1`) under standard Lean axioms:

1. **Internal closed morphisms and poset-diagram characterization**: A morphism `φ : L ⟶ M` in
   `InternalFrm C` defines a closed map of internal locales (`IsInternalClosedHom φ`) when every
   stagewise frame component `φ_a : L(a) → M(a)` satisfies Frobenius co-reciprocity
   `(φ_a)_*(u ⊔ φ_a v) = (φ_a)_* u ⊔ v`. Because `φ` commutes with `Σ`, its right adjoints form a
   strict natural transformation of poset presheaves, and `IsInternalClosedHom φ` is equivalent to
   commutativity of the internal poset diagram (`isInternalClosedHom_iff_diagram`).
2. **Preservation of closedness by `𝔷`**: Using the componentwise right-adjoint formula on
   `ZCarrier`, if a natural transformation `φ : L ⟶ M` in `Cᵒᵖ ⥤ Frm.{u}` is stagewise closed, then
   every component `(𝔷φ)_a` is closed (`isClosedFrameHom_zMapFrameHom`) and `(zFrmFunctor C).map φ`
   is internally closed (`isInternalClosedHom_zFrmFunctor_map`).
3. **Genuine binary coproducts in `InternalFrm C`**: Over any small category `C` with weak
   pullbacks and any `L, M : InternalFrm C`, we carve out inside `𝔷(L.presheaf ⨿ M.presheaf)` the
   stagewise sublocale `coprodSublocale L M a` enforcing compatibility with `L.sigma` and
   `M.sigma`, prove stability under both `zRestrictFrameHom` and its right adjoint via weak
   pullback Beck–Chevalley, construct the quotient internal frame `internalFrmCoprod L M` with
   injections `internalFrmCoprodInl L M` and `internalFrmCoprodInr L M`, prove the universal
   coproduct property `isColimitInternalFrmCoprod L M`, and register
   `instHasBinaryCoproductsInternalFrm`.
4. **Internal Hausdorffness and `𝔷` of Hausdorff presheaves**: An internal frame `L` is Hausdorff
   (`IsInternalHausdorff L`) when its genuine categorical codiagonal `coprod.desc (𝟙 L) (𝟙 L)` in
   `InternalFrm C` is closed. Combining colimit preservation of `zFrmFunctor C` and evaluation
   functors with `isInternalClosedHom_zFrmFunctor_map`, every presheaf of Hausdorff frames `L`
   has internally Hausdorff free internal frame `𝔷L` (`isInternalHausdorff_zFrm`).
5. **Subobject classifier `Ω` and S. Henry's counterexample**: The subobject classifier
   `sievesInternalFrm C ≅ 𝔷2` is internally Hausdorff (`isInternalHausdorff_sievesInternalFrm`).
   On the two-object poset category `ULift.{u} Bool`, `sievesInternalFrm (ULift.{u} Bool)` is
   internally Hausdorff, whereas its section `Sieve (ULift.up true)` is order-isomorphic to the
   three-element Sierpiński frame `ULift.{u} (Fin 3)` (`sievesBoolTrueOrderIsoFinThree`) and hence
   is not Hausdorff (`exists_isInternalHausdorff_section_not_hausdorff`).

## Main declarations

- `closedDiagramLeftBot`, `closedDiagramTopRight`, `isClosedFrameHom_iff_diagram`,
  `IsInternalClosedHom`, `internalClosedProdPresheaf`, `internalClosedLeftBot`,
  `internalClosedTopRight`, `isInternalClosedHom_iff_diagram`, `isInternalClosedHom_id`,
  `IsInternalClosedHom.comp`, `isInternalClosedHom_of_isIso`,
  `isInternalClosedHom_comp_left_iff`, `isInternalClosedHom_comp_right_iff`,
  `isInternalClosedHom_arrowIso_iff`.
- `val_rightAdjoint_zMapFrameHom`, `isClosedFrameHom_zMapFrameHom`,
  `isInternalClosedHom_zFrmFunctor_map`.
- `IsCoprodCompatible`, `isCoprodCompatible_sInf`, `IsCoprodCompatible.himp`, `coprodSublocale`,
  `IsCoprodCompatible.zRestrict`, `IsCoprodCompatible.rightAdjoint_zRestrict`,
  `coprodSublocaleRestrictMap`, `internalFrmCoprodPresheaf`, `internalFrmCoprodSigma`,
  `internalFrmCoprod`, `internalFrmCoprodQuot`, `internalFrmCoprodInl`, `internalFrmCoprodInr`,
  `internalFrmCoprodDescHom`, `internalFrmCoprodDesc`, `isColimitInternalFrmCoprod`,
  `instHasBinaryCoproductInternalFrm`, `instHasBinaryCoproductsInternalFrm`.
- `IsInternalHausdorff`, `Iso.isInternalHausdorff_iff`, `IsInternalHausdorff.of_iso`,
  `instPreservesColimitsOfSizeZFrmFunctor`, `isColimitMapCoconeZFrmBinaryCofan`, `zCoprodIso`,
  `zCoprodIso_inv_comp_map_desc`, `evalCoprodIso`, `evalCoprodIso_inv_comp_desc_app`,
  `isClosedFrameHom_presheaf_codiag_app_iff`, `isInternalHausdorff_zFrm`.
- `isInternalHausdorff_zBoolConst`, `isInternalHausdorff_sievesInternalFrm`, `boolBotToTopHom`,
  `finThreeOrderIsoSievesBoolTrue`, `sievesBoolTrueOrderIsoFinThree`,
  `not_isHausdorffFrame_sievesInternalFrm_bool_true`,
  `sievesInternalFrm_bool_hausdorff_not_section_hausdorff`,
  `exists_isInternalHausdorff_section_not_hausdorff`.

## Source correspondence

- `internal_frames.tex`:
  - Section 3.4 intro & closedness diagram (lines 839–846): `closedDiagramLeftBot`,
    `closedDiagramTopRight`, `isClosedFrameHom_iff_diagram`, `IsInternalClosedHom`,
    `internalClosedLeftBot`, `internalClosedTopRight`, `isInternalClosedHom_iff_diagram`,
    `IsInternalHausdorff`.
  - Proposition 3.12 (`prop:z_preserves_closedness`, lines 847–853):
    `val_rightAdjoint_zMapFrameHom`, `isClosedFrameHom_zMapFrameHom`,
    `isInternalClosedHom_zFrmFunctor_map`.
  - Binary coproducts in `InternalFrm C` & Proposition 3.13
    (`Prop: sections Hausdorff implies zL Hausdorff`, lines 856–866): `coprodSublocale`,
    `internalFrmCoprod`, `isColimitInternalFrmCoprod`, `instHasBinaryCoproductsInternalFrm`,
    `zCoprodIso`, `evalCoprodIso`, `isInternalHausdorff_zFrm`.
  - Subobject classifier Hausdorffness & Example 3.14 (lines 867–870):
    `isInternalHausdorff_zBoolConst`, `isInternalHausdorff_sievesInternalFrm`,
    `sievesBoolTrueOrderIsoFinThree`, `not_isHausdorffFrame_sievesInternalFrm_bool_true`,
    `sievesInternalFrm_bool_hausdorff_not_section_hausdorff`,
    `exists_isInternalHausdorff_section_not_hausdorff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Papers.arxiv_2606_21273

/-! ### Part 1: Internal closed morphisms and poset-diagram characterization -/

section InternalClosedMorphisms

/-- Left-bottom composite `(u, v) ↦ f_*(u ⊔ f v)` in the poset diagram characterizing closedness of
a frame homomorphism `f : FrameHom L M`. -/
def closedDiagramLeftBot {L M : Type u} [Order.Frame L] [Order.Frame M] (f : FrameHom L M) :
    M × L →o L where
  toFun p := f.rightAdjoint (p.1 ⊔ f p.2)
  monotone' _ _ hp :=
    OrderHomClass.mono f.rightAdjoint (sup_le_sup hp.1 (OrderHomClass.mono f hp.2))

@[simp, grind =] theorem closedDiagramLeftBot_apply {L M : Type u} [Order.Frame L] [Order.Frame M]
    (f : FrameHom L M) (p : M × L) :
    closedDiagramLeftBot f p = f.rightAdjoint (p.1 ⊔ f p.2) := rfl

/-- Top-right composite `(u, v) ↦ f_* u ⊔ v` in the poset diagram characterizing closedness of a
frame homomorphism `f : FrameHom L M`. -/
def closedDiagramTopRight {L M : Type u} [Order.Frame L] [Order.Frame M] (f : FrameHom L M) :
    M × L →o L where
  toFun p := f.rightAdjoint p.1 ⊔ p.2
  monotone' _ _ hp := sup_le_sup (OrderHomClass.mono f.rightAdjoint hp.1) hp.2

@[simp, grind =] theorem closedDiagramTopRight_apply {L M : Type u} [Order.Frame L] [Order.Frame M]
    (f : FrameHom L M) (p : M × L) :
    closedDiagramTopRight f p = f.rightAdjoint p.1 ⊔ p.2 := rfl

/-- Poset-diagram characterization of `IsClosedFrameHom f`: a frame homomorphism `f : FrameHom L M`
defines a closed localic map if and only if `closedDiagramLeftBot f = closedDiagramTopRight f` in
`M × L →o L`. -/
theorem isClosedFrameHom_iff_diagram {L M : Type u} [Order.Frame L] [Order.Frame M]
    (f : FrameHom L M) :
    IsClosedFrameHom f ↔ closedDiagramLeftBot f = closedDiagramTopRight f :=
  ⟨fun h ↦ OrderHom.ext _ _ (funext fun ⟨u, v⟩ ↦ h u v),
   fun h u v ↦ congrArg (fun k : M × L →o L ↦ k (u, v)) h⟩

variable {C : Type u} [SmallCategory C]

/-- A morphism `φ : L ⟶ M` in `InternalFrm C` defines a *closed* morphism of internal locales if
every stagewise frame homomorphism `(φ.natTrans.app (op a)).hom` satisfies `IsClosedFrameHom`. -/
def IsInternalClosedHom {L M : InternalFrm C} (φ : L ⟶ M) : Prop :=
  ∀ a : C, IsClosedFrameHom (φ.natTrans.app (op a)).hom

theorem isInternalClosedHom_def {L M : InternalFrm C} (φ : L ⟶ M) :
    IsInternalClosedHom φ = ∀ a : C, IsClosedFrameHom (φ.natTrans.app (op a)).hom := rfl

@[simp, grind =] theorem isInternalClosedHom_iff {L M : InternalFrm C} {φ : L ⟶ M} :
    IsInternalClosedHom φ ↔ ∀ a : C, IsClosedFrameHom (φ.natTrans.app (op a)).hom := Iff.rfl

/-- Stagewise product poset presheaf `a ↦ M(a) × L(a)` in `Cᵒᵖ ⥤ PartOrd.{u}` associated to two
internal frames `L, M : InternalFrm C`. -/
def internalClosedProdPresheaf (L M : InternalFrm C) : Cᵒᵖ ⥤ PartOrd.{u} where
  obj a := PartOrd.of (M.presheaf.obj a × L.presheaf.obj a)
  map f := PartOrd.ofHom
    { toFun := fun p ↦ ((M.presheaf.map f).hom p.1, (L.presheaf.map f).hom p.2)
      monotone' := fun _ _ hp ↦
        ⟨OrderHomClass.mono (M.presheaf.map f).hom hp.1,
         OrderHomClass.mono (L.presheaf.map f).hom hp.2⟩ }
  map_id a := PartOrd.ext fun ⟨u, v⟩ ↦ Prod.ext
    (ConcreteCategory.congr_hom (C := Frm.{u}) (M.presheaf.map_id a) u)
    (ConcreteCategory.congr_hom (C := Frm.{u}) (L.presheaf.map_id a) v)
  map_comp f g := PartOrd.ext fun ⟨u, v⟩ ↦ Prod.ext
    (ConcreteCategory.congr_hom (C := Frm.{u}) (M.presheaf.map_comp f g) u)
    (ConcreteCategory.congr_hom (C := Frm.{u}) (L.presheaf.map_comp f g) v)

private theorem frameHom_rightAdjoint_eq_supHom {X Y : Frm.{u}} (f : X ⟶ Y) (y : Y) :
    f.hom.rightAdjoint y = (forgetFrmToSupLat.map f).hom.rightAdjoint y :=
  eq_of_forall_le_iff fun _ ↦
    f.hom.le_rightAdjoint_iff.trans (forgetFrmToSupLat.map f).hom.le_rightAdjoint_iff.symm

private theorem internalFrm_rightAdjoint_natural {L M : InternalFrm C} (φ : L ⟶ M)
    {b a : C} (r : b ⟶ a) (u : M.presheaf.obj (op a)) :
    (L.presheaf.map r.op).hom ((φ.natTrans.app (op a)).hom.rightAdjoint u) =
      (φ.natTrans.app (op b)).hom.rightAdjoint ((M.presheaf.map r.op).hom u) := by
  have hnat := (rightAdjointStrictSInf ((toInternalSupLatFunctor C).map φ)).naturality r u
  rw [frameHom_rightAdjoint_eq_supHom, frameHom_rightAdjoint_eq_supHom]
  exact hnat

/-- Left-bottom natural transformation `(u, v) ↦ (φ_a)_*(u ⊔ φ_a v)` in `Cᵒᵖ ⥤ PartOrd.{u}` for an
internal frame morphism `φ : L ⟶ M`. -/
def internalClosedLeftBot {L M : InternalFrm C} (φ : L ⟶ M) :
    internalClosedProdPresheaf L M ⟶
      L.presheaf ⋙ forgetFrmToSupLat ⋙ forgetSupLatToPos where
  app a := PartOrd.ofHom (closedDiagramLeftBot (φ.natTrans.app a).hom)
  naturality {a' b'} r' := by
    rcases a' with ⟨a⟩; rcases b' with ⟨b⟩; rcases r' with ⟨r⟩
    refine PartOrd.ext fun ⟨u, v⟩ ↦ ?_
    let u' : M.presheaf.obj (op b) := (M.presheaf.map r.op).hom u
    let v' : L.presheaf.obj (op b) := (L.presheaf.map r.op).hom v
    change (φ.natTrans.app (op b)).hom.rightAdjoint (u' ⊔ (φ.natTrans.app (op b)).hom v') =
      (L.presheaf.map r.op).hom
        ((φ.natTrans.app (op a)).hom.rightAdjoint (u ⊔ (φ.natTrans.app (op a)).hom v))
    have hφ : (φ.natTrans.app (op b)).hom v' =
        (M.presheaf.map r.op).hom ((φ.natTrans.app (op a)).hom v) :=
      ConcreteCategory.congr_hom (C := Frm.{u}) (φ.natTrans.naturality r.op) v
    rw [internalFrm_rightAdjoint_natural φ r, map_sup (M.presheaf.map r.op).hom, ← hφ]

/-- Top-right natural transformation `(u, v) ↦ (φ_a)_* u ⊔ v` in `Cᵒᵖ ⥤ PartOrd.{u}` for an
internal frame morphism `φ : L ⟶ M`. -/
def internalClosedTopRight {L M : InternalFrm C} (φ : L ⟶ M) :
    internalClosedProdPresheaf L M ⟶
      L.presheaf ⋙ forgetFrmToSupLat ⋙ forgetSupLatToPos where
  app a := PartOrd.ofHom (closedDiagramTopRight (φ.natTrans.app a).hom)
  naturality {a' b'} r' := by
    rcases a' with ⟨a⟩; rcases b' with ⟨b⟩; rcases r' with ⟨r⟩
    refine PartOrd.ext fun ⟨u, v⟩ ↦ ?_
    let u' : M.presheaf.obj (op b) := (M.presheaf.map r.op).hom u
    let v' : L.presheaf.obj (op b) := (L.presheaf.map r.op).hom v
    change (φ.natTrans.app (op b)).hom.rightAdjoint u' ⊔ v' =
      (L.presheaf.map r.op).hom ((φ.natTrans.app (op a)).hom.rightAdjoint u ⊔ v)
    rw [map_sup (L.presheaf.map r.op).hom, internalFrm_rightAdjoint_natural φ r]

/-- Internal poset-diagram characterization of `IsInternalClosedHom`: a morphism `φ : L ⟶ M` in
`InternalFrm C` is closed if and only if the natural transformations `internalClosedLeftBot φ` and
`internalClosedTopRight φ` coincide in `Cᵒᵖ ⥤ PartOrd.{u}`. -/
theorem isInternalClosedHom_iff_diagram {L M : InternalFrm C} (φ : L ⟶ M) :
    IsInternalClosedHom φ ↔ internalClosedLeftBot φ = internalClosedTopRight φ := by
  refine ⟨fun h ↦ NatTrans.ext (funext fun a ↦ PartOrd.ext fun ⟨u, v⟩ ↦ h a.unop u v),
    fun h a u v ↦ ?_⟩
  exact ConcreteCategory.congr_hom (C := PartOrd.{u}) (congrArg (fun η ↦ η.app (op a)) h) (u, v)

/-- The identity morphism of any internal frame is closed. -/
theorem isInternalClosedHom_id (L : InternalFrm C) : IsInternalClosedHom (𝟙 L) :=
  fun _ ↦ isClosedFrameHom_id

/-- Closed morphisms in `InternalFrm C` are closed under composition. -/
theorem IsInternalClosedHom.comp {L M N : InternalFrm C} {φ : L ⟶ M} {ψ : M ⟶ N}
    (hφ : IsInternalClosedHom φ) (hψ : IsInternalClosedHom ψ) :
    IsInternalClosedHom (φ ≫ ψ) :=
  fun a ↦ (hψ a).comp (hφ a)

/-- Every isomorphism in `InternalFrm C` is closed. -/
theorem isInternalClosedHom_of_isIso {L M : InternalFrm C} (φ : L ⟶ M) [IsIso φ] :
    IsInternalClosedHom φ := fun a ↦ by
  let e : L ≅ M := asIso φ
  let ea : L.presheaf.obj (op a) ≅ M.presheaf.obj (op a) :=
    ((forgetInternalFrm C).mapIso e).app (op a)
  exact isClosedFrameHom_of_isIso ea.hom

/-- Precomposing with an isomorphism in `InternalFrm C` preserves and reflects
`IsInternalClosedHom`. -/
theorem isInternalClosedHom_comp_left_iff {L' L M : InternalFrm C} (i : L' ≅ L) (φ : L ⟶ M) :
    IsInternalClosedHom (i.hom ≫ φ) ↔ IsInternalClosedHom φ :=
  ⟨fun h ↦ by simpa using (isInternalClosedHom_of_isIso i.inv).comp h,
   fun h ↦ (isInternalClosedHom_of_isIso i.hom).comp h⟩

/-- Postcomposing with an isomorphism in `InternalFrm C` preserves and reflects
`IsInternalClosedHom`. -/
theorem isInternalClosedHom_comp_right_iff {L M M' : InternalFrm C} (φ : L ⟶ M) (j : M ≅ M') :
    IsInternalClosedHom (φ ≫ j.hom) ↔ IsInternalClosedHom φ :=
  ⟨fun h ↦ by simpa using h.comp (isInternalClosedHom_of_isIso j.inv),
   fun h ↦ h.comp (isInternalClosedHom_of_isIso j.hom)⟩

/-- Arrow-isomorphism invariance of `IsInternalClosedHom` in `InternalFrm C`. -/
theorem isInternalClosedHom_arrowIso_iff {L M L' M' : InternalFrm C}
    (i : L ≅ L') (j : M ≅ M') (φ : L ⟶ M) (φ' : L' ⟶ M') (hcomm : φ ≫ j.hom = i.hom ≫ φ') :
    IsInternalClosedHom φ ↔ IsInternalClosedHom φ' := by
  rw [← isInternalClosedHom_comp_right_iff φ j, hcomm, isInternalClosedHom_comp_left_iff i φ']

end InternalClosedMorphisms

/-! ### Part 2: Preservation of closedness by the free internal frame functor `𝔷` -/

section ZPreservesClosedness

variable {C : Type u} [SmallCategory C]

/-- Componentwise right-adjoint formula for `zMapFrameHom φ a`:
`((zMapFrameHom φ a).rightAdjoint u).val f = (φ.app (op b)).hom.rightAdjoint (u.val f)`. -/
@[grind =]
theorem val_rightAdjoint_zMapFrameHom {L M : Cᵒᵖ ⥤ Frm.{u}} (φ : L ⟶ M) (a : C)
    (u : ZCarrier (M ⋙ forgetFrmToSupLat) a) {b : C} (f : b ⟶ a) :
    ((zMapFrameHom φ a).rightAdjoint u).val f = (φ.app (op b)).hom.rightAdjoint (u.val f) := by
  let φSup := Functor.whiskerRight φ forgetFrmToSupLat
  have heq : (zMapFrameHom φ a).rightAdjoint u = (zMapSupHom φSup a).rightAdjoint u :=
    eq_of_forall_le_iff fun x ↦ by
      rw [(zMapFrameHom φ a).le_rightAdjoint_iff, (zMapSupHom φSup a).le_rightAdjoint_iff]
      rfl
  rw [congrArg (fun z : ZCarrier (L ⋙ forgetFrmToSupLat) a ↦ z.val f) heq]
  have hval := val_rightAdjoint_zInternalSupLatMap φSup a u f
  rw [zInternalSupLatMap_def] at hval
  exact hval.trans (frameHom_rightAdjoint_eq_supHom (φ.app (op b)) (u.val f)).symm

/-- If every component `(φ.app (op b)).hom` of `φ : L ⟶ M` in `Cᵒᵖ ⥤ Frm.{u}` is closed, then
every induced frame homomorphism `zMapFrameHom φ a` is closed. -/
theorem isClosedFrameHom_zMapFrameHom {L M : Cᵒᵖ ⥤ Frm.{u}} (φ : L ⟶ M)
    (hφ : ∀ b : C, IsClosedFrameHom (φ.app (op b)).hom) (a : C) :
    IsClosedFrameHom (zMapFrameHom φ a) := fun u v ↦ by
  refine ZCarrier.ext fun b f ↦ ?_
  let uf : M.obj (op b) := u.val f
  let vf : L.obj (op b) := v.val f
  change ((zMapFrameHom φ a).rightAdjoint (u ⊔ zMapFrameHom φ a v)).val f =
    ((zMapFrameHom φ a).rightAdjoint u).val f ⊔ vf
  rw [val_rightAdjoint_zMapFrameHom, val_rightAdjoint_zMapFrameHom]
  exact hφ b uf vf

/-- The free internal frame functor `zFrmFunctor C` sends natural transformations with closed
frame components to closed morphisms of internal frames (`IsInternalClosedHom`). -/
theorem isInternalClosedHom_zFrmFunctor_map {L M : Cᵒᵖ ⥤ Frm.{u}} (φ : L ⟶ M)
    (hφ : ∀ a : C, IsClosedFrameHom (φ.app (op a)).hom) :
    IsInternalClosedHom ((zFrmFunctor C).map φ) :=
  fun a ↦ isClosedFrameHom_zMapFrameHom φ hφ a

end ZPreservesClosedness

/-! ### Part 3: Genuine binary coproducts in `InternalFrm C` -/

section InternalFrmBinaryCoproducts

variable {C : Type u} [SmallCategory C]

private def zVal {P : Cᵒᵖ ⥤ Frm.{u}} {a b : C} (u : ZCarrier (P ⋙ forgetFrmToSupLat) a)
    (f : b ⟶ a) : P.obj (op b) := u.val f

private theorem zSigma_zUnit_le_iff (P : Cᵒᵖ ⥤ Frm.{u}) {b a : C} (f : b ⟶ a)
    (y : P.obj (op b)) (u : ZCarrier (P ⋙ forgetFrmToSupLat) a) :
    zSigma (P ⋙ forgetFrmToSupLat) f (zUnitFrameHom P b y) ≤ u ↔ y ≤ zVal u f := by
  rw [gc_zSigma_zRestrict]
  refine ⟨fun h ↦ ?_, fun h c g ↦ ?_⟩
  · have hid := h (𝟙 b)
    simp only [val_zUnitFrameHom, op_id, P.map_id, Frm.hom_id, FrameHom.id_apply, val_zRestrict,
      Category.id_comp] at hid
    exact hid
  · exact (OrderHomClass.mono (P.map g.op).hom h).trans (u.lax_compat f g)

private theorem le_val_zHimp_iff (P : Cᵒᵖ ⥤ Frm.{u}) {a b : C}
    (z w : ZCarrier (P ⋙ forgetFrmToSupLat) a) (f : b ⟶ a) (y : P.obj (op b)) :
    y ≤ zVal (z ⇨ w) f ↔
      ∀ ⦃c : C⦄ (g : c ⟶ b), (P.map g.op).hom y ⊓ zVal z (g ≫ f) ≤ zVal w (g ≫ f) := by
  rw [← zSigma_zUnit_le_iff, le_himp_iff, ZCarrier.le_iff]
  refine ⟨fun h c g ↦ ?_, fun h c k ↦ ?_⟩
  · have hgf : zVal (zSigma (P ⋙ forgetFrmToSupLat) f (zUnitFrameHom P b y) ⊓ z) (g ≫ f) ≤
        zVal w (g ≫ f) := h (g ≫ f)
    have hexp : zVal (zSigma (P ⋙ forgetFrmToSupLat) f (zUnitFrameHom P b y) ⊓ z) (g ≫ f) =
        (⨆ (g' : c ⟶ b) (_ : g' ≫ f = g ≫ f), (P.map g'.op).hom y) ⊓ zVal z (g ≫ f) := rfl
    rw [hexp, iSup₂_inf_eq] at hgf
    exact (le_iSup₂ (f := fun (g' : c ⟶ b) (_ : g' ≫ f = g ≫ f) ↦
      (P.map g'.op).hom y ⊓ zVal z (g ≫ f)) g rfl).trans hgf
  · change (⨆ (g' : c ⟶ b) (_ : g' ≫ f = k), (P.map g'.op).hom y) ⊓ zVal z k ≤ zVal w k
    rw [iSup₂_inf_eq]
    refine iSup₂_le fun g hgk ↦ ?_
    subst hgk
    exact h g

private theorem val_zHimp (P : Cᵒᵖ ⥤ Frm.{u}) {a b : C}
    (z w : ZCarrier (P ⋙ forgetFrmToSupLat) a) (f : b ⟶ a) :
    zVal (z ⇨ w) f =
      ⨅ (c : C) (g : c ⟶ b), (P.map g.op).hom.rightAdjoint (zVal z (g ≫ f) ⇨ zVal w (g ≫ f)) := by
  refine eq_of_forall_le_iff fun (y : P.obj (op b)) ↦ ?_
  rw [le_val_zHimp_iff, le_iInf₂_iff]
  exact forall₂_congr fun c g ↦ by rw [(P.map g.op).hom.le_rightAdjoint_iff, le_himp_iff]

private theorem le_val_zRestrictFrameHom_rightAdjoint_iff (P : Cᵒᵖ ⥤ Frm.{u}) {a' a b : C}
    (k : a' ⟶ a) (w : ZCarrier (P ⋙ forgetFrmToSupLat) a') (f : b ⟶ a) (y : P.obj (op b)) :
    y ≤ zVal ((zRestrictFrameHom P k).rightAdjoint w) f ↔
      ∀ ⦃c : C⦄ (h : c ⟶ a') (g : c ⟶ b), g ≫ f = h ≫ k → (P.map g.op).hom y ≤ zVal w h := by
  rw [← zSigma_zUnit_le_iff, (zRestrictFrameHom P k).le_rightAdjoint_iff, ZCarrier.le_iff]
  refine ⟨fun hw c h g hgf ↦ ?_, fun hw c h ↦ ?_⟩
  · have hh : (⨆ (g' : c ⟶ b) (_ : g' ≫ f = h ≫ k), (P.map g'.op).hom y) ≤ zVal w h := hw h
    exact (le_iSup₂ (f := fun (g' : c ⟶ b) (_ : g' ≫ f = h ≫ k) ↦ (P.map g'.op).hom y)
      g hgf).trans hh
  · change (⨆ (g' : c ⟶ b) (_ : g' ≫ f = h ≫ k), (P.map g'.op).hom y) ≤ zVal w h
    exact iSup₂_le fun g hgf ↦ hw h g hgf

private theorem val_zRestrictFrameHom_rightAdjoint (P : Cᵒᵖ ⥤ Frm.{u}) {a' a b : C}
    (k : a' ⟶ a) (w : ZCarrier (P ⋙ forgetFrmToSupLat) a') (f : b ⟶ a) :
    zVal ((zRestrictFrameHom P k).rightAdjoint w) f =
      ⨅ (c : C) (h : c ⟶ a') (g : c ⟶ b) (_ : g ≫ f = h ≫ k),
        (P.map g.op).hom.rightAdjoint (zVal w h) := by
  refine eq_of_forall_le_iff fun (y : P.obj (op b)) ↦ ?_
  rw [le_val_zRestrictFrameHom_rightAdjoint_iff]
  simp only [le_iInf_iff, FrameHom.le_rightAdjoint_iff]

private theorem le_zVal_sInf_iff (P : Cᵒᵖ ⥤ Frm.{u}) {a b : C}
    (S : Set (ZCarrier (P ⋙ forgetFrmToSupLat) a)) (f : b ⟶ a) (y : P.obj (op b)) :
    y ≤ zVal (sInf S) f ↔ ∀ w ∈ S, y ≤ zVal w f := by
  rw [← zSigma_zUnit_le_iff, le_sInf_iff]
  exact forall₂_congr fun w _ ↦ zSigma_zUnit_le_iff P f y w

private def IsSigmaCompatible (N : InternalFrm C) {P : Cᵒᵖ ⥤ Frm.{u}} (ι : N.presheaf ⟶ P)
    (a : C) (w : ZCarrier (P ⋙ forgetFrmToSupLat) a) : Prop :=
  ∀ ⦃b e : C⦄ (f : b ⟶ a) (r : e ⟶ b) (t : P.obj (op b)) (u : N.presheaf.obj (op e)),
    t ⊓ (ι.app (op b)).hom (N.sigma r u) ≤ zVal w f ↔
      (P.map r.op).hom t ⊓ (ι.app (op e)).hom u ≤ zVal w (r ≫ f)

private theorem isSigmaCompatible_sInf (N : InternalFrm C) {P : Cᵒᵖ ⥤ Frm.{u}}
    (ι : N.presheaf ⟶ P) (a : C) {S : Set (ZCarrier (P ⋙ forgetFrmToSupLat) a)}
    (hS : ∀ w ∈ S, IsSigmaCompatible N ι a w) :
    IsSigmaCompatible N ι a (sInf S) := fun _ _ f r t u ↦ by
  rw [le_zVal_sInf_iff, le_zVal_sInf_iff]
  exact forall₂_congr fun w hw ↦ hS w hw f r t u

private theorem map_comp_inl_sigma_ge (N : InternalFrm C) {P : Cᵒᵖ ⥤ Frm.{u}}
    (ι : N.presheaf ⟶ P) {d e b : C} (q : d ⟶ e) (r : e ⟶ b) (t : P.obj (op b))
    (u : N.presheaf.obj (op e)) :
    (P.map q.op).hom ((P.map r.op).hom t ⊓ (ι.app (op e)).hom u) ≤
      (P.map (q ≫ r).op).hom (t ⊓ (ι.app (op b)).hom (N.sigma r u)) := by
  rw [map_inf, map_inf]
  have hmap_t : (P.map q.op).hom ((P.map r.op).hom t) = (P.map (q ≫ r).op).hom t := by
    rw [op_comp, P.map_comp, Frm.hom_comp, FrameHom.comp_apply]
  rw [hmap_t]
  refine inf_le_inf_left _ ?_
  have hnat₁ := ConcreteCategory.congr_hom (C := Frm.{u}) (ι.naturality q.op) u
  have hnat₂ := ConcreteCategory.congr_hom (C := Frm.{u}) (ι.naturality (q ≫ r).op) (N.sigma r u)
  simp only [Frm.hom_comp, FrameHom.comp_apply] at hnat₁ hnat₂
  rw [← hnat₁, ← hnat₂]
  refine OrderHomClass.mono (ι.app (op d)).hom ?_
  rw [op_comp, N.presheaf.map_comp, Frm.hom_comp, FrameHom.comp_apply]
  exact OrderHomClass.mono (N.presheaf.map q.op).hom (N.le_map_sigma r u)

private theorem isSigmaCompatible_himp [HasWeakPullbacks C] (N : InternalFrm C)
    {P : Cᵒᵖ ⥤ Frm.{u}} (ι : N.presheaf ⟶ P) (a : C)
    (z : ZCarrier (P ⋙ forgetFrmToSupLat) a) {w : ZCarrier (P ⋙ forgetFrmToSupLat) a}
    (hw : IsSigmaCompatible N ι a w) :
    IsSigmaCompatible N ι a (z ⇨ w) := fun b e f r t u ↦ by
  rw [le_val_zHimp_iff, le_val_zHimp_iff]
  refine ⟨fun h d q ↦ ?_, fun h c g ↦ ?_⟩
  · have hqr := h (q ≫ r)
    rw [Category.assoc] at hqr
    exact (inf_le_inf_right _ (map_comp_inl_sigma_ge N ι q r t u)).trans hqr
  · let d := weakPullback r g
    let p : d ⟶ e := weakPullback.fst r g
    let k : d ⟶ c := weakPullback.snd r g
    have hcond : p ≫ r = k ≫ g := weakPullback.condition
    have hnat_g := ConcreteCategory.congr_hom (C := Frm.{u}) (ι.naturality g.op) (N.sigma r u)
    have hnat_p := ConcreteCategory.congr_hom (C := Frm.{u}) (ι.naturality p.op) u
    simp only [Frm.hom_comp, FrameHom.comp_apply] at hnat_g hnat_p
    have hbc := N.beckChevalley (isWeakPullbackSq_weakPullback r g) u
    rw [map_inf, ← hnat_g, hbc]
    have hcomm : (P.map g.op).hom t ⊓ (ι.app (op c)).hom (N.sigma k ((N.presheaf.map p.op).hom u)) ⊓
        zVal z (g ≫ f) =
        ((P.map g.op).hom t ⊓ zVal z (g ≫ f)) ⊓
          (ι.app (op c)).hom (N.sigma k ((N.presheaf.map p.op).hom u)) := by
      ac_rfl
    rw [hcomm, hw (g ≫ f) k ((P.map g.op).hom t ⊓ zVal z (g ≫ f)) ((N.presheaf.map p.op).hom u)]
    have hkgf : k ≫ g ≫ f = p ≫ r ≫ f := by rw [← Category.assoc, ← hcond, Category.assoc]
    rw [hkgf, hnat_p, map_inf]
    have hmap_t : (P.map k.op).hom ((P.map g.op).hom t) =
        (P.map p.op).hom ((P.map r.op).hom t) := by
      rw [← FrameHom.comp_apply, ← Frm.hom_comp, ← P.map_comp, ← op_comp, ← hcond, op_comp,
        P.map_comp, Frm.hom_comp, FrameHom.comp_apply]
    have hlax : (P.map k.op).hom (zVal z (g ≫ f)) ≤ zVal z (p ≫ r ≫ f) := by
      rw [← hkgf]
      exact z.lax_compat (g ≫ f) k
    have hle : (P.map k.op).hom ((P.map g.op).hom t) ⊓ (P.map k.op).hom (zVal z (g ≫ f)) ⊓
        (P.map p.op).hom ((ι.app (op e)).hom u) ≤
        (P.map p.op).hom ((P.map r.op).hom t ⊓ (ι.app (op e)).hom u) ⊓ zVal z (p ≫ r ≫ f) := by
      rw [hmap_t, map_inf]
      exact le_inf (inf_le_inf inf_le_left le_rfl) (inf_le_left.trans (inf_le_right.trans hlax))
    exact hle.trans (h p)

private theorem isSigmaCompatible_zRestrict (N : InternalFrm C) {P : Cᵒᵖ ⥤ Frm.{u}}
    (ι : N.presheaf ⟶ P) {a' a : C} (k : a' ⟶ a) {w : ZCarrier (P ⋙ forgetFrmToSupLat) a}
    (hw : IsSigmaCompatible N ι a w) :
    IsSigmaCompatible N ι a' (zRestrictFrameHom P k w) := fun _ _ f r t u ↦ by
  change t ⊓ (ι.app _).hom (N.sigma r u) ≤ zVal w (f ≫ k) ↔
    (P.map r.op).hom t ⊓ (ι.app _).hom u ≤ zVal w ((r ≫ f) ≫ k)
  rw [Category.assoc]
  exact hw (f ≫ k) r t u

private theorem isSigmaCompatible_rightAdjoint_zRestrict [HasWeakPullbacks C] (N : InternalFrm C)
    {P : Cᵒᵖ ⥤ Frm.{u}} (ι : N.presheaf ⟶ P) {a' a : C} (k : a' ⟶ a)
    {w : ZCarrier (P ⋙ forgetFrmToSupLat) a'} (hw : IsSigmaCompatible N ι a' w) :
    IsSigmaCompatible N ι a ((zRestrictFrameHom P k).rightAdjoint w) := fun b e f r t u ↦ by
  rw [le_val_zRestrictFrameHom_rightAdjoint_iff, le_val_zRestrictFrameHom_rightAdjoint_iff]
  refine ⟨fun h d h' q hq ↦ ?_, fun h c h' g hgf ↦ ?_⟩
  · rw [← Category.assoc] at hq
    exact (map_comp_inl_sigma_ge N ι q r t u).trans (h h' (q ≫ r) hq)
  · let d := weakPullback r g
    let p : d ⟶ e := weakPullback.fst r g
    let m : d ⟶ c := weakPullback.snd r g
    have hcond : p ≫ r = m ≫ g := weakPullback.condition
    have hnat_g := ConcreteCategory.congr_hom (C := Frm.{u}) (ι.naturality g.op) (N.sigma r u)
    have hnat_p := ConcreteCategory.congr_hom (C := Frm.{u}) (ι.naturality p.op) u
    simp only [Frm.hom_comp, FrameHom.comp_apply] at hnat_g hnat_p
    have hbc := N.beckChevalley (isWeakPullbackSq_weakPullback r g) u
    rw [map_inf, ← hnat_g, hbc, hw h' m ((P.map g.op).hom t) ((N.presheaf.map p.op).hom u), hnat_p]
    have hmap_t : (P.map m.op).hom ((P.map g.op).hom t) =
        (P.map p.op).hom ((P.map r.op).hom t) := by
      rw [← FrameHom.comp_apply, ← Frm.hom_comp, ← P.map_comp, ← op_comp, ← hcond, op_comp,
        P.map_comp, Frm.hom_comp, FrameHom.comp_apply]
    rw [hmap_t, ← map_inf]
    have hsq : p ≫ r ≫ f = (m ≫ h') ≫ k := by
      rw [← Category.assoc, hcond, Category.assoc, hgf, Category.assoc]
    exact h (m ≫ h') p hsq

/-- Compatibility predicate on `w : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a`
cutting out the binary coproduct `L ⨿ M` in `InternalFrm C` as an internal sublocale of
`𝔷(L.presheaf ⨿ M.presheaf)`. -/
def IsCoprodCompatible (L M : InternalFrm C) (a : C)
    (w : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a) : Prop :=
  (∀ ⦃b e : C⦄ (f : b ⟶ a) (r : e ⟶ b) (t : (L.presheaf ⨿ M.presheaf).obj (op b))
      (u : L.presheaf.obj (op e)),
      t ⊓ ((coprod.inl : L.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op b)).hom (L.sigma r u) ≤
          w.val f ↔
        ((L.presheaf ⨿ M.presheaf).map r.op).hom t ⊓
          ((coprod.inl : L.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op e)).hom u ≤
          w.val (r ≫ f)) ∧
  (∀ ⦃b e : C⦄ (f : b ⟶ a) (r : e ⟶ b) (t : (L.presheaf ⨿ M.presheaf).obj (op b))
      (v : M.presheaf.obj (op e)),
      t ⊓ ((coprod.inr : M.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op b)).hom (M.sigma r v) ≤
          w.val f ↔
        ((L.presheaf ⨿ M.presheaf).map r.op).hom t ⊓
          ((coprod.inr : M.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op e)).hom v ≤
          w.val (r ≫ f))

theorem isCoprodCompatible_def (L M : InternalFrm C) (a : C)
    (w : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a) :
    IsCoprodCompatible L M a w =
      ((∀ ⦃b e : C⦄ (f : b ⟶ a) (r : e ⟶ b) (t : (L.presheaf ⨿ M.presheaf).obj (op b))
          (u : L.presheaf.obj (op e)),
          t ⊓ ((coprod.inl : L.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op b)).hom
              (L.sigma r u) ≤ w.val f ↔
            ((L.presheaf ⨿ M.presheaf).map r.op).hom t ⊓
              ((coprod.inl : L.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op e)).hom u ≤
              w.val (r ≫ f)) ∧
      (∀ ⦃b e : C⦄ (f : b ⟶ a) (r : e ⟶ b) (t : (L.presheaf ⨿ M.presheaf).obj (op b))
          (v : M.presheaf.obj (op e)),
          t ⊓ ((coprod.inr : M.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op b)).hom
              (M.sigma r v) ≤ w.val f ↔
            ((L.presheaf ⨿ M.presheaf).map r.op).hom t ⊓
              ((coprod.inr : M.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op e)).hom v ≤
              w.val (r ≫ f))) := rfl

@[grind =] theorem isCoprodCompatible_iff {L M : InternalFrm C} {a : C}
    {w : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a} :
    IsCoprodCompatible L M a w ↔
      (∀ ⦃b e : C⦄ (f : b ⟶ a) (r : e ⟶ b) (t : (L.presheaf ⨿ M.presheaf).obj (op b))
          (u : L.presheaf.obj (op e)),
          t ⊓ ((coprod.inl : L.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op b)).hom
              (L.sigma r u) ≤ w.val f ↔
            ((L.presheaf ⨿ M.presheaf).map r.op).hom t ⊓
              ((coprod.inl : L.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op e)).hom u ≤
              w.val (r ≫ f)) ∧
      (∀ ⦃b e : C⦄ (f : b ⟶ a) (r : e ⟶ b) (t : (L.presheaf ⨿ M.presheaf).obj (op b))
          (v : M.presheaf.obj (op e)),
          t ⊓ ((coprod.inr : M.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op b)).hom
              (M.sigma r v) ≤ w.val f ↔
            ((L.presheaf ⨿ M.presheaf).map r.op).hom t ⊓
              ((coprod.inr : M.presheaf ⟶ L.presheaf ⨿ M.presheaf).app (op e)).hom v ≤
              w.val (r ≫ f)) := Iff.rfl

private theorem isCoprodCompatible_iff_sigma (L M : InternalFrm C) (a : C)
    (w : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a) :
    IsCoprodCompatible L M a w ↔
      IsSigmaCompatible L (coprod.inl : L.presheaf ⟶ L.presheaf ⨿ M.presheaf) a w ∧
        IsSigmaCompatible M (coprod.inr : M.presheaf ⟶ L.presheaf ⨿ M.presheaf) a w :=
  Iff.rfl

/-- `IsCoprodCompatible L M a` is closed under arbitrary infima `sInf`. -/
theorem isCoprodCompatible_sInf (L M : InternalFrm C) (a : C)
    {S : Set (ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a)}
    (hS : ∀ w ∈ S, IsCoprodCompatible L M a w) :
    IsCoprodCompatible L M a (sInf S) :=
  ⟨isSigmaCompatible_sInf L coprod.inl a fun w hw ↦ (hS w hw).1,
   isSigmaCompatible_sInf M coprod.inr a fun w hw ↦ (hS w hw).2⟩

/-- Over a category with weak pullbacks, `IsCoprodCompatible L M a` is closed under Heyting
implication `z ⇨ -`. -/
theorem IsCoprodCompatible.himp [HasWeakPullbacks C] {L M : InternalFrm C} {a : C}
    (z : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a)
    {w : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a}
    (hw : IsCoprodCompatible L M a w) :
    IsCoprodCompatible L M a (z ⇨ w) :=
  ⟨isSigmaCompatible_himp L coprod.inl a z hw.1,
   isSigmaCompatible_himp M coprod.inr a z hw.2⟩

/-- Stagewise sublocale of `ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a` forming
the sections at `a : C` of the binary coproduct `L ⨿ M` in `InternalFrm C`. -/
def coprodSublocale [HasWeakPullbacks C] (L M : InternalFrm C) (a : C) :
    Sublocale (ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a) where
  carrier := { w | IsCoprodCompatible L M a w }
  sInf_mem' _ hS := isCoprodCompatible_sInf L M a hS
  himp_mem' z _ hw := hw.himp z

@[simp, grind =] theorem mem_coprodSublocale_iff [HasWeakPullbacks C] (L M : InternalFrm C)
    (a : C) (w : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a) :
    w ∈ coprodSublocale L M a ↔ IsCoprodCompatible L M a w := Iff.rfl

/-- `zRestrictFrameHom` preserves `coprodSublocale L M` along every morphism `k : a' ⟶ a`. -/
theorem IsCoprodCompatible.zRestrict {L M : InternalFrm C} {a' a : C} (k : a' ⟶ a)
    {w : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a}
    (hw : IsCoprodCompatible L M a w) :
    IsCoprodCompatible L M a' (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k w) :=
  ⟨isSigmaCompatible_zRestrict L coprod.inl k hw.1,
   isSigmaCompatible_zRestrict M coprod.inr k hw.2⟩

/-- The right adjoint `(zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k).rightAdjoint` preserves
`coprodSublocale L M` along every morphism `k : a' ⟶ a`. -/
theorem IsCoprodCompatible.rightAdjoint_zRestrict [HasWeakPullbacks C] {L M : InternalFrm C}
    {a' a : C} (k : a' ⟶ a)
    {w : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a'}
    (hw : IsCoprodCompatible L M a' w) :
    IsCoprodCompatible L M a
      ((zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k).rightAdjoint w) :=
  ⟨isSigmaCompatible_rightAdjoint_zRestrict L coprod.inl k hw.1,
   isSigmaCompatible_rightAdjoint_zRestrict M coprod.inr k hw.2⟩

section SublocaleQuotient

variable [HasWeakPullbacks C] (L M : InternalFrm C)

/-- Restriction frame homomorphism on `coprodSublocale L M` along `k : b ⟶ a`. -/
def coprodSublocaleRestrictMap {b a : C} (k : b ⟶ a) :
    FrameHom (coprodSublocale L M a) (coprodSublocale L M b) where
  toFun w := ⟨zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k w.1, w.2.zRestrict k⟩
  map_inf' x y := Subtype.ext (map_inf (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k) x.1 y.1)
  map_top' := Subtype.ext (map_top (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k))
  map_sSup' U := by
    let lFun : coprodSublocale L M a → coprodSublocale L M b :=
      fun w ↦ ⟨zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k w.1, w.2.zRestrict k⟩
    let rFun : coprodSublocale L M b → coprodSublocale L M a :=
      fun v ↦ ⟨(zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k).rightAdjoint v.1,
        v.2.rightAdjoint_zRestrict k⟩
    have hgc : GaloisConnection lFun rFun := fun _ _ ↦
      (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k).le_rightAdjoint_iff.symm
    change lFun (sSup U) = sSup (lFun '' U)
    rw [hgc.l_sSup, sSup_image]

@[simp, grind =] theorem coe_coprodSublocaleRestrictMap {b a : C} (k : b ⟶ a)
    (w : coprodSublocale L M a) :
    (coprodSublocaleRestrictMap L M k w).1 =
      zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k w.1 := rfl

private theorem coprodSublocale_restrict_zRestrict {b a : C} (k : b ⟶ a)
    (x : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a) :
    (coprodSublocale L M b).restrict (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k x) =
      coprodSublocaleRestrictMap L M k ((coprodSublocale L M a).restrict x) := by
  refine eq_of_forall_ge_iff fun v ↦ ?_
  rw [(coprodSublocale L M b).giRestrict.gc,
    ← (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k).le_rightAdjoint_iff]
  let rv : coprodSublocale L M a :=
    ⟨(zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k).rightAdjoint v.1,
     v.2.rightAdjoint_zRestrict k⟩
  have hrv : (x ≤ rv.1) ↔ (coprodSublocale L M a).restrict x ≤ rv :=
    ((coprodSublocale L M a).giRestrict.gc x rv).symm
  rw [hrv]
  exact (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k).le_rightAdjoint_iff

/-- Underlying presheaf of frames `a ↦ coprodSublocale L M a` of the internal frame coproduct. -/
def internalFrmCoprodPresheaf : Cᵒᵖ ⥤ Frm.{u} where
  obj a := Frm.of (coprodSublocale L M a.unop)
  map k := Frm.ofHom (coprodSublocaleRestrictMap L M k.unop)
  map_id a := by
    refine Frm.ext fun w ↦ Subtype.ext ?_
    change zRestrictFrameHom (L.presheaf ⨿ M.presheaf) (𝟙 a.unop) w.1 = w.1
    simp
  map_comp f g := by
    refine Frm.ext fun w ↦ Subtype.ext ?_
    change zRestrictFrameHom (L.presheaf ⨿ M.presheaf) (g.unop ≫ f.unop) w.1 =
      zRestrictFrameHom (L.presheaf ⨿ M.presheaf) g.unop
        (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) f.unop w.1)
    simp

/-- Internal indexed supremum map `Σ_k` on `coprodSublocale L M` along `k : b ⟶ a`. -/
def internalFrmCoprodSigma {b a : C} (k : b ⟶ a) (u : coprodSublocale L M b) :
    coprodSublocale L M a :=
  (coprodSublocale L M a).restrict
    (zSigma ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) k u.1)

private theorem gc_internalFrmCoprodSigma {b a : C} (k : b ⟶ a) :
    GaloisConnection (internalFrmCoprodSigma L M k) (coprodSublocaleRestrictMap L M k) :=
  fun u v ↦ ((coprodSublocale L M a).giRestrict.gc _ v).trans
    (gc_zSigma_zRestrict ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) k u.1 v.1)

private theorem coprodSublocale_restrict_zSigma {b a : C} (k : b ⟶ a)
    (x : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) b) :
    (coprodSublocale L M a).restrict
        (zSigma ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) k x) =
      internalFrmCoprodSigma L M k ((coprodSublocale L M b).restrict x) := by
  refine eq_of_forall_ge_iff fun v ↦ ?_
  rw [(coprodSublocale L M a).giRestrict.gc, gc_zSigma_zRestrict,
    ← zRestrictFrameHom_def (L.presheaf ⨿ M.presheaf)]
  have hmem : zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k v.1 =
      (coprodSublocaleRestrictMap L M k v).1 := rfl
  rw [hmem, ← (coprodSublocale L M b).giRestrict.gc, ← gc_internalFrmCoprodSigma]

/-- Binary coproduct object `L ⨿ M` in `InternalFrm C`, constructed as the internal sublocale
`coprodSublocale L M` of `zInternalFrmObj (L.presheaf ⨿ M.presheaf)`. -/
def internalFrmCoprod : InternalFrm C where
  presheaf := internalFrmCoprodPresheaf L M
  sigma _ _ k := internalFrmCoprodSigma L M k
  gc _ _ k := by exact gc_internalFrmCoprodSigma L M k
  beckChevalley {_ b c _} {p q r s} hsq u := by
    change coprodSublocaleRestrictMap L M s (internalFrmCoprodSigma L M r u) =
      internalFrmCoprodSigma L M q (coprodSublocaleRestrictMap L M p u)
    have hu : (coprodSublocale L M b).restrict u.1 = u := Sublocale.restrict_of_mem u.2
    calc coprodSublocaleRestrictMap L M s (internalFrmCoprodSigma L M r u)
        = (coprodSublocale L M c).restrict
            (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) s
              (zSigma ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) r u.1)) :=
          (coprodSublocale_restrict_zRestrict L M s _).symm
      _ = (coprodSublocale L M c).restrict
            (zSigma ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) q
              (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) p u.1)) := by
          rw [zRestrictFrameHom_def, zSigma_beckChevalley _ hsq]; rfl
      _ = internalFrmCoprodSigma L M q (coprodSublocaleRestrictMap L M p u) := by
          rw [coprodSublocale_restrict_zSigma, coprodSublocale_restrict_zRestrict, hu]
  frobenius {b a} r u v := by
    let u' : coprodSublocale L M a := u
    let v' : coprodSublocale L M b := v
    change internalFrmCoprodSigma L M r (coprodSublocaleRestrictMap L M r u' ⊓ v') =
      u' ⊓ internalFrmCoprodSigma L M r v'
    have hu : (coprodSublocale L M a).restrict u'.1 = u' := Sublocale.restrict_of_mem u'.2
    have hv : (coprodSublocale L M b).restrict v'.1 = v' := Sublocale.restrict_of_mem v'.2
    calc internalFrmCoprodSigma L M r (coprodSublocaleRestrictMap L M r u' ⊓ v')
        = internalFrmCoprodSigma L M r
            ((coprodSublocale L M b).restrict
              (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) r u'.1 ⊓ v'.1)) := by
          rw [map_inf, coprodSublocale_restrict_zRestrict, hu, hv]
      _ = (coprodSublocale L M a).restrict
            (zSigma ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) r
              (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) r u'.1 ⊓ v'.1)) :=
          (coprodSublocale_restrict_zSigma L M r _).symm
      _ = (coprodSublocale L M a).restrict
            (u'.1 ⊓ zSigma ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) r v'.1) := by
          rw [zSigma_frobenius]
      _ = (coprodSublocale L M a).restrict u'.1 ⊓ internalFrmCoprodSigma L M r v' :=
          map_inf (coprodSublocale L M a).restrict u'.1 _
      _ = u' ⊓ internalFrmCoprodSigma L M r v' := by rw [hu]

/-- Canonical internal sublocale quotient morphism
`(zFrmFunctor C).obj (L.presheaf ⨿ M.presheaf) ⟶ internalFrmCoprod L M`. -/
def internalFrmCoprodQuot :
    (zFrmFunctor C).obj (L.presheaf ⨿ M.presheaf) ⟶ internalFrmCoprod L M where
  natTrans :=
    { app := fun a ↦ Frm.ofHom (coprodSublocale L M a.unop).restrict
      naturality := fun {a' b'} k' ↦ by
        exact Frm.ext fun x ↦ coprodSublocale_restrict_zRestrict L M k'.unop x }
  map_sigma _ _ k x := by exact coprodSublocale_restrict_zSigma L M k x

@[simp, grind =] theorem internalFrmCoprodQuot_app_apply (a : C)
    (x : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a) :
    (((internalFrmCoprodQuot L M).natTrans.app (op a)).hom x : coprodSublocale L M a) =
      (coprodSublocale L M a).restrict x := rfl

private theorem restrict_unit_map_sigma_of_compatible {N : InternalFrm C}
    (ι : N.presheaf ⟶ L.presheaf ⨿ M.presheaf)
    (hcompat : ∀ {a : C} {w : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a},
      IsCoprodCompatible L M a w → IsSigmaCompatible N ι a w)
    {e a : C} (r : e ⟶ a) (u : N.presheaf.obj (op e)) :
    (coprodSublocale L M a).restrict
        (zUnitFrameHom (L.presheaf ⨿ M.presheaf) a ((ι.app (op a)).hom (N.sigma r u))) =
      internalFrmCoprodSigma L M r
        ((coprodSublocale L M e).restrict
          (zUnitFrameHom (L.presheaf ⨿ M.presheaf) e ((ι.app (op e)).hom u))) := by
  let D := L.presheaf ⨿ M.presheaf
  rw [← coprodSublocale_restrict_zSigma]
  refine eq_of_forall_ge_iff fun w ↦ ?_
  rw [(coprodSublocale L M a).giRestrict.gc, (coprodSublocale L M a).giRestrict.gc,
    zSigma_zUnit_le_iff]
  have hunit : zUnitFrameHom D a ((ι.app (op a)).hom (N.sigma r u)) ≤ w.1 ↔
      (ι.app (op a)).hom (N.sigma r u) ≤ zVal w.1 (𝟙 a) := by
    rw [← zSigma_zUnit_le_iff D (𝟙 a)]
    have hid : zSigma (D ⋙ forgetFrmToSupLat) (𝟙 a) = id :=
      funext ((zInternalFrmObj D).sigma_id a)
    rw [hid]; rfl
  rw [hunit]
  have hw := hcompat w.2 (𝟙 a) r ⊤ u
  simpa only [top_inf_eq, map_top, Category.comp_id] using hw

/-- Left coproduct injection `L ⟶ internalFrmCoprod L M` in `InternalFrm C`. -/
def internalFrmCoprodInl : L ⟶ internalFrmCoprod L M where
  natTrans := (coprod.inl : L.presheaf ⟶ L.presheaf ⨿ M.presheaf) ≫
    (zFrmUnit C).app (L.presheaf ⨿ M.presheaf) ≫ (internalFrmCoprodQuot L M).natTrans
  map_sigma _ _ r u := by
    exact restrict_unit_map_sigma_of_compatible L M coprod.inl (fun hw ↦ hw.1) r u

/-- Right coproduct injection `M ⟶ internalFrmCoprod L M` in `InternalFrm C`. -/
def internalFrmCoprodInr : M ⟶ internalFrmCoprod L M where
  natTrans := (coprod.inr : M.presheaf ⟶ L.presheaf ⨿ M.presheaf) ≫
    (zFrmUnit C).app (L.presheaf ⨿ M.presheaf) ≫ (internalFrmCoprodQuot L M).natTrans
  map_sigma _ _ r v := by
    exact restrict_unit_map_sigma_of_compatible L M coprod.inr (fun hw ↦ hw.2) r v

private theorem rightAdjoint_zExtendFrameHom_isSigmaCompatible (N : InternalFrm C)
    {Q : InternalFrm C} {P : Cᵒᵖ ⥤ Frm.{u}} (ι : N.presheaf ⟶ P) (γ : P ⟶ Q.presheaf)
    (α : N ⟶ Q) (hι : ι ≫ γ = α.natTrans) (a : C) (y : Q.presheaf.obj (op a)) :
    IsSigmaCompatible N ι a ((zExtendFrameHom (M := Q) γ a).rightAdjoint y) := by
  intro b e f r t u
  let γ' : P ⟶ (forgetInternalFrm C).obj Q := γ
  have hadj : ∀ {c : C} (g : c ⟶ a),
      zVal ((zExtendFrameHom γ' a).rightAdjoint y) g =
        (γ.app (op c)).hom.rightAdjoint ((Q.presheaf.map g.op).hom y) := fun {c} g ↦ by
    refine eq_of_forall_le_iff fun (x : P.obj (op c)) ↦ ?_
    have hsig : zExtendFrameHom γ' a
        (zSigma (P ⋙ forgetFrmToSupLat) g (zUnitFrameHom P c x)) =
        Q.sigma g (zExtendFrameHom γ' c (zUnitFrameHom P c x)) :=
      (zFrmExtend γ').map_sigma g (zUnitFrameHom P c x)
    have hunit : zExtendFrameHom γ' c (zUnitFrameHom P c x) = (γ.app (op c)).hom x :=
      ConcreteCategory.congr_hom (C := Frm.{u})
        (congrArg (fun η ↦ η.app (op c)) (zFrmUnit_comp_zFrmExtend γ')) x
    refine (zSigma_zUnit_le_iff P g x _).symm.trans ?_
    refine (zExtendFrameHom γ' a).le_rightAdjoint_iff.trans ?_
    rw [hsig, hunit, Q.sigma_le_iff g]
    exact (γ.app (op c)).hom.le_rightAdjoint_iff.symm
  change (t ⊓ (ι.app (op b)).hom (N.sigma r u) ≤ zVal ((zExtendFrameHom γ' a).rightAdjoint y) f) ↔
    (P.map r.op).hom t ⊓ (ι.app (op e)).hom u ≤
      zVal ((zExtendFrameHom γ' a).rightAdjoint y) (r ≫ f)
  rw [hadj f, hadj (r ≫ f), (γ.app (op b)).hom.le_rightAdjoint_iff,
    (γ.app (op e)).hom.le_rightAdjoint_iff, map_inf, map_inf]
  have hιb : (γ.app (op b)).hom ((ι.app (op b)).hom (N.sigma r u)) =
      (α.natTrans.app (op b)).hom (N.sigma r u) :=
    ConcreteCategory.congr_hom (C := Frm.{u}) (congrArg (fun η ↦ η.app (op b)) hι) (N.sigma r u)
  have hιe : (γ.app (op e)).hom ((ι.app (op e)).hom u) = (α.natTrans.app (op e)).hom u :=
    ConcreteCategory.congr_hom (C := Frm.{u}) (congrArg (fun η ↦ η.app (op e)) hι) u
  have hγr : (γ.app (op e)).hom ((P.map r.op).hom t) =
      (Q.presheaf.map r.op).hom ((γ.app (op b)).hom t) :=
    ConcreteCategory.congr_hom (C := Frm.{u}) (γ.naturality r.op) t
  rw [hιb, α.map_sigma, ← Q.frobenius, Q.sigma_le_iff, hγr, hιe, op_comp, Q.presheaf.map_comp,
    Frm.hom_comp, FrameHom.comp_apply]

private def coprodToForget {Q : InternalFrm C} (α : L ⟶ Q) (β : M ⟶ Q) :
    L.presheaf ⨿ M.presheaf ⟶ (forgetInternalFrm C).obj Q :=
  coprod.desc α.natTrans β.natTrans

private theorem rightAdjoint_zExtendFrameHom_coprodCompatible {Q : InternalFrm C}
    (α : L ⟶ Q) (β : M ⟶ Q) (a : C) (y : Q.presheaf.obj (op a)) :
    IsCoprodCompatible L M a
      ((zExtendFrameHom (coprodToForget L M α β) a).rightAdjoint y) :=
  (isCoprodCompatible_iff_sigma L M a _).mpr
    ⟨rightAdjoint_zExtendFrameHom_isSigmaCompatible L
       (coprod.inl : L.presheaf ⟶ L.presheaf ⨿ M.presheaf)
       (coprod.desc α.natTrans β.natTrans) α (coprod.inl_desc α.natTrans β.natTrans) a y,
     rightAdjoint_zExtendFrameHom_isSigmaCompatible M
       (coprod.inr : M.presheaf ⟶ L.presheaf ⨿ M.presheaf)
       (coprod.desc α.natTrans β.natTrans) β (coprod.inr_desc α.natTrans β.natTrans) a y⟩

/-- Stagewise descended frame homomorphism `coprodSublocale L M a → Q(a)` induced by a cocone
`(α : L ⟶ Q, β : M ⟶ Q)` in `InternalFrm C`. -/
def internalFrmCoprodDescHom {Q : InternalFrm C} (α : L ⟶ Q) (β : M ⟶ Q) (a : C) :
    FrameHom (coprodSublocale L M a) (Q.presheaf.obj (op a)) where
  toFun w := zExtendFrameHom (M := Q) (coprod.desc α.natTrans β.natTrans) a w.1
  map_inf' x y :=
    map_inf (zExtendFrameHom (M := Q) (coprod.desc α.natTrans β.natTrans) a) x.1 y.1
  map_top' := map_top (zExtendFrameHom (M := Q) (coprod.desc α.natTrans β.natTrans) a)
  map_sSup' U := by
    let φa := zExtendFrameHom (coprodToForget L M α β) a
    let lFun : coprodSublocale L M a → Q.presheaf.obj (op a) := fun w ↦ φa w.1
    let rFun : Q.presheaf.obj (op a) → coprodSublocale L M a :=
      fun y ↦ ⟨φa.rightAdjoint y, rightAdjoint_zExtendFrameHom_coprodCompatible L M α β a y⟩
    have hgc : GaloisConnection lFun rFun := fun _ _ ↦ φa.le_rightAdjoint_iff.symm
    change lFun (sSup U) = sSup (lFun '' U)
    rw [hgc.l_sSup, sSup_image]

private theorem internalFrmCoprodDescHom_restrict {Q : InternalFrm C} (α : L ⟶ Q) (β : M ⟶ Q)
    (a : C) (x : ZCarrier ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) a) :
    internalFrmCoprodDescHom L M α β a ((coprodSublocale L M a).restrict x) =
      zExtendFrameHom (coprodToForget L M α β) a x := by
  let φa := zExtendFrameHom (coprodToForget L M α β) a
  refine eq_of_forall_ge_iff fun y ↦ ?_
  let ry : coprodSublocale L M a :=
    ⟨φa.rightAdjoint y, rightAdjoint_zExtendFrameHom_coprodCompatible L M α β a y⟩
  change φa (((coprodSublocale L M a).restrict x).1) ≤ y ↔ φa x ≤ y
  rw [← φa.le_rightAdjoint_iff, ← φa.le_rightAdjoint_iff]
  change ((coprodSublocale L M a).restrict x).1 ≤ ry.1 ↔ x ≤ ry.1
  exact ⟨fun h ↦ ((coprodSublocale L M a).giRestrict.gc.le_u_l x).trans h,
    fun h ↦ ((coprodSublocale L M a).giRestrict.gc x ry).mpr h⟩

/-- Universal descended internal frame morphism `internalFrmCoprod L M ⟶ Q` induced by `α : L ⟶ Q`
and `β : M ⟶ Q`. -/
def internalFrmCoprodDesc {Q : InternalFrm C} (α : L ⟶ Q) (β : M ⟶ Q) :
    internalFrmCoprod L M ⟶ Q where
  natTrans :=
    { app := fun a ↦ Frm.ofHom (internalFrmCoprodDescHom L M α β a.unop)
      naturality := fun {a' b'} k' ↦ by
        rcases a' with ⟨a⟩; rcases b' with ⟨b⟩; rcases k' with ⟨k⟩
        refine Frm.ext fun w ↦ ?_
        have hw : (coprodSublocale L M a).restrict w.1 = w := Sublocale.restrict_of_mem w.2
        let Φ := zFrmExtend (coprodToForget L M α β)
        have hnat := ConcreteCategory.congr_hom (C := Frm.{u}) (Φ.natTrans.naturality k.op) w.1
        change internalFrmCoprodDescHom L M α β b (coprodSublocaleRestrictMap L M k w) =
          (Q.presheaf.map k.op).hom (internalFrmCoprodDescHom L M α β a w)
        calc internalFrmCoprodDescHom L M α β b (coprodSublocaleRestrictMap L M k w)
            = internalFrmCoprodDescHom L M α β b
                ((coprodSublocale L M b).restrict
                  (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k w.1)) := by
              rw [coprodSublocale_restrict_zRestrict, hw]
          _ = zExtendFrameHom (coprodToForget L M α β) b
                (zRestrictFrameHom (L.presheaf ⨿ M.presheaf) k w.1) :=
              internalFrmCoprodDescHom_restrict L M α β b _
          _ = (Q.presheaf.map k.op).hom
                (zExtendFrameHom (coprodToForget L M α β) a w.1) := hnat
          _ = (Q.presheaf.map k.op).hom (internalFrmCoprodDescHom L M α β a w) := rfl }
  map_sigma {b a} k w := by
    let Φ := zFrmExtend (coprodToForget L M α β)
    calc internalFrmCoprodDescHom L M α β a (internalFrmCoprodSigma L M k w)
        = zExtendFrameHom (coprodToForget L M α β) a
            (zSigma ((L.presheaf ⨿ M.presheaf) ⋙ forgetFrmToSupLat) k w.1) :=
          internalFrmCoprodDescHom_restrict L M α β a _
      _ = Q.sigma k (zExtendFrameHom (coprodToForget L M α β) b w.1) := Φ.map_sigma k w.1
      _ = Q.sigma k (internalFrmCoprodDescHom L M α β b w) := rfl

private theorem internalFrmCoprodQuot_comp_desc {Q : InternalFrm C} (α : L ⟶ Q) (β : M ⟶ Q) :
    internalFrmCoprodQuot L M ≫ internalFrmCoprodDesc L M α β =
      zFrmExtend (coprodToForget L M α β) :=
  InternalFrm.hom_ext fun a x ↦ internalFrmCoprodDescHom_restrict L M α β a x

/-- The binary cofan `(internalFrmCoprodInl L M, internalFrmCoprodInr L M)` exhibits
`internalFrmCoprod L M` as a genuine categorical binary coproduct of `L` and `M` in
`InternalFrm C`. -/
def isColimitInternalFrmCoprod :
    IsColimit (BinaryCofan.mk (internalFrmCoprodInl L M) (internalFrmCoprodInr L M)) :=
  BinaryCofan.isColimitMk
    (fun s ↦ internalFrmCoprodDesc L M s.inl s.inr)
    (fun s ↦ by
      apply (forgetInternalFrm C).map_injective
      change coprod.inl ≫ ((zFrmUnit C).app (L.presheaf ⨿ M.presheaf) ≫
          (forgetInternalFrm C).map
            (internalFrmCoprodQuot L M ≫ internalFrmCoprodDesc L M s.inl s.inr)) =
        s.inl.natTrans
      rw [internalFrmCoprodQuot_comp_desc, zFrmUnit_comp_zFrmExtend]
      exact coprod.inl_desc s.inl.natTrans s.inr.natTrans)
    (fun s ↦ by
      apply (forgetInternalFrm C).map_injective
      change coprod.inr ≫ ((zFrmUnit C).app (L.presheaf ⨿ M.presheaf) ≫
          (forgetInternalFrm C).map
            (internalFrmCoprodQuot L M ≫ internalFrmCoprodDesc L M s.inl s.inr)) =
        s.inr.natTrans
      rw [internalFrmCoprodQuot_comp_desc, zFrmUnit_comp_zFrmExtend]
      exact coprod.inr_desc s.inl.natTrans s.inr.natTrans)
    (fun s m hinl hinr ↦ by
      have hquot : internalFrmCoprodQuot L M ≫ m =
          zFrmExtend (coprodToForget L M s.inl s.inr) := by
        refine zFrmExtend_unique ?_
        refine coprod.hom_ext ?_ ?_
        · let uQ : L.presheaf ⨿ M.presheaf ⟶
              ((zFrmFunctor C).obj (L.presheaf ⨿ M.presheaf)).presheaf :=
            (zFrmUnit C).app (L.presheaf ⨿ M.presheaf)
          let qN := (internalFrmCoprodQuot L M).natTrans
          change coprod.inl ≫ (uQ ≫ (qN ≫ m.natTrans)) =
            coprod.inl ≫ coprod.desc s.inl.natTrans s.inr.natTrans
          calc coprod.inl ≫ (uQ ≫ (qN ≫ m.natTrans))
              = coprod.inl ≫ ((uQ ≫ qN) ≫ m.natTrans) := by rw [Category.assoc uQ qN m.natTrans]
            _ = (coprod.inl ≫ (uQ ≫ qN)) ≫ m.natTrans := (Category.assoc _ _ _).symm
            _ = s.inl.natTrans := congrArg (forgetInternalFrm C).map hinl
            _ = coprod.inl ≫ coprod.desc s.inl.natTrans s.inr.natTrans :=
                (coprod.inl_desc _ _).symm
        · let uQ : L.presheaf ⨿ M.presheaf ⟶
              ((zFrmFunctor C).obj (L.presheaf ⨿ M.presheaf)).presheaf :=
            (zFrmUnit C).app (L.presheaf ⨿ M.presheaf)
          let qN := (internalFrmCoprodQuot L M).natTrans
          change coprod.inr ≫ (uQ ≫ (qN ≫ m.natTrans)) =
            coprod.inr ≫ coprod.desc s.inl.natTrans s.inr.natTrans
          calc coprod.inr ≫ (uQ ≫ (qN ≫ m.natTrans))
              = coprod.inr ≫ ((uQ ≫ qN) ≫ m.natTrans) := by rw [Category.assoc uQ qN m.natTrans]
            _ = (coprod.inr ≫ (uQ ≫ qN)) ≫ m.natTrans := (Category.assoc _ _ _).symm
            _ = s.inr.natTrans := congrArg (forgetInternalFrm C).map hinr
            _ = coprod.inr ≫ coprod.desc s.inl.natTrans s.inr.natTrans :=
                (coprod.inr_desc _ _).symm
      have heq := hquot.trans (internalFrmCoprodQuot_comp_desc L M s.inl s.inr).symm
      refine InternalFrm.hom_ext fun a w ↦ ?_
      let w' : coprodSublocale L M a := w
      have hw : (coprodSublocale L M a).restrict w'.1 = w' := Sublocale.restrict_of_mem w'.2
      change (m.natTrans.app (op a)).hom w' =
        ((internalFrmCoprodDesc L M s.inl s.inr).natTrans.app (op a)).hom w'
      rw [← hw]
      exact congrArg (fun η ↦ (η.natTrans.app (op a)).hom w'.1) heq)

/-- Existence of binary coproducts for every pair `L, M : InternalFrm C` when `C` has weak
pullbacks. -/
instance instHasBinaryCoproductInternalFrm : HasBinaryCoproduct L M :=
  ⟨⟨⟨BinaryCofan.mk (internalFrmCoprodInl L M) (internalFrmCoprodInr L M),
     isColimitInternalFrmCoprod L M⟩⟩⟩

end SublocaleQuotient

/-- When `C` is a small category with weak pullbacks, the category `InternalFrm C` of internal
frames in `[Cᵒᵖ, Set]` has all binary coproducts. -/
instance instHasBinaryCoproductsInternalFrm [HasWeakPullbacks C] :
    HasBinaryCoproducts (InternalFrm C) :=
  hasBinaryCoproducts_of_hasColimit_pair (InternalFrm C)

end InternalFrmBinaryCoproducts

/-! ### Part 4: Internal Hausdorffness and Hausdorff presheaves under `𝔷` -/

section InternalHausdorffness

variable {C : Type u} [SmallCategory C] [HasWeakPullbacks C]

/-- An internal frame `L : InternalFrm C` is *Hausdorff* if its categorical codiagonal
`coprod.desc (𝟙 L) (𝟙 L) : L ⨿ L ⟶ L` in `InternalFrm C` is a closed internal morphism
(`IsInternalClosedHom`). -/
def IsInternalHausdorff (L : InternalFrm C) : Prop :=
  IsInternalClosedHom (coprod.desc (𝟙 L) (𝟙 L))

theorem isInternalHausdorff_def (L : InternalFrm C) :
    IsInternalHausdorff L = IsInternalClosedHom (coprod.desc (𝟙 L) (𝟙 L)) := rfl

@[simp, grind =] theorem isInternalHausdorff_iff {L : InternalFrm C} :
    IsInternalHausdorff L ↔ IsInternalClosedHom (coprod.desc (𝟙 L) (𝟙 L)) := Iff.rfl

/-- `IsInternalHausdorff` is invariant under isomorphism in `InternalFrm C`. -/
theorem Iso.isInternalHausdorff_iff {L M : InternalFrm C} (e : L ≅ M) :
    IsInternalHausdorff L ↔ IsInternalHausdorff M := by
  have hcomm :
      coprod.desc (𝟙 L) (𝟙 L) ≫ e.hom =
        (coprod.mapIso e e).hom ≫ coprod.desc (𝟙 M) (𝟙 M) := by
    ext <;> simp
  exact isInternalClosedHom_arrowIso_iff (coprod.mapIso e e) e _ _ hcomm

/-- Transport `IsInternalHausdorff` along an isomorphism `e : L ≅ M` in `InternalFrm C`. -/
theorem IsInternalHausdorff.of_iso {L M : InternalFrm C} (e : L ≅ M) (hL : IsInternalHausdorff L) :
    IsInternalHausdorff M :=
  (Iso.isInternalHausdorff_iff e).mp hL

/-- Because `zFrmFunctor C` is a left adjoint (`zFrmAdjunction C`), it preserves colimits of every
size. -/
instance instPreservesColimitsOfSizeZFrmFunctor.{v', u'} :
    PreservesColimitsOfSize.{v', u'} (zFrmFunctor C) :=
  (zFrmAdjunction C).leftAdjoint_preservesColimits

/-- The image under `zFrmFunctor C` of the binary coproduct cofan of `L, M : Cᵒᵖ ⥤ Frm.{u}` is a
colimit cocone in `InternalFrm C`. -/
def isColimitMapCoconeZFrmBinaryCofan (L M : Cᵒᵖ ⥤ Frm.{u}) :
    IsColimit ((zFrmFunctor C).mapCocone
      (BinaryCofan.mk (coprod.inl : L ⟶ L ⨿ M) coprod.inr)) :=
  isColimitOfPreserves (zFrmFunctor C) (coprodIsCoprod L M)

/-- Canonical isomorphism
`(zFrmFunctor C).obj (L ⨿ M) ≅ (zFrmFunctor C).obj L ⨿ (zFrmFunctor C).obj M`
induced by colimit preservation of `zFrmFunctor C`. -/
def zCoprodIso (L M : Cᵒᵖ ⥤ Frm.{u}) :
    (zFrmFunctor C).obj (L ⨿ M) ≅ (zFrmFunctor C).obj L ⨿ (zFrmFunctor C).obj M :=
  (PreservesColimitPair.iso (zFrmFunctor C) L M).symm

/-- `zCoprodIso` intertwines `(zFrmFunctor C).map (coprod.desc f g)` with `coprod.desc` in
`InternalFrm C`. -/
theorem zCoprodIso_inv_comp_map_desc {L M N : Cᵒᵖ ⥤ Frm.{u}} (f : L ⟶ N) (g : M ⟶ N) :
    (zCoprodIso L M).inv ≫ (zFrmFunctor C).map (coprod.desc f g) =
      coprod.desc ((zFrmFunctor C).map f) ((zFrmFunctor C).map g) := by
  change coprodComparison (zFrmFunctor C) L M ≫ (zFrmFunctor C).map (coprod.desc f g) = _
  refine coprod.hom_ext ?_ ?_
  · rw [coprod.inl_desc, ← Category.assoc, inl_coprodComparison, ← (zFrmFunctor C).map_comp,
      coprod.inl_desc]
  · rw [coprod.inr_desc, ← Category.assoc, inr_coprodComparison, ← (zFrmFunctor C).map_comp,
      coprod.inr_desc]

end InternalHausdorffness

section PointwisePresheafCoproducts

variable {C : Type u} [SmallCategory C]

/-- Pointwise binary coproduct isomorphism `(L ⨿ M).obj (op a) ≅ L.obj (op a) ⨿ M.obj (op a)` in
`Frm.{u}` obtained from colimit preservation of `(evaluation Cᵒᵖ Frm.{u}).obj (op a)`. -/
def evalCoprodIso (L M : Cᵒᵖ ⥤ Frm.{u}) (a : C) :
    (L ⨿ M).obj (op a) ≅ L.obj (op a) ⨿ M.obj (op a) :=
  (PreservesColimitPair.iso ((evaluation Cᵒᵖ Frm.{u}).obj (op a)) L M).symm

/-- `evalCoprodIso` intertwines `(coprod.desc f g).app (op a)` with `coprod.desc` in `Frm.{u}`. -/
theorem evalCoprodIso_inv_comp_desc_app {L M N : Cᵒᵖ ⥤ Frm.{u}} (f : L ⟶ N) (g : M ⟶ N) (a : C) :
    (evalCoprodIso L M a).inv ≫ (coprod.desc f g).app (op a) =
      coprod.desc (f.app (op a)) (g.app (op a)) := by
  change coprodComparison ((evaluation Cᵒᵖ Frm.{u}).obj (op a)) L M ≫
      (coprod.desc f g).app (op a) = _
  refine coprod.hom_ext ?_ ?_
  · rw [coprod.inl_desc, ← Category.assoc, inl_coprodComparison]
    exact congrArg (fun η : L ⟶ N ↦ η.app (op a)) (coprod.inl_desc f g)
  · rw [coprod.inr_desc, ← Category.assoc, inr_coprodComparison]
    exact congrArg (fun η : M ⟶ N ↦ η.app (op a)) (coprod.inr_desc f g)

/-- The `op a`-component of the presheaf codiagonal `coprod.desc (𝟙 L) (𝟙 L) : L ⨿ L ⟶ L` is closed
if and only if the section frame `L.obj (op a)` satisfies `IsHausdorffFrame`. -/
theorem isClosedFrameHom_presheaf_codiag_app_iff (L : Cᵒᵖ ⥤ Frm.{u}) (a : C) :
    IsClosedFrameHom ((coprod.desc (𝟙 L) (𝟙 L)).app (op a)).hom ↔
      IsHausdorffFrame (L.obj (op a)) := by
  rw [← isClosedFrameHom_comp_left_iff (evalCoprodIso L L a).symm
    ((coprod.desc (𝟙 L) (𝟙 L)).app (op a))]
  change IsClosedFrameHom ((evalCoprodIso L L a).inv ≫ (coprod.desc (𝟙 L) (𝟙 L)).app (op a)).hom ↔ _
  rw [evalCoprodIso_inv_comp_desc_app]
  rfl

/-- If `L : Cᵒᵖ ⥤ Frm.{u}` is a presheaf of frames over a small category `C` with weak pullbacks
such that every section `L.obj (op a)` is Hausdorff, then its free internal frame
`(zFrmFunctor C).obj L` is internally Hausdorff (`IsInternalHausdorff`). -/
theorem isInternalHausdorff_zFrm [HasWeakPullbacks C] (L : Cᵒᵖ ⥤ Frm.{u})
    (hL : ∀ a : C, IsHausdorffFrame (L.obj (op a))) :
    IsInternalHausdorff ((zFrmFunctor C).obj L) := by
  rw [isInternalHausdorff_iff]
  have hcodiag : coprod.desc (𝟙 ((zFrmFunctor C).obj L)) (𝟙 ((zFrmFunctor C).obj L)) =
      (zCoprodIso L L).symm.hom ≫ (zFrmFunctor C).map (coprod.desc (𝟙 L) (𝟙 L)) := by
    have h := (zCoprodIso_inv_comp_map_desc (C := C) (𝟙 L) (𝟙 L)).symm
    rw [(zFrmFunctor C).map_id] at h
    exact h
  rw [hcodiag, isInternalClosedHom_comp_left_iff (zCoprodIso L L).symm]
  exact isInternalClosedHom_zFrmFunctor_map (coprod.desc (𝟙 L) (𝟙 L))
    fun a ↦ (isClosedFrameHom_presheaf_codiag_app_iff L a).mpr (hL a)

end PointwisePresheafCoproducts

/-! ### Part 5: Subobject classifier Hausdorffness and S. Henry's counterexample -/

section SubobjectClassifierAndCounterexample

/-- Over any small category `C` with weak pullbacks, `(zFrmFunctor C).obj (boolConstFrmPresheaf C)`
(`𝔷2`) is internally Hausdorff. -/
theorem isInternalHausdorff_zBoolConst (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    IsInternalHausdorff ((zFrmFunctor C).obj (boolConstFrmPresheaf C)) :=
  isInternalHausdorff_zFrm (boolConstFrmPresheaf C) fun _ ↦ isHausdorffFrame_ulift_bool

/-- Over any small category `C` with weak pullbacks, the subobject classifier internal frame
`sievesInternalFrm C` (`Ω`) of `[Cᵒᵖ, Set]` is internally Hausdorff. -/
theorem isInternalHausdorff_sievesInternalFrm (C : Type u) [SmallCategory C]
    [HasWeakPullbacks C] :
    IsInternalHausdorff (sievesInternalFrm C) :=
  (isInternalHausdorff_zBoolConst C).of_iso (zBoolConstIsoSievesInternalFrm C)

/-- Unique non-identity morphism `ULift.up false ⟶ ULift.up true` in `ULift.{u} Bool`. -/
def boolBotToTopHom : (ULift.up.{u} false : ULift.{u} Bool) ⟶ ULift.up.{u} true :=
  homOfLE (by decide)

/-- Order isomorphism `ULift.{u} (Fin 3) ≃o Sieve (ULift.up.{u} true)` sending `0, 1, 2` to the
empty sieve, the `{0 → 1}`-sieve, and the maximal sieve on `ULift.up true`. -/
def finThreeOrderIsoSievesBoolTrue :
    ULift.{u} (Fin 3) ≃o Sieve (ULift.up.{u} true) where
  toFun k :=
    { arrows := fun b _ ↦ (if b.down then (2 : Fin 3) else 1) ≤ k.down
      downward_closed := fun {b c} {_} hf g ↦ by
        have hcb : c.down ≤ b.down := g.down.down
        have hthresh : (if c.down then (2 : Fin 3) else 1) ≤
            (if b.down then (2 : Fin 3) else 1) := by
          cases hc : c.down <;> cases hb : b.down
          · exact le_rfl
          · decide
          · rw [hc, hb] at hcb; exact absurd hcb (by decide)
          · exact le_rfl
        exact hthresh.trans hf }
  invFun S := by
    classical
    exact if S.arrows (𝟙 (ULift.up.{u} true)) then .up 2
      else if S.arrows boolBotToTopHom then .up 1 else .up 0
  left_inv := fun ⟨k⟩ ↦ by
    classical
    refine ULift.ext ?_
    fin_cases k <;> simp
  right_inv S := by
    classical
    ext b f
    cases b with | up bv =>
    cases bv
    · have hf : f = boolBotToTopHom := Subsingleton.elim _ _
      subst hf
      by_cases hid : S.arrows (𝟙 (ULift.up.{u} true))
      · have hbot : S.arrows boolBotToTopHom := by
          simpa using S.downward_closed hid boolBotToTopHom
        simp [hid, hbot]
      · by_cases hbot : S.arrows boolBotToTopHom <;> simp [hid, hbot]
    · have hf : f = 𝟙 (ULift.up.{u} true) := Subsingleton.elim _ _
      subst hf
      by_cases hid : S.arrows (𝟙 (ULift.up.{u} true))
      · simp [hid]
      · by_cases hbot : S.arrows boolBotToTopHom <;> simp [hid, hbot]
  map_rel_iff' := fun {a b} ↦ by
    rcases a with ⟨k₁⟩; rcases b with ⟨k₂⟩
    refine ⟨fun h ↦ ?_, fun (h : k₁ ≤ k₂) c _ hc ↦ hc.trans h⟩
    have h₁ : (1 : Fin 3) ≤ k₁ → (1 : Fin 3) ≤ k₂ := @h (ULift.up false) boolBotToTopHom
    have h₂ : (2 : Fin 3) ≤ k₁ → (2 : Fin 3) ≤ k₂ :=
      @h (ULift.up true) (𝟙 (ULift.up.{u} true))
    change k₁ ≤ k₂
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all

/-- Order isomorphism `Sieve (ULift.up.{u} true) ≃o ULift.{u} (Fin 3)` identifying the section
`Ω(1)` of the subobject classifier of `[(ULift Bool)ᵒᵖ, Set]` with the three-element Sierpiński
frame. -/
def sievesBoolTrueOrderIsoFinThree :
    Sieve (ULift.up.{u} true) ≃o ULift.{u} (Fin 3) :=
  finThreeOrderIsoSievesBoolTrue.symm

/-- The section `(sievesInternalFrm (ULift.{u} Bool)).presheaf.obj (op (ULift.up true))` (`Ω(1)`)
is not a Hausdorff frame. -/
theorem not_isHausdorffFrame_sievesInternalFrm_bool_true :
    ¬ IsHausdorffFrame
      ((sievesInternalFrm (ULift.{u} Bool)).presheaf.obj (op (ULift.up.{u} true))) := by
  intro hH
  exact not_isHausdorffFrame_ulift_fin_three
    ((OrderIso.isHausdorffFrame_iff sievesBoolTrueOrderIsoFinThree).mp hH)

/-- Explicit witness on the two-object poset category `ULift.{u} Bool`: the subobject classifier
`sievesInternalFrm (ULift.{u} Bool)` is internally Hausdorff, while its section at `ULift.up true`
is not Hausdorff. -/
theorem sievesInternalFrm_bool_hausdorff_not_section_hausdorff :
    IsInternalHausdorff (sievesInternalFrm (ULift.{u} Bool)) ∧
      ¬ IsHausdorffFrame
        ((sievesInternalFrm (ULift.{u} Bool)).presheaf.obj (op (ULift.up.{u} true))) :=
  ⟨isInternalHausdorff_sievesInternalFrm (ULift.{u} Bool),
   not_isHausdorffFrame_sievesInternalFrm_bool_true⟩

/-- Sections of an internally Hausdorff frame need not be Hausdorff: over `ULift.{u} Bool`, there
exists an internally Hausdorff frame `L` (`sievesInternalFrm (ULift.{u} Bool)`) and an object `a`
(`ULift.up true`) whose section frame `L(a)` fails `IsHausdorffFrame`. -/
theorem exists_isInternalHausdorff_section_not_hausdorff :
    ∃ (L : InternalFrm (ULift.{u} Bool)) (a : ULift.{u} Bool),
      IsInternalHausdorff L ∧ ¬ IsHausdorffFrame (L.presheaf.obj (op a)) :=
  ⟨sievesInternalFrm (ULift.{u} Bool), ULift.up.{u} true,
   sievesInternalFrm_bool_hausdorff_not_section_hausdorff.1,
   sievesInternalFrm_bool_hausdorff_not_section_hausdorff.2⟩

end SubobjectClassifierAndCounterexample

end Papers.arxiv_2606_21273
