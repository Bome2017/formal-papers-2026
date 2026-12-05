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

public import PaperLib.CategoryTheory.Sites.HeytingSieve.Basic
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Topos.Sheaf
public import Papers.arxiv_2606_21273.FreeInternalSupLat
public import Papers.arxiv_2606_21273.IdealAdjunctions

/-!
# Free Internal Frame on a Presheaf of Frames and Internal Ideal Completions

Formalizes applications of the free internal suplattice functor `𝔷` to internal power objects,
down-set completions, and the subobject classifier of `[Cᵒᵖ, Set]`, constructs the category
`InternalFrm C` of internal frames in `[Cᵒᵖ, Set]` with its left-adjoint free internal frame
functor `zFrmFunctor C : (Cᵒᵖ ⥤ Frm.{u}) ⥤ InternalFrm C`, and derives the internal ideal
adjunctions over presheaves of join-semilattices and bounded distributive lattices, under
standard Lean axioms.

## Main declarations

- `forgetFrmToSupLat`, `internalSupLatForgetToType`, `powerPresheafFunctor`,
  `powerPresheafAdjunction`, `InternalPoset`, `internalPosetEquivalence`,
  `internalSupLatForgetToPartOrd`, `lowerSetPresheafFunctor`, `lowerSetPresheafAdjunction`,
  `lowerSetInternalPosetAdjunction`.
- `InternalFrm`, `InternalFrm.ofIsPullback`, `InternalFrm.ofNatIso`, `InternalFrm.toInternalSupLat`,
  `InternalFrm.Hom`, `toInternalSupLatFunctor`, `forgetInternalFrm`, `constFrmInternal`,
  `boolConstInternalFrm`, `groupoidInternalFrm`.
- `zCarrierFrame`, `zRestrictFrameHom`, `zFrmPresheaf`, `zSigma_frobenius`, `zInternalFrmObj`,
  `zMapFrameHom`, `zInternalFrmMap`, `zFrmFunctor`, `zUnitFrameHom`, `zFrmUnit`, `zExtendFrameHom`,
  `zFrmExtend`, `zFrmUnit_comp_zFrmExtend`, `zFrmExtend_unique`, `zFrmCounit`, `zFrmAdjunction`.
- `boolConstFrmPresheaf`, `sievesFrmPresheaf`, `zBoolConstOrderIsoSieve`,
  `zBoolConstNatIsoSievesFrm`, `zBoolConstNatIsoSieves`, `sievesInternalFrm`,
  `zBoolConstIsoSievesInternalFrm`, `zBoolConstClassifier`, `powerPresheafTerminalIsoZBoolConst`.
- `internalSupLatForgetToSemilatSup`, `internalSupLatIdlFunctor`, `internalSupLatIdlAdjunction`,
  `internalFrmForgetToBddDistLat`, `internalFrmIdlFunctor`, `internalFrmIdlAdjunction`,
  `constDiamondM3Presheaf`, `not_distrib_idl_constDiamondM3Presheaf`,
  `not_distrib_internalSupLatIdl_constDiamondM3`.

## Source correspondence

- `internal_frames.tex`:
  - Corollary 2.4 (lines 449–461): `internalSupLatForgetToType`, `powerPresheafFunctor`,
    `powerPresheafAdjunction`.
  - Example 2.5 (lines 462–464): `boolConstFrmPresheaf`, `sievesFrmPresheaf`,
    `zBoolConstOrderIsoSieve`, `zBoolConstNatIsoSievesFrm`, `zBoolConstNatIsoSieves`,
    `sievesInternalFrm`, `zBoolConstIsoSievesInternalFrm`, `zBoolConstClassifier`,
    `powerPresheafTerminalIsoZBoolConst`.
  - Corollary 2.6 (lines 465–475): `InternalPoset`, `internalPosetEquivalence`,
    `internalSupLatForgetToPartOrd`, `lowerSetPresheafFunctor`, `lowerSetPresheafAdjunction`,
    `lowerSetInternalPosetAdjunction`.
  - Section 2.2 & Theorem 2.7 (lines 477–525): `InternalFrm`, `forgetInternalFrm`,
    `toInternalSupLatFunctor`, `zCarrierFrame`, `zFrmPresheaf`, `zSigma_frobenius`,
    `zInternalFrmObj`, `zInternalFrmMap`, `zFrmFunctor`, `zFrmUnit`, `zFrmExtend`, `zFrmCounit`,
    `zFrmAdjunction`.
  - Corollary 2.9 (lines 529–539): `internalSupLatIdlAdjunction`, `internalFrmIdlAdjunction`,
    `constDiamondM3Presheaf`, `not_distrib_idl_constDiamondM3Presheaf`,
    `not_distrib_internalSupLatIdl_constDiamondM3`.

## Formalization Notes

- Section 2, Corollary 2.9 (`internal_frames.tex`, lines 529–539) states that the internal ideal
  object $\mathrm{Idl}_{\hat{\mathcal{C}}}(L) = \mathfrak{z}(\mathrm{Idl} \circ L)$ of an internal
  join-semilattice $L$ lies in $\mathbf{Frm}[\mathcal{C}^{\mathrm{op}}, \mathbf{Set}]$, citing an
  adjunction $\mathrm{Idl} \dashv u : \mathbf{Frm} \to \mathbf{JSLat}$. Over general
  join-semilattices (`SemilatSupCat`), $\mathrm{Idl} \circ L$ and
  $\mathfrak{z}(\mathrm{Idl} \circ L)$ land in internal suplattices (`internalSupLatIdlAdjunction`)
  and can fail binary distributivity, as witnessed on `constDiamondM3Presheaf`
  (`not_distrib_ideal_diamondM3`, `not_distrib_internalSupLatIdl_constDiamondM3`). Restricting to
  presheaves of bounded distributive lattices (`BddDistLat`) yields `internalFrmIdlAdjunction`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Papers.arxiv_2606_21273

/-! ### Part 1: Forgetful functor `Frm ⥤ SupLat`, internal power objects, and down-set objects -/

/-- Forgetful functor `Frm.{u} ⥤ FormalTopology.SupLat.{u}`. -/
def forgetFrmToSupLat : Frm.{u} ⥤ FormalTopology.SupLat.{u} where
  obj L := FormalTopology.SupLat.of L.carrier
  map {L _} f := FormalTopology.SupLat.ofHom { toFun := f.hom, map_sSup' := map_sSup f.hom }

theorem forgetFrmToSupLat_def (L : Frm.{u}) :
    forgetFrmToSupLat.obj L = FormalTopology.SupLat.of L.carrier := rfl
@[grind =] theorem forgetFrmToSupLat_obj (L : Frm.{u}) :
    (forgetFrmToSupLat.obj L : Type u) = L.carrier := rfl
@[simp, grind =] theorem forgetFrmToSupLat_map_apply {L M : Frm.{u}} (f : L ⟶ M) (x : L) :
    (forgetFrmToSupLat.map f).hom x = f.hom x := rfl

instance instFaithfulForgetFrmToSupLat : forgetFrmToSupLat.{u}.Faithful where
  map_injective {L M} _ _ h := Frm.ext fun x ↦
    congrArg (fun k : forgetFrmToSupLat.obj L ⟶ forgetFrmToSupLat.obj M ↦ k.hom x) h

section PowerAndLowerSetPresheaves

/-- Underlying-presheaf forgetful functor `InternalSupLat C ⥤ (Cᵒᵖ ⥤ Type u)`. -/
def internalSupLatForgetToType (C : Type u) [SmallCategory C] :
    InternalSupLat C ⥤ (Cᵒᵖ ⥤ Type u) :=
  forgetInternalSupLat C ⋙
    (Functor.whiskeringRight Cᵒᵖ FormalTopology.SupLat.{u} (Type u)).obj forgetSupLatToType
theorem internalSupLatForgetToType_def (C : Type u) [SmallCategory C] :
    internalSupLatForgetToType C = forgetInternalSupLat C ⋙
      (Functor.whiskeringRight Cᵒᵖ FormalTopology.SupLat.{u} (Type u)).obj forgetSupLatToType := rfl
@[grind =] theorem internalSupLatForgetToType_obj {C : Type u} [SmallCategory C]
    (M : InternalSupLat C) :
    (internalSupLatForgetToType C).obj M = M.presheaf ⋙ forgetSupLatToType := rfl
@[grind =] theorem internalSupLatForgetToType_map_app_apply {C : Type u} [SmallCategory C]
    {L M : InternalSupLat C} (φ : L ⟶ M) (a : C) (x : L.presheaf.obj (op a)) :
    ((internalSupLatForgetToType C).map φ).app (op a) x = (φ.natTrans.app (op a)).hom x := rfl

/-- Internal power-object functor `P_{Ĉ} = 𝔷(P ∘ -) : (Cᵒᵖ ⥤ Type u) ⥤ InternalSupLat C`. -/
def powerPresheafFunctor (C : Type u) [SmallCategory C] : (Cᵒᵖ ⥤ Type u) ⥤ InternalSupLat C :=
  (Functor.whiskeringRight Cᵒᵖ (Type u) FormalTopology.SupLat.{u}).obj powerSetFunctor ⋙
    zSupLatFunctor C
theorem powerPresheafFunctor_def (C : Type u) [SmallCategory C] :
    powerPresheafFunctor C =
      (Functor.whiskeringRight Cᵒᵖ (Type u) FormalTopology.SupLat.{u}).obj powerSetFunctor ⋙
        zSupLatFunctor C := rfl
@[grind =] theorem powerPresheafFunctor_obj {C : Type u} [SmallCategory C] (X : Cᵒᵖ ⥤ Type u) :
    (powerPresheafFunctor C).obj X = zInternalSupLatObj (X ⋙ powerSetFunctor) := rfl

/-- Internal power-object adjunction `powerPresheafFunctor C ⊣ internalSupLatForgetToType C`. -/
def powerPresheafAdjunction (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    powerPresheafFunctor C ⊣ internalSupLatForgetToType C :=
  (powerSetAdjunction.whiskerRight Cᵒᵖ).comp (zSupLatAdjunction C)
theorem powerPresheafAdjunction_def (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    powerPresheafAdjunction C = (powerSetAdjunction.whiskerRight Cᵒᵖ).comp (zSupLatAdjunction C) :=
  rfl

/-- Componentwise unit formula for `powerPresheafAdjunction C`: `x ↦ (f ↦ {X(f)(x)})`. -/
@[grind =] theorem val_powerPresheafAdjunction_unit_app {C : Type u} [SmallCategory C]
    [HasWeakPullbacks C] (X : Cᵒᵖ ⥤ Type u) (a : C) (x : X.obj (op a)) {b : C} (f : b ⟶ a) :
    (((powerPresheafAdjunction C).unit.app X).app (op a) x :
      ZCarrier (X ⋙ powerSetFunctor) a).val f = ({X.map f.op x} : Set (X.obj (op b))) := by
  rw [powerPresheafAdjunction_def, Adjunction.comp_unit_app]; exact Set.image_singleton

/-- Componentwise counit formula for `powerPresheafAdjunction C` at `M`. -/
@[grind =] theorem powerPresheafAdjunction_counit_app_apply {C : Type u} [SmallCategory C]
    [HasWeakPullbacks C] (M : InternalSupLat C) (a : C)
    (u : ZCarrier ((internalSupLatForgetToType C).obj M ⋙ powerSetFunctor) a) :
    (((powerPresheafAdjunction C).counit.app M).natTrans.app (op a)).hom u =
      ⨆ (b : C) (f : b ⟶ a), M.sigma f (sSup (u.val f)) := by
  rw [powerPresheafAdjunction_def, Adjunction.comp_counit_app]
  change (⨆ (b : C) (f : b ⟶ a), M.sigma f
    ((powerSetAdjunction.counit.app (M.presheaf.obj (op b))).hom (u.val f))) = _
  exact iSup_congr fun b ↦ iSup_congr fun f ↦ congrArg (M.sigma f)
    (powerSetAdjunction_counit_app_apply (M.presheaf.obj (op b)) (u.val f))

/-- An internal poset in `[Cᵒᵖ, Set]`: a set-valued presheaf with monotone restrictions. -/
structure InternalPoset (C : Type u) [SmallCategory C] : Type (u + 1) where
  /-- The underlying set-valued presheaf. -/
  carrier : Cᵒᵖ ⥤ Type u
  /-- Stagewise partial order on `carrier.obj a`. -/
  ord : ∀ a : Cᵒᵖ, PartialOrder (carrier.obj a)
  /-- Monotonicity of every restriction map `carrier.map f`. -/
  map_mono : ∀ ⦃a b : Cᵒᵖ⦄ (f : a ⟶ b),
    @Monotone _ _ (ord a).toPreorder (ord b).toPreorder (carrier.map f)

namespace InternalPoset
variable {C : Type u} [SmallCategory C]
attribute [instance] InternalPoset.ord

/-- A morphism of internal posets in `[Cᵒᵖ, Set]`. -/
@[ext] structure Hom (X Y : InternalPoset C) : Type u where
  /-- Underlying natural transformation of set-valued presheaves. -/
  natTrans : X.carrier ⟶ Y.carrier
  /-- Stagewise monotonicity at every object `a : Cᵒᵖ`. -/
  monotone_app : ∀ a : Cᵒᵖ, Monotone (natTrans.app a)

instance instCategory : Category.{u} (InternalPoset C) where
  Hom := Hom
  id X := { natTrans := 𝟙 X.carrier, monotone_app := fun _ _ _ h ↦ h }
  comp f g := { natTrans := f.natTrans ≫ g.natTrans,
                monotone_app := fun a ↦ (g.monotone_app a).comp (f.monotone_app a) }

@[ext] theorem hom_ext {X Y : InternalPoset C} {f g : X ⟶ Y} (h : f.natTrans = g.natTrans) :
    f = g := Hom.ext h
@[simp, grind =] theorem id_natTrans (X : InternalPoset C) :
    (𝟙 X : X ⟶ X).natTrans = 𝟙 X.carrier := rfl
@[simp, grind =] theorem comp_natTrans {X Y Z : InternalPoset C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).natTrans = f.natTrans ≫ g.natTrans := rfl
end InternalPoset

/-- Functor `InternalPoset C ⥤ (Cᵒᵖ ⥤ PartOrd.{u})` bundling stagewise partial orders. -/
def internalPosetToPresheaf (C : Type u) [SmallCategory C] :
    InternalPoset C ⥤ (Cᵒᵖ ⥤ PartOrd.{u}) where
  obj X := { obj := fun a ↦ PartOrd.of (X.carrier.obj a),
             map := fun f ↦ PartOrd.ofHom ⟨X.carrier.map f, X.map_mono f⟩,
             map_id := fun a ↦ PartOrd.ext fun x ↦
               ConcreteCategory.congr_hom (X.carrier.map_id a) x,
             map_comp := fun f g ↦ PartOrd.ext fun x ↦
               ConcreteCategory.congr_hom (X.carrier.map_comp f g) x }
  map φ := { app := fun a ↦ PartOrd.ofHom ⟨φ.natTrans.app a, φ.monotone_app a⟩,
             naturality := fun _ _ f ↦ PartOrd.ext fun x ↦
               ConcreteCategory.congr_hom (φ.natTrans.naturality f) x }

/-- Inverse functor `(Cᵒᵖ ⥤ PartOrd.{u}) ⥤ InternalPoset C`. -/
def presheafToInternalPoset (C : Type u) [SmallCategory C] :
    (Cᵒᵖ ⥤ PartOrd.{u}) ⥤ InternalPoset C where
  obj P := { carrier := P ⋙ forget PartOrd.{u}, ord := fun a ↦ (P.obj a).str,
             map_mono := fun _ _ f ↦ (P.map f).hom.monotone }
  map α := { natTrans := Functor.whiskerRight α (forget PartOrd.{u}),
             monotone_app := fun a ↦ (α.app a).hom.monotone }

/-- Categorical equivalence `InternalPoset C ≌ (Cᵒᵖ ⥤ PartOrd.{u})`. -/
def internalPosetEquivalence (C : Type u) [SmallCategory C] :
    InternalPoset C ≌ (Cᵒᵖ ⥤ PartOrd.{u}) where
  functor := internalPosetToPresheaf C
  inverse := presheafToInternalPoset C
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ({ natTrans := 𝟙 X.carrier, monotone_app := fun _ _ _ h ↦ h } :
          X ⟶ (presheafToInternalPoset C).obj ((internalPosetToPresheaf C).obj X))
        inv := ({ natTrans := 𝟙 X.carrier, monotone_app := fun _ _ _ h ↦ h } :
          (presheafToInternalPoset C).obj ((internalPosetToPresheaf C).obj X) ⟶ X)
        hom_inv_id := InternalPoset.hom_ext (Category.id_comp _)
        inv_hom_id := InternalPoset.hom_ext (Category.id_comp _) })
    (fun _ ↦ by ext : 3; rfl)
  counitIso := NatIso.ofComponents
    (fun P ↦ NatIso.ofComponents
      (fun a ↦ PartOrd.Iso.mk (OrderIso.refl (P.obj a) :
        ((presheafToInternalPoset C ⋙ internalPosetToPresheaf C).obj P).obj a ≃o P.obj a))
      (fun _ ↦ PartOrd.ext fun _ ↦ rfl))
    (fun _ ↦ NatTrans.ext (funext fun _ ↦ PartOrd.ext fun _ ↦ rfl))
  functor_unitIso_comp _ := NatTrans.ext (funext fun _ ↦ PartOrd.ext fun _ ↦ rfl)

/-- Forgetful functor `InternalSupLat C ⥤ (Cᵒᵖ ⥤ PartOrd.{u})`. -/
def internalSupLatForgetToPartOrd (C : Type u) [SmallCategory C] :
    InternalSupLat C ⥤ (Cᵒᵖ ⥤ PartOrd.{u}) :=
  forgetInternalSupLat C ⋙
    (Functor.whiskeringRight Cᵒᵖ FormalTopology.SupLat.{u} PartOrd.{u}).obj forgetSupLatToPartOrd
theorem internalSupLatForgetToPartOrd_def (C : Type u) [SmallCategory C] :
    internalSupLatForgetToPartOrd C = forgetInternalSupLat C ⋙
      (Functor.whiskeringRight Cᵒᵖ FormalTopology.SupLat.{u} PartOrd.{u}).obj
        forgetSupLatToPartOrd := rfl
@[grind =] theorem internalSupLatForgetToPartOrd_obj {C : Type u} [SmallCategory C]
    (M : InternalSupLat C) :
    (internalSupLatForgetToPartOrd C).obj M = M.presheaf ⋙ forgetSupLatToPartOrd := rfl

/-- Internal down-set functor `D_{Ĉ} = 𝔷(D ∘ -) : (Cᵒᵖ ⥤ PartOrd.{u}) ⥤ InternalSupLat C`. -/
def lowerSetPresheafFunctor (C : Type u) [SmallCategory C] :
    (Cᵒᵖ ⥤ PartOrd.{u}) ⥤ InternalSupLat C :=
  (Functor.whiskeringRight Cᵒᵖ PartOrd.{u} FormalTopology.SupLat.{u}).obj lowerSetFunctor ⋙
    zSupLatFunctor C
theorem lowerSetPresheafFunctor_def (C : Type u) [SmallCategory C] :
    lowerSetPresheafFunctor C =
      (Functor.whiskeringRight Cᵒᵖ PartOrd.{u} FormalTopology.SupLat.{u}).obj lowerSetFunctor ⋙
        zSupLatFunctor C := rfl
@[grind =] theorem lowerSetPresheafFunctor_obj {C : Type u} [SmallCategory C]
    (P : Cᵒᵖ ⥤ PartOrd.{u}) :
    (lowerSetPresheafFunctor C).obj P = zInternalSupLatObj (P ⋙ lowerSetFunctor) := rfl

/-- Internal down-set adjunction `lowerSetPresheafFunctor C ⊣ internalSupLatForgetToPartOrd C`. -/
def lowerSetPresheafAdjunction (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    lowerSetPresheafFunctor C ⊣ internalSupLatForgetToPartOrd C :=
  (lowerSetAdjunction.whiskerRight Cᵒᵖ).comp (zSupLatAdjunction C)
theorem lowerSetPresheafAdjunction_def (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    lowerSetPresheafAdjunction C =
      (lowerSetAdjunction.whiskerRight Cᵒᵖ).comp (zSupLatAdjunction C) := rfl

/-- Componentwise unit formula for `lowerSetPresheafAdjunction C`: `p ↦ (f ↦ Iic (P(f) p))`. -/
@[grind =] theorem val_lowerSetPresheafAdjunction_unit_app {C : Type u} [SmallCategory C]
    [HasWeakPullbacks C] (P : Cᵒᵖ ⥤ PartOrd.{u}) (a : C) (p : P.obj (op a)) {b : C} (f : b ⟶ a) :
    (((lowerSetPresheafAdjunction C).unit.app P).app (op a) p :
      ZCarrier (P ⋙ lowerSetFunctor) a).val f = LowerSet.Iic ((P.map f.op) p) := by
  rw [lowerSetPresheafAdjunction_def, Adjunction.comp_unit_app]
  exact LowerSet.existsMap_Iic (P.map f.op).hom p

/-- Internal down-set adjunction transported across `internalPosetEquivalence C`. -/
def lowerSetInternalPosetAdjunction (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    (internalPosetToPresheaf C ⋙ lowerSetPresheafFunctor C) ⊣
      (internalSupLatForgetToPartOrd C ⋙ presheafToInternalPoset C) :=
  (internalPosetEquivalence C).toAdjunction.comp (lowerSetPresheafAdjunction C)

end PowerAndLowerSetPresheaves

/-! ### Part 2: Internal frames in `[Cᵒᵖ, Set]` and forgetful functors -/

/-- An internal frame in `[Cᵒᵖ, Set]`: a presheaf of frames `presheaf` whose restriction morphisms
admit left adjoints `sigma f ⊣ presheaf.map f.op` satisfying Beck–Chevalley on weak pullback
squares and Frobenius reciprocity `sigma r (presheaf(r) u ⊓ v) = u ⊓ sigma r v`. -/
@[ext] structure InternalFrm (C : Type u) [SmallCategory C] : Type (u + 1) where
  /-- The underlying presheaf of frames. -/
  presheaf : Cᵒᵖ ⥤ Frm.{u}
  /-- The internal indexed supremum maps `Σ_f : L(b) → L(a)` along `f : b ⟶ a`. -/
  sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → presheaf.obj (op b) → presheaf.obj (op a)
  /-- Left adjointness `Σ_f ⊣ L(f)` for every morphism `f : b ⟶ a`. -/
  gc : ∀ ⦃b a : C⦄ (f : b ⟶ a), GaloisConnection (sigma f) (presheaf.map f.op).hom
  /-- The Beck–Chevalley condition `L(s)(Σ_r u) = Σ_q(L(p) u)` on every weak pullback square. -/
  beckChevalley : ∀ ⦃d b c a : C⦄ {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a},
    IsWeakPullbackSq p q r s → ∀ u : presheaf.obj (op b),
      (presheaf.map s.op).hom (sigma r u) = sigma q ((presheaf.map p.op).hom u)
  /-- Frobenius reciprocity `Σ_r(L(r) u ⊓ v) = u ⊓ Σ_r v` for all `r : b ⟶ a`. -/
  frobenius : ∀ ⦃b a : C⦄ (r : b ⟶ a) (u : presheaf.obj (op a)) (v : presheaf.obj (op b)),
    sigma r ((presheaf.map r.op).hom u ⊓ v) = u ⊓ sigma r v

namespace InternalFrm
section BasicAPI
variable {C : Type u} [SmallCategory C]

/-- Construct an `InternalFrm C` from Beck–Chevalley on genuine pullback squares. -/
def ofIsPullback [HasPullbacks C] (presheaf : Cᵒᵖ ⥤ Frm.{u})
    (sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → presheaf.obj (op b) → presheaf.obj (op a))
    (gc : ∀ ⦃b a : C⦄ (f : b ⟶ a), GaloisConnection (sigma f) (presheaf.map f.op).hom)
    (bc : ∀ ⦃d b c a : C⦄ {p : d ⟶ b} {q : d ⟶ c} {r : b ⟶ a} {s : c ⟶ a},
      IsPullback p q r s → ∀ u : presheaf.obj (op b),
        (presheaf.map s.op).hom (sigma r u) = sigma q ((presheaf.map p.op).hom u))
    (frob : ∀ ⦃b a : C⦄ (r : b ⟶ a) (u : presheaf.obj (op a)) (v : presheaf.obj (op b)),
      sigma r ((presheaf.map r.op).hom u ⊓ v) = u ⊓ sigma r v) : InternalFrm C where
  presheaf := presheaf
  sigma := sigma
  gc := gc
  beckChevalley := by
    exact (beckChevalley_weak_iff_isPullback (presheaf ⋙ forgetFrmToSupLat) sigma
      (fun _ _ f u v ↦ gc f u v)).mpr fun _ _ _ _ {_ _ _ _} hpb u ↦ bc hpb u
  frobenius := frob

@[simp, grind =] theorem ofIsPullback_presheaf [HasPullbacks C] (presheaf : Cᵒᵖ ⥤ Frm.{u})
    (sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → presheaf.obj (op b) → presheaf.obj (op a))
    {gc bc frob} : (ofIsPullback presheaf sigma gc bc frob).presheaf = presheaf := rfl
@[simp, grind =] theorem ofIsPullback_sigma [HasPullbacks C] (presheaf : Cᵒᵖ ⥤ Frm.{u})
    (sigma : ∀ ⦃b a : C⦄, (b ⟶ a) → presheaf.obj (op b) → presheaf.obj (op a))
    {gc bc frob} {b a : C} (f : b ⟶ a) :
    (ofIsPullback presheaf sigma gc bc frob).sigma f = sigma f := rfl

/-- An internal frame is uniquely determined by its underlying presheaf of frames. -/
theorem ext_presheaf {M₁ M₂ : InternalFrm C} (h : M₁.presheaf = M₂.presheaf) : M₁ = M₂ := by
  rcases M₁ with ⟨P₁, s₁, gc₁, bc₁, fr₁⟩; rcases M₂ with ⟨P₂, s₂, gc₂, bc₂, fr₂⟩
  dsimp only at h; subst h; congr; funext b a f u
  exact (gc₁ f).l_unique (gc₂ f) fun _ ↦ rfl

/-- Underlying internal suplattice `M.toInternalSupLat : InternalSupLat C`. -/
def toInternalSupLat (M : InternalFrm C) : InternalSupLat C where
  presheaf := M.presheaf ⋙ forgetFrmToSupLat
  sigma := M.sigma
  gc _ _ f u v := M.gc f u v
  beckChevalley _ _ _ _ {_ _ _ _} hsq u := M.beckChevalley hsq u
theorem toInternalSupLat_def (M : InternalFrm C) :
    M.toInternalSupLat.presheaf = M.presheaf ⋙ forgetFrmToSupLat := rfl
@[grind =] theorem toInternalSupLat_presheaf (M : InternalFrm C) :
    M.toInternalSupLat.presheaf = M.presheaf ⋙ forgetFrmToSupLat := rfl
@[simp, grind =] theorem toInternalSupLat_sigma (M : InternalFrm C) {b a : C} (f : b ⟶ a) :
    M.toInternalSupLat.sigma f = M.sigma f := rfl

/-- Bundle `M.sigma f` as a supremum-preserving homomorphism `sSupHom`. -/
def sigmaSupHom (M : InternalFrm C) {b a : C} (f : b ⟶ a) :
    sSupHom (M.presheaf.obj (op b)) (M.presheaf.obj (op a)) where
  toFun := M.sigma f
  map_sSup' S := M.toInternalSupLat.sigma_sSup f S
theorem sigmaSupHom_def (M : InternalFrm C) {b a : C} (f : b ⟶ a) :
    ⇑(M.sigmaSupHom f) = M.sigma f := rfl
@[simp, grind =] theorem sigmaSupHom_apply (M : InternalFrm C) {b a : C} (f : b ⟶ a)
    (u : M.presheaf.obj (op b)) : M.sigmaSupHom f u = M.sigma f u := rfl
theorem sigma_le_iff (M : InternalFrm C) {b a : C} (f : b ⟶ a)
    {u : M.presheaf.obj (op b)} {v : M.presheaf.obj (op a)} :
    M.sigma f u ≤ v ↔ u ≤ (M.presheaf.map f.op).hom v := M.gc f u v
theorem le_map_sigma (M : InternalFrm C) {b a : C} (f : b ⟶ a)
    (u : M.presheaf.obj (op b)) : u ≤ (M.presheaf.map f.op).hom (M.sigma f u) := (M.gc f).le_u_l u
theorem sigma_map_le (M : InternalFrm C) {b a : C} (f : b ⟶ a)
    (v : M.presheaf.obj (op a)) : M.sigma f ((M.presheaf.map f.op).hom v) ≤ v := (M.gc f).l_u_le v
@[simp, grind =] theorem sigma_bot (M : InternalFrm C) {b a : C} (f : b ⟶ a) :
    M.sigma f ⊥ = ⊥ := (M.gc f).l_bot
@[simp, grind =] theorem sigma_sup (M : InternalFrm C) {b a : C} (f : b ⟶ a)
    (u v : M.presheaf.obj (op b)) : M.sigma f (u ⊔ v) = M.sigma f u ⊔ M.sigma f v := (M.gc f).l_sup
theorem sigma_sSup (M : InternalFrm C) {b a : C} (f : b ⟶ a)
    (S : Set (M.presheaf.obj (op b))) : M.sigma f (sSup S) = sSup (M.sigma f '' S) :=
  M.toInternalSupLat.sigma_sSup f S
theorem sigma_iSup (M : InternalFrm C) {b a : C} (f : b ⟶ a) {ι : Sort*}
    (u : ι → M.presheaf.obj (op b)) : M.sigma f (⨆ i, u i) = ⨆ i, M.sigma f (u i) :=
  M.toInternalSupLat.sigma_iSup f u
theorem sigma_mono (M : InternalFrm C) {b a : C} (f : b ⟶ a) : Monotone (M.sigma f) :=
  (M.gc f).monotone_l
@[simp, grind =] theorem sigma_id (M : InternalFrm C) (a : C) (u : M.presheaf.obj (op a)) :
    M.sigma (𝟙 a) u = u := M.toInternalSupLat.sigma_id a u
theorem sigma_comp (M : InternalFrm C) {c b a : C} (g : c ⟶ b) (f : b ⟶ a)
    (u : M.presheaf.obj (op c)) : M.sigma (g ≫ f) u = M.sigma f (M.sigma g u) :=
  M.toInternalSupLat.sigma_comp g f u
theorem frobenius_right (M : InternalFrm C) {b a : C} (r : b ⟶ a) (v : M.presheaf.obj (op b))
    (u : M.presheaf.obj (op a)) :
    M.sigma r (v ⊓ (M.presheaf.map r.op).hom u) = M.sigma r v ⊓ u := by
  rw [inf_comm, M.frobenius r u v, inf_comm]

/-- Transport an `InternalFrm C` structure along a natural isomorphism `e : M.presheaf ≅ P`. -/
def ofNatIso (M : InternalFrm C) {P : Cᵒᵖ ⥤ Frm.{u}} (e : M.presheaf ≅ P) : InternalFrm C where
  presheaf := P
  sigma {b a} r u := (e.hom.app (op a)).hom (M.sigma r ((e.inv.app (op b)).hom u))
  gc {b a} r u v := by
    have hinv_hom : ∀ {c : C} (y : P.obj (op c)),
        (e.hom.app (op c)).hom ((e.inv.app (op c)).hom y) = y := fun {c} y ↦
      ConcreteCategory.congr_hom (C := Frm.{u}) (e.inv_hom_id_app (op c)) y
    have hhom_inv : ∀ (x : M.presheaf.obj (op a)),
        (e.inv.app (op a)).hom ((e.hom.app (op a)).hom x) = x := fun x ↦
      ConcreteCategory.congr_hom (C := Frm.{u}) (e.hom_inv_id_app (op a)) x
    have hnat : (M.presheaf.map r.op).hom ((e.inv.app (op a)).hom v) =
        (e.inv.app (op b)).hom ((P.map r.op).hom v) :=
      (ConcreteCategory.congr_hom (C := Frm.{u}) (e.inv.naturality r.op) v).symm
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := (hhom_inv _).symm.trans_le (OrderHomClass.mono (e.inv.app (op a)).hom h)
      have h'' := ((M.gc r _ _).mp h').trans_eq hnat
      exact (hinv_hom u).symm.trans_le
        ((OrderHomClass.mono (e.hom.app (op b)).hom h'').trans_eq (hinv_hom _))
    · have h'' := (OrderHomClass.mono (e.inv.app (op b)).hom h).trans_eq hnat.symm
      exact (OrderHomClass.mono (e.hom.app (op a)).hom ((M.gc r _ _).mpr h'')).trans_eq (hinv_hom v)
  beckChevalley {_ b _ _} {p q r s} hsq u := by
    have hnat_s := ConcreteCategory.congr_hom (C := Frm.{u}) (e.hom.naturality s.op)
      (M.sigma r ((e.inv.app (op b)).hom u))
    have hnat_p := ConcreteCategory.congr_hom (C := Frm.{u}) (e.inv.naturality p.op) u
    simp only [Frm.hom_comp, FrameHom.comp_apply] at hnat_s hnat_p
    rw [← hnat_s, M.beckChevalley hsq, hnat_p]
  frobenius {_ a} r u v := by
    have hnat_r := ConcreteCategory.congr_hom (C := Frm.{u}) (e.inv.naturality r.op) u
    have hinv_hom_a := ConcreteCategory.congr_hom (C := Frm.{u}) (e.inv_hom_id_app (op a)) u
    simp only [Frm.hom_comp, FrameHom.comp_apply] at hnat_r
    simp only [Frm.hom_comp, FrameHom.comp_apply, Frm.hom_id, FrameHom.id_apply] at hinv_hom_a
    rw [map_inf, hnat_r, M.frobenius, map_inf, hinv_hom_a]
end BasicAPI

section Category
variable {C : Type u} [SmallCategory C]

/-- A morphism of internal frames `L → M` in `[Cᵒᵖ, Set]`. -/
@[ext] structure Hom (L M : InternalFrm C) : Type u where
  /-- The underlying natural transformation of presheaves of frames. -/
  natTrans : L.presheaf ⟶ M.presheaf
  /-- Commutation with internal indexed suprema along every `f : b ⟶ a`. -/
  map_sigma : ∀ ⦃b a : C⦄ (f : b ⟶ a) (u : L.presheaf.obj (op b)),
    (natTrans.app (op a)).hom (L.sigma f u) = M.sigma f ((natTrans.app (op b)).hom u)

instance instCategory : Category.{u} (InternalFrm C) where
  Hom := Hom
  id L := { natTrans := 𝟙 L.presheaf, map_sigma := by intro _ _ _ _; simp }
  comp φ ψ := { natTrans := φ.natTrans ≫ ψ.natTrans,
                map_sigma := by intro _ _ _ _; simp [φ.map_sigma, ψ.map_sigma] }

@[ext] theorem hom_ext {L M : InternalFrm C} {φ ψ : L ⟶ M}
    (h : ∀ (a : C) (u : L.presheaf.obj (op a)),
      (φ.natTrans.app (op a)).hom u = (ψ.natTrans.app (op a)).hom u) : φ = ψ :=
  Hom.ext <| NatTrans.ext <| funext fun a ↦ Frm.ext (h a.unop)
@[simp, grind =] theorem id_natTrans (L : InternalFrm C) :
    (𝟙 L : L ⟶ L).natTrans = 𝟙 L.presheaf := rfl
@[simp, grind =] theorem comp_natTrans {L M N : InternalFrm C} (φ : L ⟶ M) (ψ : M ⟶ N) :
    (φ ≫ ψ).natTrans = φ.natTrans ≫ ψ.natTrans := rfl
@[simp, grind =] theorem id_app_apply (L : InternalFrm C) (a : C) (u : L.presheaf.obj (op a)) :
    ((𝟙 L : L ⟶ L).natTrans.app (op a)).hom u = u := rfl
@[simp, grind =] theorem comp_app_apply {L M N : InternalFrm C} (φ : L ⟶ M) (ψ : M ⟶ N) (a : C)
    (u : L.presheaf.obj (op a)) :
    ((φ ≫ ψ).natTrans.app (op a)).hom u =
      (ψ.natTrans.app (op a)).hom ((φ.natTrans.app (op a)).hom u) := rfl

/-- Isomorphism `M ≅ M.ofNatIso e` in `InternalFrm C` induced by `e : M.presheaf ≅ P`. -/
def isoOfNatIso (M : InternalFrm C) {P : Cᵒᵖ ⥤ Frm.{u}} (e : M.presheaf ≅ P) :
    M ≅ M.ofNatIso e where
  hom :=
    { natTrans := e.hom
      map_sigma := fun {b a} r u ↦ by
        have h := ConcreteCategory.congr_hom (C := Frm.{u}) (e.hom_inv_id_app (op b)) u
        simp only [Frm.hom_comp, FrameHom.comp_apply, Frm.hom_id, FrameHom.id_apply] at h
        change (e.hom.app (op a)).hom (M.sigma r u) =
          (e.hom.app (op a)).hom (M.sigma r ((e.inv.app (op b)).hom ((e.hom.app (op b)).hom u)))
        rw [h] }
  inv :=
    { natTrans := e.inv
      map_sigma := fun {b a} r u ↦ by
        have h := ConcreteCategory.congr_hom (C := Frm.{u}) (e.hom_inv_id_app (op a))
          (M.sigma r ((e.inv.app (op b)).hom u))
        simp only [Frm.hom_comp, FrameHom.comp_apply, Frm.hom_id, FrameHom.id_apply] at h
        exact h }
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id
end Category
end InternalFrm

/-- Forgetful functor `InternalFrm C ⥤ InternalSupLat C`. -/
def toInternalSupLatFunctor (C : Type u) [SmallCategory C] :
    InternalFrm C ⥤ InternalSupLat C where
  obj M := M.toInternalSupLat
  map φ := { natTrans := Functor.whiskerRight φ.natTrans forgetFrmToSupLat,
             map_sigma := φ.map_sigma }
theorem toInternalSupLatFunctor_def (C : Type u) [SmallCategory C] :
    (toInternalSupLatFunctor C).obj = InternalFrm.toInternalSupLat := rfl
@[grind =] theorem toInternalSupLatFunctor_obj {C : Type u} [SmallCategory C]
    (M : InternalFrm C) : (toInternalSupLatFunctor C).obj M = M.toInternalSupLat := rfl
@[simp, grind =] theorem toInternalSupLatFunctor_map_natTrans {C : Type u} [SmallCategory C]
    {L M : InternalFrm C} (φ : L ⟶ M) :
    ((toInternalSupLatFunctor C).map φ).natTrans =
      Functor.whiskerRight φ.natTrans forgetFrmToSupLat := rfl

instance instFaithfulToInternalSupLatFunctor (C : Type u) [SmallCategory C] :
    (toInternalSupLatFunctor C).Faithful where
  map_injective {L M} _ _ h := InternalFrm.hom_ext fun a u ↦
    congrArg (fun η : (toInternalSupLatFunctor C).obj L ⟶ (toInternalSupLatFunctor C).obj M ↦
      (η.natTrans.app (op a)).hom u) h

/-- Forgetful functor `U : InternalFrm C ⥤ (Cᵒᵖ ⥤ Frm.{u})`. -/
def forgetInternalFrm (C : Type u) [SmallCategory C] : InternalFrm C ⥤ (Cᵒᵖ ⥤ Frm.{u}) where
  obj M := M.presheaf
  map φ := φ.natTrans
theorem forgetInternalFrm_def (C : Type u) [SmallCategory C] :
    (forgetInternalFrm C).obj = InternalFrm.presheaf := rfl
@[grind =] theorem forgetInternalFrm_obj {C : Type u} [SmallCategory C] (M : InternalFrm C) :
    (forgetInternalFrm C).obj M = M.presheaf := rfl
@[simp, grind =] theorem forgetInternalFrm_map {C : Type u} [SmallCategory C]
    {L M : InternalFrm C} (φ : L ⟶ M) : (forgetInternalFrm C).map φ = φ.natTrans := rfl

instance instFaithfulForgetInternalFrm (C : Type u) [SmallCategory C] :
    (forgetInternalFrm C).Faithful where
  map_injective h := InternalFrm.Hom.ext h

theorem forgetInternalFrm_comp_forgetFrmToSupLat (C : Type u) [SmallCategory C] :
    forgetInternalFrm C ⋙
      (Functor.whiskeringRight Cᵒᵖ Frm.{u} FormalTopology.SupLat.{u}).obj forgetFrmToSupLat =
      toInternalSupLatFunctor C ⋙ forgetInternalSupLat C := rfl

/-- Constant internal frame `(Functor.const Cᵒᵖ).obj F` associated to any frame `F : Frm.{u}`. -/
def constFrmInternal (C : Type u) [SmallCategory C] (F : Frm.{u}) : InternalFrm C where
  presheaf := (Functor.const Cᵒᵖ).obj F
  sigma _ _ _ u := u
  gc _ _ _ _ _ := Iff.rfl
  beckChevalley _ _ _ _ {_ _ _ _} _ _ := rfl
  frobenius _ _ _ _ _ := rfl

/-- Constant internal frame on `ULift.{u} Bool` over `ULift.{u} Bool`. -/
def boolConstInternalFrm : InternalFrm (ULift.{u} Bool) :=
  constFrmInternal (ULift.{u} Bool) (Frm.of (ULift.{u} Bool))

instance instInhabitedInternalFrm (C : Type u) [SmallCategory C] : Inhabited (InternalFrm C) :=
  ⟨constFrmInternal C (Frm.of (ULift.{u} Bool))⟩

/-- Over any small groupoid `G`, every frame-valued presheaf `L : Gᵒᵖ ⥤ Frm.{u}` carries a
canonical `InternalFrm G` structure with `sigma f := L(f⁻¹)`. -/
def groupoidInternalFrm {G : Type u} [Groupoid.{u} G] (L : Gᵒᵖ ⥤ Frm.{u}) : InternalFrm G where
  presheaf := L
  sigma _ _ f u := (L.map (Groupoid.inv f).op).hom u
  gc {b a} f u v := by
    have h₁ : ∀ x : L.obj (op b), (L.map f.op).hom ((L.map (Groupoid.inv f).op).hom x) = x :=
      fun x ↦ by
        rw [← FrameHom.comp_apply, ← Frm.hom_comp, ← L.map_comp, ← op_comp, Groupoid.comp_inv,
          op_id, L.map_id, Frm.hom_id, FrameHom.id_apply]
    have h₂ : ∀ y : L.obj (op a), (L.map (Groupoid.inv f).op).hom ((L.map f.op).hom y) = y :=
      fun y ↦ by
        rw [← FrameHom.comp_apply, ← Frm.hom_comp, ← L.map_comp, ← op_comp, Groupoid.inv_comp,
          op_id, L.map_id, Frm.hom_id, FrameHom.id_apply]
    exact ⟨fun h ↦ (h₁ u).symm.trans_le (OrderHomClass.mono (L.map f.op).hom h),
      fun h ↦ (OrderHomClass.mono (L.map (Groupoid.inv f).op).hom h).trans_eq (h₂ v)⟩
  beckChevalley {_ _ _ _} {p q r s} hsq u := by
    have hcomm : s ≫ Groupoid.inv r = Groupoid.inv q ≫ p := by
      calc s ≫ Groupoid.inv r
          = (Groupoid.inv q ≫ q) ≫ s ≫ Groupoid.inv r := by rw [Groupoid.inv_comp, Category.id_comp]
        _ = Groupoid.inv q ≫ (q ≫ s) ≫ Groupoid.inv r := by simp only [Category.assoc]
        _ = Groupoid.inv q ≫ (p ≫ r) ≫ Groupoid.inv r := by rw [hsq.w]
        _ = Groupoid.inv q ≫ p := by rw [Category.assoc, Groupoid.comp_inv, Category.comp_id]
    rw [← FrameHom.comp_apply, ← Frm.hom_comp, ← L.map_comp, ← op_comp, hcomm, op_comp,
      L.map_comp, Frm.hom_comp, FrameHom.comp_apply]
  frobenius {_ _} r u v := by
    rw [map_inf, ← FrameHom.comp_apply, ← Frm.hom_comp, ← L.map_comp, ← op_comp,
      Groupoid.inv_comp, op_id, L.map_id, Frm.hom_id, FrameHom.id_apply]

/-! ### Part 3: Free internal frame functor `zFrmFunctor` and adjunction `zFrmAdjunction` -/

section ZFrmConstruction
variable {C : Type u} [SmallCategory C]

private def zVal {L : Cᵒᵖ ⥤ Frm.{u}} {a b : C} (u : ZCarrier (L ⋙ forgetFrmToSupLat) a)
    (f : b ⟶ a) : L.obj (op b) := u.val f

/-- Componentwise frame structure on `ZCarrier (L ⋙ forgetFrmToSupLat) a` for `L : Cᵒᵖ ⥤ Frm.{u}`,
extending `ZCarrier.instCompleteLattice` without lattice diamonds. -/
instance zCarrierFrame (L : Cᵒᵖ ⥤ Frm.{u}) (a : C) :
    Order.Frame (ZCarrier (L ⋙ forgetFrmToSupLat) a) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun u S c f ↦ by
        rw [ZCarrier.val_inf, ZCarrier.val_sSup]
        simp_rw [ZCarrier.val_iSup, ZCarrier.val_inf]
        exact (inf_iSup₂_eq (α := L.obj (op c)) (a := zVal u f)).le }

/-- Transition frame homomorphism `(𝔷L)(r)` along `r : b ⟶ a` for `L : Cᵒᵖ ⥤ Frm.{u}`. -/
def zRestrictFrameHom (L : Cᵒᵖ ⥤ Frm.{u}) {b a : C} (r : b ⟶ a) :
    FrameHom (ZCarrier (L ⋙ forgetFrmToSupLat) a) (ZCarrier (L ⋙ forgetFrmToSupLat) b) where
  toFun := zRestrict (L ⋙ forgetFrmToSupLat) r
  map_inf' _ _ := ZCarrier.ext fun _ _ ↦ rfl
  map_top' := ZCarrier.ext fun _ _ ↦ rfl
  map_sSup' S := (zRestrict (L ⋙ forgetFrmToSupLat) r).map_sSup' S
theorem zRestrictFrameHom_def (L : Cᵒᵖ ⥤ Frm.{u}) {b a : C} (r : b ⟶ a)
    (u : ZCarrier (L ⋙ forgetFrmToSupLat) a) :
    zRestrictFrameHom L r u = zRestrict (L ⋙ forgetFrmToSupLat) r u := rfl
@[simp, grind =] theorem val_zRestrictFrameHom (L : Cᵒᵖ ⥤ Frm.{u}) {b a : C} (r : b ⟶ a)
    (u : ZCarrier (L ⋙ forgetFrmToSupLat) a) {c : C} (h : c ⟶ b) :
    (zRestrictFrameHom L r u).val h = u.val (h ≫ r) := rfl
@[simp] theorem zRestrictFrameHom_id (L : Cᵒᵖ ⥤ Frm.{u}) (a : C) :
    zRestrictFrameHom L (𝟙 a) = FrameHom.id (ZCarrier (L ⋙ forgetFrmToSupLat) a) := by
  refine DFunLike.ext _ _ fun _ ↦ ZCarrier.ext fun _ _ ↦ ?_; simp
@[simp] theorem zRestrictFrameHom_comp (L : Cᵒᵖ ⥤ Frm.{u}) {c b a : C} (g : c ⟶ b) (r : b ⟶ a) :
    zRestrictFrameHom L (g ≫ r) = (zRestrictFrameHom L g).comp (zRestrictFrameHom L r) := by
  refine DFunLike.ext _ _ fun _ ↦ ZCarrier.ext fun _ _ ↦ ?_; simp [Category.assoc]

/-- The underlying presheaf of frames `𝔷L : Cᵒᵖ ⥤ Frm.{u}` associated to `L : Cᵒᵖ ⥤ Frm.{u}`. -/
def zFrmPresheaf (L : Cᵒᵖ ⥤ Frm.{u}) : Cᵒᵖ ⥤ Frm.{u} where
  obj a := Frm.of (ZCarrier (L ⋙ forgetFrmToSupLat) a.unop)
  map r := Frm.ofHom (zRestrictFrameHom L r.unop)
  map_id a := Frm.hom_ext (zRestrictFrameHom_id L a.unop)
  map_comp r g := Frm.hom_ext (zRestrictFrameHom_comp L g.unop r.unop)
theorem zFrmPresheaf_def (L : Cᵒᵖ ⥤ Frm.{u}) (a : C) :
    (zFrmPresheaf L).obj (op a) = Frm.of (ZCarrier (L ⋙ forgetFrmToSupLat) a) := rfl
@[grind =] theorem zFrmPresheaf_obj (L : Cᵒᵖ ⥤ Frm.{u}) (a : C) :
    (zFrmPresheaf L).obj (op a) = Frm.of (ZCarrier (L ⋙ forgetFrmToSupLat) a) := rfl
@[simp, grind =] theorem zFrmPresheaf_map (L : Cᵒᵖ ⥤ Frm.{u}) {b a : C} (r : b ⟶ a) :
    ((zFrmPresheaf L).map r.op).hom = zRestrictFrameHom L r := rfl
theorem zFrmPresheaf_comp_forgetFrmToSupLat (L : Cᵒᵖ ⥤ Frm.{u}) :
    zFrmPresheaf L ⋙ forgetFrmToSupLat = zPresheaf (L ⋙ forgetFrmToSupLat) := rfl

/-- Frobenius reciprocity `Σ_r^{𝔷L}(𝔷L(r) u ⊓ v) = u ⊓ Σ_r^{𝔷L} v` on `ZCarrier`. -/
theorem zSigma_frobenius (L : Cᵒᵖ ⥤ Frm.{u}) {b a : C} (r : b ⟶ a)
    (u : ZCarrier (L ⋙ forgetFrmToSupLat) a) (v : ZCarrier (L ⋙ forgetFrmToSupLat) b) :
    zSigma (L ⋙ forgetFrmToSupLat) r (zRestrictFrameHom L r u ⊓ v) =
      u ⊓ zSigma (L ⋙ forgetFrmToSupLat) r v := by
  refine ZCarrier.ext fun c f ↦ ?_
  rw [val_zSigma, ZCarrier.val_inf, val_zSigma]
  refine (iSup_congr fun g ↦ iSup_congr fun hgr ↦ ?_).trans
    (inf_iSup₂_eq (α := L.obj (op c)) (a := zVal u f)).symm
  rw [ZCarrier.val_inf, val_zRestrictFrameHom, hgr]; rfl

/-- The free internal frame `𝔷L : InternalFrm C` on a presheaf of frames `L : Cᵒᵖ ⥤ Frm.{u}`. -/
def zInternalFrmObj (L : Cᵒᵖ ⥤ Frm.{u}) : InternalFrm C where
  presheaf := zFrmPresheaf L
  sigma _ _ r := zSigma (L ⋙ forgetFrmToSupLat) r
  gc _ _ r := gc_zSigma_zRestrict (L ⋙ forgetFrmToSupLat) r
  beckChevalley _ _ _ _ {_ _ _ _} hpq u := zSigma_beckChevalley (L ⋙ forgetFrmToSupLat) hpq u
  frobenius _ _ r u v := zSigma_frobenius L r u v
theorem zInternalFrmObj_def (L : Cᵒᵖ ⥤ Frm.{u}) :
    (zInternalFrmObj L).presheaf = zFrmPresheaf L := rfl
@[grind =] theorem zInternalFrmObj_presheaf (L : Cᵒᵖ ⥤ Frm.{u}) :
    (zInternalFrmObj L).presheaf = zFrmPresheaf L := rfl
@[simp, grind =] theorem zInternalFrmObj_sigma (L : Cᵒᵖ ⥤ Frm.{u}) {b a : C} (r : b ⟶ a)
    (u : ZCarrier (L ⋙ forgetFrmToSupLat) b) :
    (zInternalFrmObj L).sigma r u = zSigma (L ⋙ forgetFrmToSupLat) r u := rfl
@[simp, grind =] theorem zInternalFrmObj_toInternalSupLat (L : Cᵒᵖ ⥤ Frm.{u}) :
    (zInternalFrmObj L).toInternalSupLat = zInternalSupLatObj (L ⋙ forgetFrmToSupLat) := rfl

/-- Componentwise frame homomorphism induced by `φ : L ⟶ M` in `Cᵒᵖ ⥤ Frm.{u}`. -/
def zMapFrameHom {L M : Cᵒᵖ ⥤ Frm.{u}} (φ : L ⟶ M) (a : C) :
    FrameHom (ZCarrier (L ⋙ forgetFrmToSupLat) a) (ZCarrier (M ⋙ forgetFrmToSupLat) a) where
  toFun := zMapSupHom (Functor.whiskerRight φ forgetFrmToSupLat) a
  map_inf' u v := by
    refine ZCarrier.ext fun b f ↦ ?_
    exact (map_inf (φ.app (op b)).hom (zVal u f) (zVal v f) :
      (φ.app (op b)).hom (zVal u f ⊓ zVal v f) =
        (φ.app (op b)).hom (zVal u f) ⊓ (φ.app (op b)).hom (zVal v f))
  map_top' := by
    exact ZCarrier.ext fun b _ ↦ (map_top (φ.app (op b)).hom : (φ.app (op b)).hom ⊤ = ⊤)
  map_sSup' S := (zMapSupHom (Functor.whiskerRight φ forgetFrmToSupLat) a).map_sSup' S
@[simp, grind =] theorem val_zMapFrameHom {L M : Cᵒᵖ ⥤ Frm.{u}} (φ : L ⟶ M) (a : C)
    (u : ZCarrier (L ⋙ forgetFrmToSupLat) a) {b : C} (f : b ⟶ a) :
    (zMapFrameHom φ a u).val f = (φ.app (op b)).hom (u.val f) := rfl

/-- Action `𝔷φ : zInternalFrmObj L ⟶ zInternalFrmObj M` on `φ : L ⟶ M`. -/
def zInternalFrmMap {L M : Cᵒᵖ ⥤ Frm.{u}} (φ : L ⟶ M) :
    zInternalFrmObj L ⟶ zInternalFrmObj M where
  natTrans := { app := fun a ↦ Frm.ofHom (zMapFrameHom φ a.unop),
                naturality := fun _ _ _ ↦ Frm.ext fun _ ↦ ZCarrier.ext fun _ _ ↦ rfl }
  map_sigma := (zInternalSupLatMap (Functor.whiskerRight φ forgetFrmToSupLat)).map_sigma
theorem zInternalFrmMap_def {L M : Cᵒᵖ ⥤ Frm.{u}} (φ : L ⟶ M) (a : C) :
    ((zInternalFrmMap φ).natTrans.app (op a)).hom = zMapFrameHom φ a := rfl
@[simp, grind =] theorem val_zInternalFrmMap_app {L M : Cᵒᵖ ⥤ Frm.{u}} (φ : L ⟶ M) (a : C)
    (u : ZCarrier (L ⋙ forgetFrmToSupLat) a) {b : C} (f : b ⟶ a) :
    (((zInternalFrmMap φ).natTrans.app (op a)).hom u :
      ZCarrier (M ⋙ forgetFrmToSupLat) a).val f = (φ.app (op b)).hom (u.val f) := rfl
@[simp] theorem zInternalFrmMap_id (L : Cᵒᵖ ⥤ Frm.{u}) :
    zInternalFrmMap (𝟙 L) = 𝟙 (zInternalFrmObj L) :=
  InternalFrm.hom_ext fun _ _ ↦ ZCarrier.ext fun ⦃_⦄ _ ↦ rfl
@[simp] theorem zInternalFrmMap_comp {L M N : Cᵒᵖ ⥤ Frm.{u}} (φ : L ⟶ M) (ψ : M ⟶ N) :
    zInternalFrmMap (φ ≫ ψ) = zInternalFrmMap φ ≫ zInternalFrmMap ψ :=
  InternalFrm.hom_ext fun _ _ ↦ ZCarrier.ext fun ⦃_⦄ _ ↦ rfl
end ZFrmConstruction

/-- The free internal frame functor `𝔷 : (Cᵒᵖ ⥤ Frm.{u}) ⥤ InternalFrm C`. -/
def zFrmFunctor (C : Type u) [SmallCategory C] : (Cᵒᵖ ⥤ Frm.{u}) ⥤ InternalFrm C where
  obj := zInternalFrmObj
  map := zInternalFrmMap
theorem zFrmFunctor_def (C : Type u) [SmallCategory C] :
    (zFrmFunctor C).obj = zInternalFrmObj := rfl
@[grind =] theorem zFrmFunctor_obj {C : Type u} [SmallCategory C] (L : Cᵒᵖ ⥤ Frm.{u}) :
    (zFrmFunctor C).obj L = zInternalFrmObj L := rfl
@[simp, grind =] theorem zFrmFunctor_map {C : Type u} [SmallCategory C] {L M : Cᵒᵖ ⥤ Frm.{u}}
    (φ : L ⟶ M) : (zFrmFunctor C).map φ = zInternalFrmMap φ := rfl
theorem zFrmFunctor_comp_toInternalSupLatFunctor (C : Type u) [SmallCategory C] :
    zFrmFunctor C ⋙ toInternalSupLatFunctor C =
      (Functor.whiskeringRight Cᵒᵖ Frm.{u} FormalTopology.SupLat.{u}).obj forgetFrmToSupLat ⋙
        zSupLatFunctor C := rfl

/-- Sectionwise unit frame homomorphism `η_L^a : L(a) → ZCarrier (L ⋙ forgetFrmToSupLat) a`. -/
def zUnitFrameHom {C : Type u} [SmallCategory C] (L : Cᵒᵖ ⥤ Frm.{u}) (a : C) :
    FrameHom (L.obj (op a)) (ZCarrier (L ⋙ forgetFrmToSupLat) a) where
  toFun := zUnitSupHom (L ⋙ forgetFrmToSupLat) a
  map_inf' x y := ZCarrier.ext fun _ f ↦
    (map_inf (L.map f.op).hom x y :
      (L.map f.op).hom (x ⊓ y) = (L.map f.op).hom x ⊓ (L.map f.op).hom y)
  map_top' := ZCarrier.ext fun _ f ↦ (map_top (L.map f.op).hom : (L.map f.op).hom ⊤ = ⊤)
  map_sSup' S := (zUnitSupHom (L ⋙ forgetFrmToSupLat) a).map_sSup' S
@[simp, grind =] theorem val_zUnitFrameHom {C : Type u} [SmallCategory C] (L : Cᵒᵖ ⥤ Frm.{u})
    (a : C) (x : L.obj (op a)) {b : C} (f : b ⟶ a) :
    (zUnitFrameHom L a x).val f = (L.map f.op).hom x := rfl

/-- Unit natural transformation `η : 𝟭 _ ⟶ zFrmFunctor C ⋙ forgetInternalFrm C`. -/
def zFrmUnit (C : Type u) [SmallCategory C] :
    𝟭 (Cᵒᵖ ⥤ Frm.{u}) ⟶ zFrmFunctor C ⋙ forgetInternalFrm C where
  app L :=
    { app := fun a ↦ Frm.ofHom (zUnitFrameHom L a.unop)
      naturality := fun a' b' r' ↦ by
        rcases a' with ⟨a⟩; rcases b' with ⟨b⟩; rcases r' with ⟨r⟩
        refine Frm.ext fun x ↦ ZCarrier.ext fun _ h ↦ ?_
        change (L.map h.op).hom ((L.map r.op).hom x) = (L.map (h ≫ r).op).hom x
        rw [op_comp, L.map_comp, Frm.hom_comp, FrameHom.comp_apply] }
  naturality {L M} φ := by
    ext a' x; rcases a' with ⟨a⟩; refine ZCarrier.ext fun b f ↦ ?_
    change (M.map f.op).hom ((φ.app (op a)).hom x) = (φ.app (op b)).hom ((L.map f.op).hom x)
    have hnat := congrArg (fun k ↦ k.hom x) (φ.naturality f.op)
    simp only [Frm.hom_comp, FrameHom.comp_apply] at hnat; exact hnat.symm
theorem zFrmUnit_def {C : Type u} [SmallCategory C] (L : Cᵒᵖ ⥤ Frm.{u}) (a : C) :
    (((zFrmUnit C).app L).app (op a)).hom = zUnitFrameHom L a := rfl
@[grind =] theorem val_zFrmUnit_app {C : Type u} [SmallCategory C] (L : Cᵒᵖ ⥤ Frm.{u}) (a : C)
    (x : L.obj (op a)) {b : C} (f : b ⟶ a) :
    ((((zFrmUnit C).app L).app (op a)).hom x : ZCarrier (L ⋙ forgetFrmToSupLat) a).val f =
      (L.map f.op).hom x := rfl
theorem whiskerRight_zFrmUnit_app {C : Type u} [SmallCategory C] (L : Cᵒᵖ ⥤ Frm.{u}) :
    Functor.whiskerRight ((zFrmUnit C).app L) forgetFrmToSupLat =
      (zSupLatUnit C).app (L ⋙ forgetFrmToSupLat) := rfl

section ZFrmAdjunctionLemmas
variable {C : Type u} [SmallCategory C]

/-- Sectionwise frame homomorphism `ZCarrier (L ⋙ forgetFrmToSupLat) a → M(a)` extending
`φ : L ⟶ U(M)` in a category `C` with weak pullbacks, preserving `⊤` via `Σ_{𝟙 a}` and binary
meets via Frobenius reciprocity and Beck–Chevalley on weak pullbacks. -/
def zExtendFrameHom [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ Frm.{u}} {M : InternalFrm C}
    (φ : L ⟶ (forgetInternalFrm C).obj M) (a : C) :
    FrameHom (ZCarrier (L ⋙ forgetFrmToSupLat) a) (M.presheaf.obj (op a)) :=
  let φ' : L ⟶ M.presheaf := φ
  let φSup : L ⋙ forgetFrmToSupLat ⟶ (forgetInternalSupLat C).obj M.toInternalSupLat :=
    Functor.whiskerRight φ' forgetFrmToSupLat
  { toFun := zExtendSupHom φSup a
    map_top' := by
      refine top_unique ?_
      change ⊤ ≤ ⨆ (b : C) (f : b ⟶ a),
        M.sigma f ((φ'.app (op b)).hom (zVal (⊤ : ZCarrier (L ⋙ forgetFrmToSupLat) a) f))
      have hid : M.sigma (𝟙 a)
          ((φ'.app (op a)).hom (zVal (⊤ : ZCarrier (L ⋙ forgetFrmToSupLat) a) (𝟙 a))) = ⊤ := by
        change M.sigma (𝟙 a) ((φ'.app (op a)).hom ⊤) = ⊤; rw [map_top, M.sigma_id]
      exact hid ▸ le_iSup_of_le a (le_iSup
        (fun f : a ⟶ a ↦ M.sigma f ((φ'.app (op a)).hom
          (zVal (⊤ : ZCarrier (L ⋙ forgetFrmToSupLat) a) f))) (𝟙 a))
    map_inf' := fun u v ↦ by
      refine le_antisymm
        (le_inf (OrderHomClass.mono (zExtendSupHom φSup a) inf_le_left)
          (OrderHomClass.mono (zExtendSupHom φSup a) inf_le_right)) ?_
      change (⨆ (b : C) (g : b ⟶ a), M.sigma g ((φ'.app (op b)).hom (zVal u g))) ⊓
          (⨆ (c : C) (f : c ⟶ a), M.sigma f ((φ'.app (op c)).hom (zVal v f))) ≤
        ⨆ (d' : C) (w : d' ⟶ a), M.sigma w ((φ'.app (op d')).hom (zVal (u ⊓ v) w))
      rw [iSup_inf_eq]; refine iSup_le fun b ↦ ?_; rw [iSup_inf_eq]; refine iSup_le fun g ↦ ?_
      rw [inf_iSup_eq]; refine iSup_le fun c ↦ ?_; rw [inf_iSup_eq]; refine iSup_le fun f ↦ ?_
      let d : C := weakPullback g f
      let h : d ⟶ b := weakPullback.fst g f
      let k : d ⟶ c := weakPullback.snd g f
      have hcond : h ≫ g = k ≫ f := weakPullback.condition
      have hbc : (M.presheaf.map f.op).hom (M.sigma g ((φ'.app (op b)).hom (zVal u g))) =
          M.sigma k ((M.presheaf.map h.op).hom ((φ'.app (op b)).hom (zVal u g))) :=
        M.beckChevalley (isWeakPullbackSq_weakPullback g f) ((φ'.app (op b)).hom (zVal u g))
      have hnat_h : (φ'.app (op d)).hom ((L.map h.op).hom (zVal u g)) =
          (M.presheaf.map h.op).hom ((φ'.app (op b)).hom (zVal u g)) :=
        ConcreteCategory.congr_hom (C := Frm.{u}) (φ'.naturality h.op) (zVal u g)
      have hu_le : (M.presheaf.map h.op).hom ((φ'.app (op b)).hom (zVal u g)) ≤
          (φ'.app (op d)).hom (zVal u (k ≫ f)) := by
        rw [← hnat_h]
        exact OrderHomClass.mono (φ'.app (op d)).hom
          ((u.lax_compat g h).trans_eq (congrArg (zVal u) hcond))
      have hnat_k : (φ'.app (op d)).hom ((L.map k.op).hom (zVal v f)) =
          (M.presheaf.map k.op).hom ((φ'.app (op c)).hom (zVal v f)) :=
        ConcreteCategory.congr_hom (C := Frm.{u}) (φ'.naturality k.op) (zVal v f)
      have hv_le : (M.presheaf.map k.op).hom ((φ'.app (op c)).hom (zVal v f)) ≤
          (φ'.app (op d)).hom (zVal v (k ≫ f)) := by
        rw [← hnat_k]; exact OrderHomClass.mono (φ'.app (op d)).hom (v.lax_compat f k)
      calc M.sigma g ((φ'.app (op b)).hom (zVal u g)) ⊓ M.sigma f ((φ'.app (op c)).hom (zVal v f))
          = M.sigma f ((M.presheaf.map f.op).hom (M.sigma g ((φ'.app (op b)).hom (zVal u g))) ⊓
              (φ'.app (op c)).hom (zVal v f)) := (M.frobenius f _ _).symm
        _ = M.sigma f (M.sigma k ((M.presheaf.map h.op).hom ((φ'.app (op b)).hom (zVal u g))) ⊓
              (φ'.app (op c)).hom (zVal v f)) := by rw [hbc]
        _ ≤ M.sigma f (M.sigma k ((φ'.app (op d)).hom (zVal u (k ≫ f))) ⊓
              (φ'.app (op c)).hom (zVal v f)) :=
            M.sigma_mono f (inf_le_inf_right _ (M.sigma_mono k hu_le))
        _ = M.sigma (k ≫ f) ((φ'.app (op d)).hom (zVal u (k ≫ f)) ⊓
              (M.presheaf.map k.op).hom ((φ'.app (op c)).hom (zVal v f))) := by
            rw [← M.frobenius_right k, ← M.sigma_comp k f]
        _ ≤ M.sigma (k ≫ f) ((φ'.app (op d)).hom (zVal (u ⊓ v) (k ≫ f))) := by
            refine M.sigma_mono (k ≫ f) ?_
            have hval : zVal (u ⊓ v) (k ≫ f) = zVal u (k ≫ f) ⊓ zVal v (k ≫ f) := rfl
            rw [hval, map_inf]; exact inf_le_inf_left _ hv_le
        _ ≤ ⨆ (d' : C) (w : d' ⟶ a), M.sigma w ((φ'.app (op d')).hom (zVal (u ⊓ v) w)) :=
            le_iSup_of_le d (le_iSup
              (fun w : d ⟶ a ↦ M.sigma w ((φ'.app (op d)).hom (zVal (u ⊓ v) w))) (k ≫ f))
    map_sSup' := fun S ↦ (zExtendSupHom φSup a).map_sSup' S }

@[simp, grind =] theorem zExtendFrameHom_apply [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ Frm.{u}}
    {M : InternalFrm C} (φ : L ⟶ (forgetInternalFrm C).obj M) (a : C)
    (u : ZCarrier (L ⋙ forgetFrmToSupLat) a) :
    zExtendFrameHom φ a u =
      ⨆ (b : C) (f : b ⟶ a), M.sigma f ((φ.app (op b)).hom (u.val f)) := rfl

/-- Universal extension `φ̄ : (zFrmFunctor C).obj L ⟶ M` of `φ : L ⟶ U(M)`. -/
def zFrmExtend [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ Frm.{u}} {M : InternalFrm C}
    (φ : L ⟶ (forgetInternalFrm C).obj M) : (zFrmFunctor C).obj L ⟶ M :=
  let φ' : L ⟶ M.presheaf := φ
  let φSup : L ⋙ forgetFrmToSupLat ⟶ (forgetInternalSupLat C).obj M.toInternalSupLat :=
    Functor.whiskerRight φ' forgetFrmToSupLat
  { natTrans := { app := fun a ↦ Frm.ofHom (zExtendFrameHom φ a.unop),
                  naturality := fun _ _ r' ↦ Frm.ext fun u ↦
                    congrArg (fun k ↦ k.hom u) ((zSupLatExtend φSup).natTrans.naturality r') }
    map_sigma := (zSupLatExtend φSup).map_sigma }
theorem zFrmExtend_def [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ Frm.{u}} {M : InternalFrm C}
    (φ : L ⟶ (forgetInternalFrm C).obj M) (a : C) :
    ((zFrmExtend φ).natTrans.app (op a)).hom = zExtendFrameHom φ a := rfl
@[grind =] theorem zFrmExtend_app_apply [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ Frm.{u}}
    {M : InternalFrm C} (φ : L ⟶ (forgetInternalFrm C).obj M) (a : C)
    (u : ZCarrier (L ⋙ forgetFrmToSupLat) a) :
    ((zFrmExtend φ).natTrans.app (op a)).hom u =
      ⨆ (b : C) (f : b ⟶ a), M.sigma f ((φ.app (op b)).hom (u.val f)) := rfl
theorem toInternalSupLatFunctor_map_zFrmExtend [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ Frm.{u}}
    {M : InternalFrm C} (φ : L ⟶ (forgetInternalFrm C).obj M) :
    (toInternalSupLatFunctor C).map (zFrmExtend φ) =
      zSupLatExtend (M := M.toInternalSupLat) (Functor.whiskerRight φ forgetFrmToSupLat) :=
  InternalSupLat.hom_ext fun _ _ ↦ rfl

/-- Extending `φ : L ⟶ U(M)` along `zFrmUnit` recovers `φ`. -/
theorem zFrmUnit_comp_zFrmExtend [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ Frm.{u}} {M : InternalFrm C}
    (φ : L ⟶ (forgetInternalFrm C).obj M) :
    (zFrmUnit C).app L ≫ (forgetInternalFrm C).map (zFrmExtend φ) = φ := by
  let φ' : L ⟶ M.presheaf := φ
  have hsup := zSupLatUnit_comp_zSupLatExtend (M := M.toInternalSupLat)
    (Functor.whiskerRight φ' forgetFrmToSupLat)
  ext a' x; exact congrArg (fun η ↦ (η.app a').hom x) hsup

/-- Uniqueness of the internal frame morphism `ψ : (zFrmFunctor C).obj L ⟶ M` extending `φ`. -/
theorem zFrmExtend_unique [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ Frm.{u}} {M : InternalFrm C}
    {φ : L ⟶ (forgetInternalFrm C).obj M} {ψ : (zFrmFunctor C).obj L ⟶ M}
    (hψ : (zFrmUnit C).app L ≫ (forgetInternalFrm C).map ψ = φ) :
    ψ = zFrmExtend φ := by
  apply (toInternalSupLatFunctor C).map_injective
  rw [toInternalSupLatFunctor_map_zFrmExtend]
  refine zSupLatExtend_unique ?_
  have hw : Functor.whiskerRight ((zFrmUnit C).app L) forgetFrmToSupLat ≫
      Functor.whiskerRight ((forgetInternalFrm C).map ψ) forgetFrmToSupLat =
      Functor.whiskerRight φ forgetFrmToSupLat := by
    rw [← Functor.whiskerRight_comp, hψ]
  exact hw

/-- Universal property equivalence `(ψ = zFrmExtend φ) ↔ (η_L ≫ U(ψ) = φ)`. -/
theorem eq_zFrmExtend_iff [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ Frm.{u}} {M : InternalFrm C}
    (φ : L ⟶ (forgetInternalFrm C).obj M) (ψ : (zFrmFunctor C).obj L ⟶ M) :
    ψ = zFrmExtend φ ↔ (zFrmUnit C).app L ≫ (forgetInternalFrm C).map ψ = φ :=
  ⟨fun h ↦ h ▸ zFrmUnit_comp_zFrmExtend φ, zFrmExtend_unique⟩
end ZFrmAdjunctionLemmas

/-- Counit natural transformation `ε : forgetInternalFrm C ⋙ zFrmFunctor C ⟶ 𝟭 _`. -/
def zFrmCounit (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    forgetInternalFrm C ⋙ zFrmFunctor C ⟶ 𝟭 (InternalFrm C) where
  app M := zFrmExtend (𝟙 ((forgetInternalFrm C).obj M))
  naturality {M N} α := by
    let α' : (forgetInternalFrm C).obj M ⟶ (forgetInternalFrm C).obj N :=
      (forgetInternalFrm C).map α
    have h₁ : (zFrmUnit C).app ((forgetInternalFrm C).obj M) ≫
        (forgetInternalFrm C).map
          ((zFrmFunctor C).map α' ≫ zFrmExtend (𝟙 ((forgetInternalFrm C).obj N))) = α' := by
      rw [(forgetInternalFrm C).map_comp, ← Category.assoc]
      have hnat := (zFrmUnit C).naturality α'
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
      rw [← hnat, Category.assoc, zFrmUnit_comp_zFrmExtend, Category.comp_id]
    have h₂ : (zFrmUnit C).app ((forgetInternalFrm C).obj M) ≫
        (forgetInternalFrm C).map
          (zFrmExtend (𝟙 ((forgetInternalFrm C).obj M)) ≫ α) = α' := by
      rw [(forgetInternalFrm C).map_comp, ← Category.assoc, zFrmUnit_comp_zFrmExtend]
      exact Category.id_comp α'
    exact (zFrmExtend_unique h₁).trans (zFrmExtend_unique h₂).symm
theorem zFrmCounit_def (C : Type u) [SmallCategory C] [HasWeakPullbacks C] (M : InternalFrm C) :
    (zFrmCounit C).app M = zFrmExtend (𝟙 ((forgetInternalFrm C).obj M)) := rfl
@[grind =] theorem zFrmCounit_app_apply {C : Type u} [SmallCategory C] [HasWeakPullbacks C]
    (M : InternalFrm C) (a : C) (u : ZCarrier (M.presheaf ⋙ forgetFrmToSupLat) a) :
    (((zFrmCounit C).app M).natTrans.app (op a)).hom u =
      ⨆ (b : C) (f : b ⟶ a), M.sigma f (u.val f) := rfl
theorem toInternalSupLatFunctor_map_zFrmCounit_app {C : Type u} [SmallCategory C]
    [HasWeakPullbacks C] (M : InternalFrm C) :
    (toInternalSupLatFunctor C).map ((zFrmCounit C).app M) =
      (zSupLatCounit C).app M.toInternalSupLat :=
  InternalSupLat.hom_ext fun _ _ ↦ rfl

/-- The free internal frame adjunction `zFrmFunctor C ⊣ forgetInternalFrm C` over any small
category `C` with weak pullbacks. -/
def zFrmAdjunction (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    zFrmFunctor C ⊣ forgetInternalFrm C where
  unit := zFrmUnit C
  counit := zFrmCounit C
  left_triangle_components L := by
    let ηL : L ⟶ (forgetInternalFrm C).obj ((zFrmFunctor C).obj L) := (zFrmUnit C).app L
    have h₁ : (zFrmUnit C).app L ≫
        (forgetInternalFrm C).map
          ((zFrmFunctor C).map ηL ≫ (zFrmCounit C).app ((zFrmFunctor C).obj L)) = ηL := by
      rw [(forgetInternalFrm C).map_comp, ← Category.assoc]
      have hnat := (zFrmUnit C).naturality ηL
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
      rw [← hnat, Category.assoc, zFrmCounit_def C, zFrmUnit_comp_zFrmExtend, Category.comp_id]
    have h₂ : (zFrmUnit C).app L ≫
        (forgetInternalFrm C).map (𝟙 ((zFrmFunctor C).obj L)) = ηL := by
      rw [(forgetInternalFrm C).map_id]; exact Category.comp_id ηL
    exact (zFrmExtend_unique h₁).trans (zFrmExtend_unique h₂).symm
  right_triangle_components M := zFrmUnit_comp_zFrmExtend (𝟙 ((forgetInternalFrm C).obj M))
theorem zFrmAdjunction_def (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    (zFrmAdjunction C).unit = zFrmUnit C ∧ (zFrmAdjunction C).counit = zFrmCounit C := ⟨rfl, rfl⟩
@[simp, grind =] theorem zFrmAdjunction_unit (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    (zFrmAdjunction C).unit = zFrmUnit C := rfl
@[simp, grind =] theorem zFrmAdjunction_counit (C : Type u) [SmallCategory C]
    [HasWeakPullbacks C] : (zFrmAdjunction C).counit = zFrmCounit C := rfl
@[grind =] theorem zFrmAdjunction_homEquiv_apply {C : Type u} [SmallCategory C]
    [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ Frm.{u}} {M : InternalFrm C}
    (ψ : (zFrmFunctor C).obj L ⟶ M) :
    (zFrmAdjunction C).homEquiv L M ψ = (zFrmUnit C).app L ≫ (forgetInternalFrm C).map ψ := rfl
@[grind =] theorem zFrmAdjunction_homEquiv_symm_apply {C : Type u} [SmallCategory C]
    [HasWeakPullbacks C] {L : Cᵒᵖ ⥤ Frm.{u}} {M : InternalFrm C}
    (φ : L ⟶ (forgetInternalFrm C).obj M) :
    ((zFrmAdjunction C).homEquiv L M).symm φ = zFrmExtend φ := by
  refine zFrmExtend_unique ?_
  change (zFrmAdjunction C).homEquiv L M (((zFrmAdjunction C).homEquiv L M).symm φ) = φ
  exact Equiv.apply_symm_apply _ φ

/-! ### Part 4: Computing the subobject classifier of `[Cᵒᵖ, Set]` as `𝔷2` -/

section SubobjectClassifier

/-- Constant presheaf of frames `2 : Cᵒᵖ ⥤ Frm.{u}` valued at `ULift.{u} Bool`. -/
def boolConstFrmPresheaf (C : Type u) [SmallCategory C] : Cᵒᵖ ⥤ Frm.{u} :=
  (Functor.const Cᵒᵖ).obj (Frm.of (ULift.{u} Bool))
theorem boolConstFrmPresheaf_def (C : Type u) [SmallCategory C] :
    boolConstFrmPresheaf C = (Functor.const Cᵒᵖ).obj (Frm.of (ULift.{u} Bool)) := rfl
@[grind =] theorem boolConstFrmPresheaf_obj {C : Type u} [SmallCategory C] (a : Cᵒᵖ) :
    (boolConstFrmPresheaf C).obj a = Frm.of (ULift.{u} Bool) := rfl

/-- Presheaf of frames `Ω : Cᵒᵖ ⥤ Frm.{u}` sending `op a` to `Frm.of (Sieve a)`. -/
def sievesFrmPresheaf (C : Type u) [SmallCategory C] : Cᵒᵖ ⥤ Frm.{u} where
  obj a := Frm.of (Sieve a.unop)
  map f := Frm.ofHom (Sieve.pullbackFrameHom f.unop)
  map_id a := Frm.hom_ext (Sieve.pullbackFrameHom_id a.unop)
  map_comp f g := Frm.hom_ext (Sieve.pullbackFrameHom_comp g.unop f.unop)
theorem sievesFrmPresheaf_def (C : Type u) [SmallCategory C] (a : C) :
    (sievesFrmPresheaf C).obj (op a) = Frm.of (Sieve a) := rfl
@[grind =] theorem sievesFrmPresheaf_obj {C : Type u} [SmallCategory C] (a : C) :
    (sievesFrmPresheaf C).obj (op a) = Frm.of (Sieve a) := rfl
@[simp, grind =] theorem sievesFrmPresheaf_map_apply {C : Type u} [SmallCategory C] {b a : C}
    (r : b ⟶ a) (S : Sieve a) :
    ((sievesFrmPresheaf C).map r.op).hom S = S.pullback r := rfl
theorem sievesFrmPresheaf_comp_forget (C : Type u) [SmallCategory C] :
    sievesFrmPresheaf C ⋙ forget Frm.{u} = Functor.sieves C := rfl

/-- Explicit order isomorphism `(𝔷2)(a) ≃o Sieve a` sending a lax-compatible `ULift.{u} Bool`
family `(u_f)_{f : b ⟶ a}` to `{f : b ⟶ a | u_f = ULift.up true}`. -/
def zBoolConstOrderIsoSieve (C : Type u) [SmallCategory C] (a : C) :
    ZCarrier (boolConstFrmPresheaf C ⋙ forgetFrmToSupLat) a ≃o Sieve a where
  toFun u :=
    { arrows := fun _ f ↦ u.val f = ULift.up true
      downward_closed := fun {_ _} {f} hf g ↦ by
        have hle : u.val f ≤ u.val (g ≫ f) := u.lax_compat f g
        rw [hf] at hle; exact top_unique hle }
  invFun S :=
    { val := fun _ f ↦ by classical exact ULift.up (decide (S.arrows f))
      lax_compat := fun {_ _} f g ↦ by
        classical
        change decide (S.arrows f) ≤ decide (S.arrows (g ≫ f))
        by_cases hf : S.arrows f
        · rw [decide_eq_true hf, decide_eq_true (S.downward_closed hf g)]
        · rw [decide_eq_false hf]; exact Bool.false_le _ }
  left_inv u := by
    refine ZCarrier.ext fun _ f ↦ ?_; classical
    cases huf : u.val f with | up bv =>
    cases bv
    · have hnot : ¬ (u.val f = ULift.up true) := by
        rw [huf]; exact fun h ↦ Bool.false_ne_true (congrArg ULift.down h)
      exact congrArg ULift.up (decide_eq_false hnot)
    · exact congrArg ULift.up (decide_eq_true huf)
  right_inv S := by
    ext _ f; classical
    exact ⟨fun h ↦ of_decide_eq_true (congrArg ULift.down h),
      fun h ↦ congrArg ULift.up (decide_eq_true h)⟩
  map_rel_iff' {u v} := by
    refine ⟨fun h _ f ↦ ?_, fun h _ f hf ↦ ?_⟩
    · have hfb : u.val f = ULift.up true → v.val f = ULift.up true := @h _ f
      cases huf : u.val f with | up bu =>
      cases hvf : v.val f with | up bv =>
      rw [huf, hvf] at hfb; cases bu <;> cases bv
      · exact le_rfl
      · exact bot_le
      · exact absurd (congrArg ULift.down (hfb rfl)) Bool.false_ne_true
      · exact le_rfl
    · have hle : u.val f ≤ v.val f := h f; rw [hf] at hle; exact top_unique hle
@[simp, grind =] theorem mem_zBoolConstOrderIsoSieve_iff {C : Type u} [SmallCategory C] {a b : C}
    (u : ZCarrier (boolConstFrmPresheaf C ⋙ forgetFrmToSupLat) a) (f : b ⟶ a) :
    (zBoolConstOrderIsoSieve C a u).arrows f ↔ u.val f = ULift.up true := Iff.rfl

/-- Natural isomorphism `𝔷2 ≅ Ω` in `Cᵒᵖ ⥤ Frm.{u}` between `zFrmPresheaf (boolConstFrmPresheaf C)`
and `sievesFrmPresheaf C`. -/
def zBoolConstNatIsoSievesFrm (C : Type u) [SmallCategory C] :
    zFrmPresheaf (boolConstFrmPresheaf C) ≅ sievesFrmPresheaf C :=
  NatIso.ofComponents (fun a ↦ Frm.Iso.mk (zBoolConstOrderIsoSieve C a.unop))
    (fun {a' b'} r' ↦ by
      rcases a' with ⟨a⟩; rcases b' with ⟨b⟩; rcases r' with ⟨r⟩
      exact Frm.ext fun _ ↦ Sieve.ext fun _ _ ↦ Iff.rfl)
@[simp, grind =] theorem zBoolConstNatIsoSievesFrm_hom_app_mem {C : Type u} [SmallCategory C]
    {a b : C} (u : ZCarrier (boolConstFrmPresheaf C ⋙ forgetFrmToSupLat) a) (f : b ⟶ a) :
    (((zBoolConstNatIsoSievesFrm C).hom.app (op a)).hom u).arrows f ↔
      u.val f = ULift.up true := Iff.rfl

/-- Natural isomorphism `(𝔷2) ⋙ forget Frm ≅ Functor.sieves C` in `Cᵒᵖ ⥤ Type u`. -/
def zBoolConstNatIsoSieves (C : Type u) [SmallCategory C] :
    zFrmPresheaf (boolConstFrmPresheaf C) ⋙ forget Frm.{u} ≅ Functor.sieves C :=
  Functor.isoWhiskerRight (zBoolConstNatIsoSievesFrm C) (forget Frm.{u})

/-- Internal frame `sievesInternalFrm C : InternalFrm C` on `sievesFrmPresheaf C`. -/
def sievesInternalFrm (C : Type u) [SmallCategory C] : InternalFrm C :=
  (zInternalFrmObj (boolConstFrmPresheaf C)).ofNatIso (zBoolConstNatIsoSievesFrm C)

/-- Canonical isomorphism `(zFrmFunctor C).obj (boolConstFrmPresheaf C) ≅ sievesInternalFrm C`. -/
def zBoolConstIsoSievesInternalFrm (C : Type u) [SmallCategory C] :
    (zFrmFunctor C).obj (boolConstFrmPresheaf C) ≅ sievesInternalFrm C :=
  InternalFrm.isoOfNatIso (zInternalFrmObj (boolConstFrmPresheaf C)) (zBoolConstNatIsoSievesFrm C)

/-- Explicit `Subobject.Classifier (Cᵒᵖ ⥤ Type u)` whose classifying object `Ω` is the underlying
presheaf `zFrmPresheaf (boolConstFrmPresheaf C) ⋙ forget Frm.{u}` of `𝔷2`. -/
def zBoolConstClassifier (C : Type u) [SmallCategory C] : Subobject.Classifier (Cᵒᵖ ⥤ Type u) :=
  let c := Presheaf.classifier C
  let e : c.Ω ≅ zFrmPresheaf (boolConstFrmPresheaf C) ⋙ forget Frm.{u} :=
    (zBoolConstNatIsoSieves C).symm
  { Ω₀ := c.Ω₀
    Ω := zFrmPresheaf (boolConstFrmPresheaf C) ⋙ forget Frm.{u}
    truth := c.truth ≫ e.hom
    mono_truth := mono_comp c.truth e.hom
    χ₀ := c.χ₀
    χ := fun m _ ↦ c.χ m ≫ e.hom
    isPullback := fun {_ X} m _ ↦ by
      have hsq : IsPullback (𝟙 X) (c.χ m) (c.χ m ≫ e.hom) e.hom :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
      simpa only [Category.comp_id] using (c.isPullback m).paste_horiz hsq
    uniq := fun {_ X} m _ {χ₀' χ'} hχ' ↦ by
      have hsq : IsPullback (𝟙 X) χ' (χ' ≫ e.inv) e.inv :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
      have hpb : IsPullback m χ₀' (χ' ≫ e.inv) c.truth := by
        simpa only [Category.comp_id, Category.assoc, e.hom_inv_id] using hχ'.paste_horiz hsq
      have heq := c.uniq m hpb
      calc χ' = (χ' ≫ e.inv) ≫ e.hom := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
        _ = c.χ m ≫ e.hom := by rw [heq] }
@[simp, grind =] theorem zBoolConstClassifier_Ω (C : Type u) [SmallCategory C] :
    (zBoolConstClassifier C).Ω = zFrmPresheaf (boolConstFrmPresheaf C) ⋙ forget Frm.{u} := rfl

/-- Order isomorphism `Set PUnit.{u + 1} ≃o ULift.{u} Bool`. -/
def setPUnitOrderIsoULiftBool : Set PUnit.{u + 1} ≃o ULift.{u} Bool where
  toFun S := by classical exact ULift.up (decide (PUnit.unit ∈ S))
  invFun b := { _z : PUnit.{u + 1} | b = ULift.up true }
  left_inv S := by classical ext ⟨⟩; by_cases h : PUnit.unit ∈ S <;> simp [h]
  right_inv b := by classical cases b with | up bv => cases bv <;> simp
  map_rel_iff' {S T} := by
    classical
    change decide (PUnit.unit ∈ S) ≤ decide (PUnit.unit ∈ T) ↔ S ⊆ T
    refine ⟨fun h ⟨⟩ hx ↦ ?_, fun h ↦ ?_⟩
    · by_cases hT : PUnit.unit ∈ T
      · exact hT
      · rw [decide_eq_true hx, decide_eq_false hT] at h; exact absurd h (by decide)
    · by_cases hS : PUnit.unit ∈ S
      · rw [decide_eq_true hS, decide_eq_true (h hS)]
      · rw [decide_eq_false hS]; exact Bool.false_le _

/-- Natural isomorphism `(Functor.const Cᵒᵖ).obj PUnit ⋙ powerSetFunctor ≅
boolConstFrmPresheaf C ⋙ forgetFrmToSupLat`. -/
def terminalPowerSetNatIsoBoolConst (C : Type u) [SmallCategory C] :
    (Functor.const Cᵒᵖ).obj PUnit.{u + 1} ⋙ powerSetFunctor ≅
      boolConstFrmPresheaf C ⋙ forgetFrmToSupLat :=
  NatIso.ofComponents (fun _ ↦ FormalTopology.SupLat.Iso.mk setPUnitOrderIsoULiftBool)
    (fun {_ _} _ ↦ FormalTopology.SupLat.ext fun S ↦ by
      let S' : Set PUnit.{u + 1} := S
      change setPUnitOrderIsoULiftBool ((id : PUnit.{u + 1} → PUnit.{u + 1}) '' S') =
        setPUnitOrderIsoULiftBool S'
      rw [Set.image_id])

/-- Internal-suplattice isomorphism between `P_{Ĉ}(1)` and the underlying internal suplattice of
`𝔷2`. -/
def powerPresheafTerminalIsoZBoolConst (C : Type u) [SmallCategory C] :
    (powerPresheafFunctor C).obj ((Functor.const Cᵒᵖ).obj PUnit.{u + 1}) ≅
      ((zFrmFunctor C).obj (boolConstFrmPresheaf C)).toInternalSupLat :=
  (zSupLatFunctor C).mapIso (terminalPowerSetNatIsoBoolConst C)
end SubobjectClassifier

/-! ### Part 5: Internal ideal completions over semilattices and bounded distributive lattices -/

section InternalIdeals

/-- Forgetful functor `InternalSupLat C ⥤ (Cᵒᵖ ⥤ SemilatSupCat.{u})`. -/
def internalSupLatForgetToSemilatSup (C : Type u) [SmallCategory C] :
    InternalSupLat C ⥤ (Cᵒᵖ ⥤ SemilatSupCat.{u}) :=
  forgetInternalSupLat C ⋙
    (Functor.whiskeringRight Cᵒᵖ FormalTopology.SupLat.{u} SemilatSupCat.{u}).obj
      forgetSupLatToSemilatSup
theorem internalSupLatForgetToSemilatSup_def (C : Type u) [SmallCategory C] :
    internalSupLatForgetToSemilatSup C = forgetInternalSupLat C ⋙
      (Functor.whiskeringRight Cᵒᵖ FormalTopology.SupLat.{u} SemilatSupCat.{u}).obj
        forgetSupLatToSemilatSup := rfl
@[grind =] theorem internalSupLatForgetToSemilatSup_obj {C : Type u} [SmallCategory C]
    (M : InternalSupLat C) :
    (internalSupLatForgetToSemilatSup C).obj M = M.presheaf ⋙ forgetSupLatToSemilatSup := rfl

/-- Internal ideal functor `𝔷(Idl ∘ -) : (Cᵒᵖ ⥤ SemilatSupCat.{u}) ⥤ InternalSupLat C`. -/
def internalSupLatIdlFunctor (C : Type u) [SmallCategory C] :
    (Cᵒᵖ ⥤ SemilatSupCat.{u}) ⥤ InternalSupLat C :=
  (Functor.whiskeringRight Cᵒᵖ SemilatSupCat.{u} FormalTopology.SupLat.{u}).obj idlSupLatFunctor ⋙
    zSupLatFunctor C
theorem internalSupLatIdlFunctor_def (C : Type u) [SmallCategory C] :
    internalSupLatIdlFunctor C =
      (Functor.whiskeringRight Cᵒᵖ SemilatSupCat.{u} FormalTopology.SupLat.{u}).obj
        idlSupLatFunctor ⋙ zSupLatFunctor C := rfl
@[grind =] theorem internalSupLatIdlFunctor_obj {C : Type u} [SmallCategory C]
    (L : Cᵒᵖ ⥤ SemilatSupCat.{u}) :
    (internalSupLatIdlFunctor C).obj L = zInternalSupLatObj (L ⋙ idlSupLatFunctor) := rfl

/-- Internal ideal-suplattice adjunction
`internalSupLatIdlFunctor C ⊣ internalSupLatForgetToSemilatSup C`. -/
def internalSupLatIdlAdjunction (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    internalSupLatIdlFunctor C ⊣ internalSupLatForgetToSemilatSup C :=
  (idlSupLatAdjunction.whiskerRight Cᵒᵖ).comp (zSupLatAdjunction C)
theorem internalSupLatIdlAdjunction_def (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    internalSupLatIdlAdjunction C =
      (idlSupLatAdjunction.whiskerRight Cᵒᵖ).comp (zSupLatAdjunction C) := rfl

/-- Forgetful functor `InternalFrm C ⥤ (Cᵒᵖ ⥤ BddDistLat.{u})`. -/
def internalFrmForgetToBddDistLat (C : Type u) [SmallCategory C] :
    InternalFrm C ⥤ (Cᵒᵖ ⥤ BddDistLat.{u}) :=
  forgetInternalFrm C ⋙
    (Functor.whiskeringRight Cᵒᵖ Frm.{u} BddDistLat.{u}).obj forgetFrmToBddDistLat
theorem internalFrmForgetToBddDistLat_def (C : Type u) [SmallCategory C] :
    internalFrmForgetToBddDistLat C = forgetInternalFrm C ⋙
      (Functor.whiskeringRight Cᵒᵖ Frm.{u} BddDistLat.{u}).obj forgetFrmToBddDistLat := rfl
@[grind =] theorem internalFrmForgetToBddDistLat_obj {C : Type u} [SmallCategory C]
    (M : InternalFrm C) :
    (internalFrmForgetToBddDistLat C).obj M = M.presheaf ⋙ forgetFrmToBddDistLat := rfl

/-- Internal ideal-frame functor `Idl_{Ĉ} = 𝔷(Idl ∘ -) : (Cᵒᵖ ⥤ BddDistLat.{u}) ⥤ InternalFrm C`. -/
def internalFrmIdlFunctor (C : Type u) [SmallCategory C] :
    (Cᵒᵖ ⥤ BddDistLat.{u}) ⥤ InternalFrm C :=
  (Functor.whiskeringRight Cᵒᵖ BddDistLat.{u} Frm.{u}).obj idlFrmFunctor ⋙ zFrmFunctor C
theorem internalFrmIdlFunctor_def (C : Type u) [SmallCategory C] :
    internalFrmIdlFunctor C =
      (Functor.whiskeringRight Cᵒᵖ BddDistLat.{u} Frm.{u}).obj idlFrmFunctor ⋙ zFrmFunctor C := rfl
@[grind =] theorem internalFrmIdlFunctor_obj {C : Type u} [SmallCategory C]
    (D : Cᵒᵖ ⥤ BddDistLat.{u}) :
    (internalFrmIdlFunctor C).obj D = zInternalFrmObj (D ⋙ idlFrmFunctor) := rfl

/-- Internal ideal-frame adjunction `internalFrmIdlFunctor C ⊣ internalFrmForgetToBddDistLat C`
over any small category `C` with weak pullbacks. -/
def internalFrmIdlAdjunction (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    internalFrmIdlFunctor C ⊣ internalFrmForgetToBddDistLat C :=
  (idlFrmAdjunction.whiskerRight Cᵒᵖ).comp (zFrmAdjunction C)
theorem internalFrmIdlAdjunction_def (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    internalFrmIdlAdjunction C = (idlFrmAdjunction.whiskerRight Cᵒᵖ).comp (zFrmAdjunction C) := rfl

/-- Componentwise unit formula for `internalFrmIdlAdjunction C`:
`d ↦ (f ↦ Order.Ideal.principal (D(f) d))`. -/
@[grind =] theorem val_internalFrmIdlAdjunction_unit_app {C : Type u} [SmallCategory C]
    [HasWeakPullbacks C] (D : Cᵒᵖ ⥤ BddDistLat.{u}) (a : C) (d : D.obj (op a)) {b : C}
    (f : b ⟶ a) :
    (((internalFrmIdlAdjunction C).unit.app D).app (op a) d :
      ZCarrier (D ⋙ idlFrmFunctor ⋙ forgetFrmToSupLat) a).val f =
      Order.Ideal.principal ((D.map f.op) d) := by
  rw [internalFrmIdlAdjunction_def, Adjunction.comp_unit_app]; exact idealMap_principal _ d

/-- Componentwise counit formula for `internalFrmIdlAdjunction C` at `M`. -/
@[grind =] theorem internalFrmIdlAdjunction_counit_app_apply {C : Type u} [SmallCategory C]
    [HasWeakPullbacks C] (M : InternalFrm C) (a : C)
    (u : ZCarrier ((internalFrmForgetToBddDistLat C).obj M ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) a) :
    (((internalFrmIdlAdjunction C).counit.app M).natTrans.app (op a)).hom u =
      ⨆ (b : C) (f : b ⟶ a), M.sigma f (idealSup (u.val f)) := by
  rw [internalFrmIdlAdjunction_def, Adjunction.comp_counit_app]; rfl

/-- Constant join-semilattice presheaf `Cᵒᵖ ⥤ SemilatSupCat.{u}` valued at `DiamondM3`. -/
def constDiamondM3Presheaf (C : Type u) [SmallCategory C] : Cᵒᵖ ⥤ SemilatSupCat.{u} :=
  (Functor.const Cᵒᵖ).obj (SemilatSupCat.of DiamondM3.{u})
theorem constDiamondM3Presheaf_def (C : Type u) [SmallCategory C] :
    constDiamondM3Presheaf C = (Functor.const Cᵒᵖ).obj (SemilatSupCat.of DiamondM3.{u}) := rfl
@[grind =] theorem constDiamondM3Presheaf_obj {C : Type u} [SmallCategory C] (a : Cᵒᵖ) :
    (constDiamondM3Presheaf C).obj a = SemilatSupCat.of DiamondM3.{u} := rfl

/-- Over any small category `C` and stage `a : C`, the suplattice presheaf
`constDiamondM3Presheaf C ⋙ idlSupLatFunctor` fails binary distributivity at `op a`. -/
theorem not_distrib_idl_constDiamondM3Presheaf (C : Type u) [SmallCategory C] (a : C) :
    ∃ I J K : ((constDiamondM3Presheaf C ⋙ idlSupLatFunctor).obj (op a)),
      I ⊓ (J ⊔ K) ≠ (I ⊓ J) ⊔ (I ⊓ K) :=
  not_distrib_ideal_diamondM3

/-- Over any small category `C` and stage `a : C`, the section lattice of the internal ideal
suplattice `(internalSupLatIdlFunctor C).obj (constDiamondM3Presheaf C)` at `op a` also fails
binary distributivity, hence is not an internal frame. -/
theorem not_distrib_internalSupLatIdl_constDiamondM3 (C : Type u) [SmallCategory C] (a : C) :
    ∃ u v w : (((internalSupLatIdlFunctor C).obj (constDiamondM3Presheaf C)).presheaf.obj (op a)),
      u ⊓ (v ⊔ w) ≠ (u ⊓ v) ⊔ (u ⊓ w) := by
  obtain ⟨I, J, K, hne⟩ := not_distrib_ideal_diamondM3.{u}
  let mkConst : Order.Ideal DiamondM3.{u} →
      ZCarrier (constDiamondM3Presheaf C ⋙ idlSupLatFunctor) a := fun X ↦
    { val := fun _ _ ↦ X
      lax_compat := fun {_ _} _ _ ↦ by
        change (idlSupLatFunctor.map (𝟙 (SemilatSupCat.of DiamondM3.{u}))).hom X ≤ X
        rw [idlSupLatFunctor.map_id, FormalTopology.SupLat.hom_id]; exact le_rfl }
  refine ⟨mkConst I, mkConst J, mkConst K, fun h ↦ hne ?_⟩
  exact congrArg (fun z : ZCarrier (constDiamondM3Presheaf C ⋙ idlSupLatFunctor) a ↦ z.val (𝟙 a)) h
end InternalIdeals
end Papers.arxiv_2606_21273
