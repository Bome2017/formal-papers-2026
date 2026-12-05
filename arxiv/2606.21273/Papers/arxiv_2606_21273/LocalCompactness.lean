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

public import Mathlib.Order.Category.PartOrd
public import Papers.arxiv_2606_21273.FreeInternalFrame
public import Papers.arxiv_2606_21273.PointFreeSeparation

/-!
# Sectionwise Adjunctions and Internal Local Compactness (`Section 3.1`)

This module formalizes Section 3.1 (*Local compactness*, up to `LCFrm_≪` / `ContLat_≪`) of
*Locales in presheaf toposes vs. presheaves of locales* (Vasileios Aravantinos-Sotiropoulos,
Panagis Karazeris, Joshua Wrigley, `arXiv:2606.21273v1`) under standard Lean axioms:

1. **Sectionwise Galois connections and internal ideal suprema**:
   Characterizes adjunctions `φ ⊣ ψ` in `InternalPoset C` and `Cᵒᵖ ⥤ PartOrd.{u}` sectionwise
   (`InternalPoset.IsGaloisConnection`, `InternalPoset.isGaloisConnection_iff_sectionwise`,
   `IsPresheafGaloisConnection`, `isPresheafGaloisConnection_iff_sectionwise`), defines the internal
   ideal objects `internalFrmIdlObj L` and `internalSupLatIdlObj M`, unit inclusions
   `internalIdealUnit L` and `internalSupLatIdealUnit M`, and internal supremum maps
   `internalIdealSup L` and `internalSupLatIdealSup M` via `internalFrmIdlAdjunction` and
   `internalSupLatIdlAdjunction`, proving `gc_internalIdealSup_internalIdealUnit` and
   `gc_internalSupLatIdealSup_unit`.
2. **Internal local compactness (`Section 3.1`)**:
   Defines `IsInternalLocallyCompactFrame` (`Λ : L ⟶ Idl_{Ĉ} L` sectionwise left adjoint to `S_L`)
   and `IsInternalContinuousSupLat`, proves that all sections are locally compact with explicit left
   adjoint `sectionWayBelowIdeal L Λ a u = wayBelowIdeal u` (`isLocallyCompactFrame_section`),
   proves that every transition map `L(g)` preserves `Order.WayBelow`
   (`map_wayBelow_of_isInternalLocallyCompactFrame`) and its right adjoint preserves nonempty
   directed suprema (`rightAdjoint_map_directed_sSup_of_isInternalLocallyCompactFrame`), proves that
   internal way-below preserving morphisms `PreservesInternalWayBelow φ` preserve `Order.WayBelow`
   sectionwise (`map_wayBelow_of_preservesInternalWayBelow`), and constructs the forgetful functors
   `forgetInternalLCFrm : InternalLCFrmCat C ⥤ (Cᵒᵖ ⥤ LCFrmCat.{u})` and
   `forgetInternalContLat : InternalContLatCat C ⥤ (Cᵒᵖ ⥤ ContLatCat.{u})` with nontrivial
   instantiated witnesses `constLCFrmInternal` and `constContLatInternal`.

## Main declarations

- `InternalPoset.IsGaloisConnection`, `InternalPoset.isGaloisConnection_iff_sectionwise`,
  `IsPresheafGaloisConnection`, `isPresheafGaloisConnection_iff_sectionwise`,
  `internalFrmIdlObj`, `internalIdealUnit`, `internalIdealSup`,
  `gc_internalIdealSup_internalIdealUnit`,
  `isPresheafGaloisConnection_internalIdealSup_internalIdealUnit`,
  `internalSupLatIdlObj`, `internalSupLatIdealUnit`, `internalSupLatIdealSup`,
  `gc_internalSupLatIdealSup_unit`.
- `IsInternalContinuousSupLat`, `IsInternalLocallyCompactFrame`,
  `idealToInternalIdeal`, `internalIdealSup_idealToInternalIdeal`,
  `sectionWayBelowIdeal`, `gc_sectionWayBelowIdeal_idealSup`,
  `sectionWayBelowIdeal_eq_wayBelowIdeal`, `isLocallyCompactFrame_section`,
  `map_wayBelow_of_isInternalLocallyCompactFrame`,
  `rightAdjoint_map_directed_sSup_of_isInternalLocallyCompactFrame`,
  `internalFrmIdlMap`, `PreservesInternalWayBelow`, `map_wayBelow_of_preservesInternalWayBelow`,
  `ContLatCat`, `InternalContLatCat`, `forgetInternalContLat`,
  `LCFrmCat`, `InternalLCFrmCat`, `forgetInternalLCFrm`,
  `constLCFrmInternal`, `constContLatInternal`.

## Source correspondence

- `internal_frames.tex`:
  - Section 3.1 intro & sectionwise adjunctions (lines 619–631):
    `InternalPoset.IsGaloisConnection`, `InternalPoset.isGaloisConnection_iff_sectionwise`,
    `IsPresheafGaloisConnection`, `isPresheafGaloisConnection_iff_sectionwise`,
    `internalFrmIdlObj`, `internalIdealUnit`, `internalIdealSup`,
    `gc_internalIdealSup_internalIdealUnit`, `IsInternalLocallyCompactFrame`,
    `IsInternalContinuousSupLat`.
  - Proposition 3.1 (`Internal LC implies sectionwise LC`, lines 633–648):
    `sectionWayBelowIdeal`, `sectionWayBelowIdeal_eq_wayBelowIdeal`,
    `isLocallyCompactFrame_section`.
  - Proposition 3.2 (`Internal LC implies preservation of way-below`, lines 651–682):
    `map_wayBelow_of_isInternalLocallyCompactFrame`.
  - Remark 3.3 (`Remark CCD 1`, lines 684–687):
    `rightAdjoint_map_directed_sSup_of_isInternalLocallyCompactFrame`.
  - Proposition 3.4 & `LCFrm_ll` / `ContLat_ll` forgetful functors (lines 693–717):
    `PreservesInternalWayBelow`, `map_wayBelow_of_preservesInternalWayBelow`,
    `ContLatCat`, `InternalContLatCat`, `forgetInternalContLat`,
    `LCFrmCat`, `InternalLCFrmCat`, `forgetInternalLCFrm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Papers.arxiv_2606_21273

/-! ### Part 1: Sectionwise Adjunctions and Internal Ideal Supremum Maps -/

section SectionwiseAdjunctions

variable {C : Type u} [SmallCategory C]

/-- An internal adjunction (Galois connection) between morphisms `φ : X ⟶ Y` and `ψ : Y ⟶ X`
in `InternalPoset C`, defined by the unit and counit inequalities `𝟙 X ≤ φ ≫ ψ` and `ψ ≫ φ ≤ 𝟙 Y`
evaluated at every stage `a : C`. -/
def InternalPoset.IsGaloisConnection {X Y : InternalPoset C} (φ : X ⟶ Y) (ψ : Y ⟶ X) : Prop :=
  (∀ (a : C) (x : X.carrier.obj (op a)), x ≤ (ψ.natTrans.app (op a)) ((φ.natTrans.app (op a)) x)) ∧
    (∀ (a : C) (y : Y.carrier.obj (op a)),
      (φ.natTrans.app (op a)) ((ψ.natTrans.app (op a)) y) ≤ y)

theorem InternalPoset.isGaloisConnection_def {X Y : InternalPoset C} (φ : X ⟶ Y) (ψ : Y ⟶ X) :
    InternalPoset.IsGaloisConnection φ ψ =
      ((∀ (a : C) (x : X.carrier.obj (op a)),
          x ≤ (ψ.natTrans.app (op a)) ((φ.natTrans.app (op a)) x)) ∧
        (∀ (a : C) (y : Y.carrier.obj (op a)),
          (φ.natTrans.app (op a)) ((ψ.natTrans.app (op a)) y) ≤ y)) := rfl

/-- An adjunction `φ ⊣ ψ` in `InternalPoset C` holds if and only if at every stage `a : C`,
`φ_a` and `ψ_a` form a Galois connection `X(a) → Y(a)` and `Y(a) → X(a)`. -/
theorem InternalPoset.isGaloisConnection_iff_sectionwise {X Y : InternalPoset C}
    (φ : X ⟶ Y) (ψ : Y ⟶ X) :
    InternalPoset.IsGaloisConnection φ ψ ↔
      ∀ a : C, GaloisConnection (φ.natTrans.app (op a)) (ψ.natTrans.app (op a)) := by
  refine ⟨fun ⟨hu, hc⟩ a x y ↦ ⟨fun h ↦ (hu a x).trans (ψ.monotone_app (op a) h),
    fun h ↦ (φ.monotone_app (op a) h).trans (hc a y)⟩, fun hgc ↦ ?_⟩
  exact ⟨fun a x ↦ (hgc a).le_u_l x, fun a y ↦ (hgc a).l_u_le y⟩

/-- Internal Galois connection between natural transformations `φ : P ⟶ Q` and `ψ : Q ⟶ P` in
`Cᵒᵖ ⥤ PartOrd.{u}`, defined via unit and counit inequalities at all stages `a : C`. -/
def IsPresheafGaloisConnection {P Q : Cᵒᵖ ⥤ PartOrd.{u}} (φ : P ⟶ Q) (ψ : Q ⟶ P) : Prop :=
  (∀ (a : C) (x : P.obj (op a)), x ≤ (ψ.app (op a)) ((φ.app (op a)) x)) ∧
    (∀ (a : C) (y : Q.obj (op a)), (φ.app (op a)) ((ψ.app (op a)) y) ≤ y)

theorem isPresheafGaloisConnection_def {P Q : Cᵒᵖ ⥤ PartOrd.{u}} (φ : P ⟶ Q) (ψ : Q ⟶ P) :
    IsPresheafGaloisConnection φ ψ =
      ((∀ (a : C) (x : P.obj (op a)), x ≤ (ψ.app (op a)) ((φ.app (op a)) x)) ∧
        (∀ (a : C) (y : Q.obj (op a)), (φ.app (op a)) ((ψ.app (op a)) y) ≤ y)) := rfl

/-- Equivalence between `IsPresheafGaloisConnection φ ψ` and sectionwise `GaloisConnection`. -/
theorem isPresheafGaloisConnection_iff_sectionwise {P Q : Cᵒᵖ ⥤ PartOrd.{u}}
    (φ : P ⟶ Q) (ψ : Q ⟶ P) :
    IsPresheafGaloisConnection φ ψ ↔
      ∀ a : C, GaloisConnection (φ.app (op a)).hom (ψ.app (op a)).hom := by
  refine ⟨fun ⟨hu, hc⟩ a x y ↦ ⟨fun h ↦ (hu a x).trans ((ψ.app (op a)).hom.monotone h),
    fun h ↦ ((φ.app (op a)).hom.monotone h).trans (hc a y)⟩, fun hgc ↦ ?_⟩
  exact ⟨fun a x ↦ (hgc a).le_u_l x, fun a y ↦ (hgc a).l_u_le y⟩

end SectionwiseAdjunctions

section InternalIdealMaps

variable {C : Type u} [SmallCategory C]

/-- The internal ideal frame $\mathrm{Idl}_{\hat{\mathcal{C}}} L = \mathfrak{z}(\mathrm{Idl} \circ
L)$ associated to an internal frame `L : InternalFrm C`. -/
def internalFrmIdlObj (L : InternalFrm C) : InternalFrm C :=
  (internalFrmIdlFunctor C).obj ((internalFrmForgetToBddDistLat C).obj L)

theorem internalFrmIdlObj_def (L : InternalFrm C) :
    internalFrmIdlObj L = (internalFrmIdlFunctor C).obj ((internalFrmForgetToBddDistLat C).obj L) :=
  rfl

@[grind =] theorem internalFrmIdlObj_presheaf (L : InternalFrm C) :
    (internalFrmIdlObj L).presheaf =
      zFrmPresheaf ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor) := rfl

@[simp, grind =] theorem internalFrmIdlObj_sigma (L : InternalFrm C) {b a : C} (r : b ⟶ a)
    (I : (internalFrmIdlObj L).presheaf.obj (op b)) :
    (internalFrmIdlObj L).sigma r I =
      zSigma ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙ forgetFrmToSupLat) r I :=
  rfl

/-- Canonical internal ideal unit $\zeta_L : L \to \mathrm{Idl}_{\hat{\mathcal{C}}} L$ as a
natural transformation of underlying poset presheaves in `Cᵒᵖ ⥤ PartOrd.{u}`, given sectionwise by
`u ↦ (f ↦ Order.Ideal.principal (L(f) u))`. -/
def internalIdealUnit [HasWeakPullbacks C] (L : InternalFrm C) :
    L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd where
  app a' := PartOrd.ofHom
    { toFun := fun u ↦
        (((internalFrmIdlAdjunction C).unit.app
          ((internalFrmForgetToBddDistLat C).obj L)).app a' u)
      monotone' := fun _ _ hxy ↦ OrderHomClass.mono
        (((internalFrmIdlAdjunction C).unit.app
          ((internalFrmForgetToBddDistLat C).obj L)).app a').hom hxy }
  naturality {_ _} r' := PartOrd.ext fun u ↦
    ConcreteCategory.congr_hom (C := BddDistLat.{u})
      (((internalFrmIdlAdjunction C).unit.app
        ((internalFrmForgetToBddDistLat C).obj L)).naturality r') u

theorem internalIdealUnit_def [HasWeakPullbacks C] (L : InternalFrm C) (a : C)
    (u : L.presheaf.obj (op a)) :
    (internalIdealUnit L).app (op a) u =
      ((internalFrmIdlAdjunction C).unit.app ((internalFrmForgetToBddDistLat C).obj L)).app
        (op a) u := rfl

@[grind =] theorem val_internalIdealUnit [HasWeakPullbacks C] (L : InternalFrm C) (a : C)
    (u : L.presheaf.obj (op a)) {b : C} (f : b ⟶ a) :
    ((internalIdealUnit L).app (op a) u :
        ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙ forgetFrmToSupLat)
          a).val f =
      Order.Ideal.principal ((L.presheaf.map f.op).hom u) :=
  val_internalFrmIdlAdjunction_unit_app ((internalFrmForgetToBddDistLat C).obj L) a u f

/-- Internal supremum morphism $S_L : \mathrm{Idl}_{\hat{\mathcal{C}}} L \to L$ in
`InternalFrm C`, given by the counit of `internalFrmIdlAdjunction C` at `L`. -/
def internalIdealSup [HasWeakPullbacks C] (L : InternalFrm C) : internalFrmIdlObj L ⟶ L :=
  (internalFrmIdlAdjunction C).counit.app L

theorem internalIdealSup_def [HasWeakPullbacks C] (L : InternalFrm C) :
    internalIdealSup L = (internalFrmIdlAdjunction C).counit.app L := rfl

@[simp, grind =] theorem internalIdealSup_app_apply [HasWeakPullbacks C] (L : InternalFrm C)
    (a : C)
    (I : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) a) :
    ((internalIdealSup L).natTrans.app (op a)).hom I =
      ⨆ (b : C) (f : b ⟶ a), L.sigma f (idealSup (I.val f)) :=
  internalFrmIdlAdjunction_counit_app_apply L a I

/-- Sectionwise adjunction `internalIdealSup L ⊣ internalIdealUnit L` at every stage `a : C`. -/
theorem gc_internalIdealSup_internalIdealUnit [HasWeakPullbacks C] (L : InternalFrm C) (a : C) :
    GaloisConnection ((internalIdealSup L).natTrans.app (op a)).hom
      ((internalIdealUnit L).app (op a)).hom := by
  intro (I : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) a) u
  have hsup : ((internalIdealSup L).natTrans.app (op a)).hom I ≤ u ↔
      ∀ (b : C) (f : b ⟶ a),
        L.sigma f (idealSup (I.val f : Order.Ideal (L.presheaf.obj (op b)))) ≤ u := by
    rw [internalIdealSup_app_apply, iSup_le_iff]
    exact forall_congr' fun _ ↦ iSup_le_iff
  have hle : I ≤ ((internalIdealUnit L).app (op a)).hom u ↔
      ∀ (b : C) (f : b ⟶ a), (I.val f : Order.Ideal (L.presheaf.obj (op b))) ≤
        (((internalIdealUnit L).app (op a)).hom u :
          ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
            forgetFrmToSupLat) a).val f :=
    ZCarrier.le_iff
  calc ((internalIdealSup L).natTrans.app (op a)).hom I ≤ u
      ↔ ∀ (b : C) (f : b ⟶ a),
          L.sigma f (idealSup (I.val f : Order.Ideal (L.presheaf.obj (op b)))) ≤ u := hsup
    _ ↔ ∀ (b : C) (f : b ⟶ a), (I.val f : Order.Ideal (L.presheaf.obj (op b))) ≤
          (((internalIdealUnit L).app (op a)).hom u :
            ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
              forgetFrmToSupLat) a).val f := by
        refine forall_congr' fun b ↦ forall_congr' fun f ↦ ?_
        let Ib : Order.Ideal (L.presheaf.obj (op b)) := I.val f
        have hunit : (((internalIdealUnit L).app (op a)).hom u :
            ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
              forgetFrmToSupLat) a).val f =
            Order.Ideal.principal ((L.presheaf.map f.op).hom u) :=
          val_internalIdealUnit L a u f
        have hsig : L.sigma f (idealSup Ib) ≤ u ↔
            idealSup Ib ≤ (L.presheaf.map f.op).hom u :=
          L.sigma_le_iff f
        have hgc : idealSup Ib ≤ (L.presheaf.map f.op).hom u ↔
            Ib ≤ Order.Ideal.principal ((L.presheaf.map f.op).hom u) :=
          gc_idealSup_principal Ib ((L.presheaf.map f.op).hom u)
        exact hsig.trans (hgc.trans (by rw [hunit]; exact Iff.rfl))
    _ ↔ I ≤ ((internalIdealUnit L).app (op a)).hom u := hle.symm

/-- The internal ideal supremum `internalIdealSup L` and canonical inclusion `internalIdealUnit L`
form an internal Galois connection `IsPresheafGaloisConnection` in `Cᵒᵖ ⥤ PartOrd.{u}`. -/
theorem isPresheafGaloisConnection_internalIdealSup_internalIdealUnit [HasWeakPullbacks C]
    (L : InternalFrm C) :
    IsPresheafGaloisConnection
      (Functor.whiskerRight (internalIdealSup L).natTrans forgetFrmToPartOrd)
      (internalIdealUnit L) :=
  (isPresheafGaloisConnection_iff_sectionwise _ _).mpr (gc_internalIdealSup_internalIdealUnit L)

/-- The internal ideal suplattice $\mathrm{Idl}_{\hat{\mathcal{C}}} M =
\mathfrak{z}(\mathrm{Idl} \circ M)$ of an internal suplattice `M : InternalSupLat C`. -/
def internalSupLatIdlObj (M : InternalSupLat C) : InternalSupLat C :=
  (internalSupLatIdlFunctor C).obj ((internalSupLatForgetToSemilatSup C).obj M)

theorem internalSupLatIdlObj_def (M : InternalSupLat C) :
    internalSupLatIdlObj M =
      (internalSupLatIdlFunctor C).obj ((internalSupLatForgetToSemilatSup C).obj M) := rfl

@[grind =] theorem internalSupLatIdlObj_presheaf (M : InternalSupLat C) :
    (internalSupLatIdlObj M).presheaf =
      zPresheaf ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) := rfl

/-- Canonical unit inclusion `M ⟶ internalSupLatIdlObj M` in `Cᵒᵖ ⥤ PartOrd.{u}`. -/
def internalSupLatIdealUnit [HasWeakPullbacks C] (M : InternalSupLat C) :
    M.presheaf ⋙ forgetSupLatToPartOrd ⟶
      (internalSupLatIdlObj M).presheaf ⋙ forgetSupLatToPartOrd where
  app a' := PartOrd.ofHom
    { toFun := fun (u : M.presheaf.obj a') ↦
        ((internalSupLatIdlAdjunction C).unit.app
          ((internalSupLatForgetToSemilatSup C).obj M)).app a' u
      monotone' := fun (_ _ : M.presheaf.obj a') hxy ↦ by
        let f : SupBotHom (M.presheaf.obj a') ((internalSupLatIdlObj M).presheaf.obj a') :=
          ((internalSupLatIdlAdjunction C).unit.app
            ((internalSupLatForgetToSemilatSup C).obj M)).app a'
        exact OrderHomClass.mono f hxy }
  naturality {_ _} r' := PartOrd.ext fun (u : M.presheaf.obj _) ↦
    ConcreteCategory.congr_hom (C := SemilatSupCat.{u})
      (((internalSupLatIdlAdjunction C).unit.app
        ((internalSupLatForgetToSemilatSup C).obj M)).naturality r') u

@[grind =] theorem val_internalSupLatIdealUnit [HasWeakPullbacks C] (M : InternalSupLat C)
    (a : C) (u : M.presheaf.obj (op a)) {b : C} (f : b ⟶ a) :
    ((internalSupLatIdealUnit M).app (op a) u :
        ZCarrier ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) a).val f =
      Order.Ideal.principal ((M.presheaf.map f.op).hom u) := by
  change ((((internalSupLatIdlAdjunction C).unit.app
      ((internalSupLatForgetToSemilatSup C).obj M)).app (op a)) u :
        ZCarrier ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) a).val f = _
  rw [internalSupLatIdlAdjunction_def, Adjunction.comp_unit_app]
  exact idealMap_principal
    ((M.presheaf.map f.op).hom : M.presheaf.obj (op a) →o M.presheaf.obj (op b)) u

/-- Internal supremum morphism $S_M : \mathrm{Idl}_{\hat{\mathcal{C}}} M \to M$ in
`InternalSupLat C`. -/
def internalSupLatIdealSup [HasWeakPullbacks C] (M : InternalSupLat C) :
    internalSupLatIdlObj M ⟶ M :=
  (internalSupLatIdlAdjunction C).counit.app M

theorem internalSupLatIdealSup_def [HasWeakPullbacks C] (M : InternalSupLat C) :
    internalSupLatIdealSup M = (internalSupLatIdlAdjunction C).counit.app M := rfl

@[simp, grind =] theorem internalSupLatIdealSup_app_apply [HasWeakPullbacks C]
    (M : InternalSupLat C) (a : C)
    (I : ZCarrier ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) a) :
    ((internalSupLatIdealSup M).natTrans.app (op a)).hom I =
      ⨆ (b : C) (f : b ⟶ a), M.sigma f (idealSup (I.val f)) := by
  change (((internalSupLatIdlAdjunction C).counit.app M).natTrans.app (op a)).hom I = _
  rw [internalSupLatIdlAdjunction_def, Adjunction.comp_counit_app]
  rfl

/-- Sectionwise adjunction `internalSupLatIdealSup M ⊣ internalSupLatIdealUnit M`. -/
theorem gc_internalSupLatIdealSup_unit [HasWeakPullbacks C] (M : InternalSupLat C) (a : C) :
    GaloisConnection ((internalSupLatIdealSup M).natTrans.app (op a)).hom
      ((internalSupLatIdealUnit M).app (op a)).hom := by
  intro (I : ZCarrier ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) a) u
  have hsup : ((internalSupLatIdealSup M).natTrans.app (op a)).hom I ≤ u ↔
      ∀ (b : C) (f : b ⟶ a),
        M.sigma f (idealSup (I.val f : Order.Ideal (M.presheaf.obj (op b)))) ≤ u := by
    rw [internalSupLatIdealSup_app_apply, iSup_le_iff]
    exact forall_congr' fun _ ↦ iSup_le_iff
  have hle : I ≤ ((internalSupLatIdealUnit M).app (op a)).hom u ↔
      ∀ (b : C) (f : b ⟶ a), (I.val f : Order.Ideal (M.presheaf.obj (op b))) ≤
        (((internalSupLatIdealUnit M).app (op a)).hom u :
          ZCarrier ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) a).val f :=
    ZCarrier.le_iff
  calc ((internalSupLatIdealSup M).natTrans.app (op a)).hom I ≤ u
      ↔ ∀ (b : C) (f : b ⟶ a),
          M.sigma f (idealSup (I.val f : Order.Ideal (M.presheaf.obj (op b)))) ≤ u := hsup
    _ ↔ ∀ (b : C) (f : b ⟶ a), (I.val f : Order.Ideal (M.presheaf.obj (op b))) ≤
          (((internalSupLatIdealUnit M).app (op a)).hom u :
            ZCarrier ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) a).val f := by
        refine forall_congr' fun b ↦ forall_congr' fun f ↦ ?_
        let Ib : Order.Ideal (M.presheaf.obj (op b)) := I.val f
        have hunit : (((internalSupLatIdealUnit M).app (op a)).hom u :
            ZCarrier ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) a).val f =
            Order.Ideal.principal ((M.presheaf.map f.op).hom u) :=
          val_internalSupLatIdealUnit M a u f
        have hsig : M.sigma f (idealSup Ib) ≤ u ↔
            idealSup Ib ≤ (M.presheaf.map f.op).hom u :=
          M.sigma_le_iff f
        have hgc : idealSup Ib ≤ (M.presheaf.map f.op).hom u ↔
            Ib ≤ Order.Ideal.principal ((M.presheaf.map f.op).hom u) :=
          gc_idealSup_principal Ib ((M.presheaf.map f.op).hom u)
        exact hsig.trans (hgc.trans (by rw [hunit]; exact Iff.rfl))
    _ ↔ I ≤ ((internalSupLatIdealUnit M).app (op a)).hom u := hle.symm

end InternalIdealMaps

/-! ### Part 2: Internal Local Compactness (`Section 3.1`) -/

section InternalLocalCompactness

variable {C : Type u} [SmallCategory C] [HasWeakPullbacks C]

/-- An internal suplattice `M : InternalSupLat C` is *internally continuous* if its internal ideal
supremum morphism `internalSupLatIdealSup M : internalSupLatIdlObj M ⟶ M` admits a natural
left adjoint `Λ : M ⟶ internalSupLatIdlObj M` in `Cᵒᵖ ⥤ PartOrd.{u}`. -/
def IsInternalContinuousSupLat (M : InternalSupLat C) : Prop :=
  ∃ Λ : M.presheaf ⋙ forgetSupLatToPartOrd ⟶
      (internalSupLatIdlObj M).presheaf ⋙ forgetSupLatToPartOrd,
    ∀ a : C,
      GaloisConnection (Λ.app (op a)).hom ((internalSupLatIdealSup M).natTrans.app (op a)).hom

theorem isInternalContinuousSupLat_def (M : InternalSupLat C) :
    IsInternalContinuousSupLat M =
      (∃ Λ : M.presheaf ⋙ forgetSupLatToPartOrd ⟶
          (internalSupLatIdlObj M).presheaf ⋙ forgetSupLatToPartOrd,
        ∀ a : C,
          GaloisConnection (Λ.app (op a)).hom
            ((internalSupLatIdealSup M).natTrans.app (op a)).hom) := rfl

/-- An internal frame `L : InternalFrm C` is *internally locally compact* if there exists a natural
transformation `Λ : L ⟶ Idl_{Ĉ} L` in `Cᵒᵖ ⥤ PartOrd.{u}` that is sectionwise left adjoint to the
internal supremum map `internalIdealSup L`. -/
def IsInternalLocallyCompactFrame (L : InternalFrm C) : Prop :=
  ∃ Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd,
    ∀ a : C, GaloisConnection (Λ.app (op a)).hom ((internalIdealSup L).natTrans.app (op a)).hom

theorem isInternalLocallyCompactFrame_def (L : InternalFrm C) :
    IsInternalLocallyCompactFrame L =
      (∃ Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶
          (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd,
        ∀ a : C,
          GaloisConnection (Λ.app (op a)).hom ((internalIdealSup L).natTrans.app (op a)).hom) :=
  rfl

/-- An internal frame `L` is internally locally compact iff its underlying internal suplattice
`L.toInternalSupLat` is internally continuous. -/
theorem isInternalLocallyCompactFrame_iff_toInternalSupLat (L : InternalFrm C) :
    IsInternalLocallyCompactFrame L ↔ IsInternalContinuousSupLat L.toInternalSupLat := Iff.rfl

/-- Given a sectionwise left adjoint `Λ` to `internalIdealSup L`, the explicit candidate way-below
ideal at stage `a : C`:
$\lambda_a(u) = \langle \bigcup_{\vartheta_1 f = a} \Sigma_f[(\Lambda_a u)_f] \rangle$. -/
def sectionWayBelowIdeal (L : InternalFrm C)
    (Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd)
    (a : C) (u : L.presheaf.obj (op a)) : Order.Ideal (L.presheaf.obj (op a)) :=
  let lam : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) a := (Λ.app (op a)).hom u
  idealSpan (⋃ (b : C) (f : b ⟶ a),
    ((idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a)) (lam.val f) :
      Order.Ideal (L.presheaf.obj (op a))) : Set (L.presheaf.obj (op a))))

omit [HasWeakPullbacks C] in
theorem sectionWayBelowIdeal_def (L : InternalFrm C)
    (Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd)
    (a : C) (u : L.presheaf.obj (op a)) :
    sectionWayBelowIdeal L Λ a u =
      idealSpan (⋃ (b : C) (f : b ⟶ a),
        ((idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
          (((Λ.app (op a)).hom u :
            ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
              forgetFrmToSupLat) a).val f) : Order.Ideal (L.presheaf.obj (op a))) :
          Set (L.presheaf.obj (op a)))) := rfl

omit [HasWeakPullbacks C] in
private theorem sectionWayBelowIdeal_mono (L : InternalFrm C)
    (Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd)
    (a : C) : Monotone (sectionWayBelowIdeal L Λ a) := by
  intro u v huv
  refine idealSpan_mono (Set.iUnion_mono fun b ↦ Set.iUnion_mono fun f ↦ ?_)
  exact SetLike.coe_subset_coe.mpr
    (idealMap_mono (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
      (((Λ.app (op a)).hom.monotone huv) f))

/-- Canonical embedding sending a section ideal `I` of `L(a)` to the lax-compatible internal
ideal `(L(f)[I])_{f : b ⟶ a}` in `(internalFrmIdlObj L)(a)`. -/
def idealToInternalIdeal (L : InternalFrm C) (a : C)
    (I : Order.Ideal (L.presheaf.obj (op a))) :
    ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) a where
  val b f :=
    idealMap ((L.presheaf.map f.op).hom : L.presheaf.obj (op a) →o L.presheaf.obj (op b)) I
  lax_compat {b c} f g := by
    have hcomp_map :
        (((L.presheaf.map g.op).hom : L.presheaf.obj (op b) →o L.presheaf.obj (op c)).comp
          ((L.presheaf.map f.op).hom : L.presheaf.obj (op a) →o L.presheaf.obj (op b))) =
        ((L.presheaf.map (g ≫ f).op).hom :
          L.presheaf.obj (op a) →o L.presheaf.obj (op c)) := by
      ext x
      change (L.presheaf.map g.op).hom ((L.presheaf.map f.op).hom x) =
        (L.presheaf.map (g ≫ f).op).hom x
      rw [op_comp, L.presheaf.map_comp, Frm.hom_comp, FrameHom.comp_apply]
    change idealMap ((L.presheaf.map g.op).hom :
          L.presheaf.obj (op b) →o L.presheaf.obj (op c))
        (idealMap ((L.presheaf.map f.op).hom :
          L.presheaf.obj (op a) →o L.presheaf.obj (op b)) I) ≤
      idealMap ((L.presheaf.map (g ≫ f).op).hom :
          L.presheaf.obj (op a) →o L.presheaf.obj (op c)) I
    rw [← idealMap_comp, hcomp_map]

omit [HasWeakPullbacks C] in
@[simp, grind =] theorem val_idealToInternalIdeal (L : InternalFrm C) (a : C)
    (I : Order.Ideal (L.presheaf.obj (op a))) {b : C} (f : b ⟶ a) :
    (idealToInternalIdeal L a I).val f =
      idealMap ((L.presheaf.map f.op).hom : L.presheaf.obj (op a) →o L.presheaf.obj (op b)) I :=
  rfl

theorem internalIdealSup_idealToInternalIdeal (L : InternalFrm C) (a : C)
    (I : Order.Ideal (L.presheaf.obj (op a))) :
    ((internalIdealSup L).natTrans.app (op a)).hom (idealToInternalIdeal L a I) = idealSup I := by
  rw [internalIdealSup_app_apply]
  refine le_antisymm (iSup_le fun b ↦ iSup_le fun f ↦ ?_) ?_
  · rw [val_idealToInternalIdeal, L.sigma_le_iff f]
    exact sSup_le fun y ⟨x, hx, hy⟩ ↦ hy.trans (OrderHomClass.mono (L.presheaf.map f.op).hom
      (le_sSup hx))
  · have hid : L.sigma (𝟙 a) (idealSup ((idealToInternalIdeal L a I).val (𝟙 a))) =
        idealSup I := by
      have hid_map : ((L.presheaf.map (𝟙 a).op).hom :
          L.presheaf.obj (op a) →o L.presheaf.obj (op a)) = OrderHom.id := by
        ext x
        change (L.presheaf.map (𝟙 (op a))).hom x = x
        rw [L.presheaf.map_id, Frm.hom_id, FrameHom.id_apply]
      rw [val_idealToInternalIdeal, L.sigma_id, hid_map, idealMap_id]
    exact hid ▸ le_iSup_of_le a (le_iSup
      (fun f : a ⟶ a ↦ L.sigma f (idealSup ((idealToInternalIdeal L a I).val f))) (𝟙 a))

/-- `sectionWayBelowIdeal L Λ a` is left adjoint to `idealSup : Order.Ideal (L(a)) → L(a)`
whenever `Λ` is sectionwise left adjoint to `internalIdealSup L`. -/
theorem gc_sectionWayBelowIdeal_idealSup (L : InternalFrm C)
    {Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd}
    (hΛ : ∀ a : C,
      GaloisConnection (Λ.app (op a)).hom ((internalIdealSup L).natTrans.app (op a)).hom)
    (a : C) :
    GaloisConnection (sectionWayBelowIdeal L Λ a) idealSup := by
  intro u I
  let lam_u : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) a := (Λ.app (op a)).hom u
  have hspan : sectionWayBelowIdeal L Λ a u ≤ I ↔
      ∀ (b : C) (f : b ⟶ a),
        idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
          (lam_u.val f) ≤ I := by
    change idealSpan (⋃ (b : C) (f : b ⟶ a),
        ((idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
          (lam_u.val f) : Order.Ideal (L.presheaf.obj (op a))) :
          Set (L.presheaf.obj (op a)))) ≤ I ↔ _
    rw [idealSpan_le_iff]
    simp only [Set.iUnion_subset_iff, SetLike.coe_subset_coe]
  calc sectionWayBelowIdeal L Λ a u ≤ I
      ↔ ∀ (b : C) (f : b ⟶ a),
          idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
            (lam_u.val f) ≤ I := hspan
    _ ↔ ∀ (b : C) (f : b ⟶ a),
          lam_u.val f ≤ (idealToInternalIdeal L a I).val f := by
        refine forall_congr' fun b ↦ forall_congr' fun f ↦ ?_
        rw [val_idealToInternalIdeal]
        exact idealMap_le_iff_of_gc (L.gc f)
    _ ↔ lam_u ≤ idealToInternalIdeal L a I := ZCarrier.le_iff.symm
    _ ↔ u ≤ ((internalIdealSup L).natTrans.app (op a)).hom (idealToInternalIdeal L a I) :=
        hΛ a u (idealToInternalIdeal L a I)
    _ ↔ u ≤ idealSup I := by rw [internalIdealSup_idealToInternalIdeal]

/-- When `Λ` is sectionwise left adjoint to `internalIdealSup L`, `sectionWayBelowIdeal L Λ a u`
coincides with `wayBelowIdeal u` in the section frame `L(a)`. -/
@[grind =]
theorem sectionWayBelowIdeal_eq_wayBelowIdeal (L : InternalFrm C)
    {Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd}
    (hΛ : ∀ a : C,
      GaloisConnection (Λ.app (op a)).hom ((internalIdealSup L).natTrans.app (op a)).hom)
    (a : C) (u : L.presheaf.obj (op a)) :
    sectionWayBelowIdeal L Λ a u = wayBelowIdeal u :=
  eq_wayBelowIdeal_of_gc_idealSup (gc_sectionWayBelowIdeal_idealSup L hΛ a) u

/-- If an internal frame `L : InternalFrm C` is internally locally compact, then every section
`L(a)` is locally compact (`IsLocallyCompactFrame (L.presheaf.obj (op a))`). -/
theorem isLocallyCompactFrame_section (L : InternalFrm C)
    (hL : IsInternalLocallyCompactFrame L) (a : C) :
    IsLocallyCompactFrame (L.presheaf.obj (op a)) := by
  obtain ⟨Λ, hΛ⟩ := hL
  exact isLocallyCompactFrame_iff_exists_gc_idealSup.mpr
    ⟨⟨sectionWayBelowIdeal L Λ a, sectionWayBelowIdeal_mono L Λ a⟩,
      gc_sectionWayBelowIdeal_idealSup L hΛ a⟩

private theorem sectionWayBelowIdeal_map_le (L : InternalFrm C)
    {Λ : L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd}
    {b a : C} (g : b ⟶ a) (u : L.presheaf.obj (op a)) :
    idealMap ((L.presheaf.map g.op).hom : L.presheaf.obj (op a) →o L.presheaf.obj (op b))
      (sectionWayBelowIdeal L Λ a u) ≤
      sectionWayBelowIdeal L Λ b ((L.presheaf.map g.op).hom u) := by
  let gSup : SupBotHom (L.presheaf.obj (op a)) (L.presheaf.obj (op b)) :=
    { toFun := (L.presheaf.map g.op).hom
      map_sup' := map_sup _
      map_bot' := map_bot _ }
  change idealMap (gSup : L.presheaf.obj (op a) →o L.presheaf.obj (op b))
      (idealSpan (⋃ (c : C) (f : c ⟶ a),
        ((idealMap (L.sigmaSupHom f : L.presheaf.obj (op c) →o L.presheaf.obj (op a))
          (((Λ.app (op a)).hom u :
            ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
              forgetFrmToSupLat) a).val f) : Order.Ideal (L.presheaf.obj (op a))) :
          Set (L.presheaf.obj (op a))))) ≤
    sectionWayBelowIdeal L Λ b ((L.presheaf.map g.op).hom u)
  rw [idealMap_eq_idealSpan_image, idealSpan_le_iff, Set.image_subset_iff]
  change idealSpan (⋃ (c : C) (f : c ⟶ a), _) ≤
    idealComap gSup (sectionWayBelowIdeal L Λ b ((L.presheaf.map g.op).hom u))
  rw [idealSpan_le_iff, Set.iUnion_subset_iff]
  intro c
  rw [Set.iUnion_subset_iff]
  intro f
  change idealMap (L.sigmaSupHom f : L.presheaf.obj (op c) →o L.presheaf.obj (op a))
      (((Λ.app (op a)).hom u : ZCarrier _ a).val f) ≤
    idealComap gSup (sectionWayBelowIdeal L Λ b ((L.presheaf.map g.op).hom u))
  rw [← gc_idealMap_idealComap gSup]
  have hcomp_eq : idealMap (gSup : L.presheaf.obj (op a) →o L.presheaf.obj (op b))
      (idealMap (L.sigmaSupHom f : L.presheaf.obj (op c) →o L.presheaf.obj (op a))
        (((Λ.app (op a)).hom u : ZCarrier _ a).val f)) =
      idealMap ((gSup : L.presheaf.obj (op a) →o L.presheaf.obj (op b)).comp
        (L.sigmaSupHom f : L.presheaf.obj (op c) →o L.presheaf.obj (op a)))
        (((Λ.app (op a)).hom u : ZCarrier _ a).val f) :=
    (idealMap_comp (gSup : L.presheaf.obj (op a) →o L.presheaf.obj (op b))
      (L.sigmaSupHom f : L.presheaf.obj (op c) →o L.presheaf.obj (op a))
      (((Λ.app (op a)).hom u : ZCarrier _ a).val f)).symm
  rw [hcomp_eq]
  let d : C := weakPullback f g
  let k : d ⟶ c := weakPullback.fst f g
  let h : d ⟶ b := weakPullback.snd f g
  have hbc_map :
      ((gSup : L.presheaf.obj (op a) →o L.presheaf.obj (op b)).comp
        (L.sigmaSupHom f : _ →o _)) =
      ((L.sigmaSupHom h : _ →o _).comp
        ((L.presheaf.map k.op).hom : L.presheaf.obj (op c) →o L.presheaf.obj (op d))) := by
    ext x
    exact L.beckChevalley (isWeakPullbackSq_weakPullback f g) x
  rw [hbc_map]
  have hcomp_eq2 : idealMap ((L.sigmaSupHom h : L.presheaf.obj (op d) →o L.presheaf.obj (op b)).comp
      ((L.presheaf.map k.op).hom : L.presheaf.obj (op c) →o L.presheaf.obj (op d)))
      (((Λ.app (op a)).hom u : ZCarrier _ a).val f) =
      idealMap (L.sigmaSupHom h : L.presheaf.obj (op d) →o L.presheaf.obj (op b))
        (idealMap ((L.presheaf.map k.op).hom : L.presheaf.obj (op c) →o L.presheaf.obj (op d))
          (((Λ.app (op a)).hom u : ZCarrier _ a).val f)) :=
    idealMap_comp (L.sigmaSupHom h : L.presheaf.obj (op d) →o L.presheaf.obj (op b))
      ((L.presheaf.map k.op).hom : L.presheaf.obj (op c) →o L.presheaf.obj (op d))
      (((Λ.app (op a)).hom u : ZCarrier _ a).val f)
  rw [hcomp_eq2]
  have hlax : idealMap
      ((L.presheaf.map k.op).hom : L.presheaf.obj (op c) →o L.presheaf.obj (op d))
      (((Λ.app (op a)).hom u : ZCarrier _ a).val f) ≤
      (((Λ.app (op a)).hom u : ZCarrier _ a).val (k ≫ f)) :=
    (((Λ.app (op a)).hom u : ZCarrier _ a).lax_compat f k)
  have hcond : k ≫ f = h ≫ g := weakPullback.condition
  have hnat := ConcreteCategory.congr_hom (C := PartOrd.{u}) (Λ.naturality g.op) u
  have hnat_val :
      (((Λ.app (op b)).hom ((L.presheaf.map g.op).hom u) : ZCarrier _ b).val h) =
      (((Λ.app (op a)).hom u : ZCarrier _ a).val (h ≫ g)) := by
    have h' :
        (((Λ.app (op b)).hom ((L.presheaf.map g.op).hom u) : ZCarrier _ b).val h) =
        (zRestrict _ g ((Λ.app (op a)).hom u : ZCarrier _ a)).val h :=
      congrArg (fun z : ZCarrier _ b ↦ z.val h) hnat
    exact h'
  have hcompat :
      idealMap ((L.presheaf.map k.op).hom : L.presheaf.obj (op c) →o L.presheaf.obj (op d))
        (((Λ.app (op a)).hom u : ZCarrier _ a).val f) ≤
        (((Λ.app (op b)).hom ((L.presheaf.map g.op).hom u) : ZCarrier _ b).val h) := by
    refine hlax.trans ?_
    rw [hcond, hnat_val]
    exact le_rfl
  refine (idealMap_mono (L.sigmaSupHom h : L.presheaf.obj (op d) →o L.presheaf.obj (op b))
    hcompat).trans ?_
  intro z hz
  exact subset_idealSpan _ (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨h, hz⟩⟩)

/-- If an internal frame `L : InternalFrm C` is internally locally compact, then every transition
homomorphism `L(g) : L(a) → L(b)` preserves the way-below relation `Order.WayBelow` of the
sections. -/
theorem map_wayBelow_of_isInternalLocallyCompactFrame (L : InternalFrm C)
    (hL : IsInternalLocallyCompactFrame L) {b a : C} (g : b ⟶ a)
    {w u : L.presheaf.obj (op a)} (hw : Order.WayBelow w u) :
    Order.WayBelow ((L.presheaf.map g.op).hom w) ((L.presheaf.map g.op).hom u) := by
  obtain ⟨Λ, hΛ⟩ := hL
  have hw' : w ∈ sectionWayBelowIdeal L Λ a u := by
    rwa [sectionWayBelowIdeal_eq_wayBelowIdeal L hΛ a u, mem_wayBelowIdeal_iff]
  change (L.presheaf.map g.op).hom w ∈ wayBelowIdeal ((L.presheaf.map g.op).hom u)
  rw [← sectionWayBelowIdeal_eq_wayBelowIdeal L hΛ b ((L.presheaf.map g.op).hom u)]
  exact sectionWayBelowIdeal_map_le L g u ⟨w, hw', le_rfl⟩

/-- Equivalent dual formulation: if `L : InternalFrm C` is internally locally compact,
the right adjoint `(L(g))_*` of every transition map `L(g)` preserves nonempty directed suprema. -/
theorem rightAdjoint_map_directed_sSup_of_isInternalLocallyCompactFrame (L : InternalFrm C)
    (hL : IsInternalLocallyCompactFrame L) {b a : C} (g : b ⟶ a) {D : Set (L.presheaf.obj (op b))}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    (L.presheaf.map g.op).hom.rightAdjoint (sSup D) =
      sSup ((L.presheaf.map g.op).hom.rightAdjoint '' D) := by
  have hlc : IsLocallyCompactFrame (L.presheaf.obj (op a)) :=
    isLocallyCompactFrame_section L hL a
  have hcont : Order.IsContinuousPreorder (L.presheaf.obj (op a)) :=
    isLocallyCompactFrame_iff.mp hlc
  exact (preserves_wayBelow_iff_rightAdjoint_map_directed_sSup
    ((L.presheaf.map g.op).hom : sSupHom _ _)).mp
    (fun _ _ hw ↦ map_wayBelow_of_isInternalLocallyCompactFrame L hL g hw) hne hdir

/-- Induced internal ideal morphism
$\mathrm{Idl}_{\hat{\mathcal{C}}}\varphi : \mathrm{Idl}_{\hat{\mathcal{C}}} L \to
\mathrm{Idl}_{\hat{\mathcal{C}}} M$ in `InternalFrm C` for any `φ : L ⟶ M`. -/
def internalFrmIdlMap {L M : InternalFrm C} (φ : L ⟶ M) :
    internalFrmIdlObj L ⟶ internalFrmIdlObj M :=
  (internalFrmIdlFunctor C).map ((internalFrmForgetToBddDistLat C).map φ)

omit [HasWeakPullbacks C] in
@[simp, grind =] theorem val_internalFrmIdlMap_app {L M : InternalFrm C} (φ : L ⟶ M) (a : C)
    (I : ZCarrier ((internalFrmForgetToBddDistLat C).obj L ⋙ idlFrmFunctor ⋙
      forgetFrmToSupLat) a) {b : C} (f : b ⟶ a) :
    (((internalFrmIdlMap φ).natTrans.app (op a)).hom I :
        ZCarrier ((internalFrmForgetToBddDistLat C).obj M ⋙ idlFrmFunctor ⋙
          forgetFrmToSupLat) a).val f =
      idealMap (((φ.natTrans.app (op b)).hom :
        L.presheaf.obj (op b) →o M.presheaf.obj (op b))) (I.val f) := rfl

/-- An internal frame morphism `φ : L ⟶ M` between internally locally compact frames *preserves
the internal way-below relation* if for every choice of sectionwise left adjoints `Λ_L` and `Λ_M`
to `internalIdealSup L` and `internalIdealSup M`, the lax square
`(internalFrmIdlMap φ)_a (Λ_L a u) ≤ Λ_M a (φ_a u)` holds at every stage `a : C` and `u : L(a)`. -/
def PreservesInternalWayBelow {L M : InternalFrm C} (φ : L ⟶ M) : Prop :=
  ∀ (ΛL : L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd)
    (ΛM : M.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj M).presheaf ⋙ forgetFrmToPartOrd),
    (∀ a : C, GaloisConnection (ΛL.app (op a)).hom ((internalIdealSup L).natTrans.app (op a)).hom) →
    (∀ a : C, GaloisConnection (ΛM.app (op a)).hom ((internalIdealSup M).natTrans.app (op a)).hom) →
    ∀ (a : C) (u : L.presheaf.obj (op a)),
      ((internalFrmIdlMap φ).natTrans.app (op a)).hom ((ΛL.app (op a)).hom u) ≤
        (ΛM.app (op a)).hom ((φ.natTrans.app (op a)).hom u)

theorem preservesInternalWayBelow_def {L M : InternalFrm C} (φ : L ⟶ M) :
    PreservesInternalWayBelow φ =
      (∀ (ΛL : L.presheaf ⋙ forgetFrmToPartOrd ⟶
            (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd)
        (ΛM : M.presheaf ⋙ forgetFrmToPartOrd ⟶
            (internalFrmIdlObj M).presheaf ⋙ forgetFrmToPartOrd),
        (∀ a : C,
          GaloisConnection (ΛL.app (op a)).hom ((internalIdealSup L).natTrans.app (op a)).hom) →
        (∀ a : C,
          GaloisConnection (ΛM.app (op a)).hom ((internalIdealSup M).natTrans.app (op a)).hom) →
        ∀ (a : C) (u : L.presheaf.obj (op a)),
          ((internalFrmIdlMap φ).natTrans.app (op a)).hom ((ΛL.app (op a)).hom u) ≤
            (ΛM.app (op a)).hom ((φ.natTrans.app (op a)).hom u)) := rfl

/-- Left adjointness uniquely determines `ΛL` at every stage, so `PreservesInternalWayBelow φ`
follows from checking the lax square for a single pair of left adjoints `(ΛL, ΛM)`. -/
theorem preservesInternalWayBelow_of_gc {L M : InternalFrm C} (φ : L ⟶ M)
    {ΛL : L.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd}
    {ΛM : M.presheaf ⋙ forgetFrmToPartOrd ⟶ (internalFrmIdlObj M).presheaf ⋙ forgetFrmToPartOrd}
    (hΛL : ∀ a : C,
      GaloisConnection (ΛL.app (op a)).hom ((internalIdealSup L).natTrans.app (op a)).hom)
    (hΛM : ∀ a : C,
      GaloisConnection (ΛM.app (op a)).hom ((internalIdealSup M).natTrans.app (op a)).hom)
    (hlax : ∀ (a : C) (u : L.presheaf.obj (op a)),
      ((internalFrmIdlMap φ).natTrans.app (op a)).hom ((ΛL.app (op a)).hom u) ≤
        (ΛM.app (op a)).hom ((φ.natTrans.app (op a)).hom u)) :
    PreservesInternalWayBelow φ := by
  intro ΛL' ΛM' hΛL' hΛM' a u
  have hL : (ΛL'.app (op a)).hom u = (ΛL.app (op a)).hom u :=
    ((hΛL' a).l_unique (hΛL a) fun _ ↦ rfl)
  have hM : (ΛM'.app (op a)).hom ((φ.natTrans.app (op a)).hom u) =
      (ΛM.app (op a)).hom ((φ.natTrans.app (op a)).hom u) :=
    ((hΛM' a).l_unique (hΛM a) fun _ ↦ rfl)
  rw [hL, hM]
  exact hlax a u

theorem preservesInternalWayBelow_id (L : InternalFrm C) : PreservesInternalWayBelow (𝟙 L) := by
  intro ΛL ΛM hΛL hΛM a u
  have hL : (ΛL.app (op a)).hom u = (ΛM.app (op a)).hom u :=
    ((hΛL a).l_unique (hΛM a) fun _ ↦ rfl)
  have hid : ((internalFrmIdlMap (𝟙 L)).natTrans.app (op a)).hom ((ΛL.app (op a)).hom u) =
      (ΛL.app (op a)).hom u := by
    refine ZCarrier.ext fun b f ↦ ?_
    change idealMap (OrderHom.id : L.presheaf.obj (op b) →o L.presheaf.obj (op b))
        (((ΛL.app (op a)).hom u : ZCarrier _ a).val f) =
      (((ΛL.app (op a)).hom u : ZCarrier _ a).val f)
    exact idealMap_id _
  rw [hid, hL]
  exact le_rfl

theorem PreservesInternalWayBelow.comp {L M N : InternalFrm C} {φ : L ⟶ M} {ψ : M ⟶ N}
    (hφ : PreservesInternalWayBelow φ) (hψ : PreservesInternalWayBelow ψ)
    (hM : IsInternalLocallyCompactFrame M) :
    PreservesInternalWayBelow (φ ≫ ψ) := by
  obtain ⟨ΛM, hΛM⟩ := hM
  intro ΛL ΛN hΛL hΛN a u
  have h1 := hφ ΛL ΛM hΛL hΛM a u
  have h2 := hψ ΛM ΛN hΛM hΛN a ((φ.natTrans.app (op a)).hom u)
  have hfunc : ((internalFrmIdlMap (φ ≫ ψ)).natTrans.app (op a)).hom ((ΛL.app (op a)).hom u) =
      ((internalFrmIdlMap ψ).natTrans.app (op a)).hom
        (((internalFrmIdlMap φ).natTrans.app (op a)).hom ((ΛL.app (op a)).hom u)) := by
    refine ZCarrier.ext fun b f ↦ ?_
    change idealMap
        ((((φ ≫ ψ).natTrans.app (op b)).hom : L.presheaf.obj (op b) →o N.presheaf.obj (op b)))
          (((ΛL.app (op a)).hom u : ZCarrier _ a).val f) =
      idealMap
        (((ψ.natTrans.app (op b)).hom : M.presheaf.obj (op b) →o N.presheaf.obj (op b)))
        (idealMap
          (((φ.natTrans.app (op b)).hom : L.presheaf.obj (op b) →o M.presheaf.obj (op b)))
          (((ΛL.app (op a)).hom u : ZCarrier _ a).val f))
    exact idealMap_comp
      (((ψ.natTrans.app (op b)).hom : M.presheaf.obj (op b) →o N.presheaf.obj (op b)))
      (((φ.natTrans.app (op b)).hom : L.presheaf.obj (op b) →o M.presheaf.obj (op b)))
      (((ΛL.app (op a)).hom u : ZCarrier _ a).val f)
  rw [hfunc]
  exact (OrderHomClass.mono ((internalFrmIdlMap ψ).natTrans.app (op a)).hom h1).trans h2

/-- If `L` and `M` are internally locally compact frames and `φ : L ⟶ M` preserves
the internal way-below relation, then every section component `φ^a : L(a) → M(a)` preserves the
way-below relation `Order.WayBelow` of the sections. -/
theorem map_wayBelow_of_preservesInternalWayBelow {L M : InternalFrm C}
    (hL : IsInternalLocallyCompactFrame L) (hM : IsInternalLocallyCompactFrame M)
    {φ : L ⟶ M} (hφ : PreservesInternalWayBelow φ) (a : C)
    {w u : L.presheaf.obj (op a)} (hw : Order.WayBelow w u) :
    Order.WayBelow ((φ.natTrans.app (op a)).hom w) ((φ.natTrans.app (op a)).hom u) := by
  obtain ⟨ΛL, hΛL⟩ := hL
  obtain ⟨ΛM, hΛM⟩ := hM
  have hw' : w ∈ sectionWayBelowIdeal L ΛL a u := by
    rwa [sectionWayBelowIdeal_eq_wayBelowIdeal L hΛL a u, mem_wayBelowIdeal_iff]
  change (φ.natTrans.app (op a)).hom w ∈ wayBelowIdeal ((φ.natTrans.app (op a)).hom u)
  rw [← sectionWayBelowIdeal_eq_wayBelowIdeal M hΛM a ((φ.natTrans.app (op a)).hom u)]
  let φSup : SupBotHom (L.presheaf.obj (op a)) (M.presheaf.obj (op a)) :=
    { toFun := (φ.natTrans.app (op a)).hom
      map_sup' := map_sup _
      map_bot' := map_bot _ }
  have himg : idealMap (φSup : L.presheaf.obj (op a) →o M.presheaf.obj (op a))
      (sectionWayBelowIdeal L ΛL a u) ≤
      sectionWayBelowIdeal M ΛM a ((φ.natTrans.app (op a)).hom u) := by
    change idealMap (φSup : L.presheaf.obj (op a) →o M.presheaf.obj (op a))
        (idealSpan (⋃ (b : C) (f : b ⟶ a),
          ((idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
            (((ΛL.app (op a)).hom u : ZCarrier _ a).val f) :
            Order.Ideal (L.presheaf.obj (op a))) : Set (L.presheaf.obj (op a))))) ≤
      sectionWayBelowIdeal M ΛM a ((φ.natTrans.app (op a)).hom u)
    rw [idealMap_eq_idealSpan_image, idealSpan_le_iff, Set.image_subset_iff]
    change idealSpan (⋃ (b : C) (f : b ⟶ a), _) ≤
      idealComap φSup (sectionWayBelowIdeal M ΛM a ((φ.natTrans.app (op a)).hom u))
    rw [idealSpan_le_iff, Set.iUnion_subset_iff]
    intro b
    rw [Set.iUnion_subset_iff]
    intro f
    change idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
        (((ΛL.app (op a)).hom u : ZCarrier _ a).val f) ≤
      idealComap φSup (sectionWayBelowIdeal M ΛM a ((φ.natTrans.app (op a)).hom u))
    rw [← gc_idealMap_idealComap φSup]
    have hcomp_eq : idealMap (φSup : L.presheaf.obj (op a) →o M.presheaf.obj (op a))
        (idealMap (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
          (((ΛL.app (op a)).hom u : ZCarrier _ a).val f)) =
        idealMap ((φSup : L.presheaf.obj (op a) →o M.presheaf.obj (op a)).comp
          (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a)))
          (((ΛL.app (op a)).hom u : ZCarrier _ a).val f) :=
      (idealMap_comp (φSup : L.presheaf.obj (op a) →o M.presheaf.obj (op a))
        (L.sigmaSupHom f : L.presheaf.obj (op b) →o L.presheaf.obj (op a))
        (((ΛL.app (op a)).hom u : ZCarrier _ a).val f)).symm
    rw [hcomp_eq]
    have hsig_eq :
        ((φSup : L.presheaf.obj (op a) →o M.presheaf.obj (op a)).comp
          (L.sigmaSupHom f : _ →o _)) =
        ((M.sigmaSupHom f : _ →o _).comp
          ((φ.natTrans.app (op b)).hom : L.presheaf.obj (op b) →o M.presheaf.obj (op b))) := by
      ext x
      exact φ.map_sigma f x
    rw [hsig_eq]
    have hcomp_eq2 : idealMap
        ((M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a)).comp
          ((φ.natTrans.app (op b)).hom : L.presheaf.obj (op b) →o M.presheaf.obj (op b)))
        (((ΛL.app (op a)).hom u : ZCarrier _ a).val f) =
        idealMap (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))
          (idealMap
            ((φ.natTrans.app (op b)).hom : L.presheaf.obj (op b) →o M.presheaf.obj (op b))
            (((ΛL.app (op a)).hom u : ZCarrier _ a).val f)) :=
      idealMap_comp (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))
        ((φ.natTrans.app (op b)).hom : L.presheaf.obj (op b) →o M.presheaf.obj (op b))
        (((ΛL.app (op a)).hom u : ZCarrier _ a).val f)
    rw [hcomp_eq2]
    have hlax : idealMap
        ((φ.natTrans.app (op b)).hom : L.presheaf.obj (op b) →o M.presheaf.obj (op b))
        (((ΛL.app (op a)).hom u : ZCarrier _ a).val f) ≤
        (((ΛM.app (op a)).hom ((φ.natTrans.app (op a)).hom u) : ZCarrier _ a).val f) :=
      (hφ ΛL ΛM hΛL hΛM a u) f
    refine (idealMap_mono (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))
      hlax).trans ?_
    intro z hz
    exact subset_idealSpan _ (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨f, hz⟩⟩)
  exact himg ⟨w, hw', le_rfl⟩

end InternalLocalCompactness

section InternalCategories

/-- Continuous complete lattices `Order.IsContinuousPreorder` (and `CompleteLattice`) in `Type u`,
with `sSupHom` morphisms that preserve `Order.WayBelow`, i.e., `ContLat_≪`. -/
structure ContLatCat : Type (u + 1) where
  /-- The underlying complete lattice. -/
  carrier : Type u
  [lattice : CompleteLattice carrier]
  [continuous : Order.IsContinuousPreorder carrier]

attribute [instance] ContLatCat.lattice ContLatCat.continuous

/-- A `sSupHom` between continuous lattices that preserves `Order.WayBelow`. -/
@[ext] structure ContLatCat.Hom (A B : ContLatCat.{u}) : Type u where
  /-- The underlying `sSupHom`. -/
  hom : sSupHom A.carrier B.carrier
  /-- Preservation of the way-below relation. -/
  map_wayBelow : ∀ ⦃x y : A.carrier⦄, Order.WayBelow x y → Order.WayBelow (hom x) (hom y)

instance ContLatCat.instCategory : Category.{u} ContLatCat.{u} where
  Hom := ContLatCat.Hom
  id A := { hom := sSupHom.id A.carrier, map_wayBelow := fun _ _ h ↦ h }
  comp f g :=
    { hom := g.hom.comp f.hom
      map_wayBelow := fun _ _ h ↦ g.map_wayBelow (f.map_wayBelow h) }

/-- Category `ContLat_≪[Cᵒᵖ, Set]` of internally continuous suplattices and internal way-below
preserving morphisms. -/
structure InternalContLatCat (C : Type u) [SmallCategory C] [HasWeakPullbacks C] :
    Type (u + 1) where
  /-- The underlying internal suplattice. -/
  obj : InternalSupLat C
  /-- Proof that `obj` is internally continuous. -/
  isContinuous : IsInternalContinuousSupLat obj

section
variable {C : Type u} [SmallCategory C] [HasWeakPullbacks C]

/-- Internal suplattice ideal morphism `internalSupLatIdlFunctor C` on `φ : M ⟶ N`. -/
def internalSupLatIdlMap {M N : InternalSupLat C} (φ : M ⟶ N) :
    internalSupLatIdlObj M ⟶ internalSupLatIdlObj N :=
  (internalSupLatIdlFunctor C).map ((internalSupLatForgetToSemilatSup C).map φ)

omit [HasWeakPullbacks C] in
@[simp, grind =] theorem val_internalSupLatIdlMap_app {M N : InternalSupLat C} (φ : M ⟶ N)
    (a : C)
    (I : ZCarrier ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) a)
    {b : C} (f : b ⟶ a) :
    (((internalSupLatIdlMap φ).natTrans.app (op a)).hom I :
        ZCarrier ((internalSupLatForgetToSemilatSup C).obj N ⋙ idlSupLatFunctor) a).val f =
      idealMap (((φ.natTrans.app (op b)).hom :
        M.presheaf.obj (op b) →o N.presheaf.obj (op b))) (I.val f) := rfl

/-- Internal way-below preservation for morphisms of `InternalSupLat C`. -/
def PreservesInternalSupLatWayBelow {M N : InternalSupLat C} (φ : M ⟶ N) : Prop :=
  ∀ (ΛM : M.presheaf ⋙ forgetSupLatToPartOrd ⟶
        (internalSupLatIdlObj M).presheaf ⋙ forgetSupLatToPartOrd)
    (ΛN : N.presheaf ⋙ forgetSupLatToPartOrd ⟶
        (internalSupLatIdlObj N).presheaf ⋙ forgetSupLatToPartOrd),
    (∀ a : C, GaloisConnection (ΛM.app (op a)).hom
      ((internalSupLatIdealSup M).natTrans.app (op a)).hom) →
    (∀ a : C, GaloisConnection (ΛN.app (op a)).hom
      ((internalSupLatIdealSup N).natTrans.app (op a)).hom) →
    ∀ (a : C) (u : M.presheaf.obj (op a)),
      ((internalSupLatIdlMap φ).natTrans.app (op a)).hom ((ΛM.app (op a)).hom u) ≤
        (ΛN.app (op a)).hom ((φ.natTrans.app (op a)).hom u)

/-- Morphisms in `InternalContLatCat C`. -/
@[ext] structure InternalContLatCat.Hom (M N : InternalContLatCat C) : Type u where
  /-- Underlying morphism of internal suplattices. -/
  hom : M.obj ⟶ N.obj
  /-- Preservation of the internal way-below relation. -/
  preserves_wayBelow : PreservesInternalSupLatWayBelow hom

instance InternalContLatCat.instCategory :
    Category.{u} (InternalContLatCat C) where
  Hom := InternalContLatCat.Hom
  id M :=
    { hom := 𝟙 M.obj
      preserves_wayBelow := by
        intro Λ₁ Λ₂ h₁ h₂ a u
        have heq : (Λ₁.app (op a)).hom u = (Λ₂.app (op a)).hom u :=
          ((h₁ a).l_unique (h₂ a) fun _ ↦ rfl)
        have hid : ((internalSupLatIdlMap (𝟙 M.obj)).natTrans.app (op a)).hom
            ((Λ₁.app (op a)).hom u) = (Λ₁.app (op a)).hom u := by
          refine ZCarrier.ext fun b f ↦ ?_
          change idealMap (OrderHom.id : M.obj.presheaf.obj (op b) →o M.obj.presheaf.obj (op b))
              (((Λ₁.app (op a)).hom u : ZCarrier _ a).val f) =
            (((Λ₁.app (op a)).hom u : ZCarrier _ a).val f)
          exact idealMap_id _
        rw [hid, heq]
        exact le_rfl }
  comp {M N P} f g :=
    { hom := f.hom ≫ g.hom
      preserves_wayBelow := by
        obtain ⟨ΛN, hΛN⟩ := N.isContinuous
        intro ΛM ΛP hΛM hΛP a u
        have h1 := f.preserves_wayBelow ΛM ΛN hΛM hΛN a u
        have h2 := g.preserves_wayBelow ΛN ΛP hΛN hΛP a ((f.hom.natTrans.app (op a)).hom u)
        have hfunc : ((internalSupLatIdlMap (f.hom ≫ g.hom)).natTrans.app (op a)).hom
              ((ΛM.app (op a)).hom u) =
            ((internalSupLatIdlMap g.hom).natTrans.app (op a)).hom
              (((internalSupLatIdlMap f.hom).natTrans.app (op a)).hom ((ΛM.app (op a)).hom u)) := by
          refine ZCarrier.ext fun b h ↦ ?_
          change idealMap
              ((((f.hom ≫ g.hom).natTrans.app (op b)).hom :
                M.obj.presheaf.obj (op b) →o P.obj.presheaf.obj (op b)))
                (((ΛM.app (op a)).hom u : ZCarrier _ a).val h) =
            idealMap
              (((g.hom.natTrans.app (op b)).hom :
                N.obj.presheaf.obj (op b) →o P.obj.presheaf.obj (op b)))
              (idealMap
                (((f.hom.natTrans.app (op b)).hom :
                  M.obj.presheaf.obj (op b) →o N.obj.presheaf.obj (op b)))
                (((ΛM.app (op a)).hom u : ZCarrier _ a).val h))
          exact idealMap_comp
            (((g.hom.natTrans.app (op b)).hom :
              N.obj.presheaf.obj (op b) →o P.obj.presheaf.obj (op b)))
            (((f.hom.natTrans.app (op b)).hom :
              M.obj.presheaf.obj (op b) →o N.obj.presheaf.obj (op b)))
            (((ΛM.app (op a)).hom u : ZCarrier _ a).val h)
        rw [hfunc]
        exact (OrderHomClass.mono
          ((internalSupLatIdlMap g.hom).natTrans.app (op a)).hom h1).trans h2 }

private def supLatSectionWayBelowIdeal (M : InternalSupLat C)
    (Λ : M.presheaf ⋙ forgetSupLatToPartOrd ⟶
      (internalSupLatIdlObj M).presheaf ⋙ forgetSupLatToPartOrd)
    (a : C) (u : M.presheaf.obj (op a)) : Order.Ideal (M.presheaf.obj (op a)) :=
  let lam : ZCarrier ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) a :=
    (Λ.app (op a)).hom u
  idealSpan (⋃ (b : C) (f : b ⟶ a),
    ((idealMap (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a)) (lam.val f) :
      Order.Ideal (M.presheaf.obj (op a))) : Set (M.presheaf.obj (op a))))

private theorem gc_supLatSectionWayBelowIdeal_idealSup (M : InternalSupLat C)
    {Λ : M.presheaf ⋙ forgetSupLatToPartOrd ⟶
      (internalSupLatIdlObj M).presheaf ⋙ forgetSupLatToPartOrd}
    (hΛ : ∀ a : C,
      GaloisConnection (Λ.app (op a)).hom ((internalSupLatIdealSup M).natTrans.app (op a)).hom)
    (a : C) :
    GaloisConnection (supLatSectionWayBelowIdeal M Λ a) idealSup := fun u I ↦ by
  let it : ZCarrier ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) a :=
    { val := fun b f ↦
        idealMap ((M.presheaf.map f.op).hom : M.presheaf.obj (op a) →o M.presheaf.obj (op b)) I
      lax_compat := fun {b c} f g ↦ by
        have hcomp_map :
            (((M.presheaf.map g.op).hom : M.presheaf.obj (op b) →o M.presheaf.obj (op c)).comp
              ((M.presheaf.map f.op).hom : M.presheaf.obj (op a) →o M.presheaf.obj (op b))) =
            ((M.presheaf.map (g ≫ f).op).hom :
              M.presheaf.obj (op a) →o M.presheaf.obj (op c)) := by
          ext x
          change (M.presheaf.map g.op).hom ((M.presheaf.map f.op).hom x) =
            (M.presheaf.map (g ≫ f).op).hom x
          rw [op_comp, M.presheaf.map_comp, FormalTopology.SupLat.hom_comp, sSupHom.comp_apply]
        change idealMap ((M.presheaf.map g.op).hom :
              M.presheaf.obj (op b) →o M.presheaf.obj (op c))
            (idealMap ((M.presheaf.map f.op).hom :
              M.presheaf.obj (op a) →o M.presheaf.obj (op b)) I) ≤
          idealMap ((M.presheaf.map (g ≫ f).op).hom :
              M.presheaf.obj (op a) →o M.presheaf.obj (op c)) I
        rw [← idealMap_comp, hcomp_map] }
  have hsup_it : ((internalSupLatIdealSup M).natTrans.app (op a)).hom it = idealSup I := by
    rw [internalSupLatIdealSup_app_apply]
    refine le_antisymm (iSup_le fun b ↦ iSup_le fun f ↦ ?_) ?_
    · rw [M.sigma_le_iff f]
      exact sSup_le fun y ⟨x, hx, hy⟩ ↦ hy.trans (OrderHomClass.mono (M.presheaf.map f.op).hom
        (le_sSup hx))
    · have hid : M.sigma (𝟙 a) (idealSup (it.val (𝟙 a))) = idealSup I := by
        have hid_map : ((M.presheaf.map (𝟙 a).op).hom :
            M.presheaf.obj (op a) →o M.presheaf.obj (op a)) = OrderHom.id := by
          ext x
          change (M.presheaf.map (𝟙 (op a))).hom x = x
          rw [M.presheaf.map_id, FormalTopology.SupLat.hom_id, sSupHom.id_apply]
        change M.sigma (𝟙 a) (idealSup (idealMap
            ((M.presheaf.map (𝟙 a).op).hom : M.presheaf.obj (op a) →o M.presheaf.obj (op a)) I)) =
          idealSup I
        rw [M.sigma_id, hid_map, idealMap_id]
      exact hid ▸ le_iSup_of_le a (le_iSup
        (fun f : a ⟶ a ↦ M.sigma f (idealSup (it.val f))) (𝟙 a))
  let lam_u : ZCarrier ((internalSupLatForgetToSemilatSup C).obj M ⋙ idlSupLatFunctor) a :=
    (Λ.app (op a)).hom u
  have hspan : supLatSectionWayBelowIdeal M Λ a u ≤ I ↔
      ∀ (b : C) (f : b ⟶ a),
        idealMap (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))
          (lam_u.val f) ≤ I := by
    change idealSpan (⋃ (b : C) (f : b ⟶ a),
        ((idealMap (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))
          (lam_u.val f) : Order.Ideal (M.presheaf.obj (op a))) :
          Set (M.presheaf.obj (op a)))) ≤ I ↔ _
    rw [idealSpan_le_iff]
    simp only [Set.iUnion_subset_iff, SetLike.coe_subset_coe]
  calc supLatSectionWayBelowIdeal M Λ a u ≤ I
      ↔ ∀ (b : C) (f : b ⟶ a),
          idealMap (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))
            (lam_u.val f) ≤ I := hspan
    _ ↔ ∀ (b : C) (f : b ⟶ a), lam_u.val f ≤ it.val f := by
        refine forall_congr' fun b ↦ forall_congr' fun f ↦ ?_
        exact idealMap_le_iff_of_gc (g := (M.sigmaSupHom f : _ →o _))
          (f := ((M.presheaf.map f.op).hom : M.presheaf.obj (op a) →o M.presheaf.obj (op b)))
          (M.gc f)
    _ ↔ lam_u ≤ it := ZCarrier.le_iff.symm
    _ ↔ u ≤ ((internalSupLatIdealSup M).natTrans.app (op a)).hom it := hΛ a u it
    _ ↔ u ≤ idealSup I := by rw [hsup_it]

/-- Sectionwise continuous-lattice witness for any internally continuous suplattice. -/
theorem isContinuousPreorder_section_supLat (M : InternalSupLat C)
    (hM : IsInternalContinuousSupLat M) (a : C) :
    Order.IsContinuousPreorder (M.presheaf.obj (op a)) := by
  obtain ⟨Λ, hΛ⟩ := hM
  refine isContinuousPreorder_iff_exists_gc_idealSup.mpr
    ⟨⟨supLatSectionWayBelowIdeal M Λ a, fun u v huv ↦ by
        refine idealSpan_mono (Set.iUnion_mono fun b ↦ Set.iUnion_mono fun f ↦ ?_)
        exact SetLike.coe_subset_coe.mpr
          (idealMap_mono (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))
            (((Λ.app (op a)).hom.monotone huv) f))⟩,
      gc_supLatSectionWayBelowIdeal_idealSup M hΛ a⟩

private theorem supLat_map_wayBelow_of_isContinuous {M : InternalSupLat C}
    {Λ : M.presheaf ⋙ forgetSupLatToPartOrd ⟶
      (internalSupLatIdlObj M).presheaf ⋙ forgetSupLatToPartOrd}
    (hΛ : ∀ a : C,
      GaloisConnection (Λ.app (op a)).hom ((internalSupLatIdealSup M).natTrans.app (op a)).hom)
    {b a : C} (g : b ⟶ a) {w u : M.presheaf.obj (op a)} (hw : Order.WayBelow w u) :
    Order.WayBelow ((M.presheaf.map g.op).hom w) ((M.presheaf.map g.op).hom u) := by
  have hw' : w ∈ supLatSectionWayBelowIdeal M Λ a u := by
    have heq := eq_wayBelowIdeal_of_gc_idealSup (gc_supLatSectionWayBelowIdeal_idealSup M hΛ a) u
    rwa [heq, mem_wayBelowIdeal_iff]
  change (M.presheaf.map g.op).hom w ∈ wayBelowIdeal ((M.presheaf.map g.op).hom u)
  rw [← eq_wayBelowIdeal_of_gc_idealSup (gc_supLatSectionWayBelowIdeal_idealSup M hΛ b)
    ((M.presheaf.map g.op).hom u)]
  let gSup : SupBotHom (M.presheaf.obj (op a)) (M.presheaf.obj (op b)) :=
    { toFun := (M.presheaf.map g.op).hom
      map_sup' := map_sup _
      map_bot' := map_bot _ }
  have himg : idealMap (gSup : M.presheaf.obj (op a) →o M.presheaf.obj (op b))
      (supLatSectionWayBelowIdeal M Λ a u) ≤
      supLatSectionWayBelowIdeal M Λ b ((M.presheaf.map g.op).hom u) := by
    change idealMap (gSup : M.presheaf.obj (op a) →o M.presheaf.obj (op b))
        (idealSpan (⋃ (c : C) (f : c ⟶ a),
          ((idealMap (M.sigmaSupHom f : M.presheaf.obj (op c) →o M.presheaf.obj (op a))
            (((Λ.app (op a)).hom u : ZCarrier _ a).val f) :
            Order.Ideal (M.presheaf.obj (op a))) : Set (M.presheaf.obj (op a))))) ≤ _
    rw [idealMap_eq_idealSpan_image, idealSpan_le_iff, Set.image_subset_iff]
    change idealSpan (⋃ (c : C) (f : c ⟶ a), _) ≤
      idealComap gSup (supLatSectionWayBelowIdeal M Λ b ((M.presheaf.map g.op).hom u))
    rw [idealSpan_le_iff, Set.iUnion_subset_iff]
    intro c
    rw [Set.iUnion_subset_iff]
    intro f
    change idealMap (M.sigmaSupHom f : M.presheaf.obj (op c) →o M.presheaf.obj (op a))
        (((Λ.app (op a)).hom u : ZCarrier _ a).val f) ≤ _
    rw [← gc_idealMap_idealComap gSup]
    have hcomp_eq : idealMap (gSup : M.presheaf.obj (op a) →o M.presheaf.obj (op b))
        (idealMap (M.sigmaSupHom f : M.presheaf.obj (op c) →o M.presheaf.obj (op a))
          (((Λ.app (op a)).hom u : ZCarrier _ a).val f)) =
        idealMap ((gSup : M.presheaf.obj (op a) →o M.presheaf.obj (op b)).comp
          (M.sigmaSupHom f : M.presheaf.obj (op c) →o M.presheaf.obj (op a)))
          (((Λ.app (op a)).hom u : ZCarrier _ a).val f) :=
      (idealMap_comp (gSup : M.presheaf.obj (op a) →o M.presheaf.obj (op b))
        (M.sigmaSupHom f : M.presheaf.obj (op c) →o M.presheaf.obj (op a))
        (((Λ.app (op a)).hom u : ZCarrier _ a).val f)).symm
    rw [hcomp_eq]
    let d : C := weakPullback f g
    let k : d ⟶ c := weakPullback.fst f g
    let h : d ⟶ b := weakPullback.snd f g
    have hbc_map :
        ((gSup : M.presheaf.obj (op a) →o M.presheaf.obj (op b)).comp
          (M.sigmaSupHom f : _ →o _)) =
        ((M.sigmaSupHom h : _ →o _).comp
          ((M.presheaf.map k.op).hom : M.presheaf.obj (op c) →o M.presheaf.obj (op d))) := by
      ext x
      exact M.beckChevalley (isWeakPullbackSq_weakPullback f g) x
    rw [hbc_map]
    have hcomp_eq2 : idealMap
        ((M.sigmaSupHom h : M.presheaf.obj (op d) →o M.presheaf.obj (op b)).comp
          ((M.presheaf.map k.op).hom : M.presheaf.obj (op c) →o M.presheaf.obj (op d)))
        (((Λ.app (op a)).hom u : ZCarrier _ a).val f) =
        idealMap (M.sigmaSupHom h : M.presheaf.obj (op d) →o M.presheaf.obj (op b))
          (idealMap
            ((M.presheaf.map k.op).hom : M.presheaf.obj (op c) →o M.presheaf.obj (op d))
            (((Λ.app (op a)).hom u : ZCarrier _ a).val f)) :=
      idealMap_comp (M.sigmaSupHom h : M.presheaf.obj (op d) →o M.presheaf.obj (op b))
        ((M.presheaf.map k.op).hom : M.presheaf.obj (op c) →o M.presheaf.obj (op d))
        (((Λ.app (op a)).hom u : ZCarrier _ a).val f)
    rw [hcomp_eq2]
    have hlax : idealMap
        ((M.presheaf.map k.op).hom : M.presheaf.obj (op c) →o M.presheaf.obj (op d))
        (((Λ.app (op a)).hom u : ZCarrier _ a).val f) ≤
        (((Λ.app (op a)).hom u : ZCarrier _ a).val (k ≫ f)) :=
      (((Λ.app (op a)).hom u : ZCarrier _ a).lax_compat f k)
    have hcond : k ≫ f = h ≫ g := weakPullback.condition
    have hnat := ConcreteCategory.congr_hom (C := PartOrd.{u}) (Λ.naturality g.op) u
    have hnat_val :
        (((Λ.app (op b)).hom ((M.presheaf.map g.op).hom u) : ZCarrier _ b).val h) =
        (((Λ.app (op a)).hom u : ZCarrier _ a).val (h ≫ g)) := by
      have h' :
          (((Λ.app (op b)).hom ((M.presheaf.map g.op).hom u) : ZCarrier _ b).val h) =
          (zRestrict _ g ((Λ.app (op a)).hom u : ZCarrier _ a)).val h :=
        congrArg (fun z : ZCarrier _ b ↦ z.val h) hnat
      exact h'
    have hcompat : idealMap
        ((M.presheaf.map k.op).hom : M.presheaf.obj (op c) →o M.presheaf.obj (op d))
        (((Λ.app (op a)).hom u : ZCarrier _ a).val f) ≤
        (((Λ.app (op b)).hom ((M.presheaf.map g.op).hom u) : ZCarrier _ b).val h) := by
      refine hlax.trans ?_; rw [hcond, hnat_val]; exact le_rfl
    refine (idealMap_mono (M.sigmaSupHom h : M.presheaf.obj (op d) →o M.presheaf.obj (op b))
      hcompat).trans ?_
    intro z hz
    exact subset_idealSpan _ (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨h, hz⟩⟩)
  exact himg ⟨w, hw', le_rfl⟩

private theorem supLat_hom_wayBelow_of_preserves {M N : InternalSupLat C}
    {ΛM : M.presheaf ⋙ forgetSupLatToPartOrd ⟶
      (internalSupLatIdlObj M).presheaf ⋙ forgetSupLatToPartOrd}
    {ΛN : N.presheaf ⋙ forgetSupLatToPartOrd ⟶
      (internalSupLatIdlObj N).presheaf ⋙ forgetSupLatToPartOrd}
    (hΛM : ∀ a : C,
      GaloisConnection (ΛM.app (op a)).hom ((internalSupLatIdealSup M).natTrans.app (op a)).hom)
    (hΛN : ∀ a : C,
      GaloisConnection (ΛN.app (op a)).hom ((internalSupLatIdealSup N).natTrans.app (op a)).hom)
    {φ : M ⟶ N} (hφ : PreservesInternalSupLatWayBelow φ) (a : C)
    {w u : M.presheaf.obj (op a)} (hw : Order.WayBelow w u) :
    Order.WayBelow ((φ.natTrans.app (op a)).hom w) ((φ.natTrans.app (op a)).hom u) := by
  have hw' : w ∈ supLatSectionWayBelowIdeal M ΛM a u := by
    have heq := eq_wayBelowIdeal_of_gc_idealSup (gc_supLatSectionWayBelowIdeal_idealSup M hΛM a) u
    rwa [heq, mem_wayBelowIdeal_iff]
  change (φ.natTrans.app (op a)).hom w ∈ wayBelowIdeal ((φ.natTrans.app (op a)).hom u)
  rw [← eq_wayBelowIdeal_of_gc_idealSup (gc_supLatSectionWayBelowIdeal_idealSup N hΛN a)
    ((φ.natTrans.app (op a)).hom u)]
  let φSup : SupBotHom (M.presheaf.obj (op a)) (N.presheaf.obj (op a)) :=
    { toFun := (φ.natTrans.app (op a)).hom
      map_sup' := map_sup _
      map_bot' := map_bot _ }
  have himg : idealMap (φSup : M.presheaf.obj (op a) →o N.presheaf.obj (op a))
      (supLatSectionWayBelowIdeal M ΛM a u) ≤
      supLatSectionWayBelowIdeal N ΛN a ((φ.natTrans.app (op a)).hom u) := by
    change idealMap (φSup : M.presheaf.obj (op a) →o N.presheaf.obj (op a))
        (idealSpan (⋃ (b : C) (f : b ⟶ a),
          ((idealMap (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))
            (((ΛM.app (op a)).hom u : ZCarrier _ a).val f) :
            Order.Ideal (M.presheaf.obj (op a))) : Set (M.presheaf.obj (op a))))) ≤ _
    rw [idealMap_eq_idealSpan_image, idealSpan_le_iff, Set.image_subset_iff]
    change idealSpan (⋃ (b : C) (f : b ⟶ a), _) ≤
      idealComap φSup (supLatSectionWayBelowIdeal N ΛN a ((φ.natTrans.app (op a)).hom u))
    rw [idealSpan_le_iff, Set.iUnion_subset_iff]
    intro b
    rw [Set.iUnion_subset_iff]
    intro f
    change idealMap (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))
        (((ΛM.app (op a)).hom u : ZCarrier _ a).val f) ≤ _
    rw [← gc_idealMap_idealComap φSup]
    have hcomp_eq : idealMap (φSup : M.presheaf.obj (op a) →o N.presheaf.obj (op a))
        (idealMap (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))
          (((ΛM.app (op a)).hom u : ZCarrier _ a).val f)) =
        idealMap ((φSup : M.presheaf.obj (op a) →o N.presheaf.obj (op a)).comp
          (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a)))
          (((ΛM.app (op a)).hom u : ZCarrier _ a).val f) :=
      (idealMap_comp (φSup : M.presheaf.obj (op a) →o N.presheaf.obj (op a))
        (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))
        (((ΛM.app (op a)).hom u : ZCarrier _ a).val f)).symm
    rw [hcomp_eq]
    have hsig_eq :
        ((φSup : M.presheaf.obj (op a) →o N.presheaf.obj (op a)).comp
          (M.sigmaSupHom f : M.presheaf.obj (op b) →o M.presheaf.obj (op a))) =
        ((N.sigmaSupHom f : N.presheaf.obj (op b) →o N.presheaf.obj (op a)).comp
          ((φ.natTrans.app (op b)).hom : M.presheaf.obj (op b) →o N.presheaf.obj (op b))) := by
      ext x; exact φ.map_sigma f x
    rw [hsig_eq]
    have hcomp_eq2 : idealMap
        ((N.sigmaSupHom f : N.presheaf.obj (op b) →o N.presheaf.obj (op a)).comp
          ((φ.natTrans.app (op b)).hom : M.presheaf.obj (op b) →o N.presheaf.obj (op b)))
        (((ΛM.app (op a)).hom u : ZCarrier _ a).val f) =
        idealMap (N.sigmaSupHom f : N.presheaf.obj (op b) →o N.presheaf.obj (op a))
          (idealMap
            ((φ.natTrans.app (op b)).hom : M.presheaf.obj (op b) →o N.presheaf.obj (op b))
            (((ΛM.app (op a)).hom u : ZCarrier _ a).val f)) :=
      idealMap_comp (N.sigmaSupHom f : N.presheaf.obj (op b) →o N.presheaf.obj (op a))
        ((φ.natTrans.app (op b)).hom : M.presheaf.obj (op b) →o N.presheaf.obj (op b))
        (((ΛM.app (op a)).hom u : ZCarrier _ a).val f)
    rw [hcomp_eq2]
    have hlax : idealMap
        ((φ.natTrans.app (op b)).hom : M.presheaf.obj (op b) →o N.presheaf.obj (op b))
        (((ΛM.app (op a)).hom u : ZCarrier _ a).val f) ≤
        (((ΛN.app (op a)).hom ((φ.natTrans.app (op a)).hom u) : ZCarrier _ a).val f) :=
      (hφ ΛM ΛN hΛM hΛN a u) f
    refine (idealMap_mono (N.sigmaSupHom f : N.presheaf.obj (op b) →o N.presheaf.obj (op a))
      hlax).trans ?_
    intro z hz
    exact subset_idealSpan _ (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨f, hz⟩⟩)
  exact himg ⟨w, hw', le_rfl⟩

/-- Forgetful functor `InternalContLatCat C ⥤ (Cᵒᵖ ⥤ ContLatCat.{u})` sending an internally
continuous suplattice to its presheaf of continuous lattice sections (`ContLat_≪[Cᵒᵖ, Set] →
[Cᵒᵖ, ContLat_≪]`). -/
def forgetInternalContLat : InternalContLatCat C ⥤ (Cᵒᵖ ⥤ ContLatCat.{u}) where
  obj M :=
    { obj := fun a ↦
        let _ : Order.IsContinuousPreorder (M.obj.presheaf.obj a) :=
          isContinuousPreorder_section_supLat M.obj M.isContinuous a.unop
        ⟨M.obj.presheaf.obj a⟩
      map := fun {a' b'} r' ↦
        let _ : Order.IsContinuousPreorder (M.obj.presheaf.obj a') :=
          isContinuousPreorder_section_supLat M.obj M.isContinuous a'.unop
        let _ : Order.IsContinuousPreorder (M.obj.presheaf.obj b') :=
          isContinuousPreorder_section_supLat M.obj M.isContinuous b'.unop
        { hom := (M.obj.presheaf.map r').hom
          map_wayBelow := fun _ _ hw ↦ by
            obtain ⟨Λ, hΛ⟩ := M.isContinuous
            exact supLat_map_wayBelow_of_isContinuous hΛ r'.unop hw }
      map_id a := ContLatCat.Hom.ext (by
        ext x; change (M.obj.presheaf.map (𝟙 a)).hom x = x; rw [M.obj.presheaf.map_id]; rfl)
      map_comp f g := ContLatCat.Hom.ext (by
        ext x; change (M.obj.presheaf.map (f ≫ g)).hom x = _; rw [M.obj.presheaf.map_comp]; rfl) }
  map {M N} φ :=
    { app := fun a ↦
        let _ : Order.IsContinuousPreorder (M.obj.presheaf.obj a) :=
          isContinuousPreorder_section_supLat M.obj M.isContinuous a.unop
        let _ : Order.IsContinuousPreorder (N.obj.presheaf.obj a) :=
          isContinuousPreorder_section_supLat N.obj N.isContinuous a.unop
        { hom := (φ.hom.natTrans.app a).hom
          map_wayBelow := fun _ _ hw ↦ by
            obtain ⟨ΛM, hΛM⟩ := M.isContinuous
            obtain ⟨ΛN, hΛN⟩ := N.isContinuous
            exact supLat_hom_wayBelow_of_preserves hΛM hΛN φ.preserves_wayBelow a.unop hw }
      naturality := fun {a' b'} r' ↦ ContLatCat.Hom.ext <| sSupHom.ext fun x ↦
        DFunLike.congr_fun
          (congrArg FormalTopology.SupLat.Hom.hom (φ.hom.natTrans.naturality r'))
          (x : M.obj.presheaf.obj a') }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Category `LCFrm_≪` of locally compact frames and way-below preserving frame homomorphisms. -/
structure LCFrmCat : Type (u + 1) where
  /-- The underlying frame. -/
  carrier : Type u
  [frame : Order.Frame carrier]
  [continuous : Order.IsContinuousPreorder carrier]

attribute [instance] LCFrmCat.frame LCFrmCat.continuous

/-- Morphism in `LCFrm_≪`: a `FrameHom` preserving `Order.WayBelow`. -/
@[ext] structure LCFrmCat.Hom (A B : LCFrmCat.{u}) : Type u where
  /-- The underlying `FrameHom`. -/
  hom : FrameHom A.carrier B.carrier
  /-- Preservation of `Order.WayBelow`. -/
  map_wayBelow : ∀ ⦃x y : A.carrier⦄, Order.WayBelow x y → Order.WayBelow (hom x) (hom y)

instance LCFrmCat.instCategory : Category.{u} LCFrmCat.{u} where
  Hom := LCFrmCat.Hom
  id A := { hom := FrameHom.id A.carrier, map_wayBelow := fun _ _ h ↦ h }
  comp f g :=
    { hom := g.hom.comp f.hom
      map_wayBelow := fun _ _ h ↦ g.map_wayBelow (f.map_wayBelow h) }

end

/-- Category `LCFrm_≪[Cᵒᵖ, Set]` of internally locally compact frames and internal way-below
preserving frame morphisms. -/
structure InternalLCFrmCat (C : Type u) [SmallCategory C] [HasWeakPullbacks C] : Type (u + 1) where
  /-- The underlying internal frame. -/
  obj : InternalFrm C
  /-- Proof that `obj` is internally locally compact. -/
  isLocallyCompact : IsInternalLocallyCompactFrame obj

section
variable {C : Type u} [SmallCategory C] [HasWeakPullbacks C]

/-- Morphisms in `InternalLCFrmCat C`. -/
@[ext] structure InternalLCFrmCat.Hom (L M : InternalLCFrmCat C) : Type u where
  /-- The underlying morphism of internal frames. -/
  hom : L.obj ⟶ M.obj
  /-- Preservation of the internal way-below relation. -/
  preserves_wayBelow : PreservesInternalWayBelow hom

instance InternalLCFrmCat.instCategory :
    Category.{u} (InternalLCFrmCat C) where
  Hom := InternalLCFrmCat.Hom
  id L := { hom := 𝟙 L.obj, preserves_wayBelow := preservesInternalWayBelow_id L.obj }
  comp {_ N _} f g :=
    { hom := f.hom ≫ g.hom
      preserves_wayBelow := f.preserves_wayBelow.comp g.preserves_wayBelow N.isLocallyCompact }

/-- Forgetful functor `U : InternalLCFrmCat C ⥤ (Cᵒᵖ ⥤ LCFrmCat.{u})` realizing `LCFrm_≪[Cᵒᵖ,
Set] → [Cᵒᵖ, LCFrm_≪]` from Propositions 3.1, 3.2, and 3.4. -/
def forgetInternalLCFrm : InternalLCFrmCat C ⥤ (Cᵒᵖ ⥤ LCFrmCat.{u}) where
  obj L :=
    { obj := fun a ↦
        let _ : Order.IsContinuousPreorder (L.obj.presheaf.obj a) :=
          isLocallyCompactFrame_section L.obj L.isLocallyCompact a.unop
        ⟨L.obj.presheaf.obj a⟩
      map := fun {a' b'} r' ↦
        let _ : Order.IsContinuousPreorder (L.obj.presheaf.obj a') :=
          isLocallyCompactFrame_section L.obj L.isLocallyCompact a'.unop
        let _ : Order.IsContinuousPreorder (L.obj.presheaf.obj b') :=
          isLocallyCompactFrame_section L.obj L.isLocallyCompact b'.unop
        { hom := (L.obj.presheaf.map r').hom
          map_wayBelow := fun _ _ hw ↦
            map_wayBelow_of_isInternalLocallyCompactFrame L.obj L.isLocallyCompact r'.unop hw }
      map_id a := LCFrmCat.Hom.ext (by
        ext x; change (L.obj.presheaf.map (𝟙 a)).hom x = x; rw [L.obj.presheaf.map_id]; rfl)
      map_comp f g := LCFrmCat.Hom.ext (by
        ext x; change (L.obj.presheaf.map (f ≫ g)).hom x = _; rw [L.obj.presheaf.map_comp]; rfl) }
  map {L M} φ :=
    { app := fun a ↦
        let _ : Order.IsContinuousPreorder (L.obj.presheaf.obj a) :=
          isLocallyCompactFrame_section L.obj L.isLocallyCompact a.unop
        let _ : Order.IsContinuousPreorder (M.obj.presheaf.obj a) :=
          isLocallyCompactFrame_section M.obj M.isLocallyCompact a.unop
        { hom := (φ.hom.natTrans.app a).hom
          map_wayBelow := fun _ _ hw ↦
            map_wayBelow_of_preservesInternalWayBelow L.isLocallyCompact M.isLocallyCompact
              φ.preserves_wayBelow a.unop hw }
      naturality := fun {a' b'} r' ↦ LCFrmCat.Hom.ext <| FrameHom.ext fun x ↦
        ConcreteCategory.congr_hom (C := Frm.{u}) (φ.hom.natTrans.naturality r') x }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

omit [HasWeakPullbacks C] in
private theorem groupoid_const_ideal_le {G : Type u} [Groupoid.{u} G] {F : Type u}
    [CompleteLattice F] [Order.IsContinuousPreorder F] {a b₀ : G} (f : b₀ ⟶ a)
    {I : ZCarrier ((Functor.const Gᵒᵖ).obj (FormalTopology.SupLat.of F) ⋙
      forgetSupLatToSemilatSup ⋙ idlSupLatFunctor) a} {u : F}
    (h : u ≤ ⨆ (b : G) (g : b ⟶ a), idealSup (L := F) (I.val g : Order.Ideal F)) :
    wayBelowIdeal u ≤ (I.val f : Order.Ideal F) := by
  have hgc_F := isContinuousPreorder_iff_gc_wayBelowIdeal.mp
    (inferInstance : Order.IsContinuousPreorder F)
  let If : Order.Ideal F := I.val f
  refine (hgc_F u If).mpr <| h.trans <| iSup_le fun b ↦ iSup_le fun g ↦ ?_
  let Ig : Order.Ideal F := I.val g
  let I1 : Order.Ideal F := I.val (𝟙 a)
  have hcomp : idealMap (OrderHom.id : F →o F) Ig ≤ I.val (Groupoid.inv g ≫ g) :=
    I.lax_compat g (Groupoid.inv g)
  have hg1 : Groupoid.inv g ≫ g = 𝟙 a := Groupoid.inv_comp g
  rw [hg1, idealMap_id] at hcomp
  have hcomp2 : idealMap (OrderHom.id : F →o F) I1 ≤ I.val (f ≫ 𝟙 a) :=
    I.lax_compat (𝟙 a) f
  rw [Category.comp_id f, idealMap_id] at hcomp2
  exact OrderHomClass.mono (idealSup (L := F)) ((hcomp : Ig ≤ I1).trans (hcomp2 : I1 ≤ If))

omit [HasWeakPullbacks C] in
/-- Over a groupoid `G`, the constant presheaf at any locally compact frame `F` yields a genuine
nontrivial inhabitant `constLCFrmInternal G F : InternalLCFrmCat G`. -/
def constLCFrmInternal (G : Type u) [Groupoid.{u} G] (F : Type u) [Order.Frame F]
    [Order.IsContinuousPreorder F] :
    @InternalLCFrmCat G _ (hasWeakPullbacks_of_groupoid G) :=
  let _ : HasWeakPullbacks G := hasWeakPullbacks_of_groupoid G
  let L : InternalFrm G := groupoidInternalFrm ((Functor.const Gᵒᵖ).obj (Frm.of F))
  { obj := L
    isLocallyCompact := by
      let lam : L.presheaf ⋙ forgetFrmToPartOrd ⟶
          (internalFrmIdlObj L).presheaf ⋙ forgetFrmToPartOrd :=
        { app := fun a' ↦ PartOrd.ofHom
            { toFun := fun (u : F) ↦
                ({ val := fun _ _ ↦ (wayBelowIdeal u : Order.Ideal F)
                   lax_compat := fun {_ _} _ _ ↦ le_of_eq (idealMap_id (wayBelowIdeal u)) } :
                  ZCarrier ((internalFrmForgetToBddDistLat G).obj L ⋙ idlFrmFunctor ⋙
                    forgetFrmToSupLat) a'.unop)
              monotone' := fun _ _ h _ _ ↦ wayBelowIdeal_mono h }
          naturality := fun {_ _} _ ↦ PartOrd.ext fun (_ : F) ↦ ZCarrier.ext fun _ _ ↦ rfl }
      refine ⟨lam, fun a (u : F)
          (I : ZCarrier ((internalFrmForgetToBddDistLat G).obj L ⋙ idlFrmFunctor ⋙
            forgetFrmToSupLat) a) ↦ ⟨fun h ↦ ?_, fun h b₀ f ↦ ?_⟩⟩
      · have hgc_F := isContinuousPreorder_iff_gc_wayBelowIdeal.mp
          (inferInstance : Order.IsContinuousPreorder F)
        let Iid : Order.Ideal F := I.val (𝟙 a)
        have h1 : idealSup (L := F) (wayBelowIdeal u) ≤ (idealSup (L := F) Iid : F) :=
          OrderHomClass.mono (idealSup (L := F)) (h (𝟙 a) : wayBelowIdeal u ≤ Iid)
        have htop : (idealSup (L := F) Iid : F) ≤
            ((internalIdealSup L).natTrans.app (op a)).hom I := by
          rw [internalIdealSup_app_apply]
          have hσid : L.sigma (𝟙 a) (idealSup (L := F) Iid) = idealSup (L := F) Iid :=
            L.sigma_id (a := a) (idealSup (L := F) Iid)
          exact hσid ▸ le_iSup_of_le a (le_iSup
            (fun f : a ⟶ a ↦ L.sigma f (idealSup (I.val f : Order.Ideal F))) (𝟙 a))
        exact (hgc_F.le_u_l u).trans (h1.trans htop)
      · have hsup_I : ((internalIdealSup L).natTrans.app (op a)).hom I =
            ⨆ (b : G) (g : b ⟶ a), idealSup (L := F) (I.val g : Order.Ideal F) := by
          rw [internalIdealSup_app_apply]
          refine iSup_congr fun b ↦ iSup_congr fun g ↦ rfl
        exact groupoid_const_ideal_le f (h.trans hsup_I.le) }

omit [HasWeakPullbacks C] in
/-- Over a groupoid `G`, the constant presheaf at any continuous lattice `F` yields a genuine
inhabitant `constContLatInternal G F : InternalContLatCat G`. -/
def constContLatInternal (G : Type u) [Groupoid.{u} G] (F : Type u) [CompleteLattice F]
    [Order.IsContinuousPreorder F] :
    @InternalContLatCat G _ (hasWeakPullbacks_of_groupoid G) :=
  let _ : HasWeakPullbacks G := hasWeakPullbacks_of_groupoid G
  let M : InternalSupLat G :=
    { presheaf := (Functor.const Gᵒᵖ).obj (FormalTopology.SupLat.of F)
      sigma := fun _ _ _ x ↦ x
      gc := fun _ _ _ _ _ ↦ Iff.rfl
      beckChevalley := fun _ _ _ _ _ _ _ _ _ (u : F) ↦ rfl }
  { obj := M
    isContinuous := by
      let lam : M.presheaf ⋙ forgetSupLatToPartOrd ⟶
          (internalSupLatIdlObj M).presheaf ⋙ forgetSupLatToPartOrd :=
        { app := fun a' ↦ PartOrd.ofHom
            { toFun := fun (u : F) ↦
                ({ val := fun _ _ ↦ (wayBelowIdeal u : Order.Ideal F)
                   lax_compat := fun {_ _} _ _ ↦ le_of_eq (idealMap_id (wayBelowIdeal u)) } :
                  ZCarrier ((internalSupLatForgetToSemilatSup G).obj M ⋙ idlSupLatFunctor) a'.unop)
              monotone' := fun _ _ h _ _ ↦ wayBelowIdeal_mono h }
          naturality := fun {_ _} _ ↦ PartOrd.ext fun (_ : F) ↦ ZCarrier.ext fun _ _ ↦ rfl }
      refine ⟨lam, fun a (u : F)
          (I : ZCarrier ((internalSupLatForgetToSemilatSup G).obj M ⋙ idlSupLatFunctor) a) ↦
            ⟨fun h ↦ ?_, fun h b₀ f ↦ ?_⟩⟩
      · have hgc_F := isContinuousPreorder_iff_gc_wayBelowIdeal.mp
          (inferInstance : Order.IsContinuousPreorder F)
        let Iid : Order.Ideal F := I.val (𝟙 a)
        have h1 : idealSup (L := F) (wayBelowIdeal u) ≤ (idealSup (L := F) Iid : F) :=
          OrderHomClass.mono (idealSup (L := F)) (h (𝟙 a) : wayBelowIdeal u ≤ Iid)
        have htop : (idealSup (L := F) Iid : F) ≤
            ((internalSupLatIdealSup M).natTrans.app (op a)).hom I := by
          rw [internalSupLatIdealSup_app_apply]
          have hσid : M.sigma (𝟙 a) (idealSup (L := F) Iid) = idealSup (L := F) Iid :=
            M.sigma_id (a := a) (idealSup (L := F) Iid)
          exact hσid ▸ le_iSup_of_le a (le_iSup
            (fun f : a ⟶ a ↦ M.sigma f (idealSup (I.val f : Order.Ideal F))) (𝟙 a))
        exact (hgc_F.le_u_l u).trans (h1.trans htop)
      · have hsup_I : ((internalSupLatIdealSup M).natTrans.app (op a)).hom I =
            ⨆ (b : G) (g : b ⟶ a), idealSup (L := F) (I.val g : Order.Ideal F) :=
          internalSupLatIdealSup_app_apply M a I
        exact groupoid_const_ideal_le f (h.trans hsup_I.le) }
end
end InternalCategories
end Papers.arxiv_2606_21273
