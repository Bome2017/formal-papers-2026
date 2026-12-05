module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hoefnagel, N. Martins-Ferreira, M.
   Sobral, "On the zero-classes of monoid semi-congruences", arXiv:2602.14015,
   https://arxiv.org/abs/2602.14015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2602_14015.Subcategories

/-!
# Categorical Equivalences for `𝒞_{(4,0)}`, `𝒞_{(5,0)}`, and `𝒟`

This module formalizes the categorical equivalences and positive-cone functor analysis from
Section 4 of *On the zero-classes of monoid semi-congruences* (`arXiv:2602.14015`):

- `PreorderedMonoidCat`, `PreorderedGroupCat`, and `GroupConCat`.
- `equivC40PreorderedGroupCat`: `𝒞_{(4,0)} ≌ PreorderedGroupCat` (`main.tex:256–260, 335`).
- `propC50_iff_normalSubgroup` and `equivC50GroupConCat`: `𝒞_{(5,0)} ≌ GroupConCat`
  (`main.tex:335`).
- `posConeFunctor` and `not_isEquivalence_posConeFunctor`: the positive-cone functor
  `PreorderedMonoidCat ⥤ 𝒟` fails to be an equivalence (`main.tex:344`).

## Source correspondence

- `main.tex`, Remark 1 (lines 256–260) and Section 4
  (lines 335–345).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_14015

open CategoryTheory

universe u

section PreorderedAndCongruenceCategories

/-- Category of preordered monoids `(A, ≤)` where `≤` is an internal preorder
(`MulLeftMono A`, `MulRightMono A`) and morphisms are monotone monoid homomorphisms (`→*o`). -/
structure PreorderedMonoidCat : Type (u + 1) where
  /-- Underlying type of the preordered monoid. -/
  carrier : Type u
  /-- Monoid structure on `carrier`. -/
  [monoid : Monoid carrier]
  /-- Preorder structure on `carrier`. -/
  [preorder : Preorder carrier]
  /-- Left monotonicity of multiplication. -/
  [mulLeftMono : MulLeftMono carrier]
  /-- Right monotonicity of multiplication. -/
  [mulRightMono : MulRightMono carrier]

namespace PreorderedMonoidCat

instance : CoeSort PreorderedMonoidCat.{u} (Type u) := ⟨PreorderedMonoidCat.carrier⟩

instance (X : PreorderedMonoidCat.{u}) : Monoid X := X.monoid
instance (X : PreorderedMonoidCat.{u}) : Preorder X := X.preorder
instance (X : PreorderedMonoidCat.{u}) : MulLeftMono X := X.mulLeftMono
instance (X : PreorderedMonoidCat.{u}) : MulRightMono X := X.mulRightMono

instance : Category.{u} PreorderedMonoidCat.{u} where
  Hom X Y := X →*o Y
  id X := OrderMonoidHom.id X
  comp f g := g.comp f
  id_comp f := OrderMonoidHom.comp_id f
  comp_id f := OrderMonoidHom.id_comp f
  assoc f g h := (OrderMonoidHom.comp_assoc h g f).symm

end PreorderedMonoidCat

/-- Category of preordered groups `(G, ≤)` (`Group G`, `Preorder G`, `MulLeftMono G`,
`MulRightMono G`) with monotone group homomorphisms (`→*o`). -/
structure PreorderedGroupCat : Type (u + 1) where
  /-- Underlying type of the preordered group. -/
  carrier : Type u
  /-- Group structure on `carrier`. -/
  [group : Group carrier]
  /-- Preorder structure on `carrier`. -/
  [preorder : Preorder carrier]
  /-- Left monotonicity of multiplication. -/
  [mulLeftMono : MulLeftMono carrier]
  /-- Right monotonicity of multiplication. -/
  [mulRightMono : MulRightMono carrier]

namespace PreorderedGroupCat

instance : CoeSort PreorderedGroupCat.{u} (Type u) := ⟨PreorderedGroupCat.carrier⟩

instance (G : PreorderedGroupCat.{u}) : Group G := G.group
instance (G : PreorderedGroupCat.{u}) : Preorder G := G.preorder
instance (G : PreorderedGroupCat.{u}) : MulLeftMono G := G.mulLeftMono
instance (G : PreorderedGroupCat.{u}) : MulRightMono G := G.mulRightMono

instance : Category.{u} PreorderedGroupCat.{u} where
  Hom X Y := X →*o Y
  id X := OrderMonoidHom.id X
  comp f g := g.comp f
  id_comp f := OrderMonoidHom.comp_id f
  comp_id f := OrderMonoidHom.id_comp f
  assoc f g h := (OrderMonoidHom.comp_assoc h g f).symm

end PreorderedGroupCat

/-- Category of groups equipped with a congruence `(G, E)` (`Group G`, `E : Con G`). -/
structure GroupConCat : Type (u + 1) where
  /-- Underlying type of the group. -/
  carrier : Type u
  /-- Group structure on `carrier`. -/
  [group : Group carrier]
  /-- Congruence relation on `carrier`. -/
  con : Con carrier

namespace GroupConCat

instance : CoeSort GroupConCat.{u} (Type u) := ⟨GroupConCat.carrier⟩

instance (X : GroupConCat.{u}) : Group X := X.group

/-- Morphisms between groups with congruences: group homomorphisms preserving the congruence. -/
@[ext]
structure Hom (X Y : GroupConCat.{u}) : Type u where
  /-- Underlying monoid/group homomorphism. -/
  hom : X →* Y
  /-- Preservation of the congruence relation. -/
  maps_rel' : ∀ ⦃a b : X⦄, X.con a b → Y.con (hom a) (hom b)

instance : Category.{u} GroupConCat.{u} where
  Hom := Hom
  id X := ⟨MonoidHom.id X, fun _ _ h ↦ h⟩
  comp f g := ⟨g.hom.comp f.hom, fun _ _ h ↦ g.maps_rel' (f.maps_rel' h)⟩
  id_comp f := by ext; rfl
  comp_id f := by ext; rfl
  assoc f g h := by ext; rfl

end GroupConCat

/-- Concrete non-degenerate preordered group `(Multiplicative ℤ, ≤)` (corresponding to
`(Multiplicative ℤ, nonnegIntSubmonoid)` in `𝒞_{(4,0)}`). -/
def preordIntGroup : PreorderedGroupCat.{0} :=
  { carrier := Multiplicative ℤ
    group := inferInstance
    preorder := inferInstance
    mulLeftMono := inferInstance
    mulRightMono := inferInstance }

/-- Concrete non-degenerate group with congruence `(Equiv.Perm (Fin 3), ⊤)`. -/
def groupConS3 : GroupConCat.{0} :=
  { carrier := Equiv.Perm (Fin 3)
    group := inferInstance
    con := ⊤ }

end PreorderedAndCongruenceCategories

section EquivalenceC40

@[instance_reducible]
private noncomputable def groupOfIsMonoidGroup (A : Type u) [inst : Monoid A]
    (hG : IsMonoidGroup A) : Group A :=
  { inst with
    inv := fun a ↦ Classical.choose ((isMonoidGroup_iff A).mp hG a)
    inv_mul_cancel := fun a ↦ (Classical.choose_spec ((isMonoidGroup_iff A).mp hG a)).2 }

private lemma propC40_isMonoidGroup (P : propC40.{u}.FullSubcategory) :
    IsMonoidGroup P.obj.obj :=
  (propC4_apply P.obj).mp ((propC40_apply P.obj).mp P.property).1

private lemma propC40_propC0 (P : propC40.{u}.FullSubcategory) :
    (P.obj.sub : Set P.obj.obj) = zeroClass (mRel (P.obj.sub : Set P.obj.obj)) :=
  (propC0_apply P.obj).mp ((propC40_apply P.obj).mp P.property).2

private lemma monoidHom_map_inv_group {A B : Type*} [Group A] [Group B]
    (f : A →* B) (a : A) : f a⁻¹ = (f a)⁻¹ :=
  map_inv f a

private noncomputable def toPreorderedGroupObj (P : propC40.{u}.FullSubcategory) :
    PreorderedGroupCat.{u} :=
  let instG : Group P.obj.obj := groupOfIsMonoidGroup P.obj.obj (propC40_isMonoidGroup P)
  let hR : ConditionR P.obj.sub :=
    (zeroClass_mRel_eq_iff_conditionR P.obj.sub).mp (propC40_propC0 P)
  let hPre := (groupDivPreorder_isInternalPreorder (G := P.obj.obj) P.obj.sub hR).1
  let pre : Preorder P.obj.obj :=
    { le := fun a b ↦ b * (@Inv.inv _ instG.toInv a) ∈ P.obj.sub
      le_refl := hPre.refl
      le_trans := fun _ _ _ hab hbc ↦ hPre.trans hab hbc }
  let hL : @MulLeftMono P.obj.obj _ pre.toLE :=
    @CovariantClass.mk P.obj.obj P.obj.obj (· * ·) pre.le
      fun a _ _ hbc ↦ hPre.mul (hPre.refl a) hbc
  let hR' : @MulRightMono P.obj.obj _ pre.toLE :=
    @CovariantClass.mk P.obj.obj P.obj.obj (Function.swap (· * ·)) pre.le
      fun a _ _ hbc ↦ hPre.mul hbc (hPre.refl a)
  { carrier := P.obj.obj
    group := instG
    preorder := pre
    mulLeftMono := hL
    mulRightMono := hR' }

private def fromPreorderedGroupObj (G : PreorderedGroupCat.{u}) :
    propC40.{u}.FullSubcategory :=
  let M : Submonoid G.carrier :=
    { carrier := {u : G.carrier | (1 : G.carrier) ≤ u}
      one_mem' := le_refl 1
      mul_mem' := fun {u v} hu hv ↦ by
        change (1 : G.carrier) ≤ u * v
        simpa only [one_mul] using mul_le_mul' hu hv }
  have hG : IsMonoidGroup G.carrier :=
    (isMonoidGroup_iff G.carrier).mpr fun a ↦ ⟨a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩
  have hR : ConditionR M := conditionR_iff.mpr fun x y u hu hxy ↦ by
    have h1 : (1 : G.carrier) * y ≤ u * y := mul_le_mul' hu (le_refl y)
    have h2 : x * (1 * y) ≤ x * (u * y) := mul_le_mul' (le_refl x) h1
    rw [one_mul, hxy, ← mul_assoc] at h2
    exact h2
  have hProp : propC40 (SubmonoidPair.of G.carrier M) :=
    (propC40_apply _).mpr
      ⟨(propC4_apply _).mpr hG,
        (propC0_apply _).mpr ((zeroClass_mRel_eq_iff_conditionR M).mpr hR)⟩
  ⟨SubmonoidPair.of G.carrier M, hProp⟩

private lemma mem_from_toPreorderedGroupObj (P : propC40.{u}.FullSubcategory) (u : P.obj.obj) :
    u ∈ (fromPreorderedGroupObj (toPreorderedGroupObj P)).obj.sub ↔ u ∈ P.obj.sub := by
  dsimp only [fromPreorderedGroupObj, toPreorderedGroupObj]
  let instG := groupOfIsMonoidGroup P.obj.obj (propC40_isMonoidGroup P)
  change u * (@Inv.inv _ instG.toInv (1 : P.obj.obj)) ∈ P.obj.sub ↔ u ∈ P.obj.sub
  have h1 : @Inv.inv _ instG.toInv (1 : P.obj.obj) = 1 := by
    let _ := instG
    exact inv_one
  rw [h1, mul_one]

private noncomputable def unitIsoC40 (P : propC40.{u}.FullSubcategory) :
    P ≅ fromPreorderedGroupObj (toPreorderedGroupObj P) :=
  let f : P.obj ⟶ (fromPreorderedGroupObj (toPreorderedGroupObj P)).obj :=
    { hom := 𝟙 P.obj.obj
      maps_sub' := fun u hu ↦ (mem_from_toPreorderedGroupObj P u).mpr hu }
  let g : (fromPreorderedGroupObj (toPreorderedGroupObj P)).obj ⟶ P.obj :=
    { hom := 𝟙 P.obj.obj
      maps_sub' := fun u hu ↦ (mem_from_toPreorderedGroupObj P u).mp hu }
  propC40.isoMk
    { hom := f
      inv := g
      hom_inv_id := SubmonoidPair.Hom.ext (MonCat.ext fun _ ↦ rfl)
      inv_hom_id := SubmonoidPair.Hom.ext (MonCat.ext fun _ ↦ rfl) }

private lemma to_fromPreorderedGroup_le (G : PreorderedGroupCat.{u}) (a b : G.carrier) :
    (toPreorderedGroupObj (fromPreorderedGroupObj G)).preorder.le a b ↔ a ≤ b := by
  dsimp only [toPreorderedGroupObj, fromPreorderedGroupObj]
  let instG := groupOfIsMonoidGroup G.carrier
    ((isMonoidGroup_iff G.carrier).mpr fun x ↦ ⟨x⁻¹, mul_inv_cancel x, inv_mul_cancel x⟩)
  change (1 : G.carrier) ≤ b * (@Inv.inv _ instG.toInv a) ↔ a ≤ b
  have hinv : @Inv.inv _ instG.toInv a = a⁻¹ := by
    let _ := instG
    exact eq_inv_of_mul_eq_one_right (mul_inv_cancel a)
  rw [hinv]
  constructor
  · intro h1
    simpa only [one_mul, inv_mul_cancel_right] using mul_le_mul' h1 (le_refl a)
  · intro hab
    simpa only [mul_inv_cancel] using mul_le_mul' hab (le_refl a⁻¹)

/-- **Section 4 (`main.tex:335`)**: `𝒞_{(4,0)}` is equivalent to the category `PreorderedGroupCat`
of preordered groups. -/
noncomputable def equivC40PreorderedGroupCat :
    propC40.{u}.FullSubcategory ≌ PreorderedGroupCat.{u} where
  functor :=
    { obj := toPreorderedGroupObj
      map := fun {P Q} f ↦
        let φ : P.obj.obj →* Q.obj.obj := f.hom.hom.hom
        { toFun := φ
          map_one' := φ.map_one
          map_mul' := φ.map_mul
          monotone' := fun a b hab ↦ by
            dsimp only [toPreorderedGroupObj] at a b hab ⊢
            let instP : Group P.obj.obj :=
              groupOfIsMonoidGroup P.obj.obj (propC40_isMonoidGroup P)
            let instQ : Group Q.obj.obj :=
              groupOfIsMonoidGroup Q.obj.obj (propC40_isMonoidGroup Q)
            have hmem : b * (@Inv.inv _ instP.toInv a) ∈ P.obj.sub := hab
            have hf : φ (b * (@Inv.inv _ instP.toInv a)) ∈ Q.obj.sub := f.hom.maps_sub hmem
            change φ b * (@Inv.inv _ instQ.toInv (φ a)) ∈ Q.obj.sub
            rwa [← @monoidHom_map_inv_group P.obj.obj Q.obj.obj instP instQ φ a, ← map_mul] } }
  inverse :=
    { obj := fromPreorderedGroupObj
      map := fun {G H} f ↦
        let f' : G →*o H := f
        ObjectProperty.homMk
          { hom := MonCat.ofHom f'.toMonoidHom
            maps_sub' := fun u hu ↦ by
              have hu' : (1 : G.carrier) ≤ u := hu
              have hmono := f'.monotone' hu'
              change (1 : H.carrier) ≤ f' u
              rwa [← f'.map_one] } }
  unitIso := NatIso.ofComponents unitIsoC40 (fun _ ↦
    InducedCategory.hom_ext (SubmonoidPair.Hom.ext (MonCat.ext fun _ ↦ rfl)))
  counitIso := NatIso.ofComponents (fun G ↦
    { hom := OrderMonoidHom.mk (MonoidHom.id G.carrier) fun a b hab ↦ by
        dsimp only [Functor.comp_obj, Functor.id_obj] at a b hab
        exact (to_fromPreorderedGroup_le G a b).mp hab
      inv := OrderMonoidHom.mk (MonoidHom.id G.carrier) fun a b hab ↦ by
        dsimp only [Functor.comp_obj, Functor.id_obj]
        exact (to_fromPreorderedGroup_le G a b).mpr hab
      hom_inv_id := OrderMonoidHom.ext fun _ ↦ rfl
      inv_hom_id := OrderMonoidHom.ext fun _ ↦ rfl }) (fun _ ↦
    OrderMonoidHom.ext fun _ ↦ rfl)
  functor_unitIso_comp P := OrderMonoidHom.ext fun _ ↦ rfl

end EquivalenceC40

section EquivalenceC50

private lemma propC50_isMonoidGroup (P : propC50.{u}.FullSubcategory) :
    IsMonoidGroup P.obj.obj :=
  ((propC5_apply P.obj).mp ((propC50_apply P.obj).mp P.property).1).1

private lemma propC50_isSubmonoidGroup (P : propC50.{u}.FullSubcategory) :
    IsSubmonoidGroup P.obj.sub :=
  ((propC5_apply P.obj).mp ((propC50_apply P.obj).mp P.property).1).2

private lemma propC50_propC0 (P : propC50.{u}.FullSubcategory) :
    (P.obj.sub : Set P.obj.obj) = zeroClass (mRel (P.obj.sub : Set P.obj.obj)) :=
  (propC0_apply P.obj).mp ((propC50_apply P.obj).mp P.property).2

/-- Characterization of objects in `𝒞_{(5,0)}` on a group `G`: `(G, H) ∈ 𝒞_{(5,0)}` iff `H` is
a normal subgroup. -/
theorem propC50_iff_normalSubgroup {G : Type u} [Group G] (H : Subgroup G) :
    propC50 (SubmonoidPair.of G H.toSubmonoid) ↔ H.Normal := by
  rw [propC50_apply, propC5_apply, propC0_apply, zeroClass_mRel_eq_iff_conditionR,
    conditionR_subgroup_iff_normal]
  refine ⟨fun ⟨_, hN⟩ ↦ hN, fun hN ↦ ⟨⟨?_, ?_⟩, hN⟩⟩
  · exact (isMonoidGroup_iff G).mpr fun a ↦ ⟨a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩
  · exact isSubmonoidGroup_iff.mpr fun u hu ↦
      ⟨u⁻¹, H.inv_mem hu, mul_inv_cancel u, inv_mul_cancel u⟩

private noncomputable def toGroupConObj (P : propC50.{u}.FullSubcategory) : GroupConCat.{u} :=
  let instG : Group P.obj.obj := groupOfIsMonoidGroup P.obj.obj (propC50_isMonoidGroup P)
  let H : Subgroup P.obj.obj :=
    { P.obj.sub with
      inv_mem' := fun {u} hu ↦ by
        obtain ⟨v, _, huv, _⟩ := (isSubmonoidGroup_iff.mp (propC50_isSubmonoidGroup P)) u hu
        have hinv : @Inv.inv _ instG.toInv u = v := by
          let _ := instG
          exact inv_eq_of_mul_eq_one_right huv
        rwa [hinv] }
  let _ : H.Normal := (conditionR_subgroup_iff_normal H).mp
    ((zeroClass_mRel_eq_iff_conditionR H.toSubmonoid).mp (propC50_propC0 P))
  let hEq := (cosetRel_isInternalEquivalence_iff_normal H).mpr inferInstance
  { carrier := P.obj.obj
    group := instG
    con := hEq.toCon }

private def fromGroupConObj (C : GroupConCat.{u}) : propC50.{u}.FullSubcategory :=
  let M : Submonoid C.carrier :=
    { carrier := {u : C.carrier | C.con 1 u}
      one_mem' := C.con.refl 1
      mul_mem' := fun {a b} ha hb ↦ by
        have h := C.con.mul ha hb
        rwa [one_mul] at h }
  have hG : IsMonoidGroup C.carrier :=
    (isMonoidGroup_iff C.carrier).mpr fun a ↦ ⟨a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩
  have hSG : IsSubmonoidGroup M := isSubmonoidGroup_iff.mpr fun u hu ↦ by
    refine ⟨u⁻¹, ?_, mul_inv_cancel u, inv_mul_cancel u⟩
    have hu' : C.con 1 u := hu
    have h := C.con.mul (C.con.symm hu') (C.con.refl u⁻¹)
    rwa [mul_inv_cancel, one_mul] at h
  have hR : ConditionR M := conditionR_iff.mpr fun x y u hu hxy ↦ by
    have hu' : C.con 1 u := hu
    have hstep := C.con.mul (C.con.mul (C.con.refl x) hu') (C.con.refl y)
    rwa [mul_one, hxy] at hstep
  have hProp : propC50 (SubmonoidPair.of C.carrier M) :=
    (propC50_apply _).mpr
      ⟨(propC5_apply _).mpr ⟨hG, hSG⟩,
        (propC0_apply _).mpr ((zeroClass_mRel_eq_iff_conditionR M).mpr hR)⟩
  ⟨SubmonoidPair.of C.carrier M, hProp⟩

private lemma toGroupConObj_con_iff (P : propC50.{u}.FullSubcategory) (a b : P.obj.obj) :
    (toGroupConObj P).con a b ↔
      a * (@Inv.inv _ (groupOfIsMonoidGroup P.obj.obj (propC50_isMonoidGroup P)).toInv b) ∈
        P.obj.sub := by
  dsimp only [toGroupConObj]
  exact IsInternalEquivalence.toCon_apply _ a b

private lemma mem_from_toGroupConObj (P : propC50.{u}.FullSubcategory) (u : P.obj.obj) :
    u ∈ (fromGroupConObj (toGroupConObj P)).obj.sub ↔ u ∈ P.obj.sub := by
  dsimp only [fromGroupConObj, toGroupConObj]
  let instG := groupOfIsMonoidGroup P.obj.obj (propC50_isMonoidGroup P)
  have hcon := IsInternalEquivalence.toCon_apply
    ((cosetRel_isInternalEquivalence_iff_normal
      ({ P.obj.sub with
          inv_mem' := fun {w} hw ↦ by
            obtain ⟨v, _, huv, _⟩ := (isSubmonoidGroup_iff.mp (propC50_isSubmonoidGroup P)) w hw
            have hinv : @Inv.inv _ instG.toInv w = v := by
              let _ := instG
              exact inv_eq_of_mul_eq_one_right huv
            rwa [hinv] } : Subgroup P.obj.obj)).mpr
      ((conditionR_subgroup_iff_normal _).mp
        ((zeroClass_mRel_eq_iff_conditionR P.obj.sub).mp (propC50_propC0 P)))) 1 u
  change _ ↔ u ∈ P.obj.sub
  change _ ↔ (1 * (@Inv.inv _ instG.toInv u)) ∈ P.obj.sub at hcon
  rw [one_mul] at hcon
  refine hcon.trans ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨v, _, huv', _⟩ :=
      (isSubmonoidGroup_iff.mp (propC50_isSubmonoidGroup P)) (@Inv.inv _ instG.toInv u) hu
    have hu_eq : u = v := by
      let _ := instG
      have h1 : u⁻¹⁻¹ = v := inv_eq_of_mul_eq_one_right huv'
      simpa only [inv_inv] using h1
    rwa [hu_eq]
  · obtain ⟨v, _, huv, _⟩ := (isSubmonoidGroup_iff.mp (propC50_isSubmonoidGroup P)) u hu
    have hinv : @Inv.inv _ instG.toInv u = v := by
      let _ := instG
      exact inv_eq_of_mul_eq_one_right huv
    rwa [hinv]

private noncomputable def unitIsoC50 (P : propC50.{u}.FullSubcategory) :
    P ≅ fromGroupConObj (toGroupConObj P) :=
  let f : P.obj ⟶ (fromGroupConObj (toGroupConObj P)).obj :=
    { hom := 𝟙 P.obj.obj
      maps_sub' := fun u hu ↦ (mem_from_toGroupConObj P u).mpr hu }
  let g : (fromGroupConObj (toGroupConObj P)).obj ⟶ P.obj :=
    { hom := 𝟙 P.obj.obj
      maps_sub' := fun u hu ↦ (mem_from_toGroupConObj P u).mp hu }
  propC50.isoMk
    { hom := f
      inv := g
      hom_inv_id := SubmonoidPair.Hom.ext (MonCat.ext fun _ ↦ rfl)
      inv_hom_id := SubmonoidPair.Hom.ext (MonCat.ext fun _ ↦ rfl) }

private lemma to_fromGroupCon_iff (C : GroupConCat.{u}) (a b : C.carrier) :
    (toGroupConObj (fromGroupConObj C)).con a b ↔ C.con a b := by
  have hcon := toGroupConObj_con_iff (fromGroupConObj C) a b
  let instG := groupOfIsMonoidGroup C.carrier
    (propC50_isMonoidGroup (fromGroupConObj C))
  change (toGroupConObj (fromGroupConObj C)).con a b ↔
    C.con 1 (a * (@Inv.inv _ instG.toInv b)) at hcon
  rw [hcon]
  have hinv : @Inv.inv _ instG.toInv b = b⁻¹ := by
    let _ := instG
    exact eq_inv_of_mul_eq_one_right (mul_inv_cancel b)
  rw [hinv]
  constructor
  · intro hab
    have h := C.con.symm (C.con.mul hab (C.con.refl b))
    simpa only [one_mul, inv_mul_cancel_right] using h
  · intro hab
    have h := C.con.symm (C.con.mul hab (C.con.refl b⁻¹))
    simpa only [mul_inv_cancel] using h

/-- **Section 4 (`main.tex:335`)**: `𝒞_{(5,0)}` is equivalent to `GroupConCat`, the category of
groups equipped with a congruence relation. -/
noncomputable def equivC50GroupConCat :
    propC50.{u}.FullSubcategory ≌ GroupConCat.{u} where
  functor :=
    { obj := toGroupConObj
      map := fun {P Q} f ↦
        let φ : P.obj.obj →* Q.obj.obj := f.hom.hom.hom
        { hom := φ
          maps_rel' := fun a b hab ↦ by
            dsimp only [toGroupConObj] at a b hab ⊢
            let instP : Group P.obj.obj :=
              groupOfIsMonoidGroup P.obj.obj (propC50_isMonoidGroup P)
            let instQ : Group Q.obj.obj :=
              groupOfIsMonoidGroup Q.obj.obj (propC50_isMonoidGroup Q)
            have hab' : a * (@Inv.inv _ instP.toInv b) ∈ P.obj.sub :=
              (toGroupConObj_con_iff P a b).mp hab
            have hf := f.hom.maps_sub hab'
            refine (toGroupConObj_con_iff Q (φ a) (φ b)).mpr ?_
            change φ a * (@Inv.inv _ instQ.toInv (φ b)) ∈ Q.obj.sub
            rwa [← @monoidHom_map_inv_group P.obj.obj Q.obj.obj instP instQ φ b, ← map_mul] } }
  inverse :=
    { obj := fromGroupConObj
      map := fun {C D} f ↦
        let f' : GroupConCat.Hom C D := f
        ObjectProperty.homMk
          { hom := MonCat.ofHom f'.hom
            maps_sub' := fun u hu ↦ by
              have hu' : C.con 1 u := hu
              have hd := f'.maps_rel' hu'
              change D.con 1 (f'.hom u)
              rwa [← f'.hom.map_one] } }
  unitIso := NatIso.ofComponents unitIsoC50 (fun _ ↦
    InducedCategory.hom_ext (SubmonoidPair.Hom.ext (MonCat.ext fun _ ↦ rfl)))
  counitIso := NatIso.ofComponents (fun C ↦
    { hom :=
        { hom := MonoidHom.id C.carrier
          maps_rel' := fun a b hab ↦ by
            dsimp only [Functor.comp_obj, Functor.id_obj] at a b hab ⊢
            exact (to_fromGroupCon_iff C a b).mp hab }
      inv :=
        { hom := MonoidHom.id C.carrier
          maps_rel' := fun a b hab ↦ by
            dsimp only [Functor.comp_obj, Functor.id_obj] at a b hab ⊢
            exact (to_fromGroupCon_iff C a b).mpr hab }
      hom_inv_id := GroupConCat.Hom.ext (MonoidHom.ext fun _ ↦ rfl)
      inv_hom_id := GroupConCat.Hom.ext (MonoidHom.ext fun _ ↦ rfl) }) (fun _ ↦
    GroupConCat.Hom.ext (MonoidHom.ext fun _ ↦ rfl))
  functor_unitIso_comp P := GroupConCat.Hom.ext (MonoidHom.ext fun _ ↦ rfl)

end EquivalenceC50

section PosConeFunctor

/-- The positive-cone functor from `PreorderedMonoidCat` to `propD.FullSubcategory`, sending a
preordered monoid `(A, ≤)` to `(A, {u | 1 ≤ u})`. -/
def posConeFunctor : PreorderedMonoidCat.{u} ⥤ propD.{u}.FullSubcategory where
  obj X :=
    let M : Submonoid X.carrier :=
      { carrier := {u : X.carrier | (1 : X.carrier) ≤ u}
        one_mem' := le_refl 1
        mul_mem' := fun {a b} ha hb ↦ by
          change (1 : X.carrier) ≤ a * b
          simpa only [one_mul] using mul_le_mul' ha hb }
    have hPre : IsInternalPreorder (fun a b : X.carrier ↦ a ≤ b) :=
      (isInternalPreorder_iff_exists_preorder_mono _).mpr
        ⟨X.preorder, X.mulLeftMono, X.mulRightMono, fun _ _ ↦ Iff.rfl⟩
    have hCone : IsPositiveCone M :=
      IsPositiveCone.mk _ hPre (by ext u; simp only [SetLike.mem_coe, mem_zeroClass_iff]; rfl)
    ⟨SubmonoidPair.of X.carrier M, (propD_apply _).mpr hCone⟩
  map {X Y} f :=
    let f' : X →*o Y := f
    ObjectProperty.homMk
      { hom := MonCat.ofHom f'.toMonoidHom
        maps_sub' := fun u hu ↦ by
          have hu' : (1 : X.carrier) ≤ u := hu
          change (1 : Y.carrier) ≤ f' u
          rw [← f'.map_one]
          exact f'.monotone' hu' }

/-- The discrete preordered monoid `(Multiplicative ℕ, =)`. -/
def preordNatEq : PreorderedMonoidCat.{0} :=
  { carrier := Multiplicative ℕ
    monoid := inferInstance
    preorder :=
      { le := Eq
        lt := fun a b ↦ a = b ∧ ¬ b = a
        le_refl := fun _ ↦ rfl
        le_trans := fun _ _ _ ↦ Eq.trans
        lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
    mulLeftMono := ⟨fun _ _ _ h ↦ by change _ = _ at h; subst h; rfl⟩
    mulRightMono := ⟨fun _ _ _ h ↦ by change _ = _ at h; subst h; rfl⟩ }

/-- A preordered monoid on `Multiplicative ℕ` strictly finer than equality off `1`, yet having the
same trivial positive cone `{1}`. -/
def preordNatPos : PreorderedMonoidCat.{0} :=
  { carrier := Multiplicative ℕ
    monoid := inferInstance
    preorder :=
      { le := fun a b ↦ a = b ∨ (1 ≤ Multiplicative.toAdd a ∧ 1 ≤ Multiplicative.toAdd b)
        lt := fun a b ↦
          (a = b ∨ (1 ≤ Multiplicative.toAdd a ∧ 1 ≤ Multiplicative.toAdd b)) ∧
            ¬ (b = a ∨ (1 ≤ Multiplicative.toAdd b ∧ 1 ≤ Multiplicative.toAdd a))
        le_refl := fun _ ↦ Or.inl rfl
        le_trans := fun _ _ _ h₁ h₂ ↦ by
          rcases h₁ with rfl | ⟨ha, hb⟩
          · exact h₂
          · rcases h₂ with rfl | ⟨_, hc⟩
            · exact Or.inr ⟨ha, hb⟩
            · exact Or.inr ⟨ha, hc⟩
        lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
    mulLeftMono := ⟨fun a _ _ h ↦ by
      rcases h with rfl | ⟨hb, hc⟩
      · exact Or.inl rfl
      · right
        simp only [toAdd_mul]
        omega⟩
    mulRightMono := ⟨fun a _ _ h ↦ by
      rcases h with rfl | ⟨hb, hc⟩
      · exact Or.inl rfl
      · right
        simp only [toAdd_mul]
        omega⟩ }

/-- **Section 4 (`main.tex:344`)**:
`posConeFunctor : PreorderedMonoidCat.{0} ⥤ propD.FullSubcategory` is NOT an equivalence of
categories (two non-isomorphic preordered monoids on `Multiplicative ℕ` have the same positive
cone `⊥`). -/
theorem not_isEquivalence_posConeFunctor :
    posConeFunctor.obj preordNatEq = posConeFunctor.obj preordNatPos ∧
      IsEmpty (preordNatEq ≅ preordNatPos) ∧
      ¬ Functor.IsEquivalence (posConeFunctor.{0}) := by
  have hobj : posConeFunctor.obj preordNatEq = posConeFunctor.obj preordNatPos := by
    refine ObjectProperty.FullSubcategory.ext (SubmonoidPair.ext rfl ?_)
    refine heq_of_eq (Submonoid.ext fun u ↦ ?_)
    let u0 : Multiplicative ℕ := u
    have h1 : u ∈ (posConeFunctor.obj preordNatEq).obj.sub ↔ (1 : Multiplicative ℕ) = u0 :=
      Iff.rfl
    have h2 : u ∈ (posConeFunctor.obj preordNatPos).obj.sub ↔
        (1 : Multiplicative ℕ) = u0 ∨ (1 ≤ Multiplicative.toAdd (1 : Multiplicative ℕ) ∧
          1 ≤ Multiplicative.toAdd u0) := Iff.rfl
    refine h1.trans (Iff.trans ?_ h2.symm)
    simp only [toAdd_one]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨h0, _⟩ ↦ absurd h0 (by decide)⟩
  have hNoIso : IsEmpty (preordNatEq ≅ preordNatPos) := ⟨fun e ↦ by
    let homF : preordNatEq →*o preordNatPos := e.hom
    let invF : preordNatPos →*o preordNatEq := e.inv
    let homM : Multiplicative ℕ →* Multiplicative ℕ :=
      { toFun := homF
        map_one' := homF.map_one
        map_mul' := homF.map_mul }
    let invM : Multiplicative ℕ →* Multiplicative ℕ :=
      { toFun := invF
        map_one' := invF.map_one
        map_mul' := invF.map_mul }
    have hcomp_id : homF.comp invF = OrderMonoidHom.id _ := e.inv_hom_id
    have hsurj : Function.Surjective homM := fun y ↦
      ⟨invM y, DFunLike.congr_fun hcomp_id y⟩
    obtain ⟨k, hk⟩ := hsurj (Multiplicative.ofAdd (1 : ℕ))
    have hk_eq : k = (Multiplicative.ofAdd (1 : ℕ)) ^ Multiplicative.toAdd k := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_pow, toAdd_ofAdd, smul_eq_mul, mul_one]
    have hpow : homM ((Multiplicative.ofAdd (1 : ℕ)) ^ Multiplicative.toAdd k) =
        Multiplicative.ofAdd (1 : ℕ) := by
      rw [← hk_eq]
      exact hk
    rw [map_pow] at hpow
    have hm := congrArg Multiplicative.toAdd hpow
    rw [toAdd_pow, smul_eq_mul, toAdd_ofAdd] at hm
    have he1 : homM (Multiplicative.ofAdd (1 : ℕ)) = Multiplicative.ofAdd (1 : ℕ) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd]
      cases h1 : Multiplicative.toAdd k with
      | zero =>
        rw [h1, Nat.zero_mul] at hm
        exact absurd hm (by decide)
      | succ a =>
        cases h2 : Multiplicative.toAdd (homM (Multiplicative.ofAdd (1 : ℕ))) with
        | zero =>
          rw [h2, Nat.mul_zero] at hm
          exact absurd hm (by decide)
        | succ b =>
          rw [h1, h2] at hm
          cases b with
          | zero => rfl
          | succ c =>
            rw [Nat.mul_succ, Nat.mul_succ] at hm
            omega
    have hid : ∀ n : Multiplicative ℕ, homM n = n := fun n ↦ by
      have hn : n = (Multiplicative.ofAdd (1 : ℕ)) ^ Multiplicative.toAdd n := by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_pow, toAdd_ofAdd, smul_eq_mul, mul_one]
      rw [hn, map_pow, he1]
    have hcomp_id' : invF.comp homF = OrderMonoidHom.id _ := e.hom_inv_id
    have hinv_id : ∀ n : Multiplicative ℕ, invM n = n := fun n ↦ by
      have h := DFunLike.congr_fun hcomp_id' n
      change invM (homM n) = n at h
      rwa [hid n] at h
    have hle : preordNatPos.preorder.le
        (Multiplicative.ofAdd (1 : ℕ)) (Multiplicative.ofAdd (2 : ℕ)) := by
      right
      change 1 ≤ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℕ)) ∧
        1 ≤ Multiplicative.toAdd (Multiplicative.ofAdd (2 : ℕ))
      simp only [toAdd_ofAdd]
      omega
    have hbad := invF.monotone' hle
    change invM (Multiplicative.ofAdd (1 : ℕ)) = invM (Multiplicative.ofAdd (2 : ℕ)) at hbad
    rw [hinv_id, hinv_id] at hbad
    have h12 := congrArg Multiplicative.toAdd hbad
    simp only [toAdd_ofAdd] at h12
    omega⟩
  refine ⟨hobj, hNoIso, fun hEq ↦ ?_⟩
  have _ : posConeFunctor.Full := hEq.full
  have _ : posConeFunctor.Faithful := hEq.faithful
  exact hNoIso.false (posConeFunctor.preimageIso (eqToIso hobj))

end PosConeFunctor

end Papers.arxiv_2602_14015
