module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.ProjectiveCover
import PaperLib.RingTheory.KrullSchmidt.FiniteLocal
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.RingTheory.Artinian.Module
import TauCeti.RingTheory.KrullSchmidt.Cancellation

/-!
# Additive Module Span and Krull–Schmidt Theory

Categorical and module-theoretic foundation for the additive span `AddSpan M_fam` (`⟨M_i⟩_{i : ι}`)
of a family of finite `R`-modules:
1. `AddSpan M_fam`: full additive subcategory `⟨M_i⟩_{i : ι} ⊆ R-Mod` of finite direct sums
   `⨁_i M_i^{b_i}`, equipped with `SmallCategory`, `Preadditive`, `HasZeroObject`,
   `HasFiniteBiproducts`, coordinate inclusions/projections, and `basicGen` decomposition of `𝟙 X`.
2. `exists_indecFamily_iso` and `isKrullSchmidt_addSpan`: Krull–Schmidt decomposition of any finite
   `R`-module into pairwise non-isomorphic indecomposables, local endomorphism rings
   `End (singleObj M_fam i)`, `TauCeti.IsKrullSchmidt` on `AddSpan M_fam` and `(AddSpan M_fam)ᵒᵖ`,
   multiplicity characterization `IsDirectSummand X M ↔ X.mult ≤ M.mult`, Krull–Schmidt
   cancellation, and transitivity of `Aut M` on split monomorphisms.

## Source correspondence
* `arXiv:2603.26368v1`, Sections 1–3 (`𝒞 = ⟨M₁, ..., Mₙ⟩`, direct summands, Krull–Schmidt
  cancellation, and transitivity of `Aut_R(M)` on split monomorphisms).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject

universe w u

/-! ### 1. The additive span category `AddSpan M_fam` -/

section AddSpanBasic

/-- Objects of the additive span `⟨M_i⟩_{i : ι}` of `M_fam : ι → ModuleCat R`, represented by
universe-lifted multiplicity tuples `ULift.{u} (ι → ℕ)` so hom-sets and objects share a universe. -/
structure AddSpan {R : Type u} [Ring R] {ι : Type w} (_M_fam : ι → ModuleCat.{u} R) :
    Type (max w u) where
  /-- Construct an object from a universe-lifted multiplicity tuple. -/
  ofULift ::
  /-- The universe-lifted multiplicity tuple `ι → ℕ`. -/
  multLift : ULift.{u} (ι → ℕ)

variable {R : Type u} [Ring R] {ι : Type w} (M_fam : ι → ModuleCat.{u} R)

/-- Construct an object of `AddSpan M_fam` from a multiplicity tuple `b : ι → ℕ`. -/
abbrev AddSpan.ofMult (b : ι → ℕ) : AddSpan M_fam := ⟨ULift.up b⟩

section ImplicitFam
variable {M_fam}
/-- The multiplicity tuple `ι → ℕ` of an object in `AddSpan M_fam`. -/
abbrev AddSpan.mult (X : AddSpan M_fam) : ι → ℕ := X.multLift.down

@[ext] theorem AddSpan.ext {X Y : AddSpan M_fam} (h : X.mult = Y.mult) : X = Y := by
  cases X with | ofULift a => cases Y with | ofULift b => cases a; cases b; cases h; rfl

theorem AddSpan.ofMult_mult (X : AddSpan M_fam) : ofMult M_fam X.mult = X := by rfl
end ImplicitFam

theorem AddSpan.mult_ofMult (b : ι → ℕ) : (ofMult M_fam b).mult = b := by rfl

/-- The underlying `R`-module `∏_{i : ι} (Fin (X.mult i) → M_fam i)` represented by `X`. -/
abbrev objMod (X : AddSpan M_fam) : ModuleCat.{max w u} R :=
  ModuleCat.of R ((i : ι) → Fin (X.mult i) → M_fam i)

/-- Small category structure on `AddSpan M_fam` with `R`-linear morphisms `objMod X ⟶ objMod Y`. -/
instance instSmallCategoryAddSpan : SmallCategory (AddSpan M_fam) where
  Hom X Y := objMod M_fam X ⟶ objMod M_fam Y
  id X := 𝟙 (objMod M_fam X)
  comp f g := f ≫ g

/-- Preadditive structure on `AddSpan M_fam` inherited from `ModuleCat R`. -/
instance instPreadditiveAddSpan : Preadditive (AddSpan M_fam) where
  homGroup X Y := inferInstanceAs (AddCommGroup (objMod M_fam X ⟶ objMod M_fam Y))
  add_comp _ _ _ _ _ _ := Preadditive.add_comp (C := ModuleCat.{max w u} R) _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := Preadditive.comp_add (C := ModuleCat.{max w u} R) _ _ _ _ _ _

section HomAPI
variable {M_fam}
/-- Underlying `R`-linear map of a morphism in `AddSpan M_fam`. -/
@[expose] def AddSpan.toLinearMap {X Y : AddSpan M_fam} (f : X ⟶ Y) :
    ((i : ι) → Fin (X.mult i) → M_fam i) →ₗ[R] ((i : ι) → Fin (Y.mult i) → M_fam i) :=
  ModuleCat.Hom.hom f

/-- Construct a morphism in `AddSpan M_fam` from an `R`-linear map on product modules. -/
@[expose] def AddSpan.ofLinearMap {X Y : AddSpan M_fam}
    (φ : ((i : ι) → Fin (X.mult i) → M_fam i) →ₗ[R] ((i : ι) → Fin (Y.mult i) → M_fam i)) :
    X ⟶ Y := ModuleCat.ofHom φ

@[ext] theorem AddSpan.hom_ext {X Y : AddSpan M_fam} {f g : X ⟶ Y}
    (h : AddSpan.toLinearMap f = AddSpan.toLinearMap g) : f = g := ModuleCat.hom_ext h
@[simp, grind =] theorem AddSpan.toLinearMap_ofLinearMap {X Y : AddSpan M_fam}
    (φ : ((i : ι) → Fin (X.mult i) → M_fam i) →ₗ[R] ((i : ι) → Fin (Y.mult i) → M_fam i)) :
    AddSpan.toLinearMap (AddSpan.ofLinearMap (X := X) (Y := Y) φ) = φ := by rfl
@[simp, grind =] theorem AddSpan.ofLinearMap_toLinearMap {X Y : AddSpan M_fam} (f : X ⟶ Y) :
    AddSpan.ofLinearMap (AddSpan.toLinearMap f) = f := by rfl
@[simp, grind =] theorem AddSpan.toLinearMap_id (X : AddSpan M_fam) :
    AddSpan.toLinearMap (𝟙 X) = LinearMap.id := by rfl
@[simp, grind =] theorem AddSpan.toLinearMap_comp {X Y Z : AddSpan M_fam} (f : X ⟶ Y)
    (g : Y ⟶ Z) : AddSpan.toLinearMap (f ≫ g) =
      (AddSpan.toLinearMap g).comp (AddSpan.toLinearMap f) := by rfl
@[simp, grind =] theorem AddSpan.toLinearMap_zero (X Y : AddSpan M_fam) :
    AddSpan.toLinearMap (0 : X ⟶ Y) = 0 := by rfl
@[simp, grind =] theorem AddSpan.toLinearMap_add {X Y : AddSpan M_fam} (f g : X ⟶ Y) :
    AddSpan.toLinearMap (f + g) = AddSpan.toLinearMap f + AddSpan.toLinearMap g := by rfl
@[simp, grind =] theorem AddSpan.toLinearMap_neg {X Y : AddSpan M_fam} (f : X ⟶ Y) :
    AddSpan.toLinearMap (-f) = -AddSpan.toLinearMap f := by rfl
@[simp, grind =] theorem AddSpan.toLinearMap_sub {X Y : AddSpan M_fam} (f g : X ⟶ Y) :
    AddSpan.toLinearMap (f - g) = AddSpan.toLinearMap f - AddSpan.toLinearMap g := by rfl
end HomAPI

/-- Canonical fully faithful additive inclusion functor `AddSpan M_fam ⥤ ModuleCat R`. -/
@[expose] def toModuleCat : AddSpan M_fam ⥤ ModuleCat.{max w u} R where
  obj X := objMod M_fam X
  map f := f

@[simp, grind =] theorem toModuleCat_obj (X : AddSpan M_fam) :
    (toModuleCat M_fam).obj X = objMod M_fam X := by rfl
@[simp, grind =] theorem toModuleCat_map_hom {X Y : AddSpan M_fam} (f : X ⟶ Y) :
    ((toModuleCat M_fam).map f).hom = AddSpan.toLinearMap f := by rfl

instance instFaithfulToModuleCat : (toModuleCat M_fam).Faithful where map_injective h := h
instance instFullToModuleCat : (toModuleCat M_fam).Full where map_surjective f := ⟨f, rfl⟩
instance instAdditiveToModuleCat : (toModuleCat M_fam).Additive where map_add := rfl

section BiproductsAndAut
variable {M_fam}
/-- Group isomorphism `Aut X ≃* (objMod M_fam X ≃ₗ[R] objMod M_fam X)`. -/
def autMulEquiv (X : AddSpan M_fam) : Aut X ≃* (objMod M_fam X ≃ₗ[R] objMod M_fam X) where
  toFun e := LinearEquiv.ofLinearMap (AddSpan.toLinearMap e.asIso.hom)
    (AddSpan.toLinearMap e.asIso.inv)
    (by rw [← AddSpan.toLinearMap_comp, e.asIso.inv_hom_id, AddSpan.toLinearMap_id])
    (by rw [← AddSpan.toLinearMap_comp, e.asIso.hom_inv_id, AddSpan.toLinearMap_id])
  invFun e := Aut.of
    { hom := AddSpan.ofLinearMap e.toLinearMap, inv := AddSpan.ofLinearMap e.symm.toLinearMap
      hom_inv_id := by apply AddSpan.hom_ext; ext x; simp
      inv_hom_id := by apply AddSpan.hom_ext; ext x; simp }
  left_inv _ := Aut.ext (Iso.ext rfl)
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =] theorem autMulEquiv_apply_toLinearMap {X : AddSpan M_fam} (e : Aut X) :
    (autMulEquiv X e).toLinearMap = AddSpan.toLinearMap e.asIso.hom := by rfl
@[simp, grind =] theorem autMulEquiv_symm_hom {X : AddSpan M_fam}
    (e : objMod M_fam X ≃ₗ[R] objMod M_fam X) :
    AddSpan.toLinearMap ((autMulEquiv X).symm e).asIso.hom = e.toLinearMap := by rfl
end BiproductsAndAut

/-- The zero object `(0, ..., 0)` of `AddSpan M_fam`. -/
def zeroObj : AddSpan M_fam := AddSpan.ofMult M_fam 0
@[simp, grind =] theorem mult_zeroObj : (zeroObj M_fam).mult = 0 := by rfl

/-- `zeroObj` is a categorical zero object in `AddSpan M_fam`. -/
theorem isZero_zeroObj : IsZero (zeroObj M_fam) := by
  rw [IsZero.iff_id_eq_zero]
  apply AddSpan.hom_ext; apply LinearMap.ext; intro _; funext _ k; exact Fin.elim0 k

instance instHasZeroObjectAddSpan : HasZeroObject (AddSpan M_fam) :=
  ⟨⟨zeroObj M_fam, isZero_zeroObj M_fam⟩⟩

section BinarySum
variable {M_fam}

/-- Explicit direct sum object `X.add Y` with multiplicity tuple `X.mult + Y.mult`. -/
abbrev AddSpan.add (X Y : AddSpan M_fam) : AddSpan M_fam := AddSpan.ofMult M_fam (X.mult + Y.mult)
theorem AddSpan.mult_add (X Y : AddSpan M_fam) : (X.add Y).mult = X.mult + Y.mult := by rfl

/-- Product-module linear equivalence `(objMod X × objMod Y) ≃ₗ[R] objMod (X.add Y)`. -/
def addSpanProdEquiv (X Y : AddSpan M_fam) :
    (objMod M_fam X × objMod M_fam Y) ≃ₗ[R] objMod M_fam (X.add Y) where
  toFun p i k := Fin.addCases (m := X.mult i) (n := Y.mult i) (p.1 i) (p.2 i) k
  map_add' _ _ := funext fun i ↦ funext fun k ↦
    Fin.addCases (m := X.mult i) (n := Y.mult i) (fun _ ↦ by simp) (fun _ ↦ by simp) k
  map_smul' _ _ := funext fun i ↦ funext fun k ↦
    Fin.addCases (m := X.mult i) (n := Y.mult i) (fun _ ↦ by simp) (fun _ ↦ by simp) k
  invFun f := (fun i k ↦ f i (Fin.castAdd (Y.mult i) k), fun i k ↦ f i (Fin.natAdd (X.mult i) k))
  left_inv _ := Prod.ext (funext fun _ ↦ funext fun _ ↦ by simp)
    (funext fun _ ↦ funext fun _ ↦ by simp)
  right_inv _ := funext fun i ↦ funext fun k ↦
    Fin.addCases (m := X.mult i) (n := Y.mult i) (fun _ ↦ by simp) (fun _ ↦ by simp) k

/-- Explicit `BinaryBicone` witnessing `X.add Y` as the binary biproduct of `X` and `Y`. -/
def AddSpan.addBinaryBicone (X Y : AddSpan M_fam) : BinaryBicone X Y where
  pt := X.add Y
  fst := AddSpan.ofLinearMap ((LinearMap.fst R _ _).comp (addSpanProdEquiv X Y).symm.toLinearMap)
  snd := AddSpan.ofLinearMap ((LinearMap.snd R _ _).comp (addSpanProdEquiv X Y).symm.toLinearMap)
  inl := AddSpan.ofLinearMap ((addSpanProdEquiv X Y).toLinearMap.comp (LinearMap.inl R _ _))
  inr := AddSpan.ofLinearMap ((addSpanProdEquiv X Y).toLinearMap.comp (LinearMap.inr R _ _))
  inl_fst := by apply AddSpan.hom_ext; ext f i k; simp [addSpanProdEquiv]
  inl_snd := by apply AddSpan.hom_ext; ext f i k; simp [addSpanProdEquiv]
  inr_fst := by apply AddSpan.hom_ext; ext f i k; simp [addSpanProdEquiv]
  inr_snd := by apply AddSpan.hom_ext; ext f i k; simp [addSpanProdEquiv]

/-- `AddSpan.addBinaryBicone X Y` is a bilimit bicone. -/
def AddSpan.isBilimitAddBinaryBicone (X Y : AddSpan M_fam) :
    (AddSpan.addBinaryBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal _ <| by
    apply AddSpan.hom_ext
    rw [AddSpan.toLinearMap_add, AddSpan.toLinearMap_comp, AddSpan.toLinearMap_comp,
      AddSpan.toLinearMap_id]
    refine DFunLike.ext _ _ fun f ↦ ?_
    change (addSpanProdEquiv X Y) (((addSpanProdEquiv X Y).symm f).1, 0) +
      (addSpanProdEquiv X Y) (0, ((addSpanProdEquiv X Y).symm f).2) = f
    rw [← map_add]; simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]
    exact (addSpanProdEquiv X Y).apply_symm_apply f
end BinarySum

instance instHasBinaryBiproductsAddSpan : HasBinaryBiproducts (AddSpan M_fam) :=
  HasBinaryBiproducts.mk fun {X Y} ↦
    ⟨⟨AddSpan.addBinaryBicone X Y, AddSpan.isBilimitAddBinaryBicone X Y⟩⟩
instance instHasFiniteBiproductsAddSpan : HasFiniteBiproducts (AddSpan M_fam) :=
  TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts

section DirectSummandAPI
variable {M_fam}
/-- Canonical isomorphism `(X ⊞ Y) ≅ X.add Y` in `AddSpan M_fam`. -/
noncomputable def biprodAddIso (X Y : AddSpan M_fam) : (X ⊞ Y) ≅ X.add Y :=
  (biprod.uniqueUpToIso X Y (AddSpan.isBilimitAddBinaryBicone X Y)).symm

/-- `X` is a direct summand of `M` in `AddSpan M_fam` if there exists a split monomorphism
`s : X ⟶ M`. -/
def IsDirectSummand (X M : AddSpan M_fam) : Prop := ∃ s : X ⟶ M, IsSplitMono s
theorem isDirectSummand_def (X M : AddSpan M_fam) :
    IsDirectSummand X M ↔ ∃ s : X ⟶ M, IsSplitMono s := by rfl
end DirectSummandAPI

/-- The single-summand object `singleObj M_fam i` representing a single copy of `M_fam i`. -/
noncomputable def singleObj (i : ι) : AddSpan M_fam := by
  classical exact AddSpan.ofMult M_fam (Pi.single i 1)
@[simp, grind =] theorem mult_singleObj_self (i : ι) : (singleObj M_fam i).mult i = 1 := by
  classical simp [singleObj, AddSpan.mult, AddSpan.ofMult]
theorem mult_singleObj_of_ne {i j : ι} (h : j ≠ i) : (singleObj M_fam i).mult j = 0 := by
  classical simp [singleObj, AddSpan.mult, AddSpan.ofMult, h]

/-- `R`-linear isomorphism between `objMod M_fam (singleObj M_fam i)` and `M_fam i`. -/
noncomputable def singleLinearEquiv (i : ι) : objMod M_fam (singleObj M_fam i) ≃ₗ[R] M_fam i where
  toFun f := f i ⟨0, by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := by
    classical exact fun x j k ↦
      if h : j = i then h ▸ x else Fin.elim0 (by simpa [mult_singleObj_of_ne M_fam h] using k)
  left_inv f := funext fun j ↦ funext fun k ↦ by
    classical
    by_cases h : j = i
    · subst h; simp only [ ↓reduceDIte]
      exact congrArg (f j) (Fin.ext (Nat.lt_one_iff.mp (by simpa using k.2)).symm)
    · exact Fin.elim0 (by simpa [mult_singleObj_of_ne M_fam h] using k)
  right_inv _ := by classical simp

@[simp, grind =] theorem singleLinearEquiv_apply (i : ι) (f : objMod M_fam (singleObj M_fam i)) :
    singleLinearEquiv M_fam i f = f i ⟨0, by simp⟩ := by rfl

/-- Additive equivalence `(singleObj M_fam i ⟶ singleObj M_fam j) ≃+ (M_fam i ⟶ M_fam j)`. -/
noncomputable def singleHomAddEquiv (i j : ι) :
    (singleObj M_fam i ⟶ singleObj M_fam j) ≃+ (M_fam i ⟶ M_fam j) where
  toFun φ := ModuleCat.ofHom <| (singleLinearEquiv M_fam j).toLinearMap.comp <|
    (AddSpan.toLinearMap φ).comp (singleLinearEquiv M_fam i).symm.toLinearMap
  invFun ψ := AddSpan.ofLinearMap <| (singleLinearEquiv M_fam j).symm.toLinearMap.comp <|
    ψ.hom.comp (singleLinearEquiv M_fam i).toLinearMap
  left_inv _ := by
    apply AddSpan.hom_ext; apply LinearMap.ext; intro _; simp [LinearMap.comp_apply]
  right_inv _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; simp [ModuleCat.ofHom]
  map_add' _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl

@[simp] theorem singleHomAddEquiv_id (i : ι) :
    singleHomAddEquiv M_fam i i (𝟙 (singleObj M_fam i)) = 𝟙 (M_fam i) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; simp [singleHomAddEquiv]
@[simp] theorem singleHomAddEquiv_comp {i j k : ι} (f : singleObj M_fam i ⟶ singleObj M_fam j)
    (g : singleObj M_fam j ⟶ singleObj M_fam k) :
    singleHomAddEquiv M_fam i k (f ≫ g) =
      singleHomAddEquiv M_fam i j f ≫ singleHomAddEquiv M_fam j k g := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro _
  simp [singleHomAddEquiv, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- Ring isomorphism `End (singleObj M_fam i) ≃+* End (M_fam i)`. -/
noncomputable def singleEndRingEquiv (i : ι) : End (singleObj M_fam i) ≃+* End (M_fam i) where
  toFun φ := End.of (singleHomAddEquiv M_fam i i φ.asHom)
  invFun ψ := End.of ((singleHomAddEquiv M_fam i i).symm ψ.asHom)
  left_inv φ := End.ext ((singleHomAddEquiv M_fam i i).left_inv φ.asHom)
  right_inv ψ := End.ext ((singleHomAddEquiv M_fam i i).right_inv ψ.asHom)
  map_mul' φ₁ φ₂ := End.ext (singleHomAddEquiv_comp M_fam φ₂.asHom φ₁.asHom)
  map_add' φ₁ φ₂ := End.ext ((singleHomAddEquiv M_fam i i).map_add φ₁.asHom φ₂.asHom)

/-- Equivalence of isomorphisms
`(singleObj M_fam i ≅ singleObj M_fam j) ≃ (M_fam i ≅ M_fam j)`. -/
noncomputable def singleObjIsoEquiv (i j : ι) :
    (singleObj M_fam i ≅ singleObj M_fam j) ≃ (M_fam i ≅ M_fam j) where
  toFun e :=
    { hom := singleHomAddEquiv M_fam i j e.hom, inv := singleHomAddEquiv M_fam j i e.inv
      hom_inv_id := by rw [← singleHomAddEquiv_comp, e.hom_inv_id, singleHomAddEquiv_id]
      inv_hom_id := by rw [← singleHomAddEquiv_comp, e.inv_hom_id, singleHomAddEquiv_id] }
  invFun e :=
    { hom := (singleHomAddEquiv M_fam i j).symm e.hom
      inv := (singleHomAddEquiv M_fam j i).symm e.inv
      hom_inv_id := (singleHomAddEquiv M_fam i i).injective (by simp)
      inv_hom_id := (singleHomAddEquiv M_fam j j).injective (by simp) }
  left_inv e := Iso.ext ((singleHomAddEquiv M_fam i j).left_inv e.hom)
  right_inv e := Iso.ext ((singleHomAddEquiv M_fam i j).right_inv e.hom)

/-- The basic generator `basicGen M_fam` with multiplicity `1` at every index `i : ι`. -/
def basicGen : AddSpan M_fam := AddSpan.ofMult M_fam (fun _ ↦ 1)
@[simp, grind =] theorem mult_basicGen (i : ι) : (basicGen M_fam).mult i = 1 := by rfl

/-- Coordinate inclusion `singleObj M_fam i ⟶ X` into the `(i, k)`-th summand of `X`. -/
noncomputable def ιCoord (X : AddSpan M_fam) (i : ι) (k : Fin (X.mult i)) :
    singleObj M_fam i ⟶ X :=
  AddSpan.ofLinearMap <| by
    classical exact
      { toFun := fun f j l ↦ if h : j = i then
          if l = h ▸ k then h ▸ singleLinearEquiv M_fam i f else 0 else 0
        map_add' := fun _ _ ↦ funext fun j ↦ funext fun l ↦ by
          simp only [Pi.add_apply]
          split_ifs with h hl
          · subst h; simp [map_add]
          · simp
          · simp
        map_smul' := fun _ _ ↦ funext fun j ↦ funext fun l ↦ by
          simp only [Pi.smul_apply, RingHom.id_apply]
          split_ifs with h hl
          · subst h; simp [map_smul]
          · simp
          · simp }

/-- Coordinate projection `X ⟶ singleObj M_fam i` from the `(i, k)`-th summand of `X`. -/
noncomputable def πCoord (X : AddSpan M_fam) (i : ι) (k : Fin (X.mult i)) :
    X ⟶ singleObj M_fam i :=
  AddSpan.ofLinearMap <| (singleLinearEquiv M_fam i).symm.toLinearMap.comp
    ({ toFun := fun f ↦ f i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      ((i : ι) → Fin (X.mult i) → M_fam i) →ₗ[R] M_fam i)

@[simp] theorem ιCoord_πCoord_same (X : AddSpan M_fam) (i : ι) (k : Fin (X.mult i)) :
    ιCoord M_fam X i k ≫ πCoord M_fam X i k = 𝟙 (singleObj M_fam i) := by
  classical apply AddSpan.hom_ext; apply LinearMap.ext; intro f
  have hval : (AddSpan.toLinearMap (ιCoord M_fam X i k) f) i k = singleLinearEquiv M_fam i f := by
    simp [ιCoord]
  simp [πCoord, hval]

theorem ιCoord_πCoord_of_ne (X : AddSpan M_fam) {i j : ι} {k : Fin (X.mult i)}
    {l : Fin (X.mult j)} (hne : (⟨i, k⟩ : Σ a : ι, Fin (X.mult a)) ≠ ⟨j, l⟩) :
    ιCoord M_fam X i k ≫ πCoord M_fam X j l = 0 := by
  classical apply AddSpan.hom_ext; apply LinearMap.ext; intro f
  have hval : (AddSpan.toLinearMap (ιCoord M_fam X i k) f) j l = 0 := by
    by_cases hji : j = i
    · subst hji; have hlk : l ≠ k := fun h ↦ hne (congrArg _ h.symm); simp [ιCoord, hlk]
    · simp [ιCoord, hji]
  simp [πCoord, hval]

/-- Inclusion of `singleObj M_fam i` into `basicGen M_fam`. -/
noncomputable def ιBasic (i : ι) : singleObj M_fam i ⟶ basicGen M_fam :=
  ιCoord M_fam (basicGen M_fam) i ⟨0, by simp⟩
/-- Projection from `basicGen M_fam` onto `singleObj M_fam i`. -/
noncomputable def πBasic (i : ι) : basicGen M_fam ⟶ singleObj M_fam i :=
  πCoord M_fam (basicGen M_fam) i ⟨0, by simp⟩
@[simp, grind =] theorem ιBasic_πBasic (i : ι) :
    ιBasic M_fam i ≫ πBasic M_fam i = 𝟙 (singleObj M_fam i) :=
  ιCoord_πCoord_same M_fam (basicGen M_fam) i ⟨0, by simp⟩

private lemma toLinearMap_sum_apply {α : Type*} (s : Finset α) {X Y : AddSpan M_fam}
    (g : α → (X ⟶ Y)) (f : (i : ι) → Fin (X.mult i) → M_fam i) (j : ι) (l : Fin (Y.mult j)) :
    AddSpan.toLinearMap (∑ a ∈ s, g a) f j l = ∑ a ∈ s, AddSpan.toLinearMap (g a) f j l := by
  classical induction s using Finset.induction_on with
  | empty => rfl | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem id_eq_sum_coord [Fintype ι] (X : AddSpan M_fam) :
    𝟙 X = ∑ i : ι, ∑ k : Fin (X.mult i), πCoord M_fam X i k ≫ ιCoord M_fam X i k := by
  classical apply AddSpan.hom_ext; apply LinearMap.ext; intro f; funext j l
  rw [AddSpan.toLinearMap_id, LinearMap.id_apply, toLinearMap_sum_apply]; symm
  rw [Finset.sum_eq_single j]
  · rw [toLinearMap_sum_apply, Finset.sum_eq_single l]
    · simp [πCoord, ιCoord]
    · intro k _ hkl; simp [πCoord, ιCoord, Ne.symm hkl]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  · intro i _ hij; rw [toLinearMap_sum_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [πCoord, ιCoord, Ne.symm hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Partition of `𝟙 B` on `basicGen M_fam` into `∑ i, πBasic M_fam i ≫ ιBasic M_fam i`. -/
theorem id_basicGen_eq_sum [Fintype ι] :
    𝟙 (basicGen M_fam) = ∑ i : ι, πBasic M_fam i ≫ ιBasic M_fam i := by
  conv_lhs => rw [id_eq_sum_coord M_fam (basicGen M_fam)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single ⟨0, by simp⟩]
  · rfl
  · intro k _ hk; exact absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa using k.2))) hk
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Partition of `𝟙 X` into morphisms factoring through `basicGen M_fam`. -/
theorem id_eq_sum_through_basicGen [Fintype ι] (X : AddSpan M_fam) :
    𝟙 X = ∑ i : ι, ∑ k : Fin (X.mult i),
      (πCoord M_fam X i k ≫ ιBasic M_fam i) ≫ (πBasic M_fam i ≫ ιCoord M_fam X i k) := by
  conv_lhs => rw [id_eq_sum_coord M_fam X]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [Category.assoc, reassoc_of% (ιBasic_πBasic M_fam i)]

/-- Explicit `Bicone` decomposing `X : AddSpan M_fam` into `singleObj M_fam s.1`. -/
noncomputable def sigmaSingleBicone (X : AddSpan M_fam) :
    Bicone (fun s : (Σ i : ι, Fin (X.mult i)) ↦ singleObj M_fam s.1) where
  pt := X
  π s := πCoord M_fam X s.1 s.2
  ι s := ιCoord M_fam X s.1 s.2
  ι_π s t := by
    split_ifs with h
    · cases h; simp
    · exact ιCoord_πCoord_of_ne M_fam X h

/-- `sigmaSingleBicone` is a bilimit bicone. -/
noncomputable def isBilimitSigmaSingleBicone [Fintype ι] (X : AddSpan M_fam) :
    (sigmaSingleBicone M_fam X).IsBilimit :=
  isBilimitOfTotal _ (by classical rw [Fintype.sum_sigma]; exact (id_eq_sum_coord M_fam X).symm)

/-- Canonical isomorphism `X ≅ ⨁_{s : Σ i, Fin (X.mult i)} singleObj M_fam s.1`. -/
noncomputable def isoSigmaSingleObj [Fintype ι] (X : AddSpan M_fam) :
    X ≅ ⨁ (fun s : (Σ i : ι, Fin (X.mult i)) ↦ singleObj M_fam s.1) :=
  biproduct.uniqueUpToIso _ (isBilimitSigmaSingleBicone M_fam X)
end AddSpanBasic

/-! ### 1b. Finiteness and Krull–Schmidt Theory on `AddSpan M_fam` -/

section AddSpanKrullSchmidt
variable {R : Type u} [Ring R]

/-- Every element of a finite monoid has a positive idempotent power `a ^ k * a ^ k = a ^ k`. -/
theorem exists_idempotent_pow {M : Type*} [Monoid M] [Finite M] (a : M) :
    ∃ k : ℕ, 1 ≤ k ∧ a ^ k * a ^ k = a ^ k := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ a ^ n)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let d := j - i; have hd : 1 ≤ d := Nat.sub_pos_of_lt hlt
  have hstep : ∀ t m : ℕ, i ≤ m → a ^ (m + d * t) = a ^ m := fun t ↦ by
    induction t with
    | zero => intro m _; simp
    | succ t ih =>
      intro m hm
      have hdecomp : m + d * (t + 1) = (i + d) + ((m - i) + d * t) := by
        rw [Nat.mul_succ]; omega
      rw [hdecomp, pow_add, show i + d = j by omega, ← heq, ← pow_add,
        show i + (m - i + d * t) = m + d * t by omega]; exact ih m hm
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨d, hd, ?_⟩
    rw [← pow_add, show d + d = d + d * 1 by omega]
    exact hstep 1 d (Nat.zero_le _)
  · refine ⟨i * d, Nat.mul_pos hi hd, ?_⟩
    rw [← pow_add, show i * d + i * d = i * d + d * i by rw [Nat.mul_comm i d]]
    exact hstep i (i * d) (Nat.le_mul_of_pos_right i hd)

private lemma isFiniteLength_of_finite_mod {M : Type*} [AddCommGroup M] [Module R M] [Finite M] :
    IsFiniteLength R M := by
  have : IsNoetherian R M := ⟨fun s ↦ ⟨s.carrier.toFinite.toFinset, by simp⟩⟩
  have : IsArtinian R M := isArtinian_of_finite
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

private lemma isLocalRing_mulOpposite {S : Type*} [Ring S] [IsLocalRing S] : IsLocalRing Sᵐᵒᵖ :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
    (IsLocalRing.isUnit_or_isUnit_one_sub_self a.unop).elim (fun h ↦ Or.inl (isUnit_op.mpr h))
      (fun h ↦ Or.inr (by simpa using isUnit_op.mpr h))

/-- **Krull–Schmidt decomposition bridge**: every finite `R`-module `M₀` is isomorphic to
`objMod N_fam a` for a finite family `N_fam : Fin k → ModuleCat R` of pairwise non-isomorphic
indecomposable finite `R`-modules with positive multiplicities `0 < a.mult i`. -/
theorem exists_indecFamily_iso (M₀ : ModuleCat.{u} R) [Finite M₀] :
    ∃ (k : ℕ) (N_fam : Fin k → ModuleCat.{u} R) (a : AddSpan N_fam),
      (∀ i, Finite (N_fam i)) ∧ (∀ i, Indecomposable (N_fam i)) ∧
      Pairwise (fun i j ↦ IsEmpty (N_fam i ≅ N_fam j)) ∧
      (∀ i, 0 < a.mult i) ∧ Nonempty (M₀ ≅ objMod N_fam a) := by
  classical
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_of_finite_mod (R := R) (M := M₀))
  obtain ⟨s, hsInd, hsInt⟩ := TauCeti.exists_isInternal_isIndecomposableModule (A := R) (M := M₀)
  let setoidS : Setoid s :=
    { r := fun x y ↦ Nonempty ((x.1 : Type u) ≃ₗ[R] (y.1 : Type u))
      iseqv := ⟨fun x ↦ ⟨LinearEquiv.refl R x.1⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
        fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩ }
  let fQ : Fintype (Quotient setoidS) := Quotient.fintype setoidS
  let k := @Fintype.card (Quotient setoidS) fQ
  let eQ : Fin k ≃ Quotient setoidS := (@Fintype.equivFin (Quotient setoidS) fQ).symm
  let rep : Fin k → s := fun i ↦ (Quotient.exists_rep (eQ i)).choose
  have hrep_eq : ∀ i, @Quotient.mk' s setoidS (rep i) = eQ i :=
    fun i ↦ (Quotient.exists_rep (eQ i)).choose_spec
  let N_fam : Fin k → ModuleCat.{u} R := fun i ↦ ModuleCat.of R (rep i).1
  let cls : s → Fin k := fun x ↦ eQ.symm (@Quotient.mk' s setoidS x)
  let fiber (i : Fin k) := {x : s // cls x = i}
  let a_mult : Fin k → ℕ := fun i ↦ Fintype.card (fiber i)
  refine ⟨k, N_fam, AddSpan.ofMult N_fam a_mult, fun _ ↦ Subtype.finite, ?_, ?_, ?_, ?_⟩
  · intro i
    have := TauCeti.isLocalRing_end_of_isIndecomposable isFiniteLength_of_finite_mod
      (hsInd (rep i).1 (rep i).2)
    let eEnd : Module.End R (rep i).1 ≃+* End (N_fam i) :=
      { toFun := fun φ ↦ End.of (ModuleCat.ofHom φ), invFun := fun ψ ↦ ψ.asHom.hom
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    have := eEnd.isLocalRing; exact TauCeti.indecomposable_of_isLocalRing_end
  · intro i j hij; refine ⟨fun iso ↦ hij (eQ.injective ?_)⟩
    rw [← hrep_eq i, ← hrep_eq j]; exact Quotient.sound' ⟨iso.toLinearEquiv⟩
  · intro i
    have : Nonempty (fiber i) := ⟨⟨rep i, by simp [cls, hrep_eq i]⟩⟩; exact Fintype.card_pos
  · let eFib : ∀ i, Fin (a_mult i) ≃ fiber i := fun i ↦ (Fintype.equivFin (fiber i)).symm
    let eSigma : (Σ i, Fin (a_mult i)) ≃ s :=
      (Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv cls)
    have hEquivFib : ∀ p : Σ i, Fin (a_mult i),
        Nonempty (((eSigma p).1 : Type u) ≃ₗ[R] N_fam p.1) := fun ⟨i, m⟩ ↦ by
      refine @Quotient.exact s setoidS _ _ (eQ.symm.injective ?_)
      change cls (eFib i m).1 = eQ.symm (@Quotient.mk' s setoidS (rep i))
      rw [(eFib i m).2, hrep_eq i, Equiv.symm_apply_apply]
    let e1 := (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun x : s ↦ (x.1 : Submodule R M₀)) hsInt).symm
    let e2 := DirectSum.linearEquivFunOnFintype R s (fun x : s ↦ (x.1 : Type u))
    let e3 := LinearEquiv.piCongrLeft' R (fun x : s ↦ (x.1 : Type u)) eSigma.symm
    let e4 := LinearEquiv.piCongrRight fun p ↦ (hEquivFib p).some
    let e5 : ((p : Σ i, Fin (a_mult i)) → N_fam p.1) ≃ₗ[R]
        ((i : Fin k) → Fin (a_mult i) → N_fam i) :=
      { toFun := fun f i m ↦ f ⟨i, m⟩, invFun := fun g p ↦ g p.1 p.2
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact ⟨LinearEquiv.toModuleIso (e1.trans (e2.trans (e3.trans (e4.trans e5))))⟩

section WithFam
variable {ι : Type w} [Finite ι] (M_fam : ι → ModuleCat.{u} R) [∀ i, Finite (M_fam i)]

instance instFiniteObjMod (X : AddSpan M_fam) : Finite (objMod M_fam X) :=
  inferInstanceAs (Finite ((i : ι) → Fin (X.mult i) → M_fam i))
instance instFiniteAddSpanHom (X Y : AddSpan M_fam) : Finite (X ⟶ Y) :=
  Finite.of_injective (fun f ↦ ⇑(AddSpan.toLinearMap f)) fun _ _ h ↦
    AddSpan.hom_ext (DFunLike.ext' h)
instance instFiniteAddSpanAut (X : AddSpan M_fam) : Finite (Aut X) :=
  Finite.of_injective (fun e : Aut X ↦ e.asIso.hom) fun _ _ h ↦ Aut.ext (Iso.ext h)

/-- Explicit `Fintype` witness on `Aut X` for representation-theoretic group algebras. -/
@[instance_reducible] noncomputable def fintypeAddSpanAut (X : AddSpan M_fam) : Fintype (Aut X) :=
  Fintype.ofFinite (Aut X)

omit [Finite ι] [∀ i, Finite (M_fam i)] in
instance instHasBinaryBiproductsAddSpanOp : HasBinaryBiproducts (AddSpan M_fam)ᵒᵖ :=
  HasBinaryBiproducts.mk fun {X Y} ↦ by
    let b : BinaryBicone X Y :=
      { pt := op (X.unop ⊞ Y.unop), fst := biprod.inl.op, snd := biprod.inr.op
        inl := biprod.fst.op, inr := biprod.snd.op
        inl_fst := Quiver.Hom.unop_inj (by simp), inl_snd := Quiver.Hom.unop_inj (by simp)
        inr_fst := Quiver.Hom.unop_inj (by simp), inr_snd := Quiver.Hom.unop_inj (by simp) }
    exact ⟨⟨b, isBinaryBilimitOfTotal b (Quiver.Hom.unop_inj (by simp [b, biprod.total]))⟩⟩

omit [Finite ι] [∀ i, Finite (M_fam i)] in
instance instHasFiniteBiproductsAddSpanOp : HasFiniteBiproducts (AddSpan M_fam)ᵒᵖ :=
  TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts

omit [Finite ι] in
/-- If each `M_fam i` is indecomposable, then `End (singleObj M_fam i)` is a finite local ring. -/
theorem isLocalRing_end_singleObj (hIndec : ∀ i, Indecomposable (M_fam i)) (i : ι) :
    IsLocalRing (End (singleObj M_fam i)) := by
  have : Finite (End (M_fam i)) :=
    Finite.of_injective (fun φ : End (M_fam i) ↦ ⇑φ.asHom.hom) fun _ _ h ↦
      End.ext (ModuleCat.hom_ext (DFunLike.ext' h))
  have : Nontrivial (End (M_fam i)) := ⟨⟨0, 1, fun h01 ↦
    (hIndec i).1 ((IsZero.iff_id_eq_zero _).mpr (congrArg End.asHom h01.symm))⟩⟩
  have hIdem : ∀ e : End (M_fam i), IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he ↦ by
    let p : M_fam i →ₗ[R] M_fam i := e.asHom.hom
    have hp : ∀ x : LinearMap.range p, p x.1 = x.1 := fun ⟨_, y, hy⟩ ↦
      hy ▸ congrArg (fun φ : End (M_fam i) ↦ φ.asHom.hom y) he.eq
    have hcompl : IsCompl (LinearMap.range p) (LinearMap.ker p) := by
      simpa [LinearMap.ker_rangeRestrict] using
        LinearMap.isCompl_of_proj (f := p.rangeRestrict) fun x ↦ Subtype.ext (hp x)
    let R_mod : ModuleCat.{u} R := ModuleCat.of R (LinearMap.range p)
    let K_mod : ModuleCat.{u} R := ModuleCat.of R (LinearMap.ker p)
    let isoSplit : M_fam i ≅ R_mod ⊞ K_mod :=
      (LinearEquiv.toModuleIso (Submodule.prodEquivOfIsCompl _ _ hcompl).symm) ≪≫
        (ModuleCat.biprodIsoProd R_mod K_mod).symm
    rcases (hIndec i).2 _ _ isoSplit with h0 | h1
    · refine Or.inl (End.ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)))
      exact (congrArg (fun φ : R_mod ⟶ R_mod ↦ (φ.hom ⟨p x, x, rfl⟩).1)
        (h0.eq_of_src (𝟙 R_mod) 0)).trans rfl
    · refine Or.inr (End.ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)))
      have hx : x - p x ∈ LinearMap.ker p := by
        rw [LinearMap.mem_ker, map_sub, hp ⟨p x, x, rfl⟩, sub_self]
      exact (sub_eq_zero.mp (congrArg (fun φ : K_mod ⟶ K_mod ↦ (φ.hom ⟨x - p x, hx⟩).1)
        (h1.eq_of_src (𝟙 K_mod) 0))).symm
  have := isLocalRing_of_idempotent_eq_zero_or_one_of_nil_ker_finite hIdem (RingHom.id _)
    fun f hf ↦ by rw [RingHom.id_apply] at hf; subst hf; simp
  exact (singleEndRingEquiv M_fam i).symm.isLocalRing

/-- `AddSpan M_fam` is a Krull–Schmidt category when each `M_fam i` is indecomposable. -/
theorem isKrullSchmidt_addSpan (hIndec : ∀ i, Indecomposable (M_fam i)) :
    TauCeti.IsKrullSchmidt (AddSpan M_fam) where
  exists_iso_biproduct X := by
    classical cases nonempty_fintype ι
    let eS := (Fintype.equivFin (Σ i : ι, Fin (X.mult i))).symm
    exact ⟨_, fun j ↦ singleObj M_fam (eS j).1,
      fun j ↦ isLocalRing_end_singleObj M_fam hIndec (eS j).1,
      ⟨isoSigmaSingleObj M_fam X ≪≫ (biproduct.whiskerEquiv eS (fun _ ↦ Iso.refl _)).symm⟩⟩

/-- `(AddSpan M_fam)ᵒᵖ` is also a Krull–Schmidt category when each `M_fam i` is indecomposable. -/
theorem isKrullSchmidt_addSpan_op (hIndec : ∀ i, Indecomposable (M_fam i)) :
    TauCeti.IsKrullSchmidt (AddSpan M_fam)ᵒᵖ where
  exists_iso_biproduct X := by
    classical have := isKrullSchmidt_addSpan M_fam hIndec
    obtain ⟨n, P, hP, ⟨e⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct X.unop
    refine ⟨n, fun j ↦ op (P j), fun j ↦ ?_, ⟨Iso.op e.symm ≪≫ ?_⟩⟩
    · have := hP j; have := isLocalRing_mulOpposite (S := End (P j))
      exact ({ toFun := fun φ ↦ End.of φ.unop.asHom.op,
               invFun := fun ψ ↦ MulOpposite.op (End.of ψ.asHom.unop),
               left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
               map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl } :
        (End (P j))ᵐᵒᵖ ≃+* End (op (P j))).isLocalRing
    · let bOp : Bicone (fun j : Fin n ↦ op (P j)) :=
        { pt := op (⨁ P), π := fun j ↦ (biproduct.ι P j).op, ι := fun j ↦ (biproduct.π P j).op
          ι_π := fun j j' ↦ by
            split_ifs with h
            · subst h; simp [← op_comp]
            · simp [← op_comp, biproduct.ι_π_ne _ (Ne.symm h)] }
      exact biproduct.uniqueUpToIso _
        (isBilimitOfTotal bOp (Quiver.Hom.unop_inj (by simp [bOp, unop_sum, biproduct.total])))

/-- Under Krull–Schmidt hypotheses on `M_fam`, two objects of `AddSpan M_fam` are isomorphic if and
only if they have the exact same multiplicity tuple (`X = Y`). -/
theorem nonempty_iso_iff_eq (hIndec : ∀ i, Indecomposable (M_fam i))
    (hNonIso : Pairwise fun i j ↦ IsEmpty (M_fam i ≅ M_fam j)) {X Y : AddSpan M_fam} :
    Nonempty (X ≅ Y) ↔ X = Y := by
  classical cases nonempty_fintype ι
  refine ⟨fun ⟨e⟩ ↦ AddSpan.ext (funext fun i ↦ ?_), fun h ↦ h ▸ ⟨Iso.refl X⟩⟩
  obtain ⟨σ, hσ⟩ := CategoryTheory.bass_krullSchmidt_uniqueness
    (fun s : (Σ a : ι, Fin (X.mult a)) ↦ singleObj M_fam s.1)
    (fun t : (Σ a : ι, Fin (Y.mult a)) ↦ singleObj M_fam t.1)
    (fun s ↦ isLocalRing_end_singleObj M_fam hIndec s.1)
    (fun t ↦ isLocalRing_end_singleObj M_fam hIndec t.1)
    (isoSigmaSingleObj M_fam X) (e ≪≫ isoSigmaSingleObj M_fam Y)
  have hfst : ∀ s, (σ s).1 = s.1 := fun s ↦ by
    by_contra hne; obtain ⟨iso⟩ := hσ s
    exact (hNonIso (Ne.symm hne)).false (singleObjIsoEquiv M_fam s.1 (σ s).1 iso)
  let fibEquiv (b : ι → ℕ) : Fin (b i) ≃ {s : Σ a : ι, Fin (b a) // s.1 = i} :=
    { toFun := fun k ↦ ⟨⟨i, k⟩, rfl⟩, invFun := fun ⟨⟨a, k⟩, ha⟩ ↦ ha ▸ k
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨a, k⟩, ha⟩ ↦ by subst ha; rfl }
  simpa using Fintype.card_congr ((fibEquiv X.mult).trans
    ((σ.subtypeEquiv fun s ↦ by rw [hfst s]).trans (fibEquiv Y.mult).symm))

/-- Every split monomorphism `s : X ⟶ M` in `AddSpan M_fam` (under `hIndec`) extends to a
biproduct decomposition `e : X ⊞ Z ≅ M` with `biprod.inl ≫ e.hom = s`. -/
theorem exists_biprod_iso_of_isSplitMono (hIndec : ∀ i, Indecomposable (M_fam i))
    {X M : AddSpan M_fam} (s : X ⟶ M) [IsSplitMono s] :
    ∃ (Z : AddSpan M_fam) (e : X ⊞ Z ≅ M), biprod.inl ≫ e.hom = s := by
  have := isKrullSchmidt_addSpan M_fam hIndec
  let r := retraction s; have hsr : s ≫ r = 𝟙 X := IsSplitMono.id s
  let p : M ⟶ M := 𝟙 M - r ≫ s
  have hp : p ≫ p = p := by
    simp [p, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, reassoc_of% hsr]
  obtain ⟨Z, i₂, r₂, hi₂r₂, hr₂i₂⟩ := IsIdempotentComplete.idempotents_split M p hp
  have htot : r ≫ s + r₂ ≫ i₂ = 𝟙 M := by rw [hr₂i₂]; simp [p]
  let e := (TauCeti.isoBiprodOfRetracts s r i₂ r₂ hsr hi₂r₂ htot).symm
  exact ⟨Z, e, by simp [e, TauCeti.isoBiprodOfRetracts_inv]⟩

/-- `IsDirectSummand X M ↔ ∃ Z, Nonempty (X ⊞ Z ≅ M)` when `M_fam` is indecomposable. -/
theorem isDirectSummand_iff_exists_biprod_iso (hIndec : ∀ i, Indecomposable (M_fam i))
    (X M : AddSpan M_fam) :
    IsDirectSummand X M ↔ ∃ Z : AddSpan M_fam, Nonempty (X ⊞ Z ≅ M) :=
  ⟨fun ⟨s, _⟩ ↦ let ⟨Z, e, _⟩ := exists_biprod_iso_of_isSplitMono M_fam hIndec s; ⟨Z, ⟨e⟩⟩,
    fun ⟨_, ⟨e⟩⟩ ↦ ⟨biprod.inl ≫ e.hom, IsSplitMono.mk' ⟨e.inv ≫ biprod.fst, by simp⟩⟩⟩

/-- **Direct summand multiplicity criterion**: under Krull–Schmidt hypotheses on `M_fam`, `X` is a
direct summand of `M` if and only if `X.mult ≤ M.mult` pointwise (`∀ i, X.mult i ≤ M.mult i`). -/
theorem isDirectSummand_iff_mult_le (hIndec : ∀ i, Indecomposable (M_fam i))
    (hNonIso : Pairwise fun i j ↦ IsEmpty (M_fam i ≅ M_fam j)) (X M : AddSpan M_fam) :
    IsDirectSummand X M ↔ X.mult ≤ M.mult := by
  rw [isDirectSummand_iff_exists_biprod_iso M_fam hIndec]
  refine ⟨fun ⟨Z, ⟨e⟩⟩ i ↦ ?_, fun hle ↦
    ⟨AddSpan.ofMult M_fam (fun i ↦ M.mult i - X.mult i), ⟨biprodAddIso X _ ≪≫
      eqToIso (AddSpan.ext (funext fun i ↦ Nat.add_sub_of_le (hle i)))⟩⟩⟩
  have heq := (nonempty_iso_iff_eq M_fam hIndec hNonIso).mp ⟨(biprodAddIso X Z).symm ≪≫ e⟩
  exact Nat.le.intro (by
    simpa [AddSpan.add, AddSpan.mult, AddSpan.ofMult] using congrFun (congrArg AddSpan.mult heq) i)

/-- **Krull–Schmidt cancellation of direct summands**: `X ⊞ X₁` is a direct summand of `X ⊞ Z` if
and only if `X₁` is a direct summand of `Z`. -/
theorem isDirectSummand_biprod_cancel_left (hIndec : ∀ i, Indecomposable (M_fam i))
    (hNonIso : Pairwise fun i j ↦ IsEmpty (M_fam i ≅ M_fam j)) (X X₁ Z : AddSpan M_fam) :
    IsDirectSummand (X ⊞ X₁) (X ⊞ Z) ↔ IsDirectSummand X₁ Z := by
  have hL : (X ⊞ X₁).mult = X.mult + X₁.mult :=
    congrArg AddSpan.mult ((nonempty_iso_iff_eq M_fam hIndec hNonIso).mp ⟨biprodAddIso X X₁⟩)
  have hR : (X ⊞ Z).mult = X.mult + Z.mult :=
    congrArg AddSpan.mult ((nonempty_iso_iff_eq M_fam hIndec hNonIso).mp ⟨biprodAddIso X Z⟩)
  rw [isDirectSummand_iff_mult_le M_fam hIndec hNonIso,
    isDirectSummand_iff_mult_le M_fam hIndec hNonIso, hL, hR]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ <;> specialize h i <;>
    simp only [Pi.add_apply] at h ⊢ <;> omega

/-- **Transitivity of `Aut M` on split monomorphisms**: any two split monomorphisms
`φ₁ φ₂ : X ⟶ M` differ by postcomposition with an automorphism `g : Aut M`
(`φ₁ ≫ g.asIso.hom = φ₂`). -/
theorem exists_aut_comp_eq_of_isSplitMono (hIndec : ∀ i, Indecomposable (M_fam i))
    {X M : AddSpan M_fam} (φ₁ φ₂ : X ⟶ M) [IsSplitMono φ₁] [IsSplitMono φ₂] :
    ∃ g : Aut M, φ₁ ≫ g.asIso.hom = φ₂ := by
  obtain ⟨Z₁, e₁, h₁⟩ := exists_biprod_iso_of_isSplitMono M_fam hIndec φ₁
  obtain ⟨Z₂, e₂, h₂⟩ := exists_biprod_iso_of_isSplitMono M_fam hIndec φ₂
  let prodEquiv (Z : AddSpan M_fam) :
      (objMod M_fam Z × objMod M_fam X) ≃ₗ[R] objMod M_fam (X.add Z) :=
    (LinearEquiv.prodComm R _ _).trans (addSpanProdEquiv X Z)
  let addIso : X.add Z₁ ≅ X.add Z₂ :=
    (biprodAddIso X Z₁).symm ≪≫ e₁ ≪≫ e₂.symm ≪≫ biprodAddIso X Z₂
  let addLinEquiv : objMod M_fam (X.add Z₁) ≃ₗ[R] objMod M_fam (X.add Z₂) :=
    LinearEquiv.ofLinearMap (AddSpan.toLinearMap addIso.hom) (AddSpan.toLinearMap addIso.inv)
      (by rw [← AddSpan.toLinearMap_comp, addIso.inv_hom_id, AddSpan.toLinearMap_id])
      (by rw [← AddSpan.toLinearMap_comp, addIso.hom_inv_id, AddSpan.toLinearMap_id])
  obtain ⟨eZlin⟩ := TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength
    isFiniteLength_of_finite_mod ⟨(prodEquiv Z₁).trans (addLinEquiv.trans (prodEquiv Z₂).symm)⟩
  let eZ : Z₁ ≅ Z₂ :=
    { hom := AddSpan.ofLinearMap eZlin.toLinearMap
      inv := AddSpan.ofLinearMap eZlin.symm.toLinearMap
      hom_inv_id := by apply AddSpan.hom_ext; ext x; simp
      inv_hom_id := by apply AddSpan.hom_ext; ext x; simp }
  refine ⟨Aut.of (e₁.symm ≪≫ biprod.mapIso (Iso.refl X) eZ ≪≫ e₂), ?_⟩
  rw [← h₁]; simpa [Category.assoc] using h₂

end WithFam
end AddSpanKrullSchmidt

end Papers.arxiv_2603_26368
