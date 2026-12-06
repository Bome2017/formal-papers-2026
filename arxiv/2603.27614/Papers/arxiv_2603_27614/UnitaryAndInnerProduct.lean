module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Cockett, Durgesh Kumar, Priyaa
   Varshinee Srinivasan, "Unitary, Inner product, and Dagger categories", arXiv:2603.27614,
   https://arxiv.org/abs/2603.27614v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.CategoryTheory.Dagger.InnerAdjoint
public import PaperLib.CategoryTheory.Dagger.InnerSpecialMaps
public import Mathlib.LinearAlgebra.Dual.Basis
public import Papers.arxiv_2603_27614.BasicExamples

/-!
# Unitary Categories, Inner Product Categories, Inner Adjoints, and Special Maps

This module formalizes Section 3, Section 4, and Appendix B of Robin Cockett, Durgesh Kumar, and
Priyaa Varshinee Srinivasan, *Unitary, Inner Product, and Dagger Categories* (`arXiv:2603.27614v1`),
connecting the reusable infrastructure in `PaperLib.CategoryTheory.Dagger` with the concrete
category-theoretic models in `Papers.arxiv_2603_27614.BasicExamples`.

## Main declarations

- **Section 3 (Unitary categories and pre-unitary objects)**:
  - `lemma3_1_unitary_identities`: Lemma 3.1.
  - `example3_2_1_dagger_unitaryIso_eq_refl`, `FGModuleCat.basisPreUnitaryObj`,
    `BasedFGModuleCat`, `example322BasedFGModuleCatUnitaryCategory`,
    `FGModuleCat.unitaryCategoryOfAcyclic`, `example322FGModuleCatPreUnitaryEquiv`,
    `example3_2_2_fgModuleCat_basis_dependence`, `example3_2_3_int_isEmpty_unitaryCategory`:
    Example 3.2(1)–(3).
  - `remark3_4_1_preservator_eq_of_isUnitary`, `remark3_4_2_dagger_preservator_eq_id`,
    `lemma35DaggerFunctorEquivUnitaryFunctor`, `lemma3_5_unitaryFunctor_properties`,
    `lemma3_6_unitaryCat_strictTwoCategory`: Definition 3.3, Remark 3.4, Lemma 3.5, and Lemma 3.6.
  - `example3_7_1_dagger_preUnitary_iff_hermitian`, `example371DaggerEmbedding`,
    `example3_7_1_dagger_full_embedding`, `example3_7_2_srGraph_preUnitary_iff_subsingleton`,
    `example373IntPreUnitaryUnique`, `NonZeroInt`,
    `example3_7_3_nonZeroInt_preUnitary_isEmpty`: Example 3.7(1)–(3).
- **Section 4 & Appendix B (Inner product categories, inner adjoints, and special maps)**:
  - `def4_1_innerProduct_axioms`, `lemma4_2_double_dagger_inner_product_iff`,
    `lemma4_3_inner_identities`, `lemma4_5_unitary_to_innerProduct`,
    `prop4_6_innerProduct_to_unitary`, `prop46IP2bRedundantOfIP2a`,
    `thm47UnitaryEquivInnerProduct`, `lemma4_8_innerProductPreserving_iff_isUnitary`:
    Definitions 4.1, 4.4, B.1, Lemmas 4.2, 4.3, 4.5, 4.8, B.2, B.3, B.4, Proposition 4.6, and
    Theorem 4.7.
  - `lemma4_10_innerAdjoint_existsUnique_and_laws`, `prop4_11_adjointDagger_category`,
    `prop412UnitaryBiequivalenceDaggerTwoCat`: Definition 4.9, Lemma 4.10, Proposition 4.11,
    and Proposition 4.12.
  - `lemma4_14_isometry_tfae`, `lemma4_15_unitary_iso_tfae`, `lemma4_17_unitary_map_properties`,
    `lemma4_19_hermitian_tfae`, `remark4_21_positive_in_daggerCategory`,
    `lemma4_22_hermitian_and_unitary_imp_normal`, and strict-separation matrix witnesses over
    `MatObj ℂ`: Section 4.2 and Lemma B.5.

## Source correspondence

Corresponds to `arXiv:2603.27614v1`, Section 3 (`ACT2026-main.tex:L307-L404`), Section 4
(`ACT2026-main.tex:L406-L785`), and Appendix B (`ACT2026-main.tex:L836-L1040`), under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2603_27614

open CategoryTheory _root_.Opposite MonoidalCategory
open scoped DaggerCategory

universe v v₁ v₂ u u₁ u₂

/-! ### 1. Unitary categories and Lemma 3.1 (`ACT2026-main.tex:L307-L324`) -/

/-- Unitary structure axioms `[U.1]` (`φ_{X†} = (φ_X⁻¹)†`) and `[U.2]` (`φ_X ≫ φ_{X†} = ι_X`) from
Section 3 (`ACT2026-main.tex:L311-L318`). -/
theorem sec3_unitaryCategory_axioms {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [UnitaryCategory C] (X : C) :
    (unitaryIso (daggerObj X)).hom = daggerMap (unitaryIso X).inv ∧
      (unitaryIso X).hom ≫ (unitaryIso (daggerObj X)).hom = (involutorIso X).hom :=
  ⟨UnitaryCategory.unitaryIso_daggerObj_hom X,
    UnitaryCategory.unitaryIso_hom_comp_daggerObj_hom X⟩

/-- **Lemma 3.1** (`ACT2026-main.tex:L319-L323`): in any unitary
category, the unitary structure maps satisfy
(i) `φ_X† = φ_{X†}⁻¹`,
(ii) `φ_X = ι_X ≫ φ_X†`,
(iii) `φ_X⁻¹ ≫ ι_X = (φ_X⁻¹)†`, and
(iv) `ι_{X†} ≫ (φ_{X†})† ≫ ι_X⁻¹ = φ_X⁻¹`. -/
theorem lemma3_1_unitary_identities {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [UnitaryCategory C] (X : C) :
    daggerMap (unitaryIso X).hom = (unitaryIso (daggerObj X)).inv ∧
      (unitaryIso X).hom = (involutorIso X).hom ≫ daggerMap (unitaryIso X).hom ∧
      (unitaryIso X).inv ≫ (involutorIso X).hom = daggerMap (unitaryIso X).inv ∧
      (involutorIso (daggerObj X)).hom ≫ daggerMap (unitaryIso (daggerObj X)).hom ≫
          (involutorIso X).inv =
        (unitaryIso X).inv :=
  ⟨UnitaryCategory.daggerMap_unitaryIso_hom X,
    UnitaryCategory.unitaryIso_hom_eq_involutor_comp_daggerMap X,
    UnitaryCategory.unitaryIso_inv_comp_involutor X,
    UnitaryCategory.involutor_comp_daggerMap_unitaryIso_daggerObj_comp_inv X⟩

/-! ### 2. Example 3.2: dagger categories, `FGModuleCat K`, and `(ℤ, ≤)` (`L325-L333`) -/

/-- **Example 3.2(1)** (`ACT2026-main.tex:L327`): every strict dagger category carries a canonical
unitary structure given by the identity isomorphism `Iso.refl X`. -/
theorem example3_2_1_dagger_unitaryIso_eq_refl {C : Type u} [DaggerCategory.{v} C] (X : C) :
    @unitaryIso C _ _ (DaggerCategory.instUnitaryCategory C) X = Iso.refl X :=
  rfl

/-- Underlying linear map of `daggerMap f` in `FGModuleCat.involutiveCategory K`: transposing `f`
via `LinearMap.dualMap`. -/
theorem FGModuleCat.daggerMap_hom {K : Type u} [Field K] {V W : FGModuleCat.{u} K}
    (f : V ⟶ W) :
    (fᘁ).hom.hom = f.hom.hom.dualMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro v
  exact congrArg
    (fun g : (Wᘁ) ⊗ V ⟶ 𝟙_ (FGModuleCat.{u} K) ↦ g.hom.hom (φ ⊗ₜ[K] v))
    (rightAdjointMate_comp_evaluation f)

/-- Underlying evaluation formula for `(TauCeti.drinfeldIso V).hom` in `FGModuleCat K`:
`((drinfeldIso V).hom.hom.hom v) φ = φ v`, i.e. `Module.Dual.eval K V`. -/
theorem FGModuleCat.involutorIso_hom_apply {K : Type u} [Field K] (V : FGModuleCat.{u} K) :
    (TauCeti.drinfeldIso V).hom.hom.hom = Module.Dual.eval K V := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro (φ₀ : (Vᘁ).obj)
  exact congrArg
    (fun g : V ⊗ (Vᘁ) ⟶ 𝟙_ (FGModuleCat.{u} K) ↦ g.hom.hom (v ⊗ₜ[K] φ₀))
    (TauCeti.drinfeldIso_hom_comp_evaluation V)

/-- Symmetry of the basis pairing `b.toDual`: `b.toDual x y = b.toDual y x`. -/
theorem FGModuleCat.basis_toDual_symm {K : Type u} [Field K] {V : FGModuleCat.{u} K}
    {ι : Type*} [DecidableEq ι] (b : Module.Basis ι K V) (x y : V) :
    b.toDual x y = b.toDual y x := by
  have hflip : b.toDual = b.toDual.flip :=
    b.ext fun i ↦ b.ext fun j ↦ by
      rw [LinearMap.flip_apply, b.toDual_apply, b.toDual_apply]
      simp only [eq_comm]
  exact congrArg (fun F : V →ₗ[K] Module.Dual K V ↦ F x y) hflip

/-- Isomorphism `V ≅ FGModuleCatDual K V` in `FGModuleCat K` induced by a finite basis `b` of `V`
(`ACT2026-main.tex:L328`). -/
noncomputable def FGModuleCat.basisDualIso {K : Type u} [Field K] {V : FGModuleCat.{u} K}
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι K V) :
    V ≅ _root_.FGModuleCat.FGModuleCatDual K V :=
  ObjectProperty.isoMk (P := ModuleCat.isFG K) b.toDualEquiv.toModuleIso

/-- Every finite basis `b` of `V : FGModuleCat K` equips `V` with a pre-unitary structure
`h_b ≫ (h_b⁻¹)† = ι_V` (`ACT2026-main.tex:L328`). -/
noncomputable def FGModuleCat.basisPreUnitaryObj {K : Type u} [Field K] (V : FGModuleCat.{u} K)
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι K V) :
    @PreUnitaryObj (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) :=
  @PreUnitaryObj.mk (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) V
    (FGModuleCat.basisDualIso b) (by
      have hgoal : (FGModuleCat.basisDualIso b).hom ≫ ((FGModuleCat.basisDualIso b).inv)ᘁ =
          (TauCeti.drinfeldIso V).hom := by
        apply InducedCategory.hom_ext
        apply ModuleCat.hom_ext
        rw [_root_.FGModuleCat.hom_hom_comp, FGModuleCat.daggerMap_hom,
          FGModuleCat.involutorIso_hom_apply]
        apply LinearMap.ext
        intro v
        apply LinearMap.ext
        intro (φ : Module.Dual K V)
        change (b.toDualEquiv v) (b.toDualEquiv.symm φ) = φ v
        have hsymm := FGModuleCat.basis_toDual_symm b v (b.toDualEquiv.symm φ)
        change (b.toDualEquiv v) (b.toDualEquiv.symm φ) =
          (b.toDualEquiv (b.toDualEquiv.symm φ)) v at hsymm
        rw [hsymm, LinearEquiv.apply_symm_apply]
      exact hgoal.trans (congrArg Iso.hom (compactClosedInvolutiveCategory_involutorIso V)).symm)

/-- Every finite basis `b` of `V : FGModuleCat K` satisfies
`(FGModuleCat.basisDualIso b.dualBasis).hom = ((FGModuleCat.basisDualIso b).inv)†` with respect to
`FGModuleCat.involutiveCategory K` (`ACT2026-main.tex:L328`). -/
theorem FGModuleCat.basisDualIso_dualBasis {K : Type u} [Field K] {V : FGModuleCat.{u} K}
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι K V) :
    let V' : FGModuleCat.{u} K := _root_.FGModuleCat.FGModuleCatDual K V
    let bd : Module.Basis ι K V' := b.dualBasis
    (FGModuleCat.basisDualIso bd).hom =
      @daggerMap (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) _ _
        (FGModuleCat.basisDualIso b).inv := by
  intro V' bd
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  change bd.toDualEquiv.toLinearMap =
    (((@daggerMap (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) _ _
      (FGModuleCat.basisDualIso b).inv) : _ ⟶ _).hom.hom)
  have hdag : ((@daggerMap (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) _ _
      (FGModuleCat.basisDualIso b).inv) : _ ⟶ _).hom.hom =
      (FGModuleCat.basisDualIso b).inv.hom.hom.dualMap :=
    FGModuleCat.daggerMap_hom (FGModuleCat.basisDualIso b).inv
  rw [hdag]
  apply bd.ext
  intro i
  apply LinearMap.ext
  intro (ξ : Module.Dual K V)
  change b.dualBasis.toDual (b.dualBasis i) ξ =
    (b.toDualEquiv.symm.toLinearMap.dualMap (b.dualBasis i)) ξ
  rw [b.dualBasis.toDual_apply_right, b.dualBasis_repr, LinearMap.dualMap_apply,
    LinearEquiv.coe_coe, b.coe_dualBasis]
  have hξ : b.toDual (b.toDualEquiv.symm ξ) (b i) = ξ (b i) := by
    change (b.toDualEquiv (b.toDualEquiv.symm ξ)) (b i) = ξ (b i)
    rw [LinearEquiv.apply_symm_apply]
  rw [← hξ, FGModuleCat.basis_toDual_symm, b.toDual_apply_right, b.coord_apply]

/-- Finite-dimensional `K`-vector spaces equipped with a chosen `Fin`-indexed basis, modeling
`ACT2026-main.tex:L328` directly with dual bases on `daggerObj`. -/
structure BasedFGModuleCat (K : Type u) [Field K] : Type (u + 1) where
  /-- The underlying finite-dimensional vector space. -/
  obj : FGModuleCat.{u} K
  /-- Dimension of the chosen basis. -/
  dim : ℕ
  /-- Chosen basis of `obj`. -/
  basis : Module.Basis (Fin dim) K obj

namespace BasedFGModuleCat

/-- Category structure on `BasedFGModuleCat K` with linear maps from `FGModuleCat K`. -/
instance instCategory (K : Type u) [Field K] : Category.{u} (BasedFGModuleCat.{u} K) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- Dual object `(V, n, b)† := (V*, n, b*)` equipping `BasedFGModuleCat K` with an achiral
involutive category structure inherited from `FGModuleCat.involutiveCategory K`. -/
noncomputable instance instInvolutiveCategory (K : Type u) [Field K] :
    InvolutiveCategory (BasedFGModuleCat.{u} K) where
  dagger :=
    { obj := fun X ↦
        ⟨_root_.FGModuleCat.FGModuleCatDual K X.unop.obj, X.unop.dim, X.unop.basis.dualBasis⟩
      map := fun {X Y} f ↦
        let f' : (unop Y).obj ⟶ (unop X).obj := f.unop
        @daggerMap (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K)
          (unop Y).obj (unop X).obj f'
      map_id := fun X ↦
        @daggerMap_id (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) X.unop.obj
      map_comp := fun {X Y Z} f g ↦
        let f' : (unop Y).obj ⟶ (unop X).obj := f.unop
        let g' : (unop Z).obj ⟶ (unop Y).obj := g.unop
        @daggerMap_comp (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K)
          (unop Z).obj (unop Y).obj (unop X).obj g' f' }
  involutor :=
    { hom :=
        { app := fun X ↦
            (@involutorIso (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) X.obj).hom
          naturality := fun {X Y} f ↦
            @involutorIso_hom_naturality (FGModuleCat.{u} K) _
              (FGModuleCat.involutiveCategory K) X.obj Y.obj f }
      inv :=
        { app := fun X ↦
            (@involutorIso (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) X.obj).inv
          naturality := fun {X Y} f ↦
            @involutorIso_inv_naturality (FGModuleCat.{u} K) _
              (FGModuleCat.involutiveCategory K) X.obj Y.obj f }
      hom_inv_id := NatTrans.ext (funext fun X ↦
        (@involutorIso (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) X.obj).hom_inv_id)
      inv_hom_id := NatTrans.ext (funext fun X ↦
        (@involutorIso (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) X.obj).inv_hom_id) }
  triangle X :=
    @InvolutiveCategory.triangle (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) X.obj

/-- Direct unconditional unitary category structure on `BasedFGModuleCat K` via the basis-induced
dual isomorphism `V ≅ V*` (`Example 3.2(2)`, `ACT2026-main.tex:L328`). -/
noncomputable instance instUnitaryCategory (K : Type u) [Field K] :
    UnitaryCategory (BasedFGModuleCat.{u} K) where
  unitaryIso X :=
    { hom := (FGModuleCat.basisDualIso X.basis).hom
      inv := (FGModuleCat.basisDualIso X.basis).inv
      hom_inv_id := (FGModuleCat.basisDualIso X.basis).hom_inv_id
      inv_hom_id := (FGModuleCat.basisDualIso X.basis).inv_hom_id }
  unitaryIso_daggerObj X := FGModuleCat.basisDualIso_dualBasis X.basis
  unitaryIso_comp_daggerObj X := by
    let _ : InvolutiveCategory (FGModuleCat.{u} K) := FGModuleCat.involutiveCategory K
    change (FGModuleCat.basisDualIso X.basis).hom ≫
        (FGModuleCat.basisDualIso
          (V := _root_.FGModuleCat.FGModuleCatDual K X.obj) X.basis.dualBasis).hom =
      (involutorIso X.obj).hom
    rw [FGModuleCat.basisDualIso_dualBasis X.basis]
    exact (FGModuleCat.basisPreUnitaryObj X.obj X.basis).preUnitary

/-- Forgetful involutive functor `BasedFGModuleCat K → FGModuleCat K`. -/
noncomputable def forgetInvolutiveFunctor (K : Type u) [Field K] :
    @InvolutiveFunctor (BasedFGModuleCat.{u} K) _ (instInvolutiveCategory K)
      (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) :=
  let _ : InvolutiveCategory (FGModuleCat.{u} K) := FGModuleCat.involutiveCategory K
  { toFunctor :=
      { obj := fun X ↦ X.obj
        map := fun f ↦ f }
    preservator := NatIso.ofComponents (fun X ↦ Iso.refl (daggerObj X.unop.obj))
      (fun {X Y} f ↦ by
        let f' : (unop Y).obj ⟶ (unop X).obj := f.unop
        change daggerMap f' ≫ 𝟙 _ = 𝟙 _ ≫ daggerMap f'
        rw [Category.comp_id, Category.id_comp])
    coherence := fun X ↦ by
      change (involutorIso X.obj).hom ≫ 𝟙 _ = (involutorIso X.obj).hom ≫ daggerMap (𝟙 _)
      rw [daggerMap_id] }

/-- Category equivalence `BasedFGModuleCat K ≌ FGModuleCat K`. -/
noncomputable def equivFGModuleCat (K : Type u) [Field K] :
    BasedFGModuleCat.{u} K ≌ FGModuleCat.{u} K where
  functor :=
    { obj := fun X ↦ X.obj
      map := fun f ↦ f }
  inverse :=
    { obj := fun V ↦ ⟨V, Module.finrank K V, Module.finBasis K V⟩
      map := fun f ↦ f }
  unitIso := NatIso.ofComponents (fun X ↦
    { hom := (𝟙 X.obj : X ⟶ ⟨X.obj, _, _⟩)
      inv := (𝟙 X.obj : ⟨X.obj, _, _⟩ ⟶ X)
      hom_inv_id := Category.comp_id (𝟙 X.obj)
      inv_hom_id := Category.comp_id (𝟙 X.obj) }) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun V ↦ Iso.refl V) (fun _ ↦ rfl)
  functor_unitIso_comp _ := Category.comp_id _

end BasedFGModuleCat

/-- **Example 3.2(2) direct unitary instance** (`ACT2026-main.tex:L328`): finite-dimensional
`K`-vector spaces with chosen finite bases form a `UnitaryCategory` directly via
`FGModuleCat.basisDualIso`. -/
@[instance_reducible]
noncomputable def example322BasedFGModuleCatUnitaryCategory (K : Type u) [Field K] :
    UnitaryCategory (BasedFGModuleCat.{u} K) :=
  inferInstance

private noncomputable def pullbackPreUnitaryIso {C : Type u} [Category.{v} C]
    [InvolutiveCategory C] (X : C) (h : daggerObj X ≅ daggerObj (daggerObj X))
    (hh : h.hom ≫ daggerMap h.inv = (involutorIso (daggerObj X)).hom) :
    { p : X ≅ daggerObj X //
      daggerMap p.inv = h.hom ∧ p.hom ≫ daggerMap p.inv = (involutorIso X).hom } := by
  let p : X ≅ daggerObj X :=
    { hom := (involutorIso X).hom ≫ daggerMap h.inv ≫ (involutorIso (daggerObj X)).inv
      inv := (involutorIso (daggerObj X)).hom ≫ daggerMap h.hom ≫ (involutorIso X).inv
      hom_inv_id := by
        simp only [Category.assoc]
        rw [← Category.assoc (involutorIso (daggerObj X)).inv, Iso.inv_hom_id, Category.id_comp,
          ← Category.assoc (daggerMap h.inv), ← daggerMap_comp, h.hom_inv_id, daggerMap_id,
          Category.id_comp, Iso.hom_inv_id]
      inv_hom_id := by
        simp only [Category.assoc]
        rw [← Category.assoc (involutorIso X).inv, Iso.inv_hom_id, Category.id_comp,
          ← Category.assoc (daggerMap h.hom), ← daggerMap_comp, h.inv_hom_id, daggerMap_id,
          Category.id_comp, Iso.hom_inv_id] }
  have hdag : daggerMap p.inv = h.hom := by
    change daggerMap ((involutorIso (daggerObj X)).hom ≫ daggerMap h.hom ≫
        (involutorIso X).inv) = h.hom
    simp only [daggerMap_comp, daggerMap_involutorIso_inv, daggerMap_involutorIso_hom,
      Category.assoc]
    have hnat : (involutorIso (daggerObj X)).hom ≫ daggerMap (daggerMap h.hom) =
        h.hom ≫ (involutorIso (daggerObj (daggerObj X))).hom :=
      (involutorIso_hom_naturality h.hom).symm
    rw [← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hpre : p.hom ≫ daggerMap p.inv = (involutorIso X).hom := by
    rw [hdag]
    change ((involutorIso X).hom ≫ daggerMap h.inv ≫ (involutorIso (daggerObj X)).inv) ≫
        h.hom = (involutorIso X).hom
    have h1 : daggerMap h.inv = h.inv ≫ (involutorIso (daggerObj X)).hom := by
      rw [← hh, Iso.inv_hom_id_assoc]
    have hmid : daggerMap h.inv ≫ (involutorIso (daggerObj X)).inv ≫ h.hom =
        𝟙 (daggerObj (daggerObj X)) := by
      rw [h1, Category.assoc, Iso.hom_inv_id_assoc, h.inv_hom_id]
    rw [Category.assoc, Category.assoc, hmid, Category.comp_id]
  exact ⟨p, hdag, hpre⟩

@[instance_reducible]
private noncomputable def unitaryCategoryOfPreUnitaryOfAcyclic {C : Type u} [Category.{v} C]
    [InvolutiveCategory C]
    (base : ∀ X : C, { p : X ≅ daggerObj X // p.hom ≫ daggerMap p.inv = (involutorIso X).hom })
    (hAcyclic : ∀ (n : ℕ) (X : C), 0 < n → (daggerObj^[n] X) ≠ X) :
    UnitaryCategory C := by
  let f : C → C := daggerObj
  let sameComp : C → C → Prop := fun X Y ↦ ∃ a b : ℕ, f^[a] X = f^[b] Y
  let S : Setoid C :=
    { r := sameComp
      iseqv :=
        { refl := fun X ↦ ⟨0, 0, rfl⟩
          symm := fun ⟨a, b, h⟩ ↦ ⟨b, a, h.symm⟩
          trans := fun {X Y Z} ⟨a, b, hab⟩ ⟨c, d, hcd⟩ ↦
            ⟨a + c, b + d, by
              rw [Nat.add_comm a c, Function.iterate_add_apply, hab,
                ← Function.iterate_add_apply, Nat.add_comm c b, Function.iterate_add_apply, hcd,
                ← Function.iterate_add_apply]⟩ } }
  let rep : C → C := fun X ↦ Quotient.out (Quotient.mk S X)
  have hrep_eq : ∀ X : C, rep (f X) = rep X := fun X ↦ by
    have hs : S.r (f X) X := ⟨0, 1, rfl⟩
    exact congrArg Quotient.out (Quotient.sound hs)
  have hreach : ∀ X : C, ∃ a b : ℕ, f^[a] X = f^[b] (rep X) := fun X ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk S X)).symm
  classical
  let dist : C → ℕ := fun X ↦ Nat.find (hreach X)
  have hdist_spec : ∀ X : C, ∃ b : ℕ, f^[dist X] X = f^[b] (rep X) := fun X ↦
    Nat.find_spec (hreach X)
  have hdist_min : ∀ (X : C) (a : ℕ), (∃ b : ℕ, f^[a] X = f^[b] (rep X)) → dist X ≤ a :=
    fun X a h ↦ Nat.find_min' (hreach X) h
  have hinj_iter : ∀ (r : C) {b₁ b₂ : ℕ}, f^[b₁] r = f^[b₂] r → b₁ = b₂ := by
    intro r b₁ b₂ heq
    rcases Nat.lt_trichotomy b₁ b₂ with hlt | heqb | hgt
    · exfalso
      have hpos : 0 < b₂ - b₁ := Nat.sub_pos_of_lt hlt
      have hcyc : f^[b₂ - b₁] (f^[b₁] r) = f^[b₁] r := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
      exact hAcyclic (b₂ - b₁) (f^[b₁] r) hpos hcyc
    · exact heqb
    · exfalso
      have hpos : 0 < b₁ - b₂ := Nat.sub_pos_of_lt hgt
      have hcyc : f^[b₁ - b₂] (f^[b₂] r) = f^[b₂] r := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, heq]
      exact hAcyclic (b₁ - b₂) (f^[b₂] r) hpos hcyc
  have hdist_zero_succ : ∀ X : C, dist X = 0 → dist (f X) = 0 := by
    intro X h0
    rcases hdist_spec X with ⟨b, hb⟩
    rw [h0] at hb
    change X = f^[b] (rep X) at hb
    have h1 : f^[0] (f X) = f^[b + 1] (rep (f X)) := by
      rw [hrep_eq, Function.iterate_succ_apply', ← hb]
      rfl
    exact Nat.eq_zero_of_le_zero (hdist_min (f X) 0 ⟨b + 1, h1⟩)
  have hdist_succ : ∀ (X : C) (a : ℕ), dist X = a + 1 → dist (f X) = a := by
    intro X a ha
    rcases hdist_spec X with ⟨b, hb⟩
    rw [ha] at hb
    have h1 : f^[a] (f X) = f^[b] (rep (f X)) := by
      rw [hrep_eq, ← Function.iterate_succ_apply, hb]
    have hle : dist (f X) ≤ a := hdist_min (f X) a ⟨b, h1⟩
    refine le_antisymm hle ?_
    by_contra hlt
    have hlt' : dist (f X) < a := Nat.lt_of_not_le hlt
    rcases hdist_spec (f X) with ⟨b', hb'⟩
    have h2 : f^[dist (f X) + 1] X = f^[b'] (rep X) := by
      rw [← hrep_eq, Function.iterate_succ_apply, hb']
    have hge : a + 1 ≤ dist (f X) + 1 := ha ▸ hdist_min X (dist (f X) + 1) ⟨b', h2⟩
    omega
  let dualPre : ∀ {X : C},
      { p : X ≅ daggerObj X // p.hom ≫ daggerMap p.inv = (involutorIso X).hom } →
      { q : daggerObj X ≅ daggerObj (daggerObj X) //
        q.hom ≫ daggerMap q.inv = (involutorIso (daggerObj X)).hom } :=
    fun {X} hp ↦
      let P : PreUnitaryObj C := ⟨X, hp.1, hp.2⟩
      ⟨(PreUnitaryObj.dual P).iso, (PreUnitaryObj.dual P).preUnitary⟩
  let transportIso : ∀ {A B : C}, A = B →
      { p : A ≅ daggerObj A // p.hom ≫ daggerMap p.inv = (involutorIso A).hom } →
      { p : B ≅ daggerObj B // p.hom ≫ daggerMap p.inv = (involutorIso B).hom } := by
    intro A B hAB hp
    subst hAB
    exact hp
  let dualIter (r : C) : ∀ (b : ℕ),
      { p : f^[b] r ≅ daggerObj (f^[b] r) //
        p.hom ≫ daggerMap p.inv = (involutorIso (f^[b] r)).hom } :=
    Nat.rec (base r) (fun k prev ↦
      transportIso (Function.iterate_succ_apply' f k r).symm (dualPre prev))
  let buildIso : ℕ → ∀ (X : C),
      { p : X ≅ daggerObj X // p.hom ≫ daggerMap p.inv = (involutorIso X).hom } :=
    Nat.rec
      (fun X ↦
        if h : ∃ b : ℕ, X = f^[b] (rep X) then
          let b := Nat.find h
          let hb : f^[b] (rep X) = X := (Nat.find_spec h).symm
          transportIso hb (dualIter (rep X) b)
        else
          base X)
      (fun _ prevFn X ↦
        let prev := prevFn (f X)
        let pb := pullbackPreUnitaryIso X prev.1 prev.2
        ⟨pb.1, pb.2.2⟩)
  let isoAt : ∀ X : C, X ≅ daggerObj X := fun X ↦ (buildIso (dist X) X).1
  have hiso_dag : ∀ X : C, (isoAt (daggerObj X)).hom = daggerMap (isoAt X).inv := by
    intro X
    cases hdist : dist X with
    | zero =>
      have h0' : dist (f X) = 0 := hdist_zero_succ X hdist
      have hex₁ : ∃ b : ℕ, X = f^[b] (rep X) := by
        rcases hdist_spec X with ⟨b, hb⟩
        rw [hdist] at hb
        exact ⟨b, hb⟩
      have hex₂ : ∃ b : ℕ, f X = f^[b] (rep (f X)) := by
        rcases hdist_spec (f X) with ⟨b, hb⟩
        rw [h0'] at hb
        exact ⟨b, hb⟩
      let b₁ := Nat.find hex₁
      let b₂ := Nat.find hex₂
      have hb₁ : X = f^[b₁] (rep X) := Nat.find_spec hex₁
      have hb₂ : f X = f^[b₂] (rep (f X)) := Nat.find_spec hex₂
      have hrep : rep (f X) = rep X := hrep_eq X
      have hb_eq : b₂ = b₁ + 1 := by
        apply hinj_iter (rep X)
        calc f^[b₂] (rep X) = f^[b₂] (rep (f X)) := congrArg (fun z ↦ f^[b₂] z) hrep.symm
          _ = f X := hb₂.symm
          _ = f (f^[b₁] (rep X)) := congrArg f hb₁
          _ = f^[b₁ + 1] (rep X) := (Function.iterate_succ_apply' f b₁ (rep X)).symm
      have h1 : buildIso (dist X) X = transportIso hb₁.symm (dualIter (rep X) b₁) := by
        rw [hdist]
        change (if h : ∃ b : ℕ, X = f^[b] (rep X) then
          transportIso (Nat.find_spec h).symm (dualIter (rep X) (Nat.find h)) else base X) = _
        split_ifs
        rfl
      have h2 : buildIso (dist (f X)) (f X) =
          transportIso hb₂.symm (dualIter (rep (f X)) b₂) := by
        rw [h0']
        change (if h : ∃ b : ℕ, f X = f^[b] (rep (f X)) then
          transportIso (Nat.find_spec h).symm (dualIter (rep (f X)) (Nat.find h)) else
          base (f X)) = _
        split_ifs
        rfl
      have htr : ∀ {A B : C} (h₁ : B = A) (h₂ : A = B)
          (p : { q : A ≅ daggerObj A // q.hom ≫ daggerMap q.inv = (involutorIso A).hom }),
          (transportIso h₁ (transportIso h₂ p)).1.hom = p.1.hom := by
        intro A B h₁ h₂ p
        subst h₁
        cases h₂
        rfl
      have hdual_eq : ∀ (r : C) (k : ℕ) (hY₂ : f^[k + 1] r = daggerObj (f^[k] r)),
          (transportIso hY₂ (dualIter r (k + 1))).1.hom =
            daggerMap (dualIter r k).1.inv := fun r k hY₂ ↦
        htr hY₂ (Function.iterate_succ_apply' f k r).symm (dualPre (dualIter r k))
      have hgen : ∀ (r₁ r₂ : C) (hr : r₁ = r₂) (k₁ k₂ : ℕ) (hk : k₂ = k₁ + 1)
          (Y₁ : C) (hY₁ : f^[k₁] r₁ = Y₁) (hY₂ : f^[k₂] r₂ = daggerObj Y₁),
          (transportIso hY₂ (dualIter r₂ k₂)).1.hom =
            daggerMap (transportIso hY₁ (dualIter r₁ k₁)).1.inv := by
        intro r₁ r₂ hr k₁ k₂ hk Y₁ hY₁ hY₂
        subst hr hk hY₁
        exact hdual_eq r₁ k₁ hY₂
      dsimp only [isoAt]
      change (buildIso (dist (f X)) (f X)).1.hom = daggerMap (buildIso (dist X) X).1.inv
      rw [h1, h2]
      exact hgen (rep X) (rep (f X)) hrep.symm b₁ b₂ hb_eq X hb₁.symm hb₂.symm
    | succ k =>
      have hk' : dist (f X) = k := hdist_succ X k hdist
      dsimp only [isoAt]
      change (buildIso (dist (f X)) (f X)).1.hom = daggerMap (buildIso (dist X) X).1.inv
      rw [hdist, hk']
      exact (pullbackPreUnitaryIso X (buildIso k (f X)).1 (buildIso k (f X)).2).2.1.symm
  exact
    { unitaryIso := isoAt
      unitaryIso_daggerObj := hiso_dag
      unitaryIso_comp_daggerObj := fun X ↦ by
        rw [hiso_dag X]
        exact (buildIso (dist X) X).2 }

/-- **Example 3.2(2) on `FGModuleCat K` under ZFC acyclicity** (`ACT2026-main.tex:L328`): under
the set-theoretic foundation property that iterating `daggerObj` (`V ↦ V*`) has no finite cycles,
`(FGModuleCat.{u} K, FGModuleCat.involutiveCategory K)` itself admits a direct `UnitaryCategory`
instance constructed from basis-induced dual isomorphisms `FGModuleCat.basisDualIso`. (In Lean's
type theory without set-theoretic foundation on `Type u`, `V = FGModuleCatDual K V` is
unprovable, and in non-well-founded models with `V = V*` and non-square `ι_V` no `UnitaryCategory`
instance exists on `FGModuleCat K`.) -/
@[instance_reducible]
noncomputable def FGModuleCat.unitaryCategoryOfAcyclic (K : Type u) [Field K]
    (hAcyclic : ∀ (n : ℕ) (V : FGModuleCat.{u} K), 0 < n →
      ((@daggerObj (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K))^[n] V) ≠ V) :
    @UnitaryCategory (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) :=
  let _ : InvolutiveCategory (FGModuleCat.{u} K) := FGModuleCat.involutiveCategory K
  unitaryCategoryOfPreUnitaryOfAcyclic
    (fun V ↦
      let P := @FGModuleCat.basisPreUnitaryObj K _ V (Module.Basis.ofVectorSpaceIndex K V)
        inferInstance (Classical.decEq _) (Module.Basis.ofVectorSpace K V)
      ⟨P.iso, P.preUnitary⟩)
    hAcyclic

/-- **Example 3.2(2)** (`ACT2026-main.tex:L328`): choosing a vector-space basis for every
`V : FGModuleCat K` makes the forgetful functor from the unitary category
`PreUnitaryObj (FGModuleCat K)` to `FGModuleCat K` an equivalence of categories. -/
noncomputable def example322FGModuleCatPreUnitaryEquiv (K : Type u) [Field K] :
    @PreUnitaryObj (FGModuleCat.{u} K) _ (FGModuleCat.involutiveCategory K) ≌
      FGModuleCat.{u} K := by
  let _ : InvolutiveCategory (FGModuleCat.{u} K) := FGModuleCat.involutiveCategory K
  let liftObj : FGModuleCat.{u} K → PreUnitaryObj (FGModuleCat.{u} K) := fun V ↦
    @FGModuleCat.basisPreUnitaryObj K _ V (Module.Basis.ofVectorSpaceIndex K V)
      inferInstance (Classical.decEq _) (Module.Basis.ofVectorSpace K V)
  exact
    { functor := (PreUnitaryObj.forgetFunctor (FGModuleCat.{u} K)).toFunctor
      inverse :=
        { obj := liftObj
          map := fun {X Y} f ↦ (f : liftObj X ⟶ liftObj Y) }
      unitIso := NatIso.ofComponents (fun X ↦
        { hom := (𝟙 X.obj : X ⟶ liftObj X.obj)
          inv := (𝟙 X.obj : liftObj X.obj ⟶ X)
          hom_inv_id := Category.comp_id (𝟙 X.obj)
          inv_hom_id := Category.comp_id (𝟙 X.obj) }) (fun _ ↦ rfl)
      counitIso := NatIso.ofComponents (fun V ↦ Iso.refl V) (fun _ ↦ rfl)
      functor_unitIso_comp := fun X ↦ Category.comp_id (𝟙 X.obj) }

/-- **Example 3.2(2) basis-dependence witness** (`ACT2026-main.tex:L328`): on `ℚ¹`, rescaling the
unit basis `1` by `2` yields a genuinely distinct pre-unitary isomorphism `ℚ¹ ≅ (ℚ¹)*`, showing
that the basis-induced unitary structure is not canonical. -/
theorem example3_2_2_fgModuleCat_basis_dependence :
    let V : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
    let b₁ : Module.Basis Unit ℚ V := Module.Basis.singleton Unit ℚ
    let b₂ : Module.Basis Unit ℚ V :=
      b₁.map (LinearEquiv.smulOfNeZero ℚ ℚ (2 : ℚ) (by norm_num))
    (FGModuleCat.basisDualIso b₁).hom ≠ (FGModuleCat.basisDualIso b₂).hom := by
  intro V b₁ b₂ heq
  have hlin : b₁.toDual = b₂.toDual :=
    congrArg (fun f : V ⟶ _root_.FGModuleCat.FGModuleCatDual ℚ V ↦ f.hom.hom) heq
  have hval : (b₁.toDual (1 : ℚ)) (1 : ℚ) = (b₂.toDual (1 : ℚ)) (1 : ℚ) :=
    congrArg (fun g : V →ₗ[ℚ] Module.Dual ℚ V ↦ (g (1 : ℚ)) (1 : ℚ)) hlin
  have hb₁ : b₁ () = (1 : ℚ) := Module.Basis.singleton_apply Unit ℚ ()
  have hb₂ : b₂ () = (2 : ℚ) := by
    change (2 : ℚ) • b₁ () = 2
    rw [hb₁, smul_eq_mul, mul_one]
  have h1 : (b₁.toDual (1 : ℚ)) (1 : ℚ) = 1 := by
    have h1' : (b₁.toDual (b₁ ())) (b₁ ()) = 1 := by
      rw [b₁.toDual_apply]
      simp
    rwa [hb₁] at h1'
  have h2 : (b₂.toDual (2 : ℚ)) (2 : ℚ) = 1 := by
    have h2' : (b₂.toDual (b₂ ())) (b₂ ()) = 1 := by
      rw [b₂.toDual_apply]
      simp
    rwa [hb₂] at h2'
  have h2_scaled : (b₂.toDual (2 : ℚ)) (2 : ℚ) = 4 * (b₂.toDual (1 : ℚ)) (1 : ℚ) := by
    have ha : (2 : ℚ) = (2 : ℚ) • (1 : ℚ) := by norm_num
    have hstep₁ : (b₂.toDual (2 : ℚ)) (2 : ℚ) = (2 : ℚ) * (b₂.toDual (1 : ℚ)) (2 : ℚ) := by
      conv_lhs =>
        arg 1
        rw [ha]
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hstep₂ : (b₂.toDual (1 : ℚ)) (2 : ℚ) = (2 : ℚ) * (b₂.toDual (1 : ℚ)) (1 : ℚ) := by
      conv_lhs =>
        arg 2
        rw [ha]
      rw [map_smul, smul_eq_mul]
    rw [hstep₁, hstep₂]
    ring
  rw [h1] at hval
  linarith

/-- **Example 3.2(3)** (`ACT2026-main.tex:L330`): the posetal category `(ℤ, ≤)` with negation
(`Int.instInvolutiveCategory`) is a non-unitary involutive category (`IsEmpty (UnitaryCategory ℤ)`).
-/
theorem example3_2_3_int_isEmpty_unitaryCategory : IsEmpty (UnitaryCategory ℤ) := by
  refine ⟨fun inst ↦ ?_⟩
  let φ1 : (1 : ℤ) ≅ (-1 : ℤ) := @unitaryIso ℤ _ _ inst 1
  have hle₁ : (1 : ℤ) ≤ -1 := leOfHom φ1.hom
  omega

/-! ### 3. Unitary functors, Lemma 3.5, Lemma 3.6, and Example 3.7 (`L335-L398`) -/

/-- **Definition 3.3 & Remark 3.4(1)** (`ACT2026-main.tex:L335-L345`): for any unitary functor
`(F, γ)`, the unitary structure determines `γ_X = F(φ_X⁻¹) ≫ φ_{F(X)}`. -/
theorem remark3_4_1_preservator_eq_of_isUnitary {C : Type u₁} [Category.{v₁} C]
    [InvolutiveCategory C] [UnitaryCategory C] {D : Type u₂} [Category.{v₂} D]
    [InvolutiveCategory D] [UnitaryCategory D] {F : InvolutiveFunctor C D} (hF : F.IsUnitary)
    (X : C) :
    (F.preservatorIso X).hom =
      F.toFunctor.map (unitaryIso X).inv ≫ (unitaryIso (F.toFunctor.obj X)).hom :=
  InvolutiveFunctor.preservator_eq_of_isUnitary hF X

/-- **Remark 3.4(2)** (`ACT2026-main.tex:L345-L346`): for a unitary functor between strict dagger
categories, the preservator component at every object `X` is the identity (`eqToHom`). -/
theorem remark3_4_2_dagger_preservator_eq_id {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] (F : UnitaryFunctor C D) (X : C) :
    (F.toInvolutiveFunctor.preservatorIso X).hom = 𝟙 (F.toInvolutiveFunctor.toFunctor.obj X) :=
  (InvolutiveFunctor.isUnitary_dagger_iff F.toInvolutiveFunctor).mp F.isUnitary X

/-- Canonical equivalence between strict dagger functors and unitary functors between strict
dagger categories (**Lemma 3.5(i)**, `UnitaryFunctor.equivDaggerFunctor`). -/
abbrev lemma35DaggerFunctorEquivUnitaryFunctor (C : Type u₁) [DaggerCategory.{v₁} C]
    (D : Type u₂) [DaggerCategory.{v₂} D] :
    DaggerFunctor C D ≃ UnitaryFunctor C D :=
  UnitaryFunctor.equivDaggerFunctor C D

/-- **Lemma 3.5** (`ACT2026-main.tex:L349-L357`):
(i) every unitary functor `F : UnitaryFunctor C D` between strict dagger categories is a strict
involutive functor (its preservator components are identities `(preservatorIso X).hom = 𝟙 _`)
whose underlying functor preserves the dagger on morphisms
(`F.toInvolutiveFunctor.toFunctor.IsDagger`, with `F(X†) = F(X)†` on objects), and
(ii) a unitary functor is uniquely determined by its underlying functor `F : C ⥤ D`. -/
theorem lemma3_5_unitaryFunctor_properties {C : Type u₁} [DaggerCategory.{v₁} C]
    {D : Type u₂} [DaggerCategory.{v₂} D] :
    (∀ (F : UnitaryFunctor C D),
      (∀ X : C, (F.toInvolutiveFunctor.preservatorIso X).hom =
          𝟙 (F.toInvolutiveFunctor.toFunctor.obj X)) ∧
        F.toInvolutiveFunctor.toFunctor.IsDagger) ∧
      ∀ {U₁ : Type u₁} [Category.{v₁} U₁] [InvolutiveCategory U₁] [UnitaryCategory U₁]
        {U₂ : Type u₂} [Category.{v₂} U₂] [InvolutiveCategory U₂] [UnitaryCategory U₂]
        (G₁ G₂ : UnitaryFunctor U₁ U₂),
        G₁.toInvolutiveFunctor.toFunctor = G₂.toInvolutiveFunctor.toFunctor → G₁ = G₂ :=
  ⟨fun F ↦
    ⟨fun X ↦ remark3_4_2_dagger_preservator_eq_id F X,
      InvolutiveFunctor.toFunctor_isDagger_of_isUnitary F.isUnitary⟩,
    fun _ _ h ↦ UnitaryFunctor.ext_toFunctor h⟩

/-- **Lemma 3.6** (`ACT2026-main.tex:L360-L369`): unitary categories, unitary functors, and achiral
transformations form a strict 2-category (`UnitaryCat` equipped with `Bicategory.Strict`). -/
theorem lemma3_6_unitaryCat_strictTwoCategory :
    ∀ {U₁ U₂ U₃ U₄ : UnitaryCat.{v, u}} (F : U₁ ⟶ U₂) (G : U₂ ⟶ U₃) (H : U₃ ⟶ U₄),
      𝟙 U₁ ≫ F = F ∧ F ≫ 𝟙 U₂ = F ∧ (F ≫ G) ≫ H = F ≫ (G ≫ H) :=
  fun F G H ↦ ⟨Bicategory.Strict.id_comp F, Bicategory.Strict.comp_id F,
    Bicategory.Strict.assoc F G H⟩

/-- **Example 3.7(1a)** (`ACT2026-main.tex:L384`): in a strict dagger category `C`, an isomorphism
`h : X ≅ X` defines a pre-unitary object `(X, h)` iff `h` is Hermitian (`h.hom = h.hom†`). -/
theorem example3_7_1_dagger_preUnitary_iff_hermitian {C : Type u} [DaggerCategory.{v} C]
    {X : C} (h : X ≅ X) :
    (h.hom ≫ daggerMap h.inv = (involutorIso X).hom) ↔ h.hom = (h.hom)† := by
  change h.hom ≫ (h.inv)† = 𝟙 X ↔ h.hom = (h.hom)†
  constructor
  · intro hpre
    apply (cancel_mono (h.inv)†).mp
    rw [hpre, ← DaggerCategory.dagger_comp, h.inv_hom_id, DaggerCategory.dagger_id]
  · intro hherm
    rw [hherm, ← DaggerCategory.dagger_comp, h.inv_hom_id, DaggerCategory.dagger_id]

/-- Full and faithful embedding `X ↦ (X, Iso.refl X)` of a strict dagger category `C` into
`PreUnitaryObj C` (`Example 3.7(1)`, `ACT2026-main.tex:L384`). -/
def example371DaggerEmbedding (C : Type u) [DaggerCategory.{v} C] :
    C ⥤ PreUnitaryObj C :=
  (PreUnitaryObj.ofUnitaryFunctor C).toInvolutiveFunctor.toFunctor

/-- **Example 3.7(1b)** (`ACT2026-main.tex:L384`): `example371DaggerEmbedding C` is full and
faithful, while `PreUnitaryObj (MatObj ℚ)` is not strictly involutive (`(⟨1⟩, 2)† = (⟨1⟩, 1/2)`). -/
theorem example3_7_1_dagger_full_embedding (C : Type u) [DaggerCategory.{v} C] :
    Nonempty (example371DaggerEmbedding C).FullyFaithful ∧
      ¬ IsStrictInvolutive (PreUnitaryObj (MatObj ℚ)) := by
  refine ⟨⟨{ preimage := fun {_ _} f ↦ f }⟩, fun _ ↦ ?_⟩
  let _ : DaggerCategory (MatObj ℚ) := MatObj.commDaggerCategory ℚ
  let twoMat : (⟨1⟩ : MatObj ℚ) ⟶ ⟨1⟩ := Matrix.of fun _ _ ↦ (2 : ℚ)
  let halfMat : (⟨1⟩ : MatObj ℚ) ⟶ ⟨1⟩ := Matrix.of fun _ _ ↦ (2⁻¹ : ℚ)
  have hmul : twoMat ≫ halfMat = 𝟙 (⟨1⟩ : MatObj ℚ) :=
    Matrix.ext fun i j ↦ by
      fin_cases i
      fin_cases j
      change ∑ _ : Fin 1, (2 : ℚ) * (2⁻¹ : ℚ) = 1
      simp
  have hmul' : halfMat ≫ twoMat = 𝟙 (⟨1⟩ : MatObj ℚ) :=
    Matrix.ext fun i j ↦ by
      fin_cases i
      fin_cases j
      change ∑ _ : Fin 1, (2⁻¹ : ℚ) * (2 : ℚ) = 1
      simp
  let P : PreUnitaryObj (MatObj ℚ) :=
    { obj := ⟨1⟩
      iso := { hom := twoMat, inv := halfMat, hom_inv_id := hmul, inv_hom_id := hmul' }
      preUnitary := by
        change twoMat ≫ Matrix.transpose halfMat = 𝟙 (⟨1⟩ : MatObj ℚ)
        have ht : Matrix.transpose halfMat = halfMat := Matrix.ext fun _ _ ↦ rfl
        rw [ht]
        exact hmul }
  have hdag : daggerObj P = P := IsStrictInvolutive.daggerObj_eq P
  have hiso : (daggerObj P).iso = P.iso := eq_of_heq (PreUnitaryObj.mk.inj hdag).2
  have h00 := congrArg (fun φ : (⟨1⟩ : MatObj ℚ) ≅ ⟨1⟩ ↦ φ.hom 0 0) hiso
  change (2⁻¹ : ℚ) = (2 : ℚ) at h00
  norm_num at h00

/-- **Example 3.7(2)** (`ACT2026-main.tex:L385`): a symmetric reflexive graph `G : SRGraph.{u}`
admits a pre-unitary structure `h : G ≅ G†` with `h ≫ (h⁻¹)† = ι_G` if and only if `G.Carrier` has
at most one vertex (`Subsingleton G.Carrier`, i.e. the empty graph or a singleton graph). -/
theorem example3_7_2_srGraph_preUnitary_iff_subsingleton (G : SRGraph.{u}) :
    (∃ h : G ≅ daggerObj G, h.hom ≫ daggerMap h.inv = (involutorIso G).hom) ↔
      Subsingleton G.Carrier := by
  constructor
  · rintro ⟨h, hpre⟩
    refine ⟨fun a b ↦ ?_⟩
    by_contra hab
    let e : G.Carrier ≃ G.Carrier := h.hom.toEquiv
    have he2 : ∀ x : G.Carrier, e (e x) = x := fun x ↦
      have hp : h.inv.toEquiv.symm (e x) = x :=
        congrArg (fun f : G ⟶ daggerObj (daggerObj G) ↦ f.toEquiv x) hpre
      have hsymm : h.inv.toEquiv.symm (e x) = e (e x) :=
        h.inv.toEquiv.injective
          ((h.inv.toEquiv.apply_symm_apply (e x)).trans
            (congrArg (fun f : G ⟶ G ↦ f.toEquiv (e x)) h.hom_inv_id).symm)
      hsymm.symm.trans hp
    have hfix : ∀ x : G.Carrier, e x = x := fun x ↦ by
      by_contra hne
      by_cases hrel : (x, e x) ∈ G.rel
      · have hmap := h.hom.map_rel hrel
        change (e x, e (e x)) ∉ G.rel ∨ e x = e (e x) at hmap
        rw [he2 x] at hmap
        rcases hmap with hnot | heq
        · exact hnot (G.isSymm.symm x (e x) hrel)
        · exact hne heq
      · have hcomp_rel : (x, e x) ∈ (daggerObj G).rel := Or.inl hrel
        have hback := h.inv.map_rel hcomp_rel
        have hsym : ∀ z : G.Carrier, h.inv.toEquiv z = e z := fun z ↦ by
          have hid := congrArg (fun f : G ⟶ G ↦ f.toEquiv (e z)) h.hom_inv_id
          change h.inv.toEquiv (e (e z)) = e z at hid
          rwa [he2 z] at hid
        rw [hsym x, hsym (e x), he2 x] at hback
        exact hrel (G.isSymm.symm (e x) x hback)
    by_cases hab_rel : (a, b) ∈ G.rel
    · have hmap := h.hom.map_rel hab_rel
      change (e a, e b) ∉ G.rel ∨ e a = e b at hmap
      rw [hfix a, hfix b] at hmap
      exact hmap.elim (fun hn ↦ hn hab_rel) hab
    · have hcomp_rel : (a, b) ∈ (daggerObj G).rel := Or.inl hab_rel
      have hback := h.inv.map_rel hcomp_rel
      have hsym : ∀ z : G.Carrier, h.inv.toEquiv z = z := fun z ↦ by
        have hid := congrArg (fun f : G ⟶ G ↦ f.toEquiv z) h.hom_inv_id
        change h.inv.toEquiv (e z) = z at hid
        rwa [hfix z] at hid
      rw [hsym a, hsym b] at hback
      exact hab_rel hback
  · intro hsub
    have hrel_dag : ∀ x y : G.Carrier, (x, y) ∈ (daggerObj G).rel := fun x y ↦
      Or.inr (Subsingleton.elim x y)
    have hrel_orig : ∀ x y : G.Carrier, (x, y) ∈ G.rel := fun x y ↦ by
      rw [Subsingleton.elim x y]
      exact G.isRefl.refl y
    let hom : G ⟶ daggerObj G := ⟨Equiv.refl G.Carrier, fun {_ _} _ ↦ hrel_dag _ _⟩
    let inv : daggerObj G ⟶ G := ⟨Equiv.refl G.Carrier, fun {_ _} _ ↦ hrel_orig _ _⟩
    refine ⟨{ hom := hom, inv := inv, hom_inv_id := rfl, inv_hom_id := rfl }, rfl⟩

/-- **Example 3.7(3a)** (`ACT2026-main.tex:L386`): on `(ℤ, ≤)` with negation, `PreUnitaryObj ℤ` is
the one-object discrete category at `0` (`Unique (PreUnitaryObj ℤ)` and `Unique (X ⟶ Y)`). -/
@[instance_reducible]
noncomputable def example373IntPreUnitaryUnique : Unique (PreUnitaryObj ℤ) where
  default :=
    { obj := (0 : ℤ)
      iso := Iso.refl (0 : ℤ)
      preUnitary := Subsingleton.elim _ _ }
  uniq X := by
    have hle₁ : X.obj ≤ -X.obj := leOfHom X.iso.hom
    have hle₂ : -X.obj ≤ X.obj := leOfHom X.iso.inv
    have hzero : X.obj = 0 := by omega
    cases X with
    | mk obj iso pre =>
      dsimp at hzero
      subst hzero
      congr

/-- The full subcategory `{n : ℤ | n ≠ 0}` of nonzero integers under the usual ordering
(`Example 3.7(3)`, `ACT2026-main.tex:L386`). -/
@[ext]
structure NonZeroInt : Type where
  /-- Underlying integer. -/
  val : ℤ
  /-- Nonzero witness. -/
  ne_zero : val ≠ 0

namespace NonZeroInt

instance instPreorder : Preorder NonZeroInt where
  le a b := a.val ≤ b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans

/-- Order-reversing negation involution on `NonZeroInt`. -/
@[expose, instance_reducible]
def involutiveCategory : InvolutiveCategory NonZeroInt :=
  Preorder.involutiveCategoryOfAntitone
    (fun a ↦ ⟨-a.val, neg_ne_zero.mpr a.ne_zero⟩)
    (fun a b (h : a.val ≤ b.val) ↦ Int.neg_le_neg h)
    (fun a ↦ NonZeroInt.ext (neg_neg a.val))

instance instInvolutiveCategory : InvolutiveCategory NonZeroInt :=
  involutiveCategory

@[simp]
theorem daggerObj_val (a : NonZeroInt) : (daggerObj a).val = -a.val :=
  rfl

end NonZeroInt

/-- **Example 3.7(3b)** (`ACT2026-main.tex:L386`): the involutive subcategory `NonZeroInt` of
nonzero integers has no pre-unitary objects (`IsEmpty (PreUnitaryObj NonZeroInt)`). -/
theorem example3_7_3_nonZeroInt_preUnitary_isEmpty : IsEmpty (PreUnitaryObj NonZeroInt) := by
  refine ⟨fun X ↦ ?_⟩
  have hle₁ : X.obj ≤ daggerObj X.obj := leOfHom X.iso.hom
  have hle₂ : daggerObj X.obj ≤ X.obj := leOfHom X.iso.inv
  change X.obj.val ≤ -X.obj.val at hle₁
  change -X.obj.val ≤ X.obj.val at hle₂
  have hzero : X.obj.val = 0 := by omega
  exact X.obj.ne_zero hzero

/-! ### 4. Section 4 & Appendix B: Inner product categories (`L406-L536, L836-L1011`) -/

/-- **Definition 4.1 & Definition B.1** (`ACT2026-main.tex:L410-L432, L839-L917`):
`[IP.1]`, `[IP.2](a)`, swapped `[IP.2](b)`, `[IP.3]`,
`[IP.4]`, and `[dual-IP]` hold in every `InnerProductCategory`. -/
theorem def4_1_innerProduct_axioms {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] :
    (∀ {A B X Y Z : C} (f : A ⟶ X) (g : B ⟶ X) (h : Y ⟶ A) (k : Z ⟶ B),
      innerProd (h ≫ f) (k ≫ g) = h ≫ innerProd f g ≫ daggerMap k) ∧
    (∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
      (involutorIso A).hom ≫ dualInnerProd (daggerMap f) (daggerMap g) = innerProd f g) ∧
    (∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
      (involutorIso B).hom ≫ daggerMap (innerProd f g) = innerProd g f) ∧
    (∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X) (h k : X ⟶ B),
      h ≫ g = 𝟙 X → innerProd f g ≫ dualInnerProd h k = f ≫ k) ∧
    (∀ {A X Z : C} (f : A ⟶ Z) (g : A ⟶ X) (h k : X ⟶ A),
      g ≫ h = 𝟙 A → dualInnerProd f g ≫ innerProd h k = daggerMap (k ≫ f)) :=
  ⟨fun f g h k ↦ innerProd_precomp h f k g,
    fun f g ↦ involutor_comp_dualInnerProd_dagger f g,
    fun f g ↦ involutor_comp_daggerMap_innerProd f g,
    fun f g h k hhg ↦ innerProd_comp_dualInnerProd f g h k hhg,
    fun f g h k hgh ↦ dualInnerProd_comp_innerProd f g h k hgh⟩

/-- **Lemma 4.2 & Lemma B.3** (`ACT2026-main.tex:L435-L442, L951-L987`): equivalence between
`((IP.2a ∨ IP.2b) ∧ IP.2c)` and `(IP.2a ∧ IP.2b)` for any cospan combinator on an achiral
involutive category. -/
theorem lemma4_2_double_dagger_inner_product_iff {C : Type u} [Category.{v} C]
    [InvolutiveCategory C] (ip : ∀ {A B X : C}, (A ⟶ X) → (B ⟶ X) → (A ⟶ daggerObj B)) :
    (((∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
          (involutorIso A).hom ≫ dualInnerProdFor ip (daggerMap f) (daggerMap g) = ip f g) ∨
        (∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
          (involutorIso B).hom ≫ daggerMap (ip f g) = ip g f)) ∧
      (∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
        ip (daggerMap (daggerMap f)) (daggerMap (daggerMap g)) =
          (involutorIso A).inv ≫ ip f g ≫ (involutorIso (daggerObj B)).hom)) ↔
    ((∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
        (involutorIso A).hom ≫ dualInnerProdFor ip (daggerMap f) (daggerMap g) = ip f g) ∧
      (∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
        (involutorIso B).hom ≫ daggerMap (ip f g) = ip g f)) :=
  ip2_equiv_double_dagger ip

/-- **Lemma 4.3 & Lemma B.2** (`ACT2026-main.tex:L446-L453, L919-L948`):
(i) `⟨h ≫ f | k ≫ g⟩^ι = f† ≫ ⟨h | k⟩^ι ≫ g`,
(ii) `⟨g† | f†⟩ = (⟨f | g⟩^ι)†`, and
(iii) `⟨f | g⟩† = ⟨g† | f†⟩^ι`. -/
theorem lemma4_3_inner_identities {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] :
    (∀ {A B X Y Z : C} (h : B ⟶ A) (k : B ⟶ X) (f : A ⟶ Y) (g : X ⟶ Z),
      dualInnerProd (h ≫ f) (k ≫ g) = daggerMap f ≫ dualInnerProd h k ≫ g) ∧
    (∀ {A B X : C} (f : X ⟶ A) (g : X ⟶ B),
      innerProd (daggerMap g) (daggerMap f) = daggerMap (dualInnerProd f g)) ∧
    (∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
      daggerMap (innerProd f g) = dualInnerProd (daggerMap g) (daggerMap f)) :=
  ⟨fun h k f g ↦ dualInnerProd_precomp h k f g,
    fun f g ↦ innerProd_dagger_dagger f g,
    fun f g ↦ daggerMap_innerProd f g⟩

/-- **Lemma 4.5** (`ACT2026-main.tex:L464-L491`): every unitary category carries a canonical inner
product `⟨f | g⟩ := f ≫ φ_X ≫ g†` whose dual inner product is `⟨h | k⟩^ι = h† ≫ φ_X⁻¹ ≫ k`. -/
theorem lemma4_5_unitary_to_innerProduct {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [UnitaryCategory C] {A B X : C} (f : A ⟶ X) (g : B ⟶ X) (h : X ⟶ A) (k : X ⟶ B) :
    let _ : InnerProductCategory C := UnitaryCategory.toInnerProductCategory C
    innerProd f g = f ≫ (unitaryIso X).hom ≫ daggerMap g ∧
      dualInnerProd h k = daggerMap h ≫ (unitaryIso X).inv ≫ k :=
  let _ : InnerProductCategory C := UnitaryCategory.toInnerProductCategory C
  ⟨rfl, UnitaryCategory.dualInnerProd_eq C h k⟩

/-- **Proposition 4.6** (`ACT2026-main.tex:L495-L513`): every inner product category carries a
canonical unitary structure `φ_A := ⟨𝟙 A | 𝟙 A⟩` with inverse `φ_A⁻¹ = ⟨𝟙 A | 𝟙 A⟩^ι`,
reconstructing `⟨f | g⟩ = f ≫ φ_X ≫ g†`. -/
theorem prop4_6_innerProduct_to_unitary {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B X : C} (f : A ⟶ X) (g : B ⟶ X) :
    let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
    (unitaryIso A).hom = innerProd (𝟙 A) (𝟙 A) ∧
      (unitaryIso A).inv = dualInnerProd (𝟙 A) (𝟙 A) ∧
      innerProd f g = f ≫ (unitaryIso X).hom ≫ daggerMap g :=
  let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
  ⟨rfl, rfl, InnerProductCategory.innerProd_eq_comp_ipUnitaryIso f g⟩

/-- **Redundancy of `[IP.2](b)`** (`ACT2026-main.tex:L515-L517`): `[IP.1]`, `[IP.2](a)`, `[IP.3]`,
and `[IP.4]` alone construct a full `InnerProductCategory` (deriving swapped `[IP.2](b)`). -/
@[instance_reducible]
def prop46IP2bRedundantOfIP2a {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    (ip : ∀ {A B X : C}, (A ⟶ X) → (B ⟶ X) → (A ⟶ daggerObj B))
    (precomp : ∀ {Y Z A B X : C} (h : Y ⟶ A) (f : A ⟶ X) (k : Z ⟶ B) (g : B ⟶ X),
      ip (h ≫ f) (k ≫ g) = h ≫ ip f g ≫ daggerMap k)
    (ip2a : ∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X),
      (involutorIso A).hom ≫ dualInnerProdFor ip (daggerMap f) (daggerMap g) = ip f g)
    (comp_dual : ∀ {A B X : C} (f : A ⟶ X) (g : B ⟶ X) (h k : X ⟶ B),
      h ≫ g = 𝟙 X → ip f g ≫ dualInnerProdFor ip h k = f ≫ k)
    (dual_comp : ∀ {A Z X : C} (f : A ⟶ Z) (g : A ⟶ X) (h k : X ⟶ A),
      g ≫ h = 𝟙 A → dualInnerProdFor ip f g ≫ ip h k = daggerMap (k ≫ f)) :
    InnerProductCategory C :=
  InnerProductCategory.ofIP2a ip precomp ip2a comp_dual dual_comp

/-- **Theorem 4.7** (`ACT2026-main.tex:L519-L525`): unitary structures and inner product structures
on an achiral involutive category `C` stand in canonical bijection
(`UnitaryCategory C ≃ InnerProductCategory C`). -/
def thm47UnitaryEquivInnerProduct (C : Type u) [Category.{v} C] [InvolutiveCategory C] :
    UnitaryCategory C ≃ InnerProductCategory C :=
  unitaryEquivInnerProduct C

/-- **Definition 4.4, Lemma 4.8 & Lemma B.4** (`ACT2026-main.tex:L455-L458, L528-L530, L989-L1010`):
for an involutive functor `(F, γ) : C → D` between inner product categories, general cospan
inner-product preservation, parallel-map inner-product preservation (`f, g : A ⟶ X`), and unitarity
`F.IsUnitary` are all equivalent. -/
theorem lemma4_8_innerProductPreserving_iff_isUnitary {C : Type u₁} [Category.{v₁} C]
    [InvolutiveCategory C] [InnerProductCategory C] {D : Type u₂} [Category.{v₂} D]
    [InvolutiveCategory D] [InnerProductCategory D] (F : InvolutiveFunctor C D) :
    let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
    let _ : UnitaryCategory D := InnerProductCategory.toUnitaryCategory D
    List.TFAE
      [F.PreservesInnerProduct,
       ∀ {A X : C} (f g : A ⟶ X),
         innerProd (F.toFunctor.map f) (F.toFunctor.map g) =
           F.toFunctor.map (innerProd f g) ≫ (F.preservatorIso A).hom,
       F.IsUnitary] := by
  let _ : UnitaryCategory C := InnerProductCategory.toUnitaryCategory C
  let _ : UnitaryCategory D := InnerProductCategory.toUnitaryCategory D
  tfae_have 1 → 2
  | h1 => fun f g ↦ h1 f g
  tfae_have 2 → 3
  | hpar => fun X ↦ by
      have h1 := hpar (𝟙 X) (𝟙 X)
      rw [F.toFunctor.map_id] at h1
      exact h1.symm
  tfae_have 3 → 1
  | hunit => (InvolutiveFunctor.preservesInnerProduct_iff_isUnitary F).mpr hunit
  tfae_finish

/-- Groupoid inner product formula `⟨x | y⟩ = x ≫ inv y` (`ACT2026-main.tex:L534`). -/
theorem sec4_groupoid_innerProd_eq_comp_inv {G : Type u} [Groupoid.{v} G] {A B Z : G}
    (x : A ⟶ Z) (y : B ⟶ Z) :
    let _ : DaggerCategory G := DaggerCategory.ofGroupoid G
    innerProd x y = x ≫ Groupoid.inv y :=
  rfl

/-- `RelCat` inner product formula `⟨R | S⟩ = R ≫ S†` (`ACT2026-main.tex:L534`). -/
@[simp]
theorem sec4_relCat_innerProd_eq_comp_dagger {X Y Z : RelCat.{u}} (R : X ⟶ Z) (S : Y ⟶ Z) :
    innerProd R S = R ≫ S† :=
  rfl

/-! ### 5. Section 4.1: Inner adjoints and strictification (`ACT2026-main.tex:L538-L630`) -/

/-- **Definition 4.9 & Lemma 4.10** (`ACT2026-main.tex:L541-L594`): every morphism `f : A ⟶ B` in an
inner product category admits a unique inner adjoint `f* := φ_B ≫ f† ≫ φ_A⁻¹`, satisfying (i)–(iv).
-/
theorem lemma4_10_innerAdjoint_existsUnique_and_laws {C : Type u} [Category.{v} C]
    [InvolutiveCategory C] [InnerProductCategory C] {A B : C} (f : A ⟶ B) :
    (∃! g : B ⟶ A, IsInnerAdjoint f g) ∧
      innerAdjoint f =
        (InnerProductCategory.ipUnitaryIso B).hom ≫ daggerMap f ≫
          (InnerProductCategory.ipUnitaryIso A).inv ∧
      (∀ {X Y : C} (x : X ⟶ A) (y : Y ⟶ B),
        innerProd (x ≫ f) y = innerProd x (y ≫ innerAdjoint f)) ∧
      (∀ {X Y : C} (x : X ⟶ B) (y : Y ⟶ A),
        innerProd (x ≫ innerAdjoint f) y = innerProd x (y ≫ f)) ∧
      innerAdjoint (innerAdjoint f) = f ∧
      innerAdjoint (𝟙 A) = 𝟙 A ∧
      ∀ {D : C} (g : B ⟶ D), innerAdjoint (f ≫ g) = innerAdjoint g ≫ innerAdjoint f :=
  ⟨existsUnique_isInnerAdjoint f,
    innerAdjoint_def f,
    fun x y ↦ isInnerAdjoint_innerAdjoint f x y,
    fun x y ↦ innerProd_comp_innerAdjoint_left f x y,
    innerAdjoint_innerAdjoint f,
    innerAdjoint_id A,
    fun g ↦ innerAdjoint_comp f g⟩

/-- **Proposition 4.11** (`ACT2026-main.tex:L601-L622`): the adjoint-involution
`(AdjointDagger C, (-)^*)` is a strict `DaggerCategory` isomorphic as an inner product category to
`C` via `V_C = (Id, φ⁻¹)` and `V_C⁻¹ = (Id, φ)`. -/
theorem prop4_11_adjointDagger_category (C : Type u) [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] :
    (InnerProductCategory.toAdjointDagger C).comp (InnerProductCategory.fromAdjointDagger C) =
        InnerProductFunctor.id C ∧
      (InnerProductCategory.fromAdjointDagger C).comp (InnerProductCategory.toAdjointDagger C) =
        InnerProductFunctor.id (AdjointDagger C) :=
  ⟨InnerProductCategory.toAdjointDagger_comp_fromAdjointDagger C,
    InnerProductCategory.fromAdjointDagger_comp_toAdjointDagger C⟩

/-- **Proposition 4.12** (`ACT2026-main.tex:L625-L630`): strictification induces both an
equivalence of 1-categories `UnitaryCat ≌ DaggerTwoCat` and a biequivalence of 2-categories
`TauCeti.Biequivalence UnitaryCat DaggerTwoCat`. -/
noncomputable def prop412UnitaryBiequivalenceDaggerTwoCat :
    (UnitaryCat.{v, u} ≌ DaggerTwoCat.{v, u}) ×
      TauCeti.Biequivalence UnitaryCat.{v, u} DaggerTwoCat.{v, u} :=
  (UnitaryCat.catEquivDaggerTwoCat, UnitaryCat.biequivalenceDaggerTwoCat)

/-! ### 6. Section 4.2 & Appendix B.5: Special maps and strict-separation witnesses (`L634-L785`) -/

/-- **Definition 4.13 & Lemma 4.14** (`ACT2026-main.tex:L638-L661`): equivalent characterizations of
an isometry `h : X ⟶ Y` in an inner product category. -/
theorem lemma4_14_isometry_tfae {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X Y : C} (h : X ⟶ Y) :
    List.TFAE
      [IsInnerIsometry h,
       h ≫ (InnerProductCategory.ipUnitaryIso Y).hom ≫ daggerMap h =
         (InnerProductCategory.ipUnitaryIso X).hom,
       h ≫ innerAdjoint h = 𝟙 X] := by
  tfae_have 1 ↔ 2 := isInnerIsometry_iff_conj_unitaryIso h
  tfae_have 1 ↔ 3 := isInnerIsometry_iff_comp_innerAdjoint h
  tfae_finish

/-- **Lemma 4.15 & Definition 4.16** (`ACT2026-main.tex:L665-L693`): equivalent characterizations of
unitarity for an isomorphism `h : X ≅ Y`. -/
theorem lemma4_15_unitary_iso_tfae {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X Y : C} (h : X ≅ Y) :
    List.TFAE
      [IsInnerIsometry h.hom ∧ IsInnerIsometry (innerAdjoint h.hom),
       IsInnerIsometry h.hom ∨ IsInnerIsometry h.inv,
       daggerMap h.hom =
         (InnerProductCategory.ipUnitaryIso Y).inv ≫ h.inv ≫
           (InnerProductCategory.ipUnitaryIso X).hom,
       h.hom =
         (InnerProductCategory.ipUnitaryIso X).hom ≫ daggerMap h.inv ≫
           (InnerProductCategory.ipUnitaryIso Y).inv,
       h.inv = innerAdjoint h.hom] :=
  isInnerIsometry_iso_tfae h

/-- **Lemma 4.17** (`ACT2026-main.tex:L695-L728`):
(i) `f` is unitary iff `f†` is unitary,
(ii) `φ_A` is an isometry (hence unitary), and
(iii) `ι_A` is an isometry (hence unitary). -/
theorem lemma4_17_unitary_map_properties {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A X : C} (f : A ⟶ X) :
    (IsInnerUnitary f ↔ IsInnerUnitary (daggerMap f)) ∧
      IsInnerIsometry (InnerProductCategory.ipUnitaryIso A).hom ∧
      IsInnerIsometry (involutorIso A).hom ∧
      IsInnerUnitary (InnerProductCategory.ipUnitaryIso A).hom ∧
      IsInnerUnitary (involutorIso A).hom :=
  ⟨isInnerUnitary_daggerMap_iff f,
    isInnerIsometry_ipUnitaryIso A,
    isInnerIsometry_involutorIso A,
    isInnerUnitary_ipUnitaryIso A,
    isInnerUnitary_involutorIso A⟩

/-- **Definition 4.18 & Lemma 4.19** (`ACT2026-main.tex:L731-L749`): equivalent characterizations
of a Hermitian endomorphism `a : X ⟶ X`. -/
theorem lemma4_19_hermitian_tfae {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {X : C} (a : X ⟶ X) :
    List.TFAE
      [IsInnerHermitian a,
       a ≫ (InnerProductCategory.ipUnitaryIso X).hom =
         (InnerProductCategory.ipUnitaryIso X).hom ≫ daggerMap a,
       a = innerAdjoint a] := by
  tfae_have 1 ↔ 2 := isInnerHermitian_iff_comm_unitaryIso a
  tfae_have 1 ↔ 3 := isInnerHermitian_iff_eq_innerAdjoint a
  tfae_finish

/-- **Definition 4.20 & Remark 4.21** (`ACT2026-main.tex:L751-L760`): in a strict `DaggerCategory`,
inner positivity `IsInnerPositive f` coincides with `∃ Y (q : X ⟶ Y), f = q ≫ q†`. -/
theorem remark4_21_positive_in_daggerCategory {C : Type u} [DaggerCategory.{v} C] {X : C}
    (f : X ⟶ X) :
    IsInnerPositive f ↔ ∃ (Y : C) (q : X ⟶ Y), f = q ≫ q† :=
  isInnerPositive_dagger_iff f

/-- **Lemma 4.22 & Lemma B.5** (`ACT2026-main.tex:L762-L770, L1015-L1039`): every Hermitian
endomorphism is normal, and every unitary endomorphism is normal. -/
theorem lemma4_22_hermitian_and_unitary_imp_normal {C : Type u} [Category.{v} C]
    [InvolutiveCategory C] [InnerProductCategory C] {X : C} (a : X ⟶ X) :
    (IsInnerHermitian a → IsInnerNormal a) ∧ (IsInnerUnitary a → IsInnerNormal a) :=
  ⟨fun ha ↦ ha.isInnerNormal, fun hu ↦ hu.isInnerNormal⟩

/-- Non-vacuity and strict separation in `MatObj ℂ`: the first-coordinate inclusion
`[1, 0] : ⟨1⟩ ⟶ ⟨2⟩` is an isometry (`IsInnerIsometry`) that is not unitary (`¬ IsInnerUnitary`).
-/
theorem matObj_isometry_not_unitary :
    ∃ h : (⟨1⟩ : MatObj ℂ) ⟶ ⟨2⟩, IsInnerIsometry h ∧ ¬ IsInnerUnitary h := by
  let h : (⟨1⟩ : MatObj ℂ) ⟶ ⟨2⟩ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℂ) else 0
  refine ⟨h, ?_, ?_⟩
  · rw [isInnerIsometry_iff_comp_innerAdjoint, DaggerCategory.innerAdjoint_eq]
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    change ∑ k : Fin 2, h 0 k * star (h 0 k) = 1
    rw [Fin.sum_univ_two]
    simp [h]
  · rintro ⟨⟨g, _, hgh⟩, _⟩
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hgh
    change ∑ k : Fin 1, g 1 k * h k 1 = 1 at h11
    simp [h] at h11

/-- Strict separation in `MatObj ℂ`: `-2 : ⟨1⟩ ⟶ ⟨1⟩` is Hermitian (hence normal) and neither
positive (`¬ IsInnerPositive`, since `(q * qᴴ) 0 0` has nonnegative real part) nor unitary. -/
theorem matObj_hermitian_not_positive_not_unitary :
    ∃ a : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩,
      IsInnerHermitian a ∧ IsInnerNormal a ∧ ¬ IsInnerPositive a ∧ ¬ IsInnerUnitary a := by
  let a : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩ := Matrix.of fun _ _ ↦ (-2 : ℂ)
  have ha : IsInnerHermitian a := by
    rw [isInnerHermitian_iff_eq_innerAdjoint, DaggerCategory.innerAdjoint_eq]
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    simp [a]
  refine ⟨a, ha, ha.isInnerNormal, ?_, ?_⟩
  · rintro ⟨Y, q, hq⟩
    let reHom : ℂ →+ ℝ := AddMonoidHom.mk' Complex.re Complex.add_re
    have hre := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ reHom (M 0 0)) hq
    change (-2 : ℝ) = reHom (∑ k : Fin Y.dim, q 0 k * star (q 0 k)) at hre
    rw [map_sum] at hre
    have hnonneg : (0 : ℝ) ≤ ∑ k : Fin Y.dim, reHom (q 0 k * star (q 0 k)) :=
      Finset.sum_nonneg fun k _ ↦ by
        change (0 : ℝ) ≤ Complex.re (q 0 k * star (q 0 k))
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
          sub_neg_eq_add]
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    linarith
  · rintro ⟨_, hisom⟩
    rw [isInnerIsometry_iff_comp_innerAdjoint, DaggerCategory.innerAdjoint_eq] at hisom
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ Complex.re (M 0 0)) hisom
    change Complex.re (∑ _ : Fin 1, (-2 : ℂ) * star (-2 : ℂ)) = 1 at h00
    simp at h00
    norm_num at h00

/-- Strict separation in `MatObj ℂ`: `I : ⟨1⟩ ⟶ ⟨1⟩` is unitary (hence normal) but not Hermitian. -/
theorem matObj_unitary_not_hermitian :
    ∃ u : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩,
      IsInnerUnitary u ∧ IsInnerNormal u ∧ ¬ IsInnerHermitian u := by
  let u : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩ := Matrix.of fun _ _ ↦ Complex.I
  let uInv : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩ := Matrix.of fun _ _ ↦ -Complex.I
  have hu_iso : IsIso u :=
    ⟨uInv,
      Matrix.ext fun i j ↦ by
        fin_cases i
        fin_cases j
        change ∑ _ : Fin 1, Complex.I * (-Complex.I) = 1
        simp,
      Matrix.ext fun i j ↦ by
        fin_cases i
        fin_cases j
        change ∑ _ : Fin 1, (-Complex.I) * Complex.I = 1
        simp⟩
  have hu_isom : IsInnerIsometry u := by
    rw [isInnerIsometry_iff_comp_innerAdjoint, DaggerCategory.innerAdjoint_eq]
    apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    change ∑ _ : Fin 1, Complex.I * star Complex.I = 1
    simp
  have hu : IsInnerUnitary u := ⟨hu_iso, hu_isom⟩
  refine ⟨u, hu, hu.isInnerNormal, fun hh ↦ ?_⟩
  rw [isInnerHermitian_iff_eq_innerAdjoint, DaggerCategory.innerAdjoint_eq] at hh
  have him := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ Complex.im (M 0 0)) hh
  change Complex.im Complex.I = Complex.im (star Complex.I) at him
  simp at him
  norm_num at him

/-- Strict separation in `MatObj ℂ`: `1 + I : ⟨1⟩ ⟶ ⟨1⟩` is normal (`IsInnerNormal`), neither
Hermitian nor unitary, while the `2 × 2` nilpotent shift is not normal (`¬ IsInnerNormal`). -/
theorem matObj_normal_strict_containment :
    (∃ z : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩,
      IsInnerNormal z ∧ ¬ IsInnerHermitian z ∧ ¬ IsInnerUnitary z) ∧
    (∃ n : (⟨2⟩ : MatObj ℂ) ⟶ ⟨2⟩, ¬ IsInnerNormal n) := by
  refine ⟨?_, ?_⟩
  · let z : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩ := Matrix.of fun _ _ ↦ 1 + Complex.I
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [isInnerNormal_iff_comm_innerAdjoint, DaggerCategory.innerAdjoint_eq]
      apply Matrix.ext
      intro i j
      fin_cases i
      fin_cases j
      change ∑ _ : Fin 1, (1 + Complex.I) * star (1 + Complex.I) =
        ∑ _ : Fin 1, star (1 + Complex.I) * (1 + Complex.I)
      simp [mul_comm]
    · intro hh
      rw [isInnerHermitian_iff_eq_innerAdjoint, DaggerCategory.innerAdjoint_eq] at hh
      have him := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ Complex.im (M 0 0)) hh
      change Complex.im (1 + Complex.I) = Complex.im (star (1 + Complex.I)) at him
      simp at him
      norm_num at him
    · rintro ⟨_, hisom⟩
      rw [isInnerIsometry_iff_comp_innerAdjoint, DaggerCategory.innerAdjoint_eq] at hisom
      have hre := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ Complex.re (M 0 0)) hisom
      change Complex.re (∑ _ : Fin 1, (1 + Complex.I) * star (1 + Complex.I)) = 1 at hre
      simp at hre
  · let n : (⟨2⟩ : MatObj ℂ) ⟶ ⟨2⟩ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0
    refine ⟨n, fun hn ↦ ?_⟩
    rw [isInnerNormal_iff_comm_innerAdjoint, DaggerCategory.innerAdjoint_eq] at hn
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hn
    change ∑ k : Fin 2, n 0 k * star (n 0 k) = ∑ k : Fin 2, star (n k 0) * n k 0 at h00
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h00
    simp [n] at h00

end Papers.arxiv_2603_27614
