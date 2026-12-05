module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón González Rodríguez, Brais Ramos
   Pérez, Ana Belén Rodríguez Raposo, "On modules over a Hopf brace", arXiv:2603.22932 (v1),
   https://arxiv.org/abs/2603.22932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable
public import Papers.arxiv_2603_22932.SkewBraceHopf
public import Papers.arxiv_2603_22932.SmashEquivalence

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Rump Modules, Skew Brace Modules, Group Algebras, and Doi--Hopf Chains

Formalizes Examples 3.5 (part 2) and 3.13 of `arXiv:2603.22932v1` under standard Lean axioms.

## Source correspondence & errata
* `Modules_over_Hopf_braces.tex` (`arXiv:2603.22932v1`,
  Section 3, lines 712–717 and 961–976). Source discrepancies: None.
-/

public section

universe v u

namespace Papers.arxiv_2603_22932

open CategoryTheory MonoidalCategory MonObj ComonObj HopfObj
open scoped ModObj MonoidalLeftAction TensorProduct

section Helpers
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
/-- Restricting modules along an isomorphism `e : A ≅ B` and its inverse yields `𝟭`. -/
theorem mod_comap_comp_id {A B : C} [MonObj A] [MonObj B] (e : A ≅ B) [IsMonHom e.hom] :
    Mod.comap (D := C) e.inv ⋙ Mod.comap (D := C) e.hom = 𝟭 (Mod C A) := by
  have hmod {M₁ M₂ : Mod C A} (hX : M₁.X = M₂.X)
      (hs : M₁.mod.smul ≫ eqToHom hX = (A ◁ eqToHom hX) ≫ M₂.mod.smul) : M₁ = M₂ := by
    cases M₁; cases M₂; dsimp only at hX; subst hX
    simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp, Category.comp_id] at hs
    congr 1; exact ModObj.ext _ _ hs
  refine CategoryTheory.Functor.ext (fun M ↦ hmod rfl ?_) (fun M N f ↦ ?_)
  · change ((e.hom ▷ M.X) ≫ (e.inv ▷ M.X) ≫ M.mod.smul) ≫ eqToHom rfl = (A ◁ eqToHom rfl) ≫ _
    simp only [eqToHom_refl, Category.comp_id, whiskerLeft_id, Category.id_comp]
    rw [← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight, Category.id_comp]
  · have heq {M₁ M₂ : Mod C A} (h : M₁ = M₂) :
        (eqToHom h).hom = eqToHom (congrArg Mod.X h) := by subst h; rfl
    apply Mod.hom_ext; rw [Mod.comp_hom', Mod.comp_hom', heq, heq]
    change f.hom = eqToHom rfl ≫ f.hom ≫ eqToHom rfl; simp
/-- Strict isomorphism of module categories induced by a monoid isomorphism `e : A ≅ B`. -/
@[expose] def modComapIso {A B : C} [MonObj A] [MonObj B] (e : A ≅ B) [IsMonHom e.hom] :
    Cat.of (Mod C A) ≅ Cat.of (Mod C B) :=
  have _ : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  { hom := (Mod.comap (D := C) e.inv).toCatHom, inv := (Mod.comap (D := C) e.hom).toCatHom
    hom_inv_id := Cat.ext (mod_comap_comp_id e)
    inv_hom_id := Cat.ext (mod_comap_comp_id e.symm) }
private def hopfIsoOfIso [BraidedCategory C] (A B : Hopf C) (e : A.X ≅ B.X)
    (hm : @IsMonHom C _ _ A.X B.X A.hopf.toMonObj B.hopf.toMonObj e.hom)
    (hc : @IsComonHom C _ _ A.X B.X A.hopf.toComonObj B.hopf.toComonObj e.hom) : A ≅ B :=
  let _ := A.hopf.toMonObj; let _ := B.hopf.toMonObj; let _ := A.hopf.toComonObj
  let _ := B.hopf.toComonObj; let _ := hm; let _ := hc; InducedCategory.isoMk (D := Bimon C)
    (F := Hopf.toBimon) (Comon.mkIso (Mon.mkIso' e) (Mon.Hom.ext (IsComonHom.hom_counit e.hom))
      (Mon.Hom.ext (IsComonHom.hom_comul e.hom)))
private lemma types_isComonHom {X Y : Type u} [ComonObj X] [ComonObj Y] (f : X ⟶ Y) :
    IsComonHom f :=
  ⟨by apply ConcreteCategory.hom_ext; intro x; change ε[Y] (f x) = ε[X] x
      rw [types_counit_apply, types_counit_apply],
   by apply ConcreteCategory.hom_ext; intro x; change Δ[Y] (f x) = (f (Δ[X] x).1, f (Δ[X] x).2)
      rw [types_comul_apply, types_comul_apply]⟩
private lemma monoidAlgebra_tmul_ext {R A B M : Type u} [CommRing R] [AddCommMonoid M]
    [Module R M] {f g : MonoidAlgebra R A ⊗[R] MonoidAlgebra R B →ₗ[R] M}
    (h : ∀ a b, f (MonoidAlgebra.single a (1 : R) ⊗ₜ[R] MonoidAlgebra.single b (1 : R)) =
      g (MonoidAlgebra.single a (1 : R) ⊗ₜ[R] MonoidAlgebra.single b (1 : R))) : f = g :=
  TensorProduct.curry_injective (MonoidAlgebra.lhom_ext' fun a ↦ LinearMap.ext_ring
    (MonoidAlgebra.lhom_ext' fun b ↦ LinearMap.ext_ring (by simpa using h a b)))
end Helpers

/-! ### 1. Example 3.5 part 2: Rump Modules over a Brace -/

section RumpModules
open ModuleCat.MonModuleEquivalenceAlgebra (inverseObj)
section
variable (G : Type u) [LeftBrace G]
/-- Example 3.5: full faithful embedding `(LeftBrace.toHopfBrace G).Mod₂ ⥤ BraceMod _`. -/
@[expose] noncomputable def rumpModEmbedding :
    (LeftBrace.toHopfBrace G).Mod₂ ⥤ BraceMod (LeftBrace.toHopfBrace G) := BraceMod.ofMod₂ _
lemma rumpModEmbedding_def : rumpModEmbedding G = BraceMod.ofMod₂ (LeftBrace.toHopfBrace G) := rfl
instance instFullRumpModEmbedding : (rumpModEmbedding G).Full := BraceMod.instFullOfMod₂ _
instance instFaithfulRumpModEmbedding : (rumpModEmbedding G).Faithful :=
  BraceMod.instFaithfulOfMod₂ _
@[simp] lemma rumpModEmbedding_obj_X (M : (LeftBrace.toHopfBrace G).Mod₂) :
    ((rumpModEmbedding G).obj M).X = @Mod.X (Type u) _ _ (Type u) _ _ _
      (LeftBrace.toHopfBrace G).mon₂ M := rfl
@[simp] lemma rumpModEmbedding_map_hom {M N : (LeftBrace.toHopfBrace G).Mod₂} (f : M ⟶ N) :
    ((rumpModEmbedding G).map f).hom = @Mod.Hom.hom (Type u) _ _ (Type u) _ _ _
      (LeftBrace.toHopfBrace G).mon₂ M N f := BraceMod.ofMod₂_map_hom _ f
/-- On `(rumpModEmbedding G).obj M`, `(G, +)` acts trivially via the counit. -/
theorem rumpModEmbedding_obj_smul₁_apply (M : (LeftBrace.toHopfBrace G).Mod₂) (g : G)
    (m : ((rumpModEmbedding G).obj M).X) : ((rumpModEmbedding G).obj M).smul₁ (g, m) = m := by
  let ℍ := LeftBrace.toHopfBrace G; let _ := ℍ.mon₂; let _ := ℍ.comon
  have h := congrArg (fun f : ℍ.X ⊗ M.X ⟶ M.X ↦ f (g, m)) (BraceMod.ofMod₂_obj_smul₁ ℍ M)
  change ((rumpModEmbedding G).obj M).smul₁ (g, m) = (λ_ M.X).hom (ε[ℍ.X] g, m) at h
  rw [h]; erw [types_counit_apply]; rfl
/-- On `(rumpModEmbedding G).obj M`, `(G, *)` acts by the original action. -/
theorem rumpModEmbedding_obj_smul₂_apply (M : (LeftBrace.toHopfBrace G).Mod₂) (g : G)
    (m : ((rumpModEmbedding G).obj M).X) : ((rumpModEmbedding G).obj M).smul₂ (g, m) =
      @ModObj.smul (Type u) _ _ (Type u) _ _ (LeftBrace.toHopfBrace G).X
        (LeftBrace.toHopfBrace G).mon₂ _ (let _ := (LeftBrace.toHopfBrace G).mon₂; M.mod) (g, m) :=
  let _ := (LeftBrace.toHopfBrace G).mon₂
  congrArg (fun f : _ ⟶ M.X ↦ f (g, m)) (BraceMod.ofMod₂_obj_smul₂ _ M)
end
/-- Construct a `LeftBrace.toHopfBrace G`-module object over `(G, *)` from `MulAction G M`. -/
@[expose, instance_reducible] noncomputable def rumpModObjOfMulAction
    (G M : Type u) [LeftBrace G] [MulAction G M] :
    @ModObj (Type u) _ _ (Type u) _ _ (LeftBrace.toHopfBrace G).X
      (LeftBrace.toHopfBrace G).mon₂ M :=
  let ℍ := LeftBrace.toHopfBrace G; let _ := ℍ.mon₂; let act (g : G) (m : M) : M := g • m
  ⟨↾fun p : ℍ.X × M ↦ act p.1 p.2,
    by ext ⟨⟨⟩, m⟩; change act (ℍ.one₂ PUnit.unit) m = m
       erw [SkewLeftBrace.toHopfBrace_one₂_apply]; exact MulAction.one_smul m,
    by ext ⟨⟨(g₁ : G), (g₂ : G)⟩, m⟩; change act (ℍ.mul₂ (g₁, g₂)) m = act g₁ (act g₂ m)
       erw [SkewLeftBrace.toHopfBrace_mul₂_apply]; exact SemigroupAction.mul_smul _ _ _⟩
lemma rumpModObjOfMulAction_smul_apply (G M : Type u) [LeftBrace G] [MulAction G M]
    (g : G) (m : M) : (rumpModObjOfMulAction G M).smul (g, m) = g • m := rfl
section
variable (R G : Type u) [CommRing R] [LeftBrace G]
/-- Example 3.5 (linearized): full faithful embedding `K[G_∘]-Mod ⥤ K[𝔾]-Mod`. -/
@[expose] noncomputable def groupAlgebraRumpModEmbedding :
    (groupAlgebraHopfBrace R G).Mod₂ ⥤ BraceMod (groupAlgebraHopfBrace R G) := BraceMod.ofMod₂ _
lemma groupAlgebraRumpModEmbedding_def :
    groupAlgebraRumpModEmbedding R G = BraceMod.ofMod₂ (groupAlgebraHopfBrace R G) := rfl
instance instFullGroupAlgebraRumpModEmbedding : (groupAlgebraRumpModEmbedding R G).Full :=
  BraceMod.instFullOfMod₂ _
instance instFaithfulGroupAlgebraRumpModEmbedding : (groupAlgebraRumpModEmbedding R G).Faithful :=
  BraceMod.instFaithfulOfMod₂ _
@[simp] lemma groupAlgebraRumpModEmbedding_obj_X (M : (groupAlgebraHopfBrace R G).Mod₂) :
    ((groupAlgebraRumpModEmbedding R G).obj M).X = @Mod.X (ModuleCat.{u} R) _ _ (ModuleCat.{u} R)
      _ _ _ (groupAlgebraHopfBrace R G).mon₂ M := rfl
@[simp] lemma groupAlgebraRumpModEmbedding_map_hom {M N : (groupAlgebraHopfBrace R G).Mod₂}
    (f : M ⟶ N) : ((groupAlgebraRumpModEmbedding R G).map f).hom = @Mod.Hom.hom (ModuleCat.{u} R)
      _ _ (ModuleCat.{u} R) _ _ _ (groupAlgebraHopfBrace R G).mon₂ M N f :=
  BraceMod.ofMod₂_map_hom _ f
/-- On `(groupAlgebraRumpModEmbedding R G).obj M`, `K[G_+]` acts via the counit `ε`. -/
theorem groupAlgebraRumpModEmbedding_obj_smul₁_tmul
    (M : (groupAlgebraHopfBrace R G).Mod₂) (g : G) (r : R)
    (m : ((groupAlgebraRumpModEmbedding R G).obj M).X) :
    ((groupAlgebraRumpModEmbedding R G).obj M).smul₁
        (MonoidAlgebra.single (Multiplicative.ofAdd g) r ⊗ₜ[R] m) = r • m := by
  let ℍ := groupAlgebraHopfBrace R G; let _ := ℍ.mon₂; let _ := ℍ.comon; let m' : M.X := m
  refine (congrArg (fun f : _ ⟶ M.X ↦ f (MonoidAlgebra.single (Multiplicative.ofAdd g) r ⊗ₜ
    m')) (BraceMod.ofMod₂_obj_smul₁ _ M)).trans ?_
  change (λ_ M.X).hom (ℍ.counit _ ⊗ₜ[R] m') = r • m'
  rw [groupAlgebraHopfBrace_counit_single, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
/-- On `(groupAlgebraRumpModEmbedding R G).obj M`, `K[G_*]` acts by the original action. -/
@[simp] theorem groupAlgebraRumpModEmbedding_obj_smul₂ (M : (groupAlgebraHopfBrace R G).Mod₂) :
    ((groupAlgebraRumpModEmbedding R G).obj M).smul₂ = @ModObj.smul (ModuleCat.{u} R) _ _
      (ModuleCat.{u} R) _ _ (groupAlgebraHopfBrace R G).X (groupAlgebraHopfBrace R G).mon₂ _
      (let _ := (groupAlgebraHopfBrace R G).mon₂; M.mod) := BraceMod.ofMod₂_obj_smul₂ _ M
end
/-- `braceLinearEquiv R G` is a monoid iso into `(groupAlgebraHopfBrace R G).mon₂`. -/
theorem isMonHom_braceLinearEquiv (R G : Type u) [CommRing R] [_root_.SkewLeftBrace G] :
    let _ := (HopfAlgebra.toHopfObj R (MonoidAlgebra R G)).toMonObj
    let _ : MonObj (ModuleCat.of R (MonoidAlgebra R (Multiplicative G))) :=
      (groupAlgebraHopfBrace R G).mon₂
    IsMonHom (braceLinearEquiv R G).toModuleIso.hom := by
  let ℍ := groupAlgebraHopfBrace R G
  let _ := (HopfAlgebra.toHopfObj R (MonoidAlgebra R G)).toMonObj
  let _ : MonObj (ModuleCat.of R (MonoidAlgebra R (Multiplicative G))) := ℍ.mon₂
  refine ⟨ModuleCat.hom_ext (LinearMap.ext_ring ?_),
    ModuleCat.hom_ext (monoidAlgebra_tmul_ext fun a b ↦ ?_)⟩
  · change braceLinearEquiv R G (1 : MonoidAlgebra R G) = ℍ.one₂ (1 : R)
    rw [MonoidAlgebra.one_def, braceLinearEquiv_single, _root_.SkewLeftBrace.one_eq_zero,
      ← ℍ.one₁_eq_one₂]; rfl
  · change braceLinearEquiv R G (MonoidAlgebra.single a 1 * MonoidAlgebra.single b 1) =
      ℍ.mul₂ (braceLinearEquiv R G (MonoidAlgebra.single a 1) ⊗ₜ
        braceLinearEquiv R G (MonoidAlgebra.single b 1))
    rw [MonoidAlgebra.single_mul_single, braceLinearEquiv_single, braceLinearEquiv_single,
      braceLinearEquiv_single, groupAlgebraHopfBrace_mul₂_tmul]
/-- Strict iso in `Cat` from `(groupAlgebraHopfBrace R G).Mod₂` to `MonoidAlgebra R G`-mods. -/
noncomputable def groupAlgebraMod₂IsoMonoidAlgebraMod (R G : Type u) [CommRing R] [LeftBrace G] :
    Cat.of (groupAlgebraHopfBrace R G).Mod₂ ≅ Cat.of (@Mod (ModuleCat.{u} R) _ _ (ModuleCat.{u} R)
      _ _ (ModuleCat.of R (MonoidAlgebra R G)) (HopfAlgebra.toHopfObj R _).toMonObj) :=
  let _ := (HopfAlgebra.toHopfObj R (MonoidAlgebra R G)).toMonObj
  let _ : MonObj (ModuleCat.of R (MonoidAlgebra R (Multiplicative G))) :=
    (groupAlgebraHopfBrace R G).mon₂
  let e := (braceLinearEquiv R G).toModuleIso; have _ := isMonHom_braceLinearEquiv R G
  have _ : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  modComapIso (A := ModuleCat.of R (MonoidAlgebra R (Multiplicative G))) e.symm
section
variable (R A : Type u) [CommRing R] [Ring A] [Algebra R A]
@[instance_reducible] private noncomputable def modObjToModule
    (M : @Mod (ModuleCat.{u} R) _ _ (ModuleCat.{u} R) _ _ (ModuleCat.of R A)
      (inverseObj (AlgCat.of R A))) : Module A (@Mod.X (ModuleCat.{u} R) _ _
      (ModuleCat.{u} R) _ _ (ModuleCat.of R A) (inverseObj (AlgCat.of R A)) M) :=
  let _ := inverseObj (AlgCat.of R A)
  { smul := fun a m ↦ M.mod.smul (a ⊗ₜ[R] m)
    one_smul := fun m ↦ by
      have h := congrArg (fun f : _ ⟶ M.X ↦ f ((1 : R) ⊗ₜ[R] m)) M.mod.one_smul
      change M.mod.smul (algebraMap R A 1 ⊗ₜ[R] m) = (1 : R) • m at h
      rwa [map_one, one_smul] at h
    mul_smul := fun a b m ↦ congrArg (fun f : _ ⟶ M.X ↦ f ((a ⊗ₜ b) ⊗ₜ m)) M.mod.mul_smul
    smul_zero _ := (congrArg M.mod.smul (TensorProduct.tmul_zero _ _)).trans (map_zero _)
    smul_add a x y := (congrArg M.mod.smul (TensorProduct.tmul_add a x y)).trans (map_add _ _ _)
    add_smul a b m := (congrArg M.mod.smul (TensorProduct.add_tmul a b m)).trans (map_add _ _ _)
    zero_smul _ := (congrArg M.mod.smul (TensorProduct.zero_tmul _ _)).trans (map_zero _) }
private noncomputable def restrictModObj (M : ModuleCat.{u} A) : @Mod (ModuleCat.{u} R) _ _
    (ModuleCat.{u} R) _ _ (ModuleCat.of R A) (inverseObj (AlgCat.of R A)) :=
  let _ := inverseObj (AlgCat.of R A); let _ : Module R M := Module.compHom M (algebraMap R A)
  let _ : IsScalarTower R A M := IsScalarTower.of_compHom R A M
  let _ := HopfAlgebra.modObjOfModule R A M; ⟨ModuleCat.of R M⟩
/-- Equivalence between `ModuleCat.{u} R`-modules over `ModuleCat.of R A` and `ModuleCat.{u} A`. -/
noncomputable def modEquivModuleCat :
    @Mod (ModuleCat.{u} R) _ _ (ModuleCat.{u} R) _ _ (ModuleCat.of R A)
      (inverseObj (AlgCat.of R A)) ≌ ModuleCat.{u} A :=
  let _ := inverseObj (AlgCat.of R A)
  let hex {X Y : Mod (ModuleCat.{u} R) (ModuleCat.of R A)} {f g : X ⟶ Y}
    (h : ∀ x, f.hom x = g.hom x) : f = g := Mod.hom_ext _ _ (ModuleCat.hom_ext <| LinearMap.ext h)
  { functor :=
      { obj := fun M ↦ let _ := modObjToModule R A M; ModuleCat.of A M.X
        map := fun {M N} f ↦ let _ := modObjToModule R A M; let _ := modObjToModule R A N
          ModuleCat.ofHom ⟨⟨f.hom, map_add f.hom.hom⟩,
            fun a m ↦ congrArg (fun k : _ ⟶ N.X ↦ k (a ⊗ₜ[R] m)) f.isModHom.smul_hom⟩ }
    inverse :=
      { obj := restrictModObj R A
        map := fun {M N} f ↦ let _ : Module R M := Module.compHom M (algebraMap R A)
          let _ : Module R N := Module.compHom N (algebraMap R A)
          Mod.Hom.mk' (M := restrictModObj R A M) (N := restrictModObj R A N) (ModuleCat.ofHom
            ⟨⟨f.hom, map_add f.hom⟩, fun r x ↦ map_smul f.hom (algebraMap R A r) x⟩)
            (ModuleCat.hom_ext <| TensorProduct.ext' fun a m ↦ by
              let m' : M := m; change f.hom (a • m') = a • f.hom m'
              exact map_smul f.hom a m') }
    unitIso := NatIso.ofComponents (fun M ↦
      let _ := modObjToModule R A M
      let e : M.X ≃ₗ[R] (restrictModObj R A (ModuleCat.of A M.X)).X :=
        { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun r m ↦ by
            change r • m = M.mod.smul (algebraMap R A r ⊗ₜ[R] m)
            rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul]
            exact congrArg (r • ·) (one_smul A m).symm }
      ⟨Mod.Hom.mk' (M := M) (N := restrictModObj R A (ModuleCat.of A M.X)) e.toModuleIso.hom
          (ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl),
        Mod.Hom.mk' (M := restrictModObj R A (ModuleCat.of A M.X)) (N := M) e.toModuleIso.inv
          (ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ ↦ rfl),
        hex fun _ ↦ rfl, hex fun _ ↦ rfl⟩) (fun _ ↦ hex fun _ ↦ rfl)
    counitIso := NatIso.ofComponents (fun M ↦
      let _ := modObjToModule R A (restrictModObj R A M)
      LinearEquiv.toModuleIso ⟨⟨⟨id, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, id, fun _ ↦ rfl, fun _ ↦ rfl⟩)
      (fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl) }
end
/-- Example 3.5 (linearized): `(groupAlgebraHopfBrace R G).Mod₂ ≌ ModuleCat.{u} ...`. -/
noncomputable def groupAlgebraMod₂EquivModuleCat (R G : Type u) [CommRing R] [LeftBrace G] :
    (groupAlgebraHopfBrace R G).Mod₂ ≌ ModuleCat.{u} (MonoidAlgebra R G) :=
  (Cat.equivOfIso (groupAlgebraMod₂IsoMonoidAlgebraMod R G)).trans
    (modEquivModuleCat R (MonoidAlgebra R G))
end RumpModules

/-! ### 2. Example 3.13 part 1 (`Type u`): Skew Braces and Semidirect Products -/

section TypesSemidirect
open Multiplicative (ofAdd toAdd)
section
variable (G : Type u) [_root_.SkewLeftBrace G]
/-- Group homomorphism `G →* MulAut (Multiplicative G)` induced by `Γ'`. -/
@[expose] def skewBraceGammaPrimeAut : G →* MulAut (Multiplicative G) :=
  let act (g : G) (x : Multiplicative G) : Multiplicative G := ofAdd (g * toAdd x - g)
  have hi (g : G) (x : Multiplicative G) : act g⁻¹ (act g x) = x :=
    Multiplicative.toAdd.injective <| by
      simp [act, _root_.SkewLeftBrace.mul_sub,
        _root_.SkewLeftBrace.one_eq_zero, ← _root_.mul_assoc]
  { toFun := fun g ↦ MulEquiv.mk ⟨act g, act g⁻¹, hi g, fun x ↦ by simpa using hi g⁻¹ x⟩
      (fun x y ↦ Multiplicative.toAdd.injective <| by
        simp [act, _root_.SkewLeftBrace.mul_add, sub_eq_add_neg, add_assoc])
    map_one' := by ext x; simp [act, _root_.SkewLeftBrace.one_eq_zero]
    map_mul' := fun g₁ g₂ ↦ by
      ext x; change (g₁ * g₂) * toAdd x - g₁ * g₂ = g₁ * (g₂ * toAdd x - g₂) - g₁
      rw [_root_.SkewLeftBrace.mul_sub, ← _root_.mul_assoc, add_sub_cancel_right] }
lemma skewBraceGammaPrimeAut_def (g : G) (x : Multiplicative G) :
    skewBraceGammaPrimeAut G g x = ofAdd (g * toAdd x - g) := rfl
@[simp] lemma skewBraceGammaPrimeAut_apply (g b : G) :
    skewBraceGammaPrimeAut G g (ofAdd b) = ofAdd (g * b - g) := rfl
@[simp] lemma skewBraceGammaPrimeAut_toAdd (g : G) (x : Multiplicative G) :
    toAdd (skewBraceGammaPrimeAut G g x) = g * toAdd x - g := rfl
@[simp] lemma skewBraceGammaPrimeAut_symm_apply (g b : G) :
    (skewBraceGammaPrimeAut G g).symm (ofAdd b) = ofAdd (g⁻¹ * b - g⁻¹) := rfl
/-- Pointwise compatibility criterion for skew-brace modules. -/
theorem isBraceModCompat_types_iff (M : Type u) (mod₁ : @ModObj (Type u) _ _ (Type u) _ _
      (SkewLeftBrace.toHopfBrace G).X (SkewLeftBrace.toHopfBrace G).mon₁ M)
    (φ₂ : (SkewLeftBrace.toHopfBrace G).X ⊗ M ⟶ M) :
    IsBraceModCompat (SkewLeftBrace.toHopfBrace G) M mod₁.smul φ₂ ↔
      ∀ (g h : G) (m : M), φ₂ (g, mod₁.smul (h, m)) = mod₁.smul (g * h - g, φ₂ (g, m)) := by
  let ℍ := SkewLeftBrace.toHopfBrace G; rw [isBraceModCompat_iff_gammaPrime]
  have step (g h : G) (m : M) : mod₁.smul (ℍ.gammaPrime ((ℍ.comul g).1, h),
      φ₂ ((ℍ.comul g).2, m)) = mod₁.smul (g * h - g, φ₂ (g, m)) := by
    erw [SkewLeftBrace.toHopfBrace_comul_apply, SkewLeftBrace.toHopfBrace_gammaPrime_apply]
  refine ⟨fun hc g h m ↦ (congrArg (fun f : _ ⟶ M ↦ f (g, (h, m))) hc).trans (step g h m),
    fun h ↦ by apply ConcreteCategory.hom_ext; rintro ⟨(g : G), (h' : G), m⟩
               exact (h g h' m).trans (step g h' m).symm⟩
/-- Compatibility for `M : BraceMod _`: `g ▸₂ (h ▸₁ m) = (g * h - g) ▸₁ (g ▸₂ m)`. -/
theorem braceMod_types_compat_apply (M : BraceMod (SkewLeftBrace.toHopfBrace G))
    (g h : G) (m : M.X) : M.smul₂ (g, M.smul₁ (h, m)) = M.smul₁ (g * h - g, M.smul₂ (g, m)) :=
  (isBraceModCompat_types_iff G M.X M.mod₁ M.smul₂).mp M.compat g h m
end
/-- Construct a `BraceMod (SkewLeftBrace.toHopfBrace G)` from `(G, +)`- and `(G, *)`-actions. -/
@[expose] noncomputable def braceModTypesMk (G M : Type u) [_root_.SkewLeftBrace G]
    (φ₁ φ₂ : G → M → M) (h1₁ : ∀ m, φ₁ 0 m = m) (hm₁ : ∀ a b m, φ₁ (a + b) m = φ₁ a (φ₁ b m))
    (h1₂ : ∀ m, φ₂ 1 m = m) (hm₂ : ∀ a b m, φ₂ (a * b) m = φ₂ a (φ₂ b m))
    (hc : ∀ g h m, φ₂ g (φ₁ h m) = φ₁ (g * h - g) (φ₂ g m)) :
    BraceMod (SkewLeftBrace.toHopfBrace G) where
  X := M
  mod₁ := let ℍ := SkewLeftBrace.toHopfBrace G; let _ := ℍ.mon₁; ⟨↾fun p : _ × M ↦ φ₁ p.1 p.2,
    by ext ⟨⟨⟩, m⟩; change φ₁ (ℍ.one₁ PUnit.unit) m = _; erw [SkewLeftBrace.toHopfBrace_one₁_apply]
       exact h1₁ m,
    by ext ⟨⟨(a : G), (b : G)⟩, m⟩; change φ₁ (ℍ.mul₁ (a, b)) m = _
       erw [SkewLeftBrace.toHopfBrace_mul₁_apply]; exact hm₁ a b m⟩
  mod₂ := let ℍ := SkewLeftBrace.toHopfBrace G; let _ := ℍ.mon₂; ⟨↾fun p : _ × M ↦ φ₂ p.1 p.2,
    by ext ⟨⟨⟩, m⟩; change φ₂ (ℍ.one₂ PUnit.unit) m = _; erw [SkewLeftBrace.toHopfBrace_one₂_apply]
       exact h1₂ m,
    by ext ⟨⟨(a : G), (b : G)⟩, m⟩; change φ₂ (ℍ.mul₂ (a, b)) m = _
       erw [SkewLeftBrace.toHopfBrace_mul₂_apply]; exact hm₂ a b m⟩
  compat := (isBraceModCompat_types_iff G M _ _).mpr hc
section BraceModTypesMkAPI
variable (G M : Type u) [_root_.SkewLeftBrace G] (φ₁ φ₂ : G → M → M) (h1₁ : ∀ m, φ₁ 0 m = m)
  (hm₁ : ∀ a b m, φ₁ (a + b) m = φ₁ a (φ₁ b m)) (h1₂ : ∀ m, φ₂ 1 m = m)
  (hm₂ : ∀ a b m, φ₂ (a * b) m = φ₂ a (φ₂ b m))
  (hc : ∀ g h m, φ₂ g (φ₁ h m) = φ₁ (g * h - g) (φ₂ g m))
@[simp] lemma braceModTypesMk_X : (braceModTypesMk G M φ₁ φ₂ h1₁ hm₁ h1₂ hm₂ hc).X = M := rfl
lemma braceModTypesMk_smul₁_apply (g : G) (m : M) :
    (braceModTypesMk G M φ₁ φ₂ h1₁ hm₁ h1₂ hm₂ hc).smul₁ (g, m) = φ₁ g m := rfl
lemma braceModTypesMk_smul₂_apply (g : G) (m : M) :
    (braceModTypesMk G M φ₁ φ₂ h1₁ hm₁ h1₂ hm₂ hc).smul₂ (g, m) = φ₂ g m := rfl
end BraceModTypesMkAPI
section
variable (G : Type u) [_root_.SkewLeftBrace G]
/-- In `Type u`, `(SkewLeftBrace.toHopfBrace G).gammaPrime` lies in `IsInCocommClass`. -/
theorem isInCocommClass_skewLeftBrace_gammaPrime :
    IsInCocommClass (SkewLeftBrace.toHopfBrace G).gammaPrime :=
  have _ := (HopfBrace.isCocomm_types (SkewLeftBrace.toHopfBrace G)).isCommComonObj
  isInCocommClass_of_isCommComonObj _
/-- Explicit iso `(braceSmashMon (SkewLeftBrace.toHopfBrace G)).X ≅ Multiplicative G ⋊ G`. -/
@[expose] noncomputable def skewBraceSmashIsoSemidirect :
    (braceSmashMon (SkewLeftBrace.toHopfBrace G)).X ≅
      (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G) :=
  ⟨↾fun p : G × G ↦ ⟨ofAdd p.1, p.2⟩,
    ↾fun p : Multiplicative G ⋊[skewBraceGammaPrimeAut G] G ↦ (toAdd p.left, p.right),
    by ext ⟨a, g⟩; rfl, by ext ⟨a, g⟩ <;> rfl⟩
lemma skewBraceSmashIsoSemidirect_hom_apply (a g : G) :
    (skewBraceSmashIsoSemidirect G).hom (a, g) = ⟨ofAdd a, g⟩ := rfl
lemma skewBraceSmashIsoSemidirect_inv_apply
    (p : Multiplicative G ⋊[skewBraceGammaPrimeAut G] G) :
    (skewBraceSmashIsoSemidirect G).inv p = (toAdd p.left, p.right) := rfl
private lemma skewBraceSmash_mul_apply (a₁ g₁ a₂ g₂ : G) :
    (braceSmashMonObj (SkewLeftBrace.toHopfBrace G)).mul ((a₁, g₁), (a₂, g₂)) =
      (a₁ + (g₁ * a₂ - g₁), g₁ * g₂) := by
  let ℍ := SkewLeftBrace.toHopfBrace G; rw [braceSmashMonObj_mul, smashDistLaw_def]
  have hΔ : (@ComonObj.comul (Type u) _ _ ℍ.X ℍ.bimon₂.toComonObj g₁ : G × G) = (g₁, g₁) := by
    erw [ℍ.hopf₂_comul, SkewLeftBrace.toHopfBrace_comul_apply]
  change (ℍ.mul₁ (a₁, ℍ.gammaPrime ((@ComonObj.comul _ _ _ ℍ.X ℍ.bimon₂.toComonObj g₁).1, a₂)),
    ℍ.mul₂ ((@ComonObj.comul _ _ _ ℍ.X ℍ.bimon₂.toComonObj g₁).2, g₂)) = _
  erw [hΔ, SkewLeftBrace.toHopfBrace_gammaPrime_apply, SkewLeftBrace.toHopfBrace_mul₁_apply,
    SkewLeftBrace.toHopfBrace_mul₂_apply]; rfl
private lemma types_smash_isMonHom {P : Type u} [MonObj P]
    (f : (braceSmashMon (SkewLeftBrace.toHopfBrace G)).X ⟶ P)
    (h1 : f ((0 : G), (1 : G)) = (@MonObj.one (Type u) _ _ P _ PUnit.unit))
    (hm : ∀ a₁ g₁ a₂ g₂ : G, f (a₁ + (g₁ * a₂ - g₁), g₁ * g₂) =
      (@MonObj.mul (Type u) _ _ P _ (f (a₁, g₁), f (a₂, g₂)))) :
    let _ := (braceSmashMon (SkewLeftBrace.toHopfBrace G)).mon; IsMonHom f :=
  let ℍ := SkewLeftBrace.toHopfBrace G; let _ := (braceSmashMon ℍ).mon
  ⟨by apply ConcreteCategory.hom_ext; intro u
      have h0 : (@MonObj.one (Type u) _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon) u =
          (((0 : G), (1 : G)) : G × G) := by
        change (ℍ.one₁ PUnit.unit, ℍ.one₂ PUnit.unit) = ((0 : G), (1 : G))
        rw [SkewLeftBrace.toHopfBrace_one₁_apply, SkewLeftBrace.toHopfBrace_one₂_apply]; rfl
      exact (congrArg f h0).trans h1,
   by apply ConcreteCategory.hom_ext; rintro ⟨⟨(a₁ : G), (g₁ : G)⟩, ⟨(a₂ : G), (g₂ : G)⟩⟩
      exact (congrArg f (skewBraceSmash_mul_apply G a₁ g₁ a₂ g₂)).trans (hm a₁ g₁ a₂ g₂)⟩
/-- `skewBraceSmashIsoSemidirect G` is a monoid isomorphism. -/
theorem isMonHom_skewBraceSmashIsoSemidirect :
    let _ := (braceSmashMon (SkewLeftBrace.toHopfBrace G)).mon
    let _ := (groupGrpObj (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)).toMonObj
    IsMonHom (skewBraceSmashIsoSemidirect G).hom :=
  let _ := (groupGrpObj (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)).toMonObj
  types_smash_isMonHom G (skewBraceSmashIsoSemidirect G).hom rfl (fun _ _ _ _ ↦ rfl)
/-- Isomorphism in `Hopf (Type u)` from `braceSmashHopf` to `smashTypesHopf`. -/
noncomputable def braceSmashHopfIsoSmashTypesHopf :
    let _ := isInCocommClass_skewLeftBrace_gammaPrime G
    braceSmashHopf (SkewLeftBrace.toHopfBrace G) ≅ smashTypesHopf (skewBraceGammaPrimeAut G) :=
  let _ := isInCocommClass_skewLeftBrace_gammaPrime G; let ℍ := SkewLeftBrace.toHopfBrace G
  let _ := (braceSmashHopf ℍ).hopf; let _ := (smashTypesHopf (skewBraceGammaPrimeAut G)).hopf
  let f : (braceSmashHopf ℍ).X ≅ (smashTypesHopf (skewBraceGammaPrimeAut G)).X :=
    ⟨↾fun p : G × G ↦ (ofAdd p.1, p.2), ↾fun p : Multiplicative G × G ↦ (toAdd p.1, p.2),
      by ext ⟨a, g⟩; rfl, by ext ⟨a, g⟩; rfl⟩
  hopfIsoOfIso _ _ f (types_smash_isMonHom G f.hom rfl (fun _ _ _ _ ↦ rfl)) (types_isComonHom _)
/-- Isomorphism in `Hopf (Type u)` identifying `braceSmashHopf` with `groupHopfObj`. -/
noncomputable def braceSmashHopfIsoSemidirectHopf :
    let _ := isInCocommClass_skewLeftBrace_gammaPrime G
    braceSmashHopf (SkewLeftBrace.toHopfBrace G) ≅ @Hopf.mk (Type u) _ _ _
      (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G) (groupHopfObj _) :=
  let _ := isInCocommClass_skewLeftBrace_gammaPrime G; let ℍ := SkewLeftBrace.toHopfBrace G
  let _ := groupHopfObj (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)
  hopfIsoOfIso _ _ (skewBraceSmashIsoSemidirect G) (isMonHom_skewBraceSmashIsoSemidirect G)
    (let _ := (braceSmashHopf ℍ).hopf.toComonObj; types_isComonHom _)
/-- Isomorphism in `GrpCat.{u}` between `braceSmashHopf` and `Multiplicative G ⋊ G`. -/
noncomputable def braceSmashGrpCatIsoSemidirect :
    let _ := isInCocommClass_skewLeftBrace_gammaPrime G
    (Hopf.toGrp (Type u) ⋙ GrpTypeEquivalenceGrp.functor).obj
        (braceSmashHopf (SkewLeftBrace.toHopfBrace G)) ≅
      GrpCat.of (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G) :=
  let _ := isInCocommClass_skewLeftBrace_gammaPrime G
  ((Hopf.toGrp (Type u) ⋙ GrpTypeEquivalenceGrp.functor).mapIso
    (braceSmashHopfIsoSmashTypesHopf G)).trans
    (MulEquiv.toGrpIso (smashTypesMulEquiv (skewBraceGammaPrimeAut G)))
/-- Example 3.13 (`Type u`): strict iso `BraceMod (SkewLeftBrace.toHopfBrace G) ≅ Mod _`. -/
@[expose] noncomputable def skewBraceModIsoSemidirectMod :
    Cat.of (BraceMod (SkewLeftBrace.toHopfBrace G)) ≅ Cat.of (@Mod (Type u) _ _ (Type u) _ _
      (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G) (groupGrpObj _).toMonObj) :=
  let P := Multiplicative G ⋊[skewBraceGammaPrimeAut G] G
  let _ := (braceSmashMon (SkewLeftBrace.toHopfBrace G)).mon; let _ := (groupGrpObj P).toMonObj
  have _ := isMonHom_skewBraceSmashIsoSemidirect G
  (braceModIsoSmashMod _).trans (modComapIso (skewBraceSmashIsoSemidirect G))
lemma skewBraceModIsoSemidirectMod_hom_toFunctor :
    (skewBraceModIsoSemidirectMod G).hom.toFunctor =
      let P := Multiplicative G ⋊[skewBraceGammaPrimeAut G] G
      let _ := (braceSmashMon (SkewLeftBrace.toHopfBrace G)).mon
      let _ := (groupGrpObj P).toMonObj; have _ := isMonHom_skewBraceSmashIsoSemidirect G
      braceModToSmashMod _ ⋙ Mod.comap (D := Type u) (skewBraceSmashIsoSemidirect G).inv := rfl
lemma skewBraceModIsoSemidirectMod_inv_toFunctor :
    (skewBraceModIsoSemidirectMod G).inv.toFunctor =
      let P := Multiplicative G ⋊[skewBraceGammaPrimeAut G] G
      let _ := (braceSmashMon (SkewLeftBrace.toHopfBrace G)).mon
      let _ := (groupGrpObj P).toMonObj; have _ := isMonHom_skewBraceSmashIsoSemidirect G
      Mod.comap (D := Type u) (skewBraceSmashIsoSemidirect G).hom ⋙ smashModToBraceMod _ := rfl
/-- Pointwise semidirect action under `(skewBraceModIsoSemidirectMod G).hom.toFunctor`. -/
theorem skewBraceModIsoSemidirectMod_hom_smul_apply
    (M : BraceMod (SkewLeftBrace.toHopfBrace G))
    (p : Multiplicative G ⋊[skewBraceGammaPrimeAut G] G) (m : M.X) :
    @ModObj.smul (Type u) _ _ (Type u) _ _ (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)
      (groupGrpObj _).toMonObj _
      (let _ := (groupGrpObj (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)).toMonObj
       ((skewBraceModIsoSemidirectMod G).hom.toFunctor.obj M).mod) (p, m) =
      M.smul₁ (toAdd p.left, M.smul₂ (p.right, m)) := rfl
/-- Under `(skewBraceModIsoSemidirectMod G).inv.toFunctor`, `g ▸₁ m` is `⟨ofAdd g, 1⟩ • m`. -/
@[simp] theorem skewBraceModIsoSemidirectMod_inv_smul₁_apply
    (M : @Mod (Type u) _ _ (Type u) _ _ (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)
      (groupGrpObj _).toMonObj) (g : G)
    (m : ((skewBraceModIsoSemidirectMod G).inv.toFunctor.obj M).X) :
    ((skewBraceModIsoSemidirectMod G).inv.toFunctor.obj M).smul₁ (g, m) = @ModObj.smul
      (Type u) _ _ (Type u) _ _ (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)
      (groupGrpObj _).toMonObj _
      (let _ := (groupGrpObj (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)).toMonObj; M.mod)
      (⟨ofAdd g, (1 : G)⟩, m) := by
  let P := Multiplicative G ⋊[skewBraceGammaPrimeAut G] G; let ℍ := SkewLeftBrace.toHopfBrace G
  let _ := (braceSmashMon ℍ).mon; let _ := (groupGrpObj P).toMonObj
  have _ := isMonHom_skewBraceSmashIsoSemidirect G
  refine (congrArg (fun f : _ ⟶ M.X ↦ f (g, m)) (smashModToBraceMod_obj_smul₁ _
    ((Mod.comap (D := Type u) (skewBraceSmashIsoSemidirect G).hom).obj M))).trans ?_
  change @ModObj.smul (Type u) _ _ (Type u) _ _ P (groupGrpObj P).toMonObj M.X M.mod
    (⟨ofAdd g, ℍ.one₂ PUnit.unit⟩, m) = _; rw [SkewLeftBrace.toHopfBrace_one₂_apply]
/-- Under `(skewBraceModIsoSemidirectMod G).inv.toFunctor`, `g ▸₂ m` is `⟨1, g⟩ • m`. -/
@[simp] theorem skewBraceModIsoSemidirectMod_inv_smul₂_apply
    (M : @Mod (Type u) _ _ (Type u) _ _ (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)
      (groupGrpObj _).toMonObj) (g : G)
    (m : ((skewBraceModIsoSemidirectMod G).inv.toFunctor.obj M).X) :
    ((skewBraceModIsoSemidirectMod G).inv.toFunctor.obj M).smul₂ (g, m) = @ModObj.smul
      (Type u) _ _ (Type u) _ _ (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)
      (groupGrpObj _).toMonObj _
      (let _ := (groupGrpObj (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)).toMonObj; M.mod)
      (⟨(1 : Multiplicative G), g⟩, m) := by
  let P := Multiplicative G ⋊[skewBraceGammaPrimeAut G] G; let ℍ := SkewLeftBrace.toHopfBrace G
  let _ := (braceSmashMon ℍ).mon; let _ := (groupGrpObj P).toMonObj
  have _ := isMonHom_skewBraceSmashIsoSemidirect G
  refine (congrArg (fun f : _ ⟶ M.X ↦ f (g, m)) (smashModToBraceMod_obj_smul₂ _
    ((Mod.comap (D := Type u) (skewBraceSmashIsoSemidirect G).hom).obj M))).trans ?_
  change @ModObj.smul (Type u) _ _ (Type u) _ _ P (groupGrpObj P).toMonObj M.X M.mod
    (⟨ofAdd (ℍ.one₁ PUnit.unit), g⟩, m) = _; rw [SkewLeftBrace.toHopfBrace_one₁_apply]; rfl
/-- Categorical equivalence induced by `skewBraceModIsoSemidirectMod`. -/
noncomputable def skewBraceModEquivSemidirectMod :
    BraceMod (SkewLeftBrace.toHopfBrace G) ≌ @Mod (Type u) _ _ (Type u) _ _
      (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G) (groupGrpObj _).toMonObj :=
  Cat.equivOfIso (skewBraceModIsoSemidirectMod G)
end
end TypesSemidirect

/-! ### 3. Example 3.13 part 2 (`ModuleCat.{u} R`): Group Algebras and Doi--Hopf Chain -/

section GroupAlgebraSemidirect
open Multiplicative (ofAdd toAdd)
open MonoidAlgebra (single)

private lemma groupAlgebra_tmul_ext {R G M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {f g : MonoidAlgebra R (Multiplicative G) ⊗[R]
      MonoidAlgebra R (Multiplicative G) →ₗ[R] M}
    (h : ∀ a b : G, f (single (ofAdd a) 1 ⊗ₜ single (ofAdd b) 1) =
      g (single (ofAdd a) 1 ⊗ₜ single (ofAdd b) 1)) : f = g :=
  monoidAlgebra_tmul_ext fun a b ↦ h (toAdd a) (toAdd b)
private lemma groupAlgebra_tmul_tmul_ext {R G M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {f g : (MonoidAlgebra R (Multiplicative G) ⊗[R]
      MonoidAlgebra R (Multiplicative G)) ⊗[R] (MonoidAlgebra R (Multiplicative G) ⊗[R]
      MonoidAlgebra R (Multiplicative G)) →ₗ[R] M} (h : ∀ a₁ g₁ a₂ g₂ : G,
      f ((single (ofAdd a₁) 1 ⊗ₜ single (ofAdd g₁) 1) ⊗ₜ
        (single (ofAdd a₂) 1 ⊗ₜ single (ofAdd g₂) 1)) = g ((single (ofAdd a₁) 1 ⊗ₜ
        single (ofAdd g₁) 1) ⊗ₜ (single (ofAdd a₂) 1 ⊗ₜ single (ofAdd g₂) 1))) : f = g :=
  TensorProduct.curry_injective <| groupAlgebra_tmul_ext fun a₁ g₁ ↦
    groupAlgebra_tmul_ext fun a₂ g₂ ↦ by simpa using h a₁ g₁ a₂ g₂
section
variable (R G : Type u) [CommRing R] [_root_.SkewLeftBrace G]
/-- Action of `(groupAlgebraHopfBrace R G).gammaPrime` on basis monomials is `g * a - g`. -/
@[simp] theorem groupAlgebraHopfBrace_gammaPrime_tmul (g a : G) (r s : R) :
    (groupAlgebraHopfBrace R G).gammaPrime (single (ofAdd g) r ⊗ₜ[R] single (ofAdd a) s) =
      single (ofAdd (g * a - g)) (r * s) := by
  let ℍ := groupAlgebraHopfBrace R G; let H := ℍ.X
  rw [show ℍ.gammaPrime (single (ofAdd g) r ⊗ₜ single (ofAdd a) s) = ℍ.mul₁ ((ℍ.mul₂ ⊗ₘ
      ℍ.antipode₁) ((α_ H H H).inv ((H ◁ (β_ H H).hom) ((α_ H H H).hom (ℍ.comul
        (single (ofAdd g) r) ⊗ₜ single (ofAdd a) s))))) by rw [HopfBrace.gammaPrime_def]; rfl,
    groupAlgebraHopfBrace_comul_single]
  change ℍ.mul₁ (ℍ.mul₂ (single (ofAdd g) r ⊗ₜ single (ofAdd a) s) ⊗ₜ
    ℍ.antipode₁ (single (ofAdd g) (1 : R))) = _
  rw [groupAlgebraHopfBrace_mul₂_tmul, groupAlgebraHopfBrace_antipode₁_single,
    groupAlgebraHopfBrace_mul₁_tmul, _root_.mul_one, sub_eq_add_neg]
/-- `groupAlgebraHopfBrace R G` is cocommutative, hence `gammaPrime` lies in `IsInCocommClass`. -/
theorem isInCocommClass_groupAlgebra_gammaPrime :
    IsInCocommClass (groupAlgebraHopfBrace R G).gammaPrime :=
  have _ := (groupAlgebraHopfBrace_isCocomm R G).isCommComonObj; isInCocommClass_of_isCommComonObj _
/-- Explicit isomorphism in `ModuleCat.{u} R` between `K[G_⋅] ♯ K[G_∘]` and `K[G_⋅ ⋊ G_∘]`. -/
@[expose] noncomputable def groupAlgebraSmashIsoSemidirect :
    (braceSmashMon (groupAlgebraHopfBrace R G)).X ≅
      ModuleCat.of R (MonoidAlgebra R (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)) :=
  let e : Multiplicative G × Multiplicative G ≃ Multiplicative G ⋊[skewBraceGammaPrimeAut G] G :=
    ⟨fun p ↦ ⟨p.1, toAdd p.2⟩, fun q ↦ (q.left, ofAdd q.right), fun _ ↦ rfl, fun _ ↦ rfl⟩
  ((TensorProduct.congr (MonoidAlgebra.coeffLinearEquiv R) (MonoidAlgebra.coeffLinearEquiv R)).trans
    ((finsuppTensorFinsupp' R _ _).trans ((Finsupp.domLCongr (R := R) e).trans
      (MonoidAlgebra.coeffLinearEquiv R).symm))).toModuleIso
theorem groupAlgebraSmashIsoSemidirect_hom_tmul (a g : G) (r s : R) :
    (groupAlgebraSmashIsoSemidirect R G).hom (single (ofAdd a) r ⊗ₜ[R] single (ofAdd g) s) =
      single ⟨ofAdd a, g⟩ (r * s) := by
  let e : Multiplicative G × Multiplicative G ≃ Multiplicative G ⋊[skewBraceGammaPrimeAut G] G :=
    ⟨fun p ↦ ⟨p.1, toAdd p.2⟩, fun q ↦ (q.left, ofAdd q.right), fun _ ↦ rfl, fun _ ↦ rfl⟩
  change (MonoidAlgebra.coeffLinearEquiv R).symm (Finsupp.domLCongr (R := R) e
    (finsuppTensorFinsupp' R _ _ (Finsupp.single (ofAdd a) r ⊗ₜ Finsupp.single (ofAdd g) s))) = _
  rw [finsuppTensorFinsupp'_single_tmul_single, Finsupp.domLCongr_single]; rfl
theorem groupAlgebraSmashIsoSemidirect_hom_basis (a g : G) :
    (groupAlgebraSmashIsoSemidirect R G).hom (single (ofAdd a) 1 ⊗ₜ[R] single (ofAdd g) 1) =
      single ⟨ofAdd a, g⟩ 1 := by rw [groupAlgebraSmashIsoSemidirect_hom_tmul, _root_.mul_one]
theorem groupAlgebraSmashIsoSemidirect_inv_single
    (p : Multiplicative G ⋊[skewBraceGammaPrimeAut G] G) (r : R) :
    (groupAlgebraSmashIsoSemidirect R G).inv (single p r) =
      single p.left r ⊗ₜ[R] single (ofAdd p.right) 1 := by
  have h := congrArg (groupAlgebraSmashIsoSemidirect R G).inv
    (groupAlgebraSmashIsoSemidirect_hom_tmul R G (toAdd p.left) p.right r 1)
  rw [_root_.mul_one] at h
  exact h.symm.trans (ConcreteCategory.congr_hom (groupAlgebraSmashIsoSemidirect R G).hom_inv_id _)
private lemma groupAlgebraSmash_mul_tmul (a₁ g₁ a₂ g₂ : G) :
    let _ := (braceSmashMon (groupAlgebraHopfBrace R G)).mon
    (@MonObj.mul _ _ _ (braceSmashMon (groupAlgebraHopfBrace R G)).X
      (braceSmashMon (groupAlgebraHopfBrace R G)).mon) ((single (ofAdd a₁) (1 : R) ⊗ₜ
        single (ofAdd g₁) (1 : R)) ⊗ₜ (single (ofAdd a₂) (1 : R) ⊗ₜ single (ofAdd g₂) (1 : R))) =
      (single (ofAdd (a₁ + (g₁ * a₂ - g₁))) (1 : R) ⊗ₜ[R] single (ofAdd (g₁ * g₂)) (1 : R) :
        (braceSmashMon (groupAlgebraHopfBrace R G)).X) := by
  let ℍ := groupAlgebraHopfBrace R G; let H := ℍ.X; let s (x : G) := single (ofAdd x) (1 : R)
  rw [braceSmashMon_mul]; change (ℍ.mul₁ ⊗ₘ ℍ.mul₂) ((α_ H H (H ⊗ H)).inv ((H ◁
    (α_ H H H).hom) (s a₁ ⊗ₜ ((@smashDistLawOf (ModuleCat.{u} R) _ _ _ H H ℍ.bimon₂.toComonObj
      ℍ.gammaPrime) (s g₁ ⊗ₜ s a₂) ⊗ₜ s g₂)))) = _; rw [braceSmashDistLaw_eq]
  change (ℍ.mul₁ ⊗ₘ ℍ.mul₂) ((α_ H H (H ⊗ H)).inv ((H ◁ (α_ H H H).hom) (s a₁ ⊗ₜ
    (((ℍ.gammaPrime ▷ H) ((α_ H H H).inv ((H ◁ (β_ H H).hom) ((α_ H H H).hom
      (ℍ.comul (s g₁) ⊗ₜ s a₂))))) ⊗ₜ s g₂)))) = _
  dsimp only [s]; rw [groupAlgebraHopfBrace_comul_single]
  change (ℍ.mul₁ (s a₁ ⊗ₜ ℍ.gammaPrime (s g₁ ⊗ₜ s a₂)) ⊗ₜ[R] ℍ.mul₂ (s g₁ ⊗ₜ s g₂) : _) = _
  dsimp only [s]; rw [groupAlgebraHopfBrace_gammaPrime_tmul, _root_.mul_one,
    groupAlgebraHopfBrace_mul₁_tmul, groupAlgebraHopfBrace_mul₂_tmul, _root_.mul_one]
/-- `groupAlgebraSmashIsoSemidirect R G` is a monoid (algebra) isomorphism. -/
theorem isMonHom_groupAlgebraSmashIsoSemidirect :
    let _ := (braceSmashMon (groupAlgebraHopfBrace R G)).mon
    let _ := (HopfAlgebra.toHopfObj R
      (MonoidAlgebra R (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G))).toMonObj
    IsMonHom (groupAlgebraSmashIsoSemidirect R G).hom := by
  let ℍ := groupAlgebraHopfBrace R G; let P := Multiplicative G ⋊[skewBraceGammaPrimeAut G] G
  let φ := (groupAlgebraSmashIsoSemidirect R G).hom; let _ := (braceSmashMon ℍ).mon
  let _ := (HopfAlgebra.toHopfObj R (MonoidAlgebra R P)).toMonObj
  let s (x : G) := single (ofAdd x) (1 : R)
  refine ⟨ModuleCat.hom_ext (LinearMap.ext_ring ?_),
    ModuleCat.hom_ext (groupAlgebra_tmul_tmul_ext fun a₁ g₁ a₂ g₂ ↦ ?_)⟩
  · have h1 : ℍ.one₁ (1 : R) = s 0 := by
      change algebraMap R (MonoidAlgebra R (Multiplicative G)) 1 = _; simp [s]
    change φ ((@MonObj.one _ _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon) (1 : R)) = (1 : _)
    rw [braceSmashMon_one]; change φ (ℍ.one₁ 1 ⊗ₜ ℍ.one₂ 1) = _
    rw [← ℍ.one₁_eq_one₂, h1, groupAlgebraSmashIsoSemidirect_hom_basis, MonoidAlgebra.one_def]
    exact congrArg (fun x ↦ single (⟨ofAdd 0, x⟩ : P) 1) _root_.SkewLeftBrace.one_eq_zero.symm
  · change φ ((@MonObj.mul _ _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon)
        ((s a₁ ⊗ₜ s g₁) ⊗ₜ (s a₂ ⊗ₜ s g₂))) = φ (s a₁ ⊗ₜ s g₁) * φ (s a₂ ⊗ₜ s g₂)
    dsimp only [s]; rw [groupAlgebraSmash_mul_tmul, groupAlgebraSmashIsoSemidirect_hom_basis,
      groupAlgebraSmashIsoSemidirect_hom_basis, groupAlgebraSmashIsoSemidirect_hom_basis,
      MonoidAlgebra.single_mul_single, _root_.mul_one]
    exact congrArg (fun p : P ↦ single p (1 : R)) (SemidirectProduct.ext rfl rfl)
/-- `groupAlgebraSmashIsoSemidirect R G` is a comonoid isomorphism. -/
theorem isComonHom_groupAlgebraSmashIsoSemidirect :
    let _ := isInCocommClass_groupAlgebra_gammaPrime R G
    let _ : ComonObj (braceSmashMon (groupAlgebraHopfBrace R G)).X :=
      (braceSmashHopf (groupAlgebraHopfBrace R G)).hopf.toComonObj
    let _ := (HopfAlgebra.toHopfObj R
      (MonoidAlgebra R (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G))).toComonObj
    IsComonHom (groupAlgebraSmashIsoSemidirect R G).hom := by
  let _ := isInCocommClass_groupAlgebra_gammaPrime R G; let ℍ := groupAlgebraHopfBrace R G
  let B := braceSmashHopf ℍ; let P := Multiplicative G ⋊[skewBraceGammaPrimeAut G] G
  let φ := (groupAlgebraSmashIsoSemidirect R G).hom; let s (x : G) := single (ofAdd x) (1 : R)
  let _ : ComonObj (braceSmashMon ℍ).X := B.hopf.toComonObj
  let _ := (HopfAlgebra.toHopfObj R (MonoidAlgebra R P)).toComonObj
  refine ⟨ModuleCat.hom_ext (groupAlgebra_tmul_ext fun a g ↦ ?_),
    ModuleCat.hom_ext (groupAlgebra_tmul_ext fun a g ↦ ?_)⟩
  · change Coalgebra.counit (R := R) (φ (s a ⊗ₜ s g)) =
      (@ComonObj.counit _ _ _ B.X B.hopf.toComonObj) (s a ⊗ₜ s g)
    dsimp only [s]; rw [groupAlgebraSmashIsoSemidirect_hom_basis, MonoidAlgebra.counit_single,
      Bialgebra.counit_one, braceSmashHopf_counit]
    change (1 : R) = ℍ.counit (s a) • ℍ.counit (s g); dsimp only [s]
    rw [groupAlgebraHopfBrace_counit_single, groupAlgebraHopfBrace_counit_single]; simp
  · change Coalgebra.comul (R := R) (φ (s a ⊗ₜ s g)) =
      TensorProduct.map φ.hom φ.hom ((@ComonObj.comul _ _ _ B.X B.hopf.toComonObj) (s a ⊗ₜ s g))
    dsimp only [s]; rw [groupAlgebraSmashIsoSemidirect_hom_basis, MonoidAlgebra.comul_single,
      Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      braceSmashHopf_comul]
    change _ = TensorProduct.map _ _ (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X (ℍ.comul (s a) ⊗ₜ[R] ℍ.comul (s g)))
    dsimp only [s]; rw [groupAlgebraHopfBrace_comul_single, groupAlgebraHopfBrace_comul_single]
    simp only [MonoidAlgebra.lsingle_apply]; change _ = φ (s a ⊗ₜ s g) ⊗ₜ φ (s a ⊗ₜ s g)
    dsimp only [s]; rw [groupAlgebraSmashIsoSemidirect_hom_basis]
/-- Hopf iso in `ModuleCat.{u} R` from `braceSmashHopf` to `MonoidAlgebra R (G_⋅ ⋊ G_∘)`. -/
noncomputable def groupAlgebraSmashHopfIsoSemidirect :
    let _ := isInCocommClass_groupAlgebra_gammaPrime R G
    braceSmashHopf (groupAlgebraHopfBrace R G) ≅ @Hopf.mk (ModuleCat.{u} R) _ _ _
      (ModuleCat.of R (MonoidAlgebra R (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)))
      (HopfAlgebra.toHopfObj R _) :=
  let _ := isInCocommClass_groupAlgebra_gammaPrime R G; hopfIsoOfIso _ _
    (groupAlgebraSmashIsoSemidirect R G) (isMonHom_groupAlgebraSmashIsoSemidirect R G)
    (isComonHom_groupAlgebraSmashIsoSemidirect R G)
/-- First step of Example 3.13 (`ModuleCat.{u} R`): `{}_{K[𝔾]} Mod ≅ {}_{K[G_⋅] ♯ K[G_∘]} Mod`. -/
@[expose] noncomputable def groupAlgebraBraceModIsoSmashMod :
    Cat.of (BraceMod (groupAlgebraHopfBrace R G)) ≅ Cat.of (@Mod (ModuleCat.{u} R) _ _
      (ModuleCat.{u} R) _ _ (braceSmashMon (groupAlgebraHopfBrace R G)).X
      (braceSmashMon (groupAlgebraHopfBrace R G)).mon) :=
  braceModIsoSmashMod (groupAlgebraHopfBrace R G)
@[simp] lemma groupAlgebraBraceModIsoSmashMod_hom_toFunctor :
    (groupAlgebraBraceModIsoSmashMod R G).hom.toFunctor = braceModToSmashMod _ := rfl
@[simp] lemma groupAlgebraBraceModIsoSmashMod_inv_toFunctor :
    (groupAlgebraBraceModIsoSmashMod R G).inv.toFunctor = smashModToBraceMod _ := rfl
/-- Second step of Example 3.13 (`ModuleCat.{u} R`): `{}_{K[𝔾]} Mod ≅ {}_{K[G_⋅ ⋊ G_∘]} Mod`. -/
@[expose] noncomputable def groupAlgebraBraceModIsoSemidirectMod :
    Cat.of (BraceMod (groupAlgebraHopfBrace R G)) ≅ Cat.of (@Mod (ModuleCat.{u} R) _ _
      (ModuleCat.{u} R) _ _ (ModuleCat.of R (MonoidAlgebra R
        (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G))) (HopfAlgebra.toHopfObj R _).toMonObj) :=
  let P := Multiplicative G ⋊[skewBraceGammaPrimeAut G] G
  let _ := (braceSmashMon (groupAlgebraHopfBrace R G)).mon
  let _ := (HopfAlgebra.toHopfObj R (MonoidAlgebra R P)).toMonObj
  have _ := isMonHom_groupAlgebraSmashIsoSemidirect R G
  (groupAlgebraBraceModIsoSmashMod R G).trans (modComapIso (groupAlgebraSmashIsoSemidirect R G))
@[simp] lemma groupAlgebraBraceModIsoSemidirectMod_hom_toFunctor :
    (groupAlgebraBraceModIsoSemidirectMod R G).hom.toFunctor =
      let P := Multiplicative G ⋊[skewBraceGammaPrimeAut G] G
      let _ := (braceSmashMon (groupAlgebraHopfBrace R G)).mon
      let _ := (HopfAlgebra.toHopfObj R (MonoidAlgebra R P)).toMonObj
      have _ := isMonHom_groupAlgebraSmashIsoSemidirect R G; braceModToSmashMod _ ⋙
        Mod.comap (D := ModuleCat.{u} R) (groupAlgebraSmashIsoSemidirect R G).inv := rfl
@[simp] lemma groupAlgebraBraceModIsoSemidirectMod_inv_toFunctor :
    (groupAlgebraBraceModIsoSemidirectMod R G).inv.toFunctor =
      let P := Multiplicative G ⋊[skewBraceGammaPrimeAut G] G
      let _ := (braceSmashMon (groupAlgebraHopfBrace R G)).mon
      let _ := (HopfAlgebra.toHopfObj R (MonoidAlgebra R P)).toMonObj
      have _ := isMonHom_groupAlgebraSmashIsoSemidirect R G; Mod.comap (D := ModuleCat.{u} R)
        (groupAlgebraSmashIsoSemidirect R G).hom ⋙ smashModToBraceMod _ := rfl
/-- Categorical equivalence induced by `groupAlgebraBraceModIsoSemidirectMod`. -/
noncomputable def groupAlgebraBraceModEquivSemidirectMod :
    BraceMod (groupAlgebraHopfBrace R G) ≌ @Mod (ModuleCat.{u} R) _ _ (ModuleCat.{u} R) _ _
      (ModuleCat.of R (MonoidAlgebra R (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G)))
      (HopfAlgebra.toHopfObj R _).toMonObj :=
  Cat.equivOfIso (groupAlgebraBraceModIsoSemidirectMod R G)
end
/-- When `G` is finite, `MonoidAlgebra R (Multiplicative G)` is a finite `R`-module. -/
theorem monoidAlgebraMul_finite (R G : Type u) [CommRing R] [Finite G] :
    Module.Finite R (MonoidAlgebra R (Multiplicative G)) :=
  have _ : Finite (Multiplicative G) := Finite.of_equiv G Multiplicative.ofAdd
  Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv R (M := Multiplicative G)).symm
/-- For any group `G`, `MonoidAlgebra R (Multiplicative G)` is a projective `R`-module. -/
theorem monoidAlgebraMul_projective (R G : Type u) [CommRing R] :
    Module.Projective R (MonoidAlgebra R (Multiplicative G)) :=
  Module.Projective.of_basis (MonoidAlgebra.basis (Multiplicative G) R)
section
variable (R G : Type u) [CommRing R] [_root_.SkewLeftBrace G] [Finite G]
/-- When `G` is finite, `(groupAlgebraHopfBrace R G).X` has a right dual in `ModuleCat.{u} R`. -/
@[instance_reducible] noncomputable def groupAlgebraHasRightDual :
    HasRightDual (groupAlgebraHopfBrace R G).X :=
  let _ : Module.Finite R (groupAlgebraHopfBrace R G).X := monoidAlgebraMul_finite R G
  let _ : Module.Projective R (groupAlgebraHopfBrace R G).X := monoidAlgebraMul_projective R G
  ModuleCat.hasRightDualOfFiniteProjective (groupAlgebraHopfBrace R G).X
/-- Final step of Example 3.13 (`[Finite G]`): `{}_{K[𝔾]} Mod ≅ {}_{K[G_⋅]} M^{K[G_∘]^*}`. -/
@[expose] noncomputable def groupAlgebraBraceModIsoDoiHopfMod :
    let _ : HasRightDual (groupAlgebraHopfBrace R G).X := groupAlgebraHasRightDual R G
    Cat.of (BraceMod (groupAlgebraHopfBrace R G)) ≅ Cat.of (@DoiHopfMod (ModuleCat.{u} R) _ _ _
      ((groupAlgebraHopfBrace R G).Xᘁ) (groupAlgebraHopfBrace R G).X
      (let _ := (groupAlgebraHopfBrace R G).hopf₂; (dualHopfObj _ _).toBimonObj)
      (groupAlgebraHopfBrace R G).mon₁ (braceRightDualComodObj (groupAlgebraHopfBrace R G))) :=
  let _ := groupAlgebraHasRightDual R G; braceModIsoDoiHopfMod (groupAlgebraHopfBrace R G)
/-- Full finite Doi--Hopf iso linking `{}_{K[G_⋅ ⋊ G_∘]} Mod` and `{}_{K[G_⋅]} M^{K[G_∘]^*}`. -/
@[expose] noncomputable def groupAlgebraSemidirectModIsoDoiHopfMod :
    let _ : HasRightDual (groupAlgebraHopfBrace R G).X := groupAlgebraHasRightDual R G
    Cat.of (@Mod (ModuleCat.{u} R) _ _ (ModuleCat.{u} R) _ _ (ModuleCat.of R (MonoidAlgebra R
        (Multiplicative G ⋊[skewBraceGammaPrimeAut G] G))) (HopfAlgebra.toHopfObj R _).toMonObj) ≅
      Cat.of (@DoiHopfMod (ModuleCat.{u} R) _ _ _ ((groupAlgebraHopfBrace R G).Xᘁ)
        (groupAlgebraHopfBrace R G).X
        (let _ := (groupAlgebraHopfBrace R G).hopf₂; (dualHopfObj _ _).toBimonObj)
        (groupAlgebraHopfBrace R G).mon₁ (braceRightDualComodObj (groupAlgebraHopfBrace R G))) :=
  let _ := groupAlgebraHasRightDual R G
  (groupAlgebraBraceModIsoSemidirectMod R G).symm.trans (groupAlgebraBraceModIsoDoiHopfMod R G)
/-- The finite-group isomorphism chain composes compatibly. -/
theorem groupAlgebraBraceModIsoSemidirectMod_trans_doiHopfMod :
    let _ : HasRightDual (groupAlgebraHopfBrace R G).X := groupAlgebraHasRightDual R G
    (groupAlgebraBraceModIsoSemidirectMod R G).trans (groupAlgebraSemidirectModIsoDoiHopfMod R G) =
      groupAlgebraBraceModIsoDoiHopfMod R G := by
  let _ := groupAlgebraHasRightDual R G; ext1; simp [groupAlgebraSemidirectModIsoDoiHopfMod]
end
end GroupAlgebraSemidirect

/-! ### 4. Concrete Finite Nontrivial Witnesses -/

section ConcreteWitnesses
/-- On `ZMod4LeftBrace`, `skewBraceGammaPrimeAut` is nontrivial. -/
theorem zmod4_skewBraceGammaPrimeAut_nontrivial :
    skewBraceGammaPrimeAut ZMod4LeftBrace (ZMod4LeftBrace.mk 1) ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun φ : MulAut (Multiplicative ZMod4LeftBrace) ↦
    Multiplicative.toAdd (φ (Multiplicative.ofAdd (ZMod4LeftBrace.mk 1)))) h
  simp only [skewBraceGammaPrimeAut_apply, toAdd_ofAdd, MulAut.one_apply] at h1
  exact absurd h1 (by decide)
/-- Concrete finite witness on `ZMod4LeftBrace` and `ℚ` for Rump, semidirect, and Doi--Hopf. -/
theorem zmod4_rump_and_doiHopf_witness :
    let ℍ := LeftBrace.toHopfBrace ZMod4LeftBrace; let _ : MonObj ℍ.X := ℍ.mon₂
    let ℍs := SkewLeftBrace.toHopfBrace ZMod4LeftBrace; let Reg := BraceMod.regular ℍs
    let R := (rumpModEmbedding ZMod4LeftBrace).obj (Mod.regular ℍ.X)
    let _ := groupAlgebraHasRightDual ℚ ZMod4LeftBrace
    R.smul₁ ((ZMod4LeftBrace.mk 1 : ℍ.X), (ZMod4LeftBrace.mk 1 : R.X)) = ZMod4LeftBrace.mk 1 ∧
      R.smul₂ ((ZMod4LeftBrace.mk 1 : ℍ.X), (ZMod4LeftBrace.mk 1 : R.X)) ≠ ZMod4LeftBrace.mk 1 ∧
      Reg.smul₁ ((ZMod4LeftBrace.mk 1 : ℍs.X), (ZMod4LeftBrace.mk 1 : Reg.X)) ≠
        Reg.smul₂ ((ZMod4LeftBrace.mk 1 : ℍs.X), (ZMod4LeftBrace.mk 1 : Reg.X)) ∧
      (skewBraceModIsoSemidirectMod ZMod4LeftBrace).inv ≫
        (skewBraceModIsoSemidirectMod ZMod4LeftBrace).hom = 𝟙 _ ∧
      (groupAlgebraBraceModIsoDoiHopfMod ℚ ZMod4LeftBrace).inv ≫
        (groupAlgebraBraceModIsoDoiHopfMod ℚ ZMod4LeftBrace).hom = 𝟙 _ := by
  let ℍ := LeftBrace.toHopfBrace ZMod4LeftBrace; let _ : MonObj ℍ.X := ℍ.mon₂
  refine ⟨rumpModEmbedding_obj_smul₁_apply ZMod4LeftBrace (Mod.regular ℍ.X) _ _, fun h ↦ ?_,
    fun h ↦ ?_, (skewBraceModIsoSemidirectMod ZMod4LeftBrace).inv_hom_id,
    (groupAlgebraBraceModIsoDoiHopfMod ℚ ZMod4LeftBrace).inv_hom_id⟩
  · erw [rumpModEmbedding_obj_smul₂_apply, SkewLeftBrace.toHopfBrace_mul₂_apply] at h
    exact absurd (congrArg ZMod4LeftBrace.val h) (by decide)
  · dsimp only at h; rw [BraceMod.regular_smul₁, BraceMod.regular_smul₂] at h
    erw [SkewLeftBrace.toHopfBrace_mul₁_apply, SkewLeftBrace.toHopfBrace_mul₂_apply] at h
    exact absurd (congrArg ZMod4LeftBrace.val h) (by decide)
/-- Concrete finite non-abelian skew brace witness on `S_3` over `ℚ`. -/
theorem perm3_nonabelian_skewBrace_witness :
    let G := TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))
    let _ : Finite G := Finite.of_equiv (Equiv.Perm (Fin 3))
      (Additive.ofMul.trans (TrivialSkewLeftBrace.equiv _).symm)
    let a := TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap (0 : Fin 3) 1))
    let b := TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap (1 : Fin 3) 2))
    let _ := groupAlgebraHasRightDual ℚ G
    skewBraceGammaPrimeAut G a (Multiplicative.ofAdd b) ≠ Multiplicative.ofAdd b ∧
      (groupAlgebraBraceModIsoDoiHopfMod ℚ G).inv ≫
        (groupAlgebraBraceModIsoDoiHopfMod ℚ G).hom = 𝟙 _ := by
  refine ⟨fun h ↦ ?_, (groupAlgebraBraceModIsoDoiHopfMod ℚ _).inv_hom_id⟩
  have h1 := congrArg (fun x : Multiplicative (TrivialSkewLeftBrace
      (Additive (Equiv.Perm (Fin 3)))) ↦ Additive.toMul (Multiplicative.toAdd x).toAdd 0) h
  simp only [skewBraceGammaPrimeAut_apply, toAdd_ofAdd] at h1; exact absurd h1 (by decide)
end ConcreteWitnesses
end Papers.arxiv_2603_22932
