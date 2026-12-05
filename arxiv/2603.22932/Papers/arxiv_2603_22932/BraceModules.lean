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

public import Mathlib.CategoryTheory.Category.Cat
public import Papers.arxiv_2603_22932.GammaPrimeAction

/-!
# Left Modules and Left Actions over a Hopf Brace

This module formalizes Section 3 (lines 618–714) of `arXiv:2603.22932v1` in a non-strict braided
monoidal category `C`, proved under standard Lean axioms:

1. **Left `ℍ`-modules (`BraceMod`, Def. 3.1)**: `gammaModAction`, `IsBraceModCompat`, `BraceMod ℍ`,
   `BraceMod.forget`, `BraceMod.forget₁`, `BraceMod.forget₂`, and `BraceMod.mkIso`.
2. **Remark 3.2 & Examples 3.3–3.4**: `isBraceModCompat_iff_gammaPrime`, `BraceMod.regular`, and
   `BraceMod.ofTrivial`.
3. **The `H₂`-module `(M, Γ_M)` and `{}_{\mathbb{H}}\mathsf{Ac} ≅ {}_{\mathbb{H}}\mathsf{Mod}`**:
   `BraceMod.smul₂_eq_smul₁_gamma` (`\eqref{varphi2expression}`), `BraceMod.gammaModObj`,
   `BraceMod.gamma_smul₁` (`\eqref{GMH1}`), `BraceAct ℍ`, inverse functors `braceActToBraceMod`
   (`U`) and `braceModToBraceAct` (`V`), `braceActIsoBraceMod`, and `braceActEquivBraceMod`.
4. **Example 3.5**: embeddings `BraceMod.ofMod₂Act`, `BraceMod.ofMod₂`.

## Source correspondence & errata

* `Modules_over_Hopf_braces.tex` (`arXiv:2603.22932v1`,
  Section 3, lines 618–714). Source discrepancies: None.
-/

public section

universe v u

namespace Papers.arxiv_2603_22932

open CategoryTheory MonoidalCategory MonObj ComonObj HopfObj
open scoped ModObj MonoidalLeftAction

section BraceModules

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-! ### 1. Left `ℍ`-Modules: `gammaModAction`, `IsBraceModCompat`, and `BraceMod` -/

private lemma inv_smul_hom {H X Y : C} {sX : H ⊗ X ⟶ X} {sY : H ⊗ Y ⟶ Y}
    {f : X ⟶ Y} {g : Y ⟶ X} (hf : g ≫ f = 𝟙 Y) (hg : f ≫ g = 𝟙 X)
    (hs : sX ≫ f = (H ◁ f) ≫ sY) : sY ≫ g = (H ◁ g) ≫ sX := by
  calc sY ≫ g = (H ◁ (g ≫ f)) ≫ sY ≫ g := by rw [hf, whiskerLeft_id, Category.id_comp]
    _ = (H ◁ g) ≫ sX := by
      rw [whiskerLeft_comp_assoc, ← Category.assoc (H ◁ f), ← hs, Category.assoc, hg,
        Category.comp_id]
private lemma leftUnitor_inv_assoc_leftUnitor (X Y : C) :
    ((λ_ X).inv ▷ Y) ≫ (α_ (𝟙_ C) X Y).hom ≫ (λ_ (X ⊗ Y)).hom = 𝟙 (X ⊗ Y) := by monoidal

variable [BraidedCategory C]
/-- Induced action `Γ_M : ℍ.X ⊗ M ⟶ M` (`h ⊗ m ↦ S₁(h_{(1)}) ·₁ (h_{(2)} ·₂ m)`). -/
def gammaModAction (ℍ : HopfBrace C) (M : C) (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) : ℍ.X ⊗ M ⟶ M :=
  (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.antipode₁ ⊗ₘ φ₂) ≫ φ₁
/-- Definitional unfolding of `gammaModAction`. -/
lemma gammaModAction_def (ℍ : HopfBrace C) (M : C) (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) :
    gammaModAction ℍ M φ₁ φ₂ =
      (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.antipode₁ ⊗ₘ φ₂) ≫ φ₁ := by rfl
/-- Compatibility `\eqref{compatmodH}` for `(M, φ₁, φ₂)` to form a left `ℍ`-module. -/
def IsBraceModCompat (ℍ : HopfBrace C) (M : C) (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) : Prop :=
  (ℍ.X ◁ φ₁) ≫ φ₂ = (Δ[ℍ.X] ▷ (ℍ.X ⊗ M)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M ≫
    (ℍ.mul₂ ⊗ₘ gammaModAction ℍ M φ₁ φ₂) ≫ φ₁
/-- Unfolding characterization of `IsBraceModCompat`. -/
@[simp] theorem isBraceModCompat_iff (ℍ : HopfBrace C) (M : C) (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) :
    IsBraceModCompat ℍ M φ₁ φ₂ ↔ (ℍ.X ◁ φ₁) ≫ φ₂ = (Δ[ℍ.X] ▷ (ℍ.X ⊗ M)) ≫
      tensorμ ℍ.X ℍ.X ℍ.X M ≫ (ℍ.mul₂ ⊗ₘ gammaModAction ℍ M φ₁ φ₂) ≫ φ₁ := Iff.rfl

/-- A left `ℍ`-module (`{}_{\mathbb{H}}\mathsf{Mod}`, Def. 3.1). -/
structure BraceMod (ℍ : HopfBrace C) where
  /-- The underlying object in `C`. -/
  X : C
  /-- The left `H₁`-module structure on `X`. -/
  mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ X
  /-- The left `H₂`-module structure on `X`. -/
  mod₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ X
  /-- Compatibility `\eqref{compatmodH}` between `mod₁` and `mod₂`. -/
  compat : IsBraceModCompat ℍ X mod₁.smul mod₂.smul

namespace BraceMod
variable {ℍ : HopfBrace C}
/-- The left `H₁`-action morphism `ℍ.X ⊗ M.X ⟶ M.X` of `M : BraceMod ℍ`. -/
@[expose] def smul₁ (M : BraceMod ℍ) : ℍ.X ⊗ M.X ⟶ M.X := M.mod₁.smul
/-- The left `H₂`-action morphism `ℍ.X ⊗ M.X ⟶ M.X` of `M : BraceMod ℍ`. -/
@[expose] def smul₂ (M : BraceMod ℍ) : ℍ.X ⊗ M.X ⟶ M.X := M.mod₂.smul
/-- Induced action `Γ_M : ℍ.X ⊗ M.X ⟶ M.X` of `M : BraceMod ℍ`. -/
@[expose] def gamma (M : BraceMod ℍ) : ℍ.X ⊗ M.X ⟶ M.X :=
  gammaModAction ℍ M.X M.smul₁ M.smul₂
lemma smul₁_def (M : BraceMod ℍ) : M.smul₁ = M.mod₁.smul := by rfl
lemma smul₂_def (M : BraceMod ℍ) : M.smul₂ = M.mod₂.smul := by rfl
lemma gamma_eq_gammaModAction (M : BraceMod ℍ) :
    M.gamma = gammaModAction ℍ M.X M.smul₁ M.smul₂ := by rfl
lemma gamma_def (M : BraceMod ℍ) : M.gamma =
    (Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.antipode₁ ⊗ₘ M.smul₂) ≫ M.smul₁ := by rfl
@[simp] lemma mk_smul₁ {X : C} (m₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ X)
    (m₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ X) (hc) :
    (BraceMod.mk X m₁ m₂ hc).smul₁ = m₁.smul := by rfl
@[simp] lemma mk_smul₂ {X : C} (m₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ X)
    (m₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ X) (hc) :
    (BraceMod.mk X m₁ m₂ hc).smul₂ = m₂.smul := by rfl
@[simp] lemma mod₁_smul (M : BraceMod ℍ) :
    (@ModObj.smul C _ _ C _ _ ℍ.X ℍ.mon₁ M.X M.mod₁) = M.smul₁ := by rfl
@[simp] lemma mod₂_smul (M : BraceMod ℍ) :
    (@ModObj.smul C _ _ C _ _ ℍ.X ℍ.mon₂ M.X M.mod₂) = M.smul₂ := by rfl
@[reassoc (attr := simp)] lemma one₁_smul₁ (M : BraceMod ℍ) :
    (ℍ.one₁ ▷ M.X) ≫ M.smul₁ = (λ_ M.X).hom := @ModObj.one_smul_self C _ _ ℍ.X ℍ.mon₁ M.X M.mod₁
@[reassoc (attr := simp)] lemma mul₁_smul₁ (M : BraceMod ℍ) :
    (ℍ.mul₁ ▷ M.X) ≫ M.smul₁ = (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₁) ≫ M.smul₁ :=
  @ModObj.mul_smul_self C _ _ ℍ.X ℍ.mon₁ M.X M.mod₁
@[reassoc] lemma mul₁_smul₁_flip (M : BraceMod ℍ) :
    (ℍ.X ◁ M.smul₁) ≫ M.smul₁ = (α_ ℍ.X ℍ.X M.X).inv ≫ (ℍ.mul₁ ▷ M.X) ≫ M.smul₁ :=
  @ModObj.mul_smul_self_flip C _ _ ℍ.X ℍ.mon₁ M.X M.mod₁
@[reassoc (attr := simp)] lemma one₂_smul₂ (M : BraceMod ℍ) :
    (ℍ.one₂ ▷ M.X) ≫ M.smul₂ = (λ_ M.X).hom := @ModObj.one_smul_self C _ _ ℍ.X ℍ.mon₂ M.X M.mod₂
@[reassoc (attr := simp)] lemma mul₂_smul₂ (M : BraceMod ℍ) :
    (ℍ.mul₂ ▷ M.X) ≫ M.smul₂ = (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₂) ≫ M.smul₂ :=
  @ModObj.mul_smul_self C _ _ ℍ.X ℍ.mon₂ M.X M.mod₂
@[reassoc] lemma mul₂_smul₂_flip (M : BraceMod ℍ) :
    (ℍ.X ◁ M.smul₂) ≫ M.smul₂ = (α_ ℍ.X ℍ.X M.X).inv ≫ (ℍ.mul₂ ▷ M.X) ≫ M.smul₂ :=
  @ModObj.mul_smul_self_flip C _ _ ℍ.X ℍ.mon₂ M.X M.mod₂
/-- Compatibility equation `\eqref{compatmodH}` for `M : BraceMod ℍ`. -/
@[reassoc] theorem compat_eq (M : BraceMod ℍ) : (ℍ.X ◁ M.smul₁) ≫ M.smul₂ =
    (Δ[ℍ.X] ▷ (ℍ.X ⊗ M.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M.X ≫ (ℍ.mul₂ ⊗ₘ M.gamma) ≫ M.smul₁ :=
  M.compat
/-- Extensionality for `BraceMod ℍ` via heterogeneous equality of module structures. -/
theorem ext {M N : BraceMod ℍ} (hX : M.X = N.X)
    (h₁ : HEq M.mod₁ N.mod₁) (h₂ : HEq M.mod₂ N.mod₂) : M = N := by
  cases M; cases N; cases hX; cases h₁; cases h₂; rfl
/-- Extensionality for `BraceMod ℍ` via equality of `H₁`- and `H₂`-action morphisms. -/
theorem ext_smul {M N : BraceMod ℍ} (hX : M.X = N.X)
    (h₁ : M.smul₁ ≫ eqToHom hX = (ℍ.X ◁ eqToHom hX) ≫ N.smul₁)
    (h₂ : M.smul₂ ≫ eqToHom hX = (ℍ.X ◁ eqToHom hX) ≫ N.smul₂) : M = N := by
  rcases M with ⟨X, m₁, m₂, c⟩; rcases N with ⟨Y, n₁, n₂, d⟩; dsimp only at hX; subst hX
  simp only [mk_smul₁, mk_smul₂, eqToHom_refl, whiskerLeft_id,
    Category.id_comp, Category.comp_id] at h₁ h₂
  obtain rfl : m₁ = n₁ := let _ := ℍ.mon₁; ModObj.ext m₁ n₁ h₁
  obtain rfl : m₂ = n₂ := let _ := ℍ.mon₂; ModObj.ext m₂ n₂ h₂; rfl

/-- A morphism `f : M ⟶ N` in `BraceMod ℍ` is simultaneously `H₁`- and `H₂`-linear. -/
structure Hom (M N : BraceMod ℍ) where
  /-- The underlying morphism `M.X ⟶ N.X` in `C`. -/
  hom : M.X ⟶ N.X
  /-- `H₁`-linearity with respect to `M.mod₁` and `N.mod₁`. -/
  isModHom₁ : @IsModHom C _ _ C _ _ ℍ.X ℍ.mon₁ M.X N.X M.mod₁ N.mod₁ hom := by cat_disch
  /-- `H₂`-linearity with respect to `M.mod₂` and `N.mod₂`. -/
  isModHom₂ : @IsModHom C _ _ C _ _ ℍ.X ℍ.mon₂ M.X N.X M.mod₂ N.mod₂ hom := by cat_disch
@[ext] theorem Hom.ext {M N : BraceMod ℍ} {f g : Hom M N} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl
/-- Construct a morphism in `BraceMod ℍ` from explicit `H₁`- and `H₂`-linearity proofs. -/
def Hom.mk' {M N : BraceMod ℍ} (f : M.X ⟶ N.X)
    (h₁ : M.smul₁ ≫ f = (ℍ.X ◁ f) ≫ N.smul₁ := by cat_disch)
    (h₂ : M.smul₂ ≫ f = (ℍ.X ◁ f) ≫ N.smul₂ := by cat_disch) : Hom M N :=
  ⟨f, @IsModHom.mk C _ _ C _ _ ℍ.X ℍ.mon₁ M.X N.X M.mod₁ N.mod₁ f h₁,
    @IsModHom.mk C _ _ C _ _ ℍ.X ℍ.mon₂ M.X N.X M.mod₂ N.mod₂ f h₂⟩
@[simp] lemma Hom.mk'_hom {M N : BraceMod ℍ} (f : M.X ⟶ N.X) (h₁ h₂) :
    (Hom.mk' f h₁ h₂).hom = f := by rfl
/-- Category structure on `BraceMod ℍ` (`{}_{\mathbb{H}}\mathsf{Mod}`). -/
instance instCategory : Category (BraceMod ℍ) where
  Hom := Hom
  id M := ⟨𝟙 M.X, let _ := ℍ.mon₁; let _ := M.mod₁; inferInstance,
    let _ := ℍ.mon₂; let _ := M.mod₂; inferInstance⟩
  comp {M N K} f g := ⟨f.hom ≫ g.hom,
    let _ := ℍ.mon₁; let _ := M.mod₁; let _ := N.mod₁; let _ := K.mod₁
    let _ := f.isModHom₁; let _ := g.isModHom₁; inferInstance,
    let _ := ℍ.mon₂; let _ := M.mod₂; let _ := N.mod₂; let _ := K.mod₂
    let _ := f.isModHom₂; let _ := g.isModHom₂; inferInstance⟩
@[simp] lemma id_hom (M : BraceMod ℍ) : Hom.hom (𝟙 M) = 𝟙 M.X := by rfl
@[reassoc, simp] lemma comp_hom {M N K : BraceMod ℍ} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl
@[ext] theorem hom_ext {M N : BraceMod ℍ} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h
@[simp] lemma eqToHom_hom {M N : BraceMod ℍ} (h : M = N) :
    (eqToHom h).hom = eqToHom (congrArg BraceMod.X h) := by subst h; rfl
@[reassoc (attr := simp)] lemma smul₁_hom {M N : BraceMod ℍ} (f : M ⟶ N) :
    M.smul₁ ≫ f.hom = (ℍ.X ◁ f.hom) ≫ N.smul₁ :=
  @IsModHom.smul_hom C _ _ C _ _ ℍ.X ℍ.mon₁ M.X N.X M.mod₁ N.mod₁ f.hom f.isModHom₁
@[reassoc (attr := simp)] lemma smul₂_hom {M N : BraceMod ℍ} (f : M ⟶ N) :
    M.smul₂ ≫ f.hom = (ℍ.X ◁ f.hom) ≫ N.smul₂ :=
  @IsModHom.smul_hom C _ _ C _ _ ℍ.X ℍ.mon₂ M.X N.X M.mod₂ N.mod₂ f.hom f.isModHom₂
/-- Faithful conservative forgetful functor `BraceMod ℍ ⥤ C`. -/
@[expose] def forget (ℍ : HopfBrace C) : BraceMod ℍ ⥤ C where obj M := M.X; map f := f.hom
@[simp] lemma forget_obj (M : BraceMod ℍ) : (forget ℍ).obj M = M.X := by rfl
@[simp] lemma forget_map {M N : BraceMod ℍ} (f : M ⟶ N) : (forget ℍ).map f = f.hom := by rfl
instance instFaithfulForget : (forget ℍ).Faithful where map_injective h := Hom.ext h
instance instReflectsIsomorphismsForget : (forget ℍ).ReflectsIsomorphisms where
  reflects {M N} f e := by
    let _ : IsIso f.hom := e
    exact ⟨⟨Hom.mk' (inv f.hom)
      (inv_smul_hom (IsIso.inv_hom_id f.hom) (IsIso.hom_inv_id f.hom) (smul₁_hom f))
      (inv_smul_hom (IsIso.inv_hom_id f.hom) (IsIso.hom_inv_id f.hom) (smul₂_hom f)),
      hom_ext (by simp), hom_ext (by simp)⟩⟩
/-- Forgetful functor `BraceMod ℍ ⥤ ℍ.Mod₁`. -/
@[expose] def forget₁ (ℍ : HopfBrace C) : BraceMod ℍ ⥤ ℍ.Mod₁ where
  obj M := let _ := ℍ.mon₁; let _ := M.mod₁; ⟨M.X⟩
  map {M N} f := let _ := ℍ.mon₁; let _ := M.mod₁; let _ := N.mod₁; let _ := f.isModHom₁; ⟨f.hom⟩
@[simp] lemma forget₁_obj_X (M : BraceMod ℍ) :
    @Mod.X C _ _ C _ _ ℍ.X ℍ.mon₁ ((forget₁ ℍ).obj M) = M.X := by rfl
@[simp] lemma forget₁_map_hom {M N : BraceMod ℍ} (f : M ⟶ N) :
    @Mod.Hom.hom C _ _ C _ _ ℍ.X ℍ.mon₁ ((forget₁ ℍ).obj M) ((forget₁ ℍ).obj N)
      ((forget₁ ℍ).map f) = f.hom := by rfl
instance instFaithfulForget₁ : (forget₁ ℍ).Faithful where
  map_injective h := let _ := ℍ.mon₁; Hom.ext (congrArg Mod.Hom.hom h)
/-- Forgetful functor `BraceMod ℍ ⥤ ℍ.Mod₂`. -/
@[expose] def forget₂ (ℍ : HopfBrace C) : BraceMod ℍ ⥤ ℍ.Mod₂ where
  obj M := let _ := ℍ.mon₂; let _ := M.mod₂; ⟨M.X⟩
  map {M N} f := let _ := ℍ.mon₂; let _ := M.mod₂; let _ := N.mod₂; let _ := f.isModHom₂; ⟨f.hom⟩
@[simp] lemma forget₂_obj_X (M : BraceMod ℍ) :
    @Mod.X C _ _ C _ _ ℍ.X ℍ.mon₂ ((forget₂ ℍ).obj M) = M.X := by rfl
@[simp] lemma forget₂_map_hom {M N : BraceMod ℍ} (f : M ⟶ N) :
    @Mod.Hom.hom C _ _ C _ _ ℍ.X ℍ.mon₂ ((forget₂ ℍ).obj M) ((forget₂ ℍ).obj N)
      ((forget₂ ℍ).map f) = f.hom := by rfl
instance instFaithfulForget₂ : (forget₂ ℍ).Faithful where
  map_injective h := let _ := ℍ.mon₂; Hom.ext (congrArg Mod.Hom.hom h)
/-- Construct an isomorphism in `BraceMod ℍ` from `e : M.X ≅ N.X` and forward linearity. -/
def mkIso {M N : BraceMod ℍ} (e : M.X ≅ N.X)
    (h₁ : M.smul₁ ≫ e.hom = (ℍ.X ◁ e.hom) ≫ N.smul₁ := by cat_disch)
    (h₂ : M.smul₂ ≫ e.hom = (ℍ.X ◁ e.hom) ≫ N.smul₂ := by cat_disch) : M ≅ N :=
  ⟨Hom.mk' e.hom h₁ h₂, Hom.mk' e.inv (inv_smul_hom e.inv_hom_id e.hom_inv_id h₁)
    (inv_smul_hom e.inv_hom_id e.hom_inv_id h₂), hom_ext (by simp), hom_ext (by simp)⟩
@[simp] lemma mkIso_hom_hom {M N : BraceMod ℍ} (e : M.X ≅ N.X) (h₁ h₂) :
    (mkIso e h₁ h₂).hom.hom = e.hom := by rfl
@[simp] lemma mkIso_inv_hom {M N : BraceMod ℍ} (e : M.X ≅ N.X) (h₁ h₂) :
    (mkIso e h₁ h₂).inv.hom = e.inv := by rfl
end BraceMod

/-! ### 2. Remark 3.2 and Examples 3.3–3.4 -/

/-- Remark 3.2: equivalence of the `Γ_M`-based and `Γ'_{H₁}`-based compatibility right-hand
sides for any left `H₁`-module `(M, mod₁)` and morphism `φ₂ : ℍ.X ⊗ M ⟶ M`. -/
theorem compat_rhs_gammaModAction_eq_gammaPrime (ℍ : HopfBrace C) (M : C)
    (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M) (φ₂ : ℍ.X ⊗ M ⟶ M) :
    (Δ[ℍ.X] ▷ (ℍ.X ⊗ M)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M ≫
        (ℍ.mul₂ ⊗ₘ gammaModAction ℍ M mod₁.smul φ₂) ≫ mod₁.smul =
      (Δ[ℍ.X] ▷ (ℍ.X ⊗ M)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M ≫ (ℍ.gammaPrime ⊗ₘ φ₂) ≫ mod₁.smul := by
  let _ := ℍ.mon₁; rw [gammaModAction_def, ℍ.gammaPrime_def]
  conv_lhs =>
    enter [2, 2]; rw [tensorHom_def' ℍ.mul₂]; simp only [whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc, ← Category.assoc ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.antipode₁ ⊗ₘ φ₂)),
      ← tensorHom_def' ℍ.mul₂ (ℍ.antipode₁ ⊗ₘ φ₂)]
  conv_rhs =>
    enter [2, 2]; rw [tensorHom_def _ φ₂]; simp only [comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc, ← Category.assoc ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ▷ (ℍ.X ⊗ M)),
      ← tensorHom_def (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) φ₂]
  have hnatL := (tensorμ_natural_left (𝟙 ℍ.X) Δ[ℍ.X] ℍ.X M).symm
  have hnatR := (tensorμ_natural_left Δ[ℍ.X] (𝟙 ℍ.X) ℍ.X M).symm
  simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at hnatL hnatR
  have hbraid : ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ (ℍ.X ⊗ M)) ≫ tensorμ ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X M ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (α_ ℍ.X ℍ.X M).hom) = tensorμ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X M ≫
      ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ (ℍ.X ⊗ M)) ≫ ((ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ▷ (ℍ.X ⊗ M)) ≫
        ((α_ ℍ.X ℍ.X ℍ.X).inv ▷ (ℍ.X ⊗ M)) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ M)).hom := by
    dsimp only [tensorμ]; simp only [BraidedCategory.braiding_tensor_left_hom, comp_whiskerRight]
    monoidal
  have hmul : (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ M)).hom ≫ (ℍ.mul₂ ⊗ₘ (ℍ.antipode₁ ⊗ₘ φ₂)) ≫
        (ℍ.X ◁ mod₁.smul) ≫ mod₁.smul =
      ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ⊗ₘ φ₂) ≫ (ℍ.mul₁ ▷ M) ≫ mod₁.smul := by
    rw [← associator_naturality_assoc, @ModObj.mul_smul_self_flip C _ _ ℍ.X ℍ.mon₁ M mod₁,
      Iso.hom_inv_id_assoc]; rfl
  rw [reassoc_of% hnatL, reassoc_of% hnatR, ← comp_whiskerRight_assoc, ComonObj.comul_assoc,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc, reassoc_of% hbraid, hmul]
/-- Remark 3.2: equivalence of `IsBraceModCompat` with `\eqref{compatmodHprime}`. -/
theorem isBraceModCompat_iff_gammaPrime (ℍ : HopfBrace C) (M : C)
    (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M) (φ₂ : ℍ.X ⊗ M ⟶ M) :
    IsBraceModCompat ℍ M mod₁.smul φ₂ ↔ (ℍ.X ◁ mod₁.smul) ≫ φ₂ =
      (Δ[ℍ.X] ▷ (ℍ.X ⊗ M)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M ≫ (ℍ.gammaPrime ⊗ₘ φ₂) ≫ mod₁.smul := by
  rw [isBraceModCompat_iff, compat_rhs_gammaModAction_eq_gammaPrime]

namespace BraceMod
/-- Remark 3.2: `\eqref{compatmodHprime}` in terms of `ℍ.gammaPrime`. -/
@[reassoc] theorem compat_eq_gammaPrime {ℍ : HopfBrace C} (M : BraceMod ℍ) :
    (ℍ.X ◁ M.smul₁) ≫ M.smul₂ = (Δ[ℍ.X] ▷ (ℍ.X ⊗ M.X)) ≫
      tensorμ ℍ.X ℍ.X ℍ.X M.X ≫ (ℍ.gammaPrime ⊗ₘ M.smul₂) ≫ M.smul₁ :=
  (isBraceModCompat_iff_gammaPrime ℍ M.X M.mod₁ M.smul₂).mp M.compat
/-- Example 3.3: regular left `ℍ`-module `(ℍ.X, ℍ.mul₁, ℍ.mul₂)`. -/
@[expose] def regular (ℍ : HopfBrace C) : BraceMod ℍ where
  X := ℍ.X; mod₁ := @ModObj.regular C _ _ ℍ.X ℍ.mon₁; mod₂ := @ModObj.regular C _ _ ℍ.X ℍ.mon₂
  compat := by
    rw [isBraceModCompat_iff, gammaModAction_def]
    simpa [HopfBrace.gamma_def] using ℍ.mul₂_mul₁_gamma
@[simp] lemma regular_X (ℍ : HopfBrace C) : (regular ℍ).X = ℍ.X := by rfl
@[simp] lemma regular_smul₁ (ℍ : HopfBrace C) : (regular ℍ).smul₁ = ℍ.mul₁ := by rfl
@[simp] lemma regular_smul₂ (ℍ : HopfBrace C) : (regular ℍ).smul₂ = ℍ.mul₂ := by rfl
@[simp] theorem regular_gamma (ℍ : HopfBrace C) : (regular ℍ).gamma = ℍ.gamma := by
  rw [gamma_def, ℍ.gamma_def]; rfl
private lemma gammaModAction_trivial (H : C) [HopfObj H] (M : Mod C H) :
    gammaModAction (HopfBrace.trivial H) M.X M.mod.smul M.mod.smul =
      (ε[H] ▷ M.X) ≫ (λ_ M.X).hom := by
  let φ : H ⊗ M.X ⟶ M.X := γ[H, M.X]
  change (Δ[H] ▷ M.X) ≫ (α_ H H M.X).hom ≫ (𝒮[H] ⊗ₘ φ) ≫ φ = (ε[H] ▷ M.X) ≫ (λ_ M.X).hom
  rw [tensorHom_def 𝒮[H] φ, Category.assoc, ModObj.mul_smul_self_flip (M := H) M.X,
    ← Category.assoc (α_ H H M.X).hom, ← associator_naturality_left, Category.assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Category.assoc Δ[H], HopfObj.antipode_left, comp_whiskerRight_assoc, ModObj.one_smul_self]
/-- Example 3.4: left `H`-module `M` over `HopfBrace.trivial H` with `φ₁ = φ₂ = γ[H, M.X]`. -/
@[expose] def ofTrivial (H : C) [HopfObj H] (M : Mod C H) : BraceMod (HopfBrace.trivial H) where
  X := M.X; mod₁ := M.mod; mod₂ := M.mod
  compat := by
    rw [isBraceModCompat_iff]
    let φ : H ⊗ M.X ⟶ M.X := γ[H, M.X]
    change (H ◁ φ) ≫ φ = (Δ[H] ▷ (H ⊗ M.X)) ≫ tensorμ H H H M.X ≫
      (μ[H] ⊗ₘ gammaModAction (HopfBrace.trivial H) M.X M.mod.smul M.mod.smul) ≫ φ
    rw [gammaModAction_trivial, tensorHom_def' μ[H], whiskerLeft_comp_assoc]
    have hnat := (tensorμ_natural_left (𝟙 H) ε[H] H M.X).symm
    rw [id_tensorHom, id_whiskerRight, id_tensorHom] at hnat
    have hcoh : ((ρ_ H).inv ▷ (H ⊗ M.X)) ≫ tensorμ H (𝟙_ C) H M.X ≫
        ((H ⊗ H) ◁ (λ_ M.X).hom) = (α_ H H M.X).inv := by
      simp only [tensorμ, braiding_tensorUnit_left]; monoidal
    rw [Category.assoc, Category.assoc, reassoc_of% hnat, ← comp_whiskerRight_assoc,
      ComonObj.comul_counit, reassoc_of% hcoh, ModObj.mul_smul_self_flip (M := H) M.X]
@[simp] lemma ofTrivial_X (H : C) [HopfObj H] (M : Mod C H) : (ofTrivial H M).X = M.X := by rfl
@[simp] lemma ofTrivial_smul₁ (H : C) [HopfObj H] (M : Mod C H) :
    (ofTrivial H M).smul₁ = γ[H, M.X] := by rfl
@[simp] lemma ofTrivial_smul₂ (H : C) [HopfObj H] (M : Mod C H) :
    (ofTrivial H M).smul₂ = γ[H, M.X] := by rfl
@[simp] theorem ofTrivial_gamma (H : C) [HopfObj H] (M : Mod C H) :
    (ofTrivial H M).gamma = (ε[H] ▷ M.X) ≫ (λ_ M.X).hom := gammaModAction_trivial H M

/-! ### 3. `(M, Γ_M)` as a Left `H₂`-Module and `BraceAct ℍ ≅ BraceMod ℍ` -/

variable {ℍ : HopfBrace C}
private lemma conv_action_cancel (M : C) (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M)
    {D : C} [ComonObj D] (s₁ s₂ : D ⟶ ℍ.X)
    (hconv : Δ[D] ≫ (s₁ ⊗ₘ s₂) ≫ ℍ.mul₁ = ε[D] ≫ ℍ.one₁) (f : D ⊗ M ⟶ M) :
    (Δ[D] ▷ M) ≫ (α_ D D M).hom ≫
        (s₁ ⊗ₘ ((Δ[D] ▷ M) ≫ (α_ D D M).hom ≫ (s₂ ⊗ₘ f) ≫ mod₁.smul)) ≫ mod₁.smul = f := by
  let _ := ℍ.mon₁
  rw [tensorHom_def s₁]; simp only [whiskerLeft_comp, Category.assoc]
  rw [ModObj.mul_smul_self_flip (M := ℍ.X) M, ← Category.assoc (ℍ.X ◁ (s₂ ⊗ₘ f)),
    tensorHom_def s₂ f, whiskerLeft_comp, Category.assoc, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    ← Category.assoc (ℍ.X ◁ (s₂ ▷ (D ⊗ M))), associator_inv_naturality_middle]
  have hp : ((α_ D D D).hom ▷ M) ≫ (α_ D (D ⊗ D) M).hom ≫ (D ◁ (α_ D D M).hom) ≫
      (α_ D D (D ⊗ M)).inv = (α_ (D ⊗ D) D M).hom := by monoidal
  have hco : (Δ[D] ▷ M) ≫ (α_ D D M).hom ≫ (s₁ ▷ (D ⊗ M)) ≫ (ℍ.X ◁ (Δ[D] ▷ M)) ≫
        (ℍ.X ◁ (α_ D D M).hom) ≫ (α_ ℍ.X D (D ⊗ M)).inv =
      (Δ[D] ▷ M) ≫ (α_ D D M).hom ≫ (Δ[D] ▷ (D ⊗ M)) ≫ ((s₁ ▷ D) ▷ (D ⊗ M)) := by
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc Δ[D] (D ◁ Δ[D]), ComonObj.comul_assoc, comp_whiskerRight_assoc,
      comp_whiskerRight_assoc, associator_inv_naturality_left, reassoc_of% hp,
      ← associator_naturality_left_assoc]
  simp only [Category.assoc]; rw [reassoc_of% hco, ← comp_whiskerRight_assoc Δ[D],
    ← comp_whiskerRight_assoc _ (ℍ.X ◁ s₂), ← comp_whiskerRight_assoc _ μ[ℍ.X],
    Category.assoc Δ[D], ℍ.hopf₁_mul, ← tensorHom_def s₁ s₂, Category.assoc Δ[D], hconv,
    comp_whiskerRight_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc Δ[D] (ε[D] ▷ D), ComonObj.counit_comul, ← whisker_exchange_assoc,
    ← ℍ.hopf₁_one, ModObj.one_smul_self, leftUnitor_naturality,
    reassoc_of% (leftUnitor_inv_assoc_leftUnitor D M)]
private lemma cancel_left_smul₁_inv (M : C) (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M)
    {D : C} [ComonObj D] (m : D ⟶ ℍ.X) [IsComonHom m] (f : D ⊗ M ⟶ M) :
    (Δ[D] ▷ M) ≫ (α_ D D M).hom ≫
        ((m ≫ ℍ.antipode₁) ⊗ₘ ((Δ[D] ▷ M) ≫ (α_ D D M).hom ≫ (m ⊗ₘ f) ≫ mod₁.smul)) ≫
        mod₁.smul = f :=
  conv_action_cancel M mod₁ (m ≫ ℍ.antipode₁) m (by
    have hm : ((m ≫ ℍ.antipode₁) ⊗ₘ m) = (m ⊗ₘ m) ≫ (ℍ.antipode₁ ▷ ℍ.X) := by
      symm; rw [← tensorHom_id ℍ.antipode₁ ℍ.X, tensorHom_comp_tensorHom, Category.comp_id]
    rw [hm]; simp only [← Category.assoc]; rw [← IsComonHom.hom_comul]
    simp only [Category.assoc]; rw [ℍ.antipode₁_left, IsComonHom.hom_counit_assoc]) f
private lemma cancel_left_smul₁ (M : BraceMod ℍ) {D : C} [ComonObj D] (m : D ⟶ ℍ.X)
    [IsComonHom m] {f₁ f₂ : D ⊗ M.X ⟶ M.X}
    (h : (Δ[D] ▷ M.X) ≫ (α_ D D M.X).hom ≫ (m ⊗ₘ f₁) ≫ M.smul₁ =
      (Δ[D] ▷ M.X) ≫ (α_ D D M.X).hom ≫ (m ⊗ₘ f₂) ≫ M.smul₁) : f₁ = f₂ := by
  have h1 := cancel_left_smul₁_inv (ℍ := ℍ) M.X M.mod₁ m f₁
  have h2 := cancel_left_smul₁_inv (ℍ := ℍ) M.X M.mod₁ m f₂
  change _ ≫ _ ≫ (_ ⊗ₘ (_ ≫ _ ≫ (_ ⊗ₘ f₁) ≫ M.smul₁)) ≫ M.smul₁ = f₁ at h1
  change _ ≫ _ ≫ (_ ⊗ₘ (_ ≫ _ ≫ (_ ⊗ₘ f₂) ≫ M.smul₁)) ≫ M.smul₁ = f₂ at h2
  rw [← h1, h, h2]
/-- Formula `\eqref{varphi2expression}` expressing `M.smul₂` via `M.smul₁` and `M.gamma`. -/
theorem smul₂_eq_smul₁_gamma (M : BraceMod ℍ) :
    M.smul₂ = (Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.gamma) ≫ M.smul₁ := by
  symm; rw [gamma_def, ← id_tensorHom ℍ.X]; exact conv_action_cancel M.X M.mod₁
    (𝟙 ℍ.X) ℍ.antipode₁ (by rw [id_tensorHom]; exact ℍ.antipode₁_right) M.smul₂
private lemma one₂_conv_smul₁ (M : C) (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M)
    (s : ℍ.X ⟶ ℍ.X) (hs : ℍ.one₂ ≫ s = ℍ.one₁) (φ₂ : ℍ.X ⊗ M ⟶ M)
    (hφ₂ : (ℍ.one₂ ▷ M) ≫ φ₂ = (λ_ M).hom) :
    (ℍ.one₂ ▷ M) ≫ (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (s ⊗ₘ φ₂) ≫ mod₁.smul =
      (λ_ M).hom := by
  let _ := ℍ.mon₁
  rw [← comp_whiskerRight_assoc, ℍ.one₂_comul, comp_whiskerRight_assoc]
  have h1 : ((ℍ.one₂ ⊗ₘ ℍ.one₂) ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (s ⊗ₘ φ₂) =
      (α_ (𝟙_ C) (𝟙_ C) M).hom ≫ ((ℍ.one₂ ≫ s) ⊗ₘ ((ℍ.one₂ ▷ M) ≫ φ₂)) := by
    rw [← tensorHom_id (ℍ.one₂ ⊗ₘ ℍ.one₂) M, associator_naturality_assoc, tensorHom_id,
      tensorHom_comp_tensorHom]
  rw [reassoc_of% h1, hs, hφ₂, tensorHom_def'_assoc ℍ.one₁ (λ_ M).hom,
    ← ℍ.hopf₁_one, ModObj.one_smul_self]; monoidal
/-- Left unitality of `M.gamma` with respect to `ℍ.one₂`. -/
@[reassoc (attr := simp)] theorem one₂_gamma (M : BraceMod ℍ) :
    (ℍ.one₂ ▷ M.X) ≫ M.gamma = (λ_ M.X).hom := by
  rw [gamma_def]; exact one₂_conv_smul₁ M.X M.mod₁ ℍ.antipode₁
    (by rw [← ℍ.one₁_eq_one₂, ℍ.one₁_antipode₁]) M.smul₂ M.one₂_smul₂
private lemma tensorμ_assoc_whiskerRight_mod (A B X D E : C) :
    (α_ (A ⊗ B) (X ⊗ D) E).inv ≫ (tensorμ A B X D ▷ E) =
      ((A ⊗ B) ◁ (α_ X D E).hom) ≫ tensorμ A B X (D ⊗ E) ≫
        ((A ⊗ X) ◁ (α_ B D E).inv) ≫ (α_ (A ⊗ X) (B ⊗ D) E).inv := by
  simp only [tensorμ]; monoidal
private lemma mul₂_gamma_coh (H E : C) [ComonObj H] :
    (α_ H H E).hom ≫ (H ◁ (Δ[H] ▷ E)) ≫ (H ◁ (α_ H H E).hom) ≫
        (Δ[H] ▷ (H ⊗ (H ⊗ E))) ≫ tensorμ H H H (H ⊗ E) =
      (Δ[H ⊗ H] ▷ E) ≫ (α_ (H ⊗ H) (H ⊗ H) E).hom ≫ ((H ⊗ H) ◁ (α_ H H E).hom) := by
  rw [Comon.tensorObj_comul, comp_whiskerRight_assoc]
  have hΔ : (α_ H H E).hom ≫ (H ◁ (Δ[H] ▷ E)) ≫ (H ◁ (α_ H H E).hom) ≫
        (Δ[H] ▷ (H ⊗ (H ⊗ E))) =
      ((Δ[H] ⊗ₘ Δ[H]) ▷ E) ≫ (α_ (H ⊗ H) (H ⊗ H) E).hom ≫ ((H ⊗ H) ◁ (α_ H H E).hom) := by
    rw [← whiskerLeft_comp_assoc, whisker_exchange, whiskerLeft_comp,
      ← Category.assoc (α_ H H E).hom, ← associator_naturality_left, Category.assoc,
      ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← tensorHom_def Δ[H] Δ[H]]
  rw [reassoc_of% hΔ]; congr 1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp,
    Iso.inv_hom_id, whiskerLeft_id, Category.comp_id] using congrArg
      ((α_ (H ⊗ H) (H ⊗ H) E).hom ≫ · ≫ (α_ (H ⊗ H) (H ⊗ H) E).hom ≫
        ((H ⊗ H) ◁ (α_ H H E).hom)) (tensorμ_assoc_whiskerRight_mod H H H H E).symm
private lemma mul₂_push_comul (ℍ : HopfBrace C) {X : C} (ψ : ℍ.X ⊗ X ⟶ X) :
    (Δ[ℍ.X ⊗ ℍ.X] ▷ X) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) X).hom ≫
        (ℍ.mul₂ ⊗ₘ ((ℍ.mul₂ ▷ X) ≫ ψ)) =
      (ℍ.mul₂ ▷ X) ≫ (Δ[ℍ.X] ▷ X) ≫ (α_ ℍ.X ℍ.X X).hom ≫ (ℍ.X ◁ ψ) := by
  let _ := ℍ.isComonHom_mul₂
  have hf : (ℍ.mul₂ ⊗ₘ ((ℍ.mul₂ ▷ X) ≫ ψ)) = (ℍ.mul₂ ⊗ₘ (ℍ.mul₂ ⊗ₘ 𝟙 X)) ≫ (ℍ.X ◁ ψ) := by
    rw [← tensorHom_id ℍ.mul₂ X, ← Category.comp_id ℍ.mul₂, ← tensorHom_comp_tensorHom,
      Category.comp_id, id_tensorHom]
  rw [hf, ← associator_naturality_assoc, tensorHom_id, ← comp_whiskerRight_assoc,
    ← IsComonHom.hom_comul, comp_whiskerRight_assoc]
/-- Left `H₂`-action associativity of `M.gamma`. -/
@[reassoc (attr := simp)] theorem mul₂_gamma (M : BraceMod ℍ) :
    (ℍ.mul₂ ▷ M.X) ≫ M.gamma = (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.gamma) ≫ M.gamma := by
  let _ := ℍ.isComonHom_mul₂; apply M.cancel_left_smul₁ ℍ.mul₂
  conv_lhs =>
    rw [reassoc_of% (mul₂_push_comul ℍ M.gamma), ← M.smul₂_eq_smul₁_gamma, M.mul₂_smul₂]
    enter [2, 1]; rw [M.smul₂_eq_smul₁_gamma]
  conv_lhs => simp only [whiskerLeft_comp, Category.assoc]; rw [M.compat_eq]
  have hnat : (ℍ.X ◁ (ℍ.X ◁ M.gamma)) ≫ (Δ[ℍ.X] ▷ (ℍ.X ⊗ M.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M.X ≫
        (ℍ.mul₂ ⊗ₘ M.gamma) = (Δ[ℍ.X] ▷ (ℍ.X ⊗ (ℍ.X ⊗ M.X))) ≫
      tensorμ ℍ.X ℍ.X ℍ.X (ℍ.X ⊗ M.X) ≫ (ℍ.mul₂ ⊗ₘ ((ℍ.X ◁ M.gamma) ≫ M.gamma)) := by
    rw [whisker_exchange_assoc, ← id_tensorHom ℍ.X M.gamma, tensorμ_natural_right_assoc,
      whiskerLeft_id, tensorHom_comp_tensorHom, Category.id_comp, id_tensorHom]
  rw [reassoc_of% hnat, reassoc_of% (mul₂_gamma_coh ℍ.X M.X),
    ← id_tensorHom (ℍ.X ⊗ ℍ.X) (α_ ℍ.X ℍ.X M.X).hom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]
/-- The left `H₂`-module structure `(M.X, Γ_M)` induced by `M.gamma`. -/
@[expose, instance_reducible]
def gammaModObj (M : BraceMod ℍ) : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ M.X := let _ := ℍ.mon₂
  { smul := M.gamma
    one_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]; exact M.one₂_gamma
    mul_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
        selfLeftAction_actionAssocIso]; exact M.mul₂_gamma }
@[simp] lemma gammaModObj_smul (M : BraceMod ℍ) :
    (@ModObj.smul C _ _ C _ _ ℍ.X ℍ.mon₂ M.X M.gammaModObj) = M.gamma := by rfl
private lemma gamma_smul_coh (H M : C) [ComonObj H] :
    (Δ[H] ▷ (H ⊗ M)) ≫ (α_ H H (H ⊗ M)).hom ≫ (H ◁ (Δ[H] ▷ (H ⊗ M))) ≫
        (H ◁ tensorμ H H H M) ≫ (α_ H (H ⊗ H) (H ⊗ M)).inv =
      (Δ[H] ▷ (H ⊗ M)) ≫ tensorμ H H H M ≫ (((Δ[H] ▷ H) ≫ (α_ H H H).hom) ▷ (H ⊗ M)) := by
  have hnat := (tensorμ_natural_left Δ[H] (𝟙 H) H M).symm
  rw [tensorHom_id, id_whiskerRight, tensorHom_id] at hnat
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_assoc,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight (Δ[H] ▷ H) (α_ H H H).hom,
    reassoc_of% hnat]; congr 2; simp only [tensorμ]; monoidal
/-- Identity `\eqref{GMH1}`: `M.smul₁` is `H₂`-linear
`ℍ.gammaModObj ⊗ M.gammaModObj ⟶ M.gammaModObj`. -/
@[reassoc] theorem gamma_smul₁ (M : BraceMod ℍ) : (ℍ.X ◁ M.smul₁) ≫ M.gamma =
    (Δ[ℍ.X] ▷ (ℍ.X ⊗ M.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M.X ≫ (ℍ.gamma ⊗ₘ M.gamma) ≫ M.smul₁ := by
  conv_lhs =>
    rw [gamma_def, whisker_exchange_assoc, associator_naturality_right_assoc,
      ← id_tensorHom ℍ.X (ℍ.X ◁ M.smul₁), tensorHom_comp_tensorHom_assoc, Category.id_comp,
      M.compat_eq, tensorHom_def ℍ.antipode₁]; simp only [whiskerLeft_comp, Category.assoc]
    rw [M.mul₁_smul₁_flip, ← Category.assoc (ℍ.X ◁ (ℍ.mul₂ ⊗ₘ M.gamma)),
      ← id_tensorHom ℍ.X (ℍ.mul₂ ⊗ₘ M.gamma), associator_inv_naturality, Category.assoc,
      id_tensorHom, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← tensorHom_id (ℍ.antipode₁ ▷ (ℍ.X ⊗ ℍ.X)) _,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, ← tensorHom_def ℍ.antipode₁ ℍ.mul₂,
      ← tensorHom_id ℍ.mul₁ M.X, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  conv_rhs => enter [2, 2, 1]; rw [ℍ.gamma_def, ← Category.assoc (Δ[ℍ.X] ▷ ℍ.X),
    ← Category.id_comp M.gamma, ← tensorHom_comp_tensorHom, tensorHom_id]
  simp only [Category.assoc]
  rw [reassoc_of% (gamma_smul_coh ℍ.X M.X), comp_whiskerRight_assoc]
/-- Every morphism in `BraceMod ℍ` intertwines the induced actions `gamma`. -/
@[reassoc (attr := simp)] theorem Hom.gamma_hom {M N : BraceMod ℍ} (f : M ⟶ N) :
    M.gamma ≫ f.hom = (ℍ.X ◁ f.hom) ≫ N.gamma := by
  rw [gamma_def, gamma_def]; simp only [Category.assoc]
  rw [smul₁_hom f, ← Category.assoc (ℍ.antipode₁ ⊗ₘ M.smul₂), ← id_tensorHom ℍ.X f.hom,
    tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom, smul₂_hom f,
    ← Category.id_comp ℍ.antipode₁,
    ← tensorHom_comp_tensorHom_assoc (𝟙 ℍ.X) _ ℍ.antipode₁ N.smul₂, Category.id_comp,
    id_tensorHom, ← associator_naturality_right_assoc, ← whisker_exchange_assoc]
end BraceMod

/-- A left `ℍ`-action (`{}_{\mathbb{H}}\mathsf{Ac}`, Section 3) over a Hopf brace `ℍ` is a
triple `(X, mod₁, act₂)` where `mod₁.smul` is `H₂`-linear `ℍ.gammaModObj ⊗ act₂ ⟶ act₂`
(`\eqref{linearphi}`). -/
structure BraceAct (ℍ : HopfBrace C) where
  /-- The underlying object in `C`. -/
  X : C
  /-- The left `H₁`-module structure on `X`. -/
  mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ X
  /-- The left `H₂`-module structure on `X`. -/
  act₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ X
  /-- Compatibility `\eqref{linearphi}` between `mod₁` and `act₂`. -/
  compat : (ℍ.X ◁ mod₁.smul) ≫ act₂.smul =
    (Δ[ℍ.X] ▷ (ℍ.X ⊗ X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X X ≫ (ℍ.gamma ⊗ₘ act₂.smul) ≫ mod₁.smul

namespace BraceAct
variable {ℍ : HopfBrace C}
/-- The left `H₁`-action morphism `ℍ.X ⊗ M.X ⟶ M.X` of `M : BraceAct ℍ`. -/
@[expose] def smul₁ (M : BraceAct ℍ) : ℍ.X ⊗ M.X ⟶ M.X := M.mod₁.smul
/-- The left `H₂`-action morphism `ℍ.X ⊗ M.X ⟶ M.X` of `M : BraceAct ℍ`. -/
@[expose] def smul₂ (M : BraceAct ℍ) : ℍ.X ⊗ M.X ⟶ M.X := M.act₂.smul
lemma smul₁_def (M : BraceAct ℍ) : M.smul₁ = M.mod₁.smul := by rfl
lemma smul₂_def (M : BraceAct ℍ) : M.smul₂ = M.act₂.smul := by rfl
@[simp] lemma mk_smul₁ {X : C} (m₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ X)
    (m₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ X) (hc) :
    (BraceAct.mk X m₁ m₂ hc).smul₁ = m₁.smul := by rfl
@[simp] lemma mk_smul₂ {X : C} (m₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ X)
    (m₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ X) (hc) :
    (BraceAct.mk X m₁ m₂ hc).smul₂ = m₂.smul := by rfl
@[simp] lemma mod₁_smul (M : BraceAct ℍ) :
    (@ModObj.smul C _ _ C _ _ ℍ.X ℍ.mon₁ M.X M.mod₁) = M.smul₁ := by rfl
@[simp] lemma act₂_smul (M : BraceAct ℍ) :
    (@ModObj.smul C _ _ C _ _ ℍ.X ℍ.mon₂ M.X M.act₂) = M.smul₂ := by rfl
@[reassoc (attr := simp)] lemma one₁_smul₁ (M : BraceAct ℍ) :
    (ℍ.one₁ ▷ M.X) ≫ M.smul₁ = (λ_ M.X).hom := @ModObj.one_smul_self C _ _ ℍ.X ℍ.mon₁ M.X M.mod₁
@[reassoc (attr := simp)] lemma mul₁_smul₁ (M : BraceAct ℍ) :
    (ℍ.mul₁ ▷ M.X) ≫ M.smul₁ = (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₁) ≫ M.smul₁ :=
  @ModObj.mul_smul_self C _ _ ℍ.X ℍ.mon₁ M.X M.mod₁
@[reassoc] lemma mul₁_smul₁_flip (M : BraceAct ℍ) :
    (ℍ.X ◁ M.smul₁) ≫ M.smul₁ = (α_ ℍ.X ℍ.X M.X).inv ≫ (ℍ.mul₁ ▷ M.X) ≫ M.smul₁ :=
  @ModObj.mul_smul_self_flip C _ _ ℍ.X ℍ.mon₁ M.X M.mod₁
@[reassoc (attr := simp)] lemma one₂_smul₂ (M : BraceAct ℍ) :
    (ℍ.one₂ ▷ M.X) ≫ M.smul₂ = (λ_ M.X).hom := @ModObj.one_smul_self C _ _ ℍ.X ℍ.mon₂ M.X M.act₂
@[reassoc (attr := simp)] lemma mul₂_smul₂ (M : BraceAct ℍ) :
    (ℍ.mul₂ ▷ M.X) ≫ M.smul₂ = (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₂) ≫ M.smul₂ :=
  @ModObj.mul_smul_self C _ _ ℍ.X ℍ.mon₂ M.X M.act₂
@[reassoc] lemma mul₂_smul₂_flip (M : BraceAct ℍ) :
    (ℍ.X ◁ M.smul₂) ≫ M.smul₂ = (α_ ℍ.X ℍ.X M.X).inv ≫ (ℍ.mul₂ ▷ M.X) ≫ M.smul₂ :=
  @ModObj.mul_smul_self_flip C _ _ ℍ.X ℍ.mon₂ M.X M.act₂
@[reassoc] theorem compat_eq (M : BraceAct ℍ) : (ℍ.X ◁ M.smul₁) ≫ M.smul₂ =
    (Δ[ℍ.X] ▷ (ℍ.X ⊗ M.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M.X ≫ (ℍ.gamma ⊗ₘ M.smul₂) ≫ M.smul₁ :=
  M.compat
/-- Equivalence between `\eqref{linearphi}` and `H₂`-linearity `ℍ.gammaModObj ⊗ act₂ ⟶ act₂`. -/
theorem compat_iff_isModHom₂ (X : C) (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ X)
    (act₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ X) :
    ((ℍ.X ◁ mod₁.smul) ≫ act₂.smul =
      (Δ[ℍ.X] ▷ (ℍ.X ⊗ X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X X ≫ (ℍ.gamma ⊗ₘ act₂.smul) ≫ mod₁.smul) ↔
      let _ := ℍ.bimon₂
      @IsModHom C _ _ C _ _ ℍ.X ℍ.mon₂ (ℍ.X ⊗ X) X
        (@ModObj.tensorObj C _ _ _ ℍ.X ℍ.bimon₂ ℍ.X X ℍ.gammaModObj act₂) act₂ mod₁.smul := by
  let _ := ℍ.bimon₂; let _ := ℍ.gammaModObj; let _ := act₂; let _ := ModObj.tensorObj ℍ.X ℍ.X X
  refine ⟨fun h ↦ ⟨?_⟩, fun h ↦ ?_⟩
  · change γ[ℍ.X, ℍ.X ⊗ X] ≫ mod₁.smul = (ℍ.X ◁ mod₁.smul) ≫ γ[ℍ.X, X]
    simpa only [ModObj.tensorObj_smul, HopfBrace.gammaModObj_smul, ℍ.hopf₂_comul,
      Category.assoc] using h.symm
  · have hs := @IsModHom.smul_hom C _ _ C _ _ ℍ.X ℍ.mon₂ (ℍ.X ⊗ X) X _ act₂ mod₁.smul h
    change γ[ℍ.X, ℍ.X ⊗ X] ≫ mod₁.smul = (ℍ.X ◁ mod₁.smul) ≫ γ[ℍ.X, X] at hs
    simpa only [ModObj.tensorObj_smul, HopfBrace.gammaModObj_smul, ℍ.hopf₂_comul,
      Category.assoc] using hs.symm
/-- For `M : BraceAct ℍ`, `M.smul₁` is `H₂`-linear from `ℍ.gammaModObj ⊗ M.act₂` to `M.act₂`. -/
theorem isModHom₂ (M : BraceAct ℍ) : let _ := ℍ.bimon₂
    @IsModHom C _ _ C _ _ ℍ.X ℍ.mon₂ (ℍ.X ⊗ M.X) M.X
      (@ModObj.tensorObj C _ _ _ ℍ.X ℍ.bimon₂ ℍ.X M.X ℍ.gammaModObj M.act₂) M.act₂ M.smul₁ :=
  (compat_iff_isModHom₂ M.X M.mod₁ M.act₂).mp M.compat
theorem ext {M N : BraceAct ℍ} (hX : M.X = N.X)
    (h₁ : HEq M.mod₁ N.mod₁) (h₂ : HEq M.act₂ N.act₂) : M = N := by
  cases M; cases N; cases hX; cases h₁; cases h₂; rfl
theorem ext_smul {M N : BraceAct ℍ} (hX : M.X = N.X)
    (h₁ : M.smul₁ ≫ eqToHom hX = (ℍ.X ◁ eqToHom hX) ≫ N.smul₁)
    (h₂ : M.smul₂ ≫ eqToHom hX = (ℍ.X ◁ eqToHom hX) ≫ N.smul₂) : M = N := by
  rcases M with ⟨X, m₁, m₂, c⟩; rcases N with ⟨Y, n₁, n₂, d⟩; dsimp only at hX; subst hX
  simp only [mk_smul₁, mk_smul₂, eqToHom_refl, whiskerLeft_id,
    Category.id_comp, Category.comp_id] at h₁ h₂
  obtain rfl : m₁ = n₁ := let _ := ℍ.mon₁; ModObj.ext m₁ n₁ h₁
  obtain rfl : m₂ = n₂ := let _ := ℍ.mon₂; ModObj.ext m₂ n₂ h₂; rfl

/-- A morphism `f : M ⟶ N` in `BraceAct ℍ` is simultaneously `H₁`- and `H₂`-linear. -/
structure Hom (M N : BraceAct ℍ) where
  /-- The underlying morphism `M.X ⟶ N.X` in `C`. -/
  hom : M.X ⟶ N.X
  /-- `H₁`-linearity with respect to `M.mod₁` and `N.mod₁`. -/
  isModHom₁ : @IsModHom C _ _ C _ _ ℍ.X ℍ.mon₁ M.X N.X M.mod₁ N.mod₁ hom := by cat_disch
  /-- `H₂`-linearity with respect to `M.act₂` and `N.act₂`. -/
  isModHom₂ : @IsModHom C _ _ C _ _ ℍ.X ℍ.mon₂ M.X N.X M.act₂ N.act₂ hom := by cat_disch
@[ext] theorem Hom.ext {M N : BraceAct ℍ} {f g : Hom M N} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl
/-- Construct a morphism in `BraceAct ℍ` from explicit `H₁`- and `H₂`-linearity proofs. -/
def Hom.mk' {M N : BraceAct ℍ} (f : M.X ⟶ N.X)
    (h₁ : M.smul₁ ≫ f = (ℍ.X ◁ f) ≫ N.smul₁ := by cat_disch)
    (h₂ : M.smul₂ ≫ f = (ℍ.X ◁ f) ≫ N.smul₂ := by cat_disch) : Hom M N :=
  ⟨f, @IsModHom.mk C _ _ C _ _ ℍ.X ℍ.mon₁ M.X N.X M.mod₁ N.mod₁ f h₁,
    @IsModHom.mk C _ _ C _ _ ℍ.X ℍ.mon₂ M.X N.X M.act₂ N.act₂ f h₂⟩
@[simp] lemma Hom.mk'_hom {M N : BraceAct ℍ} (f : M.X ⟶ N.X) (h₁ h₂) :
    (Hom.mk' f h₁ h₂).hom = f := by rfl
/-- Category structure on `BraceAct ℍ` (`{}_{\mathbb{H}}\mathsf{Ac}`). -/
instance instCategory : Category (BraceAct ℍ) where
  Hom := Hom
  id M := ⟨𝟙 M.X, let _ := ℍ.mon₁; let _ := M.mod₁; inferInstance,
    let _ := ℍ.mon₂; let _ := M.act₂; inferInstance⟩
  comp {M N K} f g := ⟨f.hom ≫ g.hom,
    let _ := ℍ.mon₁; let _ := M.mod₁; let _ := N.mod₁; let _ := K.mod₁
    let _ := f.isModHom₁; let _ := g.isModHom₁; inferInstance,
    let _ := ℍ.mon₂; let _ := M.act₂; let _ := N.act₂; let _ := K.act₂
    let _ := f.isModHom₂; let _ := g.isModHom₂; inferInstance⟩
@[simp] lemma id_hom (M : BraceAct ℍ) : Hom.hom (𝟙 M) = 𝟙 M.X := by rfl
@[reassoc, simp] lemma comp_hom {M N K : BraceAct ℍ} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl
@[ext] theorem hom_ext {M N : BraceAct ℍ} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h
@[simp] lemma eqToHom_hom {M N : BraceAct ℍ} (h : M = N) :
    (eqToHom h).hom = eqToHom (congrArg BraceAct.X h) := by subst h; rfl
@[reassoc (attr := simp)] lemma smul₁_hom {M N : BraceAct ℍ} (f : M ⟶ N) :
    M.smul₁ ≫ f.hom = (ℍ.X ◁ f.hom) ≫ N.smul₁ :=
  @IsModHom.smul_hom C _ _ C _ _ ℍ.X ℍ.mon₁ M.X N.X M.mod₁ N.mod₁ f.hom f.isModHom₁
@[reassoc (attr := simp)] lemma smul₂_hom {M N : BraceAct ℍ} (f : M ⟶ N) :
    M.smul₂ ≫ f.hom = (ℍ.X ◁ f.hom) ≫ N.smul₂ :=
  @IsModHom.smul_hom C _ _ C _ _ ℍ.X ℍ.mon₂ M.X N.X M.act₂ N.act₂ f.hom f.isModHom₂
/-- Faithful conservative forgetful functor `BraceAct ℍ ⥤ C`. -/
@[expose] def forget (ℍ : HopfBrace C) : BraceAct ℍ ⥤ C where obj M := M.X; map f := f.hom
@[simp] lemma forget_obj (M : BraceAct ℍ) : (forget ℍ).obj M = M.X := by rfl
@[simp] lemma forget_map {M N : BraceAct ℍ} (f : M ⟶ N) : (forget ℍ).map f = f.hom := by rfl
instance instFaithfulForget : (forget ℍ).Faithful where map_injective h := Hom.ext h
instance instReflectsIsomorphismsForget : (forget ℍ).ReflectsIsomorphisms where
  reflects {M N} f e := by
    let _ : IsIso f.hom := e
    exact ⟨⟨Hom.mk' (inv f.hom)
      (inv_smul_hom (IsIso.inv_hom_id f.hom) (IsIso.hom_inv_id f.hom) (smul₁_hom f))
      (inv_smul_hom (IsIso.inv_hom_id f.hom) (IsIso.hom_inv_id f.hom) (smul₂_hom f)),
      hom_ext (by simp), hom_ext (by simp)⟩⟩
/-- Construct an isomorphism in `BraceAct ℍ` from `e : M.X ≅ N.X` and forward linearity. -/
def mkIso {M N : BraceAct ℍ} (e : M.X ≅ N.X)
    (h₁ : M.smul₁ ≫ e.hom = (ℍ.X ◁ e.hom) ≫ N.smul₁ := by cat_disch)
    (h₂ : M.smul₂ ≫ e.hom = (ℍ.X ◁ e.hom) ≫ N.smul₂ := by cat_disch) : M ≅ N :=
  ⟨Hom.mk' e.hom h₁ h₂, Hom.mk' e.inv (inv_smul_hom e.inv_hom_id e.hom_inv_id h₁)
    (inv_smul_hom e.inv_hom_id e.hom_inv_id h₂), hom_ext (by simp), hom_ext (by simp)⟩
@[simp] lemma mkIso_hom_hom {M N : BraceAct ℍ} (e : M.X ≅ N.X) (h₁ h₂) :
    (mkIso e h₁ h₂).hom.hom = e.hom := by rfl
@[simp] lemma mkIso_inv_hom {M N : BraceAct ℍ} (e : M.X ≅ N.X) (h₁ h₂) :
    (mkIso e h₁ h₂).inv.hom = e.inv := by rfl
end BraceAct

section ActModIso
variable (ℍ : HopfBrace C)
private lemma act_to_mod_one₂ (M : BraceAct ℍ) :
    (ℍ.one₂ ▷ M.X) ≫ (Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫
        (ℍ.X ◁ M.smul₂) ≫ M.smul₁ = (λ_ M.X).hom := by
  rw [← id_tensorHom ℍ.X]
  exact BraceMod.one₂_conv_smul₁ M.X M.mod₁ (𝟙 ℍ.X)
    (by rw [Category.comp_id, ℍ.one₁_eq_one₂]) M.smul₂ M.one₂_smul₂
private lemma gamma_smul_split (M : BraceAct ℍ) (g : ℍ.X ⊗ ℍ.X ⟶ ℍ.X) (ψ : ℍ.X ⊗ M.X ⟶ M.X) :
    (ℍ.X ◁ ((Δ[ℍ.X] ▷ (ℍ.X ⊗ M.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M.X ≫
        (g ⊗ₘ ψ) ≫ M.smul₁)) ≫ M.smul₁ =
      (ℍ.X ◁ (Δ[ℍ.X] ▷ (ℍ.X ⊗ M.X))) ≫ (ℍ.X ◁ tensorμ ℍ.X ℍ.X ℍ.X M.X) ≫
        (α_ ℍ.X (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ M.X)).inv ≫ ((ℍ.X ◁ g) ⊗ₘ ψ) ≫ (ℍ.mul₁ ▷ M.X) ≫ M.smul₁ := by
  simp only [whiskerLeft_comp, Category.assoc]
  rw [M.mul₁_smul₁_flip, ← id_tensorHom ℍ.X (g ⊗ₘ ψ), associator_inv_naturality_assoc,
    id_tensorHom]
private lemma act_to_mod_mul₂ (M : BraceAct ℍ) :
    let φ₂ := (Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₂) ≫ M.smul₁
    (ℍ.mul₂ ▷ M.X) ≫ φ₂ = (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ φ₂) ≫ φ₂ := by
  intro φ₂
  conv_lhs => dsimp only [φ₂]; rw [reassoc_of% (BraceMod.mul₂_push_comul ℍ M.smul₂).symm]
  symm; dsimp only [φ₂]; simp only [whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc Δ[ℍ.X] M.smul₁, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc ℍ.X (ℍ.X ◁ M.smul₁) M.smul₂, M.compat_eq,
    gamma_smul_split ℍ M ℍ.gamma M.smul₂]
  conv_lhs => rw [whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc ℍ.X (ℍ.X ◁ (ℍ.X ◁ M.smul₂)), whisker_exchange,
    whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc ℍ.X ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ M.smul₂)),
    ← id_tensorHom ℍ.X M.smul₂, tensorμ_natural_right ℍ.X ℍ.X (𝟙 ℍ.X) M.smul₂, whiskerLeft_id,
    id_tensorHom, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    ← id_tensorHom (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X)) (ℍ.X ◁ M.smul₂), tensorHom_comp_tensorHom_assoc,
    Category.id_comp]
  rw [M.mul₂_smul₂_flip, reassoc_of% (BraceMod.gamma_smul_coh ℍ.X (ℍ.X ⊗ M.X))]
  conv_lhs =>
    rw [← tensorHom_id ((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom) (ℍ.X ⊗ (ℍ.X ⊗ M.X)),
      tensorHom_comp_tensorHom_assoc, Category.id_comp, ← tensorHom_id ℍ.mul₁ M.X,
      ← Category.comp_id ((α_ ℍ.X ℍ.X M.X).inv ≫ (ℍ.mul₂ ▷ M.X) ≫ M.smul₂),
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
    simp only [Category.assoc, ← ℍ.mul₂_eq_mul₁_gamma]
  rw [reassoc_of% (BraceMod.mul₂_gamma_coh ℍ.X M.X)]
  conv_lhs => rw [tensorHom_def' ℍ.mul₂, whiskerLeft_comp_assoc, ← tensorHom_def' ℍ.mul₂]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
    Category.comp_id]
private lemma act_to_mod_gamma (M : BraceAct ℍ) :
    gammaModAction ℍ M.X M.smul₁
        ((Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₂) ≫ M.smul₁) = M.smul₂ := by
  have h := BraceMod.cancel_left_smul₁_inv (ℍ := ℍ) M.X M.mod₁ (𝟙 ℍ.X) M.smul₂
  simpa only [Category.id_comp, id_tensorHom, gammaModAction_def, BraceAct.mod₁_smul] using h
private lemma act_to_mod_compat (M : BraceAct ℍ) : IsBraceModCompat ℍ M.X M.smul₁
    ((Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₂) ≫ M.smul₁) := by
  rw [isBraceModCompat_iff, act_to_mod_gamma]
  conv_lhs => rw [whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc]
  rw [M.compat_eq, gamma_smul_split ℍ M ℍ.gamma M.smul₂, ← tensorHom_id ℍ.mul₁ M.X,
    ← Category.comp_id M.smul₂, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    reassoc_of% (BraceMod.gamma_smul_coh ℍ.X M.X),
    ← tensorHom_id ((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom) (ℍ.X ⊗ M.X),
    ← Category.id_comp M.smul₂, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.assoc (Δ[ℍ.X] ▷ ℍ.X), ← ℍ.mul₂_eq_mul₁_gamma]
/-- The functor `U : BraceAct ℍ ⥤ BraceMod ℍ` sending `(M, φ, ϕ)` to
`(M, φ, φ ∘ (H ◁ ϕ) ∘ α ∘ (Δ ▷ M))`. -/
@[expose] def braceActToBraceMod : BraceAct ℍ ⥤ BraceMod ℍ where
  obj M :=
    let _ : MonObj ℍ.X := ℍ.mon₂
    { X := M.X, mod₁ := M.mod₁
      mod₂ :=
        { smul := (Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₂) ≫ M.smul₁
          one_smul := by
            simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
            exact act_to_mod_one₂ ℍ M
          mul_smul := by
            simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
              selfLeftAction_actionAssocIso]
            exact act_to_mod_mul₂ ℍ M }
      compat := by exact act_to_mod_compat ℍ M }
  map {M N} f := BraceMod.Hom.mk' f.hom (BraceAct.smul₁_hom f) (by
    change ((Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₂) ≫ M.smul₁) ≫ f.hom =
      (ℍ.X ◁ f.hom) ≫ (Δ[ℍ.X] ▷ N.X) ≫ (α_ ℍ.X ℍ.X N.X).hom ≫ (ℍ.X ◁ N.smul₂) ≫ N.smul₁
    rw [Category.assoc, Category.assoc, Category.assoc, BraceAct.smul₁_hom f,
      ← whiskerLeft_comp_assoc, BraceAct.smul₂_hom f, whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc, ← whisker_exchange_assoc])
@[simp] lemma braceActToBraceMod_obj_X (M : BraceAct ℍ) :
    ((braceActToBraceMod ℍ).obj M).X = M.X := by rfl
@[simp] lemma braceActToBraceMod_obj_smul₁ (M : BraceAct ℍ) :
    ((braceActToBraceMod ℍ).obj M).smul₁ = M.smul₁ := by rfl
@[simp] lemma braceActToBraceMod_obj_smul₂ (M : BraceAct ℍ) :
    ((braceActToBraceMod ℍ).obj M).smul₂ =
      (Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₂) ≫ M.smul₁ := by rfl
@[simp] lemma braceActToBraceMod_obj_gamma (M : BraceAct ℍ) :
    ((braceActToBraceMod ℍ).obj M).gamma = M.smul₂ := act_to_mod_gamma ℍ M
@[simp] lemma braceActToBraceMod_map_hom {M N : BraceAct ℍ} (f : M ⟶ N) :
    ((braceActToBraceMod ℍ).map f).hom = f.hom := by rfl
/-- The functor `V : BraceMod ℍ ⥤ BraceAct ℍ` sending `(M, φ₁, φ₂)` to `(M, φ₁, Γ_M)`. -/
@[expose] def braceModToBraceAct : BraceMod ℍ ⥤ BraceAct ℍ where
  obj M := { X := M.X, mod₁ := M.mod₁, act₂ := M.gammaModObj, compat := M.gamma_smul₁ }
  map {M N} f := BraceAct.Hom.mk' f.hom (BraceMod.smul₁_hom f) (BraceMod.Hom.gamma_hom f)
@[simp] lemma braceModToBraceAct_obj_X (M : BraceMod ℍ) :
    ((braceModToBraceAct ℍ).obj M).X = M.X := by rfl
@[simp] lemma braceModToBraceAct_obj_smul₁ (M : BraceMod ℍ) :
    ((braceModToBraceAct ℍ).obj M).smul₁ = M.smul₁ := by rfl
@[simp] lemma braceModToBraceAct_obj_smul₂ (M : BraceMod ℍ) :
    ((braceModToBraceAct ℍ).obj M).smul₂ = M.gamma := by rfl
@[simp] lemma braceModToBraceAct_map_hom {M N : BraceMod ℍ} (f : M ⟶ N) :
    ((braceModToBraceAct ℍ).map f).hom = f.hom := by rfl
/-- Composition `braceActToBraceMod ℍ ⋙ braceModToBraceAct ℍ` equals `𝟭 (BraceAct ℍ)`. -/
theorem braceActToBraceMod_comp_braceModToBraceAct :
    braceActToBraceMod ℍ ⋙ braceModToBraceAct ℍ = 𝟭 (BraceAct ℍ) := by
  refine CategoryTheory.Functor.ext (fun M ↦ ?_) (fun _ _ _ ↦ ?_)
  · dsimp only [Functor.comp_obj, Functor.id_obj, braceActToBraceMod, braceModToBraceAct]
    refine BraceAct.ext_smul rfl ?_ ?_
    · simp only [eqToHom_refl, Category.comp_id, whiskerLeft_id, Category.id_comp]; rfl
    · simp only [selfLeftAction_actionObj, eqToHom_refl, Category.comp_id, whiskerLeft_id,
        Category.id_comp]; exact act_to_mod_gamma ℍ M
  · apply BraceAct.hom_ext
    simp only [Functor.comp_obj, Functor.comp_map, braceModToBraceAct_map_hom,
      braceActToBraceMod_map_hom, Functor.id_obj, Functor.id_map, BraceAct.comp_hom,
      BraceAct.eqToHom_hom]; erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
/-- Composition `braceModToBraceAct ℍ ⋙ braceActToBraceMod ℍ` equals `𝟭 (BraceMod ℍ)`. -/
theorem braceModToBraceAct_comp_braceActToBraceMod :
    braceModToBraceAct ℍ ⋙ braceActToBraceMod ℍ = 𝟭 (BraceMod ℍ) := by
  refine CategoryTheory.Functor.ext (fun M ↦ ?_) (fun _ _ _ ↦ ?_)
  · dsimp only [Functor.comp_obj, Functor.id_obj, braceModToBraceAct, braceActToBraceMod]
    refine BraceMod.ext_smul rfl (by simp) ?_
    simp only [selfLeftAction_actionObj, BraceMod.mk_smul₂, eqToHom_refl, Category.comp_id,
      whiskerLeft_id, Category.id_comp]; exact M.smul₂_eq_smul₁_gamma.symm
  · apply BraceMod.hom_ext
    simp only [Functor.comp_obj, Functor.comp_map, braceActToBraceMod_map_hom,
      braceModToBraceAct_map_hom, Functor.id_obj, Functor.id_map, BraceMod.comp_hom,
      BraceMod.eqToHom_hom]; erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
/-- Strict isomorphism of categories `Cat.of (BraceAct ℍ) ≅ Cat.of (BraceMod ℍ)`. -/
@[expose] def braceActIsoBraceMod : Cat.of (BraceAct ℍ) ≅ Cat.of (BraceMod ℍ) where
  hom := (braceActToBraceMod ℍ).toCatHom; inv := (braceModToBraceAct ℍ).toCatHom
  hom_inv_id := by ext1; exact braceActToBraceMod_comp_braceModToBraceAct ℍ
  inv_hom_id := by ext1; exact braceModToBraceAct_comp_braceActToBraceMod ℍ
@[simp] lemma braceActIsoBraceMod_hom_toFunctor :
    (braceActIsoBraceMod ℍ).hom.toFunctor = braceActToBraceMod ℍ := by rfl
@[simp] lemma braceActIsoBraceMod_inv_toFunctor :
    (braceActIsoBraceMod ℍ).inv.toFunctor = braceModToBraceAct ℍ := by rfl
/-- Categorical equivalence `BraceAct ℍ ≌ BraceMod ℍ` induced by `braceActIsoBraceMod ℍ`. -/
@[expose] def braceActEquivBraceMod : BraceAct ℍ ≌ BraceMod ℍ :=
  Cat.equivOfIso (braceActIsoBraceMod ℍ)
@[simp] lemma braceActEquivBraceMod_functor :
    (braceActEquivBraceMod ℍ).functor = braceActToBraceMod ℍ := by rfl
@[simp] lemma braceActEquivBraceMod_inverse :
    (braceActEquivBraceMod ℍ).inverse = braceModToBraceAct ℍ := by rfl
end ActModIso

/-! ### 4. Example 3.5: `ℍ.Mod₂` inside `BraceAct ℍ` and `BraceMod ℍ` -/

namespace BraceMod
/-- Example 3.5: embedding `ℍ.Mod₂ ⥤ BraceAct ℍ` sending `(M, φ₂)` to `(M, ε ▷ M ≫ λ_M, φ₂)`. -/
@[expose] def ofMod₂Act (ℍ : HopfBrace C) : ℍ.Mod₂ ⥤ BraceAct ℍ where
  obj M :=
    let _ : MonObj ℍ.X := ℍ.mon₂; let X : C := M.X
    let act₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ X := M.mod
    { X := X
      mod₁ :=
        let _ : MonObj ℍ.X := ℍ.mon₁
        { smul := (ε[ℍ.X] ▷ X) ≫ (λ_ X).hom
          one_smul := by
            simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
            rw [← comp_whiskerRight_assoc, ℍ.hopf₁_one, ℍ.one₁_counit, id_whiskerRight,
              Category.id_comp]
          mul_smul := by
            simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
              selfLeftAction_actionAssocIso]
            have h1 : ((ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ▷ X) ≫ (α_ (𝟙_ C) (𝟙_ C) X).hom =
                (α_ ℍ.X ℍ.X X).hom ≫ (ℍ.X ◁ (ε[ℍ.X] ▷ X)) ≫ (ε[ℍ.X] ▷ (𝟙_ C ⊗ X)) := by
              rw [← tensorHom_id, ← tensorHom_id, associator_naturality, tensorHom_def']
            rw [← comp_whiskerRight_assoc, ℍ.hopf₁_mul, ℍ.mul₁_counit, comp_whiskerRight_assoc,
              unitors_equal, ← triangle_assoc, ← Category.assoc ((ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ▷ X), h1]
            simp only [Category.assoc, whiskerLeft_comp, ← whisker_exchange_assoc] }
      act₂ := act₂
      compat := by
        let φ₂ : ℍ.X ⊗ X ⟶ X := act₂.smul
        change (ℍ.X ◁ ((ε[ℍ.X] ▷ X) ≫ (λ_ X).hom)) ≫ φ₂ = (Δ[ℍ.X] ▷ (ℍ.X ⊗ X)) ≫
          tensorμ ℍ.X ℍ.X ℍ.X X ≫ (ℍ.gamma ⊗ₘ φ₂) ≫ (ε[ℍ.X] ▷ X) ≫ (λ_ X).hom
        have hnat := (tensorμ_natural ε[ℍ.X] (𝟙 ℍ.X) ε[ℍ.X] (𝟙 X)).symm
        simp only [tensorHom_id, id_whiskerRight] at hnat
        have hcoh : ((λ_ ℍ.X).inv ▷ (𝟙_ C ⊗ X)) ≫ tensorμ (𝟙_ C) ℍ.X (𝟙_ C) X ≫
              ((λ_ (𝟙_ C)).hom ▷ (ℍ.X ⊗ X)) ≫ (λ_ (ℍ.X ⊗ X)).hom = (ℍ.X ◁ (λ_ X).hom) := by
          simp only [tensorμ, braiding_tensorUnit_right]; monoidal
        conv_rhs => rw [tensorHom_def ℍ.gamma φ₂, Category.assoc, whisker_exchange_assoc,
          ← comp_whiskerRight_assoc, ℍ.gamma_counit, comp_whiskerRight_assoc,
          leftUnitor_naturality, reassoc_of% hnat,
          ← tensorHom_id (Δ[ℍ.X] : ℍ.X ⟶ ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ X),
          tensorHom_comp_tensorHom_assoc, ComonObj.counit_comul, Category.id_comp,
          tensorHom_def' (λ_ ℍ.X).inv (ε[ℍ.X] ▷ X), Category.assoc, reassoc_of% hcoh]
        simp only [whiskerLeft_comp, Category.assoc] }
  map {M N} f := let _ : MonObj ℍ.X := ℍ.mon₂; BraceAct.Hom.mk' f.hom
    (by change ((ε[ℍ.X] ▷ M.X) ≫ (λ_ M.X).hom) ≫ f.hom =
          (ℍ.X ◁ f.hom) ≫ (ε[ℍ.X] ▷ N.X) ≫ (λ_ N.X).hom
        simp only [Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc])
    (@IsModHom.smul_hom C _ _ C _ _ ℍ.X ℍ.mon₂ M.X N.X M.mod N.mod f.hom f.isModHom)
@[simp] lemma ofMod₂Act_obj_X (ℍ : HopfBrace C) (M : ℍ.Mod₂) :
    ((ofMod₂Act ℍ).obj M).X = @Mod.X C _ _ C _ _ ℍ.X ℍ.mon₂ M := by rfl
@[simp] lemma ofMod₂Act_obj_smul₁ (ℍ : HopfBrace C) (M : ℍ.Mod₂) :
    ((ofMod₂Act ℍ).obj M).smul₁ =
      (ε[ℍ.X] ▷ @Mod.X C _ _ C _ _ ℍ.X ℍ.mon₂ M) ≫
        (λ_ (@Mod.X C _ _ C _ _ ℍ.X ℍ.mon₂ M)).hom := by rfl
@[simp] lemma ofMod₂Act_obj_smul₂ (ℍ : HopfBrace C) (M : ℍ.Mod₂) :
    ((ofMod₂Act ℍ).obj M).smul₂ =
      @ModObj.smul C _ _ C _ _ ℍ.X ℍ.mon₂ (@Mod.X C _ _ C _ _ ℍ.X ℍ.mon₂ M)
        (let _ : MonObj ℍ.X := ℍ.mon₂; M.mod) := by rfl
@[simp] lemma ofMod₂Act_map_hom (ℍ : HopfBrace C) {M N : ℍ.Mod₂} (f : M ⟶ N) :
    ((ofMod₂Act ℍ).map f).hom = @Mod.Hom.hom C _ _ C _ _ ℍ.X ℍ.mon₂ M N f := by rfl
/-- `BraceMod.ofMod₂Act ℍ` is fully faithful. -/
def ofMod₂Act_fullyFaithful (ℍ : HopfBrace C) : (ofMod₂Act ℍ).FullyFaithful where
  preimage {M N} f := let _ : MonObj ℍ.X := ℍ.mon₂
    @Mod.Hom.mk' C _ _ C _ _ ℍ.X ℍ.mon₂ M N f.hom (by
      change ((ofMod₂Act ℍ).obj M).smul₂ ≫ f.hom = (ℍ.X ◁ f.hom) ≫ ((ofMod₂Act ℍ).obj N).smul₂
      exact BraceAct.smul₂_hom f)
  map_preimage _ := BraceAct.hom_ext (by rfl)
  preimage_map _ := let _ : MonObj ℍ.X := ℍ.mon₂; Mod.hom_ext _ _ (by rfl)
instance instFullOfMod₂Act (ℍ : HopfBrace C) : (ofMod₂Act ℍ).Full :=
  (ofMod₂Act_fullyFaithful ℍ).full
instance instFaithfulOfMod₂Act (ℍ : HopfBrace C) : (ofMod₂Act ℍ).Faithful :=
  (ofMod₂Act_fullyFaithful ℍ).faithful
/-- Example 3.5: full faithful embedding `ℍ.Mod₂ ⥤ BraceMod ℍ`. -/
@[expose] def ofMod₂ (ℍ : HopfBrace C) : ℍ.Mod₂ ⥤ BraceMod ℍ :=
  ofMod₂Act ℍ ⋙ braceActToBraceMod ℍ
@[simp] lemma ofMod₂_obj_X (ℍ : HopfBrace C) (M : ℍ.Mod₂) :
    ((ofMod₂ ℍ).obj M).X = @Mod.X C _ _ C _ _ ℍ.X ℍ.mon₂ M := by rfl
@[simp] lemma ofMod₂_obj_smul₁ (ℍ : HopfBrace C) (M : ℍ.Mod₂) :
    ((ofMod₂ ℍ).obj M).smul₁ =
      (ε[ℍ.X] ▷ @Mod.X C _ _ C _ _ ℍ.X ℍ.mon₂ M) ≫
        (λ_ (@Mod.X C _ _ C _ _ ℍ.X ℍ.mon₂ M)).hom := by rfl
@[simp] lemma ofMod₂_map_hom (ℍ : HopfBrace C) {M N : ℍ.Mod₂} (f : M ⟶ N) :
    ((ofMod₂ ℍ).map f).hom = @Mod.Hom.hom C _ _ C _ _ ℍ.X ℍ.mon₂ M N f := by rfl
/-- On `BraceMod.ofMod₂ ℍ`, the `H₂`-action coincides with the original `H₂`-module action. -/
@[simp] theorem ofMod₂_obj_smul₂ (ℍ : HopfBrace C) (M : ℍ.Mod₂) :
    ((ofMod₂ ℍ).obj M).smul₂ =
      @ModObj.smul C _ _ C _ _ ℍ.X ℍ.mon₂ (@Mod.X C _ _ C _ _ ℍ.X ℍ.mon₂ M)
        (let _ : MonObj ℍ.X := ℍ.mon₂; M.mod) := by
  let _ : MonObj ℍ.X := ℍ.mon₂
  change (Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ γ[ℍ.X, M.X]) ≫
      (ε[ℍ.X] ▷ M.X) ≫ (λ_ M.X).hom = γ[ℍ.X, M.X]
  rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ComonObj.counit_comul, leftUnitor_naturality,
    reassoc_of% (leftUnitor_inv_assoc_leftUnitor ℍ.X M.X)]
/-- `BraceMod.ofMod₂ ℍ` is fully faithful. -/
def ofMod₂_fullyFaithful (ℍ : HopfBrace C) : (ofMod₂ ℍ).FullyFaithful where
  preimage {M N} f := let _ : MonObj ℍ.X := ℍ.mon₂
    @Mod.Hom.mk' C _ _ C _ _ ℍ.X ℍ.mon₂ M N f.hom (by
      have h := BraceMod.smul₂_hom f; rwa [ofMod₂_obj_smul₂, ofMod₂_obj_smul₂] at h)
  map_preimage _ := BraceMod.hom_ext (by rfl)
  preimage_map _ := let _ : MonObj ℍ.X := ℍ.mon₂; Mod.hom_ext _ _ (by rfl)
instance instFullOfMod₂ (ℍ : HopfBrace C) : (ofMod₂ ℍ).Full := (ofMod₂_fullyFaithful ℍ).full
instance instFaithfulOfMod₂ (ℍ : HopfBrace C) : (ofMod₂ ℍ).Faithful :=
  (ofMod₂_fullyFaithful ℍ).faithful
end BraceMod
end BraceModules
end Papers.arxiv_2603_22932
