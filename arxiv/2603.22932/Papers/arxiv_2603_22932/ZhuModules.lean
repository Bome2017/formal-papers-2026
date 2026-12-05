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

public import Papers.arxiv_2603_22932.MonoidalCocomm
public import Papers.arxiv_2603_22932.SkewBraceHopf

/-!
# Modules over a Hopf Brace in Zhu's Sense

Section 4 (lines 977–1049) of `arXiv:2603.22932v1` in a braided monoidal category `C` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with monoidal transport under
`[SymmetricCategory C]`: Def. 4.1 (`IsZhuCompat`, `IsZhuCond`, `ZhuBraceMod ℍ`), direct proof
of `[ZHU, Lemma 3.2]` (`isZhuCompat_iff_isBraceModCompat_and_isZhuCond`, `inclToBraceMod`),
Theorem 4.2 (`\label{firstM}`, `BraceMod.isZhuCompat_iff_isInCocommClass`), Corollaries 4.3–4.5,
strict separation on
`sweedlerHopfBrace ℚ`, and `ZhuBraceMod.instMonoidalCategory`.

Source: `Modules_over_Hopf_braces.tex` (`arXiv:2603.22932v1`).
Errata: None.
-/

public section
universe v u
namespace Papers.arxiv_2603_22932
open CategoryTheory MonoidalCategory MonObj ComonObj HopfObj
open scoped ModObj MonoidalLeftAction

/-! ### 1. Definition 4.1 (`\label{ZHUdef}`, `\eqref{realZhu}`, `\eqref{condModZhu}`) -/

section ZhuModulesDef
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Zhu's compatibility condition `\eqref{realZhu}` (Def. 4.1) for a triple `(M, φ₁, φ₂)` over
a Hopf brace `ℍ`. -/
def IsZhuCompat (ℍ : HopfBrace C) (M : C) (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) : Prop :=
  (Δ[ℍ.X] ⊗ₘ φ₁) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ (β_ ℍ.X M).hom) ≫
      (α_ ℍ.X M ℍ.X).inv ≫ (φ₂ ▷ ℍ.X) =
    (Δ[ℍ.X] ▷ (ℍ.X ⊗ M)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M ≫
      (ℍ.mul₂ ⊗ₘ (((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫
        (ℍ.X ◁ (β_ ℍ.X M).hom) ≫ (α_ ℍ.X M ℍ.X).inv ≫ (gammaModAction ℍ M φ₁ φ₂ ▷ ℍ.X))) ≫
      (α_ ℍ.X M ℍ.X).inv ≫ (φ₁ ▷ ℍ.X)

/-- Unfolding characterization of `IsZhuCompat`. -/
@[simp] theorem isZhuCompat_iff (ℍ : HopfBrace C) (M : C) (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) :
    IsZhuCompat ℍ M φ₁ φ₂ ↔
      (Δ[ℍ.X] ⊗ₘ φ₁) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ (β_ ℍ.X M).hom) ≫
          (α_ ℍ.X M ℍ.X).inv ≫ (φ₂ ▷ ℍ.X) =
        (Δ[ℍ.X] ▷ (ℍ.X ⊗ M)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M ≫
          (ℍ.mul₂ ⊗ₘ (((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫
            (ℍ.X ◁ (β_ ℍ.X M).hom) ≫ (α_ ℍ.X M ℍ.X).inv ≫
            (gammaModAction ℍ M φ₁ φ₂ ▷ ℍ.X))) ≫
          (α_ ℍ.X M ℍ.X).inv ≫ (φ₁ ▷ ℍ.X) := Iff.rfl

/-- Equivalent reduced Zhu condition `\eqref{condModZhu}` from `[ZHU, Lemma 3.2]`. -/
def IsZhuCond (ℍ : HopfBrace C) (M : C) (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) : Prop :=
  (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ (β_ ℍ.X M).hom) ≫
      (α_ ℍ.X M ℍ.X).inv ≫ (φ₂ ▷ ℍ.X) =
    (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫
      (ℍ.X ◁ (((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫
        (ℍ.X ◁ (β_ ℍ.X M).hom) ≫ (α_ ℍ.X M ℍ.X).inv ≫ (gammaModAction ℍ M φ₁ φ₂ ▷ ℍ.X))) ≫
      (α_ ℍ.X M ℍ.X).inv ≫ (φ₁ ▷ ℍ.X)

/-- Unfolding characterization of `IsZhuCond`. -/
@[simp] theorem isZhuCond_iff (ℍ : HopfBrace C) (M : C) (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) :
    IsZhuCond ℍ M φ₁ φ₂ ↔
      (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ (β_ ℍ.X M).hom) ≫
          (α_ ℍ.X M ℍ.X).inv ≫ (φ₂ ▷ ℍ.X) =
        (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫
          (ℍ.X ◁ (((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫
            (ℍ.X ◁ (β_ ℍ.X M).hom) ≫ (α_ ℍ.X M ℍ.X).inv ≫
            (gammaModAction ℍ M φ₁ φ₂ ▷ ℍ.X))) ≫
          (α_ ℍ.X M ℍ.X).inv ≫ (φ₁ ▷ ℍ.X) := Iff.rfl

/-- A left `{\sf Z}`-module over a Hopf brace `ℍ` (`{}_{\mathbb{H}}\mathsf{Mod}^{\mathsf{Z}}`,
Def. 4.1). -/
structure ZhuBraceMod (ℍ : HopfBrace C) where
  /-- The underlying object in `C`. -/
  X : C
  /-- The left `H₁`-module structure on `X`. -/
  mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ X
  /-- The left `H₂`-module structure on `X`. -/
  mod₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ X
  /-- Zhu compatibility `\eqref{realZhu}` between `mod₁` and `mod₂`. -/
  compat : IsZhuCompat ℍ X mod₁.smul mod₂.smul

namespace ZhuBraceMod

omit [BraidedCategory C] in
private lemma inv_smul_hom {H X Y : C} {sX : H ⊗ X ⟶ X} {sY : H ⊗ Y ⟶ Y} {f : X ⟶ Y} {g : Y ⟶ X}
    (hf : g ≫ f = 𝟙 Y) (hg : f ≫ g = 𝟙 X) (hs : sX ≫ f = (H ◁ f) ≫ sY) :
    sY ≫ g = (H ◁ g) ≫ sX := by
  rw [← Category.id_comp (sY ≫ g), ← whiskerLeft_id H, ← hf, whiskerLeft_comp_assoc,
    ← Category.assoc (H ◁ f), ← hs, Category.assoc, hg, Category.comp_id]

variable {ℍ : HopfBrace C}

/-- The left `H₁`-action morphism `ℍ.X ⊗ M.X ⟶ M.X` of `M : ZhuBraceMod ℍ`. -/
@[expose] def smul₁ (M : ZhuBraceMod ℍ) : ℍ.X ⊗ M.X ⟶ M.X := M.mod₁.smul
/-- The left `H₂`-action morphism `ℍ.X ⊗ M.X ⟶ M.X` of `M : ZhuBraceMod ℍ`. -/
@[expose] def smul₂ (M : ZhuBraceMod ℍ) : ℍ.X ⊗ M.X ⟶ M.X := M.mod₂.smul
/-- Induced action `Γ_M : ℍ.X ⊗ M.X ⟶ M.X` of `M : ZhuBraceMod ℍ`. -/
@[expose] def gamma (M : ZhuBraceMod ℍ) : ℍ.X ⊗ M.X ⟶ M.X :=
  gammaModAction ℍ M.X M.smul₁ M.smul₂
lemma smul₁_def (M : ZhuBraceMod ℍ) : M.smul₁ = M.mod₁.smul := rfl
lemma smul₂_def (M : ZhuBraceMod ℍ) : M.smul₂ = M.mod₂.smul := rfl
lemma gamma_def (M : ZhuBraceMod ℍ) : M.gamma =
    (Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.antipode₁ ⊗ₘ M.smul₂) ≫ M.smul₁ :=
  gammaModAction_def ℍ M.X M.smul₁ M.smul₂
@[simp] lemma mk_smul₁ {X : C} (m₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ X)
    (m₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ X) (hc) : (mk X m₁ m₂ hc).smul₁ = m₁.smul := rfl
@[simp] lemma mk_smul₂ {X : C} (m₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ X)
    (m₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ X) (hc) : (mk X m₁ m₂ hc).smul₂ = m₂.smul := rfl
@[simp] lemma mod₁_smul (M : ZhuBraceMod ℍ) :
    (@ModObj.smul C _ _ C _ _ ℍ.X ℍ.mon₁ M.X M.mod₁) = M.smul₁ := rfl
@[simp] lemma mod₂_smul (M : ZhuBraceMod ℍ) :
    (@ModObj.smul C _ _ C _ _ ℍ.X ℍ.mon₂ M.X M.mod₂) = M.smul₂ := rfl
@[reassoc (attr := simp)] lemma one₁_smul₁ (M : ZhuBraceMod ℍ) :
    (ℍ.one₁ ▷ M.X) ≫ M.smul₁ = (λ_ M.X).hom := @ModObj.one_smul_self C _ _ ℍ.X ℍ.mon₁ M.X M.mod₁
@[reassoc (attr := simp)] lemma mul₁_smul₁ (M : ZhuBraceMod ℍ) :
    (ℍ.mul₁ ▷ M.X) ≫ M.smul₁ = (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₁) ≫ M.smul₁ :=
  @ModObj.mul_smul_self C _ _ ℍ.X ℍ.mon₁ M.X M.mod₁
@[reassoc (attr := simp)] lemma one₂_smul₂ (M : ZhuBraceMod ℍ) :
    (ℍ.one₂ ▷ M.X) ≫ M.smul₂ = (λ_ M.X).hom := @ModObj.one_smul_self C _ _ ℍ.X ℍ.mon₂ M.X M.mod₂
@[reassoc (attr := simp)] lemma mul₂_smul₂ (M : ZhuBraceMod ℍ) :
    (ℍ.mul₂ ▷ M.X) ≫ M.smul₂ = (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₂) ≫ M.smul₂ :=
  @ModObj.mul_smul_self C _ _ ℍ.X ℍ.mon₂ M.X M.mod₂
/-- Compatibility equation `\eqref{realZhu}` for `M : ZhuBraceMod ℍ`. -/
@[reassoc] theorem compat_eq (M : ZhuBraceMod ℍ) :
    (Δ[ℍ.X] ⊗ₘ M.smul₁) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X M.X).hom) ≫
        (α_ ℍ.X M.X ℍ.X).inv ≫ (M.smul₂ ▷ ℍ.X) =
      (Δ[ℍ.X] ▷ (ℍ.X ⊗ M.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M.X ≫
        (ℍ.mul₂ ⊗ₘ (((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫
          (ℍ.X ◁ (β_ ℍ.X M.X).hom) ≫ (α_ ℍ.X M.X ℍ.X).inv ≫ (M.gamma ▷ ℍ.X))) ≫
        (α_ ℍ.X M.X ℍ.X).inv ≫ (M.smul₁ ▷ ℍ.X) := M.compat
/-- Extensionality for `ZhuBraceMod ℍ` via heterogeneous equality of module structures. -/
theorem ext {M N : ZhuBraceMod ℍ} (hX : M.X = N.X)
    (h₁ : HEq M.mod₁ N.mod₁) (h₂ : HEq M.mod₂ N.mod₂) : M = N := by
  cases M; cases N; cases hX; cases h₁; cases h₂; rfl
/-- Extensionality for `ZhuBraceMod ℍ` via equality of `H₁`- and `H₂`-action morphisms. -/
theorem ext_smul {M N : ZhuBraceMod ℍ} (hX : M.X = N.X)
    (h₁ : M.smul₁ ≫ eqToHom hX = (ℍ.X ◁ eqToHom hX) ≫ N.smul₁)
    (h₂ : M.smul₂ ≫ eqToHom hX = (ℍ.X ◁ eqToHom hX) ≫ N.smul₂) : M = N := by
  rcases M with ⟨X, m₁, m₂, c⟩; rcases N with ⟨Y, n₁, n₂, d⟩; dsimp only at hX; subst hX
  simp only [mk_smul₁, mk_smul₂, eqToHom_refl, whiskerLeft_id,
    Category.id_comp, Category.comp_id] at h₁ h₂
  obtain rfl : m₁ = n₁ := let _ := ℍ.mon₁; ModObj.ext m₁ n₁ h₁
  obtain rfl : m₂ = n₂ := let _ := ℍ.mon₂; ModObj.ext m₂ n₂ h₂; rfl

/-- A morphism `f : M ⟶ N` in `ZhuBraceMod ℍ` is simultaneously `H₁`- and `H₂`-linear. -/
structure Hom (M N : ZhuBraceMod ℍ) where
  /-- The underlying morphism `M.X ⟶ N.X` in `C`. -/
  hom : M.X ⟶ N.X
  /-- `H₁`-linearity with respect to `M.mod₁` and `N.mod₁`. -/
  isModHom₁ : @IsModHom C _ _ C _ _ ℍ.X ℍ.mon₁ M.X N.X M.mod₁ N.mod₁ hom := by cat_disch
  /-- `H₂`-linearity with respect to `M.mod₂` and `N.mod₂`. -/
  isModHom₂ : @IsModHom C _ _ C _ _ ℍ.X ℍ.mon₂ M.X N.X M.mod₂ N.mod₂ hom := by cat_disch
@[ext] theorem Hom.ext {M N : ZhuBraceMod ℍ} {f g : Hom M N} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl
/-- Construct a morphism in `ZhuBraceMod ℍ` from explicit `H₁`- and `H₂`-linearity proofs. -/
def Hom.mk' {M N : ZhuBraceMod ℍ} (f : M.X ⟶ N.X)
    (h₁ : M.smul₁ ≫ f = (ℍ.X ◁ f) ≫ N.smul₁ := by cat_disch)
    (h₂ : M.smul₂ ≫ f = (ℍ.X ◁ f) ≫ N.smul₂ := by cat_disch) : Hom M N :=
  ⟨f, @IsModHom.mk C _ _ C _ _ ℍ.X ℍ.mon₁ M.X N.X M.mod₁ N.mod₁ f h₁,
    @IsModHom.mk C _ _ C _ _ ℍ.X ℍ.mon₂ M.X N.X M.mod₂ N.mod₂ f h₂⟩
@[simp] lemma Hom.mk'_hom {M N : ZhuBraceMod ℍ} (f : M.X ⟶ N.X) (h₁ h₂) :
    (Hom.mk' f h₁ h₂).hom = f := by rfl
/-- Category structure on `ZhuBraceMod ℍ` (`{}_{\mathbb{H}}\mathsf{Mod}^{\mathsf{Z}}`). -/
instance instCategory : Category (ZhuBraceMod ℍ) where
  Hom := Hom
  id M := ⟨𝟙 M.X, let _ := ℍ.mon₁; let _ := M.mod₁; inferInstance,
    let _ := ℍ.mon₂; let _ := M.mod₂; inferInstance⟩
  comp {M N K} f g := ⟨f.hom ≫ g.hom,
    let _ := ℍ.mon₁; let _ := M.mod₁; let _ := N.mod₁; let _ := K.mod₁
    let _ := f.isModHom₁; let _ := g.isModHom₁; inferInstance,
    let _ := ℍ.mon₂; let _ := M.mod₂; let _ := N.mod₂; let _ := K.mod₂
    let _ := f.isModHom₂; let _ := g.isModHom₂; inferInstance⟩
@[simp] lemma id_hom (M : ZhuBraceMod ℍ) : Hom.hom (𝟙 M) = 𝟙 M.X := rfl
@[reassoc, simp] lemma comp_hom {M N K : ZhuBraceMod ℍ} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl
@[ext] theorem hom_ext {M N : ZhuBraceMod ℍ} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g := Hom.ext h
@[simp] lemma eqToHom_hom {M N : ZhuBraceMod ℍ} (h : M = N) :
    (eqToHom h).hom = eqToHom (congrArg ZhuBraceMod.X h) := by subst h; rfl
@[reassoc (attr := simp)] lemma smul₁_hom {M N : ZhuBraceMod ℍ} (f : M ⟶ N) :
    M.smul₁ ≫ f.hom = (ℍ.X ◁ f.hom) ≫ N.smul₁ :=
  @IsModHom.smul_hom C _ _ C _ _ ℍ.X ℍ.mon₁ M.X N.X M.mod₁ N.mod₁ f.hom f.isModHom₁
@[reassoc (attr := simp)] lemma smul₂_hom {M N : ZhuBraceMod ℍ} (f : M ⟶ N) :
    M.smul₂ ≫ f.hom = (ℍ.X ◁ f.hom) ≫ N.smul₂ :=
  @IsModHom.smul_hom C _ _ C _ _ ℍ.X ℍ.mon₂ M.X N.X M.mod₂ N.mod₂ f.hom f.isModHom₂
/-- Faithful conservative forgetful functor `ZhuBraceMod ℍ ⥤ C`. -/
@[expose] def forget (ℍ : HopfBrace C) : ZhuBraceMod ℍ ⥤ C where obj M := M.X; map f := f.hom
@[simp] lemma forget_obj (M : ZhuBraceMod ℍ) : (forget ℍ).obj M = M.X := rfl
@[simp] lemma forget_map {M N : ZhuBraceMod ℍ} (f : M ⟶ N) : (forget ℍ).map f = f.hom := rfl
instance instFaithfulForget : (forget ℍ).Faithful where map_injective h := Hom.ext h
instance instReflectsIsomorphismsForget : (forget ℍ).ReflectsIsomorphisms where
  reflects {M N} f e := by
    let _ : IsIso f.hom := e
    exact ⟨⟨Hom.mk' (inv f.hom) (inv_smul_hom (by simp) (by simp) (smul₁_hom f))
      (inv_smul_hom (by simp) (by simp) (smul₂_hom f)), hom_ext (by simp), hom_ext (by simp)⟩⟩
/-- Forgetful functor `ZhuBraceMod ℍ ⥤ ℍ.Mod₁`. -/
@[expose] def forget₁ (ℍ : HopfBrace C) : ZhuBraceMod ℍ ⥤ ℍ.Mod₁ where
  obj M := let _ := ℍ.mon₁; let _ := M.mod₁; ⟨M.X⟩
  map {M N} f := let _ := ℍ.mon₁; let _ := M.mod₁; let _ := N.mod₁; let _ := f.isModHom₁; ⟨f.hom⟩
instance instFaithfulForget₁ : (forget₁ ℍ).Faithful where
  map_injective h := let _ := ℍ.mon₁; Hom.ext (congrArg Mod.Hom.hom h)
/-- Forgetful functor `ZhuBraceMod ℍ ⥤ ℍ.Mod₂`. -/
@[expose] def forget₂ (ℍ : HopfBrace C) : ZhuBraceMod ℍ ⥤ ℍ.Mod₂ where
  obj M := let _ := ℍ.mon₂; let _ := M.mod₂; ⟨M.X⟩
  map {M N} f := let _ := ℍ.mon₂; let _ := M.mod₂; let _ := N.mod₂; let _ := f.isModHom₂; ⟨f.hom⟩
instance instFaithfulForget₂ : (forget₂ ℍ).Faithful where
  map_injective h := let _ := ℍ.mon₂; Hom.ext (congrArg Mod.Hom.hom h)
/-- Construct an isomorphism in `ZhuBraceMod ℍ` from `e : M.X ≅ N.X` and forward linearity. -/
def mkIso {M N : ZhuBraceMod ℍ} (e : M.X ≅ N.X)
    (h₁ : M.smul₁ ≫ e.hom = (ℍ.X ◁ e.hom) ≫ N.smul₁ := by cat_disch)
    (h₂ : M.smul₂ ≫ e.hom = (ℍ.X ◁ e.hom) ≫ N.smul₂ := by cat_disch) : M ≅ N :=
  ⟨Hom.mk' e.hom h₁ h₂, Hom.mk' e.inv (inv_smul_hom e.inv_hom_id e.hom_inv_id h₁)
    (inv_smul_hom e.inv_hom_id e.hom_inv_id h₂), hom_ext (by simp), hom_ext (by simp)⟩
@[simp] lemma mkIso_hom_hom {M N : ZhuBraceMod ℍ} (e : M.X ≅ N.X) (h₁ h₂) :
    (mkIso e h₁ h₂).hom.hom = e.hom := by rfl
@[simp] lemma mkIso_inv_hom {M N : ZhuBraceMod ℍ} (e : M.X ≅ N.X) (h₁ h₂) :
    (mkIso e h₁ h₂).inv.hom = e.inv := by rfl
end ZhuBraceMod
end ZhuModulesDef

/-! ### 2. `[ZHU, Lemma 3.2]` Equivalence and Full Subcategory Inclusion -/

section ZhuLemma32
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

private lemma zhu_counit_tail (H M : C) [ComonObj H] (ψ : H ⊗ M ⟶ M) :
    (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv ≫ (ψ ▷ H) ≫
        (M ◁ ε[H]) ≫ (ρ_ M).hom = ((H ◁ ε[H]) ▷ M) ≫ ((ρ_ H).hom ▷ M) ≫ ψ := by
  have h2 : (α_ H M H).inv ≫ ((H ⊗ M) ◁ ε[H]) ≫ (ρ_ (H ⊗ M)).hom =
      (H ◁ ((M ◁ ε[H]) ≫ (ρ_ M).hom)) := by
    rw [← associator_inv_naturality_right_assoc, whiskerLeft_comp]; congr 1; monoidal
  have h3 : (β_ H M).hom ≫ (M ◁ ε[H]) ≫ (ρ_ M).hom = (ε[H] ▷ M) ≫ (λ_ M).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← whisker_exchange_assoc, rightUnitor_naturality, reassoc_of% h2,
    ← whiskerLeft_comp_assoc H (β_ H M).hom, h3, whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc, triangle_assoc]

private lemma zhu_counit_elim_left (H M : C) [ComonObj H] (ψ : H ⊗ M ⟶ M) :
    (Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv ≫ (ψ ▷ H) ≫
        (M ◁ ε[H]) ≫ (ρ_ M).hom = ψ := by
  simp only [zhu_counit_tail]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_counit,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

private lemma zhu_counit_elim_right (H M : C) [ComonObj H] (ψ : H ⊗ M ⟶ M) :
    ((Δ[H] ≫ (β_ H H).hom) ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫
        (α_ H M H).inv ≫ (ψ ▷ H) ≫ (M ◁ ε[H]) ≫ (ρ_ M).hom = ψ := by
  simp only [zhu_counit_tail]
  have hc : Δ[H] ≫ (β_ H H).hom ≫ (H ◁ ε[H]) ≫ (ρ_ H).hom = 𝟙 H := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, ComonObj.counit_comul_assoc,
      Iso.inv_hom_id]
  simp only [← comp_whiskerRight_assoc, Category.assoc, hc, id_whiskerRight, Category.id_comp]

private lemma zhu_unit_pre_coh (A B M : C) :
    ((A ⊗ B) ◁ (λ_ M).inv) ≫ tensorμ A B (𝟙_ C) M ≫ ((ρ_ A).hom ▷ (B ⊗ M)) = (α_ A B M).hom := by
  simp only [tensorμ, braiding_tensorUnit_right]; monoidal

private lemma zhu_coassoc_coh (A B C' M : C) :
    (α_ (A ⊗ B) C' M).hom ≫ ((A ⊗ B) ◁ (β_ C' M).hom) ≫ (α_ (A ⊗ B) M C').inv ≫
        ((α_ A B M).hom ▷ C') ≫ (α_ A (B ⊗ M) C').hom =
      ((α_ A B C').hom ▷ M) ≫ (α_ A (B ⊗ C') M).hom ≫ (A ◁ (α_ B C' M).hom) ≫
        (A ◁ (B ◁ (β_ C' M).hom)) ≫ (A ◁ (α_ B M C').inv) := by
  have hp1 : ((α_ A B C').hom ▷ M) ≫ (α_ A (B ⊗ C') M).hom ≫ (A ◁ (α_ B C' M).hom) =
      (α_ (A ⊗ B) C' M).hom ≫ (α_ A B (C' ⊗ M)).hom := by monoidal
  have hp2 : (α_ A B (M ⊗ C')).hom ≫ (A ◁ (α_ B M C').inv) =
      (α_ (A ⊗ B) M C').inv ≫ ((α_ A B M).hom ▷ C') ≫ (α_ A (B ⊗ M) C').hom := by monoidal
  symm; slice_lhs 1 3 => rw [hp1]
  simp only [Category.assoc]; rw [← associator_naturality_right_assoc, hp2]

omit [BraidedCategory C] in
private lemma zhu_delta_comul_pull (H M : C) [ComonObj H] :
    (Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ (Δ[H] ▷ M)) =
      ((Δ[H] ≫ (Δ[H] ▷ H)) ▷ M) ≫ ((α_ H H H).hom ▷ M) ≫ (α_ H (H ⊗ H) M).hom := by
  rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, ComonObj.comul_assoc,
    comp_whiskerRight, comp_whiskerRight, ← comp_whiskerRight_assoc, Category.assoc]

private lemma zhu_delta_braid_push (H K : C) [ComonObj H] :
    (Δ[H] ▷ K) ≫ (α_ H H K).hom ≫ (H ◁ (β_ H K).hom) ≫ (α_ H K H).inv ≫ ((Δ[H] ▷ K) ▷ H) =
      ((Δ[H] ≫ (Δ[H] ▷ H)) ▷ K) ≫ (α_ (H ⊗ H) H K).hom ≫
        ((H ⊗ H) ◁ (β_ H K).hom) ≫ (α_ (H ⊗ H) K H).inv := by
  rw [← associator_inv_naturality_left, whisker_exchange_assoc,
    ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc]

private lemma zhu_delta_gamma_pull (H M : C) [ComonObj H] (ψ : H ⊗ M ⟶ M) :
    (Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ ((Δ[H] ▷ M) ≫ (α_ H H M).hom ≫
        (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv ≫ (ψ ▷ H))) =
      (Δ[H] ▷ M) ≫ (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv ≫
        ((Δ[H] ▷ M) ▷ H) ≫ ((α_ H H M).hom ▷ H) ≫ (α_ H (H ⊗ M) H).hom ≫ (H ◁ (ψ ▷ H)) := by
  simp only [whiskerLeft_comp]; slice_lhs 1 3 => rw [zhu_delta_comul_pull]
  symm; slice_lhs 1 5 => rw [zhu_delta_braid_push]
  have hc := congrArg (((Δ[H] ≫ (Δ[H] ▷ H)) ▷ M) ≫ · ≫ (H ◁ (ψ ▷ H)))
    (zhu_coassoc_coh H H H M)
  simp only [Category.assoc] at hc ⊢; exact hc

private lemma zhu_tensorμ_braid_coh (H₁ H₂ H₃ H' M : C) :
    (α_ (H₁ ⊗ H₂) H₃ (H' ⊗ M)).hom ≫ ((H₁ ⊗ H₂) ◁ (β_ H₃ (H' ⊗ M)).hom) ≫
        (α_ (H₁ ⊗ H₂) (H' ⊗ M) H₃).inv ≫ (tensorμ H₁ H₂ H' M ▷ H₃) =
      ((α_ H₁ H₂ H₃).hom ▷ (H' ⊗ M)) ≫ tensorμ H₁ (H₂ ⊗ H₃) H' M ≫
        ((H₁ ⊗ H') ◁ ((α_ H₂ H₃ M).hom ≫ (H₂ ◁ (β_ H₃ M).hom) ≫ (α_ H₂ M H₃).inv)) ≫
        (α_ (H₁ ⊗ H') (H₂ ⊗ M) H₃).inv := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ ((H₁ ⊗ H₂) ◁ ((β_ H₃ H').hom ▷ M)) ⊗≫ (((H₁ ⊗ (H₂ ⊗ H')) ◁
        (β_ H₃ M).hom) ≫ ((H₁ ◁ (β_ H₂ H').hom) ▷ (M ⊗ H₃))) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((H₁ ⊗ H₂) ◁ ((β_ H₃ H').hom ▷ M)) ⊗≫ (((H₁ ◁ (β_ H₂ H').hom) ▷
        (H₃ ⊗ M)) ≫ ((H₁ ⊗ (H' ⊗ H₂)) ◁ (β_ H₃ M).hom)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange (H₁ ◁ (β_ H₂ H').hom) (β_ H₃ M).hom]
    _ = _ := by monoidal

/-- Forward implication of `[ZHU, Lemma 3.2]`: `IsZhuCompat` implies `IsBraceModCompat`. -/
theorem isZhuCompat_implies_isBraceModCompat (ℍ : HopfBrace C) (M : C)
    (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) (h : IsZhuCompat ℍ M φ₁ φ₂) : IsBraceModCompat ℍ M φ₁ φ₂ := by
  rw [isZhuCompat_iff] at h; rw [isBraceModCompat_iff]
  have hc := congrArg (· ≫ (M ◁ ε[ℍ.X]) ≫ (ρ_ M).hom) h
  rw [tensorHom_def' Δ[ℍ.X] φ₁] at hc; simp only [Category.assoc] at hc
  rw [zhu_counit_elim_left] at hc
  have hfin : (φ₁ ▷ ℍ.X) ≫ (M ◁ ε[ℍ.X]) ≫ (ρ_ M).hom =
      ((ℍ.X ⊗ M) ◁ ε[ℍ.X]) ≫ (ρ_ (ℍ.X ⊗ M)).hom ≫ φ₁ := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
  have hα : (α_ ℍ.X M ℍ.X).inv ≫ ((ℍ.X ⊗ M) ◁ ε[ℍ.X]) ≫ (ρ_ (ℍ.X ⊗ M)).hom =
      (ℍ.X ◁ ((M ◁ ε[ℍ.X]) ≫ (ρ_ M).hom)) := by
    rw [← associator_inv_naturality_right_assoc]; monoidal
  rw [hfin, reassoc_of% hα, tensorHom_def ℍ.mul₂] at hc
  simp only [Category.assoc, ← whiskerLeft_comp_assoc ℍ.X] at hc
  rwa [zhu_counit_elim_right ℍ.X M (gammaModAction ℍ M φ₁ φ₂), ← tensorHom_def_assoc] at hc

/-- Forward implication of `[ZHU, Lemma 3.2]`: `IsZhuCompat` implies `IsZhuCond`. -/
theorem isZhuCompat_implies_isZhuCond (ℍ : HopfBrace C) (M : C)
    (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M) (φ₂ : ℍ.X ⊗ M ⟶ M)
    (h : IsZhuCompat ℍ M mod₁.smul φ₂) : IsZhuCond ℍ M mod₁.smul φ₂ := by
  let _ := ℍ.mon₁; rw [isZhuCompat_iff] at h; rw [isZhuCond_iff]
  let R₀ : ℍ.X ⊗ M ⟶ M ⊗ ℍ.X := ((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫
    (ℍ.X ◁ (β_ ℍ.X M).hom) ≫ (α_ ℍ.X M ℍ.X).inv ≫ (gammaModAction ℍ M mod₁.smul φ₂ ▷ ℍ.X)
  have hone : (ℍ.one₁ ▷ M) ≫ mod₁.smul = (λ_ M).hom :=
    @ModObj.one_smul_self C _ _ ℍ.X ℍ.mon₁ M mod₁
  have hL : (ℍ.X ◁ ((λ_ M).inv ≫ (ℍ.one₁ ▷ M))) ≫ (Δ[ℍ.X] ⊗ₘ mod₁.smul) = Δ[ℍ.X] ▷ M := by
    rw [tensorHom_def', ← whiskerLeft_comp_assoc, Category.assoc (λ_ M).inv, hone,
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  have hnat := tensorμ_natural_right ℍ.X ℍ.X ℍ.one₁ (𝟙 M)
  rw [whiskerLeft_id, tensorHom_id] at hnat
  have hmul : ((ℍ.X ◁ ℍ.one₁) ⊗ₘ 𝟙 (ℍ.X ⊗ M)) ≫ (ℍ.mul₂ ⊗ₘ R₀) =
      ((ρ_ ℍ.X).hom ▷ (ℍ.X ⊗ M)) ≫ (ℍ.X ◁ R₀) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, ℍ.one₁_eq_one₂, ℍ.mul₂_one₂, tensorHom_def]
  calc (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ (β_ ℍ.X M).hom) ≫
        (α_ ℍ.X M ℍ.X).inv ≫ (φ₂ ▷ ℍ.X)
      = (ℍ.X ◁ ((λ_ M).inv ≫ (ℍ.one₁ ▷ M))) ≫ (Δ[ℍ.X] ⊗ₘ mod₁.smul) ≫ (α_ ℍ.X ℍ.X M).hom ≫
          (ℍ.X ◁ (β_ ℍ.X M).hom) ≫ (α_ ℍ.X M ℍ.X).inv ≫ (φ₂ ▷ ℍ.X) := by rw [← reassoc_of% hL]
    _ = (ℍ.X ◁ ((λ_ M).inv ≫ (ℍ.one₁ ▷ M))) ≫ (Δ[ℍ.X] ▷ (ℍ.X ⊗ M)) ≫
          tensorμ ℍ.X ℍ.X ℍ.X M ≫ (ℍ.mul₂ ⊗ₘ R₀) ≫ (α_ ℍ.X M ℍ.X).inv ≫
          (mod₁.smul ▷ ℍ.X) := by dsimp only [R₀]; rw [h]
    _ = _ := by
      rw [whisker_exchange_assoc, whiskerLeft_comp, Category.assoc, reassoc_of% hnat,
        reassoc_of% hmul, reassoc_of% (zhu_unit_pre_coh ℍ.X ℍ.X M)]

private lemma zhu_cond_antipode_cancel (ℍ : HopfBrace C) (M : C)
    (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M) (R₀ : ℍ.X ⊗ M ⟶ M ⊗ ℍ.X) :
    (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.antipode₁ ▷ (ℍ.X ⊗ M)) ≫
        (ℍ.X ◁ ((Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ R₀) ≫ (α_ ℍ.X M ℍ.X).inv ≫
          (mod₁.smul ▷ ℍ.X))) ≫ (α_ ℍ.X M ℍ.X).inv ≫ (mod₁.smul ▷ ℍ.X) = R₀ := by
  have hone : (ℍ.one₁ ▷ M) ≫ mod₁.smul = (λ_ M).hom :=
    @ModObj.one_smul_self C _ _ ℍ.X ℍ.mon₁ M mod₁
  have htail : (ℍ.X ◁ (mod₁.smul ▷ ℍ.X)) ≫ (α_ ℍ.X M ℍ.X).inv ≫ (mod₁.smul ▷ ℍ.X) =
      (α_ ℍ.X (ℍ.X ⊗ M) ℍ.X).inv ≫ ((α_ ℍ.X ℍ.X M).inv ▷ ℍ.X) ≫
        ((ℍ.mul₁ ▷ M) ▷ ℍ.X) ≫ (mod₁.smul ▷ ℍ.X) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      @ModObj.mul_smul_self_flip C _ _ ℍ.X ℍ.mon₁ M mod₁, comp_whiskerRight, comp_whiskerRight]
    rfl
  have hcoh1 : (ℍ.X ◁ (α_ ℍ.X M ℍ.X).inv) ≫ (α_ ℍ.X (ℍ.X ⊗ M) ℍ.X).inv ≫
        ((α_ ℍ.X ℍ.X M).inv ▷ ℍ.X) =
      (α_ ℍ.X ℍ.X (M ⊗ ℍ.X)).inv ≫ (α_ (ℍ.X ⊗ ℍ.X) M ℍ.X).inv := by monoidal
  have hcoh2 : (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ (Δ[ℍ.X] ▷ M)) ≫
        (ℍ.X ◁ (α_ ℍ.X ℍ.X M).hom) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ M)).inv =
      (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (Δ[ℍ.X] ▷ (ℍ.X ⊗ M)) := by
    have hb : ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ M) ≫ (α_ ℍ.X (ℍ.X ⊗ ℍ.X) M).hom ≫
          (ℍ.X ◁ (α_ ℍ.X ℍ.X M).hom) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ M)).inv =
        (α_ (ℍ.X ⊗ ℍ.X) ℍ.X M).hom := by monoidal
    slice_lhs 1 3 => rw [zhu_delta_comul_pull]
    slice_lhs 2 5 => rw [hb]
    rw [comp_whiskerRight_assoc, associator_naturality_left]
  have hp4 : (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ε[ℍ.X] ▷ (ℍ.X ⊗ M)) = (λ_ (ℍ.X ⊗ M)).inv := by
    rw [← associator_naturality_left, ← comp_whiskerRight_assoc, ComonObj.counit_comul]; monoidal
  simp only [whiskerLeft_comp, Category.assoc]
  rw [htail, reassoc_of% hcoh1, associator_inv_naturality_right_assoc]
  slice_lhs 3 6 =>
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  slice_lhs 1 5 => rw [hcoh2]
  simp only [Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
  slice_lhs 3 5 => rw [← comp_whiskerRight, ← comp_whiskerRight, ℍ.antipode₁_left]
  simp only [Category.assoc, comp_whiskerRight]; rw [← whisker_exchange_assoc]
  slice_lhs 1 3 => rw [hp4]
  simp only [Category.assoc]; rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, hone]
  slice_lhs 1 2 => rw [← leftUnitor_inv_naturality]
  have hc : (λ_ (M ⊗ ℍ.X)).inv ≫ (α_ (𝟙_ C) M ℍ.X).inv ≫ ((λ_ M).hom ▷ ℍ.X) =
      𝟙 (M ⊗ ℍ.X) := by monoidal
  simp only [Category.assoc, hc, Category.comp_id]

/-- Key step of Theorem 4.2 and `[ZHU, Lemma 3.2]`: `IsZhuCond` implies
`IsInCocommClass (gammaModAction ℍ M mod₁.smul φ₂)`. -/
theorem isZhuCond_implies_isInCocommClass (ℍ : HopfBrace C) (M : C)
    (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M) (φ₂ : ℍ.X ⊗ M ⟶ M)
    (h : IsZhuCond ℍ M mod₁.smul φ₂) : IsInCocommClass (gammaModAction ℍ M mod₁.smul φ₂) := by
  let _ := ℍ.mon₁; rw [isZhuCond_iff] at h; rw [isInCocommClass_iff]
  let Γ := gammaModAction ℍ M mod₁.smul φ₂
  let L₀ : ℍ.X ⊗ M ⟶ M ⊗ ℍ.X := (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ (β_ ℍ.X M).hom) ≫
    (α_ ℍ.X M ℍ.X).inv ≫ (φ₂ ▷ ℍ.X)
  let R₀ : ℍ.X ⊗ M ⟶ M ⊗ ℍ.X := ((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫
    (ℍ.X ◁ (β_ ℍ.X M).hom) ≫ (α_ ℍ.X M ℍ.X).inv ≫ (Γ ▷ ℍ.X)
  have h1 : (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ (β_ ℍ.X M).hom) ≫
        (α_ ℍ.X M ℍ.X).inv ≫ (Γ ▷ ℍ.X) =
      (Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.antipode₁ ▷ (ℍ.X ⊗ M)) ≫ (ℍ.X ◁ L₀) ≫
        (α_ ℍ.X M ℍ.X).inv ≫ (mod₁.smul ▷ ℍ.X) := by
    have hsplit : ((ℍ.antipode₁ ▷ (ℍ.X ⊗ M)) ▷ ℍ.X) ≫ ((ℍ.X ◁ φ₂) ▷ ℍ.X) =
        (α_ ℍ.X (ℍ.X ⊗ M) ℍ.X).hom ≫ (ℍ.X ◁ (φ₂ ▷ ℍ.X)) ≫
          (ℍ.antipode₁ ▷ (M ⊗ ℍ.X)) ≫ (α_ ℍ.X M ℍ.X).inv := by
      symm; rw [whisker_exchange_assoc, ← associator_naturality_left_assoc,
        ← associator_naturality_middle_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← whisker_exchange_assoc ℍ.antipode₁ L₀]; dsimp only [L₀]
    rw [reassoc_of% (zhu_delta_gamma_pull ℍ.X M φ₂)]
    dsimp only [Γ]; rw [gammaModAction_def, tensorHom_def ℍ.antipode₁ φ₂]
    simp only [comp_whiskerRight, Category.assoc]; rw [reassoc_of% hsplit]
  rw [h1, show L₀ = _ from h, zhu_cond_antipode_cancel ℍ M mod₁ R₀]

/-- Backward half of `[ZHU, Lemma 3.2]`: `IsBraceModCompat` together with `IsInCocommClass`
implies `IsZhuCompat`. -/
theorem isZhuCompat_of_isBraceModCompat_of_isInCocommClass (ℍ : HopfBrace C) (M : C)
    (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) (hc : IsBraceModCompat ℍ M φ₁ φ₂)
    (hcc : IsInCocommClass (gammaModAction ℍ M φ₁ φ₂)) : IsZhuCompat ℍ M φ₁ φ₂ := by
  rw [isBraceModCompat_iff] at hc; rw [isZhuCompat_iff]
  let Γ := gammaModAction ℍ M φ₁ φ₂
  have hL : ((ℍ.X ⊗ ℍ.X) ◁ φ₁) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ (β_ ℍ.X M).hom) ≫
        (α_ ℍ.X M ℍ.X).inv ≫ (φ₂ ▷ ℍ.X) =
      (α_ ℍ.X ℍ.X (ℍ.X ⊗ M)).hom ≫ (ℍ.X ◁ (β_ ℍ.X (ℍ.X ⊗ M)).hom) ≫
        (α_ ℍ.X (ℍ.X ⊗ M) ℍ.X).inv ≫ (((ℍ.X ◁ φ₁) ≫ φ₂) ▷ ℍ.X) := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc ℍ.X (ℍ.X ◁ φ₁),
      BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, comp_whiskerRight]
  have hnat := tensorμ_natural_left (𝟙 ℍ.X) Δ[ℍ.X] ℍ.X M
  rw [id_tensorHom, id_whiskerRight] at hnat
  have hfin : (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ M) ℍ.X).inv ≫ ((ℍ.mul₂ ⊗ₘ Γ) ▷ ℍ.X) =
      (ℍ.mul₂ ⊗ₘ (Γ ▷ ℍ.X)) ≫ (α_ ℍ.X M ℍ.X).inv := by
    rw [← tensorHom_id (ℍ.mul₂ ⊗ₘ Γ) ℍ.X, ← associator_inv_naturality, tensorHom_id]
  have hmid : ((ℍ.X ⊗ ℍ.X) ◁ ((Δ[ℍ.X] ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ (β_ ℍ.X M).hom) ≫
        (α_ ℍ.X M ℍ.X).inv)) ≫ (ℍ.mul₂ ⊗ₘ (Γ ▷ ℍ.X)) =
      (ℍ.mul₂ ⊗ₘ (((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫
        (ℍ.X ◁ (β_ ℍ.X M).hom) ≫ (α_ ℍ.X M ℍ.X).inv ≫ (Γ ▷ ℍ.X))) := by
    rw [tensorHom_def' ℍ.mul₂ (Γ ▷ ℍ.X), ← whiskerLeft_comp_assoc]; simp only [Category.assoc]
    rw [hcc.cocomm_smul, ← tensorHom_def']
  rw [tensorHom_def Δ[ℍ.X] φ₁, Category.assoc, hL, hc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% (zhu_delta_braid_push ℍ.X (ℍ.X ⊗ M)),
    reassoc_of% (zhu_tensorμ_braid_coh ℍ.X ℍ.X ℍ.X ℍ.X M),
    ← comp_whiskerRight_assoc, Category.assoc Δ[ℍ.X], ← ComonObj.comul_assoc,
    comp_whiskerRight_assoc, reassoc_of% hnat, id_tensorHom (ℍ.X ⊗ ℍ.X) (Δ[ℍ.X] ▷ M),
    ← whiskerLeft_comp_assoc (ℍ.X ⊗ ℍ.X) (Δ[ℍ.X] ▷ M),
    reassoc_of% hfin, reassoc_of% hmid, comp_whiskerRight_assoc]

/-- `[ZHU, Lemma 3.2]`: for any left `H₁`-module `(M, mod₁)` and morphism
`φ₂ : ℍ.X ⊗ M ⟶ M`, Zhu's compatibility `\eqref{realZhu}` holds iff `\eqref{compatmodH}` and
`\eqref{condModZhu}` hold. -/
theorem isZhuCompat_iff_isBraceModCompat_and_isZhuCond (ℍ : HopfBrace C) (M : C)
    (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M) (φ₂ : ℍ.X ⊗ M ⟶ M) :
    IsZhuCompat ℍ M mod₁.smul φ₂ ↔
      IsBraceModCompat ℍ M mod₁.smul φ₂ ∧ IsZhuCond ℍ M mod₁.smul φ₂ :=
  ⟨fun h ↦ ⟨isZhuCompat_implies_isBraceModCompat ℍ M mod₁.smul φ₂ h,
    isZhuCompat_implies_isZhuCond ℍ M mod₁ φ₂ h⟩,
   fun ⟨hc, hz⟩ ↦ isZhuCompat_of_isBraceModCompat_of_isInCocommClass ℍ M mod₁.smul φ₂ hc
     (isZhuCond_implies_isInCocommClass ℍ M mod₁ φ₂ hz)⟩

namespace ZhuBraceMod
variable {ℍ : HopfBrace C}

/-- Coerce `M : ZhuBraceMod ℍ` to a left `ℍ`-module `BraceMod ℍ` via `[ZHU, Lemma 3.2]`. -/
@[expose] def toBraceMod (M : ZhuBraceMod ℍ) : BraceMod ℍ where
  X := M.X; mod₁ := M.mod₁; mod₂ := M.mod₂
  compat := isZhuCompat_implies_isBraceModCompat ℍ M.X M.smul₁ M.smul₂ M.compat
/-- Zhu compatibility `\eqref{condModZhu}` for `M : ZhuBraceMod ℍ`. -/
theorem zhuCond (M : ZhuBraceMod ℍ) : IsZhuCond ℍ M.X M.smul₁ M.smul₂ :=
  isZhuCompat_implies_isZhuCond ℍ M.X M.mod₁ M.smul₂ M.compat
/-- Membership of `M.gamma` in the cocommutativity class for every `M : ZhuBraceMod ℍ`. -/
instance instIsInCocommClassGamma (M : ZhuBraceMod ℍ) : IsInCocommClass M.gamma :=
  isZhuCond_implies_isInCocommClass ℍ M.X M.mod₁ M.smul₂ M.zhuCond

/-- Canonical full and faithful inclusion functor `ZhuBraceMod ℍ ⥤ BraceMod ℍ`
(`{}_{\mathbb{H}}\mathsf{Mod}^{\mathsf{Z}} \hookrightarrow {}_{\mathbb{H}}\mathsf{Mod}`). -/
@[expose] def inclToBraceMod (ℍ : HopfBrace C) : ZhuBraceMod ℍ ⥤ BraceMod ℍ where
  obj M := M.toBraceMod; map f := ⟨f.hom, f.isModHom₁, f.isModHom₂⟩
@[simp] lemma inclToBraceMod_map_hom {M N : ZhuBraceMod ℍ} (f : M ⟶ N) :
    ((inclToBraceMod ℍ).map f).hom = f.hom := rfl
/-- Bundled full-and-faithful witness for `ZhuBraceMod.inclToBraceMod ℍ`. -/
def fullyFaithfulInclToBraceMod (ℍ : HopfBrace C) : (inclToBraceMod ℍ).FullyFaithful where
  preimage f := ⟨f.hom, f.isModHom₁, f.isModHom₂⟩
  map_preimage _ := BraceMod.hom_ext rfl; preimage_map _ := hom_ext rfl
instance instFullInclToBraceMod (ℍ : HopfBrace C) : (inclToBraceMod ℍ).Full :=
  (fullyFaithfulInclToBraceMod ℍ).full
instance instFaithfulInclToBraceMod (ℍ : HopfBrace C) : (inclToBraceMod ℍ).Faithful :=
  (fullyFaithfulInclToBraceMod ℍ).faithful
end ZhuBraceMod
end ZhuLemma32

/-! ### 3. Theorem 4.2 and Corollaries 4.3–4.5 -/

section MainTheorems
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

namespace BraceMod
variable {ℍ : HopfBrace C}

/-- Theorem 4.2 (equivalence on `\eqref{condModZhu}`): for `M : BraceMod ℍ`, condition
`\eqref{condModZhu}` holds iff `M.gamma` lies in the cocommutativity class of `H₂`. -/
theorem isZhuCond_iff_isInCocommClass (M : BraceMod ℍ) :
    IsZhuCond ℍ M.X M.smul₁ M.smul₂ ↔ IsInCocommClass M.gamma := by
  refine ⟨fun h ↦ isZhuCond_implies_isInCocommClass ℍ M.X M.mod₁ M.smul₂ h, fun hcc ↦ ?_⟩
  rw [isZhuCond_iff, ← M.gamma_eq_gammaModAction]; symm
  rw [← hcc.cocomm_smul, reassoc_of% (zhu_delta_gamma_pull ℍ.X M.X M.gamma),
    associator_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, ← comp_whiskerRight, ← M.smul₂_eq_smul₁_gamma]

/-- Theorem 4.2: `M : BraceMod ℍ` satisfies Zhu's condition `\eqref{realZhu}`
iff `M.gamma` belongs to the cocommutativity class of `H₂`. -/
theorem isZhuCompat_iff_isInCocommClass (M : BraceMod ℍ) :
    IsZhuCompat ℍ M.X M.smul₁ M.smul₂ ↔ IsInCocommClass M.gamma := by
  have h := isZhuCompat_iff_isBraceModCompat_and_isZhuCond ℍ M.X M.mod₁ M.smul₂
  simp only [mod₁_smul, M.isZhuCond_iff_isInCocommClass] at h
  rw [h]; exact ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨M.compat, h'⟩⟩

/-- Theorem 4.2 (categorical form): `M : BraceMod ℍ` lies in the image of
`ZhuBraceMod.inclToBraceMod ℍ` iff `M.gamma` belongs to the cocommutativity class of `H₂`. -/
theorem exists_zhuBraceMod_iff_isInCocommClass (M : BraceMod ℍ) :
    (∃ Z : ZhuBraceMod ℍ, (ZhuBraceMod.inclToBraceMod ℍ).obj Z = M) ↔
      IsInCocommClass M.gamma :=
  ⟨fun ⟨Z, hZ⟩ ↦ hZ ▸ Z.instIsInCocommClassGamma, fun hcc ↦
    ⟨⟨M.X, M.mod₁, M.mod₂, M.isZhuCompat_iff_isInCocommClass.mpr hcc⟩,
      BraceMod.ext rfl HEq.rfl HEq.rfl⟩⟩
end BraceMod

section Corollaries
variable (ℍ : HopfBrace C)

/-- Corollary 4.3: functor
`{}_{\mathbb{H}}\mathsf{Mod}^{\mathsf{Z}} \to {}_{\mathbb{H}}\mathsf{Mod}^{\mathsf{cc}}`. -/
@[expose] def zhuBraceModToBraceModCC : ZhuBraceMod ℍ ⥤ BraceModCC ℍ where
  obj M := ⟨M.toBraceMod, M.instIsInCocommClassGamma⟩
  map f := InducedCategory.homMk ⟨f.hom, f.isModHom₁, f.isModHom₂⟩

/-- Corollary 4.3: inverse functor
`{}_{\mathbb{H}}\mathsf{Mod}^{\mathsf{cc}} \to {}_{\mathbb{H}}\mathsf{Mod}^{\mathsf{Z}}`. -/
@[expose] def braceModCCToZhuBraceMod : BraceModCC ℍ ⥤ ZhuBraceMod ℍ where
  obj M := ⟨M.X, M.toBraceMod.mod₁, M.toBraceMod.mod₂,
    M.toBraceMod.isZhuCompat_iff_isInCocommClass.mpr M.inCocommClass⟩
  map f := ⟨f.hom.hom, f.hom.isModHom₁, f.hom.isModHom₂⟩
@[simp] lemma zhuBraceModToBraceModCC_map_hom {M N : ZhuBraceMod ℍ} (f : M ⟶ N) :
    ((zhuBraceModToBraceModCC ℍ).map f).hom.hom = f.hom := rfl
@[simp] lemma braceModCCToZhuBraceMod_map_hom {M N : BraceModCC ℍ} (f : M ⟶ N) :
    ((braceModCCToZhuBraceMod ℍ).map f).hom = f.hom.hom := rfl

/-- Left inverse identity for `zhuBraceModToBraceModCC` and `braceModCCToZhuBraceMod`. -/
theorem zhuBraceModToBraceModCC_comp_braceModCCToZhuBraceMod :
    zhuBraceModToBraceModCC ℍ ⋙ braceModCCToZhuBraceMod ℍ = 𝟭 (ZhuBraceMod ℍ) :=
  CategoryTheory.Functor.ext (fun _ ↦ ZhuBraceMod.ext rfl HEq.rfl HEq.rfl) fun _ _ _ ↦
    ZhuBraceMod.hom_ext <| by
      simp only [Functor.comp_obj, Functor.comp_map, braceModCCToZhuBraceMod_map_hom,
        zhuBraceModToBraceModCC_map_hom, Functor.id_obj, Functor.id_map, ZhuBraceMod.comp_hom,
        ZhuBraceMod.eqToHom_hom]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Right inverse identity for `braceModCCToZhuBraceMod` and `zhuBraceModToBraceModCC`. -/
theorem braceModCCToZhuBraceMod_comp_zhuBraceModToBraceModCC :
    braceModCCToZhuBraceMod ℍ ⋙ zhuBraceModToBraceModCC ℍ = 𝟭 (BraceModCC ℍ) :=
  CategoryTheory.Functor.ext (fun _ ↦ BraceModCC.ext (BraceMod.ext rfl HEq.rfl HEq.rfl))
    fun _ _ _ ↦ BraceModCC.hom_ext <| by
      simp only [Functor.comp_obj, BraceModCC.toBraceMod_X, Functor.comp_map,
        zhuBraceModToBraceModCC_map_hom, braceModCCToZhuBraceMod_map_hom, Functor.id_obj,
        Functor.id_map, BraceModCC.comp_hom, BraceModCC.eqToHom_hom, BraceMod.comp_hom,
        BraceMod.eqToHom_hom]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Cor. 4.3: `Cat.of (ZhuBraceMod ℍ) ≅ Cat.of (BraceModCC ℍ)`. -/
@[expose] def zhuBraceModIsoBraceModCC : Cat.of (ZhuBraceMod ℍ) ≅ Cat.of (BraceModCC ℍ) where
  hom := (zhuBraceModToBraceModCC ℍ).toCatHom
  inv := (braceModCCToZhuBraceMod ℍ).toCatHom
  hom_inv_id := by ext1; exact zhuBraceModToBraceModCC_comp_braceModCCToZhuBraceMod ℍ
  inv_hom_id := by ext1; exact braceModCCToZhuBraceMod_comp_zhuBraceModToBraceModCC ℍ
/-- Corollary 4.3: equivalence `ZhuBraceMod ℍ ≌ BraceModCC ℍ`. -/
@[expose] def zhuBraceModEquivBraceModCC : ZhuBraceMod ℍ ≌ BraceModCC ℍ :=
  Cat.equivOfIso (zhuBraceModIsoBraceModCC ℍ)

/-- Cor. 4.4: `BraceMod.regular ℍ` is Zhu iff `IsInCocommClass ℍ.gamma`. -/
theorem regular_isZhuCompat_iff :
    IsZhuCompat ℍ ℍ.X (BraceMod.regular ℍ).smul₁ (BraceMod.regular ℍ).smul₂ ↔
      IsInCocommClass ℍ.gamma := by
  have h := (BraceMod.regular ℍ).isZhuCompat_iff_isInCocommClass
  rwa [BraceMod.regular_gamma] at h
/-- Cor. 4.4: `(ℍ.X, ℍ.mul₁, ℍ.mul₂)` is Zhu iff `IsInCocommClass ℍ.gamma`. -/
theorem regular_isZhuCompat_mul_iff :
    IsZhuCompat ℍ ℍ.X ℍ.mul₁ ℍ.mul₂ ↔ IsInCocommClass ℍ.gamma := regular_isZhuCompat_iff ℍ
/-- Corollary 4.4 (`\label{firstH}`, categorical form): `BraceMod.regular ℍ` lies in
`ZhuBraceMod ℍ` iff `ℍ.gamma` belongs to the cocommutativity class of `H₂`. -/
theorem exists_zhuBraceMod_regular_iff :
    (∃ Z : ZhuBraceMod ℍ, (ZhuBraceMod.inclToBraceMod ℍ).obj Z = BraceMod.regular ℍ) ↔
      IsInCocommClass ℍ.gamma := by
  have h := (BraceMod.regular ℍ).exists_zhuBraceMod_iff_isInCocommClass
  rwa [BraceMod.regular_gamma] at h
end Corollaries

section CocommCollapse
/-- When `[IsCommComonObj ℍ.X]`, every `M : BraceMod ℍ` belongs to `ZhuBraceMod ℍ` (Cor. 4.5). -/
@[expose] def BraceMod.toZhuBraceMod {ℍ : HopfBrace C} (M : BraceMod ℍ) [IsCommComonObj ℍ.X] :
    ZhuBraceMod ℍ := (braceModCCToZhuBraceMod ℍ).obj M.toBraceModCC
variable (ℍ : CocommHopfBrace C)
/-- Reverse inclusion `BraceMod ℍ.toHopfBrace ⥤ ZhuBraceMod ℍ.toHopfBrace` (Cor. 4.5). -/
@[expose] def braceModToZhuBraceMod : BraceMod ℍ.toHopfBrace ⥤ ZhuBraceMod ℍ.toHopfBrace :=
  braceModToBraceModCC ℍ ⋙ braceModCCToZhuBraceMod ℍ.toHopfBrace
@[simp] lemma braceModToZhuBraceMod_map_hom {M N : BraceMod ℍ.toHopfBrace} (f : M ⟶ N) :
    ((braceModToZhuBraceMod ℍ).map f).hom = f.hom := rfl

/-- Left inverse identity for `ZhuBraceMod.inclToBraceMod` and `braceModToZhuBraceMod`. -/
theorem zhuBraceMod_incl_comp_braceModToZhuBraceMod :
    ZhuBraceMod.inclToBraceMod ℍ.toHopfBrace ⋙ braceModToZhuBraceMod ℍ =
      𝟭 (ZhuBraceMod ℍ.toHopfBrace) :=
  CategoryTheory.Functor.ext (fun _ ↦ ZhuBraceMod.ext rfl HEq.rfl HEq.rfl) fun _ _ _ ↦
    ZhuBraceMod.hom_ext <| by
      simp only [Functor.comp_obj, Functor.comp_map, braceModToZhuBraceMod_map_hom,
        ZhuBraceMod.inclToBraceMod_map_hom, Functor.id_obj, Functor.id_map, ZhuBraceMod.comp_hom,
        ZhuBraceMod.eqToHom_hom]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Right inverse identity for `braceModToZhuBraceMod` and `ZhuBraceMod.inclToBraceMod`. -/
theorem braceModToZhuBraceMod_comp_incl :
    braceModToZhuBraceMod ℍ ⋙ ZhuBraceMod.inclToBraceMod ℍ.toHopfBrace =
      𝟭 (BraceMod ℍ.toHopfBrace) :=
  CategoryTheory.Functor.ext (fun _ ↦ BraceMod.ext rfl HEq.rfl HEq.rfl) fun _ _ _ ↦
    BraceMod.hom_ext <| by
      simp only [Functor.comp_obj, Functor.comp_map, ZhuBraceMod.inclToBraceMod_map_hom,
        braceModToZhuBraceMod_map_hom, Functor.id_obj, Functor.id_map, BraceMod.comp_hom,
        BraceMod.eqToHom_hom]
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Corollary 4.5: strict isomorphism
`Cat.of (ZhuBraceMod ℍ.toHopfBrace) ≅ Cat.of (BraceMod ℍ.toHopfBrace)` for cocommutative `ℍ`. -/
@[expose] def zhuBraceModIsoBraceMod :
    Cat.of (ZhuBraceMod ℍ.toHopfBrace) ≅ Cat.of (BraceMod ℍ.toHopfBrace) where
  hom := (ZhuBraceMod.inclToBraceMod ℍ.toHopfBrace).toCatHom
  inv := (braceModToZhuBraceMod ℍ).toCatHom
  hom_inv_id := by ext1; exact zhuBraceMod_incl_comp_braceModToZhuBraceMod ℍ
  inv_hom_id := by ext1; exact braceModToZhuBraceMod_comp_incl ℍ
/-- Corollary 4.5: equivalence
`ZhuBraceMod ℍ.toHopfBrace ≌ BraceMod ℍ.toHopfBrace` for cocommutative Hopf braces. -/
@[expose] def zhuBraceModEquivBraceMod : ZhuBraceMod ℍ.toHopfBrace ≌ BraceMod ℍ.toHopfBrace :=
  Cat.equivOfIso (zhuBraceModIsoBraceMod ℍ)
end CocommCollapse
end MainTheorems

/-! ### 4. Non-Vacuity and Strict Separation on Sweedler's Hopf Brace -/

section SeparationAndExamples
/-- Unit left `ℍ`-module `BraceMod.tensorUnit ℍ` in `ZhuBraceMod ℍ` (nonemptiness). -/
@[expose] def ZhuBraceMod.tensorUnit {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] (ℍ : HopfBrace C) : ZhuBraceMod ℍ :=
  (braceModCCToZhuBraceMod ℍ).obj (BraceModCC.tensorUnit ℍ)
/-- Every left `H`-module `M` over `HopfBrace.trivial H` defines a left `{\sf Z}`-module. -/
@[expose] def ZhuBraceMod.ofTrivial {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] (H : C) [HopfObj H] (M : Mod C H) : ZhuBraceMod (HopfBrace.trivial H) :=
  (braceModCCToZhuBraceMod (HopfBrace.trivial H)).obj (BraceModCC.ofTrivial H M)
/-- Regular module `(H₄(ℚ), μ₁, μ₂)` over `sweedlerHopfBrace ℚ` fails `\eqref{realZhu}`. -/
theorem sweedler_regular_not_zhu :
    ¬ IsZhuCompat (sweedlerHopfBrace ℚ) (sweedlerHopfBrace ℚ).X
      (sweedlerHopfBrace ℚ).mul₁ (sweedlerHopfBrace ℚ).mul₂ :=
  (regular_isZhuCompat_mul_iff (sweedlerHopfBrace ℚ)).not.mpr
    sweedlerHopfBrace_gamma_not_isInCocommClass
/-- Regular module `(H₄(ℚ), μ₁, μ₂)` over `sweedlerHopfBrace ℚ` fails `\eqref{condModZhu}`. -/
theorem sweedler_regular_not_zhuCond :
    ¬ IsZhuCond (sweedlerHopfBrace ℚ) (sweedlerHopfBrace ℚ).X
      (sweedlerHopfBrace ℚ).mul₁ (sweedlerHopfBrace ℚ).mul₂ := by
  have h := (BraceMod.regular (sweedlerHopfBrace ℚ)).isZhuCond_iff_isInCocommClass
  rw [BraceMod.regular_gamma] at h; exact h.not.mpr sweedlerHopfBrace_gamma_not_isInCocommClass
/-- Strict inclusion `{}_{\mathbb{H}}\mathsf{Mod}^{\mathsf{Z}} \subsetneq`
`{}_{\mathbb{H}}\mathsf{Mod}` via `BraceMod.regular (sweedlerHopfBrace ℚ)`. -/
theorem sweedler_braceMod_strictly_larger_than_zhu :
    ∃ M : BraceMod (sweedlerHopfBrace ℚ), ¬ ∃ Z : ZhuBraceMod (sweedlerHopfBrace ℚ),
      (ZhuBraceMod.inclToBraceMod (sweedlerHopfBrace ℚ)).obj Z = M :=
  ⟨BraceMod.regular (sweedlerHopfBrace ℚ),
    (exists_zhuBraceMod_regular_iff (sweedlerHopfBrace ℚ)).not.mpr
      sweedlerHopfBrace_gamma_not_isInCocommClass⟩
/-- Strict inclusion `{}_{\mathbb{H}}\mathsf{Mod}^{\mathsf{cc}} \subsetneq`
`{}_{\mathbb{H}}\mathsf{Mod}` via `BraceMod.regular (sweedlerHopfBrace ℚ)`. -/
theorem sweedler_braceMod_strictly_larger_than_braceModCC :
    ∃ M : BraceMod (sweedlerHopfBrace ℚ), ¬ ∃ N : BraceModCC (sweedlerHopfBrace ℚ),
      (BraceModCC.incl (sweedlerHopfBrace ℚ)).obj N = M :=
  ⟨BraceMod.regular (sweedlerHopfBrace ℚ), fun ⟨N, hN⟩ ↦
    sweedlerHopfBrace_gamma_not_isInCocommClass <| by
      have hcc := N.inCocommClass; rwa [← BraceModCC.incl_obj, hN, BraceMod.regular_gamma] at hcc⟩
end SeparationAndExamples

/-! ### 5. Transported Monoidal Structure on `ZhuBraceMod ℍ` (`[SymmetricCategory C]`) -/

section MonoidalTransport
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
namespace ZhuBraceMod

/-- Tensor product of two left `{\sf Z}`-modules transported from `BraceModCC ℍ`. -/
@[expose] def tensorObj {ℍ : HopfBrace C} (M N : ZhuBraceMod ℍ) : ZhuBraceMod ℍ :=
  (braceModCCToZhuBraceMod ℍ).obj
    ((zhuBraceModToBraceModCC ℍ).obj M ⊗ (zhuBraceModToBraceModCC ℍ).obj N)

/-- Monoidal category structure data on `ZhuBraceMod ℍ` transported from `BraceModCC ℍ`. -/
@[instance_reducible] instance instMonoidalCategoryStruct (ℍ : HopfBrace C) :
    MonoidalCategoryStruct (ZhuBraceMod ℍ) where
  tensorObj M N := tensorObj M N
  whiskerLeft M {N₁ N₂} g := let A := (zhuBraceModToBraceModCC ℍ).obj M
    ⟨M.X ◁ g.hom, (A ◁ (zhuBraceModToBraceModCC ℍ).map g).hom.isModHom₁,
      (A ◁ (zhuBraceModToBraceModCC ℍ).map g).hom.isModHom₂⟩
  whiskerRight {M₁ M₂} f N := let B := (zhuBraceModToBraceModCC ℍ).obj N
    ⟨f.hom ▷ N.X, ((zhuBraceModToBraceModCC ℍ).map f ▷ B).hom.isModHom₁,
      ((zhuBraceModToBraceModCC ℍ).map f ▷ B).hom.isModHom₂⟩
  tensorHom {M₁ N₁ M₂ N₂} f g := ⟨f.hom ⊗ₘ g.hom,
    ((zhuBraceModToBraceModCC ℍ).map f ⊗ₘ (zhuBraceModToBraceModCC ℍ).map g).hom.isModHom₁,
    ((zhuBraceModToBraceModCC ℍ).map f ⊗ₘ (zhuBraceModToBraceModCC ℍ).map g).hom.isModHom₂⟩
  tensorUnit := tensorUnit ℍ
  associator M N P := let F := zhuBraceModToBraceModCC ℍ; mkIso (α_ M.X N.X P.X)
    (by have h := BraceModCC.smul₁_hom (α_ (F.obj M) (F.obj N) (F.obj P)).hom
        rwa [BraceModCC.associator_hom_hom] at h)
    (by have h := BraceModCC.smul₂_hom (α_ (F.obj M) (F.obj N) (F.obj P)).hom
        rwa [BraceModCC.associator_hom_hom] at h)
  leftUnitor M := mkIso (λ_ M.X)
    (by have h := BraceModCC.smul₁_hom (λ_ ((zhuBraceModToBraceModCC ℍ).obj M)).hom
        rwa [BraceModCC.leftUnitor_hom_hom] at h)
    (by have h := BraceModCC.smul₂_hom (λ_ ((zhuBraceModToBraceModCC ℍ).obj M)).hom
        rwa [BraceModCC.leftUnitor_hom_hom] at h)
  rightUnitor M := mkIso (ρ_ M.X)
    (by have h := BraceModCC.smul₁_hom (ρ_ ((zhuBraceModToBraceModCC ℍ).obj M)).hom
        rwa [BraceModCC.rightUnitor_hom_hom] at h)
    (by have h := BraceModCC.smul₂_hom (ρ_ ((zhuBraceModToBraceModCC ℍ).obj M)).hom
        rwa [BraceModCC.rightUnitor_hom_hom] at h)

@[simp] lemma tensorUnit_X {ℍ : HopfBrace C} : (𝟙_ (ZhuBraceMod ℍ)).X = 𝟙_ C := rfl
@[simp] lemma tensorObj_X {ℍ : HopfBrace C} (M N : ZhuBraceMod ℍ) : (M ⊗ N).X = M.X ⊗ N.X := rfl
@[simp] lemma whiskerLeft_hom {ℍ : HopfBrace C} (M : ZhuBraceMod ℍ) {N₁ N₂ : ZhuBraceMod ℍ}
    (g : N₁ ⟶ N₂) : (M ◁ g).hom = M.X ◁ g.hom := rfl
@[simp] lemma whiskerRight_hom {ℍ : HopfBrace C} {M₁ M₂ : ZhuBraceMod ℍ} (f : M₁ ⟶ M₂)
    (N : ZhuBraceMod ℍ) : (f ▷ N).hom = f.hom ▷ N.X := rfl
@[simp] lemma tensorHom_hom {ℍ : HopfBrace C} {M₁ N₁ M₂ N₂ : ZhuBraceMod ℍ} (f : M₁ ⟶ N₁)
    (g : M₂ ⟶ N₂) : (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl
@[simp] lemma associator_hom_hom {ℍ : HopfBrace C} (M N P : ZhuBraceMod ℍ) :
    (α_ M N P).hom.hom = (α_ M.X N.X P.X).hom := mkIso_hom_hom _ _ _
@[simp] lemma leftUnitor_hom_hom {ℍ : HopfBrace C} (M : ZhuBraceMod ℍ) :
    (λ_ M).hom.hom = (λ_ M.X).hom := mkIso_hom_hom _ _ _
@[simp] lemma rightUnitor_hom_hom {ℍ : HopfBrace C} (M : ZhuBraceMod ℍ) :
    (ρ_ M).hom.hom = (ρ_ M.X).hom := mkIso_hom_hom _ _ _

/-- Strict monoidal inducing data for `ZhuBraceMod.forget ℍ : ZhuBraceMod ℍ ⥤ C`. -/
@[expose] def inducingFunctorData (ℍ : HopfBrace C) :
    Monoidal.InducingFunctorData (forget ℍ) :=
  ⟨fun _ _ ↦ Iso.refl _, fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    Iso.refl _, fun _ _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
/-- Monoidal category structure on `ZhuBraceMod ℍ` under `[SymmetricCategory C]`,
induced along `ZhuBraceMod.forget ℍ` (agreeing with `BraceModCC ℍ`). -/
@[instance_reducible] instance instMonoidalCategory (ℍ : HopfBrace C) :
    MonoidalCategory (ZhuBraceMod ℍ) := Monoidal.induced (forget ℍ) (inducingFunctorData ℍ)
/-- `ZhuBraceMod.forget ℍ : ZhuBraceMod ℍ ⥤ C` is strict monoidal. -/
@[instance_reducible] instance instMonoidalForget (ℍ : HopfBrace C) : (forget ℍ).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal (forget ℍ) (inducingFunctorData ℍ)).toMonoidal

end ZhuBraceMod
end MonoidalTransport

end Papers.arxiv_2603_22932
