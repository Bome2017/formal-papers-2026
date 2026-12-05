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

public import Papers.arxiv_2603_22932.BraceModules

/-!
# The Monoidal Category of Left `ℍ`-Modules in the Cocommutativity Class

Formalizes Section 3 (Def. 3.6 & Thm. 3.7, lines 719–815) of `arXiv:2603.22932v1` in a
braided/symmetric monoidal category `C`, under standard Lean axioms:
1. `BraceModCC ℍ` (Def. 3.6): full subcategory of `BraceMod ℍ` with
   `IsInCocommClass M.gamma`, `incl`, `forget`, `forget₁`, `forget₂`, `ofTrivial`, `regular`.
2. Cocommutative collapse (`braceModCCIsoBraceMod`, `braceModCCEquivBraceMod`) for
   `CocommHopfBrace C`.
3. Theorem 3.7: under `[SymmetricCategory C]`,
   `BraceModCC.instMonoidalCategory` induced via `forget ℍ` (`instMonoidalForget`).

Source: `Modules_over_Hopf_braces.tex` (`arXiv:2603.22932v1`).
Errata: None.
-/

public section
universe v u
namespace Papers.arxiv_2603_22932
open CategoryTheory MonoidalCategory MonObj ComonObj HopfObj
open scoped ModObj MonoidalLeftAction

/-! ### 1. Full Subcategory `BraceModCC` (Definition 3.6) and Cocommutative Collapse -/
section BraceModCCDef
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- A left `ℍ`-module whose induced action `Γ_M` belongs to the cocommutativity class
`\eqref{ccclassGammaM}` (Def. 3.6, `{}_{\mathbb{H}}\mathsf{Mod}^{\mathsf{cc}}`). -/
structure BraceModCC (ℍ : HopfBrace C) where
  /-- The underlying left `ℍ`-module in `BraceMod ℍ`. -/
  toBraceMod : BraceMod ℍ
  /-- Membership of `toBraceMod.gamma` in the cocommutativity class `\eqref{ccclassGammaM}`. -/
  inCocommClass : IsInCocommClass toBraceMod.gamma

namespace BraceModCC
variable {ℍ : HopfBrace C}

/-- The underlying object in `C` of `M : BraceModCC ℍ`. -/
@[expose] def X (M : BraceModCC ℍ) : C := M.toBraceMod.X
lemma X_def (M : BraceModCC ℍ) : M.X = M.toBraceMod.X := rfl
@[simp] lemma toBraceMod_X (M : BraceModCC ℍ) : M.toBraceMod.X = M.X := rfl
@[simp] lemma mk_X (M : BraceMod ℍ) (h : IsInCocommClass M.gamma) : (mk M h).X = M.X := rfl
/-- The left `H₁`-action morphism `ℍ.X ⊗ M.X ⟶ M.X` of `M : BraceModCC ℍ`. -/
@[expose] def smul₁ (M : BraceModCC ℍ) : ℍ.X ⊗ M.X ⟶ M.X := M.toBraceMod.smul₁
/-- The left `H₂`-action morphism `ℍ.X ⊗ M.X ⟶ M.X` of `M : BraceModCC ℍ`. -/
@[expose] def smul₂ (M : BraceModCC ℍ) : ℍ.X ⊗ M.X ⟶ M.X := M.toBraceMod.smul₂
/-- The induced action `Γ_M : ℍ.X ⊗ M.X ⟶ M.X` of `M : BraceModCC ℍ`. -/
@[expose] def gamma (M : BraceModCC ℍ) : ℍ.X ⊗ M.X ⟶ M.X := M.toBraceMod.gamma
lemma smul₁_def (M : BraceModCC ℍ) : M.smul₁ = M.toBraceMod.smul₁ := rfl
lemma smul₂_def (M : BraceModCC ℍ) : M.smul₂ = M.toBraceMod.smul₂ := rfl
lemma gamma_def (M : BraceModCC ℍ) : M.gamma = M.toBraceMod.gamma := rfl
@[simp] lemma toBraceMod_smul₁ (M : BraceModCC ℍ) : M.toBraceMod.smul₁ = M.smul₁ := rfl
@[simp] lemma toBraceMod_smul₂ (M : BraceModCC ℍ) : M.toBraceMod.smul₂ = M.smul₂ := rfl
@[simp] lemma toBraceMod_gamma (M : BraceModCC ℍ) : M.toBraceMod.gamma = M.gamma := rfl
@[simp] lemma mk_smul₁ (M : BraceMod ℍ) (h) : (mk M h).smul₁ = M.smul₁ := rfl
@[simp] lemma mk_smul₂ (M : BraceMod ℍ) (h) : (mk M h).smul₂ = M.smul₂ := rfl
@[simp] lemma mk_gamma (M : BraceMod ℍ) (h) : (mk M h).gamma = M.gamma := rfl

/-- Typeclass witness that `M.gamma` lies in the cocommutativity class of `ℍ.X`. -/
instance instIsInCocommClassGamma (M : BraceModCC ℍ) : IsInCocommClass M.gamma := M.inCocommClass
/-- Defining cocommutativity-class equation `\eqref{ccclassGammaM}` for `M : BraceModCC ℍ`. -/
@[reassoc] theorem cocomm_gamma (M : BraceModCC ℍ) :
    (Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X M.X).hom) ≫
        (α_ ℍ.X M.X ℍ.X).inv ≫ (M.gamma ▷ ℍ.X) =
      ((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X M.X).hom) ≫
        (α_ ℍ.X M.X ℍ.X).inv ≫ (M.gamma ▷ ℍ.X) := IsInCocommClass.cocomm_smul
@[reassoc (attr := simp)] lemma one₁_smul₁ (M : BraceModCC ℍ) :
    (ℍ.one₁ ▷ M.X) ≫ M.smul₁ = (λ_ M.X).hom := M.toBraceMod.one₁_smul₁
@[reassoc (attr := simp)] lemma mul₁_smul₁ (M : BraceModCC ℍ) :
    (ℍ.mul₁ ▷ M.X) ≫ M.smul₁ = (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₁) ≫ M.smul₁ :=
  M.toBraceMod.mul₁_smul₁
@[reassoc] lemma mul₁_smul₁_flip (M : BraceModCC ℍ) :
    (ℍ.X ◁ M.smul₁) ≫ M.smul₁ = (α_ ℍ.X ℍ.X M.X).inv ≫ (ℍ.mul₁ ▷ M.X) ≫ M.smul₁ :=
  M.toBraceMod.mul₁_smul₁_flip
@[reassoc (attr := simp)] lemma one₂_smul₂ (M : BraceModCC ℍ) :
    (ℍ.one₂ ▷ M.X) ≫ M.smul₂ = (λ_ M.X).hom := M.toBraceMod.one₂_smul₂
@[reassoc (attr := simp)] lemma mul₂_smul₂ (M : BraceModCC ℍ) :
    (ℍ.mul₂ ▷ M.X) ≫ M.smul₂ = (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₂) ≫ M.smul₂ :=
  M.toBraceMod.mul₂_smul₂
@[reassoc] lemma mul₂_smul₂_flip (M : BraceModCC ℍ) :
    (ℍ.X ◁ M.smul₂) ≫ M.smul₂ = (α_ ℍ.X ℍ.X M.X).inv ≫ (ℍ.mul₂ ▷ M.X) ≫ M.smul₂ :=
  M.toBraceMod.mul₂_smul₂_flip
@[reassoc (attr := simp)] lemma one₂_gamma (M : BraceModCC ℍ) :
    (ℍ.one₂ ▷ M.X) ≫ M.gamma = (λ_ M.X).hom := M.toBraceMod.one₂_gamma
@[reassoc (attr := simp)] lemma mul₂_gamma (M : BraceModCC ℍ) :
    (ℍ.mul₂ ▷ M.X) ≫ M.gamma = (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.gamma) ≫ M.gamma :=
  M.toBraceMod.mul₂_gamma
/-- Compatibility `\eqref{compatmodH}` for `M : BraceModCC ℍ`. -/
@[reassoc] theorem compat_eq (M : BraceModCC ℍ) : (ℍ.X ◁ M.smul₁) ≫ M.smul₂ =
    (Δ[ℍ.X] ▷ (ℍ.X ⊗ M.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M.X ≫ (ℍ.mul₂ ⊗ₘ M.gamma) ≫ M.smul₁ :=
  M.toBraceMod.compat_eq
/-- Compatibility `\eqref{compatmodHprime}` for `M : BraceModCC ℍ`. -/
@[reassoc] theorem compat_eq_gammaPrime (M : BraceModCC ℍ) : (ℍ.X ◁ M.smul₁) ≫ M.smul₂ =
    (Δ[ℍ.X] ▷ (ℍ.X ⊗ M.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M.X ≫ (ℍ.gammaPrime ⊗ₘ M.smul₂) ≫ M.smul₁ :=
  M.toBraceMod.compat_eq_gammaPrime
/-- Express `M.smul₂` in terms of `M.gamma` and `M.smul₁` (`\eqref{varphi2expression}`). -/
theorem smul₂_eq_smul₁_gamma (M : BraceModCC ℍ) :
    M.smul₂ = (Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.gamma) ≫ M.smul₁ :=
  M.toBraceMod.smul₂_eq_smul₁_gamma
/-- Identity `\eqref{GMH1}` for `M : BraceModCC ℍ`. -/
@[reassoc] theorem gamma_smul₁ (M : BraceModCC ℍ) : (ℍ.X ◁ M.smul₁) ≫ M.gamma =
    (Δ[ℍ.X] ▷ (ℍ.X ⊗ M.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X M.X ≫ (ℍ.gamma ⊗ₘ M.gamma) ≫ M.smul₁ :=
  M.toBraceMod.gamma_smul₁

/-- Extensionality for `BraceModCC ℍ` via equality of underlying `BraceMod ℍ` objects. -/
theorem ext {M N : BraceModCC ℍ} (h : M.toBraceMod = N.toBraceMod) : M = N := by
  cases M; cases N; cases h; rfl
/-- Extensionality for `BraceModCC ℍ` via equality of `H₁`- and `H₂`-action morphisms. -/
theorem ext_smul {M N : BraceModCC ℍ} (hX : M.X = N.X)
    (h₁ : M.smul₁ ≫ eqToHom hX = (ℍ.X ◁ eqToHom hX) ≫ N.smul₁)
    (h₂ : M.smul₂ ≫ eqToHom hX = (ℍ.X ◁ eqToHom hX) ≫ N.smul₂) : M = N :=
  ext (BraceMod.ext_smul hX h₁ h₂)

/-- Full subcategory structure on `BraceModCC ℍ` induced from `BraceMod ℍ`. -/
@[instance_reducible] instance instCategory (ℍ : HopfBrace C) : Category (BraceModCC ℍ) :=
  inferInstanceAs <| Category (InducedCategory (BraceMod ℍ) BraceModCC.toBraceMod)
/-- Construct a morphism in `BraceModCC ℍ` from a morphism in `C` and `H₁`/`H₂`-linearity. -/
@[expose] def homMk {M N : BraceModCC ℍ} (f : M.X ⟶ N.X)
    (h₁ : M.smul₁ ≫ f = (ℍ.X ◁ f) ≫ N.smul₁ := by cat_disch)
    (h₂ : M.smul₂ ≫ f = (ℍ.X ◁ f) ≫ N.smul₂ := by cat_disch) : M ⟶ N :=
  InducedCategory.homMk (D := BraceMod ℍ) (F := BraceModCC.toBraceMod) (BraceMod.Hom.mk' f h₁ h₂)
@[simp] lemma homMk_hom {M N : BraceModCC ℍ} (f : M.X ⟶ N.X) (h₁ h₂) :
    (homMk f h₁ h₂).hom = BraceMod.Hom.mk' f h₁ h₂ := rfl
lemma homMk_hom_hom {M N : BraceModCC ℍ} (f : M.X ⟶ N.X) (h₁ h₂) :
    (homMk f h₁ h₂).hom.hom = f := by rw [homMk_hom]; exact BraceMod.Hom.mk'_hom f h₁ h₂
/-- Extensionality for morphisms in `BraceModCC ℍ`. -/
@[ext] theorem hom_ext {M N : BraceModCC ℍ} {f g : M ⟶ N} (h : f.hom.hom = g.hom.hom) :
    f = g := InducedCategory.hom_ext (BraceMod.hom_ext h)
@[simp] lemma id_hom (M : BraceModCC ℍ) : (𝟙 M : M ⟶ M).hom = 𝟙 M.toBraceMod := rfl
lemma id_hom_hom (M : BraceModCC ℍ) : (𝟙 M : M ⟶ M).hom.hom = 𝟙 M.X := rfl
@[reassoc, simp] lemma comp_hom {M N K : BraceModCC ℍ} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl
@[reassoc] lemma comp_hom_hom {M N K : BraceModCC ℍ} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom.hom = f.hom.hom ≫ g.hom.hom := rfl
@[simp] lemma eqToHom_hom {M N : BraceModCC ℍ} (h : M = N) :
    (eqToHom h).hom = eqToHom (congrArg BraceModCC.toBraceMod h) := by subst h; rfl
lemma eqToHom_hom_hom {M N : BraceModCC ℍ} (h : M = N) :
    (eqToHom h).hom.hom = eqToHom (congrArg BraceModCC.X h) := by subst h; rfl
@[reassoc (attr := simp)] lemma smul₁_hom {M N : BraceModCC ℍ} (f : M ⟶ N) :
    M.smul₁ ≫ f.hom.hom = (ℍ.X ◁ f.hom.hom) ≫ N.smul₁ := BraceMod.smul₁_hom f.hom
@[reassoc (attr := simp)] lemma smul₂_hom {M N : BraceModCC ℍ} (f : M ⟶ N) :
    M.smul₂ ≫ f.hom.hom = (ℍ.X ◁ f.hom.hom) ≫ N.smul₂ := BraceMod.smul₂_hom f.hom
/-- Every morphism in `BraceModCC ℍ` intertwines the induced actions `gamma`. -/
@[reassoc (attr := simp)] theorem gamma_hom {M N : BraceModCC ℍ} (f : M ⟶ N) :
    M.gamma ≫ f.hom.hom = (ℍ.X ◁ f.hom.hom) ≫ N.gamma := BraceMod.Hom.gamma_hom f.hom

/-- Construct an isomorphism in `BraceModCC ℍ` from `e : M.X ≅ N.X` and forward linearity. -/
@[expose] def mkIso {M N : BraceModCC ℍ} (e : M.X ≅ N.X)
    (h₁ : M.smul₁ ≫ e.hom = (ℍ.X ◁ e.hom) ≫ N.smul₁ := by cat_disch)
    (h₂ : M.smul₂ ≫ e.hom = (ℍ.X ◁ e.hom) ≫ N.smul₂ := by cat_disch) : M ≅ N :=
  InducedCategory.isoMk (D := BraceMod ℍ) (F := BraceModCC.toBraceMod) (BraceMod.mkIso e h₁ h₂)
@[simp] lemma mkIso_hom_hom {M N : BraceModCC ℍ} (e : M.X ≅ N.X) (h₁ h₂) :
    (mkIso e h₁ h₂).hom.hom.hom = e.hom := BraceMod.mkIso_hom_hom e h₁ h₂
@[simp] lemma mkIso_inv_hom {M N : BraceModCC ℍ} (e : M.X ≅ N.X) (h₁ h₂) :
    (mkIso e h₁ h₂).inv.hom.hom = e.inv := BraceMod.mkIso_inv_hom e h₁ h₂

/-- Canonical full and faithful inclusion functor `BraceModCC ℍ ⥤ BraceMod ℍ`. -/
@[expose] def incl (ℍ : HopfBrace C) : BraceModCC ℍ ⥤ BraceMod ℍ := inducedFunctor toBraceMod
@[simp] lemma incl_obj (M : BraceModCC ℍ) : (incl ℍ).obj M = M.toBraceMod := rfl
@[simp] lemma incl_map {M N : BraceModCC ℍ} (f : M ⟶ N) : (incl ℍ).map f = f.hom := rfl
lemma incl_map_hom {M N : BraceModCC ℍ} (f : M ⟶ N) : ((incl ℍ).map f).hom = f.hom.hom := rfl
/-- Bundled full-and-faithful witness for `BraceModCC.incl ℍ`. -/
def fullyFaithfulIncl (ℍ : HopfBrace C) : (incl ℍ).FullyFaithful :=
  fullyFaithfulInducedFunctor BraceModCC.toBraceMod
instance instFullIncl (ℍ : HopfBrace C) : (incl ℍ).Full := (fullyFaithfulIncl ℍ).full
instance instFaithfulIncl (ℍ : HopfBrace C) : (incl ℍ).Faithful := (fullyFaithfulIncl ℍ).faithful

/-- Faithful conservative forgetful functor `BraceModCC ℍ ⥤ C`. -/
@[expose] def forget (ℍ : HopfBrace C) : BraceModCC ℍ ⥤ C := incl ℍ ⋙ BraceMod.forget ℍ
@[simp] lemma forget_obj (M : BraceModCC ℍ) : (forget ℍ).obj M = M.X := rfl
@[simp] lemma forget_map {M N : BraceModCC ℍ} (f : M ⟶ N) : (forget ℍ).map f = f.hom.hom := rfl
instance instFaithfulForget (ℍ : HopfBrace C) : (forget ℍ).Faithful := ⟨fun h ↦ hom_ext h⟩
instance instReflectsIsomorphismsForget (ℍ : HopfBrace C) : (forget ℍ).ReflectsIsomorphisms :=
  inferInstanceAs <| (incl ℍ ⋙ BraceMod.forget ℍ).ReflectsIsomorphisms

/-- Forgetful functor `BraceModCC ℍ ⥤ ℍ.Mod₁`. -/
@[expose] def forget₁ (ℍ : HopfBrace C) : BraceModCC ℍ ⥤ ℍ.Mod₁ := incl ℍ ⋙ BraceMod.forget₁ ℍ
@[simp] lemma forget₁_obj_X (M : BraceModCC ℍ) :
    @Mod.X C _ _ C _ _ ℍ.X ℍ.mon₁ ((forget₁ ℍ).obj M) = M.X := rfl
@[simp] lemma forget₁_map_hom {M N : BraceModCC ℍ} (f : M ⟶ N) :
    @Mod.Hom.hom C _ _ C _ _ ℍ.X ℍ.mon₁ _ _ ((forget₁ ℍ).map f) = f.hom.hom := rfl
instance instFaithfulForget₁ (ℍ : HopfBrace C) : (forget₁ ℍ).Faithful where
  map_injective h := let _ := ℍ.mon₁; hom_ext (congrArg Mod.Hom.hom h)
/-- Forgetful functor `BraceModCC ℍ ⥤ ℍ.Mod₂`. -/
@[expose] def forget₂ (ℍ : HopfBrace C) : BraceModCC ℍ ⥤ ℍ.Mod₂ := incl ℍ ⋙ BraceMod.forget₂ ℍ
@[simp] lemma forget₂_obj_X (M : BraceModCC ℍ) :
    @Mod.X C _ _ C _ _ ℍ.X ℍ.mon₂ ((forget₂ ℍ).obj M) = M.X := rfl
@[simp] lemma forget₂_map_hom {M N : BraceModCC ℍ} (f : M ⟶ N) :
    @Mod.Hom.hom C _ _ C _ _ ℍ.X ℍ.mon₂ _ _ ((forget₂ ℍ).map f) = f.hom.hom := rfl
instance instFaithfulForget₂ (ℍ : HopfBrace C) : (forget₂ ℍ).Faithful where
  map_injective h := let _ := ℍ.mon₂; hom_ext (congrArg Mod.Hom.hom h)

private lemma isInCocommClass_trivial_braided (H M : C) [ComonObj H] :
    IsInCocommClass ((ε[H] ▷ M) ≫ (λ_ M).hom) := by
  rw [isInCocommClass_iff]
  have hmid : (α_ H H M).hom ≫ (H ◁ (β_ H M).hom) ≫ (α_ H M H).inv ≫ ((ε[H] ▷ M) ▷ H) =
      ((ε[H] ▷ H) ▷ M) ≫ (α_ (𝟙_ C) H M).hom ≫ (𝟙_ C ◁ (β_ H M).hom) ≫
        (α_ (𝟙_ C) M H).inv := by
    symm; rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left]
  rw [comp_whiskerRight, comp_whiskerRight]; simp only [Category.assoc]
  rw [reassoc_of% hmid, ← comp_whiskerRight_assoc, ComonObj.counit_comul,
    ← comp_whiskerRight_assoc (β_ H H).hom, ← BraidedCategory.braiding_naturality_right,
    comp_whiskerRight_assoc, ← comp_whiskerRight_assoc Δ[H], ComonObj.comul_counit,
    ← comp_whiskerRight_assoc, rightUnitor_inv_braiding]

/-- Example 3.4 lies in the cocommutativity class: `BraceMod.ofTrivial H M` defines an object of
`BraceModCC (HopfBrace.trivial H)`. -/
@[expose] def ofTrivial (H : C) [HopfObj H] (M : Mod C H) : BraceModCC (HopfBrace.trivial H) where
  toBraceMod := BraceMod.ofTrivial H M
  inCocommClass := by rw [BraceMod.ofTrivial_gamma]; exact isInCocommClass_trivial_braided H M.X
@[simp] lemma ofTrivial_X (H : C) [HopfObj H] (M : Mod C H) : (ofTrivial H M).X = M.X := rfl
@[simp] lemma ofTrivial_smul₁ (H : C) [HopfObj H] (M : Mod C H) :
    (ofTrivial H M).smul₁ = γ[H, M.X] := rfl
@[simp] lemma ofTrivial_smul₂ (H : C) [HopfObj H] (M : Mod C H) :
    (ofTrivial H M).smul₂ = γ[H, M.X] := rfl
/-- Induced action of `BraceModCC.ofTrivial`. -/
@[simp] theorem ofTrivial_gamma (H : C) [HopfObj H] (M : Mod C H) :
    (ofTrivial H M).gamma = (ε[H] ▷ M.X) ≫ (λ_ M.X).hom := BraceMod.ofTrivial_gamma H M

/-- When `[IsInCocommClass ℍ.gamma]`, the regular left `ℍ`-module `BraceMod.regular ℍ` lies in
`BraceModCC ℍ`. -/
@[expose] def regular (ℍ : HopfBrace C) [h : IsInCocommClass ℍ.gamma] : BraceModCC ℍ where
  toBraceMod := BraceMod.regular ℍ
  inCocommClass := by rwa [BraceMod.regular_gamma]
@[simp] lemma regular_X (ℍ : HopfBrace C) [IsInCocommClass ℍ.gamma] : (regular ℍ).X = ℍ.X := rfl
@[simp] lemma regular_smul₁ (ℍ : HopfBrace C) [IsInCocommClass ℍ.gamma] :
    (regular ℍ).smul₁ = ℍ.mul₁ := rfl
@[simp] lemma regular_smul₂ (ℍ : HopfBrace C) [IsInCocommClass ℍ.gamma] :
    (regular ℍ).smul₂ = ℍ.mul₂ := rfl
/-- Induced action of `BraceModCC.regular`. -/
@[simp] theorem regular_gamma (ℍ : HopfBrace C) [IsInCocommClass ℍ.gamma] :
    (regular ℍ).gamma = ℍ.gamma := BraceMod.regular_gamma ℍ
end BraceModCC

/-- When `ℍ` has a cocommutative underlying comonoid (`[IsCommComonObj ℍ.X]`), every left
`ℍ`-module `M : BraceMod ℍ` belongs to `BraceModCC ℍ` (Def. 3.6). -/
@[expose] def BraceMod.toBraceModCC {ℍ : HopfBrace C} (M : BraceMod ℍ) [IsCommComonObj ℍ.X] :
    BraceModCC ℍ where
  toBraceMod := M
  inCocommClass := isInCocommClass_of_isCommComonObj M.gamma
@[simp] lemma BraceMod.toBraceModCC_toBraceMod {ℍ : HopfBrace C} (M : BraceMod ℍ)
    [IsCommComonObj ℍ.X] : M.toBraceModCC.toBraceMod = M := rfl
@[simp] lemma BraceMod.toBraceModCC_X {ℍ : HopfBrace C} (M : BraceMod ℍ) [IsCommComonObj ℍ.X] :
    M.toBraceModCC.X = M.X := rfl
@[simp] lemma BraceMod.toBraceModCC_smul₁ {ℍ : HopfBrace C} (M : BraceMod ℍ)
    [IsCommComonObj ℍ.X] : M.toBraceModCC.smul₁ = M.smul₁ := rfl
@[simp] lemma BraceMod.toBraceModCC_smul₂ {ℍ : HopfBrace C} (M : BraceMod ℍ)
    [IsCommComonObj ℍ.X] : M.toBraceModCC.smul₂ = M.smul₂ := rfl
@[simp] lemma BraceMod.toBraceModCC_gamma {ℍ : HopfBrace C} (M : BraceMod ℍ)
    [IsCommComonObj ℍ.X] : M.toBraceModCC.gamma = M.gamma := rfl

section CocommCollapse
variable (ℍ : CocommHopfBrace C)
/-- Reverse inclusion functor `BraceMod ℍ.toHopfBrace ⥤ BraceModCC ℍ.toHopfBrace` when `ℍ` is a
cocommutative Hopf brace. -/
@[expose] def braceModToBraceModCC : BraceMod ℍ.toHopfBrace ⥤ BraceModCC ℍ.toHopfBrace where
  obj M := M.toBraceModCC
  map f := InducedCategory.homMk f
@[simp] lemma braceModToBraceModCC_obj (M : BraceMod ℍ.toHopfBrace) :
    (braceModToBraceModCC ℍ).obj M = M.toBraceModCC := rfl
@[simp] lemma braceModToBraceModCC_map_hom {M N : BraceMod ℍ.toHopfBrace} (f : M ⟶ N) :
    ((braceModToBraceModCC ℍ).map f).hom = f := rfl

/-- Left inverse identity for `BraceModCC.incl` and `braceModToBraceModCC`. -/
theorem braceModCC_incl_comp_braceModToBraceModCC :
    BraceModCC.incl ℍ.toHopfBrace ⋙ braceModToBraceModCC ℍ = 𝟭 (BraceModCC ℍ.toHopfBrace) :=
  CategoryTheory.Functor.ext (fun _ ↦ BraceModCC.ext rfl) fun _ _ _ ↦ BraceModCC.hom_ext <| by
    simp only [Functor.comp_obj, Functor.comp_map, BraceModCC.incl_map, Functor.id_obj,
      Functor.id_map, BraceModCC.comp_hom, BraceModCC.eqToHom_hom, BraceMod.comp_hom,
      BraceMod.eqToHom_hom]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

/-- Right inverse identity for `braceModToBraceModCC` and `BraceModCC.incl`. -/
theorem braceModToBraceModCC_comp_incl :
    braceModToBraceModCC ℍ ⋙ BraceModCC.incl ℍ.toHopfBrace = 𝟭 (BraceMod ℍ.toHopfBrace) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ BraceMod.hom_ext <| by
    simp only [Functor.comp_obj, Functor.comp_map, BraceModCC.incl_map,
      braceModToBraceModCC_map_hom, Functor.id_obj, Functor.id_map, BraceMod.comp_hom,
      BraceMod.eqToHom_hom]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Strict isomorphism of categories
`Cat.of (BraceModCC ℍ.toHopfBrace) ≅ Cat.of (BraceMod ℍ.toHopfBrace)` for cocommutative `ℍ`. -/
@[expose] def braceModCCIsoBraceMod :
    Cat.of (BraceModCC ℍ.toHopfBrace) ≅ Cat.of (BraceMod ℍ.toHopfBrace) where
  hom := (BraceModCC.incl ℍ.toHopfBrace).toCatHom
  inv := (braceModToBraceModCC ℍ).toCatHom
  hom_inv_id := by ext1; exact braceModCC_incl_comp_braceModToBraceModCC ℍ
  inv_hom_id := by ext1; exact braceModToBraceModCC_comp_incl ℍ
@[simp] lemma braceModCCIsoBraceMod_hom_toFunctor :
    (braceModCCIsoBraceMod ℍ).hom.toFunctor = BraceModCC.incl ℍ.toHopfBrace := rfl
@[simp] lemma braceModCCIsoBraceMod_inv_toFunctor :
    (braceModCCIsoBraceMod ℍ).inv.toFunctor = braceModToBraceModCC ℍ := rfl

/-- Categorical equivalence `BraceModCC ℍ.toHopfBrace ≌ BraceMod ℍ.toHopfBrace` for cocommutative
Hopf braces (Def. 3.6). -/
@[expose] def braceModCCEquivBraceMod : BraceModCC ℍ.toHopfBrace ≌ BraceMod ℍ.toHopfBrace :=
  Cat.equivOfIso (braceModCCIsoBraceMod ℍ)
@[simp] lemma braceModCCEquivBraceMod_functor :
    (braceModCCEquivBraceMod ℍ).functor = BraceModCC.incl ℍ.toHopfBrace := rfl
@[simp] lemma braceModCCEquivBraceMod_inverse :
    (braceModCCEquivBraceMod ℍ).inverse = braceModToBraceModCC ℍ := rfl
end CocommCollapse
end BraceModCCDef

/-! ### 2. Tensor Unit, Tensor Product, and Monoidal Category Structure (Theorem 3.7) -/
section TensorUnitBraided
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]
namespace BraceMod

private lemma gammaModAction_tensorUnit (ℍ : HopfBrace C) :
    gammaModAction ℍ (𝟙_ C) ((ε[ℍ.X] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom)
        ((ε[ℍ.X] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) = (ε[ℍ.X] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
  rw [gammaModAction_def, tensorHom_def' ℍ.antipode₁]; simp only [Category.assoc]
  have hcoh : (α_ ℍ.X ℍ.X (𝟙_ C)).hom ≫ (ℍ.X ◁ ((ε[ℍ.X] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom)) =
      ((ℍ.X ◁ ε[ℍ.X]) ▷ 𝟙_ C) ≫ ((ρ_ ℍ.X).hom ▷ 𝟙_ C) := by monoidal
  rw [reassoc_of% hcoh, ← comp_whiskerRight_assoc, ComonObj.comul_counit,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ← comp_whiskerRight_assoc, ℍ.antipode₁_counit]

/-- The unit left `ℍ`-module `(𝟙_ C, ε[ℍ.X] ▷ 𝟙_ C ≫ λ, ε[ℍ.X] ▷ 𝟙_ C ≫ λ)` (Thm. 3.7). -/
@[expose] def tensorUnit (ℍ : HopfBrace C) : BraceMod ℍ where
  X := 𝟙_ C; mod₁ := @ModObj.tensorUnit C _ _ _ ℍ.X ℍ.bimon₁
  mod₂ := @ModObj.tensorUnit C _ _ _ ℍ.X ℍ.bimon₂
  compat := by
    rw [isBraceModCompat_iff]; change (ℍ.X ◁ (@ModObj.tensorUnit C _ _ _ ℍ.X ℍ.bimon₁).smul) ≫
      (@ModObj.tensorUnit C _ _ _ ℍ.X ℍ.bimon₂).smul = _
    rw [@ModObj.tensorUnit_smul C _ _ _ ℍ.X ℍ.bimon₁, ℍ.hopf₁_counit,
      @ModObj.tensorUnit_smul C _ _ _ ℍ.X ℍ.bimon₂, ℍ.hopf₂_counit, gammaModAction_tensorUnit,
      tensorHom_def' ℍ.mul₂, Category.assoc, ← comp_whiskerRight_assoc ℍ.mul₂ ε[ℍ.X],
      ℍ.mul₂_counit]
    slice_rhs 3 4 => rw [← tensorHom_def']
    have hsplit : (((ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ ((ε[ℍ.X] ▷ 𝟙_ C) ≫
        (λ_ (𝟙_ C)).hom)) = ((ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ⊗ₘ (ε[ℍ.X] ⊗ₘ 𝟙 (𝟙_ C))) ≫
        ((λ_ (𝟙_ C)).hom ⊗ₘ (λ_ (𝟙_ C)).hom) := by rw [tensorHom_id, tensorHom_comp_tensorHom]
    have hc : (λ_ (𝟙_ C)).inv ▷ (𝟙_ C ⊗ 𝟙_ C) ≫ tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) ≫
        ((λ_ (𝟙_ C)).hom ⊗ₘ (λ_ (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).hom = (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) ≫
          (λ_ (𝟙_ C)).hom := by simp only [tensorμ, braiding_tensorUnit_left]; monoidal
    rw [hsplit, ← Category.assoc (tensorμ ℍ.X ℍ.X ℍ.X (𝟙_ C)), ← tensorμ_natural_assoc,
      tensorHom_def (ε[ℍ.X] ⊗ₘ ε[ℍ.X]) (ε[ℍ.X] ⊗ₘ 𝟙 (𝟙_ C))]; simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, ComonObj.counit_comul_hom, tensorHom_id,
      ← whisker_exchange_assoc, comp_whiskerRight_assoc, hc, whiskerLeft_comp_assoc,
      whisker_exchange_assoc]
@[simp] lemma tensorUnit_X (ℍ : HopfBrace C) : (tensorUnit ℍ).X = 𝟙_ C := rfl
@[simp] lemma tensorUnit_smul₁ (ℍ : HopfBrace C) : (tensorUnit ℍ).smul₁ =
    (ε[ℍ.X] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom :=
  (@ModObj.tensorUnit_smul C _ _ _ ℍ.X ℍ.bimon₁).trans (by rw [ℍ.hopf₁_counit])
@[simp] lemma tensorUnit_smul₂ (ℍ : HopfBrace C) : (tensorUnit ℍ).smul₂ =
    (ε[ℍ.X] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom :=
  (@ModObj.tensorUnit_smul C _ _ _ ℍ.X ℍ.bimon₂).trans (by rw [ℍ.hopf₂_counit])
@[simp] theorem tensorUnit_gamma (ℍ : HopfBrace C) :
    (tensorUnit ℍ).gamma = (ε[ℍ.X] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
  change gammaModAction ℍ (𝟙_ C) (tensorUnit ℍ).smul₁ (tensorUnit ℍ).smul₂ = _
  rw [tensorUnit_smul₁, tensorUnit_smul₂]; exact gammaModAction_tensorUnit ℍ
end BraceMod

/-- The unit object `(𝟙_ C, ε ▷ 𝟙_ C ≫ λ, ε ▷ 𝟙_ C ≫ λ)` in `BraceModCC ℍ` (Thm. 3.7). -/
@[expose] def BraceModCC.tensorUnit (ℍ : HopfBrace C) : BraceModCC ℍ where
  toBraceMod := BraceMod.tensorUnit ℍ
  inCocommClass := by
    rw [BraceMod.tensorUnit_gamma]; exact BraceModCC.isInCocommClass_trivial_braided ℍ.X (𝟙_ C)

namespace BraceMod
private lemma gamma_tensor_braid (H₁ H₂ H₃ H₄ X₁ X₂ : C) :
    (α_ (H₁ ⊗ H₂) (H₃ ⊗ H₄) (X₁ ⊗ X₂)).hom ≫ ((β_ H₁ H₂).hom ⊗ₘ tensorμ H₃ H₄ X₁ X₂) ≫
        tensorμ H₂ H₁ (H₃ ⊗ X₁) (H₄ ⊗ X₂) =
      (((α_ (H₁ ⊗ H₂) H₃ H₄).inv ≫ ((α_ H₁ H₂ H₃).hom ▷ H₄)) ▷ (X₁ ⊗ X₂)) ≫
        tensorμ (H₁ ⊗ (H₂ ⊗ H₃)) H₄ X₁ X₂ ≫ ((((β_ H₁ (H₂ ⊗ H₃)).hom ▷ X₁) ≫
          (α_ (H₂ ⊗ H₃) H₁ X₁).hom ≫ ((H₂ ⊗ H₃) ◁ (β_ H₁ X₁).hom) ≫
          (α_ (H₂ ⊗ H₃) X₁ H₁).inv ≫ ((α_ H₂ H₃ X₁).hom ▷ H₁)) ▷ (H₄ ⊗ X₂)) ≫
        (α_ (H₂ ⊗ (H₃ ⊗ X₁)) H₁ (H₄ ⊗ X₂)).hom := by
  have he1 := whisker_exchange ((β_ H₁ H₂).hom ▷ H₃) ((α_ H₄ X₁ X₂).inv ≫ ((β_ H₄ X₁).hom ▷ X₂))
  simp only [tensorμ, BraidedCategory.braiding_tensor_right_hom, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ ((((β_ H₁ H₂).hom ▷ H₃) ▷ (H₄ ⊗ (X₁ ⊗ X₂))) ≫ (((H₂ ⊗ H₁) ⊗ H₃) ◁
          ((α_ H₄ X₁ X₂).inv ≫ ((β_ H₄ X₁).hom ▷ X₂)))) ⊗≫ ((H₂ ◁ ((β_ H₁ H₃).hom ▷ X₁)) ▷
          (H₄ ⊗ X₂)) ⊗≫ (((H₂ ⊗ H₃) ◁ (β_ H₁ X₁).hom) ▷ (H₄ ⊗ X₂)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((((H₁ ⊗ H₂) ⊗ H₃) ◁ ((α_ H₄ X₁ X₂).inv ≫ ((β_ H₄ X₁).hom ▷ X₂))) ≫
          (((β_ H₁ H₂).hom ▷ H₃) ▷ ((X₁ ⊗ H₄) ⊗ X₂))) ⊗≫ ((H₂ ◁ ((β_ H₁ H₃).hom ▷ X₁)) ▷
          (H₄ ⊗ X₂)) ⊗≫ (((H₂ ⊗ H₃) ◁ (β_ H₁ X₁).hom) ▷ (H₄ ⊗ X₂)) ⊗≫ 𝟙 _ := by rw [he1]
    _ = _ := by monoidal

private lemma gamma_tensor_coh₂ (H X₁ X₂ : C) :
    tensorμ (H ⊗ H) H X₁ X₂ ≫ (((α_ H H X₁).hom ≫ (H ◁ (β_ H X₁).hom) ≫
          (α_ H X₁ H).inv) ▷ (H ⊗ X₂)) ≫ (α_ (H ⊗ X₁) H (H ⊗ X₂)).hom =
      ((α_ H H H).hom ▷ (X₁ ⊗ X₂)) ≫ tensorμ H (H ⊗ H) X₁ X₂ ≫ ((H ⊗ X₁) ◁ (α_ H H X₂).hom) := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom]; monoidal

private lemma gammaModAction_tensorObj {ℍ : HopfBrace C} (M N : BraceMod ℍ)
    [IsInCocommClass M.gamma] :
    gammaModAction ℍ (M.X ⊗ N.X)
        ((Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.smul₁ ⊗ₘ N.smul₁))
        ((Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.smul₂ ⊗ₘ N.smul₂)) =
      (Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.gamma ⊗ₘ N.gamma) := by
  let A : (ℍ.X ⊗ (ℍ.X ⊗ M.X)) ⟶ M.X := (ℍ.antipode₁ ⊗ₘ M.smul₂) ≫ M.smul₁
  let B : (ℍ.X ⊗ (ℍ.X ⊗ N.X)) ⟶ N.X := (ℍ.antipode₁ ⊗ₘ N.smul₂) ≫ N.smul₁
  let T := (Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X
  let C₀ := (α_ M.X ℍ.X (ℍ.X ⊗ N.X)).hom ≫ (M.X ◁ B)
  calc
    _ = ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ▷ (M.X ⊗ N.X)) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)
          (M.X ⊗ N.X)).hom ≫ ((β_ ℍ.X ℍ.X).hom ⊗ₘ tensorμ ℍ.X ℍ.X M.X N.X) ≫
          tensorμ ℍ.X ℍ.X (ℍ.X ⊗ M.X) (ℍ.X ⊗ N.X) ≫ (A ⊗ₘ B) := by
      rw [gammaModAction_def, ← tensorHom_id Δ[ℍ.X] (M.X ⊗ N.X),
        ← Category.assoc (ℍ.antipode₁ ⊗ₘ _), tensorHom_comp_tensorHom, Category.comp_id,
        ℍ.antipode₁_comul, ← Category.assoc Δ[ℍ.X] (β_ ℍ.X ℍ.X).hom,
        ← Category.assoc _ (tensorμ ℍ.X ℍ.X M.X N.X) (M.smul₂ ⊗ₘ N.smul₂),
        ← tensorHom_comp_tensorHom (Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ((Δ[ℍ.X] ⊗ₘ 𝟙 _) ≫
          tensorμ ℍ.X ℍ.X M.X N.X) (ℍ.antipode₁ ⊗ₘ ℍ.antipode₁) _,
        Category.assoc _ ((ℍ.antipode₁ ⊗ₘ ℍ.antipode₁) ⊗ₘ (M.smul₂ ⊗ₘ N.smul₂)),
        tensorμ_natural_assoc, tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom_assoc Δ[ℍ.X]
          (Δ[ℍ.X] ⊗ₘ 𝟙 _) (β_ ℍ.X ℍ.X).hom (tensorμ ℍ.X ℍ.X M.X N.X),
        ← associator_naturality_assoc, tensorHom_id, tensorHom_id, ← comp_whiskerRight_assoc]
    _ = T ≫ ((((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫
          (ℍ.X ◁ (β_ ℍ.X M.X).hom) ≫ (α_ ℍ.X M.X ℍ.X).inv ≫ (M.gamma ▷ ℍ.X)) ▷
            (ℍ.X ⊗ N.X)) ≫ C₀ := by
      slice_lhs 2 4 => rw [gamma_tensor_braid ℍ.X ℍ.X ℍ.X ℍ.X M.X N.X]
      have hco : Δ[ℍ.X] ≫ ((Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) ▷ ℍ.X) = Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫
          (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫ ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ ℍ.X) := by
        rw [ComonObj.comul_assoc]; simp only [comp_whiskerRight]; symm
        rw [tensorHom_def' Δ[ℍ.X] Δ[ℍ.X], Category.assoc, ComonObj.comul_assoc_assoc,
          ← associator_naturality_left_assoc, Iso.hom_inv_id_assoc]
      have hnat := tensorμ_natural_left (Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) (𝟙 ℍ.X) M.X N.X
      simp only [tensorHom_id, id_whiskerRight] at hnat
      have hinn : ((Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) ▷ M.X) ≫ ((β_ ℍ.X (ℍ.X ⊗ ℍ.X)).hom ▷ M.X) ≫
            (α_ (ℍ.X ⊗ ℍ.X) ℍ.X M.X).hom ≫ ((ℍ.X ⊗ ℍ.X) ◁ (β_ ℍ.X M.X).hom) ≫
            (α_ (ℍ.X ⊗ ℍ.X) M.X ℍ.X).inv ≫ ((α_ ℍ.X ℍ.X M.X).hom ▷ ℍ.X) =
          ((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X M.X).hom) ≫
            (α_ ℍ.X M.X ℍ.X).inv ≫ (((Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom) ▷ ℍ.X) := by
        symm; rw [comp_whiskerRight (Δ[ℍ.X] ▷ M.X) (α_ ℍ.X ℍ.X M.X).hom,
          ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
          ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, Category.assoc Δ[ℍ.X],
          ← BraidedCategory.braiding_naturality_right, ← Category.assoc Δ[ℍ.X], comp_whiskerRight]
        simp only [Category.assoc]
      have htail : (M.gamma ▷ ℍ.X ▷ (ℍ.X ⊗ N.X)) ≫ C₀ =
          (Δ[ℍ.X] ▷ M.X ▷ ℍ.X ▷ (ℍ.X ⊗ N.X)) ≫ ((α_ ℍ.X ℍ.X M.X).hom ▷ ℍ.X ▷ (ℍ.X ⊗ N.X)) ≫
            (α_ (ℍ.X ⊗ (ℍ.X ⊗ M.X)) ℍ.X (ℍ.X ⊗ N.X)).hom ≫ (A ⊗ₘ B) := by
        rw [gamma_def M, show (ℍ.antipode₁ ⊗ₘ M.smul₂) ≫ M.smul₁ = A from rfl]
        simp only [C₀, comp_whiskerRight, Category.assoc]
        rw [← tensorHom_id (A ▷ ℍ.X) _, ← tensorHom_id A ℍ.X, associator_naturality_assoc]
        simp only [whiskerLeft_id, id_whiskerRight, Category.comp_id, tensorHom_def]
      dsimp only [T]; simp only [Category.assoc, ← comp_whiskerRight_assoc]
      rw [← hco, comp_whiskerRight_assoc, reassoc_of% hnat,
        ← comp_whiskerRight_assoc _ _ (ℍ.X ⊗ N.X), hinn]; simp only [comp_whiskerRight,
          Category.assoc]; rw [htail]
    _ = T ≫ (((Δ[ℍ.X] ▷ M.X) ≫ (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X M.X).hom) ≫
          (α_ ℍ.X M.X ℍ.X).inv ≫ (M.gamma ▷ ℍ.X)) ▷ (ℍ.X ⊗ N.X)) ≫ C₀ :=
      congrArg (T ≫ · ≫ C₀) (congrArg (· ▷ _) (IsInCocommClass.cocomm_smul (φ := M.gamma)).symm)
    _ = _ := by
      have hnatL := (tensorμ_natural_left Δ[ℍ.X] (𝟙 ℍ.X) M.X N.X).symm
      have hnatR := tensorμ_natural_left (𝟙 ℍ.X) Δ[ℍ.X] M.X N.X
      simp only [tensorHom_id, id_tensorHom, id_whiskerRight] at hnatL hnatR
      have hpull2 : (M.gamma ⊗ₘ N.gamma) = ((ℍ.X ⊗ M.X) ◁ (Δ[ℍ.X] ▷ N.X)) ≫
          (M.gamma ⊗ₘ ((α_ ℍ.X ℍ.X N.X).hom ≫ B)) := by
        nth_rw 1 [gamma_def N, ← Category.id_comp M.gamma, ← tensorHom_comp_tensorHom, id_tensorHom]
      dsimp only [T, C₀]; simp only [comp_whiskerRight, Category.assoc]
      rw [associator_naturality_left_assoc, ← comp_whiskerRight_assoc (ℍ.X ◁ (β_ ℍ.X M.X).hom),
        ← comp_whiskerRight_assoc (α_ ℍ.X ℍ.X M.X).hom, reassoc_of% hnatL,
        ← comp_whiskerRight_assoc, reassoc_of% (gamma_tensor_coh₂ ℍ.X M.X N.X),
        ← comp_whiskerRight_assoc, Category.assoc Δ[ℍ.X], ← ComonObj.comul_assoc,
        comp_whiskerRight_assoc, reassoc_of% hnatR, whisker_exchange_assoc, ← whiskerLeft_comp,
        ← tensorHom_def M.gamma, hpull2]

omit [BraidedCategory C] in
private lemma comul_four_eq (H : C) [ComonObj H] :
    Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H]) = Δ[H] ≫ (H ◁ Δ[H]) ≫ (H ◁ (Δ[H] ▷ H)) ≫
      (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv := by
  have h1 : Δ[H] ≫ (Δ[H] ▷ H) = Δ[H] ≫ (H ◁ Δ[H]) ≫ (α_ H H H).inv := by
    rw [← Category.assoc Δ[H] (H ◁ Δ[H]), ComonObj.comul_assoc]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [tensorHom_def, reassoc_of% h1, ← associator_inv_naturality_right, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ComonObj.comul_assoc]
  simp only [whiskerLeft_comp, Category.assoc]

private def toMidL (H₁ H₂ H₃ H₄ K₁ K₂ X Y : C) :
    ((H₁ ⊗ H₂) ⊗ (H₃ ⊗ H₄)) ⊗ ((K₁ ⊗ K₂) ⊗ (X ⊗ Y)) ⟶
      ((H₁ ⊗ K₁) ⊗ (H₂ ⊗ X)) ⊗ ((H₃ ⊗ K₂) ⊗ (H₄ ⊗ Y)) :=
  (((H₁ ⊗ H₂) ⊗ (H₃ ⊗ H₄)) ◁ tensorμ K₁ K₂ X Y) ≫
    tensorμ (H₁ ⊗ H₂) (H₃ ⊗ H₄) (K₁ ⊗ X) (K₂ ⊗ Y) ≫ (tensorμ H₁ H₂ K₁ X ⊗ₘ tensorμ H₃ H₄ K₂ Y)

private def toMidR (H₁ H₂ H₃ H₄ K₁ K₂ X Y : C) :
    ((H₁ ⊗ H₂) ⊗ (H₃ ⊗ H₄)) ⊗ ((K₁ ⊗ K₂) ⊗ (X ⊗ Y)) ⟶
      ((H₁ ⊗ K₁) ⊗ (H₃ ⊗ X)) ⊗ ((H₂ ⊗ K₂) ⊗ (H₄ ⊗ Y)) :=
  tensorμ (H₁ ⊗ H₂) (H₃ ⊗ H₄) (K₁ ⊗ K₂) (X ⊗ Y) ≫ (tensorμ H₁ H₂ K₁ K₂ ⊗ₘ tensorμ H₃ H₄ X Y) ≫
    tensorμ (H₁ ⊗ K₁) (H₂ ⊗ K₂) (H₃ ⊗ X) (H₄ ⊗ Y)

private def preMid (H₁ H₂₃ H₄ K₁ K₂ X Y : C) :
    (H₁ ⊗ (H₂₃ ⊗ H₄)) ⊗ ((K₁ ⊗ K₂) ⊗ (X ⊗ Y)) ⟶ ((H₁ ⊗ K₁) ⊗ (H₂₃ ⊗ X)) ⊗ (K₂ ⊗ (H₄ ⊗ Y)) :=
  ((α_ H₁ H₂₃ H₄).inv ▷ ((K₁ ⊗ K₂) ⊗ (X ⊗ Y))) ≫
    (((H₁ ⊗ H₂₃) ⊗ H₄) ◁ (tensorμ K₁ K₂ X Y ≫ (α_ (K₁ ⊗ X) K₂ Y).inv)) ≫
    tensorμ (H₁ ⊗ H₂₃) H₄ ((K₁ ⊗ X) ⊗ K₂) Y ≫
    (((α_ (H₁ ⊗ H₂₃) (K₁ ⊗ X) K₂).inv ≫ (tensorμ H₁ H₂₃ K₁ X ▷ K₂)) ▷ (H₄ ⊗ Y)) ≫
    (α_ ((H₁ ⊗ K₁) ⊗ (H₂₃ ⊗ X)) K₂ (H₄ ⊗ Y)).hom

private def postMid (H₁ Z H₃ H₄ K₁ K₂ Y : C) :
    ((H₁ ⊗ K₁) ⊗ (Z ⊗ H₃)) ⊗ (K₂ ⊗ (H₄ ⊗ Y)) ⟶ ((H₁ ⊗ K₁) ⊗ Z) ⊗ ((H₃ ⊗ K₂) ⊗ (H₄ ⊗ Y)) :=
  ((α_ (H₁ ⊗ K₁) Z H₃).inv ▷ (K₂ ⊗ (H₄ ⊗ Y))) ≫
    (α_ ((H₁ ⊗ K₁) ⊗ Z) H₃ (K₂ ⊗ (H₄ ⊗ Y))).hom ≫ (((H₁ ⊗ K₁) ⊗ Z) ◁ (α_ H₃ K₂ (H₄ ⊗ Y)).inv)

omit [BraidedCategory C] in
private lemma postMid_natural (H₁ : C) {Z₁ Z₂ : C} (φ : Z₁ ⟶ Z₂) (H₃ H₄ K₁ K₂ Y : C) :
    (((H₁ ⊗ K₁) ◁ (φ ▷ H₃)) ▷ (K₂ ⊗ (H₄ ⊗ Y))) ≫ postMid H₁ Z₂ H₃ H₄ K₁ K₂ Y =
      postMid H₁ Z₁ H₃ H₄ K₁ K₂ Y ≫ (((H₁ ⊗ K₁) ◁ φ) ▷ ((H₃ ⊗ K₂) ⊗ (H₄ ⊗ Y))) := by
  dsimp only [postMid]
  rw [← comp_whiskerRight_assoc, associator_inv_naturality_middle, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange]; simp only [Category.assoc]

private lemma lhs_mid_coh (H₁ H₂ H₃ H₄ K₁ K₂ X Y : C) :
    (((H₁ ◁ (α_ H₂ H₃ H₄).hom) ≫ (α_ H₁ H₂ (H₃ ⊗ H₄)).inv) ▷ ((K₁ ⊗ K₂) ⊗ (X ⊗ Y))) ≫
        toMidL H₁ H₂ H₃ H₄ K₁ K₂ X Y =
      preMid H₁ (H₂ ⊗ H₃) H₄ K₁ K₂ X Y ≫
        (((H₁ ⊗ K₁) ◁ ((α_ H₂ H₃ X).hom ≫ (H₂ ◁ (β_ H₃ X).hom) ≫ (α_ H₂ X H₃).inv)) ▷
          (K₂ ⊗ (H₄ ⊗ Y))) ≫ postMid H₁ (H₂ ⊗ X) H₃ H₄ K₁ K₂ Y := by
  dsimp only [toMidL, preMid, postMid]
  have hwL := whisker_exchange ((H₁ ◁ (α_ H₂ H₃ H₄).hom) ≫ (α_ H₁ H₂ (H₃ ⊗ H₄)).inv)
    (tensorμ K₁ K₂ X Y)
  have hwR : ((α_ H₁ (H₂ ⊗ H₃) H₄).inv ▷ ((K₁ ⊗ K₂) ⊗ (X ⊗ Y))) ≫ (((H₁ ⊗ (H₂ ⊗ H₃)) ⊗ H₄) ◁
        (tensorμ K₁ K₂ X Y ≫ (α_ (K₁ ⊗ X) K₂ Y).inv)) = ((H₁ ⊗ ((H₂ ⊗ H₃) ⊗ H₄)) ◁
      tensorμ K₁ K₂ X Y) ≫ ((α_ H₁ (H₂ ⊗ H₃) H₄).inv ▷ ((K₁ ⊗ X) ⊗ (K₂ ⊗ Y))) ≫
      (((H₁ ⊗ (H₂ ⊗ H₃)) ⊗ H₄) ◁ (α_ (K₁ ⊗ X) K₂ Y).inv) := by
    rw [whiskerLeft_comp, whisker_exchange_assoc]
  rw [reassoc_of% hwL.symm, reassoc_of% hwR]; simp only [Category.assoc]
  refine congrArg (((H₁ ⊗ ((H₂ ⊗ H₃) ⊗ H₄)) ◁ tensorμ K₁ K₂ X Y) ≫ ·) ?_
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom, tensorHom_def]
  have h0 := whisker_exchange ((H₁ ◁ (β_ H₂ K₁).hom) ▷ X) (H₃ ◁ ((β_ H₄ K₂).hom ▷ Y))
  have h0' := whisker_exchange ((H₁ ⊗ H₂) ◁ (β_ H₃ K₁).hom) ((β_ H₄ X).hom ▷ (K₂ ⊗ Y))
  have h1 := congrArg (((H₁ ⊗ H₂) ⊗ K₁) ◁ ·) (whisker_exchange (β_ H₃ X).hom ((β_ H₄ K₂).hom ▷ Y))
  have h2 := whisker_exchange ((H₁ ⊗ H₂) ◁ (β_ H₃ K₁).hom) (X ◁ ((β_ H₄ K₂).hom ▷ Y))
  have h3 := congrArg (· ▷ ((K₂ ⊗ H₄) ⊗ Y)) (whisker_exchange (H₁ ◁ (β_ H₂ K₁).hom) (β_ H₃ X).hom)
  simp only [whiskerLeft_comp, comp_whiskerRight] at h1 h3
  let L₁ := ((H₁ ⊗ H₂) ⊗ H₃) ◁ ((β_ H₄ K₁).hom ▷ (X ⊗ (K₂ ⊗ Y)))
  let L₂ := ((H₁ ⊗ H₂) ⊗ H₃) ◁ (K₁ ◁ ((β_ H₄ X).hom ▷ (K₂ ⊗ Y)))
  let R₀ := (H₁ ◁ (β_ H₂ K₁).hom) ▷ ((X ⊗ H₃) ⊗ ((K₂ ⊗ H₄) ⊗ Y))
  calc
    _ = 𝟙 _ ⊗≫ L₁ ⊗≫ ((((H₁ ⊗ H₂) ◁ (β_ H₃ K₁).hom) ▷ ((H₄ ⊗ X) ⊗ (K₂ ⊗ Y))) ≫
          (((H₁ ⊗ H₂) ⊗ (K₁ ⊗ H₃)) ◁ ((β_ H₄ X).hom ▷ (K₂ ⊗ Y)))) ⊗≫ (((H₁ ⊗ H₂) ⊗ K₁) ◁
          ((β_ H₃ X).hom ▷ ((H₄ ⊗ K₂) ⊗ Y))) ⊗≫ ((((H₁ ◁ (β_ H₂ K₁).hom) ▷ X) ▷ (H₃ ⊗
          ((H₄ ⊗ K₂) ⊗ Y))) ≫ (((H₁ ⊗ (K₁ ⊗ H₂)) ⊗ X) ◁ (H₃ ◁ ((β_ H₄ K₂).hom ▷ Y)))) ⊗≫
          𝟙 _ := by dsimp only [L₁]; monoidal
    _ = 𝟙 _ ⊗≫ L₁ ⊗≫ L₂ ⊗≫ (((H₁ ⊗ H₂) ◁ (β_ H₃ K₁).hom) ▷ (X ⊗ ((H₄ ⊗ K₂) ⊗ Y))) ⊗≫
          ((((H₁ ⊗ H₂) ⊗ K₁) ◁ ((β_ H₃ X).hom ▷ ((H₄ ⊗ K₂) ⊗ Y))) ≫ (((H₁ ⊗ H₂) ⊗ K₁) ◁
          ((X ⊗ H₃) ◁ ((β_ H₄ K₂).hom ▷ Y)))) ⊗≫ R₀ ⊗≫ 𝟙 _ := by
      rw [← h0', ← h0]; dsimp only [L₁, L₂, R₀]; monoidal
    _ = 𝟙 _ ⊗≫ L₁ ⊗≫ L₂ ⊗≫ ((((H₁ ⊗ H₂) ◁ (β_ H₃ K₁).hom) ▷ (X ⊗ ((H₄ ⊗ K₂) ⊗ Y))) ≫
          (((H₁ ⊗ H₂) ⊗ (K₁ ⊗ H₃)) ◁ (X ◁ ((β_ H₄ K₂).hom ▷ Y)))) ⊗≫ (((H₁ ⊗ H₂) ⊗ K₁) ◁
          ((β_ H₃ X).hom ▷ ((K₂ ⊗ H₄) ⊗ Y))) ⊗≫ R₀ ⊗≫ 𝟙 _ := by
      rw [← h1]; dsimp only [L₁, L₂, R₀]; monoidal
    _ = 𝟙 _ ⊗≫ L₁ ⊗≫ L₂ ⊗≫ (((H₁ ⊗ H₂) ⊗ (H₃ ⊗ K₁)) ◁ (X ◁ ((β_ H₄ K₂).hom ▷ Y))) ⊗≫
          (((H₁ ⊗ H₂) ◁ (β_ H₃ K₁).hom) ▷ (X ⊗ ((K₂ ⊗ H₄) ⊗ Y))) ⊗≫ ((((H₁ ⊗ (H₂ ⊗ K₁)) ◁
          (β_ H₃ X).hom) ≫ ((H₁ ◁ (β_ H₂ K₁).hom) ▷ (X ⊗ H₃))) ▷ ((K₂ ⊗ H₄) ⊗ Y)) ⊗≫ 𝟙 _ := by
      rw [← h2]; dsimp only [L₁, L₂, R₀]; monoidal
    _ = _ := by rw [comp_whiskerRight, h3]; dsimp only [L₁, L₂]; monoidal
end BraceMod
end TensorUnitBraided

section TensorObjSymmetric
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
namespace BraceMod

private lemma rhs_mid_coh (H₁ H₂ H₃ H₄ K₁ K₂ X Y : C) :
    (((H₁ ◁ (α_ H₂ H₃ H₄).hom) ≫ (α_ H₁ H₂ (H₃ ⊗ H₄)).inv) ▷ ((K₁ ⊗ K₂) ⊗ (X ⊗ Y))) ≫
        toMidR H₁ H₂ H₃ H₄ K₁ K₂ X Y =
      ((H₁ ◁ ((β_ H₂ H₃).hom ▷ H₄)) ▷ ((K₁ ⊗ K₂) ⊗ (X ⊗ Y))) ≫
        preMid H₁ (H₃ ⊗ H₂) H₄ K₁ K₂ X Y ≫
        (((H₁ ⊗ K₁) ◁ ((α_ H₃ H₂ X).hom ≫ (H₃ ◁ (β_ H₂ X).hom) ≫ (α_ H₃ X H₂).inv)) ▷
          (K₂ ⊗ (H₄ ⊗ Y))) ≫ postMid H₁ (H₃ ⊗ X) H₂ H₄ K₁ K₂ Y := by
  dsimp only [toMidR, preMid, postMid]
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom, tensorHom_def]
  have hw0 := whisker_exchange ((H₁ ⊗ H₂) ◁ (β_ H₃ K₁).hom) ((β_ H₄ K₂).hom ▷ (X ⊗ Y))
  have hwA := whisker_exchange (H₁ ◁ (β_ H₂ K₁).hom) ((β_ H₃ K₂).hom ▷ (H₄ ⊗ (X ⊗ Y)))
  have hwB := congrArg (((H₁ ⊗ K₁) ⊗ H₂) ◁ ·) (whisker_exchange (β_ K₂ H₃).hom ((β_ H₄ X).hom ▷ Y))
  have hwC : ((H₁ ⊗ K₁) ⊗ H₂) ◁ ((β_ H₃ K₂).hom ▷ (H₄ ⊗ (X ⊗ Y))) ≫ ((H₁ ⊗ K₁) ⊗ H₂) ◁
      ((β_ K₂ H₃).hom ▷ (H₄ ⊗ (X ⊗ Y))) = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, SymmetricCategory.symmetry, id_whiskerRight,
      whiskerLeft_id]
  have h1 := congrArg ((H₁ ⊗ K₁) ◁ ·) (whisker_exchange ((β_ H₂ H₃).hom ▷ K₂) ((β_ H₄ X).hom ▷ Y))
  have hnatH := congrArg (fun f ↦ (H₁ ◁ f) ▷ (K₂ ⊗ (H₄ ⊗ (X ⊗ Y))))
    (BraidedCategory.braiding_naturality_left (β_ H₂ H₃).hom K₁).symm
  let G₀ := 𝟙 ((H₄ ⊗ K₁) ⊗ (K₂ ⊗ (X ⊗ Y))) ⊗≫ ((β_ H₄ K₁).hom ▷ (K₂ ⊗ (X ⊗ Y))) ⊗≫
    (K₁ ◁ ((β_ H₄ K₂).hom ▷ (X ⊗ Y))) ⊗≫ 𝟙 (K₁ ⊗ ((K₂ ⊗ H₄) ⊗ (X ⊗ Y)))
  have hw2 := whisker_exchange (H₁ ◁ (β_ H₂ H₃).hom) G₀
  let fK : (H₁ ⊗ (H₃ ⊗ H₂)) ⊗ K₁ ⟶ (H₁ ⊗ K₁) ⊗ (H₃ ⊗ H₂) :=
    𝟙 _ ⊗≫ (H₁ ◁ (H₃ ◁ (β_ H₂ K₁).hom)) ⊗≫ (H₁ ◁ ((β_ H₃ K₁).hom ▷ H₂)) ⊗≫ 𝟙 _
  let gKX : K₂ ⊗ (H₄ ⊗ (X ⊗ Y)) ⟶ (X ⊗ K₂) ⊗ (H₄ ⊗ Y) :=
    𝟙 _ ⊗≫ (K₂ ◁ ((β_ H₄ X).hom ▷ Y)) ⊗≫ ((β_ K₂ X).hom ▷ (H₄ ⊗ Y)) ⊗≫ 𝟙 _
  have hwK := whisker_exchange fK gKX
  have hnatKX := congrArg (fun f ↦ ((H₁ ⊗ (H₃ ⊗ H₂)) ⊗ K₁) ◁ (f ▷ Y))
    (BraidedCategory.braiding_naturality_right H₄ (β_ K₂ X).hom).symm
  have hw'' := congrArg (fun f ↦ (H₁ ⊗ (H₃ ⊗ H₂)) ◁ (f ▷ Y))
    (whisker_exchange (β_ H₄ K₁).hom (β_ K₂ X).hom)
  simp only [whiskerLeft_comp, comp_whiskerRight] at hwB h1 hw''
  simp only [BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom, Category.assoc] at hnatH hnatKX
  let A := ((H₁ ⊗ H₂) ⊗ H₃) ◁ ((β_ H₄ K₁).hom ▷ (K₂ ⊗ (X ⊗ Y)))
  let B := ((H₁ ⊗ H₂) ⊗ H₃) ◁ (K₁ ◁ ((β_ H₄ K₂).hom ▷ (X ⊗ Y)))
  let C₁ := ((H₁ ⊗ K₁) ◁ (H₃ ◁ (β_ H₂ X).hom)) ▷ (K₂ ⊗ (H₄ ⊗ Y))
  let D₁ := ((H₁ ⊗ K₁) ⊗ (H₃ ⊗ H₂)) ◁ ((β_ K₂ X).hom ▷ (H₄ ⊗ Y))
  let E₀ := (H₁ ◁ ((β_ H₂ H₃).hom ▷ H₄)) ▷ ((K₁ ⊗ K₂) ⊗ (X ⊗ Y))
  let E₁ := (H₁ ◁ (H₃ ◁ (β_ H₂ K₁).hom)) ▷ (X ⊗ (K₂ ⊗ (H₄ ⊗ Y)))
  let E₂ := (H₁ ◁ ((β_ H₃ K₁).hom ▷ H₂)) ▷ (X ⊗ (K₂ ⊗ (H₄ ⊗ Y)))
  let E₃ := (H₁ ◁ (H₃ ◁ (β_ H₂ K₁).hom)) ▷ (K₂ ⊗ (H₄ ⊗ (X ⊗ Y)))
  let E₄ := (H₁ ◁ ((β_ H₃ K₁).hom ▷ H₂)) ▷ (K₂ ⊗ (H₄ ⊗ (X ⊗ Y)))
  let M₁ := ((H₁ ⊗ K₁) ⊗ (H₃ ⊗ H₂)) ◁ (K₂ ◁ ((β_ H₄ X).hom ▷ Y))
  let M₂ := (H₁ ⊗ K₁) ◁ (((H₂ ⊗ H₃) ⊗ K₂) ◁ ((β_ H₄ X).hom ▷ Y)) ≫
    (H₁ ⊗ K₁) ◁ (((β_ H₂ H₃).hom ▷ K₂) ▷ ((X ⊗ H₄) ⊗ Y))
  let R₁ := M₂ ⊗≫ D₁ ⊗≫ C₁ ⊗≫ 𝟙 (((H₁ ⊗ K₁) ⊗ (H₃ ⊗ X)) ⊗ ((H₂ ⊗ K₂) ⊗ (H₄ ⊗ Y)))
  let R₂ := M₁ ⊗≫ D₁ ⊗≫ C₁ ⊗≫ 𝟙 (((H₁ ⊗ K₁) ⊗ (H₃ ⊗ X)) ⊗ ((H₂ ⊗ K₂) ⊗ (H₄ ⊗ Y)))
  let R₅ := E₁ ⊗≫ E₂ ⊗≫ C₁ ⊗≫ 𝟙 (((H₁ ⊗ K₁) ⊗ (H₃ ⊗ X)) ⊗ ((H₂ ⊗ K₂) ⊗ (H₄ ⊗ Y)))
  calc
    _ = 𝟙 _ ⊗≫ A ⊗≫ ((((H₁ ⊗ H₂) ◁ (β_ H₃ K₁).hom) ▷ ((H₄ ⊗ K₂) ⊗ (X ⊗ Y))) ≫
          (((H₁ ⊗ H₂) ⊗ (K₁ ⊗ H₃)) ◁ ((β_ H₄ K₂).hom ▷ (X ⊗ Y)))) ⊗≫ (((H₁ ⊗ (H₂ ⊗ K₁)) ◁
          ((β_ H₃ K₂).hom ▷ (H₄ ⊗ (X ⊗ Y)))) ≫ ((H₁ ◁ (β_ H₂ K₁).hom) ▷ ((K₂ ⊗ H₃) ⊗
          (H₄ ⊗ (X ⊗ Y))))) ⊗≫ (((H₁ ⊗ K₁) ⊗ H₂) ◁ ((K₂ ⊗ H₃) ◁ ((β_ H₄ X).hom ▷ Y)) ≫
          ((H₁ ⊗ K₁) ⊗ H₂) ◁ ((β_ K₂ H₃).hom ▷ ((X ⊗ H₄) ⊗ Y))) ⊗≫ (((H₁ ⊗ K₁) ◁
          ((β_ H₂ H₃).hom ▷ K₂)) ▷ ((X ⊗ H₄) ⊗ Y)) ⊗≫ D₁ ⊗≫ C₁ ⊗≫ 𝟙 _ := by
      dsimp only [A, D₁, C₁]; monoidal
    _ = 𝟙 _ ⊗≫ A ⊗≫ B ⊗≫ (((H₁ ⊗ H₂) ◁ (β_ H₃ K₁).hom) ▷ (K₂ ⊗ (H₄ ⊗ (X ⊗ Y)))) ⊗≫
          ((H₁ ◁ (β_ H₂ K₁).hom) ▷ ((H₃ ⊗ K₂) ⊗ (H₄ ⊗ (X ⊗ Y)))) ⊗≫ (((H₁ ⊗ K₁) ⊗ H₂) ◁
          ((β_ H₃ K₂).hom ▷ (H₄ ⊗ (X ⊗ Y))) ≫ ((H₁ ⊗ K₁) ⊗ H₂) ◁ ((β_ K₂ H₃).hom ▷
          (H₄ ⊗ (X ⊗ Y)))) ⊗≫ R₁ := by
      rw [← hw0, hwA, hwB]; dsimp only [A, B, R₁, M₂, D₁, C₁]; monoidal
    _ = 𝟙 _ ⊗≫ A ⊗≫ B ⊗≫ ((H₁ ◁ (H₂ ◁ (β_ H₃ K₁).hom)) ▷ (K₂ ⊗ (H₄ ⊗ (X ⊗ Y)))) ⊗≫
          ((H₁ ◁ ((β_ H₂ K₁).hom ▷ H₃)) ▷ (K₂ ⊗ (H₄ ⊗ (X ⊗ Y)))) ⊗≫ R₁ := by
      rw [hwC]; dsimp only [A, B, R₁, M₂, D₁, C₁]; monoidal
    _ = 𝟙 _ ⊗≫ A ⊗≫ B ⊗≫ ((H₁ ◁ ((α_ H₂ H₃ K₁).hom ≫ (H₂ ◁ (β_ H₃ K₁).hom) ≫
          (α_ H₂ K₁ H₃).inv ≫ ((β_ H₂ K₁).hom ▷ H₃) ≫ (α_ K₁ H₂ H₃).hom ≫
          (K₁ ◁ (β_ H₂ H₃).hom))) ▷ (K₂ ⊗ (H₄ ⊗ (X ⊗ Y)))) ⊗≫ R₂ := by
      dsimp only [R₁, R₂, M₂]; rw [h1]; dsimp only [A, B, M₁, D₁, C₁]; monoidal
    _ = 𝟙 _ ⊗≫ (((H₁ ⊗ (H₂ ⊗ H₃)) ◁ G₀) ≫ ((H₁ ◁ (β_ H₂ H₃).hom) ▷ (K₁ ⊗ ((K₂ ⊗ H₄) ⊗
          (X ⊗ Y))))) ⊗≫ E₃ ⊗≫ E₄ ⊗≫ R₂ := by
      rw [hnatH]; dsimp only [G₀, A, B, E₃, E₄, R₂, M₁, D₁, C₁]; monoidal
    _ = 𝟙 _ ⊗≫ E₀ ⊗≫ ((H₁ ⊗ (H₃ ⊗ H₂)) ◁ ((β_ H₄ K₁).hom ▷ (K₂ ⊗ (X ⊗ Y)))) ⊗≫
          ((H₁ ⊗ (H₃ ⊗ H₂)) ◁ (K₁ ◁ ((β_ H₄ K₂).hom ▷ (X ⊗ Y)))) ⊗≫
          ((fK ▷ (K₂ ⊗ (H₄ ⊗ (X ⊗ Y)))) ≫ (((H₁ ⊗ K₁) ⊗ (H₃ ⊗ H₂)) ◁ gKX)) ⊗≫ C₁ ⊗≫ 𝟙 _ := by
      rw [hw2]; dsimp only [G₀, E₀, E₃, E₄, R₂, M₁, fK, gKX, D₁, C₁]; monoidal
    _ = 𝟙 _ ⊗≫ E₀ ⊗≫ ((H₁ ⊗ (H₃ ⊗ H₂)) ◁ ((β_ H₄ K₁).hom ▷ (K₂ ⊗ X) ▷ Y)) ⊗≫
          (((H₁ ⊗ (H₃ ⊗ H₂)) ⊗ K₁) ◁ (((α_ H₄ K₂ X).inv ≫ ((β_ H₄ K₂).hom ▷ X) ≫
          (α_ K₂ H₄ X).hom ≫ (K₂ ◁ (β_ H₄ X).hom) ≫ (α_ K₂ X H₄).inv ≫
          ((β_ K₂ X).hom ▷ H₄)) ▷ Y)) ⊗≫ R₅ := by
      rw [← hwK]; dsimp only [E₀, R₅, E₁, E₂, fK, gKX, C₁]; monoidal
    _ = 𝟙 _ ⊗≫ E₀ ⊗≫ (((H₁ ⊗ (H₃ ⊗ H₂)) ◁ (((β_ H₄ K₁).hom ▷ (K₂ ⊗ X)) ▷ Y)) ≫
          ((H₁ ⊗ (H₃ ⊗ H₂)) ◁ (((K₁ ⊗ H₄) ◁ (β_ K₂ X).hom) ▷ Y))) ⊗≫
          (((H₁ ⊗ (H₃ ⊗ H₂)) ⊗ K₁) ◁ (((β_ H₄ X).hom ▷ K₂) ▷ Y)) ⊗≫
          (((H₁ ⊗ (H₃ ⊗ H₂)) ⊗ K₁) ◁ ((X ◁ (β_ H₄ K₂).hom) ▷ Y)) ⊗≫ R₅ := by
      rw [hnatKX]; dsimp only [E₀, R₅, E₁, E₂, C₁]; monoidal
    _ = _ := by rw [← hw'']; dsimp only [E₀, R₅, E₁, E₂, C₁]; monoidal

private lemma isBraceModCompat_tensorObj {ℍ : HopfBrace C} (M N : BraceMod ℍ)
    [IsInCocommClass M.gamma] :
    IsBraceModCompat ℍ (M.X ⊗ N.X)
      ((Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.smul₁ ⊗ₘ N.smul₁))
      ((Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.smul₂ ⊗ₘ N.smul₂)) := by
  rw [isBraceModCompat_iff, gammaModAction_tensorObj M N]
  calc
    (ℍ.X ◁ ((Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.smul₁ ⊗ₘ N.smul₁))) ≫
        (Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.smul₂ ⊗ₘ N.smul₂)
      = ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ▷ (ℍ.X ⊗ (M.X ⊗ N.X))) ≫
          (((ℍ.X ⊗ ℍ.X) ⊗ (ℍ.X ⊗ ℍ.X)) ◁ (Δ[ℍ.X] ▷ (M.X ⊗ N.X))) ≫
          toMidL ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X M.X N.X ≫
          ((ℍ.mul₂ ⊗ₘ M.gamma) ⊗ₘ (ℍ.mul₂ ⊗ₘ N.gamma)) ≫ (M.smul₁ ⊗ₘ N.smul₁) := by
        simp only [whiskerLeft_comp, Category.assoc]
        rw [whisker_exchange_assoc, ← Category.assoc ((ℍ.X ⊗ ℍ.X) ◁ (M.smul₁ ⊗ₘ N.smul₁)),
          tensorμ_natural_right, Category.assoc, tensorHom_comp_tensorHom, M.compat_eq, N.compat_eq]
        conv_lhs => rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
          ← tensorHom_comp_tensorHom]
        have hnat := (tensorμ_natural_left Δ[ℍ.X] Δ[ℍ.X] (ℍ.X ⊗ M.X) (ℍ.X ⊗ N.X)).symm
        rw [reassoc_of% hnat, whisker_exchange_assoc, whisker_exchange_assoc,
          whisker_exchange_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc]
        dsimp only [toMidL]; simp only [Category.assoc]
    _ = ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ▷ (ℍ.X ⊗ (M.X ⊗ N.X))) ≫
          (((ℍ.X ⊗ ℍ.X) ⊗ (ℍ.X ⊗ ℍ.X)) ◁ (Δ[ℍ.X] ▷ (M.X ⊗ N.X))) ≫
          toMidR ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X M.X N.X ≫
          ((ℍ.mul₂ ⊗ₘ M.gamma) ⊗ₘ (ℍ.mul₂ ⊗ₘ N.gamma)) ≫ (M.smul₁ ⊗ₘ N.smul₁) := by
        rw [comul_four_eq ℍ.X]; simp only [comp_whiskerRight, Category.assoc]
        have hw := whisker_exchange ((ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫
          (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv) (Δ[ℍ.X] ▷ (M.X ⊗ N.X))
        rw [← comp_whiskerRight_assoc (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom), reassoc_of% hw.symm,
          ← comp_whiskerRight_assoc (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom), reassoc_of% hw.symm,
          reassoc_of% (lhs_mid_coh ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X M.X N.X),
          reassoc_of% (rhs_mid_coh ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X M.X N.X)]
        let midB : (ℍ.X ⊗ ℍ.X) ⊗ M.X ⟶ (ℍ.X ⊗ M.X) ⊗ ℍ.X :=
          (α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X M.X).hom) ≫ (α_ ℍ.X M.X ℍ.X).inv
        have hmid : (((ℍ.X ⊗ ℍ.X) ◁ midB) ▷ (ℍ.X ⊗ (ℍ.X ⊗ N.X))) ≫ postMid ℍ.X (ℍ.X ⊗ M.X) ℍ.X
              ℍ.X ℍ.X ℍ.X N.X ≫ ((ℍ.mul₂ ⊗ₘ M.gamma) ⊗ₘ (ℍ.mul₂ ⊗ₘ N.gamma)) =
            (((ℍ.X ⊗ ℍ.X) ◁ (midB ≫ (M.gamma ▷ ℍ.X))) ▷ (ℍ.X ⊗ (ℍ.X ⊗ N.X))) ≫
              postMid ℍ.X M.X ℍ.X ℍ.X ℍ.X ℍ.X N.X ≫
              ((ℍ.mul₂ ⊗ₘ 𝟙 M.X) ⊗ₘ (ℍ.mul₂ ⊗ₘ N.gamma)) := by
          have hf : ((ℍ.mul₂ ⊗ₘ M.gamma) ⊗ₘ (ℍ.mul₂ ⊗ₘ N.gamma)) = (((ℍ.X ⊗ ℍ.X) ◁ M.gamma) ▷
              ((ℍ.X ⊗ ℍ.X) ⊗ (ℍ.X ⊗ N.X))) ≫ ((ℍ.mul₂ ⊗ₘ 𝟙 M.X) ⊗ₘ (ℍ.mul₂ ⊗ₘ N.gamma)) := by
            rw [← tensorHom_id ((ℍ.X ⊗ ℍ.X) ◁ M.gamma), ← id_tensorHom (ℍ.X ⊗ ℍ.X) M.gamma,
              tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
            simp only [Category.id_comp, Category.comp_id]
          rw [hf, reassoc_of% (postMid_natural ℍ.X M.gamma ℍ.X ℍ.X ℍ.X ℍ.X N.X).symm,
            ← comp_whiskerRight_assoc, ← whiskerLeft_comp]
        have hw2 := whisker_exchange (ℍ.X ◁ (Δ[ℍ.X] ▷ ℍ.X)) (Δ[ℍ.X] ▷ (M.X ⊗ N.X))
        have hpre (s : ℍ.X ⟶ ℍ.X ⊗ ℍ.X) : ((ℍ.X ◁ (s ▷ ℍ.X)) ▷ ((ℍ.X ⊗ ℍ.X) ⊗ (M.X ⊗ N.X))) ≫
              preMid ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X ℍ.X M.X N.X ≫ (((ℍ.X ⊗ ℍ.X) ◁ (midB ≫
              (M.gamma ▷ ℍ.X))) ▷ (ℍ.X ⊗ (ℍ.X ⊗ N.X))) = preMid ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X M.X N.X ≫
              (((ℍ.X ⊗ ℍ.X) ◁ ((s ▷ M.X) ≫ midB ≫ (M.gamma ▷ ℍ.X))) ▷ (ℍ.X ⊗ (ℍ.X ⊗ N.X))) := by
          dsimp only [preMid, midB]; simp only [Category.assoc]
          rw [← comp_whiskerRight_assoc (ℍ.X ◁ (s ▷ ℍ.X)), associator_inv_naturality_middle,
            comp_whiskerRight_assoc, ← whisker_exchange_assoc, ← tensorHom_id (ℍ.X ◁ s) ℍ.X,
            tensorμ_natural_left_assoc (ℍ.X ◁ s) (𝟙 ℍ.X) ((ℍ.X ⊗ M.X) ⊗ ℍ.X) N.X,
            id_whiskerRight, tensorHom_id, ← comp_whiskerRight_assoc,
            associator_inv_naturality_left_assoc]; simp only [comp_whiskerRight, Category.assoc]
          rw [← comp_whiskerRight_assoc _ (tensorμ ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X M.X ▷ ℍ.X),
            ← comp_whiskerRight, ← id_tensorHom ℍ.X s, tensorμ_natural_left (𝟙 ℍ.X) s ℍ.X M.X,
            id_whiskerRight, id_tensorHom, associator_naturality_left_assoc]
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
            associator_naturality_left_assoc]
        rw [reassoc_of% hmid, reassoc_of% hw2.symm, reassoc_of% hw2.symm,
          ← comp_whiskerRight_assoc (ℍ.X ◁ (Δ[ℍ.X] ▷ ℍ.X)), ← whiskerLeft_comp, ← comp_whiskerRight,
          reassoc_of% (hpre Δ[ℍ.X]), reassoc_of% (hpre (Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom))]
        dsimp only [midB]; simp only [Category.assoc, IsInCocommClass.cocomm_smul (φ := M.gamma)]
    _ = _ := by
      symm; conv_lhs => rw [← Category.assoc (ℍ.mul₂ ⊗ₘ _) (Δ[ℍ.X] ▷ (M.X ⊗ N.X)),
        ← tensorHom_id Δ[ℍ.X] (M.X ⊗ N.X), tensorHom_comp_tensorHom, Category.comp_id, ℍ.mul₂_comul,
        ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
      simp only [Category.assoc]; rw [tensorμ_natural_assoc ℍ.mul₂ ℍ.mul₂ M.gamma N.gamma]
      have hnat := tensorμ_natural Δ[ℍ.X] Δ[ℍ.X] Δ[ℍ.X] (𝟙 (M.X ⊗ N.X))
      rw [reassoc_of% hnat.symm, tensorHom_id, tensorHom_def_assoc (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]),
        ← comp_whiskerRight_assoc]; dsimp only [toMidR]; simp only [Category.assoc]

variable {ℍ : HopfBrace C}

/-- The tensor product `M ⊗ N` of left `ℍ`-modules when `M.gamma` lies in the cocommutativity
class `\eqref{ccclassGammaM}` (Thm. 3.7, `\eqref{usualtensoraction}`). -/
@[expose] def tensorObj (M N : BraceMod ℍ) [IsInCocommClass M.gamma] : BraceMod ℍ where
  X := M.X ⊗ N.X
  mod₁ := @ModObj.tensorObj C _ _ _ ℍ.X ℍ.bimon₁ M.X N.X M.mod₁ N.mod₁
  mod₂ := @ModObj.tensorObj C _ _ _ ℍ.X ℍ.bimon₂ M.X N.X M.mod₂ N.mod₂
  compat := by
    rw [@ModObj.tensorObj_smul C _ _ _ ℍ.X ℍ.bimon₁ M.X N.X M.mod₁ N.mod₁, ℍ.hopf₁_comul,
      @ModObj.tensorObj_smul C _ _ _ ℍ.X ℍ.bimon₂ M.X N.X M.mod₂ N.mod₂, ℍ.hopf₂_comul]
    exact isBraceModCompat_tensorObj M N
@[simp] lemma tensorObj_X (M N : BraceMod ℍ) [IsInCocommClass M.gamma] :
    (tensorObj M N).X = M.X ⊗ N.X := rfl
@[simp] lemma tensorObj_smul₁ (M N : BraceMod ℍ) [IsInCocommClass M.gamma] : (tensorObj M N).smul₁ =
    (Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.smul₁ ⊗ₘ N.smul₁) :=
  (@ModObj.tensorObj_smul C _ _ _ ℍ.X ℍ.bimon₁ M.X N.X M.mod₁ N.mod₁).trans
    (by rw [ℍ.hopf₁_comul, M.mod₁_smul, N.mod₁_smul])
@[simp] lemma tensorObj_smul₂ (M N : BraceMod ℍ) [IsInCocommClass M.gamma] : (tensorObj M N).smul₂ =
    (Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.smul₂ ⊗ₘ N.smul₂) :=
  (@ModObj.tensorObj_smul C _ _ _ ℍ.X ℍ.bimon₂ M.X N.X M.mod₂ N.mod₂).trans
    (by rw [ℍ.hopf₂_comul, M.mod₂_smul, N.mod₂_smul])
/-- Formula `\eqref{Gammamodtensor}` for the induced action `Γ_{M ⊗ N}`. -/
@[simp] theorem tensorObj_gamma (M N : BraceMod ℍ) [IsInCocommClass M.gamma] :
    (tensorObj M N).gamma =
      (Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.gamma ⊗ₘ N.gamma) := by
  change gammaModAction ℍ (M.X ⊗ N.X) (tensorObj M N).smul₁ (tensorObj M N).smul₂ = _
  rw [tensorObj_smul₁, tensorObj_smul₂]; exact gammaModAction_tensorObj M N
/-- Closure of the cocommutativity class `\eqref{ccclassGammaM}` under tensor product. -/
theorem isInCocommClass_tensorObj_gamma (M N : BraceMod ℍ) [IsInCocommClass M.gamma]
    [IsInCocommClass N.gamma] : IsInCocommClass (tensorObj M N).gamma := by
  rw [tensorObj_gamma]; exact IsInCocommClass.tensorObj M.gamma N.gamma
end BraceMod

namespace BraceModCC

/-- Tensor product `M ⊗ N` in `BraceModCC ℍ` (Thm. 3.7, `\eqref{usualtensoraction}`). -/
@[expose] def tensorObj {ℍ : HopfBrace C} (M N : BraceModCC ℍ) : BraceModCC ℍ where
  toBraceMod := @BraceMod.tensorObj C _ _ _ ℍ M.toBraceMod N.toBraceMod M.inCocommClass
  inCocommClass := @BraceMod.isInCocommClass_tensorObj_gamma C _ _ _ ℍ M.toBraceMod N.toBraceMod
    M.inCocommClass N.inCocommClass
lemma tensorObj_toBraceMod {ℍ : HopfBrace C} (M N : BraceModCC ℍ) : (tensorObj M N).toBraceMod =
    @BraceMod.tensorObj C _ _ _ ℍ M.toBraceMod N.toBraceMod M.inCocommClass := rfl
lemma tensorUnit_toBraceMod (ℍ : HopfBrace C) :
    (tensorUnit ℍ).toBraceMod = BraceMod.tensorUnit ℍ := rfl

/-- Monoidal category structure data on `BraceModCC ℍ` (Theorem 3.7). -/
@[instance_reducible] instance instMonoidalCategoryStruct (ℍ : HopfBrace C) :
    MonoidalCategoryStruct (BraceModCC ℍ) where
  tensorObj M N := tensorObj M N
  whiskerLeft M {N₁ N₂} g := InducedCategory.homMk ⟨M.X ◁ g.hom.hom,
    let _ := ℍ.bimon₁; let _ := M.toBraceMod.mod₁; let _ := N₁.toBraceMod.mod₁
    let _ := N₂.toBraceMod.mod₁; let _ := g.hom.isModHom₁
    isModHom_tensor_whiskerLeft ℍ.X M.toBraceMod.X g.hom.hom,
    let _ := ℍ.bimon₂; let _ := M.toBraceMod.mod₂; let _ := N₁.toBraceMod.mod₂
    let _ := N₂.toBraceMod.mod₂; let _ := g.hom.isModHom₂
    isModHom_tensor_whiskerLeft ℍ.X M.toBraceMod.X g.hom.hom⟩
  whiskerRight {M₁ M₂} f N := InducedCategory.homMk ⟨f.hom.hom ▷ N.X,
    let _ := ℍ.bimon₁; let _ := M₁.toBraceMod.mod₁; let _ := M₂.toBraceMod.mod₁
    let _ := N.toBraceMod.mod₁; let _ := f.hom.isModHom₁
    isModHom_tensor_whiskerRight ℍ.X f.hom.hom N.toBraceMod.X,
    let _ := ℍ.bimon₂; let _ := M₁.toBraceMod.mod₂; let _ := M₂.toBraceMod.mod₂
    let _ := N.toBraceMod.mod₂; let _ := f.hom.isModHom₂
    isModHom_tensor_whiskerRight ℍ.X f.hom.hom N.toBraceMod.X⟩
  tensorHom {M₁ N₁ M₂ N₂} f g := InducedCategory.homMk ⟨f.hom.hom ⊗ₘ g.hom.hom,
    let _ := ℍ.bimon₁; let _ := M₁.toBraceMod.mod₁; let _ := N₁.toBraceMod.mod₁
    let _ := M₂.toBraceMod.mod₁; let _ := N₂.toBraceMod.mod₁; let _ := f.hom.isModHom₁
    let _ := g.hom.isModHom₁; isModHom_tensor_hom ℍ.X f.hom.hom g.hom.hom,
    let _ := ℍ.bimon₂; let _ := M₁.toBraceMod.mod₂; let _ := N₁.toBraceMod.mod₂
    let _ := M₂.toBraceMod.mod₂; let _ := N₂.toBraceMod.mod₂; let _ := f.hom.isModHom₂
    let _ := g.hom.isModHom₂; isModHom_tensor_hom ℍ.X f.hom.hom g.hom.hom⟩
  tensorUnit := tensorUnit ℍ
  associator M N P := mkIso (α_ M.X N.X P.X)
    (let _ := ℍ.bimon₁; let _ := M.toBraceMod.mod₁; let _ := N.toBraceMod.mod₁
      let _ := P.toBraceMod.mod₁; @IsModHom.smul_hom C _ _ C _ _ ℍ.X _ _ _ _ _ _
        (isModHom_tensor_associator_hom ℍ.X M.toBraceMod.X N.toBraceMod.X P.toBraceMod.X))
    (let _ := ℍ.bimon₂; let _ := M.toBraceMod.mod₂; let _ := N.toBraceMod.mod₂
      let _ := P.toBraceMod.mod₂; @IsModHom.smul_hom C _ _ C _ _ ℍ.X _ _ _ _ _ _
        (isModHom_tensor_associator_hom ℍ.X M.toBraceMod.X N.toBraceMod.X P.toBraceMod.X))
  leftUnitor M := mkIso (λ_ M.X)
    (let _ := ℍ.bimon₁; let _ := M.toBraceMod.mod₁
      (isModHom_tensor_leftUnitor_hom ℍ.X M.toBraceMod.X).smul_hom)
    (let _ := ℍ.bimon₂; let _ := M.toBraceMod.mod₂
      (isModHom_tensor_leftUnitor_hom ℍ.X M.toBraceMod.X).smul_hom)
  rightUnitor M := mkIso (ρ_ M.X)
    (let _ := ℍ.bimon₁; let _ := M.toBraceMod.mod₁
      (isModHom_tensor_rightUnitor_hom ℍ.X M.toBraceMod.X).smul_hom)
    (let _ := ℍ.bimon₂; let _ := M.toBraceMod.mod₂
      (isModHom_tensor_rightUnitor_hom ℍ.X M.toBraceMod.X).smul_hom)

section StructLemmas
variable {ℍ : HopfBrace C}
@[simp] lemma tensorUnit_X : (𝟙_ (BraceModCC ℍ)).X = 𝟙_ C := rfl
@[reassoc, simp] lemma tensorUnit_smul₁ :
    (𝟙_ (BraceModCC ℍ)).smul₁ = (ε[ℍ.X] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := BraceMod.tensorUnit_smul₁ ℍ
@[reassoc, simp] lemma tensorUnit_smul₂ :
    (𝟙_ (BraceModCC ℍ)).smul₂ = (ε[ℍ.X] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := BraceMod.tensorUnit_smul₂ ℍ
@[reassoc, simp] theorem tensorUnit_gamma :
    (𝟙_ (BraceModCC ℍ)).gamma = (ε[ℍ.X] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := BraceMod.tensorUnit_gamma ℍ
@[simp] lemma tensorObj_X (M N : BraceModCC ℍ) : (M ⊗ N).X = M.X ⊗ N.X := rfl
@[reassoc, simp] lemma tensorObj_smul₁ (M N : BraceModCC ℍ) : (M ⊗ N).smul₁ =
    (Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.smul₁ ⊗ₘ N.smul₁) :=
  let _ := M.inCocommClass; BraceMod.tensorObj_smul₁ M.toBraceMod N.toBraceMod
@[reassoc, simp] lemma tensorObj_smul₂ (M N : BraceModCC ℍ) : (M ⊗ N).smul₂ =
    (Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.smul₂ ⊗ₘ N.smul₂) :=
  let _ := M.inCocommClass; BraceMod.tensorObj_smul₂ M.toBraceMod N.toBraceMod
@[reassoc, simp] theorem tensorObj_gamma (M N : BraceModCC ℍ) : (M ⊗ N).gamma =
    (Δ[ℍ.X] ▷ (M.X ⊗ N.X)) ≫ tensorμ ℍ.X ℍ.X M.X N.X ≫ (M.gamma ⊗ₘ N.gamma) :=
  let _ := M.inCocommClass; BraceMod.tensorObj_gamma M.toBraceMod N.toBraceMod
@[reassoc, simp] lemma whiskerLeft_hom (M : BraceModCC ℍ) {N₁ N₂ : BraceModCC ℍ}
    (g : N₁ ⟶ N₂) : (M ◁ g).hom.hom = M.X ◁ g.hom.hom := rfl
@[reassoc, simp] lemma whiskerRight_hom {M₁ M₂ : BraceModCC ℍ} (f : M₁ ⟶ M₂)
    (N : BraceModCC ℍ) : (f ▷ N).hom.hom = f.hom.hom ▷ N.X := rfl
@[reassoc, simp] lemma tensorHom_hom {M₁ N₁ M₂ N₂ : BraceModCC ℍ} (f : M₁ ⟶ N₁)
    (g : M₂ ⟶ N₂) : (f ⊗ₘ g).hom.hom = f.hom.hom ⊗ₘ g.hom.hom := rfl
@[reassoc, simp] lemma associator_hom_hom (M N P : BraceModCC ℍ) :
    (α_ M N P).hom.hom.hom = (α_ M.X N.X P.X).hom := mkIso_hom_hom _ _ _
@[reassoc, simp] lemma associator_inv_hom (M N P : BraceModCC ℍ) :
    (α_ M N P).inv.hom.hom = (α_ M.X N.X P.X).inv := mkIso_inv_hom _ _ _
@[reassoc, simp] lemma leftUnitor_hom_hom (M : BraceModCC ℍ) :
    (λ_ M).hom.hom.hom = (λ_ M.X).hom := mkIso_hom_hom _ _ _
@[reassoc, simp] lemma leftUnitor_inv_hom (M : BraceModCC ℍ) :
    (λ_ M).inv.hom.hom = (λ_ M.X).inv := mkIso_inv_hom _ _ _
@[reassoc, simp] lemma rightUnitor_hom_hom (M : BraceModCC ℍ) :
    (ρ_ M).hom.hom.hom = (ρ_ M.X).hom := mkIso_hom_hom _ _ _
@[reassoc, simp] lemma rightUnitor_inv_hom (M : BraceModCC ℍ) :
    (ρ_ M).inv.hom.hom = (ρ_ M.X).inv := mkIso_inv_hom _ _ _
end StructLemmas

/-- Strict monoidal inducing data for `BraceModCC.forget ℍ : BraceModCC ℍ ⥤ C` (Thm. 3.7). -/
@[expose] def inducingFunctorData (ℍ : HopfBrace C) :
    Monoidal.InducingFunctorData (forget ℍ) :=
  ⟨fun _ _ ↦ Iso.refl _, fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    Iso.refl _, fun _ _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Theorem 3.7: monoidal category structure on `BraceModCC ℍ` in a symmetric monoidal
category `C`, induced along the faithful forgetful functor `BraceModCC.forget ℍ`. -/
@[instance_reducible] instance instMonoidalCategory (ℍ : HopfBrace C) :
    MonoidalCategory (BraceModCC ℍ) := Monoidal.induced (forget ℍ) (inducingFunctorData ℍ)
/-- The forgetful functor `BraceModCC.forget ℍ : BraceModCC ℍ ⥤ C` is strict monoidal. -/
@[instance_reducible] instance instMonoidalForget (ℍ : HopfBrace C) : (forget ℍ).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal (forget ℍ) (inducingFunctorData ℍ)).toMonoidal
@[simp] lemma forget_ε (ℍ : HopfBrace C) : Functor.LaxMonoidal.ε (forget ℍ) = 𝟙 (𝟙_ C) := rfl
@[simp] lemma forget_η (ℍ : HopfBrace C) : Functor.OplaxMonoidal.η (forget ℍ) = 𝟙 (𝟙_ C) := rfl
@[simp] lemma forget_μ (ℍ : HopfBrace C) (M N : BraceModCC ℍ) :
    Functor.LaxMonoidal.μ (forget ℍ) M N = 𝟙 (M.X ⊗ N.X) := rfl
@[simp] lemma forget_δ (ℍ : HopfBrace C) (M N : BraceModCC ℍ) :
    Functor.OplaxMonoidal.δ (forget ℍ) M N = 𝟙 (M.X ⊗ N.X) := rfl

/-- Definitional consistency and diamond-free check for `BraceModCC` monoidal operations. -/
theorem monoidal_tensor_ofTrivial_check (H : C) [HopfObj H] (M N : Mod C H) :
    (𝟙_ (BraceModCC (HopfBrace.trivial H))).X = 𝟙_ C ∧
      (ofTrivial H M ⊗ ofTrivial H N).X = M.X ⊗ N.X ∧
      (instMonoidalCategory (HopfBrace.trivial H)).toMonoidalCategoryStruct =
        instMonoidalCategoryStruct (HopfBrace.trivial H) := ⟨rfl, rfl, rfl⟩
end BraceModCC
end TensorObjSymmetric
end Papers.arxiv_2603_22932
