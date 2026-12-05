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

public import PaperLib.CategoryTheory.Monoidal.Hopf.SmashDoiHopf
public import PaperLib.CategoryTheory.Monoidal.Hopf.SmashHopf
public import Papers.arxiv_2603_22932.BraceModules

/-!
# Smash Product and Doi--Hopf Equivalences for Hopf Brace Modules

This module formalizes Section 3 (lines 816–960) of `arXiv:2603.22932v1` in a non-strict braided
or symmetric monoidal category `C`, proved under standard Lean axioms:

1. **The smash product algebra `H₁ ♯ H₂` (`braceSmashMon`, `braceSmashInl`, `braceSmashInr`)**:
   the smash product monoid object on `ℍ.X ⊗ ℍ.X` induced by the left `H₂`-module algebra
   `(H₁, Γ'_{H₁})`, together with its unit, multiplication, distributive law, and factor
   inclusions.
2. **Module equivalence criterion (Theorem 3.8)**:
   `braceSmashAction`, `braceSmashModObjOfCompat`, `isBraceModCompat_of_smashModObj`, and
   `isBraceModCompat_iff_isModObj_smash`.
3. **Category isomorphisms (Lemmas 3.9–3.10 and Theorem 3.11)**:
   inverse functors `braceModToSmashMod` (`F`) and `smashModToBraceMod` (`G`), strict category
   isomorphisms `braceModIsoSmashMod` and `braceActIsoSmashMod`, and categorical equivalence
   `braceModEquivSmashMod`.
4. **Profinite Doi--Hopf and Hopf smash corollaries (Corollary 3.12)**:
   for symmetric `C` with `[HasRightDual ℍ.X]`, `braceRightDualComodObj`,
   `isRightComodAlgebra_braceRightDualComodObj`, `braceModIsoDoiHopfMod`, and
   `braceModEquivDoiHopfMod`; under `[IsInCocommClass ℍ.gammaPrime]`, `braceSmashHopf` and
   `braceModIsoSmashHopfMod`.

## Source correspondence & errata

* `Modules_over_Hopf_braces.tex` (`arXiv:2603.22932v1`,
  Section 3, lines 816–960). Source discrepancies: None.
-/

public section

universe v u

namespace Papers.arxiv_2603_22932

open CategoryTheory MonoidalCategory MonObj ComonObj HopfObj
open scoped ModObj MonoidalLeftAction

section SmashAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-! ### 1. The Smash Product Algebra `H₁ ♯ H₂` -/

/-- Smash product monoid structure `MonObj (ℍ.X ⊗ ℍ.X)` for `H₁ ♯ H₂` induced by the left
`H₂`-module algebra `(H₁, Γ'_{H₁})`. -/
@[expose, instance_reducible]
def braceSmashMonObj (ℍ : HopfBrace C) : MonObj (ℍ.X ⊗ ℍ.X) :=
  @smashMonObj C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime

/-- Bundled smash product monoid `H₁ ♯ H₂` in `Mon C`. -/
@[expose]
def braceSmashMon (ℍ : HopfBrace C) : Mon C :=
  @Mon.mk C _ _ (ℍ.X ⊗ ℍ.X) (braceSmashMonObj ℍ)

/-- Expansion of the smash distributive law `Ψ^{H₂}_{H₁}` for `(H₁, Γ'_{H₁})`. -/
@[simp] lemma braceSmashDistLaw_eq (ℍ : HopfBrace C) :
    @smashDistLawOf C _ _ _ ℍ.X ℍ.X ℍ.bimon₂.toComonObj ℍ.gammaPrime =
      (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gammaPrime ▷ ℍ.X) := by
  rw [smashDistLawOf_def, ℍ.hopf₂_comul]

/-- Underlying object of `braceSmashMon ℍ` is `ℍ.X ⊗ ℍ.X`. -/
@[simp] lemma braceSmashMon_X (ℍ : HopfBrace C) :
    (braceSmashMon ℍ).X = ℍ.X ⊗ ℍ.X := rfl

/-- Unit of `braceSmashMonObj ℍ`. -/
lemma braceSmashMonObj_one (ℍ : HopfBrace C) :
    (braceSmashMonObj ℍ).one = (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₂) := rfl

/-- Multiplication of `braceSmashMonObj ℍ`. -/
@[reassoc] lemma braceSmashMonObj_mul (ℍ : HopfBrace C) :
    (braceSmashMonObj ℍ).mul =
      (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).hom ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).inv) ≫
        (ℍ.X ◁ (@smashDistLaw C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.gammaPrimeModObj ▷ ℍ.X)) ≫
        (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫
        (ℍ.mul₁ ⊗ₘ ℍ.mul₂) := rfl

/-- Unit of `(braceSmashMon ℍ).X`. -/
@[simp] lemma braceSmashMon_one (ℍ : HopfBrace C) :
    @MonObj.one C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon =
      (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₂) := rfl

/-- Multiplication of `(braceSmashMon ℍ).X`. -/
@[reassoc (attr := simp)] lemma braceSmashMon_mul (ℍ : HopfBrace C) :
    @MonObj.mul C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon =
      (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).hom ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).inv) ≫
        (ℍ.X ◁ (@smashDistLaw C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.gammaPrimeModObj ▷ ℍ.X)) ≫
        (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫
        (ℍ.mul₁ ⊗ₘ ℍ.mul₂) := rfl

/-- Left factor inclusion `H₁ ⟶ (braceSmashMon ℍ).X` (`h ↦ h ⊗ η₂`). -/
@[expose]
def braceSmashInl (ℍ : HopfBrace C) : ℍ.X ⟶ (braceSmashMon ℍ).X :=
  @smashInl C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime

/-- Right factor inclusion `H₂ ⟶ (braceSmashMon ℍ).X` (`h ↦ η₁ ⊗ h`). -/
@[expose]
def braceSmashInr (ℍ : HopfBrace C) : ℍ.X ⟶ (braceSmashMon ℍ).X :=
  @smashInr C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime

/-- Definitional unfolding of `braceSmashInl`. -/
lemma braceSmashInl_def (ℍ : HopfBrace C) :
    braceSmashInl ℍ = (ρ_ ℍ.X).inv ≫ (ℍ.X ◁ ℍ.one₂) := rfl

/-- Definitional unfolding of `braceSmashInr`. -/
lemma braceSmashInr_def (ℍ : HopfBrace C) :
    braceSmashInr ℍ = (λ_ ℍ.X).inv ≫ (ℍ.one₁ ▷ ℍ.X) := rfl

/-- `braceSmashInl ℍ` preserves the monoid unit. -/
@[reassoc (attr := simp)] lemma one_braceSmashInl (ℍ : HopfBrace C) :
    ℍ.one₁ ≫ braceSmashInl ℍ =
      @MonObj.one C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon :=
  @one_smashInl C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime

/-- `braceSmashInr ℍ` preserves the monoid unit. -/
@[reassoc (attr := simp)] lemma one_braceSmashInr (ℍ : HopfBrace C) :
    ℍ.one₂ ≫ braceSmashInr ℍ =
      @MonObj.one C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon :=
  @one_smashInr C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime

/-- `braceSmashInl ℍ` preserves multiplication. -/
@[reassoc] lemma braceSmashInl_mul (ℍ : HopfBrace C) :
    (braceSmashInl ℍ ⊗ₘ braceSmashInl ℍ) ≫
        @MonObj.mul C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon =
      ℍ.mul₁ ≫ braceSmashInl ℍ :=
  @smashInl_mul C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime

/-- `braceSmashInr ℍ` preserves multiplication. -/
@[reassoc] lemma braceSmashInr_mul (ℍ : HopfBrace C) :
    (braceSmashInr ℍ ⊗ₘ braceSmashInr ℍ) ≫
        @MonObj.mul C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon =
      ℍ.mul₂ ≫ braceSmashInr ℍ :=
  @smashInr_mul C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime

/-- Multiplying `braceSmashInl ℍ` on the left and `braceSmashInr ℍ` on the right recovers `𝟙`. -/
@[reassoc] theorem braceSmashInl_tensor_braceSmashInr_mul (ℍ : HopfBrace C) :
    (braceSmashInl ℍ ⊗ₘ braceSmashInr ℍ) ≫
        @MonObj.mul C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon =
      𝟙 (braceSmashMon ℍ).X :=
  @smashInl_tensor_smashInr_mul C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj
    ℍ.isLeftModAlgebra_gammaPrime

/-- Multiplying `braceSmashInr ℍ` on the left and `braceSmashInl ℍ` on the right recovers
`Ψ^{H₂}_{H₁}`. -/
@[reassoc] theorem braceSmashInr_tensor_braceSmashInl_mul (ℍ : HopfBrace C) :
    (braceSmashInr ℍ ⊗ₘ braceSmashInl ℍ) ≫
        @MonObj.mul C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon =
      (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gammaPrime ▷ ℍ.X) := by
  have h := @smashInr_tensor_smashInl_mul C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj
    ℍ.isLeftModAlgebra_gammaPrime
  change (braceSmashInr ℍ ⊗ₘ braceSmashInl ℍ) ≫
      @MonObj.mul C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon =
    @smashDistLaw C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.gammaPrimeModObj at h
  rw [h]
  exact braceSmashDistLaw_eq ℍ

end SmashAlgebra

section EquivalenceCriterion

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-! ### 2. Theorem 3.8: Module Equivalence Criterion -/

/-- Combined action `φ_M := φ₁ ∘ (H ⊗ φ₂) : (braceSmashMon ℍ).X ⊗ M ⟶ M` induced by
`φ₁, φ₂ : ℍ.X ⊗ M ⟶ M`. -/
@[expose]
def braceSmashAction (ℍ : HopfBrace C) (M : C) (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) :
    (braceSmashMon ℍ).X ⊗ M ⟶ M :=
  smashCombineAction ℍ.X ℍ.X M φ₁ φ₂

/-- Definitional unfolding of `braceSmashAction`. -/
lemma braceSmashAction_def (ℍ : HopfBrace C) (M : C) (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) :
    braceSmashAction ℍ M φ₁ φ₂ = (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ φ₂) ≫ φ₁ := rfl

/-- Restricting `braceSmashAction ℍ M φ₁ φ₂` along `braceSmashInl ℍ` recovers `φ₁` whenever
`φ₂` is left unital with respect to `ℍ.one₂`. -/
@[reassoc, simp] lemma braceSmashInl_braceSmashAction (ℍ : HopfBrace C) (M : C)
    (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) (h₂ : (ℍ.one₂ ▷ M) ≫ φ₂ = (λ_ M).hom) :
    (braceSmashInl ℍ ▷ M) ≫ braceSmashAction ℍ M φ₁ φ₂ = φ₁ := by
  change (((ρ_ ℍ.X).inv ≫ (ℍ.X ◁ ℍ.one₂)) ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ φ₂) ≫ φ₁ = φ₁
  rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h₂]
  have htri : ((ρ_ ℍ.X).inv ▷ M) ≫ (α_ ℍ.X (𝟙_ C) M).hom ≫ (ℍ.X ◁ (λ_ M).hom) =
      𝟙 (ℍ.X ⊗ M) := by monoidal
  rw [reassoc_of% htri]

/-- Restricting `braceSmashAction ℍ M φ₁ φ₂` along `braceSmashInr ℍ` recovers `φ₂` whenever
`φ₁` is left unital with respect to `ℍ.one₁`. -/
@[reassoc, simp] lemma braceSmashInr_braceSmashAction (ℍ : HopfBrace C) (M : C)
    (φ₁ φ₂ : ℍ.X ⊗ M ⟶ M) (h₁ : (ℍ.one₁ ▷ M) ≫ φ₁ = (λ_ M).hom) :
    (braceSmashInr ℍ ▷ M) ≫ braceSmashAction ℍ M φ₁ φ₂ = φ₂ := by
  change (((λ_ ℍ.X).inv ≫ (ℍ.one₁ ▷ ℍ.X)) ▷ M) ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.X ◁ φ₂) ≫ φ₁ = φ₂
  rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc, h₁,
    leftUnitor_naturality]
  have htri : ((λ_ ℍ.X).inv ▷ M) ≫ (α_ (𝟙_ C) ℍ.X M).hom ≫ (λ_ (ℍ.X ⊗ M)).hom =
      𝟙 (ℍ.X ⊗ M) := by monoidal
  rw [reassoc_of% htri]

/-- Left `(braceSmashMon ℍ).X`-module structure on `M` constructed from compatible left `H₁`- and
`H₂`-module structures `(mod₁, mod₂)`. -/
@[expose, instance_reducible]
def braceSmashModObjOfCompat (ℍ : HopfBrace C) (M : C)
    (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M) (mod₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ M)
    (hcompat : IsBraceModCompat ℍ M mod₁.smul mod₂.smul) :
    @ModObj C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon M :=
  @smashCombineModObj C _ _ _ ℍ.X ℍ.X M ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj
    ℍ.isLeftModAlgebra_gammaPrime mod₁ mod₂ <| by
      have h := (isBraceModCompat_iff_gammaPrime ℍ M mod₁ mod₂.smul).mp hcompat
      simpa only [ℍ.hopf₂_comul, ℍ.gammaPrimeModObj_smul] using h

/-- Underlying scalar action of `braceSmashModObjOfCompat`. -/
@[simp] lemma braceSmashModObjOfCompat_smul (ℍ : HopfBrace C) (M : C)
    (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M) (mod₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ M)
    (hcompat : IsBraceModCompat ℍ M mod₁.smul mod₂.smul) :
    (@ModObj.smul C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon M
      (braceSmashModObjOfCompat ℍ M mod₁ mod₂ hcompat)) =
      braceSmashAction ℍ M mod₁.smul mod₂.smul := rfl

/-- Converse direction of Theorem 3.8: if `braceSmashAction ℍ M mod₁.smul mod₂.smul` underlies
a left `(braceSmashMon ℍ).X`-module structure on `M`, then `mod₁` and `mod₂` satisfy
`IsBraceModCompat`. -/
theorem isBraceModCompat_of_smashModObj (ℍ : HopfBrace C) (M : C)
    (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M) (mod₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ M)
    (m : @ModObj C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon M)
    (hm : m.smul = braceSmashAction ℍ M mod₁.smul mod₂.smul) :
    IsBraceModCompat ℍ M mod₁.smul mod₂.smul := by
  rw [isBraceModCompat_iff_gammaPrime]
  have hc := @smashRestrict_smul_compat C _ _ _ ℍ.X ℍ.X M ℍ.bimon₂ ℍ.mon₁
    ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime m
  have hA : @smashRestrictActionA C _ _ _ ℍ.X ℍ.X M ℍ.bimon₂ ℍ.mon₁
      ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime m = mod₁.smul := by
    change (braceSmashInl ℍ ▷ M) ≫ m.smul = mod₁.smul
    rw [hm, braceSmashInl_braceSmashAction ℍ M mod₁.smul mod₂.smul
      (@ModObj.one_smul_self C _ _ ℍ.X ℍ.mon₂ M mod₂)]
  have hB : @smashRestrictActionB C _ _ _ ℍ.X ℍ.X M ℍ.bimon₂ ℍ.mon₁
      ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime m = mod₂.smul := by
    change (braceSmashInr ℍ ▷ M) ≫ m.smul = mod₂.smul
    rw [hm, braceSmashInr_braceSmashAction ℍ M mod₁.smul mod₂.smul
      (@ModObj.one_smul_self C _ _ ℍ.X ℍ.mon₁ M mod₁)]
  simpa only [hA, hB, ℍ.hopf₂_comul, ℍ.gammaPrimeModObj_smul] using hc

/-- Theorem 3.8: given left `H₁`- and `H₂`-module structures
`mod₁` and `mod₂` on `M`, `(M, mod₁, mod₂)` satisfies `IsBraceModCompat` if and only if
`braceSmashAction ℍ M mod₁.smul mod₂.smul` gives a left `(braceSmashMon ℍ).X`-module structure
on `M`. -/
theorem isBraceModCompat_iff_isModObj_smash (ℍ : HopfBrace C) (M : C)
    (mod₁ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₁ M) (mod₂ : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ M) :
    IsBraceModCompat ℍ M mod₁.smul mod₂.smul ↔
      ∃ (m : @ModObj C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon M),
        m.smul = braceSmashAction ℍ M mod₁.smul mod₂.smul :=
  ⟨fun h ↦ ⟨braceSmashModObjOfCompat ℍ M mod₁ mod₂ h, rfl⟩,
    fun ⟨m, hm⟩ ↦ isBraceModCompat_of_smashModObj ℍ M mod₁ mod₂ m hm⟩

end EquivalenceCriterion

section CategoryIsomorphism

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-! ### 3. Lemmas 3.9–3.10 and Theorem 3.11: Category Isomorphisms -/

/-- Lemma 3.9: the functor `F : BraceMod ℍ ⥤ Mod C (braceSmashMon ℍ).X` sending
`(M, φ₁, φ₂)` to `(M, braceSmashAction ℍ M φ₁ φ₂)` and acting as the identity on morphisms. -/
@[expose]
def braceModToSmashMod (ℍ : HopfBrace C) :
    BraceMod ℍ ⥤ @Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon where
  obj M :=
    let _ : ModObj (braceSmashMon ℍ).X M.X :=
      braceSmashModObjOfCompat ℍ M.X M.mod₁ M.mod₂ M.compat
    ⟨M.X⟩
  map {M N} f :=
    let _ : ModObj (braceSmashMon ℍ).X M.X :=
      braceSmashModObjOfCompat ℍ M.X M.mod₁ M.mod₂ M.compat
    let _ : ModObj (braceSmashMon ℍ).X N.X :=
      braceSmashModObjOfCompat ℍ N.X N.mod₁ N.mod₂ N.compat
    let _ : @IsModHom C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon M.X N.X _ _ f.hom :=
      ⟨by
        change ((α_ ℍ.X ℍ.X M.X).hom ≫ (ℍ.X ◁ M.smul₂) ≫ M.smul₁) ≫ f.hom =
          ((ℍ.X ⊗ ℍ.X) ◁ f.hom) ≫ (α_ ℍ.X ℍ.X N.X).hom ≫ (ℍ.X ◁ N.smul₂) ≫ N.smul₁
        rw [Category.assoc, Category.assoc, BraceMod.smul₁_hom f, ← whiskerLeft_comp_assoc,
          BraceMod.smul₂_hom f, whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]⟩
    ⟨f.hom⟩

@[simp] lemma braceModToSmashMod_obj_X (ℍ : HopfBrace C) (M : BraceMod ℍ) :
    ((braceModToSmashMod ℍ).obj M).X = M.X := rfl

@[simp] lemma braceModToSmashMod_obj_smul (ℍ : HopfBrace C) (M : BraceMod ℍ) :
    ((braceModToSmashMod ℍ).obj M).mod.smul = braceSmashAction ℍ M.X M.smul₁ M.smul₂ := rfl

@[simp] lemma braceModToSmashMod_map_hom (ℍ : HopfBrace C) {M N : BraceMod ℍ} (f : M ⟶ N) :
    ((braceModToSmashMod ℍ).map f).hom = f.hom := rfl

/-- Lemma 3.10: the functor `G : Mod C (braceSmashMon ℍ).X ⥤ BraceMod ℍ` restricting a left
`H₁ ♯ H₂`-action along `braceSmashInl ℍ` and `braceSmashInr ℍ`, acting as the identity on
morphisms. -/
@[expose]
def smashModToBraceMod (ℍ : HopfBrace C) :
    @Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon ⥤ BraceMod ℍ where
  obj M :=
    { X := M.X
      mod₁ := @smashRestrictModA C _ _ _ ℍ.X ℍ.X M.X ℍ.bimon₂ ℍ.mon₁
        ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime M.mod
      mod₂ := @smashRestrictModB C _ _ _ ℍ.X ℍ.X M.X ℍ.bimon₂ ℍ.mon₁
        ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime M.mod
      compat := by
        rw [isBraceModCompat_iff_gammaPrime]
        have hc := @smashRestrict_smul_compat C _ _ _ ℍ.X ℍ.X M.X ℍ.bimon₂ ℍ.mon₁
          ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime M.mod
        rw [ℍ.hopf₂_comul, ℍ.gammaPrimeModObj_smul] at hc
        exact hc }
  map {M N} f :=
    let m₁ := @smashRestrictModA C _ _ _ ℍ.X ℍ.X M.X ℍ.bimon₂ ℍ.mon₁
      ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime M.mod
    let n₁ := @smashRestrictModA C _ _ _ ℍ.X ℍ.X N.X ℍ.bimon₂ ℍ.mon₁
      ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime N.mod
    let m₂ := @smashRestrictModB C _ _ _ ℍ.X ℍ.X M.X ℍ.bimon₂ ℍ.mon₁
      ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime M.mod
    let n₂ := @smashRestrictModB C _ _ _ ℍ.X ℍ.X N.X ℍ.bimon₂ ℍ.mon₁
      ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime N.mod
    have hf : M.mod.smul ≫ f.hom = ((braceSmashMon ℍ).X ◁ f.hom) ≫ N.mod.smul := by
      have h := @IsModHom.smul_hom C _ _ C _ _ (braceSmashMon ℍ).X
        (braceSmashMon ℍ).mon M.X N.X M.mod N.mod f.hom f.isModHom
      simpa only [selfLeftAction_actionHomRight] using h
    { hom := f.hom
      isModHom₁ := @IsModHom.mk C _ _ C _ _ ℍ.X ℍ.mon₁ M.X N.X m₁ n₁ f.hom (by
        change ((braceSmashInl ℍ ▷ M.X) ≫ M.mod.smul) ≫ f.hom =
          (ℍ.X ◁ f.hom) ≫ (braceSmashInl ℍ ▷ N.X) ≫ N.mod.smul
        rw [Category.assoc, hf, whisker_exchange_assoc])
      isModHom₂ := @IsModHom.mk C _ _ C _ _ ℍ.X ℍ.mon₂ M.X N.X m₂ n₂ f.hom (by
        change ((braceSmashInr ℍ ▷ M.X) ≫ M.mod.smul) ≫ f.hom =
          (ℍ.X ◁ f.hom) ≫ (braceSmashInr ℍ ▷ N.X) ≫ N.mod.smul
        rw [Category.assoc, hf, whisker_exchange_assoc]) }
  map_id _ := BraceMod.hom_ext rfl
  map_comp _ _ := BraceMod.hom_ext rfl

@[simp] lemma smashModToBraceMod_obj_X (ℍ : HopfBrace C)
    (M : @Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon) :
    ((smashModToBraceMod ℍ).obj M).X = M.X := rfl

@[simp] lemma smashModToBraceMod_obj_smul₁ (ℍ : HopfBrace C)
    (M : @Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon) :
    ((smashModToBraceMod ℍ).obj M).smul₁ = (braceSmashInl ℍ ▷ M.X) ≫ M.mod.smul := rfl

@[simp] lemma smashModToBraceMod_obj_smul₂ (ℍ : HopfBrace C)
    (M : @Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon) :
    ((smashModToBraceMod ℍ).obj M).smul₂ = (braceSmashInr ℍ ▷ M.X) ≫ M.mod.smul := rfl

@[simp] lemma smashModToBraceMod_map_hom (ℍ : HopfBrace C)
    {M N : @Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon} (f : M ⟶ N) :
    ((smashModToBraceMod ℍ).map f).hom = f.hom := rfl

omit [BraidedCategory C] in
private lemma mod_eq_of_smul_eq {R : C} [MonObj R] {M₁ M₂ : Mod C R}
    (hX : M₁.X = M₂.X) (hsmul : M₁.mod.smul ≫ eqToHom hX = (R ◁ eqToHom hX) ≫ M₂.mod.smul) :
    M₁ = M₂ := by
  cases M₁
  cases M₂
  dsimp only at hX
  subst hX
  simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp, Category.comp_id] at hsmul
  congr 1
  exact ModObj.ext _ _ hsmul

omit [BraidedCategory C] in
private lemma mod_eqToHom_hom {R : C} [MonObj R] {M₁ M₂ : Mod C R} (h : M₁ = M₂) :
    (eqToHom h).hom = eqToHom (congrArg Mod.X h) := by
  subst h; rfl

/-- Composition `braceModToSmashMod ℍ ⋙ smashModToBraceMod ℍ` is strictly equal to the
identity functor on `BraceMod ℍ`. -/
theorem braceModToSmashMod_comp_smashModToBraceMod (ℍ : HopfBrace C) :
    braceModToSmashMod ℍ ⋙ smashModToBraceMod ℍ = 𝟭 (BraceMod ℍ) := by
  have hobj : ∀ M : BraceMod ℍ,
      (braceModToSmashMod ℍ ⋙ smashModToBraceMod ℍ).obj M = M := fun M ↦ by
    refine BraceMod.ext_smul rfl ?_ ?_
    · change ((braceSmashInl ℍ ▷ M.X) ≫ braceSmashAction ℍ M.X M.smul₁ M.smul₂) ≫
          eqToHom (rfl : M.X = M.X) = (ℍ.X ◁ eqToHom (rfl : M.X = M.X)) ≫ M.smul₁
      simp only [eqToHom_refl, Category.comp_id, whiskerLeft_id, Category.id_comp]
      exact braceSmashInl_braceSmashAction ℍ M.X M.smul₁ M.smul₂ M.one₂_smul₂
    · change ((braceSmashInr ℍ ▷ M.X) ≫ braceSmashAction ℍ M.X M.smul₁ M.smul₂) ≫
          eqToHom (rfl : M.X = M.X) = (ℍ.X ◁ eqToHom (rfl : M.X = M.X)) ≫ M.smul₂
      simp only [eqToHom_refl, Category.comp_id, whiskerLeft_id, Category.id_comp]
      exact braceSmashInr_braceSmashAction ℍ M.X M.smul₁ M.smul₂ M.one₁_smul₁
  refine CategoryTheory.Functor.ext hobj (fun M N f ↦ ?_)
  apply BraceMod.hom_ext
  rw [BraceMod.comp_hom, BraceMod.comp_hom, BraceMod.eqToHom_hom, BraceMod.eqToHom_hom]
  change f.hom = eqToHom (rfl : M.X = M.X) ≫ f.hom ≫ eqToHom (rfl : N.X = N.X)
  simp

/-- Composition `smashModToBraceMod ℍ ⋙ braceModToSmashMod ℍ` is strictly equal to the
identity functor on `@Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon`. -/
theorem smashModToBraceMod_comp_braceModToSmashMod (ℍ : HopfBrace C) :
    smashModToBraceMod ℍ ⋙ braceModToSmashMod ℍ =
      𝟭 (@Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon) := by
  have hobj : ∀ M : @Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon,
      (smashModToBraceMod ℍ ⋙ braceModToSmashMod ℍ).obj M = M := fun M ↦ by
    refine mod_eq_of_smul_eq rfl ?_
    change smashCombineAction ℍ.X ℍ.X M.X
        (@smashRestrictActionA C _ _ _ ℍ.X ℍ.X M.X ℍ.bimon₂ ℍ.mon₁
          ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime M.mod)
        (@smashRestrictActionB C _ _ _ ℍ.X ℍ.X M.X ℍ.bimon₂ ℍ.mon₁
          ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime M.mod) ≫
        eqToHom (rfl : M.X = M.X) =
      ((braceSmashMon ℍ).X ◁ eqToHom (rfl : M.X = M.X)) ≫ M.mod.smul
    simp only [eqToHom_refl, Category.comp_id, whiskerLeft_id, Category.id_comp]
    exact @smashCombineAction_smashRestrict C _ _ _ ℍ.X ℍ.X M.X ℍ.bimon₂ ℍ.mon₁
      ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime M.mod
  refine CategoryTheory.Functor.ext hobj (fun M N f ↦ ?_)
  apply Mod.hom_ext
  rw [Mod.comp_hom', Mod.comp_hom', mod_eqToHom_hom, mod_eqToHom_hom]
  change f.hom = eqToHom (rfl : M.X = M.X) ≫ f.hom ≫ eqToHom (rfl : N.X = N.X)
  simp

/-- Theorem 3.11: strict isomorphism in `Cat` between `BraceMod ℍ` and
modules over the smash product algebra `H₁ ♯ H₂`. -/
@[expose]
def braceModIsoSmashMod (ℍ : HopfBrace C) :
    Cat.of (BraceMod ℍ) ≅
      Cat.of (@Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon) where
  hom := (braceModToSmashMod ℍ).toCatHom
  inv := (smashModToBraceMod ℍ).toCatHom
  hom_inv_id := Cat.ext (braceModToSmashMod_comp_smashModToBraceMod ℍ)
  inv_hom_id := Cat.ext (smashModToBraceMod_comp_braceModToSmashMod ℍ)

@[simp] lemma braceModIsoSmashMod_hom_toFunctor (ℍ : HopfBrace C) :
    (braceModIsoSmashMod ℍ).hom.toFunctor = braceModToSmashMod ℍ := rfl

@[simp] lemma braceModIsoSmashMod_inv_toFunctor (ℍ : HopfBrace C) :
    (braceModIsoSmashMod ℍ).inv.toFunctor = smashModToBraceMod ℍ := rfl

/-- Categorical equivalence `BraceMod ℍ ≌ Mod C (braceSmashMon ℍ).X` induced by
`braceModIsoSmashMod`. -/
@[expose]
noncomputable def braceModEquivSmashMod (ℍ : HopfBrace C) :
    BraceMod ℍ ≌ @Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon :=
  Cat.equivOfIso (braceModIsoSmashMod ℍ)

@[simp] lemma braceModEquivSmashMod_functor (ℍ : HopfBrace C) :
    (braceModEquivSmashMod ℍ).functor = braceModToSmashMod ℍ := rfl

@[simp] lemma braceModEquivSmashMod_inverse (ℍ : HopfBrace C) :
    (braceModEquivSmashMod ℍ).inverse = smashModToBraceMod ℍ := rfl

/-- Strict isomorphism in `Cat` between left `ℍ`-actions `BraceAct ℍ` and modules over the
smash product algebra `H₁ ♯ H₂`, obtained by composing `braceActIsoBraceMod` and
`braceModIsoSmashMod`. -/
@[expose]
noncomputable def braceActIsoSmashMod (ℍ : HopfBrace C) :
    Cat.of (BraceAct ℍ) ≅
      Cat.of (@Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon) :=
  (braceActIsoBraceMod ℍ).trans (braceModIsoSmashMod ℍ)

@[simp] lemma braceActIsoSmashMod_hom_toFunctor (ℍ : HopfBrace C) :
    (braceActIsoSmashMod ℍ).hom.toFunctor =
      braceActToBraceMod ℍ ⋙ braceModToSmashMod ℍ := rfl

@[simp] lemma braceActIsoSmashMod_inv_toFunctor (ℍ : HopfBrace C) :
    (braceActIsoSmashMod ℍ).inv.toFunctor =
      smashModToBraceMod ℍ ⋙ braceModToBraceAct ℍ := rfl

/-- Categorical equivalence `BraceAct ℍ ≌ Mod C (braceSmashMon ℍ).X`. -/
@[expose]
noncomputable def braceActEquivSmashMod (ℍ : HopfBrace C) :
    BraceAct ℍ ≌ @Mod C _ _ C _ _ (braceSmashMon ℍ).X (braceSmashMon ℍ).mon :=
  Cat.equivOfIso (braceActIsoSmashMod ℍ)

@[simp] lemma braceActEquivSmashMod_functor (ℍ : HopfBrace C) :
    (braceActEquivSmashMod ℍ).functor =
      braceActToBraceMod ℍ ⋙ braceModToSmashMod ℍ := rfl

@[simp] lemma braceActEquivSmashMod_inverse (ℍ : HopfBrace C) :
    (braceActEquivSmashMod ℍ).inverse =
      smashModToBraceMod ℍ ⋙ braceModToBraceAct ℍ := rfl

end CategoryIsomorphism

section SymmetricCorollaries

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]

/-! ### 4. Corollary 3.12 and Smash Product Hopf Structure -/

/-- Right `H₂*`-comodule structure on `ℍ.X` dual to `ℍ.gammaPrimeModObj` when `ℍ.X` admits a
right dual `ℍ.Xᘁ`. -/
@[expose, instance_reducible]
def braceRightDualComodObj (ℍ : HopfBrace C) [HasRightDual ℍ.X] :
    @RightComodObj C _ _ (ℍ.Xᘁ)
      (@dualHopfObj C _ _ _ ℍ.X (ℍ.Xᘁ) ℍ.hopf₂ _).toComonObj ℍ.X :=
  @dualRightComodObj C _ _ _ ℍ.X (ℍ.Xᘁ) ℍ.X ℍ.hopf₂ _ ℍ.gammaPrimeModObj

/-- Coaction morphism of `braceRightDualComodObj ℍ`. -/
lemma braceRightDualComodObj_coaction (ℍ : HopfBrace C) [HasRightDual ℍ.X] :
    (braceRightDualComodObj ℍ).coaction =
      dualCoactionOfAction ℍ.X (ℍ.Xᘁ) ℍ.X ℍ.gammaPrime := rfl

/-- When `ℍ.X` admits a right dual `ℍ.Xᘁ`, `H₁ = (ℍ.X, ℍ.mon₁)` is a right `H₂*`-comodule
algebra under `braceRightDualComodObj ℍ`. -/
theorem isRightComodAlgebra_braceRightDualComodObj (ℍ : HopfBrace C) [HasRightDual ℍ.X] :
    let _ := ℍ.hopf₂
    @IsRightComodAlgebra C _ _ _ (ℍ.Xᘁ) ℍ.X (dualHopfObj ℍ.X (ℍ.Xᘁ)).toBimonObj
      ℍ.mon₁ (braceRightDualComodObj ℍ) :=
  @isRightComodAlgebra_dualRightComodObj C _ _ _ ℍ.X (ℍ.Xᘁ) ℍ.X ℍ.hopf₂ _
    ℍ.mon₁ ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime

/-- Corollary 3.12: for a profinite Hopf brace `ℍ` (`[HasRightDual ℍ.X]`),
`BraceMod ℍ` is strictly isomorphic in `Cat` to the category of left-right
`(H₁, H₂*)`-Doi--Hopf modules. -/
@[expose]
noncomputable def braceModIsoDoiHopfMod (ℍ : HopfBrace C) [HasRightDual ℍ.X] :
    Cat.of (BraceMod ℍ) ≅
      Cat.of (@DoiHopfMod C _ _ _ (ℍ.Xᘁ) ℍ.X
        (let _ := ℍ.hopf₂; (dualHopfObj ℍ.X (ℍ.Xᘁ)).toBimonObj)
        ℍ.mon₁ (braceRightDualComodObj ℍ)) :=
  (braceModIsoSmashMod ℍ).trans
    (@smashModIsoDoiHopfModRightDual C _ _ _ ℍ.X ℍ.X ℍ.hopf₂ _ ℍ.mon₁
      ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime)

@[simp] lemma braceModIsoDoiHopfMod_hom_toFunctor (ℍ : HopfBrace C) [HasRightDual ℍ.X] :
    (braceModIsoDoiHopfMod ℍ).hom.toFunctor =
      braceModToSmashMod ℍ ⋙
        @smashToDoiHopfFunctor C _ _ _ ℍ.X (ℍ.Xᘁ) ℍ.X ℍ.hopf₂ _ ℍ.mon₁
          ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime := rfl

@[simp] lemma braceModIsoDoiHopfMod_inv_toFunctor (ℍ : HopfBrace C) [HasRightDual ℍ.X] :
    (braceModIsoDoiHopfMod ℍ).inv.toFunctor =
      (@doiHopfToSmashFunctor C _ _ _ ℍ.X (ℍ.Xᘁ) ℍ.X ℍ.hopf₂ _ ℍ.mon₁
          ℍ.gammaPrimeModObj ℍ.isLeftModAlgebra_gammaPrime) ⋙
        smashModToBraceMod ℍ := rfl

/-- Categorical equivalence between `BraceMod ℍ` and left-right `(H₁, H₂*)`-Doi--Hopf modules
for a profinite Hopf brace `ℍ`. -/
@[expose]
noncomputable def braceModEquivDoiHopfMod (ℍ : HopfBrace C) [HasRightDual ℍ.X] :
    BraceMod ℍ ≌
      @DoiHopfMod C _ _ _ (ℍ.Xᘁ) ℍ.X
        (let _ := ℍ.hopf₂; (dualHopfObj ℍ.X (ℍ.Xᘁ)).toBimonObj)
        ℍ.mon₁ (braceRightDualComodObj ℍ) :=
  Cat.equivOfIso (braceModIsoDoiHopfMod ℍ)

@[simp] lemma braceModEquivDoiHopfMod_functor (ℍ : HopfBrace C) [HasRightDual ℍ.X] :
    (braceModEquivDoiHopfMod ℍ).functor = (braceModIsoDoiHopfMod ℍ).hom.toFunctor := rfl

@[simp] lemma braceModEquivDoiHopfMod_inverse (ℍ : HopfBrace C) [HasRightDual ℍ.X] :
    (braceModEquivDoiHopfMod ℍ).inverse = (braceModIsoDoiHopfMod ℍ).inv.toFunctor := rfl

/-- Smash product Hopf object structure `HopfObj (ℍ.X ⊗ ℍ.X)` on `H₁ ♯ H₂` when `ℍ.gammaPrime`
lies in the cocommutativity class of `H₂`. -/
@[expose, instance_reducible]
def braceSmashHopfObj (ℍ : HopfBrace C) [hc : IsInCocommClass ℍ.gammaPrime] :
    HopfObj (ℍ.X ⊗ ℍ.X) :=
  have hcocomm : @IsInCocommClass C _ _ _ ℍ.X ℍ.X ℍ.hopf₂.toComonObj ℍ.gammaPrimeModObj.smul :=
    @IsInCocommClass.mk C _ _ _ ℍ.X ℍ.X ℍ.hopf₂.toComonObj ℍ.gammaPrimeModObj.smul <| by
      have h := @IsInCocommClass.cocomm_smul C _ _ _ ℍ.X ℍ.X ℍ.comon ℍ.gammaPrime hc
      simpa only [ℍ.hopf₂_comul, ℍ.gammaPrimeModObj_smul] using h
  have hcoalg : @IsLeftModCoalgebra C _ _ _ ℍ.X ℍ.X ℍ.hopf₂.toBimonObj ℍ.hopf₁.toComonObj
      ℍ.gammaPrimeModObj := by
    have hmc := ℍ.isLeftModCoalgebra_gammaPrime
    exact @IsLeftModCoalgebra.mk C _ _ _ ℍ.X ℍ.X ℍ.hopf₂.toBimonObj ℍ.hopf₁.toComonObj
      ℍ.gammaPrimeModObj
      (by simpa only [ℍ.hopf₁_counit, ℍ.hopf₂_counit, ℍ.gammaPrimeModObj_smul] using
        @IsLeftModCoalgebra.smul_counit C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.comon ℍ.gammaPrimeModObj hmc)
      (by simpa only [ℍ.hopf₁_comul, ℍ.hopf₂_comul, ℍ.gammaPrimeModObj_smul] using
        @IsLeftModCoalgebra.smul_comul C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.comon ℍ.gammaPrimeModObj hmc)
  @smashHopfObj C _ _ _ ℍ.X ℍ.X ℍ.hopf₂ ℍ.hopf₁ ℍ.gammaPrimeModObj
    ℍ.isLeftModAlgebra_gammaPrime hcoalg hcocomm

/-- Bundled smash product Hopf object `H₁ ♯ H₂` in `Hopf C` when `ℍ.gammaPrime` lies in the
cocommutativity class of `H₂` (`Example \ref{smashHA}` / line 960). -/
@[expose]
def braceSmashHopf (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] : Hopf C :=
  @Hopf.mk C _ _ _ (ℍ.X ⊗ ℍ.X) (braceSmashHopfObj ℍ)

@[simp] lemma braceSmashHopf_X (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] :
    (braceSmashHopf ℍ).X = ℍ.X ⊗ ℍ.X := rfl

/-- The monoid structure underlying `braceSmashHopf ℍ` coincides with `braceSmashMonObj ℍ`. -/
lemma braceSmashHopf_toMonObj_eq (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] :
    (braceSmashHopf ℍ).hopf.toMonObj = braceSmashMonObj ℍ := rfl

@[simp] lemma braceSmashHopf_one (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] :
    @MonObj.one C _ _ (braceSmashHopf ℍ).X (braceSmashHopf ℍ).hopf.toMonObj =
      (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₂) := rfl

@[reassoc] lemma braceSmashHopf_mul (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] :
    @MonObj.mul C _ _ (braceSmashHopf ℍ).X (braceSmashHopf ℍ).hopf.toMonObj =
      (braceSmashMonObj ℍ).mul := rfl

@[simp] lemma braceSmashHopf_counit (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] :
    @ComonObj.counit C _ _ (braceSmashHopf ℍ).X (braceSmashHopf ℍ).hopf.toComonObj =
      (ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ (λ_ (𝟙_ C)).hom := by
  change (@ComonObj.counit C _ _ ℍ.X ℍ.hopf₁.toComonObj ⊗ₘ
      @ComonObj.counit C _ _ ℍ.X ℍ.hopf₂.toComonObj) ≫ (λ_ (𝟙_ C)).hom = _
  rw [ℍ.hopf₁_counit, ℍ.hopf₂_counit]

@[simp] lemma braceSmashHopf_comul (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] :
    @ComonObj.comul C _ _ (braceSmashHopf ℍ).X (braceSmashHopf ℍ).hopf.toComonObj =
      Δ[ℍ.X ⊗ ℍ.X] := by
  have hL := @Comon.tensorObj_comul C _ _ _ ℍ.X ℍ.X ℍ.hopf₁.toComonObj ℍ.hopf₂.toComonObj
  change @ComonObj.comul C _ _ (braceSmashHopf ℍ).X (braceSmashHopf ℍ).hopf.toComonObj = _ at hL
  rw [hL, ℍ.hopf₁_comul, ℍ.hopf₂_comul, Comon.tensorObj_comul]

@[simp] lemma braceSmashHopf_antipode (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] :
    @HopfObj.antipode C _ _ _ (braceSmashHopf ℍ).X (braceSmashHopf ℍ).hopf =
      (β_ ℍ.X ℍ.X).hom ≫ (ℍ.antipode₂ ⊗ₘ ℍ.antipode₁) ≫
        (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gammaPrime ▷ ℍ.X) := by
  change (β_ ℍ.X ℍ.X).hom ≫ (ℍ.antipode₂ ⊗ₘ ℍ.antipode₁) ≫
      @smashDistLawOf C _ _ _ ℍ.X ℍ.X ℍ.bimon₂.toComonObj ℍ.gammaPrime = _
  rw [braceSmashDistLaw_eq]

/-- Line 960: when `ℍ.gammaPrime` lies in the cocommutativity class of `H₂`, `BraceMod ℍ` is
strictly isomorphic in `Cat` to modules over the smash product Hopf object `braceSmashHopf ℍ`. -/
@[expose]
def braceModIsoSmashHopfMod (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] :
    Cat.of (BraceMod ℍ) ≅
      Cat.of (@Mod C _ _ C _ _ (braceSmashHopf ℍ).X (braceSmashHopf ℍ).hopf.toMonObj) :=
  braceModIsoSmashMod ℍ

@[simp] lemma braceModIsoSmashHopfMod_hom_toFunctor (ℍ : HopfBrace C)
    [IsInCocommClass ℍ.gammaPrime] :
    (braceModIsoSmashHopfMod ℍ).hom.toFunctor = braceModToSmashMod ℍ := rfl

@[simp] lemma braceModIsoSmashHopfMod_inv_toFunctor (ℍ : HopfBrace C)
    [IsInCocommClass ℍ.gammaPrime] :
    (braceModIsoSmashHopfMod ℍ).inv.toFunctor = smashModToBraceMod ℍ := rfl

end SymmetricCorollaries

end Papers.arxiv_2603_22932
