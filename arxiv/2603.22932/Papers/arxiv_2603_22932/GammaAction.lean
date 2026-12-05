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

public import Papers.arxiv_2603_22932.Defs

/-!
# Shared Unit, Module-Algebra Action `Γ`, and Cocommutativity Class for Hopf Braces

This module formalizes the `Γ_{H₁}` structure theory of a Hopf brace `ℍ = (H₁, H₂)` from Section 2
of `arXiv:2603.22932v1`: coincidence of algebra units `η¹ = η²`, the left `H₂`-module algebra
structure `(H₁, Γ_{H₁})`, the multiplicative characterization of Hopf braces via `Γ_{H₁}`, and the
cocommutativity-class comonoid / module-coalgebra theorem for `Γ_{H₁}`.

## Main declarations

* `Papers.arxiv_2603_22932.compat_gammaActionOf_iff_gammaActionOf_mul`,
  `Papers.arxiv_2603_22932.isHopfBrace_iff_gamma_mul₁`.
* `Papers.arxiv_2603_22932.HopfBrace.one₁_eq_one₂`,
  `Papers.arxiv_2603_22932.HopfBrace.gammaModObj`,
  `Papers.arxiv_2603_22932.HopfBrace.isLeftModAlgebra_gamma`.
* `Papers.arxiv_2603_22932.HopfBrace.gamma_comul_eq`,
  `Papers.arxiv_2603_22932.HopfBrace.gamma_comul`,
  `Papers.arxiv_2603_22932.HopfBrace.isComonHom_gamma`,
  `Papers.arxiv_2603_22932.HopfBrace.isLeftModCoalgebra_gamma`.

## Source correspondence

* `Modules_over_Hopf_braces.tex` (`arXiv:2603.22932v1`,
  Section 2, lines 540–568).

## Formalization Notes

None.
-/

public section

universe v u

namespace Papers.arxiv_2603_22932

open CategoryTheory MonoidalCategory MonObj ComonObj HopfObj
open scoped ModObj MonoidalLeftAction

/-! ### 3. Shared Unit, Left `H₂`-Module Algebra Structure of `Γ`, and Cocommutativity Class -/

section GammaTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

private lemma gamma_mul_coh (H : C) [ComonObj H] :
    (Δ[H] ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (Δ[H] ▷ (H ⊗ H))) ≫
        (H ◁ tensorμ H H H H) ≫ (α_ H (H ⊗ H) (H ⊗ H)).inv =
      (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
        (((Δ[H] ▷ H) ≫ (α_ H H H).hom) ▷ (H ⊗ H)) := by
  have hnat := (tensorμ_natural_left Δ[H] (𝟙 H) H H).symm
  rw [tensorHom_id, id_whiskerRight, tensorHom_id] at hnat
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_assoc,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight (Δ[H] ▷ H) (α_ H H H).hom,
    reassoc_of% hnat]
  congr 2
  simp only [tensorμ]
  monoidal

/-- Equivalence between the `Γ`-based brace compatibility equation and multiplicativity of
`gammaActionOf H 𝒮[H] μ[H] μ₂` over `μ[H]` for any Hopf monoid `H` and morphism `μ₂ : H ⊗ H ⟶ H`. -/
theorem compat_gammaActionOf_iff_gammaActionOf_mul (H : C) [HopfObj H] (μ₂ : H ⊗ H ⟶ H) :
    ((H ◁ μ[H]) ≫ μ₂ =
        (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
          (μ₂ ⊗ₘ gammaActionOf H 𝒮[H] μ[H] μ₂) ≫ μ[H]) ↔
      ((H ◁ μ[H]) ≫ gammaActionOf H 𝒮[H] μ[H] μ₂ =
        (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
          (gammaActionOf H 𝒮[H] μ[H] μ₂ ⊗ₘ gammaActionOf H 𝒮[H] μ[H] μ₂) ≫ μ[H]) := by
  let Γ := gammaActionOf H 𝒮[H] μ[H] μ₂
  constructor
  · intro hcompat
    have hL : (H ◁ μ[H]) ≫ Γ =
        (Δ[H] ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫ (𝒮[H] ⊗ₘ ((H ◁ μ[H]) ≫ μ₂)) ≫ μ[H] := by
      dsimp only [Γ]
      rw [gammaActionOf_def, whisker_exchange_assoc, associator_naturality_right_assoc,
        ← id_tensorHom H (H ◁ μ[H]), tensorHom_comp_tensorHom_assoc, Category.id_comp]
    rw [hL, hcompat]
    have hsplit :
        (𝒮[H] ⊗ₘ ((Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫ (μ₂ ⊗ₘ Γ) ≫ μ[H])) ≫ μ[H] =
          (H ◁ (Δ[H] ▷ (H ⊗ H))) ≫ (H ◁ tensorμ H H H H) ≫
            (α_ H (H ⊗ H) (H ⊗ H)).inv ≫ (((𝒮[H] ⊗ₘ μ₂) ≫ μ[H]) ⊗ₘ Γ) ≫ μ[H] := by
      rw [tensorHom_def 𝒮[H]]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [MonObj.mul_assoc_flip, ← Category.assoc (H ◁ (μ₂ ⊗ₘ Γ)),
        ← id_tensorHom H (μ₂ ⊗ₘ Γ), associator_inv_naturality, Category.assoc, id_tensorHom,
        ← whisker_exchange_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
        ← tensorHom_id (𝒮[H] ▷ (H ⊗ H)) (H ⊗ H), tensorHom_comp_tensorHom_assoc,
        Category.id_comp, ← tensorHom_def 𝒮[H] μ₂, ← tensorHom_id μ[H] H,
        tensorHom_comp_tensorHom_assoc, Category.comp_id]
    have hR : (Γ ⊗ₘ Γ) =
        (((Δ[H] ▷ H) ≫ (α_ H H H).hom) ▷ (H ⊗ H)) ≫ (((𝒮[H] ⊗ₘ μ₂) ≫ μ[H]) ⊗ₘ Γ) := by
      change (gammaActionOf H 𝒮[H] μ[H] μ₂ ⊗ₘ Γ) = _
      rw [gammaActionOf_def, ← Category.assoc (Δ[H] ▷ H), ← tensorHom_id _ (H ⊗ H),
        ← Category.id_comp Γ, tensorHom_comp_tensorHom]
      simp only [Category.id_comp, Category.assoc]
    rw [hsplit, hR]
    simp only [Category.assoc]
    rw [reassoc_of% (gamma_mul_coh H), comp_whiskerRight_assoc]
  · intro hΓ
    nth_rw 1 [mul₂_eq_mul₁_gammaActionOf H μ₂]
    have hL : (H ◁ μ[H]) ≫ (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ Γ) ≫ μ[H] =
        (Δ[H] ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ ((H ◁ μ[H]) ≫ Γ)) ≫ μ[H] := by
      rw [whisker_exchange_assoc, associator_naturality_right_assoc, whiskerLeft_comp_assoc]
    rw [hL, hΓ]
    have hsplit :
        (H ◁ ((Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫ (Γ ⊗ₘ Γ) ≫ μ[H])) ≫ μ[H] =
          (H ◁ (Δ[H] ▷ (H ⊗ H))) ≫ (H ◁ tensorμ H H H H) ≫
            (α_ H (H ⊗ H) (H ⊗ H)).inv ≫ (((H ◁ Γ) ≫ μ[H]) ⊗ₘ Γ) ≫ μ[H] := by
      simp only [whiskerLeft_comp, Category.assoc]
      rw [MonObj.mul_assoc_flip, ← Category.assoc (H ◁ (Γ ⊗ₘ Γ)),
        ← id_tensorHom H (Γ ⊗ₘ Γ), associator_inv_naturality, Category.assoc, id_tensorHom,
        ← tensorHom_id μ[H] H, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [hsplit, reassoc_of% (gamma_mul_coh H),
      ← tensorHom_id ((Δ[H] ▷ H) ≫ (α_ H H H).hom) (H ⊗ H), ← Category.id_comp Γ,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc (Δ[H] ▷ H),
      ← mul₂_eq_mul₁_gammaActionOf H μ₂, Category.id_comp]

/-- Characterization of the Hopf brace property via `gammaActionOf` for two `HopfObj` structures
sharing the ambient comonoid `ComonObj H`: `(H₁, H₂)` forms a Hopf brace if and only if `Γ_{H₁}`
distributes multiplicatively over `hopf₁.mul`. -/
theorem isHopfBrace_iff_gamma_mul₁ (H : C) [ComonObj H] (hopf₁ hopf₂ : HopfObj H)
    (h₁ : hopf₁.toComonObj = ‹ComonObj H›) (h₂ : hopf₂.toComonObj = ‹ComonObj H›) :
    IsHopfBrace H hopf₁ hopf₂ ↔
      (H ◁ hopf₁.mul) ≫ gammaActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul =
        (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
          (gammaActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul ⊗ₘ
            gammaActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul) ≫ hopf₁.mul := by
  have heq := @compat_gammaActionOf_iff_gammaActionOf_mul C _ _ _ H hopf₁ hopf₂.mul
  rw [h₁] at heq
  exact ⟨fun hb ↦ heq.mp hb.mul₂_mul₁, fun h ↦ ⟨h₁, h₂, heq.mpr h⟩⟩

namespace HopfBrace

/-- Multiplicativity of `ℍ.gamma` with respect to `ℍ.mul₁`. -/
@[reassoc]
theorem gamma_mul₁ (ℍ : HopfBrace C) :
    (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.gamma =
      (Δ[ℍ.X] ▷ (ℍ.X ⊗ ℍ.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gamma ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁ :=
  (isHopfBrace_iff_gamma_mul₁ ℍ.X ℍ.hopf₁ ℍ.hopf₂ ℍ.toComonObj₁_eq ℍ.toComonObj₂_eq).mp
    ℍ.isHopfBrace

/-- Action of `ℍ.gamma` on the second unit `ℍ.one₂` yields `(ρ_ ℍ.X).hom ≫ ε[ℍ.X] ≫ ℍ.one₁`. -/
@[reassoc (attr := simp)]
theorem gamma_one₂ (ℍ : HopfBrace C) :
    (ℍ.X ◁ ℍ.one₂) ≫ ℍ.gamma = (ρ_ ℍ.X).hom ≫ ε[ℍ.X] ≫ ℍ.one₁ := by
  rw [gamma_def, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← id_tensorHom ℍ.X (ℍ.X ◁ ℍ.one₂), tensorHom_comp_tensorHom_assoc, Category.id_comp,
    mul₂_one₂, tensorHom_def_assoc ℍ.antipode₁ (ρ_ ℍ.X).hom, ← associator_naturality_left_assoc]
  have hunit : (α_ ℍ.X ℍ.X (𝟙_ C)).hom ≫ (ℍ.X ◁ (ρ_ ℍ.X).hom) = (ρ_ (ℍ.X ⊗ ℍ.X)).hom := by monoidal
  rw [reassoc_of% hunit, rightUnitor_naturality_assoc, rightUnitor_naturality_assoc, antipode₁_left]

/-- In any Hopf brace `ℍ = (H₁, H₂)`, the two algebra units coincide: `ℍ.one₁ = ℍ.one₂`. -/
theorem one₁_eq_one₂ (ℍ : HopfBrace C) : ℍ.one₁ = ℍ.one₂ := by
  let u : 𝟙_ C ⟶ ℍ.X ⊗ (ℍ.X ⊗ ℍ.X) :=
    (λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₂)))
  have hL : u ≫ (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₂ = ℍ.one₂ := by
    dsimp only [u]
    have hm1 : (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₂) ≫ ℍ.mul₁ = ℍ.one₂ := by
      rw [tensorHom_def' ℍ.one₁ ℍ.one₂, Category.assoc, one₁_mul₁, leftUnitor_naturality,
        Iso.inv_hom_id_assoc]
    have hm2 : (λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ℍ.one₂) ≫ ℍ.mul₂ = ℍ.one₂ := by
      rw [tensorHom_def' ℍ.one₂ ℍ.one₂, Category.assoc, one₂_mul₂, leftUnitor_naturality,
        Iso.inv_hom_id_assoc]
    rw [Category.assoc, ← id_tensorHom ℍ.X ℍ.mul₁, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.assoc (λ_ (𝟙_ C)).inv, hm1, hm2]
  have hR : u ≫ (Δ[ℍ.X] ▷ (ℍ.X ⊗ ℍ.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
      (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁ = ℍ.one₁ := by
    dsimp only [u]
    rw [Category.assoc, ← tensorHom_id Δ[ℍ.X], tensorHom_comp_tensorHom_assoc, Category.comp_id,
      one₂_comul]
    have hpull : (((λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ℍ.one₂)) ⊗ₘ
          ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₂))) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X =
        ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) ≫
          ((ℍ.one₂ ⊗ₘ ℍ.one₁) ⊗ₘ (ℍ.one₂ ⊗ₘ ℍ.one₂)) := by
      rw [← tensorHom_comp_tensorHom_assoc, tensorμ_natural]
    rw [reassoc_of% hpull, tensorHom_comp_tensorHom_assoc]
    have hmL : (ℍ.one₂ ⊗ₘ ℍ.one₁) ≫ ℍ.mul₂ = (λ_ (𝟙_ C)).hom ≫ ℍ.one₁ := by
      rw [tensorHom_def' ℍ.one₂ ℍ.one₁, Category.assoc, one₂_mul₂, leftUnitor_naturality]
    have hmR : (ℍ.one₂ ⊗ₘ ℍ.one₂) ≫ ℍ.gamma = (λ_ (𝟙_ C)).hom ≫ ℍ.one₁ := by
      rw [tensorHom_def ℍ.one₂ ℍ.one₂, Category.assoc, gamma_one₂,
        ← Category.assoc (ℍ.one₂ ▷ 𝟙_ C), rightUnitor_naturality, Category.assoc,
        one₂_counit_assoc, unitors_equal]
    have hm1 : (ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.mul₁ = (λ_ (𝟙_ C)).hom ≫ ℍ.one₁ := by
      rw [tensorHom_def' ℍ.one₁ ℍ.one₁, Category.assoc, one₁_mul₁, leftUnitor_naturality]
    rw [hmL, hmR, ← tensorHom_comp_tensorHom_assoc, hm1]
    have hcoh : (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
        tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ (λ_ (𝟙_ C)).hom) ≫
        (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
      simp only [tensorμ, braiding_tensorUnit_left]; monoidal
    rw [reassoc_of% hcoh]
  rw [← hR, ← ℍ.mul₂_mul₁_gamma, hL]

/-- Action of `ℍ.gamma` on the first unit `ℍ.one₁` yields `(ρ_ ℍ.X).hom ≫ ε[ℍ.X] ≫ ℍ.one₁`. -/
@[reassoc (attr := simp)]
theorem gamma_one₁ (ℍ : HopfBrace C) :
    (ℍ.X ◁ ℍ.one₁) ≫ ℍ.gamma = (ρ_ ℍ.X).hom ≫ ε[ℍ.X] ≫ ℍ.one₁ := by
  nth_rw 1 [ℍ.one₁_eq_one₂]; exact ℍ.gamma_one₂

/-- Left unitality of `ℍ.gamma` with respect to `ℍ.one₂`. -/
@[reassoc (attr := simp)]
theorem one₂_gamma (ℍ : HopfBrace C) : (ℍ.one₂ ▷ ℍ.X) ≫ ℍ.gamma = (λ_ ℍ.X).hom := by
  rw [gamma_def, ← comp_whiskerRight_assoc, one₂_comul, comp_whiskerRight_assoc]
  have h1 : ((ℍ.one₂ ⊗ₘ ℍ.one₂) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) =
      (α_ (𝟙_ C) (𝟙_ C) ℍ.X).hom ≫ ((ℍ.one₂ ≫ ℍ.antipode₁) ⊗ₘ ((ℍ.one₂ ▷ ℍ.X) ≫ ℍ.mul₂)) := by
    rw [← tensorHom_id (ℍ.one₂ ⊗ₘ ℍ.one₂) ℍ.X, associator_naturality_assoc, tensorHom_id,
      tensorHom_comp_tensorHom]
  rw [reassoc_of% h1, ← ℍ.one₁_eq_one₂, one₁_antipode₁, ℍ.one₁_eq_one₂, one₂_mul₂,
    ← ℍ.one₁_eq_one₂, tensorHom_def'_assoc ℍ.one₁ (λ_ ℍ.X).hom, one₁_mul₁]
  monoidal

/-- Left unitality of `ℍ.gamma` with respect to `ℍ.one₁`. -/
@[reassoc (attr := simp)]
theorem one₁_gamma (ℍ : HopfBrace C) : (ℍ.one₁ ▷ ℍ.X) ≫ ℍ.gamma = (λ_ ℍ.X).hom := by
  rw [ℍ.one₁_eq_one₂, one₂_gamma]

private lemma cancel_left_mul₁ (ℍ : HopfBrace C) {D X : C} [ComonObj D] (m : D ⟶ ℍ.X)
    [IsComonHom m] {f₁ f₂ : D ⊗ X ⟶ ℍ.X}
    (h : (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (m ⊗ₘ f₁) ≫ ℍ.mul₁ =
      (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (m ⊗ₘ f₂) ≫ ℍ.mul₁) : f₁ = f₂ := by
  have hinv : ∀ (f : D ⊗ X ⟶ ℍ.X),
      (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫
        ((m ≫ ℍ.antipode₁) ⊗ₘ ((Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (m ⊗ₘ f) ≫ ℍ.mul₁)) ≫
        ℍ.mul₁ = f := by
    intro f
    rw [tensorHom_def (m ≫ ℍ.antipode₁)]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [ℍ.mul₁_assoc_flip, ← Category.assoc (ℍ.X ◁ (m ⊗ₘ f)), tensorHom_def m f,
      whiskerLeft_comp, Category.assoc, Category.assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, ← Category.assoc (ℍ.X ◁ (m ▷ (D ⊗ X))),
      associator_inv_naturality_middle]
    have hco : (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ ((m ≫ ℍ.antipode₁) ▷ (D ⊗ X)) ≫
          (ℍ.X ◁ (Δ[D] ▷ X)) ≫ (ℍ.X ◁ (α_ D D X).hom) ≫ (α_ ℍ.X D (D ⊗ X)).inv =
        (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (Δ[D] ▷ (D ⊗ X)) ≫ (((m ≫ ℍ.antipode₁) ▷ D) ▷ (D ⊗ X)) := by
      have hpent : ((α_ D D D).hom ▷ X) ≫ (α_ D (D ⊗ D) X).hom ≫ (D ◁ (α_ D D X).hom) ≫
          (α_ D D (D ⊗ X)).inv = (α_ (D ⊗ D) D X).hom := by monoidal
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc,
        ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc Δ[D] (D ◁ Δ[D]),
        ComonObj.comul_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
        associator_inv_naturality_left, reassoc_of% hpent, ← associator_naturality_left_assoc]
    have hm : ((m ≫ ℍ.antipode₁) ⊗ₘ m) = (m ⊗ₘ m) ≫ (ℍ.antipode₁ ▷ ℍ.X) := by
      symm; rw [← tensorHom_id ℍ.antipode₁ ℍ.X, tensorHom_comp_tensorHom, Category.comp_id]
    simp only [Category.assoc]
    rw [reassoc_of% hco, ← comp_whiskerRight_assoc Δ[D], ← comp_whiskerRight_assoc _ (ℍ.X ◁ m),
      ← comp_whiskerRight_assoc _ ℍ.mul₁, Category.assoc Δ[D],
      ← tensorHom_def (m ≫ ℍ.antipode₁) m, hm, ← IsComonHom.hom_comul_assoc, Category.assoc m,
      Category.assoc Δ[ℍ.X], ℍ.antipode₁_left, IsComonHom.hom_counit_assoc,
      comp_whiskerRight_assoc, ← associator_naturality_left_assoc,
      ← comp_whiskerRight_assoc Δ[D] (ε[D] ▷ D), ComonObj.counit_comul, ← whisker_exchange_assoc,
      ℍ.one₁_mul₁, leftUnitor_naturality]
    have hunit : ((λ_ D).inv ▷ X) ≫ (α_ (𝟙_ C) D X).hom ≫ (λ_ (D ⊗ X)).hom = 𝟙 (D ⊗ X) := by
      monoidal
    rw [reassoc_of% hunit]
  rw [← hinv f₁, h, hinv f₂]

private lemma tensorμ_assoc_whiskerRight (A B X D E : C) :
    (α_ (A ⊗ B) (X ⊗ D) E).inv ≫ (tensorμ A B X D ▷ E) =
      ((A ⊗ B) ◁ (α_ X D E).hom) ≫ tensorμ A B X (D ⊗ E) ≫
        ((A ⊗ X) ◁ (α_ B D E).inv) ≫ (α_ (A ⊗ X) (B ⊗ D) E).inv := by
  simp only [tensorμ]; monoidal

/-- Action associativity of `ℍ.gamma` with respect to `ℍ.mul₂`:
`Γ_{H₁}(g ∘ h, x) = Γ_{H₁}(g, Γ_{H₁}(h, x))`. -/
@[reassoc (attr := simp)]
theorem mul₂_gamma (ℍ : HopfBrace C) :
    (ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gamma = (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma) ≫ ℍ.gamma := by
  let _ : IsComonHom (M := ℍ.X ⊗ ℍ.X) ℍ.mul₂ := ℍ.isComonHom_mul₂
  apply ℍ.cancel_left_mul₁ ℍ.mul₂
  have h1 : (Δ[ℍ.X ⊗ ℍ.X] ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
      (ℍ.mul₂ ⊗ₘ ((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gamma)) ≫ ℍ.mul₁ =
    (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.mul₂) ≫ ℍ.mul₂ := by
    have hpush : (Δ[ℍ.X ⊗ ℍ.X] ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
        (ℍ.mul₂ ⊗ₘ ((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gamma)) =
      (ℍ.mul₂ ▷ ℍ.X) ≫ (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma) := by
      have hf : (ℍ.mul₂ ⊗ₘ ((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gamma)) =
          (ℍ.mul₂ ⊗ₘ (ℍ.mul₂ ⊗ₘ 𝟙 ℍ.X)) ≫ (ℍ.X ◁ ℍ.gamma) := by
        rw [← tensorHom_id ℍ.mul₂ ℍ.X, ← Category.comp_id ℍ.mul₂,
          ← tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
      rw [hf, ← associator_naturality_assoc, tensorHom_id,
        ← comp_whiskerRight_assoc, ← IsComonHom.hom_comul, comp_whiskerRight_assoc]
    rw [reassoc_of% hpush, ← ℍ.mul₂_eq_mul₁_gamma, ℍ.mul₂_assoc]
  have h2 : (Δ[ℍ.X ⊗ ℍ.X] ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
      (ℍ.mul₂ ⊗ₘ ((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma) ≫ ℍ.gamma)) ≫ ℍ.mul₁ =
    (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.mul₂) ≫ ℍ.mul₂ := by
    symm
    nth_rw 1 [ℍ.mul₂_eq_mul₁_gamma]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [ℍ.mul₂_mul₁_gamma]
    have hnat : (ℍ.X ◁ (ℍ.X ◁ ℍ.gamma)) ≫ (Δ[ℍ.X] ▷ (ℍ.X ⊗ ℍ.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        (ℍ.mul₂ ⊗ₘ ℍ.gamma) =
      (Δ[ℍ.X] ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫ tensorμ ℍ.X ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X) ≫
        (ℍ.mul₂ ⊗ₘ ((ℍ.X ◁ ℍ.gamma) ≫ ℍ.gamma)) := by
      rw [whisker_exchange_assoc, ← id_tensorHom ℍ.X ℍ.gamma, tensorμ_natural_right_assoc,
        whiskerLeft_id, tensorHom_comp_tensorHom, Category.id_comp, id_tensorHom]
    rw [reassoc_of% hnat]
    have hcoh : (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (Δ[ℍ.X] ▷ ℍ.X)) ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫
        (Δ[ℍ.X] ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫ tensorμ ℍ.X ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X) =
      (Δ[ℍ.X ⊗ ℍ.X] ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) := by
      rw [Comon.tensorObj_comul, comp_whiskerRight_assoc]
      have hΔ : (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (Δ[ℍ.X] ▷ ℍ.X)) ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫
          (Δ[ℍ.X] ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) =
        ((Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
          ((ℍ.X ⊗ ℍ.X) ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) := by
        rw [← whiskerLeft_comp_assoc, whisker_exchange, whiskerLeft_comp,
          ← Category.assoc (α_ ℍ.X ℍ.X ℍ.X).hom, ← associator_naturality_left,
          Category.assoc, ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
          ← tensorHom_def Δ[ℍ.X] Δ[ℍ.X]]
      rw [reassoc_of% hΔ]
      congr 1
      have ht := congrArg
        ((α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫ · ≫
          (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫ ((ℍ.X ⊗ ℍ.X) ◁ (α_ ℍ.X ℍ.X ℍ.X).hom))
        (tensorμ_assoc_whiskerRight ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X).symm
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id] using ht
    rw [reassoc_of% hcoh, ← id_tensorHom (ℍ.X ⊗ ℍ.X) (α_ ℍ.X ℍ.X ℍ.X).hom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rw [h1, h2]

/-- Left `H₂`-module structure `(H₁, Γ_{H₁})` on `ℍ.X` induced by `ℍ.gamma`. -/
@[expose, instance_reducible]
def gammaModObj (ℍ : HopfBrace C) : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ ℍ.X :=
  let _ : MonObj ℍ.X := ℍ.mon₂
  { smul := ℍ.gamma
    one_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]; exact ℍ.one₂_gamma
    mul_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
        selfLeftAction_actionAssocIso]
      exact ℍ.mul₂_gamma }

/-- The action morphism of `ℍ.gammaModObj` is `ℍ.gamma`. -/
@[simp] lemma gammaModObj_smul (ℍ : HopfBrace C) :
    (@ModObj.smul C _ _ C _ _ ℍ.X ℍ.mon₂ ℍ.X ℍ.gammaModObj) = ℍ.gamma := by rfl

/-- In any Hopf brace `ℍ = (H₁, H₂)`, `(H₁, Γ_{H₁})` is a left `H₂`-module algebra. -/
theorem isLeftModAlgebra_gamma (ℍ : HopfBrace C) :
    @IsLeftModAlgebra C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaModObj := by
  let _ : BimonObj ℍ.X := ℍ.bimon₂
  refine @IsLeftModAlgebra.mk C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaModObj ?_ ?_
  · simp
  · simpa using ℍ.gamma_mul₁

/-- Counit compatibility of `ℍ.gamma`: `ℍ.gamma ≫ ε[ℍ.X] = (ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ (λ_ (𝟙_ C)).hom`. -/
@[reassoc (attr := simp)]
theorem gamma_counit (ℍ : HopfBrace C) :
    ℍ.gamma ≫ ε[ℍ.X] = (ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ (λ_ (𝟙_ C)).hom := by
  simp only [gamma_def, Category.assoc]
  rw [mul₁_counit, ← Category.assoc (ℍ.antipode₁ ⊗ₘ ℍ.mul₂), tensorHom_comp_tensorHom,
    antipode₁_counit, mul₂_counit]
  have h1 : (ε[ℍ.X] ⊗ₘ ((ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ (λ_ (𝟙_ C)).hom)) =
      (ε[ℍ.X] ⊗ₘ (ε[ℍ.X] ⊗ₘ ε[ℍ.X])) ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) := by
    rw [← Category.comp_id ε[ℍ.X], ← tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
  have h2 : (Δ[ℍ.X] ▷ ℍ.X) ≫ ((ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ⊗ₘ ε[ℍ.X]) =
      (ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) := by
    rw [← tensorHom_id Δ[ℍ.X] ℍ.X, tensorHom_comp_tensorHom, ComonObj.counit_comul_hom,
      ← tensorHom_id (λ_ (𝟙_ C)).inv (𝟙_ C), tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  rw [h1, Category.assoc _ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom), ← associator_naturality_assoc, reassoc_of% h2]
  monoidal

private lemma gamma_comul_braid (H₁ H₂ H₃ H₄ X₁ X₂ : C) :
    (α_ (H₁ ⊗ H₂) (H₃ ⊗ H₄) (X₁ ⊗ X₂)).hom ≫ ((β_ H₁ H₂).hom ⊗ₘ tensorμ H₃ H₄ X₁ X₂) ≫
        tensorμ H₂ H₁ (H₃ ⊗ X₁) (H₄ ⊗ X₂) =
      (((α_ (H₁ ⊗ H₂) H₃ H₄).inv ≫ ((α_ H₁ H₂ H₃).hom ▷ H₄)) ▷ (X₁ ⊗ X₂)) ≫
        tensorμ (H₁ ⊗ (H₂ ⊗ H₃)) H₄ X₁ X₂ ≫
        ((((β_ H₁ (H₂ ⊗ H₃)).hom ▷ X₁) ≫ (α_ (H₂ ⊗ H₃) H₁ X₁).hom ≫
          ((H₂ ⊗ H₃) ◁ (β_ H₁ X₁).hom) ≫ (α_ (H₂ ⊗ H₃) X₁ H₁).inv ≫
          ((α_ H₂ H₃ X₁).hom ▷ H₁)) ▷ (H₄ ⊗ X₂)) ≫
        (α_ (H₂ ⊗ (H₃ ⊗ X₁)) H₁ (H₄ ⊗ X₂)).hom := by
  have he1 : (((β_ H₁ H₂).hom ▷ H₃) ▷ (H₄ ⊗ (X₁ ⊗ X₂))) ≫
      (((H₂ ⊗ H₁) ⊗ H₃) ◁ ((α_ H₄ X₁ X₂).inv ≫ ((β_ H₄ X₁).hom ▷ X₂))) =
    (((H₁ ⊗ H₂) ⊗ H₃) ◁ ((α_ H₄ X₁ X₂).inv ≫ ((β_ H₄ X₁).hom ▷ X₂))) ≫
      (((β_ H₁ H₂).hom ▷ H₃) ▷ ((X₁ ⊗ H₄) ⊗ X₂)) := by rw [whisker_exchange]
  simp only [tensorμ, BraidedCategory.braiding_tensor_right_hom, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ ((((β_ H₁ H₂).hom ▷ H₃) ▷ (H₄ ⊗ (X₁ ⊗ X₂))) ≫
          (((H₂ ⊗ H₁) ⊗ H₃) ◁ ((α_ H₄ X₁ X₂).inv ≫ ((β_ H₄ X₁).hom ▷ X₂)))) ⊗≫
          ((H₂ ◁ ((β_ H₁ H₃).hom ▷ X₁)) ▷ (H₄ ⊗ X₂)) ⊗≫
          (((H₂ ⊗ H₃) ◁ (β_ H₁ X₁).hom) ▷ (H₄ ⊗ X₂)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((((H₁ ⊗ H₂) ⊗ H₃) ◁ ((α_ H₄ X₁ X₂).inv ≫ ((β_ H₄ X₁).hom ▷ X₂))) ≫
          (((β_ H₁ H₂).hom ▷ H₃) ▷ ((X₁ ⊗ H₄) ⊗ X₂))) ⊗≫
          ((H₂ ◁ ((β_ H₁ H₃).hom ▷ X₁)) ▷ (H₄ ⊗ X₂)) ⊗≫
          (((H₂ ⊗ H₃) ◁ (β_ H₁ X₁).hom) ▷ (H₄ ⊗ X₂)) ⊗≫ 𝟙 _ := by rw [he1]
    _ = _ := by monoidal

/-- Explicit comultiplication expansion of `ℍ.gamma ≫ Δ[ℍ.X]` in terms of the cocommutativity-class
expression on `ℍ.gamma`. -/
theorem gamma_comul_eq (ℍ : HopfBrace C) :
    ℍ.gamma ≫ Δ[ℍ.X] =
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        ((((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma ▷ ℍ.X)) ⊗ₘ ℍ.mul₂) ≫
        (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ((ℍ.antipode₁ ▷ ℍ.X) ≫ ℍ.mul₁)) := by
  have hLHS : ℍ.gamma ≫ Δ[ℍ.X] =
      (((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ⊗ₘ Δ[ℍ.X]) ≫
        (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)).hom ≫
        ((β_ ℍ.X ℍ.X).hom ⊗ₘ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ≫
        tensorμ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)) ≫
        (((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ⊗ₘ ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁)) := by
    rw [gamma_def]
    simp only [Category.assoc]
    rw [mul₁_comul, ← Category.assoc (ℍ.antipode₁ ⊗ₘ ℍ.mul₂), tensorHom_comp_tensorHom,
      antipode₁_comul, mul₂_comul, ← Category.assoc Δ[ℍ.X] (β_ ℍ.X ℍ.X).hom,
      ← Category.assoc (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]),
      ← tensorHom_comp_tensorHom (Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom)
        ((Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X)
        (ℍ.antipode₁ ⊗ₘ ℍ.antipode₁) (ℍ.mul₂ ⊗ₘ ℍ.mul₂),
      Category.assoc _ ((ℍ.antipode₁ ⊗ₘ ℍ.antipode₁) ⊗ₘ (ℍ.mul₂ ⊗ₘ ℍ.mul₂)),
      tensorμ_natural_assoc, tensorHom_comp_tensorHom,
      ← tensorHom_comp_tensorHom_assoc Δ[ℍ.X] (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])
        (β_ ℍ.X ℍ.X).hom (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X),
      ← associator_naturality_assoc, ← tensorHom_id Δ[ℍ.X] ℍ.X,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have hRHS :
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
          ((((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
            (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma ▷ ℍ.X)) ⊗ₘ ℍ.mul₂) ≫
          (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ((ℍ.antipode₁ ▷ ℍ.X) ≫ ℍ.mul₁)) =
        (((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ⊗ₘ Δ[ℍ.X]) ≫
          (((α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫ ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ ℍ.X)) ▷ (ℍ.X ⊗ ℍ.X)) ≫
          tensorμ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X)) ℍ.X ℍ.X ℍ.X ≫
          ((((β_ ℍ.X (ℍ.X ⊗ ℍ.X)).hom ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).hom ≫
            ((ℍ.X ⊗ ℍ.X) ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫
            ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ ℍ.X)) ▷ (ℍ.X ⊗ ℍ.X)) ≫
          (α_ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X)) ℍ.X (ℍ.X ⊗ ℍ.X)).hom) ≫
          (((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ⊗ₘ ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁)) := by
    have htail :
        ((((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ▷ ℍ.X) ⊗ₘ ℍ.mul₂) ≫
            (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ((ℍ.antipode₁ ▷ ℍ.X) ≫ ℍ.mul₁)) =
          (α_ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X)) ℍ.X (ℍ.X ⊗ ℍ.X)).hom ≫
            (((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ⊗ₘ ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁)) := by
      rw [← tensorHom_id ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ℍ.X, associator_naturality_assoc,
        id_tensorHom, tensorHom_def_assoc ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) (ℍ.X ◁ ℍ.mul₂),
        ← whiskerLeft_comp ℍ.X (ℍ.X ◁ ℍ.mul₂), ← Category.assoc (ℍ.X ◁ ℍ.mul₂),
        ← tensorHom_def' ℍ.antipode₁ ℍ.mul₂, ← tensorHom_def]
    have hsplit :
        ((((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
            (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma ▷ ℍ.X)) ⊗ₘ ℍ.mul₂) =
          ((((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
            (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫
            (((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom) ▷ ℍ.X)) ▷ (ℍ.X ⊗ ℍ.X)) ≫
            ((((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ▷ ℍ.X) ⊗ₘ ℍ.mul₂) := by
      rw [gamma_def]
      have hg :
          ((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ▷ ℍ.X =
            (((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom) ▷ ℍ.X) ≫
              (((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ▷ ℍ.X) := by
        simp only [comp_whiskerRight, Category.assoc]
      rw [hg, ← Category.assoc _ _ ((((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ▷ ℍ.X)),
        ← Category.assoc _ _ ((((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ▷ ℍ.X)),
        ← Category.assoc _ _ ((((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ▷ ℍ.X)),
        ← Category.assoc _ _ ((((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ▷ ℍ.X)),
        ← Category.id_comp ℍ.mul₂, ← tensorHom_comp_tensorHom, tensorHom_id, Category.id_comp]
    rw [hsplit, Category.assoc, Category.assoc, htail]
    simp only [← Category.assoc]
    congr 2
    simp only [Category.assoc]
    have hinn :
        ((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
            (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫
            (((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom) ▷ ℍ.X) =
          ((Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) ▷ ℍ.X) ≫
            (((β_ ℍ.X (ℍ.X ⊗ ℍ.X)).hom ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).hom ≫
              ((ℍ.X ⊗ ℍ.X) ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫
              ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ ℍ.X)) := by
      rw [comp_whiskerRight (Δ[ℍ.X] ▷ ℍ.X) (α_ ℍ.X ℍ.X ℍ.X).hom,
        ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
        ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
        Category.assoc Δ[ℍ.X] (β_ ℍ.X ℍ.X).hom (Δ[ℍ.X] ▷ ℍ.X),
        ← BraidedCategory.braiding_naturality_right,
        ← Category.assoc Δ[ℍ.X] (ℍ.X ◁ Δ[ℍ.X]), comp_whiskerRight]
      simp only [Category.assoc]
    rw [hinn, comp_whiskerRight _ _ (ℍ.X ⊗ ℍ.X)]
    have hnat := (tensorμ_natural_left (Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) (𝟙 ℍ.X) ℍ.X ℍ.X).symm
    rw [tensorHom_id, id_whiskerRight, tensorHom_id] at hnat
    have hpull : (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ (((Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) ▷ ℍ.X) ▷ (ℍ.X ⊗ ℍ.X)) =
        ((Δ[ℍ.X] ≫ ((Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) ▷ ℍ.X)) ⊗ₘ Δ[ℍ.X]) := by
      rw [← tensorHom_id ((Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) ▷ ℍ.X) (ℍ.X ⊗ ℍ.X),
        tensorHom_comp_tensorHom, Category.comp_id]
    rw [reassoc_of% hnat, reassoc_of% hpull]
    have hco : Δ[ℍ.X] ≫ ((Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) ▷ ℍ.X) =
        (Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫
          ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ ℍ.X) := by
      rw [ComonObj.comul_assoc]
      simp only [comp_whiskerRight, Category.assoc]
      symm
      rw [tensorHom_def' Δ[ℍ.X] Δ[ℍ.X], Category.assoc, ComonObj.comul_assoc_assoc,
        ← associator_naturality_left_assoc, Iso.hom_inv_id_assoc]
    have hco2 : ((Δ[ℍ.X] ≫ ((Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) ▷ ℍ.X)) ⊗ₘ Δ[ℍ.X]) =
        ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ⊗ₘ Δ[ℍ.X]) ≫
          (((α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫ ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ ℍ.X)) ▷ (ℍ.X ⊗ ℍ.X)) := by
      symm
      rw [← tensorHom_id _ (ℍ.X ⊗ ℍ.X), tensorHom_comp_tensorHom, Category.comp_id, ← hco]
    rw [reassoc_of% hco2]
  rw [hLHS, hRHS]
  refine congrArg (· ≫ (((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ⊗ₘ
    ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁))) ?_
  exact congrArg (((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ⊗ₘ Δ[ℍ.X]) ≫ ·)
    (gamma_comul_braid ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X)

private lemma gamma_comul_cocomm (ℍ : HopfBrace C) :
    (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gamma ⊗ₘ ℍ.gamma) =
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        ((((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma ▷ ℍ.X)) ⊗ₘ ℍ.mul₂) ≫
        (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ((ℍ.antipode₁ ▷ ℍ.X) ≫ ℍ.mul₁))) := by
  have hLHS : (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gamma ⊗ₘ ℍ.gamma) =
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        ((ℍ.X ⊗ ℍ.X) ◁ ((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom)) ≫
        (ℍ.gamma ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫ (ℍ.X ◁ ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁)) := by
    nth_rw 2 [gamma_def]
    rw [tensorHom_def ℍ.gamma]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc ℍ.gamma, ← whisker_exchange_assoc ℍ.gamma]
  have hRHS :
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
          ((((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
            (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma ▷ ℍ.X)) ⊗ₘ ℍ.mul₂) ≫
          (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ((ℍ.antipode₁ ▷ ℍ.X) ≫ ℍ.mul₁))) =
        (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
          (((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
            (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv) ▷ (ℍ.X ⊗ ℍ.X)) ≫
          (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).hom ≫
          (ℍ.gamma ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫ (ℍ.X ◁ ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁)) := by
    have htail : ((ℍ.gamma ▷ ℍ.X) ⊗ₘ ℍ.mul₂) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.X ◁ ((ℍ.antipode₁ ▷ ℍ.X) ≫ ℍ.mul₁)) =
        (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).hom ≫ (ℍ.gamma ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫
          (ℍ.X ◁ ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁)) := by
      rw [← tensorHom_id ℍ.gamma ℍ.X, associator_naturality_assoc, id_tensorHom,
        tensorHom_def_assoc ℍ.gamma (ℍ.X ◁ ℍ.mul₂), ← whiskerLeft_comp ℍ.X (ℍ.X ◁ ℍ.mul₂),
        ← Category.assoc (ℍ.X ◁ ℍ.mul₂), ← tensorHom_def' ℍ.antipode₁ ℍ.mul₂]
    have hsplit : (((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma ▷ ℍ.X)) ⊗ₘ ℍ.mul₂) =
        (((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv) ▷ (ℍ.X ⊗ ℍ.X)) ≫
          ((ℍ.gamma ▷ ℍ.X) ⊗ₘ ℍ.mul₂) := by
      rw [← Category.assoc _ _ (ℍ.gamma ▷ ℍ.X), ← Category.assoc _ _ (ℍ.gamma ▷ ℍ.X),
        ← Category.assoc _ _ (ℍ.gamma ▷ ℍ.X), ← Category.id_comp ℍ.mul₂,
        ← tensorHom_comp_tensorHom, tensorHom_id, Category.id_comp]
    rw [hsplit, Category.assoc, htail]
  rw [hLHS, hRHS]
  have hpre : (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        ((ℍ.X ⊗ ℍ.X) ◁ ((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom)) =
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        (((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv) ▷ (ℍ.X ⊗ ℍ.X)) ≫
        (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).hom := by
    have hcoh : tensorμ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X ℍ.X ≫
          (((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
            (α_ ℍ.X ℍ.X ℍ.X).inv) ▷ (ℍ.X ⊗ ℍ.X)) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).hom =
        ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X)) ≫ tensorμ ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X ≫
          ((ℍ.X ⊗ ℍ.X) ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) := by
      simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom]; monoidal
    have hnatL := (tensorμ_natural_left (𝟙 ℍ.X) Δ[ℍ.X] ℍ.X ℍ.X).symm
    rw [id_tensorHom, id_whiskerRight, id_tensorHom] at hnatL
    have hnatR := (tensorμ_natural_left Δ[ℍ.X] (𝟙 ℍ.X) ℍ.X ℍ.X).symm
    rw [tensorHom_id, id_whiskerRight, tensorHom_id] at hnatR
    have hpL : (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ ((ℍ.X ◁ Δ[ℍ.X]) ▷ (ℍ.X ⊗ ℍ.X)) =
        ((Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) ⊗ₘ Δ[ℍ.X]) := by
      rw [← tensorHom_id (ℍ.X ◁ Δ[ℍ.X]) (ℍ.X ⊗ ℍ.X), tensorHom_comp_tensorHom, Category.comp_id]
    have hpR : (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ ((Δ[ℍ.X] ▷ ℍ.X) ▷ (ℍ.X ⊗ ℍ.X)) ≫
          ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X)) =
        ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom) ⊗ₘ Δ[ℍ.X]) := by
      rw [← comp_whiskerRight, ← tensorHom_id _ (ℍ.X ⊗ ℍ.X), tensorHom_comp_tensorHom,
        Category.comp_id]
    rw [whiskerLeft_comp (ℍ.X ⊗ ℍ.X), reassoc_of% hnatL, reassoc_of% hpL,
      comp_whiskerRight (Δ[ℍ.X] ▷ ℍ.X), Category.assoc, reassoc_of% hnatR, hcoh,
      reassoc_of% hpR, ComonObj.comul_assoc]
  rw [reassoc_of% hpre]

/-- If `ℍ.gamma` belongs to the cocommutativity class (`[IsInCocommClass ℍ.gamma]`), then `ℍ.gamma`
preserves comultiplication. -/
theorem gamma_comul (ℍ : HopfBrace C) [IsInCocommClass ℍ.gamma] :
    ℍ.gamma ≫ Δ[ℍ.X] =
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gamma ⊗ₘ ℍ.gamma) := by
  rw [ℍ.gamma_comul_eq, ℍ.gamma_comul_cocomm, IsInCocommClass.cocomm_smul (φ := ℍ.gamma)]

/-- If `(H₁, Γ_{H₁})` belongs to the cocommutativity class of `H₂` (`[IsInCocommClass ℍ.gamma]`),
then `ℍ.gamma` is a comonoid morphism `(ℍ.X ⊗ ℍ.X) ⟶ ℍ.X`. -/
theorem isComonHom_gamma (ℍ : HopfBrace C) [IsInCocommClass ℍ.gamma] :
    IsComonHom (M := ℍ.X ⊗ ℍ.X) ℍ.gamma where
  hom_counit := ℍ.gamma_counit
  hom_comul := by simp [ℍ.gamma_comul]

/-- If `(H₁, Γ_{H₁})` belongs to the cocommutativity class of `H₂` (`[IsInCocommClass ℍ.gamma]`),
then `(H₁, Γ_{H₁})` is a left `H₂`-module coalgebra. -/
theorem isLeftModCoalgebra_gamma (ℍ : HopfBrace C) [IsInCocommClass ℍ.gamma] :
    @IsLeftModCoalgebra C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ _ ℍ.gammaModObj := by
  let _ : BimonObj ℍ.X := ℍ.bimon₂
  let _ : ModObj ℍ.X ℍ.X := ℍ.gammaModObj
  refine ⟨?_, ?_⟩
  · simp
  · simpa using ℍ.gamma_comul

end HopfBrace

end GammaTheory

end Papers.arxiv_2603_22932
