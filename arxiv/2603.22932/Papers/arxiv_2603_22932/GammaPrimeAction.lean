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

public import Papers.arxiv_2603_22932.GammaAction

/-!
# Dual Action `Γ'`, Brace Characterization, and Cocommutativity Class for Hopf Braces

This module formalizes the `Γ'_{H₁}` structure theory of a Hopf brace `ℍ = (H₁, H₂)` from Section 2
of `arXiv:2603.22932v1`: the multiplicative characterization of Hopf braces via `Γ'_{H₁}`, the
left `H₂`-module algebra structure `(H₁, Γ'_{H₁})`, and the symmetric
monoidal cocommutativity-class comonoid / module-coalgebra theorem for `Γ'_{H₁}`.

## Main declarations

* `Papers.arxiv_2603_22932.compat_gammaPrimeActionOf_iff_gammaPrimeActionOf_mul`,
  `Papers.arxiv_2603_22932.isHopfBrace_iff_gammaPrime_mul₁`.
* `Papers.arxiv_2603_22932.HopfBrace.gammaPrimeModObj`,
  `Papers.arxiv_2603_22932.HopfBrace.isLeftModAlgebra_gammaPrime`.
* `Papers.arxiv_2603_22932.HopfBrace.gammaPrime_comul_eq`,
  `Papers.arxiv_2603_22932.HopfBrace.gammaPrime_comul`,
  `Papers.arxiv_2603_22932.HopfBrace.isComonHom_gammaPrime`,
  `Papers.arxiv_2603_22932.HopfBrace.isLeftModCoalgebra_gammaPrime`.

## Source correspondence

* `Modules_over_Hopf_braces.tex` (`arXiv:2603.22932v1`,
  Section 2, lines 586–614).

## Formalization Notes

None.
-/

public section

universe v u

namespace Papers.arxiv_2603_22932

open CategoryTheory MonoidalCategory MonObj ComonObj HopfObj
open scoped ModObj MonoidalLeftAction

/-! ### 4. Dual Operation `Γ'`: Brace Characterization, Module Algebra, and Cocommutativity Class -/

section GammaPrimeTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

private lemma gammaPrime_mul_coh (H : C) [ComonObj H] :
    (Δ[H] ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (β_ H (H ⊗ H)).hom) ≫
        (α_ H (H ⊗ H) H).inv ≫ (((Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H) ▷ H) ≫
        (α_ (H ⊗ H) (H ⊗ H) H).hom =
      (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
        ((H ⊗ H) ◁ ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)) := by
  have hL : (Δ[H] ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (β_ H (H ⊗ H)).hom) ≫
        (α_ H (H ⊗ H) H).inv ≫ ((Δ[H] ▷ (H ⊗ H)) ▷ H) =
      ((Δ[H] ≫ (Δ[H] ▷ H)) ▷ (H ⊗ H)) ≫ (α_ (H ⊗ H) H (H ⊗ H)).hom ≫
        ((H ⊗ H) ◁ (β_ H (H ⊗ H)).hom) ≫ (α_ (H ⊗ H) (H ⊗ H) H).inv := by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc]
  have hnat := (tensorμ_natural_left (𝟙 H) Δ[H] H H).symm
  rw [id_tensorHom, id_whiskerRight, id_tensorHom] at hnat
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hL, reassoc_of% hnat, ← comp_whiskerRight_assoc, ComonObj.comul_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  congr 2
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((H ⊗ H) ◁ ((β_ H H).hom ▷ H)) ⊗≫
          (((H ⊗ (H ⊗ H)) ◁ (β_ H H).hom) ≫ ((H ◁ (β_ H H).hom) ▷ (H ⊗ H))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((H ⊗ H) ◁ ((β_ H H).hom ▷ H)) ⊗≫
          (((H ◁ (β_ H H).hom) ▷ (H ⊗ H)) ≫ ((H ⊗ (H ⊗ H)) ◁ (β_ H H).hom)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by monoidal

/-- Equivalence between the `Γ'`-based brace compatibility equation and multiplicativity of
`gammaPrimeActionOf H 𝒮[H] μ[H] μ₂` over `μ[H]` for any Hopf monoid `H` and `μ₂ : H ⊗ H ⟶ H`. -/
theorem compat_gammaPrimeActionOf_iff_gammaPrimeActionOf_mul (H : C) [HopfObj H]
    (μ₂ : H ⊗ H ⟶ H) :
    ((H ◁ μ[H]) ≫ μ₂ =
        (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
          (gammaPrimeActionOf H 𝒮[H] μ[H] μ₂ ⊗ₘ μ₂) ≫ μ[H]) ↔
      ((H ◁ μ[H]) ≫ gammaPrimeActionOf H 𝒮[H] μ[H] μ₂ =
        (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
          (gammaPrimeActionOf H 𝒮[H] μ[H] μ₂ ⊗ₘ
            gammaPrimeActionOf H 𝒮[H] μ[H] μ₂) ≫ μ[H]) := by
  let Γ' := gammaPrimeActionOf H 𝒮[H] μ[H] μ₂
  constructor
  · intro hcompat
    have hL : (H ◁ μ[H]) ≫ Γ' =
        (Δ[H] ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (β_ H (H ⊗ H)).hom) ≫
          (α_ H (H ⊗ H) H).inv ≫ (((H ◁ μ[H]) ≫ μ₂) ⊗ₘ 𝒮[H]) ≫ μ[H] := by
      dsimp only [Γ']
      rw [gammaPrimeActionOf_def, whisker_exchange_assoc, associator_naturality_right_assoc,
        ← whiskerLeft_comp_assoc H (H ◁ μ[H]) (β_ H H).hom,
        BraidedCategory.braiding_naturality_right H μ[H],
        whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← tensorHom_id (H ◁ μ[H]) H,
        tensorHom_comp_tensorHom_assoc, Category.id_comp]
    have hsplit : (((Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫ (Γ' ⊗ₘ μ₂) ≫ μ[H]) ⊗ₘ 𝒮[H]) ≫ μ[H] =
        (((Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H) ▷ H) ≫ (α_ (H ⊗ H) (H ⊗ H) H).hom ≫
          (Γ' ⊗ₘ ((μ₂ ⊗ₘ 𝒮[H]) ≫ μ[H])) ≫ μ[H] := by
      rw [tensorHom_def _ 𝒮[H]]
      simp only [comp_whiskerRight, Category.assoc]
      rw [← whisker_exchange_assoc, ← Category.assoc ((Γ' ⊗ₘ μ₂) ▷ H),
        ← tensorHom_def (Γ' ⊗ₘ μ₂) 𝒮[H], MonObj.mul_assoc, associator_naturality_assoc,
        ← id_tensorHom H μ[H], tensorHom_comp_tensorHom_assoc, Category.comp_id]
    have hR : (Γ' ⊗ₘ Γ') =
        ((H ⊗ H) ◁ ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv)) ≫
          (Γ' ⊗ₘ ((μ₂ ⊗ₘ 𝒮[H]) ≫ μ[H])) := by
      change (Γ' ⊗ₘ gammaPrimeActionOf H 𝒮[H] μ[H] μ₂) = _
      rw [gammaPrimeActionOf_def,
        ← Category.assoc _ _ ((μ₂ ⊗ₘ 𝒮[H]) ≫ μ[H]),
        ← Category.assoc _ _ ((μ₂ ⊗ₘ 𝒮[H]) ≫ μ[H]),
        ← Category.assoc _ _ ((μ₂ ⊗ₘ 𝒮[H]) ≫ μ[H]),
        ← id_tensorHom (H ⊗ H) _, ← Category.id_comp Γ', tensorHom_comp_tensorHom]
      simp only [Category.id_comp, Category.assoc]
    rw [hL, hcompat, hsplit, hR]
    have hc := gammaPrime_mul_coh H
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hc ⊢
    rw [reassoc_of% hc]
  · intro hΓ'
    nth_rw 1 [mul₂_eq_mul₁_gammaPrimeActionOf H μ₂]
    have hL : (H ◁ μ[H]) ≫ (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫
          (α_ H H H).inv ≫ (Γ' ▷ H) ≫ μ[H] =
        (Δ[H] ▷ (H ⊗ H)) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (β_ H (H ⊗ H)).hom) ≫
          (α_ H (H ⊗ H) H).inv ≫ (((H ◁ μ[H]) ≫ Γ') ▷ H) ≫ μ[H] := by
      rw [whisker_exchange_assoc, associator_naturality_right_assoc,
        ← whiskerLeft_comp_assoc H (H ◁ μ[H]) (β_ H H).hom,
        BraidedCategory.braiding_naturality_right H μ[H],
        whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, comp_whiskerRight_assoc]
    have hsplit : (((Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫ (Γ' ⊗ₘ Γ') ≫ μ[H]) ▷ H) ≫ μ[H] =
        (((Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H) ▷ H) ≫ (α_ (H ⊗ H) (H ⊗ H) H).hom ≫
          (Γ' ⊗ₘ ((Γ' ▷ H) ≫ μ[H])) ≫ μ[H] := by
      simp only [comp_whiskerRight, Category.assoc]
      rw [MonObj.mul_assoc, ← tensorHom_id (Γ' ⊗ₘ Γ') H, associator_naturality_assoc,
        tensorHom_id, ← id_tensorHom H μ[H], tensorHom_comp_tensorHom_assoc]
      simp only [Category.comp_id]
    rw [hL, hΓ', hsplit, reassoc_of% (gammaPrime_mul_coh H),
      ← id_tensorHom (H ⊗ H) _, ← Category.id_comp Γ', tensorHom_comp_tensorHom_assoc]
    simp only [Category.id_comp, Category.assoc]
    rw [← mul₂_eq_mul₁_gammaPrimeActionOf H μ₂]

/-- Theorem 2.22: two `HopfObj` structures `hopf₁, hopf₂` sharing the ambient
`ComonObj H` form a Hopf brace if and only if `Γ'_{H₁}` distributes multiplicatively over
`hopf₁.mul`. -/
theorem isHopfBrace_iff_gammaPrime_mul₁ (H : C) [ComonObj H] (hopf₁ hopf₂ : HopfObj H)
    (h₁ : hopf₁.toComonObj = ‹ComonObj H›) (h₂ : hopf₂.toComonObj = ‹ComonObj H›) :
    IsHopfBrace H hopf₁ hopf₂ ↔
      (H ◁ hopf₁.mul) ≫ gammaPrimeActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul =
        (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
          (gammaPrimeActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul ⊗ₘ
            gammaPrimeActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul) ≫ hopf₁.mul := by
  have heq := @compat_gammaPrimeActionOf_iff_gammaPrimeActionOf_mul C _ _ _ H hopf₁ hopf₂.mul
  rw [h₁] at heq
  have hbr := compat_gamma_iff_compat_gammaPrime H hopf₁ hopf₂
  exact ⟨fun hb ↦ heq.mp (hbr.mp hb.mul₂_mul₁), fun h ↦ ⟨h₁, h₂, hbr.mpr (heq.mpr h)⟩⟩

namespace HopfBrace

/-- Multiplicativity of `ℍ.gammaPrime` with respect to `ℍ.mul₁`. -/
@[reassoc] theorem gammaPrime_mul₁ (ℍ : HopfBrace C) :
    (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.gammaPrime =
      (Δ[ℍ.X] ▷ (ℍ.X ⊗ ℍ.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        (ℍ.gammaPrime ⊗ₘ ℍ.gammaPrime) ≫ ℍ.mul₁ :=
  (isHopfBrace_iff_gammaPrime_mul₁ ℍ.X ℍ.hopf₁ ℍ.hopf₂ ℍ.toComonObj₁_eq ℍ.toComonObj₂_eq).mp
    ℍ.isHopfBrace

/-- Action of `ℍ.gammaPrime` on `ℍ.one₂` yields `(ρ_ ℍ.X).hom ≫ ε[ℍ.X] ≫ ℍ.one₁`. -/
@[reassoc (attr := simp)] theorem gammaPrime_one₂ (ℍ : HopfBrace C) :
    (ℍ.X ◁ ℍ.one₂) ≫ ℍ.gammaPrime = (ρ_ ℍ.X).hom ≫ ε[ℍ.X] ≫ ℍ.one₁ := by
  rw [gammaPrime_def, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc ℍ.X (ℍ.X ◁ ℍ.one₂) (β_ ℍ.X ℍ.X).hom,
    BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← tensorHom_id (ℍ.X ◁ ℍ.one₂) ℍ.X,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, mul₂_one₂,
    tensorHom_def'_assoc (ρ_ ℍ.X).hom ℍ.antipode₁, whisker_exchange_assoc]
  have hunit : (α_ ℍ.X ℍ.X (𝟙_ C)).hom ≫ (ℍ.X ◁ (β_ ℍ.X (𝟙_ C)).hom) ≫
      (α_ ℍ.X (𝟙_ C) ℍ.X).inv ≫ ((ρ_ ℍ.X).hom ▷ ℍ.X) = (ρ_ (ℍ.X ⊗ ℍ.X)).hom := by
    simp only [braiding_tensorUnit_right]; monoidal
  rw [reassoc_of% hunit, rightUnitor_naturality_assoc, antipode₁_right]

/-- Action of `ℍ.gammaPrime` on `ℍ.one₁` yields `(ρ_ ℍ.X).hom ≫ ε[ℍ.X] ≫ ℍ.one₁`. -/
@[reassoc (attr := simp)] theorem gammaPrime_one₁ (ℍ : HopfBrace C) :
    (ℍ.X ◁ ℍ.one₁) ≫ ℍ.gammaPrime = (ρ_ ℍ.X).hom ≫ ε[ℍ.X] ≫ ℍ.one₁ := by
  nth_rw 1 [ℍ.one₁_eq_one₂]; exact ℍ.gammaPrime_one₂

/-- Left unitality of `ℍ.gammaPrime` with respect to `ℍ.one₂`. -/
@[reassoc (attr := simp)] theorem one₂_gammaPrime (ℍ : HopfBrace C) :
    (ℍ.one₂ ▷ ℍ.X) ≫ ℍ.gammaPrime = (λ_ ℍ.X).hom := by
  rw [gammaPrime_def, ← comp_whiskerRight_assoc, one₂_comul, comp_whiskerRight_assoc]
  have h1 : ((ℍ.one₂ ⊗ₘ ℍ.one₂) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) =
      (α_ (𝟙_ C) (𝟙_ C) ℍ.X).hom ≫ (𝟙_ C ◁ (β_ (𝟙_ C) ℍ.X).hom) ≫ (α_ (𝟙_ C) ℍ.X (𝟙_ C)).inv ≫
        (((ℍ.one₂ ▷ ℍ.X) ≫ ℍ.mul₂) ⊗ₘ (ℍ.one₂ ≫ ℍ.antipode₁)) := by
    rw [← tensorHom_id (ℍ.one₂ ⊗ₘ ℍ.one₂) ℍ.X, associator_naturality_assoc, tensorHom_id,
      tensorHom_def_assoc ℍ.one₂ (ℍ.one₂ ▷ ℍ.X), ← whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_left, whiskerLeft_comp_assoc,
      ← whisker_exchange_assoc ℍ.one₂, ← tensorHom_def_assoc ℍ.one₂ (ℍ.X ◁ ℍ.one₂),
      ← id_tensorHom ℍ.X ℍ.one₂, associator_inv_naturality_assoc, tensorHom_id,
      tensorHom_comp_tensorHom]
  rw [reassoc_of% h1, one₂_mul₂, ← ℍ.one₁_eq_one₂, one₁_antipode₁,
    tensorHom_def_assoc (λ_ ℍ.X).hom ℍ.one₁, mul₁_one₁]
  simp only [braiding_tensorUnit_left]; monoidal

/-- Left unitality of `ℍ.gammaPrime` with respect to `ℍ.one₁`. -/
@[reassoc (attr := simp)] theorem one₁_gammaPrime (ℍ : HopfBrace C) :
    (ℍ.one₁ ▷ ℍ.X) ≫ ℍ.gammaPrime = (λ_ ℍ.X).hom := by
  rw [ℍ.one₁_eq_one₂, one₂_gammaPrime]

private lemma cancel_right_mul₁ (ℍ : HopfBrace C) {D X : C} [ComonObj D] (m : D ⟶ ℍ.X)
    [IsComonHom m] {f₁ f₂ : D ⊗ X ⟶ ℍ.X}
    (h : (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (D ◁ (β_ D X).hom) ≫ (α_ D X D).inv ≫ (f₁ ⊗ₘ m) ≫ ℍ.mul₁ =
      (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (D ◁ (β_ D X).hom) ≫ (α_ D X D).inv ≫ (f₂ ⊗ₘ m) ≫ ℍ.mul₁) :
    f₁ = f₂ := by
  have hinv : ∀ (f : D ⊗ X ⟶ ℍ.X),
      (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (D ◁ (β_ D X).hom) ≫ (α_ D X D).inv ≫
        (((Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (D ◁ (β_ D X).hom) ≫ (α_ D X D).inv ≫
          (f ⊗ₘ m) ≫ ℍ.mul₁) ⊗ₘ (m ≫ ℍ.antipode₁)) ≫ ℍ.mul₁ = f := by
    intro f
    rw [tensorHom_def' _ (m ≫ ℍ.antipode₁)]
    simp only [comp_whiskerRight, Category.assoc]
    rw [ℍ.mul₁_assoc, tensorHom_def' f m, comp_whiskerRight_assoc,
      associator_naturality_left_assoc f ℍ.X ℍ.X, associator_naturality_middle_assoc]
    have hbraid : (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (D ◁ (β_ D X).hom) ≫ (α_ D X D).inv ≫
          ((Δ[D] ▷ X) ▷ D) ≫ ((α_ D D X).hom ▷ D) ≫ ((D ◁ (β_ D X).hom) ▷ D) ≫
          ((α_ D X D).inv ▷ D) =
        (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (D ◁ (β_ D X).hom) ≫ (D ◁ (X ◁ Δ[D])) ≫
          (α_ D X (D ⊗ D)).inv ≫ (α_ (D ⊗ X) D D).inv := by
      have hco : (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (D ◁ (β_ D X).hom) ≫ (α_ D X D).inv ≫
            ((Δ[D] ▷ X) ▷ D) =
          ((Δ[D] ≫ (D ◁ Δ[D])) ▷ X) ≫ ((α_ D D D).inv ▷ X) ≫ (α_ (D ⊗ D) D X).hom ≫
            ((D ⊗ D) ◁ (β_ D X).hom) ≫ (α_ (D ⊗ D) X D).inv := by
        rw [← associator_inv_naturality_left, whisker_exchange_assoc,
          ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_assoc,
          comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
          ← comp_whiskerRight_assoc (α_ D D D).hom, Iso.hom_inv_id, id_whiskerRight,
          Category.id_comp]
      have hcoh : ((α_ D D D).inv ▷ X) ≫ (α_ (D ⊗ D) D X).hom ≫ ((D ⊗ D) ◁ (β_ D X).hom) ≫
            (α_ (D ⊗ D) X D).inv ≫ ((α_ D D X).hom ▷ D) ≫ ((D ◁ (β_ D X).hom) ▷ D) ≫
            ((α_ D X D).inv ▷ D) =
          (α_ D (D ⊗ D) X).hom ≫ (D ◁ (β_ (D ⊗ D) X).hom) ≫ (α_ D X (D ⊗ D)).inv ≫
            (α_ (D ⊗ X) D D).inv := by
        simp only [BraidedCategory.braiding_tensor_left_hom]; monoidal
      rw [reassoc_of% hco, hcoh, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
        ← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_left, whiskerLeft_comp_assoc]
    have hm : (m ⊗ₘ (m ≫ ℍ.antipode₁)) = (m ⊗ₘ m) ≫ (ℍ.X ◁ ℍ.antipode₁) := by
      symm; rw [← id_tensorHom ℍ.X ℍ.antipode₁, tensorHom_comp_tensorHom, Category.comp_id]
    have hpre : (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (D ◁ (β_ D X).hom) ≫ (α_ D X D).inv ≫
          ((D ⊗ X) ◁ (m ≫ ℍ.antipode₁)) ≫ ((Δ[D] ▷ X) ▷ ℍ.X) ≫ ((α_ D D X).hom ▷ ℍ.X) ≫
          ((D ◁ (β_ D X).hom) ▷ ℍ.X) ≫ ((α_ D X D).inv ▷ ℍ.X) ≫ (α_ (D ⊗ X) D ℍ.X).hom =
        (Δ[D] ▷ X) ≫ (α_ D D X).hom ≫ (D ◁ (β_ D X).hom) ≫ (D ◁ (X ◁ Δ[D])) ≫
          (α_ D X (D ⊗ D)).inv ≫ ((D ⊗ X) ◁ (D ◁ (m ≫ ℍ.antipode₁))) := by
      rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
        whisker_exchange_assoc, associator_naturality_right, reassoc_of% hbraid,
        Iso.inv_hom_id_assoc]
    rw [reassoc_of% hpre, ← whiskerLeft_comp_assoc (D ⊗ X),
      ← tensorHom_def' m (m ≫ ℍ.antipode₁), hm, whiskerLeft_comp_assoc (D ⊗ X),
      associator_inv_naturality_right_assoc D X Δ[D], ← whiskerLeft_comp_assoc (D ⊗ X) Δ[D],
      ← IsComonHom.hom_comul, whiskerLeft_comp_assoc (D ⊗ X) m Δ[ℍ.X],
      ← whiskerLeft_comp_assoc (D ⊗ X) Δ[ℍ.X], whisker_exchange_assoc f,
      ← whiskerLeft_comp_assoc ℍ.X _ ℍ.mul₁, Category.assoc Δ[ℍ.X], ℍ.antipode₁_right,
      whisker_exchange_assoc f m, ← whiskerLeft_comp_assoc ℍ.X m, IsComonHom.hom_counit_assoc,
      whiskerLeft_comp_assoc ℍ.X ε[D] ℍ.one₁, ← whisker_exchange_assoc f ε[D], ℍ.mul₁_one₁,
      rightUnitor_naturality, ← associator_inv_naturality_right_assoc,
      ← whiskerLeft_comp_assoc D (β_ D X).hom (X ◁ ε[D]),
      ← BraidedCategory.braiding_naturality_left, whiskerLeft_comp_assoc,
      ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_counit]
    have hunit : ((ρ_ D).inv ▷ X) ≫ (α_ D (𝟙_ C) X).hom ≫ (D ◁ (β_ (𝟙_ C) X).hom) ≫
        (α_ D X (𝟙_ C)).inv ≫ (ρ_ (D ⊗ X)).hom = 𝟙 (D ⊗ X) := by
      simp only [braiding_tensorUnit_left]; monoidal
    rw [reassoc_of% hunit]
  rw [← hinv f₁, h, hinv f₂]

/-- Action associativity of `ℍ.gammaPrime` with respect to `ℍ.mul₂`:
`Γ'_{H₁}(g ∘ h, x) = Γ'_{H₁}(g, Γ'_{H₁}(h, x))`. -/
@[reassoc (attr := simp)] theorem mul₂_gammaPrime (ℍ : HopfBrace C) :
    (ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gammaPrime =
      (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gammaPrime) ≫ ℍ.gammaPrime := by
  let _ : IsComonHom (M := ℍ.X ⊗ ℍ.X) ℍ.mul₂ := ℍ.isComonHom_mul₂
  apply ℍ.cancel_right_mul₁ ℍ.mul₂
  have h1 : (Δ[ℍ.X ⊗ ℍ.X] ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (β_ (ℍ.X ⊗ ℍ.X) ℍ.X).hom) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫
        (((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gammaPrime) ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁ =
      (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.mul₂) ≫ ℍ.mul₂ := by
    have hf : (((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gammaPrime) ⊗ₘ ℍ.mul₂) =
        ((ℍ.mul₂ ▷ ℍ.X) ⊗ₘ ℍ.mul₂) ≫ (ℍ.gammaPrime ▷ ℍ.X) := by
      symm; rw [← tensorHom_id ℍ.gammaPrime ℍ.X, tensorHom_comp_tensorHom, Category.comp_id]
    have hb : ((ℍ.X ⊗ ℍ.X) ◁ (β_ (ℍ.X ⊗ ℍ.X) ℍ.X).hom) ≫
          (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫ ((ℍ.mul₂ ▷ ℍ.X) ⊗ₘ ℍ.mul₂) =
        (ℍ.mul₂ ⊗ₘ (ℍ.mul₂ ▷ ℍ.X)) ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv := by
      rw [← tensorHom_id ℍ.mul₂ ℍ.X, ← associator_inv_naturality, ← Category.assoc,
        tensorHom_def ℍ.mul₂ (ℍ.mul₂ ⊗ₘ 𝟙 ℍ.X), tensorHom_def ℍ.mul₂ (𝟙 ℍ.X ⊗ₘ ℍ.mul₂)]
      simp only [Category.assoc]
      rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
        ← BraidedCategory.braiding_naturality, whiskerLeft_comp_assoc]
    rw [hf, Category.assoc ((ℍ.mul₂ ▷ ℍ.X) ⊗ₘ ℍ.mul₂), reassoc_of% hb,
      ← tensorHom_id ℍ.mul₂ ℍ.X, ← associator_naturality_assoc, tensorHom_id,
      ← comp_whiskerRight_assoc, ← IsComonHom.hom_comul, comp_whiskerRight_assoc,
      ← ℍ.mul₂_eq_mul₁_gammaPrime, ℍ.mul₂_assoc]
  have h2 : (Δ[ℍ.X ⊗ ℍ.X] ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (β_ (ℍ.X ⊗ ℍ.X) ℍ.X).hom) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫
        (((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gammaPrime) ≫ ℍ.gammaPrime) ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁ =
      (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.mul₂) ≫ ℍ.mul₂ := by
    symm
    nth_rw 1 [ℍ.mul₂_eq_mul₁_gammaPrime]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [ℍ.mul₂_mul₁_gammaPrime]
    have hnat : (ℍ.X ◁ (ℍ.gammaPrime ▷ ℍ.X)) ≫ (Δ[ℍ.X] ▷ (ℍ.X ⊗ ℍ.X)) ≫
          tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gammaPrime ⊗ₘ ℍ.mul₂) =
        (Δ[ℍ.X] ▷ ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X)) ≫ tensorμ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X ≫
          (((ℍ.X ◁ ℍ.gammaPrime) ≫ ℍ.gammaPrime) ⊗ₘ ℍ.mul₂) := by
      rw [whisker_exchange_assoc, ← tensorHom_id ℍ.gammaPrime ℍ.X, tensorμ_natural_right_assoc,
        whiskerLeft_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [reassoc_of% hnat]
    have hcoh : (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (Δ[ℍ.X] ▷ ℍ.X)) ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫
          (ℍ.X ◁ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom)) ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).inv) ≫
          (Δ[ℍ.X] ▷ ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X)) ≫ tensorμ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X =
        (Δ[ℍ.X ⊗ ℍ.X] ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
          ((ℍ.X ⊗ ℍ.X) ◁ (β_ (ℍ.X ⊗ ℍ.X) ℍ.X).hom) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫
          ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X)) := by
      rw [Comon.tensorObj_comul, comp_whiskerRight_assoc]
      have hΔ : (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (Δ[ℍ.X] ▷ ℍ.X)) ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫
            (ℍ.X ◁ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom)) ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).inv) ≫
            (Δ[ℍ.X] ▷ ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X)) =
          ((Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ▷ ℍ.X) ≫
            ((α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
              ((ℍ.X ⊗ ℍ.X) ◁ ((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
                (α_ ℍ.X ℍ.X ℍ.X).inv))) := by
        rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
          whisker_exchange]
        simp only [whiskerLeft_comp, Category.assoc]
        rw [← associator_naturality_left_assoc, ← associator_naturality_middle_assoc,
          ← comp_whiskerRight_assoc, ← tensorHom_def Δ[ℍ.X] Δ[ℍ.X]]
      rw [reassoc_of% hΔ]
      refine congrArg (((Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ▷ ℍ.X) ≫ ·) ?_
      simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom]
      calc
        _ = 𝟙 _ ⊗≫ (((ℍ.X ⊗ (ℍ.X ⊗ ℍ.X)) ◁ (β_ ℍ.X ℍ.X).hom) ≫
              ((ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ▷ (ℍ.X ⊗ ℍ.X))) ⊗≫
              ((ℍ.X ⊗ ℍ.X) ◁ ((β_ ℍ.X ℍ.X).hom ▷ ℍ.X)) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ (((ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ▷ (ℍ.X ⊗ ℍ.X)) ≫
              ((ℍ.X ⊗ (ℍ.X ⊗ ℍ.X)) ◁ (β_ ℍ.X ℍ.X).hom)) ⊗≫
              ((ℍ.X ⊗ ℍ.X) ◁ ((β_ ℍ.X ℍ.X).hom ▷ ℍ.X)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
        _ = _ := by monoidal
    rw [reassoc_of% hcoh, ← tensorHom_id (α_ ℍ.X ℍ.X ℍ.X).hom (ℍ.X ⊗ ℍ.X),
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rw [h1, h2]

/-- Left `H₂`-module structure `(H₁, Γ'_{H₁})` on `ℍ.X` induced by `ℍ.gammaPrime`. -/
@[expose, instance_reducible]
def gammaPrimeModObj (ℍ : HopfBrace C) : @ModObj C _ _ C _ _ ℍ.X ℍ.mon₂ ℍ.X :=
  let _ : MonObj ℍ.X := ℍ.mon₂
  { smul := ℍ.gammaPrime
    one_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso]
      exact ℍ.one₂_gammaPrime
    mul_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
        selfLeftAction_actionAssocIso]
      exact ℍ.mul₂_gammaPrime }

/-- The action morphism of `ℍ.gammaPrimeModObj` is `ℍ.gammaPrime`. -/
@[simp] lemma gammaPrimeModObj_smul (ℍ : HopfBrace C) :
    (@ModObj.smul C _ _ C _ _ ℍ.X ℍ.mon₂ ℍ.X ℍ.gammaPrimeModObj) = ℍ.gammaPrime := by rfl

/-- In any Hopf brace `ℍ = (H₁, H₂)`, `(H₁, Γ'_{H₁})` is a left `H₂`-module algebra. -/
theorem isLeftModAlgebra_gammaPrime (ℍ : HopfBrace C) :
    @IsLeftModAlgebra C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj := by
  let _ : BimonObj ℍ.X := ℍ.bimon₂
  refine @IsLeftModAlgebra.mk C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ ℍ.mon₁ ℍ.gammaPrimeModObj ?_ ?_
  · simp
  · simpa using ℍ.gammaPrime_mul₁

/-- Counit compatibility of `ℍ.gammaPrime`:
`ℍ.gammaPrime ≫ ε[ℍ.X] = (ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ (λ_ (𝟙_ C)).hom`. -/
@[reassoc (attr := simp)] theorem gammaPrime_counit (ℍ : HopfBrace C) :
    ℍ.gammaPrime ≫ ε[ℍ.X] = (ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ (λ_ (𝟙_ C)).hom := by
  simp only [gammaPrime_def, Category.assoc]
  rw [mul₁_counit, ← Category.assoc (ℍ.mul₂ ⊗ₘ ℍ.antipode₁), tensorHom_comp_tensorHom,
    mul₂_counit, antipode₁_counit]
  have h1 : (((ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ ε[ℍ.X]) =
      ((ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ⊗ₘ ε[ℍ.X]) ≫ ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C) := by
    symm; rw [← tensorHom_id (λ_ (𝟙_ C)).hom (𝟙_ C), tensorHom_comp_tensorHom, Category.comp_id]
  have h2 : (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫ ((ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ⊗ₘ ε[ℍ.X]) =
      (ε[ℍ.X] ⊗ₘ (ε[ℍ.X] ⊗ₘ ε[ℍ.X])) ≫ (𝟙_ C ◁ (β_ (𝟙_ C) (𝟙_ C)).hom) ≫
        (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv := by
    rw [← associator_inv_naturality, ← Category.assoc, ← id_tensorHom ℍ.X (β_ ℍ.X ℍ.X).hom,
      tensorHom_comp_tensorHom, Category.id_comp, ← BraidedCategory.braiding_naturality,
      ← Category.comp_id ε[ℍ.X], ← tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom,
      Category.assoc]
  have h3 : (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ε[ℍ.X] ⊗ₘ (ε[ℍ.X] ⊗ₘ ε[ℍ.X])) =
      (ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom := by
    rw [← associator_naturality, ← Category.assoc, ← tensorHom_id Δ[ℍ.X] ℍ.X,
      tensorHom_comp_tensorHom, ComonObj.counit_comul_hom, ← tensorHom_id (λ_ (𝟙_ C)).inv (𝟙_ C)]
    symm
    simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
  rw [h1, Category.assoc ((ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ⊗ₘ ε[ℍ.X]), reassoc_of% h2, reassoc_of% h3]
  simp only [braiding_tensorUnit_left]; monoidal

end HopfBrace

end GammaPrimeTheory

section SymmetricGammaPrime

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]

private lemma braid_four_cancel_swap (H₂ H₃ H₄ X₂ : C) :
    (H₂ ◁ (β_ (H₃ ⊗ H₄) X₂).hom) ≫ (H₂ ◁ (X₂ ◁ (β_ H₃ H₄).hom)) ≫
        (H₂ ◁ (α_ X₂ H₄ H₃).inv) ≫ (α_ H₂ (X₂ ⊗ H₄) H₃).inv ≫
        ((α_ H₂ X₂ H₄).inv ▷ H₃) ≫ ((β_ (H₂ ⊗ X₂) H₄).hom ▷ H₃) ≫
        (α_ H₄ (H₂ ⊗ X₂) H₃).hom =
      (α_ H₂ (H₃ ⊗ H₄) X₂).inv ≫ ((α_ H₂ H₃ H₄).inv ▷ X₂) ≫
        ((β_ (H₂ ⊗ H₃) H₄).hom ▷ X₂) ≫ (α_ H₄ (H₂ ⊗ H₃) X₂).hom ≫
        (H₄ ◁ (α_ H₂ H₃ X₂).hom) ≫ (H₄ ◁ (H₂ ◁ (β_ H₃ X₂).hom)) ≫
        (H₄ ◁ (α_ H₂ X₂ H₃).inv) := by
  have hL : (β_ (H₃ ⊗ H₄) X₂).hom ≫ (X₂ ◁ (β_ H₃ H₄).hom) =
      ((β_ H₃ H₄).hom ▷ X₂) ≫ (α_ H₄ H₃ X₂).hom ≫ (H₄ ◁ (β_ H₃ X₂).hom) ≫
        (α_ H₄ X₂ H₃).inv ≫ ((β_ H₄ X₂).hom ▷ H₃) ≫ (α_ X₂ H₄ H₃).hom := by
    rw [← BraidedCategory.braiding_naturality_left]
    simp only [BraidedCategory.braiding_tensor_left_hom]
  have hL' := congrArg (H₂ ◁ ·) hL
  simp only [whiskerLeft_comp] at hL'
  rw [← Category.assoc (H₂ ◁ (β_ (H₃ ⊗ H₄) X₂).hom), hL']
  simp only [Category.assoc]
  have hca : (H₂ ◁ (α_ X₂ H₄ H₃).hom) ≫ (H₂ ◁ (α_ X₂ H₄ H₃).inv) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  rw [← Category.assoc (H₂ ◁ (α_ X₂ H₄ H₃).hom), hca, Category.id_comp]
  have hcancel : (H₂ ◁ ((β_ H₄ X₂).hom ▷ H₃)) ≫ (α_ H₂ (X₂ ⊗ H₄) H₃).inv ≫
        ((α_ H₂ X₂ H₄).inv ▷ H₃) ≫ ((β_ (H₂ ⊗ X₂) H₄).hom ▷ H₃) =
      (α_ H₂ (H₄ ⊗ X₂) H₃).inv ≫ ((α_ H₂ H₄ X₂).inv ▷ H₃) ≫
        (((β_ H₂ H₄).hom ▷ X₂) ▷ H₃) ≫ ((α_ H₄ H₂ X₂).hom ▷ H₃) := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight,
      ← comp_whiskerRight, BraidedCategory.braiding_tensor_left_hom, Iso.inv_hom_id_assoc,
      ← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp,
      comp_whiskerRight, comp_whiskerRight]
  have ha1 : (H₂ ◁ (α_ H₄ X₂ H₃).inv) ≫ (α_ H₂ (H₄ ⊗ X₂) H₃).inv ≫ ((α_ H₂ H₄ X₂).inv ▷ H₃) =
      (α_ H₂ H₄ (X₂ ⊗ H₃)).inv ≫ (α_ (H₂ ⊗ H₄) X₂ H₃).inv := by monoidal
  have ha2 : (H₂ ◁ (α_ H₄ H₃ X₂).hom) ≫ (α_ H₂ H₄ (H₃ ⊗ X₂)).inv =
      (α_ H₂ (H₄ ⊗ H₃) X₂).inv ≫ ((α_ H₂ H₄ H₃).inv ▷ X₂) ≫ (α_ (H₂ ⊗ H₄) H₃ X₂).hom := by
    monoidal
  rw [reassoc_of% hcancel, reassoc_of% ha1, associator_inv_naturality_right_assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc, reassoc_of% ha2,
    ← associator_naturality_left_assoc]
  have ha3 : ((H₄ ⊗ H₂) ◁ (β_ H₃ X₂).hom) ≫ (α_ (H₄ ⊗ H₂) X₂ H₃).inv ≫
        ((α_ H₄ H₂ X₂).hom ▷ H₃) ≫ (α_ H₄ (H₂ ⊗ X₂) H₃).hom =
      (α_ (H₄ ⊗ H₂) H₃ X₂).inv ≫ ((α_ H₄ H₂ H₃).hom ▷ X₂) ≫ (α_ H₄ (H₂ ⊗ H₃) X₂).hom ≫
        (H₄ ◁ (α_ H₂ H₃ X₂).hom) ≫ (H₄ ◁ (H₂ ◁ (β_ H₃ X₂).hom)) ≫ (H₄ ◁ (α_ H₂ X₂ H₃).inv) := by
    monoidal
  rw [ha3]
  have hbraidL : (H₂ ◁ ((β_ H₃ H₄).hom ▷ X₂)) ≫ (α_ H₂ (H₄ ⊗ H₃) X₂).inv ≫
        ((α_ H₂ H₄ H₃).inv ▷ X₂) ≫ (((β_ H₂ H₄).hom ▷ H₃) ▷ X₂) ≫
        (α_ (H₄ ⊗ H₂) H₃ X₂).hom ≫ (α_ (H₄ ⊗ H₂) H₃ X₂).inv ≫ ((α_ H₄ H₂ H₃).hom ▷ X₂) =
      (α_ H₂ (H₃ ⊗ H₄) X₂).inv ≫ ((α_ H₂ H₃ H₄).inv ▷ X₂) ≫ ((β_ (H₂ ⊗ H₃) H₄).hom ▷ X₂) := by
    rw [Iso.hom_inv_id_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      ← comp_whiskerRight, ← comp_whiskerRight, BraidedCategory.braiding_tensor_left_hom]
    simp only [comp_whiskerRight]
    rw [← comp_whiskerRight_assoc (α_ H₂ H₃ H₄).inv, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  simpa only [Category.assoc] using congrArg (· ≫ (α_ H₄ (H₂ ⊗ H₃) X₂).hom ≫
    (H₄ ◁ (α_ H₂ H₃ X₂).hom) ≫ (H₄ ◁ (H₂ ◁ (β_ H₃ X₂).hom)) ≫ (H₄ ◁ (α_ H₂ X₂ H₃).inv)) hbraidL

private lemma braid_six_swap (H₁ H₂ H₃ H₄ X₁ X₂ : C) :
    (α_ (H₁ ⊗ H₂) (H₃ ⊗ H₄) (X₁ ⊗ X₂)).hom ≫
        ((H₁ ⊗ H₂) ◁ (β_ (H₃ ⊗ H₄) (X₁ ⊗ X₂)).hom) ≫
        (α_ (H₁ ⊗ H₂) (X₁ ⊗ X₂) (H₃ ⊗ H₄)).inv ≫ (tensorμ H₁ H₂ X₁ X₂ ▷ (H₃ ⊗ H₄)) ≫
        (((H₁ ⊗ X₁) ⊗ (H₂ ⊗ X₂)) ◁ (β_ H₃ H₄).hom) ≫ tensorμ (H₁ ⊗ X₁) (H₂ ⊗ X₂) H₄ H₃ =
      ((α_ H₁ H₂ (H₃ ⊗ H₄)).hom ▷ (X₁ ⊗ X₂)) ≫ ((H₁ ◁ (α_ H₂ H₃ H₄).inv) ▷ (X₁ ⊗ X₂)) ≫
        tensorμ H₁ ((H₂ ⊗ H₃) ⊗ H₄) X₁ X₂ ≫
        ((H₁ ⊗ X₁) ◁ (((β_ (H₂ ⊗ H₃) H₄).hom ▷ X₂) ≫ (α_ H₄ (H₂ ⊗ H₃) X₂).hom ≫
          (H₄ ◁ ((α_ H₂ H₃ X₂).hom ≫ (H₂ ◁ (β_ H₃ X₂).hom) ≫ (α_ H₂ X₂ H₃).inv)))) ≫
        (α_ (H₁ ⊗ X₁) H₄ ((H₂ ⊗ X₂) ⊗ H₃)).inv := by
  have htμ : (α_ (H₁ ⊗ H₂) (X₁ ⊗ X₂) (H₃ ⊗ H₄)).inv ≫ (tensorμ H₁ H₂ X₁ X₂ ▷ (H₃ ⊗ H₄)) =
      ((H₁ ⊗ H₂) ◁ (α_ X₁ X₂ (H₃ ⊗ H₄)).hom) ≫ tensorμ H₁ H₂ X₁ (X₂ ⊗ (H₃ ⊗ H₄)) ≫
        ((H₁ ⊗ X₁) ◁ (α_ H₂ X₂ (H₃ ⊗ H₄)).inv) ≫ (α_ (H₁ ⊗ X₁) (H₂ ⊗ X₂) (H₃ ⊗ H₄)).inv := by
    simp only [tensorμ]; monoidal
  rw [BraidedCategory.braiding_tensor_right_hom]
  simp only [whiskerLeft_comp, Category.assoc]
  have hmid : ((H₁ ⊗ H₂) ◁ (α_ X₁ X₂ (H₃ ⊗ H₄)).inv) ≫
      ((H₁ ⊗ H₂) ◁ (α_ X₁ X₂ (H₃ ⊗ H₄)).hom) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  rw [reassoc_of% htμ, ← Category.assoc ((H₁ ⊗ H₂) ◁ (α_ X₁ X₂ (H₃ ⊗ H₄)).inv), hmid,
    Category.id_comp, ← id_tensorHom X₁ (β_ (H₃ ⊗ H₄) X₂).hom, tensorμ_natural_right_assoc,
    whiskerLeft_id, id_tensorHom]
  have htail2 : ((H₁ ⊗ X₁) ◁ (α_ H₂ X₂ (H₃ ⊗ H₄)).inv) ≫
        (α_ (H₁ ⊗ X₁) (H₂ ⊗ X₂) (H₃ ⊗ H₄)).inv ≫
        (((H₁ ⊗ X₁) ⊗ (H₂ ⊗ X₂)) ◁ (β_ H₃ H₄).hom) ≫ tensorμ (H₁ ⊗ X₁) (H₂ ⊗ X₂) H₄ H₃ =
      ((H₁ ⊗ X₁) ◁ (H₂ ◁ (X₂ ◁ (β_ H₃ H₄).hom))) ≫ ((H₁ ⊗ X₁) ◁ (H₂ ◁ (α_ X₂ H₄ H₃).inv)) ≫
        ((H₁ ⊗ X₁) ◁ (α_ H₂ (X₂ ⊗ H₄) H₃).inv) ≫ ((H₁ ⊗ X₁) ◁ ((α_ H₂ X₂ H₄).inv ▷ H₃)) ≫
        ((H₁ ⊗ X₁) ◁ ((β_ (H₂ ⊗ X₂) H₄).hom ▷ H₃)) ≫ ((H₁ ⊗ X₁) ◁ (α_ H₄ (H₂ ⊗ X₂) H₃).hom) ≫
        (α_ (H₁ ⊗ X₁) H₄ ((H₂ ⊗ X₂) ⊗ H₃)).inv := by
    simp only [tensorμ]; monoidal
  rw [htail2]
  have hmid4 := congrArg ((H₁ ⊗ X₁) ◁ ·) (braid_four_cancel_swap H₂ H₃ H₄ X₂)
  simp only [whiskerLeft_comp] at hmid4
  rw [reassoc_of% hmid4]
  have hX₁ : (α_ (H₁ ⊗ H₂) (H₃ ⊗ H₄) (X₁ ⊗ X₂)).hom ≫
        ((H₁ ⊗ H₂) ◁ (α_ (H₃ ⊗ H₄) X₁ X₂).inv) ≫ ((H₁ ⊗ H₂) ◁ ((β_ (H₃ ⊗ H₄) X₁).hom ▷ X₂)) ≫
        ((H₁ ⊗ H₂) ◁ (α_ X₁ (H₃ ⊗ H₄) X₂).hom) ≫ tensorμ H₁ H₂ X₁ ((H₃ ⊗ H₄) ⊗ X₂) ≫
        ((H₁ ⊗ X₁) ◁ (α_ H₂ (H₃ ⊗ H₄) X₂).inv) ≫ ((H₁ ⊗ X₁) ◁ ((α_ H₂ H₃ H₄).inv ▷ X₂)) =
      ((α_ H₁ H₂ (H₃ ⊗ H₄)).hom ▷ (X₁ ⊗ X₂)) ≫ ((H₁ ◁ (α_ H₂ H₃ H₄).inv) ▷ (X₁ ⊗ X₂)) ≫
        tensorμ H₁ ((H₂ ⊗ H₃) ⊗ H₄) X₁ X₂ := by
    simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom]; monoidal
  rw [reassoc_of% hX₁]

namespace HopfBrace

/-- Symmetric-monoidal comultiplication identity for `ℍ.gammaPrime`. -/
theorem gammaPrime_comul_eq (ℍ : HopfBrace C) :
    ℍ.gammaPrime ≫ Δ[ℍ.X] =
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.antipode₁ ⊗ₘ ℍ.gammaPrime))) ≫
        (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫ (((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.mul₁) ▷ ℍ.X) := by
  have hLHS : ℍ.gammaPrime ≫ Δ[ℍ.X] =
      ((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ ((((Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ⊗ₘ
          (Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom)) ≫ tensorμ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X)) ≫
        (((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) ⊗ₘ ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁)) := by
    rw [gammaPrime_def]
    simp only [Category.assoc]
    rw [ℍ.mul₁_comul, ← Category.assoc (ℍ.mul₂ ⊗ₘ ℍ.antipode₁), tensorHom_comp_tensorHom,
      ℍ.mul₂_comul, ℍ.antipode₁_comul,
      ← Category.assoc Δ[ℍ.X] (β_ ℍ.X ℍ.X).hom (ℍ.antipode₁ ⊗ₘ ℍ.antipode₁),
      ← Category.assoc (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]),
      ← tensorHom_comp_tensorHom ((Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X)
        (Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) (ℍ.mul₂ ⊗ₘ ℍ.mul₂) (ℍ.antipode₁ ⊗ₘ ℍ.antipode₁),
      Category.assoc _ ((ℍ.mul₂ ⊗ₘ ℍ.mul₂) ⊗ₘ (ℍ.antipode₁ ⊗ₘ ℍ.antipode₁)),
      tensorμ_natural_assoc, tensorHom_comp_tensorHom]
  have hRHS : (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.antipode₁ ⊗ₘ ℍ.gammaPrime))) ≫
        (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫ (((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.mul₁) ▷ ℍ.X) =
      ((Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.X ◁ ((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
            (α_ ℍ.X ℍ.X ℍ.X).inv)))) ≫
        (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X)).inv) ≫
        (((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) ⊗ₘ ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁)) := by
    have hs : (ℍ.antipode₁ ⊗ₘ ℍ.gammaPrime) =
        (ℍ.X ◁ ((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
          (α_ ℍ.X ℍ.X ℍ.X).inv)) ≫ (ℍ.antipode₁ ⊗ₘ ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁)) := by
      rw [gammaPrime_def, tensorHom_def ℍ.antipode₁]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
        ← whisker_exchange_assoc, ← whiskerLeft_comp ℍ.X (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ℍ.mul₁,
        ← tensorHom_def ℍ.antipode₁ ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁)]
    rw [hs, comp_whiskerRight (ℍ.mul₂ ▷ ℍ.X) ℍ.mul₁ ℍ.X]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [tensorHom_def ℍ.antipode₁ ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁), whiskerLeft_comp,
      Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      whisker_exchange, ← Category.assoc ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.antipode₁ ▷ _)),
      associator_inv_naturality_middle, Category.assoc, ← comp_whiskerRight_assoc,
      ← tensorHom_def' ℍ.mul₂ ℍ.antipode₁, ← comp_whiskerRight_assoc,
      ← tensorHom_def ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁)]
  rw [hLHS, hRHS]
  refine congrArg (· ≫ (((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) ⊗ₘ
    ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁))) ?_
  have hprefL : (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ ((((Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ⊗ₘ
          (Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom)) ≫ tensorμ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X) =
      (ℍ.X ◁ Δ[ℍ.X]) ≫ ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ▷ (ℍ.X ⊗ ℍ.X)) ≫
        (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)).hom ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (β_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)).hom) ≫
        (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)).inv ≫ (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ▷ (ℍ.X ⊗ ℍ.X)) ≫
        (((ℍ.X ⊗ ℍ.X) ⊗ (ℍ.X ⊗ ℍ.X)) ◁ (β_ ℍ.X ℍ.X).hom) ≫
        tensorμ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X := by
    have hsep : (((Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ⊗ₘ
          (Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom)) =
        ((Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ⊗ₘ Δ[ℍ.X]) ≫ (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ▷ (ℍ.X ⊗ ℍ.X)) ≫
          (((ℍ.X ⊗ ℍ.X) ⊗ (ℍ.X ⊗ ℍ.X)) ◁ (β_ ℍ.X ℍ.X).hom) := by
      rw [← tensorHom_comp_tensorHom, tensorHom_def (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) (β_ ℍ.X ℍ.X).hom]
    have hmid : (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (Δ[ℍ.X] ⊗ₘ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) =
        (Δ[ℍ.X] ⊗ₘ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ≫ ((ℍ.X ⊗ ℍ.X) ◁ (β_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)).hom) := by
      rw [tensorHom_def' Δ[ℍ.X] (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]), ← whiskerLeft_comp_assoc,
        ← BraidedCategory.braiding_naturality, whiskerLeft_comp_assoc, whisker_exchange]
      simp only [← Category.assoc]
    rw [hsep, ← Category.assoc (α_ ℍ.X ℍ.X ℍ.X).inv]
    simp only [Category.assoc]
    rw [← associator_inv_naturality_assoc, reassoc_of% hmid,
      tensorHom_def' Δ[ℍ.X] (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])]
    have hfront : (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ≫
          (Δ[ℍ.X] ▷ ((ℍ.X ⊗ ℍ.X) ⊗ (ℍ.X ⊗ ℍ.X))) =
        (ℍ.X ◁ Δ[ℍ.X]) ≫ ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ▷ (ℍ.X ⊗ ℍ.X)) ≫
          (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)).hom := by
      rw [tensorHom_def' Δ[ℍ.X] Δ[ℍ.X], whiskerLeft_comp]
      simp only [Category.assoc]
      rw [← associator_naturality_right_assoc, ← Category.assoc (Δ[ℍ.X] ▷ ℍ.X)]
      nth_rw 1 [← whisker_exchange Δ[ℍ.X] Δ[ℍ.X]]
      rw [Category.assoc (ℍ.X ◁ Δ[ℍ.X]), ← associator_naturality_middle_assoc,
        ← associator_naturality_left, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        Category.assoc Δ[ℍ.X], ← tensorHom_def' Δ[ℍ.X] Δ[ℍ.X]]
    simp only [Category.assoc]
    rw [reassoc_of% hfront]
  have hprefR : (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.X ◁ ((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
            (α_ ℍ.X ℍ.X ℍ.X).inv)))) ≫
        (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X)).inv =
      (ℍ.X ◁ Δ[ℍ.X]) ≫ ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ▷ (ℍ.X ⊗ ℍ.X)) ≫
        ((α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).hom ▷ (ℍ.X ⊗ ℍ.X)) ≫
        ((ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).inv) ▷ (ℍ.X ⊗ ℍ.X)) ≫
        tensorμ ℍ.X ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ℍ.X ℍ.X ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (((β_ (ℍ.X ⊗ ℍ.X) ℍ.X).hom ▷ ℍ.X) ≫ (α_ ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
          (ℍ.X ◁ ((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv)))) ≫
        (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X)).inv := by
    have hinn : ((Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.X ◁ ((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
            (α_ ℍ.X ℍ.X ℍ.X).inv)) =
        ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ▷ ℍ.X)) ▷ ℍ.X) ≫ ((β_ (ℍ.X ⊗ ℍ.X) ℍ.X).hom ▷ ℍ.X) ≫
          (α_ ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
          (ℍ.X ◁ ((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv)) := by
      rw [whiskerLeft_comp, ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        Category.assoc Δ[ℍ.X], ← BraidedCategory.braiding_naturality_left, ← Category.assoc Δ[ℍ.X],
        comp_whiskerRight_assoc]
    have hnat := (tensorμ_natural_left (𝟙 ℍ.X) (Δ[ℍ.X] ≫ (Δ[ℍ.X] ▷ ℍ.X)) ℍ.X ℍ.X).symm
    rw [id_whiskerRight, id_tensorHom, id_tensorHom] at hnat
    have hco : Δ[ℍ.X] ≫ (ℍ.X ◁ (Δ[ℍ.X] ≫ (Δ[ℍ.X] ▷ ℍ.X))) =
        ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).hom) ≫
          (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).inv) := by
      symm; rw [tensorHom_def]; simp only [Category.assoc]
      have hci : ((Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv) = Δ[ℍ.X] ≫ (Δ[ℍ.X] ▷ ℍ.X) := by
        rw [Category.assoc, ComonObj.comul_assoc_assoc, Iso.hom_inv_id, Category.comp_id]
      rw [associator_naturality_right_assoc, ← ComonObj.comul_assoc_assoc,
        ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, hci]
    rw [hinn, whiskerLeft_comp, ← Category.assoc (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X), reassoc_of% hnat]
    nth_rw 1 [tensorHom_def' Δ[ℍ.X] Δ[ℍ.X]]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, hco, comp_whiskerRight_assoc, comp_whiskerRight_assoc]
  rw [hprefL, hprefR]
  exact congrArg ((ℍ.X ◁ Δ[ℍ.X]) ≫ ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X])) ▷ (ℍ.X ⊗ ℍ.X)) ≫ ·)
    (braid_six_swap ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X ℍ.X)

private lemma gammaPrime_comul_cocomm (ℍ : HopfBrace C) :
    (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gammaPrime ⊗ₘ ℍ.gammaPrime) =
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        ((ℍ.X ⊗ ℍ.X) ◁ ((Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.antipode₁ ⊗ₘ ℍ.gammaPrime))) ≫
        (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫ (((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.mul₁) ▷ ℍ.X) := by
  have hadjR : ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.gammaPrime)) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫
        ((ℍ.mul₂ ▷ ℍ.X) ▷ ℍ.X) ≫ (ℍ.mul₁ ▷ ℍ.X) =
      (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫ ((ℍ.mul₂ ▷ ℍ.X) ▷ (ℍ.X ⊗ ℍ.X)) ≫
        (ℍ.mul₁ ▷ (ℍ.X ⊗ ℍ.X)) ≫ (ℍ.X ◁ ℍ.gammaPrime) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange]
  rw [tensorHom_def ℍ.antipode₁ ℍ.gammaPrime, comp_whiskerRight (ℍ.mul₂ ▷ ℍ.X) ℍ.mul₁ ℍ.X]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [hadjR]
  simp only [← Category.assoc]
  nth_rw 1 [tensorHom_def ℍ.gammaPrime ℍ.gammaPrime]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  rw [gammaPrime_def, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight,
    comp_whiskerRight, tensorHom_def' ℍ.mul₂ ℍ.antipode₁, comp_whiskerRight]
  simp only [Category.assoc]
  have hpre : (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ ((Δ[ℍ.X] ▷ ℍ.X) ▷ (ℍ.X ⊗ ℍ.X)) ≫
        ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X)) ≫ ((ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ▷ (ℍ.X ⊗ ℍ.X)) ≫
        ((α_ ℍ.X ℍ.X ℍ.X).inv ▷ (ℍ.X ⊗ ℍ.X)) =
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ ((ℍ.X ⊗ ℍ.X) ◁ (Δ[ℍ.X] ▷ ℍ.X)) ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).inv := by
    have hL : (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ ((Δ[ℍ.X] ▷ ℍ.X) ▷ (ℍ.X ⊗ ℍ.X)) =
        ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ▷ ℍ.X)) ⊗ₘ Δ[ℍ.X]) ≫ tensorμ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X ℍ.X := by
      have hnat := (tensorμ_natural_left Δ[ℍ.X] (𝟙 ℍ.X) ℍ.X ℍ.X).symm
      rw [tensorHom_id, id_whiskerRight] at hnat
      rw [← tensorHom_id (Δ[ℍ.X] ▷ ℍ.X) (ℍ.X ⊗ ℍ.X), hnat]
      simp only [← Category.assoc]
      rw [← tensorHom_id (Δ[ℍ.X] ▷ ℍ.X) (ℍ.X ⊗ ℍ.X), tensorHom_comp_tensorHom, Category.comp_id]
    have hR : (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ ((ℍ.X ⊗ ℍ.X) ◁ (Δ[ℍ.X] ▷ ℍ.X)) =
        ((Δ[ℍ.X] ≫ (ℍ.X ◁ Δ[ℍ.X])) ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X := by
      have hnat := (tensorμ_natural_left (𝟙 ℍ.X) Δ[ℍ.X] ℍ.X ℍ.X).symm
      rw [id_tensorHom, id_whiskerRight] at hnat
      rw [← id_tensorHom (ℍ.X ⊗ ℍ.X) (Δ[ℍ.X] ▷ ℍ.X), hnat]
      simp only [← Category.assoc]
      rw [← tensorHom_id (ℍ.X ◁ Δ[ℍ.X]) (ℍ.X ⊗ ℍ.X), tensorHom_comp_tensorHom, Category.comp_id]
    have hsplit : ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom) ⊗ₘ Δ[ℍ.X]) =
        ((Δ[ℍ.X] ≫ (Δ[ℍ.X] ▷ ℍ.X)) ⊗ₘ Δ[ℍ.X]) ≫ ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X)) := by
      rw [← Category.assoc Δ[ℍ.X] (Δ[ℍ.X] ▷ ℍ.X), ← Category.comp_id Δ[ℍ.X],
        ← tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id]
    rw [reassoc_of% hL, reassoc_of% hR, ComonObj.comul_assoc, hsplit]
    simp only [Category.assoc]
    refine congrArg (((Δ[ℍ.X] ≫ (Δ[ℍ.X] ▷ ℍ.X)) ⊗ₘ Δ[ℍ.X]) ≫ ·) ?_
    simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom]; monoidal
  rw [reassoc_of% hpre, ← associator_inv_naturality_middle_assoc]

/-- Theorem 2.23 (comultiplication preservation): in a symmetric monoidal category, if
`ℍ.gammaPrime` belongs to the cocommutativity class (`[IsInCocommClass ℍ.gammaPrime]`), then
`ℍ.gammaPrime` preserves comultiplication. -/
theorem gammaPrime_comul (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] :
    ℍ.gammaPrime ≫ Δ[ℍ.X] =
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gammaPrime ⊗ₘ ℍ.gammaPrime) := by
  rw [ℍ.gammaPrime_comul_eq, ℍ.gammaPrime_comul_cocomm]
  have hc := IsInCocommClass.cocomm_smul_left ℍ.gammaPrime
  rw [tensorHom_def' ℍ.antipode₁ ℍ.gammaPrime, ← Category.assoc _ _ (ℍ.antipode₁ ▷ ℍ.X),
    ← Category.assoc _ _ (ℍ.antipode₁ ▷ ℍ.X), ← hc]
  simp only [Category.assoc]

/-- Theorem 2.23: in a symmetric monoidal category, if `(H₁, Γ'_{H₁})` belongs to the
cocommutativity class of `H₂` (`[IsInCocommClass ℍ.gammaPrime]`), then `ℍ.gammaPrime` is a comonoid
morphism `(ℍ.X ⊗ ℍ.X) ⟶ ℍ.X`. -/
theorem isComonHom_gammaPrime (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] :
    IsComonHom (M := ℍ.X ⊗ ℍ.X) ℍ.gammaPrime where
  hom_counit := ℍ.gammaPrime_counit
  hom_comul := by simp [ℍ.gammaPrime_comul]

/-- Theorem 2.23 (module coalgebra form): in a symmetric monoidal category, if `(H₁, Γ'_{H₁})`
belongs to the cocommutativity class of `H₂` (`[IsInCocommClass ℍ.gammaPrime]`), then
`(H₁, Γ'_{H₁})` is a left `H₂`-module coalgebra. -/
theorem isLeftModCoalgebra_gammaPrime (ℍ : HopfBrace C) [IsInCocommClass ℍ.gammaPrime] :
    @IsLeftModCoalgebra C _ _ _ ℍ.X ℍ.X ℍ.bimon₂ _ ℍ.gammaPrimeModObj := by
  let _ : BimonObj ℍ.X := ℍ.bimon₂
  let _ : ModObj ℍ.X ℍ.X := ℍ.gammaPrimeModObj
  refine ⟨?_, ?_⟩
  · simp
  · simpa using ℍ.gammaPrime_comul

end HopfBrace

end SymmetricGammaPrime

end Papers.arxiv_2603_22932
