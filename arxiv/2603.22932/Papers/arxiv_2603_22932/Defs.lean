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

public import PaperLib.CategoryTheory.Monoidal.Hopf.AdjointAction

/-!
# Hopf Braces in Braided Monoidal Categories: Definitions and Categories

This module formalizes the foundational definitions, categories, and pre-brace identities of
Hopf braces from Section 2 of `arXiv:2603.22932v1` in a non-strict braided monoidal category `C`:

1. **Pre-brace operations `Γ` and `Γ'` (`gammaActionOf`, `gammaPrimeActionOf`)**: internal
   operations on a comonoid `H`, pre-brace product reconstruction formulas
   (`mul₂_eq_mul₁_gammaActionOf`, `mul₂_eq_mul₁_gammaPrimeActionOf`), and equivalence of the
   `Γ`- and `Γ'`-compatibility right-hand sides (`compat_rhs_gammaActionOf_eq_gammaPrimeActionOf`,
   `compat_gamma_iff_compat_gammaPrime`).
2. **Hopf braces and categories (`IsHopfBrace`, `HopfBrace`, `CocommHopfBrace`)**: bundled Hopf
   braces `ℍ = (H₁, H₂)` sharing `ℍ.comon`, cocommutativity (`HopfBrace.IsCocomm`), morphisms
   (`HopfBrace.Hom`) with automatic antipode, `Γ`, and `Γ'` intertwining, categories
   `HopfBrace C` (`HBr`) and `CocommHopfBrace C` (`cocHBr`) with full faithful inclusion
   `CocommHopfBrace.incl`, and the trivial Hopf brace `HopfBrace.trivial H`.

## Main declarations

* `Papers.arxiv_2603_22932.gammaActionOf`, `Papers.arxiv_2603_22932.gammaPrimeActionOf`,
  `Papers.arxiv_2603_22932.mul₂_eq_mul₁_gammaActionOf`,
  `Papers.arxiv_2603_22932.mul₂_eq_mul₁_gammaPrimeActionOf`,
  `Papers.arxiv_2603_22932.compat_rhs_gammaActionOf_eq_gammaPrimeActionOf`,
  `Papers.arxiv_2603_22932.compat_gamma_iff_compat_gammaPrime`.
* `Papers.arxiv_2603_22932.IsHopfBrace`, `Papers.arxiv_2603_22932.HopfBrace`,
  `Papers.arxiv_2603_22932.HopfBrace.IsCocomm`, `Papers.arxiv_2603_22932.HopfBrace.Hom`,
  `Papers.arxiv_2603_22932.HopfBrace.forget`, `Papers.arxiv_2603_22932.HopfBrace.trivial`,
  `Papers.arxiv_2603_22932.CocommHopfBrace`, `Papers.arxiv_2603_22932.CocommHopfBrace.incl`.

## Source correspondence

* `Modules_over_Hopf_braces.tex` (`arXiv:2603.22932v1`,
  Section 2, lines 507–527, 536–538, 545–547, 570–584, 613).

## Formalization Notes

None.
-/

public section

universe v u

namespace Papers.arxiv_2603_22932

open CategoryTheory MonoidalCategory MonObj ComonObj HopfObj
open scoped ModObj MonoidalLeftAction

/-! ### 1. Pre-Brace Operations `Γ` and `Γ'` and General Coalgebra-Sharing Identities -/

section PreBrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- The internal operation `Γ : H ⊗ H ⟶ H` associated to a comonoid `H`, an endomorphism
`S₁ : H ⟶ H`, and two binary morphisms `μ₁, μ₂ : H ⊗ H ⟶ H`, given in Sweedler notation by
`h ⊗ x ↦ S₁(h_{(1)}) ·₁ (h_{(2)} ·₂ x)`. -/
def gammaActionOf (H : C) [ComonObj H] (S₁ : H ⟶ H) (μ₁ μ₂ : H ⊗ H ⟶ H) : H ⊗ H ⟶ H :=
  (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (S₁ ⊗ₘ μ₂) ≫ μ₁

/-- Definitional unfolding of `gammaActionOf`. -/
lemma gammaActionOf_def (H : C) [ComonObj H] (S₁ : H ⟶ H) (μ₁ μ₂ : H ⊗ H ⟶ H) :
    gammaActionOf H S₁ μ₁ μ₂ = (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (S₁ ⊗ₘ μ₂) ≫ μ₁ := by rfl

/-- The dual internal operation `Γ' : H ⊗ H ⟶ H` associated to a comonoid `H`, an endomorphism
`S₁ : H ⟶ H`, and two binary morphisms `μ₁, μ₂ : H ⊗ H ⟶ H` in a braided monoidal category,
given in Sweedler notation by `h ⊗ x ↦ (h_{(1)} ·₂ x) ·₁ S₁(h_{(2)})`. -/
def gammaPrimeActionOf [BraidedCategory C] (H : C) [ComonObj H]
    (S₁ : H ⟶ H) (μ₁ μ₂ : H ⊗ H ⟶ H) : H ⊗ H ⟶ H :=
  (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫ (μ₂ ⊗ₘ S₁) ≫ μ₁

/-- Definitional unfolding of `gammaPrimeActionOf`. -/
lemma gammaPrimeActionOf_def [BraidedCategory C] (H : C) [ComonObj H]
    (S₁ : H ⟶ H) (μ₁ μ₂ : H ⊗ H ⟶ H) :
    gammaPrimeActionOf H S₁ μ₁ μ₂ =
      (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
        (μ₂ ⊗ₘ S₁) ≫ μ₁ := by rfl

/-- When both multiplications equal `μ[H]` and `S₁ = 𝒮[H]`, `gammaActionOf` collapses to the
trivial counit action `(ε[H] ▷ H) ≫ (λ_ H).hom`. -/
@[simp]
theorem gammaActionOf_self (H : C) [BraidedCategory C] [HopfObj H] :
    gammaActionOf H 𝒮[H] μ[H] μ[H] = (ε[H] ▷ H) ≫ (λ_ H).hom := by
  rw [gammaActionOf_def, tensorHom_def 𝒮[H] μ[H], Category.assoc, MonObj.mul_assoc_flip,
    ← Category.assoc (α_ H H H).hom, ← associator_naturality_left, Category.assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Category.assoc Δ[H], HopfObj.antipode_left, comp_whiskerRight_assoc, MonObj.one_mul]

/-- When both multiplications equal `μ[H]` and `S₁ = 𝒮[H]`, `gammaPrimeActionOf` coincides with
the left adjoint action `HopfObj.adjointAction H`. -/
@[simp]
theorem gammaPrimeActionOf_self [BraidedCategory C] (H : C) [HopfObj H] :
    gammaPrimeActionOf H 𝒮[H] μ[H] μ[H] = HopfObj.adjointAction H := by
  rw [gammaPrimeActionOf_def, HopfObj.adjointAction_def]

/-- Reconstruction of any binary morphism `μ₂ : H ⊗ H ⟶ H` from `gammaActionOf H 𝒮[H] μ[H] μ₂` on
a Hopf monoid `H` in a braided monoidal category:
`h ·₂ x = h_{(1)} · (𝒮(h_{(2)}) · (h_{(3)} ·₂ x))`. -/
theorem mul₂_eq_mul₁_gammaActionOf [BraidedCategory C] (H : C) [HopfObj H] (μ₂ : H ⊗ H ⟶ H) :
    μ₂ = (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ gammaActionOf H 𝒮[H] μ[H] μ₂) ≫ μ[H] := by
  symm
  rw [gammaActionOf_def, tensorHom_def 𝒮[H] μ₂]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [MonObj.mul_assoc_flip, ← Category.assoc (H ◁ (H ◁ μ₂)),
    associator_inv_naturality_right, Category.assoc, whisker_exchange_assoc,
    ← Category.assoc (H ◁ (𝒮[H] ▷ (H ⊗ H))), associator_inv_naturality_middle]
  have hco :
      (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (Δ[H] ▷ H)) ≫ (H ◁ (α_ H H H).hom) ≫
          (α_ H H (H ⊗ H)).inv =
        (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (Δ[H] ▷ (H ⊗ H)) := by
    have hpent :
        ((α_ H H H).hom ▷ H) ≫ (α_ H (H ⊗ H) H).hom ≫ (H ◁ (α_ H H H).hom) ≫
            (α_ H H (H ⊗ H)).inv =
          (α_ (H ⊗ H) H H).hom := by monoidal
    rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_assoc,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, hpent, associator_naturality_left]
  simp only [Category.assoc]
  rw [reassoc_of% hco, ← comp_whiskerRight_assoc Δ[H] (H ◁ 𝒮[H]),
    ← comp_whiskerRight_assoc _ μ[H], Category.assoc Δ[H], HopfObj.antipode_right,
    comp_whiskerRight_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc Δ[H] (ε[H] ▷ H), ComonObj.counit_comul, ← whisker_exchange_assoc,
    MonObj.one_mul, leftUnitor_naturality]
  have hunit :
      ((λ_ H).inv ▷ H) ≫ (α_ (𝟙_ C) H H).hom ≫ (λ_ (H ⊗ H)).hom = 𝟙 (H ⊗ H) := by monoidal
  rw [reassoc_of% hunit]

/-- Reconstruction of any binary morphism `μ₂ : H ⊗ H ⟶ H` from
`gammaPrimeActionOf H 𝒮[H] μ[H] μ₂` on a Hopf monoid `H` in a braided monoidal category:
`h ·₂ x = ((h_{(1)} ·₂ x) · 𝒮(h_{(2)})) · h_{(3)}`. -/
theorem mul₂_eq_mul₁_gammaPrimeActionOf [BraidedCategory C] (H : C) [HopfObj H]
    (μ₂ : H ⊗ H ⟶ H) :
    μ₂ =
      (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
        (gammaPrimeActionOf H 𝒮[H] μ[H] μ₂ ▷ H) ≫ μ[H] := by
  symm
  rw [gammaPrimeActionOf_def]
  simp only [comp_whiskerRight, Category.assoc]
  rw [MonObj.mul_assoc, tensorHom_def' μ₂ 𝒮[H], comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc ((H ⊗ H) ◁ 𝒮[H]), whisker_exchange, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, associator_naturality_left_assoc]
  have hbraid :
      (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
          ((Δ[H] ▷ H) ▷ H) ≫ ((α_ H H H).hom ▷ H) ≫ ((H ◁ (β_ H H).hom) ▷ H) ≫
          ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom =
        (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (H ◁ (H ◁ Δ[H])) ≫
          (α_ H H (H ⊗ H)).inv := by
    have hco :
        (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
            ((Δ[H] ▷ H) ▷ H) =
          ((Δ[H] ≫ (H ◁ Δ[H])) ▷ H) ≫ ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫
            ((H ⊗ H) ◁ (β_ H H).hom) ≫ (α_ (H ⊗ H) H H).inv := by
      rw [← associator_inv_naturality_left, whisker_exchange_assoc,
        ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_assoc,
        comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc (α_ H H H).hom, Iso.hom_inv_id, id_whiskerRight,
        Category.id_comp]
    have hcoh :
        ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫ ((H ⊗ H) ◁ (β_ H H).hom) ≫
            (α_ (H ⊗ H) H H).inv ≫ ((α_ H H H).hom ▷ H) ≫ ((H ◁ (β_ H H).hom) ▷ H) ≫
            ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom =
          (α_ H (H ⊗ H) H).hom ≫ (H ◁ (β_ (H ⊗ H) H).hom) ≫ (α_ H H (H ⊗ H)).inv := by
      simp only [BraidedCategory.braiding_tensor_left_hom]
      monoidal
    rw [reassoc_of% hco, hcoh, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_left, whiskerLeft_comp_assoc]
  rw [reassoc_of% hbraid, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp_assoc H Δ[H] (𝒮[H] ▷ H), ← whiskerLeft_comp_assoc H _ μ[H],
    Category.assoc Δ[H], HopfObj.antipode_left, whiskerLeft_comp_assoc H ε[H] η[H],
    ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc H (β_ H H).hom (H ◁ ε[H]),
    ← BraidedCategory.braiding_naturality_left, whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_counit]
  have htail :
      ((ρ_ H).inv ▷ H) ≫ (α_ H (𝟙_ C) H).hom ≫ (H ◁ (β_ (𝟙_ C) H).hom) ≫
          (α_ H H (𝟙_ C)).inv ≫ (μ₂ ▷ 𝟙_ C) ≫ (H ◁ η[H]) ≫ μ[H] =
        μ₂ := by
    rw [MonObj.mul_one, rightUnitor_naturality]
    simp only [braiding_tensorUnit_left]
    have hunit :
        ((ρ_ H).inv ▷ H) ≫ (α_ H (𝟙_ C) H).hom ≫ (H ◁ ((λ_ H).hom ≫ (ρ_ H).inv)) ≫
            (α_ H H (𝟙_ C)).inv ≫ (ρ_ (H ⊗ H)).hom =
          𝟙 (H ⊗ H) := by monoidal
    rw [reassoc_of% hunit]
  rw [htail]

/-- Equivalence of the `Γ`-based and `Γ'`-based brace compatibility right-hand sides for any
comonoid `H`, monoid structure on `H`, endomorphism `S₁ : H ⟶ H`, and binary morphism
`μ₂ : H ⊗ H ⟶ H` in a braided monoidal category. -/
theorem compat_rhs_gammaActionOf_eq_gammaPrimeActionOf [BraidedCategory C] (H : C) [ComonObj H]
    [MonObj H] (S₁ : H ⟶ H) (μ₂ : H ⊗ H ⟶ H) :
    (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫ (μ₂ ⊗ₘ gammaActionOf H S₁ μ[H] μ₂) ≫ μ[H] =
      (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
        (gammaPrimeActionOf H S₁ μ[H] μ₂ ⊗ₘ μ₂) ≫ μ[H] := by
  rw [gammaActionOf_def, gammaPrimeActionOf_def]
  have hL :
      (μ₂ ⊗ₘ ((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (S₁ ⊗ₘ μ₂) ≫ μ[H])) ≫ μ[H] =
        ((H ⊗ H) ◁ (Δ[H] ▷ H)) ≫ ((H ⊗ H) ◁ (α_ H H H).hom) ≫
          (μ₂ ⊗ₘ (S₁ ⊗ₘ μ₂)) ≫ (H ◁ μ[H]) ≫ μ[H] := by
    rw [tensorHom_def' μ₂]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc, ← Category.assoc ((H ⊗ H) ◁ (S₁ ⊗ₘ μ₂)),
      ← tensorHom_def' μ₂ (S₁ ⊗ₘ μ₂)]
  have hR :
      (((Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
          (μ₂ ⊗ₘ S₁) ≫ μ[H]) ⊗ₘ μ₂) ≫ μ[H] =
        ((Δ[H] ▷ H) ▷ (H ⊗ H)) ≫
          (((α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv) ▷ (H ⊗ H)) ≫
          ((μ₂ ⊗ₘ S₁) ⊗ₘ μ₂) ≫ (μ[H] ▷ H) ≫ μ[H] := by
    rw [tensorHom_def _ μ₂]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc, ← Category.assoc ((μ₂ ⊗ₘ S₁) ▷ (H ⊗ H)),
      ← tensorHom_def (μ₂ ⊗ₘ S₁) μ₂]
  rw [hL, hR]
  have hnatL := (tensorμ_natural_left (𝟙 H) Δ[H] H H).symm
  rw [id_tensorHom, id_whiskerRight, id_tensorHom] at hnatL
  have hnatR := (tensorμ_natural_left Δ[H] (𝟙 H) H H).symm
  rw [tensorHom_id, id_whiskerRight, tensorHom_id] at hnatR
  rw [reassoc_of% hnatL, reassoc_of% hnatR,
    ← comp_whiskerRight_assoc, ComonObj.comul_assoc, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc]
  have hbraid :
      ((α_ H H H).hom ▷ (H ⊗ H)) ≫ tensorμ H (H ⊗ H) H H ≫ ((H ⊗ H) ◁ (α_ H H H).hom) =
        tensorμ (H ⊗ H) H H H ≫
          (((α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv) ▷ (H ⊗ H)) ≫
          (α_ (H ⊗ H) H (H ⊗ H)).hom := by
    dsimp only [tensorμ]
    simp only [BraidedCategory.braiding_tensor_left_hom, comp_whiskerRight]
    monoidal
  have hmul :
      (α_ (H ⊗ H) H (H ⊗ H)).hom ≫ (μ₂ ⊗ₘ (S₁ ⊗ₘ μ₂)) ≫ (H ◁ μ[H]) ≫ μ[H] =
        ((μ₂ ⊗ₘ S₁) ⊗ₘ μ₂) ≫ (μ[H] ▷ H) ≫ μ[H] := by
    rw [← associator_naturality_assoc, MonObj.mul_assoc_flip, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hbraid, hmul]

/-- Pre-brace reconstruction of `hopf₂.mul` via `gammaActionOf` for any two `HopfObj` structures
sharing the underlying comonoid `ComonObj H`. -/
theorem mul₂_eq_mul₁_gamma_of_toComonObj_eq [BraidedCategory C] (H : C) [ComonObj H]
    (hopf₁ hopf₂ : HopfObj H) (h₁ : hopf₁.toComonObj = ‹ComonObj H›) :
    hopf₂.mul =
      (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫
        (H ◁ gammaActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul) ≫ hopf₁.mul := by
  have h := @mul₂_eq_mul₁_gammaActionOf C _ _ _ H hopf₁ hopf₂.mul
  rwa [h₁] at h

/-- Pre-brace reconstruction of `hopf₂.mul` via `gammaPrimeActionOf` for any two `HopfObj`
structures sharing the underlying comonoid `ComonObj H`. -/
theorem mul₂_eq_mul₁_gammaPrime_of_toComonObj_eq [BraidedCategory C] (H : C) [ComonObj H]
    (hopf₁ hopf₂ : HopfObj H) (h₁ : hopf₁.toComonObj = ‹ComonObj H›) :
    hopf₂.mul =
      (Δ[H] ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv ≫
        (gammaPrimeActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul ▷ H) ≫ hopf₁.mul := by
  have h := @mul₂_eq_mul₁_gammaPrimeActionOf C _ _ _ H hopf₁ hopf₂.mul
  rwa [h₁] at h

/-- Equivalence of the `Γ`-based and `Γ'`-based Hopf brace compatibility equations for any two
`HopfObj` structures on a comonoid `H`. -/
theorem compat_gamma_iff_compat_gammaPrime [BraidedCategory C] (H : C) [ComonObj H]
    (hopf₁ hopf₂ : HopfObj H) :
    ((H ◁ hopf₁.mul) ≫ hopf₂.mul =
        (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
          (hopf₂.mul ⊗ₘ gammaActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul) ≫ hopf₁.mul) ↔
      ((H ◁ hopf₁.mul) ≫ hopf₂.mul =
        (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
          (gammaPrimeActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul ⊗ₘ hopf₂.mul) ≫ hopf₁.mul) := by
  rw [@compat_rhs_gammaActionOf_eq_gammaPrimeActionOf C _ _ _ H _ hopf₁.toMonObj
    hopf₁.antipode hopf₂.mul]

end PreBrace

/-! ### 2. Hopf Braces, Projections, Categories `HopfBrace` / `CocommHopfBrace`, and `trivial` -/

section HopfBraceDef

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Predicate asserting that two `HopfObj` structures `hopf₁` and `hopf₂` on a comonoid object `H`
share the ambient `ComonObj H` and satisfy the Hopf brace compatibility identity. -/
structure IsHopfBrace (H : C) [comon : ComonObj H] (hopf₁ hopf₂ : HopfObj H) : Prop where
  /-- Agreement of the comonoid underlying `hopf₁` with `comon`. -/
  toComonObj₁_eq : hopf₁.toComonObj = comon
  /-- Agreement of the comonoid underlying `hopf₂` with `comon`. -/
  toComonObj₂_eq : hopf₂.toComonObj = comon
  /-- Compatibility of `hopf₂.mul` over `hopf₁.mul` via `gammaActionOf`. -/
  mul₂_mul₁ :
    (H ◁ hopf₁.mul) ≫ hopf₂.mul =
      (Δ[H] ▷ (H ⊗ H)) ≫ tensorμ H H H H ≫
        (hopf₂.mul ⊗ₘ gammaActionOf H hopf₁.antipode hopf₁.mul hopf₂.mul) ≫ hopf₁.mul

variable (C) in
/-- A Hopf brace `ℍ = (H₁, H₂)` in a braided monoidal category `C` consists of an object `X : C`,
an underlying comonoid structure `comon : ComonObj X`, and two Hopf monoid structures `hopf₁` and
`hopf₂` on `X` sharing `comon` and satisfying the Hopf brace compatibility law
`g ∘ (h · k) = (g_{(1)} ∘ h) · S₁(g_{(2)}) · (g_{(3)} ∘ k)`. -/
structure HopfBrace where
  /-- The underlying object in `C`. -/
  X : C
  /-- The shared underlying comonoid structure on `X`. -/
  comon : ComonObj X
  /-- The first Hopf monoid structure `H₁ = (X, η¹, μ¹, ε, Δ, S¹)`. -/
  hopf₁ : HopfObj X
  /-- The second Hopf monoid structure `H₂ = (X, η², μ², ε, Δ, S²)`. -/
  hopf₂ : HopfObj X
  /-- Agreement of `hopf₁.toComonObj` with `comon`. -/
  toComonObj₁_eq : hopf₁.toComonObj = comon := by rfl
  /-- Agreement of `hopf₂.toComonObj` with `comon`. -/
  toComonObj₂_eq : hopf₂.toComonObj = comon := by rfl
  /-- The Hopf brace compatibility law between `hopf₁.mul` and `hopf₂.mul`. -/
  mul₂_mul₁ :
    (X ◁ hopf₁.mul) ≫ hopf₂.mul =
      (@ComonObj.comul _ _ _ X comon ▷ (X ⊗ X)) ≫ tensorμ X X X X ≫
        (hopf₂.mul ⊗ₘ
          @gammaActionOf C _ _ X comon hopf₁.antipode hopf₁.mul hopf₂.mul) ≫
        hopf₁.mul

namespace HopfBrace

/-- Bundle an `IsHopfBrace H hopf₁ hopf₂` witness into a `HopfBrace C`. -/
@[expose]
def ofIsHopfBrace {H : C} [ComonObj H] {hopf₁ hopf₂ : HopfObj H}
    (h : IsHopfBrace H hopf₁ hopf₂) : HopfBrace C where
  X := H
  comon := ‹ComonObj H›
  hopf₁ := hopf₁
  hopf₂ := hopf₂
  toComonObj₁_eq := h.toComonObj₁_eq
  toComonObj₂_eq := h.toComonObj₂_eq
  mul₂_mul₁ := h.mul₂_mul₁

/-- The shared comonoid instance on `ℍ.X` for any `ℍ : HopfBrace C`. -/
instance instComonObj (ℍ : HopfBrace C) : ComonObj ℍ.X := ℍ.comon

/-- Every bundled `ℍ : HopfBrace C` satisfies `IsHopfBrace ℍ.X ℍ.hopf₁ ℍ.hopf₂`. -/
theorem isHopfBrace (ℍ : HopfBrace C) : IsHopfBrace ℍ.X ℍ.hopf₁ ℍ.hopf₂ :=
  ⟨ℍ.toComonObj₁_eq, ℍ.toComonObj₂_eq, ℍ.mul₂_mul₁⟩

/-- First underlying monoid structure `(ℍ.X, η¹, μ¹)` of a Hopf brace `ℍ`. -/
abbrev mon₁ (ℍ : HopfBrace C) : MonObj ℍ.X := ℍ.hopf₁.toMonObj
/-- Second underlying monoid structure `(ℍ.X, η², μ²)` of a Hopf brace `ℍ`. -/
abbrev mon₂ (ℍ : HopfBrace C) : MonObj ℍ.X := ℍ.hopf₂.toMonObj
/-- First underlying bimonoid structure `H₁` of a Hopf brace `ℍ`. -/
abbrev bimon₁ (ℍ : HopfBrace C) : BimonObj ℍ.X := ℍ.hopf₁.toBimonObj
/-- Second underlying bimonoid structure `H₂` of a Hopf brace `ℍ`. -/
abbrev bimon₂ (ℍ : HopfBrace C) : BimonObj ℍ.X := ℍ.hopf₂.toBimonObj
/-- Category of left `H₁`-modules in `C` over a Hopf brace `ℍ`. -/
abbrev Mod₁ (ℍ : HopfBrace C) : Type (max u v) := @Mod C _ _ C _ _ ℍ.X ℍ.mon₁
/-- Category of left `H₂`-modules in `C` over a Hopf brace `ℍ`. -/
abbrev Mod₂ (ℍ : HopfBrace C) : Type (max u v) := @Mod C _ _ C _ _ ℍ.X ℍ.mon₂
/-- Category instance on `ℍ.Mod₁`. -/
instance instCategoryMod₁ (ℍ : HopfBrace C) : Category ℍ.Mod₁ :=
  @Mod.instCategory C _ _ C _ _ ℍ.X ℍ.mon₁
/-- Category instance on `ℍ.Mod₂`. -/
instance instCategoryMod₂ (ℍ : HopfBrace C) : Category ℍ.Mod₂ :=
  @Mod.instCategory C _ _ C _ _ ℍ.X ℍ.mon₂

/-- Unit morphism `η¹ : 𝟙_ C ⟶ ℍ.X` of the first Hopf monoid `H₁`. -/
@[expose] def one₁ (ℍ : HopfBrace C) : 𝟙_ C ⟶ ℍ.X := ℍ.hopf₁.one
/-- Multiplication morphism `μ¹ : ℍ.X ⊗ ℍ.X ⟶ ℍ.X` of the first Hopf monoid `H₁`. -/
@[expose] def mul₁ (ℍ : HopfBrace C) : ℍ.X ⊗ ℍ.X ⟶ ℍ.X := ℍ.hopf₁.mul
/-- Antipode morphism `S¹ : ℍ.X ⟶ ℍ.X` of the first Hopf monoid `H₁`. -/
@[expose] def antipode₁ (ℍ : HopfBrace C) : ℍ.X ⟶ ℍ.X := ℍ.hopf₁.antipode
/-- Unit morphism `η² : 𝟙_ C ⟶ ℍ.X` of the second Hopf monoid `H₂`. -/
@[expose] def one₂ (ℍ : HopfBrace C) : 𝟙_ C ⟶ ℍ.X := ℍ.hopf₂.one
/-- Multiplication morphism `μ² : ℍ.X ⊗ ℍ.X ⟶ ℍ.X` of the second Hopf monoid `H₂`. -/
@[expose] def mul₂ (ℍ : HopfBrace C) : ℍ.X ⊗ ℍ.X ⟶ ℍ.X := ℍ.hopf₂.mul
/-- Antipode morphism `S² : ℍ.X ⟶ ℍ.X` of the second Hopf monoid `H₂`. -/
@[expose] def antipode₂ (ℍ : HopfBrace C) : ℍ.X ⟶ ℍ.X := ℍ.hopf₂.antipode
/-- Shared counit morphism `ε : ℍ.X ⟶ 𝟙_ C` of a Hopf brace `ℍ`. -/
abbrev counit (ℍ : HopfBrace C) : ℍ.X ⟶ 𝟙_ C := ε[ℍ.X]
/-- Shared comultiplication morphism `Δ : ℍ.X ⟶ ℍ.X ⊗ ℍ.X` of a Hopf brace `ℍ`. -/
abbrev comul (ℍ : HopfBrace C) : ℍ.X ⟶ ℍ.X ⊗ ℍ.X := Δ[ℍ.X]
/-- Definitional unfolding of `HopfBrace.counit`. -/
lemma counit_def (ℍ : HopfBrace C) : ℍ.counit = ε[ℍ.X] := by rfl
/-- Definitional unfolding of `HopfBrace.comul`. -/
lemma comul_def (ℍ : HopfBrace C) : ℍ.comul = Δ[ℍ.X] := by rfl

/-- The operation `Γ_{H₁} : ℍ.X ⊗ ℍ.X ⟶ ℍ.X` of a Hopf brace `ℍ`. -/
@[expose] def gamma (ℍ : HopfBrace C) : ℍ.X ⊗ ℍ.X ⟶ ℍ.X :=
  gammaActionOf ℍ.X ℍ.antipode₁ ℍ.mul₁ ℍ.mul₂
/-- Definitional unfolding of `HopfBrace.gamma` via `gammaActionOf`. -/
lemma gamma_eq_gammaActionOf (ℍ : HopfBrace C) :
    ℍ.gamma = gammaActionOf ℍ.X ℍ.antipode₁ ℍ.mul₁ ℍ.mul₂ := by rfl
/-- Explicit monoidal composition formula for `HopfBrace.gamma`. -/
lemma gamma_def (ℍ : HopfBrace C) :
    ℍ.gamma = (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁ := by rfl

/-- The dual operation `Γ'_{H₁} : ℍ.X ⊗ ℍ.X ⟶ ℍ.X` of a Hopf brace `ℍ`. -/
@[expose] def gammaPrime (ℍ : HopfBrace C) : ℍ.X ⊗ ℍ.X ⟶ ℍ.X :=
  gammaPrimeActionOf ℍ.X ℍ.antipode₁ ℍ.mul₁ ℍ.mul₂
/-- Definitional unfolding of `HopfBrace.gammaPrime` via `gammaPrimeActionOf`. -/
lemma gammaPrime_eq_gammaPrimeActionOf (ℍ : HopfBrace C) :
    ℍ.gammaPrime = gammaPrimeActionOf ℍ.X ℍ.antipode₁ ℍ.mul₁ ℍ.mul₂ := by rfl
/-- Explicit monoidal composition formula for `HopfBrace.gammaPrime`. -/
lemma gammaPrime_def (ℍ : HopfBrace C) :
    ℍ.gammaPrime =
      (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁ := by rfl

@[simp] lemma hopf₁_one (ℍ : HopfBrace C) : @MonObj.one C _ _ ℍ.X ℍ.hopf₁.toMonObj = ℍ.one₁ := by
  rfl
@[simp] lemma hopf₁_mul (ℍ : HopfBrace C) : @MonObj.mul C _ _ ℍ.X ℍ.hopf₁.toMonObj = ℍ.mul₁ := by
  rfl
@[simp] lemma hopf₁_antipode (ℍ : HopfBrace C) :
    @HopfObj.antipode C _ _ _ ℍ.X ℍ.hopf₁ = ℍ.antipode₁ := by rfl
@[simp] lemma hopf₂_one (ℍ : HopfBrace C) : @MonObj.one C _ _ ℍ.X ℍ.hopf₂.toMonObj = ℍ.one₂ := by
  rfl
@[simp] lemma hopf₂_mul (ℍ : HopfBrace C) : @MonObj.mul C _ _ ℍ.X ℍ.hopf₂.toMonObj = ℍ.mul₂ := by
  rfl
@[simp] lemma hopf₂_antipode (ℍ : HopfBrace C) :
    @HopfObj.antipode C _ _ _ ℍ.X ℍ.hopf₂ = ℍ.antipode₂ := by rfl
@[simp] lemma hopf₁_counit (ℍ : HopfBrace C) :
    @ComonObj.counit C _ _ ℍ.X ℍ.hopf₁.toComonObj = ε[ℍ.X] := by rw [ℍ.toComonObj₁_eq]
@[simp] lemma hopf₁_comul (ℍ : HopfBrace C) :
    @ComonObj.comul C _ _ ℍ.X ℍ.hopf₁.toComonObj = Δ[ℍ.X] := by rw [ℍ.toComonObj₁_eq]
@[simp] lemma hopf₂_counit (ℍ : HopfBrace C) :
    @ComonObj.counit C _ _ ℍ.X ℍ.hopf₂.toComonObj = ε[ℍ.X] := by rw [ℍ.toComonObj₂_eq]
@[simp] lemma hopf₂_comul (ℍ : HopfBrace C) :
    @ComonObj.comul C _ _ ℍ.X ℍ.hopf₂.toComonObj = Δ[ℍ.X] := by rw [ℍ.toComonObj₂_eq]

@[reassoc (attr := simp)] lemma one₁_mul₁ (ℍ : HopfBrace C) :
    ℍ.one₁ ▷ ℍ.X ≫ ℍ.mul₁ = (λ_ ℍ.X).hom := @MonObj.one_mul C _ _ ℍ.X ℍ.mon₁
@[reassoc (attr := simp)] lemma mul₁_one₁ (ℍ : HopfBrace C) :
    ℍ.X ◁ ℍ.one₁ ≫ ℍ.mul₁ = (ρ_ ℍ.X).hom := @MonObj.mul_one C _ _ ℍ.X ℍ.mon₁
@[reassoc (attr := simp)] lemma mul₁_assoc (ℍ : HopfBrace C) :
    ℍ.mul₁ ▷ ℍ.X ≫ ℍ.mul₁ = (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₁ :=
  @MonObj.mul_assoc C _ _ ℍ.X ℍ.mon₁
@[reassoc] lemma mul₁_assoc_flip (ℍ : HopfBrace C) :
    ℍ.X ◁ ℍ.mul₁ ≫ ℍ.mul₁ = (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₁ ▷ ℍ.X) ≫ ℍ.mul₁ :=
  @MonObj.mul_assoc_flip C _ _ ℍ.X ℍ.mon₁

@[reassoc (attr := simp)] lemma one₂_mul₂ (ℍ : HopfBrace C) :
    ℍ.one₂ ▷ ℍ.X ≫ ℍ.mul₂ = (λ_ ℍ.X).hom := @MonObj.one_mul C _ _ ℍ.X ℍ.mon₂
@[reassoc (attr := simp)] lemma mul₂_one₂ (ℍ : HopfBrace C) :
    ℍ.X ◁ ℍ.one₂ ≫ ℍ.mul₂ = (ρ_ ℍ.X).hom := @MonObj.mul_one C _ _ ℍ.X ℍ.mon₂
@[reassoc (attr := simp)] lemma mul₂_assoc (ℍ : HopfBrace C) :
    ℍ.mul₂ ▷ ℍ.X ≫ ℍ.mul₂ = (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.mul₂) ≫ ℍ.mul₂ :=
  @MonObj.mul_assoc C _ _ ℍ.X ℍ.mon₂
@[reassoc] lemma mul₂_assoc_flip (ℍ : HopfBrace C) :
    ℍ.X ◁ ℍ.mul₂ ≫ ℍ.mul₂ = (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.mul₂ :=
  @MonObj.mul_assoc_flip C _ _ ℍ.X ℍ.mon₂

@[reassoc (attr := simp)] lemma mul₁_comul (ℍ : HopfBrace C) :
    ℍ.mul₁ ≫ Δ[ℍ.X] =
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.mul₁ ⊗ₘ ℍ.mul₁) := by
  simpa using @BimonObj.mul_comul C _ _ _ ℍ.X ℍ.bimon₁
@[reassoc (attr := simp)] lemma one₁_comul (ℍ : HopfBrace C) :
    ℍ.one₁ ≫ Δ[ℍ.X] = (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) := by
  simpa [MonObj.tensorObj.one_def] using @BimonObj.one_comul C _ _ _ ℍ.X ℍ.bimon₁
@[reassoc (attr := simp)] lemma mul₁_counit (ℍ : HopfBrace C) :
    ℍ.mul₁ ≫ ε[ℍ.X] = (ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ (λ_ (𝟙_ C)).hom := by
  simpa [Comon.tensorObj_counit] using @BimonObj.mul_counit C _ _ _ ℍ.X ℍ.bimon₁
@[reassoc (attr := simp)] lemma one₁_counit (ℍ : HopfBrace C) : ℍ.one₁ ≫ ε[ℍ.X] = 𝟙 (𝟙_ C) := by
  simpa using @BimonObj.one_counit C _ _ _ ℍ.X ℍ.bimon₁

@[reassoc (attr := simp)] lemma mul₂_comul (ℍ : HopfBrace C) :
    ℍ.mul₂ ≫ Δ[ℍ.X] =
      (Δ[ℍ.X] ⊗ₘ Δ[ℍ.X]) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.mul₂ ⊗ₘ ℍ.mul₂) := by
  simpa using @BimonObj.mul_comul C _ _ _ ℍ.X ℍ.bimon₂
@[reassoc (attr := simp)] lemma one₂_comul (ℍ : HopfBrace C) :
    ℍ.one₂ ≫ Δ[ℍ.X] = (λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ℍ.one₂) := by
  simpa [MonObj.tensorObj.one_def] using @BimonObj.one_comul C _ _ _ ℍ.X ℍ.bimon₂
@[reassoc (attr := simp)] lemma mul₂_counit (ℍ : HopfBrace C) :
    ℍ.mul₂ ≫ ε[ℍ.X] = (ε[ℍ.X] ⊗ₘ ε[ℍ.X]) ≫ (λ_ (𝟙_ C)).hom := by
  simpa [Comon.tensorObj_counit] using @BimonObj.mul_counit C _ _ _ ℍ.X ℍ.bimon₂
@[reassoc (attr := simp)] lemma one₂_counit (ℍ : HopfBrace C) : ℍ.one₂ ≫ ε[ℍ.X] = 𝟙 (𝟙_ C) := by
  simpa using @BimonObj.one_counit C _ _ _ ℍ.X ℍ.bimon₂

@[reassoc (attr := simp)] lemma antipode₁_left (ℍ : HopfBrace C) :
    Δ[ℍ.X] ≫ (ℍ.antipode₁ ▷ ℍ.X) ≫ ℍ.mul₁ = ε[ℍ.X] ≫ ℍ.one₁ := by
  simpa using @HopfObj.antipode_left C _ _ _ ℍ.X ℍ.hopf₁
@[reassoc (attr := simp)] lemma antipode₁_right (ℍ : HopfBrace C) :
    Δ[ℍ.X] ≫ (ℍ.X ◁ ℍ.antipode₁) ≫ ℍ.mul₁ = ε[ℍ.X] ≫ ℍ.one₁ := by
  simpa using @HopfObj.antipode_right C _ _ _ ℍ.X ℍ.hopf₁
@[reassoc (attr := simp)] lemma one₁_antipode₁ (ℍ : HopfBrace C) :
    ℍ.one₁ ≫ ℍ.antipode₁ = ℍ.one₁ := by simpa using @HopfObj.one_antipode C _ _ _ ℍ.X ℍ.hopf₁
@[reassoc (attr := simp)] lemma antipode₁_counit (ℍ : HopfBrace C) :
    ℍ.antipode₁ ≫ ε[ℍ.X] = ε[ℍ.X] := by simpa using @HopfObj.antipode_counit C _ _ _ ℍ.X ℍ.hopf₁
@[reassoc] lemma antipode₁_comul (ℍ : HopfBrace C) :
    ℍ.antipode₁ ≫ Δ[ℍ.X] = Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom ≫ (ℍ.antipode₁ ⊗ₘ ℍ.antipode₁) := by
  simpa using @HopfObj.antipode_comul C _ _ _ ℍ.X ℍ.hopf₁
@[reassoc] lemma mul₁_antipode₁ (ℍ : HopfBrace C) :
    ℍ.mul₁ ≫ ℍ.antipode₁ = (ℍ.antipode₁ ⊗ₘ ℍ.antipode₁) ≫ (β_ ℍ.X ℍ.X).hom ≫ ℍ.mul₁ := by
  simpa using @HopfObj.mul_antipode C _ _ _ ℍ.X ℍ.hopf₁

@[reassoc (attr := simp)] lemma antipode₂_left (ℍ : HopfBrace C) :
    Δ[ℍ.X] ≫ (ℍ.antipode₂ ▷ ℍ.X) ≫ ℍ.mul₂ = ε[ℍ.X] ≫ ℍ.one₂ := by
  simpa using @HopfObj.antipode_left C _ _ _ ℍ.X ℍ.hopf₂
@[reassoc (attr := simp)] lemma antipode₂_right (ℍ : HopfBrace C) :
    Δ[ℍ.X] ≫ (ℍ.X ◁ ℍ.antipode₂) ≫ ℍ.mul₂ = ε[ℍ.X] ≫ ℍ.one₂ := by
  simpa using @HopfObj.antipode_right C _ _ _ ℍ.X ℍ.hopf₂
@[reassoc (attr := simp)] lemma one₂_antipode₂ (ℍ : HopfBrace C) :
    ℍ.one₂ ≫ ℍ.antipode₂ = ℍ.one₂ := by simpa using @HopfObj.one_antipode C _ _ _ ℍ.X ℍ.hopf₂
@[reassoc (attr := simp)] lemma antipode₂_counit (ℍ : HopfBrace C) :
    ℍ.antipode₂ ≫ ε[ℍ.X] = ε[ℍ.X] := by simpa using @HopfObj.antipode_counit C _ _ _ ℍ.X ℍ.hopf₂
@[reassoc] lemma antipode₂_comul (ℍ : HopfBrace C) :
    ℍ.antipode₂ ≫ Δ[ℍ.X] = Δ[ℍ.X] ≫ (β_ ℍ.X ℍ.X).hom ≫ (ℍ.antipode₂ ⊗ₘ ℍ.antipode₂) := by
  simpa using @HopfObj.antipode_comul C _ _ _ ℍ.X ℍ.hopf₂
@[reassoc] lemma mul₂_antipode₂ (ℍ : HopfBrace C) :
    ℍ.mul₂ ≫ ℍ.antipode₂ = (ℍ.antipode₂ ⊗ₘ ℍ.antipode₂) ≫ (β_ ℍ.X ℍ.X).hom ≫ ℍ.mul₂ := by
  simpa using @HopfObj.mul_antipode C _ _ _ ℍ.X ℍ.hopf₂

/-- `ℍ.mul₂` is a comonoid morphism `(ℍ.X ⊗ ℍ.X) ⟶ ℍ.X` with respect to `ℍ.comon`. -/
theorem isComonHom_mul₂ (ℍ : HopfBrace C) : IsComonHom (M := ℍ.X ⊗ ℍ.X) ℍ.mul₂ :=
  ⟨ℍ.mul₂_counit, by simp [ℍ.mul₂_comul]⟩
/-- `ℍ.mul₁` is a comonoid morphism `(ℍ.X ⊗ ℍ.X) ⟶ ℍ.X` with respect to `ℍ.comon`. -/
theorem isComonHom_mul₁ (ℍ : HopfBrace C) : IsComonHom (M := ℍ.X ⊗ ℍ.X) ℍ.mul₁ :=
  ⟨ℍ.mul₁_counit, by simp [ℍ.mul₁_comul]⟩

/-- Hopf brace compatibility law stated in terms of `ℍ.mul₁`, `ℍ.mul₂`, `Δ[ℍ.X]`, and `ℍ.gamma`. -/
@[reassoc] theorem mul₂_mul₁_gamma (ℍ : HopfBrace C) :
    (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₂ =
      (Δ[ℍ.X] ▷ (ℍ.X ⊗ ℍ.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁ :=
  ℍ.mul₂_mul₁

/-- Equivalent Hopf brace compatibility law stated in terms of `ℍ.gammaPrime`. -/
@[reassoc] theorem mul₂_mul₁_gammaPrime (ℍ : HopfBrace C) :
    (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₂ =
      (Δ[ℍ.X] ▷ (ℍ.X ⊗ ℍ.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gammaPrime ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁ := by
  rw [ℍ.mul₂_mul₁_gamma]
  exact @compat_rhs_gammaActionOf_eq_gammaPrimeActionOf C _ _ _ ℍ.X _ ℍ.mon₁ ℍ.antipode₁ ℍ.mul₂

/-- Reconstruction of `ℍ.mul₂` from `ℍ.mul₁` and `ℍ.gamma`. -/
theorem mul₂_eq_mul₁_gamma (ℍ : HopfBrace C) :
    ℍ.mul₂ = (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma) ≫ ℍ.mul₁ :=
  mul₂_eq_mul₁_gamma_of_toComonObj_eq ℍ.X ℍ.hopf₁ ℍ.hopf₂ ℍ.toComonObj₁_eq

/-- Reconstruction of `ℍ.mul₂` from `ℍ.mul₁` and `ℍ.gammaPrime`. -/
theorem mul₂_eq_mul₁_gammaPrime (ℍ : HopfBrace C) :
    ℍ.mul₂ =
      (Δ[ℍ.X] ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gammaPrime ▷ ℍ.X) ≫ ℍ.mul₁ :=
  mul₂_eq_mul₁_gammaPrime_of_toComonObj_eq ℍ.X ℍ.hopf₁ ℍ.hopf₂ ℍ.toComonObj₁_eq

/-- A Hopf brace `ℍ` is cocommutative when its shared underlying comonoid `(ℍ.X, ℍ.comon)` is
cocommutative (`IsCommComonObj ℍ.X`). -/
def IsCocomm (ℍ : HopfBrace C) : Prop := IsCommComonObj ℍ.X
/-- Characterization of `HopfBrace.IsCocomm` via `IsCommComonObj ℍ.X`. -/
theorem isCocomm_iff_isCommComonObj (ℍ : HopfBrace C) : ℍ.IsCocomm ↔ IsCommComonObj ℍ.X := by rfl
/-- Characterization of `HopfBrace.IsCocomm` by `ℍ.comul ≫ (β_ ℍ.X ℍ.X).hom = ℍ.comul`. -/
@[simp] theorem isCocomm_iff (ℍ : HopfBrace C) :
    ℍ.IsCocomm ↔ ℍ.comul ≫ (β_ ℍ.X ℍ.X).hom = ℍ.comul :=
  ⟨fun h ↦ @IsCommComonObj.comul_comm C _ _ _ ℍ.X _ h, fun h ↦ ⟨h⟩⟩
/-- Promote `h : ℍ.IsCocomm` to `IsCommComonObj ℍ.X`. -/
theorem IsCocomm.isCommComonObj {ℍ : HopfBrace C} (h : ℍ.IsCocomm) : IsCommComonObj ℍ.X := h

/-- A morphism `f : ℍ ⟶ 𝔹` of Hopf braces in `C` is a morphism `hom : ℍ.X ⟶ 𝔹.X` in `C` that is
simultaneously a bimonoid (hence Hopf monoid) morphism `H₁ ⟶ B₁` and `H₂ ⟶ B₂`. -/
structure Hom (ℍ 𝔹 : HopfBrace C) where
  /-- The underlying morphism `ℍ.X ⟶ 𝔹.X` in `C`. -/
  hom : ℍ.X ⟶ 𝔹.X
  /-- Compatibility with the first bimonoid structures `ℍ.bimon₁` and `𝔹.bimon₁`. -/
  isBimonHom₁ : @IsBimonHom C _ _ _ ℍ.X 𝔹.X ℍ.bimon₁ 𝔹.bimon₁ hom := by cat_disch
  /-- Compatibility with the second bimonoid structures `ℍ.bimon₂` and `𝔹.bimon₂`. -/
  isBimonHom₂ : @IsBimonHom C _ _ _ ℍ.X 𝔹.X ℍ.bimon₂ 𝔹.bimon₂ hom := by cat_disch

/-- Two morphisms of Hopf braces are equal iff their underlying morphisms in `C` agree. -/
@[ext] theorem Hom.ext {ℍ 𝔹 : HopfBrace C} {f g : Hom ℍ 𝔹} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

/-- Category structure on `HopfBrace C` (`HBr`). -/
instance instCategory : Category (HopfBrace C) where
  Hom := Hom
  id ℍ :=
    { hom := 𝟙 ℍ.X
      isBimonHom₁ := by let _ := ℍ.bimon₁; exact ⟨⟩
      isBimonHom₂ := by let _ := ℍ.bimon₂; exact ⟨⟩ }
  comp {ℍ 𝔹 𝕂} f g :=
    { hom := f.hom ≫ g.hom
      isBimonHom₁ := by
        let _ := ℍ.bimon₁; let _ := 𝔹.bimon₁; let _ := 𝕂.bimon₁
        exact { one_hom := by rw [← Category.assoc, f.isBimonHom₁.one_hom, g.isBimonHom₁.one_hom]
                mul_hom := by rw [← Category.assoc, f.isBimonHom₁.mul_hom, Category.assoc,
                  g.isBimonHom₁.mul_hom, tensorHom_comp_tensorHom_assoc]
                hom_counit := by
                  rw [Category.assoc, g.isBimonHom₁.hom_counit, f.isBimonHom₁.hom_counit]
                hom_comul := by rw [Category.assoc, g.isBimonHom₁.hom_comul, ← Category.assoc,
                  f.isBimonHom₁.hom_comul, Category.assoc, tensorHom_comp_tensorHom] }
      isBimonHom₂ := by
        let _ := ℍ.bimon₂; let _ := 𝔹.bimon₂; let _ := 𝕂.bimon₂
        exact { one_hom := by rw [← Category.assoc, f.isBimonHom₂.one_hom, g.isBimonHom₂.one_hom]
                mul_hom := by rw [← Category.assoc, f.isBimonHom₂.mul_hom, Category.assoc,
                  g.isBimonHom₂.mul_hom, tensorHom_comp_tensorHom_assoc]
                hom_counit := by
                  rw [Category.assoc, g.isBimonHom₂.hom_counit, f.isBimonHom₂.hom_counit]
                hom_comul := by rw [Category.assoc, g.isBimonHom₂.hom_comul, ← Category.assoc,
                  f.isBimonHom₂.hom_comul, Category.assoc, tensorHom_comp_tensorHom] } }

@[simp] lemma id_hom (ℍ : HopfBrace C) : Hom.hom (𝟙 ℍ) = 𝟙 ℍ.X := by rfl
@[reassoc, simp] lemma comp_hom {ℍ 𝔹 𝕂 : HopfBrace C} (f : ℍ ⟶ 𝔹) (g : 𝔹 ⟶ 𝕂) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl
/-- Additional extensionality lemma typed with categorical arrows `ℍ ⟶ 𝔹`. -/
@[ext] theorem hom_ext {ℍ 𝔹 : HopfBrace C} {f g : ℍ ⟶ 𝔹} (h : f.hom = g.hom) : f = g := Hom.ext h

/-- The underlying morphism of a Hopf brace morphism is a comonoid morphism on shared comonoids. -/
instance instIsComonHom {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) : IsComonHom f.hom where
  hom_counit := by
    simpa using @IsComonHom.hom_counit C _ _ ℍ.X 𝔹.X ℍ.hopf₁.toComonObj 𝔹.hopf₁.toComonObj f.hom
      f.isBimonHom₁.toIsComonHom
  hom_comul := by
    simpa using @IsComonHom.hom_comul C _ _ ℍ.X 𝔹.X ℍ.hopf₁.toComonObj 𝔹.hopf₁.toComonObj f.hom
      f.isBimonHom₁.toIsComonHom

/-- Construct a Hopf brace morphism from explicit unit, multiplication, counit, and
comultiplication preservation equations. -/
def Hom.mk' {ℍ 𝔹 : HopfBrace C} (f : ℍ.X ⟶ 𝔹.X)
    (hone₁ : ℍ.one₁ ≫ f = 𝔹.one₁) (hmul₁ : ℍ.mul₁ ≫ f = (f ⊗ₘ f) ≫ 𝔹.mul₁)
    (hone₂ : ℍ.one₂ ≫ f = 𝔹.one₂) (hmul₂ : ℍ.mul₂ ≫ f = (f ⊗ₘ f) ≫ 𝔹.mul₂)
    (hcounit : f ≫ ε[𝔹.X] = ε[ℍ.X]) (hcomul : f ≫ Δ[𝔹.X] = Δ[ℍ.X] ≫ (f ⊗ₘ f)) : ℍ ⟶ 𝔹 where
  hom := f
  isBimonHom₁ := by
    let _ := ℍ.bimon₁; let _ := 𝔹.bimon₁
    exact { one_hom := hone₁, mul_hom := hmul₁,
            hom_counit := by simpa using hcounit, hom_comul := by simpa using hcomul }
  isBimonHom₂ := by
    let _ := ℍ.bimon₂; let _ := 𝔹.bimon₂
    exact { one_hom := hone₂, mul_hom := hmul₂,
            hom_counit := by simpa using hcounit, hom_comul := by simpa using hcomul }

@[simp] lemma Hom.mk'_hom {ℍ 𝔹 : HopfBrace C} (f : ℍ.X ⟶ 𝔹.X) (h1 h2 h3 h4 h5 h6) :
    (Hom.mk' f h1 h2 h3 h4 h5 h6).hom = f := by rfl
@[reassoc (attr := simp)] lemma one₁_hom {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    ℍ.one₁ ≫ f.hom = 𝔹.one₁ :=
  @IsMonHom.one_hom C _ _ ℍ.X 𝔹.X ℍ.mon₁ 𝔹.mon₁ f.hom f.isBimonHom₁.toIsMonHom
@[reassoc (attr := simp)] lemma mul₁_hom {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    ℍ.mul₁ ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ 𝔹.mul₁ :=
  @IsMonHom.mul_hom C _ _ ℍ.X 𝔹.X ℍ.mon₁ 𝔹.mon₁ f.hom f.isBimonHom₁.toIsMonHom
@[reassoc (attr := simp)] lemma one₂_hom {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    ℍ.one₂ ≫ f.hom = 𝔹.one₂ :=
  @IsMonHom.one_hom C _ _ ℍ.X 𝔹.X ℍ.mon₂ 𝔹.mon₂ f.hom f.isBimonHom₂.toIsMonHom
@[reassoc (attr := simp)] lemma mul₂_hom {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    ℍ.mul₂ ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ 𝔹.mul₂ :=
  @IsMonHom.mul_hom C _ _ ℍ.X 𝔹.X ℍ.mon₂ 𝔹.mon₂ f.hom f.isBimonHom₂.toIsMonHom

/-- Every Hopf brace morphism automatically intertwines the first antipodes `antipode₁`. -/
@[reassoc (attr := simp)] theorem hom_antipode₁ {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    f.hom ≫ 𝔹.antipode₁ = ℍ.antipode₁ ≫ f.hom :=
  @HopfObj.hom_antipode C _ _ _ ℍ.X 𝔹.X ℍ.hopf₁ 𝔹.hopf₁ f.hom f.isBimonHom₁
/-- Every Hopf brace morphism automatically intertwines the second antipodes `antipode₂`. -/
@[reassoc (attr := simp)] theorem hom_antipode₂ {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    f.hom ≫ 𝔹.antipode₂ = ℍ.antipode₂ ≫ f.hom :=
  @HopfObj.hom_antipode C _ _ _ ℍ.X 𝔹.X ℍ.hopf₂ 𝔹.hopf₂ f.hom f.isBimonHom₂

/-- Every Hopf brace morphism intertwines the operations `gamma`. -/
@[reassoc (attr := simp)] theorem hom_gamma {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    ℍ.gamma ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ 𝔹.gamma := by
  rw [gamma_def, gamma_def, Category.assoc, Category.assoc, Category.assoc, mul₁_hom,
    ← Category.assoc (ℍ.antipode₁ ⊗ₘ ℍ.mul₂), tensorHom_comp_tensorHom, ← hom_antipode₁, mul₂_hom,
    ← tensorHom_comp_tensorHom_assoc f.hom (f.hom ⊗ₘ f.hom) 𝔹.antipode₁ 𝔹.mul₂,
    ← associator_naturality_assoc, tensorHom_def_assoc (f.hom ⊗ₘ f.hom) f.hom,
    ← comp_whiskerRight_assoc, ← IsComonHom.hom_comul, comp_whiskerRight_assoc,
    ← whisker_exchange_assoc, ← tensorHom_def_assoc]

/-- Every Hopf brace morphism intertwines the dual operations `gammaPrime`. -/
@[reassoc (attr := simp)] theorem hom_gammaPrime {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    ℍ.gammaPrime ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ 𝔹.gammaPrime := by
  rw [gammaPrime_def, gammaPrime_def]
  simp only [Category.assoc]
  rw [mul₁_hom, ← Category.assoc (ℍ.mul₂ ⊗ₘ ℍ.antipode₁), tensorHom_comp_tensorHom,
    mul₂_hom, ← hom_antipode₁,
    ← tensorHom_comp_tensorHom_assoc (f.hom ⊗ₘ f.hom) f.hom 𝔹.mul₂ 𝔹.antipode₁,
    ← associator_inv_naturality_assoc]
  have hmid : (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) =
      (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) ≫ (𝔹.X ◁ (β_ 𝔹.X 𝔹.X).hom) := by
    rw [← id_tensorHom ℍ.X (β_ ℍ.X ℍ.X).hom, tensorHom_comp_tensorHom, Category.id_comp,
      ← BraidedCategory.braiding_naturality, ← Category.comp_id f.hom,
      ← tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
  rw [reassoc_of% hmid, ← associator_naturality_assoc, tensorHom_def_assoc (f.hom ⊗ₘ f.hom) f.hom,
    ← comp_whiskerRight_assoc, ← IsComonHom.hom_comul, comp_whiskerRight_assoc,
    ← whisker_exchange_assoc, ← tensorHom_def_assoc]

variable (C) in
/-- Faithful forgetful functor `HopfBrace C ⥤ C` sending `ℍ ↦ ℍ.X`. -/
@[expose] def forget : HopfBrace C ⥤ C where obj ℍ := ℍ.X; map f := f.hom
@[simp] lemma forget_obj (ℍ : HopfBrace C) : (forget C).obj ℍ = ℍ.X := by rfl
@[simp] lemma forget_map {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) : (forget C).map f = f.hom := by rfl
/-- The forgetful functor `HopfBrace.forget C` is faithful. -/
instance instFaithfulForget : (forget C).Faithful where map_injective h := Hom.ext h

/-- The trivial Hopf brace `ℍ_triv = (H, H)` associated to any Hopf monoid `H` in `C`. -/
@[expose] def trivial (H : C) [HopfObj H] : HopfBrace C where
  X := H; comon := inferInstance; hopf₁ := inferInstance; hopf₂ := inferInstance
  mul₂_mul₁ := by
    rw [gammaActionOf_self]
    have hsplit : (μ[H] ⊗ₘ ((ε[H] ▷ H) ≫ (λ_ H).hom)) =
        ((H ⊗ H) ◁ (ε[H] ▷ H)) ≫ ((H ⊗ H) ◁ (λ_ H).hom) ≫ (μ[H] ▷ H) := by
      rw [tensorHom_def' μ[H], whiskerLeft_comp_assoc, whisker_exchange]
    have hnat := (tensorμ_natural_left (𝟙 H) ε[H] H H).symm
    rw [id_tensorHom, id_whiskerRight, id_tensorHom] at hnat
    rw [hsplit, Category.assoc, Category.assoc, reassoc_of% hnat, ← comp_whiskerRight_assoc,
      ComonObj.comul_counit]
    have hcoh : ((ρ_ H).inv ▷ (H ⊗ H)) ≫ tensorμ H (𝟙_ C) H H ≫ ((H ⊗ H) ◁ (λ_ H).hom) =
        (α_ H H H).inv := by simp only [tensorμ, braiding_tensorUnit_left]; monoidal
    rw [reassoc_of% hcoh, MonObj.mul_assoc_flip]

@[simp] lemma trivial_X (H : C) [HopfObj H] : (trivial H).X = H := by rfl
@[simp] lemma trivial_one₁ (H : C) [HopfObj H] : (trivial H).one₁ = η[H] := by rfl
@[simp] lemma trivial_mul₁ (H : C) [HopfObj H] : (trivial H).mul₁ = μ[H] := by rfl
@[simp] lemma trivial_antipode₁ (H : C) [HopfObj H] : (trivial H).antipode₁ = 𝒮[H] := by rfl
@[simp] lemma trivial_one₂ (H : C) [HopfObj H] : (trivial H).one₂ = η[H] := by rfl
@[simp] lemma trivial_mul₂ (H : C) [HopfObj H] : (trivial H).mul₂ = μ[H] := by rfl
@[simp] lemma trivial_antipode₂ (H : C) [HopfObj H] : (trivial H).antipode₂ = 𝒮[H] := by rfl
/-- On `HopfBrace.trivial H`, `gamma` collapses to the counit action `(ε[H] ▷ H) ≫ (λ_ H).hom`. -/
@[simp] theorem trivial_gamma (H : C) [HopfObj H] :
    (trivial H).gamma = (ε[H] ▷ H) ≫ (λ_ H).hom := gammaActionOf_self H
/-- On `HopfBrace.trivial H`, `gammaPrime` coincides with `HopfObj.adjointAction H`. -/
@[simp] theorem trivial_gammaPrime (H : C) [HopfObj H] :
    (trivial H).gammaPrime = HopfObj.adjointAction H := gammaPrimeActionOf_self H

end HopfBrace

variable (C) in
/-- The full subcategory `CocommHopfBrace C` (`cocHBr`) of cocommutative Hopf braces in `C`. -/
structure CocommHopfBrace where
  /-- The underlying Hopf brace in `C`. -/
  toHopfBrace : HopfBrace C
  /-- Cocommutativity of the shared underlying comonoid. -/
  isCocomm : toHopfBrace.IsCocomm

namespace CocommHopfBrace

/-- Induced `IsCommComonObj` instance on the underlying object of a cocommutative Hopf brace. -/
instance instIsCommComonObj (ℍ : CocommHopfBrace C) : IsCommComonObj ℍ.toHopfBrace.X :=
  ℍ.isCocomm.isCommComonObj
/-- Full subcategory structure on `CocommHopfBrace C` induced from `HopfBrace C`. -/
instance instCategory : Category (CocommHopfBrace C) :=
  inferInstanceAs <| Category (InducedCategory (HopfBrace C) CocommHopfBrace.toHopfBrace)
@[ext] theorem hom_ext {ℍ 𝔹 : CocommHopfBrace C} {f g : ℍ ⟶ 𝔹} (h : f.hom.hom = g.hom.hom) :
    f = g := InducedCategory.hom_ext (HopfBrace.Hom.ext h)

variable (C) in
/-- Canonical full and faithful inclusion functor `CocommHopfBrace C ⥤ HopfBrace C`. -/
@[expose] def incl : CocommHopfBrace C ⥤ HopfBrace C :=
  inducedFunctor CocommHopfBrace.toHopfBrace

@[simp] lemma incl_obj (ℍ : CocommHopfBrace C) : (incl C).obj ℍ = ℍ.toHopfBrace := by rfl
@[simp] lemma incl_map_hom {ℍ 𝔹 : CocommHopfBrace C} (f : ℍ ⟶ 𝔹) :
    ((incl C).map f).hom = f.hom.hom := by rfl
/-- Bundled full-and-faithful witness for `CocommHopfBrace.incl C`. -/
def fullyFaithfulIncl : (incl C).FullyFaithful :=
  fullyFaithfulInducedFunctor CocommHopfBrace.toHopfBrace
/-- `CocommHopfBrace.incl C` is full. -/
instance instFullIncl : (incl C).Full := fullyFaithfulIncl.full
/-- `CocommHopfBrace.incl C` is faithful. -/
instance instFaithfulIncl : (incl C).Faithful := fullyFaithfulIncl.faithful

end CocommHopfBrace

end HopfBraceDef

end Papers.arxiv_2603_22932
