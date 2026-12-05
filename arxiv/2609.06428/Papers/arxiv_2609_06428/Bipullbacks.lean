module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Luca Mesiti, and
   Tim Van der Linden, "A two-categorical Snake Lemma", arXiv:2609.06428 (v1),
   https://arxiv.org/abs/2609.06428v1. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2609_06428.Normality

/-!
# Bipullbacks and the Squares of a Morphism of Short 2-Exact Sequences

This module formalizes Section 5 of Caviglia–Mesiti–Van der Linden, *A two-categorical Snake Lemma*
(`arXiv:2609.06428v1`): bipullbacks (bi-iso-comma objects) and dual bipushouts, the equivalence
between 2-kernels (resp. 2-cokernels) and bipullbacks (resp. bipushouts) along a chosen null
morphism in a bicategory with a strong bizero object, stability of 2-kernels and normal
2-monomorphisms under bipullback (and dually of 2-cokernels and normal 2-epimorphisms under
bipushout), and the properties of the left and right squares of a morphism of short 2-exact
sequences.

## Main declarations

- `IsBipullback`, `isBipullback_def`, `isBipullback_iff`, `IsBipushout`, `isBipushout_def`,
  `isBipushout_iff`: bipullbacks and bipushouts in arbitrary bicategories, with 1-dimensional
  essential universality (including the explicit pasting law) and 2-dimensional full faithfulness
  on compatible 2-cell pairs.
- `isBipushout_iff_op`, `isBipullback_op_iff`, `isBipushout_op_iff`: 1-cell duality in `Bᵒᵖ`
  exchanging bipullbacks and bipushouts.
- `isTwoKernel_iff_isBipullback`, `isTwoCokernel_iff_isBipushout`: characterization of 2-kernels
  (resp. 2-cokernels) as bipullbacks along `fromBizero` (resp. bipushouts along `toBizero`).
- `IsBipullback.isTwoKernel_of_isTwoKernel`, `IsBipullback.isNormalTwoMono_of_isNormalTwoMono`,
  `IsBipushout.isTwoCokernel_of_isTwoCokernel`, `IsBipushout.isNormalTwoEpi_of_isNormalTwoEpi`:
  stability of 2-kernels/normal 2-monomorphisms under bipullback and duals for bipushouts.
- `isBipullback_left_of_isTwoKernel_of_isTwoMono`,
  `ShortTwoExactMorphism.isBipullback_left_of_isTwoMono`,
  `isBipushout_right_of_isTwoCokernel_of_isTwoEpi`,
  `ShortTwoExactMorphism.isBipushout_right_of_isTwoEpi`: when the right vertical `h` is a
  2-monomorphism, the left square is a bipullback (both minimal-hypothesis and short 2-exact
  versions, plus duals).
- `isEquivalence_left_of_isBipullback_right`,
  `ShortTwoExactMorphism.isEquivalence_left_of_isBipullback_right`: when the right square of a
  morphism of short 2-exact sequences is a bipullback, the left vertical `f` is an internal
  equivalence.
- `isEquivalence_right_of_isBipushout_left`,
  `ShortTwoExactMorphism.isEquivalence_right_of_isBipushout_left`: dual via `Bᵒᵖ` showing that when
  the left square is a bipushout, the right vertical `h` is an internal equivalence.

## Source correspondence

Compiled source: `snake.tex` (`arXiv:2609.06428v1`, Section 5,
`\label{S:Bipullbacks}`).

- `\label{Def Bipullback}`: `IsBipullback`, `isBipullback_def`, `isBipullback_iff`, `IsBipushout`,
  `isBipushout_def`, `isBipushout_iff`, `isBipushout_iff_op`, `isBipullback_op_iff`,
  `isBipushout_op_iff`.
- `\label{Kernel vs pullback}`: `isTwoKernel_iff_isBipullback`, `isTwoCokernel_iff_isBipushout`.
- `\label{P:NormalMonoBipullback}`: `IsBipullback.isTwoKernel_of_isTwoKernel`,
  `IsBipullback.isNormalTwoMono_of_isNormalTwoMono`,
  `IsBipushout.isTwoCokernel_of_isTwoCokernel`, `IsBipushout.isNormalTwoEpi_of_isNormalTwoEpi`.
- `\label{Mono Implies Left Pullback}`, `\label{Rem Left Pullback Cost}`:
  `isBipullback_left_of_isTwoKernel_of_isTwoMono`,
  `ShortTwoExactMorphism.isBipullback_left_of_isTwoMono`,
  `isBipushout_right_of_isTwoCokernel_of_isTwoEpi`,
  `ShortTwoExactMorphism.isBipushout_right_of_isTwoEpi`.
- `\label{Right Square Pullback}`: `isEquivalence_left_of_isBipullback_right`,
  `ShortTwoExactMorphism.isEquivalence_left_of_isBipullback_right`.
- `\label{Left Square Pushout}`: `isEquivalence_right_of_isBipushout_left`,
  `ShortTwoExactMorphism.isEquivalence_right_of_isBipushout_left`.

-/

@[expose] public section

namespace Papers.arxiv_2609_06428

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Category Opposite

universe w v u

/-! ### 1. Bipullbacks, Bipushouts, and `Bᵒᵖ` Duality -/

section BipullbackDef

variable {B : Type u} [Bicategory.{w, v} B]

private lemma op2_eq_iff {a b : Bᵒᵖ} {f g : a ⟶ b} {η θ : f ⟶ g} :
    η = θ ↔ η.unop2 = θ.unop2 :=
  ⟨congrArg _root_.Bicategory.Opposite.Hom2.unop2,
   fun h ↦ congrArg _root_.Bicategory.Opposite.op2 h⟩

/-- A square `(p₁ : P ⟶ A, p₂ : P ⟶ B', φ : p₁ ≫ f ≅ p₂ ≫ g)` over the cospan
`f : A ⟶ C` and `g : B' ⟶ C` in a bicategory `B` is a **bipullback** (or bi-iso-comma object) if:
1. every 2-commutative square `(a : Z ⟶ A, b : Z ⟶ B', ψ : a ≫ f ≅ b ≫ g)` factors through `P`
   via some `u : Z ⟶ P` and invertible 2-cells `γ₁ : a ≅ u ≫ p₁` and `γ₂ : b ≅ u ≫ p₂` pasting
   with `φ` to `ψ`; and
2. for all parallel 1-morphisms `u, v : Z ⟶ P`, every pair of 2-cells
   `λ₁ : u ≫ p₁ ⟶ v ≫ p₁` and `λ₂ : u ≫ p₂ ⟶ v ≫ p₂` compatible with `φ` lifts to a unique
   2-cell `μ : u ⟶ v` satisfying `μ ▷ p₁ = λ₁` and `μ ▷ p₂ = λ₂`. -/
def IsBipullback {P A B' C : B} (p₁ : P ⟶ A) (p₂ : P ⟶ B')
    (f : A ⟶ C) (g : B' ⟶ C) (φ : p₁ ≫ f ≅ p₂ ≫ g) : Prop :=
  (∀ ⦃Z : B⦄ (a : Z ⟶ A) (b : Z ⟶ B') (ψ : a ≫ f ≅ b ≫ g),
    ∃ (u : Z ⟶ P) (γ₁ : a ≅ u ≫ p₁) (γ₂ : b ≅ u ≫ p₂),
      ψ.hom = (γ₁.hom ▷ f) ≫ (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv ≫ (γ₂.inv ▷ g)) ∧
  (∀ ⦃Z : B⦄ {u v : Z ⟶ P} (lam₁ : u ≫ p₁ ⟶ v ≫ p₁) (lam₂ : u ≫ p₂ ⟶ v ≫ p₂),
    (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv ≫ (lam₂ ▷ g) =
      (lam₁ ▷ f) ≫ (α_ v p₁ f).hom ≫ (v ◁ φ.hom) ≫ (α_ v p₂ g).inv →
    ∃! μ : u ⟶ v, μ ▷ p₁ = lam₁ ∧ μ ▷ p₂ = lam₂)

theorem isBipullback_def {P A B' C : B} (p₁ : P ⟶ A) (p₂ : P ⟶ B')
    (f : A ⟶ C) (g : B' ⟶ C) (φ : p₁ ≫ f ≅ p₂ ≫ g) :
    IsBipullback p₁ p₂ f g φ ↔
      (∀ ⦃Z : B⦄ (a : Z ⟶ A) (b : Z ⟶ B') (ψ : a ≫ f ≅ b ≫ g),
        ∃ (u : Z ⟶ P) (γ₁ : a ≅ u ≫ p₁) (γ₂ : b ≅ u ≫ p₂),
          ψ.hom = (γ₁.hom ▷ f) ≫ (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫
            (α_ u p₂ g).inv ≫ (γ₂.inv ▷ g)) ∧
      (∀ ⦃Z : B⦄ {u v : Z ⟶ P} (lam₁ : u ≫ p₁ ⟶ v ≫ p₁) (lam₂ : u ≫ p₂ ⟶ v ≫ p₂),
        (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv ≫ (lam₂ ▷ g) =
          (lam₁ ▷ f) ≫ (α_ v p₁ f).hom ≫ (v ◁ φ.hom) ≫ (α_ v p₂ g).inv →
        ∃! μ : u ⟶ v, μ ▷ p₁ = lam₁ ∧ μ ▷ p₂ = lam₂) := Iff.rfl

@[grind =]
theorem isBipullback_iff {P A B' C : B} (p₁ : P ⟶ A) (p₂ : P ⟶ B')
    (f : A ⟶ C) (g : B' ⟶ C) (φ : p₁ ≫ f ≅ p₂ ≫ g) :
    IsBipullback p₁ p₂ f g φ ↔
      (∀ ⦃Z : B⦄ (a : Z ⟶ A) (b : Z ⟶ B') (ψ : a ≫ f ≅ b ≫ g),
        ∃ (u : Z ⟶ P) (γ₁ : a ≅ u ≫ p₁) (γ₂ : b ≅ u ≫ p₂),
          ψ = whiskerRightIso γ₁ f ≪≫ α_ u p₁ f ≪≫ whiskerLeftIso u φ ≪≫
            (α_ u p₂ g).symm ≪≫ whiskerRightIso γ₂.symm g) ∧
      (∀ ⦃Z : B⦄ {u v : Z ⟶ P} (lam₁ : u ≫ p₁ ⟶ v ≫ p₁) (lam₂ : u ≫ p₂ ⟶ v ≫ p₂),
        (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv ≫ (lam₂ ▷ g) =
          (lam₁ ▷ f) ≫ (α_ v p₁ f).hom ≫ (v ◁ φ.hom) ≫ (α_ v p₂ g).inv →
        ∃! μ : u ⟶ v, μ ▷ p₁ = lam₁ ∧ μ ▷ p₂ = lam₂) := by
  rw [isBipullback_def]
  refine and_congr_left fun _ ↦ forall₃_congr fun Z a b ↦ forall_congr' fun ψ ↦
    exists_congr fun u ↦ exists_congr fun γ₁ ↦ exists_congr fun γ₂ ↦ ?_
  exact ⟨fun h ↦ Iso.ext h, fun h ↦ congrArg Iso.hom h⟩

/-- Dual notion to `IsBipullback`: a square `(f : C ⟶ A, g : C ⟶ B', i₁ : A ⟶ P, i₂ : B' ⟶ P,
φ : f ≫ i₁ ≅ g ≫ i₂)` under the span `(f, g)` in `B` is a **bipushout** if:
1. every 2-commutative cocone `(a : A ⟶ Z, b : B' ⟶ Z, ψ : f ≫ a ≅ g ≫ b)` factors through `P`
   via some `u : P ⟶ Z` and invertible 2-cells `γ₁ : a ≅ i₁ ≫ u` and `γ₂ : b ≅ i₂ ≫ u` pasting
   with `φ` to `ψ`; and
2. for all parallel 1-morphisms `u, v : P ⟶ Z`, every pair of 2-cells
   `λ₁ : i₁ ≫ u ⟶ i₁ ≫ v` and `λ₂ : i₂ ≫ u ⟶ i₂ ≫ v` compatible with `φ` descends to a unique
   2-cell `μ : u ⟶ v` satisfying `i₁ ◁ μ = λ₁` and `i₂ ◁ μ = λ₂`. -/
def IsBipushout {C A B' P : B} (f : C ⟶ A) (g : C ⟶ B')
    (i₁ : A ⟶ P) (i₂ : B' ⟶ P) (φ : f ≫ i₁ ≅ g ≫ i₂) : Prop :=
  (∀ ⦃Z : B⦄ (a : A ⟶ Z) (b : B' ⟶ Z) (ψ : f ≫ a ≅ g ≫ b),
    ∃ (u : P ⟶ Z) (γ₁ : a ≅ i₁ ≫ u) (γ₂ : b ≅ i₂ ≫ u),
      ψ.hom = (f ◁ γ₁.hom) ≫ (α_ f i₁ u).inv ≫ (φ.hom ▷ u) ≫ (α_ g i₂ u).hom ≫ (g ◁ γ₂.inv)) ∧
  (∀ ⦃Z : B⦄ {u v : P ⟶ Z} (lam₁ : i₁ ≫ u ⟶ i₁ ≫ v) (lam₂ : i₂ ≫ u ⟶ i₂ ≫ v),
    (α_ f i₁ u).inv ≫ (φ.hom ▷ u) ≫ (α_ g i₂ u).hom ≫ (g ◁ lam₂) =
      (f ◁ lam₁) ≫ (α_ f i₁ v).inv ≫ (φ.hom ▷ v) ≫ (α_ g i₂ v).hom →
    ∃! μ : u ⟶ v, i₁ ◁ μ = lam₁ ∧ i₂ ◁ μ = lam₂)

theorem isBipushout_def {C A B' P : B} (f : C ⟶ A) (g : C ⟶ B')
    (i₁ : A ⟶ P) (i₂ : B' ⟶ P) (φ : f ≫ i₁ ≅ g ≫ i₂) :
    IsBipushout f g i₁ i₂ φ ↔
      (∀ ⦃Z : B⦄ (a : A ⟶ Z) (b : B' ⟶ Z) (ψ : f ≫ a ≅ g ≫ b),
        ∃ (u : P ⟶ Z) (γ₁ : a ≅ i₁ ≫ u) (γ₂ : b ≅ i₂ ≫ u),
          ψ.hom = (f ◁ γ₁.hom) ≫ (α_ f i₁ u).inv ≫ (φ.hom ▷ u) ≫
            (α_ g i₂ u).hom ≫ (g ◁ γ₂.inv)) ∧
      (∀ ⦃Z : B⦄ {u v : P ⟶ Z} (lam₁ : i₁ ≫ u ⟶ i₁ ≫ v) (lam₂ : i₂ ≫ u ⟶ i₂ ≫ v),
        (α_ f i₁ u).inv ≫ (φ.hom ▷ u) ≫ (α_ g i₂ u).hom ≫ (g ◁ lam₂) =
          (f ◁ lam₁) ≫ (α_ f i₁ v).inv ≫ (φ.hom ▷ v) ≫ (α_ g i₂ v).hom →
        ∃! μ : u ⟶ v, i₁ ◁ μ = lam₁ ∧ i₂ ◁ μ = lam₂) := Iff.rfl

@[grind =]
theorem isBipushout_iff {C A B' P : B} (f : C ⟶ A) (g : C ⟶ B')
    (i₁ : A ⟶ P) (i₂ : B' ⟶ P) (φ : f ≫ i₁ ≅ g ≫ i₂) :
    IsBipushout f g i₁ i₂ φ ↔
      (∀ ⦃Z : B⦄ (a : A ⟶ Z) (b : B' ⟶ Z) (ψ : f ≫ a ≅ g ≫ b),
        ∃ (u : P ⟶ Z) (γ₁ : a ≅ i₁ ≫ u) (γ₂ : b ≅ i₂ ≫ u),
          ψ = whiskerLeftIso f γ₁ ≪≫ (α_ f i₁ u).symm ≪≫ whiskerRightIso φ u ≪≫
            α_ g i₂ u ≪≫ whiskerLeftIso g γ₂.symm) ∧
      (∀ ⦃Z : B⦄ {u v : P ⟶ Z} (lam₁ : i₁ ≫ u ⟶ i₁ ≫ v) (lam₂ : i₂ ≫ u ⟶ i₂ ≫ v),
        (α_ f i₁ u).inv ≫ (φ.hom ▷ u) ≫ (α_ g i₂ u).hom ≫ (g ◁ lam₂) =
          (f ◁ lam₁) ≫ (α_ f i₁ v).inv ≫ (φ.hom ▷ v) ≫ (α_ g i₂ v).hom →
        ∃! μ : u ⟶ v, i₁ ◁ μ = lam₁ ∧ i₂ ◁ μ = lam₂) := by
  rw [isBipushout_def]
  refine and_congr_left fun _ ↦ forall₃_congr fun Z a b ↦ forall_congr' fun ψ ↦
    exists_congr fun u ↦ exists_congr fun γ₁ ↦ exists_congr fun γ₂ ↦ ?_
  exact ⟨fun h ↦ Iso.ext h, fun h ↦ congrArg Iso.hom h⟩

namespace IsBipullback

/-- Extract the 1-dimensional factorisation property of a bipullback. -/
theorem exists_lift {P A B' C Z : B} {p₁ : P ⟶ A} {p₂ : P ⟶ B'}
    {f : A ⟶ C} {g : B' ⟶ C} {φ : p₁ ≫ f ≅ p₂ ≫ g}
    (hp : IsBipullback p₁ p₂ f g φ) (a : Z ⟶ A) (b : Z ⟶ B') (ψ : a ≫ f ≅ b ≫ g) :
    ∃ (u : Z ⟶ P) (γ₁ : a ≅ u ≫ p₁) (γ₂ : b ≅ u ≫ p₂),
      ψ.hom = (γ₁.hom ▷ f) ≫ (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv ≫ (γ₂.inv ▷ g) :=
  hp.1 a b ψ

/-- Extract the 2-dimensional unique lifting property of a bipullback. -/
theorem existsUnique_twoHom {P A B' C Z : B} {p₁ : P ⟶ A} {p₂ : P ⟶ B'}
    {f : A ⟶ C} {g : B' ⟶ C} {φ : p₁ ≫ f ≅ p₂ ≫ g}
    (hp : IsBipullback p₁ p₂ f g φ) {u v : Z ⟶ P}
    (lam₁ : u ≫ p₁ ⟶ v ≫ p₁) (lam₂ : u ≫ p₂ ⟶ v ≫ p₂)
    (hcompat : (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv ≫ (lam₂ ▷ g) =
      (lam₁ ▷ f) ≫ (α_ v p₁ f).hom ≫ (v ◁ φ.hom) ≫ (α_ v p₂ g).inv) :
    ∃! μ : u ⟶ v, μ ▷ p₁ = lam₁ ∧ μ ▷ p₂ = lam₂ :=
  hp.2 lam₁ lam₂ hcompat

/-- Lift a compatible pair of invertible 2-cells `(λ₁ : u ≫ p₁ ≅ v ≫ p₁, λ₂ : u ≫ p₂ ≅ v ≫ p₂)`
along a bipullback to an invertible 2-cell `u ≅ v`. -/
noncomputable def isoOfCompIso {P A B' C Z : B} {p₁ : P ⟶ A} {p₂ : P ⟶ B'}
    {f : A ⟶ C} {g : B' ⟶ C} {φ : p₁ ≫ f ≅ p₂ ≫ g}
    (hp : IsBipullback p₁ p₂ f g φ) {u v : Z ⟶ P}
    (lam₁ : u ≫ p₁ ≅ v ≫ p₁) (lam₂ : u ≫ p₂ ≅ v ≫ p₂)
    (hcompat : (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv ≫ (lam₂.hom ▷ g) =
      (lam₁.hom ▷ f) ≫ (α_ v p₁ f).hom ≫ (v ◁ φ.hom) ≫ (α_ v p₂ g).inv) :
    u ≅ v := by
  have hcompat_inv : (α_ v p₁ f).hom ≫ (v ◁ φ.hom) ≫ (α_ v p₂ g).inv ≫ (lam₂.inv ▷ g) =
      (lam₁.inv ▷ f) ≫ (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv := by
    rw [← cancel_mono (lam₂.hom ▷ g), ← cancel_epi (lam₁.hom ▷ f)]
    simp only [Category.assoc]
    rw [← comp_whiskerRight, lam₂.inv_hom_id, id_whiskerRight, Category.comp_id]
    rw [← comp_whiskerRight_assoc, lam₁.hom_inv_id, id_whiskerRight, Category.id_comp]
    exact hcompat.symm
  let h₁ := hp.existsUnique_twoHom lam₁.hom lam₂.hom hcompat
  let h₂ := hp.existsUnique_twoHom lam₁.inv lam₂.inv hcompat_inv
  have hid_u := hp.existsUnique_twoHom (𝟙 (u ≫ p₁)) (𝟙 (u ≫ p₂)) (by
    rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id])
  have hid_v := hp.existsUnique_twoHom (𝟙 (v ≫ p₁)) (𝟙 (v ≫ p₂)) (by
    rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id])
  refine ⟨h₁.choose, h₂.choose, ?_, ?_⟩
  · refine hid_u.unique ⟨?_, ?_⟩ ⟨id_whiskerRight u p₁, id_whiskerRight u p₂⟩
    · rw [comp_whiskerRight, h₁.choose_spec.1.1, h₂.choose_spec.1.1, lam₁.hom_inv_id]
    · rw [comp_whiskerRight, h₁.choose_spec.1.2, h₂.choose_spec.1.2, lam₂.hom_inv_id]
  · refine hid_v.unique ⟨?_, ?_⟩ ⟨id_whiskerRight v p₁, id_whiskerRight v p₂⟩
    · rw [comp_whiskerRight, h₂.choose_spec.1.1, h₁.choose_spec.1.1, lam₁.inv_hom_id]
    · rw [comp_whiskerRight, h₂.choose_spec.1.2, h₁.choose_spec.1.2, lam₂.inv_hom_id]

@[simp, grind =]
theorem isoOfCompIso_hom_whiskerRight_fst {P A B' C Z : B} {p₁ : P ⟶ A} {p₂ : P ⟶ B'}
    {f : A ⟶ C} {g : B' ⟶ C} {φ : p₁ ≫ f ≅ p₂ ≫ g}
    (hp : IsBipullback p₁ p₂ f g φ) {u v : Z ⟶ P}
    (lam₁ : u ≫ p₁ ≅ v ≫ p₁) (lam₂ : u ≫ p₂ ≅ v ≫ p₂)
    (hcompat : (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv ≫ (lam₂.hom ▷ g) =
      (lam₁.hom ▷ f) ≫ (α_ v p₁ f).hom ≫ (v ◁ φ.hom) ≫ (α_ v p₂ g).inv) :
    (hp.isoOfCompIso lam₁ lam₂ hcompat).hom ▷ p₁ = lam₁.hom :=
  (hp.existsUnique_twoHom lam₁.hom lam₂.hom hcompat).choose_spec.1.1

@[simp, grind =]
theorem isoOfCompIso_hom_whiskerRight_snd {P A B' C Z : B} {p₁ : P ⟶ A} {p₂ : P ⟶ B'}
    {f : A ⟶ C} {g : B' ⟶ C} {φ : p₁ ≫ f ≅ p₂ ≫ g}
    (hp : IsBipullback p₁ p₂ f g φ) {u v : Z ⟶ P}
    (lam₁ : u ≫ p₁ ≅ v ≫ p₁) (lam₂ : u ≫ p₂ ≅ v ≫ p₂)
    (hcompat : (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv ≫ (lam₂.hom ▷ g) =
      (lam₁.hom ▷ f) ≫ (α_ v p₁ f).hom ≫ (v ◁ φ.hom) ≫ (α_ v p₂ g).inv) :
    (hp.isoOfCompIso lam₁ lam₂ hcompat).hom ▷ p₂ = lam₂.hom :=
  (hp.existsUnique_twoHom lam₁.hom lam₂.hom hcompat).choose_spec.1.2

/-- Symmetry of bipullbacks: swapping the two legs `(p₁, f)` and `(p₂, g)` and inverting the
filling 2-isomorphism `φ` preserves `IsBipullback`. -/
theorem symm {P A B' C : B} {p₁ : P ⟶ A} {p₂ : P ⟶ B'}
    {f : A ⟶ C} {g : B' ⟶ C} {φ : p₁ ≫ f ≅ p₂ ≫ g}
    (hp : IsBipullback p₁ p₂ f g φ) :
    IsBipullback p₂ p₁ g f φ.symm := by
  rw [isBipullback_iff] at hp
  rw [isBipullback_iff]
  obtain ⟨hp1, hp2⟩ := hp
  refine ⟨fun Z b a ψ ↦ ?_, fun Z u v lam₂ lam₁ hcompat ↦ ?_⟩
  · obtain ⟨u, γ₁, γ₂, hψ⟩ := hp1 a b ψ.symm
    refine ⟨u, γ₂, γ₁, ?_⟩
    apply Iso.ext
    have hψinv : ψ.inv = (whiskerRightIso γ₁ f ≪≫ α_ u p₁ f ≪≫ whiskerLeftIso u φ ≪≫
        (α_ u p₂ g).symm ≪≫ whiskerRightIso γ₂.symm g).hom := congrArg Iso.hom hψ
    rw [← cancel_epi ψ.inv, ψ.inv_hom_id, hψinv]
    simp [Category.assoc]
  · have hcompat' : (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv ≫ (lam₂ ▷ g) =
        (lam₁ ▷ f) ≫ (α_ v p₁ f).hom ≫ (v ◁ φ.hom) ≫ (α_ v p₂ g).inv := by
      have h1 : lam₁ ▷ f =
          (α_ u p₁ f).hom ≫ (u ◁ φ.hom) ≫ (α_ u p₂ g).inv ≫
            (lam₂ ▷ g ≫ (α_ v p₂ g).hom ≫ (v ◁ φ.symm.hom) ≫ (α_ v p₁ f).inv) := by
        rw [← hcompat]
        simp
      rw [h1]
      simp [Category.assoc]
    obtain ⟨μ, ⟨hμ₁, hμ₂⟩, huniq⟩ := hp2 lam₁ lam₂ hcompat'
    exact ⟨μ, ⟨hμ₂, hμ₁⟩, fun ν ⟨hν₂, hν₁⟩ ↦ huniq ν ⟨hν₁, hν₂⟩⟩

end IsBipullback

/-- Symmetry of bipushouts: swapping the two legs `(f, i₁)` and `(g, i₂)` and inverting `φ`
preserves `IsBipushout`. -/
theorem IsBipushout.symm {C A B' P : B} {f : C ⟶ A} {g : C ⟶ B'}
    {i₁ : A ⟶ P} {i₂ : B' ⟶ P} {φ : f ≫ i₁ ≅ g ≫ i₂}
    (hp : IsBipushout f g i₁ i₂ φ) :
    IsBipushout g f i₂ i₁ φ.symm := by
  rw [isBipushout_iff] at hp ⊢
  obtain ⟨hp1, hp2⟩ := hp
  refine ⟨fun Z b a ψ ↦ ?_, fun Z u v lam₂ lam₁ hcompat ↦ ?_⟩
  · obtain ⟨u, γ₁, γ₂, hψ⟩ := hp1 a b ψ.symm
    refine ⟨u, γ₂, γ₁, ?_⟩
    apply Iso.ext
    have hψinv : ψ.inv = (whiskerLeftIso f γ₁ ≪≫ (α_ f i₁ u).symm ≪≫ whiskerRightIso φ u ≪≫
        α_ g i₂ u ≪≫ whiskerLeftIso g γ₂.symm).hom := congrArg Iso.hom hψ
    rw [← cancel_epi ψ.inv, ψ.inv_hom_id, hψinv]
    simp [Category.assoc]
  · have hcompat' : (α_ f i₁ u).inv ≫ (φ.hom ▷ u) ≫ (α_ g i₂ u).hom ≫ (g ◁ lam₂) =
        (f ◁ lam₁) ≫ (α_ f i₁ v).inv ≫ (φ.hom ▷ v) ≫ (α_ g i₂ v).hom := by
      have h1 : f ◁ lam₁ =
          (α_ f i₁ u).inv ≫ (φ.hom ▷ u) ≫ (α_ g i₂ u).hom ≫
            (g ◁ lam₂ ≫ (α_ g i₂ v).inv ≫ (φ.symm.hom ▷ v) ≫ (α_ f i₁ v).hom) := by
        rw [← hcompat]
        simp
      rw [h1]
      simp [Category.assoc]
    obtain ⟨μ, ⟨hμ₁, hμ₂⟩, huniq⟩ := hp2 lam₁ lam₂ hcompat'
    exact ⟨μ, ⟨hμ₂, hμ₁⟩, fun ν ⟨hν₂, hν₁⟩ ↦ huniq ν ⟨hν₁, hν₂⟩⟩

/-- A square `(f, g, i₁, i₂, φ)` in `B` is a bipushout if and only if its 1-cell opposite
`(i₁.op, i₂.op, f.op, g.op, φ.op2)` in `Bᵒᵖ` is a bipullback. -/
theorem isBipushout_iff_op {C A B' P : B} (f : C ⟶ A) (g : C ⟶ B')
    (i₁ : A ⟶ P) (i₂ : B' ⟶ P) (φ : f ≫ i₁ ≅ g ≫ i₂) :
    IsBipushout f g i₁ i₂ φ ↔ IsBipullback i₁.op i₂.op f.op g.op φ.op2 := by
  rw [isBipushout_def, isBipullback_def]
  refine and_congr ?_ ?_
  · constructor
    · intro h1 Z a b ψ
      obtain ⟨u, γ₁, γ₂, hψ⟩ := h1 a.unop b.unop ψ.unop2
      exact ⟨u.op, γ₁.op2, γ₂.op2, op2_eq_iff.2 hψ⟩
    · intro h1 Z a b ψ
      obtain ⟨u, γ₁, γ₂, hψ⟩ := h1 a.op b.op ψ.op2
      exact ⟨u.unop, γ₁.unop2, γ₂.unop2, op2_eq_iff.1 hψ⟩
  · constructor
    · intro h2 Z u v lam₁ lam₂ hcompat
      obtain ⟨μ, ⟨hμ₁, hμ₂⟩, huniq⟩ := h2 lam₁.unop2 lam₂.unop2 (op2_eq_iff.1 hcompat)
      exact ⟨_root_.Bicategory.Opposite.op2 μ, ⟨op2_eq_iff.2 hμ₁, op2_eq_iff.2 hμ₂⟩,
        fun ν ⟨hν₁, hν₂⟩ ↦ op2_eq_iff.2 (huniq ν.unop2 ⟨op2_eq_iff.1 hν₁, op2_eq_iff.1 hν₂⟩)⟩
    · intro h2 Z u v lam₁ lam₂ hcompat
      obtain ⟨μ, ⟨hμ₁, hμ₂⟩, huniq⟩ := h2 (_root_.Bicategory.Opposite.op2 lam₁)
        (_root_.Bicategory.Opposite.op2 lam₂) (op2_eq_iff.2 hcompat)
      exact ⟨μ.unop2, ⟨op2_eq_iff.1 hμ₁, op2_eq_iff.1 hμ₂⟩,
        fun ν ⟨hν₁, hν₂⟩ ↦ op2_eq_iff.1
          (huniq (_root_.Bicategory.Opposite.op2 ν) ⟨op2_eq_iff.2 hν₁, op2_eq_iff.2 hν₂⟩)⟩

/-- `Bᵒᵖ` characterization of `IsBipullback` on `.op` morphisms. -/
@[simp, grind =]
theorem isBipullback_op_iff {C A B' P : B} (i₁ : A ⟶ P) (i₂ : B' ⟶ P)
    (f : C ⟶ A) (g : C ⟶ B') (φ : f ≫ i₁ ≅ g ≫ i₂) :
    IsBipullback i₁.op i₂.op f.op g.op φ.op2 ↔ IsBipushout f g i₁ i₂ φ :=
  (isBipushout_iff_op f g i₁ i₂ φ).symm

/-- `Bᵒᵖ` characterization of `IsBipushout` on `.op` morphisms. -/
@[simp, grind =]
theorem isBipushout_op_iff {P A B' C : B} (f : A ⟶ C) (g : B' ⟶ C)
    (p₁ : P ⟶ A) (p₂ : P ⟶ B') (φ : p₁ ≫ f ≅ p₂ ≫ g) :
    IsBipushout f.op g.op p₁.op p₂.op φ.op2 ↔ IsBipullback p₁ p₂ f g φ := by
  rw [isBipushout_def, isBipullback_def]
  refine and_congr ?_ ?_
  · constructor
    · intro h1 Z a b ψ
      obtain ⟨u, γ₁, γ₂, hψ⟩ := h1 a.op b.op ψ.op2
      exact ⟨u.unop, γ₁.unop2, γ₂.unop2, op2_eq_iff.1 hψ⟩
    · intro h1 Z a b ψ
      obtain ⟨u, γ₁, γ₂, hψ⟩ := h1 a.unop b.unop ψ.unop2
      exact ⟨u.op, γ₁.op2, γ₂.op2, op2_eq_iff.2 hψ⟩
  · constructor
    · intro h2 Z u v lam₁ lam₂ hcompat
      obtain ⟨μ, ⟨hμ₁, hμ₂⟩, huniq⟩ := h2 (_root_.Bicategory.Opposite.op2 lam₁)
        (_root_.Bicategory.Opposite.op2 lam₂) (op2_eq_iff.2 hcompat)
      exact ⟨μ.unop2, ⟨op2_eq_iff.1 hμ₁, op2_eq_iff.1 hμ₂⟩,
        fun ν ⟨hν₁, hν₂⟩ ↦ op2_eq_iff.1
          (huniq (_root_.Bicategory.Opposite.op2 ν) ⟨op2_eq_iff.2 hν₁, op2_eq_iff.2 hν₂⟩)⟩
    · intro h2 Z u v lam₁ lam₂ hcompat
      obtain ⟨μ, ⟨hμ₁, hμ₂⟩, huniq⟩ := h2 lam₁.unop2 lam₂.unop2 (op2_eq_iff.1 hcompat)
      exact ⟨_root_.Bicategory.Opposite.op2 μ, ⟨op2_eq_iff.2 hμ₁, op2_eq_iff.2 hμ₂⟩,
        fun ν ⟨hν₁, hν₂⟩ ↦ op2_eq_iff.2 (huniq ν.unop2 ⟨op2_eq_iff.1 hν₁, op2_eq_iff.1 hν₂⟩)⟩

end BipullbackDef

/-! ### 2. 2-Kernels vs Bipullbacks and Stability of Normal 2-Monomorphisms -/

section KernelAndNormalStability

variable {B : Type u} [Bicategory.{w, v} B] [HasStrongBizero B]

/-- In a bicategory with a strong bizero object, a 1-morphism `k : K ⟶ A` with a 2-isomorphism
`φ : k ≫ f ≅ toBizero K ≫ fromBizero C` is a 2-kernel of `f : A ⟶ C` if and only if
`(k, toBizero K, φ)` is a bipullback of `f` along `fromBizero C`. -/
theorem isTwoKernel_iff_isBipullback {K A C : B} (k : K ⟶ A) (f : A ⟶ C)
    (φ : k ≫ f ≅ toBizero K ≫ fromBizero C) :
    IsTwoKernel k f ↔ IsBipullback k (toBizero K) f (fromBizero C) φ := by
  have hZ : IsBizero (bizeroObj B) := isBizero_bizeroObj B
  have hnull : ∀ {X : B} (t : X ⟶ bizeroObj B), IsEssNull (t ≫ fromBizero C) :=
    fun t ↦ IsEssNull.of_factorsThrough hZ ⟨t, fromBizero C, rfl⟩
  rw [isTwoKernel_iff, isBipullback_def]
  constructor
  · rintro ⟨_, hk1, hk2⟩
    refine ⟨fun Z a b ψ ↦ ?_, fun Z u v lam₁ lam₂ _ ↦ ?_⟩
    · have haf : IsEssNull (a ≫ f) := (hnull b).of_iso ψ.symm
      obtain ⟨u, ⟨γ₁⟩⟩ := hk1 a haf
      let γ₂ : b ≅ u ≫ toBizero K := hZ.isoTo b (u ≫ toBizero K)
      exact ⟨u, γ₁, γ₂, hom_eq_of_isEssNull haf (hnull b) _ _⟩
    · obtain ⟨μ, hμ, huniq⟩ := hk2 lam₁
      refine ⟨μ, ⟨hμ, ?_⟩, fun ν hν ↦ huniq ν hν.1⟩
      exact ((hZ.unique_hom_to _ _).some.uniq _).trans ((hZ.unique_hom_to _ _).some.uniq _).symm
  · rintro ⟨hp1, hp2⟩
    refine ⟨(hnull (toBizero K)).of_iso φ.symm, fun Z z hz ↦ ?_, fun Z u v lam₁ ↦ ?_⟩
    · have hb : IsEssNull (toBizero Z ≫ fromBizero C) := hnull (toBizero Z)
      let ψ : z ≫ f ≅ toBizero Z ≫ fromBizero C := hz.isoNull ≪≫ hb.isoNull.symm
      obtain ⟨u, γ₁, -, -⟩ := hp1 z (toBizero Z) ψ
      exact ⟨u, ⟨γ₁⟩⟩
    · let lam₂ : u ≫ toBizero K ⟶ v ≫ toBizero K :=
        (hZ.unique_hom_to (u ≫ toBizero K) (v ≫ toBizero K)).some.default
      have hsrc : IsEssNull ((u ≫ k) ≫ f) :=
        ((hnull (toBizero K)).of_iso φ.symm).comp_left u |>.of_iso (α_ u k f).symm
      have htgt : IsEssNull ((v ≫ toBizero K) ≫ fromBizero C) := hnull (v ≫ toBizero K)
      have hcompat :
          (α_ u k f).hom ≫ (u ◁ φ.hom) ≫ (α_ u (toBizero K) (fromBizero C)).inv ≫
            (lam₂ ▷ fromBizero C) =
          (lam₁ ▷ f) ≫ (α_ v k f).hom ≫ (v ◁ φ.hom) ≫
            (α_ v (toBizero K) (fromBizero C)).inv :=
        hom_eq_of_isEssNull hsrc htgt _ _
      obtain ⟨μ, ⟨hμ₁, -⟩, huniq⟩ := hp2 lam₁ lam₂ hcompat
      refine ⟨μ, hμ₁, fun ν hν₁ ↦ huniq ν ⟨hν₁, ?_⟩⟩
      exact ((hZ.unique_hom_to _ _).some.uniq _).trans ((hZ.unique_hom_to _ _).some.uniq _).symm

/-- Dual characterization: a 1-morphism `q : C ⟶ Q` with a 2-isomorphism
`φ : f ≫ q ≅ toBizero A ≫ fromBizero Q` is a 2-cokernel of `f : A ⟶ C` if and only if
`(q, fromBizero Q, φ)` is a bipushout of `f` along `toBizero A`. -/
theorem isTwoCokernel_iff_isBipushout {A C Q : B} (f : A ⟶ C) (q : C ⟶ Q)
    (φ : f ≫ q ≅ toBizero A ≫ fromBizero Q) :
    IsTwoCokernel f q ↔ IsBipushout f (toBizero A) q (fromBizero Q) φ := by
  have hZ : IsBizero (bizeroObj B) := isBizero_bizeroObj B
  have hnull : ∀ {X : B} (s : bizeroObj B ⟶ X), IsEssNull (toBizero A ≫ s) :=
    fun s ↦ IsEssNull.of_factorsThrough hZ ⟨toBizero A, s, rfl⟩
  rw [isTwoCokernel_iff, isBipushout_def]
  constructor
  · rintro ⟨_, hq1, hq2⟩
    refine ⟨fun Z a b ψ ↦ ?_, fun Z u v lam₁ lam₂ _ ↦ ?_⟩
    · have hfa : IsEssNull (f ≫ a) := (hnull b).of_iso ψ.symm
      obtain ⟨u, ⟨γ₁⟩⟩ := hq1 a hfa
      let γ₂ : b ≅ fromBizero Q ≫ u := hZ.isoFrom b (fromBizero Q ≫ u)
      exact ⟨u, γ₁, γ₂, hom_eq_of_isEssNull hfa (hnull b) _ _⟩
    · obtain ⟨μ, hμ, huniq⟩ := hq2 lam₁
      refine ⟨μ, ⟨hμ, ?_⟩, fun ν hν ↦ huniq ν hν.1⟩
      exact ((hZ.unique_hom_from _ _).some.uniq _).trans ((hZ.unique_hom_from _ _).some.uniq _).symm
  · rintro ⟨hp1, hp2⟩
    refine ⟨(hnull (fromBizero Q)).of_iso φ.symm, fun Z z hz ↦ ?_, fun Z u v lam₁ ↦ ?_⟩
    · have hb : IsEssNull (toBizero A ≫ fromBizero Z) := hnull (fromBizero Z)
      let ψ : f ≫ z ≅ toBizero A ≫ fromBizero Z := hz.isoNull ≪≫ hb.isoNull.symm
      obtain ⟨u, γ₁, -, -⟩ := hp1 z (fromBizero Z) ψ
      exact ⟨u, ⟨γ₁⟩⟩
    · let lam₂ : fromBizero Q ≫ u ⟶ fromBizero Q ≫ v :=
        (hZ.unique_hom_from (fromBizero Q ≫ u) (fromBizero Q ≫ v)).some.default
      have hsrc : IsEssNull (f ≫ (q ≫ u)) :=
        ((hnull (fromBizero Q)).of_iso φ.symm).comp_right u |>.of_iso (α_ f q u)
      have htgt : IsEssNull (toBizero A ≫ (fromBizero Q ≫ v)) := hnull (fromBizero Q ≫ v)
      have hcompat :
          (α_ f q u).inv ≫ (φ.hom ▷ u) ≫ (α_ (toBizero A) (fromBizero Q) u).hom ≫
            (toBizero A ◁ lam₂) =
          (f ◁ lam₁) ≫ (α_ f q v).inv ≫ (φ.hom ▷ v) ≫
            (α_ (toBizero A) (fromBizero Q) v).hom :=
        hom_eq_of_isEssNull hsrc htgt _ _
      obtain ⟨μ, ⟨hμ₁, -⟩, huniq⟩ := hp2 lam₁ lam₂ hcompat
      refine ⟨μ, hμ₁, fun ν hν₁ ↦ huniq ν ⟨hν₁, ?_⟩⟩
      exact ((hZ.unique_hom_from _ _).some.uniq _).trans ((hZ.unique_hom_from _ _).some.uniq _).symm

/-- Stability of 2-kernels under bipullback: if `(p₁ : P ⟶ A, p₂ : P ⟶ B', φ : p₁ ≫ f ≅ p₂ ≫ g)`
is a bipullback in a bicategory with a strong bizero object, `g` is a 2-kernel of `w : C ⟶ W`, and
`p₁` is a 2-monomorphism, then `p₁` is a 2-kernel of `f ≫ w`. -/
theorem IsBipullback.isTwoKernel_of_isTwoKernel {P A B' C W : B}
    {p₁ : P ⟶ A} {p₂ : P ⟶ B'} {f : A ⟶ C} {g : B' ⟶ C} {w : C ⟶ W}
    {φ : p₁ ≫ f ≅ p₂ ≫ g} (hp : IsBipullback p₁ p₂ f g φ)
    (hg : IsTwoKernel g w) (hp₁ : IsTwoMono p₁) :
    IsTwoKernel p₁ (f ≫ w) := by
  refine (isTwoKernel_iff p₁ (f ≫ w)).2 ⟨?_, fun Z z hz ↦ ?_, hp₁⟩
  · have hgw : IsEssNull ((p₂ ≫ g) ≫ w) :=
      (hg.comp_isEssNull.comp_left p₂).of_iso (α_ p₂ g w).symm
    exact hgw.of_iso (whiskerRightIso φ.symm w ≪≫ α_ p₁ f w)
  · obtain ⟨y, ⟨α⟩⟩ := hg.exists_factor (z ≫ f) (hz.of_iso (α_ z f w).symm)
    obtain ⟨u, γ₁, -, -⟩ := hp.exists_lift z y α
    exact ⟨u, ⟨γ₁⟩⟩

/-- Stability of normal 2-monomorphisms under bipullback: if `(p₁, p₂, φ)` is a bipullback of
`(f, g)` with `g` a normal 2-monomorphism and `p₁` a 2-monomorphism, then `p₁` is a normal
2-monomorphism. -/
theorem IsBipullback.isNormalTwoMono_of_isNormalTwoMono {P A B' C : B}
    {p₁ : P ⟶ A} {p₂ : P ⟶ B'} {f : A ⟶ C} {g : B' ⟶ C} {φ : p₁ ≫ f ≅ p₂ ≫ g}
    (hp : IsBipullback p₁ p₂ f g φ) (hg : IsNormalTwoMono g) (hp₁ : IsTwoMono p₁) :
    IsNormalTwoMono p₁ :=
  let ⟨W, w, hw⟩ := hg
  ⟨W, f ≫ w, hp.isTwoKernel_of_isTwoKernel hw hp₁⟩

/-- Dual stability of 2-cokernels under bipushout: if
`(f : C ⟶ A, g : C ⟶ B', i₁ : A ⟶ P, i₂ : B' ⟶ P, φ : f ≫ i₁ ≅ g ≫ i₂)` is a bipushout,
`g` is a 2-cokernel of `w : W ⟶ C`, and `i₁` is a 2-epimorphism, then `i₁` is a 2-cokernel of
`w ≫ f`. -/
theorem IsBipushout.isTwoCokernel_of_isTwoCokernel {W C A B' P : B}
    {w : W ⟶ C} {f : C ⟶ A} {g : C ⟶ B'} {i₁ : A ⟶ P} {i₂ : B' ⟶ P}
    {φ : f ≫ i₁ ≅ g ≫ i₂} (hp : IsBipushout f g i₁ i₂ φ)
    (hg : IsTwoCokernel w g) (hi₁ : IsTwoEpi i₁) :
    IsTwoCokernel (w ≫ f) i₁ :=
  (isTwoKernel_op_iff i₁ (w ≫ f)).1 <|
    ((isBipushout_iff_op f g i₁ i₂ φ).1 hp).isTwoKernel_of_isTwoKernel
      ((isTwoKernel_op_iff g w).2 hg) ((isTwoMono_op_iff i₁).2 hi₁)

/-- Dual stability of normal 2-epimorphisms under bipushout: if `(f, g, i₁, i₂, φ)` is a bipushout
with `g` a normal 2-epimorphism and `i₁` a 2-epimorphism, then `i₁` is a normal 2-epimorphism. -/
theorem IsBipushout.isNormalTwoEpi_of_isNormalTwoEpi {C A B' P : B}
    {f : C ⟶ A} {g : C ⟶ B'} {i₁ : A ⟶ P} {i₂ : B' ⟶ P} {φ : f ≫ i₁ ≅ g ≫ i₂}
    (hp : IsBipushout f g i₁ i₂ φ) (hg : IsNormalTwoEpi g) (hi₁ : IsTwoEpi i₁) :
    IsNormalTwoEpi i₁ :=
  let ⟨W, w, hw⟩ := hg
  ⟨W, w ≫ f, hp.isTwoCokernel_of_isTwoCokernel hw hi₁⟩

end KernelAndNormalStability

/-! ### 3. The Two Squares of a Morphism of Short 2-Exact Sequences -/

section TwoSquares

variable {B : Type u} [Bicategory.{w, v} B] [HasStrongBizero B]

/-- Minimal-hypothesis version of the left-square bipullback criterion: given 2-kernels
`k' : K' ⟶ A'` of `q' : A' ⟶ Q'` and `k : K ⟶ A` of `q : A ⟶ Q`, vertical 1-morphisms
`f : K' ⟶ K`, `g : A' ⟶ A`, `h : Q' ⟶ Q`, and 2-isomorphisms `φK : k' ≫ g ≅ f ≫ k` and
`φQ : q' ≫ h ≅ g ≫ q`, if `h` is a 2-monomorphism then `(k', f, g, k, φK)` is a bipullback.
Notice that neither `IsTwoCokernel k' q'` nor `IsTwoCokernel k q` is needed. -/
theorem isBipullback_left_of_isTwoKernel_of_isTwoMono {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    {f : K' ⟶ K} {g : A' ⟶ A} {h : Q' ⟶ Q}
    (φK : k' ≫ g ≅ f ≫ k) (φQ : q' ≫ h ≅ g ≫ q)
    (hk' : IsTwoKernel k' q') (hk : IsTwoKernel k q) (hh : IsTwoMono h) :
    IsBipullback k' f g k φK := by
  rw [isBipullback_def]
  constructor
  · intro Z b a ψ
    have hbgq : IsEssNull ((b ≫ g) ≫ q) :=
      (hk.comp_isEssNull.comp_left a).of_iso ((α_ a k q).symm ≪≫ whiskerRightIso ψ.symm q)
    have hbq'h : IsEssNull ((b ≫ q') ≫ h) :=
      hbgq.of_iso (α_ b g q ≪≫ whiskerLeftIso b φQ.symm ≪≫ (α_ b q' h).symm)
    have hbq' : IsEssNull (b ≫ q') := hh.reflectsNull (b ≫ q') hbq'h
    obtain ⟨u, ⟨γ₁⟩⟩ := hk'.exists_factor b hbq'
    let hufk : (u ≫ f) ≫ k ≅ a ≫ k :=
      α_ u f k ≪≫ whiskerLeftIso u φK.symm ≪≫ (α_ u k' g).symm ≪≫ whiskerRightIso γ₁.symm g ≪≫ ψ
    let γ₂ : a ≅ u ≫ f := (hk.isTwoMono.isoOfCompIso hufk).symm
    refine ⟨u, γ₁, γ₂, ?_⟩
    have hγ₂inv : γ₂.inv ▷ k = hufk.hom :=
      hk.isTwoMono.isoOfCompIso_hom_whiskerRight hufk
    rw [hγ₂inv]
    dsimp only [hufk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    simp
  · intro Z u v lam₁ lam₂ hcompat
    obtain ⟨μ, hμ₁, huniq⟩ := hk'.isTwoMono lam₁
    refine ⟨μ, ⟨hμ₁, ?_⟩, fun ν hν ↦ huniq ν hν.1⟩
    refine hk.isTwoMono.isFaithful1Cell ?_
    have hexch : (α_ u k' g).hom ≫ (u ◁ φK.hom) ≫ (α_ u f k).inv ≫ ((μ ▷ f) ▷ k) =
        ((μ ▷ k') ▷ g) ≫ (α_ v k' g).hom ≫ (v ◁ φK.hom) ≫ (α_ v f k).inv := by
      calc
        (α_ u k' g).hom ≫ (u ◁ φK.hom) ≫ (α_ u f k).inv ≫ ((μ ▷ f) ▷ k)
          = (α_ u k' g).hom ≫ ((u ◁ φK.hom) ≫ (μ ▷ (f ≫ k))) ≫ (α_ v f k).inv := by
              rw [whiskerRight_comp]; simp [Category.assoc]
        _ = (α_ u k' g).hom ≫ ((μ ▷ (k' ≫ g)) ≫ (v ◁ φK.hom)) ≫ (α_ v f k).inv := by
              rw [whisker_exchange]
        _ = ((μ ▷ k') ▷ g) ≫ (α_ v k' g).hom ≫ (v ◁ φK.hom) ≫ (α_ v f k).inv := by
              rw [whiskerRight_comp]; simp [Category.assoc]
    rw [hμ₁] at hexch
    have heq : (α_ u k' g).hom ≫ (u ◁ φK.hom) ≫ (α_ u f k).inv ≫ ((μ ▷ f) ▷ k) =
        (α_ u k' g).hom ≫ (u ◁ φK.hom) ≫ (α_ u f k).inv ≫ (lam₂ ▷ k) :=
      hexch.trans hcompat.symm
    exact (cancel_epi (α_ u f k).inv).1 ((cancel_epi (u ◁ φK.hom)).1
      ((cancel_epi (α_ u k' g).hom).1 heq))

/-- In a morphism `m` of short 2-exact sequences, if `m.h` is a 2-monomorphism then the left
square `(k', m.f, m.g, k, m.φK)` is a bipullback. -/
theorem ShortTwoExactMorphism.isBipullback_left_of_isTwoMono {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    (m : ShortTwoExactMorphism k' q' k q)
    (h' : IsShortTwoExact k' q') (h : IsShortTwoExact k q) (hh : IsTwoMono m.h) :
    IsBipullback k' m.f m.g k m.φK :=
  isBipullback_left_of_isTwoKernel_of_isTwoMono m.φK m.φQ h'.1 h.1 hh

/-- Dual minimal-hypothesis right-square bipushout criterion: given 2-cokernels `q'` of `k'` and
`q` of `k`, if the left vertical `f` is a 2-epimorphism then the right square `(q', g, h, q, φQ)`
is a bipushout. -/
theorem isBipushout_right_of_isTwoCokernel_of_isTwoEpi {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    {f : K' ⟶ K} {g : A' ⟶ A} {h : Q' ⟶ Q}
    (φK : k' ≫ g ≅ f ≫ k) (φQ : q' ≫ h ≅ g ≫ q)
    (hq' : IsTwoCokernel k' q') (hq : IsTwoCokernel k q) (hf : IsTwoEpi f) :
    IsBipushout q' g h q φQ := by
  rw [isBipushout_iff_op]
  have hbp := (isBipullback_left_of_isTwoKernel_of_isTwoMono φQ.symm.op2 φK.symm.op2
    ((isTwoKernel_op_iff q k).2 hq) ((isTwoKernel_op_iff q' k').2 hq')
    ((isTwoMono_op_iff f).2 hf)).symm
  exact hbp

/-- In a morphism `m` of short 2-exact sequences, if `m.f` is a 2-epimorphism then the right
square `(q', m.g, m.h, q, m.φQ)` is a bipushout. -/
theorem ShortTwoExactMorphism.isBipushout_right_of_isTwoEpi {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    (m : ShortTwoExactMorphism k' q' k q)
    (h' : IsShortTwoExact k' q') (h : IsShortTwoExact k q) (hf : IsTwoEpi m.f) :
    IsBipushout q' m.g m.h q m.φQ :=
  isBipushout_right_of_isTwoCokernel_of_isTwoEpi m.φK m.φQ h'.2 h.2 hf

/-- Minimal-hypothesis version of the right-square bipullback theorem: given 2-kernels
`k' : K' ⟶ A'` of `q' : A' ⟶ Q'` and `k : K ⟶ A` of `q : A ⟶ Q` with vertical 1-morphisms
`f : K' ⟶ K`, `g : A' ⟶ A`, `h : Q' ⟶ Q` and 2-isomorphisms `φK : k' ≫ g ≅ f ≫ k` and
`φQ : q' ≫ h ≅ g ≫ q`, if the right square `(q', g, h, q, φQ)` is a bipullback, then `f` is an
internal equivalence. -/
theorem isEquivalence_left_of_isBipullback_right {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    {f : K' ⟶ K} {g : A' ⟶ A} {h : Q' ⟶ Q}
    (φK : k' ≫ g ≅ f ≫ k) (φQ : q' ≫ h ≅ g ≫ q)
    (hk' : IsTwoKernel k' q') (hk : IsTwoKernel k q)
    (hbp : IsBipullback q' g h q φQ) :
    IsEquivalence f := by
  have hnull_h : IsEssNull (nullHom K Q' ≫ h) := (isEssNull_nullHom K Q').comp_right h
  let ψ : nullHom K Q' ≫ h ≅ k ≫ q := hnull_h.isoNull ≪≫ hk.comp_isEssNull.isoNull.symm
  obtain ⟨s, γ₁, γ₂, -⟩ := hbp.exists_lift (nullHom K Q') k ψ
  have hsq' : IsEssNull (s ≫ q') := (isEssNull_nullHom K Q').of_iso γ₁
  obtain ⟨t, ⟨α⟩⟩ := hk'.exists_factor s hsq'
  rw [isEquivalence_iff_isBiInvertible, isBiInvertible_iff,
    hasLeftQuasiInverse_iff, hasRightQuasiInverse_iff]
  refine ⟨⟨t, ⟨?_⟩⟩, ⟨t, ⟨?_⟩⟩⟩
  · have htfk : (t ≫ f) ≫ k ≅ 𝟙 K ≫ k :=
      α_ t f k ≪≫ whiskerLeftIso t φK.symm ≪≫ (α_ t k' g).symm ≪≫
        whiskerRightIso α.symm g ≪≫ γ₂.symm ≪≫ (λ_ k).symm
    exact hk.isTwoMono.isoOfCompIso htfk
  · let lam₁ : (f ≫ s) ≫ q' ≅ (𝟙 K' ≫ k') ≫ q' :=
      ((hsq'.comp_left f).of_iso (α_ f s q').symm).isoNull ≪≫
        (hk'.comp_isEssNull.of_iso (whiskerRightIso (λ_ k').symm q')).isoNull.symm
    let lam₂ : (f ≫ s) ≫ g ≅ (𝟙 K' ≫ k') ≫ g :=
      α_ f s g ≪≫ whiskerLeftIso f γ₂.symm ≪≫ φK.symm ≪≫ whiskerRightIso (λ_ k').symm g
    have hcod : IsEssNull (((𝟙 K' ≫ k') ≫ g) ≫ q) :=
      ((hk.comp_isEssNull.comp_left f).of_iso
        ((α_ f k q).symm ≪≫ whiskerRightIso φK.symm q)).of_iso
        (whiskerRightIso (whiskerRightIso (λ_ k').symm g) q)
    have hdom : IsEssNull (((f ≫ s) ≫ q') ≫ h) :=
      (((hsq'.comp_left f).of_iso (α_ f s q').symm).comp_right h)
    have hcompat :
        (α_ (f ≫ s) q' h).hom ≫ ((f ≫ s) ◁ φQ.hom) ≫ (α_ (f ≫ s) g q).inv ≫ (lam₂.hom ▷ q) =
          (lam₁.hom ▷ h) ≫ (α_ (𝟙 K' ≫ k') q' h).hom ≫ ((𝟙 K' ≫ k') ◁ φQ.hom) ≫
            (α_ (𝟙 K' ≫ k') g q).inv :=
      hom_eq_of_isEssNull hdom hcod _ _
    let σ : f ≫ s ≅ 𝟙 K' ≫ k' := hbp.isoOfCompIso lam₁ lam₂ hcompat
    have hftk' : (f ≫ t) ≫ k' ≅ 𝟙 K' ≫ k' :=
      α_ f t k' ≪≫ whiskerLeftIso f α.symm ≪≫ σ
    exact hk'.isTwoMono.isoOfCompIso hftk'

/-- If the right square `(q', m.g, m.h, q, m.φQ)` of a morphism `m` of short 2-exact sequences is
a bipullback, then the left vertical `m.f` is an internal equivalence. -/
theorem ShortTwoExactMorphism.isEquivalence_left_of_isBipullback_right {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    (m : ShortTwoExactMorphism k' q' k q)
    (h' : IsShortTwoExact k' q') (h : IsShortTwoExact k q)
    (hbp : IsBipullback q' m.g m.h q m.φQ) :
    IsEquivalence m.f :=
  Papers.arxiv_2609_06428.isEquivalence_left_of_isBipullback_right m.φK m.φQ h'.1 h.1 hbp

/-- Minimal-hypothesis dual of `isEquivalence_left_of_isBipullback_right`: given 2-cokernels
`q' : A' ⟶ Q'` of `k' : K' ⟶ A'` and `q : A ⟶ Q` of `k : K ⟶ A` with vertical 1-morphisms
`f : K' ⟶ K`, `g : A' ⟶ A`, `h : Q' ⟶ Q` and 2-isomorphisms `φK : k' ≫ g ≅ f ≫ k` and
`φQ : q' ≫ h ≅ g ≫ q`, if the left square `(k', f, g, k, φK)` is a bipushout, then `h` is an
internal equivalence. -/
theorem isEquivalence_right_of_isBipushout_left {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    {f : K' ⟶ K} {g : A' ⟶ A} {h : Q' ⟶ Q}
    (φK : k' ≫ g ≅ f ≫ k) (φQ : q' ≫ h ≅ g ≫ q)
    (hq' : IsTwoCokernel k' q') (hq : IsTwoCokernel k q)
    (hbp : IsBipushout k' f g k φK) :
    IsEquivalence h := by
  rw [← isEquivalence_op_iff h]
  have hbpop : IsBipullback k.op g.op f.op k'.op φK.symm.op2 :=
    ((isBipushout_iff_op k' f g k φK).1 hbp).symm
  exact isEquivalence_left_of_isBipullback_right φQ.symm.op2 φK.symm.op2
    ((isTwoKernel_op_iff q k).2 hq) ((isTwoKernel_op_iff q' k').2 hq') hbpop

/-- If the left square `(k', m.f, m.g, k, m.φK)` of a morphism `m` of short 2-exact sequences is a
bipushout, then the right vertical `m.h` is an internal equivalence. -/
theorem ShortTwoExactMorphism.isEquivalence_right_of_isBipushout_left {K' A' Q' K A Q : B}
    {k' : K' ⟶ A'} {q' : A' ⟶ Q'} {k : K ⟶ A} {q : A ⟶ Q}
    (m : ShortTwoExactMorphism k' q' k q)
    (h' : IsShortTwoExact k' q') (h : IsShortTwoExact k q)
    (hbp : IsBipushout k' m.f m.g k m.φK) :
    IsEquivalence m.h :=
  Papers.arxiv_2609_06428.isEquivalence_right_of_isBipushout_left m.φK m.φQ h'.2 h.2 hbp

end TwoSquares

end Papers.arxiv_2609_06428
