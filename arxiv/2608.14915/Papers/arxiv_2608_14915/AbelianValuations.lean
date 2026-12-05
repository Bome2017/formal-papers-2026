module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Valuations and Distances on Abelian Categories

This module formalizes Section 2 of Agerberg–Chachólski–Kapatsori
(`arXiv:2608.14915v1`), developing valuations on abelian categories, zig-zag pseudometrics,
symmetrization, regularity properties of valuations, zig-zag reduction to cospans and spans,
valuations on finite discrete and arrow functor categories, and 1-Lipschitzness of direct sums and
cokernels.

## Main declarations

- `Papers.arxiv_2608_14915.Zigzag`, `Papers.arxiv_2608_14915.AltZigzag`,
  `Papers.arxiv_2608_14915.distFun`, `Papers.arxiv_2608_14915.symmetrizeFun`: general and
  alternating zig-zags in an abelian category, the induced extended pseudometric `distFun`, and
  symmetrization on zero morphisms preserving `distFun`.
- `Papers.arxiv_2608_14915.Valuation`, `Papers.arxiv_2608_14915.Valuation.dist`: valuations on
  an abelian category `M` and their induced extended pseudometric (`dist_comm`,
  `dist_eq_zero_of_iso`, `dist_triangle`).
- `Papers.arxiv_2608_14915.Valuation.IsPushoutNonExpansive`,
  `Papers.arxiv_2608_14915.Valuation.IsPullbackNonExpansive`,
  `Papers.arxiv_2608_14915.Valuation.IsCompSubadditive`,
  `Papers.arxiv_2608_14915.Valuation.IsMonotone`: regularity properties of valuations.
- `Papers.arxiv_2608_14915.Valuation.dist_zero_right`: distance to the zero object equals
  `ω (0 : X ⟶ 0)` under composition sub-additivity.
- `Papers.arxiv_2608_14915.Valuation.map_biprod_le`,
  `Papers.arxiv_2608_14915.Valuation.map_cokernel_le`: bounds on direct sums and cokernel maps
  for pushout non-expansive, composition sub-additive valuations.
- `Papers.arxiv_2608_14915.Valuation.dist_eq_sInf_cospan`,
  `Papers.arxiv_2608_14915.Valuation.dist_eq_sInf_epi_cospan`,
  `Papers.arxiv_2608_14915.Valuation.dist_eq_sInf_span`,
  `Papers.arxiv_2608_14915.Valuation.dist_eq_sInf_mono_span`: the 4-part zig-zag reduction
  theorem.
- `Papers.arxiv_2608_14915.Valuation.pi`, `Papers.arxiv_2608_14915.Valuation.dist_pi`,
  `Papers.arxiv_2608_14915.Valuation.arrow`: induced valuations on `Discrete α ⥤ M` and
  `Fin 2 ⥤ M`, property preservation, and the Manhattan distance formula.
- `Papers.arxiv_2608_14915.directSumFunctor`, `Papers.arxiv_2608_14915.arrowCokernelFunctor`,
  `Papers.arxiv_2608_14915.Valuation.dist_directSumFunctor_le`,
  `Papers.arxiv_2608_14915.Valuation.dist_arrowCokernelFunctor_le`: 1-Lipschitzness of direct sums
  and cokernels.

## Source correspondence

* Source file: `arxiv.tex` (`arXiv:2608.14915v1`):
  - `\label{adgsdfh}`: `Zigzag`, `AltZigzag`, `distFun`, `distFun_comm`,
    `distFun_eq_zero_of_iso`, `distFun_triangle`, `distFun_eq_altDistFun`, `symmetrizeFun`,
    `symmetrizeFun_zero_symm`, `distFun_symmetrizeFun`, `Valuation`, `Valuation.dist`.
  - `\label{asgdhjfdh}`: `Valuation.IsPushoutNonExpansive`, `Valuation.IsPullbackNonExpansive`,
    `Valuation.IsCompSubadditive`, `Valuation.IsMonotone`.
  - Unlabeled Proposition (lines 532–547): `Valuation.dist_zero_right`.
  - `\label{sdgdsfhjf}`: `Valuation.map_biprod_le`, `Valuation.map_cokernel_le`.
  - `\label{fgbfgbdfgbnn}`: `Valuation.dist_eq_sInf_cospan`,
    `Valuation.dist_eq_sInf_epi_cospan`, `Valuation.dist_eq_sInf_span`,
    `Valuation.dist_eq_sInf_mono_span`.
  - `\label{afssdfhdghk}`: `Valuation.pi`, `Valuation.isPushoutNonExpansive_pi`,
    `Valuation.isPullbackNonExpansive_pi`, `Valuation.isCompSubadditive_pi`,
    `Valuation.isMonotone_pi`, `Valuation.dist_pi`.
  - `\label{iphfinpxla}`: `Valuation.arrow`, `Valuation.isPushoutNonExpansive_arrow`,
    `Valuation.isPullbackNonExpansive_arrow`, `Valuation.isCompSubadditive_arrow`,
    `Valuation.isMonotone_arrow`.
  - `\label{tyjrytujt}`: `directSumFunctor`, `arrowCokernelFunctor`,
    `Valuation.dist_directSumFunctor_le`, `Valuation.dist_arrowCokernelFunctor_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace Papers.arxiv_2608_14915

open CategoryTheory Limits ZeroObject

universe w v u v' u'

section Zigzag

variable {M : Type u} [Category.{v} M]

/-- A finite zig-zag path of forward and backward morphisms connecting `X` and `Y` in `M`. -/
inductive Zigzag : M → M → Type (max u v) where
  | nil (X : M) : Zigzag X X
  | fwd {X Y Z : M} (f : X ⟶ Y) (rest : Zigzag Y Z) : Zigzag X Z
  | bwd {X Y Z : M} (f : Y ⟶ X) (rest : Zigzag Y Z) : Zigzag X Z

/-- An alternating zig-zag of cospans `X = W₀ → W₁ ← W₂ → ... ← W_l = Y` matching `\label{adgsdfh}`.
-/
inductive AltZigzag : M → M → Type (max u v) where
  | nil (X : M) : AltZigzag X X
  | cospan {X W Y Z : M} (f : X ⟶ W) (g : Y ⟶ W) (rest : AltZigzag Y Z) : AltZigzag X Z

namespace Zigzag

/-- Concatenation of two zig-zags. -/
def trans : ∀ {X Y Z : M}, Zigzag X Y → Zigzag Y Z → Zigzag X Z
  | _, _, _, .nil _, z₂ => z₂
  | _, _, _, .fwd f rest, z₂ => .fwd f (trans rest z₂)
  | _, _, _, .bwd f rest, z₂ => .bwd f (trans rest z₂)

/-- Appends a forward arrow to the right end of a zig-zag. -/
def snocFwd {X Y Z : M} (z : Zigzag X Y) (f : Y ⟶ Z) : Zigzag X Z :=
  z.trans (.fwd f (.nil Z))

/-- Appends a backward arrow to the right end of a zig-zag. -/
def snocBwd {X Y Z : M} (z : Zigzag X Y) (f : Z ⟶ Y) : Zigzag X Z :=
  z.trans (.bwd f (.nil Z))

/-- Reverses a zig-zag from `X` to `Y` into one from `Y` to `X`. -/
def symm : ∀ {X Y : M}, Zigzag X Y → Zigzag Y X
  | _, _, .nil X => .nil X
  | _, _, .fwd f rest => rest.symm.snocBwd f
  | _, _, .bwd f rest => rest.symm.snocFwd f

/-- Maps a zig-zag along a functor `F : M ⥤ N`. -/
def map {N : Type u'} [Category.{v'} N] (F : M ⥤ N) :
    ∀ {X Y : M}, Zigzag X Y → Zigzag (F.obj X) (F.obj Y)
  | _, _, .nil X => .nil (F.obj X)
  | _, _, .fwd f rest => .fwd (F.map f) (map F rest)
  | _, _, .bwd f rest => .bwd (F.map f) (map F rest)

/-- Converts a zig-zag in `M` to its opposite zig-zag in `Mᵒᵖ`. -/
def toOp : ∀ {X Y : M}, Zigzag X Y → Zigzag (Opposite.op X) (Opposite.op Y)
  | _, _, .nil X => .nil (Opposite.op X)
  | _, _, .fwd f rest => .bwd f.op (toOp rest)
  | _, _, .bwd f rest => .fwd f.op (toOp rest)

/-- Converts a zig-zag in `Mᵒᵖ` back to `M`. -/
def ofOp : ∀ {X Y : Mᵒᵖ}, Zigzag X Y → Zigzag X.unop Y.unop
  | _, _, .nil X => .nil X.unop
  | _, _, .fwd f rest => .bwd f.unop (ofOp rest)
  | _, _, .bwd f rest => .fwd f.unop (ofOp rest)

/-- Total `ω`-cost of a zig-zag. -/
def cost (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) : ∀ {X Y : M}, Zigzag X Y → ℝ≥0∞
  | _, _, .nil _ => 0
  | _, _, .fwd f rest => ω f + cost ω rest
  | _, _, .bwd f rest => ω f + cost ω rest

@[simp]
lemma cost_nil (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) (X : M) :
    cost ω (.nil X) = 0 := rfl

@[simp]
lemma cost_fwd (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) {X Y Z : M} (f : X ⟶ Y) (z : Zigzag Y Z) :
    cost ω (.fwd f z) = ω f + cost ω z := rfl

@[simp]
lemma cost_bwd (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) {X Y Z : M} (f : Y ⟶ X) (z : Zigzag Y Z) :
    cost ω (.bwd f z) = ω f + cost ω z := rfl

lemma cost_trans (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) :
    ∀ {X Y Z : M} (z₁ : Zigzag X Y) (z₂ : Zigzag Y Z),
      cost ω (z₁.trans z₂) = cost ω z₁ + cost ω z₂
  | _, _, _, .nil _, _ => (zero_add _).symm
  | _, _, _, .fwd f rest, z₂ => by simp [trans, cost_trans ω rest z₂, add_assoc]
  | _, _, _, .bwd f rest, z₂ => by simp [trans, cost_trans ω rest z₂, add_assoc]

lemma cost_snocFwd (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) {X Y Z : M}
    (z : Zigzag X Y) (f : Y ⟶ Z) :
    cost ω (z.snocFwd f) = cost ω z + ω f := by
  simp [snocFwd, cost_trans]

lemma cost_snocBwd (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) {X Y Z : M}
    (z : Zigzag X Y) (f : Z ⟶ Y) :
    cost ω (z.snocBwd f) = cost ω z + ω f := by
  simp [snocBwd, cost_trans]

lemma cost_symm (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) :
    ∀ {X Y : M} (z : Zigzag X Y), cost ω z.symm = cost ω z
  | _, _, .nil _ => rfl
  | _, _, .fwd f rest => by simp [symm, cost_snocBwd, cost_symm ω rest, add_comm]
  | _, _, .bwd f rest => by simp [symm, cost_snocFwd, cost_symm ω rest, add_comm]

lemma cost_map_le {N : Type u'} [Category.{v'} N] (F : M ⥤ N)
    (ωM : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) (ωN : ∀ {A B : N}, (A ⟶ B) → ℝ≥0∞)
    (hF : ∀ {A B : M} (f : A ⟶ B), ωN (F.map f) ≤ ωM f) :
    ∀ {X Y : M} (z : Zigzag X Y), cost ωN (z.map F) ≤ cost ωM z
  | _, _, .nil _ => le_rfl
  | _, _, .fwd f rest => add_le_add (hF f) (cost_map_le F ωM ωN hF rest)
  | _, _, .bwd f rest => add_le_add (hF f) (cost_map_le F ωM ωN hF rest)

lemma cost_map_eq {N : Type u'} [Category.{v'} N] (F : M ⥤ N)
    (ωN : ∀ {A B : N}, (A ⟶ B) → ℝ≥0∞) :
    ∀ {X Y : M} (z : Zigzag X Y),
      cost ωN (z.map F) = cost (fun f ↦ ωN (F.map f)) z
  | _, _, .nil _ => rfl
  | _, _, .fwd f rest => by simp [map, cost_map_eq F ωN rest]
  | _, _, .bwd f rest => by simp [map, cost_map_eq F ωN rest]

lemma cost_toOp (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) :
    ∀ {X Y : M} (z : Zigzag X Y),
      cost (fun {A B : Mᵒᵖ} (f : A ⟶ B) ↦ ω f.unop) z.toOp = cost ω z
  | _, _, .nil _ => rfl
  | _, _, .fwd f rest => by simp [toOp, cost_toOp ω rest]
  | _, _, .bwd f rest => by simp [toOp, cost_toOp ω rest]

lemma cost_ofOp (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) :
    ∀ {X Y : Mᵒᵖ} (z : Zigzag X Y),
      cost ω z.ofOp = cost (fun {A B : Mᵒᵖ} (f : A ⟶ B) ↦ ω f.unop) z
  | _, _, .nil _ => rfl
  | _, _, .fwd f rest => by simp [ofOp, cost_ofOp ω rest]
  | _, _, .bwd f rest => by simp [ofOp, cost_ofOp ω rest]

end Zigzag

namespace AltZigzag

/-- Embeds an alternating cospan zig-zag into `Zigzag`. -/
def toZigzag : ∀ {X Y : M}, AltZigzag X Y → Zigzag X Y
  | _, _, .nil X => .nil X
  | _, _, .cospan f g rest => .fwd f (.bwd g (toZigzag rest))

/-- Total `ω`-cost of an alternating cospan zig-zag. -/
def cost (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) : ∀ {X Y : M}, AltZigzag X Y → ℝ≥0∞
  | _, _, .nil _ => 0
  | _, _, .cospan f g rest => ω f + ω g + cost ω rest

lemma cost_toZigzag (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) :
    ∀ {X Y : M} (z : AltZigzag X Y), z.toZigzag.cost ω = z.cost ω
  | _, _, .nil _ => rfl
  | _, _, .cospan f g rest => by
    simp [toZigzag, cost, cost_toZigzag ω rest, add_assoc]

end AltZigzag

/-- Pads an arbitrary zig-zag with identity arrows to produce an alternating cospan zig-zag. -/
def Zigzag.toAltZigzag : ∀ {X Y : M}, Zigzag X Y → AltZigzag X Y
  | _, _, .nil X => .nil X
  | _, _, .fwd (Y := Y) f rest => .cospan f (𝟙 Y) (toAltZigzag rest)
  | _, _, .bwd (X := X) f rest => .cospan (𝟙 X) f (toAltZigzag rest)

lemma Zigzag.cost_toAltZigzag (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞)
    (hid : ∀ X : M, ω (𝟙 X) = 0) :
    ∀ {X Y : M} (z : Zigzag X Y), z.toAltZigzag.cost ω = z.cost ω
  | _, _, .nil _ => rfl
  | _, _, .fwd f rest => by
    simp [toAltZigzag, AltZigzag.cost, hid _, Zigzag.cost_toAltZigzag ω hid rest]
  | _, _, .bwd f rest => by
    simp [toAltZigzag, AltZigzag.cost, hid _, Zigzag.cost_toAltZigzag ω hid rest]

/-- The extended pseudometric `d_ω(X, Y)` induced by a morphism weight `ω`. -/
def distFun (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) (X Y : M) : ℝ≥0∞ :=
  ⨅ z : Zigzag X Y, z.cost ω

lemma distFun_def (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) (X Y : M) :
    distFun ω X Y = sInf { c : ℝ≥0∞ | ∃ z : Zigzag X Y, z.cost ω = c } := by
  simp [distFun, iInf, Set.range]

lemma distFun_le_cost (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) {X Y : M} (z : Zigzag X Y) :
    distFun ω X Y ≤ z.cost ω :=
  iInf_le _ z

lemma distFun_eq_altDistFun (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞)
    (hid : ∀ X : M, ω (𝟙 X) = 0) (X Y : M) :
    distFun ω X Y = sInf { c : ℝ≥0∞ | ∃ z : AltZigzag X Y, z.cost ω = c } := by
  rw [distFun_def]
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨z, rfl⟩
    exact sInf_le ⟨z.toZigzag, z.cost_toZigzag ω⟩
  · refine le_sInf ?_
    rintro _ ⟨z, rfl⟩
    exact sInf_le ⟨z.toAltZigzag, z.cost_toAltZigzag ω hid⟩

/-- Symmetry of `distFun`: `distFun ω X Y = distFun ω Y X`. -/
theorem distFun_comm (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) (X Y : M) :
    distFun ω X Y = distFun ω Y X := by
  apply le_antisymm
  · refine le_iInf fun z ↦ ?_
    calc
      distFun ω X Y ≤ z.symm.cost ω := distFun_le_cost ω z.symm
      _ = z.cost ω := z.cost_symm ω
  · refine le_iInf fun z ↦ ?_
    calc
      distFun ω Y X ≤ z.symm.cost ω := distFun_le_cost ω z.symm
      _ = z.cost ω := z.cost_symm ω

/-- Reflexivity of `distFun`: `distFun ω X X = 0`. -/
@[simp]
theorem distFun_self (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) (X : M) :
    distFun ω X X = 0 :=
  le_antisymm (distFun_le_cost ω (.nil X)) zero_le

/-- Isomorphic objects have `distFun` equal to `0`. -/
theorem distFun_eq_zero_of_iso (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞)
    (hiso : ∀ {A B : M} (f : A ⟶ B), IsIso f → ω f = 0) {X Y : M} (e : X ≅ Y) :
    distFun ω X Y = 0 := by
  refine le_antisymm ?_ zero_le
  calc
    distFun ω X Y ≤ (Zigzag.fwd e.hom (.nil Y)).cost ω := distFun_le_cost ω _
    _ = 0 := by simp [hiso e.hom inferInstance]

/-- Triangle inequality for `distFun`. -/
theorem distFun_triangle (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) (X Y Z : M) :
    distFun ω X Z ≤ distFun ω X Y + distFun ω Y Z := by
  refine ENNReal.le_iInf_add_iInf fun z₁ z₂ ↦ ?_
  calc
    distFun ω X Z ≤ (z₁.trans z₂).cost ω := distFun_le_cost ω _
    _ = z₁.cost ω + z₂.cost ω := z₁.cost_trans ω z₂

section Symmetrize

variable [HasZeroMorphisms M]

/-- Symmetrization `ω'` of a morphism weight `ω` on zero morphisms. -/
def symmetrizeFun (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) {X Y : M} (f : X ⟶ Y) : ℝ≥0∞ := by
  classical
  exact if f = 0 then min (ω (0 : X ⟶ Y)) (ω (0 : Y ⟶ X)) else ω f

lemma symmetrizeFun_zero (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) (X Y : M) :
    symmetrizeFun ω (0 : X ⟶ Y) = min (ω (0 : X ⟶ Y)) (ω (0 : Y ⟶ X)) := by
  classical
  simp [symmetrizeFun]

lemma symmetrizeFun_of_ne_zero (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) {X Y : M} {f : X ⟶ Y}
    (hf : f ≠ 0) :
    symmetrizeFun ω f = ω f := by
  classical
  simp [symmetrizeFun, hf]

/-- Zero-morphism symmetry of `symmetrizeFun ω`. -/
theorem symmetrizeFun_zero_symm (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) (X Y : M) :
    symmetrizeFun ω (0 : X ⟶ Y) = symmetrizeFun ω (0 : Y ⟶ X) := by
  simp only [symmetrizeFun_zero, min_comm]

/-- `symmetrizeFun ω` vanishes on isomorphisms whenever `ω` does. -/
theorem symmetrizeFun_map_iso (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞)
    (hiso : ∀ {A B : M} (g : A ⟶ B), IsIso g → ω g = 0) {X Y : M} (f : X ⟶ Y) [hf : IsIso f] :
    symmetrizeFun ω f = 0 := by
  classical
  by_cases hz : f = 0
  · have h0 : IsIso (0 : X ⟶ Y) := by simpa [hz] using hf
    simp [symmetrizeFun_zero, hz, hiso (0 : X ⟶ Y) h0]
  · simp [symmetrizeFun_of_ne_zero ω hz, hiso f hf]

lemma symmetrizeFun_le (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) {X Y : M} (f : X ⟶ Y) :
    symmetrizeFun ω f ≤ ω f := by
  classical
  by_cases hz : f = 0
  · subst hz
    simp [symmetrizeFun_zero]
  · simp [symmetrizeFun_of_ne_zero ω hz]

/-- Symmetrization on zero morphisms leaves the induced distance unchanged. -/
theorem distFun_symmetrizeFun (ω : ∀ {A B : M}, (A ⟶ B) → ℝ≥0∞) (X Y : M) :
    distFun (symmetrizeFun ω) X Y = distFun ω X Y := by
  classical
  apply le_antisymm
  · refine le_iInf fun z ↦ ?_
    refine le_trans (distFun_le_cost (symmetrizeFun ω) z) ?_
    induction z with
    | nil _ => simp
    | fwd f rest ih => exact add_le_add (symmetrizeFun_le ω f) ih
    | bwd f rest ih => exact add_le_add (symmetrizeFun_le ω f) ih
  · suffices ∀ {A B : M} (z : Zigzag A B),
        ∃ z' : Zigzag A B, z'.cost ω ≤ z.cost (symmetrizeFun ω) by
      refine le_iInf fun z ↦ ?_
      obtain ⟨z', hz'⟩ := this z
      exact le_trans (distFun_le_cost ω z') hz'
    intro A B z
    induction z with
    | nil A => exact ⟨.nil A, le_rfl⟩
    | @fwd A W B f rest ih =>
      obtain ⟨rest', hrest'⟩ := ih
      by_cases hf : f = 0
      · subst hf
        rcases le_total (ω (0 : A ⟶ W)) (ω (0 : W ⟶ A)) with hle | hle
        · refine ⟨.fwd (0 : A ⟶ W) rest', ?_⟩
          simpa [symmetrizeFun_zero, hle] using add_le_add le_rfl hrest'
        · refine ⟨.bwd (0 : W ⟶ A) rest', ?_⟩
          simpa [symmetrizeFun_zero, hle] using add_le_add le_rfl hrest'
      · refine ⟨.fwd f rest', ?_⟩
        simpa [symmetrizeFun_of_ne_zero ω hf] using add_le_add le_rfl hrest'
    | @bwd A W B f rest ih =>
      obtain ⟨rest', hrest'⟩ := ih
      by_cases hf : f = 0
      · subst hf
        rcases le_total (ω (0 : W ⟶ A)) (ω (0 : A ⟶ W)) with hle | hle
        · refine ⟨.bwd (0 : W ⟶ A) rest', ?_⟩
          simpa [symmetrizeFun_zero, hle] using add_le_add le_rfl hrest'
        · refine ⟨.fwd (0 : A ⟶ W) rest', ?_⟩
          simpa [symmetrizeFun_zero, hle] using add_le_add le_rfl hrest'
      · refine ⟨.bwd f rest', ?_⟩
        simpa [symmetrizeFun_of_ne_zero ω hf] using add_le_add le_rfl hrest'

end Symmetrize

end Zigzag

/-- A valuation on an abelian category `M`: a function assigning values in
`[0, ∞]` to morphisms such that isomorphisms have value `0` and zero morphisms `X ⟶ Y` and `Y ⟶ X`
have equal values. -/
@[ext]
structure Valuation (M : Type u) [Category.{v} M] [Abelian M] where
  /-- Underlying morphism cost function. -/
  toFun : ∀ {X Y : M}, (X ⟶ Y) → ℝ≥0∞
  /-- Property (1): every isomorphism has valuation `0`. -/
  map_iso : ∀ {X Y : M} (f : X ⟶ Y), IsIso f → toFun f = 0
  /-- Property (2): zero morphisms in opposite directions have equal valuation. -/
  map_zero_symm : ∀ (X Y : M), toFun (0 : X ⟶ Y) = toFun (0 : Y ⟶ X)

namespace Valuation

section Basic

variable {M : Type u} [Category.{v} M] [Abelian M]

/-- Coercion from a valuation to its morphism cost function. -/
instance instCoeFun : CoeFun (Valuation M) (fun _ ↦ ∀ {X Y : M}, (X ⟶ Y) → ℝ≥0∞) where
  coe ω := @Valuation.toFun _ _ _ ω

@[simp]
lemma map_id (ω : Valuation M) (X : M) : ω (𝟙 X) = 0 :=
  ω.map_iso (𝟙 X) inferInstance

lemma map_of_isIso (ω : Valuation M) {X Y : M} (f : X ⟶ Y) [hf : IsIso f] : ω f = 0 :=
  ω.map_iso f hf

@[simp]
lemma map_zero_of_isZero (ω : Valuation M) {X Y : M} (hX : IsZero X) (hY : IsZero Y) :
    ω (0 : X ⟶ Y) = 0 := by
  have hiso : IsIso (0 : X ⟶ Y) := ⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩
  exact ω.map_iso _ hiso

@[simp]
lemma map_zero_zero (ω : Valuation M) : ω (0 : (0 : M) ⟶ 0) = 0 :=
  ω.map_zero_of_isZero (isZero_zero M) (isZero_zero M)

lemma map_eq_of_comp_iso_left (ω : Valuation M) {X Y Z : M} (e : X ≅ Y) (f : Y ⟶ Z)
    (hcomp : ∀ {A B C : M} (u : A ⟶ B) (v : B ⟶ C), ω (u ≫ v) ≤ ω u + ω v) :
    ω (e.hom ≫ f) = ω f := by
  refine le_antisymm ?_ ?_
  · simpa [ω.map_of_isIso e.hom] using hcomp e.hom f
  · calc
      ω f = ω (e.inv ≫ (e.hom ≫ f)) := by simp
      _ ≤ ω e.inv + ω (e.hom ≫ f) := hcomp e.inv (e.hom ≫ f)
      _ = ω (e.hom ≫ f) := by simp [ω.map_of_isIso e.inv]

lemma map_eq_of_comp_iso_right (ω : Valuation M) {X Y Z : M} (f : X ⟶ Y) (e : Y ≅ Z)
    (hcomp : ∀ {A B C : M} (u : A ⟶ B) (v : B ⟶ C), ω (u ≫ v) ≤ ω u + ω v) :
    ω (f ≫ e.hom) = ω f := by
  refine le_antisymm ?_ ?_
  · simpa [ω.map_of_isIso e.hom] using hcomp f e.hom
  · calc
      ω f = ω ((f ≫ e.hom) ≫ e.inv) := by simp
      _ ≤ ω (f ≫ e.hom) + ω e.inv := hcomp (f ≫ e.hom) e.inv
      _ = ω (f ≫ e.hom) := by simp [ω.map_of_isIso e.inv]

/-- Constructs a valuation from any iso-vanishing morphism weight via zero-symmetrization. -/
def ofSymmetrize (ω : ∀ {X Y : M}, (X ⟶ Y) → ℝ≥0∞)
    (hiso : ∀ {X Y : M} (f : X ⟶ Y), IsIso f → ω f = 0) : Valuation M where
  toFun := symmetrizeFun ω
  map_iso f hf := by
    have := hf
    exact symmetrizeFun_map_iso ω hiso f
  map_zero_symm := symmetrizeFun_zero_symm ω

/-- Extended pseudometric `d_ω(X, Y)` induced by a valuation `ω`. -/
def dist (ω : Valuation M) (X Y : M) : ℝ≥0∞ :=
  distFun ω.toFun X Y

lemma dist_def (ω : Valuation M) (X Y : M) :
    ω.dist X Y = sInf { c : ℝ≥0∞ | ∃ z : Zigzag X Y, z.cost ω.toFun = c } :=
  distFun_def ω.toFun X Y

lemma dist_eq_altDist (ω : Valuation M) (X Y : M) :
    ω.dist X Y = sInf { c : ℝ≥0∞ | ∃ z : AltZigzag X Y, z.cost ω.toFun = c } :=
  distFun_eq_altDistFun ω.toFun ω.map_id X Y

lemma dist_le_cost (ω : Valuation M) {X Y : M} (z : Zigzag X Y) :
    ω.dist X Y ≤ z.cost ω.toFun :=
  distFun_le_cost ω.toFun z

lemma dist_le_of_hom (ω : Valuation M) {X Y : M} (f : X ⟶ Y) :
    ω.dist X Y ≤ ω f := by
  simpa using ω.dist_le_cost (.fwd f (.nil Y))

/-- Symmetry of `Valuation.dist`. -/
theorem dist_comm (ω : Valuation M) (X Y : M) :
    ω.dist X Y = ω.dist Y X :=
  distFun_comm ω.toFun X Y

/-- Reflexivity of `Valuation.dist`. -/
@[simp]
theorem dist_self (ω : Valuation M) (X : M) :
    ω.dist X X = 0 :=
  distFun_self ω.toFun X

/-- Isomorphic objects have `Valuation.dist` equal to `0`. -/
theorem dist_eq_zero_of_iso (ω : Valuation M) {X Y : M} (e : X ≅ Y) :
    ω.dist X Y = 0 :=
  distFun_eq_zero_of_iso ω.toFun ω.map_iso e

/-- Triangle inequality for `Valuation.dist`. -/
theorem dist_triangle (ω : Valuation M) (X Y Z : M) :
    ω.dist X Z ≤ ω.dist X Y + ω.dist Y Z :=
  distFun_triangle ω.toFun X Y Z

lemma dist_ofSymmetrize (ω : ∀ {X Y : M}, (X ⟶ Y) → ℝ≥0∞)
    (hiso : ∀ {X Y : M} (f : X ⟶ Y), IsIso f → ω f = 0) (X Y : M) :
    (ofSymmetrize ω hiso).dist X Y = distFun ω X Y :=
  distFun_symmetrizeFun ω X Y

/-- Pointwise dominance of valuations yields dominance of induced distances. -/
theorem dist_le_of_le {ω₁ ω₂ : Valuation M}
    (h : ∀ {X Y : M} (f : X ⟶ Y), ω₁ f ≤ ω₂ f) (X Y : M) :
    ω₁.dist X Y ≤ ω₂.dist X Y := by
  refine le_iInf fun z ↦ le_trans (ω₁.dist_le_cost z) ?_
  induction z with
  | nil _ => simp
  | fwd f rest ih => exact add_le_add (h f) ih
  | bwd f rest ih => exact add_le_add (h f) ih

/-- Scaling dominance `ω₁ f ≤ c * ω₂ f` yields `d_{ω₁} ≤ c * d_{ω₂}` for `0 < c < ∞`. -/
theorem dist_le_mul_of_le {ω₁ ω₂ : Valuation M} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (h : ∀ {X Y : M} (f : X ⟶ Y), ω₁ f ≤ c * ω₂ f) (X Y : M) :
    ω₁.dist X Y ≤ c * ω₂.dist X Y := by
  have hcost : ∀ z : Zigzag X Y, z.cost ω₁.toFun ≤ c * z.cost ω₂.toFun := by
    intro z
    induction z with
    | nil _ => simp
    | fwd f rest ih =>
      simp only [Zigzag.cost_fwd, mul_add]
      exact add_le_add (h f) ih
    | bwd f rest ih =>
      simp only [Zigzag.cost_bwd, mul_add]
      exact add_le_add (h f) ih
  have hmul : c * ω₂.dist X Y = ⨅ z : Zigzag X Y, c * z.cost ω₂.toFun := by
    simpa [dist, distFun] using
      (ENNReal.mul_iInf_of_ne (f := fun z : Zigzag X Y ↦ z.cost ω₂.toFun) hc0 hc)
  rw [hmul]
  exact le_iInf fun z ↦ le_trans (ω₁.dist_le_cost z) (hcost z)

/-- A valuation `ω` is push-out non-expansive if for every pushout square
with top `f` and bottom `g`, `ω g ≤ ω f`. -/
def IsPushoutNonExpansive (ω : Valuation M) : Prop :=
  ∀ {X₀ X₁ Y₀ Y₁ : M} {f : X₀ ⟶ X₁} {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {g : Y₀ ⟶ Y₁},
    IsPushout f v₀ v₁ g → ω g ≤ ω f

/-- A valuation `ω` is pull-back non-expansive if for every pullback square
with top `f` and bottom `g`, `ω f ≤ ω g`. -/
def IsPullbackNonExpansive (ω : Valuation M) : Prop :=
  ∀ {X₀ X₁ Y₀ Y₁ : M} {f : X₀ ⟶ X₁} {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {g : Y₀ ⟶ Y₁},
    IsPullback f v₀ v₁ g → ω f ≤ ω g

/-- A valuation `ω` is composition sub-additive if `ω (f ≫ g) ≤ ω f + ω g`
for all composable morphisms `f` and `g`. -/
def IsCompSubadditive (ω : Valuation M) : Prop :=
  ∀ {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z), ω (f ≫ g) ≤ ω f + ω g

/-- A valuation `ω` is monotone if `max (ω f) (ω g) ≤ ω (f ≫ g)` whenever
`f` is an epimorphism or `g` is a monomorphism. -/
def IsMonotone (ω : Valuation M) : Prop :=
  ∀ {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z), Epi f ∨ Mono g → max (ω f) (ω g) ≤ ω (f ≫ g)

lemma IsMonotone.le_comp_of_epi {ω : Valuation M} (hω : ω.IsMonotone)
    {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) [Epi f] :
    max (ω f) (ω g) ≤ ω (f ≫ g) :=
  hω f g (Or.inl inferInstance)

lemma IsMonotone.le_comp_of_mono {ω : Valuation M} (hω : ω.IsMonotone)
    {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] :
    max (ω f) (ω g) ≤ ω (f ≫ g) :=
  hω f g (Or.inr inferInstance)

lemma IsPushoutNonExpansive.le_of_isPushout {ω : Valuation M} (hω : ω.IsPushoutNonExpansive)
    {X₀ X₁ Y₀ Y₁ : M} {f : X₀ ⟶ X₁} {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {g : Y₀ ⟶ Y₁}
    (sq : IsPushout f v₀ v₁ g) : ω g ≤ ω f :=
  hω sq

lemma IsPushoutNonExpansive.le_of_isPushout_right {ω : Valuation M}
    (hω : ω.IsPushoutNonExpansive)
    {X₀ X₁ Y₀ Y₁ : M} {f : X₀ ⟶ X₁} {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {g : Y₀ ⟶ Y₁}
    (sq : IsPushout f v₀ v₁ g) : ω v₁ ≤ ω v₀ :=
  hω sq.flip

lemma IsPullbackNonExpansive.le_of_isPullback {ω : Valuation M} (hω : ω.IsPullbackNonExpansive)
    {X₀ X₁ Y₀ Y₁ : M} {f : X₀ ⟶ X₁} {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {g : Y₀ ⟶ Y₁}
    (sq : IsPullback f v₀ v₁ g) : ω f ≤ ω g :=
  hω sq

lemma IsPullbackNonExpansive.le_of_isPullback_left {ω : Valuation M}
    (hω : ω.IsPullbackNonExpansive)
    {X₀ X₁ Y₀ Y₁ : M} {f : X₀ ⟶ X₁} {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {g : Y₀ ⟶ Y₁}
    (sq : IsPullback f v₀ v₁ g) : ω v₀ ≤ ω v₁ :=
  hω sq.flip

/-- Opposite valuation on `Mᵒᵖ`. -/
def op (ω : Valuation M) : Valuation Mᵒᵖ where
  toFun f := ω f.unop
  map_iso f hf := by
    have := hf
    exact ω.map_iso f.unop inferInstance
  map_zero_symm X Y := ω.map_zero_symm Y.unop X.unop

@[simp]
lemma op_apply (ω : Valuation M) {X Y : Mᵒᵖ} (f : X ⟶ Y) : ω.op f = ω f.unop := rfl

lemma dist_op (ω : Valuation M) (X Y : M) :
    ω.op.dist (Opposite.op X) (Opposite.op Y) = ω.dist X Y := by
  apply le_antisymm
  · refine le_iInf fun z ↦ ?_
    calc
      ω.op.dist (Opposite.op X) (Opposite.op Y) ≤ z.toOp.cost ω.op.toFun :=
        ω.op.dist_le_cost z.toOp
      _ = z.cost ω.toFun := z.cost_toOp ω.toFun
  · refine le_iInf fun z ↦ ?_
    calc
      ω.dist X Y ≤ z.ofOp.cost ω.toFun := ω.dist_le_cost z.ofOp
      _ = z.cost ω.op.toFun := z.cost_ofOp ω.toFun

lemma isPushoutNonExpansive_op_iff (ω : Valuation M) :
    ω.op.IsPushoutNonExpansive ↔ ω.IsPullbackNonExpansive := by
  constructor
  · intro h X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
    exact h sq.op
  · intro h X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
    exact h sq.unop

lemma isPullbackNonExpansive_op_iff (ω : Valuation M) :
    ω.op.IsPullbackNonExpansive ↔ ω.IsPushoutNonExpansive := by
  constructor
  · intro h X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
    exact h sq.op
  · intro h X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
    exact h sq.unop

lemma isCompSubadditive_op_iff (ω : Valuation M) :
    ω.op.IsCompSubadditive ↔ ω.IsCompSubadditive := by
  constructor
  · intro h X Y Z f g
    simpa [add_comm] using h g.op f.op
  · intro h X Y Z f g
    simpa [add_comm] using h g.unop f.unop

lemma isMonotone_op_iff (ω : Valuation M) :
    ω.op.IsMonotone ↔ ω.IsMonotone := by
  constructor
  · intro h X Y Z f g hfg
    have hfg' : Epi g.op ∨ Mono f.op := by
      rcases hfg with hf | hg
      · exact Or.inr (inferInstanceAs (Mono f.op))
      · exact Or.inl (inferInstanceAs (Epi g.op))
    simpa [max_comm] using h g.op f.op hfg'
  · intro h X Y Z f g hfg
    have hfg' : Epi g.unop ∨ Mono f.unop := by
      rcases hfg with hf | hg
      · exact Or.inr (inferInstanceAs (Mono f.unop))
      · exact Or.inl (inferInstanceAs (Epi g.unop))
    simpa [max_comm] using h g.unop f.unop hfg'

end Basic

lemma dist_map_le {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D]
    (F : C ⥤ D) (ωC : Valuation C) (ωD : Valuation D)
    (hF : ∀ {A B : C} (f : A ⟶ B), ωD (F.map f) ≤ ωC f) (X Y : C) :
    ωD.dist (F.obj X) (F.obj Y) ≤ ωC.dist X Y := by
  refine le_iInf fun z ↦ ?_
  exact le_trans (ωD.dist_le_cost (z.map F)) (Zigzag.cost_map_le F _ _ hF z)

section Prop22And23

variable {M : Type u} [Category.{v} M] [Abelian M]

/-- Proposition (Section 2, lines 532–547): if `ω` is composition sub-additive, then
`d_ω(X, 0) = ω(X ⟶ 0)` for every object `X`. -/
theorem dist_zero_right (ω : Valuation M) (hcs : ω.IsCompSubadditive) (X : M) :
    ω.dist X 0 = ω (0 : X ⟶ 0) := by
  apply le_antisymm
  · exact ω.dist_le_of_hom (0 : X ⟶ 0)
  · suffices ∀ {A B : M} (z : Zigzag A B),
        ω (0 : A ⟶ 0) ≤ z.cost ω.toFun + ω (0 : B ⟶ 0) by
      refine le_iInf fun z ↦ ?_
      simpa using this z
    intro A B z
    induction z with
    | nil A => simp
    | @fwd A W B f rest ih =>
      calc
        ω (0 : A ⟶ 0) = ω (f ≫ (0 : W ⟶ 0)) := by simp
        _ ≤ ω f + ω (0 : W ⟶ 0) := hcs f (0 : W ⟶ 0)
        _ ≤ ω f + (rest.cost ω.toFun + ω (0 : B ⟶ 0)) := add_le_add le_rfl ih
        _ = (Zigzag.fwd f rest).cost ω.toFun + ω (0 : B ⟶ 0) := by simp [add_assoc]
    | @bwd A W B f rest ih =>
      calc
        ω (0 : A ⟶ 0) = ω (0 : 0 ⟶ A) := ω.map_zero_symm A 0
        _ = ω ((0 : 0 ⟶ W) ≫ f) := by simp
        _ ≤ ω (0 : 0 ⟶ W) + ω f := hcs (0 : 0 ⟶ W) f
        _ = ω f + ω (0 : W ⟶ 0) := by rw [ω.map_zero_symm 0 W, add_comm]
        _ ≤ ω f + (rest.cost ω.toFun + ω (0 : B ⟶ 0)) := add_le_add le_rfl ih
        _ = (Zigzag.bwd f rest).cost ω.toFun + ω (0 : B ⟶ 0) := by simp [add_assoc]

/-- Symmetric form of `dist_zero_right`: `d_ω(0, X) = ω (0 : 0 ⟶ X)`. -/
theorem dist_zero_left (ω : Valuation M) (hcs : ω.IsCompSubadditive) (X : M) :
    ω.dist 0 X = ω (0 : 0 ⟶ X) := by
  rw [ω.dist_comm, ω.dist_zero_right hcs X, ω.map_zero_symm]

private lemma isPushout_biprod_map_id_right {X₀ X₁ Y₀ : M} (f : X₀ ⟶ X₁) :
    IsPushout f (biprod.inl : X₀ ⟶ X₀ ⊞ Y₀) (biprod.inl : X₁ ⟶ X₁ ⊞ Y₀)
      (biprod.map f (𝟙 Y₀)) := by
  refine IsPushout.mk' (by simp) (fun {T} φ φ' h₁ h₂ ↦ ?_) (fun {T} a b hab ↦ ?_)
  · refine biprod.hom_ext' _ _ h₁ ?_
    calc
      (biprod.inr : Y₀ ⟶ X₁ ⊞ Y₀) ≫ φ =
          (biprod.inr ≫ biprod.map f (𝟙 Y₀)) ≫ φ := by simp
      _ = biprod.inr ≫ (biprod.map f (𝟙 Y₀) ≫ φ) := by rw [Category.assoc]
      _ = biprod.inr ≫ (biprod.map f (𝟙 Y₀) ≫ φ') := by rw [h₂]
      _ = (biprod.inr : Y₀ ⟶ X₁ ⊞ Y₀) ≫ φ' := by simp
  · refine ⟨biprod.desc a (biprod.inr ≫ b), ?_, ?_⟩
    · simp
    · refine biprod.hom_ext' _ _ ?_ ?_
      · simpa using hab
      · simp

private lemma isPushout_biprod_map_id_left {X₁ Y₀ Y₁ : M} (g : Y₀ ⟶ Y₁) :
    IsPushout g (biprod.inr : Y₀ ⟶ X₁ ⊞ Y₀) (biprod.inr : Y₁ ⟶ X₁ ⊞ Y₁)
      (biprod.map (𝟙 X₁) g) := by
  refine IsPushout.mk' (by simp) (fun {T} φ φ' h₁ h₂ ↦ ?_) (fun {T} a b hab ↦ ?_)
  · refine biprod.hom_ext' _ _ ?_ h₁
    calc
      (biprod.inl : X₁ ⟶ X₁ ⊞ Y₁) ≫ φ =
          (biprod.inl ≫ biprod.map (𝟙 X₁) g) ≫ φ := by simp
      _ = biprod.inl ≫ (biprod.map (𝟙 X₁) g ≫ φ) := by rw [Category.assoc]
      _ = biprod.inl ≫ (biprod.map (𝟙 X₁) g ≫ φ') := by rw [h₂]
      _ = (biprod.inl : X₁ ⟶ X₁ ⊞ Y₁) ≫ φ' := by simp
  · refine ⟨biprod.desc (biprod.inl ≫ b) a, ?_, ?_⟩
    · simp
    · refine biprod.hom_ext' _ _ ?_ ?_
      · simp
      · simpa using hab

/-- Proposition (`\label{sdgdsfhjf}` part 1): if `ω` is push-out non-expansive and composition
sub-additive, then `ω (biprod.map f g) ≤ ω f + ω g`. -/
theorem map_biprod_le (ω : Valuation M) (hpo : ω.IsPushoutNonExpansive)
    (hcs : ω.IsCompSubadditive) {X₀ X₁ Y₀ Y₁ : M} (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁) :
    ω (biprod.map f g) ≤ ω f + ω g := by
  have h1 : ω (biprod.map f (𝟙 Y₀)) ≤ ω f :=
    hpo (isPushout_biprod_map_id_right f)
  have h2 : ω (biprod.map (𝟙 X₁) g) ≤ ω g :=
    hpo (isPushout_biprod_map_id_left g)
  have hcomp : biprod.map f g = biprod.map f (𝟙 Y₀) ≫ biprod.map (𝟙 X₁) g := by
    ext <;> simp
  calc
    ω (biprod.map f g) = ω (biprod.map f (𝟙 Y₀) ≫ biprod.map (𝟙 X₁) g) := by rw [hcomp]
    _ ≤ ω (biprod.map f (𝟙 Y₀)) + ω (biprod.map (𝟙 X₁) g) := hcs _ _
    _ ≤ ω f + ω g := add_le_add h1 h2

/-- Proposition (`\label{sdgdsfhjf}` part 2): if `ω` is push-out non-expansive and composition
sub-additive, then `ω (cokernel.map f g φ₀ φ₁ h) ≤ ω φ₀ + ω φ₁`. -/
theorem map_cokernel_le (ω : Valuation M) (hpo : ω.IsPushoutNonExpansive)
    (hcs : ω.IsCompSubadditive) {X₀ X₁ Y₀ Y₁ : M} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}
    {φ₀ : X₀ ⟶ Y₀} {φ₁ : X₁ ⟶ Y₁} (h : f ≫ φ₁ = φ₀ ≫ g) :
    ω (cokernel.map f g φ₀ φ₁ h) ≤ ω φ₀ + ω φ₁ := by
  let k := f ≫ φ₁
  let φ₁Bar : cokernel f ⟶ cokernel k := cokernel.map f k (𝟙 X₀) φ₁ (by simp [k])
  let hMap : cokernel k ⟶ cokernel g := cokernel.map k g φ₀ (𝟙 Y₁) (by simp [k, h])
  have hfac : cokernel.map f g φ₀ φ₁ h = φ₁Bar ≫ hMap := by
    ext
    simp [φ₁Bar, hMap]
  have hsq1 : IsPushout φ₁ (cokernel.π f) (cokernel.π k) φ₁Bar := by
    refine IsPushout.mk' (by simp [φ₁Bar]) (fun {T} u v h₁ _ ↦ (cancel_epi (cokernel.π k)).1 h₁)
      (fun {T} a b hab ↦ ?_)
    have hk : k ≫ a = 0 := by
      calc
        k ≫ a = f ≫ (φ₁ ≫ a) := by simp [k]
        _ = f ≫ (cokernel.π f ≫ b) := by rw [hab]
        _ = 0 := by simp
    refine ⟨cokernel.desc k a hk, by simp, ?_⟩
    exact (cancel_epi (cokernel.π f)).1 (by simp [φ₁Bar, hab])
  have hsq2 : IsPushout φ₀ (0 : X₀ ⟶ 0) (cokernel.π φ₀) (0 : 0 ⟶ cokernel φ₀) := by
    refine IsPushout.mk' (by simp) (fun {T} u v h₁ _ ↦ (cancel_epi (cokernel.π φ₀)).1 h₁)
      (fun {T} a b hab ↦ ?_)
    have hφ₀ : φ₀ ≫ a = 0 := by simpa using hab
    exact ⟨cokernel.desc φ₀ a hφ₀, by simp, (isZero_zero M).eq_of_src _ _⟩
  have cMap_cond : φ₀ ≫ (g ≫ cokernel.π k) = 0 := by
    rw [← Category.assoc, ← h]
    simp [k]
  let cMap : cokernel φ₀ ⟶ cokernel k := cokernel.desc φ₀ (g ≫ cokernel.π k) cMap_cond
  have hepi_hMap : Epi hMap := by
    have : cokernel.π k ≫ hMap = 𝟙 Y₁ ≫ cokernel.π g := by simp [hMap]
    exact epi_of_epi_fac this
  have hsq3 : IsPushout (0 : cokernel φ₀ ⟶ 0) cMap (0 : 0 ⟶ cokernel g) hMap := by
    have hw : (0 : cokernel φ₀ ⟶ 0) ≫ (0 : 0 ⟶ cokernel g) = cMap ≫ hMap := by
      symm
      ext
      simp [cMap, hMap]
    refine IsPushout.mk' hw (fun {T} u v _ h₂ ↦ (cancel_epi hMap).1 h₂) (fun {T} a b hab ↦ ?_)
    have hb : g ≫ (cokernel.π k ≫ b) = 0 := by
      calc
        g ≫ (cokernel.π k ≫ b) = (cokernel.π φ₀ ≫ cMap) ≫ b := by simp [cMap]
        _ = cokernel.π φ₀ ≫ (cMap ≫ b) := by rw [Category.assoc]
        _ = cokernel.π φ₀ ≫ ((0 : cokernel φ₀ ⟶ 0) ≫ a) := by rw [← hab]
        _ = 0 := by simp
    refine ⟨cokernel.desc g (cokernel.π k ≫ b) hb, (isZero_zero M).eq_of_src _ _, ?_⟩
    exact (cancel_epi (cokernel.π k)).1 (by simp [hMap])
  have hφ₁ : ω φ₁Bar ≤ ω φ₁ := hpo hsq1
  have hφ₀_zero : ω (0 : 0 ⟶ cokernel φ₀) ≤ ω φ₀ := hpo hsq2
  have hhMap : ω hMap ≤ ω (0 : cokernel φ₀ ⟶ 0) := hpo hsq3
  calc
    ω (cokernel.map f g φ₀ φ₁ h) = ω (φ₁Bar ≫ hMap) := by rw [hfac]
    _ ≤ ω φ₁Bar + ω hMap := hcs _ _
    _ ≤ ω φ₁ + ω (0 : cokernel φ₀ ⟶ 0) := add_le_add hφ₁ hhMap
    _ = ω φ₁ + ω (0 : 0 ⟶ cokernel φ₀) := by rw [ω.map_zero_symm]
    _ ≤ ω φ₁ + ω φ₀ := add_le_add le_rfl hφ₀_zero
    _ = ω φ₀ + ω φ₁ := add_comm _ _

end Prop22And23

section Reduction

variable {M : Type u} [Category.{v} M] [Abelian M]

/-- Theorem (`\label{fgbfgbdfgbnn}` part 1): cospan reduction for push-out non-expansive,
composition sub-additive valuations. -/
theorem dist_eq_sInf_cospan (ω : Valuation M) (hpo : ω.IsPushoutNonExpansive)
    (hcs : ω.IsCompSubadditive) (X Y : M) :
    ω.dist X Y = sInf { c : ℝ≥0∞ | ∃ (W : M) (f : X ⟶ W) (g : Y ⟶ W), ω f + ω g = c } := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨W, f, g, rfl⟩
    simpa [add_assoc] using ω.dist_le_cost (.fwd f (.bwd g (.nil Y)))
  · rw [dist_def]
    refine le_sInf ?_
    rintro _ ⟨z, rfl⟩
    suffices ∃ (W : M) (f : X ⟶ W) (g : Y ⟶ W), ω f + ω g ≤ z.cost ω.toFun by
      obtain ⟨W, f, g, hfg⟩ := this
      exact le_trans (sInf_le ⟨W, f, g, rfl⟩) hfg
    induction z with
    | nil A => exact ⟨A, 𝟙 A, 𝟙 A, by simp⟩
    | @fwd A B C a rest ih =>
      obtain ⟨W, f, g, hfg⟩ := ih
      refine ⟨W, a ≫ f, g, ?_⟩
      calc
        ω (a ≫ f) + ω g ≤ (ω a + ω f) + ω g := add_le_add (hcs a f) le_rfl
        _ = ω a + (ω f + ω g) := add_assoc _ _ _
        _ ≤ ω a + rest.cost ω.toFun := add_le_add le_rfl hfg
    | @bwd A B C a rest ih =>
      obtain ⟨W, f, g, hfg⟩ := ih
      let sq := IsPushout.of_hasPushout a f
      have hf' : ω (pushout.inl a f) ≤ ω f := hpo.le_of_isPushout_right sq
      have hu : ω (pushout.inr a f) ≤ ω a := hpo.le_of_isPushout sq
      refine ⟨pushout a f, pushout.inl a f, g ≫ pushout.inr a f, ?_⟩
      calc
        ω (pushout.inl a f) + ω (g ≫ pushout.inr a f) ≤
            ω f + (ω g + ω (pushout.inr a f)) := add_le_add hf' (hcs g _)
        _ ≤ ω f + (ω g + ω a) := add_le_add le_rfl (add_le_add le_rfl hu)
        _ = ω a + (ω f + ω g) := by ac_rfl
        _ ≤ ω a + rest.cost ω.toFun := add_le_add le_rfl hfg

/-- Theorem (`\label{fgbfgbdfgbnn}` part 2): epimorphic cospan reduction for push-out
non-expansive, composition sub-additive, and monotone valuations. -/
theorem dist_eq_sInf_epi_cospan (ω : Valuation M) (hpo : ω.IsPushoutNonExpansive)
    (hcs : ω.IsCompSubadditive) (hmon : ω.IsMonotone) (X Y : M) :
    ω.dist X Y = sInf { c : ℝ≥0∞ |
      ∃ (W : M) (f : X ⟶ W) (g : Y ⟶ W), Epi (biprod.desc f g) ∧ ω f + ω g = c } := by
  rw [ω.dist_eq_sInf_cospan hpo hcs X Y]
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨W, f, g, _, rfl⟩
    exact sInf_le ⟨W, f, g, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨W, f, g, rfl⟩
    let h : X ⊞ Y ⟶ W := biprod.desc f g
    let W' := Abelian.image h
    let e : X ⊞ Y ⟶ W' := Abelian.factorThruImage h
    let m : W' ⟶ W := Abelian.image.ι h
    let f' : X ⟶ W' := biprod.inl ≫ e
    let g' : Y ⟶ W' := biprod.inr ≫ e
    have hepi : Epi (biprod.desc f' g') := by
      have hdesc : biprod.desc f' g' = e := by ext <;> simp [f', g']
      rw [hdesc]
      infer_instance
    have hf' : f' ≫ m = f := by simp [f', e, m, h]
    have hg' : g' ≫ m = g := by simp [g', e, m, h]
    have hle₁ : ω f' ≤ ω f := by
      rw [← hf']
      exact le_trans (le_max_left _ _) (hmon.le_comp_of_mono f' m)
    have hle₂ : ω g' ≤ ω g := by
      rw [← hg']
      exact le_trans (le_max_left _ _) (hmon.le_comp_of_mono g' m)
    exact le_trans (sInf_le ⟨W', f', g', hepi, rfl⟩) (add_le_add hle₁ hle₂)

/-- Theorem (`\label{fgbfgbdfgbnn}` part 3): span reduction for pull-back non-expansive,
composition sub-additive valuations. -/
theorem dist_eq_sInf_span (ω : Valuation M) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) (X Y : M) :
    ω.dist X Y = sInf { c : ℝ≥0∞ | ∃ (W : M) (f : W ⟶ X) (g : W ⟶ Y), ω f + ω g = c } := by
  have hpo : ω.op.IsPushoutNonExpansive := (ω.isPushoutNonExpansive_op_iff).mpr hpb
  have hcs' : ω.op.IsCompSubadditive := (ω.isCompSubadditive_op_iff).mpr hcs
  rw [← ω.dist_op X Y, ω.op.dist_eq_sInf_cospan hpo hcs']
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨W, f, g, rfl⟩
    exact sInf_le ⟨Opposite.op W, f.op, g.op, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨W, f, g, rfl⟩
    exact sInf_le ⟨W.unop, f.unop, g.unop, rfl⟩

/-- Theorem (`\label{fgbfgbdfgbnn}` part 4): monomorphic span reduction for pull-back
non-expansive, composition sub-additive, and monotone valuations. -/
theorem dist_eq_sInf_mono_span (ω : Valuation M) (hpb : ω.IsPullbackNonExpansive)
    (hcs : ω.IsCompSubadditive) (hmon : ω.IsMonotone) (X Y : M) :
    ω.dist X Y = sInf { c : ℝ≥0∞ |
      ∃ (W : M) (f : W ⟶ X) (g : W ⟶ Y), Mono (biprod.lift f g) ∧ ω f + ω g = c } := by
  have hpo : ω.op.IsPushoutNonExpansive := (ω.isPushoutNonExpansive_op_iff).mpr hpb
  have hcs' : ω.op.IsCompSubadditive := (ω.isCompSubadditive_op_iff).mpr hcs
  have hmon' : ω.op.IsMonotone := (ω.isMonotone_op_iff).mpr hmon
  rw [← ω.dist_op X Y, ω.op.dist_eq_sInf_epi_cospan hpo hcs' hmon']
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨W, f, g, hm, rfl⟩
    have hepi : Epi (biprod.desc f.op g.op) := by
      have hfac : (biprod.opIso X Y).inv ≫ (biprod.lift f g).op = biprod.desc f.op g.op := by
        ext
        · simp [← op_comp]
        · simp [← op_comp]
      rw [← hfac]
      infer_instance
    exact sInf_le ⟨Opposite.op W, f.op, g.op, hepi, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨W, f, g, he, rfl⟩
    have hmono : Mono (biprod.lift f.unop g.unop) := by
      have hfac : (biprod.opIso X Y).inv ≫ (biprod.lift f.unop g.unop).op =
          biprod.desc f g := by
        ext
        · simp [← op_comp]
        · simp [← op_comp]
      have hfac' : (biprod.lift f.unop g.unop).op =
          (biprod.opIso X Y).hom ≫ biprod.desc f g := by
        rw [← hfac]
        simp
      have hepi_op : Epi (biprod.lift f.unop g.unop).op := by
        rw [hfac']
        infer_instance
      exact unop_mono_of_epi (biprod.lift f.unop g.unop).op
    exact sInf_le ⟨W.unop, f.unop, g.unop, hmono, rfl⟩

end Reduction

section FunctorCategories

variable {M : Type u} [Category.{v} M] [Abelian M]

/-- Induced valuation on the discrete functor category `Discrete α ⥤ M`. -/
def pi (ω : Valuation M) (α : Type w) [Fintype α] : Valuation (Discrete α ⥤ M) where
  toFun φ := ∑ a : α, ω (φ.app ⟨a⟩)
  map_iso φ hφ := by
    have := hφ
    exact Finset.sum_eq_zero fun a _ ↦ ω.map_iso (φ.app ⟨a⟩) inferInstance
  map_zero_symm X Y := Finset.sum_congr rfl fun a _ ↦ ω.map_zero_symm (X.obj ⟨a⟩) (Y.obj ⟨a⟩)

@[simp]
lemma pi_apply (ω : Valuation M) (α : Type w) [Fintype α]
    {X Y : Discrete α ⥤ M} (φ : X ⟶ Y) :
    ω.pi α φ = ∑ a : α, ω (φ.app ⟨a⟩) := rfl

lemma isPushoutNonExpansive_pi {ω : Valuation M} (hpo : ω.IsPushoutNonExpansive)
    (α : Type w) [Fintype α] : (ω.pi α).IsPushoutNonExpansive := by
  intro X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
  exact Finset.sum_le_sum fun a _ ↦ hpo (sq.app ⟨a⟩)

lemma isPullbackNonExpansive_pi {ω : Valuation M} (hpb : ω.IsPullbackNonExpansive)
    (α : Type w) [Fintype α] : (ω.pi α).IsPullbackNonExpansive := by
  intro X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
  exact Finset.sum_le_sum fun a _ ↦ hpb (sq.app ⟨a⟩)

lemma isCompSubadditive_pi {ω : Valuation M} (hcs : ω.IsCompSubadditive)
    (α : Type w) [Fintype α] : (ω.pi α).IsCompSubadditive := by
  intro X Y Z f g
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum fun a _ ↦ hcs (f.app ⟨a⟩) (g.app ⟨a⟩)

lemma isMonotone_pi {ω : Valuation M} (hmon : ω.IsMonotone)
    (α : Type w) [Fintype α] : (ω.pi α).IsMonotone := by
  intro X Y Z f g hfg
  have hsum : ∀ a : α, max (ω (f.app ⟨a⟩)) (ω (g.app ⟨a⟩)) ≤ ω ((f ≫ g).app ⟨a⟩) := by
    intro a
    rcases hfg with hf | hg
    · have : Epi (f.app ⟨a⟩) := (NatTrans.epi_iff_epi_app f).mp hf ⟨a⟩
      exact hmon.le_comp_of_epi _ _
    · have : Mono (g.app ⟨a⟩) := (NatTrans.mono_iff_mono_app g).mp hg ⟨a⟩
      exact hmon.le_comp_of_mono _ _
  refine max_le ?_ ?_
  · exact Finset.sum_le_sum fun a _ ↦ le_trans (le_max_left _ _) (hsum a)
  · exact Finset.sum_le_sum fun a _ ↦ le_trans (le_max_right _ _) (hsum a)

private def replaceAt {α : Type w} (X Y : Discrete α ⥤ M) (s : Finset α) : Discrete α ⥤ M :=
  Discrete.functor fun a ↦ @ite _ (a ∈ s) (Classical.propDecidable _) (Y.obj ⟨a⟩) (X.obj ⟨a⟩)

private def replaceAt1 {α : Type w} (X Y : Discrete α ⥤ M) (s : Finset α)
    (a₀ : α) (A : M) : Discrete α ⥤ M :=
  Discrete.functor fun a ↦
    @ite _ (a = a₀) (Classical.propDecidable _) A
      (@ite _ (a ∈ s) (Classical.propDecidable _) (Y.obj ⟨a⟩) (X.obj ⟨a⟩))

private def replaceAt1Step {α : Type w} (X Y : Discrete α ⥤ M) (s : Finset α)
    (a₀ : α) {A B : M} (f : A ⟶ B) :
    replaceAt1 X Y s a₀ A ⟶ replaceAt1 X Y s a₀ B :=
  Discrete.natTrans fun ⟨a⟩ ↦
    @dite _ (a = a₀) (Classical.propDecidable _)
      (fun h ↦ eqToHom (by simp [replaceAt1, h]) ≫ f ≫ eqToHom (by simp [replaceAt1, h]))
      (fun h ↦ eqToHom (by simp [replaceAt1, h]))

omit [Abelian M] in
private lemma replaceAt1Step_app_eq {α : Type w} (X Y : Discrete α ⥤ M) (s : Finset α)
    (a₀ : α) {A B : M} (f : A ⟶ B) :
    (replaceAt1Step X Y s a₀ f).app ⟨a₀⟩ =
      eqToHom (by simp [replaceAt1]) ≫ f ≫ eqToHom (by simp [replaceAt1]) := by
  simp [replaceAt1Step]

omit [Abelian M] in
private lemma replaceAt1Step_app_ne {α : Type w} (X Y : Discrete α ⥤ M) (s : Finset α)
    (a₀ : α) {A B : M} (f : A ⟶ B) {a : α} (hne : a ≠ a₀) :
    (replaceAt1Step X Y s a₀ f).app ⟨a⟩ = eqToHom (by simp [replaceAt1, hne]) := by
  simp [replaceAt1Step, hne]

private def replaceAtLift {α : Type w} {X Y : Discrete α ⥤ M} {s : Finset α} {a₀ : α}
    (ha₀ : a₀ ∉ s) :
    ∀ {A B : M}, Zigzag A B →
      Zigzag (replaceAt1 X Y s a₀ A) (replaceAt1 X Y s a₀ B)
  | _, _, .nil _ => .nil _
  | _, _, .fwd f rest => .fwd (replaceAt1Step X Y s a₀ f) (replaceAtLift ha₀ rest)
  | _, _, .bwd f rest => .bwd (replaceAt1Step X Y s a₀ f) (replaceAtLift ha₀ rest)

private lemma cost_replaceAt1Step (ω : Valuation M) {α : Type w} [Fintype α]
    (X Y : Discrete α ⥤ M) (s : Finset α) (a₀ : α) {A B : M} (f : A ⟶ B) :
    (ω.pi α) (replaceAt1Step X Y s a₀ f) = ω f := by
  simp only [Valuation.pi_apply]
  rw [Finset.sum_eq_single a₀]
  · rw [replaceAt1Step_app_eq]
    have hL : ∀ {U V : M} (hU : U = A) (hV : B = V),
        ω (eqToHom hU ≫ f ≫ eqToHom hV) = ω f := by
      intro U V hU hV
      subst hU
      subst hV
      simp
    exact hL _ _
  · intro a _ hne
    rw [replaceAt1Step_app_ne X Y s a₀ f hne]
    exact ω.map_of_isIso _
  · intro h
    exact False.elim (h (Finset.mem_univ a₀))

private lemma cost_replaceAtLift (ω : Valuation M) {α : Type w} [Fintype α]
    {X Y : Discrete α ⥤ M} {s : Finset α} {a₀ : α} (ha₀ : a₀ ∉ s) :
    ∀ {A B : M} (z : Zigzag A B),
      (replaceAtLift (X := X) (Y := Y) ha₀ z).cost (ω.pi α).toFun = z.cost ω.toFun
  | _, _, .nil _ => rfl
  | _, _, .fwd f rest => by
    have ih := cost_replaceAtLift ω (X := X) (Y := Y) ha₀ rest
    simp only [replaceAtLift, Zigzag.cost_fwd, ih, cost_replaceAt1Step ω X Y s a₀ f]
  | _, _, .bwd f rest => by
    have ih := cost_replaceAtLift ω (X := X) (Y := Y) ha₀ rest
    simp only [replaceAtLift, Zigzag.cost_bwd, ih, cost_replaceAt1Step ω X Y s a₀ f]

private lemma cost_cast (ω : Valuation M) {α : Type w} [Fintype α]
    {A A' B B' : Discrete α ⥤ M} (hA : A = A') (hB : B = B') (z : Zigzag A B) :
    (hA ▸ hB ▸ z : Zigzag A' B').cost (ω.pi α).toFun = z.cost (ω.pi α).toFun := by
  subst hA
  subst hB
  rfl

private lemma exists_zigzag_pi (ω : Valuation M) {α : Type w} [Fintype α]
    (X Y : Discrete α ⥤ M) (s : Finset α) (z : ∀ a : α, Zigzag (X.obj ⟨a⟩) (Y.obj ⟨a⟩)) :
    ∃ Z : Zigzag (replaceAt X Y ∅) (replaceAt X Y s),
      Z.cost (ω.pi α).toFun = ∑ a ∈ s, (z a).cost ω.toFun := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.nil _, by simp⟩
  | @insert a₀ s ha₀ ih =>
    obtain ⟨Z₁, hZ₁⟩ := ih
    have hF₀ : replaceAt1 X Y s a₀ (X.obj ⟨a₀⟩) = replaceAt X Y s := by
      refine Discrete.functor_ext fun a ↦ ?_
      dsimp [replaceAt, replaceAt1]
      by_cases h : a = a₀
      · subst h
        simp [ha₀]
      · simp [h]
    have hF₁ : replaceAt1 X Y s a₀ (Y.obj ⟨a₀⟩) = replaceAt X Y (insert a₀ s) := by
      refine Discrete.functor_ext fun a ↦ ?_
      dsimp [replaceAt, replaceAt1]
      by_cases h : a = a₀
      · subst h
        simp
      · simp [h]
    let step := replaceAtLift (X := X) (Y := Y) ha₀ (z a₀)
    have hstep : step.cost (ω.pi α).toFun = (z a₀).cost ω.toFun :=
      cost_replaceAtLift ω ha₀ (z a₀)
    let Z₂ : Zigzag (replaceAt X Y s) (replaceAt X Y (insert a₀ s)) :=
      hF₀ ▸ hF₁ ▸ step
    have hZ₂ : Z₂.cost (ω.pi α).toFun = (z a₀).cost ω.toFun :=
      (cost_cast ω hF₀ hF₁ step).trans hstep
    refine ⟨Z₁.trans Z₂, ?_⟩
    rw [Z₁.cost_trans, hZ₁, hZ₂, Finset.sum_insert ha₀, add_comm]

private lemma dist_le_of_eq_cast (ω : Valuation M) {α : Type w} [Fintype α]
    {A A' B B' : Discrete α ⥤ M} (hA : A = A') (hB : B = B') (z : Zigzag A' B') :
    (ω.pi α).dist A B ≤ z.cost (ω.pi α).toFun := by
  subst hA
  subst hB
  exact (ω.pi α).dist_le_cost z

private lemma cost_map_eval_sum (ω : Valuation M) {α : Type w} [Fintype α] :
    ∀ {X Y : Discrete α ⥤ M} (z : Zigzag X Y),
      ∑ a : α, (z.map ((evaluation (Discrete α) M).obj ⟨a⟩)).cost ω.toFun =
        z.cost (ω.pi α).toFun
  | _, _, .nil _ => by simp [Zigzag.map]
  | _, _, .fwd f rest => by
    simp [Zigzag.map, Finset.sum_add_distrib, cost_map_eval_sum ω rest]
  | _, _, .bwd f rest => by
    simp [Zigzag.map, Finset.sum_add_distrib, cost_map_eval_sum ω rest]

/-- Manhattan distance formula for discrete functor categories:
`d_ω(X, Y) = ∑ a, d_ω(X a, Y a)`. -/
theorem dist_pi (ω : Valuation M) (α : Type w) [Fintype α] (X Y : Discrete α ⥤ M) :
    (ω.pi α).dist X Y = ∑ a : α, ω.dist (X.obj ⟨a⟩) (Y.obj ⟨a⟩) := by
  classical
  have hne : ∀ a : α, Nonempty (Zigzag (X.obj ⟨a⟩) (Y.obj ⟨a⟩)) :=
    fun a ↦ ⟨.fwd 0 (.nil _)⟩
  apply le_antisymm
  · suffices ∀ (z : ∀ a : α, Zigzag (X.obj ⟨a⟩) (Y.obj ⟨a⟩)),
        (ω.pi α).dist X Y ≤ ∑ a : α, (z a).cost ω.toFun by
      have hcomm : (⨅ z : ∀ a : α, Zigzag (X.obj ⟨a⟩) (Y.obj ⟨a⟩),
          ∑ a : α, (z a).cost ω.toFun) = ∑ a : α, ω.dist (X.obj ⟨a⟩) (Y.obj ⟨a⟩) := by
        rw [ENNReal.iInf_sum]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          apply le_antisymm
          · refine le_iInf fun za ↦ ?_
            have hle := iInf_le (fun z : ∀ b, Zigzag (X.obj ⟨b⟩) (Y.obj ⟨b⟩) ↦ (z a).cost ω.toFun)
              (fun b ↦ if h : b = a then h ▸ za else .fwd 0 (.nil _))
            simpa using hle
          · exact le_iInf fun z ↦ iInf_le _ (z a)
        · intro t z₁ z₂
          refine ⟨fun a ↦ if (z₁ a).cost ω.toFun ≤ (z₂ a).cost ω.toFun then z₁ a else z₂ a,
            fun a _ ↦ ?_⟩
          dsimp only
          split_ifs with h
          · exact ⟨le_rfl, h⟩
          · exact ⟨le_of_not_ge h, le_rfl⟩
      rw [← hcomm]
      exact le_iInf this
    intro z
    obtain ⟨Z, hZ⟩ := exists_zigzag_pi ω X Y Finset.univ z
    have hX : X = replaceAt X Y ∅ := by
      refine Discrete.functor_ext fun a ↦ ?_
      simp [replaceAt]
    have hY : Y = replaceAt X Y Finset.univ := by
      refine Discrete.functor_ext fun a ↦ ?_
      simp [replaceAt]
    exact le_trans (dist_le_of_eq_cast ω hX hY Z) (le_of_eq hZ)
  · refine le_iInf fun z ↦ ?_
    have hsum : ∀ a : α, ω.dist (X.obj ⟨a⟩) (Y.obj ⟨a⟩) ≤
        (z.map ((evaluation (Discrete α) M).obj ⟨a⟩)).cost ω.toFun :=
      fun a ↦ ω.dist_le_cost _
    exact le_trans (Finset.sum_le_sum fun a _ ↦ hsum a) (le_of_eq (cost_map_eval_sum ω z))

/-- Induced valuation on the arrow functor category `Fin 2 ⥤ M`. -/
def arrow (ω : Valuation M) : Valuation (Fin 2 ⥤ M) where
  toFun φ := ω (φ.app 0) + ω (φ.app 1)
  map_iso φ hφ := by
    have h0 : IsIso (φ.app 0) := inferInstance
    have h1 : IsIso (φ.app 1) := inferInstance
    simp [ω.map_iso _ h0, ω.map_iso _ h1]
  map_zero_symm X Y := by
    simp [ω.map_zero_symm (X.obj 0) (Y.obj 0), ω.map_zero_symm (X.obj 1) (Y.obj 1)]

@[simp]
lemma arrow_apply (ω : Valuation M) {X Y : Fin 2 ⥤ M} (φ : X ⟶ Y) :
    ω.arrow φ = ω (φ.app 0) + ω (φ.app 1) := rfl

lemma isPushoutNonExpansive_arrow {ω : Valuation M} (hpo : ω.IsPushoutNonExpansive) :
    ω.arrow.IsPushoutNonExpansive := by
  intro X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
  exact add_le_add (hpo (sq.app 0)) (hpo (sq.app 1))

lemma isPullbackNonExpansive_arrow {ω : Valuation M} (hpb : ω.IsPullbackNonExpansive) :
    ω.arrow.IsPullbackNonExpansive := by
  intro X₀ X₁ Y₀ Y₁ f v₀ v₁ g sq
  exact add_le_add (hpb (sq.app 0)) (hpb (sq.app 1))

lemma isCompSubadditive_arrow {ω : Valuation M} (hcs : ω.IsCompSubadditive) :
    ω.arrow.IsCompSubadditive := by
  intro X Y Z f g
  calc
    ω ((f ≫ g).app 0) + ω ((f ≫ g).app 1) ≤
        (ω (f.app 0) + ω (g.app 0)) + (ω (f.app 1) + ω (g.app 1)) :=
      add_le_add (hcs (f.app 0) (g.app 0)) (hcs (f.app 1) (g.app 1))
    _ = (ω (f.app 0) + ω (f.app 1)) + (ω (g.app 0) + ω (g.app 1)) := by ac_rfl

lemma isMonotone_arrow {ω : Valuation M} (hmon : ω.IsMonotone) :
    ω.arrow.IsMonotone := by
  intro X Y Z f g hfg
  have h0 : max (ω (f.app 0)) (ω (g.app 0)) ≤ ω ((f ≫ g).app 0) := by
    rcases hfg with hf | hg
    · have : Epi (f.app 0) := (NatTrans.epi_iff_epi_app f).mp hf 0
      exact hmon.le_comp_of_epi _ _
    · have : Mono (g.app 0) := (NatTrans.mono_iff_mono_app g).mp hg 0
      exact hmon.le_comp_of_mono _ _
  have h1 : max (ω (f.app 1)) (ω (g.app 1)) ≤ ω ((f ≫ g).app 1) := by
    rcases hfg with hf | hg
    · have : Epi (f.app 1) := (NatTrans.epi_iff_epi_app f).mp hf 1
      exact hmon.le_comp_of_epi _ _
    · have : Mono (g.app 1) := (NatTrans.mono_iff_mono_app g).mp hg 1
      exact hmon.le_comp_of_mono _ _
  refine max_le ?_ ?_
  · exact add_le_add (le_trans (le_max_left _ _) h0) (le_trans (le_max_left _ _) h1)
  · exact add_le_add (le_trans (le_max_right _ _) h0) (le_trans (le_max_right _ _) h1)

end FunctorCategories

end Valuation

section Prop28

variable (M : Type u) [Category.{v} M] [Abelian M]

/-- The direct sum functor `⨁ : (Discrete α ⥤ M) ⥤ M`. -/
def directSumFunctor (α : Type w) [Fintype α] : (Discrete α ⥤ M) ⥤ M :=
  have : HasFiniteBiproducts M := Abelian.hasFiniteBiproducts
  { obj := fun X ↦ ⨁ fun a : α ↦ X.obj ⟨a⟩
    map := fun {X Y} φ ↦ biproduct.map fun a : α ↦ φ.app ⟨a⟩
    map_id := fun X ↦ by
      ext j
      simp
    map_comp := fun {X Y Z} φ ψ ↦ by
      ext j
      simp }

/-- The cokernel functor `coker : (Fin 2 ⥤ M) ⥤ M`. -/
def arrowCokernelFunctor : (Fin 2 ⥤ M) ⥤ M where
  obj X := cokernel (X.map (homOfLE (Fin.zero_le 1)))
  map {X Y} φ := cokernel.map _ _ (φ.app 0) (φ.app 1) (φ.naturality (homOfLE (Fin.zero_le 1)))
  map_id X := by
    ext
    simp
  map_comp {X Y Z} φ ψ := by
    ext
    simp

variable {M}

private def biproductFinSuccIso {n : ℕ} (f : Fin (n + 1) → M)
    [HasBiproduct f] [HasBiproduct (fun i : Fin n ↦ f i.succ)] :
    (⨁ f) ≅ f 0 ⊞ (⨁ fun i : Fin n ↦ f i.succ) where
  hom := biproduct.desc (Fin.cases biprod.inl fun i ↦ biproduct.ι (fun j ↦ f j.succ) i ≫ biprod.inr)
  inv := biprod.desc (biproduct.ι f 0) (biproduct.desc fun i ↦ biproduct.ι f i.succ)
  hom_inv_id := by
    apply biproduct.hom_ext'
    intro k
    induction k using Fin.cases with
    | zero => simp
    | succ i => simp
  inv_hom_id := by
    apply biprod.hom_ext'
    · simp
    · apply biproduct.hom_ext'
      intro i
      simp

private lemma biproductFinSuccIso_natural {n : ℕ} {f g : Fin (n + 1) → M}
    (p : ∀ k, f k ⟶ g k)
    [HasBiproduct f] [HasBiproduct g]
    [HasBiproduct (fun i : Fin n ↦ f i.succ)] [HasBiproduct (fun i : Fin n ↦ g i.succ)] :
    biproduct.map p =
      (biproductFinSuccIso f).hom ≫
        biprod.map (p 0) (biproduct.map fun i : Fin n ↦ p i.succ) ≫
          (biproductFinSuccIso g).inv := by
  apply biproduct.hom_ext'
  intro k
  induction k using Fin.cases with
  | zero => simp [biproductFinSuccIso]
  | succ i => simp [biproductFinSuccIso]

private lemma map_biproduct_fin_le (ω : Valuation M) (hpo : ω.IsPushoutNonExpansive)
    (hcs : ω.IsCompSubadditive) :
    ∀ {n : ℕ} {X Y : Fin n → M} [HasBiproduct X] [HasBiproduct Y] (f : ∀ i : Fin n, X i ⟶ Y i),
      ω (biproduct.map f) ≤ ∑ i : Fin n, ω (f i)
  | 0, X, Y, _, _, f => by
    have h0X : IsZero (⨁ X) := ⟨fun Z ↦ ⟨⟨⟨0⟩, fun _ ↦ by ext i; exact Fin.elim0 i⟩⟩,
      fun Z ↦ ⟨⟨⟨0⟩, fun _ ↦ by ext i; exact Fin.elim0 i⟩⟩⟩
    have h0Y : IsZero (⨁ Y) := ⟨fun Z ↦ ⟨⟨⟨0⟩, fun _ ↦ by ext i; exact Fin.elim0 i⟩⟩,
      fun Z ↦ ⟨⟨⟨0⟩, fun _ ↦ by ext i; exact Fin.elim0 i⟩⟩⟩
    have hiso : IsIso (biproduct.map f) := ⟨0, h0X.eq_of_src _ _, h0Y.eq_of_src _ _⟩
    simp [ω.map_iso _ hiso]
  | n + 1, X, Y, _, _, f => by
    have : HasFiniteBiproducts M := Abelian.hasFiniteBiproducts
    rw [biproductFinSuccIso_natural f]
    rw [ω.map_eq_of_comp_iso_left (biproductFinSuccIso X) _ (fun u v ↦ hcs u v)]
    change ω (biprod.map (f 0) (biproduct.map fun i : Fin n ↦ f i.succ) ≫
      (biproductFinSuccIso Y).symm.hom) ≤ _
    rw [ω.map_eq_of_comp_iso_right _ (biproductFinSuccIso Y).symm (fun u v ↦ hcs u v)]
    calc
      ω (biprod.map (f 0) (biproduct.map fun i : Fin n ↦ f i.succ)) ≤
          ω (f 0) + ω (biproduct.map fun i : Fin n ↦ f i.succ) :=
        ω.map_biprod_le hpo hcs _ _
      _ ≤ ω (f 0) + ∑ i : Fin n, ω (f i.succ) :=
        add_le_add le_rfl (map_biproduct_fin_le ω hpo hcs fun i ↦ f i.succ)
      _ = ∑ i : Fin (n + 1), ω (f i) := (Fin.sum_univ_succ fun i ↦ ω (f i)).symm

private lemma eqToHom_comp_fam {α : Type w} {X Y : α → M} [HasBiproduct Y]
    (f : ∀ a, X a ⟶ Y a) {a b : α} (h : b = a) :
    eqToHom (congrArg X h.symm) ≫ f b ≫ biproduct.ι Y b = f a ≫ biproduct.ι Y a := by
  subst h
  simp

/-- Finite biproduct bound for push-out non-expansive, composition sub-additive valuations. -/
theorem Valuation.map_biproduct_le (ω : Valuation M) (hpo : ω.IsPushoutNonExpansive)
    (hcs : ω.IsCompSubadditive) {α : Type w} [Fintype α] {X Y : α → M}
    [HasBiproduct X] [HasBiproduct Y] (f : ∀ a : α, X a ⟶ Y a) :
    ω (biproduct.map f) ≤ ∑ a : α, ω (f a) := by
  have : HasFiniteBiproducts M := Abelian.hasFiniteBiproducts
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let isoX : (⨁ X) ≅ (⨁ fun i ↦ X (e i)) :=
    (biproduct.whiskerEquiv e (fun _ ↦ Iso.refl _)).symm
  let isoY : (⨁ fun i ↦ Y (e i)) ≅ (⨁ Y) :=
    biproduct.whiskerEquiv e (fun _ ↦ Iso.refl _)
  have hfac : biproduct.map f = isoX.hom ≫ biproduct.map (fun i ↦ f (e i)) ≫ isoY.hom := by
    apply biproduct.hom_ext'
    intro a
    have hι : biproduct.ι X a ≫ isoX.hom =
        eqToHom (congrArg X (e.apply_symm_apply a).symm) ≫
          biproduct.ι (fun i ↦ X (e i)) (e.symm a) := by
      simp [isoX]
    have hι' : biproduct.ι (fun i ↦ Y (e i)) (e.symm a) ≫ isoY.hom =
        biproduct.ι Y (e (e.symm a)) := by
      simp [isoY]
    rw [biproduct.ι_map, ← Category.assoc, hι, Category.assoc, biproduct.ι_map_assoc,
      hι', eqToHom_comp_fam f (e.apply_symm_apply a)]
  rw [hfac, ω.map_eq_of_comp_iso_left isoX _ (fun u v ↦ hcs u v),
    ω.map_eq_of_comp_iso_right _ isoY (fun u v ↦ hcs u v)]
  calc
    ω (biproduct.map fun i ↦ f (e i)) ≤ ∑ i : Fin (Fintype.card α), ω (f (e i)) :=
      map_biproduct_fin_le ω hpo hcs _
    _ = ∑ a : α, ω (f a) := Equiv.sum_comp e (fun a ↦ ω (f a))

/-- Proposition (`\label{tyjrytujt}` part 1): for a push-out non-expansive and composition
sub-additive valuation `ω`, the direct sum functor `⨁ : (Discrete α ⥤ M) ⥤ M` is 1-Lipschitz with
respect to `dist`. -/
theorem Valuation.dist_directSumFunctor_le (ω : Valuation M) (hpo : ω.IsPushoutNonExpansive)
    (hcs : ω.IsCompSubadditive) (α : Type w) [Fintype α] (X Y : Discrete α ⥤ M) :
    ω.dist ((directSumFunctor M α).obj X) ((directSumFunctor M α).obj Y) ≤
      (ω.pi α).dist X Y := by
  have : HasFiniteBiproducts M := Abelian.hasFiniteBiproducts
  refine Valuation.dist_map_le (directSumFunctor M α) (ω.pi α) ω (fun {A B} φ ↦ ?_) X Y
  exact ω.map_biproduct_le hpo hcs fun a ↦ φ.app ⟨a⟩

/-- Proposition (`\label{tyjrytujt}` part 2): for a push-out non-expansive and composition
sub-additive valuation `ω`, the cokernel functor `coker : (Fin 2 ⥤ M) ⥤ M` is 1-Lipschitz with
respect to `dist`. -/
theorem Valuation.dist_arrowCokernelFunctor_le (ω : Valuation M) (hpo : ω.IsPushoutNonExpansive)
    (hcs : ω.IsCompSubadditive) (X Y : Fin 2 ⥤ M) :
    ω.dist ((arrowCokernelFunctor M).obj X) ((arrowCokernelFunctor M).obj Y) ≤
      ω.arrow.dist X Y := by
  refine Valuation.dist_map_le (arrowCokernelFunctor M) ω.arrow ω (fun {A B} φ ↦ ?_) X Y
  exact ω.map_cokernel_le hpo hcs (φ.naturality (homOfLE (Fin.zero_le 1)))

end Prop28

end Papers.arxiv_2608_14915

end
