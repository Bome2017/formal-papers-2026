module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew S. Scott, "Convexity from order: a
   theory of faces and generalized separation", arXiv:2609.05775,
   https://arxiv.org/abs/2609.05775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.PiLex
public import Papers.arxiv_2609_05775.Dehomogenization
public import Papers.arxiv_2609_05775.JointSupportingSubspace
public import Papers.arxiv_2609_05775.Separation

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Bilateral Facial Reduction and Lexicographic Characterization of Faces

This module formalizes lexicographic products of oriented linear and affine maps, the linear and
affine separation alternative lemmas, the bilateral facial reduction procedure, and the
lexicographic characterization of convex faces in finite-dimensional real vector spaces, following
Section 6.3 and the Appendix of Matthew S. Scott's *Convexity from order: a theory of faces and
generalized separation* (`arXiv:2609.05775`). All results are proved under standard Lean axioms.

## Main declarations

- **Lexicographic products and ordered-module compatibility**: `lexProdLinear`, `lexProdAffine`,
  `isOrderedModule_lexProd`, `isOrderedModule_lexPi`, `lexProd_nonneg_iff`,
  `lexProd_assoc_nonneg_iff`, `lexPiAffine`.
- **Linear and affine separation alternatives**:
  `alternatives_for_a_separating_linear_oriented_map`,
  `disjoint_of_strict_affine_sep`, `alternatives_for_a_separating_affine_oriented_map`.
- **Bilateral facial reduction and lexicographic faces**:
  `bilateral_facial_reduction_with_lexicographic_products`,
  `lexicographic_characterization_of_faces`.
- **Non-vacuity witnesses on `Fin 2 → ℝ`**: `facialReduction_vertex_witness` (2-step face
  exposure terminating at `k = 2, m = 3` on `{Pi.single 0 1}` of `unitTriangle`) and
  `facialReduction_strict_sep_witness` (1-step strict separation on `{Pi.single 0 2}`).

## Source correspondence

- `\label{loc:lexicographic_product_of_oriented_maps.statement}`: `lexProdLinear`, `lexProdAffine`,
  `isOrderedModule_lexProd`, `isOrderedModule_lexPi`, `lexProd_nonneg_iff`,
  `lexProd_assoc_nonneg_iff`, `lexPiAffine`.
- `\label{loc:alternatives_for_a_separating_linear_oriented_map.statement}`:
  `alternatives_for_a_separating_linear_oriented_map`.
- `\label{loc:alternatives_for_a_separating_affine_oriented_map.statement}`:
  `disjoint_of_strict_affine_sep`, `alternatives_for_a_separating_affine_oriented_map`.
- `\label{loc:bilateral_facial_reduction_with_lexicographic_products.statement}`:
  `bilateral_facial_reduction_with_lexicographic_products`.
- `\label{loc:lexicographic_characterization_of_faces.statement}`:
  `lexicographic_characterization_of_faces`.

## Formalization notes

- In Theorem 6.8 (`\label{loc:bilateral_facial_reduction_with_lexicographic_products.statement}`),
  the 1-indexed loop counter `m` starts at `m = 1` with `φ₀ : X → {0}` and terminates at
  `m = k + 1` after adding `k ≤ Module.finrank ℝ X` affine functionals, so the sharp bound is
  `m ≤ Module.finrank ℝ X + 1` rather than `m ≤ Module.finrank ℝ X`.
-/

@[expose] public section

namespace Papers.arxiv_2609_05775

open scoped Pointwise

universe u

section LexicographicProducts

/-- Lexicographic product `φ₁ ⋊ φ₂ : W →ₗ[ℝ] Y₁ ×ₗ Y₂` of two real linear maps. -/
def lexProdLinear {W Y₁ Y₂ : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (φ₁ : W →ₗ[ℝ] Y₁) (φ₂ : W →ₗ[ℝ] Y₂) : W →ₗ[ℝ] Y₁ ×ₗ Y₂ where
  toFun w := toLex (φ₁ w, φ₂ w)
  map_add' w₁ w₂ := by
    apply ofLex.injective
    ext <;> simp
  map_smul' r w := by
    apply ofLex.injective
    ext <;> simp

/-- Definitional unfolding of `lexProdLinear`. -/
theorem lexProdLinear_def {W Y₁ Y₂ : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (φ₁ : W →ₗ[ℝ] Y₁) (φ₂ : W →ₗ[ℝ] Y₂) :
    (lexProdLinear φ₁ φ₂ : W → Y₁ ×ₗ Y₂) = fun w => toLex (φ₁ w, φ₂ w) := rfl

/-- Evaluation of `lexProdLinear`. -/
@[simp]
theorem lexProdLinear_apply {W Y₁ Y₂ : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (φ₁ : W →ₗ[ℝ] Y₁) (φ₂ : W →ₗ[ℝ] Y₂) (w : W) :
    lexProdLinear φ₁ φ₂ w = toLex (φ₁ w, φ₂ w) := rfl

/-- Underlying pair of `lexProdLinear φ₁ φ₂ w`. -/
theorem ofLex_lexProdLinear_apply {W Y₁ Y₂ : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (φ₁ : W →ₗ[ℝ] Y₁) (φ₂ : W →ₗ[ℝ] Y₂) (w : W) :
    ofLex (lexProdLinear φ₁ φ₂ w) = (φ₁ w, φ₂ w) := rfl

/-- Kernel of `lexProdLinear φ₁ φ₂` equals the intersection `ker φ₁ ⊓ ker φ₂`. -/
theorem ker_lexProdLinear {W Y₁ Y₂ : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (φ₁ : W →ₗ[ℝ] Y₁) (φ₂ : W →ₗ[ℝ] Y₂) :
    LinearMap.ker (lexProdLinear φ₁ φ₂) = LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ := by
  ext w
  simp only [LinearMap.mem_ker, lexProdLinear_apply, Submodule.mem_inf]
  rw [← ofLex_inj, ofLex_toLex, ofLex_zero, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

/-- Lexicographic product `f₁ ⋊ f₂ : X →ᵃ[ℝ] Y₁ ×ₗ Y₂` of two real affine maps. -/
def lexProdAffine {X Y₁ Y₂ : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (f₁ : X →ᵃ[ℝ] Y₁) (f₂ : X →ᵃ[ℝ] Y₂) : X →ᵃ[ℝ] Y₁ ×ₗ Y₂ where
  toFun x := toLex (f₁ x, f₂ x)
  linear := lexProdLinear f₁.linear f₂.linear
  map_vadd' p v := by
    rw [vadd_eq_add, vadd_eq_add, lexProdLinear_apply, ← toLex_add]
    exact congrArg toLex (Prod.ext
      (by simpa [vadd_eq_add] using f₁.map_vadd p v)
      (by simpa [vadd_eq_add] using f₂.map_vadd p v))

/-- Definitional unfolding of `lexProdAffine`. -/
theorem lexProdAffine_def {X Y₁ Y₂ : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (f₁ : X →ᵃ[ℝ] Y₁) (f₂ : X →ᵃ[ℝ] Y₂) :
    (lexProdAffine f₁ f₂ : X → Y₁ ×ₗ Y₂) = fun x => toLex (f₁ x, f₂ x) := rfl

/-- Evaluation of `lexProdAffine`. -/
@[simp]
theorem lexProdAffine_apply {X Y₁ Y₂ : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (f₁ : X →ᵃ[ℝ] Y₁) (f₂ : X →ᵃ[ℝ] Y₂) (x : X) :
    lexProdAffine f₁ f₂ x = toLex (f₁ x, f₂ x) := rfl

/-- The linear part of `lexProdAffine f₁ f₂` is `lexProdLinear f₁.linear f₂.linear`. -/
@[simp]
theorem lexProdAffine_linear {X Y₁ Y₂ : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (f₁ : X →ᵃ[ℝ] Y₁) (f₂ : X →ᵃ[ℝ] Y₂) :
    (lexProdAffine f₁ f₂).linear = lexProdLinear f₁.linear f₂.linear := rfl

/-- Zero preimage of `lexProdAffine f₁ f₂` equals `f₁ ⁻¹' {0} ∩ f₂ ⁻¹' {0}`. -/
theorem preimage_lexProdAffine_zero {X Y₁ Y₂ : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (f₁ : X →ᵃ[ℝ] Y₁) (f₂ : X →ᵃ[ℝ] Y₂) :
    lexProdAffine f₁ f₂ ⁻¹' {0} = f₁ ⁻¹' {0} ∩ f₂ ⁻¹' {0} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, lexProdAffine_apply]
  rw [← ofLex_inj, ofLex_toLex, ofLex_zero, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

/-- Kernel flat `AffineSubspace.comap (lexProdAffine f₁ f₂) {0}` equals the infimum of the
individual kernel flats. -/
theorem comap_lexProdAffine_zero {X Y₁ Y₂ : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (f₁ : X →ᵃ[ℝ] Y₁) (f₂ : X →ᵃ[ℝ] Y₂) :
    AffineSubspace.comap (lexProdAffine f₁ f₂) ({0} : AffineSubspace ℝ (Y₁ ×ₗ Y₂)) =
      AffineSubspace.comap f₁ ({0} : AffineSubspace ℝ Y₁) ⊓
        AffineSubspace.comap f₂ ({0} : AffineSubspace ℝ Y₂) := by
  apply SetLike.coe_injective
  exact preimage_lexProdAffine_zero f₁ f₂

/-- Homogenizing `lexProdAffine f₁ f₂` acts coordinatewise as `lexProdLinear`. -/
theorem homogLinearMapEquiv_lexProdAffine {X Y₁ Y₂ : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (f₁ : X →ᵃ[ℝ] Y₁) (f₂ : X →ᵃ[ℝ] Y₂) :
    homogLinearMapEquiv (lexProdAffine f₁ f₂) =
      lexProdLinear (homogLinearMapEquiv f₁) (homogLinearMapEquiv f₂) := by
  apply LinearMap.ext
  intro z
  apply ofLex.injective
  rw [homogLinearMapEquiv_apply, lexProdAffine_apply, lexProdAffine_apply,
    ofLex_lexProdLinear_apply, homogLinearMapEquiv_apply, homogLinearMapEquiv_apply]
  ext <;> simp

/-- Nonnegativity of scalar multiples transfers to lexicographic products `Y₁ ×ₗ Y₂` of ordered
real vector spaces (proved as a theorem rather than a global instance). -/
theorem isOrderedModule_lexProd {Y₁ Y₂ : Type*}
    [AddCommGroup Y₁] [Module ℝ Y₁] [PartialOrder Y₁] [IsOrderedAddMonoid Y₁]
    [IsOrderedModule ℝ Y₁]
    [AddCommGroup Y₂] [Module ℝ Y₂] [PartialOrder Y₂] [IsOrderedAddMonoid Y₂]
    [IsOrderedModule ℝ Y₂] :
    IsOrderedModule ℝ (Y₁ ×ₗ Y₂) := by
  refine IsOrderedModule.of_smul_nonneg fun r hr y hy => ?_
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · rw [Prod.Lex.le_iff] at hy ⊢
    change (0 : Y₁) < r • (ofLex y).1 ∨ (0 : Y₁) = r • (ofLex y).1 ∧ (0 : Y₂) ≤ r • (ofLex y).2
    rcases hy with h1 | ⟨h1, h2⟩
    · refine Or.inl (lt_of_le_of_ne (smul_nonneg hrpos.le h1.le) ?_)
      intro hzero
      have hinv : (ofLex y).1 = r⁻¹ • (r • (ofLex y).1) := by
        rw [smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
      rw [← hzero, smul_zero] at hinv
      exact h1.ne hinv.symm
    · have h1' : (ofLex y).1 = 0 := h1.symm
      exact Or.inr ⟨by rw [h1', smul_zero], smul_nonneg hrpos.le h2⟩

/-- Characterization of nonnegativity in `Y₁ ×ₗ Y₂` matching
`((Y₁₊ \ {0}) × Y₂) ∪ ({0} × Y₂₊)`. -/
theorem lexProd_nonneg_iff {Y₁ Y₂ : Type*}
    [AddCommGroup Y₁] [PartialOrder Y₁] [AddCommGroup Y₂] [LE Y₂]
    (y₁ : Y₁) (y₂ : Y₂) :
    (0 : Y₁ ×ₗ Y₂) ≤ toLex (y₁, y₂) ↔ (0 ≤ y₁ ∧ y₁ ≠ 0) ∨ (y₁ = 0 ∧ 0 ≤ y₂) := by
  have hzero : (0 : Y₁ ×ₗ Y₂) = toLex ((0 : Y₁), (0 : Y₂)) := rfl
  rw [hzero, Prod.Lex.toLex_le_toLex]
  simp only [lt_iff_le_and_ne]
  exact or_congr (and_congr_right fun _ => ne_comm) (and_congr_left fun _ => eq_comm)

/-- Order comparison on `lexProdLinear`. -/
theorem lexProdLinear_le_iff {W Y₁ Y₂ : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y₁] [Module ℝ Y₁] [LT Y₁]
    [AddCommGroup Y₂] [Module ℝ Y₂] [LE Y₂]
    (φ₁ : W →ₗ[ℝ] Y₁) (φ₂ : W →ₗ[ℝ] Y₂) (u v : W) :
    lexProdLinear φ₁ φ₂ u ≤ lexProdLinear φ₁ φ₂ v ↔
      φ₁ u < φ₁ v ∨ (φ₁ u = φ₁ v ∧ φ₂ u ≤ φ₂ v) := by
  rw [lexProdLinear_apply, lexProdLinear_apply, Prod.Lex.toLex_le_toLex]

/-- Order comparison on `lexProdAffine`. -/
theorem lexProdAffine_le_iff {X Y₁ Y₂ : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y₁] [Module ℝ Y₁] [LT Y₁]
    [AddCommGroup Y₂] [Module ℝ Y₂] [LE Y₂]
    (f₁ : X →ᵃ[ℝ] Y₁) (f₂ : X →ᵃ[ℝ] Y₂) (u v : X) :
    lexProdAffine f₁ f₂ u ≤ lexProdAffine f₁ f₂ v ↔
      f₁ u < f₁ v ∨ (f₁ u = f₁ v ∧ f₂ u ≤ f₂ v) := by
  rw [lexProdAffine_apply, lexProdAffine_apply, Prod.Lex.toLex_le_toLex]

/-- Associativity of positivity across nested lexicographic products `(Y₁ ×ₗ Y₂) ×ₗ Y₃` and
`Y₁ ×ₗ (Y₂ ×ₗ Y₃)`. -/
theorem lexProd_assoc_nonneg_iff {Y₁ Y₂ Y₃ : Type*}
    [AddCommGroup Y₁] [PartialOrder Y₁]
    [AddCommGroup Y₂] [PartialOrder Y₂]
    [AddCommGroup Y₃] [PartialOrder Y₃]
    (y₁ : Y₁) (y₂ : Y₂) (y₃ : Y₃) :
    ((0 : (Y₁ ×ₗ Y₂) ×ₗ Y₃) ≤ toLex (toLex (y₁, y₂), y₃) ↔
      (0 ≤ y₁ ∧ y₁ ≠ 0) ∨ (y₁ = 0 ∧ 0 ≤ y₂ ∧ y₂ ≠ 0) ∨ (y₁ = 0 ∧ y₂ = 0 ∧ 0 ≤ y₃)) ∧
    ((0 : Y₁ ×ₗ (Y₂ ×ₗ Y₃)) ≤ toLex (y₁, toLex (y₂, y₃)) ↔
      (0 ≤ y₁ ∧ y₁ ≠ 0) ∨ (y₁ = 0 ∧ 0 ≤ y₂ ∧ y₂ ≠ 0) ∨ (y₁ = 0 ∧ y₂ = 0 ∧ 0 ≤ y₃)) := by
  constructor
  · rw [lexProd_nonneg_iff (toLex (y₁, y₂)) y₃]
    have hlt : (0 : Y₁ ×ₗ Y₂) ≤ toLex (y₁, y₂) ∧ toLex (y₁, y₂) ≠ 0 ↔
        (0 ≤ y₁ ∧ y₁ ≠ 0) ∨ (y₁ = 0 ∧ 0 ≤ y₂ ∧ y₂ ≠ 0) := by
      rw [lexProd_nonneg_iff]
      have hne : toLex (y₁, y₂) ≠ 0 ↔ y₁ ≠ 0 ∨ y₂ ≠ 0 := by
        rw [ne_eq, ← ofLex_inj, ofLex_toLex, ofLex_zero, Prod.ext_iff, Prod.fst_zero,
          Prod.snd_zero, not_and_or]
      rw [hne]
      tauto
    have heq : toLex (y₁, y₂) = (0 : Y₁ ×ₗ Y₂) ↔ y₁ = 0 ∧ y₂ = 0 := by
      rw [← ofLex_inj, ofLex_toLex, ofLex_zero, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    rw [hlt, heq]
    tauto
  · rw [lexProd_nonneg_iff y₁ (toLex (y₂, y₃)), lexProd_nonneg_iff y₂ y₃]
    tauto

/-- Associativity of nonnegativity for three-fold lexicographic products of affine maps. -/
theorem lexProdAffine_assoc_nonneg_iff {X Y₁ Y₂ Y₃ : Type*}
    [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y₁] [Module ℝ Y₁] [PartialOrder Y₁]
    [AddCommGroup Y₂] [Module ℝ Y₂] [PartialOrder Y₂]
    [AddCommGroup Y₃] [Module ℝ Y₃] [PartialOrder Y₃]
    (f₁ : X →ᵃ[ℝ] Y₁) (f₂ : X →ᵃ[ℝ] Y₂) (f₃ : X →ᵃ[ℝ] Y₃) (x : X) :
    (0 ≤ lexProdAffine (lexProdAffine f₁ f₂) f₃ x ↔
      0 ≤ lexProdAffine f₁ (lexProdAffine f₂ f₃) x) ∧
    (0 ≤ lexProdAffine (lexProdAffine f₁ f₂) f₃ x ↔
      (0 ≤ f₁ x ∧ f₁ x ≠ 0) ∨ (f₁ x = 0 ∧ 0 ≤ f₂ x ∧ f₂ x ≠ 0) ∨
        (f₁ x = 0 ∧ f₂ x = 0 ∧ 0 ≤ f₃ x)) := by
  have h := lexProd_assoc_nonneg_iff (f₁ x) (f₂ x) (f₃ x)
  change (0 ≤ toLex (toLex (f₁ x, f₂ x), f₃ x) ↔ 0 ≤ toLex (f₁ x, toLex (f₂ x, f₃ x))) ∧
    (0 ≤ toLex (toLex (f₁ x, f₂ x), f₃ x) ↔ _)
  exact ⟨h.1.trans h.2.symm, h.1⟩

/-- Real scalar multiplication preserves nonnegativity in `Lex (Fin k → ℝ)` (proved as a theorem
rather than a global instance). -/
theorem isOrderedModule_lexPi (k : ℕ) : IsOrderedModule ℝ (Lex (Fin k → ℝ)) := by
  refine IsOrderedModule.of_smul_nonneg fun r hr y hy => ?_
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · rw [le_iff_lt_or_eq] at hy
    rcases hy with hlt | heq
    · obtain ⟨i, hi_eq, hi_lt⟩ := hlt
      refine le_of_lt ⟨i, fun j hj => ?_, ?_⟩
      · have h0 : (0 : ℝ) = (ofLex y) j := hi_eq j hj
        change (0 : ℝ) = r * (ofLex y) j
        rw [← h0, mul_zero]
      · exact mul_pos hrpos hi_lt
    · rw [← heq, smul_zero]

/-- Multi-coordinate affine lexicographic map `X →ᵃ[ℝ] Lex (Fin k → ℝ)` assembled from `k`
real affine functionals. -/
def lexPiAffine {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    (ψs : Fin k → (X →ᵃ[ℝ] ℝ)) : X →ᵃ[ℝ] Lex (Fin k → ℝ) where
  toFun x := toLex (fun i => ψs i x)
  linear :=
    { toFun := fun v => toLex (fun i => (ψs i).linear v)
      map_add' := fun v₁ v₂ => by
        rw [← toLex_add]
        exact congrArg toLex (funext fun i => map_add (ψs i).linear v₁ v₂)
      map_smul' := fun r v => by
        rw [RingHom.id_apply, ← toLex_smul]
        exact congrArg toLex (funext fun i => map_smul (ψs i).linear r v) }
  map_vadd' p v := by
    rw [vadd_eq_add, vadd_eq_add]
    change toLex (fun i => (ψs i) (v + p)) =
      toLex (fun i => (ψs i).linear v) + toLex (fun i => (ψs i) p)
    rw [← toLex_add]
    exact congrArg toLex (funext fun i => by simpa [vadd_eq_add] using (ψs i).map_vadd p v)

/-- Definitional unfolding of `lexPiAffine`. -/
theorem lexPiAffine_def {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    (ψs : Fin k → (X →ᵃ[ℝ] ℝ)) :
    (lexPiAffine ψs : X → Lex (Fin k → ℝ)) = fun x => toLex (fun i => ψs i x) := rfl

/-- Evaluation of `lexPiAffine`. -/
@[simp]
theorem lexPiAffine_apply {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    (ψs : Fin k → (X →ᵃ[ℝ] ℝ)) (x : X) :
    lexPiAffine ψs x = toLex (fun i => ψs i x) := rfl

/-- The `0`-coordinate lexicographic map vanishes identically. -/
theorem lexPiAffine_finZero_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (ψs : Fin 0 → (X →ᵃ[ℝ] ℝ)) (x : X) :
    lexPiAffine ψs x = 0 := by
  apply ofLex.injective
  ext i
  exact Fin.elim0 i

/-- Zero preimage of `lexPiAffine ψs` equals the intersection of the zero preimages of the
component functionals. -/
theorem preimage_lexPiAffine_zero {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    (ψs : Fin k → (X →ᵃ[ℝ] ℝ)) :
    lexPiAffine ψs ⁻¹' {0} = ⋂ i : Fin k, ψs i ⁻¹' {0} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, lexPiAffine_apply]
  rw [← ofLex_inj, ofLex_toLex, ofLex_zero, funext_iff]
  rfl

private theorem toLex_snoc_le_iff {k : ℕ} (u₁ u₂ : Fin k → ℝ) (a₁ a₂ : ℝ) :
    toLex (Fin.snoc (α := fun _ => ℝ) u₁ a₁) ≤
        toLex (Fin.snoc (α := fun _ => ℝ) u₂ a₂) ↔
      toLex (toLex u₁, a₁) ≤ toLex (toLex u₂, a₂) := by
  rw [Prod.Lex.toLex_le_toLex]
  constructor
  · intro h
    rw [le_iff_lt_or_eq] at h
    rcases h with ⟨i, hi_eq, hi_lt⟩ | heq
    · induction i using Fin.lastCases with
      | last =>
        refine Or.inr ⟨?_, ?_⟩
        · apply ofLex.injective
          ext j
          simpa [Fin.snoc_castSucc] using hi_eq j.castSucc (Fin.castSucc_lt_last j)
        · simpa [Fin.snoc_last] using hi_lt.le
      | cast j =>
        refine Or.inl ⟨j, fun m hm => ?_, ?_⟩
        · simpa [Fin.snoc_castSucc] using hi_eq m.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hm)
        · simpa [Fin.snoc_castSucc] using hi_lt
    · refine Or.inr ⟨?_, ?_⟩
      · apply ofLex.injective
        ext j
        have h' := congrFun (congrArg ofLex heq) j.castSucc
        simpa [Fin.snoc_castSucc] using h'
      · have h' := congrFun (congrArg ofLex heq) (Fin.last k)
        simpa [Fin.snoc_last] using h'.le
  · rintro (⟨j, hj_eq, hj_lt⟩ | ⟨heq, ha⟩)
    · refine le_of_lt ⟨j.castSucc, fun m hm => ?_, ?_⟩
      · induction m using Fin.lastCases with
        | last => exact absurd hm (not_lt_of_ge (Fin.le_last _))
        | cast m' =>
          have hm' : m' < j := Fin.castSucc_lt_castSucc_iff.mp hm
          simpa [Fin.snoc_castSucc] using hj_eq m' hm'
      · simpa [Fin.snoc_castSucc] using hj_lt
    · have hprefix : ∀ j : Fin k, u₁ j = u₂ j :=
        fun j => congrFun (congrArg ofLex heq) j
      rcases eq_or_lt_of_le ha with haeq | halt
      · refine le_of_eq (ofLex.injective (funext fun m => ?_))
        induction m using Fin.lastCases with
        | last => simpa [Fin.snoc_last] using haeq
        | cast j => simpa [Fin.snoc_castSucc] using hprefix j
      · refine le_of_lt ⟨Fin.last k, fun m hm => ?_, ?_⟩
        · induction m using Fin.lastCases with
          | last => exact absurd hm (lt_irrefl _)
          | cast j => simpa [Fin.snoc_castSucc] using hprefix j
        · simpa [Fin.snoc_last] using halt

private theorem snoc_eval_eq {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    (ψs : Fin k → (X →ᵃ[ℝ] ℝ)) (ψ : X →ᵃ[ℝ] ℝ) (x : X) :
    (fun i : Fin (k + 1) => Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ i x) =
      Fin.snoc (α := fun _ => ℝ) (fun j => ψs j x) (ψ x) := by
  ext m
  induction m using Fin.lastCases <;> simp

private theorem snoc_zero_eq {k : ℕ} :
    Fin.snoc (α := fun _ => ℝ) (fun _ : Fin k => (0 : ℝ)) (0 : ℝ) =
      (0 : Fin (k + 1) → ℝ) := by
  ext m
  induction m using Fin.lastCases <;> simp

/-- Order comparison on `lexPiAffine (Fin.snoc ψs ψ)` agrees with `lexProdAffine`. -/
theorem lexPiAffine_snoc_le_iff {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    (ψs : Fin k → (X →ᵃ[ℝ] ℝ)) (ψ : X →ᵃ[ℝ] ℝ) (x y : X) :
    lexPiAffine (Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ) x ≤
        lexPiAffine (Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ) y ↔
      lexProdAffine (lexPiAffine ψs) ψ x ≤ lexProdAffine (lexPiAffine ψs) ψ y := by
  rw [lexPiAffine_apply, lexPiAffine_apply, snoc_eval_eq, snoc_eval_eq]
  change toLex (Fin.snoc (α := fun _ => ℝ) (fun j => ψs j x) (ψ x)) ≤
      toLex (Fin.snoc (α := fun _ => ℝ) (fun j => ψs j y) (ψ y)) ↔
    toLex (toLex (fun j => ψs j x), ψ x) ≤ toLex (toLex (fun j => ψs j y), ψ y)
  exact toLex_snoc_le_iff (fun j => ψs j x) (fun j => ψs j y) (ψ x) (ψ y)

/-- Separation is preserved between `lexProdAffine (lexPiAffine ψs) ψ` and
`lexPiAffine (Fin.snoc ψs ψ)`. -/
theorem separatesAffine_lexPiAffine_snoc_iff {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    {C D : Set X} (ψs : Fin k → (X →ᵃ[ℝ] ℝ)) (ψ : X →ᵃ[ℝ] ℝ) :
    SeparatesAffine C D (lexPiAffine (Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ)) ↔
      SeparatesAffine C D (lexProdAffine (lexPiAffine ψs) ψ) := by
  simp only [separatesAffine_iff]
  have hnonpos : ∀ d : X,
      lexPiAffine (Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ) d ≤ 0 ↔
        lexProdAffine (lexPiAffine ψs) ψ d ≤ 0 := fun d => by
    have h0 : (0 : Lex (Fin (k + 1) → ℝ)) =
        toLex (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin k => (0 : ℝ)) 0) :=
      congrArg toLex snoc_zero_eq.symm
    have h0p : (0 : Lex (Fin k → ℝ) ×ₗ ℝ) = toLex (toLex (fun _ : Fin k => (0 : ℝ)), 0) := rfl
    rw [lexPiAffine_apply, snoc_eval_eq, h0, lexProdAffine_apply, lexPiAffine_apply, h0p]
    exact toLex_snoc_le_iff (fun j => ψs j d) (fun _ => 0) (ψ d) 0
  have hnonneg : ∀ c : X,
      0 ≤ lexPiAffine (Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ) c ↔
        0 ≤ lexProdAffine (lexPiAffine ψs) ψ c := fun c => by
    have h0 : (0 : Lex (Fin (k + 1) → ℝ)) =
        toLex (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin k => (0 : ℝ)) 0) :=
      congrArg toLex snoc_zero_eq.symm
    have h0p : (0 : Lex (Fin k → ℝ) ×ₗ ℝ) = toLex (toLex (fun _ : Fin k => (0 : ℝ)), 0) := rfl
    rw [lexPiAffine_apply, snoc_eval_eq, h0, lexProdAffine_apply, lexPiAffine_apply, h0p]
    exact toLex_snoc_le_iff (fun _ => 0) (fun j => ψs j c) 0 (ψ c)
  simp_rw [hnonpos, hnonneg]

/-- Kernel flat of `lexPiAffine (Fin.snoc ψs ψ)` equals the infimum of the kernel flats of
`lexPiAffine ψs` and `ψ`. -/
theorem comap_lexPiAffine_snoc_zero {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    (ψs : Fin k → (X →ᵃ[ℝ] ℝ)) (ψ : X →ᵃ[ℝ] ℝ) :
    AffineSubspace.comap (lexPiAffine (Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ))
        ({0} : AffineSubspace ℝ (Lex (Fin (k + 1) → ℝ))) =
      AffineSubspace.comap (lexPiAffine ψs) ({0} : AffineSubspace ℝ (Lex (Fin k → ℝ))) ⊓
        AffineSubspace.comap ψ ({0} : AffineSubspace ℝ ℝ) := by
  apply SetLike.coe_injective
  ext x
  simp only [AffineSubspace.coe_inf, AffineSubspace.coe_comap, AffineSubspace.coe_singleton,
    Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, lexPiAffine_apply]
  rw [← ofLex_inj, ofLex_toLex, ofLex_zero, funext_iff]
  rw [← ofLex_inj, ofLex_toLex, ofLex_zero, funext_iff]
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · simpa [Fin.snoc_castSucc] using h j.castSucc
    · simpa [Fin.snoc_last] using h (Fin.last k)
  · rintro ⟨h1, h2⟩ m
    induction m using Fin.lastCases with
    | last => simpa [Fin.snoc_last] using h2
    | cast j => simpa [Fin.snoc_castSucc] using h1 j

end LexicographicProducts

section Alternatives

private lemma exists_nonzero_functional_on_cone_complement
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (P : PointedCone ℝ Z) (hPlin : P.lineal ≠ ⊤) :
    ∃ ψZ : Z →ₗ[ℝ] ℝ, ψZ ≠ 0 ∧ ∀ p ∈ P, 0 ≤ ψZ p := by
  classical
  by_cases hspan : Submodule.span ℝ (P : Set Z) = ⊤
  · let d := Module.finrank ℝ Z
    let e : Z ≃ₗ[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ Z).equivFun
    let Pmap : PointedCone ℝ (Fin d → ℝ) := P.map (e : Z →ₗ[ℝ] (Fin d → ℝ))
    have hPconv : Convex ℝ (Pmap : Set (Fin d → ℝ)) := Pmap.convex
    have hspanA : Submodule.span ℝ (Pmap : Set (Fin d → ℝ)) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hyZ : e.symm y ∈ Submodule.span ℝ (P : Set Z) := by
        rw [hspan]
        exact Submodule.mem_top
      have hmap : (Submodule.span ℝ (P : Set Z)).map (e : Z →ₗ[ℝ] (Fin d → ℝ)) =
          Submodule.span ℝ (Pmap : Set (Fin d → ℝ)) := by
        rw [Submodule.map_span]
        rfl
      rw [← hmap]
      exact ⟨e.symm y, hyZ, e.apply_symm_apply y⟩
    have haff : affineSpan ℝ (Pmap : Set (Fin d → ℝ)) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have h0aff : (0 : Fin d → ℝ) ∈ affineSpan ℝ (Pmap : Set (Fin d → ℝ)) :=
        subset_affineSpan ℝ _ Pmap.zero_mem
      have hdir : Submodule.span ℝ (Pmap : Set (Fin d → ℝ)) ≤
          (affineSpan ℝ (Pmap : Set (Fin d → ℝ))).direction := by
        rw [Submodule.span_le]
        intro a ha
        have hv : a -ᵥ (0 : Fin d → ℝ) ∈ (affineSpan ℝ (Pmap : Set (Fin d → ℝ))).direction :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ha) h0aff
        simpa [vsub_eq_sub] using hv
      rw [hspanA, top_le_iff] at hdir
      have hy_dir : y -ᵥ (0 : Fin d → ℝ) ∈ (affineSpan ℝ (Pmap : Set (Fin d → ℝ))).direction := by
        rw [hdir]
        exact Submodule.mem_top
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem h0aff y).1 hy_dir
    have hPint : (interior (Pmap : Set (Fin d → ℝ))).Nonempty :=
      (Convex.interior_nonempty_iff_affineSpan_eq_top hPconv).2 haff
    have hex : ∃ z : Z, z ∉ P.lineal := by
      by_contra h
      push Not at h
      exact hPlin (eq_top_iff.2 fun z _ => h z)
    obtain ⟨z, hz⟩ := hex
    rw [PointedCone.mem_lineal, not_and] at hz
    let w : Z := if z ∈ P then -z else z
    have hwP : w ∉ P := by
      by_cases hzP : z ∈ P
      · simp only [w, ite_eq_left_iff.mpr (fun hnot => absurd hzP hnot)]
        exact hz hzP
      · simp only [w, ite_eq_right_iff.mpr (fun hmem => absurd hmem hzP)]
        exact hzP
    have hew_not_mem : e w ∉ (Pmap : Set (Fin d → ℝ)) := by
      rintro ⟨p, hpP, hpe⟩
      exact hwP ((e.injective hpe) ▸ hpP)
    have hew_not_int : e w ∉ interior (Pmap : Set (Fin d → ℝ)) :=
      fun h => hew_not_mem (interior_subset h)
    obtain ⟨g, hg0, hgle⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hPconv hew_not_int hPint
    have hgnonpos : ∀ a ∈ (Pmap : Set (Fin d → ℝ)), g a ≤ 0 := by
      intro a ha
      by_contra hpos
      push Not at hpos
      let r : ℝ := (max (g (e w)) 0 + 1) / g a
      have hr : 0 < r := div_pos (add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one) hpos
      have hra : r • a ∈ (Pmap : Set (Fin d → ℝ)) := Pmap.smul_mem hr.le ha
      have hbound := hgle (r • a) hra
      rw [map_smul, smul_eq_mul] at hbound
      have hcalc : r * g a = max (g (e w)) 0 + 1 := by
        dsimp [r]
        exact div_mul_cancel₀ _ hpos.ne'
      rw [hcalc] at hbound
      linarith [le_max_left (g (e w)) 0]
    let gLin : (Fin d → ℝ) →ₗ[ℝ] ℝ := (g : (Fin d → ℝ) →L[ℝ] ℝ).toLinearMap
    refine ⟨(-gLin).comp (e : Z →ₗ[ℝ] (Fin d → ℝ)), ?_, ?_⟩
    · intro hzero
      apply hg0
      ext y
      have h1 := congrArg (fun f : Z →ₗ[ℝ] ℝ => f (e.symm y)) hzero
      simp only [LinearMap.comp_apply, LinearMap.neg_apply,
        LinearMap.zero_apply, neg_eq_zero] at h1
      change g (e (e.symm y)) = 0 at h1
      rw [e.apply_symm_apply] at h1
      exact h1
    · intro p hpP
      have hga : g (e p) ≤ 0 := hgnonpos (e p) ⟨p, hpP, rfl⟩
      change 0 ≤ -g (e p)
      exact neg_nonneg.mpr hga
  · let S := Submodule.span ℝ (P : Set Z)
    have hnt : Nontrivial (Z ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hspan
    have hpos : 0 < Module.finrank ℝ (Z ⧸ S) := Module.finrank_pos
    let b := Module.finBasis ℝ (Z ⧸ S)
    let i₀ : Fin (Module.finrank ℝ (Z ⧸ S)) := ⟨0, hpos⟩
    let ψZ : Z →ₗ[ℝ] ℝ := (b.coord i₀).comp S.mkQ
    refine ⟨ψZ, ?_, ?_⟩
    · intro hzero
      obtain ⟨z, hz⟩ := Submodule.mkQ_surjective S (b i₀)
      have h1 := congrArg (fun f : Z →ₗ[ℝ] ℝ => f z) hzero
      simp only [ψZ, LinearMap.comp_apply, hz, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, LinearMap.zero_apply] at h1
      exact one_ne_zero h1
    · intro p hpP
      have hpS : p ∈ S := Submodule.subset_span hpP
      have hker : S.mkQ p = 0 := (Submodule.Quotient.mk_eq_zero S).2 hpS
      simp [ψZ, hker]

/-- **Lemma 6.6 (Alternatives for a separating linear oriented map)**: given convex cones `K, G`
in a finite-dimensional real vector space `W` and an oriented linear map `φ : W →ₗ[ℝ] Y` with
`φ(G) ≤ φ(K)`, either `(K ∩ ker φ = ⊥ ∨ G ∩ ker φ = ⊥)`, or `ker φ = (K ⊔ (-G)).lineal`, or
there exists a linear functional `ψ : W →ₗ[ℝ] ℝ` nonzero on `ker φ` such that `φ ⋊ ψ` still
separates `G` and `K`. -/
theorem alternatives_for_a_separating_linear_oriented_map
    {W Y : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup Y] [Module ℝ Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    (K G : PointedCone ℝ W) (φ : W →ₗ[ℝ] Y)
    (hsep : ∀ g ∈ G, ∀ k ∈ K, φ g ≤ φ k) :
    (K ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) = ⊥ ∨
      G ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) = ⊥) ∨
    (LinearMap.ker φ = (K ⊔ (-G)).lineal) ∨
    ∃ ψ : W →ₗ[ℝ] ℝ, (∃ x ∈ LinearMap.ker φ, ψ x ≠ 0) ∧
      ∀ g ∈ G, ∀ k ∈ K, lexProdLinear φ ψ g ≤ lexProdLinear φ ψ k := by
  classical
  by_cases h1 :
      K ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) = ⊥ ∨
        G ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) = ⊥
  · exact Or.inl h1
  by_cases h2 : LinearMap.ker φ = (K ⊔ (-G)).lineal
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  have hlin_le : (K ⊔ (-G)).lineal ≤ LinearMap.ker φ := by
    intro x hx
    rw [PointedCone.mem_lineal] at hx
    have hnonneg : ∀ z ∈ (K ⊔ (-G) : PointedCone ℝ W), 0 ≤ φ z :=
      (linear_sep_iff_nonneg_sup_neg φ).1 hsep
    have h0x : 0 ≤ φ x := hnonneg x hx.1
    have h0nx : 0 ≤ φ (-x) := hnonneg (-x) hx.2
    rw [map_neg, neg_nonneg] at h0nx
    exact le_antisymm h0nx h0x
  have hex_notin : ∃ z₀ ∈ LinearMap.ker φ, z₀ ∉ (K ⊔ (-G)).lineal := by
    by_contra h
    push Not at h
    exact h2 (le_antisymm (fun z hz => h z hz) hlin_le)
  let Z : Submodule ℝ W := LinearMap.ker φ
  let K' : PointedCone ℝ Z := K.comap Z.subtype
  let G' : PointedCone ℝ Z := G.comap Z.subtype
  let P' : PointedCone ℝ Z := K' ⊔ (-G')
  have hPlin_ne : P'.lineal ≠ ⊤ := by
    intro htop
    obtain ⟨z₀, hz₀Z, hz₀lin⟩ := hex_notin
    have hzmem : (⟨z₀, hz₀Z⟩ : Z) ∈ P'.lineal := by
      rw [htop]
      exact Submodule.mem_top
    rw [PointedCone.mem_lineal] at hzmem
    have hsub : ∀ p ∈ P', (p : W) ∈ K ⊔ (-G) := by
      intro p hp
      obtain ⟨k', hk', g', hg', hkg⟩ := mem_sup_neg_iff.1 hp
      have hk : (k' : W) ∈ K := hk'
      have hg : (g' : W) ∈ G := hg'
      rw [← hkg, Z.coe_sub]
      exact sub_mem_sup_neg hk hg
    exact hz₀lin (PointedCone.mem_lineal.2 ⟨hsub _ hzmem.1, by
      simpa using hsub _ hzmem.2⟩)
  obtain ⟨ψZ, hψZ_ne, hψZ_nonneg⟩ := exists_nonzero_functional_on_cone_complement P' hPlin_ne
  obtain ⟨Z', hcomp⟩ := Z.exists_isCompl
  let π : W →ₗ[ℝ] Z := Z.projectionOnto Z' hcomp
  let ψ : W →ₗ[ℝ] ℝ := ψZ.comp π
  refine ⟨ψ, ?_, ?_⟩
  · have hexZ : ∃ z : Z, ψZ z ≠ 0 := by
      by_contra h
      push Not at h
      exact hψZ_ne (LinearMap.ext h)
    obtain ⟨z, hz⟩ := hexZ
    refine ⟨z.1, z.2, ?_⟩
    change ψZ (π (z : W)) ≠ 0
    rw [Submodule.projectionOnto_apply_left hcomp z]
    exact hz
  · intro g hg k hk
    rw [lexProdLinear_le_iff]
    rcases lt_or_eq_of_le (hsep g hg k hk) with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      obtain ⟨hG_le, hK_le⟩ := (linear_sep_iff_nonpos_nonneg φ).1 hsep
      have hφk0 : φ k = 0 := le_antisymm (heq ▸ hG_le g hg) (hK_le k hk)
      have hφg0 : φ g = 0 := heq.trans hφk0
      let kZ : Z := ⟨k, hφk0⟩
      let gZ : Z := ⟨g, hφg0⟩
      have hkZ : kZ ∈ K' := hk
      have hgZ : gZ ∈ G' := hg
      have hdiff : kZ - gZ ∈ P' := sub_mem_sup_neg hkZ hgZ
      have hψdiff : 0 ≤ ψZ (kZ - gZ) := hψZ_nonneg (kZ - gZ) hdiff
      rw [map_sub, sub_nonneg] at hψdiff
      have hπk : π k = kZ := Submodule.projectionOnto_apply_left hcomp kZ
      have hπg : π g = gZ := Submodule.projectionOnto_apply_left hcomp gZ
      change ψZ (π g) ≤ ψZ (π k)
      rw [hπk, hπg]
      exact hψdiff

/-- Strict affine separation `∀ d ∈ D, ∀ c ∈ C, f d < f c` certifies `C ∩ D = ∅`. -/
theorem disjoint_of_strict_affine_sep {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [PartialOrder Y]
    {C D : Set X} {f : X →ᵃ[ℝ] Y} (hstrict : ∀ d ∈ D, ∀ c ∈ C, f d < f c) :
    C ∩ D = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxC hxD
  exact (hstrict x hxD x hxC).false

private lemma jointSupportingSubspace_le_comap_zero {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    [IsOrderedModule ℝ Y] {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D)
    {f : X →ᵃ[ℝ] Y} (hsep : SeparatesAffine C D f) :
    jointSupportingSubspace C D ≤ AffineSubspace.comap f ({0} : AffineSubspace ℝ Y) := by
  have hhom : ∀ g ∈ homogPointedCone D, ∀ k ∈ homogPointedCone C,
      homogLinearMapEquiv f g ≤ homogLinearMapEquiv f k :=
    (oriented_separation_of_convex_sets_homog hC hD f).1 hsep
  have hnonneg : ∀ z ∈ (homogPointedCone C ⊔ (-homogPointedCone D) : PointedCone ℝ (X × ℝ)),
      0 ≤ homogLinearMapEquiv f z :=
    (linear_sep_iff_nonneg_sup_neg (homogLinearMapEquiv f)).1 hhom
  rw [AffineSubspace.le_def, coe_jointSupportingSubspace, AffineSubspace.coe_comap,
    AffineSubspace.coe_singleton, dehomogenization_of_kernels f]
  refine Set.preimage_mono fun z hz => ?_
  rw [SetLike.mem_coe, PointedCone.mem_lineal] at hz
  have h0z : 0 ≤ homogLinearMapEquiv f z := hnonneg z hz.1
  have h0nz : 0 ≤ homogLinearMapEquiv f (-z) := hnonneg (-z) hz.2
  rw [map_neg, neg_nonneg] at h0nz
  exact le_antisymm h0nz h0z

/-- **Lemma 6.7 (Alternatives for a separating affine oriented map)**: given convex sets `C, D ⊆ X`
in a finite-dimensional real vector space `X` and an oriented affine map `f : X →ᵃ[ℝ] Y` with
`SeparatesAffine C D f`, either `∀ d ∈ D, ∀ c ∈ C, f d < f c`, or
`AffineSubspace.comap f {0} = jointSupportingSubspace C D`, or there exists an affine functional
`ψ : X →ᵃ[ℝ] ℝ`, non-constant on `f ⁻¹' {0}`, such that `lexProdAffine f ψ` still separates
`C` and `D`. -/
theorem alternatives_for_a_separating_affine_oriented_map
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    [IsOrderedModule ℝ Y]
    {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (f : X →ᵃ[ℝ] Y) (hsep : SeparatesAffine C D f) :
    (∀ d ∈ D, ∀ c ∈ C, f d < f c) ∨
    (AffineSubspace.comap f ({0} : AffineSubspace ℝ Y) = jointSupportingSubspace C D) ∨
    ∃ ψ : X →ᵃ[ℝ] ℝ, (∃ x ∈ f ⁻¹' {0}, ∃ y ∈ f ⁻¹' {0}, ψ x ≠ ψ y) ∧
      SeparatesAffine C D (lexProdAffine f ψ) := by
  by_cases hstrict : ∀ d ∈ D, ∀ c ∈ C, f d < f c
  · exact Or.inl hstrict
  have hinter_nonempty : (C ∩ f ⁻¹' {0}).Nonempty ∧ (D ∩ f ⁻¹' {0}).Nonempty := by
    by_contra hnot
    apply hstrict
    intro d hd c hc
    obtain ⟨hDle, hCle⟩ := (separatesAffine_iff).1 hsep
    refine lt_of_le_of_ne ((hDle d hd).trans (hCle c hc)) fun heq => ?_
    have hfc0 : f c = 0 := le_antisymm (heq ▸ hDle d hd) (hCle c hc)
    have hfd0 : f d = 0 := heq.trans hfc0
    exact hnot ⟨⟨c, hc, hfc0⟩, ⟨d, hd, hfd0⟩⟩
  obtain ⟨⟨c₀, hc₀C, hc₀ker⟩, ⟨d₀, hd₀D, hd₀ker⟩⟩ := hinter_nonempty
  let K := homogPointedCone C
  let G := homogPointedCone D
  let φ := homogLinearMapEquiv f
  have hφsep : ∀ g ∈ G, ∀ k ∈ K, φ g ≤ φ k :=
    (oriented_separation_of_convex_sets_homog hC hD f).1 hsep
  rcases alternatives_for_a_separating_linear_oriented_map K G φ hφsep with
      h1 | h2 | ⟨ψh, ⟨z, hzker, hzψ⟩, hψsep⟩
  · exfalso
    rcases h1 with hK | hG
    · have hmem : gamma1 X c₀ ∈ K ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) := by
        refine ⟨gamma1_mem_homogPointedCone hc₀C, ?_⟩
        change gamma1 X c₀ ∈ LinearMap.ker φ
        rw [LinearMap.mem_ker, homogLinearMapEquiv_comp_gamma1]
        exact hc₀ker
      rw [hK, Submodule.mem_bot] at hmem
      exact one_ne_zero (congrArg Prod.snd hmem)
    · have hmem : gamma1 X d₀ ∈ G ⊓ PointedCone.ofSubmodule (LinearMap.ker φ) := by
        refine ⟨gamma1_mem_homogPointedCone hd₀D, ?_⟩
        change gamma1 X d₀ ∈ LinearMap.ker φ
        rw [LinearMap.mem_ker, homogLinearMapEquiv_comp_gamma1]
        exact hd₀ker
      rw [hG, Submodule.mem_bot] at hmem
      exact one_ne_zero (congrArg Prod.snd hmem)
  · refine Or.inr (Or.inl ?_)
    rw [dehomogenization_of_kernels_affineSubspace f, h2, jointSupportingSubspace_def]
  · refine Or.inr (Or.inr ⟨homogLinearMapEquiv.symm ψh, ?_, ?_⟩)
    · by_contra hconst
      push Not at hconst
      let ψ := homogLinearMapEquiv.symm ψh
      let κ : ℝ := ψ c₀
      have hc₀κ : ∀ x ∈ f ⁻¹' {0}, ψ x = κ := fun x hx => hconst x hx c₀ hc₀ker
      have hκ_nonneg : 0 ≤ κ := by
        have h0c : lexProdLinear φ ψh 0 ≤ lexProdLinear φ ψh (gamma1 X c₀) :=
          hψsep 0 G.zero_mem (gamma1 X c₀) (gamma1_mem_homogPointedCone hc₀C)
        rw [map_zero, lexProdLinear_apply, homogLinearMapEquiv_comp_gamma1] at h0c
        have hfc : f c₀ = 0 := hc₀ker
        rw [hfc] at h0c
        rcases (Prod.Lex.toLex_le_toLex).1 h0c with hlt | ⟨_, hle⟩
        · exact absurd hlt (lt_irrefl (0 : Y))
        · simpa [ψ, κ] using hle
      have hκ_nonpos : κ ≤ 0 := by
        have hd0 : lexProdLinear φ ψh (gamma1 X d₀) ≤ lexProdLinear φ ψh 0 :=
          hψsep (gamma1 X d₀) (gamma1_mem_homogPointedCone hd₀D) 0 K.zero_mem
        rw [map_zero, lexProdLinear_apply, homogLinearMapEquiv_comp_gamma1] at hd0
        have hfd : f d₀ = 0 := hd₀ker
        rw [hfd] at hd0
        rcases (Prod.Lex.toLex_le_toLex).1 hd0 with hlt | ⟨_, hle⟩
        · exact absurd hlt (lt_irrefl (0 : Y))
        · have hκd : ψ d₀ = κ := hc₀κ d₀ hd₀ker
          have hle' : ψ d₀ ≤ 0 := hle
          rwa [hκd] at hle'
      have hκ0 : κ = 0 := le_antisymm hκ_nonpos hκ_nonneg
      have hψ_zero : ∀ x ∈ f ⁻¹' {0}, ψ x = 0 := fun x hx => (hc₀κ x hx).trans hκ0
      rcases z with ⟨x, r⟩
      let v : X := x - r • c₀
      have hfv : f.linear v = 0 := by
        have h1 : φ (x, r) = f.linear (x - r • c₀) :=
          homogLinearMapEquiv_eq_linear_sub_of_mem_ker hc₀ker x r
        rw [← h1]
        exact hzker
      have hc₀v : c₀ + v ∈ f ⁻¹' {0} := by
        rw [Set.mem_preimage, Set.mem_singleton_iff, add_comm c₀ v, ← vadd_eq_add,
          f.map_vadd, hfv, zero_vadd]
        exact hc₀ker
      have hψc₀ : ψh (c₀, 1) = 0 := hψ_zero c₀ hc₀ker
      have hψc₀v : ψh (c₀ + v, 1) = 0 := hψ_zero (c₀ + v) hc₀v
      have hψv0 : ψh (v, 0) = 0 := by
        have hv_eq : (v, (0 : ℝ)) = (c₀ + v, 1) - (c₀, 1) := by ext <;> simp
        rw [hv_eq, map_sub, hψc₀v, hψc₀, sub_zero]
      have hz_eq : (x, r) = (v, 0) + r • (c₀, 1) := by
        ext <;> simp [v, smul_eq_mul]
      apply hzψ
      rw [hz_eq, map_add, map_smul, hψv0, hψc₀, smul_zero, add_zero]
    · have instOrd : IsOrderedModule ℝ (Y ×ₗ ℝ) := isOrderedModule_lexProd
      rw [oriented_separation_of_convex_sets_homog hC hD
          (lexProdAffine f (homogLinearMapEquiv.symm ψh)),
        homogLinearMapEquiv_lexProdAffine, homogLinearMapEquiv.apply_symm_apply ψh]
      exact hψsep

end Alternatives

section BilateralFacialReduction

private lemma nonempty_inter_ker_of_nonconst_affine {X : Type*} [AddCommGroup X] [Module ℝ X]
    (L : AffineSubspace ℝ X) (ψ : X →ᵃ[ℝ] ℝ)
    (hnonconst : ∃ x ∈ L, ∃ y ∈ L, ψ x ≠ ψ y) :
    (L ⊓ AffineSubspace.comap ψ ({0} : AffineSubspace ℝ ℝ) : Set X).Nonempty ∧
      (L ⊓ AffineSubspace.comap ψ ({0} : AffineSubspace ℝ ℝ)).direction < L.direction := by
  obtain ⟨x, hxL, y, hyL, hxy⟩ := hnonconst
  have hden : ψ x - ψ y ≠ 0 := sub_ne_zero.mpr hxy
  let t : ℝ := ψ x / (ψ x - ψ y)
  let z : X := t • (y - x) + x
  have hyx_dir : y -ᵥ x ∈ L.direction := AffineSubspace.vsub_mem_direction hyL hxL
  have hzL : z ∈ L := by
    change t • (y -ᵥ x) +ᵥ x ∈ L
    exact (AffineSubspace.vadd_mem_iff_mem_direction (t • (y -ᵥ x)) hxL).2
      (L.direction.smul_mem t hyx_dir)
  have hψz : ψ z = 0 := by
    have hlin : ψ.linear (y - x) = ψ y - ψ x := by
      rw [← vsub_eq_sub, ψ.linear_apply_vsub, vsub_eq_sub]
    change ψ (t • (y - x) +ᵥ x) = 0
    rw [ψ.map_vadd, map_smul, hlin, vadd_eq_add, smul_eq_mul]
    have hcalc : t * (ψ y - ψ x) = -ψ x := by
      dsimp [t]
      have hneg : ψ y - ψ x = -(ψ x - ψ y) := (neg_sub _ _).symm
      rw [hneg, mul_neg, div_mul_cancel₀ _ hden]
    linarith
  have hz_inf : z ∈ L ⊓ AffineSubspace.comap ψ ({0} : AffineSubspace ℝ ℝ) := ⟨hzL, hψz⟩
  refine ⟨⟨z, hz_inf⟩, ?_⟩
  have hle : (L ⊓ AffineSubspace.comap ψ ({0} : AffineSubspace ℝ ℝ)).direction ≤ L.direction := by
    intro v hv
    have hvz : v +ᵥ z ∈ L ⊓ AffineSubspace.comap ψ ({0} : AffineSubspace ℝ ℝ) :=
      (AffineSubspace.vadd_mem_iff_mem_direction v hz_inf).2 hv
    exact (AffineSubspace.vadd_mem_iff_mem_direction v hzL).1 hvz.1
  refine lt_of_le_of_ne hle fun heq => ?_
  have hyx_inf : y -ᵥ x ∈ (L ⊓ AffineSubspace.comap ψ ({0} : AffineSubspace ℝ ℝ)).direction := by
    rw [heq]
    exact hyx_dir
  have hmem := (AffineSubspace.vadd_mem_iff_mem_direction (y -ᵥ x) hz_inf).2 hyx_inf
  have hψ_vadd : ψ ((y -ᵥ x) +ᵥ z) = 0 := hmem.2
  rw [ψ.map_vadd, ψ.linear_apply_vsub, vsub_eq_sub, vadd_eq_add, hψz, add_zero] at hψ_vadd
  exact hxy (sub_eq_zero.mp hψ_vadd).symm

private lemma bilateral_facial_reduction_ind
    {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    ∀ (d : ℕ) (i : ℕ) (ψs : Fin i → (X →ᵃ[ℝ] ℝ)),
      Module.finrank ℝ (AffineSubspace.comap (lexPiAffine ψs)
        ({0} : AffineSubspace ℝ (Lex (Fin i → ℝ)))).direction = d →
      i + d ≤ Module.finrank ℝ X →
      (∀ (j : ℕ) (hj : j ≤ i),
        SeparatesAffine C D (lexPiAffine (fun m : Fin j => ψs (Fin.castLE hj m)))) →
      (∀ (j : ℕ) (hj : j < i),
        let f_j := lexPiAffine (fun m : Fin j => ψs (Fin.castLE hj.le m))
        ¬ (∀ d ∈ D, ∀ c ∈ C, f_j d < f_j c) ∧
        AffineSubspace.comap f_j ({0} : AffineSubspace ℝ (Lex (Fin j → ℝ))) ≠
          jointSupportingSubspace C D ∧
        (∃ x ∈ f_j ⁻¹' {0}, ∃ y ∈ f_j ⁻¹' {0}, ψs ⟨j, hj⟩ x ≠ ψs ⟨j, hj⟩ y)) →
      ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ X) (φs : Fin k → (X →ᵃ[ℝ] ℝ)),
        let prefixMap : ∀ j : ℕ, j ≤ k → (X →ᵃ[ℝ] Lex (Fin j → ℝ)) :=
          fun j hj => lexPiAffine (fun m : Fin j => φs (Fin.castLE hj m))
        (∀ (j : ℕ) (hj : j ≤ k), SeparatesAffine C D (prefixMap j hj)) ∧
        (∀ (j : ℕ) (hj : j < k),
          ¬ (∀ d ∈ D, ∀ c ∈ C, prefixMap j hj.le d < prefixMap j hj.le c) ∧
          AffineSubspace.comap (prefixMap j hj.le) ({0} : AffineSubspace ℝ (Lex (Fin j → ℝ))) ≠
            jointSupportingSubspace C D ∧
          (∃ x ∈ (prefixMap j hj.le) ⁻¹' {0}, ∃ y ∈ (prefixMap j hj.le) ⁻¹' {0},
            φs ⟨j, hj⟩ x ≠ φs ⟨j, hj⟩ y)) ∧
        ((∀ d ∈ D, ∀ c ∈ C, prefixMap k le_rfl d < prefixMap k le_rfl c) ∨
          AffineSubspace.comap (prefixMap k le_rfl)
            ({0} : AffineSubspace ℝ (Lex (Fin k → ℝ))) = jointSupportingSubspace C D) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i ψs hd_eq hdim hsep_all hprev
    have instOrd : IsOrderedModule ℝ (Lex (Fin i → ℝ)) := isOrderedModule_lexPi i
    have hsep : SeparatesAffine C D (lexPiAffine ψs) := by
      simpa using hsep_all i le_rfl
    by_cases h1 : ∀ d ∈ D, ∀ c ∈ C, lexPiAffine ψs d < lexPiAffine ψs c
    · refine ⟨i, by omega, ψs, hsep_all, hprev, Or.inl ?_⟩
      simpa using h1
    by_cases h2 : AffineSubspace.comap (lexPiAffine ψs)
        ({0} : AffineSubspace ℝ (Lex (Fin i → ℝ))) = jointSupportingSubspace C D
    · refine ⟨i, by omega, ψs, hsep_all, hprev, Or.inr ?_⟩
      simpa using h2
    have halt : (∀ d ∈ D, ∀ c ∈ C, lexPiAffine ψs d < lexPiAffine ψs c) ∨
        AffineSubspace.comap (lexPiAffine ψs)
          ({0} : AffineSubspace ℝ (Lex (Fin i → ℝ))) = jointSupportingSubspace C D ∨
        ∃ ψ : X →ᵃ[ℝ] ℝ, (∃ x ∈ lexPiAffine ψs ⁻¹' {0}, ∃ y ∈ lexPiAffine ψs ⁻¹' {0},
          ψ x ≠ ψ y) ∧ SeparatesAffine C D (lexProdAffine (lexPiAffine ψs) ψ) :=
      alternatives_for_a_separating_affine_oriented_map hC hD (lexPiAffine ψs) hsep
    obtain ⟨ψ, hnonconst, hsep_prod⟩ := (halt.resolve_left h1).resolve_left h2
    let ψs' : Fin (i + 1) → (X →ᵃ[ℝ] ℝ) := Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ
    let L := AffineSubspace.comap (lexPiAffine ψs) ({0} : AffineSubspace ℝ (Lex (Fin i → ℝ)))
    let L' := AffineSubspace.comap (lexPiAffine ψs')
      ({0} : AffineSubspace ℝ (Lex (Fin (i + 1) → ℝ)))
    have hL'_eq : L' = L ⊓ AffineSubspace.comap ψ ({0} : AffineSubspace ℝ ℝ) :=
      comap_lexPiAffine_snoc_zero ψs ψ
    have hnonconstL : ∃ x ∈ L, ∃ y ∈ L, ψ x ≠ ψ y := hnonconst
    obtain ⟨_, hdir_lt⟩ := nonempty_inter_ker_of_nonconst_affine L ψ hnonconstL
    rw [← hL'_eq] at hdir_lt
    have hfin_lt : Module.finrank ℝ L'.direction < d := by
      rw [← hd_eq]
      exact Submodule.finrank_lt_finrank_of_lt hdir_lt
    have hdim' : (i + 1) + Module.finrank ℝ L'.direction ≤ Module.finrank ℝ X := by omega
    have hsep_all' : ∀ (j : ℕ) (hj : j ≤ i + 1),
        SeparatesAffine C D (lexPiAffine (fun m : Fin j => ψs' (Fin.castLE hj m))) := by
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
      · have hcast : (fun m : Fin (i + 1) => ψs' (Fin.castLE le_rfl m)) = ψs' := by
          ext m x
          rfl
        rw [hcast]
        exact (separatesAffine_lexPiAffine_snoc_iff ψs ψ).2 hsep_prod
      · have hji : j ≤ i := Nat.lt_succ_iff.mp hjlt
        have hcast : (fun m : Fin j => ψs' (Fin.castLE hj m)) =
            (fun m : Fin j => ψs (Fin.castLE hji m)) := by
          ext m x
          change (Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ
            (Fin.castLE hji m).castSucc) x = _
          rw [Fin.snoc_castSucc]
        rw [hcast]
        exact hsep_all j hji
    have hprev' : ∀ (j : ℕ) (hj : j < i + 1),
        let f_j := lexPiAffine (fun m : Fin j => ψs' (Fin.castLE hj.le m))
        ¬ (∀ d ∈ D, ∀ c ∈ C, f_j d < f_j c) ∧
        AffineSubspace.comap f_j ({0} : AffineSubspace ℝ (Lex (Fin j → ℝ))) ≠
          jointSupportingSubspace C D ∧
        (∃ x ∈ f_j ⁻¹' {0}, ∃ y ∈ f_j ⁻¹' {0}, ψs' ⟨j, hj⟩ x ≠ ψs' ⟨j, hj⟩ y) := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hji | rfl
      · have hcast_map : (fun m : Fin j => ψs' (Fin.castLE hj.le m)) =
            (fun m : Fin j => ψs (Fin.castLE hji.le m)) := by
          ext m x
          change (Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ
            (Fin.castLE hji.le m).castSucc) x = _
          rw [Fin.snoc_castSucc]
        have hcast_fn : ψs' ⟨j, hj⟩ = ψs ⟨j, hji⟩ := by
          change Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ (⟨j, hji⟩ : Fin i).castSucc = _
          rw [Fin.snoc_castSucc]
        simpa only [hcast_map, hcast_fn] using hprev j hji
      · have hcast_map : (fun m : Fin j => ψs' (Fin.castLE hj.le m)) = ψs := by
          ext m x
          change (Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ m.castSucc) x = _
          rw [Fin.snoc_castSucc]
        have hcast_fn : ψs' ⟨j, hj⟩ = ψ := by
          change Fin.snoc (α := fun _ => (X →ᵃ[ℝ] ℝ)) ψs ψ (Fin.last j) = _
          rw [Fin.snoc_last]
        simpa only [hcast_map, hcast_fn] using ⟨h1, h2, hnonconst⟩
    exact ih (Module.finrank ℝ L'.direction) hfin_lt (i + 1) ψs' rfl hdim' hsep_all' hprev'

/-- **Theorem 6.8 (Bilateral facial reduction with lexicographic products)**: given convex sets
`C, D ⊆ X` in a finite-dimensional real vector space `X`, the iterative facial-reduction loop
starting from `φ₀ : X → ({0}, {0})` adds `k ≤ Module.finrank ℝ X` affine functionals
`ψs : Fin k → (X →ᵃ[ℝ] ℝ)` (terminating at 1-indexed step `m = k + 1 ≤ Module.finrank ℝ X + 1`),
preserving `SeparatesAffine C D` at every prefix `0 ≤ i ≤ k`, with non-constancy on each
intermediate kernel (`i < k`), and terminating with either strict separation or equality
`comap (prefixMap k) {0} = jointSupportingSubspace C D`. -/
theorem bilateral_facial_reduction_with_lexicographic_products
    {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {C D : Set X} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ X) (ψs : Fin k → (X →ᵃ[ℝ] ℝ)),
      let prefixMap : ∀ i : ℕ, i ≤ k → (X →ᵃ[ℝ] Lex (Fin i → ℝ)) :=
        fun i hi => lexPiAffine (fun j : Fin i => ψs (Fin.castLE hi j))
      (∀ (i : ℕ) (hi : i ≤ k), SeparatesAffine C D (prefixMap i hi)) ∧
      (∀ (i : ℕ) (hi : i < k),
        ¬ (∀ d ∈ D, ∀ c ∈ C, prefixMap i hi.le d < prefixMap i hi.le c) ∧
        AffineSubspace.comap (prefixMap i hi.le)
          ({0} : AffineSubspace ℝ (Lex (Fin i → ℝ))) ≠ jointSupportingSubspace C D ∧
        (∃ x ∈ (prefixMap i hi.le) ⁻¹' {0},
          ∃ y ∈ (prefixMap i hi.le) ⁻¹' {0},
          ψs ⟨i, hi⟩ x ≠ ψs ⟨i, hi⟩ y)) ∧
      ((∀ d ∈ D, ∀ c ∈ C, prefixMap k le_rfl d < prefixMap k le_rfl c) ∨
        AffineSubspace.comap (prefixMap k le_rfl)
          ({0} : AffineSubspace ℝ (Lex (Fin k → ℝ))) = jointSupportingSubspace C D) := by
  let L0 := AffineSubspace.comap (lexPiAffine (X := X) Fin.elim0)
    ({0} : AffineSubspace ℝ (Lex (Fin 0 → ℝ)))
  have hL0 : L0 = ⊤ := by
    apply SetLike.coe_injective
    ext x
    simp only [L0, AffineSubspace.coe_comap, Set.mem_preimage, AffineSubspace.coe_singleton,
      Set.mem_singleton_iff, AffineSubspace.top_coe, Set.mem_univ, iff_true]
    exact lexPiAffine_finZero_apply _ x
  have hd0 : Module.finrank ℝ L0.direction = Module.finrank ℝ X := by
    rw [hL0, AffineSubspace.direction_top]
    exact finrank_top ℝ X
  have hsep0 : ∀ (j : ℕ) (hj : j ≤ 0),
      SeparatesAffine C D (lexPiAffine (fun m : Fin j => (Fin.elim0 : Fin 0 → (X →ᵃ[ℝ] ℝ))
        (Fin.castLE hj m))) := by
    intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [separatesAffine_iff]
    exact ⟨fun d _ => by simp, fun c _ => by simp⟩
  exact bilateral_facial_reduction_ind hC hD (Module.finrank ℝ X) 0 Fin.elim0 hd0
    (by simp) hsep0 (fun j hj => False.elim (Nat.not_lt_zero j hj))

/-- **Corollary 6.9 (Lexicographic characterization of faces)**: for any nonempty convex extreme
subset `F` of a convex set `C` in a finite-dimensional real vector space `X`, there exist
`k ≤ Module.finrank ℝ X` and an affine lexicographic map `f : X →ᵃ[ℝ] Lex (Fin k → ℝ)` such that
`0 ≤ f x` for all `x ∈ C` and `F = C ∩ f ⁻¹' {0}`. -/
theorem lexicographic_characterization_of_faces
    {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {C F : Set X} (hC : Convex ℝ C) (hF : Convex ℝ F) (hFC : IsExtreme ℝ C F)
    (hFne : F.Nonempty) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ X) (f : X →ᵃ[ℝ] Lex (Fin k → ℝ)),
      (∀ x ∈ C, 0 ≤ f x) ∧ F = C ∩ f ⁻¹' {0} := by
  obtain ⟨k, hk, ψs, hsep, _, hterm⟩ :=
    bilateral_facial_reduction_with_lexicographic_products hC hF
  let f : X →ᵃ[ℝ] Lex (Fin k → ℝ) := lexPiAffine (fun j : Fin k => ψs (Fin.castLE le_rfl j))
  have hsep_k : SeparatesAffine C F f := hsep k le_rfl
  obtain ⟨hFle, hCge⟩ := (separatesAffine_iff).1 hsep_k
  have hcomap : AffineSubspace.comap f ({0} : AffineSubspace ℝ (Lex (Fin k → ℝ))) =
      jointSupportingSubspace C F := by
    rcases hterm with hstrict | heq
    · exfalso
      obtain ⟨x₀, hx₀F⟩ := hFne
      exact (hstrict x₀ hx₀F x₀ (hFC.subset hx₀F)).false
    · exact heq
  have hpre : f ⁻¹' {0} = (jointSupportingSubspace C F : Set X) := by
    have hcoe := congrArg (SetLike.coe : AffineSubspace ℝ X → Set X) hcomap
    simpa [AffineSubspace.coe_comap] using hcoe
  refine ⟨k, hk, f, hCge, ?_⟩
  rw [hpre, ← generatedFaceSet_eq_inter_jointSupportingSubspace hC hF,
    generatedFaceSet_eq_self hF hFC]

end BilateralFacialReduction

section NonVacuityWitness

/-- The affine functional `x ↦ x 1` on `ℝ²`. -/
def yCoordAffine : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap

/-- The affine functional `x ↦ 1 - x 0` on `ℝ²`. -/
def oneSubXCoordAffine : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
  (-(LinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)).toAffineMap +
    AffineMap.const ℝ (Fin 2 → ℝ) 1

@[simp]
theorem yCoordAffine_apply (x : Fin 2 → ℝ) : yCoordAffine x = x 1 := rfl

@[simp]
theorem oneSubXCoordAffine_apply (x : Fin 2 → ℝ) : oneSubXCoordAffine x = 1 - x 0 := by
  simp [oneSubXCoordAffine, sub_eq_add_neg, add_comm]

/-- The vertex `(1, 0)` is a nonempty convex extreme subset of `unitTriangle`. -/
theorem isExtreme_unitTriangle_vertex :
    IsExtreme ℝ unitTriangle ({Pi.single (0 : Fin 2) (1 : ℝ)} : Set (Fin 2 → ℝ)) := by
  let v : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  refine ⟨Set.singleton_subset_iff.2 ((mem_unitTriangle_iff v).2
      ⟨by simp [v], by simp [v], by simp [v]⟩), ?_⟩
  rintro x hx y hy z rfl ⟨a, b, ha, hb, hab, hxy⟩
  rw [mem_unitTriangle_iff] at hx hy
  have hx0_le : x 0 ≤ 1 := by linarith [hx.2.1, hx.2.2]
  have hy0_le : y 0 ≤ 1 := by linarith [hy.2.1, hy.2.2]
  have h0 : a * x 0 + b * y 0 = 1 := by
    have h := congrFun hxy 0
    simpa [v] using h
  have hsum : a * (1 - x 0) + b * (1 - y 0) = 0 := by
    linarith
  have ha0 : 0 ≤ a * (1 - x 0) := mul_nonneg ha.le (sub_nonneg.mpr hx0_le)
  have hb0 : 0 ≤ b * (1 - y 0) := mul_nonneg hb.le (sub_nonneg.mpr hy0_le)
  have hax : a * (1 - x 0) = 0 := by linarith
  rcases mul_eq_zero.mp hax with rfl | h1x
  · exact absurd rfl ha.ne'
  · have hx0 : x 0 = 1 := by linarith
    have hx1 : x 1 = 0 := by linarith [hx.2.1, hx.2.2]
    change x = v
    ext i
    fin_cases i <;> simp [v, hx0, hx1]

/-- Joint supporting subspace of `unitTriangle` and its vertex `{Pi.single 0 1}` is the
`0`-dimensional singleton flat at `Pi.single 0 1`. -/
theorem jointSupportingSubspace_unitTriangle_vertex :
    jointSupportingSubspace unitTriangle ({Pi.single (0 : Fin 2) (1 : ℝ)} : Set (Fin 2 → ℝ)) =
      AffineSubspace.mk' (Pi.single (0 : Fin 2) (1 : ℝ)) ⊥ := by
  let v : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  have hvC : v ∈ unitTriangle := (mem_unitTriangle_iff v).2 ⟨by simp [v], by simp [v], by simp [v]⟩
  have hsep1 : SeparatesAffine unitTriangle ({v} : Set (Fin 2 → ℝ)) yCoordAffine := by
    rw [separatesAffine_iff]
    refine ⟨fun d hd => ?_, fun c hc => ?_⟩
    · rw [Set.mem_singleton_iff] at hd
      simp [hd, v]
    · exact ((mem_unitTriangle_iff c).1 hc).2.1
  have hsep2 : SeparatesAffine unitTriangle ({v} : Set (Fin 2 → ℝ)) oneSubXCoordAffine := by
    rw [separatesAffine_iff]
    refine ⟨fun d hd => ?_, fun c hc => ?_⟩
    · rw [Set.mem_singleton_iff] at hd
      simp [hd, v]
    · have hc' := (mem_unitTriangle_iff c).1 hc
      simp only [oneSubXCoordAffine_apply]
      linarith [hc'.2.1, hc'.2.2]
  have hle1 := jointSupportingSubspace_le_comap_zero unitTriangle_convex (convex_singleton v) hsep1
  have hle2 := jointSupportingSubspace_le_comap_zero unitTriangle_convex (convex_singleton v) hsep2
  apply le_antisymm
  · intro x hx
    have hx1 : x ∈ AffineSubspace.comap yCoordAffine ({0} : AffineSubspace ℝ ℝ) := hle1 hx
    have hx2 : x ∈ AffineSubspace.comap oneSubXCoordAffine ({0} : AffineSubspace ℝ ℝ) := hle2 hx
    have hx1' : x 1 = 0 := hx1
    have hx0' : x 0 = 1 := by
      have h : 1 - x 0 = 0 := by simpa [oneSubXCoordAffine_apply] using hx2
      linarith
    have hxv : x = v := by
      ext i
      fin_cases i <;> simp [v, hx0', hx1']
    rw [hxv, AffineSubspace.mem_mk', vsub_self]
    exact Submodule.zero_mem ⊥
  · intro x hx
    rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq] at hx
    rw [hx]
    exact inter_subset_jointSupportingSubspace unitTriangle ({v} : Set (Fin 2 → ℝ)) ⟨hvC, rfl⟩

private lemma toLex_fin1_nonneg_iff (u : Fin 1 → ℝ) :
    (0 : Lex (Fin 1 → ℝ)) ≤ toLex u ↔ 0 ≤ u 0 := by
  constructor
  · intro h
    rw [le_iff_lt_or_eq] at h
    rcases h with ⟨i, _, hi⟩ | heq
    · obtain rfl : i = 0 := Fin.eq_zero i
      have hlt : (0 : ℝ) < u 0 := hi
      exact hlt.le
    · have h0 : (0 : ℝ) = u 0 := congrFun (congrArg ofLex heq) 0
      exact h0.le
  · intro h
    rcases eq_or_lt_of_le h with heq | hpos
    · refine le_of_eq (ofLex.injective (funext fun i => ?_))
      obtain rfl : i = 0 := Fin.eq_zero i
      exact heq
    · exact le_of_lt ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), hpos⟩

private lemma toLex_fin1_lt_iff (u v : Fin 1 → ℝ) :
    toLex u < toLex v ↔ u 0 < v 0 := by
  constructor
  · rintro ⟨i, _, hi⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    exact hi
  · intro h
    exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩

private lemma toLex_fin2_nonneg_iff (u : Fin 2 → ℝ) :
    (0 : Lex (Fin 2 → ℝ)) ≤ toLex u ↔ 0 < u 0 ∨ (u 0 = 0 ∧ 0 ≤ u 1) := by
  constructor
  · intro h
    rw [le_iff_lt_or_eq] at h
    rcases h with ⟨i, hi_eq, hi_lt⟩ | heq
    · fin_cases i
      · exact Or.inl hi_lt
      · have h0 : (0 : ℝ) = u 0 := hi_eq 0 (by decide)
        have h1 : (0 : ℝ) < u 1 := hi_lt
        exact Or.inr ⟨h0.symm, h1.le⟩
    · have h0 : (0 : ℝ) = u 0 := congrFun (congrArg ofLex heq) 0
      have h1 : (0 : ℝ) = u 1 := congrFun (congrArg ofLex heq) 1
      exact Or.inr ⟨h0.symm, h1.le⟩
  · rintro (h0 | ⟨h0, h1⟩)
    · exact le_of_lt ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h0⟩
    · rcases eq_or_lt_of_le h1 with h1eq | h1pos
      · refine le_of_eq (ofLex.injective (funext fun i => ?_))
        fin_cases i
        · exact h0.symm
        · exact h1eq
      · refine le_of_lt ⟨1, fun j hj => ?_, h1pos⟩
        fin_cases j
        · exact h0.symm
        · exact absurd hj (lt_irrefl 1)

/-- Non-vacuity witness on `Fin 2 → ℝ`: bilateral facial reduction exposes the extreme vertex
`{Pi.single 0 1}` of `unitTriangle` in `k = 2 = Module.finrank ℝ (Fin 2 → ℝ)` steps (terminating
at 1-indexed step `m = 3 = finrank + 1`), with strict separation and equality failing at steps
`i = 0, 1` and `comap (prefixMap 2) {0} = jointSupportingSubspace` holding at `k = 2`. -/
theorem facialReduction_vertex_witness :
    let v : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
    let ψs : Fin 2 → ((Fin 2 → ℝ) →ᵃ[ℝ] ℝ) := ![yCoordAffine, oneSubXCoordAffine]
    let prefixMap : ∀ i : ℕ, i ≤ 2 → ((Fin 2 → ℝ) →ᵃ[ℝ] Lex (Fin i → ℝ)) :=
      fun i hi => lexPiAffine (fun j : Fin i => ψs (Fin.castLE hi j))
    (2 ≤ Module.finrank ℝ (Fin 2 → ℝ)) ∧
    (∀ (i : ℕ) (hi : i ≤ 2), SeparatesAffine unitTriangle {v} (prefixMap i hi)) ∧
    (∀ (i : ℕ) (hi : i < 2),
      ¬ (∀ d ∈ ({v} : Set (Fin 2 → ℝ)), ∀ c ∈ unitTriangle,
        prefixMap i hi.le d < prefixMap i hi.le c) ∧
      AffineSubspace.comap (prefixMap i hi.le) ({0} : AffineSubspace ℝ (Lex (Fin i → ℝ))) ≠
        jointSupportingSubspace unitTriangle {v} ∧
      (∃ x ∈ (prefixMap i hi.le) ⁻¹' {0}, ∃ y ∈ (prefixMap i hi.le) ⁻¹' {0},
        ψs ⟨i, hi⟩ x ≠ ψs ⟨i, hi⟩ y)) ∧
    AffineSubspace.comap (prefixMap 2 le_rfl) ({0} : AffineSubspace ℝ (Lex (Fin 2 → ℝ))) =
      jointSupportingSubspace unitTriangle {v} ∧
    (∀ x ∈ unitTriangle, 0 ≤ prefixMap 2 le_rfl x) ∧
    ({v} : Set (Fin 2 → ℝ)) = unitTriangle ∩ (prefixMap 2 le_rfl) ⁻¹' {0} := by
  let v : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  let ψs : Fin 2 → ((Fin 2 → ℝ) →ᵃ[ℝ] ℝ) := ![yCoordAffine, oneSubXCoordAffine]
  let prefixMap : ∀ i : ℕ, i ≤ 2 → ((Fin 2 → ℝ) →ᵃ[ℝ] Lex (Fin i → ℝ)) :=
    fun i hi => lexPiAffine (fun j : Fin i => ψs (Fin.castLE hi j))
  have hvC : v ∈ unitTriangle := (mem_unitTriangle_iff v).2 ⟨by simp [v], by simp [v], by simp [v]⟩
  have hsep0 : SeparatesAffine unitTriangle {v} (prefixMap 0 (by omega)) := by
    rw [separatesAffine_iff]
    exact ⟨fun _ _ => by simp [prefixMap], fun _ _ => by simp [prefixMap]⟩
  have hsep1 : SeparatesAffine unitTriangle {v} (prefixMap 1 (by omega)) := by
    rw [separatesAffine_iff]
    refine ⟨fun d hd => ?_, fun c hc => ?_⟩
    · rw [Set.mem_singleton_iff] at hd
      refine le_of_eq (ofLex.injective (funext fun j => ?_))
      fin_cases j
      simp [prefixMap, ψs, hd, v]
      rfl
    · dsimp only [prefixMap]
      rw [lexPiAffine_apply, toLex_fin1_nonneg_iff]
      simpa [ψs] using ((mem_unitTriangle_iff c).1 hc).2.1
  have hsep2 : SeparatesAffine unitTriangle {v} (prefixMap 2 le_rfl) := by
    rw [separatesAffine_iff]
    refine ⟨fun d hd => ?_, fun c hc => ?_⟩
    · rw [Set.mem_singleton_iff] at hd
      refine le_of_eq (ofLex.injective (funext fun j => ?_))
      fin_cases j <;> simp [prefixMap, ψs, hd, v] <;> rfl
    · dsimp only [prefixMap]
      rw [lexPiAffine_apply, toLex_fin2_nonneg_iff]
      have hc' := (mem_unitTriangle_iff c).1 hc
      rcases eq_or_lt_of_le hc'.2.1 with hc1_eq | hc1_pos
      · refine Or.inr ⟨?_, ?_⟩
        · change yCoordAffine c = 0
          exact hc1_eq.symm
        · change 0 ≤ oneSubXCoordAffine c
          rw [oneSubXCoordAffine_apply]
          linarith [hc'.2.2]
      · refine Or.inl ?_
        change 0 < yCoordAffine c
        exact hc1_pos
  have hsep_all : ∀ (i : ℕ) (hi : i ≤ 2), SeparatesAffine unitTriangle {v} (prefixMap i hi) := by
    intro i hi
    rcases Nat.le_iff_lt_or_eq.mp hi with hi2 | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hi1 | rfl
      · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi1
        exact hsep0
      · exact hsep1
    · exact hsep2
  have hcomap2 : AffineSubspace.comap (prefixMap 2 le_rfl)
      ({0} : AffineSubspace ℝ (Lex (Fin 2 → ℝ))) = jointSupportingSubspace unitTriangle {v} := by
    rw [jointSupportingSubspace_unitTriangle_vertex]
    apply SetLike.coe_injective
    ext x
    simp only [AffineSubspace.coe_comap, Set.mem_preimage, AffineSubspace.coe_singleton,
      Set.mem_singleton_iff, SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_bot,
      vsub_eq_zero_iff_eq, prefixMap, lexPiAffine_apply]
    rw [← ofLex_inj, ofLex_toLex, ofLex_zero, funext_iff]
    constructor
    · intro h
      have h0 : (ψs 0) x = 0 := h 0
      have h1 : (ψs 1) x = 0 := h 1
      simp only [ψs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        yCoordAffine_apply, oneSubXCoordAffine_apply] at h0 h1
      ext j
      fin_cases j
      · dsimp; simp only [Pi.single_eq_same]; linarith
      · dsimp; simpa [v] using h0
    · intro h j
      fin_cases j <;> simp [ψs, h]
  have hprev : ∀ (i : ℕ) (hi : i < 2),
      ¬ (∀ d ∈ ({v} : Set (Fin 2 → ℝ)), ∀ c ∈ unitTriangle,
        prefixMap i hi.le d < prefixMap i hi.le c) ∧
      AffineSubspace.comap (prefixMap i hi.le)
        ({(0 : Lex (Fin i → ℝ))} : AffineSubspace ℝ (Lex (Fin i → ℝ))) ≠
        jointSupportingSubspace unitTriangle {v} ∧
      (∃ x ∈ (prefixMap i hi.le) ⁻¹' {0}, ∃ y ∈ (prefixMap i hi.le) ⁻¹' {0},
        ψs ⟨i, hi⟩ x ≠ ψs ⟨i, hi⟩ y) := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi1 | rfl
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi1
      refine ⟨fun h => (h v rfl v hvC).false, fun h => ?_, ?_⟩
      · have h0_in : (0 : Fin 2 → ℝ) ∈
            AffineSubspace.comap (prefixMap 0 (by omega))
              ({(0 : Lex (Fin 0 → ℝ))} : AffineSubspace ℝ (Lex (Fin 0 → ℝ))) := by
          rw [AffineSubspace.mem_comap, ← SetLike.mem_coe, AffineSubspace.coe_singleton,
            Set.mem_singleton_iff]
          exact lexPiAffine_finZero_apply _ 0
        rw [h, jointSupportingSubspace_unitTriangle_vertex, AffineSubspace.mem_mk',
          Submodule.mem_bot, vsub_eq_zero_iff_eq] at h0_in
        have h00 := congrFun h0_in 0
        simp at h00
      · have h0_pre : (0 : Fin 2 → ℝ) ∈ (prefixMap 0 (by omega)) ⁻¹' {0} := by
          rw [Set.mem_preimage, Set.mem_singleton_iff]
          exact lexPiAffine_finZero_apply _ 0
        have he1_pre : Pi.single (1 : Fin 2) (1 : ℝ) ∈ (prefixMap 0 (by omega)) ⁻¹' {0} := by
          rw [Set.mem_preimage, Set.mem_singleton_iff]
          exact lexPiAffine_finZero_apply _ _
        refine ⟨0, h0_pre, Pi.single 1 1, he1_pre, ?_⟩
        simp [ψs]
    · refine ⟨fun h => (h v rfl v hvC).false, fun h => ?_, ?_⟩
      · have h0_in : (0 : Fin 2 → ℝ) ∈
            AffineSubspace.comap (prefixMap 1 (by omega))
              ({(0 : Lex (Fin 1 → ℝ))} : AffineSubspace ℝ (Lex (Fin 1 → ℝ))) := by
          rw [AffineSubspace.mem_comap, ← SetLike.mem_coe, AffineSubspace.coe_singleton,
            Set.mem_singleton_iff]
          apply ofLex.injective
          ext j
          fin_cases j
          simp [prefixMap, ψs]
          rfl
        rw [h, jointSupportingSubspace_unitTriangle_vertex, AffineSubspace.mem_mk',
          Submodule.mem_bot, vsub_eq_zero_iff_eq] at h0_in
        have h00 := congrFun h0_in 0
        simp at h00
      · have h0_pre : (0 : Fin 2 → ℝ) ∈ (prefixMap 1 (by omega)) ⁻¹' {0} := by
          rw [Set.mem_preimage, Set.mem_singleton_iff]
          apply ofLex.injective
          ext j
          fin_cases j
          simp [prefixMap, ψs]
          rfl
        have hv_pre : v ∈ (prefixMap 1 (by omega)) ⁻¹' {0} := by
          rw [Set.mem_preimage, Set.mem_singleton_iff]
          apply ofLex.injective
          ext j
          fin_cases j
          simp [prefixMap, ψs, v]
          rfl
        refine ⟨0, h0_pre, v, hv_pre, ?_⟩
        simp [ψs, v]
  have hface_eq : ({v} : Set (Fin 2 → ℝ)) = unitTriangle ∩ (prefixMap 2 le_rfl) ⁻¹' {0} := by
    have hcoe := congrArg (SetLike.coe : AffineSubspace ℝ (Fin 2 → ℝ) → Set (Fin 2 → ℝ)) hcomap2
    rw [AffineSubspace.coe_comap, AffineSubspace.coe_singleton] at hcoe
    rw [hcoe, ← generatedFaceSet_eq_inter_jointSupportingSubspace unitTriangle_convex
        (convex_singleton v),
      generatedFaceSet_eq_self (convex_singleton v) isExtreme_unitTriangle_vertex]
  refine ⟨by simp, hsep_all, hprev, hcomap2, (separatesAffine_iff.1 hsep2).2, hface_eq⟩

/-- Non-vacuity witness on `Fin 2 → ℝ`: 1-step strict lexicographic separation between
`unitTriangle` and `{Pi.single 0 2}`, certifying disjointness via `disjoint_of_strict_affine_sep`.
-/
theorem facialReduction_strict_sep_witness :
    let D : Set (Fin 2 → ℝ) := {Pi.single (0 : Fin 2) (2 : ℝ)}
    let ψs : Fin 1 → ((Fin 2 → ℝ) →ᵃ[ℝ] ℝ) := fun _ => oneSubXCoordAffine
    let f : (Fin 2 → ℝ) →ᵃ[ℝ] Lex (Fin 1 → ℝ) := lexPiAffine ψs
    (1 ≤ Module.finrank ℝ (Fin 2 → ℝ)) ∧
    SeparatesAffine unitTriangle D f ∧
    (∀ d ∈ D, ∀ c ∈ unitTriangle, f d < f c) ∧
    unitTriangle ∩ D = ∅ := by
  let D : Set (Fin 2 → ℝ) := {Pi.single (0 : Fin 2) (2 : ℝ)}
  let ψs : Fin 1 → ((Fin 2 → ℝ) →ᵃ[ℝ] ℝ) := fun _ => oneSubXCoordAffine
  let f : (Fin 2 → ℝ) →ᵃ[ℝ] Lex (Fin 1 → ℝ) := lexPiAffine ψs
  have hstrict : ∀ d ∈ D, ∀ c ∈ unitTriangle, f d < f c := by
    intro d hd c hc
    rw [Set.mem_singleton_iff] at hd
    have hc' := (mem_unitTriangle_iff c).1 hc
    dsimp only [f]
    rw [hd, lexPiAffine_apply, lexPiAffine_apply, toLex_fin1_lt_iff]
    simp only [ψs, oneSubXCoordAffine_apply]
    have hd0 : (Pi.single (0 : Fin 2) (2 : ℝ) : Fin 2 → ℝ) 0 = 2 := by simp
    linarith [hc'.2.1, hc'.2.2]
  have hsep : SeparatesAffine unitTriangle D f := by
    rw [separatesAffine_iff]
    refine ⟨fun d hd => ?_, fun c hc => ?_⟩
    · rw [Set.mem_singleton_iff] at hd
      dsimp only [f]
      rw [hd, lexPiAffine_apply]
      refine le_of_lt ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), ?_⟩
      change oneSubXCoordAffine (Pi.single (0 : Fin 2) (2 : ℝ)) < 0
      simp only [oneSubXCoordAffine_apply, Pi.single_eq_same]
      linarith
    · have hc' := (mem_unitTriangle_iff c).1 hc
      dsimp only [f]
      rw [lexPiAffine_apply, toLex_fin1_nonneg_iff]
      simp only [ψs, oneSubXCoordAffine_apply]
      linarith [hc'.2.1, hc'.2.2]
  exact ⟨by simp, hsep, hstrict, disjoint_of_strict_affine_sep hstrict⟩

end NonVacuityWitness

end Papers.arxiv_2609_05775
