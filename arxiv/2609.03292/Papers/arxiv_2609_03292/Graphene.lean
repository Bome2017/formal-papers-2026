module

/- Source paper attribution (adapted work):
   Adapted from: George Henderson-Walshe (G. Henderson-Walshe), "The Buckyball Spectrum",
   arXiv:2609.03292v1 (2026-09-03), https://arxiv.org/abs/2609.03292v1.
   Copyright (c) 2026 George Henderson-Walshe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RepresentationTheory.Basic
import PaperLib.Analysis.InnerProductSpace.NumericalRange
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinite Graphene Honeycomb Lattice and Continuous Spectrum

This module formalizes the infinite graphene example from the "Further Applications" section of
George Henderson-Walshe, *The Buckyball Spectrum* (`arXiv:2609.03292`,
`buckyball_collated.tex`, lines 343–355).

## Main declarations

- **Symmetry group, Cayley graph, and group-algebra adjacency element**:
  - `grapheneReflectionAut`, `GrapheneGroup`, `grapheneTauX`, `grapheneTauY`, `grapheneReflS`,
    `grapheneGenSet`, `grapheneGraph`, `grapheneAdjElement`.
  - `grapheneReflS_mul_self`, `grapheneTauX_mul_grapheneTauY`,
    `grapheneReflS_conj_grapheneTauX`, `grapheneReflS_conj_grapheneTauY`,
    `one_notMem_grapheneGenSet`, `inv_grapheneGenSet`, `grapheneAdjElement_eq_sum`.
- **Euclidean honeycomb realization in `ℝ²`**:
  - `grapheneVertex`, `grapheneVertex_injective`, `grapheneVertex_mul_left_reflS`,
    `grapheneVertex_dist_sq_eq_one`.
- **2D Bloch representations over the torus `Circle × Circle`**:
  - `grapheneBlochMatrix`, `grapheneBlochRep`, `grapheneStructureFactor`,
    `grapheneBlochMatrix_adjElement`, `charpoly_grapheneBlochRep_adjElement`,
    `isRoot_charpoly_grapheneBlochRep_adjElement_iff`, `blochEigenvalues_eq_Icc`.
- **Bounded self-adjoint adjacency operator on `ℓ²(GrapheneGroup, ℂ)`**:
  - `grapheneRightShift`, `grapheneAdjOp`, `isSelfAdjoint_grapheneAdjOp`,
    `norm_grapheneAdjOp_le_three`, `spectrum_grapheneAdjOp`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_03292

open scoped ComplexInnerProductSpace Matrix Pointwise
open Polynomial

/-! ### 1. The Graphene Symmetry Group, Cayley Graph, and Adjacency Element -/

private lemma zmod2_cases (ε : ZMod 2) : ε = 0 ∨ ε = 1 := by
  fin_cases ε
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- The additive order-2 reflection `(a, b) ↦ (a, a - b)` on `ℤ × ℤ`. -/
private def grapheneReflectionAddAut : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (p.1, p.1 - p.2)
  invFun p := (p.1, p.1 - p.2)
  left_inv p := by rcases p with ⟨a, b⟩; simp
  right_inv p := by rcases p with ⟨a, b⟩; simp
  map_add' p q := by rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩; simp [Prod.ext_iff]; ring

private def grapheneReflectionMulAut : MulAut (Multiplicative (ℤ × ℤ)) :=
  AddEquiv.toMultiplicative grapheneReflectionAddAut

private theorem grapheneReflectionMulAut_mul_self :
    grapheneReflectionMulAut * grapheneReflectionMulAut = 1 := by
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  rcases h : Multiplicative.toAdd x with ⟨a, b⟩
  change grapheneReflectionAddAut (grapheneReflectionAddAut (Multiplicative.toAdd x)) =
    Multiplicative.toAdd x
  rw [h]; simp [grapheneReflectionAddAut]

/-- Action of `Multiplicative (ZMod 2)` on `Multiplicative (ℤ × ℤ)` sending `1 : ZMod 2` to the
order-2 reflection automorphism `(a, b) ↦ (a, a - b)`. -/
def grapheneReflectionAut : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ℤ × ℤ)) where
  toFun ε := if Multiplicative.toAdd ε = 0 then 1 else grapheneReflectionMulAut
  map_one' := by simp
  map_mul' ε₁ ε₂ := by
    have h₁ := zmod2_cases (Multiplicative.toAdd ε₁)
    have h₂ := zmod2_cases (Multiplicative.toAdd ε₂)
    change (if Multiplicative.toAdd ε₁ + Multiplicative.toAdd ε₂ = 0 then (1 : MulAut _)
        else grapheneReflectionMulAut) =
      (if Multiplicative.toAdd ε₁ = 0 then 1 else grapheneReflectionMulAut) *
        (if Multiplicative.toAdd ε₂ = 0 then 1 else grapheneReflectionMulAut)
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      simp [h₁, h₂, zmod2_one_add_one, grapheneReflectionMulAut_mul_self]

/-- Unfolding `grapheneReflectionAut` at `0 : ZMod 2`. -/
theorem grapheneReflectionAut_ofAdd_zero :
    grapheneReflectionAut (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by
  simp [grapheneReflectionAut]

/-- Unfolding `grapheneReflectionAut` at `1 : ZMod 2` applied to `(a, b) : ℤ × ℤ`. -/
@[simp]
theorem grapheneReflectionAut_ofAdd_one_apply (a b : ℤ) :
    grapheneReflectionAut (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (a, b)) =
      Multiplicative.ofAdd (a, a - b) := by
  simp [grapheneReflectionAut, grapheneReflectionMulAut, grapheneReflectionAddAut]

/-- The symmetry group `ℤ² ⋊ (ℤ/2ℤ)` acting freely and transitively on infinite graphene. -/
abbrev GrapheneGroup : Type :=
  (Multiplicative (ℤ × ℤ)) ⋊[grapheneReflectionAut] (Multiplicative (ZMod 2))

private def gmk (a b : ℤ) (ε : ZMod 2) : GrapheneGroup :=
  SemidirectProduct.mk (Multiplicative.ofAdd (a, b)) (Multiplicative.ofAdd ε)

private lemma grapheneGroup_eq_gmk (g : GrapheneGroup) :
    ∃ (a b : ℤ) (ε : ZMod 2), g = gmk a b ε :=
  ⟨(Multiplicative.toAdd g.left).1, (Multiplicative.toAdd g.left).2,
    Multiplicative.toAdd g.right, SemidirectProduct.ext rfl rfl⟩

private lemma gmk_mul (a₁ b₁ a₂ b₂ : ℤ) (ε₁ ε₂ : ZMod 2) :
    gmk a₁ b₁ ε₁ * gmk a₂ b₂ ε₂ =
      gmk (a₁ + a₂) (if ε₁ = 0 then b₁ + b₂ else b₁ + (a₂ - b₂)) (ε₁ + ε₂) := by
  rcases zmod2_cases ε₁ with rfl | rfl <;>
    exact SemidirectProduct.ext (by simp [gmk, ← ofAdd_add]) (by simp [gmk])

/-- The lattice translation generator `τ_x = ((1, 0), 0)`. -/
def grapheneTauX : GrapheneGroup := SemidirectProduct.inl (Multiplicative.ofAdd (1, 0))

/-- The lattice translation generator `τ_y = ((0, 1), 0)`. -/
def grapheneTauY : GrapheneGroup := SemidirectProduct.inl (Multiplicative.ofAdd (0, 1))

/-- The reflection generator `s = ((0, 0), 1)`. -/
def grapheneReflS : GrapheneGroup := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))

/-- Definitional equation for `grapheneTauX`. -/
theorem grapheneTauX_def :
    grapheneTauX = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) := by rfl

/-- Definitional equation for `grapheneTauY`. -/
theorem grapheneTauY_def :
    grapheneTauY = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) := by rfl

/-- Definitional equation for `grapheneReflS`. -/
theorem grapheneReflS_def :
    grapheneReflS = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)) := by rfl

private lemma grapheneTauX_eq_gmk : grapheneTauX = gmk 1 0 0 := SemidirectProduct.ext rfl rfl
private lemma grapheneTauY_eq_gmk : grapheneTauY = gmk 0 1 0 := SemidirectProduct.ext rfl rfl
private lemma grapheneReflS_eq_gmk : grapheneReflS = gmk 0 0 1 := SemidirectProduct.ext rfl rfl
private lemma one_eq_gmk : (1 : GrapheneGroup) = gmk 0 0 0 := SemidirectProduct.ext rfl rfl

/-- The reflection generator `s` is an involution: `s * s = 1`. -/
@[simp]
theorem grapheneReflS_mul_self : grapheneReflS * grapheneReflS = 1 := by
  rw [grapheneReflS_eq_gmk, one_eq_gmk, gmk_mul]
  simp [zmod2_one_add_one]

/-- The inverse of `grapheneReflS` is itself. -/
@[simp]
theorem grapheneReflS_inv : grapheneReflS⁻¹ = grapheneReflS :=
  inv_eq_of_mul_eq_one_right grapheneReflS_mul_self

/-- The lattice translations `τ_x` and `τ_y` commute. -/
theorem grapheneTauX_mul_grapheneTauY :
    grapheneTauX * grapheneTauY = grapheneTauY * grapheneTauX := by
  rw [grapheneTauX_eq_gmk, grapheneTauY_eq_gmk, gmk_mul, gmk_mul]; simp

/-- Conjugation relation `s * τ_x * s = τ_x * τ_y`. -/
theorem grapheneReflS_conj_grapheneTauX :
    grapheneReflS * grapheneTauX * grapheneReflS = grapheneTauX * grapheneTauY := by
  rw [grapheneReflS_eq_gmk, grapheneTauX_eq_gmk, grapheneTauY_eq_gmk, gmk_mul, gmk_mul, gmk_mul]
  simp [zmod2_one_add_one]

/-- Conjugation relation `s * τ_y * s = τ_y⁻¹`. -/
theorem grapheneReflS_conj_grapheneTauY :
    grapheneReflS * grapheneTauY * grapheneReflS = grapheneTauY⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [grapheneReflS_eq_gmk, grapheneTauY_eq_gmk, one_eq_gmk, gmk_mul, gmk_mul, gmk_mul]
  simp [zmod2_one_add_one]

private lemma grapheneReflS_mul_tauX_eq_gmk : grapheneReflS * grapheneTauX = gmk 1 1 1 := by
  rw [grapheneReflS_eq_gmk, grapheneTauX_eq_gmk, gmk_mul]; simp

private lemma grapheneTauX_inv_eq_gmk : grapheneTauX⁻¹ = gmk (-1) 0 0 :=
  (eq_inv_of_mul_eq_one_left (by rw [grapheneTauX_eq_gmk, one_eq_gmk, gmk_mul]; simp)).symm

private lemma grapheneTauY_inv_eq_gmk : grapheneTauY⁻¹ = gmk 0 (-1) 0 :=
  (eq_inv_of_mul_eq_one_left (by rw [grapheneTauY_eq_gmk, one_eq_gmk, gmk_mul]; simp)).symm

private lemma grapheneReflS_mul_tauX_inv_mul_tauY_inv_eq_gmk :
    grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹ = gmk (-1) 0 1 := by
  rw [grapheneReflS_eq_gmk, grapheneTauX_inv_eq_gmk, grapheneTauY_inv_eq_gmk, gmk_mul, gmk_mul]
  simp

/-- The product `(s * τ_x) * (s * τ_x⁻¹ * τ_y⁻¹)` equals `1`. -/
theorem grapheneReflS_mul_tauX_mul_other :
    (grapheneReflS * grapheneTauX) * (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹) = 1 := by
  rw [grapheneReflS_mul_tauX_eq_gmk, grapheneReflS_mul_tauX_inv_mul_tauY_inv_eq_gmk, one_eq_gmk,
    gmk_mul]
  simp [zmod2_one_add_one]

/-- The inverse of `s * τ_x` is `s * τ_x⁻¹ * τ_y⁻¹`. -/
theorem grapheneReflS_mul_tauX_inv :
    (grapheneReflS * grapheneTauX)⁻¹ = grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹ :=
  inv_eq_of_mul_eq_one_right grapheneReflS_mul_tauX_mul_other

/-- The inverse of `s * τ_x⁻¹ * τ_y⁻¹` is `s * τ_x`. -/
theorem grapheneReflS_mul_tauX_inv_mul_tauY_inv_inv :
    (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹)⁻¹ = grapheneReflS * grapheneTauX := by
  rw [← grapheneReflS_mul_tauX_inv, inv_inv]

/-- The symmetric 3-element Cayley generating set `{s, s τ_x, s τ_x⁻¹ τ_y⁻¹}` for infinite
graphene. -/
def grapheneGenSet : Set GrapheneGroup :=
  {grapheneReflS, grapheneReflS * grapheneTauX, grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹}

/-- Definitional equation for `grapheneGenSet`. -/
theorem grapheneGenSet_def :
    grapheneGenSet =
      {grapheneReflS, grapheneReflS * grapheneTauX,
        grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹} := by rfl

/-- The identity does not lie in `grapheneGenSet`. -/
theorem one_notMem_grapheneGenSet : (1 : GrapheneGroup) ∉ grapheneGenSet := by
  rintro (h | h | h)
  · rw [one_eq_gmk, grapheneReflS_eq_gmk] at h
    exact absurd (congrArg (fun g => Multiplicative.toAdd g.right) h) (by decide)
  · rw [one_eq_gmk, grapheneReflS_mul_tauX_eq_gmk] at h
    exact absurd (congrArg (fun g => Multiplicative.toAdd g.right) h) (by decide)
  · rw [one_eq_gmk, grapheneReflS_mul_tauX_inv_mul_tauY_inv_eq_gmk] at h
    exact absurd (congrArg (fun g => Multiplicative.toAdd g.right) h) (by decide)

/-- The generating set `grapheneGenSet` is closed under inversion. -/
theorem inv_grapheneGenSet : grapheneGenSet⁻¹ = grapheneGenSet := by
  ext g
  simp only [Set.mem_inv, grapheneGenSet_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h)
    · left; rw [← inv_inv g, h, grapheneReflS_inv]
    · right; right; rw [← inv_inv g, h, grapheneReflS_mul_tauX_inv]
    · right; left; rw [← inv_inv g, h, grapheneReflS_mul_tauX_inv_mul_tauY_inv_inv]
  · rintro (rfl | rfl | rfl)
    · left; exact grapheneReflS_inv
    · right; right; exact grapheneReflS_mul_tauX_inv
    · right; left; exact grapheneReflS_mul_tauX_inv_mul_tauY_inv_inv

/-- The infinite honeycomb graph of graphene as `SimpleGraph.mulCayley grapheneGenSet`. -/
def grapheneGraph : SimpleGraph GrapheneGroup := SimpleGraph.mulCayley grapheneGenSet

/-- Definitional equation for `grapheneGraph`. -/
theorem grapheneGraph_def : grapheneGraph = SimpleGraph.mulCayley grapheneGenSet := by rfl

/-- Adjacency in `grapheneGraph` is right-multiplication by one of the three generators. -/
theorem grapheneGraph_adj_iff (u v : GrapheneGroup) :
    grapheneGraph.Adj u v ↔
      v = u * grapheneReflS ∨
        v = u * (grapheneReflS * grapheneTauX) ∨
        v = u * (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹) := by
  rw [grapheneGraph_def, SimpleGraph.mulCayley_adj]
  have hsymm : v⁻¹ * u ∈ grapheneGenSet ↔ u⁻¹ * v ∈ grapheneGenSet := by
    have : (v⁻¹ * u)⁻¹ = u⁻¹ * v := by simp
    rw [← this, ← Set.mem_inv, inv_grapheneGenSet]
  rw [hsymm, or_self]
  constructor
  · rintro ⟨_, h | h | h⟩
    · left; exact eq_mul_of_inv_mul_eq h
    · right; left; exact eq_mul_of_inv_mul_eq h
    · right; right; exact eq_mul_of_inv_mul_eq h
  · intro h
    have hmem : u⁻¹ * v ∈ grapheneGenSet := by
      rcases h with rfl | rfl | rfl <;> simp [grapheneGenSet_def]
    refine ⟨?_, hmem⟩
    rintro rfl
    exact one_notMem_grapheneGenSet (by simpa using hmem)

/-- The group-algebra adjacency element `v(M) = s (1 + τ_x + τ_x⁻¹ τ_y⁻¹)`. -/
noncomputable def grapheneAdjElement : MonoidAlgebra ℂ GrapheneGroup :=
  MonoidAlgebra.single grapheneReflS 1 *
    (1 + MonoidAlgebra.single grapheneTauX 1 +
      MonoidAlgebra.single (grapheneTauX⁻¹ * grapheneTauY⁻¹) 1)

/-- Definitional equation for `grapheneAdjElement`. -/
theorem grapheneAdjElement_def :
    grapheneAdjElement =
      MonoidAlgebra.single grapheneReflS 1 *
        (1 + MonoidAlgebra.single grapheneTauX 1 +
          MonoidAlgebra.single (grapheneTauX⁻¹ * grapheneTauY⁻¹) 1) := by rfl

/-- Expanding `v(M) = s (1 + τ_x + τ_x⁻¹ τ_y⁻¹)` into the sum of the three generators. -/
theorem grapheneAdjElement_eq_sum :
    grapheneAdjElement =
      MonoidAlgebra.single grapheneReflS 1 +
        MonoidAlgebra.single (grapheneReflS * grapheneTauX) 1 +
        MonoidAlgebra.single (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹) 1 := by
  rw [grapheneAdjElement_def, mul_add, mul_add, mul_one,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]

/-! ### 2. Euclidean Honeycomb Realization in `ℝ²` -/

/-- Embedding of `GrapheneGroup` into `ℝ²` realizing `grapheneGraph` as the unit-bond-length
Euclidean honeycomb lattice. -/
noncomputable def grapheneVertex (g : GrapheneGroup) : ℝ × ℝ :=
  let p := Multiplicative.toAdd g.left
  ((p.1 : ℝ) * Real.sqrt 3 / 2,
    -(3 / 2 : ℝ) * (p.1 : ℝ) + 3 * (p.2 : ℝ) +
      if Multiplicative.toAdd g.right = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))

private lemma grapheneVertex_gmk (a b : ℤ) (ε : ZMod 2) :
    grapheneVertex (gmk a b ε) =
      ((a : ℝ) * Real.sqrt 3 / 2,
        -(3 / 2 : ℝ) * (a : ℝ) + 3 * (b : ℝ) +
          if ε = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by rfl

private lemma int_three_mul_ne_pm_one (d : ℤ) :
    3 * (d : ℝ) ≠ 1 ∧ 3 * (d : ℝ) ≠ -1 := by
  have hne : |3 * (d : ℝ)| = 1 → False := by
    intro h
    have h1 : d ≤ 0 := by
      by_contra hlt; push Not at hlt
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlt
      linarith [(abs_le.mp h.le).2]
    have h2 : 0 ≤ d := by
      by_contra hlt; push Not at hlt
      have : (d : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hlt)
      linarith [(abs_le.mp h.le).1]
    have hd : d = 0 := le_antisymm h1 h2
    subst hd; norm_num at h
  exact ⟨fun h => hne (by rw [h]; norm_num), fun h => hne (by rw [h]; norm_num)⟩

/-- The Euclidean honeycomb embedding `grapheneVertex` is injective. -/
theorem grapheneVertex_injective : Function.Injective grapheneVertex := by
  intro g₁ g₂ h
  obtain ⟨a₁, b₁, ε₁, rfl⟩ := grapheneGroup_eq_gmk g₁
  obtain ⟨a₂, b₂, ε₂, rfl⟩ := grapheneGroup_eq_gmk g₂
  rw [grapheneVertex_gmk, grapheneVertex_gmk] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp only at hx hy
  have ha : a₁ = a₂ := by
    have : (a₁ : ℝ) = (a₂ : ℝ) := mul_right_cancel₀ (by positivity : Real.sqrt 3 ≠ 0) (by linarith)
    exact_mod_cast this
  subst ha
  have hdiff :
      3 * ((b₁ - b₂ : ℤ) : ℝ) =
        (if ε₂ = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) -
          (if ε₁ = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
    push_cast; linarith
  rcases zmod2_cases ε₁ with rfl | rfl <;> rcases zmod2_cases ε₂ with rfl | rfl
  · have hb : (b₁ - b₂ : ℤ) = 0 := by
      simp only [↓reduceIte, sub_self] at hdiff
      exact_mod_cast (by linarith : ((b₁ - b₂ : ℤ) : ℝ) = 0)
    rw [sub_eq_zero.mp hb]
  · simp only [↓reduceIte, one_ne_zero] at hdiff
    exact absurd (by linarith : 3 * ((b₁ - b₂ : ℤ) : ℝ) = -1) (int_three_mul_ne_pm_one _).2
  · simp only [↓reduceIte, one_ne_zero] at hdiff
    exact absurd (by linarith : 3 * ((b₁ - b₂ : ℤ) : ℝ) = 1) (int_three_mul_ne_pm_one _).1
  · have hb : (b₁ - b₂ : ℤ) = 0 := by
      simp only [one_ne_zero, ↓reduceIte, sub_self] at hdiff
      exact_mod_cast (by linarith : ((b₁ - b₂ : ℤ) : ℝ) = 0)
    rw [sub_eq_zero.mp hb]

/-- Left multiplication by `grapheneReflS` acts as the reflection `(x, y) ↦ (x, -y)` in `ℝ²`. -/
theorem grapheneVertex_mul_left_reflS (g : GrapheneGroup) :
    grapheneVertex (grapheneReflS * g) = ((grapheneVertex g).1, -(grapheneVertex g).2) := by
  obtain ⟨a, b, ε, rfl⟩ := grapheneGroup_eq_gmk g
  rw [grapheneReflS_eq_gmk, gmk_mul, grapheneVertex_gmk, grapheneVertex_gmk]
  rcases zmod2_cases ε with rfl | rfl
  · ext
    · simp
    · simp; ring
  · ext
    · simp
    · simp [zmod2_one_add_one]; ring

private lemma gmk_mul_gens (a b : ℤ) (ε : ZMod 2) :
    gmk a b ε * grapheneReflS = gmk a b (ε + 1) ∧
    gmk a b ε * (grapheneReflS * grapheneTauX) =
      gmk (a + 1) (if ε = 0 then b + 1 else b) (ε + 1) ∧
    gmk a b ε * (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹) =
      gmk (a - 1) (if ε = 0 then b else b - 1) (ε + 1) := by
  rw [grapheneReflS_mul_tauX_eq_gmk, grapheneReflS_mul_tauX_inv_mul_tauY_inv_eq_gmk,
    grapheneReflS_eq_gmk, gmk_mul, gmk_mul, gmk_mul]
  rcases zmod2_cases ε with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> simp [sub_eq_add_neg]

/-- Every edge of `grapheneGraph` has Euclidean squared distance `1` under `grapheneVertex`. -/
theorem grapheneVertex_dist_sq_eq_one {u v : GrapheneGroup} (h : grapheneGraph.Adj u v) :
    ((grapheneVertex v).1 - (grapheneVertex u).1) ^ 2 +
      ((grapheneVertex v).2 - (grapheneVertex u).2) ^ 2 = 1 := by
  obtain ⟨a, b, ε, rfl⟩ := grapheneGroup_eq_gmk u
  obtain ⟨h1, h2, h3⟩ := gmk_mul_gens a b ε
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [grapheneGraph_adj_iff] at h
  rcases h with rfl | rfl | rfl
  · rw [h1, grapheneVertex_gmk, grapheneVertex_gmk]
    rcases zmod2_cases ε with rfl | rfl <;>
      simp only [zmod2_one_add_one, zero_add, ↓reduceIte, one_ne_zero] <;> ring
  · rw [h2, grapheneVertex_gmk, grapheneVertex_gmk]
    rcases zmod2_cases ε with rfl | rfl <;>
      simp only [zmod2_one_add_one, zero_add, ↓reduceIte, one_ne_zero] <;>
      push_cast <;> nlinarith [hsq]
  · rw [h3, grapheneVertex_gmk, grapheneVertex_gmk]
    rcases zmod2_cases ε with rfl | rfl <;>
      simp only [zmod2_one_add_one, zero_add, ↓reduceIte, one_ne_zero] <;>
      push_cast <;> nlinarith [hsq]

/-! ### 3. 2D Bloch Representations over the Torus `Circle × Circle` -/

/-- Matrix of the 2D Bloch representation at torus parameter `(z₁, z₂) : Circle × Circle`. -/
noncomputable def grapheneBlochMatrix (z₁ z₂ : Circle) (g : GrapheneGroup) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let p := Multiplicative.toAdd g.left
  let χ₁ : ℂ := (z₁ : ℂ) ^ p.1 * (z₂ : ℂ) ^ p.2
  let χ₂ : ℂ := (z₁ : ℂ) ^ p.1 * (z₂ : ℂ) ^ (p.1 - p.2)
  if Multiplicative.toAdd g.right = 0 then
    Matrix.of ![![χ₁, 0], ![0, χ₂]]
  else
    Matrix.of ![![0, χ₁], ![χ₂, 0]]

private lemma grapheneBlochMatrix_gmk (z₁ z₂ : Circle) (a b : ℤ) (ε : ZMod 2) :
    grapheneBlochMatrix z₁ z₂ (gmk a b ε) =
      if ε = 0 then
        Matrix.of ![![(z₁ : ℂ) ^ a * (z₂ : ℂ) ^ b, 0],
          ![0, (z₁ : ℂ) ^ a * (z₂ : ℂ) ^ (a - b)]]
      else
        Matrix.of ![![0, (z₁ : ℂ) ^ a * (z₂ : ℂ) ^ b],
          ![(z₁ : ℂ) ^ a * (z₂ : ℂ) ^ (a - b), 0]] := by rfl

private lemma circle_zpow_add (z : Circle) (m n : ℤ) :
    (z : ℂ) ^ (m + n) = (z : ℂ) ^ m * (z : ℂ) ^ n :=
  zpow_add₀ (Circle.coe_ne_zero z) m n

private lemma grapheneBlochMatrix_one (z₁ z₂ : Circle) :
    grapheneBlochMatrix z₁ z₂ 1 = 1 := by
  rw [one_eq_gmk, grapheneBlochMatrix_gmk]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma grapheneBlochMatrix_mul (z₁ z₂ : Circle) (g₁ g₂ : GrapheneGroup) :
    grapheneBlochMatrix z₁ z₂ (g₁ * g₂) =
      grapheneBlochMatrix z₁ z₂ g₁ * grapheneBlochMatrix z₁ z₂ g₂ := by
  obtain ⟨a₁, b₁, ε₁, rfl⟩ := grapheneGroup_eq_gmk g₁
  obtain ⟨a₂, b₂, ε₂, rfl⟩ := grapheneGroup_eq_gmk g₂
  rw [gmk_mul, grapheneBlochMatrix_gmk, grapheneBlochMatrix_gmk, grapheneBlochMatrix_gmk]
  have hsub1 : a₁ + a₂ - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) := by ring
  have hsub2 : a₁ + a₂ - (b₁ + (a₂ - b₂)) = (a₁ - b₁) + b₂ := by ring
  rcases zmod2_cases ε₁ with rfl | rfl <;> rcases zmod2_cases ε₂ with rfl | rfl <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, zmod2_one_add_one, hsub1, hsub2, circle_zpow_add] <;>
    ring

/-- The 2-dimensional Bloch representation of `GrapheneGroup` parametrized by
`(z₁, z₂) : Circle × Circle`, induced from the character `(a, b) ↦ z₁^a z₂^b` on `ℤ²`. -/
noncomputable def grapheneBlochRep (z₁ z₂ : Circle) :
    Representation ℂ GrapheneGroup (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' (grapheneBlochMatrix z₁ z₂ g)
  map_one' := by rw [grapheneBlochMatrix_one, Matrix.toLin'_one]; rfl
  map_mul' g₁ g₂ := by rw [grapheneBlochMatrix_mul, Matrix.toLin'_mul]; rfl

/-- The matrix of `grapheneBlochRep z₁ z₂ g` in the standard basis is `grapheneBlochMatrix`. -/
@[simp]
theorem toMatrix'_grapheneBlochRep (z₁ z₂ : Circle) (g : GrapheneGroup) :
    LinearMap.toMatrix' (grapheneBlochRep z₁ z₂ g) = grapheneBlochMatrix z₁ z₂ g := by
  simp [grapheneBlochRep]

/-- On pure translations `((a, b), 0)`, `grapheneBlochRep z₁ z₂` acts diagonally. -/
theorem grapheneBlochMatrix_inl (z₁ z₂ : Circle) (a b : ℤ) :
    grapheneBlochMatrix z₁ z₂ (SemidirectProduct.inl (Multiplicative.ofAdd (a, b))) =
      Matrix.of ![![(z₁ : ℂ) ^ a * (z₂ : ℂ) ^ b, 0],
        ![0, (z₁ : ℂ) ^ a * (z₂ : ℂ) ^ (a - b)]] := by
  have h : SemidirectProduct.inl (Multiplicative.ofAdd (a, b)) = gmk a b 0 :=
    SemidirectProduct.ext rfl rfl
  rw [h, grapheneBlochMatrix_gmk]; simp

/-- On the reflection `s = ((0, 0), 1)`, `grapheneBlochRep z₁ z₂` acts by the swap matrix. -/
theorem grapheneBlochMatrix_reflS (z₁ z₂ : Circle) :
    grapheneBlochMatrix z₁ z₂ grapheneReflS = Matrix.of ![![0, 1], ![1, 0]] := by
  rw [grapheneReflS_eq_gmk, grapheneBlochMatrix_gmk]; simp

/-- The graphene Bloch structure factor `w(z₁, z₂) = 1 + z₁ + z₁⁻¹ z₂⁻¹` on the 2-torus. -/
noncomputable def grapheneStructureFactor (z₁ z₂ : Circle) : ℂ :=
  1 + (z₁ : ℂ) + (z₁ : ℂ)⁻¹ * (z₂ : ℂ)⁻¹

/-- Definitional equation for `grapheneStructureFactor`. -/
theorem grapheneStructureFactor_def (z₁ z₂ : Circle) :
    grapheneStructureFactor z₁ z₂ = 1 + (z₁ : ℂ) + (z₁ : ℂ)⁻¹ * (z₂ : ℂ)⁻¹ := by rfl

private lemma star_circle_coe (z : Circle) : star (z : ℂ) = (z : ℂ)⁻¹ := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

/-- The complex conjugate of `grapheneStructureFactor z₁ z₂` is `1 + z₁⁻¹ + z₁ z₂`. -/
theorem star_grapheneStructureFactor (z₁ z₂ : Circle) :
    star (grapheneStructureFactor z₁ z₂) = 1 + (z₁ : ℂ)⁻¹ + (z₁ : ℂ) * (z₂ : ℂ) := by
  rw [grapheneStructureFactor_def, star_add, star_add, star_one, star_mul,
    star_inv₀, star_inv₀, star_circle_coe, star_circle_coe, inv_inv, inv_inv, mul_comm (z₂ : ℂ)]

/-- Under `grapheneBlochRep z₁ z₂`, `grapheneAdjElement` has matrix `![![0, star w], ![w, 0]]`. -/
theorem grapheneBlochMatrix_adjElement (z₁ z₂ : Circle) :
    LinearMap.toMatrix' ((grapheneBlochRep z₁ z₂).asAlgebraHom grapheneAdjElement) =
      Matrix.of ![![0, star (grapheneStructureFactor z₁ z₂)],
        ![grapheneStructureFactor z₁ z₂, 0]] := by
  rw [grapheneAdjElement_eq_sum, star_grapheneStructureFactor, grapheneStructureFactor_def]
  simp only [map_add, Representation.asAlgebraHom_single_one,
    toMatrix'_grapheneBlochRep, grapheneBlochMatrix_reflS, grapheneReflS_mul_tauX_eq_gmk,
    grapheneReflS_mul_tauX_inv_mul_tauY_inv_eq_gmk, grapheneBlochMatrix_gmk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- The characteristic polynomial of the Bloch adjacency matrix is `X² - ‖w(z₁, z₂)‖²`. -/
theorem charpoly_grapheneBlochRep_adjElement (z₁ z₂ : Circle) :
    (LinearMap.toMatrix' ((grapheneBlochRep z₁ z₂).asAlgebraHom grapheneAdjElement)).charpoly =
      X ^ 2 - C ((‖grapheneStructureFactor z₁ z₂‖ : ℂ) ^ 2) := by
  rw [grapheneBlochMatrix_adjElement, Matrix.charpoly_fin_two]
  have htr : Matrix.trace (Matrix.of ![![(0 : ℂ), star (grapheneStructureFactor z₁ z₂)],
      ![grapheneStructureFactor z₁ z₂, 0]]) = 0 := by simp [Matrix.trace]
  have hdet : Matrix.det (Matrix.of ![![(0 : ℂ), star (grapheneStructureFactor z₁ z₂)],
      ![grapheneStructureFactor z₁ z₂, 0]]) =
      -((‖grapheneStructureFactor z₁ z₂‖ : ℂ) ^ 2) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub]
    congr 1
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  rw [htr, hdet, map_zero, zero_mul, sub_zero, map_neg, sub_eq_add_neg]

/-- The eigenvalues of the Bloch adjacency matrix at `(z₁, z₂)` are `± ‖w(z₁, z₂)‖`. -/
theorem isRoot_charpoly_grapheneBlochRep_adjElement_iff (z₁ z₂ : Circle) (μ : ℂ) :
    (LinearMap.toMatrix' ((grapheneBlochRep z₁ z₂).asAlgebraHom grapheneAdjElement)).charpoly.IsRoot
        μ ↔
      μ = (‖grapheneStructureFactor z₁ z₂‖ : ℂ) ∨ μ = -(‖grapheneStructureFactor z₁ z₂‖ : ℂ) := by
  rw [Polynomial.IsRoot, charpoly_grapheneBlochRep_adjElement]
  simp [sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- Triangle inequality bound `‖w(z₁, z₂)‖ ≤ 3` for the graphene structure factor. -/
theorem norm_grapheneStructureFactor_le_three (z₁ z₂ : Circle) :
    ‖grapheneStructureFactor z₁ z₂‖ ≤ 3 := by
  rw [grapheneStructureFactor_def]
  calc
    ‖(1 : ℂ) + (z₁ : ℂ) + (z₁ : ℂ)⁻¹ * (z₂ : ℂ)⁻¹‖
      ≤ ‖(1 : ℂ) + (z₁ : ℂ)‖ + ‖(z₁ : ℂ)⁻¹ * (z₂ : ℂ)⁻¹‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖(z₁ : ℂ)‖) + ‖(z₁ : ℂ)⁻¹‖ * ‖(z₂ : ℂ)⁻¹‖ := by
        gcongr; exacts [norm_add_le _ _, (norm_mul _ _).le]
    _ = 3 := by simp [norm_inv]; norm_num

/-- Along the slice `z₂ = 1`, `z₁ = Circle.exp t`, the structure factor equals `1 + 2 cos t`. -/
theorem grapheneStructureFactor_exp_one (t : ℝ) :
    grapheneStructureFactor (Circle.exp t) 1 = ((1 + 2 * Real.cos t : ℝ) : ℂ) := by
  rw [grapheneStructureFactor_def]
  simp only [Circle.coe_exp, Circle.coe_one, inv_one, mul_one]
  rw [← Complex.exp_neg, Complex.exp_mul_I]
  have hneg : -(↑t * Complex.I) = ↑(-t) * Complex.I := by push_cast; ring
  rw [hneg, Complex.exp_mul_I]; push_cast
  rw [Complex.cos_neg, Complex.sin_neg]; ring

/-- Every `r ∈ [0, 3]` occurs as `‖grapheneStructureFactor z₁ z₂‖` on the torus. -/
theorem exists_norm_grapheneStructureFactor_eq {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 3) :
    ∃ z₁ z₂ : Circle, ‖grapheneStructureFactor z₁ z₂‖ = r := by
  refine ⟨Circle.exp (Real.arccos ((r - 1) / 2)), 1, ?_⟩
  rw [grapheneStructureFactor_exp_one, Complex.norm_real, Real.norm_eq_abs,
    Real.cos_arccos (by linarith) (by linarith)]
  have hval : 1 + 2 * ((r - 1) / 2) = r := by ring
  rw [hval, abs_of_nonneg hr0]

/-- The union of all Bloch eigenvalues over the 2-torus `Circle × Circle` is exact `[-3, 3]`. -/
theorem blochEigenvalues_eq_Icc :
    {r : ℝ | ∃ z₁ z₂ : Circle,
        (LinearMap.toMatrix'
          ((grapheneBlochRep z₁ z₂).asAlgebraHom grapheneAdjElement)).charpoly.IsRoot (r : ℂ)} =
      Set.Icc (-3 : ℝ) 3 := by
  ext r
  simp only [Set.mem_ofPred_eq, isRoot_charpoly_grapheneBlochRep_adjElement_iff, Set.mem_Icc]
  constructor
  · rintro ⟨z₁, z₂, h | h⟩
    · have hr : r = ‖grapheneStructureFactor z₁ z₂‖ := by exact_mod_cast h
      have := norm_grapheneStructureFactor_le_three z₁ z₂
      have := norm_nonneg (grapheneStructureFactor z₁ z₂)
      constructor <;> linarith
    · have hr : r = -‖grapheneStructureFactor z₁ z₂‖ := by exact_mod_cast h
      have := norm_grapheneStructureFactor_le_three z₁ z₂
      have := norm_nonneg (grapheneStructureFactor z₁ z₂)
      constructor <;> linarith
  · rintro ⟨hm3, h3⟩
    by_cases hr : 0 ≤ r
    · obtain ⟨z₁, z₂, hw⟩ := exists_norm_grapheneStructureFactor_eq hr h3
      exact ⟨z₁, z₂, Or.inl (by rw [hw])⟩
    · push Not at hr
      obtain ⟨z₁, z₂, hw⟩ :=
        exists_norm_grapheneStructureFactor_eq (r := -r) (by linarith) (by linarith)
      refine ⟨z₁, z₂, Or.inr ?_⟩
      rw [hw]; push_cast; ring

/-! ### 4. Bounded Self-Adjoint Adjacency Operator on `ℓ²(GrapheneGroup, ℂ)` -/

private noncomputable abbrev GrapheneL2 := lp (fun _ : GrapheneGroup ↦ ℂ) 2

private lemma memℓp_comp_mulRight (k : GrapheneGroup) (f : GrapheneL2) :
    Memℓp (fun g : GrapheneGroup => f (g * k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hf := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hf
  exact (Equiv.mulRight k).summable_iff.mpr hf

/-- Right-translation shift operator `(R_k f)(g) = f(g * k)` on `ℓ²(GrapheneGroup, ℂ)`. -/
noncomputable def grapheneRightShift (k : GrapheneGroup) :
    lp (fun _ : GrapheneGroup ↦ ℂ) 2 →L[ℂ] lp (fun _ : GrapheneGroup ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun g => f (g * k), memℓp_comp_mulRight k f⟩
      map_add' := fun _ _ => by ext g; rfl
      map_smul' := fun _ _ => by ext g; rfl }
    1
    (fun f => by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      set shiftF : GrapheneL2 := ⟨fun g => f (g * k), memℓp_comp_mulRight k f⟩
      have hnorm : ‖shiftF‖ ^ (2 : ENNReal).toReal = ‖f‖ ^ (2 : ENNReal).toReal := by
        rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
        exact Equiv.tsum_eq (Equiv.mulRight k) (fun g => ‖f g‖ ^ (2 : ENNReal).toReal)
      have hsq : ‖shiftF‖ ^ (2 : ℕ) = ‖f‖ ^ (2 : ℕ) := by simpa using hnorm
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le)

/-- Pointwise evaluation of `grapheneRightShift`. -/
@[simp]
theorem grapheneRightShift_apply (k : GrapheneGroup)
    (f : lp (fun _ : GrapheneGroup ↦ ℂ) 2) (g : GrapheneGroup) :
    grapheneRightShift k f g = f (g * k) := by rfl

/-- The operator norm of every right-translation shift is at most `1`. -/
theorem norm_grapheneRightShift_le_one (k : GrapheneGroup) :
    ‖grapheneRightShift k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The Hilbert-space adjoint relation `⟪R_k f, h⟫ = ⟪f, R_{k⁻¹} h⟫`. -/
theorem inner_grapheneRightShift_left (k : GrapheneGroup)
    (f h : lp (fun _ : GrapheneGroup ↦ ℂ) 2) :
    ⟪grapheneRightShift k f, h⟫ = ⟪f, grapheneRightShift k⁻¹ h⟫ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simpa [grapheneRightShift_apply] using
    Equiv.tsum_eq (Equiv.mulRight k) (fun g => ⟪f g, h (g * k⁻¹)⟫)

/-- The bounded adjacency operator of infinite graphene on `ℓ²(GrapheneGroup, ℂ)`,
given by the sum of the three right-translation shifts in `grapheneGenSet`. -/
noncomputable def grapheneAdjOp :
    lp (fun _ : GrapheneGroup ↦ ℂ) 2 →L[ℂ] lp (fun _ : GrapheneGroup ↦ ℂ) 2 :=
  grapheneRightShift grapheneReflS +
    grapheneRightShift (grapheneReflS * grapheneTauX) +
    grapheneRightShift (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹)

/-- Definitional equation for `grapheneAdjOp`. -/
theorem grapheneAdjOp_def :
    grapheneAdjOp =
      grapheneRightShift grapheneReflS +
        grapheneRightShift (grapheneReflS * grapheneTauX) +
        grapheneRightShift (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹) := by rfl

/-- Pointwise evaluation of `grapheneAdjOp` sums `f` over the three honeycomb neighbors. -/
@[simp]
theorem grapheneAdjOp_apply (f : lp (fun _ : GrapheneGroup ↦ ℂ) 2) (g : GrapheneGroup) :
    grapheneAdjOp f g =
      f (g * grapheneReflS) +
        f (g * (grapheneReflS * grapheneTauX)) +
        f (g * (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹)) := by rfl

/-- The infinite graphene adjacency operator on `ℓ²(GrapheneGroup, ℂ)` is self-adjoint. -/
theorem isSelfAdjoint_grapheneAdjOp : IsSelfAdjoint grapheneAdjOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f h
  simp only [ContinuousLinearMap.coe_coe, grapheneAdjOp_def, add_apply,
    inner_add_left, inner_add_right, inner_grapheneRightShift_left,
    grapheneReflS_inv, grapheneReflS_mul_tauX_inv,
    grapheneReflS_mul_tauX_inv_mul_tauY_inv_inv]
  ring

/-- The operator norm of `grapheneAdjOp` is at most `3`. -/
theorem norm_grapheneAdjOp_le_three : ‖grapheneAdjOp‖ ≤ 3 := by
  rw [grapheneAdjOp_def]
  calc
    ‖grapheneRightShift grapheneReflS +
        grapheneRightShift (grapheneReflS * grapheneTauX) +
        grapheneRightShift (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹)‖
      ≤ ‖grapheneRightShift grapheneReflS +
          grapheneRightShift (grapheneReflS * grapheneTauX)‖ +
          ‖grapheneRightShift (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹)‖ :=
        norm_add_le _ _
    _ ≤ (‖grapheneRightShift grapheneReflS‖ +
          ‖grapheneRightShift (grapheneReflS * grapheneTauX)‖) +
          ‖grapheneRightShift (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (1 + 1) + 1 := by gcongr <;> exact norm_grapheneRightShift_le_one _
    _ = 3 := by norm_num

/-! #### Weyl Sequence Construction and Exact Continuous Spectrum -/

private def gmkEmb : (ℤ × ℤ) × ZMod 2 ↪ GrapheneGroup :=
  ⟨fun x => gmk x.1.1 x.1.2 x.2, by
    rintro ⟨⟨a₁, b₁⟩, ε₁⟩ ⟨⟨a₂, b₂⟩, ε₂⟩ h
    have hl := congrArg (fun g => Multiplicative.toAdd g.left) h
    have hr := congrArg (fun g => Multiplicative.toAdd g.right) h
    simp only [gmk, toAdd_ofAdd] at hl hr
    rcases Prod.mk.inj hl with ⟨rfl, rfl⟩
    rw [hr]⟩

private def grapheneBox (N : ℕ) : Finset GrapheneGroup :=
  ((Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ
    (Finset.univ : Finset (ZMod 2))).map gmkEmb

private lemma mem_grapheneBox_gmk_iff (N : ℕ) (a b : ℤ) (ε : ZMod 2) :
    gmk a b ε ∈ grapheneBox N ↔
      -(N : ℤ) ≤ a ∧ a ≤ (N : ℤ) ∧ -(N : ℤ) ≤ b ∧ b ≤ (N : ℤ) := by
  simp only [grapheneBox, Finset.mem_map, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
    and_true]
  constructor
  · rintro ⟨⟨⟨a', b'⟩, ε'⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, h⟩
    have := gmkEmb.injective (show gmkEmb ((a', b'), ε') = gmkEmb ((a, b), ε) from h)
    simp only [Prod.mk.injEq] at this
    rcases this with ⟨⟨rfl, rfl⟩, _⟩
    exact ⟨ha1, ha2, hb1, hb2⟩
  · rintro ⟨ha1, ha2, hb1, hb2⟩
    exact ⟨⟨⟨a, b⟩, ε⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩

private lemma card_grapheneBox (N : ℕ) : (grapheneBox N).card = 2 * (2 * N + 1) ^ 2 := by
  simp only [grapheneBox, Finset.card_map, Finset.card_product, Finset.card_univ, ZMod.card,
    Int.card_Icc]
  have h : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [h]; ring

private noncomputable def grapheneWeylFun (z₁ z₂ : Circle) (v : Fin 2 → ℂ) (N : ℕ)
    (g : GrapheneGroup) : ℂ :=
  if g ∈ grapheneBox N then
    let p := Multiplicative.toAdd g.left
    (z₁ : ℂ) ^ p.1 * (z₂ : ℂ) ^ p.2 *
      v (if Multiplicative.toAdd g.right = 0 then 0 else 1)
  else 0

private lemma grapheneWeylFun_memℓp (z₁ z₂ : Circle) (v : Fin 2 → ℂ) (N : ℕ) :
    Memℓp (grapheneWeylFun z₁ z₂ v N) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  exact summable_of_ne_finset_zero (s := grapheneBox N) fun g hg => by simp [grapheneWeylFun, hg]

private noncomputable def grapheneWeylVec (z₁ z₂ : Circle) (v : Fin 2 → ℂ) (N : ℕ) : GrapheneL2 :=
  ⟨grapheneWeylFun z₁ z₂ v N, grapheneWeylFun_memℓp z₁ z₂ v N⟩

private lemma grapheneWeylFun_gmk_of_mem {z₁ z₂ : Circle} {v : Fin 2 → ℂ} {N : ℕ}
    {a b : ℤ} {ε : ZMod 2} (hmem : gmk a b ε ∈ grapheneBox N) :
    grapheneWeylFun z₁ z₂ v N (gmk a b ε) =
      (z₁ : ℂ) ^ a * (z₂ : ℂ) ^ b * v (if ε = 0 then 0 else 1) := by
  simp only [grapheneWeylFun, hmem, ↓reduceIte]
  rfl

private lemma norm_grapheneWeylVec_sq (z₁ z₂ : Circle) (v : Fin 2 → ℂ) (N : ℕ) :
    ‖grapheneWeylVec z₁ z₂ v N‖ ^ 2 =
      ((2 * N + 1 : ℕ) : ℝ) ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have htsum := lp.norm_rpow_eq_tsum h2 (grapheneWeylVec z₁ z₂ v N)
  have hsq : ‖grapheneWeylVec z₁ z₂ v N‖ ^ 2 =
      ∑' g : GrapheneGroup, ‖grapheneWeylFun z₁ z₂ v N g‖ ^ 2 := by
    have hcoe : ∀ g, (grapheneWeylVec z₁ z₂ v N : GrapheneGroup → ℂ) g =
        grapheneWeylFun z₁ z₂ v N g := fun _ => rfl
    simpa [hcoe] using htsum
  rw [hsq, tsum_eq_sum (s := grapheneBox N) (fun g hg => by simp [grapheneWeylFun, hg])]
  simp only [grapheneBox, Finset.sum_map]
  rw [Finset.sum_product]
  have hinner : ∀ p ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ∑ ε : ZMod 2, ‖grapheneWeylFun z₁ z₂ v N (gmkEmb (p, ε))‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    intro p hp
    have hmem : ∀ ε : ZMod 2, gmk p.1 p.2 ε ∈ grapheneBox N := fun _ => by
      rw [mem_grapheneBox_gmk_iff]
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
    rw [Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide)
      (fun ε ⟨h0, h1⟩ => by rcases zmod2_cases ε with rfl | rfl <;> contradiction)]
    change ‖grapheneWeylFun z₁ z₂ v N (gmk p.1 p.2 0)‖ ^ 2 +
        ‖grapheneWeylFun z₁ z₂ v N (gmk p.1 p.2 1)‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2
    rw [grapheneWeylFun_gmk_of_mem (hmem 0), grapheneWeylFun_gmk_of_mem (hmem 1)]
    simp [norm_zpow, Circle.norm_coe]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_product, Int.card_Icc]
  have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [hcard, nsmul_eq_mul]; push_cast; ring

private lemma norm_grapheneWeylFun_le (z₁ z₂ : Circle) (v : Fin 2 → ℂ) (N : ℕ)
    (g : GrapheneGroup) :
    ‖grapheneWeylFun z₁ z₂ v N g‖ ≤ max ‖v 0‖ ‖v 1‖ := by
  by_cases hg : g ∈ grapheneBox N
  · simp only [grapheneWeylFun, hg, ↓reduceIte, norm_mul, norm_zpow, Circle.norm_coe,
      one_zpow, one_mul]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  · simp only [grapheneWeylFun, hg, ↓reduceIte, norm_zero]
    exact le_trans (norm_nonneg _) (le_max_left _ _)

private lemma grapheneWeyl_residual_interior (z₁ z₂ : Circle) (μ : ℂ) (v : Fin 2 → ℂ)
    (hv0 : star (grapheneStructureFactor z₁ z₂) * v 1 = μ * v 0)
    (hv1 : grapheneStructureFactor z₁ z₂ * v 0 = μ * v 1)
    {N : ℕ} (hN : 1 ≤ N) {g : GrapheneGroup} (hg : g ∈ grapheneBox (N - 1)) :
    ((μ • (1 : GrapheneL2 →L[ℂ] GrapheneL2) - grapheneAdjOp)
      (grapheneWeylVec z₁ z₂ v N)) g = 0 := by
  obtain ⟨a, b, ε, rfl⟩ := grapheneGroup_eq_gmk g
  rw [mem_grapheneBox_gmk_iff] at hg
  have hN' : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  rw [hN'] at hg
  obtain ⟨ha1, ha2, hb1, hb2⟩ := hg
  obtain ⟨h1, h2, h3⟩ := gmk_mul_gens a b ε
  have hu_mem : gmk a b ε ∈ grapheneBox N := by rw [mem_grapheneBox_gmk_iff]; omega
  have h1_mem : gmk a b (ε + 1) ∈ grapheneBox N := by rw [mem_grapheneBox_gmk_iff]; omega
  have h2_mem : gmk (a + 1) (if ε = 0 then b + 1 else b) (ε + 1) ∈ grapheneBox N := by
    rw [mem_grapheneBox_gmk_iff]; rcases zmod2_cases ε with rfl | rfl <;> simp <;> omega
  have h3_mem : gmk (a - 1) (if ε = 0 then b else b - 1) (ε + 1) ∈ grapheneBox N := by
    rw [mem_grapheneBox_gmk_iff]; rcases zmod2_cases ε with rfl | rfl <;> simp <;> omega
  change μ * grapheneWeylFun z₁ z₂ v N (gmk a b ε) -
      (grapheneWeylFun z₁ z₂ v N (gmk a b ε * grapheneReflS) +
        grapheneWeylFun z₁ z₂ v N (gmk a b ε * (grapheneReflS * grapheneTauX)) +
        grapheneWeylFun z₁ z₂ v N
          (gmk a b ε * (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹))) = 0
  rw [h1, h2, h3, grapheneWeylFun_gmk_of_mem hu_mem, grapheneWeylFun_gmk_of_mem h1_mem,
    grapheneWeylFun_gmk_of_mem h2_mem, grapheneWeylFun_gmk_of_mem h3_mem]
  have hz1_add := circle_zpow_add z₁
  have hz2_add := circle_zpow_add z₂
  have hz1_sub : ∀ m n : ℤ, (z₁ : ℂ) ^ (m - n) = (z₁ : ℂ) ^ m * (z₁ : ℂ) ^ (-n) :=
    fun m n => by rw [sub_eq_add_neg, hz1_add]
  have hz2_sub : ∀ m n : ℤ, (z₂ : ℂ) ^ (m - n) = (z₂ : ℂ) ^ m * (z₂ : ℂ) ^ (-n) :=
    fun m n => by rw [sub_eq_add_neg, hz2_add]
  rcases zmod2_cases ε with rfl | rfl
  · simp only [↓reduceIte, zero_add, one_ne_zero]
    rw [hz1_add a 1, hz2_add b 1, hz1_sub a 1]
    simp only [zpow_one, zpow_neg_one]
    have hcalc :
        (z₁ : ℂ) ^ a * (z₂ : ℂ) ^ b * v 1 +
          (z₁ : ℂ) ^ a * (z₁ : ℂ) * ((z₂ : ℂ) ^ b * (z₂ : ℂ)) * v 1 +
          (z₁ : ℂ) ^ a * (z₁ : ℂ)⁻¹ * (z₂ : ℂ) ^ b * v 1 =
        (z₁ : ℂ) ^ a * (z₂ : ℂ) ^ b * (star (grapheneStructureFactor z₁ z₂) * v 1) := by
      rw [star_grapheneStructureFactor]; ring
    rw [hcalc, hv0]; ring
  · simp only [one_ne_zero, ↓reduceIte, zmod2_one_add_one]
    rw [hz1_add a 1, hz1_sub a 1, hz2_sub b 1]
    simp only [zpow_one, zpow_neg_one]
    have hcalc :
        (z₁ : ℂ) ^ a * (z₂ : ℂ) ^ b * v 0 +
          (z₁ : ℂ) ^ a * (z₁ : ℂ) * (z₂ : ℂ) ^ b * v 0 +
          (z₁ : ℂ) ^ a * (z₁ : ℂ)⁻¹ * ((z₂ : ℂ) ^ b * (z₂ : ℂ)⁻¹) * v 0 =
        (z₁ : ℂ) ^ a * (z₂ : ℂ) ^ b * (grapheneStructureFactor z₁ z₂ * v 0) := by
      rw [grapheneStructureFactor_def]; ring
    rw [hcalc, hv1]; ring

private lemma grapheneWeyl_residual_exterior (z₁ z₂ : Circle) (μ : ℂ) (v : Fin 2 → ℂ)
    (N : ℕ) {g : GrapheneGroup} (hg : g ∉ grapheneBox (N + 1)) :
    ((μ • (1 : GrapheneL2 →L[ℂ] GrapheneL2) - grapheneAdjOp)
      (grapheneWeylVec z₁ z₂ v N)) g = 0 := by
  obtain ⟨a, b, ε, rfl⟩ := grapheneGroup_eq_gmk g
  rw [mem_grapheneBox_gmk_iff] at hg
  obtain ⟨h1, h2, h3⟩ := gmk_mul_gens a b ε
  have hu_nmem : gmk a b ε ∉ grapheneBox N := by rw [mem_grapheneBox_gmk_iff]; omega
  have h1_nmem : gmk a b ε * grapheneReflS ∉ grapheneBox N := by
    rw [h1, mem_grapheneBox_gmk_iff]; omega
  have h2_nmem : gmk a b ε * (grapheneReflS * grapheneTauX) ∉ grapheneBox N := by
    rw [h2, mem_grapheneBox_gmk_iff]; rcases zmod2_cases ε with rfl | rfl <;> simp <;> omega
  have h3_nmem : gmk a b ε * (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹) ∉ grapheneBox N := by
    rw [h3, mem_grapheneBox_gmk_iff]; rcases zmod2_cases ε with rfl | rfl <;> simp <;> omega
  change μ * grapheneWeylFun z₁ z₂ v N (gmk a b ε) -
      (grapheneWeylFun z₁ z₂ v N (gmk a b ε * grapheneReflS) +
        grapheneWeylFun z₁ z₂ v N (gmk a b ε * (grapheneReflS * grapheneTauX)) +
        grapheneWeylFun z₁ z₂ v N
          (gmk a b ε * (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹))) = 0
  simp [grapheneWeylFun, hu_nmem, h1_nmem, h2_nmem, h3_nmem]

private lemma norm_grapheneWeyl_residual_sq_le (z₁ z₂ : Circle) (μ : ℂ) (v : Fin 2 → ℂ)
    (hv0 : star (grapheneStructureFactor z₁ z₂) * v 1 = μ * v 0)
    (hv1 : grapheneStructureFactor z₁ z₂ * v 0 = μ * v 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖(μ • (1 : GrapheneL2 →L[ℂ] GrapheneL2) - grapheneAdjOp) (grapheneWeylVec z₁ z₂ v N)‖ ^ 2 ≤
      16 * ((2 * N + 1 : ℕ) : ℝ) * ((‖μ‖ + 3) * max ‖v 0‖ ‖v 1‖) ^ 2 := by
  classical
  set R : GrapheneL2 :=
    (μ • (1 : GrapheneL2 →L[ℂ] GrapheneL2) - grapheneAdjOp) (grapheneWeylVec z₁ z₂ v N)
  set collar : Finset GrapheneGroup := grapheneBox (N + 1) \ grapheneBox (N - 1)
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hsq : ‖R‖ ^ 2 = ∑' g : GrapheneGroup, ‖R g‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum h2 R
  rw [hsq, tsum_eq_sum (s := collar)]
  · have hpt : ∀ g ∈ collar, ‖R g‖ ^ 2 ≤ ((‖μ‖ + 3) * max ‖v 0‖ ‖v 1‖) ^ 2 := by
      intro g _
      have hnorm : ‖R g‖ ≤ (‖μ‖ + 3) * max ‖v 0‖ ‖v 1‖ := by
        change ‖μ * grapheneWeylFun z₁ z₂ v N g -
            (grapheneWeylFun z₁ z₂ v N (g * grapheneReflS) +
              grapheneWeylFun z₁ z₂ v N (g * (grapheneReflS * grapheneTauX)) +
              grapheneWeylFun z₁ z₂ v N
                (g * (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹)))‖ ≤ _
        calc
          _ ≤ ‖μ * grapheneWeylFun z₁ z₂ v N g‖ +
              ‖grapheneWeylFun z₁ z₂ v N (g * grapheneReflS) +
                grapheneWeylFun z₁ z₂ v N (g * (grapheneReflS * grapheneTauX)) +
                grapheneWeylFun z₁ z₂ v N
                  (g * (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹))‖ := norm_sub_le _ _
          _ ≤ ‖μ‖ * ‖grapheneWeylFun z₁ z₂ v N g‖ +
              (‖grapheneWeylFun z₁ z₂ v N (g * grapheneReflS)‖ +
                ‖grapheneWeylFun z₁ z₂ v N (g * (grapheneReflS * grapheneTauX))‖ +
                ‖grapheneWeylFun z₁ z₂ v N
                  (g * (grapheneReflS * grapheneTauX⁻¹ * grapheneTauY⁻¹))‖) := by
            gcongr
            · exact (norm_mul _ _).le
            · exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
          _ ≤ ‖μ‖ * max ‖v 0‖ ‖v 1‖ +
              (max ‖v 0‖ ‖v 1‖ + max ‖v 0‖ ‖v 1‖ + max ‖v 0‖ ‖v 1‖) := by
            gcongr <;> exact norm_grapheneWeylFun_le z₁ z₂ v N _
          _ = (‖μ‖ + 3) * max ‖v 0‖ ‖v 1‖ := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hsub : grapheneBox (N - 1) ⊆ grapheneBox (N + 1) := by
      intro g hg
      obtain ⟨a, b, ε, rfl⟩ := grapheneGroup_eq_gmk g
      rw [mem_grapheneBox_gmk_iff] at hg ⊢; omega
    have hcard : collar.card = 16 * (2 * N + 1) := by
      rw [Finset.card_sdiff_of_subset hsub, card_grapheneBox, card_grapheneBox]
      have hN1 : 2 * (N - 1) + 1 = 2 * N - 1 := by omega
      rw [hN1]
      have hle : 2 * (2 * N - 1) ^ 2 ≤ 2 * (2 * (N + 1) + 1) ^ 2 := by gcongr; omega
      zify [hle]
      have h2N : ((2 * N - 1 : ℕ) : ℤ) = 2 * (N : ℤ) - 1 := by omega
      rw [h2N]; ring
    calc
      ∑ g ∈ collar, ‖R g‖ ^ 2
        ≤ ∑ _g ∈ collar, ((‖μ‖ + 3) * max ‖v 0‖ ‖v 1‖) ^ 2 := Finset.sum_le_sum hpt
      _ = (collar.card : ℝ) * ((‖μ‖ + 3) * max ‖v 0‖ ‖v 1‖) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 16 * ((2 * N + 1 : ℕ) : ℝ) * ((‖μ‖ + 3) * max ‖v 0‖ ‖v 1‖) ^ 2 := by
          rw [hcard]; push_cast; ring
  · intro g hg
    simp only [collar, Finset.mem_sdiff, not_and, not_not] at hg
    by_cases hbig : g ∈ grapheneBox (N + 1)
    · rw [grapheneWeyl_residual_interior z₁ z₂ μ v hv0 hv1 hN (hg hbig)]; simp
    · rw [grapheneWeyl_residual_exterior z₁ z₂ μ v N hbig]; simp

/-- Every Bloch eigenvalue of `grapheneAdjElement` lies in `spectrum ℂ grapheneAdjOp`. -/
theorem mem_spectrum_grapheneAdjOp_of_bloch (z₁ z₂ : Circle) (μ : ℂ)
    (hμ : (LinearMap.toMatrix'
      ((grapheneBlochRep z₁ z₂).asAlgebraHom grapheneAdjElement)).charpoly.IsRoot μ) :
    μ ∈ spectrum ℂ grapheneAdjOp := by
  rw [spectrum.mem_iff]
  intro hunit
  obtain ⟨B, hB⟩ := hunit.exists_left_inv
  have hB_apply : ∀ ψ : GrapheneL2, B ((algebraMap ℂ _ μ - grapheneAdjOp) ψ) = ψ := fun ψ => by
    simpa [mul_apply_eq_comp] using congrArg (fun T : GrapheneL2 →L[ℂ] GrapheneL2 => T ψ) hB
  rw [isRoot_charpoly_grapheneBlochRep_adjElement_iff] at hμ
  set w : ℂ := grapheneStructureFactor z₁ z₂
  have hv_exists :
      ∃ v : Fin 2 → ℂ, (0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ∧
        star w * v 1 = μ * v 0 ∧ w * v 0 = μ * v 1 := by
    by_cases hw : w = 0
    · have hμ0 : μ = 0 := by rcases hμ with rfl | rfl <;> simp [w, hw]
      refine ⟨![1, 0], by norm_num, ?_, ?_⟩ <;> simp [hw, hμ0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hstarw : star w * w = (‖w‖ : ℂ) * (‖w‖ : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', sq]
      rcases hμ with hpos | hneg
      · refine ⟨![(‖w‖ : ℂ), w], ?_, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hw_pos]
          positivity
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hpos, hstarw]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hpos]; ring
      · refine ⟨![-(‖w‖ : ℂ), w], ?_, ?_, ?_⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hw_pos]
          positivity
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hneg, hstarw]; ring
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hneg]; ring
  obtain ⟨v, hv_pos, hv0, hv1⟩ := hv_exists
  have hbound : ∀ N : ℕ, 1 ≤ N →
      ((2 * N + 1 : ℕ) : ℝ) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤
        ‖B‖ ^ 2 * (16 * ((‖μ‖ + 3) * max ‖v 0‖ ‖v 1‖) ^ 2) := by
    intro N hN
    have hψ : ‖grapheneWeylVec z₁ z₂ v N‖ ≤
        ‖B‖ * ‖(μ • (1 : GrapheneL2 →L[ℂ] GrapheneL2) - grapheneAdjOp)
          (grapheneWeylVec z₁ z₂ v N)‖ := by
      have h1 := hB_apply (grapheneWeylVec z₁ z₂ v N)
      rw [Algebra.algebraMap_eq_smul_one] at h1
      calc
        ‖grapheneWeylVec z₁ z₂ v N‖
          = ‖B ((μ • (1 : GrapheneL2 →L[ℂ] GrapheneL2) - grapheneAdjOp)
              (grapheneWeylVec z₁ z₂ v N))‖ := by rw [h1]
        _ ≤ ‖B‖ * ‖(μ • (1 : GrapheneL2 →L[ℂ] GrapheneL2) - grapheneAdjOp)
              (grapheneWeylVec z₁ z₂ v N)‖ := B.le_opNorm _
    have hsq : ‖grapheneWeylVec z₁ z₂ v N‖ ^ 2 ≤
        ‖B‖ ^ 2 * ‖(μ • (1 : GrapheneL2 →L[ℂ] GrapheneL2) - grapheneAdjOp)
          (grapheneWeylVec z₁ z₂ v N)‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hψ 2
    rw [norm_grapheneWeylVec_sq] at hsq
    have hres := norm_grapheneWeyl_residual_sq_le z₁ z₂ μ v hv0 hv1 hN
    have hcomb := hsq.trans (mul_le_mul_of_nonneg_left hres (sq_nonneg _))
    have hposN : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt
    (‖B‖ ^ 2 * (16 * ((‖μ‖ + 3) * max ‖v 0‖ ‖v 1‖) ^ 2) / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2))
  have hb := hbound (N + 1) (Nat.succ_le_succ (Nat.zero_le N))
  have hgt : (N : ℝ) < ((2 * (N + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hlt : ‖B‖ ^ 2 * (16 * ((‖μ‖ + 3) * max ‖v 0‖ ‖v 1‖) ^ 2) <
      ((2 * (N + 1) + 1 : ℕ) : ℝ) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) :=
    (div_lt_iff₀ hv_pos).mp (hN.trans hgt)
  linarith

/-- The exact continuous spectrum of the infinite graphene adjacency operator on
`ℓ²(GrapheneGroup, ℂ)` is the closed interval `[-3, 3] ⊂ ℝ ⊂ ℂ`. -/
theorem spectrum_grapheneAdjOp :
    spectrum ℂ grapheneAdjOp = ((↑) : ℝ → ℂ) '' Set.Icc (-3 : ℝ) 3 := by
  ext μ
  constructor
  · intro hμ
    have hsub : grapheneAdjOp.numericalRange ⊆ {z : ℂ | z.im = 0} :=
      (ContinuousLinearMap.isSelfAdjoint_iff_im_eq_zero_on_numericalRange grapheneAdjOp).mp
        isSelfAdjoint_grapheneAdjOp
    have him : μ.im = 0 :=
      closure_minimal hsub (isClosed_eq Complex.continuous_im continuous_const)
        (ContinuousLinearMap.spectrum_subset_closure_numericalRange grapheneAdjOp hμ)
    have hnorm : ‖μ‖ ≤ 3 :=
      (ContinuousLinearMap.norm_le_numericalRadius_of_mem_spectrum hμ).trans
        ((ContinuousLinearMap.numericalRadius_le_opNorm grapheneAdjOp).trans
          norm_grapheneAdjOp_le_three)
    refine ⟨μ.re, ?_, Complex.ext rfl (by simp [him])⟩
    have habs : |μ.re| ≤ 3 := by
      calc
        |μ.re| = ‖(μ.re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖μ‖ := congrArg norm (Complex.ext rfl (by simp [him]))
        _ ≤ 3 := hnorm
    exact abs_le.mp habs
  · rintro ⟨r, hr, rfl⟩
    rw [← blochEigenvalues_eq_Icc] at hr
    obtain ⟨z₁, z₂, hroot⟩ := hr
    exact mem_spectrum_grapheneAdjOp_of_bloch z₁ z₂ (r : ℂ) hroot

end Papers.arxiv_2609_03292
