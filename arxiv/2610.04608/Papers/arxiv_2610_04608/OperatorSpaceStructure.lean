module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Kumar Ray, "Unique operator space
   structures on a family of two dimensional Banach spaces", arXiv:2610.04608,
   https://arxiv.org/abs/2610.04608. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04608.ArcSpace
public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.Quantization

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Hom
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import PaperLib.Analysis.OperatorSpace.Ruan
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Operator Space Structures, Quantizations, and Uniqueness Criterion

This module formalizes Section 2 of Samya Kumar Ray, *Unique
operator space structures on a family of two dimensional Banach spaces* (`arXiv:2610.04608`):
- Ruan's abstract operator space axioms,
- concrete operator spaces `(X, i, H)` (,
  `\eqref{eq:concrete-matrix-norm}`) and Ruan's representation theorem (,
  `\eqref{eq:ruan-representation}`), proved unconditionally via
  `PaperLib.Analysis.OperatorSpace.Ruan`,
- minimal and maximal operator space quantizations `MIN(X)` and `MAX(X)`
  (`\eqref{eq:min-matrix-norm}`, `\eqref{eq:max-matrix-norm}`),
- the uniqueness criterion characterizing when `MIN(X) = MAX(X)` via complete contractivity of
  all contractive linear maps `MIN(X) → B(H)`, and
- the identification of the inherited operator space structure on any subspace `S ≤ C(K, ℂ)` over
  a compact topological space `K` with `MIN(S)`, specialized to `arcComplexSubspace θ`.

## Main declarations

- `Papers.arxiv_2610_04608.abstractOperatorSpace_axioms`: verification that any
  `OperatorSpace ℂ X` satisfies the three square-matrix axioms of Definition
  `def:abstract-operator-space`.
- `Papers.arxiv_2610_04608.ConcreteOperatorSpace`,
  `Papers.arxiv_2610_04608.ConcreteOperatorSpace.toOperatorSpace`,
  `Papers.arxiv_2610_04608.ConcreteOperatorSpace.toOperatorSpace_matrixNorm`,
  `Papers.arxiv_2610_04608.ConcreteOperatorSpace.isCompleteLinearIsometry_emb`: concrete
  operator space triples `(X, i, H)`, induced matrix norms `\eqref{eq:concrete-matrix-norm}`, and
  complete isometry of `i`.
- `Papers.arxiv_2610_04608.concreteMaxNormSet`,
  `Papers.arxiv_2610_04608.concreteMaxNorm`,
  `Papers.arxiv_2610_04608.concreteMaxNorm_le_maxQuantization`,
  `Papers.arxiv_2610_04608.minQuantization_le_concreteMaxNorm`,
  `Papers.arxiv_2610_04608.concreteMaxNorm_eq_maxQuantization`: concrete Hilbert-space
  contraction supremum `\eqref{eq:max-matrix-norm}` equal to `MAX(X)` and bounding `MIN(X)`.
- `Papers.arxiv_2610_04608.HasRuanRepresentation`,
  `Papers.arxiv_2610_04608.hasRuanRepresentation`,
  `Papers.arxiv_2610_04608.concreteMaxNorm_eq_minQuantization_of_forall_isCompleteContraction`,
  `Papers.arxiv_2610_04608.subsingleton_operatorSpace_of_forall_isCompleteContraction`,
  `Papers.arxiv_2610_04608.minQuantization_eq_maxQuantization_of_forall_isCompleteContraction`:
  unconditional Ruan representation and uniqueness of operator space structure.
- `Papers.arxiv_2610_04608.submodule_continuousMap_operatorSpace_eq_minQuantization`,
  `Papers.arxiv_2610_04608.arcComplexSubspace_operatorSpace_eq_minQuantization`: coincidence of
  the inherited C⋆-subspace operator space structure on `S ≤ C(K, ℂ)` (and `arcComplexSubspace θ`)
  with `MIN`.

## Source correspondence

Cites `circular_arcs_revised__2_.tex` (`arXiv:2610.04608`),
Section 2:
- : `abstractOperatorSpace_axioms`.
- , `\eqref{eq:concrete-matrix-norm}`:
  `ConcreteOperatorSpace`, `ConcreteOperatorSpace.toOperatorSpace`,
  `ConcreteOperatorSpace.toOperatorSpace_matrixNorm`,
  `ConcreteOperatorSpace.isCompleteLinearIsometry_emb`.
- , `\eqref{eq:ruan-representation}`: `HasRuanRepresentation`,
  `hasRuanRepresentation_iff`, `hasRuanRepresentation`.
- `\eqref{eq:min-matrix-norm}`, `\eqref{eq:max-matrix-norm}`: `concreteMaxNormSet`,
  `concreteMaxNorm`, `concreteMaxNorm_le_maxQuantization`, `minQuantization_le_concreteMaxNorm`,
  `concreteMaxNorm_eq_maxQuantization`, `minQuantization_matrixNorm_le_and_le_maxQuantization`.
- Uniqueness characterization & subspaces of `C(K)`:
  `concreteMaxNorm_eq_minQuantization_of_forall_isCompleteContraction`,
  `subsingleton_operatorSpace_of_forall_isCompleteContraction`,
  `minQuantization_eq_maxQuantization_of_forall_isCompleteContraction`,
  `submodule_continuousMap_operatorSpace_eq_minQuantization`,
  `arcComplexSubspace_operatorSpace_eq_minQuantization`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04608

open PaperLib
open scoped CStarAlgebra ComplexOrder Matrix

universe u v

/-! ### Abstract and Concrete Operator Spaces -/

/-- Any complex operator space `OperatorSpace ℂ X` satisfies the three square-matrix conditions of
Definition `def:abstract-operator-space`: agreement with `‖·‖` at `n = 1`, `L∞` norm on
block-diagonal sums `A ⊕ B`, and scalar bimodule submultiplicativity `‖A C B‖_n ≤ ‖A‖ ‖C‖_m ‖B‖`.
-/
theorem abstractOperatorSpace_axioms (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [OperatorSpace ℂ X] :
    (∀ v : X, OperatorSpace.matrixNorm ℂ 1 1 (Matrix.of fun _ _ ↦ v) = ‖v‖) ∧
      (∀ {m n : ℕ} (A : Matrix (Fin n) (Fin n) X) (B : Matrix (Fin m) (Fin m) X),
        OperatorSpace.matrixNorm ℂ (n + m) (n + m) (Matrix.finBlockDiag A B) =
          max (OperatorSpace.matrixNorm ℂ n n A) (OperatorSpace.matrixNorm ℂ m m B)) ∧
      (∀ {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
        (C : Matrix (Fin m) (Fin m) X),
        OperatorSpace.matrixNorm ℂ n n (Matrix.opBimodule A C B) ≤
          Matrix.l2OpNorm A * OperatorSpace.matrixNorm ℂ m m C * Matrix.l2OpNorm B) :=
  ⟨OperatorSpace.matrixNorm_one_one,
   fun A B ↦ OperatorSpace.ruan_blockDiag A B,
   fun A B C ↦ OperatorSpace.ruan_bimodule_le A C B⟩

/-- A concrete operator space triple `(X, i, H)`,
consisting of a complex Hilbert space `H` and a `ℂ`-linear isometry `i : X →ₗᵢ[ℂ] (H →L[ℂ] H)`. -/
structure ConcreteOperatorSpace (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Type (max u (v + 1)) where
  /-- Ambient complex Hilbert space `H`. -/
  H : Type v
  /-- Normed additive group structure on `H`. -/
  [instNormedAddCommGroup : NormedAddCommGroup H]
  /-- Complex inner product space structure on `H`. -/
  [instInnerProductSpace : InnerProductSpace ℂ H]
  /-- Completeness of the Hilbert space `H`. -/
  [instCompleteSpace : CompleteSpace H]
  /-- Linear isometric embedding `i : X →ₗᵢ[ℂ] B(H)`. -/
  emb : X →ₗᵢ[ℂ] (H →L[ℂ] H)

attribute [local instance] ConcreteOperatorSpace.instNormedAddCommGroup
  ConcreteOperatorSpace.instInnerProductSpace ConcreteOperatorSpace.instCompleteSpace

/-- Every concrete operator space `(X, i, H)` induces an abstract `OperatorSpace ℂ X` structure by
pulling back `ContinuousLinearMap.instOperatorSpace` along `c.emb`. -/
@[expose, instance_reducible]
def ConcreteOperatorSpace.toOperatorSpace {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (c : ConcreteOperatorSpace.{u, v} X) : OperatorSpace ℂ X :=
  ContinuousLinearMap.instOperatorSpace.comap c.emb

/-- Equation `\eqref{eq:concrete-matrix-norm}`: the `(m, n)` matrix norm induced by a concrete
operator space `(X, i, H)` is the operator norm of the block operator `(i(x_{ij}))` acting from
`ℓ²(Fin n, H)` to `ℓ²(Fin m, H)`. -/
@[simp]
theorem ConcreteOperatorSpace.toOperatorSpace_matrixNorm {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (c : ConcreteOperatorSpace.{u, v} X) (m n : ℕ)
    (x : Matrix (Fin m) (Fin n) X) :
    (c.toOperatorSpace).matrixNorm m n x = ‖ContinuousLinearMap.blockCLM (x.map c.emb)‖ := rfl

/-- When `X` is equipped with `c.toOperatorSpace`, the embedding `c.emb.toContinuousLinearMap`
into `H →L[ℂ] H` is a complete linear isometry. -/
theorem ConcreteOperatorSpace.isCompleteLinearIsometry_emb {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (c : ConcreteOperatorSpace.{u, v} X) :
    let _ : OperatorSpace ℂ X := c.toOperatorSpace
    c.emb.toContinuousLinearMap.IsCompleteLinearIsometry ℂ :=
  fun _ _ _ ↦ rfl

/-! ### Minimal and Maximal Quantizations and Concrete MAX Matrix Norm -/

/-- Sandwich inequality `\eqref{eq:min-matrix-norm}`–`\eqref{eq:max-matrix-norm}`: every compatible
operator space structure `O` on `X` lies between `MIN(X)` and `MAX(X)` at all matrix levels. -/
theorem minQuantization_matrixNorm_le_and_le_maxQuantization (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] (O : OperatorSpace ℂ X) (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) :
    (OperatorSpace.minQuantization ℂ X).matrixNorm m n x ≤ O.matrixNorm m n x ∧
      O.matrixNorm m n x ≤ (OperatorSpace.maxQuantization ℂ X).matrixNorm m n x :=
  ⟨OperatorSpace.minQuantization_le O m n x, OperatorSpace.le_maxQuantization O m n x⟩

/-- The set `{ ‖(T(x_{ij}))‖_{H^n → H^m} | H Hilbert space, T : X →L[ℂ] B(H), ‖T‖ ≤ 1 }`
appearing on the right-hand side of `\eqref{eq:max-matrix-norm}`. -/
@[expose]
def concreteMaxNormSet (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) : Set ℝ :=
  { r : ℝ | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (T : X →L[ℂ] (H →L[ℂ] H)),
    ‖T‖ ≤ 1 ∧ r = ‖ContinuousLinearMap.blockCLM (x.map T)‖ }

/-- Characterization of membership in `concreteMaxNormSet X m n x`. -/
@[simp]
lemma mem_concreteMaxNormSet_iff (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) (r : ℝ) :
    r ∈ concreteMaxNormSet X m n x ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (T : X →L[ℂ] (H →L[ℂ] H)),
        ‖T‖ ≤ 1 ∧ r = ‖ContinuousLinearMap.blockCLM (x.map T)‖ := Iff.rfl

/-- Concrete Hilbert-space contraction supremum `\eqref{eq:max-matrix-norm}` on
`Matrix (Fin m) (Fin n) X`. -/
@[expose]
def concreteMaxNorm (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) : ℝ :=
  sSup (concreteMaxNormSet X m n x)

/-- Definitional unfolding of `concreteMaxNorm X m n x` as `sSup (concreteMaxNormSet X m n x)`. -/
lemma concreteMaxNorm_def (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) :
    concreteMaxNorm X m n x = sSup (concreteMaxNormSet X m n x) := rfl

/-- Zero belongs to `concreteMaxNormSet X m n x`, witnessed by `H = EuclideanSpace ℂ (ULift Unit)`
and `T = 0`. -/
lemma zero_mem_concreteMaxNormSet (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) :
    0 ∈ concreteMaxNormSet X m n x := by
  let H₀ := EuclideanSpace ℂ (ULift.{u} Unit)
  refine ⟨H₀, inferInstance, inferInstance, inferInstance, 0, by simp, ?_⟩
  have hx0 : x.map (0 : X →L[ℂ] (H₀ →L[ℂ] H₀)) = 0 := by ext; rfl
  have hb0 : ContinuousLinearMap.blockCLM (0 : Matrix (Fin m) (Fin n) (H₀ →L[ℂ] H₀)) = 0 := by
    ext ξ i; simp
  rw [hx0, hb0, norm_zero]

/-- The defining set `concreteMaxNormSet X m n x` is nonempty. -/
lemma concreteMaxNormSet_nonempty (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) :
    (concreteMaxNormSet X m n x).Nonempty :=
  ⟨0, zero_mem_concreteMaxNormSet X m n x⟩

/-- Every element of `concreteMaxNormSet X m n x` is bounded above by the `MAX(X)` matrix norm. -/
lemma mem_concreteMaxNormSet_le_maxQuantization {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {m n : ℕ} {x : Matrix (Fin m) (Fin n) X} {r : ℝ}
    (hr : r ∈ concreteMaxNormSet X m n x) :
    r ≤ (OperatorSpace.maxQuantization ℂ X).matrixNorm m n x := by
  rcases hr with ⟨H, _, _, _, T, hT, rfl⟩
  have hT_contr : ∀ v : X, ‖T v‖ ≤ ‖v‖ := fun v ↦
    (T.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg v))
  let O_T : OperatorSpace ℂ X :=
    OperatorSpace.supComap (OperatorSpace.minQuantization ℂ X)
      ContinuousLinearMap.instOperatorSpace T hT_contr
  have hle_OT : ‖ContinuousLinearMap.blockCLM (x.map T)‖ ≤ O_T.matrixNorm m n x :=
    le_max_right _ _
  exact hle_OT.trans (OperatorSpace.le_maxQuantization O_T m n x)

/-- The defining set `concreteMaxNormSet X m n x` is bounded above. -/
lemma concreteMaxNormSet_bddAbove (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) :
    BddAbove (concreteMaxNormSet X m n x) :=
  ⟨(OperatorSpace.maxQuantization ℂ X).matrixNorm m n x,
    fun _ hr ↦ mem_concreteMaxNormSet_le_maxQuantization hr⟩

/-- Upper bound `concreteMaxNorm X m n x ≤ (OperatorSpace.maxQuantization ℂ X).matrixNorm m n x`.
-/
theorem concreteMaxNorm_le_maxQuantization (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) :
    concreteMaxNorm X m n x ≤ (OperatorSpace.maxQuantization ℂ X).matrixNorm m n x :=
  csSup_le (concreteMaxNormSet_nonempty X m n x)
    (fun _ hr ↦ mem_concreteMaxNormSet_le_maxQuantization hr)

/-- Realizing `H₀ = EuclideanSpace ℂ (ULift.{u} Unit)` (isometrically isomorphic to `ℂ`), every
contractive functional `φ : X →L[ℂ] ℂ` produces an element `Matrix.l2OpNorm (x.map φ)` in
`concreteMaxNormSet X m n x`. -/
private lemma l2OpNorm_mem_concreteMaxNormSet {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) {φ : X →L[ℂ] ℂ}
    (hφ : ‖φ‖ ≤ 1) :
    Matrix.l2OpNorm (x.map φ) ∈ concreteMaxNormSet X m n x := by
  let H₀ := EuclideanSpace ℂ (ULift.{u} Unit)
  let Tφ : X →L[ℂ] (H₀ →L[ℂ] H₀) := φ.smulRight (ContinuousLinearMap.id ℂ H₀)
  have hTφ_norm : ‖Tφ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound Tφ zero_le_one fun v ↦ ?_
    calc ‖Tφ v‖ = ‖φ v • ContinuousLinearMap.id ℂ H₀‖ := rfl
      _ = ‖φ v‖ * ‖ContinuousLinearMap.id ℂ H₀‖ := norm_smul _ _
      _ ≤ ‖φ v‖ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = ‖φ v‖ := mul_one _
      _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg v)
  refine ⟨H₀, inferInstance, inferInstance, inferInstance, Tφ, hTφ_norm, ?_⟩
  have hmap : x.map Tφ = (x.map φ).map fun c : ℂ ↦ c • ContinuousLinearMap.id ℂ H₀ := by
    ext i j; rfl
  rw [hmap, ← ContinuousLinearMap.scalarAmplifyCLM_def]
  refine le_antisymm ?_ (ContinuousLinearMap.norm_scalarAmplifyCLM_le (x.map φ))
  rw [Matrix.l2OpNorm_def]
  set Mφ := Matrix.toEuclideanRectCLM (x.map φ)
  refine ContinuousLinearMap.opNorm_le_bound Mφ (norm_nonneg _) fun w ↦ ?_
  let e₀ : H₀ := EuclideanSpace.single ⟨()⟩ (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [e₀]
  let ξ : PiLp 2 (fun _ : Fin n ↦ H₀) := WithLp.toLp 2 (fun j ↦ w j • e₀)
  have hξ : ‖ξ‖ = ‖w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [PiLp.norm_sq_eq_of_L2, ξ, norm_smul, he₀]
  have hBξ : ‖ContinuousLinearMap.scalarAmplifyCLM H₀ (x.map φ) ξ‖ = ‖Mφ w‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (ContinuousLinearMap.scalarAmplifyCLM H₀ (x.map φ) ξ).ofLp i =
        (Mφ w).ofLp i • e₀ := by
      simp [ξ, Mφ, Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]
    change ‖(ContinuousLinearMap.scalarAmplifyCLM H₀ (x.map φ) ξ).ofLp i‖ ^ 2 =
      ‖(Mφ w).ofLp i‖ ^ 2
    rw [hi, norm_smul, he₀, mul_one]
  rw [← hBξ, ← hξ]
  exact (ContinuousLinearMap.scalarAmplifyCLM H₀ (x.map φ)).le_opNorm ξ

/-- Lower bound `(OperatorSpace.minQuantization ℂ X).matrixNorm m n x ≤ concreteMaxNorm X m n x`,
obtained by embedding scalar functionals `X →L[ℂ] ℂ` into operators on the one-dimensional
Hilbert space `EuclideanSpace ℂ (ULift.{u} Unit)`. -/
theorem minQuantization_le_concreteMaxNorm (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) :
    (OperatorSpace.minQuantization ℂ X).matrixNorm m n x ≤ concreteMaxNorm X m n x := by
  refine (OperatorSpace.minQuantization_matrixNorm_le_iff x).mpr fun φ hφ ↦ ?_
  exact le_csSup (concreteMaxNormSet_bddAbove X m n x) (l2OpNorm_mem_concreteMaxNormSet m n x hφ)

/-! ### Ruan's Representation Property and Uniqueness Criterion -/

/-- Ruan's representation property (, `\eqref{eq:ruan-representation}`): every
abstract operator space structure `O` on `X` arises from a concrete Hilbert-space realization
`c : ConcreteOperatorSpace.{u, u} X`. -/
@[expose]
def HasRuanRepresentation (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∀ (O : OperatorSpace ℂ X), ∃ c : ConcreteOperatorSpace.{u, u} X, c.toOperatorSpace = O

/-- Characterization of `HasRuanRepresentation X`. -/
lemma hasRuanRepresentation_iff (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    HasRuanRepresentation X ↔
      ∀ (O : OperatorSpace ℂ X), ∃ c : ConcreteOperatorSpace.{u, u} X, c.toOperatorSpace = O :=
  Iff.rfl

/-- **Ruan's Theorem (, `\eqref{eq:ruan-representation}`)**: every abstract
complex operator space structure `O` on `X : Type u` arises from a concrete Hilbert-space
realization `c : ConcreteOperatorSpace.{u, u} X`. -/
theorem hasRuanRepresentation (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    HasRuanRepresentation X := by
  intro O
  obtain ⟨H, _, _, _, i, hi⟩ :=
    @OperatorSpace.exists_linearIsometry_completeLinearIsometry X _ _ O
  refine ⟨⟨H, i⟩, ?_⟩
  ext m n x
  rw [ConcreteOperatorSpace.toOperatorSpace_matrixNorm]
  have h1 := hi m n x
  rw [ContinuousLinearMap.matrixNorm_apply] at h1
  exact h1

/-- Equation `\eqref{eq:max-matrix-norm}`: the concrete Hilbert-space contraction supremum
`concreteMaxNorm X m n x` equals `(OperatorSpace.maxQuantization ℂ X).matrixNorm m n x`. -/
theorem concreteMaxNorm_eq_maxQuantization (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) :
    concreteMaxNorm X m n x = (OperatorSpace.maxQuantization ℂ X).matrixNorm m n x := by
  refine le_antisymm (concreteMaxNorm_le_maxQuantization X m n x) ?_
  obtain ⟨c, hc⟩ := hasRuanRepresentation X (OperatorSpace.maxQuantization ℂ X)
  let T : X →L[ℂ] (c.H →L[ℂ] c.H) := c.emb.toContinuousLinearMap
  have hT : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound T zero_le_one fun v ↦ by
    change ‖c.emb v‖ ≤ 1 * ‖v‖
    rw [c.emb.norm_map, one_mul]
  have hmem : (OperatorSpace.maxQuantization ℂ X).matrixNorm m n x ∈
      concreteMaxNormSet X m n x := by
    refine ⟨c.H, inferInstance, inferInstance, inferInstance, T, hT, ?_⟩
    rw [← hc, ConcreteOperatorSpace.toOperatorSpace_matrixNorm]
    rfl
  exact le_csSup (concreteMaxNormSet_bddAbove X m n x) hmem

/-- If every contractive linear map `MIN(X) →L[ℂ] B(H)` is completely contractive, then the
concrete maximal matrix norm `\eqref{eq:max-matrix-norm}` coincides with `MIN(X)` at all matrix
levels. -/
theorem concreteMaxNorm_eq_minQuantization_of_forall_isCompleteContraction
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hcc : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (u : MinOpSpace X →L[ℂ] (H →L[ℂ] H)), ‖u‖ ≤ 1 → u.IsCompleteContraction ℂ)
    (m n : ℕ) (x : Matrix (Fin m) (Fin n) X) :
    concreteMaxNorm X m n x = (OperatorSpace.minQuantization ℂ X).matrixNorm m n x := by
  refine le_antisymm ?_ (minQuantization_le_concreteMaxNorm X m n x)
  refine csSup_le (concreteMaxNormSet_nonempty X m n x) fun r hr ↦ ?_
  rcases hr with ⟨H, _, _, _, T, hT, rfl⟩
  let u : MinOpSpace X →L[ℂ] (H →L[ℂ] H) :=
    T.comp (MinOpSpace.ofMinCLM (𝕜 := ℂ) (E := X))
  have hu : ‖u‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound u zero_le_one fun z ↦ ?_
    calc ‖u z‖ = ‖T z.ofMin‖ := rfl
      _ ≤ ‖T‖ * ‖z.ofMin‖ := T.le_opNorm z.ofMin
      _ ≤ 1 * ‖z.ofMin‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ ≤ 1 * ‖z‖ := by rw [MinOpSpace.norm_ofMin]
  have hu_cc : u.IsCompleteContraction ℂ := hcc H u hu
  have hmat :=
    (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le u).mp hu_cc m n
      (x.map (MinOpSpace.toMin (𝕜 := ℂ) (E := X)))
  have hleft : (x.map (MinOpSpace.toMin (𝕜 := ℂ) (E := X))).map u = x.map T := by
    ext i j; rfl
  have hright : (x.map (MinOpSpace.toMin (𝕜 := ℂ) (E := X))).map MinOpSpace.ofMin = x := by
    ext i j; rfl
  rw [hleft, ContinuousLinearMap.matrixNorm_apply, MinOpSpace.matrixNorm_apply, hright] at hmat
  exact hmat

/-- Uniqueness criterion from Section 2: if every contractive linear map `MIN(X) →L[ℂ] B(H)` is
completely contractive, then `X` carries a unique compatible operator space structure
(`Subsingleton (OperatorSpace ℂ X)`). -/
theorem subsingleton_operatorSpace_of_forall_isCompleteContraction
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hcc : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (u : MinOpSpace X →L[ℂ] (H →L[ℂ] H)), ‖u‖ ≤ 1 → u.IsCompleteContraction ℂ) :
    Subsingleton (OperatorSpace ℂ X) := by
  refine ⟨fun O₁ O₂ ↦ ?_⟩
  suffices hmin : ∀ O : OperatorSpace ℂ X, O = OperatorSpace.minQuantization ℂ X by
    rw [hmin O₁, hmin O₂]
  intro O
  obtain ⟨c, rfl⟩ := hasRuanRepresentation X O
  ext m n x
  refine le_antisymm ?_ (OperatorSpace.minQuantization_le c.toOperatorSpace m n x)
  rw [ConcreteOperatorSpace.toOperatorSpace_matrixNorm]
  let T : X →L[ℂ] (c.H →L[ℂ] c.H) := c.emb.toContinuousLinearMap
  have hT : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun v ↦ ?_
    change ‖c.emb v‖ ≤ 1 * ‖v‖
    rw [c.emb.norm_map, one_mul]
  have hmem : ‖ContinuousLinearMap.blockCLM (x.map c.emb)‖ ∈ concreteMaxNormSet X m n x :=
    ⟨c.H, inferInstance, inferInstance, inferInstance, T, hT, rfl⟩
  exact (le_csSup (concreteMaxNormSet_bddAbove X m n x) hmem).trans
    (concreteMaxNorm_eq_minQuantization_of_forall_isCompleteContraction X hcc m n x).le

/-- Under the hypotheses of `subsingleton_operatorSpace_of_forall_isCompleteContraction`, the
minimal and maximal quantizations of `X` coincide. -/
theorem minQuantization_eq_maxQuantization_of_forall_isCompleteContraction
    (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hcc : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (u : MinOpSpace X →L[ℂ] (H →L[ℂ] H)), ‖u‖ ≤ 1 → u.IsCompleteContraction ℂ) :
    OperatorSpace.minQuantization ℂ X = OperatorSpace.maxQuantization ℂ X :=
  have : Subsingleton (OperatorSpace ℂ X) :=
    subsingleton_operatorSpace_of_forall_isCompleteContraction X hcc
  Subsingleton.elim _ _

/-! ### Subspaces of `C(K, ℂ)` Carry the Minimal Operator Space Structure -/

/-- Faithful `⋆`-representation of `CStarMatrix (Fin n) (Fin n) ℂ` on `PiLp 2 (fun _ : Fin n ↦ ℂ)`.
-/
private noncomputable def cstarMatrixComplexRep (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ]
      (PiLp 2 (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ ℂ)) where
  toFun Z :=
    ContinuousLinearMap.blockCLM
      ((CStarMatrix.ofMatrix.symm Z).map fun z : ℂ ↦ z • (1 : ℂ →L[ℂ] ℂ))
  map_smul' c Z := by
    have h : ((CStarMatrix.ofMatrix.symm (c • Z)).map fun z : ℂ ↦ z • (1 : ℂ →L[ℂ] ℂ)) =
        c • ((CStarMatrix.ofMatrix.symm Z).map fun z : ℂ ↦ z • (1 : ℂ →L[ℂ] ℂ)) := by
      ext i j; simp [mul_smul]
    rw [h, ContinuousLinearMap.blockCLM_smul]
    rfl
  map_zero' := by ext ξ i; simp
  map_add' Z₁ Z₂ := by
    have h : ((CStarMatrix.ofMatrix.symm (Z₁ + Z₂)).map fun z : ℂ ↦ z • (1 : ℂ →L[ℂ] ℂ)) =
        ((CStarMatrix.ofMatrix.symm Z₁).map fun z : ℂ ↦ z • (1 : ℂ →L[ℂ] ℂ)) +
          ((CStarMatrix.ofMatrix.symm Z₂).map fun z : ℂ ↦ z • (1 : ℂ →L[ℂ] ℂ)) := by
      ext i j; simp
    rw [h, ContinuousLinearMap.blockCLM_add]
  map_mul' Z₁ Z₂ := by
    ext ξ i
    simp only [ContinuousLinearMap.blockCLM_apply, Matrix.map_apply,
      smul_apply, one_apply_eq_self, smul_eq_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply]
    simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
    exact Finset.sum_comm
  map_star' Z := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro η ξ
    simp only [PiLp.inner_apply, ContinuousLinearMap.blockCLM_apply, Matrix.map_apply,
      smul_apply, one_apply_eq_self, smul_eq_mul,
      CStarMatrix.ofMatrix_symm_apply, CStarMatrix.star_apply, RCLike.inner_apply,
      starRingEnd_apply, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

private lemma cstarMatrixComplexRep_injective (n : ℕ) :
    Function.Injective (cstarMatrixComplexRep n) := by
  intro Z₁ Z₂ h
  ext i j
  have hv := congrArg (fun f ↦ f (PiLp.single 2 j (1 : ℂ)) i) h
  simpa [cstarMatrixComplexRep, PiLp.single_apply] using hv

/-- For any compact topological space `K` and any complex linear subspace `S ≤ C(K, ℂ)`, the
operator space structure inherited from `C(K, ℂ)` coincides identically with `MIN(S)`. -/
theorem submodule_continuousMap_operatorSpace_eq_minQuantization
    (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (S : Submodule ℂ C(K, ℂ)) :
    Submodule.instOperatorSpace S = OperatorSpace.minQuantization ℂ S := by
  let _ : PartialOrder C(K, ℂ) := CStarAlgebra.spectralOrder C(K, ℂ)
  have _ : StarOrderedRing C(K, ℂ) := CStarAlgebra.spectralOrderedRing C(K, ℂ)
  refine le_antisymm (fun m n x ↦ ?_) (OperatorSpace.minQuantization_le _)
  rw [Submodule.matrixNorm_apply, CStarAlgebra.matrixNorm_apply]
  let M : Matrix (Fin m) (Fin n) C(K, ℂ) := x.map S.subtype
  let X : CStarMatrix (Fin m) (Fin n) C(K, ℂ) := CStarMatrix.ofMatrix M
  set Cmin : ℝ := (OperatorSpace.minQuantization ℂ S).matrixNorm m n x
  have hCmin_nonneg : 0 ≤ Cmin := OperatorSpace.sSup_minNormSet_nonneg m n x
  let B := PiLp 2 (fun _ : Fin n ↦ ℂ) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ ℂ)
  let rep : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] B := cstarMatrixComplexRep n
  have hrep_cont : Continuous rep :=
    AddMonoidHomClass.continuous_of_bound rep 1 fun Z ↦ by
      rw [one_mul]
      exact (NonUnitalStarAlgHom.norm_map rep (cstarMatrixComplexRep_injective n) Z).le
  let ofMatCLM : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    { toFun := CStarMatrix.ofMatrix
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hofMat_cont : Continuous ofMatCLM := ofMatCLM.continuous_of_finiteDimensional
  let ψ : CStarMatrix (Fin n) (Fin n) C(K, ℂ) →⋆ₙₐ[ℂ] C(K, B) :=
    { toFun Y :=
        { toFun ζ := rep (CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm Y).map fun f ↦ f ζ))
          continuous_toFun := by
            have hcont : Continuous (fun ζ : K ↦
                (CStarMatrix.ofMatrix.symm Y).map fun f : C(K, ℂ) ↦ f ζ) :=
              continuous_pi fun i ↦ continuous_pi fun j ↦
                (CStarMatrix.ofMatrix.symm Y i j).continuous
            exact hrep_cont.comp (hofMat_cont.comp hcont) }
      map_smul' c Y := ContinuousMap.ext fun ζ ↦ map_smul rep c _
      map_zero' := ContinuousMap.ext fun ζ ↦ map_zero rep
      map_add' Y₁ Y₂ := ContinuousMap.ext fun ζ ↦ map_add rep _ _
      map_mul' Y₁ Y₂ := ContinuousMap.ext fun ζ ↦ by
        have hmul : CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (Y₁ * Y₂)).map fun f ↦ f ζ) =
            CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm Y₁).map fun f ↦ f ζ) *
              CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm Y₂).map fun f ↦ f ζ) := by
          ext i j
          simp [CStarMatrix.mul_apply, Matrix.mul_apply, Finset.sum_apply]
        change rep _ = rep _ * rep _
        rw [hmul, map_mul]
      map_star' Y := ContinuousMap.ext fun ζ ↦ by
        have hstar :
            CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (star Y)).map fun f ↦ f ζ) =
              star (CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm Y).map fun f ↦ f ζ)) := by
          ext i j
          simp [CStarMatrix.star_apply]
        change rep _ = star (rep _)
        rw [hstar, map_star] }
  have hψ_inj : Function.Injective ψ := by
    intro Y₁ Y₂ h
    ext i j ζ
    have hζ := cstarMatrixComplexRep_injective n (congrFun (congrArg DFunLike.coe h) ζ)
    exact congrFun (congrFun (CStarMatrix.ofMatrix.injective hζ) i) j
  have hpoint : ∀ ζ : K, ‖(ψ (X.conjTranspose * X)) ζ‖ ≤ Cmin ^ 2 := by
    intro ζ
    let φζ : S →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ ζ).comp S.subtypeL
    have hφζ : ‖φζ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound φζ zero_le_one fun v ↦ ?_
      rw [one_mul]
      exact (ContinuousMap.norm_coe_le_norm (v : C(K, ℂ)) ζ).trans (Submodule.norm_coe v).le
    let Xζ : CStarMatrix (Fin m) (Fin n) ℂ := CStarMatrix.ofMatrix (x.map φζ)
    have hψζ : (ψ (X.conjTranspose * X)) ζ = rep (Xζ.conjTranspose * Xζ) := by
      change rep _ = rep _
      congr 1
      ext i j
      simp [X, Xζ, M, φζ, CStarMatrix.mul_apply, Finset.sum_apply]
    have hXζ_le : ‖Xζ‖ ≤ Cmin := by
      have hnorm : ‖Xζ‖ = Matrix.l2OpNorm (x.map φζ) := by
        rw [← CStarAlgebra.matrixNorm_apply, CStarAlgebra.instOperatorSpace_eq_self,
          OperatorSpace.matrixNorm_self]
      rw [hnorm]
      exact OperatorSpace.le_sSup_minNormSet x hφζ
    rw [hψζ, NonUnitalStarAlgHom.norm_map rep (cstarMatrixComplexRep_injective n),
      CStarMatrix.norm_conjTranspose_mul]
    exact pow_le_pow_left₀ (norm_nonneg Xζ) hXζ_le 2
  have hψ_norm : ‖ψ (X.conjTranspose * X)‖ ≤ Cmin ^ 2 :=
    (ContinuousMap.norm_le _ (sq_nonneg Cmin)).mpr hpoint
  have hsq : ‖X‖ ^ 2 ≤ Cmin ^ 2 := by
    calc ‖X‖ ^ 2 = ‖X.conjTranspose * X‖ := (CStarMatrix.norm_conjTranspose_mul X).symm
      _ = ‖ψ (X.conjTranspose * X)‖ := (NonUnitalStarAlgHom.norm_map ψ hψ_inj _).symm
      _ ≤ Cmin ^ 2 := hψ_norm
  exact (sq_le_sq₀ (norm_nonneg X) hCmin_nonneg).mp hsq

/-- Specialization to `arcComplexSubspace θ` (`E_θ ≤ C(K_θ, ℂ)`): for every `θ : ℝ` (and in
particular `0 ≤ θ`), the inherited operator space structure on `arcComplexSubspace θ` coincides
with `OperatorSpace.minQuantization ℂ (arcComplexSubspace θ)`. -/
theorem arcComplexSubspace_operatorSpace_eq_minQuantization (θ : ℝ) :
    Submodule.instOperatorSpace (arcComplexSubspace θ) =
      OperatorSpace.minQuantization ℂ (arcComplexSubspace θ) :=
  submodule_continuousMap_operatorSpace_eq_minQuantization (arcSet θ) (arcComplexSubspace θ)

end Papers.arxiv_2610_04608
