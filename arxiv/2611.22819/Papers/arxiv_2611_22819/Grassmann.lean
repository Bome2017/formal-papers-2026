module

/- Source paper attribution (adapted work):
   Authors: Ding Lu, Tom Werner, and Zhaojun Bai
   Title: Anderson Acceleration of SCF Iteration and Newton's Method for Solving Nonlinear
     Eigenvector Problems
   Source: arXiv:2611.22819 (v1), https://arxiv.org/abs/2611.22819
   Copyright © 2026 Ding Lu, Tom Werner, and Zhaojun Bai
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor the licensor endorse this formalization. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2611_22819.Basic
public import TauCeti.Topology.Grassmannian.Orthonormal

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Grassmannian Projector Embedding, SCF Regularity, and Retraction Maps

This module formalizes the orthogonal-projector embedding of the Grassmann manifold
`TauCeti.finiteGrassmannian 𝕜 k n`, the Grassmannian self-consistent field (SCF) fixed-point
map (`eq:scff`, `lem:grass_scf_smooth`), and the basis-free functional-calculus definitions and
core geometric identities for the Grassmannian exponential, logarithm, geodesic distance, and
parallel transport (`eq:expmapping`, `eq:logmapping`, `eq:paratransport`) over `[RCLike 𝕜]` (`ℝ`
or `ℂ`) with the Frobenius norm.

## Main declarations

* `Matrix.stiefelToFrame`, `Matrix.frameToStiefel`, `Matrix.stiefelSpan`,
  `Matrix.stiefelSpan_mul_unitary`, `Matrix.stiefelSpan_eq_iff`, `Matrix.stiefelSpan_surjective`:
  bridge between `Matrix.stiefelSet 𝕜 n k`, `TauCeti.finiteOrthonormalFrame 𝕜 k n`, and
  `TauCeti.finiteGrassmannian 𝕜 k n`.
* `Matrix.grassmannToProj`, `Matrix.grassmannToProj_stiefelSpan`,
  `Matrix.grassmannToProj_injective`, `Matrix.grassmannToProj_continuous`,
  `Matrix.grassmannToProj_isClosedEmbedding`, `Matrix.grassmannProjHomeomorph`:
  the orthogonal-projector embedding `V ↦ X * Xᴴ` into `Matrix (Fin n) (Fin n) 𝕜`.
* `Matrix.projBasis`, `Matrix.grassSCFSet`, `Matrix.grass_scf_singleValued`,
  `Matrix.grass_scf_smooth`: polar-orthonormalized basis selection, the Grassmannian SCF map
  (`eq:scff`), single-valuedness under an eigengap, and local continuity and differentiability
  (`lem:grass_scf_smooth`).
* `Matrix.grassExp`, `Matrix.grassLog`, `Matrix.grassDist`, `Matrix.grassTransOfLog`,
  `Matrix.grassTrans`, `Matrix.grassExp_mem_stiefelSet`, `Matrix.grassExp_mul_unitary`,
  `Matrix.grassLog_tangent`, `Matrix.grassLog_mul_unitary_right`,
  `Matrix.grassExp_grassLog_eq_mul_unitary`, `Matrix.stiefelSpan_grassExp_grassLog`,
  `Matrix.grassExp_grassLog_of_posDef`:
  basis-free Grassmannian exponential, logarithm, geodesic distance, parallel transport,
  Stiefel/tangency/unitary-equivariance properties, and polar inverse identities.

## Source correspondence

`local_acceleration_uiNEPv.tex` (`arXiv:2611.22819v1`):
* Section 2.3 (`\label{sec:aamanifold}`, `\label{eq:scff}`, `\label{lem:grass_scf_smooth}`,
  `\label{eq:expmapping}`, `\label{eq:logmapping}`, `\label{eq:paratransport}`):
  `Matrix.grassmannToProj`, `Matrix.projBasis`, `Matrix.grassSCFSet`,
  `Matrix.grass_scf_singleValued`, `Matrix.grass_scf_smooth`, `Matrix.grassExp`,
  `Matrix.grassLog`, `Matrix.grassDist`, `Matrix.grassTransOfLog`, `Matrix.grassTrans`.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2611_22819

open Matrix

/-! ### Canonical Grassmannian Carrier and Orthogonal Projector Bridge -/

section GrassmannProjector

variable {𝕜 : Type*} [RCLike 𝕜]

/-- View an `n × k` matrix `X ∈ stiefelSet 𝕜 n k` as an orthonormal `k`-frame in `Fin n → 𝕜`
whose `j`-th vector is the `j`-th column of `X`. -/
def stiefelToFrame {n k : ℕ} (X : Matrix (Fin n) (Fin k) 𝕜) (hX : X ∈ stiefelSet 𝕜 n k) :
    TauCeti.finiteOrthonormalFrame 𝕜 k n :=
  ⟨fun j i ↦ X i j, by
    rw [orthonormal_iff_ite]
    intro a b
    have hinner : ⟪(WithLp.toLp 2 (fun i ↦ X i a) : EuclideanSpace 𝕜 (Fin n)),
        WithLp.toLp 2 (fun i ↦ X i b)⟫_𝕜 = (Xᴴ * X) a b := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
        conjTranspose_apply, mul_comm]
    rw [hinner, conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.one_apply]⟩

/-- Definitional unfolding of `Matrix.stiefelToFrame`. -/
theorem stiefelToFrame_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) 𝕜) (hX : X ∈ stiefelSet 𝕜 n k) :
    (stiefelToFrame X hX : Fin k → Fin n → 𝕜) = fun j i ↦ X i j :=
  rfl

/-- Entrywise evaluation of `Matrix.stiefelToFrame`. -/
@[simp]
theorem stiefelToFrame_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) 𝕜) (hX : X ∈ stiefelSet 𝕜 n k)
    (j : Fin k) (i : Fin n) :
    (stiefelToFrame X hX).1 j i = X i j :=
  rfl

/-- Convert an orthonormal `k`-frame in `Fin n → 𝕜` into the `n × k` matrix whose columns are
the frame vectors. -/
def frameToStiefel {n k : ℕ} (f : TauCeti.finiteOrthonormalFrame 𝕜 k n) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  Matrix.of fun i j ↦ f.1 j i

/-- Definitional unfolding of `Matrix.frameToStiefel`. -/
theorem frameToStiefel_def {n k : ℕ} (f : TauCeti.finiteOrthonormalFrame 𝕜 k n) :
    frameToStiefel f = Matrix.of fun i j ↦ f.1 j i :=
  rfl

/-- Entrywise evaluation of `Matrix.frameToStiefel`. -/
@[simp]
theorem frameToStiefel_apply {n k : ℕ} (f : TauCeti.finiteOrthonormalFrame 𝕜 k n)
    (i : Fin n) (j : Fin k) :
    frameToStiefel f i j = f.1 j i :=
  rfl

/-- `frameToStiefel f` always lies in `stiefelSet 𝕜 n k`. -/
theorem frameToStiefel_mem_stiefelSet {n k : ℕ} (f : TauCeti.finiteOrthonormalFrame 𝕜 k n) :
    frameToStiefel f ∈ stiefelSet 𝕜 n k := by
  rw [mem_stiefelSet_iff]
  ext a b
  have hinner : ((frameToStiefel f)ᴴ * frameToStiefel f) a b =
      ⟪(WithLp.toLp 2 (f.1 a) : EuclideanSpace 𝕜 (Fin n)),
        WithLp.toLp 2 (f.1 b)⟫_𝕜 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
      conjTranspose_apply, mul_comm]
  rw [hinner, orthonormal_iff_ite.mp f.2 a b, Matrix.one_apply]

@[simp]
theorem frameToStiefel_stiefelToFrame {n k : ℕ} (X : Matrix (Fin n) (Fin k) 𝕜)
    (hX : X ∈ stiefelSet 𝕜 n k) :
    frameToStiefel (stiefelToFrame X hX) = X := by
  ext i j
  rfl

@[simp]
theorem stiefelToFrame_frameToStiefel {n k : ℕ} (f : TauCeti.finiteOrthonormalFrame 𝕜 k n) :
    stiefelToFrame (frameToStiefel f) (frameToStiefel_mem_stiefelSet f) = f := by
  ext j i
  rfl

/-- Continuity of `stiefelToFrame` on the subtype `stiefelSet 𝕜 n k`. -/
theorem continuous_stiefelToFrame {n k : ℕ} :
    Continuous (fun X : {X : Matrix (Fin n) (Fin k) 𝕜 // X ∈ stiefelSet 𝕜 n k} ↦
      stiefelToFrame X.1 X.2) := by
  unfold stiefelToFrame
  have hval : Continuous (fun X : {X : Matrix (Fin n) (Fin k) 𝕜 // X ∈ stiefelSet 𝕜 n k} ↦
      (X.1 : Fin n → Fin k → 𝕜)) := continuous_subtype_val
  exact Continuous.subtype_mk
    (continuous_pi fun j ↦ continuous_pi fun i ↦
      (continuous_apply_apply i j).comp hval) _

/-- Continuity of `frameToStiefel` on `TauCeti.finiteOrthonormalFrame 𝕜 k n`. -/
theorem continuous_frameToStiefel {n k : ℕ} :
    Continuous (frameToStiefel : TauCeti.finiteOrthonormalFrame 𝕜 k n → Matrix (Fin n) (Fin k) 𝕜) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)

/-- The `k`-dimensional subspace in `TauCeti.finiteGrassmannian 𝕜 k n` spanned by the columns of
`X ∈ stiefelSet 𝕜 n k`. -/
def stiefelSpan {n k : ℕ} (X : Matrix (Fin n) (Fin k) 𝕜) (hX : X ∈ stiefelSet 𝕜 n k) :
    TauCeti.finiteGrassmannian 𝕜 k n :=
  TauCeti.finiteGrassmannian.frameSpan (stiefelToFrame X hX).toFullRankFrame

/-- Definitional unfolding of `Matrix.stiefelSpan`. -/
theorem stiefelSpan_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) 𝕜) (hX : X ∈ stiefelSet 𝕜 n k) :
    stiefelSpan X hX =
      TauCeti.finiteGrassmannian.frameSpan (stiefelToFrame X hX).toFullRankFrame :=
  rfl

/-- Continuity of `stiefelSpan` on the subtype `stiefelSet 𝕜 n k`. -/
theorem continuous_stiefelSpan {n k : ℕ} :
    Continuous (fun X : {X : Matrix (Fin n) (Fin k) 𝕜 // X ∈ stiefelSet 𝕜 n k} ↦
      stiefelSpan X.1 X.2) :=
  TauCeti.finiteGrassmannian.continuous_frameSpan.comp
    (TauCeti.finiteOrthonormalFrame.continuous_toFullRankFrame.comp continuous_stiefelToFrame)

private lemma transpose_mem_unitaryGroup {k : ℕ} {Q : Matrix (Fin k) (Fin k) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) : Qᵀ ∈ unitaryGroup (Fin k) 𝕜 := by
  rw [mem_unitaryGroup_iff]
  have hQmul' : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  ext i j
  have hij := congrFun (congrFun hQmul' j) i
  simpa only [star_eq_conjTranspose, Matrix.mul_apply, transpose_apply, conjTranspose_apply,
    Matrix.one_apply, eq_comm, mul_comm] using hij

/-- Right multiplication by a unitary matrix does not change `stiefelSpan`. -/
theorem stiefelSpan_mul_unitary {n k : ℕ} {X : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) {Q : Matrix (Fin k) (Fin k) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    stiefelSpan (X * Q) (mul_mem_stiefelSet hX hQ) = stiefelSpan X hX := by
  let QT : unitaryGroup (Fin k) 𝕜 := ⟨Qᵀ, transpose_mem_unitaryGroup hQ⟩
  have hframe : stiefelToFrame (X * Q) (mul_mem_stiefelSet hX hQ) =
      QT • stiefelToFrame X hX := by
    ext j i
    simp [QT, Matrix.mul_apply, mul_comm]
  rw [stiefelSpan_def, hframe, TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_smul]
  rfl

/-- Two matrices in `stiefelSet 𝕜 n k` span the same Grassmannian point if and only if they differ
by right multiplication by a `k × k` unitary matrix. -/
theorem stiefelSpan_eq_iff {n k : ℕ} {X₁ X₂ : Matrix (Fin n) (Fin k) 𝕜}
    (hX₁ : X₁ ∈ stiefelSet 𝕜 n k) (hX₂ : X₂ ∈ stiefelSet 𝕜 n k) :
    stiefelSpan X₁ hX₁ = stiefelSpan X₂ hX₂ ↔
      ∃ Q ∈ unitaryGroup (Fin k) 𝕜, X₂ = X₁ * Q := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_eq_iff.mp h
    refine ⟨U.1ᵀ, transpose_mem_unitaryGroup U.2, ?_⟩
    ext i j
    have hij := congrFun (congrFun (congrArg Subtype.val hU) j) i
    simpa [Matrix.mul_apply, mul_comm] using hij.symm
  · rintro ⟨Q, hQ, rfl⟩
    exact (stiefelSpan_mul_unitary hX₁ hQ).symm

/-- Every `k`-dimensional subspace in `TauCeti.finiteGrassmannian 𝕜 k n` is the `stiefelSpan` of
some matrix in `stiefelSet 𝕜 n k`. -/
theorem stiefelSpan_surjective {n k : ℕ} (V : TauCeti.finiteGrassmannian 𝕜 k n) :
    ∃ (X : Matrix (Fin n) (Fin k) 𝕜) (hX : X ∈ stiefelSet 𝕜 n k), stiefelSpan X hX = V := by
  obtain ⟨f, hf⟩ := TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_surjective V
  refine ⟨frameToStiefel f, frameToStiefel_mem_stiefelSet f, ?_⟩
  change TauCeti.finiteGrassmannian.frameSpan
      (stiefelToFrame (frameToStiefel f) (frameToStiefel_mem_stiefelSet f)).toFullRankFrame = V
  rw [stiefelToFrame_frameToStiefel]
  exact hf

/-- The rank-`k` orthogonal projector `X * Xᴴ` associated with a Grassmannian point
`V : TauCeti.finiteGrassmannian 𝕜 k n` for any orthonormal basis `X` of `V`. -/
def grassmannToProj {n k : ℕ} (V : TauCeti.finiteGrassmannian 𝕜 k n) : Matrix (Fin n) (Fin n) 𝕜 :=
  let X := Classical.choose (stiefelSpan_surjective V)
  X * Xᴴ

/-- `grassmannToProj` maps `stiefelSpan X hX` to `X * Xᴴ`. -/
@[simp]
theorem grassmannToProj_stiefelSpan {n k : ℕ} {X : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) :
    grassmannToProj (stiefelSpan X hX) = X * Xᴴ := by
  dsimp [grassmannToProj]
  generalize_proofs hex
  set X' : Matrix (Fin n) (Fin k) 𝕜 := Classical.choose hex
  have hspec := Classical.choose_spec hex
  have hX' : X' ∈ stiefelSet 𝕜 n k := hspec.1
  have hspan : stiefelSpan X' hX' = stiefelSpan X hX := hspec.2
  obtain ⟨Q, hQ, hX'eq⟩ := (stiefelSpan_eq_iff hX hX').mp hspan.symm
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  calc X' * X'ᴴ = (X * Q) * (X * Q)ᴴ := by rw [hX'eq]
    _ = X * (Q * Qᴴ) * Xᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = X * Xᴴ := by rw [hQmul, Matrix.mul_one]

/-- Every orthogonal projector `grassmannToProj V` is Hermitian. -/
theorem grassmannToProj_isHermitian {n k : ℕ} (V : TauCeti.finiteGrassmannian 𝕜 k n) :
    (grassmannToProj V).IsHermitian := by
  obtain ⟨X, hX, rfl⟩ := stiefelSpan_surjective V
  rw [grassmannToProj_stiefelSpan hX, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

/-- Every orthogonal projector `grassmannToProj V` is idempotent. -/
theorem grassmannToProj_mul_self {n k : ℕ} (V : TauCeti.finiteGrassmannian 𝕜 k n) :
    grassmannToProj V * grassmannToProj V = grassmannToProj V := by
  obtain ⟨X, hX, rfl⟩ := stiefelSpan_surjective V
  rw [grassmannToProj_stiefelSpan hX]
  calc (X * Xᴴ) * (X * Xᴴ) = X * (Xᴴ * X) * Xᴴ := by simp only [Matrix.mul_assoc]
    _ = X * Xᴴ := by rw [conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.mul_one]

/-- Every orthogonal projector `grassmannToProj V` has trace `k`. -/
theorem grassmannToProj_trace {n k : ℕ} (V : TauCeti.finiteGrassmannian 𝕜 k n) :
    (grassmannToProj V).trace = (k : 𝕜) := by
  obtain ⟨X, hX, rfl⟩ := stiefelSpan_surjective V
  rw [grassmannToProj_stiefelSpan hX, trace_mul_comm,
    conjTranspose_mul_self_of_mem_stiefelSet hX, trace_one, Fintype.card_fin]

/-- Every orthogonal projector `grassmannToProj V` has rank `k`. -/
theorem grassmannToProj_rank {n k : ℕ} (V : TauCeti.finiteGrassmannian 𝕜 k n) :
    (grassmannToProj V).rank = k := by
  obtain ⟨X, hX, rfl⟩ := stiefelSpan_surjective V
  rw [grassmannToProj_stiefelSpan hX]
  have hge : k ≤ (X * Xᴴ).rank := by
    have h1 : (1 : Matrix (Fin k) (Fin k) 𝕜).rank = k := by
      rw [Matrix.rank_one, Fintype.card_fin]
    have hid : Xᴴ * ((X * Xᴴ) * X) = 1 := by
      calc Xᴴ * ((X * Xᴴ) * X) = (Xᴴ * X) * (Xᴴ * X) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.mul_one]
    calc k = (Xᴴ * ((X * Xᴴ) * X)).rank := by rw [hid, h1]
      _ ≤ ((X * Xᴴ) * X).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (X * Xᴴ).rank := Matrix.rank_mul_le_left _ _
  have hle : (X * Xᴴ).rank ≤ k :=
    (Matrix.rank_mul_le_left X Xᴴ).trans (by simpa [Fintype.card_fin] using Matrix.rank_le_width X)
  omega

/-- `grassmannToProj` is injective on `TauCeti.finiteGrassmannian 𝕜 k n`. -/
theorem grassmannToProj_injective {n k : ℕ} :
    Function.Injective
      (grassmannToProj : TauCeti.finiteGrassmannian 𝕜 k n → Matrix (Fin n) (Fin n) 𝕜) := by
  intro V₁ V₂ hV
  obtain ⟨X₁, hX₁, rfl⟩ := stiefelSpan_surjective V₁
  obtain ⟨X₂, hX₂, rfl⟩ := stiefelSpan_surjective V₂
  rw [grassmannToProj_stiefelSpan hX₁, grassmannToProj_stiefelSpan hX₂] at hV
  have hsub : ∀ {A B : Matrix (Fin n) (Fin k) 𝕜} (hA : A ∈ stiefelSet 𝕜 n k)
      (hB : B ∈ stiefelSet 𝕜 n k), A * Aᴴ = B * Bᴴ →
      Submodule.span 𝕜 (Set.range (stiefelToFrame A hA).1) ≤
        Submodule.span 𝕜 (Set.range (stiefelToFrame B hB).1) := by
    intro A B hA hB hAB
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hcol :
        (stiefelToFrame A hA).1 j = ∑ l : Fin k, (Bᴴ * A) l j • (stiefelToFrame B hB).1 l := by
      ext i
      have hmul : (A * (Aᴴ * A)) i j = (B * (Bᴴ * A)) i j := by
        rw [← Matrix.mul_assoc, hAB, Matrix.mul_assoc]
      rw [conjTranspose_mul_self_of_mem_stiefelSet hA, Matrix.mul_one] at hmul
      simp only [stiefelToFrame_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simpa [Matrix.mul_apply, mul_comm] using hmul
    rw [hcol]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))
  exact Subtype.ext (by
    change ((stiefelSpan X₁ hX₁ : TauCeti.finiteGrassmannian 𝕜 k n) : Submodule 𝕜 (Fin n → 𝕜)) =
      (stiefelSpan X₂ hX₂ : Submodule 𝕜 (Fin n → 𝕜))
    rw [stiefelSpan_def, stiefelSpan_def, TauCeti.finiteGrassmannian.coe_frameSpan,
      TauCeti.finiteGrassmannian.coe_frameSpan, TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame,
      TauCeti.finiteOrthonormalFrame.coe_toFullRankFrame]
    exact le_antisymm (hsub hX₁ hX₂ hV) (hsub hX₂ hX₁ hV.symm))

/-- `grassmannToProj` is continuous on `TauCeti.finiteGrassmannian 𝕜 k n`. -/
@[fun_prop]
theorem grassmannToProj_continuous {n k : ℕ} :
    Continuous
      (grassmannToProj : TauCeti.finiteGrassmannian 𝕜 k n → Matrix (Fin n) (Fin n) 𝕜) := by
  rw [TauCeti.finiteGrassmannian.isQuotientMap_frameSpan_toFullRankFrame.continuous_iff]
  have hcomp : (grassmannToProj ∘
      fun f : TauCeti.finiteOrthonormalFrame 𝕜 k n ↦
        TauCeti.finiteGrassmannian.frameSpan f.toFullRankFrame) =
      fun f ↦ frameToStiefel f * (frameToStiefel f)ᴴ := by
    ext1 f
    have hspan : TauCeti.finiteGrassmannian.frameSpan f.toFullRankFrame =
        stiefelSpan (frameToStiefel f) (frameToStiefel_mem_stiefelSet f) := by
      rw [stiefelSpan_def, stiefelToFrame_frameToStiefel]
    change grassmannToProj (TauCeti.finiteGrassmannian.frameSpan f.toFullRankFrame) = _
    rw [hspan, grassmannToProj_stiefelSpan]
  rw [hcomp]
  have hconj : Continuous (fun f : TauCeti.finiteOrthonormalFrame 𝕜 k n ↦ (frameToStiefel f)ᴴ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_star.comp ((continuous_apply_apply j i).comp continuous_frameToStiefel)
  exact continuous_frameToStiefel.matrix_mul hconj

/-- `grassmannToProj` is a closed topological embedding of `TauCeti.finiteGrassmannian 𝕜 k n` into
`Matrix (Fin n) (Fin n) 𝕜`. -/
theorem grassmannToProj_isClosedEmbedding {n k : ℕ} :
    Topology.IsClosedEmbedding
      (grassmannToProj : TauCeti.finiteGrassmannian 𝕜 k n → Matrix (Fin n) (Fin n) 𝕜) :=
  grassmannToProj_continuous.isClosedEmbedding grassmannToProj_injective

/-- `grassmannToProj` is a topological embedding of `TauCeti.finiteGrassmannian 𝕜 k n` into
`Matrix (Fin n) (Fin n) 𝕜`. -/
theorem grassmannToProj_isEmbedding {n k : ℕ} :
    Topology.IsEmbedding
      (grassmannToProj : TauCeti.finiteGrassmannian 𝕜 k n → Matrix (Fin n) (Fin n) 𝕜) :=
  grassmannToProj_isClosedEmbedding.isEmbedding

/-- The range of `grassmannToProj` is `{P | ∃ X ∈ stiefelSet 𝕜 n k, P = X * Xᴴ}`. -/
theorem grassmannToProj_range {n k : ℕ} :
    Set.range (grassmannToProj : TauCeti.finiteGrassmannian 𝕜 k n → Matrix (Fin n) (Fin n) 𝕜) =
      {P : Matrix (Fin n) (Fin n) 𝕜 | ∃ X ∈ stiefelSet 𝕜 n k, P = X * Xᴴ} := by
  ext P
  constructor
  · rintro ⟨V, rfl⟩
    obtain ⟨X, hX, rfl⟩ := stiefelSpan_surjective V
    exact ⟨X, hX, grassmannToProj_stiefelSpan hX⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨stiefelSpan X hX, grassmannToProj_stiefelSpan hX⟩

/-- Homeomorphism between `TauCeti.finiteGrassmannian 𝕜 k n` and the space of rank-`k` orthogonal
projectors `{P : Matrix (Fin n) (Fin n) 𝕜 | ∃ X ∈ stiefelSet 𝕜 n k, P = X * Xᴴ}`. -/
def grassmannProjHomeomorph (k n : ℕ) :
    TauCeti.finiteGrassmannian 𝕜 k n ≃ₜ
      {P : Matrix (Fin n) (Fin n) 𝕜 | ∃ X ∈ stiefelSet 𝕜 n k, P = X * Xᴴ} :=
  (grassmannToProj_isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr grassmannToProj_range)

@[simp]
theorem coe_grassmannProjHomeomorph_apply {n k : ℕ} (V : TauCeti.finiteGrassmannian 𝕜 k n) :
    ((grassmannProjHomeomorph (𝕜 := 𝕜) k n V :
      {P : Matrix (Fin n) (Fin n) 𝕜 | ∃ X ∈ stiefelSet 𝕜 n k, P = X * Xᴴ}) :
      Matrix (Fin n) (Fin n) 𝕜) = grassmannToProj V :=
  rfl

end GrassmannProjector

/-! ### Grassmannian SCF Fixed-Point Map and Lemma `lem:grass_scf_smooth` -/

section GrassmannSCF

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Polar-orthonormalized basis selection from an orthogonal projector `P` with respect to a
reference basis `M`: `P * M * (Mᴴ * P * M) ^ (-1 / 2)`. -/
def projBasis {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜) (P : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  P * M * (Mᴴ * P * M) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `Matrix.projBasis`. -/
theorem projBasis_def {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜) (P : Matrix (Fin n) (Fin n) 𝕜) :
    projBasis M P = P * M * (Mᴴ * P * M) ^ (-(1 / 2 : ℝ)) :=
  rfl

@[simp]
theorem projBasis_self {n k : ℕ} {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) :
    projBasis X (X * Xᴴ) = X := by
  rw [projBasis_def]
  have h1 : Xᴴ * (X * Xᴴ) * X = 1 := by
    calc Xᴴ * (X * Xᴴ) * X = (Xᴴ * X) * (Xᴴ * X) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.mul_one]
  have h2 : (X * Xᴴ) * X = X := by
    rw [Matrix.mul_assoc, conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.mul_one]
  rw [h1, CFC.one_rpow, h2, Matrix.mul_one]

private lemma projBasis_eq_mul_unitary {n k : ℕ} {M X : Matrix (Fin n) (Fin k) 𝕜}
    (hPos : (Mᴴ * (X * Xᴴ) * M).PosDef) :
    ∃ Q ∈ unitaryGroup (Fin k) 𝕜, projBasis M (X * Xᴴ) = X * Q := by
  set C : Matrix (Fin k) (Fin k) 𝕜 := Xᴴ * M
  have hCC : Cᴴ * C = Mᴴ * (X * Xᴴ) * M := by
    simp only [C, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hCC_pos : (Cᴴ * C).PosDef := hCC ▸ hPos
  set Q : Matrix (Fin k) (Fin k) 𝕜 := C * (Cᴴ * C) ^ (-(1 / 2 : ℝ))
  have hQ_st : Q ∈ stiefelSet 𝕜 k k := orth_mem_stiefelSet hCC_pos
  have hQ_mem : Q ∈ unitaryGroup (Fin k) 𝕜 := by
    rw [mem_unitaryGroup_iff']
    simpa [star_eq_conjTranspose] using conjTranspose_mul_self_of_mem_stiefelSet hQ_st
  refine ⟨Q, hQ_mem, ?_⟩
  rw [projBasis_def, ← hCC]
  simp only [Q, C, Matrix.mul_assoc]

/-- The set-valued Grassmannian SCF fixed-point map (`eq:scff`): all `k`-dimensional subspaces
spanned by lowest-`k` orthonormal eigenbases of `H X` for an orthonormal basis `X` of `V`. -/
def grassSCFSet {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (hH : IsHermitianValued H) (V : TauCeti.finiteGrassmannian 𝕜 k n) :
    Set (TauCeti.finiteGrassmannian 𝕜 k n) :=
  {W | ∃ (X : Matrix (Fin n) (Fin k) 𝕜) (hX : X ∈ stiefelSet 𝕜 n k)
      (Y : Matrix (Fin n) (Fin k) 𝕜) (hY : IsEigenbasisLowestK (H X) (hH X) Y),
      stiefelSpan X hX = V ∧ W = stiefelSpan Y hY.1}

/-- Definitional unfolding of `Matrix.grassSCFSet`. -/
theorem grassSCFSet_def {n k : ℕ} (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (hH : IsHermitianValued H) (V : TauCeti.finiteGrassmannian 𝕜 k n) :
    grassSCFSet H hH V =
      {W | ∃ (X : Matrix (Fin n) (Fin k) 𝕜) (hX : X ∈ stiefelSet 𝕜 n k)
          (Y : Matrix (Fin n) (Fin k) 𝕜) (hY : IsEigenbasisLowestK (H X) (hH X) Y),
          stiefelSpan X hX = V ∧ W = stiefelSpan Y hY.1} :=
  rfl

/-- Membership characterization for `Matrix.grassSCFSet`. -/
@[simp]
theorem mem_grassSCFSet_iff {n k : ℕ} {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {hH : IsHermitianValued H} {V W : TauCeti.finiteGrassmannian 𝕜 k n} :
    W ∈ grassSCFSet H hH V ↔
      ∃ (X : Matrix (Fin n) (Fin k) 𝕜) (hX : X ∈ stiefelSet 𝕜 n k)
        (Y : Matrix (Fin n) (Fin k) 𝕜) (hY : IsEigenbasisLowestK (H X) (hH X) Y),
        stiefelSpan X hX = V ∧ W = stiefelSpan Y hY.1 :=
  Iff.rfl

private lemma isEigenbasisLowestK_congr' {n k : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hEq : A = B)
    {Y : Matrix (Fin n) (Fin k) 𝕜} (hY : IsEigenbasisLowestK A hA Y) :
    IsEigenbasisLowestK B hB Y := by
  subst hEq
  exact hY

private lemma eigengap_congr' {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (hEq : A = B)
    (h : IsHermitian.eigengap hA hk₀ hk) : IsHermitian.eigengap hB hk₀ hk := by
  subst hEq
  exact h

/-- **Lemma `lem:grass_scf_smooth` (i)**: under right unitary invariance of `H` and an eigengap
at `H X`, `grassSCFSet H hH (stiefelSpan X hX)` is the singleton `{stiefelSpan Y hY.1}`. -/
theorem grass_scf_singleValued {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {hH : IsHermitianValued H} (hInv : IsRightUnitaryInvariant H)
    {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k)
    (hgap : IsHermitian.eigengap (hH X) hk₀ hk)
    {Y : Matrix (Fin n) (Fin k) 𝕜} (hY : IsEigenbasisLowestK (H X) (hH X) Y) :
    grassSCFSet H hH (stiefelSpan X hX) = {stiefelSpan Y hY.1} := by
  ext W
  simp only [mem_grassSCFSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨X', hX', Y', hY', hspan, rfl⟩
    obtain ⟨Q, hQ, rfl⟩ := (stiefelSpan_eq_iff hX hX').mp hspan.symm
    have hEq : H (X * Q) = H X := hInv X Q hQ
    have hY'' : IsEigenbasisLowestK (H X) (hH X) Y' :=
      isEigenbasisLowestK_congr' (hH (X * Q)) (hH X) hEq hY'
    obtain ⟨U, hU, rfl⟩ :=
      isEigenbasisLowestK_eq_mul_unitary_of_eigengap hk₀ hk (hH X) hgap hY hY''
    exact stiefelSpan_mul_unitary hY.1 hU
  · rintro rfl
    exact ⟨X, hX, Y, hY, rfl, rfl⟩

private def matVecEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) 𝕜 ≃L[ℝ] (Fin (n * n) → 𝕜) :=
  let e : Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[ℝ] (Fin (n * n) → 𝕜) :=
    { toFun := fun P idx ↦ let ij := finProdFinEquiv.symm idx; P ij.1 ij.2
      invFun := fun y ↦ Matrix.of fun i j ↦ y (finProdFinEquiv (i, j))
      left_inv := fun P ↦ by ext i j; simp
      right_inv := fun y ↦ by
        ext idx
        dsimp only
        rw [Matrix.of_apply, finProdFinEquiv.apply_symm_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { e with
    continuous_toFun := LinearMap.continuous_of_finiteDimensional e.toLinearMap
    continuous_invFun := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap }

private lemma symPart_add {m : Type*} (A B : Matrix m m 𝕜) :
    symPart (A + B) = symPart A + symPart B := by
  ext i j
  simp only [symPart_def, Matrix.add_apply, conjTranspose_add, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma symPart_real_smul {m : Type*} (r : ℝ) (A : Matrix m m 𝕜) :
    symPart (r • A) = r • symPart A := by
  ext i j
  simp only [symPart_def, Matrix.smul_apply, conjTranspose_smul, star_trivial, smul_eq_mul,
    Matrix.add_apply, Algebra.smul_def, RCLike.algebraMap_eq_ofReal]
  ring

private def gramSymLinearMap {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] Matrix (Fin k) (Fin k) 𝕜 :=
  let L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] Matrix (Fin k) (Fin k) 𝕜 :=
    { toFun := fun P ↦ Mᴴ * symPart P * M
      map_add' := fun A B ↦ by rw [symPart_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r A ↦ by rw [symPart_real_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

private def leftSymMulLinearMap {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
  let L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
    { toFun := fun P ↦ symPart P * M
      map_add' := fun A B ↦ by rw [symPart_add, Matrix.add_mul]
      map_smul' := fun r A ↦ by rw [symPart_real_smul, Matrix.smul_mul]; rfl }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

private def conjTransposeMatCLM (n k : ℕ) :
    Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] Matrix (Fin k) (Fin n) 𝕜 :=
  let L : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] Matrix (Fin k) (Fin n) 𝕜 :=
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun r A ↦ by rw [RingHom.id_apply, conjTranspose_smul, star_trivial] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

private def rectMulCLM (l m r : ℕ) :
    Matrix (Fin l) (Fin m) 𝕜 →L[ℝ] Matrix (Fin m) (Fin r) 𝕜 →L[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
  let L : Matrix (Fin l) (Fin m) 𝕜 →ₗ[ℝ]
      Matrix (Fin m) (Fin r) 𝕜 →L[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
    { toFun := fun A ↦
        let LA : Matrix (Fin m) (Fin r) 𝕜 →ₗ[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
          { toFun := fun B ↦ A * B
            map_add' := fun B C ↦ Matrix.mul_add A B C
            map_smul' := fun c B ↦ by simp [Matrix.mul_smul] }
        { LA with cont := LinearMap.continuous_of_finiteDimensional LA }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp [Matrix.smul_mul] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

private def grassProjExtension {n k : ℕ}
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (X₀ : Matrix (Fin n) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜 := by
  classical
  exact fun P ↦
    if gramSymLinearMap X₀ P ∈ {A : Matrix (Fin k) (Fin k) 𝕜 | (symPart A).PosDef} then
      H (projBasis X₀ (symPart P))
    else if hX : ∃ X ∈ stiefelSet 𝕜 n k, P = X * Xᴴ then H (Classical.choose hX)
    else H 0

private lemma grass_scf_isUIParam {n k : ℕ}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hH : IsHermitianValued H) (hInv : IsRightUnitaryInvariant H)
    {X₀ : Matrix (Fin n) (Fin k) 𝕜} (hX₀ : X₀ ∈ stiefelSet 𝕜 n k) :
    let e := matVecEquiv (𝕜 := 𝕜) n
    let ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin (n * n) → 𝕜) := fun X ↦ e (X * Xᴴ)
    let projBasisSym : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin k) 𝕜 :=
      fun P ↦ projBasis X₀ (symPart P)
    let U_pos : Set (Matrix (Fin n) (Fin n) 𝕜) :=
      (gramSymLinearMap X₀) ⁻¹' {A : Matrix (Fin k) (Fin k) 𝕜 | (symPart A).PosDef}
    let Hhat : (Fin (n * n) → 𝕜) → Matrix (Fin n) (Fin n) 𝕜 :=
      fun y ↦ grassProjExtension H X₀ (e.symm y)
    IsUIParam H ρ Hhat ∧ IsOpen U_pos ∧ X₀ * X₀ᴴ ∈ U_pos ∧
      ContDiffOn ℝ ⊤ projBasisSym U_pos ∧
      Set.EqOn Hhat (fun y ↦ H (projBasisSym (e.symm y))) (e.symm ⁻¹' U_pos) ∧
      projBasisSym (X₀ * X₀ᴴ) = X₀ := by
  classical
  intro e ρ projBasisSym U_pos Hhat
  have hU_pos_open : IsOpen U_pos :=
    isOpen_posDef_symPart.preimage (gramSymLinearMap X₀).continuous
  have hP₀_herm : (X₀ * X₀ᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP₀_Upos : X₀ * X₀ᴴ ∈ U_pos := by
    simp only [U_pos, Set.mem_preimage, Set.mem_ofPred_eq, gramSymLinearMap,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : X₀ᴴ * symPart (X₀ * X₀ᴴ) * X₀ = 1 := by
      rw [IsHermitian.symPart_eq hP₀_herm]
      calc X₀ᴴ * (X₀ * X₀ᴴ) * X₀ = (X₀ᴴ * X₀) * (X₀ᴴ * X₀) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [conjTranspose_mul_self_of_mem_stiefelSet hX₀, Matrix.mul_one]
    have h1_herm : (1 : Matrix (Fin k) (Fin k) 𝕜).IsHermitian := isHermitian_one
    rw [h1, IsHermitian.symPart_eq h1_herm]
    exact PosDef.one
  have hGram_herm : ∀ P : Matrix (Fin n) (Fin n) 𝕜, (gramSymLinearMap X₀ P).IsHermitian := by
    intro P
    change ((X₀ᴴ * symPart P) * X₀).IsHermitian
    simpa only [Matrix.mul_assoc] using isHermitian_conjTranspose_mul_mul X₀ (isHermitian_symPart P)
  have hGram_pos : ∀ P ∈ U_pos, (gramSymLinearMap X₀ P).PosDef := by
    intro P hP
    have hsym : (symPart (gramSymLinearMap X₀ P)).PosDef := hP
    rwa [IsHermitian.symPart_eq (hGram_herm P)] at hsym
  have hprojBasisSym_smooth : ContDiffOn ℝ ⊤ projBasisSym U_pos := by
    have h1 : ContDiff ℝ ⊤ (leftSymMulLinearMap X₀) := (leftSymMulLinearMap X₀).contDiff
    have h2 : ContDiffOn ℝ ⊤ (fun P : Matrix (Fin n) (Fin n) 𝕜 ↦
        (gramSymLinearMap X₀ P) ^ (-(1 / 2 : ℝ))) U_pos :=
      (contDiffOn_rpow_frobenius (-(1 / 2 : ℝ))).comp
        (gramSymLinearMap X₀).contDiff.contDiffOn hGram_pos
    have hmul : ContDiffOn ℝ ⊤ (fun P : Matrix (Fin n) (Fin n) 𝕜 ↦
        leftSymMulLinearMap X₀ P * (gramSymLinearMap X₀ P) ^ (-(1 / 2 : ℝ))) U_pos :=
      (rectMulCLM (𝕜 := 𝕜) n k k).isBoundedBilinearMap.contDiff.comp_contDiffOn
        (h1.contDiffOn.prodMk h2)
    refine hmul.congr fun P _ ↦ ?_
    simp only [projBasisSym, projBasis_def, leftSymMulLinearMap, gramSymLinearMap,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  have hUI : IsUIParam H ρ Hhat := by
    refine ⟨?_, ?_, ?_⟩
    · intro X _ Q hQ
      have hQmul : Q * Qᴴ = 1 := by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
      have hprod : (X * Q) * (X * Q)ᴴ = X * Xᴴ := by
        calc (X * Q) * (X * Q)ᴴ = X * (Q * Qᴴ) * Xᴴ := by
              simp only [conjTranspose_mul, Matrix.mul_assoc]
          _ = X * Xᴴ := by rw [hQmul, Matrix.mul_one]
      dsimp only [ρ]
      rw [hprod]
    · intro y
      dsimp [Hhat, grassProjExtension]
      split_ifs <;> exact hH _
    · intro X hX
      have hsym : e.symm (ρ X) = X * Xᴴ := e.symm_apply_apply (X * Xᴴ)
      have hXX_herm : (X * Xᴴ).IsHermitian := by
        rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
      dsimp [Hhat, grassProjExtension]
      rw [hsym]
      split_ifs with hmem hex
      · have hpos : (X₀ᴴ * (X * Xᴴ) * X₀).PosDef := by
          have := hGram_pos (X * Xᴴ) hmem
          simpa [gramSymLinearMap, IsHermitian.symPart_eq hXX_herm] using this
        obtain ⟨Q, hQ, hpb⟩ := projBasis_eq_mul_unitary hpos
        have hpb' : projBasisSym (X * Xᴴ) = X * Q := by
          simpa [projBasisSym, IsHermitian.symPart_eq hXX_herm] using hpb
        change H X = H (projBasisSym (X * Xᴴ))
        rw [hpb', hInv X Q hQ]
      · set X' : Matrix (Fin n) (Fin k) 𝕜 := Classical.choose hex
        have hX'_mem : X' ∈ stiefelSet 𝕜 n k := (Classical.choose_spec hex).1
        have hX'_proj : X * Xᴴ = X' * X'ᴴ := (Classical.choose_spec hex).2
        have hspan : stiefelSpan X hX = stiefelSpan X' hX'_mem :=
          grassmannToProj_injective (by
            rw [grassmannToProj_stiefelSpan hX, grassmannToProj_stiefelSpan hX'_mem, hX'_proj])
        obtain ⟨Q, hQ, hX'eq⟩ := (stiefelSpan_eq_iff hX hX'_mem).mp hspan
        rw [hX'eq, hInv X Q hQ]
      · exact absurd ⟨X, hX, rfl⟩ hex
  refine ⟨hUI, hU_pos_open, hP₀_Upos, hprojBasisSym_smooth, fun y hy ↦ ?_, ?_⟩
  · change grassProjExtension H X₀ (e.symm y) = H (projBasisSym (e.symm y))
    dsimp [grassProjExtension]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hy hnot
  · simp only [projBasisSym, IsHermitian.symPart_eq hP₀_herm, projBasis_self hX₀]

/-- **Lemma `lem:grass_scf_smooth` (ii)**: near `V₀ = stiefelSpan X₀ hX₀`, if `H` is right
unitarily invariant, `H X₀` has an eigengap `λ_{k-1} < λ_k`, and `H` is continuous on an open
neighborhood `U_X` of `X₀`, then on an open neighborhood `W` of `V₀` in
`TauCeti.finiteGrassmannian 𝕜 k n` (and a corresponding open neighborhood `W_P` of `X₀ * X₀ᴴ` in
`Matrix (Fin n) (Fin n) 𝕜`) the Grassmannian SCF map `grassSCFSet H hH` is single-valued and
equals `g` (`grassmannToProj (g V) = gProj (grassmannToProj V)`), where `g` is continuous on `W`,
`gProj` is continuous on `W_P`, `gProj` is `ℝ`-differentiable at `X₀ * X₀ᴴ` when `H` is
`ℝ`-differentiable at `X₀`, and `gProj` is `ℝ`-differentiable on `W_P` when `H` is
`ℝ`-differentiable on `U_X`. -/
theorem grass_scf_smooth {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {hH : IsHermitianValued H} (hInv : IsRightUnitaryInvariant H)
    {X₀ : Matrix (Fin n) (Fin k) 𝕜} (hX₀ : X₀ ∈ stiefelSet 𝕜 n k)
    (hgap : IsHermitian.eigengap (hH X₀) hk₀ hk)
    {U_X : Set (Matrix (Fin n) (Fin k) 𝕜)} (hUX_open : IsOpen U_X) (hX₀_UX : X₀ ∈ U_X)
    (hH_cont : ContinuousOn H U_X) :
    ∃ (W : Set (TauCeti.finiteGrassmannian 𝕜 k n)) (W_P : Set (Matrix (Fin n) (Fin n) 𝕜))
      (g : TauCeti.finiteGrassmannian 𝕜 k n → TauCeti.finiteGrassmannian 𝕜 k n)
      (gProj : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜),
      IsOpen W ∧ stiefelSpan X₀ hX₀ ∈ W ∧
      IsOpen W_P ∧ X₀ * X₀ᴴ ∈ W_P ∧
      (∀ V ∈ W, grassmannToProj V ∈ W_P) ∧
      (∀ V ∈ W, grassSCFSet H hH V = {g V}) ∧
      (∀ V ∈ W, grassmannToProj (g V) = gProj (grassmannToProj V)) ∧
      ContinuousOn g W ∧ ContinuousOn gProj W_P ∧
      (DifferentiableAt ℝ H X₀ → DifferentiableAt ℝ gProj (X₀ * X₀ᴴ)) ∧
      (DifferentiableOn ℝ H U_X → DifferentiableOn ℝ gProj W_P) := by
  classical
  let e : Matrix (Fin n) (Fin n) 𝕜 ≃L[ℝ] (Fin (n * n) → 𝕜) := matVecEquiv n
  let ρ : Matrix (Fin n) (Fin k) 𝕜 → (Fin (n * n) → 𝕜) := fun X ↦ e (X * Xᴴ)
  let projBasisSym : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin k) 𝕜 :=
    fun P ↦ projBasis X₀ (symPart P)
  let U_pos : Set (Matrix (Fin n) (Fin n) 𝕜) :=
    (gramSymLinearMap X₀) ⁻¹' {A : Matrix (Fin k) (Fin k) 𝕜 | (symPart A).PosDef}
  let Hhat : (Fin (n * n) → 𝕜) → Matrix (Fin n) (Fin n) 𝕜 :=
    fun y ↦ grassProjExtension H X₀ (e.symm y)
  obtain ⟨hUI, hU_pos_open, hP₀_Upos, hprojBasisSym_smooth, hHhat_eq_pos, hproj_P₀⟩ :=
    grass_scf_isUIParam hH hInv hX₀
  let W_P₀ : Set (Matrix (Fin n) (Fin n) 𝕜) := U_pos ∩ projBasisSym ⁻¹' U_X
  have hWP₀_open : IsOpen W_P₀ :=
    hprojBasisSym_smooth.continuousOn.isOpen_inter_preimage hU_pos_open hUX_open
  have hP₀_WP₀ : X₀ * X₀ᴴ ∈ W_P₀ := ⟨hP₀_Upos, by
    change projBasisSym (X₀ * X₀ᴴ) ∈ U_X
    dsimp only [projBasisSym]
    dsimp only at hproj_P₀
    rw [hproj_P₀]
    exact hX₀_UX⟩
  let y₀ : Fin (n * n) → 𝕜 := ρ X₀
  have hHy₀_eq : Hhat y₀ = H X₀ := (hUI.2.2 X₀ hX₀).symm
  obtain ⟨Y₀, hY₀_base⟩ := exists_isEigenbasisLowestK (hH X₀) hk.le
  have hY₀ : IsEigenbasisLowestK (Hhat y₀) (hUI.isHermitian y₀) Y₀ :=
    isEigenbasisLowestK_congr' (hH X₀) (hUI.isHermitian y₀) hHy₀_eq.symm hY₀_base
  have hgap_y₀ : IsHermitian.eigengap (hUI.isHermitian y₀) hk₀ hk :=
    eigengap_congr' hk₀ hk (hH X₀) (hUI.isHermitian y₀) hHy₀_eq.symm hgap
  let W_y : Set (Fin (n * n) → 𝕜) := e.symm ⁻¹' W_P₀
  have hWy_open : IsOpen W_y := hWP₀_open.preimage e.symm.continuous
  have hy₀_Wy : y₀ ∈ W_y := by
    change e.symm (e (X₀ * X₀ᴴ)) ∈ W_P₀
    rwa [e.symm_apply_apply]
  have hHhat_eq : Set.EqOn Hhat (fun y ↦ H (projBasisSym (e.symm y))) W_y :=
    fun y hy ↦ hHhat_eq_pos hy.1
  have hHhat_cont : ContinuousOn Hhat W_y := by
    have hcomp : ContinuousOn (fun y : Fin (n * n) → 𝕜 ↦ H (projBasisSym (e.symm y))) W_y :=
      hH_cont.comp (hprojBasisSym_smooth.continuousOn.comp e.symm.continuous.continuousOn
        fun _ hy ↦ hy.1) (fun _ hy ↦ hy.2)
    exact hcomp.congr hHhat_eq
  have hρ_cont : ContinuousOn ρ Set.univ := by
    have hconj : Continuous (fun X : Matrix (Fin n) (Fin k) 𝕜 ↦ Xᴴ) :=
      (conjTransposeMatCLM (𝕜 := 𝕜) n k).continuous
    exact (e.continuous.comp (continuous_id.matrix_mul hconj)).continuousOn
  obtain ⟨V, hV_open, hy₀_V, _, g_param, hV_spec, _, hg_cont, hg_diff⟩ :=
    param_scf_continuousOn_and_differentiableOn hk₀ hk hUI hgap_y₀ hY₀
      hWy_open hy₀_Wy isOpen_univ (Set.mem_univ Y₀) hHhat_cont hρ_cont
  let W_P : Set (Matrix (Fin n) (Fin n) 𝕜) := e ⁻¹' V
  have hWP_open : IsOpen W_P := hV_open.preimage e.continuous
  have hP₀_WP : X₀ * X₀ᴴ ∈ W_P := hy₀_V
  let W : Set (TauCeti.finiteGrassmannian 𝕜 k n) := grassmannToProj ⁻¹' W_P
  have hW_open : IsOpen W := hWP_open.preimage grassmannToProj_continuous
  have hV₀_W : stiefelSpan X₀ hX₀ ∈ W := by
    change grassmannToProj (stiefelSpan X₀ hX₀) ∈ W_P
    rwa [grassmannToProj_stiefelSpan hX₀]
  let gProj : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜 :=
    fun P ↦ e.symm (g_param (e P))
  let g : TauCeti.finiteGrassmannian 𝕜 k n → TauCeti.finiteGrassmannian 𝕜 k n := fun V' ↦
    if h : ∃ W' ∈ grassSCFSet H hH V', True then Classical.choose h
    else V'
  have hg_spec : ∀ V' ∈ W, grassSCFSet H hH V' = {g V'} ∧
      grassmannToProj (g V') = gProj (grassmannToProj V') := by
    intro V' hV'
    obtain ⟨X, hX, rfl⟩ := stiefelSpan_surjective V'
    have heX_V : e (X * Xᴴ) ∈ V := by
      simpa [W, W_P, grassmannToProj_stiefelSpan hX] using hV'
    have hV_y := hV_spec (e (X * Xᴴ)) heX_V
    have hHeq : Hhat (e (X * Xᴴ)) = H X := (hUI.2.2 X hX).symm
    have hgap_X : IsHermitian.eigengap (hH X) hk₀ hk :=
      eigengap_congr' hk₀ hk (hUI.isHermitian (e (X * Xᴴ))) (hH X) hHeq hV_y.1
    obtain ⟨Y, hY⟩ := exists_isEigenbasisLowestK (hH X) hk.le
    have hY' : IsEigenbasisLowestK (Hhat (e (X * Xᴴ))) (hUI.isHermitian (e (X * Xᴴ))) Y :=
      isEigenbasisLowestK_congr' (hH X) (hUI.isHermitian (e (X * Xᴴ))) hHeq.symm hY
    have hparam_eq : paramSCFSet ρ Hhat hUI.isHermitian (e (X * Xᴴ)) = {g_param (e (X * Xᴴ))} :=
      hV_y.2
    have hmem_param : ρ Y ∈ paramSCFSet ρ Hhat hUI.isHermitian (e (X * Xᴴ)) :=
      ⟨Y, hY', rfl⟩
    rw [hparam_eq, Set.mem_singleton_iff] at hmem_param
    have hsingle : grassSCFSet H hH (stiefelSpan X hX) = {stiefelSpan Y hY.1} :=
      grass_scf_singleValued hk₀ hk hInv hX hgap_X hY
    have hg_eq : g (stiefelSpan X hX) = stiefelSpan Y hY.1 := by
      have hex : ∃ W' ∈ grassSCFSet H hH (stiefelSpan X hX), True :=
        ⟨stiefelSpan Y hY.1, by rw [hsingle]; exact Set.mem_singleton _, trivial⟩
      have hmem : g (stiefelSpan X hX) ∈ grassSCFSet H hH (stiefelSpan X hX) := by
        by_cases h : ∃ W' ∈ grassSCFSet H hH (stiefelSpan X hX), True
        · simp only [g, h, ↓reduceDIte]
          exact (Classical.choose_spec h).1
        · exact absurd hex h
      rw [hsingle, Set.mem_singleton_iff] at hmem
      exact hmem
    refine ⟨by rw [hg_eq, hsingle], ?_⟩
    rw [hg_eq, grassmannToProj_stiefelSpan hY.1, grassmannToProj_stiefelSpan hX]
    dsimp [gProj]
    rw [← hmem_param]
    exact (e.symm_apply_apply (Y * Yᴴ)).symm
  have hgProj_cont : ContinuousOn gProj W_P := by
    have hcomp : ContinuousOn (fun P ↦ g_param (e P)) W_P :=
      hg_cont.comp e.continuous.continuousOn (fun _ hP ↦ hP)
    exact e.symm.continuous.comp_continuousOn hcomp
  have hg_cont_W : ContinuousOn g W := by
    rw [grassmannToProj_isEmbedding.continuousOn_iff]
    have hcomp : ContinuousOn (fun V' ↦ gProj (grassmannToProj V')) W :=
      hgProj_cont.comp grassmannToProj_continuous.continuousOn (fun _ hV' ↦ hV')
    exact hcomp.congr fun V' hV' ↦ (hg_spec V' hV').2
  have hρ_diff_all : DifferentiableOn ℝ ρ Set.univ := by
    have hmul : ContDiff ℝ ⊤ (fun X : Matrix (Fin n) (Fin k) 𝕜 ↦ X * Xᴴ) :=
      (rectMulCLM (𝕜 := 𝕜) n k n).isBoundedBilinearMap.contDiff.comp
        (contDiff_id.prodMk (conjTransposeMatCLM (𝕜 := 𝕜) n k).contDiff)
    exact (e.contDiff.comp hmul).differentiable (by simp) |>.differentiableOn
  refine ⟨W, W_P, g, gProj, hW_open, hV₀_W, hWP_open, hP₀_WP, fun _ hV' ↦ hV',
    fun V' hV' ↦ (hg_spec V' hV').1, fun V' hV' ↦ (hg_spec V' hV').2,
    hg_cont_W, hgProj_cont, ?_, ?_⟩
  · intro hH_diff
    have hHhat_diff : DifferentiableAt ℝ Hhat y₀ := by
      have hHhat_at : Hhat =ᶠ[𝓝 y₀] fun y ↦ H (projBasisSym (e.symm y)) := by
        filter_upwards [hWy_open.mem_nhds hy₀_Wy] with y hy
        exact hHhat_eq hy
      have hy₀_eq : e.symm y₀ = X₀ * X₀ᴴ := e.symm_apply_apply _
      have hproj_diff_P₀ : DifferentiableAt ℝ projBasisSym (e.symm y₀) := by
        rw [hy₀_eq]
        exact (hprojBasisSym_smooth.contDiffAt (hU_pos_open.mem_nhds hP₀_Upos)).differentiableAt
          (by simp)
      have hes : DifferentiableAt ℝ e.symm y₀ := e.symm.differentiableAt
      have hproj_diff_y₀ : DifferentiableAt ℝ (fun y ↦ projBasisSym (e.symm y)) y₀ :=
        hproj_diff_P₀.comp y₀ hes
      have hH_at_proj : DifferentiableAt ℝ H (projBasisSym (e.symm y₀)) := by
        rw [hy₀_eq]
        dsimp only [projBasisSym]
        dsimp only at hproj_P₀
        rw [hproj_P₀]
        exact hH_diff
      exact (hH_at_proj.comp y₀ hproj_diff_y₀).congr_of_eventuallyEq hHhat_at
    obtain ⟨U_sel, hU_sel_open, hHy₀_U, Ysel, hYsel_smooth, _, hYsel_spec⟩ :=
      exists_nhds_contDiff_eigenbasis hk₀ hk (hUI.isHermitian y₀) hgap_y₀ hY₀
    have hpre : Hhat ⁻¹' U_sel ∈ 𝓝 y₀ :=
      (hHhat_cont.continuousAt (hWy_open.mem_nhds hy₀_Wy)).preimage_mem_nhds
        (hU_sel_open.mem_nhds hHy₀_U)
    have hcomp_diff : DifferentiableAt ℝ (fun y ↦ ρ (Ysel (Hhat y))) y₀ := by
      have hYsel_diff : DifferentiableAt ℝ Ysel (Hhat y₀) :=
        (hYsel_smooth.contDiffAt (hU_sel_open.mem_nhds hHy₀_U)).differentiableAt (by simp)
      have hρ_diff_at : DifferentiableAt ℝ ρ (Ysel (Hhat y₀)) :=
        (hρ_diff_all (Ysel (Hhat y₀)) (Set.mem_univ _)).differentiableAt Filter.univ_mem
      exact DifferentiableAt.comp (f := Ysel ∘ Hhat) (g := ρ) y₀ hρ_diff_at
        (hYsel_diff.comp y₀ hHhat_diff)
    have heq_nhd : g_param =ᶠ[𝓝 y₀] fun y ↦ ρ (Ysel (Hhat y)) := by
      filter_upwards [Filter.inter_mem (hV_open.mem_nhds hy₀_V) hpre] with y hy
      have hy_sing : paramSCFSet ρ Hhat hUI.isHermitian y = {g_param y} := (hV_spec y hy.1).2
      have hY_y := (hYsel_spec (Hhat y) hy.2 (hUI.isHermitian y)).2
      have hmem : ρ (Ysel (Hhat y)) ∈ paramSCFSet ρ Hhat hUI.isHermitian y :=
        ⟨Ysel (Hhat y), hY_y, rfl⟩
      rw [hy_sing, Set.mem_singleton_iff] at hmem
      exact hmem.symm
    have hg_param_diff : DifferentiableAt ℝ g_param y₀ :=
      hcomp_diff.congr_of_eventuallyEq heq_nhd
    have he_diff : DifferentiableAt ℝ e (X₀ * X₀ᴴ) := e.differentiableAt
    have hg_comp : DifferentiableAt ℝ (fun P ↦ g_param (e P)) (X₀ * X₀ᴴ) :=
      hg_param_diff.comp (X₀ * X₀ᴴ) he_diff
    have he_symm_diff : DifferentiableAt ℝ e.symm (g_param (e (X₀ * X₀ᴴ))) :=
      e.symm.differentiableAt
    exact he_symm_diff.comp (X₀ * X₀ᴴ) hg_comp
  · intro hH_diff
    have hHhat_diff : DifferentiableOn ℝ Hhat W_y := by
      have hcomp : DifferentiableOn ℝ (fun y : Fin (n * n) → 𝕜 ↦ H (projBasisSym (e.symm y))) W_y :=
        hH_diff.comp ((hprojBasisSym_smooth.differentiableOn (by simp)).comp
          e.symm.differentiableOn (fun _ hy ↦ hy.1)) (fun _ hy ↦ hy.2)
      exact hcomp.congr hHhat_eq
    have hg_param_diff := hg_diff hHhat_diff hρ_diff_all
    exact e.symm.differentiable.comp_differentiableOn
      (hg_param_diff.comp e.differentiableOn (fun _ hP ↦ hP))

end GrassmannSCF

/-! ### Grassmannian Exponential, Logarithm, Geodesic Distance, and Parallel Transport -/

section GrassmannGeometryCore

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The Grassmannian Riemannian exponential map (`eq:expmapping`) in basis-free real functional
calculus form:
`grassExp X Δ = X * cos(√(Δᴴ Δ)) + Δ * sinc(√(Δᴴ Δ))`. -/
def grassExp {n k : ℕ} (X Δ : Matrix (Fin n) (Fin k) 𝕜) : Matrix (Fin n) (Fin k) 𝕜 :=
  X * cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) (Δᴴ * Δ) +
    Δ * cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) (Δᴴ * Δ)

/-- Definitional unfolding of `Matrix.grassExp`. -/
theorem grassExp_def {n k : ℕ} (X Δ : Matrix (Fin n) (Fin k) 𝕜) :
    grassExp X Δ =
      X * cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) (Δᴴ * Δ) +
        Δ * cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) (Δᴴ * Δ) :=
  rfl

/-- The Grassmannian Riemannian logarithm map (`eq:logmapping`) in basis-free real functional
calculus form: for `Z = (1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹`,
`grassLog X Y = Z * cfc (t ↦ if t = 0 then 1 else arctan(√t) / √t) (Zᴴ * Z)`. -/
def grassLog {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜) : Matrix (Fin n) (Fin k) 𝕜 :=
  let Z := (1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹
  Z * cfc (fun t : ℝ ↦ if t = 0 then 1 else Real.arctan (Real.sqrt t) / Real.sqrt t) (Zᴴ * Z)

/-- Definitional unfolding of `Matrix.grassLog`. -/
theorem grassLog_def {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜) :
    grassLog X Y =
      let Z := (1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹
      Z * cfc (fun t : ℝ ↦ if t = 0 then 1 else Real.arctan (Real.sqrt t) / Real.sqrt t)
        (Zᴴ * Z) :=
  rfl

/-- The Grassmannian geodesic distance between `X` and `Y` (`‖Log_X(Y)‖_F`). -/
def grassDist {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜) : ℝ :=
  ‖grassLog X Y‖

/-- Definitional unfolding of `Matrix.grassDist`. -/
theorem grassDist_def {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜) :
    grassDist X Y = ‖grassLog X Y‖ :=
  rfl

/-- Grassmannian parallel transport (`eq:paratransport`) parameterized by the geodesic velocity
`Δ = Log_X(Y)`:
`grassTransOfLog X Δ Δ' = Δ' + cfc (t ↦ cos(√t) - 1) (Δ * Δᴴ) * Δ' -`
`  X * cfc (t ↦ sinc(√t)) (Δᴴ * Δ) * Δᴴ * Δ'`. -/
def grassTransOfLog {n k : ℕ} (X Δ Δ' : Matrix (Fin n) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  Δ' + cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t) - 1) (Δ * Δᴴ) * Δ' -
    X * cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) (Δᴴ * Δ) * Δᴴ * Δ'

/-- Definitional unfolding of `Matrix.grassTransOfLog`. -/
theorem grassTransOfLog_def {n k : ℕ} (X Δ Δ' : Matrix (Fin n) (Fin k) 𝕜) :
    grassTransOfLog X Δ Δ' =
      Δ' + cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t) - 1) (Δ * Δᴴ) * Δ' -
        X * cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) (Δᴴ * Δ) * Δᴴ * Δ' :=
  rfl

/-- Grassmannian parallel transport from `X` to `Y` along the shortest geodesic
(`eq:paratransport`): `grassTrans X Y Δ' = grassTransOfLog X (grassLog X Y) Δ'`. -/
def grassTrans {n k : ℕ} (X Y Δ' : Matrix (Fin n) (Fin k) 𝕜) : Matrix (Fin n) (Fin k) 𝕜 :=
  grassTransOfLog X (grassLog X Y) Δ'

/-- Definitional unfolding of `Matrix.grassTrans`. -/
theorem grassTrans_def {n k : ℕ} (X Y Δ' : Matrix (Fin n) (Fin k) 𝕜) :
    grassTrans X Y Δ' = grassTransOfLog X (grassLog X Y) Δ' :=
  rfl

private lemma isHermitian_conjTranspose_mul_self' {m r : Type*} [Fintype m]
    (A : Matrix m r 𝕜) : (Aᴴ * A).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

private lemma cfc_conjTranspose_eq' {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (_hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A)ᴴ = cfc f A :=
  (isHermitian_iff_isSelfAdjoint.2 (IsSelfAdjoint.cfc (a := A) (f := f))).eq

private lemma cfc_zero_eq_smul_one {m : Type*} [Fintype m] [DecidableEq m] (f : ℝ → ℝ) :
    cfc f (0 : Matrix m m 𝕜) = (f 0 : 𝕜) • (1 : Matrix m m 𝕜) := by
  have hZ : (0 : Matrix m m 𝕜).IsHermitian := isHermitian_zero
  rw [cfc_congr (a := (0 : Matrix m m 𝕜)) (f := f) (g := fun _ ↦ f 0) fun t ht ↦ by
    have h0 : t = 0 := by
      have hsp : spectrum ℝ (0 : Matrix m m 𝕜) ⊆ {0} := by
        intro x hx
        by_contra hne
        have hx0 : (x : 𝕜) ≠ 0 := by exact_mod_cast hne
        have hu : IsUnit (algebraMap ℝ (Matrix m m 𝕜) x - 0) := by
          rw [sub_zero, Algebra.algebraMap_eq_smul_one,
            show (x : ℝ) • (1 : Matrix m m 𝕜) = (x : 𝕜) • 1 from
              RCLike.real_smul_eq_coe_smul x 1]
          exact IsUnit.of_mul_eq_one ((x⁻¹ : 𝕜) • 1) (by
            rw [smul_mul_smul_comm, mul_inv_cancel₀ hx0, one_smul, Matrix.mul_one])
        exact hx hu
      exact hsp ht
    rw [h0]]
  rw [cfc_const (f 0) (0 : Matrix m m 𝕜) hZ.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  exact RCLike.real_smul_eq_coe_smul (f 0) 1

private lemma spectrum_nonneg_of_posSemidef' {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.PosSemidef) {t : ℝ} (ht : t ∈ spectrum ℝ A) : 0 ≤ t :=
  spectrum_nonneg_of_nonneg hA.nonneg ht

private lemma posDef_conjTranspose_mul_self_of_mulVec_inj {m r : Type*} [Fintype m] [Fintype r]
    {B : Matrix m r 𝕜} (hinj : Function.Injective B.mulVec) :
    (Bᴴ * B).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_conjTranspose_mul_self' B, fun x hx ↦ ?_⟩
  have hBx : B *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by simpa using h0))
  have hnorm : star x ⬝ᵥ (Bᴴ * B) *ᵥ x = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  rw [hnorm]
  have hsum : star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = ((∑ i : m, ‖(B *ᵥ x) i‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
      map_sum, RCLike.ofReal_pow]
  rw [hsum, RCLike.ofReal_pos]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hBx
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩

@[simp]
theorem grassExp_zero {n k : ℕ} (X : Matrix (Fin n) (Fin k) 𝕜) :
    grassExp X 0 = X := by
  rw [grassExp_def, conjTranspose_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero,
    cfc_zero_eq_smul_one, Real.sqrt_zero, Real.cos_zero, RCLike.ofReal_one, one_smul,
    Matrix.mul_one]

@[simp]
theorem grassLog_self {n k : ℕ} {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) :
    grassLog X X = 0 := by
  rw [grassLog_def]
  have hZ : (1 - X * Xᴴ) * X * (Xᴴ * X)⁻¹ = 0 := by
    rw [conjTranspose_mul_self_of_mem_stiefelSet hX, inv_one, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.mul_one, sub_self]
  dsimp only
  rw [hZ, Matrix.zero_mul]

@[simp]
theorem grassDist_self {n k : ℕ} {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) :
    grassDist X X = 0 := by
  rw [grassDist_def, grassLog_self hX, norm_zero]

@[simp]
theorem grassTransOfLog_zero {n k : ℕ} (X Δ' : Matrix (Fin n) (Fin k) 𝕜) :
    grassTransOfLog X 0 Δ' = Δ' := by
  simp only [grassTransOfLog_def, Matrix.zero_mul, conjTranspose_zero, Matrix.mul_zero,
    cfc_zero_eq_smul_one, Real.sqrt_zero, Real.cos_zero, sub_self, RCLike.ofReal_zero, zero_smul,
    add_zero, sub_zero]

@[simp]
theorem grassTrans_self {n k : ℕ} {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k)
    (Δ' : Matrix (Fin n) (Fin k) 𝕜) :
    grassTrans X X Δ' = Δ' := by
  rw [grassTrans_def, grassLog_self hX, grassTransOfLog_zero]

theorem grassTransOfLog_add {n k : ℕ} (X Δ Δ₁ Δ₂ : Matrix (Fin n) (Fin k) 𝕜) :
    grassTransOfLog X Δ (Δ₁ + Δ₂) =
      grassTransOfLog X Δ Δ₁ + grassTransOfLog X Δ Δ₂ := by
  simp only [grassTransOfLog_def, Matrix.mul_add]
  abel

theorem grassTransOfLog_smul {n k : ℕ} (X Δ : Matrix (Fin n) (Fin k) 𝕜) (c : 𝕜)
    (Δ' : Matrix (Fin n) (Fin k) 𝕜) :
    grassTransOfLog X Δ (c • Δ') = c • grassTransOfLog X Δ Δ' := by
  simp only [grassTransOfLog_def, Matrix.mul_smul, smul_add, smul_sub]

theorem grassTrans_add {n k : ℕ} (X Y Δ₁ Δ₂ : Matrix (Fin n) (Fin k) 𝕜) :
    grassTrans X Y (Δ₁ + Δ₂) = grassTrans X Y Δ₁ + grassTrans X Y Δ₂ :=
  grassTransOfLog_add X (grassLog X Y) Δ₁ Δ₂

theorem grassTrans_smul {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜) (c : 𝕜)
    (Δ' : Matrix (Fin n) (Fin k) 𝕜) :
    grassTrans X Y (c • Δ') = c • grassTrans X Y Δ' :=
  grassTransOfLog_smul X (grassLog X Y) c Δ'

/-- `grassExp X Δ` stays in `stiefelSet 𝕜 n k` whenever `X ∈ stiefelSet 𝕜 n k` and `Xᴴ * Δ = 0`. -/
theorem grassExp_mem_stiefelSet {n k : ℕ} {X Δ : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hΔ : Xᴴ * Δ = 0) :
    grassExp X Δ ∈ stiefelSet 𝕜 n k := by
  rw [mem_stiefelSet_iff, grassExp_def]
  set A : Matrix (Fin k) (Fin k) 𝕜 := Δᴴ * Δ
  have hPSD : A.PosSemidef := posSemidef_conjTranspose_mul_self Δ
  have hA : A.IsHermitian := hPSD.isHermitian
  have hAsa : IsSelfAdjoint A := hA.isSelfAdjoint
  set C : Matrix (Fin k) (Fin k) 𝕜 := cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) A
  set S : Matrix (Fin k) (Fin k) 𝕜 := cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) A
  have hCh : Cᴴ = C := cfc_conjTranspose_eq' hA _
  have hSh : Sᴴ = S := cfc_conjTranspose_eq' hA _
  have hΔX : Δᴴ * X = 0 := by
    calc Δᴴ * X = (Xᴴ * Δ)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = 0 := by rw [hΔ, conjTranspose_zero]
  have hC2 : C * C = cfc (fun t : ℝ ↦ (Real.cos (Real.sqrt t)) ^ 2) A := by
    rw [← cfc_mul (fun t : ℝ ↦ Real.cos (Real.sqrt t)) _ A]
    exact cfc_congr fun t _ ↦ by ring
  have hS2 : A * (S * S) = cfc (fun t : ℝ ↦ t * (Real.sinc (Real.sqrt t)) ^ 2) A := by
    nth_rw 1 [← cfc_id' ℝ A hAsa]
    rw [← cfc_mul (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) _ A,
      ← cfc_mul (fun x : ℝ ↦ x) (fun t : ℝ ↦ Real.sinc (Real.sqrt t) * Real.sinc (Real.sqrt t)) A]
    exact cfc_congr fun t _ ↦ by simp [sq]
  calc (X * C + Δ * S)ᴴ * (X * C + Δ * S)
      = (C * Xᴴ + S * Δᴴ) * (X * C + Δ * S) := by
          simp only [conjTranspose_add, conjTranspose_mul, hCh, hSh]
    _ = C * (Xᴴ * X) * C + C * (Xᴴ * Δ) * S + S * (Δᴴ * X) * C + S * (Δᴴ * Δ) * S := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = C * C + S * A * S := by
          rw [conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.mul_one, hΔ, hΔX,
            Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero]
    _ = C * C + A * (S * S) := by
          have hSA : S * A = A * S := by
            dsimp only [S]
            conv_lhs => rhs; rw [← cfc_id' ℝ A hAsa]
            conv_rhs => lhs; rw [← cfc_id' ℝ A hAsa]
            rw [← cfc_mul (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) (fun x : ℝ ↦ x) A,
              ← cfc_mul (fun x : ℝ ↦ x) (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) A]
            exact cfc_congr fun t _ ↦ mul_comm _ _
          rw [hSA, Matrix.mul_assoc]
    _ = cfc (fun t : ℝ ↦ (Real.cos (Real.sqrt t)) ^ 2 + t * (Real.sinc (Real.sqrt t)) ^ 2) A := by
          rw [hC2, hS2, ← cfc_add (a := A) (fun t : ℝ ↦ (Real.cos (Real.sqrt t)) ^ 2)
            (fun t : ℝ ↦ t * (Real.sinc (Real.sqrt t)) ^ 2)]
    _ = cfc (fun _ : ℝ ↦ (1 : ℝ)) A := by
          refine cfc_congr fun t ht ↦ ?_
          have ht0 : 0 ≤ t := spectrum_nonneg_of_posSemidef' hPSD ht
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · simp
          · have hsq_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
            rw [Real.sinc_of_ne_zero hsq_ne, div_pow, ← mul_div_assoc, Real.sq_sqrt ht_pos.le,
              mul_div_cancel_left₀ _ ht_pos.ne', Real.cos_sq_add_sin_sq]
    _ = 1 := by
          rw [cfc_const 1 A hAsa, Algebra.algebraMap_eq_smul_one, one_smul]

/-- Equivariance of `grassExp` under right multiplication by a unitary matrix. -/
theorem grassExp_mul_unitary {n k : ℕ} (X Δ : Matrix (Fin n) (Fin k) 𝕜)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    grassExp (X * Q) (Δ * Q) = grassExp X Δ * Q := by
  rw [grassExp_def, grassExp_def]
  have hQmul : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hQmul' : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hconj : (Δ * Q)ᴴ * (Δ * Q) = Qᴴ * (Δᴴ * Δ) * Q := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hA : (Δᴴ * Δ).IsHermitian := isHermitian_conjTranspose_mul_self' Δ
  have hB : ((Δ * Q)ᴴ * (Δ * Q)).IsHermitian := isHermitian_conjTranspose_mul_self' (Δ * Q)
  have hinter : ((Δ * Q)ᴴ * (Δ * Q)) * Qᴴ = Qᴴ * (Δᴴ * Δ) := by
    rw [hconj, Matrix.mul_assoc, Matrix.mul_assoc, hQmul', Matrix.mul_one]
  have hcfc : ∀ f : ℝ → ℝ, cfc f ((Δ * Q)ᴴ * (Δ * Q)) * Qᴴ = Qᴴ * cfc f (Δᴴ * Δ) := fun f ↦
    hB.cfc_mul_eq_mul_cfc hA hinter f
  have hcfcQ : ∀ f : ℝ → ℝ, Q * cfc f ((Δ * Q)ᴴ * (Δ * Q)) = cfc f (Δᴴ * Δ) * Q := by
    intro f
    calc Q * cfc f ((Δ * Q)ᴴ * (Δ * Q))
        = Q * cfc f ((Δ * Q)ᴴ * (Δ * Q)) * (Qᴴ * Q) := by rw [hQmul, Matrix.mul_one]
      _ = Q * (cfc f ((Δ * Q)ᴴ * (Δ * Q)) * Qᴴ) * Q := by simp only [Matrix.mul_assoc]
      _ = Q * (Qᴴ * cfc f (Δᴴ * Δ)) * Q := by rw [hcfc f]
      _ = (Q * Qᴴ) * cfc f (Δᴴ * Δ) * Q := by simp only [Matrix.mul_assoc]
      _ = cfc f (Δᴴ * Δ) * Q := by rw [hQmul', Matrix.one_mul]
  rw [Matrix.mul_assoc X Q _, hcfcQ _, Matrix.mul_assoc Δ Q _, hcfcQ _, ← Matrix.mul_assoc X,
    ← Matrix.mul_assoc Δ, ← Matrix.add_mul]

/-- `grassLog X Y` is horizontal (`Xᴴ * grassLog X Y = 0`) whenever `X ∈ stiefelSet 𝕜 n k`. -/
theorem grassLog_tangent {n k : ℕ} {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k)
    (Y : Matrix (Fin n) (Fin k) 𝕜) :
    Xᴴ * grassLog X Y = 0 := by
  rw [grassLog_def]
  dsimp only
  have hXZ : Xᴴ * ((1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹) = 0 := by
    calc Xᴴ * ((1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹)
        = (Xᴴ * (1 - X * Xᴴ)) * Y * (Xᴴ * Y)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (Xᴴ - (Xᴴ * X) * Xᴴ) * Y * (Xᴴ * Y)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Xᴴ X Xᴴ]
      _ = 0 := by
          rw [conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.one_mul, sub_self,
            Matrix.zero_mul, Matrix.zero_mul]
  rw [← Matrix.mul_assoc, hXZ, Matrix.zero_mul]

/-- Right unitary invariance of `grassLog X Y` in `Y`. -/
theorem grassLog_mul_unitary_right {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) 𝕜)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    grassLog X (Y * Q) = grassLog X Y := by
  rw [grassLog_def, grassLog_def]
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hQunit : IsUnit Q := IsUnit.of_mul_eq_one Qᴴ hQmul
  have hdetQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQunit
  have hinv : (Xᴴ * (Y * Q))⁻¹ = Q⁻¹ * (Xᴴ * Y)⁻¹ := by
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_inv_rev (Xᴴ * Y) Q
  have hZ : (1 - X * Xᴴ) * (Y * Q) * (Xᴴ * (Y * Q))⁻¹ = (1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹ := by
    rw [hinv]
    calc (1 - X * Xᴴ) * (Y * Q) * (Q⁻¹ * (Xᴴ * Y)⁻¹)
        = (1 - X * Xᴴ) * Y * (Q * Q⁻¹) * (Xᴴ * Y)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (1 - X * Xᴴ) * Y * (Xᴴ * Y)⁻¹ := by
          rw [Matrix.mul_nonsing_inv Q hdetQ, Matrix.mul_one]
  dsimp only
  rw [hZ]

private lemma cos_arctan_eq_inv_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.cos (Real.arctan (Real.sqrt t)) = (1 + t) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.cos_arctan, Real.sq_sqrt ht, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]

private lemma sin_arctan_eq_sqrt_div_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.sin (Real.arctan (Real.sqrt t)) = Real.sqrt t * (1 + t) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sin_arctan, Real.sq_sqrt ht, div_eq_mul_inv]
  nth_rw 2 [Real.sqrt_eq_rpow]
  rw [← Real.rpow_neg (by linarith), one_div]

private lemma grassExp_grassLog_eq_polar {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) (hU : IsUnit (Xᴴ * Y)) :
    grassExp X (grassLog X Y) =
      Y * ((Xᴴ * Y)⁻¹ * (((Xᴴ * Y)⁻¹)ᴴ * (Xᴴ * Y)⁻¹) ^ (-(1 / 2 : ℝ))) := by
  set A : Matrix (Fin k) (Fin k) 𝕜 := Xᴴ * Y
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hU
  set Z : Matrix (Fin n) (Fin k) 𝕜 := (1 - X * Xᴴ) * Y * A⁻¹
  have hXZ : Xᴴ * Z = 0 := by
    calc Xᴴ * Z = (Xᴴ * (1 - X * Xᴴ)) * Y * A⁻¹ := by simp only [Z, Matrix.mul_assoc]
      _ = (Xᴴ - (Xᴴ * X) * Xᴴ) * Y * A⁻¹ := by
          rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Xᴴ X Xᴴ]
      _ = 0 := by
          rw [conjTranspose_mul_self_of_mem_stiefelSet hX, Matrix.one_mul, sub_self,
            Matrix.zero_mul, Matrix.zero_mul]
  have hZX : Zᴴ * X = 0 := by
    calc Zᴴ * X = (Xᴴ * Z)ᴴ := by conv_rhs => rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = 0 := by rw [hXZ, conjTranspose_zero]
  have hXpZ : X + Z = Y * A⁻¹ := by
    calc X + Z = X + (Y * A⁻¹ - X * (Xᴴ * Y) * A⁻¹) := by
          simp only [Z, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = X + (Y * A⁻¹ - X * (A * A⁻¹)) := by simp only [A, Matrix.mul_assoc]
      _ = Y * A⁻¹ := by rw [Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one]; abel
  have hgram : 1 + Zᴴ * Z = (A⁻¹)ᴴ * A⁻¹ := by
    calc 1 + Zᴴ * Z
        = Xᴴ * X + Xᴴ * Z + Zᴴ * X + Zᴴ * Z := by
            rw [conjTranspose_mul_self_of_mem_stiefelSet hX, hXZ, hZX]; abel
      _ = (X + Z)ᴴ * (X + Z) := by
            simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add]; abel
      _ = (Y * A⁻¹)ᴴ * (Y * A⁻¹) := by rw [hXpZ]
      _ = (A⁻¹)ᴴ * (Yᴴ * Y) * A⁻¹ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (A⁻¹)ᴴ * A⁻¹ := by rw [conjTranspose_mul_self_of_mem_stiefelSet hY, Matrix.mul_one]
  set G : Matrix (Fin k) (Fin k) 𝕜 := Zᴴ * Z
  have hG_PSD : G.PosSemidef := posSemidef_conjTranspose_mul_self Z
  have hG : G.IsHermitian := hG_PSD.isHermitian
  have hGsa : IsSelfAdjoint G := hG.isSelfAdjoint
  set φ : ℝ → ℝ := fun t ↦ if t = 0 then 1 else Real.arctan (Real.sqrt t) / Real.sqrt t
  set ψ : ℝ → ℝ := fun t ↦ (Real.arctan (Real.sqrt t)) ^ 2
  set Δ : Matrix (Fin n) (Fin k) 𝕜 := grassLog X Y
  have hΔ_eq : Δ = Z * cfc φ G := rfl
  have hΔΔ : Δᴴ * Δ = cfc ψ G := by
    calc Δᴴ * Δ = (cfc φ G)ᴴ * (Zᴴ * Z) * cfc φ G := by
          simp only [hΔ_eq, conjTranspose_mul, Matrix.mul_assoc]
      _ = cfc φ G * G * cfc φ G := by rw [cfc_conjTranspose_eq' hG φ]
      _ = cfc (fun t ↦ t * (φ t) ^ 2) G := by
          nth_rw 2 [← cfc_id' ℝ G hGsa]
          rw [← cfc_mul φ (fun x : ℝ ↦ x) G (G.finite_real_spectrum.continuousOn _)
            (G.finite_real_spectrum.continuousOn _),
            ← cfc_mul (fun t ↦ φ t * t) φ G (G.finite_real_spectrum.continuousOn _)
            (G.finite_real_spectrum.continuousOn _)]
          exact cfc_congr fun t _ ↦ by simp [sq]; ring
      _ = cfc ψ G := by
          refine cfc_congr fun t ht ↦ ?_
          have ht0 : 0 ≤ t := spectrum_nonneg_of_posSemidef' hG_PSD ht
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · simp [φ, ψ]
          · simp only [φ, ψ, ht_pos.ne', ↓reduceIte, div_pow, ← mul_div_assoc,
              Real.sq_sqrt ht_pos.le, mul_div_cancel_left₀ _ ht_pos.ne']
  have hC : cfc (fun u : ℝ ↦ Real.cos (Real.sqrt u)) (Δᴴ * Δ) =
      cfc (fun t : ℝ ↦ (1 + t) ^ (-(1 / 2 : ℝ))) G := by
    rw [hΔΔ, ← cfc_comp' (fun u : ℝ ↦ Real.cos (Real.sqrt u)) ψ G
      ((G.finite_real_spectrum.image ψ).continuousOn _)
      (G.finite_real_spectrum.continuousOn _) hGsa]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_posSemidef' hG_PSD ht
    have harctan0 : 0 ≤ Real.arctan (Real.sqrt t) := Real.arctan_nonneg.mpr (Real.sqrt_nonneg t)
    dsimp only [ψ]
    rw [Real.sqrt_sq harctan0, cos_arctan_eq_inv_sqrt ht0]
  have hS : cfc φ G * cfc (fun u : ℝ ↦ Real.sinc (Real.sqrt u)) (Δᴴ * Δ) =
      cfc (fun t : ℝ ↦ (1 + t) ^ (-(1 / 2 : ℝ))) G := by
    rw [hΔΔ, ← cfc_comp' (fun u : ℝ ↦ Real.sinc (Real.sqrt u)) ψ G
      ((G.finite_real_spectrum.image ψ).continuousOn _) (G.finite_real_spectrum.continuousOn _)
      hGsa, ← cfc_mul φ (fun x ↦ Real.sinc (Real.sqrt (ψ x))) G
        (G.finite_real_spectrum.continuousOn _) (G.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_posSemidef' hG_PSD ht
    have harctan0 : 0 ≤ Real.arctan (Real.sqrt t) := Real.arctan_nonneg.mpr (Real.sqrt_nonneg t)
    dsimp only [ψ, φ]
    rw [Real.sqrt_sq harctan0]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hat_ne : Real.arctan (Real.sqrt t) ≠ 0 := (Real.arctan_pos.mpr hsq_pos).ne'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht_pos.ne'), Real.sinc_of_ne_zero hat_ne,
        sin_arctan_eq_sqrt_div_sqrt ht0]
      field_simp [hsq_pos.ne', hat_ne]
  have h1pG_pos : (1 + G).PosDef := by
    rw [hgram]
    have hAinv_inj : Function.Injective (A⁻¹).mulVec := by
      intro x y hxy
      have := congrArg (A *ᵥ ·) hxy
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet,
        Matrix.one_mulVec] using this
    exact posDef_conjTranspose_mul_self_of_mulVec_inj hAinv_inj
  have h1pG_rpow : cfc (fun t : ℝ ↦ (1 + t) ^ (-(1 / 2 : ℝ))) G = (1 + G) ^ (-(1 / 2 : ℝ)) := by
    rw [CFC.rpow_eq_cfc_real h1pG_pos.posSemidef.nonneg]
    have h1G_eq : 1 + G = cfc (fun t : ℝ ↦ 1 + t) G := by
      rw [cfc_add (a := G) (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t), cfc_const 1 G hGsa,
        Algebra.algebraMap_eq_smul_one, one_smul, cfc_id' ℝ G hGsa]
    rw [h1G_eq, ← cfc_comp' (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (fun t : ℝ ↦ 1 + t) G
      ((G.finite_real_spectrum.image _).continuousOn _)
      (G.finite_real_spectrum.continuousOn _) hGsa]
  calc grassExp X (grassLog X Y)
      = X * cfc (fun t : ℝ ↦ Real.cos (Real.sqrt t)) (Δᴴ * Δ) +
          (Z * cfc φ G) * cfc (fun t : ℝ ↦ Real.sinc (Real.sqrt t)) (Δᴴ * Δ) := rfl
    _ = X * (1 + G) ^ (-(1 / 2 : ℝ)) + Z * (1 + G) ^ (-(1 / 2 : ℝ)) := by
          rw [hC, Matrix.mul_assoc Z, hS, h1pG_rpow]
    _ = (X + Z) * (1 + G) ^ (-(1 / 2 : ℝ)) := by rw [← Matrix.add_mul]
    _ = (Y * A⁻¹) * ((A⁻¹)ᴴ * A⁻¹) ^ (-(1 / 2 : ℝ)) := by rw [hXpZ, hgram]
    _ = Y * (A⁻¹ * ((A⁻¹)ᴴ * A⁻¹) ^ (-(1 / 2 : ℝ))) := by simp only [Matrix.mul_assoc]

/-- When `X, Y ∈ stiefelSet 𝕜 n k` and `IsUnit (Xᴴ * Y)`, `grassExp X (grassLog X Y)` equals
`Y * Q` for a unitary matrix `Q ∈ unitaryGroup (Fin k) 𝕜`. -/
theorem grassExp_grassLog_eq_mul_unitary {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) (hU : IsUnit (Xᴴ * Y)) :
    ∃ Q ∈ unitaryGroup (Fin k) 𝕜, grassExp X (grassLog X Y) = Y * Q := by
  set A : Matrix (Fin k) (Fin k) 𝕜 := Xᴴ * Y
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hU
  have hAinv_inj : Function.Injective (A⁻¹).mulVec := by
    intro x y hxy
    have := congrArg (A *ᵥ ·) hxy
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec] using this
  have hpos : ((A⁻¹)ᴴ * A⁻¹).PosDef := posDef_conjTranspose_mul_self_of_mulVec_inj hAinv_inj
  set Q : Matrix (Fin k) (Fin k) 𝕜 := A⁻¹ * ((A⁻¹)ᴴ * A⁻¹) ^ (-(1 / 2 : ℝ))
  have hQ_st : Q ∈ stiefelSet 𝕜 k k := orth_mem_stiefelSet hpos
  have hQ_mem : Q ∈ unitaryGroup (Fin k) 𝕜 := by
    rw [mem_unitaryGroup_iff']
    simpa [star_eq_conjTranspose] using conjTranspose_mul_self_of_mem_stiefelSet hQ_st
  exact ⟨Q, hQ_mem, grassExp_grassLog_eq_polar hX hY hU⟩

/-- `grassExp X (grassLog X Y)` recovers the orthogonal projector `Y * Yᴴ` whenever
`X, Y ∈ stiefelSet 𝕜 n k` and `(Xᴴ * Y).det ≠ 0`. -/
theorem grassExp_grassLog_mul_conjTranspose {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) (hdet : (Xᴴ * Y).det ≠ 0) :
    grassExp X (grassLog X Y) * (grassExp X (grassLog X Y))ᴴ = Y * Yᴴ := by
  have hU : IsUnit (Xᴴ * Y) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨Q, hQ, hEq⟩ := grassExp_grassLog_eq_mul_unitary hX hY hU
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  rw [hEq, conjTranspose_mul, Matrix.mul_assoc Y Q, ← Matrix.mul_assoc Q Qᴴ, hQmul,
    Matrix.one_mul]

/-- `grassExp X (grassLog X Y)` spans the same Grassmannian point as `Y` whenever
`X, Y ∈ stiefelSet 𝕜 n k` and `(Xᴴ * Y).det ≠ 0`. -/
theorem stiefelSpan_grassExp_grassLog {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) (hdet : (Xᴴ * Y).det ≠ 0) :
    stiefelSpan (grassExp X (grassLog X Y))
        (grassExp_mem_stiefelSet hX (grassLog_tangent hX Y)) =
      stiefelSpan Y hY := by
  exact grassmannToProj_injective (by
    rw [grassmannToProj_stiefelSpan, grassmannToProj_stiefelSpan hY]
    exact grassExp_grassLog_mul_conjTranspose hX hY hdet)

/-- When `X, Y ∈ stiefelSet 𝕜 n k` and `Xᴴ * Y` is positive definite, `grassExp X (grassLog X Y)`
equals `Y` identically. -/
theorem grassExp_grassLog_of_posDef {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) (hPos : (Xᴴ * Y).PosDef) :
    grassExp X (grassLog X Y) = Y := by
  set A : Matrix (Fin k) (Fin k) 𝕜 := Xᴴ * Y
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hPos.isUnit
  have hAinv_pos : (A⁻¹).PosDef := hPos.inv
  have hAinv_herm : (A⁻¹).IsHermitian := hAinv_pos.isHermitian
  have hAinv_sa : IsSelfAdjoint (A⁻¹) := hAinv_herm.isSelfAdjoint
  have hAA_pos : (A⁻¹ * A⁻¹).PosDef := by
    have hAinv_inj : Function.Injective (A⁻¹).mulVec := by
      intro x y hxy
      have := congrArg (A *ᵥ ·) hxy
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet,
        Matrix.one_mulVec] using this
    simpa only [hAinv_herm.eq] using posDef_conjTranspose_mul_self_of_mulVec_inj hAinv_inj
  have hsq_eq : A⁻¹ * A⁻¹ = cfc (fun t : ℝ ↦ t ^ 2) (A⁻¹) := by
    rw [← sq, ← cfc_pow_id (R := ℝ) (A⁻¹) 2]
  have hrpow : ((A⁻¹)ᴴ * A⁻¹) ^ (-(1 / 2 : ℝ)) = A := by
    rw [hAinv_herm.eq, CFC.rpow_eq_cfc_real hAA_pos.posSemidef.nonneg, hsq_eq,
      ← cfc_comp' (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (fun t : ℝ ↦ t ^ 2) (A⁻¹)
        (((A⁻¹).finite_real_spectrum.image _).continuousOn _)
        ((A⁻¹).finite_real_spectrum.continuousOn _) hAinv_sa]
    have hinv_eq : cfc (fun x : ℝ ↦ (x ^ 2) ^ (-(1 / 2 : ℝ))) (A⁻¹) =
        cfc (fun x : ℝ ↦ x⁻¹) (A⁻¹) := by
      refine cfc_congr fun t ht ↦ ?_
      have ht_pos : 0 < t := by
        by_contra hx_le
        push Not at hx_le
        have hx0 : 0 ≤ t := spectrum_nonneg_of_posSemidef' hAinv_pos.posSemidef ht
        have hxeq0 : t = 0 := le_antisymm hx_le hx0
        rw [hxeq0] at ht
        refine ht ?_
        rw [resolventSet, Set.mem_ofPred_eq, map_zero, zero_sub]
        exact hAinv_pos.isUnit.neg
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
      norm_num [Real.rpow_neg_one]
    rw [hinv_eq]
    have hinv_cfc : cfc (fun x : ℝ ↦ x⁻¹) (A⁻¹) = (A⁻¹)⁻¹ := by
      have h := cfc_inv_id (R := ℝ) hAinv_pos.isUnit.unit hAinv_sa
      simpa [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit] using h
    rw [hinv_cfc, Matrix.nonsing_inv_nonsing_inv A hAdet]
  rw [grassExp_grassLog_eq_polar hX hY hPos.isUnit]
  change Y * (A⁻¹ * ((A⁻¹)ᴴ * A⁻¹) ^ (-(1 / 2 : ℝ))) = Y
  rw [hrpow, Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one]

end GrassmannGeometryCore

end Papers.arxiv_2611_22819

end
