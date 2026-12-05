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

public import Papers.arxiv_2611_22819.Basic
public import TauCeti.Analysis.Matrix.Polar

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Basis Alignment and Aligned SCF for Unitarily Invariant NEPv

This module formalizes Section 2.2 (`sec:aaaligned`) of `arXiv:2611.22819v1` over `[RCLike 𝕜]`:
the Stiefel same-range equivalence, the closed-form local alignment formula and its unitary polar
factor, the global basis alignment operator `Matrix.basisAlign` with optimality, uniqueness,
unitary invariance, and `C^∞` regularity away from `det (Xᴴ * M) = 0`, and the single-valuedness
and local continuity/differentiability of the aligned SCF fixed-point map via `Matrix.IsUIParam`.

## Main declarations

* `Matrix.stiefelSet_mul_conjTranspose_eq_iff`,
  `Matrix.stiefelSet_range_toEuclideanLin_eq_iff_exists_unitary`,
  `Matrix.stiefelSet_range_toEuclideanLin_eq_iff`: Stiefel same-range and projection equivalence.
* `Matrix.alignLocalFormula`, `Matrix.alignLocalFormula_mul_unitary`,
  `Matrix.alignLocalFormula_polarFactor_mem_unitaryGroup`,
  `Matrix.alignLocalFormula_polarFactor_eq_polarUnitary`,
  `Matrix.alignLocalFormula_mem_stiefelSet`, `Matrix.alignLocalFormula_mul_conjTranspose`:
  closed-form polar alignment formula and connection to `Units.polarUnitary`.
* `Matrix.basisAlign`, `Matrix.basisAlign_mem_stiefelSet`,
  `Matrix.basisAlign_mul_conjTranspose`, `Matrix.basisAlign_mul_unitary`,
  `Matrix.basisAlign_min_frobenius`, `Matrix.basisAlign_unique_min_of_det_ne_zero`,
  `Matrix.isOpen_det_conjTranspose_mul_ne_zero`, `Matrix.basisAlign_contDiffOn`,
  `Matrix.basisAlign_differentiableAt`, `Matrix.basisAlign_continuousAt`:
  global basis alignment, Frobenius optimality, uniqueness, unitary invariance, and `C^∞`
  smoothness on `{A | (Aᴴ * M).det ≠ 0}`.
* `Matrix.matVec`, `Matrix.matUnvec`, `Matrix.alignedSCFSet`, `Matrix.basisAlign_isUIParam`,
  `Matrix.aligned_scf_singleValued`, `Matrix.aligned_scf_continuousAt_and_differentiableAt`,
  `Matrix.aligned_scf_continuousOn_and_differentiableOn`:
  vectorization bridge to `Matrix.IsUIParam` and regularity of the aligned SCF fixed-point map.

## Source correspondence

`local_acceleration_uiNEPv.tex` (`arXiv:2611.22819v1`):
* Section 2.2 (`\label{def:alignment}`, `\label{eq:alignment}`, `\label{eq:alignX}`):
  `Matrix.alignLocalFormula`, `Matrix.basisAlign`, `Matrix.basisAlign_min_frobenius`,
  `Matrix.alignLocalFormula_polarFactor_eq_polarUnitary`.
* Section 2.2 (`\label{lem:alignment_smooth}`): `Matrix.basisAlign_unique_min_of_det_ne_zero`,
  `Matrix.basisAlign_mul_unitary`, `Matrix.basisAlign_contDiffOn`,
  `Matrix.basisAlign_differentiableAt`, `Matrix.basisAlign_continuousAt`.
* Section 2.2 (`\label{eq:alignasuip}`, `\label{eq:fpalignedscf}`,
  `\label{lem:aligned_scf_smooth}`):
  `Matrix.basisAlign_isUIParam`, `Matrix.alignedSCFSet`, `Matrix.aligned_scf_singleValued`,
  `Matrix.aligned_scf_continuousAt_and_differentiableAt`,
  `Matrix.aligned_scf_continuousOn_and_differentiableOn`.

-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2611_22819

open Matrix

/-! ### Stiefel Same-Range Equivalence -/

section StiefelRange

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A matrix `Y ∈ stiefelSet 𝕜 n k` has the same orthogonal projection `Y * Yᴴ = X * Xᴴ` as `X`
if and only if `Y = X * Q` for some unitary `Q ∈ unitaryGroup (Fin k) 𝕜`. -/
theorem stiefelSet_mul_conjTranspose_eq_iff {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hY : Y ∈ stiefelSet 𝕜 n k) :
    Y * Yᴴ = X * Xᴴ ↔ ∃ Q ∈ unitaryGroup (Fin k) 𝕜, Y = X * Q := by
  constructor
  · intro hproj
    refine ⟨Xᴴ * Y, ?_, ?_⟩
    · rw [mem_unitaryGroup_iff']
      calc star (Xᴴ * Y) * (Xᴴ * Y)
          = Yᴴ * (X * Xᴴ) * Y := by
            simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = Yᴴ * (Y * Yᴴ) * Y := by rw [hproj]
        _ = (Yᴴ * Y) * (Yᴴ * Y) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [conjTranspose_mul_self_of_mem_stiefelSet hY, Matrix.mul_one]
    · calc Y = Y * 1 := (Matrix.mul_one Y).symm
        _ = Y * (Yᴴ * Y) := by rw [conjTranspose_mul_self_of_mem_stiefelSet hY]
        _ = (Y * Yᴴ) * Y := (Matrix.mul_assoc Y Yᴴ Y).symm
        _ = (X * Xᴴ) * Y := by rw [hproj]
        _ = X * (Xᴴ * Y) := Matrix.mul_assoc X Xᴴ Y
  · rintro ⟨Q, hQ, rfl⟩
    have hQmul : Q * Qᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
    calc (X * Q) * (X * Q)ᴴ
        = X * (Q * Qᴴ) * Xᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = X * Xᴴ := by rw [hQmul, Matrix.mul_one]

/-- Two matrices `X, Y ∈ stiefelSet 𝕜 n k` have the same column space
`LinearMap.range Y.toEuclideanLin = LinearMap.range X.toEuclideanLin` if and only if
`Y = X * Q` for some unitary `Q ∈ unitaryGroup (Fin k) 𝕜`. -/
theorem stiefelSet_range_toEuclideanLin_eq_iff_exists_unitary {n k : ℕ}
    {X Y : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) :
    LinearMap.range Y.toEuclideanLin = LinearMap.range X.toEuclideanLin ↔
      ∃ Q ∈ unitaryGroup (Fin k) 𝕜, Y = X * Q := by
  constructor
  · intro hrange
    have hmul : X * (Xᴴ * Y) = Y := by
      apply Matrix.toEuclideanLin.injective
      ext v : 1
      have hv : toEuclideanLin Y v ∈ LinearMap.range (toEuclideanLin X) := by
        rw [← hrange]
        exact ⟨v, rfl⟩
      obtain ⟨c, hc⟩ := hv
      have hcomp : (toEuclideanLin X ∘ₗ toEuclideanLin Xᴴ) (toEuclideanLin Y v) =
          toEuclideanLin Y v := by
        rw [← hc]
        change (toEuclideanLin X ∘ₗ (toEuclideanLin Xᴴ ∘ₗ toEuclideanLin X)) c = _
        rw [toEuclideanLin, toEuclideanLin, ← toLpLin_mul_same,
          conjTranspose_mul_self_of_mem_stiefelSet hX, toLpLin_one, LinearMap.comp_id]
      rw [← LinearMap.comp_apply] at hcomp
      simpa only [toEuclideanLin, ← toLpLin_mul_same, Matrix.mul_assoc] using hcomp
    refine ⟨Xᴴ * Y, ?_, hmul.symm⟩
    rw [mem_unitaryGroup_iff']
    calc star (Xᴴ * Y) * (Xᴴ * Y)
        = Yᴴ * (X * (Xᴴ * Y)) := by
          simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = Yᴴ * Y := by rw [hmul]
      _ = 1 := conjTranspose_mul_self_of_mem_stiefelSet hY
  · rintro ⟨Q, hQ, rfl⟩
    have hQmul : Q * Qᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨Q.toEuclideanLin v, ?_⟩
      change (toEuclideanLin X ∘ₗ toEuclideanLin Q) v = toEuclideanLin (X * Q) v
      dsimp only [toEuclideanLin]
      rw [← toLpLin_mul_same]
    · rintro _ ⟨v, rfl⟩
      refine ⟨Qᴴ.toEuclideanLin v, ?_⟩
      change (toEuclideanLin (X * Q) ∘ₗ toEuclideanLin Qᴴ) v = toEuclideanLin X v
      dsimp only [toEuclideanLin]
      rw [← toLpLin_mul_same, Matrix.mul_assoc, hQmul, Matrix.mul_one]

/-- Two matrices `X, Y ∈ stiefelSet 𝕜 n k` have the same column space if and only if they
determine the same orthogonal projection `Y * Yᴴ = X * Xᴴ`. -/
theorem stiefelSet_range_toEuclideanLin_eq_iff {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k) :
    LinearMap.range Y.toEuclideanLin = LinearMap.range X.toEuclideanLin ↔ Y * Yᴴ = X * Xᴴ :=
  (stiefelSet_range_toEuclideanLin_eq_iff_exists_unitary hX hY).trans
    (stiefelSet_mul_conjTranspose_eq_iff hY).symm

end StiefelRange

/-! ### Closed-Form Alignment Formula and Polar Factor -/

section AlignLocalFormula

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Closed-form local basis alignment formula
`A * (Aᴴ * M) * ((Mᴴ * A) * (Aᴴ * M)) ^ (-1 / 2)`. -/
def alignLocalFormula {n k : ℕ} (M A : Matrix (Fin n) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  A * (Aᴴ * M) * ((Mᴴ * A) * (Aᴴ * M)) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `Matrix.alignLocalFormula`. -/
theorem alignLocalFormula_def {n k : ℕ} (M A : Matrix (Fin n) (Fin k) 𝕜) :
    alignLocalFormula M A = A * (Aᴴ * M) * ((Mᴴ * A) * (Aᴴ * M)) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- When `(Aᴴ * M).det ≠ 0`, the Gram matrix `(Mᴴ * A) * (Aᴴ * M)` is positive definite. -/
theorem posDef_overlapGram_of_det_ne_zero {n k : ℕ} {M A : Matrix (Fin n) (Fin k) 𝕜}
    (hdet : (Aᴴ * M).det ≠ 0) :
    ((Mᴴ * A) * (Aᴴ * M)).PosDef := by
  set B : Matrix (Fin k) (Fin k) 𝕜 := Aᴴ * M
  have hBB : (Mᴴ * A) * (Aᴴ * M) = Bᴴ * B := by
    simp only [B, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hBB]
  have hunit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr hdet.isUnit
  exact PosDef.conjTranspose_mul_self B (Matrix.mulVec_injective_of_isUnit hunit)

/-- `Matrix.alignLocalFormula M` is invariant under right multiplication by any unitary matrix
`Q ∈ unitaryGroup (Fin k) 𝕜`. -/
theorem alignLocalFormula_mul_unitary {n k : ℕ} (M A : Matrix (Fin n) (Fin k) 𝕜)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    alignLocalFormula M (A * Q) = alignLocalFormula M A := by
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  rw [alignLocalFormula_def, alignLocalFormula_def, conjTranspose_mul]
  have h1 : (A * Q) * (Qᴴ * Aᴴ * M) = A * (Aᴴ * M) := by
    calc (A * Q) * (Qᴴ * Aᴴ * M)
        = A * (Q * Qᴴ) * (Aᴴ * M) := by simp only [Matrix.mul_assoc]
      _ = A * (Aᴴ * M) := by rw [hQmul, Matrix.mul_one]
  have h2 : (Mᴴ * (A * Q)) * (Qᴴ * Aᴴ * M) = (Mᴴ * A) * (Aᴴ * M) := by
    calc (Mᴴ * (A * Q)) * (Qᴴ * Aᴴ * M)
        = (Mᴴ * A) * (Q * Qᴴ) * (Aᴴ * M) := by simp only [Matrix.mul_assoc]
      _ = (Mᴴ * A) * (Aᴴ * M) := by rw [hQmul, Matrix.mul_one]
  rw [h1, h2]

/-- When `(Xᴴ * M).det ≠ 0`, the polar factor
`(Xᴴ * M) * ((Mᴴ * X) * (Xᴴ * M)) ^ (-1 / 2)` belongs to `unitaryGroup (Fin k) 𝕜`. -/
theorem alignLocalFormula_polarFactor_mem_unitaryGroup {n k : ℕ}
    {M X : Matrix (Fin n) (Fin k) 𝕜} (hdet : (Xᴴ * M).det ≠ 0) :
    (Xᴴ * M) * ((Mᴴ * X) * (Xᴴ * M)) ^ (-(1 / 2 : ℝ)) ∈ unitaryGroup (Fin k) 𝕜 := by
  have hpos : ((Xᴴ * M)ᴴ * (Xᴴ * M)).PosDef := by
    simpa [conjTranspose_mul, conjTranspose_conjTranspose] using
      posDef_overlapGram_of_det_ne_zero hdet
  have hst := orth_mem_stiefelSet hpos
  rw [mem_unitaryGroup_iff']
  simpa [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] using
    conjTranspose_mul_self_of_mem_stiefelSet hst

/-- Factoring `alignLocalFormula M X` as `X * Q_pol`. -/
theorem alignLocalFormula_eq_mul_polarFactor {n k : ℕ} (M X : Matrix (Fin n) (Fin k) 𝕜) :
    alignLocalFormula M X = X * ((Xᴴ * M) * ((Mᴴ * X) * (Xᴴ * M)) ^ (-(1 / 2 : ℝ))) :=
  Matrix.mul_assoc X (Xᴴ * M) (((Mᴴ * X) * (Xᴴ * M)) ^ (-(1 / 2 : ℝ)))

/-- When `(Xᴴ * M).det ≠ 0`, the alignment rotation
`(Xᴴ * M) * ((Mᴴ * X) * (Xᴴ * M)) ^ (-1 / 2)` coincides with the canonical unitary polar factor
`Units.polarUnitary` of `Xᴴ * M`. -/
theorem alignLocalFormula_polarFactor_eq_polarUnitary {n k : ℕ}
    {M X : Matrix (Fin n) (Fin k) 𝕜} (hdet : (Xᴴ * M).det ≠ 0) :
    (Xᴴ * M) * ((Mᴴ * X) * (Xᴴ * M)) ^ (-(1 / 2 : ℝ)) =
      (((Matrix.isUnit_iff_isUnit_det (Xᴴ * M)).mpr hdet.isUnit).unit.polarUnitary :
        Matrix (Fin k) (Fin k) 𝕜) := by
  set B : Matrix (Fin k) (Fin k) 𝕜 := Xᴴ * M
  set P : Matrix (Fin k) (Fin k) 𝕜 := (Mᴴ * X) * (Xᴴ * M)
  have hP_pos : P.PosDef := posDef_overlapGram_of_det_ne_zero hdet
  have hP_sp : IsStrictlyPositive P := isStrictlyPositive_iff_posDef.2 hP_pos
  have hQ_mem : B * P ^ (-(1 / 2 : ℝ)) ∈ unitaryGroup (Fin k) 𝕜 :=
    alignLocalFormula_polarFactor_mem_unitaryGroup hdet
  let Q : unitary (Matrix (Fin k) (Fin k) 𝕜) := ⟨B * P ^ (-(1 / 2 : ℝ)), hQ_mem⟩
  let S : Matrix (Fin k) (Fin k) 𝕜 := P ^ (1 / 2 : ℝ)
  have hS_nonneg : 0 ≤ S := CFC.rpow_nonneg
  have hQS : (Q : Matrix (Fin k) (Fin k) 𝕜) * S = B := by
    dsimp [Q, S]
    calc B * P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)
        = B * (P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) := Matrix.mul_assoc _ _ _
      _ = B * P ^ (-(1 / 2 : ℝ) + 1 / 2 : ℝ) := by rw [← CFC.rpow_add hP_sp.isUnit]
      _ = B := by
        have hz : -(1 / 2 : ℝ) + 1 / 2 = 0 := by ring
        rw [hz, CFC.rpow_zero P hP_pos.posSemidef.nonneg, Matrix.mul_one]
  exact congrArg Subtype.val
    (Units.polarUnitary_eq_of_mul_eq' ((Matrix.isUnit_iff_isUnit_det B).mpr hdet.isUnit).unit
      hS_nonneg hQS).symm

/-- For `X ∈ stiefelSet 𝕜 n k` with `(Xᴴ * M).det ≠ 0`, `alignLocalFormula M X` lies in
`stiefelSet 𝕜 n k`. -/
theorem alignLocalFormula_mem_stiefelSet {n k : ℕ} {M X : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hdet : (Xᴴ * M).det ≠ 0) :
    alignLocalFormula M X ∈ stiefelSet 𝕜 n k := by
  rw [alignLocalFormula_eq_mul_polarFactor]
  exact mul_mem_stiefelSet hX (alignLocalFormula_polarFactor_mem_unitaryGroup hdet)

/-- For `X ∈ stiefelSet 𝕜 n k` with `(Xᴴ * M).det ≠ 0`, `alignLocalFormula M X` preserves the
orthogonal projection `X * Xᴴ`. -/
theorem alignLocalFormula_mul_conjTranspose {n k : ℕ} {M X : Matrix (Fin n) (Fin k) 𝕜}
    (hX : X ∈ stiefelSet 𝕜 n k) (hdet : (Xᴴ * M).det ≠ 0) :
    alignLocalFormula M X * (alignLocalFormula M X)ᴴ = X * Xᴴ := by
  have hmem := alignLocalFormula_mem_stiefelSet hX hdet
  refine (stiefelSet_mul_conjTranspose_eq_iff hmem).mpr ?_
  exact ⟨_, alignLocalFormula_polarFactor_mem_unitaryGroup hdet,
    alignLocalFormula_eq_mul_polarFactor M X⟩

end AlignLocalFormula

/-! ### Basis Alignment, Optimality, Uniqueness, and Smoothness -/

section BasisAlign

variable {𝕜 : Type*} [RCLike 𝕜]

private def conjTransposeRectCLM (n k : ℕ) :
    Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] Matrix (Fin k) (Fin n) 𝕜 :=
  let L : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] Matrix (Fin k) (Fin n) 𝕜 :=
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun r A ↦ by rw [RingHom.id_apply, conjTranspose_smul, star_trivial] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

private def matrixMulRectCLM (l m r : ℕ) :
    Matrix (Fin l) (Fin m) 𝕜 →L[ℝ] Matrix (Fin m) (Fin r) 𝕜 →L[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
  let L : Matrix (Fin l) (Fin m) 𝕜 →ₗ[ℝ] Matrix (Fin m) (Fin r) 𝕜 →L[ℝ]
      Matrix (Fin l) (Fin r) 𝕜 :=
    { toFun := fun A ↦
        let LA : Matrix (Fin m) (Fin r) 𝕜 →ₗ[ℝ] Matrix (Fin l) (Fin r) 𝕜 :=
          { toFun := fun B ↦ A * B
            map_add' := fun B C ↦ Matrix.mul_add A B C
            map_smul' := fun c B ↦ by simp [Matrix.mul_smul] }
        { LA with cont := LinearMap.continuous_of_finiteDimensional LA }
      map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by ext B i j; simp [Matrix.smul_mul] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

/-- The fiber `{Y ∈ stiefelSet 𝕜 n k | Y * Yᴴ = P}` of Stiefel matrices with orthogonal
projection `P`. -/
def stiefelFiber (n k : ℕ) (P : Matrix (Fin n) (Fin n) 𝕜) :
    Set (Matrix (Fin n) (Fin k) 𝕜) :=
  {Y | Y ∈ stiefelSet 𝕜 n k ∧ Y * Yᴴ = P}

/-- Definitional unfolding of `Matrix.stiefelFiber`. -/
theorem stiefelFiber_def (n k : ℕ) (P : Matrix (Fin n) (Fin n) 𝕜) :
    stiefelFiber n k P = {Y : Matrix (Fin n) (Fin k) 𝕜 | Y ∈ stiefelSet 𝕜 n k ∧ Y * Yᴴ = P} :=
  rfl

/-- Membership characterization for `Matrix.stiefelFiber`. -/
@[simp]
theorem mem_stiefelFiber_iff {n k : ℕ} {P : Matrix (Fin n) (Fin n) 𝕜}
    {Y : Matrix (Fin n) (Fin k) 𝕜} :
    Y ∈ stiefelFiber n k P ↔ Y ∈ stiefelSet 𝕜 n k ∧ Y * Yᴴ = P :=
  Iff.rfl

private lemma isCompact_stiefelFiber {n k : ℕ} (P : Matrix (Fin n) (Fin n) 𝕜) :
    IsCompact (stiefelFiber n k P) := by
  have hclosed1 : IsClosed (stiefelSet 𝕜 n k) := by
    have hcont : Continuous (fun Y : Matrix (Fin n) (Fin k) 𝕜 ↦ Yᴴ * Y) :=
      (matrixMulRectCLM (𝕜 := 𝕜) k n k).isBoundedBilinearMap.continuous.comp
        ((conjTransposeRectCLM (𝕜 := 𝕜) n k).continuous.prodMk continuous_id)
    have heq : stiefelSet 𝕜 n k = (fun Y : Matrix (Fin n) (Fin k) 𝕜 ↦ Yᴴ * Y) ⁻¹' {1} := by
      ext Y
      simp [mem_stiefelSet_iff]
    rw [heq]
    exact isClosed_singleton.preimage hcont
  have hclosed2 : IsClosed {Y : Matrix (Fin n) (Fin k) 𝕜 | Y * Yᴴ = P} := by
    have hcont : Continuous (fun Y : Matrix (Fin n) (Fin k) 𝕜 ↦ Y * Yᴴ) :=
      (matrixMulRectCLM (𝕜 := 𝕜) n k n).isBoundedBilinearMap.continuous.comp
        (continuous_id.prodMk (conjTransposeRectCLM (𝕜 := 𝕜) n k).continuous)
    exact isClosed_singleton.preimage hcont
  have hclosed : IsClosed (stiefelFiber n k P) := hclosed1.inter hclosed2
  have hbdd : Bornology.IsBounded (stiefelFiber n k P) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin n) (Fin k) 𝕜)).mpr
      ⟨Real.sqrt k, fun Y hY ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖Y‖ ^ 2 = (k : ℝ) := frobenius_norm_sq_of_mem_stiefelSet hY.1
    rw [← Real.sqrt_sq (norm_nonneg Y), hsq]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Every nonempty Stiefel fiber `stiefelFiber n k P` attains a Frobenius-norm minimizer
relative to `M`. -/
theorem exists_min_stiefelFiber {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {P : Matrix (Fin n) (Fin n) 𝕜} (hne : (stiefelFiber n k P).Nonempty) :
    ∃ Y ∈ stiefelFiber n k P,
      IsMinOn (fun Z : Matrix (Fin n) (Fin k) 𝕜 ↦ ‖Z - M‖) (stiefelFiber n k P) Y :=
  (isCompact_stiefelFiber P).exists_isMinOn hne
    ((continuous_id.sub continuous_const).norm.continuousOn)

/-- Chosen Frobenius-norm minimizer over a nonempty Stiefel fiber `stiefelFiber n k P`,
depending only on `M` and the projection `P`. -/
def stiefelAlignMinimizer {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    (P : Matrix (Fin n) (Fin n) 𝕜) (hne : (stiefelFiber n k P).Nonempty) :
    Matrix (Fin n) (Fin k) 𝕜 :=
  Classical.choose (exists_min_stiefelFiber M hne)

private lemma stiefelAlignMinimizer_mem {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {P : Matrix (Fin n) (Fin n) 𝕜} (hne : (stiefelFiber n k P).Nonempty) :
    stiefelAlignMinimizer M P hne ∈ stiefelFiber n k P :=
  (Classical.choose_spec (exists_min_stiefelFiber M hne)).1

private lemma stiefelAlignMinimizer_isMinOn {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {P : Matrix (Fin n) (Fin n) 𝕜} (hne : (stiefelFiber n k P).Nonempty) :
    IsMinOn (fun Z : Matrix (Fin n) (Fin k) 𝕜 ↦ ‖Z - M‖) (stiefelFiber n k P)
      (stiefelAlignMinimizer M P hne) :=
  (Classical.choose_spec (exists_min_stiefelFiber M hne)).2

/-- Global basis alignment `⟦A⟧_M` (`def:alignment`, `eq:alignment`): equals the closed-form
polar alignment `alignLocalFormula M A` whenever `(Aᴴ * M).det ≠ 0`, and on `stiefelSet 𝕜 n k`
selects a global Frobenius minimizer over `{Y ∈ stiefelSet 𝕜 n k | Y * Yᴴ = A * Aᴴ}` depending
only on `A * Aᴴ` when `(Aᴴ * M).det = 0`. -/
def basisAlign {n k : ℕ} (M A : Matrix (Fin n) (Fin k) 𝕜) :
    Matrix (Fin n) (Fin k) 𝕜 := by
  classical
  exact if (Aᴴ * M).det ≠ 0 then alignLocalFormula M A
    else if h : (stiefelFiber n k (A * Aᴴ)).Nonempty then stiefelAlignMinimizer M (A * Aᴴ) h
    else A

/-- When `(Aᴴ * M).det ≠ 0`, `basisAlign M A` agrees with `alignLocalFormula M A`. -/
theorem basisAlign_eq_alignLocalFormula_of_det_ne_zero {n k : ℕ}
    {M A : Matrix (Fin n) (Fin k) 𝕜} (hdet : (Aᴴ * M).det ≠ 0) :
    basisAlign M A = alignLocalFormula M A := by
  classical
  simp [basisAlign, hdet]

private lemma basisAlign_eq_minimizer_of_det_eq_zero {n k : ℕ}
    {M A : Matrix (Fin n) (Fin k) 𝕜} (hdet : ¬ (Aᴴ * M).det ≠ 0)
    (hne : (stiefelFiber n k (A * Aᴴ)).Nonempty) :
    basisAlign M A = stiefelAlignMinimizer M (A * Aᴴ) hne := by
  classical
  rw [basisAlign]
  simp only [hdet, ↓reduceIte, hne, ↓reduceDIte]

/-- For every `X ∈ stiefelSet 𝕜 n k`, `basisAlign M X` lies in `stiefelSet 𝕜 n k`. -/
theorem basisAlign_mem_stiefelSet {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) :
    basisAlign M X ∈ stiefelSet 𝕜 n k := by
  by_cases hdet : (Xᴴ * M).det ≠ 0
  · rw [basisAlign_eq_alignLocalFormula_of_det_ne_zero hdet]
    exact alignLocalFormula_mem_stiefelSet hX hdet
  · have hne : (stiefelFiber n k (X * Xᴴ)).Nonempty := ⟨X, hX, rfl⟩
    rw [basisAlign_eq_minimizer_of_det_eq_zero hdet hne]
    exact (stiefelAlignMinimizer_mem M hne).1

/-- For every `X ∈ stiefelSet 𝕜 n k`, `basisAlign M X` preserves the orthogonal projection
`X * Xᴴ`. -/
theorem basisAlign_mul_conjTranspose {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) :
    basisAlign M X * (basisAlign M X)ᴴ = X * Xᴴ := by
  by_cases hdet : (Xᴴ * M).det ≠ 0
  · rw [basisAlign_eq_alignLocalFormula_of_det_ne_zero hdet]
    exact alignLocalFormula_mul_conjTranspose hX hdet
  · have hne : (stiefelFiber n k (X * Xᴴ)).Nonempty := ⟨X, hX, rfl⟩
    rw [basisAlign_eq_minimizer_of_det_eq_zero hdet hne]
    exact (stiefelAlignMinimizer_mem M hne).2

/-- Right unitary invariance of `basisAlign` (`lem:alignment_smooth`): for all
`X ∈ stiefelSet 𝕜 n k` and `Q ∈ unitaryGroup (Fin k) 𝕜`, `basisAlign M (X * Q) = basisAlign M X`. -/
theorem basisAlign_mul_unitary {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k)
    {Q : Matrix (Fin k) (Fin k) 𝕜} (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    basisAlign M (X * Q) = basisAlign M X := by
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hQmul' : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hQdet : Qᴴ.det ≠ 0 := by
    intro hz
    have h1 : (Qᴴ * Q).det = 0 := by rw [det_mul, hz, zero_mul]
    rw [hQmul', det_one] at h1
    exact one_ne_zero h1
  have hdet_iff : ((X * Q)ᴴ * M).det ≠ 0 ↔ (Xᴴ * M).det ≠ 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, det_mul, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hQdet, h⟩⟩
  have hproj : (X * Q) * (X * Q)ᴴ = X * Xᴴ := by
    calc (X * Q) * (X * Q)ᴴ
        = X * (Q * Qᴴ) * Xᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = X * Xᴴ := by rw [hQmul, Matrix.mul_one]
  by_cases hdet : (Xᴴ * M).det ≠ 0
  · have hdetQ : ((X * Q)ᴴ * M).det ≠ 0 := hdet_iff.mpr hdet
    rw [basisAlign_eq_alignLocalFormula_of_det_ne_zero hdetQ,
      basisAlign_eq_alignLocalFormula_of_det_ne_zero hdet]
    exact alignLocalFormula_mul_unitary M X hQ
  · have hdetQ : ¬ ((X * Q)ᴴ * M).det ≠ 0 := fun h ↦ hdet (hdet_iff.mp h)
    have hne : (stiefelFiber n k (X * Xᴴ)).Nonempty := ⟨X, hX, rfl⟩
    have hneQ : (stiefelFiber n k ((X * Q) * (X * Q)ᴴ)).Nonempty := by
      rw [hproj]
      exact hne
    rw [basisAlign_eq_minimizer_of_det_eq_zero hdetQ hneQ,
      basisAlign_eq_minimizer_of_det_eq_zero hdet hne]
    congr 1

private lemma frobenius_re_inner_eq_re_trace {n k : ℕ} (A B : Matrix (Fin n) (Fin k) 𝕜) :
    RCLike.re ⟪A, B⟫_𝕜 = RCLike.re (Aᴴ * B).trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul]

private lemma alignLocalFormula_min_frobenius_and_unique {n k : ℕ}
    {M X Y : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k)
    (hdet : (Xᴴ * M).det ≠ 0) (hY : Y ∈ stiefelSet 𝕜 n k) (hproj : Y * Yᴴ = X * Xᴴ) :
    ‖alignLocalFormula M X - M‖ ≤ ‖Y - M‖ ∧
      (‖Y - M‖ ≤ ‖alignLocalFormula M X - M‖ → Y = alignLocalFormula M X) := by
  set X₀ : Matrix (Fin n) (Fin k) 𝕜 := alignLocalFormula M X
  have hX₀ : X₀ ∈ stiefelSet 𝕜 n k := alignLocalFormula_mem_stiefelSet hX hdet
  have hX₀proj : X₀ * X₀ᴴ = X * Xᴴ := alignLocalFormula_mul_conjTranspose hX hdet
  obtain ⟨W, hW, hYW⟩ := (stiefelSet_mul_conjTranspose_eq_iff hY).mp (hproj.trans hX₀proj.symm)
  set B : Matrix (Fin k) (Fin k) 𝕜 := Xᴴ * M
  set P : Matrix (Fin k) (Fin k) 𝕜 := (Mᴴ * X) * (Xᴴ * M)
  have hP_pos : P.PosDef := posDef_overlapGram_of_det_ne_zero hdet
  have hP_sp : IsStrictlyPositive P := isStrictlyPositive_iff_posDef.2 hP_pos
  set S : Matrix (Fin k) (Fin k) 𝕜 := P ^ (1 / 2 : ℝ)
  set R : Matrix (Fin k) (Fin k) 𝕜 := P ^ (1 / 4 : ℝ)
  have hR_herm : R.IsHermitian := by
    rw [show R = P ^ (1 / 4 : ℝ) from rfl, CFC.rpow_eq_cfc_real hP_pos.posSemidef.nonneg]
    exact isHermitian_iff_isSelfAdjoint.2 IsSelfAdjoint.cfc
  have hR_unit : IsUnit R := by
    refine ⟨⟨R, P ^ (-(1 / 4 : ℝ)), ?_, ?_⟩, rfl⟩
    · rw [← CFC.rpow_add hP_sp.isUnit]
      have hz : (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 := by ring
      rw [hz, CFC.rpow_zero P hP_pos.posSemidef.nonneg]
    · rw [← CFC.rpow_add hP_sp.isUnit]
      have hz : -(1 / 4 : ℝ) + (1 / 4 : ℝ) = 0 := by ring
      rw [hz, CFC.rpow_zero P hP_pos.posSemidef.nonneg]
  have hRR : Rᴴ * R = S := by
    rw [hR_herm.eq]
    dsimp [R, S]
    rw [← CFC.rpow_add hP_sp.isUnit]
    norm_num
  have hS_pos : S.PosDef :=
    hRR ▸ PosDef.conjTranspose_mul_self R (Matrix.mulVec_injective_of_isUnit hR_unit)
  set Q : Matrix (Fin k) (Fin k) 𝕜 := B * P ^ (-(1 / 2 : ℝ))
  have hQ_mem : Q ∈ unitaryGroup (Fin k) 𝕜 := alignLocalFormula_polarFactor_mem_unitaryGroup hdet
  have hQ_left : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ_mem
  have hQS : Q * S = B := by
    dsimp [Q, S]
    calc B * P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)
        = B * (P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) := Matrix.mul_assoc _ _ _
      _ = B * P ^ (-(1 / 2 : ℝ) + 1 / 2 : ℝ) := by rw [← CFC.rpow_add hP_sp.isUnit]
      _ = B := by
        have hz : -(1 / 2 : ℝ) + 1 / 2 = 0 := by ring
        rw [hz, CFC.rpow_zero P hP_pos.posSemidef.nonneg, Matrix.mul_one]
  have hX₀M : X₀ᴴ * M = S := by
    have hX₀eq : X₀ = X * Q := alignLocalFormula_eq_mul_polarFactor M X
    calc X₀ᴴ * M = Qᴴ * (Xᴴ * M) := by rw [hX₀eq, conjTranspose_mul, Matrix.mul_assoc]
      _ = Qᴴ * (Q * S) := by rw [hQS]
      _ = (Qᴴ * Q) * S := (Matrix.mul_assoc Qᴴ Q S).symm
      _ = S := by rw [hQ_left, Matrix.one_mul]
  have hYM : Yᴴ * M = Wᴴ * S := by
    calc Yᴴ * M = (X₀ * W)ᴴ * M := by rw [hYW]
      _ = Wᴴ * (X₀ᴴ * M) := by rw [conjTranspose_mul, Matrix.mul_assoc]
      _ = Wᴴ * S := by rw [hX₀M]
  set b := hS_pos.isHermitian.eigenvectorBasis
  set μ : Fin k → ℝ := hS_pos.isHermitian.eigenvalues
  have hμ_pos : ∀ i : Fin k, 0 < μ i := hS_pos.eigenvalues_pos
  have hSb : ∀ i : Fin k, S.toEuclideanLin (b i) = (μ i : 𝕜) • b i := by
    intro i
    apply WithLp.ofLp_injective 2
    change S *ᵥ (b i).ofLp = _
    have hsmul : ((μ i : 𝕜) • b i).ofLp = μ i • (b i).ofLp := by
      ext r
      change (μ i : 𝕜) * (b i).ofLp r = μ i • (b i).ofLp r
      exact (RCLike.real_smul_eq_coe_mul (μ i) ((b i).ofLp r)).symm
    rw [hsmul]
    exact hS_pos.isHermitian.mulVec_eigenvectorBasis i
  have hWh_iso : ∀ i : Fin k, ‖Wᴴ.toEuclideanLin (b i)‖ = 1 := by
    intro i
    have hWmul : (Wᴴ)ᴴ * Wᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hW
    have hnorm_sq : ‖Wᴴ.toEuclideanLin (b i)‖ ^ 2 = ‖b i‖ ^ 2 := by
      apply RCLike.ofReal_injective (K := 𝕜)
      simp only [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
      change ⟪b i, (toEuclideanLin (Wᴴ)ᴴ ∘ₗ toEuclideanLin Wᴴ) (b i)⟫_𝕜 = _
      dsimp only [toEuclideanLin]
      rw [← toLpLin_mul_same, hWmul, toLpLin_one, LinearMap.id_apply]
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hbi, one_pow] at hnorm_sq
    nlinarith [norm_nonneg (Wᴴ.toEuclideanLin (b i))]
  have hre_le : ∀ i : Fin k, RCLike.re ⟪b i, Wᴴ.toEuclideanLin (b i)⟫_𝕜 ≤ 1 := by
    intro i
    have h1 := RCLike.re_le_norm ⟪b i, Wᴴ.toEuclideanLin (b i)⟫_𝕜
    have h2 := norm_inner_le_norm (𝕜 := 𝕜) (b i) (Wᴴ.toEuclideanLin (b i))
    rw [b.orthonormal.1 i, hWh_iso i, mul_one] at h2
    exact h1.trans h2
  have htr_eq : RCLike.re ⟪X₀, M⟫_𝕜 - RCLike.re ⟪Y, M⟫_𝕜 =
      ∑ i : Fin k, μ i * (1 - RCLike.re ⟪b i, Wᴴ.toEuclideanLin (b i)⟫_𝕜) := by
    have hre_sub : RCLike.re (X₀ᴴ * M).trace - RCLike.re (Yᴴ * M).trace =
        RCLike.re ((X₀ᴴ * M).trace - (Yᴴ * M).trace) := by
      rw [map_sub]
    rw [frobenius_re_inner_eq_re_trace, frobenius_re_inner_eq_re_trace, hre_sub, hX₀M, hYM,
      ← trace_sub]
    have hmat : S - Wᴴ * S = (1 - Wᴴ) * S := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [hmat]
    have htr : ((1 - Wᴴ) * S).trace = (((1 - Wᴴ) * S).toEuclideanLin).trace 𝕜 _ := by
      rw [toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]
    rw [htr, LinearMap.trace_eq_sum_inner _ b, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : ((1 - Wᴴ) * S).toEuclideanLin (b i) =
        toEuclideanLin (1 - Wᴴ) (toEuclideanLin S (b i)) := by
      change (toEuclideanLin ((1 - Wᴴ) * S)) (b i) =
        (toEuclideanLin (1 - Wᴴ) ∘ₗ toEuclideanLin S) (b i)
      dsimp only [toEuclideanLin]
      rw [← toLpLin_mul_same]
    rw [hcomp, hSb i, map_smul, inner_smul_right]
    simp only [map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
      inner_sub_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, one_pow, RCLike.ofReal_one]
    change RCLike.re ((μ i : 𝕜) * (1 - ⟪b i, Wᴴ.toEuclideanLin (b i)⟫_𝕜)) = _
    rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, map_sub,
      RCLike.one_re]
  have hdiff_sq : ‖Y - M‖ ^ 2 - ‖X₀ - M‖ ^ 2 =
      2 * ∑ i : Fin k, μ i * (1 - RCLike.re ⟪b i, Wᴴ.toEuclideanLin (b i)⟫_𝕜) := by
    have h1 : ‖Y - M‖ ^ 2 = ‖Y‖ ^ 2 - 2 * RCLike.re ⟪Y, M⟫_𝕜 + ‖M‖ ^ 2 := norm_sub_sq (𝕜 := 𝕜) Y M
    have h2 : ‖X₀ - M‖ ^ 2 = ‖X₀‖ ^ 2 - 2 * RCLike.re ⟪X₀, M⟫_𝕜 + ‖M‖ ^ 2 :=
      norm_sub_sq (𝕜 := 𝕜) X₀ M
    rw [h1, h2, frobenius_norm_sq_of_mem_stiefelSet hY,
      frobenius_norm_sq_of_mem_stiefelSet hX₀, ← htr_eq]
    ring
  have hsum_nonneg :
      0 ≤ ∑ i : Fin k, μ i * (1 - RCLike.re ⟪b i, Wᴴ.toEuclideanLin (b i)⟫_𝕜) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ_pos i).le (sub_nonneg.mpr (hre_le i))
  have hle : ‖X₀ - M‖ ≤ ‖Y - M‖ := by
    have hsq : ‖X₀ - M‖ ^ 2 ≤ ‖Y - M‖ ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg (Y - M))).2
  refine ⟨hle, fun hge ↦ ?_⟩
  have hsum_le :
      ∑ i : Fin k, μ i * (1 - RCLike.re ⟪b i, Wᴴ.toEuclideanLin (b i)⟫_𝕜) ≤ 0 := by
    have hsq : ‖Y - M‖ ^ 2 ≤ ‖X₀ - M‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (Y - M)) hge 2
    linarith
  have hsum_zero :
      ∑ i : Fin k, μ i * (1 - RCLike.re ⟪b i, Wᴴ.toEuclideanLin (b i)⟫_𝕜) = 0 :=
    le_antisymm hsum_le hsum_nonneg
  have hterm_zero : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      μ i * (1 - RCLike.re ⟪b i, Wᴴ.toEuclideanLin (b i)⟫_𝕜) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hμ_pos i).le (sub_nonneg.mpr (hre_le i))).mp hsum_zero
  have hWh_id : Wᴴ = 1 := by
    apply Matrix.toEuclideanLin.injective
    refine b.toBasis.ext fun i ↦ ?_
    rw [OrthonormalBasis.coe_toBasis]
    have hti := hterm_zero i (Finset.mem_univ i)
    have hre1 : RCLike.re ⟪b i, Wᴴ.toEuclideanLin (b i)⟫_𝕜 = 1 := by
      rcases mul_eq_zero.mp hti with hμ0 | hsub0
      · exact absurd hμ0 (hμ_pos i).ne'
      · linarith
    have hsub_sq : ‖b i - Wᴴ.toEuclideanLin (b i)‖ ^ 2 = 0 := by
      rw [@norm_sub_sq 𝕜, b.orthonormal.1 i, hWh_iso i, hre1]
      ring
    have hsub0 : b i - Wᴴ.toEuclideanLin (b i) = 0 := by
      rw [sq_eq_zero_iff, norm_eq_zero] at hsub_sq
      exact hsub_sq
    rw [← sub_eq_zero.mp hsub0]
    simp [toEuclideanLin, toLpLin_one]
  have hW1 : W = 1 := by
    calc W = (Wᴴ)ᴴ := (conjTranspose_conjTranspose W).symm
      _ = 1ᴴ := by rw [hWh_id]
      _ = 1 := conjTranspose_one
  rw [hYW, hW1, Matrix.mul_one]

/-- Variational characterization of `basisAlign` (`eq:alignment`): for every
`X ∈ stiefelSet 𝕜 n k` and every `Y ∈ stiefelSet 𝕜 n k` with `Y * Yᴴ = X * Xᴴ`,
`‖basisAlign M X - M‖ ≤ ‖Y - M‖`. -/
theorem basisAlign_min_frobenius {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {X Y : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) (hY : Y ∈ stiefelSet 𝕜 n k)
    (hproj : Y * Yᴴ = X * Xᴴ) :
    ‖basisAlign M X - M‖ ≤ ‖Y - M‖ := by
  classical
  by_cases hdet : (Xᴴ * M).det ≠ 0
  · rw [basisAlign_eq_alignLocalFormula_of_det_ne_zero hdet]
    exact (alignLocalFormula_min_frobenius_and_unique hX hdet hY hproj).1
  · have hne : (stiefelFiber n k (X * Xᴴ)).Nonempty := ⟨X, hX, rfl⟩
    rw [basisAlign_eq_minimizer_of_det_eq_zero hdet hne]
    exact stiefelAlignMinimizer_isMinOn M hne ⟨hY, hproj⟩

/-- Uniqueness of the alignment minimizer when `(Xᴴ * M).det ≠ 0` (`lem:alignment_smooth`):
`basisAlign M X = alignLocalFormula M X`, and any `Y ∈ stiefelSet 𝕜 n k` with `Y * Yᴴ = X * Xᴴ`
and `‖Y - M‖ ≤ ‖basisAlign M X - M‖` equals `basisAlign M X`. -/
theorem basisAlign_unique_min_of_det_ne_zero {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {X : Matrix (Fin n) (Fin k) 𝕜} (hX : X ∈ stiefelSet 𝕜 n k) (hdet : (Xᴴ * M).det ≠ 0) :
    basisAlign M X = alignLocalFormula M X ∧
      ∀ Y ∈ stiefelSet 𝕜 n k, Y * Yᴴ = X * Xᴴ →
        ‖Y - M‖ ≤ ‖basisAlign M X - M‖ → Y = basisAlign M X := by
  have hval := basisAlign_eq_alignLocalFormula_of_det_ne_zero hdet
  refine ⟨hval, fun Y hY hproj hle ↦ ?_⟩
  rw [hval] at hle ⊢
  exact (alignLocalFormula_min_frobenius_and_unique hX hdet hY hproj).2 hle

/-- The non-singularity locus `{A | (Aᴴ * M).det ≠ 0}` is open. -/
theorem isOpen_det_conjTranspose_mul_ne_zero {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜) :
    IsOpen {A : Matrix (Fin n) (Fin k) 𝕜 | (Aᴴ * M).det ≠ 0} := by
  have hcont : Continuous (fun A : Matrix (Fin n) (Fin k) 𝕜 ↦ (Aᴴ * M).det) :=
    ((matrixMulRectCLM (𝕜 := 𝕜) k n k).isBoundedBilinearMap.continuous.comp
      ((conjTransposeRectCLM (𝕜 := 𝕜) n k).continuous.prodMk continuous_const)).matrix_det
  exact isOpen_ne.preimage hcont

/-- `basisAlign M` is `C^∞` (with respect to real/imaginary parts in the Frobenius norm) on the
open set `{A | (Aᴴ * M).det ≠ 0}` (`lem:alignment_smooth`). -/
theorem basisAlign_contDiffOn {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜) :
    ContDiffOn ℝ ⊤ (basisAlign M) {A : Matrix (Fin n) (Fin k) 𝕜 | (Aᴴ * M).det ≠ 0} := by
  let U : Set (Matrix (Fin n) (Fin k) 𝕜) := {A | (Aᴴ * M).det ≠ 0}
  let f₁ : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin k) (Fin k) 𝕜 := fun A ↦ Aᴴ * M
  let f₂ : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin k) (Fin k) 𝕜 := fun A ↦ (Mᴴ * A) * (Aᴴ * M)
  have hf₁ : ContDiffOn ℝ ⊤ f₁ U :=
    ContDiff.comp_contDiffOn
      ((matrixMulRectCLM (𝕜 := 𝕜) k n k).isBoundedBilinearMap.contDiff)
      ((conjTransposeRectCLM (𝕜 := 𝕜) n k).contDiff.contDiffOn.prodMk (contDiffOn_const (c := M)))
  have hMA : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin n) (Fin k) 𝕜 ↦ Mᴴ * A) U :=
    ((matrixMulRectCLM (𝕜 := 𝕜) k n k) Mᴴ).contDiff.contDiffOn
  have hf₂ : ContDiffOn ℝ ⊤ f₂ U :=
    ContDiff.comp_contDiffOn
      ((matrixMulRectCLM (𝕜 := 𝕜) k k k).isBoundedBilinearMap.contDiff)
      (hMA.prodMk hf₁)
  have hrpow : ContDiffOn ℝ ⊤ (fun A ↦ (f₂ A) ^ (-(1 / 2 : ℝ))) U :=
    ContDiffOn.comp (contDiffOn_rpow_frobenius (-(1 / 2 : ℝ)) (r := ⊤)) hf₂
      fun A hA ↦ posDef_overlapGram_of_det_ne_zero hA
  have hprod1 : ContDiffOn ℝ ⊤ (fun A ↦ A * f₁ A) U :=
    ContDiff.comp_contDiffOn
      ((matrixMulRectCLM (𝕜 := 𝕜) n k k).isBoundedBilinearMap.contDiff)
      (contDiff_id.contDiffOn.prodMk hf₁)
  have halign : ContDiffOn ℝ ⊤ (alignLocalFormula M) U := by
    have heq : (alignLocalFormula M : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜) =
        fun A ↦ (A * f₁ A) * (f₂ A) ^ (-(1 / 2 : ℝ)) := by
      ext1 A
      rfl
    rw [heq]
    exact ContDiff.comp_contDiffOn
      ((matrixMulRectCLM (𝕜 := 𝕜) n k k).isBoundedBilinearMap.contDiff)
      (hprod1.prodMk hrpow)
  refine halign.congr fun A hA ↦ basisAlign_eq_alignLocalFormula_of_det_ne_zero hA

/-- At any `X` with `(Xᴴ * M).det ≠ 0`, `basisAlign M` is `ℝ`-differentiable at `X`
(`lem:alignment_smooth`). -/
theorem basisAlign_differentiableAt {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {X : Matrix (Fin n) (Fin k) 𝕜} (hdet : (Xᴴ * M).det ≠ 0) :
    DifferentiableAt ℝ (basisAlign M) X :=
  ((basisAlign_contDiffOn M).contDiffAt
    ((isOpen_det_conjTranspose_mul_ne_zero M).mem_nhds hdet)).differentiableAt (by simp)

/-- At any `X` with `(Xᴴ * M).det ≠ 0`, `basisAlign M` is continuous at `X`
(`lem:alignment_smooth`). -/
theorem basisAlign_continuousAt {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {X : Matrix (Fin n) (Fin k) 𝕜} (hdet : (Xᴴ * M).det ≠ 0) :
    ContinuousAt (basisAlign M) X :=
  (basisAlign_differentiableAt M hdet).continuousAt

end BasisAlign

/-! ### Aligned SCF and Lemma 2 (`lem:aligned_scf_smooth`) -/

section AlignedSCF

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Vectorization `matVec(A) : Fin (n * k) → 𝕜` of an `n × k` matrix `A`. -/
def matVec {n k : ℕ} (A : Matrix (Fin n) (Fin k) 𝕜) : Fin (n * k) → 𝕜 :=
  fun idx ↦
    let ij := finProdFinEquiv.symm idx
    A ij.1 ij.2

omit [RCLike 𝕜] in
/-- Definitional unfolding of `Matrix.matVec`. -/
theorem matVec_def {n k : ℕ} (A : Matrix (Fin n) (Fin k) 𝕜) :
    matVec A = fun idx ↦ let ij := finProdFinEquiv.symm idx; A ij.1 ij.2 :=
  rfl

/-- Matricization `matUnvec(v) : Matrix (Fin n) (Fin k) 𝕜` of a vector `v : Fin (n * k) → 𝕜`. -/
def matUnvec {n k : ℕ} (v : Fin (n * k) → 𝕜) : Matrix (Fin n) (Fin k) 𝕜 :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

omit [RCLike 𝕜] in
/-- Definitional unfolding of `Matrix.matUnvec`. -/
theorem matUnvec_def {n k : ℕ} (v : Fin (n * k) → 𝕜) :
    matUnvec v = Matrix.of fun i j ↦ v (finProdFinEquiv (i, j)) :=
  rfl

omit [RCLike 𝕜] in
/-- Left inverse identity `matUnvec (matVec A) = A`. -/
@[simp]
theorem matUnvec_matVec {n k : ℕ} (A : Matrix (Fin n) (Fin k) 𝕜) :
    matUnvec (matVec A) = A := by
  ext i j
  simp only [matUnvec_def, matVec_def, Matrix.of_apply, Equiv.symm_apply_apply]

omit [RCLike 𝕜] in
/-- Right inverse identity `matVec (matUnvec v) = v`. -/
@[simp]
theorem matVec_matUnvec {n k : ℕ} (v : Fin (n * k) → 𝕜) :
    matVec (matUnvec v) = v := by
  ext idx
  simp only [matUnvec_def, matVec_def, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

private def matVecCLM (n k : ℕ) :
    Matrix (Fin n) (Fin k) 𝕜 →L[ℝ] (Fin (n * k) → 𝕜) :=
  let L : Matrix (Fin n) (Fin k) 𝕜 →ₗ[ℝ] (Fin (n * k) → 𝕜) :=
    { toFun := matVec
      map_add' := fun A B ↦ by ext idx; simp [matVec_def]
      map_smul' := fun r A ↦ by ext idx; simp [matVec_def] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

private def matUnvecCLM (n k : ℕ) :
    (Fin (n * k) → 𝕜) →L[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
  let L : (Fin (n * k) → 𝕜) →ₗ[ℝ] Matrix (Fin n) (Fin k) 𝕜 :=
    { toFun := matUnvec
      map_add' := fun u v ↦ by ext i j; simp [matUnvec_def]
      map_smul' := fun r v ↦ by ext i j; simp [matUnvec_def] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

/-- The set-valued aligned SCF fixed-point map `g(X)` (`eq:fpalignedscf`): all aligned
orthonormal eigenbases `basisAlign M Y` where `Y` is a lowest-`k` orthonormal eigenbasis of
`H X`. -/
def alignedSCFSet {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (hH : IsHermitianValued H) (X : Matrix (Fin n) (Fin k) 𝕜) :
    Set (Matrix (Fin n) (Fin k) 𝕜) :=
  {Z | ∃ Y : Matrix (Fin n) (Fin k) 𝕜,
    IsEigenbasisLowestK (H X) (hH X) Y ∧ Z = basisAlign M Y}

/-- Definitional unfolding of `Matrix.alignedSCFSet`. -/
theorem alignedSCFSet_def {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    (H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (hH : IsHermitianValued H) (X : Matrix (Fin n) (Fin k) 𝕜) :
    alignedSCFSet M H hH X =
      {Z | ∃ Y : Matrix (Fin n) (Fin k) 𝕜,
        IsEigenbasisLowestK (H X) (hH X) Y ∧ Z = basisAlign M Y} :=
  rfl

/-- Membership characterization for `Matrix.alignedSCFSet`. -/
@[simp]
theorem mem_alignedSCFSet_iff {n k : ℕ} {M : Matrix (Fin n) (Fin k) 𝕜}
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    {hH : IsHermitianValued H} {X Z : Matrix (Fin n) (Fin k) 𝕜} :
    Z ∈ alignedSCFSet M H hH X ↔
      ∃ Y : Matrix (Fin n) (Fin k) 𝕜,
        IsEigenbasisLowestK (H X) (hH X) Y ∧ Z = basisAlign M Y :=
  Iff.rfl

/-- Basis alignment induces a unitarily invariant parameterization
`(matVec ∘ basisAlign M, H ∘ matUnvec)` of any Hermitian-valued, right unitarily invariant `H`
(`eq:alignasuip`). -/
theorem basisAlign_isUIParam {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hH : IsHermitianValued H) (hInv : IsRightUnitaryInvariant H) :
    IsUIParam H (matVec ∘ basisAlign M) (H ∘ matUnvec) := by
  rw [isUIParam_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro X hX Q hQ
    simp only [Function.comp_apply, basisAlign_mul_unitary M hX hQ]
  · intro y
    exact hH (matUnvec y)
  · intro X hX
    simp only [Function.comp_apply, matUnvec_matVec]
    obtain ⟨Q, hQ, hAlign⟩ := (stiefelSet_mul_conjTranspose_eq_iff
      (basisAlign_mem_stiefelSet M hX)).mp (basisAlign_mul_conjTranspose M hX)
    rw [hAlign, hInv X Q hQ]

private lemma alignedSCFSet_eq_singleton_of_param {n k : ℕ} (M : Matrix (Fin n) (Fin k) 𝕜)
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hH : IsHermitianValued H) {X : Matrix (Fin n) (Fin k) 𝕜} {w : Fin (n * k) → 𝕜}
    (hparam : paramSCFSet (matVec ∘ basisAlign M) (H ∘ matUnvec) (fun y ↦ hH (matUnvec y))
      (matVec X) = {w}) :
    alignedSCFSet M H hH X = {matUnvec w} := by
  ext Z
  rw [mem_alignedSCFSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    have hY' : matVec (basisAlign M Y) ∈ paramSCFSet (matVec ∘ basisAlign M) (H ∘ matUnvec)
        (fun y ↦ hH (matUnvec y)) (matVec X) := by
      rw [mem_paramSCFSet_iff]
      exact ⟨Y, by simpa [Function.comp_apply, matUnvec_matVec] using hY, rfl⟩
    have hvec : matVec (basisAlign M Y) = w := by rwa [hparam, Set.mem_singleton_iff] at hY'
    rw [← hvec, matUnvec_matVec]
  · rintro rfl
    have hw : w ∈ paramSCFSet (matVec ∘ basisAlign M) (H ∘ matUnvec) (fun y ↦ hH (matUnvec y))
        (matVec X) := by
      rw [hparam]
      exact Set.mem_singleton w
    rw [mem_paramSCFSet_iff] at hw
    obtain ⟨Y, hY, hYw⟩ := hw
    refine ⟨Y, by simpa [Function.comp_apply, matUnvec_matVec] using hY, ?_⟩
    rw [hYw, Function.comp_apply, matUnvec_matVec]

/-- **Lemma 2 (i)** (`lem:aligned_scf_smooth`): under an eigengap `λ_{k-1}(H X) < λ_k(H X)`,
the aligned SCF fixed-point map `alignedSCFSet M H hH X` is the singleton `{basisAlign M Y}` for
any lowest-`k` orthonormal eigenbasis `Y` of `H X`. -/
theorem aligned_scf_singleValued {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    (M : Matrix (Fin n) (Fin k) 𝕜)
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hH : IsHermitianValued H) (hInv : IsRightUnitaryInvariant H)
    {X : Matrix (Fin n) (Fin k) 𝕜} (hgap : IsHermitian.eigengap (hH X) hk₀ hk)
    {Y : Matrix (Fin n) (Fin k) 𝕜} (hY : IsEigenbasisLowestK (H X) (hH X) Y) :
    alignedSCFSet M H hH X = {basisAlign M Y} := by
  have hUI := basisAlign_isUIParam M hH hInv
  have hparam := param_scf_singleValued hk₀ hk hUI (y := matVec X)
    (by simpa [Function.comp_apply, matUnvec_matVec] using hgap)
    (by simpa [Function.comp_apply, matUnvec_matVec] using hY)
  have hset := alignedSCFSet_eq_singleton_of_param M hH hparam
  simpa [Function.comp_apply, matUnvec_matVec] using hset

/-- **Lemma 2 (ii), pointwise form** (`lem:aligned_scf_smooth`): if `H X₀` has an eigengap with
lowest-`k` orthonormal eigenbasis `Y₀` satisfying `(Y₀ᴴ * M).det ≠ 0`, and `H` is continuous at
`X₀`, then on an open neighborhood `V` of `X₀` the aligned SCF map is single-valued and agrees
with a map `g` that is continuous at `X₀`, and `ℝ`-differentiable at `X₀` when `H` is
`ℝ`-differentiable at `X₀`. -/
theorem aligned_scf_continuousAt_and_differentiableAt {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    (M : Matrix (Fin n) (Fin k) 𝕜)
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hH : IsHermitianValued H) (hInv : IsRightUnitaryInvariant H)
    {X₀ : Matrix (Fin n) (Fin k) 𝕜} (hgap : IsHermitian.eigengap (hH X₀) hk₀ hk)
    {Y₀ : Matrix (Fin n) (Fin k) 𝕜} (hY₀ : IsEigenbasisLowestK (H X₀) (hH X₀) Y₀)
    (hdet : (Y₀ᴴ * M).det ≠ 0) (hH_cont : ContinuousAt H X₀) :
    ∃ V : Set (Matrix (Fin n) (Fin k) 𝕜), IsOpen V ∧ X₀ ∈ V ∧
      ∃ g : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜,
        (∀ X ∈ V, IsHermitian.eigengap (hH X) hk₀ hk ∧ alignedSCFSet M H hH X = {g X}) ∧
        g X₀ = basisAlign M Y₀ ∧
        ContinuousAt g X₀ ∧
        (DifferentiableAt ℝ H X₀ → DifferentiableAt ℝ g X₀) := by
  have hUI := basisAlign_isUIParam M hH hInv
  have hHhat_cont : ContinuousAt (H ∘ matUnvec) (matVec X₀) := by
    change ContinuousAt (H ∘ (matUnvecCLM (𝕜 := 𝕜) n k)) (matVec X₀)
    exact ContinuousAt.comp (by simpa [matUnvecCLM, matUnvec_matVec] using hH_cont)
      (matUnvecCLM (𝕜 := 𝕜) n k).continuous.continuousAt
  have hρ_cont : ContinuousAt (matVec ∘ basisAlign M) Y₀ :=
    (matVecCLM (𝕜 := 𝕜) n k).continuous.continuousAt.comp (basisAlign_continuousAt M hdet)
  obtain ⟨Vy, hVy_open, hX₀_Vy, gy, hgy_spec, hgy_eq, hgy_cont, hgy_diff⟩ :=
    param_scf_continuousAt_and_differentiableAt hk₀ hk hUI (y₀ := matVec X₀)
      (by simpa [Function.comp_apply, matUnvec_matVec] using hgap)
      (by simpa [Function.comp_apply, matUnvec_matVec] using hY₀)
      hHhat_cont hρ_cont
  let V : Set (Matrix (Fin n) (Fin k) 𝕜) := matVec ⁻¹' Vy
  have hV_open : IsOpen V := hVy_open.preimage (matVecCLM (𝕜 := 𝕜) n k).continuous
  let g : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜 :=
    fun X ↦ matUnvec (gy (matVec X))
  refine ⟨V, hV_open, hX₀_Vy, g, ?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨hgapX, hparamX⟩ := hgy_spec (matVec X) hX
    refine ⟨by simpa [Function.comp_apply, matUnvec_matVec] using hgapX, ?_⟩
    exact alignedSCFSet_eq_singleton_of_param M hH hparamX
  · dsimp [g]
    rw [hgy_eq, Function.comp_apply, matUnvec_matVec]
  · change ContinuousAt ((matUnvecCLM (𝕜 := 𝕜) n k) ∘ gy ∘ (matVecCLM (𝕜 := 𝕜) n k)) X₀
    exact (matUnvecCLM (𝕜 := 𝕜) n k).continuous.continuousAt.comp
      (hgy_cont.comp (matVecCLM (𝕜 := 𝕜) n k).continuous.continuousAt)
  · intro hH_diff
    have hHhat_diff : DifferentiableAt ℝ (H ∘ matUnvec) (matVec X₀) := by
      change DifferentiableAt ℝ (H ∘ (matUnvecCLM (𝕜 := 𝕜) n k)) (matVec X₀)
      have hH_at : DifferentiableAt ℝ H (matUnvecCLM (𝕜 := 𝕜) n k (matVec X₀)) := by
        have heq : (matUnvecCLM (𝕜 := 𝕜) n k (matVec X₀)) = X₀ := matUnvec_matVec X₀
        rw [heq]
        exact hH_diff
      exact DifferentiableAt.comp (matVec X₀) hH_at
        (matUnvecCLM (𝕜 := 𝕜) n k).differentiableAt
    have hρ_diff : DifferentiableAt ℝ (matVec ∘ basisAlign M) Y₀ :=
      (matVecCLM (𝕜 := 𝕜) n k).differentiableAt.comp Y₀ (basisAlign_differentiableAt M hdet)
    have hgy_diff' := hgy_diff hHhat_diff hρ_diff
    change DifferentiableAt ℝ
      ((matUnvecCLM (𝕜 := 𝕜) n k) ∘ gy ∘ (matVecCLM (𝕜 := 𝕜) n k)) X₀
    exact (matUnvecCLM (𝕜 := 𝕜) n k).differentiableAt.comp X₀
      (hgy_diff'.comp X₀ (matVecCLM (𝕜 := 𝕜) n k).differentiableAt)

/-- **Lemma 2 (ii), neighborhood form** (`lem:aligned_scf_smooth`): if `H X₀` has an eigengap
with lowest-`k` orthonormal eigenbasis `Y₀` satisfying `(Y₀ᴴ * M).det ≠ 0`, and `H` is
continuous on an open neighborhood `W_X` of `X₀`, then on an open neighborhood `V ⊆ W_X` of `X₀`
the aligned SCF map is single-valued and agrees with a map `g` that is `ContinuousOn` `V`, and
`DifferentiableOn ℝ` on `V` when `H` is `DifferentiableOn ℝ` on `W_X`. -/
theorem aligned_scf_continuousOn_and_differentiableOn {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    (M : Matrix (Fin n) (Fin k) 𝕜)
    {H : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hH : IsHermitianValued H) (hInv : IsRightUnitaryInvariant H)
    {X₀ : Matrix (Fin n) (Fin k) 𝕜} (hgap : IsHermitian.eigengap (hH X₀) hk₀ hk)
    {Y₀ : Matrix (Fin n) (Fin k) 𝕜} (hY₀ : IsEigenbasisLowestK (H X₀) (hH X₀) Y₀)
    (hdet : (Y₀ᴴ * M).det ≠ 0)
    {W_X : Set (Matrix (Fin n) (Fin k) 𝕜)} (hWX_open : IsOpen W_X) (hX₀_WX : X₀ ∈ W_X)
    (hH_cont : ContinuousOn H W_X) :
    ∃ V : Set (Matrix (Fin n) (Fin k) 𝕜), IsOpen V ∧ X₀ ∈ V ∧ V ⊆ W_X ∧
      ∃ g : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜,
        (∀ X ∈ V, IsHermitian.eigengap (hH X) hk₀ hk ∧ alignedSCFSet M H hH X = {g X}) ∧
        g X₀ = basisAlign M Y₀ ∧
        ContinuousOn g V ∧
        (DifferentiableOn ℝ H W_X → DifferentiableOn ℝ g V) := by
  have hUI := basisAlign_isUIParam M hH hInv
  let W_y : Set (Fin (n * k) → 𝕜) := matUnvec ⁻¹' W_X
  have hWy_open : IsOpen W_y := hWX_open.preimage (matUnvecCLM (𝕜 := 𝕜) n k).continuous
  have hx₀_Wy : matVec X₀ ∈ W_y := by simpa [W_y, matUnvec_matVec] using hX₀_WX
  let W_Y : Set (Matrix (Fin n) (Fin k) 𝕜) := {A | (Aᴴ * M).det ≠ 0}
  have hWY_open : IsOpen W_Y := isOpen_det_conjTranspose_mul_ne_zero M
  have hY₀_WY : Y₀ ∈ W_Y := hdet
  have hHhat_cont : ContinuousOn (H ∘ matUnvec) W_y :=
    hH_cont.comp (matUnvecCLM (𝕜 := 𝕜) n k).continuous.continuousOn (fun _ hy ↦ hy)
  have hρ_cont : ContinuousOn (matVec ∘ basisAlign M) W_Y :=
    (matVecCLM (𝕜 := 𝕜) n k).continuous.continuousOn.comp
      (basisAlign_contDiffOn M).continuousOn (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨Vy, hVy_open, hx₀_Vy, hVy_Wy, gy, hgy_spec, hgy_eq, hgy_cont, hgy_diff⟩ :=
    param_scf_continuousOn_and_differentiableOn hk₀ hk hUI (y₀ := matVec X₀)
      (by simpa [Function.comp_apply, matUnvec_matVec] using hgap)
      (by simpa [Function.comp_apply, matUnvec_matVec] using hY₀)
      hWy_open hx₀_Wy hWY_open hY₀_WY hHhat_cont hρ_cont
  let V : Set (Matrix (Fin n) (Fin k) 𝕜) := matVec ⁻¹' Vy
  have hV_open : IsOpen V := hVy_open.preimage (matVecCLM (𝕜 := 𝕜) n k).continuous
  have hV_WX : V ⊆ W_X := fun X hX ↦ by
    have h1 := hVy_Wy hX
    simpa [W_y, matUnvec_matVec] using h1
  let g : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin k) 𝕜 :=
    fun X ↦ matUnvec (gy (matVec X))
  refine ⟨V, hV_open, hx₀_Vy, hV_WX, g, ?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨hgapX, hparamX⟩ := hgy_spec (matVec X) hX
    refine ⟨by simpa [Function.comp_apply, matUnvec_matVec] using hgapX, ?_⟩
    exact alignedSCFSet_eq_singleton_of_param M hH hparamX
  · dsimp [g]
    rw [hgy_eq, Function.comp_apply, matUnvec_matVec]
  · change ContinuousOn ((matUnvecCLM (𝕜 := 𝕜) n k) ∘ gy ∘ (matVecCLM (𝕜 := 𝕜) n k)) V
    exact (matUnvecCLM (𝕜 := 𝕜) n k).continuous.continuousOn.comp
      (hgy_cont.comp (matVecCLM (𝕜 := 𝕜) n k).continuous.continuousOn fun _ hX ↦ hX)
      (fun _ _ ↦ Set.mem_univ _)
  · intro hH_diff
    have hHhat_diff : DifferentiableOn ℝ (H ∘ matUnvec) W_y :=
      hH_diff.comp (matUnvecCLM (𝕜 := 𝕜) n k).differentiable.differentiableOn (fun _ hy ↦ hy)
    have hρ_diff : DifferentiableOn ℝ (matVec ∘ basisAlign M) W_Y :=
      (matVecCLM (𝕜 := 𝕜) n k).differentiable.differentiableOn.comp
        ((basisAlign_contDiffOn M).differentiableOn (by simp)) (fun _ _ ↦ Set.mem_univ _)
    have hgy_diff' := hgy_diff hHhat_diff hρ_diff
    change DifferentiableOn ℝ
      ((matUnvecCLM (𝕜 := 𝕜) n k) ∘ gy ∘ (matVecCLM (𝕜 := 𝕜) n k)) V
    exact (matUnvecCLM (𝕜 := 𝕜) n k).differentiable.differentiableOn.comp
      (hgy_diff'.comp (matVecCLM (𝕜 := 𝕜) n k).differentiable.differentiableOn
        fun _ hX ↦ hX)
      (fun _ _ ↦ Set.mem_univ _)

end AlignedSCF

/-! ### Nontrivial Concrete Instantiations -/

section ConcreteExamples

/-- Nontrivial `3 × 2` Stiefel instantiation of `basisAlign`: rotating a `3 × 2` reference
Stiefel matrix `M` by the `2 × 2` swap unitary matrix `Q ≠ 1` produces a distinct Stiefel matrix
`M * Q ≠ M` whose alignment `basisAlign M (M * Q)` recovers `M`. -/
theorem basisAlign_swap_example {𝕜 : Type*} [RCLike 𝕜] :
    let M : Matrix (Fin 3) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let Q : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    M ∈ stiefelSet 𝕜 3 2 ∧ Q ∈ unitaryGroup (Fin 2) 𝕜 ∧
      M * Q ∈ stiefelSet 𝕜 3 2 ∧ M * Q ≠ M ∧ basisAlign M (M * Q) = M := by
  let M : Matrix (Fin 3) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let Q : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hM : M ∈ stiefelSet 𝕜 3 2 := by
    rw [mem_stiefelSet_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  have hQ : Q ∈ unitaryGroup (Fin 2) 𝕜 := by
    rw [mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : M * Q ≠ M := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [M, Q, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hdet : (Mᴴ * M).det ≠ 0 := by
    rw [conjTranspose_mul_self_of_mem_stiefelSet hM, det_one]
    exact one_ne_zero
  have halignM : basisAlign M M = M := by
    rw [basisAlign_eq_alignLocalFormula_of_det_ne_zero hdet, alignLocalFormula_def,
      conjTranspose_mul_self_of_mem_stiefelSet hM, Matrix.mul_one, Matrix.one_mul, CFC.one_rpow,
      Matrix.mul_one]
  refine ⟨hM, hQ, mul_mem_stiefelSet hM hQ, hne, ?_⟩
  rw [basisAlign_mul_unitary M hM hQ, halignM]

/-- Nontrivial `2 × 1` tilted real Stiefel instantiation of `basisAlign`: aligning
`X = ![-3/5, -4/5]` to `M = ![1, 0]` flips orientation to `![3/5, 4/5] ≠ X`, `≠ M`. -/
theorem basisAlign_tilted_real_example :
    let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let X : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then -(3 / 5 : ℝ) else -(4 / 5 : ℝ)
    let Y : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ)
    X ∈ stiefelSet ℝ 2 1 ∧ Y ∈ stiefelSet ℝ 2 1 ∧ Y ≠ X ∧ Y ≠ M ∧ basisAlign M X = Y := by
  let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let X : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then -(3 / 5 : ℝ) else -(4 / 5 : ℝ)
  let Y : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ)
  have hX : X ∈ stiefelSet ℝ 2 1 := by
    rw [mem_stiefelSet_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [X, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hY : Y ∈ stiefelSet ℝ 2 1 := by
    rw [mem_stiefelSet_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hYX : Y ≠ X := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [X, Y] at h00
    norm_num at h00
  have hYM : Y ≠ M := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Y, M] at h00
    norm_num at h00
  have hXM : Xᴴ * M = Matrix.diagonal (fun _ : Fin 1 ↦ -(3 / 5 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, M, Matrix.mul_apply]
  have hdet : (Xᴴ * M).det ≠ 0 := by
    rw [hXM, det_diagonal]
    norm_num
  have hG : (Mᴴ * X) * (Xᴴ * M) = (9 / 25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, M, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hrpow : ((Mᴴ * X) * (Xᴴ * M)) ^ (-(1 / 2 : ℝ)) =
      (5 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hG]
    set A : Matrix (Fin 1) (Fin 1) ℝ := (9 / 25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    set R : Matrix (Fin 1) (Fin 1) ℝ := (3 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    set S : Matrix (Fin 1) (Fin 1) ℝ := (5 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hA_pos : A.PosDef := by
      have heq : A = Matrix.diagonal (fun _ : Fin 1 ↦ (9 / 25 : ℝ)) := by
        ext i j; fin_cases i; fin_cases j; simp [A]
      rw [heq, posDef_diagonal_iff]
      intro _; norm_num
    have hR_pos : R.PosDef := by
      have heq : R = Matrix.diagonal (fun _ : Fin 1 ↦ (3 / 5 : ℝ)) := by
        ext i j; fin_cases i; fin_cases j; simp [R]
      rw [heq, posDef_diagonal_iff]
      intro _; norm_num
    have hA_sp : IsStrictlyPositive A := isStrictlyPositive_iff_posDef.2 hA_pos
    have hRR : R * R = A := by
      ext i j; fin_cases i; fin_cases j; simp [R, A]; norm_num
    have hsqrtA : A ^ (1 / 2 : ℝ) = R := by
      rw [← CFC.sqrt_eq_rpow]
      exact CFC.sqrt_unique hRR hR_pos.posSemidef.nonneg
    have hRS : R * S = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [R, S]
    have hprod : A ^ (-(1 / 2 : ℝ)) * R = 1 := by
      rw [← hsqrtA, ← CFC.rpow_add hA_sp.isUnit]
      have hz : -(1 / 2 : ℝ) + 1 / 2 = 0 := by ring
      rw [hz, CFC.rpow_zero A hA_pos.posSemidef.nonneg]
    calc A ^ (-(1 / 2 : ℝ))
        = A ^ (-(1 / 2 : ℝ)) * (R * S) := by rw [hRS, Matrix.mul_one]
      _ = (A ^ (-(1 / 2 : ℝ)) * R) * S := (Matrix.mul_assoc _ _ _).symm
      _ = S := by rw [hprod, Matrix.one_mul]
  refine ⟨hX, hY, hYX, hYM, ?_⟩
  rw [basisAlign_eq_alignLocalFormula_of_det_ne_zero hdet, alignLocalFormula_def, hrpow, hXM]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply] <;> norm_num

end ConcreteExamples

end Papers.arxiv_2611_22819

end
