

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solmaz Kia, "From Inverse Problems to
   Adjoint Gradients: A Discrete, Implementation-Oriented Tutorial on PDE-Constrained
   Optimization", arXiv:2610.04789v1, https://arxiv.org/abs/2610.04789v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The Adjoint as a Backward Recursion and Linear State Equations

This module formalizes Section 4 (`sec:backward`, including Subsection 4.1 on linear
state equations) of Solmaz Kia, *From Inverse Problems to Adjoint Gradients: A Discrete,
Implementation-Oriented Tutorial on PDE-Constrained Optimization*
(`arXiv:2610.04789v1`, `Tutorial.tex`).

## Main declarations

* `DiscreteAdjoint.blockLowerBidiag`, `DiscreteAdjoint.blockLowerBidiag_transpose_apply`,
  `DiscreteAdjoint.blockLowerBidiag_mulVec_zero`, `DiscreteAdjoint.blockLowerBidiag_mulVec_succ`,
  `DiscreteAdjoint.blockLowerBidiag_transpose_mulVec_last`,
  `DiscreteAdjoint.blockLowerBidiag_transpose_mulVec_castSucc`,
  `DiscreteAdjoint.det_blockLowerBidiag`, `DiscreteAdjoint.isUnit_blockLowerBidiag_iff`:
  block lower-bidiagonal matrices, their block upper-bidiagonal transposes, forward and backward
  block row actions, block determinant factorization, and blockwise invertibility.
* `DiscreteAdjoint.IsBackwardAdjointSweep`,
  `DiscreteAdjoint.transpose_blockLowerBidiag_mulVec_eq_iff_isBackwardAdjointSweep`,
  `DiscreteAdjoint.backwardAdjointSweep`,
  `DiscreteAdjoint.eq_backwardAdjointSweep_iff_isBackwardAdjointSweep`,
  `DiscreteAdjoint.existsUnique_isBackwardAdjointSweep`: backward adjoint recursion from the
  terminal time level `N - 1` down to `0` and unique solvability under invertible diagonal blocks.
* `DiscreteAdjoint.timeMarchPrevState`, `DiscreteAdjoint.timeMarchResidual`,
  `DiscreteAdjoint.partialJacX_timeMarchResidual`,
  `DiscreteAdjoint.isFirstOrderAdjoint_timeMarchResidual_iff_backwardSweep`,
  `DiscreteAdjoint.firstOrderAdjoint_timeMarchResidual_eq_backwardSweep`,
  `DiscreteAdjoint.partialGradX_add_reg`, `DiscreteAdjoint.terminal_rhs_add_reg`,
  `DiscreteAdjoint.coordGrad_reduced_timeMarchResidual`: assembled time-marching residual with
  prescribed initial data `x₀`, block lower-bidiagonal state Jacobian, equivalence with the
  backward adjoint sweep, regularization independence of the terminal adjoint data, and
  block-assembled reduced gradient.
* `DiscreteAdjoint.linearStateResidual`, `DiscreteAdjoint.partialJacX_linearStateResidual`,
  `DiscreteAdjoint.isFirstOrderAdjoint_linearStateResidual_iff`,
  `DiscreteAdjoint.partialJacU_linearStateResidual_col`,
  `DiscreteAdjoint.coordGrad_reduced_linearStateResidual`: linear state equations `A(p) x + b(p)`,
  transpose adjoint equation, column-wise parameter Jacobian, and reduced gradient formula.
* `DiscreteAdjoint.exists_timeMarchWitness_fin3_fin2`: concrete `N = 3`, `SIdx = Fin 2`
  non-symmetric affine time-marching witness verifying `isUnit_blockLowerBidiag_iff`, exact
  agreement of `backwardAdjointSweep` with `AdjointSensitivity.firstOrderAdjoint`, and a nonzero
  reduced parameter gradient.

## Source correspondence

Corresponds to `Tutorial.tex`, Section 4 (`sec:backward`) and Subsection 4.1:
* Block lower-bidiagonal structure and transpose: `blockLowerBidiag`,
  `blockLowerBidiag_transpose_apply`, `blockLowerBidiag_mulVec_zero`,
  `blockLowerBidiag_mulVec_succ`, `blockLowerBidiag_transpose_mulVec_last`,
  `blockLowerBidiag_transpose_mulVec_castSucc`, `det_blockLowerBidiag`,
  `isUnit_blockLowerBidiag_iff`.
* Backward adjoint recursion: `IsBackwardAdjointSweep`,
  `transpose_blockLowerBidiag_mulVec_eq_iff_isBackwardAdjointSweep`, `backwardAdjointSweep`,
  `eq_backwardAdjointSweep_iff_isBackwardAdjointSweep`, `existsUnique_isBackwardAdjointSweep`.
* Time-marching residual, terminal data, and reduced gradient: `timeMarchResidual`,
  `partialJacX_timeMarchResidual`, `isFirstOrderAdjoint_timeMarchResidual_iff_backwardSweep`,
  `terminal_rhs_add_reg`, `coordGrad_reduced_timeMarchResidual`.
* Subsection 4.1 (`Linear State Equations`): `linearStateResidual`,
  `partialJacX_linearStateResidual`, `isFirstOrderAdjoint_linearStateResidual_iff`,
  `partialJacU_linearStateResidual_col`, `coordGrad_reduced_linearStateResidual`.
-/

@[expose] public section

namespace Papers.arxiv_2610_04789

namespace DiscreteAdjoint

open AdjointSensitivity Filter Set Topology
open scoped Matrix

/-! ### 1. Block Lower-Bidiagonal Matrices and Transpose Structure -/

section BlockLowerBidiag

variable {N : ℕ} {SIdx R : Type*}

/-- Block lower-bidiagonal matrix on `Fin N × SIdx` with diagonal blocks `B k` and subdiagonal
blocks `A k` (`k.1 = l.1 + 1`). Entry `(0, _)` of `A` is unused because initial data contributes
no unknown column. -/
def blockLowerBidiag [Zero R] (B A : Fin N → Matrix SIdx SIdx R) :
    Matrix (Fin N × SIdx) (Fin N × SIdx) R :=
  Matrix.of fun p q ↦
    if q.1 = p.1 then B p.1 p.2 q.2
    else if q.1.1 + 1 = p.1.1 then A p.1 p.2 q.2
    else 0

lemma blockLowerBidiag_def [Zero R] (B A : Fin N → Matrix SIdx SIdx R) :
    blockLowerBidiag B A = Matrix.of fun p q ↦
      if q.1 = p.1 then B p.1 p.2 q.2
      else if q.1.1 + 1 = p.1.1 then A p.1 p.2 q.2
      else 0 := rfl

@[simp, grind =] lemma blockLowerBidiag_apply [Zero R]
    (B A : Fin N → Matrix SIdx SIdx R) (k l : Fin N) (i j : SIdx) :
    blockLowerBidiag B A (k, i) (l, j) =
      if l = k then B k i j else if l.1 + 1 = k.1 then A k i j else 0 := rfl

lemma blockLowerBidiag_apply_diag [Zero R]
    (B A : Fin N → Matrix SIdx SIdx R) (k : Fin N) (i j : SIdx) :
    blockLowerBidiag B A (k, i) (k, j) = B k i j := by
  simp

lemma blockLowerBidiag_apply_subdiag [Zero R]
    (B A : Fin N → Matrix SIdx SIdx R) {k l : Fin N} (h : l.1 + 1 = k.1) (i j : SIdx) :
    blockLowerBidiag B A (k, i) (l, j) = A k i j := by
  have hne : l ≠ k := by
    intro heq
    subst heq
    omega
  simp [hne, h]

lemma blockLowerBidiag_apply_zero [Zero R]
    (B A : Fin N → Matrix SIdx SIdx R) {k l : Fin N}
    (h1 : l ≠ k) (h2 : l.1 + 1 ≠ k.1) (i j : SIdx) :
    blockLowerBidiag B A (k, i) (l, j) = 0 := by
  simp [h1, h2]

/-- Entry formula for the transpose `(blockLowerBidiag B A)ᵀ`, which is block upper-bidiagonal
with diagonal blocks `(B k)ᵀ` and superdiagonal blocks `(A l)ᵀ` where `k.1 + 1 = l.1`. -/
theorem blockLowerBidiag_transpose_apply [Zero R]
    (B A : Fin N → Matrix SIdx SIdx R) (k l : Fin N) (i j : SIdx) :
    (blockLowerBidiag B A)ᵀ (k, i) (l, j) =
      if l = k then (B k)ᵀ i j
      else if k.1 + 1 = l.1 then (A l)ᵀ i j
      else 0 := by
  rw [Matrix.transpose_apply, blockLowerBidiag_apply]
  by_cases hlk : l = k
  · subst hlk
    simp
  · have hkl : k ≠ l := Ne.symm hlk
    simp [hlk, hkl]

/-- First block row of `blockLowerBidiag B A *ᵥ v`: only `B 0` acts on block `0`. -/
theorem blockLowerBidiag_mulVec_zero {n : ℕ} [NonUnitalNonAssocSemiring R] [Fintype SIdx]
    (B A : Fin (n + 1) → Matrix SIdx SIdx R) (v : Fin (n + 1) × SIdx → R) :
    (fun i ↦ (blockLowerBidiag B A *ᵥ v) (0, i)) = B 0 *ᵥ fun j ↦ v (0, j) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [Matrix.mulVec, dotProduct]
  · intro l _ hl
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : l.1 + 1 ≠ (0 : Fin (n + 1)).1 := by simp
    simp [blockLowerBidiag_apply_zero B A hl h0]
  · simp

/-- Inductive block row `k.succ` of `blockLowerBidiag B A *ᵥ v`:
`A k.succ *ᵥ v_{k.castSucc} + B k.succ *ᵥ v_{k.succ}`. -/
theorem blockLowerBidiag_mulVec_succ {n : ℕ} [NonUnitalNonAssocSemiring R] [Fintype SIdx]
    (B A : Fin (n + 1) → Matrix SIdx SIdx R) (v : Fin (n + 1) × SIdx → R) (k : Fin n) :
    (fun i ↦ (blockLowerBidiag B A *ᵥ v) (k.succ, i)) =
      A k.succ *ᵥ (fun j ↦ v (k.castSucc, j)) +
        B k.succ *ᵥ (fun j ↦ v (k.succ, j)) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hne : k.castSucc ≠ k.succ := by
    intro heq
    have hv := congrArg Fin.val heq
    simp [Fin.val_castSucc] at hv
  rw [Finset.sum_eq_add k.castSucc k.succ hne]
  · have hsub : k.castSucc.1 + 1 = k.succ.1 := by simp [Fin.val_castSucc]
    simp [blockLowerBidiag_apply_subdiag B A hsub, Matrix.mulVec, dotProduct]
  · rintro l _ ⟨hl1, hl2⟩
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsub : l.1 + 1 ≠ k.succ.1 := by
      intro heq
      apply hl1
      ext
      simp only [Fin.val_castSucc]
      simp only [Fin.val_succ] at heq
      omega
    simp [blockLowerBidiag_apply_zero B A hl2 hsub]
  · simp
  · simp

private lemma blockLowerBidiag_transpose_mulVec_terminal [NonUnitalNonAssocSemiring R]
    [Fintype SIdx] (B A : Fin N → Matrix SIdx SIdx R) (lam : Fin N × SIdx → R)
    {k : Fin N} (hk : k.1 + 1 = N) :
    (fun i ↦ ((blockLowerBidiag B A)ᵀ *ᵥ lam) (k, i)) =
      (B k)ᵀ *ᵥ fun j ↦ lam (k, j) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp [Matrix.mulVec, dotProduct]
  · intro l _ hl
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hlt : k.1 + 1 ≠ l.1 := by
      rw [hk]
      exact Nat.ne_of_gt l.isLt
    rw [blockLowerBidiag_transpose_apply]
    simp [hl, hlt]
  · simp

private lemma blockLowerBidiag_transpose_mulVec_step [NonUnitalNonAssocSemiring R]
    [Fintype SIdx] (B A : Fin N → Matrix SIdx SIdx R) (lam : Fin N × SIdx → R)
    {k : Fin N} (hk : k.1 + 1 < N) :
    (fun i ↦ ((blockLowerBidiag B A)ᵀ *ᵥ lam) (k, i)) =
      (B k)ᵀ *ᵥ (fun j ↦ lam (k, j)) +
        (A ⟨k.1 + 1, hk⟩)ᵀ *ᵥ (fun j ↦ lam (⟨k.1 + 1, hk⟩, j)) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  let kNext : Fin N := ⟨k.1 + 1, hk⟩
  have hne : k ≠ kNext := by
    intro heq
    have hv := congrArg Fin.val heq
    simp [kNext] at hv
  have hneq : kNext ≠ k := Ne.symm hne
  rw [Finset.sum_eq_add k kNext hne]
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, blockLowerBidiag_transpose_apply,
      ↓reduceIte, hneq]
    have hkeq : k.1 + 1 = kNext.1 := rfl
    simp only [hkeq, ↓reduceIte]
  · rintro l _ ⟨hl1, hl2⟩
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hlt : k.1 + 1 ≠ l.1 := by
      intro heq
      apply hl2
      ext
      exact heq.symm
    rw [blockLowerBidiag_transpose_apply]
    simp [hl1, hlt]
  · simp
  · simp

/-- Terminal block row `Fin.last n` of `(blockLowerBidiag B A)ᵀ *ᵥ lam`:
`(B (Fin.last n))ᵀ *ᵥ lam_{last}`. -/
theorem blockLowerBidiag_transpose_mulVec_last {n : ℕ} [NonUnitalNonAssocSemiring R]
    [Fintype SIdx] (B A : Fin (n + 1) → Matrix SIdx SIdx R) (lam : Fin (n + 1) × SIdx → R) :
    (fun i ↦ ((blockLowerBidiag B A)ᵀ *ᵥ lam) (Fin.last n, i)) =
      (B (Fin.last n))ᵀ *ᵥ fun j ↦ lam (Fin.last n, j) :=
  blockLowerBidiag_transpose_mulVec_terminal B A lam (by simp)

/-- Non-terminal block row `k.castSucc` of `(blockLowerBidiag B A)ᵀ *ᵥ lam`:
`(B k.castSucc)ᵀ *ᵥ lam_{k.castSucc} + (A k.succ)ᵀ *ᵥ lam_{k.succ}`. -/
theorem blockLowerBidiag_transpose_mulVec_castSucc {n : ℕ} [NonUnitalNonAssocSemiring R]
    [Fintype SIdx] (B A : Fin (n + 1) → Matrix SIdx SIdx R) (lam : Fin (n + 1) × SIdx → R)
    (k : Fin n) :
    (fun i ↦ ((blockLowerBidiag B A)ᵀ *ᵥ lam) (k.castSucc, i)) =
      (B k.castSucc)ᵀ *ᵥ (fun j ↦ lam (k.castSucc, j)) +
        (A k.succ)ᵀ *ᵥ (fun j ↦ lam (k.succ, j)) := by
  have hk : k.castSucc.1 + 1 < n + 1 := by
    rw [Fin.val_castSucc]
    exact Nat.succ_lt_succ k.isLt
  have hstep := blockLowerBidiag_transpose_mulVec_step B A lam hk
  have hnext : (⟨k.castSucc.1 + 1, hk⟩ : Fin (n + 1)) = k.succ := by
    ext
    simp [Fin.val_castSucc]
  rw [hnext] at hstep
  exact hstep

/-- Determinant of a block lower-bidiagonal matrix equals the product of the determinants of its
diagonal blocks `B k`. -/
theorem det_blockLowerBidiag [CommRing R] [Fintype SIdx] [DecidableEq SIdx]
    (B A : Fin N → Matrix SIdx SIdx R) :
    (blockLowerBidiag B A).det = ∏ k : Fin N, (B k).det := by
  have hbt : (blockLowerBidiag B A)ᵀ.BlockTriangular Prod.fst := by
    intro p q hpq
    rw [blockLowerBidiag_transpose_apply]
    have hne : q.1 ≠ p.1 := ne_of_lt hpq
    have hlt : p.1.1 + 1 ≠ q.1.1 := by
      have hpq' : q.1.1 < p.1.1 := hpq
      omega
    simp [hne, hlt]
  rw [← Matrix.det_transpose, hbt.det_fintype]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let e : SIdx ≃ { p : Fin N × SIdx // p.1 = k } :=
    { toFun := fun i ↦ ⟨(k, i), rfl⟩
      invFun := fun p ↦ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨k', i⟩, hk'⟩ ↦ by cases hk'; rfl }
  have hsub : Matrix.reindex e.symm e.symm
      ((blockLowerBidiag B A)ᵀ.toSquareBlock Prod.fst k) = (B k)ᵀ := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.toSquareBlock_def]
    simp [e]
  rw [← Matrix.det_transpose (B k), ← hsub, Matrix.det_reindex_self]

/-- Forward-substitution invertibility criterion: a block lower-bidiagonal matrix over a
commutative ring is invertible if and only if every diagonal block `B k` is invertible. -/
theorem isUnit_blockLowerBidiag_iff [CommRing R] [Fintype SIdx] [DecidableEq SIdx]
    (B A : Fin N → Matrix SIdx SIdx R) :
    IsUnit (blockLowerBidiag B A) ↔ ∀ k : Fin N, IsUnit (B k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_blockLowerBidiag, IsUnit.prod_univ_iff]
  refine ⟨fun h k ↦ (Matrix.isUnit_iff_isUnit_det _).mpr (h k),
    fun h k ↦ (Matrix.isUnit_iff_isUnit_det _).mp (h k)⟩

end BlockLowerBidiag

/-! ### 2. Backward Adjoint Recursion -/

section BackwardAdjointSweep

variable {N : ℕ} {SIdx : Type*}

/-- Backward adjoint recursion predicate for `(B A : Fin N → Matrix SIdx SIdx ℝ)` with right-hand
side `r` and multiplier `lam`:
at the terminal time level `k.1 + 1 = N`, `(B k)ᵀ *ᵥ lam k = r k`;
at every earlier level `k.1 + 1 < N`, `(B k)ᵀ *ᵥ lam k + (A ⟨k.1 + 1, hk⟩)ᵀ *ᵥ lam ⟨k.1 + 1, hk⟩ =
r k`. -/
def IsBackwardAdjointSweep [Fintype SIdx]
    (B A : Fin N → Matrix SIdx SIdx ℝ) (r lam : Fin N → SIdx → ℝ) : Prop :=
  (∀ k : Fin N, (hk : k.1 + 1 = N) → (B k)ᵀ *ᵥ lam k = r k) ∧
    (∀ k : Fin N, (hk : k.1 + 1 < N) →
      (B k)ᵀ *ᵥ lam k + (A ⟨k.1 + 1, hk⟩)ᵀ *ᵥ lam ⟨k.1 + 1, hk⟩ = r k)

@[simp, grind =] lemma isBackwardAdjointSweep_iff [Fintype SIdx]
    (B A : Fin N → Matrix SIdx SIdx ℝ) (r lam : Fin N → SIdx → ℝ) :
    IsBackwardAdjointSweep B A r lam ↔
      (∀ k : Fin N, (hk : k.1 + 1 = N) → (B k)ᵀ *ᵥ lam k = r k) ∧
        (∀ k : Fin N, (hk : k.1 + 1 < N) →
          (B k)ᵀ *ᵥ lam k + (A ⟨k.1 + 1, hk⟩)ᵀ *ᵥ lam ⟨k.1 + 1, hk⟩ = r k) :=
  Iff.rfl

/-- Blockwise equivalence between the transposed block lower-bidiagonal linear system
`(blockLowerBidiag B A)ᵀ *ᵥ Function.uncurry lam = Function.uncurry r` and the backward adjoint
recursion `IsBackwardAdjointSweep B A r lam`. -/
theorem transpose_blockLowerBidiag_mulVec_eq_iff_isBackwardAdjointSweep [Fintype SIdx]
    (B A : Fin N → Matrix SIdx SIdx ℝ) (r lam : Fin N → SIdx → ℝ) :
    (blockLowerBidiag B A)ᵀ *ᵥ Function.uncurry lam = Function.uncurry r ↔
      IsBackwardAdjointSweep B A r lam := by
  rw [isBackwardAdjointSweep_iff]
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hrow := congrArg (fun v i ↦ v (k, i)) h
      have hmul := blockLowerBidiag_transpose_mulVec_terminal B A (Function.uncurry lam) hk
      exact hmul.symm.trans hrow
    · have hrow := congrArg (fun v i ↦ v (k, i)) h
      have hmul := blockLowerBidiag_transpose_mulVec_step B A (Function.uncurry lam) hk
      exact hmul.symm.trans hrow
  · intro ⟨hterm, hstep⟩
    ext ⟨k, i⟩
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt k.isLt) with hk | hk
    · have hmul := congrFun (blockLowerBidiag_transpose_mulVec_step B A (Function.uncurry lam) hk) i
      have hrow := congrFun (hstep k hk) i
      exact hmul.trans hrow
    · have hmul :=
        congrFun (blockLowerBidiag_transpose_mulVec_terminal B A (Function.uncurry lam) hk) i
      have hrow := congrFun (hterm k hk) i
      exact hmul.trans hrow

/-- Explicit backward adjoint sweep solver computing `lam k` from `k.1 = N - 1` down to `0` by
recursion on `d = N - 1 - k.1`. -/
noncomputable def backwardAdjointSweep [Fintype SIdx] [DecidableEq SIdx]
    (B A : Fin N → Matrix SIdx SIdx ℝ) (r : Fin N → SIdx → ℝ) (k : Fin N) : SIdx → ℝ :=
  let step : ℕ → Fin N → SIdx → ℝ := Nat.rec
    (fun m ↦ ((B m)ᵀ)⁻¹ *ᵥ r m)
    (fun _ prev m ↦
      if hm : m.1 + 1 < N then
        ((B m)ᵀ)⁻¹ *ᵥ (r m - (A ⟨m.1 + 1, hm⟩)ᵀ *ᵥ prev ⟨m.1 + 1, hm⟩)
      else
        ((B m)ᵀ)⁻¹ *ᵥ r m)
  step (N - 1 - k.1) k

lemma backwardAdjointSweep_def [Fintype SIdx] [DecidableEq SIdx]
    (B A : Fin N → Matrix SIdx SIdx ℝ) (r : Fin N → SIdx → ℝ) (k : Fin N) :
    backwardAdjointSweep B A r k =
      (Nat.rec
        (fun m ↦ ((B m)ᵀ)⁻¹ *ᵥ r m)
        (fun _ prev m ↦
          if hm : m.1 + 1 < N then
            ((B m)ᵀ)⁻¹ *ᵥ (r m - (A ⟨m.1 + 1, hm⟩)ᵀ *ᵥ prev ⟨m.1 + 1, hm⟩)
          else
            ((B m)ᵀ)⁻¹ *ᵥ r m) : ℕ → Fin N → SIdx → ℝ) (N - 1 - k.1) k := rfl

/-- Terminal step of `backwardAdjointSweep` when `k.1 + 1 = N`. -/
theorem backwardAdjointSweep_terminal [Fintype SIdx] [DecidableEq SIdx]
    (B A : Fin N → Matrix SIdx SIdx ℝ) (r : Fin N → SIdx → ℝ)
    {k : Fin N} (hk : k.1 + 1 = N) :
    backwardAdjointSweep B A r k = ((B k)ᵀ)⁻¹ *ᵥ r k := by
  have hd : N - 1 - k.1 = 0 := by omega
  rw [backwardAdjointSweep_def, hd]
  rfl

/-- Backward recursion step of `backwardAdjointSweep` when `k.1 + 1 < N`. -/
theorem backwardAdjointSweep_step [Fintype SIdx] [DecidableEq SIdx]
    (B A : Fin N → Matrix SIdx SIdx ℝ) (r : Fin N → SIdx → ℝ)
    {k : Fin N} (hk : k.1 + 1 < N) :
    backwardAdjointSweep B A r k =
      ((B k)ᵀ)⁻¹ *ᵥ (r k - (A ⟨k.1 + 1, hk⟩)ᵀ *ᵥ backwardAdjointSweep B A r ⟨k.1 + 1, hk⟩) := by
  have hd : N - 1 - k.1 = (N - 1 - (k.1 + 1)) + 1 := by omega
  rw [backwardAdjointSweep_def, hd]
  dsimp only
  simp only [hk, ↓reduceDIte]
  rfl

private lemma transpose_mulVec_nonsing_inv [Fintype SIdx] [DecidableEq SIdx]
    {M : Matrix SIdx SIdx ℝ} (hM : IsUnit M) (v : SIdx → ℝ) :
    Mᵀ *ᵥ ((Mᵀ)⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma nonsing_inv_mulVec_transpose [Fintype SIdx] [DecidableEq SIdx]
    {M : Matrix SIdx SIdx ℝ} (hM : IsUnit M) (v : SIdx → ℝ) :
    (Mᵀ)⁻¹ *ᵥ (Mᵀ *ᵥ v) = v := by
  have hdet : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- When all diagonal blocks `B k` are invertible, `backwardAdjointSweep B A r` satisfies
`IsBackwardAdjointSweep B A r`. -/
theorem isBackwardAdjointSweep_backwardAdjointSweep [Fintype SIdx] [DecidableEq SIdx]
    {B A : Fin N → Matrix SIdx SIdx ℝ} (hB : ∀ k : Fin N, IsUnit (B k))
    (r : Fin N → SIdx → ℝ) :
    IsBackwardAdjointSweep B A r (backwardAdjointSweep B A r) := by
  rw [isBackwardAdjointSweep_iff]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [backwardAdjointSweep_terminal B A r hk, transpose_mulVec_nonsing_inv (hB k)]
  · rw [backwardAdjointSweep_step B A r hk, transpose_mulVec_nonsing_inv (hB k), sub_add_cancel]

/-- Unique characterization of solutions to `IsBackwardAdjointSweep` when every diagonal block
`B k` is invertible. -/
theorem eq_backwardAdjointSweep_iff_isBackwardAdjointSweep [Fintype SIdx] [DecidableEq SIdx]
    {B A : Fin N → Matrix SIdx SIdx ℝ} (hB : ∀ k : Fin N, IsUnit (B k))
    (r lam : Fin N → SIdx → ℝ) :
    lam = backwardAdjointSweep B A r ↔ IsBackwardAdjointSweep B A r lam := by
  refine ⟨fun h ↦ h ▸ isBackwardAdjointSweep_backwardAdjointSweep hB r, fun h ↦ ?_⟩
  rw [isBackwardAdjointSweep_iff] at h
  suffices hdist : ∀ d : ℕ, ∀ k : Fin N, N - 1 - k.1 = d →
      lam k = backwardAdjointSweep B A r k by
    ext k i
    exact congrFun (hdist (N - 1 - k.1) k rfl) i
  intro d
  induction d with
  | zero =>
    intro k hd
    have hk : k.1 + 1 = N := by
      have hlt := k.isLt
      omega
    have hterm := h.1 k hk
    rw [backwardAdjointSweep_terminal B A r hk, ← hterm,
      nonsing_inv_mulVec_transpose (hB k)]
  | succ d ih =>
    intro k hd
    have hk : k.1 + 1 < N := by
      have hlt := k.isLt
      omega
    let kNext : Fin N := ⟨k.1 + 1, hk⟩
    have hdNext : N - 1 - kNext.1 = d := by
      change N - 1 - (k.1 + 1) = d
      omega
    have hnext := ih kNext hdNext
    have hstep := h.2 k hk
    have hsub : (B k)ᵀ *ᵥ lam k = r k - (A kNext)ᵀ *ᵥ backwardAdjointSweep B A r kNext := by
      rw [← hnext]
      exact eq_sub_of_add_eq hstep
    rw [backwardAdjointSweep_step B A r hk, ← hsub, nonsing_inv_mulVec_transpose (hB k)]

/-- Unique solvability of the backward adjoint sweep when every diagonal block `B k` is
invertible. -/
theorem existsUnique_isBackwardAdjointSweep [Fintype SIdx] [DecidableEq SIdx]
    {B A : Fin N → Matrix SIdx SIdx ℝ} (hB : ∀ k : Fin N, IsUnit (B k))
    (r : Fin N → SIdx → ℝ) :
    ∃! lam : Fin N → SIdx → ℝ, IsBackwardAdjointSweep B A r lam :=
  ⟨backwardAdjointSweep B A r, isBackwardAdjointSweep_backwardAdjointSweep hB r,
    fun _ hlam ↦ (eq_backwardAdjointSweep_iff_isBackwardAdjointSweep hB r _).mpr hlam⟩

end BackwardAdjointSweep

/-! ### 3. Time-Marching Residuals and Backward Adjoint Equivalence -/

section TimeMarching

variable {N : ℕ} {SIdx UIdx : Type*}

/-- State entering block `k` as the previous-time state: prescribed initial data `x₀` when
`k.1 = 0`, and the unknown state slice `x_{k-1}` when `k.1 > 0`. -/
def timeMarchPrevState (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (k : Fin N) : SIdx → ℝ :=
  if k.1 = 0 then x₀
  else fun j ↦ x (⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩, j)

lemma timeMarchPrevState_def (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (k : Fin N) :
    timeMarchPrevState x₀ x k =
      if k.1 = 0 then x₀
      else fun j ↦ x (⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩, j) := rfl

@[simp] lemma timeMarchPrevState_zero {n : ℕ} (x₀ : SIdx → ℝ) (x : Fin (n + 1) × SIdx → ℝ) :
    timeMarchPrevState x₀ x 0 = x₀ := rfl

@[simp] lemma timeMarchPrevState_succ {n : ℕ} (x₀ : SIdx → ℝ) (x : Fin (n + 1) × SIdx → ℝ)
    (k : Fin n) :
    timeMarchPrevState x₀ x k.succ = fun j ↦ x (k.castSucc, j) := by
  ext j
  have hne : k.succ.1 ≠ 0 := by simp
  rw [timeMarchPrevState_def]
  simp only [hne, ↓reduceIte]
  exact congrArg (fun m ↦ x (m, j)) (Fin.ext (by simp [Fin.val_castSucc]))

/-- Stacked residual of a time-marching scheme `F_k(x_{k+1}, x_k, p) = 0` (`k = 0, ..., N - 1`)
with prescribed initial state `x₀` entering only block `0`. -/
def timeMarchResidual
    (Fstep : Fin N → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (p : UIdx → ℝ) : Fin N × SIdx → ℝ :=
  fun q ↦ Fstep q.1 (fun j ↦ x (q.1, j)) (timeMarchPrevState x₀ x q.1) p q.2

lemma timeMarchResidual_def
    (Fstep : Fin N → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (p : UIdx → ℝ) :
    timeMarchResidual Fstep x₀ x p =
      fun q ↦ Fstep q.1 (fun j ↦ x (q.1, j)) (timeMarchPrevState x₀ x q.1) p q.2 := rfl

@[simp, grind =] lemma timeMarchResidual_apply
    (Fstep : Fin N → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (p : UIdx → ℝ) (k : Fin N) (i : SIdx) :
    timeMarchResidual Fstep x₀ x p (k, i) =
      Fstep k (fun j ↦ x (k, j)) (timeMarchPrevState x₀ x k) p i := rfl

lemma timeMarchResidual_apply_zero {n : ℕ}
    (Fstep : Fin (n + 1) → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin (n + 1) × SIdx → ℝ) (p : UIdx → ℝ) (i : SIdx) :
    timeMarchResidual Fstep x₀ x p (0, i) = Fstep 0 (fun j ↦ x (0, j)) x₀ p i := rfl

lemma timeMarchResidual_apply_succ {n : ℕ}
    (Fstep : Fin (n + 1) → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin (n + 1) × SIdx → ℝ) (p : UIdx → ℝ) (k : Fin n) (i : SIdx) :
    timeMarchResidual Fstep x₀ x p (k.succ, i) =
      Fstep k.succ (fun j ↦ x (k.succ, j)) (fun j ↦ x (k.castSucc, j)) p i := by
  simp

private def blockSliceCLM (N : ℕ) (SIdx : Type*) (k : Fin N) :
    (Fin N × SIdx → ℝ) →L[ℝ] (SIdx → ℝ) where
  toFun x j := x (k, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (k, j)

private lemma blockSliceCLM_single {SIdx : Type*} [DecidableEq SIdx]
    (k l : Fin N) (j : SIdx) :
    blockSliceCLM N SIdx k (Pi.single (l, j) (1 : ℝ)) =
      if l = k then Pi.single j (1 : ℝ) else 0 := by
  ext m
  by_cases hlk : l = k
  · subst hlk
    simp [blockSliceCLM, Pi.single_apply]
  · simp [blockSliceCLM, Ne.symm hlk, hlk]

private lemma partialJacX_timeMarchResidual_zero_block [Finite SIdx] [DecidableEq SIdx]
    (Fstep : Fin N → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (p : UIdx → ℝ)
    {k : Fin N} (hk : k.1 = 0)
    (hFk : DifferentiableAt ℝ (Function.uncurry fun y z ↦ Fstep k y z p)
      (fun i ↦ x (k, i), timeMarchPrevState x₀ x k))
    (i : SIdx) (l : Fin N) (j : SIdx) :
    partialJacX (timeMarchResidual Fstep x₀) x p (k, i) (l, j) =
      if l = k then
        coordJacobian (fun y ↦ Fstep k y (timeMarchPrevState x₀ x k) p)
          (fun m ↦ x (k, m)) i j
      else 0 := by
  cases nonempty_fintype SIdx
  have hprev : timeMarchPrevState x₀ x k = x₀ := by simp [timeMarchPrevState_def, hk]
  have hcomp_eq : (fun x' ↦ timeMarchResidual Fstep x₀ x' p (k, i)) =
      fun x' ↦ Fstep k (blockSliceCLM N SIdx k x') x₀ p i := by
    ext x'
    simp [timeMarchResidual_apply, timeMarchPrevState_def, hk, blockSliceCLM]
  have hslice_y : DifferentiableAt ℝ (fun y ↦ Fstep k y x₀ p) (blockSliceCLM N SIdx k x) := by
    have hp : DifferentiableAt ℝ (Function.uncurry fun y z ↦ Fstep k y z p)
        (blockSliceCLM N SIdx k x, x₀) := by
      simpa [blockSliceCLM, hprev] using hFk
    exact (HasFDerivAt.comp (g := Function.uncurry fun y z ↦ Fstep k y z p)
      (f := fun y ↦ (y, x₀)) (blockSliceCLM N SIdx k x) hp.hasFDerivAt
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const x₀ _))).differentiableAt
  have hcomp_diff :
      HasFDerivAt (fun x' ↦ Fstep k (blockSliceCLM N SIdx k x') x₀ p)
        ((fderiv ℝ (fun y ↦ Fstep k y x₀ p) (blockSliceCLM N SIdx k x)).comp
          (blockSliceCLM N SIdx k)) x :=
    HasFDerivAt.comp x hslice_y.hasFDerivAt (blockSliceCLM N SIdx k).hasFDerivAt
  have hproj :
      HasFDerivAt (fun x' ↦ Fstep k (blockSliceCLM N SIdx k x') x₀ p i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          ((fderiv ℝ (fun y ↦ Fstep k y x₀ p) (blockSliceCLM N SIdx k x)).comp
            (blockSliceCLM N SIdx k))) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SIdx ↦ ℝ) i).hasFDerivAt.comp x hcomp_diff
  rw [partialJacX_apply, hcomp_eq, hproj.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, blockSliceCLM_single]
  by_cases hlk : l = k
  · simp only [hlk, ↓reduceIte]
    have hc := coordJacobian_apply_eq_fderiv hslice_y i j
    simpa [hprev, blockSliceCLM] using hc.symm
  · simp [hlk]

private lemma partialJacX_timeMarchResidual_pos_block [Finite SIdx] [DecidableEq SIdx]
    (Fstep : Fin N → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (p : UIdx → ℝ)
    {k : Fin N} (hk : k.1 ≠ 0)
    (hFk : DifferentiableAt ℝ (Function.uncurry fun y z ↦ Fstep k y z p)
      (fun i ↦ x (k, i), timeMarchPrevState x₀ x k))
    (i : SIdx) (l : Fin N) (j : SIdx) :
    partialJacX (timeMarchResidual Fstep x₀) x p (k, i) (l, j) =
      if l = k then
        coordJacobian (fun y ↦ Fstep k y (timeMarchPrevState x₀ x k) p)
          (fun m ↦ x (k, m)) i j
      else if l.1 + 1 = k.1 then
        coordJacobian (fun z ↦ Fstep k (fun m ↦ x (k, m)) z p)
          (timeMarchPrevState x₀ x k) i j
      else 0 := by
  cases nonempty_fintype SIdx
  let kPrev : Fin N := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
  have hprev : timeMarchPrevState x₀ x k = blockSliceCLM N SIdx kPrev x := by
    ext m
    simp [timeMarchPrevState_def, hk, blockSliceCLM, kPrev]
  have hcomp_eq : (fun x' ↦ timeMarchResidual Fstep x₀ x' p (k, i)) =
      fun x' ↦ (Function.uncurry fun y z ↦ Fstep k y z p)
        (blockSliceCLM N SIdx k x', blockSliceCLM N SIdx kPrev x') i := by
    ext x'
    simp [timeMarchResidual_apply, timeMarchPrevState_def, hk, blockSliceCLM, kPrev]
  let pairCLM : (Fin N × SIdx → ℝ) →L[ℝ] ((SIdx → ℝ) × (SIdx → ℝ)) :=
    (blockSliceCLM N SIdx k).prod (blockSliceCLM N SIdx kPrev)
  have hFk' : DifferentiableAt ℝ (Function.uncurry fun y z ↦ Fstep k y z p) (pairCLM x) := by
    have hp : (fun m ↦ x (k, m), timeMarchPrevState x₀ x k) = pairCLM x := by
      rw [hprev]
      rfl
    rwa [← hp]
  have hcomp_diff :
      HasFDerivAt (fun x' ↦ (Function.uncurry fun y z ↦ Fstep k y z p) (pairCLM x'))
        ((fderiv ℝ (Function.uncurry fun y z ↦ Fstep k y z p) (pairCLM x)).comp pairCLM) x :=
    HasFDerivAt.comp x hFk'.hasFDerivAt pairCLM.hasFDerivAt
  have hproj :
      HasFDerivAt (fun x' ↦ (Function.uncurry fun y z ↦ Fstep k y z p) (pairCLM x') i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          ((fderiv ℝ (Function.uncurry fun y z ↦ Fstep k y z p) (pairCLM x)).comp pairCLM)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SIdx ↦ ℝ) i).hasFDerivAt.comp x hcomp_diff
  have hFk_pair : DifferentiableAt ℝ (Function.uncurry fun y z ↦ Fstep k y z p)
      (blockSliceCLM N SIdx k x, timeMarchPrevState x₀ x k) := by
    simpa [pairCLM, hprev] using hFk'
  have hslice_y : DifferentiableAt ℝ (fun y ↦ Fstep k y (timeMarchPrevState x₀ x k) p)
      (blockSliceCLM N SIdx k x) :=
    (HasFDerivAt.comp (g := Function.uncurry fun y z ↦ Fstep k y z p)
      (f := fun y ↦ (y, timeMarchPrevState x₀ x k)) (blockSliceCLM N SIdx k x)
      hFk_pair.hasFDerivAt ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))).differentiableAt
  have hslice_z : DifferentiableAt ℝ (fun z ↦ Fstep k (blockSliceCLM N SIdx k x) z p)
      (timeMarchPrevState x₀ x k) :=
    (HasFDerivAt.comp (g := Function.uncurry fun y z ↦ Fstep k y z p)
      (f := fun z ↦ (blockSliceCLM N SIdx k x, z)) (timeMarchPrevState x₀ x k)
      hFk_pair.hasFDerivAt ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).differentiableAt
  have hfy : fderiv ℝ (fun y ↦ Fstep k y (timeMarchPrevState x₀ x k) p) (blockSliceCLM N SIdx k x) =
      (fderiv ℝ (Function.uncurry fun y z ↦ Fstep k y z p) (pairCLM x)).comp
        (ContinuousLinearMap.inl ℝ (SIdx → ℝ) (SIdx → ℝ)) := by
    have hp : (blockSliceCLM N SIdx k x, timeMarchPrevState x₀ x k) = pairCLM x := by
      rw [hprev]
      rfl
    have hd := HasFDerivAt.comp (g := Function.uncurry fun y z ↦ Fstep k y z p)
      (f := fun y ↦ (y, timeMarchPrevState x₀ x k)) (blockSliceCLM N SIdx k x)
      hFk_pair.hasFDerivAt ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
    exact hd.fderiv.trans (by rw [hp]; rfl)
  have hfz : fderiv ℝ (fun z ↦ Fstep k (blockSliceCLM N SIdx k x) z p)
      (timeMarchPrevState x₀ x k) =
      (fderiv ℝ (Function.uncurry fun y z ↦ Fstep k y z p) (pairCLM x)).comp
        (ContinuousLinearMap.inr ℝ (SIdx → ℝ) (SIdx → ℝ)) := by
    have hp : (blockSliceCLM N SIdx k x, timeMarchPrevState x₀ x k) = pairCLM x := by
      rw [hprev]
      rfl
    have hd := HasFDerivAt.comp (g := Function.uncurry fun y z ↦ Fstep k y z p)
      (f := fun z ↦ (blockSliceCLM N SIdx k x, z)) (timeMarchPrevState x₀ x k)
      hFk_pair.hasFDerivAt ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    exact hd.fderiv.trans (by rw [hp]; rfl)
  rw [partialJacX_apply, hcomp_eq]
  change fderiv ℝ (fun x' ↦ (Function.uncurry fun y z ↦ Fstep k y z p) (pairCLM x') i) x
    (Pi.single (l, j) 1) = _
  rw [hproj.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, pairCLM,
    ContinuousLinearMap.prod_apply, blockSliceCLM_single]
  by_cases hlk : l = k
  · subst l
    have hkprev : k ≠ kPrev := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [kPrev] at hv
      omega
    simp only [↓reduceIte, hkprev]
    have hc := coordJacobian_apply_eq_fderiv hslice_y i j
    rw [hfy] at hc
    simpa [pairCLM, hprev, blockSliceCLM] using hc.symm
  · have hlprev_iff : l = kPrev ↔ l.1 + 1 = k.1 := by
      rw [Fin.ext_iff]
      dsimp [kPrev]
      omega
    by_cases hsub : l.1 + 1 = k.1
    · have hlprev : l = kPrev := hlprev_iff.mpr hsub
      subst l
      simp only [hlk, ↓reduceIte, hsub]
      have hc := coordJacobian_apply_eq_fderiv hslice_z i j
      rw [hfz] at hc
      simpa [pairCLM, hprev, blockSliceCLM] using hc.symm
    · have hlprev : l ≠ kPrev := fun h ↦ hsub (hlprev_iff.mp h)
      simp only [hlk, ↓reduceIte, hlprev, hsub]
      change (fderiv ℝ (Function.uncurry fun y z ↦ Fstep k y z p) (pairCLM x)) 0 i = 0
      simp

/-- State Jacobian of the assembled time-marching residual `timeMarchResidual Fstep x₀`: it is
the block lower-bidiagonal matrix `blockLowerBidiag B A` with diagonal blocks
`B k = ∂_{x_{next}} Fstep_k` and subdiagonal blocks `A k = ∂_{x_{curr}} Fstep_k`. Because `x₀` is
prescribed data rather than an unknown, `x₀` contributes no block column. -/
theorem partialJacX_timeMarchResidual [Finite SIdx] [DecidableEq SIdx]
    (Fstep : Fin N → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (p : UIdx → ℝ)
    (hF : ∀ k : Fin N, DifferentiableAt ℝ (Function.uncurry fun y z ↦ Fstep k y z p)
      (fun i ↦ x (k, i), timeMarchPrevState x₀ x k)) :
    partialJacX (timeMarchResidual Fstep x₀) x p =
      blockLowerBidiag
        (fun k ↦ coordJacobian (fun y ↦ Fstep k y (timeMarchPrevState x₀ x k) p)
          (fun i ↦ x (k, i)))
        (fun k ↦ coordJacobian (fun z ↦ Fstep k (fun i ↦ x (k, i)) z p)
          (timeMarchPrevState x₀ x k)) := by
  ext ⟨k, i⟩ ⟨l, j⟩
  rw [blockLowerBidiag_apply]
  by_cases hk : k.1 = 0
  · rw [partialJacX_timeMarchResidual_zero_block Fstep x₀ x p hk (hF k) i l j]
    by_cases hlk : l = k
    · simp [hlk]
    · have hsub : l.1 + 1 ≠ k.1 := by omega
      simp [hlk, hsub]
  · exact partialJacX_timeMarchResidual_pos_block Fstep x₀ x p hk (hF k) i l j

/-- Equivalence between the full first-order adjoint equation
`IsFirstOrderAdjoint J (timeMarchResidual Fstep x₀) x p lam` and the block backward adjoint sweep
`IsBackwardAdjointSweep B A (-∂_x J) lam`. -/
theorem isFirstOrderAdjoint_timeMarchResidual_iff_backwardSweep [Fintype SIdx] [DecidableEq SIdx]
    (J : (Fin N × SIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (Fstep : Fin N → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (p : UIdx → ℝ) (lam : Fin N × SIdx → ℝ)
    (hF : ∀ k : Fin N, DifferentiableAt ℝ (Function.uncurry fun y z ↦ Fstep k y z p)
      (fun i ↦ x (k, i), timeMarchPrevState x₀ x k)) :
    IsFirstOrderAdjoint J (timeMarchResidual Fstep x₀) x p lam ↔
      IsBackwardAdjointSweep
        (fun k ↦ coordJacobian (fun y ↦ Fstep k y (timeMarchPrevState x₀ x k) p)
          (fun i ↦ x (k, i)))
        (fun k ↦ coordJacobian (fun z ↦ Fstep k (fun i ↦ x (k, i)) z p)
          (timeMarchPrevState x₀ x k))
        (fun k i ↦ -partialGradX J x p (k, i))
        (fun k i ↦ lam (k, i)) := by
  rw [isFirstOrderAdjoint_iff, partialJacX_timeMarchResidual Fstep x₀ x p hF]
  have hlam : Function.uncurry (fun k i ↦ lam (k, i)) = lam := by ext ⟨k, i⟩; rfl
  have hr : Function.uncurry (fun k i ↦ -partialGradX J x p (k, i)) = -partialGradX J x p := by
    ext ⟨k, i⟩; rfl
  rw [← hlam, ← hr]
  exact transpose_blockLowerBidiag_mulVec_eq_iff_isBackwardAdjointSweep
    (fun k ↦ coordJacobian (fun y ↦ Fstep k y (timeMarchPrevState x₀ x k) p)
      (fun i ↦ x (k, i)))
    (fun k ↦ coordJacobian (fun z ↦ Fstep k (fun i ↦ x (k, i)) z p)
      (timeMarchPrevState x₀ x k))
    (fun k i ↦ -partialGradX J x p (k, i))
    (fun k i ↦ lam (k, i))

/-- Exact agreement between `AdjointSensitivity.firstOrderAdjoint` for the assembled
time-marching residual and the backward recursion `backwardAdjointSweep` when every step Jacobian
`∂_{x_{next}} Fstep_k` is invertible. -/
theorem firstOrderAdjoint_timeMarchResidual_eq_backwardSweep [Fintype SIdx] [DecidableEq SIdx]
    (J : (Fin N × SIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (Fstep : Fin N → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (p : UIdx → ℝ)
    (hF : ∀ k : Fin N, DifferentiableAt ℝ (Function.uncurry fun y z ↦ Fstep k y z p)
      (fun i ↦ x (k, i), timeMarchPrevState x₀ x k))
    (hB : ∀ k : Fin N, IsUnit
      (coordJacobian (fun y ↦ Fstep k y (timeMarchPrevState x₀ x k) p)
        (fun i ↦ x (k, i)))) :
    firstOrderAdjoint J (timeMarchResidual Fstep x₀) x p =
      Function.uncurry
        (backwardAdjointSweep
          (fun k ↦ coordJacobian (fun y ↦ Fstep k y (timeMarchPrevState x₀ x k) p)
            (fun i ↦ x (k, i)))
          (fun k ↦ coordJacobian (fun z ↦ Fstep k (fun i ↦ x (k, i)) z p)
            (timeMarchPrevState x₀ x k))
          (fun k i ↦ -partialGradX J x p (k, i))) := by
  have hJ : IsUnit (partialJacX (timeMarchResidual Fstep x₀) x p) := by
    rw [partialJacX_timeMarchResidual Fstep x₀ x p hF, isUnit_blockLowerBidiag_iff]
    exact hB
  have h1 := isFirstOrderAdjoint_firstOrderAdjoint (c := J) (g := timeMarchResidual Fstep x₀)
    (x := x) (u := p) hJ
  rw [isFirstOrderAdjoint_timeMarchResidual_iff_backwardSweep J Fstep x₀ x p _ hF] at h1
  have h2 := (eq_backwardAdjointSweep_iff_isBackwardAdjointSweep hB
    (fun k i ↦ -partialGradX J x p (k, i)) _).mpr h1
  ext ⟨k, i⟩
  exact congrFun (congrFun h2 k) i

/-- State partial gradient of a separable objective `J(x, p) = J_state(x) + J_reg(p)` equals
`coordGrad J_state x`, independent of the regularization term `J_reg`. -/
theorem partialGradX_add_reg {XIdx : Type*} [Finite XIdx] [DecidableEq XIdx]
    (J_state : (XIdx → ℝ) → ℝ) (J_reg : (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (p : UIdx → ℝ) :
    partialGradX (fun x' p' ↦ J_state x' + J_reg p') x p = coordGrad J_state x := by
  cases nonempty_fintype XIdx
  ext i
  rw [partialGradX_apply, coordGrad_apply, fderiv_add_const]

/-- Parameter partial gradient of a separable objective `J(x, p) = J_state(x) + J_reg(p)` equals
`coordGrad J_reg p`, independent of `J_state`. -/
theorem partialGradU_add_reg {XIdx : Type*} [Finite UIdx] [DecidableEq UIdx]
    (J_state : (XIdx → ℝ) → ℝ) (J_reg : (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (p : UIdx → ℝ) :
    partialGradU (fun x' p' ↦ J_state x' + J_reg p') x p = coordGrad J_reg p := by
  cases nonempty_fintype UIdx
  ext j
  rw [partialGradU_apply, coordGrad_apply, fderiv_const_add]

/-- Independence of the terminal adjoint right-hand side `r_{last}` from any state-independent
regularization `J_reg p`: for `J(x, p) = J_state(x) + J_reg(p)`, the terminal right-hand side
at `Fin.last n` equals `-coordGrad J_state x (Fin.last n, i)`. -/
theorem terminal_rhs_add_reg {n : ℕ} [Finite SIdx] [DecidableEq SIdx]
    (J_state : (Fin (n + 1) × SIdx → ℝ) → ℝ) (J_reg : (UIdx → ℝ) → ℝ)
    (x : Fin (n + 1) × SIdx → ℝ) (p : UIdx → ℝ) (i : SIdx) :
    -partialGradX (fun x' p' ↦ J_state x' + J_reg p') x p (Fin.last n, i) =
      -coordGrad J_state x (Fin.last n, i) := by
  rw [partialGradX_add_reg]

lemma partialJacU_timeMarchResidual_apply [DecidableEq UIdx]
    (Fstep : Fin N → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (p : UIdx → ℝ)
    (k : Fin N) (i : SIdx) (j : UIdx) :
    partialJacU (timeMarchResidual Fstep x₀) x p (k, i) j =
      coordJacobian (fun p' ↦ Fstep k (fun m ↦ x (k, m)) (timeMarchPrevState x₀ x k) p')
        p i j := rfl

/-- Decomposition of `(∂_p F)ᵀ *ᵥ lam` into the sum of step parameter-Jacobian transpose
actions `∑ k, (∂_p Fstep_k)ᵀ *ᵥ lam_k`. -/
theorem transpose_partialJacU_timeMarchResidual_mulVec [Fintype SIdx] [DecidableEq UIdx]
    (Fstep : Fin N → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (x : Fin N × SIdx → ℝ) (p : UIdx → ℝ) (lam : Fin N → SIdx → ℝ) :
    (partialJacU (timeMarchResidual Fstep x₀) x p)ᵀ *ᵥ Function.uncurry lam =
      ∑ k : Fin N,
        (coordJacobian (fun p' ↦ Fstep k (fun m ↦ x (k, m)) (timeMarchPrevState x₀ x k) p') p)ᵀ *ᵥ
          lam k := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- **Reduced Gradient Assembly for Time-Marching Systems**: along any differentiable implicit
state trajectory `xMap` solving `timeMarchResidual Fstep x₀ (xMap p') p' = 0` near `p`, if
`lam` solves the backward adjoint sweep `IsBackwardAdjointSweep B A (-∂_x J) lam`, then
`∇_p (J (xMap p) p) = ∂_p J + ∑ k : Fin N, (∂_p Fstep_k)ᵀ *ᵥ lam_k`. -/
theorem coordGrad_reduced_timeMarchResidual [Fintype SIdx] [Finite UIdx]
    [DecidableEq SIdx] [DecidableEq UIdx]
    (J : (Fin N × SIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (Fstep : Fin N → (SIdx → ℝ) → (SIdx → ℝ) → (UIdx → ℝ) → (SIdx → ℝ))
    (x₀ : SIdx → ℝ) (xMap : (UIdx → ℝ) → (Fin N × SIdx → ℝ)) (p : UIdx → ℝ)
    (lam : Fin N → SIdx → ℝ)
    (hres : ∀ᶠ p' in 𝓝 p, timeMarchResidual Fstep x₀ (xMap p') p' = 0)
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (xMap p, p))
    (hF : ∀ k : Fin N,
      DifferentiableAt ℝ
        (fun q : (SIdx → ℝ) × (SIdx → ℝ) × (UIdx → ℝ) ↦ Fstep k q.1 q.2.1 q.2.2)
        (fun i ↦ xMap p (k, i), timeMarchPrevState x₀ (xMap p) k, p))
    (hx : DifferentiableAt ℝ xMap p)
    (hsweep : IsBackwardAdjointSweep
      (fun k ↦ coordJacobian (fun y ↦ Fstep k y (timeMarchPrevState x₀ (xMap p) k) p)
        (fun i ↦ xMap p (k, i)))
      (fun k ↦ coordJacobian (fun z ↦ Fstep k (fun i ↦ xMap p (k, i)) z p)
        (timeMarchPrevState x₀ (xMap p) k))
      (fun k i ↦ -partialGradX J (xMap p) p (k, i))
      lam) :
    coordGrad (fun p' ↦ J (xMap p') p') p =
      partialGradU J (xMap p) p +
        ∑ k : Fin N,
          (coordJacobian
            (fun p' ↦ Fstep k (fun m ↦ xMap p (k, m)) (timeMarchPrevState x₀ (xMap p) k) p')
            p)ᵀ *ᵥ lam k := by
  cases nonempty_fintype UIdx
  have hFx : ∀ k : Fin N, DifferentiableAt ℝ (Function.uncurry fun y z ↦ Fstep k y z p)
      (fun i ↦ xMap p (k, i), timeMarchPrevState x₀ (xMap p) k) := by
    intro k
    have hproj :
        DifferentiableAt ℝ (fun yz : (SIdx → ℝ) × (SIdx → ℝ) ↦ (yz.1, yz.2, p))
          (fun i ↦ xMap p (k, i), timeMarchPrevState x₀ (xMap p) k) :=
      differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const p))
    exact (hF k).comp (fun i ↦ xMap p (k, i), timeMarchPrevState x₀ (xMap p) k) hproj
  have hF_joint :
      DifferentiableAt ℝ (Function.uncurry (timeMarchResidual Fstep x₀)) (xMap p, p) := by
    rw [differentiableAt_pi]
    rintro ⟨k, i⟩
    by_cases hk : k.1 = 0
    · have hprev : timeMarchPrevState x₀ (xMap p) k = x₀ := by
        simp [timeMarchPrevState_def, hk]
      have harg : DifferentiableAt ℝ
          (fun xp : (Fin N × SIdx → ℝ) × (UIdx → ℝ) ↦
            (blockSliceCLM N SIdx k xp.1, x₀, xp.2)) (xMap p, p) :=
        (DifferentiableAt.fun_comp' (xMap p, p) (blockSliceCLM N SIdx k).differentiableAt
          differentiableAt_fst).prodMk ((differentiableAt_const x₀).prodMk differentiableAt_snd)
      have hc : DifferentiableAt ℝ
          (fun xp : (Fin N × SIdx → ℝ) × (UIdx → ℝ) ↦
            Fstep k (blockSliceCLM N SIdx k xp.1) x₀ xp.2 i) (xMap p, p) := by
        have hFk' : DifferentiableAt ℝ
            (fun q : (SIdx → ℝ) × (SIdx → ℝ) × (UIdx → ℝ) ↦ Fstep k q.1 q.2.1 q.2.2)
            (blockSliceCLM N SIdx k (xMap p), x₀, p) := by
          simpa [blockSliceCLM, hprev] using hF k
        exact DifferentiableAt.fun_comp' (xMap p, p)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SIdx ↦ ℝ) i).differentiableAt
          (DifferentiableAt.fun_comp' (xMap p, p) hFk' harg)
      refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun xp ↦ ?_)
      simp [Function.uncurry, timeMarchResidual_apply, timeMarchPrevState_def, hk, blockSliceCLM]
    · let kPrev : Fin N := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.isLt⟩
      have hprev : timeMarchPrevState x₀ (xMap p) k = blockSliceCLM N SIdx kPrev (xMap p) := by
        ext m
        simp [timeMarchPrevState_def, hk, blockSliceCLM, kPrev]
      have harg : DifferentiableAt ℝ
          (fun xp : (Fin N × SIdx → ℝ) × (UIdx → ℝ) ↦
            (blockSliceCLM N SIdx k xp.1, blockSliceCLM N SIdx kPrev xp.1, xp.2))
          (xMap p, p) :=
        (DifferentiableAt.fun_comp' (xMap p, p) (blockSliceCLM N SIdx k).differentiableAt
          differentiableAt_fst).prodMk
          ((DifferentiableAt.fun_comp' (xMap p, p) (blockSliceCLM N SIdx kPrev).differentiableAt
            differentiableAt_fst).prodMk differentiableAt_snd)
      have hc : DifferentiableAt ℝ
          (fun xp : (Fin N × SIdx → ℝ) × (UIdx → ℝ) ↦
            Fstep k (blockSliceCLM N SIdx k xp.1)
              (blockSliceCLM N SIdx kPrev xp.1) xp.2 i) (xMap p, p) := by
        have hFk' : DifferentiableAt ℝ
            (fun q : (SIdx → ℝ) × (SIdx → ℝ) × (UIdx → ℝ) ↦ Fstep k q.1 q.2.1 q.2.2)
            (blockSliceCLM N SIdx k (xMap p), blockSliceCLM N SIdx kPrev (xMap p), p) := by
          have hp : (fun i ↦ xMap p (k, i), timeMarchPrevState x₀ (xMap p) k, p) =
              (blockSliceCLM N SIdx k (xMap p), blockSliceCLM N SIdx kPrev (xMap p), p) := by
            rw [hprev]
            rfl
          rw [← hp]
          exact hF k
        exact DifferentiableAt.fun_comp' (xMap p, p)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SIdx ↦ ℝ) i).differentiableAt
          (DifferentiableAt.fun_comp' (xMap p, p) hFk' harg)
      refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun xp ↦ ?_)
      simp [Function.uncurry, timeMarchResidual_apply, timeMarchPrevState_def, hk, blockSliceCLM,
        kPrev]
  have hlam : IsFirstOrderAdjoint J (timeMarchResidual Fstep x₀) (xMap p) p
      (Function.uncurry lam) := by
    rw [isFirstOrderAdjoint_timeMarchResidual_iff_backwardSweep J Fstep x₀ (xMap p) p _ hFx]
    exact hsweep
  rw [coordGrad_reduced_of_isFirstOrderAdjoint hres hJ hF_joint hx hlam,
    transpose_partialJacU_timeMarchResidual_mulVec]

end TimeMarching

/-! ### 4. Linear State Equations -/

section LinearStateEquations

variable {XIdx UIdx : Type*}

/-- Linear state residual `F(x, p) = A(p) *ᵥ x + b(p)`. -/
def linearStateResidual [Fintype XIdx]
    (A : (UIdx → ℝ) → Matrix XIdx XIdx ℝ) (b : (UIdx → ℝ) → XIdx → ℝ)
    (x : XIdx → ℝ) (p : UIdx → ℝ) : XIdx → ℝ :=
  A p *ᵥ x + b p

lemma linearStateResidual_def [Fintype XIdx]
    (A : (UIdx → ℝ) → Matrix XIdx XIdx ℝ) (b : (UIdx → ℝ) → XIdx → ℝ)
    (x : XIdx → ℝ) (p : UIdx → ℝ) :
    linearStateResidual A b x p = A p *ᵥ x + b p := rfl

@[simp, grind =] lemma linearStateResidual_apply [Fintype XIdx]
    (A : (UIdx → ℝ) → Matrix XIdx XIdx ℝ) (b : (UIdx → ℝ) → XIdx → ℝ)
    (x : XIdx → ℝ) (p : UIdx → ℝ) (i : XIdx) :
    linearStateResidual A b x p i = (A p *ᵥ x) i + b p i := rfl

/-- State Jacobian of a linear state equation `F(x, p) = A(p) x + b(p)` equals `A(p)`. -/
theorem partialJacX_linearStateResidual [Fintype XIdx] [DecidableEq XIdx]
    (A : (UIdx → ℝ) → Matrix XIdx XIdx ℝ) (b : (UIdx → ℝ) → XIdx → ℝ)
    (x : XIdx → ℝ) (p : UIdx → ℝ) :
    partialJacX (linearStateResidual A b) x p = A p := by
  ext i j
  let L : (XIdx → ℝ) →L[ℝ] ℝ :=
    ∑ k : XIdx, A p i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : XIdx ↦ ℝ) k
  have hL : ∀ x' : XIdx → ℝ, linearStateResidual A b x' p i = L x' + b p i := by
    intro x'
    simp [L, linearStateResidual_apply, Matrix.mulVec, dotProduct]
  have hf : HasFDerivAt (fun x' ↦ linearStateResidual A b x' p i) L x := by
    have heq : (fun x' ↦ linearStateResidual A b x' p i) = fun x' ↦ L x' + b p i := funext hL
    rw [heq]
    exact L.hasFDerivAt.add_const (b p i)
  rw [partialJacX_apply, hf.fderiv]
  simp [L, Pi.single_apply]

/-- First-order adjoint equation for a linear state residual `A(p) x + b(p)` reduces directly to
`(A p)ᵀ *ᵥ lam = -∂_x J`. -/
theorem isFirstOrderAdjoint_linearStateResidual_iff [Fintype XIdx] [DecidableEq XIdx]
    (J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (A : (UIdx → ℝ) → Matrix XIdx XIdx ℝ) (b : (UIdx → ℝ) → XIdx → ℝ)
    (x : XIdx → ℝ) (p : UIdx → ℝ) (lam : XIdx → ℝ) :
    IsFirstOrderAdjoint J (linearStateResidual A b) x p lam ↔
      (A p)ᵀ *ᵥ lam = -partialGradX J x p := by
  rw [isFirstOrderAdjoint_iff, partialJacX_linearStateResidual]

/-- Column `j` of the parameter Jacobian `∂_p F` of a linear state residual `A(p) x + b(p)`
equals `(∂ A / ∂ p_j) *ᵥ x + ∂ b / ∂ p_j`. -/
theorem partialJacU_linearStateResidual_col [Fintype XIdx] [Finite UIdx] [DecidableEq UIdx]
    {A : (UIdx → ℝ) → Matrix XIdx XIdx ℝ} {b : (UIdx → ℝ) → XIdx → ℝ}
    (x : XIdx → ℝ) {p : UIdx → ℝ}
    (hA : ∀ i k, DifferentiableAt ℝ (fun p' ↦ A p' i k) p)
    (hb : ∀ i, DifferentiableAt ℝ (fun p' ↦ b p' i) p)
    (j : UIdx) :
    (fun i ↦ partialJacU (linearStateResidual A b) x p i j) =
      (Matrix.of fun i k ↦ fderiv ℝ (fun p' ↦ A p' i k) p (Pi.single j 1)) *ᵥ x +
        fun i ↦ fderiv ℝ (fun p' ↦ b p' i) p (Pi.single j 1) := by
  cases nonempty_fintype UIdx
  ext i
  have hsum : (fun p' ↦ linearStateResidual A b x p' i) =
      fun p' ↦ (∑ k : XIdx, x k • A p' i k) + b p' i := by
    ext p'
    simp [linearStateResidual_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hd : HasFDerivAt (fun p' ↦ linearStateResidual A b x p' i)
      ((∑ k : XIdx, x k • fderiv ℝ (fun p' ↦ A p' i k) p) +
        fderiv ℝ (fun p' ↦ b p' i) p) p := by
    rw [hsum]
    exact (HasFDerivAt.fun_sum fun k _ ↦ (hA i k).hasFDerivAt.const_smul (x k)).add
      (hb i).hasFDerivAt
  rw [partialJacU_apply, hd.fderiv]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **Reduced Gradient for Linear State Equations**: along any differentiable implicit branch `xMap`
solving `A(p') *ᵥ xMap(p') + b(p') = 0` near `p`, if `(A p)ᵀ *ᵥ lam = -∂_x J`, then
`∇_p (J (xMap p) p) = ∂_p J + (∂_p F)ᵀ *ᵥ lam`. -/
theorem coordGrad_reduced_linearStateResidual [Fintype XIdx] [Finite UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ}
    {A : (UIdx → ℝ) → Matrix XIdx XIdx ℝ} {b : (UIdx → ℝ) → XIdx → ℝ}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {p : UIdx → ℝ} {lam : XIdx → ℝ}
    (hres : ∀ᶠ p' in 𝓝 p, linearStateResidual A b (xMap p') p' = 0)
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (xMap p, p))
    (hA : ∀ i k, DifferentiableAt ℝ (fun p' ↦ A p' i k) p)
    (hb : ∀ i, DifferentiableAt ℝ (fun p' ↦ b p' i) p)
    (hx : DifferentiableAt ℝ xMap p)
    (hlam : (A p)ᵀ *ᵥ lam = -partialGradX J (xMap p) p) :
    coordGrad (fun p' ↦ J (xMap p') p') p =
      partialGradU J (xMap p) p + (partialJacU (linearStateResidual A b) (xMap p) p)ᵀ *ᵥ lam := by
  cases nonempty_fintype UIdx
  have hF : DifferentiableAt ℝ (Function.uncurry (linearStateResidual A b)) (xMap p, p) := by
    rw [differentiableAt_pi]
    intro i
    have heq : (fun xp : (XIdx → ℝ) × (UIdx → ℝ) ↦
        Function.uncurry (linearStateResidual A b) xp i) =
        fun xp ↦ (∑ k : XIdx, A xp.2 i k * xp.1 k) + b xp.2 i := by
      ext ⟨x', p'⟩
      simp [Function.uncurry, linearStateResidual_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    refine (DifferentiableAt.fun_sum fun k _ ↦ ?_).add
      (DifferentiableAt.fun_comp' (f := Prod.snd) (g := fun p' ↦ b p' i) (xMap p, p)
        (hb i) differentiableAt_snd)
    exact (DifferentiableAt.fun_comp' (f := Prod.snd) (g := fun p' ↦ A p' i k) (xMap p, p)
        (hA i k) differentiableAt_snd).mul
      (DifferentiableAt.fun_comp' (f := Prod.fst)
        (g := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : XIdx ↦ ℝ) k) (xMap p, p)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : XIdx ↦ ℝ) k).differentiableAt
        differentiableAt_fst)
  have hlam' : IsFirstOrderAdjoint J (linearStateResidual A b) (xMap p) p lam :=
    (isFirstOrderAdjoint_linearStateResidual_iff J A b (xMap p) p lam).mpr hlam
  exact coordGrad_reduced_of_isFirstOrderAdjoint hres hJ hF hx hlam'

/-- Componentwise reduced gradient formula for linear state equations `A(p) x + b(p)`, expressing
the `(∂_p F)ᵀ *ᵥ lam` contraction directly through `∂ A / ∂ p_j` and `∂ b / ∂ p_j`. -/
theorem coordGrad_reduced_linearStateResidual_apply [Fintype XIdx] [Finite UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ}
    {A : (UIdx → ℝ) → Matrix XIdx XIdx ℝ} {b : (UIdx → ℝ) → XIdx → ℝ}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {p : UIdx → ℝ} {lam : XIdx → ℝ}
    (hres : ∀ᶠ p' in 𝓝 p, linearStateResidual A b (xMap p') p' = 0)
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (xMap p, p))
    (hA : ∀ i k, DifferentiableAt ℝ (fun p' ↦ A p' i k) p)
    (hb : ∀ i, DifferentiableAt ℝ (fun p' ↦ b p' i) p)
    (hx : DifferentiableAt ℝ xMap p)
    (hlam : (A p)ᵀ *ᵥ lam = -partialGradX J (xMap p) p)
    (j : UIdx) :
    coordGrad (fun p' ↦ J (xMap p') p') p j =
      partialGradU J (xMap p) p j +
        lam ⬝ᵥ
          ((Matrix.of fun i k ↦ fderiv ℝ (fun p' ↦ A p' i k) p (Pi.single j 1)) *ᵥ xMap p +
            fun i ↦ fderiv ℝ (fun p' ↦ b p' i) p (Pi.single j 1)) := by
  have hred := congrFun
    (coordGrad_reduced_linearStateResidual hres hJ hA hb hx hlam) j
  have hcol := partialJacU_linearStateResidual_col (xMap p) hA hb j
  rw [hred, Pi.add_apply, ← hcol]
  congr 1
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

end LinearStateEquations

/-! ### 5. Non-Vacuity Witness on `N = 3`, `SIdx = Fin 2` -/

section Witnesses

/-- Non-symmetric `2 × 2` parameter-dependent transition matrix `M(p)` for the `N = 3` witness. -/
def witnessMat (p : Fin 1 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then p 0 else 1)
    else (if j = 0 then 0 else 2)

lemma witnessMat_def (p : Fin 1 → ℝ) :
    witnessMat p = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then p 0 else 1)
      else (if j = 0 then 0 else 2) := rfl

/-- Affine time-marching step `x_{k+1} - M(p) *ᵥ x_k` for the `N = 3`, `SIdx = Fin 2` witness. -/
def witnessStep (xNext xCurr : Fin 2 → ℝ) (p : Fin 1 → ℝ) : Fin 2 → ℝ :=
  xNext - witnessMat p *ᵥ xCurr

lemma witnessStep_def (xNext xCurr : Fin 2 → ℝ) (p : Fin 1 → ℝ) :
    witnessStep xNext xCurr p = xNext - witnessMat p *ᵥ xCurr := rfl

/-- Prescribed initial state `x₀ = [1, 1]` for the `N = 3`, `SIdx = Fin 2` witness. -/
def witnessX0 : Fin 2 → ℝ := fun _ ↦ 1

lemma witnessX0_def : witnessX0 = fun _ ↦ (1 : ℝ) := rfl

/-- Exact forward trajectory solving `witnessStep x_{k+1} x_k p = 0` from `witnessX0`. -/
def witnessTraj (p : Fin 1 → ℝ) : Fin 3 × Fin 2 → ℝ
  | (0, 0) => p 0 + 1
  | (0, 1) => 2
  | (1, 0) => p 0 * (p 0 + 1) + 2
  | (1, 1) => 4
  | (2, 0) => p 0 * (p 0 * (p 0 + 1) + 2) + 4
  | (2, 1) => 8

lemma witnessTraj_def (p : Fin 1 → ℝ) :
    witnessTraj p = fun q : Fin 3 × Fin 2 ↦ match q with
      | (0, 0) => p 0 + 1
      | (0, 1) => 2
      | (1, 0) => p 0 * (p 0 + 1) + 2
      | (1, 1) => 4
      | (2, 0) => p 0 * (p 0 * (p 0 + 1) + 2) + 4
      | (2, 1) => 8 := by
  ext ⟨k, i⟩
  fin_cases k <;> fin_cases i <;> rfl

/-- Terminal objective with quadratic parameter regularization `x_{2,0} + (p_0)^2`. -/
def witnessObj (x : Fin 3 × Fin 2 → ℝ) (p : Fin 1 → ℝ) : ℝ :=
  x (Fin.last 2, 0) + (p 0) ^ 2

lemma witnessObj_def (x : Fin 3 × Fin 2 → ℝ) (p : Fin 1 → ℝ) :
    witnessObj x p = x (Fin.last 2, 0) + (p 0) ^ 2 := rfl

private lemma witnessTraj_residual (p : Fin 1 → ℝ) :
    timeMarchResidual (fun _ ↦ witnessStep) witnessX0 (witnessTraj p) p = 0 := by
  ext ⟨k, i⟩
  fin_cases k <;> fin_cases i <;>
    simp [timeMarchResidual_apply, witnessStep, witnessMat, witnessTraj, witnessX0,
      timeMarchPrevState_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma witnessStep_diff (xNext xCurr : Fin 2 → ℝ) (p : Fin 1 → ℝ) :
    DifferentiableAt ℝ
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ witnessStep q.1 q.2.1 q.2.2)
      (xNext, xCurr, p) := by
  rw [differentiableAt_pi]
  intro i
  have hp : DifferentiableAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.2.2 0)
      (xNext, xCurr, p) :=
    DifferentiableAt.fun_comp' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.2.2)
      (g := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) (xNext, xCurr, p)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
      (DifferentiableAt.fun_comp' (f := Prod.snd) (g := Prod.snd) (xNext, xCurr, p)
        differentiableAt_snd differentiableAt_snd)
  have hx0 : DifferentiableAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.2.1 0)
      (xNext, xCurr, p) :=
    DifferentiableAt.fun_comp' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.2.1)
      (g := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) (xNext, xCurr, p)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
      (DifferentiableAt.fun_comp' (f := Prod.snd) (g := Prod.fst) (xNext, xCurr, p)
        differentiableAt_fst differentiableAt_snd)
  have hx1 : DifferentiableAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.2.1 1)
      (xNext, xCurr, p) :=
    DifferentiableAt.fun_comp' (f := fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ q.2.1)
      (g := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) (xNext, xCurr, p)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
      (DifferentiableAt.fun_comp' (f := Prod.snd) (g := Prod.fst) (xNext, xCurr, p)
        differentiableAt_fst differentiableAt_snd)
  fin_cases i <;>
    simp only [witnessStep, Pi.sub_apply, Matrix.mulVec, dotProduct, witnessMat,
      Matrix.of_apply, Fin.sum_univ_two]
  · refine ((DifferentiableAt.fun_comp' (f := Prod.fst)
        (g := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) (xNext, xCurr, p)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
        differentiableAt_fst).sub ?_)
    simpa [ite_true] using
      (hp.fun_mul hx0).fun_add ((differentiableAt_const (1 : ℝ)).fun_mul hx1)
  · refine ((DifferentiableAt.fun_comp' (f := Prod.fst)
        (g := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) (xNext, xCurr, p)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
        differentiableAt_fst).sub ?_)
    simpa [Fin.one_eq_zero_iff] using (differentiableAt_const (2 : ℝ)).fun_mul hx1

private lemma witnessStep_jacY (xNext xCurr : Fin 2 → ℝ) (p : Fin 1 → ℝ) :
    coordJacobian (fun y ↦ witnessStep y xCurr p) xNext = 1 := by
  have hf : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y - witnessMat p *ᵥ xCurr)
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) xNext :=
    (hasFDerivAt_id xNext).sub_const (witnessMat p *ᵥ xCurr)
  have hstep : (fun y ↦ witnessStep y xCurr p) = fun y ↦ y - witnessMat p *ᵥ xCurr := rfl
  ext i j
  rw [hstep, coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

private lemma witnessStep_jacZ (xNext xCurr : Fin 2 → ℝ) (p : Fin 1 → ℝ) :
    coordJacobian (fun z ↦ witnessStep xNext z p) xCurr = -witnessMat p := by
  ext i j
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ∑ m : Fin 2, (-witnessMat p i m) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) m
  have heq : (fun z : Fin 2 → ℝ ↦ witnessStep xNext z p i) = fun z ↦ xNext i + L z := by
    ext z
    simp [L, witnessStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hf : HasFDerivAt (fun z : Fin 2 → ℝ ↦ witnessStep xNext z p i) L xCurr := by
    rw [heq]
    exact L.hasFDerivAt.const_add (xNext i)
  rw [coordJacobian_apply, hf.fderiv]
  fin_cases j <;> simp [L]

private lemma witnessTraj_diff (p : Fin 1 → ℝ) : DifferentiableAt ℝ witnessTraj p := by
  rw [differentiableAt_pi]
  rintro ⟨k, i⟩
  have hp : DifferentiableAt ℝ (fun p' : Fin 1 → ℝ ↦ p' 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
  fin_cases k <;> fin_cases i
  · exact hp.add (differentiableAt_const 1)
  · exact differentiableAt_const 2
  · exact (hp.fun_mul (hp.add (differentiableAt_const 1))).add (differentiableAt_const 2)
  · exact differentiableAt_const 4
  · exact (hp.fun_mul ((hp.fun_mul (hp.add (differentiableAt_const 1))).add
      (differentiableAt_const 2))).add (differentiableAt_const 4)
  · exact differentiableAt_const 8

/-- Concrete `N = 3`, `SIdx = Fin 2` time-marching affine witness (`x_{k+1} = M(p) x_k` with
non-symmetric `M(p)`): verifies residual satisfaction, invertibility via
`isUnit_blockLowerBidiag_iff`, non-symmetry of the subdiagonal block `A 1`, exact agreement of
`AdjointSensitivity.firstOrderAdjoint` with `backwardAdjointSweep`, non-tautology (`0` is not a
backward sweep solution), and a nonzero reduced gradient matching
`coordGrad_reduced_timeMarchResidual` at `p₀ = ![2]`. -/
theorem exists_timeMarchWitness_fin3_fin2 :
    let p₀ : Fin 1 → ℝ := fun _ ↦ 2
    let x := witnessTraj p₀
    let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      coordJacobian (fun y ↦ witnessStep y (timeMarchPrevState witnessX0 x k) p₀)
        (fun i ↦ x (k, i))
    let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      coordJacobian (fun z ↦ witnessStep (fun i ↦ x (k, i)) z p₀)
        (timeMarchPrevState witnessX0 x k)
    let r : Fin 3 → Fin 2 → ℝ := fun k i ↦ -partialGradX witnessObj x p₀ (k, i)
    timeMarchResidual (fun _ ↦ witnessStep) witnessX0 x p₀ = 0 ∧
      IsUnit (partialJacX (timeMarchResidual (fun _ ↦ witnessStep) witnessX0) x p₀) ∧
      A 1 ≠ (A 1)ᵀ ∧
      ¬ IsBackwardAdjointSweep B A r 0 ∧
      firstOrderAdjoint witnessObj
          (timeMarchResidual (fun _ ↦ witnessStep) witnessX0) x p₀ =
        Function.uncurry (backwardAdjointSweep B A r) ∧
      coordGrad (fun p' ↦ witnessObj (witnessTraj p') p') p₀ =
        partialGradU witnessObj x p₀ +
          ∑ k : Fin 3,
            (coordJacobian
              (fun p' ↦ witnessStep (fun m ↦ x (k, m))
                (timeMarchPrevState witnessX0 x k) p') p₀)ᵀ *ᵥ
              backwardAdjointSweep B A r k ∧
      coordGrad (fun p' ↦ witnessObj (witnessTraj p') p') p₀ 0 ≠ 0 := by
  intro p₀ x B A r
  have hres0 : timeMarchResidual (fun _ ↦ witnessStep) witnessX0 x p₀ = 0 :=
    witnessTraj_residual p₀
  have hFx : ∀ k : Fin 3, DifferentiableAt ℝ (Function.uncurry fun y z ↦ witnessStep y z p₀)
      (fun i ↦ x (k, i), timeMarchPrevState witnessX0 x k) := by
    intro k
    have hproj :
        DifferentiableAt ℝ (fun yz : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (yz.1, yz.2, p₀))
          (fun i ↦ x (k, i), timeMarchPrevState witnessX0 x k) :=
      differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const p₀))
    exact (witnessStep_diff (fun i ↦ x (k, i)) (timeMarchPrevState witnessX0 x k) p₀).comp
      (fun i ↦ x (k, i), timeMarchPrevState witnessX0 x k) hproj
  have hB : ∀ k : Fin 3, IsUnit
      (coordJacobian (fun y ↦ witnessStep y (timeMarchPrevState witnessX0 x k) p₀)
        (fun i ↦ x (k, i))) := by
    intro k
    rw [witnessStep_jacY]
    exact isUnit_one
  have hunit : IsUnit (partialJacX (timeMarchResidual (fun _ ↦ witnessStep) witnessX0) x p₀) := by
    rw [partialJacX_timeMarchResidual (fun _ ↦ witnessStep) witnessX0 x p₀ hFx,
      isUnit_blockLowerBidiag_iff]
    exact hB
  have hnonsym : A 1 ≠ (A 1)ᵀ := by
    dsimp [A]
    rw [witnessStep_jacZ]
    intro hsym
    have h01 := congrFun (congrFun hsym 0) 1
    simp [witnessMat, Matrix.transpose_apply] at h01
  have hr_last : r (Fin.last 2) 0 = -1 := by
    change -partialGradX witnessObj x p₀ (Fin.last 2, 0) = -1
    have hobj : (fun x' : Fin 3 × Fin 2 → ℝ ↦ witnessObj x' p₀) =
        fun x' ↦ x' (Fin.last 2, 0) + (p₀ 0) ^ 2 := rfl
    have hd : HasFDerivAt (fun x' : Fin 3 × Fin 2 → ℝ ↦ x' (Fin.last 2, 0) + (p₀ 0) ^ 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 × Fin 2 ↦ ℝ) (Fin.last 2, 0))
        x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 × Fin 2 ↦ ℝ)
        (Fin.last 2, 0)).hasFDerivAt.add_const ((p₀ 0) ^ 2)
    rw [partialGradX_apply, hobj, hd.fderiv]
    simp
  have hnot0 : ¬ IsBackwardAdjointSweep B A r 0 := by
    intro hzero
    rw [isBackwardAdjointSweep_iff] at hzero
    have hlast := congrFun (hzero.1 (Fin.last 2) rfl) 0
    simp only [Pi.zero_apply, Matrix.mulVec_zero] at hlast
    rw [hr_last] at hlast
    norm_num at hlast
  have hagree :
      firstOrderAdjoint witnessObj (timeMarchResidual (fun _ ↦ witnessStep) witnessX0) x p₀ =
        Function.uncurry (backwardAdjointSweep B A r) := by
    change firstOrderAdjoint witnessObj
        (timeMarchResidual (fun _ ↦ witnessStep) witnessX0) x p₀ =
      Function.uncurry
        (backwardAdjointSweep
          (fun k ↦ coordJacobian (fun y ↦ witnessStep y (timeMarchPrevState witnessX0 x k) p₀)
            (fun i ↦ x (k, i)))
          (fun k ↦ coordJacobian (fun z ↦ witnessStep (fun i ↦ x (k, i)) z p₀)
            (timeMarchPrevState witnessX0 x k))
          (fun k i ↦ -partialGradX witnessObj x p₀ (k, i)))
    exact firstOrderAdjoint_timeMarchResidual_eq_backwardSweep
      witnessObj (fun _ ↦ witnessStep) witnessX0 x p₀ hFx hB
  have hobj_diff : DifferentiableAt ℝ (Function.uncurry witnessObj) (x, p₀) := by
    have heq : Function.uncurry witnessObj =
        fun xp : (Fin 3 × Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ xp.1 (Fin.last 2, 0) + (xp.2 0) ^ 2 := rfl
    rw [heq]
    have hx_comp : DifferentiableAt ℝ
        (fun xp : (Fin 3 × Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ xp.1 (Fin.last 2, 0)) (x, p₀) :=
      DifferentiableAt.fun_comp' (f := Prod.fst)
        (g := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 × Fin 2 ↦ ℝ)
          (Fin.last 2, 0))
        (x, p₀)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 × Fin 2 ↦ ℝ)
          (Fin.last 2, 0)).differentiableAt
        differentiableAt_fst
    have hp_comp : DifferentiableAt ℝ
        (fun xp : (Fin 3 × Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ xp.2 0) (x, p₀) :=
      DifferentiableAt.fun_comp' (f := Prod.snd)
        (g := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) (x, p₀)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).differentiableAt
        differentiableAt_snd
    simpa only [sq] using hx_comp.fun_add (hp_comp.fun_mul hp_comp)
  have hF_diff : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ witnessStep q.1 q.2.1 q.2.2)
      (fun i ↦ x (k, i), timeMarchPrevState witnessX0 x k, p₀) :=
    fun _ ↦ witnessStep_diff _ _ _
  have hsweep := isBackwardAdjointSweep_backwardAdjointSweep
    (A := fun k ↦ coordJacobian (fun z ↦ witnessStep (fun i ↦ x (k, i)) z p₀)
      (timeMarchPrevState witnessX0 x k)) hB r
  have hasm :
      coordGrad (fun p' ↦ witnessObj (witnessTraj p') p') p₀ =
        partialGradU witnessObj x p₀ +
          ∑ k : Fin 3,
            (coordJacobian
              (fun p' ↦ witnessStep (fun m ↦ x (k, m))
                (timeMarchPrevState witnessX0 x k) p') p₀)ᵀ *ᵥ
              backwardAdjointSweep B A r k := by
    change coordGrad (fun p' ↦ witnessObj (witnessTraj p') p') p₀ =
      partialGradU witnessObj x p₀ +
        ∑ k : Fin 3,
          (coordJacobian
            (fun p' ↦ witnessStep (fun m ↦ x (k, m))
              (timeMarchPrevState witnessX0 x k) p') p₀)ᵀ *ᵥ
            backwardAdjointSweep
              (fun k ↦ coordJacobian
                (fun y ↦ witnessStep y (timeMarchPrevState witnessX0 x k) p₀)
                (fun i ↦ x (k, i)))
              (fun k ↦ coordJacobian (fun z ↦ witnessStep (fun i ↦ x (k, i)) z p₀)
                (timeMarchPrevState witnessX0 x k))
              (fun k i ↦ -partialGradX witnessObj x p₀ (k, i)) k
    exact coordGrad_reduced_timeMarchResidual witnessObj (fun _ ↦ witnessStep) witnessX0
      witnessTraj p₀ _ (Filter.Eventually.of_forall witnessTraj_residual) hobj_diff hF_diff
      (witnessTraj_diff p₀) hsweep
  have hgrad_ne : coordGrad (fun p' ↦ witnessObj (witnessTraj p') p') p₀ 0 ≠ 0 := by
    have hred_eq : (fun p' : Fin 1 → ℝ ↦ witnessObj (witnessTraj p') p') =
        fun p' ↦ p' 0 * (p' 0 * (p' 0 + 1) + 2) + 4 + (p' 0) ^ 2 := by
      ext p'
      rfl
    have hp : HasFDerivAt (fun p' : Fin 1 → ℝ ↦ p' 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) p₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
    have hd1 : HasFDerivAt (fun p' : Fin 1 → ℝ ↦ p' 0 * (p' 0 + 1) + 2)
        ((p₀ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 +
          (p₀ 0 + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) p₀ :=
      (hp.fun_mul (hp.add_const 1)).add_const 2
    have hd2 : HasFDerivAt (fun p' : Fin 1 → ℝ ↦ p' 0 * (p' 0 * (p' 0 + 1) + 2) + 4)
        ((p₀ 0) • ((p₀ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 +
          (p₀ 0 + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) +
          (p₀ 0 * (p₀ 0 + 1) + 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) p₀ :=
      (hp.fun_mul hd1).add_const 4
    have hsq : HasFDerivAt (fun p' : Fin 1 → ℝ ↦ (p' 0) ^ 2)
        ((p₀ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 +
          (p₀ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) p₀ := by
      simpa only [sq] using hp.fun_mul hp
    rw [coordGrad_apply, hred_eq, (hd2.fun_add hsq).fderiv]
    norm_num [p₀]
  exact ⟨hres0, hunit, hnonsym, hnot0, hagree, hasm, hgrad_ne⟩

end Witnesses

end DiscreteAdjoint

end Papers.arxiv_2610_04789
