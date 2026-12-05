module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chen Li, Jeffrey Fang, Sasanka
   Polisetti, Yuexi Song, Glen Chou, "Robustness without Wrinkles: Parallel Simulation and
   Robust MPC for Certified Deformable Manipulation", arXiv:2606.14188 (v1),
   https://arxiv.org/abs/2606.14188v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.QParameterization
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Output-Feedback SLS Equations, Controller Realization, and Stage-3 Assembly

This module formalizes the output-feedback System Level Synthesis (SLS) equations, causal
controller realization, and Stage-3 decoupled controller assembly from Section 3.2 of
`contents/method.tex`.

1. **Block matrix primitives & downshift operator**: `blockDownshift` ($Z$), `blockDiagMat`,
   `blockAt`, and `slsStateMatrix` ($M = I - Z A$), with strict block lower triangularity,
   invertibility, and discrete-time LTV state-equation equivalence.
2. **Output-feedback SLS equations & causal controller realization**: `SlsPhiLeftEq`,
   `SlsPhiRightEq`, `SlsPhiFeasible`, automatic invertibility `isUnit_Φxw_of_slsPhiLeftEq`,
   causal controller `slsFeedbackGain` ($K = \Phi^{ue} - \Phi^{uw} (\Phi^{xw})^{-1} \Phi^{xe}$),
   and bidirectional equivalence `sls_closedLoop_realization`.
3. **Stage-3 decoupled assembly**: `assemblePhiXW`, `assemblePhiUW`, `assemblePhiXE`,
   `assemblePhiUE`, triangularity preservation `isBlockLowerTriangular_assemble`, and bilateral
   feasibility `slsPhiFeasible_assemble`.

## Main declarations

- `blockDownshift`, `blockDiagMat`, `blockAt`, `slsStateMatrix`, `isUnit_slsStateMatrix`,
  `slsStateMatrix_mulVec_dynamics_iff`.
- `SlsPhiLeftEq`, `SlsPhiRightEq`, `SlsPhiFeasible`, `isUnit_Φxw_of_slsPhiLeftEq`,
  `slsFeedbackGain`, `isBlockLowerTriangular_slsFeedbackGain`, `sls_closedLoop_realization`.
- `assemblePhiXW`, `assemblePhiUW`, `assemblePhiXE`, `assemblePhiUE`, `slsPhiFeasible_assemble`,
  `isBlockLowerTriangular_assemble`.

## Source correspondence

Corresponds to Section 3.2 of
`contents/method.tex`:
- `\eqref{eq:phi_equation}`: `SlsPhiLeftEq`, `SlsPhiRightEq`, `SlsPhiFeasible`,
  `isUnit_Φxw_of_slsPhiLeftEq`, `slsFeedbackGain`, `sls_closedLoop_realization`.
- Eq. (15) (L173-178): `assemblePhiXW`, `assemblePhiUW`, `assemblePhiXE`, `assemblePhiUE`,
  `slsPhiFeasible_assemble`, `isBlockLowerTriangular_assemble`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_14188

open Matrix

/-! ### 1. Block Matrix Primitives and Downshift Operator -/

section BlockPrimitives

variable {N : ℕ} {m n p R : Type*}

/-- Block downshift operator `Z` on `Fin N × n`, sending `(t, i), (τ, j)` to `1` when
`t.val = τ.val + 1 ∧ i = j` and `0` otherwise. -/
def blockDownshift (N : ℕ) (n : Type*) {R : Type*} [DecidableEq n] [Zero R] [One R] :
    Matrix (Fin N × n) (Fin N × n) R :=
  Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0

lemma blockDownshift_def (N : ℕ) (n : Type*) {R : Type*} [DecidableEq n] [Zero R] [One R] :
    (blockDownshift N n : Matrix (Fin N × n) (Fin N × n) R) =
      Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0 := rfl

@[simp, grind =]
lemma blockDownshift_apply (N : ℕ) (n : Type*) {R : Type*} [DecidableEq n] [Zero R] [One R]
    (p q : Fin N × n) :
    (blockDownshift N n : Matrix (Fin N × n) (Fin N × n) R) p q =
      if p.1.val = q.1.val + 1 ∧ p.2 = q.2 then 1 else 0 := rfl

/-- Action of `blockDownshift` on a stacked vector `v : Fin N × n → R`. -/
theorem blockDownshift_mulVec [Semiring R] [Fintype n] [DecidableEq n]
    (v : Fin N × n → R) (t : Fin N) (i : n) :
    ((blockDownshift N n : Matrix (Fin N × n) (Fin N × n) R) *ᵥ v) (t, i) =
      if 0 < t.val then
        v (⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩, i)
      else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  by_cases ht : 0 < t.val
  · simp only [ht, ↓reduceIte]
    let τ₀ : Fin N := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
    rw [Finset.sum_eq_single τ₀]
    · rw [Finset.sum_eq_single i]
      · have hval : t.val = τ₀.val + 1 := by simp [τ₀]; omega
        simp [blockDownshift_apply, hval]
      · intro j _ hji; simp [blockDownshift_apply, Ne.symm hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
    · intro τ _ hτ; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : t.val ≠ τ.val + 1 := fun h ↦ hτ (Fin.ext (by simp [τ₀, h]))
      simp [blockDownshift_apply, hne]
    · intro hτ₀; exact False.elim (hτ₀ (Finset.mem_univ _))
  · simp only [ht, ↓reduceIte]
    refine Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : t.val ≠ τ.val + 1 := by omega
    simp [blockDownshift_apply, hne]

lemma blockDownshift_mulVec_zero [Semiring R] [Fintype n] [DecidableEq n]
    (v : Fin N × n → R) {t : Fin N} (ht : t.val = 0) (i : n) :
    ((blockDownshift N n : Matrix (Fin N × n) (Fin N × n) R) *ᵥ v) (t, i) = 0 := by
  rw [blockDownshift_mulVec]; simp [ht]

lemma blockDownshift_mulVec_succ [Semiring R] [Fintype n] [DecidableEq n]
    (v : Fin N × n → R) {k : ℕ} (hk : k + 1 < N) (i : n) :
    ((blockDownshift N n : Matrix (Fin N × n) (Fin N × n) R) *ᵥ v) (⟨k + 1, hk⟩, i) =
      v (⟨k, Nat.lt_of_succ_lt hk⟩, i) := by
  rw [blockDownshift_mulVec]; simp

/-- `blockDownshift N n` is strictly block lower triangular. -/
theorem isStrictBlockLowerTriangular_blockDownshift [DecidableEq n] [Zero R] [One R] :
    (blockDownshift N n : Matrix (Fin N × n) (Fin N × n) R).IsStrictBlockLowerTriangular := by
  refine Matrix.isStrictBlockLowerTriangular_iff.mpr fun t τ i j hle ↦ ?_
  have hne : t.val ≠ τ.val + 1 := by have hle' : t.val ≤ τ.val := Fin.le_def.mp hle; omega
  simp [blockDownshift_apply, hne]

/-- Block-diagonal matrix built from a time-indexed family `A : Fin N → Matrix m n R`. -/
def blockDiagMat (N : ℕ) {m n R : Type*} [Zero R] (A : Fin N → Matrix m n R) :
    Matrix (Fin N × m) (Fin N × n) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then A p.1 p.2 q.2 else 0

lemma blockDiagMat_def (N : ℕ) {m n R : Type*} [Zero R] (A : Fin N → Matrix m n R) :
    blockDiagMat N A = Matrix.of fun p q ↦ if p.1 = q.1 then A p.1 p.2 q.2 else 0 := rfl

@[simp, grind =]
lemma blockDiagMat_apply (N : ℕ) {m n R : Type*} [Zero R] (A : Fin N → Matrix m n R)
    (p : Fin N × m) (q : Fin N × n) :
    blockDiagMat N A p q = if p.1 = q.1 then A p.1 p.2 q.2 else 0 := rfl

lemma blockDiagMat_eq_blockDiagMatrixSeq [Zero R] (A : Fin N → Matrix m n R) :
    blockDiagMat N A = Matrix.blockDiagMatrixSeq A := by
  ext p q; simp only [blockDiagMat_apply, Matrix.blockDiagMatrixSeq_apply]

/-- Every block-diagonal matrix `blockDiagMat N A` is block lower triangular. -/
theorem isBlockLowerTriangular_blockDiagMat [Zero R] (A : Fin N → Matrix m n R) :
    (blockDiagMat N A).IsBlockLowerTriangular :=
  Matrix.isBlockLowerTriangular_iff.mpr fun t τ i j hlt ↦ by simp [blockDiagMat_apply, hlt.ne]

/-- The product `blockDownshift N m * blockDiagMat N B` places `B τ` at `(τ + 1, τ)`. -/
theorem blockDownshift_mul_blockDiagMat_apply [Semiring R] [Fintype m] [DecidableEq m]
    (B : Fin N → Matrix m n R) (t τ : Fin N) (i : m) (j : n) :
    ((blockDownshift N m : Matrix (Fin N × m) (Fin N × m) R) * blockDiagMat N B) (t, i) (τ, j) =
      if t.val = τ.val + 1 then B τ i j else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single τ]
  · rw [Finset.sum_eq_single i]
    · by_cases h : t.val = τ.val + 1 <;> simp [blockDownshift_apply, blockDiagMat_apply, h]
    · intro k _ hki; simp [blockDownshift_apply, Ne.symm hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  · intro s _ hs; refine Finset.sum_eq_zero fun k _ ↦ ?_; simp [blockDiagMat_apply, hs]
  · intro hτ; exact False.elim (hτ (Finset.mem_univ _))

/-- `blockDownshift N m * blockDiagMat N B` is strictly block lower triangular for every `B`. -/
theorem isStrictBlockLowerTriangular_blockDownshift_mul_blockDiagMat [Semiring R] [Fintype m]
    [DecidableEq m] (B : Fin N → Matrix m n R) :
    ((blockDownshift N m : Matrix (Fin N × m) (Fin N × m) R) *
      blockDiagMat N B).IsStrictBlockLowerTriangular :=
  isStrictBlockLowerTriangular_blockDownshift.mul_left (isBlockLowerTriangular_blockDiagMat B)

/-- Action of `blockDownshift N m * blockDiagMat N B` on a stacked vector `Matrix.stackVec u`. -/
theorem blockDownshift_mul_blockDiagMat_mulVec [Semiring R] [Fintype m] [Fintype n] [DecidableEq m]
    (B : Fin N → Matrix m n R) (u : Fin N → n → R) (t : Fin N) (i : m) :
    (((blockDownshift N m : Matrix (Fin N × m) (Fin N × m) R) * blockDiagMat N B) *ᵥ
        Matrix.stackVec u) (t, i) =
      if 0 < t.val then
        (B ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ *ᵥ
          u ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) i
      else 0 := by
  rw [← Matrix.mulVec_mulVec, blockDownshift_mulVec]
  by_cases ht : 0 < t.val
  · simp only [ht, ↓reduceIte, blockDiagMat_eq_blockDiagMatrixSeq,
      Matrix.blockDiagMatrixSeq_mulVec_stackVec, Matrix.stackVec_apply]
  · simp only [ht, ↓reduceIte]

/-- Extraction of the `(t, τ)`-block `Matrix m n R` from a horizon-indexed block matrix. -/
def blockAt {N : ℕ} {m n R : Type*} (M : Matrix (Fin N × m) (Fin N × n) R)
    (t τ : Fin N) : Matrix m n R :=
  Matrix.of fun i j ↦ M (t, i) (τ, j)

lemma blockAt_def (M : Matrix (Fin N × m) (Fin N × n) R) (t τ : Fin N) :
    blockAt M t τ = Matrix.of fun i j ↦ M (t, i) (τ, j) := rfl

@[simp, grind =]
lemma blockAt_apply (M : Matrix (Fin N × m) (Fin N × n) R) (t τ : Fin N) (i : m) (j : n) :
    blockAt M t τ i j = M (t, i) (τ, j) := rfl

@[simp] lemma blockAt_zero [Zero R] (t τ : Fin N) :
    blockAt (0 : Matrix (Fin N × m) (Fin N × n) R) t τ = 0 := rfl

@[simp] lemma blockAt_one [DecidableEq m] [Zero R] [One R] (t τ : Fin N) :
    blockAt (1 : Matrix (Fin N × m) (Fin N × m) R) t τ = if t = τ then 1 else 0 := by
  ext i j
  by_cases ht : t = τ
  · subst ht; simp [Matrix.one_apply]
  · have hne : (t, i) ≠ (τ, j) := fun h ↦ ht (congrArg Prod.fst h)
    simp [ht, hne]

@[simp] lemma blockAt_add [Add R] (M₁ M₂ : Matrix (Fin N × m) (Fin N × n) R) (t τ : Fin N) :
    blockAt (M₁ + M₂) t τ = blockAt M₁ t τ + blockAt M₂ t τ := rfl

@[simp] lemma blockAt_sub [Sub R] (M₁ M₂ : Matrix (Fin N × m) (Fin N × n) R) (t τ : Fin N) :
    blockAt (M₁ - M₂) t τ = blockAt M₁ t τ - blockAt M₂ t τ := rfl

@[simp] lemma blockAt_neg [Neg R] (M : Matrix (Fin N × m) (Fin N × n) R) (t τ : Fin N) :
    blockAt (-M) t τ = -blockAt M t τ := rfl

@[simp] lemma blockAt_smul {α : Type*} [SMul α R] (c : α)
    (M : Matrix (Fin N × m) (Fin N × n) R) (t τ : Fin N) :
    blockAt (c • M) t τ = c • blockAt M t τ := rfl

lemma blockAt_mul [Semiring R] [Fintype p] (M₁ : Matrix (Fin N × m) (Fin N × p) R)
    (M₂ : Matrix (Fin N × p) (Fin N × n) R) (t τ : Fin N) :
    blockAt (M₁ * M₂) t τ = ∑ s : Fin N, blockAt M₁ t s * blockAt M₂ s τ := by
  ext i j; simp only [blockAt_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

@[simp] lemma blockAt_blockDownshift [DecidableEq n] [Zero R] [One R] (t τ : Fin N) :
    blockAt (blockDownshift N n : Matrix (Fin N × n) (Fin N × n) R) t τ =
      if t.val = τ.val + 1 then 1 else 0 := by
  ext i j; by_cases ht : t.val = τ.val + 1 <;> simp [ht, Matrix.one_apply]

@[simp] lemma blockAt_blockDiagMat [Zero R] (A : Fin N → Matrix m n R) (t τ : Fin N) :
    blockAt (blockDiagMat N A) t τ = if t = τ then A t else 0 := by
  ext i j; by_cases ht : t = τ <;> simp [ht]

@[simp] lemma blockAt_blockDownshift_mul_blockDiagMat [Semiring R] [Fintype m] [DecidableEq m]
    (B : Fin N → Matrix m n R) (t τ : Fin N) :
    blockAt ((blockDownshift N m : Matrix (Fin N × m) (Fin N × m) R) * blockDiagMat N B) t τ =
      if t.val = τ.val + 1 then B τ else 0 := by
  ext i j; simp only [blockAt_apply, blockDownshift_mul_blockDiagMat_apply]; split_ifs <;> rfl

/-- Block-level characterization of `Matrix.IsBlockLowerTriangular`. -/
theorem isBlockLowerTriangular_iff_blockAt [Zero R] {M : Matrix (Fin N × m) (Fin N × n) R} :
    M.IsBlockLowerTriangular ↔ ∀ t τ : Fin N, t < τ → blockAt M t τ = 0 := by
  rw [Matrix.isBlockLowerTriangular_iff]
  exact ⟨fun h t τ hlt ↦ ext fun i j ↦ h t τ i j hlt,
    fun h t τ i j hlt ↦ congrFun (congrFun (h t τ hlt) i) j⟩

/-- Block-level characterization of `Matrix.IsStrictBlockLowerTriangular`. -/
theorem isStrictBlockLowerTriangular_iff_blockAt [Zero R]
    {M : Matrix (Fin N × m) (Fin N × n) R} :
    M.IsStrictBlockLowerTriangular ↔ ∀ t τ : Fin N, t ≤ τ → blockAt M t τ = 0 := by
  rw [Matrix.isStrictBlockLowerTriangular_iff]
  exact ⟨fun h t τ hle ↦ ext fun i j ↦ h t τ i j hle,
    fun h t τ i j hle ↦ congrFun (congrFun (h t τ hle) i) j⟩

theorem ext_blockAt {M₁ M₂ : Matrix (Fin N × m) (Fin N × n) R}
    (h : ∀ t τ : Fin N, blockAt M₁ t τ = blockAt M₂ t τ) : M₁ = M₂ := by
  ext ⟨t, i⟩ ⟨τ, j⟩; exact congrFun (congrFun (h t τ) i) j

lemma blockAt_eq_iff {M₁ M₂ : Matrix (Fin N × m) (Fin N × n) R} :
    M₁ = M₂ ↔ ∀ t τ : Fin N, blockAt M₁ t τ = blockAt M₂ t τ :=
  ⟨fun h _ _ ↦ h ▸ rfl, ext_blockAt⟩

/-- The SLS dynamics matrix `M = I - Z A` associated with time-varying state matrices `A`. -/
def slsStateMatrix {N : ℕ} {n R : Type*} [DecidableEq n] [Fintype n] [Ring R]
    (A : Fin N → Matrix n n R) : Matrix (Fin N × n) (Fin N × n) R :=
  1 - blockDownshift N n * blockDiagMat N A

lemma slsStateMatrix_def [DecidableEq n] [Fintype n] [Ring R] (A : Fin N → Matrix n n R) :
    slsStateMatrix A = 1 - blockDownshift N n * blockDiagMat N A := rfl

@[simp, grind =]
lemma slsStateMatrix_apply [DecidableEq n] [Fintype n] [Ring R] (A : Fin N → Matrix n n R)
    (p q : Fin N × n) :
    slsStateMatrix A p q = (1 : Matrix (Fin N × n) (Fin N × n) R) p q -
      if p.1.val = q.1.val + 1 then A q.1 p.2 q.2 else 0 := by
  rw [slsStateMatrix_def, Matrix.sub_apply]
  have hmul :
      ((blockDownshift N n : Matrix (Fin N × n) (Fin N × n) R) * blockDiagMat N A) p q =
        if p.1.val = q.1.val + 1 then A q.1 p.2 q.2 else 0 := by
    simpa using blockDownshift_mul_blockDiagMat_apply A p.1 q.1 p.2 q.2
  rw [hmul]

@[simp]
lemma blockAt_slsStateMatrix [DecidableEq n] [Fintype n] [Ring R] (A : Fin N → Matrix n n R)
    (t τ : Fin N) :
    blockAt (slsStateMatrix A) t τ =
      (if t = τ then 1 else 0) - if t.val = τ.val + 1 then A τ else 0 := by
  rw [slsStateMatrix_def, blockAt_sub, blockAt_one, blockAt_blockDownshift_mul_blockDiagMat]

lemma blockAt_slsStateMatrix_diag [DecidableEq n] [Fintype n] [Ring R] (A : Fin N → Matrix n n R)
    (t : Fin N) : blockAt (slsStateMatrix A) t t = 1 := by simp

/-- `1 - slsStateMatrix A` is strictly block lower triangular. -/
theorem isStrictBlockLowerTriangular_one_sub_slsStateMatrix [DecidableEq n] [Fintype n] [Ring R]
    (A : Fin N → Matrix n n R) : (1 - slsStateMatrix A).IsStrictBlockLowerTriangular := by
  rw [slsStateMatrix_def, sub_sub_cancel]
  exact isStrictBlockLowerTriangular_blockDownshift_mul_blockDiagMat A

/-- `slsStateMatrix A` is block lower triangular. -/
theorem isBlockLowerTriangular_slsStateMatrix [DecidableEq n] [Fintype n] [Ring R]
    (A : Fin N → Matrix n n R) : (slsStateMatrix A).IsBlockLowerTriangular := by
  rw [slsStateMatrix_def, sub_eq_add_neg]
  exact Matrix.isBlockLowerTriangular_one.add
    (isStrictBlockLowerTriangular_blockDownshift_mul_blockDiagMat A).isBlockLowerTriangular.neg

/-- `slsStateMatrix A` is a unit over any ring. -/
theorem isUnit_slsStateMatrix [DecidableEq n] [Fintype n] [Ring R] (A : Fin N → Matrix n n R) :
    IsUnit (slsStateMatrix A) := by
  rw [← sub_sub_cancel 1 (slsStateMatrix A)]
  exact (isStrictBlockLowerTriangular_one_sub_slsStateMatrix A).isUnit_one_sub

/-- Equivalence between `(I - Z A) x - Z B u = w` and step-by-step LTV dynamics
`x_0 = w_0`, `x_{k+1} = A_k x_k + B_k u_k + w_{k+1}`. -/
theorem slsStateMatrix_mulVec_dynamics_iff [Ring R] [Fintype m] [Fintype n] [DecidableEq m]
    (A : Fin N → Matrix m m R) (B : Fin N → Matrix m n R)
    (x : Fin N → m → R) (u : Fin N → n → R) (w : Fin N → m → R) :
    slsStateMatrix A *ᵥ Matrix.stackVec x -
        ((blockDownshift N m : Matrix (Fin N × m) (Fin N × m) R) * blockDiagMat N B) *ᵥ
          Matrix.stackVec u = Matrix.stackVec w ↔
      (∀ t : Fin N, t.val = 0 → x t = w t) ∧
      (∀ (k : ℕ) (hk : k + 1 < N), x ⟨k + 1, hk⟩ =
        A ⟨k, Nat.lt_of_succ_lt hk⟩ *ᵥ x ⟨k, Nat.lt_of_succ_lt hk⟩ +
        B ⟨k, Nat.lt_of_succ_lt hk⟩ *ᵥ u ⟨k, Nat.lt_of_succ_lt hk⟩ + w ⟨k + 1, hk⟩) := by
  have hlhs : ∀ (t : Fin N) (i : m),
      (slsStateMatrix A *ᵥ Matrix.stackVec x -
        ((blockDownshift N m : Matrix (Fin N × m) (Fin N × m) R) * blockDiagMat N B) *ᵥ
          Matrix.stackVec u) (t, i) =
      if 0 < t.val then
        x t i -
          (A ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ *ᵥ
            x ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) i -
          (B ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ *ᵥ
            u ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) i
      else x t i := by
    intro t i
    rw [Pi.sub_apply, slsStateMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Matrix.stackVec_apply, blockDownshift_mul_blockDiagMat_mulVec A x t i,
      blockDownshift_mul_blockDiagMat_mulVec B u t i]
    by_cases ht : 0 < t.val <;> simp only [ht, ↓reduceIte, sub_zero]
  constructor
  · intro heq
    refine ⟨fun t ht0 ↦ funext fun i ↦ ?_, fun k hk ↦ funext fun i ↦ ?_⟩
    · have hi := congrFun heq (t, i)
      rw [hlhs t i, Matrix.stackVec_apply] at hi
      have hnot : ¬ 0 < t.val := by omega
      simpa [hnot] using hi
    · have hi := congrFun heq (⟨k + 1, hk⟩, i)
      rw [hlhs ⟨k + 1, hk⟩ i, Matrix.stackVec_apply] at hi
      have hpos : 0 < (⟨k + 1, hk⟩ : Fin N).val := Nat.succ_pos k
      simp only [hpos, ↓reduceIte, Nat.add_sub_cancel] at hi
      simp only [Pi.add_apply]; rw [eq_add_of_sub_eq (eq_add_of_sub_eq hi)]; abel
  · rintro ⟨h0, hstep⟩
    ext ⟨t, i⟩
    rw [hlhs t i, Matrix.stackVec_apply]
    by_cases ht : 0 < t.val
    · simp only [ht, ↓reduceIte]
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      have hk : k + 1 < N := by omega
      have ht_eq : t = ⟨k + 1, hk⟩ := Fin.ext hk_eq
      subst ht_eq
      have hs := congrFun (hstep k hk) i
      simp only [Nat.add_sub_cancel, Pi.add_apply] at hs ⊢; rw [hs]; abel
    · have ht0 : t.val = 0 := by omega
      simp only [ht, ↓reduceIte]; exact congrFun (h0 t ht0) i

end BlockPrimitives

/-! ### 2. Output-Feedback SLS Equations and Causal Controller Realization -/

section OutputFeedbackSLS

variable {N : ℕ} {nq nu ny R : Type*}

/-- Left output-feedback SLS equation `[M, -ZB] * Φ = [I, 0]`. -/
def SlsPhiLeftEq [Fintype nq] [Fintype nu] [DecidableEq nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ZB : Matrix (Fin N × nq) (Fin N × nu) R)
    (Φxw : Matrix (Fin N × nq) (Fin N × nq) R) (Φxe : Matrix (Fin N × nq) (Fin N × ny) R)
    (Φuw : Matrix (Fin N × nu) (Fin N × nq) R) (Φue : Matrix (Fin N × nu) (Fin N × ny) R) :
    Prop :=
  M * Φxw - ZB * Φuw = 1 ∧ M * Φxe - ZB * Φue = 0

lemma slsPhiLeftEq_def [Fintype nq] [Fintype nu] [DecidableEq nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ZB : Matrix (Fin N × nq) (Fin N × nu) R)
    (Φxw : Matrix (Fin N × nq) (Fin N × nq) R) (Φxe : Matrix (Fin N × nq) (Fin N × ny) R)
    (Φuw : Matrix (Fin N × nu) (Fin N × nq) R) (Φue : Matrix (Fin N × nu) (Fin N × ny) R) :
    SlsPhiLeftEq M ZB Φxw Φxe Φuw Φue =
      (M * Φxw - ZB * Φuw = 1 ∧ M * Φxe - ZB * Φue = 0) := rfl

@[simp, grind =]
lemma slsPhiLeftEq_iff [Fintype nq] [Fintype nu] [DecidableEq nq] [Ring R]
    {M : Matrix (Fin N × nq) (Fin N × nq) R} {ZB : Matrix (Fin N × nq) (Fin N × nu) R}
    {Φxw : Matrix (Fin N × nq) (Fin N × nq) R} {Φxe : Matrix (Fin N × nq) (Fin N × ny) R}
    {Φuw : Matrix (Fin N × nu) (Fin N × nq) R} {Φue : Matrix (Fin N × nu) (Fin N × ny) R} :
    SlsPhiLeftEq M ZB Φxw Φxe Φuw Φue ↔
      M * Φxw - ZB * Φuw = 1 ∧ M * Φxe - ZB * Φue = 0 := Iff.rfl

/-- Right output-feedback SLS equation `Φ * [Mᵀ, -ZCᵀ]ᵀ = [I, 0]ᵀ`. -/
def SlsPhiRightEq [Fintype nq] [Fintype ny] [DecidableEq nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ZC : Matrix (Fin N × ny) (Fin N × nq) R)
    (Φxw : Matrix (Fin N × nq) (Fin N × nq) R) (Φxe : Matrix (Fin N × nq) (Fin N × ny) R)
    (Φuw : Matrix (Fin N × nu) (Fin N × nq) R) (Φue : Matrix (Fin N × nu) (Fin N × ny) R) :
    Prop :=
  Φxw * M - Φxe * ZC = 1 ∧ Φuw * M - Φue * ZC = 0

lemma slsPhiRightEq_def [Fintype nq] [Fintype ny] [DecidableEq nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ZC : Matrix (Fin N × ny) (Fin N × nq) R)
    (Φxw : Matrix (Fin N × nq) (Fin N × nq) R) (Φxe : Matrix (Fin N × nq) (Fin N × ny) R)
    (Φuw : Matrix (Fin N × nu) (Fin N × nq) R) (Φue : Matrix (Fin N × nu) (Fin N × ny) R) :
    SlsPhiRightEq M ZC Φxw Φxe Φuw Φue =
      (Φxw * M - Φxe * ZC = 1 ∧ Φuw * M - Φue * ZC = 0) := rfl

@[simp, grind =]
lemma slsPhiRightEq_iff [Fintype nq] [Fintype ny] [DecidableEq nq] [Ring R]
    {M : Matrix (Fin N × nq) (Fin N × nq) R} {ZC : Matrix (Fin N × ny) (Fin N × nq) R}
    {Φxw : Matrix (Fin N × nq) (Fin N × nq) R} {Φxe : Matrix (Fin N × nq) (Fin N × ny) R}
    {Φuw : Matrix (Fin N × nu) (Fin N × nq) R} {Φue : Matrix (Fin N × nu) (Fin N × ny) R} :
    SlsPhiRightEq M ZC Φxw Φxe Φuw Φue ↔
      Φxw * M - Φxe * ZC = 1 ∧ Φuw * M - Φue * ZC = 0 := Iff.rfl

/-- Combined bilateral output-feedback SLS feasibility (`SlsPhiLeftEq ∧ SlsPhiRightEq`). -/
def SlsPhiFeasible [Fintype nq] [Fintype nu] [Fintype ny] [DecidableEq nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ZB : Matrix (Fin N × nq) (Fin N × nu) R)
    (ZC : Matrix (Fin N × ny) (Fin N × nq) R)
    (Φxw : Matrix (Fin N × nq) (Fin N × nq) R) (Φxe : Matrix (Fin N × nq) (Fin N × ny) R)
    (Φuw : Matrix (Fin N × nu) (Fin N × nq) R) (Φue : Matrix (Fin N × nu) (Fin N × ny) R) :
    Prop :=
  SlsPhiLeftEq M ZB Φxw Φxe Φuw Φue ∧ SlsPhiRightEq M ZC Φxw Φxe Φuw Φue

lemma slsPhiFeasible_def [Fintype nq] [Fintype nu] [Fintype ny] [DecidableEq nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ZB : Matrix (Fin N × nq) (Fin N × nu) R)
    (ZC : Matrix (Fin N × ny) (Fin N × nq) R)
    (Φxw : Matrix (Fin N × nq) (Fin N × nq) R) (Φxe : Matrix (Fin N × nq) (Fin N × ny) R)
    (Φuw : Matrix (Fin N × nu) (Fin N × nq) R) (Φue : Matrix (Fin N × nu) (Fin N × ny) R) :
    SlsPhiFeasible M ZB ZC Φxw Φxe Φuw Φue =
      (SlsPhiLeftEq M ZB Φxw Φxe Φuw Φue ∧ SlsPhiRightEq M ZC Φxw Φxe Φuw Φue) := rfl

@[simp, grind =]
lemma slsPhiFeasible_iff [Fintype nq] [Fintype nu] [Fintype ny] [DecidableEq nq] [Ring R]
    {M : Matrix (Fin N × nq) (Fin N × nq) R} {ZB : Matrix (Fin N × nq) (Fin N × nu) R}
    {ZC : Matrix (Fin N × ny) (Fin N × nq) R}
    {Φxw : Matrix (Fin N × nq) (Fin N × nq) R} {Φxe : Matrix (Fin N × nq) (Fin N × ny) R}
    {Φuw : Matrix (Fin N × nu) (Fin N × nq) R} {Φue : Matrix (Fin N × nu) (Fin N × ny) R} :
    SlsPhiFeasible M ZB ZC Φxw Φxe Φuw Φue ↔
      SlsPhiLeftEq M ZB Φxw Φxe Φuw Φue ∧ SlsPhiRightEq M ZC Φxw Φxe Φuw Φue := Iff.rfl

/-- Under block causality of `Φxw` and `Φuw`, strict block lower triangularity of `1 - M` and
`ZB`, and `M * Φxw - ZB * Φuw = 1`, `1 - Φxw` is strictly block lower triangular. -/
theorem isStrictBlockLowerTriangular_one_sub_Φxw [Fintype nq] [Fintype nu] [DecidableEq nq]
    [Ring R] {M : Matrix (Fin N × nq) (Fin N × nq) R} {ZB : Matrix (Fin N × nq) (Fin N × nu) R}
    {Φxw : Matrix (Fin N × nq) (Fin N × nq) R} {Φuw : Matrix (Fin N × nu) (Fin N × nq) R}
    (hM : (1 - M).IsStrictBlockLowerTriangular) (hZB : ZB.IsStrictBlockLowerTriangular)
    (hΦxw : Φxw.IsBlockLowerTriangular) (hΦuw : Φuw.IsBlockLowerTriangular)
    (heq : M * Φxw - ZB * Φuw = 1) : (1 - Φxw).IsStrictBlockLowerTriangular := by
  have hdecomp : 1 - Φxw = -((1 - M) * Φxw + ZB * Φuw) := by
    calc 1 - Φxw = (M * Φxw - ZB * Φuw) - Φxw := by rw [heq]
      _ = -((1 - M) * Φxw + ZB * Φuw) := by rw [Matrix.sub_mul, Matrix.one_mul]; abel
  rw [hdecomp]
  exact ((hM.mul_left hΦxw).add (hZB.mul_left hΦuw)).neg

/-- Automatic invertibility of `Φxw` from causal left SLS feasibility. -/
theorem isUnit_Φxw_of_slsPhiLeftEq [Fintype nq] [Fintype nu] [DecidableEq nq] [Ring R]
    {M : Matrix (Fin N × nq) (Fin N × nq) R} {ZB : Matrix (Fin N × nq) (Fin N × nu) R}
    {Φxw : Matrix (Fin N × nq) (Fin N × nq) R} {Φxe : Matrix (Fin N × nq) (Fin N × ny) R}
    {Φuw : Matrix (Fin N × nu) (Fin N × nq) R} {Φue : Matrix (Fin N × nu) (Fin N × ny) R}
    (hM : (1 - M).IsStrictBlockLowerTriangular) (hZB : ZB.IsStrictBlockLowerTriangular)
    (hΦxw : Φxw.IsBlockLowerTriangular) (hΦuw : Φuw.IsBlockLowerTriangular)
    (hleft : SlsPhiLeftEq M ZB Φxw Φxe Φuw Φue) : IsUnit Φxw := by
  have hstrict := isStrictBlockLowerTriangular_one_sub_Φxw hM hZB hΦxw hΦuw hleft.1
  rw [← sub_sub_cancel 1 Φxw]
  exact hstrict.isUnit_one_sub

/-- Automatic block lower triangularity of `Φxw⁻¹` over a commutative ring. -/
theorem isBlockLowerTriangular_Φxw_inv_of_slsPhiLeftEq [Fintype nq] [Fintype nu] [DecidableEq nq]
    [CommRing R] {M : Matrix (Fin N × nq) (Fin N × nq) R}
    {ZB : Matrix (Fin N × nq) (Fin N × nu) R}
    {Φxw : Matrix (Fin N × nq) (Fin N × nq) R} {Φxe : Matrix (Fin N × nq) (Fin N × ny) R}
    {Φuw : Matrix (Fin N × nu) (Fin N × nq) R} {Φue : Matrix (Fin N × nu) (Fin N × ny) R}
    (hM : (1 - M).IsStrictBlockLowerTriangular) (hZB : ZB.IsStrictBlockLowerTriangular)
    (hΦxw : Φxw.IsBlockLowerTriangular) (hΦuw : Φuw.IsBlockLowerTriangular)
    (hleft : SlsPhiLeftEq M ZB Φxw Φxe Φuw Φue) : (Φxw⁻¹).IsBlockLowerTriangular := by
  have hstrict := isStrictBlockLowerTriangular_one_sub_Φxw hM hZB hΦxw hΦuw hleft.1
  rw [← sub_sub_cancel 1 Φxw]
  exact hstrict.isBlockLowerTriangular_one_sub_inv

/-- Causal output-feedback controller matrix `K = Φue - Φuw * Φxw⁻¹ * Φxe`. -/
noncomputable def slsFeedbackGain [Fintype nq] [DecidableEq nq] [CommRing R]
    (Φxw : Matrix (Fin N × nq) (Fin N × nq) R) (Φxe : Matrix (Fin N × nq) (Fin N × ny) R)
    (Φuw : Matrix (Fin N × nu) (Fin N × nq) R) (Φue : Matrix (Fin N × nu) (Fin N × ny) R) :
    Matrix (Fin N × nu) (Fin N × ny) R :=
  Φue - Φuw * Φxw⁻¹ * Φxe

lemma slsFeedbackGain_def [Fintype nq] [DecidableEq nq] [CommRing R]
    (Φxw : Matrix (Fin N × nq) (Fin N × nq) R) (Φxe : Matrix (Fin N × nq) (Fin N × ny) R)
    (Φuw : Matrix (Fin N × nu) (Fin N × nq) R) (Φue : Matrix (Fin N × nu) (Fin N × ny) R) :
    slsFeedbackGain Φxw Φxe Φuw Φue = Φue - Φuw * Φxw⁻¹ * Φxe := rfl

@[simp, grind =]
lemma slsFeedbackGain_apply [Fintype nq] [DecidableEq nq] [CommRing R]
    (Φxw : Matrix (Fin N × nq) (Fin N × nq) R) (Φxe : Matrix (Fin N × nq) (Fin N × ny) R)
    (Φuw : Matrix (Fin N × nu) (Fin N × nq) R) (Φue : Matrix (Fin N × nu) (Fin N × ny) R)
    (p : Fin N × nu) (q : Fin N × ny) :
    slsFeedbackGain Φxw Φxe Φuw Φue p q = (Φue - Φuw * Φxw⁻¹ * Φxe) p q := rfl

/-- Causality of `slsFeedbackGain` when all four SLS response blocks are block lower triangular
and left-feasible. -/
theorem isBlockLowerTriangular_slsFeedbackGain [Fintype nq] [Fintype nu] [DecidableEq nq]
    [CommRing R] {M : Matrix (Fin N × nq) (Fin N × nq) R}
    {ZB : Matrix (Fin N × nq) (Fin N × nu) R}
    {Φxw : Matrix (Fin N × nq) (Fin N × nq) R} {Φxe : Matrix (Fin N × nq) (Fin N × ny) R}
    {Φuw : Matrix (Fin N × nu) (Fin N × nq) R} {Φue : Matrix (Fin N × nu) (Fin N × ny) R}
    (hM : (1 - M).IsStrictBlockLowerTriangular) (hZB : ZB.IsStrictBlockLowerTriangular)
    (hΦxw : Φxw.IsBlockLowerTriangular) (hΦxe : Φxe.IsBlockLowerTriangular)
    (hΦuw : Φuw.IsBlockLowerTriangular) (hΦue : Φue.IsBlockLowerTriangular)
    (hleft : SlsPhiLeftEq M ZB Φxw Φxe Φuw Φue) :
    (slsFeedbackGain Φxw Φxe Φuw Φue).IsBlockLowerTriangular := by
  have hinv := isBlockLowerTriangular_Φxw_inv_of_slsPhiLeftEq hM hZB hΦxw hΦuw hleft
  rw [slsFeedbackGain_def, sub_eq_add_neg]
  exact hΦue.add (((hΦuw.mul hinv).mul hΦxe).neg)

/-- Forward closed-loop realization: `δx := Φxw *ᵥ δw + Φxe *ᵥ δe` and
`δu := Φuw *ᵥ δw + Φue *ᵥ δe` solve both `M *ᵥ δx - ZB *ᵥ δu = δw` and
`δu = slsFeedbackGain Φxw Φxe Φuw Φue *ᵥ (ZC *ᵥ δx + δe)`. -/
theorem sls_closedLoop_realization_forward [Fintype nq] [Fintype nu] [Fintype ny]
    [DecidableEq nq] [CommRing R]
    {M : Matrix (Fin N × nq) (Fin N × nq) R} {ZB : Matrix (Fin N × nq) (Fin N × nu) R}
    {ZC : Matrix (Fin N × ny) (Fin N × nq) R}
    {Φxw : Matrix (Fin N × nq) (Fin N × nq) R} {Φxe : Matrix (Fin N × nq) (Fin N × ny) R}
    {Φuw : Matrix (Fin N × nu) (Fin N × nq) R} {Φue : Matrix (Fin N × nu) (Fin N × ny) R}
    (hM : (1 - M).IsStrictBlockLowerTriangular) (hZB : ZB.IsStrictBlockLowerTriangular)
    (hΦxw : Φxw.IsBlockLowerTriangular) (hΦuw : Φuw.IsBlockLowerTriangular)
    (hfeas : SlsPhiFeasible M ZB ZC Φxw Φxe Φuw Φue)
    (δw : Fin N × nq → R) (δe : Fin N × ny → R) :
    let δx := Φxw *ᵥ δw + Φxe *ᵥ δe
    let δu := Φuw *ᵥ δw + Φue *ᵥ δe
    M *ᵥ δx - ZB *ᵥ δu = δw ∧
      δu = slsFeedbackGain Φxw Φxe Φuw Φue *ᵥ (ZC *ᵥ δx + δe) := by
  intro δx δu
  obtain ⟨⟨hl1, hl2⟩, ⟨hr1, hr2⟩⟩ := hfeas
  have hunit := isUnit_Φxw_of_slsPhiLeftEq hM hZB hΦxw hΦuw ⟨hl1, hl2⟩
  have hinv_mul : Φxw⁻¹ * Φxw = 1 :=
    Matrix.nonsing_inv_mul Φxw ((Matrix.isUnit_iff_isUnit_det Φxw).mp hunit)
  have hplant : M *ᵥ δx - ZB *ᵥ δu = δw := by
    calc M *ᵥ δx - ZB *ᵥ δu
        = (M * Φxw - ZB * Φuw) *ᵥ δw + (M * Φxe - ZB * Φue) *ᵥ δe := by
            simp only [δx, δu, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.sub_mulVec]; abel
      _ = 1 *ᵥ δw + 0 *ᵥ δe := by rw [hl1, hl2]
      _ = δw := by simp
  set K := slsFeedbackGain Φxw Φxe Φuw Φue
  have hΦueZC : Φue * ZC = Φuw * M := (sub_eq_zero.mp hr2).symm
  have hΦxeZC : Φxe * ZC = Φxw * M - 1 := by
    calc Φxe * ZC = Φxw * M - (Φxw * M - Φxe * ZC) := by abel
      _ = Φxw * M - 1 := by rw [hr1]
  have hKZCΦxw : K * ZC * Φxw = Φuw := by
    calc K * ZC * Φxw = Φue * ZC * Φxw - Φuw * Φxw⁻¹ * (Φxe * ZC) * Φxw := by
            simp only [K, slsFeedbackGain_def, Matrix.sub_mul, Matrix.mul_assoc]
      _ = Φuw * M * Φxw - Φuw * Φxw⁻¹ * (Φxw * M - 1) * Φxw := by rw [hΦueZC, hΦxeZC]
      _ = Φuw * M * Φxw - Φuw * (Φxw⁻¹ * Φxw) * M * Φxw + Φuw * (Φxw⁻¹ * Φxw) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
      _ = Φuw := by rw [hinv_mul, Matrix.mul_one]; abel
  have hKZCΦxe : K * ZC * Φxe + K = Φue := by
    calc K * ZC * Φxe + K
        = Φue * ZC * Φxe - Φuw * Φxw⁻¹ * (Φxe * ZC) * Φxe + Φue - Φuw * Φxw⁻¹ * Φxe := by
            simp only [K, slsFeedbackGain_def, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = Φuw * M * Φxe - Φuw * Φxw⁻¹ * (Φxw * M - 1) * Φxe + Φue - Φuw * Φxw⁻¹ * Φxe := by
            rw [hΦueZC, hΦxeZC]
      _ = Φuw * M * Φxe - Φuw * (Φxw⁻¹ * Φxw) * M * Φxe +
            Φuw * Φxw⁻¹ * Φxe + Φue - Φuw * Φxw⁻¹ * Φxe := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
      _ = Φue := by rw [hinv_mul, Matrix.mul_one]; abel
  have hctrl : K *ᵥ (ZC *ᵥ δx + δe) = δu := by
    calc K *ᵥ (ZC *ᵥ δx + δe)
        = (K * ZC * Φxw) *ᵥ δw + (K * ZC * Φxe + K) *ᵥ δe := by
            simp only [δx, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.add_mulVec,
              Matrix.mul_assoc]; abel
      _ = Φuw *ᵥ δw + Φue *ᵥ δe := by rw [hKZCΦxw, hKZCΦxe]
  exact ⟨hplant, hctrl.symm⟩

/-- Exact bidirectional equivalence between the closed-loop equations (`M *ᵥ δx - ZB *ᵥ δu = δw`
and `δu = slsFeedbackGain Φxw Φxe Φuw Φue *ᵥ (ZC *ᵥ δx + δe)`) and the closed-loop SLS
responses `δx = Φxw *ᵥ δw + Φxe *ᵥ δe`, `δu = Φuw *ᵥ δw + Φue *ᵥ δe`. -/
theorem sls_closedLoop_realization [Fintype nq] [Fintype nu] [Fintype ny] [DecidableEq nq]
    [CommRing R]
    {M : Matrix (Fin N × nq) (Fin N × nq) R} {ZB : Matrix (Fin N × nq) (Fin N × nu) R}
    {ZC : Matrix (Fin N × ny) (Fin N × nq) R}
    {Φxw : Matrix (Fin N × nq) (Fin N × nq) R} {Φxe : Matrix (Fin N × nq) (Fin N × ny) R}
    {Φuw : Matrix (Fin N × nu) (Fin N × nq) R} {Φue : Matrix (Fin N × nu) (Fin N × ny) R}
    (hM : (1 - M).IsStrictBlockLowerTriangular) (hZB : ZB.IsStrictBlockLowerTriangular)
    (hZC : ZC.IsStrictBlockLowerTriangular)
    (hΦxw : Φxw.IsBlockLowerTriangular) (hΦxe : Φxe.IsBlockLowerTriangular)
    (hΦuw : Φuw.IsBlockLowerTriangular) (hΦue : Φue.IsBlockLowerTriangular)
    (hfeas : SlsPhiFeasible M ZB ZC Φxw Φxe Φuw Φue)
    (δx : Fin N × nq → R) (δu : Fin N × nu → R) (δw : Fin N × nq → R) (δe : Fin N × ny → R) :
    (M *ᵥ δx - ZB *ᵥ δu = δw ∧
        δu = slsFeedbackGain Φxw Φxe Φuw Φue *ᵥ (ZC *ᵥ δx + δe)) ↔
      (δx = Φxw *ᵥ δw + Φxe *ᵥ δe ∧ δu = Φuw *ᵥ δw + Φue *ᵥ δe) := by
  constructor
  · rintro ⟨hplant, hctrl⟩
    set K := slsFeedbackGain Φxw Φxe Φuw Φue
    have hK := isBlockLowerTriangular_slsFeedbackGain hM hZB hΦxw hΦxe hΦuw hΦue hfeas.1
    obtain ⟨hplant₀, hctrl₀⟩ :=
      sls_closedLoop_realization_forward hM hZB hΦxw hΦuw hfeas δw δe
    set Δx := δx - (Φxw *ᵥ δw + Φxe *ᵥ δe)
    set Δu := δu - (Φuw *ᵥ δw + Φue *ᵥ δe)
    have hΔplant : M *ᵥ Δx - ZB *ᵥ Δu = 0 := by
      calc M *ᵥ Δx - ZB *ᵥ Δu
          = (M *ᵥ δx - ZB *ᵥ δu) -
              (M *ᵥ (Φxw *ᵥ δw + Φxe *ᵥ δe) - ZB *ᵥ (Φuw *ᵥ δw + Φue *ᵥ δe)) := by
              simp only [Δx, Δu, Matrix.mulVec_sub]; abel
        _ = 0 := by rw [hplant, hplant₀, sub_self]
    have hΔctrl : Δu = (K * ZC) *ᵥ Δx := by
      calc Δu = K *ᵥ (ZC *ᵥ δx + δe) - K *ᵥ (ZC *ᵥ (Φxw *ᵥ δw + Φxe *ᵥ δe) + δe) := by
              rw [← hctrl, ← hctrl₀]
        _ = K *ᵥ (ZC *ᵥ δx - ZC *ᵥ (Φxw *ᵥ δw + Φxe *ᵥ δe)) := by
              rw [← Matrix.mulVec_sub]; congr 1; abel
        _ = (K * ZC) *ᵥ Δx := by rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have hΔsys : (M - ZB * (K * ZC)) *ᵥ Δx = 0 := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← hΔctrl, hΔplant]
    have hstrict : (1 - (M - ZB * (K * ZC))).IsStrictBlockLowerTriangular := by
      rw [show 1 - (M - ZB * (K * ZC)) = (1 - M) + ZB * (K * ZC) by abel]
      exact hM.add (hZB.mul_left (hK.mul hZC.isBlockLowerTriangular))
    have hunit : IsUnit (M - ZB * (K * ZC)) := by
      rw [← sub_sub_cancel 1 (M - ZB * (K * ZC))]; exact hstrict.isUnit_one_sub
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hΔx0 : Δx = 0 := by
      calc Δx = 1 *ᵥ Δx := (Matrix.one_mulVec Δx).symm
        _ = ((M - ZB * (K * ZC))⁻¹ * (M - ZB * (K * ZC))) *ᵥ Δx := by
              rw [Matrix.nonsing_inv_mul _ hdet]
        _ = (M - ZB * (K * ZC))⁻¹ *ᵥ ((M - ZB * (K * ZC)) *ᵥ Δx) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hΔsys, Matrix.mulVec_zero]
    have hΔu0 : Δu = 0 := by rw [hΔctrl, hΔx0, Matrix.mulVec_zero]
    exact ⟨sub_eq_zero.mp hΔx0, sub_eq_zero.mp hΔu0⟩
  · rintro ⟨rfl, rfl⟩
    exact sls_closedLoop_realization_forward hM hZB hΦxw hΦuw hfeas δw δe

end OutputFeedbackSLS

/-! ### 3. Stage-3 Decoupled Assembly -/

section Stage3Assembly

variable {N : ℕ} {nq nu ny R : Type*}

private lemma matrix_sum_mul {ι a b c R : Type*} [Fintype b] [Semiring R]
    (s : Finset ι) (A : ι → Matrix a b R) (B : Matrix b c R) :
    (∑ k ∈ s, A k) * B = ∑ k ∈ s, A k * B := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Stage-3 assembled response `Φxw = ΦbarX + ΦhatX - ΦbarX * M * ΦhatX`. -/
def assemblePhiXW [Fintype nq] [Ring R]
    (M ΦbarX ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R) :
    Matrix (Fin N × nq) (Fin N × nq) R :=
  ΦbarX + ΦhatX - ΦbarX * M * ΦhatX

lemma assemblePhiXW_def [Fintype nq] [Ring R]
    (M ΦbarX ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R) :
    assemblePhiXW M ΦbarX ΦhatX = ΦbarX + ΦhatX - ΦbarX * M * ΦhatX := rfl

@[simp, grind =]
lemma assemblePhiXW_apply [Fintype nq] [Ring R]
    (M ΦbarX ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R) (p q : Fin N × nq) :
    assemblePhiXW M ΦbarX ΦhatX p q = (ΦbarX + ΦhatX - ΦbarX * M * ΦhatX) p q := rfl

lemma blockAt_assemblePhiXW [Fintype nq] [Ring R]
    (M ΦbarX ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R) (t τ : Fin N) :
    blockAt (assemblePhiXW M ΦbarX ΦhatX) t τ =
      blockAt ΦbarX t τ + blockAt ΦhatX t τ -
        ∑ s₁ : Fin N, ∑ s₂ : Fin N, blockAt ΦbarX t s₁ * blockAt M s₁ s₂ * blockAt ΦhatX s₂ τ := by
  rw [assemblePhiXW_def, blockAt_sub, blockAt_add, blockAt_mul]
  congr 1; simp_rw [blockAt_mul, matrix_sum_mul]; exact Finset.sum_comm

/-- Stage-3 assembled response `Φuw = ΦbarU * (1 - M * ΦhatX)`. -/
def assemblePhiUW [Fintype nq] [DecidableEq nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R)
    (ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R) :
    Matrix (Fin N × nu) (Fin N × nq) R :=
  ΦbarU * (1 - M * ΦhatX)

lemma assemblePhiUW_def [Fintype nq] [DecidableEq nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R)
    (ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R) :
    assemblePhiUW M ΦbarU ΦhatX = ΦbarU * (1 - M * ΦhatX) := rfl

@[simp, grind =]
lemma assemblePhiUW_apply [Fintype nq] [DecidableEq nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R)
    (ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R) (p : Fin N × nu) (q : Fin N × nq) :
    assemblePhiUW M ΦbarU ΦhatX p q =
      ((ΦbarU * (1 - M * ΦhatX) : Matrix (Fin N × nu) (Fin N × nq) R) p q) := rfl

lemma blockAt_assemblePhiUW [Fintype nq] [DecidableEq nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R)
    (ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R) (t τ : Fin N) :
    blockAt (assemblePhiUW M ΦbarU ΦhatX) t τ =
      blockAt ΦbarU t τ -
        ∑ s₁ : Fin N, ∑ s₂ : Fin N, blockAt ΦbarU t s₁ * blockAt M s₁ s₂ * blockAt ΦhatX s₂ τ := by
  rw [assemblePhiUW_def, Matrix.mul_sub, Matrix.mul_one, blockAt_sub, ← Matrix.mul_assoc,
    blockAt_mul]
  congr 1; simp_rw [blockAt_mul, matrix_sum_mul]; exact Finset.sum_comm

/-- Stage-3 assembled response `Φxe = ΦhatY - ΦbarX * M * ΦhatY`. -/
def assemblePhiXE [Fintype nq] [Ring R]
    (M ΦbarX : Matrix (Fin N × nq) (Fin N × nq) R)
    (ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R) :
    Matrix (Fin N × nq) (Fin N × ny) R :=
  ΦhatY - ΦbarX * M * ΦhatY

lemma assemblePhiXE_def [Fintype nq] [Ring R]
    (M ΦbarX : Matrix (Fin N × nq) (Fin N × nq) R)
    (ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R) :
    assemblePhiXE M ΦbarX ΦhatY = ΦhatY - ΦbarX * M * ΦhatY := rfl

@[simp, grind =]
lemma assemblePhiXE_apply [Fintype nq] [Ring R]
    (M ΦbarX : Matrix (Fin N × nq) (Fin N × nq) R)
    (ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R) (p : Fin N × nq) (q : Fin N × ny) :
    assemblePhiXE M ΦbarX ΦhatY p q = (ΦhatY - ΦbarX * M * ΦhatY) p q := rfl

lemma blockAt_assemblePhiXE [Fintype nq] [Ring R]
    (M ΦbarX : Matrix (Fin N × nq) (Fin N × nq) R)
    (ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R) (t τ : Fin N) :
    blockAt (assemblePhiXE M ΦbarX ΦhatY) t τ =
      blockAt ΦhatY t τ -
        ∑ s₁ : Fin N, ∑ s₂ : Fin N, blockAt ΦbarX t s₁ * blockAt M s₁ s₂ * blockAt ΦhatY s₂ τ := by
  rw [assemblePhiXE_def, blockAt_sub, blockAt_mul]
  congr 1; simp_rw [blockAt_mul, matrix_sum_mul]; exact Finset.sum_comm

/-- Stage-3 assembled response `Φue = -(ΦbarU * M * ΦhatY)`. -/
def assemblePhiUE [Fintype nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R)
    (ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R) :
    Matrix (Fin N × nu) (Fin N × ny) R :=
  -(ΦbarU * M * ΦhatY)

lemma assemblePhiUE_def [Fintype nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R)
    (ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R) :
    assemblePhiUE M ΦbarU ΦhatY = -(ΦbarU * M * ΦhatY) := rfl

@[simp, grind =]
lemma assemblePhiUE_apply [Fintype nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R)
    (ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R) (p : Fin N × nu) (q : Fin N × ny) :
    assemblePhiUE M ΦbarU ΦhatY p q = (-(ΦbarU * M * ΦhatY)) p q := rfl

lemma blockAt_assemblePhiUE [Fintype nq] [Ring R]
    (M : Matrix (Fin N × nq) (Fin N × nq) R) (ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R)
    (ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R) (t τ : Fin N) :
    blockAt (assemblePhiUE M ΦbarU ΦhatY) t τ =
      -∑ s₁ : Fin N, ∑ s₂ : Fin N, blockAt ΦbarU t s₁ * blockAt M s₁ s₂ * blockAt ΦhatY s₂ τ := by
  rw [assemblePhiUE_def, blockAt_neg, blockAt_mul]
  congr 1; simp_rw [blockAt_mul, matrix_sum_mul]; exact Finset.sum_comm

/-- Stage-3 assembled matrices satisfy `SlsPhiLeftEq` whenever `M * ΦbarX - ZB * ΦbarU = 1`. -/
theorem slsPhiLeftEq_assemble [Fintype nq] [Fintype nu] [DecidableEq nq] [Ring R]
    {M : Matrix (Fin N × nq) (Fin N × nq) R} {ZB : Matrix (Fin N × nq) (Fin N × nu) R}
    {ΦbarX ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R}
    {ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R}
    {ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R}
    (hbar : M * ΦbarX - ZB * ΦbarU = 1) :
    SlsPhiLeftEq M ZB (assemblePhiXW M ΦbarX ΦhatX) (assemblePhiXE M ΦbarX ΦhatY)
      (assemblePhiUW M ΦbarU ΦhatX) (assemblePhiUE M ΦbarU ΦhatY) := by
  rw [slsPhiLeftEq_iff]
  constructor
  · calc M * assemblePhiXW M ΦbarX ΦhatX - ZB * assemblePhiUW M ΦbarU ΦhatX
        = (M * ΦbarX - ZB * ΦbarU) * (1 - M * ΦhatX) + M * ΦhatX := by
            simp only [assemblePhiXW_def, assemblePhiUW_def, Matrix.mul_add, Matrix.mul_sub,
              Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
      _ = 1 * (1 - M * ΦhatX) + M * ΦhatX := by rw [hbar]
      _ = 1 := by rw [Matrix.one_mul]; abel
  · calc M * assemblePhiXE M ΦbarX ΦhatY - ZB * assemblePhiUE M ΦbarU ΦhatY
        = M * ΦhatY - (M * ΦbarX - ZB * ΦbarU) * (M * ΦhatY) := by
            simp only [assemblePhiXE_def, assemblePhiUE_def, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_neg, Matrix.mul_assoc]; abel
      _ = M * ΦhatY - (1 : Matrix (Fin N × nq) (Fin N × nq) R) * (M * ΦhatY) := by rw [hbar]
      _ = 0 := by rw [Matrix.one_mul, sub_self]

/-- Stage-3 assembled matrices satisfy `SlsPhiRightEq` whenever `ΦhatX * M - ΦhatY * ZC = 1`. -/
theorem slsPhiRightEq_assemble [Fintype nq] [Fintype ny] [DecidableEq nq] [Ring R]
    {M : Matrix (Fin N × nq) (Fin N × nq) R} {ZC : Matrix (Fin N × ny) (Fin N × nq) R}
    {ΦbarX ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R}
    {ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R}
    {ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R}
    (hhat : ΦhatX * M - ΦhatY * ZC = 1) :
    SlsPhiRightEq M ZC (assemblePhiXW M ΦbarX ΦhatX) (assemblePhiXE M ΦbarX ΦhatY)
      (assemblePhiUW M ΦbarU ΦhatX) (assemblePhiUE M ΦbarU ΦhatY) := by
  rw [slsPhiRightEq_iff]
  constructor
  · calc assemblePhiXW M ΦbarX ΦhatX * M - assemblePhiXE M ΦbarX ΦhatY * ZC
        = (ΦbarX * M) * (1 - (ΦhatX * M - ΦhatY * ZC)) + (ΦhatX * M - ΦhatY * ZC) := by
            simp only [assemblePhiXW_def, assemblePhiXE_def, Matrix.add_mul, Matrix.sub_mul,
              Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel
      _ = (ΦbarX * M) * (1 - 1) + 1 := by rw [hhat]
      _ = 1 := by simp
  · calc assemblePhiUW M ΦbarU ΦhatX * M - assemblePhiUE M ΦbarU ΦhatY * ZC
        = (ΦbarU * M) * (1 - (ΦhatX * M - ΦhatY * ZC)) := by
            simp only [assemblePhiUW_def, assemblePhiUE_def, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc]; abel
      _ = (ΦbarU * M) * (1 - (1 : Matrix (Fin N × nq) (Fin N × nq) R)) := by rw [hhat]
      _ = 0 := by simp

/-- Stage-3 assembly yields full `SlsPhiFeasible` from state-feedback and observer feasibility. -/
theorem slsPhiFeasible_assemble [Fintype nq] [Fintype nu] [Fintype ny] [DecidableEq nq] [Ring R]
    {M : Matrix (Fin N × nq) (Fin N × nq) R} {ZB : Matrix (Fin N × nq) (Fin N × nu) R}
    {ZC : Matrix (Fin N × ny) (Fin N × nq) R}
    {ΦbarX ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R}
    {ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R}
    {ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R}
    (hbar : M * ΦbarX - ZB * ΦbarU = 1) (hhat : ΦhatX * M - ΦhatY * ZC = 1) :
    SlsPhiFeasible M ZB ZC (assemblePhiXW M ΦbarX ΦhatX) (assemblePhiXE M ΦbarX ΦhatY)
      (assemblePhiUW M ΦbarU ΦhatX) (assemblePhiUE M ΦbarU ΦhatY) :=
  ⟨slsPhiLeftEq_assemble hbar, slsPhiRightEq_assemble hhat⟩

theorem isBlockLowerTriangular_assemblePhiXW [Fintype nq] [Ring R]
    {M ΦbarX ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R}
    (hM : M.IsBlockLowerTriangular) (hΦbarX : ΦbarX.IsBlockLowerTriangular)
    (hΦhatX : ΦhatX.IsBlockLowerTriangular) :
    (assemblePhiXW M ΦbarX ΦhatX).IsBlockLowerTriangular := by
  rw [assemblePhiXW_def, sub_eq_add_neg]
  exact (hΦbarX.add hΦhatX).add (((hΦbarX.mul hM).mul hΦhatX).neg)

theorem isBlockLowerTriangular_assemblePhiUW [Fintype nq] [DecidableEq nq] [Ring R]
    {M ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R}
    {ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R}
    (hM : M.IsBlockLowerTriangular) (hΦbarU : ΦbarU.IsBlockLowerTriangular)
    (hΦhatX : ΦhatX.IsBlockLowerTriangular) :
    (assemblePhiUW M ΦbarU ΦhatX).IsBlockLowerTriangular := by
  rw [assemblePhiUW_def, sub_eq_add_neg]
  exact hΦbarU.mul (Matrix.isBlockLowerTriangular_one.add ((hM.mul hΦhatX).neg))

theorem isBlockLowerTriangular_assemblePhiXE [Fintype nq] [Ring R]
    {M ΦbarX : Matrix (Fin N × nq) (Fin N × nq) R}
    {ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R}
    (hM : M.IsBlockLowerTriangular) (hΦbarX : ΦbarX.IsBlockLowerTriangular)
    (hΦhatY : ΦhatY.IsBlockLowerTriangular) :
    (assemblePhiXE M ΦbarX ΦhatY).IsBlockLowerTriangular := by
  rw [assemblePhiXE_def, sub_eq_add_neg]
  exact hΦhatY.add (((hΦbarX.mul hM).mul hΦhatY).neg)

theorem isBlockLowerTriangular_assemblePhiUE [Fintype nq] [Ring R]
    {M : Matrix (Fin N × nq) (Fin N × nq) R}
    {ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R}
    {ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R}
    (hM : M.IsBlockLowerTriangular) (hΦbarU : ΦbarU.IsBlockLowerTriangular)
    (hΦhatY : ΦhatY.IsBlockLowerTriangular) :
    (assemblePhiUE M ΦbarU ΦhatY).IsBlockLowerTriangular := by
  rw [assemblePhiUE_def]; exact ((hΦbarU.mul hM).mul hΦhatY).neg

/-- All four Stage-3 assembled blocks are block lower triangular whenever `M`, `ΦbarX`, `ΦbarU`,
`ΦhatX`, and `ΦhatY` are block lower triangular. -/
theorem isBlockLowerTriangular_assemble [Fintype nq] [DecidableEq nq] [Ring R]
    {M ΦbarX ΦhatX : Matrix (Fin N × nq) (Fin N × nq) R}
    {ΦbarU : Matrix (Fin N × nu) (Fin N × nq) R}
    {ΦhatY : Matrix (Fin N × nq) (Fin N × ny) R}
    (hM : M.IsBlockLowerTriangular) (hΦbarX : ΦbarX.IsBlockLowerTriangular)
    (hΦbarU : ΦbarU.IsBlockLowerTriangular) (hΦhatX : ΦhatX.IsBlockLowerTriangular)
    (hΦhatY : ΦhatY.IsBlockLowerTriangular) :
    (assemblePhiXW M ΦbarX ΦhatX).IsBlockLowerTriangular ∧
      (assemblePhiXE M ΦbarX ΦhatY).IsBlockLowerTriangular ∧
      (assemblePhiUW M ΦbarU ΦhatX).IsBlockLowerTriangular ∧
      (assemblePhiUE M ΦbarU ΦhatY).IsBlockLowerTriangular :=
  ⟨isBlockLowerTriangular_assemblePhiXW hM hΦbarX hΦhatX,
   isBlockLowerTriangular_assemblePhiXE hM hΦbarX hΦhatY,
   isBlockLowerTriangular_assemblePhiUW hM hΦbarU hΦhatX,
   isBlockLowerTriangular_assemblePhiUE hM hΦbarU hΦhatY⟩

end Stage3Assembly

end Papers.arxiv_2606_14188
