module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Problem Setup, Trajectory Blocks, Compatibility Sets, and Lyapunov Certificates

This module sets up the finite-horizon discrete-time linear system blocks, Euclidean/Frobenius
norms, exact and measured compatibility sets, and common quadratic Lyapunov stability certificates
from Section 2 of Peregudin and Dinh (`arXiv:2610.02187v1`).

## Main declarations

- `l2VecNorm`, `l2VecNormC`, `frobeniusNorm`, `colVec`, `prevBlock`, `nextBlock`, `stateTrajMat`:
  Euclidean vector norms, Frobenius matrix norm, column views, shifted block extractors, and
  zero-start trajectory matrices.
- `compatibilitySet`, `algCompatibilitySet`, `compatibilitySet_zero_eq_algCompatibilitySet`: exact-
  and measured-state compatibility sets and their coincidence at zero sensor uncertainty.
- `IsCertificate`, `IsCertifiable`, `IsCertificate.mono_subset`, `isSchurStable_abs_trace_lt_card`:
  common quadratic Lyapunov stability certificates over compatible model sets and the trace bound
  for Schur-stable matrices.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Section 2 (`\label{sec:model}`, eqs. `\eqref{eq:system}`–`\eqref{eq:cq}`): `stateTrajMat`,
  `compatibilitySet`, `algCompatibilitySet`, `IsCertificate`, `IsCertifiable`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Euclidean Vector Norms, Frobenius Norm, and Matrix Block Helpers -/

section NormsAndBlocks

/-- Euclidean `ℓ²` norm of a real vector `v : k → ℝ`. -/
def l2VecNorm {k : Type*} [Fintype k] (v : k → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖

lemma l2VecNorm_def {k : Type*} [Fintype k] (v : k → ℝ) :
    l2VecNorm v = ‖WithLp.toLp 2 v‖ := by rfl

lemma l2VecNorm_nonneg {k : Type*} [Fintype k] (v : k → ℝ) : 0 ≤ l2VecNorm v :=
  norm_nonneg _

lemma l2VecNorm_sq {k : Type*} [Fintype k] (v : k → ℝ) :
    l2VecNorm v ^ 2 = ∑ i : k, v i ^ 2 := by
  rw [l2VecNorm_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma l2VecNorm_sq_eq_dotProduct {k : Type*} [Fintype k] (v : k → ℝ) :
    l2VecNorm v ^ 2 = v ⬝ᵥ v := by
  rw [l2VecNorm_sq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ sq (v i)

@[simp] lemma l2VecNorm_zero {k : Type*} [Fintype k] : l2VecNorm (0 : k → ℝ) = 0 := by
  simp [l2VecNorm_def]

@[simp] lemma l2VecNorm_neg {k : Type*} [Fintype k] (v : k → ℝ) :
    l2VecNorm (-v) = l2VecNorm v := by
  simp [l2VecNorm_def]

@[simp] lemma l2VecNorm_smul {k : Type*} [Fintype k] (c : ℝ) (v : k → ℝ) :
    l2VecNorm (c • v) = |c| * l2VecNorm v := by
  simp [l2VecNorm_def, norm_smul]

lemma l2VecNorm_eq_zero_iff {k : Type*} [Fintype k] (v : k → ℝ) :
    l2VecNorm v = 0 ↔ v = 0 := by
  rw [l2VecNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by simp [h]⟩

lemma l2VecNorm_mulVec_le {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (M : Matrix a b ℝ) (v : b → ℝ) :
    l2VecNorm (M *ᵥ v) ≤ ‖M‖ * l2VecNorm v := by
  classical
  have h := M.l2_opNorm_mulVec (WithLp.toLp 2 v)
  rw [l2VecNorm_def, l2VecNorm_def]
  exact h

lemma l2OpNorm_le_of_mulVec {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    {M : Matrix a b ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ b,
      ‖(EuclideanSpace.equiv a ℝ).symm (M *ᵥ x.ofLp)‖ ≤ C * ‖x‖) :
    ‖M‖ ≤ C := by
  classical
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ h x

/-- Euclidean `ℓ²` norm of a complex vector `v : k → ℂ`. -/
def l2VecNormC {k : Type*} [Fintype k] (v : k → ℂ) : ℝ :=
  ‖WithLp.toLp 2 v‖

lemma l2VecNormC_def {k : Type*} [Fintype k] (v : k → ℂ) :
    l2VecNormC v = ‖WithLp.toLp 2 v‖ := by rfl

lemma l2VecNormC_nonneg {k : Type*} [Fintype k] (v : k → ℂ) : 0 ≤ l2VecNormC v :=
  norm_nonneg _

lemma l2VecNormC_sq {k : Type*} [Fintype k] (v : k → ℂ) :
    l2VecNormC v ^ 2 = ∑ i : k, ‖v i‖ ^ 2 := by
  rw [l2VecNormC_def, EuclideanSpace.norm_sq_eq]

/-- Frobenius norm `‖M‖_F = √(∑ i j, M i j ^ 2)` of a real matrix `M`. -/
def frobeniusNorm {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℝ) : ℝ :=
  Real.sqrt (∑ i : a, ∑ j : b, M i j ^ 2)

lemma frobeniusNorm_def {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℝ) :
    frobeniusNorm M = Real.sqrt (∑ i : a, ∑ j : b, M i j ^ 2) := by rfl

lemma frobeniusNorm_nonneg {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℝ) :
    0 ≤ frobeniusNorm M :=
  Real.sqrt_nonneg _

lemma frobeniusNorm_sq {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℝ) :
    frobeniusNorm M ^ 2 = ∑ i : a, ∑ j : b, M i j ^ 2 := by
  rw [frobeniusNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma l2OpNorm_le_frobeniusNorm {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (M : Matrix a b ℝ) :
    ‖M‖ ≤ frobeniusNorm M := by
  classical
  refine l2OpNorm_le_of_mulVec (frobeniusNorm_nonneg M) fun x ↦ ?_
  have hsq : ‖(EuclideanSpace.equiv a ℝ).symm (M *ᵥ x.ofLp)‖ ^ 2 ≤
      (frobeniusNorm M * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frobeniusNorm_sq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : a, ‖(M *ᵥ x.ofLp) i‖ ^ 2
        = ∑ i : a, (∑ j : b, M i j * x j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]; rfl
      _ ≤ ∑ i : a, (∑ j : b, M i j ^ 2) * (∑ j : b, x j ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ i : a, ∑ j : b, M i j ^ 2) * ∑ j : b, ‖x j‖ ^ 2 := by
          rw [← Finset.sum_mul]
          refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [Real.norm_eq_abs, sq_abs]
  have hnonneg : 0 ≤ frobeniusNorm M * ‖x‖ :=
    mul_nonneg (frobeniusNorm_nonneg M) (norm_nonneg x)
  exact le_of_pow_le_pow_left₀ two_ne_zero hnonneg hsq

/-- The `j`-th column vector of a matrix `M : Matrix a b ℝ`. -/
def colVec {a b : Type*} (M : Matrix a b ℝ) (j : b) : a → ℝ := fun i ↦ M i j

lemma colVec_def {a b : Type*} (M : Matrix a b ℝ) (j : b) :
    colVec M j = fun i ↦ M i j := by rfl

@[simp] lemma colVec_apply {a b : Type*} (M : Matrix a b ℝ) (j : b) (i : a) :
    colVec M j i = M i j := by rfl

/-- If every column of `U : Matrix (Fin m) (Fin T) ℝ` satisfies `‖u_t‖_∞ ≤ 1`, then its `ℓ²`
operator norm satisfies `‖U‖ ≤ √(m * T)`. -/
lemma l2OpNorm_le_sqrt_mul_of_col_supNorm_le_one {m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ)
    (hU : ∀ t : Fin T, ‖colVec U t‖ ≤ 1) :
    ‖U‖ ≤ Real.sqrt (m * T : ℝ) := by
  have hF : frobeniusNorm U ≤ Real.sqrt (m * T : ℝ) := by
    rw [frobeniusNorm_def]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin m, ∑ t : Fin T, U i t ^ 2
        ≤ ∑ _i : Fin m, ∑ _t : Fin T, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
          have hi : |U i t| ≤ 1 := (norm_le_pi_norm (colVec U t) i).trans (hU t)
          nlinarith [sq_abs (U i t), abs_nonneg (U i t)]
      _ = (m * T : ℝ) := by simp
  exact (l2OpNorm_le_frobeniusNorm U).trans hF

/-- The first `T` columns `[x_0 ... x_{T-1}]` of a `(T + 1)`-column state array. -/
def prevBlock {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) : Matrix (Fin n) (Fin T) ℝ :=
  X.submatrix id Fin.castSucc

lemma prevBlock_def {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    prevBlock X = X.submatrix id Fin.castSucc := by rfl

@[simp] lemma prevBlock_apply {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (i : Fin n)
    (t : Fin T) :
    prevBlock X i t = X i t.castSucc := by rfl

/-- The last `T` columns `[x_1 ... x_T]` of a `(T + 1)`-column state array. -/
def nextBlock {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) : Matrix (Fin n) (Fin T) ℝ :=
  X.submatrix id Fin.succ

lemma nextBlock_def {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    nextBlock X = X.submatrix id Fin.succ := by rfl

@[simp] lemma nextBlock_apply {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (i : Fin n)
    (t : Fin T) :
    nextBlock X i t = X i t.succ := by rfl

lemma prevBlock_add {n T : ℕ} (X Y : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    prevBlock (X + Y) = prevBlock X + prevBlock Y := by rfl

lemma nextBlock_add {n T : ℕ} (X Y : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    nextBlock (X + Y) = nextBlock X + nextBlock Y := by rfl

lemma l2OpNorm_prevBlock_le {n T : ℕ} (V : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    ‖prevBlock V‖ ≤ ‖V‖ := by
  refine l2OpNorm_le_of_mulVec (norm_nonneg V) fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin (T + 1)) := WithLp.toLp 2 fun s ↦
    if hs : s.1 < T then x ⟨s.1, hs⟩ else 0
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
    · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp [y]
    · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp [y]
  have hmul : prevBlock V *ᵥ x.ofLp = V *ᵥ y.ofLp := by
    ext i
    simp only [mulVec, dotProduct, prevBlock_apply, Fin.sum_univ_castSucc, y]
    simp
  have hle := V.l2_opNorm_mulVec y
  simpa only [hmul, hy_norm] using hle

lemma l2OpNorm_nextBlock_le {n T : ℕ} (V : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    ‖nextBlock V‖ ≤ ‖V‖ := by
  refine l2OpNorm_le_of_mulVec (norm_nonneg V) fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin (T + 1)) := WithLp.toLp 2 fun s ↦
    Fin.cases 0 (fun t ↦ x t) s
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
    · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [y]
    · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [y]
  have hmul : nextBlock V *ᵥ x.ofLp = V *ᵥ y.ofLp := by
    ext i
    simp only [mulVec, dotProduct, nextBlock_apply, Fin.sum_univ_succ, y]
    simp
  have hle := V.l2_opNorm_mulVec y
  simpa only [hmul, hy_norm] using hle

/-- The `(T + 1)`-column state trajectory matrix `[x_0 x_1 ... x_T]` generated from `x_0 = 0` by
`(A, B)`, input matrix `U`, and disturbance matrix `W`. -/
def stateTrajMat {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (W : Matrix (Fin n) (Fin T) ℝ) :
    Matrix (Fin n) (Fin (T + 1)) ℝ :=
  let seq : ℕ → Fin n → ℝ := Nat.rec 0 fun k xk ↦
    if hk : k < T then A *ᵥ xk + B *ᵥ colVec U ⟨k, hk⟩ + colVec W ⟨k, hk⟩ else xk
  Matrix.of fun i s ↦ seq s.1 i

lemma stateTrajMat_def {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (W : Matrix (Fin n) (Fin T) ℝ) :
    stateTrajMat A B U W =
      let seq : ℕ → Fin n → ℝ := Nat.rec 0 fun k xk ↦
        if hk : k < T then A *ᵥ xk + B *ᵥ colVec U ⟨k, hk⟩ + colVec W ⟨k, hk⟩ else xk
      Matrix.of fun i s ↦ seq s.1 i := by rfl

@[simp] lemma stateTrajMat_zero {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (W : Matrix (Fin n) (Fin T) ℝ) (i : Fin n) :
    stateTrajMat A B U W i 0 = 0 := by rfl

lemma stateTrajMat_col_succ {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (W : Matrix (Fin n) (Fin T) ℝ) (t : Fin T) :
    colVec (stateTrajMat A B U W) t.succ =
      A *ᵥ colVec (stateTrajMat A B U W) t.castSucc + B *ᵥ colVec U t + colVec W t := by
  ext i
  rw [colVec_apply, stateTrajMat_def]
  simp only [Matrix.of_apply, Fin.val_succ, t.isLt, ↓reduceDIte, Fin.eta]
  rfl

lemma nextBlock_stateTrajMat {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (W : Matrix (Fin n) (Fin T) ℝ) :
    nextBlock (stateTrajMat A B U W) =
      A * prevBlock (stateTrajMat A B U W) + B * U + W := by
  ext i t
  have h := congrFun (stateTrajMat_col_succ A B U W t) i
  simpa [nextBlock_apply, Matrix.add_apply, Matrix.mul_apply, mulVec, dotProduct, colVec_apply]
    using h

lemma colVec_stateTrajMat_zero_disturbance {n m T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (uSeq : ℕ → Fin m → ℝ) (hu : ∀ t : Fin T, uSeq t.1 = colVec U t) (s : Fin (T + 1)) :
    colVec (stateTrajMat A B U 0) s = Matrix.controlTrajectory A B 0 uSeq s.1 := by
  obtain ⟨k, hk⟩ := s
  induction k with
  | zero =>
    ext i
    simp
  | succ k ih =>
    let t : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hprev := ih (Nat.lt_trans t.isLt (Nat.lt_succ_self T))
    have hsucc := stateTrajMat_col_succ A B U 0 t
    have hw : colVec (0 : Matrix (Fin n) (Fin T) ℝ) t = 0 := by ext; simp [colVec_apply]
    rw [hw, add_zero] at hsucc
    change colVec (stateTrajMat A B U 0) t.succ =
      A *ᵥ Matrix.controlTrajectory A B 0 uSeq k + B *ᵥ uSeq k
    rw [hsucc, hu t]
    exact congrArg (fun x ↦ A *ᵥ x + B *ᵥ colVec U t) hprev

end NormsAndBlocks

/-! ### 2. Compatibility Sets and Quadratic Lyapunov Certificates -/

section CompatibilityAndCertificates

/-- Compatibility set `Σ_{δ_w, δ_v}(xTilde, U)` of pairs `(A', B')` explaining the `(T + 1)`-step
measured state sequence `xTilde` and input block `U` through states `x'_0 = 0`, process error
`‖W'‖ ≤ δ_w`, and sensor error `‖V'‖ ≤ δ_v`. -/
def compatibilitySet {n m T : ℕ} (δw δv : ℝ) (xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {p | ∃ (x' : Matrix (Fin n) (Fin (T + 1)) ℝ)
      (W' : Matrix (Fin n) (Fin T) ℝ) (V' : Matrix (Fin n) (Fin (T + 1)) ℝ),
    (∀ i : Fin n, x' i 0 = 0) ∧
    nextBlock x' = p.1 * prevBlock x' + p.2 * U + W' ∧
    xTilde = x' + V' ∧ ‖W'‖ ≤ δw ∧ ‖V'‖ ≤ δv}

lemma compatibilitySet_def {n m T : ℕ} (δw δv : ℝ)
    (xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    compatibilitySet δw δv xTilde U =
      {p | ∃ (x' : Matrix (Fin n) (Fin (T + 1)) ℝ)
          (W' : Matrix (Fin n) (Fin T) ℝ) (V' : Matrix (Fin n) (Fin (T + 1)) ℝ),
        (∀ i : Fin n, x' i 0 = 0) ∧
        nextBlock x' = p.1 * prevBlock x' + p.2 * U + W' ∧
        xTilde = x' + V' ∧ ‖W'‖ ≤ δw ∧ ‖V'‖ ≤ δv} := by rfl

lemma mem_compatibilitySet_iff {n m T : ℕ} {δw δv : ℝ}
    {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ} :
    p ∈ compatibilitySet δw δv xTilde U ↔
      ∃ (x' : Matrix (Fin n) (Fin (T + 1)) ℝ)
        (W' : Matrix (Fin n) (Fin T) ℝ) (V' : Matrix (Fin n) (Fin (T + 1)) ℝ),
        (∀ i : Fin n, x' i 0 = 0) ∧
        nextBlock x' = p.1 * prevBlock x' + p.2 * U + W' ∧
        xTilde = x' + V' ∧ ‖W'‖ ≤ δw ∧ ‖V'‖ ≤ δv := by
  rw [compatibilitySet_def]; rfl

lemma compatibilitySet_mono {n m T : ℕ} {δw₁ δw₂ δv₁ δv₂ : ℝ} (hw : δw₁ ≤ δw₂)
    (hv : δv₁ ≤ δv₂) (xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    compatibilitySet δw₁ δv₁ xTilde U ⊆ compatibilitySet δw₂ δv₂ xTilde U := by
  rintro p hp
  obtain ⟨x', W', V', h0, hdyn, hmeas, hW, hV⟩ := mem_compatibilitySet_iff.mp hp
  exact mem_compatibilitySet_iff.mpr ⟨x', W', V', h0, hdyn, hmeas, hW.trans hw, hV.trans hv⟩

/-- Algebraic compatibility set `Σ_{δ_w}(X, Y, U) = {(A', B') | ‖Y - A' X - B' U‖ ≤ δ_w}` for
arbitrary matrices `X, Y, U` (which need not arise from one shifted state sequence). -/
def algCompatibilitySet {n m T : ℕ} (δw : ℝ) (X Y : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {p | ‖Y - p.1 * X - p.2 * U‖ ≤ δw}

lemma algCompatibilitySet_def {n m T : ℕ} (δw : ℝ) (X Y : Matrix (Fin n) (Fin T) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    algCompatibilitySet δw X Y U = {p | ‖Y - p.1 * X - p.2 * U‖ ≤ δw} := by rfl

@[simp] lemma mem_algCompatibilitySet_iff {n m T : ℕ} {δw : ℝ}
    {X Y : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ} :
    p ∈ algCompatibilitySet δw X Y U ↔ ‖Y - p.1 * X - p.2 * U‖ ≤ δw := by
  rw [algCompatibilitySet_def]; rfl

lemma compatibilitySet_zero_eq_algCompatibilitySet {n m T : ℕ} (δw : ℝ)
    {x : Matrix (Fin n) (Fin (T + 1)) ℝ} (hx0 : ∀ i : Fin n, x i 0 = 0)
    (U : Matrix (Fin m) (Fin T) ℝ) :
    compatibilitySet δw 0 x U = algCompatibilitySet δw (prevBlock x) (nextBlock x) U := by
  ext ⟨A', B'⟩
  constructor
  · intro hmem
    obtain ⟨x', W', V', _, hdyn, hmeas, hW, hV⟩ := mem_compatibilitySet_iff.mp hmem
    have hV0 : V' = 0 := norm_le_zero_iff.mp hV
    rw [hV0, add_zero] at hmeas
    have hW_eq : nextBlock x - A' * prevBlock x - B' * U = W' := by
      rw [hmeas, hdyn]; abel
    rw [mem_algCompatibilitySet_iff, hW_eq]
    exact hW
  · intro hmem
    rw [mem_algCompatibilitySet_iff] at hmem
    refine mem_compatibilitySet_iff.mpr
      ⟨x, nextBlock x - A' * prevBlock x - B' * U, 0, hx0, ?_, (add_zero x).symm,
      hmem, by simp⟩
    abel

/-- `(K, P)` is a common quadratic Lyapunov certificate for a set `S` of `(A', B')` pairs if
`P ≻ 0` and `P - (A' + B' K)ᵀ P (A' + B' K) ≻ 0` for every `(A', B') ∈ S`. -/
def IsCertificate {n m : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ))
    (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.PosDef ∧ ∀ p ∈ S, (P - (p.1 + p.2 * K)ᵀ * P * (p.1 + p.2 * K)).PosDef

lemma isCertificate_def {n m : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ))
    (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsCertificate S K P =
      (P.PosDef ∧ ∀ p ∈ S, (P - (p.1 + p.2 * K)ᵀ * P * (p.1 + p.2 * K)).PosDef) := by rfl

lemma isCertificate_iff {n m : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} :
    IsCertificate S K P ↔
      P.PosDef ∧ ∀ p ∈ S, (P - (p.1 + p.2 * K)ᵀ * P * (p.1 + p.2 * K)).PosDef := by
  rw [isCertificate_def]

lemma IsCertificate.mono_subset {n m : ℕ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hsub : S₁ ⊆ S₂) (hcert : IsCertificate S₂ K P) : IsCertificate S₁ K P := by
  rw [isCertificate_iff] at hcert ⊢
  exact ⟨hcert.1, fun p hp ↦ hcert.2 p (hsub hp)⟩

lemma IsCertificate.isSchurStable {n m : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hcert : IsCertificate S K P) {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ}
    (hp : p ∈ S) :
    (p.1 + p.2 * K).IsSchurStable := by
  rw [isCertificate_iff] at hcert
  rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
  exact ⟨P, _, hcert.1, hcert.2 p hp, Matrix.steinLinearMap_apply _ _⟩

/-- For any nonempty index dimension `n`, every Schur-stable real `n × n` matrix `M` satisfies
`|tr M| < n`. -/
lemma isSchurStable_abs_trace_lt_card {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSchurStable) :
    |M.trace| < n := by
  let Mc : Matrix (Fin n) (Fin n) ℂ := M.map Complex.ofRealHom
  have hsplits : Mc.charpoly.Splits := IsAlgClosed.splits _
  have htr : (M.trace : ℂ) = Mc.charpoly.roots.sum := by
    have h1 : (M.trace : ℂ) = Mc.trace := by
      simp [Mc, Matrix.trace, Complex.ofRealHom_eq_coe]
    rw [h1, Matrix.trace_eq_sum_roots_charpoly_of_splits hsplits]
  have hcard : Mc.charpoly.roots.card = n := by
    rw [← hsplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hroot_lt : ∀ μ ∈ Mc.charpoly.roots, ‖μ‖ < 1 := fun μ hμ ↦ by
    have hmem : μ ∈ spectrum ℂ Mc :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ)
    exact Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hM μ hmem
  have hne : Mc.charpoly.roots ≠ 0 := by
    intro h0
    have hcard0 : Mc.charpoly.roots.card = 0 := by simp [h0]
    rw [hcard] at hcard0
    exact NeZero.ne n hcard0
  have hsum_lt : ‖Mc.charpoly.roots.sum‖ < (n : ℝ) := by
    calc ‖Mc.charpoly.roots.sum‖
        ≤ (Mc.charpoly.roots.map norm).sum := norm_multiset_sum_le _
      _ < (Mc.charpoly.roots.map fun _ ↦ (1 : ℝ)).sum := by
          refine Multiset.sum_lt_sum_of_nonempty ?_ fun μ hμ ↦ hroot_lt μ hμ
          simpa [Multiset.empty_eq_zero] using hne
      _ = n := by simp [hcard]
  rwa [← htr, Complex.norm_real, Real.norm_eq_abs] at hsum_lt

lemma not_isCertifiable_of_mem_one_zero {n m : ℕ} [NeZero n]
    {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h10 : ((1 : Matrix (Fin n) (Fin n) ℝ), (0 : Matrix (Fin n) (Fin m) ℝ)) ∈ S) :
    ∀ K P, ¬ IsCertificate S K P := by
  intro K P hcert
  have hschur :
      ((1 : Matrix (Fin n) (Fin n) ℝ) + (0 : Matrix (Fin n) (Fin m) ℝ) * K).IsSchurStable :=
    hcert.isSchurStable h10
  simp only [Matrix.zero_mul, add_zero] at hschur
  have hlt := isSchurStable_abs_trace_lt_card hschur
  have htr : ((1 : Matrix (Fin n) (Fin n) ℝ).trace) = n := by simp
  rw [htr, abs_of_nonneg (Nat.cast_nonneg n)] at hlt
  exact lt_irrefl _ hlt

/-- A compatibility set `S` is *certifiable* if it is nonempty and admits a common quadratic
Lyapunov certificate `(K, P)`. -/
def IsCertifiable {n m : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) : Prop :=
  S.Nonempty ∧ ∃ (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
    IsCertificate S K P

lemma isCertifiable_def {n m : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :
    IsCertifiable S = (S.Nonempty ∧ ∃ K P, IsCertificate S K P) := by rfl

lemma isCertifiable_iff {n m : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} :
    IsCertifiable S ↔ S.Nonempty ∧ ∃ K P, IsCertificate S K P := by
  rw [isCertifiable_def]

lemma IsCertifiable.mono_subset {n m : ℕ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hne : S₁.Nonempty) (hsub : S₁ ⊆ S₂) (hcert : IsCertifiable S₂) : IsCertifiable S₁ := by
  rw [isCertifiable_iff] at hcert ⊢
  let ⟨K, P, hKP⟩ := hcert.2
  exact ⟨hne, K, P, hKP.mono_subset hsub⟩

end CompatibilityAndCertificates

end Papers.arxiv_2610_02187
