module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toluwani Okunola, Mirjeta Pasha, Misha E.
   Kilmer, James G. Nagy, Eric de Sturler, "Nonlinear RMM-GKS for Large-Scale Dynamic and
   Streaming Inverse Problems with Uncertain Forward Operators", arXiv:2605.06336,
   https://arxiv.org/abs/2605.06336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin
import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Dynamic Forward and Spatio-Temporal Regularization Operators (`arXiv:2605.06336`)

Formalization of dynamic inverse-problem operators and temporal regularization structures from
Okunola, Pasha, Kilmer, Nagy, and de Sturler, *Nonlinear RMM-GKS for Large-Scale Dynamic and
Streaming Inverse Problems with Uncertain Forward Operators* (`arXiv:2605.06336`).

## Main declarations

- **Stacking**: `Papers.arxiv_2605_06336.frameSlice`,
  `Papers.arxiv_2605_06336.stackFrames`, `Papers.arxiv_2605_06336.norm_stackFrames_sq`,
  `Papers.arxiv_2605_06336.stackFrames_frameSlice`.
- **Dynamic forward**: `Papers.arxiv_2605_06336.dynForwardOp`,
  `Papers.arxiv_2605_06336.dynForwardOpVar`, `Papers.arxiv_2605_06336.dynForwardOp_const`,
  `Papers.arxiv_2605_06336.dynForwardOp_mulVec`,
  `Papers.arxiv_2605_06336.norm_dynForwardOp_sub_sq`,
  `Papers.arxiv_2605_06336.l2_opNorm_dynForwardOp_le`,
  `Papers.arxiv_2605_06336.l2_opNorm_one_kronecker_le`,
  `Papers.arxiv_2605_06336.contDiff_dynForwardOp`,
  `Papers.arxiv_2605_06336.fderiv_dynForwardOp`.
- **Discrete differences & ANISO-TV**: `Papers.arxiv_2605_06336.forwardDiffMatrix`,
  `Papers.arxiv_2605_06336.forwardDiffMatrix_mulVec`,
  `Papers.arxiv_2605_06336.l2_opNorm_forwardDiffMatrix_le`,
  `Papers.arxiv_2605_06336.spatialDiffOp`, `Papers.arxiv_2605_06336.anisoTVOp`,
  `Papers.arxiv_2605_06336.spaceTimeRegOp`, `Papers.arxiv_2605_06336.anisoTV_l1_eq_sum`,
  `Papers.arxiv_2605_06336.l2_opNorm_fromRows_le`,
  `Papers.arxiv_2605_06336.l2_opNorm_anisoTVOp_le`.
- **Optical flow**: `Papers.arxiv_2605_06336.ofFrameGradMatrix`,
  `Papers.arxiv_2605_06336.ofConstraintMatrix`, `Papers.arxiv_2605_06336.temporalDiffOp`,
  `Papers.arxiv_2605_06336.ofVelocityObj`, `Papers.arxiv_2605_06336.motionBidiagMatrix`,
  `Papers.arxiv_2605_06336.motionReverseColMatrix`,
  `Papers.arxiv_2605_06336.combinedMotionOp`, `Papers.arxiv_2605_06336.ofRegularizerOp`,
  `Papers.arxiv_2605_06336.motionBidiagMatrix_mulVec`,
  `Papers.arxiv_2605_06336.motionBidiagMatrix_one_eq_neg_diff`,
  `Papers.arxiv_2605_06336.posSemidef_dynMajorantHessian`,
  `Papers.arxiv_2605_06336.rayleigh_dynMajorantHessian_le_trace`.
- **Witness**: `Papers.arxiv_2605_06336.rot2`,
  `Papers.arxiv_2605_06336.dynOperators_fin_two_witness`.

## Source correspondence

Corresponds to `arxiv.tex`: Section 2.1–2.2 (`(184)`–`(187)`,
`\label{sec:preliminaries}`), Section 7.1 (`\label{sec:dyn_setup}`), Section 7.2.1
(`\label{sec:dyn_aniso}`, `\label{eq:D1}`), and Section 7.2.2 (`\label{sec:dyn_of}`,
`\label{eq:of_forward}`, `\label{eq:Theta_OF}`).

See `Papers/arxiv_2605_06336/README.md` (`## Formalization Notes`) for the orientation convention
of the reverse optical-flow matrix `motionReverseColMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2605_06336

/-! ### 1. Dynamic Image Stacking -/

section Stacking

open scoped RealInnerProductSpace

/-- Extract the `t`-th spatial frame from a stacked dynamic image vector. -/
def frameSlice {nt ns : ℕ} (u : EuclideanSpace ℝ (Fin nt × Fin ns)) (t : Fin nt) :
    EuclideanSpace ℝ (Fin ns) := WithLp.toLp 2 fun x : Fin ns ↦ u.ofLp (t, x)

theorem frameSlice_def {nt ns : ℕ} (u : EuclideanSpace ℝ (Fin nt × Fin ns)) (t : Fin nt) :
    frameSlice u t = WithLp.toLp 2 fun x : Fin ns ↦ u.ofLp (t, x) := rfl
@[simp, grind =] theorem frameSlice_apply {nt ns : ℕ} (u : EuclideanSpace ℝ (Fin nt × Fin ns))
    (t : Fin nt) (x : Fin ns) : frameSlice u t x = u (t, x) := rfl
@[simp, grind =] theorem frameSlice_zero {nt ns : ℕ} (t : Fin nt) :
    frameSlice (0 : EuclideanSpace ℝ (Fin nt × Fin ns)) t = 0 := by ext x; simp
@[simp, grind =] theorem frameSlice_add {nt ns : ℕ} (u v : EuclideanSpace ℝ (Fin nt × Fin ns))
    (t : Fin nt) : frameSlice (u + v) t = frameSlice u t + frameSlice v t := by ext x; simp
@[simp, grind =] theorem frameSlice_sub {nt ns : ℕ} (u v : EuclideanSpace ℝ (Fin nt × Fin ns))
    (t : Fin nt) : frameSlice (u - v) t = frameSlice u t - frameSlice v t := by ext x; simp
@[simp, grind =] theorem frameSlice_smul {nt ns : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin nt × Fin ns)) (t : Fin nt) :
    frameSlice (c • u) t = c • frameSlice u t := by ext x; simp

/-- Stack a time-indexed family of spatial frames into `EuclideanSpace ℝ (Fin nt × Fin ns)`. -/
def stackFrames {nt ns : ℕ} (u : Fin nt → EuclideanSpace ℝ (Fin ns)) :
    EuclideanSpace ℝ (Fin nt × Fin ns) :=
  WithLp.toLp 2 fun tx : Fin nt × Fin ns ↦ (u tx.1).ofLp tx.2

theorem stackFrames_def {nt ns : ℕ} (u : Fin nt → EuclideanSpace ℝ (Fin ns)) :
    stackFrames u = WithLp.toLp 2 fun tx : Fin nt × Fin ns ↦ (u tx.1).ofLp tx.2 := rfl
@[simp, grind =] theorem stackFrames_apply {nt ns : ℕ} (u : Fin nt → EuclideanSpace ℝ (Fin ns))
    (t : Fin nt) (x : Fin ns) : stackFrames u (t, x) = u t x := rfl
@[simp, grind =] theorem frameSlice_stackFrames {nt ns : ℕ}
    (u : Fin nt → EuclideanSpace ℝ (Fin ns)) (t : Fin nt) :
    frameSlice (stackFrames u) t = u t := by ext x; simp
@[simp, grind =] theorem stackFrames_frameSlice {nt ns : ℕ}
    (u : EuclideanSpace ℝ (Fin nt × Fin ns)) : stackFrames (frameSlice u) = u := by
  ext ⟨t, x⟩; simp

/-- Squared Euclidean norm of a stacked image sequence equals the sum of squared frame norms. -/
theorem norm_stackFrames_sq {nt ns : ℕ} (u : Fin nt → EuclideanSpace ℝ (Fin ns)) :
    ‖stackFrames u‖ ^ 2 = ∑ t, ‖u t‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ by simp

/-- Squared Euclidean norm of a dynamic vector decomposes as the sum of squared slice norms. -/
theorem norm_sq_eq_sum_frameSlice {nt ns : ℕ} (u : EuclideanSpace ℝ (Fin nt × Fin ns)) :
    ‖u‖ ^ 2 = ∑ t, ‖frameSlice u t‖ ^ 2 := by
  simpa only [stackFrames_frameSlice] using norm_stackFrames_sq (frameSlice u)

end Stacking

/-! ### 2. Block-Diagonal Dynamic Forward Operators -/

section DynForward

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-- Block-diagonal dynamic forward operator with uniform per-frame measurement dimension `ms`. -/
def dynForwardOp {nt ms ns : ℕ} (H_t : Fin nt → Matrix (Fin ms) (Fin ns) ℝ) :
    Matrix (Fin nt × Fin ms) (Fin nt × Fin ns) ℝ :=
  (Matrix.blockDiagonal H_t).submatrix Prod.swap Prod.swap

theorem dynForwardOp_def {nt ms ns : ℕ} (H_t : Fin nt → Matrix (Fin ms) (Fin ns) ℝ) :
    dynForwardOp H_t = (Matrix.blockDiagonal H_t).submatrix Prod.swap Prod.swap := rfl
@[simp, grind =] theorem dynForwardOp_apply {nt ms ns : ℕ}
    (H_t : Fin nt → Matrix (Fin ms) (Fin ns) ℝ) (t t' : Fin nt) (i : Fin ms) (j : Fin ns) :
    dynForwardOp H_t (t, i) (t', j) = if t = t' then H_t t i j else 0 := by
  simp [dynForwardOp, Matrix.blockDiagonal_apply]
@[simp, grind =] theorem dynForwardOp_add {nt ms ns : ℕ}
    (H₁ H₂ : Fin nt → Matrix (Fin ms) (Fin ns) ℝ) :
    dynForwardOp (H₁ + H₂) = dynForwardOp H₁ + dynForwardOp H₂ := by
  ext ⟨t, i⟩ ⟨t', j⟩; by_cases h : t = t' <;> simp [h]
@[simp, grind =] theorem dynForwardOp_smul {nt ms ns : ℕ} (c : ℝ)
    (H_t : Fin nt → Matrix (Fin ms) (Fin ns) ℝ) :
    dynForwardOp (c • H_t) = c • dynForwardOp H_t := by
  ext ⟨t, i⟩ ⟨t', j⟩; by_cases h : t = t' <;> simp [h]

/-- Block-diagonal dynamic forward operator with variable per-frame measurement counts `ms t`. -/
def dynForwardOpVar {nt ns : ℕ} (ms : Fin nt → ℕ)
    (H_t : ∀ t, Matrix (Fin (ms t)) (Fin ns) ℝ) :
    Matrix (Σ t, Fin (ms t)) (Fin nt × Fin ns) ℝ :=
  (Matrix.blockDiagonal' H_t).submatrix id (Equiv.sigmaEquivProd (Fin nt) (Fin ns)).symm

theorem dynForwardOpVar_def {nt ns : ℕ} (ms : Fin nt → ℕ)
    (H_t : ∀ t, Matrix (Fin (ms t)) (Fin ns) ℝ) :
    dynForwardOpVar ms H_t =
      (Matrix.blockDiagonal' H_t).submatrix id (Equiv.sigmaEquivProd (Fin nt) (Fin ns)).symm := rfl
@[simp, grind =] theorem dynForwardOpVar_apply {nt ns : ℕ} (ms : Fin nt → ℕ)
    (H_t : ∀ t, Matrix (Fin (ms t)) (Fin ns) ℝ) (t t' : Fin nt) (i : Fin (ms t)) (j : Fin ns) :
    dynForwardOpVar ms H_t ⟨t, i⟩ (t', j) = if t = t' then H_t t i j else 0 := by
  simp only [dynForwardOpVar, Matrix.submatrix_apply, id_eq,
    Equiv.sigmaEquivProd_symm_apply, Matrix.blockDiagonal'_apply]
  split_ifs <;> rfl

/-- When all frames share the same forward matrix `H`, `dynForwardOp` reduces to `I_{nt} ⊗ₖ H`. -/
theorem dynForwardOp_const {nt ms ns : ℕ} (H : Matrix (Fin ms) (Fin ns) ℝ) :
    dynForwardOp (fun _ : Fin nt ↦ H) = (1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ H := by
  ext ⟨t, i⟩ ⟨t', j⟩; by_cases h : t = t' <;> simp [h]

private lemma one_kronecker_eq_blockDiagSwap {o m n : Type*} [DecidableEq o]
    (H : Matrix m n ℝ) :
    (1 : Matrix o o ℝ) ⊗ₖ H =
      (Matrix.blockDiagonal fun _ : o ↦ H).submatrix Prod.swap Prod.swap := by
  ext ⟨t, i⟩ ⟨t', j⟩; by_cases h : t = t' <;> simp [Matrix.blockDiagonal_apply, h]

private lemma blockDiagSwap_mulVec {o m n : Type*} [Fintype o] [Fintype n] [DecidableEq o]
    (H_t : o → Matrix m n ℝ) (u : o × n → ℝ) (t : o) (i : m) :
    (((Matrix.blockDiagonal H_t).submatrix Prod.swap Prod.swap) *ᵥ u) (t, i) =
      (H_t t *ᵥ fun j ↦ u (t, j)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Prod.swap_prod_mk,
    Matrix.blockDiagonal_apply, ← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'; simp [Ne.symm ht']
  · exact fun h ↦ absurd (Finset.mem_univ t) h

/-- Framewise action of `dynForwardOp` on a vector. -/
theorem dynForwardOp_mulVec {nt ms ns : ℕ} (H_t : Fin nt → Matrix (Fin ms) (Fin ns) ℝ)
    (u : Fin nt × Fin ns → ℝ) (t : Fin nt) (i : Fin ms) :
    (dynForwardOp H_t *ᵥ u) (t, i) = (H_t t *ᵥ fun j ↦ u (t, j)) i :=
  blockDiagSwap_mulVec H_t u t i

/-- Framewise action of `dynForwardOpVar` on a vector. -/
theorem dynForwardOpVar_mulVec {nt ns : ℕ} (ms : Fin nt → ℕ)
    (H_t : ∀ t, Matrix (Fin (ms t)) (Fin ns) ℝ) (u : Fin nt × Fin ns → ℝ)
    (t : Fin nt) (i : Fin (ms t)) :
    (dynForwardOpVar ms H_t *ᵥ u) ⟨t, i⟩ = (H_t t *ᵥ fun j ↦ u (t, j)) i := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
    dynForwardOpVar_apply]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'; simp [Ne.symm ht']
  · exact fun h ↦ absurd (Finset.mem_univ t) h

/-- Slicing `(dynForwardOp H_t).toEuclideanLin u` at `t` applies `H_t t` to `frameSlice u t`. -/
@[simp, grind =] theorem frameSlice_toEuclideanLin_dynForwardOp {nt ms ns : ℕ}
    (H_t : Fin nt → Matrix (Fin ms) (Fin ns) ℝ)
    (u : EuclideanSpace ℝ (Fin nt × Fin ns)) (t : Fin nt) :
    frameSlice ((dynForwardOp H_t).toEuclideanLin u) t =
      (H_t t).toEuclideanLin (frameSlice u t) := by
  ext i; exact dynForwardOp_mulVec H_t u.ofLp t i

/-- Squared `ℓ²` data-fidelity misfit for `dynForwardOp` decomposes as per-frame misfits. -/
theorem norm_dynForwardOp_sub_sq {nt ms ns : ℕ} (H_t : Fin nt → Matrix (Fin ms) (Fin ns) ℝ)
    (u : EuclideanSpace ℝ (Fin nt × Fin ns)) (b : EuclideanSpace ℝ (Fin nt × Fin ms)) :
    ‖(dynForwardOp H_t).toEuclideanLin u - b‖ ^ 2 =
      ∑ t, ‖(H_t t).toEuclideanLin (frameSlice u t) - frameSlice b t‖ ^ 2 := by
  rw [norm_sq_eq_sum_frameSlice]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [frameSlice_sub, frameSlice_toEuclideanLin_dynForwardOp]

private lemma norm_toEuclideanLin_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  change ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap A) x‖ ≤ _
  rw [Matrix.l2_opNorm_def]
  exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap A).le_opNorm x

private lemma l2_opNorm_le_of_forall {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ n, ‖A.toEuclideanLin x‖ ≤ C * ‖x‖) : ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ hC h

private lemma l2_opNorm_prod_le_of_slices {o n m_row : Type*} [Fintype o] [Fintype n]
    [Fintype m_row] [DecidableEq o] [DecidableEq n] {m' : o → Type*} [∀ t, Fintype (m' t)]
    {A : Matrix m_row (o × n) ℝ} {H_t : ∀ t, Matrix (m' t) n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ t, ‖H_t t‖ ≤ C) (hsplit : ∀ x : EuclideanSpace ℝ (o × n), ‖A.toEuclideanLin x‖ ^ 2 =
      ∑ t : o, ‖(H_t t).toEuclideanLin (WithLp.toLp 2 fun j ↦ x (t, j))‖ ^ 2) : ‖A‖ ≤ C := by
  refine l2_opNorm_le_of_forall hC fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
  calc
    ‖A.toEuclideanLin x‖ ^ 2
        = ∑ t : o, ‖(H_t t).toEuclideanLin (WithLp.toLp 2 fun j ↦ x (t, j))‖ ^ 2 := hsplit x
    _ ≤ ∑ t : o, (C * ‖(WithLp.toLp 2 fun j ↦ x (t, j) : EuclideanSpace ℝ n)‖) ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((norm_toEuclideanLin_le_l2_opNorm (H_t t) _).trans
              (mul_le_mul_of_nonneg_right (hH t) (norm_nonneg _))) 2
    _ = (C * ‖x‖) ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq,
            ← Finset.univ_product_univ, Finset.sum_product]

private lemma l2_opNorm_blockDiagSwap_le {o m n : Type*} [Fintype o] [Fintype m] [Fintype n]
    [DecidableEq o] [DecidableEq n] {H_t : o → Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ t, ‖H_t t‖ ≤ C) : ‖(Matrix.blockDiagonal H_t).submatrix Prod.swap Prod.swap‖ ≤ C := by
  refine l2_opNorm_prod_le_of_slices hC hH fun x ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (((Matrix.blockDiagonal H_t).submatrix Prod.swap Prod.swap *ᵥ x.ofLp) (t, i)) ^ 2 = _
  rw [blockDiagSwap_mulVec]; rfl

/-- Uniform `ℓ²` operator-norm bound for `dynForwardOp` from per-frame bounds. -/
theorem l2_opNorm_dynForwardOp_le {nt ms ns : ℕ} {H_t : Fin nt → Matrix (Fin ms) (Fin ns) ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hH : ∀ t, ‖H_t t‖ ≤ C) : ‖dynForwardOp H_t‖ ≤ C :=
  l2_opNorm_blockDiagSwap_le hC hH

/-- Uniform `ℓ²` operator-norm bound for variable-block `dynForwardOpVar`. -/
theorem l2_opNorm_dynForwardOpVar_le {nt ns : ℕ} {ms : Fin nt → ℕ}
    {H_t : ∀ t, Matrix (Fin (ms t)) (Fin ns) ℝ} {C : ℝ} (hC : 0 ≤ C) (hH : ∀ t, ‖H_t t‖ ≤ C) :
    ‖dynForwardOpVar ms H_t‖ ≤ C := by
  refine l2_opNorm_prod_le_of_slices hC hH fun x ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((dynForwardOpVar ms H_t *ᵥ x.ofLp) ⟨t, i⟩) ^ 2 = _
  rw [dynForwardOpVar_mulVec]; rfl

private lemma l2_opNorm_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (A : Matrix m n ℝ) : ‖A.submatrix e₁ e₂‖ ≤ ‖A‖ := by
  refine l2_opNorm_le_of_forall (norm_nonneg A) fun x ↦ ?_
  let x' : EuclideanSpace ℝ n := WithLp.toLp 2 (x.ofLp ∘ e₂.symm)
  have hx' : ‖x'‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact e₂.symm.sum_comp fun j ↦ x j ^ 2
  have hact : ‖(A.submatrix e₁ e₂).toEuclideanLin x‖ = ‖A.toEuclideanLin x'‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← e₁.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_
      change (∑ j' : n', A (e₁ i) (e₂ j') * x j') = ∑ j : n, A (e₁ i) j * x' j
      rw [← e₂.sum_comp]; exact Finset.sum_congr rfl fun j' _ ↦ by simp [x']
  exact hact.trans_le ((norm_toEuclideanLin_le_l2_opNorm A x').trans (hx' ▸ le_rfl))

private lemma l2_opNorm_one_kronecker_type {o m n : Type*} [Fintype o] [Fintype m] [Fintype n]
    [DecidableEq o] [DecidableEq n] (H : Matrix m n ℝ) : ‖(1 : Matrix o o ℝ) ⊗ₖ H‖ ≤ ‖H‖ := by
  rw [one_kronecker_eq_blockDiagSwap]
  exact l2_opNorm_blockDiagSwap_le (norm_nonneg H) fun _ ↦ le_rfl

private lemma l2_opNorm_kronecker_one_type {o m n : Type*} [Fintype o] [Fintype m] [Fintype n]
    [DecidableEq o] [DecidableEq n] (H : Matrix m n ℝ) : ‖H ⊗ₖ (1 : Matrix o o ℝ)‖ ≤ ‖H‖ := by
  have heq : H ⊗ₖ (1 : Matrix o o ℝ) =
      ((1 : Matrix o o ℝ) ⊗ₖ H).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨i, t⟩ ⟨j, t'⟩; simp [Matrix.one_apply, mul_comm]
  rw [heq]; exact (l2_opNorm_submatrix_equiv _ _ _).trans (l2_opNorm_one_kronecker_type H)

/-- `ℓ²` operator norm of `I_{nt} ⊗ₖ H` is at most `‖H‖`. -/
theorem l2_opNorm_one_kronecker_le {nt ms ns : ℕ} (H : Matrix (Fin ms) (Fin ns) ℝ) :
    ‖(1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ H‖ ≤ ‖H‖ := l2_opNorm_one_kronecker_type H

/-- `ℓ²` operator norm of `H ⊗ₖ I_{nt}` is at most `‖H‖`. -/
theorem l2_opNorm_kronecker_one_le {nt ms ns : ℕ} (H : Matrix (Fin ms) (Fin ns) ℝ) :
    ‖H ⊗ₖ (1 : Matrix (Fin nt) (Fin nt) ℝ)‖ ≤ ‖H‖ := l2_opNorm_kronecker_one_type H

/-- Continuous linear map assembling framewise matrices into `dynForwardOp`. -/
noncomputable def dynForwardOpCLM (nt ms ns : ℕ) :
    (Fin nt → Matrix (Fin ms) (Fin ns) ℝ) →L[ℝ] Matrix (Fin nt × Fin ms) (Fin nt × Fin ns) ℝ :=
  LinearMap.mkContinuous
    { toFun := dynForwardOp, map_add' := dynForwardOp_add
      map_smul' := fun c F ↦ dynForwardOp_smul c F }
    1 fun F ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        l2_opNorm_dynForwardOp_le (norm_nonneg F) fun t ↦ norm_le_pi_norm F t

@[simp, grind =] theorem dynForwardOpCLM_apply {nt ms ns : ℕ}
    (F : Fin nt → Matrix (Fin ms) (Fin ns) ℝ) : dynForwardOpCLM nt ms ns F = dynForwardOp F := rfl

/-- If every frame operator `H_t t` is `C²` in `p`, then `p ↦ dynForwardOp (H_t · p)` is `C²`. -/
theorem contDiff_dynForwardOp {nt ms ns np : ℕ}
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    (hH : ∀ t, ContDiff ℝ 2 (H_t t)) : ContDiff ℝ 2 (fun p ↦ dynForwardOp (fun t ↦ H_t t p)) :=
  (dynForwardOpCLM nt ms ns).contDiff.comp (contDiff_pi.2 hH)

/-- Fréchet derivative of a parameter-dependent dynamic block-diagonal operator acts blockwise. -/
theorem fderiv_dynForwardOp {nt ms ns np : ℕ}
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    {p dp : EuclideanSpace ℝ (Fin np)} (hH : ∀ t, DifferentiableAt ℝ (H_t t) p) :
    fderiv ℝ (fun q ↦ dynForwardOp (fun t ↦ H_t t q)) p dp =
      dynForwardOp (fun t ↦ fderiv ℝ (H_t t) p dp) := by
  have hpi : HasFDerivAt (fun q t ↦ H_t t q)
      (ContinuousLinearMap.pi fun t ↦ fderiv ℝ (H_t t) p) p :=
    hasFDerivAt_pi.2 fun t ↦ (hH t).hasFDerivAt
  have hcomp : HasFDerivAt (fun q ↦ dynForwardOp (fun t ↦ H_t t q))
      ((dynForwardOpCLM nt ms ns).comp (ContinuousLinearMap.pi fun t ↦ fderiv ℝ (H_t t) p)) p :=
    (dynForwardOpCLM nt ms ns).hasFDerivAt.comp p hpi
  rw [hcomp.fderiv]; rfl

/-- Uniform directional derivative norm bound for `dynForwardOp`. -/
theorem l2_opNorm_fderiv_dynForwardOp_le {nt ms ns np : ℕ}
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    {p dp : EuclideanSpace ℝ (Fin np)} {C : ℝ} (hH : ∀ t, DifferentiableAt ℝ (H_t t) p)
    (hC : 0 ≤ C) (hbound : ∀ t, ‖fderiv ℝ (H_t t) p dp‖ ≤ C) :
    ‖fderiv ℝ (fun q ↦ dynForwardOp (fun t ↦ H_t t q)) p dp‖ ≤ C := by
  rw [fderiv_dynForwardOp hH]; exact l2_opNorm_dynForwardOp_le hC hbound

/-- Uniform second directional derivative norm bound for `dynForwardOp` from `C²` bounds. -/
theorem l2_opNorm_fderiv_fderiv_dynForwardOp_le {nt ms ns np : ℕ}
    {H_t : Fin nt → EuclideanSpace ℝ (Fin np) → Matrix (Fin ms) (Fin ns) ℝ}
    {p dp₁ dp₂ : EuclideanSpace ℝ (Fin np)} {C : ℝ} (hH : ∀ t, ContDiff ℝ 2 (H_t t))
    (hC : 0 ≤ C) (hbound : ∀ t, ‖fderiv ℝ (fun q ↦ fderiv ℝ (H_t t) q dp₁) p dp₂‖ ≤ C) :
    ‖fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ dynForwardOp (fun t ↦ H_t t r)) q dp₁) p dp₂‖ ≤ C := by
  have heq : (fun q ↦ fderiv ℝ (fun r ↦ dynForwardOp (fun t ↦ H_t t r)) q dp₁) =
      (fun q ↦ dynForwardOp (fun t ↦ fderiv ℝ (H_t t) q dp₁)) := by
    ext q i j; rw [fderiv_dynForwardOp (fun t ↦ (hH t).differentiable (by decide) q)]
  have hdiff : ∀ t, DifferentiableAt ℝ (fun q ↦ fderiv ℝ (H_t t) q dp₁) p := fun t ↦
    (((hH t).fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiable
      (by norm_num) p).clm_apply (differentiableAt_const dp₁)
  rw [heq, fderiv_dynForwardOp hdiff]; exact l2_opNorm_dynForwardOp_le hC hbound

end DynForward

/-! ### 3. Discrete Differences and ANISO-TV Operators -/

section DiscreteDiffAndAnisoTV

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-- First-order forward finite-difference matrix of size `(N - 1) × N`. -/
def forwardDiffMatrix (N : ℕ) : Matrix (Fin (N - 1)) (Fin N) ℝ :=
  Matrix.of fun (i : Fin (N - 1)) (j : Fin N) ↦
    if (j : ℕ) = (i : ℕ) + 1 then 1 else if (j : ℕ) = (i : ℕ) then -1 else 0

theorem forwardDiffMatrix_def (N : ℕ) :
    forwardDiffMatrix N = Matrix.of fun (i : Fin (N - 1)) (j : Fin N) ↦
      if (j : ℕ) = (i : ℕ) + 1 then 1 else if (j : ℕ) = (i : ℕ) then -1 else 0 := rfl
@[simp, grind =] theorem forwardDiffMatrix_apply (N : ℕ) (i : Fin (N - 1)) (j : Fin N) :
    forwardDiffMatrix N i j =
      if (j : ℕ) = (i : ℕ) + 1 then 1 else if (j : ℕ) = (i : ℕ) then -1 else 0 := rfl

private lemma sum_eq_pair_of_ne {α : Type*} [Fintype α] {f : α → ℝ}
    {a b : α} (hab : a ≠ b) (hzero : ∀ c, c ≠ a → c ≠ b → f c = 0) :
    ∑ c : α, f c = f a + f b := by
  classical
  have hsub : ∑ c : α, f c = ∑ c ∈ ({a, b} : Finset α), f c :=
    (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact hzero c hc.1 hc.2).symm
  rw [hsub, Finset.sum_pair hab]

/-- Action of `forwardDiffMatrix N` on a vector `v : Fin N → ℝ`. -/
theorem forwardDiffMatrix_mulVec (N : ℕ) (v : Fin N → ℝ) (i : Fin (N - 1)) :
    (forwardDiffMatrix N *ᵥ v) i = v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩ := by
  let j₀ : Fin N := ⟨i.1, by omega⟩; let j₁ : Fin N := ⟨i.1 + 1, by omega⟩
  have hne : j₁ ≠ j₀ := Fin.ne_of_val_ne (by simp [j₀, j₁])
  rw [Matrix.mulVec, dotProduct, sum_eq_pair_of_ne hne fun j h1 h0 ↦ ?_]
  · have hf1 : forwardDiffMatrix N i j₁ = 1 := by simp [forwardDiffMatrix_apply, j₁]
    have hf0 : forwardDiffMatrix N i j₀ = -1 := by simp [forwardDiffMatrix_apply, j₀]
    rw [hf1, hf0]; ring
  · have h1' : (j : ℕ) ≠ i.1 + 1 := fun h ↦ h1 (Fin.ext h)
    have h0' : (j : ℕ) ≠ i.1 := fun h ↦ h0 (Fin.ext h)
    simp [forwardDiffMatrix_apply, h1', h0']

private lemma sum_sq_comp_inj_le {m n : Type*} [Fintype m] [Fintype n]
    (x : EuclideanSpace ℝ n) (f : m → n) (hf : Function.Injective f) :
    ∑ i : m, x (f i) ^ 2 ≤ ∑ j : n, x j ^ 2 := by
  classical
  exact (Finset.sum_image (f := fun j ↦ x j ^ 2) fun _ _ _ _ h ↦ hf h).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)

/-- The `ℓ²` operator norm of `forwardDiffMatrix N` is at most `2`. -/
theorem l2_opNorm_forwardDiffMatrix_le (N : ℕ) : ‖forwardDiffMatrix N‖ ≤ 2 := by
  refine l2_opNorm_le_of_forall (by norm_num) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
  let f₀ : Fin (N - 1) → Fin N := fun i ↦ ⟨i.1, by omega⟩
  let f₁ : Fin (N - 1) → Fin N := fun i ↦ ⟨i.1 + 1, by omega⟩
  have hsum₀ := sum_sq_comp_inj_le x f₀ fun a b h ↦ Fin.ext (by simpa [f₀] using congrArg Fin.val h)
  have hsum₁ := sum_sq_comp_inj_le x f₁ fun a b h ↦ Fin.ext (by simpa [f₁] using congrArg Fin.val h)
  have hcoord : ‖(forwardDiffMatrix N).toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin (N - 1), (x (f₁ i) - x (f₀ i)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((forwardDiffMatrix N *ᵥ x.ofLp) i) ^ 2 = _; rw [forwardDiffMatrix_mulVec]
  calc
    ‖(forwardDiffMatrix N).toEuclideanLin x‖ ^ 2
        = ∑ i : Fin (N - 1), (x (f₁ i) - x (f₀ i)) ^ 2 := hcoord
    _ ≤ ∑ i : Fin (N - 1), (2 * x (f₁ i) ^ 2 + 2 * x (f₀ i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (x (f₁ i) + x (f₀ i))]
    _ = 2 * (∑ i : Fin (N - 1), x (f₁ i) ^ 2) + 2 * (∑ i : Fin (N - 1), x (f₀ i) ^ 2) := by
          rw [Finset.sum_add_distrib]; simp only [← Finset.mul_sum]
    _ ≤ 2 * (∑ j : Fin N, x j ^ 2) + 2 * (∑ j : Fin N, x j ^ 2) := by linarith
    _ = (2 * ‖x‖) ^ 2 := by rw [← EuclideanSpace.real_norm_sq_eq]; ring

/-- Spatial finite-difference operator `L_s = [I_{nx} ⊗ L_v ; L_h ⊗ I_{ny}]`. -/
def spatialDiffOp {ny' ny nx' nx : ℕ} (L_v : Matrix (Fin ny') (Fin ny) ℝ)
    (L_h : Matrix (Fin nx') (Fin nx) ℝ) :
    Matrix ((Fin nx × Fin ny') ⊕ (Fin nx' × Fin ny)) (Fin nx × Fin ny) ℝ :=
  Matrix.fromRows ((1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ L_v)
    (L_h ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ))

theorem spatialDiffOp_def {ny' ny nx' nx : ℕ} (L_v : Matrix (Fin ny') (Fin ny) ℝ)
    (L_h : Matrix (Fin nx') (Fin nx) ℝ) :
    spatialDiffOp L_v L_h = Matrix.fromRows ((1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ L_v)
      (L_h ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ)) := rfl
@[simp, grind =] theorem spatialDiffOp_apply_inl {ny' ny nx' nx : ℕ}
    (L_v : Matrix (Fin ny') (Fin ny) ℝ) (L_h : Matrix (Fin nx') (Fin nx) ℝ)
    (i : Fin nx × Fin ny') (j : Fin nx × Fin ny) :
    spatialDiffOp L_v L_h (Sum.inl i) j = ((1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ L_v) i j := rfl
@[simp, grind =] theorem spatialDiffOp_apply_inr {ny' ny nx' nx : ℕ}
    (L_v : Matrix (Fin ny') (Fin ny) ℝ) (L_h : Matrix (Fin nx') (Fin nx) ℝ)
    (i : Fin nx' × Fin ny) (j : Fin nx × Fin ny) :
    spatialDiffOp L_v L_h (Sum.inr i) j = (L_h ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ)) i j := rfl

/-- Anisotropic space-time total variation operator `D₁ = [I_{nt} ⊗ L_s ; L_t ⊗ I_{ns}]`. -/
def anisoTVOp {nt ns ds dt : ℕ} (L_s : Matrix (Fin ds) (Fin ns) ℝ)
    (L_t : Matrix (Fin dt) (Fin nt) ℝ) :
    Matrix ((Fin nt × Fin ds) ⊕ (Fin dt × Fin ns)) (Fin nt × Fin ns) ℝ :=
  Matrix.fromRows ((1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ L_s)
    (L_t ⊗ₖ (1 : Matrix (Fin ns) (Fin ns) ℝ))

theorem anisoTVOp_def {nt ns ds dt : ℕ} (L_s : Matrix (Fin ds) (Fin ns) ℝ)
    (L_t : Matrix (Fin dt) (Fin nt) ℝ) :
    anisoTVOp L_s L_t = Matrix.fromRows ((1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ L_s)
      (L_t ⊗ₖ (1 : Matrix (Fin ns) (Fin ns) ℝ)) := rfl
@[simp, grind =] theorem anisoTVOp_apply_inl {nt ns ds dt : ℕ} (L_s : Matrix (Fin ds) (Fin ns) ℝ)
    (L_t : Matrix (Fin dt) (Fin nt) ℝ) (i : Fin nt × Fin ds) (j : Fin nt × Fin ns) :
    anisoTVOp L_s L_t (Sum.inl i) j = ((1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ L_s) i j := rfl
@[simp, grind =] theorem anisoTVOp_apply_inr {nt ns ds dt : ℕ} (L_s : Matrix (Fin ds) (Fin ns) ℝ)
    (L_t : Matrix (Fin dt) (Fin nt) ℝ) (i : Fin dt × Fin ns) (j : Fin nt × Fin ns) :
    anisoTVOp L_s L_t (Sum.inr i) j = (L_t ⊗ₖ (1 : Matrix (Fin ns) (Fin ns) ℝ)) i j := rfl

/-- Three-block space-time operator
`Ψ = [I_{nt} ⊗ I_{ny} ⊗ L_x ; I_{nt} ⊗ L_y ⊗ I_{nx} ; L_t ⊗ I_{ny} ⊗ I_{nx}]`. -/
def spaceTimeRegOp {nt ny nx nx' ny' nt' : ℕ} (L_x : Matrix (Fin nx') (Fin nx) ℝ)
    (L_y : Matrix (Fin ny') (Fin ny) ℝ) (L_t : Matrix (Fin nt') (Fin nt) ℝ) :
    Matrix (((Fin nt × Fin ny) × Fin nx') ⊕
        (((Fin nt × Fin ny') × Fin nx) ⊕ ((Fin nt' × Fin ny) × Fin nx)))
      ((Fin nt × Fin ny) × Fin nx) ℝ :=
  Matrix.fromRows
    ((1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ L_x)
    (Matrix.fromRows
      ((1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ L_y ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ))
      (L_t ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ)))

theorem spaceTimeRegOp_def {nt ny nx nx' ny' nt' : ℕ} (L_x : Matrix (Fin nx') (Fin nx) ℝ)
    (L_y : Matrix (Fin ny') (Fin ny) ℝ) (L_t : Matrix (Fin nt') (Fin nt) ℝ) :
    spaceTimeRegOp L_x L_y L_t = Matrix.fromRows
      ((1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ L_x)
      (Matrix.fromRows
        ((1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ L_y ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ))
        (L_t ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ))) := rfl

private lemma one_kronecker_mulVec {o m n : Type*} [Fintype o] [Fintype n] [DecidableEq o]
    (A : Matrix m n ℝ) (u : o × n → ℝ) (t : o) (j : m) :
    (((1 : Matrix o o ℝ) ⊗ₖ A) *ᵥ u) (t, j) = (A *ᵥ fun x ↦ u (t, x)) j := by
  rw [one_kronecker_eq_blockDiagSwap]; exact blockDiagSwap_mulVec _ u t j

private lemma kronecker_one_mulVec {o m n : Type*} [Fintype o] [Fintype n] [DecidableEq o]
    (B : Matrix m n ℝ) (u : n × o → ℝ) (tau : m) (x : o) :
    ((B ⊗ₖ (1 : Matrix o o ℝ)) *ᵥ u) (tau, x) = (B *ᵥ fun t ↦ u (t, x)) tau := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product_right,
    Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hx'; simp [Ne.symm hx']
  · intro h; exact absurd (Finset.mem_univ x) h

/-- The `ℓ¹` ANISO-TV penalty `‖D₁ u‖₁` splits cleanly into spatial and temporal sums. -/
theorem anisoTV_l1_eq_sum {nt ns ds dt : ℕ} (L_s : Matrix (Fin ds) (Fin ns) ℝ)
    (L_t : Matrix (Fin dt) (Fin nt) ℝ) (u : Fin nt × Fin ns → ℝ) :
    ∑ k, |(anisoTVOp L_s L_t *ᵥ u) k| =
      (∑ t, ∑ j, |(L_s *ᵥ (fun x ↦ u (t, x))) j|) +
        (∑ x, ∑ tau, |(L_t *ᵥ (fun t ↦ u (t, x))) tau|) := by
  rw [anisoTVOp_def, Matrix.fromRows_mulVec, Fintype.sum_sum_type]; congr 1
  · simp_rw [Sum.elim_inl, ← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [one_kronecker_mulVec]
  · simp_rw [Sum.elim_inr, ← Finset.univ_product_univ, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun tau _ ↦ by
      rw [kronecker_one_mulVec]

/-- Spectral-norm bound for vertically stacked block matrices `Matrix.fromRows A B`. -/
theorem l2_opNorm_fromRows_le {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    [DecidableEq n] (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    ‖Matrix.fromRows A B‖ ≤ Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  refine l2_opNorm_le_of_forall (Real.sqrt_nonneg _) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
  have hsplit : ‖(Matrix.fromRows A B).toEuclideanLin x‖ ^ 2 =
      ‖A.toEuclideanLin x‖ ^ 2 + ‖B.toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun i _ ↦ ?_)
    · change ((Matrix.fromRows A B *ᵥ x.ofLp) (Sum.inl i)) ^ 2 = ((A *ᵥ x.ofLp) i) ^ 2
      rw [Matrix.fromRows_mulVec]; rfl
    · change ((Matrix.fromRows A B *ᵥ x.ofLp) (Sum.inr i)) ^ 2 = ((B *ᵥ x.ofLp) i) ^ 2
      rw [Matrix.fromRows_mulVec]; rfl
  have hA := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_l2_opNorm A x) 2
  have hB := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_l2_opNorm B x) 2
  calc
    ‖(Matrix.fromRows A B).toEuclideanLin x‖ ^ 2
        = ‖A.toEuclideanLin x‖ ^ 2 + ‖B.toEuclideanLin x‖ ^ 2 := hsplit
    _ ≤ (‖A‖ * ‖x‖) ^ 2 + (‖B‖ * ‖x‖) ^ 2 := add_le_add hA hB
    _ = (Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) * ‖x‖) ^ 2 := by
          rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]; ring

/-- Spectral-norm upper bound for `spatialDiffOp`. -/
theorem l2_opNorm_spatialDiffOp_le {ny' ny nx' nx : ℕ} (L_v : Matrix (Fin ny') (Fin ny) ℝ)
    (L_h : Matrix (Fin nx') (Fin nx) ℝ) :
    ‖spatialDiffOp L_v L_h‖ ≤ Real.sqrt (‖L_v‖ ^ 2 + ‖L_h‖ ^ 2) := by
  rw [spatialDiffOp_def]
  exact (l2_opNorm_fromRows_le _ _).trans (Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_one_kronecker_le L_v) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_kronecker_one_le L_h) 2)))

/-- Spectral-norm upper bound for `anisoTVOp`. -/
theorem l2_opNorm_anisoTVOp_le {nt ns ds dt : ℕ} (L_s : Matrix (Fin ds) (Fin ns) ℝ)
    (L_t : Matrix (Fin dt) (Fin nt) ℝ) :
    ‖anisoTVOp L_s L_t‖ ≤ Real.sqrt (‖L_s‖ ^ 2 + ‖L_t‖ ^ 2) := by
  rw [anisoTVOp_def]
  exact (l2_opNorm_fromRows_le _ _).trans (Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_one_kronecker_le L_s) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_kronecker_one_le L_t) 2)))

/-- Spectral-norm upper bound for the three-block space-time operator `spaceTimeRegOp`. -/
theorem l2_opNorm_spaceTimeRegOp_le {nt ny nx nx' ny' nt' : ℕ} (L_x : Matrix (Fin nx') (Fin nx) ℝ)
    (L_y : Matrix (Fin ny') (Fin ny) ℝ) (L_t : Matrix (Fin nt') (Fin nt) ℝ) :
    ‖spaceTimeRegOp L_x L_y L_t‖ ≤ Real.sqrt (‖L_x‖ ^ 2 + ‖L_y‖ ^ 2 + ‖L_t‖ ^ 2) := by
  rw [spaceTimeRegOp_def]
  have h1 : ‖(1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ L_x‖ ≤
      ‖L_x‖ := by rw [Matrix.one_kronecker_one]; exact l2_opNorm_one_kronecker_type L_x
  have h2 : ‖(1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ L_y ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ)‖ ≤
      ‖L_y‖ := (l2_opNorm_kronecker_one_type _).trans (l2_opNorm_one_kronecker_type L_y)
  have h3 : ‖L_t ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ)‖ ≤
      ‖L_t‖ := (l2_opNorm_kronecker_one_type _).trans (l2_opNorm_kronecker_one_type L_t)
  refine (l2_opNorm_fromRows_le _ _).trans (Real.sqrt_le_sqrt ?_)
  have hbot : ‖Matrix.fromRows
      ((1 : Matrix (Fin nt) (Fin nt) ℝ) ⊗ₖ L_y ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ))
      (L_t ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ))‖ ^ 2 ≤
      ‖L_y‖ ^ 2 + ‖L_t‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_fromRows_le _ _) 2).trans ?_
    rw [Real.sq_sqrt (by positivity)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h2 2) (pow_le_pow_left₀ (norm_nonneg _) h3 2)
  linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]

end DiscreteDiffAndAnisoTV

/-! ### 4. Optical Flow Regularization Operators -/

section OpticalFlow

open scoped Matrix Matrix.Norms.L2Operator Kronecker RealInnerProductSpace

/-- Single-frame optical flow spatial gradient block `[diag(u_x), diag(u_y)]`. -/
def ofFrameGradMatrix {ns : ℕ} (ux uy : Fin ns → ℝ) : Matrix (Fin ns) (Fin ns ⊕ Fin ns) ℝ :=
  Matrix.fromCols (Matrix.diagonal ux) (Matrix.diagonal uy)

theorem ofFrameGradMatrix_def {ns : ℕ} (ux uy : Fin ns → ℝ) :
    ofFrameGradMatrix ux uy = Matrix.fromCols (Matrix.diagonal ux) (Matrix.diagonal uy) := rfl
@[simp, grind =] theorem ofFrameGradMatrix_apply_inl {ns : ℕ} (ux uy : Fin ns → ℝ)
    (i j : Fin ns) : ofFrameGradMatrix ux uy i (Sum.inl j) = Matrix.diagonal ux i j := rfl
@[simp, grind =] theorem ofFrameGradMatrix_apply_inr {ns : ℕ} (ux uy : Fin ns → ℝ)
    (i j : Fin ns) : ofFrameGradMatrix ux uy i (Sum.inr j) = Matrix.diagonal uy i j := rfl

/-- Block-diagonal optical flow constraint matrix `Υ(u)` from spatial gradients `Dx, Dy`. -/
def ofConstraintMatrix {nt ns : ℕ} (Dx Dy : Matrix (Fin ns) (Fin ns) ℝ)
    (u : Fin nt × Fin ns → ℝ) :
    Matrix (Fin (nt - 1) × Fin ns) (Fin (nt - 1) × (Fin ns ⊕ Fin ns)) ℝ :=
  (Matrix.blockDiagonal fun t : Fin (nt - 1) ↦
    ofFrameGradMatrix (Dx *ᵥ fun x ↦ u (⟨t.1, by omega⟩, x))
      (Dy *ᵥ fun x ↦ u (⟨t.1, by omega⟩, x))).submatrix Prod.swap Prod.swap

theorem ofConstraintMatrix_def {nt ns : ℕ} (Dx Dy : Matrix (Fin ns) (Fin ns) ℝ)
    (u : Fin nt × Fin ns → ℝ) :
    ofConstraintMatrix Dx Dy u = (Matrix.blockDiagonal fun t : Fin (nt - 1) ↦
      ofFrameGradMatrix (Dx *ᵥ fun x ↦ u (⟨t.1, by omega⟩, x))
        (Dy *ᵥ fun x ↦ u (⟨t.1, by omega⟩, x))).submatrix Prod.swap Prod.swap := rfl

/-- Coordinatewise optical flow constraint evaluation. -/
theorem ofConstraintMatrix_mulVec {nt ns : ℕ} (Dx Dy : Matrix (Fin ns) (Fin ns) ℝ)
    (u : Fin nt × Fin ns → ℝ) (s : Fin (nt - 1) × (Fin ns ⊕ Fin ns) → ℝ)
    (t : Fin (nt - 1)) (i : Fin ns) :
    (ofConstraintMatrix Dx Dy u *ᵥ s) (t, i) =
      (Dx *ᵥ fun x ↦ u (⟨t.1, by omega⟩, x)) i * s (t, Sum.inl i) +
        (Dy *ᵥ fun x ↦ u (⟨t.1, by omega⟩, x)) i * s (t, Sum.inr i) := by
  rw [ofConstraintMatrix_def, blockDiagSwap_mulVec, ofFrameGradMatrix_def, Matrix.fromCols_mulVec]
  simp [Matrix.mulVec_diagonal]

/-- Temporal forward-difference operator `L_t ⊗ I_{ns}` producing `u_t`. -/
def temporalDiffOp (nt ns : ℕ) : Matrix (Fin (nt - 1) × Fin ns) (Fin nt × Fin ns) ℝ :=
  forwardDiffMatrix nt ⊗ₖ (1 : Matrix (Fin ns) (Fin ns) ℝ)

theorem temporalDiffOp_def (nt ns : ℕ) :
    temporalDiffOp nt ns = forwardDiffMatrix nt ⊗ₖ (1 : Matrix (Fin ns) (Fin ns) ℝ) := rfl
@[simp, grind =] theorem temporalDiffOp_mulVec (nt ns : ℕ) (u : Fin nt × Fin ns → ℝ)
    (t : Fin (nt - 1)) (i : Fin ns) :
    (temporalDiffOp nt ns *ᵥ u) (t, i) = u (⟨t.1 + 1, by omega⟩, i) - u (⟨t.1, by omega⟩, i) := by
  rw [temporalDiffOp_def, kronecker_one_mulVec, forwardDiffMatrix_mulVec]

/-- Optical flow velocity objective `‖Υ(u) s + u_t‖_p^p + γ ‖L_hat s‖_q^q` for `p, q ∈ ℕ`. -/
def ofVelocityObj {nt ns dv : ℕ} (Dx Dy : Matrix (Fin ns) (Fin ns) ℝ)
    (L_hat : Matrix (Fin dv) (Fin (nt - 1) × (Fin ns ⊕ Fin ns)) ℝ)
    (u : Fin nt × Fin ns → ℝ) (γ : ℝ) (p q : ℕ)
    (s : Fin (nt - 1) × (Fin ns ⊕ Fin ns) → ℝ) : ℝ :=
  (∑ k, |(ofConstraintMatrix Dx Dy u *ᵥ s + temporalDiffOp nt ns *ᵥ u) k| ^ p) +
    γ * ∑ j, |(L_hat *ᵥ s) j| ^ q

theorem ofVelocityObj_def {nt ns dv : ℕ} (Dx Dy : Matrix (Fin ns) (Fin ns) ℝ)
    (L_hat : Matrix (Fin dv) (Fin (nt - 1) × (Fin ns ⊕ Fin ns)) ℝ)
    (u : Fin nt × Fin ns → ℝ) (γ : ℝ) (p q : ℕ)
    (s : Fin (nt - 1) × (Fin ns ⊕ Fin ns) → ℝ) :
    ofVelocityObj Dx Dy L_hat u γ p q s =
      (∑ k, |(ofConstraintMatrix Dx Dy u *ᵥ s + temporalDiffOp nt ns *ᵥ u) k| ^ p) +
        γ * ∑ j, |(L_hat *ᵥ s) j| ^ q := rfl

/-- For `γ ≥ 0`, the optical flow velocity objective is everywhere nonnegative. -/
theorem ofVelocityObj_nonneg {nt ns dv : ℕ} (Dx Dy : Matrix (Fin ns) (Fin ns) ℝ)
    (L_hat : Matrix (Fin dv) (Fin (nt - 1) × (Fin ns ⊕ Fin ns)) ℝ)
    (u : Fin nt × Fin ns → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (p q : ℕ)
    (s : Fin (nt - 1) × (Fin ns ⊕ Fin ns) → ℝ) :
    0 ≤ ofVelocityObj Dx Dy L_hat u γ p q s :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
    (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _))

/-- When `p = 2` and `q = 2`, `ofVelocityObj` equals the squared Euclidean `ℓ²` objective. -/
theorem ofVelocityObj_two_two {nt ns dv : ℕ} (Dx Dy : Matrix (Fin ns) (Fin ns) ℝ)
    (L_hat : Matrix (Fin dv) (Fin (nt - 1) × (Fin ns ⊕ Fin ns)) ℝ)
    (u : Fin nt × Fin ns → ℝ) (γ : ℝ) (s : EuclideanSpace ℝ (Fin (nt - 1) × (Fin ns ⊕ Fin ns))) :
    ofVelocityObj Dx Dy L_hat u γ 2 2 s.ofLp =
      ‖(ofConstraintMatrix Dx Dy u).toEuclideanLin s +
          (temporalDiffOp nt ns).toEuclideanLin (WithLp.toLp 2 u)‖ ^ 2 +
        γ * ‖L_hat.toEuclideanLin s‖ ^ 2 := by
  rw [ofVelocityObj_def, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [sq_abs]; rfl
  · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [sq_abs]; rfl

/-- Forward optical-flow block-bidiagonal motion matrix `\bar{M}(s)`. -/
def motionBidiagMatrix {nt ns : ℕ} (M_step : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ) :
    Matrix (Fin (nt - 1) × Fin ns) (Fin nt × Fin ns) ℝ :=
  Matrix.of fun (t, i) (t', j) ↦
    if (t' : ℕ) = (t : ℕ) then (1 : Matrix (Fin ns) (Fin ns) ℝ) i j
    else if (t' : ℕ) = (t : ℕ) + 1 then -(M_step t i j)
    else 0

theorem motionBidiagMatrix_def {nt ns : ℕ} (M_step : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ) :
    motionBidiagMatrix M_step = Matrix.of fun (t, i) (t', j) ↦
      if (t' : ℕ) = (t : ℕ) then (1 : Matrix (Fin ns) (Fin ns) ℝ) i j
      else if (t' : ℕ) = (t : ℕ) + 1 then -(M_step t i j)
      else 0 := rfl
@[simp, grind =] theorem motionBidiagMatrix_apply {nt ns : ℕ}
    (M_step : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ)
    (t : Fin (nt - 1)) (t' : Fin nt) (i j : Fin ns) :
    motionBidiagMatrix M_step (t, i) (t', j) =
      if (t' : ℕ) = (t : ℕ) then (1 : Matrix (Fin ns) (Fin ns) ℝ) i j
      else if (t' : ℕ) = (t : ℕ) + 1 then -(M_step t i j)
      else 0 := rfl

/-- Action of `motionBidiagMatrix` on a dynamic image vector: frame `t` minus warped `t + 1`. -/
theorem motionBidiagMatrix_mulVec {nt ns : ℕ} (M_step : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ)
    (u : Fin nt × Fin ns → ℝ) (t : Fin (nt - 1)) (i : Fin ns) :
    (motionBidiagMatrix M_step *ᵥ u) (t, i) =
      u (⟨t.1, by omega⟩, i) - (M_step t *ᵥ fun j ↦ u (⟨t.1 + 1, by omega⟩, j)) i := by
  let t₀ : Fin nt := ⟨t.1, by omega⟩; let t₁ : Fin nt := ⟨t.1 + 1, by omega⟩
  have hne : t₀ ≠ t₁ := Fin.ne_of_val_ne (by simp [t₀, t₁])
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
  rw [sum_eq_pair_of_ne hne fun t' h0 h1 ↦ Finset.sum_eq_zero fun j _ ↦ ?_]
  · have hsum0 : (∑ j : Fin ns, motionBidiagMatrix M_step (t, i) (t₀, j) * u (t₀, j)) =
        u (t₀, i) := by
      have ht₀ : t₀.1 = t.1 := rfl; simp [motionBidiagMatrix_apply, ht₀, Matrix.one_apply]
    have hsum1 : (∑ j : Fin ns, motionBidiagMatrix M_step (t, i) (t₁, j) * u (t₁, j)) =
        -(∑ j : Fin ns, M_step t i j * u (t₁, j)) := by
      have ht₁1 : t₁.1 = t.1 + 1 := rfl
      simp [motionBidiagMatrix_apply, ht₁1, neg_mul, Finset.sum_neg_distrib]
    rw [hsum0, hsum1, sub_eq_add_neg]
  · have h0' : t'.1 ≠ t.1 := fun h ↦ h0 (Fin.ext h)
    have h1' : t'.1 ≠ t.1 + 1 := fun h ↦ h1 (Fin.ext h)
    simp [motionBidiagMatrix_apply, h0', h1']

/-- When every per-frame warping matrix is `1`, `motionBidiagMatrix` equals
`-(forwardDiffMatrix nt ⊗ₖ I_{ns})`. -/
theorem motionBidiagMatrix_one_eq_neg_diff {nt ns : ℕ}
    {M_step : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ} (hM : ∀ t, M_step t = 1) :
    motionBidiagMatrix M_step = -(forwardDiffMatrix nt ⊗ₖ (1 : Matrix (Fin ns) (Fin ns) ℝ)) := by
  ext ⟨t, i⟩ ⟨t', j⟩
  simp only [motionBidiagMatrix_apply, hM, Matrix.neg_apply, Matrix.kronecker_apply,
    forwardDiffMatrix_apply]
  by_cases h0 : (t' : ℕ) = (t : ℕ)
  · simp [h0]
  · by_cases h1 : (t' : ℕ) = (t : ℕ) + 1 <;> simp [h0, h1]

/-- Reverse-flow column-bidiagonal matrix `\bar{M}'(s')` of shape `(nt × ns) × ((nt - 1) × ns)`. -/
def motionReverseColMatrix {nt ns : ℕ} (M_rev : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ) :
    Matrix (Fin nt × Fin ns) (Fin (nt - 1) × Fin ns) ℝ :=
  Matrix.of fun (t', i) (t, j) ↦
    if (t' : ℕ) = (t : ℕ) then -(M_rev t)ᵀ i j
    else if (t' : ℕ) = (t : ℕ) + 1 then (1 : Matrix (Fin ns) (Fin ns) ℝ) i j
    else 0

theorem motionReverseColMatrix_def {nt ns : ℕ}
    (M_rev : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ) :
    motionReverseColMatrix M_rev = Matrix.of fun (t', i) (t, j) ↦
      if (t' : ℕ) = (t : ℕ) then -(M_rev t)ᵀ i j
      else if (t' : ℕ) = (t : ℕ) + 1 then (1 : Matrix (Fin ns) (Fin ns) ℝ) i j
      else 0 := rfl
@[simp, grind =] theorem motionReverseColMatrix_apply {nt ns : ℕ}
    (M_rev : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ)
    (t' : Fin nt) (t : Fin (nt - 1)) (i j : Fin ns) :
    motionReverseColMatrix M_rev (t', i) (t, j) =
      if (t' : ℕ) = (t : ℕ) then -(M_rev t)ᵀ i j
      else if (t' : ℕ) = (t : ℕ) + 1 then (1 : Matrix (Fin ns) (Fin ns) ℝ) i j
      else 0 := rfl

/-- Combined forward and reverse optical flow operator `[\bar{M}(s) ; \bar{M}'(s')ᵀ]`. -/
def combinedMotionOp {nt ns : ℕ} (M_fwd M_rev : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ) :
    Matrix ((Fin (nt - 1) × Fin ns) ⊕ (Fin (nt - 1) × Fin ns)) (Fin nt × Fin ns) ℝ :=
  Matrix.fromRows (motionBidiagMatrix M_fwd) (motionReverseColMatrix M_rev)ᵀ

theorem combinedMotionOp_def {nt ns : ℕ}
    (M_fwd M_rev : Fin (nt - 1) → Matrix (Fin ns) (Fin ns) ℝ) :
    combinedMotionOp M_fwd M_rev =
      Matrix.fromRows (motionBidiagMatrix M_fwd) (motionReverseColMatrix M_rev)ᵀ := rfl

/-- Combined optical flow regularizer `Θ^{(k)} = [Ψ ; \hat{M}]`. -/
def ofRegularizerOp {nt ns : ℕ} {m_psi m_m : Type*}
    (Psi : Matrix m_psi (Fin nt × Fin ns) ℝ) (M_hat : Matrix m_m (Fin nt × Fin ns) ℝ) :
    Matrix (m_psi ⊕ m_m) (Fin nt × Fin ns) ℝ := Matrix.fromRows Psi M_hat

theorem ofRegularizerOp_def {nt ns : ℕ} {m_psi m_m : Type*}
    (Psi : Matrix m_psi (Fin nt × Fin ns) ℝ) (M_hat : Matrix m_m (Fin nt × Fin ns) ℝ) :
    ofRegularizerOp Psi M_hat = Matrix.fromRows Psi M_hat := rfl

/-- Spectral-norm upper bound for the optical flow regularizer `Θ^{(k)} = [Ψ ; \hat{M}]`. -/
theorem l2_opNorm_ofRegularizerOp_le {nt ns : ℕ} {m_psi m_m : Type*}
    [Fintype m_psi] [Fintype m_m]
    (Psi : Matrix m_psi (Fin nt × Fin ns) ℝ) (M_hat : Matrix m_m (Fin nt × Fin ns) ℝ) :
    ‖ofRegularizerOp Psi M_hat‖ ≤ Real.sqrt (‖Psi‖ ^ 2 + ‖M_hat‖ ^ 2) :=
  l2_opNorm_fromRows_le Psi M_hat

/-- Dynamic quadratic normal-equation matrix `Hᵀ H + λ Θᵀ diag(w) Θ` (`0 ≤ λ`, `0 ≤ w`) is PSD. -/
theorem posSemidef_dynMajorantHessian {nt ms ns : ℕ} {m_reg : Type*} [Fintype m_reg]
    [DecidableEq m_reg] (H_t : Fin nt → Matrix (Fin ms) (Fin ns) ℝ)
    (Theta : Matrix m_reg (Fin nt × Fin ns) ℝ) (w : m_reg → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (hw : ∀ i, 0 ≤ w i) :
    ((dynForwardOp H_t)ᵀ * dynForwardOp H_t +
      lam • (Thetaᵀ * Matrix.diagonal w * Theta)).PosSemidef := by
  have h1 := Matrix.posSemidef_transpose_mul_self (dynForwardOp H_t)
  have h2 : (Thetaᵀ * Matrix.diagonal w * Theta).PosSemidef := by
    have hdiag : (Matrix.diagonal w).PosSemidef :=
      Matrix.PosSemidef.diagonal (show (0 : m_reg → ℝ) ≤ w from hw)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.conjTranspose_mul_mul_same Theta
  exact h1.add (h2.smul hlam)

/-- Trace Rayleigh upper bound on the quadratic form of the dynamic majorant Hessian. -/
theorem rayleigh_dynMajorantHessian_le_trace {nt ms ns : ℕ} [NeZero nt] [NeZero ns]
    {m_reg : Type*} [Fintype m_reg] [DecidableEq m_reg]
    (H_t : Fin nt → Matrix (Fin ms) (Fin ns) ℝ) (Theta : Matrix m_reg (Fin nt × Fin ns) ℝ)
    (w : m_reg → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ (Fin nt × Fin ns)) :
    let Q := (dynForwardOp H_t)ᵀ * dynForwardOp H_t + lam • (Thetaᵀ * Matrix.diagonal w * Theta)
    ⟪x, Q.toEuclideanLin x⟫ ≤ Q.trace * ‖x‖ ^ 2 := by
  intro Q
  have hQ : Q.PosSemidef := posSemidef_dynMajorantHessian H_t Theta w hlam hw
  exact (hQ.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x).trans
    (mul_le_mul_of_nonneg_right hQ.eigenvalues₀_zero_le_trace (sq_nonneg _))

end OpticalFlow

/-! ### 5. Concrete `nt = 2, ns = 2` Witness -/

section Witness

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-- Planar `2 × 2` rotation matrix by angle `θ`. -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

theorem rot2_def (θ : ℝ) :
    rot2 θ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) := rfl
@[simp, grind =] theorem rot2_transpose_mul_self (θ : ℝ) : (rot2 θ)ᵀ * rot2 θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;>
    nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Every `2 × 2` rotation matrix `rot2 θ` has `ℓ²` operator norm `1`. -/
@[simp, grind =] theorem l2_opNorm_rot2 (θ : ℝ) : ‖rot2 θ‖ = 1 := by
  have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 :=
    le_antisymm Matrix.l2_opNorm_one_le (by simp)
  have hsq : ‖rot2 θ‖ * ‖rot2 θ‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self (rot2 θ),
      Matrix.conjTranspose_eq_transpose_of_trivial, rot2_transpose_mul_self, hone]
  nlinarith [norm_nonneg (rot2 θ)]

private lemma contDiff_matrix_of_entries {np m n : ℕ}
    {A : EuclideanSpace ℝ (Fin np) → Matrix (Fin m) (Fin n) ℝ} {k : WithTop ℕ∞}
    (hA : ∀ i j, ContDiff ℝ k (fun p ↦ A p i j)) : ContDiff ℝ k A := by
  have hsum : A = fun p ↦ ∑ i : Fin m, ∑ j : Fin n, A p i j • Matrix.single i j (1 : ℝ) := by
    ext p i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hsum]; exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hA i j).smul contDiff_const

private lemma contDiff_rot2_comp {np : ℕ} (f : EuclideanSpace ℝ (Fin np) → ℝ)
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (fun p ↦ rot2 (f p)) := by
  refine contDiff_matrix_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact Real.contDiff_cos.comp hf
  · exact (Real.contDiff_sin.comp hf).neg
  · exact Real.contDiff_sin.comp hf
  · exact Real.contDiff_cos.comp hf

/-- Concrete `nt = 2, ns = 2` non-degenerate witness instantiating `dynForwardOp` with
angle-dependent `2 × 2` rotation matrices, `anisoTVOp`, and `motionBidiagMatrix`. -/
theorem dynOperators_fin_two_witness :
    let H_t : Fin 2 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t p ↦ rot2 (p 0 + if t = 0 then 0 else 1)
    let L : Matrix (Fin 1) (Fin 2) ℝ := forwardDiffMatrix 2
    let D₁ := anisoTVOp L L
    let M_step : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ rot2 1
    let M_one : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let u : Fin 2 × Fin 2 → ℝ := fun tx ↦ (tx.1 : ℝ) + 2 * (tx.2 : ℝ)
    ContDiff ℝ 2 (fun p ↦ dynForwardOp (fun t ↦ H_t t p)) ∧
      (∀ p, ‖dynForwardOp (fun t ↦ H_t t p)‖ ≤ 1) ∧
      (∀ p dp, fderiv ℝ (fun q ↦ dynForwardOp (fun t ↦ H_t t q)) p dp =
        dynForwardOp (fun t ↦ fderiv ℝ (H_t t) p dp)) ∧
      ‖D₁‖ ≤ Real.sqrt 8 ∧ ∑ k, |(D₁ *ᵥ u) k| = 6 ∧
      ‖motionBidiagMatrix (nt := 2) M_step‖ ≤ 2 ∧
      motionBidiagMatrix (nt := 2) M_one =
        -(forwardDiffMatrix 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro H_t L D₁ M_step M_one u
  have hproj : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hH_cd : ∀ t, ContDiff ℝ 2 (H_t t) := fun t ↦
    contDiff_rot2_comp (fun p ↦ p 0 + if t = 0 then 0 else 1) (hproj.add contDiff_const)
  have hL_norm : ‖L‖ ≤ 2 := l2_opNorm_forwardDiffMatrix_le 2
  have hD₁_norm : ‖D₁‖ ≤ Real.sqrt 8 :=
    (l2_opNorm_anisoTVOp_le L L).trans (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg L]))
  have hTV_sum : ∑ k, |(D₁ *ᵥ u) k| = 6 := by
    rw [anisoTV_l1_eq_sum]
    simp [L, Fin.sum_univ_two, u, Matrix.mulVec, dotProduct, forwardDiffMatrix_apply]; norm_num
  have hM_norm : ‖motionBidiagMatrix (nt := 2) M_step‖ ≤ 2 := by
    refine l2_opNorm_le_of_forall (by norm_num) fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
    have hsq : ‖(motionBidiagMatrix (nt := 2) M_step).toEuclideanLin x‖ ^ 2 =
        ‖frameSlice x 0 - (rot2 1).toEuclideanLin (frameSlice x 1)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        ← Finset.univ_product_univ, Finset.sum_product, Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((motionBidiagMatrix (nt := 2) M_step *ᵥ x.ofLp) (0, i)) ^ 2 =
        ((frameSlice x 0) i - ((rot2 1) *ᵥ (frameSlice x 1).ofLp) i) ^ 2
      rw [motionBidiagMatrix_mulVec]; rfl
    have hrot := norm_toEuclideanLin_le_l2_opNorm (rot2 1) (frameSlice x 1)
    rw [l2_opNorm_rot2, one_mul] at hrot
    have htri : ‖frameSlice x 0 - (rot2 1).toEuclideanLin (frameSlice x 1)‖ ≤
        ‖frameSlice x 0‖ + ‖frameSlice x 1‖ := (norm_sub_le _ _).trans (by linarith)
    have hnorm_x : ‖x‖ ^ 2 = ‖frameSlice x 0‖ ^ 2 + ‖frameSlice x 1‖ ^ 2 := by
      rw [norm_sq_eq_sum_frameSlice, Fin.sum_univ_two]
    calc
      ‖(motionBidiagMatrix (nt := 2) M_step).toEuclideanLin x‖ ^ 2
          = ‖frameSlice x 0 - (rot2 1).toEuclideanLin (frameSlice x 1)‖ ^ 2 := hsq
      _ ≤ (‖frameSlice x 0‖ + ‖frameSlice x 1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * (‖frameSlice x 0‖ ^ 2 + ‖frameSlice x 1‖ ^ 2) := by
            nlinarith [sq_nonneg (‖frameSlice x 0‖ - ‖frameSlice x 1‖)]
      _ ≤ (2 * ‖x‖) ^ 2 := by
            rw [mul_pow, hnorm_x]
            nlinarith [sq_nonneg ‖frameSlice x 0‖, sq_nonneg ‖frameSlice x 1‖]
  refine ⟨contDiff_dynForwardOp hH_cd, ?_, ?_, hD₁_norm, hTV_sum, hM_norm,
    motionBidiagMatrix_one_eq_neg_diff (nt := 2) fun _ ↦ rfl⟩
  · exact fun p ↦ l2_opNorm_dynForwardOp_le zero_le_one fun t ↦ (l2_opNorm_rot2 _).le
  · exact fun p dp ↦ fderiv_dynForwardOp fun t ↦ (hH_cd t).differentiable (by decide) p

end Witness

end Papers.arxiv_2605_06336
