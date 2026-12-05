module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Michael W. Mahoney, Sen Na, "An
   Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control",
   arXiv:2609.33206, https://arxiv.org/abs/2609.33206. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BandedInverseDecay
public import PaperLib.NumericalAnalysis.SaddlePoint.InverseNormBound
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Adaptive Overlapping Temporal Decomposition (AOTD)

Foundational index types, vector extractors, and nonlinear optimal control problem definitions for
Luke Bhan, Michael W. Mahoney, and Sen Na, *An Adaptive, Parallel, and Inexact Newton Method for
Large-scale Nonlinear Optimal Control* (`arXiv:2609.33206`), covering Sections 1--2.1 and 3.4.1:

1. **Primal, dual, and KKT index spaces** (`PrimalIdx`, `DualIdx`, `KKTIdx`, `kktStage`) and
   stage projection/assembly maps on `EuclideanSpace ℝ`.
2. **Matrix representation of continuous linear maps** (`linearMapToMatrix`) between finite
   Euclidean spaces.
3. **Finite-horizon nonlinear optimal control problem** (`NonlinearOCP`) with objective $g$,
   dynamics constraints $f$, Lagrangian $\mathcal{L}$, exact augmented Lagrangian
   $\mathcal{L}_{\bm{\eta}}$, and Fréchet derivatives ($\nabla\mathcal{L}$, $A_k$, $B_k$,
   $G$, $H$, $H_k$, $H_N$, $\nabla\mathcal{L}_{\bm{\eta}}$).

## Main declarations

- `PrimalIdx`, `DualIdx`, `KKTIdx`, `kktStage`
- `primalState`, `primalCtrl`, `primalOf`, `dualStage`, `dualOf`, `kktPrimal`, `kktDual`,
  `kktPair`, `stagePrimal`
- `primalStateCLM`, `primalCtrlCLM`, `dualStageCLM`, `kktPrimalCLM`, `kktDualCLM`
- `linearMapToMatrix`
- `NonlinearOCP`, `NonlinearOCP.obj`, `NonlinearOCP.constraint`, `NonlinearOCP.lagrangian`,
  `NonlinearOCP.gradL`, `NonlinearOCP.gradLPrimal`, `NonlinearOCP.gradLDual`,
  `NonlinearOCP.augLagrangian`, `NonlinearOCP.gradAugL`, `NonlinearOCP.stageA`,
  `NonlinearOCP.stageB`, `NonlinearOCP.constraintJac`, `NonlinearOCP.hessianL`,
  `NonlinearOCP.stageLagrangian`, `NonlinearOCP.stageHessian`, `NonlinearOCP.termHessian`
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator BigOperators

namespace Papers.arxiv_2609_33206

/-! ### 1. Primal, Dual, and KKT Index Spaces -/

/-- Primal variable index type for a horizon of length `N` with state dimension `n_x` and control
dimension `n_u`: states `x_0, ..., x_N` paired with controls `u_0, ..., u_{N-1}`. -/
abbrev PrimalIdx (N n_x n_u : ℕ) : Type :=
  (Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)

/-- Dual variable index type for a horizon of length `N` with state dimension `n_x`: multipliers
`λ_0, ..., λ_N`. -/
abbrev DualIdx (N n_x : ℕ) : Type :=
  Fin (N + 1) × Fin n_x

/-- Combined primal--dual KKT index type for horizon length `N`. -/
abbrev KKTIdx (N n_x n_u : ℕ) : Type :=
  PrimalIdx N n_x n_u ⊕ DualIdx N n_x

/-- Horizon stage index `k ∈ {0, ..., N}` associated with each coordinate of `KKTIdx N n_x n_u`. -/
def kktStage {N n_x n_u : ℕ} : KKTIdx N n_x n_u → ℕ
  | Sum.inl (Sum.inl (k, _)) => k.val
  | Sum.inl (Sum.inr (k, _)) => k.val
  | Sum.inr (k, _) => k.val

@[simp]
theorem kktStage_state {N n_x n_u : ℕ} (k : Fin (N + 1)) (j : Fin n_x) :
    kktStage (N := N) (n_x := n_x) (n_u := n_u) (Sum.inl (Sum.inl (k, j))) = k.val := by
  rfl

@[simp]
theorem kktStage_ctrl {N n_x n_u : ℕ} (k : Fin N) (j : Fin n_u) :
    kktStage (N := N) (n_x := n_x) (n_u := n_u) (Sum.inl (Sum.inr (k, j))) = k.val := by
  rfl

@[simp]
theorem kktStage_dual {N n_x n_u : ℕ} (k : Fin (N + 1)) (j : Fin n_x) :
    kktStage (N := N) (n_x := n_x) (n_u := n_u) (Sum.inr (k, j)) = k.val := by
  rfl

theorem kktStage_le {N n_x n_u : ℕ} (i : KKTIdx N n_x n_u) : kktStage i ≤ N := by
  rcases i with (⟨k, _⟩ | ⟨k, _⟩) | ⟨k, _⟩ <;> simp <;> omega

/-! ### 2. Stage Extractors and Constructors on `EuclideanSpace ℝ` -/

section VectorOps

variable {N n_x n_u : ℕ}

/-- Extract state vector `x_k ∈ ℝ^{n_x}` from a stacked primal vector `z`. -/
def primalState (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin n_x) :=
  WithLp.toLp 2 fun j ↦ z.ofLp (Sum.inl (k, j))

/-- Extract control vector `u_k ∈ ℝ^{n_u}` from a stacked primal vector `z`. -/
def primalCtrl (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N) :
    EuclideanSpace ℝ (Fin n_u) :=
  WithLp.toLp 2 fun j ↦ z.ofLp (Sum.inr (k, j))

/-- Assemble a stacked primal vector `z` from state stages `x` and control stages `u`. -/
def primalOf (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (PrimalIdx N n_x n_u) :=
  WithLp.toLp 2 fun
    | Sum.inl (k, j) => (x k).ofLp j
    | Sum.inr (k, j) => (u k).ofLp j

/-- Extract dual multiplier `λ_k ∈ ℝ^{n_x}` from a stacked dual vector `λ`. -/
def dualStage (lam : EuclideanSpace ℝ (DualIdx N n_x)) (k : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin n_x) :=
  WithLp.toLp 2 fun j ↦ lam.ofLp (k, j)

/-- Assemble a stacked dual vector `λ` from stage multipliers `lam_k`. -/
def dualOf (lam : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)) :
    EuclideanSpace ℝ (DualIdx N n_x) :=
  WithLp.toLp 2 fun p ↦ (lam p.1).ofLp p.2

/-- Extract primal component `z` from a primal--dual pair `w = (z, λ)`. -/
def kktPrimal (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (PrimalIdx N n_x n_u) :=
  WithLp.toLp 2 fun i ↦ w.ofLp (Sum.inl i)

/-- Extract dual component `λ` from a primal--dual pair `w = (z, λ)`. -/
def kktDual (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (DualIdx N n_x) :=
  WithLp.toLp 2 fun i ↦ w.ofLp (Sum.inr i)

/-- Stack a primal vector `z` and dual vector `λ` into `EuclideanSpace ℝ (KKTIdx N n_x n_u)`. -/
def kktPair (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
    (lam : EuclideanSpace ℝ (DualIdx N n_x)) :
    EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
  WithLp.toLp 2 fun
    | Sum.inl i => z.ofLp i
    | Sum.inr j => lam.ofLp j

@[simp]
theorem primalState_ofLp (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
    (k : Fin (N + 1)) (j : Fin n_x) :
    (primalState z k).ofLp j = z.ofLp (Sum.inl (k, j)) := by
  rfl

@[simp]
theorem primalCtrl_ofLp (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
    (k : Fin N) (j : Fin n_u) :
    (primalCtrl z k).ofLp j = z.ofLp (Sum.inr (k, j)) := by
  rfl

@[simp]
theorem primalOf_ofLp_inl (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) (k : Fin (N + 1)) (j : Fin n_x) :
    (primalOf x u).ofLp (Sum.inl (k, j)) = (x k).ofLp j := by
  rfl

@[simp]
theorem primalOf_ofLp_inr (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) (k : Fin N) (j : Fin n_u) :
    (primalOf x u).ofLp (Sum.inr (k, j)) = (u k).ofLp j := by
  rfl

@[simp]
theorem primalState_primalOf (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) (k : Fin (N + 1)) :
    primalState (primalOf x u) k = x k := by
  ext j; rfl

@[simp]
theorem primalCtrl_primalOf (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
    (u : Fin N → EuclideanSpace ℝ (Fin n_u)) (k : Fin N) :
    primalCtrl (primalOf x u) k = u k := by
  ext j; rfl

@[simp]
theorem primalOf_primalState_primalCtrl (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    primalOf (primalState z) (primalCtrl z) = z := by
  ext i; rcases i with ⟨k, j⟩ | ⟨k, j⟩ <;> rfl

@[simp]
theorem dualStage_ofLp (lam : EuclideanSpace ℝ (DualIdx N n_x))
    (k : Fin (N + 1)) (j : Fin n_x) :
    (dualStage lam k).ofLp j = lam.ofLp (k, j) := by
  rfl

@[simp]
theorem dualOf_ofLp (lam : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x))
    (k : Fin (N + 1)) (j : Fin n_x) :
    (dualOf lam).ofLp (k, j) = (lam k).ofLp j := by
  rfl

@[simp]
theorem dualStage_dualOf (lam : Fin (N + 1) → EuclideanSpace ℝ (Fin n_x)) (k : Fin (N + 1)) :
    dualStage (dualOf lam) k = lam k := by
  ext j; rfl

@[simp]
theorem dualOf_dualStage (lam : EuclideanSpace ℝ (DualIdx N n_x)) :
    dualOf (dualStage lam) = lam := by
  ext ⟨k, j⟩; rfl

@[simp]
theorem kktPrimal_ofLp (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (i : PrimalIdx N n_x n_u) :
    (kktPrimal w).ofLp i = w.ofLp (Sum.inl i) := by
  rfl

@[simp]
theorem kktDual_ofLp (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (i : DualIdx N n_x) :
    (kktDual w).ofLp i = w.ofLp (Sum.inr i) := by
  rfl

@[simp]
theorem kktPair_ofLp_inl (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
    (lam : EuclideanSpace ℝ (DualIdx N n_x)) (i : PrimalIdx N n_x n_u) :
    (kktPair z lam).ofLp (Sum.inl i) = z.ofLp i := by
  rfl

@[simp]
theorem kktPair_ofLp_inr (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
    (lam : EuclideanSpace ℝ (DualIdx N n_x)) (i : DualIdx N n_x) :
    (kktPair z lam).ofLp (Sum.inr i) = lam.ofLp i := by
  rfl

@[simp]
theorem kktPrimal_kktPair (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
    (lam : EuclideanSpace ℝ (DualIdx N n_x)) :
    kktPrimal (kktPair z lam) = z := by
  ext i; rfl

@[simp]
theorem kktDual_kktPair (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
    (lam : EuclideanSpace ℝ (DualIdx N n_x)) :
    kktDual (kktPair z lam) = lam := by
  ext i; rfl

@[simp]
theorem kktPair_kktPrimal_kktDual (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktPair (kktPrimal w) (kktDual w) = w := by
  ext i; rcases i with i | i <;> rfl

@[simp]
theorem kktPrimal_zero :
    kktPrimal (0 : EuclideanSpace ℝ (KKTIdx N n_x n_u)) = 0 := by
  ext i; rfl

@[simp]
theorem kktDual_zero :
    kktDual (0 : EuclideanSpace ℝ (KKTIdx N n_x n_u)) = 0 := by
  ext i; rfl

@[simp]
theorem kktPair_zero :
    kktPair (0 : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
      (0 : EuclideanSpace ℝ (DualIdx N n_x)) = 0 := by
  ext i; rcases i with i | i <;> rfl

@[simp]
theorem kktPrimal_add (w₁ w₂ : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktPrimal (w₁ + w₂) = kktPrimal w₁ + kktPrimal w₂ := by
  ext i; rfl

@[simp]
theorem kktDual_add (w₁ w₂ : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktDual (w₁ + w₂) = kktDual w₁ + kktDual w₂ := by
  ext i; rfl

@[simp]
theorem kktPrimal_sub (w₁ w₂ : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktPrimal (w₁ - w₂) = kktPrimal w₁ - kktPrimal w₂ := by
  ext i; rfl

@[simp]
theorem kktDual_sub (w₁ w₂ : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktDual (w₁ - w₂) = kktDual w₁ - kktDual w₂ := by
  ext i; rfl

@[simp]
theorem kktPrimal_smul (c : ℝ) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktPrimal (c • w) = c • kktPrimal w := by
  ext i; rfl

@[simp]
theorem kktDual_smul (c : ℝ) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktDual (c • w) = c • kktDual w := by
  ext i; rfl

@[simp]
theorem kktPair_add (z₁ z₂ : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
    (l₁ l₂ : EuclideanSpace ℝ (DualIdx N n_x)) :
    kktPair (z₁ + z₂) (l₁ + l₂) = kktPair z₁ l₁ + kktPair z₂ l₂ := by
  ext i; rcases i with i | i <;> rfl

@[simp]
theorem kktPair_sub (z₁ z₂ : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
    (l₁ l₂ : EuclideanSpace ℝ (DualIdx N n_x)) :
    kktPair (z₁ - z₂) (l₁ - l₂) = kktPair z₁ l₁ - kktPair z₂ l₂ := by
  ext i; rcases i with i | i <;> rfl

@[simp]
theorem kktPair_smul (c : ℝ) (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u))
    (lam : EuclideanSpace ℝ (DualIdx N n_x)) :
    kktPair (c • z) (c • lam) = c • kktPair z lam := by
  ext i; rcases i with i | i <;> rfl

@[simp]
theorem primalState_zero (k : Fin (N + 1)) :
    primalState (0 : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) k = 0 := by
  ext j; rfl

@[simp]
theorem primalCtrl_zero (k : Fin N) :
    primalCtrl (0 : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) k = 0 := by
  ext j; rfl

@[simp]
theorem primalState_add (z₁ z₂ : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin (N + 1)) :
    primalState (z₁ + z₂) k = primalState z₁ k + primalState z₂ k := by
  ext j; rfl

@[simp]
theorem primalCtrl_add (z₁ z₂ : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N) :
    primalCtrl (z₁ + z₂) k = primalCtrl z₁ k + primalCtrl z₂ k := by
  ext j; rfl

@[simp]
theorem primalState_sub (z₁ z₂ : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin (N + 1)) :
    primalState (z₁ - z₂) k = primalState z₁ k - primalState z₂ k := by
  ext j; rfl

@[simp]
theorem primalCtrl_sub (z₁ z₂ : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N) :
    primalCtrl (z₁ - z₂) k = primalCtrl z₁ k - primalCtrl z₂ k := by
  ext j; rfl

@[simp]
theorem primalState_smul (c : ℝ) (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin (N + 1)) :
    primalState (c • z) k = c • primalState z k := by
  ext j; rfl

@[simp]
theorem primalCtrl_smul (c : ℝ) (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N) :
    primalCtrl (c • z) k = c • primalCtrl z k := by
  ext j; rfl

@[simp]
theorem dualStage_zero (k : Fin (N + 1)) :
    dualStage (0 : EuclideanSpace ℝ (DualIdx N n_x)) k = 0 := by
  ext j; rfl

@[simp]
theorem dualStage_add (l₁ l₂ : EuclideanSpace ℝ (DualIdx N n_x)) (k : Fin (N + 1)) :
    dualStage (l₁ + l₂) k = dualStage l₁ k + dualStage l₂ k := by
  ext j; rfl

@[simp]
theorem dualStage_sub (l₁ l₂ : EuclideanSpace ℝ (DualIdx N n_x)) (k : Fin (N + 1)) :
    dualStage (l₁ - l₂) k = dualStage l₁ k - dualStage l₂ k := by
  ext j; rfl

@[simp]
theorem dualStage_smul (c : ℝ) (lam : EuclideanSpace ℝ (DualIdx N n_x)) (k : Fin (N + 1)) :
    dualStage (c • lam) k = c • dualStage lam k := by
  ext j; rfl

/-- Squared Euclidean norm decomposition of a primal vector into stage states and controls. -/
theorem norm_sq_primal (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    ‖z‖ ^ 2 = (∑ k : Fin (N + 1), ‖primalState z k‖ ^ 2) +
      ∑ k : Fin N, ‖primalCtrl z k‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- Squared Euclidean norm decomposition of a dual vector into stage multipliers. -/
theorem norm_sq_dual (lam : EuclideanSpace ℝ (DualIdx N n_x)) :
    ‖lam‖ ^ 2 = ∑ k : Fin (N + 1), ‖dualStage lam k‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- Squared Euclidean norm decomposition of a primal--dual KKT vector. -/
theorem norm_sq_kkt (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ‖w‖ ^ 2 = ‖kktPrimal w‖ ^ 2 + ‖kktDual w‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  rfl

/-- Inner product decomposition on `EuclideanSpace ℝ (KKTIdx N n_x n_u)`. -/
theorem inner_kkt (w₁ w₂ : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ⟪w₁, w₂⟫_ℝ = ⟪kktPrimal w₁, kktPrimal w₂⟫_ℝ + ⟪kktDual w₁, kktDual w₂⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_sum_type]
  rfl

/-- Inner product decomposition on `EuclideanSpace ℝ (PrimalIdx N n_x n_u)`. -/
theorem inner_primal (z₁ z₂ : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    ⟪z₁, z₂⟫_ℝ = (∑ k : Fin (N + 1), ⟪primalState z₁ k, primalState z₂ k⟫_ℝ) +
      ∑ k : Fin N, ⟪primalCtrl z₁ k, primalCtrl z₂ k⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- Inner product decomposition on `EuclideanSpace ℝ (DualIdx N n_x)`. -/
theorem inner_dual (l₁ l₂ : EuclideanSpace ℝ (DualIdx N n_x)) :
    ⟪l₁, l₂⟫_ℝ = ∑ k : Fin (N + 1), ⟪dualStage l₁ k, dualStage l₂ k⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_prod_type]
  rfl

theorem norm_kktPrimal_le (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ‖kktPrimal w‖ ≤ ‖w‖ := by
  have h : ‖kktPrimal w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_kkt]; linarith [sq_nonneg ‖kktDual w‖]
  nlinarith [norm_nonneg (kktPrimal w), norm_nonneg w]

theorem norm_kktDual_le (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ‖kktDual w‖ ≤ ‖w‖ := by
  have h : ‖kktDual w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sq_kkt]; linarith [sq_nonneg ‖kktPrimal w‖]
  nlinarith [norm_nonneg (kktDual w), norm_nonneg w]

theorem norm_primalState_le (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin (N + 1)) :
    ‖primalState z k‖ ≤ ‖z‖ := by
  have h1 : ‖primalState z k‖ ^ 2 ≤ ∑ j : Fin (N + 1), ‖primalState z j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖primalState z j‖) (Finset.mem_univ k)
  have h2 : (0 : ℝ) ≤ ∑ j : Fin N, ‖primalCtrl z j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h : ‖primalState z k‖ ^ 2 ≤ ‖z‖ ^ 2 := by rw [norm_sq_primal]; linarith
  nlinarith [norm_nonneg (primalState z k), norm_nonneg z]

theorem norm_primalCtrl_le (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N) :
    ‖primalCtrl z k‖ ≤ ‖z‖ := by
  have h1 : ‖primalCtrl z k‖ ^ 2 ≤ ∑ j : Fin N, ‖primalCtrl z j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖primalCtrl z j‖) (Finset.mem_univ k)
  have h2 : (0 : ℝ) ≤ ∑ j : Fin (N + 1), ‖primalState z j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h : ‖primalCtrl z k‖ ^ 2 ≤ ‖z‖ ^ 2 := by rw [norm_sq_primal]; linarith
  nlinarith [norm_nonneg (primalCtrl z k), norm_nonneg z]

theorem norm_dualStage_le (lam : EuclideanSpace ℝ (DualIdx N n_x)) (k : Fin (N + 1)) :
    ‖dualStage lam k‖ ≤ ‖lam‖ := by
  have h : ‖dualStage lam k‖ ^ 2 ≤ ‖lam‖ ^ 2 := by
    rw [norm_sq_dual]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖dualStage lam j‖) (Finset.mem_univ k)
  nlinarith [norm_nonneg (dualStage lam k), norm_nonneg lam]

/-- Continuous linear map extracting `primalState · k`. -/
noncomputable def primalStateCLM (k : Fin (N + 1)) :
    EuclideanSpace ℝ (PrimalIdx N n_x n_u) →L[ℝ] EuclideanSpace ℝ (Fin n_x) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ primalState z k
      map_add' := fun z₁ z₂ ↦ primalState_add z₁ z₂ k
      map_smul' := fun c z ↦ primalState_smul c z k }

/-- Continuous linear map extracting `primalCtrl · k`. -/
noncomputable def primalCtrlCLM (k : Fin N) :
    EuclideanSpace ℝ (PrimalIdx N n_x n_u) →L[ℝ] EuclideanSpace ℝ (Fin n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ primalCtrl z k
      map_add' := fun z₁ z₂ ↦ primalCtrl_add z₁ z₂ k
      map_smul' := fun c z ↦ primalCtrl_smul c z k }

/-- Continuous linear map extracting `dualStage · k`. -/
noncomputable def dualStageCLM (k : Fin (N + 1)) :
    EuclideanSpace ℝ (DualIdx N n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun lam ↦ dualStage lam k
      map_add' := fun l₁ l₂ ↦ dualStage_add l₁ l₂ k
      map_smul' := fun c lam ↦ dualStage_smul c lam k }

/-- Continuous linear map extracting `kktPrimal`. -/
noncomputable def kktPrimalCLM :
    EuclideanSpace ℝ (KKTIdx N n_x n_u) →L[ℝ] EuclideanSpace ℝ (PrimalIdx N n_x n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := kktPrimal
      map_add' := kktPrimal_add
      map_smul' := kktPrimal_smul }

/-- Continuous linear map extracting `kktDual`. -/
noncomputable def kktDualCLM :
    EuclideanSpace ℝ (KKTIdx N n_x n_u) →L[ℝ] EuclideanSpace ℝ (DualIdx N n_x) :=
  LinearMap.toContinuousLinearMap
    { toFun := kktDual
      map_add' := kktDual_add
      map_smul' := kktDual_smul }

@[simp]
theorem primalStateCLM_apply (k : Fin (N + 1)) (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    primalStateCLM k z = primalState z k := by
  rfl

@[simp]
theorem primalCtrlCLM_apply (k : Fin N) (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    primalCtrlCLM k z = primalCtrl z k := by
  rfl

@[simp]
theorem dualStageCLM_apply (k : Fin (N + 1)) (lam : EuclideanSpace ℝ (DualIdx N n_x)) :
    dualStageCLM k lam = dualStage lam k := by
  rfl

@[simp]
theorem kktPrimalCLM_apply (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktPrimalCLM w = kktPrimal w := by
  rfl

@[simp]
theorem kktDualCLM_apply (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktDualCLM w = kktDual w := by
  rfl

/-- Stagewise primal block `z_k = (x_k; u_k) ∈ ℝ^{n_x + n_u}` for `k < N`. -/
def stagePrimal (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N) :
    EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
  WithLp.toLp 2 fun
    | Sum.inl j => (primalState z k.castSucc).ofLp j
    | Sum.inr j => (primalCtrl z k).ofLp j

@[simp]
theorem stagePrimal_ofLp_inl (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N)
    (j : Fin n_x) :
    (stagePrimal z k).ofLp (Sum.inl j) = (primalState z k.castSucc).ofLp j := by
  rfl

@[simp]
theorem stagePrimal_ofLp_inr (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N)
    (j : Fin n_u) :
    (stagePrimal z k).ofLp (Sum.inr j) = (primalCtrl z k).ofLp j := by
  rfl

theorem norm_sq_stagePrimal (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N) :
    ‖stagePrimal z k‖ ^ 2 = ‖primalState z k.castSucc‖ ^ 2 + ‖primalCtrl z k‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  rfl

end VectorOps

/-! ### 3. Matrix Representation of Continuous Linear Maps on Euclidean Spaces -/

/-- Matrix representing a continuous linear map between finite-dimensional Euclidean spaces in
the standard orthonormal bases. -/
noncomputable def linearMapToMatrix {ι κ : Type*} [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) : Matrix κ ι ℝ :=
  Matrix.of fun i j ↦ (L (EuclideanSpace.single j 1)).ofLp i

theorem linearMapToMatrix_apply {ι κ : Type*} [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (i : κ) (j : ι) :
    linearMapToMatrix L i j = (L (EuclideanSpace.single j 1)).ofLp i := by
  rfl

@[simp]
theorem toEuclideanLin_linearMapToMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    (linearMapToMatrix L).toEuclideanLin v = L v := by
  have hv : v = ∑ j : ι, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ext i
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  change (linearMapToMatrix L).mulVec v.ofLp i = _
  simp only [Matrix.mulVec, dotProduct, linearMapToMatrix_apply, mul_comm]

theorem l2_opNorm_linearMapToMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    ‖linearMapToMatrix L‖ = ‖L‖ := by
  rw [Matrix.l2_opNorm_def]
  congr 1
  ext v i
  exact congrArg (fun w ↦ w.ofLp i) (toEuclideanLin_linearMapToMatrix L v)

/-! ### 4. Nonlinear Optimal Control Problem, Lagrangian, and Derivatives -/

/-- Finite-horizon discrete-time nonlinear optimal control problem \eqref{eq:main-problem}:
$$\min \sum_{k=0}^{N-1} g_k(x_k, u_k) + g_N(x_N) \quad \text{s.t.}\quad x_0 = \bar{x}_0,\;
  x_{k+1} = f_k(x_k, u_k).$$ -/
@[ext]
structure NonlinearOCP (N n_x n_u : ℕ) where
  /-- Prescribed initial state $\bar{\bm{x}}_0 \in \mathbb{R}^{n_x}$. -/
  xBar0 : EuclideanSpace ℝ (Fin n_x)
  /-- Stage cost functions $g_k : \mathbb{R}^{n_x} \times \mathbb{R}^{n_u} \to \mathbb{R}$. -/
  stageCost : Fin N → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) → ℝ
  /-- Terminal cost function $g_N : \mathbb{R}^{n_x} \to \mathbb{R}$. -/
  termCost : EuclideanSpace ℝ (Fin n_x) → ℝ
  /-- Stage dynamics $f_k : \mathbb{R}^{n_x} \times \mathbb{R}^{n_u} \to \mathbb{R}^{n_x}$. -/
  dyn : Fin N → EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_u) →
    EuclideanSpace ℝ (Fin n_x)

namespace NonlinearOCP

variable {N n_x n_u : ℕ} (ocp : NonlinearOCP N n_x n_u)

/-- Total objective function
$g(\bm{z}) = \sum_{k=0}^{N-1} g_k(\bm{x}_k, \bm{u}_k) + g_N(\bm{x}_N)$. -/
def obj (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) : ℝ :=
  (∑ k : Fin N, ocp.stageCost k (primalState z k.castSucc) (primalCtrl z k)) +
    ocp.termCost (primalState z (Fin.last N))

theorem obj_def (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    ocp.obj z = (∑ k : Fin N, ocp.stageCost k (primalState z k.castSucc) (primalCtrl z k)) +
      ocp.termCost (primalState z (Fin.last N)) := by
  rfl

/-- Equality constraint map $f(\bm{z}) \in \mathbb{R}^{(N+1)n_x}$ with stage-$0$ entry
$\bm{x}_0 - \bar{\bm{x}}_0$ and stage-$(k+1)$ entry $\bm{x}_{k+1} - f_k(\bm{x}_k, \bm{u}_k)$. -/
def constraint (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    EuclideanSpace ℝ (DualIdx N n_x) :=
  dualOf fun k ↦
    Fin.cases (primalState z 0 - ocp.xBar0)
      (fun j ↦ primalState z j.succ - ocp.dyn j (primalState z j.castSucc) (primalCtrl z j)) k

@[simp]
theorem dualStage_constraint_zero (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    dualStage (ocp.constraint z) 0 = primalState z 0 - ocp.xBar0 := by
  simp [constraint]

@[simp]
theorem dualStage_constraint_succ (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (j : Fin N) :
    dualStage (ocp.constraint z) j.succ =
      primalState z j.succ - ocp.dyn j (primalState z j.castSucc) (primalCtrl z j) := by
  simp [constraint]

/-- Standard Lagrangian
$\mathcal{L}(\bm{z}, \bm{\lambda}) = g(\bm{z}) + \bm{\lambda}^T f(\bm{z})$. -/
noncomputable def lagrangian (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) : ℝ :=
  ocp.obj (kktPrimal w) + ⟪kktDual w, ocp.constraint (kktPrimal w)⟫_ℝ

theorem lagrangian_def (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ocp.lagrangian w = ocp.obj (kktPrimal w) + ⟪kktDual w, ocp.constraint (kktPrimal w)⟫_ℝ := by
  rfl

/-- Full primal--dual gradient $\nabla \mathcal{L}(\bm{z}, \bm{\lambda})$. -/
noncomputable def gradL (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
  gradient ocp.lagrangian w

theorem gradL_def (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ocp.gradL w = gradient ocp.lagrangian w := by
  rfl

/-- Primal gradient $\nabla_{\bm{z}} \mathcal{L}(\bm{z}, \bm{\lambda})$. -/
noncomputable def gradLPrimal (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (PrimalIdx N n_x n_u) :=
  kktPrimal (ocp.gradL w)

/-- Dual gradient $\nabla_{\bm{\lambda}} \mathcal{L}(\bm{z}, \bm{\lambda})$. -/
noncomputable def gradLDual (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (DualIdx N n_x) :=
  kktDual (ocp.gradL w)

theorem gradLPrimal_def (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ocp.gradLPrimal w = kktPrimal (ocp.gradL w) := by
  rfl

theorem gradLDual_def (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ocp.gradLDual w = kktDual (ocp.gradL w) := by
  rfl

@[simp]
theorem kktPrimal_gradL (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktPrimal (ocp.gradL w) = ocp.gradLPrimal w := by
  rfl

@[simp]
theorem kktDual_gradL (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktDual (ocp.gradL w) = ocp.gradLDual w := by
  rfl

/-- Exact augmented Lagrangian merit function \eqref{eq:augmentedLagrangian}:
$$\mathcal{L}_{\bm{\eta}}(\bm{z}, \bm{\lambda}) = \mathcal{L}(\bm{z}, \bm{\lambda})
  + \frac{\eta_1}{2}\|\nabla_{\bm{\lambda}} \mathcal{L}(\bm{z}, \bm{\lambda})\|^2
  + \frac{\eta_2}{2}\|\nabla_{\bm{z}} \mathcal{L}(\bm{z}, \bm{\lambda})\|^2.$$ -/
noncomputable def augLagrangian (η₁ η₂ : ℝ) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) : ℝ :=
  ocp.lagrangian w + (η₁ / 2) * ‖ocp.gradLDual w‖ ^ 2 + (η₂ / 2) * ‖ocp.gradLPrimal w‖ ^ 2

theorem augLagrangian_def (η₁ η₂ : ℝ) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ocp.augLagrangian η₁ η₂ w = ocp.lagrangian w +
      (η₁ / 2) * ‖ocp.gradLDual w‖ ^ 2 + (η₂ / 2) * ‖ocp.gradLPrimal w‖ ^ 2 := by
  rfl

/-- Gradient $\nabla \mathcal{L}_{\bm{\eta}}(\bm{z}, \bm{\lambda})$ of the exact augmented
Lagrangian. -/
noncomputable def gradAugL (η₁ η₂ : ℝ) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
  gradient (ocp.augLagrangian η₁ η₂) w

theorem gradAugL_def (η₁ η₂ : ℝ) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ocp.gradAugL η₁ η₂ w = gradient (ocp.augLagrangian η₁ η₂) w := by
  rfl

/-- State dynamics Jacobian
$A_k(\bm{x}_k, \bm{u}_k) = \nabla_{\bm{x}_k} f_k(\bm{x}_k, \bm{u}_k)$. -/
noncomputable def stageA (k : Fin N) (x : EuclideanSpace ℝ (Fin n_x))
    (u : EuclideanSpace ℝ (Fin n_u)) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  linearMapToMatrix (fderiv ℝ (fun x' ↦ ocp.dyn k x' u) x)

theorem stageA_def (k : Fin N) (x : EuclideanSpace ℝ (Fin n_x))
    (u : EuclideanSpace ℝ (Fin n_u)) :
    ocp.stageA k x u = linearMapToMatrix (fderiv ℝ (fun x' ↦ ocp.dyn k x' u) x) := by
  rfl

/-- Control dynamics Jacobian
$B_k(\bm{x}_k, \bm{u}_k) = \nabla_{\bm{u}_k} f_k(\bm{x}_k, \bm{u}_k)$. -/
noncomputable def stageB (k : Fin N) (x : EuclideanSpace ℝ (Fin n_x))
    (u : EuclideanSpace ℝ (Fin n_u)) : Matrix (Fin n_x) (Fin n_u) ℝ :=
  linearMapToMatrix (fderiv ℝ (fun u' ↦ ocp.dyn k x u') u)

theorem stageB_def (k : Fin N) (x : EuclideanSpace ℝ (Fin n_x))
    (u : EuclideanSpace ℝ (Fin n_u)) :
    ocp.stageB k x u = linearMapToMatrix (fderiv ℝ (fun u' ↦ ocp.dyn k x u') u) := by
  rfl

/-- Full constraint Jacobian $G(\bm{z}) = \nabla_{\bm{z}} f(\bm{z})$. -/
noncomputable def constraintJac (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ :=
  linearMapToMatrix (fderiv ℝ ocp.constraint z)

theorem constraintJac_def (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    ocp.constraintJac z = linearMapToMatrix (fderiv ℝ ocp.constraint z) := by
  rfl

/-- Primal Lagrangian Hessian
$H(\bm{z}, \bm{\lambda}) = \nabla_{\bm{z}}^2 \mathcal{L}(\bm{z}, \bm{\lambda})$. -/
noncomputable def hessianL (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ :=
  linearMapToMatrix
    (fderiv ℝ (fun z' ↦ ocp.gradLPrimal (kktPair z' (kktDual w))) (kktPrimal w))

theorem hessianL_def (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ocp.hessianL w = linearMapToMatrix
      (fderiv ℝ (fun z' ↦ ocp.gradLPrimal (kktPair z' (kktDual w))) (kktPrimal w)) := by
  rfl

/-- Stage-$k$ Lagrangian function
$\mathcal{L}_k(\bm{x}_k, \bm{u}_k; \bm{\lambda}_{k+1}) = g_k(\bm{x}_k, \bm{u}_k)
 - \langle \bm{\lambda}_{k+1}, f_k(\bm{x}_k, \bm{u}_k) \rangle$ (whose Hessian in
$(\bm{x}_k, \bm{u}_k)$ equals $H_k(\bm{z}_k, \bm{\lambda}_{k+1})$). -/
noncomputable def stageLagrangian (k : Fin N) (lamNext : EuclideanSpace ℝ (Fin n_x))
    (zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u)) : ℝ :=
  let x : EuclideanSpace ℝ (Fin n_x) := WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j)
  let u : EuclideanSpace ℝ (Fin n_u) := WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)
  ocp.stageCost k x u - ⟪lamNext, ocp.dyn k x u⟫_ℝ

theorem stageLagrangian_def (k : Fin N) (lamNext : EuclideanSpace ℝ (Fin n_x))
    (zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u)) :
    ocp.stageLagrangian k lamNext zu =
      ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)) -
      ⟪lamNext, ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))⟫_ℝ := by
  rfl

/-- Stage-$k$ Hessian block
$H_k(\bm{z}_k, \bm{\lambda}_{k+1}) \in \mathbb{R}^{(n_x+n_u)\times(n_x+n_u)}$. -/
noncomputable def stageHessian (k : Fin N) (zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u))
    (lamNext : EuclideanSpace ℝ (Fin n_x)) :
    Matrix (Fin n_x ⊕ Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ :=
  linearMapToMatrix (fderiv ℝ (gradient (ocp.stageLagrangian k lamNext)) zu)

theorem stageHessian_def (k : Fin N) (zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u))
    (lamNext : EuclideanSpace ℝ (Fin n_x)) :
    ocp.stageHessian k zu lamNext =
      linearMapToMatrix (fderiv ℝ (gradient (ocp.stageLagrangian k lamNext)) zu) := by
  rfl

/-- Terminal Hessian block
$H_N(\bm{x}_N) = \nabla_{\bm{x}_N}^2 g_N(\bm{x}_N) \in \mathbb{R}^{n_x \times n_x}$. -/
noncomputable def termHessian (xN : EuclideanSpace ℝ (Fin n_x)) :
    Matrix (Fin n_x) (Fin n_x) ℝ :=
  linearMapToMatrix (fderiv ℝ (gradient ocp.termCost) xN)

theorem termHessian_def (xN : EuclideanSpace ℝ (Fin n_x)) :
    ocp.termHessian xN = linearMapToMatrix (fderiv ℝ (gradient ocp.termCost) xN) := by
  rfl

end NonlinearOCP

end Papers.arxiv_2609_33206
