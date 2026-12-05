module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lea Fischer, Nicolas R. Gauger, Lisa Kusch,
   "One-Shot Optimization with Additional Inequality Constraints", arXiv:2606.02925v1,
   https://arxiv.org/abs/2606.02925v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contractive Fixed-Point Formulation, Doubly Augmented Lagrangian, and Slack Elimination

Formalization of Sections 2 and 3 of Lea Fischer, Nicolas R. Gauger, and Lisa Kusch,
"One-Shot Optimization with Additional Inequality Constraints" (`arXiv:2606.02925`).

## Main declarations

- **Section 2 (Contractive fixed-point state map)**:
  - `Papers.«arxiv-2606.02925».deltaJacobian`: the shifted state Jacobian $G_y - I$.
  - `Papers.«arxiv-2606.02925».isUnit_one_sub_of_l2_opNorm_le`,
    `Papers.«arxiv-2606.02925».isUnit_deltaJacobian_of_l2_opNorm_le`: invertibility of
    $I - G_y$ and $\Delta G_y = G_y - I$ when $\|G_y\|_2 \le \rho < 1$.
  - `Papers.«arxiv-2606.02925».posDef_transpose_mul_deltaJacobian_of_l2_opNorm_le`,
    `Papers.«arxiv-2606.02925».one_sub_sq_mul_dotProduct_le_deltaJacobian`: positive definiteness
    and quantitative lower spectral bound $(1 - \rho)^2 I \preceq \Delta G_y^\top \Delta G_y$.
- **Section 3.1 (Slack variable formulation and doubly augmented Lagrangian)**:
  - `Papers.«arxiv-2606.02925».lagrangian`, `Papers.«arxiv-2606.02925».shiftedLagrangian`,
    `Papers.«arxiv-2606.02925».lagrangian_eq_shiftedLagrangian`.
  - `Papers.«arxiv-2606.02925».gradYLag`, `Papers.«arxiv-2606.02925».gradULag`,
    `Papers.«arxiv-2606.02925».gradYShifted`, `Papers.«arxiv-2606.02925».gradUShifted`,
    `Papers.«arxiv-2606.02925».IsSlackKKTFirstOrder`,
    `Papers.«arxiv-2606.02925».isSlackKKTFirstOrder_iff_shifted`.
  - `Papers.«arxiv-2606.02925».doublyAugLag`.
- **Section 3.2 (Analytical slack elimination)**:
  - `Papers.«arxiv-2606.02925».optimalSlack`, complementarity lemmas
    `optimalSlack_nonneg`, `optimalSlack_dual_nonneg`, `optimalSlack_complementarity`,
    `eq_optimalSlack_iff_kkt`, and unique global slack minimization
    `isMinOn_doublyAugLag_slack_iff`.
  - `Papers.«arxiv-2606.02925».add_optimalSlack_eq` and
    `Papers.«arxiv-2606.02925».ineq_contribution_eq`.
  - `Papers.«arxiv-2606.02925».doublyAugLagReduced`,
    `Papers.«arxiv-2606.02925».doublyAugLag_optimalSlack_eq_reduced`.

## Source correspondence

Anchored to `main.tex` (Sections 2 and 3):
- Section 2 (`\eqref{eq:problem}`, `\eqref{eq:fixedpoint}`, $\|G_y(y,u)\| \le \rho < 1$):
  `deltaJacobian`, `isUnit_one_sub_of_l2_opNorm_le`, `isUnit_deltaJacobian_of_l2_opNorm_le`,
  `posDef_transpose_mul_deltaJacobian_of_l2_opNorm_le`.
- Section 3.1 (`\eqref{eq:fo_l}`, `\eqref{eq:fo_shifted}`, `\eqref{eq:dal}`):
  `ineq_iff_exists_nonneg_slack`, `lagrangian`, `shiftedLagrangian`,
  `lagrangian_eq_shiftedLagrangian`, `IsSlackKKTFirstOrder`,
  `isSlackKKTFirstOrder_iff_shifted`, `doublyAugLag`.
- Section 3.2 (`\eqref{eq:slack_complementarity}`, `\eqref{eq:slack}`, `\label{prop1}`,
  `\label{eq:maxterm}`, `\eqref{eq:prooflag}`): `optimalSlack`, `eq_optimalSlack_iff_kkt`,
  `isMinOn_doublyAugLag_slack_iff`, `add_optimalSlack_eq`, `ineq_contribution_eq`,
  `doublyAugLagReduced`, `doublyAugLag_optimalSlack_eq_reduced`.
-/

@[expose] public section

namespace Papers.arxiv_2606_02925

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Section 2: Contractive Fixed-Point State Map -/

section ContractiveFixedPoint

/-- Shifted state Jacobian $\Delta G_y = G_y - I$. -/
def deltaJacobian {m : ℕ} (G_y : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  G_y - 1

lemma deltaJacobian_def {m : ℕ} (G_y : Matrix (Fin m) (Fin m) ℝ) :
    deltaJacobian G_y = G_y - 1 :=
  rfl

@[simp, grind =] lemma deltaJacobian_apply {m : ℕ} (G_y : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    deltaJacobian G_y i j = G_y i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j :=
  rfl

@[simp] lemma neg_deltaJacobian {m : ℕ} (G_y : Matrix (Fin m) (Fin m) ℝ) :
    -deltaJacobian G_y = 1 - G_y := by
  simp [deltaJacobian_def]

@[simp] lemma deltaJacobian_mulVec {m : ℕ} (G_y : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    deltaJacobian G_y *ᵥ y = G_y *ᵥ y - y := by
  simp [deltaJacobian_def, Matrix.sub_mulVec]

@[simp] lemma deltaJacobian_zero {m : ℕ} :
    deltaJacobian (0 : Matrix (Fin m) (Fin m) ℝ) = -1 := by
  simp [deltaJacobian_def]

@[simp] lemma deltaJacobian_one {m : ℕ} :
    deltaJacobian (1 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
  simp [deltaJacobian_def]

/-- If the $L^2$ operator norm of $G_y$ satisfies $\|G_y\| \le \rho < 1$, then $I - G_y$ is
invertible via the convergent Neumann series. -/
theorem isUnit_one_sub_of_l2_opNorm_le {m : ℕ} {G_y : Matrix (Fin m) (Fin m) ℝ}
    {ρ : ℝ} (hG : ‖G_y‖ ≤ ρ) (hρ : ρ < 1) : IsUnit (1 - G_y) := by
  have hcomplete : CompleteSpace (Matrix (Fin m) (Fin m) ℝ) :=
    FiniteDimensional.completeSpace ℝ _
  exact isUnit_one_sub_of_norm_lt_one (hG.trans_lt hρ)

/-- If $\|G_y\| \le \rho < 1$ in the $L^2$ operator norm, then $\Delta G_y = G_y - I$ is a unit
in $\mathbb{R}^{m \times m}$. -/
theorem isUnit_deltaJacobian_of_l2_opNorm_le {m : ℕ} {G_y : Matrix (Fin m) (Fin m) ℝ}
    {ρ : ℝ} (hG : ‖G_y‖ ≤ ρ) (hρ : ρ < 1) : IsUnit (deltaJacobian G_y) := by
  rw [show deltaJacobian G_y = -(1 - G_y) by simp [deltaJacobian_def]]
  exact (isUnit_one_sub_of_l2_opNorm_le hG hρ).neg

/-- Under the contraction condition $\|G_y\| \le \rho < 1$, multiplication by $\Delta G_y$ is
injective. -/
theorem mulVec_injective_deltaJacobian_of_l2_opNorm_le {m : ℕ}
    {G_y : Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ} (hG : ‖G_y‖ ≤ ρ) (hρ : ρ < 1) :
    Function.Injective (deltaJacobian G_y).mulVec :=
  Matrix.mulVec_injective_of_isUnit (isUnit_deltaJacobian_of_l2_opNorm_le hG hρ)

/-- Under $\|G_y\| \le \rho < 1$, $\Delta G_y v = 0$ if and only if $v = 0$. -/
theorem deltaJacobian_mulVec_eq_zero_iff_of_l2_opNorm_le {m : ℕ}
    {G_y : Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ} (hG : ‖G_y‖ ≤ ρ) (hρ : ρ < 1)
    {v : Fin m → ℝ} :
    deltaJacobian G_y *ᵥ v = 0 ↔ v = 0 := by
  have hinj := mulVec_injective_deltaJacobian_of_l2_opNorm_le hG hρ
  simpa using hinj.eq_iff (a := v) (b := 0)

/-- Under the contraction condition $\|G_y\| \le \rho < 1$, the normal matrix
$\Delta G_y^\top \Delta G_y$ is symmetric positive definite. -/
theorem posDef_transpose_mul_deltaJacobian_of_l2_opNorm_le {m : ℕ}
    {G_y : Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ} (hG : ‖G_y‖ ≤ ρ) (hρ : ρ < 1) :
    ((deltaJacobian G_y)ᵀ * deltaJacobian G_y).PosDef := by
  have hinj := mulVec_injective_deltaJacobian_of_l2_opNorm_le hG hρ
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (deltaJacobian G_y) hinj

/-- Quantitative lower norm bound for $\Delta G_y = G_y - I$ in Euclidean space:
$(1 - \rho) \|x\|_2 \le \|\Delta G_y x\|_2$ whenever $\|G_y\| \le \rho < 1$. -/
theorem one_sub_mul_norm_le_l2_opNorm_deltaJacobian {m : ℕ}
    {G_y : Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ} (hG : ‖G_y‖ ≤ ρ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (1 - ρ) * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaJacobian G_y) x‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) G_y
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaJacobian G_y)
  have hsub : x = T x - D x := by
    apply (WithLp.equiv 2 (Fin m → ℝ)).injective
    ext i
    simp [T, D, deltaJacobian_mulVec]
  have htri : ‖x‖ ≤ ‖T x‖ + ‖D x‖ := by
    calc
      ‖x‖ = ‖T x - D x‖ := congrArg norm hsub
      _ ≤ ‖T x‖ + ‖D x‖ := norm_sub_le _ _
  have hTx : ‖T x‖ ≤ ρ * ‖x‖ := by
    have h1 : ‖T x‖ ≤ ‖G_y‖ * ‖x‖ := by
      simpa [T, Matrix.l2_opNorm_toEuclideanCLM] using T.le_opNorm x
    exact h1.trans (mul_le_mul_of_nonneg_right hG (norm_nonneg x))
  linarith

/-- Quantitative Rayleigh lower bound $(1 - \rho)^2 (v \cdot v) \le v \cdot (\Delta G_y^\top
\Delta G_y) v$ whenever $\|G_y\| \le \rho < 1$. -/
theorem one_sub_sq_mul_dotProduct_le_deltaJacobian {m : ℕ}
    {G_y : Matrix (Fin m) (Fin m) ℝ} {ρ : ℝ} (hG : ‖G_y‖ ≤ ρ) (hρ : ρ < 1)
    (v : Fin m → ℝ) :
    (1 - ρ) ^ 2 * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (((deltaJacobian G_y)ᵀ * deltaJacobian G_y) *ᵥ v) := by
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have hnorm : (1 - ρ) * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaJacobian G_y) x‖ :=
    one_sub_mul_norm_le_l2_opNorm_deltaJacobian hG x
  have hsq : ((1 - ρ) * ‖x‖) ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaJacobian G_y) x‖ ^ 2 := by
    refine sq_le_sq' ?_ hnorm
    have h1 : 0 ≤ (1 - ρ) * ‖x‖ := mul_nonneg (sub_nonneg.mpr hρ.le) (norm_nonneg x)
    linarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaJacobian G_y) x)]
  have hxsq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, dotProduct, sq]
  have hDxsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaJacobian G_y) x‖ ^ 2 =
      v ⬝ᵥ (((deltaJacobian G_y)ᵀ * deltaJacobian G_y) *ᵥ v) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : (∑ i : Fin m, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaJacobian G_y) x) i‖ ^ 2) =
        (deltaJacobian G_y *ᵥ v) ⬝ᵥ (deltaJacobian G_y *ᵥ v) := by
      simp [x, dotProduct, sq]
    rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec,
      dotProduct_comm _ v]
  calc
    (1 - ρ) ^ 2 * (v ⬝ᵥ v) = ((1 - ρ) * ‖x‖) ^ 2 := by rw [mul_pow, hxsq]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaJacobian G_y) x‖ ^ 2 := hsq
    _ = v ⬝ᵥ (((deltaJacobian G_y)ᵀ * deltaJacobian G_y) *ᵥ v) := hDxsq

end ContractiveFixedPoint

/-! ### Section 3.1: Slack Variable Formulation and Doubly Augmented Lagrangian -/

section SlackAndLagrangian

/-- Equivalence between the inequality constraint $k \le 0$ and existence of a nonnegative slack
vector $l \ge 0$ satisfying $k + l = 0$. -/
theorem ineq_iff_exists_nonneg_slack {r : ℕ} (k : Fin r → ℝ) :
    k ≤ 0 ↔ ∃ l : Fin r → ℝ, 0 ≤ l ∧ k + l = 0 := by
  constructor
  · intro hk
    refine ⟨-k, fun i ↦ ?_, add_neg_cancel k⟩
    exact neg_nonneg.mpr (hk i)
  · rintro ⟨l, hl, hkl⟩ i
    have hi : k i + l i = 0 := congr_fun hkl i
    have hli : 0 ≤ l i := hl i
    change k i ≤ 0
    linarith

/-- Continuous linear map $v \mapsto w \cdot v$ on $\mathbb{R}^d$. -/
def dotProductCLM {d : ℕ} (w : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i

lemma dotProductCLM_def {d : ℕ} (w : Fin d → ℝ) :
    dotProductCLM w =
      ∑ i : Fin d, w i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i :=
  rfl

@[simp, grind =] lemma dotProductCLM_apply {d : ℕ} (w v : Fin d → ℝ) :
    dotProductCLM w v = w ⬝ᵥ v := by
  simp [dotProductCLM_def, dotProduct]

lemma dotProductCLM_single {d : ℕ} (w : Fin d → ℝ) (i : Fin d) :
    dotProductCLM w (Pi.single i (1 : ℝ)) = w i := by
  simp [dotProductCLM_apply]

@[simp] lemma dotProductCLM_zero {d : ℕ} : dotProductCLM (0 : Fin d → ℝ) = 0 := by
  ext v
  simp

lemma dotProductCLM_eq_zero_iff {d : ℕ} {w : Fin d → ℝ} :
    dotProductCLM w = 0 ↔ w = 0 := by
  constructor
  · intro h
    ext i
    simpa using congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i (1 : ℝ))) h
  · rintro rfl
    simp

lemma clm_eq_dotProductCLM {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) :
    L = dotProductCLM (fun i ↦ L (Pi.single i (1 : ℝ))) := by
  ext v
  rw [dotProductCLM_apply]
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [map_sum, map_smul, dotProduct, mul_comm]

lemma clm_eq_zero_iff_single {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) :
    L = 0 ↔ (fun i ↦ L (Pi.single i (1 : ℝ))) = 0 := by
  constructor
  · intro h
    ext i
    simp [h]
  · intro h
    rw [clm_eq_dotProductCLM L, h, dotProductCLM_zero]

lemma hasFDerivAt_dotProduct {d : ℕ} (w x : Fin d → ℝ) :
    HasFDerivAt (fun v : Fin d → ℝ ↦ w ⬝ᵥ v) (dotProductCLM w) x := by
  have heq : (fun v : Fin d → ℝ ↦ w ⬝ᵥ v) = dotProductCLM w := by
    ext v
    simp
  rw [heq]
  exact (dotProductCLM w).hasFDerivAt

/-- Standard slack-variable Lagrangian:
$\mathcal{L}(y, u, \lambda, \mu, l) =
f(y,u) + \lambda^\top (G(y,u) - y) + \mu^\top (k(y,u) + l)$. -/
def lagrangian {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) : ℝ :=
  f y u + lam ⬝ᵥ (G y u - y) + mu ⬝ᵥ (k y u + l)

lemma lagrangian_def {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    lagrangian f G k y u lam mu l =
      f y u + lam ⬝ᵥ (G y u - y) + mu ⬝ᵥ (k y u + l) :=
  rfl

/-- Shifted Lagrangian $\mathcal{N}(y, u, \lambda, \mu) = f(y,u) + \lambda^\top G(y,u) +
\mu^\top k(y,u)$. -/
def shiftedLagrangian {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) : ℝ :=
  f y u + lam ⬝ᵥ G y u + mu ⬝ᵥ k y u

lemma shiftedLagrangian_def {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    shiftedLagrangian f G k y u lam mu = f y u + lam ⬝ᵥ G y u + mu ⬝ᵥ k y u :=
  rfl

/-- Algebraic identity relating the standard and shifted Lagrangians:
$\mathcal{L}(y,u,\lambda,\mu,l) = \mathcal{N}(y,u,\lambda,\mu) - \lambda^\top y + \mu^\top l$. -/
theorem lagrangian_eq_shiftedLagrangian {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    lagrangian f G k y u lam mu l =
      shiftedLagrangian f G k y u lam mu - lam ⬝ᵥ y + mu ⬝ᵥ l := by
  simp only [lagrangian_def, shiftedLagrangian_def, dotProduct_sub, dotProduct_add]
  ring

/-- State gradient $\nabla_y \mathcal{L}(y, u, \lambda, \mu)$ extracted from coordinate directional
derivatives of `lagrangian`. Since $l$ enters additively as $\mu^\top l$, this gradient is
independent of $l$. -/
noncomputable def gradYLag {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) : Fin m → ℝ :=
  fun i ↦ fderiv ℝ (fun y' ↦ lagrangian f G k y' u lam mu 0) y (Pi.single i 1)

lemma gradYLag_def {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    gradYLag f G k y u lam mu =
      fun i ↦ fderiv ℝ (fun y' ↦ lagrangian f G k y' u lam mu 0) y (Pi.single i 1) :=
  rfl

@[simp, grind =] lemma gradYLag_apply {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) (i : Fin m) :
    gradYLag f G k y u lam mu i =
      fderiv ℝ (fun y' ↦ lagrangian f G k y' u lam mu 0) y (Pi.single i 1) :=
  rfl

/-- Design gradient $\nabla_u \mathcal{L}(y, u, \lambda, \mu)$ extracted from coordinate directional
derivatives of `lagrangian`. -/
noncomputable def gradULag {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) : Fin n → ℝ :=
  fun j ↦ fderiv ℝ (fun u' ↦ lagrangian f G k y u' lam mu 0) u (Pi.single j 1)

lemma gradULag_def {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    gradULag f G k y u lam mu =
      fun j ↦ fderiv ℝ (fun u' ↦ lagrangian f G k y u' lam mu 0) u (Pi.single j 1) :=
  rfl

@[simp, grind =] lemma gradULag_apply {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) (j : Fin n) :
    gradULag f G k y u lam mu j =
      fderiv ℝ (fun u' ↦ lagrangian f G k y u' lam mu 0) u (Pi.single j 1) :=
  rfl

/-- State gradient $\nabla_y \mathcal{N}(y, u, \lambda, \mu)$ of the shifted Lagrangian. -/
noncomputable def gradYShifted {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) : Fin m → ℝ :=
  fun i ↦ fderiv ℝ (fun y' ↦ shiftedLagrangian f G k y' u lam mu) y (Pi.single i 1)

lemma gradYShifted_def {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    gradYShifted f G k y u lam mu =
      fun i ↦ fderiv ℝ (fun y' ↦ shiftedLagrangian f G k y' u lam mu) y (Pi.single i 1) :=
  rfl

@[simp, grind =] lemma gradYShifted_apply {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) (i : Fin m) :
    gradYShifted f G k y u lam mu i =
      fderiv ℝ (fun y' ↦ shiftedLagrangian f G k y' u lam mu) y (Pi.single i 1) :=
  rfl

/-- Design gradient $\nabla_u \mathcal{N}(y, u, \lambda, \mu)$ of the shifted Lagrangian. -/
noncomputable def gradUShifted {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) : Fin n → ℝ :=
  fun j ↦ fderiv ℝ (fun u' ↦ shiftedLagrangian f G k y u' lam mu) u (Pi.single j 1)

lemma gradUShifted_def {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    gradUShifted f G k y u lam mu =
      fun j ↦ fderiv ℝ (fun u' ↦ shiftedLagrangian f G k y u' lam mu) u (Pi.single j 1) :=
  rfl

@[simp, grind =] lemma gradUShifted_apply {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) (j : Fin n) :
    gradUShifted f G k y u lam mu j =
      fderiv ℝ (fun u' ↦ shiftedLagrangian f G k y u' lam mu) u (Pi.single j 1) :=
  rfl

/-- The Fréchet derivative of `lagrangian` with respect to $y$ is independent of the slack
variable $l$ and agrees with the derivative at $l = 0$. -/
theorem fderiv_lagrangian_y_eq_zero_slack {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    fderiv ℝ (fun y' ↦ lagrangian f G k y' u lam mu l) y =
      fderiv ℝ (fun y' ↦ lagrangian f G k y' u lam mu 0) y := by
  have heq : (fun y' ↦ lagrangian f G k y' u lam mu l) =
      fun y' ↦ lagrangian f G k y' u lam mu 0 + mu ⬝ᵥ l := by
    ext y'
    simp [lagrangian_def, dotProduct_add]
    ring
  rw [heq, fderiv_add_const]

/-- For any two slack vectors $l_1, l_2$, the Fréchet derivatives of `lagrangian` with respect to
$y$ coincide. -/
theorem fderiv_lagrangian_y_eq_const {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l₁ l₂ : Fin r → ℝ) :
    fderiv ℝ (fun y' ↦ lagrangian f G k y' u lam mu l₁) y =
      fderiv ℝ (fun y' ↦ lagrangian f G k y' u lam mu l₂) y := by
  rw [fderiv_lagrangian_y_eq_zero_slack (l := l₁), fderiv_lagrangian_y_eq_zero_slack (l := l₂)]

/-- Vanishing of the state Fréchet derivative of `lagrangian` is equivalent to `gradYLag = 0`. -/
theorem fderiv_lagrangian_y_eq_zero_iff {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    fderiv ℝ (fun y' ↦ lagrangian f G k y' u lam mu l) y = 0 ↔
      gradYLag f G k y u lam mu = 0 := by
  rw [fderiv_lagrangian_y_eq_zero_slack]
  exact clm_eq_zero_iff_single _

/-- The Fréchet derivative of `lagrangian` with respect to $u$ equals that of `shiftedLagrangian`
for every slack vector $l$. -/
theorem fderiv_lagrangian_u_eq_shifted {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    fderiv ℝ (fun u' ↦ lagrangian f G k y u' lam mu l) u =
      fderiv ℝ (fun u' ↦ shiftedLagrangian f G k y u' lam mu) u := by
  have heq : (fun u' ↦ lagrangian f G k y u' lam mu l) =
      fun u' ↦ shiftedLagrangian f G k y u' lam mu + (-lam ⬝ᵥ y + mu ⬝ᵥ l) := by
    ext u'
    rw [lagrangian_eq_shiftedLagrangian]
    simp [neg_dotProduct]
    ring
  rw [heq, fderiv_add_const]

/-- Vanishing of the design Fréchet derivative of `lagrangian` is equivalent to `gradULag = 0`. -/
theorem fderiv_lagrangian_u_eq_zero_iff {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    fderiv ℝ (fun u' ↦ lagrangian f G k y u' lam mu l) u = 0 ↔
      gradULag f G k y u lam mu = 0 := by
  have h0 : fderiv ℝ (fun u' ↦ lagrangian f G k y u' lam mu l) u =
      fderiv ℝ (fun u' ↦ lagrangian f G k y u' lam mu 0) u := by
    rw [fderiv_lagrangian_u_eq_shifted, fderiv_lagrangian_u_eq_shifted]
  rw [h0]
  exact clm_eq_zero_iff_single _

/-- The design coordinate gradients of `lagrangian` and `shiftedLagrangian` agree
unconditionally. -/
theorem gradULag_eq_gradUShifted {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    gradULag f G k y u lam mu = gradUShifted f G k y u lam mu := by
  ext j
  simp only [gradULag_apply, gradUShifted_apply, fderiv_lagrangian_u_eq_shifted]

/-- Differentiability of `shiftedLagrangian` in $y$ follows from differentiability of $f$, $G$,
and $k$ in $y$. -/
theorem differentiableAt_shiftedLagrangian_y {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : DifferentiableAt ℝ (fun y' ↦ f y' u) y)
    (hG : DifferentiableAt ℝ (fun y' ↦ G y' u) y)
    (hk : DifferentiableAt ℝ (fun y' ↦ k y' u) y) :
    DifferentiableAt ℝ (fun y' ↦ shiftedLagrangian f G k y' u lam mu) y := by
  have hGdot : DifferentiableAt ℝ (fun y' ↦ lam ⬝ᵥ G y' u) y := by
    simpa only [Function.comp_def, dotProductCLM_apply] using
      (dotProductCLM lam).differentiableAt.comp y hG
  have hkdot : DifferentiableAt ℝ (fun y' ↦ mu ⬝ᵥ k y' u) y := by
    simpa only [Function.comp_def, dotProductCLM_apply] using
      (dotProductCLM mu).differentiableAt.comp y hk
  exact (hf.add hGdot).add hkdot

/-- Differentiability of `shiftedLagrangian` in $u$ follows from differentiability of $f$, $G$,
and $k$ in $u$. -/
theorem differentiableAt_shiftedLagrangian_u {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : DifferentiableAt ℝ (fun u' ↦ f y u') u)
    (hG : DifferentiableAt ℝ (fun u' ↦ G y u') u)
    (hk : DifferentiableAt ℝ (fun u' ↦ k y u') u) :
    DifferentiableAt ℝ (fun u' ↦ shiftedLagrangian f G k y u' lam mu) u := by
  have hGdot : DifferentiableAt ℝ (fun u' ↦ lam ⬝ᵥ G y u') u := by
    simpa only [Function.comp_def, dotProductCLM_apply] using
      (dotProductCLM lam).differentiableAt.comp u hG
  have hkdot : DifferentiableAt ℝ (fun u' ↦ mu ⬝ᵥ k y u') u := by
    simpa only [Function.comp_def, dotProductCLM_apply] using
      (dotProductCLM mu).differentiableAt.comp u hk
  exact (hf.add hGdot).add hkdot

/-- Explicit Fréchet derivative of `shiftedLagrangian` with respect to $y$. -/
theorem hasFDerivAt_shiftedLagrangian_y {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    {df_y : (Fin m → ℝ) →L[ℝ] ℝ}
    {dG_y : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    {dk_y : (Fin m → ℝ) →L[ℝ] (Fin r → ℝ)}
    (hf : HasFDerivAt (fun y' ↦ f y' u) df_y y)
    (hG : HasFDerivAt (fun y' ↦ G y' u) dG_y y)
    (hk : HasFDerivAt (fun y' ↦ k y' u) dk_y y) :
    HasFDerivAt (fun y' ↦ shiftedLagrangian f G k y' u lam mu)
      (df_y + (dotProductCLM lam).comp dG_y + (dotProductCLM mu).comp dk_y) y := by
  have hGdot : HasFDerivAt (fun y' ↦ lam ⬝ᵥ G y' u) ((dotProductCLM lam).comp dG_y) y := by
    simpa only [Function.comp_def, dotProductCLM_apply] using
      (dotProductCLM lam).hasFDerivAt.comp y hG
  have hkdot : HasFDerivAt (fun y' ↦ mu ⬝ᵥ k y' u) ((dotProductCLM mu).comp dk_y) y := by
    simpa only [Function.comp_def, dotProductCLM_apply] using
      (dotProductCLM mu).hasFDerivAt.comp y hk
  exact (hf.add hGdot).add hkdot

/-- Explicit Fréchet derivative of `shiftedLagrangian` with respect to $u$. -/
theorem hasFDerivAt_shiftedLagrangian_u {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    {df_u : (Fin n → ℝ) →L[ℝ] ℝ}
    {dG_u : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)}
    {dk_u : (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
    (hf : HasFDerivAt (fun u' ↦ f y u') df_u u)
    (hG : HasFDerivAt (fun u' ↦ G y u') dG_u u)
    (hk : HasFDerivAt (fun u' ↦ k y u') dk_u u) :
    HasFDerivAt (fun u' ↦ shiftedLagrangian f G k y u' lam mu)
      (df_u + (dotProductCLM lam).comp dG_u + (dotProductCLM mu).comp dk_u) u := by
  have hGdot : HasFDerivAt (fun u' ↦ lam ⬝ᵥ G y u') ((dotProductCLM lam).comp dG_u) u := by
    simpa only [Function.comp_def, dotProductCLM_apply] using
      (dotProductCLM lam).hasFDerivAt.comp u hG
  have hkdot : HasFDerivAt (fun u' ↦ mu ⬝ᵥ k y u') ((dotProductCLM mu).comp dk_u) u := by
    simpa only [Function.comp_def, dotProductCLM_apply] using
      (dotProductCLM mu).hasFDerivAt.comp u hk
  exact (hf.add hGdot).add hkdot

/-- Explicit Fréchet derivative of `lagrangian` with respect to $y$. -/
theorem hasFDerivAt_lagrangian_y {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu l : Fin r → ℝ)
    {df_y : (Fin m → ℝ) →L[ℝ] ℝ}
    {dG_y : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    {dk_y : (Fin m → ℝ) →L[ℝ] (Fin r → ℝ)}
    (hf : HasFDerivAt (fun y' ↦ f y' u) df_y y)
    (hG : HasFDerivAt (fun y' ↦ G y' u) dG_y y)
    (hk : HasFDerivAt (fun y' ↦ k y' u) dk_y y) :
    HasFDerivAt (fun y' ↦ lagrangian f G k y' u lam mu l)
      (df_y + (dotProductCLM lam).comp dG_y + (dotProductCLM mu).comp dk_y -
        dotProductCLM lam) y := by
  have heq : (fun y' ↦ lagrangian f G k y' u lam mu l) =
      fun y' ↦ (shiftedLagrangian f G k y' u lam mu - lam ⬝ᵥ y') + mu ⬝ᵥ l := by
    ext y'
    exact lagrangian_eq_shiftedLagrangian f G k y' u lam mu l
  rw [heq]
  exact ((hasFDerivAt_shiftedLagrangian_y lam mu hf hG hk).sub
    (hasFDerivAt_dotProduct lam y)).add_const (mu ⬝ᵥ l)

/-- Explicit Fréchet derivative of `lagrangian` with respect to $u$. -/
theorem hasFDerivAt_lagrangian_u {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu l : Fin r → ℝ)
    {df_u : (Fin n → ℝ) →L[ℝ] ℝ}
    {dG_u : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)}
    {dk_u : (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
    (hf : HasFDerivAt (fun u' ↦ f y u') df_u u)
    (hG : HasFDerivAt (fun u' ↦ G y u') dG_u u)
    (hk : HasFDerivAt (fun u' ↦ k y u') dk_u u) :
    HasFDerivAt (fun u' ↦ lagrangian f G k y u' lam mu l)
      (df_u + (dotProductCLM lam).comp dG_u + (dotProductCLM mu).comp dk_u) u := by
  have heq : (fun u' ↦ lagrangian f G k y u' lam mu l) =
      fun u' ↦ shiftedLagrangian f G k y u' lam mu + (-lam ⬝ᵥ y + mu ⬝ᵥ l) := by
    ext u'
    rw [lagrangian_eq_shiftedLagrangian]
    simp [neg_dotProduct]
    ring
  rw [heq]
  exact (hasFDerivAt_shiftedLagrangian_u lam mu hf hG hk).add_const (-lam ⬝ᵥ y + mu ⬝ᵥ l)

/-- Coordinate formula for $\nabla_y \mathcal{L}$ in terms of partial Fréchet derivatives of $f$,
$G$, and $k$ with respect to $y$. -/
theorem gradYLag_eq_of_hasFDerivAt {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    {df_y : (Fin m → ℝ) →L[ℝ] ℝ}
    {dG_y : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    {dk_y : (Fin m → ℝ) →L[ℝ] (Fin r → ℝ)}
    (hf : HasFDerivAt (fun y' ↦ f y' u) df_y y)
    (hG : HasFDerivAt (fun y' ↦ G y' u) dG_y y)
    (hk : HasFDerivAt (fun y' ↦ k y' u) dk_y y) (i : Fin m) :
    gradYLag f G k y u lam mu i =
      df_y (Pi.single i 1) + lam ⬝ᵥ (dG_y (Pi.single i 1) - Pi.single i 1) +
        mu ⬝ᵥ dk_y (Pi.single i 1) := by
  rw [gradYLag_apply, (hasFDerivAt_lagrangian_y lam mu 0 hf hG hk).fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, dotProductCLM_apply,
    dotProduct_sub]
  ring

/-- Coordinate formula for $\nabla_u \mathcal{L}$ in terms of partial Fréchet derivatives of $f$,
$G$, and $k$ with respect to $u$. -/
theorem gradULag_eq_of_hasFDerivAt {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    {df_u : (Fin n → ℝ) →L[ℝ] ℝ}
    {dG_u : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)}
    {dk_u : (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
    (hf : HasFDerivAt (fun u' ↦ f y u') df_u u)
    (hG : HasFDerivAt (fun u' ↦ G y u') dG_u u)
    (hk : HasFDerivAt (fun u' ↦ k y u') dk_u u) (j : Fin n) :
    gradULag f G k y u lam mu j =
      df_u (Pi.single j 1) + lam ⬝ᵥ dG_u (Pi.single j 1) + mu ⬝ᵥ dk_u (Pi.single j 1) := by
  rw [gradULag_apply, (hasFDerivAt_lagrangian_u lam mu 0 hf hG hk).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, dotProductCLM_apply]

/-- When `shiftedLagrangian` is differentiable in $y$, the Fréchet derivative of `lagrangian` in
$y$ equals that of `shiftedLagrangian` minus `dotProductCLM lam`. -/
theorem fderiv_lagrangian_y_eq {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} {lam : Fin m → ℝ} {mu : Fin r → ℝ} (l : Fin r → ℝ)
    (hdN : DifferentiableAt ℝ (fun y' ↦ shiftedLagrangian f G k y' u lam mu) y) :
    fderiv ℝ (fun y' ↦ lagrangian f G k y' u lam mu l) y =
      fderiv ℝ (fun y' ↦ shiftedLagrangian f G k y' u lam mu) y - dotProductCLM lam := by
  have heq : (fun y' ↦ lagrangian f G k y' u lam mu l) =
      fun y' ↦ (shiftedLagrangian f G k y' u lam mu - lam ⬝ᵥ y') + mu ⬝ᵥ l := by
    ext y'
    exact lagrangian_eq_shiftedLagrangian f G k y' u lam mu l
  rw [heq, fderiv_add_const]
  exact (hdN.hasFDerivAt.sub (hasFDerivAt_dotProduct lam y)).fderiv

/-- Coordinate gradient identity $\nabla_y \mathcal{L} = \nabla_y \mathcal{N} - \lambda$. -/
theorem gradYLag_eq_gradYShifted_sub {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} {lam : Fin m → ℝ} {mu : Fin r → ℝ}
    (hdN : DifferentiableAt ℝ (fun y' ↦ shiftedLagrangian f G k y' u lam mu) y) :
    gradYLag f G k y u lam mu = gradYShifted f G k y u lam mu - lam := by
  ext i
  simp [gradYLag_apply, gradYShifted_apply, fderiv_lagrangian_y_eq (0 : Fin r → ℝ) hdN]

/-- Fréchet derivative of `lagrangian` with respect to the state multiplier $\lambda$. -/
theorem fderiv_lagrangian_lam {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    fderiv ℝ (fun lam' ↦ lagrangian f G k y u lam' mu l) lam = dotProductCLM (G y u - y) := by
  have heq : (fun lam' ↦ lagrangian f G k y u lam' mu l) =
      fun lam' ↦ (G y u - y) ⬝ᵥ lam' + (f y u + mu ⬝ᵥ (k y u + l)) := by
    ext lam'
    simp only [lagrangian_def, dotProduct_comm lam' (G y u - y)]
    ring
  rw [heq, fderiv_add_const]
  exact (hasFDerivAt_dotProduct (G y u - y) lam).fderiv

/-- Fréchet derivative of `lagrangian` with respect to the inequality multiplier $\mu$. -/
theorem fderiv_lagrangian_mu {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    fderiv ℝ (fun mu' ↦ lagrangian f G k y u lam mu' l) mu = dotProductCLM (k y u + l) := by
  have heq : (fun mu' ↦ lagrangian f G k y u lam mu' l) =
      fun mu' ↦ (k y u + l) ⬝ᵥ mu' + (f y u + lam ⬝ᵥ (G y u - y)) := by
    ext mu'
    simp only [lagrangian_def, dotProduct_comm mu' (k y u + l)]
    ring
  rw [heq, fderiv_add_const]
  exact (hasFDerivAt_dotProduct (k y u + l) mu).fderiv

/-- Vanishing of $\nabla_\lambda \mathcal{L}$ is equivalent to $G(y,u) - y = 0$. -/
theorem fderiv_lagrangian_lam_eq_zero_iff {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    fderiv ℝ (fun lam' ↦ lagrangian f G k y u lam' mu l) lam = 0 ↔ G y u - y = 0 := by
  rw [fderiv_lagrangian_lam, dotProductCLM_eq_zero_iff]

/-- Vanishing of $\nabla_\mu \mathcal{L}$ is equivalent to $k(y,u) + l = 0$. -/
theorem fderiv_lagrangian_mu_eq_zero_iff {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    fderiv ℝ (fun mu' ↦ lagrangian f G k y u lam mu' l) mu = 0 ↔ k y u + l = 0 := by
  rw [fderiv_lagrangian_mu, dotProductCLM_eq_zero_iff]

/-- First-order optimality conditions for the slack-variable Lagrangian in $(y, u, \lambda, \mu)$:
$\nabla_y \mathcal{L} = 0$, $\nabla_u \mathcal{L} = 0$, $G(y,u) - y = 0$, and $k(y,u) + l = 0$. -/
def IsSlackKKTFirstOrder {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) : Prop :=
  gradYLag f G k y u lam mu = 0 ∧
    gradULag f G k y u lam mu = 0 ∧
    G y u - y = 0 ∧
    k y u + l = 0

lemma isSlackKKTFirstOrder_def {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    IsSlackKKTFirstOrder f G k y u lam mu l ↔
      gradYLag f G k y u lam mu = 0 ∧
        gradULag f G k y u lam mu = 0 ∧
        G y u - y = 0 ∧
        k y u + l = 0 :=
  Iff.rfl

/-- Equivalence between `IsSlackKKTFirstOrder` and vanishing of all four partial Fréchet
derivatives $\nabla_y \mathcal{L}, \nabla_u \mathcal{L}, \nabla_\lambda \mathcal{L},
\nabla_\mu \mathcal{L}$. -/
theorem isSlackKKTFirstOrder_iff_fderiv {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    IsSlackKKTFirstOrder f G k y u lam mu l ↔
      fderiv ℝ (fun y' ↦ lagrangian f G k y' u lam mu l) y = 0 ∧
        fderiv ℝ (fun u' ↦ lagrangian f G k y u' lam mu l) u = 0 ∧
        fderiv ℝ (fun lam' ↦ lagrangian f G k y u lam' mu l) lam = 0 ∧
        fderiv ℝ (fun mu' ↦ lagrangian f G k y u lam mu' l) mu = 0 := by
  rw [isSlackKKTFirstOrder_def, fderiv_lagrangian_y_eq_zero_iff, fderiv_lagrangian_u_eq_zero_iff,
    fderiv_lagrangian_lam_eq_zero_iff, fderiv_lagrangian_mu_eq_zero_iff]

/-- Equivalence between the Lagrangian first-order system and the shifted Lagrangian first-order
system $\nabla_y \mathcal{N} - \lambda = 0$, $\nabla_u \mathcal{N} = 0$, $G(y,u) - y = 0$,
$k(y,u) + l = 0$. -/
theorem isSlackKKTFirstOrder_iff_shifted {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} {lam : Fin m → ℝ} {mu l : Fin r → ℝ}
    (hdN : DifferentiableAt ℝ (fun y' ↦ shiftedLagrangian f G k y' u lam mu) y) :
    IsSlackKKTFirstOrder f G k y u lam mu l ↔
      gradYShifted f G k y u lam mu - lam = 0 ∧
        gradUShifted f G k y u lam mu = 0 ∧
        G y u - y = 0 ∧
        k y u + l = 0 := by
  rw [isSlackKKTFirstOrder_def, gradYLag_eq_gradYShifted_sub hdN, gradULag_eq_gradUShifted]

/-- Variant of `isSlackKKTFirstOrder_iff_shifted` taking separate state differentiability
hypotheses on $f$, $G$, and $k$. -/
theorem isSlackKKTFirstOrder_iff_shifted_of_differentiableAt {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {y : Fin m → ℝ} {u : Fin n → ℝ} {lam : Fin m → ℝ} {mu l : Fin r → ℝ}
    (hf : DifferentiableAt ℝ (fun y' ↦ f y' u) y)
    (hG : DifferentiableAt ℝ (fun y' ↦ G y' u) y)
    (hk : DifferentiableAt ℝ (fun y' ↦ k y' u) y) :
    IsSlackKKTFirstOrder f G k y u lam mu l ↔
      gradYShifted f G k y u lam mu - lam = 0 ∧
        gradUShifted f G k y u lam mu = 0 ∧
        G y u - y = 0 ∧
        k y u + l = 0 :=
  isSlackKKTFirstOrder_iff_shifted (differentiableAt_shiftedLagrangian_y lam mu hf hG hk)

/-- Doubly augmented Lagrangian with slack variables:
$\mathcal{L}^a(y, u, \lambda, \mu, l) = \mathcal{L}(y,u,\lambda,\mu,l) +
\frac{\alpha}{2}\|G(y,u) - y\|^2 + \frac{\alpha}{2}\|k(y,u) + l\|^2 +
\frac{\beta}{2}\|\nabla_y \mathcal{L}(y,u,\lambda,\mu)\|^2$. -/
noncomputable def doublyAugLag {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha beta : ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) : ℝ :=
  lagrangian f G k y u lam mu l +
    (alpha / 2) * ((G y u - y) ⬝ᵥ (G y u - y)) +
    (alpha / 2) * ((k y u + l) ⬝ᵥ (k y u + l)) +
    (beta / 2) * (gradYLag f G k y u lam mu ⬝ᵥ gradYLag f G k y u lam mu)

lemma doublyAugLag_def {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha beta : ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    doublyAugLag f G k alpha beta y u lam mu l =
      lagrangian f G k y u lam mu l +
        (alpha / 2) * ((G y u - y) ⬝ᵥ (G y u - y)) +
        (alpha / 2) * ((k y u + l) ⬝ᵥ (k y u + l)) +
        (beta / 2) * (gradYLag f G k y u lam mu ⬝ᵥ gradYLag f G k y u lam mu) :=
  rfl

/-- At a first-order stationary point where state, inequality, and adjoint residuals vanish,
`doublyAugLag` equals the objective value $f(y, u)$. -/
theorem doublyAugLag_eq_obj_of_kkt {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha beta : ℝ)
    {y : Fin m → ℝ} {u : Fin n → ℝ} {lam : Fin m → ℝ} {mu l : Fin r → ℝ}
    (hkkt : IsSlackKKTFirstOrder f G k y u lam mu l) :
    doublyAugLag f G k alpha beta y u lam mu l = f y u := by
  rcases hkkt with ⟨hy, _, hG, hk⟩
  simp [doublyAugLag_def, lagrangian_def, hy, hG, hk]

end SlackAndLagrangian

/-! ### Section 3.2: Slack Elimination -/

section SlackElimination

/-- Fréchet derivative of $l' \mapsto \mathcal{L}^a(y, u, \lambda, \mu, l')$ at $l$, given by
$\mu + \alpha(k(y,u) + l)$. -/
theorem hasFDerivAt_doublyAugLag_slack {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha beta : ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    HasFDerivAt (fun l' ↦ doublyAugLag f G k alpha beta y u lam mu l')
      (dotProductCLM (mu + alpha • (k y u + l))) l := by
  let projI (i : Fin r) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i
  let c₀ : ℝ := f y u + lam ⬝ᵥ (G y u - y) + mu ⬝ᵥ k y u +
    (alpha / 2) * ((G y u - y) ⬝ᵥ (G y u - y)) +
    (beta / 2) * (gradYLag f G k y u lam mu ⬝ᵥ gradYLag f G k y u lam mu)
  have heq : (fun l' ↦ doublyAugLag f G k alpha beta y u lam mu l') =
      fun l' ↦ c₀ + mu ⬝ᵥ l' + (alpha / 2) * ∑ i : Fin r, (k y u i + l' i) * (k y u i + l' i) := by
    ext l'
    simp only [doublyAugLag_def, lagrangian_def, dotProduct, Pi.add_apply, c₀]
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  rw [heq]
  have hlin : HasFDerivAt (fun l' : Fin r → ℝ ↦ c₀ + mu ⬝ᵥ l') (dotProductCLM mu) l :=
    (hasFDerivAt_dotProduct mu l).const_add c₀
  have hcoord : ∀ i : Fin r, HasFDerivAt (fun l' : Fin r → ℝ ↦ k y u i + l' i) (projI i) l :=
    fun i ↦ (projI i).hasFDerivAt.const_add (k y u i)
  have hsum : HasFDerivAt
      (fun l' : Fin r → ℝ ↦ ∑ i : Fin r, (k y u i + l' i) * (k y u i + l' i))
      (∑ i : Fin r, (2 * (k y u i + l i)) • projI i) l := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hmul := (hcoord i).mul (hcoord i)
    have hsm : (k y u i + l i) • projI i + (k y u i + l i) • projI i =
        (2 * (k y u i + l i)) • projI i := by
      rw [← add_smul, two_mul]
    exact hsm ▸ hmul
  have hquad : HasFDerivAt
      (fun l' : Fin r → ℝ ↦ (alpha / 2) * ∑ i : Fin r, (k y u i + l' i) * (k y u i + l' i))
      (dotProductCLM (alpha • (k y u + l))) l := by
    have h1 := hsum.const_smul (alpha / 2)
    have hmap : (alpha / 2) • ∑ i : Fin r, (2 * (k y u i + l i)) • projI i =
        dotProductCLM (alpha • (k y u + l)) := by
      ext v
      simp only [smul_apply, sum_apply, smul_eq_mul, dotProductCLM_apply, dotProduct,
        Pi.smul_apply, Pi.add_apply, projI, ContinuousLinearMap.proj_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    exact hmap ▸ h1
  have hadd : dotProductCLM mu + dotProductCLM (alpha • (k y u + l)) =
      dotProductCLM (mu + alpha • (k y u + l)) := by
    ext v
    simp [add_dotProduct]
  exact hadd ▸ hlin.add hquad

/-- Fréchet derivative `fderiv` of $l' \mapsto \mathcal{L}^a(y, u, \lambda, \mu, l')$ at $l$. -/
theorem fderiv_doublyAugLag_slack {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha beta : ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    fderiv ℝ (fun l' ↦ doublyAugLag f G k alpha beta y u lam mu l') l =
      dotProductCLM (mu + alpha • (k y u + l)) :=
  (hasFDerivAt_doublyAugLag_slack f G k alpha beta y u lam mu l).fderiv

/-- Closed-form optimal slack variable $l^*(k, \alpha, \mu) = \max(0, -\mu / \alpha - k)$. -/
noncomputable def optimalSlack {r : ℕ} (k : Fin r → ℝ) (alpha : ℝ) (mu : Fin r → ℝ) : Fin r → ℝ :=
  fun i ↦ max 0 (-mu i / alpha - k i)

lemma optimalSlack_def {r : ℕ} (k : Fin r → ℝ) (alpha : ℝ) (mu : Fin r → ℝ) :
    optimalSlack k alpha mu = fun i ↦ max 0 (-mu i / alpha - k i) :=
  rfl

@[simp, grind =] lemma optimalSlack_apply {r : ℕ} (k : Fin r → ℝ) (alpha : ℝ)
    (mu : Fin r → ℝ) (i : Fin r) :
    optimalSlack k alpha mu i = max 0 (-mu i / alpha - k i) :=
  rfl

/-- Primal nonnegativity $l_i^* \ge 0$ of `optimalSlack`. -/
theorem optimalSlack_nonneg {r : ℕ} (k : Fin r → ℝ) (alpha : ℝ) (mu : Fin r → ℝ) (i : Fin r) :
    0 ≤ optimalSlack k alpha mu i :=
  le_max_left 0 _

/-- Dual feasibility $\mu_i + \alpha (k_i + l_i^*) \ge 0$ of `optimalSlack` when $\alpha > 0$. -/
theorem optimalSlack_dual_nonneg {r : ℕ} (k : Fin r → ℝ) {alpha : ℝ} (halpha : 0 < alpha)
    (mu : Fin r → ℝ) (i : Fin r) :
    0 ≤ mu i + alpha * (k i + optimalSlack k alpha mu i) := by
  rw [optimalSlack_apply]
  rcases le_total 0 (-mu i / alpha - k i) with h | h
  · rw [max_eq_right h]
    have heq : mu i + alpha * (k i + (-mu i / alpha - k i)) = 0 := by
      field_simp [halpha.ne']
      ring
    linarith
  · rw [max_eq_left h]
    have hmul : (-mu i / alpha - k i) * alpha ≤ 0 * alpha :=
      mul_le_mul_of_nonneg_right h halpha.le
    have heq : (-mu i / alpha - k i) * alpha = -(mu i + alpha * k i) := by
      field_simp [halpha.ne']
      ring
    linarith

/-- Complementarity $l_i^* (\mu_i + \alpha (k_i + l_i^*)) = 0$ of `optimalSlack` when
$\alpha > 0$. -/
theorem optimalSlack_complementarity {r : ℕ} (k : Fin r → ℝ) {alpha : ℝ} (halpha : 0 < alpha)
    (mu : Fin r → ℝ) (i : Fin r) :
    optimalSlack k alpha mu i * (mu i + alpha * (k i + optimalSlack k alpha mu i)) = 0 := by
  rw [optimalSlack_apply]
  rcases le_total 0 (-mu i / alpha - k i) with h | h
  · rw [max_eq_right h]
    have heq : mu i + alpha * (k i + (-mu i / alpha - k i)) = 0 := by
      field_simp [halpha.ne']
      ring
    rw [heq, mul_zero]
  · rw [max_eq_left h, zero_mul]

/-- Componentwise KKT characterization of `optimalSlack` when $\alpha > 0$:
$l_i = l_i^*$ if and only if $l_i \ge 0$, $\mu_i + \alpha(k_i + l_i) \ge 0$, and
$l_i (\mu_i + \alpha(k_i + l_i)) = 0$. -/
theorem eq_optimalSlack_iff_kkt {r : ℕ} (k : Fin r → ℝ) {alpha : ℝ} (halpha : 0 < alpha)
    (mu l : Fin r → ℝ) (i : Fin r) :
    l i = optimalSlack k alpha mu i ↔
      0 ≤ l i ∧ 0 ≤ mu i + alpha * (k i + l i) ∧
        l i * (mu i + alpha * (k i + l i)) = 0 := by
  constructor
  · intro hl
    rw [hl]
    exact ⟨optimalSlack_nonneg k alpha mu i, optimalSlack_dual_nonneg k halpha mu i,
      optimalSlack_complementarity k halpha mu i⟩
  · rintro ⟨hl, hdual, hcomp⟩
    rw [optimalSlack_apply]
    rcases mul_eq_zero.mp hcomp with hl0 | hdual0
    · have hle : -mu i / alpha - k i ≤ 0 := by
        have h1 : 0 ≤ mu i + alpha * k i := by simpa [hl0] using hdual
        have h2 : (-mu i / alpha - k i) * alpha = -(mu i + alpha * k i) := by
          field_simp [halpha.ne']
          ring
        by_contra hlt
        push Not at hlt
        nlinarith
      rw [max_eq_left hle, hl0]
    · have hval : l i = -mu i / alpha - k i := by
        have h1 : alpha * l i = -mu i - alpha * k i := by linarith
        field_simp [halpha.ne']
        linarith
      have hge : 0 ≤ -mu i / alpha - k i := hval ▸ hl
      rw [max_eq_right hge, hval]

private lemma doublyAugLag_slack_eq_sq {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    {alpha : ℝ} (halpha : alpha ≠ 0) (beta : ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    doublyAugLag f G k alpha beta y u lam mu l =
      (alpha / 2) *
          (∑ i : Fin r, (l i - (-mu i / alpha - k y u i)) ^ 2) +
        (f y u + lam ⬝ᵥ (G y u - y) +
          (alpha / 2) * ((G y u - y) ⬝ᵥ (G y u - y)) -
          (1 / (2 * alpha)) * (mu ⬝ᵥ mu) +
          (beta / 2) * (gradYLag f G k y u lam mu ⬝ᵥ gradYLag f G k y u lam mu)) := by
  simp only [doublyAugLag_def, lagrangian_def, dotProduct, Pi.add_apply, Finset.mul_sum]
  have hsum :
      (∑ i : Fin r, mu i * (k y u i + l i)) +
        (∑ i : Fin r, alpha / 2 * ((k y u i + l i) * (k y u i + l i))) =
      (∑ i : Fin r, alpha / 2 * ((l i - (-mu i / alpha - k y u i)) ^ 2)) -
        (∑ i : Fin r, 1 / (2 * alpha) * (mu i * mu i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [halpha]
    ring
  linarith

/-- For $\alpha > 0$, `optimalSlack (k y u) alpha mu` is the unique global minimizer of
$l' \mapsto \mathcal{L}^a(y, u, \lambda, \mu, l')$ over $l' \ge 0$. -/
theorem isMinOn_doublyAugLag_slack_iff {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu l : Fin r → ℝ) :
    (l ∈ Set.Ici (0 : Fin r → ℝ) ∧
        IsMinOn (fun l' ↦ doublyAugLag f G k alpha beta y u lam mu l')
          (Set.Ici (0 : Fin r → ℝ)) l) ↔
      l = optimalSlack (k y u) alpha mu := by
  let lStar := optimalSlack (k y u) alpha mu
  have hlStar_mem : lStar ∈ Set.Ici (0 : Fin r → ℝ) :=
    fun i ↦ optimalSlack_nonneg (k y u) alpha mu i
  have hcoord : ∀ (w : Fin r → ℝ), w ∈ Set.Ici (0 : Fin r → ℝ) → ∀ i : Fin r,
      (w i - lStar i) ^ 2 ≤
        (w i - (-mu i / alpha - k y u i)) ^ 2 -
          (lStar i - (-mu i / alpha - k y u i)) ^ 2 := by
    intro w hw i
    have hwi : 0 ≤ w i := hw i
    simp only [lStar, optimalSlack_apply]
    rcases le_total 0 (-mu i / alpha - k y u i) with hc | hc
    · rw [max_eq_right hc]
      nlinarith
    · rw [max_eq_left hc]
      nlinarith
  have halpha2 : 0 < alpha / 2 := half_pos halpha
  constructor
  · rintro ⟨hl_mem, hmin⟩
    have hle : doublyAugLag f G k alpha beta y u lam mu l ≤
        doublyAugLag f G k alpha beta y u lam mu lStar :=
      hmin hlStar_mem
    rw [doublyAugLag_slack_eq_sq f G k halpha.ne' beta y u lam mu l,
      doublyAugLag_slack_eq_sq f G k halpha.ne' beta y u lam mu lStar] at hle
    have hsum_le :
        (∑ i : Fin r, (l i - (-mu i / alpha - k y u i)) ^ 2) ≤
          ∑ i : Fin r, (lStar i - (-mu i / alpha - k y u i)) ^ 2 :=
      (mul_le_mul_iff_right₀ halpha2).mp (by linarith)
    have hsq_nonpos : ∑ i : Fin r, (l i - lStar i) ^ 2 ≤ 0 := by
      have h1 : ∑ i : Fin r, (l i - lStar i) ^ 2 ≤
          ∑ i : Fin r, ((l i - (-mu i / alpha - k y u i)) ^ 2 -
            (lStar i - (-mu i / alpha - k y u i)) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hcoord l hl_mem i
      rw [Finset.sum_sub_distrib] at h1
      linarith
    have hsq_zero : ∑ i : Fin r, (l i - lStar i) ^ 2 = 0 :=
      le_antisymm hsq_nonpos (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    ext i
    have hi : (l i - lStar i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsq_zero i
        (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · rintro rfl
    refine ⟨hlStar_mem, fun w hw ↦ ?_⟩
    change doublyAugLag f G k alpha beta y u lam mu lStar ≤
      doublyAugLag f G k alpha beta y u lam mu w
    rw [doublyAugLag_slack_eq_sq f G k halpha.ne' beta y u lam mu lStar,
      doublyAugLag_slack_eq_sq f G k halpha.ne' beta y u lam mu w]
    have hsum_le :
        ∑ i : Fin r, (lStar i - (-mu i / alpha - k y u i)) ^ 2 ≤
          ∑ i : Fin r, (w i - (-mu i / alpha - k y u i)) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hcoord w hw i
      have hsq : 0 ≤ (w i - lStar i) ^ 2 := sq_nonneg _
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le halpha2.le
    linarith

/-- Substituting $l = \max(0, -\mu / \alpha - k)$ into $k + l$ yields
$\frac{1}{\alpha} (\max(0, \alpha k + \mu) - \mu)$ for $\alpha > 0$. -/
theorem add_optimalSlack_eq {r : ℕ} (k : Fin r → ℝ) {alpha : ℝ} (halpha : 0 < alpha)
    (mu : Fin r → ℝ) :
    k + optimalSlack k alpha mu =
      fun i ↦ (1 / alpha) * (max 0 (alpha * k i + mu i) - mu i) := by
  ext i
  simp only [Pi.add_apply, optimalSlack_apply]
  have hmul : alpha * (k i + max 0 (-mu i / alpha - k i)) =
      (alpha * k i + mu i) + max 0 (-(alpha * k i + mu i)) - mu i := by
    rcases le_total 0 (-mu i / alpha - k i) with h | h
    · have hle : alpha * k i + mu i ≤ 0 := by
        have h1 : 0 ≤ (-mu i / alpha - k i) * alpha := mul_nonneg h halpha.le
        have h2 : (-mu i / alpha - k i) * alpha = -(alpha * k i + mu i) := by
          field_simp [halpha.ne']
          ring
        linarith
      rw [max_eq_right h, max_eq_right (neg_nonneg.mpr hle)]
      field_simp [halpha.ne']
      ring
    · have hge : 0 ≤ alpha * k i + mu i := by
        have h1 : (-mu i / alpha - k i) * alpha ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h halpha.le
        have h2 : (-mu i / alpha - k i) * alpha = -(alpha * k i + mu i) := by
          field_simp [halpha.ne']
          ring
        linarith
      rw [max_eq_left h, max_eq_left (neg_nonpos.mpr hge)]
      ring
  have hid : (alpha * k i + mu i) + max 0 (-(alpha * k i + mu i)) =
      max 0 (alpha * k i + mu i) := by
    rcases le_total 0 (alpha * k i + mu i) with h | h
    · rw [max_eq_left (neg_nonpos.mpr h), max_eq_right h, add_zero]
    · rw [max_eq_right (neg_nonneg.mpr h), max_eq_left h, add_neg_cancel]
  rw [hid] at hmul
  calc
    k i + max 0 (-mu i / alpha - k i) =
        (1 / alpha) * (alpha * (k i + max 0 (-mu i / alpha - k i))) := by
      field_simp [halpha.ne']
    _ = (1 / alpha) * (max 0 (alpha * k i + mu i) - mu i) := by rw [hmul]

/-- For $\alpha > 0$, substituting the optimal slack $l^*$ into the inequality contribution
$\mu^\top (k + l^*) + \frac{\alpha}{2} \|k + l^*\|^2$ gives
$\frac{1}{2\alpha} \|\max(0, \alpha k + \mu)\|^2 - \frac{1}{2\alpha} \|\mu\|^2$. -/
theorem ineq_contribution_eq {r : ℕ} (k : Fin r → ℝ) {alpha : ℝ} (halpha : 0 < alpha)
    (mu : Fin r → ℝ) :
    mu ⬝ᵥ (k + optimalSlack k alpha mu) +
        (alpha / 2) * ((k + optimalSlack k alpha mu) ⬝ᵥ (k + optimalSlack k alpha mu)) =
      (1 / (2 * alpha)) *
          ((fun i ↦ max 0 (alpha * k i + mu i)) ⬝ᵥ (fun i ↦ max 0 (alpha * k i + mu i))) -
        (1 / (2 * alpha)) * (mu ⬝ᵥ mu) := by
  rw [add_optimalSlack_eq k halpha mu]
  simp only [dotProduct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [halpha.ne']
  ring

/-- Slack-eliminated doubly augmented Lagrangian:
$\mathcal{L}^a_{\mathrm{red}}(y, u, \lambda, \mu) =
f(y, u) + \lambda^\top (G(y, u) - y) + \frac{\alpha}{2}\|G(y,u) - y\|^2 +
\frac{1}{2\alpha}\|\max(0, \alpha k(y,u) + \mu)\|^2 - \frac{1}{2\alpha}\|\mu\|^2 +
\frac{\beta}{2}\|\nabla_y \mathcal{L}(y, u, \lambda, \mu)\|^2$. -/
noncomputable def doublyAugLagReduced {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha beta : ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) : ℝ :=
  f y u + lam ⬝ᵥ (G y u - y) + (alpha / 2) * ((G y u - y) ⬝ᵥ (G y u - y)) +
    (1 / (2 * alpha)) *
      ((fun i ↦ max 0 (alpha * k y u i + mu i)) ⬝ᵥ
        (fun i ↦ max 0 (alpha * k y u i + mu i))) -
    (1 / (2 * alpha)) * (mu ⬝ᵥ mu) +
    (beta / 2) * (gradYLag f G k y u lam mu ⬝ᵥ gradYLag f G k y u lam mu)

lemma doublyAugLagReduced_def {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    (alpha beta : ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    doublyAugLagReduced f G k alpha beta y u lam mu =
      f y u + lam ⬝ᵥ (G y u - y) + (alpha / 2) * ((G y u - y) ⬝ᵥ (G y u - y)) +
        (1 / (2 * alpha)) *
          ((fun i ↦ max 0 (alpha * k y u i + mu i)) ⬝ᵥ
            (fun i ↦ max 0 (alpha * k y u i + mu i))) -
        (1 / (2 * alpha)) * (mu ⬝ᵥ mu) +
        (beta / 2) * (gradYLag f G k y u lam mu ⬝ᵥ gradYLag f G k y u lam mu) :=
  rfl

/-- For $\alpha > 0$, evaluating the slack-explicit `doublyAugLag` at `optimalSlack (k y u) alpha
mu` yields `doublyAugLagReduced`. -/
theorem doublyAugLag_optimalSlack_eq_reduced {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    doublyAugLag f G k alpha beta y u lam mu (optimalSlack (k y u) alpha mu) =
      doublyAugLagReduced f G k alpha beta y u lam mu := by
  have hineq := ineq_contribution_eq (k y u) halpha mu
  simp only [doublyAugLag_def, lagrangian_def, doublyAugLagReduced_def]
  linarith

/-- For $\alpha > 0$, `doublyAugLagReduced` is a lower bound for `doublyAugLag` across all
nonnegative slack vectors $l \ge 0$ (attained uniquely at `optimalSlack`). -/
theorem doublyAugLagReduced_le_doublyAugLag {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ))
    {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    {l : Fin r → ℝ} (hl : 0 ≤ l) :
    doublyAugLagReduced f G k alpha beta y u lam mu ≤
      doublyAugLag f G k alpha beta y u lam mu l := by
  rw [← doublyAugLag_optimalSlack_eq_reduced f G k halpha beta y u lam mu]
  have hmin := (isMinOn_doublyAugLag_slack_iff f G k halpha beta y u lam mu
    (optimalSlack (k y u) alpha mu)).mpr rfl
  exact hmin.2 hl

end SlackElimination

end Papers.arxiv_2606_02925
