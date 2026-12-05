module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, Jihun Kim, Sen Na, James
   Demmel, Javad Lavaei, "A Trust-Region Interior-Point Stochastic Sequential Quadratic
   Programming Method", arXiv:2603.10230, https://arxiv.org/abs/2603.10230v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm

/-!
# Barrier KKT Systems, Constraint Jacobians, and Stationarity Measures

Deterministic problem formulation, Karush–Kuhn–Tucker optimality, LICQ, log-barrier stationarity,
and projected stationarity measures for the Trust-Region Interior-Point Stochastic Sequential
Quadratic Programming (TR-IP-SSQP) method of Fang, Kim, Na, Demmel, and Lavaei
(`arXiv:2603.10230v1`, Sections 1, 2, and 3.2):

1. **Concatenated Euclidean spaces and Jacobian operators**: vertical concatenation `vcat` on
   `EuclideanSpace ℝ`, coordinate bound `abs_apply_le_norm`, $\ell_2$ operator-norm bound
   `norm_toEuclideanLin_le`, all-ones vector `onesVec`, diagonal slack matrices `slackDiag` and
   `slackDiagInv`, and Fréchet Jacobian matrices `jacobianMatrix` with $\ell_2$ operator-norm
   isometry to `fderiv`.
2. **Constrained problem, KKT optimality, LICQ, and log-barrier formulation**: canonical bridge
   `toNonlinearProgram` into `Optimization.NonlinearProgram`, primal-dual KKT predicate
   `IsKKTTriple`, active-constraint LICQ predicate `HasActiveLICQ`, log-barrier objective and
   Lagrangian, 4-block barrier stationarity residual `barrierKKTResidual`, and closed-form
   barrier multipliers `trueTau` and `trueLambda`.
3. **Augmented block operators and stationarity measures**: `augmentedJacobian`,
   `augmentedHessian`, `constraintResidual`, `truePsi`, `estPsi`, `nullProjector`,
   `trueStationarity`, and `estStationarity`.

## Main declarations

- `Papers.arxiv_2603_10230.vcat`, `vfst`, `vsnd`, `onesVec`, `slackDiag`, `slackDiagInv`,
  `jacobianMatrix`
- `Papers.arxiv_2603_10230.stochasticObjective`, `toNonlinearProgram`, `lagrangian`,
  `IsKKTTriple`, `isKKTTriple_iff_isKKTPoint`, `HasActiveLICQ`, `hasActiveLICQ_iff_hasLICQ`
- `Papers.arxiv_2603_10230.barrierObjective`, `barrierLagrangian`, `barrierKKTResidual`,
  `trueTau`, `trueLambda`
- `Papers.arxiv_2603_10230.augmentedJacobian`, `augmentedHessian`, `constraintResidual`,
  `truePsi`, `estPsi`, `nullProjector`, `trueStationarity`, `estStationarity`

## Source correspondence

Anchored to `arXiv:2603.10230v1` (`sec1.tex`, `sec2.tex`, `sec3_alg_design.tex`):

- `sec1.tex:5-7`: `stochasticObjective`, `toNonlinearProgram`.
- `sec2.tex:4-12`: `lagrangian`, `IsKKTTriple`, `isKKTTriple_iff_isKKTPoint`,
  `HasActiveLICQ`, `hasActiveLICQ_iff_hasLICQ`.
- `sec2.tex:14-30`:
  `IsStrictlyPositiveSlack`, `barrierObjective`, `barrierLagrangian`, `barrierKKTResidual`.
- `sec2.tex:37-40`: `trueTau`, `trueLambda`.
- `sec3_alg_design.tex:40-50`, `121-123`:
  `estStationarity`, `trueStationarity`.

## Formalization notes

None in this module; see `Papers/arxiv_2603_10230/README.md` (`## Formalization Notes`) for
Section 4 notes.
-/

public section

namespace Papers.arxiv_2603_10230

open Filter Matrix MeasureTheory Optimization Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Vertical Concatenation, Slack Diagonal Matrices, and Jacobian Operators -/

/-- Coordinate bound `|v i| ≤ ‖v‖` for `v ∈ EuclideanSpace ℝ ι`. -/
theorem abs_apply_le_norm {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (i : ι) :
    |v i| ≤ ‖v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]
    have hterm : (v i) ^ 2 = ‖v i‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [hterm]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

/-- Matrix-vector operator-norm bound `‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖` without unfolding `M`. -/
theorem norm_toEuclideanLin_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (x : EuclideanSpace ℝ ι₂) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  exact (M.toEuclideanLin.toContinuousLinearMap).le_opNorm x

/-- Vertical concatenation `(u ; v)` of two Euclidean vectors in `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`. -/
noncomputable def vcat {ι₁ ι₂ : Type*} (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) :
    EuclideanSpace ℝ (ι₁ ⊕ ι₂) := WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)

theorem vcat_def {ι₁ ι₂ : Type*} (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) :
    vcat u v = WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp) := by rfl
@[simp] theorem vcat_inl {ι₁ ι₂ : Type*} (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂)
    (i : ι₁) : vcat u v (Sum.inl i) = u i := by rfl
@[simp] theorem vcat_inr {ι₁ ι₂ : Type*} (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂)
    (j : ι₂) : vcat u v (Sum.inr j) = v j := by rfl

/-- First block component of a concatenated Euclidean vector in `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`. -/
noncomputable def vfst {ι₁ ι₂ : Type*} (w : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) : EuclideanSpace ℝ ι₁ :=
  WithLp.toLp 2 (fun i ↦ w (Sum.inl i))

/-- Second block component of a concatenated Euclidean vector in `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`. -/
noncomputable def vsnd {ι₁ ι₂ : Type*} (w : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) : EuclideanSpace ℝ ι₂ :=
  WithLp.toLp 2 (fun j ↦ w (Sum.inr j))

@[simp] theorem vfst_apply {ι₁ ι₂ : Type*} (w : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (i : ι₁) :
    vfst w i = w (Sum.inl i) := by rfl
@[simp] theorem vsnd_apply {ι₁ ι₂ : Type*} (w : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (j : ι₂) :
    vsnd w j = w (Sum.inr j) := by rfl
@[simp] theorem vfst_vcat {ι₁ ι₂ : Type*} (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) :
    vfst (vcat u v) = u := by ext i; rfl
@[simp] theorem vsnd_vcat {ι₁ ι₂ : Type*} (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) :
    vsnd (vcat u v) = v := by ext j; rfl
@[simp] theorem vcat_vfst_vsnd {ι₁ ι₂ : Type*} (w : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :
    vcat (vfst w) (vsnd w) = w := by ext k; cases k <;> rfl
@[simp] theorem vcat_zero {ι₁ ι₂ : Type*} :
    vcat (0 : EuclideanSpace ℝ ι₁) (0 : EuclideanSpace ℝ ι₂) = 0 := by ext k; cases k <;> rfl
theorem vcat_add {ι₁ ι₂ : Type*} (u₁ u₂ : EuclideanSpace ℝ ι₁) (v₁ v₂ : EuclideanSpace ℝ ι₂) :
    vcat (u₁ + u₂) (v₁ + v₂) = vcat u₁ v₁ + vcat u₂ v₂ := by ext k; cases k <;> rfl
theorem vcat_sub {ι₁ ι₂ : Type*} (u₁ u₂ : EuclideanSpace ℝ ι₁) (v₁ v₂ : EuclideanSpace ℝ ι₂) :
    vcat (u₁ - u₂) (v₁ - v₂) = vcat u₁ v₁ - vcat u₂ v₂ := by ext k; cases k <;> rfl
theorem vcat_smul {ι₁ ι₂ : Type*} (a : ℝ) (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) :
    vcat (a • u) (a • v) = a • vcat u v := by ext k; cases k <;> rfl

/-- Orthogonal decomposition of the inner product across `vcat`. -/
@[simp] theorem inner_vcat {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u₁ u₂ : EuclideanSpace ℝ ι₁) (v₁ v₂ : EuclideanSpace ℝ ι₂) :
    ⟪vcat u₁ v₁, vcat u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, vcat_inl, vcat_inr]

/-- Pythagorean identity `‖(u ; v)‖² = ‖u‖² + ‖v‖²` for `vcat`. -/
@[simp] theorem norm_vcat_sq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) :
    ‖vcat u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vcat, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

theorem norm_vfst_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (w : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) : ‖vfst w‖ ≤ ‖w‖ := by
  have h1 := norm_vcat_sq (vfst w) (vsnd w); rw [vcat_vfst_vsnd] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖vsnd w‖])

theorem norm_vsnd_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (w : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) : ‖vsnd w‖ ≤ ‖w‖ := by
  have h1 := norm_vcat_sq (vfst w) (vsnd w); rw [vcat_vfst_vsnd] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖vfst w‖])

theorem norm_vcat_le_add {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u : EuclideanSpace ℝ ι₁) (v : EuclideanSpace ℝ ι₂) : ‖vcat u v‖ ≤ ‖u‖ + ‖v‖ := by
  have h : ‖vcat u v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    rw [norm_vcat_sq]; nlinarith [norm_nonneg u, norm_nonneg v]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg u) (norm_nonneg v))).mp h

/-- The all-ones vector `e ∈ ℝⁿ` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
@[simp] theorem onesVec_apply {n : ℕ} (i : Fin n) : onesVec n i = 1 := by rfl

@[simp] theorem norm_onesVec (n : ℕ) : ‖onesVec n‖ = Real.sqrt n := by
  have hsq : ‖onesVec n‖ ^ 2 = (n : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [onesVec]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Strict componentwise positivity `s > 0` for a slack vector `s ∈ ℝⁿ`. -/
def IsStrictlyPositiveSlack {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) : Prop := ∀ i : Fin n, 0 < s i
@[simp] theorem isStrictlyPositiveSlack_iff {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    IsStrictlyPositiveSlack s ↔ ∀ i : Fin n, 0 < s i := by rfl
theorem IsStrictlyPositiveSlack.pos {n : ℕ} {s : EuclideanSpace ℝ (Fin n)}
    (hs : IsStrictlyPositiveSlack s) (i : Fin n) : 0 < s i := hs i

/-- Diagonal slack matrix `S = diag(s⁽¹⁾, …, s⁽ⁿ⁾) ∈ ℝ^{n×n}`. -/
def slackDiag {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal s.ofLp
theorem slackDiag_def {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    slackDiag s = Matrix.diagonal s.ofLp := by rfl

/-- Entrywise inverse diagonal matrix `S⁻¹ = diag((s⁽¹⁾)⁻¹, …, (s⁽ⁿ⁾)⁻¹) ∈ ℝ^{n×n}`. -/
noncomputable def slackDiagInv {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (s i)⁻¹)
theorem slackDiagInv_def {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    slackDiagInv s = Matrix.diagonal (fun i ↦ (s i)⁻¹) := by rfl

@[simp] theorem toEuclideanLin_slackDiag_apply {n : ℕ} (s u : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : ((slackDiag s).toEuclideanLin u) i = s i * u i := by
  change ((Matrix.diagonal s.ofLp) *ᵥ u.ofLp) i = s i * u i; simp [Matrix.mulVec_diagonal]

@[simp] theorem toEuclideanLin_slackDiagInv_apply {n : ℕ} (s u : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : ((slackDiagInv s).toEuclideanLin u) i = (s i)⁻¹ * u i := by
  change ((Matrix.diagonal fun j ↦ (s j)⁻¹) *ᵥ u.ofLp) i = (s i)⁻¹ * u i
  simp [Matrix.mulVec_diagonal]

theorem isSymm_slackDiag {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) : (slackDiag s).IsSymm :=
  Matrix.isSymm_diagonal _
theorem isSymm_slackDiagInv {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) : (slackDiagInv s).IsSymm :=
  Matrix.isSymm_diagonal _

theorem slackDiag_mul_slackDiagInv {n : ℕ} {s : EuclideanSpace ℝ (Fin n)}
    (hs : IsStrictlyPositiveSlack s) : slackDiag s * slackDiagInv s = 1 := by
  simp only [slackDiag, slackDiagInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hs i).ne'

theorem slackDiagInv_mul_slackDiag {n : ℕ} {s : EuclideanSpace ℝ (Fin n)}
    (hs : IsStrictlyPositiveSlack s) : slackDiagInv s * slackDiag s = 1 := by
  simp only [slackDiag, slackDiagInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact inv_mul_cancel₀ (hs i).ne'

theorem slackDiagInv_eq_inv {n : ℕ} {s : EuclideanSpace ℝ (Fin n)}
    (hs : IsStrictlyPositiveSlack s) : slackDiagInv s = (slackDiag s)⁻¹ :=
  (Matrix.inv_eq_right_inv (slackDiag_mul_slackDiagInv hs)).symm

/-- Jacobian matrix `∇ c(x)ᵀ ∈ ℝ^{k×d}` of a map `c : ℝᵈ → ℝᵏ` at `x`. -/
noncomputable def jacobianMatrix {d k : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin k) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ c x (EuclideanSpace.single j (1 : ℝ))) i

theorem jacobianMatrix_apply {d k : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin k) (j : Fin d) :
    jacobianMatrix c x i j = (fderiv ℝ c x (EuclideanSpace.single j (1 : ℝ))) i := by rfl

private lemma euclidean_eq_sum_single {d : ℕ} (dx : EuclideanSpace ℝ (Fin d)) :
    dx = ∑ j : Fin d, dx j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

/-- Action of `jacobianMatrix c x` on `dx ∈ ℝᵈ` equals `fderiv ℝ c x dx`. -/
@[simp] theorem toEuclideanLin_jacobianMatrix_apply {d k : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (x dx : EuclideanSpace ℝ (Fin d)) :
    (jacobianMatrix c x).toEuclideanLin dx = fderiv ℝ c x dx := by
  ext i
  change (∑ j : Fin d, jacobianMatrix c x i j * dx j) = (fderiv ℝ c x dx) i
  conv_rhs => rw [euclidean_eq_sum_single dx, map_sum]
  simp [jacobianMatrix_apply, mul_comm]

/-- Continuous linear map induced by `jacobianMatrix c x` equals `fderiv ℝ c x`. -/
theorem toContinuousLinearMap_jacobianMatrix_eq_fderiv {d k : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    (jacobianMatrix c x).toEuclideanLin.toContinuousLinearMap = fderiv ℝ c x := by
  ext dx i; exact congrArg (fun v ↦ v i) (toEuclideanLin_jacobianMatrix_apply c x dx)

/-- The $\ell_2$ operator norm of `jacobianMatrix c x - jacobianMatrix c y` equals the operator norm
of `fderiv ℝ c x - fderiv ℝ c y`. -/
theorem l2_opNorm_jacobianMatrix_sub {d k : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖jacobianMatrix c x - jacobianMatrix c y‖ = ‖fderiv ℝ c x - fderiv ℝ c y‖ := by
  rw [Matrix.l2_opNorm_def]; congr 1; ext dx : 1
  change (jacobianMatrix c x - jacobianMatrix c y).toEuclideanLin dx =
    fderiv ℝ c x dx - fderiv ℝ c y dx
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_jacobianMatrix_apply,
    toEuclideanLin_jacobianMatrix_apply]

/-- Transpose action `G(x)ᵀ λ = ∑ᵢ λᵢ ∇ c⁽ⁱ⁾(x)` when `c` is differentiable at `x`. -/
theorem toEuclideanLin_transpose_jacobianMatrix_apply {d k : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    {x : EuclideanSpace ℝ (Fin d)} (hc : DifferentiableAt ℝ c x)
    (lam : EuclideanSpace ℝ (Fin k)) :
    (jacobianMatrix c x)ᵀ.toEuclideanLin lam =
      ∑ i : Fin k, lam i • gradient (fun y ↦ c y i) x := by
  apply ext_inner_right ℝ; intro v
  have hproj : ∀ i : Fin k,
      fderiv ℝ (fun y ↦ c y i) x = (EuclideanSpace.proj i).comp (fderiv ℝ c x) := by
    intro i
    exact (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)).hasFDerivAt.comp x
      hc.hasFDerivAt).fderiv
  calc ⟪(jacobianMatrix c x)ᵀ.toEuclideanLin lam, v⟫_ℝ
      = ⟪lam, (jacobianMatrix c x).toEuclideanLin v⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, star_trivial]
        change v.ofLp ⬝ᵥ ((jacobianMatrix c x)ᵀ *ᵥ lam.ofLp) =
          ((jacobianMatrix c x) *ᵥ v.ofLp) ⬝ᵥ lam.ofLp
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    _ = ∑ i : Fin k, lam i * (fderiv ℝ c x v) i := by
        rw [toEuclideanLin_jacobianMatrix_apply, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    _ = ⟪∑ i : Fin k, lam i • gradient (fun y ↦ c y i) x, v⟫_ℝ := by
        rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply, hproj i]; rfl

private lemma gradient_neg_fun {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gradient (fun y ↦ -g y) x = -gradient g x := by
  change gradient (-g) x = -gradient g x; simp [gradient, fderiv_neg]

/-! ### 2. Problem Formulation, KKT Conditions, LICQ, and Log-Barrier System -/

/-- Stochastic expectation objective `f(x) = 𝔼_P[F(x; ξ)]` on `ℝᵈ`. -/
noncomputable def stochasticObjective {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μΞ : Measure Ξ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ξ, F x ξ ∂μΞ

theorem stochasticObjective_apply {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μΞ : Measure Ξ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    stochasticObjective μΞ F x = ∫ ξ, F x ξ ∂μΞ := by rfl

/-- Canonical translation of `min f(x) s.t. c(x) = 0, h(x) ≤ 0` into
`Optimization.NonlinearProgram` (whose sign convention is `eqCon = 0`, `ineqCon ≥ 0`). -/
def toNonlinearProgram {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    NonlinearProgram (EuclideanSpace ℝ (Fin d)) (Fin m) (Fin n) where
  obj := f
  eqCon i x := -(c x i)
  ineqCon j x := -(h x j)

@[simp]
theorem toNonlinearProgram_obj {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    (toNonlinearProgram f c h).obj = f := by rfl

@[simp]
theorem toNonlinearProgram_eqCon {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    (toNonlinearProgram f c h).eqCon i x = -(c x i) := by rfl

@[simp]
theorem toNonlinearProgram_ineqCon {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (j : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    (toNonlinearProgram f c h).ineqCon j x = -(h x j) := by rfl

theorem toNonlinearProgram_isFeasible_iff {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    (toNonlinearProgram f c h).IsFeasible x ↔ c x = 0 ∧ ∀ j : Fin n, h x j ≤ 0 := by
  rw [NonlinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨hEq, hIneq⟩
    refine ⟨?_, fun j ↦ neg_nonneg.mp (hIneq j)⟩
    ext i; exact neg_eq_zero.mp (hEq i)
  · rintro ⟨hEq, hIneq⟩
    refine ⟨fun i ↦ ?_, fun j ↦ neg_nonneg.mpr (hIneq j)⟩
    simp [hEq]

/-- Classical Lagrangian `L(x, λ, τ) = f(x) + λᵀ c(x) + τᵀ h(x)`. -/
noncomputable def lagrangian {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin m))
    (tau : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ⟪lam, c x⟫_ℝ + ⟪tau, h x⟫_ℝ

theorem lagrangian_def {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin m))
    (tau : EuclideanSpace ℝ (Fin n)) :
    lagrangian f c h x lam tau = f x + ⟪lam, c x⟫_ℝ + ⟪tau, h x⟫_ℝ := by rfl

@[simp]
theorem lagrangian_eq_nonlinearProgram {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin m))
    (tau : EuclideanSpace ℝ (Fin n)) :
    lagrangian f c h x lam tau = (toNonlinearProgram f c h).lagrangian x lam.ofLp tau.ofLp := by
  simp only [lagrangian, NonlinearProgram.lagrangian_apply, toNonlinearProgram, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  have h1 : (∑ i : Fin m, c x i * lam i) = -∑ i : Fin m, lam i * -c x i := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ j : Fin n, h x j * tau j) = -∑ j : Fin n, tau j * -h x j := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- First-order Karush–Kuhn–Tucker conditions for `min f(x) s.t. c(x) = 0, h(x) ≤ 0`. -/
def IsKKTTriple {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin d)) (lamStar : EuclideanSpace ℝ (Fin m))
    (tauStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  gradient f xStar + (jacobianMatrix c xStar)ᵀ.toEuclideanLin lamStar +
      (jacobianMatrix h xStar)ᵀ.toEuclideanLin tauStar = 0 ∧
    c xStar = 0 ∧ (∀ i : Fin n, h xStar i ≤ 0) ∧
    (∀ i : Fin n, 0 ≤ tauStar i) ∧ (∀ i : Fin n, tauStar i * h xStar i = 0)

theorem isKKTTriple_def {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin d)) (lamStar : EuclideanSpace ℝ (Fin m))
    (tauStar : EuclideanSpace ℝ (Fin n)) :
    IsKKTTriple f c h xStar lamStar tauStar =
      (gradient f xStar + (jacobianMatrix c xStar)ᵀ.toEuclideanLin lamStar +
          (jacobianMatrix h xStar)ᵀ.toEuclideanLin tauStar = 0 ∧
        c xStar = 0 ∧ (∀ i : Fin n, h xStar i ≤ 0) ∧
        (∀ i : Fin n, 0 ≤ tauStar i) ∧ (∀ i : Fin n, tauStar i * h xStar i = 0)) := by rfl

/-- Equivalence between `IsKKTTriple` and `Optimization.NonlinearProgram.IsKKTPoint` for
differentiable constraints `c` and `h`. -/
theorem isKKTTriple_iff_isKKTPoint {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hc : DifferentiableAt ℝ c xStar) (hh : DifferentiableAt ℝ h xStar)
    (lamStar : EuclideanSpace ℝ (Fin m)) (tauStar : EuclideanSpace ℝ (Fin n)) :
    IsKKTTriple f c h xStar lamStar tauStar ↔
      (toNonlinearProgram f c h).IsKKTPoint xStar lamStar.ofLp tauStar.ofLp := by
  rw [NonlinearProgram.isKKTPoint_iff_gradient, toNonlinearProgram_isFeasible_iff]
  have hstat :
      gradient f xStar - (∑ i : Fin m, lamStar i • gradient (fun y ↦ -(c y i)) xStar) -
          (∑ j : Fin n, tauStar j • gradient (fun y ↦ -(h y j)) xStar) =
        gradient f xStar + (jacobianMatrix c xStar)ᵀ.toEuclideanLin lamStar +
          (jacobianMatrix h xStar)ᵀ.toEuclideanLin tauStar := by
    rw [toEuclideanLin_transpose_jacobianMatrix_apply hc,
      toEuclideanLin_transpose_jacobianMatrix_apply hh]
    simp only [gradient_neg_fun, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  simp only [IsKKTTriple, toNonlinearProgram, mul_neg, neg_eq_zero]
  rw [hstat]; tauto

/-- Active inequality constraint index set `{i ∈ [n] | h⁽ⁱ⁾(x_*) = 0}`. -/
def activeIneqSet {d n : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin d)) : Set (Fin n) :=
  {i | h xStar i = 0}

@[simp]
theorem mem_activeIneqSet_iff {d n : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    i ∈ activeIneqSet h xStar ↔ h xStar i = 0 := by rfl

/-- Linear Independence Constraint Qualification (LICQ) at `xStar`: linear independence of
`{∇ c⁽ⁱ⁾(xStar)}ᵢ ∪ {∇ h⁽ʲ⁾(xStar)}_{j : h⁽ʲ⁾(xStar) = 0}`. -/
def HasActiveLICQ {d m n : ℕ} (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  LinearIndependent ℝ
    (Sum.elim (fun i : Fin m ↦ gradient (fun y ↦ c y i) xStar)
      (fun j : {j : Fin n // h xStar j = 0} ↦ gradient (fun y ↦ h y j.1) xStar))

theorem hasActiveLICQ_def {d m n : ℕ} (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin d)) :
    HasActiveLICQ c h xStar =
      LinearIndependent ℝ
        (Sum.elim (fun i : Fin m ↦ gradient (fun y ↦ c y i) xStar)
          (fun j : {j : Fin n // h xStar j = 0} ↦ gradient (fun y ↦ h y j.1) xStar)) := by rfl

/-- Equivalence between `HasActiveLICQ` and `Optimization.NonlinearProgram.HasLICQ`. -/
theorem hasActiveLICQ_iff_hasLICQ {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin d)) :
    HasActiveLICQ c h xStar ↔ (toNonlinearProgram f c h).HasLICQ xStar := by
  classical
  rw [NonlinearProgram.hasLICQ_iff_gradient, HasActiveLICQ,
    Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  let e :
      Fin m ⊕ {j : Fin n // h xStar j = 0} ≃
        Fin m ⊕ {j : Fin n // (toNonlinearProgram f c h).ineqCon j xStar = 0} :=
    { toFun := Sum.elim Sum.inl (fun j ↦ Sum.inr ⟨j.1, by simp [toNonlinearProgram, j.2]⟩)
      invFun := Sum.elim Sum.inl (fun j ↦ Sum.inr ⟨j.1, neg_eq_zero.mp j.2⟩)
      left_inv := fun k ↦ by cases k <;> rfl
      right_inv := fun k ↦ by cases k <;> rfl }
  constructor
  · intro hli g hg k
    have hsum :
        ∑ l, (-g (e l)) •
            Sum.elim (fun i : Fin m ↦ gradient (fun y ↦ c y i) xStar)
              (fun j : {j : Fin n // h xStar j = 0} ↦ gradient (fun y ↦ h y j.1) xStar) l = 0 := by
      rw [← Equiv.sum_comp e] at hg
      refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hg
      cases l <;> dsimp [e] <;> simp [toNonlinearProgram, gradient_neg_fun]
    exact neg_eq_zero.mp (by simpa [e.apply_symm_apply] using hli _ hsum (e.symm k))
  · intro hli g hg l
    have hsum :
        ∑ k, (-g (e.symm k)) •
            Sum.elim (fun i : Fin m ↦ gradient ((toNonlinearProgram f c h).eqCon i) xStar)
              (fun j : {j : Fin n // (toNonlinearProgram f c h).ineqCon j xStar = 0} ↦
                gradient ((toNonlinearProgram f c h).ineqCon j.1) xStar) k = 0 := by
      rw [← Equiv.sum_comp e.symm] at hg
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hg
      cases k <;> dsimp [e] <;> simp [toNonlinearProgram, gradient_neg_fun]
    exact neg_eq_zero.mp (by simpa [e.symm_apply_apply] using hli _ hsum (e l))

/-- Log-barrier objective `f(x) - θ ∑ᵢ ln(s⁽ⁱ⁾)` of the barrier problem. -/
noncomputable def barrierObjective {d n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x - θ * ∑ i : Fin n, Real.log (s i)

theorem barrierObjective_def {d n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    barrierObjective f θ x s = f x - θ * ∑ i : Fin n, Real.log (s i) := by rfl

/-- Barrier Lagrangian `L_θ(x, s, λ, τ) = f(x) - θ ∑ᵢ ln(s⁽ⁱ⁾) + λᵀ c(x) + τᵀ (h(x) + s)`. -/
noncomputable def barrierLagrangian {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (tau : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x - θ * (∑ i : Fin n, Real.log (s i)) + ⟪lam, c x⟫_ℝ + ⟪tau, h x + s⟫_ℝ

theorem barrierLagrangian_def {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (tau : EuclideanSpace ℝ (Fin n)) :
    barrierLagrangian f c h θ x s lam tau =
      f x - θ * (∑ i : Fin n, Real.log (s i)) + ⟪lam, c x⟫_ℝ + ⟪tau, h x + s⟫_ℝ := by rfl

/-- Four-block stationarity gradient `∇ L_θ(x, s, λ, τ)` of the barrier Lagrangian. -/
noncomputable def barrierKKTResidual {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (tau : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ ((Fin d ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) :=
  vcat
    (vcat
      (gradient f x + (jacobianMatrix c x)ᵀ.toEuclideanLin lam +
        (jacobianMatrix h x)ᵀ.toEuclideanLin tau)
      (-(θ • (slackDiagInv s).toEuclideanLin (onesVec n)) + tau))
    (vcat (c x) (h x + s))

theorem barrierKKTResidual_def {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (tau : EuclideanSpace ℝ (Fin n)) :
    barrierKKTResidual f c h θ x s lam tau =
      vcat
        (vcat
          (gradient f x + (jacobianMatrix c x)ᵀ.toEuclideanLin lam +
            (jacobianMatrix h x)ᵀ.toEuclideanLin tau)
          (-(θ • (slackDiagInv s).toEuclideanLin (onesVec n)) + tau))
        (vcat (c x) (h x + s)) := by rfl

theorem norm_barrierKKTResidual_sq {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (tau : EuclideanSpace ℝ (Fin n)) :
    ‖barrierKKTResidual f c h θ x s lam tau‖ ^ 2 =
      ‖gradient f x + (jacobianMatrix c x)ᵀ.toEuclideanLin lam +
          (jacobianMatrix h x)ᵀ.toEuclideanLin tau‖ ^ 2 +
        ‖-(θ • (slackDiagInv s).toEuclideanLin (onesVec n)) + tau‖ ^ 2 +
        ‖c x‖ ^ 2 + ‖h x + s‖ ^ 2 := by
  simp only [barrierKKTResidual, norm_vcat_sq]; ring

/-- True inequality Lagrange multiplier `τ_k = θ_k S_k⁻¹ e` at `(s, θ)`. -/
noncomputable def trueTau {n : ℕ} (θ : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  θ • (slackDiagInv s).toEuclideanLin (onesVec n)

theorem trueTau_def {n : ℕ} (θ : ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    trueTau θ s = θ • (slackDiagInv s).toEuclideanLin (onesVec n) := by rfl

@[simp]
theorem trueTau_apply {n : ℕ} (θ : ℝ) (s : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    trueTau θ s i = θ * (s i)⁻¹ := by simp [trueTau]

/-- True equality Lagrange multiplier `λ_k = -(G_k G_kᵀ)⁻¹ G_k (∇ f_k + θ_k J_kᵀ S_k⁻¹ e)`. -/
noncomputable def trueLambda {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  let G := jacobianMatrix c x;
  let J := jacobianMatrix h x;
  -(((G * Gᵀ)⁻¹ * G).toEuclideanLin (gradient f x + Jᵀ.toEuclideanLin (trueTau θ s)))

theorem trueLambda_def {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    trueLambda f c h θ x s =
      -((((jacobianMatrix c x * (jacobianMatrix c x)ᵀ)⁻¹ * jacobianMatrix c x).toEuclideanLin
        (gradient f x + (jacobianMatrix h x)ᵀ.toEuclideanLin (trueTau θ s)))) := by rfl

theorem norm_barrierKKTResidual_trueMultipliers_sq {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    ‖barrierKKTResidual f c h θ x s (trueLambda f c h θ x s) (trueTau θ s)‖ ^ 2 =
      ‖gradient f x + (jacobianMatrix c x)ᵀ.toEuclideanLin (trueLambda f c h θ x s) +
          (jacobianMatrix h x)ᵀ.toEuclideanLin (trueTau θ s)‖ ^ 2 +
        ‖c x‖ ^ 2 + ‖h x + s‖ ^ 2 := by
  rw [norm_barrierKKTResidual_sq]
  have hzero : -(θ • (slackDiagInv s).toEuclideanLin (onesVec n)) + trueTau θ s = 0 :=
    neg_add_cancel _
  rw [hzero, norm_zero]; ring

/-! ### 3. Augmented Operators and Projected Stationarity Measures -/

/-- Augmented block constraint Jacobian `A_k = [[G_k, 0], [J_k, S_k]]`. -/
noncomputable def augmentedJacobian {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m ⊕ Fin n) (Fin d ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (jacobianMatrix c x) 0 (jacobianMatrix h x) (slackDiag s)

theorem augmentedJacobian_def {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    augmentedJacobian c h x s =
      Matrix.fromBlocks (jacobianMatrix c x) 0 (jacobianMatrix h x) (slackDiag s) := by rfl

@[simp]
theorem toEuclideanLin_augmentedJacobian_vcat {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x dx : EuclideanSpace ℝ (Fin d)) (s dsTilde : EuclideanSpace ℝ (Fin n)) :
    (augmentedJacobian c h x s).toEuclideanLin (vcat dx dsTilde) =
      vcat ((jacobianMatrix c x).toEuclideanLin dx)
        ((jacobianMatrix h x).toEuclideanLin dx + (slackDiag s).toEuclideanLin dsTilde) := by
  ext k
  cases k with
  | inl i =>
      change ((Matrix.fromBlocks (jacobianMatrix c x) 0 (jacobianMatrix h x) (slackDiag s)) *ᵥ
        Sum.elim dx.ofLp dsTilde.ofLp) (Sum.inl i) = ((jacobianMatrix c x) *ᵥ dx.ofLp) i
      simp [Matrix.fromBlocks_mulVec]
  | inr j =>
      change ((Matrix.fromBlocks (jacobianMatrix c x) 0 (jacobianMatrix h x) (slackDiag s)) *ᵥ
        Sum.elim dx.ofLp dsTilde.ofLp) (Sum.inr j) =
        ((jacobianMatrix h x) *ᵥ dx.ofLp) j + ((slackDiag s) *ᵥ dsTilde.ofLp) j
      simp [Matrix.fromBlocks_mulVec]

/-- Augmented block model Hessian `W̄_k = diag(H̄_k, θ_k I_n)`. -/
def augmentedHessian {d n : ℕ} (barH : Matrix (Fin d) (Fin d) ℝ) (θ : ℝ) :
    Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ :=
  Matrix.fromBlocks barH 0 0 (θ • (1 : Matrix (Fin n) (Fin n) ℝ))

theorem augmentedHessian_def {d n : ℕ} (barH : Matrix (Fin d) (Fin d) ℝ) (θ : ℝ) :
    augmentedHessian (n := n) barH θ =
      Matrix.fromBlocks barH 0 0 (θ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl

@[simp]
theorem toEuclideanLin_augmentedHessian_vcat {d n : ℕ}
    (barH : Matrix (Fin d) (Fin d) ℝ) (θ : ℝ)
    (dx : EuclideanSpace ℝ (Fin d)) (dsTilde : EuclideanSpace ℝ (Fin n)) :
    (augmentedHessian barH θ).toEuclideanLin (vcat dx dsTilde) =
      vcat (barH.toEuclideanLin dx) (θ • dsTilde) := by
  ext k
  cases k with
  | inl i =>
      change ((Matrix.fromBlocks barH 0 0 (θ • (1 : Matrix (Fin n) (Fin n) ℝ))) *ᵥ
        Sum.elim dx.ofLp dsTilde.ofLp) (Sum.inl i) = (barH *ᵥ dx.ofLp) i
      simp [Matrix.fromBlocks_mulVec]
  | inr j =>
      change ((Matrix.fromBlocks barH 0 0 (θ • (1 : Matrix (Fin n) (Fin n) ℝ))) *ᵥ
        Sum.elim dx.ofLp dsTilde.ofLp) (Sum.inr j) = θ * dsTilde j
      simp [Matrix.fromBlocks_mulVec, Matrix.smul_mulVec]

theorem isSymm_augmentedHessian {d n : ℕ}
    {barH : Matrix (Fin d) (Fin d) ℝ} (hSymm : barH.IsSymm) (θ : ℝ) :
    (augmentedHessian (n := n) barH θ).IsSymm := by
  ext i j
  cases i <;> cases j <;> simp [augmentedHessian, hSymm.apply, Matrix.one_apply, eq_comm]

theorem l2_opNorm_augmentedHessian_le {d n : ℕ}
    (barH : Matrix (Fin d) (Fin d) ℝ) {θ κB θ₀ : ℝ}
    (hH : ‖barH‖ ≤ κB) (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hκB : 0 ≤ κB) :
    ‖augmentedHessian (n := n) barH θ‖ ≤ κB + θ₀ := by
  have hθ₀ : 0 ≤ θ₀ := hθ0.trans hθ
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hκB hθ₀) fun w ↦ ?_
  have hw : w = vcat (vfst w) (vsnd w) := (vcat_vfst_vsnd w).symm
  change ‖(augmentedHessian (n := n) barH θ).toEuclideanLin w‖ ≤ (κB + θ₀) * ‖w‖
  rw [hw, toEuclideanLin_augmentedHessian_vcat]
  have hsq :
      ‖vcat (barH.toEuclideanLin (vfst w)) (θ • vsnd w)‖ ^ 2 ≤
        ((κB + θ₀) * ‖vcat (vfst w) (vsnd w)‖) ^ 2 := by
    rw [mul_pow, norm_vcat_sq, norm_vcat_sq, norm_smul, Real.norm_of_nonneg hθ0]
    have h1 : ‖barH.toEuclideanLin (vfst w)‖ ≤ κB * ‖vfst w‖ :=
      (norm_toEuclideanLin_le barH (vfst w)).trans
        (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
    have h1sq : ‖barH.toEuclideanLin (vfst w)‖ ^ 2 ≤ (κB + θ₀) ^ 2 * ‖vfst w‖ ^ 2 := by
      have ha : ‖barH.toEuclideanLin (vfst w)‖ ≤ (κB + θ₀) * ‖vfst w‖ :=
        h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      have hb := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mpr ha
      linarith
    have h2sq : (θ * ‖vsnd w‖) ^ 2 ≤ (κB + θ₀) ^ 2 * ‖vsnd w‖ ^ 2 := by
      have ha : θ * ‖vsnd w‖ ≤ (κB + θ₀) * ‖vsnd w‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hb := (sq_le_sq₀ (mul_nonneg hθ0 (norm_nonneg _))
        (mul_nonneg (by positivity) (norm_nonneg _))).mpr ha
      linarith
    linarith
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (add_nonneg hκB hθ₀) (norm_nonneg _))).mp hsq

/-- Constraint violation vector `ϑ_k = (c_k ; h_k + s_k) ∈ ℝ^{m+n}`. -/
noncomputable def constraintResidual {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m ⊕ Fin n) := vcat (c x) (h x + s)
theorem constraintResidual_def {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    constraintResidual c h x s = vcat (c x) (h x + s) := by rfl

/-- Deterministic rescaled barrier objective gradient `ψ_k = (∇ f_k ; -θ_k e) ∈ ℝ^{d+n}`. -/
noncomputable def truePsi {d n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  vcat (gradient f x) (-(θ • onesVec n))
theorem truePsi_def {d n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    truePsi (n := n) f θ x = vcat (gradient f x) (-(θ • onesVec n)) := by rfl

/-- Stochastic rescaled barrier objective gradient `ψ̄_k = (ḡ_k ; -θ_k e) ∈ ℝ^{d+n}`. -/
noncomputable def estPsi {d n : ℕ} (barG : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin d ⊕ Fin n) := vcat barG (-(θ • onesVec n))
theorem estPsi_def {d n : ℕ} (barG : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    estPsi (n := n) barG θ = vcat barG (-(θ • onesVec n)) := by rfl

@[simp] theorem norm_truePsi_sub_estPsi {d n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (barG : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖truePsi (n := n) f θ x - estPsi (n := n) barG θ‖ = ‖gradient f x - barG‖ := by
  have h : truePsi (n := n) f θ x - estPsi (n := n) barG θ = vcat (gradient f x - barG) 0 := by
    simp [truePsi, estPsi, ← vcat_sub]
  rw [h]
  have hsq : ‖vcat (gradient f x - barG) (0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      ‖gradient f x - barG‖ ^ 2 := by rw [norm_vcat_sq, norm_zero]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Orthogonal projector `P_k = kerProjector A_k` onto `ker(A_k)`. -/
noncomputable def nullProjector {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℝ :=
  Optimization.kerProjector (augmentedJacobian c h x s)
theorem nullProjector_def {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    nullProjector c h x s = Optimization.kerProjector (augmentedJacobian c h x s) := by rfl

/-- Deterministic stationarity measure `Q_k = (P_k ψ_k ; ϑ_k)`. -/
noncomputable def trueStationarity {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ ((Fin d ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) :=
  vcat ((nullProjector c h x s).toEuclideanLin (truePsi f θ x)) (constraintResidual c h x s)
theorem trueStationarity_def {d m n : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    trueStationarity f c h θ x s =
      vcat ((nullProjector c h x s).toEuclideanLin (truePsi f θ x))
        (constraintResidual c h x s) := by rfl

/-- Estimated stationarity measure `Q̄_k = (P_k ψ̄_k ; ϑ_k)`. -/
noncomputable def estStationarity {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (barG : EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ ((Fin d ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) :=
  vcat ((nullProjector c h x s).toEuclideanLin (estPsi barG θ)) (constraintResidual c h x s)
theorem estStationarity_def {d m n : ℕ}
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (barG : EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    estStationarity c h barG θ x s =
      vcat ((nullProjector c h x s).toEuclideanLin (estPsi barG θ))
        (constraintResidual c h x s) := by rfl

theorem norm_trueStationarity_sub_estStationarity_le {d m n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (barG : EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin n)) :
    ‖trueStationarity f c h θ x s - estStationarity c h barG θ x s‖ ≤ ‖gradient f x - barG‖ := by
  have hsub :
      trueStationarity f c h θ x s - estStationarity c h barG θ x s =
        vcat ((nullProjector c h x s).toEuclideanLin (truePsi f θ x - estPsi barG θ)) 0 := by
    simp only [trueStationarity, estStationarity, ← vcat_sub, sub_self, map_sub]
  rw [hsub]
  have hnorm :
      ‖vcat ((nullProjector c h x s).toEuclideanLin (truePsi f θ x - estPsi barG θ))
        (0 : EuclideanSpace ℝ (Fin m ⊕ Fin n))‖ =
        ‖(nullProjector c h x s).toEuclideanLin (truePsi f θ x - estPsi barG θ)‖ := by
    have hsq := norm_vcat_sq
      ((nullProjector c h x s).toEuclideanLin (truePsi f θ x - estPsi barG θ))
      (0 : EuclideanSpace ℝ (Fin m ⊕ Fin n))
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hnorm]
  calc ‖(nullProjector c h x s).toEuclideanLin (truePsi f θ x - estPsi barG θ)‖
      ≤ ‖nullProjector c h x s‖ * ‖truePsi f θ x - estPsi barG θ‖ :=
        norm_toEuclideanLin_le _ _
    _ ≤ 1 * ‖truePsi f θ x - estPsi barG θ‖ :=
        mul_le_mul_of_nonneg_right
          (Optimization.l2_opNorm_kerProjector_le_one _) (norm_nonneg _)
    _ = ‖gradient f x - barG‖ := by rw [one_mul, norm_truePsi_sub_estPsi]

end Papers.arxiv_2603_10230
