module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Matthias Ehrhardt, Moulay
   Rchid Sidi Ammi, "A Koopman-PINN Framework for Epidemic Models: Parameter Inference and
   Forecasting", arXiv:2606.15201 (v1), https://arxiv.org/abs/2606.15201. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2606_15201.Defs

import PaperLib.Analysis.Matrix.SkewProcrustes
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# EDMD Koopman Matrix Estimation, Discrete Forecasting, and Error Metrics

Formalization of Section 4.2 lifted snapshot matrices and closed-form Moore-Penrose EDMD Koopman
least squares (`K = Y' Y^+`), Section 4.3 Step 9 discrete Koopman latent propagation and state
reconstruction, and Section 4.4 reconstruction and forecasting error metrics (`RMSE`, `MAE`,
`RelErr`, `E_{L^2}`, `E_{L^\infty}`).

## Main declarations

* `Papers.arxiv_2606_15201.liftedSnapshots`, `snapshotMatrixLeft`, `snapshotMatrixRight`, and
  `snapshotMatrixRight_eq_mul_iff`: lifted trajectory snapshots and exact matrix-column relation
  `Y' = K Y`.
* `Papers.arxiv_2606_15201.edmdKoopmanMatrix`, `edmdKoopmanMatrix_frobenius_sq_decomp`,
  `edmdKoopmanMatrix_frobenius_le`, `forall_edmdKoopmanMatrix_frobenius_le_iff`,
  `edmdKoopmanMatrix_normal_eq`, `edmdKoopmanMatrix_min_norm_le`,
  `edmdKoopmanMatrix_min_norm_eq_iff`, `edmdKoopmanMatrix_unique_iff_rank_eq`, and
  `edmdKoopmanMatrix_eq_mul_transpose_mul_inv`: closed-form Moore-Penrose EDMD estimator and its
  Pythagorean optimality, normal equation, minimum-Frobenius-norm, and full-row-rank uniqueness
  properties.
* `Papers.arxiv_2606_15201.discreteKoopmanLatent`, `discreteKoopmanForecast`, and
  `discreteKoopmanForecast_eq_of_snapshotMatrixRight_eq`: discrete latent iteration
  `z_{k+1} = K z_k` and multi-step exact reconstruction.
* `Papers.arxiv_2606_15201.rmse`, `mae`, `relErrPct`, `stateErrorL2`, `stateErrorLInf`,
  `mae_le_rmse`, `stateErrorL2_sq_eq_sum_rmse_sq`, `rmse_coord_le_stateErrorL2`, and
  `stateErrorL2_le_sqrt_five_mul_stateErrorLInf`: Section 4.4 error metrics, nonnegativity,
  vanishing characterizations, and comparison bounds.

## Source correspondence

* `paper.tex` (`arXiv:2606.15201v1`), Section 4.2
  (lines 600–642), Algorithm 1 Step 9 (lines 660–662, 798), and Section 4.4 (lines 807–838).
-/

public section

namespace Papers.arxiv_2606_15201

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### Section 4.2: Lifted snapshot matrices and Moore-Penrose EDMD least squares -/

/-- Maps a discrete sequence of `M + 1` epidemic state snapshots through an observable dictionary
`ψ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin m)` to obtain `y_n = ψ(x_n)`. -/
def liftedSnapshots {m M : ℕ} (ψ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin m))
    (x : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) : Fin (M + 1) → EuclideanSpace ℝ (Fin m) :=
  fun n ↦ ψ (x n)

theorem liftedSnapshots_def {m M : ℕ} (ψ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin m))
    (x : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) :
    liftedSnapshots ψ x = fun n ↦ ψ (x n) := by rfl

@[simp]
theorem liftedSnapshots_apply {m M : ℕ}
    (ψ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin m))
    (x : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) (n : Fin (M + 1)) :
    liftedSnapshots ψ x n = ψ (x n) := by rfl

/-- Left lifted snapshot matrix `Y = (y₀, y₁, …, y_{M-1}) ∈ ℝ^{m × M}` whose columns are the
first `M` lifted snapshots. -/
def snapshotMatrixLeft {m M : ℕ} (y : Fin (M + 1) → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin M) ℝ :=
  Matrix.of fun i k ↦ y k.castSucc i

theorem snapshotMatrixLeft_def {m M : ℕ} (y : Fin (M + 1) → EuclideanSpace ℝ (Fin m)) :
    snapshotMatrixLeft y = Matrix.of fun i k ↦ y k.castSucc i := by rfl

@[simp]
theorem snapshotMatrixLeft_apply {m M : ℕ} (y : Fin (M + 1) → EuclideanSpace ℝ (Fin m))
    (i : Fin m) (k : Fin M) : snapshotMatrixLeft y i k = y k.castSucc i := by rfl

/-- Right lifted snapshot matrix `Y' = (y₁, y₂, …, y_M) ∈ ℝ^{m × M}` whose columns are the
one-step shifted lifted snapshots. -/
def snapshotMatrixRight {m M : ℕ} (y : Fin (M + 1) → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin M) ℝ :=
  Matrix.of fun i k ↦ y k.succ i

theorem snapshotMatrixRight_def {m M : ℕ} (y : Fin (M + 1) → EuclideanSpace ℝ (Fin m)) :
    snapshotMatrixRight y = Matrix.of fun i k ↦ y k.succ i := by rfl

@[simp]
theorem snapshotMatrixRight_apply {m M : ℕ} (y : Fin (M + 1) → EuclideanSpace ℝ (Fin m))
    (i : Fin m) (k : Fin M) : snapshotMatrixRight y i k = y k.succ i := by rfl

/-- Exact discrete Koopman evolution identity across snapshot columns:
`Y' = K * Y` holds if and only if `y_{k+1} = K y_k` for every `k : Fin M`. -/
theorem snapshotMatrixRight_eq_mul_iff {m M : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin (M + 1) → EuclideanSpace ℝ (Fin m)) :
    snapshotMatrixRight y = K * snapshotMatrixLeft y ↔
      ∀ k : Fin M, y k.succ = K.toEuclideanLin (y k.castSucc) := by
  constructor
  · intro h k
    ext i
    have hi := congrFun (congrFun h i) k
    simpa [snapshotMatrixRight_apply, snapshotMatrixLeft_apply, Matrix.mul_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hi
  · intro h
    ext i k
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) (h k)
    simpa [snapshotMatrixRight_apply, snapshotMatrixLeft_apply, Matrix.mul_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hi

/-- Closed-form Moore-Penrose EDMD Koopman estimator `K = Y' * Y^+` solving
`min_{Ktilde} ‖Y' - Ktilde * Y‖_F`. -/
noncomputable def edmdKoopmanMatrix {m M : ℕ} (Y Y' : Matrix (Fin m) (Fin M) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Y' * Y.pinv

theorem edmdKoopmanMatrix_def {m M : ℕ} (Y Y' : Matrix (Fin m) (Fin M) ℝ) :
    edmdKoopmanMatrix Y Y' = Y' * Y.pinv := by rfl

/-- Pythagorean Frobenius residual identity for EDMD least squares:
`‖Y' - Ktilde * Y‖² = ‖Y' - edmdKoopmanMatrix Y Y' * Y‖² +
‖(edmdKoopmanMatrix Y Y' - Ktilde) * Y‖²`. -/
theorem edmdKoopmanMatrix_frobenius_sq_decomp {m M : ℕ} (Y Y' : Matrix (Fin m) (Fin M) ℝ)
    (Ktilde : Matrix (Fin m) (Fin m) ℝ) :
    ‖Y' - Ktilde * Y‖ ^ 2 =
      ‖Y' - edmdKoopmanMatrix Y Y' * Y‖ ^ 2 + ‖(edmdKoopmanMatrix Y Y' - Ktilde) * Y‖ ^ 2 := by
  rw [edmdKoopmanMatrix_def]
  exact Matrix.frobenius_norm_sub_mul_sq_eq_add_pinv Y' Y Ktilde

/-- Global Frobenius least-squares optimality of `edmdKoopmanMatrix Y Y'`:
`‖Y' - edmdKoopmanMatrix Y Y' * Y‖ ≤ ‖Y' - Ktilde * Y‖` for all
`Ktilde : Matrix (Fin m) (Fin m) ℝ`. -/
theorem edmdKoopmanMatrix_frobenius_le {m M : ℕ} (Y Y' : Matrix (Fin m) (Fin M) ℝ)
    (Ktilde : Matrix (Fin m) (Fin m) ℝ) :
    ‖Y' - edmdKoopmanMatrix Y Y' * Y‖ ≤ ‖Y' - Ktilde * Y‖ := by
  rw [edmdKoopmanMatrix_def]
  exact Matrix.frobenius_norm_sub_pinv_mul_le Y' Y Ktilde

/-- Characterization of all Frobenius least-squares minimizers: `Ktilde` minimizes
`B ↦ ‖Y' - B * Y‖` globally if and only if `Ktilde * Y = edmdKoopmanMatrix Y Y' * Y`. -/
theorem forall_edmdKoopmanMatrix_frobenius_le_iff {m M : ℕ} (Y Y' : Matrix (Fin m) (Fin M) ℝ)
    (Ktilde : Matrix (Fin m) (Fin m) ℝ) :
    (∀ B : Matrix (Fin m) (Fin m) ℝ, ‖Y' - Ktilde * Y‖ ≤ ‖Y' - B * Y‖) ↔
      Ktilde * Y = edmdKoopmanMatrix Y Y' * Y := by
  rw [edmdKoopmanMatrix_def]
  exact Matrix.forall_frobenius_norm_sub_mul_le_iff

/-- Normal equation satisfied by the Moore-Penrose EDMD Koopman matrix:
`edmdKoopmanMatrix Y Y' * Y * Yᵀ = Y' * Yᵀ`. -/
theorem edmdKoopmanMatrix_normal_eq {m M : ℕ} (Y Y' : Matrix (Fin m) (Fin M) ℝ) :
    edmdKoopmanMatrix Y Y' * Y * Yᵀ = Y' * Yᵀ := by
  rw [edmdKoopmanMatrix_def, Matrix.mul_assoc Y' Y.pinv Y, Matrix.mul_assoc Y' (Y.pinv * Y) Yᵀ]
  have hnorm : Y.pinv * Y * Yᵀ = Yᵀ := by
    calc
      Y.pinv * Y * Yᵀ = (Y.pinv * Y)ᵀ * Yᵀ := by rw [(Matrix.isHermitian_pinv_mul Y).isSymm]
      _ = (Y * Y.pinv * Y)ᵀ := by rw [← Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Yᵀ := by rw [Matrix.mul_pinv_mul_self]
  rw [hnorm]

/-- Minimum-Frobenius-norm optimality among all least-squares minimizers: if
`Ktilde * Y = edmdKoopmanMatrix Y Y' * Y`, then `‖edmdKoopmanMatrix Y Y'‖ ≤ ‖Ktilde‖`. -/
theorem edmdKoopmanMatrix_min_norm_le {m M : ℕ} {Y Y' : Matrix (Fin m) (Fin M) ℝ}
    {Ktilde : Matrix (Fin m) (Fin m) ℝ} (hK : Ktilde * Y = edmdKoopmanMatrix Y Y' * Y) :
    ‖edmdKoopmanMatrix Y Y'‖ ≤ ‖Ktilde‖ := by
  rw [edmdKoopmanMatrix_def] at hK ⊢
  exact Matrix.frobenius_norm_mul_pinv_le_of_mul_eq hK

/-- Uniqueness of the minimum-Frobenius-norm least-squares minimizer: among matrices satisfying
`Ktilde * Y = edmdKoopmanMatrix Y Y' * Y`, equality `‖Ktilde‖ = ‖edmdKoopmanMatrix Y Y'‖` holds
if and only if `Ktilde = edmdKoopmanMatrix Y Y'`. -/
theorem edmdKoopmanMatrix_min_norm_eq_iff {m M : ℕ} {Y Y' : Matrix (Fin m) (Fin M) ℝ}
    {Ktilde : Matrix (Fin m) (Fin m) ℝ} (hK : Ktilde * Y = edmdKoopmanMatrix Y Y' * Y) :
    ‖Ktilde‖ = ‖edmdKoopmanMatrix Y Y'‖ ↔ Ktilde = edmdKoopmanMatrix Y Y' := by
  rw [edmdKoopmanMatrix_def] at hK ⊢
  exact Matrix.frobenius_norm_eq_mul_pinv_iff_of_mul_eq hK

/-- For positive observable dimension `0 < m`, `edmdKoopmanMatrix Y Y'` is the unique global
Frobenius least-squares minimizer if and only if `Y` has full row rank `Y.rank = m`. -/
theorem edmdKoopmanMatrix_unique_iff_rank_eq {m M : ℕ} (hm : 0 < m)
    (Y Y' : Matrix (Fin m) (Fin M) ℝ) :
    (∀ Ktilde : Matrix (Fin m) (Fin m) ℝ,
      ‖Y' - Ktilde * Y‖ = ‖Y' - edmdKoopmanMatrix Y Y' * Y‖ → Ktilde = edmdKoopmanMatrix Y Y') ↔
      Y.rank = m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [edmdKoopmanMatrix_def]
  simpa only [Fintype.card_fin] using
    Matrix.forall_frobenius_norm_sub_mul_eq_imp_eq_iff_rank_eq_card Y' Y

/-- Closed-form normal-equation expression `edmdKoopmanMatrix Y Y' = Y' * Yᵀ * (Y * Yᵀ)⁻¹`
whenever `Y` has full row rank `Y.rank = m`. -/
theorem edmdKoopmanMatrix_eq_mul_transpose_mul_inv {m M : ℕ} (Y Y' : Matrix (Fin m) (Fin M) ℝ)
    (hY : Y.rank = m) :
    edmdKoopmanMatrix Y Y' = Y' * Yᵀ * (Y * Yᵀ)⁻¹ := by
  have hinj : Function.Injective Y.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective Y).mp (by simpa only [Fintype.card_fin] using hY)
  rw [edmdKoopmanMatrix_def, Matrix.pinv_eq_of_vecMul_injective hinj, Matrix.mul_assoc]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]

/-! ### Section 4.3 Step 9: Discrete Koopman forecasting -/

/-- Discrete `k`-step latent Koopman state `z_k = K^k z₀` in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def discreteKoopmanLatent {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (K ^ k).toEuclideanLin z₀

theorem discreteKoopmanLatent_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    discreteKoopmanLatent K z₀ k = (K ^ k).toEuclideanLin z₀ := by rfl

@[simp]
theorem discreteKoopmanLatent_zero {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) :
    discreteKoopmanLatent K z₀ 0 = z₀ := by
  simp [discreteKoopmanLatent_def]

@[simp]
theorem discreteKoopmanLatent_succ {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    discreteKoopmanLatent K z₀ (k + 1) = K.toEuclideanLin (discreteKoopmanLatent K z₀ k) := by
  rw [discreteKoopmanLatent_def, pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    ← discreteKoopmanLatent_def]

/-- Discrete `k`-step Koopman state forecast `x̂_k = Ψ(K^k z₀)` in `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def discreteKoopmanForecast {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 5))
    (z₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : EuclideanSpace ℝ (Fin 5) :=
  Ψ (discreteKoopmanLatent K z₀ k)

theorem discreteKoopmanForecast_def {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 5))
    (z₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    discreteKoopmanForecast K Ψ z₀ k = Ψ (discreteKoopmanLatent K z₀ k) := by rfl

/-- Exact multi-step snapshot reconstruction: if `snapshotMatrixRight y = K * snapshotMatrixLeft y`
and the decoder `Ψ` recovers `x n` from `y n`, then iterating `discreteKoopmanForecast` from
`z₀ = y 0` reproduces every snapshot `x n` for `n : Fin (M + 1)`. -/
theorem discreteKoopmanForecast_eq_of_snapshotMatrixRight_eq {m M : ℕ}
    (K : Matrix (Fin m) (Fin m) ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 5))
    (x : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) (y : Fin (M + 1) → EuclideanSpace ℝ (Fin m))
    (hstep : snapshotMatrixRight y = K * snapshotMatrixLeft y)
    (hdec : ∀ n : Fin (M + 1), Ψ (y n) = x n) (n : Fin (M + 1)) :
    discreteKoopmanForecast K Ψ (y 0) n.1 = x n := by
  have hcol : ∀ k : Fin M, y k.succ = K.toEuclideanLin (y k.castSucc) :=
    (snapshotMatrixRight_eq_mul_iff K y).mp hstep
  have hlat : ∀ (k : ℕ) (hk : k < M + 1), discreteKoopmanLatent K (y 0) k = y ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; rw [discreteKoopmanLatent_zero]; rfl
    | succ k ih =>
      intro hk
      have hkM : k < M := Nat.lt_of_succ_lt_succ hk
      rw [discreteKoopmanLatent_succ, ih (Nat.lt_trans hkM (Nat.lt_succ_self M))]
      exact (hcol ⟨k, hkM⟩).symm
  rw [discreteKoopmanForecast_def, hlat n.1 n.2, Fin.eta, hdec n]

/-! ### Section 4.4: Reconstruction and forecasting error metrics -/

/-- Compartment-wise root mean square error
`RMSE(u, uhat) = sqrt(((M + 1)⁻¹) * ∑_{n=0}^M (u_n - uhat_n)²)`. -/
noncomputable def rmse {M : ℕ} (u uhat : Fin (M + 1) → ℝ) : ℝ :=
  Real.sqrt (((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), (u n - uhat n) ^ 2)

theorem rmse_def {M : ℕ} (u uhat : Fin (M + 1) → ℝ) :
    rmse u uhat = Real.sqrt (((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), (u n - uhat n) ^ 2) := by rfl

/-- Compartment-wise mean absolute error
`MAE(u, uhat) = (M + 1)⁻¹ * ∑_{n=0}^M |u_n - uhat_n|`. -/
noncomputable def mae {M : ℕ} (u uhat : Fin (M + 1) → ℝ) : ℝ :=
  ((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), |u n - uhat n|

theorem mae_def {M : ℕ} (u uhat : Fin (M + 1) → ℝ) :
    mae u uhat = ((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), |u n - uhat n| := by rfl

/-- Compartment-wise relative `ℓ²` percentage error
`RelErr(u, uhat) = (‖u - uhat‖₂ / ‖u‖₂) * 100`. -/
noncomputable def relErrPct {M : ℕ} (u uhat : Fin (M + 1) → ℝ) : ℝ :=
  (‖WithLp.toLp 2 u - WithLp.toLp 2 uhat‖ / ‖WithLp.toLp 2 u‖) * 100

theorem relErrPct_def {M : ℕ} (u uhat : Fin (M + 1) → ℝ) :
    relErrPct u uhat =
      (‖WithLp.toLp 2 u - WithLp.toLp 2 uhat‖ / ‖WithLp.toLp 2 u‖) * 100 := by rfl

/-- Discrete `L²` trajectory error across all five epidemic compartments:
`E_{L²}(x, xhat) = sqrt(((M + 1)⁻¹) * ∑_{n=0}^M ‖x_n - xhat_n‖₂²)`. -/
noncomputable def stateErrorL2 {M : ℕ} (x xhat : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Real.sqrt (((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), ‖x n - xhat n‖ ^ 2)

theorem stateErrorL2_def {M : ℕ} (x xhat : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) :
    stateErrorL2 x xhat =
      Real.sqrt (((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), ‖x n - xhat n‖ ^ 2) := by rfl

/-- Discrete `L^∞` maximum trajectory error across time steps and epidemic compartments:
`E_{L^∞}(x, xhat) = max_{0 ≤ n ≤ M} ‖x_n - xhat_n‖_∞`. -/
noncomputable def stateErrorLInf {M : ℕ} (x xhat : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖WithLp.ofLp (x n - xhat n)‖

theorem stateErrorLInf_def {M : ℕ} (x xhat : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) :
    stateErrorLInf x xhat =
      Finset.univ.sup' Finset.univ_nonempty fun n ↦ ‖WithLp.ofLp (x n - xhat n)‖ := by rfl

private lemma inv_succ_pos (M : ℕ) : (0 : ℝ) < ((M : ℝ) + 1)⁻¹ := by positivity

private lemma inv_succ_ne_zero (M : ℕ) : ((M : ℝ) + 1)⁻¹ ≠ 0 := (inv_succ_pos M).ne'

/-- `rmse` is always nonnegative. -/
theorem rmse_nonneg {M : ℕ} (u uhat : Fin (M + 1) → ℝ) : 0 ≤ rmse u uhat :=
  Real.sqrt_nonneg _

/-- `mae` is always nonnegative. -/
theorem mae_nonneg {M : ℕ} (u uhat : Fin (M + 1) → ℝ) : 0 ≤ mae u uhat := by
  rw [mae_def]; exact mul_nonneg (inv_succ_pos M).le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `relErrPct` is always nonnegative. -/
theorem relErrPct_nonneg {M : ℕ} (u uhat : Fin (M + 1) → ℝ) : 0 ≤ relErrPct u uhat := by
  rw [relErrPct_def]; positivity

/-- `stateErrorL2` is always nonnegative. -/
theorem stateErrorL2_nonneg {M : ℕ} (x xhat : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) :
    0 ≤ stateErrorL2 x xhat :=
  Real.sqrt_nonneg _

/-- `stateErrorLInf` is always nonnegative. -/
theorem stateErrorLInf_nonneg {M : ℕ} (x xhat : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) :
    0 ≤ stateErrorLInf x xhat := by
  rw [stateErrorLInf_def]
  exact le_trans (norm_nonneg _) (Finset.le_sup' (f := fun n ↦ ‖WithLp.ofLp (x n - xhat n)‖)
    (Finset.mem_univ (0 : Fin (M + 1))))

/-- `rmse u uhat = 0` holds if and only if `uhat = u`. -/
theorem rmse_eq_zero_iff {M : ℕ} (u uhat : Fin (M + 1) → ℝ) :
    rmse u uhat = 0 ↔ uhat = u := by
  have hnn : 0 ≤ ((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), (u n - uhat n) ^ 2 :=
    mul_nonneg (inv_succ_pos M).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [rmse_def, Real.sqrt_eq_zero hnn, mul_eq_zero, or_iff_right (inv_succ_ne_zero M),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero, funext_iff, eq_comm]

/-- `mae u uhat = 0` holds if and only if `uhat = u`. -/
theorem mae_eq_zero_iff {M : ℕ} (u uhat : Fin (M + 1) → ℝ) :
    mae u uhat = 0 ↔ uhat = u := by
  rw [mae_def, mul_eq_zero, or_iff_right (inv_succ_ne_zero M),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero, funext_iff, eq_comm]

/-- Under `u ≠ 0`, `relErrPct u uhat = 0` holds if and only if `uhat = u`. -/
theorem relErrPct_eq_zero_iff {M : ℕ} {u : Fin (M + 1) → ℝ} (hu : u ≠ 0)
    (uhat : Fin (M + 1) → ℝ) :
    relErrPct u uhat = 0 ↔ uhat = u := by
  have hnorm_ne : ‖WithLp.toLp 2 u‖ ≠ 0 := fun h ↦ hu <| funext fun n ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin (M + 1)) ↦ v n) (norm_eq_zero.mp h)
  rw [relErrPct_def, mul_eq_zero, or_iff_left (by norm_num), div_eq_zero_iff,
    or_iff_left hnorm_ne, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ funext fun n ↦
    (congrArg (fun v : EuclideanSpace ℝ (Fin (M + 1)) ↦ v n) h).symm, fun h ↦ by subst h; rfl⟩

/-- `stateErrorL2 x xhat = 0` holds if and only if `xhat = x`. -/
theorem stateErrorL2_eq_zero_iff {M : ℕ} (x xhat : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) :
    stateErrorL2 x xhat = 0 ↔ xhat = x := by
  have hnn : 0 ≤ ((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), ‖x n - xhat n‖ ^ 2 :=
    mul_nonneg (inv_succ_pos M).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [stateErrorL2_def, Real.sqrt_eq_zero hnn, mul_eq_zero, or_iff_right (inv_succ_ne_zero M),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left]
  refine ⟨fun h ↦ ?_, by rintro rfl n; simp⟩
  ext n j
  have hx : x n - xhat n = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (h n))
  exact (sub_eq_zero.mp (congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v j) hx)).symm

/-- `stateErrorLInf x xhat = 0` holds if and only if `xhat = x`. -/
theorem stateErrorLInf_eq_zero_iff {M : ℕ} (x xhat : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) :
    stateErrorLInf x xhat = 0 ↔ xhat = x := by
  rw [stateErrorLInf_def]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  ext n j
  have hle : ‖WithLp.ofLp (x n - xhat n)‖ ≤ 0 :=
    h ▸ Finset.le_sup' (f := fun k ↦ ‖WithLp.ofLp (x k - xhat k)‖) (Finset.mem_univ n)
  exact (sub_eq_zero.mp (congrFun (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))) j)).symm

/-- Jensen / Cauchy-Schwarz inequality between mean absolute error and root mean square error:
`MAE(u, uhat) ≤ RMSE(u, uhat)`. -/
theorem mae_le_rmse {M : ℕ} (u uhat : Fin (M + 1) → ℝ) : mae u uhat ≤ rmse u uhat := by
  rw [mae_def, rmse_def]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  have hnn : 0 ≤ ((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), (u n - uhat n) ^ 2 :=
    mul_nonneg (inv_succ_pos M).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.sq_sqrt hnn, mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (M + 1)))
    (fun _ ↦ (1 : ℝ)) (fun n ↦ |u n - uhat n|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  have hcard_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  calc
    (((M : ℝ) + 1)⁻¹) ^ 2 * (∑ n : Fin (M + 1), |u n - uhat n|) ^ 2
        ≤ (((M : ℝ) + 1)⁻¹) ^ 2 * (((M : ℝ) + 1) * ∑ n : Fin (M + 1), (u n - uhat n) ^ 2) :=
          mul_le_mul_of_nonneg_left (by simpa [Nat.cast_add, Nat.cast_one] using hcs) (sq_nonneg _)
    _ = ((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), (u n - uhat n) ^ 2 := by
          field_simp [hcard_pos.ne']

/-- Exact compartment-wise decomposition of the discrete `L²` trajectory error:
`E_{L²}(x, xhat)² = ∑_{j=0}^4 RMSE(x_j, xhat_j)²`. -/
theorem stateErrorL2_sq_eq_sum_rmse_sq {M : ℕ}
    (x xhat : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) :
    stateErrorL2 x xhat ^ 2 = ∑ j : Fin 5, rmse (fun n ↦ x n j) (fun n ↦ xhat n j) ^ 2 := by
  have hx_nn : 0 ≤ ((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), ‖x n - xhat n‖ ^ 2 :=
    mul_nonneg (inv_succ_pos M).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [stateErrorL2_def, Real.sq_sqrt hx_nn]
  have hrmse_sq : ∀ j : Fin 5,
      rmse (fun n ↦ x n j) (fun n ↦ xhat n j) ^ 2 =
        ((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), (x n j - xhat n j) ^ 2 := fun j ↦ by
    have hj_nn : 0 ≤ ((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), (x n j - xhat n j) ^ 2 :=
      mul_nonneg (inv_succ_pos M).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [rmse_def, Real.sq_sqrt hj_nn]
  simp_rw [hrmse_sq, ← Finset.mul_sum]
  congr 1
  calc
    ∑ n : Fin (M + 1), ‖x n - xhat n‖ ^ 2
        = ∑ n : Fin (M + 1), ∑ j : Fin 5, (x n j - xhat n j) ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [PiLp.sub_apply]
    _ = ∑ j : Fin 5, ∑ n : Fin (M + 1), (x n j - xhat n j) ^ 2 := Finset.sum_comm

/-- Each compartment RMSE is bounded above by the full-state discrete `L²` error. -/
theorem rmse_coord_le_stateErrorL2 {M : ℕ}
    (x xhat : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) (j : Fin 5) :
    rmse (fun n ↦ x n j) (fun n ↦ xhat n j) ≤ stateErrorL2 x xhat := by
  refine le_of_sq_le_sq ?_ (stateErrorL2_nonneg x xhat)
  rw [stateErrorL2_sq_eq_sum_rmse_sq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (rmse (fun n ↦ x n k) (fun n ↦ xhat n k)))
    (Finset.mem_univ j)

/-- Norm equivalence bound between discrete `L²` and `L^∞` state trajectory errors:
`E_{L²}(x, xhat) ≤ √5 * E_{L^∞}(x, xhat)`. -/
theorem stateErrorL2_le_sqrt_five_mul_stateErrorLInf {M : ℕ}
    (x xhat : Fin (M + 1) → EuclideanSpace ℝ (Fin 5)) :
    stateErrorL2 x xhat ≤ Real.sqrt 5 * stateErrorLInf x xhat := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 5) (stateErrorLInf_nonneg x xhat))
  rw [stateErrorL2_sq_eq_sum_rmse_sq, mul_pow, Real.sq_sqrt (by norm_num)]
  have hcomp : ∀ j : Fin 5,
      rmse (fun n ↦ x n j) (fun n ↦ xhat n j) ^ 2 ≤ stateErrorLInf x xhat ^ 2 := fun j ↦ by
    have hj_nn : 0 ≤ ((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), (x n j - xhat n j) ^ 2 :=
      mul_nonneg (inv_succ_pos M).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [rmse_def, Real.sq_sqrt hj_nn]
    have hpt : ∀ n : Fin (M + 1), (x n j - xhat n j) ^ 2 ≤ stateErrorLInf x xhat ^ 2 := fun n ↦ by
      have hcoord : |x n j - xhat n j| ≤ stateErrorLInf x xhat := by
        have h1 : ‖WithLp.ofLp (x n - xhat n) j‖ ≤ ‖WithLp.ofLp (x n - xhat n)‖ :=
          norm_le_pi_norm (WithLp.ofLp (x n - xhat n)) j
        have h2 : ‖WithLp.ofLp (x n - xhat n)‖ ≤ stateErrorLInf x xhat := by
          rw [stateErrorLInf_def]
          exact Finset.le_sup' (f := fun k ↦ ‖WithLp.ofLp (x k - xhat k)‖) (Finset.mem_univ n)
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using le_trans h1 h2
      rw [← sq_abs (x n j - xhat n j)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2
    have hsum : ∑ n : Fin (M + 1), (x n j - xhat n j) ^ 2 ≤
        ((M : ℝ) + 1) * stateErrorLInf x xhat ^ 2 := by
      calc
        ∑ n : Fin (M + 1), (x n j - xhat n j) ^ 2
            ≤ ∑ _n : Fin (M + 1), stateErrorLInf x xhat ^ 2 :=
              Finset.sum_le_sum fun n _ ↦ hpt n
        _ = ((M : ℝ) + 1) * stateErrorLInf x xhat ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hcard_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    calc
      ((M : ℝ) + 1)⁻¹ * ∑ n : Fin (M + 1), (x n j - xhat n j) ^ 2
          ≤ ((M : ℝ) + 1)⁻¹ * (((M : ℝ) + 1) * stateErrorLInf x xhat ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (inv_succ_pos M).le
      _ = stateErrorLInf x xhat ^ 2 := by field_simp [hcard_pos.ne']
  calc
    ∑ j : Fin 5, rmse (fun n ↦ x n j) (fun n ↦ xhat n j) ^ 2
        ≤ ∑ _j : Fin 5, stateErrorLInf x xhat ^ 2 := Finset.sum_le_sum fun j _ ↦ hcomp j
    _ = 5 * stateErrorLInf x xhat ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

end Papers.arxiv_2606_15201
