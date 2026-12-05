module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyu Qiu, Filippos Fotiadis, Xinjie Liu,
   Christian Ellis, Jesse Milzman, Wesley Suttle, Ufuk Topcu, David Fridovich-Keil,
   "Linear-Quadratic Gaussian Games with Distributed Sparse Estimation", arXiv:2603.17202 (v1),
   https://arxiv.org/abs/2603.17202. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2603_17202.Model
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Sparse Estimation via Group Lasso and Conic Reformulation

Formalization of Section III.C (`\label{sec:sparse_est_group_lasso}`, eqs. (12)–(14),
Proposition 1) and Section III.D (eq. (15)) of Qiu et al. (`arXiv:2603.17202v1`), including
existence of group lasso minimizers and complete equivalence with the second-order cone conic
program.

## Main declarations

* Sensor block-column partition & group lasso objective: `sensorColBlock`, `groupLassoObj`,
  `frobenius_norm_sq_eq_sum_sensorColBlock`, `exists_groupLasso_minimizer`.
* Column-major matrix vectorization & Kronecker identity: `matVec`,
  `matVec_eq_matrixVecMeasurableEquiv`, `norm_matVec_eq_frobenius`, `matVec_mul_right`,
  `vecGroupLassoObj`, `groupLassoObj_eq_vecGroupLassoObj`.
* Second-order cone conic program equivalence (Proposition 1): `ConicGroupLassoFeasible`,
  `conicGroupLassoObj`, `convex_conicGroupLassoFeasible`, `convexOn_conicGroupLassoObj`,
  `canonicalSlack_feasible`, `groupLassoObj_le_conicGroupLassoObj`,
  `isGroupLassoMinimizer_of_isConicMinimizer`, `conicMinimizer_slack_eq_norm_of_pos`,
  `isGroupLassoMinimizer_iff_isConicMinimizer`, `groupLasso_equiv_conic_program`,
  `lqGame_groupLasso_equiv_conic_program`.
* Hard-threshold reset & control-adaptive regularization: `thresholdResetBlock`,
  `thresholdResetGain`, `gainColBlock`, `controlAdaptiveLambda`, `adaptiveAgentLambda`,
  `controlAdaptiveLambda_pos`.

## Source correspondence

Corresponds to `sensor_selection.tex`
(`\label{sec:sparse_est_group_lasso}`, `\label{eqn:lasso_sparse_estimation}`,
`\label{eqn:vec_group_lasso}`, `\label{eqn:second-order_cone_optimization}`,
`\label{eqn:reset_rule}`, `\label{eqn:adaptive_lambda}`).

## Source notes

* In eqs. (11)–(13) of `sensor_selection.tex`, the target matrix
  is written as $\Sigma_t^{i-} C_t^i$ instead of $\Sigma_t^{i-} C_t^{i\top}$. Since
  $C_t^i \in \mathbb{R}^{p_i \times n}$ and $\Sigma_t^{i-} \in \mathbb{R}^{n \times n}$,
  $\Sigma_t^{i-} C_t^i$ is only dimensionally valid when $p_i = n$ (e.g. $C_t^i = I_n$); for
  general $C_t^i$, the normal equation $K_t^{i\star}(C_t^i \Sigma_t^{i-} C_t^{i\top} + V_t^i) =
  \Sigma_t^{i-} C_t^{i\top}$ requires $M = \Sigma_t^{i-} C_t^{i\top} \in \mathbb{R}^{n \times p_i}$.
* In eq. (13), the paper writes $(S \otimes I)\mathrm{vec}(K_t^i)$ for
  $S = C_t^i \Sigma_t^{i-} C_t^{i\top} + V_t^i$; the general identity is
  $\mathrm{vec}(K S) = (S^\top \otimes I)\mathrm{vec}(K)$, which equals
  $(S \otimes I)\mathrm{vec}(K)$ because $S$ is symmetric ($S^\top = S$).
-/

@[expose] public section

namespace Papers.arxiv_2603_17202

open scoped Kronecker Matrix Matrix.Norms.Frobenius

/-! ### 1. Sensor block-column partition & group lasso objective -/

/-- Extract the `ρ`-th sensor block column `K[ρ] ∈ ℝ^{n × s_ρ}` from an estimation gain matrix
`K ∈ ℝ^{n × p}` partitioned across `P` sensor groups of sizes `sDim ρ`. -/
def sensorColBlock {n P : ℕ} {sDim : Fin P → ℕ}
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (ρ : Fin P) :
    Matrix (Fin n) (Fin (sDim ρ)) ℝ :=
  Matrix.of fun r c ↦ K r ⟨ρ, c⟩

/-- Definitional expansion of `sensorColBlock`. -/
theorem sensorColBlock_def {n P : ℕ} {sDim : Fin P → ℕ}
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (ρ : Fin P) :
    sensorColBlock K ρ = Matrix.of fun r c ↦ K r ⟨ρ, c⟩ := rfl
@[simp] theorem sensorColBlock_apply {n P : ℕ} {sDim : Fin P → ℕ}
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (ρ : Fin P) (r : Fin n) (c : Fin (sDim ρ)) :
    sensorColBlock K ρ r c = K r ⟨ρ, c⟩ := rfl
@[simp] theorem sensorColBlock_add {n P : ℕ} {sDim : Fin P → ℕ}
    (K₁ K₂ : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (ρ : Fin P) :
    sensorColBlock (K₁ + K₂) ρ = sensorColBlock K₁ ρ + sensorColBlock K₂ ρ := rfl
@[simp] theorem sensorColBlock_smul {n P : ℕ} {sDim : Fin P → ℕ} (a : ℝ)
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (ρ : Fin P) :
    sensorColBlock (a • K) ρ = a • sensorColBlock K ρ := rfl

/-- Group lasso sparse estimation objective `‖K S - M‖_F^2 + ∑ ρ, λ_ρ ‖K[ρ]‖_F`. -/
noncomputable def groupLassoObj {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (lam : Fin P → ℝ)
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) : ℝ :=
  ‖K * S - M‖ ^ 2 + ∑ ρ : Fin P, lam ρ * ‖sensorColBlock K ρ‖
/-- Definitional expansion of `groupLassoObj`. -/
theorem groupLassoObj_def {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (lam : Fin P → ℝ)
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) :
    groupLassoObj S M lam K =
      ‖K * S - M‖ ^ 2 + ∑ ρ : Fin P, lam ρ * ‖sensorColBlock K ρ‖ := rfl

private lemma frobenius_norm_sq_eq_sum {a b : Type*} [Fintype a] [Fintype b]
    (X : Matrix a b ℝ) : ‖X‖ ^ 2 = ∑ i : a, ∑ j : b, X i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

/-- The squared Frobenius norm of `K` decomposes orthogonally across its sensor block columns
`sensorColBlock K ρ`. -/
theorem frobenius_norm_sq_eq_sum_sensorColBlock {n P : ℕ} {sDim : Fin P → ℕ}
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) :
    ‖K‖ ^ 2 = ∑ ρ : Fin P, ‖sensorColBlock K ρ‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum]
  simp_rw [frobenius_norm_sq_eq_sum, sensorColBlock_apply, Fintype.sum_sigma]
  rw [Finset.sum_comm]

private lemma continuous_sensorColBlock {n P : ℕ} {sDim : Fin P → ℕ} (ρ : Fin P) :
    Continuous (fun K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ ↦ sensorColBlock K ρ) :=
  continuous_matrix fun r c ↦ continuous_id.matrix_elem r (⟨ρ, c⟩ : PlayerBlockIdx sDim)

private lemma continuous_groupLassoObj {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (lam : Fin P → ℝ) :
    Continuous (groupLassoObj S M lam) :=
  (((Continuous.matrix_mul continuous_id continuous_const).sub continuous_const).norm.pow 2).add
    (continuous_finsetSum Finset.univ fun ρ _ ↦
      continuous_const.mul (continuous_sensorColBlock ρ).norm)

/-- Existence of a global minimizer for `groupLassoObj S M lam` whenever `S` is invertible
(`IsUnit S`) and the regularization weights are nonnegative (`∀ ρ, 0 ≤ lam ρ`). -/
theorem exists_groupLasso_minimizer {n P : ℕ} {sDim : Fin P → ℕ}
    {S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ} (hS : IsUnit S)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 ≤ lam ρ) :
    ∃ KHat : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ,
      ∀ K, groupLassoObj S M lam KHat ≤ groupLassoObj S M lam K := by
  have hS_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  let c₀ : ℝ := groupLassoObj S M lam 0
  let R : ℝ := (Real.sqrt c₀ + ‖M‖) * ‖S⁻¹‖
  have hR_nonneg : 0 ≤ R := by positivity
  let ball : Set (Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) := Metric.closedBall 0 R
  obtain ⟨KHat, _, hKHat_min⟩ := (isCompact_closedBall (0 : Matrix _ _ ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩ (continuous_groupLassoObj S M lam).continuousOn
  refine ⟨KHat, fun K ↦ ?_⟩
  by_cases hmem : K ∈ ball
  · exact hKHat_min hmem
  · have hKHat_le_c₀ : groupLassoObj S M lam KHat ≤ c₀ :=
      hKHat_min (Metric.mem_closedBall_self hR_nonneg)
    have hgt : R < ‖K‖ := by simpa [ball, Metric.mem_closedBall, dist_zero_right] using hmem
    have hK_le : ‖K‖ ≤ (‖K * S - M‖ + ‖M‖) * ‖S⁻¹‖ := by
      calc ‖K‖ = ‖(K * S) * S⁻¹‖ := by rw [Matrix.mul_assoc, hS_inv, Matrix.mul_one]
        _ ≤ ‖K * S‖ * ‖S⁻¹‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖K * S - M‖ + ‖M‖) * ‖S⁻¹‖ := mul_le_mul_of_nonneg_right
              (by simpa [sub_add_cancel] using norm_add_le (K * S - M) M) (norm_nonneg _)
    have hKS_norm : Real.sqrt c₀ < ‖K * S - M‖ := by
      have hmul : (Real.sqrt c₀ + ‖M‖) * ‖S⁻¹‖ < (‖K * S - M‖ + ‖M‖) * ‖S⁻¹‖ :=
        lt_of_lt_of_le hgt hK_le
      linarith [lt_of_mul_lt_mul_right hmul (norm_nonneg _)]
    have hc₀_nonneg : 0 ≤ c₀ := by
      change 0 ≤ ‖(0 : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) * S - M‖ ^ 2 +
        ∑ ρ : Fin P, lam ρ * ‖sensorColBlock (0 : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) ρ‖
      exact add_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun ρ _ ↦ mul_nonneg (hlam ρ) (norm_nonneg _))
    have hsq_lt : c₀ < ‖K * S - M‖ ^ 2 := by
      rw [← Real.sq_sqrt hc₀_nonneg]
      nlinarith [Real.sqrt_nonneg c₀, norm_nonneg (K * S - M)]
    have hpen_nonneg : 0 ≤ ∑ ρ : Fin P, lam ρ * ‖sensorColBlock K ρ‖ :=
      Finset.sum_nonneg fun ρ _ ↦ mul_nonneg (hlam ρ) (norm_nonneg _)
    exact hKHat_le_c₀.trans (by rw [groupLassoObj_def]; linarith)

/-! ### 2. Column-major matrix vectorization & Kronecker identity -/

/-- Column-major vectorization `vec(X) ∈ ℝ^{b × a}` of a matrix `X ∈ ℝ^{a × b}` using
`TauCeti.matrixVecMeasurableEquiv 2`. -/
def matVec {a b : Type*} (X : Matrix a b ℝ) : EuclideanSpace ℝ (b × a) :=
  TauCeti.matrixVecMeasurableEquiv 2 X
/-- Identification of `matVec` with `TauCeti.matrixVecMeasurableEquiv 2`. -/
theorem matVec_eq_matrixVecMeasurableEquiv {a b : Type*} (X : Matrix a b ℝ) :
    matVec X = TauCeti.matrixVecMeasurableEquiv 2 X := rfl
/-- Definitional expansion of `matVec`. -/
theorem matVec_def {a b : Type*} (X : Matrix a b ℝ) : matVec X = WithLp.toLp 2 X.vec := by
  rw [matVec_eq_matrixVecMeasurableEquiv, TauCeti.matrixVecMeasurableEquiv_apply]
@[simp] theorem matVec_apply {a b : Type*} (X : Matrix a b ℝ) (j : b) (i : a) :
    matVec X (j, i) = X i j := by rw [matVec_def]; rfl
@[simp] theorem matVec_add {a b : Type*} (X Y : Matrix a b ℝ) :
    matVec (X + Y) = matVec X + matVec Y := by ext ⟨j, i⟩; simp
@[simp] theorem matVec_sub {a b : Type*} (X Y : Matrix a b ℝ) :
    matVec (X - Y) = matVec X - matVec Y := by ext ⟨j, i⟩; simp
@[simp] theorem matVec_smul {a b : Type*} (c : ℝ) (X : Matrix a b ℝ) :
    matVec (c • X) = c • matVec X := by ext ⟨j, i⟩; simp

/-- Column-major vectorization preserves the Euclidean / Frobenius norm: `‖vec(X)‖₂ = ‖X‖_F`. -/
theorem norm_matVec_eq_frobenius {a b : Type*} [Fintype a] [Fintype b] (X : Matrix a b ℝ) :
    ‖matVec X‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, frobenius_norm_sq_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  simp [Real.norm_eq_abs, sq_abs]

/-- Kronecker vectorization identity for right multiplication:
`vec(X B) = (Bᵀ ⊗ₖ I) vec(X)`. -/
theorem matVec_mul_right {a b c : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    (X : Matrix a b ℝ) (B : Matrix b c ℝ) :
    matVec (X * B) = WithLp.toLp 2 ((Bᵀ ⊗ₖ (1 : Matrix a a ℝ)) *ᵥ (matVec X).ofLp) := by
  ext ⟨j, i⟩
  simp only [matVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply]
  congr 1 with k
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro r _ hri; simp [Ne.symm hri]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Vectorized group lasso objective `‖(S ⊗ₖ I) vec(K) - vec(M)‖₂^2 + ∑ ρ, λ_ρ ‖vec(K[ρ])‖₂`. -/
noncomputable def vecGroupLassoObj {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (lam : Fin P → ℝ)
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) : ℝ :=
  ‖WithLp.toLp 2 ((S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (matVec K).ofLp) -
    matVec M‖ ^ 2 + ∑ ρ : Fin P, lam ρ * ‖matVec (sensorColBlock K ρ)‖
/-- Definitional expansion of `vecGroupLassoObj`. -/
theorem vecGroupLassoObj_def {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (lam : Fin P → ℝ)
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) :
    vecGroupLassoObj S M lam K =
      ‖WithLp.toLp 2 ((S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (matVec K).ofLp) -
        matVec M‖ ^ 2 + ∑ ρ : Fin P, lam ρ * ‖matVec (sensorColBlock K ρ)‖ := rfl

/-- For symmetric `S` (`Sᵀ = S`), the matrix group lasso objective equals its vectorized Kronecker
formulation. -/
theorem groupLassoObj_eq_vecGroupLassoObj {n P : ℕ} {sDim : Fin P → ℕ}
    {S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ} (hS : Sᵀ = S)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (lam : Fin P → ℝ)
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) :
    groupLassoObj S M lam K = vecGroupLassoObj S M lam K := by
  have hvec : WithLp.toLp 2 ((S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (matVec K).ofLp) -
      matVec M = matVec (K * S - M) := by
    conv_lhs => rw [← hS]
    rw [← matVec_mul_right, ← matVec_sub]
  simp only [groupLassoObj, vecGroupLassoObj, hvec, norm_matVec_eq_frobenius]

/-! ### 3. Second-order cone conic program equivalence -/

/-- Second-order cone feasibility of `(K, s)`: for every sensor group `ρ`,
`(s_ρ, vec(K[ρ]))` belongs to the Lorentz cone `ProperCone.secondOrderCone`. -/
def ConicGroupLassoFeasible {n P : ℕ} {sDim : Fin P → ℕ}
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (s : Fin P → ℝ) : Prop :=
  ∀ ρ : Fin P,
    WithLp.toLp 2 (s ρ, matVec (sensorColBlock K ρ)) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (sDim ρ) × Fin n))
/-- Definitional expansion of `ConicGroupLassoFeasible`. -/
theorem conicGroupLassoFeasible_def {n P : ℕ} {sDim : Fin P → ℕ}
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (s : Fin P → ℝ) :
    ConicGroupLassoFeasible K s ↔
      ∀ ρ : Fin P,
        WithLp.toLp 2 (s ρ, matVec (sensorColBlock K ρ)) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (sDim ρ) × Fin n)) := Iff.rfl
/-- Equivalence between second-order cone membership and block-norm slack bounds
`∀ ρ, ‖K[ρ]‖_F ≤ s_ρ`. -/
@[simp] theorem conicGroupLassoFeasible_iff {n P : ℕ} {sDim : Fin P → ℕ}
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (s : Fin P → ℝ) :
    ConicGroupLassoFeasible K s ↔ ∀ ρ : Fin P, ‖sensorColBlock K ρ‖ ≤ s ρ := by
  simp [ConicGroupLassoFeasible, ProperCone.mem_secondOrderCone_iff, norm_matVec_eq_frobenius]

/-- Epigraph conic objective `‖(Sᵀ ⊗ₖ I) vec(K) - vec(M)‖₂^2 + ∑ ρ, λ_ρ s_ρ`. -/
noncomputable def conicGroupLassoObj {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (lam : Fin P → ℝ)
    (z : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ × (Fin P → ℝ)) : ℝ :=
  ‖WithLp.toLp 2 ((Sᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (matVec z.1).ofLp) -
    matVec M‖ ^ 2 + ∑ ρ : Fin P, lam ρ * z.2 ρ
/-- Definitional expansion of `conicGroupLassoObj`. -/
theorem conicGroupLassoObj_def {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (lam : Fin P → ℝ)
    (z : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ × (Fin P → ℝ)) :
    conicGroupLassoObj S M lam z =
      ‖WithLp.toLp 2 ((Sᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (matVec z.1).ofLp) -
        matVec M‖ ^ 2 + ∑ ρ : Fin P, lam ρ * z.2 ρ := rfl

private lemma conicGroupLassoObj_eq {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (lam : Fin P → ℝ)
    (z : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ × (Fin P → ℝ)) :
    conicGroupLassoObj S M lam z = ‖z.1 * S - M‖ ^ 2 + ∑ ρ : Fin P, lam ρ * z.2 ρ := by
  simp only [conicGroupLassoObj, ← matVec_mul_right, ← matVec_sub, norm_matVec_eq_frobenius]

/-- The second-order cone feasible set is closed under nonnegative scalar multiplication. -/
theorem conicGroupLassoFeasible_smul {n P : ℕ} {sDim : Fin P → ℕ}
    {K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ} {s : Fin P → ℝ}
    (h : ConicGroupLassoFeasible K s) {a : ℝ} (ha : 0 ≤ a) :
    ConicGroupLassoFeasible (a • K) (a • s) := by
  intro ρ
  have hmem := (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (sDim ρ) × Fin n))).smul_mem'
    ⟨a, ha⟩ (h ρ)
  have heq : WithLp.toLp 2 ((a • s) ρ, matVec (sensorColBlock (a • K) ρ)) =
      (⟨a, ha⟩ : NNReal) • WithLp.toLp 2 (s ρ, matVec (sensorColBlock K ρ)) := by
    apply (WithLp.equiv 2 _).injective; ext <;> simp [smul_eq_mul]
  rw [heq]; exact hmem

/-- The second-order cone feasible set is closed under addition. -/
theorem conicGroupLassoFeasible_add {n P : ℕ} {sDim : Fin P → ℕ}
    {K₁ K₂ : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ} {s₁ s₂ : Fin P → ℝ}
    (h₁ : ConicGroupLassoFeasible K₁ s₁) (h₂ : ConicGroupLassoFeasible K₂ s₂) :
    ConicGroupLassoFeasible (K₁ + K₂) (s₁ + s₂) := by
  intro ρ
  have hmem := (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (sDim ρ) × Fin n))).add_mem'
    (h₁ ρ) (h₂ ρ)
  have heq : WithLp.toLp 2 ((s₁ + s₂) ρ, matVec (sensorColBlock (K₁ + K₂) ρ)) =
      WithLp.toLp 2 (s₁ ρ, matVec (sensorColBlock K₁ ρ)) +
        WithLp.toLp 2 (s₂ ρ, matVec (sensorColBlock K₂ ρ)) := by
    apply (WithLp.equiv 2 _).injective; ext <;> simp
  rw [heq]; exact hmem

/-- **Proposition 1(a)**: The second-order cone feasible set of the group lasso reformulation is
convex. -/
theorem convex_conicGroupLassoFeasible {n P : ℕ} {sDim : Fin P → ℕ} :
    Convex ℝ {z : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ × (Fin P → ℝ) |
      ConicGroupLassoFeasible z.1 z.2} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb _
  change ConicGroupLassoFeasible (a • z₁.1 + b • z₂.1) (a • z₁.2 + b • z₂.2)
  exact conicGroupLassoFeasible_add
    (conicGroupLassoFeasible_smul hz₁ ha) (conicGroupLassoFeasible_smul hz₂ hb)

/-- **Proposition 1(b)**: The quadratic-plus-linear conic objective `conicGroupLassoObj` is
convex on the entire space. -/
theorem convexOn_conicGroupLassoObj {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (lam : Fin P → ℝ) :
    ConvexOn ℝ Set.univ (conicGroupLassoObj S M lam) := by
  have hnorm : ConvexOn ℝ Set.univ
      (fun z : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ × (Fin P → ℝ) ↦ ‖z.1 * S - M‖) := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hlin : (a • z₁ + b • z₂).1 * S - M = a • (z₁.1 * S - M) + b • (z₂.1 * S - M) := by
      calc (a • z₁.1 + b • z₂.1) * S - M
          = (a • (z₁.1 * S) + b • (z₂.1 * S)) - (a + b) • M := by
            rw [hab, one_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
        _ = a • (z₁.1 * S - M) + b • (z₂.1 * S - M) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hlin]
    calc ‖a • (z₁.1 * S - M) + b • (z₂.1 * S - M)‖
        ≤ ‖a • (z₁.1 * S - M)‖ + ‖b • (z₂.1 * S - M)‖ := norm_add_le _ _
      _ = a * ‖z₁.1 * S - M‖ + b * ‖z₂.1 * S - M‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hquad := hnorm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hlinSum : ConvexOn ℝ Set.univ
      (fun z : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ × (Fin P → ℝ) ↦
        ∑ ρ : Fin P, lam ρ * z.2 ρ) := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1 with ρ; ring
  convert hquad.add hlinSum using 1
  ext z; exact conicGroupLassoObj_eq S M lam z

/-- The canonical slack choice `s_ρ = ‖K[ρ]‖_F` is always second-order cone feasible. -/
theorem canonicalSlack_feasible {n P : ℕ} {sDim : Fin P → ℕ}
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) :
    ConicGroupLassoFeasible K (fun ρ ↦ ‖sensorColBlock K ρ‖) :=
  (conicGroupLassoFeasible_iff K _).mpr fun _ ↦ le_rfl

/-- At the canonical slack variables `s_ρ = ‖K[ρ]‖_F`, the conic objective equals
`groupLassoObj`. -/
theorem groupLassoObj_eq_conicGroupLassoObj_canonical {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (lam : Fin P → ℝ)
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) :
    groupLassoObj S M lam K = conicGroupLassoObj S M lam (K, fun ρ ↦ ‖sensorColBlock K ρ‖) := by
  rw [groupLassoObj_def, conicGroupLassoObj_eq]
/-- **Proposition 1(c)**: For nonnegative weights `λ_ρ ≥ 0` and any feasible `(K, s)`, the group
lasso objective is bounded above by the conic objective. -/
theorem groupLassoObj_le_conicGroupLassoObj {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 ≤ lam ρ)
    {K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ} {s : Fin P → ℝ}
    (hfeas : ConicGroupLassoFeasible K s) :
    groupLassoObj S M lam K ≤ conicGroupLassoObj S M lam (K, s) := by
  rw [groupLassoObj_def, conicGroupLassoObj_eq]
  have hs := (conicGroupLassoFeasible_iff K s).mp hfeas
  gcongr with ρ <;> [exact hlam ρ; exact hs ρ]

/-- Any second-order cone minimizer `(K, s)` of `conicGroupLassoObj S M lam` yields a global
minimizer `K` of `groupLassoObj S M lam` whenever `∀ ρ, 0 ≤ lam ρ`. -/
theorem isGroupLassoMinimizer_of_isConicMinimizer {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 ≤ lam ρ)
    {K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ} {s : Fin P → ℝ}
    (hfeas : ConicGroupLassoFeasible K s)
    (hmin : ∀ K' s', ConicGroupLassoFeasible K' s' →
      conicGroupLassoObj S M lam (K, s) ≤ conicGroupLassoObj S M lam (K', s')) :
    ∀ K', groupLassoObj S M lam K ≤ groupLassoObj S M lam K' := fun K' ↦ by
  calc groupLassoObj S M lam K ≤ conicGroupLassoObj S M lam (K, s) :=
        groupLassoObj_le_conicGroupLassoObj S M hlam hfeas
    _ ≤ conicGroupLassoObj S M lam (K', fun ρ ↦ ‖sensorColBlock K' ρ‖) :=
        hmin K' (fun ρ ↦ ‖sensorColBlock K' ρ‖) (canonicalSlack_feasible K')
    _ = groupLassoObj S M lam K' :=
        (groupLassoObj_eq_conicGroupLassoObj_canonical S M lam K').symm

/-- For strictly positive regularization weights `λ_ρ > 0`, any second-order cone minimizer `(K, s)`
saturates every slack constraint: `s_ρ = ‖K[ρ]‖_F` for all `ρ`. -/
theorem conicMinimizer_slack_eq_norm_of_pos {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 < lam ρ)
    {K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ} {s : Fin P → ℝ}
    (hfeas : ConicGroupLassoFeasible K s)
    (hmin : ∀ K' s', ConicGroupLassoFeasible K' s' →
      conicGroupLassoObj S M lam (K, s) ≤ conicGroupLassoObj S M lam (K', s')) :
    ∀ ρ : Fin P, s ρ = ‖sensorColBlock K ρ‖ := by
  have hs : ∀ ρ : Fin P, ‖sensorColBlock K ρ‖ ≤ s ρ :=
    (conicGroupLassoFeasible_iff K s).mp hfeas
  have hle_sum : conicGroupLassoObj S M lam (K, s) ≤
      conicGroupLassoObj S M lam (K, fun ρ ↦ ‖sensorColBlock K ρ‖) :=
    hmin K (fun ρ ↦ ‖sensorColBlock K ρ‖) (canonicalSlack_feasible K)
  have hsum_nonpos : ∑ ρ : Fin P, lam ρ * (s ρ - ‖sensorColBlock K ρ‖) ≤ 0 := by
    rw [conicGroupLassoObj_eq, conicGroupLassoObj_eq] at hle_sum
    have hdiff : ∑ ρ : Fin P, lam ρ * s ρ - ∑ ρ : Fin P, lam ρ * ‖sensorColBlock K ρ‖ ≤ 0 := by
      linarith
    simpa [← Finset.sum_sub_distrib, mul_sub] using hdiff
  have hterm_nonneg : ∀ ρ ∈ (Finset.univ : Finset (Fin P)),
      0 ≤ lam ρ * (s ρ - ‖sensorColBlock K ρ‖) := fun ρ _ ↦
    mul_nonneg (hlam ρ).le (sub_nonneg.mpr (hs ρ))
  have hsum_zero : ∑ ρ : Fin P, lam ρ * (s ρ - ‖sensorColBlock K ρ‖) = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg hterm_nonneg)
  intro ρ
  have hterm_zero : lam ρ * (s ρ - ‖sensorColBlock K ρ‖) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero ρ (Finset.mem_univ ρ)
  rcases mul_eq_zero.mp hterm_zero with hlam0 | hsub0
  · exact ((hlam ρ).ne' hlam0).elim
  · exact sub_eq_zero.mp hsub0

/-- **Proposition 1(d)**: For nonnegative weights `λ_ρ ≥ 0`, `K` minimizes `groupLassoObj` over
all gain matrices if and only if `(K, fun ρ ↦ ‖K[ρ]‖_F)` minimizes `conicGroupLassoObj` over
all second-order cone feasible pairs `(K', s')`. -/
theorem isGroupLassoMinimizer_iff_isConicMinimizer {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 ≤ lam ρ)
    (K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) :
    (∀ K', groupLassoObj S M lam K ≤ groupLassoObj S M lam K') ↔
      (ConicGroupLassoFeasible K (fun ρ ↦ ‖sensorColBlock K ρ‖) ∧
        ∀ K' s', ConicGroupLassoFeasible K' s' →
          conicGroupLassoObj S M lam (K, fun ρ ↦ ‖sensorColBlock K ρ‖) ≤
            conicGroupLassoObj S M lam (K', s')) := by
  refine ⟨fun hmin ↦ ⟨canonicalSlack_feasible K, fun K' s' hfeas ↦ ?_⟩, fun ⟨_, hmin⟩ K' ↦ ?_⟩
  · calc conicGroupLassoObj S M lam (K, fun ρ ↦ ‖sensorColBlock K ρ‖)
        = groupLassoObj S M lam K := (groupLassoObj_eq_conicGroupLassoObj_canonical S M lam K).symm
      _ ≤ groupLassoObj S M lam K' := hmin K'
      _ ≤ conicGroupLassoObj S M lam (K', s') := groupLassoObj_le_conicGroupLassoObj S M hlam hfeas
  · calc groupLassoObj S M lam K
        = conicGroupLassoObj S M lam (K, fun ρ ↦ ‖sensorColBlock K ρ‖) :=
          groupLassoObj_eq_conicGroupLassoObj_canonical S M lam K
      _ ≤ conicGroupLassoObj S M lam (K', fun ρ ↦ ‖sensorColBlock K' ρ‖) :=
          hmin K' (fun ρ ↦ ‖sensorColBlock K' ρ‖) (canonicalSlack_feasible K')
      _ = groupLassoObj S M lam K' :=
          (groupLassoObj_eq_conicGroupLassoObj_canonical S M lam K').symm

/-- **Proposition 1**: Complete equivalence between the group lasso sparse estimation problem
and a convex second-order cone conic program. -/
theorem groupLasso_equiv_conic_program {n P : ℕ} {sDim : Fin P → ℕ}
    (S : Matrix (PlayerBlockIdx sDim) (PlayerBlockIdx sDim) ℝ)
    (M : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 ≤ lam ρ) :
    Convex ℝ {z : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ × (Fin P → ℝ) |
      ConicGroupLassoFeasible z.1 z.2} ∧
    ConvexOn ℝ Set.univ (conicGroupLassoObj S M lam) ∧
    ∀ K : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ,
      ((∀ K', groupLassoObj S M lam K ≤ groupLassoObj S M lam K') ↔
        (ConicGroupLassoFeasible K (fun ρ ↦ ‖sensorColBlock K ρ‖) ∧
          ∀ K' s', ConicGroupLassoFeasible K' s' →
            conicGroupLassoObj S M lam (K, fun ρ ↦ ‖sensorColBlock K ρ‖) ≤
              conicGroupLassoObj S M lam (K', s'))) :=
  ⟨convex_conicGroupLassoFeasible, convexOn_conicGroupLassoObj S M lam,
    isGroupLassoMinimizer_iff_isConicMinimizer S M hlam⟩

/-- Specialization of **Proposition 1** and minimizer existence to an `LQGame N` at stage `t`
for agent `i` under symmetric `SigmaPrior` and positive-definite `S = C Σ^- Cᵀ + V`: `Sᵀ = S`,
`groupLassoObj` equals `vecGroupLassoObj` with `(S ⊗ₖ 1)`, and conic/group-lasso minimizers
exist. -/
theorem lqGame_groupLasso_equiv_conic_program {N P : ℕ} (G : LQGame N)
    (t : Fin (G.horizon + 1)) (i : Fin N) (sDim : Fin P → ℕ)
    (eObs : Fin (G.obsDim i) ≃ PlayerBlockIdx sDim)
    (SigmaPrior : Matrix (PlayerBlockIdx G.stateDim) (PlayerBlockIdx G.stateDim) ℝ)
    (hSigmaSymm : SigmaPrior.IsSymm)
    {lam : Fin P → ℝ} (hlam : ∀ ρ, 0 ≤ lam ρ)
    (hPosDef : ((G.indC t i).submatrix eObs.symm (playerBlockFinEquiv G.stateDim).symm *
      SigmaPrior.submatrix (playerBlockFinEquiv G.stateDim).symm
        (playerBlockFinEquiv G.stateDim).symm *
      ((G.indC t i).submatrix eObs.symm (playerBlockFinEquiv G.stateDim).symm)ᵀ +
      (G.indV t i).submatrix eObs.symm eObs.symm).PosDef) :
    let eState := playerBlockFinEquiv G.stateDim
    let Ci := (G.indC t i).submatrix eObs.symm eState.symm
    let SigmaBar := SigmaPrior.submatrix eState.symm eState.symm
    let Vi := (G.indV t i).submatrix eObs.symm eObs.symm
    let S := Ci * SigmaBar * Ciᵀ + Vi
    let M := SigmaBar * Ciᵀ
    (Sᵀ = S) ∧
    (∀ K, groupLassoObj S M lam K = vecGroupLassoObj S M lam K) ∧
    Convex ℝ {z : Matrix (Fin (jointDim G.stateDim)) (PlayerBlockIdx sDim) ℝ × (Fin P → ℝ) |
      ConicGroupLassoFeasible z.1 z.2} ∧
    ConvexOn ℝ Set.univ (conicGroupLassoObj S M lam) ∧
    (∃ K s, ConicGroupLassoFeasible K s ∧
      (∀ K' s', ConicGroupLassoFeasible K' s' →
        conicGroupLassoObj S M lam (K, s) ≤ conicGroupLassoObj S M lam (K', s')) ∧
      (∀ K', groupLassoObj S M lam K ≤ groupLassoObj S M lam K')) := by
  let eState := playerBlockFinEquiv G.stateDim
  let Ci := (G.indC t i).submatrix eObs.symm eState.symm
  let SigmaBar := SigmaPrior.submatrix eState.symm eState.symm
  let Vi := (G.indV t i).submatrix eObs.symm eObs.symm
  let S := Ci * SigmaBar * Ciᵀ + Vi
  let M := SigmaBar * Ciᵀ
  have hSigmaBar : SigmaBarᵀ = SigmaBar := (hSigmaSymm.submatrix eState.symm).eq
  have hVi : Viᵀ = Vi := ((G.indV_posSemidef t i).isHermitian.isSymm.submatrix eObs.symm).eq
  have hST : Sᵀ = S := by
    simp only [S, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
    rw [hSigmaBar, hVi]
  obtain ⟨KHat, hKHat⟩ := exists_groupLasso_minimizer hPosDef.isUnit M hlam
  have hconic := (isGroupLassoMinimizer_iff_isConicMinimizer S M hlam KHat).mp hKHat
  exact ⟨hST, fun K ↦ groupLassoObj_eq_vecGroupLassoObj hST M lam K,
    convex_conicGroupLassoFeasible, convexOn_conicGroupLassoObj S M lam,
    ⟨KHat, fun ρ ↦ ‖sensorColBlock KHat ρ‖, hconic.1, hconic.2, hKHat⟩⟩

/-! ### 4. Hard-threshold reset rule & control-adaptive regularization -/

/-- Hard-threshold reset rule (eq. (14)) on a single sensor block: resets to `KStar` when
`rTh * ‖KStar‖_F ≤ ‖K‖_F`, and zeroes out the block otherwise. -/
noncomputable def thresholdResetBlock {n m : ℕ} (rTh : ℝ)
    (K KStar : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  if rTh * ‖KStar‖ ≤ ‖K‖ then KStar else 0
/-- Definitional expansion of `thresholdResetBlock`. -/
theorem thresholdResetBlock_def {n m : ℕ} (rTh : ℝ) (K KStar : Matrix (Fin n) (Fin m) ℝ) :
    thresholdResetBlock rTh K KStar = if rTh * ‖KStar‖ ≤ ‖K‖ then KStar else 0 := rfl
/-- When `rTh * ‖KStar‖_F ≤ ‖K‖_F`, `thresholdResetBlock` resets to `KStar`. -/
theorem thresholdResetBlock_of_ge {n m : ℕ} {rTh : ℝ}
    {K KStar : Matrix (Fin n) (Fin m) ℝ} (h : rTh * ‖KStar‖ ≤ ‖K‖) :
    thresholdResetBlock rTh K KStar = KStar := by simp [thresholdResetBlock, h]
/-- When `‖K‖_F < rTh * ‖KStar‖_F`, `thresholdResetBlock` zeroes out the block. -/
theorem thresholdResetBlock_of_lt {n m : ℕ} {rTh : ℝ}
    {K KStar : Matrix (Fin n) (Fin m) ℝ} (h : ‖K‖ < rTh * ‖KStar‖) :
    thresholdResetBlock rTh K KStar = 0 := by simp [thresholdResetBlock, not_le.mpr h]

/-- Blockwise hard-threshold reset across all `P` sensor groups (eq. (14)). -/
noncomputable def thresholdResetGain {n P : ℕ} {sDim : Fin P → ℕ} (rTh : ℝ)
    (K KStar : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) :
    Matrix (Fin n) (PlayerBlockIdx sDim) ℝ :=
  Matrix.of fun r p ↦
    thresholdResetBlock rTh (sensorColBlock K p.1) (sensorColBlock KStar p.1) r p.2
/-- Definitional expansion of `thresholdResetGain`. -/
theorem thresholdResetGain_def {n P : ℕ} {sDim : Fin P → ℕ} (rTh : ℝ)
    (K KStar : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) :
    thresholdResetGain rTh K KStar = Matrix.of fun r p ↦
      thresholdResetBlock rTh (sensorColBlock K p.1) (sensorColBlock KStar p.1) r p.2 := rfl
@[simp] theorem sensorColBlock_thresholdResetGain {n P : ℕ} {sDim : Fin P → ℕ} (rTh : ℝ)
    (K KStar : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ) (ρ : Fin P) :
    sensorColBlock (thresholdResetGain rTh K KStar) ρ =
      thresholdResetBlock rTh (sensorColBlock K ρ) (sensorColBlock KStar ρ) := by ext r c; rfl

/-- If every sensor block exceeds the reset threshold, `thresholdResetGain` recovers `KStar`. -/
theorem thresholdResetGain_eq_self_of_all_ge {n P : ℕ} {sDim : Fin P → ℕ} {rTh : ℝ}
    {K KStar : Matrix (Fin n) (PlayerBlockIdx sDim) ℝ}
    (h : ∀ ρ : Fin P, rTh * ‖sensorColBlock KStar ρ‖ ≤ ‖sensorColBlock K ρ‖) :
    thresholdResetGain rTh K KStar = KStar := by
  ext r ⟨ρ, c⟩
  change thresholdResetBlock rTh (sensorColBlock K ρ) (sensorColBlock KStar ρ) r c = KStar r ⟨ρ, c⟩
  rw [thresholdResetBlock_of_ge (h ρ), sensorColBlock_apply]

/-- Extract agent `j`'s state-feedback sub-block `Γ_t^i[j] ∈ ℝ^{m_i × n_j}` from agent `i`'s
feedback Nash gain `Γ_t^i ∈ ℝ^{m_i × n}`. -/
def gainColBlock {N mᵢ : ℕ} {stateDim : Fin N → ℕ}
    (Γᵢ : Matrix (Fin mᵢ) (PlayerBlockIdx stateDim) ℝ) (j : Fin N) :
    Matrix (Fin mᵢ) (Fin (stateDim j)) ℝ :=
  Matrix.of fun r c ↦ Γᵢ r ⟨j, c⟩
/-- Definitional expansion of `gainColBlock`. -/
theorem gainColBlock_def {N mᵢ : ℕ} {stateDim : Fin N → ℕ}
    (Γᵢ : Matrix (Fin mᵢ) (PlayerBlockIdx stateDim) ℝ) (j : Fin N) :
    gainColBlock Γᵢ j = Matrix.of fun r c ↦ Γᵢ r ⟨j, c⟩ := rfl

/-- Control-adaptive regularization weight (eq. (15)): sets `λ = L₁ / ‖ΓBlock‖_F` when
`‖ΓBlock‖_F ≠ 0` and defaults to `L₂` otherwise. -/
noncomputable def controlAdaptiveLambda {mᵢ nⱼ : ℕ} (L₁ L₂ : ℝ)
    (ΓBlock : Matrix (Fin mᵢ) (Fin nⱼ) ℝ) : ℝ :=
  if ‖ΓBlock‖ ≠ 0 then L₁ / ‖ΓBlock‖ else L₂
/-- Definitional expansion of `controlAdaptiveLambda`. -/
theorem controlAdaptiveLambda_def {mᵢ nⱼ : ℕ} (L₁ L₂ : ℝ) (ΓBlock : Matrix (Fin mᵢ) (Fin nⱼ) ℝ) :
    controlAdaptiveLambda L₁ L₂ ΓBlock = if ‖ΓBlock‖ ≠ 0 then L₁ / ‖ΓBlock‖ else L₂ := rfl
/-- When `‖ΓBlock‖_F ≠ 0`, `controlAdaptiveLambda` evaluates to `L₁ / ‖ΓBlock‖_F`. -/
theorem controlAdaptiveLambda_of_ne_zero {mᵢ nⱼ : ℕ} (L₁ L₂ : ℝ)
    {ΓBlock : Matrix (Fin mᵢ) (Fin nⱼ) ℝ} (h : ‖ΓBlock‖ ≠ 0) :
    controlAdaptiveLambda L₁ L₂ ΓBlock = L₁ / ‖ΓBlock‖ := by simp [controlAdaptiveLambda, h]
/-- When `‖ΓBlock‖_F = 0`, `controlAdaptiveLambda` defaults to `L₂`. -/
theorem controlAdaptiveLambda_of_eq_zero {mᵢ nⱼ : ℕ} (L₁ L₂ : ℝ)
    {ΓBlock : Matrix (Fin mᵢ) (Fin nⱼ) ℝ} (h : ‖ΓBlock‖ = 0) :
    controlAdaptiveLambda L₁ L₂ ΓBlock = L₂ := by simp [controlAdaptiveLambda, h]

/-- Strict positivity of `controlAdaptiveLambda` whenever `0 < L₁` and `0 < L₂`. -/
theorem controlAdaptiveLambda_pos {mᵢ nⱼ : ℕ} {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (ΓBlock : Matrix (Fin mᵢ) (Fin nⱼ) ℝ) : 0 < controlAdaptiveLambda L₁ L₂ ΓBlock := by
  unfold controlAdaptiveLambda
  split_ifs with h
  · exact div_pos h₁ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  · exact h₂

/-- Interagent control-adaptive regularization `λ_{t+1}^{ij}` for game `G` (eq. (15)). -/
noncomputable def adaptiveAgentLambda {N : ℕ} (G : LQGame N) (L₁ L₂ : ℝ)
    (t : Fin G.horizon) (i j : Fin N) : ℝ :=
  controlAdaptiveLambda L₁ L₂ (gainColBlock (G.indGamma t i) j)
/-- Strict positivity of `adaptiveAgentLambda` when `0 < L₁` and `0 < L₂`. -/
theorem adaptiveAgentLambda_pos {N : ℕ} (G : LQGame N) {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (t : Fin G.horizon) (i j : Fin N) : 0 < adaptiveAgentLambda G L₁ L₂ t i j :=
  controlAdaptiveLambda_pos h₁ h₂ _

end Papers.arxiv_2603_17202
