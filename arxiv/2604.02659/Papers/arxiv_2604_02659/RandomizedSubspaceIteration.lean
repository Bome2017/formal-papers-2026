module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhad Pourkamali-Anaraki, "Low-Rank
   Compression of Pretrained Models via Randomized Subspace Iteration", arXiv:2604.02659 (v1),
   https://arxiv.org/abs/2604.02659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# SVD Optimality, Power Iteration Spectral Amplification, and Randomized Subspace Iteration

This module formalizes the matrix approximation preliminaries and the Randomized Subspace
Iteration (RSI) algorithm of `arXiv:2604.02659v1`:

1. **Truncated SVD and Eckart–Young spectral optimality**:
   For $W \in \mathbb{R}^{m \times n}$, the rank-$k$ truncated SVD `W.truncatedSVD k` satisfies
   $\mathrm{rank}(W_k) \le k$, $\|W - W_k\|_2 = s_{k+1}$ (`W.singularValue k`), and
   $s_{k+1} \le \|W - X\|_2$ for every matrix $X$ of rank at most $k$. We also record the
   factorized parameter count $(C + D) k$ and target rank $k = \lceil \alpha \min(C, D) \rceil$.
2. **Power iteration spectral amplification and Gaussian projections**:
   Given an SVD $W = U \mathrm{diag}(s) V^T$ with orthonormal columns $u_i, v_i$,
   $$W \omega = \sum_i (v_i^T \omega) s_i u_i, \qquad
     (W W^T)^{q-1} W \omega = \sum_i (v_i^T \omega) s_i^{2q-1} u_i \quad (q \ge 1),$$
   and when $\omega \sim \mathcal{N}(0, I_n)$ and $\|v_i\|_2 = 1$, the projection
   $Z_i = v_i^T \omega$ has distribution $\mathcal{N}(0, 1)$.
3. **Randomized Subspace Iteration (Algorithm 1)**:
   Formalizes Gram–Schmidt column orthonormalization `qrOrth`, the $q$-step subspace iteration
   recurrence `rsiLoop`, the rank-$k$ approximant `rsiApprox W k q Ω`, its reduction to
   randomized SVD (`rsvdApprox`) at $q = 1$, its rank bound $\mathrm{rank}(\widetilde{W}) \le k$,
   and its explicit $C \times k$ by $k \times D$ factorization.

## Main declarations

* `Papers.arxiv_2604_02659.eckartYoung_spectralNorm_le`,
  `eckartYoung_isMinOn_truncatedSVD`: Eckart–Young spectral optimality of `W.truncatedSVD k`.
* `Papers.arxiv_2604_02659.compressedParamCount`, `targetRank`, `targetRank_pos`,
  `targetRank_le`: low-rank parameter count $(C + D)k$ and target rank
  $\lceil \alpha \min(C, D) \rceil$.
* `Papers.arxiv_2604_02659.mulVec_svd_eq_sum`, `gram_pow_mul_svd`,
  `gram_pow_mulVec_svd_eq_sum`: exact singular-value power amplification identities for
  $W \omega$ and $(W W^T)^{q-1} W \omega$.
* `Papers.arxiv_2604_02659.hasLaw_dotProduct_stdGaussian`: standard normal law
  $\mathcal{N}(0, 1)$ of unit-vector projections of a standard Gaussian random vector.
* `Papers.arxiv_2604_02659.qrOrth`, `qrOrth_isOrthonormalCols`, `rsiStep`, `rsiLoop`,
  `rsiApprox`, `rsvdApprox`, `rsiApprox_one_eq_rsvdApprox`, `rsiApprox_eq_proj_mul`,
  `rank_rsiApprox_le`, `exists_factorization_rsiApprox`: Algorithm 1 (RSI) and its structural
  properties.

## Source correspondence

Formalizes Sections 2 and 3.1 of `arXiv:2604.02659v1`
(`example_doublecolumn.tex`):

* Section 2 (SVD, truncated SVD optimality, parameter counts, lines 181–203) ->
  `eckartYoung_spectralNorm_le`, `eckartYoung_isMinOn_truncatedSVD`, `compressedParamCount`.
* Section 3.1 (Power iteration amplification, lines 237–246) ->
  `mulVec_svd_eq_sum`, `gram_pow_mul_svd`, `gram_pow_mulVec_svd_eq_sum`,
  `hasLaw_dotProduct_stdGaussian`.
* Algorithm 1 (`\label{alg:rsi}`, lines 249–263) ->
  `qrOrth`, `qrOrth_isOrthonormalCols`, `rsiStep`, `rsiLoop`, `rsiApprox`, `rsvdApprox`,
  `rsiApprox_one_eq_rsvdApprox`, `rsiApprox_eq_proj_mul`, `rank_rsiApprox_le`,
  `exists_factorization_rsiApprox`.
* Section 4.2 (Target rank $k = \lceil \alpha \min(C, D) \rceil$, line 576) ->
  `targetRank`, `targetRank_pos`, `targetRank_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_02659

open scoped Matrix NNReal

public section

section EckartYoungAndCompression

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Eckart–Young lower bound (spectral norm).** For every matrix $X \in \mathbb{R}^{m \times n}$
of rank at most $k$, the spectral approximation error $\|W - X\|_2$ is at least $s_{k+1}$
(0-indexed `W.singularValue k`). -/
theorem eckartYoung_spectralNorm_le [DecidableEq n] (W X : Matrix m n ℝ) {k : ℕ}
    (hX : X.rank ≤ k) :
    W.singularValue k ≤ Matrix.spectralNorm (W - X) := by
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap W.toEuclideanLin
  let R : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap X.toEuclideanLin
  have hR : R.rank ≤ k := by
    have hX' := hX
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at hX'
    change Module.rank ℝ (LinearMap.range (R : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m)) ≤ k
    rw [← Module.finrank_eq_rank]
    exact Nat.cast_le.mpr hX'
  have hle := ContinuousLinearMap.singularValue_le_nnnorm_sub T hR
  have hcoe : (T.singularValue k : ℝ) ≤ ‖T - R‖ := NNReal.coe_le_coe.mpr hle
  rw [T.singularValue_eq_linearMap_singularValues k] at hcoe
  rw [Matrix.singularValue_def, Matrix.spectralNorm_def, map_sub]
  exact hcoe

/-- **Eckart–Young optimality of truncated SVD.** `W.truncatedSVD k` minimizes the spectral
error $X \mapsto \|W - X\|_2$ over all matrices $X$ with $\mathrm{rank}(X) \le k$. -/
theorem eckartYoung_isMinOn_truncatedSVD [DecidableEq n] (W : Matrix m n ℝ) (k : ℕ) :
    (W.truncatedSVD k).rank ≤ k ∧
      IsMinOn (fun X : Matrix m n ℝ ↦ Matrix.spectralNorm (W - X))
        {X : Matrix m n ℝ | X.rank ≤ k} (W.truncatedSVD k) := by
  refine ⟨W.rank_truncatedSVD_le k, fun X hX ↦ ?_⟩
  change Matrix.spectralNorm (W - W.truncatedSVD k) ≤ Matrix.spectralNorm (W - X)
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_sub_truncatedSVD,
    ← Matrix.singularValue_def]
  exact eckartYoung_spectralNorm_le W X hX

/-- Parameter count $(C + D) k$ of a rank-$k$ factorization $A B$ with
$A \in \mathbb{R}^{C \times k}$ and $B \in \mathbb{R}^{k \times D}$. -/
@[expose] def compressedParamCount (C D k : ℕ) : ℕ :=
  (C + D) * k

/-- Definitional expansion of `compressedParamCount`. -/
theorem compressedParamCount_def (C D k : ℕ) :
    compressedParamCount C D k = (C + D) * k :=
  rfl

/-- Target rank $k = \lceil \alpha \cdot \min(C, D) \rceil$ for compression factor
$\alpha \in (0, 1)$ and matrix dimensions $C \times D$. -/
@[expose] noncomputable def targetRank (α : ℝ) (C D : ℕ) : ℕ :=
  ⌈α * (min C D : ℝ)⌉₊

/-- Definitional expansion of `targetRank`. -/
theorem targetRank_def (α : ℝ) (C D : ℕ) :
    targetRank α C D = ⌈α * (min C D : ℝ)⌉₊ :=
  rfl

/-- For $\alpha > 0$ and $\min(C, D) > 0$, `targetRank α C D` is strictly positive. -/
theorem targetRank_pos {α : ℝ} {C D : ℕ} (hα : 0 < α) (hdim : 0 < min C D) :
    0 < targetRank α C D := by
  rw [targetRank_def, Nat.ceil_pos, ← Nat.cast_min]
  exact mul_pos hα (Nat.cast_pos.mpr hdim)

/-- For $\alpha \le 1$, `targetRank α C D` does not exceed $\min(C, D)$. -/
theorem targetRank_le {α : ℝ} {C D : ℕ} (hα : α ≤ 1) :
    targetRank α C D ≤ min C D := by
  rw [targetRank_def, Nat.ceil_le, ← Nat.cast_min]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hα

end EckartYoungAndCompression

section PowerIterationAmplification

variable {m n r : Type*} [Fintype n] [Fintype r]

/-- **Singular-value expansion of $W \omega$.** If $W = U \mathrm{diag}(s) V^T$, then
$$W \omega = \sum_{i} (v_i^T \omega) s_i u_i.$$ -/
theorem mulVec_svd_eq_sum [DecidableEq r] {W : Matrix m n ℝ} {U : Matrix m r ℝ}
    {V : Matrix n r ℝ} {s : r → ℝ} (hW : W = U * Matrix.diagonal s * Vᵀ) (ω : n → ℝ) :
    W *ᵥ ω = ∑ i : r, ((V.col i ⬝ᵥ ω) * s i) • U.col i := by
  ext a
  rw [hW]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : (∑ x : r, U a x * (if x = i then s x else 0)) = U a i * s i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hxi
      simp [hxi]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hdiag]
  ring

/-- **Power-iteration Gram matrix identity.** If $W = U \mathrm{diag}(s) V^T$ with
orthonormal columns $U^T U = I$ and $V^T V = I$, then for every $t \in \mathbb{N}$,
$$(W W^T)^t W = U \mathrm{diag}(s^{2t + 1}) V^T.$$ -/
theorem gram_pow_mul_svd [Fintype m] [DecidableEq m] [DecidableEq r]
    {W : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ} {s : r → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hW : W = U * Matrix.diagonal s * Vᵀ) (t : ℕ) :
    (W * Wᵀ) ^ t * W = U * Matrix.diagonal (fun i ↦ s i ^ (2 * t + 1)) * Vᵀ := by
  have hgram : W * Wᵀ = U * Matrix.diagonal (fun i ↦ s i ^ 2) * Uᵀ := by
    calc W * Wᵀ
        = (U * Matrix.diagonal s * Vᵀ) * (U * Matrix.diagonal s * Vᵀ)ᵀ := by rw [hW]
      _ = U * (Matrix.diagonal s * (Vᵀ * V) * Matrix.diagonal s) * Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = U * (Matrix.diagonal s * 1 * Matrix.diagonal s) * Uᵀ := by
          rw [Matrix.isOrthonormalCols_iff.mp hV]
      _ = U * Matrix.diagonal (fun i ↦ s i ^ 2) * Uᵀ := by
          rw [Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 3
          ext i
          ring
  induction t with
  | zero =>
      simp only [pow_zero, Matrix.one_mul, mul_zero, zero_add, pow_one]
      exact hW
  | succ t ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, hgram]
      calc (U * Matrix.diagonal (fun i ↦ s i ^ 2) * Uᵀ) *
            (U * Matrix.diagonal (fun i ↦ s i ^ (2 * t + 1)) * Vᵀ)
          = U * (Matrix.diagonal (fun i ↦ s i ^ 2) * (Uᵀ * U) *
              Matrix.diagonal (fun i ↦ s i ^ (2 * t + 1))) * Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ s i ^ (2 * (t + 1) + 1)) * Vᵀ := by
            rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one,
              Matrix.diagonal_mul_diagonal]
            congr 3
            ext i
            ring

/-- **Power-iteration singular-value amplification.** For every $q \ge 1$ and
$\omega \in \mathbb{R}^n$,
$$(W W^T)^{q-1} W \omega = \sum_{i} (v_i^T \omega) s_i^{2q-1} u_i.$$ -/
theorem gram_pow_mulVec_svd_eq_sum [Fintype m] [DecidableEq m] [DecidableEq r]
    {W : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ} {s : r → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hW : W = U * Matrix.diagonal s * Vᵀ) {q : ℕ} (hq : 1 ≤ q) (ω : n → ℝ) :
    ((W * Wᵀ) ^ (q - 1) * W) *ᵥ ω =
      ∑ i : r, ((V.col i ⬝ᵥ ω) * s i ^ (2 * q - 1)) • U.col i := by
  have hexp : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
  have hmat := gram_pow_mul_svd hU hV hW (q - 1)
  rw [hexp] at hmat
  exact mulVec_svd_eq_sum hmat ω

/-- **Standard normal projection property.** If $\omega \sim \mathcal{N}(0, I_n)$
(`MeasureTheory.Measure.pi (fun _ : n ↦ ProbabilityTheory.gaussianReal 0 1)`) and
$v \in \mathbb{R}^n$ is a unit vector ($\sum_{j \in n} v_j^2 = 1$), then the inner product
$Z(\omega) = v \cdot \omega$ has standard normal law $\mathcal{N}(0, 1)$. -/
theorem hasLaw_dotProduct_stdGaussian {v : n → ℝ} (hv : ∑ j : n, v j ^ 2 = 1) :
    ProbabilityTheory.HasLaw (fun ω : n → ℝ ↦ v ⬝ᵥ ω)
      (ProbabilityTheory.gaussianReal 0 1)
      (MeasureTheory.Measure.pi (fun _ : n ↦ ProbabilityTheory.gaussianReal 0 1)) := by
  let P : MeasureTheory.Measure (n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : n ↦ ProbabilityTheory.gaussianReal 0 1)
  let varOf : n → ℝ≥0 := fun j ↦ NNReal.mk (v j ^ 2) (sq_nonneg _)
  have hindep : ProbabilityTheory.iIndepFun (fun (j : n) (ω : n → ℝ) ↦ ω j) P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have heval : ∀ j : n, ProbabilityTheory.HasLaw (fun ω : n → ℝ ↦ ω j)
      (ProbabilityTheory.gaussianReal 0 1) P := fun j ↦
    { aemeasurable := (measurable_pi_apply j).aemeasurable
      map_eq := (MeasureTheory.measurePreserving_eval
        (fun _ : n ↦ ProbabilityTheory.gaussianReal 0 1) j).map_eq }
  have hterm : ∀ j : n, ProbabilityTheory.HasLaw (fun ω : n → ℝ ↦ v j * ω j)
      (ProbabilityTheory.gaussianReal 0 (varOf j)) P := by
    intro j
    have hmul := ProbabilityTheory.gaussianReal_const_mul (heval j) (v j)
    simpa only [mul_zero, mul_one, varOf] using hmul
  have hindep_scaled :
      ProbabilityTheory.iIndepFun (fun (j : n) (ω : n → ℝ) ↦ v j * ω j) P :=
    hindep.comp (fun j x ↦ v j * x) fun j ↦ measurable_const_mul (v j)
  have hsum_law :
      ∀ s : Finset n,
        ProbabilityTheory.HasLaw (fun ω : n → ℝ ↦ ∑ j ∈ s, v j * ω j)
          (ProbabilityTheory.gaussianReal 0 (∑ j ∈ s, varOf j)) P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        refine { aemeasurable := aemeasurable_const, map_eq := ?_ }
        rw [MeasureTheory.Measure.map_const]
        simp [ProbabilityTheory.gaussianReal_zero_var]
    | @insert a s ha ih =>
        have hmeas : ∀ j : n, AEMeasurable (fun ω : n → ℝ ↦ v j * ω j) P := fun j ↦
          (measurable_const_mul (v j) |>.comp (measurable_pi_apply j)).aemeasurable
        have ha_indep_fn :
            ProbabilityTheory.IndepFun (fun ω : n → ℝ ↦ v a * ω a)
              (fun ω : n → ℝ ↦ ∑ j ∈ s, v j * ω j) P := by
          have h0 := (hindep_scaled.indepFun_finsetSum_of_notMem₀ hmeas ha).symm
          convert h0 using 1
          ext ω
          simp
        have hadd := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
          ha_indep_fn (hterm a) ih
        have heq_fn :
            ((fun ω : n → ℝ ↦ v a * ω a) + fun ω : n → ℝ ↦ ∑ j ∈ s, v j * ω j) =
              fun ω : n → ℝ ↦ ∑ j ∈ insert a s, v j * ω j := by
          ext ω
          simp [Finset.sum_insert ha]
        rw [heq_fn, zero_add] at hadd
        refine { aemeasurable := ?_, map_eq := ?_ }
        · have ha_sum : AEMeasurable (∑ j ∈ insert a s, fun ω : n → ℝ ↦ v j * ω j) P :=
            Finset.aemeasurable_sum _ fun j _ ↦ hmeas j
          convert ha_sum using 1
          ext ω
          simp
        · simpa only [Finset.sum_insert ha, add_comm] using hadd
  have huniv := hsum_law Finset.univ
  have hvar : (∑ j : n, varOf j) = 1 :=
    NNReal.eq (by simp [varOf, hv])
  rw [hvar] at huniv
  simpa only [dotProduct] using huniv

end PowerIterationAmplification

section AlgorithmRSI

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Gram–Schmidt column orthonormalization `qrOrth X` of a matrix `X : Matrix m (Fin k) ℝ`,
corresponding to the QR step $[X, \textunderscore] = \mathrm{qr}(X)$ in Algorithm 1. -/
@[expose] noncomputable def qrOrth {k : ℕ} (X : Matrix m (Fin k) ℝ) : Matrix m (Fin k) ℝ :=
  Matrix.of fun i j ↦
    (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) j).ofLp i

/-- Definitional expansion of `qrOrth`. -/
theorem qrOrth_def {k : ℕ} (X : Matrix m (Fin k) ℝ) :
    qrOrth X = Matrix.of fun i j ↦
      (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) j).ofLp i :=
  rfl

/-- Coordinate evaluation formula for `qrOrth`. -/
@[simp, grind =]
theorem qrOrth_apply {k : ℕ} (X : Matrix m (Fin k) ℝ) (i : m) (j : Fin k) :
    qrOrth X i j =
      (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) j).ofLp i :=
  rfl

/-- When the columns of `X : Matrix m (Fin k) ℝ` are linearly independent, `qrOrth X` has
orthonormal columns (`(qrOrth X).IsOrthonormalCols`). -/
theorem qrOrth_isOrthonormalCols {k : ℕ} {X : Matrix m (Fin k) ℝ}
    (hli : LinearIndependent ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l))) :
    (qrOrth X).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have horth : Orthonormal ℝ
      (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l))) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal hli
  have hinner :
      inner ℝ
        (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) a)
        (InnerProductSpace.gramSchmidtNormed ℝ (fun l : Fin k ↦ WithLp.toLp 2 (X.col l)) b) =
        ((qrOrth X)ᵀ * qrOrth X) a b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.mul_apply, dotProduct, qrOrth_apply, mul_comm]
  rw [← hinner]
  by_cases hab : a = b
  · subst hab
    simp [horth.1 a]
  · simp [horth.2 hab, hab]

/-- One subspace iteration step of Algorithm 1: given `Y : Matrix n (Fin k) ℝ`, forms
$X = \mathrm{qrOrth}(W Y)$ and $Y' = W^T X$. -/
@[expose] noncomputable def rsiStep {k : ℕ} (W : Matrix m n ℝ) (Y : Matrix n (Fin k) ℝ) :
    Matrix m (Fin k) ℝ × Matrix n (Fin k) ℝ :=
  let X := qrOrth (W * Y)
  (X, Wᵀ * X)

/-- Definitional expansion of `rsiStep`. -/
theorem rsiStep_def {k : ℕ} (W : Matrix m n ℝ) (Y : Matrix n (Fin k) ℝ) :
    rsiStep W Y = (qrOrth (W * Y), Wᵀ * qrOrth (W * Y)) :=
  rfl

/-- The $q$-step Randomized Subspace Iteration loop (`Algorithm 1`, lines 253–258):
starts from $Y_0 = \Omega$ and applies `rsiStep W` repeatedly $q$ times. -/
@[expose] noncomputable def rsiLoop {k : ℕ} (W : Matrix m n ℝ) (Ω : Matrix n (Fin k) ℝ) :
    ℕ → Matrix m (Fin k) ℝ × Matrix n (Fin k) ℝ
  | 0 => (0, Ω)
  | t + 1 => rsiStep W (rsiLoop W Ω t).2

/-- Base case `rsiLoop W Ω 0 = (0, Ω)`. -/
@[simp, grind =]
theorem rsiLoop_zero {k : ℕ} (W : Matrix m n ℝ) (Ω : Matrix n (Fin k) ℝ) :
    rsiLoop W Ω 0 = (0, Ω) :=
  rfl

/-- Recursive step `rsiLoop W Ω (t + 1) = rsiStep W (rsiLoop W Ω t).2`. -/
@[simp, grind =]
theorem rsiLoop_succ {k : ℕ} (W : Matrix m n ℝ) (Ω : Matrix n (Fin k) ℝ) (t : ℕ) :
    rsiLoop W Ω (t + 1) = rsiStep W (rsiLoop W Ω t).2 :=
  rfl

/-- Rank-$k$ low-rank approximation $\widetilde{W} = X_q Y_q^T = X_q X_q^T W$ produced by
Algorithm 1 (Randomized Subspace Iteration) with target rank `k`, iteration count `q`, and
random test matrix `Ω`. -/
@[expose] noncomputable def rsiApprox (W : Matrix m n ℝ) (k q : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    Matrix m n ℝ :=
  (rsiLoop W Ω q).1 * (rsiLoop W Ω q).2ᵀ

/-- Definitional expansion of `rsiApprox`. -/
theorem rsiApprox_def (W : Matrix m n ℝ) (k q : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    rsiApprox W k q Ω = (rsiLoop W Ω q).1 * (rsiLoop W Ω q).2ᵀ :=
  rfl

/-- Standard Randomized SVD (RSVD) rank-$k$ approximation, corresponding to Algorithm 1 with
iteration count $q = 1$. -/
@[expose] noncomputable def rsvdApprox (W : Matrix m n ℝ) (k : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    Matrix m n ℝ :=
  rsiApprox W k 1 Ω

/-- Randomized Subspace Iteration with $q = 1$ reduces identically to RSVD. -/
theorem rsiApprox_one_eq_rsvdApprox (W : Matrix m n ℝ) (k : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    rsiApprox W k 1 Ω = rsvdApprox W k Ω :=
  rfl

/-- For every $q \ge 1$, the RSI approximant equals the orthogonal subspace projection
$X_q X_q^T W$ onto the column space of $X_q$. -/
theorem rsiApprox_eq_proj_mul (W : Matrix m n ℝ) (k : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (Ω : Matrix n (Fin k) ℝ) :
    rsiApprox W k q Ω = (rsiLoop W Ω q).1 * (rsiLoop W Ω q).1ᵀ * W := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)
  simp [rsiApprox_def, rsiLoop_succ, rsiStep_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- The matrix returned by Algorithm 1 has rank at most `k`:
$\mathrm{rank}(\widetilde{W}) \le k$. -/
theorem rank_rsiApprox_le (W : Matrix m n ℝ) (k q : ℕ) (Ω : Matrix n (Fin k) ℝ) :
    (rsiApprox W k q Ω).rank ≤ k := by
  rw [rsiApprox_def]
  calc ((rsiLoop W Ω q).1 * (rsiLoop W Ω q).2ᵀ).rank
      ≤ (rsiLoop W Ω q).1.rank := Matrix.rank_mul_le_left _ _
    _ = Module.finrank ℝ (LinearMap.range (rsiLoop W Ω q).1.toEuclideanLin) :=
        Matrix.rank_eq_finrank_range_toEuclideanLin _
    _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) :=
        LinearMap.finrank_range_le _
    _ = k := by simp

/-- Algorithm 1 produces an explicit rank-$k$ factorization $\widetilde{W} = A B$ with
$A \in \mathbb{R}^{m \times k}$ and $B \in \mathbb{R}^{k \times n}$. -/
theorem exists_factorization_rsiApprox (W : Matrix m n ℝ) (k q : ℕ)
    (Ω : Matrix n (Fin k) ℝ) :
    ∃ (A : Matrix m (Fin k) ℝ) (B : Matrix (Fin k) n ℝ), rsiApprox W k q Ω = A * B :=
  ⟨(rsiLoop W Ω q).1, (rsiLoop W Ω q).2ᵀ, rfl⟩

end AlgorithmRSI

end

end Papers.arxiv_2604_02659
