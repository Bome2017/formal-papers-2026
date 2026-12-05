module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanqing Liu, Jianjun Cao, Yuanze Li, Zijian
   Zhou, "Grokking or Glitching? How Low-Precision Drives Slingshot Loss Spikes",
   arXiv:2605.06152 (v5), https://arxiv.org/abs/2605.06152. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06152.CrossEntropyCalculus
public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hessian Spectrum and Vanishing Parameter Hessian Under Cross-Entropy

This module formalizes the spectral analysis of the logit and parameter Hessian under Cross-Entropy
loss with hard one-hot targets (`Pi.single r 1`) from `arXiv:2605.06152v5` under standard Lean
axioms, built directly on canonical Mathlib and PaperLib carriers (`Matrix.PosSemidef`,
`Matrix.rayleighQuotient`, `Matrix.IsHermitian.eigenvalues₀`, and the genuine second-order
Fréchet Hessian `hessianMatrix`):

1. **Canonical maximum eigenvalue `hM.eigenvalues₀ 0` (`maxEig`)**:
   Rayleigh quotient upper bound, unit-eigenvector attainment, trace average lower bound
   $\mathrm{tr}(M) / n \le \lambda_{\max}(M)$, subadditivity, Weyl-type perturbation lower bound,
   and two-sided logit-Hessian bounds
   $\mathrm{tr}(H_z) / K \le \lambda_{\max}(H_z) \le \mathrm{tr}(H_z) = 1 - \|\hat{y}\|_2^2$.
2. **Logit Cross-Entropy Hessian on the probability simplex**:
   Nullspace along constant vectors, trace identity
   $\mathrm{tr}(H_z) = 1 - \|\hat{y}\|_2^2$, variance and pairwise-difference quadratic forms,
   positive semi-definiteness `Matrix.PosSemidef (logitHessian yHat)` and
   `Matrix.PosSemidef (gaussNewtonHessian J yHat)`, and trace upper bound
   $v^\top H_z v \le \mathrm{tr}(H_z) \|v\|_2^2$.
3. **Vanishing Hessian under Cross-Entropy (Theorem A.1, `thm:vanishing_hessian`)**:
   Both the matrix-level statement (`thm_vanishing_hessian`) and the genuine $C^2$ network theorem
   (`thm_vanishing_hessian_of_contDiff`) proving
   $\lambda_{\max}(\nabla_\theta^2 (\mathcal{L} \circ z)(\theta_t)) \to 0$ as
   $\mathrm{softmax}(z(\theta_t)) \to e_r$, together with a concrete $C^2$ non-vacuity witness
   (`witness_vanishing_hessian_linear`).

## Main declarations

- `Papers.arxiv_2605_06152.maxEig`: Canonical maximum eigenvalue `hM.eigenvalues₀ 0` of a real
  Hermitian matrix on `Fin n` (`[NeZero n]`).
- `Papers.arxiv_2605_06152.rayleighQuotient_le_maxEig`,
  `Papers.arxiv_2605_06152.exists_unit_eigenvector_maxEig`,
  `Papers.arxiv_2605_06152.trace_div_le_maxEig`,
  `Papers.arxiv_2605_06152.maxEig_sub_le_maxEig_add`.
- `Papers.arxiv_2605_06152.logitHessian_posSemidef`,
  `Papers.arxiv_2605_06152.gaussNewtonHessian_posSemidef`,
  `Papers.arxiv_2605_06152.trace_logitHessian_eq_one_sub_sum_sq`,
  `Papers.arxiv_2605_06152.maxEig_logitHessian_le_one_sub_sum_sq`,
  `Papers.arxiv_2605_06152.trace_div_le_maxEig_logitHessian`.
- `Papers.arxiv_2605_06152.thm_vanishing_hessian`,
  `Papers.arxiv_2605_06152.thm_vanishing_hessian_of_contDiff`,
  `Papers.arxiv_2605_06152.witness_vanishing_hessian_linear`.

## Source correspondence

- Appendix A.2.1 Theorem A.1 (`\label{thm:vanishing_hessian}`) and Appendix C.4.1–C.4.2
  (Eqs. (56)–(65)): `logitHessian_posSemidef`, `trace_logitHessian_eq_one_sub_sum_sq`,
  `maxEig_logitHessian_le_one_sub_sum_sq`, `thm_vanishing_hessian`,
  `thm_vanishing_hessian_of_contDiff`.
-/

public section

namespace Papers.arxiv_2605_06152

open scoped RealInnerProductSpace Matrix

/-! ### 1. Canonical Maximum Eigenvalue API (`Matrix.IsHermitian.eigenvalues₀`) -/

/-- Canonical maximum eigenvalue `hM.eigenvalues₀ 0` of a real Hermitian (symmetric) matrix
`M : Matrix (Fin n) (Fin n) ℝ` with `n ≠ 0`. -/
noncomputable def maxEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ℝ :=
  hM.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩

theorem maxEig_def {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    maxEig hM = hM.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩ := by rfl

/-- `maxEig` depends only on the matrix, not on the proof of `IsHermitian`. -/
theorem maxEig_congr {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : maxEig hA = maxEig hB := by
  subst h; rfl

/-- Every Rayleigh quotient of a real symmetric matrix at a nonzero vector is at most `maxEig`. -/
theorem rayleighQuotient_le_maxEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {x : Fin n → ℝ} (hx : x ≠ 0) :
    Matrix.rayleighQuotient M x ≤ maxEig hM := by
  have hlast := hM.rayleighQuotient_le_eigenvaluesInc_last hx
  rw [Matrix.IsHermitian.eigenvaluesInc_def] at hlast
  have hrev :
      (⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card (Fin n))).rev =
        ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩ := by
    ext
    simp only [Fin.val_rev, Fintype.card_fin]
    have hn : 1 ≤ n := NeZero.one_le
    omega
  simpa only [maxEig_def, hrev] using hlast

/-- Homogeneous Rayleigh inequality: for any real symmetric matrix `M` and any vector `v`,
`v ⬝ᵥ M *ᵥ v ≤ maxEig hM * (v ⬝ᵥ v)`. -/
theorem dotProduct_mulVec_le_maxEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (v : Fin n → ℝ) :
    v ⬝ᵥ M *ᵥ v ≤ maxEig hM * (v ⬝ᵥ v) := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (Matrix.rayleighQuotient_le_iff hv).mp (rayleighQuotient_le_maxEig hM hv)

/-- Existence of a unit eigenvector `v` attaining `maxEig hM`: `v ⬝ᵥ v = 1` and
`M *ᵥ v = maxEig hM • v`. -/
theorem exists_unit_eigenvector_maxEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    ∃ v : Fin n → ℝ, v ⬝ᵥ v = 1 ∧ M *ᵥ v = maxEig hM • v := by
  let idx : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩
  let i : Fin n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) idx
  refine ⟨(hM.eigenvectorBasis i).ofLp, ?_, ?_⟩
  · have hnorm : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have hsq : (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp =
        ‖hM.eigenvectorBasis i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hsq, hnorm, one_pow]
  · have heig := hM.mulVec_eigenvectorBasis i
    have hval : hM.eigenvalues i = maxEig hM := by
      simp [Matrix.IsHermitian.eigenvalues, i, maxEig_def, idx]
    simpa only [hval, RCLike.ofReal_real_eq_id, id_eq] using heig

/-- For any unit vector `v` (`v ⬝ᵥ v = 1`), `v ⬝ᵥ M *ᵥ v ≤ maxEig hM`. -/
theorem dotProduct_mulVec_le_maxEig_of_unit {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) :
    v ⬝ᵥ M *ᵥ v ≤ maxEig hM := by
  simpa [hv] using dotProduct_mulVec_le_maxEig hM v

/-- If `v ⬝ᵥ M *ᵥ v ≤ C` for all unit vectors `v`, then `maxEig hM ≤ C`. -/
theorem maxEig_le_of_dotProduct_le {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {C : ℝ}
    (hC : ∀ v : Fin n → ℝ, v ⬝ᵥ v = 1 → v ⬝ᵥ M *ᵥ v ≤ C) :
    maxEig hM ≤ C := by
  rcases exists_unit_eigenvector_maxEig hM with ⟨v, hv, hMv⟩
  have hval : v ⬝ᵥ M *ᵥ v = maxEig hM := by
    rw [hMv, dotProduct_smul, hv, smul_eq_mul, mul_one]
  rw [← hval]
  exact hC v hv

/-- If `C ≤ v ⬝ᵥ M *ᵥ v` for all unit vectors `v`, then `C ≤ maxEig hM`. -/
theorem le_maxEig_of_le_dotProduct {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {C : ℝ}
    (hC : ∀ v : Fin n → ℝ, v ⬝ᵥ v = 1 → C ≤ v ⬝ᵥ M *ᵥ v) :
    C ≤ maxEig hM := by
  rcases exists_unit_eigenvector_maxEig hM with ⟨v, hv, _⟩
  exact (hC v hv).trans (dotProduct_mulVec_le_maxEig_of_unit hM hv)

/-- If `|v ⬝ᵥ M *ᵥ v| ≤ C` on the unit sphere, then `|maxEig hM| ≤ C`. -/
theorem abs_maxEig_le_of_abs_dotProduct_le {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {C : ℝ}
    (hC : ∀ v : Fin n → ℝ, v ⬝ᵥ v = 1 → |v ⬝ᵥ M *ᵥ v| ≤ C) :
    |maxEig hM| ≤ C := by
  rw [abs_le]
  exact ⟨le_maxEig_of_le_dotProduct hM fun v hv ↦ (abs_le.mp (hC v hv)).1,
    maxEig_le_of_dotProduct_le hM fun v hv ↦ (abs_le.mp (hC v hv)).2⟩

/-- Every diagonal entry `M k k` is bounded above by `maxEig hM`. -/
theorem diag_le_maxEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (k : Fin n) :
    M k k ≤ maxEig hM := by
  have hunit : (Pi.single k (1 : ℝ) : Fin n → ℝ) ⬝ᵥ (Pi.single k (1 : ℝ) : Fin n → ℝ) = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hdiag : (Pi.single k (1 : ℝ) : Fin n → ℝ) ⬝ᵥ M *ᵥ (Pi.single k (1 : ℝ) : Fin n → ℝ) =
      M k k := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [← hdiag]
  exact dotProduct_mulVec_le_maxEig_of_unit hM hunit

/-- Average-trace lower bound: `M.trace / n ≤ maxEig hM`. -/
theorem trace_div_le_maxEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    Matrix.trace M / (n : ℝ) ≤ maxEig hM := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [div_le_iff₀ hn]
  have hsum : Matrix.trace M ≤ ∑ _k : Fin n, maxEig hM := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_le_sum fun k _ ↦ diag_le_maxEig hM k
  simpa [mul_comm] using hsum

/-- Subadditivity of `maxEig`: `maxEig (hA.add hB) ≤ maxEig hA + maxEig hB`. -/
theorem maxEig_add_le {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    maxEig (hA.add hB) ≤ maxEig hA + maxEig hB := by
  refine maxEig_le_of_dotProduct_le (hA.add hB) fun v hv ↦ ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_le_add (dotProduct_mulVec_le_maxEig_of_unit hA hv)
    (dotProduct_mulVec_le_maxEig_of_unit hB hv)

/-- Perturbation lower bound: if `|v ⬝ᵥ B *ᵥ v| ≤ C` on unit vectors, then
`maxEig hA - C ≤ maxEig (hA.add hB)`. -/
theorem maxEig_sub_le_maxEig_add {n : ℕ} [NeZero n] {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {C : ℝ}
    (hB_le : ∀ v : Fin n → ℝ, v ⬝ᵥ v = 1 → |v ⬝ᵥ B *ᵥ v| ≤ C) :
    maxEig hA - C ≤ maxEig (hA.add hB) := by
  rcases exists_unit_eigenvector_maxEig hA with ⟨v, hv, hAv⟩
  have hval : v ⬝ᵥ A *ᵥ v = maxEig hA := by
    rw [hAv, dotProduct_smul, hv, smul_eq_mul, mul_one]
  have hBv : -C ≤ v ⬝ᵥ B *ᵥ v := (abs_le.mp (hB_le v hv)).1
  have hle := dotProduct_mulVec_le_maxEig_of_unit (hA.add hB) hv
  rw [Matrix.add_mulVec, dotProduct_add, hval] at hle
  linarith

/-- Maximum eigenvalue of the zero matrix is `0`. -/
theorem maxEig_zero {n : ℕ} [NeZero n] :
    maxEig (Matrix.isHermitian_zero : (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian) = 0 := by
  apply le_antisymm
  · exact maxEig_le_of_dotProduct_le _ fun v _ ↦ by simp
  · exact le_maxEig_of_le_dotProduct _ fun v _ ↦ by simp

/-! ### 2. Logit Cross-Entropy Hessian on the Probability Simplex -/

/-- Any constant vector lies in the nullspace of `logitHessian yHat` when `∑ k, yHat k = 1`. -/
theorem logitHessian_mulVec_const {K : ℕ} {yHat : Fin K → ℝ}
    (hy : ∑ k : Fin K, yHat k = 1) (c : ℝ) :
    (logitHessian yHat).mulVec (fun _ ↦ c) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, logitHessian_apply, Pi.zero_apply, sub_mul]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ x : Fin K, (if i = x then yHat i else 0) * c) = yHat i * c := by
    have : ∀ x : Fin K,
        (if i = x then yHat i else 0) * c = if x = i then yHat i * c else 0 := by
      intro x
      by_cases hx : i = x
      · subst hx; simp
      · have hx' : x ≠ i := Ne.symm hx
        simp [hx, hx']
    simp [this]
  have h2 : (∑ x : Fin K, yHat i * yHat x * c) = yHat i * (∑ x : Fin K, yHat x) * c := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [h1, h2, hy, mul_one, sub_self]

theorem trace_logitHessian {K : ℕ} (yHat : Fin K → ℝ) :
    Matrix.trace (logitHessian yHat) = ∑ k : Fin K, (yHat k - yHat k ^ 2) := by
  simp [Matrix.trace, Matrix.diag]

theorem trace_logitHessian_eq_one_sub_sum_sq {K : ℕ} {yHat : Fin K → ℝ}
    (hy : ∑ k : Fin K, yHat k = 1) :
    Matrix.trace (logitHessian yHat) = 1 - ∑ k : Fin K, yHat k ^ 2 := by
  rw [trace_logitHessian, Finset.sum_sub_distrib, hy]

theorem trace_logitHessian_nonneg {K : ℕ} {yHat : Fin K → ℝ}
    (hy_nonneg : ∀ k : Fin K, 0 ≤ yHat k) (hy_sum : ∑ k : Fin K, yHat k = 1) :
    0 ≤ Matrix.trace (logitHessian yHat) := by
  rw [trace_logitHessian]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hle : yHat k ≤ 1 := by
    rw [← hy_sum]
    exact Finset.single_le_sum (fun j _ ↦ hy_nonneg j) (Finset.mem_univ k)
  nlinarith [hy_nonneg k, hle]

theorem trace_logitHessian_eq_sum_offDiag {K : ℕ} {yHat : Fin K → ℝ}
    (hy : ∑ k : Fin K, yHat k = 1) :
    Matrix.trace (logitHessian yHat) =
      ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, yHat i * yHat j := by
  rw [trace_logitHessian]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : ∑ j ∈ Finset.univ.erase i, yHat i * yHat j + yHat i * yHat i =
      ∑ j : Fin K, yHat i * yHat j :=
    Finset.sum_erase_add Finset.univ (fun j ↦ yHat i * yHat j) (Finset.mem_univ i)
  have hfull : ∑ j : Fin K, yHat i * yHat j = yHat i := by
    rw [← Finset.mul_sum, hy, mul_one]
  linarith

/-- Explicit expansion of the logit Hessian quadratic form:
`v ⬝ᵥ logitHessian yHat *ᵥ v = ∑ k, yHat k * v k ^ 2 - (∑ k, yHat k * v k) ^ 2`. -/
theorem dotProduct_logitHessian_eq {K : ℕ} (yHat v : Fin K → ℝ) :
    v ⬝ᵥ (logitHessian yHat *ᵥ v) =
      (∑ k : Fin K, yHat k * v k ^ 2) - (∑ k : Fin K, yHat k * v k) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, logitHessian_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
    ring
  · rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Variance representation of the logit Hessian quadratic form when `∑ k, yHat k = 1`. -/
theorem dotProduct_logitHessian_eq_variance {K : ℕ} {yHat : Fin K → ℝ}
    (hy : ∑ k : Fin K, yHat k = 1) (v : Fin K → ℝ) :
    v ⬝ᵥ (logitHessian yHat *ᵥ v) =
      ∑ k : Fin K, yHat k * (v k - ∑ j : Fin K, yHat j * v j) ^ 2 := by
  rw [dotProduct_logitHessian_eq]
  set μ : ℝ := ∑ j : Fin K, yHat j * v j
  have h1 : (∑ k : Fin K, yHat k * (v k - μ) ^ 2) =
      (∑ k : Fin K, yHat k * v k ^ 2) -
        2 * μ * (∑ k : Fin K, yHat k * v k) +
        μ ^ 2 * (∑ k : Fin K, yHat k) := by
    have hexp : ∀ k : Fin K,
        yHat k * (v k - μ) ^ 2 =
          yHat k * v k ^ 2 - 2 * μ * (yHat k * v k) + μ ^ 2 * yHat k := by
      intro k; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, hy, mul_one]
  change (∑ k : Fin K, yHat k * v k ^ 2) - μ ^ 2 =
    (∑ k : Fin K, yHat k * v k ^ 2) - 2 * μ * μ + μ ^ 2
  ring

/-- Pairwise squared-difference identity for the logit Hessian quadratic form. -/
theorem dotProduct_logitHessian_eq_half_sum_sq_sub {K : ℕ} {yHat : Fin K → ℝ}
    (hy : ∑ k : Fin K, yHat k = 1) (v : Fin K → ℝ) :
    v ⬝ᵥ (logitHessian yHat *ᵥ v) =
      (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j : Fin K, yHat i * yHat j * (v i - v j) ^ 2 := by
  rw [dotProduct_logitHessian_eq]
  have hinner : ∀ i : Fin K,
      (∑ j : Fin K, yHat i * yHat j * (v i - v j) ^ 2) =
        yHat i * v i ^ 2 * (∑ j : Fin K, yHat j) -
          2 * (yHat i * v i) * (∑ j : Fin K, yHat j * v j) +
          yHat i * (∑ j : Fin K, yHat j * v j ^ 2) := by
    intro i
    have hexp : ∀ j : Fin K,
        yHat i * yHat j * (v i - v j) ^ 2 =
          yHat i * v i ^ 2 * yHat j -
            2 * (yHat i * v i) * (yHat j * v j) +
            yHat i * (yHat j * v j ^ 2) := by
      intro j; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [hinner, hy, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hy]
  ring

/-- Canonical positive semi-definiteness `Matrix.PosSemidef (logitHessian yHat)` for any
probability vector `yHat`. -/
theorem logitHessian_posSemidef {K : ℕ} {yHat : Fin K → ℝ}
    (hy_nonneg : ∀ k : Fin K, 0 ≤ yHat k) (hy_sum : ∑ k : Fin K, yHat k = 1) :
    (logitHessian yHat).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨logitHessian_isHermitian yHat, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_logitHessian_eq_variance hy_sum]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hy_nonneg k) (sq_nonneg _)

/-- Canonical positive semi-definiteness `Matrix.PosSemidef (gaussNewtonHessian J yHat)` for any
probability vector `yHat`. -/
theorem gaussNewtonHessian_posSemidef {K d : ℕ} (J : Matrix (Fin K) (Fin d) ℝ)
    {yHat : Fin K → ℝ} (hy_nonneg : ∀ k : Fin K, 0 ≤ yHat k)
    (hy_sum : ∑ k : Fin K, yHat k = 1) :
    (gaussNewtonHessian J yHat).PosSemidef := by
  simpa only [gaussNewtonHessian_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (logitHessian_posSemidef hy_nonneg hy_sum).conjTranspose_mul_mul_same J

private lemma sq_sub_le_two_mul_dotProduct {K : ℕ} (v : Fin K → ℝ) {i j : Fin K} (hij : j ≠ i) :
    (v i - v j) ^ 2 ≤ 2 * (v ⬝ᵥ v) := by
  have hpair : (v i - v j) ^ 2 ≤ 2 * (v i ^ 2 + v j ^ 2) := by
    linarith [sq_nonneg (v i + v j)]
  have hsub : v i ^ 2 + v j ^ 2 ≤ v ⬝ᵥ v := by
    have hmem : i ∉ ({j} : Finset (Fin K)) := by simp [Ne.symm hij]
    have hsum2 : ∑ k ∈ ({i, j} : Finset (Fin K)), v k * v k = v i ^ 2 + v j ^ 2 := by
      rw [Finset.sum_insert hmem, Finset.sum_singleton, sq, sq]
    rw [← hsum2]
    exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_self_nonneg (v k)
  linarith

/-- Quadratic form trace bound:
`v ⬝ᵥ logitHessian yHat *ᵥ v ≤ trace (logitHessian yHat) * (v ⬝ᵥ v)`. -/
theorem dotProduct_logitHessian_le_trace_mul {K : ℕ} {yHat : Fin K → ℝ}
    (hy_nonneg : ∀ k : Fin K, 0 ≤ yHat k) (hy_sum : ∑ k : Fin K, yHat k = 1) (v : Fin K → ℝ) :
    v ⬝ᵥ (logitHessian yHat *ᵥ v) ≤ Matrix.trace (logitHessian yHat) * (v ⬝ᵥ v) := by
  rw [dotProduct_logitHessian_eq_half_sum_sq_sub hy_sum, trace_logitHessian_eq_sum_offDiag hy_sum]
  have herase : ∀ i : Fin K,
      (∑ j : Fin K, yHat i * yHat j * (v i - v j) ^ 2) =
        ∑ j ∈ Finset.univ.erase i, yHat i * yHat j * (v i - v j) ^ 2 := by
    intro i
    rw [← Finset.sum_erase_add Finset.univ
      (fun j ↦ yHat i * yHat j * (v i - v j) ^ 2) (Finset.mem_univ i)]
    simp
  simp_rw [herase]
  have hle : (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, yHat i * yHat j * (v i - v j) ^ 2) ≤
      ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, yHat i * yHat j * (2 * (v ⬝ᵥ v)) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    exact mul_le_mul_of_nonneg_left (sq_sub_le_two_mul_dotProduct v (Finset.mem_erase.mp hj).1)
      (mul_nonneg (hy_nonneg i) (hy_nonneg j))
  have hfactor :
      (1 / 2 : ℝ) * (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        yHat i * yHat j * (2 * (v ⬝ᵥ v))) =
      (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, yHat i * yHat j) * (v ⬝ᵥ v) := by
    simp_rw [← Finset.sum_mul]
    ring
  linarith

theorem maxEig_logitHessian_nonneg {K : ℕ} [NeZero K] {yHat : Fin K → ℝ}
    (hy_nonneg : ∀ k : Fin K, 0 ≤ yHat k) (hy_sum : ∑ k : Fin K, yHat k = 1) :
    0 ≤ maxEig (logitHessian_isHermitian yHat) :=
  le_maxEig_of_le_dotProduct (logitHessian_isHermitian yHat) fun v _ ↦ by
    simpa [star_trivial] using (logitHessian_posSemidef hy_nonneg hy_sum).dotProduct_mulVec_nonneg v

theorem maxEig_logitHessian_le_trace {K : ℕ} [NeZero K] {yHat : Fin K → ℝ}
    (hy_nonneg : ∀ k : Fin K, 0 ≤ yHat k) (hy_sum : ∑ k : Fin K, yHat k = 1) :
    maxEig (logitHessian_isHermitian yHat) ≤ Matrix.trace (logitHessian yHat) := by
  refine maxEig_le_of_dotProduct_le (logitHessian_isHermitian yHat) fun v hv ↦ ?_
  simpa [hv] using dotProduct_logitHessian_le_trace_mul hy_nonneg hy_sum v

theorem maxEig_logitHessian_le_one_sub_sum_sq {K : ℕ} [NeZero K] {yHat : Fin K → ℝ}
    (hy_nonneg : ∀ k : Fin K, 0 ≤ yHat k) (hy_sum : ∑ k : Fin K, yHat k = 1) :
    maxEig (logitHessian_isHermitian yHat) ≤ 1 - ∑ k : Fin K, yHat k ^ 2 := by
  rw [← trace_logitHessian_eq_one_sub_sum_sq hy_sum]
  exact maxEig_logitHessian_le_trace hy_nonneg hy_sum

theorem trace_div_le_maxEig_logitHessian {K : ℕ} [NeZero K] (yHat : Fin K → ℝ) :
    Matrix.trace (logitHessian yHat) / (K : ℝ) ≤ maxEig (logitHessian_isHermitian yHat) :=
  trace_div_le_maxEig (logitHessian_isHermitian yHat)

@[simp, grind =]
theorem logitHessian_oneHot {K : ℕ} (r : Fin K) :
    logitHessian (Pi.single r (1 : ℝ) : Fin K → ℝ) = 0 := by
  ext i j
  rw [logitHessian_apply, Matrix.zero_apply]
  by_cases hi : i = r <;> by_cases hj : j = r
  · subst hi hj; simp
  · subst hi; simp [hj, Ne.symm hj]
  · subst hj; simp [hi]
  · simp [hi, hj]

theorem maxEig_logitHessian_oneHot {K : ℕ} [NeZero K] (r : Fin K) :
    maxEig (logitHessian_isHermitian (Pi.single r (1 : ℝ) : Fin K → ℝ)) = 0 := by
  rw [maxEig_congr (logitHessian_oneHot r) _ Matrix.isHermitian_zero, maxEig_zero]

/-! ### 3. Vanishing Hessian Under Cross-Entropy (Theorem A.1) -/

/-- `crossEntropyLoss y` is $C^2$ on `Fin K → ℝ` for any nonempty class count `K` (`[NeZero K]`). -/
theorem contDiff_crossEntropyLoss {K : ℕ} [NeZero K] (y : Fin K → ℝ) :
    ContDiff ℝ 2 (crossEntropyLoss y) := by
  have heq : crossEntropyLoss y = fun x ↦ Finset.univ.logSumExp x - ∑ k : Fin K, y k * x k := by
    funext x
    exact crossEntropyLoss_def y x
  rw [heq]
  have h1 : ContDiff ℝ 2 (fun x : Fin K → ℝ ↦ Finset.univ.logSumExp x) := by
    have hsum_cd : ContDiff ℝ 2 (fun x : Fin K → ℝ ↦ ∑ k : Fin K, Real.exp (x k)) :=
      ContDiff.sum fun k _ ↦
        Real.contDiff_exp.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).contDiff
    exact hsum_cd.log fun x ↦ (Finset.sum_exp_pos Finset.univ_nonempty x).ne'
  have h2 : ContDiff ℝ 2 (fun x : Fin K → ℝ ↦ ∑ k : Fin K, y k * x k) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).contDiff
  exact h1.sub h2

theorem dotProduct_gaussNewtonHessian_eq {K d : ℕ} (J : Matrix (Fin K) (Fin d) ℝ)
    (yHat : Fin K → ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ (gaussNewtonHessian J yHat *ᵥ u) =
      (J *ᵥ u) ⬝ᵥ (logitHessian yHat *ᵥ (J *ᵥ u)) := by
  simp only [gaussNewtonHessian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem maxEig_gaussNewtonHessian_nonneg {K d : ℕ} [NeZero d]
    (J : Matrix (Fin K) (Fin d) ℝ) {yHat : Fin K → ℝ}
    (hy_nonneg : ∀ k : Fin K, 0 ≤ yHat k) (hy_sum : ∑ k : Fin K, yHat k = 1) :
    0 ≤ maxEig (gaussNewtonHessian_isHermitian J yHat) :=
  le_maxEig_of_le_dotProduct (gaussNewtonHessian_isHermitian J yHat) fun u _ ↦ by
    simpa [star_trivial] using
      (gaussNewtonHessian_posSemidef J hy_nonneg hy_sum).dotProduct_mulVec_nonneg u

theorem maxEig_gaussNewtonHessian_le {K d : ℕ} [NeZero d]
    (J : Matrix (Fin K) (Fin d) ℝ) {yHat : Fin K → ℝ}
    (hy_nonneg : ∀ k : Fin K, 0 ≤ yHat k) (hy_sum : ∑ k : Fin K, yHat k = 1) {M₁ : ℝ}
    (hJ : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → (J *ᵥ u) ⬝ᵥ (J *ᵥ u) ≤ M₁ ^ 2) :
    maxEig (gaussNewtonHessian_isHermitian J yHat) ≤
      M₁ ^ 2 * (1 - ∑ k : Fin K, yHat k ^ 2) := by
  refine maxEig_le_of_dotProduct_le (gaussNewtonHessian_isHermitian J yHat) fun u hu ↦ ?_
  rw [dotProduct_gaussNewtonHessian_eq, ← trace_logitHessian_eq_one_sub_sum_sq hy_sum,
    mul_comm (M₁ ^ 2)]
  exact (dotProduct_logitHessian_le_trace_mul hy_nonneg hy_sum (J *ᵥ u)).trans
    (mul_le_mul_of_nonneg_left (hJ u hu) (trace_logitHessian_nonneg hy_nonneg hy_sum))

theorem abs_dotProduct_residualHessian_le {K d : ℕ} (yHat y : Fin K → ℝ)
    (H2 : Fin K → Matrix (Fin d) (Fin d) ℝ) {M₂ : ℝ} {u : Fin d → ℝ}
    (hu : u ⬝ᵥ u = 1)
    (hH2 : ∀ k : Fin K, ∀ v : Fin d → ℝ, v ⬝ᵥ v = 1 → |v ⬝ᵥ (H2 k *ᵥ v)| ≤ M₂) :
    |u ⬝ᵥ (residualHessian yHat y H2 *ᵥ u)| ≤ M₂ * ∑ k : Fin K, |yHat k - y k| := by
  rw [residualHessian_def, Matrix.sum_mulVec, dotProduct_sum]
  calc
    |∑ k : Fin K, u ⬝ᵥ (((yHat k - y k) • H2 k) *ᵥ u)|
      ≤ ∑ k : Fin K, |u ⬝ᵥ (((yHat k - y k) • H2 k) *ᵥ u)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin K, |yHat k - y k| * |u ⬝ᵥ (H2 k *ᵥ u)| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
    _ ≤ ∑ k : Fin K, |yHat k - y k| * M₂ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hH2 k u hu) (abs_nonneg _)
    _ = M₂ * ∑ k : Fin K, |yHat k - y k| := by rw [← Finset.sum_mul, mul_comm]

theorem abs_maxEig_paramHessian_le {K d : ℕ} [NeZero d]
    (J : Matrix (Fin K) (Fin d) ℝ) {yHat : Fin K → ℝ}
    (hy_nonneg : ∀ k : Fin K, 0 ≤ yHat k) (hy_sum : ∑ k : Fin K, yHat k = 1) (y : Fin K → ℝ)
    {H2 : Fin K → Matrix (Fin d) (Fin d) ℝ} (hH2_sym : ∀ k, (H2 k).IsHermitian)
    {M₁ M₂ : ℝ}
    (hJ : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → (J *ᵥ u) ⬝ᵥ (J *ᵥ u) ≤ M₁ ^ 2)
    (hH2 : ∀ k : Fin K, ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → |u ⬝ᵥ (H2 k *ᵥ u)| ≤ M₂) :
    |maxEig (paramHessian_isHermitian J yHat y hH2_sym)| ≤
      M₁ ^ 2 * (1 - ∑ k : Fin K, yHat k ^ 2) + M₂ * ∑ k : Fin K, |yHat k - y k| := by
  refine abs_maxEig_le_of_abs_dotProduct_le
    (paramHessian_isHermitian J yHat y hH2_sym) fun u hu ↦ ?_
  rw [paramHessian_def, Matrix.add_mulVec, dotProduct_add]
  have hG0 : 0 ≤ u ⬝ᵥ (gaussNewtonHessian J yHat *ᵥ u) := by
    simpa [star_trivial] using
      (gaussNewtonHessian_posSemidef J hy_nonneg hy_sum).dotProduct_mulVec_nonneg u
  have hG_le : u ⬝ᵥ (gaussNewtonHessian J yHat *ᵥ u) ≤
      M₁ ^ 2 * (1 - ∑ k : Fin K, yHat k ^ 2) :=
    (dotProduct_mulVec_le_maxEig_of_unit (gaussNewtonHessian_isHermitian J yHat) hu).trans
      (maxEig_gaussNewtonHessian_le J hy_nonneg hy_sum hJ)
  have hE_le : |u ⬝ᵥ (residualHessian yHat y H2 *ᵥ u)| ≤ M₂ * ∑ k : Fin K, |yHat k - y k| :=
    abs_dotProduct_residualHessian_le yHat y H2 hu hH2
  calc
    |u ⬝ᵥ (gaussNewtonHessian J yHat *ᵥ u) + u ⬝ᵥ (residualHessian yHat y H2 *ᵥ u)|
      ≤ |u ⬝ᵥ (gaussNewtonHessian J yHat *ᵥ u)| + |u ⬝ᵥ (residualHessian yHat y H2 *ᵥ u)| :=
        abs_add_le _ _
    _ ≤ M₁ ^ 2 * (1 - ∑ k : Fin K, yHat k ^ 2) + M₂ * ∑ k : Fin K, |yHat k - y k| := by
        rw [abs_of_nonneg hG0]
        exact add_le_add hG_le hE_le

theorem tendsto_trace_logitHessian {K : ℕ} {yHat : ℕ → Fin K → ℝ} {y : Fin K → ℝ}
    (hlim : Filter.Tendsto yHat Filter.atTop (nhds y)) :
    Filter.Tendsto (fun t ↦ Matrix.trace (logitHessian (yHat t))) Filter.atTop
      (nhds (∑ k : Fin K, (y k - y k ^ 2))) := by
  simp_rw [trace_logitHessian]
  have hcont : Continuous (fun v : Fin K → ℝ ↦ ∑ k : Fin K, (v k - v k ^ 2)) := by fun_prop
  exact (hcont.tendsto y).comp hlim

theorem tendsto_trace_logitHessian_zero {K : ℕ} {yHat : ℕ → Fin K → ℝ} {y : Fin K → ℝ}
    (hy_sum : ∀ t, ∑ k : Fin K, yHat t k = 1)
    (hy_sq : ∑ k : Fin K, y k ^ 2 = 1)
    (hlim : Filter.Tendsto yHat Filter.atTop (nhds y)) :
    Filter.Tendsto (fun t ↦ Matrix.trace (logitHessian (yHat t))) Filter.atTop (nhds 0) := by
  have heq : (fun t ↦ Matrix.trace (logitHessian (yHat t))) =
      fun t ↦ 1 - ∑ k : Fin K, (yHat t k) ^ 2 := by
    ext t
    exact trace_logitHessian_eq_one_sub_sum_sq (hy_sum t)
  rw [heq]
  have h0 : (0 : ℝ) = 1 - ∑ k : Fin K, y k ^ 2 := by linarith
  rw [h0]
  have hcont : Continuous (fun v : Fin K → ℝ ↦ 1 - ∑ k : Fin K, v k ^ 2) := by fun_prop
  exact (hcont.tendsto y).comp hlim

/-- **Vanishing Hessian under Cross-Entropy (`thm:vanishing_hessian`, matrix form)**:
if the probability vectors `yHat t` converge to the one-hot vector `Pi.single r 1` and the first
and second network derivatives are uniformly bounded by `M₁` and `M₂`, then the canonical maximum
eigenvalue `maxEig (paramHessian_isHermitian ...)` converges to `0`. -/
theorem thm_vanishing_hessian {K d : ℕ} [NeZero d] (r : Fin K)
    {J : ℕ → Matrix (Fin K) (Fin d) ℝ}
    {yHat : ℕ → Fin K → ℝ}
    {H2 : ℕ → Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hy_nonneg : ∀ t k, 0 ≤ yHat t k)
    (hy_sum : ∀ t, ∑ k : Fin K, yHat t k = 1)
    (hH2_sym : ∀ t k, (H2 t k).IsHermitian)
    {M₁ M₂ : ℝ}
    (hJ : ∀ t, ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → ((J t) *ᵥ u) ⬝ᵥ ((J t) *ᵥ u) ≤ M₁ ^ 2)
    (hH2 : ∀ t k, ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → |u ⬝ᵥ (H2 t k *ᵥ u)| ≤ M₂)
    (hlim : Filter.Tendsto yHat Filter.atTop (nhds (Pi.single r (1 : ℝ)))) :
    Filter.Tendsto
      (fun t ↦ maxEig (paramHessian_isHermitian (J t) (yHat t) (Pi.single r 1) (hH2_sym t)))
      Filter.atTop (nhds 0) := by
  have hy_sq : ∑ k : Fin K, ((Pi.single r (1 : ℝ) : Fin K → ℝ) k) ^ 2 = 1 := by
    simp [Pi.single_apply]
  have hG : Filter.Tendsto
      (fun t ↦ M₁ ^ 2 * Matrix.trace (logitHessian (yHat t))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_trace_logitHessian_zero hy_sum hy_sq hlim).const_mul (M₁ ^ 2)
  have hE : Filter.Tendsto
      (fun t ↦ M₂ * ∑ k : Fin K, |yHat t k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k|)
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = M₂ * ∑ k : Fin K,
        |(Pi.single r (1 : ℝ) : Fin K → ℝ) k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k| := by simp
    rw [h0]
    have hcont : Continuous
        (fun v : Fin K → ℝ ↦ M₂ * ∑ k : Fin K, |v k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k|) := by
      fun_prop
    exact (hcont.tendsto (Pi.single r 1)).comp hlim
  have hsum : Filter.Tendsto
      (fun t ↦ M₁ ^ 2 * Matrix.trace (logitHessian (yHat t)) +
        M₂ * ∑ k : Fin K, |yHat t k - (Pi.single r (1 : ℝ) : Fin K → ℝ) k|)
      Filter.atTop (nhds 0) := by
    simpa using hG.add hE
  refine squeeze_zero_norm (fun t ↦ ?_) hsum
  rw [Real.norm_eq_abs, trace_logitHessian_eq_one_sub_sum_sq (hy_sum t)]
  exact abs_maxEig_paramHessian_le (J t) (hy_nonneg t) (hy_sum t) (Pi.single r 1) (hH2_sym t)
    (hJ t) (hH2 t)

/-- **Vanishing Hessian under Cross-Entropy (`thm:vanishing_hessian`, $C^2$ network form)**:
for a genuine $C^2$ neural network logit map `z : (Fin d → ℝ) → (Fin K → ℝ)` along parameters
`θ : ℕ → Fin d → ℝ` with uniformly bounded Jacobian and second derivatives, if
`Finset.univ.softmax (z (θ t)) → Pi.single r 1`, then the canonical maximum eigenvalue of the
actual second-order Fréchet parameter Hessian
`hessianMatrix (fun θ' ↦ crossEntropyLoss (Pi.single r 1) (z θ')) (θ t)` converges to `0`. -/
theorem thm_vanishing_hessian_of_contDiff {K d : ℕ} [NeZero K] [NeZero d] (r : Fin K)
    {z : (Fin d → ℝ) → (Fin K → ℝ)} {θ : ℕ → Fin d → ℝ}
    (hz : ∀ t, ContDiffAt ℝ 2 z (θ t))
    {M₁ M₂ : ℝ}
    (hJ : ∀ t, ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 →
      (jacobianMatrix z (θ t) *ᵥ u) ⬝ᵥ (jacobianMatrix z (θ t) *ᵥ u) ≤ M₁ ^ 2)
    (hH2 : ∀ t k, ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 →
      |u ⬝ᵥ (hessianMatrix (fun θ' ↦ z θ' k) (θ t) *ᵥ u)| ≤ M₂)
    (hlim : Filter.Tendsto (fun t ↦ Finset.univ.softmax (z (θ t)))
      Filter.atTop (nhds (Pi.single r (1 : ℝ)))) :
    Filter.Tendsto
      (fun t ↦ maxEig (hessianMatrix_isHermitian_of_contDiffAt
        (f := fun θ' ↦ crossEntropyLoss (Pi.single r 1) (z θ')) (θ := θ t)
        ((contDiff_crossEntropyLoss (Pi.single r 1)).contDiffAt.comp (θ t) (hz t))))
      Filter.atTop (nhds 0) := by
  have hy_nonneg : ∀ t k, 0 ≤ Finset.univ.softmax (z (θ t)) k := fun t k ↦
    Finset.softmax_nonneg Finset.univ (z (θ t)) k
  have hy_sum : ∀ t, ∑ k : Fin K, Finset.univ.softmax (z (θ t)) k = 1 := fun t ↦
    Finset.sum_softmax Finset.univ_nonempty (z (θ t))
  have hH2_sym : ∀ t k, (hessianMatrix (fun θ' ↦ z θ' k) (θ t)).IsHermitian := fun t k ↦
    hessianMatrix_isHermitian_of_contDiffAt
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).contDiff.contDiffAt.comp
        (θ t) (hz t))
  have hmain := thm_vanishing_hessian r hy_nonneg hy_sum hH2_sym hJ hH2 hlim
  refine hmain.congr fun t ↦ ?_
  exact (maxEig_congr
    (hessianMatrix_crossEntropyLoss_comp_eq_paramHessian (hz t) (Pi.single r 1)) _ _).symm

/-- Concrete intended-domain $C^2$ witness for `thm_vanishing_hessian_of_contDiff`:
for `z = id : (Fin 3 → ℝ) → (Fin 3 → ℝ)` along `θ t = (t : ℝ) • Pi.single 0 1`, the softmax
predictions converge to `Pi.single 0 1` while `jacobianMatrix id (θ t) = 1` and
`hessianMatrix (fun θ' ↦ θ' k) (θ t) = 0`, so the actual second-order Fréchet Hessian maximum
eigenvalue converges to `0`. -/
theorem witness_vanishing_hessian_linear :
    let θ : ℕ → Fin 3 → ℝ := fun t ↦ (t : ℝ) • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)
    Filter.Tendsto
      (fun t ↦ maxEig (hessianMatrix_isHermitian_of_contDiffAt
        (f := fun θ' : Fin 3 → ℝ ↦ crossEntropyLoss (Pi.single 0 (1 : ℝ)) θ') (θ := θ t)
        ((contDiff_crossEntropyLoss (Pi.single 0 (1 : ℝ))).contDiffAt.comp (θ t)
          contDiffAt_id)))
      Filter.atTop (nhds 0) := by
  intro θ
  have hJ : ∀ t, ∀ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 →
      (jacobianMatrix (id : (Fin 3 → ℝ) → Fin 3 → ℝ) (θ t) *ᵥ u) ⬝ᵥ
        (jacobianMatrix (id : (Fin 3 → ℝ) → Fin 3 → ℝ) (θ t) *ᵥ u) ≤ (1 : ℝ) ^ 2 := by
    intro t u hu
    have hid : jacobianMatrix (id : (Fin 3 → ℝ) → Fin 3 → ℝ) (θ t) = 1 := by
      ext i j
      rw [jacobianMatrix_def, Matrix.one_apply]
      have hfd : fderiv ℝ (fun θ' : Fin 3 → ℝ ↦ θ' i) (θ t) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.fderiv
      rw [show (fun θ' : Fin 3 → ℝ ↦ id θ' i) = (fun θ' : Fin 3 → ℝ ↦ θ' i) from rfl, hfd]
      simp [Pi.single_apply]
    rw [hid, Matrix.one_mulVec, hu]
    norm_num
  have hH2 : ∀ t (k : Fin 3), ∀ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 →
      |u ⬝ᵥ (hessianMatrix (fun θ' : Fin 3 → ℝ ↦ θ' k) (θ t) *ᵥ u)| ≤ (0 : ℝ) := by
    intro t k u _
    have hzero : hessianMatrix (fun θ' : Fin 3 → ℝ ↦ θ' k) (θ t) = 0 := by
      ext i j
      rw [hessianMatrix_def, Matrix.zero_apply]
      have hfd : ∀ θ' : Fin 3 → ℝ, fderiv ℝ (fun x : Fin 3 → ℝ ↦ x k) θ' =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k := fun θ' ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.fderiv
      simp_rw [hfd]
      simp
    simp [hzero]
  have hlim : Filter.Tendsto (fun t ↦ Finset.univ.softmax (θ t))
      Filter.atTop (nhds (Pi.single 0 (1 : ℝ))) := by
    rw [tendsto_pi_nhds]
    intro k
    have hexp_neg : Filter.Tendsto (fun t : ℕ ↦ Real.exp (-(t : ℝ))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hden : Filter.Tendsto (fun t : ℕ ↦ 1 + 2 * Real.exp (-(t : ℝ))) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hexp_neg.const_mul 2)
    fin_cases k <;> dsimp only
    · have h0 : (fun t : ℕ ↦ Finset.univ.softmax (θ t) 0) =
          fun t : ℕ ↦ 1 / (1 + 2 * Real.exp (-(t : ℝ))) := by
        funext t
        have hne : Real.exp (t : ℝ) ≠ 0 := (Real.exp_pos _).ne'
        simp only [Finset.softmax_apply, Fin.sum_univ_three, θ, Pi.smul_apply, Pi.single_apply,
          Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, Real.exp_zero, Real.exp_neg]
        field_simp [hne]
        ring
      change Filter.Tendsto (fun t : ℕ ↦ Finset.univ.softmax (θ t) 0) Filter.atTop
        (nhds ((Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) 0))
      rw [h0]
      simpa [Pi.single_apply] using hden.inv₀ one_ne_zero
    · have h1 : (fun t : ℕ ↦ Finset.univ.softmax (θ t) 1) =
          fun t : ℕ ↦ Real.exp (-(t : ℝ)) / (1 + 2 * Real.exp (-(t : ℝ))) := by
        funext t
        have hne : Real.exp (t : ℝ) ≠ 0 := (Real.exp_pos _).ne'
        simp only [Finset.softmax_apply, Fin.sum_univ_three, θ, Pi.smul_apply, Pi.single_apply,
          Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, Real.exp_zero, Real.exp_neg]
        field_simp [hne]
        ring
      change Filter.Tendsto (fun t : ℕ ↦ Finset.univ.softmax (θ t) 1) Filter.atTop
        (nhds ((Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) 1))
      rw [h1]
      simpa [Pi.single_apply, Pi.div_def] using Filter.Tendsto.div hexp_neg hden one_ne_zero
    · have h2 : (fun t : ℕ ↦ Finset.univ.softmax (θ t) 2) =
          fun t : ℕ ↦ Real.exp (-(t : ℝ)) / (1 + 2 * Real.exp (-(t : ℝ))) := by
        funext t
        have hne : Real.exp (t : ℝ) ≠ 0 := (Real.exp_pos _).ne'
        simp only [Finset.softmax_apply, Fin.sum_univ_three, θ, Pi.smul_apply, Pi.single_apply,
          Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, Real.exp_zero, Real.exp_neg]
        field_simp [hne]
        ring
      change Filter.Tendsto (fun t : ℕ ↦ Finset.univ.softmax (θ t) 2) Filter.atTop
        (nhds ((Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) 2))
      rw [h2]
      simpa [Pi.single_apply, Pi.div_def] using Filter.Tendsto.div hexp_neg hden one_ne_zero
  exact thm_vanishing_hessian_of_contDiff (0 : Fin 3) (fun _ ↦ contDiffAt_id) hJ hH2 hlim

end Papers.arxiv_2605_06152
