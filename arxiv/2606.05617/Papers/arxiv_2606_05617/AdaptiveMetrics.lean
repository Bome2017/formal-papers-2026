module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alshahrani, "On Parallel and
   Batch-Cutting Strategies for Norm-Minimization-Based Convex Vector Optimization",
   arXiv:2606.05617, https://arxiv.org/abs/2606.05617, DOI:
   https://doi.org/10.1016/j.cam.2026.118013. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05617.HSequenceAndPacking
public import Papers.arxiv_2606_05617.NormMinimization
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Adaptive Inner-Product Metrics, $H(r, A)$ Convergence, and Combined Speedup

This module formalizes iteration-dependent positive-definite inner-product norms
$\|z\|_{M} = \sqrt{\langle z, M z \rangle}$ on `EuclideanSpace ℝ (Fin q)`, spectral Rayleigh
bounds, the adaptive-metric norm-minimization outer-approximation algorithm and its generic
$H(r, A)$-sequence $O(k^{1/(1-q)})$ convergence rate, the regularized empirical cut-normal metric
matrix, and the combined parallel and batch-cutting speedup relation.

## Main declarations

In `namespace ConvexVectorOpt`:

- **Adaptive norm & spectrum**: `adaptiveNorm`, `adaptiveNorm_def`, `adaptiveNorm_nonneg`,
  `adaptiveNorm_zero`, `adaptiveNorm_neg`, `adaptiveNorm_smul`, `adaptiveNorm_sq_eq`,
  `adaptiveNorm_eq_zero_iff`, `adaptiveNorm_pos_of_ne_zero`, `lambdaMin`, `lambdaMin_def`,
  `lambdaMax`, `lambdaMax_def`, `condNumber`, `condNumber_def`, `lambdaMin_pos`,
  `lambdaMin_le_lambdaMax`, `lambdaMax_pos`, `one_le_condNumber`, `condNumber_pos`,
  `lambdaMin_mul_norm_sq_le_inner`, `inner_le_lambdaMax_mul_norm_sq`,
  `norm_toEuclideanLin_sq_le_lambdaMax_mul_inner`, `loewner_le_lambdaMin`,
  `lambdaMax_le_loewner`, `sqrt_lambdaMin_mul_norm_le_adaptiveNorm`,
  `adaptiveNorm_le_sqrt_lambdaMax_mul_norm`, `adaptiveNorm_triangle`, `continuous_adaptiveNorm`,
  `strictConvexOn_adaptiveNorm_sq`.
- **Adaptive outer approximation & $H(r, A)$ rate**: `infAdaptiveDist`, `infAdaptiveDist_def`,
  `adaptiveProj`, `adaptiveProj_mem`, `adaptiveProj_isMinOn`, `adaptiveProj_eq_of_isMinOn`,
  `adaptiveProj_eq_self_of_mem`, `adaptiveProj_ne_of_notMem`,
  `infAdaptiveDist_eq_adaptiveNorm_adaptiveProj`, `convexOn_infAdaptiveDist`,
  `adaptiveCutNormal`, `adaptiveCutNormal_def`, `adaptiveCut`, `adaptiveCut_def`,
  `mem_adaptiveCut_iff`, `subset_adaptiveCut`, `inner_adaptiveCutNormal_sub_adaptiveProj_nonneg`,
  `sInf_inner_adaptiveCutNormal_eq`, `notMem_adaptiveCut`,
  `adaptiveNorm_sq_le_inner_adaptiveCutNormal`, `adaptiveNorm_div_sqrt_lambdaMax_le_dist`,
  `adaptiveVertexScore`, `adaptiveVertexScore_def`, `adaptiveArgMaxVertex`,
  `adaptiveArgMaxVertex_def`, `adaptiveArgMaxVertex_mem_extremePoints`,
  `adaptiveArgMaxVertex_isMaxOn_extremePoints`, `adaptiveArgMaxVertex_isMaxOn`,
  `sqrt_lambdaMin_mul_hausdorffDist_le_adaptiveArgMaxVertex`, `adaptiveNormMinStep`,
  `adaptiveNormMinStep_def`, `adaptiveNormMinSeq`, `adaptiveNormMinSeq_zero`,
  `adaptiveNormMinSeq_succ`, `adaptiveNormMinSeq_isPolytope_and_superset`,
  `adaptiveNormMinSeq_antitone`, `adaptiveNormMinSeq_hausdorffDist_step_ge`,
  `adaptiveNormMinSeq_isHSequence`, `adaptiveNormMinSeq_rate`, `adaptiveNormMinSeq_isBigO`,
  `adaptiveNormMinSeq_tendsto_zero`, `adaptiveNormMinSeq_rate_cvop`,
  `adaptiveNormMinSeq_tendsto_zero_cvop`.
- **Empirical adaptive metric**: `empiricalAdaptiveMatrix`, `empiricalAdaptiveMatrix_def`,
  `empiricalAdaptiveMatrix_apply`, `isHermitian_empiricalAdaptiveMatrix`,
  `inner_empiricalAdaptiveMatrix_eq`, `posDef_empiricalAdaptiveMatrix`,
  `empiricalAdaptiveMatrix_spectral_bounds`, `empiricalAdaptiveNormMinSeq_rate`.
- **Combined speedup & witness**: `iterReductionRatio`, `iterReductionRatio_def`,
  `effectiveSpeedup`, `effectiveSpeedup_def`, `combined_speedup_eq`,
  `combined_speedup_le_of_cost_ge`, `combined_speedup_le_amdahl`,
  `exists_adaptiveMetrics_witness_fin_two`.

## Source correspondence

Source paper: `main.tex` (`arXiv:2606.05617`).

- `\label{rem:adaptive}`: `adaptiveNorm`, `lambdaMin`, `lambdaMax`, `condNumber`,
  `lambdaMin_mul_norm_sq_le_inner`, `inner_le_lambdaMax_mul_norm_sq`,
  `norm_toEuclideanLin_sq_le_lambdaMax_mul_inner`, `loewner_le_lambdaMin`,
  `lambdaMax_le_loewner`, `adaptiveProj`, `adaptiveCutNormal`, `adaptiveCut`,
  `adaptiveArgMaxVertex`, `adaptiveNormMinStep`, `adaptiveNormMinSeq`,
  `adaptiveNormMinSeq_isHSequence`, `adaptiveNormMinSeq_tendsto_zero`, `adaptiveNormMinSeq_rate`,
  `adaptiveNormMinSeq_isBigO`.
- `\label{sec:design}` (line 446, empirical adaptive metric): `empiricalAdaptiveMatrix`,
  `isHermitian_empiricalAdaptiveMatrix`, `inner_empiricalAdaptiveMatrix_eq`,
  `posDef_empiricalAdaptiveMatrix`, `empiricalAdaptiveMatrix_spectral_bounds`,
  `empiricalAdaptiveNormMinSeq_rate`.
- `\label{prop:combined-speedup}`, `\label{eq:effective-speedup}`: `iterReductionRatio`,
  `effectiveSpeedup`, `combined_speedup_eq`, `combined_speedup_le_of_cost_ge`,
  `combined_speedup_le_amdahl`.

-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2606_05617.ConvexVectorOpt

/-! ### 1. Adaptive Inner-Product Norm and Spectral Rayleigh Bounds -/

section AdaptiveNorm

/-- Adaptive quadratic-form norm `√⟨z, M z⟩` induced by `M` on `EuclideanSpace ℝ (Fin q)`. -/
noncomputable def adaptiveNorm {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  Real.sqrt (inner ℝ z (M.toEuclideanLin z))

/-- Definitional equality for `ConvexVectorOpt.adaptiveNorm`. -/
theorem adaptiveNorm_def {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    adaptiveNorm M z = Real.sqrt (inner ℝ z (M.toEuclideanLin z)) := rfl

/-- Nonnegativity of `ConvexVectorOpt.adaptiveNorm`. -/
theorem adaptiveNorm_nonneg {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) : 0 ≤ adaptiveNorm M z :=
  Real.sqrt_nonneg _

/-- Evaluation of `ConvexVectorOpt.adaptiveNorm` at zero. -/
@[simp] theorem adaptiveNorm_zero {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) :
    adaptiveNorm M 0 = 0 := by
  rw [adaptiveNorm_def, map_zero, inner_zero_left, Real.sqrt_zero]

/-- Evenness of `ConvexVectorOpt.adaptiveNorm` under negation. -/
@[simp] theorem adaptiveNorm_neg {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) : adaptiveNorm M (-z) = adaptiveNorm M z := by
  rw [adaptiveNorm_def, adaptiveNorm_def, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Absolute homogeneity of `ConvexVectorOpt.adaptiveNorm`. -/
theorem adaptiveNorm_smul {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin q)) : adaptiveNorm M (c • z) = |c| * adaptiveNorm M z := by
  rw [adaptiveNorm_def, adaptiveNorm_def, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma inner_toEuclideanLin_eq_dotProduct {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (x y : EuclideanSpace ℝ (Fin q)) :
    inner ℝ x (M.toEuclideanLin y) = star x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

private lemma inner_toEuclideanLin_symm {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsHermitian) (x y : EuclideanSpace ℝ (Fin q)) :
    inner ℝ (M.toEuclideanLin x) y = inner ℝ x (M.toEuclideanLin y) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) x y

private lemma inner_toEuclideanLin_self_nonneg {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.PosDef) (z : EuclideanSpace ℝ (Fin q)) : 0 ≤ inner ℝ z (M.toEuclideanLin z) := by
  rw [inner_toEuclideanLin_eq_dotProduct]; exact hM.posSemidef.dotProduct_mulVec_nonneg z.ofLp

private lemma inner_toEuclideanLin_self_pos {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.PosDef) {z : EuclideanSpace ℝ (Fin q)} (hz : z ≠ 0) :
    0 < inner ℝ z (M.toEuclideanLin z) := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  exact hM.dotProduct_mulVec_pos fun h0 ↦ hz ((WithLp.ofLp_eq_zero 2).mp h0)

/-- For positive-definite `M`, `adaptiveNorm M z ^ 2 = inner ℝ z (M.toEuclideanLin z)`. -/
theorem adaptiveNorm_sq_eq {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    (z : EuclideanSpace ℝ (Fin q)) : adaptiveNorm M z ^ 2 = inner ℝ z (M.toEuclideanLin z) :=
  Real.sq_sqrt (inner_toEuclideanLin_self_nonneg hM z)

/-- Point separation of `ConvexVectorOpt.adaptiveNorm` for positive-definite `M`. -/
theorem adaptiveNorm_eq_zero_iff {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    {z : EuclideanSpace ℝ (Fin q)} : adaptiveNorm M z = 0 ↔ z = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hz ↦ hz ▸ adaptiveNorm_zero M⟩
  by_contra hz
  have hsq : adaptiveNorm M z ^ 2 = 0 := by rw [h0, zero_pow two_ne_zero]
  exact (inner_toEuclideanLin_self_pos hM hz).ne' (adaptiveNorm_sq_eq hM z ▸ hsq)

/-- Strict positivity of `ConvexVectorOpt.adaptiveNorm` away from zero for positive-definite `M`. -/
theorem adaptiveNorm_pos_of_ne_zero {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    {z : EuclideanSpace ℝ (Fin q)} (hz : z ≠ 0) : 0 < adaptiveNorm M z :=
  lt_of_le_of_ne (adaptiveNorm_nonneg M z) (Ne.symm ((adaptiveNorm_eq_zero_iff hM).not.mpr hz))

/-- Smallest eigenvalue `λ_min(M)` of a positive-definite `q × q` real matrix (`0 < q`). -/
noncomputable def lambdaMin {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ)
    (hM : M.PosDef) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq))
    (fun i ↦ hM.1.eigenvalues i)

/-- Definitional equality for `ConvexVectorOpt.lambdaMin`. -/
theorem lambdaMin_def {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.PosDef) :
    lambdaMin hq M hM = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq))
      (fun i ↦ hM.1.eigenvalues i) := rfl

/-- Largest eigenvalue `λ_max(M)` of a positive-definite `q × q` real matrix (`0 < q`). -/
noncomputable def lambdaMax {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ)
    (hM : M.PosDef) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq))
    (fun i ↦ hM.1.eigenvalues i)

/-- Definitional equality for `ConvexVectorOpt.lambdaMax`. -/
theorem lambdaMax_def {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.PosDef) :
    lambdaMax hq M hM = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq))
      (fun i ↦ hM.1.eigenvalues i) := rfl

/-- Spectral condition number `κ(M) = λ_max(M) / λ_min(M)` of a positive-definite matrix `M`. -/
noncomputable def condNumber {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ)
    (hM : M.PosDef) : ℝ :=
  lambdaMax hq M hM / lambdaMin hq M hM

/-- Definitional equality for `ConvexVectorOpt.condNumber`. -/
theorem condNumber_def {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.PosDef) :
    condNumber hq M hM = lambdaMax hq M hM / lambdaMin hq M hM := rfl

/-- Strict positivity of `lambdaMin hq M hM` for a positive-definite matrix `M`. -/
theorem lambdaMin_pos {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.PosDef) :
    0 < lambdaMin hq M hM :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ hM.eigenvalues_pos i

/-- Ordering `lambdaMin hq M hM ≤ lambdaMax hq M hM` between extremal eigenvalues. -/
theorem lambdaMin_le_lambdaMax {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ)
    (hM : M.PosDef) : lambdaMin hq M hM ≤ lambdaMax hq M hM :=
  let i₀ : Fin q := ⟨0, hq⟩
  (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (Finset.le_sup' _ (Finset.mem_univ i₀))

/-- Strict positivity of `lambdaMax hq M hM` for a positive-definite matrix `M`. -/
theorem lambdaMax_pos {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.PosDef) :
    0 < lambdaMax hq M hM :=
  (lambdaMin_pos hq M hM).trans_le (lambdaMin_le_lambdaMax hq M hM)

/-- Every positive-definite matrix has spectral condition number at least `1`. -/
theorem one_le_condNumber {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.PosDef) :
    1 ≤ condNumber hq M hM :=
  (one_le_div (lambdaMin_pos hq M hM)).mpr (lambdaMin_le_lambdaMax hq M hM)

/-- Strict positivity of `ConvexVectorOpt.condNumber`. -/
theorem condNumber_pos {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.PosDef) :
    0 < condNumber hq M hM :=
  zero_lt_one.trans_le (one_le_condNumber hq M hM)

private lemma toEuclideanLin_eigenvectorBasis {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsHermitian) (i : Fin q) :
    M.toEuclideanLin (hM.eigenvectorBasis i) = (hM.eigenvalues i) • (hM.eigenvectorBasis i) := by
  ext j; exact congrFun (hM.mulVec_eigenvectorBasis i) j

private lemma repr_toEuclideanLin_apply {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsHermitian) (z : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    hM.eigenvectorBasis.repr (M.toEuclideanLin z) i =
      hM.eigenvalues i * hM.eigenvectorBasis.repr z i := by
  rw [OrthonormalBasis.repr_apply_apply, ← inner_toEuclideanLin_symm hM,
    toEuclideanLin_eigenvectorBasis hM i, inner_smul_left, RCLike.conj_to_real,
    ← OrthonormalBasis.repr_apply_apply]

private lemma inner_toEuclideanLin_eq_sum_eigenvalues {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsHermitian) (z : EuclideanSpace ℝ (Fin q)) :
    inner ℝ z (M.toEuclideanLin z) =
      ∑ i : Fin q, hM.eigenvalues i * (hM.eigenvectorBasis.repr z i) ^ 2 := by
  rw [← hM.eigenvectorBasis.repr.inner_map_map z (M.toEuclideanLin z), PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.inner_apply, repr_toEuclideanLin_apply hM z i]; ring

private lemma norm_sq_eq_sum_repr {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsHermitian) (z : EuclideanSpace ℝ (Fin q)) :
    ‖z‖ ^ 2 = ∑ i : Fin q, (hM.eigenvectorBasis.repr z i) ^ 2 := by
  rw [← hM.eigenvectorBasis.repr.norm_map z, EuclideanSpace.real_norm_sq_eq]

private lemma norm_toEuclideanLin_sq_eq_sum_eigenvalues {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsHermitian) (z : EuclideanSpace ℝ (Fin q)) :
    ‖M.toEuclideanLin z‖ ^ 2 =
      ∑ i : Fin q, (hM.eigenvalues i) ^ 2 * (hM.eigenvectorBasis.repr z i) ^ 2 := by
  rw [← hM.eigenvectorBasis.repr.norm_map (M.toEuclideanLin z), EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [repr_toEuclideanLin_apply hM z i, mul_pow]

/-- Lower Rayleigh bound: `lambdaMin hq M hM * ‖z‖ ^ 2 ≤ inner ℝ z (M.toEuclideanLin z)`. -/
theorem lambdaMin_mul_norm_sq_le_inner {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ)
    (hM : M.PosDef) (z : EuclideanSpace ℝ (Fin q)) :
    lambdaMin hq M hM * ‖z‖ ^ 2 ≤ inner ℝ z (M.toEuclideanLin z) := by
  rw [norm_sq_eq_sum_repr hM.1 z, inner_toEuclideanLin_eq_sum_eigenvalues hM.1 z, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

/-- Upper Rayleigh bound: `inner ℝ z (M.toEuclideanLin z) ≤ lambdaMax hq M hM * ‖z‖ ^ 2`. -/
theorem inner_le_lambdaMax_mul_norm_sq {q : ℕ} (hq : 0 < q) (M : Matrix (Fin q) (Fin q) ℝ)
    (hM : M.PosDef) (z : EuclideanSpace ℝ (Fin q)) :
    inner ℝ z (M.toEuclideanLin z) ≤ lambdaMax hq M hM * ‖z‖ ^ 2 := by
  rw [norm_sq_eq_sum_repr hM.1 z, inner_toEuclideanLin_eq_sum_eigenvalues hM.1 z, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (sq_nonneg _)

/-- Operator-quadratic spectral bound:
`‖M.toEuclideanLin z‖ ^ 2 ≤ lambdaMax hq M hM * inner ℝ z (M.toEuclideanLin z)`. -/
theorem norm_toEuclideanLin_sq_le_lambdaMax_mul_inner {q : ℕ} (hq : 0 < q)
    (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.PosDef) (z : EuclideanSpace ℝ (Fin q)) :
    ‖M.toEuclideanLin z‖ ^ 2 ≤ lambdaMax hq M hM * inner ℝ z (M.toEuclideanLin z) := by
  rw [norm_toEuclideanLin_sq_eq_sum_eigenvalues hM.1 z,
    inner_toEuclideanLin_eq_sum_eigenvalues hM.1 z, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_assoc, sq (hM.1.eigenvalues i)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (hM.eigenvalues_pos i).le)
    (sq_nonneg _)

/-- Lower Loewner comparison: if `m * ‖z‖ ^ 2 ≤ ⟨z, M z⟩` for all `z`, then
`m ≤ lambdaMin hq M hM`. -/
theorem loewner_le_lambdaMin {q : ℕ} (hq : 0 < q) {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    {m : ℝ} (hlo : ∀ z : EuclideanSpace ℝ (Fin q), m * ‖z‖ ^ 2 ≤ inner ℝ z (M.toEuclideanLin z)) :
    m ≤ lambdaMin hq M hM := by
  rw [lambdaMin_def, Finset.le_inf'_iff]; intro i _
  have hbi := hlo (hM.1.eigenvectorBasis i)
  rwa [toEuclideanLin_eigenvectorBasis hM.1 i, inner_smul_right, real_inner_self_eq_norm_sq,
    hM.1.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, mul_one] at hbi

/-- Upper Loewner comparison: if `⟨z, M z⟩ ≤ M_hi * ‖z‖ ^ 2` for all `z`, then
`lambdaMax hq M hM ≤ M_hi`. -/
theorem lambdaMax_le_loewner {q : ℕ} (hq : 0 < q) {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    {M_hi : ℝ}
    (hhi : ∀ z : EuclideanSpace ℝ (Fin q), inner ℝ z (M.toEuclideanLin z) ≤ M_hi * ‖z‖ ^ 2) :
    lambdaMax hq M hM ≤ M_hi := by
  rw [lambdaMax_def, Finset.sup'_le_iff]; intro i _
  have hbi := hhi (hM.1.eigenvectorBasis i)
  rwa [toEuclideanLin_eigenvectorBasis hM.1 i, inner_smul_right, real_inner_self_eq_norm_sq,
    hM.1.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, mul_one] at hbi

/-- Norm equivalence lower bound: `√(lambdaMin hq M hM) * ‖z‖ ≤ adaptiveNorm M z`. -/
theorem sqrt_lambdaMin_mul_norm_le_adaptiveNorm {q : ℕ} (hq : 0 < q)
    (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.PosDef) (z : EuclideanSpace ℝ (Fin q)) :
    Real.sqrt (lambdaMin hq M hM) * ‖z‖ ≤ adaptiveNorm M z := by
  have h := Real.sqrt_le_sqrt (lambdaMin_mul_norm_sq_le_inner hq M hM z)
  rwa [Real.sqrt_mul (lambdaMin_pos hq M hM).le, Real.sqrt_sq (norm_nonneg z), ← adaptiveNorm_def]
    at h

/-- Norm equivalence upper bound: `adaptiveNorm M z ≤ √(lambdaMax hq M hM) * ‖z‖`. -/
theorem adaptiveNorm_le_sqrt_lambdaMax_mul_norm {q : ℕ} (hq : 0 < q)
    (M : Matrix (Fin q) (Fin q) ℝ) (hM : M.PosDef) (z : EuclideanSpace ℝ (Fin q)) :
    adaptiveNorm M z ≤ Real.sqrt (lambdaMax hq M hM) * ‖z‖ := by
  have h := Real.sqrt_le_sqrt (inner_le_lambdaMax_mul_norm_sq hq M hM z)
  rwa [Real.sqrt_mul (lambdaMax_pos hq M hM).le, Real.sqrt_sq (norm_nonneg z), ← adaptiveNorm_def]
    at h

private noncomputable def spectralSqrtVec {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    (z : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i ↦ Real.sqrt (hM.1.eigenvalues i) * hM.1.eigenvectorBasis.repr z i

private lemma norm_spectralSqrtVec {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    (z : EuclideanSpace ℝ (Fin q)) : ‖spectralSqrtVec hM z‖ = adaptiveNorm M z := by
  have hsq : ‖spectralSqrtVec hM z‖ ^ 2 = inner ℝ z (M.toEuclideanLin z) := by
    rw [EuclideanSpace.real_norm_sq_eq, inner_toEuclideanLin_eq_sum_eigenvalues hM.1 z]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [spectralSqrtVec]; rw [mul_pow, Real.sq_sqrt (hM.eigenvalues_pos i).le]
  rw [adaptiveNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality for `ConvexVectorOpt.adaptiveNorm` when `M` is positive definite. -/
theorem adaptiveNorm_triangle {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    (x y : EuclideanSpace ℝ (Fin q)) :
    adaptiveNorm M (x + y) ≤ adaptiveNorm M x + adaptiveNorm M y := by
  rw [← norm_spectralSqrtVec hM (x + y), ← norm_spectralSqrtVec hM x, ← norm_spectralSqrtVec hM y]
  have hadd : spectralSqrtVec hM (x + y) = spectralSqrtVec hM x + spectralSqrtVec hM y := by
    ext i; simp only [spectralSqrtVec, PiLp.add_apply, map_add, mul_add]
  exact hadd ▸ norm_add_le _ _

/-- Global continuity of `ConvexVectorOpt.adaptiveNorm M` on `EuclideanSpace ℝ (Fin q)`. -/
theorem continuous_adaptiveNorm {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) :
    Continuous (adaptiveNorm M) := by
  unfold adaptiveNorm
  exact Real.continuous_sqrt.comp
    (continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional)

private lemma inner_toEuclideanLin_combo_eq {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.IsHermitian) {x y : EuclideanSpace ℝ (Fin q)} {a b : ℝ} (hab : a + b = 1) :
    inner ℝ (a • x + b • y) (M.toEuclideanLin (a • x + b • y)) =
      a * inner ℝ x (M.toEuclideanLin x) + b * inner ℝ y (M.toEuclideanLin y) -
        a * b * inner ℝ (x - y) (M.toEuclideanLin (x - y)) := by
  have hsymm : inner ℝ y (M.toEuclideanLin x) = inner ℝ x (M.toEuclideanLin y) := by
    rw [real_inner_comm (M.toEuclideanLin x) y, inner_toEuclideanLin_symm hM]
  have h1 : inner ℝ (a • x + b • y) (M.toEuclideanLin (a • x + b • y)) =
      a ^ 2 * inner ℝ x (M.toEuclideanLin x) + 2 * a * b * inner ℝ x (M.toEuclideanLin y) +
        b ^ 2 * inner ℝ y (M.toEuclideanLin y) := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hsymm]; ring
  have h2 : inner ℝ (x - y) (M.toEuclideanLin (x - y)) =
      inner ℝ x (M.toEuclideanLin x) - 2 * inner ℝ x (M.toEuclideanLin y) +
        inner ℝ y (M.toEuclideanLin y) := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hsymm]; ring
  rw [h1, h2, eq_sub_of_add_eq' hab]; ring

/-- Global strict convexity of `z ↦ adaptiveNorm M z ^ 2` when `M` is positive definite. -/
theorem strictConvexOn_adaptiveNorm_sq {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef) :
    StrictConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin q) ↦ adaptiveNorm M z ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [adaptiveNorm_sq_eq hM, smul_eq_mul]
  rw [inner_toEuclideanLin_combo_eq hM.1 hab]
  linarith [mul_pos (mul_pos ha hb) (inner_toEuclideanLin_self_pos hM (sub_ne_zero.mpr hxy))]

end AdaptiveNorm

/-! ### 2. Adaptive-Metric Outer Approximation and $H(r, A)$ Convergence -/

section AdaptiveOuterApprox

/-- Infimal adaptive distance `inf_{a ∈ A} adaptiveNorm M (a - x)` from `x` to `A`. -/
noncomputable def infAdaptiveDist {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (A : Set (EuclideanSpace ℝ (Fin q))) : ℝ :=
  sInf ((fun a ↦ adaptiveNorm M (a - x)) '' A)

/-- Definitional equality for `ConvexVectorOpt.infAdaptiveDist`. -/
theorem infAdaptiveDist_def {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (A : Set (EuclideanSpace ℝ (Fin q))) :
    infAdaptiveDist M x A = sInf ((fun a ↦ adaptiveNorm M (a - x)) '' A) := rfl

private lemma bddBelow_adaptiveDist_image {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (A : Set (EuclideanSpace ℝ (Fin q))) :
    BddBelow ((fun a ↦ adaptiveNorm M (a - x)) '' A) :=
  ⟨0, by rintro _ ⟨a, _, rfl⟩; exact adaptiveNorm_nonneg M (a - x)⟩

/-- Closest-point projection onto `A` in `adaptiveNorm M`, minimizing `y ↦ adaptiveNorm M (y - v)`
over `A`. -/
noncomputable def adaptiveProj {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin q))) (v : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) :=
  Classical.epsilon (fun y ↦ y ∈ A ∧ IsMinOn (fun a ↦ adaptiveNorm M (a - v)) A y)

private lemma adaptiveProj_spec {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (v : EuclideanSpace ℝ (Fin q)) :
    adaptiveProj M A v ∈ A ∧ IsMinOn (fun a ↦ adaptiveNorm M (a - v)) A (adaptiveProj M A v) :=
  Classical.epsilon_spec (hA.exists_isMinOn hAne
    ((continuous_adaptiveNorm M).comp (continuous_id.sub continuous_const)).continuousOn)

/-- `ConvexVectorOpt.adaptiveProj M A v` belongs to `A` whenever `A` is nonempty and compact. -/
theorem adaptiveProj_mem {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (v : EuclideanSpace ℝ (Fin q)) : adaptiveProj M A v ∈ A :=
  (adaptiveProj_spec M hA hAne v).1

/-- `ConvexVectorOpt.adaptiveProj M A v` minimizes `a ↦ adaptiveNorm M (a - v)` on `A` whenever
`A` is nonempty and compact. -/
theorem adaptiveProj_isMinOn {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (v : EuclideanSpace ℝ (Fin q)) :
    IsMinOn (fun a ↦ adaptiveNorm M (a - v)) A (adaptiveProj M A v) :=
  (adaptiveProj_spec M hA hAne v).2

/-- Uniqueness characterization of `ConvexVectorOpt.adaptiveProj M A v` on a convex set `A` when
`M` is positive definite. -/
theorem adaptiveProj_eq_of_isMinOn {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hAconv : Convex ℝ A)
    {v y : EuclideanSpace ℝ (Fin q)} (hy : y ∈ A)
    (hmin : IsMinOn (fun a ↦ adaptiveNorm M (a - v)) A y) : adaptiveProj M A v = y := by
  have hspec := Classical.epsilon_spec
    (p := fun z ↦ z ∈ A ∧ IsMinOn (fun a ↦ adaptiveNorm M (a - v)) A z) ⟨y, hy, hmin⟩
  let f : EuclideanSpace ℝ (Fin q) → ℝ := fun a ↦ adaptiveNorm M (a - v) ^ 2
  have hf_sc : StrictConvexOn ℝ A f := ⟨hAconv, fun x _ z _ hxz a b ha hb hab ↦ by
    have hcomb : a • (x - v) + b • (z - v) = (a • x + b • z) - v := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    simpa only [f, hcomb] using (strictConvexOn_adaptiveNorm_sq hM).2 (Set.mem_univ (x - v))
      (Set.mem_univ (z - v)) (fun h ↦ hxz (sub_left_inj.mp h)) ha hb hab⟩
  exact hf_sc.eq_of_isMinOn
    (fun a ha ↦ pow_le_pow_left₀ (adaptiveNorm_nonneg M _) (hspec.2 ha) 2)
    (fun a ha ↦ pow_le_pow_left₀ (adaptiveNorm_nonneg M _) (hmin ha) 2) hspec.1 hy

/-- For `v ∈ A`, `ConvexVectorOpt.adaptiveProj M A v = v` when `M` is positive definite and `A` is
compact. -/
theorem adaptiveProj_eq_self_of_mem {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) {v : EuclideanSpace ℝ (Fin q)}
    (hv : v ∈ A) : adaptiveProj M A v = v :=
  sub_eq_zero.mp ((adaptiveNorm_eq_zero_iff hM).mp
    (le_antisymm ((adaptiveProj_isMinOn M hA ⟨v, hv⟩ v hv).trans_eq (by simp))
      (adaptiveNorm_nonneg M _)))

/-- For `v ∉ A`, `ConvexVectorOpt.adaptiveProj M A v ≠ v` whenever `A` is nonempty and compact. -/
theorem adaptiveProj_ne_of_notMem {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ∉ A) : adaptiveProj M A v ≠ v :=
  fun h ↦ hv (h ▸ adaptiveProj_mem M hA hAne v)

/-- Attainment of `ConvexVectorOpt.infAdaptiveDist M v A` at `adaptiveProj M A v`. -/
theorem infAdaptiveDist_eq_adaptiveNorm_adaptiveProj {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (v : EuclideanSpace ℝ (Fin q)) :
    infAdaptiveDist M v A = adaptiveNorm M (adaptiveProj M A v - v) := by
  rw [infAdaptiveDist_def]
  refine le_antisymm
    (csInf_le (bddBelow_adaptiveDist_image M v A) ⟨_, adaptiveProj_mem M hA hAne v, rfl⟩)
    (le_csInf (hAne.image _) ?_)
  rintro _ ⟨a, ha, rfl⟩
  exact adaptiveProj_isMinOn M hA hAne v ha

/-- Global convexity of `v ↦ infAdaptiveDist M v A` for positive-definite `M` and nonempty compact
convex `A`. -/
theorem convexOn_infAdaptiveDist {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) : ConvexOn ℝ Set.univ (fun v ↦ infAdaptiveDist M v A) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  let y₁ := adaptiveProj M A v₁; let y₂ := adaptiveProj M A v₂
  have hy_mem : c₁ • y₁ + c₂ • y₂ ∈ A :=
    hAconv (adaptiveProj_mem M hA hAne v₁) (adaptiveProj_mem M hA hAne v₂) hc₁ hc₂ hsum
  calc infAdaptiveDist M (c₁ • v₁ + c₂ • v₂) A
      ≤ adaptiveNorm M ((c₁ • y₁ + c₂ • y₂) - (c₁ • v₁ + c₂ • v₂)) :=
        csInf_le (bddBelow_adaptiveDist_image M _ A) ⟨_, hy_mem, rfl⟩
    _ = adaptiveNorm M (c₁ • (y₁ - v₁) + c₂ • (y₂ - v₂)) := by
        congr 1; rw [smul_sub, smul_sub]; abel
    _ ≤ adaptiveNorm M (c₁ • (y₁ - v₁)) + adaptiveNorm M (c₂ • (y₂ - v₂)) :=
        adaptiveNorm_triangle hM _ _
    _ = c₁ * infAdaptiveDist M v₁ A + c₂ * infAdaptiveDist M v₂ A := by
        rw [adaptiveNorm_smul, adaptiveNorm_smul, abs_of_nonneg hc₁, abs_of_nonneg hc₂,
          ← infAdaptiveDist_eq_adaptiveNorm_adaptiveProj M hA hAne v₁,
          ← infAdaptiveDist_eq_adaptiveNorm_adaptiveProj M hA hAne v₂]

/-- Adaptive cut normal `M (adaptiveProj M A v - v)` associated with the adaptive closest-point
subproblem at `v`. -/
noncomputable def adaptiveCutNormal {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin q))) (v : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) :=
  M.toEuclideanLin (adaptiveProj M A v - v)

/-- Definitional equality for `ConvexVectorOpt.adaptiveCutNormal`. -/
theorem adaptiveCutNormal_def {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin q))) (v : EuclideanSpace ℝ (Fin q)) :
    adaptiveCutNormal M A v = M.toEuclideanLin (adaptiveProj M A v - v) := rfl

/-- Inward supporting halfspace cut generated by the adaptive subproblem at `v`. -/
noncomputable def adaptiveCut {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin q))) (v : EuclideanSpace ℝ (Fin q)) :
    Set (EuclideanSpace ℝ (Fin q)) :=
  inwardHalfspace (adaptiveCutNormal M A v) A

/-- Definitional equality for `ConvexVectorOpt.adaptiveCut`. -/
theorem adaptiveCut_def {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin q))) (v : EuclideanSpace ℝ (Fin q)) :
    adaptiveCut M A v = inwardHalfspace (adaptiveCutNormal M A v) A := rfl

/-- Membership characterization for `ConvexVectorOpt.adaptiveCut`. -/
@[simp, grind =] theorem mem_adaptiveCut_iff {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    {A : Set (EuclideanSpace ℝ (Fin q))} {v y : EuclideanSpace ℝ (Fin q)} :
    y ∈ adaptiveCut M A v ↔
      sInf ((inner ℝ (adaptiveCutNormal M A v) ·) '' A) ≤ inner ℝ (adaptiveCutNormal M A v) y := by
  rw [adaptiveCut_def, mem_inwardHalfspace_iff]

/-- Every bounded target set `A` is contained in `adaptiveCut M A v`. -/
theorem subset_adaptiveCut {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : Bornology.IsBounded A)
    (v : EuclideanSpace ℝ (Fin q)) : A ⊆ adaptiveCut M A v := by
  rw [adaptiveCut_def]; exact subset_inwardHalfspace _ hA

/-- First-order variational inequality for `ConvexVectorOpt.adaptiveProj`: for positive-definite
`M` and nonempty compact convex `A`,
`0 ≤ inner ℝ (adaptiveCutNormal M A v) (a - adaptiveProj M A v)` for every `a ∈ A`. -/
theorem inner_adaptiveCutNormal_sub_adaptiveProj_nonneg {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.PosDef) {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (v : EuclideanSpace ℝ (Fin q)) {a : EuclideanSpace ℝ (Fin q)}
    (ha : a ∈ A) : 0 ≤ inner ℝ (adaptiveCutNormal M A v) (a - adaptiveProj M A v) := by
  let y := adaptiveProj M A v; let z := y - v; let d := a - y
  have hyA : y ∈ A := adaptiveProj_mem M hA hAne v
  have hquad : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ 2 * inner ℝ (M.toEuclideanLin z) d + t * inner ℝ d (M.toEuclideanLin d) := by
    intro t ht0 ht1
    have hmem := hAconv hyA ha (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hsq : adaptiveNorm M z ^ 2 ≤ adaptiveNorm M (((1 - t) • y + t • a) - v) ^ 2 :=
      pow_le_pow_left₀ (adaptiveNorm_nonneg M _) (adaptiveProj_isMinOn M hA hAne v hmem) 2
    have hcomb : ((1 - t) • y + t • a) - v = z + t • d := by
      dsimp only [z, d]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb, adaptiveNorm_sq_eq hM, adaptiveNorm_sq_eq hM] at hsq
    have hexp : inner ℝ (z + t • d) (M.toEuclideanLin (z + t • d)) =
        inner ℝ z (M.toEuclideanLin z) +
          t * (2 * inner ℝ (M.toEuclideanLin z) d + t * inner ℝ d (M.toEuclideanLin d)) := by
      have hsymm := (inner_toEuclideanLin_symm hM.1 z d).symm
      have hcomm : inner ℝ d (M.toEuclideanLin z) = inner ℝ (M.toEuclideanLin z) d :=
        real_inner_comm _ _
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hsymm, hcomm]; ring
    rw [hexp] at hsq; exact nonneg_of_mul_nonneg_right (by linarith) ht0
  by_contra hneg; push Not at hneg
  change inner ℝ (M.toEuclideanLin z) d < 0 at hneg
  let Q : ℝ := inner ℝ d (M.toEuclideanLin d)
  have hQ_nn : 0 ≤ Q := inner_toEuclideanLin_self_nonneg hM d
  let t : ℝ := min 1 (-inner ℝ (M.toEuclideanLin z) d / (Q + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have hmul : t * (Q + 1) ≤ -inner ℝ (M.toEuclideanLin z) d :=
    (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hstep : 0 ≤ 2 * inner ℝ (M.toEuclideanLin z) d + t * Q := hquad t ht_pos (min_le_left _ _)
  linarith [mul_nonneg ht_pos.le zero_le_one]

/-- Support-functional attainment of `inner ℝ (adaptiveCutNormal M A v)` on `A` at
`adaptiveProj M A v`. -/
theorem sInf_inner_adaptiveCutNormal_eq {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (v : EuclideanSpace ℝ (Fin q)) :
    sInf ((inner ℝ (adaptiveCutNormal M A v) ·) '' A) =
      inner ℝ (adaptiveCutNormal M A v) (adaptiveProj M A v) := by
  refine le_antisymm (csInf_le (hA.image (continuous_const.inner continuous_id)).bddBelow
      ⟨adaptiveProj M A v, adaptiveProj_mem M hA hAne v, rfl⟩) (le_csInf (hAne.image _) ?_)
  rintro _ ⟨a, ha, rfl⟩
  have hge := inner_adaptiveCutNormal_sub_adaptiveProj_nonneg hM hA hAne hAconv v ha
  rw [inner_sub_right] at hge; linarith

/-- Quadratic lower bound for points in the adaptive supporting halfspace:
`adaptiveNorm M (adaptiveProj M A v - v) ^ 2 ≤ inner ℝ (adaptiveCutNormal M A v) (y - v)`. -/
theorem adaptiveNorm_sq_le_inner_adaptiveCutNormal {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.PosDef) {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) {v y : EuclideanSpace ℝ (Fin q)} (hy : y ∈ adaptiveCut M A v) :
    adaptiveNorm M (adaptiveProj M A v - v) ^ 2 ≤ inner ℝ (adaptiveCutNormal M A v) (y - v) := by
  rw [mem_adaptiveCut_iff, sInf_inner_adaptiveCutNormal_eq hM hA hAne hAconv v] at hy
  calc adaptiveNorm M (adaptiveProj M A v - v) ^ 2
      = inner ℝ (adaptiveCutNormal M A v) (adaptiveProj M A v - v) := by
        rw [adaptiveNorm_sq_eq hM, adaptiveCutNormal_def, real_inner_comm]
    _ ≤ inner ℝ (adaptiveCutNormal M A v) (y - v) := by
        rw [inner_sub_right, inner_sub_right]; linarith

/-- Strict separation of external points: for `v ∉ A`, `v ∉ adaptiveCut M A v`. -/
theorem notMem_adaptiveCut {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) {v : EuclideanSpace ℝ (Fin q)} (hv : v ∉ A) : v ∉ adaptiveCut M A v := by
  intro hvcut
  have hle := adaptiveNorm_sq_le_inner_adaptiveCutNormal hM hA hAne hAconv hvcut
  rw [sub_self, inner_zero_right] at hle
  exact (sq_pos_of_pos (adaptiveNorm_pos_of_ne_zero hM
    (sub_ne_zero.mpr (adaptiveProj_ne_of_notMem M hA hAne hv)))).not_ge hle

/-- Spectral Euclidean distance lower bound for points in the adaptive cut:
`adaptiveNorm M (adaptiveProj M A v - v) / √(lambdaMax hq M hM) ≤ dist y v`. -/
theorem adaptiveNorm_div_sqrt_lambdaMax_le_dist {q : ℕ} (hq : 0 < q)
    {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef) {A : Set (EuclideanSpace ℝ (Fin q))}
    (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    {v y : EuclideanSpace ℝ (Fin q)} (hy : y ∈ adaptiveCut M A v) :
    adaptiveNorm M (adaptiveProj M A v - v) / Real.sqrt (lambdaMax hq M hM) ≤ dist y v := by
  let z := adaptiveProj M A v - v
  have hlmax_sqrt_pos : 0 < Real.sqrt (lambdaMax hq M hM) :=
    Real.sqrt_pos.mpr (lambdaMax_pos hq M hM)
  rcases eq_or_lt_of_le (adaptiveNorm_nonneg M z) with h0 | hpos
  · rw [show adaptiveNorm M z = 0 from h0.symm, zero_div]; exact dist_nonneg
  · have hnorm_w : ‖adaptiveCutNormal M A v‖ ≤
        Real.sqrt (lambdaMax hq M hM) * adaptiveNorm M z := by
      have hsq := norm_toEuclideanLin_sq_le_lambdaMax_mul_inner hq M hM z
      rw [← adaptiveNorm_sq_eq hM z] at hsq
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (lambdaMax_pos hq M hM).le,
        Real.sqrt_sq (adaptiveNorm_nonneg M z), ← adaptiveCutNormal_def] at hsqrt
    have hquad : adaptiveNorm M z * adaptiveNorm M z ≤
        (Real.sqrt (lambdaMax hq M hM) * dist y v) * adaptiveNorm M z := calc
      adaptiveNorm M z * adaptiveNorm M z = adaptiveNorm M z ^ 2 := (sq _).symm
      _ ≤ inner ℝ (adaptiveCutNormal M A v) (y - v) :=
          adaptiveNorm_sq_le_inner_adaptiveCutNormal hM hA hAne hAconv hy
      _ ≤ ‖adaptiveCutNormal M A v‖ * ‖y - v‖ := real_inner_le_norm _ _
      _ ≤ (Real.sqrt (lambdaMax hq M hM) * adaptiveNorm M z) * dist y v := by
          rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right hnorm_w dist_nonneg
      _ = (Real.sqrt (lambdaMax hq M hM) * dist y v) * adaptiveNorm M z := by ring
    exact (div_le_iff₀' hlmax_sqrt_pos).mpr (le_of_mul_le_mul_right hquad hpos)

/-- Lexicographic tie-broken adaptive deviation score on vertices. -/
noncomputable def adaptiveVertexScore {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin q))) (v : EuclideanSpace ℝ (Fin q)) : ℝ ×ₗ List ℝ :=
  toLex (adaptiveNorm M (adaptiveProj M A v - v), List.ofFn fun i : Fin q ↦ v i)

/-- Definitional equality for `ConvexVectorOpt.adaptiveVertexScore`. -/
theorem adaptiveVertexScore_def {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin q))) (v : EuclideanSpace ℝ (Fin q)) :
    adaptiveVertexScore M A v =
      toLex (adaptiveNorm M (adaptiveProj M A v - v), List.ofFn fun i : Fin q ↦ v i) := rfl

/-- Deterministic farthest-vertex selector on `vertexFinset P` maximizing
`v ↦ adaptiveNorm M (adaptiveProj M A v - v)`, returning `0` when `vertexFinset P` is empty. -/
noncomputable def adaptiveArgMaxVertex {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) : EuclideanSpace ℝ (Fin q) := by
  classical
  exact if hV : (vertexFinset P).Nonempty then
    (Finset.exists_max_image (vertexFinset P) (adaptiveVertexScore M A) hV).choose
  else 0

/-- Definitional equality for `ConvexVectorOpt.adaptiveArgMaxVertex`. -/
theorem adaptiveArgMaxVertex_def {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) :
    adaptiveArgMaxVertex M A P = (by
      classical
      exact if hV : (vertexFinset P).Nonempty then
        (Finset.exists_max_image (vertexFinset P) (adaptiveVertexScore M A) hV).choose
      else 0) := rfl

/-- `ConvexVectorOpt.adaptiveArgMaxVertex M A P` lies in `P.extremePoints ℝ` whenever `P` is a
nonempty convex polytope. -/
theorem adaptiveArgMaxVertex_mem_extremePoints {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hP : Convex.IsPolytope P) (hPne : P.Nonempty) :
    adaptiveArgMaxVertex M A P ∈ P.extremePoints ℝ := by
  classical
  have hV : (vertexFinset P).Nonempty := vertexFinset_nonempty hP hPne
  rw [← mem_vertexFinset_iff hP, adaptiveArgMaxVertex_def]
  simp only [hV, ↓reduceDIte]
  exact (Finset.exists_max_image (vertexFinset P) (adaptiveVertexScore M A) hV).choose_spec.1

/-- `ConvexVectorOpt.adaptiveArgMaxVertex M A P` maximizes
`v ↦ adaptiveNorm M (adaptiveProj M A v - v)` over all extreme points of `P`. -/
theorem adaptiveArgMaxVertex_isMaxOn_extremePoints {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hP : Convex.IsPolytope P)
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ∈ P.extremePoints ℝ) :
    adaptiveNorm M (adaptiveProj M A v - v) ≤
      adaptiveNorm M
        (adaptiveProj M A (adaptiveArgMaxVertex M A P) - adaptiveArgMaxVertex M A P) := by
  classical
  have hvV : v ∈ vertexFinset P := (mem_vertexFinset_iff hP).mpr hv
  have hV : (vertexFinset P).Nonempty := ⟨v, hvV⟩
  have hle : adaptiveVertexScore M A v ≤ adaptiveVertexScore M A (adaptiveArgMaxVertex M A P) := by
    rw [adaptiveArgMaxVertex_def]; simp only [hV, ↓reduceDIte]
    exact (Finset.exists_max_image (vertexFinset P) (adaptiveVertexScore M A) hV).choose_spec.2
      v hvV
  simpa [adaptiveVertexScore_def] using Prod.Lex.monotone_fst _ _ hle

/-- Because `x ↦ infAdaptiveDist M x A` is convex, `adaptiveArgMaxVertex M A P` attains its
maximum over the entire polytope `P`. -/
theorem adaptiveArgMaxVertex_isMaxOn {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef)
    {A P : Set (EuclideanSpace ℝ (Fin q))} (hP : Convex.IsPolytope P) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) :
    IsMaxOn (fun x ↦ infAdaptiveDist M x A) P (adaptiveArgMaxVertex M A P) := by
  intro x hx
  have hx_hull : x ∈ convexHull ℝ (P.extremePoints ℝ) := by
    rw [← hP.convexHull_extremePoints]; exact hx
  obtain ⟨u, hu_ext, hxu⟩ :=
    (convexOn_infAdaptiveDist hM hA hAne hAconv).exists_ge_of_mem_convexHull
      (Set.subset_univ _) hx_hull
  refine hxu.trans ?_
  dsimp only [Set.mem_ofPred_eq]
  rw [infAdaptiveDist_eq_adaptiveNorm_adaptiveProj M hA hAne u,
    infAdaptiveDist_eq_adaptiveNorm_adaptiveProj M hA hAne (adaptiveArgMaxVertex M A P)]
  exact adaptiveArgMaxVertex_isMaxOn_extremePoints M hP hu_ext

/-- Spectral Hausdorff lower bound at `adaptiveArgMaxVertex`:
`√(lambdaMin hq M hM) * Metric.hausdorffDist P A ≤
adaptiveNorm M (adaptiveProj M A (adaptiveArgMaxVertex M A P) - adaptiveArgMaxVertex M A P)`. -/
theorem sqrt_lambdaMin_mul_hausdorffDist_le_adaptiveArgMaxVertex {q : ℕ} (hq : 0 < q)
    {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.PosDef) {A P : Set (EuclideanSpace ℝ (Fin q))}
    (hP : Convex.IsPolytope P) (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hsub : A ⊆ P) :
    Real.sqrt (lambdaMin hq M hM) * Metric.hausdorffDist P A ≤
      adaptiveNorm M
        (adaptiveProj M A (adaptiveArgMaxVertex M A P) - adaptiveArgMaxVertex M A P) := by
  obtain ⟨u, hu_ext, hu_hd⟩ := exists_mem_extremePoints_infDist_eq_hausdorffDist hP hA hAne hAconv
    hsub
  have hdist_le : Metric.hausdorffDist P A ≤ ‖adaptiveProj M A u - u‖ := by
    rw [← hu_hd, ← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem (adaptiveProj_mem M hA hAne u)
  calc Real.sqrt (lambdaMin hq M hM) * Metric.hausdorffDist P A
      ≤ Real.sqrt (lambdaMin hq M hM) * ‖adaptiveProj M A u - u‖ :=
        mul_le_mul_of_nonneg_left hdist_le (Real.sqrt_nonneg _)
    _ ≤ adaptiveNorm M (adaptiveProj M A u - u) := sqrt_lambdaMin_mul_norm_le_adaptiveNorm hq M hM _
    _ ≤ adaptiveNorm M
          (adaptiveProj M A (adaptiveArgMaxVertex M A P) - adaptiveArgMaxVertex M A P) :=
        adaptiveArgMaxVertex_isMaxOn_extremePoints M hP hu_ext

/-- One outer-approximation step under a single adaptive metric matrix `M`. -/
noncomputable def adaptiveNormMinStep {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) : Set (EuclideanSpace ℝ (Fin q)) := by
  classical
  exact if P ⊆ A then P else P ∩ adaptiveCut M A (adaptiveArgMaxVertex M A P)

/-- Definitional equality for `ConvexVectorOpt.adaptiveNormMinStep`. -/
theorem adaptiveNormMinStep_def {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) :
    adaptiveNormMinStep M A P = (by
      classical
      exact if P ⊆ A then P else P ∩ adaptiveCut M A (adaptiveArgMaxVertex M A P)) := rfl

private lemma adaptiveNormMinStep_subset {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ)
    (A P : Set (EuclideanSpace ℝ (Fin q))) : adaptiveNormMinStep M A P ⊆ P := by
  classical
  rw [adaptiveNormMinStep_def]; split_ifs
  · exact Subset.rfl
  · exact Set.inter_subset_left

/-- Adaptive-metric norm-minimization outer-approximation sequence `{P_k}_{k ≥ 0}` driven by a
sequence of metric matrices `M : ℕ → Matrix (Fin q) (Fin q) ℝ`. -/
noncomputable def adaptiveNormMinSeq {q : ℕ} (M : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) : ℕ → Set (EuclideanSpace ℝ (Fin q)) :=
  Nat.rec P₀ fun k P ↦ adaptiveNormMinStep (M k) A P

/-- Initial polytope of `ConvexVectorOpt.adaptiveNormMinSeq`. -/
@[simp] theorem adaptiveNormMinSeq_zero {q : ℕ} (M : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) : adaptiveNormMinSeq M A P₀ 0 = P₀ := rfl

/-- Inductive step of `ConvexVectorOpt.adaptiveNormMinSeq`. -/
@[simp] theorem adaptiveNormMinSeq_succ {q : ℕ} (M : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) (k : ℕ) :
    adaptiveNormMinSeq M A P₀ (k + 1) =
      adaptiveNormMinStep (M k) A (adaptiveNormMinSeq M A P₀ k) := rfl

/-- Every iterate of `ConvexVectorOpt.adaptiveNormMinSeq` is a convex polytope containing `A`. -/
theorem adaptiveNormMinSeq_isPolytope_and_superset {q : ℕ} (M : ℕ → Matrix (Fin q) (Fin q) ℝ)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hP₀ : Convex.IsPolytope P₀) (hA : IsCompact A)
    (hsub : A ⊆ P₀) :
    ∀ k, Convex.IsPolytope (adaptiveNormMinSeq M A P₀ k) ∧ A ⊆ adaptiveNormMinSeq M A P₀ k := by
  intro k; induction k with
  | zero => exact ⟨hP₀, hsub⟩
  | succ k ih =>
    classical
    rw [adaptiveNormMinSeq_succ, adaptiveNormMinStep_def]; split_ifs
    · exact ih
    · exact ⟨adaptiveCut_def (M k) A _ ▸ isPolytope_inter_inwardHalfspace ih.1 _ A,
        Set.subset_inter ih.2 (subset_adaptiveCut (M k) hA.isBounded _)⟩

/-- Nestedness (`Antitone`) of `ConvexVectorOpt.adaptiveNormMinSeq`. -/
theorem adaptiveNormMinSeq_antitone {q : ℕ} (M : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (A P₀ : Set (EuclideanSpace ℝ (Fin q))) : Antitone (adaptiveNormMinSeq M A P₀) :=
  antitone_nat_of_succ_le fun k ↦ adaptiveNormMinStep_subset (M k) A _

private lemma adaptiveNormMinSeq_exists_inwardHalfspace {q : ℕ}
    (M : ℕ → Matrix (Fin q) (Fin q) ℝ) {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hAne : A.Nonempty)
    (k : ℕ) :
    ∃ w : EuclideanSpace ℝ (Fin q),
      adaptiveNormMinSeq M A P₀ (k + 1) = adaptiveNormMinSeq M A P₀ k ∩ inwardHalfspace w A := by
  classical
  rw [adaptiveNormMinSeq_succ, adaptiveNormMinStep_def]; split_ifs
  · refine ⟨0, ?_⟩
    have huniv : inwardHalfspace (0 : EuclideanSpace ℝ (Fin q)) A = Set.univ := by
      ext y; rw [mem_inwardHalfspace_iff, inner_zero_left]
      have himg : (inner ℝ (0 : EuclideanSpace ℝ (Fin q)) ·) '' A = {0} := by
        ext t; simp only [Set.mem_image, inner_zero_left, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, ht⟩ ↦ ht.symm, fun ht ↦ let ⟨a, ha⟩ := hAne; ⟨a, ha, ht.symm⟩⟩
      rw [himg, csInf_singleton]; simp
    rw [huniv, Set.inter_univ]
  · exact ⟨_, by rw [adaptiveCut_def]⟩

/-- Per-iteration Euclidean Hausdorff step bound under positive-definite metric `M k`:
`(√(condNumber hq (M k) (hM k)))⁻¹ * Metric.hausdorffDist (P k) A ≤
Metric.hausdorffDist (P k) (P (k + 1))`. -/
theorem adaptiveNormMinSeq_hausdorffDist_step_ge {q : ℕ} (hq : 0 < q)
    (M : ℕ → Matrix (Fin q) (Fin q) ℝ) (hM : ∀ k, (M k).PosDef)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) (k : ℕ) :
    (Real.sqrt (condNumber hq (M k) (hM k)))⁻¹ *
        Metric.hausdorffDist (adaptiveNormMinSeq M A P₀ k) A ≤
      Metric.hausdorffDist (adaptiveNormMinSeq M A P₀ k)
        (adaptiveNormMinSeq M A P₀ (k + 1)) := by
  let P_k := adaptiveNormMinSeq M A P₀ k
  let P_next := adaptiveNormMinSeq M A P₀ (k + 1)
  have hPk_inv := adaptiveNormMinSeq_isPolytope_and_superset M hP₀ hA hsub k
  have hPn_inv := adaptiveNormMinSeq_isPolytope_and_superset M hP₀ hA hsub (k + 1)
  have hPne : P_k.Nonempty := hAne.mono hPk_inv.2
  have hPnext_ne : P_next.Nonempty := hAne.mono hPn_inv.2
  by_cases hPkA : P_k ⊆ A
  · have hPnext_eq : P_next = P_k := by
      classical
      change adaptiveNormMinStep (M k) A P_k = P_k
      rw [adaptiveNormMinStep_def]; simp only [hPkA, ↓reduceIte]
    rw [show Metric.hausdorffDist P_k A = 0 from
        Subset.antisymm hPkA hPk_inv.2 ▸ Metric.hausdorffDist_self_zero,
      show Metric.hausdorffDist P_k P_next = 0 from hPnext_eq ▸ Metric.hausdorffDist_self_zero,
      mul_zero]
  · let v_k := adaptiveArgMaxVertex (M k) A P_k
    have hPnext_eq : P_next = P_k ∩ adaptiveCut (M k) A v_k := by
      classical
      change adaptiveNormMinStep (M k) A P_k = _
      rw [adaptiveNormMinStep_def]; simp only [hPkA, ↓reduceIte]; rfl
    have hinf_ge : adaptiveNorm (M k) (adaptiveProj (M k) A v_k - v_k) /
        Real.sqrt (lambdaMax hq (M k) (hM k)) ≤ Metric.infDist v_k P_next :=
      (Metric.le_infDist hPnext_ne).mpr fun y hy ↦ by
        rw [hPnext_eq] at hy; rw [dist_comm]
        exact adaptiveNorm_div_sqrt_lambdaMax_le_dist hq (hM k) hA hAne hAconv hy.2
    have hdir_le : Metric.infDist v_k P_next ≤ Metric.hausdorffDist P_k P_next := by
      rw [hausdorffDist_eq_directedHausdorffDist_of_subset hPk_inv.1.isCompact hPne
        hPn_inv.1.isCompact hPnext_ne (adaptiveNormMinSeq_antitone M A P₀ (Nat.le_succ k))]
      exact Metric.infDist_le_directedHausdorffDist hPk_inv.1.isCompact
        (extremePoints_subset (adaptiveArgMaxVertex_mem_extremePoints (M k) hPk_inv.1 hPne))
    have hlow := sqrt_lambdaMin_mul_hausdorffDist_le_adaptiveArgMaxVertex hq (hM k) hPk_inv.1 hA
      hAne hAconv hPk_inv.2
    have hcond_inv : (Real.sqrt (condNumber hq (M k) (hM k)))⁻¹ =
        Real.sqrt (lambdaMin hq (M k) (hM k)) / Real.sqrt (lambdaMax hq (M k) (hM k)) := by
      rw [condNumber_def, Real.sqrt_div (lambdaMax_pos hq (M k) (hM k)).le, inv_div]
    calc (Real.sqrt (condNumber hq (M k) (hM k)))⁻¹ * Metric.hausdorffDist P_k A
        = (Real.sqrt (lambdaMin hq (M k) (hM k)) * Metric.hausdorffDist P_k A) /
            Real.sqrt (lambdaMax hq (M k) (hM k)) := by rw [hcond_inv, div_mul_eq_mul_div]
      _ ≤ adaptiveNorm (M k) (adaptiveProj (M k) A v_k - v_k) /
            Real.sqrt (lambdaMax hq (M k) (hM k)) :=
          div_le_div_of_nonneg_right hlow (Real.sqrt_nonneg _)
      _ ≤ Metric.hausdorffDist P_k P_next := hinf_ge.trans hdir_le

/-- Under uniform positive spectral bounds `m * ‖z‖ ^ 2 ≤ ⟨z, M_k z⟩ ≤ M_hi * ‖z‖ ^ 2` (`0 < m`),
`ConvexVectorOpt.adaptiveNormMinSeq M A P₀` is an `$H(r, A)$-sequence` with
`r = (⨆ k, √(condNumber hq (M k) (hM k))) ^ (-3 : ℝ) > 0`. -/
theorem adaptiveNormMinSeq_isHSequence {q : ℕ} (hq : 0 < q)
    (M : ℕ → Matrix (Fin q) (Fin q) ℝ) (hM : ∀ k, (M k).PosDef) {m M_hi : ℝ} (hm : 0 < m)
    (hspec : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin q)),
      m * ‖z‖ ^ 2 ≤ inner ℝ z ((M k).toEuclideanLin z) ∧
        inner ℝ z ((M k).toEuclideanLin z) ≤ M_hi * ‖z‖ ^ 2)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) :
    let r := (⨆ k : ℕ, Real.sqrt (condNumber hq (M k) (hM k))) ^ (-3 : ℝ)
    0 < r ∧ IsHSequence r A (adaptiveNormMinSeq M A P₀) := by
  intro r
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ Real.sqrt (condNumber hq (M k) (hM k))) := by
    refine ⟨Real.sqrt (M_hi / m), ?_⟩; rintro _ ⟨k, rfl⟩
    have hlo := loewner_le_lambdaMin hq (hM k) fun z ↦ (hspec k z).1
    have hhi := lambdaMax_le_loewner hq (hM k) fun z ↦ (hspec k z).2
    have hMhi_pos := (hm.trans_le hlo).trans_le ((lambdaMin_le_lambdaMax hq (M k) (hM k)).trans hhi)
    exact Real.sqrt_le_sqrt (condNumber_def hq (M k) (hM k) ▸ div_le_div₀ hMhi_pos.le hhi hm hlo)
  let S : ℝ := ⨆ k : ℕ, Real.sqrt (condNumber hq (M k) (hM k))
  have h1_le_sk : ∀ k, 1 ≤ Real.sqrt (condNumber hq (M k) (hM k)) := fun k ↦
    Real.one_le_sqrt.mpr (one_le_condNumber hq (M k) (hM k))
  have hsk_le_S : ∀ k, Real.sqrt (condNumber hq (M k) (hM k)) ≤ S := fun k ↦ le_ciSup hbdd k
  have h1_le_S : 1 ≤ S := (h1_le_sk 0).trans (hsk_le_S 0)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1_le_S) (-3 : ℝ)
  refine ⟨hr_pos, isHSequence_iff.mpr ⟨hAne, hA, hAconv, hr_pos,
    adaptiveNormMinSeq_isPolytope_and_superset M hP₀ hA hsub, fun k ↦ ?_⟩⟩
  obtain ⟨w, hw⟩ := adaptiveNormMinSeq_exists_inwardHalfspace M (P₀ := P₀) hAne k
  have hr_le_inv : r ≤ (Real.sqrt (condNumber hq (M k) (hM k)))⁻¹ :=
    ((Real.rpow_le_rpow_of_exponent_le h1_le_S (by norm_num : (-3 : ℝ) ≤ -1)).trans_eq
      (Real.rpow_neg_one S)).trans (inv_anti₀ (zero_lt_one.trans_le (h1_le_sk k)) (hsk_le_S k))
  exact ⟨w, hw, (mul_le_mul_of_nonneg_right hr_le_inv Metric.hausdorffDist_nonneg).trans
    (adaptiveNormMinSeq_hausdorffDist_step_ge hq M hM hA hAne hAconv hP₀ hsub k)⟩

/-- Generic $O(k^{1/(1-q)})$ Hausdorff convergence rate for `ConvexVectorOpt.adaptiveNormMinSeq`
under uniform positive spectral bounds (`2 ≤ q`). -/
theorem adaptiveNormMinSeq_rate {q : ℕ} (hq : 2 ≤ q)
    (M : ℕ → Matrix (Fin q) (Fin q) ℝ) (hM : ∀ k, (M k).PosDef) {m M_hi : ℝ} (hm : 0 < m)
    (hspec : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin q)),
      m * ‖z‖ ^ 2 ≤ inner ℝ z ((M k).toEuclideanLin z) ∧
        inner ℝ z ((M k).toEuclideanLin z) ≤ M_hi * ‖z‖ ^ 2)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty) (hP₀ : Convex.IsPolytope P₀)
    (hsub : A ⊆ P₀) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (adaptiveNormMinSeq M A P₀ k) A ≤
        C * (k : ℝ) ^ ((1 : ℝ) / (1 - (q : ℝ))) :=
  isHSequence_rate_one_div_sub_one hq
    (adaptiveNormMinSeq_isHSequence (lt_of_lt_of_le (by norm_num) hq) M hM hm hspec hA hAne
      hAconv hP₀ hsub).2 hAint

/-- Asymptotic `=O[atTop]` convergence rate `O(k^{1/(1-q)})` for
`ConvexVectorOpt.adaptiveNormMinSeq` under uniform positive spectral bounds (`2 ≤ q`). -/
theorem adaptiveNormMinSeq_isBigO {q : ℕ} (hq : 2 ≤ q)
    (M : ℕ → Matrix (Fin q) (Fin q) ℝ) (hM : ∀ k, (M k).PosDef) {m M_hi : ℝ} (hm : 0 < m)
    (hspec : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin q)),
      m * ‖z‖ ^ 2 ≤ inner ℝ z ((M k).toEuclideanLin z) ∧
        inner ℝ z ((M k).toEuclideanLin z) ≤ M_hi * ‖z‖ ^ 2)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty) (hP₀ : Convex.IsPolytope P₀)
    (hsub : A ⊆ P₀) :
    (fun k : ℕ ↦ Metric.hausdorffDist (adaptiveNormMinSeq M A P₀ k) A) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ ((1 : ℝ) / (1 - (q : ℝ)))) :=
  isHSequence_isBigO hq
    (adaptiveNormMinSeq_isHSequence (lt_of_lt_of_le (by norm_num) hq) M hM hm hspec hA hAne
      hAconv hP₀ hsub).2 hAint

/-- Convergence `Metric.hausdorffDist (adaptiveNormMinSeq M A P₀ k) A → 0` as `k → ∞` under
uniform positive spectral bounds (`2 ≤ q`). -/
theorem adaptiveNormMinSeq_tendsto_zero {q : ℕ} (hq : 2 ≤ q)
    (M : ℕ → Matrix (Fin q) (Fin q) ℝ) (hM : ∀ k, (M k).PosDef) {m M_hi : ℝ} (hm : 0 < m)
    (hspec : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin q)),
      m * ‖z‖ ^ 2 ≤ inner ℝ z ((M k).toEuclideanLin z) ∧
        inner ℝ z ((M k).toEuclideanLin z) ≤ M_hi * ‖z‖ ^ 2)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty) (hP₀ : Convex.IsPolytope P₀)
    (hsub : A ⊆ P₀) :
    Filter.Tendsto (fun k : ℕ ↦ Metric.hausdorffDist (adaptiveNormMinSeq M A P₀ k) A)
      Filter.atTop (𝓝 0) :=
  isHSequence_tendsto_zero hq
    (adaptiveNormMinSeq_isHSequence (lt_of_lt_of_le (by norm_num) hq) M hM hm hspec hA hAne
      hAconv hP₀ hsub).2 hAint

/-- CVOP specialization of `ConvexVectorOpt.adaptiveNormMinSeq_rate` under `StandingAssumptions`
and `IsUpperImageSlice`. -/
theorem adaptiveNormMinSeq_rate_cvop {n q : ℕ} {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)}
    (hStand : StandingAssumptions C X Γ) {A P₀ : Set (EuclideanSpace ℝ (Fin q))}
    (hA : IsUpperImageSlice C X Γ A) (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀)
    (M : ℕ → Matrix (Fin q) (Fin q) ℝ) (hM : ∀ k, (M k).PosDef) {m M_hi : ℝ} (hm : 0 < m)
    (hspec : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin q)),
      m * ‖z‖ ^ 2 ≤ inner ℝ z ((M k).toEuclideanLin z) ∧
        inner ℝ z ((M k).toEuclideanLin z) ≤ M_hi * ‖z‖ ^ 2) :
    ∃ c > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (adaptiveNormMinSeq M A P₀ k) A ≤
        c * (k : ℝ) ^ ((1 : ℝ) / (1 - (q : ℝ))) :=
  adaptiveNormMinSeq_rate hStand.two_le M hM hm hspec hA.isCompact hA.nonempty hA.convex
    hA.nonempty_interior hP₀ hsub

/-- CVOP specialization of `ConvexVectorOpt.adaptiveNormMinSeq_tendsto_zero` under
`StandingAssumptions` and `IsUpperImageSlice`. -/
theorem adaptiveNormMinSeq_tendsto_zero_cvop {n q : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin q))} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin q)} (hStand : StandingAssumptions C X Γ)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsUpperImageSlice C X Γ A)
    (hP₀ : Convex.IsPolytope P₀) (hsub : A ⊆ P₀) (M : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (hM : ∀ k, (M k).PosDef) {m M_hi : ℝ} (hm : 0 < m)
    (hspec : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin q)),
      m * ‖z‖ ^ 2 ≤ inner ℝ z ((M k).toEuclideanLin z) ∧
        inner ℝ z ((M k).toEuclideanLin z) ≤ M_hi * ‖z‖ ^ 2) :
    Filter.Tendsto (fun k : ℕ ↦ Metric.hausdorffDist (adaptiveNormMinSeq M A P₀ k) A)
      Filter.atTop (𝓝 0) :=
  adaptiveNormMinSeq_tendsto_zero hStand.two_le M hM hm hspec hA.isCompact hA.nonempty hA.convex
    hA.nonempty_interior hP₀ hsub

end AdaptiveOuterApprox

/-! ### 3. Empirical Regularized Adaptive Metric -/

section EmpiricalAdaptiveMetric

/-- Empirical regularized adaptive metric matrix
`M = ε₀ I + (1 / k) ∑_{s = 1}^k u_s u_s^T` (with `M = ε₀ I` when `k = 0`) built from a
regularization parameter `ε₀` and `k` vectors `u : Fin k → EuclideanSpace ℝ (Fin q)`. -/
noncomputable def empiricalAdaptiveMatrix {q : ℕ} (ε₀ : ℝ) {k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin q)) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then ε₀ else 0) + (if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ s : Fin k, u s i * u s j)

/-- Definitional equality for `ConvexVectorOpt.empiricalAdaptiveMatrix`. -/
theorem empiricalAdaptiveMatrix_def {q : ℕ} (ε₀ : ℝ) {k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin q)) :
    empiricalAdaptiveMatrix ε₀ u = Matrix.of fun i j ↦
      (if i = j then ε₀ else 0) +
        (if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ s : Fin k, u s i * u s j) := rfl

/-- Entrywise evaluation of `ConvexVectorOpt.empiricalAdaptiveMatrix`. -/
@[simp] theorem empiricalAdaptiveMatrix_apply {q : ℕ} (ε₀ : ℝ) {k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin q)) (i j : Fin q) :
    empiricalAdaptiveMatrix ε₀ u i j =
      (if i = j then ε₀ else 0) +
        (if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ s : Fin k, u s i * u s j) := rfl

/-- Symmetry (`Matrix.IsHermitian`) of `ConvexVectorOpt.empiricalAdaptiveMatrix`. -/
theorem isHermitian_empiricalAdaptiveMatrix {q : ℕ} (ε₀ : ℝ) {k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin q)) : (empiricalAdaptiveMatrix ε₀ u).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, empiricalAdaptiveMatrix_apply]
  have hij : (if j = i then ε₀ else 0) = (if i = j then ε₀ else 0) := by
    by_cases h : i = j <;> simp [h, eq_comm]
  rw [hij]; congr 1; split_ifs
  · rfl
  · exact congrArg (_ * ·) (Finset.sum_congr rfl fun s _ ↦ mul_comm (u s j) (u s i))

/-- Explicit quadratic-form evaluation for `ConvexVectorOpt.empiricalAdaptiveMatrix`:
`⟨z, M z⟩ = ε₀ * ‖z‖ ^ 2 + (if k = 0 then 0 else k⁻¹ * ∑ s, ⟨u s, z⟩ ^ 2)`. -/
theorem inner_empiricalAdaptiveMatrix_eq {q : ℕ} (ε₀ : ℝ) {k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin q)) (z : EuclideanSpace ℝ (Fin q)) :
    inner ℝ z ((empiricalAdaptiveMatrix ε₀ u).toEuclideanLin z) =
      ε₀ * ‖z‖ ^ 2 +
        (if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ s : Fin k, (inner ℝ (u s) z) ^ 2) := by
  rw [inner_toEuclideanLin_eq_dotProduct, dotProduct]
  simp only [Pi.star_apply, star_trivial]
  have hdiag : (∑ i : Fin q, z i * ∑ j : Fin q, (if i = j then ε₀ else 0) * z j) =
      ε₀ * ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  have hsplit : (∑ i : Fin q, z i * (empiricalAdaptiveMatrix ε₀ u *ᵥ z.ofLp) i) =
      (∑ i : Fin q, z i * ∑ j : Fin q, (if i = j then ε₀ else 0) * z j) +
        ∑ i : Fin q, z i * ∑ j : Fin q,
          (if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ s : Fin k, u s i * u s j) * z j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.mulVec, dotProduct, empiricalAdaptiveMatrix_apply, add_mul,
        Finset.sum_add_distrib, mul_add]
  rw [hsplit, hdiag]; congr 1
  split_ifs with hk
  · simp
  · calc (∑ i : Fin q, z i * ∑ j : Fin q, ((k : ℝ)⁻¹ * ∑ s : Fin k, u s i * u s j) * z j)
        = ∑ i : Fin q, ∑ j : Fin q, ∑ s : Fin k, (k : ℝ)⁻¹ * (u s i * z i) * (u s j * z j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ i : Fin q, ∑ s : Fin k, ∑ j : Fin q, (k : ℝ)⁻¹ * (u s i * z i) * (u s j * z j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ s : Fin k, ∑ i : Fin q, ∑ j : Fin q, (k : ℝ)⁻¹ * (u s i * z i) * (u s j * z j) :=
          Finset.sum_comm
      _ = (k : ℝ)⁻¹ * ∑ s : Fin k, (inner ℝ (u s) z) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hinner_s : inner ℝ (u s) z = ∑ i : Fin q, u s i * z i := by
            rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.inner_apply, mul_comm]
          rw [hinner_s, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive definiteness of `ConvexVectorOpt.empiricalAdaptiveMatrix` whenever `0 < ε₀`. -/
theorem posDef_empiricalAdaptiveMatrix {q : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {k : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin q)) : (empiricalAdaptiveMatrix ε₀ u).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_empiricalAdaptiveMatrix ε₀ u)
    fun x hx ↦ ?_
  let z : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 x
  have hz : z ≠ 0 := fun h0 ↦ hx ((WithLp.ofLp_eq_zero 2).mpr h0)
  have hquad := inner_empiricalAdaptiveMatrix_eq ε₀ u z
  rw [inner_toEuclideanLin_eq_dotProduct] at hquad
  change 0 < star z.ofLp ⬝ᵥ (empiricalAdaptiveMatrix ε₀ u *ᵥ z.ofLp)
  rw [hquad]
  have hrem_nn : 0 ≤ (if k = 0 then 0 else (k : ℝ)⁻¹ * ∑ s : Fin k, (inner ℝ (u s) z) ^ 2) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
        (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)
  linarith [mul_pos hε₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))]

/-- Uniform spectral bounds `ε₀ * ‖z‖ ^ 2 ≤ ⟨z, M z⟩ ≤ (ε₀ + 1) * ‖z‖ ^ 2` for
`ConvexVectorOpt.empiricalAdaptiveMatrix` when all vectors `u s` have unit Euclidean norm. -/
theorem empiricalAdaptiveMatrix_spectral_bounds {q : ℕ} (ε₀ : ℝ) {k : ℕ}
    {u : Fin k → EuclideanSpace ℝ (Fin q)} (hu : ∀ s : Fin k, ‖u s‖ = 1)
    (z : EuclideanSpace ℝ (Fin q)) :
    ε₀ * ‖z‖ ^ 2 ≤ inner ℝ z ((empiricalAdaptiveMatrix ε₀ u).toEuclideanLin z) ∧
      inner ℝ z ((empiricalAdaptiveMatrix ε₀ u).toEuclideanLin z) ≤ (ε₀ + 1) * ‖z‖ ^ 2 := by
  rw [inner_empiricalAdaptiveMatrix_eq]; split_ifs with hk
  · exact ⟨by linarith, by nlinarith [sq_nonneg ‖z‖]⟩
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hnn : 0 ≤ (k : ℝ)⁻¹ * ∑ s : Fin k, (inner ℝ (u s) z) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hk_pos.le) (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)
    have hsum_le : ∑ s : Fin k, (inner ℝ (u s) z) ^ 2 ≤ (k : ℝ) * ‖z‖ ^ 2 := calc
      ∑ s : Fin k, (inner ℝ (u s) z) ^ 2 ≤ ∑ _s : Fin k, ‖z‖ ^ 2 := Finset.sum_le_sum fun s _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm (u s) z).trans_eq (by rw [hu s, one_mul])) 2
      _ = (k : ℝ) * ‖z‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have havg_le : (k : ℝ)⁻¹ * ∑ s : Fin k, (inner ℝ (u s) z) ^ 2 ≤ ‖z‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hk_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hk_pos.ne' _)
    exact ⟨by linarith, by linarith⟩

/-- End-to-end $H(r, A)$ convergence and $O(k^{1/(1-q)})$ rate for
`ConvexVectorOpt.adaptiveNormMinSeq` driven by regularized empirical adaptive metric matrices
`M k = empiricalAdaptiveMatrix ε₀ (u k)` built from unit cut-normal histories (`0 < ε₀`, `2 ≤ q`).
-/
theorem empiricalAdaptiveNormMinSeq_rate {q : ℕ} (hq : 2 ≤ q) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (n : ℕ → ℕ) (u : (k : ℕ) → Fin (n k) → EuclideanSpace ℝ (Fin q))
    (hu : ∀ k (s : Fin (n k)), ‖u k s‖ = 1)
    {A P₀ : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hAint : (interior A).Nonempty) (hP₀ : Convex.IsPolytope P₀)
    (hsub : A ⊆ P₀) :
    let M : ℕ → Matrix (Fin q) (Fin q) ℝ := fun k ↦ empiricalAdaptiveMatrix ε₀ (u k)
    let hM : ∀ k, (M k).PosDef := fun k ↦ posDef_empiricalAdaptiveMatrix hε₀ (u k)
    let r := (⨆ k : ℕ, Real.sqrt (condNumber (lt_of_lt_of_le (by norm_num) hq) (M k) (hM k))) ^
      (-3 : ℝ)
    0 < r ∧ IsHSequence r A (adaptiveNormMinSeq M A P₀) ∧
      Filter.Tendsto (fun k : ℕ ↦ Metric.hausdorffDist (adaptiveNormMinSeq M A P₀ k) A)
        Filter.atTop (𝓝 0) ∧
      ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
        Metric.hausdorffDist (adaptiveNormMinSeq M A P₀ k) A ≤
          C * (k : ℝ) ^ ((1 : ℝ) / (1 - (q : ℝ))) := by
  intro M hM r
  have hH := adaptiveNormMinSeq_isHSequence (lt_of_lt_of_le (by norm_num) hq) M hM hε₀
    (fun k z ↦ empiricalAdaptiveMatrix_spectral_bounds ε₀ (hu k) z) hA hAne hAconv hP₀ hsub
  exact ⟨hH.1, hH.2, isHSequence_tendsto_zero hq hH.2 hAint,
    isHSequence_rate_one_div_sub_one hq hH.2 hAint⟩

end EmpiricalAdaptiveMetric

/-! ### 4. Combined Parallel and Batch-Cutting Speedup -/

section CombinedSpeedup

/-- Outer-iteration reduction factor `ρ = kSeq / kBatch`. -/
noncomputable def iterReductionRatio (kSeq kBatch : ℝ) : ℝ := kSeq / kBatch

/-- Definitional equality for `ConvexVectorOpt.iterReductionRatio`. -/
theorem iterReductionRatio_def (kSeq kBatch : ℝ) :
    iterReductionRatio kSeq kBatch = kSeq / kBatch := rfl

/-- Effective wall-clock speedup `(kSeq * tAvgSeq) / (kBatch * tAvgBatch)` comparing sequential
execution against parallel batch cutting. -/
noncomputable def effectiveSpeedup (kSeq kBatch tAvgSeq tAvgBatch : ℝ) : ℝ :=
  (kSeq * tAvgSeq) / (kBatch * tAvgBatch)

/-- Definitional equality for `ConvexVectorOpt.effectiveSpeedup`. -/
theorem effectiveSpeedup_def (kSeq kBatch tAvgSeq tAvgBatch : ℝ) :
    effectiveSpeedup kSeq kBatch tAvgSeq tAvgBatch = (kSeq * tAvgSeq) / (kBatch * tAvgBatch) := rfl

/-- Under equal average per-iteration wall-clock cost (`tAvgBatch = tAvgPar`), the effective
wall-clock speedup factors as `iterReductionRatio kSeq kBatch * (tAvgSeq / tAvgPar)`. -/
theorem combined_speedup_eq {kSeq kBatch tAvgSeq tAvgBatch tAvgPar : ℝ}
    (hkBatch : kBatch ≠ 0) (htAvgPar : tAvgPar ≠ 0) (heq : tAvgBatch = tAvgPar) :
    effectiveSpeedup kSeq kBatch tAvgSeq tAvgBatch =
      iterReductionRatio kSeq kBatch * (tAvgSeq / tAvgPar) := by
  rw [effectiveSpeedup_def, iterReductionRatio_def, heq, div_eq_iff (mul_ne_zero hkBatch htAvgPar)]
  field_simp

/-- When batch cutting increases the average per-iteration cost (`tAvgPar ≤ tAvgBatch`), the
effective wall-clock speedup is bounded above by
`iterReductionRatio kSeq kBatch * (tAvgSeq / tAvgPar)`. -/
theorem combined_speedup_le_of_cost_ge {kSeq kBatch tAvgSeq tAvgBatch tAvgPar : ℝ}
    (hkSeq : 0 ≤ kSeq) (hkBatch : 0 < kBatch) (htAvgSeq : 0 ≤ tAvgSeq)
    (htAvgPar : 0 < tAvgPar) (hcost : tAvgPar ≤ tAvgBatch) :
    effectiveSpeedup kSeq kBatch tAvgSeq tAvgBatch ≤
      iterReductionRatio kSeq kBatch * (tAvgSeq / tAvgPar) := by
  rw [effectiveSpeedup_def, iterReductionRatio_def, ← mul_div_mul_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg hkSeq htAvgSeq) (mul_pos hkBatch htAvgPar)
    (mul_le_mul_of_nonneg_left hcost hkBatch.le)

/-- Combining `combined_speedup_le_of_cost_ge` with `amdahl_speedup_le`: when the average batch
iteration cost is at least `parIterTime tVrep tBar tOverhead tOther N W`, the effective speedup is
at most `iterReductionRatio kSeq kBatch` times the Amdahl per-iteration speedup bound. -/
theorem combined_speedup_le_amdahl {kSeq kBatch tAvgBatch tVrep tBar tOverhead tOther : ℝ}
    {N W : ℕ} (hkSeq : 0 ≤ kSeq) (hkBatch : 0 < kBatch) (htVrep : 0 ≤ tVrep)
    (htBar : 0 ≤ tBar) (htOverhead : 0 ≤ tOverhead) (htOther : 0 ≤ tOther) (hW : 1 ≤ W)
    (hseq : 0 < seqIterTime tVrep tBar tOther N)
    (hcost : parIterTime tVrep tBar tOverhead tOther N W ≤ tAvgBatch) :
    effectiveSpeedup kSeq kBatch (seqIterTime tVrep tBar tOther N) tAvgBatch ≤
      iterReductionRatio kSeq kBatch *
        (1 / (serialFraction tVrep tBar tOther N +
          (1 - serialFraction tVrep tBar tOther N) / (W : ℝ))) := by
  have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) := Nat.one_le_cast.mpr hW
  have hpar_ge : seqIterTime tVrep tBar tOther N / (W : ℝ) ≤
      parIterTime tVrep tBar tOverhead tOther N W := by
    rw [seqIterTime_def, parIterTime_def,
      show (tVrep + (N : ℝ) * tBar + tOther) / (W : ℝ) =
        (tVrep + tOther) / (W : ℝ) + ((N : ℝ) / (W : ℝ)) * tBar by ring]
    have h1 := div_le_self (add_nonneg htVrep htOther) hW_ge1
    have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((N : ℝ) / (W : ℝ))) htBar
    linarith
  have hpar_pos : 0 < parIterTime tVrep tBar tOverhead tOther N W :=
    (div_pos hseq (zero_lt_one.trans_le hW_ge1)).trans_le hpar_ge
  have hstep := combined_speedup_le_of_cost_ge hkSeq hkBatch hseq.le hpar_pos hcost
  rw [← parallelSpeedup_def] at hstep
  have hratio_nn : 0 ≤ iterReductionRatio kSeq kBatch :=
    iterReductionRatio_def kSeq kBatch ▸ div_nonneg hkSeq hkBatch.le
  exact hstep.trans (mul_le_mul_of_nonneg_left
    (amdahl_speedup_le htVrep htBar htOverhead htOther hW hseq) hratio_nn)

end CombinedSpeedup

/-! ### 5. Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain witness in `EuclideanSpace ℝ (Fin 2)`: the closed unit ball `A` inside
the circumscribed square polytope `P₀` with regularized empirical adaptive metrics (`ε₀ = 1 / 2`)
built from alternating unit basis vectors satisfies positive definiteness, `$H(r, A)$-sequence`
convergence, and the $O(k^{-1})$ Hausdorff rate. -/
theorem exists_adaptiveMetrics_witness_fin_two :
    ∃ (A P₀ : Set (EuclideanSpace ℝ (Fin 2))) (M : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ),
      IsCompact A ∧ A.Nonempty ∧ Convex ℝ A ∧ (interior A).Nonempty ∧
      Convex.IsPolytope P₀ ∧ A ⊆ P₀ ∧ (∀ k, (M k).PosDef) ∧
      0 < r ∧ IsHSequence r A (adaptiveNormMinSeq M A P₀) ∧
      (∃ C > 0, ∀ k : ℕ, 1 ≤ k →
        Metric.hausdorffDist (adaptiveNormMinSeq M A P₀ k) A ≤
          C * (k : ℝ) ^ ((1 : ℝ) / (1 - (2 : ℝ)))) := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let v₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁, v₂, v₃}
  let P₀ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  have hP₀ : Convex.IsPolytope P₀ := ⟨S, rfl⟩
  have hsub : A ⊆ P₀ := fun x hx ↦ by
    have hbox : ∀ i : Fin 2, |x i| ≤ 1 := fun i ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
    let a : ℝ := (1 + x 0) / 2; let b : ℝ := (1 + x 1) / 2
    have ha0 : 0 ≤ a := by dsimp [a]; linarith [(abs_le.mp (hbox 0)).1]
    have ha1 : 0 ≤ 1 - a := by dsimp [a]; linarith [(abs_le.mp (hbox 0)).2]
    have hb0 : 0 ≤ b := by dsimp [b]; linarith [(abs_le.mp (hbox 1)).1]
    have hb1 : 0 ≤ 1 - b := by dsimp [b]; linarith [(abs_le.mp (hbox 1)).2]
    have hl := hP₀.convex (subset_convexHull ℝ _ (by simp [S] : v₀ ∈ (S : Set _)))
      (subset_convexHull ℝ _ (by simp [S] : v₁ ∈ (S : Set _))) hb0 hb1 (add_sub_cancel b 1)
    have hr := hP₀.convex (subset_convexHull ℝ _ (by simp [S] : v₂ ∈ (S : Set _)))
      (subset_convexHull ℝ _ (by simp [S] : v₃ ∈ (S : Set _))) hb0 hb1 (add_sub_cancel b 1)
    have heq : a • (b • v₀ + (1 - b) • v₁) + (1 - a) • (b • v₂ + (1 - b) • v₃) = x := by
      ext i; fin_cases i <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, v₁, v₂, v₃] <;>
        dsimp [a, b] <;> ring
    exact heq ▸ hP₀.convex hl hr ha0 ha1 (add_sub_cancel a 1)
  let u : (k : ℕ) → Fin (k + 1) → EuclideanSpace ℝ (Fin 2) := fun _ s ↦
    EuclideanSpace.single ⟨s.val % 2, Nat.mod_lt _ (by norm_num)⟩ (1 : ℝ)
  have hu : ∀ k (s : Fin (k + 1)), ‖u k s‖ = 1 := fun _ _ ↦ by
    dsimp only [u]; rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hemp := empiricalAdaptiveNormMinSeq_rate (q := 2) le_rfl (ε₀ := 1 / 2) (by norm_num)
    (fun k ↦ k + 1) u hu (isCompact_closedBall 0 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (convex_closedBall 0 1)
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩ hP₀ hsub
  exact ⟨A, P₀, fun k ↦ empiricalAdaptiveMatrix (1 / 2) (u k), _, isCompact_closedBall 0 1,
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩, convex_closedBall 0 1,
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩, hP₀, hsub,
    fun k ↦ posDef_empiricalAdaptiveMatrix (by norm_num) (u k), hemp.1, hemp.2.1, hemp.2.2.2⟩

end Witness

end Papers.arxiv_2606_05617.ConvexVectorOpt

end
