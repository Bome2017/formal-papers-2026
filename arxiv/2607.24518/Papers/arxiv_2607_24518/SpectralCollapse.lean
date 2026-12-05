module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Ghita, Dhruv Desai, Jake Goldberg,
   Roman Yokunda Enzmann, "Low-Rank Dependence Decomposition via Accelerated Symmetric
   Non-negative Matrix Factorization", arXiv:2607.24518 (v1), https://arxiv.org/abs/2607.24518.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import PaperLib.Analysis.Matrix.EffectiveRank
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import Papers.arxiv_2607_24518.ConvergenceCriterion
public import Papers.arxiv_2607_24518.TailDependenceMatrix
public import Papers.arxiv_2607_24518.ClusteringEquivalences

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Diagnostics, Angular Collapse Inequality, and Hard K-Means Degeneracy

This module formalizes the spectral properties of symmetric and positive-semidefinite input matrices
(effective rank, spectral gap ratios, positive condition number, and top-$k$ variance fraction) and
the spectral angular-collapse theory for spherical K-means from Section 4.2 (Table 3,
`\label{snmf:spectral}`) and Section 6.2 (`\label{clustering:results}`,
`\label{eq:angular_collapse}`, Eq. (14)) of Lavinia Ghita, Dhruv Desai, Jake Goldberg, and
Roman Yokunda Enzmann, *"Low-Rank Dependence Decomposition via Accelerated Symmetric Non-negative
Matrix Factorization"* (`arXiv:2607.24518v1`), under standard Lean axioms.

## Main declarations

* `spectralEffectiveRank`, `spectralGapRatio`, `posConditionNumber`, `topKVarianceFraction`:
  spectral diagnostics connected to canonical `Matrix.effectiveRank`,
  `PosSemidef.l2_opNorm_eq_eigenvalues₀_zero`, and rank-vanishing eigenvalues
  (`eigenvalues₀_eq_zero_of_rank_le`), proving
  $1 \le r_{\mathrm{spec}} \le r_{\mathrm{eff}} \le \min(r_{\mathrm{spec}}^2, \mathrm{rank}(S))$
  and $100\%$ top-$k$ variance saturation when $\mathrm{rank}(S) \le k$.
* `rowLp`, `angularCollapseRatio`, `leadingEigenvector`,
  `angularCollapseRatio_eq_frobeniusNormSq_sub`, `angularCollapseRatio_eq_sum_sq_eigenvalues`,
  and `angularCollapseRatio_le_sq_spectralEffectiveRank_sub_one`: the exact angular-collapse
  identities and inequality Eq. (14) on arbitrary PSD matrices via `InnerProductGeometry.angle`
  and `hS.isHermitian.eigenvectorBasis`.
* `isIrreducible_of_isStrictlyPositive`, `perronVecLp`, `normalizedRowMatrix`,
  `sphericalKmeansObj_normalizedRowMatrix_le_sum_sin_sq`, and
  `sphericalKmeansObj_normalizedRowMatrix_eq_zero_of_spectralEffectiveRank_eq_one`:
  Perron–Frobenius specialization using `Matrix.IsStrictlyPositive` and
  `Matrix.IsEntrywiseNonneg`, showing strict positivity of row inner products with the Perron
  vector, quantitative near-rank-1 spherical K-means degeneracy, and complete partition
  non-identifiability at exact rank-1 collapse ($r_{\mathrm{eff}} = 1$).
* `benchmarkFactorLoading`, `benchmarkAssignment`, and exact rank-1 `Fin 2` witness
  `rankOneAllOnes`: joint non-vacuity witnesses linking the Pareto(2) factor TPDM, SymNMF KKT
  convergence, Perron angular collapse, and rank-1 K-means degeneracy.

## Source correspondence

* Section 4.2 (`\label{snmf:spectral}`, Table 3, lines 505–544): `spectralEffectiveRank`,
  `one_le_spectralEffectiveRank`, `spectralEffectiveRank_le_effectiveRank`,
  `effectiveRank_le_sq_spectralEffectiveRank`, `spectralEffectiveRank_le_rank`,
  `spectralGapRatio`, `posConditionNumber`, `topKVarianceFraction`,
  `eigenvalues₀_eq_zero_of_rank_le`, `topKVarianceFraction_eigenvalues₀_eq_one_of_rank_le`,
  `topKVarianceFraction_normEmpiricalTPDM_eq_one`.
* Section 6.2 (`\label{clustering:results}`, `\label{eq:angular_collapse}`, Eq. (14),
  lines 986–1001): `rowLp`, `angularCollapseRatio`, `norm_sq_mul_sin_angle_sq_eq`,
  `sum_norm_rowLp_sq_eq`, `leadingEigenvector`, `angularCollapseRatio_eq_frobeniusNormSq_sub`,
  `angularCollapseRatio_eq_sum_sq_eigenvalues`,
  `angularCollapseRatio_le_sq_spectralEffectiveRank_sub_one`, `monotoneOn_sq_sub_one`,
  `isIrreducible_of_isStrictlyPositive`, `perronVecLp`, `normalizedRowMatrix`,
  `sphericalKmeansObj_normalizedRowMatrix_le_sum_sin_sq`,
  `sphericalKmeansObj_normalizedRowMatrix_eq_zero_of_spectralEffectiveRank_eq_one`.
-/

public section

namespace Papers.arxiv_2607_24518

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ## 1. Spectral Diagnostics on Canonical Hermitian and PSD Spectra -/

section SpectralDiagnostics

/-- Spectral effective rank $r_{\mathrm{eff}} = \mathrm{tr}(S) / \lambda_1$ of a real Hermitian
matrix $S$, using the leading ordered eigenvalue $\lambda_1 = \mathrm{eigenvalues}_0(0)$. -/
noncomputable def spectralEffectiveRank {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) : ℝ :=
  S.trace / hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional formula for `spectralEffectiveRank`. -/
theorem spectralEffectiveRank_def {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.IsHermitian) :
    spectralEffectiveRank S hS = S.trace / hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rfl

/-- The trace of a real Hermitian matrix equals the sum of its decreasingly ordered eigenvalues
`eigenvalues₀`. -/
theorem trace_eq_sum_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    S.trace = ∑ j : Fin (Fintype.card n), hS.eigenvalues₀ j := by
  rw [hS.trace_eq_sum_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine (Equiv.sum_comp e hS.eigenvalues).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact hS.eigenvalues_apply_equivOfCardEq j

/-- The trace of $S^2$ for a real positive-semidefinite matrix equals the sum of squared ordered
eigenvalues $\sum_j \lambda_j^2$. -/
theorem trace_mul_self_eq_sum_sq_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (S * S).trace = ∑ j : Fin (Fintype.card n), (hS.isHermitian.eigenvalues₀ j) ^ 2 := by
  rw [hS.trace_sq_eq_sum_sq_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine (Equiv.sum_comp e (fun i ↦ (hS.isHermitian.eigenvalues i) ^ 2)).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hS.isHermitian.eigenvalues_apply_equivOfCardEq j]

/-- For a real positive-semidefinite matrix with strictly positive trace, the leading ordered
eigenvalue $\lambda_1 = \mathrm{eigenvalues}_0(0)$ is strictly positive. -/
theorem eigenvalues₀_zero_pos_of_trace_pos {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (htr : 0 < S.trace) :
    0 < hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  open scoped Matrix.Norms.L2Operator in
  have hne : S ≠ 0 := by
    rintro rfl
    simp at htr
  rw [← hS.l2_opNorm_eq_eigenvalues₀_zero]
  exact norm_pos_iff.mpr hne

/-- For a real positive-semidefinite matrix with strictly positive trace, the spectral effective
rank satisfies $1 \le r_{\mathrm{eff}}(S)$. -/
theorem one_le_spectralEffectiveRank {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (htr : 0 < S.trace) :
    1 ≤ spectralEffectiveRank S hS.isHermitian := by
  open scoped Matrix.Norms.L2Operator in
  have hlam : 0 < hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    eigenvalues₀_zero_pos_of_trace_pos hS htr
  rw [spectralEffectiveRank_def, one_le_div hlam, ← hS.l2_opNorm_eq_eigenvalues₀_zero]
  exact hS.l2_opNorm_le_trace

/-- For a real positive-semidefinite matrix with strictly positive trace, the spectral effective
rank $\mathrm{tr}(S)/\lambda_1$ is bounded above by the canonical stable effective rank
$\mathrm{tr}(S)^2 / \mathrm{tr}(S^2)$. -/
theorem spectralEffectiveRank_le_effectiveRank {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef) (htr : 0 < S.trace) :
    spectralEffectiveRank S hS.isHermitian ≤ Matrix.effectiveRank S := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨h1, h2, _, _⟩ := hS.spectral_concentration_bounds htr
  have hnorm_pos : 0 < ‖S‖ := by
    rw [hS.l2_opNorm_eq_eigenvalues₀_zero]
    exact eigenvalues₀_zero_pos_of_trace_pos hS htr
  have hratio_pos : 0 < (‖S‖ / S.trace) ^ 2 := sq_pos_of_pos (div_pos hnorm_pos htr)
  have hbeta_pos : 0 < (S * S).trace / S.trace ^ 2 := lt_of_lt_of_le hratio_pos h1
  have hAA_pos : 0 < (S * S).trace := by
    by_contra hle
    push Not at hle
    have hle' : (S * S).trace / S.trace ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
    linarith
  have hinv := one_div_le_one_div_of_le hbeta_pos h2
  have hlhs : 1 / ((S * S).trace / S.trace ^ 2) = Matrix.effectiveRank S := by
    rw [Matrix.effectiveRank_def, one_div_div]
  have hrhs : 1 / (‖S‖ / S.trace) = spectralEffectiveRank S hS.isHermitian := by
    rw [spectralEffectiveRank_def, one_div_div, hS.l2_opNorm_eq_eigenvalues₀_zero]
  linarith [hinv, hlhs, hrhs]

/-- For a real positive-semidefinite matrix with strictly positive trace, the canonical stable
effective rank $\mathrm{tr}(S)^2 / \mathrm{tr}(S^2)$ is bounded above by
$(\mathrm{tr}(S)/\lambda_1)^2$. -/
theorem effectiveRank_le_sq_spectralEffectiveRank {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef) (htr : 0 < S.trace) :
    Matrix.effectiveRank S ≤ (spectralEffectiveRank S hS.isHermitian) ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨h1, _, _, _⟩ := hS.spectral_concentration_bounds htr
  have hnorm_pos : 0 < ‖S‖ := by
    rw [hS.l2_opNorm_eq_eigenvalues₀_zero]
    exact eigenvalues₀_zero_pos_of_trace_pos hS htr
  have hratio_pos : 0 < (‖S‖ / S.trace) ^ 2 := sq_pos_of_pos (div_pos hnorm_pos htr)
  have hinv := one_div_le_one_div_of_le hratio_pos h1
  have hlhs : 1 / ((S * S).trace / S.trace ^ 2) = Matrix.effectiveRank S := by
    rw [Matrix.effectiveRank_def, one_div_div]
  have hrhs : 1 / (‖S‖ / S.trace) ^ 2 = (spectralEffectiveRank S hS.isHermitian) ^ 2 := by
    rw [spectralEffectiveRank_def, hS.l2_opNorm_eq_eigenvalues₀_zero, one_div, ← inv_pow,
      inv_div]
  linarith [hinv, hlhs, hrhs]

/-- For a real positive-semidefinite matrix with strictly positive trace, the spectral effective
rank is bounded above by the matrix rank: $\mathrm{tr}(S)/\lambda_1 \le \mathrm{rank}(S)$. -/
theorem spectralEffectiveRank_le_rank {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (htr : 0 < S.trace) :
    spectralEffectiveRank S hS.isHermitian ≤ (S.rank : ℝ) :=
  (spectralEffectiveRank_le_effectiveRank hS htr).trans hS.effectiveRank_le_rank

/-- Spectral gap ratio $\gamma_k = \lambda_k / \lambda_{k+1}$ between consecutive eigenvalues. -/
noncomputable def spectralGapRatio (lam_upper lam_lower : ℝ) : ℝ :=
  lam_upper / lam_lower

/-- Definitional formula for `spectralGapRatio`. -/
theorem spectralGapRatio_def (lam_upper lam_lower : ℝ) :
    spectralGapRatio lam_upper lam_lower = lam_upper / lam_lower := by
  rfl

/-- Non-negativity of `spectralGapRatio` when both eigenvalues are non-negative. -/
theorem spectralGapRatio_nonneg {lam_upper lam_lower : ℝ} (h1 : 0 ≤ lam_upper)
    (h2 : 0 ≤ lam_lower) :
    0 ≤ spectralGapRatio lam_upper lam_lower :=
  div_nonneg h1 h2

/-- When $0 < \lambda_{\mathrm{lower}} \le \lambda_{\mathrm{upper}}$, the spectral gap ratio is at
least $1$. -/
theorem one_le_spectralGapRatio {lam_upper lam_lower : ℝ} (hpos : 0 < lam_lower)
    (hle : lam_lower ≤ lam_upper) :
    1 ≤ spectralGapRatio lam_upper lam_lower := by
  rw [spectralGapRatio_def, one_le_div hpos]
  exact hle

/-- Condition number $\kappa^+ = \lambda_{\max} / \lambda_{\min}^+$ over strictly positive
eigenvalues. -/
noncomputable def posConditionNumber (lam_max lam_min_pos : ℝ) : ℝ :=
  lam_max / lam_min_pos

/-- Definitional formula for `posConditionNumber`. -/
theorem posConditionNumber_def (lam_max lam_min_pos : ℝ) :
    posConditionNumber lam_max lam_min_pos = lam_max / lam_min_pos := by
  rfl

/-- Non-negativity of `posConditionNumber` when both eigenvalues are non-negative. -/
theorem posConditionNumber_nonneg {lam_max lam_min_pos : ℝ} (h1 : 0 ≤ lam_max)
    (h2 : 0 ≤ lam_min_pos) :
    0 ≤ posConditionNumber lam_max lam_min_pos :=
  div_nonneg h1 h2

/-- When $0 < \lambda_{\min}^+ \le \lambda_{\max}$, the positive condition number is at least
$1$. -/
theorem one_le_posConditionNumber {lam_max lam_min_pos : ℝ} (hpos : 0 < lam_min_pos)
    (hle : lam_min_pos ≤ lam_max) :
    1 ≤ posConditionNumber lam_max lam_min_pos := by
  rw [posConditionNumber_def, one_le_div hpos]
  exact hle

/-- Fraction of total trace variance captured by the leading $k$ eigenvalues of a decreasing
spectrum $\lambda : \mathrm{Fin}\,d \to \mathbb{R}$:
$\%\mathrm{var}_k = (\sum_{j < k} \lambda_j) / (\sum_j \lambda_j)$. -/
noncomputable def topKVarianceFraction {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) : ℝ :=
  (∑ j : Fin d, if j.val < k then lam j else 0) / ∑ j : Fin d, lam j

/-- Definitional formula for `topKVarianceFraction`. -/
theorem topKVarianceFraction_def {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) :
    topKVarianceFraction lam k =
      (∑ j : Fin d, if j.val < k then lam j else 0) / ∑ j : Fin d, lam j := by
  rfl

/-- For any non-negative spectrum, `topKVarianceFraction lam k` is non-negative. -/
theorem topKVarianceFraction_nonneg {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ j, 0 ≤ lam j) (k : ℕ) :
    0 ≤ topKVarianceFraction lam k := by
  rw [topKVarianceFraction_def]
  exact div_nonneg
    (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hlam j; exact le_rfl])
    (Finset.sum_nonneg fun j _ ↦ hlam j)

/-- For any non-negative spectrum, `topKVarianceFraction lam k` is at most $1$. -/
theorem topKVarianceFraction_le_one {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ j, 0 ≤ lam j) (k : ℕ) :
    topKVarianceFraction lam k ≤ 1 := by
  rw [topKVarianceFraction_def]
  refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun j _ ↦ hlam j)
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hlam j

/-- When all eigenvalues at index $j \ge k$ vanish and the total trace is nonzero, the top-$k$
variance fraction equals $1$. -/
theorem topKVarianceFraction_eq_one_of_vanish {d : ℕ} {lam : Fin d → ℝ} {k : ℕ}
    (hvanish : ∀ j : Fin d, k ≤ j.val → lam j = 0) (htr : ∑ j : Fin d, lam j ≠ 0) :
    topKVarianceFraction lam k = 1 := by
  rw [topKVarianceFraction_def]
  have hsum : (∑ j : Fin d, if j.val < k then lam j else 0) = ∑ j : Fin d, lam j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hlt
    · rfl
    · exact (hvanish j (not_lt.mp hlt)).symm
  rw [hsum, div_self htr]

/-- Every ordered eigenvalue of a real positive-semidefinite matrix from index `S.rank` onward
vanishes identically. -/
theorem eigenvalues₀_eq_zero_of_rank_le {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {k : ℕ} (hrank : S.rank ≤ k)
    (j : Fin (Fintype.card n)) (hj : k ≤ j.val) :
    hS.isHermitian.eigenvalues₀ j = 0 :=
  hS.eigenvalues₀_eq_zero_of_rank_le hrank j hj

/-- For a real positive-semidefinite matrix, the top-$k$ eigenvalue variance fraction lies in
$[0, 1]$. -/
theorem topKVarianceFraction_eigenvalues₀_mem_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (k : ℕ) :
    topKVarianceFraction hS.isHermitian.eigenvalues₀ k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨topKVarianceFraction_nonneg (fun j ↦ hS.eigenvalues₀_nonneg j) k,
   topKVarianceFraction_le_one (fun j ↦ hS.eigenvalues₀_nonneg j) k⟩

/-- When a real positive-semidefinite matrix has $\mathrm{rank}(S) \le k$ and $\mathrm{tr}(S) > 0$,
the top-$k$ eigenvalues capture $100\%$ of the trace variance (`topKVarianceFraction = 1`). -/
theorem topKVarianceFraction_eigenvalues₀_eq_one_of_rank_le {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {k : ℕ} (hrank : S.rank ≤ k) (htr : 0 < S.trace) :
    topKVarianceFraction hS.isHermitian.eigenvalues₀ k = 1 := by
  refine topKVarianceFraction_eq_one_of_vanish
    (fun j hj ↦ eigenvalues₀_eq_zero_of_rank_le hS hrank j hj) ?_
  rw [← trace_eq_sum_eigenvalues₀ hS.isHermitian]
  exact htr.ne'

/-- When the factorization rank $k$ meets or exceeds the number of exceedance observations
$n_{\mathrm{exc}} = |m|$, the normalized empirical TPDM captures $100\%$ of trace variance in its
top-$k$ eigenvalues. -/
theorem topKVarianceFraction_normEmpiricalTPDM_eq_one {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty n] [DecidableEq n] {Ω : Matrix m n ℝ} (hdiag : ∀ i, 0 < empiricalTPDM Ω i i)
    {k : ℕ} (hk : Fintype.card m ≤ k) :
    topKVarianceFraction (posSemidef_normEmpiricalTPDM Ω).isHermitian.eigenvalues₀ k = 1 :=
  topKVarianceFraction_eigenvalues₀_eq_one_of_rank_le
    (posSemidef_normEmpiricalTPDM Ω)
    ((normEmpiricalTPDM_rank_le Ω).trans hk)
    (by rw [normEmpiricalTPDM_trace hdiag]; exact Nat.cast_pos.mpr Fintype.card_pos)

end SpectralDiagnostics

/-! ## 2. Angular Collapse Inequality on Arbitrary PSD Matrices -/

section AngularCollapse

/-- Row $i$ of a matrix $S \in \mathbb{R}^{m \times n}$ viewed as a vector in
`EuclideanSpace ℝ n`. -/
def rowLp {m n : Type*} (S : Matrix m n ℝ) (i : m) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun j ↦ S i j)

/-- Definitional formula for `rowLp`. -/
theorem rowLp_def {m n : Type*} (S : Matrix m n ℝ) (i : m) :
    rowLp S i = WithLp.toLp 2 (fun j ↦ S i j) := by
  rfl

/-- Coordinatewise entry formula for `rowLp`. -/
@[simp, grind =]
theorem rowLp_apply {m n : Type*} (S : Matrix m n ℝ) (i : m) (j : n) :
    rowLp S i j = S i j := by
  rfl

/-- Squared Euclidean norm of row $i$ of $S$: $\|\mathrm{rowLp}(S, i)\|_2^2 = \sum_j S_{ij}^2$. -/
theorem norm_rowLp_sq {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (i : m) :
    ‖rowLp S i‖ ^ 2 = ∑ j : n, (S i j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, rowLp_apply]

/-- For a symmetric matrix $S$, row $i$ coincides with column $i$ in `EuclideanSpace ℝ n`. -/
theorem rowLp_eq_colLp_of_isSymm {n : Type*} {S : Matrix n n ℝ} (hS : S.IsSymm) (i : n) :
    rowLp S i = colLp S i := by
  ext j
  rw [rowLp_apply, colLp_apply]
  exact hS.apply j i

/-- Inner product of row $i$ of $S$ with $u$ equals the $i$-th entry of $S u$. -/
theorem inner_rowLp_eq_mulVec {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (i : m)
    (u : EuclideanSpace ℝ n) :
    ⟪rowLp S i, u⟫_ℝ = (S *ᵥ ⇑u) i := by
  rw [PiLp.inner_apply, Matrix.mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, rowLp_apply]
  ring

/-- Norm-weighted mean-square sine ratio
$\frac{\sum_i \|s_i\|_2^2 \sin^2 \theta_i}{\sum_i \|s_i\|_2^2}$ measuring angular dispersion of
the rows $s_i$ of $S$ around a direction $u$, using `InnerProductGeometry.angle`. -/
noncomputable def angularCollapseRatio {n : Type*} [Fintype n] (S : Matrix n n ℝ)
    (u : EuclideanSpace ℝ n) : ℝ :=
  (∑ i : n, ‖rowLp S i‖ ^ 2 * (Real.sin (InnerProductGeometry.angle (rowLp S i) u)) ^ 2) /
    ∑ i : n, ‖rowLp S i‖ ^ 2

/-- Definitional formula for `angularCollapseRatio`. -/
theorem angularCollapseRatio_def {n : Type*} [Fintype n] (S : Matrix n n ℝ)
    (u : EuclideanSpace ℝ n) :
    angularCollapseRatio S u =
      (∑ i : n, ‖rowLp S i‖ ^ 2 * (Real.sin (InnerProductGeometry.angle (rowLp S i) u)) ^ 2) /
        ∑ i : n, ‖rowLp S i‖ ^ 2 := by
  rfl

/-- The angular collapse ratio is always non-negative. -/
theorem angularCollapseRatio_nonneg {n : Type*} [Fintype n] (S : Matrix n n ℝ)
    (u : EuclideanSpace ℝ n) :
    0 ≤ angularCollapseRatio S u := by
  rw [angularCollapseRatio_def]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Projection-orthogonal identity for any unit direction $\|u\|_2 = 1$:
$\|x\|_2^2 \sin^2 \angle(x, u) = \|x\|_2^2 - \langle x, u \rangle^2$ (including $x = 0$). -/
theorem norm_sq_mul_sin_angle_sq_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : V) {u : V} (hu : ‖u‖ = 1) :
    ‖x‖ ^ 2 * (Real.sin (InnerProductGeometry.angle x u)) ^ 2 = ‖x‖ ^ 2 - ⟪x, u⟫_ℝ ^ 2 := by
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm x u
  rw [hu, mul_one, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, one_pow,
    mul_one] at hsin
  have hcs := abs_real_inner_le_norm x u
  rw [hu, mul_one] at hcs
  have hnonneg : 0 ≤ ‖x‖ ^ 2 - ⟪x, u⟫_ℝ * ⟪x, u⟫_ℝ := by
    nlinarith [sq_abs ⟪x, u⟫_ℝ, abs_nonneg ⟪x, u⟫_ℝ]
  have hsq : (Real.sin (InnerProductGeometry.angle x u) * ‖x‖) ^ 2 =
      (√(‖x‖ ^ 2 - ⟪x, u⟫_ℝ * ⟪x, u⟫_ℝ)) ^ 2 := by
    rw [hsin]
  rw [Real.sq_sqrt hnonneg] at hsq
  calc ‖x‖ ^ 2 * (Real.sin (InnerProductGeometry.angle x u)) ^ 2
      = (Real.sin (InnerProductGeometry.angle x u) * ‖x‖) ^ 2 := by ring
    _ = ‖x‖ ^ 2 - ⟪x, u⟫_ℝ * ⟪x, u⟫_ℝ := hsq
    _ = ‖x‖ ^ 2 - ⟪x, u⟫_ℝ ^ 2 := by ring

/-- The sum of squared Euclidean row norms of any matrix equals its squared Frobenius norm. -/
theorem sum_norm_rowLp_sq_eq {m n : Type*} [Fintype m] [Fintype n] (S : Matrix m n ℝ) :
    ∑ i : m, ‖rowLp S i‖ ^ 2 = ‖S‖ ^ 2 := by
  simp_rw [norm_rowLp_sq]
  rw [frobeniusNormSq_eq_sum_sq]

/-- For a symmetric matrix $S$, the sum of squared Euclidean row norms equals $\mathrm{tr}(S^2)$. -/
theorem sum_norm_rowLp_sq_eq_trace_mul_self {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) :
    ∑ i : n, ‖rowLp S i‖ ^ 2 = (S * S).trace := by
  rw [sum_norm_rowLp_sq_eq, frobeniusNormSq_eq_trace_transpose_mul, hS.eq]

/-- Canonical unit leading eigenvector of a real positive-semidefinite matrix, selected from
`hS.isHermitian.eigenvectorBasis` at the index corresponding to
$\lambda_1 = \mathrm{eigenvalues}_0(0)$. -/
noncomputable def leadingEigenvector {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.PosSemidef) : EuclideanSpace ℝ n :=
  hS.isHermitian.eigenvectorBasis
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩)

/-- Definitional formula for `leadingEigenvector`. -/
theorem leadingEigenvector_def {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.PosSemidef) :
    leadingEigenvector S hS =
      hS.isHermitian.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩) := by
  rfl

/-- The canonical leading eigenvector has unit Euclidean norm. -/
theorem norm_leadingEigenvector_eq_one {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.PosSemidef) :
    ‖leadingEigenvector S hS‖ = 1 := by
  rw [leadingEigenvector_def]
  exact hS.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one _

/-- The canonical leading eigenvector satisfies $S u_1 = \lambda_1 u_1$ with
$\lambda_1 = \mathrm{eigenvalues}_0(0)$. -/
theorem mulVec_leadingEigenvector {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : S.PosSemidef) :
    S *ᵥ ⇑(leadingEigenvector S hS) =
      hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • ⇑(leadingEigenvector S hS) := by
  rw [leadingEigenvector_def, hS.isHermitian.mulVec_eigenvectorBasis,
    hS.isHermitian.eigenvalues_apply_equivOfCardEq]

private theorem sum_inner_rowLp_sq_eq {n : Type*} [Fintype n] (S : Matrix n n ℝ)
    {u : EuclideanSpace ℝ n} (hu_norm : ‖u‖ = 1) {lam : ℝ} (hu_eig : S *ᵥ ⇑u = lam • ⇑u) :
    ∑ i : n, ⟪rowLp S i, u⟫_ℝ ^ 2 = lam ^ 2 := by
  have hu_sq : ∑ i : n, (u i) ^ 2 = 1 := by
    have hnorm : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hnorm
    rw [← hnorm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  calc ∑ i : n, ⟪rowLp S i, u⟫_ℝ ^ 2
      = ∑ i : n, (lam * u i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_rowLp_eq_mulVec, hu_eig, Pi.smul_apply, smul_eq_mul]
    _ = lam ^ 2 * ∑ i : n, (u i) ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
    _ = lam ^ 2 := by rw [hu_sq, mul_one]

/-- Exact Frobenius spectral identity for the angular collapse ratio around any unit leading
eigenvector $u$ of a PSD matrix $S$:
$\frac{\sum_i \|s_i\|_2^2 \sin^2 \theta_i}{\sum_i \|s_i\|_2^2} =
\frac{\|S\|_F^2 - \lambda_1^2}{\|S\|_F^2}$. -/
theorem angularCollapseRatio_eq_frobeniusNormSq_sub {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef) {u : EuclideanSpace ℝ n}
    (hu_norm : ‖u‖ = 1)
    (hu_eig : S *ᵥ ⇑u = hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • ⇑u) :
    angularCollapseRatio S u =
      (‖S‖ ^ 2 - (hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) ^ 2) / ‖S‖ ^ 2 := by
  rw [angularCollapseRatio_def]
  simp_rw [norm_sq_mul_sin_angle_sq_eq _ hu_norm]
  rw [Finset.sum_sub_distrib, sum_norm_rowLp_sq_eq, sum_inner_rowLp_sq_eq S hu_norm hu_eig]

/-- Exact eigenvalue-sum identity for the angular collapse ratio around any unit leading
eigenvector $u$ of a PSD matrix $S$:
$\frac{\sum_i \|s_i\|_2^2 \sin^2 \theta_i}{\sum_i \|s_i\|_2^2} =
\frac{\sum_{j \ne 0} \lambda_j^2}{\sum_j \lambda_j^2}$. -/
theorem angularCollapseRatio_eq_sum_sq_eigenvalues {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef) {u : EuclideanSpace ℝ n}
    (hu_norm : ‖u‖ = 1)
    (hu_eig : S *ᵥ ⇑u = hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • ⇑u) :
    angularCollapseRatio S u =
      (∑ j : Fin (Fintype.card n),
          if j.val ≠ 0 then (hS.isHermitian.eigenvalues₀ j) ^ 2 else 0) /
        ∑ j : Fin (Fintype.card n), (hS.isHermitian.eigenvalues₀ j) ^ 2 := by
  rw [angularCollapseRatio_eq_frobeniusNormSq_sub hS hu_norm hu_eig]
  have hsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hF : ‖S‖ ^ 2 = ∑ j : Fin (Fintype.card n), (hS.isHermitian.eigenvalues₀ j) ^ 2 := by
    rw [frobeniusNormSq_eq_trace_transpose_mul, hsymm.eq,
      trace_mul_self_eq_sum_sq_eigenvalues₀ hS]
  let j₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  have hnum :
      (∑ j : Fin (Fintype.card n), (hS.isHermitian.eigenvalues₀ j) ^ 2) -
          (hS.isHermitian.eigenvalues₀ j₀) ^ 2 =
        ∑ j : Fin (Fintype.card n),
          if j.val ≠ 0 then (hS.isHermitian.eigenvalues₀ j) ^ 2 else 0 := by
    have herase := Finset.add_sum_erase Finset.univ
      (fun j : Fin (Fintype.card n) ↦ (hS.isHermitian.eigenvalues₀ j) ^ 2)
      (Finset.mem_univ j₀)
    have hite :
        (∑ j ∈ Finset.univ.erase j₀, (hS.isHermitian.eigenvalues₀ j) ^ 2) =
          ∑ j : Fin (Fintype.card n),
            if j.val ≠ 0 then (hS.isHermitian.eigenvalues₀ j) ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_univ, and_true,
        true_and, j₀]
      exact not_congr Fin.ext_iff
    linarith [herase, hite]
  rw [hF, hnum]

private theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j) :
    (∑ j ∈ s, (f j) ^ 2) ≤ (∑ j ∈ s, f j) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j₀ t hj₀ ih =>
    have hj₀_nn : 0 ≤ f j₀ := hf j₀ (Finset.mem_insert_self j₀ t)
    have ht_nn : ∀ j ∈ t, 0 ≤ f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_nn : 0 ≤ ∑ j ∈ t, f j := Finset.sum_nonneg ht_nn
    rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀]
    have hih := ih ht_nn
    nlinarith [mul_nonneg hj₀_nn hsum_nn]

/-- Effective-rank angular collapse inequality (Eq. (14)): for any positive-semidefinite matrix
$S$ with $\mathrm{tr}(S) > 0$ and any unit leading eigenvector $u$ with eigenvalue
$\lambda_1 = \mathrm{eigenvalues}_0(0)$,
$\frac{\sum_i \|s_i\|_2^2 \sin^2 \theta_i}{\sum_i \|s_i\|_2^2} \le (r_{\mathrm{eff}} - 1)^2$. -/
theorem angularCollapseRatio_le_sq_spectralEffectiveRank_sub_one {n : Type*} [Fintype n]
    [Nonempty n] [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef) (htr : 0 < S.trace)
    {u : EuclideanSpace ℝ n} (hu_norm : ‖u‖ = 1)
    (hu_eig : S *ᵥ ⇑u = hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • ⇑u) :
    angularCollapseRatio S u ≤ (spectralEffectiveRank S hS.isHermitian - 1) ^ 2 := by
  rw [angularCollapseRatio_eq_sum_sq_eigenvalues hS hu_norm hu_eig]
  let j₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  let lam₁ : ℝ := hS.isHermitian.eigenvalues₀ j₀
  have hlam₁_pos : 0 < lam₁ := eigenvalues₀_zero_pos_of_trace_pos hS htr
  have hsq_pos : 0 < lam₁ ^ 2 := sq_pos_of_pos hlam₁_pos
  have hdenom_ge :
      lam₁ ^ 2 ≤ ∑ j : Fin (Fintype.card n), (hS.isHermitian.eigenvalues₀ j) ^ 2 := by
    change (hS.isHermitian.eigenvalues₀ j₀) ^ 2 ≤
      ∑ j : Fin (Fintype.card n), (hS.isHermitian.eigenvalues₀ j) ^ 2
    exact Finset.single_le_sum (f := fun j ↦ (hS.isHermitian.eigenvalues₀ j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
  have hnum_nn :
      0 ≤ ∑ j : Fin (Fintype.card n),
        if j.val ≠ 0 then (hS.isHermitian.eigenvalues₀ j) ^ 2 else 0 :=
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
  have htail_sq_eq :
      (∑ j : Fin (Fintype.card n),
          if j.val ≠ 0 then (hS.isHermitian.eigenvalues₀ j) ^ 2 else 0) =
        ∑ j : Fin (Fintype.card n),
          (if j.val ≠ 0 then hS.isHermitian.eigenvalues₀ j else 0) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have htail_sum_eq :
      (∑ j : Fin (Fintype.card n),
          if j.val ≠ 0 then hS.isHermitian.eigenvalues₀ j else 0) =
        lam₁ * (spectralEffectiveRank S hS.isHermitian - 1) := by
    have herase := Finset.add_sum_erase Finset.univ hS.isHermitian.eigenvalues₀
      (Finset.mem_univ j₀)
    have hite :
        (∑ j ∈ Finset.univ.erase j₀, hS.isHermitian.eigenvalues₀ j) =
          ∑ j : Fin (Fintype.card n),
            if j.val ≠ 0 then hS.isHermitian.eigenvalues₀ j else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_univ, and_true,
        true_and, j₀]
      exact not_congr Fin.ext_iff
    have htr_sum : S.trace = ∑ j : Fin (Fintype.card n), hS.isHermitian.eigenvalues₀ j :=
      trace_eq_sum_eigenvalues₀ hS.isHermitian
    rw [spectralEffectiveRank_def, mul_sub, mul_one, mul_div_cancel₀ _ hlam₁_pos.ne', htr_sum]
    linarith [herase, hite]
  have hnum_le :
      (∑ j : Fin (Fintype.card n),
          if j.val ≠ 0 then (hS.isHermitian.eigenvalues₀ j) ^ 2 else 0) ≤
        lam₁ ^ 2 * (spectralEffectiveRank S hS.isHermitian - 1) ^ 2 := by
    rw [htail_sq_eq]
    have h1 := sum_sq_le_sq_sum_of_nonneg (Finset.univ : Finset (Fin (Fintype.card n)))
      (f := fun j ↦ if j.val ≠ 0 then hS.isHermitian.eigenvalues₀ j else 0) fun j _ ↦ by
        split_ifs
        · exact hS.eigenvalues₀_nonneg j
        · exact le_rfl
    rw [htail_sum_eq, mul_pow] at h1
    exact h1
  calc (∑ j : Fin (Fintype.card n),
          if j.val ≠ 0 then (hS.isHermitian.eigenvalues₀ j) ^ 2 else 0) /
          ∑ j : Fin (Fintype.card n), (hS.isHermitian.eigenvalues₀ j) ^ 2
      ≤ (∑ j : Fin (Fintype.card n),
          if j.val ≠ 0 then (hS.isHermitian.eigenvalues₀ j) ^ 2 else 0) / lam₁ ^ 2 :=
        div_le_div_of_nonneg_left hnum_nn hsq_pos hdenom_ge
    _ ≤ (lam₁ ^ 2 * (spectralEffectiveRank S hS.isHermitian - 1) ^ 2) / lam₁ ^ 2 :=
        div_le_div_of_nonneg_right hnum_le hsq_pos.le
    _ = (spectralEffectiveRank S hS.isHermitian - 1) ^ 2 :=
        mul_div_cancel_left₀ _ hsq_pos.ne'

/-- Specialization of Eq. (14) to the canonical leading eigenvector `leadingEigenvector S hS`. -/
theorem angularCollapseRatio_leadingEigenvector_le {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef) (htr : 0 < S.trace) :
    angularCollapseRatio S (leadingEigenvector S hS) ≤
      (spectralEffectiveRank S hS.isHermitian - 1) ^ 2 :=
  angularCollapseRatio_le_sq_spectralEffectiveRank_sub_one hS htr
    (norm_leadingEigenvector_eq_one S hS) (mulVec_leadingEigenvector S hS)

/-- The upper bound $r \mapsto (r - 1)^2$ in Eq. (14) is monotone increasing on $[1, \infty)$. -/
theorem monotoneOn_sq_sub_one :
    MonotoneOn (fun r : ℝ ↦ (r - 1) ^ 2) (Set.Ici 1) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  nlinarith

end AngularCollapse

/-! ## 3. Perron–Frobenius Specialization and Hard Spherical K-Means Degeneracy -/

section PerronAndSphericalKMeans

/-- Every entrywise strictly positive square real matrix is irreducible. -/
theorem isIrreducible_of_isStrictlyPositive {n : Type*} {S : Matrix n n ℝ}
    (hS : S.IsStrictlyPositive) :
    S.IsIrreducible := by
  let : Quiver n := S.toQuiver
  refine ⟨fun i j ↦ (Matrix.isStrictlyPositive_iff.mp hS i j).le, fun i j ↦ ?_⟩
  exact ⟨Quiver.Path.nil.cons (PLift.up (Matrix.isStrictlyPositive_iff.mp hS i j)),
    Nat.zero_lt_one⟩

/-- Canonical $L^2$-unit right Perron vector `Matrix.perronVec S` embedded in
`EuclideanSpace ℝ n`. -/
noncomputable def perronVecLp {n : Type*} [Fintype n] (S : Matrix n n ℝ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (Matrix.perronVec S)

/-- Definitional formula for `perronVecLp`. -/
theorem perronVecLp_def {n : Type*} [Fintype n] (S : Matrix n n ℝ) :
    perronVecLp S = WithLp.toLp 2 (Matrix.perronVec S) := by
  rfl

/-- Coordinatewise entry formula for `perronVecLp`. -/
@[simp, grind =]
theorem perronVecLp_apply {n : Type*} [Fintype n] (S : Matrix n n ℝ) (i : n) :
    perronVecLp S i = Matrix.perronVec S i := by
  rfl

/-- For an irreducible matrix on a nonempty finite index type, `perronVecLp S` has unit Euclidean
norm. -/
theorem norm_perronVecLp_eq_one {n : Type*} [Fintype n] [Nonempty n] {S : Matrix n n ℝ}
    (hS : S.IsIrreducible) :
    ‖perronVecLp S‖ = 1 := by
  have hsq : ‖perronVecLp S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hdot := Matrix.perronVec_dotProduct_self hS
    rw [dotProduct] at hdot
    refine Eq.trans ?_ hdot
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, perronVecLp_apply, sq]
  nlinarith [norm_nonneg (perronVecLp S)]

/-- For an irreducible matrix, every coordinate of `perronVecLp S` is strictly positive. -/
theorem perronVecLp_pos {n : Type*} [Fintype n] {S : Matrix n n ℝ} (hS : S.IsIrreducible)
    (i : n) :
    0 < perronVecLp S i := by
  rw [perronVecLp_apply]
  exact Matrix.perronVec_pos hS i

/-- For an entrywise non-negative Hermitian matrix on a nonempty finite index type,
`Matrix.perronRoot S` equals the leading ordered eigenvalue $\mathrm{eigenvalues}_0(0)$. -/
theorem perronRoot_eq_eigenvalues₀_zero {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsHermitian) (hnn : S.IsEntrywiseNonneg) :
    Matrix.perronRoot S = hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  (hS.eigenvalues₀_zero_eq_perronRoot (Matrix.isEntrywiseNonneg_iff.mp hnn)).symm

/-- For an irreducible Hermitian matrix, `perronVecLp S` is an eigenvector for the leading ordered
eigenvalue $\mathrm{eigenvalues}_0(0)$. -/
theorem mulVec_perronVecLp {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS_herm : S.IsHermitian) (hS_irr : S.IsIrreducible) :
    S *ᵥ ⇑(perronVecLp S) =
      hS_herm.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • ⇑(perronVecLp S) := by
  rw [← perronRoot_eq_eigenvalues₀_zero hS_herm (Matrix.isEntrywiseNonneg_iff.mpr hS_irr.nonneg),
    perronVecLp_def]
  exact Matrix.mulVec_perronVec hS_irr

private lemma exists_pos_of_path_pos {n : Type*} {S : Matrix n n ℝ} {i j : n}
    (p : @Quiver.Path n S.toQuiver i j) :
    0 < @Quiver.Path.length n S.toQuiver i j p → ∃ v : n, 0 < S i v := by
  let : Quiver n := S.toQuiver
  induction p with
  | nil => intro hp; exact absurd hp (Nat.lt_irrefl 0)
  | @cons b c q e ih =>
    intro _
    cases q with
    | nil => exact ⟨c, e.down⟩
    | cons q' e' => exact ih (Nat.zero_lt_succ _)

private lemma exists_pos_entry_in_row_of_isIrreducible {n : Type*} {S : Matrix n n ℝ}
    (hS : S.IsIrreducible) (i : n) : ∃ j : n, 0 < S i j := by
  obtain ⟨p, hp⟩ := hS.connected i i
  exact exists_pos_of_path_pos p hp

/-- Every row of an irreducible real matrix is nonzero. -/
theorem rowLp_ne_zero_of_isIrreducible {n : Type*} {S : Matrix n n ℝ} (hS : S.IsIrreducible)
    (i : n) :
    rowLp S i ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_pos_entry_in_row_of_isIrreducible hS i
  intro h0
  have hj0 : rowLp S i j = 0 := by rw [h0]; simp
  rw [rowLp_apply] at hj0
  exact hj.ne' hj0

/-- Every row of an irreducible real matrix has strictly positive inner product with the Perron
eigenvector `perronVecLp S`. -/
theorem inner_rowLp_perronVecLp_pos {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsIrreducible) (i : n) :
    0 < ⟪rowLp S i, perronVecLp S⟫_ℝ := by
  obtain ⟨j₀, hj₀⟩ := exists_pos_entry_in_row_of_isIrreducible hS i
  rw [inner_rowLp_eq_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · exact mul_nonneg (hS.nonneg i j) (perronVecLp_pos hS j).le
  · exact mul_pos hj₀ (perronVecLp_pos hS j₀)

/-- Every irreducible real matrix on a nonempty finite type has strictly positive Perron root. -/
theorem perronRoot_pos_of_isIrreducible {n : Type*} [Fintype n] [Nonempty n] {S : Matrix n n ℝ}
    (hS : S.IsIrreducible) :
    0 < Matrix.perronRoot S := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hpos := inner_rowLp_perronVecLp_pos hS i₀
  rw [inner_rowLp_eq_mulVec, perronVecLp_def, Matrix.mulVec_perronVec hS] at hpos
  change 0 < Matrix.perronRoot S * Matrix.perronVec S i₀ at hpos
  exact (mul_pos_iff_of_pos_right (Matrix.perronVec_pos hS i₀)).mp hpos

/-- Every irreducible real positive-semidefinite matrix on a nonempty finite type has strictly
positive trace. -/
theorem trace_pos_of_posSemidef_of_isIrreducible {n : Type*} [Fintype n] [Nonempty n]
    {S : Matrix n n ℝ} (hS_psd : S.PosSemidef) (hS_irr : S.IsIrreducible) :
    0 < S.trace := by
  classical
  rw [trace_eq_sum_eigenvalues₀ hS_psd.isHermitian]
  let j₀ : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  have hle :
      hS_psd.isHermitian.eigenvalues₀ j₀ ≤
        ∑ j : Fin (Fintype.card n), hS_psd.isHermitian.eigenvalues₀ j :=
    Finset.single_le_sum (fun j _ ↦ hS_psd.eigenvalues₀_nonneg j) (Finset.mem_univ j₀)
  have hj₀ : 0 < hS_psd.isHermitian.eigenvalues₀ j₀ := by
    rw [← perronRoot_eq_eigenvalues₀_zero hS_psd.isHermitian
      (Matrix.isEntrywiseNonneg_iff.mpr hS_irr.nonneg)]
    exact perronRoot_pos_of_isIrreducible hS_irr
  exact lt_of_lt_of_le hj₀ hle

/-- Every row of an irreducible real matrix forms an acute angle ($\cos \theta_i > 0$) with
`perronVecLp S`. -/
theorem cos_angle_rowLp_perronVecLp_pos {n : Type*} [Fintype n] [Nonempty n]
    {S : Matrix n n ℝ} (hS : S.IsIrreducible) (i : n) :
    0 < Real.cos (InnerProductGeometry.angle (rowLp S i) (perronVecLp S)) := by
  rw [InnerProductGeometry.cos_angle]
  exact div_pos (inner_rowLp_perronVecLp_pos hS i)
    (mul_pos (norm_pos_iff.mpr (rowLp_ne_zero_of_isIrreducible hS i))
      (by rw [norm_perronVecLp_eq_one hS]; exact one_pos))

/-- Eq. (14) specialized to the unique strictly positive Perron eigenvector `perronVecLp S` for any
irreducible positive-semidefinite matrix $S$. -/
theorem angularCollapseRatio_perronVecLp_le {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS_psd : S.PosSemidef) (hS_irr : S.IsIrreducible) :
    angularCollapseRatio S (perronVecLp S) ≤
      (spectralEffectiveRank S hS_psd.isHermitian - 1) ^ 2 :=
  angularCollapseRatio_le_sq_spectralEffectiveRank_sub_one hS_psd
    (trace_pos_of_posSemidef_of_isIrreducible hS_psd hS_irr)
    (norm_perronVecLp_eq_one hS_irr)
    (mulVec_perronVecLp hS_psd.isHermitian hS_irr)

/-- Row-normalized matrix $\tilde{X} \in \mathbb{R}^{n \times n}$ whose $i$-th column equals the
unit-normalized row $\mathrm{rowLp}(S, i) / \|\mathrm{rowLp}(S, i)\|_2$ of $S$ (matching the
column-oriented data convention of `ClusteringEquivalences`). -/
noncomputable def normalizedRowMatrix {n : Type*} [Fintype n] (S : Matrix n n ℝ) :
    Matrix n n ℝ :=
  Matrix.of fun r i ↦ ‖rowLp S i‖⁻¹ * S i r

/-- Definitional formula for `normalizedRowMatrix`. -/
theorem normalizedRowMatrix_def {n : Type*} [Fintype n] (S : Matrix n n ℝ) :
    normalizedRowMatrix S = Matrix.of fun r i ↦ ‖rowLp S i‖⁻¹ * S i r := by
  rfl

/-- Pointwise entry formula for `normalizedRowMatrix`. -/
@[simp, grind =]
theorem normalizedRowMatrix_apply {n : Type*} [Fintype n] (S : Matrix n n ℝ) (r i : n) :
    normalizedRowMatrix S r i = ‖rowLp S i‖⁻¹ * S i r := by
  rfl

/-- Column $i$ of `normalizedRowMatrix S` equals `‖rowLp S i‖⁻¹ • rowLp S i`. -/
theorem colLp_normalizedRowMatrix {n : Type*} [Fintype n] (S : Matrix n n ℝ) (i : n) :
    colLp (normalizedRowMatrix S) i = ‖rowLp S i‖⁻¹ • rowLp S i := by
  ext r
  rw [colLp_apply, normalizedRowMatrix_apply, PiLp.smul_apply, smul_eq_mul, rowLp_apply]

/-- When row $i$ of $S$ is nonzero, column $i$ of `normalizedRowMatrix S` has unit Euclidean
norm. -/
theorem norm_colLp_normalizedRowMatrix_eq_one {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    {i : n} (hrow : rowLp S i ≠ 0) :
    ‖colLp (normalizedRowMatrix S) i‖ = 1 := by
  rw [colLp_normalizedRowMatrix, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hrow)]

/-- For any unit-column data matrix $X$ and any binary assignment matrix $B$, the spherical K-means
objective $S_K(X, B)$ is non-negative. -/
theorem sphericalKmeansObj_nonneg_of_unit_cols {m n K : Type*} [Fintype m] [Fintype n] [Fintype K]
    {X : Matrix m n ℝ} (hX : ∀ i : n, ‖colLp X i‖ = 1) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) :
    0 ≤ sphericalKmeansObj X B := by
  rw [hB.sphericalKmeansObj_eq_card_sub_sum_norm X, sub_nonneg, ← hB.sum_clusterCard_eq_card]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [clusterSumLp_def, clusterCard_def]
  refine (norm_sum_le Finset.univ (fun i : n ↦ B i k • colLp X i)).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (Matrix.isEntrywiseNonneg_iff.mp hB.isEntrywiseNonneg i k),
    hX i, mul_one]

/-- Quantitative near-rank-1 spherical K-means upper bound: whenever every row $s_i$ of $S$ lies
in the positive half-space $\langle s_i, u \rangle \ge 0$ of a unit direction $u$, the spherical
K-means objective on the normalized rows of $S$ satisfies
$S_K(\tilde{X}, B) \le \sum_i \sin^2 \angle(s_i, u)$ for *every* binary assignment matrix $B$ and
*every* cluster index type $K$. -/
theorem sphericalKmeansObj_normalizedRowMatrix_le_sum_sin_sq {n K : Type*} [Fintype n] [Fintype K]
    {S : Matrix n n ℝ} {u : EuclideanSpace ℝ n} (hu_norm : ‖u‖ = 1)
    (hinner : ∀ i : n, 0 ≤ ⟪rowLp S i, u⟫_ℝ) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) :
    sphericalKmeansObj (normalizedRowMatrix S) B ≤
      ∑ i : n, (Real.sin (InnerProductGeometry.angle (rowLp S i) u)) ^ 2 := by
  let c : K → EuclideanSpace ℝ n := fun _ ↦ u
  have hc_norm : ∀ k : K, ‖c k‖ = 1 := fun _ ↦ hu_norm
  have hle_joint :
      sphericalKmeansObj (normalizedRowMatrix S) B ≤
        sphericalKmeansJointObj (normalizedRowMatrix S) B c := by
    rw [hB.sphericalKmeansObj_eq_card_sub_sum_norm (normalizedRowMatrix S)]
    exact (hB.sphericalKmeansJointObj_eq_and_le (normalizedRowMatrix S) c).2 hc_norm
  have hjoint_eq :
      sphericalKmeansJointObj (normalizedRowMatrix S) B c =
        ∑ i : n, (1 - ⟪colLp (normalizedRowMatrix S) i, u⟫_ℝ) := by
    rw [sphericalKmeansJointObj_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [c]
    rw [← Finset.sum_mul, hB.row_sum_eq_one i, one_mul]
  refine hle_joint.trans (hjoint_eq.le.trans (Finset.sum_le_sum fun i _ ↦ ?_))
  have hcos : ⟪colLp (normalizedRowMatrix S) i, u⟫_ℝ =
      Real.cos (InnerProductGeometry.angle (rowLp S i) u) := by
    rw [colLp_normalizedRowMatrix, real_inner_smul_left, InnerProductGeometry.cos_angle,
      hu_norm, mul_one, div_eq_inv_mul]
  rw [hcos]
  have hcos_nn : 0 ≤ Real.cos (InnerProductGeometry.angle (rowLp S i) u) := by
    rw [InnerProductGeometry.cos_angle]
    exact div_nonneg (hinner i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcos_le : Real.cos (InnerProductGeometry.angle (rowLp S i) u) ≤ 1 :=
    Real.cos_le_one _
  rw [Real.sin_sq]
  nlinarith

/-- Perron-vector spherical K-means upper bound: for any irreducible square real matrix $S$,
every binary assignment matrix $B$ over any cluster type $K$ satisfies
$S_K(\tilde{X}, B) \le \sum_i \sin^2 \angle(s_i, v_{\mathrm{PF}})$. -/
theorem sphericalKmeansObj_normalizedRowMatrix_le_perronVecLp {n K : Type*} [Fintype n]
    [Nonempty n] [Fintype K] {S : Matrix n n ℝ} (hS : S.IsIrreducible) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) :
    sphericalKmeansObj (normalizedRowMatrix S) B ≤
      ∑ i : n, (Real.sin (InnerProductGeometry.angle (rowLp S i) (perronVecLp S))) ^ 2 :=
  sphericalKmeansObj_normalizedRowMatrix_le_sum_sin_sq
    (norm_perronVecLp_eq_one hS)
    (fun i ↦ (inner_rowLp_perronVecLp_pos hS i).le)
    hB

/-- For a unit-diagonal irreducible positive-semidefinite matrix $S$, the spherical K-means
objective on its normalized rows is bounded above for *every* partition $B$ and *every* $K$ by
$\|S\|_F^2 (r_{\mathrm{eff}}(S) - 1)^2$. -/
theorem sphericalKmeansObj_normalizedRowMatrix_le_of_unit_diag {n K : Type*} [Fintype n]
    [Nonempty n] [DecidableEq n] [Fintype K] {S : Matrix n n ℝ} (hS_psd : S.PosSemidef)
    (hS_irr : S.IsIrreducible) (hdiag : ∀ i : n, S i i = 1) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) :
    sphericalKmeansObj (normalizedRowMatrix S) B ≤
      ‖S‖ ^ 2 * (spectralEffectiveRank S hS_psd.isHermitian - 1) ^ 2 := by
  have hsum_sin :
      (∑ i : n, (Real.sin (InnerProductGeometry.angle (rowLp S i) (perronVecLp S))) ^ 2) ≤
        ∑ i : n, ‖rowLp S i‖ ^ 2 *
          (Real.sin (InnerProductGeometry.angle (rowLp S i) (perronVecLp S))) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : (1 : ℝ) ≤ ‖rowLp S i‖ ^ 2 := by
      rw [norm_rowLp_sq]
      calc (1 : ℝ) = (S i i) ^ 2 := by rw [hdiag i, one_pow]
        _ ≤ ∑ j : n, (S i j) ^ 2 := Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact le_mul_of_one_le_left (sq_nonneg _) h1
  have hF_nn : 0 ≤ ‖S‖ ^ 2 := sq_nonneg _
  have hcollapse :
      (∑ i : n, ‖rowLp S i‖ ^ 2 *
          (Real.sin (InnerProductGeometry.angle (rowLp S i) (perronVecLp S))) ^ 2) =
        ‖S‖ ^ 2 * angularCollapseRatio S (perronVecLp S) := by
    rw [angularCollapseRatio_def, sum_norm_rowLp_sq_eq]
    have hne : ‖S‖ ^ 2 ≠ 0 := by
      rw [← sum_norm_rowLp_sq_eq]
      obtain ⟨i₀⟩ := ‹Nonempty n›
      have hpos : 0 < ∑ i : n, ‖rowLp S i‖ ^ 2 :=
        Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (norm_pos_iff.mpr
          (rowLp_ne_zero_of_isIrreducible hS_irr i))) Finset.univ_nonempty
      exact hpos.ne'
    rw [mul_div_cancel₀ _ hne]
  exact (sphericalKmeansObj_normalizedRowMatrix_le_perronVecLp hS_irr hB).trans
    (hsum_sin.trans (hcollapse ▸ mul_le_mul_of_nonneg_left
      (angularCollapseRatio_perronVecLp_le hS_psd hS_irr) hF_nn))

/-- Exact rank-1 collapse ($r_{\mathrm{eff}} = 1$): for an irreducible PSD matrix with
`spectralEffectiveRank = 1`, the angular collapse ratio around `perronVecLp S` vanishes
identically. -/
theorem angularCollapseRatio_eq_zero_of_spectralEffectiveRank_eq_one {n : Type*} [Fintype n]
    [Nonempty n] [DecidableEq n] {S : Matrix n n ℝ} (hS_psd : S.PosSemidef)
    (hS_irr : S.IsIrreducible) (hrank1 : spectralEffectiveRank S hS_psd.isHermitian = 1) :
    angularCollapseRatio S (perronVecLp S) = 0 := by
  have hle := angularCollapseRatio_perronVecLp_le hS_psd hS_irr
  rw [hrank1, sub_self, zero_pow two_ne_zero] at hle
  exact le_antisymm hle (angularCollapseRatio_nonneg S (perronVecLp S))

/-- Exact rank-1 row alignment: whenever an irreducible matrix $S$ satisfies
`angularCollapseRatio S (perronVecLp S) = 0`, every normalized row of $S$ equals `perronVecLp S`. -/
theorem colLp_normalizedRowMatrix_eq_perronVecLp_of_angularCollapseRatio_eq_zero {n : Type*}
    [Fintype n] [Nonempty n] {S : Matrix n n ℝ} (hS_irr : S.IsIrreducible)
    (hcol : angularCollapseRatio S (perronVecLp S) = 0) (i : n) :
    colLp (normalizedRowMatrix S) i = perronVecLp S := by
  have hdenom_pos : 0 < ∑ j : n, ‖rowLp S j‖ ^ 2 :=
    Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (norm_pos_iff.mpr
      (rowLp_ne_zero_of_isIrreducible hS_irr j))) Finset.univ_nonempty
  rw [angularCollapseRatio_def, div_eq_zero_iff] at hcol
  have hnum0 :
      ∑ j : n, ‖rowLp S j‖ ^ 2 *
        (Real.sin (InnerProductGeometry.angle (rowLp S j) (perronVecLp S))) ^ 2 = 0 :=
    hcol.resolve_right hdenom_pos.ne'
  have hterm0 :
      ‖rowLp S i‖ ^ 2 *
        (Real.sin (InnerProductGeometry.angle (rowLp S i) (perronVecLp S))) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp
      hnum0 i (Finset.mem_univ i)
  rw [norm_sq_mul_sin_angle_sq_eq _ (norm_perronVecLp_eq_one hS_irr), sub_eq_zero] at hterm0
  have hinner_pos : 0 < ⟪rowLp S i, perronVecLp S⟫_ℝ := inner_rowLp_perronVecLp_pos hS_irr i
  have hrow_pos : 0 < ‖rowLp S i‖ := norm_pos_iff.mpr (rowLp_ne_zero_of_isIrreducible hS_irr i)
  have hinner_eq : ⟪rowLp S i, perronVecLp S⟫_ℝ = ‖rowLp S i‖ := by
    nlinarith [hterm0, hinner_pos, hrow_pos]
  have hdiff_sq : ‖colLp (normalizedRowMatrix S) i - perronVecLp S‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real,
      norm_colLp_normalizedRowMatrix_eq_one (rowLp_ne_zero_of_isIrreducible hS_irr i),
      norm_perronVecLp_eq_one hS_irr, colLp_normalizedRowMatrix, real_inner_smul_left, hinner_eq,
      inv_mul_cancel₀ hrow_pos.ne']
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

/-- Exact rank-1 row alignment from `spectralEffectiveRank S hS_psd.isHermitian = 1`. -/
theorem colLp_normalizedRowMatrix_eq_perronVecLp_of_spectralEffectiveRank_eq_one {n : Type*}
    [Fintype n] [Nonempty n] [DecidableEq n] {S : Matrix n n ℝ} (hS_psd : S.PosSemidef)
    (hS_irr : S.IsIrreducible) (hrank1 : spectralEffectiveRank S hS_psd.isHermitian = 1)
    (i : n) :
    colLp (normalizedRowMatrix S) i = perronVecLp S :=
  colLp_normalizedRowMatrix_eq_perronVecLp_of_angularCollapseRatio_eq_zero hS_irr
    (angularCollapseRatio_eq_zero_of_spectralEffectiveRank_eq_one hS_psd hS_irr hrank1) i

/-- Complete partition non-identifiability under exact angular collapse: whenever an irreducible
matrix $S$ satisfies `angularCollapseRatio S (perronVecLp S) = 0`, the spherical K-means
objective $S_K(\tilde{X}, B)$ vanishes identically for *every* binary assignment matrix $B$ and
*every* cluster type $K$. -/
theorem sphericalKmeansObj_normalizedRowMatrix_eq_zero_of_angularCollapseRatio_eq_zero
    {n K : Type*} [Fintype n] [Nonempty n] [Fintype K] {S : Matrix n n ℝ}
    (hS_irr : S.IsIrreducible) (hcol : angularCollapseRatio S (perronVecLp S) = 0)
    {B : Matrix n K ℝ} (hB : IsBinaryAssignmentMatrix B) :
    sphericalKmeansObj (normalizedRowMatrix S) B = 0 := by
  rw [hB.sphericalKmeansObj_eq_card_sub_sum_norm (normalizedRowMatrix S)]
  have hsum_k :
      (∑ k : K, ‖clusterSumLp (normalizedRowMatrix S) B k‖) = (Fintype.card n : ℝ) := by
    calc (∑ k : K, ‖clusterSumLp (normalizedRowMatrix S) B k‖)
        = ∑ k : K, ‖clusterCard B k • perronVecLp S‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [clusterSumLp_def, clusterCard_def, Finset.sum_smul]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [colLp_normalizedRowMatrix_eq_perronVecLp_of_angularCollapseRatio_eq_zero
              hS_irr hcol i]
      _ = ∑ k : K, clusterCard B k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hB.clusterCard_nonneg k),
              norm_perronVecLp_eq_one hS_irr, mul_one]
      _ = (Fintype.card n : ℝ) := hB.sum_clusterCard_eq_card
  rw [hsum_k, sub_self]

/-- Complete partition non-identifiability at exact rank-1 collapse ($r_{\mathrm{eff}} = 1$): for
every irreducible positive-semidefinite matrix $S$ with `spectralEffectiveRank S _ = 1`,
`sphericalKmeansObj (normalizedRowMatrix S) B = 0` for *every* binary assignment matrix $B$ and
*every* cluster type $K$. -/
theorem sphericalKmeansObj_normalizedRowMatrix_eq_zero_of_spectralEffectiveRank_eq_one
    {n K : Type*} [Fintype n] [Nonempty n] [DecidableEq n] [Fintype K] {S : Matrix n n ℝ}
    (hS_psd : S.PosSemidef) (hS_irr : S.IsIrreducible)
    (hrank1 : spectralEffectiveRank S hS_psd.isHermitian = 1) {B : Matrix n K ℝ}
    (hB : IsBinaryAssignmentMatrix B) :
    sphericalKmeansObj (normalizedRowMatrix S) B = 0 :=
  sphericalKmeansObj_normalizedRowMatrix_eq_zero_of_angularCollapseRatio_eq_zero hS_irr
    (angularCollapseRatio_eq_zero_of_spectralEffectiveRank_eq_one hS_psd hS_irr hrank1) hB

end PerronAndSphericalKMeans

/-! ## 4. Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete $2 \times 2$ strictly positive factor loading matrix
$A = \begin{pmatrix} 3/5 & 4/5 \\ 4/5 & 3/5 \end{pmatrix}$ with unit-norm rows and full rank,
serving as a non-degenerate witness linking the Pareto(2) factor TPDM, SymNMF KKT convergence, and
the Perron–Frobenius angular-collapse inequality. -/
noncomputable def benchmarkFactorLoading : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 / 5 : ℝ), (4 / 5 : ℝ); (4 / 5 : ℝ), (3 / 5 : ℝ)]

/-- Definitional formula for `benchmarkFactorLoading`. -/
theorem benchmarkFactorLoading_def :
    benchmarkFactorLoading = !![(3 / 5 : ℝ), (4 / 5 : ℝ); (4 / 5 : ℝ), (3 / 5 : ℝ)] := by
  rfl

/-- Strict entrywise positivity of `benchmarkFactorLoading`. -/
theorem isStrictlyPositive_benchmarkFactorLoading :
    benchmarkFactorLoading.IsStrictlyPositive := by
  rw [Matrix.isStrictlyPositive_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [benchmarkFactorLoading_def]

/-- Entrywise non-negativity of `benchmarkFactorLoading`. -/
theorem isEntrywiseNonneg_benchmarkFactorLoading :
    benchmarkFactorLoading.IsEntrywiseNonneg :=
  isEntrywiseNonneg_of_isStrictlyPositive isStrictlyPositive_benchmarkFactorLoading

/-- Every column of `benchmarkFactorLoading` contains a strictly positive entry. -/
theorem benchmarkFactorLoading_col_pos (j : Fin 2) :
    ∃ i : Fin 2, 0 < benchmarkFactorLoading i j :=
  ⟨j, Matrix.isStrictlyPositive_iff.mp isStrictlyPositive_benchmarkFactorLoading j j⟩

/-- Every row of `benchmarkFactorLoading` contains a strictly positive entry. -/
theorem benchmarkFactorLoading_row_pos (i : Fin 2) :
    ∃ j : Fin 2, 0 < benchmarkFactorLoading i j :=
  ⟨i, Matrix.isStrictlyPositive_iff.mp isStrictlyPositive_benchmarkFactorLoading i i⟩

/-- Diagonal entries of $A A^\top$ for `benchmarkFactorLoading` equal $1$. -/
theorem benchmarkFactorLoading_mul_transpose_diag (i : Fin 2) :
    (benchmarkFactorLoading * benchmarkFactorLoadingᵀ) i i = 1 := by
  fin_cases i <;>
    simp [benchmarkFactorLoading_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Exact Pareto(2) factor-model TPDM identity for `benchmarkFactorLoading`. -/
theorem benchmarkFactorLoading_tpdm_two :
    tpdm (factorAngularMeasure benchmarkFactorLoading 2) =
      benchmarkFactorLoading * benchmarkFactorLoadingᵀ :=
  tpdm_factorAngularMeasure_two benchmarkFactorLoading

/-- Unit-diagonal normalization leaves the Pareto(2) factor TPDM of `benchmarkFactorLoading`
invariant and equal to $A A^\top$. -/
theorem unitDiagNormalize_benchmarkFactorLoading_tpdm :
    unitDiagNormalize (tpdm (factorAngularMeasure benchmarkFactorLoading 2)) =
      benchmarkFactorLoading * benchmarkFactorLoadingᵀ := by
  rw [benchmarkFactorLoading_tpdm_two]
  ext i j
  rw [unitDiagNormalize_apply, benchmarkFactorLoading_mul_transpose_diag i,
    benchmarkFactorLoading_mul_transpose_diag j]
  norm_num

/-- Explicit entry values of $S = A A^\top$ for `benchmarkFactorLoading`. -/
private theorem benchmarkFactorLoading_mul_transpose_eq :
    benchmarkFactorLoading * benchmarkFactorLoadingᵀ =
      !![(1 : ℝ), (24 / 25 : ℝ); (24 / 25 : ℝ), (1 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [benchmarkFactorLoading_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Concrete $4 \times 2$ balanced binary cluster assignment matrix assigning observations
$\{0, 1\}$ to cluster $0$ and $\{2, 3\}$ to cluster $1$. -/
def benchmarkAssignment : Matrix (Fin 4) (Fin 2) ℝ :=
  assignmentMatrix fun i : Fin 4 ↦ if i.val < 2 then 0 else 1

/-- Definitional formula for `benchmarkAssignment`. -/
theorem benchmarkAssignment_def :
    benchmarkAssignment = assignmentMatrix fun i : Fin 4 ↦ if i.val < 2 then 0 else 1 := by
  rfl

/-- `benchmarkAssignment` is a valid binary cluster assignment matrix. -/
theorem isBinaryAssignmentMatrix_benchmarkAssignment :
    IsBinaryAssignmentMatrix benchmarkAssignment := by
  rw [benchmarkAssignment_def]
  exact isBinaryAssignmentMatrix_assignmentMatrix _

/-- Both clusters of `benchmarkAssignment` have cardinality $2$. -/
theorem clusterCard_benchmarkAssignment (k : Fin 2) :
    clusterCard benchmarkAssignment k = 2 := by
  rw [clusterCard_def, Fin.sum_univ_four, benchmarkAssignment_def]
  fin_cases k <;> simp <;> norm_num

/-- Both clusters of `benchmarkAssignment` are non-empty. -/
theorem clusterCard_benchmarkAssignment_pos (k : Fin 2) :
    0 < clusterCard benchmarkAssignment k := by
  rw [clusterCard_benchmarkAssignment]
  norm_num

/-- Orthonormality and non-negativity of the assignment factor $L = B D^{-1/2}$ of
`benchmarkAssignment`. -/
theorem assignmentFactor_benchmarkAssignment_orthonormal :
    (assignmentFactor benchmarkAssignment).IsEntrywiseNonneg ∧
      (assignmentFactor benchmarkAssignment)ᵀ * assignmentFactor benchmarkAssignment = 1 :=
  ⟨isBinaryAssignmentMatrix_benchmarkAssignment.isEntrywiseNonneg_assignmentFactor,
    isBinaryAssignmentMatrix_benchmarkAssignment.assignmentFactor_transpose_mul_self
      clusterCard_benchmarkAssignment_pos⟩

/-- Joint intended-domain witness combining the Pareto(2) factor TPDM, unit-diagonal normalization,
positive definiteness, irreducibility, strict effective-rank separation $1 < r_{\mathrm{eff}} < 2$,
SymNMF KKT stationarity, unified three-criterion convergence, and Perron angular-collapse bound. -/
theorem spectralCollapse_benchmarkFactorLoading :
    let S := unitDiagNormalize (tpdm (factorAngularMeasure benchmarkFactorLoading 2))
    ∃ (hS_pd : S.PosDef),
      S = benchmarkFactorLoading * benchmarkFactorLoadingᵀ ∧
      S.IsStrictlyPositive ∧
      S.IsIrreducible ∧
      (∀ i : Fin 2, S i i = 1) ∧
      S.trace = 2 ∧
      hS_pd.posSemidef.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (49 / 25 : ℝ) ∧
      spectralEffectiveRank S hS_pd.posSemidef.isHermitian = (50 / 49 : ℝ) ∧
      1 < spectralEffectiveRank S hS_pd.posSemidef.isHermitian ∧
      spectralEffectiveRank S hS_pd.posSemidef.isHermitian < 2 ∧
      IsSymnmfKKT S benchmarkFactorLoading ∧
      SymnmfConverged S benchmarkFactorLoading 0 1 (1 / 10) (1 / 10000) (1 / 100000) ∧
      angularCollapseRatio S (perronVecLp S) ≤
        (spectralEffectiveRank S hS_pd.posSemidef.isHermitian - 1) ^ 2 := by
  dsimp only
  set S := unitDiagNormalize (tpdm (factorAngularMeasure benchmarkFactorLoading 2))
  have hS_eq : S = benchmarkFactorLoading * benchmarkFactorLoadingᵀ :=
    unitDiagNormalize_benchmarkFactorLoading_tpdm
  have hS_entries : S = !![(1 : ℝ), (24 / 25 : ℝ); (24 / 25 : ℝ), (1 : ℝ)] :=
    hS_eq.trans benchmarkFactorLoading_mul_transpose_eq
  have hS_pos : S.IsStrictlyPositive := by
    rw [Matrix.isStrictlyPositive_iff, hS_entries]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hS_irr : S.IsIrreducible := isIrreducible_of_isStrictlyPositive hS_pos
  have hS_symm : S.IsSymm := by
    rw [hS_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hS_herm : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS_symm
  have hS_pd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_
    have hq : star x ⬝ᵥ S *ᵥ x =
        (1 / 25 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + (24 / 25 : ℝ) * (x 0 + x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, hS_entries]
      norm_num
      ring
    have hx01 : x 0 ^ 2 + x 1 ^ 2 > 0 := by
      by_contra hle
      push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> [exact hx0; exact hx1])
    rw [hq]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hS_psd : S.PosSemidef := hS_pd.posSemidef
  have hdiag : ∀ i : Fin 2, S i i = 1 := fun i ↦ by
    rw [hS_eq, benchmarkFactorLoading_mul_transpose_diag]
  have htr : S.trace = 2 := by
    rw [trace_eq_card_of_unit_diag S hdiag]
    norm_num
  have hlam : hS_psd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (49 / 25 : ℝ) := by
    let v : Fin 2 → ℝ := ![1, 1]
    have hv_nn : (0 : Fin 2 → ℝ) ≤ v := fun i ↦ by fin_cases i <;> norm_num [v]
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0
      norm_num [v] at this
    have hv_eig : S *ᵥ v = (49 / 25 : ℝ) • v := by
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hS_entries, v] <;> norm_num
    have hroot : (49 / 25 : ℝ) = Matrix.perronRoot S :=
      Matrix.eigenvalue_eq_perronRoot_of_nonneg hS_irr hv_nn hv_ne hv_eig
    rw [← perronRoot_eq_eigenvalues₀_zero hS_psd.isHermitian
      (isEntrywiseNonneg_of_isStrictlyPositive hS_pos), hroot]
  have hreff : spectralEffectiveRank S hS_psd.isHermitian = (50 / 49 : ℝ) := by
    rw [spectralEffectiveRank_def, htr, hlam]
    norm_num
  have hS_ne : S ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    rw [hdiag 0] at this
    norm_num at this
  refine ⟨hS_pd, hS_eq, hS_pos, hS_irr, hdiag, htr, hlam, hreff, by rw [hreff]; norm_num,
    by rw [hreff]; norm_num,
    isSymnmfKKT_of_exact_factorization hS_eq isEntrywiseNonneg_benchmarkFactorLoading,
    symnmfConverged_of_exact_factorization hS_eq isEntrywiseNonneg_benchmarkFactorLoading hS_ne
      le_rfl one_pos (by norm_num) (by norm_num) (by norm_num),
    angularCollapseRatio_perronVecLp_le hS_psd hS_irr⟩

/-- Every row of `benchmarkFactorLoading` has unit Euclidean norm. -/
theorem norm_rowLp_benchmarkFactorLoading_eq_one (i : Fin 2) :
    ‖rowLp benchmarkFactorLoading i‖ = 1 := by
  have hsq : ‖rowLp benchmarkFactorLoading i‖ ^ 2 = 1 := by
    rw [norm_rowLp_sq, Fin.sum_univ_two]
    fin_cases i <;> simp [benchmarkFactorLoading_def] <;> norm_num
  nlinarith [norm_nonneg (rowLp benchmarkFactorLoading i)]

/-- `benchmarkFactorLoading` has full rank $2$. -/
theorem benchmarkFactorLoading_rank : benchmarkFactorLoading.rank = 2 := by
  obtain ⟨hS_pd, hS_eq, _⟩ := spectralCollapse_benchmarkFactorLoading
  have hS_rank : (unitDiagNormalize (tpdm (factorAngularMeasure benchmarkFactorLoading 2))).rank =
      2 := by
    rw [hS_pd.isHermitian.rank_eq_card_non_zero_eigs]
    have hpos := hS_pd.isHermitian.posDef_iff_eigenvalues_pos.mp hS_pd
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ hS_pd.isHermitian.eigenvalues i ≠ 0) =
        Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      exact iff_true_intro (hpos i).ne'
    rw [Fintype.card_subtype, hfilt, Finset.card_univ, Fintype.card_fin]
  rw [hS_eq] at hS_rank
  have hle1 : (benchmarkFactorLoading * benchmarkFactorLoadingᵀ).rank ≤
      benchmarkFactorLoading.rank := Matrix.rank_mul_le_left _ _
  have hle2 : benchmarkFactorLoading.rank ≤ 2 := by
    simpa [Fintype.card_fin] using Matrix.rank_le_card_height benchmarkFactorLoading
  omega

/-- Exact rank-1 all-ones $2 \times 2$ symmetric matrix $S_1 = \mathbf{1}\mathbf{1}^\top$,
witnessing exact spectral collapse ($r_{\mathrm{eff}} = 1$) and complete spherical K-means
non-identifiability across arbitrary binary assignments and arbitrary cluster counts $K$. -/
def rankOneAllOnes : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional formula for `rankOneAllOnes`. -/
theorem rankOneAllOnes_def : rankOneAllOnes = Matrix.of fun _ _ ↦ (1 : ℝ) := by
  rfl

/-- Pointwise entry formula for `rankOneAllOnes`. -/
@[simp, grind =]
theorem rankOneAllOnes_apply (i j : Fin 2) : rankOneAllOnes i j = 1 := by
  rfl

/-- Strict entrywise positivity of `rankOneAllOnes`. -/
theorem isStrictlyPositive_rankOneAllOnes : rankOneAllOnes.IsStrictlyPositive := by
  rw [Matrix.isStrictlyPositive_iff]
  intro _ _
  norm_num

/-- Irreducibility of `rankOneAllOnes`. -/
theorem isIrreducible_rankOneAllOnes : rankOneAllOnes.IsIrreducible :=
  isIrreducible_of_isStrictlyPositive isStrictlyPositive_rankOneAllOnes

/-- Positive semidefiniteness of `rankOneAllOnes`. -/
theorem posSemidef_rankOneAllOnes : rankOneAllOnes.PosSemidef := by
  have hsymm : rankOneAllOnes.IsSymm := by
    ext i j
    simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x ↦ ?_
  have hq : star x ⬝ᵥ rankOneAllOnes *ᵥ x = (x 0 + x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, rankOneAllOnes_apply]
    ring
  rw [hq]
  exact sq_nonneg _

/-- Exact rank-1 witness theorem: `rankOneAllOnes` is entrywise positive, irreducible, and
positive semidefinite, satisfies `spectralEffectiveRank = 1` and `angularCollapseRatio = 0`, and
forces `sphericalKmeansObj (normalizedRowMatrix rankOneAllOnes) B = 0` for *every* binary
assignment matrix $B$ and *every* cluster index type $K$. -/
theorem exactRankOne_spectralCollapse_fin_two {K : Type*} [Fintype K]
    (B : Matrix (Fin 2) K ℝ) (hB : IsBinaryAssignmentMatrix B) :
    rankOneAllOnes.PosSemidef ∧
      rankOneAllOnes.IsStrictlyPositive ∧
      rankOneAllOnes.IsIrreducible ∧
      spectralEffectiveRank rankOneAllOnes posSemidef_rankOneAllOnes.isHermitian = 1 ∧
      angularCollapseRatio rankOneAllOnes (perronVecLp rankOneAllOnes) = 0 ∧
      sphericalKmeansObj (normalizedRowMatrix rankOneAllOnes) B = 0 := by
  have hpsd := posSemidef_rankOneAllOnes
  have hpos := isStrictlyPositive_rankOneAllOnes
  have hirr := isIrreducible_rankOneAllOnes
  have htr : rankOneAllOnes.trace = 2 := by
    simp [Matrix.trace]
  have hlam : hpsd.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 2 := by
    let v : Fin 2 → ℝ := ![1, 1]
    have hv_nn : (0 : Fin 2 → ℝ) ≤ v := fun i ↦ by fin_cases i <;> norm_num [v]
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0
      norm_num [v] at this
    have hv_eig : rankOneAllOnes *ᵥ v = (2 : ℝ) • v := by
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, v] <;> norm_num
    have hroot : (2 : ℝ) = Matrix.perronRoot rankOneAllOnes :=
      Matrix.eigenvalue_eq_perronRoot_of_nonneg hirr hv_nn hv_ne hv_eig
    rw [← perronRoot_eq_eigenvalues₀_zero hpsd.isHermitian
      (isEntrywiseNonneg_of_isStrictlyPositive hpos), hroot]
  have hreff : spectralEffectiveRank rankOneAllOnes hpsd.isHermitian = 1 := by
    rw [spectralEffectiveRank_def, htr, hlam]
    norm_num
  exact ⟨hpsd, hpos, hirr, hreff,
    angularCollapseRatio_eq_zero_of_spectralEffectiveRank_eq_one hpsd hirr hreff,
    sphericalKmeansObj_normalizedRowMatrix_eq_zero_of_spectralEffectiveRank_eq_one hpsd hirr hreff
      hB⟩

end Witnesses

end Papers.arxiv_2607_24518
