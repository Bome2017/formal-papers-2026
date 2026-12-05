module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30300.DescentDichotomy
public import PaperLib.Optimization.FirstOrder.KantorovichRate

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Convergence of Minimal Selection Descent, Active-Set Identification, and PDECO Reduced QP

Convergence analysis of minimal selection descent (MSD), finite-length trajectory bounds, local
strict-complementarity geometry, absorption on the optimal face, finite active-set identification,
Kantorovich linear rate, and PDECO reduced QP from Section 5.2, Appendix B.3.4, and Section 6.2
of Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon (`arXiv:2610.30300`).

## Main declarations

- Spectral ratio: `minPosEigenvalue`, `maxPosEigenvalue`, `condRatio`,
  `eq_pos_eigenvalue_bounds_of_posSemidef`, `posSemidef_steepestDescent_kantorovich_condRatio`.
- Finite-length convergence: `tendsto_quadFun_msdIter_of_optimal`, `norm_msdNext_sub_le`,
  `lem_finite_length`.
- Identification & Kantorovich rate: `activeSet_eq_equicorrelationSet_iff_satisfiesSCC`,
  `lem_localization`, `quadFun_sub_eq_compressedHessian_of_mem_face`, `face_growth`,
  `lem_absorbing`, `prop_identification`, `thm_descent_convergence`.
- PDECO reduced QP: `ocDiscreteObj`, `ocReducedHessian`, `ocReducedLinear`, `boxConstraintMat`,
  `boxBoundVec`, `ocDiscrete_eq_ocReduced`, `posDef_ocReducedHessian`,
  `hasLinearIndependentRows_box_of_mem`, `midpoint_mem_qpPolyhedron_box`,
  `pdeco_reduced_qp_convergence`.

## Source correspondence

Read against `sections/` (`3_main-results_III.tex` lines 53–80,
`B_appendix_proofs.tex` lines 828–910, `4_numerics.tex` lines 121–158):
- `\label{lem:finite_length}`, `\label{eq:finite_length}`: `norm_msdNext_sub_le`,
  `lem_finite_length`.
- `\label{lem:localization}`,
  `\label{prop:identification}`: `lem_localization`, `quadFun_sub_eq_compressedHessian_of_mem_face`,
  `face_growth`, `lem_absorbing`, `prop_identification`.
- `\label{thm:descent_convergence}`, `\label{eq:descent_rate}`:
  `thm_descent_convergence`.
- `\label{subsec:num_pde_oc}`, `\label{eq:oc_reduced}`:
  `ocDiscreteObj`, `ocReducedHessian`, `ocReducedLinear`, `boxConstraintMat`, `boxBoundVec`,
  `ocDiscrete_eq_ocReduced`, `posDef_ocReducedHessian`, `hasLinearIndependentRows_box_of_mem`,
  `midpoint_mem_qpPolyhedron_box`, `pdeco_reduced_qp_convergence`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace Metric Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Pointwise
open scoped RealInnerProductSpace Topology

/-! ### Private helpers -/

private lemma msdIter_add {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c x₀ : EuclideanSpace ℝ (Fin n)) (K k : ℕ) :
    msdIter Q A b c x₀ (K + k) = msdIter Q A b c (msdIter Q A b c x₀ K) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, msdIter_succ, ih, msdIter_succ]

private lemma inner_transpose_submatrix_conv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (s : EuclideanSpace ℝ J) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪(submatrixRows A J)ᵀ.toEuclideanLin s, v⟫_ℝ = ⟪s, (submatrixRows A J).toEuclideanLin v⟫_ℝ := by
  have hadj : LinearMap.adjoint (submatrixRows A J).toEuclideanLin =
      (submatrixRows A J)ᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← hadj, LinearMap.adjoint_inner_left]

private lemma abs_mulVec_apply_le_opNormMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) : |(M *ᵥ v.ofLp) i| ≤ opNormMat M * ‖v‖ := by
  have h1 : |(M.toEuclideanLin v).ofLp i| ≤ ‖M.toEuclideanLin v‖ := by
    simpa [toEuclideanLin_apply_coord] using PiLp.norm_apply_le (M.toEuclideanLin v) i
  exact h1.trans (norm_toEuclideanLin_le_opNormMat M v)

private lemma exists_pos_slack_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ qpPolyhedron A b) :
    ∃ s₀ > 0, ∀ i ∉ equicorrelationSet A b x, s₀ ≤ b i - (A *ᵥ x.ofLp) i := by
  classical
  let inactive := Finset.univ \ equicorrelationSet A b x
  by_cases hne : inactive.Nonempty
  · exact ⟨inactive.inf' hne fun i ↦ b i - (A *ᵥ x.ofLp) i,
      (Finset.lt_inf'_iff hne).mpr fun i hi ↦ sub_pos.mpr
        (lt_of_mem_qpPolyhedron_of_notMem_equicorrelationSet hx (Finset.mem_sdiff.mp hi).2),
      fun i hi ↦ Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun i hi ↦
      absurd (hne ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩) (Finset.notMem_empty i)⟩

private lemma half_slack_of_norm_sub_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {xSol x : EuclideanSpace ℝ (Fin n)} {Js : Finset (Fin m)} {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hs₀_le : ∀ i ∉ Js, s₀ ≤ b i - (A *ᵥ xSol.ofLp) i)
    (hnorm : ‖x - xSol‖ ≤ s₀ / (2 * (opNormMat A + 1))) :
    ∀ i ∉ Js, s₀ / 2 ≤ b i - (A *ᵥ x.ofLp) i := fun i hi ↦ by
  have hA1 : 0 < opNormMat A + 1 := by linarith [opNormMat_nonneg A]
  have hdiff := (le_abs_self _).trans (abs_mulVec_apply_le_opNormMat A (x - xSol) i)
  rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply] at hdiff
  have hbound : opNormMat A * ‖x - xSol‖ ≤ s₀ / 2 := calc
    opNormMat A * ‖x - xSol‖ ≤ opNormMat A * (s₀ / (2 * (opNormMat A + 1))) :=
      mul_le_mul_of_nonneg_left hnorm (opNormMat_nonneg A)
    _ = (opNormMat A / (opNormMat A + 1)) * (s₀ / 2) := by field_simp [hA1.ne']
    _ ≤ 1 * (s₀ / 2) :=
      mul_le_mul_of_nonneg_right ((div_le_one hA1).mpr (by linarith)) (by positivity)
    _ = s₀ / 2 := one_mul _
  linarith [hs₀_le i hi]

private lemma neg_quadGrad_eq_transpose_submatrix_of_scc {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c xSol : EuclideanSpace ℝ (Fin n)}
    (hQ : Q.PosSemidef) (hxSol : IsQPOptimal Q A b c xSol) {pSol : Fin m → ℝ}
    (hpSol : IsLINNLSSolution Q A b c xSol pSol)
    (hscc : activeSet pSol = equicorrelationSet A b xSol) :
    -quadGrad Q c xSol = (submatrixRows A (equicorrelationSet A b xSol))ᵀ.toEuclideanLin
      (WithLp.toLp 2 fun j : equicorrelationSet A b xSol ↦ pSol j.1) := by
  have hxSol_feas := (isQPOptimal_iff.mp hxSol).1
  have hdSol := (slowDirection_eq_zero_iff_isQPOptimal hQ hxSol_feas).mpr hxSol
  have hpSol' := isLINNLSSolution_iff.mp hpSol
  have h0 : -Aᵀ.toEuclideanLin (WithLp.toLp 2 pSol) - quadGrad Q c xSol = 0 :=
    (slowDirection_eq_of_isNNLSSolution hxSol_feas hpSol'.1).symm.trans hdSol
  have heq : -quadGrad Q c xSol = Aᵀ.toEuclideanLin (WithLp.toLp 2 pSol) := by
    rw [← add_zero (Aᵀ.toEuclideanLin (WithLp.toLp 2 pSol)), ← h0]; abel
  rw [heq]
  exact transpose_toEuclideanLin_eq_submatrixRows A (equicorrelationSet A b xSol) pSol
    fun i hi ↦ eq_zero_of_notMem_activeSet
      (isNNLSFeasible_iff.mp (isNNLSSolution_iff.mp hpSol'.1).1).1 (hscc ▸ hi)

private lemma norm_sq_eq_starProjection_add_sub {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n)) :
    ‖e‖ ^ 2 = ‖S.starProjection e‖ ^ 2 + ‖e - S.starProjection e‖ ^ 2 := by
  have horth : ⟪S.starProjection e, e - S.starProjection e⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' S _).1 (Submodule.sub_starProjection_mem_orthogonal e)
      _ (Submodule.starProjection_apply_mem S e)
  conv_lhs => rw [show e = S.starProjection e + (e - S.starProjection e) by abel]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

private lemma hermitian_eigenvector_toEuclideanLin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hH : M.IsHermitian) (i : Fin n) :
    M.toEuclideanLin (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  simpa [toEuclideanLin_apply_coord] using hH.mulVec_eigenvectorBasis i

/-! ### Spectral condition number API -/

section SpectralConditionNumber

/-- Smallest positive eigenvalue of a real Hermitian matrix `M` (defaulting to `1` when `M` is not
Hermitian or has no positive eigenvalue). -/
def minPosEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hH : M.IsHermitian then
    if hs : (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i).Nonempty then
      (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i).inf' hs hH.eigenvalues
    else 1
  else 1

theorem minPosEigenvalue_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    minPosEigenvalue M = if hH : M.IsHermitian then
      if hs : (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i).Nonempty then
        (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i).inf' hs hH.eigenvalues
      else 1 else 1 := by rfl

/-- Largest positive eigenvalue of a real Hermitian matrix `M` (defaulting to `1` when `M` is not
Hermitian or has no positive eigenvalue). -/
def maxPosEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hH : M.IsHermitian then
    if hs : (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i).Nonempty then
      (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i).sup' hs hH.eigenvalues
    else 1
  else 1

theorem maxPosEigenvalue_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    maxPosEigenvalue M = if hH : M.IsHermitian then
      if hs : (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i).Nonempty then
        (Finset.univ.filter fun i : Fin n ↦ 0 < hH.eigenvalues i).sup' hs hH.eigenvalues
      else 1 else 1 := by rfl

/-- Spectral condition ratio `maxPosEigenvalue M / minPosEigenvalue M` of `M`. -/
def condRatio {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  maxPosEigenvalue M / minPosEigenvalue M

theorem condRatio_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    condRatio M = maxPosEigenvalue M / minPosEigenvalue M := by rfl

theorem minPosEigenvalue_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 < minPosEigenvalue M := by
  rw [minPosEigenvalue_def]; split_ifs with hH hs
  · exact (Finset.lt_inf'_iff hs).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  · exact zero_lt_one
  · exact zero_lt_one

theorem minPosEigenvalue_le_maxPosEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    minPosEigenvalue M ≤ maxPosEigenvalue M := by
  rw [minPosEigenvalue_def, maxPosEigenvalue_def]; split_ifs with hH hs
  · obtain ⟨i₀, hi₀⟩ := hs
    exact (Finset.inf'_le hH.eigenvalues hi₀).trans (Finset.le_sup' hH.eigenvalues hi₀)
  · exact le_rfl
  · exact le_rfl

theorem one_le_condRatio {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 1 ≤ condRatio M := by
  rw [condRatio_def, one_le_div (minPosEigenvalue_pos M)]
  exact minPosEigenvalue_le_maxPosEigenvalue M

private lemma exists_pos_eigenvalue_index_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hne : M ≠ 0) :
    (Finset.univ.filter fun i : Fin n ↦ 0 < hM.1.eigenvalues i).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ i : Fin n, hM.1.eigenvalues i = 0 := fun i ↦ le_antisymm
    (not_lt.mp fun hlt ↦
      absurd (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) (Finset.notMem_empty i))
    (hM.eigenvalues_nonneg i)
  apply hne; apply Matrix.toEuclideanLin.injective; rw [map_zero]; ext1 v
  rw [LinearMap.zero_apply]; apply hM.1.eigenvectorBasis.repr.injective; ext i
  rw [map_zero, PiLp.zero_apply, OrthonormalBasis.repr_apply_apply,
    isSymm_toEuclideanLin (Matrix.isHermitian_iff_isSymm.mp hM.1),
    hermitian_eigenvector_toEuclideanLin, hzero i, zero_smul, inner_zero_left]

private lemma exists_eigenvalue_index_of_eigenvector {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hH : M.IsHermitian) {μ : ℝ} {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0)
    (hMw : M.toEuclideanLin w = μ • w) : ∃ i : Fin n, hH.eigenvalues i = μ := by
  let b := hH.eigenvectorBasis
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ⟪b i, w⟫_ℝ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hw (b.repr.injective (by
      ext i; simpa [b, OrthonormalBasis.repr_apply_apply] using hall i))
  refine ⟨i, mul_right_cancel₀ hi ?_⟩
  calc hH.eigenvalues i * ⟪b i, w⟫_ℝ
      = ⟪M.toEuclideanLin (b i), w⟫_ℝ := by
          rw [hermitian_eigenvector_toEuclideanLin, inner_smul_left, conj_trivial]
    _ = ⟪b i, M.toEuclideanLin w⟫_ℝ :=
          (isSymm_toEuclideanLin (Matrix.isHermitian_iff_isSymm.mp hH) (b i) w).symm
    _ = μ * ⟪b i, w⟫_ℝ := by rw [hMw, inner_smul_right]

/-- Any extreme positive eigenvalue pair `(lamMin, lamMax)` as in
`Optimization.exists_pos_eigenvalue_bounds_of_posSemidef` coincides with
`(minPosEigenvalue M, maxPosEigenvalue M)` and determines `condRatio M = lamMax / lamMin`. -/
theorem eq_pos_eigenvalue_bounds_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hne : M ≠ 0) {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (hu : ∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ M.toEuclideanLin u = lamMin • u)
    (hv : ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ M.toEuclideanLin v = lamMax • v)
    (hbounds : ∀ u ∈ LinearMap.range M.toEuclideanLin,
      lamMin * ‖u‖ ^ 2 ≤ ⟪u, M.toEuclideanLin u⟫_ℝ ∧
        ⟪u, M.toEuclideanLin u⟫_ℝ ≤ lamMax * ‖u‖ ^ 2) :
    minPosEigenvalue M = lamMin ∧ maxPosEigenvalue M = lamMax ∧
      condRatio M = lamMax / lamMin := by
  have hminmax : lamMin ≤ lamMax := by
    obtain ⟨u, hu_ne, hu_eq⟩ := hu
    have hbd := hbounds u ⟨lamMin⁻¹ • u, by
      rw [map_smul, hu_eq, smul_smul, inv_mul_cancel₀ hmin.ne', one_smul]⟩
    exact le_of_mul_le_mul_right (hbd.1.trans hbd.2) (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
  have hsPos_bounds : ∀ (hH : M.IsHermitian) {i : Fin n}, 0 < hH.eigenvalues i →
      lamMin ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ lamMax := fun hH i hi_pos ↦ by
    let bi := hH.eigenvectorBasis i; have hbi := hermitian_eigenvector_toEuclideanLin hH i
    have hbd := hbounds bi ⟨(hH.eigenvalues i)⁻¹ • bi, by
      rw [map_smul, hbi, smul_smul, inv_mul_cancel₀ hi_pos.ne', one_smul]⟩
    rw [hbi, inner_smul_right, real_inner_self_eq_norm_sq,
      hH.eigenvectorBasis.norm_eq_one i, one_pow] at hbd
    simpa only [mul_one] using hbd
  have hmin_eq : minPosEigenvalue M = lamMin := by
    rw [minPosEigenvalue_def]; split_ifs with hH hs
    · obtain ⟨u, hu_ne, hu_eq⟩ := hu
      obtain ⟨iMin, hiMin⟩ := exists_eigenvalue_index_of_eigenvector hH hu_ne hu_eq
      exact le_antisymm
        ((Finset.inf'_le hH.eigenvalues
          (Finset.mem_filter.mpr ⟨Finset.mem_univ iMin, hiMin ▸ hmin⟩)).trans_eq hiMin)
        (Finset.le_inf' hs _ fun i hi ↦ (hsPos_bounds hH (Finset.mem_filter.mp hi).2).1)
    · exact absurd (exists_pos_eigenvalue_index_of_posSemidef hM hne) hs
    · exact absurd hM.1 hH
  have hmax_eq : maxPosEigenvalue M = lamMax := by
    rw [maxPosEigenvalue_def]; split_ifs with hH hs
    · obtain ⟨v, hv_ne, hv_eq⟩ := hv
      obtain ⟨iMax, hiMax⟩ := exists_eigenvalue_index_of_eigenvector hH hv_ne hv_eq
      exact le_antisymm
        (Finset.sup'_le hs _ fun i hi ↦ (hsPos_bounds hH (Finset.mem_filter.mp hi).2).2)
        (hiMax ▸ Finset.le_sup' hH.eigenvalues
          (Finset.mem_filter.mpr ⟨Finset.mem_univ iMax, hiMax ▸ hmin.trans_le hminmax⟩))
    · exact absurd (exists_pos_eigenvalue_index_of_posSemidef hM hne) hs
    · exact absurd hM.1 hH
  exact ⟨hmin_eq, hmax_eq, by rw [condRatio_def, hmin_eq, hmax_eq]⟩

/-- Steepest-descent Kantorovich contraction and range Rayleigh bounds written directly in terms
of `minPosEigenvalue`, `maxPosEigenvalue`, and `condRatio`. -/
theorem posSemidef_steepestDescent_kantorovich_condRatio {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hne : M ≠ 0) :
    (∀ u ∈ LinearMap.range M.toEuclideanLin,
      minPosEigenvalue M * ‖u‖ ^ 2 ≤ ⟪u, M.toEuclideanLin u⟫_ℝ ∧
        ⟪u, M.toEuclideanLin u⟫_ℝ ≤ maxPosEigenvalue M * ‖u‖ ^ 2) ∧
      (∀ e : EuclideanSpace ℝ (Fin n),
        let S := M.toEuclideanLin
        let α := ‖S e‖ ^ 2 / ⟪S e, S (S e)⟫_ℝ
        let e' := e - α • S e
        (1 / 2 : ℝ) * ⟪e', S e'⟫_ℝ ≤
          Optimization.kantorovichRatio (condRatio M) * ((1 / 2 : ℝ) * ⟪e, S e⟫_ℝ)) := by
  obtain ⟨lamMin, lamMax, hmin, _, hu, hv, hbounds, _⟩ :=
    Optimization.exists_pos_eigenvalue_bounds_of_posSemidef hM hne
  obtain ⟨hmin_eq, hmax_eq, _⟩ := eq_pos_eigenvalue_bounds_of_posSemidef hM hne hmin hu hv hbounds
  rw [← hmin_eq, ← hmax_eq] at hbounds
  refine ⟨hbounds, fun e ↦ ?_⟩
  simpa [condRatio_def] using Optimization.range_quadratic_steepestDescent_kantorovich_le
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.1) (minPosEigenvalue_pos M)
    (minPosEigenvalue_le_maxPosEigenvalue M) (fun u hu ↦ (hbounds u hu).1)
    (fun u hu ↦ (hbounds u hu).2) e

end SpectralConditionNumber

/-! ### Objective convergence and finite-length estimates -/

section ObjectiveAndFiniteLength
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c x x₀ xMin : EuclideanSpace ℝ (Fin n)}

/-- Objective convergence along MSD (`V(x^{(k)}) ↓ V^s`) whenever the QP admits an optimal
solution `xMin`. -/
theorem tendsto_quadFun_msdIter_of_optimal (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hxMin : IsQPOptimal Q A b c xMin) :
    Tendsto (fun k : ℕ ↦ quadFun Q c (msdIter Q A b c x₀ k)) atTop (𝓝 (quadFun Q c xMin)) := by
  by_cases hstop : ∃ K : ℕ, slowDirection Q A b c (msdIter Q A b c x₀ K) = 0
  · obtain ⟨K, hK⟩ := hstop
    have hK_opt := (slowDirection_eq_zero_iff_isQPOptimal hQ (msdIter_mem_qpPolyhedron hx₀ K)).mp hK
    have hval : quadFun Q c (msdIter Q A b c x₀ K) = quadFun Q c xMin :=
      le_antisymm ((isQPOptimal_iff.mp hK_opt).2 xMin (isQPOptimal_iff.mp hxMin).1)
        ((isQPOptimal_iff.mp hxMin).2 _ (isQPOptimal_iff.mp hK_opt).1)
    exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ by
      rw [msdIter_eq_self_of_slowDirection_eq_zero hK k hk, hval]
  · push Not at hstop
    set V : ℕ → ℝ := fun k ↦ quadFun Q c (msdIter Q A b c x₀ k)
    have hge_min : ∀ k : ℕ, quadFun Q c xMin ≤ V k := fun k ↦
      ((prop_descent_dichotomy hQ hx₀).2 xMin hxMin k).1
    have hbdd : BddBelow (Set.range V) := ⟨quadFun Q c xMin, by rintro _ ⟨k, rfl⟩; exact hge_min k⟩
    have hlim := tendsto_atTop_ciInf (antitone_quadFun_msdIter hQ hx₀) hbdd
    set Vinf : ℝ := ⨅ k : ℕ, V k
    have hVinf_eq : Vinf = quadFun Q c xMin := by
      by_contra hne
      have hlt : quadFun Q c xMin < Vinf := lt_of_le_of_ne (le_ciInf hge_min) (Ne.symm hne)
      obtain ⟨ε₀, hε₀_pos, κ₀, hκ₀_pos, hhoff⟩ := lem_hoffman_error_bound hQ
      set θ : ℝ := min ε₀ (Real.sqrt ((Vinf - quadFun Q c xMin) / κ₀))
      have hθ_pos : 0 < θ := lt_min hε₀_pos (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hlt) hκ₀_pos))
      have hnorm_ge : ∀ k : ℕ, θ ≤ ‖slowDirection Q A b c (msdIter Q A b c x₀ k)‖ := fun k ↦ by
        by_cases hk : ‖slowDirection Q A b c (msdIter Q A b c x₀ k)‖ < ε₀
        · have hle := hhoff xMin hxMin _ (msdIter_mem_qpPolyhedron hx₀ k) hk
          have hdiv : (Vinf - quadFun Q c xMin) / κ₀ ≤
              ‖slowDirection Q A b c (msdIter Q A b c x₀ k)‖ ^ 2 :=
            (div_le_iff₀ hκ₀_pos).mpr (by nlinarith [ciInf_le hbdd k])
          exact (min_le_right _ _).trans
            ((Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (norm_nonneg _)))
        · exact (min_le_left _ _).trans (not_lt.mp hk)
      obtain ⟨_, K₀, htail⟩ := lem_tail_extraction hQ hx₀
        (fun k ↦ ((prop_descent_dichotomy hQ hx₀).2 xMin hxMin k).2 (hstop k))
        ⟨θ, hθ_pos, hnorm_ge⟩ hbdd
      exact not_isBlockedTail_msdIter x₀ K₀ htail
    rwa [hVinf_eq] at hlim

/-- Single-step length bound (`\label{lem:finite_length}` part 1):
`‖msdNext Q A b c x - x‖ ≤ 2 * (V(x) - V(msdNext Q A b c x)) / ‖d(x)‖` whenever `d(x) ≠ 0` and
`msdStep Q A b c x ≠ ⊤`. -/
theorem norm_msdNext_sub_le (hQ : Q.PosSemidef) (hx : x ∈ qpPolyhedron A b)
    (hd : slowDirection Q A b c x ≠ 0) (hfin : msdStep Q A b c x ≠ ⊤) :
    ‖msdNext Q A b c x - x‖ ≤
      2 * (quadFun Q c x - quadFun Q c (msdNext Q A b c x)) / ‖slowDirection Q A b c x‖ := by
  have hdec := quadFun_msdNext_le_sub_msdStep hQ hx hd hfin
  have hnext : msdNext Q A b c x = x + (msdStep Q A b c x).toReal • slowDirection Q A b c x := by
    rw [msdNext_def]; split_ifs with h <;> [exact absurd h (not_or.mpr ⟨hd, hfin⟩); rfl]
  have hdist :
      ‖msdNext Q A b c x - x‖ = (msdStep Q A b c x).toReal * ‖slowDirection Q A b c x‖ := by
    rw [hnext, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
  rw [le_div_iff₀ (norm_pos_iff.mpr hd), hdist]
  nlinarith [show (msdStep Q A b c x).toReal * ‖slowDirection Q A b c x‖ *
      ‖slowDirection Q A b c x‖ = (msdStep Q A b c x).toReal * ‖slowDirection Q A b c x‖ ^ 2
    by ring]

/-- Finite-length telescoping estimate for MSD iterates, summability of step lengths, and
convergence of `msdIter Q A b c x₀` to an optimal solution `xSol`. -/
theorem lem_finite_length (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hxMin : IsQPOptimal Q A b c xMin) :
    (∃ ε₀ > 0, ∃ κ₀ > 0,
      (∀ x ∈ qpPolyhedron A b, ‖slowDirection Q A b c x‖ < ε₀ →
        quadFun Q c x - quadFun Q c xMin ≤ κ₀ * ‖slowDirection Q A b c x‖ ^ 2) ∧
      (∀ k K : ℕ, k ≤ K →
        quadFun Q c (msdIter Q A b c x₀ k) - quadFun Q c xMin ≤ κ₀ * ε₀ ^ 2 →
        ∑ l ∈ Finset.Ico k K, ‖msdIter Q A b c x₀ (l + 1) - msdIter Q A b c x₀ l‖ ≤
          4 * Real.sqrt κ₀ *
            Real.sqrt (quadFun Q c (msdIter Q A b c x₀ k) - quadFun Q c xMin)) ∧
      (∀ k : ℕ,
        quadFun Q c (msdIter Q A b c x₀ k) - quadFun Q c xMin ≤ κ₀ * ε₀ ^ 2 →
        ∑' l : ℕ, ‖msdIter Q A b c x₀ (k + l + 1) - msdIter Q A b c x₀ (k + l)‖ ≤
          4 * Real.sqrt κ₀ *
            Real.sqrt (quadFun Q c (msdIter Q A b c x₀ k) - quadFun Q c xMin))) ∧
      Summable (fun l : ℕ ↦ ‖msdIter Q A b c x₀ (l + 1) - msdIter Q A b c x₀ l‖) ∧
      ∃ xSol : EuclideanSpace ℝ (Fin n),
        IsQPOptimal Q A b c xSol ∧ Tendsto (msdIter Q A b c x₀) atTop (𝓝 xSol) := by
  obtain ⟨ε₀, hε₀_pos, κ₀, hκ₀_pos, hhoff⟩ := lem_hoffman_error_bound hQ
  let x := msdIter Q A b c x₀
  let a : ℕ → ℝ := fun l ↦ quadFun Q c (x l) - quadFun Q c xMin
  have ha_nn : ∀ l, 0 ≤ a l := fun l ↦
    sub_nonneg.mpr ((prop_descent_dichotomy hQ hx₀).2 xMin hxMin l).1
  have ha_anti : Antitone a := fun _ _ hij ↦
    sub_le_sub_right (antitone_quadFun_msdIter hQ hx₀ hij) _
  have hstep_le : ∀ l : ℕ, a l ≤ κ₀ * ε₀ ^ 2 →
      ‖x (l + 1) - x l‖ ≤ 4 * Real.sqrt κ₀ * (Real.sqrt (a l) - Real.sqrt (a (l + 1))) := by
    intro l hal_le
    by_cases hdl : slowDirection Q A b c (x l) = 0
    · have heq : x (l + 1) = x l := by
        rw [show x (l + 1) = msdNext Q A b c (x l) from msdIter_succ _ _ _ _ _ _, msdNext_def]
        split_ifs with h <;> [rfl; exact absurd (Or.inl hdl) h]
      rw [heq, sub_self, norm_zero]
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.sqrt_le_sqrt (ha_anti (Nat.le_succ l))))
    · have hx_mem := msdIter_mem_qpPolyhedron (Q := Q) (c := c) hx₀ l
      have hal_pos : 0 < a l := lt_of_le_of_ne (ha_nn l) (Ne.symm fun ha0 ↦ hdl <|
        (slowDirection_eq_zero_iff_isQPOptimal hQ hx_mem).mpr <| isQPOptimal_iff.mpr
          ⟨hx_mem, fun y hy ↦ (sub_eq_zero.mp ha0) ▸ (isQPOptimal_iff.mp hxMin).2 y hy⟩)
      have hd_ge : Real.sqrt (a l / κ₀) ≤ ‖slowDirection Q A b c (x l)‖ := by
        by_cases hlt : ‖slowDirection Q A b c (x l)‖ < ε₀
        · have hbd := hhoff xMin hxMin (x l) hx_mem hlt
          exact (Real.sqrt_le_sqrt ((div_le_iff₀ hκ₀_pos).mpr (by linarith))).trans_eq
            (Real.sqrt_sq (norm_nonneg _))
        · exact (Real.sqrt_le_sqrt ((div_le_iff₀ hκ₀_pos).mpr (by linarith))).trans
            ((Real.sqrt_sq hε₀_pos.le).le.trans (not_lt.mp hlt))
      have hlen := norm_msdNext_sub_le hQ hx_mem hdl
        (((prop_descent_dichotomy hQ hx₀).2 xMin hxMin l).2 hdl)
      rw [← msdIter_succ] at hlen
      have hrt_al : 0 < Real.sqrt (a l) := Real.sqrt_pos.mpr hal_pos
      have hlen' : ‖x (l + 1) - x l‖ ≤ 2 * (a l - a (l + 1)) / Real.sqrt (a l / κ₀) :=
        hlen.trans (by
          rw [show quadFun Q c (x l) - quadFun Q c (x (l + 1)) = a l - a (l + 1) by dsimp [a]; ring]
          exact div_le_div_of_nonneg_left
            (mul_nonneg zero_le_two (sub_nonneg.mpr (ha_anti (Nat.le_succ l))))
            (Real.sqrt_pos.mpr (div_pos hal_pos hκ₀_pos)) hd_ge)
      have hfrac_le : (a l - a (l + 1)) / Real.sqrt (a l) ≤
          2 * (Real.sqrt (a l) - Real.sqrt (a (l + 1))) := by
        rw [show a l - a (l + 1) = (Real.sqrt (a l) - Real.sqrt (a (l + 1))) *
            (Real.sqrt (a l) + Real.sqrt (a (l + 1))) by
          rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (ha_nn l), Real.sq_sqrt (ha_nn (l + 1))],
          div_le_iff₀ hrt_al]
        nlinarith [Real.sqrt_le_sqrt (ha_anti (Nat.le_succ l)),
          sub_nonneg.mpr (Real.sqrt_le_sqrt (ha_anti (Nat.le_succ l)))]
      calc ‖x (l + 1) - x l‖ ≤ 2 * (a l - a (l + 1)) / Real.sqrt (a l / κ₀) := hlen'
        _ = 2 * Real.sqrt κ₀ * ((a l - a (l + 1)) / Real.sqrt (a l)) := by
            rw [Real.sqrt_div (ha_nn l)]; field_simp [hrt_al.ne', (Real.sqrt_pos.mpr hκ₀_pos).ne']
        _ ≤ 4 * Real.sqrt κ₀ * (Real.sqrt (a l) - Real.sqrt (a (l + 1))) := by
            linarith [mul_le_mul_of_nonneg_left hfrac_le
              (mul_nonneg zero_le_two (Real.sqrt_nonneg κ₀))]
  have hico_le : ∀ k K : ℕ, k ≤ K → a k ≤ κ₀ * ε₀ ^ 2 →
      ∑ l ∈ Finset.Ico k K, ‖x (l + 1) - x l‖ ≤ 4 * Real.sqrt κ₀ * Real.sqrt (a k) := by
    intro k K hkK hak
    have htel : ∑ l ∈ Finset.Ico k K, ‖x (l + 1) - x l‖ ≤ ∑ l ∈ Finset.Ico k K,
        (4 * Real.sqrt κ₀ * Real.sqrt (a l) - 4 * Real.sqrt κ₀ * Real.sqrt (a (l + 1))) :=
      Finset.sum_le_sum fun l hl ↦ by
        linarith [hstep_le l ((ha_anti (Finset.mem_Ico.mp hl).1).trans hak)]
    have hrhs : ∑ l ∈ Finset.Ico k K,
        (4 * Real.sqrt κ₀ * Real.sqrt (a l) - 4 * Real.sqrt κ₀ * Real.sqrt (a (l + 1))) =
        4 * Real.sqrt κ₀ * Real.sqrt (a k) - 4 * Real.sqrt κ₀ * Real.sqrt (a K) := by
      rw [Finset.sum_Ico_eq_sub _ hkK, Finset.sum_range_sub'
        (fun l ↦ 4 * Real.sqrt κ₀ * Real.sqrt (a l)) K,
        Finset.sum_range_sub' (fun l ↦ 4 * Real.sqrt κ₀ * Real.sqrt (a l)) k]; ring
    linarith [show 0 ≤ 4 * Real.sqrt κ₀ * Real.sqrt (a K) by positivity]
  have htsum_le : ∀ k : ℕ, a k ≤ κ₀ * ε₀ ^ 2 →
      Summable (fun l : ℕ ↦ ‖x (k + l + 1) - x (k + l)‖) ∧
      ∑' l : ℕ, ‖x (k + l + 1) - x (k + l)‖ ≤ 4 * Real.sqrt κ₀ * Real.sqrt (a k) := by
    intro k hak
    have hrange : ∀ N : ℕ, ∑ l ∈ Finset.range N, ‖x (k + l + 1) - x (k + l)‖ ≤
        4 * Real.sqrt κ₀ * Real.sqrt (a k) := fun N ↦ by
      have hbij : ∑ l ∈ Finset.range N, ‖x (k + l + 1) - x (k + l)‖ =
          ∑ r ∈ Finset.Ico k (k + N), ‖x (r + 1) - x r‖ :=
        Finset.sum_bij (fun l _ ↦ k + l)
          (fun l hl ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right k l,
            Nat.add_lt_add_left (Finset.mem_range.mp hl) k⟩)
          (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
          (fun r hr ↦ ⟨r - k, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega),
            Nat.add_sub_cancel' (Finset.mem_Ico.mp hr).1⟩) (fun _ _ ↦ rfl)
      exact hbij ▸ hico_le k (k + N) (Nat.le_add_right k N) hak
    have hsum := summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hrange
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hrange⟩
  have hlim_a : Tendsto a atTop (𝓝 0) := by
    simpa [a, sub_self] using
      (tendsto_quadFun_msdIter_of_optimal hQ hx₀ hxMin).sub_const (quadFun Q c xMin)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    (hlim_a.eventually (Iic_mem_nhds (mul_pos hκ₀_pos (sq_pos_of_pos hε₀_pos))))
  have hsum_all : Summable (fun l : ℕ ↦ ‖x (l + 1) - x l‖) :=
    (summable_nat_add_iff k₀).mp
      ((htsum_le k₀ (hk₀ k₀ le_rfl)).1.congr fun l ↦ by rw [add_comm l k₀])
  obtain ⟨xSol, hxSol_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (f := x)
      (hsum_all.congr fun l ↦ by rw [dist_eq_norm, norm_sub_rev]))
  have hquad_cont : Continuous (quadFun Q c) := by
    rw [show quadFun Q c = fun z ↦ (1 / 2 : ℝ) * ⟪z, Q.toEuclideanLin z⟫_ℝ + ⟪c, z⟫_ℝ from
      funext (quadFun_def Q c)]
    exact (continuous_const.mul (continuous_id.inner
      Q.toEuclideanLin.continuous_of_finiteDimensional)).add (continuous_const.inner continuous_id)
  have hxSol_val : quadFun Q c xSol = quadFun Q c xMin := tendsto_nhds_unique
    ((hquad_cont.tendsto xSol).comp hxSol_lim) (tendsto_quadFun_msdIter_of_optimal hQ hx₀ hxMin)
  exact ⟨⟨ε₀, hε₀_pos, κ₀, hκ₀_pos, fun x hx hdx ↦ hhoff xMin hxMin x hx hdx,
      hico_le, fun k hak ↦ (htsum_le k hak).2⟩, hsum_all, xSol,
    isQPOptimal_iff.mpr ⟨(isClosed_qpPolyhedron A b).mem_of_tendsto hxSol_lim
      (Eventually.of_forall (msdIter_mem_qpPolyhedron hx₀)),
      fun y hy ↦ hxSol_val ▸ (isQPOptimal_iff.mp hxMin).2 y hy⟩, hxSol_lim⟩

end ObjectiveAndFiniteLength

/-! ### Localization, optimal-face growth, absorption, identification, and Theorem 5.1 -/

section IdentificationAndRate
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ} {c x x₀ xSol : EuclideanSpace ℝ (Fin n)}

/-- At a stationary point `x` (`slowDirection Q A b c x = 0`), strict complementarity
`SatisfiesSCC Q A b c x p` is equivalent to `activeSet p = equicorrelationSet A b x`. -/
theorem activeSet_eq_equicorrelationSet_iff_satisfiesSCC (hd : slowDirection Q A b c x = 0)
    {p : Fin m → ℝ} (hp : IsNNLSSolution Q A b c x p) :
    activeSet p = equicorrelationSet A b x ↔ SatisfiesSCC Q A b c x p := by
  refine ⟨fun heq ↦ ?_, fun hscc ↦ ?_⟩
  · rw [satisfiesSCC_iff, heq, Finset.sdiff_self]
    exact fun i hi ↦ absurd hi (Finset.notMem_empty i)
  · refine Finset.Subset.antisymm
      (activeSet_subset_equicorrelationSet (isNNLSSolution_iff.mp hp).1) fun i hiE ↦ ?_
    by_contra hiJ
    have hlt := (satisfiesSCC_iff.mp hscc) i (Finset.mem_sdiff.mpr ⟨hiE, hiJ⟩)
    rw [hd, WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply] at hlt; exact lt_irrefl 0 hlt

/-- Local active-set stabilization: near a strictly complementary
optimal solution `xSol` with `(LI)` multipliers `pSol`
(`activeSet pSol = equicorrelationSet A b xSol`), the active set cannot exceed `J^s`, leaving `J^s`
keeps `‖d(x)‖ ≥ δ₀ > 0`, and staying on the optimal face `J^s` preserves `J(x) = J^s` and makes
`d(x) = SBar (xSol - x)`. -/
theorem lem_localization (hQ : Q.PosSemidef) (hxSol : IsQPOptimal Q A b c xSol)
    {pSol : Fin m → ℝ} (hpSol : IsLINNLSSolution Q A b c xSol pSol)
    (hscc : activeSet pSol = equicorrelationSet A b xSol) :
    let Js := equicorrelationSet A b xSol
    let SBar := compressedHessian Q A Js
    ∃ ρ₀ > 0, ∃ δ₀ > 0, ∀ x ∈ qpPolyhedron A b, ‖x - xSol‖ ≤ ρ₀ →
      equicorrelationSet A b x ⊆ Js ∧
      (equicorrelationSet A b x ≠ Js → δ₀ ≤ ‖slowDirection Q A b c x‖) ∧
      (equicorrelationSet A b x = Js →
        (∀ p : Fin m → ℝ, IsLINNLSSolution Q A b c x p → activeSet p = Js) ∧
        slowDirection Q A b c x = SBar.toEuclideanLin (xSol - x) ∧
        ‖slowDirection Q A b c x‖ ≤ opNormMat Q * ‖x - xSol‖) := by
  classical
  dsimp only
  set Js := equicorrelationSet A b xSol; set SBar := compressedHessian Q A Js
  have hxSol_feas := (isQPOptimal_iff.mp hxSol).1
  have hdSol := (slowDirection_eq_zero_iff_isQPOptimal hQ hxSol_feas).mpr hxSol
  have hJs_li : HasLinearIndependentRows A Js := hscc ▸ (isLINNLSSolution_iff.mp hpSol).2
  have hpSol_pos : ∀ j : Js, 0 < lsMultiplier Q A c xSol Js j := fun j ↦ by
    have hj : j.1 ∈ activeSet pSol := hscc.symm ▸ j.2
    have h1 := nnls_explicit_formula hxSol_feas hpSol ⟨j.1, hj⟩
    have hls : ∀ (K : Finset (Fin m)) (hK : K = Js) (hjK : j.1 ∈ K),
        lsMultiplier Q A c xSol K ⟨j.1, hjK⟩ = lsMultiplier Q A c xSol Js j := by
      rintro K rfl hjK; rfl
    rw [hls (activeSet pSol) hscc hj] at h1; linarith [mem_activeSet_iff.mp hj]
  have hstat_sol := neg_quadGrad_eq_transpose_submatrix_of_scc hQ hxSol hpSol hscc
  obtain ⟨s₀, hs₀_pos, hs₀_le⟩ := exists_pos_slack_bound hxSol_feas
  let ρ₁ : ℝ := s₀ / (2 * (opNormMat A + 1))
  have hρ₁_pos : 0 < ρ₁ := div_pos hs₀_pos (by linarith [opNormMat_nonneg A])
  have hsep_E : ∀ E : Finset (Fin m), ∃ η > 0, (hE : E ⊂ Js) → ∀ y ∈ qpPolyhedron A b,
      equicorrelationSet A b y = E → ∀ s ∈ Optimization.normalCone (qpPolyhedron A b) y,
        η ≤ ‖-quadGrad Q c xSol - s‖ := fun E ↦ by
    by_cases hcond : E ⊂ Js ∧ ∃ y ∈ qpPolyhedron A b, equicorrelationSet A b y = E
    · obtain ⟨hE_sub, y, hy, hyE⟩ := hcond
      have hnot_mem : -quadGrad Q c xSol ∉ Optimization.normalCone (qpPolyhedron A b) y := by
        intro hmem; obtain ⟨q, _, hqsupp, hq_eq⟩ := (mem_normalCone_qpPolyhedron_iff hy).mp hmem
        have hvec : (submatrixRows A Js)ᵀ.toEuclideanLin (WithLp.toLp 2 fun j : Js ↦ q j.1) =
            (submatrixRows A Js)ᵀ.toEuclideanLin (WithLp.toLp 2 fun j : Js ↦ pSol j.1) := by
          rw [← transpose_toEuclideanLin_eq_submatrixRows A Js q
            fun i hi ↦ hqsupp i (hyE ▸ fun hiE ↦ hi (hE_sub.1 hiE)), ← hq_eq, hstat_sol]
        have heq_J := (hasLinearIndependentRows_iff_injective_transpose A Js).mp hJs_li
          (by simpa [toEuclideanLin_apply_coord] using congrArg WithLp.ofLp hvec)
        obtain ⟨i₀, hi₀_Js, hi₀_E⟩ := Finset.not_subset.mp hE_sub.2
        have hqi₀ : q i₀ = 0 := hqsupp i₀ (hyE ▸ hi₀_E)
        have hpi₀ : pSol i₀ = q i₀ := (congrFun heq_J ⟨i₀, hi₀_Js⟩).symm
        linarith [mem_activeSet_iff.mp (hscc ▸ hi₀_Js)]
      obtain ⟨η, hη_pos, hball⟩ := Metric.isOpen_iff.mp
        (Optimization.isClosed_normalCone (qpPolyhedron A b) y).isOpen_compl
        (-quadGrad Q c xSol) hnot_mem
      refine ⟨η, hη_pos, fun _ z hz hzE s hs ↦ ?_⟩
      obtain ⟨q, hq0, hqsupp, rfl⟩ := (mem_normalCone_qpPolyhedron_iff hz).mp hs
      by_contra hlt; push Not at hlt
      exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt)
        ((mem_normalCone_qpPolyhedron_iff hy).mpr
          ⟨q, hq0, fun i hi ↦ hqsupp i (by rwa [hzE, ← hyE]), rfl⟩)
    · exact ⟨1, zero_lt_one, fun hE y hy hyE ↦ absurd ⟨hE, y, hy, hyE⟩ hcond⟩
  choose η hη_pos hη_spec using hsep_E
  let ηMin := Finset.univ.inf' Finset.univ_nonempty η
  have hηMin_pos : 0 < ηMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun E _ ↦ hη_pos E
  let δ₀ := ηMin / 2; have hδ₀_pos : 0 < δ₀ := half_pos hηMin_pos
  have hQ1 : 0 < opNormMat Q + 1 := by linarith [opNormMat_nonneg Q]
  let ρ₂ := δ₀ / (opNormMat Q + 1)
  have hcont_mult : ∀ j : Js,
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ lsMultiplier Q A c x Js j) := fun j ↦ by
    let M : Matrix Js (Fin n) ℝ :=
      -((submatrixRows A Js * (submatrixRows A Js)ᵀ)⁻¹ * submatrixRows A Js)
    have hgrad : Continuous (quadGrad Q c) := by
      rw [show quadGrad Q c = fun z ↦ Q.toEuclideanLin z + c from funext (quadGrad_def Q c)]
      exact Q.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const
    rw [show (fun x ↦ lsMultiplier Q A c x Js j) =
        fun x ↦ (M.toEuclideanLin (quadGrad Q c x)).ofLp j by ext x; simp [lsMultiplier_def, M]]
    exact (continuous_apply j).comp ((EuclideanSpace.equiv Js ℝ).continuous.comp
      (M.toEuclideanLin.continuous_of_finiteDimensional.comp hgrad))
  obtain ⟨r₃, hr₃_pos, hball_mult⟩ := Metric.isOpen_iff.mp
    (isOpen_iInter_of_finite fun j : Js ↦ isOpen_Ioi.preimage (hcont_mult j)) xSol
    (Set.mem_iInter.mpr hpSol_pos)
  refine ⟨min ρ₁ (min ρ₂ (r₃ / 2)),
    lt_min hρ₁_pos (lt_min (div_pos hδ₀_pos hQ1) (half_pos hr₃_pos)),
    δ₀, hδ₀_pos, fun x hx hnorm ↦ ?_⟩
  have hsub : equicorrelationSet A b x ⊆ Js := fun i hi ↦ by
    by_contra hiJs
    have hsl := half_slack_of_norm_sub_le hs₀_pos hs₀_le (hnorm.trans (min_le_left _ _)) i hiJs
    rw [mem_equicorrelationSet_iff.mp hi, sub_self] at hsl; linarith
  refine ⟨hsub, fun hne ↦ ?_, fun heq ↦ ?_⟩
  · have hη_le : ηMin ≤ ‖-quadGrad Q c xSol - slowNormal Q A b c x‖ :=
      (Finset.inf'_le η (Finset.mem_univ (equicorrelationSet A b x))).trans
        (hη_spec (equicorrelationSet A b x) (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
          x hx rfl (slowNormal Q A b c x) (moreau_decomp_qp Q c hx).2.2.2.1)
    have hsplit : -quadGrad Q c xSol - slowNormal Q A b c x =
        slowDirection Q A b c x + Q.toEuclideanLin (x - xSol) := by
      have hsum := (moreau_decomp_qp Q c hx).1
      calc -quadGrad Q c xSol - slowNormal Q A b c x
          = (-quadGrad Q c x - slowNormal Q A b c x) + (quadGrad Q c x - quadGrad Q c xSol) := by
            abel
        _ = slowDirection Q A b c x + Q.toEuclideanLin (x - xSol) := by
            rw [hsum, add_sub_cancel_left, quadGrad_sub]
    have hQdiff : ‖Q.toEuclideanLin (x - xSol)‖ ≤ δ₀ := calc
      ‖Q.toEuclideanLin (x - xSol)‖ ≤ opNormMat Q * ‖x - xSol‖ :=
        norm_toEuclideanLin_le_opNormMat Q (x - xSol)
      _ ≤ opNormMat Q * ρ₂ := mul_le_mul_of_nonneg_left
          (hnorm.trans ((min_le_right _ _).trans (min_le_left _ _))) (opNormMat_nonneg Q)
      _ = (opNormMat Q / (opNormMat Q + 1)) * δ₀ := by dsimp [ρ₂]; ring
      _ ≤ 1 * δ₀ := mul_le_mul_of_nonneg_right ((div_le_one hQ1).mpr (by linarith)) hδ₀_pos.le
      _ = δ₀ := one_mul _
    have htri := norm_add_le (slowDirection Q A b c x) (Q.toEuclideanLin (x - xSol))
    rw [← hsplit] at htri; linarith [show ηMin = 2 * δ₀ by dsimp [δ₀]; ring]
  · have hmult_pos := Set.mem_iInter.mp (hball_mult (by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hnorm.trans ((min_le_right _ _).trans (min_le_right _ _))]))
    let pCand : Fin m → ℝ := fun i ↦ if hi : i ∈ Js then lsMultiplier Q A c x Js ⟨i, hi⟩ else 0
    have hpCand_act : activeSet pCand = Js := by
      ext i; rw [mem_activeSet_iff]; dsimp [pCand]; split_ifs with hi
      · exact ⟨fun _ ↦ hi, fun _ ↦ hmult_pos ⟨i, hi⟩⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h hi⟩
    have hpCand_res : -Aᵀ.toEuclideanLin (WithLp.toLp 2 pCand) - quadGrad Q c x =
        -(nullProj A Js).toEuclideanLin (quadGrad Q c x) := by
      rw [transpose_toEuclideanLin_eq_submatrixRows A Js pCand fun i hi ↦ by simp [pCand, hi],
        show (WithLp.toLp 2 fun j : Js ↦ pCand j.1) = WithLp.toLp 2 (lsMultiplier Q A c x Js) from
          congrArg (WithLp.toLp 2) (by ext j; simp [pCand])]
      have hdecomp := neg_quadGrad_eq_neg_nullProj_add_lsMultiplier hJs_li Q c x
      rw [sub_eq_add_neg, hdecomp]; abel
    have hpCand_sol : IsNNLSSolution Q A b c x pCand := by
      rw [isNNLSSolution_iff_kkt hx]
      refine ⟨isNNLSFeasible_iff.mpr ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, fun i ↦ ?_⟩
      · dsimp [pCand]; split_ifs with hi
        · exact (hmult_pos ⟨i, hi⟩).le
        · exact le_rfl
      · dsimp [pCand]; split_ifs with h
        · exact absurd (heq ▸ h) hi
        · rfl
      · rw [hpCand_res, WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply,
          mulVec_nullProj_apply_of_mem (heq ▸ hi), neg_zero]
      · by_cases hiJs : i ∈ Js
        · rw [hpCand_res, WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply,
            mulVec_nullProj_apply_of_mem hiJs, neg_zero, mul_zero]
        · simp [pCand, hiJs]
    have hpCand_li := isLINNLSSolution_iff.mpr ⟨hpCand_sol, hpCand_act ▸ hJs_li⟩
    have hpCand_scc : SatisfiesSCC Q A b c x pCand := by
      rw [satisfiesSCC_iff, heq, hpCand_act, Finset.sdiff_self]
      exact fun i hi ↦ absurd hi (Finset.notMem_empty i)
    have hp_act : ∀ p : Fin m → ℝ, IsLINNLSSolution Q A b c x p → activeSet p = Js := fun p hp ↦ by
      rw [eq_of_isNNLSSolution_of_satisfiesSCC hx hpCand_li hpCand_scc
        (isLINNLSSolution_iff.mp hp).1, hpCand_act]
    have hd_sol_proj : (nullProj A Js).toEuclideanLin (quadGrad Q c xSol) = 0 := by
      have h1 := slowDirection_eq_neg_nullProj_quadGrad hxSol_feas hpSol
      rw [hdSol, hscc] at h1; simpa using (congrArg Neg.neg h1).symm
    have hx_ker : ∀ i ∈ Js, (A *ᵥ (xSol - x).ofLp) i = 0 := fun i hi ↦ by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply,
        mem_equicorrelationSet_iff.mp hi, mem_equicorrelationSet_iff.mp (heq ▸ hi), sub_self]
    have hd_eq : slowDirection Q A b c x = SBar.toEuclideanLin (xSol - x) := by
      rw [slowDirection_eq_neg_nullProj_quadGrad hx hpCand_li, hpCand_act]
      calc -(nullProj A Js).toEuclideanLin (quadGrad Q c x)
          = (nullProj A Js).toEuclideanLin (quadGrad Q c xSol - quadGrad Q c x) := by
            rw [map_sub, hd_sol_proj, zero_sub]
        _ = SBar.toEuclideanLin (xSol - x) := by
            rw [quadGrad_sub, compressedHessian_apply_of_mem_ker hx_ker]
    exact ⟨hp_act, hd_eq, by
      rw [hd_eq, ← norm_sub_rev xSol x]; exact norm_compressedHessian_apply_le Q A Js (xSol - x)⟩

/-- Quadratic energy identity on the optimal face `A_{J^s} x = b_{J^s}`. -/
theorem quadFun_sub_eq_compressedHessian_of_mem_face (hQ : Q.PosSemidef)
    (hxSol : IsQPOptimal Q A b c xSol) {pSol : Fin m → ℝ}
    (hpSol : IsLINNLSSolution Q A b c xSol pSol)
    (hscc : activeSet pSol = equicorrelationSet A b xSol)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx_face : ∀ i ∈ equicorrelationSet A b xSol, (A *ᵥ x.ofLp) i = b i) :
    let Js := equicorrelationSet A b xSol
    let SBar := compressedHessian Q A Js
    quadFun Q c x - quadFun Q c xSol =
      (1 / 2 : ℝ) * ⟪x - xSol, SBar.toEuclideanLin (x - xSol)⟫_ℝ := by
  dsimp only; set Js := equicorrelationSet A b xSol
  have he_ker : ∀ i ∈ Js, (A *ᵥ (x - xSol).ofLp) i = 0 := fun i hi ↦ by
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, hx_face i hi,
      mem_equicorrelationSet_iff.mp hi, sub_self]
  have hgrad_orth : ⟪quadGrad Q c xSol, x - xSol⟫_ℝ = 0 := by
    have hgrad_eq : quadGrad Q c xSol = -((submatrixRows A Js)ᵀ.toEuclideanLin
        (WithLp.toLp 2 fun j : Js ↦ pSol j.1)) := by
      simpa using congrArg Neg.neg (neg_quadGrad_eq_transpose_submatrix_of_scc hQ hxSol hpSol hscc)
    have hsub0 : (submatrixRows A Js).toEuclideanLin (x - xSol) = 0 := by
      apply WithLp.ofLp_injective 2; ext j
      change (submatrixRows A Js *ᵥ (x - xSol).ofLp) j = 0
      rw [submatrixRows_mulVec_apply, he_ker j.1 j.2]
    rw [hgrad_eq, inner_neg_left, inner_transpose_submatrix_conv, hsub0, inner_zero_right, neg_zero]
  have hexp : quadFun Q c x - quadFun Q c xSol =
      (1 / 2 : ℝ) * ⟪x - xSol, Q.toEuclideanLin (x - xSol)⟫_ℝ := by
    conv_lhs => rw [show x = xSol + (x - xSol) by abel]
    rw [quadFun_add (isSymm_of_posSemidef hQ) c xSol (x - xSol), hgrad_orth]; ring
  rw [hexp, compressedHessian_apply_of_mem_ker he_ker,
    isSymm_toEuclideanLin (isSymm_nullProj A Js) (x - xSol) (Q.toEuclideanLin (x - xSol)),
    nullProj_apply_eq_self he_ker]

/-- Spectral face-growth bounds on the affine face `A_{J^s} x = b_{J^s}`:
`(λ_min(SBar) / 2) * ‖e_R‖² ≤ V(x) - V^s ≤ (λ_max(SBar) / 2) * ‖e_R‖²` when `SBar ≠ 0`, and
`V(x) - V^s = 0` when `SBar = 0`. -/
theorem face_growth (hQ : Q.PosSemidef) (hxSol : IsQPOptimal Q A b c xSol)
    {pSol : Fin m → ℝ} (hpSol : IsLINNLSSolution Q A b c xSol pSol)
    (hscc : activeSet pSol = equicorrelationSet A b xSol)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx_face : ∀ i ∈ equicorrelationSet A b xSol, (A *ᵥ x.ofLp) i = b i) :
    let Js := equicorrelationSet A b xSol
    let SBar := compressedHessian Q A Js
    let eR := (LinearMap.range SBar.toEuclideanLin).starProjection (x - xSol)
    (SBar = 0 → quadFun Q c x - quadFun Q c xSol = 0) ∧
    (SBar ≠ 0 →
      (minPosEigenvalue SBar / 2) * ‖eR‖ ^ 2 ≤ quadFun Q c x - quadFun Q c xSol ∧
        quadFun Q c x - quadFun Q c xSol ≤ (maxPosEigenvalue SBar / 2) * ‖eR‖ ^ 2) := by
  dsimp only; set Js := equicorrelationSet A b xSol; set SBar := compressedHessian Q A Js
  set eR := (LinearMap.range SBar.toEuclideanLin).starProjection (x - xSol)
  have hquad := quadFun_sub_eq_compressedHessian_of_mem_face hQ hxSol hpSol hscc hx_face
  dsimp only at hquad; refine ⟨fun h0 ↦ ?_, fun hne ↦ ?_⟩
  · dsimp [SBar] at h0; rw [hquad, h0, map_zero, LinearMap.zero_apply, inner_zero_right, mul_zero]
  · have hSBar_psd := posSemidef_compressedHessian hQ A Js
    have hproj := Optimization.inner_starProjection_range
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hSBar_psd.1) (x - xSol)
    have hbd := (posSemidef_steepestDescent_kantorovich_condRatio hSBar_psd hne).1 eR
      (Submodule.starProjection_apply_mem _ _)
    rw [hquad, ← hproj]; exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩

/-- Optimal-face absorption: there exist `0 < ρ₁ ≤ ρ₀` such that once an
iterate enters the optimal face `E(x^{(k)}) = J^s` within radius `ρ₁` of `xSol`, all subsequent
iterates stay on `J^s` inside radius `ρ₀`, satisfy `J(x^{(k')}) = J^s`, take full steps, and
achieve the Kantorovich linear contraction rate. -/
theorem lem_absorbing (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hxSol : IsQPOptimal Q A b c xSol) {pSol : Fin m → ℝ}
    (hpSol : IsLINNLSSolution Q A b c xSol pSol)
    (hscc : activeSet pSol = equicorrelationSet A b xSol) :
    let Js := equicorrelationSet A b xSol
    let SBar := compressedHessian Q A Js
    ∃ ρ₀ > 0, ∃ ρ₁ > 0, ρ₁ ≤ ρ₀ ∧
      ∀ k : ℕ, ‖msdIter Q A b c x₀ k - xSol‖ ≤ ρ₁ →
        equicorrelationSet A b (msdIter Q A b c x₀ k) = Js →
        (SBar = 0 → slowDirection Q A b c (msdIter Q A b c x₀ k) = 0) ∧
        ∀ k' ≥ k,
          equicorrelationSet A b (msdIter Q A b c x₀ k') = Js ∧
          (∀ p : Fin m → ℝ,
            IsLINNLSSolution Q A b c (msdIter Q A b c x₀ k') p → activeSet p = Js) ∧
          ‖msdIter Q A b c x₀ k' - xSol‖ ≤ ρ₀ ∧
          (slowDirection Q A b c (msdIter Q A b c x₀ k') ≠ 0 →
            IsFullStep Q A b c (msdIter Q A b c x₀ k') ∧
            msdStep Q A b c (msdIter Q A b c x₀ k') =
              msdParabolaStep Q A b c (msdIter Q A b c x₀ k') ∧
            (SBar ≠ 0 →
              quadFun Q c (msdIter Q A b c x₀ (k' + 1)) - quadFun Q c xSol ≤
                ((condRatio SBar - 1) / (condRatio SBar + 1)) ^ 2 *
                  (quadFun Q c (msdIter Q A b c x₀ k') - quadFun Q c xSol))) := by
  dsimp only; set Js := equicorrelationSet A b xSol; set SBar := compressedHessian Q A Js
  obtain ⟨ρ₀, hρ₀_pos, _, _, hloc⟩ := lem_localization hQ hxSol hpSol hscc
  have hxSol_feas := (isQPOptimal_iff.mp hxSol).1
  by_cases hS0 : SBar = 0
  · refine ⟨ρ₀, hρ₀_pos, ρ₀, hρ₀_pos, le_rfl, fun k hk_norm hk_E ↦ ?_⟩
    have hloc_k := (hloc _ (msdIter_mem_qpPolyhedron hx₀ k) hk_norm).2.2 hk_E
    have hdk0 : slowDirection Q A b c (msdIter Q A b c x₀ k) = 0 := by
      dsimp [SBar, Js] at hS0; rw [hloc_k.2.1, hS0, map_zero, LinearMap.zero_apply]
    refine ⟨fun _ ↦ hdk0, fun k' hk' ↦ ?_⟩
    have hxk'_eq := msdIter_eq_self_of_slowDirection_eq_zero hdk0 k' hk'
    exact ⟨hxk'_eq ▸ hk_E, fun p hp ↦ hloc_k.1 p (hxk'_eq ▸ hp), hxk'_eq ▸ hk_norm,
      fun hdk' ↦ absurd (hxk'_eq ▸ hdk0) hdk'⟩
  · have hSBar_psd := posSemidef_compressedHessian hQ A Js
    obtain ⟨hS_range, hS_kant⟩ := posSemidef_steepestDescent_kantorovich_condRatio hSBar_psd hS0
    set lamMin := minPosEigenvalue SBar; set κBar := condRatio SBar
    have hlamMin_pos : 0 < lamMin := minPosEigenvalue_pos SBar
    have hκBar_ge : 1 ≤ κBar := one_le_condRatio SBar
    have hsqrt_ge : 1 ≤ Real.sqrt κBar :=
      (Real.le_sqrt zero_le_one (by linarith)).mpr (by simpa using hκBar_ge)
    have hsqrt_pos : 0 < Real.sqrt κBar := lt_of_lt_of_le zero_lt_one hsqrt_ge
    obtain ⟨s₀, hs₀_pos, hs₀_le⟩ := exists_pos_slack_bound hxSol_feas
    have hA1 : 0 < opNormMat A + 1 := by linarith [opNormMat_nonneg A]
    have hQ1' : 0 < opNormMat Q + 1 := by linarith [opNormMat_nonneg Q]
    let ρ₁ := min (ρ₀ / Real.sqrt κBar)
      (min (s₀ / (2 * (opNormMat A + 1) * Real.sqrt κBar))
        (s₀ * lamMin / (4 * (opNormMat A + 1) * (opNormMat Q + 1) * Real.sqrt κBar)))
    have hρ₁_pos : 0 < ρ₁ := lt_min (div_pos hρ₀_pos hsqrt_pos)
      (lt_min (div_pos hs₀_pos (by positivity))
        (div_pos (mul_pos hs₀_pos hlamMin_pos) (by positivity)))
    refine ⟨ρ₀, hρ₀_pos, ρ₁, hρ₁_pos,
      (min_le_left _ _).trans (div_le_self hρ₀_pos.le hsqrt_ge),
      fun k hk_norm hk_E ↦ ⟨fun h0 ↦ absurd h0 hS0, ?_⟩⟩
    set RBar := LinearMap.range SBar.toEuclideanLin
    have hsqrt_mul_le : Real.sqrt κBar * ρ₁ ≤ ρ₀ :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hsqrt_pos.le).trans_eq
        (mul_div_cancel₀ _ hsqrt_pos.ne')
    have hstep_full : ∀ z ∈ qpPolyhedron A b,
        ‖z - xSol‖ ≤ Real.sqrt κBar * ρ₁ → equicorrelationSet A b z = Js →
        (∀ p : Fin m → ℝ, IsLINNLSSolution Q A b c z p → activeSet p = Js) ∧
        (slowDirection Q A b c z ≠ 0 →
          IsFullStep Q A b c z ∧ msdStep Q A b c z = msdParabolaStep Q A b c z ∧
          equicorrelationSet A b (msdNext Q A b c z) = Js ∧
          (quadFun Q c (msdNext Q A b c z) - quadFun Q c xSol ≤
            ((κBar - 1) / (κBar + 1)) ^ 2 * (quadFun Q c z - quadFun Q c xSol))) := by
      intro z hz hz_norm hz_E
      have hloc_z := (hloc z hz (hz_norm.trans hsqrt_mul_le)).2.2 hz_E
      refine ⟨hloc_z.1, fun hdz ↦ ?_⟩
      set d := slowDirection Q A b c z
      have hd_ker : ∀ i ∈ Js, (A *ᵥ d.ofLp) i = 0 := fun i hi ↦ by
        rw [hloc_z.2.1]; exact mulVec_compressedHessian_of_mem hi
      have hQd_eq : ⟪d, Q.toEuclideanLin d⟫_ℝ = ⟪d, SBar.toEuclideanLin d⟫_ℝ := by
        rw [compressedHessian_apply_of_mem_ker hd_ker,
          isSymm_toEuclideanLin (isSymm_nullProj A Js) d (Q.toEuclideanLin d),
          nullProj_apply_eq_self hd_ker]
      have hQd_pos : 0 < ⟪d, Q.toEuclideanLin d⟫_ℝ :=
        lt_of_lt_of_le (mul_pos hlamMin_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdz)))
          (hQd_eq ▸ (hS_range d ⟨xSol - z, hloc_z.2.1.symm⟩).1)
      have hparab_lt_top : msdParabolaStep Q A b c z < ⊤ := by
        rw [msdParabolaStep_def, ← ENNReal.ofReal_div_of_pos hQd_pos]; exact ENNReal.ofReal_lt_top
      have hparab_le : msdParabolaStep Q A b c z ≤ ENNReal.ofReal (1 / lamMin) := by
        rw [msdParabolaStep_def, ← ENNReal.ofReal_div_of_pos hQd_pos]
        exact ENNReal.ofReal_le_ofReal ((div_le_div_iff₀ hQd_pos hlamMin_pos).mpr
          (by linarith [hQd_eq ▸ (hS_range d ⟨xSol - z, hloc_z.2.1.symm⟩).1]))
      have hd_small : (opNormMat A + 1) * ‖d‖ ≤ s₀ * lamMin / 4 := by
        have h1 : ‖d‖ ≤ (opNormMat Q + 1) * (Real.sqrt κBar * ρ₁) := hloc_z.2.2.trans
          (mul_le_mul (by linarith) hz_norm (norm_nonneg _) hQ1'.le)
        calc (opNormMat A + 1) * ‖d‖
            ≤ ((opNormMat A + 1) * (opNormMat Q + 1) * Real.sqrt κBar) * ρ₁ := by nlinarith [hA1]
          _ ≤ ((opNormMat A + 1) * (opNormMat Q + 1) * Real.sqrt κBar) *
              (s₀ * lamMin / (4 * (opNormMat A + 1) * (opNormMat Q + 1) * Real.sqrt κBar)) :=
              mul_le_mul_of_nonneg_left
                ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
          _ = s₀ * lamMin / 4 := by field_simp [hA1.ne', hQ1'.ne', hsqrt_pos.ne']
      have hz_slack := half_slack_of_norm_sub_le hs₀_pos hs₀_le <| hz_norm.trans <| by
        calc Real.sqrt κBar * ρ₁ ≤ Real.sqrt κBar *
              (s₀ / (2 * (opNormMat A + 1) * Real.sqrt κBar)) :=
              mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hsqrt_pos.le
          _ = s₀ / (2 * (opNormMat A + 1)) := by field_simp [hA1.ne', hsqrt_pos.ne']
      have hfeas_gt : ENNReal.ofReal (1 / lamMin) < deltaFeas Q A b c z := by
        refine lt_of_lt_of_le
          ((ENNReal.ofReal_lt_ofReal_iff (div_pos zero_lt_two hlamMin_pos)).mpr
            (div_lt_div_of_pos_right (by norm_num) hlamMin_pos)) ?_
        rw [deltaFeas_def, Finset.le_inf_iff]; intro i hi
        have hiJs : i ∉ Js := hz_E ▸ (Finset.mem_sdiff.mp hi).2
        by_cases hAd : (A *ᵥ d.ofLp) i ≤ 0
        · rw [max_eq_left hAd, ENNReal.ofReal_zero, ENNReal.div_zero
            (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (half_pos hs₀_pos) (hz_slack i hiJs))).ne']
          exact le_top
        · push Not at hAd; rw [max_eq_right hAd.le, ← ENNReal.ofReal_div_of_pos hAd]
          refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hAd).mpr ?_)
          have hAd_le : (A *ᵥ d.ofLp) i ≤ s₀ * lamMin / 4 :=
            ((le_abs_self _).trans (abs_mulVec_apply_le_opNormMat A d i)).trans
              ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hd_small)
          calc (2 / lamMin) * (A *ᵥ d.ofLp) i
              ≤ (2 / lamMin) * (s₀ * lamMin / 4) := mul_le_mul_of_nonneg_left hAd_le (by positivity)
            _ = s₀ / 2 := by field_simp [hlamMin_pos.ne']; ring
            _ ≤ b i - (A *ᵥ z.ofLp) i := hz_slack i hiJs
      have hparab_lt_feas := lt_of_le_of_lt hparab_le hfeas_gt
      have hfull : IsFullStep Q A b c z := isFullStep_iff.mpr ⟨hdz, hparab_lt_feas.le⟩
      have hstep_eq := msdStep_eq_msdParabolaStep_of_isFullStep hfull
      have hstep_ne_top : msdStep Q A b c z ≠ ⊤ := hstep_eq ▸ hparab_lt_top.ne
      have hnext_eq : msdNext Q A b c z = z + (msdStep Q A b c z).toReal • d := by
        rw [msdNext_def]
        split_ifs with h <;> [exact absurd h (not_or.mpr ⟨hdz, hstep_ne_top⟩); rfl]
      have hnext_E : equicorrelationSet A b (msdNext Q A b c z) = Js := by
        refine Finset.Subset.antisymm (fun i hi ↦ ?_) ?_
        · by_contra hiJs
          exact (lt_b_of_lt_deltaFeas hz ENNReal.toReal_nonneg
            (by rw [ENNReal.ofReal_toReal hstep_ne_top, hstep_eq]; exact hparab_lt_feas)
            (hz_E ▸ hiJs)).ne (hnext_eq ▸ mem_equicorrelationSet_iff.mp hi)
        · have hact_eq : Js = activeSet (nnlsSolLI Q A b c z) :=
            (hloc_z.1 _ (isLINNLSSolution_nnlsSolLI hz)).symm
          rw [hact_eq]
          exact activeSet_subset_equicorrelationSet_msdNext hz
            (isLINNLSSolution_iff.mp (isLINNLSSolution_nnlsSolLI hz)).1
      have hrate : quadFun Q c (msdNext Q A b c z) - quadFun Q c xSol ≤
          ((κBar - 1) / (κBar + 1)) ^ 2 * (quadFun Q c z - quadFun Q c xSol) := by
        set e := z - xSol
        have hSe_eq : SBar.toEuclideanLin e = -d := by
          dsimp [SBar, Js, e]; rw [hloc_z.2.1, ← map_neg, neg_sub]
        have hSSe_eq : ⟪SBar.toEuclideanLin e, SBar.toEuclideanLin (SBar.toEuclideanLin e)⟫_ℝ =
            ⟪d, Q.toEuclideanLin d⟫_ℝ := by
          rw [hSe_eq, map_neg, inner_neg_left, inner_neg_right, neg_neg, hQd_eq]
        have hα_eq : (msdStep Q A b c z).toReal = ‖SBar.toEuclideanLin e‖ ^ 2 /
            ⟪SBar.toEuclideanLin e, SBar.toEuclideanLin (SBar.toEuclideanLin e)⟫_ℝ := by
          rw [hstep_eq, msdParabolaStep_def, ← ENNReal.ofReal_div_of_pos hQd_pos,
            ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hQd_pos.le),
            hSSe_eq, show ‖SBar.toEuclideanLin e‖ = ‖d‖ by rw [hSe_eq, norm_neg]]
        have he'_eq : msdNext Q A b c z - xSol =
            e - (msdStep Q A b c z).toReal • SBar.toEuclideanLin e := by
          rw [hnext_eq, hSe_eq, smul_neg, sub_neg_eq_add]; dsimp [e]; abel
        have hkant := hS_kant e; dsimp only at hkant
        rw [← hα_eq, ← he'_eq, Optimization.kantorovichRatio_def] at hkant
        rw [quadFun_sub_eq_compressedHessian_of_mem_face hQ hxSol hpSol hscc
            (fun i hi ↦ mem_equicorrelationSet_iff.mp (by rw [hnext_E]; exact hi)),
          quadFun_sub_eq_compressedHessian_of_mem_face hQ hxSol hpSol hscc
            (fun i hi ↦ mem_equicorrelationSet_iff.mp (by rw [hz_E]; exact hi))]
        exact hkant
      exact ⟨hfull, hstep_eq, hnext_E, hrate⟩
    have hind : ∀ r : ℕ,
        equicorrelationSet A b (msdIter Q A b c x₀ (k + r)) = Js ∧
        ‖msdIter Q A b c x₀ (k + r) - xSol‖ ≤ Real.sqrt κBar * ρ₁ ∧
        (msdIter Q A b c x₀ (k + r) - xSol) -
            RBar.starProjection (msdIter Q A b c x₀ (k + r) - xSol) =
          (msdIter Q A b c x₀ k - xSol) - RBar.starProjection (msdIter Q A b c x₀ k - xSol) := by
      intro r; induction r with
      | zero =>
        refine ⟨hk_E, ?_, rfl⟩
        simpa only [Nat.add_zero] using hk_norm.trans (le_mul_of_one_le_left hρ₁_pos.le hsqrt_ge)
      | succ r ih =>
        obtain ⟨hr_E, hr_norm, hr_orth⟩ := ih
        set zr := msdIter Q A b c x₀ (k + r)
        have hzr_feas := msdIter_mem_qpPolyhedron (Q := Q) (c := c) hx₀ (k + r)
        have hstep := hstep_full zr hzr_feas hr_norm hr_E
        have hsucc_eq : msdIter Q A b c x₀ (k + (r + 1)) = msdNext Q A b c zr := by
          rw [show k + (r + 1) = (k + r) + 1 by omega, msdIter_succ]
        have hnext_E : equicorrelationSet A b (msdNext Q A b c zr) = Js := by
          by_cases hdz : slowDirection Q A b c zr = 0
          · have hstay : msdNext Q A b c zr = zr := by
              rw [msdNext_def]; split_ifs with h <;> [rfl; exact absurd (Or.inl hdz) h]
            rwa [hstay]
          · exact (hstep.2 hdz).2.2.1
        have hnext_orth : (msdNext Q A b c zr - xSol) -
              RBar.starProjection (msdNext Q A b c zr - xSol) =
            (zr - xSol) - RBar.starProjection (zr - xSol) := by
          by_cases hdz : slowDirection Q A b c zr = 0
          · have hstay : msdNext Q A b c zr = zr := by
              rw [msdNext_def]; split_ifs with h <;> [rfl; exact absurd (Or.inl hdz) h]
            rw [hstay]
          · have hloc_z := (hloc zr hzr_feas (hr_norm.trans hsqrt_mul_le)).2.2 hr_E
            have hstep_ne := ((prop_descent_dichotomy hQ hx₀).2 xSol hxSol (k + r)).2 hdz
            have hnext_eq : msdNext Q A b c zr =
                zr + (msdStep Q A b c zr).toReal • slowDirection Q A b c zr := by
              rw [msdNext_def]
              split_ifs with h <;> [exact absurd h (not_or.mpr ⟨hdz, hstep_ne⟩); rfl]
            have hproj_d := Submodule.starProjection_eq_self_iff.mpr
              (show slowDirection Q A b c zr ∈ RBar from ⟨xSol - zr, hloc_z.2.1.symm⟩)
            rw [hnext_eq, show zr + (msdStep Q A b c zr).toReal • slowDirection Q A b c zr - xSol =
                (zr - xSol) + (msdStep Q A b c zr).toReal • slowDirection Q A b c zr by abel,
              map_add, map_smul, hproj_d]; abel
        have hnext_norm : ‖msdNext Q A b c zr - xSol‖ ≤ Real.sqrt κBar * ρ₁ := by
          let e_next := msdNext Q A b c zr - xSol; let e_k := msdIter Q A b c x₀ k - xSol
          have hfg_next := (face_growth hQ hxSol hpSol hscc fun i hi ↦
            mem_equicorrelationSet_iff.mp (by rw [hnext_E]; exact hi)).2 hS0
          have hfg_k := (face_growth hQ hxSol hpSol hscc fun i hi ↦
            mem_equicorrelationSet_iff.mp (by rw [hk_E]; exact hi)).2 hS0
          have hV_le : quadFun Q c (msdNext Q A b c zr) ≤
              quadFun Q c (msdIter Q A b c x₀ k) := by
            rw [← hsucc_eq]
            exact antitone_quadFun_msdIter hQ hx₀ (Nat.le_add_right k (r + 1))
          have heR_le :
              ‖RBar.starProjection e_next‖ ^ 2 ≤ κBar * ‖RBar.starProjection e_k‖ ^ 2 := by
            have h1 : (lamMin / 2) * ‖RBar.starProjection e_next‖ ^ 2 ≤
                (maxPosEigenvalue SBar / 2) * ‖RBar.starProjection e_k‖ ^ 2 := by
              linarith [hfg_next.1, hfg_k.2, hV_le]
            have h2 := (div_le_div_iff_of_pos_right (half_pos hlamMin_pos)).mpr h1
            have hdl : (lamMin / 2) * ‖RBar.starProjection e_next‖ ^ 2 / (lamMin / 2) =
                ‖RBar.starProjection e_next‖ ^ 2 :=
              mul_div_cancel_left₀ _ (half_pos hlamMin_pos).ne'
            have hdr : (maxPosEigenvalue SBar / 2) * ‖RBar.starProjection e_k‖ ^ 2 / (lamMin / 2) =
                κBar * ‖RBar.starProjection e_k‖ ^ 2 := by
              dsimp [κBar, lamMin]; rw [condRatio_def]; field_simp [hlamMin_pos.ne']
            linarith
          have hsq : ‖e_next‖ ^ 2 ≤ (Real.sqrt κBar * ρ₁) ^ 2 := by
            rw [norm_sq_eq_starProjection_add_sub RBar e_next, hnext_orth.trans hr_orth,
              mul_pow, Real.sq_sqrt (zero_le_one.trans hκBar_ge)]
            have h3 := le_mul_of_one_le_left
              (sq_nonneg ‖e_k - RBar.starProjection e_k‖) hκBar_ge
            have h4 := (norm_sq_eq_starProjection_add_sub RBar e_k).symm
            have h5 : κBar * ‖e_k‖ ^ 2 ≤ κBar * ρ₁ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk_norm 2)
                (zero_le_one.trans hκBar_ge)
            nlinarith
          exact le_of_sq_le_sq hsq (mul_nonneg hsqrt_pos.le hρ₁_pos.le)
        exact ⟨hsucc_eq.symm ▸ hnext_E, hsucc_eq.symm ▸ hnext_norm,
          hsucc_eq.symm ▸ hnext_orth.trans hr_orth⟩
    intro k' hk'
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk'; obtain ⟨hr_E, hr_norm, _⟩ := hind r
    have hstep := hstep_full _ (msdIter_mem_qpPolyhedron hx₀ (k + r)) hr_norm hr_E
    refine ⟨hr_E, hstep.1, hr_norm.trans hsqrt_mul_le, fun hd_ne ↦ ?_⟩
    obtain ⟨hfull, hmsd, _, hrate⟩ := hstep.2 hd_ne
    exact ⟨hfull, hmsd, fun _ ↦ by simpa only [msdIter_succ] using hrate⟩

/-- Finite active-set identification: under strict complementarity
at the limit `xSol`, for every radius `ρ₁ > 0` some MSD iterate lies within `ρ₁` of `xSol` and
attains the exact equicorrelation set `equicorrelationSet A b xSol`. -/
theorem prop_identification (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hxSol : IsQPOptimal Q A b c xSol) {pSol : Fin m → ℝ}
    (hpSol : IsLINNLSSolution Q A b c xSol pSol)
    (hscc : activeSet pSol = equicorrelationSet A b xSol)
    (hlim : Tendsto (msdIter Q A b c x₀) atTop (𝓝 xSol)) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    ∃ k : ℕ, equicorrelationSet A b (msdIter Q A b c x₀ k) = equicorrelationSet A b xSol ∧
      ‖msdIter Q A b c x₀ k - xSol‖ ≤ ρ₁ := by
  obtain ⟨ρ₀, hρ₀_pos, δ₀, hδ₀_pos, hloc⟩ := lem_localization hQ hxSol hpSol hscc
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually (Iic_mem_nhds (lt_min hρ₀_pos hρ₁)))
  by_contra hnone; push Not at hnone
  have hnorm_ge : ∀ r : ℕ,
      δ₀ ≤ ‖slowDirection Q A b c (msdIter Q A b c (msdIter Q A b c x₀ K₀) r)‖ := fun r ↦ by
    rw [← msdIter_add]; have hball := hK₀ (K₀ + r) (Nat.le_add_right K₀ r)
    exact (hloc _ (msdIter_mem_qpPolyhedron hx₀ (K₀ + r)) (hball.trans (min_le_left _ _))).2.1
      fun hE ↦ absurd (hball.trans (min_le_right _ _)) (not_le.mpr (hnone (K₀ + r) hE))
  have hd_ne : ∀ r : ℕ,
      slowDirection Q A b c (msdIter Q A b c (msdIter Q A b c x₀ K₀) r) ≠ 0 := fun r h0 ↦ by
    have := hnorm_ge r; rw [h0, norm_zero] at this; linarith
  have hfin : ∀ r : ℕ, msdStep Q A b c (msdIter Q A b c (msdIter Q A b c x₀ K₀) r) ≠ ⊤ := fun r ↦ by
    rw [← msdIter_add]
    exact ((prop_descent_dichotomy hQ hx₀).2 xSol hxSol (K₀ + r)).2
      (by rw [msdIter_add]; exact hd_ne r)
  have hbdd : BddBelow (Set.range fun r : ℕ ↦
      quadFun Q c (msdIter Q A b c (msdIter Q A b c x₀ K₀) r)) :=
    ⟨quadFun Q c xSol, by
      rintro _ ⟨r, rfl⟩; dsimp only; rw [← msdIter_add]
      exact ((prop_descent_dichotomy hQ hx₀).2 xSol hxSol (K₀ + r)).1⟩
  obtain ⟨_, K₁, htail⟩ := lem_tail_extraction hQ (msdIter_mem_qpPolyhedron hx₀ K₀)
    hfin ⟨δ₀, hδ₀_pos, hnorm_ge⟩ hbdd
  exact not_isBlockedTail_msdIter (msdIter Q A b c x₀ K₀) K₁ htail

/-- Global convergence of minimal selection descent: convergence on a feasible convex QP
admitting an optimal solution, together with finite active-set identification and the exact
Kantorovich linear rate on the optimal face under strict complementarity. -/
theorem thm_descent_convergence (hQ : Q.PosSemidef) (hx₀ : x₀ ∈ qpPolyhedron A b)
    (hopt : ∃ xMin, IsQPOptimal Q A b c xMin) :
    ∃ xSol : EuclideanSpace ℝ (Fin n),
      IsQPOptimal Q A b c xSol ∧
      Tendsto (msdIter Q A b c x₀) atTop (𝓝 xSol) ∧
      ((∃ K : ℕ, slowDirection Q A b c (msdIter Q A b c x₀ K) = 0 ∧
          xSol = msdIter Q A b c x₀ K) ∨
        ∀ k : ℕ, slowDirection Q A b c (msdIter Q A b c x₀ k) ≠ 0) ∧
      (∀ pSol : Fin m → ℝ, IsLINNLSSolution Q A b c xSol pSol →
        activeSet pSol = equicorrelationSet A b xSol →
        let Js := equicorrelationSet A b xSol
        let SBar := compressedHessian Q A Js
        ∃ K' : ℕ,
          (SBar = 0 → slowDirection Q A b c (msdIter Q A b c x₀ K') = 0) ∧
          (∀ k ≥ K', slowDirection Q A b c (msdIter Q A b c x₀ k) ≠ 0 →
            equicorrelationSet A b (msdIter Q A b c x₀ k) = Js ∧
            activeSet (nnlsSolLI Q A b c (msdIter Q A b c x₀ k)) = Js ∧
            (∀ p : Fin m → ℝ, IsLINNLSSolution Q A b c (msdIter Q A b c x₀ k) p →
              activeSet p = Js) ∧
            msdStep Q A b c (msdIter Q A b c x₀ k) =
              msdParabolaStep Q A b c (msdIter Q A b c x₀ k) ∧
            (SBar ≠ 0 →
              quadFun Q c (msdIter Q A b c x₀ (k + 1)) - quadFun Q c xSol ≤
                ((condRatio SBar - 1) / (condRatio SBar + 1)) ^ 2 *
                  (quadFun Q c (msdIter Q A b c x₀ k) - quadFun Q c xSol)))) := by
  obtain ⟨xMin, hxMin⟩ := hopt
  have hpart1 : ∃ xSol : EuclideanSpace ℝ (Fin n),
      IsQPOptimal Q A b c xSol ∧
      Tendsto (msdIter Q A b c x₀) atTop (𝓝 xSol) ∧
      ((∃ K : ℕ, slowDirection Q A b c (msdIter Q A b c x₀ K) = 0 ∧
          xSol = msdIter Q A b c x₀ K) ∨
        ∀ k : ℕ, slowDirection Q A b c (msdIter Q A b c x₀ k) ≠ 0) := by
    by_cases hstop : ∃ K : ℕ, slowDirection Q A b c (msdIter Q A b c x₀ K) = 0
    · obtain ⟨K, hK⟩ := hstop
      exact ⟨msdIter Q A b c x₀ K,
        (slowDirection_eq_zero_iff_isQPOptimal hQ (msdIter_mem_qpPolyhedron hx₀ K)).mp hK,
        tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦
          msdIter_eq_self_of_slowDirection_eq_zero hK k hk, Or.inl ⟨K, hK, rfl⟩⟩
    · push Not at hstop
      obtain ⟨_, _, xSol, hxSol, hlim⟩ := lem_finite_length hQ hx₀ hxMin
      exact ⟨xSol, hxSol, hlim, Or.inr hstop⟩
  obtain ⟨xSol, hxSol, hlim, hcases⟩ := hpart1
  refine ⟨xSol, hxSol, hlim, hcases, fun pSol hpSol hscc ↦ ?_⟩
  obtain ⟨_, _, ρ₁, hρ₁_pos, _, habs⟩ := lem_absorbing hQ hx₀ hxSol hpSol hscc
  obtain ⟨K', hK'_E, hK'_norm⟩ := prop_identification hQ hx₀ hxSol hpSol hscc hlim hρ₁_pos
  obtain ⟨hS0, htail⟩ := habs K' hK'_norm hK'_E
  refine ⟨K', hS0, fun k hk hdk ↦ ?_⟩
  obtain ⟨hk_E, hk_LI, _, hstep⟩ := htail k hk
  obtain ⟨_, hmsd, hrate⟩ := hstep hdk
  exact ⟨hk_E, hk_LI _ (isLINNLSSolution_nnlsSolLI (msdIter_mem_qpPolyhedron hx₀ k)),
    hk_LI, hmsd, hrate⟩

end IdentificationAndRate

/-! ### Section 6.2: PDE-constrained optimization (PDECO) reduced QP -/

section PDECOReducedQP

/-- Discrete PDE-constrained optimal control objective:
`(1 / 2) * ⟪y - yd, My (y - yd)⟫_ℝ + (β / 2) * ⟪u, Mu u⟫_ℝ`. -/
def ocDiscreteObj {N : ℕ} (My Mu : Matrix (Fin N) (Fin N) ℝ) (β : ℝ)
    (yd y u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * ⟪y - yd, My.toEuclideanLin (y - yd)⟫_ℝ + (β / 2 : ℝ) * ⟪u, Mu.toEuclideanLin u⟫_ℝ

theorem ocDiscreteObj_def {N : ℕ} (My Mu : Matrix (Fin N) (Fin N) ℝ) (β : ℝ)
    (yd y u : EuclideanSpace ℝ (Fin N)) :
    ocDiscreteObj My Mu β yd y u = (1 / 2 : ℝ) * ⟪y - yd, My.toEuclideanLin (y - yd)⟫_ℝ +
      (β / 2 : ℝ) * ⟪u, Mu.toEuclideanLin u⟫_ℝ := by rfl

/-- Reduced Hessian `Q_red = Gᵀ * My * G + β • Mu`. -/
def ocReducedHessian {N : ℕ} (G My Mu : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Gᵀ * My * G + β • Mu

theorem ocReducedHessian_def {N : ℕ} (G My Mu : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) :
    ocReducedHessian G My Mu β = Gᵀ * My * G + β • Mu := by rfl

/-- Reduced linear objective term `c_red = -(Gᵀ * My) yd`. -/
def ocReducedLinear {N : ℕ} (G My : Matrix (Fin N) (Fin N) ℝ) (yd : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  -(Gᵀ * My).toEuclideanLin yd

theorem ocReducedLinear_def {N : ℕ} (G My : Matrix (Fin N) (Fin N) ℝ)
    (yd : EuclideanSpace ℝ (Fin N)) :
    ocReducedLinear G My yd = -(Gᵀ * My).toEuclideanLin yd := by rfl

/-- Box constraint matrix `[I; -I] : Matrix (Fin (N + N)) (Fin N) ℝ` encoding `ua ≤ u ≤ ub`. -/
def boxConstraintMat (N : ℕ) : Matrix (Fin (N + N)) (Fin N) ℝ :=
  Matrix.of fun i j ↦ match finSumFinEquiv.symm i with
    | Sum.inl k => if k = j then 1 else 0
    | Sum.inr k => if k = j then -1 else 0

theorem boxConstraintMat_def (N : ℕ) :
    boxConstraintMat N = Matrix.of fun i j ↦ match finSumFinEquiv.symm i with
      | Sum.inl k => if k = j then 1 else 0
      | Sum.inr k => if k = j then -1 else 0 := by rfl

@[simp] theorem boxConstraintMat_apply_castAdd (N : ℕ) (k j : Fin N) :
    boxConstraintMat N (Fin.castAdd N k) j = if k = j then 1 else 0 := by
  rw [boxConstraintMat_def, Matrix.of_apply, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]

@[simp] theorem boxConstraintMat_apply_addNat (N : ℕ) (k j : Fin N) :
    boxConstraintMat N (Fin.addNat k N) j = if k = j then -1 else 0 := by
  rw [boxConstraintMat_def, Matrix.of_apply, ← Fin.natAdd_eq_addNat,
    ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]

theorem boxConstraintMat_apply_natAdd (N : ℕ) (k j : Fin N) :
    boxConstraintMat N (Fin.natAdd N k) j = if k = j then -1 else 0 := by
  rw [Fin.natAdd_eq_addNat, boxConstraintMat_apply_addNat]

@[simp] theorem boxConstraintMat_mulVec_castAdd (N : ℕ) (u : Fin N → ℝ) (k : Fin N) :
    (boxConstraintMat N *ᵥ u) (Fin.castAdd N k) = u k := by
  rw [Matrix.mulVec, dotProduct]; simp_rw [boxConstraintMat_apply_castAdd]; simp

@[simp] theorem boxConstraintMat_mulVec_addNat (N : ℕ) (u : Fin N → ℝ) (k : Fin N) :
    (boxConstraintMat N *ᵥ u) (Fin.addNat k N) = -u k := by
  rw [Matrix.mulVec, dotProduct]; simp_rw [boxConstraintMat_apply_addNat]; simp

theorem boxConstraintMat_mulVec_natAdd (N : ℕ) (u : Fin N → ℝ) (k : Fin N) :
    (boxConstraintMat N *ᵥ u) (Fin.natAdd N k) = -u k := by
  rw [Fin.natAdd_eq_addNat, boxConstraintMat_mulVec_addNat]

/-- Box constraint right-hand side `(ub • 1; -ua • 1) : Fin (N + N) → ℝ`. -/
def boxBoundVec (N : ℕ) (ua ub : ℝ) : Fin (N + N) → ℝ :=
  fun i ↦ match finSumFinEquiv.symm i with | Sum.inl _ => ub | Sum.inr _ => -ua

theorem boxBoundVec_def (N : ℕ) (ua ub : ℝ) :
    boxBoundVec N ua ub = fun i ↦ match finSumFinEquiv.symm i with
      | Sum.inl _ => ub | Sum.inr _ => -ua := by rfl

@[simp] theorem boxBoundVec_castAdd (N : ℕ) (ua ub : ℝ) (k : Fin N) :
    boxBoundVec N ua ub (Fin.castAdd N k) = ub := by
  rw [boxBoundVec_def]; dsimp only; rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]

@[simp] theorem boxBoundVec_addNat (N : ℕ) (ua ub : ℝ) (k : Fin N) :
    boxBoundVec N ua ub (Fin.addNat k N) = -ua := by
  rw [boxBoundVec_def]; dsimp only
  rw [← Fin.natAdd_eq_addNat, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]

theorem boxBoundVec_natAdd (N : ℕ) (ua ub : ℝ) (k : Fin N) :
    boxBoundVec N ua ub (Fin.natAdd N k) = -ua := by
  rw [Fin.natAdd_eq_addNat, boxBoundVec_addNat]

theorem mem_qpPolyhedron_box_iff {N : ℕ} {ua ub : ℝ} {u : EuclideanSpace ℝ (Fin N)} :
    u ∈ qpPolyhedron (boxConstraintMat N) (boxBoundVec N ua ub) ↔
      ∀ k : Fin N, ua ≤ u k ∧ u k ≤ ub := by
  rw [mem_qpPolyhedron_iff]
  refine ⟨fun h k ↦ ?_, fun h i ↦ ?_⟩
  · have hup := h (Fin.castAdd N k); have hlo := h (Fin.natAdd N k)
    simp only [boxConstraintMat_mulVec_castAdd, boxBoundVec_castAdd,
      boxConstraintMat_mulVec_natAdd, boxBoundVec_natAdd, neg_le_neg_iff] at hup hlo
    exact ⟨hlo, hup⟩
  · rw [← finSumFinEquiv.apply_symm_apply i]
    cases finSumFinEquiv.symm i with
    | inl k =>
      rw [finSumFinEquiv_apply_left, boxConstraintMat_mulVec_castAdd, boxBoundVec_castAdd]
      exact (h k).2
    | inr k =>
      rw [finSumFinEquiv_apply_right, boxConstraintMat_mulVec_natAdd, boxBoundVec_natAdd,
        neg_le_neg_iff]
      exact (h k).1

/-- Equivalence between the discrete PDECO equality-constrained problem
and the reduced unconstrained-state QP. -/
theorem ocDiscrete_eq_ocReduced {N : ℕ} (K B G My Mu : Matrix (Fin N) (Fin N) ℝ) (β : ℝ)
    (yd y u : EuclideanSpace ℝ (Fin N)) (hK : IsUnit K.det) (hG : G = K⁻¹ * B)
    (hMy : My.IsSymm) :
    (K *ᵥ y.ofLp = B *ᵥ u.ofLp ↔ y = G.toEuclideanLin u) ∧
    (y = G.toEuclideanLin u →
      ocDiscreteObj My Mu β yd y u =
        quadFun (ocReducedHessian G My Mu β) (ocReducedLinear G My yd) u +
          (1 / 2 : ℝ) * ⟪yd, My.toEuclideanLin yd⟫_ℝ) := by
  refine ⟨⟨fun hKy ↦ ?_, fun hy ↦ ?_⟩, fun hy ↦ ?_⟩
  · apply WithLp.ofLp_injective 2
    rw [toEuclideanLin_apply_coord, hG, ← Matrix.mulVec_mulVec, ← hKy, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul K hK, Matrix.one_mulVec]
  · have hy_coord : y.ofLp = (K⁻¹ * B) *ᵥ u.ofLp := by rw [hy, ← hG, toEuclideanLin_apply_coord]
    rw [hy_coord, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv K hK, Matrix.one_mul]
  · rw [hy, ocDiscreteObj_def, quadFun_def, ocReducedHessian_def, ocReducedLinear_def]
    have h1 : ⟪G.toEuclideanLin u, My.toEuclideanLin (G.toEuclideanLin u)⟫_ℝ =
        ⟪u, (Gᵀ * My * G).toEuclideanLin u⟫_ℝ := by
      rw [real_inner_comm, ← inner_transpose_toEuclideanLin G, real_inner_comm]
      congr 1; apply WithLp.ofLp_injective 2; simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have h2 : ⟪G.toEuclideanLin u, My.toEuclideanLin yd⟫_ℝ =
        ⟪(Gᵀ * My).toEuclideanLin yd, u⟫_ℝ := by
      rw [real_inner_comm, ← inner_transpose_toEuclideanLin G]; congr 1
      apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]
    have h3 : ⟪yd, My.toEuclideanLin (G.toEuclideanLin u)⟫_ℝ =
        ⟪(Gᵀ * My).toEuclideanLin yd, u⟫_ℝ := by
      rw [isSymm_toEuclideanLin hMy, real_inner_comm, h2]
    have h4 : (Gᵀ * My * G + β • Mu).toEuclideanLin u =
        (Gᵀ * My * G).toEuclideanLin u + β • Mu.toEuclideanLin u := by
      apply WithLp.ofLp_injective 2; simp
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4, inner_add_right,
      inner_smul_right, inner_neg_left]; ring

/-- Strict positive definiteness of the reduced Hessian `Q_red = Gᵀ * My * G + β • Mu` when
`My` is SPSD, `Mu` is SPD, and `β > 0`. -/
theorem posDef_ocReducedHessian {N : ℕ} (G My Mu : Matrix (Fin N) (Fin N) ℝ) {β : ℝ}
    (hMy : My.PosSemidef) (hMu : Mu.PosDef) (hβ : 0 < β) :
    (ocReducedHessian G My Mu β).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · simp only [ocReducedHessian_def, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [(isSymm_of_posSemidef hMy).eq, (isSymm_of_posSemidef hMu.posSemidef).eq]
  · rw [ocReducedHessian_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hquad1 : 0 ≤ star x ⬝ᵥ (Gᵀ * My * G) *ᵥ x := by
      have heq : star x ⬝ᵥ (Gᵀ * My * G) *ᵥ x = star (G *ᵥ x) ⬝ᵥ My *ᵥ (G *ᵥ x) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, star_trivial,
          star_trivial, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [heq]; exact hMy.dotProduct_mulVec_nonneg (G *ᵥ x)
    linarith [mul_pos hβ (hMu.dotProduct_mulVec_pos hx)]

/-- Whenever `ua < ub`, any subset of `equicorrelationSet` at `u` for the box constraints has
linearly independent rows (`(LI)` holds unconditionally on the box polyhedron). -/
theorem hasLinearIndependentRows_box_of_mem {N : ℕ} {ua ub : ℝ} (hua : ua < ub)
    {u : EuclideanSpace ℝ (Fin N)} {J : Finset (Fin (N + N))}
    (hJ : J ⊆ equicorrelationSet (boxConstraintMat N) (boxBoundVec N ua ub) u) :
    HasLinearIndependentRows (boxConstraintMat N) J := by
  rw [hasLinearIndependentRows_def, Fintype.linearIndependent_iff]
  have hnot_both : ∀ k : Fin N, ¬ (Fin.castAdd N k ∈ J ∧ Fin.natAdd N k ∈ J) :=
    fun k ⟨h1, h2⟩ ↦ by
      have he1 := mem_equicorrelationSet_iff.mp (hJ h1)
      have he2 := mem_equicorrelationSet_iff.mp (hJ h2)
      simp only [boxConstraintMat_mulVec_castAdd, boxBoundVec_castAdd,
        boxConstraintMat_mulVec_natAdd, boxBoundVec_natAdd] at he1 he2; linarith
  have hzero_other : ∀ (k : Fin N) (j' : J),
      j'.1 ≠ Fin.castAdd N k → j'.1 ≠ Fin.natAdd N k → boxConstraintMat N j'.1 k = 0 := by
    intro k j' h1 h2; obtain ⟨s, hs⟩ := finSumFinEquiv.surjective j'.1
    rcases s with k' | k'
    · have hk' : j'.1 = Fin.castAdd N k' := hs.symm.trans (finSumFinEquiv_apply_left k')
      rw [hk', boxConstraintMat_apply_castAdd]; split_ifs with h
      · exact absurd (hk'.trans (congrArg (Fin.castAdd N) h)) h1
      · rfl
    · have hk' : j'.1 = Fin.natAdd N k' := hs.symm.trans (finSumFinEquiv_apply_right k')
      rw [hk', boxConstraintMat_apply_natAdd]; split_ifs with h
      · exact absurd (hk'.trans (congrArg (Fin.natAdd N) h)) h2
      · rfl
  intro g hg j
  have hcoord : ∀ k : Fin N, ∑ j' : J, g j' * boxConstraintMat N j'.1 k = 0 := fun k ↦ by
    simpa [WithLp.ofLp_sum, Finset.sum_apply, ofLp_rowVec, smul_eq_mul] using
      congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v k) hg
  obtain ⟨s, hs⟩ := finSumFinEquiv.surjective j.1
  rcases s with k | k
  · have hj_eq : j.1 = Fin.castAdd N k := hs.symm.trans (finSumFinEquiv_apply_left k)
    have hsum := hcoord k
    rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
        rw [hzero_other k j' (fun h ↦ hj' (Subtype.ext (h.trans hj_eq.symm)))
          (fun h ↦ hnot_both k ⟨hj_eq ▸ j.2, h ▸ j'.2⟩), mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ j) hnot), hj_eq, boxConstraintMat_apply_castAdd] at hsum
    simpa using hsum
  · have hj_eq : j.1 = Fin.natAdd N k := hs.symm.trans (finSumFinEquiv_apply_right k)
    have hsum := hcoord k
    rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
        rw [hzero_other k j' (fun h ↦ hnot_both k ⟨h ▸ j'.2, hj_eq ▸ j.2⟩)
          (fun h ↦ hj' (Subtype.ext (h.trans hj_eq.symm))), mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ j) hnot), hj_eq, boxConstraintMat_apply_natAdd] at hsum
    simpa using hsum

/-- The box midpoint `(1 / 2) * (ua + ub)` is feasible whenever `ua ≤ ub`. -/
theorem midpoint_mem_qpPolyhedron_box {N : ℕ} {ua ub : ℝ} (hua : ua ≤ ub) :
    (WithLp.toLp 2 (fun _ : Fin N ↦ (1 / 2 : ℝ) * (ua + ub))) ∈
      qpPolyhedron (boxConstraintMat N) (boxBoundVec N ua ub) := by
  rw [mem_qpPolyhedron_box_iff]; intro k
  change ua ≤ (1 / 2 : ℝ) * (ua + ub) ∧ (1 / 2 : ℝ) * (ua + ub) ≤ ub
  exact ⟨by linarith, by linarith⟩

/-- Convergence of MSD on the PDE-constrained optimal control reduced QP:
the reduced Hessian is SPD, every MSD iterate from the box midpoint satisfies box bounds with
linearly independent active constraints, the iterates converge to the unique optimal control
`uSol` yielding the unique minimizer of the discrete PDECO problem, and
under strict complementarity finite active-set identification and the Kantorovich linear rate
hold. -/
theorem pdeco_reduced_qp_convergence {N : ℕ} (K B G My Mu : Matrix (Fin N) (Fin N) ℝ)
    (β ua ub : ℝ) (yd : EuclideanSpace ℝ (Fin N)) (hK : IsUnit K.det) (hG : G = K⁻¹ * B)
    (hMy : My.PosSemidef) (hMu : Mu.PosDef) (hβ : 0 < β) (hua : ua < ub) :
    let Qred := ocReducedHessian G My Mu β
    let cred := ocReducedLinear G My yd
    let Abox := boxConstraintMat N
    let bbox := boxBoundVec N ua ub
    let u₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) * (ua + ub)
    Qred.PosDef ∧
      u₀ ∈ qpPolyhedron Abox bbox ∧
      (∀ k : ℕ,
        (∀ i : Fin N, ua ≤ msdIter Qred Abox bbox cred u₀ k i ∧
          msdIter Qred Abox bbox cred u₀ k i ≤ ub) ∧
        HasLinearIndependentRows Abox
          (equicorrelationSet Abox bbox (msdIter Qred Abox bbox cred u₀ k))) ∧
      ∃! uSol : EuclideanSpace ℝ (Fin N),
        IsQPOptimal Qred Abox bbox cred uSol ∧
        K *ᵥ (G.toEuclideanLin uSol).ofLp = B *ᵥ uSol.ofLp ∧
        (∀ i : Fin N, ua ≤ uSol i ∧ uSol i ≤ ub) ∧
        (∀ y u : EuclideanSpace ℝ (Fin N),
          K *ᵥ y.ofLp = B *ᵥ u.ofLp → (∀ i : Fin N, ua ≤ u i ∧ u i ≤ ub) →
            ocDiscreteObj My Mu β yd (G.toEuclideanLin uSol) uSol ≤
              ocDiscreteObj My Mu β yd y u) ∧
        Tendsto (msdIter Qred Abox bbox cred u₀) atTop (𝓝 uSol) ∧
        ((∃ Kstop : ℕ,
            slowDirection Qred Abox bbox cred (msdIter Qred Abox bbox cred u₀ Kstop) = 0 ∧
            uSol = msdIter Qred Abox bbox cred u₀ Kstop) ∨
          ∀ k : ℕ, slowDirection Qred Abox bbox cred (msdIter Qred Abox bbox cred u₀ k) ≠ 0) ∧
        (∀ pSol : Fin (N + N) → ℝ, IsLINNLSSolution Qred Abox bbox cred uSol pSol →
          activeSet pSol = equicorrelationSet Abox bbox uSol →
          let Js := equicorrelationSet Abox bbox uSol
          let SBar := compressedHessian Qred Abox Js
          ∃ K' : ℕ,
            (SBar = 0 → slowDirection Qred Abox bbox cred (msdIter Qred Abox bbox cred u₀ K') = 0) ∧
            (∀ k ≥ K', slowDirection Qred Abox bbox cred (msdIter Qred Abox bbox cred u₀ k) ≠ 0 →
              equicorrelationSet Abox bbox (msdIter Qred Abox bbox cred u₀ k) = Js ∧
              activeSet (nnlsSolLI Qred Abox bbox cred (msdIter Qred Abox bbox cred u₀ k)) = Js ∧
              (∀ p : Fin (N + N) → ℝ,
                IsLINNLSSolution Qred Abox bbox cred (msdIter Qred Abox bbox cred u₀ k) p →
                activeSet p = Js) ∧
              msdStep Qred Abox bbox cred (msdIter Qred Abox bbox cred u₀ k) =
                msdParabolaStep Qred Abox bbox cred (msdIter Qred Abox bbox cred u₀ k) ∧
              (SBar ≠ 0 →
                quadFun Qred cred (msdIter Qred Abox bbox cred u₀ (k + 1)) -
                    quadFun Qred cred uSol ≤
                  ((condRatio SBar - 1) / (condRatio SBar + 1)) ^ 2 *
                    (quadFun Qred cred (msdIter Qred Abox bbox cred u₀ k) -
                      quadFun Qred cred uSol)))) := by
  dsimp only
  set Qred := ocReducedHessian G My Mu β; set cred := ocReducedLinear G My yd
  set Abox := boxConstraintMat N; set bbox := boxBoundVec N ua ub
  set u₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) * (ua + ub)
  have hQred_pd := posDef_ocReducedHessian G My Mu hMy hMu hβ
  have hu₀_mem : u₀ ∈ qpPolyhedron Abox bbox := midpoint_mem_qpPolyhedron_box hua.le
  obtain ⟨uEx, huEx_opt, huEx_uniq⟩ :=
    existsUnique_isQPOptimal_of_posDef hQred_pd cred ⟨u₀, hu₀_mem⟩
  obtain ⟨uSol, huSol_opt, hlim, hcases, hrate⟩ :=
    thm_descent_convergence hQred_pd.posSemidef hu₀_mem ⟨uEx, huEx_opt⟩
  have heq_disc := fun y u ↦ ocDiscrete_eq_ocReduced K B G My Mu β yd y u hK hG
    (isSymm_of_posSemidef hMy)
  refine ⟨hQred_pd, hu₀_mem, fun k ↦
      ⟨mem_qpPolyhedron_box_iff.mp (msdIter_mem_qpPolyhedron (Q := Qred) (c := cred) hu₀_mem k),
        hasLinearIndependentRows_box_of_mem hua Finset.Subset.rfl⟩,
    uSol, ⟨huSol_opt, (heq_disc (G.toEuclideanLin uSol) uSol).1.mpr rfl,
      mem_qpPolyhedron_box_iff.mp (isQPOptimal_iff.mp huSol_opt).1, fun y u hy_eq hu_box ↦ by
        rw [(heq_disc (G.toEuclideanLin uSol) uSol).2 rfl,
          (heq_disc y u).2 ((heq_disc y u).1.mp hy_eq)]
        linarith [(isQPOptimal_iff.mp huSol_opt).2 u (mem_qpPolyhedron_box_iff.mpr hu_box)],
      hlim, hcases, hrate⟩, fun u' hu' ↦ (huEx_uniq u' hu'.1).trans (huEx_uniq uSol huSol_opt).symm⟩

end PDECOReducedQP

end Papers.arxiv_2610_30300
