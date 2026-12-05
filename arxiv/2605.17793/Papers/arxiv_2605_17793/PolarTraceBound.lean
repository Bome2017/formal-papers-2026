module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang,
   "Convergence Analysis of Two Alternating Iterative Schemes for Tucker Decomposition",
   arXiv:2605.17793, https://arxiv.org/abs/2605.17793. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17793.SubspaceAngles

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Extreme Singular Value Approximation via Matrix Traces

Trace-norm maximization over matrices with unitary columns, Lipschitz continuity of `traceNorm`,
extreme singular value bounds (`opNormMat` and `sigmaMin`), and two-sided trace-polar
perturbation estimates (`eq:polar2max`).

## Main declarations

* `Papers.arxiv_2605_17793.traceNorm`, `Papers.arxiv_2605_17793.abs_traceNorm_sub_le`,
  `Papers.arxiv_2605_17793.polar2max_le`, `Papers.arxiv_2605_17793.polar2max_eq_iff`,
  `Papers.arxiv_2605_17793.polar2max_isGreatest`: nuclear norm, Lipschitz continuity, and trace
  maximization over `Matrix.IsUnitaryCols`.
* `Papers.arxiv_2605_17793.sigmaMin`, `Papers.arxiv_2605_17793.opNormMat`,
  `Papers.arxiv_2605_17793.opNormMat_le_frobenius`,
  `Papers.arxiv_2605_17793.sigmaMin_eq_zero_of_rank_lt`,
  `Papers.arxiv_2605_17793.polar2max_lower`, `Papers.arxiv_2605_17793.polar2max_upper`,
  `Papers.arxiv_2605_17793.lm_polar2max'`: extreme singular value trace perturbation bounds.

## Source correspondence

- Section `sec:angle-space` (`TDm.tex`, `arXiv:2605.17793`): `\label{lm:polar2max}`,
  `\label{eq:polar2max}`.

## Formalization Notes

- `\label{lm:polar2max}`(a,c) and `\label{lm:polar2max'}` (`TDm.tex:536-571`, `arXiv:2605.17793`):
  when extending the real-field formulation to `ℂ`, `tr(Pᴴ B)` is written without `Re(·)` in the
  inequality `tr(Pᴴ B) ≤ ‖B‖_tr`, maximization, and trace gap `η = ‖B‖_tr - tr(Pᴴ B)`. For general
  `B ∈ ℂ^{n × k}` and `P ∈ St(k, n)`, `tr(Pᴴ B)` need not be real (`polar2max_trace_not_real` gives
  a full-rank `2 × 1` counterexample with `1 ≤ k < n`); `polar2max_le`, `polar2max_isGreatest`, and
  `lm_polar2max'` state the sharp real-part bounds (alongside
  `norm_trace_conjTranspose_mul_le_traceNorm` and complex-equality
  `trace_conjTranspose_mul_eq_traceNorm_iff`), while `im_trace_conjTranspose_mul_hermitian_mul`
  confirms `tr(Pᴴ (H P))` is automatically real whenever `H` is Hermitian (as in Section 5). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_17793

open Matrix Module
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Trace norm maximization over `Matrix.IsUnitaryCols` -/

/-- The trace (nuclear) norm of a complex `n × k` matrix. -/
noncomputable def traceNorm {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
    (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin n)) B.toEuclideanLin

/-- Definitional expansion of `traceNorm`. -/
theorem traceNorm_def {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) :
    traceNorm B = TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
      (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin n)) B.toEuclideanLin := by rfl

/-- The trace norm equals the sum of the first `k` singular values. -/
theorem traceNorm_eq_sum_singularValues {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) :
    traceNorm B = ∑ i : Fin k, B.toEuclideanLin.singularValues i := by
  rw [traceNorm_def, TauCeti.UnitarilyInvariantSeminorm.nuclear_apply]
  exact (B.toEuclideanLin.sum_fin_singularValues id rfl).symm.trans
    (Fintype.sum_equiv (finCongr finrank_euclideanSpace_fin) _ _ fun _ ↦ rfl)

/-- Lipschitz bound on `traceNorm`: `|traceNorm A - traceNorm B| ≤ √k * ‖A - B‖_F`. -/
theorem abs_traceNorm_sub_le {n k : ℕ} (A B : Matrix (Fin n) (Fin k) ℂ) :
    |traceNorm A - traceNorm B| ≤ √k * ‖A - B‖ := by
  have hle_frob (C : Matrix (Fin n) (Fin k) ℂ) : traceNorm C ≤ √k * ‖C‖ := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
      (f := fun i : Fin k ↦ C.toEuclideanLin.singularValues i)
    rw [Finset.card_fin] at hcs
    have hfrob : ∑ i : Fin k, C.toEuclideanLin.singularValues i ^ 2 = ‖C‖ ^ 2 := by
      rw [frobenius_norm_eq_uiFrobenius, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
        finrank_euclideanSpace_fin]
    rw [hfrob, ← traceNorm_eq_sum_singularValues] at hcs
    have hsqrt : traceNorm C ^ 2 ≤ (√k * ‖C‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      exact hcs
    exact (pow_le_pow_iff_left₀ (by
      rw [traceNorm_eq_sum_singularValues]
      exact Finset.sum_nonneg fun _ _ ↦ LinearMap.singularValues_nonneg _ _)
      (by positivity) two_ne_zero).mp hsqrt
  have hsub (X Y : Matrix (Fin n) (Fin k) ℂ) : traceNorm X - traceNorm Y ≤ traceNorm (X - Y) := by
    let N := TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
      (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin n))
    have hadd : N X.toEuclideanLin ≤ N (X - Y).toEuclideanLin + N Y.toEuclideanLin := by
      have htri := map_add_le_add N (X - Y).toEuclideanLin Y.toEuclideanLin
      rwa [← map_add, sub_add_cancel] at htri
    rw [traceNorm_def, traceNorm_def, traceNorm_def]
    linarith
  refine abs_sub_le_iff.mpr ⟨(hsub A B).trans (hle_frob (A - B)), ?_⟩
  simpa only [norm_sub_rev] using (hsub B A).trans (hle_frob (B - A))

/-- Continuity of `traceNorm`. -/
theorem continuous_traceNorm (n k : ℕ) : Continuous (traceNorm (n := n) (k := k)) :=
  Metric.continuous_iff.mpr fun A ε hε ↦ by
    refine ⟨ε / (√k + 1), div_pos hε (by positivity), fun B hB ↦ ?_⟩
    rw [dist_eq_norm] at hB
    rw [Real.dist_eq]
    calc |traceNorm B - traceNorm A| ≤ √k * ‖B - A‖ := abs_traceNorm_sub_le B A
      _ < √k * (ε / (√k + 1)) + ε / (√k + 1) := by
          have h1 : √k * ‖B - A‖ ≤ √k * (ε / (√k + 1)) :=
            mul_le_mul_of_nonneg_left hB.le (Real.sqrt_nonneg _)
          linarith [div_pos hε (by positivity : (0 : ℝ) < √k + 1)]
      _ = ε := by field_simp

private lemma trace_conjTranspose_mul_eq_sum_inner {n k : ℕ}
    (P B : Matrix (Fin n) (Fin k) ℂ) :
    (Pᴴ * B).trace = ∑ i : Fin k,
      ⟪P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i),
        B.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ i)⟫_ℂ := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, PiLp.inner_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, mul_comm]

/-- For any `P` with unitary columns, `‖(Pᴴ * B).trace‖ ≤ traceNorm B`. -/
theorem norm_trace_conjTranspose_mul_le_traceNorm {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ)
    {P : Matrix (Fin n) (Fin k) ℂ} (hP : P.IsUnitaryCols) :
    ‖(Pᴴ * B).trace‖ ≤ traceNorm B := by
  rw [trace_conjTranspose_mul_eq_sum_inner]
  have hu := (isUnitaryCols_col_orthonormal_span hP).1
  have hv : Orthonormal ℂ (EuclideanSpace.basisFun (Fin k) ℂ) :=
    (EuclideanSpace.basisFun (Fin k) ℂ).orthonormal
  have hky := B.toEuclideanLin.norm_sum_inner_le_kyFanSum hu hv
  rwa [Fintype.card_fin, LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range,
    ← traceNorm_eq_sum_singularValues] at hky

/-- Upper bound on trace pairing: for any `P` with unitary columns,
`re tr(Pᴴ * B) ≤ traceNorm B`. -/
theorem polar2max_le {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) : RCLike.re (Pᴴ * B).trace ≤ traceNorm B :=
  (RCLike.re_le_norm _).trans (norm_trace_conjTranspose_mul_le_traceNorm B hP)

/-- Equality characterization in the trace-norm maximization: for `P` with unitary columns,
`re tr(Pᴴ * B) = traceNorm B ↔ IsPolarFactor B P`. -/
theorem polar2max_eq_iff {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) :
    RCLike.re (Pᴴ * B).trace = traceNorm B ↔ IsPolarFactor B P := by
  let v := B.toEuclideanLin.rightSingularBasis
  let u := B.toEuclideanLin.leftSingularVector
  let σ := B.toEuclideanLin.singularValues
  have htr : RCLike.re (Pᴴ * B).trace =
      ∑ i : Fin (finrank ℂ (EuclideanSpace ℂ (Fin k))),
        σ i * RCLike.re ⟪P.toEuclideanLin (v i), u i⟫_ℂ := by
    have htr1 : (Pᴴ * B).trace =
        LinearMap.trace ℂ _ (Pᴴ.toEuclideanLin ∘ₗ B.toEuclideanLin) := by
      rw [trace_eq_trace_toEuclideanLin]
      congr 1
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [htr1, LinearMap.trace_eq_sum_inner _ v, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.comp_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, B.toEuclideanLin.apply_rightSingularBasis i,
      inner_smul_right, RCLike.re_ofReal_mul]
  have htrNorm : traceNorm B =
      ∑ i : Fin (finrank ℂ (EuclideanSpace ℂ (Fin k))), σ i := by
    rw [traceNorm_eq_sum_singularValues]
    exact (Fintype.sum_equiv (finCongr finrank_euclideanSpace_fin) _ _ fun _ ↦ rfl).symm
  constructor
  · intro heq
    have hdiff : ∑ i : Fin (finrank ℂ (EuclideanSpace ℂ (Fin k))),
        σ i * (1 - RCLike.re ⟪P.toEuclideanLin (v i), u i⟫_ℂ) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← htrNorm, ← htr, heq, sub_self]
    have hterm_nn (i : Fin (finrank ℂ (EuclideanSpace ℂ (Fin k)))) :
        0 ≤ σ i * (1 - RCLike.re ⟪P.toEuclideanLin (v i), u i⟫_ℂ) := by
      refine mul_nonneg (LinearMap.singularValues_nonneg _ _) (sub_nonneg.mpr ?_)
      refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      have hvn : ‖P.toEuclideanLin (v i)‖ = 1 := by
        rw [(AddMonoidHomClass.isometry_iff_norm _).mp
          (isometry_toEuclideanLin_of_isUnitaryCols hP), v.norm_eq_one]
      rw [hvn, one_mul]
      exact B.toEuclideanLin.norm_leftSingularVector_le_one i
    have hzero (i : Fin (finrank ℂ (EuclideanSpace ℂ (Fin k)))) :
        σ i * (1 - RCLike.re ⟪P.toEuclideanLin (v i), u i⟫_ℂ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hterm_nn a).mp hdiff i (Finset.mem_univ i)
    let Λ_op := B.toEuclideanLin.isPositive_adjoint_comp_self.sqrt
    let Λ := Matrix.toEuclideanLin.symm Λ_op
    refine (isPolarFactor_iff B P).mpr ⟨hP, Λ, Matrix.isPositive_toEuclideanLin_iff.mp (by
      simpa [Λ] using B.toEuclideanLin.isPositive_adjoint_comp_self.sqrt_isPositive), ?_⟩
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, ← Matrix.toEuclideanLin,
      LinearEquiv.apply_symm_apply]
    refine v.toBasis.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis]
    rw [LinearMap.comp_apply, B.toEuclideanLin.apply_rightSingularBasis i]
    have hΛv : Λ_op (v i) = ((σ i : ℝ) : ℂ) • v i := by
      have h1 := B.toEuclideanLin.isPositive_adjoint_comp_self.sqrt_apply_eigenvectorBasis rfl i
      have h2 : √(B.toEuclideanLin.isPositive_adjoint_comp_self.isSymmetric.eigenvalues rfl i) =
          σ i := by
        have hsq : B.toEuclideanLin.isPositive_adjoint_comp_self.isSymmetric.eigenvalues rfl i =
            (σ i) ^ 2 := (B.toEuclideanLin.sq_singularValues_fin rfl i).symm
        rw [hsq, Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)]
      have hv_eq : v i =
          B.toEuclideanLin.isPositive_adjoint_comp_self.isSymmetric.eigenvectorBasis rfl i := by
        simp only [v, LinearMap.rightSingularBasis_def]
      rw [hv_eq]
      rw [h2] at h1
      exact h1
    rw [hΛv, map_smul]
    by_cases hσ : σ i = 0
    · change ((σ i : ℝ) : ℂ) • _ = ((σ i : ℝ) : ℂ) • _
      simp [hσ]
    · have hre1 : RCLike.re ⟪P.toEuclideanLin (v i), u i⟫_ℂ = 1 := by
        linarith [(mul_eq_zero.mp (hzero i)).resolve_left hσ]
      have hu1 : ‖u i‖ = 1 :=
        B.toEuclideanLin.orthonormal_leftSingularVector.1 ⟨i, hσ⟩
      have hp1 : ‖P.toEuclideanLin (v i)‖ = 1 := by
        rw [(AddMonoidHomClass.isometry_iff_norm _).mp
          (isometry_toEuclideanLin_of_isUnitaryCols hP), v.norm_eq_one]
      have hsub0 : ‖P.toEuclideanLin (v i) - u i‖ ^ 2 = 0 := by
        rw [norm_sub_sq (𝕜 := ℂ), hp1, hu1, hre1]
        ring
      have hpu : P.toEuclideanLin (v i) = u i :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub0))
      rw [hpu]
      rfl
  · rintro hpol
    obtain ⟨hΛpsd, hB⟩ := hpol.posSemidef_conjTranspose_mul
    let Λ := Pᴴ * B
    have hΛsv : B.toEuclideanLin.singularValues = Λ.toEuclideanLin.singularValues := by
      have hcomp : B.toEuclideanLin =
          (unitaryColsLinearIsometry hP).toLinearMap ∘ₗ Λ.toEuclideanLin := by
        rw [unitaryColsLinearIsometry_toLinearMap, Matrix.toEuclideanLin,
          ← Matrix.toLpLin_mul_same, ← hB]
      rw [hcomp, LinearMap.singularValues_linearIsometry_comp]
    have htr1 : RCLike.re Λ.trace = ∑ i : Fin k, hΛpsd.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin k).symm i) := by
      have hΛh : Λ.IsHermitian := hΛpsd.isHermitian
      rw [hΛh.trace_eq_sum_eigenvalues, map_sum]
      simp_rw [RCLike.ofReal_re]
      calc ∑ i : Fin k, hΛh.eigenvalues i
          = ∑ i : Fin (Fintype.card (Fin k)), hΛh.eigenvalues
              (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k))) i) :=
            (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k))))
              _ _ fun _ ↦ rfl).symm
        _ = ∑ i : Fin (Fintype.card (Fin k)), hΛh.eigenvalues₀ i := by
            simp_rw [hΛh.eigenvalues_apply_equivOfCardEq]
        _ = ∑ i : Fin k, hΛh.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) :=
            Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ fun _ ↦ rfl
    have hsv_eig (i : Fin k) : B.toEuclideanLin.singularValues i =
        hΛpsd.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) := by
      rw [hΛsv]
      exact posSemidef_singularValues_eq_eigenvalues₀ hΛpsd i
    rw [htr1, traceNorm_eq_sum_singularValues]
    exact Finset.sum_congr rfl fun i _ ↦ (hsv_eig i).symm

/-- Complex-equality form of `polar2max_eq_iff`: for `P` with unitary columns,
`(Pᴴ * B).trace = (traceNorm B : ℂ) ↔ IsPolarFactor B P`. -/
theorem trace_conjTranspose_mul_eq_traceNorm_iff {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ)
    {P : Matrix (Fin n) (Fin k) ℂ} (hP : P.IsUnitaryCols) :
    (Pᴴ * B).trace = (traceNorm B : ℂ) ↔ IsPolarFactor B P := by
  constructor
  · intro h
    refine (polar2max_eq_iff B hP).mp ?_
    simpa using congrArg Complex.re h
  · intro hpol
    have hre := (polar2max_eq_iff B hP).mpr hpol
    have hre' : ((Pᴴ * B).trace).re = traceNorm B := hre
    have hnorm := norm_trace_conjTranspose_mul_le_traceNorm B hP
    have him : ((Pᴴ * B).trace).im = 0 := by
      have hsq : ((Pᴴ * B).trace).re ^ 2 + ((Pᴴ * B).trace).im ^ 2 ≤ traceNorm B ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h
      rw [hre'] at hsq
      nlinarith [sq_nonneg ((Pᴴ * B).trace).im]
    exact Complex.ext (by simpa using hre') (by simpa using him)

/-- Any orthonormal polar factor achieves `traceNorm B`. -/
theorem re_trace_conjTranspose_mul_eq_traceNorm_of_isPolarFactor {n k : ℕ}
    {B P : Matrix (Fin n) (Fin k) ℂ} (hP : IsPolarFactor B P) :
    RCLike.re (Pᴴ * B).trace = traceNorm B :=
  (polar2max_eq_iff B hP.isUnitaryCols).mpr hP

/-- When `k ≤ n`, `traceNorm B` is the maximum of `re tr(Pᴴ * B)` over matrices `P` with unitary
columns. -/
theorem polar2max_isGreatest {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℂ) :
    IsGreatest {r : ℝ | ∃ P : Matrix (Fin n) (Fin k) ℂ, P.IsUnitaryCols ∧
      r = RCLike.re (Pᴴ * B).trace} (traceNorm B) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := exists_isPolarFactor hk B
    exact ⟨P, hP.isUnitaryCols, ((polar2max_eq_iff B hP.isUnitaryCols).mpr hP).symm⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact polar2max_le B hP

/-! ### 2. Extreme singular value approximation via matrix traces -/

/-- Smallest singular value `σ_{k-1}(B)` of an `n × k` matrix (when `0 < k`). -/
noncomputable def sigmaMin {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) (_hk : 0 < k) : ℝ :=
  B.toEuclideanLin.singularValues (k - 1)

/-- Definitional expansion of `sigmaMin`. -/
theorem sigmaMin_def {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) (hk : 0 < k) :
    sigmaMin B hk = B.toEuclideanLin.singularValues (k - 1) := by rfl

/-- Nonnegativity of `sigmaMin`. -/
theorem sigmaMin_nonneg {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) (hk : 0 < k) :
    0 ≤ sigmaMin B hk :=
  LinearMap.singularValues_nonneg _ _

/-- Spectral (Euclidean operator) norm `‖B‖_2` of an `n × k` matrix. -/
noncomputable def opNormMat {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖

/-- Definitional expansion of `opNormMat`. -/
theorem opNormMat_def {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) :
    opNormMat B = ‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ := by rfl

/-- Nonnegativity of `opNormMat`. -/
theorem opNormMat_nonneg {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) : 0 ≤ opNormMat B :=
  norm_nonneg _

/-- The spectral norm is bounded by the Frobenius norm. -/
theorem opNormMat_le_frobenius {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ) :
    opNormMat B ≤ ‖B‖ := by
  have hsq : opNormMat B ^ 2 ≤ ‖B‖ ^ 2 := by
    rw [opNormMat_def, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
      frobenius_norm_eq_uiFrobenius, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
      finrank_euclideanSpace_fin]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [LinearMap.singularValues_of_finrank_le _ (by simp)]
      simp
    · exact Finset.single_le_sum (f := fun i : Fin k ↦ (B.toEuclideanLin.singularValues i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨0, hk⟩)
  exact (pow_le_pow_iff_left₀ (opNormMat_nonneg B) (norm_nonneg B) two_ne_zero).mp hsq

/-- Right multiplication by a matrix with unitary columns preserves or reduces `opNormMat`. -/
theorem opNormMat_mul_le_of_isUnitaryCols {n k : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    {P : Matrix (Fin n) (Fin k) ℂ} (hP : P.IsUnitaryCols) :
    opNormMat (H * P) ≤ opNormMat H := by
  rw [opNormMat_def, opNormMat_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have heq : (H * P).toEuclideanLin.toContinuousLinearMap x =
      H.toEuclideanLin.toContinuousLinearMap (P.toEuclideanLin x) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hPx : ‖P.toEuclideanLin x‖ = ‖x‖ :=
    (AddMonoidHomClass.isometry_iff_norm _).mp (isometry_toEuclideanLin_of_isUnitaryCols hP) x
  rw [heq, ← hPx]
  exact H.toEuclideanLin.toContinuousLinearMap.le_opNorm _

/-- When `B.rank < k`, `sigmaMin B hk = 0`. -/
theorem sigmaMin_eq_zero_of_rank_lt {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℂ}
    (hk : 0 < k) (hrank : B.rank < k) : sigmaMin B hk = 0 := by
  rw [sigmaMin_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  omega

/-- If `0 < k` and `B.rank = k`, then `0 < sigmaMin B hk`. -/
theorem sigmaMin_pos_of_rank_eq {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℂ}
    (hk : 0 < k) (hrank : B.rank = k) : 0 < sigmaMin B hk := by
  refine lt_of_le_of_ne (sigmaMin_nonneg B hk) fun h0 ↦ ?_
  have hzero : sigmaMin B hk = 0 := h0.symm
  rw [sigmaMin_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank] at hzero
  omega

/-- If `0 < k` and `B.rank = k`, then `0 < opNormMat B`. -/
theorem opNormMat_pos_of_rank_eq {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℂ}
    (hk : 0 < k) (hrank : B.rank = k) : 0 < opNormMat B := by
  have h0 : sigmaMin B hk ≤ opNormMat B := by
    rw [opNormMat_def, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, sigmaMin_def]
    exact LinearMap.singularValues_antitone _ (Nat.zero_le _)
  exact (sigmaMin_pos_of_rank_eq hk hrank).trans_le h0

/-- First inequality of the trace-polar perturbation bound:
`‖B - P * (Pᴴ * B)‖_F ≤ ‖B‖_2 * sinThetaFrob P PStar`. -/
theorem polar2max_lower {n k : ℕ} {B P PStar : Matrix (Fin n) (Fin k) ℂ}
    (hPstar : IsPolarFactor B PStar) (hP : P.IsUnitaryCols) :
    ‖B - P * (Pᴴ * B)‖ ≤ opNormMat B * sinThetaFrob P PStar := by
  obtain ⟨_, hB⟩ := hPstar.posSemidef_conjTranspose_mul
  let Λ := PStarᴴ * B
  let U := colSpace P
  have hΛop (x : EuclideanSpace ℂ (Fin k)) : ‖Λ.toEuclideanLin x‖ ≤ opNormMat B * ‖x‖ := by
    have heq : PStar.toEuclideanLin (Λ.toEuclideanLin x) = B.toEuclideanLin x := by
      rw [← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same]
      exact LinearMap.congr_fun (congrArg Matrix.toEuclideanLin hB.symm) x
    rw [← (AddMonoidHomClass.isometry_iff_norm _).mp
      (isometry_toEuclideanLin_of_isUnitaryCols hPstar.isUnitaryCols) (Λ.toEuclideanLin x), heq]
    exact B.toEuclideanLin.toContinuousLinearMap.le_opNorm x
  have hmat : B - P * (Pᴴ * B) = ((1 - P * Pᴴ) * PStar) * Λ := by
    rw [Matrix.mul_assoc (1 - P * Pᴴ) PStar Λ, ← hB, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc]
  have hsin : ‖(1 - P * Pᴴ) * PStar‖ = sinThetaFrob P PStar := by
    rw [sinThetaFrob_comm hP hPstar.isUnitaryCols, sinThetaFrob_def]
    have hcols := isUnitaryCols_col_orthonormal_span hPstar.isUnitaryCols
    have hsq := (colSpace PStar).sq_sinThetaFrobenius_eq_sum_projection_of_orthonormal U
      hcols.1 hcols.2
    have hfrob : ‖(1 - P * Pᴴ) * PStar‖ ^ 2 = ∑ j : Fin k,
        ‖Uᗮ.starProjection (PStar.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ j))‖ ^ 2 := by
      rw [frobenius_norm_eq_uiFrobenius,
        TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply
          (EuclideanSpace.basisFun (Fin k) ℂ)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hproj : (1 - P * Pᴴ).toEuclideanLin = Uᗮ.starProjection.toLinearMap := by
        ext w
        simp [U, Submodule.starProjection_orthogonal_val, starProjection_colSpace_eq hP]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, hproj]
    have hsq_eq : ‖(1 - P * Pᴴ) * PStar‖ ^ 2 = ((colSpace PStar).sinThetaFrobenius U) ^ 2 :=
      hfrob.trans hsq.symm
    exact (sq_eq_sq₀ (norm_nonneg _) (Submodule.sinThetaFrobenius_nonneg _ _)).mp hsq_eq
  have hideal := TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_right 2
    ((1 - P * Pᴴ) * PStar).toEuclideanLin Λ.toEuclideanLin (opNormMat_nonneg B) hΛop
  rw [TauCeti.UnitarilyInvariantSeminorm.schatten_two, ← frobenius_norm_eq_uiFrobenius, hsin]
    at hideal
  rw [hmat, frobenius_norm_eq_uiFrobenius]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hideal

/-- Divided form of `polar2max_lower` when `0 < k` and `B.rank = k`. -/
theorem polar2max_lower_div {n k : ℕ} (hk : 0 < k)
    {B P PStar : Matrix (Fin n) (Fin k) ℂ} (hrank : B.rank = k)
    (hPstar : IsPolarFactor B PStar) (hP : P.IsUnitaryCols) :
    ‖B - P * (Pᴴ * B)‖ / opNormMat B ≤ sinThetaFrob P PStar :=
  (div_le_iff₀' (opNormMat_pos_of_rank_eq hk hrank)).mpr (polar2max_lower hPstar hP)

/-- Second inequality of the trace-polar perturbation bound:
`(σ_min(B) / 2) * sinThetaFrob P PStar ^ 2 ≤ traceNorm B - re tr(Pᴴ * B)`. -/
theorem polar2max_upper {n k : ℕ} (hk : 0 < k) {B P PStar : Matrix (Fin n) (Fin k) ℂ}
    (hrank : B.rank = k) (hPstar : IsPolarFactor B PStar) (hP : P.IsUnitaryCols) :
    (sigmaMin B hk / 2) * sinThetaFrob P PStar ^ 2 ≤ traceNorm B - RCLike.re (Pᴴ * B).trace := by
  obtain ⟨hΛpsd, hB⟩ := hPstar.posSemidef_conjTranspose_mul
  let Λ := PStarᴴ * B
  let hΛsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hΛpsd.isHermitian
  let w : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)) :=
    (hΛsymm.eigenvectorBasis finrank_euclideanSpace).reindex (finCongr (Fintype.card_fin k))
  let μ : Fin k → ℝ := fun j ↦
    hΛpsd.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j)
  have hΛw (j : Fin k) : Λ.toEuclideanLin (w j) = (μ j : ℂ) • w j := by
    have hwj : w j = hΛsymm.eigenvectorBasis finrank_euclideanSpace
        (Fin.cast (Fintype.card_fin k).symm j) := by
      simp [w, OrthonormalBasis.reindex_apply, finCongr]
    rw [hwj]
    exact hΛsymm.apply_eigenvectorBasis finrank_euclideanSpace
      (Fin.cast (Fintype.card_fin k).symm j)
  have hΛsv (i : Fin k) : μ i = B.toEuclideanLin.singularValues i := by
    have hcomp : B.toEuclideanLin = (unitaryColsLinearIsometry hPstar.isUnitaryCols).toLinearMap ∘ₗ
        Λ.toEuclideanLin := by
      rw [unitaryColsLinearIsometry_toLinearMap, Matrix.toEuclideanLin,
        ← Matrix.toLpLin_mul_same, ← hB]
    have hsv : B.toEuclideanLin.singularValues = Λ.toEuclideanLin.singularValues := by
      rw [hcomp, LinearMap.singularValues_linearIsometry_comp]
    rw [hsv, posSemidef_singularValues_eq_eigenvalues₀ hΛpsd i]
  have htr_norm : traceNorm B = ∑ j : Fin k, μ j := by
    rw [traceNorm_eq_sum_singularValues]
    exact Finset.sum_congr rfl fun j _ ↦ (hΛsv j).symm
  have htr_PB : RCLike.re (Pᴴ * B).trace = ∑ j : Fin k,
      μ j * RCLike.re ⟪P.toEuclideanLin (w j), PStar.toEuclideanLin (w j)⟫_ℂ := by
    have hcomp : (Pᴴ * B).toEuclideanLin =
        Pᴴ.toEuclideanLin ∘ₗ PStar.toEuclideanLin ∘ₗ Λ.toEuclideanLin := by
      have hPB : Pᴴ * B = Pᴴ * (PStar * Λ) := by rw [← hB]
      rw [hPB]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have htr1 : (Pᴴ * B).trace = LinearMap.trace ℂ _ (Pᴴ * B).toEuclideanLin :=
      trace_eq_trace_toEuclideanLin (Pᴴ * B)
    rw [htr1, hcomp, LinearMap.trace_eq_sum_inner _ w, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hΛw j, map_smul, map_smul,
      inner_smul_right, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right]
    simp
  have hdiff : traceNorm B - RCLike.re (Pᴴ * B).trace =
      ∑ j : Fin k, μ j *
        ((1 / 2 : ℝ) * ‖P.toEuclideanLin (w j) - PStar.toEuclideanLin (w j)‖ ^ 2) := by
    rw [htr_norm, htr_PB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp : ‖P.toEuclideanLin (w j)‖ = 1 := by
      rw [(AddMonoidHomClass.isometry_iff_norm _).mp (isometry_toEuclideanLin_of_isUnitaryCols hP),
        w.norm_eq_one]
    have hpstar : ‖PStar.toEuclideanLin (w j)‖ = 1 := by
      rw [(AddMonoidHomClass.isometry_iff_norm _).mp
        (isometry_toEuclideanLin_of_isUnitaryCols hPstar.isUnitaryCols), w.norm_eq_one]
    have hnormsq : ‖P.toEuclideanLin (w j) - PStar.toEuclideanLin (w j)‖ ^ 2 =
        2 * (1 - RCLike.re ⟪P.toEuclideanLin (w j), PStar.toEuclideanLin (w j)⟫_ℂ) := by
      rw [norm_sub_sq (𝕜 := ℂ), hp, hpstar]
      ring
    rw [hnormsq]
    ring
  have hlow : (sigmaMin B hk / 2) * ‖P - PStar‖ ^ 2 ≤
      traceNorm B - RCLike.re (Pᴴ * B).trace := by
    have hfrob : ‖P - PStar‖ ^ 2 =
        ∑ j : Fin k, ‖P.toEuclideanLin (w j) - PStar.toEuclideanLin (w j)‖ ^ 2 := by
      rw [frobenius_norm_eq_uiFrobenius, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply w]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [map_sub]
    rw [hdiff, hfrob, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hge : sigmaMin B hk ≤ μ j := by
      rw [sigmaMin_def, ← hΛsv ⟨k - 1, Nat.sub_lt hk one_pos⟩]
      exact hΛpsd.isHermitian.eigenvalues₀_antitone
        (show Fin.cast (Fintype.card_fin k).symm j ≤
          Fin.cast (Fintype.card_fin k).symm ⟨k - 1, Nat.sub_lt hk one_pos⟩ by
            rw [Fin.le_iff_val_le_val]
            simp only [Fin.val_cast]
            exact Nat.le_sub_one_of_lt j.isLt)
    nlinarith [sq_nonneg ‖P.toEuclideanLin (w j) - PStar.toEuclideanLin (w j)‖]
  have hsin_le : sinThetaFrob P PStar ^ 2 ≤ ‖P - PStar‖ ^ 2 := by
    let U := colSpace P
    rw [sinThetaFrob_comm hP hPstar.isUnitaryCols, sinThetaFrob_def]
    have hcols := isUnitaryCols_col_orthonormal_span hPstar.isUnitaryCols
    rw [(colSpace PStar).sq_sinThetaFrobenius_eq_sum_projection_of_orthonormal U hcols.1 hcols.2,
      frobenius_norm_eq_uiFrobenius, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply
        (EuclideanSpace.basisFun (Fin k) ℂ)]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmem : P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ j) ∈ U := by
      rw [show U = LinearMap.range P.toEuclideanLin from colSpace_def P]
      exact LinearMap.mem_range_self _ _
    have hkill : Uᗮ.starProjection (P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ j)) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero hmem
    have hsub : Uᗮ.starProjection (PStar.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ j)) =
        -Uᗮ.starProjection ((P - PStar).toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ j)) := by
      rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, map_sub, hkill, zero_sub, neg_neg]
    rw [hsub, norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (Uᗮ.norm_starProjection_apply_le _) 2
  have hsig_nn : 0 ≤ sigmaMin B hk / 2 :=
    div_nonneg (sigmaMin_pos_of_rank_eq hk hrank).le zero_le_two
  exact (mul_le_mul_of_nonneg_left hsin_le hsig_nn).trans hlow

/-- Square-root form of `polar2max_upper`. -/
theorem polar2max_upper_sqrt {n k : ℕ} (hk : 0 < k) {B P PStar : Matrix (Fin n) (Fin k) ℂ}
    (hrank : B.rank = k) (hPstar : IsPolarFactor B PStar) (hP : P.IsUnitaryCols) :
    sinThetaFrob P PStar ≤
      √(2 * (traceNorm B - RCLike.re (Pᴴ * B).trace) / sigmaMin B hk) := by
  have hpos := sigmaMin_pos_of_rank_eq hk hrank
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀' hpos]
  have h := polar2max_upper hk hrank hPstar hP
  linarith

/-- Combined extreme singular value trace perturbation estimate bounding `sinThetaFrob P PStar`
between `‖B - P * (Pᴴ * B)‖_F / ‖B‖_2` and `√(2 * η / σ_min(B))`. -/
theorem lm_polar2max' {n k : ℕ} (hk : 0 < k) {B P PStar : Matrix (Fin n) (Fin k) ℂ}
    (hrank : B.rank = k) (hPstar : IsPolarFactor B PStar) (hP : P.IsUnitaryCols) :
    let η := traceNorm B - RCLike.re (Pᴴ * B).trace
    ‖B - P * (Pᴴ * B)‖ / opNormMat B ≤ sinThetaFrob P PStar ∧
      sinThetaFrob P PStar ≤ √(2 * η / sigmaMin B hk) :=
  ⟨polar2max_lower_div hk hrank hPstar hP, polar2max_upper_sqrt hk hrank hPstar hP⟩

/-- When `B = H * P` with `H` Hermitian (as in alternating subspace iteration), `(Pᴴ * B).trace`
has zero imaginary part, so `((RCLike.re (Pᴴ * B).trace : ℝ) : ℂ) = (Pᴴ * B).trace`. -/
theorem im_trace_conjTranspose_mul_hermitian_mul {n k : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (P : Matrix (Fin n) (Fin k) ℂ) :
    (Pᴴ * (H * P)).trace.im = 0 ∧
      ((RCLike.re (Pᴴ * (H * P)).trace : ℝ) : ℂ) = (Pᴴ * (H * P)).trace := by
  have hPHP : (Pᴴ * (H * P)).IsHermitian := by
    rw [← Matrix.mul_assoc]
    exact Matrix.isHermitian_conjTranspose_mul_mul P hH
  have heq : (Pᴴ * (H * P)).trace = star (Pᴴ * (H * P)).trace := by
    conv_lhs => rw [← hPHP.eq]
    rw [Matrix.trace_conjTranspose]
  have him : (Pᴴ * (H * P)).trace.im = 0 := by
    have := congrArg Complex.im heq
    simp only [RCLike.star_def, Complex.conj_im] at this
    linarith
  exact ⟨him, Complex.ext rfl (by simpa using him.symm)⟩

/-- Counterexample on `k = 1 < n = 2` showing that for general `B : Matrix (Fin 2) (Fin 1) ℂ` of
full column rank `1` and `P` with unitary columns, `(Pᴴ * B).trace` can have nonzero imaginary
part (hence fails `(Pᴴ * B).trace ≤ (traceNorm B : ℂ)` in `ComplexOrder` without taking the real
part). -/
theorem polar2max_trace_not_real :
    ∃ B P : Matrix (Fin 2) (Fin 1) ℂ,
      B.rank = 1 ∧ P.IsUnitaryCols ∧ (Pᴴ * B).trace.im ≠ 0 ∧
        ¬ ((Pᴴ * B).trace ≤ (traceNorm B : ℂ)) := by
  let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let P : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then Complex.I else 0
  have hBunit : B.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext a b
    fin_cases a; fin_cases b
    simp [B, Matrix.mul_apply]
  have hPunit : P.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext a b
    fin_cases a; fin_cases b
    simp [P, Matrix.mul_apply]
  have htr : (Pᴴ * B).trace = -Complex.I := by
    simp [B, P, Matrix.trace, Matrix.mul_apply]
  refine ⟨B, P, ?_, hPunit, ?_, ?_⟩
  · simpa using hBunit.rank_eq_card
  · rw [htr]; simp
  · rw [htr, Complex.le_def]
    intro h
    have him := h.2
    simp at him

end Papers.arxiv_2605_17793
