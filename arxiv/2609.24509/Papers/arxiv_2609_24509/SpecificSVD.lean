module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Thanasis, Erin Carson, "Error
   Analysis and Precision Selection for Mixed-Precision DEIM-CUR Decompositions",
   arXiv:2609.24509, https://arxiv.org/abs/2609.24509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Papers.arxiv_2609_24509.GaussianRangeFinder
public import Papers.arxiv_2609_24509.InexactCUR

import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianHutchinson
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Mixed-Precision Error Bounds for LAPACK `GESVD`

Under standard Lean axioms, this module formalizes Section 5.1 (`specSVD.tex`) of Ioannis
Thanasis and Erin Carson, *Error Analysis and Precision Selection for Mixed-Precision
DEIM-CUR Decompositions* (`arXiv:2609.24509`), deriving explicit $(\theta, \varphi)$
inexact-SVD pairs, singular-vector conditioning bounds, constructive IEEE-754 rounded SVD
witnesses, end-to-end DEIM-CUR bounds, and precision-selection criteria for LAPACK's `GESVD`.

## Main declarations

* `gesvdHigherOrderRem`, `isBigO_gesvdHigherOrderRem_sq`, `l2_opNorm_sub_gesvd_truncated_le`,
  `minSingularValue_eq_one_of_isUnitaryCols`, `gesvd_singularVector_bounds_of_opNorm`,
  `l2_opNorm_gram_defect_submatrix_le`, `gesvdGramQuadRem`, `isBigO_gesvdGramQuadRem_sq`,
  `gesvd_singularVector_bounds_of_gram_defect`.
* `flGesvdVhat`, `flGesvdWhat`, `flRoundedFullSVD`, `flRoundedFullSVD_backward_bounds`,
  `l2_opNorm_sub_curApprox_gesvd_le`, `gesvd_precision_selection_bound`.

## Source correspondence

* `specSVD.tex`, Section 5.1 (`\label{sec:specSVD}`,
  lines 6–51): `\label{eq:thetaphigesvd}` (`l2_opNorm_sub_gesvd_truncated_le`),
  `\label{eq:Vbounds}` (`gesvd_singularVector_bounds_of_opNorm`,
  `gesvd_singularVector_bounds_of_gram_defect`), `\label{eq:usvdcond1}`
  (`l2_opNorm_sub_curApprox_gesvd_le`, `gesvd_precision_selection_bound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix Topology RealInnerProductSpace

namespace Papers.arxiv_2609_24509

/-! ### 1. LAPACK `GESVD` Backward-Error Perturbation and Conditioning Bounds -/

section GesvdPerturbation

open scoped Matrix.Norms.L2Operator

/-- Explicit higher-order rounding remainder
`(3 (p(m, n) u_S)^2 + (p(m, n) u_S)^3) ‖A‖_2` for the truncated `GESVD` error bound. -/
def gesvdHigherOrderRem (p_mn u_S normA : ℝ) : ℝ :=
  (3 * (p_mn * u_S) ^ 2 + (p_mn * u_S) ^ 3) * normA

/-- Definitional expansion of `gesvdHigherOrderRem`. -/
theorem gesvdHigherOrderRem_def (p_mn u_S normA : ℝ) :
    gesvdHigherOrderRem p_mn u_S normA =
      (3 * (p_mn * u_S) ^ 2 + (p_mn * u_S) ^ 3) * normA := by rfl

/-- `gesvdHigherOrderRem p_mn u_S normA` vanishes at `u_S = 0`. -/
@[simp, grind =]
theorem gesvdHigherOrderRem_zero_mid (p_mn normA : ℝ) :
    gesvdHigherOrderRem p_mn 0 normA = 0 := by simp [gesvdHigherOrderRem_def]

/-- Nonnegativity of `gesvdHigherOrderRem` for nonnegative parameters. -/
theorem gesvdHigherOrderRem_nonneg {p_mn u_S normA : ℝ}
    (hp : 0 ≤ p_mn) (hu : 0 ≤ u_S) (hA : 0 ≤ normA) :
    0 ≤ gesvdHigherOrderRem p_mn u_S normA := by rw [gesvdHigherOrderRem_def]; positivity

/-- As `u_S → 0`, `gesvdHigherOrderRem p_mn u_S normA = O(u_S ^ 2)`. -/
theorem isBigO_gesvdHigherOrderRem_sq (p_mn normA : ℝ) :
    (fun u_S : ℝ ↦ gesvdHigherOrderRem p_mn u_S normA) =O[𝓝 (0 : ℝ)] fun u_S : ℝ ↦ u_S ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(3 * p_mn ^ 2 + |p_mn| ^ 3) * |normA|, ?_⟩
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with u hu
  have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
  rw [gesvdHigherOrderRem_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u),
    abs_mul]
  have h1 : |3 * (p_mn * u) ^ 2 + (p_mn * u) ^ 3| ≤ (3 * p_mn ^ 2 + |p_mn| ^ 3) * u ^ 2 := by
    calc |3 * (p_mn * u) ^ 2 + (p_mn * u) ^ 3|
        ≤ |3 * (p_mn * u) ^ 2| + |(p_mn * u) ^ 3| := abs_add_le _ _
      _ = 3 * p_mn ^ 2 * u ^ 2 + |p_mn| ^ 3 * (|u| * u ^ 2) := by
          rw [abs_of_nonneg (by positivity : 0 ≤ 3 * (p_mn * u) ^ 2), abs_pow, abs_mul,
            mul_pow, mul_pow, pow_succ' |u| 2, sq_abs]; ring
      _ ≤ 3 * p_mn ^ 2 * u ^ 2 + |p_mn| ^ 3 * (1 * u ^ 2) := by gcongr
      _ = (3 * p_mn ^ 2 + |p_mn| ^ 3) * u ^ 2 := by ring
  exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg normA)).trans_eq (by ring)

private lemma l2_opNorm_le_one_of_mem_orthogonalGroup {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) : ‖Q‖ ≤ 1 := by
  by_cases hm : m = 0
  · subst hm; rw [Subsingleton.elim Q 0, norm_zero]; exact zero_le_one
  · have _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    refine (l2_opNorm_eq_one_of_isUnitaryCols ?_).le
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ

private lemma isUnitaryCols_submatrix_castLE_of_mem_orthogonalGroup {m k : ℕ} (hkm : k ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    (Q.submatrix id (Fin.castLE hkm)).IsUnitaryCols := by
  have hgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext a b; have hab := congrFun (congrFun hgram (Fin.castLE hkm a)) (Fin.castLE hkm b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hkm).eq_iff] using hab

private lemma sum_dite_lt_eq_sum_castLE {n k : ℕ} (hkn : k ≤ n) (f : ∀ c : Fin n, c.1 < k → ℝ) :
    (∑ c : Fin n, if hc : (c : ℕ) < k then f c hc else 0) =
      ∑ j : Fin k, f (Fin.castLE hkn j) j.2 := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun c : Fin n ↦ (c : ℕ) < k)
    (Finset.subset_univ _) (fun c _ hc ↦ by rw [dite_eq_right (by simpa using hc)])]
  exact Finset.sum_bij (fun c hc ↦ (⟨c.1, (Finset.mem_filter.mp hc).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun c₁ _ c₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
    (fun j _ ↦ ⟨Fin.castLE hkn j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
    (fun c hc ↦ by rw [dite_eq_left (Finset.mem_filter.mp hc).2]; cases c; rfl)

private lemma l2_opNorm_mul_three {a b c d : ℕ}
    (X : Matrix (Fin a) (Fin b) ℝ) (Y : Matrix (Fin b) (Fin c) ℝ) (Z : Matrix (Fin c) (Fin d) ℝ) :
    ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul X Y) (norm_nonneg Z))

private lemma l2_opNorm_submatrix_castLE_le {m n k : ℕ} (hkn : k ≤ n)
    (M : Matrix (Fin m) (Fin n) ℝ) : ‖M.submatrix id (Fin.castLE hkn)‖ ≤ ‖M‖ := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (norm_nonneg M) fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun c : Fin n ↦ if hc : (c : ℕ) < k then x ⟨c.1, hc⟩ else 0
  have hy_norm : ‖y‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact (Finset.sum_congr rfl fun c _ ↦ by dsimp [y]; split_ifs <;> simp).trans
      (sum_dite_lt_eq_sum_castLE hkn (fun c hc ↦ x ⟨c.1, hc⟩ ^ 2))
  have hmul : (M.submatrix id (Fin.castLE hkn)).toEuclideanLin x = M.toEuclideanLin y := by
    ext i; change ∑ j : Fin k, M i (Fin.castLE hkn j) * x j = ∑ c : Fin n, M i c * y c
    exact ((Finset.sum_congr rfl fun c _ ↦ by dsimp [y]; split_ifs <;> simp).trans
      (sum_dite_lt_eq_sum_castLE hkn (fun c hc ↦ M i c * x ⟨c.1, hc⟩))).symm
  rw [hmul, ← hy_norm]; exact Matrix.norm_toEuclideanLin_le M y

private lemma l2_opNorm_diagonal_le {k : ℕ} (d : Fin k → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ j : Fin k, |d j| ≤ B) : ‖Matrix.diagonal d‖ ≤ B := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le hB fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change (Matrix.diagonal d *ᵥ x.ofLp) j ^ 2 ≤ B ^ 2 * x.ofLp j ^ 2
  rw [Matrix.mulVec_diagonal, mul_pow, ← sq_abs (d j)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd j) 2) (sq_nonneg _)

private lemma l2_opNorm_sub_fullSVD_rank_k_le {m n k : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    {M : Matrix (Fin m) (Fin n) ℝ} {D : FullSVD m n} (hD : D.IsFullSVD M) :
    let Uk := D.U.submatrix id (Fin.castLE hkm)
    let Sk := Matrix.diagonal fun j : Fin k ↦
      D.s ⟨j.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le j.2 hkm, lt_of_lt_of_le j.2 hkn⟩⟩
    let Vk := D.V.submatrix id (Fin.castLE hkn)
    ‖M - Uk * Sk * Vkᵀ‖ ≤ (Matrix.toEuclideanLin M).singularValues k := by
  intro Uk Sk Vk
  have hk_min : k ≤ min m n := Nat.le_min.mpr ⟨hkm, hkn⟩
  let T := D.toThin
  have hT : T.IsOrderedThinSVD M := hD.toOrderedThinSVD
  let dRem : Fin (min m n) → ℝ := fun r ↦ if (r : ℕ) < k then 0 else T.s r
  have hdiff : M - Uk * Sk * Vkᵀ = T.U * Matrix.diagonal dRem * T.Vᵀ := by
    let dCut : Fin (min m n) → ℝ := fun r ↦ if (r : ℕ) < k then T.s r else 0
    have hUk : Uk * Sk * Vkᵀ = T.U * Matrix.diagonal dCut * T.Vᵀ := by
      ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; symm
      calc ∑ r : Fin (min m n), (T.U * Matrix.diagonal dCut) i r * T.Vᵀ r j
          = ∑ r : Fin (min m n), if hr : (r : ℕ) < k then
              D.U i ⟨r.1, lt_of_lt_of_le hr hkm⟩ * D.s r * D.V j ⟨r.1, lt_of_lt_of_le hr hkn⟩
            else 0 := Finset.sum_congr rfl fun r _ ↦ by
              rw [Matrix.mul_diagonal]
              simp only [T, dCut, FullSVD.toThin_U, FullSVD.toThin_s, FullSVD.toThin_V,
                Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
              split_ifs <;> simp [Fin.castLE, mul_assoc]
        _ = ∑ r : Fin k, (Uk * Sk) i r * Vkᵀ r j := by
              rw [sum_dite_lt_eq_sum_castLE hk_min]
              exact Finset.sum_congr rfl fun r _ ↦ by
                simp [Uk, Sk, Vk, Matrix.mul_diagonal, Fin.castLE]
    conv_lhs => rw [hT.1.2.2.2, CompactSVD.eval_def, hUk]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2
    ext a b; simp only [Matrix.sub_apply, Matrix.diagonal_apply, dRem, dCut, T,
      FullSVD.toThin_s]
    split_ifs <;> ring
  have hTU : ‖T.U‖ ≤ 1 :=
    (l2_opNorm_submatrix_castLE_le _ D.U).trans (l2_opNorm_le_one_of_mem_orthogonalGroup hD.1)
  have hTV : ‖T.Vᵀ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_transpose]
    exact (l2_opNorm_submatrix_castLE_le _ D.V).trans
      (l2_opNorm_le_one_of_mem_orthogonalGroup hD.2.1)
  have hd_le : ‖Matrix.diagonal dRem‖ ≤ (Matrix.toEuclideanLin M).singularValues k := by
    refine l2_opNorm_diagonal_le dRem ((Matrix.toEuclideanLin M).singularValues_nonneg k) fun r ↦ ?_
    dsimp [dRem]; split_ifs with hrk
    · simp [(Matrix.toEuclideanLin M).singularValues_nonneg k]
    · rw [hT.singularValues_eq r, abs_of_nonneg ((Matrix.toEuclideanLin M).singularValues_nonneg _)]
      exact (Matrix.toEuclideanLin M).singularValues_antitone (not_lt.mp hrk)
  rw [hdiff]
  exact (l2_opNorm_mul_three T.U _ T.Vᵀ).trans
    ((mul_le_mul (mul_le_mul hTU hd_le (norm_nonneg _) zero_le_one) hTV (norm_nonneg _)
      (mul_nonneg zero_le_one ((Matrix.toEuclideanLin M).singularValues_nonneg k))).trans_eq
        (by ring))

/-- **LAPACK `GESVD` non-asymptotic $(\theta, \varphi)$ truncated SVD error bound**:
if `D : FullSVD m n` is an exact full SVD of `A + E` with `D.U = Vhat + ΔV` and `D.V = What + ΔW`,
where `‖E‖_2 ≤ p_mn * u_S * ‖A‖_2`, `‖ΔV‖_2 ≤ p_mn * u_S`, and `‖ΔW‖_2 ≤ p_mn * u_S` (`1 ≤ k`,
`k ≤ m`, `k ≤ n`), then the leading `k`-column factors satisfy
`‖A - Vhat_k * Shat_k * What_kᵀ‖_2 ≤ 1 * σ_{k+1}(A) + (4 * p_mn * u_S * ‖A‖_2 +
gesvdHigherOrderRem p_mn u_S ‖A‖_2)`. -/
theorem l2_opNorm_sub_gesvd_truncated_le
    {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) (A E : Matrix (Fin m) (Fin n) ℝ)
    (Vhat ΔV : Matrix (Fin m) (Fin m) ℝ) (What ΔW : Matrix (Fin n) (Fin n) ℝ) (D : FullSVD m n)
    {p_mn u_S : ℝ} (hp : 0 ≤ p_mn) (hu : 0 ≤ u_S) (hD : D.IsFullSVD (A + E))
    (hU_eq : D.U = Vhat + ΔV) (hV_eq : D.V = What + ΔW) (hE : ‖E‖ ≤ p_mn * u_S * ‖A‖)
    (hΔV : ‖ΔV‖ ≤ p_mn * u_S) (hΔW : ‖ΔW‖ ≤ p_mn * u_S) :
    let Vhat_k := Vhat.submatrix id (Fin.castLE hkm)
    let What_k := What.submatrix id (Fin.castLE hkn)
    let Shat_k := Matrix.diagonal fun j : Fin k ↦
      D.s ⟨j.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le j.2 hkm, lt_of_lt_of_le j.2 hkn⟩⟩
    ‖A - Vhat_k * Shat_k * What_kᵀ‖ ≤
      1 * (Matrix.toEuclideanLin A).singularValues k +
        (4 * p_mn * u_S * ‖A‖ + gesvdHigherOrderRem p_mn u_S ‖A‖) := by
  intro Vhat_k What_k Shat_k
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hmin_pos : 0 < min m n := Nat.lt_min.mpr ⟨lt_of_lt_of_le hk hkm, lt_of_lt_of_le hk hkn⟩
  let Vtilde_k := D.U.submatrix id (Fin.castLE hkm)
  let Wtilde_k := D.V.submatrix id (Fin.castLE hkn)
  let ΔV_k := ΔV.submatrix id (Fin.castLE hkm)
  let ΔW_k := ΔW.submatrix id (Fin.castLE hkn)
  let Atilde_k := Vtilde_k * Shat_k * Wtilde_kᵀ
  have hVt_norm : ‖Vtilde_k‖ = 1 :=
    l2_opNorm_eq_one_of_isUnitaryCols
      (isUnitaryCols_submatrix_castLE_of_mem_orthogonalGroup hkm hD.1)
  have hWt_norm : ‖Wtilde_kᵀ‖ = 1 := by
    rw [Matrix.l2_opNorm_transpose]
    exact l2_opNorm_eq_one_of_isUnitaryCols
      (isUnitaryCols_submatrix_castLE_of_mem_orthogonalGroup hkn hD.2.1)
  have hΔV_k : ‖ΔV_k‖ ≤ p_mn * u_S := (l2_opNorm_submatrix_castLE_le hkm ΔV).trans hΔV
  have hΔW_k : ‖ΔW_kᵀ‖ ≤ p_mn * u_S := by
    rw [Matrix.l2_opNorm_transpose]; exact (l2_opNorm_submatrix_castLE_le hkn ΔW).trans hΔW
  have hShat_norm : ‖Shat_k‖ ≤ (1 + p_mn * u_S) * ‖A‖ := by
    refine (l2_opNorm_diagonal_le _ (norm_nonneg (A + E)) fun j ↦ ?_).trans
      (by linarith [norm_add_le A E])
    let j' : Fin (min m n) := ⟨j.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le j.2 hkm, lt_of_lt_of_le j.2 hkn⟩⟩
    rw [abs_of_nonneg (hD.2.2.1 j')]
    exact (hD.2.2.2.1 (Nat.zero_le _)).trans_eq
      (hD.toOrderedThinSVD.singularValues_zero_eq_l2_opNorm hmin_pos)
  have hweyl : (Matrix.toEuclideanLin (A + E)).singularValues k ≤
      (Matrix.toEuclideanLin A).singularValues k + ‖E‖ := by
    have h := LinearMap.abs_singularValues_sub_singularValues_le
      (Matrix.toEuclideanLin (A + E)) (Matrix.toEuclideanLin A) k
    have heq : ‖LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (A + E) - Matrix.toEuclideanLin A)‖ = ‖E‖ := by
      rw [← map_sub, add_sub_cancel_left]; rfl
    rw [heq] at h
    linarith [le_abs_self ((Matrix.toEuclideanLin (A + E)).singularValues k -
      (Matrix.toEuclideanLin A).singularValues k)]
  have htrunc := l2_opNorm_sub_fullSVD_rank_k_le hkm hkn hD
  have hfactor_diff : Atilde_k - Vhat_k * Shat_k * What_kᵀ =
      ΔV_k * Shat_k * Wtilde_kᵀ + Vtilde_k * Shat_k * ΔW_kᵀ - ΔV_k * Shat_k * ΔW_kᵀ := by
    have hVhat_eq : Vhat_k = Vtilde_k - ΔV_k := by ext i j; simp [Vhat_k, Vtilde_k, ΔV_k, hU_eq]
    have hWhat_eq : What_kᵀ = Wtilde_kᵀ - ΔW_kᵀ := by ext i j; simp [What_k, Wtilde_k, ΔW_k, hV_eq]
    dsimp only [Atilde_k]; rw [hVhat_eq, hWhat_eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have ht1 : ‖ΔV_k * Shat_k * Wtilde_kᵀ‖ ≤ (p_mn * u_S) * ((1 + p_mn * u_S) * ‖A‖) := by
    have h := l2_opNorm_mul_three ΔV_k Shat_k Wtilde_kᵀ; rw [hWt_norm, mul_one] at h
    exact h.trans (mul_le_mul hΔV_k hShat_norm (norm_nonneg _) (mul_nonneg hp hu))
  have ht2 : ‖Vtilde_k * Shat_k * ΔW_kᵀ‖ ≤ ((1 + p_mn * u_S) * ‖A‖) * (p_mn * u_S) := by
    have h := l2_opNorm_mul_three Vtilde_k Shat_k ΔW_kᵀ; rw [hVt_norm, one_mul] at h
    exact h.trans (mul_le_mul hShat_norm hΔW_k (norm_nonneg _) (by positivity))
  have ht3 : ‖ΔV_k * Shat_k * ΔW_kᵀ‖ ≤ (p_mn * u_S) * ((1 + p_mn * u_S) * ‖A‖) * (p_mn * u_S) :=
    (l2_opNorm_mul_three ΔV_k Shat_k ΔW_kᵀ).trans
      (mul_le_mul (mul_le_mul hΔV_k hShat_norm (norm_nonneg _) (mul_nonneg hp hu))
        hΔW_k (norm_nonneg _) (by positivity))
  have hAtilde_diff : ‖Atilde_k - Vhat_k * Shat_k * What_kᵀ‖ ≤
      (2 * p_mn * u_S + (p_mn * u_S) ^ 2) * (1 + p_mn * u_S) * ‖A‖ := by
    rw [hfactor_diff]
    linarith [norm_sub_le (ΔV_k * Shat_k * Wtilde_kᵀ + Vtilde_k * Shat_k * ΔW_kᵀ)
      (ΔV_k * Shat_k * ΔW_kᵀ), norm_add_le (ΔV_k * Shat_k * Wtilde_kᵀ) (Vtilde_k * Shat_k * ΔW_kᵀ),
      show (p_mn * u_S) * ((1 + p_mn * u_S) * ‖A‖) + ((1 + p_mn * u_S) * ‖A‖) * (p_mn * u_S) +
        (p_mn * u_S) * ((1 + p_mn * u_S) * ‖A‖) * (p_mn * u_S) =
        (2 * p_mn * u_S + (p_mn * u_S) ^ 2) * (1 + p_mn * u_S) * ‖A‖ by ring]
  have hA_split : A - Vhat_k * Shat_k * What_kᵀ =
      (-E + ((A + E) - Atilde_k)) + (Atilde_k - Vhat_k * Shat_k * What_kᵀ) := by abel
  have htri_inner := norm_add_le (-E) ((A + E) - Atilde_k); rw [norm_neg] at htri_inner
  rw [hA_split, gesvdHigherOrderRem_def]
  linarith [norm_add_le (-E + ((A + E) - Atilde_k)) (Atilde_k - Vhat_k * Shat_k * What_kᵀ),
    show p_mn * u_S * ‖A‖ + ((Matrix.toEuclideanLin A).singularValues k + p_mn * u_S * ‖A‖) +
      (2 * p_mn * u_S + (p_mn * u_S) ^ 2) * (1 + p_mn * u_S) * ‖A‖ =
      1 * (Matrix.toEuclideanLin A).singularValues k +
        (4 * p_mn * u_S * ‖A‖ + (3 * (p_mn * u_S) ^ 2 + (p_mn * u_S) ^ 3) * ‖A‖) by ring]

/-- Any `m × k` real matrix (`1 ≤ k`) with orthonormal columns has minimum singular
value `1`. -/
theorem minSingularValue_eq_one_of_isUnitaryCols {m k : ℕ} (hk : 1 ≤ k)
    {V : Matrix (Fin m) (Fin k) ℝ} (hV : V.IsUnitaryCols) : V.minSingularValue = 1 := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine le_antisymm
    (V.minSingularValue_le_opNorm.trans_eq (l2_opNorm_eq_one_of_isUnitaryCols hV)) ?_
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) :=
    ⟨k - 1, by rw [finrank_euclideanSpace, Fintype.card_fin]; exact Nat.sub_lt hk zero_lt_one⟩
  let u : EuclideanSpace ℝ (Fin k) := V.toEuclideanLin.rightSingularBasis idx
  have hu1 : ‖u‖ = 1 := V.toEuclideanLin.rightSingularBasis.norm_eq_one idx
  have hVu : ‖V.toEuclideanLin u‖ = V.minSingularValue := by
    simpa only [idx, Matrix.minSingularValue_def, Fintype.card_fin] using
      V.toEuclideanLin.norm_apply_rightSingularBasis idx
  have h1 : ‖V.toEuclideanLin u‖ ^ 2 =
      ⟪V.toEuclideanLin u,
        (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin (V.toEuclideanLin u)⟫_ℝ := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  have h2 := Matrix.inner_toEuclideanLin_toEuclideanLin V (1 : Matrix (Fin m) (Fin m) ℝ) u
  have h3 : ⟪u, (Vᴴ * (1 : Matrix (Fin m) (Fin m) ℝ) * V).toEuclideanLin u⟫_ℝ = ‖u‖ ^ 2 := by
    rw [Matrix.mul_one, Matrix.isUnitaryCols_iff.mp hV, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hiso : V.minSingularValue ^ 2 = 1 := by rw [← hVu, h1, h2, h3, hu1, one_pow]
  exact ((sq_eq_one_iff.mp hiso).resolve_right
    fun hneg ↦ by linarith [V.minSingularValue_nonneg]).ge

/-- **Direct normwise singular-vector conditioning bounds for `GESVD`**:
if `Vtilde = Vhat + ΔV ∈ Matrix.orthogonalGroup (Fin m) ℝ` and `‖ΔV‖_2 ≤ p_mn * u_S` (`1 ≤ k`,
`k ≤ m`), then the leading `k` columns `Vhat_k` satisfy
`1 - p_mn * u_S ≤ Vhat_k.minSingularValue` and `‖Vhat_k‖_2 ≤ 1 + p_mn * u_S`. -/
theorem gesvd_singularVector_bounds_of_opNorm {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (Vhat ΔV : Matrix (Fin m) (Fin m) ℝ) {p_mn u_S : ℝ}
    (hOrth : Vhat + ΔV ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hΔV : ‖ΔV‖ ≤ p_mn * u_S) :
    let Vhat_k := Vhat.submatrix id (Fin.castLE hkm)
    1 - p_mn * u_S ≤ Vhat_k.minSingularValue ∧ ‖Vhat_k‖ ≤ 1 + p_mn * u_S := by
  intro Vhat_k; have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let Vtilde_k := (Vhat + ΔV).submatrix id (Fin.castLE hkm)
  let ΔV_k := ΔV.submatrix id (Fin.castLE hkm)
  have hVt_unit := isUnitaryCols_submatrix_castLE_of_mem_orthogonalGroup hkm hOrth
  have hΔV_k : ‖ΔV_k‖ ≤ p_mn * u_S := (l2_opNorm_submatrix_castLE_le hkm ΔV).trans hΔV
  have hVhat_eq : Vhat_k = Vtilde_k - ΔV_k := by ext i j; simp [Vhat_k, Vtilde_k, ΔV_k]
  refine ⟨?_, ?_⟩
  · have hweyl := minSingularValue_sub_l2_opNorm_le_sub Vtilde_k ΔV_k
    rw [minSingularValue_eq_one_of_isUnitaryCols hk hVt_unit, ← hVhat_eq] at hweyl; linarith
  · rw [hVhat_eq]; have htri := norm_sub_le Vtilde_k ΔV_k
    rw [l2_opNorm_eq_one_of_isUnitaryCols hVt_unit] at htri; linarith

/-- Principal Gram-defect inheritance: if `‖Vhatᵀ * Vhat - 1‖_2 ≤ δ` (`k ≤ m`), then the leading
`k`-column submatrix `Vhat_k` also satisfies `‖Vhat_kᵀ * Vhat_k - 1‖_2 ≤ δ`. -/
theorem l2_opNorm_gram_defect_submatrix_le {m k : ℕ} (hkm : k ≤ m)
    (Vhat : Matrix (Fin m) (Fin m) ℝ) {δ : ℝ} (hGram : ‖Vhatᵀ * Vhat - 1‖ ≤ δ) :
    let Vhat_k := Vhat.submatrix id (Fin.castLE hkm)
    ‖Vhat_kᵀ * Vhat_k - 1‖ ≤ δ := by
  intro Vhat_k; let M : Matrix (Fin m) (Fin m) ℝ := Vhatᵀ * Vhat - 1
  have hsub : Vhat_kᵀ * Vhat_k - 1 =
      (((M.submatrix id (Fin.castLE hkm))ᵀ).submatrix id (Fin.castLE hkm))ᵀ := by
    ext a b; simp [Vhat_k, M, Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hkm).eq_iff,
      mul_comm, eq_comm]
  rw [hsub, Matrix.l2_opNorm_transpose]
  refine (l2_opNorm_submatrix_castLE_le hkm _).trans ?_
  rw [Matrix.l2_opNorm_transpose]; exact (l2_opNorm_submatrix_castLE_le hkm M).trans hGram

/-- Quadratic remainder `(1 / 2) * (p_mn * u_S) ^ 2` in the Gram-defect singular-value lower bound
`1 - (1 / 2) p(m, n) u_S - O(u_S ^ 2)`. -/
def gesvdGramQuadRem (p_mn u_S : ℝ) : ℝ := (1 / 2 : ℝ) * (p_mn * u_S) ^ 2

/-- Definitional expansion of `gesvdGramQuadRem`. -/
theorem gesvdGramQuadRem_def (p_mn u_S : ℝ) :
    gesvdGramQuadRem p_mn u_S = (1 / 2 : ℝ) * (p_mn * u_S) ^ 2 := by rfl

/-- As `u_S → 0`, `gesvdGramQuadRem p_mn u_S = O(u_S ^ 2)`. -/
theorem isBigO_gesvdGramQuadRem_sq (p_mn : ℝ) :
    (fun u_S : ℝ ↦ gesvdGramQuadRem p_mn u_S) =O[𝓝 (0 : ℝ)] fun u_S : ℝ ↦ u_S ^ 2 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨(1 / 2 : ℝ) * p_mn ^ 2, Eventually.of_forall fun u ↦ ?_⟩
  rw [gesvdGramQuadRem_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg u)]; exact le_of_eq (by ring)

/-- **LAPACK Gram-defect singular-vector conditioning bounds with exact `1/2` first-order
coefficient**: if `Vhat_k : Matrix (Fin m) (Fin k) ℝ` (`1 ≤ k`) satisfies
`‖Vhat_kᵀ * Vhat_k - 1‖_2 ≤ p_mn * u_S` with `0 ≤ p_mn`, `0 ≤ u_S`, and `p_mn * u_S ≤ 1`, then
`√(1 - p_mn * u_S) ≤ Vhat_k.minSingularValue`, `‖Vhat_k‖_2 ≤ √(1 + p_mn * u_S)`,
`1 - (1 / 2) * p_mn * u_S - gesvdGramQuadRem p_mn u_S ≤ Vhat_k.minSingularValue`, and
`‖Vhat_k‖_2 ≤ 1 + (1 / 2) * p_mn * u_S`. -/
theorem gesvd_singularVector_bounds_of_gram_defect
    {m k : ℕ} (hk : 1 ≤ k) (Vhat_k : Matrix (Fin m) (Fin k) ℝ)
    {p_mn u_S : ℝ} (hp : 0 ≤ p_mn) (hu : 0 ≤ u_S) (h1 : p_mn * u_S ≤ 1)
    (hGram : ‖Vhat_kᵀ * Vhat_k - 1‖ ≤ p_mn * u_S) :
    Real.sqrt (1 - p_mn * u_S) ≤ Vhat_k.minSingularValue ∧
      ‖Vhat_k‖ ≤ Real.sqrt (1 + p_mn * u_S) ∧
      1 - (1 / 2 : ℝ) * p_mn * u_S - gesvdGramQuadRem p_mn u_S ≤ Vhat_k.minSingularValue ∧
      ‖Vhat_k‖ ≤ 1 + (1 / 2 : ℝ) * p_mn * u_S := by
  set t : ℝ := p_mn * u_S
  have ht0 : 0 ≤ t := mul_nonneg hp hu
  let G : Matrix (Fin k) (Fin k) ℝ := Vhat_kᵀ * Vhat_k - 1
  have hquad (x : EuclideanSpace ℝ (Fin k)) :
      |‖Vhat_k.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2| ≤ t * ‖x‖ ^ 2 := by
    have ha : (∑ i : Fin m, (Vhat_k *ᵥ x.ofLp) i ^ 2) =
        dotProduct x.ofLp ((Vhat_kᵀ * Vhat_k) *ᵥ x.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    have hb : (∑ j : Fin k, x.ofLp j ^ 2) =
        dotProduct x.ofLp ((1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ x.ofLp) := by simp [dotProduct, sq]
    have hdiff : ‖Vhat_k.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2 = ⟪x, G.toEuclideanLin x⟫_ℝ := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      change (∑ i : Fin m, (Vhat_k *ᵥ x.ofLp) i ^ 2) - ∑ j : Fin k, x.ofLp j ^ 2 = _
      rw [ha, hb, ← dotProduct_sub, ← Matrix.sub_mulVec]
      simp only [G, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, Matrix.sub_mulVec,
        Matrix.one_mulVec, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm x (G.toEuclideanLin x)).trans
      ((mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le G x) (norm_nonneg x)).trans
        (by rw [show ‖x‖ * (‖G‖ * ‖x‖) = ‖G‖ * ‖x‖ ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right hGram (sq_nonneg ‖x‖)))
  have hmin_ge : Real.sqrt (1 - t) ≤ Vhat_k.minSingularValue := by
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) :=
      ⟨k - 1, by rw [finrank_euclideanSpace, Fintype.card_fin]; exact Nat.sub_lt hk zero_lt_one⟩
    let u : EuclideanSpace ℝ (Fin k) := Vhat_k.toEuclideanLin.rightSingularBasis idx
    have hu1 : ‖u‖ = 1 := Vhat_k.toEuclideanLin.rightSingularBasis.norm_eq_one idx
    have hVu : ‖Vhat_k.toEuclideanLin u‖ = Vhat_k.minSingularValue := by
      simpa only [idx, Matrix.minSingularValue_def, Fintype.card_fin] using
        Vhat_k.toEuclideanLin.norm_apply_rightSingularBasis idx
    have hq := hquad u; rw [hVu, hu1, one_pow, mul_one] at hq
    exact Real.sqrt_le_iff.mpr ⟨Vhat_k.minSingularValue_nonneg, by linarith [(abs_le.mp hq).1]⟩
  have hop_le : ‖Vhat_k‖ ≤ Real.sqrt (1 + t) := by
    refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (Real.sqrt_nonneg _) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith [(abs_le.mp (hquad x)).2]
  have hsqrt_lo : 1 - (1 / 2 : ℝ) * t - gesvdGramQuadRem p_mn u_S ≤ Real.sqrt (1 - t) := by
    rw [gesvdGramQuadRem_def]
    change 1 - (1 / 2 : ℝ) * t - (1 / 2 : ℝ) * t ^ 2 ≤ Real.sqrt (1 - t)
    by_cases hneg : 1 - (1 / 2 : ℝ) * t - (1 / 2 : ℝ) * t ^ 2 ≤ 0
    · exact hneg.trans (Real.sqrt_nonneg _)
    · push Not at hneg; refine (Real.le_sqrt hneg.le (by linarith)).mpr ?_
      have hpos_fac : 0 ≤ 3 - 2 * t - t ^ 2 := by nlinarith
      nlinarith [show (1 - t) - (1 - (1 / 2 : ℝ) * t - (1 / 2 : ℝ) * t ^ 2) ^ 2 =
        (t ^ 2 / 4) * (3 - 2 * t - t ^ 2) by ring]
  have hsqrt_hi : Real.sqrt (1 + t) ≤ 1 + (1 / 2 : ℝ) * t :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg t]⟩
  exact ⟨hmin_ge, hop_le, by dsimp [t] at hsqrt_lo; linarith, by dsimp [t] at hsqrt_hi; linarith⟩

end GesvdPerturbation

/-! ### 2. Constructive IEEE-754 Rounded SVD, `GESVD` DEIM-CUR Bound, and Precision Selection -/

section GesvdInstantiationAndCur

open scoped Matrix.Norms.L2Operator

/-- Constructive IEEE-754 precision-`prec` rounded left orthogonal factor of `canonicalFullSVD A`.
-/
def flGesvdVhat {m n : ℕ} (prec : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.canonicalFullSVD A).U.map (FloatingPoint.rnBinade prec)

/-- Constructive IEEE-754 precision-`prec` rounded right orthogonal factor of `canonicalFullSVD A`.
-/
def flGesvdWhat {m n : ℕ} (prec : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.canonicalFullSVD A).V.map (FloatingPoint.rnBinade prec)

/-- Constructive IEEE-754 precision-`prec` full SVD witness combining exact orthogonal singular
bases of `canonicalFullSVD A` with `rnBinade prec`-rounded singular values. -/
def flRoundedFullSVD {m n : ℕ} (prec : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : FullSVD m n :=
  ⟨(Matrix.canonicalFullSVD A).U,
    fun i ↦ FloatingPoint.rnBinade prec ((Matrix.canonicalFullSVD A).s i),
    (Matrix.canonicalFullSVD A).V⟩

private lemma l2_opNorm_sub_map_rnBinade_orthogonal_le {d : ℕ} (prec : ℕ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ‖Q - Q.map (FloatingPoint.rnBinade prec)‖ ≤
      Real.sqrt d * FloatingPoint.unitRoundoff prec := by
  have hu : 0 ≤ FloatingPoint.unitRoundoff prec := (FloatingPoint.unitRoundoff_pos prec).le
  have htr : (Qᵀ * Q).trace = (1 : Matrix (Fin d) (Fin d) ℝ).trace :=
    congrArg Matrix.trace ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← sq] at htr
  have hsum_Q : ∑ i : Fin d, ∑ j : Fin d, Q i j ^ 2 = (d : ℝ) := by rwa [Finset.sum_comm]
  have hentry (i j : Fin d) :
      (Q i j - FloatingPoint.rnBinade prec (Q i j)) ^ 2 ≤
        FloatingPoint.unitRoundoff prec ^ 2 * Q i j ^ 2 := by
    have hpt : |Q i j - FloatingPoint.rnBinade prec (Q i j)| ≤
        FloatingPoint.unitRoundoff prec * |Q i j| := by
      rw [abs_sub_comm]; exact (FloatingPoint.isFloatRound_rnBinade prec (Q i j)).abs_sub_le
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hpt 2
  have hsum_le : ∑ i : Fin d, ∑ j : Fin d, (Q - Q.map (FloatingPoint.rnBinade prec)) i j ^ 2 ≤
      (Real.sqrt d * FloatingPoint.unitRoundoff prec) ^ 2 := by
    calc ∑ i : Fin d, ∑ j : Fin d, (Q - Q.map (FloatingPoint.rnBinade prec)) i j ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d, FloatingPoint.unitRoundoff prec ^ 2 * Q i j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (Real.sqrt d * FloatingPoint.unitRoundoff prec) ^ 2 := by
          simp_rw [← Finset.mul_sum]; rw [hsum_Q, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
  exact (Matrix.l2_opNorm_le_sqrt_sum_sq_entries _).trans
    ((Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg d) hu)))

/-- **Constructive IEEE-754 instantiation of the `GESVD` backward-error model**:
for every `1 ≤ prec` and `A : Matrix (Fin m) (Fin n) ℝ`, the precision-`prec` binary floating-point
approximations `flGesvdVhat prec A`, `flGesvdWhat prec A`, and `flRoundedFullSVD prec A` have all
stored entries in `IsBinaryFloat prec` and satisfy the `GESVD` backward-error hypotheses with
`u_S = FloatingPoint.unitRoundoff prec` and `p_mn = max (Real.sqrt m) (Real.sqrt n) + 1`. -/
theorem flRoundedFullSVD_backward_bounds {m n : ℕ} {prec : ℕ} (hprec : 1 ≤ prec)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    let u_S := FloatingPoint.unitRoundoff prec
    let p_mn := max (Real.sqrt m) (Real.sqrt n) + 1
    let Vhat := flGesvdVhat prec A
    let What := flGesvdWhat prec A
    let D := flRoundedFullSVD prec A
    let ΔV := D.U - Vhat
    let ΔW := D.V - What
    let E := D.eval - A
    (∀ i j, FloatingPoint.IsBinaryFloat prec (Vhat i j)) ∧
      (∀ i j, FloatingPoint.IsBinaryFloat prec (What i j)) ∧
      (∀ i, FloatingPoint.IsBinaryFloat prec (D.s i)) ∧
      D.IsFullSVD (A + E) ∧
      D.U = Vhat + ΔV ∧
      D.V = What + ΔW ∧
      ‖E‖ ≤ p_mn * u_S * ‖A‖ ∧
      ‖ΔV‖ ≤ p_mn * u_S ∧
      ‖ΔW‖ ≤ p_mn * u_S := by
  intro u_S p_mn Vhat What D ΔV ΔW E
  let D₀ := Matrix.canonicalFullSVD A
  have hD₀ : D₀.IsFullSVD A := Matrix.isFullSVD_canonicalFullSVD A
  have hu_pos : 0 < u_S := FloatingPoint.unitRoundoff_pos prec
  have hmono := FloatingPoint.rnBinade_mono hprec
  have hs_nn : ∀ i : Fin (min m n), 0 ≤ D.s i := fun i ↦ by
    change 0 ≤ FloatingPoint.rnBinade prec (D₀.s i)
    rw [← FloatingPoint.rnBinade_zero prec]; exact hmono (hD₀.2.2.1 i)
  have hD_svd : D.IsFullSVD (A + E) :=
    ⟨hD₀.1, hD₀.2.1, hs_nn, fun i j hij ↦ hmono (hD₀.2.2.2.1 hij), by dsimp [E]; abel⟩
  have hΔV_le : ‖ΔV‖ ≤ p_mn * u_S :=
    (l2_opNorm_sub_map_rnBinade_orthogonal_le prec hD₀.1).trans
      (mul_le_mul_of_nonneg_right
        ((le_max_left (Real.sqrt m) (Real.sqrt n)).trans (by dsimp [p_mn]; linarith)) hu_pos.le)
  have hΔW_le : ‖ΔW‖ ≤ p_mn * u_S :=
    (l2_opNorm_sub_map_rnBinade_orthogonal_le prec hD₀.2.1).trans
      (mul_le_mul_of_nonneg_right
        ((le_max_right (Real.sqrt m) (Real.sqrt n)).trans (by dsimp [p_mn]; linarith)) hu_pos.le)
  have hE_le : ‖E‖ ≤ p_mn * u_S * ‖A‖ := by
    let T₀ := D₀.toThin
    have hE_fac : E = T₀.U * Matrix.diagonal (fun r ↦ D.s r - D₀.s r) * T₀.Vᵀ := by
      have h1 : A + E = D.toThin.eval := hD_svd.toOrderedThinSVD.1.2.2.2
      have h2 : A = T₀.eval := hD₀.toOrderedThinSVD.1.2.2.2
      calc E = (A + E) - A := by abel
        _ = T₀.U * Matrix.diagonal D.s * T₀.Vᵀ - T₀.U * Matrix.diagonal D₀.s * T₀.Vᵀ := by
            rw [h1, h2, CompactSVD.eval_def, CompactSVD.eval_def]; rfl
        _ = T₀.U * Matrix.diagonal (fun r ↦ D.s r - D₀.s r) * T₀.Vᵀ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2
            ext a b; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring
    have hTU : ‖T₀.U‖ ≤ 1 :=
      (l2_opNorm_submatrix_castLE_le _ D₀.U).trans (l2_opNorm_le_one_of_mem_orthogonalGroup hD₀.1)
    have hTV : ‖T₀.Vᵀ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_transpose]
      exact (l2_opNorm_submatrix_castLE_le _ D₀.V).trans
        (l2_opNorm_le_one_of_mem_orthogonalGroup hD₀.2.1)
    have hd_le : ‖Matrix.diagonal (fun r ↦ D.s r - D₀.s r)‖ ≤ u_S * ‖A‖ := by
      refine l2_opNorm_diagonal_le _ (mul_nonneg hu_pos.le (norm_nonneg A)) fun r ↦ ?_
      have herr := (FloatingPoint.isFloatRound_rnBinade prec (D₀.s r)).abs_sub_le
      rw [abs_of_nonneg (hD₀.2.2.1 r)] at herr
      have hs_le : D₀.s r ≤ ‖A‖ :=
        (hD₀.2.2.2.1 (Nat.zero_le _)).trans_eq
          (hD₀.toOrderedThinSVD.singularValues_zero_eq_l2_opNorm
            (lt_of_le_of_lt (Nat.zero_le _) r.2))
      exact herr.trans (mul_le_mul_of_nonneg_left hs_le hu_pos.le)
    have hE1 : ‖E‖ ≤ u_S * ‖A‖ := by
      rw [hE_fac]
      exact (l2_opNorm_mul_three T₀.U _ T₀.Vᵀ).trans
        ((mul_le_mul (mul_le_mul hTU hd_le (norm_nonneg _) zero_le_one) hTV (norm_nonneg _)
          (mul_nonneg zero_le_one (mul_nonneg hu_pos.le (norm_nonneg A)))).trans_eq (by ring))
    have hp1 : 1 ≤ p_mn := by
      have : 0 ≤ max (Real.sqrt m) (Real.sqrt n) := le_trans (Real.sqrt_nonneg m) (le_max_left _ _)
      dsimp [p_mn]; linarith
    exact (hE1.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hp1 (mul_nonneg hu_pos.le (norm_nonneg A)))).trans_eq (by ring)
  exact ⟨fun i j ↦ FloatingPoint.isBinaryFloat_rnBinade hprec _,
    fun i j ↦ FloatingPoint.isBinaryFloat_rnBinade hprec _,
    fun i ↦ FloatingPoint.isBinaryFloat_rnBinade hprec _,
    hD_svd, by dsimp [ΔV]; abel, by dsimp [ΔW]; abel, hE_le, hΔV_le, hΔW_le⟩

private lemma linearIndependent_col_of_minSingularValue_pos {d r : ℕ}
    {M : Matrix (Fin d) (Fin r) ℝ} (hpos : 0 < M.minSingularValue) : LinearIndependent ℝ M.col := by
  have hinj := ((Matrix.minSingularValue_pos_iff M).mp hpos).2
  exact Matrix.mulVec_injective_iff.mp fun x y hxy ↦
    WithLp.toLp_injective 2 (hinj (WithLp.ofLp_injective 2 hxy))

private lemma amp_mul_le_of_bounds {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {x s amp : ℝ} (hamp0 : 0 ≤ amp) (hx : x ≤ a) (hs : b ≤ s) (hamp : amp ≤ c * (d / s)) :
    x * amp ≤ (a / b) * c * d := by
  have hdiv : d / s ≤ d / b := div_le_div_of_nonneg_left hd hb hs
  exact (mul_le_mul hx (hamp.trans (mul_le_mul_of_nonneg_left hdiv hc)) hamp0 ha).trans_eq (by ring)

/-- **End-to-end `GESVD` DEIM-CUR approximation bound**:
under the `GESVD` backward-error hypotheses with `1 ≤ k < min m n` and `p_mn * u_S < 1`, the greedy
DEIM index selections on `Vhat_k` and `What_k` are well-defined and yield an explicit spectral CUR
error bound combining $(\theta = 1, \varphi = 4 p(m, n) u_S \|A\|_2 + O(u_S^2))$ with the exact-DEIM
amplification bounds. -/
theorem l2_opNorm_sub_curApprox_gesvd_le
    {m n k : ℕ} [NeZero m] [NeZero n] (hk : 1 ≤ k) (hmn : k < min m n)
    (A E : Matrix (Fin m) (Fin n) ℝ) (Vhat ΔV : Matrix (Fin m) (Fin m) ℝ)
    (What ΔW : Matrix (Fin n) (Fin n) ℝ) (D : FullSVD m n)
    {p_mn u_S : ℝ} (hp : 0 ≤ p_mn) (hu : 0 ≤ u_S) (hpu : p_mn * u_S < 1)
    (hD : D.IsFullSVD (A + E)) (hU_eq : D.U = Vhat + ΔV) (hV_eq : D.V = What + ΔW)
    (hE : ‖E‖ ≤ p_mn * u_S * ‖A‖) (hΔV : ‖ΔV‖ ≤ p_mn * u_S) (hΔW : ‖ΔW‖ ≤ p_mn * u_S) :
    let hkm : k ≤ m := le_of_lt (lt_of_lt_of_le hmn (min_le_left m n))
    let hkn : k ≤ n := le_of_lt (lt_of_lt_of_le hmn (min_le_right m n))
    let Vhat_k := Vhat.submatrix id (Fin.castLE hkm)
    let What_k := What.submatrix id (Fin.castLE hkn)
    0 < Vhat_k.minSingularValue ∧ 0 < What_k.minSingularValue ∧
      ‖A - curApprox A (Matrix.deimIndices Vhat_k) (Matrix.deimIndices What_k)‖ ≤
        ((1 + p_mn * u_S) / (1 - p_mn * u_S)) *
          (Real.sqrt ((n : ℝ) * k / 3) + Real.sqrt ((m : ℝ) * k / 3)) * (2 : ℝ) ^ k *
          ((Matrix.toEuclideanLin A).singularValues k +
            4 * p_mn * u_S * ‖A‖ + gesvdHigherOrderRem p_mn u_S ‖A‖) := by
  intro hkm hkn Vhat_k What_k
  let Shat_k := Matrix.diagonal fun j : Fin k ↦
    D.s ⟨j.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le j.2 hkm, lt_of_lt_of_le j.2 hkn⟩⟩
  have hSVD := l2_opNorm_sub_gesvd_truncated_le hk hkm hkn A E Vhat ΔV What ΔW D hp hu
    hD hU_eq hV_eq hE hΔV hΔW
  obtain ⟨hV_min, hV_op⟩ := gesvd_singularVector_bounds_of_opNorm hk hkm Vhat ΔV (hU_eq ▸ hD.1) hΔV
  obtain ⟨hW_min, hW_op⟩ := gesvd_singularVector_bounds_of_opNorm hk hkn What ΔW
    (hV_eq ▸ hD.2.1) hΔW
  have h1_pos : 0 < 1 - p_mn * u_S := sub_pos.mpr hpu
  have hV_pos : 0 < Vhat_k.minSingularValue := h1_pos.trans_le hV_min
  have hW_pos : 0 < What_k.minSingularValue := h1_pos.trans_le hW_min
  have hcur := l2_opNorm_sub_curApprox_deimIndices_le hk hmn A Vhat_k Shat_k What_k
    (linearIndependent_col_of_minSingularValue_pos hV_pos)
    (linearIndependent_col_of_minSingularValue_pos hW_pos) hSVD
  have hfac_p := amp_mul_le_of_bounds (by positivity) h1_pos (Real.sqrt_nonneg _) (by positivity)
    (leftAmpFactor_nonneg _ _) hV_op hV_min (leftAmpFactor_deimIndices_le Vhat_k hV_pos)
  have hfac_q := amp_mul_le_of_bounds (by positivity) h1_pos (Real.sqrt_nonneg _) (by positivity)
    (rightAmpFactor_nonneg _ _) hW_op hW_min (rightAmpFactor_deimIndices_le What_k hW_pos)
  have herr_nn : 0 ≤ 1 * (Matrix.toEuclideanLin A).singularValues k +
      (4 * p_mn * u_S * ‖A‖ + gesvdHigherOrderRem p_mn u_S ‖A‖) := by
    have := (Matrix.toEuclideanLin A).singularValues_nonneg k
    have := gesvdHigherOrderRem_nonneg hp hu (norm_nonneg A); positivity
  exact ⟨hV_pos, hW_pos, hcur.trans
    ((mul_le_mul_of_nonneg_right (add_le_add hfac_q hfac_p) herr_nn).trans_eq (by ring))⟩

/-- **Precision-selection criterion for `GESVD`**:
establishes the exact singular-value ratio identity
`σ_{k+1}(A) / (4 p(m, n) σ_1(A)) = ‖A - A_k‖_2 / (4 p(m, n) ‖A‖_2)` and proves that whenever
`u_S ≤ ε * (‖A - A.truncatedSVD k‖_2 / (4 * p_mn * ‖A‖_2))` (`0 < p_mn`, `A ≠ 0`), the leading
`GESVD` rounding perturbation `4 * p_mn * u_S * ‖A‖_2` is bounded by `ε * σ_{k+1}(A)`. -/
theorem gesvd_precision_selection_bound
    {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    (A E : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0)
    (Vhat ΔV : Matrix (Fin m) (Fin m) ℝ) (What ΔW : Matrix (Fin n) (Fin n) ℝ) (D : FullSVD m n)
    {p_mn u_S ε : ℝ} (hp : 0 < p_mn) (hu : 0 ≤ u_S) (hD : D.IsFullSVD (A + E))
    (hU_eq : D.U = Vhat + ΔV) (hV_eq : D.V = What + ΔW) (hE : ‖E‖ ≤ p_mn * u_S * ‖A‖)
    (hΔV : ‖ΔV‖ ≤ p_mn * u_S) (hΔW : ‖ΔW‖ ≤ p_mn * u_S)
    (hu_sel : u_S ≤ ε * (‖A - A.truncatedSVD k‖ / (4 * p_mn * ‖A‖))) :
    let Vhat_k := Vhat.submatrix id (Fin.castLE hkm)
    let What_k := What.submatrix id (Fin.castLE hkn)
    let Shat_k := Matrix.diagonal fun j : Fin k ↦
      D.s ⟨j.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le j.2 hkm, lt_of_lt_of_le j.2 hkn⟩⟩
    (Matrix.toEuclideanLin A).singularValues k /
        (4 * p_mn * (Matrix.toEuclideanLin A).singularValues 0) =
      ‖A - A.truncatedSVD k‖ / (4 * p_mn * ‖A‖) ∧
    4 * p_mn * u_S * ‖A‖ ≤ ε * (Matrix.toEuclideanLin A).singularValues k ∧
    ‖A - Vhat_k * Shat_k * What_kᵀ‖ ≤
      (1 + ε) * (Matrix.toEuclideanLin A).singularValues k +
        gesvdHigherOrderRem p_mn u_S ‖A‖ := by
  intro Vhat_k What_k Shat_k
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hσk := Matrix.l2_opNorm_sub_truncatedSVD A k
  have hσ0 := Matrix.l2_opNorm_eq_singularValues_zero A
  have hdenom_pos : 0 < 4 * p_mn * ‖A‖ := by positivity
  have hphi_le : 4 * p_mn * u_S * ‖A‖ ≤ ε * (Matrix.toEuclideanLin A).singularValues k := by
    have hmul := mul_le_mul_of_nonneg_left hu_sel hdenom_pos.le
    have hcancel : (4 * p_mn * ‖A‖) * (ε * (‖A - A.truncatedSVD k‖ / (4 * p_mn * ‖A‖))) =
        ε * ‖A - A.truncatedSVD k‖ := by field_simp [hdenom_pos.ne']
    rw [hcancel, hσk] at hmul; linarith
  have hSVD := l2_opNorm_sub_gesvd_truncated_le hk hkm hkn A E Vhat ΔV What ΔW D hp.le hu
    hD hU_eq hV_eq hE hΔV hΔW
  exact ⟨by rw [hσk, hσ0], hphi_le, by linarith⟩

end GesvdInstantiationAndCur

end Papers.arxiv_2609_24509
