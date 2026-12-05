module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix",
   arXiv:2609.31983 (v1), https://arxiv.org/abs/2609.31983. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.InnerProductSpace.YuWangSamworth.SinTheta

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Top-K Subspace Overlap and Instability Metrics

Formalizes Section 2 of Fangshuo Liao and Anastasios Kyrillidis,
*Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix*
(`arXiv:2609.31983v1`), on canonical `Matrix` and `EuclideanSpace` carriers:

- `subspaceOverlap`: the cosine-angle subspace overlap metric between two `p × K` frames;
- `subspaceOverlap_eq_frobenius_norm_sq`: equivalence with `K⁻¹ * ‖U_Kᵀ * U_K'‖_F^2`;
- `subspaceOverlap_eq_one_sub_proj_diff_sq`: equivalence with
  `1 - (2K)⁻¹ * ‖U_K U_Kᵀ - U_K' U_K'ᵀ‖_F^2`;
- `davis_kahan_proj_diff_sq_le`: unconditional Davis–Kahan Frobenius projector bound
  `‖U_K U_Kᵀ - U_K' U_K'ᵀ‖_F^2 ≤ (8 / δ^2) * ‖H - H'‖_F^2`;
- `subspaceOverlap_ge_of_hessian_fderiv_bound`: unconditional Equation (2) overlap lower bound
  under uniform Fréchet derivative bound `‖DH(θ'')‖ ≤ L`;
- `subspaceInstability`: the parameter-step-normalized subspace instability metric;
- `subspaceInstability_eq_proj_diff_div`: equivalence with projector Frobenius Lipschitz quotient;
- `subspaceInstability_le_inv_norm_sub`: universal upper bound `Instability ≤ ‖θ - θ'‖⁻¹`.

## Source correspondence

* `main.tex` (`arXiv:2609.31983v1`), Section 2:
  - `\label{eq:overlap_metric}` (Eq. 1) -> `subspaceOverlap`, `subspaceOverlap_eq_frobenius_norm_sq`
  - Eq. (2) -> `subspaceOverlap_eq_one_sub_proj_diff_sq`, `subspaceOverlap_ge_of_proj_bound`,
    `davis_kahan_proj_diff_sq_le`, `subspaceOverlap_ge_of_hessian_fderiv_bound`
  - `\label{eq:stability_metric}` (Eq. 3) -> `subspaceInstability`,
    `subspaceInstability_eq_proj_diff_div`, `subspaceInstability_le_inv_norm_sub`

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_31983

section OverlapAndInstability

variable {p K : ℕ}

/-- The subspace overlap metric between two `p × K` matrices `U_K` and `U_K'`:
$$\mathrm{Overlap}(U_K, U_K') = \frac{\mathrm{Tr}(U_K U_K^\top U_K' U_K'^\top)}
{\sqrt{\mathrm{Tr}(U_K U_K^\top)\mathrm{Tr}(U_K' U_K'^\top)}}.$$ -/
noncomputable def subspaceOverlap (U_K U_K' : Matrix (Fin p) (Fin K) ℝ) : ℝ :=
  (U_K * U_Kᵀ * (U_K' * U_K'ᵀ)).trace /
    Real.sqrt ((U_K * U_Kᵀ).trace * (U_K' * U_K'ᵀ).trace)

/-- Definitional expansion of `subspaceOverlap`. -/
theorem subspaceOverlap_def (U_K U_K' : Matrix (Fin p) (Fin K) ℝ) :
    subspaceOverlap U_K U_K' =
      (U_K * U_Kᵀ * (U_K' * U_K'ᵀ)).trace /
        Real.sqrt ((U_K * U_Kᵀ).trace * (U_K' * U_K'ᵀ).trace) :=
  rfl

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_norm_sq_eq_trace_transpose_mul
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply]

private theorem trace_mul_transpose_of_isOrthonormalCols
    {U : Matrix (Fin p) (Fin K) ℝ} (hU : U.IsOrthonormalCols) :
    (U * Uᵀ).trace = (K : ℝ) := by
  rw [Matrix.trace_mul_comm, Matrix.isOrthonormalCols_iff.mp hU, Matrix.trace_one,
    Fintype.card_fin]

open scoped Matrix.Norms.Frobenius in
/-- **Equation (1) (`eq:overlap_metric`)**: For orthonormal-column frames `U_K, U_K' : ℝ^{p × K}`
with `1 ≤ K`, `subspaceOverlap U_K U_K' = (1 / K) * ‖U_Kᵀ * U_K'‖_F^2`. -/
theorem subspaceOverlap_eq_frobenius_norm_sq (hK : 1 ≤ K)
    {U_K U_K' : Matrix (Fin p) (Fin K) ℝ}
    (hU : U_K.IsOrthonormalCols) (hU' : U_K'.IsOrthonormalCols) :
    subspaceOverlap U_K U_K' = (1 / (K : ℝ)) * ‖U_Kᵀ * U_K'‖ ^ 2 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have htr1 : (U_K * U_Kᵀ).trace = K := trace_mul_transpose_of_isOrthonormalCols hU
  have htr2 : (U_K' * U_K'ᵀ).trace = K := trace_mul_transpose_of_isOrthonormalCols hU'
  have hsqrt : Real.sqrt ((U_K * U_Kᵀ).trace * (U_K' * U_K'ᵀ).trace) = K := by
    rw [htr1, htr2, ← sq, Real.sqrt_sq hKpos.le]
  have hnum : (U_K * U_Kᵀ * (U_K' * U_K'ᵀ)).trace = ‖U_Kᵀ * U_K'‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hcyc : (U_K * U_Kᵀ * (U_K' * U_K'ᵀ)).trace =
        (U_K'ᵀ * (U_K * U_Kᵀ * U_K')).trace := by
      simpa [Matrix.mul_assoc] using
        Matrix.trace_mul_comm (U_K * U_Kᵀ * U_K') U_K'ᵀ
    rw [hcyc]
    simp [Matrix.mul_assoc]
  rw [subspaceOverlap_def, hnum, hsqrt, one_div, mul_comm]
  rfl

open scoped Matrix.Norms.Frobenius in
private theorem proj_diff_sq_eq_two_mul_card_sub_frobenius_norm_sq
    {U_K U_K' : Matrix (Fin p) (Fin K) ℝ}
    (hU : U_K.IsOrthonormalCols) (hU' : U_K'.IsOrthonormalCols) :
    ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2 = 2 * (K : ℝ) - 2 * ‖U_Kᵀ * U_K'‖ ^ 2 := by
  let P₁ := U_K * U_Kᵀ
  let P₂ := U_K' * U_K'ᵀ
  have hP₁T : P₁ᵀ = P₁ := by simp [P₁, Matrix.transpose_mul]
  have hP₂T : P₂ᵀ = P₂ := by simp [P₂, Matrix.transpose_mul]
  have hP₁sq : P₁ * P₁ = P₁ := by
    calc
      P₁ * P₁ = U_K * (U_Kᵀ * U_K) * U_Kᵀ := by simp [P₁, Matrix.mul_assoc]
      _ = P₁ := by rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one]
  have hP₂sq : P₂ * P₂ = P₂ := by
    calc
      P₂ * P₂ = U_K' * (U_K'ᵀ * U_K') * U_K'ᵀ := by simp [P₂, Matrix.mul_assoc]
      _ = P₂ := by rw [Matrix.isOrthonormalCols_iff.mp hU', Matrix.mul_one]
  have hdiff_sq : ‖P₁ - P₂‖ ^ 2 = 2 * (K : ℝ) - 2 * (P₁ * P₂).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_sub, hP₁T, hP₂T,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP₁sq, hP₂sq,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      trace_mul_transpose_of_isOrthonormalCols hU,
      trace_mul_transpose_of_isOrthonormalCols hU',
      Matrix.trace_mul_comm P₂ P₁]
    ring
  have htr : (P₁ * P₂).trace = ‖U_Kᵀ * U_K'‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hcyc : (U_K * U_Kᵀ * (U_K' * U_K'ᵀ)).trace =
        (U_K'ᵀ * (U_K * U_Kᵀ * U_K')).trace := by
      simpa [Matrix.mul_assoc] using Matrix.trace_mul_comm (U_K * U_Kᵀ * U_K') U_K'ᵀ
    simpa [P₁, P₂, Matrix.mul_assoc] using hcyc
  rw [hdiff_sq, htr]

open scoped Matrix.Norms.Frobenius in
/-- **Equation (2)**: For orthonormal-column frames `U_K, U_K' : ℝ^{p × K}` with `1 ≤ K`,
`subspaceOverlap U_K U_K' = 1 - (1 / (2K)) * ‖U_K U_Kᵀ - U_K' U_K'ᵀ‖_F^2`. -/
theorem subspaceOverlap_eq_one_sub_proj_diff_sq (hK : 1 ≤ K)
    {U_K U_K' : Matrix (Fin p) (Fin K) ℝ}
    (hU : U_K.IsOrthonormalCols) (hU' : U_K'.IsOrthonormalCols) :
    subspaceOverlap U_K U_K' =
      1 - (1 / (2 * (K : ℝ))) * ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [subspaceOverlap_eq_frobenius_norm_sq hK hU hU',
    proj_diff_sq_eq_two_mul_card_sub_frobenius_norm_sq hU hU']
  field_simp [hKne]
  ring

open scoped Matrix.Norms.Frobenius in
/-- `subspaceOverlap` is nonnegative for orthonormal-column frames with `1 ≤ K`. -/
theorem subspaceOverlap_nonneg (hK : 1 ≤ K)
    {U_K U_K' : Matrix (Fin p) (Fin K) ℝ}
    (hU : U_K.IsOrthonormalCols) (hU' : U_K'.IsOrthonormalCols) :
    0 ≤ subspaceOverlap U_K U_K' := by
  rw [subspaceOverlap_eq_frobenius_norm_sq hK hU hU']
  positivity

open scoped Matrix.Norms.Frobenius in
/-- `subspaceOverlap` is at most `1` for orthonormal-column frames with `1 ≤ K`. -/
theorem subspaceOverlap_le_one (hK : 1 ≤ K)
    {U_K U_K' : Matrix (Fin p) (Fin K) ℝ}
    (hU : U_K.IsOrthonormalCols) (hU' : U_K'.IsOrthonormalCols) :
    subspaceOverlap U_K U_K' ≤ 1 := by
  rw [subspaceOverlap_eq_one_sub_proj_diff_sq hK hU hU']
  have hnonneg : 0 ≤ (1 / (2 * (K : ℝ))) * ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2 := by positivity
  linarith

open scoped Matrix.Norms.Frobenius in
/-- **Equation (2) perturbation chain**: if the squared projector difference is bounded by
`γ * ‖H - H'‖_F^2` and `‖H - H'‖_F ≤ L * ‖θ - θ'‖`, then
`subspaceOverlap U_K U_K' ≥ 1 - (γ * L^2 / (2K)) * ‖θ - θ'‖^2`. -/
theorem subspaceOverlap_ge_of_proj_bound (hK : 1 ≤ K)
    {U_K U_K' : Matrix (Fin p) (Fin K) ℝ}
    (hU : U_K.IsOrthonormalCols) (hU' : U_K'.IsOrthonormalCols)
    {H H' : Matrix (Fin p) (Fin p) ℝ} {θ θ' : EuclideanSpace ℝ (Fin p)}
    {γ L : ℝ} (hγ : 0 ≤ γ)
    (hdk : ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2 ≤ γ * ‖H - H'‖ ^ 2)
    (hlip : ‖H - H'‖ ≤ L * ‖θ - θ'‖) :
    1 - (γ * L ^ 2 / (2 * (K : ℝ))) * ‖θ - θ'‖ ^ 2 ≤ subspaceOverlap U_K U_K' := by
  have hKpos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
  have hHsq : ‖H - H'‖ ^ 2 ≤ (L * ‖θ - θ'‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have hproj : ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2 ≤ γ * L ^ 2 * ‖θ - θ'‖ ^ 2 :=
    hdk.trans ((mul_le_mul_of_nonneg_left hHsq hγ).trans_eq (by ring))
  rw [subspaceOverlap_eq_one_sub_proj_diff_sq hK hU hU']
  have hdiv : (1 / (2 * (K : ℝ))) * ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2 ≤
      (γ * L ^ 2 / (2 * (K : ℝ))) * ‖θ - θ'‖ ^ 2 := by
    calc
      (1 / (2 * (K : ℝ))) * ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2
          ≤ (1 / (2 * (K : ℝ))) * (γ * L ^ 2 * ‖θ - θ'‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hproj (by positivity)
      _ = (γ * L ^ 2 / (2 * (K : ℝ))) * ‖θ - θ'‖ ^ 2 := by ring
  linarith

private theorem inner_toEuclideanLin_single_eq
    {m n : ℕ} (A : Matrix (Fin p) (Fin m) ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    ⟪A.toEuclideanLin (EuclideanSpace.single i 1),
      B.toEuclideanLin (EuclideanSpace.single j 1)⟫_ℝ = (Aᵀ * B) i j := by
  rw [PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hA : (A.toEuclideanLin (EuclideanSpace.single i 1)).ofLp k = A k i := by
    change (A *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) k = A k i
    simp [Matrix.mulVec, dotProduct]
  have hB : (B.toEuclideanLin (EuclideanSpace.single j 1)).ofLp k = B k j := by
    change (B *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) k = B k j
    simp [Matrix.mulVec, dotProduct]
  rw [RCLike.inner_apply, conj_trivial, hA, hB, Matrix.transpose_apply, mul_comm]

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_seminorm_toEuclideanLin_sub_sq
    (H H' : Matrix (Fin p) (Fin p) ℝ) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p))
      (H'.toEuclideanLin - H.toEuclideanLin) ^ 2 = ‖H - H'‖ ^ 2 := by
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq
      (EuclideanSpace.basisFun (Fin p) ℝ) (EuclideanSpace.basisFun (Fin p) ℝ),
    ← map_sub Matrix.toEuclideanLin H' H]
  have hterm (i j : Fin p) :
      ‖⟪EuclideanSpace.basisFun (Fin p) ℝ j,
        (H' - H).toEuclideanLin (EuclideanSpace.basisFun (Fin p) ℝ i)⟫_ℝ‖ ^ 2 =
        ((H' - H) j i) ^ 2 := by
    have hb (k : Fin p) :
        EuclideanSpace.basisFun (Fin p) ℝ k =
          (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (EuclideanSpace.single k 1) := by
      ext r
      change (EuclideanSpace.basisFun (Fin p) ℝ k).ofLp r =
        ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ (EuclideanSpace.single k (1 : ℝ)).ofLp) r
      rw [Matrix.one_mulVec, EuclideanSpace.basisFun_apply]
    rw [hb j, EuclideanSpace.basisFun_apply, inner_toEuclideanLin_single_eq, Matrix.transpose_one,
      Matrix.one_mul, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [← norm_sub_rev H' H, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_comm]
  simp [sq]

open scoped Matrix.Norms.Frobenius in
/-- **Davis–Kahan Frobenius inequality (Equation 2, first inequality)**:
for real symmetric `p × p` matrices `H, H'` and orthonormal-column `K`-eigenframes `U_K, U_K'`
selected at identical sorted eigenvalue indices `e : Fin K ↪ Fin p` with eigengap `δ > 0`,
`‖U_K U_Kᵀ - U_K' U_K'ᵀ‖_F^2 ≤ (8 / δ^2) * ‖H - H'‖_F^2`. -/
theorem davis_kahan_proj_diff_sq_le
    {H H' : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsSymm) (hH' : H'.IsSymm)
    {U_K U_K' : Matrix (Fin p) (Fin K) ℝ}
    (hU : U_K.IsOrthonormalCols) (hU' : U_K'.IsOrthonormalCols)
    (e : Fin K ↪ Fin p)
    (hu : LinearMap.IsSymmetric.IsOrderedEigenframe
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hH))
      finrank_euclideanSpace_fin e
      (fun i ↦ U_K.toEuclideanLin (EuclideanSpace.single i 1)))
    (hv : LinearMap.IsSymmetric.IsOrderedEigenframe
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hH'))
      finrank_euclideanSpace_fin e
      (fun i ↦ U_K'.toEuclideanLin (EuclideanSpace.single i 1)))
    {δ : ℝ} (hd : 0 < δ)
    (hgap : ∀ (i : Fin K) (k : Fin p), k ∉ Set.range e →
      δ ≤ |(Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr hH)).eigenvalues finrank_euclideanSpace_fin (e i) -
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr hH)).eigenvalues finrank_euclideanSpace_fin k|) :
    ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2 ≤ (8 / δ ^ 2) * ‖H - H'‖ ^ 2 := by
  let u : Fin K → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ U_K.toEuclideanLin (EuclideanSpace.single i 1)
  let v : Fin K → EuclideanSpace ℝ (Fin p) :=
    fun i ↦ U_K'.toEuclideanLin (EuclideanSpace.single i 1)
  have hu_orth : Orthonormal ℝ u :=
    (LinearMap.IsSymmetric.isOrderedEigenframe_iff.mp hu).orthonormal
  have hv_orth : Orthonormal ℝ v :=
    (LinearMap.IsSymmetric.isOrderedEigenframe_iff.mp hv).orthonormal
  have hinner_sum : ∑ j : Fin K, ∑ i : Fin K, ‖⟪u i, v j⟫_ℝ‖ ^ 2 = ‖U_Kᵀ * U_K'‖ ^ 2 := by
    simp_rw [u, v, inner_toEuclideanLin_single_eq, Real.norm_eq_abs, sq_abs]
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    simp [sq]
  have hsin_eq :
      (Submodule.span ℝ (Set.range u)).sinThetaFrobenius (Submodule.span ℝ (Set.range v)) ^ 2 =
        (K : ℝ) - ‖U_Kᵀ * U_K'‖ ^ 2 := by
    rw [Submodule.sinThetaFrobenius_comm (Submodule.span ℝ (Set.range u))
        (Submodule.span ℝ (Set.range v)) (hu.finrank_span.trans hv.finrank_span.symm),
      Submodule.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal
        (Submodule.span ℝ (Set.range u)) (Submodule.span ℝ (Set.range v))
        hu_orth hv_orth rfl rfl,
      TauCeti.sinThetaSq_eq_card_sub_sum_norm_inner_sq, Fintype.card_fin, hinner_sum]
  have hproj_eq :
      ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2 =
        2 * (Submodule.span ℝ (Set.range u)).sinThetaFrobenius
          (Submodule.span ℝ (Set.range v)) ^ 2 := by
    rw [proj_diff_sq_eq_two_mul_card_sub_frobenius_norm_sq hU hU', hsin_eq]
    ring
  have hdk_lin := LinearMap.IsSymmetric.sinThetaFrobenius_orderedEigenframe_le hu hv hd hgap
  have hdk_frob :
      (Submodule.span ℝ (Set.range u)).sinThetaFrobenius (Submodule.span ℝ (Set.range v)) ≤
        2 * TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
          (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p))
          (H'.toEuclideanLin - H.toEuclideanLin) / δ := by
    refine hdk_lin.trans ?_
    gcongr
    exact min_le_right _ _
  have hsq_le :
      (Submodule.span ℝ (Set.range u)).sinThetaFrobenius (Submodule.span ℝ (Set.range v)) ^ 2 ≤
        (2 * TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
          (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p))
          (H'.toEuclideanLin - H.toEuclideanLin) / δ) ^ 2 :=
    pow_le_pow_left₀ (Submodule.sinThetaFrobenius_nonneg _ _) hdk_frob 2
  calc
    ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2
        = 2 * (Submodule.span ℝ (Set.range u)).sinThetaFrobenius
            (Submodule.span ℝ (Set.range v)) ^ 2 := hproj_eq
    _ ≤ 2 * (2 * TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
          (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p))
          (H'.toEuclideanLin - H.toEuclideanLin) / δ) ^ 2 := by linarith
    _ = (8 / δ ^ 2) * TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
          (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p))
          (H'.toEuclideanLin - H.toEuclideanLin) ^ 2 := by ring
    _ = (8 / δ ^ 2) * ‖H - H'‖ ^ 2 := by
      rw [frobenius_seminorm_toEuclideanLin_sub_sq]

open scoped Matrix.Norms.Frobenius in
/-- **Equation (2) full perturbation chain**: if `Hfn : ℝ^p → ℝ^{p × p}` has Fréchet derivative
`DH` bounded in operator norm by `L`, `Hfn θ` and `Hfn θ'` are symmetric with ordered top-`K`
eigenframes `U_K, U_K'` at indices `e : Fin K ↪ Fin p` (`1 ≤ K`), and `Hfn θ` has eigengap
`δ > 0`, then
`subspaceOverlap U_K U_K' ≥ 1 - ((8 / δ^2) * L^2 / (2K)) * ‖θ - θ'‖^2`. -/
theorem subspaceOverlap_ge_of_hessian_fderiv_bound
    (Hfn : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ)
    (DH : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) →L[ℝ] Matrix (Fin p) (Fin p) ℝ)
    (hH_fderiv : ∀ θ'', HasFDerivAt Hfn (DH θ'') θ'')
    {L : ℝ} (hL : ∀ θ'', (DH θ'').opNorm ≤ L)
    (hK : 1 ≤ K)
    (θ θ' : EuclideanSpace ℝ (Fin p))
    (hH : (Hfn θ).IsSymm) (hH' : (Hfn θ').IsSymm)
    {U_K U_K' : Matrix (Fin p) (Fin K) ℝ}
    (hU : U_K.IsOrthonormalCols) (hU' : U_K'.IsOrthonormalCols)
    (e : Fin K ↪ Fin p)
    (hu : LinearMap.IsSymmetric.IsOrderedEigenframe
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hH))
      finrank_euclideanSpace_fin e
      (fun i ↦ U_K.toEuclideanLin (EuclideanSpace.single i 1)))
    (hv : LinearMap.IsSymmetric.IsOrderedEigenframe
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hH'))
      finrank_euclideanSpace_fin e
      (fun i ↦ U_K'.toEuclideanLin (EuclideanSpace.single i 1)))
    {δ : ℝ} (hd : 0 < δ)
    (hgap : ∀ (i : Fin K) (k : Fin p), k ∉ Set.range e →
      δ ≤ |(Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr hH)).eigenvalues finrank_euclideanSpace_fin (e i) -
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr hH)).eigenvalues finrank_euclideanSpace_fin k|) :
    1 - ((8 / δ ^ 2) * L ^ 2 / (2 * (K : ℝ))) * ‖θ - θ'‖ ^ 2 ≤ subspaceOverlap U_K U_K' := by
  have hlip : ‖Hfn θ - Hfn θ'‖ ≤ L * ‖θ - θ'‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun θ'' _ ↦ (hH_fderiv θ'').differentiableAt)
      (fun θ'' _ ↦ ContinuousLinearMap.opNorm_le_bound _
        ((DH θ'').opNorm_nonneg.trans (hL θ'')) fun v ↦
          (congrArg norm (DFunLike.congr_fun (hH_fderiv θ'').fderiv v)).trans_le
            (((DH θ'').le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hL θ'') (norm_nonneg v))))
      (Set.mem_univ θ') (Set.mem_univ θ)
  exact subspaceOverlap_ge_of_proj_bound hK hU hU' (by positivity)
    (davis_kahan_proj_diff_sq_le hH hH' hU hU' e hu hv hd hgap) hlip

open scoped Matrix.Norms.Frobenius in
/-- The parameter-update-normalized subspace instability metric (Equation 3):
$$\mathrm{Instability}(U_K(\theta), U_K(\theta')) :=
\sqrt{1 - K^{-1}\|U_K(\theta)^\top U_K(\theta')\|_F^2} / \|\theta - \theta'\|_2.$$ -/
noncomputable def subspaceInstability (U_K U_K' : Matrix (Fin p) (Fin K) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.sqrt (1 - (1 / (K : ℝ)) * ‖U_Kᵀ * U_K'‖ ^ 2) / ‖θ - θ'‖

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `subspaceInstability`. -/
theorem subspaceInstability_def (U_K U_K' : Matrix (Fin p) (Fin K) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin p)) :
    subspaceInstability U_K U_K' θ θ' =
      Real.sqrt (1 - (1 / (K : ℝ)) * ‖U_Kᵀ * U_K'‖ ^ 2) / ‖θ - θ'‖ :=
  rfl

open scoped Matrix.Norms.Frobenius in
/-- **Equation (3) (`eq:stability_metric`)**: For orthonormal-column frames `U_K, U_K'` with
`1 ≤ K`, `subspaceInstability U_K U_K' θ θ' = ‖U_K U_Kᵀ - U_K' U_K'ᵀ‖_F / (√(2K) * ‖θ - θ'‖)`. -/
theorem subspaceInstability_eq_proj_diff_div (hK : 1 ≤ K)
    {U_K U_K' : Matrix (Fin p) (Fin K) ℝ}
    (hU : U_K.IsOrthonormalCols) (hU' : U_K'.IsOrthonormalCols)
    (θ θ' : EuclideanSpace ℝ (Fin p)) :
    subspaceInstability U_K U_K' θ θ' =
      ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ / (Real.sqrt (2 * (K : ℝ)) * ‖θ - θ'‖) := by
  have hKpos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
  have h1 := subspaceOverlap_eq_frobenius_norm_sq hK hU hU'
  have h2 := subspaceOverlap_eq_one_sub_proj_diff_sq hK hU hU'
  have hinner : 1 - (1 / (K : ℝ)) * ‖U_Kᵀ * U_K'‖ ^ 2 =
      ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2 / (2 * (K : ℝ)) := by
    linarith [show (1 / (2 * (K : ℝ))) * ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2 =
      ‖U_K * U_Kᵀ - U_K' * U_K'ᵀ‖ ^ 2 / (2 * (K : ℝ)) by ring]
  rw [subspaceInstability_def, hinner, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    div_div]

open scoped Matrix.Norms.Frobenius in
/-- **Section 2 upper bound (line 87)**: `subspaceInstability U_K U_K' θ θ' ≤ ‖θ - θ'‖⁻¹`. -/
theorem subspaceInstability_le_inv_norm_sub
    (U_K U_K' : Matrix (Fin p) (Fin K) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin p)) :
    subspaceInstability U_K U_K' θ θ' ≤ ‖θ - θ'‖⁻¹ := by
  have hnonneg : 0 ≤ (1 / (K : ℝ)) * ‖U_Kᵀ * U_K'‖ ^ 2 := by positivity
  have hle1 : 1 - (1 / (K : ℝ)) * ‖U_Kᵀ * U_K'‖ ^ 2 ≤ 1 := by linarith
  have hsqrt : Real.sqrt (1 - (1 / (K : ℝ)) * ‖U_Kᵀ * U_K'‖ ^ 2) ≤ 1 := by
    calc
      Real.sqrt (1 - (1 / (K : ℝ)) * ‖U_Kᵀ * U_K'‖ ^ 2) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt hle1
      _ = 1 := Real.sqrt_one
  rw [subspaceInstability_def, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) hsqrt

end OverlapAndInstability

end Papers.arxiv_2609_31983
