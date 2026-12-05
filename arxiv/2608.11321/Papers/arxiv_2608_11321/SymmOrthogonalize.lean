module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11321.FrobeniusNorm
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Analysis.InnerProductSpace.Spectral.Eigenframe
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Symmetric Orthogonalization and Finite-Rank Matrix Spectra

Deterministic matrix perturbation and finite-rank spectral lemmas for Avrachenkov, Sibemberg,
and Van Werde, *Spectral graph clustering with inhomogeneous latent geometry*
(`arXiv:2608.11321v1`), Section 5 and Appendix A.2:

* `symmOrthogonalize`: symmetric orthogonalization `Q = U (Uᵀ U)^{-1/2}` whenever
  `‖Uᵀ U - 1‖ ≤ 1 / 2`, with sharp `ℓ²` and Frobenius error bounds in terms of `‖Uᵀ U - 1‖`.
* `finiteRankKernelMat`: exact sorted spectrum and `IsOrderedEigenframe` characterization of
  `Q diag(λ) Qᵀ` for any column-orthonormal matrix `Q` (`Qᵀ Q = 1`).

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_11321

/-! ### 1. Symmetric Orthogonalization `Q = U (Uᵀ U)^{-1/2}` -/

section SymmOrth

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gram matrix `G = Uᵀ U` of column vectors of `U : Matrix (Fin n) ι ℝ`. -/
def gramMatrix (U : Matrix (Fin n) ι ℝ) : Matrix ι ι ℝ := Uᵀ * U

omit [Fintype ι] [DecidableEq ι] in
lemma gramMatrix_def (U : Matrix (Fin n) ι ℝ) : gramMatrix U = Uᵀ * U := by rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma gramMatrix_apply (U : Matrix (Fin n) ι ℝ) (i j : ι) :
    gramMatrix U i j = ∑ x : Fin n, U x i * U x j := by
  simp [gramMatrix, Matrix.mul_apply]

omit [Fintype ι] [DecidableEq ι] in
lemma gramMatrix_isSymm (U : Matrix (Fin n) ι ℝ) : (gramMatrix U).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
lemma gramMatrix_isHermitian (U : Matrix (Fin n) ι ℝ) : (gramMatrix U).IsHermitian :=
  gramMatrix_isSymm U

/-- Symmetric inverse square root `(Uᵀ U)^{-1/2}` computed in the spectral basis of `Uᵀ U`. -/
noncomputable def gramInvSqrt (U : Matrix (Fin n) ι ℝ) : Matrix ι ι ℝ :=
  let hG := gramMatrix_isHermitian U
  let W := (hG.eigenvectorUnitary : Matrix ι ι ℝ)
  W * Matrix.diagonal (fun i ↦ (Real.sqrt (hG.eigenvalues i))⁻¹) * Wᵀ

lemma gramInvSqrt_def (U : Matrix (Fin n) ι ℝ) :
    gramInvSqrt U =
      let hG := gramMatrix_isHermitian U
      let W := (hG.eigenvectorUnitary : Matrix ι ι ℝ)
      W * Matrix.diagonal (fun i ↦ (Real.sqrt (hG.eigenvalues i))⁻¹) * Wᵀ := by rfl

lemma gramInvSqrt_isSymm (U : Matrix (Fin n) ι ℝ) : (gramInvSqrt U).IsSymm := by
  rw [gramInvSqrt_def]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Symmetric orthogonalization `Q = U (Uᵀ U)^{-1/2}`. -/
noncomputable def symmOrthogonalize (U : Matrix (Fin n) ι ℝ) : Matrix (Fin n) ι ℝ :=
  U * gramInvSqrt U

lemma symmOrthogonalize_def (U : Matrix (Fin n) ι ℝ) :
    symmOrthogonalize U = U * gramInvSqrt U := by rfl

lemma abs_eigenvalue_gramMatrix_sub_one_le (U : Matrix (Fin n) ι ℝ) (i : ι) :
    |(gramMatrix_isHermitian U).eigenvalues i - 1| ≤ ‖gramMatrix U - 1‖ := by
  let hG := gramMatrix_isHermitian U
  let v := hG.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hG.eigenvectorBasis.norm_eq_one i
  have hv_eig : (gramMatrix U).toEuclideanLin v = hG.eigenvalues i • v := by
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toLpLin_apply, v] using hG.mulVec_eigenvectorBasis i
  have hv_one : (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
    change Matrix.toLpLin 2 2 (1 : Matrix ι ι ℝ) v = v
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
  have hv_sub : (gramMatrix U - 1).toEuclideanLin v = (hG.eigenvalues i - 1) • v := by
    rw [map_sub, LinearMap.sub_apply, hv_eig, hv_one, sub_smul, one_smul]
  calc |hG.eigenvalues i - 1|
      = ‖(hG.eigenvalues i - 1) • v‖ := by
        rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
    _ = ‖(gramMatrix U - 1).toEuclideanLin v‖ := by rw [hv_sub]
    _ ≤ ‖gramMatrix U - 1‖ * ‖v‖ := by
        rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.le_opNorm
          ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (gramMatrix U - 1)) v
    _ = ‖gramMatrix U - 1‖ := by rw [hv_norm, mul_one]

lemma one_half_le_eigenvalue_gramMatrix {U : Matrix (Fin n) ι ℝ}
    (hG : ‖gramMatrix U - 1‖ ≤ 1 / 2) (i : ι) :
    1 / 2 ≤ (gramMatrix_isHermitian U).eigenvalues i := by
  have h := (abs_le.mp ((abs_eigenvalue_gramMatrix_sub_one_le U i).trans hG)).1
  linarith

private lemma abs_inv_sqrt_sub_one_le {t : ℝ} (ht : 1 / 2 ≤ t) :
    |(Real.sqrt t)⁻¹ - 1| ≤ |t - 1| := by
  have ht_pos : 0 < t := by linarith
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hhalf_lt : (1 / 2 : ℝ) < Real.sqrt t := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hden_ge : 1 ≤ Real.sqrt t * (1 + Real.sqrt t) := by
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    nlinarith
  have hmul_eq : ((Real.sqrt t)⁻¹ - 1) * (Real.sqrt t * (1 + Real.sqrt t)) = 1 - t := by
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    field_simp [hs_pos.ne']
    nlinarith
  have hprod : |(Real.sqrt t)⁻¹ - 1| * |Real.sqrt t * (1 + Real.sqrt t)| = |t - 1| := by
    rw [← abs_mul, hmul_eq, abs_sub_comm]
  have hden_abs : 1 ≤ |Real.sqrt t * (1 + Real.sqrt t)| := by
    rwa [abs_of_nonneg (by positivity)]
  nlinarith [abs_nonneg ((Real.sqrt t)⁻¹ - 1)]

lemma gramInvSqrt_mul_gramMatrix_mul_gramInvSqrt {U : Matrix (Fin n) ι ℝ}
    (hG : ‖gramMatrix U - 1‖ ≤ 1 / 2) :
    gramInvSqrt U * gramMatrix U * gramInvSqrt U = 1 := by
  let hH := gramMatrix_isHermitian U
  let W : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hW_mem : W ∈ Matrix.unitaryGroup ι ℝ := hH.eigenvectorUnitary.2
  have hWTW : Wᵀ * W = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff'.mp hW_mem
  have hWWT : W * Wᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff.mp hW_mem
  have hspec : gramMatrix U = W * Matrix.diagonal hH.eigenvalues * Wᵀ := by
    have hs := hH.spectral_theorem
    simpa [W, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hs
  let Dinv := Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹)
  have hS : gramInvSqrt U = W * Dinv * Wᵀ := gramInvSqrt_def U
  have hdiag : Dinv * Matrix.diagonal hH.eigenvalues * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    have hpos : 0 < hH.eigenvalues i := by
      linarith [one_half_le_eigenvalue_gramMatrix hG i]
    have hs : 0 < Real.sqrt (hH.eigenvalues i) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (hH.eigenvalues i) ^ 2 = hH.eigenvalues i := Real.sq_sqrt hpos.le
    field_simp [hs.ne']
    exact hsq.symm
  have hmid : (W * Dinv * Wᵀ) * gramMatrix U * (W * Dinv * Wᵀ) =
      (W * Dinv * Wᵀ) * (W * Matrix.diagonal hH.eigenvalues * Wᵀ) * (W * Dinv * Wᵀ) := by
    conv_lhs => lhs; rhs; rw [hspec]
  rw [hS, hmid]
  calc (W * Dinv * Wᵀ) * (W * Matrix.diagonal hH.eigenvalues * Wᵀ) * (W * Dinv * Wᵀ)
      = W * Dinv * (Wᵀ * W) * Matrix.diagonal hH.eigenvalues * (Wᵀ * W) * Dinv * Wᵀ := by
          simp only [Matrix.mul_assoc]
    _ = W * (Dinv * Matrix.diagonal hH.eigenvalues * Dinv) * Wᵀ := by
          rw [hWTW, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = W * Wᵀ := by rw [hdiag, Matrix.mul_one]
    _ = 1 := hWWT

lemma transpose_symmOrthogonalize_mul_symmOrthogonalize {U : Matrix (Fin n) ι ℝ}
    (hG : ‖gramMatrix U - 1‖ ≤ 1 / 2) :
    (symmOrthogonalize U)ᵀ * symmOrthogonalize U = 1 := by
  rw [symmOrthogonalize_def, Matrix.transpose_mul, (gramInvSqrt_isSymm U).eq]
  calc gramInvSqrt U * Uᵀ * (U * gramInvSqrt U)
      = gramInvSqrt U * (Uᵀ * U) * gramInvSqrt U := by simp only [Matrix.mul_assoc]
    _ = 1 := gramInvSqrt_mul_gramMatrix_mul_gramInvSqrt hG

lemma l2_opNorm_gramInvSqrt_sub_one_le {U : Matrix (Fin n) ι ℝ}
    (hG : ‖gramMatrix U - 1‖ ≤ 1 / 2) :
    ‖gramInvSqrt U - 1‖ ≤ ‖gramMatrix U - 1‖ := by
  let hH := gramMatrix_isHermitian U
  let W : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hW_mem : W ∈ Matrix.unitaryGroup ι ℝ := hH.eigenvectorUnitary.2
  have hW_norm : ‖W‖ ≤ 1 := by
    by_cases hι : Nonempty ι
    · have hsq : ‖W‖ ^ 2 ≤ 1 := by
        rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self W]
        have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_mem
        rw [hWW]
        exact Matrix.l2_opNorm_one_le
      nlinarith [norm_nonneg W]
    · have : IsEmpty ι := not_nonempty_iff.mp hι
      have h0 : W = 0 := Subsingleton.elim _ _
      simp [h0]
  have hWWT : W * Wᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff.mp hW_mem
  let d : ι → ℝ := fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹ - 1
  have hdiff : gramInvSqrt U - 1 = W * Matrix.diagonal d * Wᵀ := by
    rw [gramInvSqrt_def, show Matrix.diagonal d =
        Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹) - 1 from by
      ext i j; by_cases hij : i = j <;> simp [d, hij]]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWWT]
  rw [hdiff]
  have hdiag_norm : ‖Matrix.diagonal d‖ ≤ ‖gramMatrix U - 1‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact (abs_inv_sqrt_sub_one_le (one_half_le_eigenvalue_gramMatrix hG i)).trans
      (abs_eigenvalue_gramMatrix_sub_one_le U i)
  calc ‖W * Matrix.diagonal d * Wᵀ‖
      ≤ ‖W * Matrix.diagonal d‖ * ‖Wᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖W‖ * ‖Matrix.diagonal d‖) * ‖W‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul W (Matrix.diagonal d)) (norm_nonneg W)
    _ ≤ (1 * ‖gramMatrix U - 1‖) * 1 := by
        refine mul_le_mul (mul_le_mul hW_norm hdiag_norm (norm_nonneg _) zero_le_one)
          hW_norm (norm_nonneg _) (by positivity)
    _ = ‖gramMatrix U - 1‖ := by ring

lemma frobeniusNorm_gramInvSqrt_sub_one_le {U : Matrix (Fin n) ι ℝ}
    (hG : ‖gramMatrix U - 1‖ ≤ 1 / 2) :
    frobeniusNorm (gramInvSqrt U - 1) ≤ Real.sqrt (Fintype.card ι) * ‖gramMatrix U - 1‖ :=
  (frobeniusNorm_le_sqrt_card_mul_l2_opNorm (gramInvSqrt U - 1)).trans
    (mul_le_mul_of_nonneg_left (l2_opNorm_gramInvSqrt_sub_one_le hG) (Real.sqrt_nonneg _))

lemma l2_opNorm_le_sqrt_two_of_gram_sub_one_le {U : Matrix (Fin n) ι ℝ}
    (hG : ‖gramMatrix U - 1‖ ≤ 1 / 2) :
    ‖U‖ ≤ Real.sqrt 2 := by
  have hsq : ‖U‖ ^ 2 ≤ 2 := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self U,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change ‖gramMatrix U‖ ≤ 2
    calc ‖gramMatrix U‖ = ‖(gramMatrix U - 1) + 1‖ := by simp [sub_add_cancel]
      _ ≤ ‖gramMatrix U - 1‖ + ‖(1 : Matrix ι ι ℝ)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 := add_le_add hG Matrix.l2_opNorm_one_le
      _ ≤ 2 := by norm_num
  exact Real.le_sqrt_of_sq_le hsq

lemma l2_opNorm_symmOrthogonalize_le_one {U : Matrix (Fin n) ι ℝ}
    (hG : ‖gramMatrix U - 1‖ ≤ 1 / 2) :
    ‖symmOrthogonalize U‖ ≤ 1 := by
  have hsq : ‖symmOrthogonalize U‖ ^ 2 ≤ 1 := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self (symmOrthogonalize U),
      Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_symmOrthogonalize_mul_symmOrthogonalize hG]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg (symmOrthogonalize U)]

lemma l2_opNorm_symmOrthogonalize_sub_le {U : Matrix (Fin n) ι ℝ}
    (hG : ‖gramMatrix U - 1‖ ≤ 1 / 2) :
    ‖symmOrthogonalize U - U‖ ≤ Real.sqrt 2 * ‖gramMatrix U - 1‖ := by
  have hsub : symmOrthogonalize U - U = U * (gramInvSqrt U - 1) := by
    rw [symmOrthogonalize_def, Matrix.mul_sub, Matrix.mul_one]
  rw [hsub]
  calc ‖U * (gramInvSqrt U - 1)‖
      ≤ ‖U‖ * ‖gramInvSqrt U - 1‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ Real.sqrt 2 * ‖gramMatrix U - 1‖ :=
        mul_le_mul (l2_opNorm_le_sqrt_two_of_gram_sub_one_le hG)
          (l2_opNorm_gramInvSqrt_sub_one_le hG) (norm_nonneg _) (Real.sqrt_nonneg 2)

lemma frobeniusNorm_symmOrthogonalize_sub_le {U : Matrix (Fin n) ι ℝ}
    (hG : ‖gramMatrix U - 1‖ ≤ 1 / 2) :
    frobeniusNorm (symmOrthogonalize U - U) ≤
      Real.sqrt 2 * Real.sqrt (Fintype.card ι) * ‖gramMatrix U - 1‖ := by
  have hsub : symmOrthogonalize U - U = U * (gramInvSqrt U - 1) := by
    rw [symmOrthogonalize_def, Matrix.mul_sub, Matrix.mul_one]
  rw [hsub]
  calc frobeniusNorm (U * (gramInvSqrt U - 1))
      ≤ ‖U‖ * frobeniusNorm (gramInvSqrt U - 1) :=
        frobeniusNorm_mul_le_l2_opNorm_mul_frobeniusNorm _ _
    _ ≤ Real.sqrt 2 * (Real.sqrt (Fintype.card ι) * ‖gramMatrix U - 1‖) :=
        mul_le_mul (l2_opNorm_le_sqrt_two_of_gram_sub_one_le hG)
          (frobeniusNorm_gramInvSqrt_sub_one_le hG) (frobeniusNorm_nonneg _) (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 * Real.sqrt (Fintype.card ι) * ‖gramMatrix U - 1‖ := by ring

lemma l2_opNorm_symmOrthogonalize_sandwich_sub_le {U : Matrix (Fin n) ι ℝ}
    (hG : ‖gramMatrix U - 1‖ ≤ 1 / 2) (lam : ι → ℝ) :
    ‖symmOrthogonalize U * Matrix.diagonal lam * (symmOrthogonalize U)ᵀ -
        U * Matrix.diagonal lam * Uᵀ‖ ≤
      (Real.sqrt 2 + 2) * ‖lam‖ * ‖gramMatrix U - 1‖ := by
  let Q := symmOrthogonalize U
  let D := Matrix.diagonal lam
  have hdecomp : Q * D * Qᵀ - U * D * Uᵀ =
      (Q - U) * D * Qᵀ + U * D * (Q - U)ᵀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]
    abel
  have hD : ‖D‖ = ‖lam‖ := Matrix.l2_opNorm_diagonal lam
  have h1 : ‖(Q - U) * D * Qᵀ‖ ≤ Real.sqrt 2 * ‖lam‖ * ‖gramMatrix U - 1‖ := by
    calc ‖(Q - U) * D * Qᵀ‖
        ≤ ‖(Q - U) * D‖ * ‖Qᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Q - U‖ * ‖D‖) * ‖Q‖ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg Q)
      _ ≤ ((Real.sqrt 2 * ‖gramMatrix U - 1‖) * ‖lam‖) * 1 := by
          rw [← hD]
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (l2_opNorm_symmOrthogonalize_sub_le hG) (norm_nonneg D))
            (l2_opNorm_symmOrthogonalize_le_one hG) (norm_nonneg Q) (by positivity)
      _ = Real.sqrt 2 * ‖lam‖ * ‖gramMatrix U - 1‖ := by ring
  have h2 : ‖U * D * (Q - U)ᵀ‖ ≤ 2 * ‖lam‖ * ‖gramMatrix U - 1‖ := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc ‖U * D * (Q - U)ᵀ‖
        ≤ ‖U * D‖ * ‖(Q - U)ᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖D‖) * ‖Q - U‖ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (Real.sqrt 2 * ‖lam‖) * (Real.sqrt 2 * ‖gramMatrix U - 1‖) := by
          rw [← hD]
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (l2_opNorm_le_sqrt_two_of_gram_sub_one_le hG) (norm_nonneg D))
            (l2_opNorm_symmOrthogonalize_sub_le hG) (norm_nonneg _) (by positivity)
      _ = (Real.sqrt 2 * Real.sqrt 2) * ‖lam‖ * ‖gramMatrix U - 1‖ := by ring
      _ = 2 * ‖lam‖ * ‖gramMatrix U - 1‖ := by rw [hsq]
  rw [hdecomp]
  calc ‖(Q - U) * D * Qᵀ + U * D * (Q - U)ᵀ‖
      ≤ ‖(Q - U) * D * Qᵀ‖ + ‖U * D * (Q - U)ᵀ‖ := norm_add_le _ _
    _ ≤ Real.sqrt 2 * ‖lam‖ * ‖gramMatrix U - 1‖ + 2 * ‖lam‖ * ‖gramMatrix U - 1‖ :=
        add_le_add h1 h2
    _ = (Real.sqrt 2 + 2) * ‖lam‖ * ‖gramMatrix U - 1‖ := by ring

end SymmOrth

/-! ### 2. Finite-Rank Matrix Spectrum and Ordered Eigenframes -/

section FiniteRankSpec

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric finite-rank matrix `Q diag(λ) Qᵀ`. -/
def finiteRankKernelMat (Q : Matrix (Fin n) ι ℝ) (lam : ι → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.diagonal lam * Qᵀ

lemma finiteRankKernelMat_def (Q : Matrix (Fin n) ι ℝ) (lam : ι → ℝ) :
    finiteRankKernelMat Q lam = Q * Matrix.diagonal lam * Qᵀ := by rfl

lemma finiteRankKernelMat_isSymm (Q : Matrix (Fin n) ι ℝ) (lam : ι → ℝ) :
    (finiteRankKernelMat Q lam).IsSymm := by
  rw [finiteRankKernelMat_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma finiteRankKernelMat_isHermitian (Q : Matrix (Fin n) ι ℝ) (lam : ι → ℝ) :
    (finiteRankKernelMat Q lam).IsHermitian :=
  finiteRankKernelMat_isSymm Q lam

/-- `i`-th column of `Q : Matrix (Fin n) ι ℝ` as a vector in `EuclideanSpace ℝ (Fin n)`. -/
def colVec (Q : Matrix (Fin n) ι ℝ) (i : ι) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Q.col i)

omit [Fintype ι] [DecidableEq ι] in
lemma colVec_def (Q : Matrix (Fin n) ι ℝ) (i : ι) :
    colVec Q i = WithLp.toLp 2 (Q.col i) := by rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma colVec_apply (Q : Matrix (Fin n) ι ℝ) (i : ι) (x : Fin n) :
    colVec Q i x = Q x i := by rfl

omit [Fintype ι] [DecidableEq ι] in
lemma matOfCols_colVec (Q : Matrix (Fin n) ι ℝ) : matOfCols (colVec Q) = Q := by
  ext x i; simp

omit [Fintype ι] in
lemma orthonormal_colVec_of_transpose_mul_eq_one {Q : Matrix (Fin n) ι ℝ}
    (hQ : Qᵀ * Q = 1) : Orthonormal ℝ (colVec Q) := by
  rw [orthonormal_iff_transpose_matOfCols_mul_self, matOfCols_colVec]
  exact hQ

private lemma finiteRankKernelMat_apply_colVec {Q : Matrix (Fin n) ι ℝ}
    (hQ : Qᵀ * Q = 1) (lam : ι → ℝ) (i : ι) :
    (finiteRankKernelMat Q lam).toEuclideanLin (colVec Q i) = lam i • colVec Q i := by
  apply PiLp.ext
  intro x
  have hcol : Qᵀ *ᵥ Q.col i = Pi.single i 1 := by
    ext j
    have hji := congrFun (congrFun hQ j) i
    rw [Matrix.mul_apply, Matrix.one_apply] at hji
    rw [Pi.single_apply]
    simpa [Matrix.mulVec, dotProduct, eq_comm] using hji.symm
  have hdiag : Matrix.diagonal lam *ᵥ Pi.single i (1 : ℝ) = Pi.single i (lam i) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  change (finiteRankKernelMat Q lam *ᵥ Q.col i) x = lam i * Q x i
  rw [finiteRankKernelMat_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hcol, hdiag, Matrix.mulVec_single]
  simp [mul_comm]

private lemma finiteRankKernelMat_apply_mem_orthogonal {Q : Matrix (Fin n) ι ℝ}
    (lam : ι → ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (Submodule.span ℝ (Set.range (colVec Q)))ᗮ) :
    (finiteRankKernelMat Q lam).toEuclideanLin y = 0 := by
  apply PiLp.ext
  intro x
  have hQTy : Qᵀ *ᵥ y.ofLp = 0 := by
    ext i
    have h0 : ⟪colVec Q i, y⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ y).mp hy _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [PiLp.inner_apply] at h0
    simp only [RCLike.inner_apply, conj_trivial, colVec_apply] at h0
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h0
  change (finiteRankKernelMat Q lam *ᵥ y.ofLp) x = 0
  rw [finiteRankKernelMat_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hQTy, Matrix.mulVec_zero, Matrix.mulVec_zero]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Canonical equivalence matching `Matrix.IsHermitian.eigenvalues` to
`LinearMap.IsSymmetric.eigenvalues finrank_euclideanSpace_fin` on `Fin n`. -/
noncomputable def finEigEquiv (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
    (finCongr (Fintype.card_fin n))

omit [Fintype ι] [DecidableEq ι] in
lemma eigenvalues_eq_eigenvalues_fin_equiv {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (j : Fin n) :
    hA.eigenvalues j =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
        finrank_euclideanSpace_fin (finEigEquiv n j) := by
  let φ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let k : Fin (Fintype.card (Fin n)) := φ.symm j
  have hk_lhs : hA.eigenvalues j = hA.eigenvalues₀ k := by
    conv_lhs => rw [← φ.apply_symm_apply j]
    exact hA.eigenvalues_apply_equivOfCardEq k
  have hk_rhs : (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      finrank_euclideanSpace_fin (finEigEquiv n j) = hA.eigenvalues₀ k := by
    have hcast := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_cast
      finrank_euclideanSpace finrank_euclideanSpace_fin (Fintype.card_fin n) k
    have heq : finEigEquiv n j = Fin.cast (Fintype.card_fin n) k := rfl
    rw [heq, ← hcast]
    rfl
  exact hk_lhs.trans hk_rhs.symm

omit [Fintype ι] [DecidableEq ι] in
/-- Weyl's perturbation bound on `Fin n` for `LinearMap.IsSymmetric.eigenvalues`. -/
lemma abs_eigenvalues_fin_sub_le_norm {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin n) :
    |(Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin j -
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB).eigenvalues
        finrank_euclideanSpace_fin j| ≤ ‖A - B‖ := by
  have ha := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues_cast
    finrank_euclideanSpace_fin finrank_euclideanSpace (Fintype.card_fin n).symm j
  have hb := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB).eigenvalues_cast
    finrank_euclideanSpace_fin finrank_euclideanSpace (Fintype.card_fin n).symm j
  rw [ha, hb]
  exact hA.abs_eigenvalues₀_sub_le_norm hB _

omit [Fintype ι] [DecidableEq ι] in
/-- Positive scalar multiplication scales `LinearMap.IsSymmetric.eigenvalues` linearly. -/
lemma eigenvalues_fin_smul_of_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 < c) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.smul (IsSelfAdjoint.all c))).eigenvalues
        finrank_euclideanSpace_fin =
      fun j ↦ c * (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
        finrank_euclideanSpace_fin j := by
  let hA_symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let hcA_symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.smul (IsSelfAdjoint.all c))
  let b := hA_symm.eigenvectorBasis finrank_euclideanSpace_fin
  have hanti : Antitone (fun j ↦ c * hA_symm.eigenvalues finrank_euclideanSpace_fin j) :=
    fun i j hij ↦ mul_le_mul_of_nonneg_left (hA_symm.eigenvalues_antitone _ hij) hc.le
  have heig : ∀ j : Fin n, (c • A).toEuclideanLin (b j) =
      (c * hA_symm.eigenvalues finrank_euclideanSpace_fin j) • b j := by
    intro j
    rw [Matrix.toEuclideanLin.map_smul, LinearMap.smul_apply,
      hA_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin j, smul_smul]
    simp [b]
  exact LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hcA_symm finrank_euclideanSpace_fin
    b hanti heig

/-- Complete spectral characterization of `Q diag(λ) Qᵀ` when `Qᵀ Q = 1`: its decreasingly sorted
eigenvalues equal `Sum.elim λ 0` sorted in nonincreasing order. -/
theorem exists_antitone_eigen_equiv_of_orthonormal_cols {Q : Matrix (Fin n) ι ℝ}
    (hQ : Qᵀ * Q = 1) (lam : ι → ℝ) :
    ∃ eTot : Fin n ≃ ι ⊕ Fin (n - Fintype.card ι),
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (finiteRankKernelMat_isHermitian Q lam)).eigenvalues finrank_euclideanSpace_fin =
        Sum.elim lam (fun _ ↦ (0 : ℝ)) ∘ eTot := by
  classical
  have hq : Orthonormal ℝ (colVec Q) := orthonormal_colVec_of_transpose_mul_eq_one hQ
  let U₀ := Submodule.span ℝ (Set.range (colVec Q))
  have hU₀_dim : Module.finrank ℝ U₀ = Fintype.card ι := by
    rw [finrank_span_eq_card hq.linearIndependent]
  have hcard_le : Fintype.card ι ≤ n := by
    calc Fintype.card ι = Module.finrank ℝ U₀ := hU₀_dim.symm
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le U₀
      _ = n := finrank_euclideanSpace_fin
  have hperp_dim : Module.finrank ℝ U₀ᗮ = n - Fintype.card ι := by
    have hadd := Submodule.finrank_add_finrank_orthogonal U₀
    rw [hU₀_dim, finrank_euclideanSpace_fin] at hadd
    omega
  let bPerp : OrthonormalBasis (Fin (n - Fintype.card ι)) ℝ U₀ᗮ :=
    (stdOrthonormalBasis ℝ U₀ᗮ).reindex (finCongr hperp_dim)
  let f : ι ⊕ Fin (n - Fintype.card ι) → EuclideanSpace ℝ (Fin n) :=
    Sum.elim (colVec Q) (fun j ↦ (bPerp j : EuclideanSpace ℝ (Fin n)))
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    rintro (i₁ | j₁) (i₂ | j₂)
    · simpa [f] using orthonormal_iff_ite.mp hq i₁ i₂
    · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' U₀ (bPerp j₂ : EuclideanSpace ℝ (Fin n))).mp (bPerp j₂).2 _
        (Submodule.subset_span ⟨i₁, rfl⟩)
    · simp only [f, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact (Submodule.mem_orthogonal' U₀ (bPerp j₁ : EuclideanSpace ℝ (Fin n))).mp (bPerp j₁).2 _
        (Submodule.subset_span ⟨i₂, rfl⟩)
    · have hb := orthonormal_iff_ite.mp bPerp.orthonormal j₁ j₂
      simpa [f] using hb
  have hcard_sum : Fintype.card (ι ⊕ Fin (n - Fintype.card ι)) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hf_span : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hf_orth.linearIndependent, hcard_sum, finrank_euclideanSpace_fin]
  let b₀ : OrthonormalBasis (ι ⊕ Fin (n - Fintype.card ι)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hf_orth hf_span
  let e₀ : Fin n ≃ ι ⊕ Fin (n - Fintype.card ι) := (Fintype.equivFinOfCardEq hcard_sum).symm
  let μ₀ : ι ⊕ Fin (n - Fintype.card ι) → ℝ := Sum.elim lam (fun _ ↦ 0)
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun k ↦ -μ₀ (e₀ k))
  let eTot : Fin n ≃ ι ⊕ Fin (n - Fintype.card ι) := σ.trans e₀
  let w : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b₀.reindex eTot.symm
  have hanti : Antitone (μ₀ ∘ eTot) := by
    intro a b hab
    have hmon := Tuple.monotone_sort (fun k ↦ -μ₀ (e₀ k)) hab
    change -μ₀ (e₀ (σ a)) ≤ -μ₀ (e₀ (σ b)) at hmon
    exact neg_le_neg_iff.mp hmon
  have heig : ∀ k : Fin n,
      (finiteRankKernelMat Q lam).toEuclideanLin (w k) = (μ₀ (eTot k)) • w k := by
    intro k
    have hwk : w k = f (eTot k) := by
      simp [w, b₀]
    rw [hwk]
    cases hk : eTot k with
    | inl i =>
      simp only [f, μ₀, Sum.elim_inl]
      exact finiteRankKernelMat_apply_colVec hQ lam i
    | inr j =>
      simp only [f, μ₀, Sum.elim_inr, zero_smul]
      exact finiteRankKernelMat_apply_mem_orthogonal lam (bPerp j).2
  have hK_symm :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (finiteRankKernelMat_isHermitian Q lam)
  exact ⟨eTot, LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hK_symm finrank_euclideanSpace_fin
    w hanti heig⟩

/-- For any set `B` with `0 ∉ B` and any `Q` with `Qᵀ Q = 1`, the number of sorted eigenvalues
of `Q diag(λ) Qᵀ` in `B` equals `#{i : ι | λ_i ∈ B}`. -/
theorem card_eigenvalues_fin_mem_of_orthonormal_cols {Q : Matrix (Fin n) ι ℝ}
    (hQ : Qᵀ * Q = 1) (lam : ι → ℝ) {B : Set ℝ} (h0B : (0 : ℝ) ∉ B)
    [DecidablePred (· ∈ B)] :
    (Finset.univ.filter fun k : Fin n ↦
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (finiteRankKernelMat_isHermitian Q lam)).eigenvalues
          finrank_euclideanSpace_fin k ∈ B).card =
      (Finset.univ.filter fun i : ι ↦ lam i ∈ B).card := by
  obtain ⟨eTot, heTot⟩ := exists_antitone_eigen_equiv_of_orthonormal_cols hQ lam
  symm
  refine Finset.card_bij (fun (i : ι) _ ↦ eTot.symm (Sum.inl i)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [heTot]
    simpa using hi
  · intro i₁ _ i₂ _ h
    exact Sum.inl.inj (eTot.symm.injective h)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [heTot, Function.comp_apply] at hk
    cases h : eTot k with
    | inl i =>
      refine ⟨i, ?_, by simp [← h]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [h] using hk
    | inr j =>
      rw [h, Sum.elim_inr] at hk
      exact (h0B hk).elim

/-- Matrix-indexed version of `card_eigenvalues_fin_mem_of_orthonormal_cols`. -/
theorem card_eigenvalues_mem_of_orthonormal_cols {Q : Matrix (Fin n) ι ℝ}
    (hQ : Qᵀ * Q = 1) (lam : ι → ℝ) {B : Set ℝ} (h0B : (0 : ℝ) ∉ B)
    [DecidablePred (· ∈ B)] :
    (Finset.univ.filter fun k : Fin n ↦
        (finiteRankKernelMat_isHermitian Q lam).eigenvalues k ∈ B).card =
      (Finset.univ.filter fun i : ι ↦ lam i ∈ B).card := by
  rw [← card_eigenvalues_fin_mem_of_orthonormal_cols hQ lam h0B]
  refine Finset.card_bij (fun k _ ↦ finEigEquiv n k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rwa [← eigenvalues_eq_eigenvalues_fin_equiv]
  · intro k₁ _ k₂ _ h
    exact (finEigEquiv n).injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨(finEigEquiv n).symm j, ?_, (finEigEquiv n).apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eigenvalues_eq_eigenvalues_fin_equiv,
      Equiv.apply_symm_apply]
    exact hj

/-- For any set `B` with `0 ∉ B` and any `Q` with `Qᵀ Q = 1`, the columns of `Q` indexed by
`{i | λ_i ∈ B}` form an `IsOrderedEigenframe` of `Q diag(λ) Qᵀ` selecting `{k | λ_k(K) ∈ B}`. -/
theorem exists_isOrderedEigenframe_of_orthonormal_cols {Q : Matrix (Fin n) ι ℝ}
    (hQ : Qᵀ * Q = 1) (lam : ι → ℝ) {B : Set ℝ} (h0B : (0 : ℝ) ∉ B)
    {m : ℕ} (idx : Fin m ≃ {i : ι // lam i ∈ B}) :
    ∃ e : Fin m ↪ Fin n,
      Set.range e =
        {k : Fin n | (Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (finiteRankKernelMat_isHermitian Q lam)).eigenvalues
          finrank_euclideanSpace_fin k ∈ B} ∧
      LinearMap.IsSymmetric.IsOrderedEigenframe
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (finiteRankKernelMat_isHermitian Q lam))
        finrank_euclideanSpace_fin e (fun j : Fin m ↦ colVec Q (idx j).1) := by
  obtain ⟨eTot, heTot⟩ := exists_antitone_eigen_equiv_of_orthonormal_cols hQ lam
  let e : Fin m ↪ Fin n :=
    ⟨fun j ↦ eTot.symm (Sum.inl (idx j).1), fun j₁ j₂ h ↦
      idx.injective (Subtype.ext (Sum.inl.inj (eTot.symm.injective h)))⟩
  have hej (j : Fin m) : e j = eTot.symm (Sum.inl (idx j).1) := rfl
  refine ⟨e, ?_, ?_⟩
  · ext k
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, rfl⟩
      rw [heTot, Function.comp_apply, hej, Equiv.apply_symm_apply, Sum.elim_inl]
      exact (idx j).2
    · intro hk
      rw [heTot, Function.comp_apply] at hk
      cases h : eTot k with
      | inl i =>
        have hiB : lam i ∈ B := by simpa [h] using hk
        refine ⟨idx.symm ⟨i, hiB⟩, ?_⟩
        change eTot.symm (Sum.inl (idx (idx.symm ⟨i, hiB⟩)).1) = k
        simp [← h]
      | inr r =>
        rw [h, Sum.elim_inr] at hk
        exact (h0B hk).elim
  · rw [LinearMap.IsSymmetric.isOrderedEigenframe_iff]
    refine ⟨(orthonormal_colVec_of_transpose_mul_eq_one hQ).comp _
      (fun j₁ j₂ h ↦ idx.injective (Subtype.ext h)), fun j ↦ ?_⟩
    have heig := finiteRankKernelMat_apply_colVec hQ lam (idx j).1
    have hval : (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (finiteRankKernelMat_isHermitian Q lam)).eigenvalues finrank_euclideanSpace_fin (e j) =
        lam (idx j).1 := by
      rw [heTot, Function.comp_apply, hej, Equiv.apply_symm_apply, Sum.elim_inl]
    rwa [hval]

end FiniteRankSpec

end Papers.arxiv_2608_11321
