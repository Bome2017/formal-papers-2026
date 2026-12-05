module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang,
   "Visibility-Region Coupling in XL-MIMO AGV Fleets: Triple-Role Modeling and Masked
   Beamforming", arXiv:2607.11781 (v1), https://arxiv.org/abs/2607.11781. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11781.Beamforming
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Masked WMMSE Beamformer Update and Active-Sub-Block Optimality

This module formalizes **Equation (12)** (`\label{eq:wmmse-v}`) of **Section III-B** and the
active-sub-block covariance structure of **Section III-D** of Changhao He and Xiaojuan Zhang,
*"Visibility-Region Coupling in XL-MIMO AGV Fleets: Triple-Role Modeling and Masked Beamforming"*
(`arXiv:2607.11781v1`).

## Main declarations

- `wmmseCovarianceOp`, `wmmseCovarianceMatrix`: augmented WMMSE covariance operator and matrix
  `G = ∑_j ω_j |u_j|^2 h_j h_j^H + μ I` appearing in Equation (12).
- `posDef_wmmseCovarianceMatrix`, `isUnit_wmmseCovarianceMatrix`: for `ω_j ≥ 0` and `μ > 0`, `G`
  is Hermitian positive definite and invertible.
- `unmaskedWMMSEUpdate`, `maskedWMMSEUpdate`: exact matrix-inverted WMMSE beamformer update
  `w_k = D_k (∑_j ω_j |u_j|^2 h_j h_j^H + μ I)^{-1} ω_k u_k h_k` (Equation (12)), with exact VR
  support enforcement `maskVec_maskedWMMSEUpdate` and linear-system satisfaction
  `wmmseCovarianceOp_unmaskedWMMSEUpdate`.
- `activeCovarianceMatrix`, `posDef_activeCovarianceMatrix`, `activeMaskedWMMSEUpdate`: the
  `|ℐ_k| × |ℐ_k|` active covariance sub-block (Section III-D) and its projected masked WMMSE
  solution.
- `wmmseLagrangian`, `wmmseLagrangian_sub_activeMaskedWMMSEUpdate`,
  `activeMaskedWMMSEUpdate_minimizes_wmmseLagrangian`: completing-the-square global optimality and
  uniqueness of `activeMaskedWMMSEUpdate` for the VR-constrained WMMSE beamformer subproblem.
-/

public section

namespace Papers.arxiv_2607_11781

open scoped Real InnerProductSpace ComplexConjugate Matrix ComplexOrder
open Finset

/-! ## Augmented WMMSE Covariance Operator and Matrix (Equation (12)) -/

/-- Augmented WMMSE covariance operator
`G(v) = (∑_j ω_j |u_j|^2 h_j h_j^H + μ I) v` appearing inside the inverse in
**Equation (12)** (`\label{eq:wmmse-v}`). -/
noncomputable def wmmseCovarianceOp {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (v : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    EuclideanSpace ℂ (Fin S × Fin M_s) :=
  (∑ j : Fin K, (((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) * ⟪h j, v⟫_ℂ) • h j) + ((μ : ℝ) : ℂ) • v

theorem wmmseCovarianceOp_def {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (v : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    wmmseCovarianceOp ω u h μ v =
      (∑ j : Fin K, (((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) * ⟪h j, v⟫_ℂ) • h j) +
        ((μ : ℝ) : ℂ) • v :=
  by rfl

/-- Explicit matrix representation `G = ∑_j ω_j |u_j|^2 h_j h_j^H + μ I` of the augmented WMMSE
covariance operator in **Equation (12)** (`\label{eq:wmmse-v}`). -/
noncomputable def wmmseCovarianceMatrix {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (μ : ℝ) :
    Matrix (Fin S × Fin M_s) (Fin S × Fin M_s) ℂ :=
  (∑ j : Fin K, (((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) •
    Matrix.vecMulVec (h j).ofLp (star (h j).ofLp))) +
    ((μ : ℝ) : ℂ) • (1 : Matrix (Fin S × Fin M_s) (Fin S × Fin M_s) ℂ)

theorem wmmseCovarianceMatrix_def {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (μ : ℝ) :
    wmmseCovarianceMatrix ω u h μ =
      (∑ j : Fin K, (((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (h j).ofLp (star (h j).ofLp))) +
        ((μ : ℝ) : ℂ) • (1 : Matrix (Fin S × Fin M_s) (Fin S × Fin M_s) ℂ) :=
  by rfl

private theorem star_dotProduct_eq_inner {S M_s : ℕ}
    (x y : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    star x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℂ := by
  simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
  apply Finset.sum_congr rfl
  intro sm _
  exact mul_comm _ _

/-- Action of `wmmseCovarianceMatrix` on a vector agrees with `wmmseCovarianceOp`. -/
theorem wmmseCovarianceMatrix_mulVec {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (v : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    WithLp.toLp 2 (wmmseCovarianceMatrix ω u h μ *ᵥ v.ofLp) =
      wmmseCovarianceOp ω u h μ v := by
  apply WithLp.ofLp_injective
  ext a
  rw [wmmseCovarianceMatrix_def, wmmseCovarianceOp_def]
  simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add,
    WithLp.ofLp_sum, WithLp.ofLp_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.vecMulVec_mulVec, Pi.smul_apply, star_dotProduct_eq_inner]
  change ((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) * ((h j).ofLp a * ⟪h j, v⟫_ℂ) =
    ((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) * ⟪h j, v⟫_ℂ * (h j).ofLp a
  ring

/-- The augmented WMMSE covariance matrix `∑_j ω_j |u_j|^2 h_j h_j^H + μ I` is Hermitian. -/
theorem isHermitian_wmmseCovarianceMatrix {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (μ : ℝ) :
    (wmmseCovarianceMatrix ω u h μ).IsHermitian := by
  rw [Matrix.IsHermitian, wmmseCovarianceMatrix_def]
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, Pi.star_apply,
    star_add, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]

/-- Exact quadratic-form formula for the augmented WMMSE covariance matrix. -/
theorem star_dotProduct_wmmseCovarianceMatrix_mulVec {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (x : Fin S × Fin M_s → ℂ) :
    star x ⬝ᵥ (wmmseCovarianceMatrix ω u h μ *ᵥ x) =
      (((∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, WithLp.toLp 2 x⟫_ℂ‖ ^ 2) +
        μ * ‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
  set v : EuclideanSpace ℂ (Fin S × Fin M_s) := WithLp.toLp 2 x
  have hmv : wmmseCovarianceMatrix ω u h μ *ᵥ x = (wmmseCovarianceOp ω u h μ v).ofLp := by
    have h1 := congrArg WithLp.ofLp (wmmseCovarianceMatrix_mulVec ω u h μ v)
    simpa [v] using h1
  rw [hmv]
  change star v.ofLp ⬝ᵥ (wmmseCovarianceOp ω u h μ v).ofLp = _
  rw [star_dotProduct_eq_inner, wmmseCovarianceOp_def, inner_add_right, inner_sum,
    inner_smul_right, inner_self_eq_norm_sq_to_K]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right, ← inner_conj_symm v (h j)]
  have hmul : (((ω j : ℂ) * (‖u j‖ : ℂ) ^ 2) * ⟪h j, v⟫_ℂ) * (starRingEnd ℂ) ⟪h j, v⟫_ℂ =
      ((ω j : ℂ) * (‖u j‖ : ℂ) ^ 2) * (⟪h j, v⟫_ℂ * (starRingEnd ℂ) ⟪h j, v⟫_ℂ) := by
    ring
  rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- For nonnegative weights `ω_j ≥ 0` and strictly positive power multiplier `μ > 0`, the
augmented WMMSE covariance matrix `∑_j ω_j |u_j|^2 h_j h_j^H + μ I` is Hermitian positive
definite. -/
theorem posDef_wmmseCovarianceMatrix {K S M_s : ℕ}
    {ω : Fin K → ℝ} (hω : ∀ j, 0 ≤ ω j) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {μ : ℝ} (hμ : 0 < μ) :
    (wmmseCovarianceMatrix ω u h μ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_wmmseCovarianceMatrix ω u h μ, ?_⟩
  intro x hx
  rw [star_dotProduct_wmmseCovarianceMatrix_mulVec]
  have hvne : WithLp.toLp 2 x ≠ 0 := by
    intro h0
    exact hx (congrArg WithLp.ofLp h0)
  have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvne)
  have hsum_nn : 0 ≤ ∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, WithLp.toLp 2 x⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hω j) (sq_nonneg _)) (sq_nonneg _)
  have hreal_pos : 0 < (∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, WithLp.toLp 2 x⟫_ℂ‖ ^ 2) +
      μ * ‖WithLp.toLp 2 x‖ ^ 2 := by
    linarith [mul_pos hμ hnorm_pos]
  exact Complex.zero_lt_real.mpr hreal_pos

/-- Consequently, `wmmseCovarianceMatrix ω u h μ` is invertible whenever `ω_j ≥ 0` and `μ > 0`. -/
theorem isUnit_wmmseCovarianceMatrix {K S M_s : ℕ}
    {ω : Fin K → ℝ} (hω : ∀ j, 0 ≤ ω j) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (wmmseCovarianceMatrix ω u h μ) :=
  (posDef_wmmseCovarianceMatrix hω u h hμ).isUnit

/-! ## Exact Matrix-Inverted Masked WMMSE Update (Equation (12)) -/

/-- Unmasked WMMSE beamformer `(∑_j ω_j |u_j|^2 h_j h_j^H + μ I)^{-1} ω_k u_k h_k` prior to
applying the diagonal projection mask `D_k` in **Equation (12)** (`\label{eq:wmmse-v}`). -/
noncomputable def unmaskedWMMSEUpdate {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (k : Fin K) :
    EuclideanSpace ℂ (Fin S × Fin M_s) :=
  WithLp.toLp 2
    ((wmmseCovarianceMatrix ω u h μ)⁻¹ *ᵥ ((((ω k : ℝ) : ℂ) * u k) • h k).ofLp)

theorem unmaskedWMMSEUpdate_def {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (k : Fin K) :
    unmaskedWMMSEUpdate ω u h μ k =
      WithLp.toLp 2
        ((wmmseCovarianceMatrix ω u h μ)⁻¹ *ᵥ ((((ω k : ℝ) : ℂ) * u k) • h k).ofLp) :=
  by rfl

/-- **Equation (12)** (`\label{eq:wmmse-v}`): Masked WMMSE beamformer update
`w_k = D_k (∑_j ω_j |u_j|^2 h_j h_j^H + μ I)^{-1} ω_k u_k h_k`. -/
noncomputable def maskedWMMSEUpdate {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (k : Fin K) :
    EuclideanSpace ℂ (Fin S × Fin M_s) :=
  maskVec A δ k (unmaskedWMMSEUpdate ω u h μ k)

theorem maskedWMMSEUpdate_def {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (k : Fin K) :
    maskedWMMSEUpdate A δ ω u h μ k = maskVec A δ k (unmaskedWMMSEUpdate ω u h μ k) :=
  by rfl

/-- The masked WMMSE update (Equation (12)) enforces the VR support constraint `D_k w_k = w_k`
identically ("where the masking operation exactly enforces VR support constraints"). -/
@[simp]
theorem maskVec_maskedWMMSEUpdate {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (k : Fin K) :
    maskVec A δ k (maskedWMMSEUpdate A δ ω u h μ k) =
      maskedWMMSEUpdate A δ ω u h μ k :=
  maskVec_idem A δ k _

theorem isMaskedBeamformer_maskedWMMSEUpdate {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (μ : ℝ) :
    IsMaskedBeamformer A δ (maskedWMMSEUpdate A δ ω u h μ) :=
  (isMaskedBeamformer_iff _ _ _).mpr fun k => maskVec_maskedWMMSEUpdate A δ ω u h μ k

/-- For `ω_j ≥ 0` and `μ > 0`, the unmasked WMMSE update satisfies the exact linear system
`(∑_j ω_j |u_j|^2 h_j h_j^H + μ I) v_k = ω_k u_k h_k`. -/
theorem wmmseCovarianceOp_unmaskedWMMSEUpdate {K S M_s : ℕ}
    {ω : Fin K → ℝ} (hω : ∀ j, 0 ≤ ω j) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {μ : ℝ} (hμ : 0 < μ) (k : Fin K) :
    wmmseCovarianceOp ω u h μ (unmaskedWMMSEUpdate ω u h μ k) =
      (((ω k : ℝ) : ℂ) * u k) • h k := by
  have hunit : IsUnit (wmmseCovarianceMatrix ω u h μ) :=
    isUnit_wmmseCovarianceMatrix hω u h hμ
  have hdet : IsUnit (wmmseCovarianceMatrix ω u h μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [← wmmseCovarianceMatrix_mulVec, unmaskedWMMSEUpdate_def]
  change WithLp.toLp 2
      (wmmseCovarianceMatrix ω u h μ *ᵥ
        ((wmmseCovarianceMatrix ω u h μ)⁻¹ *ᵥ ((((ω k : ℝ) : ℂ) * u k) • h k).ofLp)) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-! ## Active Covariance Sub-Block and VR-Constrained WMMSE KKT Optimality -/

/-- Principal `|ℐ_k| × |ℐ_k|` active covariance sub-block `G_{ℐ_k, ℐ_k}` restricted to user `k`'s
active antenna support `ℐ_k = ⋃_{s ∈ 𝒜_k} ℳ_s` (Section III-B, line 280 and Section III-D,
line 362). -/
noncomputable def activeCovarianceMatrix {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (k : Fin K) :
    Matrix {sm : Fin S × Fin M_s // sm ∈ activeAntennaSupport A δ k}
      {sm : Fin S × Fin M_s // sm ∈ activeAntennaSupport A δ k} ℂ :=
  (wmmseCovarianceMatrix ω u h μ).submatrix Subtype.val Subtype.val

theorem activeCovarianceMatrix_def {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (k : Fin K) :
    activeCovarianceMatrix A δ ω u h μ k =
      (wmmseCovarianceMatrix ω u h μ).submatrix Subtype.val Subtype.val :=
  by rfl

/-- The active covariance sub-block `G_{ℐ_k, ℐ_k}` is Hermitian positive definite (and hence
invertible) whenever `ω_j ≥ 0` and `μ > 0`. -/
theorem posDef_activeCovarianceMatrix {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    {ω : Fin K → ℝ} (hω : ∀ j, 0 ≤ ω j) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {μ : ℝ} (hμ : 0 < μ) (k : Fin K) :
    (activeCovarianceMatrix A δ ω u h μ k).PosDef := by
  rw [activeCovarianceMatrix_def]
  exact (posDef_wmmseCovarianceMatrix hω u h hμ).submatrix Subtype.val_injective

/-- Projected `|ℐ_k|`-dimensional active-sub-block WMMSE beamformer update: solves
`G_{ℐ_k, ℐ_k} w_{k, ℐ_k} = ω_k u_k h_{k, ℐ_k}` on the active antenna support `ℐ_k` and sets all
inactive antennas outside `ℐ_k` to zero (Section III-B, line 280 and Section III-D, line 362). -/
noncomputable def activeMaskedWMMSEUpdate {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (k : Fin K) :
    EuclideanSpace ℂ (Fin S × Fin M_s) :=
  let rhs : {sm : Fin S × Fin M_s // sm ∈ activeAntennaSupport A δ k} → ℂ :=
    fun sm => (((ω k : ℝ) : ℂ) * u k) * h k sm.1
  let sol := (activeCovarianceMatrix A δ ω u h μ k)⁻¹ *ᵥ rhs
  WithLp.toLp 2 fun sm : Fin S × Fin M_s =>
    if hmem : sm ∈ activeAntennaSupport A δ k then sol ⟨sm, hmem⟩ else 0

@[simp]
theorem maskVec_activeMaskedWMMSEUpdate {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (k : Fin K) :
    maskVec A δ k (activeMaskedWMMSEUpdate A δ ω u h μ k) =
      activeMaskedWMMSEUpdate A δ ω u h μ k := by
  rw [maskVec_eq_self_iff]
  intro sm hsm
  change (if hmem : sm ∈ activeAntennaSupport A δ k then _ else 0) = 0
  simp [hsm]

theorem isMaskedBeamformer_activeMaskedWMMSEUpdate {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (μ : ℝ) :
    IsMaskedBeamformer A δ (activeMaskedWMMSEUpdate A δ ω u h μ) :=
  (isMaskedBeamformer_iff _ _ _).mpr fun k => maskVec_activeMaskedWMMSEUpdate A δ ω u h μ k

/-- The active-sub-block WMMSE update satisfies the exact projected KKT stationarity equation
`D_k (∑_j ω_j |u_j|^2 h_j h_j^H + μ I) w_k^* = ω_k u_k D_k h_k` whenever `ω_j ≥ 0` and
`μ > 0`. -/
theorem maskVec_wmmseCovarianceOp_activeMaskedWMMSEUpdate {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    {ω : Fin K → ℝ} (hω : ∀ j, 0 ≤ ω j) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {μ : ℝ} (hμ : 0 < μ) (k : Fin K) :
    maskVec A δ k (wmmseCovarianceOp ω u h μ (activeMaskedWMMSEUpdate A δ ω u h μ k)) =
      (((ω k : ℝ) : ℂ) * u k) • maskVec A δ k (h k) := by
  set rhs : {sm : Fin S × Fin M_s // sm ∈ activeAntennaSupport A δ k} → ℂ :=
    fun sm => (((ω k : ℝ) : ℂ) * u k) * h k sm.1
  set M_k := activeCovarianceMatrix A δ ω u h μ k
  have hunit : IsUnit M_k := (posDef_activeCovarianceMatrix A δ hω u h hμ k).isUnit
  have hdet : IsUnit M_k.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsol : M_k *ᵥ (M_k⁻¹ *ᵥ rhs) = rhs := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  apply WithLp.ofLp_injective
  ext sm
  rw [← wmmseCovarianceMatrix_mulVec]
  simp only [PiLp.smul_apply, smul_eq_mul, maskVec_apply]
  by_cases hmem : sm ∈ activeAntennaSupport A δ k
  · have hmem' : sm.1 ∈ effectiveActiveSet A δ k := (mem_activeAntennaSupport A δ k sm).mp hmem
    simp only [hmem', ↓reduceIte]
    have hmul_eq : (wmmseCovarianceMatrix ω u h μ *ᵥ
        (activeMaskedWMMSEUpdate A δ ω u h μ k).ofLp) sm =
        (M_k *ᵥ (M_k⁻¹ *ᵥ rhs)) ⟨sm, hmem⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      have hsupp : ∀ b : Fin S × Fin M_s, b ∉ activeAntennaSupport A δ k →
          wmmseCovarianceMatrix ω u h μ sm b *
            (activeMaskedWMMSEUpdate A δ ω u h μ k).ofLp b = 0 := by
        intro b hb
        have hzb : (activeMaskedWMMSEUpdate A δ ω u h μ k).ofLp b = 0 := by
          change (if hmb : b ∈ activeAntennaSupport A δ k then _ else 0) = 0
          simp [hb]
        rw [hzb, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ (activeAntennaSupport A δ k))
        (fun b _ hb => hsupp b hb)]
      rw [← Finset.sum_coe_sort (activeAntennaSupport A δ k)
        (fun b => wmmseCovarianceMatrix ω u h μ sm b *
          (activeMaskedWMMSEUpdate A δ ω u h μ k).ofLp b)]
      apply Finset.sum_congr rfl
      intro b _
      change wmmseCovarianceMatrix ω u h μ sm b.1 *
          (if hb' : b.1 ∈ activeAntennaSupport A δ k then (M_k⁻¹ *ᵥ rhs) ⟨b.1, hb'⟩ else 0) =
        M_k ⟨sm, hmem⟩ b * (M_k⁻¹ *ᵥ rhs) b
      simp [b.2, M_k, activeCovarianceMatrix_def]
    rw [hmul_eq, hsol]
  · have hmem' : sm.1 ∉ effectiveActiveSet A δ k := by
      rwa [← mem_activeAntennaSupport]
    simp [hmem']

/-- Augmented weighted MSE Lagrangian
`L(W) = ∑_j ω_j MSE_j(u_j, W) + μ ∑_k ‖w_k‖^2` minimized in the beamformer step of masked
WMMSE (Section III-B). -/
noncomputable def wmmseLagrangian {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq μ : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) : ℝ :=
  (∑ j : Fin K, ω j * receiverMSE h w σ_sq j (u j)) + μ * totalTransmitPower w

theorem wmmseLagrangian_def {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq μ : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) :
    wmmseLagrangian ω u h σ_sq μ w =
      (∑ j : Fin K, ω j * receiverMSE h w σ_sq j (u j)) + μ * totalTransmitPower w :=
  by rfl

private theorem norm_sq_one_sub_conj_mul (u c : ℂ) :
    ‖(1 : ℂ) - starRingEnd ℂ u * c‖ ^ 2 =
      1 - 2 * (starRingEnd ℂ u * c).re + ‖u‖ ^ 2 * ‖c‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hnorm ((1 : ℂ) - starRingEnd ℂ u * c), hnorm u, hnorm c]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem wmmseLagrangian_eq_separable {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq μ : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) :
    wmmseLagrangian ω u h σ_sq μ w =
      (∑ j : Fin K, ω j * (1 + ‖u j‖ ^ 2 * σ_sq)) +
      ∑ k : Fin K,
        ((∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, w k⟫_ℂ‖ ^ 2) + μ * ‖w k‖ ^ 2 -
          2 * (⟪(((ω k : ℝ) : ℂ) * u k) • h k, w k⟫_ℂ).re) := by
  rw [wmmseLagrangian_def, totalTransmitPower_def, Finset.mul_sum]
  have hmse : ∀ j : Fin K, ω j * receiverMSE h w σ_sq j (u j) =
      ω j * (1 + ‖u j‖ ^ 2 * σ_sq) +
        (∑ k : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, w k⟫_ℂ‖ ^ 2) -
        2 * (⟪(((ω j : ℝ) : ℂ) * u j) • h j, w j⟫_ℂ).re := by
    intro j
    rw [receiverMSE_def, norm_sq_one_sub_conj_mul, multiUserInterferencePower_def,
      inner_smul_left, map_mul, Complex.conj_ofReal, mul_assoc]
    have hre : ((ω j : ℂ) * (starRingEnd ℂ (u j) * ⟪h j, w j⟫_ℂ)).re =
        ω j * (starRingEnd ℂ (u j) * ⟪h j, w j⟫_ℂ).re := by
      simp
    rw [hre]
    have hsum_all : (∑ k : Fin K, ‖⟪h j, w k⟫_ℂ‖ ^ 2) =
        ‖⟪h j, w j⟫_ℂ‖ ^ 2 + ∑ k ∈ univ.erase j, ‖⟪h j, w k⟫_ℂ‖ ^ 2 :=
      (Finset.add_sum_erase univ (fun k => ‖⟪h j, w k⟫_ℂ‖ ^ 2) (mem_univ j)).symm
    have hmul_sum : (∑ k : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, w k⟫_ℂ‖ ^ 2) =
        ω j * ‖u j‖ ^ 2 * (∑ k : Fin K, ‖⟪h j, w k⟫_ℂ‖ ^ 2) := by
      rw [Finset.mul_sum]
    rw [hmul_sum, hsum_all]
    ring
  calc
    (∑ j : Fin K, ω j * receiverMSE h w σ_sq j (u j)) + ∑ k : Fin K, μ * ‖w k‖ ^ 2
      = (∑ j : Fin K, (ω j * (1 + ‖u j‖ ^ 2 * σ_sq) +
          (∑ k : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, w k⟫_ℂ‖ ^ 2) -
          2 * (⟪(((ω j : ℝ) : ℂ) * u j) • h j, w j⟫_ℂ).re)) +
        ∑ k : Fin K, μ * ‖w k‖ ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun j _ => hmse j
    _ = (∑ j : Fin K, ω j * (1 + ‖u j‖ ^ 2 * σ_sq)) +
        (∑ j : Fin K, ∑ k : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, w k⟫_ℂ‖ ^ 2) -
        (∑ j : Fin K, 2 * (⟪(((ω j : ℝ) : ℂ) * u j) • h j, w j⟫_ℂ).re) +
        ∑ k : Fin K, μ * ‖w k‖ ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = (∑ j : Fin K, ω j * (1 + ‖u j‖ ^ 2 * σ_sq)) +
        (∑ k : Fin K, ∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, w k⟫_ℂ‖ ^ 2) +
        (∑ k : Fin K, μ * ‖w k‖ ^ 2) -
        (∑ k : Fin K, 2 * (⟪(((ω k : ℝ) : ℂ) * u k) • h k, w k⟫_ℂ).re) := by
          rw [Finset.sum_comm]
          ring
    _ = (∑ j : Fin K, ω j * (1 + ‖u j‖ ^ 2 * σ_sq)) +
        ∑ k : Fin K,
          ((∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, w k⟫_ℂ‖ ^ 2) + μ * ‖w k‖ ^ 2 -
            2 * (⟪(((ω k : ℝ) : ℂ) * u k) • h k, w k⟫_ℂ).re) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          ring

private theorem quad_diff_identity {K S M_s : ℕ}
    (ω : Fin K → ℝ) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (μ : ℝ) (v v₀ : EuclideanSpace ℂ (Fin S × Fin M_s)) :
    ((∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, v⟫_ℂ‖ ^ 2) + μ * ‖v‖ ^ 2) -
    ((∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, v₀⟫_ℂ‖ ^ 2) + μ * ‖v₀‖ ^ 2) =
      ((∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, v - v₀⟫_ℂ‖ ^ 2) + μ * ‖v - v₀‖ ^ 2) +
        2 * (⟪wmmseCovarianceOp ω u h μ v₀, v - v₀⟫_ℂ).re := by
  have hsplit_inner : ∀ j : Fin K,
      ‖⟪h j, v⟫_ℂ‖ ^ 2 - ‖⟪h j, v₀⟫_ℂ‖ ^ 2 =
        ‖⟪h j, v - v₀⟫_ℂ‖ ^ 2 + 2 * (starRingEnd ℂ ⟪h j, v₀⟫_ℂ * ⟪h j, v - v₀⟫_ℂ).re := by
    intro j
    have hv : ⟪h j, v⟫_ℂ = ⟪h j, v₀⟫_ℂ + ⟪h j, v - v₀⟫_ℂ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hv]
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hnorm (⟪h j, v₀⟫_ℂ + ⟪h j, v - v₀⟫_ℂ), hnorm ⟪h j, v₀⟫_ℂ, hnorm ⟪h j, v - v₀⟫_ℂ]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hsplit_norm :
      ‖v‖ ^ 2 - ‖v₀‖ ^ 2 = ‖v - v₀‖ ^ 2 + 2 * (⟪v₀, v - v₀⟫_ℂ).re := by
    have hv : v = v₀ + (v - v₀) := (add_sub_cancel v₀ v).symm
    have hsq := norm_add_sq (𝕜 := ℂ) v₀ (v - v₀)
    rw [← hv] at hsq
    simp only [RCLike.re_to_complex] at hsq
    linarith
  have hop_re : (⟪wmmseCovarianceOp ω u h μ v₀, v - v₀⟫_ℂ).re =
      (∑ j : Fin K, ω j * ‖u j‖ ^ 2 * (starRingEnd ℂ ⟪h j, v₀⟫_ℂ * ⟪h j, v - v₀⟫_ℂ).re) +
        μ * (⟪v₀, v - v₀⟫_ℂ).re := by
    rw [wmmseCovarianceOp_def, inner_add_left, sum_inner, inner_smul_left,
      Complex.add_re, Complex.re_sum, Complex.conj_ofReal]
    have hμre : ((μ : ℂ) * ⟪v₀, v - v₀⟫_ℂ).re = μ * (⟪v₀, v - v₀⟫_ℂ).re := by simp
    rw [hμre]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, map_mul, Complex.conj_ofReal, mul_assoc]
    exact Complex.re_ofReal_mul (ω j * ‖u j‖ ^ 2)
      ((starRingEnd ℂ) ⟪h j, v₀⟫_ℂ * ⟪h j, v - v₀⟫_ℂ)
  rw [hop_re]
  have hsum_diff :
      (∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, v⟫_ℂ‖ ^ 2) -
      (∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, v₀⟫_ℂ‖ ^ 2) =
      (∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, v - v₀⟫_ℂ‖ ^ 2) +
        2 * ∑ j : Fin K, ω j * ‖u j‖ ^ 2 * (starRingEnd ℂ ⟪h j, v₀⟫_ℂ * ⟪h j, v - v₀⟫_ℂ).re := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h1 := hsplit_inner j
    have h2 : ω j * ‖u j‖ ^ 2 * ‖⟪h j, v⟫_ℂ‖ ^ 2 - ω j * ‖u j‖ ^ 2 * ‖⟪h j, v₀⟫_ℂ‖ ^ 2 =
        ω j * ‖u j‖ ^ 2 * (‖⟪h j, v⟫_ℂ‖ ^ 2 - ‖⟪h j, v₀⟫_ℂ‖ ^ 2) := by ring
    rw [h2, h1]
    ring
  linear_combination hsum_diff + μ * hsplit_norm

/-- **Completing-the-Square Optimality of the Masked WMMSE Subproblem**:
for `ω_j ≥ 0` and `μ > 0`, and any masked beamformer profile `w` (`IsMaskedBeamformer A δ w`),
the excess WMMSE Lagrangian relative to the active-sub-block solution
`w^* = activeMaskedWMMSEUpdate A δ ω u h μ` is the exact positive-definite quadratic form
`∑_k (∑_j ω_j |u_j|^2 |h_j^H (w_k - w_k^*)|^2 + μ ‖w_k - w_k^*‖^2)`. -/
theorem wmmseLagrangian_sub_activeMaskedWMMSEUpdate {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    {ω : Fin K → ℝ} (hω : ∀ j, 0 ≤ ω j) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)}
    (hw : IsMaskedBeamformer A δ w) :
    let w_star := activeMaskedWMMSEUpdate A δ ω u h μ
    wmmseLagrangian ω u h σ_sq μ w - wmmseLagrangian ω u h σ_sq μ w_star =
      ∑ k : Fin K,
        ((∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, w k - w_star k⟫_ℂ‖ ^ 2) +
          μ * ‖w k - w_star k‖ ^ 2) := by
  intro w_star
  rw [wmmseLagrangian_eq_separable, wmmseLagrangian_eq_separable]
  have hcancel : ∀ (c a b : ℝ), (c + a) - (c + b) = a - b := fun _ _ _ => by ring
  rw [hcancel, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hq := quad_diff_identity ω u h μ (w k) (w_star k)
  have hmask_diff : maskVec A δ k (w k - w_star k) = w k - w_star k := by
    rw [maskVec_sub, (isMaskedBeamformer_iff _ _ _).mp hw k, maskVec_activeMaskedWMMSEUpdate]
  have hkkt : ⟪wmmseCovarianceOp ω u h μ (w_star k), w k - w_star k⟫_ℂ =
      ⟪(((ω k : ℝ) : ℂ) * u k) • h k, w k - w_star k⟫_ℂ := by
    calc
      ⟪wmmseCovarianceOp ω u h μ (w_star k), w k - w_star k⟫_ℂ
        = ⟪wmmseCovarianceOp ω u h μ (w_star k), maskVec A δ k (w k - w_star k)⟫_ℂ := by
            rw [hmask_diff]
      _ = ⟪maskVec A δ k (wmmseCovarianceOp ω u h μ (w_star k)), w k - w_star k⟫_ℂ :=
            (inner_maskVec_left A δ k _ _).symm
      _ = ⟪(((ω k : ℝ) : ℂ) * u k) • maskVec A δ k (h k), w k - w_star k⟫_ℂ := by
            rw [maskVec_wmmseCovarianceOp_activeMaskedWMMSEUpdate A δ hω u h hμ k]
      _ = ⟪maskVec A δ k ((((ω k : ℝ) : ℂ) * u k) • h k), w k - w_star k⟫_ℂ := by
            rw [maskVec_smul]
      _ = ⟪(((ω k : ℝ) : ℂ) * u k) • h k, maskVec A δ k (w k - w_star k)⟫_ℂ :=
            inner_maskVec_left A δ k _ _
      _ = ⟪(((ω k : ℝ) : ℂ) * u k) • h k, w k - w_star k⟫_ℂ := by
            rw [hmask_diff]
  have hlin : (⟪(((ω k : ℝ) : ℂ) * u k) • h k, w k⟫_ℂ).re -
      (⟪(((ω k : ℝ) : ℂ) * u k) • h k, w_star k⟫_ℂ).re =
      (⟪(((ω k : ℝ) : ℂ) * u k) • h k, w k - w_star k⟫_ℂ).re := by
    rw [inner_sub_right, Complex.sub_re]
  rw [hkkt] at hq
  linarith

/-- Global optimality of `activeMaskedWMMSEUpdate` for the VR-constrained WMMSE beamformer
subproblem over all masked beamformers `IsMaskedBeamformer A δ w`. -/
theorem activeMaskedWMMSEUpdate_minimizes_wmmseLagrangian {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    {ω : Fin K → ℝ} (hω : ∀ j, 0 ≤ ω j) (u : Fin K → ℂ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (σ_sq : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)}
    (hw : IsMaskedBeamformer A δ w) :
    wmmseLagrangian ω u h σ_sq μ (activeMaskedWMMSEUpdate A δ ω u h μ) ≤
      wmmseLagrangian ω u h σ_sq μ w := by
  have hdiff := wmmseLagrangian_sub_activeMaskedWMMSEUpdate A δ hω u h σ_sq hμ hw
  have hnn : 0 ≤ ∑ k : Fin K,
      ((∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, w k - activeMaskedWMMSEUpdate A δ ω u h μ k⟫_ℂ‖ ^ 2) +
        μ * ‖w k - activeMaskedWMMSEUpdate A δ ω u h μ k‖ ^ 2) := by
    apply Finset.sum_nonneg
    intro k _
    have h1 : 0 ≤ ∑ j : Fin K,
        ω j * ‖u j‖ ^ 2 * ‖⟪h j, w k - activeMaskedWMMSEUpdate A δ ω u h μ k⟫_ℂ‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hω j) (sq_nonneg _)) (sq_nonneg _)
    have h2 : 0 ≤ μ * ‖w k - activeMaskedWMMSEUpdate A δ ω u h μ k‖ ^ 2 :=
      mul_nonneg hμ.le (sq_nonneg _)
    linarith
  linarith

end Papers.arxiv_2607_11781
