module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph-Uwe Börner, Stefan Güttel, Thomas
   Günther, "Scalable parallel 3-D TEM inversion via rational approximation of the matrix
   exponential", arXiv:2605.19951, https://arxiv.org/abs/2605.19951v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Gauss–Newton Regularized Inversion, Augmented Least Squares, LSQR, and Line Search

Formalization of the Gauss–Newton regularized inverse-problem framework, error weighting,
augmented least-squares / normal-equation equivalence, Cholesky factorization equivalence,
condition-number squaring, Paige–Saunders Golub–Kahan upper bidiagonalization and LSQR Krylov
residual reduction, descent, Armijo backtracking line search, inexact-LSQR loss of descent, and
interpolating quadratic step heuristic from Section 3 and Section 3.3 of Ralph-Uwe Börner,
Stefan Güttel, and Thomas Günther, *Scalable Parallel 3-D TEM Inversion via Rational Approximation
of the Matrix Exponential* (`arXiv:2605.19951v1`, `main.tex`).

## Main declarations

- **Objective, gradient, error model, misfit, cooling**: `TEMInversion.invObjective`,
  `TEMInversion.invObjective_nonneg`, `TEMInversion.invGradient`,
  `TEMInversion.hasGradientAt_invObjective`, `TEMInversion.dataErrorStd`,
  `TEMInversion.dataWeightMatrix`, `TEMInversion.posDef_dataWeightMatrix`,
  `TEMInversion.chiSqMisfit`, `TEMInversion.coolingRegParam`, `TEMInversion.coolingRegParam_pos`,
  `TEMInversion.coolingRegParam_antitone`.
- **Augmented Gauss–Newton & Cholesky**: `TEMInversion.gnAugMatrix`, `TEMInversion.gnAugRhs`,
  `TEMInversion.isLeastSquaresSol_gnAugMatrix_iff_normalEq`,
  `TEMInversion.isLeastSquaresSol_gnAugMatrix_posSemidefRpow_iff_normalEq`,
  `TEMInversion.norm_gnAug_cholesky_eq_sqrt`, `TEMInversion.posDef_gnHessian`,
  `TEMInversion.posDef_gnHessian_of_mulVec_injective`.
- **Conditioning & LSQR**: `TEMInversion.l2CondNumber_transpose_mul_self`,
  `TEMInversion.l2CondNumber_lt_transpose_mul_self`,
  `TEMInversion.l2CondNumber_transpose_mul_self_eq_div_singularValues_sq`,
  `TEMInversion.IsGolubKahanUpperBidiag`, `TEMInversion.norm_mulVec_sub_eq_bidiag_of_golubKahan`,
  `TEMInversion.isLeastSquaresSol_bidiag_iff_krylov_min`,
  `TEMInversion.exists_isGolubKahanUpperBidiag_and_not_fin_three`,
  `TEMInversion.matrixFree_lsqr_residual_and_normalEq`, `TEMInversion.gnAugApply`,
  `TEMInversion.gnAugApplyT`, `TEMInversion.gnAugApplyT_gnAugApply_sub_eq_normalEq`.
- **Descent, Armijo & quadratic model**: `TEMInversion.gnDescent_lt_zero`,
  `TEMInversion.exists_armijoHalving_of_hasDerivAt`,
  `TEMInversion.exists_armijoHalving_lt_zero_of_hasDerivAt`,
  `TEMInversion.not_satisfiesArmijo_eventually_of_pos_slope`,
  `TEMInversion.exists_inexact_lsqr_loss_of_descent_fin_two`, `TEMInversion.quadModelStep`,
  `TEMInversion.quadInterpModel`, `TEMInversion.hasDerivAt_quadInterpModel_quadModelStep`,
  `TEMInversion.quadInterpModel_quadModelStep_le`,
  `TEMInversion.quadInterpModel_eq_quadModelStep_iff`,
  `TEMInversion.quadModelStep_pos_of_not_satisfiesArmijo`,
  `TEMInversion.quadModelStep_lt_of_not_satisfiesArmijo`.

## Source correspondence

`main.tex`: lines 279–287 & 488–505 (objective, gradient); lines
512–553 (`\label{eq:lsqr}`, Cholesky vs `L^{1/2}`, matrix-free operators,
condition-number squaring); lines 554–578 (descent, Armijo backtracking, inexact loss of descent,
quadratic model); lines 579–583 & 640–641 (cooling schedule, `\chi^2`, data error weighting).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace TEMInversion

/-! ### 1. Regularized least-squares objective, gradient, error weighting, and cooling -/

section ObjectiveAndGradient

/-- Regularized nonlinear least-squares objective functional
$\phi(m) = \frac{1}{2}\|W_d(d(m) - d_{\mathrm{obs}})\|_2^2 +
\frac{\lambda}{2}(m - m_{\mathrm{ref}})^\top L (m - m_{\mathrm{ref}})$. -/
noncomputable def invObjective {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin P) (Fin P) ℝ) (d : (Fin P → ℝ) → (Fin D → ℝ))
    (d_obs : Fin D → ℝ) (m_ref : Fin P → ℝ) (lam : ℝ) (m : Fin P → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k, (W_d *ᵥ (d m - d_obs)) k ^ 2 +
    lam * ((1 / 2 : ℝ) * ((m - m_ref) ⬝ᵥ (L *ᵥ (m - m_ref))))

theorem invObjective_def {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin P) (Fin P) ℝ) (d : (Fin P → ℝ) → (Fin D → ℝ))
    (d_obs : Fin D → ℝ) (m_ref : Fin P → ℝ) (lam : ℝ) (m : Fin P → ℝ) :
    invObjective W_d L d d_obs m_ref lam m = (1 / 2 : ℝ) * ∑ k, (W_d *ᵥ (d m - d_obs)) k ^ 2 +
      lam * ((1 / 2 : ℝ) * ((m - m_ref) ⬝ᵥ (L *ᵥ (m - m_ref)))) := rfl

@[simp, grind =]
theorem invObjective_zero_lam {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin P) (Fin P) ℝ) (d : (Fin P → ℝ) → (Fin D → ℝ))
    (d_obs : Fin D → ℝ) (m_ref m : Fin P → ℝ) :
    invObjective W_d L d d_obs m_ref 0 m = (1 / 2 : ℝ) * ∑ k, (W_d *ᵥ (d m - d_obs)) k ^ 2 := by
  simp [invObjective]

/-- Nonnegativity of `TEMInversion.invObjective` when `0 ≤ lam` and `L.PosSemidef`. -/
theorem invObjective_nonneg {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    {L : Matrix (Fin P) (Fin P) ℝ} (hL : L.PosSemidef) (d : (Fin P → ℝ) → (Fin D → ℝ))
    (d_obs : Fin D → ℝ) (m_ref : Fin P → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (m : Fin P → ℝ) :
    0 ≤ invObjective W_d L d d_obs m_ref lam m := by
  have hdata : 0 ≤ ∑ k, (W_d *ᵥ (d m - d_obs)) k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hreg : 0 ≤ (m - m_ref) ⬝ᵥ (L *ᵥ (m - m_ref)) := by
    simpa only [star_trivial] using hL.dotProduct_mulVec_nonneg (m - m_ref)
  rw [invObjective_def]; positivity

/-- Euclidean gradient vector of `TEMInversion.invObjective` at `(d_val, m_val)` with Jacobian
`J`: `(Jᵀ * (W_dᵀ * W_d)) *ᵥ (d_val - d_obs) + lam • (L *ᵥ (m_val - m_ref))`. -/
noncomputable def invGradient {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin P) (Fin P) ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (d_val d_obs : Fin D → ℝ) (m_val m_ref : Fin P → ℝ) (lam : ℝ) : Fin P → ℝ :=
  (Jᵀ * (W_dᵀ * W_d)) *ᵥ (d_val - d_obs) + lam • (L *ᵥ (m_val - m_ref))

theorem invGradient_def {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin P) (Fin P) ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (d_val d_obs : Fin D → ℝ) (m_val m_ref : Fin P → ℝ) (lam : ℝ) :
    invGradient W_d L J d_val d_obs m_val m_ref lam =
      (Jᵀ * (W_dᵀ * W_d)) *ᵥ (d_val - d_obs) + lam • (L *ᵥ (m_val - m_ref)) := rfl

/-- Negating `TEMInversion.invGradient` reverses `(d_val - d_obs)` and `(m_val - m_ref)`. -/
theorem neg_invGradient {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin P) (Fin P) ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (d_val d_obs : Fin D → ℝ) (m_val m_ref : Fin P → ℝ) (lam : ℝ) :
    -invGradient W_d L J d_val d_obs m_val m_ref lam =
      (Jᵀ * (W_dᵀ * W_d)) *ᵥ (d_obs - d_val) + lam • (L *ᵥ (m_ref - m_val)) := by
  rw [invGradient_def, neg_add, ← Matrix.mulVec_neg, neg_sub, ← smul_neg, ← Matrix.mulVec_neg,
    neg_sub]

private lemma norm_sq_toLp_eq_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ k, v k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma inner_toEuclideanLin_eq_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_symm_eq {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsSymm) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, L.toEuclideanLin v⟫_ℝ = ⟪L.toEuclideanLin u, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct, real_inner_comm, inner_toEuclideanLin_eq_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, dotProduct_comm, hL.eq]

/-- Exact Hilbert-space gradient of `TEMInversion.invObjective` on `EuclideanSpace ℝ (Fin P)` when
the forward map `d` has Fréchet derivative `J.toEuclideanLin.toContinuousLinearMap` at `m` and
`L` is symmetric. -/
theorem hasGradientAt_invObjective {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    {L : Matrix (Fin P) (Fin P) ℝ} (hL : L.IsSymm)
    (J : Matrix (Fin D) (Fin P) ℝ) (d : (Fin P → ℝ) → (Fin D → ℝ))
    (d_obs : Fin D → ℝ) (m_ref : Fin P → ℝ) (lam : ℝ)
    {m : EuclideanSpace ℝ (Fin P)}
    (hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦ WithLp.toLp 2 (d x.ofLp))
      J.toEuclideanLin.toContinuousLinearMap m) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin P) ↦ invObjective W_d L d d_obs m_ref lam x.ofLp)
      (WithLp.toLp 2 (invGradient W_d L J (d m.ofLp) d_obs m.ofLp m_ref lam)) m := by
  let d_obsE : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 d_obs
  let m_refE : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 m_ref
  let Wclm := W_d.toEuclideanLin.toContinuousLinearMap
  let Jclm := J.toEuclideanLin.toContinuousLinearMap
  let Lclm := L.toEuclideanLin.toContinuousLinearMap
  let r : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin D) :=
    fun x ↦ Wclm (WithLp.toLp 2 (d x.ofLp) - d_obsE)
  have hr : HasFDerivAt r (Wclm.comp Jclm) m := Wclm.hasFDerivAt.comp m (hd.sub_const d_obsE)
  let g_data : EuclideanSpace ℝ (Fin P) :=
    WithLp.toLp 2 ((Jᵀ * (W_dᵀ * W_d)) *ᵥ (d m.ofLp - d_obs))
  have hdata_eq : (fun x : EuclideanSpace ℝ (Fin P) ↦
      (1 / 2 : ℝ) * ∑ k, (W_d *ᵥ (d x.ofLp - d_obs)) k ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * ⟪r x, r x⟫_ℝ := by
    ext x
    rw [real_inner_self_eq_norm_sq, show r x = WithLp.toLp 2 (W_d *ᵥ (d x.ofLp - d_obs)) from rfl,
      norm_sq_toLp_eq_sum_sq]
  have hdata_fderiv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦
      (1 / 2 : ℝ) * ∑ k, (W_d *ᵥ (d x.ofLp - d_obs)) k ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P)) g_data) m := by
    rw [hdata_eq]
    refine ((hr.inner ℝ hr).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    have hadj1 : ⟪r m, Wclm (Jclm v)⟫_ℝ = ⟪g_data, v⟫_ℝ := by
      have hr_of : (r m).ofLp = W_d *ᵥ (d m.ofLp - d_obs) := rfl
      have hWJ : Wclm (Jclm v) = (W_d * J).toEuclideanLin v :=
        WithLp.ofLp_injective 2 (by
          change W_d *ᵥ (J *ᵥ v.ofLp) = (W_d * J) *ᵥ v.ofLp; rw [Matrix.mulVec_mulVec])
      rw [hWJ, inner_toEuclideanLin_eq_dotProduct, hr_of, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
        show W_dᵀ * (W_d * J) = (Jᵀ * (W_dᵀ * W_d))ᵀ by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.transpose_transpose, Matrix.mul_assoc],
        Matrix.vecMul_transpose, dotProduct_comm, PiLp.inner_apply]
      rfl
    have hadj2 : ⟪Wclm (Jclm v), r m⟫_ℝ = ⟪g_data, v⟫_ℝ := (real_inner_comm _ _).trans hadj1
    simp only [hadj1, hadj2]; ring
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦ x - m_refE)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P))) m := (hasFDerivAt_id m).sub_const m_refE
  have hLsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦ Lclm (x - m_refE)) Lclm m := by
    simpa [Function.comp_def] using Lclm.hasFDerivAt.comp m hsub
  let g_reg : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 (lam • (L *ᵥ (m.ofLp - m_ref)))
  have hreg_eq : (fun x : EuclideanSpace ℝ (Fin P) ↦
      lam * ((1 / 2 : ℝ) * ((x.ofLp - m_ref) ⬝ᵥ (L *ᵥ (x.ofLp - m_ref))))) =
      fun x ↦ (lam * (1 / 2 : ℝ)) * ⟪x - m_refE, Lclm (x - m_refE)⟫_ℝ := by
    ext x
    have hdot : (x.ofLp - m_ref) ⬝ᵥ (L *ᵥ (x.ofLp - m_ref)) = ⟪x - m_refE, Lclm (x - m_refE)⟫_ℝ :=
      by change _ = ⟪x - m_refE, L.toEuclideanLin (x - m_refE)⟫_ℝ
         rw [inner_toEuclideanLin_eq_dotProduct]; rfl
    rw [hdot, mul_assoc]
  have hreg_fderiv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin P) ↦
      lam * ((1 / 2 : ℝ) * ((x.ofLp - m_ref) ⬝ᵥ (L *ᵥ (x.ofLp - m_ref)))))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P)) g_reg) m := by
    rw [hreg_eq]
    refine ((hsub.inner ℝ hLsub).const_mul (lam * (1 / 2 : ℝ))).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    change lam * (1 / 2) * (⟪m - m_refE, L.toEuclideanLin v⟫_ℝ +
        ⟪v, L.toEuclideanLin (m - m_refE)⟫_ℝ) = ⟪g_reg, v⟫_ℝ
    have h1 : ⟪m - m_refE, L.toEuclideanLin v⟫_ℝ = ⟪L.toEuclideanLin (m - m_refE), v⟫_ℝ :=
      inner_toEuclideanLin_symm_eq hL (m - m_refE) v
    have h2 : ⟪v, L.toEuclideanLin (m - m_refE)⟫_ℝ = ⟪L.toEuclideanLin (m - m_refE), v⟫_ℝ :=
      real_inner_comm _ _
    have hsm : lam * ⟪L.toEuclideanLin (m - m_refE), v⟫_ℝ = ⟪g_reg, v⟫_ℝ := by
      rw [← real_inner_smul_left]; rfl
    rw [h1, h2]; linarith [hsm]
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hdata_fderiv.add hreg_fderiv).congr_fderiv (by rw [← map_add]; rfl)

end ObjectiveAndGradient

section ErrorWeightingMisfitAndCooling

/-- Error model standard deviation $\sigma(d) = |d|\,\epsilon_r + \epsilon_a$. -/
noncomputable def dataErrorStd (eps_r eps_a d_val : ℝ) : ℝ := |d_val| * eps_r + eps_a

theorem dataErrorStd_def (eps_r eps_a d_val : ℝ) :
    dataErrorStd eps_r eps_a d_val = |d_val| * eps_r + eps_a := rfl

/-- Positivity of `TEMInversion.dataErrorStd` when `0 ≤ eps_r` and `0 < eps_a`. -/
theorem dataErrorStd_pos {eps_r eps_a : ℝ} (hr : 0 ≤ eps_r) (ha : 0 < eps_a) (d_val : ℝ) :
    0 < dataErrorStd eps_r eps_a d_val := by
  rw [dataErrorStd_def]; linarith [mul_nonneg (abs_nonneg d_val) hr]

/-- Diagonal inverse-standard-deviation data weighting matrix
$W_d = \mathrm{diag}(\sigma(d^{\mathrm{obs}}_k)^{-1})$. -/
noncomputable def dataWeightMatrix {D : ℕ} (eps_r eps_a : ℝ) (d_obs : Fin D → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal fun k ↦ (dataErrorStd eps_r eps_a (d_obs k))⁻¹

theorem dataWeightMatrix_def {D : ℕ} (eps_r eps_a : ℝ) (d_obs : Fin D → ℝ) :
    dataWeightMatrix eps_r eps_a d_obs =
      Matrix.diagonal fun k ↦ (dataErrorStd eps_r eps_a (d_obs k))⁻¹ := rfl

/-- Every `TEMInversion.dataWeightMatrix` is symmetric. -/
theorem dataWeightMatrix_isSymm {D : ℕ} (eps_r eps_a : ℝ) (d_obs : Fin D → ℝ) :
    (dataWeightMatrix eps_r eps_a d_obs).IsSymm := by
  rw [dataWeightMatrix_def, Matrix.IsSymm, Matrix.diagonal_transpose]

/-- Positive definiteness of `TEMInversion.dataWeightMatrix` under `0 ≤ eps_r` and `0 < eps_a`. -/
theorem posDef_dataWeightMatrix {D : ℕ} {eps_r eps_a : ℝ} (hr : 0 ≤ eps_r) (ha : 0 < eps_a)
    (d_obs : Fin D → ℝ) : (dataWeightMatrix eps_r eps_a d_obs).PosDef := by
  rw [dataWeightMatrix_def, Matrix.posDef_diagonal_iff]
  exact fun k ↦ inv_pos.mpr (dataErrorStd_pos hr ha (d_obs k))

/-- Normalized data misfit $\chi^2(m) = \frac{1}{D} \|W_d(d(m) - d_{\mathrm{obs}})\|_2^2$. -/
noncomputable def chiSqMisfit {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (d : (Fin P → ℝ) → (Fin D → ℝ)) (d_obs : Fin D → ℝ) (m : Fin P → ℝ) : ℝ :=
  (∑ k, (W_d *ᵥ (d m - d_obs)) k ^ 2) / D

theorem chiSqMisfit_def {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (d : (Fin P → ℝ) → (Fin D → ℝ)) (d_obs : Fin D → ℝ) (m : Fin P → ℝ) :
    chiSqMisfit W_d d d_obs m = (∑ k, (W_d *ᵥ (d m - d_obs)) k ^ 2) / D := rfl

/-- Nonnegativity of `TEMInversion.chiSqMisfit`. -/
theorem chiSqMisfit_nonneg {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (d : (Fin P → ℝ) → (Fin D → ℝ)) (d_obs : Fin D → ℝ) (m : Fin P → ℝ) :
    0 ≤ chiSqMisfit W_d d d_obs m :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg D)

/-- Exact relation between `TEMInversion.invObjective` and `TEMInversion.chiSqMisfit`. -/
theorem invObjective_eq_chiSqMisfit {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (L : Matrix (Fin P) (Fin P) ℝ) (d : (Fin P → ℝ) → (Fin D → ℝ))
    (d_obs : Fin D → ℝ) (m_ref : Fin P → ℝ) (lam : ℝ) (m : Fin P → ℝ) :
    invObjective W_d L d d_obs m_ref lam m =
      (D : ℝ) / 2 * chiSqMisfit W_d d d_obs m +
        lam * ((1 / 2 : ℝ) * ((m - m_ref) ⬝ᵥ (L *ᵥ (m - m_ref)))) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · simp [invObjective_def, chiSqMisfit_def]
  · have hD : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    rw [invObjective_def, chiSqMisfit_def]; field_simp

/-- Piece-wise constant cooling schedule $\lambda_k = \lambda_0 (1/2)^{\mathrm{halvings}(k)}$. -/
noncomputable def coolingRegParam (lam₀ : ℝ) (halvings : ℕ → ℕ) (k : ℕ) : ℝ :=
  lam₀ * (1 / 2 : ℝ) ^ (halvings k)

theorem coolingRegParam_def (lam₀ : ℝ) (halvings : ℕ → ℕ) (k : ℕ) :
    coolingRegParam lam₀ halvings k = lam₀ * (1 / 2 : ℝ) ^ (halvings k) := rfl

/-- Strict positivity of `TEMInversion.coolingRegParam` when `0 < lam₀`. -/
theorem coolingRegParam_pos {lam₀ : ℝ} (hlam : 0 < lam₀) (halvings : ℕ → ℕ) (k : ℕ) :
    0 < coolingRegParam lam₀ halvings k := by
  rw [coolingRegParam_def]; positivity

/-- Monotone decay (`Antitone`) of `TEMInversion.coolingRegParam` when `0 ≤ lam₀` and
`Monotone halvings`. -/
theorem coolingRegParam_antitone {lam₀ : ℝ} (hlam : 0 ≤ lam₀) {halvings : ℕ → ℕ}
    (hmono : Monotone halvings) : Antitone (coolingRegParam lam₀ halvings) := fun _ _ hjk ↦ by
  rw [coolingRegParam_def, coolingRegParam_def]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hmono hjk)) hlam

end ErrorWeightingMisfitAndCooling

/-! ### 2. Gauss–Newton augmented least squares, normal equations, and Cholesky equivalence -/

section GaussNewtonAugmented

/-- Augmented Gauss–Newton matrix $\begin{bmatrix} W_d J \\ \sqrt{\lambda} R \end{bmatrix}$. -/
noncomputable def gnAugMatrix {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (R : Matrix (Fin P) (Fin P) ℝ) (lam : ℝ) :
    Matrix (Fin D ⊕ Fin P) (Fin P) ℝ :=
  Matrix.fromRows (W_d * J) (Real.sqrt lam • R)

theorem gnAugMatrix_def {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (R : Matrix (Fin P) (Fin P) ℝ) (lam : ℝ) :
    gnAugMatrix W_d J R lam = Matrix.fromRows (W_d * J) (Real.sqrt lam • R) := rfl

/-- Augmented Gauss–Newton target vector
$\bigl[-W_d \, \mathrm{d\_diff};\; -\sqrt{\lambda} R \, \mathrm{m\_diff}\bigr]$. -/
noncomputable def gnAugRhs {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (d_diff : Fin D → ℝ) (m_diff : Fin P → ℝ) (R : Matrix (Fin P) (Fin P) ℝ) (lam : ℝ) :
    Fin D ⊕ Fin P → ℝ :=
  Sum.elim (-(W_d *ᵥ d_diff)) (-(Real.sqrt lam • (R *ᵥ m_diff)))

theorem gnAugRhs_def {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (d_diff : Fin D → ℝ) (m_diff : Fin P → ℝ) (R : Matrix (Fin P) (Fin P) ℝ) (lam : ℝ) :
    gnAugRhs W_d d_diff m_diff R lam =
      Sum.elim (-(W_d *ᵥ d_diff)) (-(Real.sqrt lam • (R *ᵥ m_diff))) := rfl

private lemma posSemidefRpow_half_transpose_mul_self {P : ℕ} {L : Matrix (Fin P) (Fin P) ℝ}
    (hL : L.PosSemidef) :
    (Matrix.posSemidefRpow (1 / 2) L)ᵀ * Matrix.posSemidefRpow (1 / 2) L = L := by
  rw [(Matrix.isSymm_posSemidefRpow (1 / 2) L).eq,
    Matrix.posSemidefRpow_mul_posSemidefRpow hL (1 / 2) (1 / 2),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Matrix.posSemidefRpow_one hL.isHermitian]

private lemma gnAugMatrix_transpose_mul_self {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {L R : Matrix (Fin P) (Fin P) ℝ}
    (hR : Rᵀ * R = L) {lam : ℝ} (hlam : 0 ≤ lam) :
    (gnAugMatrix W_d J R lam)ᵀ * gnAugMatrix W_d J R lam =
      Jᵀ * (W_dᵀ * W_d) * J + lam • L := by
  rw [gnAugMatrix_def, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_mul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt hlam, hR]
  simp only [Matrix.mul_assoc]

private lemma gnAugMatrix_transpose_mulVec_gnAugRhs {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {L R : Matrix (Fin P) (Fin P) ℝ}
    (hR : Rᵀ * R = L) (d_val d_obs : Fin D → ℝ) (m_val m_ref : Fin P → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (gnAugMatrix W_d J R lam)ᵀ *ᵥ gnAugRhs W_d (d_val - d_obs) (m_val - m_ref) R lam =
      (Jᵀ * (W_dᵀ * W_d)) *ᵥ (d_obs - d_val) + lam • (L *ᵥ (m_ref - m_val)) := by
  rw [gnAugMatrix_def, gnAugRhs_def, Matrix.transpose_fromRows, Matrix.fromCols_mulVec_sumElim,
    Matrix.transpose_mul, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ← Matrix.mulVec_neg, neg_sub, Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_neg,
    Matrix.mulVec_smul, smul_neg, smul_smul, Real.mul_self_sqrt hlam, ← smul_neg,
    Matrix.mulVec_mulVec, hR, ← Matrix.mulVec_neg, neg_sub]

/-- **Exact Gauss–Newton Augmented-LSQR vs Normal-Equations Equivalence**: for `0 ≤ lam` and any
regularization factor `R` with `Rᵀ * R = L` (covering both `L^{1/2}` and any Cholesky factor
of `L`), `δm` is a Euclidean least-squares minimizer of the augmented Gauss–Newton system if and
only if `δm` solves the regularized Gauss–Newton normal equations. -/
theorem isLeastSquaresSol_gnAugMatrix_iff_normalEq {D P : ℕ}
    (W_d : Matrix (Fin D) (Fin D) ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {L R : Matrix (Fin P) (Fin P) ℝ} (hR : Rᵀ * R = L)
    (d_val d_obs : Fin D → ℝ) (m_val m_ref δm : Fin P → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (gnAugMatrix W_d J R lam).IsLeastSquaresSol
        (WithLp.toLp 2 (gnAugRhs W_d (d_val - d_obs) (m_val - m_ref) R lam))
        (WithLp.toLp 2 δm) ↔
      (Jᵀ * (W_dᵀ * W_d) * J + lam • L) *ᵥ δm =
        (Jᵀ * (W_dᵀ * W_d)) *ᵥ (d_obs - d_val) + lam • (L *ᵥ (m_ref - m_val)) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, gnAugMatrix_transpose_mul_self W_d J hR hlam,
    gnAugMatrix_transpose_mulVec_gnAugRhs W_d J hR d_val d_obs m_val m_ref hlam]

/-- Specialization of `TEMInversion.isLeastSquaresSol_gnAugMatrix_iff_normalEq` to
`R = Matrix.posSemidefRpow (1 / 2) L` for a positive semidefinite matrix `L`. -/
theorem isLeastSquaresSol_gnAugMatrix_posSemidefRpow_iff_normalEq {D P : ℕ}
    (W_d : Matrix (Fin D) (Fin D) ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {L : Matrix (Fin P) (Fin P) ℝ} (hL : L.PosSemidef)
    (d_val d_obs : Fin D → ℝ) (m_val m_ref δm : Fin P → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (gnAugMatrix W_d J (Matrix.posSemidefRpow (1 / 2) L) lam).IsLeastSquaresSol
        (WithLp.toLp 2 (gnAugRhs W_d (d_val - d_obs) (m_val - m_ref)
          (Matrix.posSemidefRpow (1 / 2) L) lam))
        (WithLp.toLp 2 δm) ↔
      (Jᵀ * (W_dᵀ * W_d) * J + lam • L) *ᵥ δm =
        (Jᵀ * (W_dᵀ * W_d)) *ᵥ (d_obs - d_val) + lam • (L *ᵥ (m_ref - m_val)) :=
  isLeastSquaresSol_gnAugMatrix_iff_normalEq W_d J
    (posSemidefRpow_half_transpose_mul_self hL) d_val d_obs m_val m_ref δm hlam

private lemma gnAug_norm_sq_eq {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {L R : Matrix (Fin P) (Fin P) ℝ}
    (hR : Rᵀ * R = L) (d_diff : Fin D → ℝ) (m_diff δm : Fin P → ℝ) (lam : ℝ) :
    ‖WithLp.toLp 2 (gnAugMatrix W_d J R lam *ᵥ δm - gnAugRhs W_d d_diff m_diff R lam)‖ ^ 2 =
      (∑ i, ((W_d * J) *ᵥ δm + W_d *ᵥ d_diff) i ^ 2) +
        (Real.sqrt lam) ^ 2 * ((δm + m_diff) ⬝ᵥ (L *ᵥ (δm + m_diff))) := by
  have hres : gnAugMatrix W_d J R lam *ᵥ δm - gnAugRhs W_d d_diff m_diff R lam =
      Sum.elim ((W_d * J) *ᵥ δm + W_d *ᵥ d_diff) (Real.sqrt lam • (R *ᵥ (δm + m_diff))) := by
    rw [gnAugMatrix_def, gnAugRhs_def, Matrix.fromRows_mulVec]
    ext (i | j)
    · simp [sub_neg_eq_add]
    · simp only [Pi.sub_apply, Sum.elim_inr, Matrix.smul_mulVec, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec_add, Pi.add_apply]
      ring
  rw [hres, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hleft : ∑ i : Fin D,
      ‖(WithLp.toLp 2 (Sum.elim ((W_d * J) *ᵥ δm + W_d *ᵥ d_diff)
        (Real.sqrt lam • (R *ᵥ (δm + m_diff))))) (Sum.inl i)‖ ^ 2 =
      ∑ i : Fin D, ((W_d * J) *ᵥ δm + W_d *ᵥ d_diff) i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hright : ∑ j : Fin P,
      ‖(WithLp.toLp 2 (Sum.elim ((W_d * J) *ᵥ δm + W_d *ᵥ d_diff)
        (Real.sqrt lam • (R *ᵥ (δm + m_diff))))) (Sum.inr j)‖ ^ 2 =
      (Real.sqrt lam) ^ 2 * ((δm + m_diff) ⬝ᵥ (L *ᵥ (δm + m_diff))) := by
    have hterm : ∀ j : Fin P,
        ‖(WithLp.toLp 2 (Sum.elim ((W_d * J) *ᵥ δm + W_d *ᵥ d_diff)
          (Real.sqrt lam • (R *ᵥ (δm + m_diff))))) (Sum.inr j)‖ ^ 2 =
        (Real.sqrt lam) ^ 2 * ((R *ᵥ (δm + m_diff)) j * (R *ᵥ (δm + m_diff)) j) := fun j ↦ by
      change ‖Real.sqrt lam * (R *ᵥ (δm + m_diff)) j‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, mul_pow, sq ((R *ᵥ (δm + m_diff)) j)]
    simp_rw [hterm, ← Finset.mul_sum]
    change (Real.sqrt lam) ^ 2 * ((R *ᵥ (δm + m_diff)) ⬝ᵥ (R *ᵥ (δm + m_diff))) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hR,
      ← Matrix.dotProduct_mulVec]
  rw [hleft, hright]

/-- **Cholesky-to-Square-Root Objective Identity**: for `L.PosSemidef` and `Rᵀ * R = L`, the
Euclidean residual norm of the Cholesky augmented system equals that of the `L^{1/2}` system. -/
theorem norm_gnAug_cholesky_eq_sqrt {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {L R : Matrix (Fin P) (Fin P) ℝ}
    (hL : L.PosSemidef) (hR : Rᵀ * R = L)
    (d_diff : Fin D → ℝ) (m_diff δm : Fin P → ℝ) (lam : ℝ) :
    ‖WithLp.toLp 2 (gnAugMatrix W_d J R lam *ᵥ δm - gnAugRhs W_d d_diff m_diff R lam)‖ =
      ‖WithLp.toLp 2 (gnAugMatrix W_d J (Matrix.posSemidefRpow (1 / 2) L) lam *ᵥ δm -
        gnAugRhs W_d d_diff m_diff (Matrix.posSemidefRpow (1 / 2) L) lam)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [gnAug_norm_sq_eq W_d J hR d_diff m_diff δm lam,
    gnAug_norm_sq_eq W_d J (posSemidefRpow_half_transpose_mul_self hL) d_diff m_diff δm lam]

/-- Positive definiteness of `Jᵀ * (W_dᵀ * W_d) * J + lam • L` when `0 < lam` and `L.PosDef`. -/
theorem posDef_gnHessian {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    {L : Matrix (Fin P) (Fin P) ℝ} (hL : L.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (Jᵀ * (W_dᵀ * W_d) * J + lam • L).PosDef :=
  Matrix.PosDef.posSemidef_add (by
    rw [show Jᵀ * (W_dᵀ * W_d) * J = (W_d * J)ᴴ * (W_d * J) by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      simp [Matrix.mul_assoc]]
    exact Matrix.posSemidef_conjTranspose_mul_self (W_d * J)) (hL.smul hlam)

/-- Positive definiteness of `Jᵀ * (W_dᵀ * W_d) * J + lam • L` when `0 ≤ lam`,
`L.PosSemidef`, and `(W_d * J).mulVec` is injective. -/
theorem posDef_gnHessian_of_mulVec_injective {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {L : Matrix (Fin P) (Fin P) ℝ} (hL : L.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) (hinj : Function.Injective (W_d * J).mulVec) :
    (Jᵀ * (W_dᵀ * W_d) * J + lam • L).PosDef := by
  have hgram : (Jᵀ * (W_dᵀ * W_d) * J).PosDef := by
    rw [show Jᵀ * (W_dᵀ * W_d) * J = (W_d * J)ᴴ * (W_d * J) by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      simp [Matrix.mul_assoc]]
    exact Matrix.PosDef.conjTranspose_mul_self (W_d * J) hinj
  exact hgram.add_posSemidef (hL.smul hlam)

end GaussNewtonAugmented

/-! ### 3. Condition-number squaring and Paige–Saunders LSQR -/

section ConditioningAndLSQR

/-- **Condition-number squaring for normal equations**: `(Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2`
for every real square matrix `A`. -/
theorem l2CondNumber_transpose_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2 := by
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, Matrix.mul_inv_rev,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  have h1 : ‖Aᴴ * A‖ = ‖A‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  have h2 : ‖A⁻¹ * (Aᴴ)⁻¹‖ = ‖A⁻¹‖ ^ 2 := by
    rw [← Matrix.conjTranspose_nonsing_inv]
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, sq] using
      Matrix.l2_opNorm_conjTranspose_mul_self A⁻¹ᴴ
  rw [h1, h2, mul_pow]

/-- Whenever `1 < A.l2CondNumber`, passing to `Aᵀ * A` strictly increases the condition number. -/
theorem l2CondNumber_lt_transpose_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : 1 < A.l2CondNumber) : A.l2CondNumber < (Aᵀ * A).l2CondNumber := by
  rw [l2CondNumber_transpose_mul_self]; nlinarith

/-- Singular-value ratio form of condition-number squaring for nonsingular `A` (`[NeZero n]`). -/
theorem l2CondNumber_transpose_mul_self_eq_div_singularValues_sq {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    (Aᵀ * A).l2CondNumber =
      ((Matrix.toEuclideanLin A).singularValues 0 /
        (Matrix.toEuclideanLin A).singularValues (n - 1)) ^ 2 := by
  rw [l2CondNumber_transpose_mul_self, Matrix.l2CondNumber_eq_div_singularValues hA]

/-- Paige–Saunders `k`-step Golub–Kahan upper bidiagonalization of `A : Matrix (Fin m) (Fin n) ℝ`
starting from `b : Fin m → ℝ`: orthonormal `U : Matrix (Fin m) (Fin (k + 1)) ℝ` and
`V : Matrix (Fin n) (Fin k) ℝ` with `U *ᵥ Pi.single 0 beta1 = b` and
`A * V = U * (Matrix.rectUpperBidiag α β)ᵀ`. -/
def IsGolubKahanUpperBidiag {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (α β : Fin k → ℝ) (beta1 : ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ U *ᵥ (Pi.single 0 beta1) = b ∧
    A * V = U * (Matrix.rectUpperBidiag α β)ᵀ

theorem isGolubKahanUpperBidiag_def {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (α β : Fin k → ℝ) (beta1 : ℝ) :
    IsGolubKahanUpperBidiag A b U V α β beta1 ↔
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ U *ᵥ (Pi.single 0 beta1) = b ∧
        A * V = U * (Matrix.rectUpperBidiag α β)ᵀ := Iff.rfl

@[simp, grind =]
theorem isGolubKahanUpperBidiag_iff {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α β : Fin k → ℝ} {beta1 : ℝ} :
    IsGolubKahanUpperBidiag A b U V α β beta1 ↔
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ U *ᵥ (Pi.single 0 beta1) = b ∧
        A * V = U * (Matrix.rectUpperBidiag α β)ᵀ := Iff.rfl

/-- **LSQR Krylov Norm Equivalence**: under `IsGolubKahanUpperBidiag A b U V α β beta1`, for any
`y : Fin k → ℝ` and `x = V *ᵥ y`, `‖A *ᵥ x - b‖₂ = ‖(Matrix.rectUpperBidiag α β)ᵀ *ᵥ y -
Pi.single 0 beta1‖₂`. -/
theorem norm_mulVec_sub_eq_bidiag_of_golubKahan {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α β : Fin k → ℝ} {beta1 : ℝ}
    (hGK : IsGolubKahanUpperBidiag A b U V α β beta1) (y : Fin k → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ (V *ᵥ y) - b)‖ =
      ‖WithLp.toLp 2 ((Matrix.rectUpperBidiag α β)ᵀ *ᵥ y - Pi.single 0 beta1)‖ := by
  rcases hGK with ⟨hU, -, hb, hAV⟩
  let w : Fin (k + 1) → ℝ := (Matrix.rectUpperBidiag α β)ᵀ *ᵥ y - Pi.single 0 beta1
  have hres : A *ᵥ (V *ᵥ y) - b = U *ᵥ w := by
    rw [Matrix.mulVec_mulVec, hAV, ← Matrix.mulVec_mulVec, ← hb, ← Matrix.mulVec_sub]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hres, norm_sq_toLp_eq_sum_sq, norm_sq_toLp_eq_sum_sq]
  have hdot : ∑ i, (U *ᵥ w) i ^ 2 = (U *ᵥ w) ⬝ᵥ (U *ᵥ w) := Finset.sum_congr rfl fun _ _ ↦ sq _
  have hdotw : ∑ i, w i ^ 2 = w ⬝ᵥ w := Finset.sum_congr rfl fun _ _ ↦ sq _
  rw [hdot, hdotw, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    hU, Matrix.vecMul_one]

/-- Subproblem optimality equivalence: `y` solves the `(k + 1) × k` bidiagonal least-squares
subproblem if and only if `x = V *ᵥ y` minimizes `‖A *ᵥ (V *ᵥ z) - b‖₂` over `range V`. -/
theorem isLeastSquaresSol_bidiag_iff_krylov_min {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α β : Fin k → ℝ} {beta1 : ℝ}
    (hGK : IsGolubKahanUpperBidiag A b U V α β beta1) (y : Fin k → ℝ) :
    (Matrix.rectUpperBidiag α β)ᵀ.IsLeastSquaresSol
        (WithLp.toLp 2 (Pi.single 0 beta1)) (WithLp.toLp 2 y) ↔
      ∀ z : Fin k → ℝ, ‖WithLp.toLp 2 (A *ᵥ (V *ᵥ y) - b)‖ ≤
        ‖WithLp.toLp 2 (A *ᵥ (V *ᵥ z) - b)‖ := by
  rw [Matrix.isLeastSquaresSol_iff]
  refine ⟨fun hy z ↦ ?_, fun hmin z ↦ ?_⟩
  · rw [norm_mulVec_sub_eq_bidiag_of_golubKahan hGK y,
      norm_mulVec_sub_eq_bidiag_of_golubKahan hGK z]
    exact hy (WithLp.toLp 2 z)
  · have hz := hmin z.ofLp
    rwa [norm_mulVec_sub_eq_bidiag_of_golubKahan hGK y,
      norm_mulVec_sub_eq_bidiag_of_golubKahan hGK z.ofLp] at hz

/-- Concrete `3 × 2` positive and negative witnesses for `TEMInversion.IsGolubKahanUpperBidiag`. -/
theorem exists_isGolubKahanUpperBidiag_and_not_fin_three :
    (∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ)
        (U : Matrix (Fin 3) (Fin 3) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
        (α β : Fin 2 → ℝ) (beta1 : ℝ),
      IsGolubKahanUpperBidiag A b U V α β beta1 ∧
      (∀ i, α i ≠ 0) ∧ (∀ i, β i ≠ 0) ∧ beta1 ≠ 0) ∧
    (∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ)
        (U : Matrix (Fin 3) (Fin 3) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ)
        (α β : Fin 2 → ℝ) (beta1 : ℝ),
      ¬ IsGolubKahanUpperBidiag A b U V α β beta1) := by
  let α : Fin 2 → ℝ := ![2, 3]; let β : Fin 2 → ℝ := ![1, 4]
  let A : Matrix (Fin 3) (Fin 2) ℝ := (Matrix.rectUpperBidiag α β)ᵀ
  let b : Fin 3 → ℝ := Pi.single 0 (5 : ℝ)
  have hGK : IsGolubKahanUpperBidiag A b 1 1 α β 5 := by
    rw [isGolubKahanUpperBidiag_iff]
    exact ⟨by simp, by simp, by rw [Matrix.one_mulVec], by simp [A]⟩
  refine ⟨⟨A, b, 1, 1, α, β, 5, hGK,
      fun i ↦ by fin_cases i <;> norm_num [α],
      fun i ↦ by fin_cases i <;> norm_num [β], by norm_num⟩,
    ⟨A, b, 0, 1, α, β, 5, fun h ↦ ?_⟩⟩
  rw [isGolubKahanUpperBidiag_iff] at h
  have h0 := Matrix.ext_iff.mpr h.1 0 0; norm_num at h0

/-- **Matrix-free LSQR operator sufficiency**: an implicit forward/adjoint linear-map pair
`(applyA, applyAT)` matching `A *ᵥ` and `Aᵀ *ᵥ` yields the exact same LSQR residual vector,
Euclidean residual norm, and normal-equation residual vector as the assembled matrix `A`. -/
theorem matrixFree_lsqr_residual_and_normalEq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (applyA : (Fin n → ℝ) → (Fin m → ℝ)) (applyAT : (Fin m → ℝ) → (Fin n → ℝ))
    (hA : ∀ v, applyA v = A *ᵥ v) (hAT : ∀ w, applyAT w = Aᵀ *ᵥ w)
    (x : Fin n → ℝ) (b : Fin m → ℝ) :
    applyA x - b = A *ᵥ x - b ∧
      ‖WithLp.toLp 2 (applyA x - b)‖ = ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ∧
      applyAT (applyA x - b) = (Aᵀ * A) *ᵥ x - Aᵀ *ᵥ b := by
  refine ⟨by rw [hA], by rw [hA], ?_⟩
  rw [hA, hAT, Matrix.mulVec_sub, Matrix.mulVec_mulVec]

/-- Matrix-free forward action of the augmented Gauss–Newton operator using `applyJ`. -/
noncomputable def gnAugApply {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (applyJ : (Fin P → ℝ) → (Fin D → ℝ)) (R : Matrix (Fin P) (Fin P) ℝ) (lam : ℝ)
    (v : Fin P → ℝ) : Fin D ⊕ Fin P → ℝ :=
  Sum.elim (W_d *ᵥ applyJ v) (Real.sqrt lam • (R *ᵥ v))

theorem gnAugApply_def {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (applyJ : (Fin P → ℝ) → (Fin D → ℝ)) (R : Matrix (Fin P) (Fin P) ℝ) (lam : ℝ) (v : Fin P → ℝ) :
    gnAugApply W_d applyJ R lam v = Sum.elim (W_d *ᵥ applyJ v) (Real.sqrt lam • (R *ᵥ v)) := rfl

/-- Matrix-free adjoint action of the augmented Gauss–Newton operator using `applyJT`. -/
noncomputable def gnAugApplyT {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (applyJT : (Fin D → ℝ) → (Fin P → ℝ)) (R : Matrix (Fin P) (Fin P) ℝ) (lam : ℝ)
    (w : Fin D ⊕ Fin P → ℝ) : Fin P → ℝ :=
  applyJT (W_dᵀ *ᵥ (w ∘ Sum.inl)) + Real.sqrt lam • (Rᵀ *ᵥ (w ∘ Sum.inr))

theorem gnAugApplyT_def {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (applyJT : (Fin D → ℝ) → (Fin P → ℝ)) (R : Matrix (Fin P) (Fin P) ℝ) (lam : ℝ)
    (w : Fin D ⊕ Fin P → ℝ) : gnAugApplyT W_d applyJT R lam w =
      applyJT (W_dᵀ *ᵥ (w ∘ Sum.inl)) + Real.sqrt lam • (Rᵀ *ᵥ (w ∘ Sum.inr)) := rfl

/-- Whenever `applyJ` and `applyJT` implement `J *ᵥ` and `Jᵀ *ᵥ`, `gnAugApply` and `gnAugApplyT`
match `gnAugMatrix` and `(gnAugMatrix)ᵀ` and recover the Gauss–Newton normal-equation residual. -/
theorem gnAugApplyT_gnAugApply_sub_eq_normalEq {D P : ℕ} (W_d : Matrix (Fin D) (Fin D) ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {L R : Matrix (Fin P) (Fin P) ℝ} (hR : Rᵀ * R = L)
    (applyJ : (Fin P → ℝ) → (Fin D → ℝ)) (applyJT : (Fin D → ℝ) → (Fin P → ℝ))
    (hJ : ∀ v, applyJ v = J *ᵥ v) (hJT : ∀ w, applyJT w = Jᵀ *ᵥ w)
    (d_val d_obs : Fin D → ℝ) (m_val m_ref δm : Fin P → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ v, gnAugApply W_d applyJ R lam v = gnAugMatrix W_d J R lam *ᵥ v) ∧
    (∀ w, gnAugApplyT W_d applyJT R lam w = (gnAugMatrix W_d J R lam)ᵀ *ᵥ w) ∧
    gnAugApplyT W_d applyJT R lam
        (gnAugApply W_d applyJ R lam δm - gnAugRhs W_d (d_val - d_obs) (m_val - m_ref) R lam) =
      (Jᵀ * (W_dᵀ * W_d) * J + lam • L) *ᵥ δm -
        ((Jᵀ * (W_dᵀ * W_d)) *ᵥ (d_obs - d_val) + lam • (L *ᵥ (m_ref - m_val))) := by
  have hfwd : ∀ v, gnAugApply W_d applyJ R lam v = gnAugMatrix W_d J R lam *ᵥ v := fun v ↦ by
    rw [gnAugApply_def, gnAugMatrix_def, Matrix.fromRows_mulVec, hJ v, Matrix.mulVec_mulVec,
      Matrix.smul_mulVec]
  have hadj : ∀ w, gnAugApplyT W_d applyJT R lam w = (gnAugMatrix W_d J R lam)ᵀ *ᵥ w := fun w ↦ by
    rw [gnAugApplyT_def, gnAugMatrix_def, Matrix.transpose_fromRows, Matrix.fromCols_mulVec, hJT,
      Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.transpose_smul, Matrix.smul_mulVec]
  refine ⟨hfwd, hadj, ?_⟩
  rw [hfwd, hadj, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    gnAugMatrix_transpose_mul_self W_d J hR hlam,
    gnAugMatrix_transpose_mulVec_gnAugRhs W_d J hR d_val d_obs m_val m_ref hlam]

end ConditioningAndLSQR

/-! ### 4. Descent, Armijo backtracking, inexact loss of descent, and quadratic model -/

section LineSearchAndDescent

/-- **Gauss–Newton descent**: if `H` is positive definite, `H *ᵥ δm = -g`, and `g ≠ 0`, then
`δm` is a strict descent direction (`g ⬝ᵥ δm < 0`). -/
theorem gnDescent_lt_zero {P : ℕ} {H : Matrix (Fin P) (Fin P) ℝ} (hH : H.PosDef)
    {g δm : Fin P → ℝ} (hsol : H *ᵥ δm = -g) (hg : g ≠ 0) : g ⬝ᵥ δm < 0 := by
  have hδ : δm ≠ 0 := fun h0 ↦
    hg (by rw [h0, Matrix.mulVec_zero] at hsol; exact neg_eq_zero.mp hsol.symm)
  have hpos : 0 < δm ⬝ᵥ (H *ᵥ δm) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos hδ
  rw [hsol, dotProduct_neg, dotProduct_comm] at hpos; linarith

private lemma hasDerivAt_armijoGap {φ : ℝ → ℝ} {s : ℝ} (hφ : HasDerivAt φ s 0) (c₁ : ℝ) :
    HasDerivAt (fun t ↦ φ t - (φ 0 + c₁ * t * s)) ((1 - c₁) * s) 0 := by
  have hline : HasDerivAt (fun t ↦ φ 0 + c₁ * t * s) (c₁ * s) 0 := by
    have hm : HasDerivAt (fun t : ℝ ↦ (c₁ * s) * t) (c₁ * s) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c₁ * s)
    exact (funext fun t ↦ by ring : (fun t ↦ φ 0 + c₁ * t * s) =
      fun t ↦ φ 0 + (c₁ * s) * t) ▸ hm.const_add (φ 0)
  exact (by ring : s - c₁ * s = (1 - c₁) * s) ▸ hφ.sub hline

/-- **Termination of Armijo halving**: if `φ` has negative slope `s < 0` at `0` and `c₁ < 1`,
then some halving step `(1 / 2 : ℝ) ^ k` satisfies `Optimization.SatisfiesArmijo φ c₁`. -/
theorem exists_armijoHalving_of_hasDerivAt {φ : ℝ → ℝ} {s : ℝ} (c₁ : ℝ)
    (hφ : HasDerivAt φ s 0) (hs : s < 0) (hc₁ : c₁ < 1) :
    ∃ k : ℕ, Optimization.SatisfiesArmijo φ c₁ ((1 / 2 : ℝ) ^ k) := by
  let g : ℝ → ℝ := fun t ↦ φ t - (φ 0 + c₁ * t * s)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * g t < 0 := by
    have hg0 : g 0 = 0 := by simp [g]
    simpa [hg0, zero_add, smul_eq_mul] using
      (hasDerivAt_armijoGap hφ c₁).tendsto_slope_zero_right.eventually
        (gt_mem_nhds (mul_neg_of_pos_of_neg (sub_pos.mpr hc₁) hs))
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  rcases hev with ⟨δ, hδ_pos, hsub⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  have hk_pos : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hslope : ((1 / 2 : ℝ) ^ k)⁻¹ * g ((1 / 2 : ℝ) ^ k) < 0 :=
    hsub ⟨by simpa [Real.dist_eq, abs_of_pos hk_pos] using hk, hk_pos⟩
  have hg_neg : g ((1 / 2 : ℝ) ^ k) < 0 :=
    (mul_neg_iff.mp hslope).elim (fun h ↦ h.2) fun h ↦ by linarith [inv_pos.mpr hk_pos]
  refine ⟨k, ?_⟩
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hφ]
  exact ⟨hk_pos, by dsimp [g] at hg_neg; linarith⟩

/-- Strict objective decrease version of `TEMInversion.exists_armijoHalving_of_hasDerivAt` when
`0 < c₁ < 1`. -/
theorem exists_armijoHalving_lt_zero_of_hasDerivAt {φ : ℝ → ℝ} {s : ℝ} (c₁ : ℝ)
    (hφ : HasDerivAt φ s 0) (hs : s < 0) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1) :
    ∃ k : ℕ, Optimization.SatisfiesArmijo φ c₁ ((1 / 2 : ℝ) ^ k) ∧
      φ ((1 / 2 : ℝ) ^ k) < φ 0 := by
  obtain ⟨k, hk⟩ := exists_armijoHalving_of_hasDerivAt c₁ hφ hs hc₁_lt
  exact ⟨k, hk, hk.lt_zero hc₁_pos (by rwa [hφ.deriv])⟩

/-- **Loss of descent at small step sizes**: if `φ` has positive slope `0 < s` at `0` and
`c₁ < 1`, then there exists `η₀ > 0` such that for all `η ∈ Set.Ioo 0 η₀`, Armijo fails and
`φ 0 < φ η` strictly. (`c₁ < 1` is necessary: if `c₁ ≥ 1`, `φ(η) = s * η` satisfies Armijo.) -/
theorem not_satisfiesArmijo_eventually_of_pos_slope {φ : ℝ → ℝ} {s : ℝ} (c₁ : ℝ)
    (hφ : HasDerivAt φ s 0) (hs : 0 < s) (hc₁ : c₁ < 1) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀, ¬ Optimization.SatisfiesArmijo φ c₁ η ∧ φ 0 < φ η := by
  let g : ℝ → ℝ := fun t ↦ φ t - (φ 0 + c₁ * t * s)
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * g t := by
    have hg0 : g 0 = 0 := by simp [g]
    simpa [hg0, zero_add, smul_eq_mul] using
      (hasDerivAt_armijoGap hφ c₁).tendsto_slope_zero_right.eventually
        (lt_mem_nhds (mul_pos (sub_pos.mpr hc₁) hs))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (φ t - φ 0) := by
    simpa [zero_add, smul_eq_mul] using hφ.tendsto_slope_zero_right.eventually (lt_mem_nhds hs)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev1 hev2
  rcases hev1 with ⟨δ₁, hδ₁, hsub1⟩; rcases hev2 with ⟨δ₂, hδ₂, hsub2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun η hη ↦ ?_⟩
  have hg_pos : 0 < g η := (mul_pos_iff.mp (hsub1 ⟨by
    simpa [Real.dist_eq, abs_of_pos hη.1] using (hη.2.trans_le (min_le_left _ _)), hη.1⟩)).elim
    (fun h ↦ h.2) fun _ ↦ by linarith [inv_pos.mpr hη.1]
  have hφ_pos : 0 < φ η - φ 0 := (mul_pos_iff.mp (hsub2 ⟨by
    simpa [Real.dist_eq, abs_of_pos hη.1] using (hη.2.trans_le (min_le_right _ _)), hη.1⟩)).elim
    (fun h ↦ h.2) fun _ ↦ by linarith [inv_pos.mpr hη.1]
  refine ⟨?_, by linarith⟩
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hφ]
  rintro ⟨_, harm⟩; dsimp [g] at hg_pos; linarith

/-- Concrete `Fin 2` witness illustrating exact Gauss–Newton descent vs inexact-LSQR loss of
descent at small step sizes: `δm_exact` satisfies `g ⬝ᵥ δm_exact < 0` and passes Armijo halving,
whereas `δm_inexact` has small relative normal-equation residual
(`‖H *ᵥ δm_inexact + g‖ < (1 / 10) * ‖g‖`) yet `0 < g ⬝ᵥ δm_inexact`, so Armijo fails and
`invObjective` strictly increases for all sufficiently small `η > 0`. -/
theorem exists_inexact_lsqr_loss_of_descent_fin_two :
    ∃ (W_d : Matrix (Fin 2) (Fin 2) ℝ) (J : Matrix (Fin 2) (Fin 2) ℝ)
        (L : Matrix (Fin 2) (Fin 2) ℝ) (d : (Fin 2 → ℝ) → (Fin 2 → ℝ))
        (d_obs m m_ref δm_exact δm_inexact : Fin 2 → ℝ) (lam : ℝ),
      W_d.PosDef ∧ L.PosDef ∧ 0 < lam ∧
      let H := Jᵀ * (W_dᵀ * W_d) * J + lam • L
      let g := invGradient W_d L J (d m) d_obs m m_ref lam
      g ≠ 0 ∧ H *ᵥ δm_exact = -g ∧ g ⬝ᵥ δm_exact < 0 ∧
      (∃ k : ℕ, Optimization.SatisfiesArmijo
        (fun η ↦ invObjective W_d L d d_obs m_ref lam (m + η • δm_exact))
        (1 / 10000 : ℝ) ((1 / 2 : ℝ) ^ k)) ∧
      ‖WithLp.toLp 2 (H *ᵥ δm_inexact + g)‖ < (1 / 10 : ℝ) * ‖WithLp.toLp 2 g‖ ∧
      0 < g ⬝ᵥ δm_inexact ∧
      ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀,
        ¬ Optimization.SatisfiesArmijo
            (fun η ↦ invObjective W_d L d d_obs m_ref lam (m + η • δm_inexact))
            (1 / 10000 : ℝ) η ∧
          invObjective W_d L d d_obs m_ref lam m <
            invObjective W_d L d d_obs m_ref lam (m + η • δm_inexact) := by
  let W_d : Matrix (Fin 2) (Fin 2) ℝ := 1
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  let d : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ J *ᵥ x
  let d_obs : Fin 2 → ℝ := ![0, -1]; let m : Fin 2 → ℝ := ![0, 0]
  let m_ref : Fin 2 → ℝ := ![-100, 0]; let lam : ℝ := 1 / 10000
  let δm_exact : Fin 2 → ℝ := ![-100, -10000 / 10001]
  let δm_inexact : Fin 2 → ℝ := ![200, -10000 / 10001]
  have hW : W_d.PosDef := Matrix.PosDef.one
  have hL : L.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [L]
  have hlam : 0 < lam := by norm_num [lam]
  refine ⟨W_d, J, L, d, d_obs, m, m_ref, δm_exact, δm_inexact, lam, hW, hL, hlam, ?_⟩
  dsimp only
  let H := Jᵀ * (W_dᵀ * W_d) * J + lam • L
  let g := invGradient W_d L J (d m) d_obs m m_ref lam
  have hm0 : m = 0 := by ext i; fin_cases i <;> rfl
  have hg_val : g = ![1 / 100, 1] := by
    dsimp [g]; rw [invGradient_def, show d m = 0 by dsimp [d]; rw [hm0, Matrix.mulVec_zero]]
    ext i; fin_cases i <;>
      simp [W_d, J, L, d_obs, m, m_ref, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hH_val : H = Matrix.diagonal ![1 / 10000, 10001 / 10000] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, W_d, J, L, lam]; norm_num
  have hg_ne : g ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 1; rw [hg_val] at h1; norm_num at h1
  have hsol : H *ᵥ δm_exact = -g := by
    rw [hH_val, hg_val]; ext i; fin_cases i <;> simp [δm_exact, Matrix.mulVec_diagonal]; norm_num
  have hdesc : g ⬝ᵥ δm_exact < 0 := gnDescent_lt_zero (posDef_gnHessian W_d J hL hlam) hsol hg_ne
  have hline_deriv : ∀ δm : Fin 2 → ℝ,
      HasDerivAt (fun η : ℝ ↦ invObjective W_d L d d_obs m_ref lam (m + η • δm))
        (g ⬝ᵥ δm) 0 := fun δm ↦ by
    let mE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 m
    let δmE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 δm
    have hd_fderiv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (d x.ofLp))
        J.toEuclideanLin.toContinuousLinearMap mE :=
      (J.toEuclideanLin.toContinuousLinearMap).hasFDerivAt
    have hgrad := hasGradientAt_invObjective W_d hL.isHermitian.isSymm J d d_obs m_ref lam hd_fderiv
    have hray : HasDerivAt (fun η : ℝ ↦ mE + η • δmE) δmE 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δmE).const_add mE
    have hcomp := (show HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
        invObjective W_d L d d_obs m_ref lam x.ofLp)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (WithLp.toLp 2 (invGradient W_d L J (d mE.ofLp) d_obs mE.ofLp m_ref lam)))
        (mE + (0 : ℝ) • δmE) by simpa using hgrad.hasFDerivAt).comp_hasDerivAt 0 hray
    rw [dotProduct_comm]
    simpa [Function.comp_def, mE, δmE, g, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      dotProduct] using hcomp
  obtain ⟨k, hk⟩ :=
    exists_armijoHalving_of_hasDerivAt (1 / 10000 : ℝ) (hline_deriv δm_exact) hdesc (by norm_num)
  have hres_small : ‖WithLp.toLp 2 (H *ᵥ δm_inexact + g)‖ < (1 / 10 : ℝ) * ‖WithLp.toLp 2 g‖ := by
    have hvec : H *ᵥ δm_inexact + g = ![3 / 100, 0] := by
      rw [hH_val, hg_val]; ext i; fin_cases i <;> simp [δm_inexact, Matrix.mulVec_diagonal]
      norm_num
    rw [hvec, hg_val]
    refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, norm_sq_toLp_eq_sum_sq, norm_sq_toLp_eq_sum_sq, Fin.sum_univ_two,
      Fin.sum_univ_two]; norm_num
  have hpos_slope : 0 < g ⬝ᵥ δm_inexact := by
    rw [hg_val, dotProduct, Fin.sum_univ_two]; norm_num [δm_inexact]
  obtain ⟨η₀, hη₀, hfail⟩ := not_satisfiesArmijo_eventually_of_pos_slope (1 / 10000 : ℝ)
    (hline_deriv δm_inexact) hpos_slope (by norm_num)
  refine ⟨hg_ne, hsol, hdesc, ⟨k, hk⟩, hres_small, hpos_slope, η₀, hη₀, fun η hη ↦ ?_⟩
  simpa only [zero_smul, add_zero] using hfail η hη

/-- Heuristic step size from the 1-D interpolating quadratic matching `(φ(0), φ'(0), φ(η₁))`:
$-(\mathrm{df0} \cdot \eta_1^2) / (2 (f_1 - f_0 - \mathrm{df0} \cdot \eta_1))$. -/
noncomputable def quadModelStep (f0 df0 f1 η1 : ℝ) : ℝ :=
  -(df0 * η1 ^ 2) / (2 * (f1 - f0 - df0 * η1))

theorem quadModelStep_def (f0 df0 f1 η1 : ℝ) :
    quadModelStep f0 df0 f1 η1 = -(df0 * η1 ^ 2) / (2 * (f1 - f0 - df0 * η1)) := rfl

/-- The 1-D quadratic model interpolating `q(0) = f0`, `q'(0) = df0`, and `q(η1) = f1`. -/
noncomputable def quadInterpModel (f0 df0 f1 η1 η : ℝ) : ℝ :=
  f0 + df0 * η + ((f1 - f0 - df0 * η1) / η1 ^ 2) * η ^ 2

theorem quadInterpModel_def (f0 df0 f1 η1 η : ℝ) :
    quadInterpModel f0 df0 f1 η1 η = f0 + df0 * η + ((f1 - f0 - df0 * η1) / η1 ^ 2) * η ^ 2 :=
  rfl

@[simp, grind =]
theorem quadInterpModel_zero (f0 df0 f1 η1 : ℝ) : quadInterpModel f0 df0 f1 η1 0 = f0 := by
  simp [quadInterpModel_def]

/-- Interpolation of `f1` at `η = η1` when `η1 ≠ 0`. -/
theorem quadInterpModel_at_step {f0 df0 f1 η1 : ℝ} (hη : η1 ≠ 0) :
    quadInterpModel f0 df0 f1 η1 η1 = f1 := by
  rw [quadInterpModel_def]; field_simp [hη]; ring

private lemma hasDerivAt_quadInterpModel (f0 df0 f1 η1 η : ℝ) :
    HasDerivAt (quadInterpModel f0 df0 f1 η1)
      (df0 + 2 * ((f1 - f0 - df0 * η1) / η1 ^ 2) * η) η := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f0 + df0 * t) df0 η := by
    simpa using ((hasDerivAt_id η).const_mul df0).const_add f0
  have h2 : HasDerivAt (fun t : ℝ ↦ ((f1 - f0 - df0 * η1) / η1 ^ 2) * t ^ 2)
      (2 * ((f1 - f0 - df0 * η1) / η1 ^ 2) * η) η := by
    have hsq := ((hasDerivAt_id' η).fun_pow 2).const_mul ((f1 - f0 - df0 * η1) / η1 ^ 2)
    exact (by ring : ((f1 - f0 - df0 * η1) / η1 ^ 2) * (((2 : ℕ) : ℝ) * η ^ (2 - 1) * 1) =
      2 * ((f1 - f0 - df0 * η1) / η1 ^ 2) * η) ▸ hsq
  exact h1.add h2

/-- Interpolation of the slope `df0` at `η = 0`. -/
theorem hasDerivAt_quadInterpModel_zero (f0 df0 f1 η1 : ℝ) :
    HasDerivAt (quadInterpModel f0 df0 f1 η1) df0 0 := by
  simpa using hasDerivAt_quadInterpModel f0 df0 f1 η1 0

/-- Exact stationarity (`HasDerivAt ... 0`) of `TEMInversion.quadInterpModel` at
`TEMInversion.quadModelStep`. -/
theorem hasDerivAt_quadInterpModel_quadModelStep {f0 df0 f1 η1 : ℝ} (hη : η1 ≠ 0)
    (hcurv : f1 - f0 - df0 * η1 ≠ 0) :
    HasDerivAt (quadInterpModel f0 df0 f1 η1) 0 (quadModelStep f0 df0 f1 η1) := by
  have hd := hasDerivAt_quadInterpModel f0 df0 f1 η1 (quadModelStep f0 df0 f1 η1)
  have h0 : df0 + 2 * ((f1 - f0 - df0 * η1) / η1 ^ 2) * quadModelStep f0 df0 f1 η1 = 0 := by
    rw [quadModelStep_def]; field_simp [hη, hcurv]; ring
  rwa [h0] at hd

private lemma quadInterpModel_sub_quadModelStep {f0 df0 f1 η1 : ℝ} (hη : η1 ≠ 0)
    (hcurv : f1 - f0 - df0 * η1 ≠ 0) (η : ℝ) :
    quadInterpModel f0 df0 f1 η1 η -
        quadInterpModel f0 df0 f1 η1 (quadModelStep f0 df0 f1 η1) =
      ((f1 - f0 - df0 * η1) / η1 ^ 2) * (η - quadModelStep f0 df0 f1 η1) ^ 2 := by
  rw [quadInterpModel_def, quadInterpModel_def, quadModelStep_def]; field_simp [hη, hcurv]; ring

/-- Global minimizer inequality for `TEMInversion.quadInterpModel` at `TEMInversion.quadModelStep`
when `η1 ≠ 0` and `0 < f1 - f0 - df0 * η1`. -/
theorem quadInterpModel_quadModelStep_le {f0 df0 f1 η1 : ℝ} (hη : η1 ≠ 0)
    (hcurv : 0 < f1 - f0 - df0 * η1) (η : ℝ) :
    quadInterpModel f0 df0 f1 η1 (quadModelStep f0 df0 f1 η1) ≤
      quadInterpModel f0 df0 f1 η1 η := by
  have ha : 0 < (f1 - f0 - df0 * η1) / η1 ^ 2 := div_pos hcurv (sq_pos_iff.mpr hη)
  have hdiff := quadInterpModel_sub_quadModelStep hη hcurv.ne' η
  linarith [mul_nonneg ha.le (sq_nonneg (η - quadModelStep f0 df0 f1 η1))]

/-- Unique global minimizer characterization of `TEMInversion.quadModelStep` for
`TEMInversion.quadInterpModel` when `η1 ≠ 0` and `0 < f1 - f0 - df0 * η1`. -/
theorem quadInterpModel_eq_quadModelStep_iff {f0 df0 f1 η1 : ℝ} (hη : η1 ≠ 0)
    (hcurv : 0 < f1 - f0 - df0 * η1) (η : ℝ) :
    quadInterpModel f0 df0 f1 η1 η =
        quadInterpModel f0 df0 f1 η1 (quadModelStep f0 df0 f1 η1) ↔
      η = quadModelStep f0 df0 f1 η1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have ha : 0 < (f1 - f0 - df0 * η1) / η1 ^ 2 := div_pos hcurv (sq_pos_iff.mpr hη)
  have hdiff := quadInterpModel_sub_quadModelStep hη hcurv.ne' η
  rw [heq, sub_self] at hdiff
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hdiff.symm).resolve_left ha.ne'))

/-- When Armijo fails at `η1 > 0` for a descent direction (`df0 < 0`) and `c₁ ≤ 1`,
`TEMInversion.quadModelStep` is strictly positive. -/
theorem quadModelStep_pos_of_not_satisfiesArmijo {φ : ℝ → ℝ} {df0 c₁ η1 : ℝ}
    (hφ : HasDerivAt φ df0 0) (hdf0 : df0 < 0) (hc₁ : c₁ ≤ 1) (hη1 : 0 < η1)
    (hfail : ¬ Optimization.SatisfiesArmijo φ c₁ η1) :
    0 < quadModelStep (φ 0) df0 (φ η1) η1 := by
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hφ, not_and, not_le] at hfail
  have hgt : φ 0 + c₁ * η1 * df0 < φ η1 := hfail hη1
  have hle : df0 * η1 ≤ c₁ * η1 * df0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc₁) (neg_nonneg.mpr (mul_neg_of_pos_of_neg hη1 hdf0).le)]
  rw [quadModelStep_def]
  exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos hdf0 (sq_pos_of_pos hη1)))
    (mul_pos two_pos (by linarith))

/-- When additionally `c₁ ≤ 1 / 2` (in particular for `c₁ = 10⁻⁴`), failing Armijo at `η1 > 0`
guarantees `quadModelStep (φ 0) df0 (φ η1) η1 < η1`. -/
theorem quadModelStep_lt_of_not_satisfiesArmijo {φ : ℝ → ℝ} {df0 c₁ η1 : ℝ}
    (hφ : HasDerivAt φ df0 0) (hdf0 : df0 < 0) (hc₁ : c₁ ≤ 1 / 2) (hη1 : 0 < η1)
    (hfail : ¬ Optimization.SatisfiesArmijo φ c₁ η1) :
    quadModelStep (φ 0) df0 (φ η1) η1 < η1 := by
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hφ, not_and, not_le] at hfail
  have hgt : φ 0 + c₁ * η1 * df0 < φ η1 := hfail hη1
  have hle : (1 / 2 : ℝ) * η1 * df0 ≤ c₁ * η1 * df0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc₁) (neg_nonneg.mpr (mul_neg_of_pos_of_neg hη1 hdf0).le)]
  have hcurv : -(df0 * η1) < 2 * (φ η1 - φ 0 - df0 * η1) := by linarith
  rw [quadModelStep_def, div_lt_iff₀ (lt_trans (neg_pos.mpr (mul_neg_of_pos_of_neg hη1 hdf0))
    (by linarith))]
  nlinarith [hη1]

end LineSearchAndDescent

end TEMInversion
