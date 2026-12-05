module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Alberto Padoan, Ivan
   Markovsky, Florian Dörfler, "Gaussian behaviors and stochastic data-driven control",
   arXiv:2607.15949 (v1), https://arxiv.org/abs/2607.15949. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2607_15949.BehavioralControlPrelims

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Control Under Aleatoric and Epistemic Uncertainty

This module formalizes Section 6 ("Control under aleatoric and epistemic uncertainty") and the
mean-squared-error stochastic MPC (MSM-SMPC) objective from Subsection 7.1 of András Sasfi,
Alberto Padoan, Ivan Markovsky, and Florian Dörfler, *"Gaussian behaviors and stochastic
data-driven control"* (`arXiv:2607.15949v1`), under standard Lean axioms:

1. **Uncertainty ellipsoid**: `weightedSqNormSum`, `uncertaintyEllipsoid`,
   `mem_uncertaintyEllipsoid_iff`, `center_mem_uncertaintyEllipsoid`,
   `convex_uncertaintyEllipsoid`.
2. **Robust control**: `posDef_smul_inv_sub_of_opNorm_lt`, `inv_sub_inv_smul_eq_woodbury`,
   `posDef_inv_sub_inv_smul_of_opNorm_lt`, `weightedSqNorm_sub_smul_inv_eq`,
   `robustSurrogateCost`, `predictiveControlCost_le_robustSurrogateCost`,
   `sSup_predictiveControlCost_le_robustSurrogateCost`, `strictConvexOn_robustSurrogateCost`,
   `convexOn_robustSurrogateCost_lambda`, `measureReal_predictiveControlCost_le_of_ellipsoid_bound`.
3. **Optimistic control & DeePC equivalence**: `optimisticObjective`, `IsOptimisticMinimizer`,
   `deepcMinNormGenerator`, `isDeePCFeasible_deepcMinNormGenerator`,
   `deepcProjReg_minNormGenerator_eq`, `deepcProjReg_minNormGenerator_le`,
   `isDeePCMinimizer_univ_iff_isOptimisticMinimizer`, `counterexample_deepc_eqv_two_div_D`.
4. **MSM-SMPC objective**: `msmSmpcObjective`, `msmSmpcObjective_eq_add_mul_trace`,
   `convexOn_msmSmpcObjective`.

## Source correspondence (`main.tex`)

- Section 6 (uncertainty ellipsoid): `uncertaintyEllipsoid`,
  `mem_uncertaintyEllipsoid_iff`, `center_mem_uncertaintyEllipsoid`, `convex_uncertaintyEllipsoid`.
- Subsection 6.1 (robust control and Theorem 2):
  `posDef_smul_inv_sub_of_opNorm_lt`, `posDef_inv_sub_inv_smul_of_opNorm_lt`,
  `inv_sub_inv_smul_eq_woodbury`, `weightedSqNorm_sub_smul_inv_eq`, `robustSurrogateCost`,
  `predictiveControlCost_le_robustSurrogateCost`, `strictConvexOn_robustSurrogateCost`,
  `convexOn_robustSurrogateCost_lambda`, `measureReal_predictiveControlCost_le_of_ellipsoid_bound`.
- Subsection 6.2 (optimistic control and Theorem 3): `optimisticObjective`,
  `IsOptimisticMinimizer`, `deepcMinNormGenerator`, `deepcProjReg_minNormGenerator_le`,
  `deepcProjReg_minNormGenerator_eq`, `isDeePCMinimizer_univ_iff_isOptimisticMinimizer`,
  `counterexample_deepc_eqv_two_div_D`.
- Subsection 7.1 (lines 1023--1030): `msmSmpcObjective`, `msmSmpcObjective_eq_add_mul_trace`,
  `convexOn_msmSmpcObjective`.

## Formalization notes

In Subsection 6.2 (Theorem 3, `main.tex` line 951), the scaling factor relating the
Lagrange multiplier $\lambda$ in the relaxed optimistic problem to the DeePC regularization weight
$\lambda_g$ is stated as $\lambda = \lambda_g \frac{2}{D}$. Because
$\hat{\Sigma}^{\mathrm{p}} = \frac{1}{D} Y_{\mathrm{f}} P_\perp Y_{\mathrm{f}}^\top$ without a
factor of $2$, the minimum-norm DeePC regularizer value is
$\frac{1}{D} \|y_{\mathrm{f}} - \hat{M}[w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top]^\top\|_
{(\hat{\Sigma}^{\mathrm{p}})^{-1}}^2$, yielding $\lambda = \lambda_g / D$
(`isDeePCMinimizer_univ_iff_isOptimisticMinimizer`). A concrete counterexample for $D = 2$ and
$\lambda_g = 1$ is proved in `counterexample_deepc_eqv_two_div_D`.
-/

@[expose] public section

namespace Papers.arxiv_2607_15949

open Matrix
open scoped InnerProductSpace MatrixOrder

private lemma toEuclideanLin_mul_self {L M K : ℕ}
    (A : Matrix (Fin L) (Fin M) ℝ) (B : Matrix (Fin M) (Fin K) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul (EuclideanSpace.basisFun (Fin K) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin M) ℝ).toBasis (EuclideanSpace.basisFun (Fin L) ℝ).toBasis A B

private lemma affine_sub_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₁ x₂ r : E) {a b : ℝ} (hab : a + b = 1) :
    a • x₁ + b • x₂ - r = a • (x₁ - r) + b • (x₂ - r) := by
  rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]

private lemma sumEquivProd_symm_comb {nIni mTf : ℕ}
    (wi : EuclideanSpace ℝ (Fin nIni)) (u₁ u₂ : EuclideanSpace ℝ (Fin mTf))
    {a b : ℝ} (hab : a + b = 1) :
    (EuclideanSpace.sumEquivProd).symm (wi, a • u₁ + b • u₂) =
      a • (EuclideanSpace.sumEquivProd).symm (wi, u₁) +
        b • (EuclideanSpace.sumEquivProd).symm (wi, u₂) := by
  apply EuclideanSpace.sumEquivProd.injective
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_add, map_smul, Prod.smul_mk,
    Prod.mk_add_mk]
  refine Prod.ext ?_ rfl
  calc wi = (a + b) • wi := by rw [hab, one_smul]
    _ = a • wi + b • wi := add_smul a b wi

private lemma sumEquivProd_symm_ofLp {nIni mTf : ℕ}
    (wi : EuclideanSpace ℝ (Fin nIni)) (uf : EuclideanSpace ℝ (Fin mTf)) :
    ((EuclideanSpace.sumEquivProd).symm (wi, uf)).ofLp = Sum.elim wi.ofLp uf.ofLp := by
  ext (i | j)
  · exact congrFun (congrArg WithLp.ofLp
      (congrArg Prod.fst (EuclideanSpace.sumEquivProd.apply_symm_apply (wi, uf)))) i
  · exact congrFun (congrArg WithLp.ofLp
      (congrArg Prod.snd (EuclideanSpace.sumEquivProd.apply_symm_apply (wi, uf)))) j

/-! ### 1. Uncertainty Ellipsoid -/

section WeightedSqNormSum

variable {n₁ n₂ : ℕ}

/-- Weighted squared semi-norm $\|z\|_P^2 = z^\top P z$ on block-sum Euclidean space. -/
noncomputable def weightedSqNormSum
    (P : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (z : EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂)) : ℝ := ⟪z, P.toEuclideanLin z⟫_ℝ

/-- Definitional unfolding of `weightedSqNormSum`. -/
theorem weightedSqNormSum_def
    (P : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ)
    (z : EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂)) :
    weightedSqNormSum P z = ⟪z, P.toEuclideanLin z⟫_ℝ := rfl

/-- Nonnegativity of `weightedSqNormSum` for positive semi-definite $P \succeq 0$. -/
theorem weightedSqNormSum_nonneg
    {P : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hP : P.PosSemidef)
    (z : EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂)) : 0 ≤ weightedSqNormSum P z := by
  rw [weightedSqNormSum_def, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  have h := hP.dotProduct_mulVec_nonneg z.ofLp
  rw [star_trivial, dotProduct] at h
  exact h.trans_eq (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Convexity of $z \mapsto \|z\|_P^2$ on $\mathbb{R}^{n_1 + n_2}$ for $P \succeq 0$. -/
theorem convexOn_weightedSqNormSum
    {P : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ} (hP : P.PosSemidef) :
    ConvexOn ℝ Set.univ (weightedSqNormSum P) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm : P.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  have hnonneg : 0 ≤ a * b * weightedSqNormSum P (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (weightedSqNormSum_nonneg hP _)
  have hid : a * weightedSqNormSum P x + b * weightedSqNormSum P y -
      weightedSqNormSum P (a • x + b • y) = a * b * weightedSqNormSum P (x - y) := by
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab; subst hb_eq
    have hxy : ⟪y, P.toEuclideanLin x⟫_ℝ = ⟪x, P.toEuclideanLin y⟫_ℝ :=
      (real_inner_comm _ _).trans (hsymm x y)
    simp only [weightedSqNormSum_def, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [hxy]; ring
  simp only [smul_eq_mul]; linarith

end WeightedSqNormSum

section UncertaintyEllipsoid

variable {nIni mTf pTf : ℕ}
  (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ)
  (Spred : Matrix (Fin pTf) (Fin pTf) ℝ)
  (P : Matrix (Fin nIni ⊕ Fin mTf) (Fin nIni ⊕ Fin mTf) ℝ)

/-- Uncertainty ellipsoid $\mathcal{M}_\epsilon(u_{\mathrm{f}}, w_{\mathrm{ini}})$ around the
predicted future output $\hat{M}[w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top]^\top$. -/
noncomputable def uncertaintyEllipsoid
    (r : ℝ) (uf : EuclideanSpace ℝ (Fin mTf)) (wi : EuclideanSpace ℝ (Fin nIni)) :
    Set (EuclideanSpace ℝ (Fin pTf)) :=
  {y | weightedSqNorm Spred⁻¹
      (y - Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf))) ≤
    (1 + weightedSqNormSum P ((EuclideanSpace.sumEquivProd).symm (wi, uf))) * r}

/-- Definitional unfolding of `uncertaintyEllipsoid`. -/
theorem uncertaintyEllipsoid_def
    (r : ℝ) (uf : EuclideanSpace ℝ (Fin mTf)) (wi : EuclideanSpace ℝ (Fin nIni)) :
    uncertaintyEllipsoid Mhat Spred P r uf wi =
      {y | weightedSqNorm Spred⁻¹
          (y - Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf))) ≤
        (1 + weightedSqNormSum P ((EuclideanSpace.sumEquivProd).symm (wi, uf))) * r} := rfl

/-- Membership characterization for `uncertaintyEllipsoid`. -/
@[simp, grind =] lemma mem_uncertaintyEllipsoid_iff
    (r : ℝ) (uf : EuclideanSpace ℝ (Fin mTf)) (wi : EuclideanSpace ℝ (Fin nIni))
    (y : EuclideanSpace ℝ (Fin pTf)) :
    y ∈ uncertaintyEllipsoid Mhat Spred P r uf wi ↔
      weightedSqNorm Spred⁻¹
        (y - Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf))) ≤
      (1 + weightedSqNormSum P ((EuclideanSpace.sumEquivProd).symm (wi, uf))) * r := Iff.rfl

/-- The predicted mean $\hat{M}[w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top]^\top$ belongs to
`uncertaintyEllipsoid` whenever $r \ge 0$ and $P \succeq 0$. -/
theorem center_mem_uncertaintyEllipsoid (hP : P.PosSemidef) {r : ℝ} (hr : 0 ≤ r)
    (uf : EuclideanSpace ℝ (Fin mTf)) (wi : EuclideanSpace ℝ (Fin nIni)) :
    Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf)) ∈
      uncertaintyEllipsoid Mhat Spred P r uf wi := by
  rw [mem_uncertaintyEllipsoid_iff, sub_self, weightedSqNorm_zero_right]
  have h1 : 0 ≤ 1 + weightedSqNormSum P ((EuclideanSpace.sumEquivProd).symm (wi, uf)) := by
    linarith [weightedSqNormSum_nonneg hP ((EuclideanSpace.sumEquivProd).symm (wi, uf))]
  exact mul_nonneg h1 hr

/-- Convexity of `uncertaintyEllipsoid` when $\hat{\Sigma}^{\mathrm{p}} \succ 0$. -/
theorem convex_uncertaintyEllipsoid (hS : Spred.PosDef)
    (r : ℝ) (uf : EuclideanSpace ℝ (Fin mTf)) (wi : EuclideanSpace ℝ (Fin nIni)) :
    Convex ℝ (uncertaintyEllipsoid Mhat Spred P r uf wi) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_uncertaintyEllipsoid_iff] at hy₁ hy₂ ⊢
  set mu := Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf))
  set rad := (1 + weightedSqNormSum P ((EuclideanSpace.sumEquivProd).symm (wi, uf))) * r
  rw [affine_sub_comb y₁ y₂ mu hab]
  have hcvx := (convexOn_weightedSqNorm Spred⁻¹ hS.posSemidef.inv).2
    (Set.mem_univ (y₁ - mu)) (Set.mem_univ (y₂ - mu)) ha hb hab
  simp only [smul_eq_mul] at hcvx
  calc weightedSqNorm Spred⁻¹ (a • (y₁ - mu) + b • (y₂ - mu))
      ≤ a * weightedSqNorm Spred⁻¹ (y₁ - mu) + b * weightedSqNorm Spred⁻¹ (y₂ - mu) := hcvx
    _ ≤ a * rad + b * rad :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
    _ = rad := by rw [← add_mul, hab, one_mul]

end UncertaintyEllipsoid

/-! ### 2. Spectral-Norm Positivity, Woodbury Identity, and Completion of Squares -/

section MatrixAlgebra

variable {N : ℕ} {Q S : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) (hS : S.PosDef)
include hQ hS

/-- When $Q \succ 0$, $S \succ 0$, and $\lambda > \|Q S\|_2$, the matrix $\lambda S^{-1} - Q$
is positive definite. -/
theorem posDef_smul_inv_sub_of_opNorm_lt
    {lam : ℝ} (hlam : ‖toEuclideanCLM.toFun (Q * S)‖ < lam) : (lam • S⁻¹ - Q).PosDef := by
  let Ssqrt : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt S
  have hSsqrt_herm : Ssqrt.IsHermitian := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hSsqrt_mul : Ssqrt * Ssqrt = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hS_unit : IsUnit S := hS.posSemidef.posDef_iff_isUnit.mp hS
  have hQ_unit : IsUnit Q := hQ.posSemidef.posDef_iff_isUnit.mp hQ
  have hSsqrt_unit : IsUnit Ssqrt := isUnit_of_mul_isUnit_left (hSsqrt_mul.symm ▸ hS_unit)
  let M : Matrix (Fin N) (Fin N) ℝ := Ssqrt * Q * Ssqrt
  have hM_herm : M.IsHermitian := by
    dsimp only [M]
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, hSsqrt_herm.eq,
      hQ.isHermitian.eq, Matrix.mul_assoc]
  let H₀ : Matrix (Fin N) (Fin N) ℝ := lam • 1 - M
  have hH₀_herm : H₀.IsHermitian := (isHermitian_one.smul (star_trivial lam)).sub hM_herm
  have hH₀_pos : H₀.PosDef := by
    rw [hH₀_herm.posDef_iff_eigenvalues_pos]; intro i
    let v : EuclideanSpace ℝ (Fin N) := hH₀_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hH₀_herm.eigenvectorBasis.orthonormal.1 i
    have hv_eig : H₀ *ᵥ v.ofLp = (hH₀_herm.eigenvalues i) • v.ofLp :=
      hH₀_herm.mulVec_eigenvectorBasis i
    have hM_eig : M *ᵥ v.ofLp = (lam - hH₀_herm.eigenvalues i) • v.ofLp := by
      have hH₀_mul : H₀ *ᵥ v.ofLp = lam • v.ofLp - M *ᵥ v.ofLp := by
        simp only [H₀, sub_mulVec, smul_mulVec, one_mulVec]
      rw [hH₀_mul] at hv_eig; ext k; have hk := congrFun hv_eig k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢; linarith
    let z : EuclideanSpace ℝ (Fin N) := (Q * Ssqrt).toEuclideanLin v
    have hz_ne : z ≠ 0 := by
      intro hz0; have hz0' : (Q * Ssqrt) *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hz0
      rcases (hQ_unit.mul hSsqrt_unit).exists_left_inv with ⟨L, hL⟩
      have hv0' : v.ofLp = 0 := by
        calc v.ofLp = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ v.ofLp := (one_mulVec _).symm
          _ = (L * (Q * Ssqrt)) *ᵥ v.ofLp := by rw [hL]
          _ = L *ᵥ ((Q * Ssqrt) *ᵥ v.ofLp) := (mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hz0', mulVec_zero]
      have hv0 : v = 0 := WithLp.ofLp_injective 2 hv0'
      rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm
    have hQS_z : toEuclideanCLM.toFun (Q * S) z = (lam - hH₀_herm.eigenvalues i) • z := by
      ext k
      have hmat : (Q * S) * (Q * Ssqrt) = (Q * Ssqrt) * M := by
        calc (Q * S) * (Q * Ssqrt) = Q * (Ssqrt * Ssqrt) * (Q * Ssqrt) := by rw [hSsqrt_mul]
          _ = (Q * Ssqrt) * (Ssqrt * Q * Ssqrt) := by simp only [Matrix.mul_assoc]
      have hvec : (Q * S) *ᵥ ((Q * Ssqrt) *ᵥ v.ofLp) =
          (lam - hH₀_herm.eigenvalues i) • ((Q * Ssqrt) *ᵥ v.ofLp) := by
        rw [mulVec_mulVec, hmat, ← mulVec_mulVec, hM_eig, mulVec_smul]
      exact congrFun hvec k
    have hbound : |lam - hH₀_herm.eigenvalues i| * ‖z‖ ≤ ‖toEuclideanCLM.toFun (Q * S)‖ * ‖z‖ := by
      calc |lam - hH₀_herm.eigenvalues i| * ‖z‖
          = ‖(lam - hH₀_herm.eigenvalues i) • z‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖toEuclideanCLM.toFun (Q * S) z‖ := by rw [hQS_z]
        _ ≤ ‖toEuclideanCLM.toFun (Q * S)‖ * ‖z‖ := (toEuclideanCLM.toFun (Q * S)).le_opNorm z
    have hle : lam - hH₀_herm.eigenvalues i ≤ ‖toEuclideanCLM.toFun (Q * S)‖ :=
      (le_abs_self _).trans (le_of_mul_le_mul_right hbound (norm_pos_iff.mpr hz_ne))
    linarith
  have hSsqrt_det : IsUnit Ssqrt.det := (isUnit_iff_isUnit_det _).mp hSsqrt_unit
  have hSsqrt_inv_unit : IsUnit Ssqrt⁻¹ :=
    (isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det Ssqrt hSsqrt_det)
  have hconj : lam • S⁻¹ - Q = star Ssqrt⁻¹ * H₀ * Ssqrt⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, hSsqrt_herm.inv.eq]
    simp only [H₀, M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    congr 1
    · congr 1; rw [← hSsqrt_mul, Matrix.mul_inv_rev]
    · exact (calc Ssqrt⁻¹ * (Ssqrt * Q * Ssqrt) * Ssqrt⁻¹
          = (Ssqrt⁻¹ * Ssqrt) * (Q * (Ssqrt * Ssqrt⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = Q := by
            rw [nonsing_inv_mul Ssqrt hSsqrt_det, mul_nonsing_inv Ssqrt hSsqrt_det,
              Matrix.one_mul, Matrix.mul_one]).symm
  rw [hconj]; exact (hSsqrt_inv_unit.posDef_star_left_conjugate_iff).mpr hH₀_pos

/-- Woodbury matrix inverse identity
$(Q^{-1} - \lambda^{-1} S)^{-1} = Q + Q (\lambda S^{-1} - Q)^{-1} Q$. -/
theorem inv_sub_inv_smul_eq_woodbury
    {lam : ℝ} (hlam : ‖toEuclideanCLM.toFun (Q * S)‖ < lam) :
    (Q⁻¹ - lam⁻¹ • S)⁻¹ = Q + Q * (lam • S⁻¹ - Q)⁻¹ * Q := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt (norm_nonneg _) hlam
  let H : Matrix (Fin N) (Fin N) ℝ := lam • S⁻¹ - Q
  have hH : H.PosDef := posDef_smul_inv_sub_of_opNorm_lt hQ hS hlam
  have hQ_det : IsUnit Q.det := hQ.det_pos.ne'.isUnit
  have hS_det : IsUnit S.det := hS.det_pos.ne'.isUnit
  have hH_det : IsUnit H.det := hH.det_pos.ne'.isUnit
  have hSQ : 1 - lam⁻¹ • (S * Q) = lam⁻¹ • (S * H) := by
    calc 1 - lam⁻¹ • (S * Q)
        = (lam⁻¹ * lam) • (S * S⁻¹) - lam⁻¹ • (S * Q) := by
            rw [inv_mul_cancel₀ hlam_pos.ne', mul_nonsing_inv S hS_det, one_smul]
      _ = lam⁻¹ • (S * (lam • S⁻¹ - Q)) := by
            rw [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul]
  have hleft : (Q⁻¹ - lam⁻¹ • S) * Q = 1 - lam⁻¹ • (S * Q) := by
    rw [Matrix.sub_mul, nonsing_inv_mul Q hQ_det, Matrix.smul_mul]
  refine Matrix.inv_eq_right_inv ?_
  calc (Q⁻¹ - lam⁻¹ • S) * (Q + Q * H⁻¹ * Q)
      = (Q⁻¹ - lam⁻¹ • S) * Q + ((Q⁻¹ - lam⁻¹ • S) * Q) * H⁻¹ * Q := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = (1 - lam⁻¹ • (S * Q)) + (1 - lam⁻¹ • (S * Q)) * H⁻¹ * Q := by rw [hleft]
    _ = lam⁻¹ • (S * H) + lam⁻¹ • (S * (H * H⁻¹)) * Q := by
          rw [hSQ]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = lam⁻¹ • (S * (H + Q)) := by
          rw [mul_nonsing_inv H hH_det, Matrix.mul_one, ← Matrix.smul_mul, ← Matrix.mul_add,
            Matrix.smul_mul]
    _ = (lam⁻¹ * lam) • (S * S⁻¹) := by
          rw [show H + Q = lam • S⁻¹ from sub_add_cancel _ _, Matrix.mul_smul, smul_smul]
    _ = 1 := by rw [inv_mul_cancel₀ hlam_pos.ne', mul_nonsing_inv S hS_det, one_smul]

/-- Positive definiteness of $Q^{-1} - \lambda^{-1} S$ when $Q \succ 0$, $S \succ 0$, and
$\lambda > \|Q S\|_2$. -/
theorem posDef_inv_sub_inv_smul_of_opNorm_lt
    {lam : ℝ} (hlam : ‖toEuclideanCLM.toFun (Q * S)‖ < lam) : (Q⁻¹ - lam⁻¹ • S).PosDef := by
  rw [← Matrix.posDef_inv_iff, inv_sub_inv_smul_eq_woodbury hQ hS hlam]
  have hH : (lam • S⁻¹ - Q).PosDef := posDef_smul_inv_sub_of_opNorm_lt hQ hS hlam
  have hQ_unit : IsUnit Q := hQ.posSemidef.posDef_iff_isUnit.mp hQ
  have hterm : (Q * (lam • S⁻¹ - Q)⁻¹ * Q).PosDef := by
    have h1 : (star Q * (lam • S⁻¹ - Q)⁻¹ * Q).PosDef :=
      (hQ_unit.posDef_star_left_conjugate_iff).mpr (Matrix.posDef_inv_iff.mpr hH)
    rwa [show star Q = Q from hQ.isHermitian.eq] at h1
  exact hQ.add hterm

/-- Exact Lagrange dual completion-of-squares identity
$\|y - y_{\mathrm{ref}}\|_Q^2 - \lambda \|y - \mu\|_{S^{-1}}^2 =
-\|y - y^\star\|_H^2 + \|\mu - y_{\mathrm{ref}}\|_{(Q^{-1} - \lambda^{-1} S)^{-1}}^2$
for $H = \lambda S^{-1} - Q$. -/
theorem weightedSqNorm_sub_smul_inv_eq
    {lam : ℝ} (hlam : ‖toEuclideanCLM.toFun (Q * S)‖ < lam) (y yr mu : EuclideanSpace ℝ (Fin N)) :
    let H := lam • S⁻¹ - Q
    let yStar := H⁻¹.toEuclideanLin ((lam • S⁻¹).toEuclideanLin mu - Q.toEuclideanLin yr)
    weightedSqNorm Q (y - yr) - lam * weightedSqNorm S⁻¹ (y - mu) =
      - weightedSqNorm H (y - yStar) + weightedSqNorm (Q⁻¹ - lam⁻¹ • S)⁻¹ (mu - yr) := by
  intro H yStar
  have hH : H.PosDef := posDef_smul_inv_sub_of_opNorm_lt hQ hS hlam
  have hH_det : IsUnit H.det := hH.det_pos.ne'.isUnit
  have hA_symm : Q.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hQ.isHermitian
  have hB_symm : (lam • S⁻¹).toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (hS.posSemidef.inv.isHermitian.smul (star_trivial lam))
  have hC_symm : H.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH.isHermitian
  have hHinv_symm : H⁻¹.toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hH.posSemidef.inv.isHermitian
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin = LinearMap.id := by ext v i; simp
  have hCHinv : ∀ z, H.toEuclideanLin (H⁻¹.toEuclideanLin z) = z := fun z ↦ by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_self, mul_nonsing_inv H hH_det, h1]; rfl
  have hHinvC : ∀ z, H⁻¹.toEuclideanLin (H.toEuclideanLin z) = z := fun z ↦ by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_self, nonsing_inv_mul H hH_det, h1]; rfl
  have hB_eq : ∀ z, (lam • S⁻¹).toEuclideanLin z = H.toEuclideanLin z + Q.toEuclideanLin z :=
    fun z ↦ by rw [show lam • S⁻¹ = H + Q from (sub_add_cancel _ _).symm, map_add]; rfl
  have hC_sub : ∀ z, H.toEuclideanLin z = (lam • S⁻¹).toEuclideanLin z - Q.toEuclideanLin z :=
    fun z ↦ by rw [hB_eq z]; abel
  set A := Q.toEuclideanLin; set B := (lam • S⁻¹).toEuclideanLin; set C := H.toEuclideanLin
  set b := B mu - A yr; set d := mu - yr
  have hquad : ∀ (T : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)),
      T.IsSymmetric → ∀ u v, ⟪u - v, T (u - v)⟫_ℝ = ⟪u, T u⟫_ℝ - 2 * ⟪u, T v⟫_ℝ + ⟪v, T v⟫_ℝ :=
    fun T hT u v ↦ by
      have hvTu : ⟪v, T u⟫_ℝ = ⟪u, T v⟫_ℝ := (real_inner_comm _ _).trans (hT u v)
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hvTu]; ring
  have hLHS : weightedSqNorm Q (y - yr) - lam * weightedSqNorm S⁻¹ (y - mu) =
      - ⟪y, C y⟫_ℝ + 2 * ⟪y, b⟫_ℝ + ⟪yr, A yr⟫_ℝ - ⟪mu, B mu⟫_ℝ := by
    rw [← weightedSqNorm_smul_left lam S⁻¹ (y - mu)]
    simp only [weightedSqNorm_def]
    rw [hquad A hA_symm y yr, hquad B hB_symm y mu]
    have h1' : ⟪y, C y⟫_ℝ = ⟪y, B y⟫_ℝ - ⟪y, A y⟫_ℝ := by rw [hC_sub y, inner_sub_right]
    have h2' : ⟪y, b⟫_ℝ = ⟪y, B mu⟫_ℝ - ⟪y, A yr⟫_ℝ := inner_sub_right _ _ _
    linarith
  have hRHS1 : weightedSqNorm H (y - yStar) = ⟪y, C y⟫_ℝ - 2 * ⟪y, b⟫_ℝ + ⟪yStar, b⟫_ℝ := by
    rw [weightedSqNorm_def, hquad C hC_symm y yStar, hCHinv b]
  have hmu_eq : mu = yr + d := (add_sub_cancel yr mu).symm
  have hb_eq : b = C yr + B d := by
    calc b = B (yr + d) - A yr := by rw [← hmu_eq]
      _ = B yr - A yr + B d := by rw [map_add]; abel
      _ = C yr + B d := by rw [hC_sub yr]
  have hyStar_eq : yStar = yr + H⁻¹.toEuclideanLin (B d) := by
    rw [show yStar = H⁻¹.toEuclideanLin b from rfl, hb_eq, map_add, hHinvC yr]
  have hyStar_b : ⟪yStar, b⟫_ℝ =
      ⟪yr, C yr⟫_ℝ + 2 * ⟪yr, B d⟫_ℝ + ⟪H⁻¹.toEuclideanLin (B d), B d⟫_ℝ := by
    rw [hyStar_eq, hb_eq, inner_add_left, inner_add_right, inner_add_right,
      hHinv_symm (B d) (C yr), hHinvC yr, real_inner_comm (B d) yr]; ring
  have hmu_B : ⟪mu, B mu⟫_ℝ = ⟪yr, B yr⟫_ℝ + 2 * ⟪yr, B d⟫_ℝ + ⟪d, B d⟫_ℝ := by
    have hdByr : ⟪d, B yr⟫_ℝ = ⟪yr, B d⟫_ℝ := (real_inner_comm _ _).trans (hB_symm yr d)
    rw [hmu_eq, inner_add_left, map_add, inner_add_right, inner_add_right, hdByr]; ring
  have hBd_term : ⟪H⁻¹.toEuclideanLin (B d), B d⟫_ℝ - ⟪d, B d⟫_ℝ =
      ⟪d, A d⟫_ℝ + ⟪d, (Q * H⁻¹ * Q).toEuclideanLin d⟫_ℝ := by
    rw [hB_eq d, map_add, hHinvC d, inner_add_left,
      inner_add_right (H⁻¹.toEuclideanLin (A d)) (C d) (A d)]
    have h1' : ⟪H⁻¹.toEuclideanLin (A d), C d⟫_ℝ = ⟪d, A d⟫_ℝ := by
      rw [← hC_symm _ d, hCHinv (A d), real_inner_comm]
    have h2' : ⟪H⁻¹.toEuclideanLin (A d), A d⟫_ℝ = ⟪d, (Q * H⁻¹ * Q).toEuclideanLin d⟫_ℝ := by
      rw [← hA_symm _ d, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← toEuclideanLin_mul_self, ← toEuclideanLin_mul_self, real_inner_comm]
    linarith
  have hRHS2 : weightedSqNorm (Q⁻¹ - lam⁻¹ • S)⁻¹ d =
      ⟪d, A d⟫_ℝ + ⟪d, (Q * H⁻¹ * Q).toEuclideanLin d⟫_ℝ := by
    rw [inv_sub_inv_smul_eq_woodbury hQ hS hlam, weightedSqNorm_add_left, weightedSqNorm_def,
      weightedSqNorm_def]
  have hyr_C : ⟪yr, C yr⟫_ℝ = ⟪yr, B yr⟫_ℝ - ⟪yr, A yr⟫_ℝ := by rw [hC_sub yr, inner_sub_right]
  linarith

end MatrixAlgebra

/-! ### 3. Robust Surrogate Bound, Convexity, and VaR Bound -/

section RobustControl

variable {nIni mTf pTf : ℕ}
  (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ) (wi : EuclideanSpace ℝ (Fin nIni))
  (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
  (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
  (Spred : Matrix (Fin pTf) (Fin pTf) ℝ)
  (P : Matrix (Fin nIni ⊕ Fin mTf) (Fin nIni ⊕ Fin mTf) ℝ)

/-- Robust upper-bound surrogate cost (Theorem 2) for the worst-case quadratic
tracking cost over the uncertainty ellipsoid $\mathcal{M}_\epsilon(u_{\mathrm{f}},
w_{\mathrm{ini}})$. -/
noncomputable def robustSurrogateCost (r lam : ℝ) (uf : EuclideanSpace ℝ (Fin mTf)) : ℝ :=
  weightedSqNorm R (uf - ur) +
    weightedSqNorm (Q⁻¹ - lam⁻¹ • Spred)⁻¹
      (Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf)) - yr) +
    lam * r * weightedSqNormSum P ((EuclideanSpace.sumEquivProd).symm (wi, uf)) + lam * r

/-- Definitional unfolding of `robustSurrogateCost`. -/
theorem robustSurrogateCost_def (r lam : ℝ) (uf : EuclideanSpace ℝ (Fin mTf)) :
    robustSurrogateCost Mhat wi ur yr R Q Spred P r lam uf =
      weightedSqNorm R (uf - ur) +
        weightedSqNorm (Q⁻¹ - lam⁻¹ • Spred)⁻¹
          (Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf)) - yr) +
        lam * r * weightedSqNormSum P ((EuclideanSpace.sumEquivProd).symm (wi, uf)) +
        lam * r := rfl

/-- Pointwise robust upper bound (Theorem 2): for any $\lambda > \|Q
\hat{\Sigma}^{\mathrm{p}}\|_2$, any $u_{\mathrm{f}}$, and any $y_{\mathrm{f}} \in
\mathcal{M}_\epsilon(u_{\mathrm{f}}, w_{\mathrm{ini}})$, the quadratic tracking cost
$J(u_{\mathrm{f}}, y_{\mathrm{f}})$ is bounded above by `robustSurrogateCost`. -/
theorem predictiveControlCost_le_robustSurrogateCost
    (hQ : Q.PosDef) (hS : Spred.PosDef)
    (r : ℝ) {lam : ℝ} (hlam : ‖toEuclideanCLM.toFun (Q * Spred)‖ < lam)
    (uf : EuclideanSpace ℝ (Fin mTf)) {yf : EuclideanSpace ℝ (Fin pTf)}
    (hy : yf ∈ uncertaintyEllipsoid Mhat Spred P r uf wi) :
    predictiveControlCost ur yr R Q uf yf ≤
      robustSurrogateCost Mhat wi ur yr R Q Spred P r lam uf := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt (norm_nonneg _) hlam
  have hH : (lam • Spred⁻¹ - Q).PosDef := posDef_smul_inv_sub_of_opNorm_lt hQ hS hlam
  set mu := Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf))
  set yStar := (lam • Spred⁻¹ - Q)⁻¹.toEuclideanLin
    ((lam • Spred⁻¹).toEuclideanLin mu - Q.toEuclideanLin yr)
  have hid := weightedSqNorm_sub_smul_inv_eq hQ hS hlam yf yr mu; dsimp only at hid
  rw [mem_uncertaintyEllipsoid_iff] at hy
  have hH_nonneg : 0 ≤ weightedSqNorm (lam • Spred⁻¹ - Q) (yf - yStar) :=
    weightedSqNorm_nonneg _ hH.posSemidef _
  have hlam_mul : lam * weightedSqNorm Spred⁻¹ (yf - mu) ≤
      lam * ((1 + weightedSqNormSum P ((EuclideanSpace.sumEquivProd).symm (wi, uf))) * r) :=
    mul_le_mul_of_nonneg_left hy hlam_pos.le
  rw [predictiveControlCost_def, robustSurrogateCost_def]; linarith

/-- Supremum form of Theorem 2: when $r \ge 0$ and $P \succeq 0$, the supremum of
$J(u_{\mathrm{f}}, y_{\mathrm{f}})$ over $y_{\mathrm{f}} \in
\mathcal{M}_\epsilon(u_{\mathrm{f}}, w_{\mathrm{ini}})$ is at most `robustSurrogateCost`. -/
theorem sSup_predictiveControlCost_le_robustSurrogateCost
    (hQ : Q.PosDef) (hS : Spred.PosDef) (hP : P.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) {lam : ℝ} (hlam : ‖toEuclideanCLM.toFun (Q * Spred)‖ < lam)
    (uf : EuclideanSpace ℝ (Fin mTf)) :
    sSup (predictiveControlCost ur yr R Q uf '' uncertaintyEllipsoid Mhat Spred P r uf wi) ≤
      robustSurrogateCost Mhat wi ur yr R Q Spred P r lam uf := by
  refine csSup_le ⟨_, ⟨_, center_mem_uncertaintyEllipsoid Mhat Spred P hP hr uf wi, rfl⟩⟩ ?_
  rintro _ ⟨yf, hy, rfl⟩
  exact predictiveControlCost_le_robustSurrogateCost Mhat wi ur yr R Q Spred P hQ hS r hlam uf hy

/-- Strict convexity of `robustSurrogateCost` with respect to $u_{\mathrm{f}}$ when $R \succ 0$,
$Q \succ 0$, $\hat{\Sigma}^{\mathrm{p}} \succ 0$, $P \succeq 0$, $r \ge 0$, and
$\lambda > \|Q \hat{\Sigma}^{\mathrm{p}}\|_2$. -/
theorem strictConvexOn_robustSurrogateCost
    (hR : R.PosDef) (hQ : Q.PosDef) (hS : Spred.PosDef) (hP : P.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) {lam : ℝ} (hlam : ‖toEuclideanCLM.toFun (Q * Spred)‖ < lam) :
    StrictConvexOn ℝ Set.univ (robustSurrogateCost Mhat wi ur yr R Q Spred P r lam) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ hu a b ha hb hab ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_le_of_lt (norm_nonneg _) hlam
  have hW_pos : (Q⁻¹ - lam⁻¹ • Spred)⁻¹.PosDef :=
    Matrix.posDef_inv_iff.mpr (posDef_inv_sub_inv_smul_of_opNorm_lt hQ hS hlam)
  have hu' : u₁ - ur ≠ u₂ - ur := fun h ↦ hu (by rw [← sub_add_cancel u₁ ur, h, sub_add_cancel])
  have h1 := (strictConvexOn_weightedSqNorm R hR).2
    (Set.mem_univ (u₁ - ur)) (Set.mem_univ (u₂ - ur)) hu' ha hb hab
  rw [← affine_sub_comb u₁ u₂ ur hab] at h1
  set z₁ := (EuclideanSpace.sumEquivProd).symm (wi, u₁)
  set z₂ := (EuclideanSpace.sumEquivProd).symm (wi, u₂)
  have hz_comb : (EuclideanSpace.sumEquivProd).symm (wi, a • u₁ + b • u₂) = a • z₁ + b • z₂ :=
    sumEquivProd_symm_comb wi u₁ u₂ hab
  have hmu_comb : Mhat.toEuclideanLin (a • z₁ + b • z₂) - yr =
      a • (Mhat.toEuclideanLin z₁ - yr) + b • (Mhat.toEuclideanLin z₂ - yr) := by
    rw [map_add, map_smul, map_smul, affine_sub_comb _ _ yr hab]
  have h2 := (convexOn_weightedSqNorm (Q⁻¹ - lam⁻¹ • Spred)⁻¹ hW_pos.posSemidef).2
    (Set.mem_univ (Mhat.toEuclideanLin z₁ - yr))
    (Set.mem_univ (Mhat.toEuclideanLin z₂ - yr)) ha.le hb.le hab
  have h3 := (convexOn_weightedSqNormSum hP).2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha.le hb.le hab
  simp only [smul_eq_mul] at h1 h2 h3 ⊢
  have h3' : lam * r * weightedSqNormSum P (a • z₁ + b • z₂) ≤
      a * (lam * r * weightedSqNormSum P z₁) + b * (lam * r * weightedSqNormSum P z₂) :=
    (mul_le_mul_of_nonneg_left h3 (mul_nonneg hlam_pos.le hr)).trans_eq (by ring)
  have h4 : lam * r = a * (lam * r) + b * (lam * r) := by
    calc lam * r = (a + b) * (lam * r) := by rw [hab, one_mul]
      _ = a * (lam * r) + b * (lam * r) := add_mul a b (lam * r)
  simp only [robustSurrogateCost_def, hz_comb, hmu_comb]; linarith

/-- Convexity of `robustSurrogateCost` with respect to the dual multiplier $\lambda$ on
$(\|Q \hat{\Sigma}^{\mathrm{p}}\|_2, \infty)$ for fixed $u_{\mathrm{f}}$. -/
theorem convexOn_robustSurrogateCost_lambda
    (hQ : Q.PosDef) (hS : Spred.PosDef) (r : ℝ) (uf : EuclideanSpace ℝ (Fin mTf)) :
    ConvexOn ℝ (Set.Ioi ‖toEuclideanCLM.toFun (Q * Spred)‖)
      (fun lam ↦ robustSurrogateCost Mhat wi ur yr R Q Spred P r lam uf) := by
  refine ⟨convex_Ioi _, fun lam₁ hlam₁ lam₂ hlam₂ a b ha hb hab ↦ ?_⟩
  set lam := a * lam₁ + b * lam₂
  have hlam : ‖toEuclideanCLM.toFun (Q * Spred)‖ < lam := by
    have h1 := Set.mem_Ioi.mp hlam₁; have h2 := Set.mem_Ioi.mp hlam₂
    by_cases ha0 : a = 0
    · simp only [lam, ha0, zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact h2
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      calc ‖toEuclideanCLM.toFun (Q * Spred)‖
          = (a + b) * ‖toEuclideanCLM.toFun (Q * Spred)‖ := by rw [hab, one_mul]
        _ = a * ‖toEuclideanCLM.toFun (Q * Spred)‖ + b * ‖toEuclideanCLM.toFun (Q * Spred)‖ :=
              add_mul _ _ _
        _ < a * lam₁ + b * lam₂ := add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left h1 ha_pos) (mul_le_mul_of_nonneg_left h2.le hb)
  set mu := Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf))
  set rad := (1 + weightedSqNormSum P ((EuclideanSpace.sumEquivProd).symm (wi, uf))) * r
  let H := lam • Spred⁻¹ - Q
  have hH : H.PosDef := posDef_smul_inv_sub_of_opNorm_lt hQ hS hlam
  let yStar := H⁻¹.toEuclideanLin ((lam • Spred⁻¹).toEuclideanLin mu - Q.toEuclideanLin yr)
  let g : ℝ → ℝ := fun l ↦ weightedSqNorm R (uf - ur) + weightedSqNorm Q (yStar - yr) +
    l * (rad - weightedSqNorm Spred⁻¹ (yStar - mu))
  have hg_at : ∀ l : ℝ, ‖toEuclideanCLM.toFun (Q * Spred)‖ < l →
      g l ≤ robustSurrogateCost Mhat wi ur yr R Q Spred P r l uf := by
    intro l hl
    have hHl : (l • Spred⁻¹ - Q).PosDef := posDef_smul_inv_sub_of_opNorm_lt hQ hS hl
    set yStarL := (l • Spred⁻¹ - Q)⁻¹.toEuclideanLin
      ((l • Spred⁻¹).toEuclideanLin mu - Q.toEuclideanLin yr)
    have hid := weightedSqNorm_sub_smul_inv_eq hQ hS hl yStar yr mu; dsimp only at hid
    have hnonneg : 0 ≤ weightedSqNorm (l • Spred⁻¹ - Q) (yStar - yStarL) :=
      weightedSqNorm_nonneg _ hHl.posSemidef _
    simp only [g, rad, robustSurrogateCost_def]; linarith
  have hg_eq : g lam = robustSurrogateCost Mhat wi ur yr R Q Spred P r lam uf := by
    have hid := weightedSqNorm_sub_smul_inv_eq hQ hS hlam yStar yr mu; dsimp only at hid
    rw [sub_self, weightedSqNorm_zero_right, neg_zero, zero_add] at hid
    simp only [g, rad, robustSurrogateCost_def]; linarith
  have hg_lin : g lam = a * g lam₁ + b * g lam₂ := by
    have hc : weightedSqNorm R (uf - ur) + weightedSqNorm Q (yStar - yr) =
        (a + b) * (weightedSqNorm R (uf - ur) + weightedSqNorm Q (yStar - yr)) := by
      rw [hab, one_mul]
    simp only [g, lam]; linarith
  simp only [smul_eq_mul]
  calc robustSurrogateCost Mhat wi ur yr R Q Spred P r (a * lam₁ + b * lam₂) uf
      = g lam := hg_eq.symm
    _ = a * g lam₁ + b * g lam₂ := hg_lin
    _ ≤ a * robustSurrogateCost Mhat wi ur yr R Q Spred P r lam₁ uf +
          b * robustSurrogateCost Mhat wi ur yr R Q Spred P r lam₂ uf :=
        add_le_add (mul_le_mul_of_nonneg_left (hg_at lam₁ (Set.mem_Ioi.mp hlam₁)) ha)
          (mul_le_mul_of_nonneg_left (hg_at lam₂ (Set.mem_Ioi.mp hlam₂)) hb)

/-- Value-at-Risk (VaR) probability bound (Remark 4): if $y_{\mathrm{f}}$ lies in the
uncertainty ellipsoid with probability at least $1 - \epsilon$ and the control cost on the
ellipsoid is bounded above by $\gamma^\star$, then $\Pr(J(u_{\mathrm{f}}, y_{\mathrm{f}}) \le
\gamma^\star) \ge 1 - \epsilon$. -/
theorem measureReal_predictiveControlCost_le_of_ellipsoid_bound {Ω : Type*} [MeasurableSpace Ω]
    (P_meas : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure P_meas]
    (r : ℝ) (uf : EuclideanSpace ℝ (Fin mTf))
    (yf : Ω → EuclideanSpace ℝ (Fin pTf)) (eps gammaStar : ℝ)
    (hprob : 1 - eps ≤ P_meas.real {ω | yf ω ∈ uncertaintyEllipsoid Mhat Spred P r uf wi})
    (hbound : ∀ y ∈ uncertaintyEllipsoid Mhat Spred P r uf wi,
      predictiveControlCost ur yr R Q uf y ≤ gammaStar) :
    1 - eps ≤ P_meas.real {ω | predictiveControlCost ur yr R Q uf (yf ω) ≤ gammaStar} :=
  hprob.trans (MeasureTheory.measureReal_mono fun ω hω ↦ hbound (yf ω) hω)

end RobustControl

/-! ### 4. Optimistic Control and Equivalence with Regularized DeePC -/

section OptimisticControl

variable {nIni mTf pTf : ℕ}
  (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ) (wi : EuclideanSpace ℝ (Fin nIni))
  (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
  (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
  (Spred : Matrix (Fin pTf) (Fin pTf) ℝ) (lam alpha : ℝ)

/-- Relaxed optimistic predictive control objective. -/
noncomputable def optimisticObjective
    (uf : EuclideanSpace ℝ (Fin mTf)) (yf : EuclideanSpace ℝ (Fin pTf)) : ℝ :=
  predictiveControlCost ur yr R Q uf yf +
    lam * (weightedSqNorm Spred⁻¹
      (yf - Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf))) - alpha)

/-- Definitional unfolding of `optimisticObjective`. -/
theorem optimisticObjective_def
    (uf : EuclideanSpace ℝ (Fin mTf)) (yf : EuclideanSpace ℝ (Fin pTf)) :
    optimisticObjective Mhat wi ur yr R Q Spred lam alpha uf yf =
      predictiveControlCost ur yr R Q uf yf +
        lam * (weightedSqNorm Spred⁻¹
          (yf - Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf))) - alpha) := rfl

/-- Global optimality predicate for the relaxed optimistic control formulation
with input constraint set $\mathcal{U}$ and unconstrained future output $y_{\mathrm{f}}$. -/
def IsOptimisticMinimizer (Uset : Set (EuclideanSpace ℝ (Fin mTf)))
    (uf : EuclideanSpace ℝ (Fin mTf)) (yf : EuclideanSpace ℝ (Fin pTf)) : Prop :=
  uf ∈ Uset ∧
    ∀ uf' yf', uf' ∈ Uset →
      optimisticObjective Mhat wi ur yr R Q Spred lam alpha uf yf ≤
        optimisticObjective Mhat wi ur yr R Q Spred lam alpha uf' yf'

/-- Definitional unfolding of `IsOptimisticMinimizer`. -/
theorem isOptimisticMinimizer_def (Uset : Set (EuclideanSpace ℝ (Fin mTf)))
    (uf : EuclideanSpace ℝ (Fin mTf)) (yf : EuclideanSpace ℝ (Fin pTf)) :
    IsOptimisticMinimizer Mhat wi ur yr R Q Spred lam alpha Uset uf yf ↔
      uf ∈ Uset ∧
        ∀ uf' yf', uf' ∈ Uset →
          optimisticObjective Mhat wi ur yr R Q Spred lam alpha uf yf ≤
            optimisticObjective Mhat wi ur yr R Q Spred lam alpha uf' yf' := Iff.rfl

end OptimisticControl

section DeePCEquivalence

private lemma mul_pinv_eq_one_of_mul_transpose_posDef {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] (A : Matrix M N ℝ) (hA : (A * Aᵀ).PosDef) : A * A.pinv = 1 := by
  have hunit : IsUnit (A * Aᴴ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.posSemidef.posDef_iff_isUnit.mp hA
  have hinj : Function.Injective A.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective A).mp hunit
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

variable {m p Tini Tf D : ℕ} (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)

/-- Explicit minimum-projection-norm generator $g^\star(w_{\mathrm{ini}}, u_{\mathrm{f}},
y_{\mathrm{f}})$ minimizing $\|(I - W_{\mathrm{pu}}^\dagger W_{\mathrm{pu}}) g\|_2^2$ subject
to $W_{\mathrm{pu}} g = [w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top]^\top$ and
$Y_{\mathrm{f}} g = y_{\mathrm{f}}$. -/
noncomputable def deepcMinNormGenerator
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (uf : EuclideanSpace ℝ (Fin (m * Tf)))
    (yf : EuclideanSpace ℝ (Fin (p * Tf))) : EuclideanSpace ℝ (Fin D) :=
  let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
  let Yf := futureOutputDataBlock W
  let Porth : Matrix (Fin D) (Fin D) ℝ := 1 - Wpu.pinv * Wpu
  let Mhat := Yf * Wpu.pinv
  let Spred := (1 / (D : ℝ)) • (Yf * Porth * Yfᵀ)
  WithLp.toLp 2 (Wpu.pinv *ᵥ Sum.elim wi.ofLp uf.ofLp +
    (Yf * Porth)ᵀ *ᵥ (((D : ℝ) • Spred)⁻¹ *ᵥ (yf.ofLp - Mhat *ᵥ Sum.elim wi.ofLp uf.ofLp)))

private lemma deepcMinNormGenerator_constraints
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf)))
    (hWpu : ((stackRows (pastDataBlock W) (futureInputDataBlock W)) *
      (stackRows (pastDataBlock W) (futureInputDataBlock W))ᵀ).PosDef)
    (hSpred : ((1 / (D : ℝ)) • (futureOutputDataBlock W *
      ((1 : Matrix (Fin D) (Fin D) ℝ) -
        (stackRows (pastDataBlock W) (futureInputDataBlock W)).pinv *
          stackRows (pastDataBlock W) (futureInputDataBlock W)) *
      (futureOutputDataBlock W)ᵀ)).PosDef) (hD : 0 < D) :
    let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
    let Yf := futureOutputDataBlock W
    let Porth : Matrix (Fin D) (Fin D) ℝ := 1 - Wpu.pinv * Wpu
    let gStar := deepcMinNormGenerator W wi uf yf
    Wpu *ᵥ gStar.ofLp = Sum.elim wi.ofLp uf.ofLp ∧ Yf *ᵥ gStar.ofLp = yf.ofLp ∧
      Porth *ᵥ gStar.ofLp = (Yf * Porth)ᵀ *ᵥ
        (((D : ℝ) • ((1 / (D : ℝ)) • (Yf * Porth * Yfᵀ)))⁻¹ *ᵥ
          (yf.ofLp - (Yf * Wpu.pinv) *ᵥ Sum.elim wi.ofLp uf.ofLp)) := by
  intro Wpu Yf Porth gStar
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hWpu_pinv : Wpu * Wpu.pinv = 1 := mul_pinv_eq_one_of_mul_transpose_posDef Wpu hWpu
  have hWpu_P : Wpu * Porth = 0 := by
    simp only [Porth, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hWpu_pinv,
      Matrix.one_mul, sub_self]
  have hP_pinv : Porth * Wpu.pinv = 0 := by
    simp only [Porth, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hWpu_pinv,
      Matrix.mul_one, sub_self]
  have hP_symm : Porthᵀ = Porth := (isHermitian_one.sub (Matrix.isHermitian_pinv_mul Wpu)).eq
  have hP_idemp : Porth * Porth = Porth := by
    simp only [Porth, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]; abel
  set Spred := (1 / (D : ℝ)) • (Yf * Porth * Yfᵀ)
  set K := ((D : ℝ) • Spred)⁻¹
  set delta := yf.ofLp - (Yf * Wpu.pinv) *ᵥ Sum.elim wi.ofLp uf.ofLp
  have hDSpred_eq : (D : ℝ) • Spred = Yf * Porth * Yfᵀ := by
    simp only [Spred, smul_smul, mul_one_div_cancel hD_ne, one_smul]
  have hDSpred_det : IsUnit ((D : ℝ) • Spred).det :=
    (hSpred.smul (Nat.cast_pos.mpr hD)).det_pos.ne'.isUnit
  have hg_ofLp : gStar.ofLp =
      Wpu.pinv *ᵥ Sum.elim wi.ofLp uf.ofLp + (Yf * Porth)ᵀ *ᵥ (K *ᵥ delta) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hg_ofLp, mulVec_add, mulVec_mulVec, hWpu_pinv, one_mulVec, mulVec_mulVec,
      Matrix.transpose_mul, hP_symm, ← Matrix.mul_assoc, hWpu_P, Matrix.zero_mul,
      zero_mulVec, add_zero]
  · rw [hg_ofLp, mulVec_add, mulVec_mulVec, mulVec_mulVec, Matrix.transpose_mul, hP_symm,
      ← Matrix.mul_assoc, ← hDSpred_eq, mulVec_mulVec, mul_nonsing_inv _ hDSpred_det,
      one_mulVec]
    simp only [delta, add_sub_cancel]
  · rw [hg_ofLp, mulVec_add, mulVec_mulVec, hP_pinv, zero_mulVec, zero_add, mulVec_mulVec,
      Matrix.transpose_mul, hP_symm, ← Matrix.mul_assoc, hP_idemp]

/-- `deepcMinNormGenerator` is feasible for DeePC whenever `Wpu * Wpuᵀ ≻ 0`, `Spred ≻ 0`,
`0 < D`, `uf ∈ Uset`, and `yf ∈ Yset`. -/
theorem isDeePCFeasible_deepcMinNormGenerator
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))) (Yset : Set (EuclideanSpace ℝ (Fin (p * Tf))))
    {uf : EuclideanSpace ℝ (Fin (m * Tf))} (hu : uf ∈ Uset)
    {yf : EuclideanSpace ℝ (Fin (p * Tf))} (hy : yf ∈ Yset)
    (hWpu : ((stackRows (pastDataBlock W) (futureInputDataBlock W)) *
      (stackRows (pastDataBlock W) (futureInputDataBlock W))ᵀ).PosDef)
    (hSpred : ((1 / (D : ℝ)) • (futureOutputDataBlock W *
      ((1 : Matrix (Fin D) (Fin D) ℝ) -
        (stackRows (pastDataBlock W) (futureInputDataBlock W)).pinv *
          stackRows (pastDataBlock W) (futureInputDataBlock W)) *
      (futureOutputDataBlock W)ᵀ)).PosDef) (hD : 0 < D) :
    IsDeePCFeasible W wi Uset Yset uf yf (deepcMinNormGenerator W wi uf yf) := by
  obtain ⟨h1, h2, _⟩ := deepcMinNormGenerator_constraints W wi uf yf hWpu hSpred hD
  refine ⟨hu, hy, ?_, ?_, h2⟩
  · funext i
    have hp := congrFun h1 (Sum.inl i); rw [stackRows_mulVec, Sum.elim_inl] at hp; exact hp
  · funext j
    have huf := congrFun h1 (Sum.inr j); rw [stackRows_mulVec, Sum.elim_inr] at huf; exact huf

/-- Exact value of the projection-based DeePC regularizer at `deepcMinNormGenerator`:
$h(g^\star) = \frac{1}{D} \|y_{\mathrm{f}} - \hat{M}[w_{\mathrm{ini}}^\top \
u_{\mathrm{f}}^\top]^\top\|_{(\hat{\Sigma}^{\mathrm{p}})^{-1}}^2$. -/
theorem deepcProjReg_minNormGenerator_eq
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf)))
    (hWpu : ((stackRows (pastDataBlock W) (futureInputDataBlock W)) *
      (stackRows (pastDataBlock W) (futureInputDataBlock W))ᵀ).PosDef)
    (hSpred : ((1 / (D : ℝ)) • (futureOutputDataBlock W *
      ((1 : Matrix (Fin D) (Fin D) ℝ) -
        (stackRows (pastDataBlock W) (futureInputDataBlock W)).pinv *
          stackRows (pastDataBlock W) (futureInputDataBlock W)) *
      (futureOutputDataBlock W)ᵀ)).PosDef) (hD : 0 < D) :
    let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
    let Yf := futureOutputDataBlock W
    let Porth : Matrix (Fin D) (Fin D) ℝ := 1 - Wpu.pinv * Wpu
    let Mhat := Yf * Wpu.pinv
    let Spred := (1 / (D : ℝ)) • (Yf * Porth * Yfᵀ)
    deepcProjReg W (deepcMinNormGenerator W wi uf yf) =
      (1 / (D : ℝ)) * weightedSqNorm Spred⁻¹
        (yf - Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf))) := by
  intro Wpu Yf Porth Mhat Spred
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hP_symm : Porthᵀ = Porth := (isHermitian_one.sub (Matrix.isHermitian_pinv_mul Wpu)).eq
  have hP_idemp : Porth * Porth = Porth := by
    simp only [Porth, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]; abel
  obtain ⟨_, _, hPg⟩ := deepcMinNormGenerator_constraints W wi uf yf hWpu hSpred hD
  set K := ((D : ℝ) • Spred)⁻¹; set delta := yf.ofLp - Mhat *ᵥ Sum.elim wi.ofLp uf.ofLp
  have hDSpred_eq : (D : ℝ) • Spred = Yf * Porth * Yfᵀ := by
    simp only [Spred, smul_smul, mul_one_div_cancel hD_ne, one_smul]
  have hDSpred_pos : ((D : ℝ) • Spred).PosDef := hSpred.smul (Nat.cast_pos.mpr hD)
  have hDSpred_det : IsUnit ((D : ℝ) • Spred).det := hDSpred_pos.det_pos.ne'.isUnit
  have hK_eq : K = (1 / (D : ℝ)) • Spred⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc ((D : ℝ) • Spred) * ((1 / (D : ℝ)) • Spred⁻¹)
        = ((D : ℝ) * (1 / (D : ℝ))) • (Spred * Spred⁻¹) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by
            rw [mul_one_div_cancel hD_ne, mul_nonsing_inv Spred hSpred.det_pos.ne'.isUnit, one_smul]
  have hdelta_eq :
      (yf - WithLp.toLp 2 (Mhat *ᵥ ((EuclideanSpace.sumEquivProd).symm (wi, uf)).ofLp)).ofLp =
      delta := by
    ext i; simp only [WithLp.ofLp_sub, Pi.sub_apply, sumEquivProd_symm_ofLp, delta]
  rw [deepcProjReg_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  have hdot : (Porth *ᵥ (deepcMinNormGenerator W wi uf yf).ofLp) ⬝ᵥ
      (Porth *ᵥ (deepcMinNormGenerator W wi uf yf).ofLp) = delta ⬝ᵥ (K *ᵥ delta) := by
    calc (Porth *ᵥ (deepcMinNormGenerator W wi uf yf).ofLp) ⬝ᵥ
            (Porth *ᵥ (deepcMinNormGenerator W wi uf yf).ofLp)
        = ((Yf * Porth)ᵀ *ᵥ (K *ᵥ delta)) ⬝ᵥ ((Yf * Porth)ᵀ *ᵥ (K *ᵥ delta)) := by rw [hPg]
      _ = (K *ᵥ delta) ⬝ᵥ ((Yf * Porth) *ᵥ ((Yf * Porth)ᵀ *ᵥ (K *ᵥ delta))) := by
            rw [mulVec_transpose, ← dotProduct_mulVec]
      _ = (K *ᵥ delta) ⬝ᵥ ((Yf * Porth * Yfᵀ) *ᵥ (K *ᵥ delta)) := by
            rw [mulVec_mulVec, Matrix.transpose_mul, hP_symm, ← Matrix.mul_assoc,
              Matrix.mul_assoc Yf Porth Porth, hP_idemp]
      _ = (K *ᵥ delta) ⬝ᵥ (((D : ℝ) • Spred) *ᵥ (K *ᵥ delta)) := by rw [← hDSpred_eq]
      _ = delta ⬝ᵥ (K *ᵥ delta) := by
            rw [mulVec_mulVec, mul_nonsing_inv _ hDSpred_det, one_mulVec, dotProduct_comm]
  have hsum : ∑ x : Fin D, (Porth *ᵥ (deepcMinNormGenerator W wi uf yf).ofLp) x *
      (Porth *ᵥ (deepcMinNormGenerator W wi uf yf).ofLp) x = delta ⬝ᵥ (K *ᵥ delta) := hdot
  rw [hsum, weightedSqNorm_eq_dotProduct, hdelta_eq, hK_eq, smul_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- Minimality of `deepcMinNormGenerator`: for any generator $g$ satisfying the DeePC data
constraints $W_{\mathrm{pu}} g = [w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top]^\top$ and
$Y_{\mathrm{f}} g = y_{\mathrm{f}}$, we have $h(g^\star) \le h(g)$. -/
theorem deepcProjReg_minNormGenerator_le
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf)))
    (hWpu : ((stackRows (pastDataBlock W) (futureInputDataBlock W)) *
      (stackRows (pastDataBlock W) (futureInputDataBlock W))ᵀ).PosDef)
    (hSpred : ((1 / (D : ℝ)) • (futureOutputDataBlock W *
      ((1 : Matrix (Fin D) (Fin D) ℝ) -
        (stackRows (pastDataBlock W) (futureInputDataBlock W)).pinv *
          stackRows (pastDataBlock W) (futureInputDataBlock W)) *
      (futureOutputDataBlock W)ᵀ)).PosDef)
    (hD : 0 < D) {g : EuclideanSpace ℝ (Fin D)}
    (hgW : stackRows (pastDataBlock W) (futureInputDataBlock W) *ᵥ g.ofLp =
      Sum.elim wi.ofLp uf.ofLp)
    (hgY : futureOutputDataBlock W *ᵥ g.ofLp = yf.ofLp) :
    deepcProjReg W (deepcMinNormGenerator W wi uf yf) ≤ deepcProjReg W g := by
  let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
  let Yf := futureOutputDataBlock W
  let Porth : Matrix (Fin D) (Fin D) ℝ := 1 - Wpu.pinv * Wpu
  let gStar := deepcMinNormGenerator W wi uf yf
  have hP_idemp : Porth * Porth = Porth := by
    simp only [Porth, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]; abel
  obtain ⟨hgStarW, hgStarY, hPgStar⟩ :=
    deepcMinNormGenerator_constraints W wi uf yf hWpu hSpred hD
  have horth : ⟪Porth.toEuclideanLin gStar, Porth.toEuclideanLin (g - gStar)⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, WithLp.ofLp_sub]
    have hdot : (Porth *ᵥ gStar.ofLp) ⬝ᵥ (Porth *ᵥ (g.ofLp - gStar.ofLp)) = 0 := by
      have hYfP : (Yf * Porth) *ᵥ (g.ofLp - gStar.ofLp) = 0 := by
        dsimp only [Porth]
        rw [Matrix.mul_sub, Matrix.mul_one, sub_mulVec, mulVec_sub, ← mulVec_mulVec,
          ← mulVec_mulVec, mulVec_sub, hgW, hgStarW, hgY, hgStarY]
        simp only [sub_self, mulVec_zero]
      calc (Porth *ᵥ gStar.ofLp) ⬝ᵥ (Porth *ᵥ (g.ofLp - gStar.ofLp))
          = ((Yf * Porth)ᵀ *ᵥ _) ⬝ᵥ (Porth *ᵥ (g.ofLp - gStar.ofLp)) := by rw [hPgStar]
        _ = _ ⬝ᵥ ((Yf * Porth) *ᵥ (Porth *ᵥ (g.ofLp - gStar.ofLp))) := by
              rw [mulVec_transpose, ← dotProduct_mulVec]
        _ = _ ⬝ᵥ ((Yf * Porth) *ᵥ (g.ofLp - gStar.ofLp)) := by
              rw [mulVec_mulVec, Matrix.mul_assoc Yf Porth Porth, hP_idemp]
        _ = 0 := by rw [hYfP, dotProduct_zero]
    rw [dotProduct, Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _] at hdot; exact hdot
  have hsplit : Porth.toEuclideanLin g =
      Porth.toEuclideanLin gStar + Porth.toEuclideanLin (g - gStar) := by
    rw [← map_add, add_sub_cancel]
  rw [deepcProjReg_def, deepcProjReg_def, hsplit, norm_add_sq_real, horth]
  have hnonneg : 0 ≤ ‖Porth.toEuclideanLin (g - gStar)‖ ^ 2 := sq_nonneg _; linarith

/-- Sharp repaired Theorem 3: when $W_{\mathrm{pu}} W_{\mathrm{pu}}^\top
\succ 0$, $\hat{\Sigma}^{\mathrm{p}} \succ 0$, $D > 0$, $\lambda_g \ge 0$, and
$\mathcal{Y} = \mathbb{R}^{p T_{\mathrm{f}}}$, $(u_{\mathrm{f}}^\star, y_{\mathrm{f}}^\star)$
extends to a DeePC minimizer if and only if $(u_{\mathrm{f}}^\star, y_{\mathrm{f}}^\star)$
minimizes the relaxed optimistic problem with $\lambda = \lambda_g / D$. -/
theorem isDeePCMinimizer_univ_iff_isOptimisticMinimizer
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    {lam_g : ℝ} (hlam : 0 ≤ lam_g) (alpha : ℝ)
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf))))
    (ufStar : EuclideanSpace ℝ (Fin (m * Tf))) (yfStar : EuclideanSpace ℝ (Fin (p * Tf)))
    (hWpu : ((stackRows (pastDataBlock W) (futureInputDataBlock W)) *
      (stackRows (pastDataBlock W) (futureInputDataBlock W))ᵀ).PosDef)
    (hSpred : ((1 / (D : ℝ)) • (futureOutputDataBlock W *
      ((1 : Matrix (Fin D) (Fin D) ℝ) -
        (stackRows (pastDataBlock W) (futureInputDataBlock W)).pinv *
          stackRows (pastDataBlock W) (futureInputDataBlock W)) *
      (futureOutputDataBlock W)ᵀ)).PosDef) (hD : 0 < D) :
    (∃ gStar, IsDeePCMinimizer W wi ur yr R Q lam_g (deepcProjReg W)
      Uset Set.univ ufStar yfStar gStar) ↔
      IsOptimisticMinimizer
        (futureOutputDataBlock W *
          (stackRows (pastDataBlock W) (futureInputDataBlock W)).pinv)
        wi ur yr R Q
        ((1 / (D : ℝ)) • (futureOutputDataBlock W *
          ((1 : Matrix (Fin D) (Fin D) ℝ) -
            (stackRows (pastDataBlock W) (futureInputDataBlock W)).pinv *
              stackRows (pastDataBlock W) (futureInputDataBlock W)) *
          (futureOutputDataBlock W)ᵀ))
        (lam_g / (D : ℝ)) alpha Uset ufStar yfStar := by
  let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
  let Yf := futureOutputDataBlock W
  let Porth : Matrix (Fin D) (Fin D) ℝ := 1 - Wpu.pinv * Wpu
  let Mhat := Yf * Wpu.pinv
  let Spred := (1 / (D : ℝ)) • (Yf * Porth * Yfᵀ)
  have hobj_star : ∀ uf yf,
      deepcObjective ur yr R Q lam_g (deepcProjReg W) uf yf (deepcMinNormGenerator W wi uf yf) =
        optimisticObjective Mhat wi ur yr R Q Spred (lam_g / (D : ℝ)) alpha uf yf +
          (lam_g / (D : ℝ)) * alpha := by
    intro uf yf; rw [deepcObjective_def, optimisticObjective_def,
      deepcProjReg_minNormGenerator_eq W wi uf yf hWpu hSpred hD]
    dsimp only [Mhat, Spred, Porth, Wpu, Yf]; ring
  constructor
  · rintro ⟨g₀, hfeas₀, hmin₀⟩
    refine ⟨hfeas₀.1, fun uf' yf' hu' ↦ ?_⟩
    have hg₀W : Wpu *ᵥ g₀.ofLp = Sum.elim wi.ofLp ufStar.ofLp := by
      rw [stackRows_mulVec]; ext (i | j)
      · exact congrFun hfeas₀.2.2.1 i
      · exact congrFun hfeas₀.2.2.2.1 j
    have hreg₀ := deepcProjReg_minNormGenerator_le W wi ufStar yfStar hWpu hSpred hD hg₀W
      hfeas₀.2.2.2.2
    have hfeas' := isDeePCFeasible_deepcMinNormGenerator W wi Uset Set.univ hu'
      (Set.mem_univ yf') hWpu hSpred hD
    have h1 := hmin₀ uf' yf' (deepcMinNormGenerator W wi uf' yf') hfeas'
    have h2 : deepcObjective ur yr R Q lam_g (deepcProjReg W) ufStar yfStar
        (deepcMinNormGenerator W wi ufStar yfStar) ≤
        deepcObjective ur yr R Q lam_g (deepcProjReg W) ufStar yfStar g₀ := by
      rw [deepcObjective_def, deepcObjective_def]; linarith [mul_le_mul_of_nonneg_left hreg₀ hlam]
    have h3 := h2.trans h1; rw [hobj_star ufStar yfStar, hobj_star uf' yf'] at h3; linarith
  · rintro ⟨huStar, hopt⟩
    refine ⟨deepcMinNormGenerator W wi ufStar yfStar,
      isDeePCFeasible_deepcMinNormGenerator W wi Uset Set.univ huStar (Set.mem_univ yfStar)
        hWpu hSpred hD, ?_⟩
    intro uf' yf' g' hfeas'
    have hg'W : Wpu *ᵥ g'.ofLp = Sum.elim wi.ofLp uf'.ofLp := by
      rw [stackRows_mulVec]; ext (i | j)
      · exact congrFun hfeas'.2.2.1 i
      · exact congrFun hfeas'.2.2.2.1 j
    have hreg' := deepcProjReg_minNormGenerator_le W wi uf' yf' hWpu hSpred hD hg'W hfeas'.2.2.2.2
    have h1 := hopt uf' yf' hfeas'.1
    have h2 : deepcObjective ur yr R Q lam_g (deepcProjReg W) ufStar yfStar
        (deepcMinNormGenerator W wi ufStar yfStar) ≤
        deepcObjective ur yr R Q lam_g (deepcProjReg W) uf' yf'
          (deepcMinNormGenerator W wi uf' yf') := by
      rw [hobj_star ufStar yfStar, hobj_star uf' yf']; linarith
    have h3 : deepcObjective ur yr R Q lam_g (deepcProjReg W) uf' yf'
        (deepcMinNormGenerator W wi uf' yf') ≤
        deepcObjective ur yr R Q lam_g (deepcProjReg W) uf' yf' g' := by
      rw [deepcObjective_def, deepcObjective_def]; linarith [mul_le_mul_of_nonneg_left hreg' hlam]
    exact h2.trans h3

end DeePCEquivalence

section Counterexample

/-- Counterexample disproving the literal multiplier $\lambda = \lambda_g \frac{2}{D}$ stated in
Theorem 3 (`main.tex` line 951): for $m = 1, p = 1, T_{\mathrm{ini}} = 0,
T_{\mathrm{f}} = 1, D = 2$, $W = I_2$, $\lambda_g = 1$, $\alpha = 1$, $R = 1$, $Q = 1$,
$u_{\mathrm{ref}} = 0$, $y_{\mathrm{ref}} = 1$, $\mathcal{U} = \mathbb{R}$, and
$\mathcal{Y} = \mathbb{R}$, the unique DeePC minimizer has $(u_{\mathrm{f}}^\star,
y_{\mathrm{f}}^\star) = (0, 1/2)$, whereas $(0, 1/2)$ is not a minimizer of the optimistic problem
with $\lambda = \lambda_g \cdot (2 / D) = 1$ (since $(0, 1/3)$ achieves strictly smaller objective
$-1/3 < -1/4$). -/
theorem counterexample_deepc_eqv_two_div_D :
    let W : Matrix (Fin ((1 + 1) * (0 + 1))) (Fin 2) ℝ := 1
    let wi : EuclideanSpace ℝ (Fin ((1 + 1) * 0)) := 0
    let ur : EuclideanSpace ℝ (Fin (1 * 1)) := 0
    let yr : EuclideanSpace ℝ (Fin (1 * 1)) := WithLp.toLp 2 (fun _ ↦ 1)
    let R : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℝ := 1
    let Q : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℝ := 1
    let ufStar : EuclideanSpace ℝ (Fin (1 * 1)) := 0
    let yfStar : EuclideanSpace ℝ (Fin (1 * 1)) := WithLp.toLp 2 (fun _ ↦ 1 / 2)
    let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
    let Yf := futureOutputDataBlock W
    let Porth : Matrix (Fin 2) (Fin 2) ℝ := 1 - Wpu.pinv * Wpu
    let Mhat := Yf * Wpu.pinv
    let Spred := (1 / (2 : ℝ)) • (Yf * Porth * Yfᵀ)
    (Wpu * Wpuᵀ).PosDef ∧ Spred.PosDef ∧
      (∃ gStar, IsDeePCMinimizer W wi ur yr R Q 1 (deepcProjReg W)
        Set.univ Set.univ ufStar yfStar gStar) ∧
      ¬ IsOptimisticMinimizer Mhat wi ur yr R Q Spred (1 * (2 / (2 : ℝ))) 1
        Set.univ ufStar yfStar := by
  intro W wi ur yr R Q ufStar yfStar Wpu Yf Porth Mhat Spred
  have hWpu_inr : ∀ k : Fin 2, Wpu (Sum.inr 0) k = if k = 0 then 1 else 0 := by
    intro k; have hidx : futureInputRowEmbedding 1 1 0 1 0 = 0 := rfl
    simp only [Wpu, stackRows_apply_inr, futureInputDataBlock_apply, hidx, W, Matrix.one_apply,
      eq_comm]
  have hYf_val : ∀ k : Fin 2, Yf 0 k = if k = 1 then 1 else 0 := by
    intro k; have hidx : futureOutputRowEmbedding 1 1 0 1 0 = 1 := rfl
    simp only [Yf, futureOutputDataBlock_apply, hidx, W, Matrix.one_apply, eq_comm]
  have hWpu_gram : Wpu * Wpuᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, hWpu_inr]
  have hWpu_pos : (Wpu * Wpuᵀ).PosDef := hWpu_gram ▸ Matrix.PosDef.one
  have hWpu_pinv : Wpu.pinv = Wpuᵀ := by
    have hunit : IsUnit (Wpu * Wpuᴴ) := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hWpu_pos.posSemidef.posDef_iff_isUnit.mp hWpu_pos
    rw [Matrix.pinv_eq_of_vecMul_injective
      ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective Wpu).mp hunit)]
    have hgramH : Wpu * Wpuᴴ = 1 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hWpu_gram
    rw [hgramH, inv_one, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hPorth_val : ∀ i j : Fin 2, Porth i j = if i = 1 ∧ j = 1 then 1 else 0 := by
    intro i j
    simp only [Porth, hWpu_pinv, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.transpose_apply, Matrix.one_apply]
    have h0 : ∑ x : Fin ((1 + 1) * 0), Wpu (Sum.inl x) i * Wpu (Sum.inl x) j = 0 :=
      Finset.sum_eq_zero fun x _ ↦ Fin.elim0 x
    have h1 : ∑ x : Fin (1 * 1), Wpu (Sum.inr x) i * Wpu (Sum.inr x) j =
        Wpu (Sum.inr 0) i * Wpu (Sum.inr 0) j :=
      Fin.sum_univ_one (f := fun x : Fin 1 ↦ Wpu (Sum.inr x) i * Wpu (Sum.inr x) j)
    rw [h0, h1, zero_add, hWpu_inr, hWpu_inr]
    fin_cases i <;> fin_cases j <;> norm_num
  have hMhat_eq : Mhat = 0 := by
    ext i j; fin_cases i; rcases j with j | j
    · fin_cases j
    · fin_cases j; simp [Mhat, hWpu_pinv, Matrix.mul_apply, hYf_val, hWpu_inr]
  have hSpred_eq : Spred = (1 / (2 : ℝ)) • 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Spred, Matrix.mul_apply, Fin.sum_univ_two, hYf_val, hPorth_val]
  have hSpred_pos : Spred.PosDef := hSpred_eq ▸ Matrix.PosDef.one.smul (by norm_num)
  have hSpred_inv : Spred⁻¹ = (2 : ℝ) • 1 := by
    rw [hSpred_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num
  have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin (1 * 1)), ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := by
    intro v; rw [EuclideanSpace.norm_sq_eq]; change ∑ i : Fin 1, ‖v i‖ ^ 2 = _
    rw [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  refine ⟨hWpu_pos, hSpred_pos, ?_, ?_⟩
  · rw [isDeePCMinimizer_univ_iff_isOptimisticMinimizer W wi ur yr R Q (by norm_num) 1
      Set.univ ufStar yfStar hWpu_pos hSpred_pos (by norm_num)]
    refine ⟨Set.mem_univ _, fun uf' yf' _ ↦ ?_⟩
    change optimisticObjective Mhat wi ur yr R Q Spred (1 / 2) 1 ufStar yfStar ≤
      optimisticObjective Mhat wi ur yr R Q Spred (1 / 2) 1 uf' yf'
    simp only [optimisticObjective_def, predictiveControlCost_def, hMhat_eq, map_zero,
      LinearMap.zero_apply, sub_zero, hSpred_inv, weightedSqNorm_smul_left, weightedSqNorm_one,
      R, Q, ur, hnorm1, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply,
      ufStar, yfStar, yr]
    nlinarith [sq_nonneg (uf'.ofLp 0), sq_nonneg (yf'.ofLp 0 - 1 / 2)]
  · rintro ⟨_, hopt⟩
    let yfAlt : EuclideanSpace ℝ (Fin (1 * 1)) := WithLp.toLp 2 (fun _ ↦ 1 / 3)
    have hle := hopt 0 yfAlt (Set.mem_univ _)
    simp only [optimisticObjective_def, predictiveControlCost_def, hMhat_eq, map_zero,
      LinearMap.zero_apply, sub_zero, hSpred_inv, weightedSqNorm_smul_left, weightedSqNorm_one,
      R, Q, ur, hnorm1, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply,
      ufStar, yfStar, yfAlt, yr] at hle
    norm_num at hle

end Counterexample

/-! ### 5. Mean-Squared-Error Stochastic MPC (MSM-SMPC) Objective -/

section MsmSmpc

variable {nIni mTf pTf : ℕ}
  (Mhat : Matrix (Fin pTf) (Fin nIni ⊕ Fin mTf) ℝ) (wi : EuclideanSpace ℝ (Fin nIni))
  (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
  (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
  (Spred : Matrix (Fin pTf) (Fin pTf) ℝ)
  (P : Matrix (Fin nIni ⊕ Fin mTf) (Fin nIni ⊕ Fin mTf) ℝ)

/-- Mean-squared-error stochastic MPC (MSM-SMPC) objective from Subsection 7.1 (`main.tex`
lines 1023--1030):
$\|u_{\mathrm{f}} - u_{\mathrm{ref}}\|_R^2 +
\|\hat{M}[w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top]^\top - y_{\mathrm{ref}}\|_Q^2 +
\mathrm{tr}\!\left(Q \hat{\Sigma}^{\mathrm{p}}
\left(1 + \|[w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top]^\top\|_P^2\right)\right)$. -/
noncomputable def msmSmpcObjective (uf : EuclideanSpace ℝ (Fin mTf)) : ℝ :=
  let z := (EuclideanSpace.sumEquivProd).symm (wi, uf)
  weightedSqNorm R (uf - ur) + weightedSqNorm Q (Mhat.toEuclideanLin z - yr) +
    (Q * ((1 + weightedSqNormSum P z) • Spred)).trace

/-- Definitional unfolding of `msmSmpcObjective`. -/
theorem msmSmpcObjective_def (uf : EuclideanSpace ℝ (Fin mTf)) :
    msmSmpcObjective Mhat wi ur yr R Q Spred P uf =
      weightedSqNorm R (uf - ur) +
        weightedSqNorm Q
          (Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf)) - yr) +
        (Q * ((1 + weightedSqNormSum P
          ((EuclideanSpace.sumEquivProd).symm (wi, uf))) • Spred)).trace := rfl

/-- Scalar-factored form of `msmSmpcObjective`. -/
theorem msmSmpcObjective_eq_add_mul_trace (uf : EuclideanSpace ℝ (Fin mTf)) :
    msmSmpcObjective Mhat wi ur yr R Q Spred P uf =
      weightedSqNorm R (uf - ur) +
        weightedSqNorm Q
          (Mhat.toEuclideanLin ((EuclideanSpace.sumEquivProd).symm (wi, uf)) - yr) +
        (Q * Spred).trace *
          (1 + weightedSqNormSum P ((EuclideanSpace.sumEquivProd).symm (wi, uf))) := by
  rw [msmSmpcObjective_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- Convexity of `msmSmpcObjective` in $u_{\mathrm{f}}$ when $R \succeq 0$, $Q \succeq 0$,
$\hat{\Sigma}^{\mathrm{p}} \succeq 0$, and $P \succeq 0$. -/
theorem convexOn_msmSmpcObjective
    (hR : R.PosSemidef) (hQ : Q.PosSemidef) (hS : Spred.PosSemidef) (hP : P.PosSemidef) :
    ConvexOn ℝ Set.univ (msmSmpcObjective Mhat wi ur yr R Q Spred P) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  have htr_nonneg : 0 ≤ (Q * Spred).trace := by
    have h := trace_mul_transpose_mul_nonneg Q hQ Spred hS 1
    simpa only [Matrix.mul_one, transpose_one] using h
  have h1 := (convexOn_weightedSqNorm R hR).2
    (Set.mem_univ (u₁ - ur)) (Set.mem_univ (u₂ - ur)) ha hb hab
  rw [← affine_sub_comb u₁ u₂ ur hab] at h1
  set z₁ := (EuclideanSpace.sumEquivProd).symm (wi, u₁)
  set z₂ := (EuclideanSpace.sumEquivProd).symm (wi, u₂)
  have hz_comb : (EuclideanSpace.sumEquivProd).symm (wi, a • u₁ + b • u₂) = a • z₁ + b • z₂ :=
    sumEquivProd_symm_comb wi u₁ u₂ hab
  have hmu_comb : Mhat.toEuclideanLin (a • z₁ + b • z₂) - yr =
      a • (Mhat.toEuclideanLin z₁ - yr) + b • (Mhat.toEuclideanLin z₂ - yr) := by
    rw [map_add, map_smul, map_smul, affine_sub_comb _ _ yr hab]
  have h2 := (convexOn_weightedSqNorm Q hQ).2
    (Set.mem_univ (Mhat.toEuclideanLin z₁ - yr))
    (Set.mem_univ (Mhat.toEuclideanLin z₂ - yr)) ha hb hab
  have h3 := (convexOn_weightedSqNormSum hP).2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
  simp only [smul_eq_mul] at h1 h2 h3 ⊢
  have h3' : (Q * Spred).trace * (1 + weightedSqNormSum P (a • z₁ + b • z₂)) ≤
      a * ((Q * Spred).trace * (1 + weightedSqNormSum P z₁)) +
        b * ((Q * Spred).trace * (1 + weightedSqNormSum P z₂)) := by
    have hmul := mul_le_mul_of_nonneg_left h3 htr_nonneg
    have h1ab : (1 : ℝ) = a + b := hab.symm
    nlinarith
  simp only [msmSmpcObjective_eq_add_mul_trace, hz_comb, hmu_comb]; linarith

end MsmSmpc

end Papers.arxiv_2607_15949
