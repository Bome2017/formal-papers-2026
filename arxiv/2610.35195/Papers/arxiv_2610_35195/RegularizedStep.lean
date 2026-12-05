module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis, Matthias Voigt, "Global
   $\mathcal{O}\left(k^{-2}\right)$ Convergence of Multilevel Gradient-Regularized Newton
   Methods", arXiv:2610.35195, https://arxiv.org/abs/2610.35195. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2610_35195.Setup

import PaperLib.Optimization.HighOrder.Taylor
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Regularized Newton Step Descent and Gradient Stability

First-principles proofs under standard Lean axioms of the one-step function-value decrease,
reduced/full gradient stability, and full-gradient growth bounds for full-space and subspace
(coarse) gradient-regularized Newton updates, stated directly on `Matrix.toEuclideanLin`,
`Optimization.hessianMatrix`, and `Optimization.sublevelSet`.

## Main declarations

- `Papers.arxiv_2610_35195.coarseRegParam`, `Papers.arxiv_2610_35195.coarseDir`,
  `Papers.arxiv_2610_35195.coarseStep`: subspace gradient-regularized Newton update.
- `Papers.arxiv_2610_35195.fineStep`: full-space gradient-regularized Newton update.
- `Papers.arxiv_2610_35195.coarseStep_sub_ge_half_alpha_mul_norm_dir_sq`: quadratic step-norm
  lower bound $f(x) - f(x_+) \ge \frac{\alpha}{2} \|d\|^2$ on coarse steps.
- `Papers.arxiv_2610_35195.coarseStep_sub_ge`, `Papers.arxiv_2610_35195.fineStep_sub_ge`:
  function-value decrease bounds in terms of the next-step gradient norm.
- `Papers.arxiv_2610_35195.coarseStep_norm_toEuclideanLin_grad_le`,
  `Papers.arxiv_2610_35195.fineStep_norm_grad_le`: gradient norm stability bounds
  $\|R \nabla f(x_+)\| \le 2 \|R \nabla f(x)\|$ and $\|\nabla f(x_+)\| \le 2 \|\nabla f(x)\|$.
- `Papers.arxiv_2610_35195.coarseGradBound`,
  `Papers.arxiv_2610_35195.norm_grad_coarseStep_le`: uniform full-gradient growth bound across a
  coarse step with $\|R \nabla f(x)\| \ge \varepsilon$.

## Source correspondence

Anchored to `main_article.tex` (`arXiv:2610.35195`):
- Section 2: `opNorm_pos_of_rank_eq`, `coarseStep_sub_ge`,
  `fineStep_sub_ge`, `coarseStep_norm_toEuclideanLin_grad_le`, `fineStep_norm_grad_le`,
  `coarseGradBound`, `norm_grad_coarseStep_le`.
- Appendix A:
  `coarseStep_sub_ge_half_alpha_mul_norm_dir_sq`, `coarseStep_norm_dir_le`,
  `coarseStep_norm_toEuclideanLin_grad_le_two_mul_alpha`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35195

open Filter InnerProductSpace Matrix Optimization Set
open scoped Gradient Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Euclidean matrix action and regularized linear systems -/

section MatrixAction

variable {m n k : ℕ}

@[local simp, local grind =]
private lemma ofLp_toEuclideanLin_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := rfl

private lemma toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  ext i; simp

private lemma toEuclideanLin_mul_apply (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toLpLin_apply, mulVec_mulVec]

private lemma norm_toEuclideanLin_le (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ :=
  A.l2_opNorm_mulVec v

private lemma inner_toEuclideanLin_left (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin v, w⟫_ℝ = ⟪v, Aᵀ.toEuclideanLin w⟫_ℝ := by
  simp only [PiLp.inner_apply, ofLp_toEuclideanLin_apply, RCLike.inner_apply, conj_trivial]
  change w.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = (Aᵀ *ᵥ w.ofLp) ⬝ᵥ v.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma inner_toEuclideanLin_right (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪v, A.toEuclideanLin w⟫_ℝ = ⟪Aᵀ.toEuclideanLin v, w⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]

/-- A matrix `R : Matrix (Fin m) (Fin n) ℝ` of positive full row rank `0 < m` and `R.rank = m`
has strictly positive spectral norm `0 < ‖R‖`. -/
theorem opNorm_pos_of_rank_eq {R : Matrix (Fin m) (Fin n) ℝ} (hm : 0 < m) (hR : R.rank = m) :
    0 < ‖R‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  rw [h0, Matrix.rank_zero] at hR
  omega

private lemma norm_one_matrix_le (n : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ norm_one.le

/-- Adding a positive scalar multiple of the identity to a symmetric PSD matrix yields a
strictly positive definite matrix. -/
theorem posDef_add_smul_one {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    {α : ℝ} (hα : 0 < α) :
    (M + α • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    have hij : M j i = M i j := by simpa using hM.isHermitian.apply i j
    simp [hij, Matrix.one_apply, eq_comm]
  · rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul]
    have h1 : 0 ≤ star v ⬝ᵥ (M *ᵥ v) := hM.dotProduct_mulVec_nonneg v
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have h2 : 0 < star v ⬝ᵥ v := by
      rw [dotProduct]
      exact Finset.sum_pos' (fun i _ ↦ by simp [mul_self_nonneg])
        ⟨i₀, Finset.mem_univ i₀, by simp [mul_self_pos.mpr hi₀]⟩
    nlinarith

private lemma mulVec_inv_cancel_of_posDef {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (b : Fin m → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- Solution norm bound for `(M + α • 1)⁻¹ *ᵥ b` when `M` is symmetric PSD and `α > 0`. -/
theorem norm_inv_mulVec_le_of_posSemidef {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    {α : ℝ} (hα : 0 < α) (b : Fin m → ℝ) :
    ‖WithLp.toLp 2 ((M + α • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ b)‖ ≤
      ‖WithLp.toLp 2 b‖ / α := by
  set A : Matrix (Fin m) (Fin m) ℝ := M + α • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hA : A.PosDef := posDef_add_smul_one hM hα
  set v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A⁻¹ *ᵥ b)
  set rhs : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 b
  have hAv : A *ᵥ v.ofLp = rhs.ofLp := mulVec_inv_cancel_of_posDef hA b
  have hinner : α * ‖v‖ ^ 2 ≤ ⟪v, rhs⟫_ℝ := by
    have hv_inner : ⟪v, rhs⟫_ℝ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) + α * ‖v‖ ^ 2 := by
      rw [show rhs = A.toEuclideanLin v from by ext i; simp [hAv, rhs]]
      simp only [PiLp.inner_apply, ofLp_toEuclideanLin_apply, RCLike.inner_apply, conj_trivial, A,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have hMdot : ∑ x : Fin m, (M *ᵥ v.ofLp) x * v.ofLp x = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
        simp [dotProduct, mul_comm]
      have hnorm : ∑ x : Fin m, (α * v.ofLp x) * v.ofLp x = α * ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]; ring
      simp only [add_mul, Finset.sum_add_distrib, hMdot, hnorm]
    have hpsd : 0 ≤ v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by simpa using hM.dotProduct_mulVec_nonneg v.ofLp
    linarith
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hv_pos
  · change ‖v‖ ≤ ‖rhs‖ / α
    rw [← h0]; positivity
  · have hcs : ⟪v, rhs⟫_ℝ ≤ ‖v‖ * ‖rhs‖ := real_inner_le_norm v rhs
    have hle : α * ‖v‖ ≤ ‖rhs‖ := by nlinarith
    change ‖v‖ ≤ ‖rhs‖ / α
    exact (le_div_iff₀ hα).mpr (by linarith)

/-- Quadratic form identity for `d = -((M + α • 1)⁻¹ *ᵥ b)` when `M` is symmetric PSD and
`α > 0`. -/
theorem dotProduct_inv_mulVec_le_of_posSemidef {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef)
    {α : ℝ} (hα : 0 < α) (b : Fin m → ℝ) :
    let d : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (-((M + α • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ b))
    ⟪d, WithLp.toLp 2 b⟫_ℝ + (1 / 2 : ℝ) * ⟪d, M.toEuclideanLin d⟫_ℝ ≤ -α * ‖d‖ ^ 2 := by
  intro d
  set A : Matrix (Fin m) (Fin m) ℝ := M + α • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hA : A.PosDef := posDef_add_smul_one hM hα
  have hAd : A.toEuclideanLin d = -WithLp.toLp 2 b := by
    ext i
    simp only [ofLp_toEuclideanLin_apply, d, PiLp.neg_apply]
    change (A *ᵥ (-((A⁻¹ *ᵥ b)))) i = -(b i)
    rw [Matrix.mulVec_neg, mulVec_inv_cancel_of_posDef hA b, Pi.neg_apply]
  have hb : WithLp.toLp 2 b = -A.toEuclideanLin d := by rw [hAd, neg_neg]
  have hMdot : 0 ≤ ⟪d, M.toEuclideanLin d⟫_ℝ := by
    have h0 : 0 ≤ d.ofLp ⬝ᵥ (M *ᵥ d.ofLp) := by simpa using hM.dotProduct_mulVec_nonneg d.ofLp
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using h0
  have hAd_inner : ⟪d, A.toEuclideanLin d⟫_ℝ = ⟪d, M.toEuclideanLin d⟫_ℝ + α * ‖d‖ ^ 2 := by
    simp only [PiLp.inner_apply, ofLp_toEuclideanLin_apply, RCLike.inner_apply, conj_trivial, A,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hnorm : ∑ x : Fin m, (α * d.ofLp x) * d.ofLp x = α * ‖d‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; ring
    simp only [add_mul, Finset.sum_add_distrib, hnorm]
  rw [hb, inner_neg_right, hAd_inner]
  linarith

end MatrixAction

/-! ### Quadratic Taylor remainder bounds -/

section QuadraticTaylor

variable {n : ℕ}

private lemma hasFDerivAt_innerSL_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (∇ f x)) x := by
  convert hf.hasFDerivAt using 1
  ext u
  rw [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply]

private lemma highOrderTaylorPoly_two_eq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ 2 f) (z x : EuclideanSpace ℝ (Fin n)) :
    highOrderTaylorPoly f 2 z x =
      f z + ⟪∇ f z, x - z⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - z, (hessianMatrix f z).toEuclideanLin (x - z)⟫_ℝ := by
  rw [highOrderTaylorPoly_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDirectionalDeriv_zero,
    one_mul, Nat.factorial_one, iteratedDirectionalDeriv_one, Nat.factorial_two,
    Nat.cast_ofNat]
  have h1 : fderiv ℝ f z (x - z) = ⟪∇ f z, x - z⟫_ℝ := by
    rw [(hasFDerivAt_innerSL_gradient (hf.differentiable (by simp) z)).fderiv, innerSL_apply_apply]
  have h2 : iteratedDirectionalDeriv f 2 z (x - z) =
      ⟪x - z, (hessianMatrix f z).toEuclideanLin (x - z)⟫_ℝ := by
    rw [iteratedDirectionalDeriv_two]
    have hhop : fderiv ℝ (fderiv ℝ f) z (x - z) (x - z) =
        ⟪TauCeti.hessianOperator f z (x - z), x - z⟫_ℝ :=
      (TauCeti.inner_hessianOperator_left f z (x - z) (x - z)).symm
    rw [hhop, ← toEuclideanLin_hessianMatrix_apply hf, real_inner_comm]
  rw [h1, h2]

private lemma hasFDerivAt_highOrderTaylorPoly_two (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ 2 f) (z x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ highOrderTaylorPoly f 2 z y)
      (innerSL ℝ (∇ f z + (hessianMatrix f z).toEuclideanLin (x - z))) x := by
  have heq : (fun y ↦ highOrderTaylorPoly f 2 z y) = fun y ↦
      f z + ⟪∇ f z, y - z⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - z, (hessianMatrix f z).toEuclideanLin (y - z)⟫_ℝ :=
    funext (highOrderTaylorPoly_two_eq f hf z)
  rw [heq]
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f z + ⟪∇ f z, y - z⟫_ℝ)
      (innerSL ℝ (∇ f z)) x := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - z)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const z
    simpa using ((innerSL ℝ (∇ f z)).hasFDerivAt.comp x hsub).const_add (f z)
  set T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f z)
  have hT_symm : IsSelfAdjoint T := by
    dsimp [T]
    rw [toEuclideanCLM_hessianMatrix hf]
    exact (hf.contDiffAt (x := z)).isSelfAdjoint_hessianOperator
  have hd2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ⟪y - z, (hessianMatrix f z).toEuclideanLin (y - z)⟫_ℝ)
      (innerSL ℝ ((hessianMatrix f z).toEuclideanLin (x - z))) x := by
    have hquad : ∀ y : EuclideanSpace ℝ (Fin n),
        (1 / 2 : ℝ) * ⟪y - z, (hessianMatrix f z).toEuclideanLin (y - z)⟫_ℝ =
          (1 / 2 : ℝ) * ⟪y - z, T (y - z)⟫_ℝ := fun y ↦ by
      dsimp [T]; rw [Matrix.toEuclideanCLM_apply]
    simp_rw [hquad]
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - z)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const z
    have hbil := (HasFDerivAt.inner ℝ hsub (T.hasFDerivAt.comp x hsub)).const_mul (1 / 2 : ℝ)
    refine hbil.congr_fderiv ?_
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul,
      Function.comp_apply]
    have hadj : ⟪x - z, T u⟫_ℝ = ⟪T (x - z), u⟫_ℝ := (hT_symm.isSymmetric (x - z) u).symm
    have hTu : T (x - z) = (hessianMatrix f z).toEuclideanLin (x - z) := by
      dsimp [T]; rw [Matrix.toEuclideanCLM_apply]
    rw [hadj, hTu, real_inner_comm u]
    ring
  convert hd1.add hd2 using 1
  rw [map_add]

/-- Second-order Taylor upper bound for `C²` functions with `L`-Lipschitz Hessian. -/
theorem sub_taylor_quad_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (z x : EuclideanSpace ℝ (Fin n)) :
    f x ≤ f z + ⟪∇ f z, x - z⟫_ℝ +
      (1 / 2 : ℝ) * ⟪x - z, (hessianMatrix f z).toEuclideanLin (x - z)⟫_ℝ +
      (L / 6) * ‖x - z‖ ^ 3 := by
  have hhlip := (hasLipschitzIteratedFDeriv_two_of_hessian_lip hL hlip).hasLipschitzIteratedDeriv
  have hle := hhlip.le_highOrderTaylorPoly_add (by norm_num : 1 ≤ 2) hf z x
  rw [highOrderTaylorPoly_two_eq f hf z x] at hle
  norm_num at hle ⊢
  exact hle

/-- Second-order gradient Taylor remainder bound for `C²` functions with `L`-Lipschitz Hessian. -/
theorem norm_gradient_sub_taylor_quad_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (z x : EuclideanSpace ℝ (Fin n)) :
    ‖∇ f x - (∇ f z + (hessianMatrix f z).toEuclideanLin (x - z))‖ ≤ (L / 2) * ‖x - z‖ ^ 2 := by
  have hhlip := hasLipschitzIteratedFDeriv_two_of_hessian_lip hL hlip
  have hrem := hhlip.norm_sub_grad_le (by norm_num : 1 ≤ 2) hf
    (hasFDerivAt_innerSL_gradient (hf.differentiable (by simp) x))
    (hasFDerivAt_highOrderTaylorPoly_two f hf z x)
  norm_num at hrem ⊢
  exact hrem

end QuadraticTaylor

/-! ### Coarse and fine gradient-regularized Newton updates -/

section RegularizedUpdates

variable {d n : ℕ}

/-- Gradient regularization parameter $\alpha = \sqrt{\omega^3 L \|g_R\| / 2}$ for a subspace
step. -/
noncomputable def coarseRegParam (L ω : ℝ) (gR : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (ω ^ 3 * L * ‖gR‖ / 2)

theorem coarseRegParam_def (L ω : ℝ) (gR : EuclideanSpace ℝ (Fin d)) :
    coarseRegParam L ω gR = Real.sqrt (ω ^ 3 * L * ‖gR‖ / 2) := rfl

theorem coarseRegParam_nonneg (L ω : ℝ) (gR : EuclideanSpace ℝ (Fin d)) :
    0 ≤ coarseRegParam L ω gR :=
  Real.sqrt_nonneg _

theorem coarseRegParam_pos {L ω : ℝ} (hL : 0 < L) (hω : 0 < ω)
    {gR : EuclideanSpace ℝ (Fin d)} (hgR : gR ≠ 0) :
    0 < coarseRegParam L ω gR := by
  rw [coarseRegParam_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Coarse-space Newton direction
$d = -(R \nabla^2 f(x) R^\top + \alpha I_d)^{-1} R \nabla f(x)$. -/
noncomputable def coarseDir (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin d) :=
  let gR := R.toEuclideanLin (∇ f x)
  let α := coarseRegParam L ‖R‖ gR
  WithLp.toLp 2
    (-((R * hessianMatrix f x * Rᵀ + α • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ gR.ofLp))

theorem coarseDir_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coarseDir f L R x =
      let gR := R.toEuclideanLin (∇ f x)
      let α := coarseRegParam L ‖R‖ gR
      WithLp.toLp 2
        (-((R * hessianMatrix f x * Rᵀ + α • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ gR.ofLp)) :=
  rfl

/-- Subspace gradient-regularized Newton step
$x_+ = x - R^\top (R \nabla^2 f(x) R^\top + \alpha I_d)^{-1} R \nabla f(x)$. -/
noncomputable def coarseStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + Rᵀ.toEuclideanLin (coarseDir f L R x)

theorem coarseStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coarseStep f L R x = x + Rᵀ.toEuclideanLin (coarseDir f L R x) := rfl

/-- Full-space gradient-regularized Newton step
$x_+ = x - (\nabla^2 f(x) + \sqrt{L \|\nabla f(x)\| / 2}\, I_n)^{-1} \nabla f(x)$. -/
noncomputable def fineStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let α := Real.sqrt (L * ‖∇ f x‖ / 2)
  x - WithLp.toLp 2
    ((hessianMatrix f x + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (∇ f x).ofLp)

theorem fineStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fineStep f L x =
      let α := Real.sqrt (L * ‖∇ f x‖ / 2)
      x - WithLp.toLp 2
        ((hessianMatrix f x + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (∇ f x).ofLp) :=
  rfl

/-- When the restricted gradient $R \nabla f(x)$ vanishes, `coarseDir` is zero. -/
theorem coarseDir_of_toEuclideanLin_grad_eq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hgR : R.toEuclideanLin (∇ f x) = 0) :
    coarseDir f L R x = 0 := by
  ext i; simp [coarseDir, hgR]

/-- When the restricted gradient $R \nabla f(x)$ vanishes, `coarseStep` leaves `x` fixed. -/
theorem coarseStep_of_toEuclideanLin_grad_eq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hgR : R.toEuclideanLin (∇ f x) = 0) :
    coarseStep f L R x = x := by
  rw [coarseStep_def, coarseDir_of_toEuclideanLin_grad_eq_zero f L R hgR, map_zero, add_zero]

/-- At a stationary point $\nabla f(x) = 0$, `fineStep` leaves `x` fixed. -/
theorem fineStep_of_grad_eq_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∇ f x = 0) :
    fineStep f L x = x := by
  ext i; simp [fineStep, hg]

private lemma norm_pos_of_toEuclideanLin_ne_zero {R : Matrix (Fin d) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hRv : R.toEuclideanLin v ≠ 0) :
    0 < ‖R‖ := by
  refine norm_pos_iff.mpr fun hR0 ↦ hRv ?_
  ext i; simp [hR0]

private lemma generalized_step_bounds {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) {ω : ℝ} (hRω : ‖R‖ ≤ ω)
    (x : EuclideanSpace ℝ (Fin n)) (hgR : R.toEuclideanLin (∇ f x) ≠ 0) :
    let gR := R.toEuclideanLin (∇ f x)
    let α := coarseRegParam L ω gR
    let dir : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2
        (-((R * hessianMatrix f x * Rᵀ + α • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ gR.ofLp))
    let x_plus := x + Rᵀ.toEuclideanLin dir
    ‖dir‖ ≤ ‖gR‖ / α ∧
      ‖R.toEuclideanLin (∇ f x_plus)‖ ≤ 2 * α * ‖dir‖ ∧
      ‖R.toEuclideanLin (∇ f x_plus)‖ ≤ 2 * ‖gR‖ ∧
      (2 / 3 : ℝ) * α * ‖dir‖ ^ 2 ≤ f x - f x_plus := by
  intro gR α dir x_plus
  have hω_pos : 0 < ω := lt_of_lt_of_le (norm_pos_of_toEuclideanLin_ne_zero hgR) hRω
  have hα_pos : 0 < α := coarseRegParam_pos hL hω_pos hgR
  have hH_psd : (hessianMatrix f x).PosSemidef := posSemidef_hessianMatrix hf hconv x
  have hRHR_psd : (R * hessianMatrix f x * Rᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH_psd.mul_mul_conjTranspose_same R
  have hdir_norm : ‖dir‖ ≤ ‖gR‖ / α := by
    have hnorm := norm_inv_mulVec_le_of_posSemidef hRHR_psd hα_pos gR.ofLp
    have hdir_eq : ‖dir‖ =
        ‖WithLp.toLp 2
          ((R * hessianMatrix f x * Rᵀ + α • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ gR.ofLp)‖ := by
      have hneg : dir =
          -WithLp.toLp 2
            ((R * hessianMatrix f x * Rᵀ + α • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *ᵥ gR.ofLp) := by
        ext i; rfl
      rw [hneg, norm_neg]
    simpa [hdir_eq] using hnorm
  have hstep_norm : ‖x_plus - x‖ ≤ ω * ‖dir‖ := by
    rw [show x_plus - x = Rᵀ.toEuclideanLin dir by simp [x_plus]]
    calc ‖Rᵀ.toEuclideanLin dir‖ ≤ ‖Rᵀ‖ * ‖dir‖ := norm_toEuclideanLin_le Rᵀ dir
      _ = ‖R‖ * ‖dir‖ := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            congrArg (· * ‖dir‖) (Matrix.l2_opNorm_conjTranspose R)
      _ ≤ ω * ‖dir‖ := mul_le_mul_of_nonneg_right hRω (norm_nonneg dir)
  have hα_sq : α ^ 2 = ω ^ 3 * L * ‖gR‖ / 2 := by
    dsimp [α]; rw [coarseRegParam_def, Real.sq_sqrt (by positivity)]
  have hcoeff_le : (ω ^ 3 * L / 2) * ‖dir‖ ≤ α := by
    calc (ω ^ 3 * L / 2) * ‖dir‖ ≤ (ω ^ 3 * L / 2) * (‖gR‖ / α) :=
          mul_le_mul_of_nonneg_left hdir_norm (by positivity)
      _ = (ω ^ 3 * L * ‖gR‖ / 2) / α := by ring
      _ = α ^ 2 / α := by rw [hα_sq]
      _ = α := by rw [sq, mul_div_cancel_right₀ _ hα_pos.ne']
  have hgrad_sys : gR + (R * hessianMatrix f x * Rᵀ).toEuclideanLin dir = -(α • dir) := by
    set A : Matrix (Fin d) (Fin d) ℝ :=
      R * hessianMatrix f x * Rᵀ + α • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hA : A.PosDef := posDef_add_smul_one hRHR_psd hα_pos
    have hAd : A.toEuclideanLin dir = -gR := by
      ext i
      simp only [ofLp_toEuclideanLin_apply, dir, PiLp.neg_apply]
      change (A *ᵥ (-((A⁻¹ *ᵥ gR.ofLp)))) i = -(gR.ofLp i)
      rw [Matrix.mulVec_neg, mulVec_inv_cancel_of_posDef hA gR.ofLp, Pi.neg_apply]
    have hsum : A.toEuclideanLin dir =
        (R * hessianMatrix f x * Rᵀ).toEuclideanLin dir + α • dir := by
      ext i; simp [A]
    rw [hsum] at hAd
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hAd
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hi ⊢
    linarith
  have hgrad_plus : ‖R.toEuclideanLin (∇ f x_plus)‖ ≤ 2 * α * ‖dir‖ := by
    have hsplit : R.toEuclideanLin (∇ f x_plus) =
        R.toEuclideanLin (∇ f x_plus - (∇ f x + (hessianMatrix f x).toEuclideanLin (x_plus - x))) -
          α • dir := by
      have hlin : R.toEuclideanLin (∇ f x + (hessianMatrix f x).toEuclideanLin (x_plus - x)) =
          -(α • dir) := by
        rw [map_add]
        have hmul : R.toEuclideanLin ((hessianMatrix f x).toEuclideanLin (x_plus - x)) =
            (R * hessianMatrix f x * Rᵀ).toEuclideanLin dir := by
          rw [show x_plus - x = Rᵀ.toEuclideanLin dir by simp [x_plus],
            ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
        rw [hmul]
        exact hgrad_sys
      rw [map_sub, hlin]; abel
    rw [hsplit]
    have hrem :
        ‖R.toEuclideanLin
          (∇ f x_plus - (∇ f x + (hessianMatrix f x).toEuclideanLin (x_plus - x)))‖ ≤
          α * ‖dir‖ := by
      calc ‖R.toEuclideanLin
              (∇ f x_plus - (∇ f x + (hessianMatrix f x).toEuclideanLin (x_plus - x)))‖
          ≤ ‖R‖ * ‖∇ f x_plus - (∇ f x + (hessianMatrix f x).toEuclideanLin (x_plus - x))‖ :=
            norm_toEuclideanLin_le R _
        _ ≤ ω * ((L / 2) * ‖x_plus - x‖ ^ 2) :=
            mul_le_mul hRω (norm_gradient_sub_taylor_quad_le hf hL.le hlip x x_plus)
              (norm_nonneg _) hω_pos.le
        _ ≤ ω * ((L / 2) * (ω * ‖dir‖) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2)
                (by positivity)) hω_pos.le
        _ = ((ω ^ 3 * L / 2) * ‖dir‖) * ‖dir‖ := by ring
        _ ≤ α * ‖dir‖ := mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg dir)
    calc ‖R.toEuclideanLin
            (∇ f x_plus - (∇ f x + (hessianMatrix f x).toEuclideanLin (x_plus - x))) - α • dir‖
        ≤ ‖R.toEuclideanLin
            (∇ f x_plus - (∇ f x + (hessianMatrix f x).toEuclideanLin (x_plus - x)))‖ +
            ‖α • dir‖ := norm_sub_le _ _
      _ ≤ α * ‖dir‖ + α * ‖dir‖ := by
          rw [norm_smul, Real.norm_of_nonneg hα_pos.le]; linarith
      _ = 2 * α * ‖dir‖ := by ring
  have hgrad_two : ‖R.toEuclideanLin (∇ f x_plus)‖ ≤ 2 * ‖gR‖ := by
    calc ‖R.toEuclideanLin (∇ f x_plus)‖ ≤ 2 * α * ‖dir‖ := hgrad_plus
      _ ≤ 2 * α * (‖gR‖ / α) := mul_le_mul_of_nonneg_left hdir_norm (by positivity)
      _ = 2 * ‖gR‖ := by rw [mul_assoc, mul_div_cancel₀ _ hα_pos.ne']
  have hdesc : (2 / 3 : ℝ) * α * ‖dir‖ ^ 2 ≤ f x - f x_plus := by
    have htay := sub_taylor_quad_le hf hL.le hlip x x_plus
    have hinner1 : ⟪∇ f x, x_plus - x⟫_ℝ = ⟪dir, gR⟫_ℝ := by
      rw [show x_plus - x = Rᵀ.toEuclideanLin dir by simp [x_plus], inner_toEuclideanLin_right,
        Matrix.transpose_transpose, real_inner_comm]
    have hinner2 : ⟪x_plus - x, (hessianMatrix f x).toEuclideanLin (x_plus - x)⟫_ℝ =
        ⟪dir, (R * hessianMatrix f x * Rᵀ).toEuclideanLin dir⟫_ℝ := by
      rw [show x_plus - x = Rᵀ.toEuclideanLin dir by simp [x_plus], inner_toEuclideanLin_left,
        Matrix.transpose_transpose, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
    have hquad_dot : ⟪dir, gR⟫_ℝ +
        (1 / 2 : ℝ) * ⟪dir, (R * hessianMatrix f x * Rᵀ).toEuclideanLin dir⟫_ℝ ≤ -α * ‖dir‖ ^ 2 :=
      dotProduct_inv_mulVec_le_of_posSemidef hRHR_psd hα_pos gR.ofLp
    have hcubic : (L / 6) * ‖x_plus - x‖ ^ 3 ≤ (1 / 3 : ℝ) * α * ‖dir‖ ^ 2 := by
      calc (L / 6) * ‖x_plus - x‖ ^ 3
          ≤ (L / 6) * (ω * ‖dir‖) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hstep_norm 3)
              (by positivity)
        _ = (1 / 3 : ℝ) * ((ω ^ 3 * L / 2) * ‖dir‖) * ‖dir‖ ^ 2 := by ring
        _ ≤ (1 / 3 : ℝ) * α * ‖dir‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcoeff_le (by positivity)) (sq_nonneg _)
    rw [hinner1, hinner2] at htay
    linarith
  exact ⟨hdir_norm, hgrad_plus, hgrad_two, hdesc⟩

/-- Bound on the coarse step norm $\|d\| \le \|R \nabla f(x)\| / \alpha$ when
$R \nabla f(x) \ne 0$. -/
theorem coarseStep_norm_dir_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hgR : R.toEuclideanLin (∇ f x) ≠ 0) :
    ‖coarseDir f L R x‖ ≤
      ‖R.toEuclideanLin (∇ f x)‖ / coarseRegParam L ‖R‖ (R.toEuclideanLin (∇ f x)) :=
  (generalized_step_bounds hf hconv hL hlip R le_rfl x hgR).1

/-- Bound $\|R \nabla f(x_+)\| \le 2 \alpha \|d\|$ for a coarse regularized Newton step when
$R \nabla f(x) \ne 0$. -/
theorem coarseStep_norm_toEuclideanLin_grad_le_two_mul_alpha {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hgR : R.toEuclideanLin (∇ f x) ≠ 0) :
    ‖R.toEuclideanLin (∇ f (coarseStep f L R x))‖ ≤
      2 * coarseRegParam L ‖R‖ (R.toEuclideanLin (∇ f x)) * ‖coarseDir f L R x‖ :=
  (generalized_step_bounds hf hconv hL hlip R le_rfl x hgR).2.1

/-- Reduced-gradient stability $\|R \nabla f(x_+)\| \le 2 \|R \nabla f(x)\|$ for any coarse step. -/
theorem coarseStep_norm_toEuclideanLin_grad_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖R.toEuclideanLin (∇ f (coarseStep f L R x))‖ ≤ 2 * ‖R.toEuclideanLin (∇ f x)‖ := by
  by_cases hgR : R.toEuclideanLin (∇ f x) = 0
  · rw [coarseStep_of_toEuclideanLin_grad_eq_zero f L R hgR, hgR, norm_zero, mul_zero]
  · exact (generalized_step_bounds hf hconv hL hlip R le_rfl x hgR).2.2.1

/-- Quadratic step-norm descent $f(x) - f(x_+) \ge \frac{\alpha}{2} \|d\|^2$ on coarse steps. -/
theorem coarseStep_sub_ge_half_alpha_mul_norm_dir_sq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (coarseRegParam L ‖R‖ (R.toEuclideanLin (∇ f x)) / 2) * ‖coarseDir f L R x‖ ^ 2 ≤
      f x - f (coarseStep f L R x) := by
  by_cases hgR : R.toEuclideanLin (∇ f x) = 0
  · rw [coarseStep_of_toEuclideanLin_grad_eq_zero f L R hgR,
      coarseDir_of_toEuclideanLin_grad_eq_zero f L R hgR]
    simp
  · have hdesc := (generalized_step_bounds hf hconv hL hlip R le_rfl x hgR).2.2.2
    change (2 / 3 : ℝ) * coarseRegParam L ‖R‖ (R.toEuclideanLin (∇ f x)) *
        ‖coarseDir f L R x‖ ^ 2 ≤
      f x - f (coarseStep f L R x) at hdesc
    have hα_nn : 0 ≤ coarseRegParam L ‖R‖ (R.toEuclideanLin (∇ f x)) :=
      coarseRegParam_nonneg L ‖R‖ (R.toEuclideanLin (∇ f x))
    nlinarith [sq_nonneg ‖coarseDir f L R x‖]

/-- Subspace regularized Newton descent estimate whenever $R \nabla f(x) \ne 0$:
$f(x) - f(x_+) \ge \frac{\|R \nabla f(x_+)\|^2}{8 \sqrt{\|R\|^3 L \|R \nabla f(x)\| / 2}}$. -/
theorem coarseStep_sub_ge {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hgR : R.toEuclideanLin (∇ f x) ≠ 0) :
    ‖R.toEuclideanLin (∇ f (coarseStep f L R x))‖ ^ 2 /
        (8 * Real.sqrt (‖R‖ ^ 3 * L * ‖R.toEuclideanLin (∇ f x)‖ / 2)) ≤
      f x - f (coarseStep f L R x) := by
  obtain ⟨_, hgrad, _, hdesc⟩ := generalized_step_bounds hf hconv hL hlip R le_rfl x hgR
  set α := coarseRegParam L ‖R‖ (R.toEuclideanLin (∇ f x))
  have hα_pos : 0 < α :=
    coarseRegParam_pos hL (norm_pos_of_toEuclideanLin_ne_zero hgR) hgR
  have hsq :
      ‖R.toEuclideanLin (∇ f (coarseStep f L R x))‖ ^ 2 ≤ 4 * α ^ 2 * ‖coarseDir f L R x‖ ^ 2 := by
    calc ‖R.toEuclideanLin (∇ f (coarseStep f L R x))‖ ^ 2
        ≤ (2 * α * ‖coarseDir f L R x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
      _ = 4 * α ^ 2 * ‖coarseDir f L R x‖ ^ 2 := by ring
  have hdiv : ‖R.toEuclideanLin (∇ f (coarseStep f L R x))‖ ^ 2 / (8 * α) ≤
      (1 / 2 : ℝ) * α * ‖coarseDir f L R x‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc ‖R.toEuclideanLin (∇ f (coarseStep f L R x))‖ ^ 2
        ≤ 4 * α ^ 2 * ‖coarseDir f L R x‖ ^ 2 := hsq
      _ = (1 / 2 : ℝ) * α * ‖coarseDir f L R x‖ ^ 2 * (8 * α) := by ring
  have hle :
      (1 / 2 : ℝ) * α * ‖coarseDir f L R x‖ ^ 2 ≤ (2 / 3 : ℝ) * α * ‖coarseDir f L R x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖coarseDir f L R x‖]
  exact hdiv.trans (hle.trans hdesc)

/-- Monotonicity of function values along a coarse regularized Newton step. -/
theorem coarseStep_monotone {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    f (coarseStep f L R x) ≤ f x := by
  have h := mul_nonneg (div_nonneg (coarseRegParam_nonneg L ‖R‖ (R.toEuclideanLin (∇ f x)))
    zero_le_two) (sq_nonneg ‖coarseDir f L R x‖)
  linarith [coarseStep_sub_ge_half_alpha_mul_norm_dir_sq hf hconv hL hlip R x]

private lemma fineStep_eq_generalized (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fineStep f L x =
      x + (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ.toEuclideanLin
        (WithLp.toLp 2
          (-(((1 : Matrix (Fin n) (Fin n) ℝ) * hessianMatrix f x *
              (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ +
            coarseRegParam L 1 ((1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (∇ f x)) •
              (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
            ((1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (∇ f x)).ofLp))) := by
  ext i
  simp [fineStep, coarseRegParam, sub_eq_add_neg]

/-- Full-space gradient stability $\|\nabla f(x_+)\| \le 2 \|\nabla f(x)\|$ for any fine step. -/
theorem fineStep_norm_grad_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖∇ f (fineStep f L x)‖ ≤ 2 * ‖∇ f x‖ := by
  by_cases hg : ∇ f x = 0
  · rw [fineStep_of_grad_eq_zero f L hg, hg, norm_zero, mul_zero]
  · have hg1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (∇ f x) ≠ 0 := by simpa using hg
    have htwo := (generalized_step_bounds hf hconv hL hlip (1 : Matrix (Fin n) (Fin n) ℝ)
      (norm_one_matrix_le n) x hg1).2.2.1
    rw [← fineStep_eq_generalized] at htwo
    simpa using htwo

/-- Full-space regularized Newton descent estimate whenever $\nabla f(x) \ne 0$:
$f(x) - f(x_+) \ge \frac{\|\nabla f(x_+)\|^2}{6 \sqrt{L \|\nabla f(x)\| / 2}}$. -/
theorem fineStep_sub_ge {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∇ f x ≠ 0) :
    ‖∇ f (fineStep f L x)‖ ^ 2 / (6 * Real.sqrt (L * ‖∇ f x‖ / 2)) ≤
      f x - f (fineStep f L x) := by
  have hg1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (∇ f x) ≠ 0 := by simpa using hg
  obtain ⟨_, hgrad, _, hdesc⟩ := generalized_step_bounds hf hconv hL hlip
    (1 : Matrix (Fin n) (Fin n) ℝ) (norm_one_matrix_le n) x hg1
  rw [← fineStep_eq_generalized] at hgrad hdesc
  simp only [toEuclideanLin_one_apply, one_mul, Matrix.transpose_one, mul_one] at hgrad hdesc
  set α := coarseRegParam L 1 (∇ f x)
  have hα_pos : 0 < α := coarseRegParam_pos hL one_pos hg
  set dir := WithLp.toLp 2
    (-((hessianMatrix f x + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (∇ f x).ofLp))
  have hsq : ‖∇ f (fineStep f L x)‖ ^ 2 ≤ 4 * α ^ 2 * ‖dir‖ ^ 2 := by
    calc ‖∇ f (fineStep f L x)‖ ^ 2 ≤ (2 * α * ‖dir‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgrad 2
      _ = 4 * α ^ 2 * ‖dir‖ ^ 2 := by ring
  have hdiv : ‖∇ f (fineStep f L x)‖ ^ 2 / (6 * α) ≤ (2 / 3 : ℝ) * α * ‖dir‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc ‖∇ f (fineStep f L x)‖ ^ 2 ≤ 4 * α ^ 2 * ‖dir‖ ^ 2 := hsq
      _ = (2 / 3 : ℝ) * α * ‖dir‖ ^ 2 * (6 * α) := by ring
  have hα_eq : α = Real.sqrt (L * ‖∇ f x‖ / 2) := by simp [α, coarseRegParam_def]
  rw [← hα_eq]
  exact hdiv.trans hdesc

/-- Monotonicity of function values along a full-space regularized Newton step. -/
theorem fineStep_monotone {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin n)) :
    f (fineStep f L x) ≤ f x := by
  by_cases hg : ∇ f x = 0
  · rw [fineStep_of_grad_eq_zero f L hg]
  · have h := (div_nonneg (sq_nonneg ‖∇ f (fineStep f L x)‖) (by positivity)).trans
      (fineStep_sub_ge hf hconv hL hlip hg)
    linarith

/-! ### Single-step full-gradient growth bound across coarse updates -/

/-- Full-gradient amplification factor
$M_{\mathcal{C}} = 1 + \frac{H \sqrt{2 \|R\|}}{\sqrt{L \varepsilon}}$ for a coarse step on
$\mathcal{L}(x_0)$ with restricted gradient norm at least $\varepsilon$. -/
noncomputable def coarseGradBound (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (L ε : ℝ) (R : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  1 + hessianSup f x₀ * Real.sqrt (2 * ‖R‖) / Real.sqrt (L * ε)

theorem coarseGradBound_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (L ε : ℝ) (R : Matrix (Fin d) (Fin n) ℝ) :
    coarseGradBound f x₀ L ε R =
      1 + hessianSup f x₀ * Real.sqrt (2 * ‖R‖) / Real.sqrt (L * ε) := rfl

/-- `coarseGradBound` is always at least `1`. -/
theorem one_le_coarseGradBound (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (L ε : ℝ) (R : Matrix (Fin d) (Fin n) ℝ) :
    1 ≤ coarseGradBound f x₀ L ε R := by
  rw [coarseGradBound_def]
  have h1 := hessianSup_nonneg f x₀
  have h2 : 0 ≤ Real.sqrt (2 * ‖R‖) := Real.sqrt_nonneg _
  have h3 : 0 ≤ Real.sqrt (L * ε) := Real.sqrt_nonneg _
  linarith [div_nonneg (mul_nonneg h1 h2) h3]

private lemma div_sqrt_cube_eq {ω L ε : ℝ} (hω : 0 < ω) (hL : 0 < L) (hε : 0 < ε) :
    ω ^ 2 / Real.sqrt (ω ^ 3 * L * ε / 2) = Real.sqrt (2 * ω) / Real.sqrt (L * ε) := by
  refine (sq_eq_sq₀ (div_nonneg (sq_nonneg ω) (Real.sqrt_nonneg _))
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

/-- Single-step full-gradient stability $\|\nabla f(x_+)\| \le M_{\mathcal{C}} \|\nabla f(x)\|$
across any coarse step from $x \in \mathcal{L}(x_0)$ with
$\|R \nabla f(x)\| \ge \varepsilon > 0$. -/
theorem norm_grad_coarseStep_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbd : Bornology.IsBounded (sublevelSet f x₀)) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : Matrix (Fin d) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sublevelSet f x₀)
    (hRε : ε ≤ ‖R.toEuclideanLin (∇ f x)‖) :
    ‖∇ f (coarseStep f L R x)‖ ≤ coarseGradBound f x₀ L ε R * ‖∇ f x‖ := by
  have hx_plus : coarseStep f L R x ∈ sublevelSet f x₀ :=
    (coarseStep_monotone hf hconv hL hlip R x).trans ((mem_sublevelSet_iff f x₀ x).mp hx)
  have hgrad_diff := norm_gradient_sub_le_hessianSup_mul hf hconv hbd hx hx_plus
  have hgR_pos : 0 < ‖R.toEuclideanLin (∇ f x)‖ := hε.trans_le hRε
  have hgR_ne : R.toEuclideanLin (∇ f x) ≠ 0 := norm_pos_iff.mp hgR_pos
  have hR_pos : 0 < ‖R‖ := norm_pos_of_toEuclideanLin_ne_zero hgR_ne
  have hreg_ge : Real.sqrt (‖R‖ ^ 3 * L * ε / 2) ≤
      coarseRegParam L ‖R‖ (R.toEuclideanLin (∇ f x)) := by
    rw [coarseRegParam_def]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRε (by positivity)) zero_le_two)
  have hreg_pos : 0 < Real.sqrt (‖R‖ ^ 3 * L * ε / 2) := Real.sqrt_pos.mpr (by positivity)
  have hRt : ‖Rᵀ‖ = ‖R‖ := Matrix.l2_opNorm_conjTranspose R
  have hstep_le : ‖coarseStep f L R x - x‖ ≤
      (Real.sqrt (2 * ‖R‖) / Real.sqrt (L * ε)) * ‖∇ f x‖ := by
    rw [coarseStep_def, add_sub_cancel_left]
    calc ‖Rᵀ.toEuclideanLin (coarseDir f L R x)‖
        ≤ ‖Rᵀ‖ * ‖coarseDir f L R x‖ := norm_toEuclideanLin_le Rᵀ _
      _ = ‖R‖ * ‖coarseDir f L R x‖ := by rw [hRt]
      _ ≤ ‖R‖ * (‖R.toEuclideanLin (∇ f x)‖ /
            coarseRegParam L ‖R‖ (R.toEuclideanLin (∇ f x))) :=
          mul_le_mul_of_nonneg_left (coarseStep_norm_dir_le hf hconv hL hlip R x hgR_ne) hR_pos.le
      _ ≤ ‖R‖ * ((‖R‖ * ‖∇ f x‖) / Real.sqrt (‖R‖ ^ 3 * L * ε / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
            (norm_toEuclideanLin_le R (∇ f x)) hreg_pos hreg_ge) hR_pos.le
      _ = (‖R‖ ^ 2 / Real.sqrt (‖R‖ ^ 3 * L * ε / 2)) * ‖∇ f x‖ := by ring
      _ = (Real.sqrt (2 * ‖R‖) / Real.sqrt (L * ε)) * ‖∇ f x‖ := by
          rw [div_sqrt_cube_eq hR_pos hL hε]
  rw [coarseGradBound_def]
  calc ‖∇ f (coarseStep f L R x)‖
      ≤ ‖∇ f (coarseStep f L R x) - ∇ f x‖ + ‖∇ f x‖ := norm_le_norm_sub_add _ _
    _ ≤ hessianSup f x₀ * ‖coarseStep f L R x - x‖ + ‖∇ f x‖ := add_le_add hgrad_diff le_rfl
    _ ≤ hessianSup f x₀ * ((Real.sqrt (2 * ‖R‖) / Real.sqrt (L * ε)) * ‖∇ f x‖) + ‖∇ f x‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hstep_le (hessianSup_nonneg f x₀)) le_rfl
    _ = (1 + hessianSup f x₀ * Real.sqrt (2 * ‖R‖) / Real.sqrt (L * ε)) * ‖∇ f x‖ := by ring

end RegularizedUpdates

end Papers.arxiv_2610_35195
