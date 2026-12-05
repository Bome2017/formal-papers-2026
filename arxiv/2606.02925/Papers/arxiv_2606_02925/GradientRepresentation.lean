module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lea Fischer, Nicolas R. Gauger, Lisa Kusch,
   "One-Shot Optimization with Additional Inequality Constraints", arXiv:2606.02925v1,
   https://arxiv.org/abs/2606.02925v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02925.GradientRepresentationBlocks

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Shot Gradient Representation for Inequality-Constrained Doubly Augmented Lagrangians

Formalization of Section 4.2 ($\nabla \mathcal{L}^a_{\mathrm{red}} = -Ms$) of Lea Fischer,
Nicolas R. Gauger, and Lisa Kusch, "One-Shot Optimization with Additional Inequality Constraints"
(`arXiv:2606.02925`), building on `Papers.«arxiv-2606.02925».GradientRepresentationBlocks`, exact
Fréchet differentiability of `doublyAugLagReduced`, and formal errata counterexamples.

## Main declarations

- **Reduced partial gradients**: `doublyAugLagReduced_eq_halfNormSqPosPart`,
  `hasFDerivAt_doublyAugLagReduced_{y,u,lam,mu}`, `grad{Y,U,Lam,Mu}_doublyAugLagReduced_eq`,
  and `eq_clarke_mu_ineq_grad` (valid without $D(z)^2 = D(z)$).
- **Coupled matrix representation**: `oneShotMatrixRep`, `neg_oneShotMatrixRep_mulVec_packState`,
  `doublyAugLagReducedBlock`, `packState_partialGrads_eq_neg_mulVec`,
  `hasFDerivAt_doublyAugLagReducedBlock_of_contDiffAt`,
  `grad_doublyAugLagReducedBlock_eq_neg_mulVec_of_contDiffAt`.
- **Source discrepancy counterexamples**: `paperMuRowAction`,
  `erratum_mainrepresentation_paper_row_mu`
  ($\mu$-row of $M(D(z))$), `erratum_grad_y_no_Nyu_gradU`, and `erratum_grad_u_no_Nuu_gradU`
  (spurious $+\beta N_{yu}\nabla_u \mathcal{L}$ / $+\beta N_{uu}\nabla_u \mathcal{L}$ terms).
-/

@[expose] public section

namespace Papers.arxiv_2606_02925

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Partial Fréchet Derivatives and Exact Gradients of `doublyAugLagReduced` -/

section ReducedGradient

private lemma dotProductCLM_add {d : ℕ} (a b : Fin d → ℝ) :
    dotProductCLM a + dotProductCLM b = dotProductCLM (a + b) := by ext v; simp [add_dotProduct]
private lemma dotProductCLM_sub {d : ℕ} (a b : Fin d → ℝ) :
    dotProductCLM a - dotProductCLM b = dotProductCLM (a - b) := by ext v; simp [sub_dotProduct]
private lemma dotProductCLM_add5 {d : ℕ} (a b c e g : Fin d → ℝ) :
    dotProductCLM a + dotProductCLM b + dotProductCLM c + dotProductCLM e + dotProductCLM g =
      dotProductCLM (a + b + c + e + g) := by simp only [dotProductCLM_add]

theorem doublyAugLagReduced_eq_halfNormSqPosPart {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)) (alpha beta : ℝ)
    (y : Fin m → ℝ) (u : Fin n → ℝ) (lam : Fin m → ℝ) (mu : Fin r → ℝ) :
    doublyAugLagReduced f G k alpha beta y u lam mu =
      f y u + lam ⬝ᵥ (G y u - y) + (alpha / 2) * ((G y u - y) ⬝ᵥ (G y u - y)) +
        halfNormSqPosPart alpha (alpha • k y u + mu) - (1 / (2 * alpha)) * (mu ⬝ᵥ mu) +
        (beta / 2) * (gradYLag f G k y u lam mu ⬝ᵥ gradYLag f G k y u lam mu) := by
  simp only [doublyAugLagReduced_def, halfNormSqPosPart_def, posPartVec_def, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Exact Fréchet derivative of $y' \mapsto \mathcal{L}^a_{\mathrm{red}}(y', u, \lambda, \mu)$. -/
theorem hasFDerivAt_doublyAugLagReduced_y {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {alpha : ℝ} (hα : alpha ≠ 0) (beta : ℝ) {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) {f_y : Fin m → ℝ} {G_y : Matrix (Fin m) (Fin m) ℝ}
    {k_y : Matrix (Fin r) (Fin m) ℝ} {N_yy : Matrix (Fin m) (Fin m) ℝ}
    (hf : HasFDerivAt (fun y' ↦ f y' u) (dotProductCLM f_y) y)
    (hG : HasFDerivAt (fun y' ↦ G y' u) (mulVecCLM G_y) y)
    (hk : HasFDerivAt (fun y' ↦ k y' u) (mulVecCLM k_y) y)
    (hgradY : HasFDerivAt (fun y' ↦ gradYLag f G k y' u lam mu) (mulVecCLM N_yy) y) :
    HasFDerivAt (fun y' ↦ doublyAugLagReduced f G k alpha beta y' u lam mu)
      (dotProductCLM (alpha • ((deltaJacobian G_y)ᵀ *ᵥ (G y u - y)) +
        (1 + beta • N_yyᵀ) *ᵥ gradYLag f G k y u lam mu +
        alpha • (k_yᵀ *ᵥ unpackMu (oneShotStep f G k alpha y u lam mu)))) y := by
  rw [(funext fun y' ↦ doublyAugLagReduced_eq_halfNormSqPosPart f G k alpha beta y' u lam mu :
    (fun y' ↦ doublyAugLagReduced f G k alpha beta y' u lam mu) = _)]
  have hres : HasFDerivAt (fun y' ↦ G y' u - y') (mulVecCLM (deltaJacobian G_y)) y :=
    (by ext v i; simp [deltaJacobian_mulVec] :
      mulVecCLM G_y - ContinuousLinearMap.id ℝ (Fin m → ℝ) = mulVecCLM (deltaJacobian G_y)) ▸
      hG.sub (hasFDerivAt_id y)
  have hcomb := (((hf.add (hasFDerivAt_dotProduct_mulVecCLM lam hres)).add
    (hasFDerivAt_half_dotProduct_self_mulVecCLM alpha hres)).add
    (hasFDerivAt_halfNormSqPosPart_comp_mulVecCLM hα mu hk)).sub_const
    ((1 / (2 * alpha)) * (mu ⬝ᵥ mu)) |>.add (hasFDerivAt_half_dotProduct_self_mulVecCLM beta hgradY)
  have hsum : f_y + (deltaJacobian G_y)ᵀ *ᵥ lam + alpha • ((deltaJacobian G_y)ᵀ *ᵥ (G y u - y)) +
      k_yᵀ *ᵥ posPartVec (alpha • k y u + mu) + beta • (N_yyᵀ *ᵥ gradYLag f G k y u lam mu) =
      alpha • ((deltaJacobian G_y)ᵀ *ᵥ (G y u - y)) +
        (1 + beta • N_yyᵀ) *ᵥ gradYLag f G k y u lam mu +
        alpha • (k_yᵀ *ᵥ unpackMu (oneShotStep f G k alpha y u lam mu)) := by
    rw [show alpha • (k_yᵀ *ᵥ unpackMu (oneShotStep f G k alpha y u lam mu)) =
        k_yᵀ *ᵥ posPartVec (alpha • k y u + mu) - k_yᵀ *ᵥ mu by
      rw [unpackMu_oneShotStep_eq_posPartVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hα,
        one_smul, Matrix.mulVec_sub], gradYLag_eq_matrix_mulVec lam mu hf hG hk]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [dotProductCLM_add5, hsum] at hcomb; exact hcomb

theorem gradY_doublyAugLagReduced_eq {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {alpha : ℝ} (hα : alpha ≠ 0) (beta : ℝ) {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) {f_y : Fin m → ℝ} {G_y : Matrix (Fin m) (Fin m) ℝ}
    {k_y : Matrix (Fin r) (Fin m) ℝ} {N_yy : Matrix (Fin m) (Fin m) ℝ}
    (hf : HasFDerivAt (fun y' ↦ f y' u) (dotProductCLM f_y) y)
    (hG : HasFDerivAt (fun y' ↦ G y' u) (mulVecCLM G_y) y)
    (hk : HasFDerivAt (fun y' ↦ k y' u) (mulVecCLM k_y) y)
    (hgradY : HasFDerivAt (fun y' ↦ gradYLag f G k y' u lam mu) (mulVecCLM N_yy) y) :
    coordGrad (fun y' ↦ doublyAugLagReduced f G k alpha beta y' u lam mu) y =
      alpha • ((deltaJacobian G_y)ᵀ *ᵥ (G y u - y)) +
        (1 + beta • N_yyᵀ) *ᵥ gradYLag f G k y u lam mu +
        alpha • (k_yᵀ *ᵥ unpackMu (oneShotStep f G k alpha y u lam mu)) :=
  hasFDerivAt_eq_dotProductCLM (hasFDerivAt_doublyAugLagReduced_y hα beta lam mu hf hG hk hgradY)

/-- Exact Fréchet derivative of $u' \mapsto \mathcal{L}^a_{\mathrm{red}}(y, u', \lambda, \mu)$. -/
theorem hasFDerivAt_doublyAugLagReduced_u {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {alpha : ℝ} (hα : alpha ≠ 0) (beta : ℝ) {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) {f_u : Fin n → ℝ} {G_u : Matrix (Fin m) (Fin n) ℝ}
    {k_u : Matrix (Fin r) (Fin n) ℝ} {N_yu : Matrix (Fin m) (Fin n) ℝ}
    (hf : HasFDerivAt (fun u' ↦ f y u') (dotProductCLM f_u) u)
    (hG : HasFDerivAt (fun u' ↦ G y u') (mulVecCLM G_u) u)
    (hk : HasFDerivAt (fun u' ↦ k y u') (mulVecCLM k_u) u)
    (hgradY : HasFDerivAt (fun u' ↦ gradYLag f G k y u' lam mu) (mulVecCLM N_yu) u) :
    HasFDerivAt (fun u' ↦ doublyAugLagReduced f G k alpha beta y u' lam mu)
      (dotProductCLM (alpha • (G_uᵀ *ᵥ (G y u - y)) + gradUShifted f G k y u lam mu +
        beta • (N_yuᵀ *ᵥ gradYLag f G k y u lam mu) +
        alpha • (k_uᵀ *ᵥ unpackMu (oneShotStep f G k alpha y u lam mu)))) u := by
  rw [(funext fun u' ↦ doublyAugLagReduced_eq_halfNormSqPosPart f G k alpha beta y u' lam mu :
    (fun u' ↦ doublyAugLagReduced f G k alpha beta y u' lam mu) = _)]
  have hres : HasFDerivAt (fun u' ↦ G y u' - y) (mulVecCLM G_u) u := hG.sub_const y
  have hcomb := (((hf.add (hasFDerivAt_dotProduct_mulVecCLM lam hres)).add
    (hasFDerivAt_half_dotProduct_self_mulVecCLM alpha hres)).add
    (hasFDerivAt_halfNormSqPosPart_comp_mulVecCLM hα mu hk)).sub_const
    ((1 / (2 * alpha)) * (mu ⬝ᵥ mu)) |>.add (hasFDerivAt_half_dotProduct_self_mulVecCLM beta hgradY)
  have hsum : f_u + G_uᵀ *ᵥ lam + alpha • (G_uᵀ *ᵥ (G y u - y)) +
      k_uᵀ *ᵥ posPartVec (alpha • k y u + mu) + beta • (N_yuᵀ *ᵥ gradYLag f G k y u lam mu) =
      alpha • (G_uᵀ *ᵥ (G y u - y)) + gradUShifted f G k y u lam mu +
        beta • (N_yuᵀ *ᵥ gradYLag f G k y u lam mu) +
        alpha • (k_uᵀ *ᵥ unpackMu (oneShotStep f G k alpha y u lam mu)) := by
    rw [show alpha • (k_uᵀ *ᵥ unpackMu (oneShotStep f G k alpha y u lam mu)) =
        k_uᵀ *ᵥ posPartVec (alpha • k y u + mu) - k_uᵀ *ᵥ mu by
      rw [unpackMu_oneShotStep_eq_posPartVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hα,
        one_smul, Matrix.mulVec_sub], gradUShifted_eq_matrix_mulVec lam mu hf hG hk]
    ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [dotProductCLM_add5, hsum] at hcomb; exact hcomb

theorem gradU_doublyAugLagReduced_eq {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {alpha : ℝ} (hα : alpha ≠ 0) (beta : ℝ) {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) {f_u : Fin n → ℝ} {G_u : Matrix (Fin m) (Fin n) ℝ}
    {k_u : Matrix (Fin r) (Fin n) ℝ} {N_yu : Matrix (Fin m) (Fin n) ℝ}
    (hf : HasFDerivAt (fun u' ↦ f y u') (dotProductCLM f_u) u)
    (hG : HasFDerivAt (fun u' ↦ G y u') (mulVecCLM G_u) u)
    (hk : HasFDerivAt (fun u' ↦ k y u') (mulVecCLM k_u) u)
    (hgradY : HasFDerivAt (fun u' ↦ gradYLag f G k y u' lam mu) (mulVecCLM N_yu) u) :
    coordGrad (fun u' ↦ doublyAugLagReduced f G k alpha beta y u' lam mu) u =
      alpha • (G_uᵀ *ᵥ (G y u - y)) + gradUShifted f G k y u lam mu +
        beta • (N_yuᵀ *ᵥ gradYLag f G k y u lam mu) +
        alpha • (k_uᵀ *ᵥ unpackMu (oneShotStep f G k alpha y u lam mu)) :=
  hasFDerivAt_eq_dotProductCLM (hasFDerivAt_doublyAugLagReduced_u hα beta lam mu hf hG hk hgradY)

/-- Exact Fréchet derivative of $\lambda' \mapsto \mathcal{L}^a_{\mathrm{red}}(y, u, \lambda',
\mu)$. -/
theorem hasFDerivAt_doublyAugLagReduced_lam {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    (alpha beta : ℝ) {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : DifferentiableAt ℝ (fun y' ↦ f y' u) y) (hG : DifferentiableAt ℝ (fun y' ↦ G y' u) y)
    (hk : DifferentiableAt ℝ (fun y' ↦ k y' u) y) :
    HasFDerivAt (fun lam' ↦ doublyAugLagReduced f G k alpha beta y u lam' mu)
      (dotProductCLM ((G y u - y) +
        beta • (deltaJacobian (jacobianMatrix (fun y' ↦ G y' u) y) *ᵥ
          gradYLag f G k y u lam mu))) lam := by
  let c₀ : ℝ := f y u + (alpha / 2) * ((G y u - y) ⬝ᵥ (G y u - y)) +
    halfNormSqPosPart alpha (alpha • k y u + mu) - (1 / (2 * alpha)) * (mu ⬝ᵥ mu)
  rw [(by ext lam'; rw [doublyAugLagReduced_eq_halfNormSqPosPart, dotProduct_comm lam' (G y u - y)]
          simp only [c₀]; ring :
    (fun lam' ↦ doublyAugLagReduced f G k alpha beta y u lam' mu) =
      fun lam' ↦ c₀ + (G y u - y) ⬝ᵥ lam' +
        (beta / 2) * (gradYLag f G k y u lam' mu ⬝ᵥ gradYLag f G k y u lam' mu))]
  have h1 := (hasFDerivAt_dotProduct (G y u - y) lam).const_add c₀
  have h2 := hasFDerivAt_half_dotProduct_self_mulVecCLM beta
    (hasFDerivAt_gradYLag_lam lam mu hf hG hk)
  rw [Matrix.transpose_transpose] at h2
  have hc := h1.add h2; rw [dotProductCLM_add] at hc; exact hc

theorem gradLam_doublyAugLagReduced_eq {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    (alpha beta : ℝ) {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : DifferentiableAt ℝ (fun y' ↦ f y' u) y) (hG : DifferentiableAt ℝ (fun y' ↦ G y' u) y)
    (hk : DifferentiableAt ℝ (fun y' ↦ k y' u) y) :
    coordGrad (fun lam' ↦ doublyAugLagReduced f G k alpha beta y u lam' mu) lam =
      (G y u - y) + beta • (deltaJacobian (jacobianMatrix (fun y' ↦ G y' u) y) *ᵥ
        gradYLag f G k y u lam mu) :=
  hasFDerivAt_eq_dotProductCLM (hasFDerivAt_doublyAugLagReduced_lam alpha beta lam mu hf hG hk)

/-- Exact Fréchet derivative of $\mu' \mapsto \mathcal{L}^a_{\mathrm{red}}(y, u, \lambda,
\mu')$. -/
theorem hasFDerivAt_doublyAugLagReduced_mu {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {alpha : ℝ} (hα : alpha ≠ 0) (beta : ℝ) {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) (hf : DifferentiableAt ℝ (fun y' ↦ f y' u) y)
    (hG : DifferentiableAt ℝ (fun y' ↦ G y' u) y) (hk : DifferentiableAt ℝ (fun y' ↦ k y' u) y) :
    HasFDerivAt (fun mu' ↦ doublyAugLagReduced f G k alpha beta y u lam mu')
      (dotProductCLM (beta • (jacobianMatrix (fun y' ↦ k y' u) y *ᵥ
        gradYLag f G k y u lam mu) + unpackMu (oneShotStep f G k alpha y u lam mu))) mu := by
  let c₀ : ℝ := f y u + lam ⬝ᵥ (G y u - y) + (alpha / 2) * ((G y u - y) ⬝ᵥ (G y u - y))
  rw [(by ext mu'; rw [doublyAugLagReduced_eq_halfNormSqPosPart]
          simp only [c₀, show 1 / (2 * alpha) = alpha⁻¹ / 2 by field_simp [hα]] :
    (fun mu' ↦ doublyAugLagReduced f G k alpha beta y u lam mu') =
      fun mu' ↦ c₀ + halfNormSqPosPart alpha (alpha • k y u + mu') - (alpha⁻¹ / 2) * (mu' ⬝ᵥ mu') +
        (beta / 2) * (gradYLag f G k y u lam mu' ⬝ᵥ gradYLag f G k y u lam mu'))]
  have hpos : HasFDerivAt (fun mu' ↦ c₀ + halfNormSqPosPart alpha (alpha • k y u + mu'))
      (dotProductCLM (alpha⁻¹ • posPartVec (alpha • k y u + mu))) mu := by
    simpa using ((hasFDerivAt_halfNormSqPosPart_dotProductCLM hα (alpha • k y u + mu)).comp mu
      ((hasFDerivAt_id mu).const_add (alpha • k y u))).const_add c₀
  have hneg : HasFDerivAt (fun mu' : Fin r → ℝ ↦ (alpha⁻¹ / 2) * (mu' ⬝ᵥ mu'))
      (dotProductCLM (alpha⁻¹ • mu)) mu :=
    (by ext v; simp only [smul_apply, dotProductCLM_apply, smul_dotProduct, smul_eq_mul]; ring :
      (alpha⁻¹ / 2) • dotProductCLM ((2 : ℝ) • mu) = dotProductCLM (alpha⁻¹ • mu)) ▸
      (hasFDerivAt_dotProduct_self mu).const_mul (alpha⁻¹ / 2)
  have hbeta := hasFDerivAt_half_dotProduct_self_mulVecCLM beta
    (hasFDerivAt_gradYLag_mu lam mu hf hG hk)
  rw [Matrix.transpose_transpose] at hbeta
  have hsum : alpha⁻¹ • posPartVec (alpha • k y u + mu) - alpha⁻¹ • mu +
      beta • (jacobianMatrix (fun y' ↦ k y' u) y *ᵥ gradYLag f G k y u lam mu) =
      beta • (jacobianMatrix (fun y' ↦ k y' u) y *ᵥ gradYLag f G k y u lam mu) +
        unpackMu (oneShotStep f G k alpha y u lam mu) := by
    rw [unpackMu_oneShotStep_eq_posPartVec, smul_sub]; abel
  have hc := (hpos.sub hneg).add hbeta; rw [dotProductCLM_sub, dotProductCLM_add, hsum] at hc
  exact hc

theorem gradMu_doublyAugLagReduced_eq {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {alpha : ℝ} (hα : alpha ≠ 0) (beta : ℝ) {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) (hf : DifferentiableAt ℝ (fun y' ↦ f y' u) y)
    (hG : DifferentiableAt ℝ (fun y' ↦ G y' u) y) (hk : DifferentiableAt ℝ (fun y' ↦ k y' u) y) :
    coordGrad (fun mu' ↦ doublyAugLagReduced f G k alpha beta y u lam mu') mu =
      beta • (jacobianMatrix (fun y' ↦ k y' u) y *ᵥ gradYLag f G k y u lam mu) +
        unpackMu (oneShotStep f G k alpha y u lam mu) :=
  hasFDerivAt_eq_dotProductCLM (hasFDerivAt_doublyAugLagReduced_mu hα beta lam mu hf hG hk)

/-- Inequality term in $\nabla_\mu \mathcal{L}^a_{\mathrm{red}}$ via any admissible Clarke
diagonal $D(z) \in \partial\phi(z)$ (without assuming $D(z)^2 = D(z)$). -/
theorem eq_clarke_mu_ineq_grad {r : ℕ} {alpha : ℝ} (hα : alpha ≠ 0) (k_val mu d : Fin r → ℝ)
    (hd : IsAdmissibleDiag (alpha • k_val + mu) d) :
    alpha⁻¹ • (posPartVec (alpha • k_val + mu) - mu) =
      Matrix.diagonal d *ᵥ k_val + alpha⁻¹ • ((Matrix.diagonal d - 1) *ᵥ mu) := by
  rw [posPartVec_eq_diagonal_mulVec hd, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; field_simp [hα]; ring

end ReducedGradient

/-! ### Coupled Block Matrix Representation (`\nabla L^a_red = -M s`) -/

section MatrixRepresentation

/-- Exact coupled $4 \times 4$ block matrix $M_{\mathrm{rep}}$ satisfying
$\nabla \mathcal{L}^a_{\mathrm{red}} = -M_{\mathrm{rep}} s$ for `oneShotStep`. -/
def oneShotMatrixRep {m n r : ℕ} (alpha beta : ℝ)
    (G_y : Matrix (Fin m) (Fin m) ℝ) (G_u : Matrix (Fin m) (Fin n) ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_uy : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (BlockIdx m n r) (BlockIdx m n r) ℝ :=
  fromBlocks4 (-(alpha • (deltaJacobian G_y)ᵀ)) 0 (-(1 + beta • N_yy)) (-(alpha • k_yᵀ))
    (-(alpha • G_uᵀ)) (-1) (-(beta • N_uy)) (-(alpha • k_uᵀ))
    (-1) 0 (-(beta • deltaJacobian G_y)) 0 0 0 (-(beta • k_y)) (-1)

lemma oneShotMatrixRep_def {m n r : ℕ} (alpha beta : ℝ)
    (G_y : Matrix (Fin m) (Fin m) ℝ) (G_u : Matrix (Fin m) (Fin n) ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_uy : Matrix (Fin n) (Fin m) ℝ) :
    oneShotMatrixRep alpha beta G_y G_u k_y k_u N_yy N_uy =
      fromBlocks4 (-(alpha • (deltaJacobian G_y)ᵀ)) 0 (-(1 + beta • N_yy)) (-(alpha • k_yᵀ))
        (-(alpha • G_uᵀ)) (-1) (-(beta • N_uy)) (-(alpha • k_uᵀ))
        (-1) 0 (-(beta • deltaJacobian G_y)) 0 0 0 (-(beta • k_y)) (-1) := rfl

theorem neg_oneShotMatrixRep_mulVec_packState {m n r : ℕ} (alpha beta : ℝ)
    (G_y : Matrix (Fin m) (Fin m) ℝ) (G_u : Matrix (Fin m) (Fin n) ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (N_yy : Matrix (Fin m) (Fin m) ℝ) (N_uy : Matrix (Fin n) (Fin m) ℝ)
    (dy : Fin m → ℝ) (du : Fin n → ℝ) (dlam : Fin m → ℝ) (dmu : Fin r → ℝ) :
    -(oneShotMatrixRep alpha beta G_y G_u k_y k_u N_yy N_uy *ᵥ packState dy du dlam dmu) =
      packState
        (alpha • ((deltaJacobian G_y)ᵀ *ᵥ dy) + (1 + beta • N_yy) *ᵥ dlam + alpha • (k_yᵀ *ᵥ dmu))
        (alpha • (G_uᵀ *ᵥ dy) + du + beta • (N_uy *ᵥ dlam) + alpha • (k_uᵀ *ᵥ dmu))
        (dy + beta • (deltaJacobian G_y *ᵥ dlam)) (beta • (k_y *ᵥ dlam) + dmu) := by
  rw [oneShotMatrixRep_def, fromBlocks4_mulVec_packState, packState_neg]
  simp only [Matrix.neg_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  congr 1 <;> ext i <;>
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] <;> ring

/-- Joint block view of $\mathcal{L}^a_{\mathrm{red}}$ on `BlockIdx m n r → ℝ`. -/
noncomputable def doublyAugLagReducedBlock {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)) (alpha beta : ℝ) (x : BlockIdx m n r → ℝ) : ℝ :=
  doublyAugLagReduced f G k alpha beta (unpackY x) (unpackU x) (unpackLam x) (unpackMu x)

lemma doublyAugLagReducedBlock_def {m n r : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ))
    (k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)) (alpha beta : ℝ) (x : BlockIdx m n r → ℝ) :
    doublyAugLagReducedBlock f G k alpha beta x =
      doublyAugLagReduced f G k alpha beta (unpackY x) (unpackU x) (unpackLam x) (unpackMu x) := rfl

private lemma contDiffAt_prod_y_diff {m n : ℕ} {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {h : (Fin m → ℝ) → (Fin n → ℝ) → α} {y : Fin m → ℝ} {u : Fin n → ℝ}
    (hh : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ h p.1 p.2) (y, u)) :
    DifferentiableAt ℝ (fun y' ↦ h y' u) y := by
  change DifferentiableAt ℝ ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ h p.1 p.2) ∘ fun y' ↦ (y', u)) y
  exact (hh.differentiableAt (by norm_num)).comp y
    (differentiableAt_id.prodMk (differentiableAt_const u))

private lemma contDiffAt_prod_u_diff {m n : ℕ} {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {h : (Fin m → ℝ) → (Fin n → ℝ) → α} {y : Fin m → ℝ} {u : Fin n → ℝ}
    (hh : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ h p.1 p.2) (y, u)) :
    DifferentiableAt ℝ (fun u' ↦ h y u') u := by
  change DifferentiableAt ℝ ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ h p.1 p.2) ∘ fun u' ↦ (y, u')) u
  exact (hh.differentiableAt (by norm_num)).comp u
    ((differentiableAt_const y).prodMk differentiableAt_id)

private lemma differentiableAt_doublyAugLagReducedBlock_of_contDiffAt {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)} (alpha beta : ℝ) {y : Fin m → ℝ}
    {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2) (y, u))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) (y, u))
    (hk : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ k p.1 p.2) (y, u)) :
    DifferentiableAt ℝ (doublyAugLagReducedBlock f G k alpha beta) (packState y u lam mu) := by
  let x₀ := packState y u lam mu
  have hyu : DifferentiableAt ℝ (fun x ↦ (unpackY x, unpackU x)) x₀ :=
    (unpackYCLM m n r).differentiableAt.prodMk (unpackUCLM m n r).differentiableAt
  have hcomp {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] {h : (Fin m → ℝ) → (Fin n → ℝ) → α}
      (hh : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ h p.1 p.2) (y, u)) :
      DifferentiableAt ℝ (fun x ↦ h (unpackY x) (unpackU x)) x₀ := by
    change DifferentiableAt ℝ ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ h p.1 p.2) ∘
      fun x ↦ (unpackY x, unpackU x)) x₀
    exact (hh.differentiableAt (by norm_num)).comp x₀ hyu
  have hdot {d : ℕ} {a b : (BlockIdx m n r → ℝ) → Fin d → ℝ} (ha : DifferentiableAt ℝ a x₀)
      (hb : DifferentiableAt ℝ b x₀) : DifferentiableAt ℝ (fun x ↦ a x ⬝ᵥ b x) x₀ :=
    DifferentiableAt.fun_sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).differentiableAt.comp x₀
        ha).mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ)
          i).differentiableAt.comp x₀ hb)
  have hres := (hcomp hG).sub (unpackYCLM m n r).differentiableAt
  have hpos := ((contDiff_one_halfNormSqPosPart r alpha).contDiffAt.differentiableAt
    one_ne_zero).comp x₀ (((hcomp hk).const_smul alpha).add (unpackMuCLM m n r).differentiableAt)
  rw [(funext fun x ↦ doublyAugLagReduced_eq_halfNormSqPosPart f G k alpha beta (unpackY x)
    (unpackU x) (unpackLam x) (unpackMu x) : doublyAugLagReducedBlock f G k alpha beta = _)]
  exact (((((hcomp hf).add (hdot (unpackLamCLM m n r).differentiableAt hres)).add
    ((hdot hres hres).const_mul (alpha / 2))).add hpos).sub ((hdot
      (unpackMuCLM m n r).differentiableAt (unpackMuCLM m n r).differentiableAt).const_mul
        (1 / (2 * alpha)))).add ((hdot (differentiableAt_gradYLag_block_of_contDiffAt lam mu hf hG
          hk) (differentiableAt_gradYLag_block_of_contDiffAt lam mu hf hG hk)).const_mul (beta / 2))

private lemma hasFDerivAt_packState_of_partials {m n r : ℕ} {H : (BlockIdx m n r → ℝ) → ℝ}
    {y : Fin m → ℝ} {u : Fin n → ℝ} {lam : Fin m → ℝ} {mu : Fin r → ℝ}
    {gy : Fin m → ℝ} {gu : Fin n → ℝ} {glam : Fin m → ℝ} {gmu : Fin r → ℝ}
    (hdiff : DifferentiableAt ℝ H (packState y u lam mu))
    (hy : HasFDerivAt (fun y' ↦ H (packState y' u lam mu)) (dotProductCLM gy) y)
    (hu : HasFDerivAt (fun u' ↦ H (packState y u' lam mu)) (dotProductCLM gu) u)
    (hlam : HasFDerivAt (fun lam' ↦ H (packState y u lam' mu)) (dotProductCLM glam) lam)
    (hmu : HasFDerivAt (fun mu' ↦ H (packState y u lam mu')) (dotProductCLM gmu) mu) :
    HasFDerivAt H (blockDotProductCLM (packState gy gu glam gmu)) (packState y u lam mu) := by
  let ιY : (Fin m → ℝ) →L[ℝ] (BlockIdx m n r → ℝ) := ContinuousLinearMap.pi fun
    | Sum.inl i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i | _ => 0
  let ιU : (Fin n → ℝ) →L[ℝ] (BlockIdx m n r → ℝ) := ContinuousLinearMap.pi fun
    | Sum.inr (Sum.inl i) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i | _ => 0
  let ιLam : (Fin m → ℝ) →L[ℝ] (BlockIdx m n r → ℝ) := ContinuousLinearMap.pi fun
    | Sum.inr (Sum.inr (Sum.inl i)) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
    | _ => 0
  let ιMu : (Fin r → ℝ) →L[ℝ] (BlockIdx m n r → ℝ) := ContinuousLinearMap.pi fun
    | Sum.inr (Sum.inr (Sum.inr i)) => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
    | _ => 0
  have hιY v : ιY v = packState v 0 0 0 := by ext x; rcases x with i | (i | (i | i)) <;> rfl
  have hιU v : ιU v = packState 0 v 0 0 := by ext x; rcases x with i | (i | (i | i)) <;> rfl
  have hιLam v : ιLam v = packState 0 0 v 0 := by ext x; rcases x with i | (i | (i | i)) <;> rfl
  have hιMu v : ιMu v = packState 0 0 0 v := by ext x; rcases x with i | (i | (i | i)) <;> rfl
  have hslice {d : ℕ} (ι : (Fin d → ℝ) →L[ℝ] (BlockIdx m n r → ℝ)) (c₀ : BlockIdx m n r → ℝ)
      {g : (Fin d → ℝ) → BlockIdx m n r → ℝ} {a₀ : Fin d → ℝ} (v grad : Fin d → ℝ)
      (hga : g a₀ = packState y u lam mu) (hg : g = fun a ↦ ι a + c₀)
      (hf : HasFDerivAt (fun a ↦ H (g a)) (dotProductCLM grad) a₀) :
      fderiv ℝ H (packState y u lam mu) (ι v) = grad ⬝ᵥ v := by
    have hd := (hga ▸ hdiff.hasFDerivAt).comp a₀ (hg ▸ ι.hasFDerivAt.add_const c₀); rw [← hga]
    simpa [ContinuousLinearMap.comp_apply, dotProductCLM_apply] using
      congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L v) (hd.unique hf)
  have hL : fderiv ℝ H (packState y u lam mu) = blockDotProductCLM (packState gy gu glam gmu) := by
    ext v; conv_lhs => rw [(by rw [hιY, hιU, hιLam, hιMu]; simp [packState_add] :
      v = ιY (unpackY v) + ιU (unpackU v) + ιLam (unpackLam v) + ιMu (unpackMu v))]
    simp only [map_add]
    rw [hslice ιY (packState 0 u lam mu) (unpackY v) gy rfl
        (by ext a x; rw [hιY]; rcases x with i | (i | (i | i)) <;> simp [packState_def]) hy,
      hslice ιU (packState y 0 lam mu) (unpackU v) gu rfl
        (by ext a x; rw [hιU]; rcases x with i | (i | (i | i)) <;> simp [packState_def]) hu,
      hslice ιLam (packState y u 0 mu) (unpackLam v) glam rfl
        (by ext a x; rw [hιLam]; rcases x with i | (i | (i | i)) <;> simp [packState_def]) hlam,
      hslice ιMu (packState y u lam 0) (unpackMu v) gmu rfl
        (by ext a x; rw [hιMu]; rcases x with i | (i | (i | i)) <;> simp [packState_def]) hmu,
      blockDotProductCLM_apply, ← packState_unpack v, packState_dotProduct_packState]; simp
  exact hL ▸ hdiff.hasFDerivAt

/-- Blockwise representation identity $\nabla \mathcal{L}^a_{\mathrm{red}} = -M_{\mathrm{rep}} s$
under partial `HasFDerivAt` hypotheses and second-derivative symmetry. -/
theorem packState_partialGrads_eq_neg_mulVec {m n r : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)} {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)}
    {alpha : ℝ} (hα : alpha ≠ 0) (beta : ℝ) {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ)
    (mu : Fin r → ℝ) {f_y : Fin m → ℝ} {f_u : Fin n → ℝ} {G_y : Matrix (Fin m) (Fin m) ℝ}
    {G_u : Matrix (Fin m) (Fin n) ℝ} {k_y : Matrix (Fin r) (Fin m) ℝ}
    {k_u : Matrix (Fin r) (Fin n) ℝ} {N_yy : Matrix (Fin m) (Fin m) ℝ}
    {N_yu : Matrix (Fin m) (Fin n) ℝ} (hf_y : HasFDerivAt (fun y' ↦ f y' u) (dotProductCLM f_y) y)
    (hG_y : HasFDerivAt (fun y' ↦ G y' u) (mulVecCLM G_y) y)
    (hk_y : HasFDerivAt (fun y' ↦ k y' u) (mulVecCLM k_y) y)
    (hf_u : HasFDerivAt (fun u' ↦ f y u') (dotProductCLM f_u) u)
    (hG_u : HasFDerivAt (fun u' ↦ G y u') (mulVecCLM G_u) u)
    (hk_u : HasFDerivAt (fun u' ↦ k y u') (mulVecCLM k_u) u)
    (hgradY_y : HasFDerivAt (fun y' ↦ gradYLag f G k y' u lam mu) (mulVecCLM N_yy) y)
    (hgradY_u : HasFDerivAt (fun u' ↦ gradYLag f G k y u' lam mu) (mulVecCLM N_yu) u)
    (hNyy : N_yyᵀ = N_yy) :
    packState (coordGrad (fun y' ↦ doublyAugLagReduced f G k alpha beta y' u lam mu) y)
      (coordGrad (fun u' ↦ doublyAugLagReduced f G k alpha beta y u' lam mu) u)
      (coordGrad (fun lam' ↦ doublyAugLagReduced f G k alpha beta y u lam' mu) lam)
      (coordGrad (fun mu' ↦ doublyAugLagReduced f G k alpha beta y u lam mu') mu) =
      -(oneShotMatrixRep alpha beta G_y G_u k_y k_u N_yy N_yuᵀ *ᵥ
        oneShotStep f G k alpha y u lam mu) := by
  have hdN := differentiableAt_shiftedLagrangian_y lam mu hf_y.differentiableAt
    hG_y.differentiableAt hk_y.differentiableAt
  rw [gradY_doublyAugLagReduced_eq hα beta lam mu hf_y hG_y hk_y hgradY_y,
    gradU_doublyAugLagReduced_eq hα beta lam mu hf_u hG_u hk_u hgradY_u,
    gradLam_doublyAugLagReduced_eq alpha beta lam mu hf_y.differentiableAt
      hG_y.differentiableAt hk_y.differentiableAt,
    gradMu_doublyAugLagReduced_eq hα beta lam mu hf_y.differentiableAt
      hG_y.differentiableAt hk_y.differentiableAt,
    hNyy, hasFDerivAt_eq_jacobianMatrix hG_y, hasFDerivAt_eq_jacobianMatrix hk_y,
    oneShotStep_def, neg_oneShotMatrixRep_mulVec_packState]
  simp only [(gradYLag_eq_gradYShifted_sub hdN).symm, unpackMu_packState]

/-- Joint Fréchet differentiability and coupled matrix representation
$\nabla \mathcal{L}^a_{\mathrm{red}} = -M_{\mathrm{rep}} s$ under $C^2$ regularity of $f, G, k$. -/
theorem hasFDerivAt_doublyAugLagReducedBlock_of_contDiffAt {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)} {alpha : ℝ} (hα : alpha ≠ 0) (beta : ℝ)
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2) (y, u))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) (y, u))
    (hk : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ k p.1 p.2) (y, u)) :
    let G_y := jacobianMatrix (fun y' ↦ G y' u) y
    let G_u := jacobianMatrix (fun u' ↦ G y u') u
    let k_y := jacobianMatrix (fun y' ↦ k y' u) y
    let k_u := jacobianMatrix (fun u' ↦ k y u') u
    let N_yy := jacobianMatrix (fun y' ↦ gradYShifted f G k y' u lam mu) y
    let N_uy := jacobianMatrix (fun y' ↦ gradUShifted f G k y' u lam mu) y
    HasFDerivAt (doublyAugLagReducedBlock f G k alpha beta)
      (blockDotProductCLM (-(oneShotMatrixRep alpha beta G_y G_u k_y k_u N_yy N_uy *ᵥ
        oneShotStep f G k alpha y u lam mu)))
      (packState y u lam mu) := by
  intro G_y G_u k_y k_u N_yy N_uy
  have hf_y := hasFDerivAt_dotProductCLM_coordGrad (contDiffAt_prod_y_diff hf)
  have hG_y := differentiableAt_hasFDerivAt_mulVecCLM (contDiffAt_prod_y_diff hG)
  have hk_y := differentiableAt_hasFDerivAt_mulVecCLM (contDiffAt_prod_y_diff hk)
  have hf_u := hasFDerivAt_dotProductCLM_coordGrad (contDiffAt_prod_u_diff hf)
  have hG_u := differentiableAt_hasFDerivAt_mulVecCLM (contDiffAt_prod_u_diff hG)
  have hk_u := differentiableAt_hasFDerivAt_mulVecCLM (contDiffAt_prod_u_diff hk)
  have hgradY_y := hasFDerivAt_gradYLag_y_of_contDiffAt lam mu hf hG hk
  have hgradY_u := hasFDerivAt_gradYLag_u_of_contDiffAt lam mu hf hG hk
  have hy_p := hasFDerivAt_doublyAugLagReduced_y hα beta lam mu hf_y hG_y hk_y hgradY_y
  have hu_p := hasFDerivAt_doublyAugLagReduced_u hα beta lam mu hf_u hG_u hk_u hgradY_u
  have hlam_p := hasFDerivAt_doublyAugLagReduced_lam alpha beta lam mu (contDiffAt_prod_y_diff hf)
    (contDiffAt_prod_y_diff hG) (contDiffAt_prod_y_diff hk)
  have hmu_p := hasFDerivAt_doublyAugLagReduced_mu hα beta lam mu (contDiffAt_prod_y_diff hf)
    (contDiffAt_prod_y_diff hG) (contDiffAt_prod_y_diff hk)
  have hpack := hasFDerivAt_packState_of_partials (H := doublyAugLagReducedBlock f G k alpha beta)
    (differentiableAt_doublyAugLagReducedBlock_of_contDiffAt alpha beta lam mu hf hG hk)
    (by simpa only [doublyAugLagReducedBlock_def, unpackY_packState, unpackU_packState,
      unpackLam_packState, unpackMu_packState] using hy_p)
    (by simpa only [doublyAugLagReducedBlock_def, unpackY_packState, unpackU_packState,
      unpackLam_packState, unpackMu_packState] using hu_p)
    (by simpa only [doublyAugLagReducedBlock_def, unpackY_packState, unpackU_packState,
      unpackLam_packState, unpackMu_packState] using hlam_p)
    (by simpa only [doublyAugLagReducedBlock_def, unpackY_packState, unpackU_packState,
      unpackLam_packState, unpackMu_packState] using hmu_p)
  have hmat := packState_partialGrads_eq_neg_mulVec hα beta lam mu hf_y hG_y hk_y hf_u hG_u hk_u
    hgradY_y hgradY_u (shiftedHessian_yy_transpose_of_contDiffAt lam mu hf hG hk)
  rw [← hasFDerivAt_eq_dotProductCLM hy_p, ← hasFDerivAt_eq_dotProductCLM hu_p,
    ← hasFDerivAt_eq_dotProductCLM hlam_p, ← hasFDerivAt_eq_dotProductCLM hmu_p, hmat,
    ← shiftedHessian_uy_eq_transpose_yu_of_contDiffAt lam mu hf hG hk] at hpack
  exact hpack

/-- Exact coordinate gradient representation $\nabla \mathcal{L}^a_{\mathrm{red}} =
-M_{\mathrm{rep}} s$ under $C^2$ regularity of $f, G, k$. -/
theorem grad_doublyAugLagReducedBlock_eq_neg_mulVec_of_contDiffAt {m n r : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {G : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ)}
    {k : (Fin m → ℝ) → (Fin n → ℝ) → (Fin r → ℝ)} {alpha : ℝ} (hα : alpha ≠ 0) (beta : ℝ)
    {y : Fin m → ℝ} {u : Fin n → ℝ} (lam : Fin m → ℝ) (mu : Fin r → ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2) (y, u))
    (hG : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2) (y, u))
    (hk : ContDiffAt ℝ 2 (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ k p.1 p.2) (y, u)) :
    let G_y := jacobianMatrix (fun y' ↦ G y' u) y
    let G_u := jacobianMatrix (fun u' ↦ G y u') u
    let k_y := jacobianMatrix (fun y' ↦ k y' u) y
    let k_u := jacobianMatrix (fun u' ↦ k y u') u
    let N_yy := jacobianMatrix (fun y' ↦ gradYShifted f G k y' u lam mu) y
    let N_uy := jacobianMatrix (fun y' ↦ gradUShifted f G k y' u lam mu) y
    coordGrad (doublyAugLagReducedBlock f G k alpha beta) (packState y u lam mu) =
      -(oneShotMatrixRep alpha beta G_y G_u k_y k_u N_yy N_uy *ᵥ
        oneShotStep f G k alpha y u lam mu) :=
  hasFDerivAt_eq_blockDotProductCLM
    (hasFDerivAt_doublyAugLagReducedBlock_of_contDiffAt hα beta lam mu hf hG hk)

end MatrixRepresentation

/-! ### Paper Formula Analysis and Source Discrepancy Counterexamples -/

section PaperFormulaAndErrata

/-- Inequality multiplier row action $(M(D) s)_\mu$ stated in the paper:
$M_{\mu y} = -D k_y$, $M_{\mu u} = -D k_u$, $M_{\mu\lambda} = 0$,
$M_{\mu\mu} = \frac{1}{\alpha}(I - D)$. -/
noncomputable def paperMuRowAction {m n r : ℕ} (alpha : ℝ) (d : Fin r → ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (s : BlockIdx m n r → ℝ) : Fin r → ℝ :=
  -(Matrix.diagonal d * k_y) *ᵥ unpackY s + -(Matrix.diagonal d * k_u) *ᵥ unpackU s +
    ((1 / alpha) • (1 - Matrix.diagonal d)) *ᵥ unpackMu s

lemma paperMuRowAction_def {m n r : ℕ} (alpha : ℝ) (d : Fin r → ℝ)
    (k_y : Matrix (Fin r) (Fin m) ℝ) (k_u : Matrix (Fin r) (Fin n) ℝ)
    (s : BlockIdx m n r → ℝ) :
    paperMuRowAction alpha d k_y k_u s =
      -(Matrix.diagonal d * k_y) *ᵥ unpackY s + -(Matrix.diagonal d * k_u) *ᵥ unpackU s +
        ((1 / alpha) • (1 - Matrix.diagonal d)) *ᵥ unpackMu s := rfl

private lemma hasFDerivAt_const_dotProductCLM {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    HasFDerivAt (fun _ : Fin d → ℝ ↦ c) (dotProductCLM 0) x :=
  dotProductCLM_zero.symm ▸ hasFDerivAt_const c x
private lemma hasFDerivAt_const_mulVecCLM {d p : ℕ} (c : Fin p → ℝ) (x : Fin d → ℝ) :
    HasFDerivAt (fun _ : Fin d → ℝ ↦ c) (mulVecCLM 0) x :=
  (by ext v i; simp : (0 : (Fin d → ℝ) →L[ℝ] (Fin p → ℝ)) = mulVecCLM 0) ▸ hasFDerivAt_const c x
private lemma hasFDerivAt_id_add_const_mulVecCLM {d : ℕ} (c x : Fin d → ℝ) :
    HasFDerivAt (fun z : Fin d → ℝ ↦ z + c) (mulVecCLM 1) x :=
  (by ext v i; simp : ContinuousLinearMap.id ℝ (Fin d → ℝ) = mulVecCLM 1) ▸
    (ContinuousLinearMap.id ℝ (Fin d → ℝ)).hasFDerivAt.add_const c

/-- Counterexample showing that the paper's inequality multiplier row `paperMuRowAction` disagrees
with $\nabla_\mu \mathcal{L}^a_{\mathrm{red}}$ on a $C^\infty$ problem satisfying all standing
assumptions ($m = n = r = 1$, $\|G_y\| < 1$, $k_y$ of full row rank, $\alpha, \beta > 0$, and
unique $D(z) = I \in \partial\phi(z)$). -/
theorem erratum_mainrepresentation_paper_row_mu :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    let G : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let k : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y _ _ ↦ y 0 + 1
    let mu : Fin 1 → ℝ := fun _ ↦ 1
    let G_y := jacobianMatrix (fun y' ↦ G y' 0) 0
    let k_y := jacobianMatrix (fun y' ↦ k y' 0) 0
    let k_u := jacobianMatrix (fun u' ↦ k 0 u') 0
    let z := (1 : ℝ) • k 0 0 + mu
    let d : Fin 1 → ℝ := fun _ ↦ 1
    ContDiff ℝ ⊤ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ G p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ k p.1 p.2) ∧
      ‖G_y‖ < 1 ∧ (k_y * k_yᵀ).PosDef ∧
      (VariationalAnalysis.euclideanCLMToMatrix 1 1).symm (Matrix.diagonal d) ∈
        VariationalAnalysis.clarkeJacobian (posPartEuc 1) (WithLp.toLp 2 z) ∧
      (∀ d' : Fin 1 → ℝ, IsAdmissibleDiag z d' → d' = d) ∧
      -(paperMuRowAction 1 d k_y k_u (oneShotStep f G k 1 0 0 0 mu)) = 0 ∧
      coordGrad (fun mu' ↦ doublyAugLagReduced f G k 1 1 0 0 0 mu') mu = fun _ ↦ 2 := by
  intro f G k mu G_y k_y k_u z d
  have hG_d := hasFDerivAt_const_mulVecCLM (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)
  have hk_y_d : HasFDerivAt (fun y' ↦ k y' 0) (mulVecCLM 1) 0 :=
    (by ext y' i; fin_cases i; simp [k] : (fun y' ↦ k y' 0) = fun y' ↦ y' + fun _ ↦ 1) ▸
      hasFDerivAt_id_add_const_mulVecCLM (fun _ ↦ 1) 0
  have hGy_eq : G_y = 0 := hasFDerivAt_eq_jacobianMatrix hG_d
  have hky_eq : k_y = 1 := hasFDerivAt_eq_jacobianMatrix hk_y_d
  have hku_eq : k_u = 0 := hasFDerivAt_eq_jacobianMatrix (hasFDerivAt_const_mulVecCLM (k 0 0) 0)
  have hz_eq : z = fun _ ↦ 2 := by ext i; fin_cases i; simp [z, k, mu]; norm_num
  have h_adm : IsAdmissibleDiag z d := fun i ↦ by
    rw [hz_eq]; exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h (by norm_num), fun _ ↦ rfl⟩
  have hk_cd : ContDiff ℝ ⊤ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ k p.1 p.2) := by
    let px := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
    exact (by ext p i; fin_cases i; simp [k, px] : (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ k p.1 p.2) =
      fun p ↦ px p • (fun _ ↦ (1 : ℝ)) + fun _ ↦ 1) ▸
      (px.contDiff.smul contDiff_const).add contDiff_const
  refine ⟨contDiff_const, contDiff_const, hk_cd, by rw [hGy_eq, norm_zero]; exact zero_lt_one,
    by rw [hky_eq, Matrix.transpose_one, Matrix.mul_one]; exact Matrix.PosDef.one,
    by rw [mem_clarkeJacobian_posPartEuc_iff]; exact ⟨d, by simpa using h_adm, by simp⟩,
    fun d' hd' ↦ by ext i; rw [hz_eq] at hd'; exact (hd' i).2.2 (by norm_num), ?_, ?_⟩
  · simp only [paperMuRowAction_def, oneShotStep_def, unpackY_packState, unpackU_packState,
      unpackMu_packState, hky_eq, hku_eq]; ext i; fin_cases i; simp [G, d, Matrix.diagonal_one]
  · have hgrad_eq : gradYLag f G k 0 0 0 mu = fun _ ↦ 1 := by
      rw [gradYLag_eq_matrix_mulVec 0 mu (hasFDerivAt_const_dotProductCLM 0 0) hG_d hk_y_d]
      ext i; fin_cases i; simp [mu]
    rw [gradMu_doublyAugLagReduced_eq one_ne_zero 1 0 mu (differentiableAt_const _)
      hG_d.differentiableAt hk_y_d.differentiableAt,
      show jacobianMatrix (fun y' ↦ k y' 0) 0 = 1 from hky_eq, hgrad_eq]
    ext i; fin_cases i; simp [k, mu]; norm_num

private noncomputable def errQuadF (y u : Fin 1 → ℝ) : ℝ := y 0 * u 0 + (1 / 2) * (u 0) ^ 2 + u 0
private def errQuadG (_ _ : Fin 1 → ℝ) : Fin 1 → ℝ := 0
private def errQuadK (y _ : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ y 0 - 1

private lemma hasFDerivAt_errQuadF_y (y' u' : Fin 1 → ℝ) :
    HasFDerivAt (fun y'' ↦ errQuadF y'' u') (dotProductCLM (fun _ ↦ u' 0)) y' := by
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  rw [(by ext y''; simp [errQuadF, p0]; ring :
      (fun y'' ↦ errQuadF y'' u') = fun y'' ↦ (u' 0 • p0) y'' + ((1 / 2) * (u' 0) ^ 2 + u' 0)),
    ← (by ext v; simp [dotProductCLM_apply, dotProduct, p0] :
      (u' 0) • p0 = dotProductCLM (fun _ ↦ u' 0))]
  exact (p0.hasFDerivAt.const_smul (u' 0)).add_const _

private lemma hasFDerivAt_errQuadF_u (y' u' : Fin 1 → ℝ) :
    HasFDerivAt (fun u'' ↦ errQuadF y' u'') (dotProductCLM (fun _ ↦ y' 0 + u' 0 + 1)) u' := by
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  rw [(by ext u''; simp [errQuadF, p0]; ring :
      (fun u'' ↦ errQuadF y' u'') = fun u'' ↦ ((y' 0 + 1) • p0) u'' + (1 / 2) * (p0 u'' * p0 u'')),
    ← (by ext v; simp [dotProductCLM_apply, dotProduct, p0]; ring :
      (y' 0 + 1) • p0 + (1 / 2 : ℝ) • (p0 u' • p0 + p0 u' • p0) =
        dotProductCLM (fun _ ↦ y' 0 + u' 0 + 1))]
  exact ((p0.hasFDerivAt (x := u')).const_smul (y' 0 + 1)).add
    (((p0.hasFDerivAt (x := u')).mul (p0.hasFDerivAt (x := u'))).const_mul (1 / 2))

private lemma hasFDerivAt_errQuadK_y (y' u' : Fin 1 → ℝ) :
    HasFDerivAt (fun y'' ↦ errQuadK y'' u') (mulVecCLM 1) y' :=
  (by ext y'' i; fin_cases i; simp [errQuadK]; ring :
    (fun y'' ↦ errQuadK y'' u') = fun y'' ↦ y'' + fun _ ↦ -1) ▸
    hasFDerivAt_id_add_const_mulVecCLM (fun _ ↦ -1) y'
private lemma hasFDerivAt_errQuadG_y (y' u' : Fin 1 → ℝ) :
    HasFDerivAt (fun y'' ↦ errQuadG y'' u') (mulVecCLM 0) y' := hasFDerivAt_const_mulVecCLM 0 y'
private lemma hasFDerivAt_errQuadG_u (y' u' : Fin 1 → ℝ) :
    HasFDerivAt (fun u'' ↦ errQuadG y' u'') (mulVecCLM 0) u' := hasFDerivAt_const_mulVecCLM 0 u'
private lemma hasFDerivAt_errQuadK_u (y' u' : Fin 1 → ℝ) :
    HasFDerivAt (fun u'' ↦ errQuadK y' u'') (mulVecCLM 0) u' :=
  hasFDerivAt_const_mulVecCLM (errQuadK y' u') u'

private lemma errQuad_grads (y' u' : Fin 1 → ℝ) :
    gradYLag errQuadF errQuadG errQuadK y' u' 0 0 = (fun _ ↦ u' 0) ∧
      gradYShifted errQuadF errQuadG errQuadK y' u' 0 0 = (fun _ ↦ u' 0) ∧
      gradULag errQuadF errQuadG errQuadK y' u' 0 0 = (fun _ ↦ y' 0 + u' 0 + 1) ∧
      gradUShifted errQuadF errQuadG errQuadK y' u' 0 0 = (fun _ ↦ y' 0 + u' 0 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gradYLag_eq_matrix_mulVec 0 0 (hasFDerivAt_errQuadF_y y' u')
      (hasFDerivAt_errQuadG_y y' u') (hasFDerivAt_errQuadK_y y' u')]; ext i; fin_cases i; simp
  · rw [gradYShifted_eq_matrix_mulVec 0 0 (hasFDerivAt_errQuadF_y y' u')
      (hasFDerivAt_errQuadG_y y' u') (hasFDerivAt_errQuadK_y y' u')]; ext i; fin_cases i; simp
  · rw [gradULag_eq_matrix_mulVec 0 0 (hasFDerivAt_errQuadF_u y' u')
      (hasFDerivAt_errQuadG_u y' u') (hasFDerivAt_errQuadK_u y' u')]; ext i; fin_cases i; simp
  · rw [← gradULag_eq_gradUShifted, gradULag_eq_matrix_mulVec 0 0 (hasFDerivAt_errQuadF_u y' u')
      (hasFDerivAt_errQuadG_u y' u') (hasFDerivAt_errQuadK_u y' u')]; ext i; fin_cases i; simp

/-- Counterexample showing that $\nabla_y \mathcal{L}^a_{\mathrm{red}}$ does not contain the
$+\beta N_{yu}\nabla_u \mathcal{L}$ term appearing in the proof of Section 4.2. -/
theorem erratum_grad_y_no_Nyu_gradU :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun y u ↦ y 0 * u 0 + (1 / 2) * (u 0) ^ 2 + u 0
    let G : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let k : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y _ _ ↦ y 0 - 1
    let G_y := jacobianMatrix (fun y' ↦ G y' 0) 0
    let k_y := jacobianMatrix (fun y' ↦ k y' 0) 0
    let N_yy := jacobianMatrix (fun y' ↦ gradYShifted f G k y' 0 0 0) 0
    let N_yu := jacobianMatrix (fun u' ↦ gradYShifted f G k 0 u' 0 0) 0
    let z := (1 : ℝ) • k 0 0 + 0
    let d : Fin 1 → ℝ := fun _ ↦ 0
    let f_y := coordGrad (fun y' ↦ f y' 0) 0
    ‖G_y‖ < 1 ∧ (k_y * k_yᵀ).PosDef ∧ IsAdmissibleDiag z d ∧
      coordGrad (fun y' ↦ doublyAugLagReduced f G k 1 1 y' 0 0 0) 0 = 0 ∧
      f_y + (G_y - 1)ᵀ *ᵥ 0 + (1 : ℝ) • ((G_y - 1)ᵀ *ᵥ (G 0 0 - 0)) +
        k_yᵀ *ᵥ (Matrix.diagonal d *ᵥ z) + (1 : ℝ) • (N_yy *ᵥ gradYLag f G k 0 0 0 0) +
        (1 : ℝ) • (N_yu *ᵥ gradULag f G k 0 0 0 0) = fun _ ↦ 1 := by
  intro f G k G_y k_y N_yy N_yu z d f_y
  have hf_eq : f = errQuadF := rfl; have hG_eq : G = errQuadG := rfl
  have hk_eq : k = errQuadK := rfl
  have hGy_eq : G_y = 0 := hasFDerivAt_eq_jacobianMatrix (hasFDerivAt_errQuadG_y 0 0)
  have hky_eq : k_y = 1 := hasFDerivAt_eq_jacobianMatrix (hasFDerivAt_errQuadK_y 0 0)
  have hNyy_eq : N_yy = 0 := hasFDerivAt_eq_jacobianMatrix
    ((by ext y' i; rw [hf_eq, hG_eq, hk_eq, (errQuad_grads y' 0).2.1]; rfl :
      (fun y' ↦ gradYShifted f G k y' 0 0 0) = fun _ ↦ 0) ▸ hasFDerivAt_const_mulVecCLM 0 0)
  have hNyu_eq : N_yu = 1 := hasFDerivAt_eq_jacobianMatrix
    ((by ext u' i; fin_cases i; rw [hf_eq, hG_eq, hk_eq, (errQuad_grads 0 u').2.1]; simp :
      (fun u' ↦ gradYShifted f G k 0 u' 0 0) = fun u' ↦ u' + 0) ▸
      hasFDerivAt_id_add_const_mulVecCLM 0 0)
  refine ⟨by rw [hGy_eq, norm_zero]; exact zero_lt_one,
    by rw [hky_eq, Matrix.transpose_one, Matrix.mul_one]; exact Matrix.PosDef.one,
    fun i ↦ by rw [(by ext j; fin_cases j; simp [z, k] : z = fun _ ↦ -1)]
               exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (by norm_num), fun h ↦ absurd h (by norm_num)⟩,
    ?_, ?_⟩
  · change coordGrad (fun y' ↦ doublyAugLagReduced errQuadF errQuadG errQuadK 1 1 y' 0 0 0) 0 = 0
    rw [gradY_doublyAugLagReduced_eq one_ne_zero 1 0 0 (hasFDerivAt_errQuadF_y 0 0)
      (hasFDerivAt_errQuadG_y 0 0) (hasFDerivAt_errQuadK_y 0 0)
      ((by ext y' i; rw [(errQuad_grads y' 0).1]; rfl :
        (fun y' ↦ gradYLag errQuadF errQuadG errQuadK y' 0 0 0) = fun _ ↦ 0) ▸
        hasFDerivAt_const_mulVecCLM 0 0),
      (errQuad_grads 0 0).1]; ext i; fin_cases i; simp [errQuadG, errQuadK, deltaJacobian_def]
  · rw [show f_y = 0 from hasFDerivAt_eq_dotProductCLM (hasFDerivAt_errQuadF_y 0 0),
      hGy_eq, hky_eq, hNyy_eq, hNyu_eq, hf_eq, hG_eq, hk_eq, (errQuad_grads 0 0).1,
      (errQuad_grads 0 0).2.2.1]; ext i; fin_cases i; simp [d, errQuadG]

/-- Counterexample showing that $\nabla_u \mathcal{L}^a_{\mathrm{red}}$ does not contain the
$+\beta N_{uu}\nabla_u \mathcal{L}$ term appearing in the proof of Section 4.2. -/
theorem erratum_grad_u_no_Nuu_gradU :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun y u ↦ y 0 * u 0 + (1 / 2) * (u 0) ^ 2 + u 0
    let G : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let k : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y _ _ ↦ y 0 - 1
    let G_u := jacobianMatrix (fun u' ↦ G 0 u') 0
    let k_u := jacobianMatrix (fun u' ↦ k 0 u') 0
    let N_uy := jacobianMatrix (fun y' ↦ gradUShifted f G k y' 0 0 0) 0
    let N_uu := jacobianMatrix (fun u' ↦ gradUShifted f G k 0 u' 0 0) 0
    let z := (1 : ℝ) • k 0 0 + 0
    let d : Fin 1 → ℝ := fun _ ↦ 0
    let f_u := coordGrad (fun u' ↦ f 0 u') 0
    coordGrad (fun u' ↦ doublyAugLagReduced f G k 1 1 0 u' 0 0) 0 = (fun _ ↦ 1) ∧
      f_u + G_uᵀ *ᵥ 0 + (1 : ℝ) • (G_uᵀ *ᵥ (G 0 0 - 0)) + k_uᵀ *ᵥ (Matrix.diagonal d *ᵥ z) +
        (1 : ℝ) • (N_uy *ᵥ gradYLag f G k 0 0 0 0) +
        (1 : ℝ) • (N_uu *ᵥ gradULag f G k 0 0 0 0) = fun _ ↦ 2 := by
  intro f G k G_u k_u N_uy N_uu z d f_u
  have hf_eq : f = errQuadF := rfl; have hG_eq : G = errQuadG := rfl
  have hk_eq : k = errQuadK := rfl
  have hGu_eq : G_u = 0 := hasFDerivAt_eq_jacobianMatrix (hasFDerivAt_errQuadG_u 0 0)
  have hku_eq : k_u = 0 := hasFDerivAt_eq_jacobianMatrix (hasFDerivAt_errQuadK_u 0 0)
  have hNuy_eq : N_uy = 1 := hasFDerivAt_eq_jacobianMatrix
    ((by ext y' i; fin_cases i; rw [hf_eq, hG_eq, hk_eq, (errQuad_grads y' 0).2.2.2]; simp :
      (fun y' ↦ gradUShifted f G k y' 0 0 0) = fun y' ↦ y' + fun _ ↦ 1) ▸
      hasFDerivAt_id_add_const_mulVecCLM (fun _ ↦ 1) 0)
  have hNuu_eq : N_uu = 1 := hasFDerivAt_eq_jacobianMatrix
    ((by ext u' i; fin_cases i; rw [hf_eq, hG_eq, hk_eq, (errQuad_grads 0 u').2.2.2]; simp :
      (fun u' ↦ gradUShifted f G k 0 u' 0 0) = fun u' ↦ u' + fun _ ↦ 1) ▸
      hasFDerivAt_id_add_const_mulVecCLM (fun _ ↦ 1) 0)
  refine ⟨?_, ?_⟩
  · change coordGrad (fun u' ↦ doublyAugLagReduced errQuadF errQuadG errQuadK 1 1 0 u' 0 0) 0 =
      fun _ ↦ 1
    rw [gradU_doublyAugLagReduced_eq one_ne_zero 1 0 0 (hasFDerivAt_errQuadF_u 0 0)
      (hasFDerivAt_errQuadG_u 0 0) (hasFDerivAt_errQuadK_u 0 0)
      ((by ext u' i; fin_cases i; rw [(errQuad_grads 0 u').1]; simp :
        (fun u' ↦ gradYLag errQuadF errQuadG errQuadK 0 u' 0 0) = fun u' ↦ u' + 0) ▸
        hasFDerivAt_id_add_const_mulVecCLM 0 0),
      (errQuad_grads 0 0).2.2.2, (errQuad_grads 0 0).1]; ext i; fin_cases i; simp [errQuadG]
  · rw [show f_u = fun _ ↦ 1 from by
        change coordGrad (fun u' ↦ errQuadF 0 u') 0 = fun _ ↦ 1
        rw [hasFDerivAt_eq_dotProductCLM (hasFDerivAt_errQuadF_u 0 0)]; ext i; simp,
      hGu_eq, hku_eq, hNuy_eq, hNuu_eq, hf_eq, hG_eq, hk_eq, (errQuad_grads 0 0).1,
      (errQuad_grads 0 0).2.2.1]; ext i; fin_cases i; simp; norm_num

end PaperFormulaAndErrata

end Papers.arxiv_2606_02925
