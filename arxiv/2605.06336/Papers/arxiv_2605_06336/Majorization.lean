module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toluwani Okunola, Mirjeta Pasha, Misha E.
   Kilmer, James G. Nagy, Eric de Sturler, "Nonlinear RMM-GKS for Large-Scale Dynamic and
   Streaming Inverse Problems with Uncertain Forward Operators", arXiv:2605.06336,
   https://arxiv.org/abs/2605.06336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.L2OpNorm
public import PaperLib.Analysis.InnerProductSpace.GeneralTikhonov

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.EuclideanLin
import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Majorization–Minimization for Smoothed $\ell_1$-Regularized Linear Inverse Problems

Formalization of the majorization–minimization (MM) construction and quadratic majorant analysis
from Okunola, Pasha, Kilmer, Nagy, and de Sturler, *Nonlinear RMM-GKS for Large-Scale Dynamic and
Streaming Inverse Problems with Uncertain Forward Operators* (`arXiv:2605.06336`, Sections 1, 3.1,
and Lemma A.1).

## Main declarations

- `Papers.arxiv_2605_06336.smoothedAbs`, `Papers.arxiv_2605_06336.smoothedL1Penalty`,
  `Papers.arxiv_2605_06336.smoothedAbs_nonneg`, `Papers.arxiv_2605_06336.abs_le_smoothedAbs`,
  `Papers.arxiv_2605_06336.hasDerivAt_smoothedAbs`,
  `Papers.arxiv_2605_06336.smoothedAbs_majorant_eq`,
  `Papers.arxiv_2605_06336.smoothedAbs_le_majorant`, `Papers.arxiv_2605_06336.linearObjective`,
  `Papers.arxiv_2605_06336.unsmoothedLinearObjective`,
  `Papers.arxiv_2605_06336.majorantWeights`, `Papers.arxiv_2605_06336.majorantWeightSqDiag`,
  `Papers.arxiv_2605_06336.majorantHessian`,
  `Papers.arxiv_2605_06336.majorantHessian_isHermitian`,
  `Papers.arxiv_2605_06336.majorantHessian_posSemidef`,
  `Papers.arxiv_2605_06336.l2_opNorm_majorantHessian_le`,
  `Papers.arxiv_2605_06336.majorantHessian_eq_genTikhonovNormal`,
  `Papers.arxiv_2605_06336.majorantConst`, `Papers.arxiv_2605_06336.quadraticMajorant`,
  `Papers.arxiv_2605_06336.linearObjectiveGrad`,
  `Papers.arxiv_2605_06336.quadraticMajorant_eq_quad_form`,
  `Papers.arxiv_2605_06336.quadraticMajorant_self`,
  `Papers.arxiv_2605_06336.hasGradientAt_linearObjective`,
  `Papers.arxiv_2605_06336.hasGradientAt_quadraticMajorant`,
  `Papers.arxiv_2605_06336.gradient_quadraticMajorant_self`,
  `Papers.arxiv_2605_06336.linearObjective_le_quadraticMajorant`,
  `Papers.arxiv_2605_06336.unsmoothedLinearObjective_le_quadraticMajorant`,
  `Papers.arxiv_2605_06336.linearObjective_le_of_quadraticMajorant_le`,
  `Papers.arxiv_2605_06336.isMinOn_quadraticMajorant_iff_normal_eq`,
  `Papers.arxiv_2605_06336.quadraticMajorant_sub_self_eq`,
  `Papers.arxiv_2605_06336.inner_linearObjectiveGrad_majorantHessian_pos_of_ne_zero`,
  `Papers.arxiv_2605_06336.quadraticMajorant_exactLineSearch_le`,
  `Papers.arxiv_2605_06336.finTwoMajorant_posDef_and_minimizer`,
  `Papers.arxiv_2605_06336.not_exists_const_tangency_and_majorant_unsmoothed`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2605.06336`):
- Section 1 (`\label{sec:intro}`, `\eqref{eq:mmgks_problem}`): `unsmoothedLinearObjective`,
  `linearObjective`.
- Section 3.1 (`\eqref{eq:quadratic_majorant}`, `\eqref{eq:normal_equations}`, (i)–(iii)):
  `majorantWeights`, `majorantWeightSqDiag`, `majorantConst`, `quadraticMajorant`,
  `linearObjectiveGrad`, `quadraticMajorant_self`, `hasGradientAt_linearObjective`,
  `hasGradientAt_quadraticMajorant`, `gradient_quadraticMajorant_self`,
  `linearObjective_le_quadraticMajorant`, `unsmoothedLinearObjective_le_quadraticMajorant`,
  `linearObjective_le_of_quadraticMajorant_le`, `isMinOn_quadraticMajorant_iff_normal_eq`,
  `not_exists_const_tangency_and_majorant_unsmoothed`.
- Appendix A.1, Lemma A.1 (`\label{lem:Q_bound}`, `\eqref{eq:mu_bound}`): `majorantHessian`,
  `l2_opNorm_majorantHessian_le`, `l2_opNorm_majorantHessian_le_of_bounds`,
  `iSup_l2_opNorm_majorantHessian_le`.
- Appendix A.1, Lemma A.2 ingredients (`\eqref{eq:Q_def}` and exact line search):
  `quadraticMajorant_eq_quad_form`, `quadraticMajorant_sub_self_eq`,
  `inner_linearObjectiveGrad_majorantHessian_pos_of_ne_zero`,
  `quadraticMajorant_exactLineSearch_le`.

See `Papers/arxiv_2605_06336/README.md` (`## Formalization Notes`) for notes on the smoothed
objective convention in Section 3.1 and standing hypotheses in Lemmas A.1–A.2.
-/

@[expose] public section

namespace Papers.arxiv_2605_06336

section Helpers

open scoped Matrix InnerProductSpace RealInnerProductSpace

/-- Pointwise evaluation of `Function.swap` on two-argument functions (simplifies matrix entries
produced by `Matrix.transpose_of`). -/
@[simp] lemma swap_matrix_apply {α β γ : Type*} (f : α → β → γ) (i : β) (j : α) :
    Function.swap f i j = f j i := by
  have hdef : Function.swap f = fun b a ↦ f a b := rfl
  have hpt : Function.swap f i = fun a ↦ f a i := congrFun hdef i
  have hval : Function.swap f i j = f j i := congrFun hpt j
  exact hval

private lemma ofLp_euclideanSpace_equiv_symm {n : ℕ} (v : Fin n → ℝ) :
    ((EuclideanSpace.equiv (Fin n) ℝ).symm v).ofLp = v := rfl

private lemma inner_toEuclideanLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin v⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  change v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = (Aᵀ *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma toEuclideanLin_row_inner_eq {d n : ℕ} (Ψ : Matrix (Fin d) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (j : Fin d) :
    (Ψ *ᵥ u.ofLp) j = ⟪WithLp.toLp 2 (Ψ j), u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma hasGradientAt_half_norm_sq_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun v ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin v - b‖ ^ 2)
      (Aᵀ.toEuclideanLin (A.toEuclideanLin u - b)) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toContinuousLinearMap
  refine ((L.hasFDerivAt.sub_const b).norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap']
  rw [real_inner_comm, inner_toEuclideanLin_left A w, real_inner_comm]; ring

end Helpers

/-! ### 1. Scalar Smoothed Absolute Value and $\ell_1$ Penalty -/

section ScalarSmoothedAbs

/-- Smoothed absolute value $\phi_\varepsilon(t) = \sqrt{t^2 + \varepsilon^2}$. -/
noncomputable def smoothedAbs (eps t : ℝ) : ℝ := Real.sqrt (t ^ 2 + eps ^ 2)
lemma smoothedAbs_def (eps t : ℝ) : smoothedAbs eps t = Real.sqrt (t ^ 2 + eps ^ 2) := rfl
@[simp, grind =] lemma smoothedAbs_neg (eps t : ℝ) : smoothedAbs eps (-t) = smoothedAbs eps t := by
  simp [smoothedAbs_def]
@[simp, grind =] lemma smoothedAbs_neg_eps (eps t : ℝ) :
    smoothedAbs (-eps) t = smoothedAbs eps t := by simp [smoothedAbs_def]
@[simp, grind =] lemma smoothedAbs_zero_eps (t : ℝ) : smoothedAbs 0 t = |t| := by
  simp [smoothedAbs_def, Real.sqrt_sq_eq_abs]
@[simp, grind =] lemma smoothedAbs_zero_t (eps : ℝ) : smoothedAbs eps 0 = |eps| := by
  simp [smoothedAbs_def, Real.sqrt_sq_eq_abs]

/-- Nonnegativity of `Papers.arxiv_2605_06336.smoothedAbs`. -/
theorem smoothedAbs_nonneg (eps t : ℝ) : 0 ≤ smoothedAbs eps t := Real.sqrt_nonneg _

lemma smoothedAbs_pos {eps : ℝ} (heps : eps ≠ 0) (t : ℝ) : 0 < smoothedAbs eps t := by
  rw [smoothedAbs_def]; exact Real.sqrt_pos.mpr (by positivity)

lemma smoothedAbs_sq (eps t : ℝ) : smoothedAbs eps t ^ 2 = t ^ 2 + eps ^ 2 := by
  rw [smoothedAbs_def, Real.sq_sqrt (by positivity)]

/-- Pointwise dominance $|t| \le \phi_\varepsilon(t)$ of the absolute value by its smoothing. -/
theorem abs_le_smoothedAbs (eps t : ℝ) : |t| ≤ smoothedAbs eps t := by
  rw [← Real.sqrt_sq_eq_abs, smoothedAbs_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg eps))

/-- Derivative of $\phi_\varepsilon(t) = \sqrt{t^2 + \varepsilon^2}$ when $\varepsilon \ne 0$. -/
theorem hasDerivAt_smoothedAbs {eps : ℝ} (heps : eps ≠ 0) (t : ℝ) :
    HasDerivAt (smoothedAbs eps) (t / smoothedAbs eps t) t := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + eps ^ 2) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).add_const (eps ^ 2) using 1; ring
  have hs : 0 < Real.sqrt (t ^ 2 + eps ^ 2) := Real.sqrt_pos.mpr (by positivity)
  convert hsq.sqrt (by positivity) using 1
  · funext y; exact smoothedAbs_def eps y
  · rw [smoothedAbs_def]; field_simp [hs.ne']

/-- Exact scalar majorant excess identity for $\phi_\varepsilon$ when $\varepsilon \ne 0$. -/
theorem smoothedAbs_majorant_eq {eps : ℝ} (heps : eps ≠ 0) (s t : ℝ) :
    (1 / 2 : ℝ) * ((s ^ 2 + eps ^ 2) ^ (-(1 / 2 : ℝ)) * t ^ 2 +
        (s ^ 2 + 2 * eps ^ 2) / smoothedAbs eps s) =
      smoothedAbs eps t +
        (smoothedAbs eps t - smoothedAbs eps s) ^ 2 / (2 * smoothedAbs eps s) := by
  have hbpos : 0 < smoothedAbs eps s := smoothedAbs_pos heps s
  have hrpow : (s ^ 2 + eps ^ 2) ^ (-(1 / 2 : ℝ)) = (smoothedAbs eps s)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, smoothedAbs_def]
  have ha2 : smoothedAbs eps t ^ 2 = t ^ 2 + eps ^ 2 := smoothedAbs_sq eps t
  have hb2 : smoothedAbs eps s ^ 2 = s ^ 2 + eps ^ 2 := smoothedAbs_sq eps s
  rw [hrpow]; field_simp [hbpos.ne']; linear_combination -ha2 - hb2

/-- Scalar quadratic majorization $\phi_\varepsilon(t) \le q(t \mid s)$ for $\varepsilon \ne 0$. -/
theorem smoothedAbs_le_majorant {eps : ℝ} (heps : eps ≠ 0) (s t : ℝ) :
    smoothedAbs eps t ≤ (1 / 2 : ℝ) * ((s ^ 2 + eps ^ 2) ^ (-(1 / 2 : ℝ)) * t ^ 2 +
        (s ^ 2 + 2 * eps ^ 2) / smoothedAbs eps s) := by
  rw [smoothedAbs_majorant_eq heps s t]
  have hbpos : 0 < smoothedAbs eps s := smoothedAbs_pos heps s
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))

/-- Coordinatewise smoothed $\ell_1$ penalty $\sum_{j=1}^d \phi_\varepsilon(z_j)$. -/
noncomputable def smoothedL1Penalty {d : ℕ} (eps : ℝ) (z : Fin d → ℝ) : ℝ :=
  ∑ j, smoothedAbs eps (z j)
lemma smoothedL1Penalty_def {d : ℕ} (eps : ℝ) (z : Fin d → ℝ) :
    smoothedL1Penalty eps z = ∑ j, smoothedAbs eps (z j) := rfl
@[simp, grind =] lemma smoothedL1Penalty_neg {d : ℕ} (eps : ℝ) (z : Fin d → ℝ) :
    smoothedL1Penalty eps (-z) = smoothedL1Penalty eps z := by simp [smoothedL1Penalty_def]
@[simp, grind =] lemma smoothedL1Penalty_neg_eps {d : ℕ} (eps : ℝ) (z : Fin d → ℝ) :
    smoothedL1Penalty (-eps) z = smoothedL1Penalty eps z := by simp [smoothedL1Penalty_def]
@[simp, grind =] lemma smoothedL1Penalty_zero {d : ℕ} (eps : ℝ) :
    smoothedL1Penalty eps (0 : Fin d → ℝ) = (d : ℝ) * |eps| := by simp [smoothedL1Penalty_def]
@[simp, grind =] lemma smoothedL1Penalty_zero_eps {d : ℕ} (z : Fin d → ℝ) :
    smoothedL1Penalty 0 z = ∑ j, |z j| := by simp [smoothedL1Penalty_def]

lemma sum_abs_le_smoothedL1Penalty {d : ℕ} (eps : ℝ) (z : Fin d → ℝ) :
    (∑ j, |z j|) ≤ smoothedL1Penalty eps z :=
  Finset.sum_le_sum fun j _ ↦ abs_le_smoothedAbs eps (z j)

end ScalarSmoothedAbs

/-! ### 2. Smoothed and Unsmoothed Linear Inverse-Problem Objectives -/

section LinearObjectives

open scoped Matrix

variable {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m))

/-- Smoothed $\ell_1$-regularized linear inverse-problem objective
$\mathcal{J}_{\varepsilon,\lambda}(u) = \frac{1}{2}\|H u - b\|_2^2 +
\lambda \sum_{j=1}^d \phi_\varepsilon((\Psi u)_j)$. -/
noncomputable def linearObjective (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖H.toEuclideanLin u - b‖ ^ 2 + lam * smoothedL1Penalty eps (Ψ *ᵥ u.ofLp)
lemma linearObjective_def (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linearObjective H Ψ b eps lam u =
      (1 / 2 : ℝ) * ‖H.toEuclideanLin u - b‖ ^ 2 + lam * smoothedL1Penalty eps (Ψ *ᵥ u.ofLp) :=
  rfl
@[simp, grind =] lemma linearObjective_zero_lam (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linearObjective H Ψ b eps 0 u = (1 / 2 : ℝ) * ‖H.toEuclideanLin u - b‖ ^ 2 := by
  simp [linearObjective_def]
@[simp, grind =] lemma linearObjective_neg_eps (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linearObjective H Ψ b (-eps) lam u = linearObjective H Ψ b eps lam u := by
  simp [linearObjective_def]

/-- Unsmoothed $\ell_1$-regularized linear inverse-problem objective
$\mathcal{J}(u) = \frac{1}{2}\|H u - b\|_2^2 + \lambda\|\Psi u\|_1$. -/
noncomputable def unsmoothedLinearObjective (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖H.toEuclideanLin u - b‖ ^ 2 + lam * ∑ j, |(Ψ *ᵥ u.ofLp) j|
lemma unsmoothedLinearObjective_def (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    unsmoothedLinearObjective H Ψ b lam u =
      (1 / 2 : ℝ) * ‖H.toEuclideanLin u - b‖ ^ 2 + lam * ∑ j, |(Ψ *ᵥ u.ofLp) j| := rfl
@[simp, grind =] lemma unsmoothedLinearObjective_zero_lam (u : EuclideanSpace ℝ (Fin n)) :
    unsmoothedLinearObjective H Ψ b 0 u = (1 / 2 : ℝ) * ‖H.toEuclideanLin u - b‖ ^ 2 := by
  simp [unsmoothedLinearObjective_def]
@[simp, grind =] lemma linearObjective_zero_eps (lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linearObjective H Ψ b 0 lam u = unsmoothedLinearObjective H Ψ b lam u := by
  simp [linearObjective_def, unsmoothedLinearObjective_def]

/-- For $\lambda \ge 0$, the unsmoothed objective is dominated by the smoothed objective. -/
theorem unsmoothedLinearObjective_le_linearObjective (eps : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : EuclideanSpace ℝ (Fin n)) :
    unsmoothedLinearObjective H Ψ b lam u ≤ linearObjective H Ψ b eps lam u := by
  rw [unsmoothedLinearObjective_def, linearObjective_def]
  gcongr; exact sum_abs_le_smoothedL1Penalty eps _

end LinearObjectives

/-! ### 3. Majorant Diagonal Weights and Majorant Hessian (Lemma A.1) -/

section MajorantWeights

open scoped Matrix Matrix.Norms.L2Operator

variable {d n : ℕ} (Ψ : Matrix (Fin d) (Fin n) ℝ)

/-- Diagonal majorant weight matrix
$P_\varepsilon^{(k)} = \mathrm{diag}\big(((\Psi u)_j^2 + \varepsilon^2)^{-1/4}\big)$. -/
noncomputable def majorantWeights (eps : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun j ↦ ((Ψ *ᵥ u.ofLp) j ^ 2 + eps ^ 2) ^ (-(1 / 4 : ℝ)))
lemma majorantWeights_def (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    majorantWeights Ψ eps u =
      Matrix.diagonal (fun j ↦ ((Ψ *ᵥ u.ofLp) j ^ 2 + eps ^ 2) ^ (-(1 / 4 : ℝ))) := rfl
@[simp, grind =] lemma majorantWeights_neg_eps (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    majorantWeights Ψ (-eps) u = majorantWeights Ψ eps u := by simp [majorantWeights_def]
@[simp, grind =] lemma majorantWeights_transpose (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    (majorantWeights Ψ eps u)ᵀ = majorantWeights Ψ eps u := by
  rw [majorantWeights_def, Matrix.diagonal_transpose]

/-- Squared diagonal weight entry
$w_{\varepsilon, j}(u) = ((\Psi u)_j^2 + \varepsilon^2)^{-1/2}$. -/
noncomputable def majorantWeightSqDiag (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) (j : Fin d) : ℝ :=
  (((Ψ *ᵥ u.ofLp) j) ^ 2 + eps ^ 2) ^ (-(1 / 2 : ℝ))
lemma majorantWeightSqDiag_def (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) (j : Fin d) :
    majorantWeightSqDiag Ψ eps u j = (((Ψ *ᵥ u.ofLp) j) ^ 2 + eps ^ 2) ^ (-(1 / 2 : ℝ)) := rfl
@[simp, grind =] lemma majorantWeightSqDiag_neg_eps (eps : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (j : Fin d) : majorantWeightSqDiag Ψ (-eps) u j = majorantWeightSqDiag Ψ eps u j := by
  simp [majorantWeightSqDiag_def]
@[simp, grind =] lemma majorantWeights_sq (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    (majorantWeights Ψ eps u) ^ 2 = Matrix.diagonal (majorantWeightSqDiag Ψ eps u) := by
  rw [majorantWeights_def, sq, Matrix.diagonal_mul_diagonal]
  congr 1 with j
  rw [← Real.rpow_add' (by positivity) (by norm_num)]; norm_num [majorantWeightSqDiag_def]

lemma majorantWeightSqDiag_eq_inv_sqrt (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) (j : Fin d) :
    majorantWeightSqDiag Ψ eps u j = (Real.sqrt ((Ψ *ᵥ u.ofLp) j ^ 2 + eps ^ 2))⁻¹ := by
  rw [majorantWeightSqDiag_def, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

lemma majorantWeightSqDiag_nonneg (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) (j : Fin d) :
    0 ≤ majorantWeightSqDiag Ψ eps u j := by
  rw [majorantWeightSqDiag_def]; exact Real.rpow_nonneg (by positivity) _

lemma majorantWeightSqDiag_pos {eps : ℝ} (heps : eps ≠ 0) (u : EuclideanSpace ℝ (Fin n))
    (j : Fin d) : 0 < majorantWeightSqDiag Ψ eps u j := by
  rw [majorantWeightSqDiag_def]; exact Real.rpow_pos_of_pos (by positivity) _

lemma majorantWeightSqDiag_le_inv {eps : ℝ} (heps : 0 < eps) (u : EuclideanSpace ℝ (Fin n))
    (j : Fin d) : majorantWeightSqDiag Ψ eps u j ≤ eps⁻¹ := by
  rw [majorantWeightSqDiag_eq_inv_sqrt]; refine inv_anti₀ heps ?_
  calc eps = Real.sqrt (eps ^ 2) := (Real.sqrt_sq heps.le).symm
    _ ≤ Real.sqrt ((Ψ *ᵥ u.ofLp) j ^ 2 + eps ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

lemma l2_opNorm_majorantWeights_sq_le {eps : ℝ} (heps : 0 < eps)
    (u : EuclideanSpace ℝ (Fin n)) : ‖(majorantWeights Ψ eps u) ^ 2‖ ≤ eps⁻¹ := by
  rw [majorantWeights_sq, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr heps.le)).2 fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (majorantWeightSqDiag_nonneg Ψ eps u j)]
  exact majorantWeightSqDiag_le_inv Ψ heps u j

end MajorantWeights

section MajorantHessian

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

variable {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)

private lemma transpose_majorantWeights_mul_psi (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    (majorantWeights Ψ eps u * Ψ)ᵀ * (majorantWeights Ψ eps u * Ψ) =
      Ψᵀ * (majorantWeights Ψ eps u) ^ 2 * Ψ := by
  simp only [Matrix.transpose_mul, majorantWeights_transpose, sq, Matrix.mul_assoc]

/-- Quadratic majorant Hessian
$Q^{(k)} = H^\top H + \lambda \Psi^\top (P_\varepsilon^{(k)})^2 \Psi$. -/
noncomputable def majorantHessian (eps lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Hᵀ * H + lam • (Ψᵀ * (majorantWeights Ψ eps u) ^ 2 * Ψ)
lemma majorantHessian_def (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    majorantHessian H Ψ eps lam u = Hᵀ * H + lam • (Ψᵀ * (majorantWeights Ψ eps u) ^ 2 * Ψ) :=
  rfl
@[simp, grind =] lemma majorantHessian_zero_lam (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    majorantHessian H Ψ eps 0 u = Hᵀ * H := by simp [majorantHessian_def]
@[simp, grind =] lemma majorantHessian_neg_eps (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    majorantHessian H Ψ (-eps) lam u = majorantHessian H Ψ eps lam u := by
  simp [majorantHessian_def]
@[simp, grind =] lemma majorantHessian_transpose (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    (majorantHessian H Ψ eps lam u)ᵀ = majorantHessian H Ψ eps lam u := by
  rw [majorantHessian_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_pow, majorantWeights_transpose, Matrix.mul_assoc]

/-- Symmetry (`IsHermitian`) of `Papers.arxiv_2605_06336.majorantHessian`. -/
theorem majorantHessian_isHermitian (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    (majorantHessian H Ψ eps lam u).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact majorantHessian_transpose H Ψ eps lam u

/-- Positive semidefiniteness of `Papers.arxiv_2605_06336.majorantHessian` for
$\lambda \ge 0$. -/
theorem majorantHessian_posSemidef (eps : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : EuclideanSpace ℝ (Fin n)) : (majorantHessian H Ψ eps lam u).PosSemidef := by
  rw [majorantHessian_def, ← transpose_majorantWeights_mul_psi]
  exact (Matrix.posSemidef_transpose_mul_self H).add
    ((Matrix.posSemidef_transpose_mul_self _).smul hlam)

/-- Identification of `Papers.arxiv_2605_06336.majorantHessian` with
`Matrix.genTikhonovNormal` for $\lambda \ge 0$. -/
theorem majorantHessian_eq_genTikhonovNormal (eps : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : EuclideanSpace ℝ (Fin n)) :
    majorantHessian H Ψ eps lam u =
      Matrix.genTikhonovNormal H (Real.sqrt lam • (majorantWeights Ψ eps u * Ψ)) 1 := by
  rw [Matrix.genTikhonovNormal_def, one_smul, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hlam, transpose_majorantWeights_mul_psi,
    majorantHessian_def]

/-- Spectral norm bound on the majorant Hessian (Lemma A.1): for $\varepsilon > 0$ and
$\lambda \ge 0$, $\|Q^{(k)}\|_2 \le \|H\|_2^2 + \frac{\lambda}{\varepsilon}\|\Psi\|_2^2$. -/
theorem l2_opNorm_majorantHessian_le {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 ≤ lam)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖majorantHessian H Ψ eps lam u‖ ≤ ‖H‖ ^ 2 + (lam / eps) * ‖Ψ‖ ^ 2 := by
  let := Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℝ)
  have hH : ‖Hᵀ * H‖ = ‖H‖ ^ 2 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial H, Matrix.l2_opNorm_conjTranspose_mul_self,
      sq]
  have hPsiT : ‖Ψᵀ‖ = ‖Ψ‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial Ψ, Matrix.l2_opNorm_conjTranspose]
  have hP2Psi : ‖Ψᵀ * (majorantWeights Ψ eps u) ^ 2 * Ψ‖ ≤ eps⁻¹ * ‖Ψ‖ ^ 2 := by
    calc ‖Ψᵀ * (majorantWeights Ψ eps u) ^ 2 * Ψ‖
        ≤ ‖Ψᵀ * (majorantWeights Ψ eps u) ^ 2‖ * ‖Ψ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Ψᵀ‖ * ‖(majorantWeights Ψ eps u) ^ 2‖) * ‖Ψ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (‖Ψ‖ * eps⁻¹) * ‖Ψ‖ := by
          rw [hPsiT]; gcongr; exact l2_opNorm_majorantWeights_sq_le Ψ heps u
      _ = eps⁻¹ * ‖Ψ‖ ^ 2 := by ring
  have hsmul : ‖lam • (Ψᵀ * (majorantWeights Ψ eps u) ^ 2 * Ψ)‖ ≤ (lam / eps) * ‖Ψ‖ ^ 2 := by
    calc ‖lam • (Ψᵀ * (majorantWeights Ψ eps u) ^ 2 * Ψ)‖
        ≤ ‖lam‖ * ‖Ψᵀ * (majorantWeights Ψ eps u) ^ 2 * Ψ‖ := norm_smul_le _ _
      _ = lam * ‖Ψᵀ * (majorantWeights Ψ eps u) ^ 2 * Ψ‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg hlam]
      _ ≤ lam * (eps⁻¹ * ‖Ψ‖ ^ 2) := mul_le_mul_of_nonneg_left hP2Psi hlam
      _ = (lam / eps) * ‖Ψ‖ ^ 2 := by rw [div_eq_mul_inv]; ring
  calc ‖majorantHessian H Ψ eps lam u‖
      ≤ ‖Hᵀ * H‖ + ‖lam • (Ψᵀ * (majorantWeights Ψ eps u) ^ 2 * Ψ)‖ := norm_add_le _ _
    _ ≤ ‖H‖ ^ 2 + (lam / eps) * ‖Ψ‖ ^ 2 := by rw [hH]; gcongr

/-- Uniform norm bound on `majorantHessian` under operator bounds $\|H\|_2 \le C_H$ and
$\|\Psi\|_2 \le C_\Psi$. -/
theorem l2_opNorm_majorantHessian_le_of_bounds {eps lam C_H C_Psi : ℝ} (heps : 0 < eps)
    (hlam : 0 ≤ lam) (hH : ‖H‖ ≤ C_H) (hΨ : ‖Ψ‖ ≤ C_Psi) (u : EuclideanSpace ℝ (Fin n)) :
    ‖majorantHessian H Ψ eps lam u‖ ≤ C_H ^ 2 + (lam / eps) * C_Psi ^ 2 :=
  (l2_opNorm_majorantHessian_le H Ψ heps hlam u).trans
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hH 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΨ 2) (div_nonneg hlam heps.le)))

/-- Sequence supremum bound $\sup_k \|Q^{(k)}(p^{(k)})\|_2 \le C_H^2 + \frac{\lambda}{\varepsilon}
C_\Psi^2$ for uniformly bounded forward operators and iterates. -/
theorem iSup_l2_opNorm_majorantHessian_le (Hseq : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (useq : ℕ → EuclideanSpace ℝ (Fin n)) {eps lam C_H C_Psi : ℝ} (heps : 0 < eps)
    (hlam : 0 ≤ lam) (hH : ∀ k, ‖Hseq k‖ ≤ C_H) (hΨ : ‖Ψ‖ ≤ C_Psi) :
    ⨆ k, ‖majorantHessian (Hseq k) Ψ eps lam (useq k)‖ ≤ C_H ^ 2 + (lam / eps) * C_Psi ^ 2 :=
  ciSup_le fun k ↦ l2_opNorm_majorantHessian_le_of_bounds (Hseq k) Ψ heps hlam (hH k) hΨ (useq k)

end MajorantHessian

/-! ### 4. Quadratic Majorant, Gradients, and MM Properties (i)–(iii) -/

section MajorantConst

open scoped Matrix

variable {d n : ℕ} (Ψ : Matrix (Fin d) (Fin n) ℝ)

/-- Constant term $c^{(k)}$ of the quadratic majorant $\mathcal{Q}(\cdot \mid u^{(k)})$. -/
noncomputable def majorantConst (eps lam : ℝ) (u_k : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (lam / 2) * ∑ j, ((Ψ *ᵥ u_k.ofLp) j ^ 2 + 2 * eps ^ 2) /
    Real.sqrt ((Ψ *ᵥ u_k.ofLp) j ^ 2 + eps ^ 2)
lemma majorantConst_def (eps lam : ℝ) (u_k : EuclideanSpace ℝ (Fin n)) :
    majorantConst Ψ eps lam u_k =
      (lam / 2) * ∑ j, ((Ψ *ᵥ u_k.ofLp) j ^ 2 + 2 * eps ^ 2) /
        Real.sqrt ((Ψ *ᵥ u_k.ofLp) j ^ 2 + eps ^ 2) := rfl
@[simp, grind =] lemma majorantConst_zero_lam (eps : ℝ) (u_k : EuclideanSpace ℝ (Fin n)) :
    majorantConst Ψ eps 0 u_k = 0 := by simp [majorantConst_def]
@[simp, grind =] lemma majorantConst_neg_eps (eps lam : ℝ) (u_k : EuclideanSpace ℝ (Fin n)) :
    majorantConst Ψ (-eps) lam u_k = majorantConst Ψ eps lam u_k := by
  simp [majorantConst_def]

end MajorantConst

section QuadraticMajorant

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

variable {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m))

/-- Quadratic majorant $\mathcal{Q}(u \mid u^{(k)}) = \frac{1}{2}\|Hu - b\|_2^2 +
\frac{\lambda}{2}\|P_\varepsilon^{(k)}\Psi u\|_2^2 + c^{(k)}$. -/
noncomputable def quadraticMajorant (eps lam : ℝ) (u_k u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖H.toEuclideanLin u - b‖ ^ 2 +
    (lam / 2) * ‖(majorantWeights Ψ eps u_k * Ψ).toEuclideanLin u‖ ^ 2 +
    majorantConst Ψ eps lam u_k
lemma quadraticMajorant_def (eps lam : ℝ) (u_k u : EuclideanSpace ℝ (Fin n)) :
    quadraticMajorant H Ψ b eps lam u_k u =
      (1 / 2 : ℝ) * ‖H.toEuclideanLin u - b‖ ^ 2 +
        (lam / 2) * ‖(majorantWeights Ψ eps u_k * Ψ).toEuclideanLin u‖ ^ 2 +
        majorantConst Ψ eps lam u_k := rfl
@[simp, grind =] lemma quadraticMajorant_zero_lam (eps : ℝ)
    (u_k u : EuclideanSpace ℝ (Fin n)) :
    quadraticMajorant H Ψ b eps 0 u_k u = (1 / 2 : ℝ) * ‖H.toEuclideanLin u - b‖ ^ 2 := by
  simp [quadraticMajorant_def]
@[simp, grind =] lemma quadraticMajorant_neg_eps (eps lam : ℝ)
    (u_k u : EuclideanSpace ℝ (Fin n)) :
    quadraticMajorant H Ψ b (-eps) lam u_k u = quadraticMajorant H Ψ b eps lam u_k u := by
  simp [quadraticMajorant_def]

/-- Gradient vector $\nabla_u \mathcal{J}_{\varepsilon,\lambda}(u) =
H^\top(Hu - b) + \lambda\Psi^\top (P_\varepsilon(u))^2 \Psi u$. -/
noncomputable def linearObjectiveGrad (eps lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (Hᵀ *ᵥ (H *ᵥ u.ofLp - b.ofLp) +
      lam • (Ψᵀ *ᵥ ((majorantWeights Ψ eps u) ^ 2 *ᵥ (Ψ *ᵥ u.ofLp))))
lemma linearObjectiveGrad_def (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linearObjectiveGrad H Ψ b eps lam u =
      (EuclideanSpace.equiv (Fin n) ℝ).symm
        (Hᵀ *ᵥ (H *ᵥ u.ofLp - b.ofLp) +
          lam • (Ψᵀ *ᵥ ((majorantWeights Ψ eps u) ^ 2 *ᵥ (Ψ *ᵥ u.ofLp)))) := rfl
@[simp, grind =] lemma linearObjectiveGrad_zero_lam (eps : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linearObjectiveGrad H Ψ b eps 0 u =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (Hᵀ *ᵥ (H *ᵥ u.ofLp - b.ofLp)) := by
  simp [linearObjectiveGrad_def]
@[simp, grind =] lemma linearObjectiveGrad_neg_eps (eps lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    linearObjectiveGrad H Ψ b (-eps) lam u = linearObjectiveGrad H Ψ b eps lam u := by
  simp [linearObjectiveGrad_def]

lemma linearObjectiveGrad_eq_majorantHessian_sub (eps lam : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linearObjectiveGrad H Ψ b eps lam u =
      (majorantHessian H Ψ eps lam u).toEuclideanLin u - Hᵀ.toEuclideanLin b := by
  ext i; rw [linearObjectiveGrad_def, PiLp.sub_apply]
  change (Hᵀ *ᵥ (H *ᵥ u.ofLp - b.ofLp) +
      lam • (Ψᵀ *ᵥ ((majorantWeights Ψ eps u) ^ 2 *ᵥ (Ψ *ᵥ u.ofLp)))) i = _
  simp only [majorantHessian_def, Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mul_assoc, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]; ring

private lemma norm_sq_majorantWeights_mul_psi (eps : ℝ) (u_k u : EuclideanSpace ℝ (Fin n)) :
    ‖(majorantWeights Ψ eps u_k * Ψ).toEuclideanLin u‖ ^ 2 =
      ∑ j, majorantWeightSqDiag Ψ eps u_k j * (Ψ *ᵥ u.ofLp) j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : ((majorantWeights Ψ eps u_k * Ψ).toEuclideanLin u) j =
      ((Ψ *ᵥ u_k.ofLp) j ^ 2 + eps ^ 2) ^ (-(1 / 4 : ℝ)) * (Ψ *ᵥ u.ofLp) j := by
    rw [Matrix.toLpLin_apply]; dsimp
    rw [← Matrix.mulVec_mulVec, majorantWeights_def, Matrix.mulVec_diagonal]
  rw [hj, Real.norm_eq_abs, sq_abs, mul_pow, mul_comm _ ((Ψ *ᵥ u.ofLp) j ^ 2),
    mul_comm ((Ψ *ᵥ u.ofLp) j ^ 2)]
  congr 1; rw [sq, ← Real.rpow_add' (by positivity) (by norm_num)]
  norm_num [majorantWeightSqDiag_def]

/-- Expanded quadratic-form representation matching eq. `\eqref{eq:Q_def}`. -/
theorem quadraticMajorant_eq_quad_form (eps lam : ℝ) (u_k u : EuclideanSpace ℝ (Fin n)) :
    quadraticMajorant H Ψ b eps lam u_k u =
      (1 / 2 : ℝ) * ⟪u, (majorantHessian H Ψ eps lam u_k).toEuclideanLin u⟫_ℝ -
        ⟪u, Hᵀ.toEuclideanLin b⟫_ℝ + ((1 / 2 : ℝ) * ‖b‖ ^ 2 + majorantConst Ψ eps lam u_k) := by
  have h1 : ‖H.toEuclideanLin u‖ ^ 2 = ⟪u, (Hᵀ * H).toEuclideanLin u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left H, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have h2 : ‖(majorantWeights Ψ eps u_k * Ψ).toEuclideanLin u‖ ^ 2 =
      ⟪u, (Ψᵀ * (majorantWeights Ψ eps u_k) ^ 2 * Ψ).toEuclideanLin u⟫_ℝ := by
    let PΨ := majorantWeights Ψ eps u_k * Ψ
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left PΨ, Matrix.toEuclideanLin,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2 PΨᵀ PΨ, transpose_majorantWeights_mul_psi]
  have hQ : ⟪u, (majorantHessian H Ψ eps lam u_k).toEuclideanLin u⟫_ℝ =
      ⟪u, (Hᵀ * H).toEuclideanLin u⟫_ℝ +
        lam * ⟪u, (Ψᵀ * (majorantWeights Ψ eps u_k) ^ 2 * Ψ).toEuclideanLin u⟫_ℝ := by
    rw [majorantHessian_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      inner_add_right, real_inner_smul_right]
  rw [quadraticMajorant_def, norm_sub_sq_real, h1, h2, inner_toEuclideanLin_left H u b, hQ]; ring

private lemma quadraticMajorant_reg_eq_sum (eps lam : ℝ) (u_k u : EuclideanSpace ℝ (Fin n)) :
    (lam / 2) * ‖(majorantWeights Ψ eps u_k * Ψ).toEuclideanLin u‖ ^ 2 +
        majorantConst Ψ eps lam u_k =
      lam * ∑ j, (1 / 2 : ℝ) *
        (((Ψ *ᵥ u_k.ofLp) j ^ 2 + eps ^ 2) ^ (-(1 / 2 : ℝ)) * (Ψ *ᵥ u.ofLp) j ^ 2 +
          ((Ψ *ᵥ u_k.ofLp) j ^ 2 + 2 * eps ^ 2) / smoothedAbs eps ((Ψ *ᵥ u_k.ofLp) j)) := by
  rw [norm_sq_majorantWeights_mul_psi Ψ, majorantConst_def]
  simp only [majorantWeightSqDiag_def, smoothedAbs_def]
  rw [← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Majorant property (i) (tangency at $u^{(k)}$) whenever $\varepsilon \ne 0$. -/
theorem quadraticMajorant_self {eps : ℝ} (heps : eps ≠ 0) (lam : ℝ)
    (u_k : EuclideanSpace ℝ (Fin n)) :
    quadraticMajorant H Ψ b eps lam u_k u_k = linearObjective H Ψ b eps lam u_k := by
  rw [quadraticMajorant_def, add_assoc, quadraticMajorant_reg_eq_sum Ψ eps lam u_k u_k,
    linearObjective_def, smoothedL1Penalty_def]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smoothedAbs_majorant_eq heps ((Ψ *ᵥ u_k.ofLp) j) ((Ψ *ᵥ u_k.ofLp) j), sub_self,
    zero_pow two_ne_zero, zero_div, add_zero]

private lemma hasGradientAt_smoothedAbs_row {eps : ℝ} (heps : eps ≠ 0)
    (u : EuclideanSpace ℝ (Fin n)) (j : Fin d) :
    HasGradientAt (fun v ↦ smoothedAbs eps ((Ψ *ᵥ v.ofLp) j))
      (((Ψ *ᵥ u.ofLp) j / smoothedAbs eps ((Ψ *ᵥ u.ofLp) j)) • WithLp.toLp 2 (Ψ j)) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ (Ψ *ᵥ v.ofLp) j)
      (innerSL ℝ (WithLp.toLp 2 (Ψ j))) u := by
    have hrow : (fun v : EuclideanSpace ℝ (Fin n) ↦ (Ψ *ᵥ v.ofLp) j) =
        fun v ↦ ⟪WithLp.toLp 2 (Ψ j), v⟫_ℝ := funext fun v ↦ toEuclideanLin_row_inner_eq Ψ v j
    rw [hrow]; exact (innerSL ℝ (WithLp.toLp 2 (Ψ j))).hasFDerivAt
  refine ((hasDerivAt_smoothedAbs heps ((Ψ *ᵥ u.ofLp) j)).comp_hasFDerivAt u hcoord).congr_fderiv
    ?_
  ext w; simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]

/-- Differentiability and gradient formula for $\mathcal{J}_{\varepsilon,\lambda}$ when
$\varepsilon \ne 0$. -/
theorem hasGradientAt_linearObjective {eps : ℝ} (heps : eps ≠ 0) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (linearObjective H Ψ b eps lam) (linearObjectiveGrad H Ψ b eps lam u) u := by
  have hf1 := (hasGradientAt_half_norm_sq_sub H b u).hasFDerivAt
  have hf2 := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasGradientAt_smoothedAbs_row Ψ heps u j).hasFDerivAt).const_mul lam
  rw [hasGradientAt_iff_hasFDerivAt]; refine (hf1.add hf2).congr_fderiv ?_; ext w
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hdata : ⟪Hᵀ.toEuclideanLin (H.toEuclideanLin u - b), w⟫_ℝ =
      ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm (Hᵀ *ᵥ (H *ᵥ u.ofLp - b.ofLp)), w⟫_ℝ := by congr 1
  have hdiag : Matrix.diagonal (majorantWeightSqDiag Ψ eps u) *ᵥ (Ψ *ᵥ u.ofLp) =
      fun j ↦ majorantWeightSqDiag Ψ eps u j * (Ψ *ᵥ u.ofLp) j :=
    funext fun j ↦ Matrix.mulVec_diagonal _ _ j
  have hreg : lam * ∑ j, ⟪((Ψ *ᵥ u.ofLp) j / smoothedAbs eps ((Ψ *ᵥ u.ofLp) j)) •
        WithLp.toLp 2 (Ψ j), w⟫_ℝ =
      ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm
        (lam • (Ψᵀ *ᵥ ((majorantWeights Ψ eps u) ^ 2 *ᵥ (Ψ *ᵥ u.ofLp)))), w⟫_ℝ := by
    rw [majorantWeights_sq, hdiag]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      ofLp_euclideanSpace_equiv_symm, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply,
      majorantWeightSqDiag_eq_inv_sqrt, smoothedAbs_def]
    rw [Finset.mul_sum]; conv_lhs => enter [2, j]; rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = w.ofLp i * (lam * ∑ j, Ψ j i * _); rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [div_eq_mul_inv]; ring
  have hsplit : linearObjectiveGrad H Ψ b eps lam u =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (Hᵀ *ᵥ (H *ᵥ u.ofLp - b.ofLp)) +
      (EuclideanSpace.equiv (Fin n) ℝ).symm
        (lam • (Ψᵀ *ᵥ ((majorantWeights Ψ eps u) ^ 2 *ᵥ (Ψ *ᵥ u.ofLp)))) := rfl
  rw [hsplit, inner_add_left, ← hdata, ← hreg]

/-- Differentiability and exact gradient formula for $\mathcal{Q}(\cdot \mid u^{(k)})$. -/
theorem hasGradientAt_quadraticMajorant (eps lam : ℝ) (u_k u : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadraticMajorant H Ψ b eps lam u_k)
      ((majorantHessian H Ψ eps lam u_k).toEuclideanLin u - Hᵀ.toEuclideanLin b) u := by
  let PΨ := majorantWeights Ψ eps u_k * Ψ
  have heq : quadraticMajorant H Ψ b eps lam u_k = fun v ↦
      ((1 / 2 : ℝ) * ‖H.toEuclideanLin v - b‖ ^ 2 +
        lam * ((1 / 2 : ℝ) * ‖PΨ.toEuclideanLin v - 0‖ ^ 2)) +
        majorantConst Ψ eps lam u_k := by ext v; rw [quadraticMajorant_def, sub_zero]; ring
  have hf1 := (hasGradientAt_half_norm_sq_sub H b u).hasFDerivAt
  have hf2 := ((hasGradientAt_half_norm_sq_sub PΨ 0 u).hasFDerivAt).const_mul lam
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine ((hf1.add hf2).add (hasFDerivAt_const (majorantConst Ψ eps lam u_k) u)).congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, add_zero, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, sub_zero]
  have h1 : Hᵀ.toEuclideanLin (H.toEuclideanLin u - b) =
      (Hᵀ * H).toEuclideanLin u - Hᵀ.toEuclideanLin b := by
    rw [map_sub, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have h2 : PΨᵀ.toEuclideanLin (PΨ.toEuclideanLin u) =
      (Ψᵀ * (majorantWeights Ψ eps u_k) ^ 2 * Ψ).toEuclideanLin u := by
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2 PΨᵀ PΨ,
      transpose_majorantWeights_mul_psi]
  have hQ : (majorantHessian H Ψ eps lam u_k).toEuclideanLin u - Hᵀ.toEuclideanLin b =
      ((Hᵀ * H).toEuclideanLin u - Hᵀ.toEuclideanLin b) +
        lam • (Ψᵀ * (majorantWeights Ψ eps u_k) ^ 2 * Ψ).toEuclideanLin u := by
    rw [majorantHessian_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]; abel
  rw [hQ, inner_add_left, real_inner_smul_left, ← h1, ← h2]

/-- Gradient of $\mathcal{J}_{\varepsilon,\lambda}$ equals `linearObjectiveGrad` for
$\varepsilon \ne 0$. -/
theorem gradient_linearObjective_eq {eps : ℝ} (heps : eps ≠ 0) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    gradient (linearObjective H Ψ b eps lam) u = linearObjectiveGrad H Ψ b eps lam u :=
  (hasGradientAt_linearObjective H Ψ b heps lam u).gradient

/-- Majorant property (ii) (gradient tangency at $u^{(k)}$) whenever $\varepsilon \ne 0$. -/
theorem gradient_quadraticMajorant_self {eps : ℝ} (heps : eps ≠ 0) (lam : ℝ)
    (u_k : EuclideanSpace ℝ (Fin n)) :
    gradient (quadraticMajorant H Ψ b eps lam u_k) u_k =
      gradient (linearObjective H Ψ b eps lam) u_k := by
  rw [(hasGradientAt_quadraticMajorant H Ψ b eps lam u_k u_k).gradient,
    ← linearObjectiveGrad_eq_majorantHessian_sub, gradient_linearObjective_eq H Ψ b heps lam u_k]

/-- Majorant property (iii) (global majorization of the smoothed objective) when
$\varepsilon \ne 0$ and $\lambda \ge 0$. -/
theorem linearObjective_le_quadraticMajorant {eps lam : ℝ} (heps : eps ≠ 0) (hlam : 0 ≤ lam)
    (u_k u : EuclideanSpace ℝ (Fin n)) :
    linearObjective H Ψ b eps lam u ≤ quadraticMajorant H Ψ b eps lam u_k u := by
  rw [linearObjective_def, quadraticMajorant_def, add_assoc,
    quadraticMajorant_reg_eq_sum Ψ eps lam u_k u, smoothedL1Penalty_def]
  gcongr with j; exact smoothedAbs_le_majorant heps ((Ψ *ᵥ u_k.ofLp) j) ((Ψ *ᵥ u.ofLp) j)

/-- Global majorization of the unsmoothed $\ell_1$ objective by the quadratic majorant for
$\varepsilon \ne 0$ and $\lambda \ge 0$. -/
theorem unsmoothedLinearObjective_le_quadraticMajorant {eps lam : ℝ} (heps : eps ≠ 0)
    (hlam : 0 ≤ lam) (u_k u : EuclideanSpace ℝ (Fin n)) :
    unsmoothedLinearObjective H Ψ b lam u ≤ quadraticMajorant H Ψ b eps lam u_k u :=
  (unsmoothedLinearObjective_le_linearObjective H Ψ b eps hlam u).trans
    (linearObjective_le_quadraticMajorant H Ψ b heps hlam u_k u)

/-- MM descent principle: $\mathcal{Q}(u \mid u^{(k)}) \le \mathcal{Q}(u^{(k)} \mid u^{(k)})$
implies $\mathcal{J}_{\varepsilon,\lambda}(u) \le \mathcal{J}_{\varepsilon,\lambda}(u^{(k)})$. -/
theorem linearObjective_le_of_quadraticMajorant_le {eps lam : ℝ} (heps : eps ≠ 0)
    (hlam : 0 ≤ lam) {u_k u : EuclideanSpace ℝ (Fin n)}
    (hq : quadraticMajorant H Ψ b eps lam u_k u ≤ quadraticMajorant H Ψ b eps lam u_k u_k) :
    linearObjective H Ψ b eps lam u ≤ linearObjective H Ψ b eps lam u_k :=
  (linearObjective_le_quadraticMajorant H Ψ b heps hlam u_k u).trans
    (hq.trans_eq (quadraticMajorant_self H Ψ b heps lam u_k))

end QuadraticMajorant

/-! ### 5. Optimality, Normal Equations, and Exact Line-Search Descent -/

section OptimalityAndDescent

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

variable {m n d : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m))

private lemma quadraticMajorant_eq_genTikhonovObj (eps : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (u_k u : EuclideanSpace ℝ (Fin n)) :
    quadraticMajorant H Ψ b eps lam u_k u =
      Matrix.genTikhonovObj H (Real.sqrt lam • (majorantWeights Ψ eps u_k * Ψ)) b.ofLp 0 1
        u.ofLp + majorantConst Ψ eps lam u_k := by
  rw [quadraticMajorant_def, Matrix.genTikhonovObj_def]
  have h1 : ‖H.toEuclideanLin u - b‖ ^ 2 =
      PaperLib.Matrix.vecL2NormSq (H *ᵥ u.ofLp - b.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq, PaperLib.Matrix.vecL2NormSq_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
  have h2 : lam * ‖(majorantWeights Ψ eps u_k * Ψ).toEuclideanLin u‖ ^ 2 =
      PaperLib.Matrix.vecL2NormSq
        ((Real.sqrt lam • (majorantWeights Ψ eps u_k * Ψ)) *ᵥ u.ofLp - 0) := by
    rw [sub_zero, Matrix.smul_mulVec, EuclideanSpace.norm_sq_eq,
      PaperLib.Matrix.vecL2NormSq_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hlam]
  rw [show lam / 2 * ‖(majorantWeights Ψ eps u_k * Ψ).toEuclideanLin u‖ ^ 2 =
    (1 / 2 : ℝ) * (lam * ‖(majorantWeights Ψ eps u_k * Ψ).toEuclideanLin u‖ ^ 2) by ring, h1, h2]

/-- Global optimality equivalence for the quadratic majorant (eq. `\eqref{eq:normal_equations}`):
for $\lambda \ge 0$, $u^*$ minimizes $\mathcal{Q}(\cdot \mid u^{(k)})$ iff
$Q^{(k)} u^* = H^\top b$. -/
theorem isMinOn_quadraticMajorant_iff_normal_eq (eps : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (u_k uStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (quadraticMajorant H Ψ b eps lam u_k) Set.univ uStar ↔
      majorantHessian H Ψ eps lam u_k *ᵥ uStar.ofLp = Hᵀ *ᵥ b.ofLp := by
  let L := Real.sqrt lam • (majorantWeights Ψ eps u_k * Ψ)
  have hmin : IsMinOn (quadraticMajorant H Ψ b eps lam u_k) Set.univ uStar ↔
      IsMinOn (Matrix.genTikhonovObj H L b.ofLp 0 1) Set.univ uStar.ofLp := by
    simp only [isMinOn_univ_iff]; refine ⟨fun h x ↦ ?_, fun h u ↦ ?_⟩
    · have h' := h (WithLp.toLp 2 x)
      rw [quadraticMajorant_eq_genTikhonovObj H Ψ b eps hlam u_k (WithLp.toLp 2 x),
        quadraticMajorant_eq_genTikhonovObj H Ψ b eps hlam u_k uStar] at h'; linarith
    · rw [quadraticMajorant_eq_genTikhonovObj H Ψ b eps hlam u_k u,
        quadraticMajorant_eq_genTikhonovObj H Ψ b eps hlam u_k uStar]; linarith [h u.ofLp]
  rw [hmin, Matrix.isMinOn_genTikhonovObj_iff_normal_eq H L b.ofLp 0 zero_le_one uStar.ofLp,
    ← majorantHessian_eq_genTikhonovNormal H Ψ eps hlam u_k]
  simp [Matrix.genTikhonovRHS_def]

/-- Exact quadratic expansion of $\mathcal{Q}(\cdot \mid u^{(k)})$ around $u^{(k)}$. -/
theorem quadraticMajorant_sub_self_eq (eps lam : ℝ) (u_k u : EuclideanSpace ℝ (Fin n)) :
    quadraticMajorant H Ψ b eps lam u_k u - quadraticMajorant H Ψ b eps lam u_k u_k =
      ⟪linearObjectiveGrad H Ψ b eps lam u_k, u - u_k⟫_ℝ +
        (1 / 2 : ℝ) * ⟪u - u_k, (majorantHessian H Ψ eps lam u_k).toEuclideanLin (u - u_k)⟫_ℝ := by
  have hMsym : ∀ x y : EuclideanSpace ℝ (Fin n),
      ⟪x, (majorantHessian H Ψ eps lam u_k).toEuclideanLin y⟫_ℝ =
        ⟪y, (majorantHessian H Ψ eps lam u_k).toEuclideanLin x⟫_ℝ := fun x y ↦ by
    rw [real_inner_comm, inner_toEuclideanLin_left (majorantHessian H Ψ eps lam u_k) y x,
      majorantHessian_transpose]
  rw [quadraticMajorant_eq_quad_form, quadraticMajorant_eq_quad_form,
    linearObjectiveGrad_eq_majorantHessian_sub]
  set dvec := u - u_k; rw [show u = u_k + dvec from (add_sub_cancel u_k u).symm]
  simp only [map_add, inner_add_left, inner_add_right, inner_sub_left]
  rw [hMsym u_k dvec,
    real_inner_comm ((majorantHessian H Ψ eps lam u_k).toEuclideanLin u_k) dvec,
    real_inner_comm (Hᵀ.toEuclideanLin b) dvec]; ring

/-- Nondegeneracy of $\langle r^{(k)}, Q^{(k)} r^{(k)}\rangle$ along any nonzero gradient
$r^{(k)} = \nabla \mathcal{J}_{\varepsilon,\lambda}(u^{(k)})$ for $\lambda \ge 0$. -/
theorem inner_linearObjectiveGrad_majorantHessian_pos_of_ne_zero (eps : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {u_k : EuclideanSpace ℝ (Fin n)}
    (hr : linearObjectiveGrad H Ψ b eps lam u_k ≠ 0) :
    0 < ⟪linearObjectiveGrad H Ψ b eps lam u_k,
      (majorantHessian H Ψ eps lam u_k).toEuclideanLin
        (linearObjectiveGrad H Ψ b eps lam u_k)⟫_ℝ := by
  let r := linearObjectiveGrad H Ψ b eps lam u_k
  let PΨ := majorantWeights Ψ eps u_k * Ψ
  have hquad : ⟪r, (majorantHessian H Ψ eps lam u_k).toEuclideanLin r⟫_ℝ =
      ‖H.toEuclideanLin r‖ ^ 2 + lam * ‖PΨ.toEuclideanLin r‖ ^ 2 := by
    rw [majorantHessian_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      inner_add_right, real_inner_smul_right, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left H, inner_toEuclideanLin_left PΨ,
      Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2 Hᵀ H,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2 PΨᵀ PΨ,
      transpose_majorantWeights_mul_psi]
  refine lt_of_le_of_ne (by rw [hquad]; positivity) (Ne.symm fun hzero ↦ hr ?_)
  rw [hquad] at hzero
  have hH_zero : H.toEuclideanLin r = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    have : 0 ≤ lam * ‖PΨ.toEuclideanLin r‖ ^ 2 := mul_nonneg hlam (sq_nonneg _)
    linarith [sq_nonneg ‖H.toEuclideanLin r‖]
  have hP2_zero : lam • ((majorantWeights Ψ eps u_k) ^ 2 *ᵥ (Ψ *ᵥ r.ofLp)) = 0 := by
    have hl : lam * ‖PΨ.toEuclideanLin r‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖H.toEuclideanLin r‖, mul_nonneg hlam (sq_nonneg ‖PΨ.toEuclideanLin r‖)]
    rcases mul_eq_zero.mp hl with rfl | hnorm
    · simp
    · have hp : PΨ.toEuclideanLin r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      have hmv : majorantWeights Ψ eps u_k *ᵥ (Ψ *ᵥ r.ofLp) = 0 := by
        ext j; simpa [PΨ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
          congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hp
      rw [sq, ← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero, smul_zero]
  have hnorm_sq : ‖r‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have hinner1 : ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm (Hᵀ *ᵥ (H *ᵥ u_k.ofLp - b.ofLp)), r⟫_ℝ =
        0 := by
      have hl : (EuclideanSpace.equiv (Fin n) ℝ).symm (Hᵀ *ᵥ (H *ᵥ u_k.ofLp - b.ofLp)) =
          Hᵀ.toEuclideanLin (WithLp.toLp 2 (H *ᵥ u_k.ofLp - b.ofLp)) := by
        ext i; rw [Matrix.toLpLin_apply]; rfl
      rw [hl, real_inner_comm, ← inner_toEuclideanLin_left H r, hH_zero, inner_zero_left]
    have hinner2 : ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm
        (lam • (Ψᵀ *ᵥ ((majorantWeights Ψ eps u_k) ^ 2 *ᵥ (Ψ *ᵥ u_k.ofLp)))), r⟫_ℝ = 0 := by
      let v₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Ψ *ᵥ u_k.ofLp)
      let P2 := (majorantWeights Ψ eps u_k) ^ 2
      have hl : (EuclideanSpace.equiv (Fin n) ℝ).symm (lam • (Ψᵀ *ᵥ (P2 *ᵥ (Ψ *ᵥ u_k.ofLp)))) =
          lam • Ψᵀ.toEuclideanLin (P2.toEuclideanLin v₁) := by
        ext i; simp [v₁, Matrix.toLpLin_apply]
      have hP2T : P2ᵀ = P2 := by dsimp [P2]; rw [Matrix.transpose_pow, majorantWeights_transpose]
      have hP2r : lam • P2.toEuclideanLin (Ψ.toEuclideanLin r) = 0 := by
        ext j; rw [PiLp.smul_apply, Matrix.toLpLin_apply]; exact congr_fun hP2_zero j
      rw [hl, real_inner_smul_left, inner_toEuclideanLin_left Ψᵀ, Matrix.transpose_transpose,
        inner_toEuclideanLin_left P2, hP2T, ← real_inner_smul_right, hP2r, inner_zero_right]
    have hsplit : r = (EuclideanSpace.equiv (Fin n) ℝ).symm (Hᵀ *ᵥ (H *ᵥ u_k.ofLp - b.ofLp)) +
        (EuclideanSpace.equiv (Fin n) ℝ).symm
          (lam • (Ψᵀ *ᵥ ((majorantWeights Ψ eps u_k) ^ 2 *ᵥ (Ψ *ᵥ u_k.ofLp)))) := rfl
    nth_rw 1 [hsplit]; rw [inner_add_left, hinner1, hinner2, add_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

/-- Exact line-search decrease along $-r^{(k)} = -\nabla \mathcal{J}_{\varepsilon,\lambda}(u^{(k)})$
from Lemma A.2: $\mathcal{Q}(u^{(k)} - \alpha^* r^{(k)} \mid u^{(k)}) \le
\mathcal{Q}(u^{(k)} \mid u^{(k)}) - \frac{\|r^{(k)}\|_2^2}{2\mu}$. -/
theorem quadraticMajorant_exactLineSearch_le (eps : ℝ) {lam μ : ℝ} (hlam : 0 ≤ lam)
    {u_k : EuclideanSpace ℝ (Fin n)} (hM : ‖majorantHessian H Ψ eps lam u_k‖ ≤ μ)
    (hr : linearObjectiveGrad H Ψ b eps lam u_k ≠ 0) :
    let r := linearObjectiveGrad H Ψ b eps lam u_k
    let α := ‖r‖ ^ 2 / ⟪r, (majorantHessian H Ψ eps lam u_k).toEuclideanLin r⟫_ℝ
    quadraticMajorant H Ψ b eps lam u_k (u_k - α • r) ≤
      quadraticMajorant H Ψ b eps lam u_k u_k - ‖r‖ ^ 2 / (2 * μ) := by
  set M := majorantHessian H Ψ eps lam u_k
  set r := linearObjectiveGrad H Ψ b eps lam u_k
  set α := ‖r‖ ^ 2 / ⟪r, M.toEuclideanLin r⟫_ℝ
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hq_pos : 0 < ⟪r, M.toEuclideanLin r⟫_ℝ :=
    inner_linearObjectiveGrad_majorantHessian_pos_of_ne_zero H Ψ b eps hlam hr
  have hq_le : ⟪r, M.toEuclideanLin r⟫_ℝ ≤ μ * ‖r‖ ^ 2 := by
    calc ⟪r, M.toEuclideanLin r⟫_ℝ ≤ ‖r‖ * ‖M.toEuclideanLin r‖ := real_inner_le_norm _ _
      _ ≤ ‖r‖ * (‖M‖ * ‖r‖) := by gcongr; simpa [Matrix.toLpLin_apply] using M.l2_opNorm_mulVec r
      _ = ‖M‖ * ‖r‖ ^ 2 := by ring
      _ ≤ μ * ‖r‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
  have hμ_pos : 0 < μ := by nlinarith [sq_pos_of_pos hr_pos]
  have hexact : quadraticMajorant H Ψ b eps lam u_k (u_k - α • r) =
      quadraticMajorant H Ψ b eps lam u_k u_k - ‖r‖ ^ 4 / (2 * ⟪r, M.toEuclideanLin r⟫_ℝ) := by
    have hsub := quadraticMajorant_sub_self_eq H Ψ b eps lam u_k (u_k - α • r)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, map_neg, map_smul, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_left, real_inner_smul_right] at hsub
    have hcalc : -(α * ‖r‖ ^ 2) + (1 / 2 : ℝ) * (α * (α * ⟪r, M.toEuclideanLin r⟫_ℝ)) =
        -(‖r‖ ^ 4 / (2 * ⟪r, M.toEuclideanLin r⟫_ℝ)) := by
      dsimp only [α]; field_simp [hq_pos.ne']; ring
    linarith [hsub, hcalc]
  have hdiv : ‖r‖ ^ 2 / (2 * μ) ≤ ‖r‖ ^ 4 / (2 * ⟪r, M.toEuclideanLin r⟫_ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖r‖ ^ 2 * (2 * ⟪r, M.toEuclideanLin r⟫_ℝ)
        ≤ ‖r‖ ^ 2 * (2 * (μ * ‖r‖ ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = ‖r‖ ^ 4 * (2 * μ) := by ring
  linarith

/-- Objective decrease combining Lemma A.1 and properties (i) and (iii). -/
theorem exists_linearObjective_exactLineSearch_le {eps lam μ : ℝ} (heps : 0 < eps)
    (hlam : 0 ≤ lam) (hμ : ‖H‖ ^ 2 + (lam / eps) * ‖Ψ‖ ^ 2 ≤ μ)
    (u_k : EuclideanSpace ℝ (Fin n)) :
    ∃ u : EuclideanSpace ℝ (Fin n),
      linearObjective H Ψ b eps lam u ≤
        linearObjective H Ψ b eps lam u_k - ‖linearObjectiveGrad H Ψ b eps lam u_k‖ ^ 2 /
          (2 * μ) := by
  by_cases hr : linearObjectiveGrad H Ψ b eps lam u_k = 0
  · refine ⟨u_k, ?_⟩; simp [hr]
  · let r := linearObjectiveGrad H Ψ b eps lam u_k
    let α := ‖r‖ ^ 2 / ⟪r, (majorantHessian H Ψ eps lam u_k).toEuclideanLin r⟫_ℝ
    refine ⟨u_k - α • r, ?_⟩
    have hM : ‖majorantHessian H Ψ eps lam u_k‖ ≤ μ :=
      (l2_opNorm_majorantHessian_le H Ψ heps hlam u_k).trans hμ
    have hq := quadraticMajorant_exactLineSearch_le H Ψ b eps hlam hM hr
    have h1 := linearObjective_le_quadraticMajorant H Ψ b heps.ne' hlam u_k (u_k - α • r)
    linarith [quadraticMajorant_self H Ψ b heps.ne' lam u_k]

end OptimalityAndDescent

/-! ### 6. Concrete `Fin 2` Witness and Section 3.1 Unsmoothed Discrepancy Counterexample -/

section Witnesses

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

/-- **Concrete `Fin 2` non-degenerate witness**: taking $H = \mathrm{diag}(1, 0)$ and
$\Psi = \begin{pmatrix} -1 & 1 \\ 0 & 0 \end{pmatrix}$ (neither individually injective),
$b = (2, 0)$, $\varepsilon = 3$, $\lambda = 5$, and $u^{(k)} = (0, 4)$, the majorant Hessian
$Q^{(k)} = \begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix}$ is positive definite,
$u^* = (2, 2)$ minimizes $\mathcal{Q}(\cdot \mid u^{(k)})$, $\nabla\mathcal{J}(u^{(k)}) \ne 0$,
$\mathcal{J}_{\varepsilon,\lambda}(u^*) < \mathcal{J}_{\varepsilon,\lambda}(u^{(k)})$, and the
Lemma A.1 norm bound holds. -/
theorem finTwoMajorant_posDef_and_minimizer :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 1) else 0
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let u_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4]
    let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    ¬ Function.Injective H.mulVec ∧ ¬ Function.Injective Ψ.mulVec ∧
      (majorantHessian H Ψ 3 5 u_k).PosDef ∧
      IsMinOn (quadraticMajorant H Ψ b 3 5 u_k) Set.univ uStar ∧
      linearObjectiveGrad H Ψ b 3 5 u_k ≠ 0 ∧
      linearObjective H Ψ b 3 5 uStar < linearObjective H Ψ b 3 5 u_k ∧
      ‖majorantHessian H Ψ 3 5 u_k‖ ≤ ‖H‖ ^ 2 + (5 / 3 : ℝ) * ‖Ψ‖ ^ 2 := by
  dsimp only
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let Ψ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 1) else 0
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let u_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4]
  let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  have hH_mul : ∀ x : Fin 2 → ℝ, H *ᵥ x = fun i ↦ if i = 0 then x 0 else 0 := fun x ↦ by
    ext i; fin_cases i <;> simp [H, Matrix.mulVec, dotProduct]
  have hPsi_mul : ∀ x : Fin 2 → ℝ, Ψ *ᵥ x = fun i ↦ if i = 0 then x 1 - x 0 else 0 := fun x ↦ by
    ext i; fin_cases i
    · simp [Ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [Ψ, Matrix.mulVec, dotProduct]
  have hH_ninj : ¬ Function.Injective H.mulVec := fun hinj ↦ by
    have heq : H *ᵥ Pi.single 1 (1 : ℝ) = H *ᵥ 0 := by
      rw [hH_mul, Matrix.mulVec_zero]; ext i; fin_cases i <;> simp
    have h0 := congr_fun (hinj heq) 1; simp at h0
  have hPsi_ninj : ¬ Function.Injective Ψ.mulVec := fun hinj ↦ by
    have heq : Ψ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = Ψ *ᵥ 0 := by
      rw [hPsi_mul, Matrix.mulVec_zero]; ext i; fin_cases i <;> simp
    have h0 := congr_fun (hinj heq) 0; simp at h0
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hPsq : (majorantWeights Ψ 3 u_k) ^ 2 = Matrix.diagonal ![1 / 5, 1 / 3] := by
    rw [majorantWeights_sq]; congr 1 with j
    rw [majorantWeightSqDiag_eq_inv_sqrt, hPsi_mul]
    fin_cases j <;> norm_num [u_k, hsqrt9, hsqrt25]
  have hQ_entries : majorantHessian H Ψ 3 5 u_k =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 2 else -1) else (if j = 0 then -1 else 1) := by
    ext i j; rw [majorantHessian_def, hPsq]
    fin_cases i <;> fin_cases j <;>
      simp [H, Ψ, Matrix.mul_apply, Matrix.diagonal, Function.swap]; norm_num
  have hpd : (majorantHessian H Ψ 3 5 u_k).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨majorantHessian_isHermitian H Ψ 3 5 u_k, fun x hx ↦ ?_⟩
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth; push Not at hboth; exact hx (funext fun i ↦ by fin_cases i <;> simp [hboth])
    have hcalc : star x ⬝ᵥ majorantHessian H Ψ 3 5 u_k *ᵥ x = x 0 ^ 2 + (x 0 - x 1) ^ 2 := by
      rw [hQ_entries]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hcalc]
    rcases hx_ne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · by_cases h0 : x 0 = 0
      · simp [h0, sq_pos_of_ne_zero h1]
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  have hnormal : majorantHessian H Ψ 3 5 u_k *ᵥ uStar.ofLp = Hᵀ *ᵥ b.ofLp := by
    ext i; rw [hQ_entries]
    fin_cases i <;>
      simp [H, b, uStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hmin : IsMinOn (quadraticMajorant H Ψ b 3 5 u_k) Set.univ uStar :=
    (isMinOn_quadraticMajorant_iff_normal_eq H Ψ b 3 (by norm_num) u_k uStar).mpr hnormal
  have hr_ne : linearObjectiveGrad H Ψ b 3 5 u_k ≠ 0 := fun h0 ↦ by
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [linearObjectiveGrad_eq_majorantHessian_sub] at hcoord
    simp only [PiLp.sub_apply, Matrix.toLpLin_apply, PiLp.zero_apply] at hcoord
    rw [hQ_entries] at hcoord
    simp [H, b, u_k, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hcoord
    norm_num at hcoord
  have hJ_lt : linearObjective H Ψ b 3 5 uStar < linearObjective H Ψ b 3 5 u_k := by
    have hJstar : linearObjective H Ψ b 3 5 uStar = 30 := by
      rw [linearObjective_def, smoothedL1Penalty_def, EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toLpLin_apply, hH_mul, hPsi_mul, smoothedAbs_def, Fin.sum_univ_two]
      norm_num [b, uStar, hsqrt9]
    have hJk : linearObjective H Ψ b 3 5 u_k = 42 := by
      rw [linearObjective_def, smoothedL1Penalty_def, EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toLpLin_apply, hH_mul, hPsi_mul, smoothedAbs_def, Fin.sum_univ_two]
      norm_num [b, u_k, hsqrt9, hsqrt25]
    linarith
  exact ⟨hH_ninj, hPsi_ninj, hpd, hmin, hr_ne, hJ_lt,
    l2_opNorm_majorantHessian_le H Ψ (by norm_num) (by norm_num) u_k⟩

/-- **Section 3.1 unsmoothed discrepancy counterexample**: for $m = n = d = 1$, $H = 1$,
$\Psi = 1$, $b = 0$, $\lambda = 1$, $\varepsilon = 1$, and $u^{(k)} = 0$, no constant
$c \in \mathbb{R}$ satisfies both tangency to the unsmoothed $\ell_1$ objective $\mathcal{J}$ at
$u^{(k)}$ and global majorization of $\mathcal{J}$. -/
theorem not_exists_const_tangency_and_majorant_unsmoothed :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ψ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let u_k : EuclideanSpace ℝ (Fin 1) := 0
    ¬ ∃ c : ℝ,
        ((1 / 2 : ℝ) * ‖H.toEuclideanLin u_k - b‖ ^ 2 +
            (1 / 2 : ℝ) * ‖(majorantWeights Ψ 1 u_k * Ψ).toEuclideanLin u_k‖ ^ 2 + c =
          unsmoothedLinearObjective H Ψ b 1 u_k) ∧
        (∀ u : EuclideanSpace ℝ (Fin 1),
          unsmoothedLinearObjective H Ψ b 1 u ≤
            (1 / 2 : ℝ) * ‖H.toEuclideanLin u - b‖ ^ 2 +
              (1 / 2 : ℝ) * ‖(majorantWeights Ψ 1 u_k * Ψ).toEuclideanLin u‖ ^ 2 + c) := by
  dsimp only
  rintro ⟨c, htan, hmaj⟩
  have hc0 : c = 0 := by simpa [unsmoothedLinearObjective_def] using htan
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  have htest := hmaj u
  have hP : majorantWeights (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      (0 : EuclideanSpace ℝ (Fin 1)) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [majorantWeights_def, Matrix.diagonal]
  rw [hc0, hP, Matrix.one_mul, unsmoothedLinearObjective_def, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq] at htest
  simp only [Matrix.toLpLin_apply, Matrix.one_mulVec, sub_zero, Fin.sum_univ_one,
    WithLp.ofLp_toLp, u] at htest
  norm_num at htest

end Witnesses

end Papers.arxiv_2605_06336
