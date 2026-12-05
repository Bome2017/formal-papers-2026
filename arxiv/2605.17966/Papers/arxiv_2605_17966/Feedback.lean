module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Control-Channel Informativity for
   Koopman EDMDc under Behavior-Policy Data", arXiv:2605.17966,
   https://arxiv.org/abs/2605.17966. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2605_17966.ClosedLoop
public import Papers.arxiv_2605_17966.Defs
public import Papers.arxiv_2605_17966.Deterministic
public import Papers.arxiv_2605_17966.Schur

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.MetricEquivalence
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Certificate-to-Feedback Margin and End-to-End EDMDc Robustness

Formalizes Section 6 Corollary 1 of Yue Wu, *"Control-Channel
Informativity for Koopman EDMDc under Behavior-Policy Data"* (`arXiv:2605.17966`), connects the
feedback margin directly to the deterministic/fixed-design EDMDc bounds (Section 3) and the
closed-loop martingale bound (Section 4), and provides concrete non-vacuity witnesses exercising
the Schur, deterministic, martingale, and feedback theorems jointly.

## Main declarations

- `Papers.arxiv_2605_17966.closedLoopOp`: lifted linear closed-loop operator
  $F_L = A + B L$.
- `Papers.arxiv_2605_17966.cor_feedback`: Section 6 Corollary 1 on
  preservation of a quadratic Lyapunov margin $F_{\star,L}^\top P F_{\star,L} - P \preceq
  -\frac{\alpha}{2} I$.
- `Papers.arxiv_2605_17966.edmdc_feedback_robustness_deterministic`,
  `Papers.arxiv_2605_17966.edmdc_feedback_robustness_fixedDesign`, and
  `Papers.arxiv_2605_17966.edmdc_feedback_robustness_martingale`: end-to-end integration from
  the deterministic, fixed-design, and closed-loop martingale EDMDc bounds (`bHat_sub_eq`,
  `fixedDesign_subgaussian_bound`, `thm_martingale_sqrt_two`) to closed-loop Lyapunov stability
  of $(A_\star, B_\star)$.
- `Papers.arxiv_2605_17966.nonvacuity_witness_edmdc_feedback`,
  `Papers.arxiv_2605_17966.nonvacuity_witness_edmdc_feedback_fin2`,
  `Papers.arxiv_2605_17966.nonvacuity_witness_confounding`,
  `Papers.arxiv_2605_17966.nonvacuity_witness_fixedDesign_feedback`, and
  `Papers.arxiv_2605_17966.nonvacuity_witness_martingale_feedback`: concrete non-vacuity
  witnesses verifying that all hypotheses of `prop_schur`, `thm_deterministic`,
  `fixedDesign_subgaussian_bound`, `thm_martingale_sqrt_two`, and `cor_feedback` are jointly
  satisfiable.

## Source correspondence

- `main.tex`, Section 6 (`\label{cor:feedback}`, lines 271–295).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17966

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section FeedbackMargin

variable {ιZ ιU : Type*}

/-- Closed-loop lifted operator $F_L = A + B L$ under linear feedback $u = L z$. -/
def closedLoopOp [Fintype ιU]
    (A : Matrix ιZ ιZ ℝ) (B : Matrix ιZ ιU ℝ) (L : Matrix ιU ιZ ℝ) : Matrix ιZ ιZ ℝ :=
  A + B * L

/-- Definitional formula for `closedLoopOp`. -/
lemma closedLoopOp_def [Fintype ιU]
    (A : Matrix ιZ ιZ ℝ) (B : Matrix ιZ ιU ℝ) (L : Matrix ιU ιZ ℝ) :
    closedLoopOp A B L = A + B * L := by
  rfl

@[simp, grind =]
lemma closedLoopOp_apply [Fintype ιU]
    (A : Matrix ιZ ιZ ℝ) (B : Matrix ιZ ιU ℝ) (L : Matrix ιU ιZ ℝ) (i j : ιZ) :
    closedLoopOp A B L i j = (A + B * L) i j := by
  rfl

lemma closedLoopOp_sub [Fintype ιU]
    (A_hat A_star : Matrix ιZ ιZ ℝ) (B_hat B_star : Matrix ιZ ιU ℝ) (L : Matrix ιU ιZ ℝ) :
    closedLoopOp A_hat B_hat L - closedLoopOp A_star B_star L =
      (A_hat - A_star) + (B_hat - B_star) * L := by
  rw [closedLoopOp_def, closedLoopOp_def, Matrix.sub_mul]
  abel

lemma l2_opNorm_closedLoopOp_sub_le [Fintype ιZ] [DecidableEq ιZ] [Fintype ιU] [DecidableEq ιU]
    (A_hat A_star : Matrix ιZ ιZ ℝ) (B_hat B_star : Matrix ιZ ιU ℝ) (L : Matrix ιU ιZ ℝ)
    {η_A η_B : ℝ} (hA : ‖A_hat - A_star‖ ≤ η_A) (hB : ‖B_hat - B_star‖ ≤ η_B) :
    ‖closedLoopOp A_hat B_hat L - closedLoopOp A_star B_star L‖ ≤ η_A + ‖L‖ * η_B := by
  rw [closedLoopOp_sub]
  have htri : ‖(A_hat - A_star) + (B_hat - B_star) * L‖ ≤
      ‖A_hat - A_star‖ + ‖(B_hat - B_star) * L‖ := norm_add_le _ _
  have hmul : ‖(B_hat - B_star) * L‖ ≤ ‖B_hat - B_star‖ * ‖L‖ :=
    Matrix.l2_opNorm_mul (B_hat - B_star) L
  have hB' : ‖B_hat - B_star‖ * ‖L‖ ≤ η_B * ‖L‖ :=
    mul_le_mul_of_nonneg_right hB (norm_nonneg L)
  linarith

private lemma quadForm_isHermitian [Fintype ιZ]
    (F P : Matrix ιZ ιZ ℝ) (hP : P.IsHermitian) :
    (Fᵀ * P * F).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (Matrix.isHermitian_iff_isSymm.mp hP).eq, Matrix.mul_assoc]

private lemma neg_smul_one_isHermitian [DecidableEq ιZ] (c : ℝ) :
    (-(c • (1 : Matrix ιZ ιZ ℝ))).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg,
    Matrix.transpose_smul, Matrix.transpose_one]

private lemma inner_neg_smul_one_toEuclideanLin [Fintype ιZ] [DecidableEq ιZ]
    (c : ℝ) (z : EuclideanSpace ℝ ιZ) :
    ⟪z, (-(c • (1 : Matrix ιZ ιZ ℝ))).toEuclideanLin z⟫_ℝ = -(c * ‖z‖ ^ 2) := by
  rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    inner_neg_right, inner_smul_right,
    show (1 : Matrix ιZ ιZ ℝ).toEuclideanLin z = z by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply],
    real_inner_self_eq_norm_sq]

private lemma inner_quadForm_toEuclideanLin [Fintype ιZ] [DecidableEq ιZ]
    (F P : Matrix ιZ ιZ ℝ) (z : EuclideanSpace ℝ ιZ) :
    ⟪z, (Fᵀ * P * F).toEuclideanLin z⟫_ℝ =
      ⟪F.toEuclideanLin z, P.toEuclideanLin (F.toEuclideanLin z)⟫_ℝ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (F.inner_toEuclideanLin_toEuclideanLin P z).symm

/-- Sharp Hermitian Lyapunov perturbation bound underlying Corollary 1. -/
theorem cor_feedback_of_isHermitian [Fintype ιZ] [DecidableEq ιZ] [Fintype ιU] [DecidableEq ιU]
    (P : Matrix ιZ ιZ ℝ) (hP : P.IsHermitian) {α : ℝ}
    (A_hat A_star : Matrix ιZ ιZ ℝ) (B_hat B_star : Matrix ιZ ιU ℝ)
    (L : Matrix ιU ιZ ℝ) {η_A η_B : ℝ}
    (hA : ‖A_hat - A_star‖ ≤ η_A) (hB : ‖B_hat - B_star‖ ≤ η_B)
    (hLyap : (closedLoopOp A_hat B_hat L)ᵀ * P * (closedLoopOp A_hat B_hat L) - P ≤
      -(α • (1 : Matrix ιZ ιZ ℝ)))
    (hmargin : 2 * ‖P‖ * ‖closedLoopOp A_hat B_hat L‖ * (η_A + ‖L‖ * η_B) +
      ‖P‖ * (η_A + ‖L‖ * η_B) ^ 2 ≤ α / 2) :
    (closedLoopOp A_star B_star L)ᵀ * P * (closedLoopOp A_star B_star L) - P ≤
      -((α / 2) • (1 : Matrix ιZ ιZ ℝ)) := by
  let F_hat := closedLoopOp A_hat B_hat L
  let F_star := closedLoopOp A_star B_star L
  let Δ := F_hat - F_star
  let η_cl := η_A + ‖L‖ * η_B
  have hη_cl_nn : 0 ≤ η_cl :=
    add_nonneg ((norm_nonneg _).trans hA) (mul_nonneg (norm_nonneg L) ((norm_nonneg _).trans hB))
  have hΔ_norm : ‖Δ‖ ≤ η_cl := l2_opNorm_closedLoopOp_sub_le A_hat A_star B_hat B_star L hA hB
  have hF_hat_herm : (F_hatᵀ * P * F_hat - P).IsHermitian :=
    (quadForm_isHermitian F_hat P hP).sub hP
  have hF_star_herm : (F_starᵀ * P * F_star - P).IsHermitian :=
    (quadForm_isHermitian F_star P hP).sub hP
  rw [Matrix.le_iff_forall_inner_toEuclideanLin_le hF_hat_herm (neg_smul_one_isHermitian α)]
    at hLyap
  rw [Matrix.le_iff_forall_inner_toEuclideanLin_le hF_star_herm
    (neg_smul_one_isHermitian (α / 2))]
  intro z
  rw [inner_neg_smul_one_toEuclideanLin]
  have hLyap_z := hLyap z
  rw [inner_neg_smul_one_toEuclideanLin] at hLyap_z
  have hF_sub : F_star.toEuclideanLin z = F_hat.toEuclideanLin z - Δ.toEuclideanLin z := by
    have : F_star = F_hat - Δ := by simp [Δ]
    rw [this, map_sub, LinearMap.sub_apply]
  let w : EuclideanSpace ℝ ιZ := F_hat.toEuclideanLin z
  let d : EuclideanSpace ℝ ιZ := Δ.toEuclideanLin z
  have hquad_exp :
      ⟪z, (F_starᵀ * P * F_star).toEuclideanLin z⟫_ℝ -
        ⟪z, (F_hatᵀ * P * F_hat).toEuclideanLin z⟫_ℝ =
      -2 * ⟪P.toEuclideanLin w, d⟫_ℝ + ⟪d, P.toEuclideanLin d⟫_ℝ := by
    rw [inner_quadForm_toEuclideanLin F_star P z, inner_quadForm_toEuclideanLin F_hat P z,
      hF_sub]
    change ⟪w - d, P.toEuclideanLin (w - d)⟫_ℝ - ⟪w, P.toEuclideanLin w⟫_ℝ = _
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      Matrix.inner_toEuclideanLin_comm hP w d, real_inner_comm d (P.toEuclideanLin w)]
    ring
  have hw_le : ‖w‖ ≤ ‖F_hat‖ * ‖z‖ := Matrix.norm_toEuclideanLin_le F_hat z
  have hd_le : ‖d‖ ≤ η_cl * ‖z‖ :=
    (Matrix.norm_toEuclideanLin_le Δ z).trans (mul_le_mul_of_nonneg_right hΔ_norm (norm_nonneg z))
  have hPw_le : ‖P.toEuclideanLin w‖ ≤ ‖P‖ * ‖F_hat‖ * ‖z‖ :=
    (Matrix.norm_toEuclideanLin_le P w).trans
      ((mul_le_mul_of_nonneg_left hw_le (norm_nonneg P)).trans_eq (by ring))
  have hPd_le : ‖P.toEuclideanLin d‖ ≤ ‖P‖ * η_cl * ‖z‖ :=
    (Matrix.norm_toEuclideanLin_le P d).trans
      ((mul_le_mul_of_nonneg_left hd_le (norm_nonneg P)).trans_eq (by ring))
  have hcross_le : -⟪P.toEuclideanLin w, d⟫_ℝ ≤ ‖P‖ * ‖F_hat‖ * η_cl * ‖z‖ ^ 2 := by
    calc
      -⟪P.toEuclideanLin w, d⟫_ℝ
          ≤ |⟪P.toEuclideanLin w, d⟫_ℝ| := neg_le_abs _
      _ ≤ ‖P.toEuclideanLin w‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖P‖ * ‖F_hat‖ * ‖z‖) * (η_cl * ‖z‖) :=
          mul_le_mul hPw_le hd_le (norm_nonneg d) (by positivity)
      _ = ‖P‖ * ‖F_hat‖ * η_cl * ‖z‖ ^ 2 := by ring
  have hquad_d_le : ⟪d, P.toEuclideanLin d⟫_ℝ ≤ ‖P‖ * η_cl ^ 2 * ‖z‖ ^ 2 := by
    calc
      ⟪d, P.toEuclideanLin d⟫_ℝ
          ≤ ‖d‖ * ‖P.toEuclideanLin d‖ := real_inner_le_norm _ _
      _ ≤ (η_cl * ‖z‖) * (‖P‖ * η_cl * ‖z‖) :=
          mul_le_mul hd_le hPd_le (norm_nonneg _) (by positivity)
      _ = ‖P‖ * η_cl ^ 2 * ‖z‖ ^ 2 := by ring
  have hdiff_le :
      ⟪z, (F_starᵀ * P * F_star).toEuclideanLin z⟫_ℝ -
        ⟪z, (F_hatᵀ * P * F_hat).toEuclideanLin z⟫_ℝ ≤ (α / 2) * ‖z‖ ^ 2 := by
    rw [hquad_exp]
    calc
      -2 * ⟪P.toEuclideanLin w, d⟫_ℝ + ⟪d, P.toEuclideanLin d⟫_ℝ
          = 2 * (-⟪P.toEuclideanLin w, d⟫_ℝ) + ⟪d, P.toEuclideanLin d⟫_ℝ := by ring
      _ ≤ 2 * (‖P‖ * ‖F_hat‖ * η_cl * ‖z‖ ^ 2) + ‖P‖ * η_cl ^ 2 * ‖z‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hcross_le (by norm_num)) hquad_d_le
      _ = (2 * ‖P‖ * ‖F_hat‖ * η_cl + ‖P‖ * η_cl ^ 2) * ‖z‖ ^ 2 := by ring
      _ ≤ (α / 2) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmargin (sq_nonneg ‖z‖)
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hLyap_z ⊢
  linarith

/-- Section 6 Corollary 1: under $P \succ 0$ and $\alpha > 0$, if the
estimated closed-loop matrix $\widehat F_L = \widehat A + \widehat B L$ satisfies the Lyapunov
margin $\widehat F_L^\top P \widehat F_L - P \preceq -\alpha I$ and the perturbation bound
$2 \|P\|_2 \|\widehat F_L\|_2 \eta_{\mathrm{cl}} + \|P\|_2 \eta_{\mathrm{cl}}^2 \le \alpha/2$
with $\eta_{\mathrm{cl}} = \eta_A + \|L\|_2 \eta_B$, then the true closed-loop matrix satisfies
$F_{\star,L}^\top P F_{\star,L} - P \preceq -(\alpha/2) I$ with $\alpha / 2 > 0$. -/
theorem cor_feedback [Fintype ιZ] [DecidableEq ιZ] [Fintype ιU] [DecidableEq ιU]
    (P : Matrix ιZ ιZ ℝ) (hP : P.PosDef) {α : ℝ} (hα : 0 < α)
    (A_hat A_star : Matrix ιZ ιZ ℝ) (B_hat B_star : Matrix ιZ ιU ℝ)
    (L : Matrix ιU ιZ ℝ) {η_A η_B : ℝ}
    (hA : ‖A_hat - A_star‖ ≤ η_A) (hB : ‖B_hat - B_star‖ ≤ η_B)
    (hLyap : (closedLoopOp A_hat B_hat L)ᵀ * P * (closedLoopOp A_hat B_hat L) - P ≤
      -(α • (1 : Matrix ιZ ιZ ℝ)))
    (hmargin : 2 * ‖P‖ * ‖closedLoopOp A_hat B_hat L‖ * (η_A + ‖L‖ * η_B) +
      ‖P‖ * (η_A + ‖L‖ * η_B) ^ 2 ≤ α / 2) :
    (closedLoopOp A_star B_star L)ᵀ * P * (closedLoopOp A_star B_star L) - P ≤
      -((α / 2) • (1 : Matrix ιZ ιZ ℝ)) ∧ 0 < α / 2 :=
  ⟨cor_feedback_of_isHermitian P hP.isHermitian A_hat A_star B_hat B_star L hA hB hLyap hmargin,
    half_pos hα⟩

end FeedbackMargin

section EndToEndIntegration

variable {ιZ ιU ιN : Type*}

/-- Deterministic end-to-end integration from Theorem 1 (`bHat_sub_eq`) and the residualized
design norm bound (`l2_opNorm_residual_pinv`, `l2_opNorm_residual_bias_le`) to Corollary 1
(`cor_feedback`): given data $Y = A_\star Z + B_\star U + R + E$ with $C_{\mathrm{int}} > 0$
and $\|R M_Z\|_2 \le \sqrt{N}\varepsilon_\psi$, the empirical closed-loop Lyapunov margin for
$(\widehat A, \widehat B)$ implies closed-loop Lyapunov stability of $(A_\star, B_\star)$. -/
theorem edmdc_feedback_robustness_deterministic
    [Fintype ιZ] [DecidableEq ιZ] [Fintype ιU] [DecidableEq ιU] [Fintype ιN] [DecidableEq ιN]
    (Z : Matrix ιZ ιN ℝ) (U : Matrix ιU ιN ℝ) (Y : Matrix ιZ ιN ℝ)
    (A_star : Matrix ιZ ιZ ℝ) (B_star : Matrix ιZ ιU ℝ) (R E : Matrix ιZ ιN ℝ)
    (hmodel : Y = A_star * Z + B_star * U + R + E) (hcint : 0 < cint Z U)
    {eps_psi : ℝ} (hR : ‖R * stateProjCompl Z‖ ≤ Real.sqrt (Fintype.card ιN) * eps_psi)
    (P : Matrix ιZ ιZ ℝ) (hP : P.PosDef) {α : ℝ} (hα : 0 < α)
    (A_hat : Matrix ιZ ιZ ℝ) (L : Matrix ιU ιZ ℝ) {η_A : ℝ}
    (hA : ‖A_hat - A_star‖ ≤ η_A)
    (hLyap : (closedLoopOp A_hat (bHat Z U Y) L)ᵀ * P * (closedLoopOp A_hat (bHat Z U Y) L) - P ≤
      -(α • (1 : Matrix ιZ ιZ ℝ)))
    (hmargin :
      let η_B := eps_psi / Real.sqrt (cint Z U) +
        ‖E‖ / Real.sqrt ((Fintype.card ιN : ℝ) * cint Z U)
      2 * ‖P‖ * ‖closedLoopOp A_hat (bHat Z U Y) L‖ * (η_A + ‖L‖ * η_B) +
        ‖P‖ * (η_A + ‖L‖ * η_B) ^ 2 ≤ α / 2) :
    (closedLoopOp A_star B_star L)ᵀ * P * (closedLoopOp A_star B_star L) - P ≤
      -((α / 2) • (1 : Matrix ιZ ιZ ℝ)) ∧ 0 < α / 2 := by
  let W : Matrix ιN ιU ℝ :=
    stateProjCompl Z * (residualInput Z U)ᵀ * (residualInput Z U * (residualInput Z U)ᵀ)⁻¹
  have hW_norm : ‖W‖ = (Real.sqrt ((Fintype.card ιN : ℝ) * cint Z U))⁻¹ :=
    l2_opNorm_residual_pinv Z U hcint
  have hbias_le : ‖R * W‖ ≤ eps_psi / Real.sqrt (cint Z U) := by
    simpa only [W, Matrix.mul_assoc] using l2_opNorm_residual_bias_le Z U R hcint hR
  have hnoise_le : ‖E * W‖ ≤ ‖E‖ / Real.sqrt ((Fintype.card ιN : ℝ) * cint Z U) := by
    calc
      ‖E * W‖ ≤ ‖E‖ * ‖W‖ := Matrix.l2_opNorm_mul E W
      _ = ‖E‖ / Real.sqrt ((Fintype.card ιN : ℝ) * cint Z U) := by
          rw [hW_norm, div_eq_mul_inv]
  have hB_le :
      ‖bHat Z U Y - B_star‖ ≤
        eps_psi / Real.sqrt (cint Z U) +
          ‖E‖ / Real.sqrt ((Fintype.card ιN : ℝ) * cint Z U) := by
    rw [bHat_sub_eq Z U Y A_star B_star R E hmodel hcint]
    have hsplit : (R + E) * stateProjCompl Z * (residualInput Z U)ᵀ *
        (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ = R * W + E * W := by
      simp only [W, Matrix.add_mul, Matrix.mul_assoc]
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hbias_le hnoise_le)
  exact cor_feedback P hP hα A_hat A_star (bHat Z U Y) B_star L hA hB_le hLyap hmargin

/-- End-to-end probabilistic fixed-design integration combining `fixedDesign_subgaussian_bound`
(`Deterministic.lean`) and `cor_feedback`: if the fixed-design sub-Gaussian confidence parameter
$\delta$ and the failure probability $\delta_A$ of the $\widehat A$-event satisfy
$\delta + \delta_A < 1$ (so the joint good event has strictly positive probability), then the
true closed-loop operator $(A_\star, B_\star)$ inherits the Lyapunov margin
$F_{\star,L}^\top P F_{\star,L} - P \preceq -(\alpha / 2) I$. -/
theorem edmdc_feedback_robustness_fixedDesign {Ω : Type*} {N : ℕ} [NeZero N]
    [Fintype ιZ] [DecidableEq ιZ] [Fintype ιU] [DecidableEq ιU] [Nonempty ιZ] [Nonempty ιU]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (P_meas : Measure Ω)
    [IsProbabilityMeasure P_meas]
    (Z : Matrix ιZ (Fin N) ℝ) (U : Matrix ιU (Fin N) ℝ) (R : Matrix ιZ (Fin N) ℝ)
    (A_star : Matrix ιZ ιZ ℝ) (B_star : Matrix ιZ ιU ℝ)
    (E : Ω → Matrix ιZ (Fin N) ℝ)
    (hcint : 0 < cint Z U) {eps_psi σ δ : ℝ}
    (hR : ‖R * stateProjCompl Z‖ ≤ Real.sqrt N * eps_psi)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hσ : 0 ≤ σ)
    (hE_meas : ∀ (k : Fin N) (i : ιZ), Measurable[ℱ (k + 1)] (fun ω ↦ E ω i k))
    (hE_subg : ∀ (k : Fin N) (v : EuclideanSpace ℝ ιZ), ‖v‖ = 1 →
      ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * ∑ i : ιZ, v.ofLp i * E ω i k)) P_meas ∧
        P_meas[fun ω ↦ Real.exp (r * ∑ i : ιZ, v.ofLp i * E ω i k) | ℱ k] ≤ᵐ[P_meas]
          fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2))
    (P : Matrix ιZ ιZ ℝ) (hP : P.PosDef) {α : ℝ} (hα : 0 < α)
    (A_hat : Ω → Matrix ιZ ιZ ℝ) (L : Matrix ιU ιZ ℝ) {η_A δ_A : ℝ}
    (hsum_lt : δ + δ_A < 1)
    (hA_event :
      let Y := fun ω ↦ A_star * Z + B_star * U + R + E ω
      let m : ℕ := Fintype.card ιU
      let d : ℕ := Fintype.card ιZ
      let η_B : ℝ := (2 * Real.sqrt 6) * σ *
          Real.sqrt ((m + d + Real.log (1 / δ)) / (N * cint Z U)) +
        eps_psi / Real.sqrt (cint Z U)
      let η_cl : ℝ := η_A + ‖L‖ * η_B
      1 - δ_A ≤ P_meas.real {ω | ‖A_hat ω - A_star‖ ≤ η_A ∧
        (closedLoopOp (A_hat ω) (bHat Z U (Y ω)) L)ᵀ * P *
            (closedLoopOp (A_hat ω) (bHat Z U (Y ω)) L) - P ≤
          -(α • (1 : Matrix ιZ ιZ ℝ)) ∧
        2 * ‖P‖ * ‖closedLoopOp (A_hat ω) (bHat Z U (Y ω)) L‖ * η_cl +
          ‖P‖ * η_cl ^ 2 ≤ α / 2}) :
    (closedLoopOp A_star B_star L)ᵀ * P * (closedLoopOp A_star B_star L) - P ≤
      -((α / 2) • (1 : Matrix ιZ ιZ ℝ)) ∧ 0 < α / 2 := by
  classical
  let Y := fun ω ↦ A_star * Z + B_star * U + R + E ω
  let m : ℕ := Fintype.card ιU
  let d : ℕ := Fintype.card ιZ
  let η_B : ℝ := (2 * Real.sqrt 6) * σ *
      Real.sqrt ((m + d + Real.log (1 / δ)) / (N * cint Z U)) +
    eps_psi / Real.sqrt (cint Z U)
  let E_B : Set Ω := {ω | ‖bHat Z U (Y ω) - B_star‖ ≤ η_B}
  let E_A : Set Ω := {ω | ‖A_hat ω - A_star‖ ≤ η_A ∧
    (closedLoopOp (A_hat ω) (bHat Z U (Y ω)) L)ᵀ * P *
        (closedLoopOp (A_hat ω) (bHat Z U (Y ω)) L) - P ≤
      -(α • (1 : Matrix ιZ ιZ ℝ)) ∧
    2 * ‖P‖ * ‖closedLoopOp (A_hat ω) (bHat Z U (Y ω)) L‖ * (η_A + ‖L‖ * η_B) +
      ‖P‖ * (η_A + ‖L‖ * η_B) ^ 2 ≤ α / 2}
  have hEB : 1 - δ ≤ P_meas.real E_B :=
    fixedDesign_subgaussian_bound ℱ P_meas Z U R A_star B_star E hcint hR hδ0 hδ1 hσ
      hE_meas hE_subg
  have hEA : 1 - δ_A ≤ P_meas.real E_A := hA_event
  have hEB_meas : MeasurableSet E_B := by
    let W : Matrix (Fin N) ιU ℝ :=
      stateProjCompl Z * (residualInput Z U)ᵀ * (residualInput Z U * (residualInput Z U)ᵀ)⁻¹
    let L_lin : (ιZ → ιU → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ ιU →L[ℝ] EuclideanSpace ℝ ιZ) :=
      { toFun := fun f ↦ ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ιZ) (n := ιU)).trans
          LinearMap.toContinuousLinearMap) (Matrix.of f)
        map_add' := fun f g ↦ by
          change ((Matrix.toEuclideanLin).trans LinearMap.toContinuousLinearMap)
            (Matrix.of (f + g)) = _
          rw [show Matrix.of (f + g) = Matrix.of f + Matrix.of g from rfl, map_add]
        map_smul' := fun r f ↦ by
          change ((Matrix.toEuclideanLin).trans LinearMap.toContinuousLinearMap)
            (Matrix.of (r • f)) = _
          rw [show Matrix.of (r • f) = r • Matrix.of f from rfl, map_smul, RingHom.id_apply] }
    have hL_cont : Continuous fun f : ιZ → ιU → ℝ ↦ ‖L_lin f‖ :=
      continuous_norm.comp L_lin.continuous_of_finiteDimensional
    have hE_mΩ : ∀ (k : Fin N) (i : ιZ), Measurable (fun ω ↦ E ω i k) :=
      fun k i ↦ (hE_meas k i).mono (ℱ.le (k + 1)) le_rfl
    have hRW_meas : Measurable (fun (ω : Ω) (i : ιZ) (j : ιU) ↦ ((R + E ω) * W) i j) := by
      rw [measurable_pi_iff]
      intro i
      rw [measurable_pi_iff]
      intro j
      simp only [Matrix.mul_apply, Matrix.add_apply]
      exact Finset.measurable_sum _ fun k _ ↦
        (measurable_const.add (hE_mΩ k i)).mul_const (W k j)
    have hnorm_eq : (fun ω ↦ ‖bHat Z U (Y ω) - B_star‖) =
        fun ω ↦ ‖L_lin (fun i j ↦ ((R + E ω) * W) i j)‖ := by
      ext ω
      have hsub := bHat_sub_eq Z U (Y ω) A_star B_star R (E ω) rfl hcint
      have hfac : (R + E ω) * stateProjCompl Z * (residualInput Z U)ᵀ *
          (residualInput Z U * (residualInput Z U)ᵀ)⁻¹ = (R + E ω) * W := by
        simp only [W, Matrix.mul_assoc]
      rw [hsub, hfac, Matrix.l2_opNorm_def]
      rfl
    have hmeas_norm : Measurable (fun ω ↦ ‖bHat Z U (Y ω) - B_star‖) := by
      rw [hnorm_eq]
      exact hL_cont.measurable.comp hRW_meas
    exact measurableSet_le hmeas_norm measurable_const
  have hnot_disj : ¬ Disjoint E_A E_B := by
    intro hdisj
    have hsub : E_A ⊆ E_Bᶜ := fun _ hωA hωB ↦ hdisj.le_bot ⟨hωA, hωB⟩
    have hle1 : P_meas.real E_A ≤ P_meas.real E_Bᶜ :=
      measureReal_mono hsub (measure_ne_top P_meas _)
    have hcompl : P_meas.real E_Bᶜ ≤ δ := by
      rw [measureReal_compl hEB_meas, probReal_univ]
      linarith
    linarith
  obtain ⟨ω, hωA, hωB⟩ := Set.not_disjoint_iff.mp hnot_disj
  exact cor_feedback P hP hα (A_hat ω) A_star (bHat Z U (Y ω)) B_star L
    hωA.1 hωB hωA.2.1 hωA.2.2

/-- End-to-end probabilistic closed-loop integration combining Theorem 2 (`thm_martingale_sqrt_two`
via `measureReal_l2_opNorm_noise_mul_ridgeInvSqrt_gt_le` and `norm_ridgeEstimatorB_sub_le`) and
Corollary 1 (`cor_feedback`): if the martingale failure level $\delta > 0$ and the failure
probability $\delta_A$ of the empirical $\widehat A$-and-margin event satisfy $\delta + \delta_A
< 1$, then the true closed-loop operator $(A_\star, B_\star)$ inherits the Lyapunov margin
$F_{\star,L}^\top P F_{\star,L} - P \preceq -(\alpha / 2) I$. -/
theorem edmdc_feedback_robustness_martingale {Ω : Type*} (N : ℕ)
    [Fintype ιZ] [DecidableEq ιZ] [Fintype ιU] [DecidableEq ιU] [Nonempty ιU]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (P_meas : Measure Ω)
    [IsProbabilityMeasure P_meas]
    (Z_seq : ℕ → Ω → (ιZ → ℝ)) (U_seq : ℕ → Ω → (ιU → ℝ)) (E_seq : ℕ → Ω → (ιZ → ℝ))
    (Y R : Ω → Matrix ιZ (Fin N) ℝ) (A_star : Matrix ιZ ιZ ℝ) (B_star : Matrix ιZ ιU ℝ)
    {σ lam δ : ℝ} (hσ : 0 ≤ σ) (hlam : 0 < lam) (hδ : 0 < δ)
    (hadapt : IsAdaptedTransitionNoise ℱ P_meas Z_seq U_seq E_seq σ)
    (hmodel : ∀ ω, Y ω = A_star * sampleMatrix Z_seq N ω +
      B_star * sampleMatrix U_seq N ω + R ω + sampleMatrix E_seq N ω)
    (P : Matrix ιZ ιZ ℝ) (hP : P.PosDef) {α : ℝ} (hα : 0 < α)
    (A_hat : Ω → Matrix ιZ ιZ ℝ) (L : Matrix ιU ιZ ℝ) {η_A δ_A : ℝ}
    (hsum_lt : δ + δ_A < 1)
    (hA_event :
      let η_B : Ω → ℝ := fun ω ↦
        (Real.sqrt 2 * σ * Real.sqrt ((Fintype.card ιZ : ℝ) *
            Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq N ω)
                (sampleMatrix U_seq N ω) lam).det /
              (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ))) +
          ‖R ω * (jointFeatureMatrix (sampleMatrix Z_seq N ω)
              (sampleMatrix U_seq N ω))ᵀ *
            ridgeInvSqrt (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) lam‖ +
          Real.sqrt lam * ‖Matrix.fromCols A_star B_star‖) /
        Real.sqrt (Matrix.lambdaMin (regSchurComplement (sampleMatrix Z_seq N ω)
          (sampleMatrix U_seq N ω) lam))
      let η_cl : Ω → ℝ := fun ω ↦ η_A + ‖L‖ * η_B ω
      1 - δ_A ≤ P_meas.real {ω | ‖A_hat ω - A_star‖ ≤ η_A ∧
        (closedLoopOp (A_hat ω) (ridgeEstimatorB (sampleMatrix Z_seq N ω)
            (sampleMatrix U_seq N ω) (Y ω) lam) L)ᵀ * P *
          (closedLoopOp (A_hat ω) (ridgeEstimatorB (sampleMatrix Z_seq N ω)
            (sampleMatrix U_seq N ω) (Y ω) lam) L) - P ≤ -(α • (1 : Matrix ιZ ιZ ℝ)) ∧
        2 * ‖P‖ * ‖closedLoopOp (A_hat ω) (ridgeEstimatorB (sampleMatrix Z_seq N ω)
            (sampleMatrix U_seq N ω) (Y ω) lam) L‖ * η_cl ω +
          ‖P‖ * (η_cl ω) ^ 2 ≤ α / 2}) :
    (closedLoopOp A_star B_star L)ᵀ * P * (closedLoopOp A_star B_star L) - P ≤
      -((α / 2) • (1 : Matrix ιZ ιZ ℝ)) ∧ 0 < α / 2 := by
  let Bad_E : Set Ω := {ω |
    Real.sqrt 2 * σ * Real.sqrt ((Fintype.card ιZ : ℝ) *
      Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq N ω)
          (sampleMatrix U_seq N ω) lam).det /
        (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ))) <
      ‖sampleMatrix E_seq N ω *
        (jointFeatureMatrix (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω))ᵀ *
        ridgeInvSqrt (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) lam‖}
  have hBad : P_meas.real Bad_E ≤ δ :=
    measureReal_l2_opNorm_noise_mul_ridgeInvSqrt_gt_le Z_seq U_seq E_seq N hlam hσ hδ hadapt
  let η_B : Ω → ℝ := fun ω ↦
    (Real.sqrt 2 * σ * Real.sqrt ((Fintype.card ιZ : ℝ) *
        Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq N ω)
            (sampleMatrix U_seq N ω) lam).det /
          (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ))) +
      ‖R ω * (jointFeatureMatrix (sampleMatrix Z_seq N ω)
          (sampleMatrix U_seq N ω))ᵀ *
        ridgeInvSqrt (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) lam‖ +
      Real.sqrt lam * ‖Matrix.fromCols A_star B_star‖) /
    Real.sqrt (Matrix.lambdaMin (regSchurComplement (sampleMatrix Z_seq N ω)
      (sampleMatrix U_seq N ω) lam))
  let E_A : Set Ω := {ω | ‖A_hat ω - A_star‖ ≤ η_A ∧
    (closedLoopOp (A_hat ω) (ridgeEstimatorB (sampleMatrix Z_seq N ω)
        (sampleMatrix U_seq N ω) (Y ω) lam) L)ᵀ * P *
      (closedLoopOp (A_hat ω) (ridgeEstimatorB (sampleMatrix Z_seq N ω)
        (sampleMatrix U_seq N ω) (Y ω) lam) L) - P ≤ -(α • (1 : Matrix ιZ ιZ ℝ)) ∧
    2 * ‖P‖ * ‖closedLoopOp (A_hat ω) (ridgeEstimatorB (sampleMatrix Z_seq N ω)
        (sampleMatrix U_seq N ω) (Y ω) lam) L‖ * (η_A + ‖L‖ * η_B ω) +
      ‖P‖ * (η_A + ‖L‖ * η_B ω) ^ 2 ≤ α / 2}
  have hnot_sub : ¬ (E_A ⊆ Bad_E) := by
    intro hsub
    have hle : P_meas.real E_A ≤ P_meas.real Bad_E :=
      measureReal_mono hsub (measure_ne_top P_meas _)
    linarith [hA_event]
  obtain ⟨ω, hωA, hω_good⟩ := Set.not_subset.mp hnot_sub
  have hnoise_le :
      ‖sampleMatrix E_seq N ω *
        (jointFeatureMatrix (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω))ᵀ *
        ridgeInvSqrt (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) lam‖ ≤
      Real.sqrt 2 * σ * Real.sqrt ((Fintype.card ιZ : ℝ) *
        Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq N ω)
            (sampleMatrix U_seq N ω) lam).det /
          (lam ^ ((Fintype.card ιZ + Fintype.card ιU : ℝ) / 2) * δ))) :=
    not_lt.mp hω_good
  have hB_le : ‖ridgeEstimatorB (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) (Y ω) lam -
      B_star‖ ≤ η_B ω := by
    have hdet := norm_ridgeEstimatorB_sub_le (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω)
      (Y ω) (R ω) (sampleMatrix E_seq N ω) A_star B_star hlam (hmodel ω)
    exact hdet.trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  exact cor_feedback P hP hα (A_hat ω) A_star
    (ridgeEstimatorB (sampleMatrix Z_seq N ω) (sampleMatrix U_seq N ω) (Y ω) lam) B_star L
    hωA.1 hB_le hωA.2.1 hωA.2.2

end EndToEndIntegration

section NonVacuityWitnesses

private lemma l2_opNorm_one_fin_one :
    ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  rw [Matrix.l2_opNorm_def]
  have hid : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin 1)).trans
      LinearMap.toContinuousLinearMap) 1 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext x i
    simp [Matrix.toLpLin_one]
  rw [hid, ContinuousLinearMap.norm_id]

private lemma l2_opNorm_smul_one_fin_one (c : ℝ) :
    ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, l2_opNorm_one_fin_one, mul_one]

private lemma smul_one_le_smul_one_fin_one {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ b • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)

private lemma witness_Z_ex_mul_transpose :
    let Z_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    Z_ex * Z_exᵀ = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma witness_U_ex_mul_transpose :
    let U_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    U_ex * U_exᵀ = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma witness_Z_ex_mul_U_ex_transpose :
    let Z_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let U_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    Z_ex * U_exᵀ = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma witness_U_ex_mul_Z_ex_transpose :
    let Z_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let U_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    U_ex * Z_exᵀ = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma witness_residualInput_eq :
    let Z_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let U_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    residualInput Z_ex U_ex = U_ex := by
  intro Z_ex U_ex
  have hUZ : U_ex * Z_exᵀ = 0 := witness_U_ex_mul_Z_ex_transpose
  rw [residualInput_def, stateProjCompl_def, stateProj_def, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc U_ex, ← Matrix.mul_assoc U_ex, hUZ, Matrix.zero_mul,
    Matrix.zero_mul, sub_zero]

private lemma witness_cint_eq :
    let Z_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let U_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    cint Z_ex U_ex = 1 / 2 := by
  intro Z_ex U_ex
  have hUperp : residualInput Z_ex U_ex * (residualInput Z_ex U_ex)ᵀ = 1 := by
    rw [witness_residualInput_eq]
    exact witness_U_ex_mul_transpose
  rw [cint_def, hUperp, Fintype.card_fin,
    lambdaMin_smul_nonneg (Matrix.isSymm_one) (by positivity),
    lambdaMin_eq_minEigenvalue (Matrix.isHermitian_one),
    Matrix.IsHermitian.minEigenvalue_one, mul_one, one_div]
  norm_num

/-- Non-vacuity witness on `Fin 1` states/controls and `Fin 2` samples satisfying `prop_schur`,
`thm_deterministic`, `edmdc_feedback_robustness_deterministic`, and `cor_feedback` jointly with
strictly positive certificates $C_{\mathrm{reg}} = C_{\mathrm{int}} = 1/2$, nonzero residual
noise $E \ne 0$, and nontrivial contraction $P = I_1$, $\alpha = 1/2$. -/
theorem nonvacuity_witness_edmdc_feedback :
    let Z_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let U_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let A_star_ex : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let B_star_ex : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let R_ex : Matrix (Fin 1) (Fin 2) ℝ := 0
    let E_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1 / 20]]
    let Y_ex : Matrix (Fin 1) (Fin 2) ℝ := A_star_ex * Z_ex + B_star_ex * U_ex + R_ex + E_ex
    let A_hat_ex : Matrix (Fin 1) (Fin 1) ℝ := (11 / 20 : ℝ) • 1
    let L_ex : Matrix (Fin 1) (Fin 1) ℝ := (-1 / 2 : ℝ) • 1
    let P_ex : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α_ex : ℝ := 1 / 2
    0 < creg Z_ex U_ex ∧ cint Z_ex U_ex = 1 / 2 ∧
      ((jointFeatureMatrix Z_ex U_ex * (jointFeatureMatrix Z_ex U_ex)ᵀ)⁻¹).toBlocks₂₂ =
        (residualInput Z_ex U_ex * (residualInput Z_ex U_ex)ᵀ)⁻¹ ∧
      IsControlSampleIdentifiable Z_ex U_ex (Fin 1) ∧
      bHat Z_ex U_ex Y_ex = (11 / 20 : ℝ) • 1 ∧
      (closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex)ᵀ * P_ex *
          (closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex) - P_ex ≤
        -(α_ex • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (closedLoopOp A_star_ex B_star_ex L_ex)ᵀ * P_ex *
          (closedLoopOp A_star_ex B_star_ex L_ex) - P_ex ≤
        -((α_ex / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro Z_ex U_ex A_star_ex B_star_ex R_ex E_ex Y_ex A_hat_ex L_ex P_ex α_ex
  have hZZ : Z_ex * Z_exᵀ = 1 := witness_Z_ex_mul_transpose
  have hUU : U_ex * U_exᵀ = 1 := witness_U_ex_mul_transpose
  have hZU : Z_ex * U_exᵀ = 0 := witness_Z_ex_mul_U_ex_transpose
  have hUZ : U_ex * Z_exᵀ = 0 := witness_U_ex_mul_Z_ex_transpose
  have hcint_eq : cint Z_ex U_ex = 1 / 2 := witness_cint_eq
  have hcint_pos : 0 < cint Z_ex U_ex := by rw [hcint_eq]; norm_num
  have hG_eq : empInfoMatrix Z_ex U_ex =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    rw [empInfoMatrix_eq_fromBlocks, hZZ, hUU, hZU, hUZ, Fintype.card_fin, Nat.cast_ofNat,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  have hG_pd : (empInfoMatrix Z_ex U_ex).PosDef := by
    rw [hG_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hcreg_pos : 0 < creg Z_ex U_ex := (creg_pos_iff_posDef Z_ex U_ex).mpr hG_pd
  have hident : IsControlSampleIdentifiable Z_ex U_ex (Fin 1) :=
    (isControlSampleIdentifiable_iff_cint_pos Z_ex U_ex).mpr hcint_pos
  have hUperp : residualInput Z_ex U_ex * (residualInput Z_ex U_ex)ᵀ = 1 := by
    rw [witness_residualInput_eq]
    exact hUU
  have hMZ_Ut : stateProjCompl Z_ex * (residualInput Z_ex U_ex)ᵀ = U_exᵀ := by
    rw [witness_residualInput_eq, stateProjCompl_def, stateProj_def, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc (Z_exᵀ * (Z_ex * Z_exᵀ).pinv)]
    have hZU' : Z_ex * (Matrix.of ![![(0 : ℝ), 1]])ᵀ = 0 := hZU
    rw [hZU', Matrix.mul_zero, sub_zero]
  have hEU : E_ex * U_exᵀ = (1 / 20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [E_ex, U_ex, Matrix.mul_apply, Fin.sum_univ_two]
  have hbHat_eq : bHat Z_ex U_ex Y_ex = (11 / 20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hsub := bHat_sub_eq Z_ex U_ex Y_ex A_star_ex B_star_ex R_ex E_ex rfl hcint_pos
    rw [Matrix.mul_assoc _ (stateProjCompl Z_ex), hMZ_Ut, hUperp, inv_one, Matrix.mul_one,
      show R_ex + E_ex = E_ex from zero_add E_ex, hEU, sub_eq_iff_eq_add] at hsub
    rw [hsub]
    dsimp only [B_star_ex]
    rw [← add_smul]
    norm_num
  have hR_norm : ‖R_ex * stateProjCompl Z_ex‖ ≤ Real.sqrt (Fintype.card (Fin 2)) * 0 := by
    simp [R_ex]
  have hE_norm : ‖E_ex‖ ≤ 1 / 20 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hx1 : |x.ofLp 1| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    have hcoord : (E_ex.toEuclideanLin x).ofLp 0 = (1 / 20 : ℝ) * x.ofLp 1 := by
      simp [E_ex, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    have hnorm_lin : ‖E_ex.toEuclideanLin x‖ = |(1 / 20 : ℝ) * x.ofLp 1| := by
      rw [EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, hcoord]
      exact Real.sqrt_sq (abs_nonneg _)
    change ‖E_ex.toEuclideanLin x‖ ≤ (1 / 20 : ℝ) * ‖x‖
    rw [hnorm_lin, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    exact mul_le_mul_of_nonneg_left hx1 (by norm_num)
  have hA_norm : ‖A_hat_ex - A_star_ex‖ ≤ (1 / 20 : ℝ) := by
    have hdiff : A_hat_ex - A_star_ex = (1 / 20 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp only [A_hat_ex, A_star_ex]
      rw [← sub_smul]
      norm_num
    rw [hdiff, l2_opNorm_smul_one_fin_one]
    norm_num
  have hF_hat : closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex =
      (11 / 40 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [closedLoopOp_def, hbHat_eq]
    dsimp only [A_hat_ex, L_ex]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
    norm_num
  have hLyap : (closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex)ᵀ * P_ex *
        (closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex) - P_ex ≤
      -(α_ex • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hF_hat]
    dsimp only [P_ex, α_ex]
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have hsub : ((11 / 40 : ℝ) * (11 / 40)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 =
        (((11 / 40 : ℝ) * (11 / 40) - 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [sub_smul, one_smul]
    rw [hsub, ← neg_smul]
    exact smul_one_le_smul_one_fin_one (by norm_num)
  have hmargin :
      let η_B := 0 / Real.sqrt (cint Z_ex U_ex) +
        ‖E_ex‖ / Real.sqrt ((Fintype.card (Fin 2) : ℝ) * cint Z_ex U_ex)
      2 * ‖P_ex‖ * ‖closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex‖ * (1 / 20 + ‖L_ex‖ * η_B) +
        ‖P_ex‖ * (1 / 20 + ‖L_ex‖ * η_B) ^ 2 ≤ α_ex / 2 := by
    intro η_B
    have hη_B_le : η_B ≤ 1 / 20 := by
      dsimp only [η_B]
      rw [zero_div, zero_add, hcint_eq, Fintype.card_fin, Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one, div_one]
      exact hE_norm
    have hP_norm : ‖P_ex‖ = 1 := l2_opNorm_one_fin_one
    have hF_norm : ‖closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex‖ = 11 / 40 := by
      rw [hF_hat, l2_opNorm_smul_one_fin_one]
      norm_num
    have hL_norm : ‖L_ex‖ = 1 / 2 := by
      dsimp only [L_ex]
      rw [l2_opNorm_smul_one_fin_one]
      norm_num
    have hη_cl_le : (1 / 20 : ℝ) + ‖L_ex‖ * η_B ≤ 3 / 40 := by
      rw [hL_norm]
      linarith
    have hη_cl_nn : 0 ≤ (1 / 20 : ℝ) + ‖L_ex‖ * η_B := by
      have h1 : 0 ≤ η_B := by dsimp only [η_B]; positivity
      have h2 : 0 ≤ ‖L_ex‖ := norm_nonneg _
      positivity
    rw [hP_norm, hF_norm]
    have hsq : ((1 / 20 : ℝ) + ‖L_ex‖ * η_B) ^ 2 ≤ (3 / 40 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hη_cl_nn hη_cl_le 2
    nlinarith [hη_cl_le, hsq]
  have hschur := (prop_schur Z_ex U_ex).2.2.2 (by
    rw [jointFeatureMatrix_mul_transpose, hZZ, hUU, hZU, hUZ, Matrix.fromBlocks_one]
    exact Matrix.PosDef.one)
  have hrobust := edmdc_feedback_robustness_deterministic Z_ex U_ex Y_ex A_star_ex B_star_ex
    R_ex E_ex rfl hcint_pos hR_norm P_ex Matrix.PosDef.one (by norm_num : 0 < α_ex) A_hat_ex L_ex
    hA_norm hLyap hmargin
  exact ⟨hcreg_pos, hcint_eq, hschur, hident, hbHat_eq, hLyap, hrobust.1⟩

/-- Non-degenerate 2D state / 2D control / 4-sample witness (`Fin 2` × `Fin 4`) with nonzero
residual `R ≠ 0` and nonzero noise `E ≠ 0` jointly satisfying `prop_schur`,
`thm_deterministic`, `edmdc_feedback_robustness_deterministic`, and `cor_feedback` with
strictly positive certificates $C_{\mathrm{reg}} = C_{\mathrm{int}} = 1/4$ and contraction
$P = I_2$, $\alpha = 1/2$. -/
theorem nonvacuity_witness_edmdc_feedback_fin2 :
    let Z_ex : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
    let U_ex : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1]]
    let A_star_ex : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let B_star_ex : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let R_ex : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1 / 40, 0, 0, 0], ![0, 0, 0, 0]]
    let E_ex : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 0, 1 / 40, 0], ![0, 0, 0, 0]]
    let Y_ex : Matrix (Fin 2) (Fin 4) ℝ := A_star_ex * Z_ex + B_star_ex * U_ex + R_ex + E_ex
    let A_hat_ex : Matrix (Fin 2) (Fin 2) ℝ := (11 / 40 : ℝ) • 1
    let L_ex : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 2 : ℝ) • 1
    let P_ex : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α_ex : ℝ := 1 / 2
    0 < creg Z_ex U_ex ∧ cint Z_ex U_ex = 1 / 4 ∧
      ((jointFeatureMatrix Z_ex U_ex * (jointFeatureMatrix Z_ex U_ex)ᵀ)⁻¹).toBlocks₂₂ =
        (residualInput Z_ex U_ex * (residualInput Z_ex U_ex)ᵀ)⁻¹ ∧
      IsControlSampleIdentifiable Z_ex U_ex (Fin 2) ∧
      (closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex)ᵀ * P_ex *
          (closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex) - P_ex ≤
        -(α_ex • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (closedLoopOp A_star_ex B_star_ex L_ex)ᵀ * P_ex *
          (closedLoopOp A_star_ex B_star_ex L_ex) - P_ex ≤
        -((α_ex / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro Z_ex U_ex A_star_ex B_star_ex R_ex E_ex Y_ex A_hat_ex L_ex P_ex α_ex
  have hZZ : Z_ex * Z_exᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z_ex, Matrix.mul_apply, Fin.sum_univ_four]
  have hUU : U_ex * U_exᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U_ex, Matrix.mul_apply, Fin.sum_univ_four]
  have hZU : Z_ex * U_exᵀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z_ex, U_ex, Matrix.mul_apply, Fin.sum_univ_four]
  have hUZ : U_ex * Z_exᵀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z_ex, U_ex, Matrix.mul_apply, Fin.sum_univ_four]
  have hres_eq : residualInput Z_ex U_ex = U_ex := by
    rw [residualInput_def, stateProjCompl_def, stateProj_def, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc U_ex, ← Matrix.mul_assoc U_ex, hUZ, Matrix.zero_mul,
      Matrix.zero_mul, sub_zero]
  have hcint_eq : cint Z_ex U_ex = 1 / 4 := by
    have hUperp : residualInput Z_ex U_ex * (residualInput Z_ex U_ex)ᵀ = 1 := by
      rw [hres_eq, hUU]
    rw [cint_def, hUperp, Fintype.card_fin, Nat.cast_ofNat,
      lambdaMin_smul_nonneg Matrix.isSymm_one (by positivity),
      lambdaMin_eq_minEigenvalue Matrix.isHermitian_one,
      Matrix.IsHermitian.minEigenvalue_one, mul_one]
    norm_num
  have hcint_pos : 0 < cint Z_ex U_ex := by rw [hcint_eq]; norm_num
  have hG_pd : (empInfoMatrix Z_ex U_ex).PosDef := by
    have hG_eq : empInfoMatrix Z_ex U_ex =
        (4⁻¹ : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := by
      rw [empInfoMatrix_eq_fromBlocks, hZZ, hUU, hZU, hUZ, Fintype.card_fin, Nat.cast_ofNat,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    rw [hG_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hcreg_pos : 0 < creg Z_ex U_ex := (creg_pos_iff_posDef Z_ex U_ex).mpr hG_pd
  have hident : IsControlSampleIdentifiable Z_ex U_ex (Fin 2) :=
    (isControlSampleIdentifiable_iff_cint_pos Z_ex U_ex).mpr hcint_pos
  have hschur := (prop_schur Z_ex U_ex).2.2.2 (by
    rw [jointFeatureMatrix_mul_transpose, hZZ, hUU, hZU, hUZ, Matrix.fromBlocks_one]
    exact Matrix.PosDef.one)
  have hR_zero : R_ex * stateProjCompl Z_ex = 0 := by
    have hRZ : R_ex * Z_exᵀ = Matrix.of ![![1 / 40, 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R_ex, Z_ex, Matrix.mul_apply,
        Fin.sum_univ_four]
    have hRZZ : (Matrix.of ![![(1 / 40 : ℝ), 0], ![0, 0]]) * Z_ex = R_ex := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R_ex, Z_ex, Matrix.mul_apply,
        Fin.sum_univ_two]
    rw [stateProjCompl_def, stateProj_def, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc R_ex, ← Matrix.mul_assoc R_ex, hRZ, hZZ, Matrix.pinv_one,
      Matrix.mul_one, hRZZ, sub_self]
  have hR_norm : ‖R_ex * stateProjCompl Z_ex‖ ≤ Real.sqrt (Fintype.card (Fin 4)) * 0 := by
    rw [hR_zero, norm_zero, mul_zero]
  have hE_norm : ‖E_ex‖ ≤ 1 / 40 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hx2 : |x.ofLp 2| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
    have hcoord0 : (E_ex.toEuclideanLin x).ofLp 0 = (1 / 40 : ℝ) * x.ofLp 2 := by
      simp [E_ex, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four]
    have hcoord1 : (E_ex.toEuclideanLin x).ofLp 1 = 0 := by
      simp [E_ex, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four]
    have hnorm_lin : ‖E_ex.toEuclideanLin x‖ = |(1 / 40 : ℝ) * x.ofLp 2| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, hcoord0, hcoord1, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact Real.sqrt_sq (abs_nonneg _)
    change ‖E_ex.toEuclideanLin x‖ ≤ (1 / 40 : ℝ) * ‖x‖
    rw [hnorm_lin, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40)]
    exact mul_le_mul_of_nonneg_left hx2 (by norm_num)
  have hbHat_diff : ‖bHat Z_ex U_ex Y_ex - B_star_ex‖ ≤ 1 / 40 := by
    have hsub := bHat_sub_eq Z_ex U_ex Y_ex A_star_ex B_star_ex R_ex E_ex rfl hcint_pos
    have hMZ_Ut : stateProjCompl Z_ex * (residualInput Z_ex U_ex)ᵀ = U_exᵀ := by
      rw [hres_eq, stateProjCompl_def, stateProj_def, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc (Z_exᵀ * (Z_ex * Z_exᵀ).pinv), hZU, Matrix.mul_zero, sub_zero]
    have hUperp : residualInput Z_ex U_ex * (residualInput Z_ex U_ex)ᵀ = 1 := by
      rw [hres_eq, hUU]
    have hEU : E_ex * U_exᵀ = Matrix.of ![![1 / 40, 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E_ex, U_ex, Matrix.mul_apply,
        Fin.sum_univ_four]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, hR_zero, Matrix.zero_mul,
      Matrix.zero_mul, zero_add, Matrix.mul_assoc E_ex (stateProjCompl Z_ex), hMZ_Ut,
      hUperp, inv_one, Matrix.mul_one, hEU] at hsub
    rw [hsub, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hx0 : |x.ofLp 0| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hcoord0 :
        ((Matrix.of ![![(1 / 40 : ℝ), 0], ![0, 0]]).toEuclideanLin x).ofLp 0 =
          (1 / 40 : ℝ) * x.ofLp 0 := by
      simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    have hcoord1 :
        ((Matrix.of ![![(1 / 40 : ℝ), 0], ![0, 0]]).toEuclideanLin x).ofLp 1 = 0 := by
      simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    have hnorm_lin :
        ‖(Matrix.of ![![(1 / 40 : ℝ), 0], ![0, 0]]).toEuclideanLin x‖ =
          |(1 / 40 : ℝ) * x.ofLp 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, hcoord0, hcoord1, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact Real.sqrt_sq (abs_nonneg _)
    change ‖(Matrix.of ![![(1 / 40 : ℝ), 0], ![0, 0]]).toEuclideanLin x‖ ≤ (1 / 40 : ℝ) * ‖x‖
    rw [hnorm_lin, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 40)]
    exact mul_le_mul_of_nonneg_left hx0 (by norm_num)
  have hsmul_one_norm : ∀ c : ℝ, ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ |c| := fun c ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
      rw [Matrix.l2_opNorm_def]
      have hid : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
          LinearMap.toContinuousLinearMap) 1 =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
        ext x i; simp [Matrix.toLpLin_one]
      rw [hid, ContinuousLinearMap.norm_id]
    rw [hone, mul_one]
  have hA_norm : ‖A_hat_ex - A_star_ex‖ ≤ (1 / 40 : ℝ) := by
    have hdiff : A_hat_ex - A_star_ex = (1 / 40 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [A_hat_ex, A_star_ex]; rw [← sub_smul]; norm_num
    rw [hdiff]
    exact (hsmul_one_norm (1 / 40)).trans_eq (by norm_num)
  have hF_norm : ‖closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex‖ ≤ 9 / 20 := by
    have hA_bd : ‖A_hat_ex‖ ≤ 11 / 40 :=
      (hsmul_one_norm (11 / 40)).trans_eq (by norm_num)
    have hBstar_bd : ‖B_star_ex‖ ≤ 1 / 4 :=
      (hsmul_one_norm (1 / 4)).trans_eq (by norm_num)
    have hL_bd : ‖L_ex‖ ≤ 1 / 2 :=
      (hsmul_one_norm (-1 / 2)).trans_eq (by norm_num)
    have hB_bd : ‖bHat Z_ex U_ex Y_ex‖ ≤ 11 / 40 := by
      have htri := norm_le_norm_sub_add (bHat Z_ex U_ex Y_ex) B_star_ex
      linarith
    rw [closedLoopOp_def]
    calc ‖A_hat_ex + bHat Z_ex U_ex Y_ex * L_ex‖
      _ ≤ ‖A_hat_ex‖ + ‖bHat Z_ex U_ex Y_ex * L_ex‖ := norm_add_le _ _
      _ ≤ ‖A_hat_ex‖ + ‖bHat Z_ex U_ex Y_ex‖ * ‖L_ex‖ :=
          add_le_add le_rfl (Matrix.l2_opNorm_mul _ _)
      _ ≤ 11 / 40 + (11 / 40) * (1 / 2) := by
          have hmul := mul_le_mul hB_bd hL_bd (norm_nonneg L_ex) (by norm_num)
          linarith
      _ ≤ 9 / 20 := by norm_num
  have hLyap : (closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex)ᵀ * P_ex *
        (closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex) - P_ex ≤
      -(α_ex • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    let F := closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex
    change Fᵀ * 1 * F - 1 ≤ -((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    have hF_herm : (Fᵀ * 1 * F - 1).IsHermitian :=
      (quadForm_isHermitian F 1 Matrix.isHermitian_one).sub Matrix.isHermitian_one
    rw [Matrix.le_iff_forall_inner_toEuclideanLin_le hF_herm (neg_smul_one_isHermitian (1 / 2))]
    intro z
    rw [map_sub, LinearMap.sub_apply, inner_sub_right,
      inner_quadForm_toEuclideanLin F 1 z, inner_neg_smul_one_toEuclideanLin,
      show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (F.toEuclideanLin z) =
          F.toEuclideanLin z by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one],
      show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z = z by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one],
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hz : ‖F.toEuclideanLin z‖ ≤ (9 / 20 : ℝ) * ‖z‖ :=
      (Matrix.norm_toEuclideanLin_le F z).trans (mul_le_mul_of_nonneg_right hF_norm (norm_nonneg z))
    have hsq : ‖F.toEuclideanLin z‖ ^ 2 ≤ ((9 / 20 : ℝ) * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz 2
    nlinarith [sq_nonneg ‖z‖]
  have hmargin :
      let η_B := 0 / Real.sqrt (cint Z_ex U_ex) +
        ‖E_ex‖ / Real.sqrt ((Fintype.card (Fin 4) : ℝ) * cint Z_ex U_ex)
      2 * ‖P_ex‖ * ‖closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex‖ * (1 / 40 + ‖L_ex‖ * η_B) +
        ‖P_ex‖ * (1 / 40 + ‖L_ex‖ * η_B) ^ 2 ≤ α_ex / 2 := by
    intro η_B
    have hη_B_le : η_B ≤ 1 / 40 := by
      dsimp only [η_B]
      rw [zero_div, zero_add, hcint_eq, Fintype.card_fin, Nat.cast_ofNat,
        show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.sqrt_one, div_one]
      exact hE_norm
    have hP_norm : ‖P_ex‖ ≤ 1 := by
      dsimp only [P_ex]
      rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
      exact (hsmul_one_norm 1).trans_eq (by norm_num)
    have hL_norm : ‖L_ex‖ ≤ 1 / 2 :=
      (hsmul_one_norm (-1 / 2)).trans_eq (by norm_num)
    have hη_B_nn : 0 ≤ η_B := by dsimp only [η_B]; positivity
    have hη_cl_le : (1 / 40 : ℝ) + ‖L_ex‖ * η_B ≤ 3 / 80 := by
      have hmul : ‖L_ex‖ * η_B ≤ (1 / 2) * (1 / 40) :=
        mul_le_mul hL_norm hη_B_le hη_B_nn (by norm_num)
      linarith
    have hη_cl_nn : 0 ≤ (1 / 40 : ℝ) + ‖L_ex‖ * η_B := by positivity
    have hterm1 :
        2 * ‖P_ex‖ * ‖closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex‖ *
            ((1 / 40 : ℝ) + ‖L_ex‖ * η_B) ≤
          2 * 1 * (9 / 20) * (3 / 80) := by
      have h12 : 2 * ‖P_ex‖ ≤ 2 * 1 := by linarith
      have h123 : 2 * ‖P_ex‖ * ‖closedLoopOp A_hat_ex (bHat Z_ex U_ex Y_ex) L_ex‖ ≤
          2 * 1 * (9 / 20) :=
        mul_le_mul h12 hF_norm (norm_nonneg _) (by norm_num)
      exact mul_le_mul h123 hη_cl_le hη_cl_nn (by norm_num)
    have hterm2 : ‖P_ex‖ * ((1 / 40 : ℝ) + ‖L_ex‖ * η_B) ^ 2 ≤ 1 * (3 / 80) ^ 2 :=
      mul_le_mul hP_norm (pow_le_pow_left₀ hη_cl_nn hη_cl_le 2) (sq_nonneg _) (by norm_num)
    dsimp only [α_ex]
    linarith
  have hrobust := edmdc_feedback_robustness_deterministic Z_ex U_ex Y_ex A_star_ex B_star_ex
    R_ex E_ex rfl hcint_pos hR_norm P_ex Matrix.PosDef.one (by norm_num : 0 < α_ex) A_hat_ex L_ex
    hA_norm hLyap hmargin
  exact ⟨hcreg_pos, hcint_eq, hschur, hident, hLyap, hrobust.1⟩

/-- Non-vacuity witness for confounding when $C_{\mathrm{int}} = 0$ even though $G_{zz} \succ 0$:
the behavior relation $u = 2 z$ makes the lifted control channel non-identifiable while shifted
models $(A_c, B_c)$ agree on all collected data and disagree on counterfactual inputs. -/
theorem nonvacuity_witness_confounding :
    let Z₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let U₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 0]]
    ((Fintype.card (Fin 2) : ℝ)⁻¹ • (Z₀ * Z₀ᵀ)).PosDef ∧
      cint Z₀ U₀ = 0 ∧
      ¬ IsControlSampleIdentifiable Z₀ U₀ (Fin 1) := by
  intro Z₀ U₀
  have hZZ : Z₀ * Z₀ᵀ = 1 := witness_Z_ex_mul_transpose
  have hGzz : ((Fintype.card (Fin 2) : ℝ)⁻¹ • (Z₀ * Z₀ᵀ)).PosDef := by
    rw [hZZ, Fintype.card_fin, Nat.cast_ofNat]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hU_eq : U₀ = (2 : ℝ) • Z₀ := by
    ext i j
    fin_cases i
    fin_cases j <;> simp [Z₀, U₀]
  have hres0 : residualInput Z₀ U₀ = 0 := by
    rw [residualInput_def, hU_eq, Matrix.smul_mul, mul_stateProjCompl_eq_zero Z₀, smul_zero]
  have hcint0 : cint Z₀ U₀ = 0 := by
    rw [cint_def, hres0, Matrix.zero_mul, smul_zero, Matrix.lambdaMin_zero]
  have hnot_ident : ¬ IsControlSampleIdentifiable Z₀ U₀ (Fin 1) := by
    rw [isControlSampleIdentifiable_iff_cint_pos Z₀ U₀, hcint0]
    exact lt_irrefl 0
  exact ⟨hGzz, hcint0, hnot_ident⟩

/-- Non-vacuity witness for `edmdc_feedback_robustness_fixedDesign` on `Unit` with trivial
adapted noise (`σ = 1 / 1000`, `δ = 1 / 2`, `δ_A = 0`) and `Fin 1` system data, confirming joint
satisfiability of all probabilistic and feedback-margin hypotheses. -/
theorem nonvacuity_witness_fixedDesign_feedback :
    let Z_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let U_ex : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let A_star_ex : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let B_star_ex : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let L_ex : Matrix (Fin 1) (Fin 1) ℝ := (-1 / 2 : ℝ) • 1
    let P_ex : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α_ex : ℝ := 1 / 2
    0 < cint Z_ex U_ex ∧
      (closedLoopOp A_star_ex B_star_ex L_ex)ᵀ * P_ex *
          (closedLoopOp A_star_ex B_star_ex L_ex) - P_ex ≤
        -((α_ex / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧ 0 < α_ex / 2 := by
  intro Z_ex U_ex A_star_ex B_star_ex L_ex P_ex α_ex
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
    ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let P_meas : Measure Unit := Measure.dirac ()
  let R_ex : Matrix (Fin 1) (Fin 2) ℝ := 0
  let E_ex : Unit → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ 0
  have hcint_eq : cint Z_ex U_ex = 1 / 2 := witness_cint_eq
  have hcint_pos : 0 < cint Z_ex U_ex := by rw [hcint_eq]; norm_num
  have hR : ‖R_ex * stateProjCompl Z_ex‖ ≤ Real.sqrt (2 : ℕ) * 0 := by simp [R_ex]
  have hE_meas : ∀ (k : Fin 2) (i : Fin 1), Measurable[ℱ (k + 1)] (fun ω ↦ E_ex ω i k) :=
    fun _ _ ↦ measurable_const
  have hE_subg : ∀ (k : Fin 2) (v : EuclideanSpace ℝ (Fin 1)), ‖v‖ = 1 →
      ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * ∑ i : Fin 1, v.ofLp i * E_ex ω i k)) P_meas ∧
        P_meas[fun ω ↦ Real.exp (r * ∑ i : Fin 1, v.ofLp i * E_ex ω i k) | ℱ k] ≤ᵐ[P_meas]
          fun _ ↦ Real.exp (r ^ 2 * (1 / 1000 : ℝ) ^ 2 / 2) := by
    intro k v _ r
    simp only [E_ex, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, Real.exp_zero]
    refine ⟨integrable_const 1, ?_⟩
    rw [condExp_const (ℱ.le k) (1 : ℝ)]
    exact ae_of_all P_meas fun _ ↦ Real.one_le_exp (by positivity)
  have hA_event :
      let Y := fun ω ↦ A_star_ex * Z_ex + B_star_ex * U_ex + R_ex + E_ex ω
      let m : ℕ := Fintype.card (Fin 1)
      let d : ℕ := Fintype.card (Fin 1)
      let η_B : ℝ := (2 * Real.sqrt 6) * (1 / 1000 : ℝ) *
          Real.sqrt ((m + d + Real.log (1 / (1 / 2 : ℝ))) / ((2 : ℕ) * cint Z_ex U_ex)) +
        0 / Real.sqrt (cint Z_ex U_ex)
      let η_cl : ℝ := 0 + ‖L_ex‖ * η_B
      1 - (0 : ℝ) ≤ P_meas.real {ω | ‖A_star_ex - A_star_ex‖ ≤ 0 ∧
        (closedLoopOp A_star_ex (bHat Z_ex U_ex (Y ω)) L_ex)ᵀ * P_ex *
            (closedLoopOp A_star_ex (bHat Z_ex U_ex (Y ω)) L_ex) - P_ex ≤
          -(α_ex • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
        2 * ‖P_ex‖ * ‖closedLoopOp A_star_ex (bHat Z_ex U_ex (Y ω)) L_ex‖ * η_cl +
          ‖P_ex‖ * η_cl ^ 2 ≤ α_ex / 2} := by
    intro Y m d η_B η_cl
    have hbHat_eq : ∀ ω, bHat Z_ex U_ex (Y ω) = B_star_ex := by
      intro ω
      have hsub := bHat_sub_eq Z_ex U_ex (Y ω) A_star_ex B_star_ex R_ex (E_ex ω) rfl hcint_pos
      simpa [R_ex, E_ex, sub_eq_zero] using hsub
    have hF_hat : ∀ ω, closedLoopOp A_star_ex (bHat Z_ex U_ex (Y ω)) L_ex =
        (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      intro ω
      rw [hbHat_eq ω, closedLoopOp_def]
      dsimp only [A_star_ex, B_star_ex, L_ex]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
      norm_num
    have hlog2 : Real.log (1 / (1 / 2 : ℝ)) < 1 := by
      rw [one_div_one_div, Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hsqrt6 : Real.sqrt 6 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsqrt3 : Real.sqrt ((m + d + Real.log (1 / (1 / 2 : ℝ))) /
        ((2 : ℕ) * cint Z_ex U_ex)) < 2 := by
      rw [hcint_eq]
      have harg : ((m : ℝ) + d + Real.log (1 / (1 / 2 : ℝ))) / ((2 : ℕ) * (1 / 2 : ℝ)) < 4 := by
        dsimp only [m, d]
        rw [Fintype.card_fin]
        push_cast
        linarith
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hη_B_le : η_B ≤ 3 / 250 := by
      dsimp only [η_B]
      rw [zero_div, add_zero]
      have hs6_nn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
      have hs3_nn : 0 ≤ Real.sqrt ((m + d + Real.log (1 / (1 / 2 : ℝ))) /
          ((2 : ℕ) * cint Z_ex U_ex)) := Real.sqrt_nonneg _
      nlinarith
    have hη_B_nn : 0 ≤ η_B := by dsimp only [η_B]; positivity
    have hL_norm : ‖L_ex‖ = 1 / 2 := by
      dsimp only [L_ex]
      rw [l2_opNorm_smul_one_fin_one]
      norm_num
    have hη_cl_le : η_cl ≤ 3 / 500 := by
      dsimp only [η_cl]
      rw [hL_norm, zero_add]
      linarith
    have hη_cl_nn : 0 ≤ η_cl := by
      dsimp only [η_cl]
      rw [hL_norm, zero_add]
      positivity
    have hset_univ :
        {ω | ‖A_star_ex - A_star_ex‖ ≤ 0 ∧
          (closedLoopOp A_star_ex (bHat Z_ex U_ex (Y ω)) L_ex)ᵀ * P_ex *
              (closedLoopOp A_star_ex (bHat Z_ex U_ex (Y ω)) L_ex) - P_ex ≤
            -(α_ex • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
          2 * ‖P_ex‖ * ‖closedLoopOp A_star_ex (bHat Z_ex U_ex (Y ω)) L_ex‖ * η_cl +
            ‖P_ex‖ * η_cl ^ 2 ≤ α_ex / 2} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, sub_self, norm_zero, le_refl, true_and]
      refine ⟨?_, ?_⟩
      · rw [hF_hat ω]
        dsimp only [P_ex, α_ex]
        rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, smul_smul,
          show ((1 / 4 : ℝ) * (1 / 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 =
            ((1 / 4 : ℝ) * (1 / 4) - 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
            rw [sub_smul, one_smul],
          ← neg_smul]
        exact smul_one_le_smul_one_fin_one (by norm_num)
      · rw [hF_hat ω, l2_opNorm_smul_one_fin_one]
        dsimp only [P_ex, α_ex]
        rw [l2_opNorm_one_fin_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        nlinarith [pow_le_pow_left₀ hη_cl_nn hη_cl_le 2]
    rw [hset_univ, probReal_univ]
    norm_num
  exact ⟨hcint_pos, edmdc_feedback_robustness_fixedDesign ℱ P_meas Z_ex U_ex R_ex A_star_ex
    B_star_ex E_ex hcint_pos hR (by norm_num) (by norm_num) (by norm_num) hE_meas hE_subg P_ex
    Matrix.PosDef.one (by norm_num : 0 < α_ex) (fun _ ↦ A_star_ex) L_ex (by norm_num) hA_event⟩

private lemma quad_lyap_le_neg_half {ιZ : Type*} [Fintype ιZ] [DecidableEq ιZ]
    (F : Matrix ιZ ιZ ℝ) (hF : ‖F‖ ≤ 2 / 5) :
    Fᵀ * 1 * F - 1 ≤ -((1 / 2 : ℝ) • (1 : Matrix ιZ ιZ ℝ)) := by
  have hF_herm : (Fᵀ * 1 * F - 1).IsHermitian :=
    (quadForm_isHermitian F 1 Matrix.isHermitian_one).sub Matrix.isHermitian_one
  rw [Matrix.le_iff_forall_inner_toEuclideanLin_le hF_herm (neg_smul_one_isHermitian (1 / 2))]
  intro z
  rw [map_sub, LinearMap.sub_apply, inner_sub_right,
    inner_quadForm_toEuclideanLin F 1 z, inner_neg_smul_one_toEuclideanLin,
    show (1 : Matrix ιZ ιZ ℝ).toEuclideanLin (F.toEuclideanLin z) = F.toEuclideanLin z by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one],
    show (1 : Matrix ιZ ιZ ℝ).toEuclideanLin z = z by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one],
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hz : ‖F.toEuclideanLin z‖ ≤ (2 / 5 : ℝ) * ‖z‖ :=
    (Matrix.norm_toEuclideanLin_le F z).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg z))
  have hsq : ‖F.toEuclideanLin z‖ ^ 2 ≤ ((2 / 5 : ℝ) * ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hz 2
  nlinarith [sq_nonneg ‖z‖]

private lemma witness_closedLoopOp_norm_le {ιZ ιU : Type*} [Fintype ιZ] [DecidableEq ιZ]
    [Fintype ιU] [DecidableEq ιU]
    (A : Matrix ιZ ιZ ℝ) (B_hat B_star : Matrix ιZ ιU ℝ) (L : Matrix ιU ιZ ℝ)
    (hA : ‖A‖ ≤ 1 / 4) (hB_star : ‖B_star‖ ≤ 1 / 4) (hL : ‖L‖ ≤ 1 / 2)
    (hdiff : ‖B_hat - B_star‖ ≤ 1 / 20) :
    ‖closedLoopOp A B_hat L‖ ≤ 2 / 5 := by
  have hB : ‖B_hat‖ ≤ 3 / 10 := by
    have htri := norm_le_norm_sub_add B_hat B_star
    linarith
  rw [closedLoopOp_def]
  calc ‖A + B_hat * L‖
    _ ≤ ‖A‖ + ‖B_hat * L‖ := norm_add_le A (B_hat * L)
    _ ≤ ‖A‖ + ‖B_hat‖ * ‖L‖ := add_le_add le_rfl (Matrix.l2_opNorm_mul B_hat L)
    _ ≤ 1 / 4 + (3 / 10) * (1 / 2) := by
        have hmul : ‖B_hat‖ * ‖L‖ ≤ (3 / 10) * (1 / 2) :=
          mul_le_mul hB hL (norm_nonneg L) (by norm_num)
        linarith
    _ = 2 / 5 := by norm_num

/-- Non-vacuity witness for `edmdc_feedback_robustness_martingale` on `Unit` with $N = 1$,
$\lambda = 1 / 100$, $\sigma = 1 / 1000$, $\delta = 1 / 2$, $\delta_A = 0$, and nontrivial
$(A_\star, B_\star, L, P)$, verifying joint satisfiability of adapted noise and closed-loop
feedback margin hypotheses under Theorem 2. -/
theorem nonvacuity_witness_martingale_feedback :
    let A_star_ex : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
    let B_star_ex : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1
    let L_ex : Matrix (Fin 1) (Fin 1) ℝ := (-1 / 2 : ℝ) • 1
    let P_ex : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α_ex : ℝ := 1 / 2
    (closedLoopOp A_star_ex B_star_ex L_ex)ᵀ * P_ex *
        (closedLoopOp A_star_ex B_star_ex L_ex) - P_ex ≤
      -((α_ex / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧ 0 < α_ex / 2 := by
  intro A_star_ex B_star_ex L_ex P_ex α_ex
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
    ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let P_meas : Measure Unit := Measure.dirac ()
  let Z_seq : ℕ → Unit → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
  let U_seq : ℕ → Unit → (Fin 1 → ℝ) := fun _ _ _ ↦ 1
  let E_seq : ℕ → Unit → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
  let R_ex : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let lam : ℝ := 1 / 100
  let σ : ℝ := 1 / 1000
  let δ : ℝ := 1 / 2
  let Y : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun ω ↦
    A_star_ex * sampleMatrix Z_seq 1 ω + B_star_ex * sampleMatrix U_seq 1 ω +
      R_ex ω + sampleMatrix E_seq 1 ω
  have hadapt : IsAdaptedTransitionNoise ℱ P_meas Z_seq U_seq E_seq σ := by
    rw [isAdaptedTransitionNoise_iff]
    refine ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const,
      fun k ↦ ⟨integrable_const _, ?_⟩, fun k v _ α ↦ ?_⟩
    · rw [condExp_const (ℱ.le k) (fun _ : Fin 1 ↦ (0 : ℝ))]
      exact ae_of_all P_meas fun _ ↦ rfl
    · have hzero : ∀ ω, ⟪v, WithLp.toLp 2 (E_seq k ω)⟫_ℝ = 0 := fun ω ↦ by
        rw [show WithLp.toLp 2 (E_seq k ω) = (0 : EuclideanSpace ℝ (Fin 1)) from rfl,
          inner_zero_right]
      simp_rw [hzero, mul_zero, Real.exp_zero]
      refine ⟨integrable_const 1, ?_⟩
      rw [condExp_const (ℱ.le k) (1 : ℝ)]
      exact ae_of_all P_meas fun _ ↦ Real.one_le_exp (by positivity)
  have hZω : ∀ ω, sampleMatrix Z_seq 1 ω = 0 := fun ω ↦ by
    ext i j; simp [sampleMatrix_apply, Z_seq]
  have hUω : ∀ ω, sampleMatrix U_seq 1 ω = 1 := fun ω ↦ by
    ext i j; fin_cases i; fin_cases j; simp [sampleMatrix_apply, U_seq]
  have hEω : ∀ ω, sampleMatrix E_seq 1 ω = 0 := fun ω ↦ by
    ext i j; simp [sampleMatrix_apply, E_seq]
  have hV_det : ∀ ω, (ridgeGramMatrix (sampleMatrix Z_seq 1 ω)
      (sampleMatrix U_seq 1 ω) lam).det = lam * (1 + lam) := by
    intro ω
    rw [hZω ω, hUω ω, ridgeGramMatrix_eq_fromBlocks]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.transpose_one,
      Matrix.transpose_zero, zero_add]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one,
      mul_one, show (1 : Matrix (Fin 1) (Fin 1) ℝ) + lam • 1 = (1 + lam) • 1 by
      rw [add_smul, one_smul], Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one,
      mul_one]
  have hS_eq : ∀ ω, regSchurComplement (sampleMatrix Z_seq 1 ω)
      (sampleMatrix U_seq 1 ω) lam = (1 + lam) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro ω
    rw [hZω ω, hUω ω, regSchurComplement_def]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, sub_zero, add_smul, one_smul]
  have hS_lmin : ∀ ω, Matrix.lambdaMin (regSchurComplement (sampleMatrix Z_seq 1 ω)
      (sampleMatrix U_seq 1 ω) lam) = 1 + lam := by
    intro ω
    rw [hS_eq ω, lambdaMin_smul_nonneg Matrix.isSymm_one (by dsimp only [lam]; norm_num),
      lambdaMin_eq_minEigenvalue Matrix.isHermitian_one,
      Matrix.IsHermitian.minEigenvalue_one, mul_one]
  have hK_norm : ‖Matrix.fromCols A_star_ex B_star_ex‖ ≤ 1 / 2 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    change |((Matrix.fromCols A_star_ex B_star_ex).toEuclideanLin x).ofLp 0| ≤ (1 / 2 : ℝ) * ‖x‖
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hmulVec : ((Matrix.fromCols A_star_ex B_star_ex) *ᵥ x.ofLp) 0 =
        (1 / 4 : ℝ) * x.ofLp (Sum.inl 0) + (1 / 4 : ℝ) * x.ofLp (Sum.inr 0) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A_star_ex, B_star_ex]
    rw [hmulVec]
    have h1 := PiLp.norm_apply_le x (Sum.inl 0)
    have h2 := PiLp.norm_apply_le x (Sum.inr 0)
    rw [Real.norm_eq_abs] at h1 h2
    calc |(1 / 4 : ℝ) * x.ofLp (Sum.inl 0) + (1 / 4 : ℝ) * x.ofLp (Sum.inr 0)|
      _ ≤ |(1 / 4 : ℝ) * x.ofLp (Sum.inl 0)| + |(1 / 4 : ℝ) * x.ofLp (Sum.inr 0)| :=
          abs_add_le _ _
      _ = (1 / 4 : ℝ) * |x.ofLp (Sum.inl 0)| + (1 / 4 : ℝ) * |x.ofLp (Sum.inr 0)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 4 : ℝ) * ‖x‖ + (1 / 4 : ℝ) * ‖x‖ := by linarith
      _ = (1 / 2 : ℝ) * ‖x‖ := by ring
  have hsqrt_lam : Real.sqrt lam = 1 / 10 := by
    dsimp only [lam]
    rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_S_ge : ∀ ω, 1 ≤ Real.sqrt (Matrix.lambdaMin (regSchurComplement
      (sampleMatrix Z_seq 1 ω) (sampleMatrix U_seq 1 ω) lam)) := by
    intro ω
    rw [hS_lmin ω]
    exact Real.one_le_sqrt.mpr (by dsimp only [lam]; norm_num)
  have hA_event :
      let η_B : Unit → ℝ := fun ω ↦
        (Real.sqrt 2 * σ * Real.sqrt ((Fintype.card (Fin 1) : ℝ) *
            Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq 1 ω)
                (sampleMatrix U_seq 1 ω) lam).det /
              (lam ^ ((Fintype.card (Fin 1) + Fintype.card (Fin 1) : ℝ) / 2) * δ))) +
          ‖R_ex ω * (jointFeatureMatrix (sampleMatrix Z_seq 1 ω)
              (sampleMatrix U_seq 1 ω))ᵀ *
            ridgeInvSqrt (sampleMatrix Z_seq 1 ω) (sampleMatrix U_seq 1 ω) lam‖ +
          Real.sqrt lam * ‖Matrix.fromCols A_star_ex B_star_ex‖) /
        Real.sqrt (Matrix.lambdaMin (regSchurComplement (sampleMatrix Z_seq 1 ω)
          (sampleMatrix U_seq 1 ω) lam))
      let η_cl : Unit → ℝ := fun ω ↦ 0 + ‖L_ex‖ * η_B ω
      1 - (0 : ℝ) ≤ P_meas.real {ω | ‖A_star_ex - A_star_ex‖ ≤ 0 ∧
        (closedLoopOp A_star_ex (ridgeEstimatorB (sampleMatrix Z_seq 1 ω)
            (sampleMatrix U_seq 1 ω) (Y ω) lam) L_ex)ᵀ * P_ex *
          (closedLoopOp A_star_ex (ridgeEstimatorB (sampleMatrix Z_seq 1 ω)
            (sampleMatrix U_seq 1 ω) (Y ω) lam) L_ex) - P_ex ≤
          -(α_ex • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
        2 * ‖P_ex‖ * ‖closedLoopOp A_star_ex (ridgeEstimatorB (sampleMatrix Z_seq 1 ω)
            (sampleMatrix U_seq 1 ω) (Y ω) lam) L_ex‖ * η_cl ω +
          ‖P_ex‖ * (η_cl ω) ^ 2 ≤ α_ex / 2} := by
    intro η_B η_cl
    have hlog_lt : ∀ ω, Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq 1 ω)
        (sampleMatrix U_seq 1 ω) lam).det /
        (lam ^ ((Fintype.card (Fin 1) + Fintype.card (Fin 1) : ℝ) / 2) * δ)) < 4 := by
      intro ω
      rw [hV_det ω, Fintype.card_fin, Nat.cast_one,
        show ((1 : ℝ) + 1) / 2 = (1 : ℝ) by norm_num, Real.rpow_one]
      have harg_pos : 0 < Real.sqrt (lam * (1 + lam)) / (lam * δ) := by
        dsimp only [lam, δ]; positivity
      rw [Real.log_lt_iff_lt_exp harg_pos]
      have hexp4 : (22 : ℝ) < Real.exp 4 := by
        have h27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (27 / 10 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
        have hexp_eq : (Real.exp 1) ^ 4 = Real.exp 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        linarith [show (22 : ℝ) < (27 / 10 : ℝ) ^ 4 by norm_num]
      have hfrac_lt : Real.sqrt (lam * (1 + lam)) / (lam * δ) < 22 := by
        have hsq_lt : Real.sqrt (lam * (1 + lam)) < 11 / 100 := by
          rw [Real.sqrt_lt' (by norm_num)]
          dsimp only [lam]; norm_num
        dsimp only [lam, δ] at hsq_lt ⊢
        calc Real.sqrt (1 / 100 * (1 + 1 / 100)) / (1 / 100 * (1 / 2))
          _ < (11 / 100 : ℝ) / (1 / 100 * (1 / 2)) := by gcongr
          _ = 22 := by norm_num
      exact hfrac_lt.trans hexp4
    have hsqrt_log : ∀ ω, Real.sqrt ((Fintype.card (Fin 1) : ℝ) *
        Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq 1 ω)
            (sampleMatrix U_seq 1 ω) lam).det /
          (lam ^ ((Fintype.card (Fin 1) + Fintype.card (Fin 1) : ℝ) / 2) * δ))) < 2 := by
      intro ω
      rw [Fintype.card_fin, Nat.cast_one, one_mul, Real.sqrt_lt' (by norm_num)]
      have hlt := hlog_lt ω
      simp only [Fintype.card_fin, Nat.cast_one] at hlt
      linarith
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hη_B_le : ∀ ω, η_B ω ≤ 1 / 15 := by
      intro ω
      have hnum_le : Real.sqrt 2 * σ * Real.sqrt ((Fintype.card (Fin 1) : ℝ) *
            Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq 1 ω)
                (sampleMatrix U_seq 1 ω) lam).det /
              (lam ^ ((Fintype.card (Fin 1) + Fintype.card (Fin 1) : ℝ) / 2) * δ))) +
          ‖R_ex ω * (jointFeatureMatrix (sampleMatrix Z_seq 1 ω)
              (sampleMatrix U_seq 1 ω))ᵀ *
            ridgeInvSqrt (sampleMatrix Z_seq 1 ω) (sampleMatrix U_seq 1 ω) lam‖ +
          Real.sqrt lam * ‖Matrix.fromCols A_star_ex B_star_ex‖ ≤ 1 / 15 := by
        have hR0 : ‖R_ex ω * (jointFeatureMatrix (sampleMatrix Z_seq 1 ω)
            (sampleMatrix U_seq 1 ω))ᵀ *
          ridgeInvSqrt (sampleMatrix Z_seq 1 ω) (sampleMatrix U_seq 1 ω) lam‖ = 0 := by
          simp [R_ex]
        have h1 : Real.sqrt 2 * σ * Real.sqrt ((Fintype.card (Fin 1) : ℝ) *
            Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq 1 ω)
                (sampleMatrix U_seq 1 ω) lam).det /
              (lam ^ ((Fintype.card (Fin 1) + Fintype.card (Fin 1) : ℝ) / 2) * δ))) ≤
            3 / 1000 := by
          have hs_nn : 0 ≤ Real.sqrt ((Fintype.card (Fin 1) : ℝ) *
              Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq 1 ω)
                  (sampleMatrix U_seq 1 ω) lam).det /
                (lam ^ ((Fintype.card (Fin 1) + Fintype.card (Fin 1) : ℝ) / 2) * δ))) :=
            Real.sqrt_nonneg _
          nlinarith [hsqrt2, hsqrt_log ω]
        have h2 : Real.sqrt lam * ‖Matrix.fromCols A_star_ex B_star_ex‖ ≤ 1 / 20 := by
          rw [hsqrt_lam]; linarith [hK_norm]
        linarith [hR0, h1, h2]
      have hnum_nn : 0 ≤ Real.sqrt 2 * σ * Real.sqrt ((Fintype.card (Fin 1) : ℝ) *
            Real.log (Real.sqrt (ridgeGramMatrix (sampleMatrix Z_seq 1 ω)
                (sampleMatrix U_seq 1 ω) lam).det /
              (lam ^ ((Fintype.card (Fin 1) + Fintype.card (Fin 1) : ℝ) / 2) * δ))) +
          ‖R_ex ω * (jointFeatureMatrix (sampleMatrix Z_seq 1 ω)
              (sampleMatrix U_seq 1 ω))ᵀ *
            ridgeInvSqrt (sampleMatrix Z_seq 1 ω) (sampleMatrix U_seq 1 ω) lam‖ +
          Real.sqrt lam * ‖Matrix.fromCols A_star_ex B_star_ex‖ := by
        dsimp only [σ]
        positivity
      exact (div_le_self hnum_nn (hsqrt_S_ge ω)).trans hnum_le
    have hL_norm : ‖L_ex‖ = 1 / 2 := by
      dsimp only [L_ex]; rw [l2_opNorm_smul_one_fin_one]; norm_num
    have hη_cl_le : ∀ ω, η_cl ω ≤ 1 / 30 := fun ω ↦ by
      dsimp only [η_cl]; rw [hL_norm, zero_add]; linarith [hη_B_le ω]
    have hη_cl_nn : ∀ ω, 0 ≤ η_cl ω := fun ω ↦ by
      have h_nn : 0 ≤ η_B ω := by
        dsimp only [η_B]
        have hσ_nn : 0 ≤ σ := by norm_num
        positivity
      dsimp only [η_cl]
      rw [hL_norm, zero_add]
      positivity
    have hB_hat_diff : ∀ ω, ‖ridgeEstimatorB (sampleMatrix Z_seq 1 ω)
        (sampleMatrix U_seq 1 ω) (Y ω) lam - B_star_ex‖ ≤ 1 / 20 := by
      intro ω
      have hdet := norm_ridgeEstimatorB_sub_le (sampleMatrix Z_seq 1 ω) (sampleMatrix U_seq 1 ω)
        (Y ω) (R_ex ω) (sampleMatrix E_seq 1 ω) A_star_ex B_star_ex (by norm_num : 0 < lam)
        rfl
      have hE0 : ‖sampleMatrix E_seq 1 ω * (jointFeatureMatrix (sampleMatrix Z_seq 1 ω)
          (sampleMatrix U_seq 1 ω))ᵀ *
        ridgeInvSqrt (sampleMatrix Z_seq 1 ω) (sampleMatrix U_seq 1 ω) lam‖ = 0 := by
        simp [hEω ω]
      have hR0 : ‖R_ex ω * (jointFeatureMatrix (sampleMatrix Z_seq 1 ω)
          (sampleMatrix U_seq 1 ω))ᵀ *
        ridgeInvSqrt (sampleMatrix Z_seq 1 ω) (sampleMatrix U_seq 1 ω) lam‖ = 0 := by
        simp [R_ex]
      rw [hE0, hR0, zero_add, zero_add] at hdet
      refine hdet.trans ((div_le_self (by positivity) (hsqrt_S_ge ω)).trans ?_)
      rw [hsqrt_lam]; linarith [hK_norm]
    have hAstar : ‖A_star_ex‖ ≤ 1 / 4 := by
      dsimp only [A_star_ex]; rw [l2_opNorm_smul_one_fin_one]; norm_num
    have hBstar : ‖B_star_ex‖ ≤ 1 / 4 := by
      dsimp only [B_star_ex]; rw [l2_opNorm_smul_one_fin_one]; norm_num
    have hF_norm : ∀ ω, ‖closedLoopOp A_star_ex (ridgeEstimatorB (sampleMatrix Z_seq 1 ω)
        (sampleMatrix U_seq 1 ω) (Y ω) lam) L_ex‖ ≤ 2 / 5 := fun ω ↦
      witness_closedLoopOp_norm_le A_star_ex
        (ridgeEstimatorB (sampleMatrix Z_seq 1 ω) (sampleMatrix U_seq 1 ω) (Y ω) lam)
        B_star_ex L_ex hAstar hBstar hL_norm.le (hB_hat_diff ω)
    have hset_univ :
        {ω | ‖A_star_ex - A_star_ex‖ ≤ 0 ∧
          (closedLoopOp A_star_ex (ridgeEstimatorB (sampleMatrix Z_seq 1 ω)
              (sampleMatrix U_seq 1 ω) (Y ω) lam) L_ex)ᵀ * P_ex *
            (closedLoopOp A_star_ex (ridgeEstimatorB (sampleMatrix Z_seq 1 ω)
              (sampleMatrix U_seq 1 ω) (Y ω) lam) L_ex) - P_ex ≤
            -(α_ex • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
          2 * ‖P_ex‖ * ‖closedLoopOp A_star_ex (ridgeEstimatorB (sampleMatrix Z_seq 1 ω)
              (sampleMatrix U_seq 1 ω) (Y ω) lam) L_ex‖ * η_cl ω +
            ‖P_ex‖ * (η_cl ω) ^ 2 ≤ α_ex / 2} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, sub_self, norm_zero, le_refl, true_and]
      refine ⟨?_, ?_⟩
      · simpa only [P_ex, α_ex] using quad_lyap_le_neg_half
          (closedLoopOp A_star_ex (ridgeEstimatorB (sampleMatrix Z_seq 1 ω)
            (sampleMatrix U_seq 1 ω) (Y ω) lam) L_ex) (hF_norm ω)
      · dsimp only [P_ex, α_ex]
        rw [l2_opNorm_one_fin_one]
        have hF_nn : 0 ≤ ‖closedLoopOp A_star_ex (ridgeEstimatorB (sampleMatrix Z_seq 1 ω)
            (sampleMatrix U_seq 1 ω) (Y ω) lam) L_ex‖ := norm_nonneg _
        nlinarith [hF_norm ω, hη_cl_le ω, hη_cl_nn ω,
          pow_le_pow_left₀ (hη_cl_nn ω) (hη_cl_le ω) 2]
    rw [hset_univ, probReal_univ]
    norm_num
  exact edmdc_feedback_robustness_martingale 1 ℱ P_meas Z_seq U_seq E_seq Y R_ex A_star_ex
    B_star_ex (by norm_num) (by dsimp only [lam]; norm_num) (by dsimp only [δ]; norm_num) hadapt
    (fun _ ↦ rfl) P_ex Matrix.PosDef.one (by norm_num : 0 < α_ex) (fun _ ↦ A_star_ex) L_ex
    (by dsimp only [δ]; norm_num) hA_event

end NonVacuityWitnesses

end Papers.arxiv_2605_17966
