module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anming Gu, Kevin Tian, Hubert Yang, Yusong
   Zhu, "The Tractability Landscape of Sampling with Inexact Scores", arXiv:2607.19004 (v1),
   https://arxiv.org/abs/2607.19004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2607_19004.Preliminaries

import PaperLib.Analysis.Calculus.HyperbolicTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Score-Interpolation Cutoff and $5$-Lipschitz Approximate Score Construction

This module formalizes the smooth cutoff and approximate score construction from the proof of
Proposition 1 (`\label{prop:main_full}`, Section 2, equations (2) `\label{eq:score}` and the
derivative calculation on lines 328–343) of *The Tractability Landscape of Sampling with Inexact
Scores* (`arXiv:2607.19004v1`):

1. **Sharp derivative bound $\theta'(t) \in [0, 2]$ for $\theta = \mathrm{Real.smoothTransition}$**:
   Using the hyperbolic-secant representation
   $\theta'(t) = \frac{t^{-2} + (1 - t)^{-2}}{4 \cosh^2((2t - 1) / (2t(1 - t)))}$ on $(0, 1)$
   together with $\cosh^2(y) = 1 + \sinh^2(y) \ge 1 + y^2$ and the polynomial identity
   $2(4 t^2(1 - t)^2 + (2t - 1)^2) - (t^2 + (1 - t)^2) = (2t - 1)^2(t^2 + (1 - t)^2) \ge 0$, we
   prove that $\theta'$ attains its global maximum $\theta'(1 / 2) = 2$ at $t = 1 / 2$ and satisfies
   $0 \le \theta'(t) \le 2$ for all $t \in \mathbb{R}$.
2. **Rescaled cutoff $\chi(u) := \theta(3u - 1)$ (`scoreCutoff`)**:
   Vanishes on $(-\infty, 1 / 3]$, equals $1$ on $[2 / 3, \infty)$, takes values in $[0, 1]$,
   satisfies reflection symmetry $\chi(1 - u) = 1 - \chi(u)$, and has derivative
   $\chi'(u) = 3 \theta'(3u - 1) \in [0, 6]$.
3. **Scalar and $d$-dimensional approximate scores $s_R$ and $\mathbf{s}_R$ (equation (2),
   `\label{eq:score}`)**:
   $s_R(x) := -x + R \chi(x / R)$ (`approxScore1D R`) on $\mathbb{R}$ and its $d$-dimensional
   extension $\mathbf{s}_R(\mathbf{x}) := -\mathbf{x} + (R \chi(x_0 / R)) \mathbf{e}_0$
   (`approxScore R`) on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), together with:
   - exact agreement with $s_{\mathcal{N}(0, 1)}(x) = -x$ on $(-\infty, R / 3]$ and with
     $s_{\mathcal{N}(R, 1)}(x) = -(x - R)$ on $[2R / 3, \infty)$,
   - derivative bound $s'_R(x) \in [-1, 5]$ and global $5$-Lipschitz continuity
     (`lipschitzWith_approxScore1D` and `lipschitzWith_approxScore`),
   - uniform score-discrepancy bounds $|s_R(x) - s_{\mathcal{N}(0, 1)}(x)| \le R$ (supported on
     $(R / 3, \infty)$) and $|s_R(x) - s_{\mathcal{N}(R, 1)}(x)| \le R$ (supported on
     $(-\infty, 2R / 3)$), and their $d$-dimensional Euclidean norm counterparts.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_19004

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

/-! ### Sharp derivative bound $\theta'(t) \in [0, 2]$ for `Real.smoothTransition` -/

section SmoothTransitionBound

private lemma le_sinh_of_nonneg {y : ℝ} (hy : 0 ≤ y) : y ≤ Real.sinh y := by
  have hdiff : Differentiable ℝ (fun u : ℝ ↦ Real.sinh u - u) :=
    Real.differentiable_sinh.sub differentiable_id
  have hmono : Monotone (fun u : ℝ ↦ Real.sinh u - u) := by
    refine monotone_of_deriv_nonneg hdiff fun u ↦ ?_
    have hd : HasDerivAt (fun v : ℝ ↦ Real.sinh v - v) (Real.cosh u - 1) u :=
      (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
    rw [hd.deriv]
    linarith [Real.one_le_cosh u]
  have h0 := hmono hy
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

private lemma sq_le_sinh_sq (y : ℝ) : y ^ 2 ≤ Real.sinh y ^ 2 := by
  rcases le_total 0 y with hy | hy
  · exact pow_le_pow_left₀ hy (le_sinh_of_nonneg hy) 2
  · have hny : 0 ≤ -y := neg_nonneg.mpr hy
    have h := pow_le_pow_left₀ hny (le_sinh_of_nonneg hny) 2
    simpa [Real.sinh_neg, neg_sq] using h

private lemma four_add_four_mul_sq_le_four_mul_cosh_sq (y : ℝ) :
    4 + (2 * y) ^ 2 ≤ 4 * Real.cosh y ^ 2 := by
  have hcosh : Real.cosh y ^ 2 = 1 + Real.sinh y ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq y]
  have hsinh : y ^ 2 ≤ Real.sinh y ^ 2 := sq_le_sinh_sq y
  nlinarith

/-- The derivative of `Real.smoothTransition` is bounded above by $2$ at every real point, attaining
its maximum $\theta'(1 / 2) = 2$ at $t = 1 / 2$. -/
theorem deriv_smoothTransition_le_two (t : ℝ) :
    deriv Real.smoothTransition t ≤ 2 := by
  by_cases h0 : t ≤ 0
  · rw [Real.deriv_smoothTransition_eq_zero_of_nonpos h0]; norm_num
  by_cases h1 : 1 ≤ t
  · rw [Real.deriv_smoothTransition_eq_zero_of_one_le h1]; norm_num
  have h0' : 0 < t := not_le.mp h0
  have h1' : t < 1 := not_le.mp h1
  have h1t : 0 < 1 - t := sub_pos.mpr h1'
  rw [Real.deriv_smoothTransition_eq_cosh_sq_Ioo h0' h1']
  set y : ℝ := (2 * t - 1) / (2 * t * (1 - t))
  have hcosh_pos : 0 < 4 * Real.cosh y ^ 2 := by positivity
  rw [div_le_iff₀ hcosh_pos]
  have h2y : 2 * y = (2 * t - 1) / (t * (1 - t)) := by
    dsimp [y]
    field_simp [h0'.ne', h1t.ne']
  have hcosh_bound : 4 + ((2 * t - 1) / (t * (1 - t))) ^ 2 ≤ 4 * Real.cosh y ^ 2 := by
    rw [← h2y]
    exact four_add_four_mul_sq_le_four_mul_cosh_sq y
  have halg : 1 / t ^ 2 + 1 / (1 - t) ^ 2 ≤
      2 * (4 + ((2 * t - 1) / (t * (1 - t))) ^ 2) := by
    have hdiff : 2 * (4 + ((2 * t - 1) / (t * (1 - t))) ^ 2) - (1 / t ^ 2 + 1 / (1 - t) ^ 2) =
        (2 * t - 1) ^ 2 * (t ^ 2 + (1 - t) ^ 2) / (t ^ 2 * (1 - t) ^ 2) := by
      field_simp [h0'.ne', h1t.ne']
      ring
    have hnn : 0 ≤ (2 * t - 1) ^ 2 * (t ^ 2 + (1 - t) ^ 2) / (t ^ 2 * (1 - t) ^ 2) := by
      positivity
    linarith
  linarith

/-- At the midpoint $t = 1 / 2$, `Real.smoothTransition` attains the sharp derivative maximum
$\theta'(1 / 2) = 2$ (Section 2, line 339). -/
theorem deriv_smoothTransition_half :
    deriv Real.smoothTransition (1 / 2) = 2 := by
  rw [Real.deriv_smoothTransition_eq_cosh_sq_Ioo (by norm_num) (by norm_num)]
  norm_num

/-- For every $t \in \mathbb{R}$, $\theta'(t) \in [0, 2]$. -/
theorem deriv_smoothTransition_mem_Icc (t : ℝ) :
    deriv Real.smoothTransition t ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨Real.deriv_smoothTransition_nonneg t, deriv_smoothTransition_le_two t⟩

/-- For every $t \in \mathbb{R}$, $|\theta'(t)| \le 2$. -/
theorem abs_deriv_smoothTransition_le_two (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ 2 := by
  rw [abs_of_nonneg (Real.deriv_smoothTransition_nonneg t)]
  exact deriv_smoothTransition_le_two t

end SmoothTransitionBound

/-! ### Rescaled smooth cutoff $\chi(u) := \theta(3u - 1)$ -/

section ScoreCutoff

/-- The paper's rescaled smooth cutoff $\chi(u) := \theta(3u - 1)$ (Section 2, line 329), which
transitions smoothly from $0$ on $(-\infty, 1 / 3]$ to $1$ on $[2 / 3, \infty)$. -/
def scoreCutoff (u : ℝ) : ℝ :=
  Real.smoothTransition (3 * u - 1)

/-- Definitional expansion of `scoreCutoff`. -/
theorem scoreCutoff_def (u : ℝ) :
    scoreCutoff u = Real.smoothTransition (3 * u - 1) := by rfl

/-- `scoreCutoff` is $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_scoreCutoff {n : ℕ∞} : ContDiff ℝ n scoreCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- `scoreCutoff` is differentiable on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_scoreCutoff : Differentiable ℝ scoreCutoff :=
  (contDiff_scoreCutoff (n := 1)).differentiable one_ne_zero

/-- `scoreCutoff` is everywhere nonnegative. -/
theorem scoreCutoff_nonneg (u : ℝ) : 0 ≤ scoreCutoff u :=
  Real.smoothTransition.nonneg (3 * u - 1)

/-- `scoreCutoff` is everywhere at most $1$. -/
theorem scoreCutoff_le_one (u : ℝ) : scoreCutoff u ≤ 1 :=
  Real.smoothTransition.le_one (3 * u - 1)

/-- `scoreCutoff` takes values in $[0, 1]$. -/
theorem scoreCutoff_mem_Icc (u : ℝ) : scoreCutoff u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨scoreCutoff_nonneg u, scoreCutoff_le_one u⟩

/-- For $u \le 1 / 3$, $\chi(u) = 0$. -/
theorem scoreCutoff_eq_zero_of_le {u : ℝ} (hu : u ≤ 1 / 3) : scoreCutoff u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- For $u \ge 2 / 3$, $\chi(u) = 1$. -/
theorem scoreCutoff_eq_one_of_ge {u : ℝ} (hu : 2 / 3 ≤ u) : scoreCutoff u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Reflection symmetry of `scoreCutoff` about $u = 1 / 2$: $\chi(1 - u) = 1 - \chi(u)$. -/
theorem scoreCutoff_symm (u : ℝ) : scoreCutoff (1 - u) = 1 - scoreCutoff u := by
  rw [scoreCutoff_def, scoreCutoff_def, show 3 * (1 - u) - 1 = 1 - (3 * u - 1) by ring,
    Real.smoothTransition_symm]

/-- Explicit derivative of `scoreCutoff`:
`HasDerivAt scoreCutoff (3 * deriv Real.smoothTransition (3 * u - 1)) u`. -/
theorem hasDerivAt_scoreCutoff (u : ℝ) :
    HasDerivAt scoreCutoff (3 * deriv Real.smoothTransition (3 * u - 1)) u := by
  have haff : HasDerivAt (fun v : ℝ ↦ 3 * v - 1) 3 u := by
    simpa using ((hasDerivAt_id u).const_mul (3 : ℝ)).sub_const 1
  exact haff.smoothTransition.congr_deriv (mul_comm _ 3)

/-- Derivative formula $\chi'(u) = 3 \theta'(3u - 1)$. -/
theorem deriv_scoreCutoff (u : ℝ) :
    deriv scoreCutoff u = 3 * deriv Real.smoothTransition (3 * u - 1) :=
  (hasDerivAt_scoreCutoff u).deriv

/-- $\chi'(u) \ge 0$ for all $u \in \mathbb{R}$. -/
theorem deriv_scoreCutoff_nonneg (u : ℝ) : 0 ≤ deriv scoreCutoff u := by
  rw [deriv_scoreCutoff]
  exact mul_nonneg (by norm_num) (Real.deriv_smoothTransition_nonneg _)

/-- $\chi'(u) \le 6$ for all $u \in \mathbb{R}$. -/
theorem deriv_scoreCutoff_le_six (u : ℝ) : deriv scoreCutoff u ≤ 6 := by
  rw [deriv_scoreCutoff]
  linarith [deriv_smoothTransition_le_two (3 * u - 1)]

/-- For every $u \in \mathbb{R}$, $\chi'(u) \in [0, 6]$. -/
theorem deriv_scoreCutoff_mem_Icc (u : ℝ) : deriv scoreCutoff u ∈ Set.Icc (0 : ℝ) 6 :=
  ⟨deriv_scoreCutoff_nonneg u, deriv_scoreCutoff_le_six u⟩

end ScoreCutoff

/-! ### Scalar approximate score $s_R(x) := -x + R \chi(x / R)$ (`\label{eq:score}`) -/

section ApproxScore1D

/-- The scalar approximate score $s_R(x) := -x + R \cdot \chi(x / R)$ defined in equation (2)
(`\label{eq:score}`, Section 2, line 331), which smoothly interpolates on $[R / 3, 2R / 3]$ between
the true score $s_{\mathcal{N}(0, 1)}(x) = -x$ of $\mathcal{N}(0, 1)$ and the true score
$s_{\mathcal{N}(R, 1)}(x) = -(x - R)$ of $\mathcal{N}(R, 1)$. -/
def approxScore1D (R x : ℝ) : ℝ :=
  -x + R * scoreCutoff (x / R)

/-- Definitional expansion of `approxScore1D`. -/
theorem approxScore1D_def (R x : ℝ) :
    approxScore1D R x = -x + R * scoreCutoff (x / R) := by rfl

/-- `approxScore1D R` is $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_approxScore1D (R : ℝ) {n : ℕ∞} : ContDiff ℝ n (approxScore1D R) :=
  contDiff_id.neg.add (contDiff_const.mul (contDiff_scoreCutoff.comp (contDiff_id.div_const R)))

/-- `approxScore1D R` is differentiable on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_approxScore1D (R : ℝ) : Differentiable ℝ (approxScore1D R) :=
  (contDiff_approxScore1D R (n := 1)).differentiable one_ne_zero

/-- For $R > 0$ and $x \le R / 3$, $s_R(x)$ agrees identically with the true score
$s_{\mathcal{N}(0, 1)}(x) = -x$ of $\mathcal{N}(0, 1)$ (Section 2, line 334). -/
theorem approxScore1D_eq_trueScore_zero_of_le {R x : ℝ} (hR : 0 < R) (hx : x ≤ R / 3) :
    approxScore1D R x = trueScore (gaussianReal 0 1) x := by
  have hdiv : x / R ≤ 1 / 3 := by rw [div_le_iff₀ hR]; linarith
  rw [approxScore1D_def, scoreCutoff_eq_zero_of_le hdiv, mul_zero, add_zero,
    trueScore_gaussianReal_zero_one]

/-- For $R > 0$ and $x \ge 2R / 3$, $s_R(x)$ agrees identically with the true score
$s_{\mathcal{N}(R, 1)}(x) = -(x - R)$ of $\mathcal{N}(R, 1)$ (Section 2, line 334). -/
theorem approxScore1D_eq_trueScore_shift_of_ge {R x : ℝ} (hR : 0 < R) (hx : 2 * R / 3 ≤ x) :
    approxScore1D R x = trueScore (gaussianReal R 1) x := by
  have hdiv : 2 / 3 ≤ x / R := by rw [le_div_iff₀ hR]; linarith
  rw [approxScore1D_def, scoreCutoff_eq_one_of_ge hdiv, mul_one, trueScore_gaussianReal_one]
  ring

/-- Explicit derivative of `approxScore1D R` for $R \ne 0$:
`HasDerivAt (approxScore1D R) (-1 + deriv scoreCutoff (x / R)) x`. -/
theorem hasDerivAt_approxScore1D {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    HasDerivAt (approxScore1D R) (-1 + deriv scoreCutoff (x / R)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun y : ℝ ↦ y / R) (1 / R) x := (hasDerivAt_id x).div_const R
  have h3 : HasDerivAt (fun y : ℝ ↦ R * scoreCutoff (y / R)) (deriv scoreCutoff (x / R)) x := by
    refine (((hasDerivAt_scoreCutoff (x / R)).comp x h2).const_mul R).congr_deriv ?_
    rw [ ←deriv_scoreCutoff]
    field_simp [hR]
  exact h1.add h3

/-- For $R \ne 0$, $s'_R(x) = -1 + \chi'(x / R) = -1 + 3 \theta'(3x / R - 1)$. -/
theorem deriv_approxScore1D {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    deriv (approxScore1D R) x = -1 + deriv scoreCutoff (x / R) :=
  (hasDerivAt_approxScore1D hR x).deriv

/-- For $R \ne 0$, the derivative of `approxScore1D R` lies in $[-1, 5]$ at every point $x \in
\mathbb{R}$ (Section 2, line 340). -/
theorem deriv_approxScore1D_mem_Icc {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    deriv (approxScore1D R) x ∈ Set.Icc (-1 : ℝ) 5 := by
  rw [deriv_approxScore1D hR]
  have h := deriv_scoreCutoff_mem_Icc (x / R)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- For $R \ne 0$ and all $x \in \mathbb{R}$, $\|s'_R(x)\| \le 5$. -/
theorem norm_deriv_approxScore1D_le_five {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    ‖deriv (approxScore1D R) x‖ ≤ 5 := by
  rw [Real.norm_eq_abs, abs_le]
  have h := deriv_approxScore1D_mem_Icc hR x
  exact ⟨by linarith [h.1], h.2⟩

/-- For $R \ne 0$, the scalar approximate score `approxScore1D R` is $5$-Lipschitz on $\mathbb{R}$
(Proposition 1, Section 2, line 309 & line 340). -/
theorem lipschitzWith_approxScore1D {R : ℝ} (hR : R ≠ 0) :
    LipschitzWith 5 (approxScore1D R) :=
  lipschitzWith_of_nnNorm_deriv_le (differentiable_approxScore1D R) fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat]
    exact norm_deriv_approxScore1D_le_five hR x

/-- Score discrepancy of $s_R$ relative to $\pi_1 = \mathcal{N}(0, 1)$:
$s_R(x) - s_{\mathcal{N}(0, 1)}(x) = R \chi(x / R)$. -/
theorem approxScore1D_sub_trueScore_zero (R x : ℝ) :
    approxScore1D R x - trueScore (gaussianReal 0 1) x = R * scoreCutoff (x / R) := by
  rw [approxScore1D_def, trueScore_gaussianReal_zero_one]
  ring

/-- For $R \ge 0$, the score error relative to $\mathcal{N}(0, 1)$ satisfies
$0 \le s_R(x) - s_{\mathcal{N}(0, 1)}(x) \le R$, and hence
$|s_R(x) - s_{\mathcal{N}(0, 1)}(x)| \le R$ (Section 2, line 342). -/
theorem abs_approxScore1D_sub_trueScore_zero_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |approxScore1D R x - trueScore (gaussianReal 0 1) x| ≤ R := by
  rw [approxScore1D_sub_trueScore_zero,
    abs_of_nonneg (mul_nonneg hR (scoreCutoff_nonneg (x / R)))]
  exact mul_le_of_le_one_right hR (scoreCutoff_le_one (x / R))

/-- For $R > 0$ and $x \le R / 3$, $s_R(x) - s_{\mathcal{N}(0, 1)}(x) = 0$ (so
$s_R(x) \ne s_{\mathcal{N}(0, 1)}(x) \implies x > R / 3$, Section 2, line 343). -/
theorem approxScore1D_sub_trueScore_zero_eq_zero_of_le {R x : ℝ} (hR : 0 < R) (hx : x ≤ R / 3) :
    approxScore1D R x - trueScore (gaussianReal 0 1) x = 0 := by
  rw [approxScore1D_eq_trueScore_zero_of_le hR hx, sub_self]

/-- Score discrepancy of $s_R$ relative to $\pi_2 = \mathcal{N}(R, 1)$:
$s_R(x) - s_{\mathcal{N}(R, 1)}(x) = -R (1 - \chi(x / R)) = -R \chi((R - x) / R)$ for $R \ne 0$. -/
theorem approxScore1D_sub_trueScore_shift {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    approxScore1D R x - trueScore (gaussianReal R 1) x = -R * scoreCutoff ((R - x) / R) := by
  have hdiv : (R - x) / R = 1 - x / R := by field_simp [hR]
  rw [approxScore1D_def, trueScore_gaussianReal_one, hdiv, scoreCutoff_symm]
  ring

/-- For $R \ge 0$, the score error relative to $\mathcal{N}(R, 1)$ satisfies
$|s_R(x) - s_{\mathcal{N}(R, 1)}(x)| \le R$. -/
theorem abs_approxScore1D_sub_trueScore_shift_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |approxScore1D R x - trueScore (gaussianReal R 1) x| ≤ R := by
  have hsub : approxScore1D R x - trueScore (gaussianReal R 1) x =
      -(R * (1 - scoreCutoff (x / R))) := by
    rw [approxScore1D_def, trueScore_gaussianReal_one]; ring
  have h1 : 0 ≤ 1 - scoreCutoff (x / R) := sub_nonneg.mpr (scoreCutoff_le_one _)
  have h2 : 1 - scoreCutoff (x / R) ≤ 1 := sub_le_self 1 (scoreCutoff_nonneg _)
  rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hR h1)]
  exact mul_le_of_le_one_right hR h2

/-- For $R > 0$ and $x \ge 2R / 3$, $s_R(x) - s_{\mathcal{N}(R, 1)}(x) = 0$. -/
theorem approxScore1D_sub_trueScore_shift_eq_zero_of_ge {R x : ℝ} (hR : 0 < R)
    (hx : 2 * R / 3 ≤ x) :
    approxScore1D R x - trueScore (gaussianReal R 1) x = 0 := by
  rw [approxScore1D_eq_trueScore_shift_of_ge hR hx, sub_self]

end ApproxScore1D

/-! ### Multivariate embedding on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`) -/

section ApproxScoreMultivariate

variable {d : ℕ} [NeZero d]

/-- The first standard basis vector $\mathbf{e}_0 \in \mathbb{R}^d =
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$ for $d \ge 1$. -/
def firstBasisVec : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single 0 1

/-- Definitional expansion of `firstBasisVec`. -/
theorem firstBasisVec_def :
    (firstBasisVec : EuclideanSpace ℝ (Fin d)) = EuclideanSpace.single 0 1 := by rfl

/-- Unit norm $\|\mathbf{e}_0\| = 1$ of `firstBasisVec`. -/
@[simp]
theorem norm_firstBasisVec : ‖(firstBasisVec : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  simp [firstBasisVec]

/-- Inner product with `firstBasisVec` extracts the $0$-th coordinate $x_0$. -/
@[simp]
theorem inner_firstBasisVec_right (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, firstBasisVec⟫ = x 0 := by
  simp [firstBasisVec, EuclideanSpace.inner_single_right]

/-- The shifted mean vector $R \mathbf{e}_0$ in
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
def shiftMean (R : ℝ) : EuclideanSpace ℝ (Fin d) :=
  R • firstBasisVec

/-- Definitional expansion of `shiftMean`. -/
theorem shiftMean_def (R : ℝ) :
    (shiftMean R : EuclideanSpace ℝ (Fin d)) = R • firstBasisVec := by rfl

/-- The $0$-th coordinate of `shiftMean R` is $R$. -/
@[simp]
theorem shiftMean_apply_zero (R : ℝ) : (shiftMean R : EuclideanSpace ℝ (Fin d)) 0 = R := by
  simp [shiftMean, firstBasisVec]

/-- The $d$-dimensional approximate score field
$\mathbf{s}_R(\mathbf{x}) := -\mathbf{x} + (R \chi(x_0 / R)) \mathbf{e}_0$ on
`EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), which embeds the $1$-dimensional construction
`approxScore1D R` along the first coordinate and agrees with the standard Gaussian score $-x_i$ on
all remaining coordinates. -/
def approxScore (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -x + (R * scoreCutoff (x 0 / R)) • firstBasisVec

/-- Definitional expansion of `approxScore`. -/
theorem approxScore_def (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    approxScore R x = -x + (R * scoreCutoff (x 0 / R)) • firstBasisVec := by rfl

/-- Orthogonal-decomposition identity for `approxScore R`:
$\mathbf{s}_R(\mathbf{x}) = -(\mathbf{x} - x_0 \mathbf{e}_0) + s_R(x_0) \mathbf{e}_0$. -/
theorem approxScore_eq_orth_add (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    approxScore R x = -(x - x 0 • firstBasisVec) + approxScore1D R (x 0) • firstBasisVec := by
  rw [approxScore, approxScore1D_def, add_smul, neg_smul]
  abel

private lemma norm_orth_add_smul_firstBasisVec_sq (z : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    ‖(z - z 0 • firstBasisVec) + a • firstBasisVec‖ ^ 2 =
      ‖z - z 0 • firstBasisVec‖ ^ 2 + a ^ 2 := by
  have horth : ⟪z - z 0 • firstBasisVec, a • firstBasisVec⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      inner_firstBasisVec_right, real_inner_self_eq_norm_sq, norm_firstBasisVec]
    ring
  rw [norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, norm_firstBasisVec, mul_one, sq_abs]
  ring

/-- For $R \ne 0$, the $d$-dimensional approximate score $\mathbf{s}_R$ is $5$-Lipschitz on
`EuclideanSpace ℝ (Fin d)` (Proposition 1, Section 2, line 309). -/
theorem lipschitzWith_approxScore {R : ℝ} (hR : R ≠ 0) :
    LipschitzWith 5 (approxScore (d := d) R) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  set z : EuclideanSpace ℝ (Fin d) := x - y
  have hz0 : z 0 = x 0 - y 0 := rfl
  have h1d : |approxScore1D R (x 0) - approxScore1D R (y 0)| ≤ 5 * |x 0 - y 0| := by
    simpa [Real.norm_eq_abs] using (lipschitzWith_approxScore1D hR).norm_sub_le (x 0) (y 0)
  have h1d_sq : (approxScore1D R (x 0) - approxScore1D R (y 0)) ^ 2 ≤ 25 * (z 0) ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1d 2
    rw [sq_abs, mul_pow, sq_abs, ← hz0] at hsq
    linarith
  have hsub : approxScore R x - approxScore R y =
      -((z - z 0 • firstBasisVec) +
        (approxScore1D R (y 0) - approxScore1D R (x 0)) • firstBasisVec) := by
    rw [approxScore_eq_orth_add R x, approxScore_eq_orth_add R y]
    dsimp [z]
    rw [sub_smul, sub_smul]
    abel
  have hnorm_z : ‖z‖ ^ 2 = ‖z - z 0 • firstBasisVec‖ ^ 2 + (z 0) ^ 2 := by
    have h := norm_orth_add_smul_firstBasisVec_sq z (z 0)
    rwa [sub_add_cancel] at h
  have hnorm_s : ‖approxScore R x - approxScore R y‖ ^ 2 =
      ‖z - z 0 • firstBasisVec‖ ^ 2 + (approxScore1D R (x 0) - approxScore1D R (y 0)) ^ 2 := by
    rw [hsub, norm_neg, norm_orth_add_smul_firstBasisVec_sq]
    ring
  rw [NNReal.coe_ofNat]
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  change ‖approxScore R x - approxScore R y‖ * ‖approxScore R x - approxScore R y‖ ≤
    5 * ‖z‖ * (5 * ‖z‖)
  nlinarith [hnorm_s, hnorm_z, h1d_sq, sq_nonneg ‖z - z 0 • firstBasisVec‖]

/-- The vector score discrepancy
$\mathbf{s}_R(\mathbf{x}) - \mathbf{s}_{\mathcal{N}(\mathbf{0}, I_d)}(\mathbf{x})$ is aligned with
$\mathbf{e}_0$ and equals $(s_R(x_0) - s_{\mathcal{N}(0, 1)}(x_0)) \mathbf{e}_0$. -/
theorem approxScore_sub_trueScore_zero (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    approxScore R x - trueScore (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      (approxScore1D R (x 0) - trueScore (gaussianReal 0 1) (x 0)) • firstBasisVec := by
  rw [approxScore, trueScore_multivariateGaussian_one, sub_zero,
    approxScore1D_sub_trueScore_zero]
  abel

/-- The Euclidean norm of the score error relative to $\mathcal{N}(\mathbf{0}, I_d)$ equals the
$1$-D score error on the first coordinate:
$\|\mathbf{s}_R(\mathbf{x}) - \mathbf{s}_{\mathcal{N}(\mathbf{0}, I_d)}(\mathbf{x})\| =
|s_R(x_0) - s_{\mathcal{N}(0, 1)}(x_0)|$. -/
theorem norm_approxScore_sub_trueScore_zero (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖approxScore R x - trueScore (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) x‖ =
      |approxScore1D R (x 0) - trueScore (gaussianReal 0 1) (x 0)| := by
  rw [approxScore_sub_trueScore_zero, norm_smul, Real.norm_eq_abs, norm_firstBasisVec, mul_one]

/-- The vector score discrepancy
$\mathbf{s}_R(\mathbf{x}) - \mathbf{s}_{\mathcal{N}(R \mathbf{e}_0, I_d)}(\mathbf{x})$ is aligned
with $\mathbf{e}_0$ and equals $(s_R(x_0) - s_{\mathcal{N}(R, 1)}(x_0)) \mathbf{e}_0$. -/
theorem approxScore_sub_trueScore_shift (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    approxScore R x -
        trueScore (multivariateGaussian (shiftMean R) (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      (approxScore1D R (x 0) - trueScore (gaussianReal R 1) (x 0)) • firstBasisVec := by
  rw [approxScore, trueScore_multivariateGaussian_one, shiftMean, approxScore1D_def,
    trueScore_gaussianReal_one,
    show -x 0 + R * scoreCutoff (x 0 / R) - -(x 0 - R) =
      R * scoreCutoff (x 0 / R) - R by ring, sub_smul]
  abel

/-- The Euclidean norm of the score error relative to $\mathcal{N}(R \mathbf{e}_0, I_d)$ equals the
$1$-D score error on the first coordinate:
$\|\mathbf{s}_R(\mathbf{x}) - \mathbf{s}_{\mathcal{N}(R \mathbf{e}_0, I_d)}(\mathbf{x})\| =
|s_R(x_0) - s_{\mathcal{N}(R, 1)}(x_0)|$. -/
theorem norm_approxScore_sub_trueScore_shift (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖approxScore R x -
        trueScore (multivariateGaussian (shiftMean R) (1 : Matrix (Fin d) (Fin d) ℝ)) x‖ =
      |approxScore1D R (x 0) - trueScore (gaussianReal R 1) (x 0)| := by
  rw [approxScore_sub_trueScore_shift, norm_smul, Real.norm_eq_abs, norm_firstBasisVec, mul_one]

end ApproxScoreMultivariate

end Papers.arxiv_2607_19004
