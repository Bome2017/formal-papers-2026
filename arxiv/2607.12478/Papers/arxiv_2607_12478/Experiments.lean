module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saneatsu Kagawa, Nobuo Yamashita,
   "Extension of the safeguarding stepsize interval in Adaptive Gradient Descent",
   arXiv:2607.12478v1, https://arxiv.org/abs/2607.12478. Copyright © 2026 Saneatsu Kagawa,
   Nobuo Yamashita, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2607_12478.BarzilaiBorwein

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Perturbation Schedules, $\ell_2$-Regularized Logistic Regression, and Six-Method Convergence

Formalization of the mathematical claims of Section 5 of Saneatsu Kagawa and Nobuo Yamashita,
*Extension of the safeguarding stepsize interval in Adaptive Gradient Descent*
(`arXiv:2607.12478v1`):

* The four summable upper-bound perturbation schedules $\gamma_k^1, \gamma_k^2, \gamma_k^3,
  \gamma_k^4$ (`gammaSeq1`, `gammaSeq2`, `gammaSeq3`, `gammaSeq4`), their strict positivity for
  $c = \|x^1 - x^0\| > 0$, and their summability $\sum_{k=1}^\infty \gamma_k < \infty$ (lines
  580–598).
* The $\ell_2$-regularized empirical logistic regression objective (`sampleLogisticLoss`,
  `logisticRegLoss`, lines 605–616) expressed via Mathlib's `Real.sigmoid`, together with proofs of
  its Fréchet differentiability, closed-form gradient, $\lambda$-strong convexity, convexity, local
  Lipschitzness of $\nabla f$, and existence and uniqueness of the global minimizer $x^*$.
* Joint intended-domain non-vacuity and global convergence theorem
  (`logisticReg_six_methods_global_convergence`) instantiating all six compared methods of
  Section 5 (**AdGD-1**, **AdGD-2**, **BB\_AdGD-1**, **BB\_AdGD-2**, **Extended BB\_AdGD-1**, and
  **Extended BB\_AdGD-2**) on the $\ell_2$-regularized logistic regression problem with
  $t_0 = 1$, $\delta = 0.5$, $\theta_0 = 0$ (for the `-1` family) and $\theta_0 = 1/3$ (for the
  `-2` family), and $\gamma_k = \|x^1 - x^0\| / k^2$, proving that all six trajectories converge
  to the unique global minimizer $x^*$.
-/

public section

noncomputable section

open Filter Metric Set Topology PaperLib.Optimization.FirstOrder
open scoped Gradient RealInnerProductSpace NNReal

namespace Papers.arxiv_2607_12478

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Section 5: Summable Perturbation Schedules $\gamma_k^1$–$\gamma_k^4$ -/

/-- First perturbation schedule $\gamma_k^1$ (Section 5, lines 583–589). -/
def gammaSeq1 (c : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then c else c / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)

theorem gammaSeq1_def (c : ℝ) (k : ℕ) :
    gammaSeq1 c k =
      if k = 0 then 0 else if k = 1 then c else c / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) := by rfl

/-- Second perturbation schedule $\gamma_k^2 = c / k^2$ for $k \geq 1$ (Section 5, line 590). -/
def gammaSeq2 (c : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else c / (k : ℝ) ^ 2

theorem gammaSeq2_def (c : ℝ) (k : ℕ) :
    gammaSeq2 c k = if k = 0 then 0 else c / (k : ℝ) ^ 2 := by rfl

/-- Third perturbation schedule $\gamma_k^3 = c / k^3$ for $k \geq 1$ (Section 5, line 590). -/
def gammaSeq3 (c : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else c / (k : ℝ) ^ 3

theorem gammaSeq3_def (c : ℝ) (k : ℕ) :
    gammaSeq3 c k = if k = 0 then 0 else c / (k : ℝ) ^ 3 := by rfl

/-- Fourth perturbation schedule $\gamma_k^4 = c (3 / 4)^{k-1}$ for $k \geq 1$ (Section 5,
line 590). -/
def gammaSeq4 (c : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else c * (3 / 4 : ℝ) ^ (k - 1)

theorem gammaSeq4_def (c : ℝ) (k : ℕ) :
    gammaSeq4 c k = if k = 0 then 0 else c * (3 / 4 : ℝ) ^ (k - 1) := by rfl

/-- Nonnegativity of $\gamma_k^1$ when $c \geq 0$. -/
theorem gammaSeq1_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ gammaSeq1 c k := by
  dsimp [gammaSeq1]; split_ifs <;> positivity

/-- Strict positivity $\gamma_k^1 > 0$ for $k \geq 1$ when $c > 0$ (Section 5, line 598). -/
theorem gammaSeq1_pos {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) : 0 < gammaSeq1 c k := by
  dsimp [gammaSeq1]; split_ifs with h0 h1
  · omega
  · exact hc
  · have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    positivity

private theorem inv_nat_log_sq_le_sub_inv_log (n : ℕ) :
    1 / (((n + 3 : ℕ) : ℝ) * (Real.log ((n + 3 : ℕ) : ℝ)) ^ 2) ≤
      1 / Real.log ((n + 2 : ℕ) : ℝ) - 1 / Real.log ((n + 3 : ℕ) : ℝ) := by
  set a : ℝ := ((n + 2 : ℕ) : ℝ); set b : ℝ := ((n + 3 : ℕ) : ℝ)
  have ha1 : 1 < a := by dsimp [a]; exact_mod_cast (show 1 < n + 2 by omega)
  have hab : a ≤ b := by dsimp [a, b]; exact_mod_cast (show n + 2 ≤ n + 3 by omega)
  have hba : b - 1 = a := by dsimp [a, b]; push_cast; ring
  have hbpos : 0 < b := zero_lt_one.trans (ha1.trans_le hab)
  have hapos : 0 < a := zero_lt_one.trans ha1
  have hloga : 0 < Real.log a := Real.log_pos ha1
  have hlogb : 0 < Real.log b := Real.log_pos (ha1.trans_le hab)
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log hapos hab
  have hlog_div := Real.log_le_sub_one_of_pos (div_pos hapos hbpos)
  rw [Real.log_div hapos.ne' hbpos.ne'] at hlog_div
  have h1 : 1 / b ≤ Real.log b - Real.log a := by
    have : a / b - 1 = -(1 / b) := by rw [← hba]; field_simp [hbpos.ne']; ring
    linarith
  have h2 : (1 / b) / (Real.log b) ^ 2 ≤
      (Real.log b - Real.log a) / (Real.log a * Real.log b) := by
    refine div_le_div₀ (sub_nonneg.mpr hlog_le) h1 (mul_pos hloga hlogb) ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right hlog_le hlogb.le
  have h3 : (1 / b) / (Real.log b) ^ 2 = 1 / (b * (Real.log b) ^ 2) := div_div 1 b _
  have h4 : (Real.log b - Real.log a) / (Real.log a * Real.log b) =
      1 / Real.log a - 1 / Real.log b := by
    rw [div_sub_div 1 1 hloga.ne' hlogb.ne', one_mul, mul_one]
  linarith

/-- Summability $\sum_{k=1}^\infty \gamma_k^1 < \infty$ of the first perturbation schedule
(Section 5, line 598). -/
theorem summable_gammaSeq1 (c : ℝ) : Summable (gammaSeq1 c) := by
  rw [← summable_nat_add_iff 3]
  have hEq : (fun n : ℕ ↦ gammaSeq1 c (n + 3)) =
      fun n : ℕ ↦ c * (1 / (((n + 3 : ℕ) : ℝ) * (Real.log ((n + 3 : ℕ) : ℝ)) ^ 2)) := by
    ext n; exact div_eq_mul_one_div _ _
  rw [hEq]
  refine Summable.mul_left c (summable_of_sum_range_le (c := 1 / Real.log ((2 : ℕ) : ℝ))
    (fun n ↦ by positivity) fun N ↦ ?_)
  have hle := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) ↦ inv_nat_log_sq_le_sub_inv_log n
  have htele := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / Real.log ((k + 2 : ℕ) : ℝ)) N
  have hpos : 0 ≤ 1 / Real.log ((N + 2 : ℕ) : ℝ) :=
    one_div_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 2 by omega)))
  linarith

/-- Nonnegativity of $\gamma_k^2$ when $c \geq 0$. -/
theorem gammaSeq2_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ gammaSeq2 c k := by
  dsimp [gammaSeq2]; split_ifs <;> positivity

/-- Strict positivity $\gamma_k^2 > 0$ for $k \geq 1$ when $c > 0$ (Section 5, line 598). -/
theorem gammaSeq2_pos {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) : 0 < gammaSeq2 c k := by
  dsimp [gammaSeq2]; split_ifs
  · omega
  · have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk; positivity

/-- Summability $\sum_{k=1}^\infty \gamma_k^2 < \infty$ of the second perturbation schedule
(Section 5, line 598). -/
theorem summable_gammaSeq2 (c : ℝ) : Summable (gammaSeq2 c) := by
  have hEq : gammaSeq2 c = fun k : ℕ ↦ c * (1 / (k : ℝ) ^ 2) := by
    ext k; dsimp [gammaSeq2]; split_ifs with hk <;> [simp [hk]; ring]
  rw [hEq]; exact (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left c

/-- Nonnegativity of $\gamma_k^3$ when $c \geq 0$. -/
theorem gammaSeq3_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ gammaSeq3 c k := by
  dsimp [gammaSeq3]; split_ifs <;> positivity

/-- Strict positivity $\gamma_k^3 > 0$ for $k \geq 1$ when $c > 0$ (Section 5, line 598). -/
theorem gammaSeq3_pos {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) : 0 < gammaSeq3 c k := by
  dsimp [gammaSeq3]; split_ifs
  · omega
  · have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk; positivity

/-- Summability $\sum_{k=1}^\infty \gamma_k^3 < \infty$ of the third perturbation schedule
(Section 5, line 598). -/
theorem summable_gammaSeq3 (c : ℝ) : Summable (gammaSeq3 c) := by
  have hEq : gammaSeq3 c = fun k : ℕ ↦ c * (1 / (k : ℝ) ^ 3) := by
    ext k; dsimp [gammaSeq3]; split_ifs with hk <;> [simp [hk]; ring]
  rw [hEq]; exact (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).mul_left c

/-- Nonnegativity of $\gamma_k^4$ when $c \geq 0$. -/
theorem gammaSeq4_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ gammaSeq4 c k := by
  dsimp [gammaSeq4]; split_ifs <;> positivity

/-- Strict positivity $\gamma_k^4 > 0$ for $k \geq 1$ when $c > 0$ (Section 5, line 598). -/
theorem gammaSeq4_pos {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) : 0 < gammaSeq4 c k := by
  dsimp [gammaSeq4]; split_ifs <;> [omega; positivity]

/-- Summability $\sum_{k=1}^\infty \gamma_k^4 < \infty$ of the fourth perturbation schedule
(Section 5, line 598). -/
theorem summable_gammaSeq4 (c : ℝ) : Summable (gammaSeq4 c) := by
  rw [← summable_nat_add_iff 1]
  have hEq : (fun n : ℕ ↦ gammaSeq4 c (n + 1)) = fun n : ℕ ↦ c * (3 / 4 : ℝ) ^ n := by
    ext n; simp [gammaSeq4]
  rw [hEq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c

/-! ### Section 5: $\ell_2$-Regularized Logistic Regression Objective Function -/

private theorem one_add_exp_neg_pos (z : ℝ) : 0 < 1 + Real.exp (-z) := by
  linarith [Real.exp_pos (-z)]

private theorem one_sub_sigmoid_eq (z : ℝ) :
    1 - Real.sigmoid z = Real.exp (-z) / (1 + Real.exp (-z)) := by
  rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg, Real.sigmoid_def, inv_mul_eq_div]

private theorem lipschitzWith_sigmoid : LipschitzWith 1 Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (Real.hasDerivAt_sigmoid z).differentiableAt)
    fun z ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, (Real.hasDerivAt_sigmoid z).deriv,
    Real.norm_of_nonneg
      (mul_nonneg (Real.sigmoid_pos z).le (sub_pos.mpr (Real.sigmoid_lt_one z)).le)]
  nlinarith [Real.sigmoid_pos z, Real.sigmoid_lt_one z]

/-- Single-sample binary cross-entropy logistic loss
$\ell(y, z) = -(y \log s(z) + (1 - y) \log(1 - s(z)))$ (Section 5, line 608). -/
def sampleLogisticLoss (y z : ℝ) : ℝ :=
  -(y * Real.log (Real.sigmoid z) + (1 - y) * Real.log (1 - Real.sigmoid z))

theorem sampleLogisticLoss_def (y z : ℝ) :
    sampleLogisticLoss y z =
      -(y * Real.log (Real.sigmoid z) + (1 - y) * Real.log (1 - Real.sigmoid z)) := by rfl

/-- Standard log-sum-exp identity:
$-(y \log s(z) + (1 - y) \log(1 - s(z))) = \log(1 + \exp(-z)) + (1 - y) z$. -/
theorem sampleLogisticLoss_eq (y z : ℝ) :
    sampleLogisticLoss y z = Real.log (1 + Real.exp (-z)) + (1 - y) * z := by
  dsimp [sampleLogisticLoss]; have hpos := (one_add_exp_neg_pos z).ne'
  have hlog1 : Real.log (Real.sigmoid z) = -Real.log (1 + Real.exp (-z)) := by
    rw [Real.sigmoid_def, Real.log_inv]
  have hlog2 : Real.log (1 - Real.sigmoid z) = -z - Real.log (1 + Real.exp (-z)) := by
    rw [one_sub_sigmoid_eq, Real.log_div (Real.exp_pos (-z)).ne' hpos, Real.log_exp]
  rw [hlog1, hlog2]; ring

/-- For label $y \in [0, 1]$, the single-sample logistic loss is strictly positive. -/
theorem sampleLogisticLoss_pos {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    0 < sampleLogisticLoss y z := by
  dsimp [sampleLogisticLoss]
  have hlog1 : Real.log (Real.sigmoid z) < 0 :=
    Real.log_neg (Real.sigmoid_pos z) (Real.sigmoid_lt_one z)
  have hlog2 : Real.log (1 - Real.sigmoid z) < 0 :=
    Real.log_neg (sub_pos.mpr (Real.sigmoid_lt_one z)) (by linarith [Real.sigmoid_pos z])
  rcases eq_or_lt_of_le hy.1 with rfl | hypos
  · simp [hlog2]
  · have h1 : y * Real.log (Real.sigmoid z) < 0 := mul_neg_of_pos_of_neg hypos hlog1
    have h2 : (1 - y) * Real.log (1 - Real.sigmoid z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2) hlog2.le
    linarith

private theorem hasDerivAt_sampleLogisticLoss (y z : ℝ) :
    HasDerivAt (sampleLogisticLoss y) (Real.sigmoid z - y) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-z)) z := by
    simpa using ((hasDerivAt_neg z).exp).const_add 1
  have h2 := (h1.log (one_add_exp_neg_pos z).ne').add
    ((hasDerivAt_id z).const_mul (1 - y) |>.congr_deriv (mul_one _))
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall (sampleLogisticLoss_eq y))).congr_deriv ?_
  rw [neg_div, ← one_sub_sigmoid_eq]; ring

/-- The $\ell_2$-regularized empirical logistic regression objective function (Section 5,
lines 607–610). -/
def logisticRegLoss {n : ℕ} (a : Fin n → E) (y : Fin n → ℝ) (lam : ℝ) (x : E) : ℝ :=
  -(1 / (n : ℝ)) *
      ∑ i : Fin n,
        (y i * Real.log (Real.sigmoid ⟪a i, x⟫) +
          (1 - y i) * Real.log (1 - Real.sigmoid ⟪a i, x⟫)) +
    (lam / 2) * ‖x‖ ^ 2

omit [CompleteSpace E] in
theorem logisticRegLoss_def {n : ℕ} (a : Fin n → E) (y : Fin n → ℝ) (lam : ℝ) (x : E) :
    logisticRegLoss a y lam x =
      -(1 / (n : ℝ)) *
          ∑ i : Fin n,
            (y i * Real.log (Real.sigmoid ⟪a i, x⟫) +
              (1 - y i) * Real.log (1 - Real.sigmoid ⟪a i, x⟫)) +
        (lam / 2) * ‖x‖ ^ 2 := by rfl

omit [CompleteSpace E] in
/-- Expression of `logisticRegLoss` in terms of `sampleLogisticLoss`. -/
theorem logisticRegLoss_eq_sum_sampleLogisticLoss {n : ℕ} (a : Fin n → E) (y : Fin n → ℝ)
    (lam : ℝ) (x : E) :
    logisticRegLoss a y lam x =
      (1 / (n : ℝ)) * ∑ i : Fin n, sampleLogisticLoss (y i) ⟪a i, x⟫ + (lam / 2) * ‖x‖ ^ 2 := by
  dsimp [logisticRegLoss, sampleLogisticLoss]; rw [Finset.sum_neg_distrib]; ring

omit [CompleteSpace E] in
/-- For labels $y_i \in [0, 1]$ and $\lambda \geq 0$, `logisticRegLoss` is nonnegative. -/
theorem logisticRegLoss_nonneg {n : ℕ} (a : Fin n → E) {y : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 ≤ lam) (x : E) :
    0 ≤ logisticRegLoss a y lam x := by
  rw [logisticRegLoss_eq_sum_sampleLogisticLoss]
  have hsum : 0 ≤ ∑ i : Fin n, sampleLogisticLoss (y i) ⟪a i, x⟫ :=
    Finset.sum_nonneg fun i _ ↦ (sampleLogisticLoss_pos (hy i) _).le
  positivity

omit [CompleteSpace E] in
private theorem hasFDerivAt_sampleLogisticLoss_inner (u : E) (y_i : ℝ) (x : E) :
    HasFDerivAt (fun w : E ↦ sampleLogisticLoss y_i ⟪u, w⟫)
      (innerSL ℝ ((Real.sigmoid ⟪u, x⟫ - y_i) • u)) x := by
  refine ((hasDerivAt_sampleLogisticLoss y_i ⟪u, x⟫).comp_hasFDerivAt x
    (innerSL ℝ u).hasFDerivAt).congr_fderiv ?_
  ext w; simp [innerSL_apply_apply]

omit [CompleteSpace E] in
private theorem hasFDerivAt_half_mul_norm_sq (lam : ℝ) (x : E) :
    HasFDerivAt (fun w : E ↦ (lam / 2) * ‖w‖ ^ 2) (innerSL ℝ (lam • x)) x := by
  refine (((hasFDerivAt_half_norm_sq x).const_mul lam).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by ring)).congr_fderiv ?_
  ext w; simp [innerSL_apply_apply]

/-- Exact gradient formula for the $\ell_2$-regularized logistic regression objective:
$\nabla f(x) = \frac{1}{n} \sum_{i=1}^n (s(\langle a_i, x \rangle) - y_i) a_i + \lambda x$. -/
theorem hasGradientAt_logisticRegLoss {n : ℕ} (a : Fin n → E) (y : Fin n → ℝ) (lam : ℝ) (x : E) :
    HasGradientAt (logisticRegLoss a y lam)
      ((1 / (n : ℝ)) • ∑ i : Fin n, (Real.sigmoid ⟪a i, x⟫ - y i) • a i + lam • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum0 := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦
    hasFDerivAt_sampleLogisticLoss_inner (a i) (y i) x
  have hsum : HasFDerivAt (fun w : E ↦ ∑ i : Fin n, sampleLogisticLoss (y i) ⟪a i, w⟫)
      (∑ i : Fin n, innerSL ℝ ((Real.sigmoid ⟪a i, x⟫ - y i) • a i)) x :=
    hsum0.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp)
  have htot := (hsum.const_mul (1 / (n : ℝ))).fun_add (hasFDerivAt_half_mul_norm_sq lam x)
  refine (htot.congr_of_eventuallyEq
    (Eventually.of_forall (logisticRegLoss_eq_sum_sampleLogisticLoss a y lam))).congr_fderiv ?_
  ext w; simp [innerSL_apply_apply]

/-- Closed-form expression for `gradient (logisticRegLoss a y lam) x`. -/
theorem gradient_logisticRegLoss {n : ℕ} (a : Fin n → E) (y : Fin n → ℝ) (lam : ℝ) (x : E) :
    gradient (logisticRegLoss a y lam) x =
      (1 / (n : ℝ)) • ∑ i : Fin n, (Real.sigmoid ⟪a i, x⟫ - y i) • a i + lam • x :=
  (hasGradientAt_logisticRegLoss a y lam x).gradient

/-- The $\ell_2$-regularized logistic regression loss is differentiable on $E$. -/
theorem differentiable_logisticRegLoss {n : ℕ} (a : Fin n → E) (y : Fin n → ℝ) (lam : ℝ) :
    Differentiable ℝ (logisticRegLoss a y lam) :=
  fun x ↦ (hasGradientAt_logisticRegLoss a y lam x).differentiableAt

omit [CompleteSpace E] in
private theorem gradient_logisticRegLoss_sub {n : ℕ} (a : Fin n → E) (y : Fin n → ℝ) (lam : ℝ)
    (v u : E) :
    ((1 / (n : ℝ)) • ∑ i : Fin n, (Real.sigmoid ⟪a i, v⟫ - y i) • a i + lam • v) -
      ((1 / (n : ℝ)) • ∑ i : Fin n, (Real.sigmoid ⟪a i, u⟫ - y i) • a i + lam • u) =
      (1 / (n : ℝ)) • ∑ i : Fin n, (Real.sigmoid ⟪a i, v⟫ - Real.sigmoid ⟪a i, u⟫) • a i +
        lam • (v - u) := by
  rw [add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib, ← smul_sub]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← sub_smul]; congr 1; ring

/-- The $\ell_2$-regularized logistic regression loss is $\lambda$-strongly convex on `Set.univ`
(Section 5, line 611). -/
theorem strongConvexOn_logisticRegLoss {n : ℕ} (a : Fin n → E) (y : Fin n → ℝ) (lam : ℝ) :
    StrongConvexOn univ lam (logisticRegLoss a y lam) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_logisticRegLoss a y lam x)]
  intro u _ v _
  rw [gradient_logisticRegLoss_sub, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sum_inner]
  have hsum :
      0 ≤ ∑ i : Fin n, ⟪(Real.sigmoid ⟪a i, v⟫ - Real.sigmoid ⟪a i, u⟫) • a i, v - u⟫ := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right]
    rcases le_total ⟪a i, u⟫ ⟪a i, v⟫ with huv | hvu
    · exact mul_nonneg (sub_nonneg.mpr (Real.sigmoid_monotone huv)) (sub_nonneg.mpr huv)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.sigmoid_monotone hvu)) (sub_nonpos.mpr hvu)
  have hterm : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
      ⟪(Real.sigmoid ⟪a i, v⟫ - Real.sigmoid ⟪a i, u⟫) • a i, v - u⟫ :=
    mul_nonneg (by positivity) hsum
  linarith

/-- For $\lambda \geq 0$, the $\ell_2$-regularized logistic regression loss is convex on
`Set.univ`. -/
theorem convexOn_logisticRegLoss {n : ℕ} (a : Fin n → E) (y : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) : ConvexOn ℝ univ (logisticRegLoss a y lam) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_logisticRegLoss a y lam x)]
  intro u hu v hv
  exact (mul_nonneg hlam (sq_nonneg _)).trans
    ((strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun x _ ↦ hasGradientAt_logisticRegLoss a y lam x)).mp
      (strongConvexOn_logisticRegLoss a y lam) u hu v hv)

/-- The gradient of the $\ell_2$-regularized logistic regression loss is locally Lipschitz on
$E$. -/
theorem locallyLipschitz_gradient_logisticRegLoss {n : ℕ} (a : Fin n → E) (y : Fin n → ℝ)
    (lam : ℝ) : LocallyLipschitz (gradient (logisticRegLoss a y lam)) := by
  let L : ℝ≥0 := ⟨(1 / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + |lam|, by positivity⟩
  suffices hlip : LipschitzWith L (gradient (logisticRegLoss a y lam)) from hlip.locallyLipschitz
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [dist_eq_norm, dist_eq_norm, gradient_logisticRegLoss, gradient_logisticRegLoss,
    gradient_logisticRegLoss_sub]
  have h1 := norm_add_le
    ((1 / (n : ℝ)) • ∑ i : Fin n, (Real.sigmoid ⟪a i, u⟫ - Real.sigmoid ⟪a i, v⟫) • a i)
    (lam • (u - v))
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ)),
    norm_smul, Real.norm_eq_abs] at h1
  have h2 : ‖∑ i : Fin n, (Real.sigmoid ⟪a i, u⟫ - Real.sigmoid ⟪a i, v⟫) • a i‖ ≤
      (∑ i : Fin n, ‖a i‖ ^ 2) * ‖u - v‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hsig : |Real.sigmoid ⟪a i, u⟫ - Real.sigmoid ⟪a i, v⟫| ≤ |⟪a i, u⟫ - ⟪a i, v⟫| := by
      simpa [Real.dist_eq] using lipschitzWith_sigmoid.dist_le_mul ⟪a i, u⟫ ⟪a i, v⟫
    have hcs : |⟪a i, u⟫ - ⟪a i, v⟫| ≤ ‖a i‖ * ‖u - v‖ := by
      rw [← inner_sub_right]; exact abs_real_inner_le_norm (a i) (u - v)
    calc |Real.sigmoid ⟪a i, u⟫ - Real.sigmoid ⟪a i, v⟫| * ‖a i‖
        ≤ (‖a i‖ * ‖u - v‖) * ‖a i‖ := mul_le_mul_of_nonneg_right (hsig.trans hcs) (norm_nonneg _)
      _ = ‖a i‖ ^ 2 * ‖u - v‖ := by ring
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (n : ℝ))
  change ‖(1 / (n : ℝ)) • ∑ i : Fin n, (Real.sigmoid ⟪a i, u⟫ - Real.sigmoid ⟪a i, v⟫) • a i +
      lam • (u - v)‖ ≤ ((1 / (n : ℝ)) * ∑ i : Fin n, ‖a i‖ ^ 2 + |lam|) * ‖u - v‖
  linarith

/-- When $E$ is finite-dimensional and $\lambda > 0$, the $\ell_2$-regularized logistic regression
loss admits a unique global minimizer $x^* \in E$ (Section 5, line 611). -/
theorem existsUnique_isMinOn_logisticRegLoss [FiniteDimensional ℝ E] {n : ℕ} (a : Fin n → E)
    (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃! xStar : E, IsMinOn (logisticRegLoss a y lam) univ xStar :=
  existsUnique_isMinOn_of_strongConvexOn hlam (strongConvexOn_logisticRegLoss a y lam)

/-! ### Section 5: Joint Intended-Domain Convergence of the Six Compared Methods -/

/-- **Joint intended-domain non-vacuity and global convergence for the Section 5 experimental
setup (lines 560–617):**
For any finite-dimensional real inner product space $E$ (such as `EuclideanSpace ℝ (Fin d)`), any
dataset $(a_i, y_i)_{i=1}^n$ with $a_i \in E$, $y_i \in [0, 1]$, any regularization parameter
$\lambda > 0$, and any initial iterate $x^0 \in E$ with $t_0 = 1$, $\delta = 1/2$,
$\theta_0 = 0$ for the `-1` family and $\theta_0 = 1/3$ for the `-2` family, and
$\gamma_k = \|x^1 - x^0\| / k^2$ (`gammaSeq2 ‖x 1 - x 0‖`), the $\ell_2$-regularized logistic
regression objective $f = \text{logisticRegLoss } a\ y\ \lambda$ has a unique global minimizer
$x^* \in E$, and all six methods compared in Section 5 (**AdGD-1**, **AdGD-2**, **BB\_AdGD-1**,
**BB\_AdGD-2**, **Extended BB\_AdGD-1**, and **Extended BB\_AdGD-2**) admit valid trajectories
from $x^0$ that converge to $x^*$. -/
theorem logisticReg_six_methods_global_convergence [FiniteDimensional ℝ E] {n : ℕ}
    (a : Fin n → E) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) (x₀ : E) :
    let f := logisticRegLoss a y lam
    let x₁ := x₀ - (1 : ℝ) • gradient f x₀
    let γ := gammaSeq2 ‖x₁ - x₀‖
    (∃! xStar : E, IsMinOn f univ xStar) ∧
    (∀ xStar : E, IsMinOn f univ xStar →
      (∃ (x : ℕ → E) (t θ : ℕ → ℝ),
        x 0 = x₀ ∧ t 0 = 1 ∧ θ 0 = 0 ∧ IsAdGD1 f x t θ ∧ Tendsto x atTop (𝓝 xStar)) ∧
      (∃ (x : ℕ → E) (t θ : ℕ → ℝ),
        x 0 = x₀ ∧ t 0 = 1 ∧ θ 0 = 1 / 3 ∧ IsAdGD2 f x t θ ∧ Tendsto x atTop (𝓝 xStar)) ∧
      (∃ (x : ℕ → E) (t θ : ℕ → ℝ),
        x 0 = x₀ ∧ t 0 = 1 ∧ θ 0 = 0 ∧ IsBBAdGD1 f x t θ (1 / 2) ∧
        Tendsto x atTop (𝓝 xStar)) ∧
      (∃ (x : ℕ → E) (t θ : ℕ → ℝ),
        x 0 = x₀ ∧ t 0 = 1 ∧ θ 0 = 1 / 3 ∧ IsBBAdGD2 f x t θ (1 / 2) ∧
        Tendsto x atTop (𝓝 xStar)) ∧
      (∃ (x : ℕ → E) (t θ : ℕ → ℝ),
        x 0 = x₀ ∧ t 0 = 1 ∧ θ 0 = 0 ∧ IsExtBBAdGD1 f x t θ γ (1 / 2) ∧
        Tendsto x atTop (𝓝 xStar)) ∧
      (∃ (x : ℕ → E) (t θ : ℕ → ℝ),
        x 0 = x₀ ∧ t 0 = 1 ∧ θ 0 = 1 / 3 ∧ IsExtBBAdGD2 f x t θ γ (1 / 2) ∧
        Tendsto x atTop (𝓝 xStar))) := by
  intro f x₁ γ
  have huniq : ∃! xStar : E, IsMinOn f univ xStar :=
    existsUnique_isMinOn_logisticRegLoss a y hlam
  have hconv : ConvexOn ℝ univ f := convexOn_logisticRegLoss a y hlam.le
  have hdiff : Differentiable ℝ f := differentiable_logisticRegLoss a y lam
  have hlip : LocallyLipschitz (gradient f) := locallyLipschitz_gradient_logisticRegLoss a y lam
  have hγ_nonneg : ∀ k, 0 ≤ γ k := gammaSeq2_nonneg (norm_nonneg _)
  have hγ_sum : Summable γ := summable_gammaSeq2 ‖x₁ - x₀‖
  have hδ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨huniq, fun xStar hmin ↦ ?_⟩
  have hmin_eq : ∀ xBar : E, IsMinOn f univ xBar → xBar = xStar :=
    fun xBar hxBar ↦ huniq.unique hxBar hmin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, t, θ, hx0, ht0, hθ0, htraj⟩ := exists_isAdGD1_trajectory f x₀ 1 0
    obtain ⟨xBar, hminBar, hlim⟩ := adgd1_exists_isMinOn_tendsto hconv hdiff hlip htraj
      (by linarith) (by linarith) hmin
    exact ⟨x, t, θ, hx0, ht0, hθ0, htraj, hmin_eq xBar hminBar ▸ hlim⟩
  · obtain ⟨x, t, θ, hx0, ht0, hθ0, htraj⟩ := exists_isAdGD2_trajectory f x₀ 1 (1 / 3)
    obtain ⟨xBar, hminBar, hlim⟩ := adgd2_exists_isMinOn_tendsto hconv hdiff hlip htraj
      (by linarith) (by linarith) ⟨xStar, hmin⟩
    exact ⟨x, t, θ, hx0, ht0, hθ0, htraj, hmin_eq xBar hminBar ▸ hlim⟩
  · obtain ⟨x, t, θ, hx0, ht0, hθ0, htraj⟩ :=
      exists_isExtBBAdGD1_trajectory f x₀ 1 0 (fun _ ↦ 0) (1 / 2)
    rw [← isBBAdGD1_def] at htraj
    obtain ⟨xBar, hminBar, hlim⟩ := bbAdGD1_exists_isMinOn_tendsto hconv hdiff hlip htraj
      (by linarith) (by linarith) hδ hmin
    exact ⟨x, t, θ, hx0, ht0, hθ0, htraj, hmin_eq xBar hminBar ▸ hlim⟩
  · obtain ⟨x, t, θ, hx0, ht0, hθ0, htraj⟩ :=
      exists_isExtBBAdGD2_trajectory f x₀ 1 (1 / 3) (fun _ ↦ 0) (1 / 2)
    rw [← isBBAdGD2_def] at htraj
    obtain ⟨xBar, hminBar, hlim⟩ := bbAdGD2_exists_isMinOn_tendsto hconv hdiff hlip htraj
      (by linarith) (by linarith) hδ hmin
    exact ⟨x, t, θ, hx0, ht0, hθ0, htraj, hmin_eq xBar hminBar ▸ hlim⟩
  · obtain ⟨x, t, θ, hx0, ht0, hθ0, htraj⟩ :=
      exists_isExtBBAdGD1_trajectory f x₀ 1 0 γ (1 / 2)
    obtain ⟨xBar, hminBar, hlim⟩ := extBBAdGD1_exists_isMinOn_tendsto hconv hdiff hlip htraj
      (by linarith) (by linarith) hδ hmin hγ_nonneg hγ_sum
    exact ⟨x, t, θ, hx0, ht0, hθ0, htraj, hmin_eq xBar hminBar ▸ hlim⟩
  · obtain ⟨x, t, θ, hx0, ht0, hθ0, htraj⟩ :=
      exists_isExtBBAdGD2_trajectory f x₀ 1 (1 / 3) γ (1 / 2)
    obtain ⟨xBar, hminBar, hlim⟩ := extBBAdGD2_exists_isMinOn_tendsto hconv hdiff hlip htraj
      (by linarith) (by linarith) hδ hmin hγ_nonneg hγ_sum
    exact ⟨x, t, θ, hx0, ht0, hθ0, htraj, hmin_eq xBar hminBar ▸ hlim⟩

end Papers.arxiv_2607_12478
