module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07292.TwoPointDivergence

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two-Dimensional Patch and Moderate-Curvature Minimax Lower Bound

Shared regime constants (`regimeAuxConst1`, `regimeAuxConst2`, `muCrit`), the $r = 0$ ($m = 1$,
ambient dimension $2$) specialization of the two-point construction, and the minimax risk lower
bound in the moderate-curvature regime $\mu \in (\mu_{\mathrm{crit}}, 1 / 3]$ with
$R \mu > \sqrt{q}$ (`arXiv:2610.07292v1`, Section 4.2.3 and Appendix D.2).

## Main declarations

- `Papers.arxiv_2610_07292.regimeAuxConst1`, `Papers.arxiv_2610_07292.regimeAuxConst2`,
  `Papers.arxiv_2610_07292.muCrit`
- `Papers.arxiv_2610_07292.isCovariateLaw_twoPointCovariateLaw0_zero`,
  `Papers.arxiv_2610_07292.isCovariateLaw_twoPointCovariateLaw1_zero`,
  `Papers.arxiv_2610_07292.twoDimPatch_validity`,
  `Papers.arxiv_2610_07292.chiSqDiv_twoPointObservedLaw1_zero_le`
- `Papers.arxiv_2610_07292.twoDimPatchAlphaConst`,
  `Papers.arxiv_2610_07292.twoDimPatchRiskConst`,
  `Papers.arxiv_2610_07292.twoDimPatch_minimaxRiskHomog_ge`,
  `Papers.arxiv_2610_07292.exists_two_dimensional_patch`
- `Papers.arxiv_2610_07292.moderateMuSampleConst`,
  `Papers.arxiv_2610_07292.moderateMuRiskConst0`,
  `Papers.arxiv_2610_07292.moderateMuRiskConst1`,
  `Papers.arxiv_2610_07292.moderateMu_minimaxRiskHomog_ge`,
  `Papers.arxiv_2610_07292.exists_moderate_mu_lower_bound`

## Source correspondence & errata

`main.tex` (`arXiv:2610.07292v1`), Section 4.2.3 and Appendix D.2:
, , ,
, ,
, ,
, . Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory InformationTheory Set
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_sq)
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hneg : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hp : Real.exp (-(1 / 6 : ℝ)) * Real.exp (1 / 6 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h16 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by nlinarith [Real.exp_pos (1 / 6 : ℝ)]
  rw [show (1 : ℝ) = (6 : ℕ) * (1 / 6 : ℝ) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_nonneg _) h16 6).trans_lt (by norm_num)

private lemma cosh_two_bounds : (32 / 9 : ℝ) < Real.cosh 2 ∧ Real.cosh 2 < 5 := by
  have he2_lt : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    nlinarith [exp_one_lt_three, Real.exp_pos 1]
  have h20 : (21 / 20 : ℝ) ≤ Real.exp (1 / 20 : ℝ) := by linarith [Real.add_one_le_exp (1 / 20 : ℝ)]
  have he2_gt : (7 : ℝ) < Real.exp 2 := (by norm_num : (7 : ℝ) < (21 / 20 : ℝ) ^ 40).trans_le <| by
    rw [show (2 : ℝ) = (40 : ℕ) * (1 / 20 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h20 40
  have hp : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hem2_gt : (1 / 9 : ℝ) < Real.exp (-2) := by nlinarith [Real.exp_pos (-2)]
  have hem2_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [Real.cosh_eq]; constructor <;> linarith

/-! ### Shared regime constants -/

section RegimeConstants

/-- Universal auxiliary regime constant $c' = 1 / 50$. -/
noncomputable def regimeAuxConst1 : ℝ := 1 / 50
lemma regimeAuxConst1_def : regimeAuxConst1 = 1 / 50 := rfl
/-- Strict positivity $0 < c'$ of `regimeAuxConst1`. -/
theorem regimeAuxConst1_pos : 0 < regimeAuxConst1 := by norm_num [regimeAuxConst1_def]
/-- Upper bound $c' \le \frac{1}{2 \cosh^2(2)}$. -/
theorem regimeAuxConst1_le_inv_two_mul_cosh_two_sq :
    regimeAuxConst1 ≤ 1 / (2 * Real.cosh 2 ^ 2) := by
  rw [regimeAuxConst1_def, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [cosh_two_bounds.2, Real.cosh_pos 2]
/-- Upper bound $c' \le \frac{1}{8 \sqrt{2}}$. -/
theorem regimeAuxConst1_le_inv_eight_mul_sqrt_two : regimeAuxConst1 ≤ 1 / (8 * Real.sqrt 2) := by
  have hsq : (8 * Real.sqrt 2) ^ 2 ≤ (50 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [regimeAuxConst1_def, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [Real.sqrt_nonneg 2]
/-- Upper bound $c' \le \min\{\frac{1}{2 \cosh^2(2)}, \frac{1}{8 \sqrt{2}}\}$. -/
theorem regimeAuxConst1_le_min :
    regimeAuxConst1 ≤ min (1 / (2 * Real.cosh 2 ^ 2)) (1 / (8 * Real.sqrt 2)) :=
  le_min regimeAuxConst1_le_inv_two_mul_cosh_two_sq regimeAuxConst1_le_inv_eight_mul_sqrt_two
/-- Strict upper bound $c' < 1 / 25$. -/
theorem regimeAuxConst1_lt_inv_twenty_five : regimeAuxConst1 < 1 / 25 := by
  norm_num [regimeAuxConst1_def]
/-- Combined sandwich $c' \le \min\{\frac{1}{2 \cosh^2(2)}, \frac{1}{8 \sqrt{2}}\} <
\frac{1}{25}$. -/
theorem regimeAuxConst1_le_min_and_lt :
    regimeAuxConst1 ≤ min (1 / (2 * Real.cosh 2 ^ 2)) (1 / (8 * Real.sqrt 2)) ∧
      min (1 / (2 * Real.cosh 2 ^ 2)) (1 / (8 * Real.sqrt 2)) < 1 / 25 := by
  refine ⟨regimeAuxConst1_le_min, (min_le_left _ _).trans_lt ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [cosh_two_bounds.1]

/-- Universal auxiliary regime constant $c'' = 1 / 2$. -/
noncomputable def regimeAuxConst2 : ℝ := 1 / 2
lemma regimeAuxConst2_def : regimeAuxConst2 = 1 / 2 := rfl
/-- Strict positivity $0 < c''$ of `regimeAuxConst2`. -/
theorem regimeAuxConst2_pos : 0 < regimeAuxConst2 := by norm_num [regimeAuxConst2_def]
/-- Upper bound $c'' \le 1 / 2$. -/
theorem regimeAuxConst2_le_half : regimeAuxConst2 ≤ 1 / 2 := by norm_num [regimeAuxConst2_def]

/-- Critical curvature threshold $\mu_{\mathrm{crit}} = 1 / 300$. -/
noncomputable def muCrit : ℝ := 1 / 300
lemma muCrit_def : muCrit = 1 / 300 := rfl
/-- Strict positivity $0 < \mu_{\mathrm{crit}}$ of `muCrit`. -/
theorem muCrit_pos : 0 < muCrit := by norm_num [muCrit_def]
/-- Bound $\mu_{\mathrm{crit}} \le c' / 6$. -/
theorem muCrit_le_regimeAuxConst1_div_six : muCrit ≤ regimeAuxConst1 / 6 := by
  norm_num [muCrit_def, regimeAuxConst1_def]
/-- Bound $\mu_{\mathrm{crit}} \le c'' / 2$. -/
theorem muCrit_le_regimeAuxConst2_div_two : muCrit ≤ regimeAuxConst2 / 2 := by
  norm_num [muCrit_def, regimeAuxConst2_def]
/-- Upper bound $\mu_{\mathrm{crit}} \le \min\{c' / 6, c'' / 2\}$. -/
theorem muCrit_le_min : muCrit ≤ min (regimeAuxConst1 / 6) (regimeAuxConst2 / 2) :=
  le_min muCrit_le_regimeAuxConst1_div_six muCrit_le_regimeAuxConst2_div_two
/-- Strict upper bound $\mu_{\mathrm{crit}} < 1 / 100$. -/
theorem muCrit_lt_inv_hundred : muCrit < 1 / 100 := by norm_num [muCrit_def]
/-- Combined sandwich $\mu_{\mathrm{crit}} \le \min\{c' / 6, c'' / 2\} < 1 / 100$. -/
theorem muCrit_le_min_and_lt :
    muCrit ≤ min (regimeAuxConst1 / 6) (regimeAuxConst2 / 2) ∧
      min (regimeAuxConst1 / 6) (regimeAuxConst2 / 2) < 1 / 100 := by
  refine ⟨muCrit_le_min, (min_le_left _ _).trans_lt ?_⟩; norm_num [regimeAuxConst1_def]

end RegimeConstants

/-! ### Two-dimensional patch at $r = 0$ -/

section TwoDimPatch

private lemma twoPointChiSqConst_eq : twoPointChiSqConst = 52 := rfl

private lemma self_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  let g : ℝ → ℝ := fun u ↦ Real.sinh u - u
  have hd (u : ℝ) : HasDerivAt g (Real.cosh u - 1) u :=
    (Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u)
  have h0 : g 0 ≤ g x := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
    (fun u _ ↦ by rw [(hd u).deriv]; linarith [Real.one_le_cosh u]) (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp [g] at h0; linarith [Real.sinh_zero]

private lemma exp_one_div_thirty_six_sub_one_le_half : Real.exp (1 / 36 : ℝ) - 1 ≤ 1 / 2 := by
  have h1 : (35 / 36 : ℝ) ≤ Real.exp (-(1 / 36 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 36 : ℝ))]
  have hp : Real.exp (-(1 / 36 : ℝ)) * Real.exp (1 / 36 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (1 / 36 : ℝ)]

/-- At $r = 0$ ($m = 1$), $\alpha \le \tanh(\lambda) / 2$ ($\lambda > 0$) implies
$\alpha |J_{0, \lambda}(t)| \le 1 / 2$. -/
theorem mul_abs_dualWitnessJ_zero_le_half {lam α : ℝ} (hlam : 0 < lam)
    (hα_tanh : α ≤ Real.tanh lam / 2) (t : Fin 1 → Bool) :
    α * |dualWitnessJ 0 lam t| ≤ 1 / 2 := by
  have htanh_pos : 0 < Real.tanh lam := by simpa using Real.tanh_lt_tanh_iff.mpr hlam
  have habs_sign : |boolSign (t 0)| = 1 := by cases t 0 <;> norm_num [boolSign_false, boolSign_true]
  rw [dualWitnessJ_zero, abs_div, habs_sign, abs_of_pos htanh_pos, mul_one_div]
  exact (div_le_div_of_nonneg_right hα_tanh htanh_pos.le).trans_eq (by field_simp [htanh_pos.ne'])

/-- At $r = 0$, the null covariate second-moment matrix equals $\frac{1}{2} I_2$. -/
theorem secondMomentMatrix_twoPointCovariateLaw0_zero (lam : ℝ) :
    secondMomentMatrix (twoPointCovariateLaw0 0 lam) id =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.ext fun i k ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> refine Fin.lastCases ?_ (fun l ↦ ?_) k
  · rw [secondMomentMatrix_twoPointCovariateLaw0_last 0 lam]; simp
  · rw [secondMomentMatrix_twoPointCovariateLaw0_last_castSucc 0 lam l, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_ne (Fin.castSucc_ne_last l).symm, mul_zero]
  · rw [secondMomentMatrix_twoPointCovariateLaw0_castSucc_last 0 lam j, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_ne (Fin.castSucc_ne_last j), mul_zero]
  · rw [Subsingleton.elim j 0, Subsingleton.elim l 0,
      secondMomentMatrix_twoPointCovariateLaw0_castSucc 0 lam 0 0]; simp

/-- At $r = 0$, `twoPointCovariateLaw0 0 lam` satisfies `IsCovariateLaw μ` for $\mu \le 1 / 2$. -/
theorem isCovariateLaw_twoPointCovariateLaw0_zero (lam : ℝ) {μ : ℝ} (hμ : μ ≤ 1 / 2) :
    IsCovariateLaw μ (twoPointCovariateLaw0 0 lam) := by
  have hnorm : ∀ᵐ x ∂(twoPointCovariateLaw0 0 lam), ‖x‖ ≤ 1 := by
    filter_upwards [ae_norm_twoPointCovariateLaw0_eq_one 0 lam] with _ hx; exact hx.le
  refine isCovariateLaw_of_forall_dotProduct_secondMomentMatrix hnorm fun v ↦ ?_
  rw [secondMomentMatrix_twoPointCovariateLaw0_zero lam]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    EuclideanSpace.dotProduct_ofLp_self]; nlinarith [sq_nonneg ‖v‖]

/-- At $r = 0$, `twoPointCovariateLaw1 0 lam α` satisfies `IsCovariateLaw μ` under
$\lambda > 0$, $0 \le \alpha \le \tanh(\lambda) / 2$, and
$\frac{\sinh(2\alpha)}{\sinh(2\lambda)} \le 1 - 2\mu$. -/
theorem isCovariateLaw_twoPointCovariateLaw1_zero {lam α μ : ℝ} (hlam : 0 < lam) (hα : 0 ≤ α)
    (hα_tanh : α ≤ Real.tanh lam / 2)
    (hcurv : Real.sinh (2 * α) / Real.sinh (2 * lam) ≤ 1 - 2 * μ) :
    IsCovariateLaw μ (twoPointCovariateLaw1 0 lam α) := by
  have hJ := mul_abs_dualWitnessJ_zero_le_half hlam hα_tanh
  let _ := isProbabilityMeasure_twoPointCovariateLaw1 0 hlam hα hJ
  have hnorm : ∀ᵐ x ∂(twoPointCovariateLaw1 0 lam α), ‖x‖ ≤ 1 := by
    filter_upwards [ae_norm_twoPointCovariateLaw1_eq_one 0 lam α] with _ hx; exact hx.le
  refine isCovariateLaw_of_forall_dotProduct_secondMomentMatrix hnorm fun v ↦ ?_
  set s : ℝ := Real.sinh (2 * α) / Real.sinh (2 * lam)
  have hs_nn : 0 ≤ s := div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))
    (Real.sinh_pos_iff.mpr (by positivity)).le
  let M : Matrix (Fin 2) (Fin 2) ℝ := secondMomentMatrix (twoPointCovariateLaw1 0 lam α) id
  let w : Fin 2 → ℝ := WithLp.ofLp v
  have hquad : w ⬝ᵥ (M *ᵥ w) = (1 / 2) * (w 0 ^ 2 + w 1 ^ 2) - s * (w 0 * w 1) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [show M 0 0 = 1 / 2 from secondMomentMatrix_twoPointCovariateLaw1_zero_zero hlam hα hJ,
      show M 0 1 = -(Real.sinh (2 * α) / (2 * Real.sinh (2 * lam))) from
        secondMomentMatrix_twoPointCovariateLaw1_zero_one hlam hα hJ,
      show M 1 0 = -(Real.sinh (2 * α) / (2 * Real.sinh (2 * lam))) from
        secondMomentMatrix_twoPointCovariateLaw1_one_zero hlam hα hJ,
      show M 1 1 = 1 / 2 from secondMomentMatrix_twoPointCovariateLaw1_one_one hlam hα hJ]
    dsimp [s]; ring
  have hnorm_sq : ‖v‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Fin.sum_univ_two fun i ↦ w i ^ 2
  change μ * ‖v‖ ^ 2 ≤ w ⬝ᵥ (M *ᵥ w); rw [hquad, hnorm_sq]
  nlinarith only [hs_nn, hcurv, mul_nonneg hs_nn (sq_nonneg (w 0 - w 1)),
    mul_nonneg (sub_nonneg.mpr hcurv) (add_nonneg (sq_nonneg (w 0)) (sq_nonneg (w 1)))]

/-- At $r = 0$, $8(\lambda^2 + \alpha^2) \le R^2$ ($0 \le R$) implies $\theta_0 \in \Theta_R$. -/
theorem twoPointTheta0_zero_mem_closedBall {R lam α : ℝ} (hR : 0 ≤ R)
    (hball : 8 * (lam ^ 2 + α ^ 2) ≤ R ^ 2) :
    twoPointTheta0 0 lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖twoPointTheta0 0 lam‖ ^ 2 ≤ R ^ 2 := by
    rw [norm_twoPointTheta0_sq 0 lam]; norm_num; nlinarith only [hball, sq_nonneg α]
  nlinarith only [hR, hsq, norm_nonneg (twoPointTheta0 0 lam)]

/-- At $r = 0$, $8(\lambda^2 + \alpha^2) \le R^2$ ($0 \le R$) implies $\theta_1 \in \Theta_R$. -/
theorem twoPointTheta1_zero_mem_closedBall {R lam α : ℝ} (hR : 0 ≤ R)
    (hball : 8 * (lam ^ 2 + α ^ 2) ≤ R ^ 2) :
    twoPointTheta1 0 lam α ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖twoPointTheta1 0 lam α‖ ^ 2 ≤ R ^ 2 := by
    rw [norm_twoPointTheta1_sq 0 lam α]; norm_num; linarith only [hball]
  nlinarith only [hR, hsq, norm_nonneg (twoPointTheta1 0 lam α)]

/-- Complete-data model validity of the two-dimensional patch:
both $(P_0, \theta_0)$ and $(P_1, \theta_1)$ at $r = 0$ are well-specified logistic models with
unit-norm covariates in $\mathcal{P}_\mu$, parameters in $\Theta_R$, and
$\|\theta_1 - \theta_0\|_2^2 = 8 \alpha^2$. -/
theorem twoDimPatch_validity {R μ lam α : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam) (hα : 0 < α)
    (hα_tanh : α ≤ Real.tanh lam / 2)
    (hcurv : Real.sinh (2 * α) / Real.sinh (2 * lam) ≤ 1 - 2 * μ)
    (hball : 8 * (lam ^ 2 + α ^ 2) ≤ R ^ 2) :
    IsWellSpecifiedLogistic (twoPointTheta0 0 lam) (twoPointCompleteLaw0 0 lam) ∧
      IsWellSpecifiedLogistic (twoPointTheta1 0 lam α) (twoPointCompleteLaw1 0 lam α) ∧
      (∀ᵐ x ∂(twoPointCovariateLaw0 0 lam), ‖x‖ = 1) ∧
      (∀ᵐ x ∂(twoPointCovariateLaw1 0 lam α), ‖x‖ = 1) ∧
      IsCovariateLaw μ (twoPointCovariateLaw0 0 lam) ∧
      IsCovariateLaw μ (twoPointCovariateLaw1 0 lam α) ∧
      twoPointTheta0 0 lam ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∧
      twoPointTheta1 0 lam α ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∧
      ‖twoPointTheta1 0 lam α - twoPointTheta0 0 lam‖ ^ 2 = 8 * α ^ 2 := by
  have hJ := mul_abs_dualWitnessJ_zero_le_half hlam hα_tanh
  have hs_nn : 0 ≤ Real.sinh (2 * α) / Real.sinh (2 * lam) :=
    div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))
      (Real.sinh_pos_iff.mpr (by positivity)).le
  exact ⟨isWellSpecifiedLogistic_twoPointCompleteLaw0 0 lam,
    isWellSpecifiedLogistic_twoPointCompleteLaw1 0 hlam hα.le hJ,
    ae_norm_twoPointCovariateLaw0_eq_one 0 lam, ae_norm_twoPointCovariateLaw1_eq_one 0 lam α,
    isCovariateLaw_twoPointCovariateLaw0_zero lam (by linarith only [hs_nn, hcurv]),
    isCovariateLaw_twoPointCovariateLaw1_zero hlam hα.le hα_tanh hcurv,
    twoPointTheta0_zero_mem_closedBall hR hball, twoPointTheta1_zero_mem_closedBall hR hball,
    norm_twoPointTheta1_sub_sq 0 lam α⟩

/-- Sharp single-sample observed $\chi^2$-divergence bound at $r = 0$:
$\chi^2(Q_1, Q_0) \le C q^2 \alpha^2 / \sinh^2(\lambda)$. -/
theorem chiSqDiv_twoPointObservedLaw1_zero_le {lam α q : ℝ} (hlam : 0 < lam)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hαq : α ^ 2 ≤ q)
    (hα_tanh : α ≤ Real.tanh lam / 2) :
    chiSqDiv (twoPointObservedLaw1 0 lam α q) (twoPointObservedLaw0 0 lam q) ≤
      ENNReal.ofReal (twoPointChiSqConst * q ^ 2 * α ^ 2 / Real.sinh lam ^ 2) := by
  have hJ := mul_abs_dualWitnessJ_zero_le_half hlam hα_tanh
  rw [chiSqDiv_twoPointObservedLaw1_eq 0 hlam hq hα.le hJ,
    missingMomentW_zero hlam.ne' ⟨hq.1.le, hq.2⟩]
  refine ENNReal.ofReal_le_ofReal ?_
  have hα2_le1 : α ^ 2 ≤ 1 := hαq.trans hq.2
  have hexp : Real.exp (α ^ 2 / 6) ≤ 2 := by
    have h1 : 1 / 2 ≤ Real.exp (-(α ^ 2 / 6)) := by
      linarith [Real.add_one_le_exp (-(α ^ 2 / 6)), hα2_le1]
    have hp : Real.exp (-(α ^ 2 / 6)) * Real.exp (α ^ 2 / 6) = 1 := by rw [← Real.exp_add]; simp
    nlinarith only [h1, hp, Real.exp_pos (α ^ 2 / 6)]
  have hsinh_nn : 0 ≤ Real.sinh α := Real.sinh_nonneg_iff.mpr hα.le
  have hsinh_le : Real.sinh α ≤ 2 * α :=
    (Real.sinh_le_mul_exp_sq_div_six hα.le).trans (by nlinarith only [hα, hexp])
  have hsinh_sq : Real.sinh α ^ 2 ≤ 4 * α ^ 2 := by nlinarith only [hsinh_nn, hsinh_le]
  have hcosh2 : Real.cosh (2 * α) ≤ 9 := by
    rw [show 2 * α = α + α by ring, Real.cosh_add, ← sq, ← sq]
    linarith only [Real.cosh_sq_sub_sinh_sq α, hsinh_sq, hα2_le1]
  have ht1 : Real.sinh α ^ 2 * Real.cosh (2 * α) ≤ 36 * α ^ 2 := by
    nlinarith only [hsinh_sq, hcosh2, Real.cosh_pos (2 * α), sq_nonneg (Real.sinh α)]
  have hsinh4 : Real.sinh α ^ 4 ≤ 16 * q * α ^ 2 := by
    rw [show Real.sinh α ^ 4 = (Real.sinh α ^ 2) ^ 2 by ring]
    nlinarith only [hsinh_sq, hαq, sq_nonneg (Real.sinh α), sq_nonneg α]
  have hcoef : q * Real.sinh α ^ 2 * Real.cosh (2 * α) + (1 - q) * Real.sinh α ^ 4 ≤
      twoPointChiSqConst * q * α ^ 2 := by
    rw [twoPointChiSqConst_eq]
    nlinarith only [hq.1, hq.2, ht1, hsinh4, sq_nonneg (Real.sinh α ^ 2)]
  exact (mul_le_mul_of_nonneg_right hcoef (div_nonneg hq.1.le (sq_nonneg _))).trans_eq (by ring)

/-- $n$-sample tensorized observed-data $\chi^2$-divergence bound at $r = 0$. -/
theorem chiSqDiv_iidObservedLaw_twoPoint_zero_le (n : ℕ) {lam α q : ℝ} (hlam : 0 < lam)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hαq : α ^ 2 ≤ q)
    (hα_tanh : α ≤ Real.tanh lam / 2) :
    chiSqDiv
        (iidObservedLaw n (twoPointCovariateLaw1 0 lam α) (twoPointTheta1 0 lam α) (fun _ ↦ q))
        (iidObservedLaw n (twoPointCovariateLaw0 0 lam) (twoPointTheta0 0 lam) (fun _ ↦ q)) ≤
      ENNReal.ofReal
        (Real.exp ((n : ℝ) * (twoPointChiSqConst * q ^ 2 * α ^ 2 / Real.sinh lam ^ 2)) - 1) := by
  let _ := isProbabilityMeasure_twoPointObservedLaw1 0 hlam hα.le
    (mul_abs_dualWitnessJ_zero_le_half hlam hα_tanh) q
  have hc : 0 ≤ twoPointChiSqConst * q ^ 2 * α ^ 2 / Real.sinh lam ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg twoPointChiSqConst_pos.le (sq_nonneg q)) (sq_nonneg α))
      (sq_nonneg _)
  rw [iidObservedLaw_def, iidObservedLaw_def, ← twoPointObservedLaw1_def,
    ← twoPointObservedLaw0_def]
  exact chiSqDiv_pi_const_le_exp_sub_one n _ _ hc
    (chiSqDiv_twoPointObservedLaw1_zero_le hlam hq hα hαq hα_tanh)

/-- Universal perturbation constant $\widetilde{c} = 1 / (36 C) > 0$ for
$\alpha^2 = \widetilde{c} \sinh^2(\lambda) / (n q^2)$. -/
noncomputable def twoDimPatchAlphaConst : ℝ := 1 / (36 * twoPointChiSqConst)
lemma twoDimPatchAlphaConst_def : twoDimPatchAlphaConst = 1 / (36 * twoPointChiSqConst) := rfl
/-- Strict positivity $0 < \widetilde{c}$ of `twoDimPatchAlphaConst`. -/
theorem twoDimPatchAlphaConst_pos : 0 < twoDimPatchAlphaConst := by
  rw [twoDimPatchAlphaConst_def]; exact div_pos zero_lt_one (by positivity [twoPointChiSqConst_pos])

/-- Universal minimax risk constant $c = \widetilde{c} / 2 > 0$ in the two-dimensional patch lower
bound. -/
noncomputable def twoDimPatchRiskConst : ℝ := twoDimPatchAlphaConst / 2
lemma twoDimPatchRiskConst_def : twoDimPatchRiskConst = twoDimPatchAlphaConst / 2 := rfl
/-- Strict positivity $0 < c$ of `twoDimPatchRiskConst`. -/
theorem twoDimPatchRiskConst_pos : 0 < twoDimPatchRiskConst := by
  rw [twoDimPatchRiskConst_def]; exact half_pos twoDimPatchAlphaConst_pos

/-- Fixed-dimension ($d = 2$) Le Cam minimax risk lower bound for the two-dimensional patch. -/
theorem twoDimPatch_dimMinimaxRisk_ge {n : ℕ} {R μ q lam α : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam)
    (hα : 0 < α) (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hαq : α ^ 2 ≤ q)
    (hα_tanh : α ≤ Real.tanh lam / 2)
    (hcurv : Real.sinh (2 * α) / Real.sinh (2 * lam) ≤ 1 - 2 * μ)
    (hball : 8 * (lam ^ 2 + α ^ 2) ≤ R ^ 2)
    (hα_eq : α ^ 2 = twoDimPatchAlphaConst * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2)) :
    twoDimPatchRiskConst * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2) ≤ dimMinimaxRisk n 2 R μ q := by
  have hn_ne : (n : ℝ) ≠ 0 := fun hn0 ↦
    (sq_pos_of_pos hα).ne' (by rw [hα_eq, hn0, zero_mul, div_zero])
  have hsinh_pos : 0 < Real.sinh lam := Real.sinh_pos_iff.mpr hlam
  obtain ⟨_, _, _, _, hcov0, hcov1, hball0, hball1, _⟩ :=
    twoDimPatch_validity hR hlam hα hα_tanh hcurv hball
  let m0 : ModelIndex 2 R μ := ⟨(twoPointCovariateLaw0 0 lam, twoPointTheta0 0 lam), hcov0, hball0⟩
  let m1 : ModelIndex 2 R μ :=
    ⟨(twoPointCovariateLaw1 0 lam α, twoPointTheta1 0 lam α), hcov1, hball1⟩
  let inst : (Fin 1 → Bool) → ModelIndex 2 R μ := fun u ↦ if u 0 then m1 else m0
  have hinst0 {u : Fin 1 → Bool} (hu : u 0 = false) : inst u = m0 := by dsimp [inst]; rw [hu]; rfl
  have hinst1 {u : Fin 1 → Bool} (hu : u 0 = true) : inst u = m1 := by dsimp [inst]; rw [hu]; rfl
  let emb : Fin 1 → Fin 2 := fun _ ↦ Fin.last (2 * 0 + 1)
  have hcoord (u : Fin 1 → Bool) (k : Fin 1) :
      (inst u).1.2 (emb k) = if u k then 2 * Real.sqrt 2 * α else 0 := by
    rw [Subsingleton.elim k 0]; cases hu : u 0
    · rw [hinst0 hu]; exact twoPointTheta0_last 0 lam
    · rw [hinst1 hu]; exact twoPointTheta1_last 0 lam α
  have hchi (k : Fin 1) (u : Fin 1 → Bool) (huk : u k = false) :
      chiSqDiv (iidObservedLaw n (inst (hypercubeFlip u k)).1.1
          (inst (hypercubeFlip u k)).1.2 (fun _ ↦ q))
        (iidObservedLaw n (inst u).1.1 (inst u).1.2 (fun _ ↦ q)) ≤ ENNReal.ofReal (1 / 2) := by
    rw [Subsingleton.elim k 0] at huk ⊢
    rw [hinst1 (by rw [hypercubeFlip_self, huk]; rfl), hinst0 huk]
    refine (chiSqDiv_iidObservedLaw_twoPoint_zero_le n hlam hq hα hαq hα_tanh).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [show (n : ℝ) * (twoPointChiSqConst * q ^ 2 * α ^ 2 / Real.sinh lam ^ 2) = 1 / 36 by
      rw [hα_eq, twoDimPatchAlphaConst_def]
      field_simp [hn_ne, hq.1.ne', hsinh_pos.ne', twoPointChiSqConst_pos.ne']]
    exact exp_one_div_thirty_six_sub_one_le_half
  have hlb := dimMinimaxRisk_ge_of_hypercube_chiSqDiv (n := n) (q := q)
    (a₀ := 0) (a₁ := 2 * Real.sqrt 2 * α) (b := 1 / 2) hR (by norm_num)
    (Function.injective_of_subsingleton emb) inst hcoord hchi
  have hmax : max (1 - Real.sqrt ((1 / 2 : ℝ) / 2)) 0 = 1 / 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hlhs : ((1 : ℕ) : ℝ) * (2 * Real.sqrt 2 * α - 0) ^ 2 / 8 * (1 / 2) =
      twoDimPatchRiskConst * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2) := by
    rw [Nat.cast_one, sub_zero, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hα_eq,
      twoDimPatchRiskConst_def]; ring
  rwa [hmax, hlhs] at hlb

/-- Dimension-free minimax risk lower bound for the two-dimensional patch. -/
theorem twoDimPatch_minimaxRiskHomog_ge {n : ℕ} {R μ q lam α : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam)
    (hα : 0 < α) (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hαq : α ^ 2 ≤ q)
    (hα_tanh : α ≤ Real.tanh lam / 2)
    (hcurv : Real.sinh (2 * α) / Real.sinh (2 * lam) ≤ 1 - 2 * μ)
    (hball : 8 * (lam ^ 2 + α ^ 2) ≤ R ^ 2)
    (hα_eq : α ^ 2 = twoDimPatchAlphaConst * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2)) :
    twoDimPatchRiskConst * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2) ≤ minimaxRiskHomog n R μ q :=
  (twoDimPatch_dimMinimaxRisk_ge hR hlam hα hq hαq hα_tanh hcurv hball hα_eq).trans
    (dimMinimaxRisk_le_minimaxRiskHomog n (by decide : 1 ≤ 2) hR μ q)

/-- Existential two-dimensional patch lower bound. -/
theorem exists_two_dimensional_patch :
    ∃ c_tilde > 0, ∃ c > 0, ∀ {n : ℕ} {R μ q lam α : ℝ},
      0 ≤ R → 0 < lam → 0 < α → q ∈ Set.Ioc (0 : ℝ) 1 → α ^ 2 ≤ q →
      α ≤ Real.tanh lam / 2 → Real.sinh (2 * α) / Real.sinh (2 * lam) ≤ 1 - 2 * μ →
      8 * (lam ^ 2 + α ^ 2) ≤ R ^ 2 →
      α ^ 2 = c_tilde * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2) →
      c * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2) ≤ dimMinimaxRisk n 2 R μ q ∧
        c * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2) ≤ minimaxRiskHomog n R μ q :=
  ⟨twoDimPatchAlphaConst, twoDimPatchAlphaConst_pos, twoDimPatchRiskConst, twoDimPatchRiskConst_pos,
    fun hR hlam hα hq hαq hα_tanh hcurv hball hα_eq ↦
      ⟨twoDimPatch_dimMinimaxRisk_ge hR hlam hα hq hαq hα_tanh hcurv hball hα_eq,
        twoDimPatch_minimaxRiskHomog_ge hR hlam hα hq hαq hα_tanh hcurv hball hα_eq⟩⟩

end TwoDimPatch

/-! ### Moderate-curvature minimax lower bound -/

section ModerateCurvature

/-- Universal sample-size constant $C = 3600 > 0$. -/
def moderateMuSampleConst : ℝ := 3600
lemma moderateMuSampleConst_def : moderateMuSampleConst = 3600 := rfl
/-- Strict positivity $0 < C$ of `moderateMuSampleConst`. -/
theorem moderateMuSampleConst_pos : 0 < moderateMuSampleConst := by
  norm_num [moderateMuSampleConst_def]

/-- Universal prefactor constant $c_0 > 0$. -/
noncomputable def moderateMuRiskConst0 : ℝ :=
  (1 / 2) * min baselineAssouadConst (twoDimPatchRiskConst * muCrit ^ 2 / 64)
lemma moderateMuRiskConst0_def : moderateMuRiskConst0 =
    (1 / 2) * min baselineAssouadConst (twoDimPatchRiskConst * muCrit ^ 2 / 64) := rfl
/-- Strict positivity $0 < c_0$ of `moderateMuRiskConst0`. -/
theorem moderateMuRiskConst0_pos : 0 < moderateMuRiskConst0 := by
  rw [moderateMuRiskConst0_def]; exact mul_pos (by norm_num) (lt_min baselineAssouadConst_pos
    (div_pos (mul_pos twoDimPatchRiskConst_pos (sq_pos_of_pos muCrit_pos)) (by norm_num)))

/-- Universal exponent constant $c_1 = \mu_{\mathrm{crit}} / 2 > 0$. -/
noncomputable def moderateMuRiskConst1 : ℝ := muCrit / 2
lemma moderateMuRiskConst1_def : moderateMuRiskConst1 = muCrit / 2 := rfl
/-- Strict positivity $0 < c_1$ of `moderateMuRiskConst1`. -/
theorem moderateMuRiskConst1_pos : 0 < moderateMuRiskConst1 := by
  rw [moderateMuRiskConst1_def]; exact half_pos muCrit_pos
/-- Strict upper bound $c_1 < \mu_{\mathrm{crit}}$ on `moderateMuRiskConst1`. -/
theorem moderateMuRiskConst1_lt_muCrit : moderateMuRiskConst1 < muCrit := by
  rw [moderateMuRiskConst1_def]; linarith [muCrit_pos]

private lemma twoDimPatchAlphaConst_le_one : twoDimPatchAlphaConst ≤ 1 := by
  rw [twoDimPatchAlphaConst_def, twoPointChiSqConst_eq]; norm_num

private lemma sinh_le_three_mul_of_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.sinh x ≤ 3 * x := by
  have hexp : Real.exp (x ^ 2 / 6) ≤ 3 :=
    (Real.exp_le_exp.mpr (by nlinarith only [hx0, hx2] : x ^ 2 / 6 ≤ 1)).trans exp_one_lt_three.le
  exact (Real.sinh_le_mul_exp_sq_div_six hx0).trans (by nlinarith only [hx0, hexp])

private lemma moderateMu_pos_params {n : ℕ} {R μ q : ℝ} (hμ : μ ∈ Set.Ioc muCrit (1 / 3))
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hRμ : Real.sqrt q < R * μ)
    (hn : moderateMuSampleConst / q ^ 3 ≤ (n : ℝ)) :
    0 < μ ∧ 0 < R ∧ 0 < (n : ℝ) := by
  have hμ_pos : 0 < μ := muCrit_pos.trans hμ.1
  have hR_pos : 0 < R := by
    by_contra hle; push Not at hle
    linarith only [Real.sqrt_pos.mpr hq.1, hRμ, mul_nonpos_of_nonpos_of_nonneg hle hμ_pos.le]
  exact ⟨hμ_pos, hR_pos, lt_of_lt_of_le (div_pos moderateMuSampleConst_pos (pow_pos hq.1 3)) hn⟩

/-- Two-dimensional patch consequence in the moderate-curvature regime. -/
theorem moderateMu_twoDimPatch_bound {n : ℕ} {R μ q : ℝ}
    (hμ : μ ∈ Set.Ioc muCrit (1 / 3)) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hRμ : Real.sqrt q < R * μ) (hn : moderateMuSampleConst / q ^ 3 ≤ (n : ℝ)) :
    (twoDimPatchRiskConst / 64) * (min (R * μ) 1) ^ 2 / ((n : ℝ) * q ^ 2) ≤
      minimaxRiskHomog n R μ q := by
  obtain ⟨hμ_pos, hR_pos, hn_pos⟩ := moderateMu_pos_params hμ hq hRμ hn
  have hq_pos : 0 < q := hq.1
  have hnq2_le : 1 / ((n : ℝ) * q ^ 2) ≤ q / moderateMuSampleConst := by
    rw [div_le_div_iff₀ (by positivity) moderateMuSampleConst_pos]
    have hmul := (div_le_iff₀ (pow_pos hq_pos 3)).mp hn; nlinarith only [hmul, hq_pos]
  have hnq2_le_inv : 1 / ((n : ℝ) * q ^ 2) ≤ 1 / moderateMuSampleConst :=
    hnq2_le.trans (div_le_div_of_nonneg_right hq.2 moderateMuSampleConst_pos.le)
  set h : ℝ := min (R * μ) 1
  have hh_pos : 0 < h := lt_min ((Real.sqrt_pos.mpr hq_pos).trans hRμ) zero_lt_one
  set lam : ℝ := h / 8
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam_le : lam ≤ 1 / 8 := by dsimp [lam]; linarith only [min_le_right (R * μ) 1]
  have hcosh_lam : Real.cosh lam ≤ 2 := by
    have hexp_le : Real.exp lam ≤ 3 :=
      (Real.exp_le_exp.mpr (by linarith only [hlam_le] : lam ≤ 1)).trans exp_one_lt_three.le
    have hexp_neg : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hlam_pos])
    rw [Real.cosh_eq]; linarith only [hexp_le, hexp_neg]
  have hsinh_lam_pos : 0 < Real.sinh lam := Real.sinh_pos_iff.mpr hlam_pos
  have hsinh_lam_le : Real.sinh lam ≤ 3 * lam :=
    sinh_le_three_mul_of_le_two hlam_pos.le (by linarith only [hlam_le])
  have hsinh_lam_ge : lam ≤ Real.sinh lam := self_le_sinh_of_nonneg hlam_pos.le
  set αSq : ℝ := twoDimPatchAlphaConst * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2)
  have hαSq_pos : 0 < αSq :=
    div_pos (mul_pos twoDimPatchAlphaConst_pos (sq_pos_of_pos hsinh_lam_pos)) (by positivity)
  set α : ℝ := Real.sqrt αSq
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hαSq_pos
  have hα_eq : α ^ 2 = twoDimPatchAlphaConst * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2) :=
    Real.sq_sqrt hαSq_pos.le
  have hα_sq_le_lam : α ^ 2 ≤ (lam / 20) ^ 2 := by
    have hsinh_sq : Real.sinh lam ^ 2 ≤ 9 * lam ^ 2 :=
      (pow_le_pow_left₀ hsinh_lam_pos.le hsinh_lam_le 2).trans_eq (by ring)
    rw [hα_eq, show twoDimPatchAlphaConst * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2) =
      twoDimPatchAlphaConst * Real.sinh lam ^ 2 * (1 / ((n : ℝ) * q ^ 2)) by ring]
    exact (mul_le_mul (mul_le_mul twoDimPatchAlphaConst_le_one hsinh_sq (sq_nonneg _) zero_le_one)
      hnq2_le_inv (by positivity) (by positivity)).trans_eq
      (by rw [moderateMuSampleConst_def]; ring)
  have hα_le_lam20 : α ≤ lam / 20 := by nlinarith only [hα_sq_le_lam, hα_pos, hlam_pos]
  have hαq : α ^ 2 ≤ q := by
    have hsinh_le1 : Real.sinh lam ^ 2 ≤ 1 := by
      nlinarith only [hsinh_lam_pos, hsinh_lam_le, hlam_le]
    rw [hα_eq, show twoDimPatchAlphaConst * Real.sinh lam ^ 2 / ((n : ℝ) * q ^ 2) =
      twoDimPatchAlphaConst * Real.sinh lam ^ 2 * (1 / ((n : ℝ) * q ^ 2)) by ring]
    exact (mul_le_mul (mul_le_mul twoDimPatchAlphaConst_le_one hsinh_le1 (sq_nonneg _) zero_le_one)
      hnq2_le (by positivity) (by positivity)).trans
      (by rw [moderateMuSampleConst_def]; linarith only [hq_pos])
  have hα_tanh : α ≤ Real.tanh lam / 2 := by
    have htanh_pos : 0 < Real.tanh lam := by simpa using Real.tanh_lt_tanh_iff.mpr hlam_pos
    have hcosh_sq : 4 * Real.cosh lam ^ 2 ≤ 16 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos lam).le hcosh_lam 2)
        (by norm_num)).trans_eq (by norm_num)
    have hsq : α ^ 2 ≤ (Real.tanh lam / 2) ^ 2 := by
      rw [show (Real.tanh lam / 2) ^ 2 = Real.sinh lam ^ 2 / (4 * Real.cosh lam ^ 2) by
        rw [Real.tanh_eq_sinh_div_cosh]; ring, hα_eq, div_eq_mul_inv, ← one_div]
      refine le_trans (b := Real.sinh lam ^ 2 / 16) ?_
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [Real.cosh_pos lam]) hcosh_sq)
      refine (mul_le_mul (mul_le_mul_of_nonneg_right twoDimPatchAlphaConst_le_one (sq_nonneg _))
        hnq2_le_inv (by positivity) (by positivity)).trans ?_
      rw [moderateMuSampleConst_def]; linarith only [sq_nonneg (Real.sinh lam)]
    nlinarith only [hsq, hα_pos, htanh_pos]
  have hcurv : Real.sinh (2 * α) / Real.sinh (2 * lam) ≤ 1 - 2 * μ := by
    have hα_le1 : α ≤ 1 := by nlinarith only [hαq, hq.2, hα_pos]
    have hsinh2α : Real.sinh (2 * α) ≤ 6 * α := by
      simpa only [← mul_assoc, (by norm_num : (3 : ℝ) * 2 = 6)] using
        sinh_le_three_mul_of_le_two (by positivity : 0 ≤ 2 * α) (by linarith only [hα_le1])
    have hsinh2lam : 2 * lam ≤ Real.sinh (2 * lam) := self_le_sinh_of_nonneg (by positivity)
    have hrat : Real.sinh (2 * α) / Real.sinh (2 * lam) ≤ 1 / 3 :=
      (div_le_iff₀ (Real.sinh_pos_iff.mpr (by positivity))).mpr
        (by linarith only [hsinh2α, hα_le_lam20, hsinh2lam, hlam_pos])
    linarith only [hrat, hμ.2]
  have hball : 8 * (lam ^ 2 + α ^ 2) ≤ R ^ 2 := by
    have hh_R3 : h ≤ R / 3 := (min_le_left (R * μ) 1).trans (by nlinarith only [hR_pos, hμ.2])
    have hh_sq : h ^ 2 ≤ R ^ 2 / 9 := (pow_le_pow_left₀ hh_pos.le hh_R3 2).trans_eq (by ring)
    have hlam_sq : lam ^ 2 = h ^ 2 / 64 := by dsimp [lam]; ring
    have hα_le_lam_sq : α ^ 2 ≤ lam ^ 2 := hα_sq_le_lam.trans (by nlinarith only [sq_nonneg lam])
    linarith only [hh_sq, hlam_sq, hα_le_lam_sq, sq_nonneg R]
  have hlam_sinh_sq : h ^ 2 / 64 ≤ Real.sinh lam ^ 2 :=
    (show h ^ 2 / 64 = lam ^ 2 by dsimp [lam]; ring).trans_le
      (pow_le_pow_left₀ hlam_pos.le hsinh_lam_ge 2)
  refine le_trans ?_ (twoDimPatch_minimaxRiskHomog_ge hR_pos.le hlam_pos hα_pos hq hαq hα_tanh
    hcurv hball hα_eq)
  rw [show (twoDimPatchRiskConst / 64) * h ^ 2 = twoDimPatchRiskConst * (h ^ 2 / 64) by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlam_sinh_sq twoDimPatchRiskConst_pos.le) (by positivity)

/-- Baseline Assouad consequence in the moderate-curvature regime. -/
theorem moderateMu_baseline_bound {n : ℕ} {R μ q : ℝ}
    (hμ : μ ∈ Set.Ioc muCrit (1 / 3)) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hRμ : Real.sqrt q < R * μ) (hn : moderateMuSampleConst / q ^ 3 ≤ (n : ℝ)) :
    baselineAssouadConst / ((n : ℝ) * q * μ ^ 2) ≤ minimaxRiskHomog n R μ q := by
  obtain ⟨hμ_pos, hR_pos, hn_pos⟩ := moderateMu_pos_params hμ hq hRμ hn
  have hq_pos : 0 < q := hq.1
  have hbase := baselineAssouad_minimaxRiskHomog_ge
    (Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)) hR_pos ⟨hμ_pos, hμ.2⟩ hq
  have hq_lt_Rμ_sq : q < R ^ 2 * μ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hRμ (Real.sqrt_nonneg q) two_ne_zero
    rwa [Real.sq_sqrt hq_pos.le, mul_pow] at hsq
  have hnq_le : 1 / ((n : ℝ) * q) ≤ q := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (pow_pos hq_pos 3)).mp hn
    have hq3_le_q2 : q ^ 3 ≤ q ^ 2 := by nlinarith only [hq_pos, hq.2, sq_nonneg q]
    rw [moderateMuSampleConst_def] at hmul; nlinarith only [hmul, hq3_le_q2, hn_pos]
  have h1_le_R2 : 1 / ((n : ℝ) * q * μ ^ 2) ≤ R ^ 2 :=
    (show 1 / ((n : ℝ) * q * μ ^ 2) = (1 / ((n : ℝ) * q)) / μ ^ 2 by ring).trans_le <|
      (div_le_div_of_nonneg_right hnq_le (sq_nonneg μ)).trans
        ((div_le_iff₀ (sq_pos_of_pos hμ_pos)).mpr hq_lt_Rμ_sq.le)
  have h1_le_exp : 1 / ((n : ℝ) * q * μ ^ 2) ≤ Real.exp (R / 4) / ((n : ℝ) * q * μ ^ 2) :=
    div_le_div_of_nonneg_right (Real.one_le_exp (by positivity)) (by positivity)
  refine le_trans ?_ hbase
  rw [div_eq_mul_one_div baselineAssouadConst]
  exact mul_le_mul_of_nonneg_left (le_min h1_le_R2 h1_le_exp) baselineAssouadConst_pos.le

/-- Moderate-curvature minimax risk lower bound. -/
theorem moderateMu_minimaxRiskHomog_ge {n : ℕ} {R μ q : ℝ}
    (hμ : μ ∈ Set.Ioc muCrit (1 / 3)) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hRμ : Real.sqrt q < R * μ) (hn : moderateMuSampleConst / q ^ 3 ≤ (n : ℝ)) :
    (moderateMuRiskConst0 / ((n : ℝ) * q * μ ^ 2)) *
      Real.exp ((moderateMuRiskConst1 / μ) *
        Real.log (1 + (1 - q) / q * min (R ^ 2 * μ ^ 2) 1)) ≤
      minimaxRiskHomog n R μ q := by
  obtain ⟨hμ_pos, _, hn_pos⟩ := moderateMu_pos_params hμ hq hRμ hn
  have hq_pos : 0 < q := hq.1
  have hpatch := moderateMu_twoDimPatch_bound hμ hq hRμ hn
  have hbase := moderateMu_baseline_bound hμ hq hRμ hn
  set h : ℝ := min (R * μ) 1
  have hRμ_pos : 0 < R * μ := (Real.sqrt_pos.mpr hq_pos).trans hRμ
  have hh_sq_eq : h ^ 2 = min (R ^ 2 * μ ^ 2) 1 := by
    dsimp [h]; rcases le_total (R * μ) 1 with hle | hle
    · rw [min_eq_left hle, min_eq_left (by nlinarith only [hRμ_pos, hle] : R ^ 2 * μ ^ 2 ≤ 1)]; ring
    · rw [min_eq_right hle, min_eq_right (by nlinarith only [hle] : 1 ≤ R ^ 2 * μ ^ 2), one_pow]
  set y : ℝ := (1 - q) / q * min (R ^ 2 * μ ^ 2) 1
  have hy_nn : 0 ≤ y :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hq.2) hq_pos.le) (by rw [← hh_sq_eq]; positivity)
  have hη_le_one : moderateMuRiskConst1 / μ ≤ 1 :=
    (div_le_one hμ_pos).mpr (moderateMuRiskConst1_lt_muCrit.trans hμ.1).le
  have hexp_le : Real.exp ((moderateMuRiskConst1 / μ) * Real.log (1 + y)) ≤ 1 + y :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη_le_one
      (Real.log_nonneg (by linarith only [hy_nn])))).trans_eq
      (by rw [one_mul, Real.exp_log (by linarith only [hy_nn])])
  have hsum_le : (1 / ((n : ℝ) * q * μ ^ 2)) * (1 + y) ≤
      1 / ((n : ℝ) * q * μ ^ 2) + h ^ 2 / ((n : ℝ) * q ^ 2 * muCrit ^ 2) := by
    rw [mul_add, mul_one]; refine add_le_add le_rfl ?_
    rw [show (1 / ((n : ℝ) * q * μ ^ 2)) * y = ((1 - q) * h ^ 2) / ((n : ℝ) * q ^ 2 * μ ^ 2) by
      dsimp [y]; rw [← hh_sq_eq]; field_simp [hn_pos.ne', hq_pos.ne', hμ_pos.ne']]
    have hnum : (1 - q) * h ^ 2 ≤ h ^ 2 := by nlinarith only [hq_pos, sq_nonneg h]
    have hden : (n : ℝ) * q ^ 2 * muCrit ^ 2 ≤ (n : ℝ) * q ^ 2 * μ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ muCrit_pos.le hμ.1.le 2) (by positivity)
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg h) (by positivity [muCrit_pos]) hden)
  have hc0_base : moderateMuRiskConst0 * (1 / ((n : ℝ) * q * μ ^ 2)) ≤
      (1 / 2) * minimaxRiskHomog n R μ q := by
    have hc0_le : moderateMuRiskConst0 ≤ (1 / 2) * baselineAssouadConst := by
      rw [moderateMuRiskConst0_def]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    exact (mul_le_mul_of_nonneg_right hc0_le (by positivity)).trans
      (by simpa [div_eq_mul_inv, mul_assoc] using
        mul_le_mul_of_nonneg_left hbase (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hc0_patch : moderateMuRiskConst0 * (h ^ 2 / ((n : ℝ) * q ^ 2 * muCrit ^ 2)) ≤
      (1 / 2) * minimaxRiskHomog n R μ q := by
    have hc0_le : moderateMuRiskConst0 ≤ (1 / 2) * (twoDimPatchRiskConst * muCrit ^ 2 / 64) := by
      rw [moderateMuRiskConst0_def]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    exact (mul_le_mul_of_nonneg_right hc0_le (by positivity)).trans <|
      (show ((1 / 2) * (twoDimPatchRiskConst * muCrit ^ 2 / 64)) *
          (h ^ 2 / ((n : ℝ) * q ^ 2 * muCrit ^ 2)) =
          (1 / 2) * ((twoDimPatchRiskConst / 64) * h ^ 2 / ((n : ℝ) * q ^ 2)) by
        field_simp [hn_pos.ne', hq_pos.ne', muCrit_pos.ne']).trans_le
      (mul_le_mul_of_nonneg_left hpatch (by norm_num))
  have hstep1 : (moderateMuRiskConst0 / ((n : ℝ) * q * μ ^ 2)) *
      Real.exp ((moderateMuRiskConst1 / μ) * Real.log (1 + y)) ≤
      moderateMuRiskConst0 * ((1 / ((n : ℝ) * q * μ ^ 2)) * (1 + y)) := by
    rw [show moderateMuRiskConst0 / ((n : ℝ) * q * μ ^ 2) *
        Real.exp ((moderateMuRiskConst1 / μ) * Real.log (1 + y)) =
      moderateMuRiskConst0 * ((1 / ((n : ℝ) * q * μ ^ 2)) *
        Real.exp ((moderateMuRiskConst1 / μ) * Real.log (1 + y))) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)) moderateMuRiskConst0_pos.le
  have hstep2 := hstep1.trans (mul_le_mul_of_nonneg_left hsum_le moderateMuRiskConst0_pos.le)
  rw [mul_add] at hstep2; linarith only [hstep2, hc0_base, hc0_patch]

/-- Existential moderate-curvature minimax risk lower bound. -/
theorem exists_moderate_mu_lower_bound :
    ∃ C > 0, ∃ c₀ > 0, ∃ c₁ > 0, ∀ {n : ℕ} {R μ q : ℝ},
      μ ∈ Set.Ioc muCrit (1 / 3) → q ∈ Set.Ioc (0 : ℝ) 1 →
      Real.sqrt q < R * μ → C / q ^ 3 ≤ (n : ℝ) →
      (c₀ / ((n : ℝ) * q * μ ^ 2)) *
        Real.exp ((c₁ / μ) *
          Real.log (1 + (1 - q) / q * min (R ^ 2 * μ ^ 2) 1)) ≤
        minimaxRiskHomog n R μ q :=
  ⟨moderateMuSampleConst, moderateMuSampleConst_pos,
    moderateMuRiskConst0, moderateMuRiskConst0_pos,
    moderateMuRiskConst1, moderateMuRiskConst1_pos,
    fun hμ hq hRμ hn ↦ moderateMu_minimaxRiskHomog_ge hμ hq hRμ hn⟩

end ModerateCurvature

end Papers.arxiv_2610_07292
