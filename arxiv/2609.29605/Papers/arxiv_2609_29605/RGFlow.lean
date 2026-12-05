module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import Papers.arxiv_2609_29605.ConsistencyBase
public import Papers.arxiv_2609_29605.RegularitySmooth
public import TauCeti.Geometry.Manifold.Flow.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# The Summed Beta Function as a Vector Field: Renormalisation-Group Flow (`arXiv:2609.29605v1`)

Formalization of Section 10 (`\label{sec:flow}`) of Puyu Zeng, *"A summation rule for the
four-coupling beta function of four-dimensional nonplanar Euclidean scalar $\varphi^{4}$ theory
under factorial coefficient bounds, and a domain on which the summed beta function is well
defined"* (`arXiv:2609.29605v1`), proved under standard Lean axioms:

- **Vector beta field and constants**: `IsAdmissibleBetaVec`, `homogPartVec`, `summationRuleVec`,
  `fieldConstK4`, `fieldLipschitzConst`, `coneNoZeroConst`.
- **Regularity and operator-norm bounds (`\label{prop:field}`)**: `summationRuleVec_contDiff`,
  `summationRuleVec_analyticOnNhd`, `fderiv_summationRuleVec_zero`, `norm_summationRuleVec_le`,
  `norm_fderiv_summationRuleVec_le`, `norm_summationRuleVec_sub_le_of_norm_le`,
  `rgField_regularity_and_bounds`.
- **Well-posedness and smooth dependence of the summed RG flow (`\label{cor:flow}`)**:
  `rgFlow_trajectory_contDiffOn`, `rgFlow_eq_zero_of_zero`, `rgFlow_ne_zero_of_ne_zero`,
  `rgFlowDomain_isOpen`, `rgFlowOf_contDiffOn`, `rgFlowOf_contDiffOn_initial`,
  `rgFlowOf_hasDerivAt`, `rgFlowOf_origin`, `rgFlow_wellPosed`.
- **One-loop confinement and perturbative RG time (`\label{cor:confine}`)**:
  `rgFlow_inv_norm_sub_le`, `rgFlow_one_loop_confinement`, `thetaKBall_subset_domain`,
  `rgFlow_stays_in_domain`, `rgFlow_landau_interval_subset_flowDomain`,
  `rgFlowOf_stays_in_domain_on_Ioo`, `tendsto_perturbativeRGTime_atTop`.
- **Absence of nontrivial fixed points on one-loop-dominated cones (`\label{cor:nozero}`)**:
  `no_fixed_point_on_cone_of_remainder`, `norm_summationRuleVec_sub_homogPartVec_two_le`,
  `rgFlow_no_fixed_point_on_cone`, `rgFlow_no_fixed_point_on_cone_sInf`.
- **Non-amplification of nonperturbative ambiguity (`\label{cor:amplify}`)**:
  `rgFlow_non_amplification`, `rgFlow_amplification_factor_le`,
  `norm_summationRuleVec_sub_param_indep_le`, `rgFlow_param_indep_non_amplification`.
-/

public section

open Filter Finset Manifold Metric Set Topology
open scoped ContDiff Interval Manifold NNReal

namespace Papers.arxiv_2609_29605

/-! ### Vector Beta Field Definitions and Constants -/

section VectorDefs

/-- Componentwise factorial admissibility $|\beta_i(\mathbf{m})| \le (|\mathbf{m}| - 1)! \,
C^{|\mathbf{m}| - 1}$ ($|\mathbf{m}| \ge 2$) for a four-component formal beta-function family
$\mathbf{B} = (B_1, \dots, B_4)$. -/
def IsAdmissibleBetaVec (C : ℝ) (B : Fin 4 → MultiIndex 4 → ℝ) : Prop :=
  ∀ i : Fin 4, IsAdmissibleCoeff C (B i)

/-- Definitional unfolding of `IsAdmissibleBetaVec`. -/
theorem isAdmissibleBetaVec_def (C : ℝ) (B : Fin 4 → MultiIndex 4 → ℝ) :
    IsAdmissibleBetaVec C B ↔ ∀ i : Fin 4, IsAdmissibleCoeff C (B i) := by rfl

@[simp, grind =]
theorem isAdmissibleBetaVec_iff (C : ℝ) (B : Fin 4 → MultiIndex 4 → ℝ) :
    IsAdmissibleBetaVec C B ↔ ∀ i : Fin 4, IsAdmissibleCoeff C (B i) := by rfl

/-- The zero four-component coefficient family satisfies `IsAdmissibleBetaVec C 0` for $C \ge 0$. -/
theorem isAdmissibleBetaVec_zero {C : ℝ} (hC : 0 ≤ C) : IsAdmissibleBetaVec C 0 :=
  fun _ ↦ isAdmissibleCoeff_zero hC

/-- Negating a four-component coefficient family preserves `IsAdmissibleBetaVec C`. -/
theorem isAdmissibleBetaVec_neg {C : ℝ} {B : Fin 4 → MultiIndex 4 → ℝ}
    (hB : IsAdmissibleBetaVec C B) : IsAdmissibleBetaVec C (-B) := fun i m hm ↦ by
  simpa only [Pi.neg_apply, abs_neg] using hB i m hm

/-- Monotonicity of `IsAdmissibleBetaVec` in the factorial growth constant $C \ge 0$. -/
theorem isAdmissibleBetaVec_mono {C C' : ℝ} (hC : 0 ≤ C) (hCC' : C ≤ C')
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) : IsAdmissibleBetaVec C' B :=
  fun i ↦ isAdmissibleCoeff_mono hC hCC' (hB i)

/-- Componentwise degree-$p$ homogeneous polynomial part $\mathbf{b}_p(\mathbf{c}) =
(b_{p,1}(\mathbf{c}), \dots, b_{p,4}(\mathbf{c}))$ on $\mathbb{R}^4$. -/
def homogPartVec (B : Fin 4 → MultiIndex 4 → ℝ) (p : ℕ) (c : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ homogPartReal (B i) p c

/-- Definitional unfolding of `homogPartVec`. -/
theorem homogPartVec_def (B : Fin 4 → MultiIndex 4 → ℝ) (p : ℕ) :
    homogPartVec B p = fun c i ↦ homogPartReal (B i) p c := by rfl

@[simp, grind =]
theorem homogPartVec_apply (B : Fin 4 → MultiIndex 4 → ℝ) (p : ℕ) (c : Fin 4 → ℝ) (i : Fin 4) :
    homogPartVec B p c i = homogPartReal (B i) p c := by rfl

/-- Evaluation of `homogPartVec B p` at $0 \in \mathbb{R}^4$ for positive degree $p > 0$. -/
theorem homogPartVec_zero (B : Fin 4 → MultiIndex 4 → ℝ) {p : ℕ} (hp : 0 < p) :
    homogPartVec B p 0 = 0 := by ext i; exact homogPartReal_zero_of_pos (B i) hp

/-- Scalar homogeneity $\mathbf{b}_p(s \mathbf{c}) = s^p \mathbf{b}_p(\mathbf{c})$. -/
theorem homogPartVec_smul (B : Fin 4 → MultiIndex 4 → ℝ) (p : ℕ) (s : ℝ) (c : Fin 4 → ℝ) :
    homogPartVec B p (s • c) = s ^ p • homogPartVec B p c := by ext i; simp [homogPartReal_smul]

/-- Sup-norm homogeneity $\|\mathbf{b}_p(s \mathbf{c})\|_\infty =
|s|^p \|\mathbf{b}_p(\mathbf{c})\|_\infty$. -/
theorem norm_homogPartVec_smul (B : Fin 4 → MultiIndex 4 → ℝ) (p : ℕ) (s : ℝ) (c : Fin 4 → ℝ) :
    ‖homogPartVec B p (s • c)‖ = |s| ^ p * ‖homogPartVec B p c‖ := by
  rw [homogPartVec_smul, norm_smul, Real.norm_eq_abs, abs_pow]

/-- Smoothness ($C^n$) of `homogPartVec B p` on $\mathbb{R}^4$. -/
@[fun_prop]
theorem contDiff_homogPartVec (B : Fin 4 → MultiIndex 4 → ℝ) (p : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (homogPartVec B p) :=
  contDiff_pi.mpr fun i ↦ contDiff_homogPartReal (B i) p

/-- Componentwise cut Borel--Laplace summation rule $\mathcal{S}\mathbf{B}(\mathbf{c}) =
(\mathcal{S}B_1(\mathbf{c}), \dots, \mathcal{S}B_4(\mathbf{c}))$ on $\mathbb{R}^4$. -/
noncomputable def summationRuleVec (C : ℝ) (k : ℕ) (θ : ℝ)
    (B : Fin 4 → MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ summationRule C k θ (B i) c

/-- Definitional unfolding of `summationRuleVec`. -/
theorem summationRuleVec_def (C : ℝ) (k : ℕ) (θ : ℝ) (B : Fin 4 → MultiIndex 4 → ℝ) :
    summationRuleVec C k θ B = fun c i ↦ summationRule C k θ (B i) c := by rfl

@[simp, grind =]
theorem summationRuleVec_apply (C : ℝ) (k : ℕ) (θ : ℝ)
    (B : Fin 4 → MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) (i : Fin 4) :
    summationRuleVec C k θ B c i = summationRule C k θ (B i) c := by rfl

@[simp, grind =]
theorem summationRuleVec_zero (C : ℝ) (k : ℕ) (θ : ℝ) (B : Fin 4 → MultiIndex 4 → ℝ) :
    summationRuleVec C k θ B 0 = 0 := by ext i; simp

/-- Scalar homogeneity of `summationRuleVec` in the coefficient family $\mathbf{B}$. -/
theorem summationRuleVec_smul_uncond (C : ℝ) (k : ℕ) (θ a : ℝ)
    (B : Fin 4 → MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) :
    summationRuleVec C k θ (a • B) c = a • summationRuleVec C k θ B c := by
  ext i; exact summationRule_smul_uncond C k θ a (B i) c

/-- Negation covariance $\mathcal{S}(-\mathbf{B})(\mathbf{c}) =
-\mathcal{S}\mathbf{B}(\mathbf{c})$. -/
theorem summationRuleVec_neg (C : ℝ) (k : ℕ) (θ : ℝ)
    (B : Fin 4 → MultiIndex 4 → ℝ) (c : Fin 4 → ℝ) :
    summationRuleVec C k θ (-B) c = -summationRuleVec C k θ B c := by
  have hneg : (-B : Fin 4 → MultiIndex 4 → ℝ) = (-1 : ℝ) • B := by ext i m; simp
  rw [hneg, summationRuleVec_smul_uncond, neg_one_smul]

/-- Complex-polydisc supremum constant
$K_4 = 10 \Lambda(\vartheta^*) \left(\frac{33}{32 \kappa_0}\right)^2 +
\frac{33}{32} \cdot \frac{20 \Lambda(\vartheta^*) \vartheta^*}{\kappa_0 \kappa_1}$
for the summed beta vector field. -/
noncomputable def fieldConstK4 (p : AdmissibleParams) : ℝ :=
  10 * lambdaMajorant p.thetaStar * (33 / (32 * kappaZero)) ^ 2 +
    (33 / 32) * (20 * lambdaMajorant p.thetaStar * p.thetaStar / (kappaZero * kappaOne p.k p.θ))

/-- Definitional unfolding of `fieldConstK4`. -/
theorem fieldConstK4_def (p : AdmissibleParams) :
    fieldConstK4 p =
      10 * lambdaMajorant p.thetaStar * (33 / (32 * kappaZero)) ^ 2 +
        (33 / 32) * (20 * lambdaMajorant p.thetaStar * p.thetaStar /
          (kappaZero * kappaOne p.k p.θ)) := by rfl

/-- Strict positivity of `fieldConstK4 p` for admissible parameters `p`. -/
theorem fieldConstK4_pos (p : AdmissibleParams) : 0 < fieldConstK4 p := by
  rw [fieldConstK4_def]
  have hθs : 0 < p.thetaStar := p.hθ₀.trans_le p.theta_le_thetaStar
  have := lambdaMajorant_pos hθs.le p.thetaStar_lt_one
  have := kappaZero_pos; have := kappaOne_pos p.k p.hθ₀
  positivity

/-- Operator-norm derivative constant $L(k, \vartheta) = 256 \, k \, K_4$ for the summed beta
vector field. -/
noncomputable def fieldLipschitzConst (p : AdmissibleParams) : ℝ :=
  256 * (p.k : ℝ) * fieldConstK4 p

/-- Definitional unfolding of `fieldLipschitzConst`. -/
theorem fieldLipschitzConst_def (p : AdmissibleParams) :
    fieldLipschitzConst p = 256 * (p.k : ℝ) * fieldConstK4 p := by rfl

/-- Strict positivity of `fieldLipschitzConst p` for admissible parameters `p`. -/
theorem fieldLipschitzConst_pos (p : AdmissibleParams) : 0 < fieldLipschitzConst p := by
  rw [fieldLipschitzConst_def]
  have : (0 : ℝ) < p.k := Nat.cast_pos.mpr p.hk
  have := fieldConstK4_pos p
  positivity

end VectorDefs

/-! ### Regularity and Bounds of the Summed Vector Field (`prop:field`) -/

section FieldRegularityAndBounds

/-- Global $C^\infty$ smoothness of `summationRuleVec C p.k p.θ B` on $\mathbb{R}^4$. -/
theorem summationRuleVec_contDiff (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) :
    ContDiff ℝ (⊤ : ℕ∞) (summationRuleVec C p.k p.θ B) :=
  contDiff_pi.mpr fun i ↦ summationRule_contDiff p hC (hB i)

/-- Real-analyticity of `summationRuleVec C p.k p.θ B` on $\mathbb{R}^4 \setminus \{0\}$. -/
theorem summationRuleVec_analyticOnNhd (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) :
    AnalyticOnNhd ℝ (summationRuleVec C p.k p.θ B) ({(0 : Fin 4 → ℝ)}ᶜ) :=
  analyticOnNhd_pi_iff.mpr fun i ↦ summationRule_analyticOnNhd p hC (hB i)

/-- Vanishing of the Fréchet differential $D(\mathcal{S}\mathbf{B})(0) = 0$ at the origin. -/
theorem fderiv_summationRuleVec_zero (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) :
    fderiv ℝ (summationRuleVec C p.k p.θ B) 0 = 0 := by
  have hdiff : ∀ i : Fin 4, DifferentiableAt ℝ (summationRule C p.k p.θ (B i)) 0 :=
    fun i ↦ (summationRule_contDiff p hC (hB i)).differentiable (by simp) 0
  rw [summationRuleVec_def, fderiv_pi hdiff]
  ext v i
  simp [fderiv_summationRule_zero p hC (hB i)]

/-- Global quadratic sup-norm bound
$\|\mathcal{S}\mathbf{B}(\mathbf{c})\|_\infty \le 10 \Lambda(\vartheta) C \|\mathbf{c}\|_\infty^2$
for all $\mathbf{c} \in \mathbb{R}^4$. -/
theorem norm_summationRuleVec_le (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) (c : Fin 4 → ℝ) :
    ‖summationRuleVec C p.k p.θ B c‖ ≤ 10 * lambdaMajorant p.θ * C * ‖c‖ ^ 2 := by
  have hlam : 0 ≤ lambdaMajorant p.θ := lambdaMajorant_nonneg p.hθ₀.le p.hθ₁
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [summationRuleVec_apply, Real.norm_eq_abs]
  exact abs_summationRule_le hC p.hk p.hθ₀ p.hθ₁ (hB i) c

private lemma re_complexCutHeight_ge_kappaOne_div (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc p.k c₀) :
    kappaOne p.k p.θ / (C * ‖c₀‖) ≤ (complexCutHeight C p.k p.θ z).re := by
  have hk_pos : (0 : ℝ) < p.k := Nat.cast_pos.mpr p.hk
  have hk1 : (1 : ℝ) ≤ p.k := Nat.one_le_cast.mpr p.hk
  have hexp_le : -(1 : ℝ) / 2 ≤ -(1 : ℝ) / (2 * (p.k : ℝ)) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hpow2 : (1 : ℝ) / Real.sqrt 2 ≤ (2 : ℝ) ^ (-(1 : ℝ) / (2 * (p.k : ℝ))) := by
    have hsqrt : (1 : ℝ) / Real.sqrt 2 = (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, one_div, neg_div, Real.rpow_neg (by norm_num)]
    rw [hsqrt]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  rw [kappaOne_admissible_eq]
  calc
    kappaZero * p.thetaK / Real.sqrt 2 / (C * ‖c₀‖)
        = kappaZero * ((1 / Real.sqrt 2) * (p.thetaK / (C * ‖c₀‖))) := by ring
    _ ≤ kappaZero * ((2 : ℝ) ^ (-(1 : ℝ) / (2 * (p.k : ℝ))) * cutHeight C p.k p.θ c₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hpow2 (cutHeight_ge_admissible_thetaK_div hC p hc₀)
        (by have := p.thetaK_pos; positivity) (Real.rpow_nonneg (by norm_num) _)) kappaZero_pos.le
    _ ≤ kappaZero * ‖complexCutHeight C p.k p.θ z‖ :=
      mul_le_mul_of_nonneg_left
        (norm_complexCutHeight_bounds hC p.hk p.hθ₀.le hc₀ hz).1 kappaZero_pos.le
    _ ≤ (complexCutHeight C p.k p.θ z).re :=
      kappaZero_mul_norm_le_re_complexCutHeight hC p.hk p.hθ₀.le hc₀ hz

private lemma norm_complexSummationRule_le_fieldConstK4 (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0)
    {z : Fin 4 → ℂ} (hz : z ∈ complexPolydisc p.k c₀) :
    ‖complexSummationRule C p.k p.θ β z‖ ≤ fieldConstK4 p * C * ‖c₀‖ ^ 2 := by
  set t₀ : ℝ := ‖c₀‖
  have ht₀ : 0 < t₀ := norm_pos_iff.mpr hc₀
  have hκ₀ : 0 < kappaZero := kappaZero_pos
  have hκ₁ : 0 < kappaOne p.k p.θ := kappaOne_pos p.k p.hθ₀
  have hθs_pos : 0 < p.thetaStar := p.hθ₀.trans_le p.theta_le_thetaStar
  have hlam : 0 ≤ lambdaMajorant p.thetaStar := lambdaMajorant_nonneg hθs_pos.le p.thetaStar_lt_one
  have hre_ge : kappaOne p.k p.θ / (C * t₀) ≤ (complexCutHeight C p.k p.θ z).re :=
    re_complexCutHeight_ge_kappaOne_div p hC hc₀ hz
  have hre_pos : 0 < (complexCutHeight C p.k p.θ z).re :=
    (div_pos hκ₁ (mul_pos hC ht₀)).trans_le hre_ge
  have hcx := complex_master_error_bound p hC hβ hc₀ hz (le_rfl : 1 ≤ 1) (by push_cast; linarith)
  rw [Finset.Icc_eq_empty_of_lt (by decide : 1 < 2), Finset.sum_empty, sub_zero] at hcx
  have hz_norm : ‖z‖ ≤ (33 / 32) * t₀ :=
    (norm_le_of_mem_complexPolydisc hz).trans
      (mul_le_mul_of_nonneg_right (one_add_deltaK_le p.hk) ht₀.le)
  have hterm1 : (lambdaMajorant p.thetaStar / C) * (Nat.choose (1 + 4) 3 : ℝ) *
      ((1 : ℕ).factorial : ℝ) * (C * ‖z‖ / kappaZero) ^ (1 + 1) ≤
      10 * lambdaMajorant p.thetaStar * (33 / (32 * kappaZero)) ^ 2 * C * t₀ ^ 2 := by
    have hbase : C * ‖z‖ / kappaZero ≤ (33 / (32 * kappaZero)) * (C * t₀) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz_norm hC.le) hκ₀.le).trans_eq
        (by ring)
    have hpow : (C * ‖z‖ / kappaZero) ^ 2 ≤ ((33 / (32 * kappaZero)) * (C * t₀)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    have h53 : (Nat.choose 5 3 : ℝ) = 10 := by norm_cast
    rw [show 1 + 4 = 5 from rfl, h53, Nat.factorial_one, Nat.cast_one, mul_one,
      show 1 + 1 = 2 from rfl]
    calc
      (lambdaMajorant p.thetaStar / C) * 10 * (C * ‖z‖ / kappaZero) ^ 2
          ≤ (lambdaMajorant p.thetaStar / C) * 10 *
              ((33 / (32 * kappaZero)) * (C * t₀)) ^ 2 := by gcongr
      _ = 10 * lambdaMajorant p.thetaStar * (33 / (32 * kappaZero)) ^ 2 * C * t₀ ^ 2 := by
          field_simp [hC.ne']
  have hexp : Real.exp (-(complexCutHeight C p.k p.θ z).re) ≤ C * t₀ / kappaOne p.k p.θ := by
    set y : ℝ := C * t₀ / kappaOne p.k p.θ
    have hy : 0 < y := by positivity
    have hy_eq : -1 / y = -(kappaOne p.k p.θ / (C * t₀)) := by
      dsimp [y]; field_simp [hκ₁.ne', hC.ne', ht₀.ne']
    have he1 : Real.exp (-(complexCutHeight C p.k p.θ z).re) ≤ Real.exp (-1 / y) := by
      rw [hy_eq]; exact Real.exp_le_exp.mpr (neg_le_neg hre_ge)
    simpa [y] using he1.trans (exp_neg_inv_le_factorial_mul_pow hy le_rfl)
  have hterm2 : (20 * lambdaMajorant p.thetaStar * p.thetaStar / kappaZero) * ‖z‖ *
      Real.exp (-(complexCutHeight C p.k p.θ z).re) ≤
      (33 / 32) * (20 * lambdaMajorant p.thetaStar * p.thetaStar /
        (kappaZero * kappaOne p.k p.θ)) * C * t₀ ^ 2 := by
    calc
      (20 * lambdaMajorant p.thetaStar * p.thetaStar / kappaZero) * ‖z‖ *
          Real.exp (-(complexCutHeight C p.k p.θ z).re)
          ≤ (20 * lambdaMajorant p.thetaStar * p.thetaStar / kappaZero) * ((33 / 32) * t₀) *
              (C * t₀ / kappaOne p.k p.θ) := by gcongr
      _ = (33 / 32) * (20 * lambdaMajorant p.thetaStar * p.thetaStar /
            (kappaZero * kappaOne p.k p.θ)) * C * t₀ ^ 2 := by
          field_simp [hκ₀.ne', hκ₁.ne']
  refine hcx.trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  rw [fieldConstK4_def]
  ring

private lemma abs_coordDeriv_summationRule_le (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) (j : Fin 4) (c₀ : Fin 4 → ℝ) :
    |fderiv ℝ (summationRule C p.k p.θ β) c₀ (Pi.single j 1)| ≤
      64 * (p.k : ℝ) * fieldConstK4 p * C * ‖c₀‖ := by
  by_cases hc₀ : c₀ = 0
  · subst hc₀
    rw [fderiv_summationRule_zero p hC hβ]
    simp
  · set t₀ : ℝ := ‖c₀‖
    have ht₀ : 0 < t₀ := norm_pos_iff.mpr hc₀
    have hδ : 0 < deltaK p.k := deltaK_pos p.hk
    set r : ℝ := (deltaK p.k / 2) * t₀
    have hr : 0 < r := mul_pos (half_pos hδ) ht₀
    set U : Set (Fin 4 → ℂ) := interior (complexPolydisc p.k c₀)
    have hF_diff : DifferentiableOn ℂ (complexSummationRule C p.k p.θ β) U :=
      differentiableOn_complexSummationRule_interior p hC hβ hc₀
    have hsub : {z : Fin 4 → ℂ | ∀ i, ‖z i - ofRealPi c₀ i‖ ≤ r} ⊆ U := by
      rw [← closedBall_eq_polydisc (ofRealPi c₀) hr.le,
        show U = Metric.ball (ofRealPi c₀) (deltaK p.k * t₀) from
          interior_complexPolydisc p.hk hc₀]
      exact Metric.closedBall_subset_ball (by dsimp [r]; linarith [mul_pos hδ ht₀])
    have hb : ∀ z ∈ {z : Fin 4 → ℂ | ∀ i, ‖z i - ofRealPi c₀ i‖ ≤ r},
        ‖complexSummationRule C p.k p.θ β z‖ ≤ fieldConstK4 p * C * t₀ ^ 2 :=
      fun z hz ↦ norm_complexSummationRule_le_fieldConstK4 p hC hβ hc₀
        ((hsub.trans interior_subset) hz)
    have hFf : ∀ᶠ y in 𝓝 c₀,
        complexSummationRule C p.k p.θ β (ofRealPi y) = (summationRule C p.k p.θ β y : ℂ) :=
      Filter.Eventually.of_forall (complexSummationRule_ofRealPi p hC hβ)
    have hcauchy := cauchy_polydisc_real_ineq isOpen_interior hF_diff hr hsub hb hFf
      (Pi.single j 1)
    have hcd1 : ContDiffAt ℝ (1 : ℕ) (summationRule C p.k p.θ β) c₀ :=
      ((summationRule_contDiff p hC hβ).contDiffAt).of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    have hpd0 : partialDerivVec ℝ (0 : MultiIndex 4) (summationRule C p.k p.θ β) =
        summationRule C p.k p.θ β := funext fun y ↦ partialDerivVec_zero _ y
    have hsing := partialDerivVec_single_add j (0 : MultiIndex 4) (by simpa using hcd1)
    rw [add_zero, hpd0] at hsing
    have hfac1 : MultiIndex.factorial (Pi.single j 1 : MultiIndex 4) = 1 := by
      rw [MultiIndex.factorial_def]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hk_ne : (p.k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := p.hk; omega)
    rw [← hsing, ← Real.norm_eq_abs]
    refine hcauchy.trans_eq ?_
    rw [hfac1, MultiIndex.degree_single, Nat.cast_one, one_mul, pow_one]
    dsimp [r]
    rw [deltaK_def]
    field_simp [hk_ne, ht₀.ne']
    ring

/-- Global linear Fréchet-derivative operator-norm bound
$\|D(\mathcal{S}\mathbf{B})(\mathbf{c})\|_{\infty \to \infty} \le
L(k, \vartheta) \, C \, \|\mathbf{c}\|_\infty$ for all $\mathbf{c} \in \mathbb{R}^4$. -/
theorem norm_fderiv_summationRuleVec_le (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) (c : Fin 4 → ℝ) :
    ‖fderiv ℝ (summationRuleVec C p.k p.θ B) c‖ ≤ fieldLipschitzConst p * C * ‖c‖ := by
  have hL : 0 < fieldLipschitzConst p := fieldLipschitzConst_pos p
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hdiff : ∀ i : Fin 4, DifferentiableAt ℝ (summationRule C p.k p.θ (B i)) c :=
    fun i ↦ (summationRule_contDiff p hC (hB i)).differentiable (by simp) c
  have hK4 : 0 < fieldConstK4 p := fieldConstK4_pos p
  have hk : (0 : ℝ) ≤ p.k := Nat.cast_nonneg p.k
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have hcomp : fderiv ℝ (summationRuleVec C p.k p.θ B) c v i =
      fderiv ℝ (summationRule C p.k p.θ (B i)) c v := by
    rw [summationRuleVec_def, fderiv_pi hdiff]; rfl
  have hexp_v : fderiv ℝ (summationRule C p.k p.θ (B i)) c v =
      ∑ j : Fin 4, fderiv ℝ (summationRule C p.k p.θ (B i)) c (Pi.single j 1) * v j := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hcomp, hexp_v, Real.norm_eq_abs]
  calc
    |∑ j : Fin 4, fderiv ℝ (summationRule C p.k p.θ (B i)) c (Pi.single j 1) * v j|
        ≤ ∑ j : Fin 4, |fderiv ℝ (summationRule C p.k p.θ (B i)) c (Pi.single j 1) * v j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 4, (64 * (p.k : ℝ) * fieldConstK4 p * C * ‖c‖) * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, ← Real.norm_eq_abs (v j)]
          exact mul_le_mul (abs_coordDeriv_summationRule_le p hC (hB i) j c)
            (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
    _ = fieldLipschitzConst p * C * ‖c‖ * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            fieldLipschitzConst_def]
          ring

/-- Mean-value Lipschitz estimate on $\overline{B}_\infty(0, r)$: for $\mathbf{x}, \mathbf{y}$
with $\|\mathbf{x}\|_\infty \le r$ and $\|\mathbf{y}\|_\infty \le r$,
$\|\mathcal{S}\mathbf{B}(\mathbf{x}) - \mathcal{S}\mathbf{B}(\mathbf{y})\|_\infty \le
L(k, \vartheta) \, C \, r \, \|\mathbf{x} - \mathbf{y}\|_\infty$. -/
theorem norm_summationRuleVec_sub_le_of_norm_le (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) {r : ℝ}
    {x y : Fin 4 → ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖summationRuleVec C p.k p.θ B x - summationRuleVec C p.k p.θ B y‖ ≤
      fieldLipschitzConst p * C * r * ‖x - y‖ := by
  have hdiff : ∀ z ∈ Metric.closedBall (0 : Fin 4 → ℝ) r,
      DifferentiableAt ℝ (summationRuleVec C p.k p.θ B) z :=
    fun z _ ↦ (summationRuleVec_contDiff p hC hB).differentiable (by simp) z
  have hbound : ∀ z ∈ Metric.closedBall (0 : Fin 4 → ℝ) r,
      ‖fderiv ℝ (summationRuleVec C p.k p.θ B) z‖ ≤ fieldLipschitzConst p * C * r := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have hLC : 0 ≤ fieldLipschitzConst p * C := mul_nonneg (fieldLipschitzConst_pos p).le hC.le
    exact (norm_fderiv_summationRuleVec_le p hC hB z).trans (mul_le_mul_of_nonneg_left hz hLC)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (convex_closedBall 0 r)
    (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)

/-- Combined vector-field regularity, vanishing at the origin, quadratic growth, and linear
derivative bound for $\mathcal{S}\mathbf{B}$ on $\mathbb{R}^4$. -/
theorem rgField_regularity_and_bounds (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) :
    ContDiff ℝ (⊤ : ℕ∞) (summationRuleVec C p.k p.θ B) ∧
      AnalyticOnNhd ℝ (summationRuleVec C p.k p.θ B) ({(0 : Fin 4 → ℝ)}ᶜ) ∧
      summationRuleVec C p.k p.θ B 0 = 0 ∧
      fderiv ℝ (summationRuleVec C p.k p.θ B) 0 = 0 ∧
      (∀ c : Fin 4 → ℝ,
        ‖summationRuleVec C p.k p.θ B c‖ ≤ 10 * lambdaMajorant p.θ * C * ‖c‖ ^ 2) ∧
      (∀ c : Fin 4 → ℝ,
        ‖fderiv ℝ (summationRuleVec C p.k p.θ B) c‖ ≤ fieldLipschitzConst p * C * ‖c‖) :=
  ⟨summationRuleVec_contDiff p hC hB,
    summationRuleVec_analyticOnNhd p hC hB,
    summationRuleVec_zero C p.k p.θ B,
    fderiv_summationRuleVec_zero p hC hB,
    norm_summationRuleVec_le p hC hB,
    norm_fderiv_summationRuleVec_le p hC hB⟩

end FieldRegularityAndBounds

/-! ### Well-Posedness and Smooth Dependence of the Summed Flow (`cor:flow`) -/

section FlowWellPosed

private lemma cmdiff_summationRuleVec (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) {n : ℕ∞} :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent n
      (fun y : Fin 4 → ℝ ↦
        (⟨y, summationRuleVec C p.k p.θ B y⟩ : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ))) :=
  contMDiff_vectorSpace_iff_contDiff.mpr
    ((summationRuleVec_contDiff p hC hB).of_le (mod_cast (le_top : n ≤ ⊤)))

private lemma contDiffOn_nat_of_hasDerivAt_autonomous {v : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) {s : Set ℝ} (hs : IsOpen s) {c : ℝ → Fin 4 → ℝ}
    (hc : ∀ t ∈ s, HasDerivAt c (v (c t)) t) : ∀ m : ℕ, ContDiffOn ℝ m c s
  | 0 => contDiffOn_zero.mpr fun t ht ↦ (hc t ht).continuousAt.continuousWithinAt
  | m + 1 => by
    have ih := contDiffOn_nat_of_hasDerivAt_autonomous hv hs hc m
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun t ht ↦ (hc t ht).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    have hv_m : ContDiff ℝ m v := hv.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
    exact (hv_m.comp_contDiffOn ih).congr fun t ht ↦ (hc t ht).deriv

/-- Every trajectory $\mathbf{c} : \mathbb{R} \to \mathbb{R}^4$ solving
$\dot{\mathbf{c}}(t) = \mathcal{S}\mathbf{B}(\mathbf{c}(t))$ on an open set $s \subseteq
\mathbb{R}$ is $C^\infty$ on $s$. -/
theorem rgFlow_trajectory_contDiffOn (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {s : Set ℝ} (hs : IsOpen s) {c : ℝ → Fin 4 → ℝ}
    (hc : ∀ t ∈ s, HasDerivAt c (summationRuleVec C p.k p.θ B (c t)) t) :
    ContDiffOn ℝ (⊤ : ℕ∞) c s :=
  contDiffOn_infty.mpr
    (contDiffOn_nat_of_hasDerivAt_autonomous (summationRuleVec_contDiff p hC hB) hs hc)

/-- Uniqueness through the origin: on any open order-connected interval $I \ni 0$, a solution of
$\dot{\mathbf{c}}(t) = \mathcal{S}\mathbf{B}(\mathbf{c}(t))$ satisfying $\mathbf{c}(0) = 0$
vanishes identically on $I$. -/
theorem rgFlow_eq_zero_of_zero (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I)
    {c : ℝ → Fin 4 → ℝ} (hc0 : c 0 = 0)
    (hc : ∀ t ∈ I, HasDerivAt c (summationRuleVec C p.k p.θ B (c t)) t) :
    ∀ t ∈ I, c t = 0 := by
  have hv1 : ContDiffOn ℝ 1 (summationRuleVec C p.k p.θ B) Set.univ :=
    ((summationRuleVec_contDiff p hC hB).of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffOn
  obtain ⟨_, _, -, -, -, -, -, huniq, -, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv1 (Set.mem_univ (0 : Fin 4 → ℝ))
  have hzero_sol : ∀ t ∈ (Set.univ : Set ℝ),
      (0 : Fin 4 → ℝ) ∈ (Set.univ : Set (Fin 4 → ℝ)) ∧
        HasDerivAt (fun _ : ℝ ↦ (0 : Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B 0) t := by
    intro t _
    rw [summationRuleVec_zero]
    exact ⟨Set.mem_univ _, hasDerivAt_const t 0⟩
  have hγ_zero :=
    (huniq Set.univ (fun _ ↦ 0) isOpen_univ ordConnected_univ (Set.mem_univ (0 : ℝ)) rfl
      hzero_sol).2
  have hc_eq := (huniq I c hI_open hI_ord h0I hc0 fun t ht ↦ ⟨Set.mem_univ _, hc t ht⟩).2
  intro t ht
  exact (hc_eq ht).trans (hγ_zero (Set.mem_univ t)).symm

/-- Nonvanishing of nontrivial trajectories: if $\mathbf{c}(0) \neq 0$, then a solution of
$\dot{\mathbf{c}}(t) = \mathcal{S}\mathbf{B}(\mathbf{c}(t))$ on an open order-connected interval
$I \ni 0$ satisfies $\mathbf{c}(t) \neq 0$ for every $t \in I$. -/
theorem rgFlow_ne_zero_of_ne_zero (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I)
    {c : ℝ → Fin 4 → ℝ} (hc0 : c 0 ≠ 0)
    (hc : ∀ t ∈ I, HasDerivAt c (summationRuleVec C p.k p.θ B (c t)) t) :
    ∀ t ∈ I, c t ≠ 0 := by
  intro t₀ ht₀ hct₀
  let I' : Set ℝ := (fun s : ℝ ↦ t₀ + s) ⁻¹' I
  have hI'_open : IsOpen I' := hI_open.preimage (continuous_const.add continuous_id)
  have hI'_ord : I'.OrdConnected :=
    ⟨fun _ ha _ hb _ hs ↦ hI_ord.out ha hb ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have h0I' : (0 : ℝ) ∈ I' := by simpa [I'] using ht₀
  have hnegI' : -t₀ ∈ I' := by simpa [I'] using h0I
  let d : ℝ → Fin 4 → ℝ := fun s ↦ c (t₀ + s)
  have hd0 : d 0 = 0 := by simpa [d] using hct₀
  have hd_sol : ∀ s ∈ I', HasDerivAt d (summationRuleVec C p.k p.θ B (d s)) s := by
    intro s hs
    have hshift : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₀
    convert (hc (t₀ + s) hs).scomp s hshift
    · rfl
    · simp [d]
  have hzero := rgFlow_eq_zero_of_zero p hC hB hI'_open hI'_ord h0I' hd0 hd_sol (-t₀) hnegI'
  simp only [d, add_neg_cancel] at hzero
  exact hc0 hzero

/-- Openness of the maximal-flow domain of `summationRuleVec C p.k p.θ B` in
$\mathbb{R} \times \mathbb{R}^4$. -/
theorem rgFlowDomain_isOpen (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) :
    IsOpen (TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B)) :=
  TauCeti.isOpen_flowDomain (M := Fin 4 → ℝ) (cmdiff_summationRuleVec p hC hB (n := 1))

/-- Joint $C^\infty$ smoothness of the maximal RG flow `(t, c₀) ↦ flowOf ... t c₀` on its open
domain in $\mathbb{R} \times \mathbb{R}^4$. -/
theorem rgFlowOf_contDiffOn (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 4 → ℝ) ↦
        TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) q.1 q.2)
      (TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B)) := by
  have hmdiff := TauCeti.contMDiffOn_flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := Fin 4 → ℝ)
    (n := (⊤ : ℕ∞)) le_top (cmdiff_summationRuleVec p hC hB (n := (⊤ : ℕ∞)))
  have hid : ContMDiff 𝓘(ℝ, ℝ × (Fin 4 → ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) (⊤ : ℕ∞)
      (fun q : ℝ × (Fin 4 → ℝ) ↦ q) :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 4 → ℝ)).contMDiff.prodMk
      (ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ)).contMDiff
  exact (hmdiff.comp hid.contMDiffOn fun _ hq ↦ hq).contDiffOn

/-- Smooth ($C^\infty$) dependence of the RG flow on the initial coupling $\mathbf{c}^0$ at any
fixed time $t \in \mathbb{R}$ on `{c₀ | (t, c₀) ∈ flowDomain ...}`. -/
theorem rgFlowOf_contDiffOn_initial (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) (t : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) t)
      {c₀ : Fin 4 → ℝ |
        (t, c₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B)} :=
  (rgFlowOf_contDiffOn p hC hB).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hc₀ ↦ hc₀

/-- Differential equation satisfied by `TauCeti.flowOf` along every maximal RG trajectory. -/
theorem rgFlowOf_hasDerivAt (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {t : ℝ} {c₀ : Fin 4 → ℝ}
    (ht : (t, c₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B)) :
    HasDerivAt
      (fun s : ℝ ↦ TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) s c₀)
      (summationRuleVec C p.k p.θ B
        (TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) t c₀)) t := by
  have hv1 := cmdiff_summationRuleVec p hC hB (n := 1)
  have hic := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn (E := Fin 4 → ℝ)).mp
    (TauCeti.isMIntegralCurveOn_flowOf (M := Fin 4 → ℝ) hv1 c₀)
  have hdom_open : IsOpen {s : ℝ |
      (s, c₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B)} :=
    (rgFlowDomain_isOpen p hC hB).preimage (continuous_id.prodMk continuous_const)
  exact (hic t ht).hasDerivAt (hdom_open.mem_nhds ht)

/-- Global equilibrium of the maximal RG flow at the origin $\mathbf{c}^0 = 0$. -/
theorem rgFlowOf_origin (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) (t : ℝ) :
    (t, (0 : Fin 4 → ℝ)) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) ∧
      TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) t 0 = 0 := by
  have hv1 := cmdiff_summationRuleVec p hC hB (n := 1)
  have hconst : IsMIntegralCurve (I := 𝓘(ℝ, Fin 4 → ℝ)) (fun _ : ℝ ↦ (0 : Fin 4 → ℝ))
      (summationRuleVec C p.k p.θ B) :=
    isMIntegralCurve_iff_isMIntegralCurveOn.mpr
      ((TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn (E := Fin 4 → ℝ)).mpr fun s _ ↦ by
        dsimp only
        rw [summationRuleVec_zero]
        exact (hasDerivAt_const s (0 : Fin 4 → ℝ)).hasDerivWithinAt)
  have hmem : (t, (0 : Fin 4 → ℝ)) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) :=
    (TauCeti.mem_flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := Fin 4 → ℝ)).mpr
      ((hconst.maximalIntegralCurveInterval_eq_univ rfl).symm ▸ Set.mem_univ t)
  exact ⟨hmem, TauCeti.flowOf_eq_of_isMIntegralCurve (M := Fin 4 → ℝ) hv1 hconst t⟩

private lemma rgFlowOf_interval_eq_maximal (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) (c₀ : Fin 4 → ℝ) :
    let v := summationRuleVec C p.k p.θ B
    let J := {t : ℝ | (t, c₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) v}
    let γ := fun t : ℝ ↦ TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) v t c₀
    IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = c₀ ∧
      (∀ (I : Set ℝ) (δ : ℝ → Fin 4 → ℝ), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = c₀ →
        (∀ t ∈ I, HasDerivAt δ (v (δ t)) t) → I ⊆ J ∧ EqOn δ γ I) ∧
      (BddAbove J → ∀ K : Set (Fin 4 → ℝ), IsCompact K → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) := by
  intro v J γ
  have hv1_mdiff := cmdiff_summationRuleVec p hC hB (n := 1)
  have hJ_eq_mic : J = maximalIntegralCurveInterval (I := 𝓘(ℝ, Fin 4 → ℝ)) v c₀ := by
    ext t; exact TauCeti.mem_flowDomain (M := Fin 4 → ℝ)
  have hJ_open : IsOpen J :=
    (rgFlowDomain_isOpen p hC hB).preimage (continuous_id.prodMk continuous_const)
  have hJ_ord : J.OrdConnected := hJ_eq_mic ▸ ordConnected_maximalIntegralCurveInterval
  have h0J : (0 : ℝ) ∈ J := TauCeti.mem_flowDomain_zero (M := Fin 4 → ℝ) hv1_mdiff c₀
  have hγ0 : γ 0 = c₀ := TauCeti.flowOf_zero (M := Fin 4 → ℝ) v c₀
  have hγ_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, Fin 4 → ℝ)) γ v J :=
    TauCeti.isMIntegralCurveOn_flowOf (M := Fin 4 → ℝ) hv1_mdiff c₀
  refine ⟨hJ_open, hJ_ord, h0J, hγ0, fun I δ hIo hIc h0I hδ0 hδ ↦ ?_, fun hbdd K hK ↦ ?_⟩
  · have hδ_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, Fin 4 → ℝ)) δ v I :=
      (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn (E := Fin 4 → ℝ)).mpr
        fun t ht ↦ (hδ t ht).hasDerivWithinAt
    have hIJ : I ⊆ J := fun t ht ↦ by
      rw [hJ_eq_mic]
      rcases Metric.isOpen_iff.mp hIo 0 h0I with ⟨ε₀, hε₀, hball₀⟩
      rcases Metric.isOpen_iff.mp hIo t ht with ⟨ε₁, hε₁, hball₁⟩
      let a : ℝ := min 0 t - min ε₀ ε₁ / 2
      let b : ℝ := max 0 t + min ε₀ ε₁ / 2
      have hε : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
      have ha_mem : a ∈ I := by
        rcases le_total 0 t with h0t | ht0
        · apply hball₀
          rw [Metric.mem_ball, Real.dist_eq,
            show a - 0 = -(min ε₀ ε₁ / 2) by dsimp [a]; rw [min_eq_left h0t]; ring,
            abs_neg, abs_of_pos (half_pos hε)]
          linarith [min_le_left ε₀ ε₁]
        · apply hball₁
          rw [Metric.mem_ball, Real.dist_eq,
            show a - t = -(min ε₀ ε₁ / 2) by dsimp [a]; rw [min_eq_right ht0]; ring,
            abs_neg, abs_of_pos (half_pos hε)]
          linarith [min_le_right ε₀ ε₁]
      have hb_mem : b ∈ I := by
        rcases le_total 0 t with h0t | ht0
        · apply hball₁
          rw [Metric.mem_ball, Real.dist_eq,
            show b - t = min ε₀ ε₁ / 2 by dsimp [b]; rw [max_eq_right h0t]; ring,
            abs_of_pos (half_pos hε)]
          linarith [min_le_right ε₀ ε₁]
        · apply hball₀
          rw [Metric.mem_ball, Real.dist_eq,
            show b - 0 = min ε₀ ε₁ / 2 by dsimp [b]; rw [max_eq_left ht0]; ring,
            abs_of_pos (half_pos hε)]
          linarith [min_le_left ε₀ ε₁]
      exact (hδ_ic.mono (Ioo_subset_Icc_self.trans (hIc.out ha_mem hb_mem)))
        |>.subset_maximalIntegralCurveInterval
        ⟨by dsimp [a]; linarith [min_le_left 0 t], by dsimp [b]; linarith [le_max_left 0 t]⟩
        hδ0
        ⟨by dsimp [a]; linarith [min_le_right 0 t], by dsimp [b]; linarith [le_max_right 0 t]⟩
    refine ⟨hIJ, IsMIntegralCurveOn.eqOn_of_isPreconnected hδ_ic (hγ_ic.mono hIJ)
      hIc.isPreconnected h0I (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
      (fun _ _ ↦ hv1_mdiff.contMDiffAt) (hδ0.trans hγ0.symm)⟩
  · exact TauCeti.eventually_flowOf_notMem (M := Fin 4 → ℝ) hv1_mdiff (isLUB_csSup ⟨0, h0J⟩ hbdd) hK

/-- Well-posedness of the summed renormalisation-group flow: for every initial coupling
$\mathbf{c}^0 \in \mathbb{R}^4$, the maximal flow trajectory `t ↦ flowOf ... t c₀` on
`J = {t | (t, c₀) ∈ flowDomain ...}` is the unique maximal open-interval solution of
$\dot{\mathbf{c}}(t) = \mathcal{S}\mathbf{B}(\mathbf{c}(t))$ with $\mathbf{c}(0) = \mathbf{c}^0$,
is $C^\infty$ in $t$, depends $C^\infty$-smoothly on $(t, \mathbf{c}^0)$ on its open flow domain,
and has $\mathbf{c} \equiv 0$ as the unique solution through the origin. -/
theorem rgFlow_wellPosed (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) (c₀ : Fin 4 → ℝ) :
    let v := summationRuleVec C p.k p.θ B
    let J := {t : ℝ | (t, c₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) v}
    let γ := fun t : ℝ ↦ TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) v t c₀
    IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = c₀ ∧
      (∀ t ∈ J, HasDerivAt γ (v (γ t)) t) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) γ J ∧
      (∀ (I : Set ℝ) (δ : ℝ → Fin 4 → ℝ), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = c₀ →
        (∀ t ∈ I, HasDerivAt δ (v (δ t)) t) → I ⊆ J ∧ EqOn δ γ I) := by
  intro v J γ
  obtain ⟨hJ_open, hJ_ord, h0J, hγ0, huniq, -⟩ := rgFlowOf_interval_eq_maximal p hC hB c₀
  have hsol : ∀ t ∈ J, HasDerivAt γ (v (γ t)) t := fun t ht ↦ rgFlowOf_hasDerivAt p hC hB ht
  exact ⟨hJ_open, hJ_ord, h0J, hγ0, hsol,
    rgFlow_trajectory_contDiffOn p hC hB hJ_open hsol, huniq⟩

end FlowWellPosed

/-! ### One-Loop Confinement and Perturbative RG Time (`cor:confine`) -/

section OneLoopConfinement

private lemma rgFlow_inv_norm_sub_le_of_nonneg (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I)
    {c : ℝ → Fin 4 → ℝ} (hc0 : c 0 ≠ 0)
    (hc : ∀ s ∈ I, HasDerivAt c (summationRuleVec C p.k p.θ B (c s)) s)
    {t : ℝ} (htI : t ∈ I) (ht0 : 0 ≤ t) :
    |(‖c t‖)⁻¹ - (‖c 0‖)⁻¹| ≤ 10 * lambdaMajorant p.θ * C * t := by
  set a : ℝ := 10 * lambdaMajorant p.θ
  have hne : ∀ s ∈ I, c s ≠ 0 := rgFlow_ne_zero_of_ne_zero p hC hB hI_open hI_ord h0I hc0 hc
  have hsubI : Set.Icc 0 t ⊆ I := hI_ord.out h0I htI
  let g : ℝ → ℝ := fun s ↦ (‖c s‖)⁻¹
  have hc_contOn : ContinuousOn c I := fun s hs ↦ (hc s hs).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    ((continuous_norm.comp_continuousOn hc_contOn).inv₀
      fun s hs ↦ norm_ne_zero_iff.mpr (hne s hs)).mono hsubI
  have hslope_abs : ∀ s ∈ Set.Ico 0 t, ∀ r : ℝ, a * C < r →
      ∀ᶠ z in 𝓝[>] s, s < z ∧ (z - s)⁻¹ * |g z - g s| < r := by
    intro s hs r hr
    have hsI : s ∈ I := hsubI ⟨hs.1, hs.2.le⟩
    have hcs_pos : 0 < ‖c s‖ := norm_pos_iff.mpr (hne s hsI)
    have hderiv_slope : Tendsto (fun z : ℝ ↦ (z - s)⁻¹ • (c z - c s)) (𝓝[>] s)
        (𝓝 (summationRuleVec C p.k p.θ B (c s))) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hc s hsI)).congr fun z ↦ by
        simp [slope_def_module]).mono_left (nhdsWithin_mono s fun z hz ↦ ne_of_gt hz)
    have hnorm_slope : Tendsto (fun z : ℝ ↦ (z - s)⁻¹ * ‖c z - c s‖) (𝓝[>] s)
        (𝓝 ‖summationRuleVec C p.k p.θ B (c s)‖) := by
      refine (hderiv_slope.norm).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hpos : 0 < (z - s)⁻¹ := inv_pos.mpr (sub_pos.mpr hz)
      rw [norm_smul, Real.norm_of_nonneg hpos.le]
    have hden_tend : Tendsto (fun z : ℝ ↦ ‖c z‖ * ‖c s‖) (𝓝[>] s) (𝓝 (‖c s‖ ^ 2)) := by
      rw [sq]
      exact (((hc s hsI).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).mul
        tendsto_const_nhds)
    have hquot_tend : Tendsto (fun z : ℝ ↦ ((z - s)⁻¹ * ‖c z - c s‖) / (‖c z‖ * ‖c s‖))
        (𝓝[>] s) (𝓝 (‖summationRuleVec C p.k p.θ B (c s)‖ / ‖c s‖ ^ 2)) :=
      hnorm_slope.div hden_tend (pow_ne_zero 2 hcs_pos.ne')
    have hlim_lt : ‖summationRuleVec C p.k p.θ B (c s)‖ / ‖c s‖ ^ 2 < r := by
      have hv_le : ‖summationRuleVec C p.k p.θ B (c s)‖ ≤ a * C * ‖c s‖ ^ 2 :=
        norm_summationRuleVec_le p hC hB (c s)
      exact ((div_le_iff₀ (pow_pos hcs_pos 2)).mpr hv_le).trans_lt hr
    have hI_nhds : I ∈ 𝓝[>] s := nhdsWithin_le_nhds (hI_open.mem_nhds hsI)
    filter_upwards [self_mem_nhdsWithin, hI_nhds, hquot_tend.eventually_lt_const hlim_lt]
      with z hz hzI hlt
    have hcz_pos : 0 < ‖c z‖ := norm_pos_iff.mpr (hne z hzI)
    have hz_sub : 0 < (z - s)⁻¹ := inv_pos.mpr (sub_pos.mpr hz)
    have hinv_diff : |g z - g s| ≤ ‖c z - c s‖ / (‖c z‖ * ‖c s‖) := by
      dsimp [g]
      rw [inv_sub_inv hcz_pos.ne' hcs_pos.ne', abs_div,
        abs_of_pos (mul_pos hcz_pos hcs_pos), abs_sub_comm]
      exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le (c z) (c s))
        (mul_pos hcz_pos hcs_pos).le
    exact ⟨hz, (mul_le_mul_of_nonneg_left hinv_diff hz_sub.le).trans_lt
      (by simpa [mul_div_assoc] using hlt)⟩
  have hup := le_gronwallBound_of_liminf_deriv_right_le (f := g) (f' := fun _ ↦ a * C)
    (δ := g 0) (K := 0) (ε := a * C) hg_cont
    (fun s hs r hr ↦ by
      have : (𝓝[>] s).NeBot := nhdsGT_neBot s
      exact ((hslope_abs s hs r hr).mono fun z ⟨hz_gt, hz_lt⟩ ↦
        (mul_le_mul_of_nonneg_left (le_abs_self _)
          (inv_pos.mpr (sub_pos.mpr hz_gt)).le).trans_lt hz_lt).frequently)
    le_rfl (fun _ _ ↦ by simp) t ⟨ht0, le_rfl⟩
  have hdn := le_gronwallBound_of_liminf_deriv_right_le (f := fun s ↦ -g s) (f' := fun _ ↦ a * C)
    (δ := -g 0) (K := 0) (ε := a * C) hg_cont.neg
    (fun s hs r hr ↦ by
      have : (𝓝[>] s).NeBot := nhdsGT_neBot s
      exact ((hslope_abs s hs r hr).mono fun z ⟨hz_gt, hz_lt⟩ ↦
        (mul_le_mul_of_nonneg_left
          (by simpa only [neg_sub_neg, abs_sub_comm] using le_abs_self (g s - g z))
          (inv_pos.mpr (sub_pos.mpr hz_gt)).le).trans_lt hz_lt).frequently)
    le_rfl (fun _ _ ↦ by simp) t ⟨ht0, le_rfl⟩
  rw [gronwallBound_K0, sub_zero] at hup hdn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Reciprocal-norm drift bound
$\left|\|\mathbf{c}(t)\|_\infty^{-1} - \|\mathbf{c}(0)\|_\infty^{-1}\right| \le
10 \Lambda(\vartheta) C |t|$ along any nontrivial solution of the summed RG flow on an open
order-connected interval $I \ni 0$. -/
theorem rgFlow_inv_norm_sub_le (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I)
    {c : ℝ → Fin 4 → ℝ} (hc0 : c 0 ≠ 0)
    (hc : ∀ s ∈ I, HasDerivAt c (summationRuleVec C p.k p.θ B (c s)) s)
    {t : ℝ} (htI : t ∈ I) :
    |(‖c t‖)⁻¹ - (‖c 0‖)⁻¹| ≤ 10 * lambdaMajorant p.θ * C * |t| := by
  rcases le_or_gt 0 t with ht0 | ht_neg
  · rw [abs_of_nonneg ht0]
    exact rgFlow_inv_norm_sub_le_of_nonneg p hC hB hI_open hI_ord h0I hc0 hc htI ht0
  · let I' : Set ℝ := (fun s : ℝ ↦ -s) ⁻¹' I
    have hI'_open : IsOpen I' := hI_open.preimage continuous_neg
    have hI'_ord : I'.OrdConnected :=
      ⟨fun _ ha _ hb _ hs ↦ hI_ord.out hb ha ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
    have h0I' : (0 : ℝ) ∈ I' := by simpa [I'] using h0I
    have hntI' : -t ∈ I' := by simpa [I'] using htI
    let c' : ℝ → Fin 4 → ℝ := fun s ↦ c (-s)
    have hc'0 : c' 0 ≠ 0 := by simpa [c'] using hc0
    have hc'_sol : ∀ s ∈ I', HasDerivAt c' (summationRuleVec C p.k p.θ (-B) (c' s)) s := by
      intro s hs
      have hcomp := (hc (-s) hs).scomp s (hasDerivAt_neg s)
      convert hcomp
      · rfl
      · simp [c', summationRuleVec_neg]
    have hrev := rgFlow_inv_norm_sub_le_of_nonneg p hC (isAdmissibleBetaVec_neg hB)
      hI'_open hI'_ord h0I' hc'0 hc'_sol hntI' (by linarith)
    simpa [c', abs_of_neg ht_neg] using hrev

/-- Two-sided one-loop Landau-pole confinement for any nontrivial trajectory of
$\dot{\mathbf{c}} = \mathcal{S}\mathbf{B}(\mathbf{c})$ on an open order-connected interval
$I \ni 0$: for $t \in I$ with $|t| < (10 \Lambda(\vartheta) C \|\mathbf{c}(0)\|_\infty)^{-1}$,
$$\frac{\mu_0}{1 + a C \mu_0 |t|} \le \|\mathbf{c}(t)\|_\infty \le
  \frac{\mu_0}{1 - a C \mu_0 |t|}, \qquad
  \mu_0 = \|\mathbf{c}(0)\|_\infty,\; a = 10\Lambda(\vartheta).$$
-/
theorem rgFlow_one_loop_confinement (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I)
    {c : ℝ → Fin 4 → ℝ} (hc0 : c 0 ≠ 0)
    (hc : ∀ s ∈ I, HasDerivAt c (summationRuleVec C p.k p.θ B (c s)) s)
    {t : ℝ} (htI : t ∈ I)
    (ht : |t| < 1 / (10 * lambdaMajorant p.θ * C * ‖c 0‖)) :
    ‖c 0‖ / (1 + 10 * lambdaMajorant p.θ * C * ‖c 0‖ * |t|) ≤ ‖c t‖ ∧
      ‖c t‖ ≤ ‖c 0‖ / (1 - 10 * lambdaMajorant p.θ * C * ‖c 0‖ * |t|) := by
  set a : ℝ := 10 * lambdaMajorant p.θ
  set μ₀ : ℝ := ‖c 0‖
  have ha_pos : 0 < a := by have := lambdaMajorant_pos p.hθ₀.le p.hθ₁; positivity
  have hμ₀_pos : 0 < μ₀ := norm_pos_iff.mpr hc0
  have hct_pos : 0 < ‖c t‖ :=
    norm_pos_iff.mpr (rgFlow_ne_zero_of_ne_zero p hC hB hI_open hI_ord h0I hc0 hc t htI)
  have hdrift := rgFlow_inv_norm_sub_le p hC hB hI_open hI_ord h0I hc0 hc htI
  rcases abs_sub_le_iff.mp hdrift with ⟨h1, h2⟩
  change (‖c t‖)⁻¹ - μ₀⁻¹ ≤ a * C * |t| at h1
  change μ₀⁻¹ - (‖c t‖)⁻¹ ≤ a * C * |t| at h2
  have hprod_lt : a * C * μ₀ * |t| < 1 := (lt_div_iff₀' (by positivity)).mp ht
  have hden_pos1 : 0 < 1 + a * C * μ₀ * |t| := by positivity
  have hden_pos2 : 0 < 1 - a * C * μ₀ * |t| := sub_pos.mpr hprod_lt
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hden_pos1]
    have hinv_le : (‖c t‖)⁻¹ ≤ (1 + a * C * μ₀ * |t|) / μ₀ := by
      have h_eq : a * C * |t| = (a * C * μ₀ * |t|) / μ₀ := by field_simp [hμ₀_pos.ne']
      rw [add_div, one_div]; linarith
    have hmul := mul_le_mul_of_nonneg_left hinv_le (mul_pos hct_pos hμ₀_pos).le
    have hlhs : ‖c t‖ * μ₀ * (‖c t‖)⁻¹ = μ₀ := by field_simp [hct_pos.ne']
    have hrhs : ‖c t‖ * μ₀ * ((1 + a * C * μ₀ * |t|) / μ₀) =
        ‖c t‖ * (1 + a * C * μ₀ * |t|) := by field_simp [hμ₀_pos.ne']
    linarith
  · rw [le_div_iff₀ hden_pos2]
    have hle_inv : (1 - a * C * μ₀ * |t|) / μ₀ ≤ (‖c t‖)⁻¹ := by
      have h_eq : a * C * |t| = (a * C * μ₀ * |t|) / μ₀ := by field_simp [hμ₀_pos.ne']
      rw [sub_div, one_div]; linarith
    have hmul := mul_le_mul_of_nonneg_left hle_inv (mul_pos hct_pos hμ₀_pos).le
    have hlhs : ‖c t‖ * μ₀ * ((1 - a * C * μ₀ * |t|) / μ₀) =
        ‖c t‖ * (1 - a * C * μ₀ * |t|) := by field_simp [hμ₀_pos.ne']
    have hrhs : ‖c t‖ * μ₀ * (‖c t‖)⁻¹ = μ₀ := by field_simp [hct_pos.ne']
    linarith

/-- Inclusion of the open $\ell^\infty$-ball $\{\|\mathbf{c}\|_\infty < \vartheta_k / C\}$ into
`domain C p.k p.θ`. -/
theorem thetaKBall_subset_domain (p : AdmissibleParams) {C : ℝ} (hC : 0 < C) :
    {c : Fin 4 → ℝ | ‖c‖ < p.thetaK / C} ⊆ domain C p.k p.θ := by
  intro c hc
  rw [Set.mem_ofPred_eq, lt_div_iff₀' hC] at hc
  rw [mem_domain_iff]
  have hgauge := gauge_le_four_rpow_mul_norm p.hk c
  have hrpow_pos : 0 < (4 : ℝ) ^ ((1 : ℝ) / (2 * (p.k : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have hprod4 : (4 : ℝ) ^ ((1 : ℝ) / (2 * (p.k : ℝ))) *
      (4 : ℝ) ^ (-(1 : ℝ) / (2 * (p.k : ℝ))) = 1 := by
    rw [← Real.rpow_add (by norm_num),
      show (1 : ℝ) / (2 * (p.k : ℝ)) + -(1 : ℝ) / (2 * (p.k : ℝ)) = 0 by ring, Real.rpow_zero]
  calc
    C * gauge p.k c ≤ C * ((4 : ℝ) ^ ((1 : ℝ) / (2 * (p.k : ℝ))) * ‖c‖) :=
      mul_le_mul_of_nonneg_left hgauge hC.le
    _ = (4 : ℝ) ^ ((1 : ℝ) / (2 * (p.k : ℝ))) * (C * ‖c‖) := by ring
    _ < (4 : ℝ) ^ ((1 : ℝ) / (2 * (p.k : ℝ))) * p.thetaK := mul_lt_mul_of_pos_left hc hrpow_pos
    _ = p.θ := by rw [AdmissibleParams.thetaK_def, ← mul_assoc, mul_comm _ p.θ, mul_assoc, hprod4,
        mul_one]

/-- Perturbative domain confinement: if $0 < \|\mathbf{c}(0)\|_\infty < \vartheta_k / C$, then
the guaranteed time
$(10 \Lambda(\vartheta) C)^{-1} (\|\mathbf{c}(0)\|_\infty^{-1} - C / \vartheta_k)$ is positive
and for all $t \in I$ within this bound, $\|\mathbf{c}(t)\|_\infty < \vartheta_k / C$ and
$\mathbf{c}(t) \in \mathcal{D}$. -/
theorem rgFlow_stays_in_domain (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I)
    {c : ℝ → Fin 4 → ℝ} (hc0 : c 0 ≠ 0) (hc0_lt : ‖c 0‖ < p.thetaK / C)
    (hc : ∀ s ∈ I, HasDerivAt c (summationRuleVec C p.k p.θ B (c s)) s)
    {t : ℝ} (htI : t ∈ I)
    (ht : |t| < (1 / (10 * lambdaMajorant p.θ * C)) * (1 / ‖c 0‖ - C / p.thetaK)) :
    0 < (1 / (10 * lambdaMajorant p.θ * C)) * (1 / ‖c 0‖ - C / p.thetaK) ∧
      ‖c t‖ < p.thetaK / C ∧ c t ∈ domain C p.k p.θ := by
  set a : ℝ := 10 * lambdaMajorant p.θ
  set μ₀ : ℝ := ‖c 0‖
  have ha_pos : 0 < a := by have := lambdaMajorant_pos p.hθ₀.le p.hθ₁; positivity
  have hμ₀_pos : 0 < μ₀ := norm_pos_iff.mpr hc0
  have hθk_pos : 0 < p.thetaK := p.thetaK_pos
  have hsub_pos : 0 < 1 / μ₀ - C / p.thetaK := by
    rw [sub_pos, div_lt_div_iff₀ hθk_pos hμ₀_pos]
    linarith [(lt_div_iff₀' hC).mp hc0_lt]
  have hT_pos : 0 < (1 / (a * C)) * (1 / μ₀ - C / p.thetaK) := mul_pos (by positivity) hsub_pos
  have ht_landau : |t| < 1 / (a * C * μ₀) := by
    have hsub_lt : 1 / μ₀ - C / p.thetaK < 1 / μ₀ := sub_lt_self _ (by positivity)
    exact ht.trans ((mul_lt_mul_of_pos_left hsub_lt (by positivity)).trans_eq (by ring))
  have hconf := (rgFlow_one_loop_confinement p hC hB hI_open hI_ord h0I hc0 hc htI ht_landau).2
  have haCt : a * C * |t| < 1 / μ₀ - C / p.thetaK := by
    have hmul := mul_lt_mul_of_pos_left ht (mul_pos ha_pos hC)
    rwa [← mul_assoc, mul_one_div_cancel (mul_pos ha_pos hC).ne', one_mul] at hmul
  have hden_pos : 0 < 1 - a * C * μ₀ * |t| :=
    sub_pos.mpr ((lt_div_iff₀' (by positivity)).mp ht_landau)
  have hquot_lt : μ₀ / (1 - a * C * μ₀ * |t|) < p.thetaK / C := by
    rw [div_lt_div_iff₀ hden_pos hC]
    have h1 : C * μ₀ < p.thetaK * (1 - a * C * μ₀ * |t|) := by
      have hmul := mul_lt_mul_of_pos_left (show C / p.thetaK < 1 / μ₀ - a * C * |t| by linarith)
        (mul_pos hθk_pos hμ₀_pos)
      have hlhs : p.thetaK * μ₀ * (C / p.thetaK) = C * μ₀ := by field_simp [hθk_pos.ne']
      have hrhs : p.thetaK * μ₀ * (1 / μ₀ - a * C * |t|) =
          p.thetaK * (1 - a * C * μ₀ * |t|) := by field_simp [hμ₀_pos.ne']
      linarith
    linarith
  have hnorm_lt : ‖c t‖ < p.thetaK / C := hconf.trans_lt hquot_lt
  exact ⟨hT_pos, hnorm_lt, thetaKBall_subset_domain p hC hnorm_lt⟩

private lemma rgFlow_Ico_subset_flowDomain (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    Set.Ico 0 (1 / (10 * lambdaMajorant p.θ * C * ‖c₀‖)) ⊆
      {t : ℝ | (t, c₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ))
        (summationRuleVec C p.k p.θ B)} := by
  set v := summationRuleVec C p.k p.θ B
  set J := {t : ℝ | (t, c₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) v}
  set γ := fun t : ℝ ↦ TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) v t c₀
  set a : ℝ := 10 * lambdaMajorant p.θ
  set T₀ : ℝ := 1 / (a * C * ‖c₀‖)
  obtain ⟨hJ_open, hJ_ord, h0J, hγ0, -, hescape⟩ := rgFlowOf_interval_eq_maximal p hC hB c₀
  have hγ_sol : ∀ t ∈ J, HasDerivAt γ (v (γ t)) t := fun t ht ↦ rgFlowOf_hasDerivAt p hC hB ht
  have ha_pos : 0 < a := by have := lambdaMajorant_pos p.hθ₀.le p.hθ₁; positivity
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  have hγ0_ne : γ 0 ≠ 0 := fun h ↦ hc₀ (hγ0.symm.trans h)
  have hγ0_norm : ‖γ 0‖ = ‖c₀‖ := congrArg norm hγ0
  by_contra hnot
  have hbdd : BddAbove J := by
    by_contra hunb
    apply hnot
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
  have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
  have hb_lt : sSup J < T₀ := by
    by_contra hTle
    apply hnot
    intro t ht
    obtain ⟨s, hs, hts, -⟩ := hlub.exists_between (lt_of_lt_of_le ht.2 (not_lt.mp hTle))
    exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hb_pos : 0 < sSup J :=
    lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
  have hIco_J : Set.Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
    obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
    exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
  have hden_b : 0 < 1 - a * C * ‖c₀‖ * sSup J :=
    sub_pos.mpr ((lt_div_iff₀' (by positivity)).mp hb_lt)
  let R : ℝ := ‖c₀‖ / (1 - a * C * ‖c₀‖ * sSup J)
  have htrap : ∀ t ∈ Set.Ico 0 (sSup J), γ t ∈ Metric.closedBall (0 : Fin 4 → ℝ) R := by
    intro t ht
    have htJ : t ∈ J := hIco_J ht
    have ht_abs : |t| < T₀ := by rw [abs_of_nonneg ht.1]; exact ht.2.trans hb_lt
    have hconf := (rgFlow_one_loop_confinement p hC hB hJ_open hJ_ord h0J hγ0_ne hγ_sol htJ
      (by rwa [hγ0_norm])).2
    rw [hγ0_norm, abs_of_nonneg ht.1] at hconf
    rw [mem_closedBall_zero_iff]
    refine hconf.trans (div_le_div_of_nonneg_left hc₀_pos.le hden_b ?_)
    have hle : a * C * ‖c₀‖ * t ≤ a * C * ‖c₀‖ * sSup J :=
      mul_le_mul_of_nonneg_left ht.2.le (by positivity)
    dsimp [a] at hle
    linarith
  obtain ⟨t, ht_Ioo, ht_not⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
      (hescape hbdd _ (isCompact_closedBall 0 R))).exists
  exact ht_not (htrap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)

/-- Minimal symmetric existence interval for `TauCeti.flowOf` starting at $\mathbf{c}^0 \neq 0$:
the maximal existence interval contains $(-T_{\mathrm{LP}}, T_{\mathrm{LP}})$ with
$T_{\mathrm{LP}} = (10 \Lambda(\vartheta) C \|\mathbf{c}^0\|_\infty)^{-1}$. -/
theorem rgFlow_landau_interval_subset_flowDomain (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) :
    Set.Ioo (-(1 / (10 * lambdaMajorant p.θ * C * ‖c₀‖)))
        (1 / (10 * lambdaMajorant p.θ * C * ‖c₀‖)) ⊆
      {t : ℝ | (t, c₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ))
        (summationRuleVec C p.k p.θ B)} := by
  intro t ht
  rcases le_or_gt 0 t with ht0 | ht_neg
  · exact rgFlow_Ico_subset_flowDomain p hC hB hc₀ ⟨ht0, ht.2⟩
  · have hfwd_neg := rgFlow_Ico_subset_flowDomain p hC (isAdmissibleBetaVec_neg hB) hc₀
    obtain ⟨hJn_open, hJn_ord, h0Jn, hγn0, hγn_sol, -, -⟩ :=
      rgFlow_wellPosed p hC (isAdmissibleBetaVec_neg hB) c₀
    obtain ⟨-, -, -, -, -, -, huniq⟩ := rgFlow_wellPosed p hC hB c₀
    let I' : Set ℝ := (fun s : ℝ ↦ -s) ⁻¹'
      {s : ℝ | (s, c₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ))
        (summationRuleVec C p.k p.θ (-B))}
    have hI'_open : IsOpen I' := hJn_open.preimage continuous_neg
    have hI'_ord : I'.OrdConnected :=
      ⟨fun _ ha _ hb _ hs ↦ hJn_ord.out hb ha ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
    have h0I' : (0 : ℝ) ∈ I' := by simpa [I'] using h0Jn
    let δ : ℝ → Fin 4 → ℝ := fun s ↦
      TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ (-B)) (-s) c₀
    have hδ0 : δ 0 = c₀ := by simpa [δ] using hγn0
    have hδ_sol : ∀ s ∈ I', HasDerivAt δ (summationRuleVec C p.k p.θ B (δ s)) s := by
      intro s hs
      have hcomp := (hγn_sol (-s) hs).scomp s (hasDerivAt_neg s)
      convert hcomp
      · rfl
      · simp [δ, summationRuleVec_neg]
    have hsub := (huniq I' δ hI'_open hI'_ord h0I' hδ0 hδ_sol).1
    exact hsub (hfwd_neg ⟨by linarith, by linarith [ht.1]⟩)

/-- Guaranteed existence and confinement of the maximal RG flow `TauCeti.flowOf` inside
`domain C p.k p.θ` for all times
$|t| < \frac{1}{10 \Lambda(\vartheta) C} \left(\frac{1}{\|\mathbf{c}^0\|_\infty} -
\frac{C}{\vartheta_k}\right)$ whenever $0 < \|\mathbf{c}^0\|_\infty < \vartheta_k / C$. -/
theorem rgFlowOf_stays_in_domain_on_Ioo (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ≠ 0) (hc₀_lt : ‖c₀‖ < p.thetaK / C) :
    let T_dom := (1 / (10 * lambdaMajorant p.θ * C)) * (1 / ‖c₀‖ - C / p.thetaK)
    0 < T_dom ∧
      ∀ t ∈ Set.Ioo (-T_dom) T_dom,
        (t, c₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) ∧
          ‖TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) t c₀‖ <
            p.thetaK / C ∧
          TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) t c₀ ∈
            domain C p.k p.θ := by
  intro T_dom
  have ha_pos : 0 < 10 * lambdaMajorant p.θ := by
    have := lambdaMajorant_pos p.hθ₀.le p.hθ₁; positivity
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  have hθk_pos : 0 < p.thetaK := p.thetaK_pos
  have hT_lt : T_dom < 1 / (10 * lambdaMajorant p.θ * C * ‖c₀‖) := by
    have h1 : 1 / ‖c₀‖ - C / p.thetaK < 1 / ‖c₀‖ := sub_lt_self _ (by positivity)
    exact (mul_lt_mul_of_pos_left h1 (by positivity)).trans_eq (by ring)
  obtain ⟨hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -⟩ := rgFlow_wellPosed p hC hB c₀
  have hγ0_ne :
      TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) 0 c₀ ≠ 0 :=
    fun h ↦ hc₀ (hγ0.symm.trans h)
  have hγ0_norm :
      ‖TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec C p.k p.θ B) 0 c₀‖ = ‖c₀‖ :=
    congrArg norm hγ0
  have hT_pos : 0 < T_dom := by
    rw [show T_dom = (1 / (10 * lambdaMajorant p.θ * C)) * (1 / ‖c₀‖ - C / p.thetaK) from rfl]
    have hsub_pos : 0 < 1 / ‖c₀‖ - C / p.thetaK := by
      rw [sub_pos, div_lt_div_iff₀ hθk_pos hc₀_pos]
      linarith [(lt_div_iff₀' hC).mp hc₀_lt]
    positivity
  refine ⟨hT_pos, fun t ht ↦ ?_⟩
  have ht_abs : |t| < T_dom := abs_lt.mpr ht
  have ht_mem : (t, c₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 4 → ℝ))
      (summationRuleVec C p.k p.θ B) :=
    rgFlow_landau_interval_subset_flowDomain p hC hB hc₀
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdom := rgFlow_stays_in_domain p hC hB hJ_open hJ_ord h0J hγ0_ne
    (by rwa [hγ0_norm]) hγ_sol ht_mem (by rwa [hγ0_norm])
  exact ⟨ht_mem, hdom.2.1, hdom.2.2⟩

/-- Divergence of the guaranteed perturbative domain-confinement time
$T_{\mathrm{dom}}(\mu_0) = \frac{1}{10 \Lambda(\vartheta) C}
\left(\frac{1}{\mu_0} - \frac{C}{\vartheta_k}\right) \to +\infty$ as $\mu_0 \to 0^+$. -/
theorem tendsto_perturbativeRGTime_atTop (p : AdmissibleParams) {C : ℝ} (hC : 0 < C) :
    Tendsto
      (fun μ₀ : ℝ ↦ (1 / (10 * lambdaMajorant p.θ * C)) * (1 / μ₀ - C / p.thetaK))
      (𝓝[>] 0) atTop := by
  have ha_pos : 0 < 1 / (10 * lambdaMajorant p.θ * C) := by
    have := lambdaMajorant_pos p.hθ₀.le p.hθ₁; positivity
  have hinv : Tendsto (fun μ₀ : ℝ ↦ 1 / μ₀) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  exact (hinv.atTop_add tendsto_const_nhds).const_mul_atTop ha_pos

end OneLoopConfinement

/-! ### Absence of Fixed Points Where One Loop Dominates (`cor:nozero`) -/

section NoFixedPointOnCone

/-- One-loop cone dominance constant
$K_5(k, \vartheta) = 40 \Lambda(\vartheta) + 2 G(\vartheta) / \vartheta_k^2$. -/
noncomputable def coneNoZeroConst (p : AdmissibleParams) : ℝ :=
  40 * lambdaMajorant p.θ + 2 * gMajorant p.θ / p.thetaK ^ 2

/-- Definitional unfolding of `coneNoZeroConst`. -/
theorem coneNoZeroConst_def (p : AdmissibleParams) :
    coneNoZeroConst p = 40 * lambdaMajorant p.θ + 2 * gMajorant p.θ / p.thetaK ^ 2 := by rfl

/-- Strict positivity of `coneNoZeroConst p` for admissible parameters `p`. -/
theorem coneNoZeroConst_pos (p : AdmissibleParams) : 0 < coneNoZeroConst p := by
  rw [coneNoZeroConst_def]
  have := lambdaMajorant_pos p.hθ₀.le p.hθ₁
  have := gMajorant_pos p.hθ₀ p.hθ₁
  have := p.thetaK_pos
  positivity

private lemma exp_neg_le_two_div_sq {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 2 / u ^ 2 := by
  have hy : 0 < 1 / u := one_div_pos.mpr hu
  have h := exp_neg_inv_le_factorial_mul_pow hy (by decide : 1 ≤ 2)
  have heq : -1 / (1 / u) = -u := by field_simp [hu.ne']
  rw [heq] at h
  exact h.trans_eq (by norm_num [Nat.factorial]; ring)

private lemma one_loop_error_le_coneNoZeroConst (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) (hc_le : ‖c‖ ≤ p.thetaK / C) :
    1 ≤ cutHeight C p.k p.θ c ∧
      40 * lambdaMajorant p.θ * C ^ 2 * ‖c‖ ^ 3 +
          (gMajorant p.θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C p.k p.θ c) ≤
        coneNoZeroConst p * C ^ 2 * ‖c‖ ^ 3 := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hθk_pos : 0 < p.thetaK := p.thetaK_pos
  have hT_ge : p.thetaK / (C * ‖c‖) ≤ cutHeight C p.k p.θ c :=
    cutHeight_ge_admissible_thetaK_div hC p hc
  have h1_le : 1 ≤ p.thetaK / (C * ‖c‖) :=
    (one_le_div (mul_pos hC hc_pos)).mpr ((le_div_iff₀' hC).mp hc_le)
  have hT1 : 1 ≤ cutHeight C p.k p.θ c := h1_le.trans hT_ge
  have hu_pos : 0 < p.thetaK / (C * ‖c‖) := div_pos hθk_pos (mul_pos hC hc_pos)
  have hexp : Real.exp (-cutHeight C p.k p.θ c) ≤ 2 * C ^ 2 * ‖c‖ ^ 2 / p.thetaK ^ 2 := by
    calc
      Real.exp (-cutHeight C p.k p.θ c)
          ≤ Real.exp (-(p.thetaK / (C * ‖c‖))) := Real.exp_le_exp.mpr (neg_le_neg hT_ge)
      _ ≤ 2 / (p.thetaK / (C * ‖c‖)) ^ 2 := exp_neg_le_two_div_sq hu_pos
      _ = 2 * C ^ 2 * ‖c‖ ^ 2 / p.thetaK ^ 2 := by field_simp [hθk_pos.ne', hC.ne', hc_pos.ne']
  have hg_nn : 0 ≤ gMajorant p.θ := gMajorant_nonneg p.hθ₀.le p.hθ₁
  refine ⟨hT1, ?_⟩
  calc
    40 * lambdaMajorant p.θ * C ^ 2 * ‖c‖ ^ 3 +
        (gMajorant p.θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C p.k p.θ c)
        ≤ 40 * lambdaMajorant p.θ * C ^ 2 * ‖c‖ ^ 3 +
            (gMajorant p.θ / C) * (C * ‖c‖) * (2 * C ^ 2 * ‖c‖ ^ 2 / p.thetaK ^ 2) := by gcongr
    _ = coneNoZeroConst p * C ^ 2 * ‖c‖ ^ 3 := by
        rw [coneNoZeroConst_def]; field_simp [hC.ne', hθk_pos.ne']

/-- General absence of nontrivial fixed points on a one-loop-dominated cone for *any* vector rule
$S : \mathbb{R}^4 \to \mathbb{R}^4$ satisfying the one-loop remainder estimate
$\|S(\mathbf{c}) - \mathbf{b}_2(\mathbf{c})\|_\infty \le 40 \Lambda(\vartheta) C^2
\|\mathbf{c}\|_\infty^3 + \frac{G(\vartheta)}{C} (C \|\mathbf{c}\|_\infty) e^{-T(\mathbf{c})}$. -/
theorem no_fixed_point_on_cone_of_remainder (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    (B : Fin 4 → MultiIndex 4 → ℝ) {S : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hS : ∀ c : Fin 4 → ℝ, c ≠ 0 → 1 ≤ cutHeight C p.k p.θ c →
      ‖S c - homogPartVec B 2 c‖ ≤
        40 * lambdaMajorant p.θ * C ^ 2 * ‖c‖ ^ 3 +
          (gMajorant p.θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C p.k p.θ c))
    {K : Set (Fin 4 → ℝ)} (hK : K ⊆ {u : Fin 4 → ℝ | ‖u‖ = 1})
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ : ∀ u ∈ K, κ ≤ ‖homogPartVec B 2 u‖)
    {c : Fin 4 → ℝ} (hc_cone : ∃ r : ℝ, 0 < r ∧ ∃ u ∈ K, c = r • u)
    (hc_le : ‖c‖ ≤ min (κ / (2 * coneNoZeroConst p * C ^ 2)) (p.thetaK / C)) :
    (κ / 2) * ‖c‖ ^ 2 ≤ ‖S c‖ ∧ S c ≠ 0 := by
  rcases hc_cone with ⟨r, hr_pos, u, huK, rfl⟩
  have hu_norm : ‖u‖ = 1 := hK huK
  have hrc_norm : ‖r • u‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one]
  have hc_ne : r • u ≠ 0 := by rw [← norm_ne_zero_iff, hrc_norm]; exact hr_pos.ne'
  obtain ⟨hT1, herr_K5⟩ := one_loop_error_le_coneNoZeroConst p hC hc_ne
    (hc_le.trans (min_le_right _ _))
  have hrem : ‖S (r • u) - homogPartVec B 2 (r • u)‖ ≤
      coneNoZeroConst p * C ^ 2 * ‖r • u‖ ^ 3 :=
    (hS (r • u) hc_ne hT1).trans herr_K5
  have hb2_ge : κ * ‖r • u‖ ^ 2 ≤ ‖homogPartVec B 2 (r • u)‖ := by
    rw [norm_homogPartVec_smul, abs_of_nonneg hr_pos.le, hrc_norm, mul_comm]
    exact mul_le_mul_of_nonneg_left (hκ u huK) (sq_nonneg r)
  have hK5_pos : 0 < coneNoZeroConst p := coneNoZeroConst_pos p
  have hcubic_le : coneNoZeroConst p * C ^ 2 * ‖r • u‖ ^ 3 ≤ (κ / 2) * ‖r • u‖ ^ 2 := by
    have h1 : ‖r • u‖ ≤ κ / (2 * coneNoZeroConst p * C ^ 2) := hc_le.trans (min_le_left _ _)
    have h2 : coneNoZeroConst p * C ^ 2 * ‖r • u‖ ≤ κ / 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * coneNoZeroConst p * C ^ 2)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    calc
      coneNoZeroConst p * C ^ 2 * ‖r • u‖ ^ 3
          = (coneNoZeroConst p * C ^ 2 * ‖r • u‖) * ‖r • u‖ ^ 2 := by ring
      _ ≤ (κ / 2) * ‖r • u‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have htri : ‖homogPartVec B 2 (r • u)‖ ≤
      ‖S (r • u)‖ + ‖S (r • u) - homogPartVec B 2 (r • u)‖ := by
    calc
      ‖homogPartVec B 2 (r • u)‖
          = ‖S (r • u) - (S (r • u) - homogPartVec B 2 (r • u))‖ := by abel_nf
      _ ≤ ‖S (r • u)‖ + ‖S (r • u) - homogPartVec B 2 (r • u)‖ := norm_sub_le _ _
  have hmain : (κ / 2) * ‖r • u‖ ^ 2 ≤ ‖S (r • u)‖ := by linarith
  have hpos : 0 < (κ / 2) * ‖r • u‖ ^ 2 := by rw [hrc_norm]; positivity
  exact ⟨hmain, norm_ne_zero_iff.mp (hpos.trans_le hmain).ne'⟩

/-- Vector one-loop remainder estimate for `summationRuleVec C p.k p.θ B` and simplified cubic
bound on $\{\|\mathbf{c}\|_\infty \le \vartheta_k / C\}$. -/
theorem norm_summationRuleVec_sub_homogPartVec_two_le (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B) :
    (∀ c : Fin 4 → ℝ, c ≠ 0 → 1 ≤ cutHeight C p.k p.θ c →
      ‖summationRuleVec C p.k p.θ B c - homogPartVec B 2 c‖ ≤
        40 * lambdaMajorant p.θ * C ^ 2 * ‖c‖ ^ 3 +
          (gMajorant p.θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C p.k p.θ c)) ∧
      (∀ c : Fin 4 → ℝ, ‖c‖ ≤ p.thetaK / C →
        ‖summationRuleVec C p.k p.θ B c - homogPartVec B 2 c‖ ≤
          coneNoZeroConst p * C ^ 2 * ‖c‖ ^ 3) := by
  have h1 : ∀ c : Fin 4 → ℝ, c ≠ 0 → 1 ≤ cutHeight C p.k p.θ c →
      ‖summationRuleVec C p.k p.θ B c - homogPartVec B 2 c‖ ≤
        40 * lambdaMajorant p.θ * C ^ 2 * ‖c‖ ^ 3 +
          (gMajorant p.θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C p.k p.θ c) := by
    intro c hc hT
    have hlam : 0 ≤ lambdaMajorant p.θ := lambdaMajorant_nonneg p.hθ₀.le p.hθ₁
    have hg : 0 ≤ gMajorant p.θ := gMajorant_nonneg p.hθ₀.le p.hθ₁
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Pi.sub_apply, summationRuleVec_apply, homogPartVec_apply, Real.norm_eq_abs]
    exact one_loop_remainder_bound hC p.hk p.hθ₀ p.hθ₁ (hB i) hc hT
  refine ⟨h1, fun c hc_le ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; rw [summationRuleVec_zero, homogPartVec_zero B (by decide : 0 < 2)]; simp
  · obtain ⟨hT1, herr⟩ := one_loop_error_le_coneNoZeroConst p hC hc hc_le
    exact (h1 c hc hT1).trans herr

/-- Absence of nontrivial fixed points of the summed RG vector field on any open cone over
$\mathcal{K} \subseteq \{\|\mathbf{u}\|_\infty = 1\}$ where the one-loop part satisfies
$\|\mathbf{b}_2(\mathbf{u})\|_\infty \ge \kappa > 0$. -/
theorem rgFlow_no_fixed_point_on_cone (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {K : Set (Fin 4 → ℝ)} (hK : K ⊆ {u : Fin 4 → ℝ | ‖u‖ = 1})
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ : ∀ u ∈ K, κ ≤ ‖homogPartVec B 2 u‖)
    {c : Fin 4 → ℝ} (hc_cone : ∃ r : ℝ, 0 < r ∧ ∃ u ∈ K, c = r • u)
    (hc_le : ‖c‖ ≤ min (κ / (2 * coneNoZeroConst p * C ^ 2)) (p.thetaK / C)) :
    (κ / 2) * ‖c‖ ^ 2 ≤ ‖summationRuleVec C p.k p.θ B c‖ ∧
      summationRuleVec C p.k p.θ B c ≠ 0 :=
  no_fixed_point_on_cone_of_remainder p hC B
    (norm_summationRuleVec_sub_homogPartVec_two_le p hC hB).1 hK hκ_pos hκ hc_cone hc_le

/-- Infimum formulation of `rgFlow_no_fixed_point_on_cone` with
$\kappa := \inf_{\mathbf{u} \in \mathcal{K}} \|\mathbf{b}_2(\mathbf{u})\|_\infty > 0$. -/
theorem rgFlow_no_fixed_point_on_cone_sInf (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {K : Set (Fin 4 → ℝ)} (hK : K ⊆ {u : Fin 4 → ℝ | ‖u‖ = 1})
    (hκ_pos : 0 < sInf ((fun u : Fin 4 → ℝ ↦ ‖homogPartVec B 2 u‖) '' K))
    {c : Fin 4 → ℝ} (hc_cone : ∃ r : ℝ, 0 < r ∧ ∃ u ∈ K, c = r • u)
    (hc_le : ‖c‖ ≤
      min (sInf ((fun u : Fin 4 → ℝ ↦ ‖homogPartVec B 2 u‖) '' K) /
        (2 * coneNoZeroConst p * C ^ 2)) (p.thetaK / C)) :
    (sInf ((fun u : Fin 4 → ℝ ↦ ‖homogPartVec B 2 u‖) '' K) / 2) * ‖c‖ ^ 2 ≤
        ‖summationRuleVec C p.k p.θ B c‖ ∧
      summationRuleVec C p.k p.θ B c ≠ 0 :=
  rgFlow_no_fixed_point_on_cone p hC hB hK hκ_pos
    (fun u hu ↦ csInf_le ⟨0, by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg _⟩ ⟨u, hu, rfl⟩)
    hc_cone hc_le

end NoFixedPointOnCone

/-! ### Non-Amplification of Nonperturbative Ambiguity (`cor:amplify`) -/

section NonAmplification

private lemma rgFlow_non_amplification_nonneg (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {S' : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {r Δ : ℝ} (hr : 0 < r)
    (hΔ : ∀ x : Fin 4 → ℝ, ‖x‖ ≤ r → ‖summationRuleVec C p.k p.θ B x - S' x‖ ≤ Δ)
    {t : ℝ} (ht0 : 0 ≤ t) {c c' : ℝ → Fin 4 → ℝ} (h0 : c 0 = c' 0)
    (hc : ∀ s ∈ Set.Icc 0 t, HasDerivAt c (summationRuleVec C p.k p.θ B (c s)) s)
    (hc' : ∀ s ∈ Set.Icc 0 t, HasDerivAt c' (S' (c' s)) s)
    (hball : ∀ s ∈ Set.Icc 0 t, ‖c s‖ ≤ r ∧ ‖c' s‖ ≤ r) :
    ‖c t - c' t‖ ≤
      (Δ / (fieldLipschitzConst p * C * r)) *
        (Real.exp (fieldLipschitzConst p * C * r * t) - 1) := by
  set K : ℝ := fieldLipschitzConst p * C * r
  have hK_pos : 0 < K := mul_pos (mul_pos (fieldLipschitzConst_pos p) hC) hr
  let f : ℝ → Fin 4 → ℝ := fun s ↦ c s - c' s
  let f' : ℝ → Fin 4 → ℝ := fun s ↦ summationRuleVec C p.k p.θ B (c s) - S' (c' s)
  have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
    fun s hs ↦ ((hc s hs).sub (hc' s hs)).continuousAt.continuousWithinAt
  have hf'_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt f (f' s) (Set.Ici s) s :=
    fun s hs ↦ ((hc s ⟨hs.1, hs.2.le⟩).sub (hc' s ⟨hs.1, hs.2.le⟩)).hasDerivWithinAt
  have hf0 : ‖f 0‖ ≤ 0 := by simp [f, h0]
  have hf'_bound : ∀ s ∈ Set.Ico 0 t, ‖f' s‖ ≤ K * ‖f s‖ + Δ := by
    intro s hs
    rcases hball s ⟨hs.1, hs.2.le⟩ with ⟨hcs, hc's⟩
    calc
      ‖f' s‖ = ‖(summationRuleVec C p.k p.θ B (c s) - summationRuleVec C p.k p.θ B (c' s)) +
                  (summationRuleVec C p.k p.θ B (c' s) - S' (c' s))‖ := by
              dsimp [f']; abel_nf
      _ ≤ ‖summationRuleVec C p.k p.θ B (c s) - summationRuleVec C p.k p.θ B (c' s)‖ +
            ‖summationRuleVec C p.k p.θ B (c' s) - S' (c' s)‖ := norm_add_le _ _
      _ ≤ K * ‖c s - c' s‖ + Δ :=
            add_le_add (norm_summationRuleVec_sub_le_of_norm_le p hC hB hcs hc's) (hΔ (c' s) hc's)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hf_cont hf'_deriv hf0 hf'_bound
    t ⟨ht0, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hK_pos.ne'] at hgron
  dsimp only [f] at hgron
  simpa using hgron

/-- Grönwall stability and non-amplification of vector-field perturbations: if
$\sup_{\|\mathbf{x}\|_\infty \le r} \|\mathcal{S}\mathbf{B}(\mathbf{x}) - S'(\mathbf{x})\|_\infty
\le \Delta$ ($r > 0$), and $\mathbf{c}, \mathbf{c}'$ solve $\dot{\mathbf{c}} =
\mathcal{S}\mathbf{B}(\mathbf{c})$ and $\dot{\mathbf{c}}' = S'(\mathbf{c}')$ on the closed segment
between $0$ and $t$ from $\mathbf{c}(0) = \mathbf{c}'(0)$ while remaining in
$\{\|\mathbf{x}\|_\infty \le r\}$, then
$$\|\mathbf{c}(t) - \mathbf{c}'(t)\|_\infty \le
  \frac{\Delta}{L(k, \vartheta) C r} \left(e^{L(k, \vartheta) C r |t|} - 1\right).$$ -/
theorem rgFlow_non_amplification (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {S' : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {r Δ : ℝ} (hr : 0 < r)
    (hΔ : ∀ x : Fin 4 → ℝ, ‖x‖ ≤ r → ‖summationRuleVec C p.k p.θ B x - S' x‖ ≤ Δ)
    {t : ℝ} {c c' : ℝ → Fin 4 → ℝ} (h0 : c 0 = c' 0)
    (hc : ∀ s ∈ Set.uIcc 0 t, HasDerivAt c (summationRuleVec C p.k p.θ B (c s)) s)
    (hc' : ∀ s ∈ Set.uIcc 0 t, HasDerivAt c' (S' (c' s)) s)
    (hball : ∀ s ∈ Set.uIcc 0 t, ‖c s‖ ≤ r ∧ ‖c' s‖ ≤ r) :
    ‖c t - c' t‖ ≤
      (Δ / (fieldLipschitzConst p * C * r)) *
        (Real.exp (fieldLipschitzConst p * C * r * |t|) - 1) := by
  rcases le_or_gt 0 t with ht0 | ht_neg
  · rw [Set.uIcc_of_le ht0] at hc hc' hball
    rw [abs_of_nonneg ht0]
    exact rgFlow_non_amplification_nonneg p hC hB hr hΔ ht0 h0 hc hc' hball
  · rw [Set.uIcc_of_ge ht_neg.le] at hc hc' hball
    let d : ℝ → Fin 4 → ℝ := fun s ↦ c (-s)
    let d' : ℝ → Fin 4 → ℝ := fun s ↦ c' (-s)
    have hΔ_neg : ∀ x : Fin 4 → ℝ, ‖x‖ ≤ r →
        ‖summationRuleVec C p.k p.θ (-B) x - (-S' x)‖ ≤ Δ := fun x hx ↦ by
      rw [summationRuleVec_neg,
        show -summationRuleVec C p.k p.θ B x - -S' x = -(summationRuleVec C p.k p.θ B x - S' x)
          by abel,
        norm_neg]
      exact hΔ x hx
    have hd_sol : ∀ s ∈ Set.Icc 0 (-t),
        HasDerivAt d (summationRuleVec C p.k p.θ (-B) (d s)) s := fun s hs ↦ by
      have hcomp := (hc (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s (hasDerivAt_neg s)
      convert hcomp
      · rfl
      · simp [d, summationRuleVec_neg]
    have hd'_sol : ∀ s ∈ Set.Icc 0 (-t), HasDerivAt d' (-S' (d' s)) s := fun s hs ↦ by
      have hcomp := (hc' (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s (hasDerivAt_neg s)
      convert hcomp
      · rfl
      · simp [d']
    have hrev := rgFlow_non_amplification_nonneg p hC (isAdmissibleBetaVec_neg hB)
      (S' := fun x ↦ -S' x) hr hΔ_neg (by linarith : 0 ≤ -t) (by simpa [d, d'] using h0)
      hd_sol hd'_sol fun s hs ↦ hball (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [d, d', abs_of_neg ht_neg] using hrev

/-- Uniform coupling-independent bound on the Grönwall amplification factor over perturbative
renormalisation-group times $|t| \le (10 \Lambda(\vartheta) C r)^{-1}$:
$e^{L(k, \vartheta) C r |t|} \le e^{L(k, \vartheta) / (10 \Lambda(\vartheta))}$. -/
theorem rgFlow_amplification_factor_le (p : AdmissibleParams) {C : ℝ} (hC : 0 < C)
    {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ 1 / (10 * lambdaMajorant p.θ * C * r)) :
    Real.exp (fieldLipschitzConst p * C * r * |t|) ≤
      Real.exp (fieldLipschitzConst p / (10 * lambdaMajorant p.θ)) := by
  have hL : 0 < fieldLipschitzConst p := fieldLipschitzConst_pos p
  have hlam : 0 < lambdaMajorant p.θ := lambdaMajorant_pos p.hθ₀.le p.hθ₁
  apply Real.exp_le_exp.mpr
  calc
    fieldLipschitzConst p * C * r * |t|
        ≤ fieldLipschitzConst p * C * r * (1 / (10 * lambdaMajorant p.θ * C * r)) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
    _ = fieldLipschitzConst p / (10 * lambdaMajorant p.θ) := by
          field_simp [hC.ne', hr.ne', hlam.ne']

private lemma rpow_mul_exp_neg_le_self {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    u ^ a * Real.exp (-b * u) ≤ (a / (Real.exp 1 * b)) ^ a := by
  have hlog : Real.log (b * u / a) ≤ b * u / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hmul : a * Real.log (b * u / a) ≤ b * u - a := by
    have h1 := mul_le_mul_of_nonneg_left hlog ha.le
    have h2 : a * (b * u / a - 1) = b * u - a := by field_simp [ha.ne']
    linarith
  have hbase_pos : 0 < a / (Real.exp 1 * b) := by positivity
  have hexp_ineq : a * Real.log u - b * u ≤ a * Real.log (a / (Real.exp 1 * b)) := by
    have hlog1 : Real.log (b * u / a) = Real.log b + Real.log u - Real.log a := by
      rw [Real.log_div (mul_pos hb hu).ne' ha.ne', Real.log_mul hb.ne' hu.ne']
    have hlog2 : Real.log (a / (Real.exp 1 * b)) = Real.log a - 1 - Real.log b := by
      rw [Real.log_div ha.ne' (mul_pos (Real.exp_pos 1) hb).ne',
        Real.log_mul (Real.exp_pos 1).ne' hb.ne', Real.log_exp]
      ring
    rw [hlog1] at hmul; rw [hlog2]; linarith
  have hexp := Real.exp_le_exp.mpr hexp_ineq
  have hlhs : Real.exp (a * Real.log u - b * u) = u ^ a * Real.exp (-b * u) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm a (Real.log u), ← Real.rpow_def_of_pos hu, neg_mul]
  have hrhs : Real.exp (a * Real.log (a / (Real.exp 1 * b))) = (a / (Real.exp 1 * b)) ^ a := by
    rw [mul_comm a, ← Real.rpow_def_of_pos hbase_pos]
  rwa [hlhs, hrhs] at hexp

/-- Uniform sup-norm bound on $\overline{B}_\infty(0, r)$ between two admissible summation rules
$(k, \vartheta)$ and $(k', \vartheta')$ at any exponential rate $0 \le \eta < \min\{\vartheta_k,
\vartheta'_{k'}\}$ when $C r \le \min\{\min\{\vartheta_k, \vartheta'_{k'}\}, 1 - \max\{\vartheta,
\vartheta'\}\}$. -/
theorem norm_summationRuleVec_sub_param_indep_le (p p' : AdmissibleParams)
    {C : ℝ} (hC : 0 < C) {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {η r : ℝ} (hη₀ : 0 ≤ η) (hη : η < min p.thetaK p'.thetaK)
    (hCr : C * r ≤ min (min p.thetaK p'.thetaK) (1 - max p.θ p'.θ))
    {c : Fin 4 → ℝ} (hc : ‖c‖ ≤ r) :
    ‖summationRuleVec C p.k p.θ B c - summationRuleVec C p'.k p'.θ B c‖ ≤
      (2 * (gMajorant (max p.θ p'.θ) + 139 * lambdaMajorant (max p.θ p'.θ) *
          (5 / (2 * Real.exp 1 * (min p.thetaK p'.thetaK - η))) ^ ((5 : ℝ) / 2)) / C) *
        Real.exp (-η / (C * r)) := by
  set θmin : ℝ := min p.thetaK p'.thetaK
  set θmax : ℝ := max p.θ p'.θ
  have hθmax₀ : 0 < θmax := p.hθ₀.trans_le (le_max_left _ _)
  have hθmax₁ : θmax < 1 := max_lt p.hθ₁ p'.hθ₁
  have hg_nn : 0 ≤ gMajorant θmax := gMajorant_nonneg hθmax₀.le hθmax₁
  have hlam_nn : 0 ≤ lambdaMajorant θmax := lambdaMajorant_nonneg hθmax₀.le hθmax₁
  have hsub_pos : 0 < θmin - η := sub_pos.mpr hη
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Pi.sub_apply, summationRuleVec_apply, summationRuleVec_apply, Real.norm_eq_abs]
  by_cases hc0 : c = 0
  · subst hc0; simp only [summationRule_zero, sub_self, abs_zero]; positivity
  · set x : ℝ := C * ‖c‖
    have hx0 : 0 < x := mul_pos hC (norm_pos_iff.mpr hc0)
    have hxr : x ≤ C * r := mul_le_mul_of_nonneg_left hc hC.le
    have hparam := summationRule_param_indep hC p.hk p'.hk p.hθ₀ p.hθ₁ p'.hθ₀ p'.hθ₁ (hB i) hx0
      (by
        rw [← AdmissibleParams.thetaK_def p, ← AdmissibleParams.thetaK_def p']
        exact hxr.trans hCr)
    rw [← AdmissibleParams.thetaK_def p, ← AdmissibleParams.thetaK_def p'] at hparam
    have hexp_split : Real.exp (-θmin / x) =
        Real.exp (-(θmin - η) / x) * Real.exp (-η / x) := by rw [← Real.exp_add]; congr 1; ring
    have hexp_xr : Real.exp (-η / x) ≤ Real.exp (-η / (C * r)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hη₀ hx0 hxr
    have hexp_θmin : Real.exp (-θmin / x) ≤ Real.exp (-η / (C * r)) :=
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hη.le) hx0.le)).trans hexp_xr
    have hrpow_le : x ^ (-(5 : ℝ) / 2) * Real.exp (-(θmin - η) / x) ≤
        (5 / (2 * Real.exp 1 * (θmin - η))) ^ ((5 : ℝ) / 2) := by
      have hsup := rpow_mul_exp_neg_le_self (a := (5 : ℝ) / 2) (b := θmin - η) (u := x⁻¹)
        (by norm_num) hsub_pos (inv_pos.mpr hx0)
      have hu : (x⁻¹) ^ ((5 : ℝ) / 2) = x ^ (-(5 : ℝ) / 2) := by
        rw [Real.inv_rpow hx0.le, neg_div, Real.rpow_neg hx0.le]
      have hbase : ((5 : ℝ) / 2) / (Real.exp 1 * (θmin - η)) =
          5 / (2 * Real.exp 1 * (θmin - η)) := by rw [div_div]; ring
      rwa [hu, show -(θmin - η) * x⁻¹ = -(θmin - η) / x by ring, hbase] at hsup
    calc
      |summationRule C p.k p.θ (B i) c - summationRule C p'.k p'.θ (B i) c|
          ≤ (2 * (gMajorant θmax + 139 * lambdaMajorant θmax * x ^ (-(5 : ℝ) / 2)) / C) *
              Real.exp (-θmin / x) := hparam
      _ = (2 * gMajorant θmax / C) * Real.exp (-θmin / x) +
            (2 * 139 * lambdaMajorant θmax / C) *
              (x ^ (-(5 : ℝ) / 2) * Real.exp (-(θmin - η) / x)) * Real.exp (-η / x) := by
            rw [hexp_split]; ring
      _ ≤ (2 * gMajorant θmax / C) * Real.exp (-η / (C * r)) +
            (2 * 139 * lambdaMajorant θmax / C) *
              (5 / (2 * Real.exp 1 * (θmin - η))) ^ ((5 : ℝ) / 2) *
                Real.exp (-η / (C * r)) := by gcongr
      _ = _ := by ring

/-- Concrete non-amplification between the RG flows generated by two admissible summation rules
$(k, \vartheta)$ and $(k', \vartheta')$ at any exponential rate $0 \le \eta < \min\{\vartheta_k,
\vartheta'_{k'}\}$. -/
theorem rgFlow_param_indep_non_amplification (p p' : AdmissibleParams)
    {C : ℝ} (hC : 0 < C) {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {η r : ℝ} (hη₀ : 0 ≤ η) (hη : η < min p.thetaK p'.thetaK) (hr : 0 < r)
    (hCr : C * r ≤ min (min p.thetaK p'.thetaK) (1 - max p.θ p'.θ))
    {t : ℝ} {c c' : ℝ → Fin 4 → ℝ} (h0 : c 0 = c' 0)
    (hc : ∀ s ∈ Set.uIcc 0 t, HasDerivAt c (summationRuleVec C p.k p.θ B (c s)) s)
    (hc' : ∀ s ∈ Set.uIcc 0 t, HasDerivAt c' (summationRuleVec C p'.k p'.θ B (c' s)) s)
    (hball : ∀ s ∈ Set.uIcc 0 t, ‖c s‖ ≤ r ∧ ‖c' s‖ ≤ r) :
    let Δ := (2 * (gMajorant (max p.θ p'.θ) + 139 * lambdaMajorant (max p.θ p'.θ) *
        (5 / (2 * Real.exp 1 * (min p.thetaK p'.thetaK - η))) ^ ((5 : ℝ) / 2)) / C) *
      Real.exp (-η / (C * r))
    ‖c t - c' t‖ ≤
      (Δ / (fieldLipschitzConst p * C * r)) *
        (Real.exp (fieldLipschitzConst p * C * r * |t|) - 1) :=
  rgFlow_non_amplification p hC hB hr
    (fun _ hx ↦ norm_summationRuleVec_sub_param_indep_le p p' hC hB hη₀ hη hCr hx)
    h0 hc hc' hball

end NonAmplification

end Papers.arxiv_2609_29605
