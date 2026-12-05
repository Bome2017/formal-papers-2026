module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton P. Barnes and Alex Dytso,
   "Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator",
   arXiv:2605.07107v4, https://arxiv.org/abs/2605.07107v4.
   Original paper copyright (c) 2026 the author(s), licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07107.Defs
public import Papers.arxiv_2605_07107.Concentration
public import Papers.arxiv_2605_07107.Examples
public import Papers.arxiv_2605_07107.KLBounds
public import Papers.arxiv_2605_07107.EntropicCLT

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Unconditional Intended-Domain Non-Vacuity Witnesses for Theorem 1 and Corollary 1

Constructs unconditional, non-degenerate, intended-domain witness theorems instantiating the main
theorems of Barnes and Dytso (`arXiv:2605.07107v4`):

1. **Logistic Location Family Instantiation of Theorem 1** (`logisticPDF_theorem1_witness`):
   Proves Bartlett's second identity (`bartlett_logisticPDF`), strict population KL identifiability
   (`expectedLogLikelihood_logisticPDF_lt_self`), existence of a continuous compact-domain MLE
   selector (`exists_continuous_isMLEOn_logisticPDF`), and all conclusions of Theorem 1
   (`IsUniformSubGaussianSeq`, `TendstoInDistribution` to $\mathcal{N}(0, 1)$, and convergence of
   all absolute and integer moments) on $K = [-1, 1]$ around $\theta_0 = 0$.
2. **Gaussian Variance-Sequence Witness for Corollary 1** (`corollary1_gaussian_variance_witness`):
   Verifies that $p_n(z) = \phi_{0, 1 + 1/(n+1)}(z)$ satisfies `IsProbabilityDensity`,
   `HasUniformBoundedFisherInfo` ($N_0 = 0, I_0 = 1$), `HasUniformBoundedDensityDeriv`
   ($N_0 = 0, R = 1$), and $D(p_n \| \phi) \to 0$ via both branches of
   `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity_of_moments`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_07107

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Logistic Location Family Witness for Theorem 1 -/

/-- Bartlett's second identity for the logistic location family:
$$\mathbb{E}_{\theta_0}\bigl[s'_{\theta_0}(X) + s_{\theta_0}(X)^2\bigr] = 0.$$ -/
theorem bartlett_logisticPDF (θ₀ : ℝ) :
    ∫ x, (scoreDerivFun logisticPDF θ₀ x + (scoreFun logisticPDF θ₀ x) ^ 2)
      ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x))) = 0 := by
  set P₀ := volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x))
  have _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_withDensity_logisticPDF θ₀
  have h_pt : ∀ x : ℝ,
      scoreDerivFun logisticPDF θ₀ x + (scoreFun logisticPDF θ₀ x) ^ 2 =
        1 + 3 * scoreDerivFun logisticPDF θ₀ x := fun x ↦ by
    rw [scoreDerivFun_logisticPDF_eq_neg_two_mul, scoreFun_logisticPDF_eq_div, logisticPDF_def]
    have h_pos : 0 < 1 + Real.exp (-(x - θ₀)) := by positivity
    field_simp [h_pos.ne']; ring
  have h_meas : Measurable (scoreDerivFun logisticPDF θ₀) := by
    rw [show scoreDerivFun logisticPDF θ₀ = fun x ↦ -2 * logisticPDF θ₀ x from
      funext (scoreDerivFun_logisticPDF_eq_neg_two_mul θ₀)]
    exact (measurable_logisticPDF θ₀).const_mul (-2)
  have h_int : Integrable (scoreDerivFun logisticPDF θ₀) P₀ :=
    Integrable.of_bound h_meas.aestronglyMeasurable (1 / 2)
      (ae_of_all P₀ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_scoreDerivFun_logisticPDF_le_half θ₀ x)
  simp_rw [h_pt]
  rw [integral_add (integrable_const (1 : ℝ)) (h_int.const_mul 3), integral_const,
    integral_const_mul]
  simp only [probReal_univ, one_smul]
  have h_fish := modelFisherInfo_logisticPDF_eq θ₀
  rw [modelFisherInfo_def] at h_fish
  linarith

private lemma integrable_exp_neg_half_abs (θ₀ : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-|x - θ₀| / 2)) volume := by
  have h_zero : Integrable (fun x : ℝ ↦ Real.exp (-|x| / 2)) volume := by
    have h_iic : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x| / 2)) (Set.Iic 0) volume :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).congr_fun
        (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic
    have h_ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x| / 2)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).congr_fun
        (fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx]; ring_nf) measurableSet_Ioi
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact h_iic.union h_ioi
  simpa using h_zero.comp_sub_right θ₀

private lemma logisticPDF_le_exp_neg_abs (θ₀ x : ℝ) :
    logisticPDF θ₀ x ≤ Real.exp (-|x - θ₀|) := by
  rw [logisticPDF_def]
  have h_pos : 0 < 1 + Real.exp (-(x - θ₀)) := by positivity
  by_cases hx : 0 ≤ x - θ₀
  · rw [abs_of_nonneg hx]
    exact div_le_self (Real.exp_nonneg _) (by nlinarith [Real.exp_nonneg (-(x - θ₀))])
  · rw [abs_of_neg (lt_of_not_ge hx), neg_neg]
    have h_sq_ge : (Real.exp (-(x - θ₀))) ^ 2 ≤ (1 + Real.exp (-(x - θ₀))) ^ 2 := by
      nlinarith [Real.exp_nonneg (-(x - θ₀))]
    refine (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) h_sq_ge).trans_eq ?_
    rw [sq, div_mul_cancel_left₀ (Real.exp_ne_zero _), ← Real.exp_neg, neg_neg]

private lemma integrable_log_logisticPDF (θ₀ θ : ℝ) :
    Integrable (fun x ↦ Real.log (logisticPDF θ x))
      (volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x))) := by
  set P₀ := volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x))
  have _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_withDensity_logisticPDF θ₀
  have h_int₀ : Integrable (fun x ↦ Real.log (logisticPDF θ₀ x)) P₀ := by
    rw [integrable_real_withDensity_iff_of_isProbabilityDensity
      (isProbabilityDensity_logisticPDF θ₀)]
    have h_meas : AEStronglyMeasurable
        (fun x ↦ Real.log (logisticPDF θ₀ x) * logisticPDF θ₀ x) volume :=
      (((continuous_logisticPDF θ₀).log fun x ↦ (logisticPDF_pos θ₀ x).ne').mul
        (continuous_logisticPDF θ₀)).aestronglyMeasurable
    refine ((integrable_exp_neg_half_abs θ₀).const_mul (6 + 2 * Real.log 2)).mono'
      h_meas (ae_of_all volume fun x ↦ ?_)
    have h_log_bd : |Real.log (logisticPDF θ₀ x)| ≤ 3 * |x - θ₀| + 2 * Real.log 2 := by
      rw [log_logisticPDF]
      have h_le_exp : 1 + Real.exp (-(x - θ₀)) ≤ 2 * Real.exp |x - θ₀| := by
        have h1 : (1 : ℝ) ≤ Real.exp |x - θ₀| := Real.one_le_exp (abs_nonneg _)
        have h2 : Real.exp (-(x - θ₀)) ≤ Real.exp |x - θ₀| :=
          Real.exp_le_exp.mpr (by rw [← abs_neg (x - θ₀)]; exact le_abs_self _)
        linarith
      have h_log1_nn := Real.log_nonneg (x := 1 + Real.exp (-(x - θ₀)))
        (by linarith [Real.exp_nonneg (-(x - θ₀))])
      have h_log1_le : Real.log (1 + Real.exp (-(x - θ₀))) ≤ Real.log 2 + |x - θ₀| :=
        (Real.log_le_log (by positivity) h_le_exp).trans_eq
          (by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp])
      have h_abs1 : |-(x - θ₀)| = |x - θ₀| := abs_neg _
      have h_abs2 : |2 * Real.log (1 + Real.exp (-(x - θ₀)))| ≤ 2 * Real.log 2 + 2 * |x - θ₀| := by
        rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg h_log1_nn]; linarith
      exact (abs_sub _ _).trans (by linarith)
    have h_y_exp : |x - θ₀| * Real.exp (-|x - θ₀|) ≤ 2 * Real.exp (-|x - θ₀| / 2) := by
      have h1 : |x - θ₀| ≤ 2 * Real.exp (|x - θ₀| / 2) := by
        linarith [Real.add_one_le_exp (|x - θ₀| / 2)]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    have h_exp_le : Real.exp (-|x - θ₀|) ≤ Real.exp (-|x - θ₀| / 2) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg (x - θ₀)])
    have h_log2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (logisticPDF_pos θ₀ x)]
    have h1 := (mul_le_mul h_log_bd (logisticPDF_le_exp_neg_abs θ₀ x)
      (logisticPDF_nonneg θ₀ x) (by positivity)).trans_eq (by ring :
      (3 * |x - θ₀| + 2 * Real.log 2) * Real.exp (-|x - θ₀|) =
        3 * (|x - θ₀| * Real.exp (-|x - θ₀|)) + 2 * Real.log 2 * Real.exp (-|x - θ₀|))
    have h2 := mul_le_mul_of_nonneg_left h_y_exp (by norm_num : (0 : ℝ) ≤ 3)
    have h3 := mul_le_mul_of_nonneg_left h_exp_le (by positivity : 0 ≤ 2 * Real.log 2)
    linarith
  have h_meas : AEStronglyMeasurable (fun x ↦ Real.log (logisticPDF θ x)) P₀ :=
    ((continuous_logisticPDF θ).log fun x ↦ (logisticPDF_pos θ x).ne').aestronglyMeasurable
  refine (h_int₀.abs.add (integrable_const |θ - θ₀|)).mono' h_meas (ae_of_all P₀ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  have h_sub := abs_log_logisticPDF_sub_le θ θ₀ x
  have h_tri := abs_add_le (Real.log (logisticPDF θ x) - Real.log (logisticPDF θ₀ x))
    (Real.log (logisticPDF θ₀ x))
  rw [sub_add_cancel] at h_tri; linarith

/-- Strict population log-likelihood identifiability for the logistic location family:
whenever $\theta \ne \theta_0$, $L(\theta) < L(\theta_0)$. -/
theorem expectedLogLikelihood_logisticPDF_lt_self (θ₀ θ : ℝ) (h : θ ≠ θ₀) :
    expectedLogLikelihood (volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x)))
      logisticPDF θ <
    expectedLogLikelihood (volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x)))
      logisticPDF θ₀ := by
  set P₀ := volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x))
  have h_int₀ := integrable_log_logisticPDF θ₀ θ₀
  have h_int := integrable_log_logisticPDF θ₀ θ
  let φ : ℝ → ℝ := fun x ↦
    (logisticPDF θ x - logisticPDF θ₀ x) +
      logisticPDF θ₀ x * (Real.log (logisticPDF θ₀ x) - Real.log (logisticPDF θ x))
  have hφ_cont : Continuous φ :=
    ((continuous_logisticPDF θ).sub (continuous_logisticPDF θ₀)).add
      ((continuous_logisticPDF θ₀).mul
        (((continuous_logisticPDF θ₀).log fun x ↦ (logisticPDF_pos θ₀ x).ne').sub
          ((continuous_logisticPDF θ).log fun x ↦ (logisticPDF_pos θ x).ne')))
  have h_log_int_vol : Integrable
      (fun x ↦ logisticPDF θ₀ x * (Real.log (logisticPDF θ₀ x) - Real.log (logisticPDF θ x)))
      volume :=
    ((integrable_real_withDensity_iff_of_isProbabilityDensity
      (isProbabilityDensity_logisticPDF θ₀) _).mp (h_int₀.sub h_int)).congr
      (ae_of_all volume fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have hφ_int : Integrable φ volume :=
    ((integrable_logisticPDF θ).sub (integrable_logisticPDF θ₀)).add h_log_int_vol
  have hφ_nn : ∀ x : ℝ, 0 ≤ φ x := fun x ↦ by
    have hlog := Real.log_le_sub_one_of_pos
      (div_pos (logisticPDF_pos θ x) (logisticPDF_pos θ₀ x))
    rw [Real.log_div (logisticPDF_pos θ x).ne' (logisticPDF_pos θ₀ x).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (logisticPDF_nonneg θ₀ x)
    have h_alg : logisticPDF θ₀ x * (logisticPDF θ x / logisticPDF θ₀ x - 1) =
        logisticPDF θ x - logisticPDF θ₀ x := by
      rw [mul_sub, mul_div_cancel₀ _ (logisticPDF_pos θ₀ x).ne', mul_one]
    dsimp only [φ]; linarith
  have h_ne_at : logisticPDF θ θ₀ ≠ logisticPDF θ₀ θ₀ := by
    rw [logisticPDF_def, logisticPDF_def, sub_self, neg_zero, Real.exp_zero]
    have h_exp_ne : Real.exp (-(θ₀ - θ)) ≠ 1 := fun heq ↦ by
      have hlog0 := congrArg Real.log heq
      rw [Real.log_exp, Real.log_one] at hlog0; exact h (by linarith)
    have h_sq_pos := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h_exp_ne))
    have h_den_pos : 0 < (1 + Real.exp (-(θ₀ - θ))) ^ 2 := by positivity
    intro heq
    have h_cross := (div_eq_div_iff h_den_pos.ne' (by norm_num)).mp heq
    linarith
  have hφ_pos_at : 0 < φ θ₀ := by
    have h_div_pos := div_pos (logisticPDF_pos θ θ₀) (logisticPDF_pos θ₀ θ₀)
    have h_div_ne : logisticPDF θ θ₀ / logisticPDF θ₀ θ₀ ≠ 1 :=
      fun heq ↦ h_ne_at ((div_eq_one_iff_eq (logisticPDF_pos θ₀ θ₀).ne').mp heq)
    have h_log_ne : Real.log (logisticPDF θ θ₀ / logisticPDF θ₀ θ₀) ≠ 0 := fun h0 ↦ by
      rcases Real.log_eq_zero.mp h0 with h1 | h1 | h1
      · exact h_div_pos.ne' h1
      · exact h_div_ne h1
      · linarith
    have hlog_lt : Real.log (logisticPDF θ θ₀ / logisticPDF θ₀ θ₀) <
        logisticPDF θ θ₀ / logisticPDF θ₀ θ₀ - 1 := by
      have hexp := Real.add_one_lt_exp h_log_ne; rw [Real.exp_log h_div_pos] at hexp; linarith
    rw [Real.log_div (logisticPDF_pos θ θ₀).ne' (logisticPDF_pos θ₀ θ₀).ne'] at hlog_lt
    have hmul := mul_lt_mul_of_pos_left hlog_lt (logisticPDF_pos θ₀ θ₀)
    have h_alg : logisticPDF θ₀ θ₀ * (logisticPDF θ θ₀ / logisticPDF θ₀ θ₀ - 1) =
        logisticPDF θ θ₀ - logisticPDF θ₀ θ₀ := by
      rw [mul_sub, mul_div_cancel₀ _ (logisticPDF_pos θ₀ θ₀).ne', mul_one]
    dsimp only [φ]; linarith
  have hφ_int_pos : 0 < ∫ x, φ x := by
    rw [integral_pos_iff_support_of_nonneg hφ_nn hφ_int]
    exact (isOpen_ne.preimage hφ_cont).measure_pos volume ⟨θ₀, hφ_pos_at.ne'⟩
  have h_eq : ∫ x, φ x =
      expectedLogLikelihood P₀ logisticPDF θ₀ - expectedLogLikelihood P₀ logisticPDF θ := by
    have h_sub_int : Integrable (fun x ↦ logisticPDF θ x - logisticPDF θ₀ x) volume :=
      (integrable_logisticPDF θ).sub (integrable_logisticPDF θ₀)
    dsimp only [φ]
    rw [integral_add h_sub_int h_log_int_vol,
      integral_sub (integrable_logisticPDF θ) (integrable_logisticPDF θ₀),
      integral_logisticPDF_eq_one θ, integral_logisticPDF_eq_one θ₀, sub_self, zero_add,
      expectedLogLikelihood_def, expectedLogLikelihood_def, ← integral_sub h_int₀ h_int,
      integral_real_withDensity_of_isProbabilityDensity (isProbabilityDensity_logisticPDF θ₀)]
    exact integral_congr_ae (ae_of_all volume fun x ↦ by dsimp only; ring)
  linarith

private lemma continuous_expectedLogLikelihood_logisticPDF (θ₀ : ℝ) :
    Continuous (expectedLogLikelihood
      (volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x))) logisticPDF) := by
  set P₀ := volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF θ₀ x))
  have _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_withDensity_logisticPDF θ₀
  refine LipschitzWith.continuous (K := 1) fun θ θ' ↦ ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), expectedLogLikelihood_def,
    expectedLogLikelihood_def,
    ← integral_sub (integrable_log_logisticPDF θ₀ θ) (integrable_log_logisticPDF θ₀ θ')]
  have h1 : |∫ x, (Real.log (logisticPDF θ x) - Real.log (logisticPDF θ' x)) ∂P₀| ≤
      ∫ x, |Real.log (logisticPDF θ x) - Real.log (logisticPDF θ' x)| ∂P₀ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x ↦ Real.log (logisticPDF θ x) - Real.log (logisticPDF θ' x))
  have h2 : (∫ x, |Real.log (logisticPDF θ x) - Real.log (logisticPDF θ' x)| ∂P₀) ≤
      ∫ _ : ℝ, |θ - θ'| ∂P₀ :=
    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
      (ae_of_all _ fun x ↦ by simpa only [one_mul] using abs_log_logisticPDF_sub_le θ θ' x)
  exact (h1.trans h2).trans_eq (by simp)

private lemma exists_maximizer_normLogLikelihood_logisticPDF (n : ℕ) (x : Fin n → ℝ) :
    ∃ θ_hat ∈ Set.Icc (-1 : ℝ) 1, ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
      normLogLikelihood logisticPDF n x θ ≤ normLogLikelihood logisticPDF n x θ_hat :=
  exists_maximizer_normLogLikelihood isCompact_Icc ⟨0, by norm_num⟩ logisticPDF n x
    fun i θ _ ↦ (hasDerivAt_log_logisticPDF θ (x i)).continuousAt.continuousWithinAt

private lemma empScore_logisticPDF_strictAnti {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    StrictAnti (empScore logisticPDF n x) := by
  refine strictAnti_of_deriv_neg fun θ ↦ ?_
  rw [deriv_empScore_eq_empScoreDeriv logisticPDF n x θ
    fun i ↦ (hasDerivAt_scoreFun_logisticPDF θ (x i)).differentiableAt, empScoreDeriv_def]
  refine mul_neg_of_pos_of_neg (inv_pos.mpr (Nat.cast_pos.mpr hn)) ?_
  refine Finset.sum_neg (fun i _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [scoreDerivFun_logisticPDF_eq_neg_two_mul]
  linarith [logisticPDF_pos θ (x i)]

private lemma empScore_logisticPDF_nonneg_of_gt_neg_one {n : ℕ} (x : Fin n → ℝ) {θ₀ : ℝ}
    (hmax : ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
      normLogLikelihood logisticPDF n x θ ≤ normLogLikelihood logisticPDF n x θ₀)
    (hgt : -1 < θ₀) (hle : θ₀ ≤ 1) :
    0 ≤ empScore logisticPDF n x θ₀ := by
  by_contra! h_neg
  have h_tend := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_normLogLikelihood logisticPDF n x θ₀
    fun i ↦ (hasDerivAt_log_logisticPDF θ₀ (x i)).differentiableAt)
  have h_lt : ∀ᶠ u in 𝓝[≠] θ₀, slope (normLogLikelihood logisticPDF n x) θ₀ u < 0 :=
    h_tend.eventually (gt_mem_nhds h_neg)
  have h_mem_Ioo : ∀ᶠ u in 𝓝[<] θ₀, u ∈ Set.Ioo (-1 : ℝ) θ₀ := Ioo_mem_nhdsLT hgt
  obtain ⟨u, hu_Ioo, hu_slope⟩ := (h_mem_Ioo.and (h_lt.filter_mono
    (nhdsWithin_mono θ₀ (s := Set.Iio θ₀) (t := {θ₀}ᶜ) fun _ h ↦ ne_of_lt h))).exists
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hu_Ioo.2), zero_mul] at hu_slope
  exact not_le_of_gt hu_slope (sub_nonpos.mpr (hmax u ⟨hu_Ioo.1.le, hu_Ioo.2.le.trans hle⟩))

private lemma empScore_logisticPDF_nonpos_of_lt_one {n : ℕ} (x : Fin n → ℝ) {θ₀ : ℝ}
    (hmax : ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
      normLogLikelihood logisticPDF n x θ ≤ normLogLikelihood logisticPDF n x θ₀)
    (hge : -1 ≤ θ₀) (hlt : θ₀ < 1) :
    empScore logisticPDF n x θ₀ ≤ 0 := by
  by_contra! h_pos
  have h_tend := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_normLogLikelihood logisticPDF n x θ₀
    fun i ↦ (hasDerivAt_log_logisticPDF θ₀ (x i)).differentiableAt)
  have h_gt : ∀ᶠ u in 𝓝[≠] θ₀, 0 < slope (normLogLikelihood logisticPDF n x) θ₀ u :=
    h_tend.eventually (lt_mem_nhds h_pos)
  have h_mem_Ioo : ∀ᶠ u in 𝓝[>] θ₀, u ∈ Set.Ioo θ₀ (1 : ℝ) := Ioo_mem_nhdsGT hlt
  obtain ⟨u, hu_Ioo, hu_slope⟩ := (h_mem_Ioo.and (h_gt.filter_mono
    (nhdsWithin_mono θ₀ (s := Set.Ioi θ₀) (t := {θ₀}ᶜ) fun _ h ↦ ne_of_gt h))).exists
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hu_Ioo.1), zero_mul] at hu_slope
  exact not_le_of_gt hu_slope (sub_nonpos.mpr (hmax u ⟨hge.trans hu_Ioo.1.le, hu_Ioo.2.le⟩))

private lemma continuous_empScore_logisticPDF_eval (n : ℕ) (θ : ℝ) :
    Continuous (fun y : Fin n → ℝ ↦ empScore logisticPDF n y θ) := by
  have h_eq : (fun y : Fin n → ℝ ↦ empScore logisticPDF n y θ) = fun y ↦ (n : ℝ)⁻¹ *
      ∑ i : Fin n, (1 - Real.exp (-(y i - θ))) / (1 + Real.exp (-(y i - θ))) := by
    ext y; simp only [empScore_def, scoreFun_logisticPDF_eq_div]
  rw [h_eq]
  have h_term (i : Fin n) : Continuous (fun y : Fin n → ℝ ↦
      (1 - Real.exp (-(y i - θ))) / (1 + Real.exp (-(y i - θ)))) := by
    have hi : Continuous (fun y : Fin n → ℝ ↦ Real.exp (-(y i - θ))) :=
      Real.continuous_exp.comp ((continuous_apply i).sub continuous_const).neg
    exact (continuous_const.sub hi).div (continuous_const.add hi) fun _ ↦ by positivity
  fun_prop

/-- For every sample size $n \ge 1$, there exists a continuous maximum likelihood estimator
$\widehat{\theta}_n : (\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{R}$ for the logistic location
family on the compact domain $K = [-1, 1]$. -/
theorem exists_continuous_isMLEOn_logisticPDF (n : ℕ) (hn : 1 ≤ n) :
    ∃ θ_hat : (Fin n → ℝ) → ℝ,
      Continuous θ_hat ∧ IsMLEOn (Set.Icc (-1 : ℝ) 1) logisticPDF n id θ_hat := by
  let θ_hat : (Fin n → ℝ) → ℝ :=
    fun x ↦ (exists_maximizer_normLogLikelihood_logisticPDF n x).choose
  have h_mle : IsMLEOn (Set.Icc (-1 : ℝ) 1) logisticPDF n id θ_hat :=
    fun x ↦ (exists_maximizer_normLogLikelihood_logisticPDF n x).choose_spec
  refine ⟨θ_hat, continuous_iff_continuousAt.mpr fun x ↦ ?_, h_mle⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  set θ₀ := θ_hat x
  obtain ⟨hθ₀_K, hθ₀_max⟩ := h_mle x
  have h_low : ∀ᶠ y in 𝓝 x, θ₀ - ε < θ_hat y := by
    by_cases h_bd : θ₀ - ε < -1
    · exact Eventually.of_forall fun y ↦ h_bd.trans_le (h_mle y).1.1
    · have hge : -1 ≤ θ₀ - ε := not_lt.mp h_bd
      have h_score₀ := empScore_logisticPDF_nonneg_of_gt_neg_one x hθ₀_max (by linarith) hθ₀_K.2
      have h_pos := h_score₀.trans_lt (empScore_logisticPDF_strictAnti hn x (by linarith :
        θ₀ - ε < θ₀))
      filter_upwards [(continuous_empScore_logisticPDF_eval n (θ₀ - ε)).continuousAt.eventually
        (lt_mem_nhds h_pos)] with y hy
      by_contra! hy_le
      have hy_nonpos := empScore_logisticPDF_nonpos_of_lt_one y (h_mle y).2 (h_mle y).1.1
        (hy_le.trans_lt (by linarith [hθ₀_K.2]))
      have hy_anti := (empScore_logisticPDF_strictAnti hn y).antitone hy_le
      linarith
  have h_high : ∀ᶠ y in 𝓝 x, θ_hat y < θ₀ + ε := by
    by_cases h_bd : 1 < θ₀ + ε
    · exact Eventually.of_forall fun y ↦ (h_mle y).1.2.trans_lt h_bd
    · have hle : θ₀ + ε ≤ 1 := not_lt.mp h_bd
      have h_score₀ := empScore_logisticPDF_nonpos_of_lt_one x hθ₀_max hθ₀_K.1 (by linarith)
      have h_neg := (empScore_logisticPDF_strictAnti hn x (by linarith :
        θ₀ < θ₀ + ε)).trans_le h_score₀
      filter_upwards [(continuous_empScore_logisticPDF_eval n (θ₀ + ε)).continuousAt.eventually
        (gt_mem_nhds h_neg)] with y hy
      by_contra! hy_ge
      have hy_nonneg := empScore_logisticPDF_nonneg_of_gt_neg_one y (h_mle y).2
        (lt_of_lt_of_le (by linarith [hθ₀_K.1]) hy_ge) (h_mle y).1.2
      have hy_anti := (empScore_logisticPDF_strictAnti hn y).antitone hy_ge
      linarith
  filter_upwards [h_low, h_high] with y hy1 hy2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- For every $n \in \mathbb{N}$, the $n$-fold product measure of the centered logistic
distribution on $\mathbb{R}^n$ is a probability measure. -/
theorem isProbabilityMeasure_pi_logisticPDF (n : ℕ) :
    IsProbabilityMeasure
      (Measure.pi (fun _ : Fin n ↦
        volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF 0 x)))) := by
  have _ : IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF 0 x))) :=
    isProbabilityMeasure_withDensity_logisticPDF 0
  exact inferInstance

/-- Unconditional intended-domain non-vacuity witness for **Theorem 1**
using the logistic location family (`logisticPDF`) on $K = [-1, 1]$ with $\theta_0 = 0$: there
exists a continuous MLE sequence $\widehat{\theta}_n$ for $n \ge 1$ such that the normalized error
$Z_n = \sqrt{I_X(0) n}\,\widehat{\theta}_n$ (with $I_X(0) = 1/3$) is $O(1)$ sub-Gaussian,
converges in distribution to $\mathcal{N}(0, 1)$, and has all absolute and integer moments
converging to those of $\mathcal{N}(0, 1)$. -/
theorem logisticPDF_theorem1_witness :
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    let P₀ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF 0 x))
    let P : ∀ n, Measure (Fin n → ℝ) := fun n ↦ Measure.pi (fun _ : Fin n ↦ P₀)
    let I₀ : ℝ := modelFisherInfo P₀ logisticPDF 0
    I₀ = 1 / 3 ∧
    ∃ θ_hat : ∀ n, (Fin n → ℝ) → ℝ,
      (∀ n ≥ 1, Continuous (θ_hat n) ∧ IsMLEOn K logisticPDF n id (θ_hat n)) ∧
      IsUniformSubGaussianSeq P (fun n ↦ normalizedMLEError I₀ 0 n (θ_hat n)) ∧
      @TendstoInDistribution ℕ ℝ ℝ (fun n ↦ Fin n → ℝ) _ _ _ _ _
        (fun n ↦ normalizedMLEError I₀ 0 n (θ_hat n))
        atTop (id : ℝ → ℝ) P isProbabilityMeasure_pi_logisticPDF
        (gaussianReal 0 1) inferInstance ∧
      (∀ m : ℕ, 1 ≤ m →
        Tendsto (fun n ↦ ∫ ω, |normalizedMLEError I₀ 0 n (θ_hat n) ω| ^ m ∂(P n))
          atTop (𝓝 (∫ z, |z| ^ m ∂gaussianReal 0 1))) ∧
      (∀ p : ℝ, 1 ≤ p →
        Tendsto (fun n ↦ ∫ ω, |normalizedMLEError I₀ 0 n (θ_hat n) ω| ^ p ∂(P n))
          atTop (𝓝 (∫ z, |z| ^ p ∂gaussianReal 0 1))) ∧
      (∀ k : ℕ,
        Tendsto (fun n ↦ ∫ ω, (normalizedMLEError I₀ 0 n (θ_hat n) ω) ^ k ∂(P n))
          atTop (𝓝 (∫ z, z ^ k ∂gaussianReal 0 1))) := by
  let K : Set ℝ := Set.Icc (-1 : ℝ) 1
  let Θ : Set ℝ := Set.Ioo (-1 : ℝ) 1
  let P₀ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (logisticPDF 0 x))
  let P : ∀ n, Measure (Fin n → ℝ) := fun n ↦ Measure.pi (fun _ : Fin n ↦ P₀)
  let I₀ : ℝ := modelFisherInfo P₀ logisticPDF 0
  have _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_withDensity_logisticPDF 0
  have _ : ∀ n, IsProbabilityMeasure (P n) := isProbabilityMeasure_pi_logisticPDF
  let θ_hat : ∀ n, (Fin n → ℝ) → ℝ := fun n ↦
    if hn : 1 ≤ n then (exists_continuous_isMLEOn_logisticPDF n hn).choose else fun _ ↦ 0
  have hθ_hat_spec : ∀ n ≥ 1, Continuous (θ_hat n) ∧ IsMLEOn K logisticPDF n id (θ_hat n) := by
    intro n hn
    have h_eq : θ_hat n = (exists_continuous_isMLEOn_logisticPDF n hn).choose := by
      dsimp only [θ_hat]; exact dite_eq_left_of_eq_true (eq_true hn)
    rw [h_eq]; exact (exists_continuous_isMLEOn_logisticPDF n hn).choose_spec
  have h_score_meas : AEMeasurable (scoreFun logisticPDF 0) P₀ := by
    rw [show scoreFun logisticPDF 0 =
        fun x ↦ (1 - Real.exp (-(x - 0))) / (1 + Real.exp (-(x - 0))) from
      funext (scoreFun_logisticPDF_eq_div 0)]
    exact (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aemeasurable
  have h_thm1 := subGaussian_and_tendsto_moments_normalizedMLEError_of_isMLEOn
    (P₀ := P₀) (P := P) (P' := gaussianReal 0 1) (K := K) (Θ := Θ) (f := logisticPDF)
    (H := fun _ ↦ 1) (H_bar := fun _ ↦ 1 / 2) (σ_H := 1) (K₁ := 1 / 2) (K₂ := 1 / 2)
    (θ₀ := 0) (I₀ := I₀) (samples := fun _ ↦ id) (θ_hat := θ_hat) (Z := id)
    isCompact_Icc Ioo_subset_Icc_self isOpen_Ioo (by dsimp only [Θ]; norm_num)
    (continuous_expectedLogLikelihood_logisticPDF 0).continuousOn
    (fun θ _ hne ↦ expectedLogLikelihood_logisticPDF_lt_self 0 θ hne)
    (hasSubGaussianLogLikLipschitz_logisticPDF P₀ K)
    (hasSubExponentialScoreDerivLipschitz_logisticPDF P₀ K 0)
    (fun θ _ ↦ ((continuous_logisticPDF θ).log fun x ↦
      (logisticPDF_pos θ x).ne').aestronglyMeasurable.aemeasurable)
    (fun θ _ x ↦ (hasDerivAt_log_logisticPDF θ x).differentiableAt)
    (fun θ _ x ↦ (hasDerivAt_scoreFun_logisticPDF θ x).differentiableAt)
    h_score_meas (integral_scoreFun_logisticPDF_eq_zero 0) (bartlett_logisticPDF 0)
    rfl (modelFisherInfo_logisticPDF_pos 0)
    (fun n hn ↦ (hθ_hat_spec n hn).2) (fun n hn ↦ (hθ_hat_spec n hn).1.measurable.aemeasurable)
    (fun n _ ↦ ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun n _ i ↦ ⟨(continuous_apply i).measurable.aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ P₀) i).map_eq⟩)
    ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨modelFisherInfo_logisticPDF_eq 0, θ_hat, hθ_hat_spec,
    h_thm1.1, h_thm1.2.1, fun m hm ↦ (h_thm1.2.2.1 m hm).1,
    fun p hp ↦ (h_thm1.2.2.2.1 p hp).1, fun k ↦ (h_thm1.2.2.2.2 k).1⟩

/-! ### 2. Gaussian Variance-Sequence Witness for Corollary 1 -/

private lemma isProbabilityDensity_gaussianPDFReal_of_ne_zero {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbabilityDensity (gaussianPDFReal 0 v) := by
  refine ⟨gaussianPDFReal_nonneg 0 v, ?_, integral_gaussianPDFReal_eq_one 0 hv⟩
  have h1 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := v) hv (g := fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
  simpa only [smul_eq_mul, mul_one] using h1

private lemma integrable_pow_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k * gaussianPDFReal 0 v z) volume := by
  have h_mem : Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 v) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hLp := memLp_id_gaussianReal' (μ := 0) (v := v) (k : ℝ≥0∞) (ENNReal.natCast_ne_top k)
      exact ((hLp.norm_rpow (Nat.cast_ne_zero.mpr hk)
        (ENNReal.natCast_ne_top k)).integrable le_rfl).mono' (by fun_prop)
        (ae_of_all _ fun _ ↦ by
          simp [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast])
  exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := v) hv (g := fun z : ℝ ↦ z ^ k)).mp h_mem).congr
    (ae_of_all volume fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

private lemma integral_pow_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    ∫ z : ℝ, z ^ k * gaussianPDFReal 0 v z = ∫ z : ℝ, z ^ k ∂gaussianReal 0 v := by
  have hp := isProbabilityDensity_gaussianPDFReal_of_ne_zero hv
  have hwd : volume.withDensity (fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 v z)) =
      gaussianReal 0 v := by
    rw [gaussianReal_of_var_ne_zero 0 hv]
    exact withDensity_congr_ae
      (ae_of_all _ fun z ↦ by dsimp only; rw [ProbabilityTheory.gaussianPDF])
  rw [← hwd, integral_real_withDensity_of_isProbabilityDensity hp]

private lemma integrable_deriv_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (deriv (gaussianPDFReal 0 v)) volume := by
  rw [show deriv (gaussianPDFReal 0 v) = fun z ↦ -(v : ℝ)⁻¹ * (z ^ 1 * gaussianPDFReal 0 v z)
    from funext fun z ↦ by
      rw [(TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v z).deriv, pow_one]; ring]
  exact (integrable_pow_mul_gaussianPDFReal hv 1).const_mul (-(v : ℝ)⁻¹)

private lemma integrable_and_integral_fisher_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun z ↦ (deriv (gaussianPDFReal 0 v) z) ^ 2 / gaussianPDFReal 0 v z) volume ∧
      ∫ z, (deriv (gaussianPDFReal 0 v) z) ^ 2 / gaussianPDFReal 0 v z = (v : ℝ)⁻¹ := by
  rw [show (fun z ↦ (deriv (gaussianPDFReal 0 v) z) ^ 2 / gaussianPDFReal 0 v z) =
      fun z ↦ (v : ℝ)⁻¹ ^ 2 * (z ^ 2 * gaussianPDFReal 0 v z) from funext fun z ↦ by
    have hp_pos := gaussianPDFReal_pos 0 v z hv
    rw [(TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v z).deriv]
    field_simp [hp_pos.ne']; ring]
  refine ⟨(integrable_pow_mul_gaussianPDFReal hv 2).const_mul ((v : ℝ)⁻¹ ^ 2), ?_⟩
  rw [integral_const_mul, integral_pow_mul_gaussianPDFReal hv 2,
    TauCeti.Probability.integral_sq_gaussianReal 0 v,
    show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, sq, mul_assoc,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hv), mul_one]

private lemma abs_deriv_gaussianPDFReal_le_one {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) (z : ℝ) :
    |deriv (gaussianPDFReal 0 v) z| ≤ 1 := by
  have hv_pos : 0 < (v : ℝ) := lt_of_lt_of_le zero_lt_one hv
  rw [(TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v z).deriv, gaussianPDFReal_def]
  simp only [sub_zero]
  have hexp_pos : 0 < Real.exp (-z ^ 2 / (2 * (v : ℝ))) := Real.exp_pos _
  have h_abs : |-z / (v : ℝ) * ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-z ^ 2 / (2 * (v : ℝ))))| =
      |z| / ((v : ℝ) * Real.sqrt (2 * Real.pi * (v : ℝ))) *
        Real.exp (-z ^ 2 / (2 * (v : ℝ))) := by
    rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos hv_pos,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos hexp_pos]; ring
  rw [h_abs]
  have h_coeff : Real.sqrt (2 * (v : ℝ)) / 2 ≤ (v : ℝ) * Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have h_ge : 6 ≤ 2 * Real.pi * (v : ℝ) := by nlinarith [Real.pi_gt_three]
    have hv_pi : 6 * (v : ℝ) ≤ (v : ℝ) * (2 * Real.pi * (v : ℝ)) := by nlinarith
    nlinarith
  have h_sq_sqrt : Real.sqrt (2 * (v : ℝ)) ^ 2 = 2 * (v : ℝ) := Real.sq_sqrt (by positivity)
  have h_mul : 2 * Real.sqrt (2 * (v : ℝ)) * |z| ≤ 2 * (v : ℝ) + z ^ 2 := by
    nlinarith [sq_nonneg (|z| - Real.sqrt (2 * (v : ℝ))), sq_abs z]
  have h_pos_s : 0 < Real.sqrt (2 * (v : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have h_lin : |z| ≤ (Real.sqrt (2 * (v : ℝ)) / 2) * (1 + z ^ 2 / (2 * (v : ℝ))) := by
    have h_div := div_le_div_of_nonneg_right h_mul (by positivity : 0 ≤ 2 * Real.sqrt (2 * (v : ℝ)))
    rw [show 2 * Real.sqrt (2 * (v : ℝ)) * |z| / (2 * Real.sqrt (2 * (v : ℝ))) = |z| by
        field_simp [h_pos_s.ne']] at h_div
    refine h_div.trans_eq ?_
    field_simp [h_pos_s.ne', hv_pos.ne']; nlinarith [h_sq_sqrt]
  have h_exp_ge : 1 + z ^ 2 / (2 * (v : ℝ)) ≤ Real.exp (z ^ 2 / (2 * (v : ℝ))) := by
    linarith [Real.add_one_le_exp (z ^ 2 / (2 * (v : ℝ)))]
  have h_z_le : |z| ≤ ((v : ℝ) * Real.sqrt (2 * Real.pi * (v : ℝ))) *
      Real.exp (z ^ 2 / (2 * (v : ℝ))) :=
    h_lin.trans (mul_le_mul h_coeff h_exp_ge (by positivity) (by positivity))
  have h_step : |z| / ((v : ℝ) * Real.sqrt (2 * Real.pi * (v : ℝ))) *
      Real.exp (-z ^ 2 / (2 * (v : ℝ))) ≤
      (((v : ℝ) * Real.sqrt (2 * Real.pi * (v : ℝ))) * Real.exp (z ^ 2 / (2 * (v : ℝ)))) /
        ((v : ℝ) * Real.sqrt (2 * Real.pi * (v : ℝ))) * Real.exp (-z ^ 2 / (2 * (v : ℝ))) := by
    gcongr
  have hden : (v : ℝ) * Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hden, ← Real.exp_add,
    show z ^ 2 / (2 * (v : ℝ)) + -z ^ 2 / (2 * (v : ℝ)) = 0 by ring, Real.exp_zero] at h_step
  exact h_step

private lemma gaussianVarSeq_ge_one (n : ℕ) :
    (1 : ℝ) ≤ (⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩ : ℝ≥0) := by
  change 1 ≤ 1 + 1 / ((n : ℝ) + 1); linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]

private lemma gaussianVarSeq_ne_zero (n : ℕ) :
    (⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩ : ℝ≥0) ≠ 0 := fun h ↦ by
  have h1 := gaussianVarSeq_ge_one n; rw [h] at h1; norm_num at h1

private lemma tendsto_integral_pow_mul_gaussianVarSeq (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ∫ z : ℝ,
        z ^ k * gaussianPDFReal 0 ⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩ z)
      atTop (𝓝 (∫ z : ℝ, z ^ k * stdNormalPDF z)) := by
  have h_lhs (n : ℕ) :
      ∫ z : ℝ, z ^ k * gaussianPDFReal 0 ⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩ z =
        ∫ z : ℝ, z ^ k ∂gaussianReal 0 ⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩ :=
    integral_pow_mul_gaussianPDFReal (gaussianVarSeq_ne_zero n) k
  have h_rhs : ∫ z : ℝ, z ^ k * stdNormalPDF z = ∫ z : ℝ, z ^ k ∂gaussianReal 0 1 := by
    simpa only [stdNormalPDF_apply] using integral_pow_mul_gaussianPDFReal one_ne_zero k
  simp_rw [h_lhs, h_rhs]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h_even (v : ℝ≥0) :
        ∫ z : ℝ, z ^ (2 * m) ∂gaussianReal 0 v =
          (v : ℝ) ^ m * ((2 * m - 1).doubleFactorial : ℝ) := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v m
    have h_eq_lhs :
        (fun n : ℕ ↦ ∫ z : ℝ, z ^ (2 * m) ∂gaussianReal 0
          ⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩) =
        fun n : ℕ ↦ ((1 : ℝ) + 1 / ((n : ℝ) + 1)) ^ m * ((2 * m - 1).doubleFactorial : ℝ) :=
      funext fun n ↦ h_even _
    rw [h_eq_lhs, h_even 1, NNReal.coe_one, one_pow, one_mul]
    have h_v_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h_inv
    simpa using (h_v_lim.pow m).mul_const ((2 * m - 1).doubleFactorial : ℝ)
  · have h_odd (v : ℝ≥0) : ∫ z : ℝ, z ^ (2 * m + 1) ∂gaussianReal 0 v = 0 := by
      have h_cm := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v m
      simpa [ProbabilityTheory.centralMoment, ProbabilityTheory.integral_id_gaussianReal] using h_cm
    have h_eq_lhs :
        (fun n : ℕ ↦ ∫ z : ℝ, z ^ (2 * m + 1) ∂gaussianReal 0
          ⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩) =
        fun _ ↦ 0 := funext fun n ↦ h_odd _
    rw [h_eq_lhs, h_odd 1]; exact tendsto_const_nhds

private lemma tendsto_densityKLDiv_gaussianVarSeq_via_fisher :
    let p : ℕ → ℝ → ℝ := fun n ↦ gaussianPDFReal 0 ⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩
    (∀ n, IsProbabilityDensity (p n)) ∧ HasUniformBoundedFisherInfo p ∧
      Tendsto (fun n ↦ densityKLDiv (p n) stdNormalPDF) atTop (𝓝 0) := by
  let v : ℕ → ℝ≥0 := fun n ↦ ⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩
  let p : ℕ → ℝ → ℝ := fun n ↦ gaussianPDFReal 0 (v n)
  have hp : ∀ n, IsProbabilityDensity (p n) :=
    fun n ↦ isProbabilityDensity_gaussianPDFReal_of_ne_zero (gaussianVarSeq_ne_zero n)
  have h_fisher : HasUniformBoundedFisherInfo p := by
    refine ⟨0, 1, zero_le_one, fun n _ ↦ ?_⟩
    obtain ⟨h_int_f, h_eq_f⟩ :=
      integrable_and_integral_fisher_gaussianPDFReal (gaussianVarSeq_ne_zero n)
    refine ⟨fun z ↦ (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 (v n) z).differentiableAt,
      integrable_deriv_gaussianPDFReal (gaussianVarSeq_ne_zero n), h_int_f, ?_⟩
    rw [h_eq_f]; exact inv_le_one_of_one_le₀ (gaussianVarSeq_ge_one n)
  have hp_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun z ↦ z ^ k * p n z) volume :=
    fun k ↦ Eventually.of_forall fun n ↦
      integrable_pow_mul_gaussianPDFReal (gaussianVarSeq_ne_zero n) k
  exact ⟨hp, h_fisher,
    tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity_of_moments
    hp hp_int tendsto_integral_pow_mul_gaussianVarSeq (Or.inl h_fisher)⟩

/-- Unconditional intended-domain non-vacuity witness for **Corollary 1** via the Gaussian
sequence $p_n(z) = \phi_{0, 1 + 1/(n+1)}(z)$:
the densities satisfy `IsProbabilityDensity`, `HasUniformBoundedFisherInfo` ($N_0 = 0, I_0 = 1$),
`HasUniformBoundedDensityDeriv` ($N_0 = 0, R = 1$), and $D(p_n \| \phi) \to 0$ via both branches
of `tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity_of_moments`. -/
theorem corollary1_gaussian_variance_witness :
    let p : ℕ → ℝ → ℝ := fun n ↦ gaussianPDFReal 0 ⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩
    (∀ n, IsProbabilityDensity (p n)) ∧
    HasUniformBoundedFisherInfo p ∧
    HasUniformBoundedDensityDeriv p ∧
    Tendsto (fun n ↦ densityKLDiv (p n) stdNormalPDF) atTop (𝓝 0) := by
  let v : ℕ → ℝ≥0 := fun n ↦ ⟨1 + 1 / ((n : ℝ) + 1), by positivity⟩
  let p : ℕ → ℝ → ℝ := fun n ↦ gaussianPDFReal 0 (v n)
  obtain ⟨hp, h_fisher, _⟩ := tendsto_densityKLDiv_gaussianVarSeq_via_fisher
  have h_deriv : HasUniformBoundedDensityDeriv p := ⟨0, 1, zero_lt_one, fun n _ ↦
    ⟨fun z ↦ (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 (v n) z).differentiableAt,
      fun z ↦ abs_deriv_gaussianPDFReal_le_one (gaussianVarSeq_ge_one n) z⟩⟩
  have hp_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun z ↦ z ^ k * p n z) volume :=
    fun k ↦ Eventually.of_forall fun n ↦
      integrable_pow_mul_gaussianPDFReal (gaussianVarSeq_ne_zero n) k
  exact ⟨hp, h_fisher, h_deriv,
    tendsto_densityKLDiv_stdNormalPDF_zero_of_hasSmoothNormalizedDensity_of_moments
      hp hp_int tendsto_integral_pow_mul_gaussianVarSeq (Or.inr h_deriv)⟩

end Papers.arxiv_2605_07107
