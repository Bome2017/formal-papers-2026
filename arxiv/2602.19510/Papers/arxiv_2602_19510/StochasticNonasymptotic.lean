module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Neel Patel, Meisam
   Razaviyayn, Vahab Mirrokni, "Less is More: Convergence Benefits of Fewer Data Weight Updates
   over Longer Horizon", arXiv:2602.19510 (v1), https://arxiv.org/abs/2602.19510. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19510.Defs
public import Papers.arxiv_2602_19510.RecursionAndIFT
public import Papers.arxiv_2602_19510.DeterministicConvergence
public import Papers.arxiv_2602_19510.StochasticOracles
public import Papers.arxiv_2602_19510.StochasticTrajectories
public import Papers.arxiv_2602_19510.StochasticBounds
public import Papers.arxiv_2602_19510.StochasticMirrorAndBias
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Non-Asymptotic Stochastic Convergence Bound for Algorithm 3

Explicit non-asymptotic expectation convergence bound (`\label{eq:98-jan11}`, `main.tex:1577-1580`)
for Algorithm 3 combining mirror-descent regret, trajectory distance
stability, and single-round hypergradient bias bounds for all $\sigma \ge 0$.

## Main declarations

* `Papers.arxiv_2602_19510.thm_stochastic_nonasymptotic` — explicit non-asymptotic bound
  (`\label{eq:98-jan11}`, valid for all $\sigma \ge 0$).
-/

public section
namespace Papers.arxiv_2602_19510

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped Gradient BigOperators InnerProductSpace Topology Ring NNReal ENNReal

section Nonasymptotic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Z : Type*} [MeasurableSpace Z]

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma oracle_meas' {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) : StronglyMeasurable (Function.uncurry g) :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.1

/-- **Theorem D.1, explicit non-asymptotic bound** (`\label{eq:98-jan11}`, `main.tex:1577-1580`),
valid for all $\sigma \ge 0$ under $\frac{\log 9}{\mu T} \le \eta \le \min(1/\widehat{L}, \mu/L^2)$
and $9 \sigma^2 \eta \le \mu \overline{R}^2$. -/
theorem thm_stochastic_nonasymptotic [Nontrivial E] {m K T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L D μ_hat L_hat δ L_V G G_V σ R_bar η α : ℝ}
    {ℓ : Fin m → E → ℝ} {valLoss : E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    {gradEst : Fin m → E → Z → E} {valGradEst : E → Z → E} {ξ : ℕ → Ω → (Fin T → Z) × Z}
    (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss)
    (hhess : IsHessianApproximator ℓ μ_hat L_hat δ H_approx)
    (hH_meas : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (has_noise : ∀ j, HasAlmostSureNoiseBound ν σ (ℓ j) (gradEst j))
    (hval_oracle : IsUnbiasedBoundedVarOracle ν σ valLoss valGradEst)
    (hiid : IsIIDRoundSeq ν T P ξ) (hconv : ConvexOn ℝ (simplexSet m) (outerObj ℓ valLoss))
    (hm : 0 < m) (hK : 0 < K) (hT : 0 < T) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D) (θ₀ : E)
    (hR : 3 * max ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D) ≤ R_bar)
    (hG : ∀ j, HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G (ℓ j))
    (hGV : HasGradNormBoundOn (trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)) G_V valLoss)
    (hα : 0 < α) (hη_low : Real.log 9 / (μ * (T : ℝ)) ≤ η) (hη_hat : η ≤ 1 / L_hat)
    (hη_curv : η ≤ μ / L ^ 2) (hη_var : 9 * σ ^ 2 * η ≤ μ * R_bar ^ 2) :
    Integrable (fun ω ↦ outerObj ℓ valLoss (ergodicWeights
        (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω) K)) P ∧
      ∫ ω, outerObj ℓ valLoss (ergodicWeights
          (fun k ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω) K)
          ∂P - outerOptVal ℓ valLoss ≤
        Real.log m / ((K : ℝ) * α) + α * (G ^ 2 + σ ^ 2) * (G_V ^ 2 + σ ^ 2) / μ_hat ^ 2 +
          2 * R_bar * (L * G_V * η * (T : ℝ) + L_V * Real.sqrt (G ^ 2 + σ ^ 2) / μ_hat) *
            (1 - η * μ / 2) ^ (T - 1) +
          2 * G_V * G / μ * (1 - η * μ) ^ T +
          2 * Real.sqrt η * σ * (L * G_V / (μ * Real.sqrt μ) +
            L_V * Real.sqrt (G ^ 2 + σ ^ 2) / (Real.sqrt μ * μ_hat)) +
          2 * δ * G_V * G / min (μ ^ 2) (μ_hat ^ 2) := by
  obtain ⟨hμ, _, _⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨_, _, _⟩ := hasValLossSmoothness_iff.mp hval
  obtain ⟨hμ_hat, _, _, _⟩ := isHessianApproximator_iff.mp hhess
  have hη0 : 0 < η :=
    (div_pos (Real.log_pos (by norm_num)) (mul_pos hμ (Nat.cast_pos.mpr hT))).trans_le hη_low
  obtain ⟨wStar, hwStar, hwStar_eq⟩ := exists_outerObj_eq_outerOptVal hcurv hval hm
  set w₀ := uniformWeights m; have hw₀ := uniformWeights_mem_simplexSet hm
  set wSeq : ℕ → Ω → Fin m → ℝ :=
    fun k ω ↦ alg3Weights H_approx gradEst valGradEst η α T θ₀ w₀ ξ k ω
  set gSeq : ℕ → Ω → Fin m → ℝ := fun k ω ↦ stocHypergrad H_approx gradEst valGradEst η T
    (alg3Theta H_approx gradEst valGradEst η α T θ₀ w₀ ξ k 0 ω) (wSeq k ω) (ξ k ω)
  have hg_meas_j := fun j ↦ oracle_meas' (horacle j)
  have hst_m : ∀ k, Measurable (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k) :=
    fun k ↦ (alg3State_meas_and_indep hH_meas hg_meas_j
      (oracle_meas' hval_oracle) η α θ₀ hm hiid k).1
  have hwSeq_m : ∀ k, Measurable (wSeq k) := fun k ↦ by
    simpa only [alg3State_def, Function.comp_def, wSeq, w₀] using
      measurable_simplex_val.comp (measurable_snd.comp (hst_m k))
  have hgSeq_m : ∀ k, Measurable (gSeq k) := fun k ↦ by
    simpa only [alg3State_def, Function.comp_def, gSeq, wSeq, w₀] using
      (measurable_stocHypergrad_sub hH_meas hg_meas_j (oracle_meas' hval_oracle) η T).comp
        ((hst_m k).prodMk ((isIIDRoundSeq_iff.mp hiid).2.1 k))
  obtain ⟨C_F, hCF⟩ := (isCompact_simplexSet m).exists_bound_of_continuousOn
    (continuousOn_outerObj hcurv hval)
  have hF_int : ∀ u : Ω → Fin m → ℝ, Measurable u → (∀ ω, u ω ∈ simplexSet m) →
      Integrable (fun ω ↦ outerObj ℓ valLoss (u ω)) P := fun u hu hmem ↦ by
    have hcont := continuousOn_iff_continuous_domRestrict.mp (continuousOn_outerObj hcurv hval)
    have hm_u : Measurable (fun ω ↦ outerObj ℓ valLoss (u ω)) :=
      hcont.measurable.comp (hu.subtype_mk : Measurable fun ω ↦ (⟨u ω, hmem ω⟩ : simplexSet m))
    exact (integrable_const C_F).mono' hm_u.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hCF (u ω) (hmem ω))
  have herg_m : Measurable (fun ω ↦ ergodicWeights (fun k ↦ wSeq k ω) K) :=
    measurable_pi_iff.mpr fun j ↦ by
      simp only [ergodicWeights_apply]
      exact measurable_const.mul (Finset.measurable_sum (Finset.range K) fun k _ ↦
        (measurable_pi_apply j).comp (hwSeq_m k))
  have herg_mem : ∀ ω, ergodicWeights (fun k ↦ wSeq k ω) K ∈ simplexSet m := fun ω ↦
    ergodicWeights_mem_simplexSet hK fun k _ ↦
      alg3Weights_mem_simplexSet H_approx gradEst valGradEst η α T θ₀ hw₀ ξ k ω
  have herg_int := hF_int _ herg_m herg_mem
  refine ⟨herg_int, ?_⟩
  set G_max := Real.sqrt (2 * (G ^ 2 + σ ^ 2) * (G_V ^ 2 + σ ^ 2)) / μ_hat
  have hGmax_sq : G_max ^ 2 = 2 * (G ^ 2 + σ ^ 2) * (G_V ^ 2 + σ ^ 2) / μ_hat ^ 2 := by
    dsimp only [G_max]; rw [div_pow, Real.sq_sqrt (by positivity)]
  have hg2_all : ∀ k, Integrable (fun ω ↦ ‖gSeq k ω‖ ^ 2) P ∧ ∫ ω, ‖gSeq k ω‖ ^ 2 ∂P ≤ G_max ^ 2 :=
    fun k ↦ hGmax_sq ▸ integral_norm_stocHypergrad_sq_le hcurv hhess hH_meas horacle has_noise
      hval_oracle hiid hm hT hD hdist θ₀ hG hGV hη_low hη_hat hη_curv k
  obtain ⟨hreg_int, hreg_le⟩ := stochastic_mirror_descent_regret_le (K := K) hm hα
    (fun ω ↦ alg3Weights_zero H_approx gradEst valGradEst η α T θ₀ w₀ ξ ω)
    (fun k ω ↦ alg3Weights_succ H_approx gradEst valGradEst η α T θ₀ w₀ ξ k ω)
    (fun k _ ↦ hgSeq_m k) (fun k _ ↦ (hg2_all k).1) (fun k _ ↦ (hg2_all k).2) hwStar
  set A_coef := 2 * (L * G_V * η * (T : ℝ) + L_V * Real.sqrt (G ^ 2 + σ ^ 2) / μ_hat) *
    (1 - η * μ / 2) ^ (T - 1)
  set B_const := 2 * G_V * G / μ * (1 - η * μ) ^ T +
    2 * Real.sqrt η * σ * (L * G_V / (μ * Real.sqrt μ) +
      L_V * Real.sqrt (G ^ 2 + σ ^ 2) / (Real.sqrt μ * μ_hat)) +
    2 * δ * G_V * G / min (μ ^ 2) (μ_hat ^ 2)
  have hθStar_m : Measurable (fun w : simplexSet m ↦ thetaStar ℓ w.1) :=
    (continuousOn_iff_continuous_domRestrict.mp fun w hw ↦
      (differentiableAt_thetaStar hcurv hw).continuousAt.continuousWithinAt).measurable
  let Good : Set (E × simplexSet m) :=
    {st | ‖st.1 - thetaStar ℓ st.2.1‖ ≤ 2 / 3 * stocTubeRadius ℓ μ L D σ θ₀}
  have hGood : MeasurableSet Good :=
    (measurable_fst.sub (hθStar_m.comp measurable_snd)).norm measurableSet_Iic
  let Φ_bias : (E × simplexSet m) × ((Fin T → Z) × Z) → ℝ := fun p ↦
    ∑ j : Fin m, (coordGrad (outerObj ℓ valLoss) p.1.2.1 j -
      stocHypergrad H_approx gradEst valGradEst η T p.1.1 p.1.2.1 p.2 j) * (p.1.2.1 j - wStar j)
  have hΦ_meas : StronglyMeasurable Φ_bias := (Finset.measurable_sum Finset.univ fun j _ ↦
    (((measurable_coordGrad_simplex hcurv hval j).comp (measurable_snd.comp measurable_fst)).sub
      ((measurable_pi_apply j).comp (measurable_stocHypergrad_sub hH_meas hg_meas_j
        (oracle_meas' hval_oracle) η T))).mul
      (((measurable_pi_apply j).comp (measurable_simplex_val.comp
        (measurable_snd.comp measurable_fst))).sub measurable_const)).stronglyMeasurable
  have hcg_bound : ∀ w ∈ simplexSet m, ∀ j : Fin m,
      |coordGrad (outerObj ℓ valLoss) w j| ≤ G_V * G / μ := fun w hw j ↦ by
    obtain ⟨h1_μ, _⟩ := one_sub_mul_mu_nonneg hcurv hw hη0.le hη_curv
    have hR0 : 0 ≤ stocTubeRadius ℓ μ L D σ θ₀ := by
      rw [stocTubeRadius_def]
      exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (le_max_left _ _))
    have hθS : thetaStar ℓ w ∈ trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀) :=
      mem_trajectoryTube_iff.mpr ⟨w, hw, by simpa using hR0⟩
    have hQ_n := norm_one_sub_smul_le_of_nontrivial (smul_one_le_exactOptHessian hcurv hw)
      (exactOptHessian_le_smul_one hcurv hw) (hasDomainCurvature_iff.mp hcurv).2.1 hη0.le
      (one_sub_mul_mu_nonneg hcurv hw hη0.le hη_curv).2
    have hhs := hasSum_coordGrad_of_le hcurv hval hw hη0 hη_curv j
    have hterm : ∀ i : ℕ, ‖-η * ⟪∇ valLoss (thetaStar ℓ w),
        (((1 : E →L[ℝ] E) - η • exactOptHessian ℓ w) ^ i) (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ‖ ≤
        (η * G_V * G) * (1 - η * μ) ^ i := fun i ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hη0.le]
      have hQi := (norm_pow_le _ i).trans (pow_le_pow_left₀ (norm_nonneg _) hQ_n i)
      have hcs := (abs_real_inner_le_norm _ _).trans (mul_le_mul
        ((hasGradNormBoundOn_iff.mp hGV).2 _ hθS) ((le_opNorm _ _).trans ((mul_le_mul hQi
          ((hasGradNormBoundOn_iff.mp (hG j)).2 _ hθS) (norm_nonneg _)
          (pow_nonneg h1_μ i)).trans_eq (mul_comm _ G))) (norm_nonneg _)
        (hasGradNormBoundOn_iff.mp hGV).1)
      exact (mul_le_mul_of_nonneg_left hcs hη0.le).trans_eq (by ring)
    have hgeom := (hasSum_geometric_of_lt_one h1_μ (by linarith [mul_pos hη0 hμ])).const_smul
      (η * G_V * G)
    rw [smul_eq_mul, sub_sub_cancel, show η * G_V * G * (η * μ)⁻¹ = G_V * G / μ by
      have := hη0.ne'; have := hμ.ne'; field_simp] at hgeom
    rw [← hhs.tsum_eq, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hhs.summable.norm).trans
      ((Summable.tsum_le_tsum hterm hhs.summable.norm hgeom.summable).trans_eq hgeom.tsum_eq)
  set M_c := 2 * (G_V * G / μ + 1 + G_max ^ 2)
  have hbias_k : ∀ k : ℕ, Integrable (fun ω ↦ Φ_bias (alg3State H_approx gradEst valGradEst η α T θ₀
      hm ξ k ω, ξ k ω)) P ∧
      ∫ ω, Φ_bias (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, ξ k ω) ∂P ≤
        A_coef * R_bar + B_const := fun k ↦ by
    obtain ⟨hdist_int, hdist_le⟩ := lem_bounded_dist_stoc (α := α) hcurv horacle
      (oracle_meas' hval_oracle) hH_meas hiid hm hT hD hdist θ₀ hR hη_low hη_curv hη_var k
    let B_fn : E × simplexSet m → ℝ := fun st ↦ A_coef * ‖st.1 - thetaStar ℓ st.2.1‖ + B_const
    have hB_int : Integrable
        (fun ω ↦ B_fn (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω)) P :=
      ((hdist_int.const_mul A_coef).add (integrable_const B_const)).congr
        (Eventually.of_forall fun ω ↦ by simp only [B_fn, Pi.add_apply, alg3State_def])
    have hgood := ae_alg3State_dist_le (η := η) (α := α) hcurv horacle has_noise
      (oracle_meas' hval_oracle) hH_meas hiid hm hT hD hdist hη_low hη_curv θ₀ k
    have hΦ_slice : ∀ st ∈ Good, Integrable (fun s ↦ Φ_bias (st, s)) (roundMeasure ν T) ∧
        ∫ s, |Φ_bias (st, s)| ∂(roundMeasure ν T) ≤ M_c ∧
        ∫ s, Φ_bias (st, s) ∂(roundMeasure ν T) ≤ B_fn st := fun st hst ↦ by
      obtain ⟨hg2_s, hg2_s_le⟩ := round_stocHypergrad_sq_le (T := T) hcurv hhess horacle has_noise
        hval_oracle hD θ₀ hG hGV hη0.le hη_hat hη_curv st.2.2 hst
      have hg_j_s : ∀ j : Fin m, Integrable
          (fun s ↦ stocHypergrad H_approx gradEst valGradEst η T st.1 st.2.1 s j)
          (roundMeasure ν T) := fun j ↦
        ((integrable_const 1).add hg2_s).mono'
          (((measurable_pi_apply j).comp (measurable_stocHypergrad_fixed H_approx hg_meas_j
            (oracle_meas' hval_oracle) η T st.1 st.2.2)).aestronglyMeasurable)
          (Eventually.of_forall fun s ↦ by
            simp only [Pi.add_apply, Real.norm_eq_abs]
            have h1 := Real.norm_eq_abs _ ▸ norm_le_pi_norm
              (stocHypergrad H_approx gradEst valGradEst η T st.1 st.2.1 s) j
            nlinarith
              [sq_nonneg (‖stocHypergrad H_approx gradEst valGradEst η T st.1 st.2.1 s‖ - 1)])
      have hΦ_int : Integrable (fun s ↦ Φ_bias (st, s)) (roundMeasure ν T) :=
        integrable_finsetSum Finset.univ
          (f := fun j s ↦ (coordGrad (outerObj ℓ valLoss) st.2.1 j -
            stocHypergrad H_approx gradEst valGradEst η T st.1 st.2.1 s j) * (st.2.1 j - wStar j))
          fun j _ ↦ ((integrable_const _).sub (hg_j_s j)).mul_const _
      have hdom_s : ∀ s, |Φ_bias (st, s)| ≤ 2 * (G_V * G / μ + 1 +
          ‖stocHypergrad H_approx gradEst valGradEst η T st.1 st.2.1 s‖ ^ 2) := fun s ↦ by
        set g_s := stocHypergrad H_approx gradEst valGradEst η T st.1 st.2.1 s
        have h1 : ∀ j : Fin m, |(coordGrad (outerObj ℓ valLoss) st.2.1 j - g_s j) *
            (st.2.1 j - wStar j)| ≤ (G_V * G / μ + 1 + ‖g_s‖ ^ 2) * |st.2.1 j - wStar j| :=
          fun j ↦ by
            rw [abs_mul]; refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
            have hgj := Real.norm_eq_abs (g_s j) ▸ norm_le_pi_norm g_s j
            nlinarith [hcg_bound st.2.1 st.2.2 j, sq_nonneg (‖g_s‖ - 1)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_)
        rw [← Finset.mul_sum]
        have hnn : 0 ≤ G_V * G / μ + 1 + ‖g_s‖ ^ 2 := by
          have := (hasGradNormBoundOn_iff.mp hGV).1
          have := (hasGradNormBoundOn_iff.mp (hG ⟨0, hm⟩)).1; positivity
        exact (mul_le_mul_of_nonneg_left (simplex_l1_sub_le_two st.2.2 hwStar) hnn).trans_eq
          (mul_comm _ 2)
      have hM_le : ∫ s, |Φ_bias (st, s)| ∂(roundMeasure ν T) ≤ M_c := by
        have hdom_int := ((integrable_const (G_V * G / μ + 1)).add hg2_s).const_mul 2
        have hint := integral_mono hΦ_int.abs hdom_int hdom_s
        rw [integral_const_mul, integral_add' (integrable_const (G_V * G / μ + 1)) hg2_s,
          integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
        rw [← hGmax_sq] at hg2_s_le; dsimp only [M_c]; linarith
      have hB_le : ∫ s, Φ_bias (st, s) ∂(roundMeasure ν T) ≤ B_fn st := by
        dsimp only [Φ_bias]
        rw [integral_finsetSum Finset.univ
          (f := fun j s ↦ (coordGrad (outerObj ℓ valLoss) st.2.1 j -
            stocHypergrad H_approx gradEst valGradEst η T st.1 st.2.1 s j) * (st.2.1 j - wStar j))
          fun j _ ↦ ((integrable_const _).sub (hg_j_s j)).mul_const _]
        set b_st := (L * G_V * η * (T : ℝ) + L_V * Real.sqrt (G ^ 2 + σ ^ 2) / μ_hat) *
            (1 - η * μ / 2) ^ (T - 1) * ‖st.1 - thetaStar ℓ st.2.1‖ +
          G_V * G / μ * (1 - η * μ) ^ T +
          Real.sqrt η * σ * (L * G_V / (μ * Real.sqrt μ) +
            L_V * Real.sqrt (G ^ 2 + σ ^ 2) / (Real.sqrt μ * μ_hat)) +
          δ * G_V * G / min (μ ^ 2) (μ_hat ^ 2)
        have hb_nn : 0 ≤ b_st :=
          (abs_nonneg _).trans (round_coordGrad_bias_le hcurv hval hhess horacle has_noise
            hval_oracle hT hD θ₀ hG hGV hη0 hη_hat hη_curv st.2.2 hst ⟨0, hm⟩)
        have hterm_j : ∀ j : Fin m, ∫ s, (coordGrad (outerObj ℓ valLoss) st.2.1 j -
            stocHypergrad H_approx gradEst valGradEst η T st.1 st.2.1 s j) * (st.2.1 j - wStar j)
            ∂(roundMeasure ν T) ≤ b_st * |st.2.1 j - wStar j| := fun j ↦ by
          rw [integral_mul_const]; change (∫ s, (coordGrad (outerObj ℓ valLoss) st.2.1 j -
            stocHypergrad H_approx gradEst valGradEst η T st.1 st.2.1 s j) ∂(roundMeasure ν T)) *
              _ ≤ _
          rw [integral_sub (integrable_const _) (hg_j_s j), integral_const,
            probReal_univ, smul_eq_mul, one_mul]
          exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right
            (round_coordGrad_bias_le hcurv hval hhess horacle has_noise hval_oracle hT hD θ₀ hG hGV
              hη0 hη_hat hη_curv st.2.2 hst j) (abs_nonneg _)))
        refine (Finset.sum_le_sum fun j _ ↦ hterm_j j).trans ?_
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (simplex_l1_sub_le_two st.2.2 hwStar) hb_nn).trans_eq ?_
        dsimp only [B_fn, A_coef, B_const, b_st]; ring
      exact ⟨hΦ_int, hM_le, hB_le⟩
    obtain ⟨hint, hle⟩ := integral_alg3_round_ae_le horacle (oracle_meas' hval_oracle) hH_meas hiid
      hm θ₀ k hGood hgood hΦ_meas (fun st hst ↦ (hΦ_slice st hst).1) measurable_const
      (integrable_const M_c) hB_int (fun st hst ↦ (hΦ_slice st hst).2.1)
      (fun st hst ↦ (hΦ_slice st hst).2.2)
    conv_rhs at hle => simp only [B_fn, alg3State_def]
    rw [integral_add (hdist_int.const_mul A_coef) (integrable_const B_const), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    have hA_nn : 0 ≤ A_coef := by
      have hq0 : 0 ≤ 1 - η * μ / 2 := by
        linarith [(one_sub_mul_mu_nonneg hcurv hw₀ hη0.le hη_curv).1, mul_nonneg hη0.le hμ.le]
      have := (hasGradNormBoundOn_iff.mp hGV).1; dsimp only [A_coef]; positivity
    exact ⟨hint, hle.trans (add_le_add (mul_le_mul_of_nonneg_left hdist_le hA_nn) le_rfl)⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hjensen : ∀ ω, outerObj ℓ valLoss (ergodicWeights (fun k ↦ wSeq k ω) K) -
      outerObj ℓ valLoss wStar ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ((∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) +
          Φ_bias (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, ξ k ω)) := fun ω ↦ by
    have herg_eq : ergodicWeights (fun k ↦ wSeq k ω) K =
        ∑ k ∈ Finset.range K, (K : ℝ)⁻¹ • wSeq k ω := by rw [ergodicWeights_def, Finset.smul_sum]
    have hconv_le := herg_eq ▸ hconv.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hK_pos.le)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne'])
      (fun k _ ↦ alg3Weights_mem_simplexSet H_approx gradEst valGradEst η α T θ₀ hw₀ ξ k ω)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv_le
    have hstep_k : ∀ k ∈ Finset.range K, outerObj ℓ valLoss (wSeq k ω) - outerObj ℓ valLoss wStar ≤
        (∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) +
          Φ_bias (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, ξ k ω) := fun k _ ↦ by
      have h1 := outerObj_sub_le_sum_coordGrad hcurv hval hconv
        (alg3Weights_mem_simplexSet H_approx gradEst valGradEst η α T θ₀ hw₀ ξ k ω) hwStar
      refine h1.trans_eq ?_
      simp only [Φ_bias, alg3State_def, gSeq, wSeq, w₀]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_k) (inv_nonneg.mpr hK_pos.le)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hK_pos.ne'] at hsum
    linarith
  have hrhs_k : ∀ k ∈ Finset.range K, Integrable (fun ω ↦
      (∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) +
        Φ_bias (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, ξ k ω)) P :=
    fun k hk ↦ ((hreg_int k (Finset.mem_range.mp hk)).add (hbias_k k).1).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply, gSeq, wSeq, w₀])
  have hrhs_int := (integrable_finsetSum (Finset.range K)
    (f := fun k ω ↦ (∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) +
      Φ_bias (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, ξ k ω))
    hrhs_k).const_mul (K : ℝ)⁻¹
  have hint_tot := integral_mono (herg_int.sub (integrable_const _)) hrhs_int hjensen
  rw [integral_sub' herg_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, hwStar_eq, integral_const_mul, integral_finsetSum (Finset.range K)
      (f := fun k ω ↦ (∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) +
        Φ_bias (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, ξ k ω))
      hrhs_k] at hint_tot
  have hsplit_sum : (∑ k ∈ Finset.range K,
      ∫ ω, ((∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) +
        Φ_bias (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, ξ k ω)) ∂P) =
      (∑ k ∈ Finset.range K, ∫ ω, (∑ j : Fin m, gSeq k ω j * (wSeq k ω j - wStar j)) ∂P) +
      (∑ k ∈ Finset.range K, ∫ ω, Φ_bias (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω,
        ξ k ω) ∂P) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k hk ↦
      integral_add (hreg_int k (Finset.mem_range.mp hk)) (hbias_k k).1
  have hbias_sum : (∑ k ∈ Finset.range K, ∫ ω,
      Φ_bias (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, ξ k ω) ∂P) ≤
      (K : ℝ) * (A_coef * R_bar + B_const) :=
    (Finset.sum_le_sum fun k _ ↦ (hbias_k k).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  rw [hsplit_sum] at hint_tot
  have hdiv := mul_le_mul_of_nonneg_left (add_le_add hreg_le hbias_sum) (inv_nonneg.mpr hK_pos.le)
  have halg : (K : ℝ)⁻¹ * (Real.log m / α + (K : ℝ) * α * G_max ^ 2 / 2 +
      (K : ℝ) * (A_coef * R_bar + B_const)) =
      Real.log m / ((K : ℝ) * α) + α * (G ^ 2 + σ ^ 2) * (G_V ^ 2 + σ ^ 2) / μ_hat ^ 2 +
        A_coef * R_bar + B_const := by
    rw [hGmax_sq]; have := hK_pos.ne'; have := hα.ne'; have := hμ_hat.ne'; field_simp; ring
  rw [halg] at hdiv; dsimp only [A_coef, B_const] at hdiv; linarith

end Nonasymptotic

end Papers.arxiv_2602_19510
