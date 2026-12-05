module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144 (v1),
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.GeneralizedChiSquare

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Independence.InfinitePi

/-!
# Plug-In and Monte Carlo Generalized Chi-Square Calibration

Formalizes oracle asymptotic coverage, continuity of the weighted Hessian eigenvalues and
generalized chi-square calibration quantiles on the simplex, plug-in consistency in probability,
plug-in asymptotic coverage, Monte Carlo conditional calibration quantile consistency and
coverage, and a concrete joint-space non-vacuity witness for `arXiv:2610.30144v1`.

## Main declarations

* `Papers.arxiv_2610_30144.tendsto_asymptotic_coverage_generalizedChiSquare`: oracle coverage.
* `Papers.arxiv_2610_30144.continuousWithinAt_weightedHessianMatrix`,
  `Papers.arxiv_2610_30144.continuousWithinAt_weightedHessianPosEigs`,
  `Papers.arxiv_2610_30144.continuous_generalizedChiSquareMeasure_prob`,
  `Papers.arxiv_2610_30144.tendsto_kolmogorovCdfDist_weightedHessianPosEigs`,
  `Papers.arxiv_2610_30144.continuousWithinAt_asymptoticCalibrationQuantile`: simplex continuity.
* `Papers.arxiv_2610_30144.tendsto_prob_addASmoothEstimator_dist_ge`,
  `Papers.arxiv_2610_30144.tendsto_prob_comp_simplex_of_continuousWithinAt`,
  `Papers.arxiv_2610_30144.tendsto_plugin_multinomialCov_inProbability`,
  `Papers.arxiv_2610_30144.tendsto_plugin_localMetricH_inProbability`,
  `Papers.arxiv_2610_30144.tendsto_plugin_weightedHessianPosEigs_inProbability`,
  `Papers.arxiv_2610_30144.tendsto_plugin_quantile_inProbability`: plug-in consistency.
* `Papers.arxiv_2610_30144.tendsto_coverage_of_quantile_inProbability`,
  `Papers.arxiv_2610_30144.tendsto_plugin_coverage`: Slutsky transfer and plug-in coverage.
* `Papers.arxiv_2610_30144.monteCarloCalibrationQuantile`,
  `Papers.arxiv_2610_30144.tendsto_monteCarlo_quantile_inProbability`,
  `Papers.arxiv_2610_30144.tendsto_plugin_monteCarlo_coverage`: Monte Carlo calibration.
* `Papers.arxiv_2610_30144.nonVacuityWitness_calibration`: non-vacuity witness on `Fin 3`.

## Source correspondence

* `main.tex` (`\label{thm:calibration}`, lines 345–350).
* `appendix.tex` (`appendix.tex:405-406`).

## Formalization notes

None.
-/

public section

open Finset Real Filter MeasureTheory ProbabilityTheory WithLp TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2610_30144

open scoped Papers.arxiv_2610_30144

private lemma scaled_tcDivergence_clt_and_cdf
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : 2 ≤ m) {X : ℕ → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P) (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let P' := multivariateGaussian 0 (multinomialCov p_star)
    let H_star := localMetricH C γ p_star (semiDualPotential C γ p_star p_star)
    let T : ℕ → Ω → ℝ := fun n ω ↦
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      2 * (n : ℝ) * tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde
    TendstoInDistribution T atTop (quadFormLp H_star) (fun _ ↦ P) P' ∧
      NullSingletonClass (P'.map (quadFormLp H_star)) ∧
      cdf (P'.map (quadFormLp H_star)) (asymptoticCalibrationQuantile C γ p_star (1 - δ)) =
        1 - δ := by
  have : NeZero (m - 1) := ⟨by omega⟩
  let P' := multivariateGaussian 0 (multinomialCov p_star)
  let H_star := localMetricH C γ p_star (semiDualPotential C γ p_star p_star)
  have hT_clt : TendstoInDistribution (fun n ω ↦
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      2 * (n : ℝ) * tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde)
      atTop (quadFormLp H_star) (fun _ ↦ P) P' := by
    rw [show quadFormLp H_star = fun ω' : EuclideanSpace ℝ (Fin m) ↦
        ∑ j : Fin m, ∑ k : Fin m, (id ω').ofLp j * (H_star j k * (id ω').ofLp k) by
      ext ω'; simp only [quadFormLp_def, quadFormVec_def, id_eq]]
    exact tendstoInDistribution_tcDivergence_quadraticForm h_indep h_ident hX_meas hp_star h_law
      C hγ ha (HasLaw.id (μ := P'))
  have h_law_q : HasLaw (quadFormLp H_star)
      (generalizedChiSquareMeasure (weightedHessianPosEigs C γ p_star)) P' :=
    hasLaw_quadFormLp_generalizedChiSquare C hγ hp_star (HasLaw.id (μ := P'))
  have hpos := weightedHessianPosEigs_pos C hγ hp_star
  refine ⟨hT_clt,
    by rw [h_law_q.map_eq]; exact nullSingletonClass_generalizedChiSquareMeasure hpos, ?_⟩
  rw [h_law_q.map_eq, asymptoticCalibrationQuantile_def]
  exact (isCdf_cdf _).apply_genInvCdf (continuous_cdf_generalizedChiSquareMeasure hpos)
    (by linarith) (by linarith)

/-- **Oracle generalized chi-square asymptotic coverage**: for $m \ge 2$, $\gamma > 0$, $a > 0$,
$\delta \in (0, 1)$, and i.i.d. categorical draws with $p^\star \in \Delta_m^\circ$, using the
oracle $(1 - \delta)$-quantile of $Z^{\mathsf T} H_{\gamma, p^\star} Z$ divided by $2n$ yields
asymptotic coverage $1 - \delta$. -/
theorem tendsto_asymptotic_coverage_generalizedChiSquare
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : 2 ≤ m) {X : ℕ → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P) (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde ≤
        asymptoticCalibrationQuantile C γ p_star (1 - δ) / (2 * (n : ℝ))})
      atTop (𝓝 (1 - δ)) := by
  obtain ⟨hT_clt, h_null, h_lim_eq⟩ := scaled_tcDivergence_clt_and_cdf hm h_indep h_ident hX_meas
    hp_star h_law C hγ ha hδ0 hδ1
  let c_star := asymptoticCalibrationQuantile C γ p_star (1 - δ)
  refine (h_lim_eq ▸ hT_clt.tendsto_cdf c_star).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Measure.cdf_map P _ (hT_clt.forall_aemeasurable n) c_star]
  congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
  exact (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * (n : ℝ))).symm

section SimplexContinuity

variable {m : ℕ}

private lemma continuous_multinomialCov :
    Continuous (multinomialCov : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) := by
  have hc (i : Fin m) : Continuous (fun p : Fin m → ℝ ↦ p i) := continuous_apply i
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  rcases eq_or_ne j k with rfl | hjk
  · simp only [multinomialCov_apply, ↓reduceIte]; exact (hc j).sub ((hc j).mul (hc j))
  · simp only [multinomialCov_apply, hjk, ↓reduceIte]
    exact continuous_const.sub ((hc j).mul (hc k))

/-- Continuity of the weighted Hessian matrix
$p \mapsto \Sigma(p)^{1/2} H_{\gamma, p}(\nu_{\gamma, p}) \Sigma(p)^{1/2}$ within $\Delta_m$
at $p^\star \in \Delta_m^\circ$. -/
theorem continuousWithinAt_weightedHessianMatrix (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ}
    (hγ : 0 < γ) {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m) :
    ContinuousWithinAt (weightedHessianMatrix C γ) (simplex m) p_star := by
  have hS : ContinuousWithinAt (fun r ↦ CFC.sqrt (multinomialCov r)) (simplex m) p_star :=
    (multinomialCov_posSemidef (interiorSimplex_subset_simplex m hp_star)).tendsto_cfc_sqrt
      continuous_multinomialCov.continuousWithinAt
      (eventually_mem_nhdsWithin.mono fun _ hr ↦ multinomialCov_posSemidef hr)
  rw [show weightedHessianMatrix C γ = fun r ↦
      CFC.sqrt (multinomialCov r) * localMetricH C γ r (semiDualPotential C γ r r) *
        CFC.sqrt (multinomialCov r) by ext r j k; simp only [weightedHessianMatrix_def]]
  exact (hS.mul (continuousWithinAt_localMetricH_self hp_star C hγ)).mul hS

/-- Continuity of the $m - 1$ leading sorted eigenvalues of the weighted Hessian matrix within
$\Delta_m$ at $p^\star \in \Delta_m^\circ$. -/
theorem continuousWithinAt_weightedHessianPosEigs (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ}
    (hγ : 0 < γ) {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m) :
    ContinuousWithinAt (weightedHessianPosEigs C γ) (simplex m) p_star := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε / ((m : ℝ) + 1); have hδ_pos : 0 < δ := by positivity
  have hK := continuousWithinAt_weightedHessianMatrix C hγ hp_star
  have hall : ∀ᶠ r in nhdsWithin p_star (simplex m), ∀ i j : Fin m,
      ‖weightedHessianMatrix C γ r i j - weightedHessianMatrix C γ p_star i j‖ ≤ δ :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
      (Metric.tendsto_nhds.1 ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hK i)) j) δ hδ_pos).mono
        fun r hr ↦ by simpa only [Real.dist_eq, Real.norm_eq_abs] using hr.le
  filter_upwards [hall] with r hr
  rw [dist_pi_lt_iff hε]; intro k
  rw [Real.dist_eq, weightedHessianPosEigs_def, weightedHessianPosEigs_def]
  have hbound := (weightedHessianMatrix_isHermitian C γ r).abs_eigenvalues₀_sub_le_of_entry_le
    (weightedHessianMatrix_isHermitian C γ p_star) hr
    ⟨k.1, (Nat.lt_of_lt_of_le k.2 (Nat.sub_le m 1)).trans_eq (Fintype.card_fin m).symm⟩
  simp only [Fintype.card_fin] at hbound
  exact hbound.trans_lt (by
    dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)

/-- Weak continuity of the generalized chi-square probability measure $w \mapsto
\mathcal{L}(\sum_r w_r \chi^2_{1, r})$ on $\mathbb{R}^k$. -/
theorem continuous_generalizedChiSquareMeasure_prob (k : ℕ) :
    Continuous (Y := ProbabilityMeasure ℝ) (fun w : Fin k → ℝ ↦
      ⟨generalizedChiSquareMeasure w, inferInstance⟩) := by
  let g : (Fin k → ℝ) → ProbabilityMeasure ℝ := fun w ↦
    ⟨generalizedChiSquareMeasure w, inferInstance⟩
  change Continuous g
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let μ_pi : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ chiSquaredMeasure 1
  rw [continuous_iff_continuousAt]; intro w₀
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro φ
  have hint_eq (w : Fin k → ℝ) :
      (∫ x, φ x ∂(g w : Measure ℝ)) = ∫ y : Fin k → ℝ, φ (∑ r, w r * y r) ∂μ_pi := by
    change ∫ x, φ x ∂(generalizedChiSquareMeasure w) = _
    rw [generalizedChiSquareMeasure_def]
    exact MeasureTheory.integral_map (Finset.measurable_sum _ fun r _ ↦
      measurable_const.mul (measurable_pi_apply r)).aemeasurable φ.continuous.aestronglyMeasurable
  simp_rw [hint_eq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖φ‖)
    (Eventually.of_forall fun w ↦ (φ.continuous.comp (continuous_finsetSum _ fun r _ ↦
      continuous_const.mul (continuous_apply r))).aestronglyMeasurable)
    (Eventually.of_forall fun w ↦ Eventually.of_forall fun y ↦ by
      simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm (∑ r, w r * y r))
    (integrable_const ‖φ‖)
    (Eventually.of_forall fun y ↦ φ.continuous.continuousAt.tendsto.comp
      (tendsto_finsetSum _ fun r _ ↦
        ((continuous_apply r).continuousAt.tendsto).mul tendsto_const_nhds))

/-- Convergence to zero of the Kolmogorov CDF distance between the generalized chi-square
distributions at $r \in \Delta_m$ and $p^\star \in \Delta_m^\circ$ as $r \to p^\star$. -/
theorem tendsto_kolmogorovCdfDist_weightedHessianPosEigs (hm : 2 ≤ m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m) :
    Tendsto (fun r ↦ kolmogorovCdfDist
      (cdf (generalizedChiSquareMeasure (weightedHessianPosEigs C γ r)))
      (cdf (generalizedChiSquareMeasure (weightedHessianPosEigs C γ p_star))))
      (nhdsWithin p_star (simplex m)) (𝓝 0) := by
  have : NeZero (m - 1) := ⟨by omega⟩
  let μs : (Fin m → ℝ) → ProbabilityMeasure ℝ := fun r ↦
    ⟨generalizedChiSquareMeasure (weightedHessianPosEigs C γ r), inferInstance⟩
  have h_tendsto : Tendsto μs (nhdsWithin p_star (simplex m)) (𝓝 (μs p_star)) :=
    ((continuous_generalizedChiSquareMeasure_prob (m - 1)).continuousAt
      (x := weightedHessianPosEigs C γ p_star)).tendsto.comp
      (continuousWithinAt_weightedHessianPosEigs C hγ hp_star)
  have : NullSingletonClass ((μs p_star : ProbabilityMeasure ℝ) : Measure ℝ) :=
    nullSingletonClass_generalizedChiSquareMeasure (weightedHessianPosEigs_pos C hγ hp_star)
  simpa only [μs, ProbabilityMeasure.coe_mk] using
    ProbabilityMeasure.tendsto_kolmogorovCdfDist_of_tendsto h_tendsto

/-- Continuity of the asymptotic generalized chi-square $q$-quantile within $\Delta_m$ at
$p^\star \in \Delta_m^\circ$ for $m \ge 2$ and $q \in (0, 1)$. -/
theorem continuousWithinAt_asymptoticCalibrationQuantile (hm : 2 ≤ m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousWithinAt (fun r ↦ asymptoticCalibrationQuantile C γ r q) (simplex m) p_star := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  have hmod := quantileModulus_asymptotic_pos hm C hγ hp_star hq0 hq1 (half_pos hε)
  filter_upwards [(tendsto_kolmogorovCdfDist_weightedHessianPosEigs hm C hγ hp_star).eventually
    (gt_mem_nhds hmod)] with r hr
  rw [Real.dist_eq, asymptoticCalibrationQuantile_def, asymptoticCalibrationQuantile_def]
  exact ((isCdf_cdf _).abs_genInvCdf_sub_le_of_kolmogorovCdfDist_lt (isCdf_cdf _) hq0 hr).trans_lt
    (half_lt_self hε)

end SimplexContinuity

private lemma addASmoothEstimator_eventually_mem_simplex {m : ℕ} {Ω : Type*} {X : ℕ → Ω → Fin m}
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ simplex m) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ n in atTop, ∀ ω : Ω,
      addASmoothEstimator m n a
        (fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0) ∈ simplex m := by
  have : NeZero m := neZero_of_mem_simplex hp_star
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn ω
  have h1 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2 : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  exact addASmoothEstimator_mem_simplex ha (by positivity)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    (by rw [Finset.sum_comm]; simp)

/-- Consistency in probability of the add-$a$ smoothed empirical probability estimator
$\widetilde p_n \to p^\star$. -/
theorem tendsto_prob_addASmoothEstimator_dist_ge
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P) (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ simplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    {a : ℝ} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      ε ≤ dist (addASmoothEstimator m n a N) p_star}) atTop (𝓝 0) := by
  let P' := multivariateGaussian 0 (multinomialCov p_star)
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun n ω ↦ WithLp.toLp 2 (addASmoothEstimator m n a
    (fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0))
  let θ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 p_star
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (n : ℝ)
  have hs : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hclt : TendstoInDistribution (fun (n : ℕ) ω ↦ s n • (Y n ω - θ)) atTop
      (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (fun _ ↦ P) P' := by
    rw [show (fun (n : ℕ) ω ↦ s n • (Y n ω - θ)) = fun (n : ℕ) ω ↦ WithLp.toLp 2 (fun j : Fin m ↦
        Real.sqrt (n : ℝ) * (addASmoothEstimator m n a
          (fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0) j - p_star j)) by
      ext n ω j; rfl]
    exact tendstoInDistribution_addASmoothEstimator_gaussian h_indep h_ident hX_meas hp_star h_law
      ha (HasLaw.id (μ := P'))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hs hclt hε)
  simp only [Set.mem_ofPred_eq, dist_eq_norm] at hω ⊢
  refine hω.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_)
  rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]
  have hsq : |addASmoothEstimator m n a
        (fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0) j - p_star j| =
      Real.sqrt (‖(Y n ω - θ).ofLp j‖ ^ 2) := by
    rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]; rfl
  exact hsq.trans_le (Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun k : Fin m ↦ ‖(Y n ω - θ).ofLp k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ j)))

/-- Transfer of convergence in probability across any map on $\mathbb{R}^m$ that is continuous
within the simplex $\Delta_m$ at $p^\star$. -/
theorem tendsto_prob_comp_simplex_of_continuousWithinAt
    {m : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {f : (Fin m → ℝ) → E} {p_star : Fin m → ℝ}
    (hf : ContinuousWithinAt f (simplex m) p_star) {p_hat : ℕ → Ω → Fin m → ℝ}
    (hp_simp : ∀ᶠ n in atTop, ∀ ω, p_hat n ω ∈ simplex m)
    (hp_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P.real {ω | η ≤ dist (p_hat n ω) p_star}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ dist (f (p_hat n ω)) (f p_star)}) atTop (𝓝 0) := by
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.1 hf ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hp_prob η hη_pos)
  filter_upwards [hp_simp] with n hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt; exact not_le_of_gt (hη (hn ω) hlt) hω

private lemma tendsto_prob_matrix_comp_simplex_of_continuousWithinAt
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ} {p_star : Fin m → ℝ}
    (hf : ContinuousWithinAt f (simplex m) p_star) {p_hat : ℕ → Ω → Fin m → ℝ}
    (hp_simp : ∀ᶠ n in atTop, ∀ ω, p_hat n ω ∈ simplex m)
    (hp_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P.real {ω | η ≤ dist (p_hat n ω) p_star}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω |
      open scoped Matrix.Norms.Frobenius in ε ≤ dist (f (p_hat n ω)) (f p_star)})
      atTop (𝓝 0) := by
  open scoped Matrix.Norms.Frobenius in
  let δ : ℝ := ε / ((m : ℝ) + 1); have hδ_pos : 0 < δ := by positivity
  have hpi : ContinuousWithinAt (fun r j k ↦ f r j k) (simplex m) p_star := by
    rw [ContinuousWithinAt, tendsto_pi_nhds]; intro j
    exact tendsto_pi_nhds.2 fun k ↦ (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hf j)) k
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.1 hpi δ hδ_pos
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hp_prob η hη_pos)
  filter_upwards [hp_simp] with n hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hentry (j k : Fin m) : ‖(f (p_hat n ω) - f p_star) j k‖ ≤ δ := by
    simpa only [Matrix.sub_apply, Real.dist_eq, Real.norm_eq_abs] using
      ((dist_pi_lt_iff hδ_pos).1 ((dist_pi_lt_iff hδ_pos).1 (hη (hn ω) hlt) j) k).le
  have hfrob : dist (f (p_hat n ω)) (f p_star) ≤ (m : ℝ) * δ := by
    rw [dist_eq_norm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hentry j k) 2)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (m : ℝ) * ((m : ℝ) * δ ^ 2) = ((m : ℝ) * δ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  exact not_le_of_gt (hfrob.trans_lt (by
    dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)) hω

/-- Plug-in consistency in probability of the multinomial Fisher covariance
$\Sigma(\widetilde p_n) \to \Sigma(p^\star)$. -/
theorem tendsto_plugin_multinomialCov_inProbability
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P) (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ simplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    {a : ℝ} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      open scoped Matrix.Norms.Frobenius in
      ε ≤ dist (multinomialCov p_tilde) (multinomialCov p_star)}) atTop (𝓝 0) :=
  tendsto_prob_matrix_comp_simplex_of_continuousWithinAt
    continuous_multinomialCov.continuousWithinAt
    (addASmoothEstimator_eventually_mem_simplex hp_star ha)
    (fun _ hη ↦ tendsto_prob_addASmoothEstimator_dist_ge h_indep h_ident hX_meas hp_star h_law
      ha hη) hε

/-- Plug-in consistency in probability of the intrinsic local Hessian metric
$H_{\gamma, \widetilde p_n} \to H_{\gamma, p^\star}$. -/
theorem tendsto_plugin_localMetricH_inProbability
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P) (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ℝ} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      open scoped Matrix.Norms.Frobenius in
      ε ≤ dist (localMetricH C γ p_tilde (semiDualPotential C γ p_tilde p_tilde))
        (localMetricH C γ p_star (semiDualPotential C γ p_star p_star))}) atTop (𝓝 0) :=
  tendsto_prob_matrix_comp_simplex_of_continuousWithinAt
    (continuousWithinAt_localMetricH_self hp_star C hγ)
    (addASmoothEstimator_eventually_mem_simplex (interiorSimplex_subset_simplex m hp_star) ha)
    (fun _ hη ↦ tendsto_prob_addASmoothEstimator_dist_ge h_indep h_ident hX_meas
      (interiorSimplex_subset_simplex m hp_star) h_law ha hη) hε

/-- Plug-in consistency in probability of the $m - 1$ positive eigenvalues of the weighted
Hessian $(\Sigma(\widetilde p_n))^{1/2} H_{\gamma, \widetilde p_n} (\Sigma(\widetilde p_n))^{1/2}$.
-/
theorem tendsto_plugin_weightedHessianPosEigs_inProbability
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P) (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ℝ} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      ε ≤ dist (weightedHessianPosEigs C γ p_tilde) (weightedHessianPosEigs C γ p_star)})
      atTop (𝓝 0) :=
  tendsto_prob_comp_simplex_of_continuousWithinAt
    (continuousWithinAt_weightedHessianPosEigs C hγ hp_star)
    (addASmoothEstimator_eventually_mem_simplex (interiorSimplex_subset_simplex m hp_star) ha)
    (fun _ hη ↦ tendsto_prob_addASmoothEstimator_dist_ge h_indep h_ident hX_meas
      (interiorSimplex_subset_simplex m hp_star) h_law ha hη) hε

/-- Plug-in consistency in probability of the asymptotic generalized chi-square $q$-quantile
$q_{\widetilde p_n}(q) \to q_{p^\star}(q)$ for $m \ge 2$ and $q \in (0, 1)$. -/
theorem tendsto_plugin_quantile_inProbability
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : 2 ≤ m) {X : ℕ → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P) (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a q : ℝ} (ha : 0 ≤ a) (hq0 : 0 < q) (hq1 : q < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      ε ≤ dist (asymptoticCalibrationQuantile C γ p_tilde q)
        (asymptoticCalibrationQuantile C γ p_star q)}) atTop (𝓝 0) :=
  tendsto_prob_comp_simplex_of_continuousWithinAt
    (continuousWithinAt_asymptoticCalibrationQuantile hm C hγ hp_star hq0 hq1)
    (addASmoothEstimator_eventually_mem_simplex (interiorSimplex_subset_simplex m hp_star) ha)
    (fun _ hη ↦ tendsto_prob_addASmoothEstimator_dist_ge h_indep h_ident hX_meas
      (interiorSimplex_subset_simplex m hp_star) h_law ha hη) hε

/-- **Slutsky coverage transfer under consistent random quantiles**: if $T_n \Rightarrow Z$ on
$\mathbb{R}$ where the law of $Z$ has no atoms, and random thresholds $\widehat c_n$ converge in
probability to $c^\star$, then $\mathbb{P}(T_n \le \widehat c_n) \to F_Z(c^\star)$. -/
theorem tendsto_coverage_of_quantile_inProbability
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℕ → Ω → ℝ} {Z : Ω' → ℝ} [NullSingletonClass (P'.map Z)]
    (hT : TendstoInDistribution T atTop Z (fun _ ↦ P) P')
    {c_hat : ℕ → Ω → ℝ} {c_star : ℝ}
    (hc_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (c_hat n ω) c_star}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | T n ω ≤ c_hat n ω}) atTop (𝓝 (cdf (P'.map Z) c_star)) := by
  let G : ℝ → ℝ := cdf (P'.map Z)
  rw [Metric.tendsto_atTop]; intro η hη
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1
    ((Measure.continuous_cdf_of_noAtoms (P'.map Z)).continuousAt (x := c_star)) (η / 3) hη3
  let ε : ℝ := δ / 2; have hε_pos : 0 < ε := half_pos hδ_pos
  have h_cdf_hi : G (c_star + ε) < G c_star + η / 3 := by
    have h1 := hδ (x := c_star + ε) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]; exact half_lt_self hδ_pos)
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
  have h_cdf_lo : G c_star - η / 3 < G (c_star - ε) := by
    have h1 := hδ (x := c_star - ε) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos]
      exact half_lt_self hδ_pos)
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
  have hT_hi : ∀ᶠ n in atTop, P.real {ω | T n ω ≤ c_star + ε} < G (c_star + ε) + η / 3 :=
    ((hT.tendsto_cdf (c_star + ε)).eventually (gt_mem_nhds (lt_add_of_pos_right _ hη3))).mono
      fun n hn ↦ by rwa [Measure.cdf_map P (T n) (hT.forall_aemeasurable n) (c_star + ε)] at hn
  have hT_lo : ∀ᶠ n in atTop, G (c_star - ε) - η / 3 < P.real {ω | T n ω ≤ c_star - ε} :=
    ((hT.tendsto_cdf (c_star - ε)).eventually (lt_mem_nhds (sub_lt_self _ hη3))).mono
      fun n hn ↦ by rwa [Measure.cdf_map P (T n) (hT.forall_aemeasurable n) (c_star - ε)] at hn
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hT_hi.and (hT_lo.and ((hc_prob ε hε_pos).eventually (gt_mem_nhds hη3))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_hi, hn_lo, hn_c⟩ := hN n hn
  have hsub_hi : {ω | T n ω ≤ c_hat n ω} ⊆
      {ω | T n ω ≤ c_star + ε} ∪ {ω | ε ≤ dist (c_hat n ω) c_star} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    exact (le_or_gt ε (dist (c_hat n ω) c_star)).elim Or.inr fun hc ↦
      Or.inl (by linarith [(abs_lt.mp (Real.dist_eq (c_hat n ω) c_star ▸ hc)).2])
  have hsub_lo : {ω | T n ω ≤ c_star - ε} ⊆
      {ω | T n ω ≤ c_hat n ω} ∪ {ω | ε ≤ dist (c_hat n ω) c_star} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    exact (le_or_gt ε (dist (c_hat n ω) c_star)).elim Or.inr fun hc ↦
      Or.inl (by linarith [(abs_lt.mp (Real.dist_eq (c_hat n ω) c_star ▸ hc)).1])
  have h_up : P.real {ω | T n ω ≤ c_hat n ω} < G c_star + η :=
    ((measureReal_mono (μ := P) hsub_hi).trans (measureReal_union_le _ _)).trans_lt
      (by linarith)
  have h_lo : G c_star - η < P.real {ω | T n ω ≤ c_hat n ω} := by
    have := (measureReal_mono (μ := P) hsub_lo).trans (measureReal_union_le _ _); linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma tendsto_coverage_tcDivergence_of_threshold
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : 2 ≤ m) {X : ℕ → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P) (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) (hδ1 : δ < 1) {c_hat : ℕ → Ω → ℝ}
    (hc_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      P.real {ω | ε ≤ dist (c_hat n ω) (asymptoticCalibrationQuantile C γ p_star (1 - δ))})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde ≤
        c_hat n ω / (2 * (n : ℝ))}) atTop (𝓝 (1 - δ)) := by
  obtain ⟨hT_clt, h_null, h_lim_eq⟩ := scaled_tcDivergence_clt_and_cdf hm h_indep h_ident hX_meas
    hp_star h_law C hγ ha hδ0 hδ1
  refine (h_lim_eq ▸ tendsto_coverage_of_quantile_inProbability hT_clt
    (c_star := asymptoticCalibrationQuantile C γ p_star (1 - δ)) hc_prob).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  exact (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * (n : ℝ))).symm

/-- **Plug-in generalized chi-square asymptotic coverage**: for $m \ge 2$, $\gamma > 0$, $a > 0$,
$\delta \in (0, 1)$, and i.i.d. categorical draws with $p^\star \in \Delta_m^\circ$, calibrating
the divergence ball by the plug-in quantile $q_{\widetilde p_n}(1 - \delta) / (2n)$ achieves
asymptotic coverage $1 - \delta$. -/
theorem tendsto_plugin_coverage
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : 2 ≤ m) {X : ℕ → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P) (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde ≤
        asymptoticCalibrationQuantile C γ p_tilde (1 - δ) / (2 * (n : ℝ))})
      atTop (𝓝 (1 - δ)) :=
  tendsto_coverage_tcDivergence_of_threshold hm h_indep h_ident hX_meas hp_star h_law C hγ ha
    hδ0 hδ1 (fun _ hε ↦ tendsto_plugin_quantile_inProbability hm h_indep h_ident hX_meas hp_star
      h_law C hγ ha.le (by linarith) (by linarith) hε)

/-- Monte Carlo plug-in generalized chi-square calibration $q$-quantile computed from $B$
standard Gaussian draws $\xi_1, \dots, \xi_B \sim \mathcal{N}(0, I_m)$ via
$\widehat q_{n, B}(q) = \inf \{t : \frac{1}{B} \sum_{b=1}^B \mathbf{1}_{Q_b \le t} \ge q\}$ where
$Q_b = \xi_b^{\mathsf T} \Sigma(p)^{1/2} H_{\gamma, p} \Sigma(p)^{1/2} \xi_b$ (returning $0$ when
$B = 0$). -/
noncomputable def monteCarloCalibrationQuantile {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ)
    (γ : ℝ) (p : Fin m → ℝ) (q : ℝ) {B : ℕ} (ξ : Fin B → EuclideanSpace ℝ (Fin m)) : ℝ :=
  if hB : 0 < B then
    let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
    let H := localMetricH C γ p (semiDualPotential C γ p p)
    let S_sqrt := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (multinomialCov p))
    genInvCdf (empiricalCdfOfFintype (fun b : Fin B ↦ quadFormLp H (S_sqrt (ξ b)))) q
  else 0

lemma monteCarloCalibrationQuantile_def {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ)
    (γ : ℝ) (p : Fin m → ℝ) (q : ℝ) {B : ℕ} [NeZero B]
    (ξ : Fin B → EuclideanSpace ℝ (Fin m)) :
    monteCarloCalibrationQuantile C γ p q ξ =
      let H := localMetricH C γ p (semiDualPotential C γ p p)
      let S_sqrt := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (multinomialCov p))
      genInvCdf (empiricalCdfOfFintype (fun b : Fin B ↦ quadFormLp H (S_sqrt (ξ b)))) q := by
  simp [monteCarloCalibrationQuantile, NeZero.pos B]

private lemma measurable_monteCarloCalibrationQuantile {m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (p : Fin m → ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (B : ℕ) :
    Measurable (fun ξ : Fin B → EuclideanSpace ℝ (Fin m) ↦
      monteCarloCalibrationQuantile C γ p q ξ) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp [monteCarloCalibrationQuantile]
  · let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
    let H := localMetricH C γ p (semiDualPotential C γ p p)
    let S_sqrt := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (multinomialCov p))
    have h_map_meas : Measurable (fun ξ : Fin B → EuclideanSpace ℝ (Fin m) ↦
        fun b : Fin B ↦ quadFormLp H (S_sqrt (ξ b))) :=
      (continuous_pi fun b ↦
        (continuous_quadFormLp H).comp (S_sqrt.continuous.comp (continuous_apply b))).measurable
    refine measurable_of_Iic fun z ↦ ?_
    rw [show (fun ξ : Fin B → EuclideanSpace ℝ (Fin m) ↦
          monteCarloCalibrationQuantile C γ p q ξ) ⁻¹' Set.Iic z =
        (fun ξ : Fin B → EuclideanSpace ℝ (Fin m) ↦
          empiricalCdfOfFintype (fun b : Fin B ↦ quadFormLp H (S_sqrt (ξ b))) z) ⁻¹' Set.Ici q by
        ext ξ; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici,
          monteCarloCalibrationQuantile, hB, ↓reduceDIte, empiricalCdfOfFintype_def]
        exact (isCdf_cdf _).genInvCdf_le_iff hq0 hq1]
    exact ((measurable_empiricalCdfOfFintype_apply z).comp h_map_meas) measurableSet_Ici

/-- **Monte Carlo calibration quantile consistency in probability**: for $m \ge 2$, $\gamma > 0$,
$a > 0$, $\delta \in (0, 1)$, i.i.d. categorical draws $X_k$ independent of i.i.d. standard
Gaussian draws $\xi_b \sim \mathcal{N}(0, I_m)$, and $B_n \to \infty$, the Monte Carlo
conditional $(1 - \delta)$-quantile converges in probability to the oracle quantile
$q_{p^\star}(1 - \delta)$. -/
theorem tendsto_monteCarlo_quantile_inProbability
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : 2 ≤ m) {X : ℕ → Ω → Fin m} (hX_indep : iIndepFun X P)
    (hX_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P) (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ b : ℕ, HasLaw (ξ b) (stdGaussian (EuclideanSpace ℝ (Fin m))) P)
    (hξ_meas : ∀ b : ℕ, Measurable (ξ b))
    (hXξ_indep : IndepFun (fun ω k ↦ X k ω) (fun ω b ↦ ξ b ω) P)
    {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω |
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      ε ≤ dist (monteCarloCalibrationQuantile C γ p_tilde (1 - δ)
          (fun b : Fin (B n) ↦ ξ b.1 ω))
        (asymptoticCalibrationQuantile C γ p_star (1 - δ))}) atTop (𝓝 0) := by
  intro ε hε
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp_star)
  have : NeZero (m - 1) := ⟨by omega⟩
  let q : ℝ := 1 - δ; have ⟨hq0, hq1⟩ : 0 < q ∧ q < 1 := ⟨by linarith, by linarith⟩
  let G_star : ℝ → ℝ := cdf (generalizedChiSquareMeasure (weightedHessianPosEigs C γ p_star))
  let c_star : ℝ := asymptoticCalibrationQuantile C γ p_star q
  let q_mod : ℝ := quantileModulus G_star q (ε / 2)
  have hq_mod_pos : 0 < q_mod :=
    quantileModulus_asymptotic_pos hm C hγ hp_star hq0 hq1 (half_pos hε)
  let η : ℝ := q_mod / 5; have hη_pos : 0 < η := by positivity
  obtain ⟨K, t, hgrid_bound⟩ := exists_kolmogorovCdfDist_grid_bound (monotone_cdf _)
    (continuous_cdf_generalizedChiSquareMeasure (weightedHessianPosEigs_pos C hγ hp_star))
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) (by positivity : 0 < 2 * η)
  obtain ⟨η_p, hηp_pos, hηp_spec⟩ := Metric.tendsto_nhdsWithin_nhds.1
    (tendsto_kolmogorovCdfDist_weightedHessianPosEigs hm C hγ hp_star) η hη_pos
  have hηp_bound : ∀ r ∈ simplex m, dist r p_star < η_p → ∀ x : ℝ,
      |cdf (generalizedChiSquareMeasure (weightedHessianPosEigs C γ r)) x - G_star x| ≤ η := by
    intro r hr hrd x
    have h1 := hηp_spec hr hrd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (kolmogorovCdfDist_def _ _ ▸ Real.sSup_nonneg
      (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _))] at h1
    exact (abs_sub_le_kolmogorovCdfDist
      (bddAbove_range_abs_sub_of_Icc (isCdf_cdf _).mem_Icc (isCdf_cdf _).mem_Icc) x).trans h1.le
  let p_tilde_of : (n : ℕ) → (Fin n → Fin m) → (Fin m → ℝ) := fun n s ↦
    addASmoothEstimator m n a (fun l ↦ ∑ k : Fin n, if s k = l then (1 : ℝ) else 0)
  have hp_tilde_eq (n : ℕ) (ω : Ω) : addASmoothEstimator m n a
        (fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0) =
      p_tilde_of n (fun k : Fin n ↦ X k.1 ω) := by
    ext l; simp only [p_tilde_of, addASmoothEstimator_def]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if X k ω = l then (1 : ℝ) else 0) n]
  have hp_prob_bad : Tendsto (fun n : ℕ ↦ P.real {ω |
      η_p ≤ dist (p_tilde_of n (fun k : Fin n ↦ X k.1 ω)) p_star}) atTop (𝓝 0) :=
    (tendsto_prob_addASmoothEstimator_dist_ge hX_indep hX_ident hX_meas
      (interiorSimplex_subset_simplex m hp_star) h_law ha.le hηp_pos).congr fun n ↦
      congrArg P.real (by ext ω; simp only [Set.mem_ofPred_eq, ← hp_tilde_eq n ω])
  have h_slice_bound : ∀ n : ℕ, 0 < B n → ∀ s : Fin n → Fin m,
      dist (p_tilde_of n s) p_star < η_p →
      (P.map (fun ω (b : Fin (B n)) ↦ ξ b.1 ω)).real
        {y | ε ≤ dist (monteCarloCalibrationQuantile C γ (p_tilde_of n s) q y) c_star} ≤
        ((K : ℝ) + 2) / (4 * η ^ 2 * (B n : ℝ)) := by
    intro n hBn_pos s hs_dist
    let _ : Nonempty (Fin (B n)) := ⟨⟨0, hBn_pos⟩⟩
    let r : Fin m → ℝ := p_tilde_of n s
    have hr_int : r ∈ interiorSimplex m := by
      have hc0 (l : Fin m) : 0 ≤ ∑ k : Fin n, if s k = l then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      have hcsum : (∑ l : Fin m, ∑ k : Fin n, if s k = l then (1 : ℝ) else 0) = n := by
        rw [Finset.sum_comm]; simp
      have hden : 0 < (n : ℝ) + m * a := by
        have : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m); positivity
      exact mem_interiorSimplex_iff.2 ⟨fun l ↦ by
        dsimp only [r, p_tilde_of]; rw [addASmoothEstimator_def]
        exact div_pos (by linarith [hc0 l, ha]) hden,
        (mem_simplex_iff.1 (addASmoothEstimator_mem_simplex ha.le hden hc0 hcsum)).2⟩
    let H_r := localMetricH C γ r (semiDualPotential C γ r r)
    let S_sqrt_r := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (multinomialCov r))
    let Z_r : Fin (B n) → Ω → ℝ := fun b ω ↦ quadFormLp H_r (S_sqrt_r (ξ b.1 ω))
    have hZ_meas (b : Fin (B n)) : Measurable (Z_r b) :=
      ((continuous_quadFormLp H_r).comp S_sqrt_r.continuous).measurable.comp (hξ_meas b.1)
    have hZ_indep : Pairwise fun b₁ b₂ ↦ IndepFun (Z_r b₁) (Z_r b₂) P := fun _ _ hne ↦
      ((hξ_indep.precomp Fin.val_injective).comp (fun _ y ↦ quadFormLp H_r (S_sqrt_r y))
        (fun _ ↦ ((continuous_quadFormLp H_r).comp S_sqrt_r.continuous).measurable)).indepFun hne
    let Q_r : Measure ℝ := generalizedChiSquareMeasure (weightedHessianPosEigs C γ r)
    have hZ_law (b : Fin (B n)) : P.map (Z_r b) = Q_r :=
      (hasLaw_quadFormLp_generalizedChiSquare C hγ hr_int ⟨(S_sqrt_r.continuous.measurable.comp
        (hξ_meas b.1)).aemeasurable, by
          rw [← Measure.map_map (f := ξ b.1) (g := S_sqrt_r) S_sqrt_r.continuous.measurable
            (hξ_meas b.1), (hξ_law b.1).map_eq,
            ← multivariateGaussian_zero_eq_map_stdGaussian_sqrt]⟩).map_eq
    rw [map_measureReal_apply (Measurable.of_eval fun b ↦ hξ_meas b.1) (measurableSet_le
      measurable_const ((measurable_monteCarloCalibrationQuantile C γ r hq0 hq1 (B n)).dist
        measurable_const))]
    let E : Fin (K + 2) → Set Ω := fun k ↦
      {ω | η ≤ |empiricalCdfOfFintype (fun b : Fin (B n) ↦ Z_r b ω) (t k) - cdf Q_r (t k)|}
    have hsub : {ω : Ω | ε ≤ dist (monteCarloCalibrationQuantile C γ r q
          (fun b : Fin (B n) ↦ ξ b.1 ω)) c_star} ⊆ ⋃ k, E k := by
      intro ω hω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E] at hω ⊢
      by_contra! h_all
      have hkolm_lt : kolmogorovCdfDist
          (empiricalCdfOfFintype (fun b : Fin (B n) ↦ Z_r b ω)) G_star < q_mod :=
        (hgrid_bound _ (monotone_empiricalCdfOfFintype _)
          (fun x ↦ ⟨empiricalCdfOfFintype_nonneg _ x, empiricalCdfOfFintype_le_one _ x⟩)
          fun k ↦ (abs_sub_le _ (cdf Q_r (t k)) _).trans (by
            linarith [(h_all k).le,
              hηp_bound r (interiorSimplex_subset_simplex m hr_int) hs_dist (t k)])).trans_lt
          (by dsimp only [η]; linarith)
      have hq_le := IsCdf.abs_genInvCdf_sub_le_of_kolmogorovCdfDist_lt
        (by rw [empiricalCdfOfFintype_def]; exact isCdf_cdf _) (isCdf_cdf _) hq0 hkolm_lt
      simp only [monteCarloCalibrationQuantile, hBn_pos, ↓reduceDIte, Real.dist_eq, H_r,
        S_sqrt_r, Z_r, c_star, asymptoticCalibrationQuantile_def] at hω hq_le
      linarith
    have h_union_le : P.real (⋃ k, E k) ≤ ∑ k, P.real (E k) := by
      simp only [Measure.real]; rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
        (by simpa only [tsum_fintype] using measure_iUnion_le (μ := P) E)
    have h_markov (k : Fin (K + 2)) : P.real (E k) ≤ 1 / (4 * η ^ 2 * (B n : ℝ)) := by
      let f : Ω → ℝ := fun ω ↦
        (empiricalCdfOfFintype (fun b : Fin (B n) ↦ Z_r b ω) (t k) - cdf Q_r (t k)) ^ 2
      have hf_int : Integrable f P := Integrable.of_bound
        ((((measurable_empiricalCdfOfFintype_apply (t k)).comp
          (Measurable.of_eval hZ_meas)).sub measurable_const).pow_const 2).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by
          have h0 := empiricalCdfOfFintype_nonneg (fun b : Fin (B n) ↦ Z_r b ω) (t k)
          have h1 := empiricalCdfOfFintype_le_one (fun b : Fin (B n) ↦ Z_r b ω) (t k)
          have hdiff :
              |empiricalCdfOfFintype (fun b : Fin (B n) ↦ Z_r b ω) (t k) - cdf Q_r (t k)| ≤ 1 :=
            abs_sub_le_iff.mpr
              ⟨by linarith [cdf_nonneg Q_r (t k)], by linarith [cdf_le_one Q_r (t k)]⟩
          dsimp only [f]; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq (one_pow 2))
      have h_set_eq : E k = {ω : Ω | η ^ 2 ≤ f ω} := by
        ext ω; simp only [E, Set.mem_ofPred_eq, f, ← sq_abs (empiricalCdfOfFintype _ _ - cdf Q_r _)]
        exact (sq_le_sq₀ hη_pos.le (abs_nonneg _)).symm
      have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hf_int (η ^ 2)
      have hmse := integral_sq_empiricalCdfOfFintype_sub_cdf_le hZ_meas hZ_law hZ_indep (t k)
      rw [Fintype.card_fin] at hmse
      rw [h_set_eq]
      exact ((le_div_iff₀' (sq_pos_of_pos hη_pos)).2 (hmk.trans hmse)).trans_eq (by ring)
    refine ((measureReal_mono hsub).trans h_union_le).trans
      ((Finset.sum_le_sum fun k _ ↦ h_markov k).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
      Nat.cast_ofNat, nsmul_eq_mul]; ring
  have h_bound_ev : ∀ᶠ n in atTop, P.real {ω |
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      ε ≤ dist (monteCarloCalibrationQuantile C γ p_tilde (1 - δ)
          (fun b : Fin (B n) ↦ ξ b.1 ω)) c_star} ≤
      P.real {ω | η_p ≤ dist (p_tilde_of n (fun k : Fin n ↦ X k.1 ω)) p_star} +
        ((K : ℝ) + 2) / (4 * η ^ 2 * (B n : ℝ)) := by
    filter_upwards [hB.eventually (eventually_gt_atTop 0)] with n hBn_pos
    let S_X : Ω → (Fin n → Fin m) := fun ω k ↦ X k.1 ω
    let S_ξ : Ω → (Fin (B n) → EuclideanSpace ℝ (Fin m)) := fun ω b ↦ ξ b.1 ω
    have hSX_meas : Measurable S_X := Measurable.of_eval fun k ↦ hX_meas k.1
    have hSξ_meas : Measurable S_ξ := Measurable.of_eval fun b ↦ hξ_meas b.1
    let A_n : Set ((Fin n → Fin m) × (Fin (B n) → EuclideanSpace ℝ (Fin m))) :=
      {p | ε ≤ dist (monteCarloCalibrationQuantile C γ (p_tilde_of n p.1) q p.2) c_star}
    have hA_meas : MeasurableSet A_n := by
      rw [show A_n = ⋃ s : Fin n → Fin m, ({s} ×ˢ {y |
            ε ≤ dist (monteCarloCalibrationQuantile C γ (p_tilde_of n s) q y) c_star}) by
          ext ⟨s, y⟩; simp only [A_n, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod,
            Set.mem_singleton_iff]; exact ⟨fun h ↦ ⟨s, rfl, h⟩, fun ⟨_, h, hy⟩ ↦ h ▸ hy⟩]
      exact MeasurableSet.iUnion fun s ↦ MeasurableSet.prod (measurableSet_singleton s)
        (measurableSet_le measurable_const ((measurable_monteCarloCalibrationQuantile C γ
          (p_tilde_of n s) hq0 hq1 (B n)).dist measurable_const))
    let P_X := P.map S_X; let P_ξ := P.map S_ξ
    rw [show {ω : Ω |
          let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
          let p_tilde := addASmoothEstimator m n a N
          ε ≤ dist (monteCarloCalibrationQuantile C γ p_tilde (1 - δ)
              (fun b : Fin (B n) ↦ ξ b.1 ω)) c_star} =
        (fun ω ↦ (S_X ω, S_ξ ω)) ⁻¹' A_n by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, A_n, S_X, S_ξ, q, ← hp_tilde_eq n ω],
      ← map_measureReal_apply (hSX_meas.prodMk hSξ_meas) hA_meas,
      IndepFun.map_prod_eq_prod_map_map hSX_meas.aemeasurable hSξ_meas.aemeasurable
        (hXξ_indep.comp (Measurable.of_eval fun k : Fin n ↦ measurable_pi_apply k.1)
          (Measurable.of_eval fun b : Fin (B n) ↦ measurable_pi_apply b.1)),
      Measure.real, Measure.prod_apply hA_meas]
    let M_n : ℝ := ((K : ℝ) + 2) / (4 * η ^ 2 * (B n : ℝ))
    let Bad : Set (Fin n → Fin m) := {s | η_p ≤ dist (p_tilde_of n s) p_star}
    have h_lint : (∫⁻ s, P_ξ (Prod.mk s ⁻¹' A_n) ∂P_X) ≤ P_X Bad + ENNReal.ofReal M_n :=
      (lintegral_mono (g := fun s ↦ Bad.indicator (fun _ ↦ 1) s + ENNReal.ofReal M_n)
        fun s ↦ by
        dsimp only; by_cases hs : s ∈ Bad
        · rw [Set.indicator_of_mem hs]
          exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ]; exact le_self_add)
        · rw [Set.indicator_of_notMem hs, zero_add, ← ofReal_measureReal (measure_ne_top P_ξ _)]
          exact ENNReal.ofReal_le_ofReal (h_slice_bound n hBn_pos s (not_le.mp hs))).trans_eq (by
        rw [lintegral_add_right _ measurable_const,
          lintegral_indicator₀ MeasurableSet.of_discrete.nullMeasurableSet,
          setLIntegral_one, lintegral_const, measure_univ, mul_one])
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨measure_ne_top P_X _, ENNReal.ofReal_ne_top⟩) h_lint).trans_eq ?_
    rw [ENNReal.toReal_add (measure_ne_top P_X _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    change P_X.real Bad + M_n = _
    rw [map_measureReal_apply hSX_meas MeasurableSet.of_discrete]; rfl
  have hM_lim : Tendsto (fun n : ℕ ↦ ((K : ℝ) + 2) / (4 * η ^ 2 * (B n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hB))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_bound_ev
    (by simpa only [add_zero] using hp_prob_bad.add hM_lim)

/-- **Monte Carlo plug-in generalized chi-square asymptotic coverage**: under the hypotheses of
`tendsto_monteCarlo_quantile_inProbability`, calibrating the divergence ball by the Monte Carlo
conditional $(1 - \delta)$-quantile divided by $2n$ achieves asymptotic coverage $1 - \delta$. -/
theorem tendsto_plugin_monteCarlo_coverage
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : 2 ≤ m) {X : ℕ → Ω → Fin m} (hX_indep : iIndepFun X P)
    (hX_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P) (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a δ : ℝ} (ha : 0 < a) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin m)} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ b : ℕ, HasLaw (ξ b) (stdGaussian (EuclideanSpace ℝ (Fin m))) P)
    (hξ_meas : ∀ b : ℕ, Measurable (ξ b))
    (hXξ_indep : IndepFun (fun ω k ↦ X k ω) (fun ω b ↦ ξ b ω) P)
    {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde ≤
        monteCarloCalibrationQuantile C γ p_tilde (1 - δ)
          (fun b : Fin (B n) ↦ ξ b.1 ω) / (2 * (n : ℝ))})
      atTop (𝓝 (1 - δ)) :=
  tendsto_coverage_tcDivergence_of_threshold hm hX_indep hX_ident hX_meas hp_star h_law C hγ ha
    hδ0 hδ1 (tendsto_monteCarlo_quantile_inProbability hm hX_indep hX_ident hX_meas hp_star h_law
      C hγ ha hδ0 hδ1 hξ_indep hξ_law hξ_meas hXξ_indep hB)

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {P' : Measure Ω'} {f : Ω → Ω'} (hf : MeasurePreserving f P P')
    {Y : (i : ι) → Ω' → β i} (hY_meas : ∀ i, Measurable (Y i)) (hY : iIndepFun Y P') :
    iIndepFun (fun i ω ↦ Y i (f ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  have hS : MeasurableSet (⋂ i ∈ S, Y i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hY_meas i (hsets i hi)
  rw [show (⋂ i ∈ S, (fun ω ↦ Y i (f ω)) ⁻¹' sets i) = f ⁻¹' (⋂ i ∈ S, Y i ⁻¹' sets i) by
      ext ω; simp,
    hf.measure_preimage hS.nullMeasurableSet,
    iIndepFun_iff_measure_inter_preimage_eq_mul.1 hY S hsets]
  exact Finset.prod_congr rfl fun i hi ↦
    (hf.measure_preimage (hY_meas i (hsets i hi)).nullMeasurableSet).symm

/-- **Standing-hypothesis non-vacuity witness**: for $m = 3$, interior probability vector
$p^\star = (1/2, 1/3, 1/6)$, squared-difference cost $C_{ji} = (j - i)^2 \neq 0$, $\gamma = 1$,
$a = 1/2$, $\delta = 1/20$, $B_n = n + 1$, and the infinite product probability space
$\mathbb{P} = \mu_{p^\star}^{\otimes \mathbb{N}} \otimes \mathcal{N}(0, I_3)^{\otimes \mathbb{N}}$,
all standing hypotheses and asymptotic coverage guarantees hold simultaneously. -/
theorem nonVacuityWitness_calibration :
    let p_star : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j i ↦ ((j : ℝ) - (i : ℝ)) ^ 2
    let γ : ℝ := 1
    let a : ℝ := 1 / 2
    let δ : ℝ := 1 / 20
    let B : ℕ → ℕ := fun n ↦ n + 1
    let μ_p : Measure (Fin 3) := ∑ j : Fin 3, ENNReal.ofReal (p_star j) • Measure.dirac j
    let P : Measure ((ℕ → Fin 3) × (ℕ → EuclideanSpace ℝ (Fin 3))) :=
      (Measure.infinitePi fun _ : ℕ ↦ μ_p).prod
        (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin 3)))
    let X : ℕ → (ℕ → Fin 3) × (ℕ → EuclideanSpace ℝ (Fin 3)) → Fin 3 := fun k ω ↦ ω.1 k
    let ξ : ℕ → (ℕ → Fin 3) × (ℕ → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) :=
      fun b ω ↦ ω.2 b
    (2 ≤ 3 ∧ C ≠ 0 ∧ p_star ∈ interiorSimplex 3 ∧ 0 < γ ∧ 0 < a ∧ 0 < δ ∧ δ < 1 ∧
      Tendsto B atTop atTop ∧ IsProbabilityMeasure P ∧
      iIndepFun X P ∧ (∀ k : ℕ, IdentDistrib (X k) (X 0) P P) ∧
      (∀ k : ℕ, Measurable (X k)) ∧ (∀ j : Fin 3, P.real {ω | X 0 ω = j} = p_star j) ∧
      iIndepFun ξ P ∧ (∀ b : ℕ, HasLaw (ξ b) (stdGaussian (EuclideanSpace ℝ (Fin 3))) P) ∧
      (∀ b : ℕ, Measurable (ξ b)) ∧ IndepFun (fun ω k ↦ X k ω) (fun ω b ↦ ξ b ω) P) ∧
      (Tendsto (fun n : ℕ ↦ P.real {ω |
        let N : Fin 3 → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
        let p_tilde := addASmoothEstimator 3 n a N
        tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde ≤
          asymptoticCalibrationQuantile C γ p_star (1 - δ) / (2 * (n : ℝ))})
        atTop (𝓝 (1 - δ)) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω |
        let N : Fin 3 → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
        let p_tilde := addASmoothEstimator 3 n a N
        tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde ≤
          asymptoticCalibrationQuantile C γ p_tilde (1 - δ) / (2 * (n : ℝ))})
        atTop (𝓝 (1 - δ)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P.real {ω |
        let N : Fin 3 → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
        let p_tilde := addASmoothEstimator 3 n a N
        ε ≤ dist (monteCarloCalibrationQuantile C γ p_tilde (1 - δ)
            (fun b : Fin (B n) ↦ ξ b.1 ω))
          (asymptoticCalibrationQuantile C γ p_star (1 - δ))}) atTop (𝓝 0)) ∧
      Tendsto (fun n : ℕ ↦ P.real {ω |
        let N : Fin 3 → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
        let p_tilde := addASmoothEstimator 3 n a N
        tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde ≤
          monteCarloCalibrationQuantile C γ p_tilde (1 - δ)
            (fun b : Fin (B n) ↦ ξ b.1 ω) / (2 * (n : ℝ))})
        atTop (𝓝 (1 - δ))) := by
  intro p_star C γ a δ B μ_p P X ξ
  have hp_star : p_star ∈ interiorSimplex 3 := mem_interiorSimplex_iff.2
    ⟨fun j ↦ by fin_cases j <;> norm_num [p_star], by simp [Fin.sum_univ_three, p_star]; norm_num⟩
  have hC_ne : C ≠ 0 := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) h; norm_num [C] at h01
  have hμ_sing (k : Fin 3) : μ_p {k} = ENNReal.ofReal (p_star k) := by
    simp only [μ_p, Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton k), Set.indicator_apply,
      Set.mem_singleton_iff]
    fin_cases k <;> simp
  have hμ_prob : IsProbabilityMeasure μ_p := ⟨by
    simp only [μ_p, Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      p_star]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hX_meas (k : ℕ) : Measurable (X k) := (measurable_pi_apply k).comp measurable_fst
  have hξ_meas (b : ℕ) : Measurable (ξ b) := (measurable_pi_apply b).comp measurable_snd
  have hX_map (k : ℕ) : P.map (X k) = μ_p := by
    rw [show X k = (fun x : ℕ → Fin 3 ↦ x k) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply k) measurable_fst, measurePreserving_fst.map_eq,
      Measure.infinitePi_map_eval]
  have hX_ident (k : ℕ) : IdentDistrib (X k) (X 0) P P :=
    ⟨(hX_meas k).aemeasurable, (hX_meas 0).aemeasurable, by rw [hX_map k, hX_map 0]⟩
  have hX_law (j : Fin 3) : P.real {ω | X 0 ω = j} = p_star j := by
    rw [show {ω | X 0 ω = j} = X 0 ⁻¹' {j} from rfl,
      ← map_measureReal_apply (hX_meas 0) (measurableSet_singleton j), hX_map 0, Measure.real,
      hμ_sing j, ENNReal.toReal_ofReal ((mem_interiorSimplex_iff.1 hp_star).1 j).le]
  have hX_indep : iIndepFun X P := iIndepFun_comp_measurePreserving measurePreserving_fst
    measurable_pi_apply (iIndepFun_eval_infinitePi fun _ ↦ μ_p)
  have hξ_indep : iIndepFun ξ P := iIndepFun_comp_measurePreserving measurePreserving_snd
    measurable_pi_apply (iIndepFun_eval_infinitePi fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin 3)))
  have hξ_law (b : ℕ) : HasLaw (ξ b) (stdGaussian (EuclideanSpace ℝ (Fin 3))) P :=
    ⟨(hξ_meas b).aemeasurable, by
      rw [show ξ b = (fun y : ℕ → EuclideanSpace ℝ (Fin 3) ↦ y b) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply b) measurable_snd, measurePreserving_snd.map_eq,
        Measure.infinitePi_map_eval]⟩
  have hXξ_indep : IndepFun (fun ω k ↦ X k ω) (fun ω b ↦ ξ b ω) P := by
    change IndepFun Prod.fst Prod.snd P
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
    exact Measure.map_id
  have ⟨hγ, ha, hδ0, hδ1⟩ : 0 < γ ∧ 0 < a ∧ 0 < δ ∧ δ < 1 :=
    ⟨one_pos, by norm_num, by norm_num, by norm_num⟩
  have hB : Tendsto B atTop atTop := Filter.tendsto_add_atTop_nat 1
  exact ⟨⟨by omega, hC_ne, hp_star, hγ, ha, hδ0, hδ1, hB, inferInstance, hX_indep, hX_ident,
      hX_meas, hX_law, hξ_indep, hξ_law, hξ_meas, hXξ_indep⟩,
    tendsto_asymptotic_coverage_generalizedChiSquare (by omega) hX_indep hX_ident hX_meas hp_star
      hX_law C hγ ha hδ0 hδ1,
    tendsto_plugin_coverage (by omega) hX_indep hX_ident hX_meas hp_star hX_law C hγ ha hδ0 hδ1,
    tendsto_monteCarlo_quantile_inProbability (by omega) hX_indep hX_ident hX_meas hp_star hX_law
      C hγ ha hδ0 hδ1 hξ_indep hξ_law hξ_meas hXξ_indep hB,
    tendsto_plugin_monteCarlo_coverage (by omega) hX_indep hX_ident hX_meas hp_star hX_law C hγ ha
      hδ0 hδ1 hξ_indep hξ_law hξ_meas hXξ_indep hB⟩

end Papers.arxiv_2610_30144

end
