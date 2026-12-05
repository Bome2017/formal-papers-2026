module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Distributed Optimization with Streaming Data: A Temporal Weighting
   Perspective", arXiv:2608.09565 (v1), https://arxiv.org/abs/2608.09565. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09565.Bias
public import Papers.arxiv_2608_09565.Drift
public import Papers.arxiv_2608_09565.QuadraticStreaming

import Mathlib.Topology.Order.LiminfLimsup

/-!
# Tracking Error Guarantees and Iteration Complexity

Complete formalization of Theorems 1–3, Corollary 1, Remark 1, and joint intended-domain
non-vacuity witnesses for `arXiv:2608.09565v1` under standard Lean axioms.

## Source correspondence

- `trackingError_uniform_le_sum`, `trackingError_uniform_le`, `asymptoticTrackingError_uniform_le`,
  `thm_TE_uniform`, `asymptoticTrackingError_uniform_le_of_mul_le`,
  `asymptoticTrackingError_uniform_le_of_le_div`: Theorem 1 and uniform step-size guarantee
  (`\label{eq:TE_uniform}`, `\label{thm:TE_uniform}`, `\label{eq:TE_uniform_final}`,
  `\label{eq:ATE_uniform_final}`, `\label{eq:eta_uniform_eps}`).
- `trackingError_discounted_le_sum`, `trackingError_discounted_le`,
  `asymptoticTrackingError_discounted_le`, `thm_TE_discounted`,
  `asymptoticTrackingError_discounted_le_of_budget`: Theorem 2 and exponentially discounted
  iteration-budget guarantee (`\label{eq:TE_discounted_pre}`, `\label{thm:TE_discounted}`,
  `\label{eq:TE_discounted_final}`, `\label{eq:ATE_discounted_final}`, `\label{eq:E_disc_eps}`).
- `trackingError_windowedDiscounted_le`, `asymptoticTrackingError_windowedDiscounted_le`,
  `thm_TE_window_discounted`, `asymptoticTrackingError_windowedDiscounted_le_of_budget`: Theorem 3
  and windowed-discounted iteration-budget guarantee (`\label{thm:TE_window_discounted}`,
  `\label{eq:TE_window_discounted_final}`, `\label{eq:ATE_window_discounted_final}`,
  `\label{eq:E_wd_eps}`).
- `trackingError_windowedUniform_le`, `asymptoticTrackingError_windowedUniform_le`,
  `cor_TE_window_uniform`, `asymptoticTrackingError_windowedUniform_le_of_budget`: Corollary 1 and
  limiting-regime identities (`\label{cor:TE_window_uniform}`,
  `\label{eq:TE_window_uniform_final}`, `\label{eq:ATE_window_uniform_final}`,
  `\label{eq:E_wu_eps}`).
- `isTheta_iteration_budget_fixed`, `isTheta_iteration_budget_linear`,
  `hetQuadLoss`, `joint_intendedDomain_witness_dgd`, `joint_intendedDomain_witness_diffusion`:
  Remark 1 asymptotic complexity scaling and joint non-vacuity on heterogeneous streaming
  quadratics over `pathGraph3` (`\label{subsec:te_guarantees}`).
-/

public section

namespace Papers.arxiv_2608_09565

open Filter Asymptotics
open scoped Topology Matrix

variable {N d : ℕ}

section CommonLimsup

private lemma isCoboundedUnder_le_of_nonneg {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t) :
    IsCoboundedUnder (· ≤ ·) atTop u :=
  Filter.isCoboundedUnder_le_of_le atTop hu

private lemma isBoundedUnder_le_of_eventually_le_tendsto {u g : ℕ → ℝ} {b : ℝ}
    (hle : ∀ᶠ t in atTop, u t ≤ g t) (htend : Tendsto g atTop (𝓝 b)) :
    IsBoundedUnder (· ≤ ·) atTop u := by
  obtain ⟨T, hT⟩ := (htend.eventually (gt_mem_nhds (lt_add_one b))).exists_forall_of_atTop
  obtain ⟨S, hS⟩ := hle.exists_forall_of_atTop
  refine ⟨b + 1, eventually_atTop.mpr ⟨max T S, fun t ht ↦ ?_⟩⟩
  exact (hS t ((le_max_right T S).trans ht)).trans (hT t ((le_max_left T S).trans ht)).le

private lemma limsup_le_of_eventually_le_tendsto {u g : ℕ → ℝ} {b : ℝ}
    (hu : ∀ t, 0 ≤ u t) (hle : ∀ᶠ t in atTop, u t ≤ g t) (htend : Tendsto g atTop (𝓝 b)) :
    Filter.limsup u atTop ≤ b := by
  have hc : IsCoboundedUnder (· ≤ ·) atTop u := isCoboundedUnder_le_of_nonneg hu
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : ∀ᶠ t in atTop, g t < b + ε / 2 :=
    htend.eventually (gt_mem_nhds (lt_add_of_pos_right b (half_pos hε)))
  have hbound : ∀ᶠ t in atTop, u t ≤ b + ε / 2 :=
    hle.mp (hlt.mono fun _ h1 h2 ↦ h2.trans h1.le)
  exact (Filter.limsup_le_of_le hc hbound).trans_lt (by linarith)

private lemma isTheta_budget_fixed_aux {D r : ℝ} (hD : 0 < D) (hr0 : 0 < r) (hr1 : r < 1) :
    (fun ε : ℝ ↦ Real.log (ε / (ε + 2 * D)) / Real.log r) =Θ[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.log (1 / ε)) :=
  isTheta_iteration_budget_fixed_stepsize (by linarith) hr0 hr1

private lemma isTheta_budget_linear_aux {D c μ : ℝ} (hD : 0 < D) (hc : 0 < c) (hμ : 0 < μ) :
    (fun ε : ℝ ↦ Real.log (ε / (ε + 2 * D)) / Real.log (1 - c * ε * μ)) =Θ[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.log (1 / ε) / ε) :=
  isTheta_iteration_budget_linear_stepsize (by linarith) hc hμ

end CommonLimsup

/-! ### Uniform temporal weights (Theorem 1) -/

section UniformGuarantees

variable {M Z : Matrix (Fin N) (Fin N) ℝ} {ℓ : Fin N → ℕ → LocalVec d → ℝ} {C μ L η : ℝ}

/-- Intermediate tracking-error bound (`eq:TE_uniform`) under uniform temporal weights for all
$t \ge 1$. -/
theorem trackingError_uniform_le_sum [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    (E : ℕ) (w₀ : StackedVec N d) {t : ℕ} (ht : 1 ≤ t) :
    trackingError M Z ℓ uniformWeights η E w₀ t ≤
      (contractionFactor η μ E) ^ t * ‖w₀ - fixedPoint M Z ℓ uniformWeights η 1‖ +
        (2 * gradBoundConst M Z C μ L / μ) * uniformDriftSum (contractionFactor η μ E) t +
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  let α := contractionFactor η μ E
  have hα0 : 0 ≤ α := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  have hfpte := fixedPointTrackingError_le_unrolled hM hℓ isSimplexWeight_uniformWeights hη E w₀ ht
  have hsum : ∑ i ∈ Finset.Ico 1 t, α ^ (t - i) *
      ‖fixedPoint M Z ℓ uniformWeights η (i + 1) - fixedPoint M Z ℓ uniformWeights η i‖ ≤
      (2 * gradBoundConst M Z C μ L / μ) * uniformDriftSum α t := by
    rw [uniformDriftSum_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hdrift := norm_fixedPoint_succ_sub_uniform hM hℓ hC hη hi1
    refine (mul_le_mul_of_nonneg_left hdrift (pow_nonneg hα0 _)).trans_eq ?_
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hbias := norm_fixedPoint_sub_stackedGlobalMinimizer_le hM hℓ hC
    isSimplexWeight_uniformWeights hη ht hstep
  exact (trackingError_le_add_bias M Z ℓ uniformWeights η E w₀ t).trans
    (add_le_add (hfpte.trans (add_le_add le_rfl hsum)) hbias)

private lemma uniformDriftSum_le_of_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {t : ℕ} (ht : uniformThreshold α ≤ t) :
    uniformDriftSum α t ≤ uniformSumConst α / (t : ℝ) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hzero : uniformDriftSum 0 t = 0 := by
      rw [uniformDriftSum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hit : i < t := (Finset.mem_Ico.mp hi).2
      rw [zero_pow (by omega : t - i ≠ 0), zero_div]
    have hA_nn : 0 ≤ uniformSumConst 0 := by
      rw [uniformSumConst_def]; exact le_max_of_le_right (by norm_num)
    rw [hzero]
    exact div_nonneg hA_nn (Nat.cast_nonneg t)
  · exact uniformDriftSum_le hα_pos hα1 ht

/-- **Theorem 1 (`thm:TE_uniform`, finite-time bound `eq:TE_uniform_final`):** under uniform
weights, for $E \ge 1$ and all $t \ge \max(1, t_0)$,
$\mathrm{TE}(t) \le \alpha^t \|\bm{\mathsf{w}}_0 - \widetilde{\bm{\mathsf{w}}}_1\| +
\frac{2 G_Z}{\mu} \frac{A}{t} + \eta \kappa \Lambda_Z G_Z$. -/
theorem trackingError_uniform_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) {t : ℕ}
    (ht1 : 1 ≤ t) (ht : uniformThreshold (contractionFactor η μ E) ≤ t) :
    trackingError M Z ℓ uniformWeights η E w₀ t ≤
      (contractionFactor η μ E) ^ t * ‖w₀ - fixedPoint M Z ℓ uniformWeights η 1‖ +
        (2 * gradBoundConst M Z C μ L / μ) *
          (uniformSumConst (contractionFactor η μ E) / (t : ℝ)) +
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  have hα0 := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  have hα1 := contractionFactor_lt_one hM hℓ.mu_pos hℓ.mu_le_L hη hE
  have hGZ : 0 ≤ gradBoundConst M Z C μ L :=
    gradBoundConst_nonneg M Z (hasBoundedSampleMinimizers_iff.mp hC).1.le hℓ.mu_pos hℓ.mu_le_L
  have hcoeff : 0 ≤ 2 * gradBoundConst M Z C μ L / μ := div_nonneg (by positivity) hℓ.mu_pos.le
  exact (trackingError_uniform_le_sum hM hℓ hC hη hstep E w₀ ht1).trans
    (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (uniformDriftSum_le_of_nonneg hα0 hα1 ht) hcoeff)) le_rfl)

private lemma tendsto_uniform_upper_bound [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) (B : ℝ) :
    Tendsto (fun t : ℕ ↦ (contractionFactor η μ E) ^ t *
        ‖w₀ - fixedPoint M Z ℓ uniformWeights η 1‖ +
        (2 * gradBoundConst M Z C μ L / μ) * uniformDriftSum (contractionFactor η μ E) t + B)
      atTop (𝓝 B) := by
  have hα0 := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  have hα1 := contractionFactor_lt_one hM hℓ.mu_pos hℓ.mu_le_L hη hE
  have hpow : Tendsto (fun t : ℕ ↦ (contractionFactor η μ E) ^ t *
      ‖w₀ - fixedPoint M Z ℓ uniformWeights η 1‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const _
  have hsum : Tendsto (fun t : ℕ ↦ (2 * gradBoundConst M Z C μ L / μ) *
      uniformDriftSum (contractionFactor η μ E) t) atTop (𝓝 0) := by
    simpa using (tendsto_uniformDriftSum hα0 hα1).const_mul _
  simpa using (hpow.add hsum).add_const B

/-- Upper boundedness of `trackingError` under uniform weights, ensuring `Filter.limsup` is
non-vacuous. -/
theorem isBoundedUnder_trackingError_uniform [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    IsBoundedUnder (· ≤ ·) atTop (trackingError M Z ℓ uniformWeights η E w₀) :=
  isBoundedUnder_le_of_eventually_le_tendsto
    (eventually_atTop.mpr ⟨1, fun _ ht ↦ trackingError_uniform_le_sum hM hℓ hC hη hstep E w₀ ht⟩)
    (tendsto_uniform_upper_bound hM hℓ hη hE w₀ _)

/-- Lower coboundedness of `trackingError` under uniform weights, ensuring `Filter.limsup` is
non-vacuous. -/
theorem isCoboundedUnder_trackingError_uniform (M Z : Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin N → ℕ → LocalVec d → ℝ) (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) :
    IsCoboundedUnder (· ≤ ·) atTop (trackingError M Z ℓ uniformWeights η E w₀) :=
  isCoboundedUnder_le_of_nonneg fun t ↦ by rw [trackingError_apply]; exact norm_nonneg _

/-- **Theorem 1 (`thm:TE_uniform`, asymptotic bound `eq:ATE_uniform_final`):** under uniform
weights, for every $E \ge 1$, $\mathrm{ATE} \le \eta \kappa \Lambda_Z G_Z$. -/
theorem asymptoticTrackingError_uniform_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    asymptoticTrackingError M Z ℓ uniformWeights η E w₀ ≤
      η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  rw [asymptoticTrackingError_def]
  exact limsup_le_of_eventually_le_tendsto
    (fun t ↦ by rw [trackingError_apply]; exact norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun _ ht ↦ trackingError_uniform_le_sum hM hℓ hC hη hstep E w₀ ht⟩)
    (tendsto_uniform_upper_bound hM hℓ hη hE w₀ _)

/-- **Theorem 1 (`thm:TE_uniform`):** combined finite-time $O(1/t)$ bound and asymptotic bias-floor
bound under uniform temporal weights for $\alpha = (1 - \eta \mu)^E \in (0, 1)$. -/
theorem thm_TE_uniform [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    (hα_pos : 0 < 1 - η * μ) {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    (∀ t, uniformThreshold (contractionFactor η μ E) ≤ t →
      trackingError M Z ℓ uniformWeights η E w₀ t ≤
        (contractionFactor η μ E) ^ t * ‖w₀ - fixedPoint M Z ℓ uniformWeights η 1‖ +
          (2 * gradBoundConst M Z C μ L / μ) *
            (uniformSumConst (contractionFactor η μ E) / (t : ℝ)) +
          η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L) ∧
      asymptoticTrackingError M Z ℓ uniformWeights η E w₀ ≤
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  have h1 : 1 ≤ uniformThreshold (contractionFactor η μ E) :=
    one_le_uniformThreshold (contractionFactor_pos_of_pos hα_pos E)
      (contractionFactor_lt_one hM hℓ.mu_pos hℓ.mu_le_L hη hE)
  exact ⟨fun _ ht ↦ trackingError_uniform_le hM hℓ hC hη hstep hE w₀ (h1.trans ht) ht,
    asymptoticTrackingError_uniform_le hM hℓ hC hη hstep hE w₀⟩

/-- Target-accuracy step-size guarantee (`eq:eta_uniform_eps`) under uniform weights. -/
theorem asymptoticTrackingError_uniform_le_of_mul_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) {ε : ℝ}
    (hbias : η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L ≤ ε) :
    asymptoticTrackingError M Z ℓ uniformWeights η E w₀ ≤ ε :=
  (asymptoticTrackingError_uniform_le hM hℓ hC hη hstep hE w₀).trans hbias

/-- Target-accuracy step-size guarantee (`eq:eta_uniform_eps`) in explicit division form when
$\Lambda_Z > 0$. -/
theorem asymptoticTrackingError_uniform_le_of_le_div [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) {ε : ℝ}
    (hΛ : 0 < topologyFactor M Z)
    (hη_le : η ≤ ε / (condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L)) :
    asymptoticTrackingError M Z ℓ uniformWeights η E w₀ ≤ ε := by
  have hκ : 0 < condNumber μ L := condNumber_pos hℓ.mu_pos hℓ.mu_le_L
  have hG : 0 < gradBoundConst M Z C μ L :=
    gradBoundConst_pos M Z (hasBoundedSampleMinimizers_iff.mp hC).1 hℓ.mu_pos hℓ.mu_le_L
  have hmul : η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L ≤ ε := by
    have h1 := (le_div_iff₀ (mul_pos (mul_pos hκ hΛ) hG)).mp hη_le
    linarith
  exact asymptoticTrackingError_uniform_le_of_mul_le hM hℓ hC hη hstep hE w₀ hmul

end UniformGuarantees

/-! ### Exponentially discounted weights (Theorem 2) -/

section DiscountedGuarantees

variable {M Z : Matrix (Fin N) (Fin N) ℝ} {ℓ : Fin N → ℕ → LocalVec d → ℝ} {C μ L η : ℝ}

/-- Intermediate tracking-error bound (`eq:TE_discounted_pre`) under exponentially discounted
weights for all $t \ge 1$. -/
theorem trackingError_discounted_le_sum [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    (E : ℕ) (w₀ : StackedVec N d) {t : ℕ} (ht : 1 ≤ t) :
    trackingError M Z ℓ (discountedWeights γ) η E w₀ t ≤
      (contractionFactor η μ E) ^ t * ‖w₀ - fixedPoint M Z ℓ (discountedWeights γ) η 1‖ +
        (2 * gradBoundConst M Z C μ L / μ) *
          discountedDriftSum (contractionFactor η μ E) γ t +
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  let α := contractionFactor η μ E
  have hα0 : 0 ≤ α := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  have ha := isSimplexWeight_discountedWeights hγ0
  have hfpte := fixedPointTrackingError_le_unrolled hM hℓ ha hη E w₀ ht
  have hsum : ∑ i ∈ Finset.Ico 1 t, α ^ (t - i) *
      ‖fixedPoint M Z ℓ (discountedWeights γ) η (i + 1) -
        fixedPoint M Z ℓ (discountedWeights γ) η i‖ ≤
      (2 * gradBoundConst M Z C μ L / μ) * discountedDriftSum α γ t := by
    rw [discountedDriftSum_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hdrift := norm_fixedPoint_succ_sub_discounted hM hℓ hC hγ0 hγ1 hη hi1
    refine (mul_le_mul_of_nonneg_left hdrift (pow_nonneg hα0 _)).trans_eq ?_
    ring
  have hbias := norm_fixedPoint_sub_stackedGlobalMinimizer_le hM hℓ hC ha hη ht hstep
  exact (trackingError_le_add_bias M Z ℓ (discountedWeights γ) η E w₀ t).trans
    (add_le_add (hfpte.trans (add_le_add le_rfl hsum)) hbias)

private lemma discountedDriftSum_le_of_nonneg {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {t : ℕ}
    (ht : discountedThreshold α γ ≤ t) :
    discountedDriftSum α γ t ≤ discountedSumConst α γ * (1 - γ) / (1 - γ ^ t) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hzero : discountedDriftSum 0 γ t = 0 := by
      rw [discountedDriftSum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hit : i < t := (Finset.mem_Ico.mp hi).2
      rw [zero_pow (by omega : t - i ≠ 0), mul_zero, zero_div]
    have hA_nn : 0 ≤ discountedSumConst 0 γ := by
      rw [discountedSumConst_def]; exact le_max_of_le_right (by norm_num)
    have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1.le
    have h1γt : 0 ≤ 1 - γ ^ t := sub_nonneg.mpr (pow_le_one₀ hγ0.le hγ1.le)
    rw [hzero]
    exact div_nonneg (mul_nonneg hA_nn h1γ) h1γt
  · exact discountedDriftSum_le hα_pos hα1 hγ0 hγ1 ht

/-- **Theorem 2 (`thm:TE_discounted`, finite-time bound `eq:TE_discounted_final`):** under
exponentially discounted weights with $\gamma \in (0, 1)$, for $E \ge 1$ and all
$t \ge \max(1, t_0)$,
$\mathrm{TE}(t) \le \alpha^t \|\bm{\mathsf{w}}_0 - \widetilde{\bm{\mathsf{w}}}_1\| +
\frac{2 G_Z}{\mu} A_\gamma \frac{1 - \gamma}{1 - \gamma^t} + \eta \kappa \Lambda_Z G_Z$. -/
theorem trackingError_discounted_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) {t : ℕ}
    (ht1 : 1 ≤ t) (ht : discountedThreshold (contractionFactor η μ E) γ ≤ t) :
    trackingError M Z ℓ (discountedWeights γ) η E w₀ t ≤
      (contractionFactor η μ E) ^ t * ‖w₀ - fixedPoint M Z ℓ (discountedWeights γ) η 1‖ +
        (2 * gradBoundConst M Z C μ L / μ) *
          discountedSumConst (contractionFactor η μ E) γ * ((1 - γ) / (1 - γ ^ t)) +
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  have hα0 := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  have hα1 := contractionFactor_lt_one hM hℓ.mu_pos hℓ.mu_le_L hη hE
  have hGZ : 0 ≤ gradBoundConst M Z C μ L :=
    gradBoundConst_nonneg M Z (hasBoundedSampleMinimizers_iff.mp hC).1.le hℓ.mu_pos hℓ.mu_le_L
  have hcoeff : 0 ≤ 2 * gradBoundConst M Z C μ L / μ := div_nonneg (by positivity) hℓ.mu_pos.le
  have hsum := mul_le_mul_of_nonneg_left
    (discountedDriftSum_le_of_nonneg hα0 hα1 hγ0 hγ1 ht) hcoeff
  refine (trackingError_discounted_le_sum hM hℓ hC hγ0.le hγ1 hη hstep E w₀ ht1).trans
    (add_le_add (add_le_add le_rfl (hsum.trans_eq ?_)) le_rfl)
  ring

private lemma tendsto_discounted_upper_bound [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η) {E : ℕ} (hE : 1 ≤ E)
    (w₀ : StackedVec N d) (B : ℝ) :
    Tendsto (fun t : ℕ ↦ (contractionFactor η μ E) ^ t *
        ‖w₀ - fixedPoint M Z ℓ (discountedWeights γ) η 1‖ +
        (2 * gradBoundConst M Z C μ L / μ) *
          discountedDriftSum (contractionFactor η μ E) γ t + B)
      atTop (𝓝 ((2 * gradBoundConst M Z C μ L / μ) *
        ((1 - γ) * contractionFactor η μ E / (1 - contractionFactor η μ E)) + B)) := by
  have hα0 := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  have hα1 := contractionFactor_lt_one hM hℓ.mu_pos hℓ.mu_le_L hη hE
  have hpow : Tendsto (fun t : ℕ ↦ (contractionFactor η μ E) ^ t *
      ‖w₀ - fixedPoint M Z ℓ (discountedWeights γ) η 1‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const _
  have hsum : Tendsto (fun t : ℕ ↦ (2 * gradBoundConst M Z C μ L / μ) *
      discountedDriftSum (contractionFactor η μ E) γ t) atTop
      (𝓝 ((2 * gradBoundConst M Z C μ L / μ) *
        ((1 - γ) * contractionFactor η μ E / (1 - contractionFactor η μ E)))) :=
    (tendsto_discountedDriftSum hα0 hα1 hγ0 hγ1).const_mul _
  simpa using (hpow.add hsum).add_const B

/-- Upper boundedness of `trackingError` under exponentially discounted weights. -/
theorem isBoundedUnder_trackingError_discounted [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    IsBoundedUnder (· ≤ ·) atTop (trackingError M Z ℓ (discountedWeights γ) η E w₀) :=
  isBoundedUnder_le_of_eventually_le_tendsto
    (eventually_atTop.mpr ⟨1, fun _ ht ↦
      trackingError_discounted_le_sum hM hℓ hC hγ0 hγ1 hη hstep E w₀ ht⟩)
    (tendsto_discounted_upper_bound hM hℓ hγ0 hγ1 hη hE w₀ _)

/-- Lower coboundedness of `trackingError` under exponentially discounted weights. -/
theorem isCoboundedUnder_trackingError_discounted (M Z : Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin N → ℕ → LocalVec d → ℝ) (γ η : ℝ) (E : ℕ) (w₀ : StackedVec N d) :
    IsCoboundedUnder (· ≤ ·) atTop (trackingError M Z ℓ (discountedWeights γ) η E w₀) :=
  isCoboundedUnder_le_of_nonneg fun t ↦ by rw [trackingError_apply]; exact norm_nonneg _

/-- **Theorem 2 (`thm:TE_discounted`, asymptotic bound `eq:ATE_discounted_final`):** under
exponentially discounted weights, for every $E \ge 1$,
$\mathrm{ATE} \le \frac{2 G_Z}{\mu} \frac{(1 - \gamma)\alpha}{1 - \alpha} +
\eta \kappa \Lambda_Z G_Z$. -/
theorem asymptoticTrackingError_discounted_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    asymptoticTrackingError M Z ℓ (discountedWeights γ) η E w₀ ≤
      (2 * gradBoundConst M Z C μ L / μ) *
        ((1 - γ) * contractionFactor η μ E / (1 - contractionFactor η μ E)) +
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  rw [asymptoticTrackingError_def]
  exact limsup_le_of_eventually_le_tendsto
    (fun t ↦ by rw [trackingError_apply]; exact norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun _ ht ↦
      trackingError_discounted_le_sum hM hℓ hC hγ0 hγ1 hη hstep E w₀ ht⟩)
    (tendsto_discounted_upper_bound hM hℓ hγ0 hγ1 hη hE w₀ _)

/-- **Theorem 2 (`thm:TE_discounted`):** combined finite-time and asymptotic tracking-error bounds
under exponentially discounted weights for $\gamma \in (0, 1)$ and $\alpha \in (0, 1)$. -/
theorem thm_TE_discounted [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    (hα_pos : 0 < 1 - η * μ) {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    (∀ t, discountedThreshold (contractionFactor η μ E) γ ≤ t →
      trackingError M Z ℓ (discountedWeights γ) η E w₀ t ≤
        (contractionFactor η μ E) ^ t * ‖w₀ - fixedPoint M Z ℓ (discountedWeights γ) η 1‖ +
          (2 * gradBoundConst M Z C μ L / μ) *
            discountedSumConst (contractionFactor η μ E) γ * ((1 - γ) / (1 - γ ^ t)) +
          η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L) ∧
      asymptoticTrackingError M Z ℓ (discountedWeights γ) η E w₀ ≤
        (2 * gradBoundConst M Z C μ L / μ) *
          ((1 - γ) * contractionFactor η μ E / (1 - contractionFactor η μ E)) +
          η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  have h1 : 1 ≤ discountedThreshold (contractionFactor η μ E) γ :=
    one_le_discountedThreshold (contractionFactor_pos_of_pos hα_pos E)
      (contractionFactor_lt_one hM hℓ.mu_pos hℓ.mu_le_L hη hE) hγ0 hγ1
  exact ⟨fun _ ht ↦ trackingError_discounted_le hM hℓ hC hγ0 hγ1 hη hstep hE w₀ (h1.trans ht) ht,
    asymptoticTrackingError_discounted_le hM hℓ hC hγ0.le hγ1 hη hstep hE w₀⟩

/-- Iteration-budget sufficiency (`eq:E_disc_eps`) ensuring $\mathrm{ATE} \le \epsilon$ under
exponentially discounted weights. -/
theorem asymptoticTrackingError_discounted_le_of_budget [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    (hα_pos : 0 < 1 - η * μ) {E : ℕ} (w₀ : StackedVec N d) {ε : ℝ} (hε : 0 < ε)
    (hbias : η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L ≤ ε / 2)
    (hE : Nat.ceil (Real.log (ε / (ε + 4 * gradBoundConst M Z C μ L / μ * (1 - γ))) /
      Real.log (1 - η * μ)) ≤ E) :
    asymptoticTrackingError M Z ℓ (discountedWeights γ) η E w₀ ≤ ε := by
  let D : ℝ := (2 * gradBoundConst M Z C μ L / μ) * (1 - γ)
  have hGZ_pos : 0 < gradBoundConst M Z C μ L :=
    gradBoundConst_pos M Z (hasBoundedSampleMinimizers_iff.mp hC).1 hℓ.mu_pos hℓ.mu_le_L
  have hD_pos : 0 < D := mul_pos (div_pos (by positivity) hℓ.mu_pos) (sub_pos.mpr hγ1)
  have hr1 : 1 - η * μ < 1 := one_sub_eta_mul_mu_lt_one hℓ.mu_pos hη
  have h2D : 2 * D = 4 * gradBoundConst M Z C μ L / μ * (1 - γ) := by dsimp only [D]; ring
  rw [← h2D] at hE
  have hE1 : 1 ≤ E := one_le_of_iteration_budget hε hD_pos hα_pos hr1 hE
  have hfloor := iteration_budget_sufficient hε hD_pos.le hα_pos hr1 hE
  have hate := asymptoticTrackingError_discounted_le hM hℓ hC hγ0 hγ1 hη hstep hE1 w₀
  have hrew : (2 * gradBoundConst M Z C μ L / μ) *
      ((1 - γ) * contractionFactor η μ E / (1 - contractionFactor η μ E)) =
      D * ((1 - η * μ) ^ E / (1 - (1 - η * μ) ^ E)) := by
    rw [contractionFactor_def]; dsimp only [D]; ring
  rw [hrew] at hate
  linarith

end DiscountedGuarantees

/-! ### Windowed temporal weights (Theorem 3 and Corollary 1) -/

section WindowedGuarantees

variable {M Z : Matrix (Fin N) (Fin N) ℝ} {ℓ : Fin N → ℕ → LocalVec d → ℝ} {C μ L η : ℝ}

/-- Fixed-point tracking error bound under windowed-discounted weights for all $t \ge m$. -/
theorem fixedPointTrackingError_windowedDiscounted_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) {t : ℕ} (hmt : m ≤ t) :
    fixedPointTrackingError M Z ℓ (windowedDiscountedWeights γ m) η E w₀ t ≤
      (contractionFactor η μ E) ^ t * ‖w₀ - fixedPoint M Z ℓ (windowedDiscountedWeights γ m) η 1‖ +
        (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) *
          (contractionFactor η μ E * (1 - (contractionFactor η μ E) ^ (t - 1)) /
            (1 - contractionFactor η μ E)) := by
  let a := windowedDiscountedWeights γ m
  let α := contractionFactor η μ E
  let GZ := gradBoundConst M Z C μ L
  have ha := isSimplexWeight_windowedDiscountedWeights hγ0 hm (γ := γ) (m := m)
  have hα0 : 0 ≤ α := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  have hα1 : α < 1 := contractionFactor_lt_one hM hℓ.mu_pos hℓ.mu_le_L hη hE
  have hGZ0 : 0 ≤ GZ :=
    gradBoundConst_nonneg M Z (hasBoundedSampleMinimizers_iff.mp hC).1.le hℓ.mu_pos hℓ.mu_le_L
  have hμ0 : 0 ≤ μ := hℓ.mu_pos.le
  obtain ⟨k, hk_mem, hk_cut⟩ := exists_windowedDiscounted_cutoff hm hα0 hα1 hγ0 hγ1
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk_mem
  have hkt : k ≤ t := hkm.trans hmt
  have hunroll := fixedPointTrackingError_le_unrolled_from hM hℓ ha hη E w₀ hkt
  have hsplit : ∑ i ∈ Finset.Ico k t, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
      fixedPoint M Z ℓ a η i‖ =
      ∑ i ∈ Finset.Ico k m, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
        fixedPoint M Z ℓ a η i‖ +
      ∑ i ∈ Finset.Ico m t, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
        fixedPoint M Z ℓ a η i‖ :=
    (Finset.sum_Ico_consecutive _ hkm hmt).symm
  have hhead : α ^ (t - k) * fixedPointTrackingError M Z ℓ a η E w₀ k ≤
      α ^ t * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
        (GZ / μ) * α ^ (t - m) * (if k = 1 then (0 : ℝ) else α ^ (m - k)) := by
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp only [↓reduceIte, mul_zero, add_zero]
      have h1 := mul_le_mul_of_nonneg_left
        (fixedPointTrackingError_one_le hM hℓ ha hη E w₀) (pow_nonneg hα0 (t - 1))
      refine h1.trans_eq ?_
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (hk1.trans hkt)]
    · have hk_ne : k ≠ 1 := Nat.ne_of_gt hk2
      simp only [hk_ne, ↓reduceIte]
      have hb := mul_le_mul_of_nonneg_left
        (fixedPointTrackingError_le_ball hM hℓ hC ha hη E w₀ hk1) (pow_nonneg hα0 (t - k))
      refine hb.trans_eq ?_
      have hpow1 : α ^ (t - k) * α ^ k = α ^ t := by rw [← pow_add, Nat.sub_add_cancel hkt]
      have hpow2 : α ^ (t - k) = α ^ (t - m) * α ^ (m - k) := by
        rw [← pow_add, show (t - m) + (m - k) = t - k by omega]
      rw [mul_add, ← mul_assoc, hpow1, hpow2]; ring
  have hmid : ∑ i ∈ Finset.Ico k m, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
      fixedPoint M Z ℓ a η i‖ ≤
      (GZ / μ) * α ^ (t - m) * ∑ i ∈ Finset.Ico k m, α ^ (m - i) *
        ((1 - γ) / (1 - γ ^ (i + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rcases Finset.mem_Ico.mp hi with ⟨hki, him⟩
    have hdrift := norm_fixedPoint_succ_sub_windowedDiscounted_sharp_of_lt hM hℓ hC hγ0 hγ1 hm hη
      (hk1.trans hki) him
    have hpow : α ^ (t - i) = α ^ (t - m) * α ^ (m - i) := by
      rw [← pow_add, show (t - m) + (m - i) = t - i by omega]
    refine (mul_le_mul_of_nonneg_left hdrift (pow_nonneg hα0 _)).trans_eq ?_
    rw [hpow]; ring
  have hpre : (GZ / μ) * α ^ (t - m) * (if k = 1 then (0 : ℝ) else α ^ (m - k)) +
      (GZ / μ) * α ^ (t - m) * ∑ i ∈ Finset.Ico k m, α ^ (m - i) *
        ((1 - γ) / (1 - γ ^ (i + 1))) ≤
      (2 * GZ / μ) * ((1 - γ) / (1 - γ ^ m)) * ∑ i ∈ Finset.Ico 1 m, α ^ (t - i) := by
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left hk_cut (mul_nonneg (div_nonneg hGZ0 hμ0)
      (pow_nonneg hα0 _))).trans_eq ?_
    rw [show (GZ / μ) * α ^ (t - m) * (2 * ((1 - γ) / (1 - γ ^ m)) *
        ∑ i ∈ Finset.Ico 1 m, α ^ (m - i)) =
        (2 * GZ / μ) * ((1 - γ) / (1 - γ ^ m)) *
          (α ^ (t - m) * ∑ i ∈ Finset.Ico 1 m, α ^ (m - i)) by ring, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := (Finset.mem_Ico.mp hi).2.le
    rw [← pow_add, show (t - m) + (m - i) = t - i by omega]
  have htail : ∑ i ∈ Finset.Ico m t, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
      fixedPoint M Z ℓ a η i‖ ≤
      (2 * GZ / μ) * ((1 - γ) / (1 - γ ^ m)) * ∑ i ∈ Finset.Ico m t, α ^ (t - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hdrift := norm_fixedPoint_succ_sub_windowedDiscounted hM hℓ hC hγ0 hγ1 hm hη
      (Finset.mem_Ico.mp hi).1
    refine (mul_le_mul_of_nonneg_left hdrift (pow_nonneg hα0 _)).trans_eq ?_
    ring
  have hIco_full : ∑ i ∈ Finset.Ico 1 m, α ^ (t - i) + ∑ i ∈ Finset.Ico m t, α ^ (t - i) =
      α * (1 - α ^ (t - 1)) / (1 - α) := by
    rw [Finset.sum_Ico_consecutive _ hm hmt, sum_pow_Ico_sub hα1.ne (hm.trans hmt)]
  calc fixedPointTrackingError M Z ℓ a η E w₀ t
      ≤ α ^ (t - k) * fixedPointTrackingError M Z ℓ a η E w₀ k +
          (∑ i ∈ Finset.Ico k m, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
              fixedPoint M Z ℓ a η i‖ +
            ∑ i ∈ Finset.Ico m t, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
              fixedPoint M Z ℓ a η i‖) := by rw [← hsplit]; exact hunroll
    _ ≤ α ^ t * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
          ((GZ / μ) * α ^ (t - m) * (if k = 1 then (0 : ℝ) else α ^ (m - k)) +
            (GZ / μ) * α ^ (t - m) * ∑ i ∈ Finset.Ico k m, α ^ (m - i) *
              ((1 - γ) / (1 - γ ^ (i + 1)))) +
          (2 * GZ / μ) * ((1 - γ) / (1 - γ ^ m)) * ∑ i ∈ Finset.Ico m t, α ^ (t - i) := by
        linarith
    _ ≤ α ^ t * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
          ((2 * GZ / μ) * ((1 - γ) / (1 - γ ^ m)) * ∑ i ∈ Finset.Ico 1 m, α ^ (t - i) +
            (2 * GZ / μ) * ((1 - γ) / (1 - γ ^ m)) * ∑ i ∈ Finset.Ico m t, α ^ (t - i)) := by
        linarith
    _ = α ^ t * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
          (2 * GZ / μ) * ((1 - γ) / (1 - γ ^ m)) *
            (α * (1 - α ^ (t - 1)) / (1 - α)) := by
        rw [← mul_add, hIco_full]

/-- **Theorem 3 (`thm:TE_window_discounted`, finite-time bound `eq:TE_window_discounted_final`):**
under windowed-discounted weights, for $E \ge 1$ and all $t \ge m$,
$\mathrm{TE}(t) \le \alpha^t \|\bm{\mathsf{w}}_0 - \widetilde{\bm{\mathsf{w}}}_1\| +
\frac{2 G_Z}{\mu} \frac{1 - \gamma}{1 - \gamma^m} \frac{\alpha (1 - \alpha^{t-1})}{1 - \alpha}
+ \eta \kappa \Lambda_Z G_Z$. -/
theorem trackingError_windowedDiscounted_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) {t : ℕ} (hmt : m ≤ t) :
    trackingError M Z ℓ (windowedDiscountedWeights γ m) η E w₀ t ≤
      (contractionFactor η μ E) ^ t * ‖w₀ - fixedPoint M Z ℓ (windowedDiscountedWeights γ m) η 1‖ +
        (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) *
          (contractionFactor η μ E * (1 - (contractionFactor η μ E) ^ (t - 1)) /
            (1 - contractionFactor η μ E)) +
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  have ha := isSimplexWeight_windowedDiscountedWeights hγ0 hm (γ := γ) (m := m)
  exact (trackingError_le_add_bias M Z ℓ (windowedDiscountedWeights γ m) η E w₀ t).trans
    (add_le_add
      (fixedPointTrackingError_windowedDiscounted_le hM hℓ hC hγ0 hγ1 hm hη hE w₀ hmt)
      (norm_fixedPoint_sub_stackedGlobalMinimizer_le hM hℓ hC ha hη (hm.trans hmt) hstep))

private lemma tendsto_windowedDiscounted_upper_bound [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (γ : ℝ) {m : ℕ}
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) (B : ℝ) :
    Tendsto (fun t : ℕ ↦ (contractionFactor η μ E) ^ t *
        ‖w₀ - fixedPoint M Z ℓ (windowedDiscountedWeights γ m) η 1‖ +
        (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) *
          (contractionFactor η μ E * (1 - (contractionFactor η μ E) ^ (t - 1)) /
            (1 - contractionFactor η μ E)) + B)
      atTop (𝓝 ((2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) *
        (contractionFactor η μ E / (1 - contractionFactor η μ E)) + B)) := by
  have hα0 := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  have hα1 := contractionFactor_lt_one hM hℓ.mu_pos hℓ.mu_le_L hη hE
  have hpow : Tendsto (fun t : ℕ ↦ (contractionFactor η μ E) ^ t *
      ‖w₀ - fixedPoint M Z ℓ (windowedDiscountedWeights γ m) η 1‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const _
  have hpow_sub : Tendsto (fun t : ℕ ↦ (contractionFactor η μ E) ^ (t - 1)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
  have hgeo : Tendsto (fun t : ℕ ↦ (contractionFactor η μ E *
      (1 - (contractionFactor η μ E) ^ (t - 1)) / (1 - contractionFactor η μ E)))
      atTop (𝓝 (contractionFactor η μ E / (1 - contractionFactor η μ E))) := by
    have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) - (contractionFactor η μ E) ^ (t - 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow_sub
    simpa [mul_one] using
      (h1.const_mul (contractionFactor η μ E)).div_const (1 - contractionFactor η μ E)
  simpa using (hpow.add (hgeo.const_mul _)).add_const B

/-- Upper boundedness of `trackingError` under windowed-discounted weights. -/
theorem isBoundedUnder_trackingError_windowedDiscounted [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    IsBoundedUnder (· ≤ ·) atTop (trackingError M Z ℓ (windowedDiscountedWeights γ m) η E w₀) :=
  isBoundedUnder_le_of_eventually_le_tendsto
    (eventually_atTop.mpr ⟨m, fun _ ht ↦
      trackingError_windowedDiscounted_le hM hℓ hC hγ0 hγ1 hm hη hstep hE w₀ ht⟩)
    (tendsto_windowedDiscounted_upper_bound hM hℓ γ hη hE w₀ _)

/-- Lower coboundedness of `trackingError` under windowed-discounted weights. -/
theorem isCoboundedUnder_trackingError_windowedDiscounted (M Z : Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin N → ℕ → LocalVec d → ℝ) (γ : ℝ) (m : ℕ) (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) :
    IsCoboundedUnder (· ≤ ·) atTop
      (trackingError M Z ℓ (windowedDiscountedWeights γ m) η E w₀) :=
  isCoboundedUnder_le_of_nonneg fun t ↦ by rw [trackingError_apply]; exact norm_nonneg _

/-- **Theorem 3 (`thm:TE_window_discounted`, asymptotic bound `eq:ATE_window_discounted_final`):**
under windowed-discounted weights, for every $E \ge 1$,
$\mathrm{ATE} \le \frac{2 G_Z}{\mu} \frac{1 - \gamma}{1 - \gamma^m} \frac{\alpha}{1 - \alpha} +
\eta \kappa \Lambda_Z G_Z$. -/
theorem asymptoticTrackingError_windowedDiscounted_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    asymptoticTrackingError M Z ℓ (windowedDiscountedWeights γ m) η E w₀ ≤
      (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) *
        (contractionFactor η μ E / (1 - contractionFactor η μ E)) +
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  rw [asymptoticTrackingError_def]
  exact limsup_le_of_eventually_le_tendsto
    (fun t ↦ by rw [trackingError_apply]; exact norm_nonneg _)
    (eventually_atTop.mpr ⟨m, fun _ ht ↦
      trackingError_windowedDiscounted_le hM hℓ hC hγ0 hγ1 hm hη hstep hE w₀ ht⟩)
    (tendsto_windowedDiscounted_upper_bound hM hℓ γ hη hE w₀ _)

/-- **Theorem 3 (`thm:TE_window_discounted`):** combined finite-time ($t \ge m$) and asymptotic
tracking-error bounds under windowed-discounted weights. -/
theorem thm_TE_window_discounted [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    (∀ t, m ≤ t →
      trackingError M Z ℓ (windowedDiscountedWeights γ m) η E w₀ t ≤
        (contractionFactor η μ E) ^ t *
            ‖w₀ - fixedPoint M Z ℓ (windowedDiscountedWeights γ m) η 1‖ +
          (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) *
            (contractionFactor η μ E * (1 - (contractionFactor η μ E) ^ (t - 1)) /
              (1 - contractionFactor η μ E)) +
          η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L) ∧
      asymptoticTrackingError M Z ℓ (windowedDiscountedWeights γ m) η E w₀ ≤
        (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) *
          (contractionFactor η μ E / (1 - contractionFactor η μ E)) +
          η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L :=
  ⟨fun _ ht ↦ trackingError_windowedDiscounted_le hM hℓ hC hγ0 hγ1 hm hη hstep hE w₀ ht,
    asymptoticTrackingError_windowedDiscounted_le hM hℓ hC hγ0 hγ1 hm hη hstep hE w₀⟩

/-- Iteration-budget sufficiency (`eq:E_wd_eps`) ensuring $\mathrm{ATE} \le \epsilon$ under
windowed-discounted weights. -/
theorem asymptoticTrackingError_windowedDiscounted_le_of_budget [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    (hα_pos : 0 < 1 - η * μ) {E : ℕ} (w₀ : StackedVec N d) {ε : ℝ} (hε : 0 < ε)
    (hbias : η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L ≤ ε / 2)
    (hE : Nat.ceil (Real.log (ε / (ε + 4 * gradBoundConst M Z C μ L / μ *
        ((1 - γ) / (1 - γ ^ m)))) / Real.log (1 - η * μ)) ≤ E) :
    asymptoticTrackingError M Z ℓ (windowedDiscountedWeights γ m) η E w₀ ≤ ε := by
  let D : ℝ := (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m))
  have hGZ_pos : 0 < gradBoundConst M Z C μ L :=
    gradBoundConst_pos M Z (hasBoundedSampleMinimizers_iff.mp hC).1 hℓ.mu_pos hℓ.mu_le_L
  have h1γm : 0 < 1 - γ ^ m := sub_pos.mpr (pow_lt_one₀ hγ0 hγ1 (by omega))
  have hD_pos : 0 < D :=
    mul_pos (div_pos (by positivity) hℓ.mu_pos) (div_pos (sub_pos.mpr hγ1) h1γm)
  have hr1 : 1 - η * μ < 1 := one_sub_eta_mul_mu_lt_one hℓ.mu_pos hη
  have h2D : 2 * D = 4 * gradBoundConst M Z C μ L / μ * ((1 - γ) / (1 - γ ^ m)) := by
    dsimp only [D]; ring
  rw [← h2D] at hE
  have hE1 : 1 ≤ E := one_le_of_iteration_budget hε hD_pos hα_pos hr1 hE
  have hfloor := iteration_budget_sufficient hε hD_pos.le hα_pos hr1 hE
  have hate := asymptoticTrackingError_windowedDiscounted_le hM hℓ hC hγ0 hγ1 hm hη hstep hE1 w₀
  have hrew : (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) *
      (contractionFactor η μ E / (1 - contractionFactor η μ E)) =
      D * ((1 - η * μ) ^ E / (1 - (1 - η * μ) ^ E)) := by
    rw [contractionFactor_def]
  rw [hrew] at hate
  linarith

/-- Fixed-point tracking error bound under windowed-uniform weights for all $t \ge m$. -/
theorem fixedPointTrackingError_windowedUniform_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {m : ℕ} (hm : 1 ≤ m) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) {t : ℕ} (hmt : m ≤ t) :
    fixedPointTrackingError M Z ℓ (windowedUniformWeights m) η E w₀ t ≤
      (contractionFactor η μ E) ^ t * ‖w₀ - fixedPoint M Z ℓ (windowedUniformWeights m) η 1‖ +
        (2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) *
          (contractionFactor η μ E * (1 - (contractionFactor η μ E) ^ (t - 1)) /
            (1 - contractionFactor η μ E)) := by
  let a := windowedUniformWeights m
  let α := contractionFactor η μ E
  let GZ := gradBoundConst M Z C μ L
  have ha := isSimplexWeight_windowedUniformWeights hm
  have hα0 : 0 ≤ α := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  have hα1 : α < 1 := contractionFactor_lt_one hM hℓ.mu_pos hℓ.mu_le_L hη hE
  have hGZ0 : 0 ≤ GZ :=
    gradBoundConst_nonneg M Z (hasBoundedSampleMinimizers_iff.mp hC).1.le hℓ.mu_pos hℓ.mu_le_L
  have hμ0 : 0 ≤ μ := hℓ.mu_pos.le
  obtain ⟨k, hk_mem, hk_cut⟩ := exists_windowedUniform_cutoff hm hα0 hα1
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk_mem
  have hkt : k ≤ t := hkm.trans hmt
  have hunroll := fixedPointTrackingError_le_unrolled_from hM hℓ ha hη E w₀ hkt
  have hsplit : ∑ i ∈ Finset.Ico k t, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
      fixedPoint M Z ℓ a η i‖ =
      ∑ i ∈ Finset.Ico k m, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
        fixedPoint M Z ℓ a η i‖ +
      ∑ i ∈ Finset.Ico m t, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
        fixedPoint M Z ℓ a η i‖ :=
    (Finset.sum_Ico_consecutive _ hkm hmt).symm
  have hhead : α ^ (t - k) * fixedPointTrackingError M Z ℓ a η E w₀ k ≤
      α ^ t * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
        (GZ / μ) * α ^ (t - m) * (if k = 1 then (0 : ℝ) else α ^ (m - k)) := by
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp only [↓reduceIte, mul_zero, add_zero]
      have h1 := mul_le_mul_of_nonneg_left
        (fixedPointTrackingError_one_le hM hℓ ha hη E w₀) (pow_nonneg hα0 (t - 1))
      refine h1.trans_eq ?_
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (hk1.trans hkt)]
    · have hk_ne : k ≠ 1 := Nat.ne_of_gt hk2
      simp only [hk_ne, ↓reduceIte]
      have hb := mul_le_mul_of_nonneg_left
        (fixedPointTrackingError_le_ball hM hℓ hC ha hη E w₀ hk1) (pow_nonneg hα0 (t - k))
      refine hb.trans_eq ?_
      have hpow1 : α ^ (t - k) * α ^ k = α ^ t := by rw [← pow_add, Nat.sub_add_cancel hkt]
      have hpow2 : α ^ (t - k) = α ^ (t - m) * α ^ (m - k) := by
        rw [← pow_add, show (t - m) + (m - k) = t - k by omega]
      rw [mul_add, ← mul_assoc, hpow1, hpow2]; ring
  have hmid : ∑ i ∈ Finset.Ico k m, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
      fixedPoint M Z ℓ a η i‖ ≤
      (GZ / μ) * α ^ (t - m) * ∑ i ∈ Finset.Ico k m, α ^ (m - i) / ((i : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rcases Finset.mem_Ico.mp hi with ⟨hki, him⟩
    have hdrift := norm_fixedPoint_succ_sub_windowedUniform_sharp_of_lt hM hℓ hC hm hη
      (hk1.trans hki) him
    have hpow : α ^ (t - i) = α ^ (t - m) * α ^ (m - i) := by
      rw [← pow_add, show (t - m) + (m - i) = t - i by omega]
    refine (mul_le_mul_of_nonneg_left hdrift (pow_nonneg hα0 _)).trans_eq ?_
    dsimp only [GZ]; rw [hpow]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hpre : (GZ / μ) * α ^ (t - m) * (if k = 1 then (0 : ℝ) else α ^ (m - k)) +
      (GZ / μ) * α ^ (t - m) * ∑ i ∈ Finset.Ico k m, α ^ (m - i) / ((i : ℝ) + 1) ≤
      (2 * GZ / (μ * (m : ℝ))) * ∑ i ∈ Finset.Ico 1 m, α ^ (t - i) := by
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left hk_cut (mul_nonneg (div_nonneg hGZ0 hμ0)
      (pow_nonneg hα0 _))).trans_eq ?_
    rw [show (GZ / μ) * α ^ (t - m) * ((2 / (m : ℝ)) * ∑ i ∈ Finset.Ico 1 m, α ^ (m - i)) =
        (2 * GZ / (μ * (m : ℝ))) * (α ^ (t - m) * ∑ i ∈ Finset.Ico 1 m, α ^ (m - i)) by ring,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := (Finset.mem_Ico.mp hi).2.le
    rw [← pow_add, show (t - m) + (m - i) = t - i by omega]
  have htail : ∑ i ∈ Finset.Ico m t, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
      fixedPoint M Z ℓ a η i‖ ≤
      (2 * GZ / (μ * (m : ℝ))) * ∑ i ∈ Finset.Ico m t, α ^ (t - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hdrift := norm_fixedPoint_succ_sub_windowedUniform hM hℓ hC hm hη
      (Finset.mem_Ico.mp hi).1
    refine (mul_le_mul_of_nonneg_left hdrift (pow_nonneg hα0 _)).trans_eq ?_
    ring
  have hIco_full : ∑ i ∈ Finset.Ico 1 m, α ^ (t - i) + ∑ i ∈ Finset.Ico m t, α ^ (t - i) =
      α * (1 - α ^ (t - 1)) / (1 - α) := by
    rw [Finset.sum_Ico_consecutive _ hm hmt, sum_pow_Ico_sub hα1.ne (hm.trans hmt)]
  calc fixedPointTrackingError M Z ℓ a η E w₀ t
      ≤ α ^ (t - k) * fixedPointTrackingError M Z ℓ a η E w₀ k +
          (∑ i ∈ Finset.Ico k m, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
              fixedPoint M Z ℓ a η i‖ +
            ∑ i ∈ Finset.Ico m t, α ^ (t - i) * ‖fixedPoint M Z ℓ a η (i + 1) -
              fixedPoint M Z ℓ a η i‖) := by rw [← hsplit]; exact hunroll
    _ ≤ α ^ t * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
          ((GZ / μ) * α ^ (t - m) * (if k = 1 then (0 : ℝ) else α ^ (m - k)) +
            (GZ / μ) * α ^ (t - m) * ∑ i ∈ Finset.Ico k m, α ^ (m - i) / ((i : ℝ) + 1)) +
          (2 * GZ / (μ * (m : ℝ))) * ∑ i ∈ Finset.Ico m t, α ^ (t - i) := by
        linarith
    _ ≤ α ^ t * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
          ((2 * GZ / (μ * (m : ℝ))) * ∑ i ∈ Finset.Ico 1 m, α ^ (t - i) +
            (2 * GZ / (μ * (m : ℝ))) * ∑ i ∈ Finset.Ico m t, α ^ (t - i)) := by
        linarith
    _ = α ^ t * ‖w₀ - fixedPoint M Z ℓ a η 1‖ +
          (2 * GZ / (μ * (m : ℝ))) * (α * (1 - α ^ (t - 1)) / (1 - α)) := by
        rw [← mul_add, hIco_full]

/-- **Corollary 1 (`cor:TE_window_uniform`, finite-time bound `eq:TE_window_uniform_final`):**
under windowed-uniform weights, for $E \ge 1$ and all $t \ge m$,
$\mathrm{TE}(t) \le \alpha^t \|\bm{\mathsf{w}}_0 - \widetilde{\bm{\mathsf{w}}}_1\| +
\frac{2 G_Z}{\mu m} \frac{\alpha (1 - \alpha^{t-1})}{1 - \alpha} +
\eta \kappa \Lambda_Z G_Z$. -/
theorem trackingError_windowedUniform_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {m : ℕ} (hm : 1 ≤ m) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) {t : ℕ} (hmt : m ≤ t) :
    trackingError M Z ℓ (windowedUniformWeights m) η E w₀ t ≤
      (contractionFactor η μ E) ^ t * ‖w₀ - fixedPoint M Z ℓ (windowedUniformWeights m) η 1‖ +
        (2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) *
          (contractionFactor η μ E * (1 - (contractionFactor η μ E) ^ (t - 1)) /
            (1 - contractionFactor η μ E)) +
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  have ha := isSimplexWeight_windowedUniformWeights hm
  exact (trackingError_le_add_bias M Z ℓ (windowedUniformWeights m) η E w₀ t).trans
    (add_le_add (fixedPointTrackingError_windowedUniform_le hM hℓ hC hm hη hE w₀ hmt)
      (norm_fixedPoint_sub_stackedGlobalMinimizer_le hM hℓ hC ha hη (hm.trans hmt) hstep))

private lemma tendsto_windowedUniform_upper_bound [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (m : ℕ)
    (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) (B : ℝ) :
    Tendsto (fun t : ℕ ↦ (contractionFactor η μ E) ^ t *
        ‖w₀ - fixedPoint M Z ℓ (windowedUniformWeights m) η 1‖ +
        (2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) *
          (contractionFactor η μ E * (1 - (contractionFactor η μ E) ^ (t - 1)) /
            (1 - contractionFactor η μ E)) + B)
      atTop (𝓝 ((2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) *
        (contractionFactor η μ E / (1 - contractionFactor η μ E)) + B)) := by
  have hα0 := contractionFactor_nonneg hM hℓ.mu_pos hℓ.mu_le_L hη E
  have hα1 := contractionFactor_lt_one hM hℓ.mu_pos hℓ.mu_le_L hη hE
  have hpow : Tendsto (fun t : ℕ ↦ (contractionFactor η μ E) ^ t *
      ‖w₀ - fixedPoint M Z ℓ (windowedUniformWeights m) η 1‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const _
  have hpow_sub : Tendsto (fun t : ℕ ↦ (contractionFactor η μ E) ^ (t - 1)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
  have hgeo : Tendsto (fun t : ℕ ↦ (contractionFactor η μ E *
      (1 - (contractionFactor η μ E) ^ (t - 1)) / (1 - contractionFactor η μ E)))
      atTop (𝓝 (contractionFactor η μ E / (1 - contractionFactor η μ E))) := by
    have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) - (contractionFactor η μ E) ^ (t - 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow_sub
    simpa [mul_one] using
      (h1.const_mul (contractionFactor η μ E)).div_const (1 - contractionFactor η μ E)
  simpa using (hpow.add (hgeo.const_mul _)).add_const B

/-- Upper boundedness of `trackingError` under windowed-uniform weights. -/
theorem isBoundedUnder_trackingError_windowedUniform [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {m : ℕ} (hm : 1 ≤ m) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    IsBoundedUnder (· ≤ ·) atTop (trackingError M Z ℓ (windowedUniformWeights m) η E w₀) :=
  isBoundedUnder_le_of_eventually_le_tendsto
    (eventually_atTop.mpr ⟨m, fun _ ht ↦
      trackingError_windowedUniform_le hM hℓ hC hm hη hstep hE w₀ ht⟩)
    (tendsto_windowedUniform_upper_bound hM hℓ m hη hE w₀ _)

/-- Lower coboundedness of `trackingError` under windowed-uniform weights. -/
theorem isCoboundedUnder_trackingError_windowedUniform (M Z : Matrix (Fin N) (Fin N) ℝ)
    (ℓ : Fin N → ℕ → LocalVec d → ℝ) (m : ℕ) (η : ℝ) (E : ℕ) (w₀ : StackedVec N d) :
    IsCoboundedUnder (· ≤ ·) atTop (trackingError M Z ℓ (windowedUniformWeights m) η E w₀) :=
  isCoboundedUnder_le_of_nonneg fun t ↦ by rw [trackingError_apply]; exact norm_nonneg _

/-- **Corollary 1 (`cor:TE_window_uniform`, asymptotic bound `eq:ATE_window_uniform_final`):**
under windowed-uniform weights, for every $E \ge 1$,
$\mathrm{ATE} \le \frac{2 G_Z}{\mu m} \frac{\alpha}{1 - \alpha} + \eta \kappa \Lambda_Z G_Z$. -/
theorem asymptoticTrackingError_windowedUniform_le [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {m : ℕ} (hm : 1 ≤ m) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    asymptoticTrackingError M Z ℓ (windowedUniformWeights m) η E w₀ ≤
      (2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) *
        (contractionFactor η μ E / (1 - contractionFactor η μ E)) +
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L := by
  rw [asymptoticTrackingError_def]
  exact limsup_le_of_eventually_le_tendsto
    (fun t ↦ by rw [trackingError_apply]; exact norm_nonneg _)
    (eventually_atTop.mpr ⟨m, fun _ ht ↦
      trackingError_windowedUniform_le hM hℓ hC hm hη hstep hE w₀ ht⟩)
    (tendsto_windowedUniform_upper_bound hM hℓ m hη hE w₀ _)

/-- Iteration-budget sufficiency (`eq:E_wu_eps`) ensuring $\mathrm{ATE} \le \epsilon$ under
windowed-uniform weights. -/
theorem asymptoticTrackingError_windowedUniform_le_of_budget [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {m : ℕ} (hm : 1 ≤ m) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    (hα_pos : 0 < 1 - η * μ) {E : ℕ} (w₀ : StackedVec N d) {ε : ℝ} (hε : 0 < ε)
    (hbias : η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L ≤ ε / 2)
    (hE : Nat.ceil (Real.log (ε / (ε + 4 * gradBoundConst M Z C μ L / (μ * (m : ℝ)))) /
      Real.log (1 - η * μ)) ≤ E) :
    asymptoticTrackingError M Z ℓ (windowedUniformWeights m) η E w₀ ≤ ε := by
  let D : ℝ := 2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))
  have hGZ_pos : 0 < gradBoundConst M Z C μ L :=
    gradBoundConst_pos M Z (hasBoundedSampleMinimizers_iff.mp hC).1 hℓ.mu_pos hℓ.mu_le_L
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := div_pos (by positivity) (mul_pos hℓ.mu_pos hm_pos)
  have hr1 : 1 - η * μ < 1 := one_sub_eta_mul_mu_lt_one hℓ.mu_pos hη
  have h2D : 2 * D = 4 * gradBoundConst M Z C μ L / (μ * (m : ℝ)) := by dsimp only [D]; ring
  rw [← h2D] at hE
  have hE1 : 1 ≤ E := one_le_of_iteration_budget hε hD_pos hα_pos hr1 hE
  have hfloor := iteration_budget_sufficient hε hD_pos.le hα_pos hr1 hE
  have hate := asymptoticTrackingError_windowedUniform_le hM hℓ hC hm hη hstep hE1 w₀
  have hrew : (2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) *
      (contractionFactor η μ E / (1 - contractionFactor η μ E)) =
      D * ((1 - η * μ) ^ E / (1 - (1 - η * μ) ^ E)) := by
    rw [contractionFactor_def]
  rw [hrew] at hate
  linarith

/-- **Corollary 1 (`cor:TE_window_uniform`):** bundled finite-time ($t \ge m$), asymptotic, and
iteration-budget guarantees under windowed-uniform temporal weights. -/
theorem cor_TE_window_uniform [NeZero N] (hM : IsMixingMatrix M)
    (hℓ : IsSmoothStronglyConvexLoss ℓ μ L) (hC : HasBoundedSampleMinimizers ℓ C)
    {m : ℕ} (hm : 1 ≤ m) (hη : IsContractiveStepsize M Z hM.isHermitian μ L η)
    (hstep : Z = 1 ∨ (Z = M ∧ η * L * topologyFactor M M ≤ 1))
    {E : ℕ} (hE : 1 ≤ E) (w₀ : StackedVec N d) :
    (∀ t, m ≤ t →
      trackingError M Z ℓ (windowedUniformWeights m) η E w₀ t ≤
        (contractionFactor η μ E) ^ t *
            ‖w₀ - fixedPoint M Z ℓ (windowedUniformWeights m) η 1‖ +
          (2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) *
            (contractionFactor η μ E * (1 - (contractionFactor η μ E) ^ (t - 1)) /
              (1 - contractionFactor η μ E)) +
          η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L) ∧
      asymptoticTrackingError M Z ℓ (windowedUniformWeights m) η E w₀ ≤
        (2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) *
          (contractionFactor η μ E / (1 - contractionFactor η μ E)) +
          η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L ∧
      (∀ {ε : ℝ} {E' : ℕ}, 0 < ε → 0 < 1 - η * μ →
        η * condNumber μ L * topologyFactor M Z * gradBoundConst M Z C μ L ≤ ε / 2 →
        Nat.ceil (Real.log (ε / (ε + 4 * gradBoundConst M Z C μ L / (μ * (m : ℝ)))) /
          Real.log (1 - η * μ)) ≤ E' →
        asymptoticTrackingError M Z ℓ (windowedUniformWeights m) η E' w₀ ≤ ε) :=
  ⟨fun _ ht ↦ trackingError_windowedUniform_le hM hℓ hC hm hη hstep hE w₀ ht,
    asymptoticTrackingError_windowedUniform_le hM hℓ hC hm hη hstep hE w₀,
    fun hε hα_pos hbias hE' ↦ asymptoticTrackingError_windowedUniform_le_of_budget
      hM hℓ hC hm hη hstep hα_pos w₀ hε hbias hE'⟩

/-- Limiting recovery $\gamma \to 1^-$ of the windowed-uniform ATE floor from the
windowed-discounted ATE floor. -/
theorem tendsto_windowedDiscounted_ateFloor_nhdsWithin_one
    (M Z : Matrix (Fin N) (Fin N) ℝ) (C μ L η : ℝ) (E : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun γ : ℝ ↦ (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) *
        (contractionFactor η μ E / (1 - contractionFactor η μ E)))
      (𝓝[<] 1) (𝓝 ((2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) *
        (contractionFactor η μ E / (1 - contractionFactor η μ E)))) := by
  have h := ((tendsto_windowedDiscounted_factor_nhdsWithin_one hm).const_mul
    (2 * gradBoundConst M Z C μ L / μ)).mul_const
    (contractionFactor η μ E / (1 - contractionFactor η μ E))
  rwa [show (2 * gradBoundConst M Z C μ L / μ) * (1 / (m : ℝ)) =
    2 * gradBoundConst M Z C μ L / (μ * (m : ℝ)) by ring] at h

/-- Large-window limit $m \to \infty$ recovering the full-memory discounted ATE floor from the
windowed-discounted ATE floor. -/
theorem tendsto_windowedDiscounted_ateFloor_atTop
    (M Z : Matrix (Fin N) (Fin N) ℝ) (C μ L η : ℝ) (E : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Tendsto (fun m : ℕ ↦ (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) *
        (contractionFactor η μ E / (1 - contractionFactor η μ E)))
      atTop (𝓝 ((2 * gradBoundConst M Z C μ L / μ) *
        ((1 - γ) * contractionFactor η μ E / (1 - contractionFactor η μ E)))) := by
  have h := ((tendsto_windowedDiscounted_factor_atTop hγ0 hγ1).const_mul
    (2 * gradBoundConst M Z C μ L / μ)).mul_const
    (contractionFactor η μ E / (1 - contractionFactor η μ E))
  convert h using 2
  ring

/-- Large-window limit $m \to \infty$ showing the windowed-uniform FPTE floor vanishes, recovering
the bias-only uniform ATE bound. -/
theorem tendsto_windowedUniform_ateFloor_atTop
    (M Z : Matrix (Fin N) (Fin N) ℝ) (C μ L η : ℝ) (E : ℕ) :
    Tendsto (fun m : ℕ ↦ (2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) *
        (contractionFactor η μ E / (1 - contractionFactor η μ E)))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrew : (fun m : ℕ ↦ (2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) *
      (contractionFactor η μ E / (1 - contractionFactor η μ E))) =
      fun m : ℕ ↦ ((2 * gradBoundConst M Z C μ L / μ) *
        (contractionFactor η μ E / (1 - contractionFactor η μ E))) * (m : ℝ)⁻¹ := by
    ext m; ring
  rw [hrew]
  simpa using hinv.const_mul _

end WindowedGuarantees

/-! ### Remark 1: asymptotic iteration complexity -/

section RemarkComplexity

variable {M Z : Matrix (Fin N) (Fin N) ℝ}

/-- **Remark 1 (fixed-$\eta$ scaling):** for fixed $\eta$ with $0 < 1 - \eta \mu < 1$, the
sufficient iteration budgets in `eq:E_disc_eps`, `eq:E_wd_eps`, and `eq:E_wu_eps` scale as
$\Theta(\ln(1 / \epsilon))$ as $\epsilon \to 0^+$. -/
theorem isTheta_iteration_budget_fixed [NeZero N] {C μ L η : ℝ}
    (hC : 0 < C) (hμ : 0 < μ) (hμL : μ ≤ L) (hα0 : 0 < 1 - η * μ) (hα1 : 1 - η * μ < 1) :
    (∀ {γ : ℝ}, 0 ≤ γ → γ < 1 →
      (fun ε : ℝ ↦ Real.log (ε / (ε + 4 * gradBoundConst M Z C μ L / μ * (1 - γ))) /
        Real.log (1 - η * μ)) =Θ[𝓝[>] 0] (fun ε : ℝ ↦ Real.log (1 / ε))) ∧
    (∀ {γ : ℝ} {m : ℕ}, 0 ≤ γ → γ < 1 → 1 ≤ m →
      (fun ε : ℝ ↦ Real.log (ε / (ε + 4 * gradBoundConst M Z C μ L / μ *
          ((1 - γ) / (1 - γ ^ m)))) / Real.log (1 - η * μ)) =Θ[𝓝[>] 0]
        (fun ε : ℝ ↦ Real.log (1 / ε))) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      (fun ε : ℝ ↦ Real.log (ε / (ε + 4 * gradBoundConst M Z C μ L / (μ * (m : ℝ)))) /
        Real.log (1 - η * μ)) =Θ[𝓝[>] 0] (fun ε : ℝ ↦ Real.log (1 / ε))) := by
  have hGZ : 0 < gradBoundConst M Z C μ L := gradBoundConst_pos M Z hC hμ hμL
  refine ⟨fun {γ} _ hγ1 ↦ ?_, fun {γ m} hγ0 hγ1 hm ↦ ?_, fun {m} hm ↦ ?_⟩
  · have hD : 0 < (2 * gradBoundConst M Z C μ L / μ) * (1 - γ) :=
      mul_pos (div_pos (by positivity) hμ) (sub_pos.mpr hγ1)
    simpa [show 2 * ((2 * gradBoundConst M Z C μ L / μ) * (1 - γ)) =
      4 * gradBoundConst M Z C μ L / μ * (1 - γ) by ring] using
      isTheta_budget_fixed_aux hD hα0 hα1
  · have h1γm : 0 < 1 - γ ^ m := sub_pos.mpr (pow_lt_one₀ hγ0 hγ1 (by omega))
    have hD : 0 < (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) :=
      mul_pos (div_pos (by positivity) hμ) (div_pos (sub_pos.mpr hγ1) h1γm)
    simpa [show 2 * ((2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m))) =
      4 * gradBoundConst M Z C μ L / μ * ((1 - γ) / (1 - γ ^ m)) by ring] using
      isTheta_budget_fixed_aux hD hα0 hα1
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hD : 0 < 2 * gradBoundConst M Z C μ L / (μ * (m : ℝ)) :=
      div_pos (by positivity) (mul_pos hμ hm_pos)
    simpa [show 2 * (2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) =
      4 * gradBoundConst M Z C μ L / (μ * (m : ℝ)) by ring] using
      isTheta_budget_fixed_aux hD hα0 hα1

/-- **Remark 1 (linear $\eta = c \epsilon$ scaling):** when $\eta(\epsilon) = c \epsilon$ with
$c > 0$, the sufficient iteration budgets in `eq:E_disc_eps`, `eq:E_wd_eps`, and `eq:E_wu_eps` scale
as $\Theta(\ln(1 / \epsilon) / \epsilon)$ as $\epsilon \to 0^+$. -/
theorem isTheta_iteration_budget_linear [NeZero N] {C μ L c : ℝ}
    (hC : 0 < C) (hμ : 0 < μ) (hμL : μ ≤ L) (hc : 0 < c) :
    (∀ {γ : ℝ}, 0 ≤ γ → γ < 1 →
      (fun ε : ℝ ↦ Real.log (ε / (ε + 4 * gradBoundConst M Z C μ L / μ * (1 - γ))) /
        Real.log (1 - c * ε * μ)) =Θ[𝓝[>] 0] (fun ε : ℝ ↦ Real.log (1 / ε) / ε)) ∧
    (∀ {γ : ℝ} {m : ℕ}, 0 ≤ γ → γ < 1 → 1 ≤ m →
      (fun ε : ℝ ↦ Real.log (ε / (ε + 4 * gradBoundConst M Z C μ L / μ *
          ((1 - γ) / (1 - γ ^ m)))) / Real.log (1 - c * ε * μ)) =Θ[𝓝[>] 0]
        (fun ε : ℝ ↦ Real.log (1 / ε) / ε)) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      (fun ε : ℝ ↦ Real.log (ε / (ε + 4 * gradBoundConst M Z C μ L / (μ * (m : ℝ)))) /
        Real.log (1 - c * ε * μ)) =Θ[𝓝[>] 0] (fun ε : ℝ ↦ Real.log (1 / ε) / ε)) := by
  have hGZ : 0 < gradBoundConst M Z C μ L := gradBoundConst_pos M Z hC hμ hμL
  refine ⟨fun {γ} _ hγ1 ↦ ?_, fun {γ m} hγ0 hγ1 hm ↦ ?_, fun {m} hm ↦ ?_⟩
  · have hD : 0 < (2 * gradBoundConst M Z C μ L / μ) * (1 - γ) :=
      mul_pos (div_pos (by positivity) hμ) (sub_pos.mpr hγ1)
    simpa [show 2 * ((2 * gradBoundConst M Z C μ L / μ) * (1 - γ)) =
      4 * gradBoundConst M Z C μ L / μ * (1 - γ) by ring] using
      isTheta_budget_linear_aux hD hc hμ
  · have h1γm : 0 < 1 - γ ^ m := sub_pos.mpr (pow_lt_one₀ hγ0 hγ1 (by omega))
    have hD : 0 < (2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m)) :=
      mul_pos (div_pos (by positivity) hμ) (div_pos (sub_pos.mpr hγ1) h1γm)
    simpa [show 2 * ((2 * gradBoundConst M Z C μ L / μ) * ((1 - γ) / (1 - γ ^ m))) =
      4 * gradBoundConst M Z C μ L / μ * ((1 - γ) / (1 - γ ^ m)) by ring] using
      isTheta_budget_linear_aux hD hc hμ
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hD : 0 < 2 * gradBoundConst M Z C μ L / (μ * (m : ℝ)) :=
      div_pos (by positivity) (mul_pos hμ hm_pos)
    simpa [show 2 * (2 * gradBoundConst M Z C μ L / (μ * (m : ℝ))) =
      4 * gradBoundConst M Z C μ L / (μ * (m : ℝ)) by ring] using
      isTheta_budget_linear_aux hD hc hμ

end RemarkComplexity

/-! ### Joint intended-domain non-vacuity witnesses -/

section NonVacuity

private noncomputable def hetCenter (n : Fin 3) (_t : ℕ) : LocalVec 2 :=
  if n = 0 then EuclideanSpace.single 0 1
  else if n = 1 then -EuclideanSpace.single 0 1
  else 0

private noncomputable def hetQuadLam (n : Fin 3) (_t : ℕ) (j : Fin 2) : ℝ :=
  if n = 0 then (if j = 0 then 1 else 2) else 1

/-- Heterogeneous 3-agent streaming quadratic loss on `LocalVec 2` with agent-dependent
minimum centers and Hessian eigenvalues in `[1, 2]`. -/
noncomputable def hetQuadLoss (n : Fin 3) (t : ℕ) : LocalVec 2 → ℝ :=
  quadraticSampleLoss (Matrix.diagonal (hetQuadLam n t)) (hetCenter n t)

private lemma hetQuadLoss_smooth_sc : IsSmoothStronglyConvexLoss hetQuadLoss 1 2 :=
  isSmoothStronglyConvexLoss_diagonal_quadratic hetQuadLam hetCenter zero_lt_one (by norm_num)
    fun n _ _ j ↦ by
      fin_cases n <;> fin_cases j <;> simp [hetQuadLam]

private lemma hetQuadLoss_bounded : HasBoundedSampleMinimizers hetQuadLoss 1 := by
  refine hasBoundedSampleMinimizers_iff.mpr ⟨zero_lt_one, fun n t _ ↦ ⟨hetCenter n t, ?_, ?_⟩⟩
  · exact isMinOn_quadraticSampleLoss_center (Matrix.posSemidef_diagonal_iff.mpr fun j ↦ by
      fin_cases n <;> fin_cases j <;> simp [hetQuadLam]) _
  · fin_cases n <;> simp [hetCenter]

private lemma hetQuadLoss_heterogeneous :
    gradient (stackedWeightedLoss hetQuadLoss uniformWeights 1)
      (stackedGlobalMinimizer hetQuadLoss uniformWeights 1) ≠ 0 := by
  intro h0
  have hb0 := congr_arg (blockProj 0) h0
  have hb1 := congr_arg (blockProj 1) h0
  rw [map_zero, blockProj_gradient_stackedWeightedLoss hetQuadLoss_smooth_sc,
    blockProj_stackedGlobalMinimizer] at hb0 hb1
  simp only [Finset.Icc_self, Finset.sum_singleton, uniformWeights_self le_rfl, Nat.cast_one,
    div_one, one_smul] at hb0 hb1
  have hg0 : gradient (hetQuadLoss 0 1) (globalMinimizer hetQuadLoss uniformWeights 1) =
      (Matrix.diagonal (hetQuadLam 0 1)).toEuclideanLin
        (globalMinimizer hetQuadLoss uniformWeights 1 - hetCenter 0 1) :=
    gradient_quadraticSampleLoss (Matrix.isSymm_diagonal _) _ _
  have hg1 : gradient (hetQuadLoss 1 1) (globalMinimizer hetQuadLoss uniformWeights 1) =
      (Matrix.diagonal (hetQuadLam 1 1)).toEuclideanLin
        (globalMinimizer hetQuadLoss uniformWeights 1 - hetCenter 1 1) :=
    gradient_quadraticSampleLoss (Matrix.isSymm_diagonal _) _ _
  rw [hg0] at hb0; rw [hg1] at hb1
  have hc0 := congr_arg (fun z : LocalVec 2 ↦ z.ofLp 0) hb0
  have hc1 := congr_arg (fun z : LocalVec 2 ↦ z.ofLp 0) hb1
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hetQuadLam, hetCenter] at hc0 hc1
  linarith

/-- Concrete non-complete heterogeneous streaming DGD witness (`N = 3`, `d = 2`, `μ = 1 < L = 2`,
`pathGraph3` Metropolis–Hastings mixing matrix) satisfying all hypotheses of Theorems 1–3 and
Corollary 1 simultaneously with non-zero gradient heterogeneity. -/
theorem joint_intendedDomain_witness_dgd :
    let M := metropolisHastingsMatrix pathGraph3
    let η : ℝ := 1 / 3
    IsMixingMatrix M ∧ M ≠ 1 ∧ (1 - M) * M ≠ 0 ∧
      IsSmoothStronglyConvexLoss hetQuadLoss 1 2 ∧
      HasBoundedSampleMinimizers hetQuadLoss 1 ∧
      IsContractiveStepsize M 1
        isMixingMatrix_metropolisHastingsMatrix_pathGraph3.isHermitian 1 2 η ∧
      0 < 1 - η * 1 ∧
      gradient (stackedWeightedLoss hetQuadLoss uniformWeights 1)
        (stackedGlobalMinimizer hetQuadLoss uniformWeights 1) ≠ 0 ∧
      asymptoticTrackingError M 1 hetQuadLoss uniformWeights η 1 0 ≤
        η * condNumber 1 2 * topologyFactor M 1 * gradBoundConst M 1 1 1 2 := by
  let M := metropolisHastingsMatrix pathGraph3
  let η : ℝ := 1 / 3
  have hM := isMixingMatrix_metropolisHastingsMatrix_pathGraph3
  have hPSD := posSemidef_metropolisHastingsMatrix_pathGraph3
  have hmin_nn : 0 ≤ minEigenvalue M hM.isHermitian := by
    let k : Fin (Fintype.card (Fin 3)) := ⟨3 - 1, by rw [Fintype.card_fin]; norm_num⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
    simpa [minEigenvalue_def, Matrix.IsHermitian.eigenvalues, e, k] using
      hPSD.eigenvalues_nonneg (e k)
  have hη : IsContractiveStepsize M 1 hM.isHermitian 1 2 η :=
    isContractiveStepsize_iff.mpr ⟨by norm_num, Or.inl ⟨rfl, by
      have : (1 / 3 : ℝ) ≤ (1 + minEigenvalue M hM.isHermitian) / (2 + 1) := by linarith
      exact this⟩⟩
  refine ⟨hM, hM.ne_one_of_two_le (by norm_num),
    one_sub_mul_metropolisHastingsMatrix_pathGraph3_ne_zero, hetQuadLoss_smooth_sc,
    hetQuadLoss_bounded, hη, by norm_num, hetQuadLoss_heterogeneous, ?_⟩
  exact asymptoticTrackingError_uniform_le hM hetQuadLoss_smooth_sc hetQuadLoss_bounded
    hη (Or.inl rfl) le_rfl 0

/-- Concrete non-complete heterogeneous streaming ATC diffusion witness (`N = 3`, `d = 2`,
`μ = 1 < L = 2`, `pathGraph3` Metropolis–Hastings mixing matrix) satisfying all hypotheses of
Theorems 1–3 and Corollary 1 simultaneously with non-zero gradient heterogeneity and positive
topology factor. -/
theorem joint_intendedDomain_witness_diffusion :
    let M := metropolisHastingsMatrix pathGraph3
    let η : ℝ := 1 / (3 + 2 * topologyFactor M M)
    IsMixingMatrix M ∧ M ≠ 1 ∧ (1 - M) * M ≠ 0 ∧
      IsSmoothStronglyConvexLoss hetQuadLoss 1 2 ∧
      HasBoundedSampleMinimizers hetQuadLoss 1 ∧
      IsContractiveStepsize M M
        isMixingMatrix_metropolisHastingsMatrix_pathGraph3.isHermitian 1 2 η ∧
      η * 2 * topologyFactor M M ≤ 1 ∧ 0 < 1 - η * 1 ∧
      gradient (stackedWeightedLoss hetQuadLoss uniformWeights 1)
        (stackedGlobalMinimizer hetQuadLoss uniformWeights 1) ≠ 0 ∧
      asymptoticTrackingError M M hetQuadLoss uniformWeights η 1 0 ≤
        η * condNumber 1 2 * topologyFactor M M * gradBoundConst M M 1 1 2 := by
  let M := metropolisHastingsMatrix pathGraph3
  let η : ℝ := 1 / (3 + 2 * topologyFactor M M)
  have hM := isMixingMatrix_metropolisHastingsMatrix_pathGraph3
  have hΛ : 0 ≤ topologyFactor M M := topologyFactor_nonneg M M
  have hden : 0 < 3 + 2 * topologyFactor M M := by linarith
  have hη_pos : 0 < η := one_div_pos.mpr hden
  have hη_le : η ≤ 2 / (2 + 1) := by
    have : (1 / 3 : ℝ) ≤ 2 / (2 + 1) := by norm_num
    exact (one_div_le_one_div_of_le (by norm_num) (by linarith)).trans this
  have hη : IsContractiveStepsize M M hM.isHermitian 1 2 η :=
    isContractiveStepsize_iff.mpr ⟨hη_pos, Or.inr ⟨rfl, hη_le⟩⟩
  have hstep : η * 2 * topologyFactor M M ≤ 1 := by
    dsimp only [η]; rw [mul_assoc, one_div_mul_eq_div, div_le_one hden]; linarith
  have hα : 0 < 1 - η * 1 := by
    have hlt : η < 1 := by
      dsimp only [η]; rw [one_div, inv_lt_one_iff₀]; exact Or.inr (by linarith)
    linarith
  refine ⟨hM, hM.ne_one_of_two_le (by norm_num),
    one_sub_mul_metropolisHastingsMatrix_pathGraph3_ne_zero, hetQuadLoss_smooth_sc,
    hetQuadLoss_bounded, hη, hstep, hα, hetQuadLoss_heterogeneous, ?_⟩
  exact asymptoticTrackingError_uniform_le hM hetQuadLoss_smooth_sc hetQuadLoss_bounded
    hη (Or.inr ⟨rfl, hstep⟩) le_rfl 0

end NonVacuity

end Papers.arxiv_2608_09565

end
