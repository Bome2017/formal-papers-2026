module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Milz, Alexander Shapiro, Enlu
   Zhou, "Stochastic Optimal Control with Side Information and Bayesian Learning",
   arXiv:2602.22047 (v2), https://arxiv.org/abs/2602.22047. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22047.PolicyDifferentiability

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Score Measurability, Finite-Horizon Expansion, and Martingale Score Orthogonality

Supporting analytical lemmas for Lemma 4.3 of Johannes
Milz, Alexander Shapiro, and Enlu Zhou, *Stochastic Optimal Control with Side Information and
Bayesian Learning* (`arXiv:2602.22047v2`):
* `AEStronglyMeasurable`, $L^2$-integrability from Assumption 4.2(ii)
  (`score_sq_integrable_and_le_of_dom`), and Cauchy--Schwarz $L^1$ bounds for the score process
  $s(\xi_t \mid \eta_t, \theta)$ under $\mathbb{P}_\theta$;
* extension of the finite-horizon product expansion under $\mathbb{P}_\theta$ to integrable
  functionals;
* martingale score orthogonality
  $\mathbb{E}_{\mathbb{P}_\theta}[\gamma^t \boldsymbol{c}_t s(\xi_{t'} \mid \eta_{t'}, \theta)] = 0$
  for $t < t'$.

## Source correspondence

Corresponds to `ContextBayes-arXiv-v2.tex` (`arXiv:2602.22047v2`):
* `\label{lem:differentiability-cost}` (lines 1367--1477): finite-horizon product expansion,
  $L^2$-integrability of the score process (`score_sq_integrable_and_le_of_dom`), and martingale
  score orthogonality $\mathbb{E}_{\mathbb{P}_\theta}[\boldsymbol{c}_t \boldsymbol{s}_{t'}] = 0$
  for $t' > t$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_22047

/-! ### 1. Score Measurability, $L^1$ Cauchy--Schwarz Bound, and Integrable Horizon Expansion -/

section ScoreIntegrability

variable {dX dU dXi dTheta : ℕ} {H : Type*}
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

/-- Pointwise measurability of `scoreVec` restricted to `Xi` on `B_eps(thetaStar)` via difference
quotients of `Real.log (f h · ξ)`. -/
lemma measurable_indicator_scoreVec
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ}
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (h : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.ball thetaStar eps) :
    Measurable (Xi.indicator fun ξ : EuclideanSpace ℝ (Fin dXi) ↦ scoreVec f h θ ξ) := by
  let Fk : ℕ → EuclideanSpace ℝ (Fin dXi) → EuclideanSpace ℝ (Fin dTheta) :=
    fun k ↦ Xi.indicator fun ξ ↦
      WithLp.toLp 2 fun i : Fin dTheta ↦
        ((k : ℝ) + 1) *
          (Real.log (f h (θ + ((1 : ℝ) / ((k : ℝ) + 1)) • EuclideanSpace.single i 1) ξ) -
            Real.log (f h θ ξ))
  have hFk_meas : ∀ k : ℕ, Measurable (Fk k) := by
    intro k
    refine Measurable.indicator ?_ hXi
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦ ?_)
    exact measurable_const.mul
      ((Real.measurable_log.comp (hf.1 h _)).sub (Real.measurable_log.comp (hf.1 h θ)))
  refine measurable_of_tendsto_metrizable hFk_meas (tendsto_pi_nhds.mpr fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Xi
  · simp only [Fk, Set.indicator_of_mem hξ]
    have h_diff_f : DifferentiableAt ℝ (fun θ' ↦ f h θ' ξ) θ :=
      ((hcont h ξ hξ).differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds hθ)
    have h_diff_log : DifferentiableAt ℝ (fun θ' ↦ Real.log (f h θ' ξ)) θ :=
      h_diff_f.log (hpos h ξ hξ θ hθ).ne'
    have h_idx : ∀ i : Fin dTheta, Tendsto (fun k : ℕ ↦
        ((k : ℝ) + 1) *
          (Real.log (f h (θ + ((1 : ℝ) / ((k : ℝ) + 1)) • EuclideanSpace.single i 1) ξ) -
            Real.log (f h θ ξ)))
        atTop (𝓝 ((scoreVec f h θ ξ).ofLp i)) := by
      intro i
      have h_line : HasDerivAt (fun t : ℝ ↦ θ + t • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add θ
      have h_line0 : θ + (0 : ℝ) • EuclideanSpace.single i 1 = θ := by simp
      have h_dir : HasDerivAt (fun t : ℝ ↦ Real.log (f h (θ + t • EuclideanSpace.single i 1) ξ))
          ⟪scoreVec f h θ ξ, EuclideanSpace.single i 1⟫ (0 : ℝ) := by
        have h1 := (h_line0 ▸ h_diff_log.hasGradientAt.hasFDerivAt).comp_hasDerivAt (0 : ℝ) h_line
        simpa only [Function.comp_def, zero_smul, add_zero, InnerProductSpace.toDual_apply_apply,
          scoreVec_def] using h1
      rw [hasDerivAt_iff_tendsto_slope_zero] at h_dir
      have h_step : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun k ↦ one_div_ne_zero (by positivity)⟩
      have h_comp_i := h_dir.comp h_step
      rw [EuclideanSpace.inner_single_right] at h_comp_i
      simp only [Function.comp_def, one_div, inv_inv, zero_smul, add_zero, smul_eq_mul, one_mul,
        starRingEnd_apply, star_trivial] at h_comp_i
      simpa only [one_div, zero_add] using h_comp_i
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr h_idx)
  · simp [Fk, Set.indicator_of_notMem hξ]

/-- `AEStronglyMeasurable` of `scoreVec f h θ` on `volume.restrict Xi`. -/
lemma aestronglyMeasurable_scoreVec_restrict
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ}
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (h : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.ball thetaStar eps) :
    AEStronglyMeasurable (fun ξ ↦ scoreVec f h θ ξ) (volume.restrict Xi) := by
  refine (measurable_indicator_scoreVec hXi hf hcont hpos h hθ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hXi] with ξ hξ
  exact Set.indicator_of_mem hξ _

/-- `AEStronglyMeasurable` of `ω ↦ scoreVec f (ω t).2 θ (ω t).1` under `paramProcessLaw`. -/
lemma aestronglyMeasurable_scoreVec_path [Fintype H] [DecidableEq H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ}
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (eta₁ : H) {θ : EuclideanSpace ℝ (Fin dTheta)}
    (hθ_Theta : θ ∈ Theta) (hθ : θ ∈ Metric.ball thetaStar eps)
    (t : ℕ) :
    let _ : MeasurableSpace H := ⊤
    AEStronglyMeasurable
      (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦ scoreVec f (ω t).2 θ (ω t).1)
      (paramProcessLaw Xi f hw eta₁ θ) := by
  let _ : MeasurableSpace H := ⊤
  have instMSC : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  let s_ind : H → EuclideanSpace ℝ (Fin dXi) → EuclideanSpace ℝ (Fin dTheta) :=
    fun h ↦ Xi.indicator fun ξ ↦ scoreVec f h θ ξ
  have hs_meas : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      ∑ h : H, if (ω t).2 = h then s_ind h (ω t).1 else 0 := by
    refine Finset.measurable_sum Finset.univ fun h _ ↦ Measurable.ite
      ((measurable_snd.comp (measurable_pi_apply t)) (measurableSet_singleton h))
      ((measurable_indicator_scoreVec hXi hf hcont hpos h hθ).comp
        (measurable_fst.comp (measurable_pi_apply t)))
      measurable_const
  refine hs_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_mem_Xi_paramProcessLaw hXi varpi hw hf hθ_Theta eta₁] with ω hω
  simp [s_ind, Set.indicator_of_mem (hω t)]

/-- Cauchy--Schwarz $L^1$ bound on a probability space: if $\int \|g\|^2\,\mathrm{d}\mu \le B$
with $0 \le B$, then $g$ is integrable and $\int \|g\|\,\mathrm{d}\mu \le \sqrt{B}$. -/
lemma integrable_and_integral_norm_le_sqrt_of_sq_le
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] {g : Ω → E}
    (hg_meas : AEStronglyMeasurable g μ)
    (hg_sq_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : (∫ ω, ‖g ω‖ ^ 2 ∂μ) ≤ B) :
    Integrable g μ ∧ (∫ ω, ‖g ω‖ ∂μ) ≤ Real.sqrt B := by
  have hmem2 : MemLp g 2 μ := (memLp_two_iff_integrable_sq_norm hg_meas).mpr hg_sq_int
  have hmem1 : MemLp g 1 μ := hmem2.mono_exponent one_le_two
  have hint1 : Integrable g μ := memLp_one_iff_integrable.mp hmem1
  refine ⟨hint1, ?_⟩
  have h1 : Integrable (fun ω ↦ ‖g ω‖ ^ 2 - (2 * Real.sqrt B) * ‖g ω‖) μ :=
    hg_sq_int.sub (hint1.norm.const_mul (2 * Real.sqrt B))
  have h_quad_nn : 0 ≤ ∫ ω, (‖g ω‖ - Real.sqrt B) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h_expand : ∫ ω, (‖g ω‖ - Real.sqrt B) ^ 2 ∂μ =
      (∫ ω, ‖g ω‖ ^ 2 ∂μ) - (2 * Real.sqrt B) * (∫ ω, ‖g ω‖ ∂μ) + B := by
    have heq : (fun ω ↦ (‖g ω‖ - Real.sqrt B) ^ 2) =
        fun ω ↦ (‖g ω‖ ^ 2 - (2 * Real.sqrt B) * ‖g ω‖) + B := by
      ext ω
      have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB₀
      linarith [show (‖g ω‖ - Real.sqrt B) ^ 2 =
        ‖g ω‖ ^ 2 - 2 * Real.sqrt B * ‖g ω‖ + Real.sqrt B ^ 2 by ring]
    rw [heq, integral_add h1 (integrable_const B),
      integral_sub hg_sq_int (hint1.norm.const_mul (2 * Real.sqrt B)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rcases eq_or_lt_of_le hB₀ with rfl | hBpos
  · have h_zero : (∫ ω, ‖g ω‖ ^ 2 ∂μ) = 0 :=
      le_antisymm hB (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae_zero : ∀ᵐ ω ∂μ, ‖g ω‖ = 0 := by
      have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ sq_nonneg _) hg_sq_int).mp h_zero
      filter_upwards [hae_sq] with ω hω
      exact sq_eq_zero_iff.mp hω
    rw [integral_congr_ae hae_zero, integral_zero, Real.sqrt_zero]
  · have h_sqrt_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
    have h_ineq : (2 * Real.sqrt B) * (∫ ω, ‖g ω‖ ∂μ) ≤ 2 * B := by linarith
    have h_mul : (2 * Real.sqrt B) * (∫ ω, ‖g ω‖ ∂μ) ≤ (2 * Real.sqrt B) * Real.sqrt B := by
      have hsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB₀
      linarith
    exact le_of_mul_le_mul_left h_mul (by positivity)

/-- The parametric process law $\mathbb{P}_\theta$ is a probability measure for $\theta \in \Theta$.
-/
lemma isProbabilityMeasure_paramProcessLaw [Fintype H] [DecidableEq H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))}
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (eta_init : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta) :
    let _ : MeasurableSpace H := ⊤
    IsProbabilityMeasure (paramProcessLaw Xi f hw eta_init θ) := by
  let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : IsMarkovKernel (contextKernel hw) := by
    rw [contextKernel_def]; infer_instance
  have hq_θ : IsCondDensity Xi (fun h ξ ↦ f h θ ξ) :=
    ⟨fun h ↦ hf.1 h θ, fun h ξ ↦ hf.2.1 h θ ξ, fun h ↦ hf.2.2 h θ hθ⟩
  have _ : ∀ idx : H × ℕ, IsProbabilityMeasure (condRandMeasure Xi (fun h ξ ↦ f h θ ξ) idx.1) :=
    fun idx ↦ isProbabilityMeasure_condRandMeasure hq_θ idx.1
  have _ : AEMeasurable (realizePath (dXi := dXi) (H := H))
      ((markovChainLaw (Measure.dirac eta_init) (contextKernel hw)).prod
        (Measure.infinitePi (fun idx : H × ℕ ↦ condRandMeasure Xi (fun h ξ ↦ f h θ ξ) idx.1))) :=
    measurable_realizePath.aemeasurable
  rw [paramProcessLaw_def, trueProcessLaw_def]
  infer_instance

/-- Extension of `integral_finiteHorizon_paramProcessLaw` from uniformly bounded functionals to
all measurable functionals integrable against the product density on $\Xi^{T+1}$. -/
lemma integrable_and_integral_finiteHorizon_paramProcessLaw
    [Fintype H] [DecidableEq H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {varpi : Matrix H H ℝ} (hw : IsMarkovTransition varpi)
    (eta_init : H) {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Theta)
    (T : ℕ) (Φ : (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → H) → E)
    (hΦ_meas : ∀ eta, Measurable fun xi ↦ Φ xi eta)
    (hΦ_int : ∀ eta : Fin (T + 1) → H,
      Integrable (fun xi ↦ (∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ xi eta)
        (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)) :
    let _ : MeasurableSpace H := ⊤
    Integrable
      (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2))
      (paramProcessLaw Xi f hw eta_init θ) ∧
    (∫ ω, Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)
      ∂(paramProcessLaw Xi f hw eta_init θ)) =
      ∑ eta : Fin (T + 1) → H,
        contextCylinderWeight varpi eta_init T eta •
          ∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ xi eta
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
  classical
  let _ : MeasurableSpace H := ⊤
  have instMSC : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  let μ := paramProcessLaw Xi f hw eta_init θ
  let Φ_R : ℕ → (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → H) → E :=
    fun R xi eta ↦ if ‖Φ xi eta‖ ≤ (R : ℝ) then Φ xi eta else 0
  have hΦR_meas : ∀ R eta, Measurable fun xi ↦ Φ_R R xi eta := fun R eta ↦
    Measurable.ite (measurableSet_Iic.preimage (hΦ_meas eta).norm) (hΦ_meas eta) measurable_const
  have hΦR_bdd : ∀ R : ℕ, ∃ B : ℝ, ∀ xi eta, (∀ s : Fin (T + 1), xi s ∈ Xi) → ‖Φ_R R xi eta‖ ≤ B :=
    fun R ↦ ⟨(R : ℝ), fun xi eta _ ↦ by
      dsimp only [Φ_R]; split_ifs with hle
      · exact hle
      · simp⟩
  have h_eval_meas : Measurable
      (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)) := by
    have heq : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)) =
        fun ω ↦ ∑ eta : Fin (T + 1) → H,
          if (fun i : Fin (T + 1) ↦ (ω i.1).2) = eta then
            Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) eta
          else 0 := by ext ω; simp
    rw [heq]
    refine Finset.measurable_sum _ fun eta _ ↦ Measurable.ite
      ((Measurable.of_eval fun i : Fin (T + 1) ↦
        measurable_snd.comp (measurable_pi_apply i.1)) (measurableSet_singleton eta))
      ((hΦ_meas eta).comp
        (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)))
      measurable_const
  let M_Φ : ℝ := ∑ eta : Fin (T + 1) → H,
    |contextCylinderWeight varpi eta_init T eta| *
      ∫ xi, ‖(∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ xi eta‖
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)
  have h_norm_R : ∀ R : ℕ,
      (∫ ω, ‖Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ ∂μ) ≤
        M_Φ := by
    intro R
    rw [integral_finiteHorizon_paramProcessLaw hXi hf hw eta_init hθ T
      (fun xi eta ↦ ‖Φ_R R xi eta‖) (fun eta ↦ (hΦR_meas R eta).norm)
      ⟨(R : ℝ), fun xi eta _ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        dsimp only [Φ_R]; split_ifs with hle
        · exact hle
        · simp⟩]
    refine Finset.sum_le_sum fun eta _ ↦ ?_
    rw [smul_eq_mul]
    have h_int_le :
        (∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) * ‖Φ_R R xi eta‖
          ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)) ≤
        ∫ xi, ‖(∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ xi eta‖
          ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun xi ↦ mul_nonneg (Finset.prod_nonneg fun t _ ↦ hf.2.1 _ _ _)
          (norm_nonneg _))
        (hΦ_int eta).norm
        (ae_of_all _ fun xi ↦ ?_)
      dsimp only
      have hprod_nn : 0 ≤ ∏ t : Fin (T + 1), f (eta t) θ (xi t) :=
        Finset.prod_nonneg fun t _ ↦ hf.2.1 _ _ _
      have h_inner : ‖Φ_R R xi eta‖ ≤ ‖Φ xi eta‖ := by
        dsimp only [Φ_R]; split_ifs
        · exact le_rfl
        · simp
      calc
        (∏ t : Fin (T + 1), f (eta t) θ (xi t)) * ‖Φ_R R xi eta‖
          ≤ (∏ t : Fin (T + 1), f (eta t) θ (xi t)) * ‖Φ xi eta‖ :=
            mul_le_mul_of_nonneg_left h_inner hprod_nn
        _ = ‖(∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ xi eta‖ := by
            rw [norm_smul, Real.norm_of_nonneg hprod_nn]
    calc
      contextCylinderWeight varpi eta_init T eta *
          ∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) * ‖Φ_R R xi eta‖ ∂_
        ≤ |contextCylinderWeight varpi eta_init T eta| *
            ∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) * ‖Φ_R R xi eta‖ ∂_ :=
          mul_le_mul_of_nonneg_right (le_abs_self _)
            (integral_nonneg fun xi ↦ mul_nonneg
              (Finset.prod_nonneg fun t _ ↦ hf.2.1 _ _ _) (norm_nonneg _))
      _ ≤ |contextCylinderWeight varpi eta_init T eta| *
            ∫ xi, ‖(∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ xi eta‖ ∂_ :=
          mul_le_mul_of_nonneg_left h_int_le (abs_nonneg _)
  have hprob_μ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_paramProcessLaw hf hw eta_init hθ
  have h_int_Φ : Integrable
      (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)) μ := by
    refine ⟨h_eval_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have h_mono : ∀ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H, Monotone fun R : ℕ ↦
        ‖Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ₑ := by
      intro ω R₁ R₂ hR
      dsimp only [Φ_R]; split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact absurd (h₁.trans (Nat.cast_le.mpr hR)) h₂
      · simp
      · exact le_rfl
    have h_meas_R : ∀ R : ℕ, Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        ‖Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ₑ := by
      intro R
      have heq : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
          ‖Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ₑ) =
          fun ω ↦ if ‖Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ ≤
            (R : ℝ) then
            ‖Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ₑ else 0 := by
        ext ω; dsimp only [Φ_R]; split_ifs <;> simp
      rw [heq]
      exact Measurable.ite (measurableSet_Iic.preimage h_eval_meas.norm) h_eval_meas.eNorm
        measurable_const
    have h_lim_R : ∀ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H, Tendsto (fun R : ℕ ↦
        ‖Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ₑ)
        atTop (𝓝 ‖Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ₑ) := by
      intro ω
      obtain ⟨R₀, hR₀⟩ := exists_nat_ge
        ‖Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖
      refine tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR ↦ ?_
      have hle : ‖Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ ≤
          (R : ℝ) := hR₀.trans (Nat.cast_le.mpr hR)
      simp [Φ_R, hle]
    have h_bdd_lint : ∀ R : ℕ,
        (∫⁻ ω, ‖Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ₑ ∂μ) ≤
          ENNReal.ofReal (max M_Φ 0) := by
      intro R
      have h_intR : Integrable
          (fun ω ↦ ‖Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖)
          μ := by
        have h_m : Measurable
            (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
              ‖Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖) := by
          have heq : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
              ‖Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖) =
              fun ω ↦ if ‖Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ ≤
                (R : ℝ) then
                ‖Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ else 0 := by
            ext ω; dsimp only [Φ_R]; split_ifs <;> simp
          rw [heq]
          exact Measurable.ite (measurableSet_Iic.preimage h_eval_meas.norm) h_eval_meas.norm
            measurable_const
        refine Integrable.of_bound h_m.aestronglyMeasurable (R : ℝ) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        dsimp only [Φ_R]; split_ifs with hle
        · exact hle
        · simp
      simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal h_intR (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((h_norm_R R).trans (le_max_left M_Φ 0))
    exact (le_of_tendsto'
      (lintegral_tendsto_of_tendsto_of_monotone
        (fun R ↦ (h_meas_R R).aemeasurable) (ae_of_all _ h_mono) (ae_of_all _ h_lim_R))
      h_bdd_lint).trans_lt ENNReal.ofReal_lt_top
  refine ⟨h_int_Φ, ?_⟩
  have h_lhs_tendsto : Tendsto (fun R : ℕ ↦
      ∫ ω, Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2) ∂μ)
      atTop
        (𝓝 (∫ ω, Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ ‖Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖)
      (fun R ↦ by
        have heq : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
            Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)) =
            fun ω ↦ if ‖Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ ≤
              (R : ℝ) then
              Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2) else 0 := rfl
        rw [heq]
        exact (Measurable.ite (measurableSet_Iic.preimage h_eval_meas.norm) h_eval_meas
          measurable_const).aestronglyMeasurable)
      h_int_Φ.norm
      (fun R ↦ ae_of_all _ fun ω ↦ by
        dsimp only [Φ_R]; split_ifs <;> simp)
      (ae_of_all _ fun ω ↦ by
        obtain ⟨R₀, hR₀⟩ := exists_nat_ge
          ‖Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖
        refine tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR ↦ ?_
        have hle : ‖Φ (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)‖ ≤
            (R : ℝ) := hR₀.trans (Nat.cast_le.mpr hR)
        simp [Φ_R, hle])
  have h_rhs_tendsto : Tendsto (fun R : ℕ ↦
      ∑ eta : Fin (T + 1) → H,
        contextCylinderWeight varpi eta_init T eta •
          ∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ_R R xi eta
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))
      atTop (𝓝 (∑ eta : Fin (T + 1) → H,
        contextCylinderWeight varpi eta_init T eta •
          ∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ xi eta
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))) := by
    have h_sum_lim : ∀ s : Finset (Fin (T + 1) → H),
        Tendsto (fun R : ℕ ↦ ∑ eta ∈ s,
          contextCylinderWeight varpi eta_init T eta •
            ∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ_R R xi eta
              ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))
        atTop (𝓝 (∑ eta ∈ s,
          contextCylinderWeight varpi eta_init T eta •
            ∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ xi eta
              ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        refine Tendsto.add (Tendsto.const_smul ?_ _) ih
        refine tendsto_integral_of_dominated_convergence
          (fun xi ↦ ‖(∏ t : Fin (T + 1), f (a t) θ (xi t)) • Φ xi a‖)
          (fun R ↦ ((Finset.measurable_prod _ fun t _ ↦
            (hf.1 (a t) θ).comp (measurable_pi_apply t)).smul (hΦR_meas R a)).aestronglyMeasurable)
          (hΦ_int a).norm
          (fun R ↦ ae_of_all _ fun xi ↦ by
            have hprod_nn : 0 ≤ ∏ t : Fin (T + 1), f (a t) θ (xi t) :=
              Finset.prod_nonneg fun t _ ↦ hf.2.1 _ _ _
            have h_inner : ‖Φ_R R xi a‖ ≤ ‖Φ xi a‖ := by
              dsimp only [Φ_R]; split_ifs
              · exact le_rfl
              · simp
            calc
              ‖(∏ t : Fin (T + 1), f (a t) θ (xi t)) • Φ_R R xi a‖
                = (∏ t : Fin (T + 1), f (a t) θ (xi t)) * ‖Φ_R R xi a‖ := by
                  rw [norm_smul, Real.norm_of_nonneg hprod_nn]
              _ ≤ (∏ t : Fin (T + 1), f (a t) θ (xi t)) * ‖Φ xi a‖ :=
                  mul_le_mul_of_nonneg_left h_inner hprod_nn
              _ = ‖(∏ t : Fin (T + 1), f (a t) θ (xi t)) • Φ xi a‖ := by
                  rw [norm_smul, Real.norm_of_nonneg hprod_nn])
          (ae_of_all _ fun xi ↦ by
            obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖Φ xi a‖
            refine tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR ↦ ?_
            have hle : ‖Φ xi a‖ ≤ (R : ℝ) := hR₀.trans (Nat.cast_le.mpr hR)
            simp [Φ_R, hle])
    exact h_sum_lim Finset.univ
  have h_eq_R : (fun R : ℕ ↦
      ∫ ω, Φ_R R (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2) ∂μ) =
      fun R : ℕ ↦ ∑ eta : Fin (T + 1) → H,
        contextCylinderWeight varpi eta_init T eta •
          ∫ xi, (∏ t : Fin (T + 1), f (eta t) θ (xi t)) • Φ_R R xi eta
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) :=
    funext fun R ↦ integral_finiteHorizon_paramProcessLaw hXi hf hw eta_init hθ T
      (Φ_R R) (hΦR_meas R) (hΦR_bdd R)
  rw [h_eq_R] at h_lhs_tendsto
  exact tendsto_nhds_unique h_lhs_tendsto h_rhs_tendsto

/-- Product-function integrability on `Measure.pi (fun _ : Fin m ↦ volume.restrict Xi)`. -/
private lemma integrable_fintype_prod_volume_restrict :
    ∀ {m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin dXi) → ℝ),
      (∀ i, Integrable (g i) (volume.restrict Xi)) →
      Integrable (fun xi : Fin m → EuclideanSpace ℝ (Fin dXi) ↦ ∏ i : Fin m, g i (xi i))
        (Measure.pi fun _ : Fin m ↦ volume.restrict Xi)
  | 0, _, _ => by simp
  | m + 1, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ volume.restrict Xi) 0
    rw [← hmp.symm.integrable_comp_emb e.symm.measurableEmbedding]
    have h_split : (fun p : EuclideanSpace ℝ (Fin dXi) × (Fin m → EuclideanSpace ℝ (Fin dXi)) ↦
        ∏ i : Fin (m + 1), g i (e.symm p i)) =
        fun p ↦ g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
      ext p; rw [Fin.prod_univ_succ]; simp [e]
    dsimp only [Function.comp_def]
    rw [h_split]
    exact (hg 0).mul_prod
      (integrable_fintype_prod_volume_restrict (fun j ↦ g j.succ) (fun j ↦ hg j.succ))

/-- Product of unit-integral densities on `Measure.pi (fun _ : Fin m ↦ volume.restrict Xi)`
integrates to `1`. -/
private lemma integral_fintype_prod_volume_restrict_eq_one :
    ∀ {m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin dXi) → ℝ),
      (∀ i, ∫ x in Xi, g i x = 1) →
      (∫ xi : Fin m → EuclideanSpace ℝ (Fin dXi), ∏ i : Fin m, g i (xi i)
        ∂(Measure.pi fun _ : Fin m ↦ volume.restrict Xi)) = 1
  | 0, _, _ => by
    rw [Measure.pi_of_empty]
    simp
  | m + 1, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin dXi)) 0
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ volume.restrict Xi) 0
    rw [← hmp.symm.integral_comp'
      (fun xi : Fin (m + 1) → EuclideanSpace ℝ (Fin dXi) ↦ ∏ i : Fin (m + 1), g i (xi i))]
    have h_split : (fun p : EuclideanSpace ℝ (Fin dXi) × (Fin m → EuclideanSpace ℝ (Fin dXi)) ↦
        ∏ i : Fin (m + 1), g i (e.symm p i)) =
        fun p ↦ g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
      ext p; rw [Fin.prod_univ_succ]; simp [e]
    rw [h_split, integral_prod_mul (g 0) (fun q : Fin m → EuclideanSpace ℝ (Fin dXi) ↦
        ∏ j : Fin m, g j.succ (q j)), hg 0,
      integral_fintype_prod_volume_restrict_eq_one (fun j ↦ g j.succ) (fun j ↦ hg j.succ),
      mul_one]

/-- Almost-sure coordinate membership in `Xi` under
`Measure.pi (fun _ : Fin m ↦ volume.restrict Xi)`. -/
private lemma ae_mem_Xi_pi_volume_restrict (hXi : MeasurableSet Xi) (m : ℕ) :
    ∀ᵐ xi ∂(Measure.pi fun _ : Fin m ↦ volume.restrict Xi), ∀ s : Fin m, xi s ∈ Xi := by
  classical
  rw [ae_all_iff]
  intro s
  rw [ae_iff]
  let S : Fin m → Set (EuclideanSpace ℝ (Fin dXi)) := fun r ↦ if r = s then Xiᶜ else Set.univ
  have h_eq_pi : {xi : Fin m → EuclideanSpace ℝ (Fin dXi) | ¬ xi s ∈ Xi} = Set.univ.pi S := by
    ext xi
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, S]
    constructor
    · intro hs r
      by_cases hrs : r = s
      · subst hrs; simp [hs]
      · simp [hrs]
    · intro hall
      simpa using hall s
  rw [h_eq_pi, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ s)
    (by simp [S, Measure.restrict_apply hXi.compl])

/-- $L^2$-integrability and uniform second-moment bound for the score process
$\|s(\xi_s \mid \eta_s, \theta)\|_2^2$ under $\mathbb{P}_\theta$ for $\theta \in
\overline{B}_{\epsilon/2}(\theta^*)$, derived directly from Assumption 4.2(ii). -/
lemma score_sq_integrable_and_le_of_dom [Fintype H] [DecidableEq H]
    {Xi : Set (EuclideanSpace ℝ (Fin dXi))} (hXi : MeasurableSet Xi)
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ}
    (heps : 0 < eps) (hball : Metric.ball thetaStar eps ⊆ Theta)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    {g : H → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hg_int : ∀ h, IntegrableOn (g h) Xi volume)
    (hg_le : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
      ‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ ≤ g h ξ)
    (eta₁ : H) {θ : EuclideanSpace ℝ (Fin dTheta)}
    (hθ_cb : θ ∈ Metric.closedBall thetaStar (eps / 2)) (s : ℕ) :
    let _ : MeasurableSpace H := ⊤
    let B : ℝ := ∑ h : H, ∫ ξ in Xi, g h ξ
    0 ≤ B ∧
      Integrable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        ‖scoreVec f (ω s).2 θ (ω s).1‖ ^ 2)
        (paramProcessLaw Xi f hw eta₁ θ) ∧
      (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        ‖scoreVec f (ω s).2 θ (ω s).1‖ ^ 2
        ∂(paramProcessLaw Xi f hw eta₁ θ)) ≤ B := by
  classical
  let _ : MeasurableSpace H := ⊤
  set B : ℝ := ∑ h : H, ∫ ξ in Xi, g h ξ
  have hθ_ball : θ ∈ Metric.ball thetaStar eps :=
    Metric.closedBall_subset_ball (half_lt_self heps) hθ_cb
  have hθ_Theta : θ ∈ Theta := hball hθ_ball
  have hg_nonneg : ∀ h, ∀ ξ ∈ Xi, 0 ≤ g h ξ := fun h ξ hξ ↦
    le_trans (mul_nonneg (sq_nonneg _) (hf.2.1 h θ ξ)) (hg_le h ξ hξ θ hθ_cb)
  have hint_g_nonneg : ∀ h : H, 0 ≤ ∫ ξ in Xi, g h ξ := fun h ↦
    setIntegral_nonneg hXi (hg_nonneg h)
  have hB₀ : 0 ≤ B := Finset.sum_nonneg fun h _ ↦ hint_g_nonneg h
  let s_fin : Fin (s + 1) := ⟨s, Nat.lt_succ_self s⟩
  let Φ : (Fin (s + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (s + 1) → H) → ℝ :=
    fun xi eta ↦ if ∀ r : Fin (s + 1), xi r ∈ Xi then
      ‖scoreVec f (eta s_fin) θ (xi s_fin)‖ ^ 2 else 0
  have hΦ_meas : ∀ eta, Measurable fun xi ↦ Φ xi eta := by
    intro eta
    have h_set_m : MeasurableSet {xi : Fin (s + 1) → EuclideanSpace ℝ (Fin dXi) |
        ∀ r : Fin (s + 1), xi r ∈ Xi} := by
      have heq : {xi : Fin (s + 1) → EuclideanSpace ℝ (Fin dXi) |
          ∀ r : Fin (s + 1), xi r ∈ Xi} =
          ⋂ r : Fin (s + 1), (fun xi ↦ xi r) ⁻¹' Xi := by ext xi; simp
      rw [heq]
      exact MeasurableSet.iInter fun r ↦ hXi.preimage (measurable_pi_apply r)
    have h_ind_m : Measurable fun xi : Fin (s + 1) → EuclideanSpace ℝ (Fin dXi) ↦
        ‖(Xi.indicator fun y ↦ scoreVec f (eta s_fin) θ y) (xi s_fin)‖ ^ 2 :=
      (((measurable_indicator_scoreVec hXi hf hcont hpos (eta s_fin) hθ_ball).comp
        (measurable_pi_apply s_fin)).norm).pow_const 2
    have h_eq : (fun xi ↦ Φ xi eta) = fun xi ↦ if ∀ r : Fin (s + 1), xi r ∈ Xi then
        ‖(Xi.indicator fun y ↦ scoreVec f (eta s_fin) θ y) (xi s_fin)‖ ^ 2 else 0 := by
      ext xi
      dsimp only [Φ]
      split_ifs with hall
      · rw [Set.indicator_of_mem (hall s_fin)]
      · rfl
    rw [h_eq]
    exact Measurable.ite h_set_m h_ind_m measurable_const
  let μ_pi := Measure.pi fun _ : Fin (s + 1) ↦ volume.restrict Xi
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ EuclideanSpace ℝ (Fin dXi)) s_fin
  have hemp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (s + 1) ↦ volume.restrict Xi) s_fin
  have hae_pi : ∀ᵐ xi ∂μ_pi, ∀ r : Fin (s + 1), xi r ∈ Xi :=
    ae_mem_Xi_pi_volume_restrict hXi (s + 1)
  have hΦ_int_and_le : ∀ eta : Fin (s + 1) → H,
      Integrable (fun xi ↦ (∏ t : Fin (s + 1), f (eta t) θ (xi t)) • Φ xi eta) μ_pi ∧
      (∫ xi, (∏ t : Fin (s + 1), f (eta t) θ (xi t)) • Φ xi eta ∂μ_pi) ≤ B := by
    intro eta
    let g₁ : EuclideanSpace ℝ (Fin dXi) → ℝ :=
      fun y ↦ f (eta s_fin) θ y * ‖scoreVec f (eta s_fin) θ y‖ ^ 2
    let g₂ : (Fin s → EuclideanSpace ℝ (Fin dXi)) → ℝ :=
      fun z ↦ ∏ j : Fin s, f (eta (s_fin.succAbove j)) θ (z j)
    let Ψ : EuclideanSpace ℝ (Fin dXi) × (Fin s → EuclideanSpace ℝ (Fin dXi)) → ℝ :=
      fun p ↦ g₁ p.1 * g₂ p.2
    have hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict Xi) := by
      have hs_m := aestronglyMeasurable_scoreVec_restrict hXi hf hcont hpos (eta s_fin) hθ_ball
      exact (hf.1 (eta s_fin) θ).aestronglyMeasurable.mul (hs_m.norm.pow 2)
    have hg₁_int : Integrable g₁ (volume.restrict Xi) := by
      refine (hg_int (eta s_fin)).mono' hg₁_meas ?_
      filter_upwards [ae_restrict_mem hXi] with y hy
      dsimp only [g₁]
      rw [Real.norm_of_nonneg (mul_nonneg (hf.2.1 _ _ _) (sq_nonneg _)), mul_comm]
      exact hg_le (eta s_fin) y hy θ hθ_cb
    have hg₁_le : (∫ y in Xi, g₁ y) ≤ ∫ y in Xi, g (eta s_fin) y := by
      refine integral_mono_ae hg₁_int (hg_int (eta s_fin)) ?_
      filter_upwards [ae_restrict_mem hXi] with y hy
      dsimp only [g₁]
      rw [mul_comm]
      exact hg_le (eta s_fin) y hy θ hθ_cb
    have hg₂_int : Integrable g₂ (Measure.pi fun _ : Fin s ↦ volume.restrict Xi) :=
      integrable_fintype_prod_volume_restrict (fun j y ↦ f (eta (s_fin.succAbove j)) θ y)
        fun j ↦ integrable_of_integral_eq_one (hf.2.2 (eta (s_fin.succAbove j)) θ hθ_Theta)
    have hg₂_eq_one : (∫ z, g₂ z ∂(Measure.pi fun _ : Fin s ↦ volume.restrict Xi)) = 1 :=
      integral_fintype_prod_volume_restrict_eq_one (fun j y ↦ f (eta (s_fin.succAbove j)) θ y)
        fun j ↦ hf.2.2 (eta (s_fin.succAbove j)) θ hθ_Theta
    have hΨ_int : Integrable Ψ
        ((volume.restrict Xi).prod (Measure.pi fun _ : Fin s ↦ volume.restrict Xi)) :=
      hg₁_int.mul_prod hg₂_int
    have hcomp_int : Integrable (fun xi ↦ Ψ (e xi)) μ_pi :=
      (hemp.integrable_comp_emb e.measurableEmbedding).mpr hΨ_int
    have hae_eq : (fun xi ↦ Ψ (e xi)) =ᵐ[μ_pi]
        fun xi ↦ (∏ t : Fin (s + 1), f (eta t) θ (xi t)) • Φ xi eta := by
      filter_upwards [hae_pi] with xi hxi
      have he_eq : e xi = (xi s_fin, fun j : Fin s ↦ xi (s_fin.succAbove j)) := rfl
      dsimp only [Ψ, g₁, g₂, Φ]
      rw [he_eq]
      simp only [hxi, forall_const, ↓reduceIte, smul_eq_mul,
        s_fin.prod_univ_succAbove (fun t ↦ f (eta t) θ (xi t))]
      ring
    have h_int_Φ_eta :
        Integrable (fun xi ↦ (∏ t : Fin (s + 1), f (eta t) θ (xi t)) • Φ xi eta) μ_pi :=
      hcomp_int.congr hae_eq
    have h_val_eq : (∫ xi, (∏ t : Fin (s + 1), f (eta t) θ (xi t)) • Φ xi eta ∂μ_pi) =
        ∫ y in Xi, g₁ y := by
      rw [← integral_congr_ae hae_eq, hemp.integral_comp' Ψ]
      dsimp only [Ψ]
      rw [integral_prod_mul, hg₂_eq_one, mul_one]
    refine ⟨h_int_Φ_eta, ?_⟩
    rw [h_val_eq]
    exact hg₁_le.trans (Finset.single_le_sum (fun h _ ↦ hint_g_nonneg h) (Finset.mem_univ _))
  have h_exp := integrable_and_integral_finiteHorizon_paramProcessLaw hXi hf hw eta₁ hθ_Theta s
    Φ hΦ_meas (fun eta ↦ (hΦ_int_and_le eta).1)
  have hae_law : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      Φ (fun i : Fin (s + 1) ↦ (ω i.1).1) (fun i : Fin (s + 1) ↦ (ω i.1).2)) =ᵐ[
        paramProcessLaw Xi f hw eta₁ θ]
      fun ω ↦ ‖scoreVec f (ω s).2 θ (ω s).1‖ ^ 2 := by
    filter_upwards [ae_mem_Xi_paramProcessLaw hXi varpi hw hf hθ_Theta eta₁] with ω hω
    have hall : ∀ r : Fin (s + 1), (ω r.1).1 ∈ Xi := fun r ↦ hω r.1
    dsimp only [Φ, s_fin]
    simp only [hall, forall_const, ↓reduceIte]
  have h_score_int : Integrable (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      ‖scoreVec f (ω s).2 θ (ω s).1‖ ^ 2) (paramProcessLaw Xi f hw eta₁ θ) :=
    h_exp.1.congr hae_law
  have h_weights_sum : (∑ eta : Fin (s + 1) → H, contextCylinderWeight varpi eta₁ s eta) = 1 := by
    have hprob := isProbabilityMeasure_paramProcessLaw hf hw eta₁ hθ_Theta
    have h1 := integral_finiteHorizon_paramProcessLaw hXi hf hw eta₁ hθ_Theta s
      (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const) ⟨1, fun _ _ _ ↦ by simp⟩
    have hlhs : (∫ _ : ℕ → EuclideanSpace ℝ (Fin dXi) × H, (1 : ℝ)
        ∂(paramProcessLaw Xi f hw eta₁ θ)) = 1 := by simp
    rw [hlhs] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun eta _ ↦ ?_
    simp only [smul_eq_mul, mul_one]
    rw [integral_fintype_prod_volume_restrict_eq_one (fun t y ↦ f (eta t) θ y)
      fun t ↦ hf.2.2 (eta t) θ hθ_Theta, mul_one]
  have h_weights_nn : ∀ eta : Fin (s + 1) → H, 0 ≤ contextCylinderWeight varpi eta₁ s eta := by
    intro eta
    rw [contextCylinderWeight_def]
    split_ifs
    · exact Finset.prod_nonneg fun t _ ↦ hw.1 _ _
    · exact le_rfl
  refine ⟨hB₀, h_score_int, ?_⟩
  rw [← integral_congr_ae hae_law, h_exp.2]
  calc
    ∑ eta : Fin (s + 1) → H, contextCylinderWeight varpi eta₁ s eta •
        ∫ xi, (∏ t : Fin (s + 1), f (eta t) θ (xi t)) • Φ xi eta ∂μ_pi
      ≤ ∑ eta : Fin (s + 1) → H, contextCylinderWeight varpi eta₁ s eta * B := by
        refine Finset.sum_le_sum fun eta _ ↦ ?_
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hΦ_int_and_le eta).2 (h_weights_nn eta)
    _ = (∑ eta : Fin (s + 1) → H, contextCylinderWeight varpi eta₁ s eta) * B := by
        rw [Finset.sum_mul]
    _ = B := by rw [h_weights_sum, one_mul]

end ScoreIntegrability

/-! ### 2. Closed-Loop Measurability and Martingale Score Orthogonality -/

section MartingaleScoreOrthogonality

variable {dX dU dXi dTheta : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
  {X : Set (EuclideanSpace ℝ (Fin dX))}
  {U : Set (EuclideanSpace ℝ (Fin dU))}
  {Xi : Set (EuclideanSpace ℝ (Fin dXi))}

/-- Joint measurability of `nextState` in `(x, u, ξ)`. -/
private lemma measurable_nextState_triple
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi) :
    Measurable fun p : (X × U) × EuclideanSpace ℝ (Fin dXi) ↦
      (nextState (Xi := Xi) F hF p.1.1 p.1.2 p.2).1 := by
  classical
  have h_eq : (fun p : (X × U) × EuclideanSpace ℝ (Fin dXi) ↦
      (nextState (Xi := Xi) F hF p.1.1 p.1.2 p.2).1) =
      fun p ↦ if p.2 ∈ Xi then F p.1.1.1 p.1.2.1 p.2 else p.1.1.1 := by
    funext p
    by_cases hp : p.2 ∈ Xi
    · simp only [nextState_def, hp, ↓reduceDIte, ↓reduceIte]
    · simp only [nextState_def, hp, ↓reduceDIte, ↓reduceIte]
  rw [h_eq]
  exact Measurable.ite (hXi.preimage measurable_snd)
    (hF_joint.comp ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))

omit [Fintype H] [DecidableEq H] in
/-- Measurability of finite-horizon closed-loop state coordinates on $\Xi^T$. -/
lemma measurable_finiteClosedLoopState
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    (x₁ : X) {T : ℕ} (eta : Fin T → H) :
    ∀ (t : ℕ) (ht : t ≤ T),
      Measurable fun xi : Fin T → EuclideanSpace ℝ (Fin dXi) ↦
        (finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta t ht).1
  | 0, _ => by
    simp only [finiteClosedLoopState_zero]
    exact measurable_const
  | t + 1, ht => by
    have ht' : t < T := Nat.lt_of_succ_le ht
    have ih := measurable_finiteClosedLoopState F hF hF_joint hXi pi hpi_meas x₁ eta t ht'.le
    have h_sub : Measurable fun xi : Fin T → EuclideanSpace ℝ (Fin dXi) ↦
        finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta t ht'.le :=
      ih.subtype_mk
    have h_act : Measurable fun xi : Fin T → EuclideanSpace ℝ (Fin dXi) ↦
        pi (finiteClosedLoopState (Xi := Xi) F hF pi x₁ xi eta t ht'.le) (eta ⟨t, ht'⟩) :=
      ((hpi_meas (eta ⟨t, ht'⟩)).comp h_sub).subtype_mk
    simp only [finiteClosedLoopState_succ]
    exact (measurable_nextState_triple F hF hF_joint hXi).comp
      ((h_sub.prodMk h_act).prodMk (measurable_pi_apply ⟨t, ht'⟩))

omit [Fintype H] [DecidableEq H] in
/-- Measurability of the closed-loop state at stage `t` on path space. -/
lemma measurable_closedLoopState_path [Finite H]
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (pi : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (pi x h).1))
    (x₁ : X) :
    let _ : MeasurableSpace H := ⊤
    ∀ t : ℕ, Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      (closedLoopState (Xi := Xi) F hF pi x₁ ω t).1
  | 0 => by
    simp only [closedLoopState_zero]
    exact measurable_const
  | t + 1 => by
    have : Fintype H := Fintype.ofFinite H
    classical
    let _ : MeasurableSpace H := ⊤
    have ih := measurable_closedLoopState_path F hF hF_joint hXi pi hpi_meas x₁ t
    have h_sub : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        closedLoopState (Xi := Xi) F hF pi x₁ ω t :=
      ih.subtype_mk
    have h_act : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        pi (closedLoopState (Xi := Xi) F hF pi x₁ ω t) (ω t).2 := by
      have heq : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
          (pi (closedLoopState (Xi := Xi) F hF pi x₁ ω t) (ω t).2).1) =
          fun ω ↦ ∑ h : H, if (ω t).2 = h then
            (pi (closedLoopState (Xi := Xi) F hF pi x₁ ω t) h).1 else 0 := by ext ω; simp
      refine Measurable.subtype_mk ?_
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun h _ ↦ Measurable.ite
        ((measurable_snd.comp (measurable_pi_apply t)) (measurableSet_singleton h))
        ((hpi_meas h).comp h_sub)
        measurable_const
    simp only [closedLoopState_succ]
    exact (measurable_nextState_triple F hF hF_joint hXi).comp
      ((h_sub.prodMk h_act).prodMk (measurable_fst.comp (measurable_pi_apply t)))

omit [Fintype H] [DecidableEq H] in
/-- Finite-horizon closed-loop state at stage $k \le t'$ does not depend on coordinate $t'$. -/
private lemma finiteClosedLoopState_insertNth_eq_of_le
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (pi : X → H → U) (x₁ : X) {T : ℕ} (t' : Fin (T + 1))
    (y : EuclideanSpace ℝ (Fin dXi)) (z : Fin T → EuclideanSpace ℝ (Fin dXi))
    (eta : Fin (T + 1) → H) :
    ∀ (k : ℕ) (hk : k ≤ t'.1),
      finiteClosedLoopState (Xi := Xi) F hF pi x₁
        (@Fin.insertNth _ (fun _ ↦ EuclideanSpace ℝ (Fin dXi)) t' y z) eta k
        (hk.trans t'.2.le) =
      finiteClosedLoopState (Xi := Xi) F hF pi x₁
        (@Fin.insertNth _ (fun _ ↦ EuclideanSpace ℝ (Fin dXi)) t' 0 z) eta k
        (hk.trans t'.2.le)
  | 0, _ => rfl
  | k + 1, hk => by
    have hk_lt : k < t'.1 := Nat.lt_of_succ_le hk
    have hne : (⟨k, Nat.lt_of_succ_le (hk.trans t'.2.le)⟩ : Fin (T + 1)) ≠ t' := by
      intro h; simp [Fin.ext_iff] at h; omega
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
    simp only [finiteClosedLoopState_succ]
    rw [finiteClosedLoopState_insertNth_eq_of_le F hF pi x₁ t' y z eta k hk_lt.le]
    have h_xi_eq :
        (@Fin.insertNth _ (fun _ ↦ EuclideanSpace ℝ (Fin dXi)) t' y z)
          ⟨k, Nat.lt_of_succ_le (hk.trans t'.2.le)⟩ =
        (@Fin.insertNth _ (fun _ ↦ EuclideanSpace ℝ (Fin dXi)) t' 0 z)
          ⟨k, Nat.lt_of_succ_le (hk.trans t'.2.le)⟩ := by
      rw [← hr,
        @Fin.insertNth_apply_succAbove _ (fun _ ↦ EuclideanSpace ℝ (Fin dXi)) t' y z r,
        @Fin.insertNth_apply_succAbove _ (fun _ ↦ EuclideanSpace ℝ (Fin dXi)) t' 0 z r]
    rw [h_xi_eq]

/-- Martingale score orthogonality: for $t < t'$,
$\mathbb{E}_{\mathbb{P}_\theta}[\gamma^t \boldsymbol{c}_t s(\xi_{t'} \mid \eta_{t'}, \theta)] = 0$.
-/
lemma integral_stageCost_mul_scoreVec_eq_zero_of_lt
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (piStar : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (piStar x h).1))
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ}
    (heps : 0 < eps) (hball : Metric.ball thetaStar eps ⊆ Theta)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (hdom : ∃ g : H → EuclideanSpace ℝ (Fin dXi) → ℝ,
      (∀ h, IntegrableOn (g h) Xi volume) ∧
      ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
        ‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ ≤ g h ξ)
    (x₁ : X) (eta₁ : H)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ : θ ∈ Metric.ball thetaStar (eps / 2))
    (T : ℕ) (t t' : Fin (T + 1)) (htt' : t < t') :
    let _ : MeasurableSpace H := ⊤
    ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
      (γ ^ t.1 *
        let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t.1
        c xt.1 (piStar xt (ω t.1).2).1 (ω t.1).1) •
        scoreVec f (ω t'.1).2 θ (ω t'.1).1
      ∂(paramProcessLaw Xi f hw eta₁ θ) = 0 := by
  classical
  let _ : MeasurableSpace H := ⊤
  have hθ_cb : θ ∈ Metric.closedBall thetaStar (eps / 2) := Metric.ball_subset_closedBall hθ
  have hθ_ball : θ ∈ Metric.ball thetaStar eps :=
    Metric.ball_subset_ball (half_le_self heps.le) hθ
  obtain ⟨D₁, hD₁_int, hD₁_le⟩ :=
    exists_grad_density_dom_closedBall_half hf heps hball hcont hpos hdom
  have hae_pi : ∀ᵐ xi ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi),
      ∀ s : Fin (T + 1), xi s ∈ Xi := ae_mem_Xi_pi_volume_restrict hXi (T + 1)
  let Φ : (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → H) →
      EuclideanSpace ℝ (Fin dTheta) :=
    fun xi eta ↦
      (γ ^ t.1 *
        let xt := finiteClosedLoopState (Xi := Xi) F hF piStar x₁ xi eta t.1 t.2.le
        c xt.1 (piStar xt (eta t)).1 (xi t)) •
        scoreVec f (eta t') θ (xi t')
  have h_prod_int : ∀ eta : Fin (T + 1) → H,
      Integrable (fun xi ↦ (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ xi eta)
        (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
    intro eta
    have h_xt_m := measurable_finiteClosedLoopState F hF hF_joint hXi piStar hpi_meas x₁ eta
      t.1 t.2.le
    have h_c_m : Measurable fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
        γ ^ t.1 *
          let xt := finiteClosedLoopState (Xi := Xi) F hF piStar x₁ xi eta t.1 t.2.le
          c xt.1 (piStar xt (eta t)).1 (xi t) :=
      measurable_const.mul (hc_joint.comp
        (h_xt_m.prodMk (((hpi_meas (eta t)).comp h_xt_m.subtype_mk).prodMk
          (measurable_pi_apply t))))
    have h_s_m : AEStronglyMeasurable
        (fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦ scoreVec f (eta t') θ (xi t'))
        (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
      refine ((measurable_indicator_scoreVec hXi hf hcont hpos
        (eta t') hθ_ball).comp (measurable_pi_apply t')).aestronglyMeasurable.congr ?_
      filter_upwards [hae_pi] with xi hxi
      simp [Set.indicator_of_mem (hxi t')]
    have h_dom : Integrable
        (fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
          (γ ^ t.1 * max C 0) *
            ∏ s : Fin (T + 1), (if s = t' then D₁ (xi s) else f (eta s) θ (xi s)))
        (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
      refine Integrable.const_mul
        (integrable_fintype_prod_volume_restrict
          (fun s y ↦ if s = t' then D₁ y else f (eta s) θ y) fun s ↦ ?_) _
      by_cases hs : s = t'
      · subst hs; simp only [↓reduceIte]; exact hD₁_int
      · simp only [hs, ↓reduceIte]
        exact integrable_of_integral_eq_one (hf.2.2 (eta s) θ (hball hθ_ball))
    have h_fprod_m : Measurable
        (fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
          ∏ s : Fin (T + 1), f (eta s) θ (xi s)) :=
      Finset.measurable_prod Finset.univ fun s _ ↦
        (hf.1 (eta s) θ).comp (measurable_pi_apply s)
    have h_lhs_meas : AEStronglyMeasurable
        (fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
          (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ xi eta)
        (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) :=
      h_fprod_m.aestronglyMeasurable.smul (h_c_m.aestronglyMeasurable.smul h_s_m)
    refine h_dom.mono' h_lhs_meas ?_
    filter_upwards [hae_pi] with xi hxi
    dsimp only [Φ]
    have hprod_nn : 0 ≤ ∏ s : Fin (T + 1), f (eta s) θ (xi s) :=
      Finset.prod_nonneg fun s _ ↦ hf.2.1 _ _ _
    have h_c_le : |γ ^ t.1 *
        let xt := finiteClosedLoopState (Xi := Xi) F hF piStar x₁ xi eta t.1 t.2.le
        c xt.1 (piStar xt (eta t)).1 (xi t)| ≤ γ ^ t.1 * max C 0 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t.1)]
      exact mul_le_mul_of_nonneg_left
        ((hC _ (Subtype.property _) _ (Subtype.property _) _ (hxi t)).trans (le_max_left C 0))
        (pow_nonneg hγ₀ t.1)
    have h_f_s_le : f (eta t') θ (xi t') * ‖scoreVec f (eta t') θ (xi t')‖ ≤ D₁ (xi t') := by
      have h1 : ‖f (eta t') θ (xi t') • scoreVec f (eta t') θ (xi t')‖ =
          f (eta t') θ (xi t') * ‖scoreVec f (eta t') θ (xi t')‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hf.2.1 _ _ _)]
      rw [← h1, ← gradient_log_density_eq hcont hpos (eta t') (hxi t') hθ_ball]
      exact hD₁_le (eta t') (xi t') (hxi t') θ hθ_cb
    rw [norm_smul, Real.norm_of_nonneg hprod_nn, norm_smul, Real.norm_eq_abs]
    set c_val : ℝ :=
      let xt := finiteClosedLoopState (Xi := Xi) F hF piStar x₁ xi eta t.1 t.2.le
      c xt.1 (piStar xt (eta t)).1 (xi t)
    calc
      (∏ s : Fin (T + 1), f (eta s) θ (xi s)) *
          (|γ ^ t.1 * c_val| * ‖scoreVec f (eta t') θ (xi t')‖)
        = |γ ^ t.1 * c_val| *
            ((∏ s ∈ Finset.univ.erase t', f (eta s) θ (xi s)) *
              (f (eta t') θ (xi t') * ‖scoreVec f (eta t') θ (xi t')‖)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t')]
            ring
      _ ≤ (γ ^ t.1 * max C 0) *
            ((∏ s ∈ Finset.univ.erase t', f (eta s) θ (xi s)) * D₁ (xi t')) :=
            mul_le_mul h_c_le
              (mul_le_mul_of_nonneg_left h_f_s_le
                (Finset.prod_nonneg fun s _ ↦ hf.2.1 _ _ _))
              (mul_nonneg (Finset.prod_nonneg fun s _ ↦ hf.2.1 _ _ _)
                (mul_nonneg (hf.2.1 _ _ _) (norm_nonneg _)))
              (mul_nonneg (pow_nonneg hγ₀ t.1) (le_max_right C 0))
      _ = (γ ^ t.1 * max C 0) *
            ∏ s : Fin (T + 1), (if s = t' then D₁ (xi s) else f (eta s) θ (xi s)) := by
            congr 1
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t')]
            simp only [↓reduceIte, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun s hs ↦ ?_
            simp only [Finset.ne_of_mem_erase hs, ↓reduceIte]
  let Φ' : (Fin (T + 1) → EuclideanSpace ℝ (Fin dXi)) → (Fin (T + 1) → H) →
      EuclideanSpace ℝ (Fin dTheta) :=
    fun xi eta ↦ if (∀ s : Fin (T + 1), xi s ∈ Xi) then Φ xi eta else 0
  have hΦ'_meas : ∀ eta, Measurable fun xi ↦ Φ' xi eta := by
    intro eta
    have h_xt_m := measurable_finiteClosedLoopState F hF hF_joint hXi piStar hpi_meas x₁ eta
      t.1 t.2.le
    have h_c_m : Measurable fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
        γ ^ t.1 *
          let xt := finiteClosedLoopState (Xi := Xi) F hF piStar x₁ xi eta t.1 t.2.le
          c xt.1 (piStar xt (eta t)).1 (xi t) :=
      measurable_const.mul (hc_joint.comp
        (h_xt_m.prodMk (((hpi_meas (eta t)).comp h_xt_m.subtype_mk).prodMk
          (measurable_pi_apply t))))
    have h_s_ind_m : Measurable fun xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) ↦
        (Xi.indicator fun y ↦ scoreVec f (eta t') θ y) (xi t') :=
      (measurable_indicator_scoreVec hXi hf hcont hpos
        (eta t') hθ_ball).comp (measurable_pi_apply t')
    have h_set_m : MeasurableSet {xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) |
        ∀ s : Fin (T + 1), xi s ∈ Xi} := by
      have heq : {xi : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) |
          ∀ s : Fin (T + 1), xi s ∈ Xi} =
          ⋂ s : Fin (T + 1), (fun xi ↦ xi s) ⁻¹' Xi := by ext xi; simp
      rw [heq]
      exact MeasurableSet.iInter fun s ↦ hXi.preimage (measurable_pi_apply s)
    have h_eq : (fun xi ↦ Φ' xi eta) =
        fun xi ↦ if (∀ s : Fin (T + 1), xi s ∈ Xi) then
          (γ ^ t.1 *
            let xt := finiteClosedLoopState (Xi := Xi) F hF piStar x₁ xi eta t.1 t.2.le
            c xt.1 (piStar xt (eta t)).1 (xi t)) •
            (Xi.indicator fun y ↦ scoreVec f (eta t') θ y) (xi t')
          else 0 := by
      ext xi
      dsimp only [Φ', Φ]
      split_ifs with hall
      · rw [Set.indicator_of_mem (hall t')]
      · rfl
    rw [h_eq]
    exact Measurable.ite h_set_m (h_c_m.smul h_s_ind_m) measurable_const
  have h_prod_int' : ∀ eta : Fin (T + 1) → H,
      Integrable (fun xi ↦ (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ' xi eta)
        (Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
    intro eta
    refine (h_prod_int eta).congr ?_
    filter_upwards [hae_pi] with xi hall
    dsimp only [Φ']
    simp only [hall, forall_const, ↓reduceIte]
  have h_rewrite : (∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
      (γ ^ t.1 *
        let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t.1
        c xt.1 (piStar xt (ω t.1).2).1 (ω t.1).1) •
        scoreVec f (ω t'.1).2 θ (ω t'.1).1
      ∂(paramProcessLaw Xi f hw eta₁ θ)) =
      ∫ ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H,
        Φ' (fun i : Fin (T + 1) ↦ (ω i.1).1) (fun i : Fin (T + 1) ↦ (ω i.1).2)
      ∂(paramProcessLaw Xi f hw eta₁ θ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Xi_paramProcessLaw hXi varpi hw hf (hball hθ_ball) eta₁] with ω hω
    have hall : ∀ s : Fin (T + 1), (ω s.1).1 ∈ Xi := fun s ↦ hω s.1
    dsimp only [Φ', Φ]
    simp only [hall, forall_const, ↓reduceIte,
      closedLoopState_eq_finite (Xi := Xi) F hF piStar x₁ (T + 1) ω t.1 t.2.le]
  rw [h_rewrite,
    (integrable_and_integral_finiteHorizon_paramProcessLaw hXi hf hw eta₁
      (hball hθ_ball) T Φ' hΦ'_meas h_prod_int').2]
  refine Finset.sum_eq_zero fun eta _ ↦ ?_
  have h_congr_eta :
      (∫ xi, (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ' xi eta
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)) =
      ∫ xi, (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ xi eta
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_pi] with xi hall
    dsimp only [Φ']
    simp only [hall, forall_const, ↓reduceIte]
  rw [h_congr_eta]
  suffices h_zero :
      (∫ xi, (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ xi eta
        ∂(Measure.pi fun _ : Fin (T + 1) ↦ volume.restrict Xi)) = 0 by
    rw [h_zero, smul_zero]
  let e := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin dXi)) t'
  have hemp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (T + 1) ↦ volume.restrict Xi) t'
  have h_comp := hemp.symm.integral_comp'
    (fun xi ↦ (∏ s : Fin (T + 1), f (eta s) θ (xi s)) • Φ xi eta)
  rw [← h_comp]
  have h_int_pair : Integrable
      (fun p : EuclideanSpace ℝ (Fin dXi) × (Fin T → EuclideanSpace ℝ (Fin dXi)) ↦
        (∏ s : Fin (T + 1), f (eta s) θ (e.symm p s)) • Φ (e.symm p) eta)
      ((volume.restrict Xi).prod
        (Measure.pi fun _ : Fin T ↦ volume.restrict Xi)) :=
    (hemp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (h_prod_int eta)
  rw [integral_prod _ h_int_pair, integral_integral_swap h_int_pair]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z : Fin T → EuclideanSpace ℝ (Fin dXi) ↦ ?_)
  have hne : t ≠ t' := ne_of_lt htt'
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
  have h_factor : ∀ y : EuclideanSpace ℝ (Fin dXi),
      (∏ s : Fin (T + 1), f (eta s) θ (e.symm (y, z) s)) • Φ (e.symm (y, z)) eta =
      ((∏ j : Fin T, f (eta (t'.succAbove j)) θ (z j)) *
        (γ ^ t.1 *
          let xt := finiteClosedLoopState (Xi := Xi) F hF piStar x₁
            (t'.insertNth (0 : EuclideanSpace ℝ (Fin dXi)) z) eta t.1 t.2.le
          c xt.1 (piStar xt (eta t)).1 (z r))) •
        (f (eta t') θ y • scoreVec f (eta t') θ y) := by
    intro y
    have he_eq : e.symm (y, z) = t'.insertNth y z := rfl
    rw [he_eq]
    let f_yz : Fin (T + 1) → EuclideanSpace ℝ (Fin dXi) := t'.insertNth y z
    have hsame : f_yz t' = y :=
      @Fin.insertNth_apply_same _ (fun _ ↦ EuclideanSpace ℝ (Fin dXi)) t' y z
    have hprod : (∏ s : Fin (T + 1), f (eta s) θ (f_yz s)) =
        f (eta t') θ y * ∏ j : Fin T, f (eta (t'.succAbove j)) θ (z j) := by
      have hsucc : ∀ j : Fin T, f_yz (t'.succAbove j) = z j :=
        fun j ↦ @Fin.insertNth_apply_succAbove _ (fun _ ↦ EuclideanSpace ℝ (Fin dXi)) t' y z j
      rw [t'.prod_univ_succAbove (fun s ↦ f (eta s) θ (f_yz s)), hsame]
      simp only [hsucc]
    have hxt : finiteClosedLoopState (Xi := Xi) F hF piStar x₁ f_yz eta t.1 t.2.le =
        finiteClosedLoopState (Xi := Xi) F hF piStar x₁
          (t'.insertNth (0 : EuclideanSpace ℝ (Fin dXi)) z) eta t.1 t.2.le :=
      finiteClosedLoopState_insertNth_eq_of_le F hF piStar x₁ t' y z eta t.1
        (Nat.le_of_lt htt')
    have hxit : f_yz t = z r := by
      rw [← hr]
      exact @Fin.insertNth_apply_succAbove _ (fun _ ↦ EuclideanSpace ℝ (Fin dXi)) t' y z r
    dsimp only [Φ]
    change (∏ s : Fin (T + 1), f (eta s) θ (f_yz s)) •
      (γ ^ t.1 *
        let xt := finiteClosedLoopState (Xi := Xi) F hF piStar x₁ f_yz eta t.1 t.2.le
        c xt.1 (piStar xt (eta t)).1 (f_yz t)) •
      scoreVec f (eta t') θ (f_yz t') = _
    rw [hprod, hxt, hxit, hsame, smul_smul, smul_smul]
    congr 1
    ring
  simp_rw [h_factor]
  rw [integral_smul,
    integral_scoreVec_mul_density_eq_zero hXi hf heps hball hcont hpos hdom (eta t') hθ,
    smul_zero]
  rfl

/-- Integrability of $\gamma^t \boldsymbol{c}_t s(\xi_s \mid \eta_s, \theta)$ on path space for
$\theta \in \overline{B}_{\epsilon/2}(\theta^*)$. -/
lemma integrable_cost_mul_scoreVec_path
    {Theta : Set (EuclideanSpace ℝ (Fin dTheta))}
    (c : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) → ℝ)
    (hc_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ c p.1 p.2.1 p.2.2))
    (F : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dU) → EuclideanSpace ℝ (Fin dXi) →
      EuclideanSpace ℝ (Fin dX))
    (hF : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, F x u ξ ∈ X)
    (hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin dX) ×
      EuclideanSpace ℝ (Fin dU) × EuclideanSpace ℝ (Fin dXi) ↦ F p.1 p.2.1 p.2.2))
    (hXi : MeasurableSet Xi)
    (varpi : Matrix H H ℝ) (hw : IsMarkovTransition varpi)
    {f : H → EuclideanSpace ℝ (Fin dTheta) → EuclideanSpace ℝ (Fin dXi) → ℝ}
    (hf : IsParamDensityFamily Xi Theta f)
    (γ C : ℝ) (hγ₀ : 0 ≤ γ)
    (hC : ∀ x ∈ X, ∀ u ∈ U, ∀ ξ ∈ Xi, |c x u ξ| ≤ C)
    (piStar : X → H → U) (hpi_meas : ∀ h : H, Measurable (fun x : X ↦ (piStar x h).1))
    {thetaStar : EuclideanSpace ℝ (Fin dTheta)} {eps : ℝ}
    (heps : 0 < eps) (hball : Metric.ball thetaStar eps ⊆ Theta)
    (hcont : ∀ h, ∀ ξ ∈ Xi, ContDiffOn ℝ 1 (fun θ ↦ f h θ ξ) (Metric.ball thetaStar eps))
    (hpos : ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.ball thetaStar eps, 0 < f h θ ξ)
    (hdom : ∃ g : H → EuclideanSpace ℝ (Fin dXi) → ℝ,
      (∀ h, IntegrableOn (g h) Xi volume) ∧
      ∀ h, ∀ ξ ∈ Xi, ∀ θ ∈ Metric.closedBall thetaStar (eps / 2),
        ‖scoreVec f h θ ξ‖ ^ 2 * f h θ ξ ≤ g h ξ)
    (x₁ : X) (eta₁ : H)
    {θ : EuclideanSpace ℝ (Fin dTheta)} (hθ_cb : θ ∈ Metric.closedBall thetaStar (eps / 2))
    (t s : ℕ) :
    let _ : MeasurableSpace H := ⊤
    Integrable
      (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        (γ ^ t *
          let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
          c xt.1 (piStar xt (ω t).2).1 (ω t).1) •
          scoreVec f (ω s).2 θ (ω s).1)
      (paramProcessLaw Xi f hw eta₁ θ) := by
  let _ : MeasurableSpace H := ⊤
  obtain ⟨g, hg_int, hg_le⟩ := hdom
  have hθ_ball : θ ∈ Metric.ball thetaStar eps :=
    Metric.closedBall_subset_ball (by linarith) hθ_cb
  have hθ_Theta : θ ∈ Theta := hball hθ_ball
  have hprob : IsProbabilityMeasure (paramProcessLaw Xi f hw eta₁ θ) :=
    isProbabilityMeasure_paramProcessLaw hf hw eta₁ hθ_Theta
  have hs_meas := aestronglyMeasurable_scoreVec_path hXi varpi hw hf hcont
    hpos eta₁ hθ_Theta hθ_ball s
  have hsq_int := (score_sq_integrable_and_le_of_dom hXi varpi hw hf heps hball hcont hpos
    hg_int hg_le eta₁ hθ_cb s).2.1
  have h_s_int : Integrable
      (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦ scoreVec f (ω s).2 θ (ω s).1)
      (paramProcessLaw Xi f hw eta₁ θ) :=
    (integrable_and_integral_norm_le_sqrt_of_sq_le hs_meas hsq_int
      (integral_nonneg fun _ ↦ sq_nonneg _) le_rfl).1
  have h_xt_m := measurable_closedLoopState_path F hF hF_joint hXi piStar hpi_meas x₁ t
  have h_act_m : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      (piStar (closedLoopState (Xi := Xi) F hF piStar x₁ ω t) (ω t).2).1 := by
    have heq : (fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
        (piStar (closedLoopState (Xi := Xi) F hF piStar x₁ ω t) (ω t).2).1) =
        fun ω ↦ ∑ h : H, if (ω t).2 = h then
          (piStar (closedLoopState (Xi := Xi) F hF piStar x₁ ω t) h).1 else 0 := by ext ω; simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun h _ ↦ Measurable.ite
      ((measurable_snd.comp (measurable_pi_apply t)) (measurableSet_singleton h))
      ((hpi_meas h).comp h_xt_m.subtype_mk)
      measurable_const
  have h_c_m : Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin dXi) × H ↦
      γ ^ t *
        let xt := closedLoopState (Xi := Xi) F hF piStar x₁ ω t
        c xt.1 (piStar xt (ω t).2).1 (ω t).1 :=
    measurable_const.mul (hc_joint.comp
      (h_xt_m.prodMk (h_act_m.prodMk (measurable_fst.comp (measurable_pi_apply t)))))
  refine (h_s_int.norm.const_mul (γ ^ t * max C 0)).mono'
    (h_c_m.aestronglyMeasurable.smul hs_meas) ?_
  filter_upwards [ae_mem_Xi_paramProcessLaw hXi varpi hw hf hθ_Theta eta₁] with ω hω
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left
    ((hC _ (Subtype.property _) _ (Subtype.property _) _ (hω t)).trans (le_max_left C 0))
    (pow_nonneg hγ₀ t)

end MartingaleScoreOrthogonality

end Papers.arxiv_2602_22047
