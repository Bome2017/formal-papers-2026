module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian
   Distributions", arXiv:2605.04246, https://arxiv.org/abs/2605.04246. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04246.UDCExistence

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
/-!
# Gaussian Reduction and Lifted Reformulations for Maximum-Entropy Unbalanced Density Control

Formalizes the variational Gaussian reduction theorem for maximum-entropy unbalanced density
control (MaxEnt UDC), exact finite-dimensional Gaussian feedback evaluation, lifted
rank-constrained and convex Schur-complement relaxations, automatic horizon-wide state-covariance
positive-definiteness, the exact equivalence between nondegenerate Gaussian feedback trajectories
and rank-tight lifted trajectories, and genuine-carrier counterexamples witnessing source formula
discrepancies under standard Lean axioms.

## Main declarations
* `udcShiftedPolicy`, `expectedNegDiffEntropy_udcGaussian_le`,
  `maxEntUDCObjective_udcGaussian_le`.
* `maxEntFeedbackInnerCost`, `maxEntFeedbackTotalCost`, `maxEntUDCObjective_feedbackTrajectory`,
  `maxEntUDCObjective_feedbackTrajectory_eq_top_of_not_posDef`.
* `MaxEntUDCLiftedTrajectory`, `IsFeasibleMaxEntRelaxed`, `IsPosDefMaxEntRelaxed`,
  `IsFeasibleMaxEntReform`, `posDef_cov_of_isPosDefMaxEntRelaxed`, `maxEntFeedbackReformEquiv`.
* `maxEntGaussPaperTotalCost`, `maxEntReformPaperTotalCost`,
  `maxEntGaussPaper_discrepancy_counterexample`, `maxEntReformPaper_half_factor_counterexample`.

## Source correspondence
* `\label{sec:maxent_udc}`,
  `\label{eq:maxent-udc-relaxed-LMI-constraint}` in `sections/5-MaxEnt.tex` (`arXiv:2605.04246`).

## Formalization Notes
* `\eqref{eq:maxent-gauss}` omits `(d'/2) * (1 + log(2π))` and writes `+ γ ψ(c)` instead of
  `+ ψ(c)` (`maxEntGaussPaper_discrepancy_counterexample`).
* `\eqref{eq:maxent-reform}` and `\eqref{eq:maxent-relaxation}` write `-ε log det Σ_t^u` instead
  of `-(ε / 2) log det Σ_t^u` (`maxEntReformPaper_half_factor_counterexample`).
-/
public section
open Filter MeasureTheory ProbabilityTheory InformationTheory Matrix Real Set Topology
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace
namespace Papers.arxiv_2605_04246
section GaussianReduction
variable {d d' T : ℕ}
/-- Linear-regression-shifted control policy mapping `(x, u)` to `u - K_s x`. -/
noncomputable def udcShiftedPolicy (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) : ControlPolicy d d' T :=
  fun s ↦ (Kernel.id ×ₖ U s).map (fun p ↦ p.2 - (udcRegressionGain sys p1 U s).toEuclideanLin p.1)
/-- Unfolding of `udcShiftedPolicy`. -/
theorem udcShiftedPolicy_def (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T) (s : Fin (T - 1)) :
    udcShiftedPolicy sys p1 U s = (Kernel.id ×ₖ U s).map
      (fun p ↦ p.2 - (udcRegressionGain sys p1 U s).toEuclideanLin p.1) := by rfl
/-- Pointwise evaluation of `udcShiftedPolicy` for any s-finite step kernel `U s`. -/
@[simp, grind =] theorem udcShiftedPolicy_apply (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T)
    (s : Fin (T - 1)) [IsSFiniteKernel (U s)] (x : EuclideanSpace ℝ (Fin d)) :
    udcShiftedPolicy sys p1 U s x =
      (U s x).map (fun u ↦ u - (udcRegressionGain sys p1 U s).toEuclideanLin x) := by
  rw [udcShiftedPolicy_def, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
private lemma isMarkovKernel_udcShiftedPolicy (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T)
    (s : Fin (T - 1)) [IsMarkovKernel (U s)] : IsMarkovKernel (udcShiftedPolicy sys p1 U s) := by
  rw [udcShiftedPolicy_def]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)
private lemma compProd_udcShiftedPolicy (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    (s : Fin (T - 1)) [IsMarkovKernel (U s)] :
    μ ⊗ₘ udcShiftedPolicy sys p1 U s = (μ ⊗ₘ U s).map
      (fun p ↦ (p.1, p.2 - (udcRegressionGain sys p1 U s).toEuclideanLin p.1)) := by
  have := isMarkovKernel_udcShiftedPolicy sys p1 U s
  have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦
      (p.1, p.2 - (udcRegressionGain sys p1 U s).toEuclideanLin p.1) := by fun_prop
  ext E hE; rw [Measure.compProd_apply hE, Measure.map_apply hmeas hE,
    Measure.compProd_apply (hE.preimage hmeas)]
  exact lintegral_congr fun x ↦ by
    rw [udcShiftedPolicy_apply, Measure.map_apply (by fun_prop) (measurable_prodMk_left hE)]; rfl
/-- Translation invariance of `expectedNegDiffEntropy` under `udcShiftedPolicy`. -/
theorem expectedNegDiffEntropy_udcShiftedPolicy (sys : LinearControlSystem d d')
    (p1 : Measure (EuclideanSpace ℝ (Fin d))) (U : ControlPolicy d d' T)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (s : Fin (T - 1)) [IsMarkovKernel (U s)] :
    expectedNegDiffEntropy μ (udcShiftedPolicy sys p1 U s) = expectedNegDiffEntropy μ (U s) := by
  have hpt : ∀ x, diffEntropyEuclidean (udcShiftedPolicy sys p1 U s x) =
      diffEntropyEuclidean (U s x) := fun x ↦ by
    rw [udcShiftedPolicy_apply, show (fun u : EuclideanSpace ℝ (Fin d') ↦
        u - (udcRegressionGain sys p1 U s).toEuclideanLin x) =
        (· + (-(udcRegressionGain sys p1 U s).toEuclideanLin x)) from
      funext fun u ↦ sub_eq_add_neg u _, diffEntropyEuclidean_map_add_const]
  simp only [expectedNegDiffEntropy_def, hpt]
private lemma mul_neg_diffEntropy_marginal_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (hc : 0 < totalMass μ) (κ : Kernel X (EuclideanSpace ℝ (Fin d')))
    [IsMarkovKernel κ]
    (hint : Integrable (fun p : X × EuclideanSpace ℝ (Fin d') ↦ ‖p.2‖ ^ 2) (μ ⊗ₘ κ)) :
    (totalMass μ : EReal) * (-diffEntropyEuclidean ((normalizeMeasure μ ⊗ₘ κ).map Prod.snd)) ≤
      expectedNegDiffEntropy μ κ := by
  set c := totalMass μ; let π0 := normalizeMeasure μ
  have : IsProbabilityMeasure π0 := isProbabilityMeasure_normalizeMeasure hc
  let ν := (π0 ⊗ₘ κ).map Prod.snd; have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_snd .univ, preimage_univ, measure_univ]⟩
  have hμ_eq : ENNReal.ofReal c • (π0 ⊗ₘ κ) = μ ⊗ₘ κ := by
    rw [← compProd_smul_left_ennreal _ ENNReal.ofReal_ne_top, ofReal_smul_normalizeMeasure]
  have hint_π0 : Integrable (fun p : X × EuclideanSpace ℝ (Fin d') ↦ ‖p.2‖ ^ 2) (π0 ⊗ₘ κ) := by
    have h1 := hμ_eq ▸ hint.smul_measure (c := ENNReal.ofReal c⁻¹) ENNReal.ofReal_ne_top
    rwa [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_smul] at h1
  have hmem_ν : MemLp id 2 ν := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    ((integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mpr hint_π0)
  let N₀ : Measure (EuclideanSpace ℝ (Fin d')) := multivariateGaussian 0 1
  have hN₀ : (π0 ⊗ₘ Kernel.const X N₀).map Prod.snd = N₀ := by
    rw [Measure.compProd_const]; ext B hB; rw [Measure.map_apply measurable_snd hB,
      show Prod.snd ⁻¹' B = Set.univ ×ˢ B by ext; simp, Measure.prod_prod, measure_univ, one_mul]
  have hdp : klDiv ν N₀ ≤ ∫⁻ x, klDiv (κ x) N₀ ∂π0 :=
    (congrArg (klDiv ν) hN₀.symm).trans_le <|
      (klDiv_map_le (π0 ⊗ₘ κ) (π0 ⊗ₘ Kernel.const X N₀) measurable_snd).trans_eq <| by
        simpa only [Kernel.const_apply] using
          TauCeti.klDiv_compProd_right (μ := π0) (κ := κ) (η := Kernel.const X N₀)
  have hkl_le : ENNReal.ofReal c * klDiv ν N₀ ≤ ∫⁻ x, klDiv (κ x) N₀ ∂μ := by
    conv_rhs => rw [← ofReal_smul_normalizeMeasure μ]
    rw [lintegral_smul_measure, smul_eq_mul]; exact mul_le_mul_of_nonneg_left hdp bot_le
  have hbridge := klDiv_multivariateGaussian_eq_neg_diffEntropyEuclidean_add hmem_ν 0 PosDef.one
  have hquad : (∫ u, ⟪u - 0, (1 : Matrix (Fin d') (Fin d') ℝ)⁻¹.toEuclideanLin (u - 0)⟫ ∂ν) =
      ∫ u, ‖u‖ ^ 2 ∂ν := integral_congr_ae (.of_forall fun u ↦ by
    dsimp only; rw [sub_zero, show (1 : Matrix (Fin d') (Fin d') ℝ)⁻¹.toEuclideanLin u = u by
      ext i; simp [Matrix.toEuclideanLin], real_inner_self_eq_norm_sq])
  rw [hquad, Matrix.det_one, Real.log_one, add_zero, Fintype.card_fin] at hbridge
  set W_ν : ℝ := 2⁻¹ * ∫ u, ‖u‖ ^ 2 ∂ν + 2⁻¹ * ((d' : ℝ) * Real.log (2 * Real.pi))
  set W_μ : ℝ := 2⁻¹ * ∫ p, ‖p.2‖ ^ 2 ∂(μ ⊗ₘ κ) + 2⁻¹ * c * (d' : ℝ) * Real.log (2 * Real.pi)
  have hW_eq : c * W_ν = W_μ := by
    have hs : c * ∫ u, ‖u‖ ^ 2 ∂ν = ∫ p, ‖p.2‖ ^ 2 ∂(μ ⊗ₘ κ) := by
      rw [← hμ_eq, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
        integral_map measurable_snd.aemeasurable (by fun_prop)]
    dsimp only [W_ν, W_μ]; linear_combination 2⁻¹ * hs
  rw [expectedNegDiffEntropy_eq_klDiv_sub μ κ hint, Fintype.card_fin,
    (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge).symm]
  rcases eq_or_ne (klDiv ν N₀) ⊤ with htop | hfin
  · have hμ_top : ∫⁻ x, klDiv (κ x) N₀ ∂μ = ⊤ := top_unique <| by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hkl_le; exact hkl_le
    change (c : EReal) * ((klDiv ν N₀ : EReal) - (W_ν : EReal)) ≤
      ((∫⁻ x, klDiv (κ x) N₀ ∂μ : ℝ≥0∞) : EReal) - (W_μ : EReal)
    rw [htop, hμ_top, EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.coe_mul_top_of_pos hc]
  · have hprod_fin : ENNReal.ofReal c * klDiv ν N₀ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    have h2 : ((ENNReal.ofReal c * klDiv ν N₀ : ℝ≥0∞) : EReal) =
        ((c * (klDiv ν N₀).toReal : ℝ) : EReal) := by
      rw [← EReal.coe_ennreal_toReal hprod_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
    calc (c : EReal) * ((klDiv ν N₀ : EReal) - (W_ν : EReal))
        = ((ENNReal.ofReal c * klDiv ν N₀ : ℝ≥0∞) : EReal) - (W_μ : EReal) := by
          rw [(EReal.coe_ennreal_toReal hfin).symm, ← EReal.coe_sub, ← EReal.coe_mul, mul_sub,
            hW_eq, EReal.coe_sub, ← h2]
      _ ≤ ((∫⁻ x, klDiv (κ x) N₀ ∂μ : ℝ≥0∞) : EReal) - (W_μ : EReal) :=
          add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hkl_le) (-(W_μ : EReal))
private lemma expectedNegDiffEntropy_affineGaussianKernel (c : ℝ) (hc : 0 < c)
    (m : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d'))
    (K : Matrix (Fin d') (Fin d) ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    {Q : Matrix (Fin d') (Fin d') ℝ} (hQ : Q.PosSemidef) :
    expectedNegDiffEntropy (unbalancedGaussian c m S) (affineGaussianKernel m v K Q) =
      (c : EReal) * (-diffEntropyEuclidean (multivariateGaussian 0 Q)) := by
  have hpt : ∀ x, diffEntropyEuclidean (affineGaussianKernel m v K Q x) =
      diffEntropyEuclidean (multivariateGaussian 0 Q) := fun x ↦ by
    rw [affineGaussianKernel_apply]
    have hshift := TauCeti.Probability.map_affine_multivariateGaussian 0 hQ 1
      (v + K.toEuclideanLin (x - m))
    simp only [map_zero, zero_add, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hshift
    rw [← hshift, show (fun u : EuclideanSpace ℝ (Fin d') ↦
        (1 : Matrix (Fin d') (Fin d') ℝ).toEuclideanLin u + (v + K.toEuclideanLin (x - m))) =
        (· + (v + K.toEuclideanLin (x - m))) from funext fun u ↦ by simp,
      diffEntropyEuclidean_map_add_const]
  by_cases hQpd : Q.PosDef
  · rw [expectedNegDiffEntropy_const_cov_gaussian (unbalancedGaussian c m S)
      (affineGaussianKernel m v K Q) (fun x ↦ v + K.toEuclideanLin (x - m)) hQpd
      (fun x ↦ affineGaussianKernel_apply m v K Q x),
      totalMass_unbalancedGaussian hc.le, diffEntropyEuclidean_multivariateGaussian 0 hQpd,
      Fintype.card_fin, ← EReal.coe_neg, ← EReal.coe_mul]; congr 1; ring
  · have hnot_ac : ¬ multivariateGaussian 0 Q ≪ volume := fun hac ↦ hQpd <| by
      have hpd := posDef_covMatrix_of_absolutelyContinuous_volume IsGaussian.memLp_two_id hac
      rwa [TauCeti.Probability.covMatrix_multivariateGaussian 0 hQ] at hpd
    have hent_bot : diffEntropyEuclidean (multivariateGaussian 0 Q) = ⊥ := by
      rw [diffEntropyEuclidean_def, relDiffEntropy_of_not_absolutelyContinuous hnot_ac]
    have huniv_pos : unbalancedGaussian c m S Set.univ ≠ 0 := by
      rw [unbalancedGaussian_def, smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact (ENNReal.ofReal_pos.mpr hc).ne'
    have hlint_top : ∫⁻ x, (-diffEntropyEuclidean (affineGaussianKernel m v K Q x)).toENNReal
        ∂unbalancedGaussian c m S = ∞ := by
      simp only [hpt, hent_bot, EReal.neg_bot, lintegral_const]; exact ENNReal.top_mul huniv_pos
    rw [expectedNegDiffEntropy_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlint_top h, hent_bot, EReal.neg_bot,
      EReal.coe_mul_top_of_pos hc]
/-- Step-wise entropy dominance: at each control step `s`, the moment-matched Gaussian pair
attains less or equal `expectedNegDiffEntropy` than any admissible pair `(p1, U)`. -/
theorem expectedNegDiffEntropy_udcGaussian_le [NeZero T] {sys : LinearControlSystem d d'}
    {p1 : Measure (EuclideanSpace ℝ (Fin d))} {U : ControlPolicy d d' T}
    (hadm : IsAdmissibleUDC sys p1 U) (s : Fin (T - 1)) :
    expectedNegDiffEntropy
        (stateTrajectory sys (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) (stepCurrIdx s))
        (udcGaussianPolicy sys p1 U s) ≤
      expectedNegDiffEntropy (stateTrajectory sys p1 U (stepCurrIdx s)) (U s) := by
  have hp1_fin : IsFiniteMeasure p1 := by
    simpa only [stateTrajectory_initialIdx] using (hadm.state_mem (initialIdx T)).isFiniteMeasure
  rcases (totalMass_nonneg p1).eq_or_lt with h0 | hc
  · have hp0 : p1 = 0 := (totalMass_eq_zero_iff p1).mp h0.symm; subst hp0; simp
  · have hcurr := hadm.state_mem (stepCurrIdx s)
    have := hcurr.isFiniteMeasure; have := hadm.markov s
    have := isMarkovKernel_udcShiftedPolicy sys p1 U s
    set μs := stateTrajectory sys p1 U (stepCurrIdx s)
    have hmass := totalMass_stateTrajectory sys p1 U hadm.markov (stepCurrIdx s)
    have hc_μ : 0 < totalMass μs := hmass ▸ hc; set K := udcRegressionGain sys p1 U s
    let shCLM : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d')) →L[ℝ]
        EuclideanSpace ℝ (Fin d') :=
      ContinuousLinearMap.snd ℝ _ _ -
        K.toEuclideanLin.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)
    have hsh_mem := (hasFiniteSecondMoment_udcNormJointLaw hadm s).map_continuousLinearMap shCLM
    let ν := (normalizeMeasure μs ⊗ₘ udcShiftedPolicy sys p1 U s).map Prod.snd
    have : IsProbabilityMeasure (normalizeMeasure μs) :=
      isProbabilityMeasure_normalizeMeasure hc_μ
    have : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply measurable_snd .univ, preimage_univ, measure_univ]⟩
    have hcp_smul : μs ⊗ₘ udcShiftedPolicy sys p1 U s =
        ENNReal.ofReal (totalMass μs) • (normalizeMeasure μs ⊗ₘ udcShiftedPolicy sys p1 U s) := by
      rw [← compProd_smul_left_ennreal _ ENNReal.ofReal_ne_top, ofReal_smul_normalizeMeasure]
    have hν_eq : ν = (udcNormJointLaw sys p1 U s).map (fun p ↦ p.2 - K.toEuclideanLin p.1) := by
      dsimp only [ν]
      have hnorm_cp : normalizeMeasure μs ⊗ₘ udcShiftedPolicy sys p1 U s =
          normalizeMeasure (μs ⊗ₘ udcShiftedPolicy sys p1 U s) := by
        rw [normalizeMeasure_def, normalizeMeasure_def, Measure.compProd_apply_univ,
          compProd_smul_left_ennreal _ (ENNReal.inv_ne_top.mpr ?_)]
        rw [ne_eq, Measure.measure_univ_eq_zero]; exact (totalMass_pos_iff μs).mp hc_μ
      have hmeas_sh : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦
          (p.1, p.2 - K.toEuclideanLin p.1) := by fun_prop
      rw [hnorm_cp, compProd_udcShiftedPolicy sys p1 U μs s, udcNormJointLaw_def,
        normalizeMeasure_def ((μs ⊗ₘ U s).map _), normalizeMeasure_def (μs ⊗ₘ U s),
        Measure.map_apply hmeas_sh MeasurableSet.univ, Set.preimage_univ,
        ← Measure.map_smul _ hmeas_sh.aemeasurable, Measure.map_map measurable_snd hmeas_sh]; rfl
    have hmem_ν : MemLp id 2 ν := by rw [hν_eq]; exact hsh_mem.memLp_two
    have hint_shift : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') ↦
        ‖p.2‖ ^ 2) (μs ⊗ₘ udcShiftedPolicy sys p1 U s) := by
      rw [hcp_smul]; refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mp
        ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hmem_ν)
    have hmax_ent : -diffEntropyEuclidean (multivariateGaussian 0
        (udcCondControlCov sys p1 U s)) ≤ -diffEntropyEuclidean ν := by
      rw [← covMatrix_map_residual_udcNormJointLaw hadm s, ← hν_eq]
      exact EReal.neg_le_neg_iff.mpr
        (diffEntropyEuclidean_le_diffEntropyEuclidean_multivariateGaussian hmem_ν 0)
    have hcond := mul_neg_diffEntropy_marginal_le μs hc_μ (udcShiftedPolicy sys p1 U s) hint_shift
    rw [stateTrajectory_udcGaussian hadm (stepCurrIdx s), udcGaussianPolicy_apply,
      expectedNegDiffEntropy_affineGaussianKernel (totalMass p1) hc _ _ _ _
        (posSemidef_udcCondControlCov hadm s),
      ← expectedNegDiffEntropy_udcShiftedPolicy sys p1 U μs s, ← hmass]
    exact (mul_le_mul_of_nonneg_left hmax_ent (EReal.coe_nonneg.mpr hc_μ.le)).trans hcond
/-- **Gaussian reduction for MaxEnt UDC**: for any admissible pair `(p1, U)` and `0 ≤ ε`, the
moment-matched Gaussian pair `(udcGaussianInit p1, udcGaussianPolicy sys p1 U)` achieves less or
equal `maxEntUDCObjective`. -/
theorem maxEntUDCObjective_udcGaussian_le [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {ε : ℝ} (hε : 0 ≤ ε) (γ : ℝ)
    {p1 : Measure (EuclideanSpace ℝ (Fin d))} {U : ControlPolicy d d' T}
    (hadm : IsAdmissibleUDC sys p1 U) :
    maxEntUDCObjective ref sys ε γ (udcGaussianInit p1) (udcGaussianPolicy sys p1 U) ≤
      maxEntUDCObjective ref sys ε γ p1 U := by
  have hadmG := isAdmissibleUDC_udcGaussian hadm
  rw [maxEntUDCObjective_eq_udcObjective_add ref sys hε γ hadmG,
    maxEntUDCObjective_eq_udcObjective_add ref sys hε γ hadm]
  exact add_le_add
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (udcObjective_udcGaussian_le ref γ hadm))
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun s _ ↦ expectedNegDiffEntropy_udcGaussian_le hadm s)
      (EReal.coe_nonneg.mpr hε))
end GaussianReduction
section FeedbackEvaluation
variable {d d' T : ℕ}
/-- Exact mass-normalized inner cost of a `UDCFeedbackTrajectory` for `maxEntUDCObjective`. -/
noncomputable def maxEntFeedbackInnerCost [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ : ℝ) (w : UDCFeedbackTrajectory d d' T) : ℝ :=
  (∑ s : Fin (T - 1),
      (‖w.v s‖ ^ 2 + (w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ).trace + (w.covU s).trace -
        (ε / 2) * (Real.log (w.covU s).det + (d' : ℝ) * (1 + Real.log (2 * Real.pi))))) +
    γ * udcEndpointMeanCost ref (w.m (initialIdx T)) (w.m (terminalIdx T)) +
    γ * udcEndpointCovCost ref (w.cov (initialIdx T)) (w.cov (terminalIdx T))
/-- Unfolding of `maxEntFeedbackInnerCost`. -/
theorem maxEntFeedbackInnerCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ : ℝ) (w : UDCFeedbackTrajectory d d' T) :
    maxEntFeedbackInnerCost ref ε γ w = (∑ s : Fin (T - 1),
        (‖w.v s‖ ^ 2 + (w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ).trace + (w.covU s).trace -
          (ε / 2) * (Real.log (w.covU s).det + (d' : ℝ) * (1 + Real.log (2 * Real.pi))))) +
      γ * udcEndpointMeanCost ref (w.m (initialIdx T)) (w.m (terminalIdx T)) +
      γ * udcEndpointCovCost ref (w.cov (initialIdx T)) (w.cov (terminalIdx T)) := by rfl
/-- Exact reduced finite-dimensional total objective `c * maxEntFeedbackInnerCost + uotPsi`. -/
noncomputable def maxEntFeedbackTotalCost [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ c : ℝ) (w : UDCFeedbackTrajectory d d' T) : ℝ :=
  c * maxEntFeedbackInnerCost ref ε γ w + uotPsi ref γ c
/-- Unfolding of `maxEntFeedbackTotalCost`. -/
theorem maxEntFeedbackTotalCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ c : ℝ) (w : UDCFeedbackTrajectory d d' T) :
    maxEntFeedbackTotalCost ref ε γ c w =
      c * maxEntFeedbackInnerCost ref ε γ w + uotPsi ref γ c := by rfl
private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, ((f i : ℝ) : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← EReal.coe_add]
/-- Exact `EReal` evaluation of `maxEntUDCObjective` on any feasible `UDCFeedbackTrajectory` with
positive-definite conditional control covariances `∀ s, (w.covU s).PosDef`. -/
theorem maxEntUDCObjective_feedbackTrajectory [NeZero T] (ref : ReferenceGaussianPair d)
    {sys : LinearControlSystem d d'} {ε γ c : ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    {w : UDCFeedbackTrajectory d d' T} (hw : IsFeasibleUDCFeedback sys w)
    (hwU : ∀ s : Fin (T - 1), (w.covU s).PosDef) :
    maxEntUDCObjective ref sys ε γ (w.initMeasure c) w.policy =
      ((maxEntFeedbackTotalCost ref ε γ c w : ℝ) : EReal) := by
  have hudc_nn : 0 ≤ udcFeedbackTotalCost ref γ c w := by
    rw [← toReal_udcObjective_feedbackTrajectory ref hγ hc hw]; exact ENNReal.toReal_nonneg
  rw [maxEntUDCObjective_eq_udcObjective_add ref sys hε γ (hw.isAdmissibleUDC c),
    udcObjective_feedbackTrajectory ref hγ hc hw, EReal.coe_ennreal_ofReal, max_eq_left hudc_nn]
  have hent_step : ∀ s : Fin (T - 1),
      expectedNegDiffEntropy (stateTrajectory sys (w.initMeasure c) w.policy (stepCurrIdx s))
          (w.policy s) =
        ((-c * 2⁻¹ * (Real.log (w.covU s).det + (d' : ℝ) * (1 + Real.log (2 * Real.pi))) : ℝ) :
          EReal) := fun s ↦ by
    rw [stateTrajectory_feedbackTrajectory hw c (stepCurrIdx s),
      UDCFeedbackTrajectory.policy_apply,
      expectedNegDiffEntropy_const_cov_gaussian _ _
        (fun x ↦ w.v s + (w.K s).toEuclideanLin (x - w.m (stepCurrIdx s))) (hwU s)
        (fun x ↦ affineGaussianKernel_apply _ _ _ _ x),
      totalMass_unbalancedGaussian hc, Fintype.card_fin]
  simp_rw [hent_step]; rw [ereal_coe_sum, ← EReal.coe_mul, ← EReal.coe_add]; congr 1
  rw [udcFeedbackTotalCost_def, udcFeedbackInnerCost_def, maxEntFeedbackTotalCost_def,
    maxEntFeedbackInnerCost_def]
  have hsum : c * (∑ s : Fin (T - 1),
        (‖w.v s‖ ^ 2 + (w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ).trace + (w.covU s).trace)) +
      ε * (∑ s : Fin (T - 1),
        (-c * 2⁻¹ * (Real.log (w.covU s).det + (d' : ℝ) * (1 + Real.log (2 * Real.pi))))) =
      c * (∑ s : Fin (T - 1),
        (‖w.v s‖ ^ 2 + (w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ).trace + (w.covU s).trace -
          (ε / 2) * (Real.log (w.covU s).det + (d' : ℝ) * (1 + Real.log (2 * Real.pi))))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination hsum
private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ne_eq, EReal.add_eq_bot_iff, not_or]
    exact ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩
/-- When `0 < c`, `0 < ε`, and at least one step covariance `w.covU s` is not positive definite,
`maxEntUDCObjective` on `(w.initMeasure c, w.policy)` equals `⊤`. -/
theorem maxEntUDCObjective_feedbackTrajectory_eq_top_of_not_posDef [NeZero T]
    (ref : ReferenceGaussianPair d) {sys : LinearControlSystem d d'} {ε : ℝ} (hε : 0 < ε) (γ : ℝ)
    {c : ℝ} (hc : 0 < c) {w : UDCFeedbackTrajectory d d' T} (hw : IsFeasibleUDCFeedback sys w)
    (hnot : ¬ ∀ s : Fin (T - 1), (w.covU s).PosDef) :
    maxEntUDCObjective ref sys ε γ (w.initMeasure c) w.policy = ⊤ := by
  push Not at hnot; obtain ⟨s₀, hs₀⟩ := hnot; have hadm := hw.isAdmissibleUDC c
  rw [maxEntUDCObjective_eq_udcObjective_add ref sys hε.le γ hadm]
  have hent_ne_bot : ∀ s : Fin (T - 1),
      expectedNegDiffEntropy (stateTrajectory sys (w.initMeasure c) w.policy (stepCurrIdx s))
        (w.policy s) ≠ ⊥ := fun s ↦ by
    have := (hadm.state_mem (stepCurrIdx s)).isFiniteMeasure; have := hadm.markov s
    exact expectedNegDiffEntropy_ne_bot _ _ (hadm.control_integrable s)
  have hnot_ac : ¬ multivariateGaussian 0 (w.covU s₀) ≪ volume := fun hac ↦ hs₀ <| by
    have hpd := posDef_covMatrix_of_absolutelyContinuous_volume IsGaussian.memLp_two_id hac
    rwa [TauCeti.Probability.covMatrix_multivariateGaussian 0 (hw.posSemidef_covU s₀)] at hpd
  have hs₀_top : expectedNegDiffEntropy
      (stateTrajectory sys (w.initMeasure c) w.policy (stepCurrIdx s₀)) (w.policy s₀) = ⊤ := by
    rw [stateTrajectory_feedbackTrajectory hw c (stepCurrIdx s₀),
      UDCFeedbackTrajectory.policy_apply,
      expectedNegDiffEntropy_affineGaussianKernel c hc _ _ _ _ (hw.posSemidef_covU s₀),
      diffEntropyEuclidean_def, relDiffEntropy_of_not_absolutelyContinuous hnot_ac,
      EReal.neg_bot, EReal.coe_mul_top_of_pos hc]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), hs₀_top,
    EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ fun s _ ↦ hent_ne_bot s),
    EReal.coe_mul_top_of_pos hε, EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
end FeedbackEvaluation
section LiftedMaxEnt
variable {d d' T : ℕ}
/-- Lifted covariance-steering trajectory tuple for MaxEnt UDC keeping `covU` explicit. -/
@[ext] structure MaxEntUDCLiftedTrajectory (d d' T : ℕ) where
  /-- State mean trajectory `{m_t}_{t : Fin T}`. -/
  m : Fin T → EuclideanSpace ℝ (Fin d)
  /-- State covariance trajectory `{Σ_t}_{t : Fin T}`. -/
  cov : Fin T → Matrix (Fin d) (Fin d) ℝ
  /-- Conditional control innovation covariance trajectory `{Σ_t^u}_{t : Fin (T - 1)}`. -/
  covU : Fin (T - 1) → Matrix (Fin d') (Fin d') ℝ
  /-- Feedforward control mean trajectory `{v_t}_{t : Fin (T - 1)}`. -/
  v : Fin (T - 1) → EuclideanSpace ℝ (Fin d')
  /-- Lifted gain-covariance product `{S_t}_{t : Fin (T - 1)}` (`S_t = K_t Σ_t`). -/
  S : Fin (T - 1) → Matrix (Fin d') (Fin d) ℝ
  /-- Lifted state-feedback second-moment matrix `{Y_t}_{t : Fin (T - 1)}`. -/
  Y : Fin (T - 1) → Matrix (Fin d') (Fin d') ℝ
/-- Convex Schur-complement relaxed feasibility predicate for `MaxEntUDCLiftedTrajectory`. -/
structure IsFeasibleMaxEntRelaxed (sys : LinearControlSystem d d')
    (z : MaxEntUDCLiftedTrajectory d d' T) : Prop where
  /-- Affine state-mean dynamics `m_{s+1} = A m_s + B v_s`. -/
  mean_step : ∀ s : Fin (T - 1), z.m (stepNextIdx s) =
    sys.A.toEuclideanLin (z.m (stepCurrIdx s)) + sys.B.toEuclideanLin (z.v s)
  /-- Affine step state-covariance dynamics with `Y_s + Σ_s^u`. -/
  cov_step : ∀ s : Fin (T - 1), z.cov (stepNextIdx s) =
    sys.A * z.cov (stepCurrIdx s) * sys.Aᵀ + sys.B * z.S s * sys.Aᵀ +
      sys.A * (z.S s)ᵀ * sys.Bᵀ + sys.B * (z.Y s + z.covU s) * sys.Bᵀ
  /-- Block positive-semidefinite Schur LMI `fromBlocks Y_s S_s S_sᵀ Σ_s ≥ 0`. -/
  lmi : ∀ s : Fin (T - 1),
    (Matrix.fromBlocks (z.Y s) (z.S s) (z.S s)ᵀ (z.cov (stepCurrIdx s))).PosSemidef
/-- Conjunction characterization of `IsFeasibleMaxEntRelaxed`. -/
theorem isFeasibleMaxEntRelaxed_iff (sys : LinearControlSystem d d')
    (z : MaxEntUDCLiftedTrajectory d d' T) :
    IsFeasibleMaxEntRelaxed sys z ↔
      (∀ s : Fin (T - 1), z.m (stepNextIdx s) =
        sys.A.toEuclideanLin (z.m (stepCurrIdx s)) + sys.B.toEuclideanLin (z.v s)) ∧
      (∀ s : Fin (T - 1), z.cov (stepNextIdx s) =
        sys.A * z.cov (stepCurrIdx s) * sys.Aᵀ + sys.B * z.S s * sys.Aᵀ +
          sys.A * (z.S s)ᵀ * sys.Bᵀ + sys.B * (z.Y s + z.covU s) * sys.Bᵀ) ∧
      ∀ s : Fin (T - 1),
        (Matrix.fromBlocks (z.Y s) (z.S s) (z.S s)ᵀ (z.cov (stepCurrIdx s))).PosSemidef :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
/-- Effective-domain relaxed feasibility with `PosDef` endpoint `cov` and step `covU`. -/
structure IsPosDefMaxEntRelaxed [NeZero T] (sys : LinearControlSystem d d')
    (z : MaxEntUDCLiftedTrajectory d d' T) : Prop where
  /-- Membership in the closed convex Schur-relaxed feasible set. -/
  feasible : IsFeasibleMaxEntRelaxed sys z
  /-- Positive-definiteness of the initial state covariance `Σ_1`. -/
  posDef_cov_init : (z.cov (initialIdx T)).PosDef
  /-- Positive-definiteness of the terminal state covariance `Σ_T`. -/
  posDef_cov_term : (z.cov (terminalIdx T)).PosDef
  /-- Positive-definiteness of every step innovation covariance `Σ_s^u`. -/
  posDef_covU : ∀ s : Fin (T - 1), (z.covU s).PosDef
/-- Conjunction characterization of `IsPosDefMaxEntRelaxed`. -/
theorem isPosDefMaxEntRelaxed_iff [NeZero T] (sys : LinearControlSystem d d')
    (z : MaxEntUDCLiftedTrajectory d d' T) :
    IsPosDefMaxEntRelaxed sys z ↔
      IsFeasibleMaxEntRelaxed sys z ∧ (z.cov (initialIdx T)).PosDef ∧
        (z.cov (terminalIdx T)).PosDef ∧ ∀ s : Fin (T - 1), (z.covU s).PosDef :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
/-- Rank-constrained lifted feasibility augmenting `IsPosDefMaxEntRelaxed` with tightness. -/
structure IsFeasibleMaxEntReform [NeZero T] (sys : LinearControlSystem d d')
    (z : MaxEntUDCLiftedTrajectory d d' T) : Prop where
  /-- Effective-domain relaxed feasibility. -/
  relaxed : IsPosDefMaxEntRelaxed sys z
  /-- Exact Schur-complement tightness `Y_s = S_s Σ_s⁻¹ S_sᵀ` at every step `s`. -/
  tight : ∀ s : Fin (T - 1), z.Y s = z.S s * (z.cov (stepCurrIdx s))⁻¹ * (z.S s)ᵀ
/-- Conjunction characterization of `IsFeasibleMaxEntReform`. -/
theorem isFeasibleMaxEntReform_iff [NeZero T] (sys : LinearControlSystem d d')
    (z : MaxEntUDCLiftedTrajectory d d' T) :
    IsFeasibleMaxEntReform sys z ↔ IsPosDefMaxEntRelaxed sys z ∧
      ∀ s : Fin (T - 1), z.Y s = z.S s * (z.cov (stepCurrIdx s))⁻¹ * (z.S s)ᵀ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
private lemma mulVec_transpose_eq_zero_of_posDef {m : ℕ} {L : Matrix (Fin d) (Fin m) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosDef) {x : Fin d → ℝ}
    (hz : star x ⬝ᵥ (L * Q * Lᵀ).mulVec x = 0) : Lᵀ.mulVec x = 0 := by
  have hq : star (Lᵀ.mulVec x) ⬝ᵥ Q.mulVec (Lᵀ.mulVec x) = 0 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose L x] at hz
    simpa only [star_trivial] using hz
  by_contra hne; exact (hQ.dotProduct_mulVec_pos hne).ne' hq
private lemma posSemidef_conj_real {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (L : Matrix (Fin d) (Fin m) ℝ) : (L * Q * Lᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.mul_mul_conjTranspose_same L
/-- **Automatic horizon-wide state-covariance positive-definiteness**: under nonsingular `sys.A`,
initial `(z.cov (initialIdx T)).PosDef`, and step-wise `(z.covU s).PosDef`, every
`IsFeasibleMaxEntRelaxed` trajectory satisfies `∀ t : Fin T, (z.cov t).PosDef`. -/
theorem posDef_cov_of_feasibleMaxEntRelaxed [NeZero T] {sys : LinearControlSystem d d'}
    {z : MaxEntUDCLiftedTrajectory d d' T} (hz : IsFeasibleMaxEntRelaxed sys z)
    (hinit : (z.cov (initialIdx T)).PosDef) (hU : ∀ s : Fin (T - 1), (z.covU s).PosDef)
    (t : Fin T) : (z.cov t).PosDef := by
  rcases t with ⟨n, hn⟩; induction n with
  | zero => rw [show (⟨0, hn⟩ : Fin T) = initialIdx T from Fin.ext (by simp)]; exact hinit
  | succ n ih =>
    let s : Fin (T - 1) := ⟨n, by omega⟩
    have hcurr : (z.cov (stepCurrIdx s)).PosDef := by
      rw [show stepCurrIdx s = ⟨n, by omega⟩ from Fin.ext (by simp [s])]; exact ih (by omega)
    set Sc := z.cov (stepCurrIdx s)
    have hSc_unit : IsUnit Sc.det := isUnit_iff_ne_zero.mpr hcurr.det_pos.ne'
    have hSc_inv_sym := (Matrix.isHermitian_iff_isSymm.mp hcurr.inv.isHermitian).eq
    obtain ⟨_, _, hschur⟩ :=
      Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp (hz.lmi s)
    rw [Matrix.hermitianPseudoInverse_of_posDef hcurr] at hschur
    set Δ := z.Y s - z.S s * Sc⁻¹ * (z.S s)ᵀ; set K := z.S s * Sc⁻¹
    have hKSc : K * Sc = z.S s := by
      dsimp only [K]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Sc hSc_unit, Matrix.mul_one]
    have hScKT : Sc * Kᵀ = (z.S s)ᵀ := by
      dsimp only [K]; rw [Matrix.transpose_mul, hSc_inv_sym, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv Sc hSc_unit, Matrix.one_mul]
    have hY_decomp : K * Sc * Kᵀ + Δ = z.Y s := by
      dsimp only [K, Δ]; rw [hKSc, Matrix.transpose_mul, hSc_inv_sym, Matrix.mul_assoc,
        add_sub_cancel]
    set F := sys.A + sys.B * K
    have hstep_decomp : z.cov (stepNextIdx s) =
        F * Sc * Fᵀ + sys.B * Δ * sys.Bᵀ + sys.B * z.covU s * sys.Bᵀ := by
      dsimp only [F]; rw [hz.cov_step s, ← hY_decomp, ← hScKT, ← hKSc]
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc]; abel
    rw [show z.cov ⟨n + 1, hn⟩ = z.cov (stepNextIdx s) from
      congrArg z.cov (Fin.ext (by simp [s])), hstep_decomp]
    have hM1 := posSemidef_conj_real hcurr.posSemidef F
    have hM2 := posSemidef_conj_real hschur sys.B
    have hM3 := posSemidef_conj_real (hU s).posSemidef sys.B
    have hsum_psd := (hM1.add hM2).add hM3
    refine PosDef.of_dotProduct_mulVec_pos hsum_psd.isHermitian fun x hx ↦
      (hsum_psd.dotProduct_mulVec_nonneg x).lt_of_ne' fun hzero ↦ ?_
    have hnn1 := hM1.dotProduct_mulVec_nonneg x; have hnn2 := hM2.dotProduct_mulVec_nonneg x
    have hnn3 := hM3.dotProduct_mulVec_nonneg x
    simp only [Matrix.add_mulVec, dotProduct_add] at hzero
    have hBTx := mulVec_transpose_eq_zero_of_posDef (hU s) (L := sys.B) (by linarith)
    have hFTx := mulVec_transpose_eq_zero_of_posDef hcurr (L := F) (by linarith)
    have hATx : sys.Aᵀ.mulVec x = 0 := by
      dsimp only [F] at hFTx; rwa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec, hBTx, Matrix.mulVec_zero, add_zero] at hFTx
    have hAT_unit : IsUnit sys.Aᵀ.det := by rw [Matrix.det_transpose]; exact sys.hA
    exact hx <| by
      rw [← Matrix.one_mulVec x, ← Matrix.nonsing_inv_mul sys.Aᵀ hAT_unit,
        ← Matrix.mulVec_mulVec, hATx, Matrix.mulVec_zero]
/-- Horizon-wide state-covariance positive-definiteness for `IsPosDefMaxEntRelaxed`. -/
theorem posDef_cov_of_isPosDefMaxEntRelaxed [NeZero T] {sys : LinearControlSystem d d'}
    {z : MaxEntUDCLiftedTrajectory d d' T} (hz : IsPosDefMaxEntRelaxed sys z) (t : Fin T) :
    (z.cov t).PosDef :=
  posDef_cov_of_feasibleMaxEntRelaxed hz.feasible hz.posDef_cov_init hz.posDef_covU t
/-- Dot-notation form of `posDef_cov_of_isPosDefMaxEntRelaxed`. -/
theorem IsPosDefMaxEntRelaxed.posDef_cov [NeZero T] {sys : LinearControlSystem d d'}
    {z : MaxEntUDCLiftedTrajectory d d' T} (hz : IsPosDefMaxEntRelaxed sys z) (t : Fin T) :
    (z.cov t).PosDef := posDef_cov_of_isPosDefMaxEntRelaxed hz t
namespace UDCFeedbackTrajectory
/-- Forward MaxEnt covariance-steering lifting `(S_s = K_s Σ_s, Y_s = K_s Σ_s K_sᵀ)`. -/
noncomputable def toMaxEntLifted (w : UDCFeedbackTrajectory d d' T) :
    MaxEntUDCLiftedTrajectory d d' T :=
  ⟨w.m, w.cov, w.covU, w.v, fun s ↦ w.K s * w.cov (stepCurrIdx s),
    fun s ↦ w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ⟩
/-- Unfolding of `UDCFeedbackTrajectory.toMaxEntLifted`. -/
theorem toMaxEntLifted_def (w : UDCFeedbackTrajectory d d' T) :
    w.toMaxEntLifted = ⟨w.m, w.cov, w.covU, w.v, fun s ↦ w.K s * w.cov (stepCurrIdx s),
      fun s ↦ w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ⟩ := by rfl
/-- State-mean projection of `toMaxEntLifted`. -/
@[simp, grind =] theorem toMaxEntLifted_m (w : UDCFeedbackTrajectory d d' T) :
    w.toMaxEntLifted.m = w.m := by rfl
/-- State-covariance projection of `toMaxEntLifted`. -/
@[simp, grind =] theorem toMaxEntLifted_cov (w : UDCFeedbackTrajectory d d' T) :
    w.toMaxEntLifted.cov = w.cov := by rfl
/-- Control-innovation-covariance projection of `toMaxEntLifted`. -/
@[simp, grind =] theorem toMaxEntLifted_covU (w : UDCFeedbackTrajectory d d' T) :
    w.toMaxEntLifted.covU = w.covU := by rfl
/-- Control-mean projection of `toMaxEntLifted`. -/
@[simp, grind =] theorem toMaxEntLifted_v (w : UDCFeedbackTrajectory d d' T) :
    w.toMaxEntLifted.v = w.v := by rfl
/-- Lifted gain-covariance projection of `toMaxEntLifted`. -/
@[simp, grind =] theorem toMaxEntLifted_S (w : UDCFeedbackTrajectory d d' T) (s : Fin (T - 1)) :
    w.toMaxEntLifted.S s = w.K s * w.cov (stepCurrIdx s) := by rfl
/-- Lifted feedback second-moment projection of `toMaxEntLifted`. -/
@[simp, grind =] theorem toMaxEntLifted_Y (w : UDCFeedbackTrajectory d d' T) (s : Fin (T - 1)) :
    w.toMaxEntLifted.Y s = w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ := by rfl
end UDCFeedbackTrajectory
namespace MaxEntUDCLiftedTrajectory
/-- Inverse MaxEnt covariance-steering map recovering `K_s = S_s * (cov s)⁻¹`. -/
noncomputable def toFeedback (z : MaxEntUDCLiftedTrajectory d d' T) :
    UDCFeedbackTrajectory d d' T :=
  ⟨z.m, z.cov, z.v, fun s ↦ z.S s * (z.cov (stepCurrIdx s))⁻¹, z.covU⟩
/-- Unfolding of `MaxEntUDCLiftedTrajectory.toFeedback`. -/
theorem toFeedback_def (z : MaxEntUDCLiftedTrajectory d d' T) :
    z.toFeedback = ⟨z.m, z.cov, z.v, fun s ↦ z.S s * (z.cov (stepCurrIdx s))⁻¹, z.covU⟩ := by rfl
/-- State-mean projection of `toFeedback`. -/
@[simp, grind =] theorem toFeedback_m (z : MaxEntUDCLiftedTrajectory d d' T) :
    z.toFeedback.m = z.m := by rfl
/-- State-covariance projection of `toFeedback`. -/
@[simp, grind =] theorem toFeedback_cov (z : MaxEntUDCLiftedTrajectory d d' T) :
    z.toFeedback.cov = z.cov := by rfl
/-- Control-mean projection of `toFeedback`. -/
@[simp, grind =] theorem toFeedback_v (z : MaxEntUDCLiftedTrajectory d d' T) :
    z.toFeedback.v = z.v := by rfl
/-- Feedback-gain projection of `toFeedback`. -/
@[simp, grind =] theorem toFeedback_K (z : MaxEntUDCLiftedTrajectory d d' T) (s : Fin (T - 1)) :
    z.toFeedback.K s = z.S s * (z.cov (stepCurrIdx s))⁻¹ := by rfl
/-- Control-innovation-covariance projection of `toFeedback`. -/
@[simp, grind =] theorem toFeedback_covU (z : MaxEntUDCLiftedTrajectory d d' T) :
    z.toFeedback.covU = z.covU := by rfl
end MaxEntUDCLiftedTrajectory
/-- Forward lifting maps any feasible `UDCFeedbackTrajectory` with `∀ s, (w.covU s).PosDef` to a
rank-tight `IsFeasibleMaxEntReform` trajectory and satisfies `w.toMaxEntLifted.toFeedback = w`. -/
theorem IsFeasibleUDCFeedback.toMaxEntLifted_mem_and_left_inv [NeZero T]
    {sys : LinearControlSystem d d'} {w : UDCFeedbackTrajectory d d' T}
    (hw : IsFeasibleUDCFeedback sys w) (hwU : ∀ s : Fin (T - 1), (w.covU s).PosDef) :
    IsFeasibleMaxEntReform sys w.toMaxEntLifted ∧ w.toMaxEntLifted.toFeedback = w := by
  have hz_rel : IsPosDefMaxEntRelaxed sys w.toMaxEntLifted := by
    refine ⟨⟨by simpa using hw.mean_step, fun s ↦ ?_, fun s ↦ ?_⟩,
      by simpa using hw.posDef_cov_init, by simpa using hw.posDef_cov_term, by simpa using hwU⟩
    · have hsym := (Matrix.isHermitian_iff_isSymm.mp
        (hw.posSemidef_cov (stepCurrIdx s)).isHermitian).eq
      simp only [UDCFeedbackTrajectory.toMaxEntLifted_cov, UDCFeedbackTrajectory.toMaxEntLifted_S,
        UDCFeedbackTrajectory.toMaxEntLifted_Y, UDCFeedbackTrajectory.toMaxEntLifted_covU,
        hw.cov_step s, Matrix.transpose_add, Matrix.transpose_mul, hsym, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_assoc]; abel
    · have hS := hw.posSemidef_cov (stepCurrIdx s)
      have hsym := (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq
      let L : Matrix (Fin d' ⊕ Fin d) (Fin d' ⊕ Fin d) ℝ := Matrix.fromBlocks 1 (w.K s) 0 1
      have hcong : L * Matrix.fromBlocks 0 0 0 (w.cov (stepCurrIdx s)) * Lᴴ =
          Matrix.fromBlocks (w.toMaxEntLifted.Y s) (w.toMaxEntLifted.S s)
            (w.toMaxEntLifted.S s)ᵀ (w.toMaxEntLifted.cov (stepCurrIdx s)) := by
        simp only [L, UDCFeedbackTrajectory.toMaxEntLifted_Y,
          UDCFeedbackTrajectory.toMaxEntLifted_S, UDCFeedbackTrajectory.toMaxEntLifted_cov,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
          Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_mul, hsym,
          Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero,
          zero_add, Matrix.mul_assoc]
      exact hcong ▸ (Matrix.posSemidef_fromBlocks_zero_iff.mpr
        ⟨PosSemidef.zero, hS⟩).mul_mul_conjTranspose_same L
  have hpd_cov : ∀ t : Fin T, (w.cov t).PosDef := fun t ↦ by simpa using hz_rel.posDef_cov t
  refine ⟨⟨hz_rel, fun s ↦ ?_⟩, UDCFeedbackTrajectory.ext rfl rfl rfl (funext fun s ↦ ?_) rfl⟩
  · have hpd := hpd_cov (stepCurrIdx s)
    have hunit : IsUnit (w.cov (stepCurrIdx s)).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
    have hsym := (Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian).eq
    simp only [UDCFeedbackTrajectory.toMaxEntLifted_Y, UDCFeedbackTrajectory.toMaxEntLifted_S,
      UDCFeedbackTrajectory.toMaxEntLifted_cov, Matrix.transpose_mul, hsym]
    rw [Matrix.mul_assoc (w.K s) (w.cov (stepCurrIdx s)) (w.cov (stepCurrIdx s))⁻¹,
      Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one, ← Matrix.mul_assoc]
  · have hunit : IsUnit (w.cov (stepCurrIdx s)).det :=
      isUnit_iff_ne_zero.mpr (hpd_cov (stepCurrIdx s)).det_pos.ne'
    simp only [MaxEntUDCLiftedTrajectory.toFeedback_K, UDCFeedbackTrajectory.toMaxEntLifted_S,
      UDCFeedbackTrajectory.toMaxEntLifted_cov, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
/-- Inverse lifting maps any `IsFeasibleMaxEntReform` trajectory to a feasible
`UDCFeedbackTrajectory` with `∀ s, (covU s).PosDef` and `z.toFeedback.toMaxEntLifted = z`. -/
theorem IsFeasibleMaxEntReform.toFeedback_mem_and_right_inv [NeZero T]
    {sys : LinearControlSystem d d'} {z : MaxEntUDCLiftedTrajectory d d' T}
    (hz : IsFeasibleMaxEntReform sys z) :
    (IsFeasibleUDCFeedback sys z.toFeedback ∧ ∀ s : Fin (T - 1), (z.toFeedback.covU s).PosDef) ∧
      z.toFeedback.toMaxEntLifted = z := by
  have hpd_cov := hz.relaxed.posDef_cov
  have hKS : ∀ s : Fin (T - 1), z.toFeedback.K s * z.cov (stepCurrIdx s) = z.S s := fun s ↦ by
    have hunit : IsUnit (z.cov (stepCurrIdx s)).det :=
      isUnit_iff_ne_zero.mpr (hpd_cov (stepCurrIdx s)).det_pos.ne'
    simp only [MaxEntUDCLiftedTrajectory.toFeedback_K, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  have hKY : ∀ s : Fin (T - 1),
      z.toFeedback.K s * z.cov (stepCurrIdx s) * (z.toFeedback.K s)ᵀ = z.Y s := fun s ↦ by
    have hinv_sym :=
      (Matrix.isHermitian_iff_isSymm.mp (hpd_cov (stepCurrIdx s)).inv.isHermitian).eq
    rw [hKS s, MaxEntUDCLiftedTrajectory.toFeedback_K, Matrix.transpose_mul, hinv_sym,
      ← Matrix.mul_assoc, ← hz.tight s]
  refine ⟨⟨⟨by simpa using hz.relaxed.feasible.mean_step, fun s ↦ ?_,
      by simpa using hz.relaxed.posDef_cov_init, by simpa using hz.relaxed.posDef_cov_term,
      fun s ↦ (hz.relaxed.posDef_covU s).posSemidef⟩,
    fun s ↦ by simpa using hz.relaxed.posDef_covU s⟩,
    MaxEntUDCLiftedTrajectory.ext rfl rfl rfl rfl (funext fun s ↦ by simpa using hKS s)
      (funext fun s ↦ by simpa using hKY s)⟩
  have hsym := (Matrix.isHermitian_iff_isSymm.mp (hpd_cov (stepCurrIdx s)).isHermitian).eq
  have hSTK : z.cov (stepCurrIdx s) * (z.toFeedback.K s)ᵀ = (z.S s)ᵀ := by
    have h := congrArg Matrix.transpose (hKS s); rwa [Matrix.transpose_mul, hsym] at h
  simp only [MaxEntUDCLiftedTrajectory.toFeedback_cov, MaxEntUDCLiftedTrajectory.toFeedback_covU]
  rw [hz.relaxed.feasible.cov_step s, ← hKY s, ← hSTK, ← hKS s]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]; abel
/-- **Exact equivalence between nondegenerate Gaussian feedback trajectories and rank-tight
lifted MaxEnt UDC trajectories**. -/
noncomputable def maxEntFeedbackReformEquiv [NeZero T] (sys : LinearControlSystem d d') :
    {w : UDCFeedbackTrajectory d d' T //
      IsFeasibleUDCFeedback sys w ∧ ∀ s : Fin (T - 1), (w.covU s).PosDef} ≃
    {z : MaxEntUDCLiftedTrajectory d d' T // IsFeasibleMaxEntReform sys z} where
  toFun w := ⟨w.1.toMaxEntLifted, (w.2.1.toMaxEntLifted_mem_and_left_inv w.2.2).1⟩
  invFun z := ⟨z.1.toFeedback, z.2.toFeedback_mem_and_right_inv.1⟩
  left_inv w := Subtype.ext (w.2.1.toMaxEntLifted_mem_and_left_inv w.2.2).2
  right_inv z := Subtype.ext z.2.toFeedback_mem_and_right_inv.2
end LiftedMaxEnt
section PaperFormulasAndErrata
variable {d d' T : ℕ}
/-- Literal source inner cost for the Gaussian-reduced problem omitting the dimension constant. -/
noncomputable def maxEntGaussPaperInnerCost [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ : ℝ) (w : UDCFeedbackTrajectory d d' T) : ℝ :=
  (∑ s : Fin (T - 1), (‖w.v s‖ ^ 2 + (w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ).trace +
      (w.covU s).trace - (ε / 2) * Real.log (w.covU s).det)) +
    γ * udcEndpointMeanCost ref (w.m (initialIdx T)) (w.m (terminalIdx T)) +
    γ * udcEndpointCovCost ref (w.cov (initialIdx T)) (w.cov (terminalIdx T))
/-- Unfolding of `maxEntGaussPaperInnerCost`. -/
theorem maxEntGaussPaperInnerCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ : ℝ) (w : UDCFeedbackTrajectory d d' T) :
    maxEntGaussPaperInnerCost ref ε γ w = (∑ s : Fin (T - 1),
        (‖w.v s‖ ^ 2 + (w.K s * w.cov (stepCurrIdx s) * (w.K s)ᵀ).trace + (w.covU s).trace -
          (ε / 2) * Real.log (w.covU s).det)) +
      γ * udcEndpointMeanCost ref (w.m (initialIdx T)) (w.m (terminalIdx T)) +
      γ * udcEndpointCovCost ref (w.cov (initialIdx T)) (w.cov (terminalIdx T)) := by rfl
/-- Literal source total objective for the Gaussian-reduced problem with `+ γ * uotPsi`. -/
noncomputable def maxEntGaussPaperTotalCost [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ c : ℝ) (w : UDCFeedbackTrajectory d d' T) : ℝ :=
  c * maxEntGaussPaperInnerCost ref ε γ w + γ * uotPsi ref γ c
/-- Unfolding of `maxEntGaussPaperTotalCost`. -/
theorem maxEntGaussPaperTotalCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ c : ℝ) (w : UDCFeedbackTrajectory d d' T) :
    maxEntGaussPaperTotalCost ref ε γ c w =
      c * maxEntGaussPaperInnerCost ref ε γ w + γ * uotPsi ref γ c := by rfl
/-- Literal source inner cost for the lifted reformulation and Schur relaxation. -/
noncomputable def maxEntReformPaperInnerCost [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) : ℝ :=
  (∑ s : Fin (T - 1),
      (‖z.v s‖ ^ 2 + (z.Y s).trace + (z.covU s).trace - ε * Real.log (z.covU s).det)) +
    γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
    γ * udcEndpointCovCost ref (z.cov (initialIdx T)) (z.cov (terminalIdx T))
/-- Unfolding of `maxEntReformPaperInnerCost`. -/
theorem maxEntReformPaperInnerCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) :
    maxEntReformPaperInnerCost ref ε γ z = (∑ s : Fin (T - 1),
        (‖z.v s‖ ^ 2 + (z.Y s).trace + (z.covU s).trace - ε * Real.log (z.covU s).det)) +
      γ * udcEndpointMeanCost ref (z.m (initialIdx T)) (z.m (terminalIdx T)) +
      γ * udcEndpointCovCost ref (z.cov (initialIdx T)) (z.cov (terminalIdx T)) := by rfl
/-- Literal source total cost for the lifted reformulation and Schur relaxation. -/
noncomputable def maxEntReformPaperTotalCost [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ c : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) : ℝ :=
  c * maxEntReformPaperInnerCost ref ε γ z + γ * uotPsi ref γ c
/-- Unfolding of `maxEntReformPaperTotalCost`. -/
theorem maxEntReformPaperTotalCost_def [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ c : ℝ) (z : MaxEntUDCLiftedTrajectory d d' T) :
    maxEntReformPaperTotalCost ref ε γ c z =
      c * maxEntReformPaperInnerCost ref ε γ z + γ * uotPsi ref γ c := by rfl
/-- Algebraic discrepancy between `maxEntFeedbackTotalCost` and `maxEntGaussPaperTotalCost`. -/
theorem maxEntFeedbackTotalCost_sub_paper [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ c : ℝ) (w : UDCFeedbackTrajectory d d' T) :
    maxEntFeedbackTotalCost ref ε γ c w - maxEntGaussPaperTotalCost ref ε γ c w =
      -c * ((T - 1 : ℕ) : ℝ) * (ε / 2) * (d' : ℝ) * (1 + Real.log (2 * Real.pi)) +
        (1 - γ) * uotPsi ref γ c := by
  have hinner : maxEntFeedbackInnerCost ref ε γ w - maxEntGaussPaperInnerCost ref ε γ w =
      -((T - 1 : ℕ) : ℝ) * (ε / 2) * (d' : ℝ) * (1 + Real.log (2 * Real.pi)) := by
    rw [maxEntFeedbackInnerCost_def, maxEntGaussPaperInnerCost_def]
    have hdiff : ∀ a b m : ℝ, (a + m) - (b + m) = a - b := fun _ _ _ ↦ by ring
    rw [hdiff, hdiff, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun s _ ↦
      (by ring : _ - _ = -((ε / 2) * (d' : ℝ) * (1 + log (2 * π))))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [maxEntFeedbackTotalCost_def, maxEntGaussPaperTotalCost_def]; linear_combination c * hinner
/-- Algebraic discrepancy between `maxEntGaussPaperTotalCost` and `maxEntReformPaperTotalCost`. -/
theorem maxEntGaussPaperTotalCost_sub_reformPaper [NeZero T] (ref : ReferenceGaussianPair d)
    (ε γ c : ℝ) (w : UDCFeedbackTrajectory d d' T) :
    maxEntGaussPaperTotalCost ref ε γ c w -
        maxEntReformPaperTotalCost ref ε γ c w.toMaxEntLifted =
      c * (ε / 2) * ∑ s : Fin (T - 1), Real.log (w.covU s).det := by
  have hinner : maxEntGaussPaperInnerCost ref ε γ w -
      maxEntReformPaperInnerCost ref ε γ w.toMaxEntLifted =
      (ε / 2) * ∑ s : Fin (T - 1), Real.log (w.covU s).det := by
    rw [maxEntGaussPaperInnerCost_def, maxEntReformPaperInnerCost_def]
    simp only [UDCFeedbackTrajectory.toMaxEntLifted_v, UDCFeedbackTrajectory.toMaxEntLifted_Y,
      UDCFeedbackTrajectory.toMaxEntLifted_covU, UDCFeedbackTrajectory.toMaxEntLifted_m,
      UDCFeedbackTrajectory.toMaxEntLifted_cov]
    have hdiff : ∀ a b m : ℝ, (a + m) - (b + m) = a - b := fun _ _ _ ↦ by ring
    rw [hdiff, hdiff, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [maxEntGaussPaperTotalCost_def, maxEntReformPaperTotalCost_def]
  linear_combination c * hinner
/-- Counterexample (`d = d' = 1, T = 2, ε = 1, γ = 2, c = 1, covU = 1`) under all standing
assumptions witnessing `maxEntUDCObjective ≠ maxEntGaussPaperTotalCost`. -/
theorem maxEntGaussPaper_discrepancy_counterexample :
    let ref := ReferenceGaussianPair.std 1; let sys := LinearControlSystem.std 1 1
    let w : UDCFeedbackTrajectory 1 1 2 := ⟨0, fun _ ↦ 1, 0, 0, fun _ ↦ 1⟩
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ IsFeasibleUDCFeedback sys w ∧ (∀ s, (w.covU s).PosDef) ∧
      IsAdmissibleUDC sys (w.initMeasure 1) w.policy ∧
      maxEntUDCObjective ref sys 1 2 (w.initMeasure 1) w.policy ≠
        ((maxEntGaussPaperTotalCost ref 1 2 1 w : ℝ) : EReal) := by
  intro ref sys w; have hA : sys.A = 1 := rfl; have hB : sys.B = 0 := rfl
  have hcα : ref.cα = 1 := rfl; have hcβ : ref.cβ = 1 := rfl
  have hcovα : ref.covα = 1 := rfl; have hcovβ : ref.covβ = 1 := rfl
  have hwU : ∀ s : Fin (2 - 1), (w.covU s).PosDef := fun _ ↦ PosDef.one
  have hw : IsFeasibleUDCFeedback sys w := ⟨fun _ ↦ by dsimp [w]; simp [hA, hB],
    fun _ ↦ by dsimp [w]; simp [hA, hB], PosDef.one, PosDef.one, fun _ ↦ PosDef.one.posSemidef⟩
  refine ⟨by norm_num, by norm_num, hw, hwU, hw.isAdmissibleUDC 1, ?_⟩
  rw [maxEntUDCObjective_feedbackTrajectory ref (by norm_num) (by norm_num) (by norm_num) hw hwU]
  intro heq; have hpsi : uotPsi ref 2 1 = -2 := by
    simp [uotPsi_def, ReferenceGaussianPair.logDetConst_def, hcα, hcβ, hcovα, hcovβ]
  have hreal := sub_eq_zero.mpr (EReal.coe_eq_coe_iff.mp heq)
  rw [maxEntFeedbackTotalCost_sub_paper, hpsi] at hreal
  have hlog_eq : Real.log (2 * Real.pi) = 3 := by norm_num at hreal; linarith
  have hexp_eq : 2 * Real.pi = Real.exp 3 := by
    rw [← Real.exp_log (by positivity : 0 < 2 * Real.pi), hlog_eq]
  have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀
    (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]) (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith [Real.pi_le_four]
/-- Counterexample (`d = d' = 1, T = 2, ε = 1, γ = 1, c = 1, covU = 2 • 1`) under all standing
assumptions witnessing `maxEntGaussPaperTotalCost ≠ maxEntReformPaperTotalCost`. -/
theorem maxEntReformPaper_half_factor_counterexample :
    let ref := ReferenceGaussianPair.std 1; let sys := LinearControlSystem.std 1 1
    let w : UDCFeedbackTrajectory 1 1 2 := ⟨0, fun _ ↦ 1, 0, 0, fun _ ↦ (2 : ℝ) • 1⟩
    (0 : ℝ) < 1 ∧ IsFeasibleUDCFeedback sys w ∧ (∀ s, (w.covU s).PosDef) ∧
      IsFeasibleMaxEntReform sys w.toMaxEntLifted ∧ maxEntGaussPaperTotalCost ref 1 1 1 w ≠
        maxEntReformPaperTotalCost ref 1 1 1 w.toMaxEntLifted := by
  intro ref sys w; have hA : sys.A = 1 := rfl; have hB : sys.B = 0 := rfl
  have hwU : ∀ s : Fin (2 - 1), (w.covU s).PosDef :=
    fun _ ↦ PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hw : IsFeasibleUDCFeedback sys w := ⟨fun _ ↦ by dsimp [w]; simp [hA, hB],
    fun _ ↦ by dsimp [w]; simp [hA, hB], PosDef.one, PosDef.one, fun s ↦ (hwU s).posSemidef⟩
  refine ⟨by norm_num, hw, hwU, (hw.toMaxEntLifted_mem_and_left_inv hwU).1, fun heq ↦ ?_⟩
  have hdiff := maxEntGaussPaperTotalCost_sub_reformPaper ref 1 1 1 w
  rw [sub_eq_zero.mpr heq, show (∑ s : Fin (2 - 1), log (w.covU s).det) = log 2 by simp [w]]
    at hdiff
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
end PaperFormulasAndErrata
end Papers.arxiv_2605_04246
