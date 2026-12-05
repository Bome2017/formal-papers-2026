module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. Schneider, Lukas Looser, Antoine
   Garin, Shuhan Liu, Daniel Kuhn, "Adversarial Training for Deep Hedging in Nonstationary
   Markets", arXiv:2610.07162 (v1), https://arxiv.org/abs/2610.07162v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07162.Defs
public import Papers.arxiv_2610_07162.DriftCoverage
public import Papers.arxiv_2610_07162.JointExpansion
public import Papers.arxiv_2610_07162.MarketRisk
public import Papers.arxiv_2610_07162.TwoBudgetReduction
public import Papers.arxiv_2610_07162.TwoBudgetSet
public import Papers.arxiv_2610_07162.UniformOTExpansion
public import Papers.arxiv_2610_07162.WrapAlgorithms

/-!
# First-Order Accuracy of the Structured Two-Budget WRAP Adversary

This module proves the small-budget step-size asymptotics, eventual two-budget admissibility,
expected-loss Taylor expansion, and first-order optimality of the structured Optimal
Transport--$\phi$-divergence WRAP adversary of `arXiv:2610.07162v1` under standard Lean axioms,
without assuming Borel measurability of the trajectory space $\Xi$:

1. **Small-$\tau$ linear-tilt asymptotics**: exact $\sqrt{2\tau} / (\sqrt{\phi''(1)}\,\sigma_w)$
   asymptotic of `tiltStep`, convergence of `structuredMultipliers` to $\mathbf{1}$ in
   `smallReweightSet`, and first-order expansion of the reweighted empirical mean under
   `structuredWeights` across both positive- and zero-dispersion regimes.
2. **Admissibility and expected-loss expansion of `structuredAttackLaw`**: eventual trajectory
   membership $\widehat X_n \in \Xi$, eventual feasibility in `twoBudgetBall`, transport-term
   linearization, continuity of `transportSensitivity` along `structuredWeights`, and the joint
   first-order expected-loss expansion as $(\varepsilon, \tau) \to (0, 0)$ in $[0, \infty)^2$.
3. **First-order optimality and single-budget specializations**: joint first-order accuracy of
   `structuredAttackLaw` against `twoBudgetRobustValue` (and its `dhLoss` specialization), together
   with pure-Wasserstein ($\tau = 0$) and pure-$\phi$-divergence ($\varepsilon = 0$) optimality
   corollaries against `wassersteinRobustValueReal` and `pureReweightValue`.
4. **End-to-end nonstationary deep-hedging synthesis**: simultaneous instantiation of drift-aware
   coverage and next-period risk dominance, the joint OT--$\phi$ sensitivity expansion, and
   first-order attack optimality on a concrete multi-period ($d = 2, r = 1, T = 2, N = 3, k = 1,
   p = 2$) nonstationary financial market.

## Main declarations

* `Papers.arxiv_2610_07162.tiltStep_asymptotic`,
  `Papers.arxiv_2610_07162.tiltStep_asymptotic_nhdsGT`,
  `Papers.arxiv_2610_07162.structuredWeights_mean_expansion`
* `Papers.arxiv_2610_07162.eventually_structuredAttackLaw_mem_twoBudgetBall`,
  `Papers.arxiv_2610_07162.integral_structuredAttackLaw_expansion`
* `Papers.arxiv_2610_07162.structured_phi_ot_first_order_attack`,
  `Papers.arxiv_2610_07162.structured_phi_ot_first_order_attack_dhLoss`,
  `Papers.arxiv_2610_07162.wasserstein_oneStep_attack_first_order_optimal`,
  `Papers.arxiv_2610_07162.phi_oneStep_attack_first_order_optimal`
* `Papers.arxiv_2610_07162.nonstationary_deep_hedging_end_to_end_witness`

## Source correspondence

* `arxiv-main-v1.tex` (`arXiv:2610.07162v1`):
  `\label{thm:structured_phi_ot_first_order_attack_main}`,
  `\label{eq:structured_two_budget_phidiv}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_07162

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Small-$\tau$ Asymptotics of `tiltStep` and `structuredWeights` -/

section TiltStepAsymptotics

variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}

private lemma tiltStep_eq (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) (τ : ℝ) :
    tiltStep ϕ w X f τ =
      if 0 < weightedLossStd w X f then sSup (tiltStepFeasibleSet ϕ w X f τ) else 0 := rfl

private lemma structuredMultipliers_eq (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) (τ : ℝ)
    (n : Fin N) :
    structuredMultipliers ϕ w X f τ n =
      if 0 < weightedLossStd w X f then 1 + tiltStep ϕ w X f τ * centeredLoss w X f n else 1 := rfl

private lemma structuredWeights_eq (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) (τ : ℝ)
    (n : Fin N) :
    structuredWeights ϕ w X f τ n = w n * structuredMultipliers ϕ w X f τ n := rfl

/-- **Small-budget asymptotic of the optimal linear tilt step on $\mathcal{N}_{\ge 0}(0)$.** When
$\phi$ is locally regular, $w \in \Delta_N$, and $\sigma_w > 0$, the maximal feasible tilt step
satisfies $\alpha_\tau = \sqrt{2\tau} / (\sqrt{\phi''(1)}\,\sigma_w) + o(\sqrt{\tau})$ as
$\tau \to 0$ in $[0, \infty)$. -/
theorem tiltStep_asymptotic {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) {f : WeightedTrajectory κ lam p → ℝ}
    (hσ : 0 < weightedLossStd w X f) :
    (fun τ : ℝ ↦ tiltStep ϕ w X f τ -
      Real.sqrt (2 * τ) / (Real.sqrt (entropySecondDerivAtOne ϕ) * weightedLossStd w X f))
      =o[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  rw [isLittleO_iff]; intro c hc
  let σ := weightedLossStd w X f
  let c₂ := entropySecondDerivAtOne ϕ
  have hc₂ : 0 < c₂ := hreg.secondDeriv_pos
  let ψ : ℝ → ℝ := fun z ↦ 1 / (σ * Real.sqrt (c₂ / 2 + z))
  have hψ0 : ψ 0 = Real.sqrt 2 / (Real.sqrt c₂ * σ) := by
    dsimp only [ψ]
    rw [add_zero, Real.sqrt_div hc₂.le 2]
    field_simp [(Real.sqrt_pos.mpr hc₂).ne', (Real.sqrt_pos.mpr zero_lt_two).ne', hσ.ne']
  have hcont : ContinuousAt ψ 0 :=
    continuousAt_const.div (continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)))
      (by rw [add_zero]; exact (mul_pos hσ (Real.sqrt_pos.mpr (half_pos hc₂))).ne')
  obtain ⟨r, hr_pos, hr_bd⟩ := Metric.continuousAt_iff.mp hcont c hc
  let ζ : ℝ := min (r / 2) (c₂ / 4)
  have hζ_pos : 0 < ζ := lt_min (half_pos hr_pos) (by positivity)
  have hζ_mem : ζ ∈ Set.Ioo (0 : ℝ) (c₂ / 2) :=
    ⟨hζ_pos, (min_le_right _ _).trans_lt (by linarith)⟩
  have hζ_lt_r : ζ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hbd_up : ψ (-ζ) - ψ 0 ≤ c := by
    have hd := (hr_bd (x := -ζ) (by simpa [Real.dist_eq, abs_of_pos hζ_pos] using hζ_lt_r)).le
    rw [Real.dist_eq] at hd
    exact (le_abs_self _).trans hd
  have hbd_low : -c ≤ ψ ζ - ψ 0 := by
    have hd := (hr_bd (x := ζ) (by simpa [Real.dist_eq, abs_of_pos hζ_pos] using hζ_lt_r)).le
    rw [Real.dist_eq] at hd
    exact (abs_le.mp hd).1
  filter_upwards [self_mem_nhdsWithin,
    eventually_sqrt_div_mem_tiltStepFeasibleSet hreg hw X hσ hζ_mem,
    eventually_le_sqrt_div_of_mem_tiltStepFeasibleSet hreg hw X hσ hζ_mem]
    with τ (hτ0 : 0 ≤ τ) ⟨hfeas_low, _⟩ hle_up
  have hgreatest := isGreatest_tiltStep hreg.isEntropy hw hσ τ
  have hlow : ψ ζ * Real.sqrt τ ≤ tiltStep ϕ w X f τ := by
    simpa [ψ, σ, c₂, div_eq_inv_mul, mul_comm] using hgreatest.2 hfeas_low
  have hup : tiltStep ϕ w X f τ ≤ ψ (-ζ) * Real.sqrt τ := by
    simpa [ψ, σ, c₂, sub_eq_add_neg, div_eq_inv_mul, mul_comm] using hle_up _ hgreatest.1
  have hmain_term : Real.sqrt (2 * τ) / (Real.sqrt c₂ * σ) = ψ 0 * Real.sqrt τ := by
    rw [hψ0, Real.sqrt_mul zero_le_two τ, div_mul_eq_mul_div]
  have hsqrt_nn : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsqrt_nn]
  change |tiltStep ϕ w X f τ - Real.sqrt (2 * τ) / (Real.sqrt c₂ * σ)| ≤ c * Real.sqrt τ
  rw [hmain_term]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hbd_low hsqrt_nn]
  · linarith [mul_le_mul_of_nonneg_right hbd_up hsqrt_nn]

/-- **Small-budget asymptotic of `tiltStep` on $\mathcal{N}_{> 0}(0)$.** -/
theorem tiltStep_asymptotic_nhdsGT {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) {f : WeightedTrajectory κ lam p → ℝ}
    (hσ : 0 < weightedLossStd w X f) :
    (fun τ : ℝ ↦ tiltStep ϕ w X f τ -
      Real.sqrt (2 * τ) / (Real.sqrt (entropySecondDerivAtOne ϕ) * weightedLossStd w X f))
      =o[𝓝[>] (0 : ℝ)] Real.sqrt :=
  (tiltStep_asymptotic hreg hw X hσ).mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- Right-continuity of `tiltStep` at $\tau = 0$: $\alpha_\tau \to 0$ as $\tau \to 0$ in
$[0, \infty)$ for every loss $f$. -/
theorem tendsto_tiltStep_zero {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    Tendsto (tiltStep ϕ w X f) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  by_cases hσ : 0 < weightedLossStd w X f
  · have hc₂ : 0 < entropySecondDerivAtOne ϕ := hreg.secondDeriv_pos
    have hζ : entropySecondDerivAtOne ϕ / 4 ∈ Set.Ioo (0 : ℝ) (entropySecondDerivAtOne ϕ / 2) :=
      ⟨by positivity, by linarith⟩
    have hsqrt0 : Tendsto (fun τ : ℝ ↦ Real.sqrt τ /
        (weightedLossStd w X f * Real.sqrt (entropySecondDerivAtOne ϕ / 2 -
          entropySecondDerivAtOne ϕ / 4))) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).div_const _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt0
      (Eventually.of_forall fun τ ↦ tiltStep_nonneg hreg.isEntropy hw X f τ) ?_
    filter_upwards [eventually_le_sqrt_div_of_mem_tiltStepFeasibleSet hreg hw X hσ hζ] with τ hle
    exact hle _ (tiltStep_mem_feasibleSet hreg.isEntropy hw hσ τ)
  · have heq : tiltStep ϕ w X f = fun _ ↦ 0 := by ext τ; simp [tiltStep_eq, hσ]
    rw [heq]; exact tendsto_const_nhds

/-- For every $\delta > 0$, `structuredMultipliers` eventually lies in `smallReweightSet w δ` as
$\tau \to 0$ in $[0, \infty)$. -/
theorem eventually_structuredMultipliers_mem_smallReweightSet {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ : ℝ in 𝓝[≥] (0 : ℝ), structuredMultipliers ϕ w X f τ ∈ smallReweightSet w δ := by
  let Y_max : ℝ := (∑ m : Fin N, |centeredLoss w X f m|) + 1
  have hY_pos : 0 < Y_max :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  have hev := (tendsto_tiltStep_zero hreg hw X f).eventually (gt_mem_nhds (div_pos hδ hY_pos))
  filter_upwards [hev] with τ hτ
  have ha := structuredMultipliers_mem_anchorReweightSet hreg.isEntropy hw X f τ
  refine ⟨ha.1, ha.2.1, fun n ↦ ?_⟩
  rw [structuredMultipliers_eq]
  split_ifs with hσ
  · have hα_nn : 0 ≤ tiltStep ϕ w X f τ := tiltStep_nonneg hreg.isEntropy hw X f τ
    have hYn : |centeredLoss w X f n| ≤ Y_max :=
      (Finset.single_le_sum (f := fun m ↦ |centeredLoss w X f m|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ n)).trans (le_add_of_nonneg_right zero_le_one)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hα_nn]
    exact (mul_le_mul hτ.le hYn (abs_nonneg _) (div_pos hδ hY_pos).le).trans_eq
      (div_mul_cancel₀ δ hY_pos.ne')
  · simp [hδ.le]

/-- Exact algebraic identity $\sum_n \widehat w_n f(X_n) = \bar L_w + \alpha_\tau \sigma_w^2$
holding across both $\sigma_w > 0$ and $\sigma_w = 0$. -/
theorem sum_structuredWeights_mul_eq (ϕ : ℝ → ℝ≥0∞) {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (X : Fin N → WeightedTrajectory κ lam p)
    (f : WeightedTrajectory κ lam p → ℝ) (τ : ℝ) :
    ∑ n : Fin N, structuredWeights ϕ w X f τ n * f (X n) =
      weightedLossMean w X f + tiltStep ϕ w X f τ * weightedLossStd w X f ^ 2 := by
  by_cases hσ : 0 < weightedLossStd w X f
  · have hterm (n : Fin N) : structuredWeights ϕ w X f τ n * f (X n) =
        w n * weightedLossMean w X f +
          (1 + tiltStep ϕ w X f τ * weightedLossMean w X f) * (w n * centeredLoss w X f n) +
          tiltStep ϕ w X f τ * (w n * centeredLoss w X f n ^ 2) := by
      rw [structuredWeights_eq, structuredMultipliers_eq,
        ite_eq_left_iff.mpr fun h ↦ absurd hσ h, centeredLoss_def]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw.sum_eq_one,
      one_mul, sum_centeredLoss_eq_zero hw X f, mul_zero, add_zero,
      sum_centeredLoss_sq_eq_sq_weightedLossStd hw X f]
  · simp_rw [structuredWeights_eq, structuredMultipliers_eq,
      ite_eq_right_iff.mpr fun h ↦ absurd h hσ, mul_one, tiltStep_eq,
      ite_eq_right_iff.mpr fun h ↦ absurd h hσ, zero_mul, add_zero]
    rfl

/-- **Small-budget expansion of the reweighted empirical mean under `structuredWeights`.** For any
locally regular entropy function $\phi$, simplex weights $w \in \Delta_N$, and loss $f$,
$\sum_n \widehat w_n f(X_n) = \bar L_w + \sqrt{2 / \phi''(1)}\,\sigma_w \sqrt{\tau} +
o(\sqrt{\tau})$ as $\tau \to 0$ in $[0, \infty)$. -/
theorem structuredWeights_mean_expansion {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    (fun τ : ℝ ↦ (∑ n : Fin N, structuredWeights ϕ w X f τ n * f (X n)) -
      (weightedLossMean w X f +
        Real.sqrt (2 / entropySecondDerivAtOne ϕ) * weightedLossStd w X f * Real.sqrt τ))
      =o[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  let σ := weightedLossStd w X f
  let c₂ := entropySecondDerivAtOne ϕ
  have hc₂ : 0 < c₂ := hreg.secondDeriv_pos
  have hσ_nn : 0 ≤ σ := by dsimp only [σ]; rw [weightedLossStd_def]; exact Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hσ_nn with hσ0 | hσ_pos
  · have heq : (fun τ : ℝ ↦ (∑ n : Fin N, structuredWeights ϕ w X f τ n * f (X n)) -
        (weightedLossMean w X f + Real.sqrt (2 / c₂) * σ * Real.sqrt τ)) = 0 := by
      ext τ; simp only [Pi.zero_apply, sum_structuredWeights_mul_eq ϕ hw X f τ]
      change weightedLossMean w X f + tiltStep ϕ w X f τ * σ ^ 2 -
        (weightedLossMean w X f + Real.sqrt (2 / c₂) * σ * Real.sqrt τ) = 0
      rw [← hσ0]; ring
    rw [heq]; exact isLittleO_zero _ _
  · refine ((tiltStep_asymptotic hreg hw X hσ_pos).const_mul_left (σ ^ 2)).congr'
      (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [sum_structuredWeights_mul_eq ϕ hw X f τ]
    have hlin : σ ^ 2 * (Real.sqrt (2 * τ) / (Real.sqrt c₂ * σ)) =
        Real.sqrt (2 / c₂) * σ * Real.sqrt τ := by
      rw [Real.sqrt_mul zero_le_two τ, Real.sqrt_div zero_le_two c₂]
      field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr hc₂).ne']
    change σ ^ 2 * (tiltStep ϕ w X f τ - Real.sqrt (2 * τ) / (Real.sqrt c₂ * σ)) =
      weightedLossMean w X f + tiltStep ϕ w X f τ * σ ^ 2 -
        (weightedLossMean w X f + Real.sqrt (2 / c₂) * σ * Real.sqrt τ)
    linarith

end TiltStepAsymptotics

/-! ### 2. Eventual Admissibility and Expected-Loss Expansion of `structuredAttackLaw` -/

section AttackExpansion

variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ} {Param : Type*}
  {ϕ : ℝ → ℝ≥0∞} {Ξ : Set (WeightedTrajectory κ lam p)}
  {X : Fin N → WeightedTrajectory κ lam p} {w : Fin N → ℝ}
  {L : Param → WeightedTrajectory κ lam p → ℝ}

/-- Expected loss of any function $f$ under `structuredAttackLaw` equals the weighted finite sum
$\sum_n \widehat w_n f(\widehat X_n)$. -/
theorem integral_structuredAttackLaw_eq_sum (hϕ : IsEntropyFunction ϕ)
    (hw : MeasureTheory.IsWeightVec w) (X : Fin N → WeightedTrajectory κ lam p)
    (f : WeightedTrajectory κ lam p → ℝ) (ε τ : ℝ) :
    ∫ x, f x ∂(structuredAttackLaw κ lam p ϕ w X f ε τ) =
      ∑ n : Fin N, structuredWeights ϕ w X f τ n * f (structuredPaths κ lam p ϕ w X f ε τ n) := by
  rw [structuredAttackLaw_def,
    MeasureTheory.integral_finiteProbMeasure _ (isWeightVec_structuredWeights hϕ hw X f τ).nonneg f]
  simp_rw [smul_eq_mul]

/-- **Eventual path-space admissibility of `structuredPaths`.** Under local entropy regularity,
$p \in (1, \infty)$, positive path weights $\kappa_t, \lambda_i > 0$, $w \in \Delta_N$, and
`LossRegularity Ξ X L`, all perturbed trajectories $\widehat X_n$ eventually lie in $\Xi$ as
$(\varepsilon, \tau) \to (0, 0)$ in $[0, \infty)^2$. -/
theorem eventually_structuredPaths_mem
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) :
    ∀ᶠ q : ℝ × ℝ in 𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0),
      ∀ n : Fin N, structuredPaths κ lam p ϕ w X (L ϑ) q.1 q.2 n ∈ Ξ := by
  rw [nhdsWithin_prod_eq]
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hε := perturbation_loss_expansion hp hκ hlam hw hreg_loss ϑ hδ zero_lt_one
  have hτ := eventually_structuredMultipliers_mem_smallReweightSet hreg hw X (L ϑ) hδ.1
  filter_upwards [Filter.prod_mem_prod hε hτ] with ⟨ε, τ⟩ ⟨hpert, ha_small⟩ n
  rw [structuredPaths_eq_transportPerturbedPath]
  exact (hpert (structuredMultipliers ϕ w X (L ϑ) τ)
    (smallReweightSet_subset_supportSmallReweightSet w (1 / 2) ha_small)).1 n

/-- **Eventual two-budget admissibility of `structuredAttackLaw`.** Under local entropy regularity,
$p \in (1, \infty)$, positive path weights $\kappa_t, \lambda_i > 0$, $w \in \Delta_N$, and
`LossRegularity Ξ X L`, eventually $\widehat\eta_{\varepsilon,\tau} \in
\mathcal{B}_{\varepsilon,\tau}(\mu_w)$ for $(\varepsilon, \tau) \to (0, 0)$ in $[0, \infty)^2$. -/
theorem eventually_structuredAttackLaw_mem_twoBudgetBall
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) :
    ∀ᶠ q : ℝ × ℝ in 𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0),
      structuredAttackLaw κ lam p ϕ w X (L ϑ) q.1 q.2 ∈
        twoBudgetBall p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) q.1 q.2 := by
  have hX : ∀ n : Fin N, X n ∈ Ξ := fun n ↦ interior_subset (hreg_loss.mem_interior n)
  have hnn : ∀ᶠ q : ℝ × ℝ in 𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0), 0 ≤ q.1 :=
    eventually_mem_nhdsWithin.mono fun _ hq ↦ hq.1
  filter_upwards [hnn, eventually_structuredPaths_mem hreg hp hκ hlam hw hreg_loss ϑ]
    with ⟨ε, τ⟩ hε0 hXHat
  exact structuredAttackLaw_mem_twoBudgetBall_of_mem hp hκ hlam hreg.isEntropy hw hX (L ϑ) hε0 τ
    hXHat

/-- **Transport-step linearization of `structuredAttackLaw`.** As $(\varepsilon, \tau) \to (0, 0)$
in $[0, \infty)^2$, $\mathbb{E}_{\widehat\eta_{\varepsilon,\tau}}[L_\vartheta(X)] =
\sum_n \widehat w_n L_\vartheta(X_n) + \varepsilon \Upsilon_{\widehat w}(\vartheta) +
o(\varepsilon)$. -/
theorem integral_structuredAttackLaw_sub_reweighted_expansion
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) :
    (fun q : ℝ × ℝ ↦
      (∫ x, L ϑ x ∂(structuredAttackLaw κ lam p ϕ w X (L ϑ) q.1 q.2)) -
        ((∑ n : Fin N, structuredWeights ϕ w X (L ϑ) q.2 n * L ϑ (X n)) +
          q.1 * transportSensitivity κ lam p (structuredWeights ϕ w X (L ϑ) q.2) X (L ϑ)))
      =o[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0)] Prod.fst := by
  rw [isLittleO_iff]; intro c hc
  rw [nhdsWithin_prod_eq]
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hε := perturbation_loss_expansion hp hκ hlam hw hreg_loss ϑ hδ hc
  have hτ := eventually_structuredMultipliers_mem_smallReweightSet hreg hw X (L ϑ) hδ.1
  filter_upwards [Filter.prod_mem_prod (Filter.inter_mem self_mem_nhdsWithin hε) hτ]
    with ⟨ε, τ⟩ ⟨⟨(hε0 : 0 ≤ ε), hpert⟩, ha_small⟩
  simp only [Set.mem_ofPred_eq] at hpert ha_small ⊢
  have hbd := (hpert (structuredMultipliers ϕ w X (L ϑ) τ)
    (smallReweightSet_subset_supportSmallReweightSet w (1 / 2) ha_small)).2
  rw [integral_structuredAttackLaw_eq_sum hreg.isEntropy hw X (L ϑ) ε τ,
    structuredPaths_eq_transportPerturbedPath, sub_add_eq_sub_sub, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hε0]
  exact hbd

/-- Right-continuity of `transportSensitivity` along `structuredWeights` as $\tau \to 0$ in
$[0, \infty)$: $\Upsilon_{\widehat w} \to \Upsilon_w$. -/
theorem tendsto_transportSensitivity_structuredWeights
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (X : Fin N → WeightedTrajectory κ lam p)
    (f : WeightedTrajectory κ lam p → ℝ) :
    Tendsto (fun τ : ℝ ↦ transportSensitivity κ lam p (structuredWeights ϕ w X f τ) X f)
      (𝓝[≥] (0 : ℝ)) (𝓝 (transportSensitivity κ lam p w X f)) := by
  rw [Metric.tendsto_nhds]; intro c hc
  let q_exp := conjugateExp p
  let Υ_w := transportSensitivity κ lam p w X f
  let γ : ℝ → ℝ := fun z ↦ ((1 + z) ^ (1 / q_exp) - 1) * Υ_w
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hcont_γ : ContinuousAt γ 0 :=
    (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).sub
      continuousAt_const).mul continuousAt_const
  obtain ⟨r_δ, hr_δ_pos, hr_δ_bd⟩ := Metric.continuousAt_iff.mp hcont_γ (c / 2) (half_pos hc)
  let δ : ℝ := min (r_δ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_δ_pos) (by norm_num)
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ_pos, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hδ_lt : δ < r_δ := (min_le_left _ _).trans_lt (half_lt_self hr_δ_pos)
  filter_upwards [eventually_structuredMultipliers_mem_smallReweightSet hreg hw X f hδ_pos]
    with τ ha_small
  obtain ⟨hlow, hup⟩ := transportSensitivity_mul_bounds_of_mem_supportSmallReweightSet
    hp hκ hlam hw hδ (smallReweightSet_subset_supportSmallReweightSet w δ ha_small) X f
  have hb1 := (hr_δ_bd (x := -δ) (by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt)).le
  have hb2 := (hr_δ_bd (x := δ) (by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt)).le
  rw [Real.dist_eq, hγ0, sub_zero] at hb1 hb2
  dsimp only [γ, q_exp] at hb1 hb2
  rw [← sub_eq_add_neg] at hb1
  change dist (transportSensitivity κ lam p
    (fun n ↦ w n * structuredMultipliers ϕ w X f τ n) X f) Υ_w < c
  rw [Real.dist_eq]
  refine (abs_le.mpr ⟨by linarith [(abs_le.mp hb1).1],
    by linarith [(abs_le.mp hb2).2]⟩).trans_lt (half_lt_self hc)

/-- **Joint first-order expected-loss expansion of `structuredAttackLaw`.** Under local entropy
regularity, $p \in (1, \infty)$, $\kappa_t, \lambda_i > 0$, $w \in \Delta_N$, and
`LossRegularity Ξ X L`, as $(\varepsilon, \tau) \to (0, 0)$ in $[0, \infty)^2$,
$\mathbb{E}_{\widehat\eta_{\varepsilon,\tau}}[L_\vartheta(X)] = \bar L_w(\vartheta) +
\Upsilon_w(\vartheta)\varepsilon + \sqrt{2 / \phi''(1)}\,\sigma_w(\vartheta)\sqrt{\tau} +
o(\varepsilon + \sqrt{\tau})$. -/
theorem integral_structuredAttackLaw_expansion
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) :
    (fun q : ℝ × ℝ ↦
      (∫ x, L ϑ x ∂(structuredAttackLaw κ lam p ϕ w X (L ϑ) q.1 q.2)) -
        (weightedLossMean w X (L ϑ) + transportSensitivity κ lam p w X (L ϑ) * q.1 +
          Real.sqrt (2 / entropySecondDerivAtOne ϕ) * weightedLossStd w X (L ϑ) *
            Real.sqrt q.2))
      =o[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0)]
      (fun q : ℝ × ℝ ↦ q.1 + Real.sqrt q.2) := by
  rw [isLittleO_iff]; intro c hc
  have hot := (isLittleO_iff.mp
    (integral_structuredAttackLaw_sub_reweighted_expansion hreg hp hκ hlam hw hreg_loss ϑ))
    (half_pos hc)
  have hsens := (Metric.tendsto_nhds.mp
    (tendsto_transportSensitivity_structuredWeights hreg hp hκ hlam hw X (L ϑ)))
    (c / 2) (half_pos hc)
  have hrew := (isLittleO_iff.mp (structuredWeights_mean_expansion hreg hw X (L ϑ))) hc
  rw [nhdsWithin_prod_eq] at hot ⊢
  filter_upwards [hot, Filter.prod_mem_prod self_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin (Filter.inter_mem hsens hrew))]
    with ⟨ε, τ⟩ h1 ⟨(hε0 : 0 ≤ ε), (hτ0 : 0 ≤ τ), h2, h3⟩
  simp only [Set.mem_ofPred_eq] at h1 h2 h3 ⊢
  have hsqrt_nn : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hε0] at h1
  rw [Real.dist_eq] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsqrt_nn] at h3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hε0 hsqrt_nn)]
  have hsens_prod : |ε * (transportSensitivity κ lam p
      (structuredWeights ϕ w X (L ϑ) τ) X (L ϑ) - transportSensitivity κ lam p w X (L ϑ))| ≤
      (c / 2) * ε := by
    rw [abs_mul, abs_of_nonneg hε0, mul_comm (c / 2) ε]
    exact mul_le_mul_of_nonneg_left h2.le hε0
  have hsplit : (∫ x, L ϑ x ∂(structuredAttackLaw κ lam p ϕ w X (L ϑ) ε τ)) -
      (weightedLossMean w X (L ϑ) + transportSensitivity κ lam p w X (L ϑ) * ε +
        Real.sqrt (2 / entropySecondDerivAtOne ϕ) * weightedLossStd w X (L ϑ) * Real.sqrt τ) =
      ((∫ x, L ϑ x ∂(structuredAttackLaw κ lam p ϕ w X (L ϑ) ε τ)) -
        ((∑ n : Fin N, structuredWeights ϕ w X (L ϑ) τ n * L ϑ (X n)) +
          ε * transportSensitivity κ lam p (structuredWeights ϕ w X (L ϑ) τ) X (L ϑ))) +
      ε * (transportSensitivity κ lam p (structuredWeights ϕ w X (L ϑ) τ) X (L ϑ) -
        transportSensitivity κ lam p w X (L ϑ)) +
      ((∑ n : Fin N, structuredWeights ϕ w X (L ϑ) τ n * L ϑ (X n)) -
        (weightedLossMean w X (L ϑ) +
          Real.sqrt (2 / entropySecondDerivAtOne ϕ) * weightedLossStd w X (L ϑ) *
            Real.sqrt τ)) := by ring
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)

end AttackExpansion

/-! ### 3. First-Order Optimality of the Structured WRAP Adversary and Axis Specializations -/

section FirstOrderAttackOptimality

variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ} {Param : Type*}
  {ϕ : ℝ → ℝ≥0∞} {Ξ : Set (WeightedTrajectory κ lam p)}
  {X : Fin N → WeightedTrajectory κ lam p} {w : Fin N → ℝ}
  {L : Param → WeightedTrajectory κ lam p → ℝ}

/-- **First-order accuracy of the structured OT--$\phi$ adversary.** Suppose $\phi$ is locally
regular, $p \in (1, \infty)$, $\kappa_t, \lambda_i > 0$, $w \in \Delta_N$, and
`LossRegularity Ξ X L` holds. For every parameter $\vartheta$, eventually
$\widehat\eta_{\varepsilon,\tau} \in \mathcal{B}_{\varepsilon,\tau}(\mu_w)$ and
$V_\vartheta(\varepsilon, \tau) - \mathbb{E}_{X \sim \widehat\eta_{\varepsilon,\tau}}
[L_\vartheta(X)] = o(\varepsilon + \sqrt{\tau})$ as $(\varepsilon, \tau) \to (0, 0)$ in
$[0, \infty)^2$. -/
theorem structured_phi_ot_first_order_attack
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) :
    (∀ᶠ q : ℝ × ℝ in 𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0),
      structuredAttackLaw κ lam p ϕ w X (L ϑ) q.1 q.2 ∈
        twoBudgetBall p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) q.1 q.2) ∧
    ((fun q : ℝ × ℝ ↦
      twoBudgetRobustValue p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) (L ϑ) q.1 q.2 -
        ∫ x, L ϑ x ∂(structuredAttackLaw κ lam p ϕ w X (L ϑ) q.1 q.2))
      =o[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0)]
      (fun q : ℝ × ℝ ↦ q.1 + Real.sqrt q.2)) := by
  refine ⟨eventually_structuredAttackLaw_mem_twoBudgetBall hreg hp hκ hlam hw hreg_loss ϑ, ?_⟩
  have hV := two_budget_joint_first_order_expansion hreg hp hκ hlam hw hreg_loss ϑ
  have hI := integral_structuredAttackLaw_expansion hreg hp hκ hlam hw hreg_loss ϑ
  exact (hV.sub hI).congr' (Eventually.of_forall fun q ↦ by dsimp only; ring) EventuallyEq.rfl

/-- **First-order accuracy of the structured OT--$\phi$ adversary for `dhLoss`.** Direct
specialization of `structured_phi_ot_first_order_attack` to the deep-hedging loss
$\ell_{\mathrm{DH}}(\vartheta; X) = m + \ell(-\mathrm{PnL}(\theta, X) - m)$. -/
theorem structured_phi_ot_first_order_attack_dhLoss {r k : ℕ} {hr : r ≤ d} {p₀ : ℝ}
    {δ_arch : HedgingArchitecture r d T k} {Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ} {ℓ : ℝ → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w)
    (hreg_loss : LossRegularity Ξ X
      (fun ϑ : (Fin T → Fin k → ℝ) × ℝ ↦ dhLoss hr p₀ δ_arch Φ ℓ ϑ ∘ WeightedTrajectory.toRaw))
    (ϑ : (Fin T → Fin k → ℝ) × ℝ) :
    (∀ᶠ q : ℝ × ℝ in 𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0),
      structuredAttackLaw κ lam p ϕ w X
        (dhLoss hr p₀ δ_arch Φ ℓ ϑ ∘ WeightedTrajectory.toRaw) q.1 q.2 ∈
        twoBudgetBall p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) q.1 q.2) ∧
    ((fun q : ℝ × ℝ ↦
      twoBudgetRobustValue p ϕ Ξ (MeasureTheory.finiteProbMeasure X w)
        (dhLoss hr p₀ δ_arch Φ ℓ ϑ ∘ WeightedTrajectory.toRaw) q.1 q.2 -
        ∫ x, (dhLoss hr p₀ δ_arch Φ ℓ ϑ ∘ WeightedTrajectory.toRaw) x ∂
          (structuredAttackLaw κ lam p ϕ w X
            (dhLoss hr p₀ δ_arch Φ ℓ ϑ ∘ WeightedTrajectory.toRaw) q.1 q.2))
      =o[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0)]
      (fun q : ℝ × ℝ ↦ q.1 + Real.sqrt q.2)) :=
  structured_phi_ot_first_order_attack hreg hp hκ hlam hw hreg_loss ϑ

/-- At $\tau = 0$, `structuredAttackLaw` reduces to the pure-transport empirical law on
`transportPerturbedPath` with baseline weights $w$. -/
@[simp]
theorem structuredAttackLaw_zero_tau (hreg : IsLocallyRegularEntropy ϕ)
    (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (f : WeightedTrajectory κ lam p → ℝ) (ε : ℝ) :
    structuredAttackLaw κ lam p ϕ w X f ε 0 =
      MeasureTheory.finiteProbMeasure (transportPerturbedPath κ lam p w X f ε) w := by
  rw [structuredAttackLaw_def, structuredPaths_eq_transportPerturbedPath,
    structuredWeights_zero_tau hreg]

/-- At $\varepsilon = 0$, `structuredAttackLaw` reduces to the pure-reweighting empirical law on
unperturbed anchors $X$ with weights `structuredWeights`. -/
@[simp]
theorem structuredAttackLaw_zero_eps (κ : Fin (T + 1) → ℝ) (lam : Fin d → ℝ) (p : ℝ)
    (ϕ : ℝ → ℝ≥0∞) (w : Fin N → ℝ) (X : Fin N → WeightedTrajectory κ lam p)
    (f : WeightedTrajectory κ lam p → ℝ) (τ : ℝ) :
    structuredAttackLaw κ lam p ϕ w X f 0 τ =
      MeasureTheory.finiteProbMeasure X (structuredWeights ϕ w X f τ) := by
  rw [structuredAttackLaw_def, structuredPaths_zero_eps]

/-- **Pure-Wasserstein ($\tau = 0$) first-order attack optimality.** Along $\tau = 0$, the one-step
transport adversary eventually lies in `wassersteinBall` and attains `wassersteinRobustValueReal`
up to $o(\varepsilon)$ as $\varepsilon \to 0$ in $[0, \infty)$. -/
theorem wasserstein_oneStep_attack_first_order_optimal
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) :
    (∀ᶠ ε : ℝ in 𝓝[≥] (0 : ℝ),
      structuredAttackLaw κ lam p ϕ w X (L ϑ) ε 0 ∈
        wassersteinBall p Ξ (MeasureTheory.finiteProbMeasure X w) ε) ∧
    ((fun ε : ℝ ↦
      wassersteinRobustValueReal p Ξ (MeasureTheory.finiteProbMeasure X w) (L ϑ) ε -
        ∫ x, L ϑ x ∂(structuredAttackLaw κ lam p ϕ w X (L ϑ) ε 0))
      =o[𝓝[≥] (0 : ℝ)] id) := by
  have hμ : IsProbOn Ξ (MeasureTheory.finiteProbMeasure X w) :=
    isProbOn_finiteProbMeasure hw fun n ↦ interior_subset (hreg_loss.mem_interior n)
  have htend : Tendsto (fun ε : ℝ ↦ (ε, (0 : ℝ))) (𝓝[≥] (0 : ℝ))
      (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 ≤ ε) ↦ ⟨hε, le_rfl⟩)
  obtain ⟨hmem_joint, ho_joint⟩ :=
    structured_phi_ot_first_order_attack hreg hp hκ hlam hw hreg_loss ϑ
  refine ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, htend.eventually hmem_joint] with ε (hε : 0 ≤ ε) hmem
    rwa [← twoBudgetBall_zero_tau_eq_wassersteinBall hp hreg hμ hε]
  · refine (ho_joint.comp_tendsto htend).congr' ?_ (Eventually.of_forall fun ε ↦ by simp)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 ≤ ε)
    dsimp only [Function.comp_apply]
    rw [twoBudgetRobustValue_def, wassersteinRobustValueReal_def,
      twoBudgetBall_zero_tau_eq_wassersteinBall hp hreg hμ hε]

/-- **Pure-$\phi$-divergence ($\varepsilon = 0$) first-order attack optimality.** Along
$\varepsilon = 0$, the linear-tilt reweighting adversary belongs to `anchorReweightSet` for all
$\tau$ and attains `pureReweightValue` up to $o(\sqrt{\tau})$ as $\tau \to 0$ in $[0, \infty)$. -/
theorem phi_oneStep_attack_first_order_optimal
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    (∀ τ : ℝ, structuredMultipliers ϕ w X f τ ∈ anchorReweightSet ϕ w τ) ∧
    ((fun τ : ℝ ↦ pureReweightValue ϕ w (fun n ↦ f (X n)) τ -
        ∑ n : Fin N, structuredWeights ϕ w X f τ n * f (X n))
      =o[𝓝[≥] (0 : ℝ)] Real.sqrt) ∧
    ((fun τ : ℝ ↦ pureReweightValue ϕ w (fun n ↦ f (X n)) τ -
        ∫ x, f x ∂(structuredAttackLaw κ lam p ϕ w X f 0 τ))
      =o[𝓝[≥] (0 : ℝ)] Real.sqrt) := by
  have hsum_opt : (fun τ : ℝ ↦ pureReweightValue ϕ w (fun n ↦ f (X n)) τ -
      ∑ n : Fin N, structuredWeights ϕ w X f τ n * f (X n)) =o[𝓝[≥] (0 : ℝ)] Real.sqrt :=
    ((phi_reweighting_expansion hreg hw X f).sub
      (structuredWeights_mean_expansion hreg hw X f)).congr'
      (Eventually.of_forall fun τ ↦ by dsimp only; ring) EventuallyEq.rfl
  refine ⟨structuredMultipliers_mem_anchorReweightSet hreg.isEntropy hw X f, hsum_opt, ?_⟩
  refine hsum_opt.congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [integral_structuredAttackLaw_eq_sum hreg.isEntropy hw X f 0 τ, structuredPaths_zero_eps]

end FirstOrderAttackOptimality

/-! ### 4. End-to-End Nonstationary Deep-Hedging Synthesis -/

section EndToEndSynthesis

private lemma witnessKappa_eq : witnessKappa = ![1, 1, 1] := rfl
private lemma witnessLam_eq : witnessLam = ![1, 2] := rfl

private lemma witnessKappa_pos_all (t : Fin 3) : 0 < witnessKappa t := by
  rw [witnessKappa_eq]; fin_cases t <;> norm_num

private lemma witnessLam_pos_all (i : Fin 2) : 0 < witnessLam i := by
  rw [witnessLam_eq]; fin_cases i <;> norm_num

/-- **End-to-end nonstationary deep-hedging synthesis.** Inhabits a concrete multi-period,
multi-feature ($d = 2, r = 1, T = 2, N = 3, k = 1, p = 2$) financial market on which all standing
assumptions, positive drift and sensitivity statistics, $(1 - \beta)$ drift-aware next-period risk
dominance, the joint two-budget OT--$\phi$ sensitivity expansion, and first-order optimality of
`structuredAttackLaw` hold simultaneously. -/
theorem nonstationary_deep_hedging_end_to_end_witness :
    let hr : 1 ≤ 2 := by decide
    ∃ (Ξ : Set (WeightedTrajectory witnessKappa witnessLam 2))
      (Ω : Type) (_ : MeasurableSpace Ω) (P₀ : Measure Ω) (_ : IsProbabilityMeasure P₀)
      (P : Fin 4 → Measure (WeightedTrajectory witnessKappa witnessLam 2))
      (X_rv : Fin 3 → Ω → WeightedTrajectory witnessKappa witnessLam 2)
      (ϱ p₀ : ℝ) (δ_arch : HedgingArchitecture 1 2 2 1) (Φ : (Fin 2 → Fin 3 → ℝ) → ℝ)
      (X_obs : Fin 3 → WeightedTrajectory witnessKappa witnessLam 2) (w : Fin 3 → ℝ)
      (ϑ₀ : (Fin 2 → Fin 1 → ℝ) × ℝ),
      let L_dh : (Fin 2 → Fin 1 → ℝ) × ℝ →
          WeightedTrajectory witnessKappa witnessLam 2 → ℝ :=
        fun ϑ ↦ dhLoss hr p₀ δ_arch Φ (entropicOCELoss 1) ϑ ∘ WeightedTrajectory.toRaw
      (IsPathSpace Ξ ∧ 0 < Metric.diam Ξ) ∧
      (NonstationarySamplingDrift P₀ Ξ P X_rv ϱ ∧ 0 < ϱ ∧
        0 < (TauCeti.wassersteinEDist ∞ (P 0) (P 1)).toReal) ∧
      (IsOCELoss (entropicOCELoss 1) ∧ IsLocallyRegularEntropy klEntropy) ∧
      LossRegularity Ξ X_obs L_dh ∧
      (MeasureTheory.IsWeightVec w ∧ w 0 < w 2 ∧ 1 < effSampleSize w ∧
        0 < weightedLossStd w X_obs (L_dh ϑ₀) ∧
        0 < transportSensitivity witnessKappa witnessLam 2 w X_obs (L_dh ϑ₀)) ∧
      (∃ c₁ > 0, ∃ c₂ > 0, ∃ ν ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∀ β ∈ Set.Ioo (0 : ℝ) 1,
          let ε_cal := calibratedRadius 2 c₁ c₂ ν ϱ w β
          let E_cov : Set Ω := {ω | P (Fin.last 3) ∈
            wassersteinBall 2 Ξ (MeasureTheory.finiteProbMeasure (fun n ↦ X_rv n ω) w) ε_cal}
          1 - β ≤ P₀.real E_cov ∧
            ∀ ω ∈ E_cov, ∀ ϑ : (Fin 2 → Fin 1 → ℝ) × ℝ,
              ∫ x, L_dh ϑ x ∂(P (Fin.last 3)) ≤
                wassersteinRobustValueReal 2 Ξ
                  (MeasureTheory.finiteProbMeasure (fun n ↦ X_rv n ω) w) (L_dh ϑ) ε_cal) ∧
      ((fun q : ℝ × ℝ ↦
          twoBudgetRobustValue 2 klEntropy Ξ (MeasureTheory.finiteProbMeasure X_obs w)
            (L_dh ϑ₀) q.1 q.2 -
            (weightedLossMean w X_obs (L_dh ϑ₀) +
              transportSensitivity witnessKappa witnessLam 2 w X_obs (L_dh ϑ₀) * q.1 +
              Real.sqrt (2 / entropySecondDerivAtOne klEntropy) *
                weightedLossStd w X_obs (L_dh ϑ₀) * Real.sqrt q.2))
        =o[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0)]
        (fun q : ℝ × ℝ ↦ q.1 + Real.sqrt q.2)) ∧
      ((∀ᶠ q : ℝ × ℝ in 𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0),
          structuredAttackLaw witnessKappa witnessLam 2 klEntropy w X_obs (L_dh ϑ₀) q.1 q.2 ∈
            twoBudgetBall 2 klEntropy Ξ (MeasureTheory.finiteProbMeasure X_obs w) q.1 q.2) ∧
        ((fun q : ℝ × ℝ ↦
            twoBudgetRobustValue 2 klEntropy Ξ (MeasureTheory.finiteProbMeasure X_obs w)
              (L_dh ϑ₀) q.1 q.2 -
              ∫ x, L_dh ϑ₀ x ∂
                (structuredAttackLaw witnessKappa witnessLam 2 klEntropy w X_obs
                  (L_dh ϑ₀) q.1 q.2))
          =o[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0)]
          (fun q : ℝ × ℝ ↦ q.1 + Real.sqrt q.2))) := by
  intro hr
  obtain ⟨Ξ, Ω, mΩ, P₀, hP₀, P, X_rv, ϱ, p₀, δ_arch, Φ, X_obs, w, ϑ₀,
    hΞ_diam, hdrift_info, hℓ_ϕ, hreg_loss, hw_stats⟩ := exists_nonstationary_market_joint_witness
  obtain ⟨c₁, hc₁, c₂, hc₂, ν, hν, hrisk⟩ :=
    drift_aware_next_period_risk_real 6 one_lt_two (Metric.diam Ξ)
  refine ⟨Ξ, Ω, mΩ, P₀, hP₀, P, X_rv, ϱ, p₀, δ_arch, Φ, X_obs, w, ϑ₀,
    hΞ_diam, hdrift_info, hℓ_ϕ, hreg_loss, hw_stats,
    ⟨c₁, hc₁, c₂, hc₂, ν, hν, fun β hβ ↦ ?_⟩,
    two_budget_ot_phi_taylor_dhLoss hℓ_ϕ.2 one_lt_two witnessKappa_pos_all witnessLam_pos_all
      hw_stats.1 hreg_loss ϑ₀,
    structured_phi_ot_first_order_attack_dhLoss hℓ_ϕ.2 one_lt_two witnessKappa_pos_all
      witnessLam_pos_all hw_stats.1 hreg_loss ϑ₀⟩
  obtain ⟨hcov, hdom⟩ := hrisk (d := 2) (T := 2) rfl witnessKappa_pos_all witnessLam_pos_all
    hΞ_diam.1 rfl P₀ hdrift_info.1 hw_stats.1 hβ
  refine ⟨hcov, fun ω hω ϑ ↦ hdom ω hω hr p₀ δ_arch Φ (entropicOCELoss 1) ϑ ?_⟩
  obtain ⟨B, hB⟩ := hreg_loss.bdd_on_pathSpace ϑ
  exact ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hB x hx)⟩

end EndToEndSynthesis

end Papers.arxiv_2610_07162
