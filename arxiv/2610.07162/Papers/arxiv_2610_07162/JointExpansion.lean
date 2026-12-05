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

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Constructions.SumProd
public import Papers.arxiv_2610_07162.Defs
public import Papers.arxiv_2610_07162.DualGeometry
public import Papers.arxiv_2610_07162.TwoBudgetReduction
public import Papers.arxiv_2610_07162.TwoBudgetSet
public import Papers.arxiv_2610_07162.UniformOTExpansion

/-!
# Small-Budget Reweighting Expansion and Joint First-Order OT--$\phi$ Approximation

This module formalizes the small-budget $\phi$-divergence reweighting asymptotics, linear-tilt
step bounds, and joint first-order Optimal Transport--$\phi$-divergence sensitivity expansion of
`arXiv:2610.07162v1` under standard Lean axioms, without assuming Borel measurability of the
trajectory set $\Xi$:

1. **Linear-tilt feasibility and step-size bounds**: anchor-polytope membership of feasible linear
   tilts $a_n = 1 + \alpha Y_n$ and sharp small-$\tau$ quadratic lower and upper step bounds on
   `tiltStepFeasibleSet`.
2. **Small-budget $\phi$-reweighting expansion**: objective nonemptiness, upper boundedness, and
   zero-budget evaluation of `pureReweightValue`, together with the small-$\tau$ expansion
   $R_\phi(\tau) = \bar L_w + \sqrt{2 / \phi''(1)}\,\sigma_w \sqrt{\tau} + o(\sqrt{\tau})$.
3. **Joint first-order OT--$\phi$ sensitivity expansion**: decoupling of the outer reweighting and
   inner conditional transport suprema, the joint expansion
   $V_\vartheta(\varepsilon, \tau) = \bar L_w(\vartheta) + \Upsilon_w(\vartheta)\varepsilon +
   \sqrt{2 / \phi''(1)}\,\sigma_w(\vartheta)\sqrt{\tau} + o(\varepsilon + \sqrt{\tau})$ as
   $(\varepsilon, \tau) \to (0, 0)$ in $[0, \infty)^2$, its specialization to `dhLoss`, and the
   pure-Wasserstein ($\tau = 0$) and pure-$\phi$-divergence ($\varepsilon = 0$) axis limits.

## Main declarations

* `Papers.arxiv_2610_07162.mem_anchorReweightSet_of_mem_tiltStepFeasibleSet`,
  `Papers.arxiv_2610_07162.eventually_sqrt_div_mem_tiltStepFeasibleSet`,
  `Papers.arxiv_2610_07162.eventually_le_sqrt_div_of_mem_tiltStepFeasibleSet`
* `Papers.arxiv_2610_07162.anchorReweightObjective_nonempty`,
  `Papers.arxiv_2610_07162.bddAbove_anchorReweightObjective`,
  `Papers.arxiv_2610_07162.pureReweightValue_zero`,
  `Papers.arxiv_2610_07162.phi_reweighting_expansion`,
  `Papers.arxiv_2610_07162.phi_reweighting_expansion_nhdsGT`
* `Papers.arxiv_2610_07162.twoBudgetRobustValue_sub_pureReweightValue_expansion`,
  `Papers.arxiv_2610_07162.two_budget_joint_first_order_expansion`,
  `Papers.arxiv_2610_07162.two_budget_ot_phi_taylor_dhLoss`,
  `Papers.arxiv_2610_07162.twoBudgetRobustValue_zero_tau_first_order_expansion`,
  `Papers.arxiv_2610_07162.wassersteinRobustValueReal_first_order_expansion`,
  `Papers.arxiv_2610_07162.twoBudgetRobustValue_zero_eps_first_order_expansion`

## Source correspondence

* `arxiv-main-v1.tex` (`arXiv:2610.07162v1`):
  `\label{lem:phi_reweighting_expansion}`, `\label{eq:joint-reduction-rigorous}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_07162

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Centered-Loss Identities and Linear-Tilt Step Bounds -/

section LinearTiltBounds

variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}

private lemma sum_mul_centeredLoss_eq_zero {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    ∑ n : Fin N, w n * centeredLoss w X f n = 0 := by
  simp only [centeredLoss_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hw.sum_eq_one, one_mul, weightedLossMean_def, sub_self]

private lemma sum_mul_centeredLoss_sq {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    ∑ n : Fin N, w n * (centeredLoss w X f n) ^ 2 = (weightedLossStd w X f) ^ 2 := by
  rw [weightedLossStd_def, Real.sq_sqrt (Finset.sum_nonneg fun n _ ↦
    mul_nonneg (hw.nonneg n) (sq_nonneg _))]
  rfl

private lemma sum_mul_reweight_eq_mean_add_centered {w a : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (ha_sum : ∑ n : Fin N, w n * a n = 1)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    ∑ n : Fin N, w n * a n * f (X n) =
      weightedLossMean w X f + ∑ n : Fin N, w n * (a n - 1) * centeredLoss w X f n := by
  have hsplit : ∀ n : Fin N, w n * a n * f (X n) = w n * a n * weightedLossMean w X f +
      w n * centeredLoss w X f n + w n * (a n - 1) * centeredLoss w X f n := fun n ↦ by
    rw [centeredLoss_def]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ha_sum, one_mul,
    sum_mul_centeredLoss_eq_zero hw X f, add_zero]

private lemma sum_mul_linearTilt_eq_one {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) (α : ℝ) :
    ∑ n : Fin N, w n * (1 + α * centeredLoss w X f n) = 1 := by
  have hlin : ∀ n : Fin N, w n * (1 + α * centeredLoss w X f n) =
      w n + α * (w n * centeredLoss w X f n) := fun _ ↦ by ring
  simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_mul_centeredLoss_eq_zero hw X f, mul_zero, add_zero, hw.sum_eq_one]

private lemma sum_mul_linearTilt_loss {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) (α : ℝ) :
    ∑ n : Fin N, w n * (1 + α * centeredLoss w X f n) * f (X n) =
      weightedLossMean w X f + α * (weightedLossStd w X f) ^ 2 := by
  rw [sum_mul_reweight_eq_mean_add_centered hw (sum_mul_linearTilt_eq_one hw X f α) X f]
  congr 1
  have hsq : ∀ n : Fin N, w n * (1 + α * centeredLoss w X f n - 1) * centeredLoss w X f n =
      α * (w n * (centeredLoss w X f n) ^ 2) := fun _ ↦ by ring
  simp_rw [hsq, ← Finset.mul_sum, sum_mul_centeredLoss_sq hw X f]

private lemma sum_ofReal_mul_phi_add_one_le {ϕ : ℝ → ℝ≥0∞} {w s : Fin N → ℝ} {ζ : ℝ}
    (hw : MeasureTheory.IsWeightVec w)
    (hquad : ∀ n : Fin N, ϕ (1 + s n) ≠ ⊤ ∧
      (ϕ (1 + s n)).toReal ≤ (entropySecondDerivAtOne ϕ / 2 + ζ) * (s n) ^ 2)
    (hc : 0 ≤ entropySecondDerivAtOne ϕ / 2 + ζ) :
    ∑ n : Fin N, ENNReal.ofReal (w n) * ϕ (1 + s n) ≤
      ENNReal.ofReal ((entropySecondDerivAtOne ϕ / 2 + ζ) * ∑ n : Fin N, w n * (s n) ^ 2) := by
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun n _ ↦
    mul_nonneg hc (mul_nonneg (hw.nonneg n) (sq_nonneg _))]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  obtain ⟨hfin, hup⟩ := hquad n
  rw [← mul_assoc, mul_comm _ (w n), mul_assoc, ENNReal.ofReal_mul (hw.nonneg n),
    ← ENNReal.ofReal_toReal hfin]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hup)

private lemma mul_sum_sq_le_of_sum_ofReal_mul_phi_le {ϕ : ℝ → ℝ≥0∞} {w a : Fin N → ℝ} {ζ τ : ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hτ : 0 ≤ τ)
    (hc : 0 ≤ entropySecondDerivAtOne ϕ / 2 - ζ)
    (hquad : ∀ n : Fin N, 0 < w n → ϕ (a n) ≠ ⊤ ∧
      (entropySecondDerivAtOne ϕ / 2 - ζ) * (a n - 1) ^ 2 ≤ (ϕ (a n)).toReal)
    (hdiv : ∑ n : Fin N, ENNReal.ofReal (w n) * ϕ (a n) ≤ ENNReal.ofReal τ) :
    (entropySecondDerivAtOne ϕ / 2 - ζ) * (∑ n : Fin N, w n * (a n - 1) ^ 2) ≤ τ := by
  refine (ENNReal.ofReal_le_ofReal_iff hτ).mp ?_
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun n _ ↦
    mul_nonneg hc (mul_nonneg (hw.nonneg n) (sq_nonneg _))]
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans hdiv
  rcases eq_or_lt_of_le (hw.nonneg n) with h0 | hpos
  · simp [← h0]
  · obtain ⟨hfin, hlow⟩ := hquad n hpos
    rw [← mul_assoc, mul_comm _ (w n), mul_assoc, ENNReal.ofReal_mul hpos.le]
    exact mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal hlow).trans_eq
      (ENNReal.ofReal_toReal hfin))

private lemma mem_tiltStepFeasibleSet_iff {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    {X : Fin N → WeightedTrajectory κ lam p} {f : WeightedTrajectory κ lam p → ℝ} {τ α : ℝ} :
    α ∈ tiltStepFeasibleSet ϕ w X f τ ↔
      0 ≤ α ∧ (∀ n, 0 ≤ 1 + α * centeredLoss w X f n) ∧
        ∑ n, ENNReal.ofReal (w n) * ϕ (1 + α * centeredLoss w X f n) ≤ ENNReal.ofReal τ :=
  Iff.rfl

/-- Every feasible linear-tilt step size $\alpha \in \mathrm{tiltStepFeasibleSet}\,\phi\,w\,X\,f\,
\tau$ induces an anchor multiplier vector $a_n = 1 + \alpha Y_n$ in $Q_\phi(\tau)$. -/
theorem mem_anchorReweightSet_of_mem_tiltStepFeasibleSet {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) {X : Fin N → WeightedTrajectory κ lam p}
    {f : WeightedTrajectory κ lam p → ℝ} {τ α : ℝ} (hα : α ∈ tiltStepFeasibleSet ϕ w X f τ) :
    (fun n ↦ 1 + α * centeredLoss w X f n) ∈ anchorReweightSet ϕ w τ := by
  rw [mem_tiltStepFeasibleSet_iff] at hα
  exact ⟨hα.2.1, sum_mul_linearTilt_eq_one hw X f α, hα.2.2⟩

/-- **Small-budget lower feasible tilt step.** When $\phi$ is locally regular, $\sigma_w > 0$, and
$\zeta \in (0, \phi''(1) / 2)$, the explicit step size
$\alpha_\tau = \sqrt{\tau} / (\sigma_w \sqrt{\phi''(1) / 2 + \zeta})$ eventually belongs to
`tiltStepFeasibleSet ϕ w X f τ` (and its linear tilt belongs to `anchorReweightSet ϕ w τ`) for
$\tau \in \mathcal{N}_{\ge 0}(0)$. -/
theorem eventually_sqrt_div_mem_tiltStepFeasibleSet {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) {f : WeightedTrajectory κ lam p → ℝ}
    (hσ : 0 < weightedLossStd w X f)
    {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (entropySecondDerivAtOne ϕ / 2)) :
    ∀ᶠ τ : ℝ in 𝓝[≥] (0 : ℝ),
      let α := Real.sqrt τ /
        (weightedLossStd w X f * Real.sqrt (entropySecondDerivAtOne ϕ / 2 + ζ))
      α ∈ tiltStepFeasibleSet ϕ w X f τ ∧
        (fun n ↦ 1 + α * centeredLoss w X f n) ∈ anchorReweightSet ϕ w τ := by
  obtain ⟨δ, hδ, hquad⟩ := local_quadratic_bounds_of_isLocallyRegularEntropy hreg hζ.1
  let σ := weightedLossStd w X f
  let c_up := entropySecondDerivAtOne ϕ / 2 + ζ
  have hc_up : 0 < c_up := add_pos (half_pos hreg.secondDeriv_pos) hζ.1
  let denom := σ * Real.sqrt c_up
  have hdenom : 0 < denom := mul_pos hσ (Real.sqrt_pos.mpr hc_up)
  let Y_max : ℝ := (∑ m : Fin N, |centeredLoss w X f m|) + 1
  have hY_max : 0 < Y_max := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  let r₀ := δ * denom / Y_max
  have hr₀ : 0 < r₀ := div_pos (mul_pos hδ.1 hdenom) hY_max
  refine eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset
    (Metric.ball_mem_nhds 0 (sq_pos_of_pos hr₀)) fun τ hτ (hτ0 : 0 ≤ τ) ↦ ?_)
  have hτ_le : τ ≤ r₀ ^ 2 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hτ0] at hτ
    exact hτ.le
  let α := Real.sqrt τ / denom
  have hα_nn : 0 ≤ α := div_nonneg (Real.sqrt_nonneg τ) hdenom.le
  have hsqrt_le : Real.sqrt τ ≤ r₀ := (Real.sqrt_le_sqrt hτ_le).trans_eq (Real.sqrt_sq hr₀.le)
  have hα_le : α ≤ δ / Y_max :=
    (div_le_div_of_nonneg_right hsqrt_le hdenom.le).trans_eq
      (by dsimp only [r₀]; field_simp [hdenom.ne', hY_max.ne'])
  have hs_le : ∀ n : Fin N, |α * centeredLoss w X f n| ≤ δ := fun n ↦ by
    have hYn : |centeredLoss w X f n| ≤ Y_max :=
      (Finset.single_le_sum (f := fun m ↦ |centeredLoss w X f m|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ n)).trans (le_add_of_nonneg_right zero_le_one)
    rw [abs_mul, abs_of_nonneg hα_nn]
    exact (mul_le_mul hα_le hYn (abs_nonneg _) (div_pos hδ.1 hY_max).le).trans_eq
      (div_mul_cancel₀ δ hY_max.ne')
  have hfeas : α ∈ tiltStepFeasibleSet ϕ w X f τ := by
    rw [mem_tiltStepFeasibleSet_iff]
    refine ⟨hα_nn, fun n ↦ by linarith [(abs_le.mp (hs_le n)).1, hδ.2], ?_⟩
    refine (sum_ofReal_mul_phi_add_one_le hw
      (fun n ↦ ⟨(hquad (hs_le n)).1, (hquad (hs_le n)).2.2⟩) hc_up.le).trans_eq ?_
    congr 1
    have hsum_sq : ∑ n : Fin N, w n * (α * centeredLoss w X f n) ^ 2 = α ^ 2 * σ ^ 2 := by
      have hterm : ∀ n : Fin N, w n * (α * centeredLoss w X f n) ^ 2 =
          α ^ 2 * (w n * (centeredLoss w X f n) ^ 2) := fun _ ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum, sum_mul_centeredLoss_sq hw X f]
      rfl
    rw [hsum_sq]
    dsimp only [α, denom, σ, c_up]
    rw [div_pow, mul_pow, Real.sq_sqrt hτ0, Real.sq_sqrt hc_up.le]
    field_simp [hσ.ne', hc_up.ne']; ring
  exact ⟨hfeas, mem_anchorReweightSet_of_mem_tiltStepFeasibleSet hw hfeas⟩

/-- **Small-budget upper bound on feasible tilt steps.** When $\phi$ is locally regular,
$\sigma_w > 0$, and $\zeta \in (0, \phi''(1) / 2)$, eventually for $\tau \in \mathcal{N}_{\ge 0}(0)$
every $\alpha \in \mathrm{tiltStepFeasibleSet}\,\phi\,w\,X\,f\,\tau$ satisfies
$\alpha \le \sqrt{\tau} / (\sigma_w \sqrt{\phi''(1) / 2 - \zeta})$. -/
theorem eventually_le_sqrt_div_of_mem_tiltStepFeasibleSet {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) {f : WeightedTrajectory κ lam p → ℝ}
    (hσ : 0 < weightedLossStd w X f)
    {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (entropySecondDerivAtOne ϕ / 2)) :
    ∀ᶠ τ : ℝ in 𝓝[≥] (0 : ℝ), ∀ α ∈ tiltStepFeasibleSet ϕ w X f τ,
      α ≤ Real.sqrt τ /
        (weightedLossStd w X f * Real.sqrt (entropySecondDerivAtOne ϕ / 2 - ζ)) := by
  obtain ⟨δ, hδ, hquad⟩ := local_quadratic_bounds_of_isLocallyRegularEntropy hreg hζ.1
  obtain ⟨τ₀, hτ₀_pos, hloc⟩ := abs_sub_one_le_of_mem_anchorReweightSet hw hreg hδ
  have hc_low : 0 < entropySecondDerivAtOne ϕ / 2 - ζ := sub_pos.mpr hζ.2
  have hdenom : 0 < weightedLossStd w X f * Real.sqrt (entropySecondDerivAtOne ϕ / 2 - ζ) :=
    mul_pos hσ (Real.sqrt_pos.mpr hc_low)
  refine eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hτ₀_pos)
    fun τ hτ (hτ0 : 0 ≤ τ) α hα ↦ ?_)
  have hτ_lt : τ < τ₀ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hτ0] at hτ
    exact hτ
  have ha := mem_anchorReweightSet_of_mem_tiltStepFeasibleSet hw hα
  have hvar := mul_sum_sq_le_of_sum_ofReal_mul_phi_le hw hτ0 hc_low.le
    (fun n hwn ↦ by
      have hs : |1 + α * centeredLoss w X f n - 1| ≤ δ := hloc hτ_lt ha n hwn
      obtain ⟨hfin, hlow, -⟩ := hquad hs
      rw [show 1 + (1 + α * centeredLoss w X f n - 1) = 1 + α * centeredLoss w X f n by ring]
        at hfin hlow
      exact ⟨hfin, hlow⟩) ha.2.2
  have hsum_sq : ∑ n : Fin N, w n * (1 + α * centeredLoss w X f n - 1) ^ 2 =
      α ^ 2 * (weightedLossStd w X f) ^ 2 := by
    have hterm : ∀ n : Fin N, w n * (1 + α * centeredLoss w X f n - 1) ^ 2 =
        α ^ 2 * (w n * (centeredLoss w X f n) ^ 2) := fun _ ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, sum_mul_centeredLoss_sq hw X f]
  rw [hsum_sq] at hvar
  have hsq : (α * (weightedLossStd w X f * Real.sqrt (entropySecondDerivAtOne ϕ / 2 - ζ))) ^ 2 ≤
      (Real.sqrt τ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hc_low.le, Real.sq_sqrt hτ0]
    linarith
  have hle : α * (weightedLossStd w X f * Real.sqrt (entropySecondDerivAtOne ϕ / 2 - ζ)) ≤
      Real.sqrt τ := (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg τ)).2
  exact (le_div_iff₀ hdenom).mpr hle

end LinearTiltBounds

/-! ### 2. Small-Budget Expansion of the Pure Reweighting Problem -/

section ReweightingExpansion

variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ}

/-- Nonemptiness of the anchor-reweighting objective image on $Q_\phi(\tau)$ for any entropy
function $\phi$ and weight vector $w \in \Delta_N$. -/
theorem anchorReweightObjective_nonempty {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hϕ : IsEntropyFunction ϕ) (hw : MeasureTheory.IsWeightVec w) (L : Fin N → ℝ) (τ : ℝ) :
    ((fun a : Fin N → ℝ ↦ ∑ n, w n * a n * L n) '' anchorReweightSet ϕ w τ).Nonempty :=
  (anchorReweightSet_nonempty hϕ hw).image _

/-- Upper boundedness of the anchor-reweighting objective image on $Q_\phi(\tau)$ for any weight
vector $w \in \Delta_N$. -/
theorem bddAbove_anchorReweightObjective {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (L : Fin N → ℝ) (τ : ℝ) :
    BddAbove ((fun a : Fin N → ℝ ↦ ∑ n, w n * a n * L n) '' anchorReweightSet ϕ w τ) := by
  refine ⟨∑ m : Fin N, |L m|, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hpt : ∀ n : Fin N, w n * a n * L n ≤ (w n * a n) * ∑ m : Fin N, |L m| := fun n ↦
    mul_le_mul_of_nonneg_left
      ((le_abs_self (L n)).trans (Finset.single_le_sum (fun m _ ↦ abs_nonneg (L m))
        (Finset.mem_univ n)))
      (mul_nonneg (hw.nonneg n) (ha.1 n))
  exact (Finset.sum_le_sum fun n _ ↦ hpt n).trans_eq (by rw [← Finset.sum_mul, ha.2.1, one_mul])

/-- At zero $\phi$-divergence budget $\tau = 0$, the pure reweighting value equals the baseline
weighted empirical mean $\sum_n w_n L_n$. -/
theorem pureReweightValue_zero {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w) (L : Fin N → ℝ) :
    pureReweightValue ϕ w L 0 = ∑ n, w n * L n := by
  rw [pureReweightValue_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (anchorReweightObjective_nonempty hreg.isEntropy hw L 0) ?_
    rintro _ ⟨a, ha, rfl⟩
    have hdiv := ha.2.2
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff] at hdiv
    refine le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
    rcases eq_or_lt_of_le (hw.nonneg n) with h0 | hpos
    · simp [← h0]
    · have hϕ0 : ϕ (a n) = 0 := (mul_eq_zero.mp (hdiv n (Finset.mem_univ n))).resolve_left
        (ENNReal.ofReal_pos.mpr hpos).ne'
      rw [eq_one_of_phi_eq_zero hreg (ha.1 n) hϕ0, mul_one]
  · refine le_csSup (bddAbove_anchorReweightObjective hw L 0) ⟨fun _ ↦ 1, ?_, by simp⟩
    exact ⟨fun _ ↦ zero_le_one, by simp [hw.sum_eq_one], by simp [hreg.isEntropy.map_one]⟩

private lemma weighted_cauchy_schwarz {w u v : Fin N → ℝ} (hw : ∀ n, 0 ≤ w n) :
    ∑ n : Fin N, w n * u n * v n ≤
      Real.sqrt (∑ n : Fin N, w n * u n ^ 2) * Real.sqrt (∑ n : Fin N, w n * v n ^ 2) := by
  let f : Fin N → ℝ := fun n ↦ Real.sqrt (w n) * u n
  let g : Fin N → ℝ := fun n ↦ Real.sqrt (w n) * v n
  have hfg : ∑ n : Fin N, w n * u n * v n = ∑ n : Fin N, f n * g n :=
    Finset.sum_congr rfl fun n _ ↦ by
      dsimp only [f, g]
      have hsq := Real.mul_self_sqrt (hw n)
      linear_combination u n * v n * hsq.symm
  have hf2 : ∑ n : Fin N, f n ^ 2 = ∑ n : Fin N, w n * u n ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by dsimp only [f]; rw [mul_pow, Real.sq_sqrt (hw n)]
  have hg2 : ∑ n : Fin N, g n ^ 2 = ∑ n : Fin N, w n * v n ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by dsimp only [g]; rw [mul_pow, Real.sq_sqrt (hw n)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [← hfg, hf2, hg2] at hcs
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
    ((Real.sqrt_le_sqrt hcs).trans_eq
      (Real.sqrt_mul (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hw n) (sq_nonneg _)) _)))

private lemma eventually_pureReweightValue_le_local {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ)
    {ζ : ℝ} (hζ : ζ ∈ Set.Ioo (0 : ℝ) (entropySecondDerivAtOne ϕ / 2)) :
    ∀ᶠ τ : ℝ in 𝓝[≥] (0 : ℝ),
      pureReweightValue ϕ w (fun n ↦ f (X n)) τ ≤
        weightedLossMean w X f +
          (weightedLossStd w X f / Real.sqrt (entropySecondDerivAtOne ϕ / 2 - ζ)) *
            Real.sqrt τ := by
  obtain ⟨δ, hδ, hquad⟩ := local_quadratic_bounds_of_isLocallyRegularEntropy hreg hζ.1
  obtain ⟨τ₀, hτ₀_pos, hloc⟩ := abs_sub_one_le_of_mem_anchorReweightSet hw hreg hδ
  have hc_low : 0 < entropySecondDerivAtOne ϕ / 2 - ζ := sub_pos.mpr hζ.2
  refine eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hτ₀_pos)
    fun τ hτ (hτ0 : 0 ≤ τ) ↦ ?_)
  have hτ_lt : τ < τ₀ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hτ0] at hτ
    exact hτ
  rw [pureReweightValue_def]
  refine csSup_le (anchorReweightObjective_nonempty hreg.isEntropy hw _ τ) ?_
  rintro _ ⟨a, ha, rfl⟩
  dsimp only
  rw [sum_mul_reweight_eq_mean_add_centered hw ha.2.1 X f]
  have hvar : ∑ n : Fin N, w n * (a n - 1) ^ 2 ≤ τ / (entropySecondDerivAtOne ϕ / 2 - ζ) := by
    rw [le_div_iff₀ hc_low, mul_comm]
    exact mul_sum_sq_le_of_sum_ofReal_mul_phi_le hw hτ0 hc_low.le
      (fun n hwn ↦ by
        obtain ⟨hfin, hlow, -⟩ := hquad (hloc hτ_lt ha n hwn)
        rw [add_sub_cancel] at hfin hlow
        exact ⟨hfin, hlow⟩) ha.2.2
  have hσ_nn : 0 ≤ weightedLossStd w X f := by rw [weightedLossStd_def]; exact Real.sqrt_nonneg _
  have hcs := weighted_cauchy_schwarz hw.nonneg (u := fun n ↦ a n - 1)
    (v := centeredLoss w X f)
  rw [sum_mul_centeredLoss_sq hw X f, Real.sqrt_sq hσ_nn] at hcs
  have hdev : ∑ n : Fin N, w n * (a n - 1) * centeredLoss w X f n ≤
      (weightedLossStd w X f / Real.sqrt (entropySecondDerivAtOne ϕ / 2 - ζ)) * Real.sqrt τ := by
    refine hcs.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hvar) hσ_nn).trans_eq ?_)
    rw [Real.sqrt_div hτ0]
    ring
  linarith

/-- **Small-budget expansion of the $\phi$-reweighting problem on $\mathcal{N}_{\ge 0}(0)$.** For
any locally regular entropy function $\phi$ and weight vector $w \in \Delta_N$,
$R_\phi(\tau) = \bar L_w + \sqrt{2 / \phi''(1)}\,\sigma_w \sqrt{\tau} + o(\sqrt{\tau})$ as
$\tau \to 0$ in $[0, \infty)$. -/
theorem phi_reweighting_expansion {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    (fun τ : ℝ ↦ pureReweightValue ϕ w (fun n ↦ f (X n)) τ -
      (weightedLossMean w X f +
        Real.sqrt (2 / entropySecondDerivAtOne ϕ) * weightedLossStd w X f * Real.sqrt τ))
      =o[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  let barL := weightedLossMean w X f
  let σ := weightedLossStd w X f
  let c₂ := entropySecondDerivAtOne ϕ
  have hc₂ : 0 < c₂ := hreg.secondDeriv_pos
  have hσ_nn : 0 ≤ σ := by dsimp only [σ]; rw [weightedLossStd_def]; exact Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hσ_nn with hσ0 | hσ_pos
  · have hzero_dev : ∀ a : Fin N → ℝ, ∑ n, w n * (a n - 1) * centeredLoss w X f n = 0 := fun a ↦ by
      have hsq0 : ∑ n : Fin N, w n * (centeredLoss w X f n) ^ 2 = 0 := by
        rw [sum_mul_centeredLoss_sq hw X f]
        change σ ^ 2 = 0
        rw [← hσ0]; ring
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦
        mul_nonneg (hw.nonneg n) (sq_nonneg (centeredLoss w X f n))).mp hsq0
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rcases mul_eq_zero.mp (hterm0 n (Finset.mem_univ n)) with hwn | hYn
      · simp [hwn]
      · simp [sq_eq_zero_iff.mp hYn]
    have hR_eq : ∀ τ : ℝ, pureReweightValue ϕ w (fun n ↦ f (X n)) τ = barL := fun τ ↦ by
      rw [pureReweightValue_def]
      refine le_antisymm ?_ ?_
      · refine csSup_le (anchorReweightObjective_nonempty hreg.isEntropy hw _ τ) ?_
        rintro _ ⟨a, ha, rfl⟩
        dsimp only
        rw [sum_mul_reweight_eq_mean_add_centered hw ha.2.1 X f, hzero_dev a, add_zero]
      · refine le_csSup (bddAbove_anchorReweightObjective hw _ τ)
          ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, by simp [hw.sum_eq_one],
            by simp [hreg.isEntropy.map_one]⟩, ?_⟩
        simp [barL, weightedLossMean_def]
    have heq : (fun τ : ℝ ↦ pureReweightValue ϕ w (fun n ↦ f (X n)) τ -
        (barL + Real.sqrt (2 / c₂) * σ * Real.sqrt τ)) = 0 := by
      ext τ; simp only [Pi.zero_apply, hR_eq τ, ← hσ0, mul_zero, zero_mul, add_zero, sub_self]
    rw [heq]; exact isLittleO_zero _ _
  · rw [isLittleO_iff]; intro c hc
    let ψ : ℝ → ℝ := fun z ↦ σ / Real.sqrt (c₂ / 2 + z)
    have hψ0 : ψ 0 = Real.sqrt (2 / c₂) * σ := by
      dsimp only [ψ]
      rw [add_zero, Real.sqrt_div hc₂.le 2, Real.sqrt_div zero_le_two c₂]
      field_simp [(Real.sqrt_pos.mpr hc₂).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    have hcont : ContinuousAt ψ 0 :=
      continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.add continuousAt_id))
        (by rw [add_zero]; exact (Real.sqrt_pos.mpr (half_pos hc₂)).ne')
    obtain ⟨r, hr_pos, hr_bd⟩ := Metric.continuousAt_iff.mp hcont c hc
    let ζ : ℝ := min (r / 2) (c₂ / 4)
    have hζ_pos : 0 < ζ := lt_min (half_pos hr_pos) (by positivity)
    have hζ_mem : ζ ∈ Set.Ioo (0 : ℝ) (c₂ / 2) :=
      ⟨hζ_pos, (min_le_right _ _).trans_lt (by linarith)⟩
    have hζ_lt_r : ζ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hbd_up : ψ (-ζ) - Real.sqrt (2 / c₂) * σ ≤ c := by
      have hd := (hr_bd (x := -ζ) (by simpa [Real.dist_eq, abs_of_pos hζ_pos] using hζ_lt_r)).le
      rw [Real.dist_eq, hψ0] at hd
      exact (le_abs_self _).trans hd
    have hbd_low : -c ≤ ψ ζ - Real.sqrt (2 / c₂) * σ := by
      have hd := (hr_bd (x := ζ) (by simpa [Real.dist_eq, abs_of_pos hζ_pos] using hζ_lt_r)).le
      rw [Real.dist_eq, hψ0] at hd
      exact (abs_le.mp hd).1
    filter_upwards [self_mem_nhdsWithin,
      eventually_pureReweightValue_le_local hreg hw X f hζ_mem,
      eventually_sqrt_div_mem_tiltStepFeasibleSet hreg hw X hσ_pos hζ_mem]
      with τ (hτ0 : 0 ≤ τ) hup ⟨_, ha_low⟩
    have hlow : barL + ψ ζ * Real.sqrt τ ≤ pureReweightValue ϕ w (fun n ↦ f (X n)) τ := by
      let α := Real.sqrt τ / (σ * Real.sqrt (c₂ / 2 + ζ))
      have hle_sup : ∑ n, w n * (1 + α * centeredLoss w X f n) * f (X n) ≤
          pureReweightValue ϕ w (fun n ↦ f (X n)) τ :=
        le_csSup (bddAbove_anchorReweightObjective hw _ τ) ⟨_, ha_low, rfl⟩
      refine (le_of_eq ?_).trans hle_sup
      rw [sum_mul_linearTilt_loss hw X f α]
      dsimp only [barL, α, ψ, σ, c₂]
      have hc_up : 0 < entropySecondDerivAtOne ϕ / 2 + ζ := by linarith
      field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr hc_up).ne']
    have hup' : pureReweightValue ϕ w (fun n ↦ f (X n)) τ ≤ barL + ψ (-ζ) * Real.sqrt τ := by
      simpa [ψ, barL, σ, c₂, sub_eq_add_neg] using hup
    have hsqrt_nn : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsqrt_nn]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right hbd_low hsqrt_nn
      linarith
    · have h2 := mul_le_mul_of_nonneg_right hbd_up hsqrt_nn
      linarith

/-- **Small-budget expansion of the $\phi$-reweighting problem on $\mathcal{N}_{> 0}(0)$.** -/
theorem phi_reweighting_expansion_nhdsGT {ϕ : ℝ → ℝ≥0∞} {w : Fin N → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hw : MeasureTheory.IsWeightVec w)
    (X : Fin N → WeightedTrajectory κ lam p) (f : WeightedTrajectory κ lam p → ℝ) :
    (fun τ : ℝ ↦ pureReweightValue ϕ w (fun n ↦ f (X n)) τ -
      (weightedLossMean w X f +
        Real.sqrt (2 / entropySecondDerivAtOne ϕ) * weightedLossStd w X f * Real.sqrt τ))
      =o[𝓝[>] (0 : ℝ)] Real.sqrt :=
  (phi_reweighting_expansion hreg hw X f).mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

end ReweightingExpansion

/-! ### 3. Joint First-Order OT--$\phi$ Sensitivity Expansion and Single-Budget Limits -/

section JointExpansion

variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p : ℝ} {Param : Type*}
  {ϕ : ℝ → ℝ≥0∞} {Ξ : Set (WeightedTrajectory κ lam p)}
  {X : Fin N → WeightedTrajectory κ lam p} {w : Fin N → ℝ}
  {L : Param → WeightedTrajectory κ lam p → ℝ}

private lemma abs_csSup_sub_csSup_sub_le {α : Type*} {S : Set α} (hS : S.Nonempty)
    {F A : α → ℝ} (hF : BddAbove (F '' S)) (hA : BddAbove (A '' S)) {b C : ℝ}
    (hpt : ∀ a ∈ S, |F a - A a - b| ≤ C) :
    |sSup (F '' S) - sSup (A '' S) - b| ≤ C := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hA_le : sSup (A '' S) ≤ sSup (F '' S) - b + C := by
      refine csSup_le (hS.image A) ?_
      rintro _ ⟨a, ha, rfl⟩
      have hF_le : F a ≤ sSup (F '' S) := le_csSup hF (Set.mem_image_of_mem F ha)
      linarith [(abs_le.mp (hpt a ha)).1]
    linarith
  · have hF_le : sSup (F '' S) ≤ sSup (A '' S) + b + C := by
      refine csSup_le (hS.image F) ?_
      rintro _ ⟨a, ha, rfl⟩
      have hA_le : A a ≤ sSup (A '' S) := le_csSup hA (Set.mem_image_of_mem A ha)
      linarith [(abs_le.mp (hpt a ha)).2]
    linarith

/-- **Joint decoupling of outer reweighting and inner OT sensitivity.** Under local entropy
regularity, $p \in (1, \infty)$, positive path-metric weights, and `LossRegularity`,
$V_\vartheta(\varepsilon, \tau) - R_\phi(\tau) - \Upsilon_w(\vartheta)\varepsilon = o(\varepsilon)$
as $(\varepsilon, \tau) \to (0, 0)$ in $[0, \infty)^2$. -/
theorem twoBudgetRobustValue_sub_pureReweightValue_expansion
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) :
    (fun q : ℝ × ℝ ↦
      twoBudgetRobustValue p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) (L ϑ) q.1 q.2 -
        pureReweightValue ϕ w (fun n ↦ L ϑ (X n)) q.2 -
        transportSensitivity κ lam p w X (L ϑ) * q.1)
      =o[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0)] Prod.fst := by
  rw [isLittleO_iff]; intro c hc
  rw [nhdsWithin_prod_eq]
  have hX : ∀ n, X n ∈ Ξ := fun n ↦ interior_subset (hreg_loss.mem_interior n)
  let q_exp := conjugateExp p
  let Υ_w := transportSensitivity κ lam p w X (L ϑ)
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
  have hΥ_diff : ∀ a ∈ supportSmallReweightSet w δ,
      |transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ) - Υ_w| ≤ c / 2 := fun a ha ↦ by
    obtain ⟨hlow, hup⟩ := transportSensitivity_mul_bounds_of_mem_supportSmallReweightSet
      hp hκ hlam hw hδ ha X (L ϑ)
    have hb1 := (hr_δ_bd (x := -δ) (by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt)).le
    have hb2 := (hr_δ_bd (x := δ)
      (by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt)).le
    rw [Real.dist_eq, hγ0, sub_zero] at hb1 hb2
    dsimp only [γ, q_exp] at hb1 hb2
    rw [← sub_eq_add_neg] at hb1
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hb1).1], by linarith [(abs_le.mp hb2).2]⟩
  obtain ⟨τ₀, hτ₀_pos, hloc⟩ := abs_sub_one_le_of_mem_anchorReweightSet hw hreg hδ
  have hτ_ev : ∀ᶠ τ : ℝ in 𝓝[≥] (0 : ℝ), anchorReweightSet ϕ w τ ⊆ supportSmallReweightSet w δ :=
    eventually_nhdsWithin_iff.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hτ₀_pos)
      fun τ hτ (hτ0 : 0 ≤ τ) a ha ↦ ⟨ha.1, ha.2.1, hloc (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hτ0] at hτ
        exact hτ) ha⟩)
  have hε_ot := (isLittleO_iff.mp
    (uniform_ot_supportSmallReweight_expansion hp hκ hlam hw hreg_loss ϑ hδ)) (half_pos hc)
  filter_upwards [Filter.prod_mem_prod (Filter.inter_mem self_mem_nhdsWithin hε_ot) hτ_ev]
    with ⟨ε, τ⟩ ⟨⟨(hε0 : 0 ≤ ε), hε_sup⟩, hsub_τ⟩
  simp only [Set.mem_ofPred_eq] at hε_sup hsub_τ ⊢
  rw [two_budget_exact_reduction hp hreg.isEntropy hw hX (hreg_loss.measurable_loss ϑ)
    (hreg_loss.bdd_on_pathSpace ϑ), pureReweightValue_def]
  let err : (Fin N → ℝ) → ℝ := fun a ↦ |innerTransportValue p Ξ X w a (L ϑ) ε -
    ∑ n, w n * a n * L ϑ (X n) - ε * transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ)|
  have h1_mem := smallReweightSet_subset_supportSmallReweightSet w δ
    (ones_mem_smallReweightSet hw hδ.1.le)
  have hbdd_err := bddAbove_abs_innerTransportValue_error_supportSmallReweightSet
    hp hκ hlam hw hreg_loss ϑ hδ ε
  have hsup_nn : 0 ≤ sSup (err '' supportSmallReweightSet w δ) :=
    (abs_nonneg _).trans (le_csSup hbdd_err (Set.mem_image_of_mem err h1_mem))
  dsimp only [err] at hsup_nn
  rw [Real.norm_eq_abs, abs_of_nonneg hsup_nn, id_eq, Real.norm_eq_abs, abs_of_nonneg hε0] at hε_sup
  have hpt : ∀ a ∈ anchorReweightSet ϕ w τ,
      |innerTransportValue p Ξ X w a (L ϑ) ε - ∑ n, w n * a n * L ϑ (X n) - Υ_w * ε| ≤ c * ε := by
    intro a ha
    have ha_small := hsub_τ ha
    have herr_le : err a ≤ (c / 2) * ε :=
      (le_csSup hbdd_err (Set.mem_image_of_mem err ha_small)).trans hε_sup
    have hsens_le : |ε * (transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ) - Υ_w)| ≤
        (c / 2) * ε := by
      rw [abs_mul, abs_of_nonneg hε0, mul_comm (c / 2) ε]
      exact mul_le_mul_of_nonneg_left (hΥ_diff a ha_small) hε0
    have hsplit : innerTransportValue p Ξ X w a (L ϑ) ε - ∑ n, w n * a n * L ϑ (X n) - Υ_w * ε =
        (innerTransportValue p Ξ X w a (L ϑ) ε - ∑ n, w n * a n * L ϑ (X n) -
          ε * transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ)) +
        ε * (transportSensitivity κ lam p (fun n ↦ w n * a n) X (L ϑ) - Υ_w) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by dsimp only [err] at herr_le; linarith)
  have hmain := abs_csSup_sub_csSup_sub_le (anchorReweightSet_nonempty hreg.isEntropy hw)
    (bddAbove_outerReweight_innerTransportValue_image hp hw hX (hreg_loss.bdd_on_pathSpace ϑ))
    (bddAbove_anchorReweightObjective hw _ τ) hpt
  simpa [Real.norm_eq_abs, abs_of_nonneg hε0, Υ_w] using hmain

/-- **Joint first-order OT--$\phi$ sensitivity approximation.** Suppose $\phi$ is locally regular,
$p \in (1, \infty)$, $\kappa_t, \lambda_i > 0$, $w \in \Delta_N$, and `LossRegularity Ξ X L` holds.
For every parameter $\vartheta$, as $(\varepsilon, \tau) \to (0, 0)$ in $[0, \infty)^2$,
$V_\vartheta(\varepsilon, \tau) = \bar L_w(\vartheta) + \Upsilon_w(\vartheta)\varepsilon +
\sqrt{2 / \phi''(1)}\,\sigma_w(\vartheta)\sqrt{\tau} + o(\varepsilon + \sqrt{\tau})$. -/
theorem two_budget_joint_first_order_expansion
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) :
    (fun q : ℝ × ℝ ↦
      twoBudgetRobustValue p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) (L ϑ) q.1 q.2 -
        (weightedLossMean w X (L ϑ) + transportSensitivity κ lam p w X (L ϑ) * q.1 +
          Real.sqrt (2 / entropySecondDerivAtOne ϕ) * weightedLossStd w X (L ϑ) *
            Real.sqrt q.2))
      =o[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0)]
      (fun q : ℝ × ℝ ↦ q.1 + Real.sqrt q.2) := by
  rw [isLittleO_iff]; intro c hc
  have hdec := (isLittleO_iff.mp
    (twoBudgetRobustValue_sub_pureReweightValue_expansion hreg hp hκ hlam hw hreg_loss ϑ)) hc
  have hrew := (isLittleO_iff.mp (phi_reweighting_expansion hreg hw X (L ϑ))) hc
  rw [nhdsWithin_prod_eq] at hdec ⊢
  filter_upwards [hdec, Filter.prod_mem_prod self_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin hrew)] with ⟨ε, τ⟩ h1 ⟨(hε0 : 0 ≤ ε), (hτ0 : 0 ≤ τ), h2⟩
  simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
  have hsqrt_nn : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hε0] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsqrt_nn] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hε0 hsqrt_nn)]
  have hsplit : twoBudgetRobustValue p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) (L ϑ) ε τ -
      (weightedLossMean w X (L ϑ) + transportSensitivity κ lam p w X (L ϑ) * ε +
        Real.sqrt (2 / entropySecondDerivAtOne ϕ) * weightedLossStd w X (L ϑ) * Real.sqrt τ) =
      (twoBudgetRobustValue p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) (L ϑ) ε τ -
        pureReweightValue ϕ w (fun n ↦ L ϑ (X n)) τ -
        transportSensitivity κ lam p w X (L ϑ) * ε) +
      (pureReweightValue ϕ w (fun n ↦ L ϑ (X n)) τ -
        (weightedLossMean w X (L ϑ) +
          Real.sqrt (2 / entropySecondDerivAtOne ϕ) * weightedLossStd w X (L ϑ) *
            Real.sqrt τ)) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Joint first-order OT--$\phi$ sensitivity approximation for `dhLoss`.** Direct specialization
of `two_budget_joint_first_order_expansion` to the deep-hedging loss
$\ell_{\mathrm{DH}}(\vartheta; X) = m + \ell(-\mathrm{PnL}(\theta, X) - m)$. -/
theorem two_budget_ot_phi_taylor_dhLoss {r k : ℕ} {hr : r ≤ d} {p₀ : ℝ}
    {δ_arch : HedgingArchitecture r d T k} {Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ} {ℓ : ℝ → ℝ}
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w)
    (hreg_loss : LossRegularity Ξ X
      (fun ϑ : (Fin T → Fin k → ℝ) × ℝ ↦ dhLoss hr p₀ δ_arch Φ ℓ ϑ ∘ WeightedTrajectory.toRaw))
    (ϑ : (Fin T → Fin k → ℝ) × ℝ) :
    (fun q : ℝ × ℝ ↦
      twoBudgetRobustValue p ϕ Ξ (MeasureTheory.finiteProbMeasure X w)
        (dhLoss hr p₀ δ_arch Φ ℓ ϑ ∘ WeightedTrajectory.toRaw) q.1 q.2 -
        (weightedLossMean w X (dhLoss hr p₀ δ_arch Φ ℓ ϑ ∘ WeightedTrajectory.toRaw) +
          transportSensitivity κ lam p w X
            (dhLoss hr p₀ δ_arch Φ ℓ ϑ ∘ WeightedTrajectory.toRaw) * q.1 +
          Real.sqrt (2 / entropySecondDerivAtOne ϕ) *
            weightedLossStd w X (dhLoss hr p₀ δ_arch Φ ℓ ϑ ∘ WeightedTrajectory.toRaw) *
            Real.sqrt q.2))
      =o[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0)]
      (fun q : ℝ × ℝ ↦ q.1 + Real.sqrt q.2) :=
  two_budget_joint_first_order_expansion hreg hp hκ hlam hw hreg_loss ϑ

/-- **Zero-reweighting-budget ($\tau = 0$) slice of the two-budget expansion.** Along $\tau = 0$,
$V_\vartheta(\varepsilon, 0) = \bar L_w(\vartheta) + \Upsilon_w(\vartheta)\varepsilon +
o(\varepsilon)$ as $\varepsilon \to 0$ in $[0, \infty)$. -/
theorem twoBudgetRobustValue_zero_tau_first_order_expansion
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) :
    (fun ε : ℝ ↦
      twoBudgetRobustValue p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) (L ϑ) ε 0 -
        (weightedLossMean w X (L ϑ) + transportSensitivity κ lam p w X (L ϑ) * ε))
      =o[𝓝[≥] (0 : ℝ)] id := by
  have htend : Tendsto (fun ε : ℝ ↦ (ε, (0 : ℝ))) (𝓝[≥] (0 : ℝ))
      (𝓝[Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)] (0, 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 ≤ ε) ↦ ⟨hε, le_rfl⟩)
  have hcomp :=
    (two_budget_joint_first_order_expansion hreg hp hκ hlam hw hreg_loss ϑ).comp_tendsto htend
  exact hcomp.congr' (Eventually.of_forall fun ε ↦ by simp) (Eventually.of_forall fun ε ↦ by simp)

/-- **Pure-Wasserstein first-order sensitivity expansion.** For $p \in (1, \infty)$, positive path
weights $\kappa_t, \lambda_i > 0$, $w \in \Delta_N$, and `LossRegularity Ξ X L`, the Wasserstein
robust value satisfies $V_\vartheta(\varepsilon) = \bar L_w(\vartheta) +
\Upsilon_w(\vartheta)\varepsilon + o(\varepsilon)$ as $\varepsilon \to 0$ in $[0, \infty)$. -/
theorem wassersteinRobustValueReal_first_order_expansion
    (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (hw : MeasureTheory.IsWeightVec w) (hreg_loss : LossRegularity Ξ X L) (ϑ : Param) :
    (fun ε : ℝ ↦
      wassersteinRobustValueReal p Ξ (MeasureTheory.finiteProbMeasure X w) (L ϑ) ε -
        (weightedLossMean w X (L ϑ) + transportSensitivity κ lam p w X (L ϑ) * ε))
      =o[𝓝[≥] (0 : ℝ)] id := by
  have hμ : IsProbOn Ξ (MeasureTheory.finiteProbMeasure X w) :=
    isProbOn_finiteProbMeasure hw fun n ↦ interior_subset (hreg_loss.mem_interior n)
  have hzero := twoBudgetRobustValue_zero_tau_first_order_expansion
    isLocallyRegularEntropy_chiSqEntropy hp hκ hlam hw hreg_loss ϑ
  refine hzero.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 ≤ ε)
  rw [twoBudgetRobustValue_def, wassersteinRobustValueReal_def,
    twoBudgetBall_zero_tau_eq_wassersteinBall hp isLocallyRegularEntropy_chiSqEntropy hμ hε]

/-- **Pure-$\phi$-divergence ($\varepsilon = 0$) first-order sensitivity expansion.** Along
$\varepsilon = 0$, $V_\vartheta(0, \tau) = \bar L_w + \sqrt{2 / \phi''(1)}\,\sigma_w \sqrt{\tau} +
o(\sqrt{\tau})$ as $\tau \to 0$ in $[0, \infty)$. -/
theorem twoBudgetRobustValue_zero_eps_first_order_expansion
    (hreg : IsLocallyRegularEntropy ϕ) (hp : 1 < p) (hw : MeasureTheory.IsWeightVec w)
    (hX : ∀ n, X n ∈ Ξ) (f : WeightedTrajectory κ lam p → ℝ) :
    (fun τ : ℝ ↦
      twoBudgetRobustValue p ϕ Ξ (MeasureTheory.finiteProbMeasure X w) f 0 τ -
        (weightedLossMean w X f +
          Real.sqrt (2 / entropySecondDerivAtOne ϕ) * weightedLossStd w X f * Real.sqrt τ))
      =o[𝓝[≥] (0 : ℝ)] Real.sqrt := by
  refine (phi_reweighting_expansion hreg hw X f).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun τ ↦ by
    dsimp only
    rw [twoBudgetRobustValue_zero_eps_eq_pureReweightValue hp hreg.isEntropy hw hX]

end JointExpansion

end Papers.arxiv_2610_07162
