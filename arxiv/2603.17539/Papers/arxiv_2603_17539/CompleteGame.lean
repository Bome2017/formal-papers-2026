module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustín Muñoz González,
   "Complex Markets and Mean Field Games: Beyond Basic Models", arXiv:2603.17539 (v1),
   https://arxiv.org/abs/2603.17539. Original paper copyright (c) 2026 Agustín Muñoz González,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, derivations, and statements translated and
   formalized in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2603_17539.Interactions
public import Papers.arxiv_2603_17539.LossVersusRebalancing
public import Papers.arxiv_2603_17539.WorkingSpaces

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.TwoDimIto
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.TimeIntegral

/-!
# Complete Three-Agent Game: Aggregate Reserve Impacts, Itô Dynamics, and Objectives

This module formalizes Section 4 of Agustín Muñoz González,
*Complex Markets and Mean Field Games: Beyond Basic Models* (`arXiv:2603.17539v1`):

1. **Combined and mean-field pool reserve impacts**:
   * finite-population combined ETH displacement `Papers.«arxiv-2603.17539».combinedReserveImpact`
     ($\Delta_t^X = \int_0^t \ell(P_s)\,ds - \frac{1}{N} \sum_{i=1}^N \int_0^t \alpha_s^i\,ds$)
     and its reconciliation with `Papers.«arxiv-2603.17539».fullPoolEthReserve`;
   * mean-field limit reserve impact `Papers.«arxiv-2603.17539».meanFieldReserveImpact`
     ($H^q(t) = \int_0^t \ell(P_s)\,ds - \int_0^t \int_A \tilde{a}\,dq_s(\tilde{a})\,ds$), its
     strong progressive measurability, and its time derivative.
2. **Liquidity provider (LP) game (§4.1)**:
   * two-dimensional independent-Brownian Itô product rule
     `Papers.«arxiv-2603.17539».ito_product_indep_indist` and complete derivation of the LP
     inventory
     dynamics `Papers.«arxiv-2603.17539».lpTotalInventory_ito_dynamics` (`Pool 3:
     Ito_inventario_LP`),
     proving the self-financing drift cancellation across $X_t^{LP} P_t + Y_t^{LP} + Z_t^{LP}$,
     together with its $\mathrm{LVR}$-adjusted extension
     `Papers.«arxiv-2603.17539».lpAdjustedInventory_ito_dynamics`;
   * LP price kernel `Papers.«arxiv-2603.17539».lpPriceKernel` ($G$), augmented cumulative control
     state
     `Papers.«arxiv-2603.17539».lpCumulativeControl` ($S_t$), printed vs. true running payoff
     functionals
     (`Papers.«arxiv-2603.17539».lpPrintedRunningPayoff`,
     `Papers.«arxiv-2603.17539».lpGameRunningPayoff`,
     `Papers.«arxiv-2603.17539».lpTrueRunningPayoff`), LP objective
     `Papers.«arxiv-2603.17539».lpExpectedPayoff`
     ($J^{LP}$), and the missing-LVR/sign discrepancy witness
     `Papers.«arxiv-2603.17539».exists_lpPrintedRunningPayoff_ne_true_drift`.
3. **Traders' game (§4.2)**:
   * complete derivation of the $i$-th trader's total inventory dynamics
     `Papers.«arxiv-2603.17539».traderTotalInventory_ito_dynamics` (`Pool 3:
     Ito_inventario_trader`) via
     the two-dimensional Itô product rule;
   * algebraic drift decomposition `Papers.«arxiv-2603.17539».trader_drift_simplification`, printed
     vs.
     true trader running payoff functionals (`Papers.«arxiv-2603.17539».traderPrintedRunningPayoff`,
     `Papers.«arxiv-2603.17539».traderGameRunningPayoff`,
     `Papers.«arxiv-2603.17539».traderTrueRunningPayoff`),
     finite-population and mean-field trader objectives
     (`Papers.«arxiv-2603.17539».traderFinitePayoff`,
     `Papers.«arxiv-2603.17539».traderMeanFieldPayoff`), and the missing-slippage-factor discrepancy
     witness `Papers.«arxiv-2603.17539».exists_traderPrintedRunningPayoff_ne_true_drift`.

## Main declarations

* `Papers.«arxiv-2603.17539».combinedReserveImpact`,
  `Papers.«arxiv-2603.17539».fullPoolEthReserve_eq_lpAdjusted_add_combined`,
  `Papers.«arxiv-2603.17539».meanFieldReserveImpact`,
  `Papers.«arxiv-2603.17539».isStronglyProgressive_meanFieldReserveImpact`,
  `Papers.«arxiv-2603.17539».hasDerivWithinAt_meanFieldReserveImpact_Ici`
* `Papers.«arxiv-2603.17539».ito_product_indep_indist`,
  `Papers.«arxiv-2603.17539».lpTotalInventory_ito_dynamics`,
  `Papers.«arxiv-2603.17539».lpAdjustedInventory_ito_dynamics`,
  `Papers.«arxiv-2603.17539».lpPriceKernel`,
  `Papers.«arxiv-2603.17539».lpCumulativeControl`,
  `Papers.«arxiv-2603.17539».isItoProcess_lpCumulativeControl`,
  `Papers.«arxiv-2603.17539».lpPrintedRunningPayoff`,
  `Papers.«arxiv-2603.17539».lpGameRunningPayoff`, `Papers.«arxiv-2603.17539».lpTrueRunningPayoff`,
  `Papers.«arxiv-2603.17539».lpExpectedPayoff`,
  `Papers.«arxiv-2603.17539».lpTrueExpectedPayoff`,
  `Papers.«arxiv-2603.17539».exists_lpPrintedRunningPayoff_ne_true_drift`
* `Papers.«arxiv-2603.17539».traderTotalInventory_ito_dynamics`,
  `Papers.«arxiv-2603.17539».trader_drift_simplification`,
  `Papers.«arxiv-2603.17539».traderPrintedRunningPayoff`,
  `Papers.«arxiv-2603.17539».traderGameRunningPayoff`,
  `Papers.«arxiv-2603.17539».traderTrueRunningPayoff`,
  `Papers.«arxiv-2603.17539».traderFinitePayoff`, `Papers.«arxiv-2603.17539».traderMeanFieldPayoff`,
  `Papers.«arxiv-2603.17539».traderTrueMeanFieldPayoff`,
  `Papers.«arxiv-2603.17539».exists_traderPrintedRunningPayoff_ne_true_drift`

## Source correspondence

* `Parts/Complete_Game/Complete_Game.tex`:
  `combinedReserveImpact`, `meanFieldReserveImpact`.
* `Parts/Complete_Game/LP_Game.tex`:
  * `\label{Pool 3: Ito_inventario_LP}`: `ito_product_indep_indist`,
    `lpTotalInventory_ito_dynamics`, `lpAdjustedInventory_ito_dynamics`.
  * `f^{LP}`, `G`, `J^{LP}`, and Markovian state augmentation remark: `lpPriceKernel`,
    `lpCumulativeControl`, `isItoProcess_lpCumulativeControl`, `lpPrintedRunningPayoff`,
    `lpGameRunningPayoff`, `lpTrueRunningPayoff`, `lpExpectedPayoff`, `lpTrueExpectedPayoff`,
    `exists_lpPrintedRunningPayoff_ne_true_drift`.
* `Parts/Complete_Game/Traders_Game.tex`:
  * `\label{Pool 3: Ito_inventario_trader}`: `traderTotalInventory_ito_dynamics`,
    `trader_drift_simplification`.
  * `f`, `J^i`, and `J`: `traderPrintedRunningPayoff`, `traderGameRunningPayoff`,
    `traderTrueRunningPayoff`, `traderFinitePayoff`, `traderMeanFieldPayoff`,
    `traderTrueMeanFieldPayoff`, `exists_traderPrintedRunningPayoff_ne_true_drift`.

## Formalization notes

1. In `Parts/Complete_Game/LP_Game.tex`, lines 16--24 (`arXiv:2603.17539v1`), line 16 states that
   $f^{LP}$ is obtained from `\eqref{Pool 3: Ito_inventario_LP}` and the LVR-adjusted dynamics
   `\eqref{Pool 3: Eq: dinamica Inventario LP - LVR}`
   ($d\widetilde{V}_t^{LP} = dV_t^{LP} - \ell(P_t)\,dt$), yet lines 19--22 omit both the running
   $-\ell(P_t)$ term and the $\ell(P_t)$ term in
   $\frac{d}{dt}H^q(t) = \ell(P_t) - \int_A \tilde{a}\,dq_t(\tilde{a})$, while inheriting the
   positive trader-rate sign from `\label{Pool 3: Eq: Dinamica del precio}`
   (`Papers.«arxiv-2603.17539».exists_lpPrintedRunningPayoff_ne_true_drift`).
2. In `Parts/Complete_Game/Traders_Game.tex`, lines 5--9 and 19--23 (`arXiv:2603.17539v1`,
   `\label{Pool 3: Ito_inventario_trader}` and the definition of $f$), adding
   $dY_t^i = -\alpha_t^i(1 - S(t,\alpha_t^i))\frac{1+\phi^2}{2\phi} P_t\,dt$ and
   $P_t\,dX_t^i$ gives $\alpha_t^i S(t,\alpha_t^i) P_t + \alpha_t^i(1 - S(t,\alpha_t^i))
   (1 - \frac{1+\phi^2}{2\phi}) P_t$, whereas lines 8--9 and 22 omit the factor
   $S(t,\alpha_t^i)$ multiplying the first $\alpha_t^i P_t$ term
   (`Papers.«arxiv-2603.17539».exists_traderPrintedRunningPayoff_ne_true_drift`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2603_17539

/-! ### Private Itô-calculus and Lebesgue-measure helpers -/

section PrivateHelpers

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]
  rfl

private lemma integral_Iic_eq_Ioc (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_of_Ioc {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : IntegrableOn f (Set.Ioc 0 t) nnvolume) :
    IntegrableOn f (Set.Iic t) nnvolume := by
  rwa [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_mul_continuous_Ioc {f g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : Continuous f) (hg : IntegrableOn g (Set.Ioc 0 T) nnvolume) :
    IntegrableOn (fun s ↦ f s * g s) (Set.Ioc 0 T) nnvolume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (hg.norm.const_mul (max C 0)).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hC s ⟨zero_le, hs.2⟩).trans (le_max_left C 0))
    (abs_nonneg _)

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (∫ s in Set.Ioc 0 t, f s ∂nnvolume) = ∫ x in (0 : ℝ)..(t : ℝ), f x.toNNReal := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Set.Ioc (0 : ℝ) t) = Set.Ioc 0 t := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
  have hmap : (nnvolume.restrict (Set.Ioc 0 t)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Set.Ioc (0 : ℝ) t) := by
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict_of_subset hsub]
  have h1 := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Set.Ioc 0 t)) (g := fun x : ℝ ↦ f x.toNNReal)
  rw [hmap] at h1
  exact (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
    simp [Real.toNNReal_coe]).symm.trans h1.symm

private lemma hasDerivWithinAt_integral_Ioc_nnvolume_Ici {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x : ℝ ↦ ∫ s in Set.Ioc 0 x.toNNReal, f s ∂nnvolume)
      (f t.toNNReal) (Set.Ici 0) t := by
  have hfc : Continuous (fun x : ℝ ↦ f x.toNNReal) := hf.comp continuous_real_toNNReal
  have hftc : HasDerivWithinAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, f u.toNNReal)
      (f t.toNNReal) (Set.Ici 0) t :=
    (intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 t)
      (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).hasDerivWithinAt
  refine hftc.congr (fun x hx ↦ ?_) ?_
  · have hx0 : 0 ≤ x := hx
    rw [integral_Ioc_nnvolume_eq_intervalIntegral, Real.coe_toNNReal x hx0]
  · rw [integral_Ioc_nnvolume_eq_intervalIntegral, Real.coe_toNNReal t ht]

private lemma prod_contDiff_two : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 * p.2) :=
  contDiff_fst.mul contDiff_snd

private lemma prod_partial_fst (x p : ℝ) : deriv (fun u : ℝ ↦ u * p) x = p := by
  simp

private lemma prod_partial_snd (x p : ℝ) : deriv (fun v : ℝ ↦ x * v) p = x := by
  simp

private lemma isFilteredIndepPreBrownian_fin3_comp {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {idx : Fin 3 → ι}
    (hidx_inj : Function.Injective idx) :
    IsFilteredIndepPreBrownian ℱ (fun k ↦ W (idx k)) P := by
  refine ⟨hW.isProbabilityMeasure, fun k ↦ hW.2.1 (idx k), fun k ↦ hW.2.2.1 (idx k),
    fun s t hst ↦ ⟨(hW.2.2.2 hst).1.precomp hidx_inj,
      indep_of_indep_of_le_left (hW.2.2.2 hst).2 ?_⟩⟩
  have hcomp : (fun ω (k : Fin 3) ↦ W (idx k) t ω - W (idx k) s ω) =
      (fun (v : ι → ℝ) (k : Fin 3) ↦ v (idx k)) ∘ (fun ω r ↦ W r t ω - W r s ω) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.of_eval fun k ↦ measurable_pi_apply (idx k)).comap_le

end PrivateHelpers

/-! ### 1. Combined Finite-Agent and Mean-Field Reserve Impacts -/

section ReserveImpacts

variable {Ω : Type*}

/-- Combined finite-agent net ETH displacement
$\Delta_t^X = \int_0^t \ell(P_s)\,ds - \frac{1}{|\iota|}\sum_{i \in \iota} \int_0^t \alpha_s^i\,ds$.
-/
def combinedReserveImpact {ι : Type*} [Fintype ι] (σ : ℝ) (V : ℝ → ℝ)
    (price : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  lvrProcess σ V price t ω -
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».combinedReserveImpact`. -/
theorem combinedReserveImpact_def {ι : Type*} [Fintype ι] (σ : ℝ) (V : ℝ → ℝ)
    (price : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    combinedReserveImpact σ V price α t ω =
      lvrProcess σ V price t ω -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume := rfl

/-- At time $t = 0$, `combinedReserveImpact` vanishes. -/
@[simp, grind =]
theorem combinedReserveImpact_zero {ι : Type*} [Fintype ι] (σ : ℝ) (V : ℝ → ℝ)
    (price : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    combinedReserveImpact σ V price α 0 ω = 0 := by
  simp [combinedReserveImpact]

/-- Expressing `combinedReserveImpact` as `lvrProcess + baseTraderImpact`. -/
theorem combinedReserveImpact_eq_lvr_add_traderImpact {ι : Type*} [Fintype ι] (σ : ℝ)
    (V : ℝ → ℝ) (price : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    combinedReserveImpact σ V price α t ω =
      lvrProcess σ V price t ω + baseTraderImpact α t ω := by
  rw [combinedReserveImpact_def, baseTraderImpact_def]
  ring

/-- Reconciliation of `fullPoolEthReserve` with `lpAdjustedEthReserve + combinedReserveImpact`. -/
theorem fullPoolEthReserve_eq_lpAdjusted_add_combined {ι : Type*} [Fintype ι] (X₀ : ℝ)
    (αLP : ℝ≥0 → Ω → ℝ) (σ : ℝ) (V : ℝ → ℝ) (price : ℝ≥0 → Ω → ℝ)
    (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fullPoolEthReserve X₀ αLP σ V price α t ω =
      lpAdjustedEthReserve X₀ αLP t ω + combinedReserveImpact σ V price α t ω := by
  rw [fullPoolEthReserve_def, combinedReserveImpact_def]
  ring

/-- Mean-field cumulative reserve impact
$H^q(t) := \int_0^t \ell(P_s)\,ds - \int_0^t \int_A \tilde{a}\,dq_s(\tilde{a})\,ds$
as the trader population size tends to infinity, parameterized by a (possibly random) flow of
control measures $q : \mathbb{R}_{\ge 0} \to \Omega \to \mathcal{P}(A)$. -/
def meanFieldReserveImpact (A : Set ℝ) (σ : ℝ) (V : ℝ → ℝ)
    (price : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → Ω → ProbabilityMeasure A)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  lvrProcess σ V price t ω - ∫ s in Set.Ioc 0 t, controlMean A (q s ω) ∂nnvolume

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».meanFieldReserveImpact`. -/
theorem meanFieldReserveImpact_def (A : Set ℝ) (σ : ℝ) (V : ℝ → ℝ)
    (price : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → Ω → ProbabilityMeasure A)
    (t : ℝ≥0) (ω : Ω) :
    meanFieldReserveImpact A σ V price q t ω =
      lvrProcess σ V price t ω - ∫ s in Set.Ioc 0 t, controlMean A (q s ω) ∂nnvolume := rfl

/-- At time $t = 0$, `meanFieldReserveImpact` vanishes. -/
@[simp, grind =]
theorem meanFieldReserveImpact_zero (A : Set ℝ) (σ : ℝ) (V : ℝ → ℝ)
    (price : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → Ω → ProbabilityMeasure A) (ω : Ω) :
    meanFieldReserveImpact A σ V price q 0 ω = 0 := by
  simp [meanFieldReserveImpact]

/-- Strong progressive measurability of `meanFieldReserveImpact` whenever `price` is strongly
predictable and the instantaneous mean control `(t, ω) ↦ controlMean A (q t ω)` is strongly
progressively measurable. -/
theorem isStronglyProgressive_meanFieldReserveImpact {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (A : Set ℝ) (σ : ℝ) (V : ℝ → ℝ) {price : ℝ≥0 → Ω → ℝ}
    (hP : IsStronglyPredictable ℱ price) {q : ℝ≥0 → Ω → ProbabilityMeasure A}
    (hq : IsStronglyProgressive ℱ (fun t ω ↦ controlMean A (q t ω))) :
    IsStronglyProgressive ℱ (meanFieldReserveImpact A σ V price q) := by
  rw [show meanFieldReserveImpact A σ V price q = fun t ω ↦
      lvrProcess σ V price t ω - ∫ s in Set.Ioc 0 t, controlMean A (q s ω) ∂nnvolume from
    funext₂ (meanFieldReserveImpact_def A σ V price q)]
  exact (isStronglyPredictable_lvrProcess σ V hP).isStronglyProgressive.sub
    (hq.integral_Ioc nnvolume 0)

/-- True right-derivative on $[0, \infty)$ of `meanFieldReserveImpact` along continuous positive
price paths and continuous control-mean trajectories for $V \in C^2((0, \infty))$:
$\frac{d}{dt} H^q(t) = \ell(P_t) - \int_A \tilde{a}\,dq_t(\tilde{a})$. -/
theorem hasDerivWithinAt_meanFieldReserveImpact_Ici (A : Set ℝ) (σ : ℝ) {V : ℝ → ℝ}
    (hV : ContDiffOn ℝ 2 V (Set.Ioi 0)) {price : ℝ≥0 → Ω → ℝ}
    {q : ℝ≥0 → Ω → ProbabilityMeasure A} {ω : Ω}
    (hP_cont : Continuous (fun s ↦ price s ω)) (hP_pos : ∀ s, 0 < price s ω)
    (hq_cont : Continuous (fun s ↦ controlMean A (q s ω))) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x : ℝ ↦ meanFieldReserveImpact A σ V price q x.toNNReal ω)
      (lvrIntensity σ V (price t.toNNReal ω) - controlMean A (q t.toNNReal ω))
      (Set.Ici 0) t := by
  have hd2_cont : ContinuousOn (deriv (deriv V)) (Set.Ioi 0) :=
    (hV.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      ).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hlvr_cont : Continuous (fun s ↦ lvrIntensity σ V (price s ω)) := by
    simp_rw [lvrIntensity_def]
    exact (((continuous_const.mul (hP_cont.pow 2)).div_const 2).neg).mul
      (hd2_cont.comp_continuous hP_cont hP_pos)
  have h1 := hasDerivWithinAt_integral_Ioc_nnvolume_Ici hlvr_cont ht
  have h2 := hasDerivWithinAt_integral_Ioc_nnvolume_Ici hq_cont ht
  refine (h1.sub h2).congr (fun x _ ↦ ?_) ?_
  · simp [meanFieldReserveImpact_def, lvrProcess_apply]
  · simp [meanFieldReserveImpact_def, lvrProcess_apply]

end ReserveImpacts

/-! ### 2. Independent-Coordinate Itô Product Rule and Section 4.1 LP Game -/

section LPGame

/-- **Two-dimensional independent-Brownian Itô product rule**: for any continuous Itô processes
`X` driven by `B i` with drift `μX` and diffusion `σX`, and `P_proc` driven by `B j` (`i ≠ j`)
with drift `μP` and diffusion `σ₀`, the product `X_t * P_proc_t` satisfies
$X_t P_t = X_0 P_0 + \int_{(0, t]} (P_s \mu_s^X + X_s \mu_s^P)\,ds
  + \int_0^t P_s \sigma_s^X\,dB_s^i + \int_0^t X_s \sigma_s^0\,dB_s^j$
up to `Q`-indistinguishability across all times `t : ℝ≥0`. -/
theorem ito_product_indep_indist {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B Q) {i j : ι} (hij : i ≠ j)
    {X μX σX P_proc μP σ₀ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ (B i) Q X μX σX)
    (hP : IsItoProcess ℱ (B j) Q P_proc μP σ₀) :
    (fun t ω ↦ X t ω * P_proc t ω) ≡ᵐ[Q] fun t ω ↦
      X 0 ω * P_proc 0 ω +
        (∫ s in Set.Ioc 0 t, (P_proc s ω * μX s ω + X s ω * μP s ω) ∂nnvolume) +
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ P_proc s ω' * σX s ω') t ω +
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω' ↦ X s ω' * σ₀ s ω') t ω := by
  have hall : ∀ N : ℕ, ∀ᵐ ω ∂Q, ∀ t ≤ (N : ℝ≥0),
      X t ω * P_proc t ω - X 0 ω * P_proc 0 ω =
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ P_proc s ω' * σX s ω') t ω +
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω' ↦ X s ω' * σ₀ s ω') t ω +
        ∫ s in Set.Ioc 0 t, (P_proc s ω * μX s ω + X s ω * μP s ω) ∂nnvolume := by
    intro N
    have hito := hB.ito_formula_contDiff_twoDim_predictable hij
      hX.ae_continuous_W hP.ae_continuous_W prod_contDiff_two (T := (N : ℝ≥0))
      hX.isStronglyPredictable_X hX.ae_continuous_X
      hP.isStronglyPredictable_X hP.ae_continuous_X
      hX.locallyBrownianIntegrable_diff hP.locallyBrownianIntegrable_diff
      (hX.ae_integrableOn_drift.mono fun _ h ↦ integrableOn_Iic_of_Ioc (h N))
      (hP.ae_integrableOn_drift.mono fun _ h ↦ integrableOn_Iic_of_Ioc (h N))
      (hX.eq_indist.mono fun ω hω t _ ↦ by
        have ht := hω t
        dsimp only at ht
        rw [ht, ← integral_Iic_eq_Ioc]
        ring)
      (hP.eq_indist.mono fun ω hω t _ ↦ by
        have ht := hω t
        dsimp only at ht
        rw [ht, ← integral_Iic_eq_Ioc]
        ring)
    filter_upwards [hito] with ω hω t ht
    have h1 := hω t ht
    simp only [prod_partial_fst, prod_partial_snd, deriv_const, mul_zero, zero_mul, add_zero,
      integral_Iic_eq_Ioc] at h1
    exact h1
  filter_upwards [ae_all_iff.mpr hall] with ω hω t
  obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
  have ht := hω N t (NNReal.coe_le_coe.mp hN)
  linarith

/-- **LP total inventory Itô decomposition** (`\label{Pool 3: Ito_inventario_LP}`,
`LP_Game.tex:3–12`): for a three-state LP (`lpEthProcess`, `lpUsdtProcess`, `lpShareProcess`)
and a spot-price Itô process `P_proc` driven by an independent Brownian coordinate `iP`
(`idx 0 ≠ iP`), the LP control drifts cancel identically by self-financing, leaving
$V_t^{LP} = V_0^{LP} + \int_{(0, t]} X_s^{LP} \mu_s^P\,ds + \int_0^t P_s \sigma^{X,LP}\,dW_s^{X,LP}
  + \int_0^t X_s^{LP} \sigma_0\,dW_s^0 + \sigma^{Y,LP} W_t^{Y,LP} + \sigma^{Z,LP} W_t^{Z,LP}$
up to `Q`-indistinguishability. -/
theorem lpTotalInventory_ito_dynamics {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W Q) {idx : Fin 3 → ι}
    (hidx_inj : Function.Injective idx) {iP : ι} (hiXP : idx 0 ≠ iP)
    (hcW : ∀ i, ∀ᵐ ω ∂Q, Continuous (fun t ↦ W i t ω))
    (hWp : ∀ i, IsStronglyPredictable ℱ (W i))
    {X₀ Y₀ Z₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hY₀ : StronglyMeasurable[ℱ 0] Y₀) (hZ₀ : StronglyMeasurable[ℱ 0] Z₀)
    {αLP P_proc μP σ₀ : ℝ≥0 → Ω → ℝ} (hα_pred : IsStronglyPredictable ℱ αLP)
    (hα_int : ∀ ω (T : ℝ≥0), IntegrableOn (fun s ↦ αLP s ω) (Set.Ioc 0 T) nnvolume)
    (hP : IsItoProcess ℱ (W iP) Q P_proc μP σ₀)
    (hαP_int : ∀ ω (T : ℝ≥0),
      IntegrableOn (fun s ↦ lpUsdtRate (αLP s ω) (P_proc s ω)) (Set.Ioc 0 T) nnvolume)
    (σX σY σZ : ℝ) :
    let W_lp : Fin 3 → ℝ≥0 → Ω → ℝ := fun k ↦ W (idx k)
    let X_lp := lpEthProcess X₀ αLP σX W_lp
    let Y_lp := lpUsdtProcess Y₀ αLP P_proc σY W_lp
    let Z_lp := lpShareProcess Z₀ αLP P_proc σZ W_lp
    (fun t ω ↦ lpTotalInventory (X_lp t ω) (P_proc t ω) (Y_lp t ω) (Z_lp t ω)) ≡ᵐ[Q]
      fun t ω ↦
        lpTotalInventory (X_lp 0 ω) (P_proc 0 ω) (Y_lp 0 ω) (Z_lp 0 ω) +
          (∫ s in Set.Ioc 0 t, (X_lp s ω * μP s ω) ∂nnvolume) +
          (hW.coord_isFilteredPreBrownianReal (idx 0)).localItoIntegral
            (fun s ω' ↦ P_proc s ω' * σX) t ω +
          (hW.coord_isFilteredPreBrownianReal iP).localItoIntegral
            (fun s ω' ↦ X_lp s ω' * σ₀ s ω') t ω +
          σY * W (idx 1) t ω + σZ * W (idx 2) t ω := by
  dsimp only
  let W_lp : Fin 3 → ℝ≥0 → Ω → ℝ := fun k ↦ W (idx k)
  let hW_lp := isFilteredIndepPreBrownian_fin3_comp hW hidx_inj
  have hLP := isItoProcess_lpProcesses hW_lp (fun k ↦ hcW (idx k)) (fun k ↦ hWp (idx k))
    hX₀ hY₀ hZ₀ hα_pred hP.isStronglyPredictable_X hα_int hαP_int σX σY σZ
  have hprod := ito_product_indep_indist hW hiXP hLP.1 hP
  have h1_lbi : LocallyBrownianIntegrable ℱ Q (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := Q)).mpr stronglyMeasurable_const
  have hW_y := hW.coord_isFilteredPreBrownianReal (idx 1)
  have hW_z := hW.coord_isFilteredPreBrownianReal (idx 2)
  filter_upwards [hprod, hLP.2.1.eq_indist, hLP.2.2.eq_indist,
    hLP.1.ae_continuous_X, hP.ae_continuous_X, hP.ae_integrableOn_drift,
    hW_y.localItoIntegral_const_mul_indist (hcW (idx 1)) σY h1_lbi,
    hW_y.localItoIntegral_one_indist (hcW (idx 1)),
    hW_z.localItoIntegral_const_mul_indist (hcW (idx 2)) σZ h1_lbi,
    hW_z.localItoIntegral_one_indist (hcW (idx 2))] with
    ω hpr hYeq hZeq hcX hcP hμP_int hcmY h1Y hcmZ h1Z t
  have hσY1 : (fun s ω' ↦ σY * (1 : ℝ≥0 → Ω → ℝ) s ω') = (fun _ _ ↦ σY) := by
    ext s ω'
    simp
  have hσZ1 : (fun s ω' ↦ σZ * (1 : ℝ≥0 → Ω → ℝ) s ω') = (fun _ _ ↦ σZ) := by
    ext s ω'
    simp
  have hlocY : hW_y.localItoIntegral (fun _ _ ↦ σY) t ω = σY * W (idx 1) t ω := by
    rw [← hσY1, hcmY t, h1Y t]
  have hlocZ : hW_z.localItoIntegral (fun _ _ ↦ σZ) t ω = σZ * W (idx 2) t ω := by
    rw [← hσZ1, hcmZ t, h1Z t]
  have hY_int := hαP_int ω t
  have hZ_int : IntegrableOn (fun s ↦ -2 * αLP s ω * P_proc s ω) (Set.Ioc 0 t) nnvolume := by
    have heq : (fun s ↦ -2 * αLP s ω * P_proc s ω) =
        fun s ↦ (-2 : ℝ) * lpUsdtRate (αLP s ω) (P_proc s ω) := by
      ext s
      rw [lpUsdtRate_def]
      ring
    rw [heq]
    exact hY_int.const_mul (-2)
  have hPα_int : IntegrableOn (fun s ↦ P_proc s ω * αLP s ω) (Set.Ioc 0 t) nnvolume :=
    integrableOn_mul_continuous_Ioc hcP (hα_int ω t)
  have hXμ_int : IntegrableOn (fun s ↦ lpEthProcess X₀ αLP σX W_lp s ω * μP s ω)
      (Set.Ioc 0 t) nnvolume :=
    integrableOn_mul_continuous_Ioc hcX (hμP_int t)
  have h_sum1 : (∫ s in Set.Ioc 0 t,
      (P_proc s ω * αLP s ω + lpEthProcess X₀ αLP σX W_lp s ω * μP s ω) ∂nnvolume) +
      (∫ s in Set.Ioc 0 t, lpUsdtRate (αLP s ω) (P_proc s ω) ∂nnvolume) +
      (∫ s in Set.Ioc 0 t, (-2 * αLP s ω * P_proc s ω) ∂nnvolume) =
      ∫ s in Set.Ioc 0 t, lpEthProcess X₀ αLP σX W_lp s ω * μP s ω ∂nnvolume := by
    have h12 : IntegrableOn
        (fun s ↦ P_proc s ω * αLP s ω + lpEthProcess X₀ αLP σX W_lp s ω * μP s ω)
        (Set.Ioc 0 t) nnvolume := hPα_int.add hXμ_int
    have h123 : IntegrableOn
        (fun s ↦ P_proc s ω * αLP s ω + lpEthProcess X₀ αLP σX W_lp s ω * μP s ω +
          lpUsdtRate (αLP s ω) (P_proc s ω)) (Set.Ioc 0 t) nnvolume := h12.add hY_int
    rw [← integral_add h12 hY_int, ← integral_add h123 hZ_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hcancel := lp_selfFinancing_drift_cancel (αLP s ω) (P_proc s ω)
    linarith [mul_comm (P_proc s ω) (αLP s ω)]
  have hYt := hYeq t
  have hZt := hZeq t
  simp only [lpTotalInventory_def, hpr t, hYt, hZt, hlocY, hlocZ]
  linarith

/-- **$\mathrm{LVR}$-adjusted LP inventory dynamics**: subtracting `lvrProcess σ V P_proc` from
`lpTotalInventory` in `lpTotalInventory_ito_dynamics` yields the drift
$X_s^{LP} \mu_s^P - \ell(P_s)$. -/
theorem lpAdjustedInventory_ito_dynamics {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W Q) {idx : Fin 3 → ι}
    (hidx_inj : Function.Injective idx) {iP : ι} (hiXP : idx 0 ≠ iP)
    (hcW : ∀ i, ∀ᵐ ω ∂Q, Continuous (fun t ↦ W i t ω))
    (hWp : ∀ i, IsStronglyPredictable ℱ (W i))
    {X₀ Y₀ Z₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hY₀ : StronglyMeasurable[ℱ 0] Y₀) (hZ₀ : StronglyMeasurable[ℱ 0] Z₀)
    {αLP P_proc μP σ₀ : ℝ≥0 → Ω → ℝ} (hα_pred : IsStronglyPredictable ℱ αLP)
    (hα_int : ∀ ω (T : ℝ≥0), IntegrableOn (fun s ↦ αLP s ω) (Set.Ioc 0 T) nnvolume)
    (hP : IsItoProcess ℱ (W iP) Q P_proc μP σ₀)
    (hαP_int : ∀ ω (T : ℝ≥0),
      IntegrableOn (fun s ↦ lpUsdtRate (αLP s ω) (P_proc s ω)) (Set.Ioc 0 T) nnvolume)
    (σ : ℝ) {V : ℝ → ℝ} (hV : ContDiffOn ℝ 2 V (Set.Ioi 0))
    (hP_pos : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < P_proc t ω)
    (σX σY σZ : ℝ) :
    let W_lp : Fin 3 → ℝ≥0 → Ω → ℝ := fun k ↦ W (idx k)
    let X_lp := lpEthProcess X₀ αLP σX W_lp
    let Y_lp := lpUsdtProcess Y₀ αLP P_proc σY W_lp
    let Z_lp := lpShareProcess Z₀ αLP P_proc σZ W_lp
    (fun t ω ↦ lpAdjustedInventory
      (lpTotalInventory (X_lp t ω) (P_proc t ω) (Y_lp t ω) (Z_lp t ω))
      (lvrProcess σ V P_proc t ω)) ≡ᵐ[Q]
      fun t ω ↦
        lpTotalInventory (X_lp 0 ω) (P_proc 0 ω) (Y_lp 0 ω) (Z_lp 0 ω) +
          (∫ s in Set.Ioc 0 t,
            (X_lp s ω * μP s ω - lvrIntensity σ V (P_proc s ω)) ∂nnvolume) +
          (hW.coord_isFilteredPreBrownianReal (idx 0)).localItoIntegral
            (fun s ω' ↦ P_proc s ω' * σX) t ω +
          (hW.coord_isFilteredPreBrownianReal iP).localItoIntegral
            (fun s ω' ↦ X_lp s ω' * σ₀ s ω') t ω +
          σY * W (idx 1) t ω + σZ * W (idx 2) t ω := by
  dsimp only
  let W_lp : Fin 3 → ℝ≥0 → Ω → ℝ := fun k ↦ W (idx k)
  let hW_lp := isFilteredIndepPreBrownian_fin3_comp hW hidx_inj
  have hX_lp := isItoProcess_lpEthProcess hW_lp (hcW (idx 0)) (hWp (idx 0)) hX₀ hα_pred hα_int σX
  have hlvr := isItoProcess_lvrProcess hP.isFilteredPreBrownian (hcW iP) σ hV
    hP.isStronglyPredictable_X hP.ae_continuous_X hP_pos
  have htot := lpTotalInventory_ito_dynamics hW hidx_inj hiXP hcW hWp hX₀ hY₀ hZ₀ hα_pred hα_int
    hP hαP_int σX σY σZ
  filter_upwards [htot, hX_lp.ae_continuous_X, hP.ae_integrableOn_drift,
    hlvr.ae_integrableOn_drift] with ω htotω hcX hμP_int hlvr_int t
  have hXμ_int := integrableOn_mul_continuous_Ioc hcX (hμP_int t)
  rw [lpAdjustedInventory_def, htotω t, lvrProcess_apply, integral_sub hXμ_int (hlvr_int t)]
  ring

/-- LP price kernel $G = \frac{1}{(x^{adj} + H)(x^{adj} + \phi H)}$ (`LP_Game.tex:24`). -/
def lpPriceKernel (xadj H φ : ℝ) : ℝ :=
  1 / ((xadj + H) * (xadj + φ * H))

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpPriceKernel`. -/
theorem lpPriceKernel_def (xadj H φ : ℝ) :
    lpPriceKernel xadj H φ = 1 / ((xadj + H) * (xadj + φ * H)) := rfl

/-- Relationship between `ammBasePrice` and `lpPriceKernel`: $P = k_0 G$. -/
theorem ammBasePrice_eq_mul_lpPriceKernel (k₀ xadj φ H : ℝ) :
    ammBasePrice k₀ xadj φ H = k₀ * lpPriceKernel xadj H φ := by
  rw [ammBasePrice_def, lpPriceKernel_def]
  ring

/-- Augmented Markovian LP cumulative-control state $S_t := \int_0^t \alpha_s^{LP}\,ds$ from the
remark in `LP_Game.tex:26–28`. -/
def lpCumulativeControl {Ω : Type*} (αLP : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioc 0 t, αLP s ω ∂nnvolume

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpCumulativeControl`. -/
theorem lpCumulativeControl_def {Ω : Type*} (αLP : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lpCumulativeControl αLP t ω = ∫ s in Set.Ioc 0 t, αLP s ω ∂nnvolume := rfl

/-- At $t = 0$, `lpCumulativeControl` is zero. -/
@[simp, grind =]
theorem lpCumulativeControl_zero {Ω : Type*} (αLP : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    lpCumulativeControl αLP 0 ω = 0 := by
  simp [lpCumulativeControl]

/-- Expressing `lpAdjustedEthReserve` via the augmented Markovian state `lpCumulativeControl`:
$X_t^{adj} = X_0 + S_t$. -/
theorem lpAdjustedEthReserve_eq_add_cumulative {Ω : Type*} (X₀ : ℝ) (αLP : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    lpAdjustedEthReserve X₀ αLP t ω = X₀ + lpCumulativeControl αLP t ω := by
  rw [lpAdjustedEthReserve_def, lpCumulativeControl_def]

/-- `lpCumulativeControl` satisfies the Markovian state-augmentation differential equation
$dS_t = \alpha_t^{LP}\,dt$ (`LP_Game.tex:27`) as an `IsItoProcess` with drift `αLP` and zero
diffusion. -/
theorem isItoProcess_lpCumulativeControl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {αLP : ℝ≥0 → Ω → ℝ} (hα_pred : IsStronglyPredictable ℱ αLP)
    (hα_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ αLP s ω) (Set.Ioc 0 T) nnvolume) :
    IsItoProcess ℱ W P (lpCumulativeControl αLP) αLP 0 := by
  have h0 := isItoProcess_lpAdjustedEthReserve hW hc 0 hα_pred hα_int
  have heq : lpAdjustedEthReserve 0 αLP = lpCumulativeControl αLP := by
    ext t ω
    rw [lpAdjustedEthReserve_def, lpCumulativeControl_def, zero_add]
  rwa [heq] at h0

/-- Pointwise LP running payoff $f^{LP}$ as printed in `LP_Game.tex:19–22` (omitting $-\ell(P_t)$
and using $+\int_A \tilde{a}\,dq_t$ instead of $\ell(P_t) - \int_A \tilde{a}\,dq_t$). -/
def lpPrintedRunningPayoff (k₀ φ x_t xadj α_t H qMean : ℝ) : ℝ :=
  -k₀ * x_t * (lpPriceKernel xadj H φ) ^ 2 *
    (2 * (α_t * xadj + φ * H * qMean) + (1 + φ) * (xadj * qMean + α_t * H))

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpPrintedRunningPayoff`. -/
theorem lpPrintedRunningPayoff_def (k₀ φ x_t xadj α_t H qMean : ℝ) :
    lpPrintedRunningPayoff k₀ φ x_t xadj α_t H qMean =
      -k₀ * x_t * (lpPriceKernel xadj H φ) ^ 2 *
        (2 * (α_t * xadj + φ * H * qMean) + (1 + φ) * (xadj * qMean + α_t * H)) := rfl

/-- Functional LP running payoff $f^{LP}(t, x, \alpha)$ evaluated on the path space
$\mathcal{C} = C([0, T]; \mathbb{R})$ (`WorkingSpaces.lean`) and control trajectory $\alpha$. -/
def lpGameRunningPayoff {T : ℝ} (k₀ X₀ φ : ℝ) (A : Set ℝ)
    (H : ℝ≥0 → ℝ) (q : ℝ≥0 → ProbabilityMeasure A) (t : Set.Icc (0 : ℝ) T)
    (x : C(Set.Icc (0 : ℝ) T, ℝ)) (α : ℝ≥0 → ℝ) : ℝ :=
  let t0 : ℝ≥0 := (t : ℝ).toNNReal
  let xadj : ℝ := X₀ + ∫ s in Set.Ioc 0 t0, α s ∂nnvolume
  lpPrintedRunningPayoff k₀ φ (x t) xadj (α t0) (H t0) (controlMean A (q t0))

/-- Exact $\mathrm{LVR}$-adjusted LP inventory drift $X_t^{LP} \mu_t^P - \ell(P_t)$ using
$\frac{d}{dt}H^q(t) = \ell(P_t) - \int_A \tilde{a}\,dq_t(\tilde{a})$. -/
def lpTrueRunningPayoff (k₀ φ x_t xadj α_t H qMean lvrVal : ℝ) : ℝ :=
  x_t * ammPriceDrift k₀ φ xadj H α_t (lvrVal - qMean) - lvrVal

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpTrueRunningPayoff`. -/
theorem lpTrueRunningPayoff_def (k₀ φ x_t xadj α_t H qMean lvrVal : ℝ) :
    lpTrueRunningPayoff k₀ φ x_t xadj α_t H qMean lvrVal =
      x_t * ammPriceDrift k₀ φ xadj H α_t (lvrVal - qMean) - lvrVal := rfl

/-- Expected LP objective $J^{LP}(\alpha^{LP}) =
\mathbb{E}\bigl[\int_0^T f^{LP}(t, X_t^{LP}, \alpha_t^{LP})\,dt - l(X_T^{LP}, Z_T^{LP})\bigr]$
(`LP_Game.tex:15`). -/
def lpExpectedPayoff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0) (k₀ φ : ℝ)
    (X_lp Xadj αLP H qMean : ℝ≥0 → Ω → ℝ) (terminalCost : Ω → ℝ) : ℝ :=
  ∫ ω, ((∫ t in Set.Ioc 0 T,
    lpPrintedRunningPayoff k₀ φ (X_lp t ω) (Xadj t ω) (αLP t ω) (H t ω) (qMean t ω) ∂nnvolume) -
      terminalCost ω) ∂P

/-- Repaired expected LP objective using `lpTrueRunningPayoff` (incorporating the LVR drift
terms and true trader-rate sign). -/
def lpTrueExpectedPayoff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0) (k₀ φ : ℝ)
    (X_lp Xadj αLP H qMean lvrRate : ℝ≥0 → Ω → ℝ) (terminalCost : Ω → ℝ) : ℝ :=
  ∫ ω, ((∫ t in Set.Ioc 0 T,
    lpTrueRunningPayoff k₀ φ (X_lp t ω) (Xadj t ω) (αLP t ω) (H t ω) (qMean t ω) (lvrRate t ω)
      ∂nnvolume) - terminalCost ω) ∂P

/-- Concrete genuine-domain counterexample separating the printed `LP_Game.tex:19–22` running
payoff from the true drift of $d\widetilde{V}_t^{LP} = dV_t^{LP} - \ell(P_t)\,dt$: for
$k_0 = 4$, $X_0 = 2$, $Y_0 = 2$, $\tau = 1/2$ ($\phi = 1/2$), $\sigma = 2$, $P = 1$, $x_t = 1$,
$\alpha_t = 0$, $H = 0$, and $\bar{q}_t = 0$, the constant-product $\mathrm{LVR}$ intensity is
$\ell(1) = 2 > 0$, so `lpPrintedRunningPayoff` equals $0$ whereas `lpTrueRunningPayoff` equals
$-7/2 \ne 0$. -/
theorem exists_lpPrintedRunningPayoff_ne_true_drift :
    ∃ k₀ φ x_t xadj α_t H qMean σ : ℝ,
      0 < k₀ ∧ 0 < φ ∧ φ < 1 ∧ 0 < x_t ∧ 0 < xadj ∧ σ ≠ 0 ∧
        0 < lvrIntensity σ (cpmmPoolValue k₀) 1 ∧
        lpPrintedRunningPayoff k₀ φ x_t xadj α_t H qMean ≠
          lpTrueRunningPayoff k₀ φ x_t xadj α_t H qMean
            (lvrIntensity σ (cpmmPoolValue k₀) 1) := by
  refine ⟨4, 1 / 2, 1, 2, 0, 0, 0, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [lvrIntensity_cpmmPoolValue (by norm_num) (by norm_num)]
    norm_num
  · rw [lvrIntensity_cpmmPoolValue (by norm_num) (by norm_num),
      show (2 ^ 2 / 4 : ℝ) * Real.sqrt (4 * 1) = 2 by
        rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num]
    rw [lpPrintedRunningPayoff_def, lpTrueRunningPayoff_def, lpPriceKernel_def, ammPriceDrift_def]
    norm_num

end LPGame

/-! ### 3. Section 4.2 Traders' Game -/

section TradersGame

/-- Exact algebraic identity correcting the missing slippage factor in
`\label{Pool 3: Ito_inventario_trader}` (`Traders_Game.tex:8–9`):
$\alpha P - \alpha(1 - S) \frac{1 + \phi^2}{2\phi} P
  = \alpha S P + \alpha(1 - S)\left(1 - \frac{1 + \phi^2}{2\phi}\right) P$. -/
theorem trader_drift_simplification (α S φ P : ℝ) :
    α * P - α * (1 - S) * ammMidPriceFactor φ * P =
      α * S * P + α * (1 - S) * (1 - ammMidPriceFactor φ) * P := by
  ring

/-- **Trader total inventory Itô decomposition** (`\label{Pool 3: Ito_inventario_trader}`,
`Traders_Game.tex:3–12`): for a trader holding `baseTraderEth` driven by `W iX` and
`slippageTraderUsdt` relative to a spot-price Itô process `P_proc` driven by an independent
Brownian coordinate `iP` (`iX ≠ iP`), the total inventory $V_t^i = Y_t^i + X_t^i P_t$ satisfies
$V_t^i = V_0^i + \int_{(0, t]} \bigl(X_s^i \mu_s^P + \alpha_s^i S(s, \alpha_s^i) P_s
  + \alpha_s^i (1 - S(s, \alpha_s^i))(1 - \frac{1+\phi^2}{2\phi}) P_s\bigr)\,ds
  + \int_0^t P_s \sigma^i\,dW_s^i + \int_0^t X_s^i \sigma_0\,dW_s^0$
up to `Q`-indistinguishability. -/
theorem traderTotalInventory_ito_dynamics {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W Q) {iX iP : ι} (hiXP : iX ≠ iP)
    (hcX : ∀ᵐ ω ∂Q, Continuous (fun t ↦ W iX t ω))
    (hXp : IsStronglyPredictable ℱ (W iX))
    {X₀ Y₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hY₀ : StronglyMeasurable[ℱ 0] Y₀)
    (φ σi : ℝ) {α poolEth P_proc μP σ₀ : ℝ≥0 → Ω → ℝ}
    (hα_pred : IsStronglyPredictable ℱ α) (hpool_pred : IsStronglyPredictable ℱ poolEth)
    (hα_int : ∀ ω (T : ℝ≥0), IntegrableOn (fun s ↦ α s ω) (Set.Ioc 0 T) nnvolume)
    (hP : IsItoProcess ℱ (W iP) Q P_proc μP σ₀)
    (hY_int : ∀ᵐ ω ∂Q, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ -α s ω * (1 - ammSlippage (α s ω) (poolEth s ω)) *
        ammMidPriceFactor φ * P_proc s ω) (Set.Ioc 0 T) nnvolume) :
    let X := baseTraderEth X₀ α σi (W iX)
    let Y := slippageTraderUsdt Y₀ φ α poolEth P_proc
    (fun t ω ↦ traderTotalInventory (Y t ω) (X t ω) (P_proc t ω)) ≡ᵐ[Q]
      fun t ω ↦
        traderTotalInventory (Y 0 ω) (X 0 ω) (P_proc 0 ω) +
          (∫ s in Set.Ioc 0 t,
            (X s ω * μP s ω +
              α s ω * ammSlippage (α s ω) (poolEth s ω) * P_proc s ω +
              α s ω * (1 - ammSlippage (α s ω) (poolEth s ω)) *
                (1 - ammMidPriceFactor φ) * P_proc s ω) ∂nnvolume) +
          (hW.coord_isFilteredPreBrownianReal iX).localItoIntegral
            (fun s ω' ↦ P_proc s ω' * σi) t ω +
          (hW.coord_isFilteredPreBrownianReal iP).localItoIntegral
            (fun s ω' ↦ X s ω' * σ₀ s ω') t ω := by
  dsimp only
  have hX_ito := isItoProcess_baseTraderEth (hW.coord_isFilteredPreBrownianReal iX)
    hcX hXp hX₀ hα_pred hα_int σi
  have hY_ito := isItoProcess_slippageTraderUsdt (hW.coord_isFilteredPreBrownianReal iX)
    hcX hY₀ φ hα_pred hpool_pred hP.isStronglyPredictable_X hY_int
  have hprod := ito_product_indep_indist hW hiXP hX_ito hP
  filter_upwards [hprod, hY_ito.ae_integrableOn_drift, hX_ito.ae_continuous_X,
    hP.ae_continuous_X, hP.ae_integrableOn_drift] with
    ω hpr hYint hcX_path hcP_path hμP_int t
  have hPα_int : IntegrableOn (fun s ↦ P_proc s ω * α s ω) (Set.Ioc 0 t) nnvolume :=
    integrableOn_mul_continuous_Ioc hcP_path (hα_int ω t)
  have hXμ_int : IntegrableOn (fun s ↦ baseTraderEth X₀ α σi (W iX) s ω * μP s ω)
      (Set.Ioc 0 t) nnvolume :=
    integrableOn_mul_continuous_Ioc hcX_path (hμP_int t)
  have hsum : (∫ s in Set.Ioc 0 t,
      (P_proc s ω * α s ω + baseTraderEth X₀ α σi (W iX) s ω * μP s ω) ∂nnvolume) +
      (∫ s in Set.Ioc 0 t, (-α s ω * (1 - ammSlippage (α s ω) (poolEth s ω)) *
        ammMidPriceFactor φ * P_proc s ω) ∂nnvolume) =
      ∫ s in Set.Ioc 0 t,
        (baseTraderEth X₀ α σi (W iX) s ω * μP s ω +
          α s ω * ammSlippage (α s ω) (poolEth s ω) * P_proc s ω +
          α s ω * (1 - ammSlippage (α s ω) (poolEth s ω)) *
            (1 - ammMidPriceFactor φ) * P_proc s ω) ∂nnvolume := by
    have h12 : IntegrableOn
        (fun s ↦ P_proc s ω * α s ω + baseTraderEth X₀ α σi (W iX) s ω * μP s ω)
        (Set.Ioc 0 t) nnvolume := hPα_int.add hXμ_int
    rw [← integral_add h12 (hYint t)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hsimp := trader_drift_simplification (α s ω)
      (ammSlippage (α s ω) (poolEth s ω)) φ (P_proc s ω)
    linarith [mul_comm (P_proc s ω) (α s ω)]
  rw [traderTotalInventory_def, traderTotalInventory_def, slippageTraderUsdt_zero,
    slippageTraderUsdt_def, hpr t]
  linarith

/-- Pointwise trader running payoff $f$ as printed in `Traders_Game.tex:19–23` (omitting the
slippage factor $S$ on the first $\alpha k_0 G$ term and inheriting the price-drift formula). -/
def traderPrintedRunningPayoff (k₀ φ x_t xadj αLP_t H qMean α S : ℝ) : ℝ :=
  -k₀ * x_t * (lpPriceKernel xadj H φ) ^ 2 *
    (2 * (αLP_t * xadj + φ * H * qMean) + (1 + φ) * (xadj * qMean + αLP_t * H)) +
    α * k₀ * lpPriceKernel xadj H φ +
    α * k₀ * lpPriceKernel xadj H φ * (1 - S) * (1 - ammMidPriceFactor φ)

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».traderPrintedRunningPayoff`. -/
theorem traderPrintedRunningPayoff_def (k₀ φ x_t xadj αLP_t H qMean α S : ℝ) :
    traderPrintedRunningPayoff k₀ φ x_t xadj αLP_t H qMean α S =
      -k₀ * x_t * (lpPriceKernel xadj H φ) ^ 2 *
        (2 * (αLP_t * xadj + φ * H * qMean) + (1 + φ) * (xadj * qMean + αLP_t * H)) +
        α * k₀ * lpPriceKernel xadj H φ +
        α * k₀ * lpPriceKernel xadj H φ * (1 - S) * (1 - ammMidPriceFactor φ) := rfl

/-- Functional trader running payoff
$f : [0, T] \times \mathcal{C} \times \mathcal{P}_\psi(\mathcal{C}) \times \mathcal{P}(A)
\times A \to \mathbb{R}$ (`Traders_Game.tex:16–24`) evaluated on the working spaces of
Section 2.1. -/
def traderGameRunningPayoff {T : ℝ} (k₀ φ : ℝ) (ψ : C(Set.Icc (0 : ℝ) T, ℝ) → ℝ)
    (A : Set ℝ) (xadj H poolEth : ℝ≥0 → ℝ) (αLP : ℝ≥0 → ℝ) (t : Set.Icc (0 : ℝ) T)
    (x : C(Set.Icc (0 : ℝ) T, ℝ)) (_μ : ProbPsi ψ) (q : ProbabilityMeasure A) (a : A) : ℝ :=
  let t0 : ℝ≥0 := (t : ℝ).toNNReal
  traderPrintedRunningPayoff k₀ φ (x t) (xadj t0) (αLP t0) (H t0) (controlMean A q)
    (a : ℝ) (ammSlippage (a : ℝ) (poolEth t0))

/-- Exact trader inventory drift
$x_t \mu_t^P + \alpha S P_t + \alpha(1 - S)(1 - \frac{1+\phi^2}{2\phi}) P_t$
with $\frac{d}{dt}H^q(t) = \ell(P_t) - \int_A \tilde{a}\,dq_t(\tilde{a})$ and $P_t = k_0 G$. -/
def traderTrueRunningPayoff (k₀ φ x_t xadj αLP_t H qMean lvrVal α S : ℝ) : ℝ :=
  let P_t : ℝ := k₀ * lpPriceKernel xadj H φ
  x_t * ammPriceDrift k₀ φ xadj H αLP_t (lvrVal - qMean) +
    α * S * P_t + α * (1 - S) * (1 - ammMidPriceFactor φ) * P_t

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».traderTrueRunningPayoff`. -/
theorem traderTrueRunningPayoff_def (k₀ φ x_t xadj αLP_t H qMean lvrVal α S : ℝ) :
    traderTrueRunningPayoff k₀ φ x_t xadj αLP_t H qMean lvrVal α S =
      x_t * ammPriceDrift k₀ φ xadj H αLP_t (lvrVal - qMean) +
        α * S * (k₀ * lpPriceKernel xadj H φ) +
        α * (1 - S) * (1 - ammMidPriceFactor φ) * (k₀ * lpPriceKernel xadj H φ) := rfl

/-- Finite-population $i$-th trader expected payoff $J^i(\alpha^1, \dots, \alpha^N)$
(`Traders_Game.tex:15`). -/
def traderFinitePayoff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0) (k₀ φ : ℝ)
    (X_i Xadj αLP H qMean α_i poolEth : ℝ≥0 → Ω → ℝ) (l : ℝ → ℝ) : ℝ :=
  ∫ ω, ((∫ t in Set.Ioc 0 T,
    traderPrintedRunningPayoff k₀ φ (X_i t ω) (Xadj t ω) (αLP t ω) (H t ω) (qMean t ω)
      (α_i t ω) (ammSlippage (α_i t ω) (poolEth t ω)) ∂nnvolume) - l (X_i T ω)) ∂P

/-- Mean-field trader expected payoff $J(\alpha)$ (`Traders_Game.tex:27`) against measure flow
`(μ_t, q_t)`. -/
def traderMeanFieldPayoff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0)
    (k₀ φ : ℝ) (A : Set ℝ) (X Xadj αLP H : ℝ≥0 → Ω → ℝ)
    (q : ℝ≥0 → Ω → ProbabilityMeasure A) (α poolEth : ℝ≥0 → Ω → ℝ) (l : ℝ → ℝ) : ℝ :=
  ∫ ω, ((∫ t in Set.Ioc 0 T,
    traderPrintedRunningPayoff k₀ φ (X t ω) (Xadj t ω) (αLP t ω) (H t ω)
      (controlMean A (q t ω)) (α t ω) (ammSlippage (α t ω) (poolEth t ω)) ∂nnvolume) -
    l (X T ω)) ∂P

/-- Repaired mean-field trader expected payoff using `traderTrueRunningPayoff` (incorporating
the slippage factor $S$ and true price drift). -/
def traderTrueMeanFieldPayoff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0)
    (k₀ φ : ℝ) (A : Set ℝ) (X Xadj αLP H lvrRate : ℝ≥0 → Ω → ℝ)
    (q : ℝ≥0 → Ω → ProbabilityMeasure A) (α poolEth : ℝ≥0 → Ω → ℝ) (l : ℝ → ℝ) : ℝ :=
  ∫ ω, ((∫ t in Set.Ioc 0 T,
    traderTrueRunningPayoff k₀ φ (X t ω) (Xadj t ω) (αLP t ω) (H t ω)
      (controlMean A (q t ω)) (lvrRate t ω) (α t ω) (ammSlippage (α t ω) (poolEth t ω))
      ∂nnvolume) - l (X T ω)) ∂P

/-- Concrete genuine-domain counterexample separating `traderPrintedRunningPayoff`
(`Traders_Game.tex:19–23`) from the true drift `traderTrueRunningPayoff` of
$dY_t^i + X_t^i dP_t + P_t dX_t^i$: for $k_0 = 4$, $X^{adj} = 2$, $H = 0$, $\phi = 1/2$,
$\alpha^{LP} = 0$, $\bar{q} = 0$, $\ell = 0$, $x_t = 1 > 0$, $\alpha = 1$, and pool reserve
$X_t = 2$ (giving $S = 1/2$ and $P_t = 1$), `traderPrintedRunningPayoff` evaluates to $7/8$
whereas the true drift equals $3/8 \ne 7/8$. -/
theorem exists_traderPrintedRunningPayoff_ne_true_drift :
    ∃ k₀ φ x_t xadj αLP_t H qMean lvrVal α poolEth : ℝ,
      0 < k₀ ∧ 0 < φ ∧ φ ≤ 1 ∧ 0 < x_t ∧ 0 < xadj ∧ 0 < poolEth ∧ α ≠ 0 ∧
        traderPrintedRunningPayoff k₀ φ x_t xadj αLP_t H qMean α
            (ammSlippage α poolEth) ≠
          traderTrueRunningPayoff k₀ φ x_t xadj αLP_t H qMean lvrVal α
            (ammSlippage α poolEth) := by
  refine ⟨4, 1 / 2, 1, 2, 0, 0, 0, 0, 1, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [ammSlippage_def, traderPrintedRunningPayoff_def, traderTrueRunningPayoff_def,
    ammPriceDrift_def, lpPriceKernel_def, ammMidPriceFactor_def]
  norm_num

end TradersGame

end Papers.arxiv_2603_17539

end
end
