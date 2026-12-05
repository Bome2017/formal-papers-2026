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

public import Papers.arxiv_2603_17539.LossVersusRebalancing
public import Papers.arxiv_2603_17539.WorkingSpaces

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.TimeIntegral

/-!
# Agent Interactions: LP-Adjusted Reserves, Price Dynamics, Slippage, and Pool Reserves

This module formalizes Sections 3.1, 3.2, and 3.4 of Agustín Muñoz González,
*Complex Markets and Mean Field Games: Beyond Basic Models* (`arXiv:2603.17539v1`):

1. **LP-adjusted equilibrium reserves and two-stage constant-product pricing (§3.1)**:
   * LP-adjusted pool reserves `Papers.«arxiv-2603.17539».lpAdjustedEthReserve` ($X_t^{adj}$) and
     `Papers.«arxiv-2603.17539».lpAdjustedUsdtReserve` ($Y_t^{adj}$);
   * two-stage swap output `Papers.«arxiv-2603.17539».twoStageSwapUsdt`, updated invariant
     `Papers.«arxiv-2603.17539».twoStageUpdatedInvariant`, invariant-preservation proofs
     `Papers.«arxiv-2603.17539».twoStageSwap_stageOne_invariant` and
     `Papers.«arxiv-2603.17539».twoStageSwap_stageTwo_invariant`, and price reconciliation
     `Papers.«arxiv-2603.17539».twoStageSwap_price_eq_ammBasePrice`;
   * exact time-derivative formula `Papers.«arxiv-2603.17539».ammPriceDrift` and `HasDerivAt` /
     `HasDerivWithinAt` / `IsItoProcess` verification
     (`Papers.«arxiv-2603.17539».hasDerivAt_ammBasePrice`,
     `Papers.«arxiv-2603.17539».hasDerivWithinAt_lpAdjustedBasePrice_Ici`,
     `Papers.«arxiv-2603.17539».isItoProcess_lpAdjustedPoolPrice`), together with the
     sign-discrepancy
     counterexample `Papers.«arxiv-2603.17539».exists_printedPriceDrift_ne_true_deriv`.
2. **Constant-product slippage and slippage-adjusted trader dynamics (§3.2)**:
   * pool slippage `Papers.«arxiv-2603.17539».ammSlippage` and effective execution slippage
     `Papers.«arxiv-2603.17539».ammEffectiveSlippage`, with the exact CPMM identity
     `Papers.«arxiv-2603.17539».ammEffectiveSlippage_eq_ammSlippage`;
   * slippage-adjusted trader USDT inventory `Papers.«arxiv-2603.17539».slippageTraderUsdt` and its
     Itô
     process characterization `Papers.«arxiv-2603.17539».isItoProcess_slippageTraderUsdt`.
3. **Full pool ETH reserves (§3.4)**:
   * combined reserve process `Papers.«arxiv-2603.17539».fullPoolEthReserve` aggregating LP
     liquidity,
     arbitrageur LVR impact, and trader order flow.

## Main declarations

* `Papers.«arxiv-2603.17539».lpAdjustedEthReserve`,
  `Papers.«arxiv-2603.17539».lpAdjustedUsdtReserve`,
  `Papers.«arxiv-2603.17539».isItoProcess_lpAdjustedEthReserve`
* `Papers.«arxiv-2603.17539».twoStageSwapUsdt`,
  `Papers.«arxiv-2603.17539».twoStageUpdatedInvariant`,
  `Papers.«arxiv-2603.17539».twoStageSwap_stageOne_invariant`,
  `Papers.«arxiv-2603.17539».twoStageSwap_stageTwo_invariant`,
  `Papers.«arxiv-2603.17539».twoStageSwap_price_eq_ammBasePrice`
* `Papers.«arxiv-2603.17539».ammPriceDrift`, `Papers.«arxiv-2603.17539».hasDerivAt_ammBasePrice`,
  `Papers.«arxiv-2603.17539».baseTraderImpact`, `Papers.«arxiv-2603.17539».meanTraderRate`,
  `Papers.«arxiv-2603.17539».lpAdjustedPoolPrice`,
  `Papers.«arxiv-2603.17539».hasDerivWithinAt_lpAdjustedBasePrice_Ici`,
  `Papers.«arxiv-2603.17539».isItoProcess_lpAdjustedPoolPrice`,
  `Papers.«arxiv-2603.17539».printedPriceDrift`,
  `Papers.«arxiv-2603.17539».printedPriceDrift_sub_true`,
  `Papers.«arxiv-2603.17539».exists_printedPriceDrift_ne_true_deriv`
* `Papers.«arxiv-2603.17539».ammSlippage`, `Papers.«arxiv-2603.17539».ammEffectiveSlippage`,
  `Papers.«arxiv-2603.17539».ammEffectiveSlippage_eq_ammSlippage`,
  `Papers.«arxiv-2603.17539».slippageTraderUsdt`,
  `Papers.«arxiv-2603.17539».isItoProcess_slippageTraderUsdt`,
  `Papers.«arxiv-2603.17539».isItoProcess_slippageTraderUsdt_of_admissible`
* `Papers.«arxiv-2603.17539».fullPoolEthReserve`,
  `Papers.«arxiv-2603.17539».fullPoolEthReserve_eq_lpAdjusted_add_lvr_add_impact`,
  `Papers.«arxiv-2603.17539».isStronglyProgressive_fullPoolEthReserve`

## Source correspondence

* `Parts/Interactions.tex` (`arXiv:2603.17539v1`, Sections 3.1,
  3.2, and 3.4):
  * `\label{Eq: Reservas ajustadas por LP}`: `lpAdjustedEthReserve`, `lpAdjustedUsdtReserve`,
    `isItoProcess_lpAdjustedEthReserve`.
  * Two-stage swap and `\label{Pool 3: Eq: Nueva ecuacion del precio}`: `twoStageSwapUsdt`,
    `twoStageUpdatedInvariant`, `twoStageSwap_stageOne_invariant`,
    `twoStageSwap_stageTwo_invariant`, `twoStageSwap_price_eq_ammBasePrice`.
  * `\label{Pool 3: Eq: Dinamica del precio}`: `ammPriceDrift`, `hasDerivAt_ammBasePrice`,
    `baseTraderImpact`, `meanTraderRate`, `lpAdjustedPoolPrice`,
    `hasDerivWithinAt_lpAdjustedBasePrice_Ici`, `isItoProcess_lpAdjustedPoolPrice`,
    `printedPriceDrift`, `printedPriceDrift_sub_true`,
    `exists_printedPriceDrift_ne_true_deriv`.
  * `\label{Pool 3: dinamica de X con slippage}`: `ammSlippage`, `ammEffectiveSlippage`,
    `ammEffectiveSlippage_eq_ammSlippage`, `slippageTraderUsdt`,
    `isItoProcess_slippageTraderUsdt`, `isItoProcess_slippageTraderUsdt_of_admissible`.
  * `\label{Pool 3: Eq: Reservas del pool con todas las interacciones}`: `fullPoolEthReserve`,
    `fullPoolEthReserve_eq_lpAdjusted_add_lvr_add_impact`,
    `isStronglyProgressive_fullPoolEthReserve`.

## Formalization notes

In `Parts/Interactions.tex`, lines 29--39 (`arXiv:2603.17539v1`,
`\label{Pool 3: Eq: Dinamica del precio}`), the aggregate trader displacement is defined as
$\Delta_t^X = -\frac{1}{N} \sum_{i=1}^N \int_0^t \alpha_s^i\,ds$, whose time derivative is
$-\frac{1}{N} \sum_{i=1}^N \alpha_t^i$, whereas line 39 states
$\frac{\partial}{\partial t}\Delta_t^X = \frac{1}{N} \sum_i \alpha_t^i$. This flips the signs of
both $\frac{1}{N}\sum_i \alpha_t^i$ terms in the price-drift numerator
(`Papers.«arxiv-2603.17539».printedPriceDrift_sub_true`,
`Papers.«arxiv-2603.17539».exists_printedPriceDrift_ne_true_deriv`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2603_17539

/-! ### Private Lebesgue/interval-integral and real-time derivative helpers -/

section PrivateHelpers

private lemma map_coe_nnvolume_Ioc_zero (t : ℝ≥0) :
    (nnvolume.restrict (Set.Ioc 0 t)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Set.Ioc (0 : ℝ) t) := by
  have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Set.Ioc (0 : ℝ) t) = Set.Ioc 0 t := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume, Measure.restrict_restrict_of_subset hsub]

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (∫ s in Set.Ioc 0 t, f s ∂nnvolume) = ∫ x in (0 : ℝ)..(t : ℝ), f x.toNNReal := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Set.Ioc 0 t)) (g := fun x : ℝ ↦ f x.toNNReal)
  rw [map_coe_nnvolume_Ioc_zero t] at hmap
  exact (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
    simp [Real.toNNReal_coe]).symm.trans hmap.symm

private lemma intervalIntegral_eq_Ioc_nnvolume (g : ℝ → ℝ) (t : ℝ≥0) :
    (∫ x in (0 : ℝ)..(t : ℝ), g x) = ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Set.Ioc 0 t)) (g := g)
  rw [map_coe_nnvolume_Ioc_zero t] at hmap
  exact hmap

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

private lemma integrableOn_of_continuous_Ioc {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Set.Ioc 0 T) nnvolume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrableOn_const (C := C) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
    hf.aestronglyMeasurable.restrict ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  simpa only [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩

private lemma isItoProcess_zero_diff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X₀ : Ω → ℝ} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    {X μ : ℝ≥0 → Ω → ℝ} (hμ_pred : IsStronglyPredictable ℱ μ)
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Set.Ioc 0 T) nnvolume)
    (hX_eq : ∀ t ω, X t ω = X₀ ω + ∫ s in Set.Ioc 0 t, μ s ω ∂nnvolume) :
    IsItoProcess ℱ W P X μ 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX₀_pred : IsStronglyPredictable ℱ (fun _ ω ↦ X₀ ω) :=
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr hX₀).isStronglyPredictable
  have hint_pred : IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Set.Ioc 0 t, μ s ω ∂nnvolume) :=
    isStronglyPredictable_integral_Ioc hμ_pred
  have hX_pred : IsStronglyPredictable ℱ X := by
    rw [show X = fun t ω ↦ X₀ ω + ∫ s in Set.Ioc 0 t, μ s ω ∂nnvolume from
      funext₂ hX_eq]
    exact hX₀_pred.add hint_pred
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [hμ_int] with ω hω
    rw [show (fun t ↦ X t ω) = fun t ↦ X₀ ω + ∫ s in Set.Ioc 0 t, μ s ω ∂nnvolume from
      funext fun t ↦ hX_eq t ω]
    exact continuous_const.add (continuous_integral_Ioc_of_forall_integrable hω)
  refine ⟨hW, hc, hX_pred, hX_cont, hμ_pred, hμ_int,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  have h0t : hW.localItoIntegral 0 t ω = 0 := h0 t
  rw [hX_eq t ω, hX_eq 0 ω]
  simp [h0t]

end PrivateHelpers

/-! ### 1. Section 3.1 LP-Adjusted Reserves and Two-Stage Price Dynamics -/

section LPAdjustedPriceDynamics

variable {Ω : Type*}

/-- LP-adjusted pool ETH equilibrium reserve
$X_t^{adj} := X_0 + \int_{(0, t]} \alpha_s^{LP}\,ds$. -/
def lpAdjustedEthReserve (X₀ : ℝ) (αLP : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  X₀ + ∫ s in Set.Ioc 0 t, αLP s ω ∂nnvolume

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpAdjustedEthReserve`. -/
theorem lpAdjustedEthReserve_def (X₀ : ℝ) (αLP : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lpAdjustedEthReserve X₀ αLP t ω = X₀ + ∫ s in Set.Ioc 0 t, αLP s ω ∂nnvolume := rfl

/-- At time $t = 0$, `lpAdjustedEthReserve` equals the initial pool ETH reserve $X_0$. -/
@[simp, grind =]
theorem lpAdjustedEthReserve_zero (X₀ : ℝ) (αLP : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    lpAdjustedEthReserve X₀ αLP 0 ω = X₀ := by
  simp [lpAdjustedEthReserve]

/-- Strong progressive measurability of `lpAdjustedEthReserve` when `αLP` is strongly
progressively measurable. -/
theorem isStronglyProgressive_lpAdjustedEthReserve {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (X₀ : ℝ) {αLP : ℝ≥0 → Ω → ℝ}
    (hα : IsStronglyProgressive ℱ αLP) :
    IsStronglyProgressive ℱ (lpAdjustedEthReserve X₀ αLP) :=
  (isStronglyProgressive_const ℱ X₀).add (hα.integral_Ioc nnvolume 0)

/-- `lpAdjustedEthReserve` is a continuous finite-variation `IsItoProcess` with drift `αLP` and
zero diffusion. -/
theorem isItoProcess_lpAdjustedEthReserve {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (X₀ : ℝ) {αLP : ℝ≥0 → Ω → ℝ}
    (hα_pred : IsStronglyPredictable ℱ αLP)
    (hα_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ αLP s ω) (Set.Ioc 0 T) nnvolume) :
    IsItoProcess ℱ W P (lpAdjustedEthReserve X₀ αLP) αLP 0 :=
  isItoProcess_zero_diff hW hc stronglyMeasurable_const hα_pred hα_int
    (lpAdjustedEthReserve_def X₀ αLP)

/-- LP-adjusted pool USDT equilibrium reserve
$Y_t^{adj} := Y_0 + \int_{(0, t]} \alpha_s^{LP} P_s\,ds$. -/
def lpAdjustedUsdtReserve (Y₀ : ℝ) (αLP price : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Y₀ + ∫ s in Set.Ioc 0 t, αLP s ω * price s ω ∂nnvolume

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpAdjustedUsdtReserve`. -/
theorem lpAdjustedUsdtReserve_def (Y₀ : ℝ) (αLP price : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lpAdjustedUsdtReserve Y₀ αLP price t ω =
      Y₀ + ∫ s in Set.Ioc 0 t, αLP s ω * price s ω ∂nnvolume := rfl

/-- At time $t = 0$, `lpAdjustedUsdtReserve` equals the initial pool USDT reserve $Y_0$. -/
@[simp, grind =]
theorem lpAdjustedUsdtReserve_zero (Y₀ : ℝ) (αLP price : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    lpAdjustedUsdtReserve Y₀ αLP price 0 ω = Y₀ := by
  simp [lpAdjustedUsdtReserve]

/-- Strong progressive measurability of `lpAdjustedUsdtReserve` when `αLP` and `price` are
strongly progressively measurable. -/
theorem isStronglyProgressive_lpAdjustedUsdtReserve {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (Y₀ : ℝ) {αLP price : ℝ≥0 → Ω → ℝ}
    (hα : IsStronglyProgressive ℱ αLP) (hP : IsStronglyProgressive ℱ price) :
    IsStronglyProgressive ℱ (lpAdjustedUsdtReserve Y₀ αLP price) :=
  (isStronglyProgressive_const ℱ Y₀).add ((hα.mul hP).integral_Ioc nnvolume 0)

/-- Stage-1 USDT output $\Delta^Y = Y^{adj} - \frac{k_0}{X^{adj} + \phi \Delta^X}$ delivered by the
constant-product pool when absorbing $\Delta^X$ units of ETH from LP-adjusted reserves
$(X^{adj}, Y^{adj})$ with fee-retention factor $\phi$ and base invariant $k_0$. -/
def twoStageSwapUsdt (Yadj k₀ Xadj φ ΔX : ℝ) : ℝ :=
  Yadj - k₀ / (Xadj + φ * ΔX)

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».twoStageSwapUsdt`. -/
theorem twoStageSwapUsdt_def (Yadj k₀ Xadj φ ΔX : ℝ) :
    twoStageSwapUsdt Yadj k₀ Xadj φ ΔX = Yadj - k₀ / (Xadj + φ * ΔX) := rfl

/-- Stage-1 invariant preservation: $(X^{adj} + \phi \Delta^X)(Y^{adj} - \Delta^Y) = k_0$ whenever
$X^{adj} + \phi \Delta^X \ne 0$. -/
theorem twoStageSwap_stageOne_invariant {Yadj k₀ Xadj φ ΔX : ℝ} (hne : Xadj + φ * ΔX ≠ 0) :
    (Xadj + φ * ΔX) * (Yadj - twoStageSwapUsdt Yadj k₀ Xadj φ ΔX) = k₀ := by
  rw [twoStageSwapUsdt_def, sub_sub_cancel]
  exact mul_div_cancel₀ k₀ hne

/-- Stage-2 updated invariant
$k_t = \frac{(X^{adj} + \Delta^X) k_0}{X^{adj} + \phi \Delta^X}$ after fees are credited to pool
reserves. -/
def twoStageUpdatedInvariant (k₀ Xadj φ ΔX : ℝ) : ℝ :=
  (Xadj + ΔX) * k₀ / (Xadj + φ * ΔX)

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».twoStageUpdatedInvariant`. -/
theorem twoStageUpdatedInvariant_def (k₀ Xadj φ ΔX : ℝ) :
    twoStageUpdatedInvariant k₀ Xadj φ ΔX = (Xadj + ΔX) * k₀ / (Xadj + φ * ΔX) := rfl

/-- When `ΔX = 0` and `Xadj ≠ 0`, `twoStageUpdatedInvariant` reduces to `k₀`. -/
@[simp, grind =]
theorem twoStageUpdatedInvariant_zero_trade {k₀ Xadj φ : ℝ} (hX : Xadj ≠ 0) :
    twoStageUpdatedInvariant k₀ Xadj φ 0 = k₀ := by
  rw [twoStageUpdatedInvariant_def, mul_zero, add_zero, mul_comm, mul_div_cancel_right₀ k₀ hX]

/-- Stage-2 invariant identity: $(X^{adj} + \Delta^X)(Y^{adj} - \Delta^Y) = k_t$. -/
theorem twoStageSwap_stageTwo_invariant (Yadj k₀ Xadj φ ΔX : ℝ) :
    (Xadj + ΔX) * (Yadj - twoStageSwapUsdt Yadj k₀ Xadj φ ΔX) =
      twoStageUpdatedInvariant k₀ Xadj φ ΔX := by
  rw [twoStageSwapUsdt_def, sub_sub_cancel, twoStageUpdatedInvariant_def, mul_div_assoc']

/-- Reconciliation with the post-trade spot price equation: the post-swap reserve ratio
$(Y^{adj} - \Delta^Y)/(X^{adj} + \Delta^X)$ equals `ammBasePrice k₀ Xadj φ ΔX`. -/
theorem twoStageSwap_price_eq_ammBasePrice (Yadj k₀ Xadj φ ΔX : ℝ) :
    (Yadj - twoStageSwapUsdt Yadj k₀ Xadj φ ΔX) / (Xadj + ΔX) =
      ammBasePrice k₀ Xadj φ ΔX := by
  rw [twoStageSwapUsdt_def, sub_sub_cancel, ammBasePrice_def, div_div, mul_comm (Xadj + φ * ΔX)]

/-- Parametric time-derivative of `t ↦ ammBasePrice k₀ (Xadj t) φ (Δ t)` with time derivatives
`dXadj` and `dΔX`, giving the negative product-rule quotient over
`((Xadj + φ * ΔX) * (Xadj + ΔX)) ^ 2`. -/
def ammPriceDrift (k₀ φ Xadj ΔX dXadj dΔX : ℝ) : ℝ :=
  (-1) * k₀ *
    (2 * (dXadj * Xadj + φ * ΔX * dΔX) + (1 + φ) * (Xadj * dΔX + dXadj * ΔX)) /
    (((Xadj + φ * ΔX) * (Xadj + ΔX)) ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».ammPriceDrift`. -/
theorem ammPriceDrift_def (k₀ φ Xadj ΔX dXadj dΔX : ℝ) :
    ammPriceDrift k₀ φ Xadj ΔX dXadj dΔX =
      (-1) * k₀ *
        (2 * (dXadj * Xadj + φ * ΔX * dΔX) + (1 + φ) * (Xadj * dΔX + dXadj * ΔX)) /
        (((Xadj + φ * ΔX) * (Xadj + ΔX)) ^ 2) := rfl

/-- Exact derivative of the constant-product post-trade pool price along any differentiable reserve
and order-flow curves `Xadj` and `Δ` whose denominators remain nonzero at `t`. -/
theorem hasDerivAt_ammBasePrice {Xadj Δ : ℝ → ℝ} {k₀ φ dXadj dΔX t : ℝ}
    (hX : HasDerivAt Xadj dXadj t) (hΔ : HasDerivAt Δ dΔX t)
    (hne₁ : Xadj t + φ * Δ t ≠ 0) (hne₂ : Xadj t + Δ t ≠ 0) :
    HasDerivAt (fun s ↦ ammBasePrice k₀ (Xadj s) φ (Δ s))
      (ammPriceDrift k₀ φ (Xadj t) (Δ t) dXadj dΔX) t := by
  let D : ℝ → ℝ := fun s ↦ (Xadj s + φ * Δ s) * (Xadj s + Δ s)
  have hD_ne : D t ≠ 0 := mul_ne_zero hne₁ hne₂
  have hD : HasDerivAt D
      ((dXadj + φ * dΔX) * (Xadj t + Δ t) + (Xadj t + φ * Δ t) * (dXadj + dΔX)) t :=
    (hX.add (hΔ.const_mul φ)).mul (hX.add hΔ)
  have hinv := (hD.inv hD_ne).const_mul k₀
  have hfn : (fun s ↦ k₀ * D⁻¹ s) = fun s ↦ ammBasePrice k₀ (Xadj s) φ (Δ s) := by
    ext s
    rw [ammBasePrice_def, div_eq_mul_inv]
    rfl
  rw [hfn] at hinv
  refine hinv.congr_deriv ?_
  rw [ammPriceDrift_def]
  change k₀ * (-((dXadj + φ * dΔX) * (Xadj t + Δ t) + (Xadj t + φ * Δ t) * (dXadj + dΔX)) /
      D t ^ 2) = _
  dsimp only [D]
  ring

/-- Aggregate base trader ETH displacement
$\Delta_t^X = -\frac{1}{|\iota|}\sum_{i \in \iota} \int_{(0, t]} \alpha_s^i\,ds$. -/
def baseTraderImpact {ι : Type*} [Fintype ι] (α : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  -(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».baseTraderImpact`. -/
theorem baseTraderImpact_def {ι : Type*} [Fintype ι] (α : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    baseTraderImpact α t ω =
      -(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume := rfl

/-- At time $t = 0$, `baseTraderImpact` is zero. -/
@[simp, grind =]
theorem baseTraderImpact_zero {ι : Type*} [Fintype ι] (α : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    baseTraderImpact α 0 ω = 0 := by
  simp [baseTraderImpact]

/-- Strong progressive measurability of `baseTraderImpact` when every trader control `α i` is
strongly progressively measurable. -/
theorem isStronglyProgressive_baseTraderImpact {ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {α : ι → ℝ≥0 → Ω → ℝ} (hα : ∀ i, IsStronglyProgressive ℱ (α i)) :
    IsStronglyProgressive ℱ (baseTraderImpact α) := by
  have hsum : IsStronglyProgressive ℱ
      (fun t ω ↦ ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume) :=
    IsStronglyProgressive.finsetSum fun i _ ↦ (hα i).integral_Ioc nnvolume 0
  exact (isStronglyProgressive_const ℱ (-(Fintype.card ι : ℝ)⁻¹)).mul hsum

/-- Reconciliation of `ammBaseEthReserve` with `baseTraderImpact`:
$X_0 - \frac{1}{|\iota|} \sum_i \int_0^t \alpha_s^i\,ds = X_0 + \Delta_t^X$. -/
theorem ammBaseEthReserve_eq_add_baseTraderImpact {ι : Type*} [Fintype ι] (X₀ : ℝ)
    (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ammBaseEthReserve X₀ α t ω = X₀ + baseTraderImpact α t ω := by
  rw [ammBaseEthReserve_def, baseTraderImpact_def]
  ring

/-- Mean instantaneous trader ETH rate $\frac{1}{|\iota|} \sum_{i \in \iota} \alpha_t^i$. -/
def meanTraderRate {ι : Type*} [Fintype ι] (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, α i t ω

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».meanTraderRate`. -/
theorem meanTraderRate_def {ι : Type*} [Fintype ι] (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    meanTraderRate α t ω = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, α i t ω := rfl

/-- Right-derivative on $[0, \infty)$ of `lpAdjustedEthReserve` for a continuous path `αLP · ω`. -/
theorem hasDerivWithinAt_lpAdjustedEthReserve_Ici (X₀ : ℝ) {αLP : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hα_cont : Continuous (fun s ↦ αLP s ω)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x : ℝ ↦ lpAdjustedEthReserve X₀ αLP x.toNNReal ω)
      (αLP t.toNNReal ω) (Set.Ici 0) t := by
  simpa only [lpAdjustedEthReserve_def] using
    (hasDerivWithinAt_integral_Ioc_nnvolume_Ici hα_cont ht).const_add X₀

/-- Right-derivative on $[0, \infty)$ of `baseTraderImpact` for continuous trader paths `α i · ω`,
showing $\frac{\partial}{\partial t}\Delta_t^X = -\frac{1}{|\iota|}\sum_{i \in \iota} \alpha_t^i$.
-/
theorem hasDerivWithinAt_baseTraderImpact_Ici {ι : Type*} [Fintype ι] {α : ι → ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hα_cont : ∀ i, Continuous (fun s ↦ α i s ω)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x : ℝ ↦ baseTraderImpact α x.toNNReal ω)
      (-meanTraderRate α t.toNNReal ω) (Set.Ici 0) t := by
  have hsum : HasDerivWithinAt
      (fun x : ℝ ↦ ∑ i : ι, ∫ s in Set.Ioc 0 x.toNNReal, α i s ω ∂nnvolume)
      (∑ i : ι, α i t.toNNReal ω) (Set.Ici 0) t := by
    simpa only [Finset.sum_fn] using HasDerivWithinAt.fun_sum fun i _ ↦
      hasDerivWithinAt_integral_Ioc_nnvolume_Ici (hα_cont i) ht
  refine (hsum.const_mul (-(Fintype.card ι : ℝ)⁻¹)).congr_deriv ?_
  rw [meanTraderRate_def]
  ring

/-- True right-derivative on $[0, \infty)$ of the deterministic LP-adjusted post-trade price
$t \mapsto \frac{k_0}{(X_t^{adj} + \phi \Delta_t^X)(X_t^{adj} + \Delta_t^X)}$ for continuous
controls with nonzero reserve factors. -/
theorem hasDerivWithinAt_lpAdjustedBasePrice_Ici {ι : Type*} [Fintype ι]
    {k₀ X₀ φ : ℝ} {αLP : ℝ≥0 → Ω → ℝ} {α : ι → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hαLP_cont : Continuous (fun s ↦ αLP s ω))
    (hα_cont : ∀ i, Continuous (fun s ↦ α i s ω)) {t : ℝ} (ht : 0 ≤ t)
    (hne₁ : lpAdjustedEthReserve X₀ αLP t.toNNReal ω +
      φ * baseTraderImpact α t.toNNReal ω ≠ 0)
    (hne₂ : lpAdjustedEthReserve X₀ αLP t.toNNReal ω +
      baseTraderImpact α t.toNNReal ω ≠ 0) :
    HasDerivWithinAt
      (fun x : ℝ ↦ ammBasePrice k₀ (lpAdjustedEthReserve X₀ αLP x.toNNReal ω) φ
        (baseTraderImpact α x.toNNReal ω))
      (ammPriceDrift k₀ φ (lpAdjustedEthReserve X₀ αLP t.toNNReal ω)
        (baseTraderImpact α t.toNNReal ω) (αLP t.toNNReal ω)
        (-meanTraderRate α t.toNNReal ω))
      (Set.Ici 0) t := by
  let Xadj : ℝ → ℝ := fun x ↦ lpAdjustedEthReserve X₀ αLP x.toNNReal ω
  let Δ : ℝ → ℝ := fun x ↦ baseTraderImpact α x.toNNReal ω
  have hX := hasDerivWithinAt_lpAdjustedEthReserve_Ici X₀ hαLP_cont ht
  have hΔ := hasDerivWithinAt_baseTraderImpact_Ici hα_cont ht
  let D : ℝ → ℝ := fun x ↦ (Xadj x + φ * Δ x) * (Xadj x + Δ x)
  have hD_ne : D t ≠ 0 := mul_ne_zero hne₁ hne₂
  have hD : HasDerivWithinAt D
      ((αLP t.toNNReal ω + φ * (-meanTraderRate α t.toNNReal ω)) * (Xadj t + Δ t) +
        (Xadj t + φ * Δ t) * (αLP t.toNNReal ω + -meanTraderRate α t.toNNReal ω))
      (Set.Ici 0) t :=
    (hX.add (hΔ.const_mul φ)).mul (hX.add hΔ)
  have hinv := (hD.inv hD_ne).const_mul k₀
  have hfn : (fun x ↦ k₀ * D⁻¹ x) =
      fun x ↦ ammBasePrice k₀ (Xadj x) φ (Δ x) := by
    ext x
    rw [ammBasePrice_def, div_eq_mul_inv]
    rfl
  rw [hfn] at hinv
  refine hinv.congr_deriv ?_
  rw [ammPriceDrift_def]
  change k₀ * (-((αLP t.toNNReal ω + φ * (-meanTraderRate α t.toNNReal ω)) * (Xadj t + Δ t) +
      (Xadj t + φ * Δ t) * (αLP t.toNNReal ω + -meanTraderRate α t.toNNReal ω)) / D t ^ 2) = _
  dsimp only [D, Xadj, Δ]
  ring

/-- LP-adjusted pool spot price process
$P_t = \frac{k_0}{(X_t^{adj} + \phi \Delta_t^X)(X_t^{adj} + \Delta_t^X)} + \sigma_0 W_t^0$
combining the two-stage deterministic swap curve with external common-noise diffusion
$\sigma_0 W_t^0$. -/
def lpAdjustedPoolPrice {ι : Type*} [Fintype ι] (k₀ X₀ φ : ℝ)
    (αLP : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (σ₀ : ℝ) (W₀ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ammBasePrice k₀ (lpAdjustedEthReserve X₀ αLP t ω) φ (baseTraderImpact α t ω) + σ₀ * W₀ t ω

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».lpAdjustedPoolPrice`. -/
theorem lpAdjustedPoolPrice_def {ι : Type*} [Fintype ι] (k₀ X₀ φ : ℝ)
    (αLP : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (σ₀ : ℝ) (W₀ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    lpAdjustedPoolPrice k₀ X₀ φ αLP α σ₀ W₀ t ω =
      ammBasePrice k₀ (lpAdjustedEthReserve X₀ αLP t ω) φ (baseTraderImpact α t ω) +
        σ₀ * W₀ t ω := rfl

/-- True Itô-process decomposition of `lpAdjustedPoolPrice` when the LP and trader controls are
strongly predictable with `P`-a.s. continuous paths and nonzero pool-reserve denominators:
`lpAdjustedPoolPrice` is an `IsItoProcess` with drift `ammPriceDrift` evaluated at
`(αLP, -meanTraderRate α)` and constant diffusion `σ₀`. -/
theorem isItoProcess_lpAdjustedPoolPrice {ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W₀ P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₀ t ω)) (hWp : IsStronglyPredictable ℱ W₀)
    {k₀ X₀ φ : ℝ}
    {αLP : ℝ≥0 → Ω → ℝ} (hαLP_pred : IsStronglyPredictable ℱ αLP)
    (hαLP_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ αLP t ω))
    {α : ι → ℝ≥0 → Ω → ℝ} (hα_pred : ∀ i, IsStronglyPredictable ℱ (α i))
    (hα_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ α i t ω))
    (hne₁ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      lpAdjustedEthReserve X₀ αLP t ω + φ * baseTraderImpact α t ω ≠ 0)
    (hne₂ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      lpAdjustedEthReserve X₀ αLP t ω + baseTraderImpact α t ω ≠ 0)
    (σ₀ : ℝ) :
    IsItoProcess ℱ W₀ P (lpAdjustedPoolPrice k₀ X₀ φ αLP α σ₀ W₀)
      (fun t ω ↦ ammPriceDrift k₀ φ (lpAdjustedEthReserve X₀ αLP t ω)
        (baseTraderImpact α t ω) (αLP t ω) (-meanTraderRate α t ω))
      (fun _ _ ↦ σ₀) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μP : ℝ≥0 → Ω → ℝ := fun t ω ↦ ammPriceDrift k₀ φ (lpAdjustedEthReserve X₀ αLP t ω)
    (baseTraderImpact α t ω) (αLP t ω) (-meanTraderRate α t ω)
  have hXadj_pred : IsStronglyPredictable ℱ (lpAdjustedEthReserve X₀ αLP) := by
    rw [show lpAdjustedEthReserve X₀ αLP = fun t ω ↦
        X₀ + ∫ s in Set.Ioc 0 t, αLP s ω ∂nnvolume from
      funext₂ (lpAdjustedEthReserve_def X₀ αLP)]
    exact stronglyMeasurable_const.add (isStronglyPredictable_integral_Ioc hαLP_pred)
  have hΔ_pred : IsStronglyPredictable ℱ (baseTraderImpact α) := by
    have hsum : IsStronglyPredictable ℱ
        (fun t ω ↦ ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume) := by
      change StronglyMeasurable[ℱ.predictable] _
      rw [show Function.uncurry (fun t ω ↦ ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume) =
          ∑ i : ι, Function.uncurry (fun t ω ↦ ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume) by
        ext ⟨t, ω⟩; simp]
      exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
        isStronglyPredictable_integral_Ioc (hα_pred i)
    rw [show baseTraderImpact α = fun t ω ↦
        -(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume from
      funext₂ (baseTraderImpact_def α)]
    exact hsum.const_mul _
  have hmean_pred : IsStronglyPredictable ℱ (meanTraderRate α) := by
    have hsum : IsStronglyPredictable ℱ (fun t ω ↦ ∑ i : ι, α i t ω) := by
      change StronglyMeasurable[ℱ.predictable] _
      rw [show Function.uncurry (fun t ω ↦ ∑ i : ι, α i t ω) =
          ∑ i : ι, Function.uncurry (α i) by ext ⟨t, ω⟩; simp]
      exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hα_pred i
    rw [show meanTraderRate α = fun t ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, α i t ω from
      funext₂ (meanTraderRate_def α)]
    exact hsum.const_mul _
  have hμ_pred : IsStronglyPredictable ℱ μP := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hneg_mean_pred : IsStronglyPredictable ℱ (fun t ω ↦ -meanTraderRate α t ω) :=
      StronglyMeasurable.neg hmean_pred
    have hnum1 : IsStronglyPredictable ℱ
        (fun t ω ↦ 2 * (αLP t ω * lpAdjustedEthReserve X₀ αLP t ω +
          φ * baseTraderImpact α t ω * (-meanTraderRate α t ω))) :=
      ((hαLP_pred.mul hXadj_pred).add ((hΔ_pred.const_mul φ).mul hneg_mean_pred)).const_mul 2
    have hnum2 : IsStronglyPredictable ℱ
        (fun t ω ↦ (1 + φ) * (lpAdjustedEthReserve X₀ αLP t ω *
          (-meanTraderRate α t ω) + αLP t ω * baseTraderImpact α t ω)) :=
      ((hXadj_pred.mul hneg_mean_pred).add (hαLP_pred.mul hΔ_pred)).const_mul (1 + φ)
    have hden : IsStronglyPredictable ℱ
        (fun t ω ↦ ((lpAdjustedEthReserve X₀ αLP t ω + φ * baseTraderImpact α t ω) *
          (lpAdjustedEthReserve X₀ αLP t ω + baseTraderImpact α t ω)) ^ 2) :=
      ((hXadj_pred.add (hΔ_pred.const_mul φ)).mul (hXadj_pred.add hΔ_pred)).pow 2
    exact ((hnum1.add hnum2).const_mul ((-1) * k₀)).div hden
  have hdet_cont : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ ammBasePrice k₀ (lpAdjustedEthReserve X₀ αLP t ω) φ
        (baseTraderImpact α t ω)) := by
    filter_upwards [hαLP_cont, ae_all_iff.mpr hα_cont, hne₁, hne₂] with ω hcLP hcα h1 h2
    have hXc : Continuous (fun t ↦ lpAdjustedEthReserve X₀ αLP t ω) :=
      continuous_const.add (continuous_integral_Ioc_of_forall_integrable
        (fun T ↦ integrableOn_of_continuous_Ioc hcLP T))
    have hΔc : Continuous (fun t ↦ baseTraderImpact α t ω) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_integral_Ioc_of_forall_integrable
          (fun T ↦ integrableOn_of_continuous_Ioc (hcα i) T))
    exact continuous_const.div ((hXc.add (continuous_const.mul hΔc)).mul (hXc.add hΔc))
      fun t ↦ mul_ne_zero (h1 t) (h2 t)
  have hμ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ μP t ω) := by
    filter_upwards [hαLP_cont, ae_all_iff.mpr hα_cont, hne₁, hne₂] with ω hcLP hcα h1 h2
    have hXc : Continuous (fun t ↦ lpAdjustedEthReserve X₀ αLP t ω) :=
      continuous_const.add (continuous_integral_Ioc_of_forall_integrable
        (fun T ↦ integrableOn_of_continuous_Ioc hcLP T))
    have hΔc : Continuous (fun t ↦ baseTraderImpact α t ω) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_integral_Ioc_of_forall_integrable
          (fun T ↦ integrableOn_of_continuous_Ioc (hcα i) T))
    have hmc : Continuous (fun t ↦ meanTraderRate α t ω) :=
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ hcα i)
    have hden_ne (t : ℝ≥0) :
        ((lpAdjustedEthReserve X₀ αLP t ω + φ * baseTraderImpact α t ω) *
          (lpAdjustedEthReserve X₀ αLP t ω + baseTraderImpact α t ω)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (h1 t) (h2 t))
    exact (continuous_const.mul
      ((continuous_const.mul ((hcLP.mul hXc).add ((continuous_const.mul hΔc).mul hmc.neg))).add
        (continuous_const.mul ((hXc.mul hmc.neg).add (hcLP.mul hΔc))))).div
      (((hXc.add (continuous_const.mul hΔc)).mul (hXc.add hΔc)).pow 2) hden_ne
  have hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μP s ω) (Set.Ioc 0 T) nnvolume :=
    hμ_cont.mono fun ω hcω T ↦ integrableOn_of_continuous_Ioc hcω T
  have hftc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ammBasePrice k₀ (lpAdjustedEthReserve X₀ αLP t ω) φ (baseTraderImpact α t ω) =
        ammBasePrice k₀ X₀ φ 0 + ∫ s in Set.Ioc 0 t, μP s ω ∂nnvolume := by
    filter_upwards [hαLP_cont, ae_all_iff.mpr hα_cont, hne₁, hne₂, hμ_cont]
      with ω hcLP hcα h1 h2 hcμ t
    by_cases ht0 : t = 0
    · subst ht0
      simp
    · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
      let F : ℝ → ℝ := fun x ↦ ammBasePrice k₀ (lpAdjustedEthReserve X₀ αLP x.toNNReal ω) φ
        (baseTraderImpact α x.toNNReal ω)
      let f : ℝ → ℝ := fun x ↦ μP x.toNNReal ω
      have hXc : Continuous (fun s ↦ lpAdjustedEthReserve X₀ αLP s ω) :=
        continuous_const.add (continuous_integral_Ioc_of_forall_integrable
          (fun T ↦ integrableOn_of_continuous_Ioc hcLP T))
      have hΔc : Continuous (fun s ↦ baseTraderImpact α s ω) :=
        continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
          continuous_integral_Ioc_of_forall_integrable
            (fun T ↦ integrableOn_of_continuous_Ioc (hcα i) T))
      have hFc : Continuous F :=
        (continuous_const.div ((hXc.add (continuous_const.mul hΔc)).mul (hXc.add hΔc))
          fun s ↦ mul_ne_zero (h1 s) (h2 s)).comp continuous_real_toNNReal
      have hf_cont : ContinuousOn f (Set.Icc 0 (t : ℝ)) :=
        (hcμ.comp continuous_real_toNNReal).continuousOn
      have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) t, HasDerivAt F (f x) x := fun x hx ↦
        ((hasDerivWithinAt_lpAdjustedBasePrice_Ici hcLP hcα hx.1.le (h1 x.toNNReal)
          (h2 x.toNNReal)).hasDerivAt (Ici_mem_nhds hx.1))
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := 0) (b := (t : ℝ))
        (NNReal.coe_pos.mpr ht_pos) hderiv
        (hf_cont.intervalIntegrable_of_Icc t.coe_nonneg)
        (hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have hF0 : F 0 = ammBasePrice k₀ X₀ φ 0 := by simp [F]
      have hFt : F (t : ℝ) = ammBasePrice k₀ (lpAdjustedEthReserve X₀ αLP t ω) φ
          (baseTraderImpact α t ω) := by simp [F, Real.toNNReal_coe]
      have hI : (∫ x in (0 : ℝ)..(t : ℝ), f x) = ∫ s in Set.Ioc 0 t, μP s ω ∂nnvolume := by
        simpa [f, Real.toNNReal_coe] using intervalIntegral_eq_Ioc_nnvolume f t
      linarith
  have hbase_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ ammBasePrice k₀ (lpAdjustedEthReserve X₀ αLP t ω) φ (baseTraderImpact α t ω)) :=
    (stronglyMeasurable_const : IsStronglyPredictable ℱ (fun _ _ ↦ k₀)).div
      ((hXadj_pred.add (hΔ_pred.const_mul φ)).mul (hXadj_pred.add hΔ_pred))
  have hP_pred : IsStronglyPredictable ℱ (lpAdjustedPoolPrice k₀ X₀ φ αLP α σ₀ W₀) := by
    rw [show lpAdjustedPoolPrice k₀ X₀ φ αLP α σ₀ W₀ = fun t ω ↦
      ammBasePrice k₀ (lpAdjustedEthReserve X₀ αLP t ω) φ (baseTraderImpact α t ω) +
        σ₀ * W₀ t ω from funext₂ (lpAdjustedPoolPrice_def k₀ X₀ φ αLP α σ₀ W₀)]
    exact hbase_pred.add (hWp.const_mul σ₀)
  have hP_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ lpAdjustedPoolPrice k₀ X₀ φ αLP α σ₀ W₀ t ω) := by
    filter_upwards [hdet_cont, hcW] with ω hc1 hc2
    simp_rw [lpAdjustedPoolPrice_def]
    exact hc1.add (continuous_const.mul hc2)
  have hσ_lbi : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ σ₀) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have h1_lbi : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  refine ⟨hW, hcW, hP_pred, hP_cont, hμ_pred, hμ_int, hσ_lbi, ?_⟩
  filter_upwards [hW.eval_zero_ae_eq_zero, hftc,
    hW.localItoIntegral_const_mul_indist hcW σ₀ h1_lbi,
    hW.localItoIntegral_one_indist hcW] with ω hW0 h_eq hcm h1 t
  have hσ1 : (fun s ω' ↦ σ₀ * (1 : ℝ≥0 → Ω → ℝ) s ω') = (fun _ _ ↦ σ₀) := by
    ext s ω'
    simp
  have hloc : hW.localItoIntegral (fun _ _ ↦ σ₀) t ω = σ₀ * W₀ t ω := by
    rw [← hσ1, hcm t, h1 t]
  have hP0 : lpAdjustedPoolPrice k₀ X₀ φ αLP α σ₀ W₀ 0 ω = ammBasePrice k₀ X₀ φ 0 := by
    simp [lpAdjustedPoolPrice_def, hW0]
  rw [lpAdjustedPoolPrice_def, h_eq t, hP0, hloc]

/-- The price-drift formula printed in Section 3.1 (`\label{Pool 3: Eq: Dinamica del precio}`),
obtained by substituting the sign-flipped `+(1/N) ∑ α^i` for `d(Δ^X)/dt`. -/
def printedPriceDrift {ι : Type*} [Fintype ι] (k₀ φ X₀ : ℝ)
    (αLP : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ammPriceDrift k₀ φ (lpAdjustedEthReserve X₀ αLP t ω) (baseTraderImpact α t ω)
    (αLP t ω) (meanTraderRate α t ω)

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».printedPriceDrift`. -/
theorem printedPriceDrift_def {ι : Type*} [Fintype ι] (k₀ φ X₀ : ℝ)
    (αLP : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    printedPriceDrift k₀ φ X₀ αLP α t ω =
      ammPriceDrift k₀ φ (lpAdjustedEthReserve X₀ αLP t ω) (baseTraderImpact α t ω)
        (αLP t ω) (meanTraderRate α t ω) := rfl

/-- Exact discrepancy between the printed price drift and the true time derivative of the
post-trade pool price: flipping the sign of `meanTraderRate` introduces a difference proportional
to `meanTraderRate` and `2 φ Δ_t^X + (1 + φ) X_t^{adj}`. -/
theorem printedPriceDrift_sub_true {ι : Type*} [Fintype ι] (k₀ φ X₀ : ℝ)
    (αLP : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    printedPriceDrift k₀ φ X₀ αLP α t ω -
        ammPriceDrift k₀ φ (lpAdjustedEthReserve X₀ αLP t ω) (baseTraderImpact α t ω)
          (αLP t ω) (-meanTraderRate α t ω) =
      -2 * k₀ * (2 * φ * baseTraderImpact α t ω +
        (1 + φ) * lpAdjustedEthReserve X₀ αLP t ω) * meanTraderRate α t ω /
      (((lpAdjustedEthReserve X₀ αLP t ω + φ * baseTraderImpact α t ω) *
        (lpAdjustedEthReserve X₀ αLP t ω + baseTraderImpact α t ω)) ^ 2) := by
  rw [printedPriceDrift_def, ammPriceDrift_def, ammPriceDrift_def]
  ring

/-- Concrete admissible continuous-control witness refuting the sign of the trader rate in the
printed price-drift formula (`Interactions.tex:29–39`): on a nontrivial sample space (`Bool`) with
$X_0 = 2$, $Y_0 = 2$, $k_0 = 4$, $\tau = 1/2$ ($\phi = 1/2$), two traders (`Fin 2`) with
$\alpha^0 = 1$, $\alpha^1 = 1/2$ (mean trader rate $3/4$), and nonzero LP rate $\alpha^{LP} = 1/2$,
the true right-derivative of the pool price at $t = 0$ is $+1/16$ whereas `printedPriceDrift`
gives $-17/16$. -/
theorem exists_printedPriceDrift_ne_true_deriv :
    ∃ (X₀ Y₀ k₀ τ φ : ℝ) (αLP : ℝ≥0 → Bool → ℝ)
      (α : Fin 2 → ℝ≥0 → Bool → ℝ) (ω : Bool) (d : ℝ),
      Nontrivial Bool ∧ 0 < X₀ ∧ 0 < Y₀ ∧ k₀ = X₀ * Y₀ ∧ τ ∈ Set.Ioo 0 1 ∧ φ = 1 - τ ∧
        (∀ t ω', αLP t ω' ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∀ i t ω', α i t ω' ∈ Set.Icc (-1 : ℝ) 1) ∧
        HasDerivWithinAt
          (fun x : ℝ ↦ ammBasePrice k₀ (lpAdjustedEthReserve X₀ αLP x.toNNReal ω) φ
            (baseTraderImpact α x.toNNReal ω))
          d (Set.Ici 0) 0 ∧
        d ≠ printedPriceDrift k₀ φ X₀ αLP α 0 ω := by
  let α : Fin 2 → ℝ≥0 → Bool → ℝ := fun i _ _ ↦ if i = 0 then 1 else 1 / 2
  refine ⟨2, 2, 4, 1 / 2, 1 / 2, fun _ _ ↦ 1 / 2, α, true, 1 / 16,
    inferInstance, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    fun i _ _ ↦ by fin_cases i <;> norm_num [α], ?_, ?_⟩
  · have hder := hasDerivWithinAt_lpAdjustedBasePrice_Ici (X₀ := 2) (k₀ := 4) (φ := 1 / 2)
      (αLP := fun _ _ ↦ (1 / 2 : ℝ)) (α := α) (ω := true)
      continuous_const (fun i ↦ by fin_cases i <;> exact continuous_const)
      le_rfl (by norm_num) (by norm_num)
    refine hder.congr_deriv ?_
    simp [ammPriceDrift_def, meanTraderRate_def, Fin.sum_univ_two, α]
    norm_num
  · rw [printedPriceDrift_def, ammPriceDrift_def, lpAdjustedEthReserve_zero,
      baseTraderImpact_zero, meanTraderRate_def]
    simp [Fin.sum_univ_two, α]
    norm_num

end LPAdjustedPriceDynamics

/-! ### 2. Section 3.2 Constant-Product Slippage and Trader Dynamics -/

section Slippage

variable {Ω : Type*}

/-- Pool-reserve slippage rate $S(x_1, r_1) = \frac{x_1}{r_1}$ for trade size $x_1$ against pool
reserve $r_1$. -/
def ammSlippage (x₁ r₁ : ℝ) : ℝ := x₁ / r₁

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».ammSlippage`. -/
theorem ammSlippage_def (x₁ r₁ : ℝ) : ammSlippage x₁ r₁ = x₁ / r₁ := rfl

/-- Zero trade size incurs zero slippage. -/
@[simp, grind =]
theorem ammSlippage_zero_left (r₁ : ℝ) : ammSlippage 0 r₁ = 0 := by
  simp [ammSlippage]

/-- Effective execution price discrepancy $S_{eff}(x_1, x_2, m) = \frac{x_1 / x_2}{m} - 1$ for
exchanging $x_1$ units of token 1 for $x_2$ units of token 2 relative to spot price $m$. -/
def ammEffectiveSlippage (x₁ x₂ m : ℝ) : ℝ := (x₁ / x₂) / m - 1

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».ammEffectiveSlippage`. -/
theorem ammEffectiveSlippage_def (x₁ x₂ m : ℝ) :
    ammEffectiveSlippage x₁ x₂ m = (x₁ / x₂) / m - 1 := rfl

/-- **Exact zero-fee constant-product slippage identity**: for a swap $(x_1, x_2)$ preserving the
constant product $(r_1 + x_1)(r_2 - x_2) = r_1 r_2$ at spot price $m = r_1 / r_2$ with
$r_1, r_2, x_2 \ne 0$, the effective execution slippage `(x₁ / x₂) / m - 1` equals `x₁ / r₁`. -/
theorem ammEffectiveSlippage_eq_ammSlippage {r₁ r₂ x₁ x₂ m : ℝ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hx₂ : x₂ ≠ 0) (hcp : (r₁ + x₁) * (r₂ - x₂) = r₁ * r₂) (hm : m = r₁ / r₂) :
    ammEffectiveSlippage x₁ x₂ m = ammSlippage x₁ r₁ := by
  have hrel : r₂ * x₁ = (r₁ + x₁) * x₂ := by linarith
  rw [ammEffectiveSlippage_def, ammSlippage_def, hm]
  have hx₁_ratio : x₁ / x₂ = (r₁ + x₁) / r₂ := by
    rw [div_eq_div_iff hx₂ hr₂]
    linarith
  rw [hx₁_ratio]
  field_simp [hr₁, hr₂]
  ring

/-- Slippage-adjusted continuous-time trader USDT inventory trajectory
$Y_t = Y_0 + \int_{(0, t]} (-\alpha_s (1 - S(s, \alpha_s)) \frac{1 + \phi^2}{2\phi} P_s)\,ds$.
-/
def slippageTraderUsdt (Y₀ : Ω → ℝ) (φ : ℝ) (α poolEth price : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Y₀ ω + ∫ s in Set.Ioc 0 t,
    (-α s ω * (1 - ammSlippage (α s ω) (poolEth s ω)) * ammMidPriceFactor φ * price s ω)
      ∂nnvolume

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».slippageTraderUsdt`. -/
theorem slippageTraderUsdt_def (Y₀ : Ω → ℝ) (φ : ℝ) (α poolEth price : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    slippageTraderUsdt Y₀ φ α poolEth price t ω =
      Y₀ ω + ∫ s in Set.Ioc 0 t,
        (-α s ω * (1 - ammSlippage (α s ω) (poolEth s ω)) * ammMidPriceFactor φ * price s ω)
          ∂nnvolume := rfl

/-- At time $t = 0$, `slippageTraderUsdt` equals the initial USDT inventory $Y_0(\omega)$. -/
@[simp, grind =]
theorem slippageTraderUsdt_zero (Y₀ : Ω → ℝ) (φ : ℝ) (α poolEth price : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    slippageTraderUsdt Y₀ φ α poolEth price 0 ω = Y₀ ω := by
  simp [slippageTraderUsdt]

private lemma isStronglyPredictable_slippageTraderUsdtDrift {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (φ : ℝ) {α poolEth price : ℝ≥0 → Ω → ℝ}
    (hα_pred : IsStronglyPredictable ℱ α) (hX_pred : IsStronglyPredictable ℱ poolEth)
    (hP_pred : IsStronglyPredictable ℱ price) :
    IsStronglyPredictable ℱ
      (fun t ω ↦ -α t ω * (1 - ammSlippage (α t ω) (poolEth t ω)) *
        ammMidPriceFactor φ * price t ω) := by
  have hS : IsStronglyPredictable ℱ
      (fun t ω ↦ 1 - ammSlippage (α t ω) (poolEth t ω)) :=
    (stronglyMeasurable_const : IsStronglyPredictable ℱ (fun _ _ ↦ (1 : ℝ))).sub
      (hα_pred.div hX_pred)
  have h1 : IsStronglyPredictable ℱ
      (fun t ω ↦ -α t ω * (1 - ammSlippage (α t ω) (poolEth t ω)) * ammMidPriceFactor φ) := by
    rw [show (fun t ω ↦ -α t ω * (1 - ammSlippage (α t ω) (poolEth t ω)) *
        ammMidPriceFactor φ) = fun t ω ↦ ammMidPriceFactor φ *
        (-α t ω * (1 - ammSlippage (α t ω) (poolEth t ω))) by ext t ω; ring]
    exact (hα_pred.neg.mul hS).const_mul (ammMidPriceFactor φ)
  exact h1.mul hP_pred

/-- `slippageTraderUsdt` is a genuine one-dimensional continuous Brownian `IsItoProcess` with drift
$-\alpha_t (1 - S(t, \alpha_t)) \frac{1 + \phi^2}{2\phi} P_t$ and zero diffusion. -/
theorem isItoProcess_slippageTraderUsdt {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {Y₀ : Ω → ℝ} (hY₀ : StronglyMeasurable[ℱ 0] Y₀)
    (φ : ℝ) {α poolEth price : ℝ≥0 → Ω → ℝ} (hα_pred : IsStronglyPredictable ℱ α)
    (hX_pred : IsStronglyPredictable ℱ poolEth) (hP_pred : IsStronglyPredictable ℱ price)
    (h_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ -α s ω * (1 - ammSlippage (α s ω) (poolEth s ω)) *
        ammMidPriceFactor φ * price s ω) (Set.Ioc 0 T) nnvolume) :
    IsItoProcess ℱ W P (slippageTraderUsdt Y₀ φ α poolEth price)
      (fun t ω ↦ -α t ω * (1 - ammSlippage (α t ω) (poolEth t ω)) *
        ammMidPriceFactor φ * price t ω) 0 :=
  isItoProcess_zero_diff hW hc hY₀
    (isStronglyPredictable_slippageTraderUsdtDrift ℱ φ hα_pred hX_pred hP_pred) h_int
    (slippageTraderUsdt_def Y₀ φ α poolEth price)

/-- Specialization of `isItoProcess_slippageTraderUsdt` to an `IsInitialL2` initial inventory,
a strongly predictable control valued in a bounded control set $A \subseteq \mathbb{R}$, a
strongly predictable pool reserve uniformly bounded away from zero, and a strongly predictable
pathwise locally bounded price process. -/
theorem isItoProcess_slippageTraderUsdt_of_admissible {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {A : Set ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Y₀ : Ω → ℝ} (hY₀ : IsInitialL2 ℱ P Y₀) (φ : ℝ)
    {α poolEth price : ℝ≥0 → Ω → ℝ} (hα_pred : IsStronglyPredictable ℱ α)
    (hα_mem : ∀ t ω, α t ω ∈ A) (hA : Bornology.IsBounded A)
    (hX_pred : IsStronglyPredictable ℱ poolEth) {c : ℝ} (hc_pos : 0 < c)
    (hX_bdd : ∀ t ω, c ≤ |poolEth t ω|) (hP_pred : IsStronglyPredictable ℱ price)
    (hP_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ∈ Set.Ioc 0 T, |price s ω| ≤ M) :
    IsItoProcess ℱ W P (slippageTraderUsdt Y₀ φ α poolEth price)
      (fun t ω ↦ -α t ω * (1 - ammSlippage (α t ω) (poolEth t ω)) *
        ammMidPriceFactor φ * price t ω) 0 := by
  have hα_adm : IsAdmissibleControl ℱ A α := ⟨hα_pred.isStronglyProgressive, hα_mem⟩
  obtain ⟨C, hC0, hC⟩ := hα_adm.exists_abs_le_of_isBounded hA
  let μ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    -α t ω * (1 - ammSlippage (α t ω) (poolEth t ω)) * ammMidPriceFactor φ * price t ω
  have hμ_pred : IsStronglyPredictable ℱ μ :=
    isStronglyPredictable_slippageTraderUsdtDrift ℱ φ hα_pred hX_pred hP_pred
  have h_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Set.Ioc 0 T) nnvolume := by
    filter_upwards [hP_bdd] with ω hPω T
    obtain ⟨M, hM⟩ := hPω T
    let B : ℝ := C * (1 + C / c) * |ammMidPriceFactor φ| * max M 0
    have hsm : StronglyMeasurable (fun s ↦ μ s ω) :=
      ((hμ_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable
    refine (integrableOn_const (C := B) (hs := by simp)).mono' hsm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have hS : |1 - ammSlippage (α s ω) (poolEth s ω)| ≤ 1 + C / c := by
      rw [ammSlippage_def]
      calc |1 - α s ω / poolEth s ω| ≤ |1| + |α s ω / poolEth s ω| := abs_sub 1 _
        _ = 1 + |α s ω| / |poolEth s ω| := by rw [abs_one, abs_div]
        _ ≤ 1 + C / c := by
            linarith [div_le_div₀ hC0 (hC s ω) hc_pos (hX_bdd s ω)]
    have hP_le : |price s ω| ≤ max M 0 := (hM s hs).trans (le_max_left M 0)
    have h1 : |-α s ω| * |1 - ammSlippage (α s ω) (poolEth s ω)| ≤ C * (1 + C / c) := by
      rw [abs_neg]
      exact mul_le_mul (hC s ω) hS (abs_nonneg _) hC0
    have h2 : |-α s ω * (1 - ammSlippage (α s ω) (poolEth s ω)) * ammMidPriceFactor φ| ≤
        C * (1 + C / c) * |ammMidPriceFactor φ| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    simpa only [μ, Real.norm_eq_abs, abs_mul] using
      mul_le_mul h2 hP_le (abs_nonneg _) (by positivity)
  exact isItoProcess_slippageTraderUsdt hW hc hY₀.stronglyMeasurable_zero φ hα_pred hX_pred
    hP_pred h_int

end Slippage

/-! ### 3. Section 3.4 Combined Pool ETH Reserves -/

section FullPoolReserves

/-- Full pool ETH reserve trajectory integrating LP liquidity provision, arbitrageur LVR impact,
and average trader order flow:
$X_t := X_t^{adj} + \int_0^t \ell(P_s)\,ds - \frac{1}{|\iota|} \sum_{i \in \iota}
\int_0^t \alpha_s^i\,ds$. -/
def fullPoolEthReserve {ι Ω : Type*} [Fintype ι] (X₀ : ℝ) (αLP : ℝ≥0 → Ω → ℝ) (σ : ℝ)
    (V : ℝ → ℝ) (price : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  lpAdjustedEthReserve X₀ αLP t ω + lvrProcess σ V price t ω -
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».fullPoolEthReserve`. -/
theorem fullPoolEthReserve_def {ι Ω : Type*} [Fintype ι] (X₀ : ℝ) (αLP : ℝ≥0 → Ω → ℝ)
    (σ : ℝ) (V : ℝ → ℝ) (price : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fullPoolEthReserve X₀ αLP σ V price α t ω =
      lpAdjustedEthReserve X₀ αLP t ω + lvrProcess σ V price t ω -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ s in Set.Ioc 0 t, α i s ω ∂nnvolume := rfl

/-- At time $t = 0$, `fullPoolEthReserve` equals the initial pool ETH reserve $X_0$. -/
@[simp, grind =]
theorem fullPoolEthReserve_zero {ι Ω : Type*} [Fintype ι] (X₀ : ℝ) (αLP : ℝ≥0 → Ω → ℝ)
    (σ : ℝ) (V : ℝ → ℝ) (price : ℝ≥0 → Ω → ℝ) (α : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    fullPoolEthReserve X₀ αLP σ V price α 0 ω = X₀ := by
  simp [fullPoolEthReserve]

/-- Expressing `fullPoolEthReserve` as `lpAdjustedEthReserve + lvrProcess + baseTraderImpact`. -/
theorem fullPoolEthReserve_eq_lpAdjusted_add_lvr_add_impact {ι Ω : Type*} [Fintype ι]
    (X₀ : ℝ) (αLP : ℝ≥0 → Ω → ℝ) (σ : ℝ) (V : ℝ → ℝ) (price : ℝ≥0 → Ω → ℝ)
    (α : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    fullPoolEthReserve X₀ αLP σ V price α t ω =
      lpAdjustedEthReserve X₀ αLP t ω + lvrProcess σ V price t ω + baseTraderImpact α t ω := by
  rw [fullPoolEthReserve_def, baseTraderImpact_def]
  ring

/-- Strong progressive measurability of `fullPoolEthReserve` when the LP control, trader controls,
and spot price are strongly predictable. -/
theorem isStronglyProgressive_fullPoolEthReserve {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} (X₀ : ℝ) {αLP : ℝ≥0 → Ω → ℝ}
    (hαLP : IsStronglyProgressive ℱ αLP) (σ : ℝ) (V : ℝ → ℝ) {price : ℝ≥0 → Ω → ℝ}
    (hP : IsStronglyPredictable ℱ price) {α : ι → ℝ≥0 → Ω → ℝ}
    (hα : ∀ i, IsStronglyProgressive ℱ (α i)) :
    IsStronglyProgressive ℱ (fullPoolEthReserve X₀ αLP σ V price α) := by
  rw [show fullPoolEthReserve X₀ αLP σ V price α = fun t ω ↦
      lpAdjustedEthReserve X₀ αLP t ω + lvrProcess σ V price t ω +
        baseTraderImpact α t ω from
    funext₂ (fullPoolEthReserve_eq_lpAdjusted_add_lvr_add_impact X₀ αLP σ V price α)]
  exact ((isStronglyProgressive_lpAdjustedEthReserve X₀ hαLP).add
    (isStronglyPredictable_lvrProcess σ V hP).isStronglyProgressive).add
    (isStronglyProgressive_baseTraderImpact hα)

end FullPoolReserves

end Papers.arxiv_2603_17539

end
end
