module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa, Priyank Sinha, "On
   Analyzing the Conditions for Stability of Opportunistic Supply Chains Under Network Growth",
   arXiv:2601.11566 (v1), https://arxiv.org/abs/2601.11566. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11566.Defs
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.BrownianMotion.Integral.Integrable
import TauCeti.Probability.Process.StochasticInterval

/-!
# Model Formulation Properties (`arXiv:2601.11566`, Sections 2 & 4.1, Appendix A)

This module proves the structural identities, analytic properties, and probabilistic identities for
the model primitives defined in `Papers.arxiv_2601_11566.Defs`:

1. **Section 2.1 — Network representation**: bounds and injectivity of `edgeIndicator`, subset/empty
   properties of `outgoingLinks`, symmetry/distinctness/insert/erase for `IsSingleEdgeToggle`, and
   equivalence-relation lemmas for `IsUnilateralOutgoingMod`.
2. **Section 2.2 — Stochastic pricing via GBM (`\label{subsec_stoch_price}`, Eqs. (1)–(2))**:
   positivity, multiplicative increment transitions, initial condition, log-normal law, `L^p`
   integrability, exact first and second moments of `supplierPrice`, and verification that
   `supplierPrice` solves the GBM Itô SDE `dp_i = μ p_i dt + σ p_i dW_i`
   (`isItoProcess_supplierPrice`, `isItoProcess_supplierPrice_gluedWiener`,
   `exists_isItoProcess_supplierPrice`).
3. **Section 2.3 — Contracts, distributor profit, and consumer surplus (`\label{subsec_contracts}`,
   Eqs. (3)–(8))**: GBM contract price positivity `supplierContractAt_unitPrice_pos`, conditional
   and unconditional expectation of distributor profit (`condExp_realizedDistributorProfit_eq`,
   `integral_realizedDistributorProfit_eq`, `integral_supplierContract_realizedProfit_eq`),
   evaluation of the willingness-to-pay integral `customerWTP_eq`, and consumer utility identities
   and first-order conditions (`customerUtility_eq`, `customerUtility_simplified`,
   `hasDerivAt_customerUtility`, `deriv_customerUtility_zero_rebate_eq_zero_iff`,
   `customerUtility_at_optimalCustomerQuantity`).
4. **Section 2.4 & Appendix A — Belief updating (`\label{sec_belief_update}`, Eqs. (9),
   (13)–(16))**:
   invariance of `[0, 1]` and `(0, 1)`, monotonicity of `smoothedBeliefUpdate`, invariance and
   normalization of `bayesBeliefUpdate` and `recursiveTypeBeliefUpdate`, probability-space
   Bayesian conditioning (`cond_eq_bayesBeliefUpdate`, `cond_eq_recursiveTypeBeliefUpdate`), and
   exact multiplicative odds and additive log-odds Bayesian updates.
5. **Section 2.5 — LOLOG network probabilities (`\label{subsec_lolog}`, Eq. (10))**: positivity and
   normalization of `lologConfigProb` and `lologToggleProb`, and reduction of two-state choice and
   link-activation probabilities to `Real.sigmoid` (`lologConfigProb_pair_eq_sigmoid`,
   `lologToggleProb_pair_eq_sigmoid`).
6. **Section 4.1 — Resilience metrics**: bounds
   `meanLinkSurvivalProb ∈ [0, 1]`, `0 ≤ nodeChurnRate`, and temporal average bounds.

## Main declarations

- `Papers.arxiv_2601_11566.edgeIndicator_injective`,
  `Papers.arxiv_2601_11566.isSingleEdgeToggle_insert`,
  `Papers.arxiv_2601_11566.isSingleEdgeToggle_erase`.
- `Papers.arxiv_2601_11566.supplierPrice_pos`,
  `Papers.arxiv_2601_11566.hasLaw_supplierPrice`,
  `Papers.arxiv_2601_11566.integral_supplierPrice`,
  `Papers.arxiv_2601_11566.integral_sq_supplierPrice`,
  `Papers.arxiv_2601_11566.isItoProcess_supplierPrice`,
  `Papers.arxiv_2601_11566.isItoProcess_supplierPrice_gluedWiener`,
  `Papers.arxiv_2601_11566.exists_isItoProcess_supplierPrice`.
- `Papers.arxiv_2601_11566.supplierContractAt_unitPrice_pos`,
  `Papers.arxiv_2601_11566.condExp_realizedDistributorProfit_eq`,
  `Papers.arxiv_2601_11566.integral_realizedDistributorProfit_eq`,
  `Papers.arxiv_2601_11566.integral_supplierContract_realizedProfit_eq`,
  `Papers.arxiv_2601_11566.customerWTP_eq`, `Papers.arxiv_2601_11566.customerUtility_eq`,
  `Papers.arxiv_2601_11566.customerUtility_simplified`,
  `Papers.arxiv_2601_11566.hasDerivAt_customerUtility`,
  `Papers.arxiv_2601_11566.deriv_customerUtility_zero_rebate_eq_zero_iff`,
  `Papers.arxiv_2601_11566.customerUtility_at_optimalCustomerQuantity`.
- `Papers.arxiv_2601_11566.smoothedBeliefUpdate_mem_Ioo`,
  `Papers.arxiv_2601_11566.bayesBeliefUpdate_mem_Ioo`,
  `Papers.arxiv_2601_11566.sum_recursiveTypeBeliefUpdate_eq_one`,
  `Papers.arxiv_2601_11566.cond_eq_bayesBeliefUpdate`,
  `Papers.arxiv_2601_11566.cond_eq_recursiveTypeBeliefUpdate`,
  `Papers.arxiv_2601_11566.beliefOdds_bayesBeliefUpdate`,
  `Papers.arxiv_2601_11566.log_beliefOdds_bayesBeliefUpdate`.
- `Papers.arxiv_2601_11566.sum_lologConfigProb_eq_one`,
  `Papers.arxiv_2601_11566.lologConfigProb_pair_eq_sigmoid`,
  `Papers.arxiv_2601_11566.lologToggleProb_pos`,
  `Papers.arxiv_2601_11566.lologToggleProb_le_one`,
  `Papers.arxiv_2601_11566.lologToggleProb_pair_eq_sigmoid`.
- `Papers.arxiv_2601_11566.meanLinkSurvivalProb_mem_Icc`,
  `Papers.arxiv_2601_11566.avgMeanLinkSurvivalProb_mem_Icc`,
  `Papers.arxiv_2601_11566.nodeChurnRate_nonneg`.

## Source correspondence

Anchored to `output.tex`:
- Section 2.1 (lines 216–225), Section 2.2 (lines 226–241), Section 2.3 (lines 242–313),
  Section 2.4 (lines 315–326), Section 2.5 (lines 327–343), Section 4.1 (lines 818–840), and
  Appendix A (lines 981–1030).

## Formalization Notes

None (see `Papers.arxiv_2601_11566.Defs` for the index-suppression note on Appendix A, Eq. (14)).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2601_11566

/-! ### Section 2.1: Network Representation -/

/-- The edge indicator of an active link `e ∈ G` equals `1`. -/
theorem edgeIndicator_of_mem {V : Type*} [DecidableEq V] {G : Finset (V × V)} {e : V × V}
    (he : e ∈ G) : edgeIndicator G e = 1 := by
  simp [edgeIndicator_apply, he]

/-- The edge indicator of an inactive link `e ∉ G` equals `0`. -/
theorem edgeIndicator_of_notMem {V : Type*} [DecidableEq V] {G : Finset (V × V)} {e : V × V}
    (he : e ∉ G) : edgeIndicator G e = 0 := by
  simp [edgeIndicator_apply, he]

/-- The edge indicator is nonnegative. -/
theorem edgeIndicator_nonneg {V : Type*} [DecidableEq V] (G : Finset (V × V)) (e : V × V) :
    0 ≤ edgeIndicator G e := by
  rw [edgeIndicator_apply]
  split_ifs <;> norm_num

/-- The edge indicator is at most `1`. -/
theorem edgeIndicator_le_one {V : Type*} [DecidableEq V] (G : Finset (V × V)) (e : V × V) :
    edgeIndicator G e ≤ 1 := by
  rw [edgeIndicator_apply]
  split_ifs <;> norm_num

/-- The edge indicator lies in `[0, 1]`. -/
theorem edgeIndicator_mem_Icc {V : Type*} [DecidableEq V] (G : Finset (V × V)) (e : V × V) :
    edgeIndicator G e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨edgeIndicator_nonneg G e, edgeIndicator_le_one G e⟩

/-- The edge indicator of the empty network equals `0` for every pair `e`. -/
theorem edgeIndicator_empty {V : Type*} [DecidableEq V] (e : V × V) :
    edgeIndicator (∅ : Finset (V × V)) e = 0 := by
  simp [edgeIndicator_apply]

/-- The edge-indicator embedding `G ↦ edgeIndicator G` into `{0, 1}^{V × V} ⊆ ℝ^{V × V}` is
injective. -/
theorem edgeIndicator_injective {V : Type*} [DecidableEq V] :
    Function.Injective (edgeIndicator (V := V)) := by
  intro G₁ G₂ h
  ext e
  have he := congr_fun h e
  simp only [edgeIndicator_apply] at he
  split_ifs at he with h₁ h₂ h₂
  · exact iff_of_true h₁ h₂
  · exfalso; norm_num at he
  · exfalso; norm_num at he
  · exact iff_of_false h₁ h₂

/-- Every outgoing link of agent `i` in `G` is an active link in `G`. -/
theorem outgoingLinks_subset {V : Type*} [DecidableEq V] (G : Finset (V × V)) (i : V) :
    outgoingLinks G i ⊆ G := by
  rw [outgoingLinks_def]
  exact Finset.filter_subset _ G

@[simp]
theorem outgoingLinks_empty {V : Type*} [DecidableEq V] (i : V) :
    outgoingLinks (∅ : Finset (V × V)) i = ∅ := by
  rw [outgoingLinks_def]
  exact Finset.filter_empty _

/-- Single-edge toggling is symmetric. -/
theorem IsSingleEdgeToggle.symm {V : Type*} [DecidableEq V] {G G' : Finset (V × V)}
    (h : IsSingleEdgeToggle G G') : IsSingleEdgeToggle G' G := by
  simpa only [isSingleEdgeToggle_iff, symmDiff_comm] using h

/-- Two configurations related by a single-edge toggle are distinct. -/
theorem IsSingleEdgeToggle.ne {V : Type*} [DecidableEq V] {G G' : Finset (V × V)}
    (h : IsSingleEdgeToggle G G') : G ≠ G' := by
  rintro rfl
  rw [isSingleEdgeToggle_iff, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty] at h
  exact zero_ne_one h

/-- Inserting a new directed link `e ∉ G` is a single-edge toggle. -/
theorem isSingleEdgeToggle_insert {V : Type*} [DecidableEq V] {G : Finset (V × V)} {e : V × V}
    (he : e ∉ G) : IsSingleEdgeToggle G (insert e G) := by
  rw [isSingleEdgeToggle_iff]
  have hsd : symmDiff G (insert e G) = {e} := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hxG, hx⟩ | ⟨rfl | hxG, hxG'⟩)
      · exact False.elim (hx (Or.inr hxG))
      · rfl
      · exact False.elim (hxG' hxG)
    · rintro rfl
      exact Or.inr ⟨Or.inl rfl, he⟩
  rw [hsd, Finset.card_singleton]

/-- Erasing an existing directed link `e ∈ G` is a single-edge toggle. -/
theorem isSingleEdgeToggle_erase {V : Type*} [DecidableEq V] {G : Finset (V × V)} {e : V × V}
    (he : e ∈ G) : IsSingleEdgeToggle G (G.erase e) := by
  have h := (isSingleEdgeToggle_insert (Finset.notMem_erase e G)).symm
  rwa [Finset.insert_erase he] at h

/-- Reflexivity of unilateral outgoing link modification. -/
theorem isUnilateralOutgoingMod_refl {V : Type*} (i : V) (G : Finset (V × V)) :
    IsUnilateralOutgoingMod i G G := by
  rw [isUnilateralOutgoingMod_iff]
  exact fun _ _ ↦ Iff.rfl

/-- Symmetry of unilateral outgoing link modification. -/
theorem IsUnilateralOutgoingMod.symm {V : Type*} {i : V} {G G' : Finset (V × V)}
    (h : IsUnilateralOutgoingMod i G G') : IsUnilateralOutgoingMod i G' G := by
  rw [isUnilateralOutgoingMod_iff] at h ⊢
  exact fun e he ↦ (h e he).symm

/-- Transitivity of unilateral outgoing link modification by the same agent `i`. -/
theorem IsUnilateralOutgoingMod.trans {V : Type*} {i : V} {G₁ G₂ G₃ : Finset (V × V)}
    (h₁₂ : IsUnilateralOutgoingMod i G₁ G₂) (h₂₃ : IsUnilateralOutgoingMod i G₂ G₃) :
    IsUnilateralOutgoingMod i G₁ G₃ := by
  rw [isUnilateralOutgoingMod_iff] at h₁₂ h₂₃ ⊢
  exact fun e he ↦ (h₂₃ e he).trans (h₁₂ e he)

/-! ### Section 2.2: Stochastic Pricing of Contracts — Geometric Brownian Motion -/

/-- Geometric Brownian motion guarantees strictly positive supplier spot prices whenever the
initial price `p₀ i` is strictly positive. -/
theorem supplierPrice_pos {V Ω : Type*} {p₀ : V → ℝ} {i : V} (hp₀ : 0 < p₀ i) (μ σ : ℝ)
    (W : V → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < supplierPrice p₀ μ σ W i t ω := by
  rw [supplierPrice_def]
  exact geometricBrownianMotion_pos hp₀ μ σ (W i) t ω

/-- Multiplicative transition of supplier spot price from time `u` to time `t`. -/
theorem supplierPrice_eq_mul {V Ω : Type*} (p₀ : V → ℝ) (μ σ : ℝ) (W : V → ℝ≥0 → Ω → ℝ)
    (i : V) (u t : ℝ≥0) (ω : Ω) :
    supplierPrice p₀ μ σ W i t ω =
      supplierPrice p₀ μ σ W i u ω *
        Real.exp ((μ - σ ^ 2 / 2) * ((t : ℝ) - (u : ℝ)) + σ * (W i t ω - W i u ω)) := by
  rw [supplierPrice_def, supplierPrice_def]
  exact geometricBrownianMotion_eq_mul (p₀ i) μ σ (W i) u t ω

/-- At time `t = 0`, the supplier spot price almost surely equals its initial value `p₀ i`. -/
theorem ae_supplierPrice_zero {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : V → ℝ≥0 → Ω → ℝ} {i : V} (hW : IsPreBrownianReal (W i) P) (p₀ : V → ℝ) (μ σ : ℝ) :
    ∀ᵐ ω ∂P, supplierPrice p₀ μ σ W i 0 ω = p₀ i := by
  simp_rw [supplierPrice_def]
  exact hW.ae_geometricBrownianMotion_zero (p₀ i) μ σ

/-- Under standard Brownian driving noise `W i`, the supplier price `supplierPrice p₀ μ σ W i t`
at time `t` has the log-normal distribution with log-mean `log (p₀ i) + (μ - σ² / 2) t` and
log-variance `σ² t`. -/
theorem hasLaw_supplierPrice {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : V → ℝ≥0 → Ω → ℝ} {p₀ : V → ℝ} {i : V} (hW : IsPreBrownianReal (W i) P)
    (hp₀ : 0 < p₀ i) (μ σ : ℝ) (t : ℝ≥0) :
    HasLaw (supplierPrice p₀ μ σ W i t)
      (logNormalMeasure (Real.log (p₀ i) + (μ - σ ^ 2 / 2) * (t : ℝ))
        (.mk (σ ^ 2) (sq_nonneg σ) * t)) P := by
  have hfun : supplierPrice p₀ μ σ W i t = geometricBrownianMotion (p₀ i) μ σ (W i) t :=
    funext fun ω ↦ supplierPrice_def p₀ μ σ W i t ω
  rw [hfun]
  exact hW.hasLaw_geometricBrownianMotion hp₀ μ σ t

/-- Under standard Brownian driving noise `W i`, the supplier price at time `t` is integrable. -/
theorem integrable_supplierPrice {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : V → ℝ≥0 → Ω → ℝ} {i : V} (hW : IsPreBrownianReal (W i) P) (p₀ : V → ℝ) (μ σ : ℝ)
    (t : ℝ≥0) :
    Integrable (supplierPrice p₀ μ σ W i t) P := by
  have hfun : supplierPrice p₀ μ σ W i t = geometricBrownianMotion (p₀ i) μ σ (W i) t :=
    funext fun ω ↦ supplierPrice_def p₀ μ σ W i t ω
  rw [hfun]
  exact hW.integrable_geometricBrownianMotion (p₀ i) μ σ t

/-- Under standard Brownian driving noise `W i`, the supplier price at time `t` belongs to `L^p(P)`
for every finite exponent `p ≠ ∞`. -/
theorem memLp_supplierPrice {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : V → ℝ≥0 → Ω → ℝ} {i : V} (hW : IsPreBrownianReal (W i) P) (p₀ : V → ℝ) (μ σ : ℝ)
    (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (supplierPrice p₀ μ σ W i t) p P := by
  have hfun : supplierPrice p₀ μ σ W i t = geometricBrownianMotion (p₀ i) μ σ (W i) t :=
    funext fun ω ↦ supplierPrice_def p₀ μ σ W i t ω
  rw [hfun]
  exact hW.memLp_geometricBrownianMotion (p₀ i) μ σ t hp

/-- Expected supplier price under GBM dynamics: `𝔼[p_i(t)] = p_i(0) * exp (μ t)`. -/
theorem integral_supplierPrice {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : V → ℝ≥0 → Ω → ℝ} {i : V} (hW : IsPreBrownianReal (W i) P) (p₀ : V → ℝ) (μ σ : ℝ)
    (t : ℝ≥0) :
    ∫ ω, supplierPrice p₀ μ σ W i t ω ∂P = p₀ i * Real.exp (μ * (t : ℝ)) := by
  simp_rw [supplierPrice_def]
  exact hW.integral_geometricBrownianMotion (p₀ i) μ σ t

/-- Second moment of the supplier price under GBM dynamics:
`𝔼[p_i(t)²] = p_i(0)² * exp ((2 μ + σ²) t)`. -/
theorem integral_sq_supplierPrice {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : V → ℝ≥0 → Ω → ℝ} {i : V} (hW : IsPreBrownianReal (W i) P)
    (p₀ : V → ℝ) (μ σ : ℝ) (t : ℝ≥0) :
    ∫ ω, (supplierPrice p₀ μ σ W i t ω) ^ 2 ∂P =
      (p₀ i) ^ 2 * Real.exp ((2 * μ + σ ^ 2) * (t : ℝ)) := by
  have hpow :
      (fun ω ↦ (supplierPrice p₀ μ σ W i t ω) ^ 2) =
        fun ω ↦ geometricBrownianMotion (p₀ i) μ σ (W i) t ω ^ (2 : ℝ) := by
    ext ω
    rw [supplierPrice_def]
    exact (Real.rpow_two _).symm
  rw [hpow, hW.integral_rpow_geometricBrownianMotion (p₀ i) μ σ 2 t, Real.rpow_two]
  congr 2
  ring

private lemma isItoProcess_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω)
      (fun t ω ↦ c * σ t ω) := by
  have hW := hX.isFilteredPreBrownian
  refine ⟨hW, hX.ae_continuous_W, hX.isStronglyPredictable_X.const_mul c,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
    hX.stronglyPredictable_drift.const_mul c,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ (hi T).const_mul c,
    hX.locallyBrownianIntegrable_diff.const_mul c, ?_⟩
  filter_upwards [hX.eq_indist,
    hW.localItoIntegral_const_mul_indist hX.ae_continuous_W c
      hX.locallyBrownianIntegrable_diff] with ω heq hmul t
  rw [heq t, integral_const_mul, hmul t]
  ring

private lemma isItoProcess_const_drift_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (a : ℝ) :
    IsItoProcess ℱ W P (fun t _ ↦ a * (t : ℝ)) (fun _ _ ↦ a) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have had : StronglyAdapted ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ a * (t : ℝ)) :=
    fun _ ↦ stronglyMeasurable_const
  refine ⟨hW, hc, had.isStronglyPredictable_of_continuous fun _ ↦
      continuous_const.mul continuous_subtype_val,
    .of_forall fun _ ↦ continuous_const.mul continuous_subtype_val,
    stronglyMeasurable_const,
    .of_forall fun _ _ ↦
      integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top),
    (TauCeti.locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
  rw [h0 t]
  simp [smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc]
  ring

/-- **GBM Itô SDE (`\label{eqn_GBM}`, Eq. (1))**: for any continuous strongly predictable filtered
Brownian motion `(ℱ, W i, P)`, the supplier spot price `supplierPrice p₀ μ σ W i` solves the
stochastic differential equation `dp_i(t) = μ p_i(t) dt + σ p_i(t) dW_i(t)` in the canonical
`ProbabilityTheory.IsItoProcess` sense. -/
theorem isItoProcess_supplierPrice {V Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : V → ℝ≥0 → Ω → ℝ} {i : V}
    (hW : IsFilteredPreBrownianReal ℱ (W i) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (hWp : IsStronglyPredictable ℱ (W i)) (p₀ : V → ℝ) (μ σ : ℝ) :
    IsItoProcess ℱ (W i) P (supplierPrice p₀ μ σ W i)
      (fun t ω ↦ μ * supplierPrice p₀ μ σ W i t ω)
      (fun t ω ↦ σ * supplierPrice p₀ μ σ W i t ω) := by
  have h1 := isItoProcess_const_drift_time hW hc (μ - σ ^ 2 / 2)
  have h2 := isItoProcess_const_mul (IsItoProcess.of_brownian hW hc hWp) σ
  let Y : ℝ≥0 → Ω → ℝ :=
    (fun (t : ℝ≥0) (_ : Ω) ↦ (μ - σ ^ 2 / 2) * (t : ℝ)) + fun (t : ℝ≥0) (ω : Ω) ↦ σ * W i t ω
  let dY : ℝ≥0 → Ω → ℝ :=
    (fun (_ : ℝ≥0) (_ : Ω) ↦ μ - σ ^ 2 / 2) +
      fun (t : ℝ≥0) (ω : Ω) ↦ σ * (0 : ℝ≥0 → Ω → ℝ) t ω
  let sY : ℝ≥0 → Ω → ℝ := 0 + fun (t : ℝ≥0) (ω : Ω) ↦ σ * (1 : ℝ≥0 → Ω → ℝ) t ω
  have hY : IsItoProcess ℱ (W i) P Y dY sY := h1.add h2
  let F : ℝ → ℝ := fun x ↦ p₀ i * Real.exp x
  have hF : ContDiff ℝ 2 F := contDiff_const.mul Real.contDiff_exp
  have hdF : deriv F = F := funext fun x ↦ by simp [F]
  have hd2F : deriv (deriv F) = F := by rw [hdF, hdF]
  have hcomp := hY.comp_contDiff hF
  have hproc : (fun t ω ↦ F (Y t ω)) = supplierPrice p₀ μ σ W i := by
    ext t ω
    simp [F, Y, supplierPrice_apply]
  have hdrift : (fun t ω ↦
      deriv F (Y t ω) * dY t ω + (1 / 2) * deriv (deriv F) (Y t ω) * (sY t ω) ^ 2) =
      fun t ω ↦ μ * supplierPrice p₀ μ σ W i t ω := by
    ext t ω
    rw [hd2F, hdF]
    simp [F, Y, dY, sY, supplierPrice_apply]
    ring
  have hdiff : (fun t ω ↦ deriv F (Y t ω) * sY t ω) =
      fun t ω ↦ σ * supplierPrice p₀ μ σ W i t ω := by
    ext t ω
    rw [hdF]
    simp [F, Y, sY, supplierPrice_apply]
    ring
  rwa [hproc, hdrift, hdiff] at hcomp

/-- Canonical Wiener-space realization of the GBM Itô SDE `(eqn_GBM)` for supplier `i` driven by
`gluedWienerProcess` under `stdWienerInfinitePi` and its natural filtration. -/
theorem isItoProcess_supplierPrice_gluedWiener {V : Type*} (p₀ : V → ℝ) (μ σ : ℝ) (i : V) :
    let W : V → ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun _ ↦ gluedWienerProcess
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    IsItoProcess ℱ (W i) stdWienerInfinitePi (supplierPrice p₀ μ σ W i)
      (fun t ω ↦ μ * supplierPrice p₀ μ σ W i t ω)
      (fun t ω ↦ σ * supplierPrice p₀ μ σ W i t ω) := by
  intro W hm ℱ
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW := continuous_gluedWienerProcess
  have hpred : IsStronglyPredictable ℱ gluedWienerProcess :=
    (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous hcW
  exact isItoProcess_supplierPrice hW (.of_forall hcW) hpred p₀ μ σ

/-- Nontrivial probability-space existence witness for `supplierPrice`: on Wiener space, for any
positive initial price `0 < p₀ i`, drift `μ`, and volatility `0 < σ`, there exists a filtered
probability space carrying a driving Brownian motion `W` such that `supplierPrice` solves the GBM
Itô SDE `(eqn_GBM)` with strictly positive paths and exact expectation `p₀ i * exp (μ t)`. -/
theorem exists_isItoProcess_supplierPrice {V : Type*} (p₀ : V → ℝ) (i : V) (hp₀ : 0 < p₀ i)
    (μ σ : ℝ) (_hσ : 0 < σ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : V → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      IsFilteredPreBrownianReal ℱ (W i) P ∧
      IsItoProcess ℱ (W i) P (supplierPrice p₀ μ σ W i)
        (fun t ω ↦ μ * supplierPrice p₀ μ σ W i t ω)
        (fun t ω ↦ σ * supplierPrice p₀ μ σ W i t ω) ∧
      (∀ t ω, 0 < supplierPrice p₀ μ σ W i t ω) ∧
      (∀ t, ∫ ω, supplierPrice p₀ μ σ W i t ω ∂P = p₀ i * Real.exp (μ * (t : ℝ))) := by
  let W : V → ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun _ ↦ gluedWienerProcess
  let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hIto := isItoProcess_supplierPrice_gluedWiener p₀ μ σ i
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ, W,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hIto.isFilteredPreBrownian, hIto, fun t ω ↦ supplierPrice_pos hp₀ μ σ W t ω,
    fun t ↦ integral_supplierPrice isPreBrownianReal_gluedWienerProcess p₀ μ σ t⟩

/-! ### Section 2.3: Contract Structure, Distributor's Profit, and Customer's Utility -/

/-- Under strictly positive initial supplier price `0 < p₀ i`, the unit price of the short-term
GBM contract `supplierContractAt p₀ μ σ W q_max φ β i t ω` is strictly positive. -/
theorem supplierContractAt_unitPrice_pos {V Ω : Type*} {p₀ : V → ℝ} {i : V} (hp₀ : 0 < p₀ i)
    (μ σ : ℝ) (W : V → ℝ≥0 → Ω → ℝ) (q_max : V → ℝ) (φ : V → ℝ≥0 → ℝ) (β : V → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    0 < (supplierContractAt p₀ μ σ W q_max φ β i t ω).unitPrice := by
  rw [supplierContractAt_unitPrice]
  exact supplierPrice_pos hp₀ μ σ W t ω

/-- Total procurement cost at order quantity zero vanishes. -/
theorem totalProcurementCost_zero (p : ℝ) (β : ℝ → ℝ) :
    totalProcurementCost p β 0 = 0 := by
  simp [totalProcurementCost_apply]

/-- Linearity of expectation for the distributor's profit: when beliefs `B k` and decision-time
contract terms `(p_i, β_i, q_up)` are deterministic at decision time `t`, the expectation of
`realizedDistributorProfit` under a probability measure `P` equals `expectedDistributorProfit` with
`E_rev k q = ∫ ω, P_resale k q ω * q ∂P`. -/
theorem integral_realizedDistributorProfit_eq {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K_j : Finset V) (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ)
    (q_down : V → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ) (q_up : ℝ)
    (hInt : ∀ k ∈ K_j, Integrable (fun ω ↦ P_resale k (q_down k) ω * q_down k) P) :
    ∫ ω, realizedDistributorProfit K_j B P_resale q_down p_i β_i q_up ω ∂P =
      expectedDistributorProfit K_j B (fun k q ↦ ∫ ω, P_resale k q ω * q ∂P)
        q_down p_i β_i q_up := by
  have hTermInt : ∀ k ∈ K_j, Integrable (fun ω ↦ B k * P_resale k (q_down k) ω * q_down k) P := by
    intro k hk
    have hmul :
        (fun ω ↦ B k * P_resale k (q_down k) ω * q_down k) =
          fun ω ↦ B k * (P_resale k (q_down k) ω * q_down k) := by
      ext ω; ring
    rw [hmul]
    exact (hInt k hk).const_mul (B k)
  have hSumInt :
      Integrable (fun ω ↦ ∑ k ∈ K_j, B k * P_resale k (q_down k) ω * q_down k) P :=
    integrable_finsetSum K_j hTermInt
  simp only [realizedDistributorProfit_def, expectedDistributorProfit_def]
  rw [integral_sub hSumInt (integrable_const _), integral_finsetSum K_j (fun k hk ↦ hTermInt k hk)]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  congr 1
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have hmul :
      (fun ω ↦ B k * P_resale k (q_down k) ω * q_down k) =
        fun ω ↦ B k * (P_resale k (q_down k) ω * q_down k) := by
    ext ω; ring
  rw [hmul, integral_const_mul]

/-- Linearity of expectation for distributor profit under a short-term supplier contract `C`:
the expectation of `C.realizedProfit` equals `C.expectedProfit` evaluated on expected downstream
resale revenues. -/
theorem integral_supplierContract_realizedProfit_eq {V Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (C : SupplierContract) (K_j : Finset V)
    (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ) (q_up : ℝ)
    (hInt : ∀ k ∈ K_j, Integrable (fun ω ↦ P_resale k (q_down k) ω * q_down k) P) :
    ∫ ω, C.realizedProfit K_j B P_resale q_down q_up ω ∂P =
      C.expectedProfit K_j B (fun k q ↦ ∫ ω, P_resale k q ω * q ∂P) q_down q_up := by
  simp only [SupplierContract.realizedProfit_def, SupplierContract.expectedProfit_def]
  exact integral_realizedDistributorProfit_eq K_j B P_resale q_down C.unitPrice C.rebate q_up hInt

/-- Conditional expectation of distributor profit given a sub-σ-algebra `m ≤ mΩ` with respect to
which downstream beliefs `B k` are `m`-strongly measurable (Section 2.3, Eq. (3)):
`P[π_j^t(i) | m] =ᵐ[P] ∑ k ∈ K_j, B k * P[P_resale k (q_down k) * q_down k | m] - cost`. -/
theorem condExp_realizedDistributorProfit_eq {V Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (K_j : Finset V) (B : V → Ω → ℝ) (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ)
    (p_i : ℝ) (β_i : ℝ → ℝ) (q_up : ℝ)
    (hB_meas : ∀ k ∈ K_j, StronglyMeasurable[m] (B k))
    (hInt_rev : ∀ k ∈ K_j, Integrable (fun ω ↦ P_resale k (q_down k) ω * q_down k) P)
    (hInt_prod : ∀ k ∈ K_j,
      Integrable (fun ω ↦ B k ω * (P_resale k (q_down k) ω * q_down k)) P) :
    P[fun ω ↦ realizedDistributorProfit K_j (fun k ↦ B k ω) P_resale q_down p_i β_i q_up ω |
        m] =ᵐ[P]
      fun ω ↦ (∑ k ∈ K_j, B k ω * P[fun ω' ↦ P_resale k (q_down k) ω' * q_down k | m] ω) -
        totalProcurementCost p_i β_i q_up := by
  have hTermInt :
      ∀ k ∈ K_j, Integrable (fun ω ↦ B k ω * P_resale k (q_down k) ω * q_down k) P := by
    intro k hk
    simpa only [mul_assoc] using hInt_prod k hk
  have hSumInt :
      Integrable (fun ω ↦ ∑ k ∈ K_j, B k ω * P_resale k (q_down k) ω * q_down k) P :=
    integrable_finsetSum K_j hTermInt
  have hsum_fn :
      (fun ω ↦ ∑ k ∈ K_j, B k ω * P_resale k (q_down k) ω * q_down k) =
        ∑ k ∈ K_j, fun ω ↦ B k ω * P_resale k (q_down k) ω * q_down k := by
    ext ω
    simp
  have heq :
      (fun ω ↦ realizedDistributorProfit K_j (fun k ↦ B k ω) P_resale q_down p_i β_i q_up ω) =
        (∑ k ∈ K_j, fun ω ↦ B k ω * P_resale k (q_down k) ω * q_down k) -
          fun _ ↦ totalProcurementCost p_i β_i q_up := by
    ext ω
    rw [realizedDistributorProfit_def]
    simp
  rw [heq]
  have hsub := condExp_sub (hsum_fn ▸ hSumInt)
    (integrable_const (totalProcurementCost p_i β_i q_up)) m
  have hconst := condExp_const (E := ℝ) hm (totalProcurementCost p_i β_i q_up) (μ := P)
  have hsum := condExp_finsetSum (s := K_j)
    (f := fun k ω ↦ B k ω * P_resale k (q_down k) ω * q_down k) hTermInt m
  have hpull : ∀ k ∈ K_j,
      P[fun ω ↦ B k ω * P_resale k (q_down k) ω * q_down k | m] =ᵐ[P]
        fun ω ↦ B k ω * P[fun ω' ↦ P_resale k (q_down k) ω' * q_down k | m] ω := by
    intro k hk
    have hmul : (fun ω ↦ B k ω * P_resale k (q_down k) ω * q_down k) =
        B k * fun ω ↦ P_resale k (q_down k) ω * q_down k := by
      ext ω; simp [mul_assoc]
    rw [hmul]
    exact condExp_mul_of_stronglyMeasurable_left (hB_meas k hk)
      (by simpa [Pi.mul_def] using hInt_prod k hk) (hInt_rev k hk)
  filter_upwards [hsub, hsum, (Filter.eventually_all_finset K_j).mpr hpull] with ω h1 h2 h3
  dsimp only [Pi.sub_apply] at h1 h2 ⊢
  rw [h1, hconst, h2]
  congr 1
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k hk ↦ h3 k hk

/-- At `q_{jk}^* = (α - p_j^t) / β` with `β ≠ 0`, the linear inverse demand price equals `p_j^t`. -/
theorem linearDemandPrice_optimalCustomerQuantity {α β p_j : ℝ} (hβ : β ≠ 0) :
    linearDemandPrice α β (optimalCustomerQuantity α β p_j) = p_j := by
  simp only [linearDemandPrice_apply, optimalCustomerQuantity_apply]
  field_simp
  ring

/-- The optimal customer demand quantity `q_{jk}^*` is strictly positive whenever `p_j < α` and
`0 < β`. -/
theorem optimalCustomerQuantity_pos {α β p_j : ℝ} (hp : p_j < α) (hβ : 0 < β) :
    0 < optimalCustomerQuantity α β p_j := by
  rw [optimalCustomerQuantity_apply]
  exact div_pos (sub_pos.mpr hp) hβ

/-- Closed-form evaluation of the willingness-to-pay interval integral:
`WTP_{jk}^t = ∫_0^{q_{jk}^*} (α - β q) dq = α q_{jk}^* - (β / 2) (q_{jk}^*)²`. -/
theorem customerWTP_eq (α β q_star : ℝ) :
    customerWTP α β q_star = α * q_star - (β / 2) * q_star ^ 2 := by
  rw [customerWTP_def]
  have hfun : linearDemandPrice α β = fun q ↦ α - β * q :=
    funext (linearDemandPrice_apply α β)
  let F : ℝ → ℝ := fun q ↦ α * q - (β / 2) * q ^ 2
  have hderiv : ∀ q ∈ Set.uIcc (0 : ℝ) q_star, HasDerivAt F (linearDemandPrice α β q) q := by
    intro q _
    rw [linearDemandPrice_apply]
    have h₁ : HasDerivAt (fun x : ℝ ↦ α * x) α q := by
      simpa using (hasDerivAt_id q).const_mul α
    have h₂ : HasDerivAt (fun x : ℝ ↦ (β / 2) * x ^ 2) (β * q) q := by
      convert (hasDerivAt_pow 2 q).const_mul (β / 2) using 1
      ring
    exact h₁.sub h₂
  have hint : IntervalIntegrable (linearDemandPrice α β) volume 0 q_star := by
    rw [hfun]
    exact (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 q_star
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- Explicit consumer utility formula before rearrangement:
`π_k^t(j) = α q_{jk}^* - (β / 2) (q_{jk}^*)² - (p_j^t - β_j(q_{jk}^*)) q_{jk}^*`. -/
theorem customerUtility_eq (α β p_j : ℝ) (β_j : ℝ → ℝ) (q_star : ℝ) :
    customerUtility α β p_j β_j q_star =
      α * q_star - (β / 2) * q_star ^ 2 - (p_j - β_j q_star) * q_star := by
  rw [customerUtility_def, customerWTP_eq, customerExpenditure_apply]

/-- Simplified consumer utility expression under linear inverse demand:
`π_k^t(j) = (α - p_j^t) q_{jk}^* - (β / 2) (q_{jk}^*)² + β_j(q_{jk}^*) q_{jk}^*`. -/
theorem customerUtility_simplified (α β p_j : ℝ) (β_j : ℝ → ℝ) (q_star : ℝ) :
    customerUtility α β p_j β_j q_star =
      (α - p_j) * q_star - (β / 2) * q_star ^ 2 + β_j q_star * q_star := by
  rw [customerUtility_eq]
  ring

/-- Evaluating customer utility at the optimal demand quantity `q_{jk}^* = (α - p_j^t) / β`
yields `(α - p_j^t)² / (2 β) + β_j(q_{jk}^*) q_{jk}^*`. -/
theorem customerUtility_at_optimalCustomerQuantity {α β p_j : ℝ} (β_j : ℝ → ℝ) (hβ : β ≠ 0) :
    customerUtility α β p_j β_j (optimalCustomerQuantity α β p_j) =
      (α - p_j) ^ 2 / (2 * β) +
        β_j (optimalCustomerQuantity α β p_j) * optimalCustomerQuantity α β p_j := by
  rw [customerUtility_simplified]
  simp only [optimalCustomerQuantity_apply]
  field_simp
  ring

/-- Under linear inverse demand with slope `0 < β` and zero distributor rebate,
`optimalCustomerQuantity α β p_j` is the unique global maximizer of `customerUtility`. -/
theorem existsUnique_max_customerUtility_optimalCustomerQuantity {α β p_j : ℝ} (hβ : 0 < β) :
    IsMaxOn (customerUtility α β p_j (fun _ ↦ 0)) Set.univ (optimalCustomerQuantity α β p_j) ∧
      ∀ q : ℝ, customerUtility α β p_j (fun _ ↦ 0) (optimalCustomerQuantity α β p_j) ≤
        customerUtility α β p_j (fun _ ↦ 0) q → q = optimalCustomerQuantity α β p_j := by
  have hdiff : ∀ q : ℝ,
      customerUtility α β p_j (fun _ ↦ 0) (optimalCustomerQuantity α β p_j) -
        customerUtility α β p_j (fun _ ↦ 0) q =
      (β / 2) * (q - optimalCustomerQuantity α β p_j) ^ 2 := fun q ↦ by
    rw [customerUtility_simplified, customerUtility_simplified]
    simp only [optimalCustomerQuantity_apply]
    have hβ0 : β ≠ 0 := hβ.ne'
    field_simp
    ring
  refine ⟨isMaxOn_iff.mpr fun q _ ↦ ?_, fun q hle ↦ ?_⟩
  · have hnn : 0 ≤ (β / 2) * (q - optimalCustomerQuantity α β p_j) ^ 2 := by positivity
    linarith [hdiff q]
  · have hle0 : (β / 2) * (q - optimalCustomerQuantity α β p_j) ^ 2 ≤ 0 := by
      linarith [hdiff q]
    have hsq0 : (q - optimalCustomerQuantity α β p_j) ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Exact derivative of customer utility `customerUtility α β p_j β_j` whenever the distributor
rebate `β_j` has derivative `b'` at `q`. -/
theorem hasDerivAt_customerUtility (α β p_j : ℝ) {β_j : ℝ → ℝ} {q b' : ℝ}
    (hβj : HasDerivAt β_j b' q) :
    HasDerivAt (customerUtility α β p_j β_j)
      ((α - p_j) - β * q + (b' * q + β_j q)) q := by
  have hfun : customerUtility α β p_j β_j =
      fun x ↦ (α - p_j) * x - (β / 2) * x ^ 2 + β_j x * x :=
    funext (customerUtility_simplified α β p_j β_j)
  rw [hfun]
  have h₁ : HasDerivAt (fun x : ℝ ↦ (α - p_j) * x) (α - p_j) q := by
    simpa using (hasDerivAt_id q).const_mul (α - p_j)
  have h₂ : HasDerivAt (fun x : ℝ ↦ (β / 2) * x ^ 2) (β * q) q := by
    convert (hasDerivAt_pow 2 q).const_mul (β / 2) using 1
    ring
  have h₃ : HasDerivAt (fun x : ℝ ↦ β_j x * x) (b' * q + β_j q) q := by
    simpa only [mul_one] using hβj.fun_mul (hasDerivAt_id' q)
  exact (h₁.sub h₂).add h₃

/-- Derivative of zero-rebate customer utility equals `(α - p_j) - β * q`. -/
theorem hasDerivAt_customerUtility_zero_rebate (α β p_j q : ℝ) :
    HasDerivAt (customerUtility α β p_j (fun _ ↦ 0)) ((α - p_j) - β * q) q := by
  simpa using hasDerivAt_customerUtility α β p_j (hasDerivAt_const q 0)

/-- First-order condition for customer demand under linear inverse demand (`β ≠ 0`) and zero
distributor rebate (Eq. (4)): `deriv (customerUtility α β p_j (fun _ ↦ 0)) q = 0 ↔
q = optimalCustomerQuantity α β p_j`. -/
theorem deriv_customerUtility_zero_rebate_eq_zero_iff {α β p_j : ℝ} (hβ : β ≠ 0) (q : ℝ) :
    deriv (customerUtility α β p_j (fun _ ↦ 0)) q = 0 ↔
      q = optimalCustomerQuantity α β p_j := by
  rw [(hasDerivAt_customerUtility_zero_rebate α β p_j q).deriv, optimalCustomerQuantity_apply,
    sub_eq_zero, eq_div_iff hβ]
  constructor <;> intro h <;> linarith

/-! ### Section 2.4 & Appendix A: Bayesian and Smoothed Belief Updating -/

/-- If `λ ∈ [0, 1]`, `B ∈ [0, 1]`, and `s ∈ [0, 1]`, then the smoothed belief update
`smoothedBeliefUpdate λ B s` lies in `[0, 1]`. -/
theorem smoothedBeliefUpdate_mem_Icc {lam B s : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hB : B ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    smoothedBeliefUpdate lam B s ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hlam with ⟨hlam₀, hlam₁⟩
  rcases hB with ⟨hB₀, hB₁⟩
  rcases hs with ⟨hs₀, hs₁⟩
  rw [smoothedBeliefUpdate_apply]
  constructor <;> nlinarith

/-- If `λ ∈ (0, 1)`, `B ∈ (0, 1)`, and `s ∈ [0, 1]`, then the smoothed belief update
`smoothedBeliefUpdate λ B s` remains strictly inside `(0, 1)`. -/
theorem smoothedBeliefUpdate_mem_Ioo {lam B s : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hB : B ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    smoothedBeliefUpdate lam B s ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases hlam with ⟨hlam₀, hlam₁⟩
  rcases hB with ⟨hB₀, hB₁⟩
  rcases hs with ⟨hs₀, hs₁⟩
  rw [smoothedBeliefUpdate_apply]
  constructor <;> nlinarith

/-- Monotonicity of `smoothedBeliefUpdate` in the prior belief `B` when `λ ≤ 1`. -/
theorem smoothedBeliefUpdate_mono_belief {lam B₁ B₂ : ℝ} (s : ℝ) (hlam : lam ≤ 1)
    (hB : B₁ ≤ B₂) :
    smoothedBeliefUpdate lam B₁ s ≤ smoothedBeliefUpdate lam B₂ s := by
  rw [smoothedBeliefUpdate_apply, smoothedBeliefUpdate_apply]
  nlinarith

/-- Monotonicity of `smoothedBeliefUpdate` in the observed fulfillment outcome `s` when `0 ≤ λ`. -/
theorem smoothedBeliefUpdate_mono_outcome {lam s₁ s₂ : ℝ} (B : ℝ) (hlam : 0 ≤ lam)
    (hs : s₁ ≤ s₂) :
    smoothedBeliefUpdate lam B s₁ ≤ smoothedBeliefUpdate lam B s₂ := by
  rw [smoothedBeliefUpdate_apply, smoothedBeliefUpdate_apply]
  nlinarith

/-- A smoothed belief update coincides with the prior when the observed outcome matches `B`. -/
theorem smoothedBeliefUpdate_self (lam B : ℝ) :
    smoothedBeliefUpdate lam B B = B := by
  rw [smoothedBeliefUpdate_apply]
  ring

/-- The normalizing denominator `p₁ B + p₀ (1 - B)` of `bayesBeliefUpdate` is strictly positive
whenever `B ∈ (0, 1)` and `p₁, p₀ > 0`. -/
theorem bayesBeliefUpdate_denom_pos {p₁ p₀ B : ℝ} (hB : B ∈ Set.Ioo (0 : ℝ) 1)
    (hp₁ : 0 < p₁) (hp₀ : 0 < p₀) :
    0 < p₁ * B + p₀ * (1 - B) := by
  rcases hB with ⟨hB₀, hB₁⟩
  have h1B : 0 < 1 - B := sub_pos.mpr hB₁
  positivity

/-- Exact Bayesian updating preserves the open unit interval `(0, 1)` whenever `p₁, p₀ > 0`. -/
theorem bayesBeliefUpdate_mem_Ioo {p₁ p₀ B : ℝ} (hB : B ∈ Set.Ioo (0 : ℝ) 1)
    (hp₁ : 0 < p₁) (hp₀ : 0 < p₀) :
    bayesBeliefUpdate p₁ p₀ B ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < p₁ * B + p₀ * (1 - B) := bayesBeliefUpdate_denom_pos hB hp₁ hp₀
  rcases hB with ⟨hB₀, hB₁⟩
  have h1B : 0 < 1 - B := sub_pos.mpr hB₁
  rw [bayesBeliefUpdate_apply]
  constructor
  · exact div_pos (mul_pos hp₁ hB₀) hden
  · rw [div_lt_one hden]
    linarith [mul_pos hp₀ h1B]

/-- Nonnegativity of the recursive multi-type Bayesian posterior when likelihoods and prior
beliefs are nonnegative and the marginal likelihood `∑ h', L h' * B h'` is strictly positive. -/
theorem recursiveTypeBeliefUpdate_nonneg {H : Type*} [Fintype H] {L B : H → ℝ}
    (hL : ∀ h', 0 ≤ L h') (hB : ∀ h', 0 ≤ B h') (hPos : 0 < ∑ h' : H, L h' * B h') (h : H) :
    0 ≤ recursiveTypeBeliefUpdate L B h := by
  rw [recursiveTypeBeliefUpdate_apply]
  exact div_nonneg (mul_nonneg (hL h) (hB h)) hPos.le

/-- The recursive multi-type Bayesian posterior normalizes to `1` across `h : H` whenever the
marginal likelihood `∑ h', L h' * B h'` is nonzero. -/
theorem sum_recursiveTypeBeliefUpdate_eq_one {H : Type*} [Fintype H] {L B : H → ℝ}
    (hPos : ∑ h' : H, L h' * B h' ≠ 0) :
    ∑ h : H, recursiveTypeBeliefUpdate L B h = 1 := by
  simp only [recursiveTypeBeliefUpdate_apply, ← Finset.sum_div]
  exact div_self hPos

/-- Probability-space Bayes' theorem (Appendix A, Eq. (13)): on any probability space `(Ω, P)`,
the posterior probability `(P[|E]).real A` given measurable evidence `E` with `P E ≠ 0` equals
`bayesBeliefUpdate ((P[|A]).real E) ((P[|Aᶜ]).real E) (P.real A)`. -/
theorem cond_eq_bayesBeliefUpdate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hPE : P E ≠ 0) :
    (P[|E]).real A =
      bayesBeliefUpdate ((P[|A]).real E) ((P[|Aᶜ]).real E) (P.real A) := by
  have hPE_real : P.real E ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top P E)).mpr hPE
  have hP_A_ne_top : P A ≠ ∞ := measure_ne_top P A
  have hP_Ac_ne_top : P Aᶜ ≠ ∞ := measure_ne_top P Aᶜ
  have hL : (P[|E]).real A = P.real (E ∩ A) / P.real E := by
    simp only [Measure.real_def, cond_apply hE P A, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul]
  have hmulA : P.real (A ∩ E) = (P[|A]).real E * P.real A := by
    have h := congrArg ENNReal.toReal (cond_mul_eq_inter hA E P)
    rw [ENNReal.toReal_mul] at h
    exact h.symm
  have htot : (P[|A]).real E * P.real A + (P[|Aᶜ]).real E * P.real Aᶜ = P.real E := by
    have h := congrArg ENNReal.toReal (cond_add_cond_compl_eq hA (t := E) P)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) hP_A_ne_top)
      (ENNReal.mul_ne_top (measure_ne_top _ _) hP_Ac_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at h
    exact h
  have hAc : P.real Aᶜ = 1 - P.real A := probReal_compl_eq_one_sub hA
  have hden : (P[|A]).real E * P.real A + (P[|Aᶜ]).real E * (1 - P.real A) ≠ 0 := by
    rwa [← hAc, htot]
  rw [bayesBeliefUpdate_apply]
  exact (eq_div_iff hden).mpr (by
    rw [← hAc, htot, hL, div_mul_cancel₀ _ hPE_real, Set.inter_comm E A, hmulA])

/-- Probability-space recursive multi-type Bayes' theorem (Appendix A, Eq. (14)): for any finite
partition `{A h}_{h : H}` of `Ω` into measurable type events and any measurable evidence `E` with
`P E ≠ 0`, the posterior type probability `(P[|E]).real (A h)` equals
`recursiveTypeBeliefUpdate (fun h' ↦ (P[|A h']).real E) (fun h' ↦ P.real (A h')) h`. -/
theorem cond_eq_recursiveTypeBeliefUpdate {Ω H : Type*} [Fintype H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : H → Set Ω)
    (hA_meas : ∀ h, MeasurableSet (A h)) (hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hA_univ : (⋃ h, A h) = Set.univ) {E : Set Ω} (hE : MeasurableSet E)
    (hPE : P E ≠ 0) (h : H) :
    (P[|E]).real (A h) =
      recursiveTypeBeliefUpdate (fun h' ↦ (P[|A h']).real E) (fun h' ↦ P.real (A h')) h := by
  have hPE_real : P.real E ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top P E)).mpr hPE
  have hL : (P[|E]).real (A h) = P.real (E ∩ A h) / P.real E := by
    simp only [Measure.real_def, cond_apply hE P (A h), ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul]
  have hmul : ∀ h' : H, (P[|A h']).real E * P.real (A h') = P.real (A h' ∩ E) := by
    intro h'
    have hh := congrArg ENNReal.toReal (cond_mul_eq_inter (hA_meas h') E P)
    rwa [ENNReal.toReal_mul] at hh
  have hE_union : E = ⋃ h' : H, (A h' ∩ E) := by
    rw [← Set.iUnion_inter, hA_univ, Set.univ_inter]
  have hE_disj : Pairwise (Function.onFun Disjoint fun h' ↦ A h' ∩ E) :=
    fun i j hij ↦ (hA_disj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hE_sum : P.real E = ∑ h' : H, (P[|A h']).real E * P.real (A h') := by
    conv_lhs => rw [hE_union]
    rw [measureReal_iUnion_fintype hE_disj (fun h' ↦ (hA_meas h').inter hE)]
    exact Finset.sum_congr rfl fun h' _ ↦ (hmul h').symm
  have hden : ∑ h' : H, (P[|A h']).real E * P.real (A h') ≠ 0 := hE_sum ▸ hPE_real
  rw [recursiveTypeBeliefUpdate_apply]
  exact (eq_div_iff hden).mpr (by
    rw [← hE_sum, hL, div_mul_cancel₀ _ hPE_real, Set.inter_comm E (A h), hmul h])

/-- For `B ∈ (0, 1)`, the belief odds `τ = B / (1 - B)` is strictly positive. -/
theorem beliefOdds_pos {B : ℝ} (hB : B ∈ Set.Ioo (0 : ℝ) 1) :
    0 < beliefOdds B := by
  rw [beliefOdds_apply]
  exact div_pos hB.1 (sub_pos.mpr hB.2)

/-- Multiplicative Bayesian odds update:
`τ_{ij}(t + 1) = τ_{ij}(t) * (p₁ / p₀)`, where `p₁ / p₀` is the likelihood ratio of the observed
interaction outcome. -/
theorem beliefOdds_bayesBeliefUpdate {B p₁ p₀ : ℝ} (hB : B ∈ Set.Ioo (0 : ℝ) 1)
    (hp₁ : 0 < p₁) (hp₀ : 0 < p₀) :
    beliefOdds (bayesBeliefUpdate p₁ p₀ B) = beliefOdds B * (p₁ / p₀) := by
  have hden : 0 < p₁ * B + p₀ * (1 - B) := bayesBeliefUpdate_denom_pos hB hp₁ hp₀
  rcases hB with ⟨hB₀, hB₁⟩
  have h1B : 1 - B ≠ 0 := ne_of_gt (sub_pos.mpr hB₁)
  have hp₀' : p₀ ≠ 0 := ne_of_gt hp₀
  have hden' : p₁ * B + p₀ * (1 - B) ≠ 0 := ne_of_gt hden
  rw [beliefOdds_apply, bayesBeliefUpdate_apply, beliefOdds_apply]
  field_simp
  ring

/-- Additive log-odds Bayesian belief update:
`log τ_{ij}(t + 1) = log τ_{ij}(t) + log (p₁ / p₀)` with likelihood ratio `p₁ / p₀`. -/
theorem log_beliefOdds_bayesBeliefUpdate {B p₁ p₀ : ℝ} (hB : B ∈ Set.Ioo (0 : ℝ) 1)
    (hp₁ : 0 < p₁) (hp₀ : 0 < p₀) :
    Real.log (beliefOdds (bayesBeliefUpdate p₁ p₀ B)) =
      Real.log (beliefOdds B) + Real.log (p₁ / p₀) := by
  rw [beliefOdds_bayesBeliefUpdate hB hp₁ hp₀,
    Real.log_mul (ne_of_gt (beliefOdds_pos hB)) (ne_of_gt (div_pos hp₁ hp₀))]

/-! ### Section 2.5: Network Evolution via Latent-Order-Logistic (LOLOG) Model -/

/-- The LOLOG partition function over any nonempty finite set of configurations `𝒢` is strictly
positive. -/
theorem lologPartitionFun_pos {V : Type*} {d : ℕ} {𝒢 : Finset (Finset (V × V))}
    (h𝒢 : 𝒢.Nonempty) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    0 < lologPartitionFun 𝒢 θ s := by
  rw [lologPartitionFun_apply]
  exact Finset.sum_pos (fun G' _ ↦ Real.exp_pos _) h𝒢

/-- Every LOLOG configuration probability is strictly positive when `𝒢` is nonempty. -/
theorem lologConfigProb_pos {V : Type*} {d : ℕ} {𝒢 : Finset (Finset (V × V))}
    (h𝒢 : 𝒢.Nonempty) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ)
    (G : Finset (V × V)) :
    0 < lologConfigProb 𝒢 θ s G := by
  rw [lologConfigProb_apply]
  exact div_pos (Real.exp_pos _) (lologPartitionFun_pos h𝒢 θ s)

/-- The LOLOG configuration probabilities sum to `1` over any nonempty finite configuration set
`𝒢`. -/
theorem sum_lologConfigProb_eq_one {V : Type*} {d : ℕ} {𝒢 : Finset (Finset (V × V))}
    (h𝒢 : 𝒢.Nonempty) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    ∑ G ∈ 𝒢, lologConfigProb 𝒢 θ s G = 1 := by
  simp only [lologConfigProb_apply, ← Finset.sum_div, ← lologPartitionFun_apply]
  exact div_self (ne_of_gt (lologPartitionFun_pos h𝒢 θ s))

/-- For any configuration `G ∈ 𝒢`, the LOLOG probability `lologConfigProb 𝒢 θ s G` is at most
`1`. -/
theorem lologConfigProb_le_one {V : Type*} {d : ℕ}
    {𝒢 : Finset (Finset (V × V))} {G : Finset (V × V)} (hG : G ∈ 𝒢) (θ : Fin d → ℝ)
    (s : Finset (V × V) → Fin d → ℝ) :
    lologConfigProb 𝒢 θ s G ≤ 1 := by
  rw [lologConfigProb_apply, div_le_one (lologPartitionFun_pos ⟨G, hG⟩ θ s),
    lologPartitionFun_apply]
  exact Finset.single_le_sum (f := fun G' ↦ Real.exp (lologLinearScore θ (s G')))
    (fun G' _ ↦ (Real.exp_pos _).le) hG

/-- When the candidate configuration set consists of two distinct configurations `{G, G'}` (such
as keeping vs. toggling a single link `(i, j)`), the LOLOG probability of choosing `G'` equals
`Real.sigmoid` applied to the linear score difference `θᵀ s(G') - θᵀ s(G)`. -/
theorem lologConfigProb_pair_eq_sigmoid {V : Type*} [DecidableEq V] {d : ℕ}
    {G G' : Finset (V × V)} (hne : G ≠ G') (θ : Fin d → ℝ)
    (s : Finset (V × V) → Fin d → ℝ) :
    lologConfigProb ({G, G'} : Finset (Finset (V × V))) θ s G' =
      Real.sigmoid (lologLinearScore θ (s G') - lologLinearScore θ (s G)) := by
  rw [lologConfigProb_apply, lologPartitionFun_apply, Finset.sum_pair hne, Real.sigmoid_def]
  have hsub :
      -(lologLinearScore θ (s G') - lologLinearScore θ (s G)) =
        lologLinearScore θ (s G) - lologLinearScore θ (s G') := by
    ring
  rw [hsub, Real.exp_sub]
  have hexp : Real.exp (lologLinearScore θ (s G')) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hden1 : Real.exp (lologLinearScore θ (s G)) + Real.exp (lologLinearScore θ (s G')) ≠ 0 :=
    ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
  field_simp
  ring

/-- The LOLOG link-activation probability `lologToggleProb 𝒢 θ s G_t e` is strictly positive
whenever `𝒢` is nonempty. -/
theorem lologToggleProb_pos {V : Type*} [DecidableEq V] {d : ℕ}
    {𝒢 : Finset (Finset (V × V))} (h𝒢 : 𝒢.Nonempty) (θ : Fin d → ℝ)
    (s : Finset (V × V) → Fin d → ℝ) (G_t : Finset (V × V)) (e : V × V) :
    0 < lologToggleProb 𝒢 θ s G_t e := by
  rw [lologToggleProb_def]
  exact lologConfigProb_pos h𝒢 θ s (insert e G_t)

/-- When `insert e G_t ∈ 𝒢`, the LOLOG link-activation probability `lologToggleProb 𝒢 θ s G_t e`
is at most `1`. -/
theorem lologToggleProb_le_one {V : Type*} [DecidableEq V] {d : ℕ}
    {𝒢 : Finset (Finset (V × V))} {G_t : Finset (V × V)} {e : V × V}
    (hmem : insert e G_t ∈ 𝒢) (θ : Fin d → ℝ) (s : Finset (V × V) → Fin d → ℝ) :
    lologToggleProb 𝒢 θ s G_t e ≤ 1 := by
  rw [lologToggleProb_def]
  exact lologConfigProb_le_one hmem θ s

/-- For an inactive candidate link `e ∉ G_t`, the binary LOLOG link-activation probability over
`{G_t, insert e G_t}` equals `Real.sigmoid` of the linear score difference
`θᵀ s(G_t + e) - θᵀ s(G_t)`. -/
theorem lologToggleProb_pair_eq_sigmoid {V : Type*} [DecidableEq V] {d : ℕ}
    {G_t : Finset (V × V)} {e : V × V} (he : e ∉ G_t) (θ : Fin d → ℝ)
    (s : Finset (V × V) → Fin d → ℝ) :
    lologToggleProb ({G_t, insert e G_t} : Finset (Finset (V × V))) θ s G_t e =
      Real.sigmoid (lologLinearScore θ (s (insert e G_t)) - lologLinearScore θ (s G_t)) := by
  have hne : G_t ≠ insert e G_t := fun h ↦ he (h.symm ▸ Finset.mem_insert_self e G_t)
  rw [lologToggleProb_def, lologConfigProb_pair_eq_sigmoid hne]

/-! ### Section 4.1: Resilience Metrics -/

/-- `meanLinkSurvivalProb E_prev E_curr` always lies in `[0, 1]`. -/
theorem meanLinkSurvivalProb_mem_Icc {V : Type*} [DecidableEq V] (E_prev E_curr : Finset (V × V)) :
    meanLinkSurvivalProb E_prev E_curr ∈ Set.Icc (0 : ℝ) 1 := by
  rw [meanLinkSurvivalProb_apply]
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : (0 : ℝ) < (E_prev.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left

/-- When `V_prev` is nonempty, `nodeChurnRate V_prev V_curr` is nonnegative. -/
theorem nodeChurnRate_nonneg {V : Type*} [DecidableEq V] {V_prev : Finset V}
    (hV : V_prev.Nonempty) (V_curr : Finset V) :
    0 ≤ nodeChurnRate V_prev V_curr := by
  have hpos : (0 : ℝ) < (V_prev.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  rw [nodeChurnRate_apply]
  exact div_nonneg (Nat.cast_nonneg _) hpos.le

/-- When `V_prev` is nonempty, `nodeChurnRate V_prev V_curr` vanishes if and only if
`V_prev = V_curr`. -/
theorem nodeChurnRate_eq_zero_iff {V : Type*} [DecidableEq V] {V_prev V_curr : Finset V}
    (hV : V_prev.Nonempty) :
    nodeChurnRate V_prev V_curr = 0 ↔ V_prev = V_curr := by
  have hpos : (V_prev.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.card_ne_zero
  rw [nodeChurnRate_apply, div_eq_zero_iff, or_iff_left hpos, Nat.cast_eq_zero,
    Finset.card_eq_zero, ← Finset.bot_eq_empty, symmDiff_eq_bot]

/-- Over a positive horizon `0 < T`, the temporal average `avgMeanLinkSurvivalProb E T` lies in
`[0, 1]`. -/
theorem avgMeanLinkSurvivalProb_mem_Icc {V : Type*} [DecidableEq V] (E : ℕ → Finset (V × V))
    {T : ℕ} (hT : 0 < T) : avgMeanLinkSurvivalProb E T ∈ Set.Icc (0 : ℝ) 1 := by
  rw [avgMeanLinkSurvivalProb_apply]
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  refine ⟨mul_nonneg (inv_nonneg.mpr hTpos.le) (Finset.sum_nonneg fun t _ ↦
    (meanLinkSurvivalProb_mem_Icc (E t) (E (t + 1))).1), ?_⟩
  have hsum : ∑ t ∈ Finset.range T, meanLinkSurvivalProb (E t) (E (t + 1)) ≤ (T : ℝ) := by
    calc ∑ t ∈ Finset.range T, meanLinkSurvivalProb (E t) (E (t + 1))
        ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ (meanLinkSurvivalProb_mem_Icc (E t) (E (t + 1))).2
      _ = (T : ℝ) := by simp
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, meanLinkSurvivalProb (E t) (E (t + 1))
      ≤ (T : ℝ)⁻¹ * (T : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
    _ = 1 := inv_mul_cancel₀ hTpos.ne'

/-- Over a positive horizon `0 < T` with nonempty active node sets `(nodes t).Nonempty` for all
`t < T`, the temporal average `avgNodeChurnRate nodes T` is nonnegative. -/
theorem avgNodeChurnRate_nonneg {V : Type*} [DecidableEq V] {nodes : ℕ → Finset V} {T : ℕ}
    (hT : 0 < T) (hV : ∀ t < T, (nodes t).Nonempty) :
    0 ≤ avgNodeChurnRate nodes T := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [avgNodeChurnRate_apply]
  exact mul_nonneg (inv_nonneg.mpr hTpos.le) (Finset.sum_nonneg fun t ht ↦
    nodeChurnRate_nonneg (hV t (Finset.mem_range.mp ht)) (nodes (t + 1)))

end Papers.arxiv_2601_11566

end
