module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Statistics.Sequential.Ville
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Filtered Betting Setting, Type-I/II Errors, Drift Certificates, and Majorants

This module formalizes Section 2 (`sec:setup`) of Patrick Forré, *Type-II Error Bounds for Test
Supermartingales from Lower-Tail Hypotheses* (`arXiv:2609.27766v1`):

1. **Filtered betting setting** (`def:setting`, `ex:iidsetting`): local absolute continuity
   `P₁|_{ℱ_t} ≪ P₀|_{ℱ_t}`, conditional e-variable betting sequences `(E_n)` valued in `[0, ∞]`,
   the accumulated wealth process `W_t = ∏_{k < t} E_k` (`W_0 = 1`), its test-supermartingale
   property under `P₀`, log-increments `L_n = log E_n`, and the i.i.d. infinite-product
   specialization.
2. **Rejection time, type-I guarantee, and type-II error ordering** (`def:typeII`, `thm:typeI`,
   `lem:ordering`): the stopping time `τ_α = inf {t ≥ 1 | W_t > 1 / α}`, Ville's anytime-valid
   type-I bound `P₀(τ_α < ∞) ≤ α`, and the domination `γ̄_t(α) ≤ γ_t(α)` of the sequential type-II
   error by the fixed-horizon type-II error.
3. **Drift certificates, majorants, aggregates, and rate functions** (`def:main`,
   `rem:onlyaggregate`, `def:rate`): predictable drift certificates `(c_n)`, anchored conditional
   cumulant generating functions `φ_n(s)`, predictable majorants `(ψ_n)`, deterministic aggregates
   `(C_t, Ψ^{(t)})` (both separated and combined forms), deviations `Δ_t = (C_t - log(1/α))_+`, and
   one-sided Legendre rate functions `(Ψ^{(t)})^⋆`.

## Main declarations

* `Papers.«arxiv-2609.27766».IsLocallyAbsCont`, `Papers.«arxiv-2609.27766».IsBettingSequence`,
  `Papers.«arxiv-2609.27766».wealth`, `Papers.«arxiv-2609.27766».logIncrement`,
  `Papers.«arxiv-2609.27766».logIncrementReal`.
* `Papers.«arxiv-2609.27766».iidFiltration`, `Papers.«arxiv-2609.27766».iidMeasure`,
  `Papers.«arxiv-2609.27766».isLocallyAbsCont_iidMeasure`,
  `Papers.«arxiv-2609.27766».isBettingSequence_iid`.
* `Papers.«arxiv-2609.27766».rejectionTime`, `Papers.«arxiv-2609.27766».fixedHorizonTypeII`,
  `Papers.«arxiv-2609.27766».sequentialTypeII`,
  `Papers.«arxiv-2609.27766».isStoppingTime_rejectionTime`,
  `Papers.«arxiv-2609.27766».isTestSupermartingale_wealth`,
  `Papers.«arxiv-2609.27766».typeI_error_le`,
  `Papers.«arxiv-2609.27766».sequentialTypeII_le_fixedHorizonTypeII`.
* `Papers.«arxiv-2609.27766».IsDriftCertificate`, `Papers.«arxiv-2609.27766».anchoredCondMGF`,
  `Papers.«arxiv-2609.27766».anchoredCondCGF`, `Papers.«arxiv-2609.27766».IsMajorant`,
  `Papers.«arxiv-2609.27766».IsAggregate`, `Papers.«arxiv-2609.27766».IsCombinedAggregate`,
  `Papers.«arxiv-2609.27766».deviation`, `Papers.«arxiv-2609.27766».rateFun`,
  `Papers.«arxiv-2609.27766».expNegRate`.

## Source correspondence

* `t2tsmg-ladder-arxiv-v1.tex` (`arXiv:2609.27766v1`):
  `\label{def:setting}`, `\label{eq:ac}`, `\label{eq:cevar}`, `\label{ex:iidsetting}`,
  `\label{def:typeII}`, `\label{thm:typeI}`, `\label{lem:ordering}`, `\label{def:main}`,
  `\label{eq:anchor}`, `\label{eq:cgf}`, `\label{eq:majorant}`, `\label{eq:aggregate}`,
  `\label{rem:onlyaggregate}`, `\label{eq:combined}`, `\label{def:rate}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Filtered betting setting (`def:setting`) -/

section Setting

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Local absolute continuity `P₁|_{ℱ_t} ≪ P₀|_{ℱ_t}` for every time index `t : ℕ`. -/
def IsLocallyAbsCont (P₁ P₀ : Measure Ω) (ℱ : Filtration ℕ mΩ) : Prop :=
  ∀ t : ℕ, P₁.trim (ℱ.le t) ≪ P₀.trim (ℱ.le t)

/-- Definitional unfolding of `IsLocallyAbsCont`. -/
theorem isLocallyAbsCont_def (P₁ P₀ : Measure Ω) (ℱ : Filtration ℕ mΩ) :
    IsLocallyAbsCont P₁ P₀ ℱ = ∀ t : ℕ, P₁.trim (ℱ.le t) ≪ P₀.trim (ℱ.le t) := by
  rfl

/-- Characterization of `IsLocallyAbsCont`. -/
@[simp]
theorem isLocallyAbsCont_iff {P₁ P₀ : Measure Ω} {ℱ : Filtration ℕ mΩ} :
    IsLocallyAbsCont P₁ P₀ ℱ ↔ ∀ t : ℕ, P₁.trim (ℱ.le t) ≪ P₀.trim (ℱ.le t) := by
  rfl

/-- Global absolute continuity implies local absolute continuity along any filtration. -/
theorem isLocallyAbsCont_of_ac {P₁ P₀ : Measure Ω} {ℱ : Filtration ℕ mΩ} (h : P₁ ≪ P₀) :
    IsLocallyAbsCont P₁ P₀ ℱ := by
  intro t s hs
  exact Measure.AbsolutelyContinuous.trim h (ℱ.le t) hs

/-- An `ℱ_t`-measurable `P₀`-null set is also `P₁`-null under local absolute continuity. -/
theorem IsLocallyAbsCont.measure_eq_zero {P₁ P₀ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (hac : IsLocallyAbsCont P₁ P₀ ℱ) {t : ℕ} {s : Set Ω}
    (hs : MeasurableSet[ℱ t] s) (h0 : P₀ s = 0) : P₁ s = 0 := by
  have htrim0 : P₀.trim (ℱ.le t) s = 0 := by rwa [trim_measurableSet_eq (ℱ.le t) hs]
  have htrim1 : P₁.trim (ℱ.le t) s = 0 := hac t htrim0
  rwa [trim_measurableSet_eq (ℱ.le t) hs] at htrim1

/-- A betting sequence `(E_n)_{n ∈ ℕ}` of conditional e-variables valued in `[0, ∞]`, where step
`n` is `ℱ_{n+1}`-measurable and satisfies `E_{P₀}[E_n | ℱ_n] ≤ 1` `P₀`-a.s. -/
def IsBettingSequence (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ) (P₀ : Measure Ω) : Prop :=
  (∀ n : ℕ, Measurable[ℱ (n + 1)] (E n)) ∧ (∀ n : ℕ, P₀⁻[E n | ℱ n] ≤ᵐ[P₀] 1)

/-- Definitional unfolding of `IsBettingSequence`. -/
theorem isBettingSequence_def (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ) (P₀ : Measure Ω) :
    IsBettingSequence E ℱ P₀ =
      ((∀ n : ℕ, Measurable[ℱ (n + 1)] (E n)) ∧ (∀ n : ℕ, P₀⁻[E n | ℱ n] ≤ᵐ[P₀] 1)) := by
  rfl

/-- Characterization of `IsBettingSequence`. -/
@[simp]
theorem isBettingSequence_iff {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₀ : Measure Ω} :
    IsBettingSequence E ℱ P₀ ↔
      (∀ n : ℕ, Measurable[ℱ (n + 1)] (E n)) ∧ (∀ n : ℕ, P₀⁻[E n | ℱ n] ≤ᵐ[P₀] 1) := by
  rfl

/-- Step-`n` measurability extracted from `IsBettingSequence`. -/
theorem IsBettingSequence.measurable_step {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} (hE : IsBettingSequence E ℱ P₀) (n : ℕ) :
    Measurable[ℱ (n + 1)] (E n) :=
  hE.1 n

/-- Ambient measurability of each bet extracted from `IsBettingSequence`. -/
theorem IsBettingSequence.measurable {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} (hE : IsBettingSequence E ℱ P₀) (n : ℕ) :
    Measurable (E n) :=
  (hE.1 n).mono (ℱ.le (n + 1)) le_rfl

/-- Conditional e-variable inequality extracted from `IsBettingSequence`. -/
theorem IsBettingSequence.condLExp_le_one {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} (hE : IsBettingSequence E ℱ P₀) (n : ℕ) :
    P₀⁻[E n | ℱ n] ≤ᵐ[P₀] 1 :=
  hE.2 n

/-- Accumulated wealth process `W_t = ∏_{k < t} E_k` with `W_0 = 1`. -/
noncomputable def wealth (E : ℕ → Ω → ℝ≥0∞) (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∏ k ∈ Finset.range t, E k ω

/-- Definitional unfolding of `wealth`. -/
theorem wealth_def (E : ℕ → Ω → ℝ≥0∞) (t : ℕ) (ω : Ω) :
    wealth E t ω = ∏ k ∈ Finset.range t, E k ω := by
  rfl

/-- Initial wealth `W_0 = 1`. -/
@[simp, grind =]
theorem wealth_zero (E : ℕ → Ω → ℝ≥0∞) (ω : Ω) : wealth E 0 ω = 1 := by
  simp [wealth_def]

/-- Multiplicative recursion `W_{t+1} = W_t * E_t`. -/
@[simp, grind =]
theorem wealth_succ (E : ℕ → Ω → ℝ≥0∞) (t : ℕ) (ω : Ω) :
    wealth E (t + 1) ω = wealth E t ω * E t ω := by
  simp [wealth_def, Finset.prod_range_succ]

/-- Adaptedness of `wealth E t` to `ℱ t`. -/
theorem measurable_wealth {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n)) (t : ℕ) :
    Measurable[ℱ t] (wealth E t) := by
  have h : wealth E t = fun ω ↦ ∏ k ∈ Finset.range t, E k ω := by ext ω; exact wealth_def E t ω
  rw [h]
  refine Finset.measurable_prod (Finset.range t) fun k hk ↦ ?_
  have hkt : k + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  exact (hE k).mono (ℱ.mono hkt) le_rfl

/-- Extended-real log-increment `L_n = log E_n ∈ [-∞, +∞]`. -/
noncomputable def logIncrement (E : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : EReal :=
  ENNReal.log (E n ω)

/-- Definitional unfolding of `logIncrement`. -/
theorem logIncrement_def (E : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    logIncrement E n ω = ENNReal.log (E n ω) := by
  rfl

/-- Real-valued log-increment `(log E_n).toReal`, agreeing with `Real.log (E_n).toReal` on
`{0 < E_n < ∞}`. -/
noncomputable def logIncrementReal (E : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ :=
  (ENNReal.log (E n ω)).toReal

/-- Definitional unfolding of `logIncrementReal`. -/
theorem logIncrementReal_def (E : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    logIncrementReal E n ω = (ENNReal.log (E n ω)).toReal := by
  rfl

/-- Adaptedness of `logIncrement E n` to `ℱ (n + 1)`. -/
theorem measurable_logIncrement {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n)) (n : ℕ) :
    Measurable[ℱ (n + 1)] (logIncrement E n) :=
  ENNReal.measurable_log.comp (hE n)

/-- Adaptedness of `logIncrementReal E n` to `ℱ (n + 1)`. -/
theorem measurable_logIncrementReal {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n)) (n : ℕ) :
    Measurable[ℱ (n + 1)] (logIncrementReal E n) :=
  measurable_ereal_toReal.comp (measurable_logIncrement hE n)

/-- On `{0 < E n ω < ⊤}`, `logIncrement E n ω` coerces from `logIncrementReal E n ω`. -/
theorem logIncrement_eq_coe_logIncrementReal {E : ℕ → Ω → ℝ≥0∞} {n : ℕ} {ω : Ω}
    (hpos : 0 < E n ω) (hlt : E n ω < ⊤) :
    logIncrement E n ω = (logIncrementReal E n ω : EReal) := by
  rw [logIncrement_def, logIncrementReal_def]
  symm
  refine EReal.coe_toReal ?_ ?_
  · exact (ENNReal.log_eq_top_iff.not.mpr hlt.ne)
  · exact (ENNReal.log_eq_bot_iff.not.mpr hpos.ne')

/-- On `{0 < E n ω < ⊤}`, `logIncrementReal E n ω = Real.log (E n ω).toReal`. -/
theorem logIncrementReal_eq_real_log {E : ℕ → Ω → ℝ≥0∞} {n : ℕ} {ω : Ω}
    (hpos : 0 < E n ω) (hlt : E n ω < ⊤) :
    logIncrementReal E n ω = Real.log (E n ω).toReal := by
  rw [logIncrementReal_def]
  have hposR : 0 < (E n ω).toReal := ENNReal.toReal_pos hpos.ne' hlt.ne
  conv_lhs => rw [← ENNReal.ofReal_toReal hlt.ne]
  rw [ENNReal.log_ofReal_of_pos hposR, EReal.toReal_coe]

/-- On `{0 < E n ω < ⊤}`, `ENNReal.ofReal (exp (logIncrementReal E n ω)) = E n ω`. -/
theorem ofReal_exp_logIncrementReal {E : ℕ → Ω → ℝ≥0∞} {n : ℕ} {ω : Ω}
    (hpos : 0 < E n ω) (hlt : E n ω < ⊤) :
    ENNReal.ofReal (Real.exp (logIncrementReal E n ω)) = E n ω := by
  rw [logIncrementReal_eq_real_log hpos hlt,
    Real.exp_log (ENNReal.toReal_pos hpos.ne' hlt.ne), ENNReal.ofReal_toReal hlt.ne]

/-- On `{0 < E n ω < ⊤}`, `(E n ω) ^ (-s) = ENNReal.ofReal (exp (-s * logIncrementReal E n ω))`. -/
theorem rpow_neg_eq_ofReal_exp_logIncrementReal {E : ℕ → Ω → ℝ≥0∞} {n : ℕ} {ω : Ω}
    (hpos : 0 < E n ω) (hlt : E n ω < ⊤) (s : ℝ) :
    E n ω ^ (-s) = ENNReal.ofReal (Real.exp (-s * logIncrementReal E n ω)) := by
  rw [ENNReal.rpow_eq_exp_mul_log, ← logIncrement_def,
    logIncrement_eq_coe_logIncrementReal hpos hlt, ← EReal.coe_mul, EReal.exp_coe]

/-- When all factors up to `t` lie in `(0, ∞)`, `log W_t = ∑_{k < t} log E_k` in `ℝ`. -/
theorem log_wealth_toReal_eq_sum {E : ℕ → Ω → ℝ≥0∞} {t : ℕ} {ω : Ω}
    (hpos : ∀ k < t, 0 < E k ω) (hlt : ∀ k < t, E k ω < ⊤) :
    (ENNReal.log (wealth E t ω)).toReal = ∑ k ∈ Finset.range t, logIncrementReal E k ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpos_t : ∀ k < t, 0 < E k ω := fun k hk ↦ hpos k (Nat.lt_succ_of_lt hk)
    have hlt_t : ∀ k < t, E k ω < ⊤ := fun k hk ↦ hlt k (Nat.lt_succ_of_lt hk)
    have hWpos : 0 < wealth E t ω := by
      rw [wealth_def, pos_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ (hpos_t k (Finset.mem_range.mp hk)).ne'
    have hWlt : wealth E t ω < ⊤ := by
      rw [wealth_def]
      exact ENNReal.prod_lt_top fun k hk ↦ hlt_t k (Finset.mem_range.mp hk)
    have hEpos : 0 < E t ω := hpos t (Nat.lt_succ_self t)
    have hElt : E t ω < ⊤ := hlt t (Nat.lt_succ_self t)
    have hWlog : ENNReal.log (wealth E t ω) = ((ENNReal.log (wealth E t ω)).toReal : EReal) :=
      (EReal.coe_toReal (ENNReal.log_eq_top_iff.not.mpr hWlt.ne)
        (ENNReal.log_eq_bot_iff.not.mpr hWpos.ne')).symm
    have hElog : ENNReal.log (E t ω) = (logIncrementReal E t ω : EReal) :=
      logIncrement_eq_coe_logIncrementReal hEpos hElt
    rw [wealth_succ, ENNReal.log_mul_add, hWlog, hElog, ← EReal.coe_add, EReal.toReal_coe,
      ih hpos_t hlt_t, Finset.sum_range_succ]

/-- Each step of a betting sequence has `P₀`-lintegral at most `1`. -/
theorem IsBettingSequence.lintegral_le_one {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (hE : IsBettingSequence E ℱ P₀) (n : ℕ) :
    ∫⁻ ω, E n ω ∂P₀ ≤ 1 := by
  calc
    ∫⁻ ω, E n ω ∂P₀ = ∫⁻ ω, P₀⁻[E n | ℱ n] ω ∂P₀ :=
      (lintegral_condLExp (hm := ℱ.le n) P₀ (E n)).symm
    _ ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂P₀ := lintegral_mono_ae (hE.condLExp_le_one n)
    _ = 1 := by simp

/-- Each step of a betting sequence is finite `P₀`-a.s. -/
theorem IsBettingSequence.ae_lt_top_null {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (hE : IsBettingSequence E ℱ P₀) (n : ℕ) :
    ∀ᵐ ω ∂P₀, E n ω < ⊤ :=
  ae_lt_top' (hE.measurable n).aemeasurable ((hE.lintegral_le_one n).trans_lt ENNReal.one_lt_top).ne

/-- Under local absolute continuity, each step of a betting sequence is finite `P₁`-a.s. -/
theorem IsBettingSequence.ae_lt_top_alt {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀]
    (hE : IsBettingSequence E ℱ P₀) (hac : IsLocallyAbsCont P₁ P₀ ℱ) (n : ℕ) :
    ∀ᵐ ω ∂P₁, E n ω < ⊤ := by
  have hmeas : MeasurableSet[ℱ (n + 1)] {ω | E n ω = ⊤} :=
    (hE.measurable_step n) (measurableSet_singleton ⊤)
  have h0 : P₀ {ω | E n ω = ⊤} = 0 := by
    have hlt := hE.ae_lt_top_null n
    rw [ae_iff] at hlt
    convert hlt using 2
    ext ω
    simp
  have h1 : P₁ {ω | E n ω = ⊤} = 0 := hac.measure_eq_zero hmeas h0
  rw [ae_iff]
  convert h1 using 2
  ext ω
  simp

/-- Accumulated wealth is finite `P₀`-a.s. at every horizon `t`. -/
theorem IsBettingSequence.wealth_lt_top_null {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (hE : IsBettingSequence E ℱ P₀) (t : ℕ) :
    ∀ᵐ ω ∂P₀, wealth E t ω < ⊤ := by
  have hall : ∀ᵐ ω ∂P₀, ∀ k ∈ Finset.range t, E k ω < ⊤ :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hE.ae_lt_top_null k
  filter_upwards [hall] with ω hω
  rw [wealth_def]
  exact ENNReal.prod_lt_top fun k hk ↦ hω k hk

/-- Under local absolute continuity, accumulated wealth is finite `P₁`-a.s. at every horizon `t`. -/
theorem IsBettingSequence.wealth_lt_top_alt {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀]
    (hE : IsBettingSequence E ℱ P₀) (hac : IsLocallyAbsCont P₁ P₀ ℱ) (t : ℕ) :
    ∀ᵐ ω ∂P₁, wealth E t ω < ⊤ := by
  have hall : ∀ᵐ ω ∂P₁, ∀ k ∈ Finset.range t, E k ω < ⊤ :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hE.ae_lt_top_alt hac k
  filter_upwards [hall] with ω hω
  rw [wealth_def]
  exact ENNReal.prod_lt_top fun k hk ↦ hω k hk

/-- Conditional lintegral supermartingale step for the wealth process under `P₀`. -/
theorem IsBettingSequence.condLExp_wealth_succ_le {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (hE : IsBettingSequence E ℱ P₀) (t : ℕ) :
    P₀⁻[wealth E (t + 1) | ℱ t] ≤ᵐ[P₀] wealth E t := by
  have hmul : P₀⁻[wealth E t * E t | ℱ t] =ᵐ[P₀] wealth E t * P₀⁻[E t | ℱ t] :=
    TauCeti.MeasureTheory.condLExp_mul_of_measurable_left (ℱ.le t)
      (measurable_wealth hE.1 t) (hE.measurable t).aemeasurable
  have hEq : wealth E (t + 1) = wealth E t * E t := by
    ext ω; exact wealth_succ E t ω
  rw [hEq]
  filter_upwards [hmul, hE.condLExp_le_one t] with ω hω hle
  rw [hω]
  calc
    wealth E t ω * P₀⁻[E t | ℱ t] ω ≤ wealth E t ω * 1 := mul_le_mul_right hle _
    _ = wealth E t ω := mul_one _

/-- The wealth process has `P₀`-lintegral at most `1` at every horizon `t`. -/
theorem IsBettingSequence.lintegral_wealth_le_one {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (hE : IsBettingSequence E ℱ P₀) (t : ℕ) :
    ∫⁻ ω, wealth E t ω ∂P₀ ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      ∫⁻ ω, wealth E (t + 1) ω ∂P₀
          = ∫⁻ ω, P₀⁻[wealth E (t + 1) | ℱ t] ω ∂P₀ :=
            (lintegral_condLExp (hm := ℱ.le t) P₀ (wealth E (t + 1))).symm
      _ ≤ ∫⁻ ω, wealth E t ω ∂P₀ := lintegral_mono_ae (hE.condLExp_wealth_succ_le t)
      _ ≤ 1 := ih

/-- The real-valued wealth process `(wealth E t ·).toReal` is a `P₀`-test supermartingale in the
canonical sense of `ProbabilityTheory.IsTestSupermartingale`. -/
theorem isTestSupermartingale_wealth {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (hE : IsBettingSequence E ℱ P₀) :
    IsTestSupermartingale (fun t ω ↦ (wealth E t ω).toReal) ℱ P₀ := by
  rw [isTestSupermartingale_iff]
  have hadp : StronglyAdapted ℱ (fun t ω ↦ (wealth E t ω).toReal) := fun t ↦
    (ENNReal.measurable_toReal.comp (measurable_wealth hE.1 t)).stronglyMeasurable
  have hint : ∀ t, Integrable (fun ω ↦ (wealth E t ω).toReal) P₀ := fun t ↦
    integrable_toReal_of_lintegral_ne_top (measurable_wealth hE.1 t |>.mono (ℱ.le t) le_rfl
      |>.aemeasurable) ((hE.lintegral_wealth_le_one t).trans_lt ENNReal.one_lt_top).ne
  have hsuper : Supermartingale (fun t ω ↦ (wealth E t ω).toReal) ℱ P₀ := by
    refine supermartingale_of_setIntegral_succ_le hadp hint fun t s hs ↦ ?_
    have h1 := setLIntegral_condLExp (hm := ℱ.le t) P₀ (wealth E (t + 1)) hs
    have hle : ∫⁻ ω in s, wealth E (t + 1) ω ∂P₀ ≤ ∫⁻ ω in s, wealth E t ω ∂P₀ := by
      rw [← h1]
      exact setLIntegral_mono_ae' (ℱ.le t s hs)
        ((hE.condLExp_wealth_succ_le t).mono fun ω hω _ ↦ hω)
    have hfin : ∫⁻ ω in s, wealth E t ω ∂P₀ ≠ ⊤ :=
      ((setLIntegral_le_lintegral s _).trans (hE.lintegral_wealth_le_one t)
        |>.trans_lt ENNReal.one_lt_top).ne
    have hto := ENNReal.toReal_mono hfin hle
    rwa [← integral_toReal ((measurable_wealth hE.1 (t + 1)).mono (ℱ.le (t + 1)) le_rfl
          |>.aemeasurable) (ae_restrict_of_ae (hE.wealth_lt_top_null (t + 1))),
        ← integral_toReal ((measurable_wealth hE.1 t).mono (ℱ.le t) le_rfl
          |>.aemeasurable) (ae_restrict_of_ae (hE.wealth_lt_top_null t))] at hto
  refine ⟨hsuper, fun t ↦ ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  simp

end Setting

/-! ### The i.i.d. product specialization (`ex:iidsetting`) -/

section IIDSetting

/-- Prefix filtration generated by the coordinate projections `ω ↦ ω k` for `k < t` on `ℕ → 𝒳`. -/
def iidFiltration (𝒳 : Type*) [MeasurableSpace 𝒳] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → 𝒳)) where
  seq t := ⨆ (k : ℕ) (_ : k < t), MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω k) ‹_›
  mono' i j hij := iSup_le fun k ↦ iSup_le fun hk ↦
    le_iSup₂_of_le k (lt_of_lt_of_le hk hij) le_rfl
  le' t := iSup_le fun k ↦ iSup_le fun _ ↦
    (measurable_pi_apply k).comap_le

/-- Definitional unfolding of `iidFiltration`. -/
theorem iidFiltration_apply (𝒳 : Type*) [MeasurableSpace 𝒳] (t : ℕ) :
    iidFiltration 𝒳 t =
      ⨆ (k : ℕ) (_ : k < t), MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω k) ‹_› := by
  rfl

/-- At `t = 0`, `iidFiltration 𝒳 0 = ⊥`. -/
@[simp]
theorem iidFiltration_zero (𝒳 : Type*) [MeasurableSpace 𝒳] :
    iidFiltration 𝒳 0 = ⊥ := by
  simp [iidFiltration_apply]

/-- The `n`-th coordinate projection is `(iidFiltration 𝒳 (n + 1))`-measurable. -/
theorem measurable_coord_iidFiltration (𝒳 : Type*) [MeasurableSpace 𝒳] (n : ℕ) :
    Measurable[iidFiltration 𝒳 (n + 1)] (fun ω : ℕ → 𝒳 ↦ ω n) := by
  refine Measurable.mono (ma := MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) ‹_›)
    (Measurable.of_comap_le le_rfl) ?_ le_rfl
  exact le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl

/-- Infinite i.i.d. product measure `μ^{⊗ℕ}` on `ℕ → 𝒳`. -/
noncomputable def iidMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) : Measure (ℕ → 𝒳) :=
  Measure.infinitePi (fun _ : ℕ ↦ μ)

/-- Definitional unfolding of `iidMeasure`. -/
theorem iidMeasure_def {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) :
    iidMeasure μ = Measure.infinitePi (fun _ : ℕ ↦ μ) := by
  rfl

/-- `iidMeasure μ` is a probability measure. -/
instance instIsProbabilityMeasureIIDMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (iidMeasure μ) := by
  rw [iidMeasure_def]; infer_instance

private lemma iidFiltration_eq_comap_prefix {𝒳 : Type*} [MeasurableSpace 𝒳] (t : ℕ) :
    iidFiltration 𝒳 t =
      MeasurableSpace.comap (fun (ω : ℕ → 𝒳) (k : Fin t) ↦ ω k) inferInstance := by
  rw [iidFiltration_apply]
  change (⨆ (k : ℕ) (_ : k < t), MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω k) _) =
    MeasurableSpace.comap (fun (ω : ℕ → 𝒳) (k : Fin t) ↦ ω k)
      (⨆ k : Fin t, MeasurableSpace.comap (fun x : Fin t → 𝒳 ↦ x k) _)
  rw [MeasurableSpace.comap_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun k ↦ iSup_le fun hk ↦ ?_
    exact le_iSup_of_le ⟨k, hk⟩ (by rw [MeasurableSpace.comap_comp]; rfl)
  · refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le k.1 k.2 le_rfl

private lemma map_prefix_iidMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (t : ℕ) :
    (iidMeasure μ).map (fun (ω : ℕ → 𝒳) (k : Fin t) ↦ ω k) =
      Measure.pi (fun _ : Fin t ↦ μ) := by
  rw [iidMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun (ω : ℕ → 𝒳) (k : Fin t) ↦ ω k) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.1
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (ω : ℕ → 𝒳) (k : Fin t) ↦ ω k) ⁻¹' Set.univ.pi s =
      Set.pi (Finset.range t : Set ℕ) (fun n ↦ if h : n < t then s ⟨n, h⟩ else Set.univ) := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h n hn
      simp [hn, h ⟨n, hn⟩]
    · intro h k
      have hk := h k.1 k.2
      simpa [k.2] using hk
  rw [hpre, Measure.infinitePi_pi]
  · symm
    refine Finset.prod_bij (fun (i : Fin t) _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
      (fun i _ j _ h ↦ Fin.ext h) ?_ (fun i _ ↦ by simp [i.2])
    intro b hb
    exact ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩
  · intro n hn
    have hlt : n < t := Finset.mem_range.mp hn
    simp [hlt, hs ⟨n, hlt⟩]

private lemma iidMeasure_eq_zero_of_trim_measurable {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ₁ μ₀ : Measure 𝒳} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀]
    (hac : μ₁ ≪ μ₀) {t : ℕ} {s : Set (ℕ → 𝒳)} (hs : MeasurableSet[iidFiltration 𝒳 t] s)
    (h0 : iidMeasure μ₀ s = 0) : iidMeasure μ₁ s = 0 := by
  rw [iidFiltration_eq_comap_prefix] at hs
  obtain ⟨B, hB, rfl⟩ := hs
  have hmeas : Measurable (fun (ω : ℕ → 𝒳) (k : Fin t) ↦ ω k) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.1
  have hB0 : (Measure.pi fun _ : Fin t ↦ μ₀) B = 0 := by
    rw [← map_prefix_iidMeasure μ₀ t, Measure.map_apply hmeas hB]
    exact h0
  have hB1 : (Measure.pi fun _ : Fin t ↦ μ₁) B = 0 :=
    (Measure.AbsolutelyContinuous.pi fun _ ↦ hac) hB0
  rwa [← map_prefix_iidMeasure μ₁ t, Measure.map_apply hmeas hB] at hB1

/-- In the i.i.d. product setting (`ex:iidsetting`), `μ₁ ≪ μ₀` implies local absolute continuity
`μ₁^{⊗ℕ}|_{ℱ_t} ≪ μ₀^{⊗ℕ}|_{ℱ_t}` for every `t : ℕ`. -/
theorem isLocallyAbsCont_iidMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] {μ₁ μ₀ : Measure 𝒳}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀] (hac : μ₁ ≪ μ₀) :
    IsLocallyAbsCont (iidMeasure μ₁) (iidMeasure μ₀) (iidFiltration 𝒳) := by
  intro t s hs0
  set T : Set (ℕ → 𝒳) :=
    @toMeasurable _ (iidFiltration 𝒳 t) ((iidMeasure μ₀).trim ((iidFiltration 𝒳).le t)) s
  have hTm : MeasurableSet[iidFiltration 𝒳 t] T :=
    @measurableSet_toMeasurable _ (iidFiltration 𝒳 t) _ s
  have hT0 : iidMeasure μ₀ T = 0 := by
    rw [← trim_measurableSet_eq ((iidFiltration 𝒳).le t) hTm,
      @measure_toMeasurable _ (iidFiltration 𝒳 t)]
    exact hs0
  have hT1 : ((iidMeasure μ₁).trim ((iidFiltration 𝒳).le t)) T = 0 := by
    rw [trim_measurableSet_eq ((iidFiltration 𝒳).le t) hTm]
    exact iidMeasure_eq_zero_of_trim_measurable hac hTm hT0
  exact measure_mono_null (@subset_toMeasurable _ (iidFiltration 𝒳 t) _ s) hT1

/-- In the i.i.d. product setting (`ex:iidsetting`), an e-variable `E : 𝒳 → ℝ≥0∞` with
`∫⁻ x, E x ∂μ₀ ≤ 1` induces an i.i.d. betting sequence `(ω ↦ E (ω n))`. -/
theorem isBettingSequence_iid {𝒳 : Type*} [MeasurableSpace 𝒳] {μ₀ : Measure 𝒳}
    [IsProbabilityMeasure μ₀] {E : 𝒳 → ℝ≥0∞} (hEmeas : Measurable E)
    (hEint : ∫⁻ x, E x ∂μ₀ ≤ 1) :
    IsBettingSequence (fun n ω ↦ E (ω n)) (iidFiltration 𝒳) (iidMeasure μ₀) := by
  refine ⟨fun n ↦ hEmeas.comp (measurable_coord_iidFiltration 𝒳 n), fun n ↦ ?_⟩
  have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) inferInstance)
      (iidFiltration 𝒳 n) (iidMeasure μ₀) := by
    have hpi : iIndep (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω k) inferInstance)
        (iidMeasure μ₀) := by
      rw [iidMeasure_def]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₀) (X := fun _ x ↦ x) fun _ ↦ measurable_id
    have hdisj : Disjoint ({n} : Set ℕ) {k : ℕ | k < n} := by
      simp [Set.disjoint_singleton_left]
    have h := indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) hpi hdisj
    simpa [iidFiltration_apply, iSup_singleton] using h
  have hcond : (iidMeasure μ₀)⁻[fun ω ↦ E (ω n) | iidFiltration 𝒳 n] =ᵐ[iidMeasure μ₀]
      fun _ ↦ ∫⁻ ω, E (ω n) ∂iidMeasure μ₀ := by
    refine (ae_eq_condLExp (hm := (iidFiltration 𝒳).le n) (iidMeasure μ₀)
      (fun ω ↦ E (ω n)) measurable_const fun s hs ↦ ?_).symm
    rw [setLIntegral_const]
    have hmeas_s : MeasurableSet s := (iidFiltration 𝒳).le n s hs
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      ((measurable_pi_apply n).comap_le) ((iidFiltration 𝒳).le n) hind
      (hEmeas.comp (Measurable.of_comap_le le_rfl))
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
    have hlhs : ∫⁻ ω, E (ω n) * s.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₀ =
        ∫⁻ ω in s, E (ω n) ∂iidMeasure μ₀ := by
      rw [← lintegral_indicator hmeas_s]
      congr 1 with ω
      by_cases hω : ω ∈ s <;> simp [hω]
    have hrhs : ∫⁻ ω, s.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₀ = iidMeasure μ₀ s := by
      rw [lintegral_indicator_one hmeas_s]
    change ∫⁻ ω, E (ω n) * s.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₀ =
      (∫⁻ ω, E (ω n) ∂iidMeasure μ₀) * ∫⁻ ω, s.indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω ∂iidMeasure μ₀
      at hmul
    rw [hlhs, hrhs] at hmul
    exact hmul.symm
  filter_upwards [hcond] with ω hω
  rw [hω]
  have hmap : (iidMeasure μ₀).map (fun ω : ℕ → 𝒳 ↦ ω n) = μ₀ := by
    rw [iidMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) n
  calc
    ∫⁻ ω', E (ω' n) ∂iidMeasure μ₀ = ∫⁻ x, E x ∂(iidMeasure μ₀).map (fun ω' ↦ ω' n) :=
      (lintegral_map hEmeas (measurable_pi_apply n)).symm
    _ = ∫⁻ x, E x ∂μ₀ := by rw [hmap]
    _ ≤ 1 := hEint

end IIDSetting

/-! ### Rejection time, type-I guarantee, and type-II errors (`def:typeII`, `thm:typeI`,
`lem:ordering`) -/

section TypeIAndII

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Rejection time `τ_α = inf {t ∈ ℕ | t ≥ 1 ∧ W_t > 1 / α}` in `WithTop ℕ`. -/
noncomputable def rejectionTime (E : ℕ → Ω → ℝ≥0∞) (α : ℝ) (ω : Ω) : WithTop ℕ :=
  ⨅ (t : ℕ) (_ : 1 ≤ t ∧ ENNReal.ofReal (1 / α) < wealth E t ω), (t : WithTop ℕ)

/-- Definitional unfolding of `rejectionTime`. -/
theorem rejectionTime_def (E : ℕ → Ω → ℝ≥0∞) (α : ℝ) (ω : Ω) :
    rejectionTime E α ω =
      ⨅ (t : ℕ) (_ : 1 ≤ t ∧ ENNReal.ofReal (1 / α) < wealth E t ω), (t : WithTop ℕ) := by
  rfl

/-- Characterization of `rejectionTime E α ω ≤ t` for finite `t : ℕ`. -/
theorem rejectionTime_le_coe_iff {E : ℕ → Ω → ℝ≥0∞} {α : ℝ} {ω : Ω} {t : ℕ} :
    rejectionTime E α ω ≤ (t : WithTop ℕ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ t ∧ ENNReal.ofReal (1 / α) < wealth E k ω := by
  rw [rejectionTime_def]
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hgt : (t : WithTop ℕ) <
        ⨅ (k : ℕ) (_ : 1 ≤ k ∧ ENNReal.ofReal (1 / α) < wealth E k ω), (k : WithTop ℕ) := by
      have hsucc : ((t + 1 : ℕ) : WithTop ℕ) ≤
          ⨅ (k : ℕ) (_ : 1 ≤ k ∧ ENNReal.ofReal (1 / α) < wealth E k ω), (k : WithTop ℕ) := by
        refine le_iInf₂ fun k ⟨hk1, hkW⟩ ↦ ?_
        have hkt : t < k := by
          by_contra hle
          exact (not_lt.mpr (hnone k hk1 (not_lt.mp hle))) hkW
        exact WithTop.coe_le_coe.mpr hkt
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t)) hsucc
    exact (not_le_of_gt hgt) h
  · rintro ⟨k, hk1, hkt, hkW⟩
    exact (iInf₂_le k ⟨hk1, hkW⟩).trans (WithTop.coe_le_coe.mpr hkt)

/-- Characterization of `t < rejectionTime E α ω` for finite `t : ℕ`. -/
theorem coe_lt_rejectionTime_iff {E : ℕ → Ω → ℝ≥0∞} {α : ℝ} {ω : Ω} {t : ℕ} :
    (t : WithTop ℕ) < rejectionTime E α ω ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ t → wealth E k ω ≤ ENNReal.ofReal (1 / α) := by
  rw [← not_le, rejectionTime_le_coe_iff]
  push Not
  rfl

/-- Characterization of `rejectionTime E α ω < ⊤`. -/
theorem rejectionTime_lt_top_iff {E : ℕ → Ω → ℝ≥0∞} {α : ℝ} {ω : Ω} :
    rejectionTime E α ω < ⊤ ↔ ∃ k : ℕ, 1 ≤ k ∧ ENNReal.ofReal (1 / α) < wealth E k ω := by
  constructor
  · intro h
    cases hτ : rejectionTime E α ω with
    | top => simp [hτ] at h
    | coe t =>
      have hle : rejectionTime E α ω ≤ (t : WithTop ℕ) := by simp [hτ]
      obtain ⟨k, hk1, _, hkW⟩ := rejectionTime_le_coe_iff.mp hle
      exact ⟨k, hk1, hkW⟩
  · rintro ⟨k, hk1, hkW⟩
    exact lt_of_le_of_lt (rejectionTime_le_coe_iff.mpr ⟨k, hk1, le_rfl, hkW⟩)
      (WithTop.coe_lt_top k)

/-- The rejection time `τ_α` is a stopping time with respect to `ℱ`. -/
theorem isStoppingTime_rejectionTime {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n)) (α : ℝ) :
    IsStoppingTime ℱ (rejectionTime E α) := by
  intro t
  have hset : {ω | rejectionTime E α ω ≤ (t : WithTop ℕ)} =
      ⋃ k ∈ Finset.Icc 1 t, {ω | ENNReal.ofReal (1 / α) < wealth E k ω} := by
    ext ω
    simp only [mem_ofPred_eq, rejectionTime_le_coe_iff, mem_iUnion, Finset.mem_Icc, exists_prop]
    exact ⟨fun ⟨k, hk1, hkt, hW⟩ ↦ ⟨k, ⟨hk1, hkt⟩, hW⟩,
      fun ⟨k, ⟨hk1, hkt⟩, hW⟩ ↦ ⟨k, hk1, hkt, hW⟩⟩
  change MeasurableSet[ℱ t] {ω | rejectionTime E α ω ≤ (t : WithTop ℕ)}
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
  have hkt : k ≤ t := (Finset.mem_Icc.mp hk).2
  exact ((measurable_wealth hE k).mono (ℱ.mono hkt) le_rfl) measurableSet_Ioi

/-- Fixed-horizon type-II error `γ_t(α) = P₁(W_t ≤ 1 / α)`. -/
noncomputable def fixedHorizonTypeII (P₁ : Measure Ω) (E : ℕ → Ω → ℝ≥0∞) (t : ℕ) (α : ℝ) : ℝ :=
  P₁.real {ω | wealth E t ω ≤ ENNReal.ofReal (1 / α)}

/-- Definitional unfolding of `fixedHorizonTypeII`. -/
theorem fixedHorizonTypeII_def (P₁ : Measure Ω) (E : ℕ → Ω → ℝ≥0∞) (t : ℕ) (α : ℝ) :
    fixedHorizonTypeII P₁ E t α = P₁.real {ω | wealth E t ω ≤ ENNReal.ofReal (1 / α)} := by
  rfl

/-- Sequential type-II error `γ̄_t(α) = P₁(τ_α > t)`. -/
noncomputable def sequentialTypeII (P₁ : Measure Ω) (E : ℕ → Ω → ℝ≥0∞) (t : ℕ) (α : ℝ) : ℝ :=
  P₁.real {ω | (t : WithTop ℕ) < rejectionTime E α ω}

/-- Definitional unfolding of `sequentialTypeII`. -/
theorem sequentialTypeII_def (P₁ : Measure Ω) (E : ℕ → Ω → ℝ≥0∞) (t : ℕ) (α : ℝ) :
    sequentialTypeII P₁ E t α = P₁.real {ω | (t : WithTop ℕ) < rejectionTime E α ω} := by
  rfl

/-- **Anytime-valid type-I guarantee** (`thm:typeI`, Ville): under `def:setting`,
`P₀(τ_α < ∞) ≤ α` for every `α ∈ (0, 1)`. -/
theorem typeI_error_le {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] (hE : IsBettingSequence E ℱ P₀) {α : ℝ} (hα0 : 0 < α) :
    P₀.real {ω | rejectionTime E α ω < ⊤} ≤ α := by
  have htsm := isTestSupermartingale_wealth hE
  have hville := htsm.supermartingale.measureReal_exists_one_div_le_le
    htsm.ae_nonneg htsm.integral_zero_le_one hα0
  have hfin : ∀ᵐ ω ∂P₀, ∀ k : ℕ, wealth E k ω < ⊤ :=
    ae_all_iff.mpr fun k ↦ hE.wealth_lt_top_null k
  have hsub : {ω | rejectionTime E α ω < ⊤} ≤ᵐ[P₀]
      {ω | ∃ k : ℕ, 1 / α ≤ (wealth E k ω).toReal} := by
    filter_upwards [hfin] with ω hω hτ
    obtain ⟨k, _, hkW⟩ := rejectionTime_lt_top_iff.mp hτ
    refine ⟨k, ?_⟩
    have hle := ENNReal.toReal_mono (hω k).ne hkW.le
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle
  have hle_m : P₀ {ω | rejectionTime E α ω < ⊤} ≤
      P₀ {ω | ∃ k : ℕ, 1 / α ≤ (wealth E k ω).toReal} := measure_mono_ae hsub
  exact (ENNReal.toReal_mono (measure_ne_top P₀ _) hle_m).trans hville

/-- **Sequential-over-fixed-horizon ordering** (`lem:ordering`): for every `α ∈ (0, 1)` and every
`t : ℕ`, `γ̄_t(α) ≤ γ_t(α)`. -/
theorem sequentialTypeII_le_fixedHorizonTypeII (P₁ : Measure Ω) [IsFiniteMeasure P₁]
    (E : ℕ → Ω → ℝ≥0∞) (t : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α := by
  rw [sequentialTypeII_def, fixedHorizonTypeII_def]
  refine measureReal_mono fun ω hω ↦ ?_
  rw [mem_ofPred_eq, coe_lt_rejectionTime_iff] at hω
  rw [mem_ofPred_eq]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [wealth_zero]
    have h1 : (1 : ℝ) ≤ 1 / α := (one_le_div hα0).mpr hα1.le
    simpa using ENNReal.ofReal_le_ofReal h1
  · exact hω t ht le_rfl

end TypeIAndII

/-! ### Drift certificates, majorants, aggregates, and rate functions (`def:main`, `def:rate`) -/

section Ingredients

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Positive part `(L_n - c_n)_+` valued in `[0, ∞]`. -/
noncomputable def logExcessPos (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (max (logIncrement E n ω - (c n ω : EReal)) 0).toENNReal

/-- Negative part `(c_n - L_n)_+` valued in `[0, ∞]`. -/
noncomputable def logExcessNeg (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (max ((c n ω : EReal) - logIncrement E n ω) 0).toENNReal

/-- Definitional unfolding of `logExcessPos`. -/
theorem logExcessPos_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    logExcessPos E c n ω = (max (logIncrement E n ω - (c n ω : EReal)) 0).toENNReal := by
  rfl

/-- Definitional unfolding of `logExcessNeg`. -/
theorem logExcessNeg_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    logExcessNeg E c n ω = (max ((c n ω : EReal) - logIncrement E n ω) 0).toENNReal := by
  rfl

private lemma toENNReal_max_coe_zero (x : ℝ) :
    (max (x : EReal) 0).toENNReal = ENNReal.ofReal x := by
  rcases le_total x 0 with hx | hx
  · have h : (x : EReal) ≤ 0 := EReal.coe_nonpos.mpr hx
    rw [max_eq_right h, EReal.toENNReal_zero, ENNReal.ofReal_of_nonpos hx]
  · have h : (0 : EReal) ≤ (x : EReal) := EReal.coe_nonneg.mpr hx
    rw [max_eq_left h]
    have hcoe : (x : EReal) = ((ENNReal.ofReal x : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hx]
    rw [hcoe, EReal.toENNReal_coe]

/-- On `{0 < E n ω < ⊤}`, `logExcessPos` equals
`ENNReal.ofReal (logIncrementReal E n ω - c n ω)`. -/
theorem logExcessPos_of_pos_lt_top {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hpos : 0 < E n ω) (hlt : E n ω < ⊤) :
    logExcessPos E c n ω = ENNReal.ofReal (logIncrementReal E n ω - c n ω) := by
  rw [logExcessPos_def, logIncrement_eq_coe_logIncrementReal hpos hlt, ← EReal.coe_sub,
    toENNReal_max_coe_zero]

/-- On `{0 < E n ω < ⊤}`, `logExcessNeg` equals
`ENNReal.ofReal (c n ω - logIncrementReal E n ω)`. -/
theorem logExcessNeg_of_pos_lt_top {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hpos : 0 < E n ω) (hlt : E n ω < ⊤) :
    logExcessNeg E c n ω = ENNReal.ofReal (c n ω - logIncrementReal E n ω) := by
  rw [logExcessNeg_def, logIncrement_eq_coe_logIncrementReal hpos hlt, ← EReal.coe_sub,
    toENNReal_max_coe_zero]

/-- At `E n ω = 0`, `logExcessNeg E c n ω = ⊤`. -/
@[simp]
theorem logExcessNeg_of_eq_zero {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (h0 : E n ω = 0) : logExcessNeg E c n ω = ⊤ := by
  simp [logExcessNeg_def, logIncrement_def, h0]

/-- **Drift certificate** (`def:main`(a)): a predictable real sequence `(c_n)` such that the
extended conditional expectation `E_{P₁}[L_n - c_n | ℱ_n]` is well-defined in `(-∞, +∞]` and
nonnegative `P₁`-a.s. (equivalently `P₁⁻[(c_n - L_n)_+ | ℱ_n] < ∞` and
`P₁⁻[(c_n - L_n)_+ | ℱ_n] ≤ P₁⁻[(L_n - c_n)_+ | ℱ_n]` `P₁`-a.s.). -/
def IsDriftCertificate (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) : Prop :=
  (∀ n : ℕ, Measurable[ℱ n] (c n)) ∧
    (∀ n : ℕ, ∀ᵐ ω ∂P₁, P₁⁻[logExcessNeg E c n | ℱ n] ω < ⊤) ∧
    (∀ n : ℕ, P₁⁻[logExcessNeg E c n | ℱ n] ≤ᵐ[P₁] P₁⁻[logExcessPos E c n | ℱ n])

/-- Definitional unfolding of `IsDriftCertificate`. -/
theorem isDriftCertificate_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) :
    IsDriftCertificate E c ℱ P₁ =
      ((∀ n : ℕ, Measurable[ℱ n] (c n)) ∧
        (∀ n : ℕ, ∀ᵐ ω ∂P₁, P₁⁻[logExcessNeg E c n | ℱ n] ω < ⊤) ∧
        (∀ n : ℕ, P₁⁻[logExcessNeg E c n | ℱ n] ≤ᵐ[P₁] P₁⁻[logExcessPos E c n | ℱ n])) := by
  rfl

/-- Characterization of `IsDriftCertificate`. -/
@[simp]
theorem isDriftCertificate_iff {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} :
    IsDriftCertificate E c ℱ P₁ ↔
      (∀ n : ℕ, Measurable[ℱ n] (c n)) ∧
        (∀ n : ℕ, ∀ᵐ ω ∂P₁, P₁⁻[logExcessNeg E c n | ℱ n] ω < ⊤) ∧
        (∀ n : ℕ, P₁⁻[logExcessNeg E c n | ℱ n] ≤ᵐ[P₁] P₁⁻[logExcessPos E c n | ℱ n]) := by
  rfl

/-- Predictability of `c n` extracted from `IsDriftCertificate`. -/
theorem IsDriftCertificate.measurable_pred {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (hc : IsDriftCertificate E c ℱ P₁) (n : ℕ) :
    Measurable[ℱ n] (c n) :=
  hc.1 n

/-- A drift certificate forces `E n > 0` `P₁`-a.s. for every `n`. -/
theorem IsDriftCertificate.ae_pos {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} [IsProbabilityMeasure P₁] (hc : IsDriftCertificate E c ℱ P₁)
    (hEmeas : ∀ n, Measurable (E n)) (n : ℕ) :
    ∀ᵐ ω ∂P₁, 0 < E n ω := by
  have hfin := hc.2.1 n
  have hneg_meas : Measurable (logExcessNeg E c n) := by
    have hc_m : Measurable (c n) := (hc.1 n).mono (ℱ.le n) le_rfl
    have hL_m : Measurable (logIncrement E n) := ENNReal.measurable_log.comp (hEmeas n)
    have hsub : Measurable (fun ω ↦ (c n ω : EReal) - logIncrement E n ω) :=
      (measurable_coe_real_ereal.comp hc_m).sub hL_m
    exact measurable_ereal_toENNReal.comp (hsub.max measurable_const)
  have hnull_k : ∀ k : ℕ, P₁ ({ω | P₁⁻[logExcessNeg E c n | ℱ n] ω ≤ k} ∩ {ω | E n ω = 0}) = 0 := by
    intro k
    let A : Set Ω := {ω | P₁⁻[logExcessNeg E c n | ℱ n] ω ≤ k}
    have hA : MeasurableSet[ℱ n] A :=
      (measurable_condLExp (ℱ n) P₁ _) measurableSet_Iic
    have hlt : ∫⁻ ω in A, logExcessNeg E c n ω ∂P₁ < ⊤ := by
      rw [← setLIntegral_condLExp (hm := ℱ.le n) P₁ (logExcessNeg E c n) hA]
      calc
        ∫⁻ ω in A, P₁⁻[logExcessNeg E c n | ℱ n] ω ∂P₁
            ≤ ∫⁻ _ω in A, (k : ℝ≥0∞) ∂P₁ := setLIntegral_mono' (ℱ.le n A hA) fun _ hω ↦ hω
        _ = (k : ℝ≥0∞) * P₁ A := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) (measure_lt_top P₁ A)
    have hae : ∀ᵐ ω ∂P₁.restrict A, logExcessNeg E c n ω < ⊤ := ae_lt_top hneg_meas hlt.ne
    have h0 : P₁.restrict A {ω | E n ω = 0} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      simp only [mem_ofPred_eq, not_lt, top_le_iff]
      exact logExcessNeg_of_eq_zero hω
    simpa [Measure.restrict_apply', ℱ.le n A hA, inter_comm] using h0
  have hcov : {ω | E n ω = 0} ⊆
      {ω | ¬ P₁⁻[logExcessNeg E c n | ℱ n] ω < ⊤} ∪
        ⋃ k : ℕ, ({ω | P₁⁻[logExcessNeg E c n | ℱ n] ω ≤ k} ∩ {ω | E n ω = 0}) := by
    intro ω hω
    by_cases h : P₁⁻[logExcessNeg E c n | ℱ n] ω < ⊤
    · right
      obtain ⟨k, hk⟩ := exists_nat_ge (P₁⁻[logExcessNeg E c n | ℱ n] ω).toReal
      refine mem_iUnion.mpr ⟨k, ?_, hω⟩
      rw [mem_ofPred_eq, ← ENNReal.ofReal_toReal h.ne, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hk
    · exact Or.inl h
  have hzero : P₁ {ω | E n ω = 0} = 0 := by
    refine measure_mono_null hcov ?_
    rw [measure_union_null_iff]
    exact ⟨ae_iff.mp hfin, measure_iUnion_null hnull_k⟩
  rw [ae_iff]
  convert hzero using 2
  ext ω
  simp [pos_iff_ne_zero]

private lemma integrable_max_zero {f : Ω → ℝ} {P : Measure Ω} (hf : Integrable f P) :
    Integrable (fun ω ↦ max (f ω) 0) P :=
  hf.pos_part

/-- Constructing a drift certificate from a Bochner conditional expectation bound
`P₁[L_n - c_n | ℱ_n] ≥ 0` `P₁`-a.s. -/
theorem isDriftCertificate_of_condExp_sub_nonneg {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hc_meas : ∀ n : ℕ, Measurable[ℱ n] (c n))
    (hE_pos : ∀ n : ℕ, ∀ᵐ ω ∂P₁, 0 < E n ω)
    (hE_lt : ∀ n : ℕ, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hint : ∀ n : ℕ, Integrable (fun ω ↦ logIncrementReal E n ω - c n ω) P₁)
    (hge : ∀ n : ℕ, 0 ≤ᵐ[P₁] P₁[fun ω ↦ logIncrementReal E n ω - c n ω | ℱ n]) :
    IsDriftCertificate E c ℱ P₁ := by
  refine ⟨hc_meas, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hneg_ae : logExcessNeg E c n =ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal (c n ω - logIncrementReal E n ω) := by
      filter_upwards [hE_pos n, hE_lt n] with ω hpos hlt
      exact logExcessNeg_of_pos_lt_top hpos hlt
    have hneg_int : Integrable (fun ω ↦ max (c n ω - logIncrementReal E n ω) 0) P₁ :=
      integrable_max_zero ((hint n).neg.congr (by filter_upwards with ω; simp))
    have hlt_top : ∫⁻ ω, logExcessNeg E c n ω ∂P₁ ≠ ⊤ := by
      rw [lintegral_congr_ae hneg_ae]
      have hEq : (fun ω ↦ ENNReal.ofReal (c n ω - logIncrementReal E n ω)) =
          fun ω ↦ ENNReal.ofReal (max (c n ω - logIncrementReal E n ω) 0) := by
        ext ω; simp [ENNReal.ofReal_max]
      rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hneg_int
        (ae_of_all _ fun _ ↦ le_max_right _ _)]
      exact ENNReal.ofReal_ne_top
    exact condLExp_lt_top hlt_top
  · have hpos_ae : logExcessPos E c n =ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal (logIncrementReal E n ω - c n ω) := by
      filter_upwards [hE_pos n, hE_lt n] with ω hpos hlt
      exact logExcessPos_of_pos_lt_top hpos hlt
    have hneg_ae : logExcessNeg E c n =ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal (c n ω - logIncrementReal E n ω) := by
      filter_upwards [hE_pos n, hE_lt n] with ω hpos hlt
      exact logExcessNeg_of_pos_lt_top hpos hlt
    have hpos_int : Integrable (fun ω ↦ max (logIncrementReal E n ω - c n ω) 0) P₁ :=
      integrable_max_zero (hint n)
    have hneg_int : Integrable (fun ω ↦ max (c n ω - logIncrementReal E n ω) 0) P₁ :=
      integrable_max_zero ((hint n).neg.congr (by filter_upwards with ω; simp))
    have hle_set : ∀ s, MeasurableSet[ℱ n] s →
        ∫⁻ ω in s, P₁⁻[logExcessNeg E c n | ℱ n] ω ∂P₁ ≤
          ∫⁻ ω in s, P₁⁻[logExcessPos E c n | ℱ n] ω ∂P₁ := by
      intro s hs
      rw [setLIntegral_condLExp (hm := ℱ.le n) P₁ _ hs,
        setLIntegral_condLExp (hm := ℱ.le n) P₁ _ hs,
        lintegral_congr_ae (ae_restrict_of_ae hneg_ae),
        lintegral_congr_ae (ae_restrict_of_ae hpos_ae)]
      have hneg_eq : ∫⁻ ω in s, ENNReal.ofReal (c n ω - logIncrementReal E n ω) ∂P₁ =
          ENNReal.ofReal (∫ ω in s, max (c n ω - logIncrementReal E n ω) 0 ∂P₁) := by
        have hEq : (fun ω ↦ ENNReal.ofReal (c n ω - logIncrementReal E n ω)) =
            fun ω ↦ ENNReal.ofReal (max (c n ω - logIncrementReal E n ω) 0) := by
          ext ω; simp [ENNReal.ofReal_max]
        rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hneg_int.integrableOn
          (ae_of_all _ fun _ ↦ le_max_right _ _)]
      have hpos_eq : ∫⁻ ω in s, ENNReal.ofReal (logIncrementReal E n ω - c n ω) ∂P₁ =
          ENNReal.ofReal (∫ ω in s, max (logIncrementReal E n ω - c n ω) 0 ∂P₁) := by
        have hEq : (fun ω ↦ ENNReal.ofReal (logIncrementReal E n ω - c n ω)) =
            fun ω ↦ ENNReal.ofReal (max (logIncrementReal E n ω - c n ω) 0) := by
          ext ω; simp [ENNReal.ofReal_max]
        rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hpos_int.integrableOn
          (ae_of_all _ fun _ ↦ le_max_right _ _)]
      rw [hneg_eq, hpos_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff : ∀ ω, logIncrementReal E n ω - c n ω =
          max (logIncrementReal E n ω - c n ω) 0 -
            max (c n ω - logIncrementReal E n ω) 0 := fun ω ↦ by
        rcases le_total (c n ω) (logIncrementReal E n ω) with h | h
        · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
        · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
          ring
      have hsub_nn : 0 ≤ ∫ ω in s, (logIncrementReal E n ω - c n ω) ∂P₁ := by
        rw [← setIntegral_condExp (ℱ.le n) (hint n) hs]
        exact setIntegral_nonneg_ae (ℱ.le n s hs) ((hge n).mono fun _ h _ ↦ h)
      have hsub_eq : ∫ ω in s, (logIncrementReal E n ω - c n ω) ∂P₁ =
          (∫ ω in s, max (logIncrementReal E n ω - c n ω) 0 ∂P₁) -
            ∫ ω in s, max (c n ω - logIncrementReal E n ω) 0 ∂P₁ := by
        rw [← integral_sub hpos_int.integrableOn hneg_int.integrableOn]
        exact integral_congr_ae (ae_of_all _ hdiff)
      linarith
    have htrim_le : P₁⁻[logExcessNeg E c n | ℱ n] ≤ᵐ[P₁.trim (ℱ.le n)]
        P₁⁻[logExcessPos E c n | ℱ n] := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := P₁.trim (ℱ.le n))
        (f := P₁⁻[logExcessNeg E c n | ℱ n]) (g := P₁⁻[logExcessPos E c n | ℱ n])
        (measurable_condLExp (ℱ n) P₁ _) (fun s hs _ ↦ ?_)
      rw [setLIntegral_trim (ℱ.le n) (measurable_condLExp (ℱ n) P₁ _) hs,
        setLIntegral_trim (ℱ.le n) (measurable_condLExp (ℱ n) P₁ _) hs]
      exact hle_set s hs
    exact ae_of_ae_trim (ℱ.le n) htrim_le

/-- Extracting the Bochner conditional expectation bound `0 ≤ᵐ[P₁] P₁[L_n - c_n | ℱ_n]` from
`IsDriftCertificate` whenever `L_n - c_n` is `P₁`-integrable and `E_n < ⊤` `P₁`-a.s. -/
theorem IsDriftCertificate.condExp_sub_nonneg {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hc : IsDriftCertificate E c ℱ P₁) (hEmeas : ∀ n, Measurable (E n)) {n : ℕ}
    (hE_lt : ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hint : Integrable (fun ω ↦ logIncrementReal E n ω - c n ω) P₁) :
    0 ≤ᵐ[P₁] P₁[fun ω ↦ logIncrementReal E n ω - c n ω | ℱ n] := by
  have hE_pos := hc.ae_pos hEmeas n
  have hpos_ae : logExcessPos E c n =ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (logIncrementReal E n ω - c n ω) := by
    filter_upwards [hE_pos, hE_lt] with ω hpos hlt
    exact logExcessPos_of_pos_lt_top hpos hlt
  have hneg_ae : logExcessNeg E c n =ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (c n ω - logIncrementReal E n ω) := by
    filter_upwards [hE_pos, hE_lt] with ω hpos hlt
    exact logExcessNeg_of_pos_lt_top hpos hlt
  have hpos_int : Integrable (fun ω ↦ max (logIncrementReal E n ω - c n ω) 0) P₁ :=
    integrable_max_zero hint
  have hneg_int : Integrable (fun ω ↦ max (c n ω - logIncrementReal E n ω) 0) P₁ :=
    integrable_max_zero (hint.neg.congr (by filter_upwards with ω; simp))
  have hce_int_trim : Integrable (P₁[fun ω ↦ logIncrementReal E n ω - c n ω | ℱ n])
      (P₁.trim (ℱ.le n)) :=
    (integrable_condExp (m := ℱ n) (μ := P₁)).trim (ℱ.le n) stronglyMeasurable_condExp
  refine ae_of_ae_trim (ℱ.le n) (ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    (μ := P₁.trim (ℱ.le n)) (f := P₁[fun ω ↦ logIncrementReal E n ω - c n ω | ℱ n])
    (fun s _ _ ↦ hce_int_trim.integrableOn) (fun s hs _ ↦ ?_))
  rw [← setIntegral_trim (ℱ.le n) stronglyMeasurable_condExp hs,
    setIntegral_condExp (ℱ.le n) hint hs]
  have hle : ∫⁻ ω in s, logExcessNeg E c n ω ∂P₁ ≤ ∫⁻ ω in s, logExcessPos E c n ω ∂P₁ := by
    rw [← setLIntegral_condLExp (hm := ℱ.le n) P₁ (logExcessNeg E c n) hs,
      ← setLIntegral_condLExp (hm := ℱ.le n) P₁ (logExcessPos E c n) hs]
    exact setLIntegral_mono_ae' (ℱ.le n s hs) ((hc.2.2 n).mono fun _ h _ ↦ h)
  rw [lintegral_congr_ae (ae_restrict_of_ae hneg_ae),
    lintegral_congr_ae (ae_restrict_of_ae hpos_ae)] at hle
  have hneg_eq : ∫⁻ ω in s, ENNReal.ofReal (c n ω - logIncrementReal E n ω) ∂P₁ =
      ENNReal.ofReal (∫ ω in s, max (c n ω - logIncrementReal E n ω) 0 ∂P₁) := by
    have hEq : (fun ω ↦ ENNReal.ofReal (c n ω - logIncrementReal E n ω)) =
        fun ω ↦ ENNReal.ofReal (max (c n ω - logIncrementReal E n ω) 0) := by
      ext ω; simp [ENNReal.ofReal_max]
    rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hneg_int.integrableOn
      (ae_of_all _ fun _ ↦ le_max_right _ _)]
  have hpos_eq : ∫⁻ ω in s, ENNReal.ofReal (logIncrementReal E n ω - c n ω) ∂P₁ =
      ENNReal.ofReal (∫ ω in s, max (logIncrementReal E n ω - c n ω) 0 ∂P₁) := by
    have hEq : (fun ω ↦ ENNReal.ofReal (logIncrementReal E n ω - c n ω)) =
        fun ω ↦ ENNReal.ofReal (max (logIncrementReal E n ω - c n ω) 0) := by
      ext ω; simp [ENNReal.ofReal_max]
    rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hpos_int.integrableOn
      (ae_of_all _ fun _ ↦ le_max_right _ _)]
  rw [hneg_eq, hpos_eq] at hle
  have hreal : ∫ ω in s, max (c n ω - logIncrementReal E n ω) 0 ∂P₁ ≤
      ∫ ω in s, max (logIncrementReal E n ω - c n ω) 0 ∂P₁ :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ le_max_right _ _)).mp hle
  have hdiff : ∀ ω, logIncrementReal E n ω - c n ω =
      max (logIncrementReal E n ω - c n ω) 0 -
        max (c n ω - logIncrementReal E n ω) 0 := fun ω ↦ by
    rcases le_total (c n ω) (logIncrementReal E n ω) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  have hsub_eq : ∫ ω in s, (logIncrementReal E n ω - c n ω) ∂P₁ =
      (∫ ω in s, max (logIncrementReal E n ω - c n ω) 0 ∂P₁) -
        ∫ ω in s, max (c n ω - logIncrementReal E n ω) 0 ∂P₁ := by
    rw [← integral_sub hpos_int.integrableOn hneg_int.integrableOn]
    exact integral_congr_ae (ae_of_all _ hdiff)
  linarith

/-- Extracting `P₁[c_n - L_n | ℱ_n] ≤ᵐ[P₁] 0` from `IsDriftCertificate`. -/
theorem IsDriftCertificate.condExp_deficit_nonpos {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hc : IsDriftCertificate E c ℱ P₁) (hEmeas : ∀ n, Measurable (E n)) {n : ℕ}
    (hE_lt : ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hint : Integrable (fun ω ↦ c n ω - logIncrementReal E n ω) P₁) :
    P₁[fun ω ↦ c n ω - logIncrementReal E n ω | ℱ n] ≤ᵐ[P₁] 0 := by
  have hint' : Integrable (fun ω ↦ logIncrementReal E n ω - c n ω) P₁ :=
    hint.neg.congr (by filter_upwards with ω; simp)
  have hnn := hc.condExp_sub_nonneg hEmeas hE_lt hint'
  have hneg : P₁[-(fun ω ↦ logIncrementReal E n ω - c n ω) | ℱ n] =ᵐ[P₁]
      -P₁[fun ω ↦ logIncrementReal E n ω - c n ω | ℱ n] :=
    condExp_neg (fun ω ↦ logIncrementReal E n ω - c n ω) (ℱ n)
  have h1 : (fun ω' ↦ c n ω' - logIncrementReal E n ω') =
      -(fun ω' ↦ logIncrementReal E n ω' - c n ω') := by ext ω'; simp
  rw [h1]
  filter_upwards [hnn, hneg] with ω hω hEq
  simpa [hEq] using neg_nonpos.mpr hω

/-- Anchored conditional moment generating function `E_{P₁}[exp(s c_n) E_n^{-s} | ℱ_n]` in
`[0, ∞]`. -/
noncomputable def anchoredCondMGF (P₁ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * c n ω')) * E n ω' ^ (-s) | ℱ n] ω

/-- Definitional unfolding of `anchoredCondMGF`. -/
theorem anchoredCondMGF_def (P₁ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    anchoredCondMGF P₁ ℱ E c n s ω =
      P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * c n ω')) * E n ω' ^ (-s) | ℱ n] ω := by
  rfl

/-- At `s = 0`, `anchoredCondMGF` equals `1`. -/
@[simp]
theorem anchoredCondMGF_zero (P₁ : Measure Ω) [IsProbabilityMeasure P₁] (ℱ : Filtration ℕ mΩ)
    (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (n : ℕ) :
    anchoredCondMGF P₁ ℱ E c n 0 = 1 := by
  ext ω
  rw [anchoredCondMGF_def]
  have hfun : (fun ω' ↦ ENNReal.ofReal (Real.exp (0 * c n ω')) * E n ω' ^ (-(0 : ℝ))) = 1 := by
    ext ω'; simp
  rw [hfun, condLExp_one (hm := ℱ.le n) P₁]

/-- Anchored conditional cumulant generating function `φ_n(s) = log E_{P₁}[e^{-s(L_n - c_n)} | ℱ_n]`
(`eq:cgf`), valued in `[-∞, +∞]`. -/
noncomputable def anchoredCondCGF (P₁ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) : EReal :=
  ENNReal.log (anchoredCondMGF P₁ ℱ E c n s ω)

/-- Definitional unfolding of `anchoredCondCGF`. -/
theorem anchoredCondCGF_def (P₁ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    anchoredCondCGF P₁ ℱ E c n s ω = ENNReal.log (anchoredCondMGF P₁ ℱ E c n s ω) := by
  rfl

/-- At `s = 0`, `anchoredCondCGF` equals `0`. -/
@[simp]
theorem anchoredCondCGF_zero (P₁ : Measure Ω) [IsProbabilityMeasure P₁] (ℱ : Filtration ℕ mΩ)
    (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (n : ℕ) :
    anchoredCondCGF P₁ ℱ E c n 0 = 0 := by
  ext ω
  simp [anchoredCondCGF_def]

/-- Pulling the `ℱ n`-measurable factor `exp (s * c n)` out of `anchoredCondMGF`. -/
theorem anchoredCondMGF_ae_eq_mul_condLExp (P₁ : Measure Ω) [IsProbabilityMeasure P₁]
    {ℱ : Filtration ℕ mΩ} {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {n : ℕ}
    (hc : Measurable[ℱ n] (c n)) (hE : Measurable (E n)) (s : ℝ) :
    anchoredCondMGF P₁ ℱ E c n s =ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * P₁⁻[fun ω' ↦ E n ω' ^ (-s) | ℱ n] ω := by
  have hG : Measurable[ℱ n] (fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hc))
  have hX : AEMeasurable (fun ω ↦ E n ω ^ (-s)) P₁ :=
    (hE.pow_const (-s)).aemeasurable
  exact TauCeti.MeasureTheory.condLExp_mul_of_measurable_left (ℱ.le n) hG hX

/-- **Predictable majorant** (`def:main`(b)): `ψ_n : [0, s_max) × Ω → [0, ∞]` with `ψ_n(s)`
`ℱ_n`-measurable, `ψ_n(0) = 0`, and `φ_n(s) ≤ ψ_n(s)` `P₁`-a.s. for every `n` and
`s ∈ [0, s_max)`. -/
def IsMajorant (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (sMax : ℝ≥0∞)
    (ψ : ℕ → ℝ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) : Prop :=
  0 < sMax ∧
    (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax → Measurable[ℱ n] (ψ n s)) ∧
    (∀ n : ℕ, ∀ ω : Ω, ψ n 0 ω = 0) ∧
    (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
      ∀ᵐ ω ∂P₁, anchoredCondCGF P₁ ℱ E c n s ω ≤ (ψ n s ω : EReal))

/-- Definitional unfolding of `IsMajorant`. -/
theorem isMajorant_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (sMax : ℝ≥0∞)
    (ψ : ℕ → ℝ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) :
    IsMajorant E c sMax ψ ℱ P₁ =
      (0 < sMax ∧
        (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax → Measurable[ℱ n] (ψ n s)) ∧
        (∀ n : ℕ, ∀ ω : Ω, ψ n 0 ω = 0) ∧
        (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
          ∀ᵐ ω ∂P₁, anchoredCondCGF P₁ ℱ E c n s ω ≤ (ψ n s ω : EReal))) := by
  rfl

/-- Characterization of `IsMajorant`. -/
@[simp]
theorem isMajorant_iff {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} :
    IsMajorant E c sMax ψ ℱ P₁ ↔
      0 < sMax ∧
        (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax → Measurable[ℱ n] (ψ n s)) ∧
        (∀ n : ℕ, ∀ ω : Ω, ψ n 0 ω = 0) ∧
        (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
          ∀ᵐ ω ∂P₁, anchoredCondCGF P₁ ℱ E c n s ω ≤ (ψ n s ω : EReal)) := by
  rfl

/-- Equivalent exponential form of the majorant inequality:
`anchoredCondMGF ≤ EReal.exp (ψ n s ω : EReal)`. -/
theorem IsMajorant.anchoredCondMGF_le {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω}
    (hψ : IsMajorant E c sMax ψ ℱ P₁) (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s)
    (hsMax : ENNReal.ofReal s < sMax) :
    ∀ᵐ ω ∂P₁, anchoredCondMGF P₁ ℱ E c n s ω ≤ EReal.exp (ψ n s ω : EReal) := by
  filter_upwards [hψ.2.2.2 n s hs0 hsMax] with ω hω
  rw [anchoredCondCGF_def] at hω
  have h := EReal.expOrderIso.monotone hω
  simpa [EReal.expOrderIso_apply, ENNReal.exp_log] using h

/-- Constructing a majorant from the exponential conditional MGF bound. -/
theorem isMajorant_of_anchoredCondMGF_le {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω}
    (hsMax : 0 < sMax)
    (hmeas : ∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax → Measurable[ℱ n] (ψ n s))
    (hzero : ∀ n : ℕ, ∀ ω : Ω, ψ n 0 ω = 0)
    (hbound : ∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
      ∀ᵐ ω ∂P₁, anchoredCondMGF P₁ ℱ E c n s ω ≤ EReal.exp (ψ n s ω : EReal)) :
    IsMajorant E c sMax ψ ℱ P₁ := by
  refine ⟨hsMax, hmeas, hzero, fun n s hs0 hs ↦ ?_⟩
  filter_upwards [hbound n s hs0 hs] with ω hω
  rw [anchoredCondCGF_def]
  have h := ENNReal.logOrderIso.monotone hω
  simpa [ENNReal.logOrderIso_apply, EReal.log_exp] using h

/-- **Deterministic aggregate** (`def:main`(c)): deterministic `(C_t, Ψ^{(t)})` dominating
`∑_{k < t} c_k` from below and `∑_{k < t} ψ_k(s)` from above `P₁`-a.s. -/
def IsAggregate (c : ℕ → Ω → ℝ) (sMax : ℝ≥0∞) (ψ : ℕ → ℝ → Ω → ℝ≥0∞)
    (C : ℕ → ℝ) (Ψ : ℕ → ℝ → ℝ≥0∞) (P₁ : Measure Ω) : Prop :=
  C 0 = 0 ∧ (∀ s : ℝ, Ψ 0 s = 0) ∧ (∀ t : ℕ, Ψ t 0 = 0) ∧
    (∀ t : ℕ, ∀ᵐ ω ∂P₁, C t ≤ ∑ k ∈ Finset.range t, c k ω) ∧
    (∀ t : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
      ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, ψ k s ω ≤ Ψ t s)

/-- Definitional unfolding of `IsAggregate`. -/
theorem isAggregate_def (c : ℕ → Ω → ℝ) (sMax : ℝ≥0∞) (ψ : ℕ → ℝ → Ω → ℝ≥0∞)
    (C : ℕ → ℝ) (Ψ : ℕ → ℝ → ℝ≥0∞) (P₁ : Measure Ω) :
    IsAggregate c sMax ψ C Ψ P₁ =
      (C 0 = 0 ∧ (∀ s : ℝ, Ψ 0 s = 0) ∧ (∀ t : ℕ, Ψ t 0 = 0) ∧
        (∀ t : ℕ, ∀ᵐ ω ∂P₁, C t ≤ ∑ k ∈ Finset.range t, c k ω) ∧
        (∀ t : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
          ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, ψ k s ω ≤ Ψ t s)) := by
  rfl

/-- Characterization of `IsAggregate`. -/
@[simp]
theorem isAggregate_iff {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞} {ψ : ℕ → ℝ → Ω → ℝ≥0∞}
    {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞} {P₁ : Measure Ω} :
    IsAggregate c sMax ψ C Ψ P₁ ↔
      C 0 = 0 ∧ (∀ s : ℝ, Ψ 0 s = 0) ∧ (∀ t : ℕ, Ψ t 0 = 0) ∧
        (∀ t : ℕ, ∀ᵐ ω ∂P₁, C t ≤ ∑ k ∈ Finset.range t, c k ω) ∧
        (∀ t : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
          ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, ψ k s ω ≤ Ψ t s) := by
  rfl

/-- **Combined aggregate** (`rem:onlyaggregate`, `eq:combined`): deterministic `(C_t, Ψ^{(t)})`
satisfying the combined inequality
`exp(s C_t) * exp(∑_{k < t} ψ_k(s)) ≤ exp(s ∑_{k < t} c_k) * exp(Ψ^{(t)}(s))` `P₁`-a.s. -/
def IsCombinedAggregate (c : ℕ → Ω → ℝ) (sMax : ℝ≥0∞) (ψ : ℕ → ℝ → Ω → ℝ≥0∞)
    (C : ℕ → ℝ) (Ψ : ℕ → ℝ → ℝ≥0∞) (P₁ : Measure Ω) : Prop :=
  C 0 = 0 ∧ (∀ s : ℝ, Ψ 0 s = 0) ∧ (∀ t : ℕ, Ψ t 0 = 0) ∧
    (∀ t : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
      ∀ᵐ ω ∂P₁,
        ENNReal.ofReal (Real.exp (s * C t)) *
            EReal.exp ((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal) ≤
          ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
            EReal.exp (Ψ t s : EReal))

/-- Definitional unfolding of `IsCombinedAggregate`. -/
theorem isCombinedAggregate_def (c : ℕ → Ω → ℝ) (sMax : ℝ≥0∞) (ψ : ℕ → ℝ → Ω → ℝ≥0∞)
    (C : ℕ → ℝ) (Ψ : ℕ → ℝ → ℝ≥0∞) (P₁ : Measure Ω) :
    IsCombinedAggregate c sMax ψ C Ψ P₁ =
      (C 0 = 0 ∧ (∀ s : ℝ, Ψ 0 s = 0) ∧ (∀ t : ℕ, Ψ t 0 = 0) ∧
        (∀ t : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
          ∀ᵐ ω ∂P₁,
            ENNReal.ofReal (Real.exp (s * C t)) *
                EReal.exp ((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal) ≤
              ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
                EReal.exp (Ψ t s : EReal))) := by
  rfl

/-- Characterization of `IsCombinedAggregate`. -/
@[simp]
theorem isCombinedAggregate_iff {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞} {ψ : ℕ → ℝ → Ω → ℝ≥0∞}
    {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞} {P₁ : Measure Ω} :
    IsCombinedAggregate c sMax ψ C Ψ P₁ ↔
      C 0 = 0 ∧ (∀ s : ℝ, Ψ 0 s = 0) ∧ (∀ t : ℕ, Ψ t 0 = 0) ∧
        (∀ t : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
          ∀ᵐ ω ∂P₁,
            ENNReal.ofReal (Real.exp (s * C t)) *
                EReal.exp ((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal) ≤
              ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
                EReal.exp (Ψ t s : EReal)) := by
  rfl

/-- Every separated aggregate (`IsAggregate`) is a combined aggregate (`IsCombinedAggregate`). -/
theorem IsAggregate.isCombinedAggregate {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {C : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ≥0∞} {P₁ : Measure Ω}
    (h : IsAggregate c sMax ψ C Ψ P₁) : IsCombinedAggregate c sMax ψ C Ψ P₁ := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun t s hs0 hsMax ↦ ?_⟩
  filter_upwards [h.2.2.2.1 t, h.2.2.2.2 t s hs0 hsMax] with ω hC hΨ
  refine mul_le_mul' ?_ ?_
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC hs0))
  · exact EReal.expOrderIso.monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hΨ)

/-- Deterministic deviation `Δ_t = (C_t - log(1 / α))_+` (`def:rate`). -/
noncomputable def deviation (C : ℕ → ℝ) (α : ℝ) (t : ℕ) : ℝ :=
  max (C t - Real.log (1 / α)) 0

/-- Definitional unfolding of `deviation`. -/
theorem deviation_def (C : ℕ → ℝ) (α : ℝ) (t : ℕ) :
    deviation C α t = max (C t - Real.log (1 / α)) 0 := by
  rfl

/-- `deviation` is always nonnegative. -/
theorem deviation_nonneg (C : ℕ → ℝ) (α : ℝ) (t : ℕ) : 0 ≤ deviation C α t :=
  le_max_right _ _

/-- One-sided Legendre rate function `Ψ^⋆(x) = sup_{s ∈ [0, sMax), Ψ(s) < ∞} (s x - Ψ(s))` in
`[0, ∞]` (`def:rate`). -/
noncomputable def rateFun (sMax : ℝ≥0∞) (Ψ : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s ∧ ENNReal.ofReal s < sMax ∧ Ψ s ≠ ⊤),
    ENNReal.ofReal (s * x - (Ψ s).toReal)

/-- Definitional unfolding of `rateFun`. -/
theorem rateFun_def (sMax : ℝ≥0∞) (Ψ : ℝ → ℝ≥0∞) (x : ℝ) :
    rateFun sMax Ψ x =
      ⨆ (s : ℝ) (_ : 0 ≤ s ∧ ENNReal.ofReal s < sMax ∧ Ψ s ≠ ⊤),
        ENNReal.ofReal (s * x - (Ψ s).toReal) := by
  rfl

/-- Evaluating the supremand at any admissible `s` lower-bounds `rateFun`. -/
theorem le_rateFun {sMax : ℝ≥0∞} {Ψ : ℝ → ℝ≥0∞} {x s : ℝ} (hs0 : 0 ≤ s)
    (hsMax : ENNReal.ofReal s < sMax) (hfin : Ψ s ≠ ⊤) :
    ENNReal.ofReal (s * x - (Ψ s).toReal) ≤ rateFun sMax Ψ x :=
  le_iSup₂_of_le s ⟨hs0, hsMax, hfin⟩ le_rfl

/-- Upper-bounding `rateFun` by checking every admissible `s`. -/
theorem rateFun_le {sMax : ℝ≥0∞} {Ψ : ℝ → ℝ≥0∞} {x : ℝ} {r : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax → Ψ s ≠ ⊤ →
      ENNReal.ofReal (s * x - (Ψ s).toReal) ≤ r) :
    rateFun sMax Ψ x ≤ r :=
  iSup₂_le fun s ⟨hs0, hsMax, hfin⟩ ↦ h s hs0 hsMax hfin

/-- At `x = 0`, `rateFun sMax Ψ 0 = 0` for any `Ψ : ℝ → ℝ≥0∞`. -/
@[simp]
theorem rateFun_zero (sMax : ℝ≥0∞) (Ψ : ℝ → ℝ≥0∞) : rateFun sMax Ψ 0 = 0 := by
  refine le_antisymm (rateFun_le fun s _ _ _ ↦ ?_) (zero_le (α := ℝ≥0∞))
  simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)]

/-- `rateFun` is antitone in the majorant `Ψ`. -/
theorem rateFun_anti_majorant {sMax : ℝ≥0∞} {Ψ₁ Ψ₂ : ℝ → ℝ≥0∞}
    (hle : ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax → Ψ₁ s ≤ Ψ₂ s) (x : ℝ) :
    rateFun sMax Ψ₂ x ≤ rateFun sMax Ψ₁ x := by
  refine rateFun_le fun s hs0 hsMax hfin2 ↦ ?_
  have h12 := hle s hs0 hsMax
  have hfin1 : Ψ₁ s ≠ ⊤ := (lt_of_le_of_lt h12 (lt_top_iff_ne_top.mpr hfin2)).ne
  refine le_trans ?_ (le_rateFun hs0 hsMax hfin1)
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (ENNReal.toReal_mono hfin2 h12) _)

/-- `rateFun` is monotone in `x`. -/
theorem rateFun_mono (sMax : ℝ≥0∞) (Ψ : ℝ → ℝ≥0∞) : Monotone (rateFun sMax Ψ) := by
  intro x y hxy
  refine rateFun_le fun s hs0 hsMax hfin ↦ ?_
  exact le_trans (ENNReal.ofReal_le_ofReal
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hxy hs0) _)) (le_rateFun hs0 hsMax hfin)

/-- Real-valued exponential rate bound `exp (-r)` for `r : ℝ≥0∞`, evaluating to `0` at `r = ⊤`. -/
noncomputable def expNegRate (r : ℝ≥0∞) : ℝ :=
  (EReal.exp (-(r : EReal))).toReal

/-- Definitional unfolding of `expNegRate`. -/
theorem expNegRate_def (r : ℝ≥0∞) : expNegRate r = (EReal.exp (-(r : EReal))).toReal := by
  rfl

/-- `expNegRate 0 = 1`. -/
@[simp, grind =]
theorem expNegRate_zero : expNegRate 0 = 1 := by
  simp [expNegRate_def]

/-- `expNegRate ⊤ = 0`, implementing `e^{-∞} = 0`. -/
@[simp, grind =]
theorem expNegRate_top : expNegRate ⊤ = 0 := by
  simp [expNegRate_def]

/-- For `r ≥ 0`, `expNegRate (ENNReal.ofReal r) = Real.exp (-r)`. -/
@[simp]
theorem expNegRate_ofReal {r : ℝ} (hr : 0 ≤ r) :
    expNegRate (ENNReal.ofReal r) = Real.exp (-r) := by
  rw [expNegRate_def, EReal.coe_ennreal_ofReal, max_eq_left hr, ← EReal.coe_neg, EReal.exp_coe,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- `expNegRate` is always nonnegative. -/
theorem expNegRate_nonneg (r : ℝ≥0∞) : 0 ≤ expNegRate r :=
  ENNReal.toReal_nonneg

/-- `expNegRate` is antitone on `ℝ≥0∞`. -/
theorem expNegRate_antitone : Antitone expNegRate := by
  intro a b hab
  rw [expNegRate_def, expNegRate_def]
  have hle : EReal.exp (-(b : EReal)) ≤ EReal.exp (-(a : EReal)) :=
    EReal.expOrderIso.monotone
      (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab))
  have hne : EReal.exp (-(a : EReal)) ≠ ⊤ := by
    have h1 : EReal.exp (-(a : EReal)) ≤ 1 := by
      simpa using EReal.expOrderIso.monotone
        (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (zero_le (α := ℝ≥0∞))))
    exact (lt_of_le_of_lt h1 ENNReal.one_lt_top).ne
  exact ENNReal.toReal_mono hne hle

/-- `expNegRate r ≤ 1` for every `r : ℝ≥0∞`. -/
theorem expNegRate_le_one (r : ℝ≥0∞) : expNegRate r ≤ 1 := by
  simpa using expNegRate_antitone (zero_le (α := ℝ≥0∞) : (0 : ℝ≥0∞) ≤ r)

end Ingredients

end Papers.arxiv_2609_27766
