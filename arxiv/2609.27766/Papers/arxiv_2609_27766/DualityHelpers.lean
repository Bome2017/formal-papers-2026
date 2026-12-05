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

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability

import PaperLib.InformationTheory.KullbackLeibler.SubSigma
import PaperLib.Probability.LargeDeviations.GibbsConditioning
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Foundations for Variational Duality and Tilted Laws

This module provides the definitions, basic bridges, tilted-family calculus, weak duality,
right-limit asymptotics at `0⁺`, and lower-tail rate estimates supporting Section 3.4 and
Appendix A.4 (`prp:duality`, `rem:steep`) of Patrick Forré, *Type-II Error Bounds for Test
Supermartingales from Lower-Tail Hypotheses* (`arXiv:2609.27766v1`).

## Main declarations

* `Papers.«arxiv-2609.27766».logVal`, `Papers.«arxiv-2609.27766».extExpectation`,
  `Papers.«arxiv-2609.27766».dualityAdmissibleSet`, `Papers.«arxiv-2609.27766».infoProjection`,
  `Papers.«arxiv-2609.27766».negLogMGF`, `Papers.«arxiv-2609.27766».dualityDual`,
  `Papers.«arxiv-2609.27766».dualitySMax`, `Papers.«arxiv-2609.27766».tiltedLaw`,
  `Papers.«arxiv-2609.27766».tiltedMean`, `Papers.«arxiv-2609.27766».essInfLog`.
* `Papers.«arxiv-2609.27766».dualityDual_le_infoProjection` (Step 1: weak duality).
* `Papers.«arxiv-2609.27766».klDiv_tiltedLaw_eq`,
  `Papers.«arxiv-2609.27766».hasDerivAt_negLogMGF_toReal`,
  `Papers.«arxiv-2609.27766».continuousOn_tiltedMean_toReal`,
  `Papers.«arxiv-2609.27766».antitoneOn_tiltedMean_toReal` (Step 2: tilted family).
* `Papers.«arxiv-2609.27766».duality_of_tiltedMean_eq` (Step 3: tilt equation solvability).
* `Papers.«arxiv-2609.27766».tendsto_negLogMGF_zero_right`,
  `Papers.«arxiv-2609.27766».tendsto_tiltedMean_zero_right`,
  `Papers.«arxiv-2609.27766».exists_tail_ge_of_negLogMGF_eq_top` (`eq:tailrate`).
* `Papers.«arxiv-2609.27766».duality_of_le_mean` (`prp:duality`(a)),
  `Papers.«arxiv-2609.27766».duality_of_lt_essInfLog` (`prp:duality`(b)),
  `Papers.«arxiv-2609.27766».duality_of_eq_essInfLog` (`prp:duality`(c)).

## Source correspondence

* `t2tsmg-ladder-arxiv-v1.tex` (`arXiv:2609.27766v1`):
  `\label{prp:duality}`, `\label{eq:dv-step}`, `\label{eq:tiltKL}`, `\label{eq:tailrate}`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Core definitions for variational duality (`prp:duality`) -/

section Defs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Real-valued logarithm `(log E).toReal` of a `[0, ∞]`-valued random variable `E`. -/
noncomputable def logVal (E : Ω → ℝ≥0∞) (ω : Ω) : ℝ :=
  (ENNReal.log (E ω)).toReal

/-- Definitional unfolding of `logVal`. -/
theorem logVal_def (E : Ω → ℝ≥0∞) (ω : Ω) :
    logVal E ω = (ENNReal.log (E ω)).toReal := by
  rfl

/-- Measurability of `logVal E` from measurability of `E`. -/
theorem measurable_logVal {E : Ω → ℝ≥0∞} (hE : Measurable E) : Measurable (logVal E) :=
  measurable_ereal_toReal.comp (ENNReal.measurable_log.comp hE)

/-- Extended expectation `∫⁻ X⁺ dμ - ∫⁻ X⁻ dμ` in `EReal`, agreeing with `(∫ X dμ : EReal)` for
integrable functions and taking values `⊤` (resp. `⊥`) when only the positive (resp. negative)
part has infinite lintegral. -/
noncomputable def extExpectation (μ : Measure Ω) (X : Ω → ℝ) : EReal :=
  (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ : EReal) - (∫⁻ ω, ENNReal.ofReal (-X ω) ∂μ : EReal)

/-- Definitional unfolding of `extExpectation`. -/
theorem extExpectation_def (μ : Measure Ω) (X : Ω → ℝ) :
    extExpectation μ X =
      (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ : EReal) - (∫⁻ ω, ENNReal.ofReal (-X ω) ∂μ : EReal) := by
  rfl

/-- Half-space admissible set `𝒜_c = {Q ≪ P₁ | E_Q[log E] ≤ c}` of probability measures with
well-defined extended expectation `E_Q[log E] ∈ [-∞, c]`. -/
def dualityAdmissibleSet (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (c : ℝ) : Set (Measure Ω) :=
  {Q | IsProbabilityMeasure Q ∧ Q ≪ P₁ ∧
    ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂Q < ⊤ ∧
    extExpectation Q (logVal E) ≤ (c : EReal)}

/-- Definitional unfolding of `dualityAdmissibleSet`. -/
theorem dualityAdmissibleSet_def (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (c : ℝ) :
    dualityAdmissibleSet P₁ E c =
      {Q | IsProbabilityMeasure Q ∧ Q ≪ P₁ ∧
        ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂Q < ⊤ ∧
        extExpectation Q (logVal E) ≤ (c : EReal)} := by
  rfl

/-- Membership characterization for `dualityAdmissibleSet`. -/
@[simp]
theorem mem_dualityAdmissibleSet_iff {P₁ : Measure Ω} {E : Ω → ℝ≥0∞} {c : ℝ} {Q : Measure Ω} :
    Q ∈ dualityAdmissibleSet P₁ E c ↔
      IsProbabilityMeasure Q ∧ Q ≪ P₁ ∧
        ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂Q < ⊤ ∧
        extExpectation Q (logVal E) ≤ (c : EReal) := by
  rfl

/-- Constrained information projection `𝒟(c) = inf_{Q ∈ 𝒜_c} KL(Q ‖ P₁)` in `ℝ≥0∞`
(with `inf ∅ = ⊤`). -/
noncomputable def infoProjection (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (c : ℝ) : ℝ≥0∞ :=
  ⨅ Q ∈ dualityAdmissibleSet P₁ E c, klDiv Q P₁

/-- Definitional unfolding of `infoProjection`. -/
theorem infoProjection_def (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (c : ℝ) :
    infoProjection P₁ E c = ⨅ Q ∈ dualityAdmissibleSet P₁ E c, klDiv Q P₁ := by
  rfl

/-- Negative-tilt cumulant generating function `Λ(s) = log E_{P₁}[E^{-s}] ∈ [-∞, +∞]`. -/
noncomputable def negLogMGF (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (s : ℝ) : EReal :=
  ENNReal.log (∫⁻ ω, E ω ^ (-s) ∂P₁)

/-- Definitional unfolding of `negLogMGF`. -/
theorem negLogMGF_def (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (s : ℝ) :
    negLogMGF P₁ E s = ENNReal.log (∫⁻ ω, E ω ^ (-s) ∂P₁) := by
  rfl

/-- At `s = 0`, `Λ(0) = 0` under any probability measure `P₁`. -/
@[simp]
theorem negLogMGF_zero (P₁ : Measure Ω) [IsProbabilityMeasure P₁] (E : Ω → ℝ≥0∞) :
    negLogMGF P₁ E 0 = 0 := by
  simp [negLogMGF_def]

/-- Dual Legendre supremum `𝒥(c) = sup_{s ≥ 0} {-s c - Λ(s)}` in `ℝ≥0∞`. -/
noncomputable def dualityDual (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (c : ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s ∧ negLogMGF P₁ E s ≠ ⊤),
    ENNReal.ofReal (-s * c - (negLogMGF P₁ E s).toReal)

/-- Definitional unfolding of `dualityDual`. -/
theorem dualityDual_def (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (c : ℝ) :
    dualityDual P₁ E c =
      ⨆ (s : ℝ) (_ : 0 ≤ s ∧ negLogMGF P₁ E s ≠ ⊤),
        ENNReal.ofReal (-s * c - (negLogMGF P₁ E s).toReal) := by
  rfl

/-- Maximal finite tilt `s_max = sup {s ≥ 0 | Λ(s) < ∞}` in `ℝ≥0∞`. -/
noncomputable def dualitySMax (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s ∧ negLogMGF P₁ E s ≠ ⊤), ENNReal.ofReal s

/-- Definitional unfolding of `dualitySMax`. -/
theorem dualitySMax_def (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) :
    dualitySMax P₁ E =
      ⨆ (s : ℝ) (_ : 0 ≤ s ∧ negLogMGF P₁ E s ≠ ⊤), ENNReal.ofReal s := by
  rfl

/-- Exponentially tilted law `dQ_s = E^{-s} e^{-Λ(s)} dP₁`, expressed via `Measure.tilted`. -/
noncomputable def tiltedLaw (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (s : ℝ) : Measure Ω :=
  P₁.tilted (fun ω ↦ -s * logVal E ω)

/-- Definitional unfolding of `tiltedLaw`. -/
theorem tiltedLaw_def (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (s : ℝ) :
    tiltedLaw P₁ E s = P₁.tilted (fun ω ↦ -s * logVal E ω) := by
  rfl

/-- At `s = 0`, the tilted law equals `P₁`. -/
@[simp]
theorem tiltedLaw_zero (P₁ : Measure Ω) [IsProbabilityMeasure P₁] (E : Ω → ℝ≥0∞) :
    tiltedLaw P₁ E 0 = P₁ := by
  simp [tiltedLaw_def]

/-- Tilted extended mean `m(s) = E_{Q_s}[log E]` in `EReal`. -/
noncomputable def tiltedMean (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (s : ℝ) : EReal :=
  extExpectation (tiltedLaw P₁ E s) (logVal E)

/-- Definitional unfolding of `tiltedMean`. -/
theorem tiltedMean_def (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) (s : ℝ) :
    tiltedMean P₁ E s = extExpectation (tiltedLaw P₁ E s) (logVal E) := by
  rfl

/-- At `s = 0`, `tiltedMean P₁ E 0` equals the `P₁`-extended expectation of `logVal E`. -/
@[simp]
theorem tiltedMean_zero (P₁ : Measure Ω) [IsProbabilityMeasure P₁] (E : Ω → ℝ≥0∞) :
    tiltedMean P₁ E 0 = extExpectation P₁ (logVal E) := by
  rw [tiltedMean_def, tiltedLaw_zero]

/-- Essential infimum `x₀ = P₁-ess inf (log E)` in `EReal`. -/
noncomputable def essInfLog (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) : EReal :=
  essInf (fun ω ↦ ENNReal.log (E ω)) P₁

/-- Definitional unfolding of `essInfLog`. -/
theorem essInfLog_def (P₁ : Measure Ω) (E : Ω → ℝ≥0∞) :
    essInfLog P₁ E = essInf (fun ω ↦ ENNReal.log (E ω)) P₁ := by
  rfl

end Defs

/-! ### Helper bridges for `logVal`, `extExpectation`, `negLogMGF`, and `essInfLog` -/

section Bridges

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- On `{0 < E ω < ⊤}`, `ENNReal.log (E ω)` coerces from `logVal E ω`. -/
theorem log_eq_coe_logVal {E : Ω → ℝ≥0∞} {ω : Ω}
    (hpos : 0 < E ω) (hlt : E ω < ⊤) :
    ENNReal.log (E ω) = (logVal E ω : EReal) := by
  rw [logVal_def]
  exact (EReal.coe_toReal (ENNReal.log_eq_top_iff.not.mpr hlt.ne)
    (ENNReal.log_eq_bot_iff.not.mpr hpos.ne')).symm

/-- On `{0 < E ω < ⊤}`, `E ω ^ (-s) = ENNReal.ofReal (exp (-s * logVal E ω))`. -/
theorem rpow_neg_eq_ofReal_exp_logVal {E : Ω → ℝ≥0∞} {ω : Ω}
    (hpos : 0 < E ω) (hlt : E ω < ⊤) (s : ℝ) :
    E ω ^ (-s) = ENNReal.ofReal (Real.exp (-s * logVal E ω)) := by
  rw [ENNReal.rpow_eq_exp_mul_log, log_eq_coe_logVal hpos hlt, ← EReal.coe_mul, EReal.exp_coe]

/-- Any integrable real function has finite positive-part lintegral. -/
theorem lintegral_ofReal_lt_top_of_integrable {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Integrable X μ) : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ < ⊤ := by
  have hle : ∀ ω, ENNReal.ofReal (X ω) ≤ ‖X ω‖ₑ := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact (lintegral_mono hle).trans_lt hX.2

/-- For an integrable function, `extExpectation` coerces from the Bochner integral. -/
theorem extExpectation_eq_coe_integral {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Integrable X μ) :
    extExpectation μ X = ((∫ ω, X ω ∂μ : ℝ) : EReal) := by
  have hp : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ ≠ ⊤ :=
    (lintegral_ofReal_lt_top_of_integrable hX).ne
  have hn : ∫⁻ ω, ENNReal.ofReal (-X ω) ∂μ ≠ ⊤ :=
    (lintegral_ofReal_lt_top_of_integrable hX.neg).ne
  rw [extExpectation_def, ← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn,
    ← EReal.coe_sub, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hX]

/-- A measurable function with finite positive-part and negative-part lintegrals is integrable. -/
theorem integrable_of_lintegral_pos_neg_lt_top {μ : Measure Ω} {X : Ω → ℝ}
    (hXm : AEMeasurable X μ)
    (hp : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ < ⊤)
    (hn : ∫⁻ ω, ENNReal.ofReal (-X ω) ∂μ < ⊤) :
    Integrable X μ := by
  refine ⟨hXm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∀ ω, ‖X ω‖ₑ ≤ ENNReal.ofReal (X ω) + ENNReal.ofReal (-X ω) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (X ω) with h | h
    · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
  exact (lintegral_mono hle).trans_lt <|
    (lintegral_add_left' (ENNReal.measurable_ofReal.comp_aemeasurable hXm) _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hp, hn⟩)

/-- When the negative-part lintegral is `⊤`, `extExpectation` equals `⊥`. -/
theorem extExpectation_eq_bot_of_lintegral_neg_eq_top {μ : Measure Ω} {X : Ω → ℝ}
    (hn : ∫⁻ ω, ENNReal.ofReal (-X ω) ∂μ = ⊤) :
    extExpectation μ X = ⊥ := by
  rw [extExpectation_def, hn, EReal.coe_ennreal_top, EReal.sub_top]

/-- When the positive-part lintegral is `⊤` and the negative-part lintegral is finite,
`extExpectation` equals `⊤`. -/
theorem extExpectation_eq_top_of_lintegral_pos_eq_top {μ : Measure Ω} {X : Ω → ℝ}
    (hp : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ = ⊤)
    (hn : ∫⁻ ω, ENNReal.ofReal (-X ω) ∂μ < ⊤) :
    extExpectation μ X = ⊤ := by
  rw [extExpectation_def, hp, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hn.ne,
    EReal.top_sub_coe]

/-- Finite positive-part lintegral and `⊥ < extExpectation` imply integrability. -/
theorem integrable_of_extExpectation_gt_bot {μ : Measure Ω} {X : Ω → ℝ}
    (hXm : AEMeasurable X μ)
    (hp : ∫⁻ ω, ENNReal.ofReal (X ω) ∂μ < ⊤)
    (hgt : ⊥ < extExpectation μ X) :
    Integrable X μ := by
  refine integrable_of_lintegral_pos_neg_lt_top hXm hp (lt_top_iff_ne_top.mpr fun htop ↦ ?_)
  exact hgt.ne' (extExpectation_eq_bot_of_lintegral_neg_eq_top htop)

/-- Finite negative-part lintegral and `extExpectation < ⊤` imply integrability. -/
theorem integrable_of_extExpectation_lt_top {μ : Measure Ω} {X : Ω → ℝ}
    (hXm : AEMeasurable X μ)
    (hn : ∫⁻ ω, ENNReal.ofReal (-X ω) ∂μ < ⊤)
    (hlt : extExpectation μ X < ⊤) :
    Integrable X μ := by
  refine integrable_of_lintegral_pos_neg_lt_top hXm (lt_top_iff_ne_top.mpr fun htop ↦ ?_) hn
  exact hlt.ne (extExpectation_eq_top_of_lintegral_pos_eq_top htop hn)

/-- Membership in `dualityAdmissibleSet` for a probability measure under which `logVal E` is
integrable with mean at most `c`. -/
theorem mem_dualityAdmissibleSet_of_integrable {P₁ Q : Measure Ω} {E : Ω → ℝ≥0∞} {c : ℝ}
    [IsProbabilityMeasure Q] (hac : Q ≪ P₁) (hint : Integrable (logVal E) Q)
    (hle : ∫ ω, logVal E ω ∂Q ≤ c) :
    Q ∈ dualityAdmissibleSet P₁ E c := by
  refine ⟨inferInstance, hac, lintegral_ofReal_lt_top_of_integrable hint, ?_⟩
  rw [extExpectation_eq_coe_integral hint]
  exact EReal.coe_le_coe_iff.mpr hle

/-- The half-space admissible set `𝒜_c` is `ℝ≥0`-convex. -/
theorem convex_dualityAdmissibleSet {P₁ : Measure Ω} {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (c : ℝ) :
    Convex ℝ≥0 (dualityAdmissibleSet P₁ E c) := by
  rintro Q₁ ⟨hP₁, hac₁, hp₁, hle₁⟩ Q₂ ⟨hP₂, hac₂, hp₂, hle₂⟩ a b _ _ hab
  have hprob : IsProbabilityMeasure (a • Q₁ + b • Q₂) :=
    ⟨by simp [← ENNReal.coe_add, hab]⟩
  have hac : a • Q₁ + b • Q₂ ≪ P₁ :=
    (hac₁.smul_left a).add_left (hac₂.smul_left b)
  have hXm : Measurable (logVal E) := measurable_logVal hE
  have hp : ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂(a • Q₁ + b • Q₂) < ⊤ := by
    rw [lintegral_add_measure, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
      lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hp₁, ENNReal.mul_lt_top ENNReal.coe_lt_top hp₂⟩
  refine ⟨hprob, hac, hp, ?_⟩
  by_cases hn : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂(a • Q₁ + b • Q₂) = ⊤
  · rw [extExpectation_eq_bot_of_lintegral_neg_eq_top hn]; exact bot_le
  have hmix_int : Integrable (logVal E) (a • Q₁ + b • Q₂) :=
    integrable_of_lintegral_pos_neg_lt_top hXm.aemeasurable hp (lt_top_iff_ne_top.mpr hn)
  rw [extExpectation_eq_coe_integral hmix_int]
  rw [lintegral_add_measure, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
    lintegral_smul_measure, lintegral_smul_measure] at hn
  obtain ⟨hn₁, hn₂⟩ := ENNReal.add_ne_top.mp hn
  have h1 : (a : ℝ) * (∫ ω, logVal E ω ∂Q₁) ≤ (a : ℝ) * c := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have hq₁ : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂Q₁ < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun ht ↦ hn₁ ?_
      rw [ht, smul_eq_mul, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha)]
    have hi₁ : Integrable (logVal E) Q₁ :=
      integrable_of_lintegral_pos_neg_lt_top hXm.aemeasurable hp₁ hq₁
    rw [extExpectation_eq_coe_integral hi₁, EReal.coe_le_coe_iff] at hle₁
    exact mul_le_mul_of_nonneg_left hle₁ a.coe_nonneg
  have h2 : (b : ℝ) * (∫ ω, logVal E ω ∂Q₂) ≤ (b : ℝ) * c := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have hq₂ : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂Q₂ < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun ht ↦ hn₂ ?_
      rw [ht, smul_eq_mul, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb)]
    have hi₂ : Integrable (logVal E) Q₂ :=
      integrable_of_lintegral_pos_neg_lt_top hXm.aemeasurable hp₂ hq₂
    rw [extExpectation_eq_coe_integral hi₂, EReal.coe_le_coe_iff] at hle₂
    exact mul_le_mul_of_nonneg_left hle₂ b.coe_nonneg
  obtain ⟨ha_int, hb_int⟩ := integrable_add_measure.mp hmix_int
  rw [integral_add_measure ha_int hb_int, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure]
  exact EReal.coe_le_coe_iff.mpr <| by
    have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    have hsumc : (a : ℝ) * c + (b : ℝ) * c = c := by rw [← add_mul, habR, one_mul]
    change (a : ℝ) * (∫ ω, logVal E ω ∂Q₁) + (b : ℝ) * (∫ ω, logVal E ω ∂Q₂) ≤ c
    linarith

/-- Any admissible measure gives an upper bound on `infoProjection`. -/
theorem infoProjection_le_klDiv {P₁ Q : Measure Ω} {E : Ω → ℝ≥0∞} {c : ℝ}
    (hQ : Q ∈ dualityAdmissibleSet P₁ E c) :
    infoProjection P₁ E c ≤ klDiv Q P₁ :=
  iInf₂_le Q hQ

/-- Strict convexity of `klDiv · P₁` implies uniqueness of any finite-entropy minimizer in `𝒜_c`.
-/
theorem eq_of_mem_dualityAdmissibleSet_klDiv_eq {P₁ Q₁ Q₂ : Measure Ω}
    [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞} (hE : Measurable E) {c : ℝ}
    (hQ₁ : Q₁ ∈ dualityAdmissibleSet P₁ E c) (hQ₂ : Q₂ ∈ dualityAdmissibleSet P₁ E c)
    (hmin₁ : klDiv Q₁ P₁ = infoProjection P₁ E c)
    (hmin₂ : klDiv Q₂ P₁ = infoProjection P₁ E c)
    (hfin : infoProjection P₁ E c ≠ ⊤) :
    Q₁ = Q₂ := by
  by_contra hne
  have := hQ₁.1
  have := hQ₂.1
  have hhalf : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 := by ext; norm_num
  have hM : (2⁻¹ : ℝ≥0) • Q₁ + (2⁻¹ : ℝ≥0) • Q₂ ∈ dualityAdmissibleSet P₁ E c :=
    convex_dualityAdmissibleSet hE c hQ₁ hQ₂ (zero_le (α := ℝ≥0)) (zero_le (α := ℝ≥0)) hhalf
  have hlt := TauCeti.klDiv_smul_add_smul_lt (μ := Q₁) (ν := Q₂) (ρ := P₁)
    (by norm_num : (0 : ℝ≥0) < 2⁻¹) (by norm_num : (0 : ℝ≥0) < 2⁻¹) hhalf
    (hmin₁ ▸ hfin) (hmin₂ ▸ hfin) hne
  rw [hmin₁, hmin₂, ← add_mul, ← ENNReal.coe_add, hhalf, ENNReal.coe_one, one_mul] at hlt
  exact (not_lt_of_ge (infoProjection_le_klDiv hM)) hlt

/-- Rewriting `∫⁻ E^{-s} dP₁` as `∫⁻ ENNReal.ofReal (exp (-s * logVal E)) dP₁`. -/
theorem lintegral_rpow_neg_eq_lintegral_exp {P₁ : Measure Ω} {E : Ω → ℝ≥0∞}
    (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) (s : ℝ) :
    ∫⁻ ω, E ω ^ (-s) ∂P₁ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁ := by
  refine lintegral_congr_ae ?_
  filter_upwards [hE_ae] with ω ⟨hpos, hlt⟩
  exact rpow_neg_eq_ofReal_exp_logVal hpos hlt s

/-- Finiteness of `negLogMGF P₁ E s` is equivalent to `P₁`-integrability of `exp (-s * logVal E)`.
-/
theorem negLogMGF_ne_top_iff_integrable_exp {P₁ : Measure Ω} {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) (s : ℝ) :
    negLogMGF P₁ E s ≠ ⊤ ↔ Integrable (fun ω ↦ Real.exp (-s * logVal E ω)) P₁ := by
  rw [negLogMGF_def, ne_eq, ENNReal.log_eq_top_iff, lintegral_rpow_neg_eq_lintegral_exp hE_ae]
  exact lintegral_ofReal_ne_top_iff_integrable
    (measurable_exp.comp ((measurable_logVal hE).const_mul (-s))).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

/-- Under a probability measure with `0 < E < ⊤` a.s., `negLogMGF P₁ E s ≠ ⊥`. -/
theorem negLogMGF_ne_bot {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) (s : ℝ) :
    negLogMGF P₁ E s ≠ ⊥ := by
  rw [negLogMGF_def, ne_eq, ENNReal.log_eq_bot_iff, lintegral_rpow_neg_eq_lintegral_exp hE_ae]
  have hm : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (-s * logVal E ω))) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp ((measurable_logVal hE).const_mul (-s)))
  rw [lintegral_eq_zero_iff hm]
  intro h0
  have h1 : ∀ᵐ ω ∂P₁, False := by
    filter_upwards [h0] with ω hω
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (-s * logVal E ω))).ne' hω
  exact absurd (ae_iff.mp h1) (by simp)

/-- When `Λ(s) < ∞`, `negLogMGF P₁ E s` coerces from `Real.log (∫ exp (-s * logVal E) ∂P₁)`. -/
theorem negLogMGF_eq_coe_log_integral {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {s : ℝ} (hs : negLogMGF P₁ E s ≠ ⊤) :
    negLogMGF P₁ E s = (Real.log (∫ ω, Real.exp (-s * logVal E ω) ∂P₁) : EReal) := by
  have hint := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hs
  rw [negLogMGF_def, lintegral_rpow_neg_eq_lintegral_exp hE_ae,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos (integral_exp_pos hint)]

private lemma negLogMGF_toReal_eq_cgf {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {s : ℝ} (hs : negLogMGF P₁ E s ≠ ⊤) :
    (negLogMGF P₁ E s).toReal = cgf (fun ω ↦ -logVal E ω) P₁ s := by
  rw [negLogMGF_eq_coe_log_integral hE hE_ae hs, EReal.toReal_coe, cgf, mgf]
  congr 2 with ω
  ring_nf

/-- When `Λ(s) < ∞`, the tilted law `tiltedLaw P₁ E s` is a probability measure. -/
theorem isProbabilityMeasure_tiltedLaw {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {s : ℝ} (hs : negLogMGF P₁ E s ≠ ⊤) :
    IsProbabilityMeasure (tiltedLaw P₁ E s) :=
  isProbabilityMeasure_tilted ((negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hs)

/-- Any finite-tilt parameter `s ≥ 0` satisfies `ENNReal.ofReal s ≤ dualitySMax P₁ E`. -/
theorem ofReal_le_dualitySMax {P₁ : Measure Ω} {E : Ω → ℝ≥0∞} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : negLogMGF P₁ E s ≠ ⊤) :
    ENNReal.ofReal s ≤ dualitySMax P₁ E :=
  le_iSup₂_of_le s ⟨hs0, hs⟩ le_rfl

/-- Downward closure of finiteness of `negLogMGF` on `[0, ∞)`. -/
theorem negLogMGF_ne_top_of_le {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) {t s : ℝ}
    (ht0 : 0 ≤ t) (hts : t ≤ s) (hs : negLogMGF P₁ E s ≠ ⊤) :
    negLogMGF P₁ E t ≠ ⊤ := by
  rw [negLogMGF_ne_top_iff_integrable_exp hE hE_ae] at hs ⊢
  have h1 : Integrable (fun ω ↦ Real.exp (s * (-logVal E ω))) P₁ := by
    simpa [mul_neg, neg_mul] using hs
  have h2 := integrable_exp_mul_of_nonneg_of_le h1 ht0 hts
  simpa [mul_neg, neg_mul] using h2

/-- Any `s ∈ [0, s_max)` has finite `negLogMGF P₁ E s`. -/
theorem negLogMGF_ne_top_of_lt_dualitySMax {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) {s : ℝ}
    (hs0 : 0 ≤ s) (hlt : ENNReal.ofReal s < dualitySMax P₁ E) :
    negLogMGF P₁ E s ≠ ⊤ := by
  rw [dualitySMax_def, lt_iSup_iff] at hlt
  obtain ⟨u, hu⟩ := hlt
  rw [lt_iSup_iff] at hu
  obtain ⟨⟨_, hu_fin⟩, hsu⟩ := hu
  exact negLogMGF_ne_top_of_le hE hE_ae hs0
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0).mp hsu).le hu_fin

/-- Any `s > s_max` has `negLogMGF P₁ E s = ⊤`. -/
theorem negLogMGF_eq_top_of_dualitySMax_lt {P₁ : Measure Ω} {E : Ω → ℝ≥0∞} {s : ℝ}
    (hs0 : 0 ≤ s) (hlt : dualitySMax P₁ E < ENNReal.ofReal s) :
    negLogMGF P₁ E s = ⊤ := by
  by_contra hne
  exact (not_le_of_gt hlt) (ofReal_le_dualitySMax hs0 hne)

private lemma mem_interior_integrableExpSet_of_pos_lt_dualitySMax {P₁ : Measure Ω}
    [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞} (hE : Measurable E)
    (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) {s : ℝ} (hs0 : 0 < s)
    (hlt : ENNReal.ofReal s < dualitySMax P₁ E) :
    s ∈ interior (integrableExpSet (fun ω ↦ -logVal E ω) P₁) := by
  rw [dualitySMax_def, lt_iSup_iff] at hlt
  obtain ⟨u, hu⟩ := hlt
  rw [lt_iSup_iff] at hu
  obtain ⟨⟨_, hu_fin⟩, hsu⟩ := hu
  have hsuR : s < u := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le).mp hsu
  rw [mem_interior]
  refine ⟨Ioo 0 u, fun t ht ↦ ?_, isOpen_Ioo, ⟨hs0, hsuR⟩⟩
  have hfin := negLogMGF_ne_top_of_le hE hE_ae ht.1.le ht.2.le hu_fin
  have hint := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae t).mp hfin
  change Integrable (fun ω ↦ Real.exp (t * -logVal E ω)) P₁
  simpa [mul_neg, neg_mul] using hint

/-- For every `s > 0` with `Λ(s) < ∞`, the positive part `(logVal E)_+` has finite `Q_s`-lintegral
because `x e^{-s x} ≤ s⁻¹` on `[0, ∞)`. -/
theorem lintegral_pos_tiltedLaw_lt_top {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {s : ℝ} (hs0 : 0 < s) (hs : negLogMGF P₁ E s ≠ ⊤) :
    ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂(tiltedLaw P₁ E s) < ⊤ := by
  have hint := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hs
  have hZ : 0 < ∫ ω, Real.exp (-s * logVal E ω) ∂P₁ := integral_exp_pos hint
  rw [tiltedLaw_def, lintegral_tilted]
  have hbd : ∀ ω, ENNReal.ofReal (Real.exp (-s * logVal E ω) /
      ∫ x, Real.exp (-s * logVal E x) ∂P₁) * ENNReal.ofReal (logVal E ω) ≤
      ENNReal.ofReal ((s * ∫ x, Real.exp (-s * logVal E x) ∂P₁)⁻¹) := fun ω ↦ by
    rcases le_total (logVal E ω) 0 with hx | hx
    · simp [ENNReal.ofReal_of_nonpos hx]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : s * logVal E ω ≤ Real.exp (s * logVal E ω) :=
      (le_add_of_nonneg_right zero_le_one).trans (by linarith [add_one_le_exp (s * logVal E ω)])
    have hmul : Real.exp (-s * logVal E ω) * logVal E ω ≤ s⁻¹ := by
      rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hs0.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul, mul_comm] at h1
    rw [div_mul_eq_mul_div, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hZ.le)
  exact (lintegral_mono hbd).trans_lt (by simp)

/-- For every interior tilt `s ∈ (0, s_max)`, `logVal E` is `Q_s`-integrable. -/
theorem integrable_logVal_tiltedLaw_of_interior {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {s : ℝ} (hs0 : 0 < s) (hlt : ENNReal.ofReal s < dualitySMax P₁ E) :
    Integrable (logVal E) (tiltedLaw P₁ E s) := by
  have hint := mem_interior_integrableExpSet_of_pos_lt_dualitySMax hE hE_ae hs0 hlt
  have hmem := memLp_tilted_mul hint 1
  rw [ENNReal.coe_one, memLp_one_iff_integrable] at hmem
  have heq : P₁.tilted (fun ω ↦ s * -logVal E ω) = tiltedLaw P₁ E s := by
    rw [tiltedLaw_def]; congr 1 with ω; ring
  rw [heq] at hmem
  simpa using hmem.neg

/-- `essInfLog P₁ E` coincides with `essInf (fun ω ↦ (logVal E ω : EReal)) P₁`. -/
theorem essInfLog_eq_essInf_coe {P₁ : Measure Ω} {E : Ω → ℝ≥0∞}
    (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) :
    essInfLog P₁ E = essInf (fun ω ↦ (logVal E ω : EReal)) P₁ := by
  rw [essInfLog_def]
  refine essInf_congr_ae ?_
  filter_upwards [hE_ae] with ω ⟨hpos, hlt⟩
  exact log_eq_coe_logVal hpos hlt

/-- Almost everywhere under `P₁`, `essInfLog P₁ E ≤ (logVal E ω : EReal)`. -/
theorem ae_essInfLog_le_coe_logVal {P₁ : Measure Ω} {E : Ω → ℝ≥0∞}
    (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) :
    ∀ᵐ ω ∂P₁, essInfLog P₁ E ≤ (logVal E ω : EReal) := by
  rw [essInfLog_eq_essInf_coe hE_ae]
  exact ae_essInf_le

/-- Under a probability measure with `0 < E < ⊤` a.s., `essInfLog P₁ E < ⊤`. -/
theorem essInfLog_lt_top {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) :
    essInfLog P₁ E < ⊤ := by
  by_contra h
  rw [not_lt, top_le_iff] at h
  have hfalse : ∀ᵐ ω ∂P₁, False := by
    filter_upwards [ae_essInfLog_le_coe_logVal hE_ae] with ω hω
    rw [h] at hω
    exact (EReal.coe_lt_top (logVal E ω)).not_ge hω
  exact absurd (ae_iff.mp hfalse) (by simp)

/-- For any `c' > essInfLog P₁ E`, the lower-tail event `{logVal E ≤ c'}` has positive probability.
-/
theorem measure_logVal_le_pos_of_essInfLog_lt {P₁ : Measure Ω} {E : Ω → ℝ≥0∞}
    (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) {c' : ℝ}
    (hlt : essInfLog P₁ E < (c' : EReal)) :
    0 < P₁ {ω | logVal E ω ≤ c'} := by
  have hlt_pos : 0 < P₁ {ω | logVal E ω < c'} := by
    rw [pos_iff_ne_zero]
    intro h0
    have hae : ∀ᵐ ω ∂P₁, (c' : EReal) ≤ (logVal E ω : EReal) := by
      have h1 : ∀ᵐ ω ∂P₁, ¬ (logVal E ω < c') := by
        rw [ae_iff]; simpa using h0
      filter_upwards [h1] with ω hω
      exact EReal.coe_le_coe_iff.mpr (not_lt.mp hω)
    have hle : (c' : EReal) ≤ essInfLog P₁ E := by
      rw [essInfLog_eq_essInf_coe hE_ae]
      exact le_essInf_of_ae_le (c' : EReal) hae
    exact hlt.not_ge hle
  exact hlt_pos.trans_le (measure_mono fun ω (h : logVal E ω < c') ↦ le_of_lt h)

/-- A finite maximal tilt `s_max < ⊤` forces `essInfLog P₁ E = ⊥` (`x₀ = -∞`). -/
theorem essInfLog_eq_bot_of_dualitySMax_lt_top {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hlt : dualitySMax P₁ E < ⊤) :
    essInfLog P₁ E = ⊥ := by
  by_contra hbot
  have hlt_top := essInfLog_lt_top hE_ae
  set a : ℝ := (essInfLog P₁ E).toReal
  have ha : (a : EReal) = essInfLog P₁ E := EReal.coe_toReal hlt_top.ne hbot
  have hall : ∀ s : ℝ, 0 ≤ s → negLogMGF P₁ E s ≠ ⊤ := fun s hs0 ↦ by
    rw [negLogMGF_ne_top_iff_integrable_exp hE hE_ae]
    refine Integrable.of_mem_Icc 0 (Real.exp (-s * a))
      (measurable_exp.comp ((measurable_logVal hE).const_mul (-s))).aemeasurable ?_
    filter_upwards [ae_essInfLog_le_coe_logVal hE_ae] with ω hω
    rw [← ha, EReal.coe_le_coe_iff] at hω
    exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by nlinarith)⟩
  have htop : dualitySMax P₁ E = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    simpa using ofReal_le_dualitySMax r.coe_nonneg (hall r r.coe_nonneg)
  exact hlt.ne htop

/-- Conditional KL divergence identity: for any measurable `A` with `P₁ A ≠ 0`,
`klDiv (P₁[|A]) P₁ = ENNReal.ofReal (-Real.log (P₁.real A))`. -/
theorem klDiv_cond_self {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {A : Set Ω}
    (hA : MeasurableSet A) (hPA : P₁ A ≠ 0) :
    klDiv (P₁[|A]) P₁ = ENNReal.ofReal (-Real.log (P₁.real A)) := by
  have hfin : klDiv (P₁[|A]) P₁ ≠ ⊤ :=
    InformationTheory.klDiv_cond_ne_top hA hPA (by simp)
  have hto := InformationTheory.toReal_klDiv_cond (ν := P₁) (μ := P₁) hA hPA (by simp)
  have h0 : ∫ x in A, llr P₁ P₁ x ∂P₁ = 0 := by
    rw [setIntegral_congr_ae hA ((llr_self P₁).mono fun _ h _ ↦ h)]
    simp
  rw [h0, mul_zero, add_zero] at hto
  rw [← ENNReal.ofReal_toReal hfin, hto]

end Bridges

/-! ### Weak duality, tilted family, and tilt equation solvability (Steps 1–3) -/

section StepsOneToThree

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma lintegral_neg_logVal_lt_top_of_klDiv_ne_top {P₁ Q : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {s : ℝ} (hs0 : 0 < s) (hs : negLogMGF P₁ E s ≠ ⊤) (hkl : klDiv Q P₁ ≠ ⊤) :
    ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂Q < ⊤ := by
  have hint := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hs
  set M : ℝ := ∫ ω, Real.exp (-s * logVal E ω) ∂P₁ + 1
  let g : ℕ → Ω → ℝ := fun n ω ↦ min (max (-s * logVal E ω) 0) (n : ℝ)
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    (((measurable_logVal hE).const_mul (-s)).max measurable_const).min measurable_const
  have hg_nonneg : ∀ n ω, 0 ≤ g n ω := fun n ω ↦
    le_min (le_max_right _ _) (Nat.cast_nonneg n)
  have hg_le : ∀ n ω, g n ω ≤ n := fun n ω ↦ min_le_right _ _
  have hbound : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (g n ω) ∂Q ≤
      klDiv Q P₁ + ENNReal.ofReal (Real.log M) := fun n ↦ by
    have hgQ : Integrable (g n) Q :=
      Integrable.of_mem_Icc 0 n (hg_meas n).aemeasurable
        (ae_of_all _ fun ω ↦ ⟨hg_nonneg n ω, hg_le n ω⟩)
    have hegP : Integrable (fun ω ↦ Real.exp (g n ω)) P₁ :=
      Integrable.of_mem_Icc 0 (Real.exp n) (measurable_exp.comp (hg_meas n)).aemeasurable
        (ae_of_all _ fun ω ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (hg_le n ω)⟩)
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hgQ hegP
    have hZ_le : ∫ ω, Real.exp (g n ω) ∂P₁ ≤ M := by
      have hpt : ∀ ω, Real.exp (g n ω) ≤ Real.exp (-s * logVal E ω) + 1 := fun ω ↦ by
        have h1 : Real.exp (g n ω) ≤ Real.exp (max (-s * logVal E ω) 0) :=
          Real.exp_le_exp.mpr (min_le_left _ _)
        rcases le_total (-s * logVal E ω) 0 with hle | hge
        · rw [max_eq_right hle, Real.exp_zero] at h1
          linarith [Real.exp_pos (-s * logVal E ω)]
        · rw [max_eq_left hge] at h1
          linarith
      calc ∫ ω, Real.exp (g n ω) ∂P₁
          ≤ ∫ ω, (Real.exp (-s * logVal E ω) + 1) ∂P₁ :=
            integral_mono hegP (hint.add (integrable_const 1)) hpt
        _ = M := by
            rw [integral_add hint (integrable_const 1), integral_const, probReal_univ,
              smul_eq_mul, mul_one]
    have hlog : Real.log (∫ ω, Real.exp (g n ω) ∂P₁) ≤ Real.log M :=
      Real.log_le_log (integral_exp_pos hegP) hZ_le
    rw [← ofReal_integral_eq_lintegral_ofReal hgQ (ae_of_all _ (hg_nonneg n))]
    calc ENNReal.ofReal (∫ ω, g n ω ∂Q)
        = ENNReal.ofReal ((∫ ω, g n ω ∂Q - Real.log M) + Real.log M) := by ring_nf
      _ ≤ ENNReal.ofReal (∫ ω, g n ω ∂Q - Real.log M) + ENNReal.ofReal (Real.log M) :=
          ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal (∫ ω, g n ω ∂Q - Real.log (∫ ω, Real.exp (g n ω) ∂P₁)) +
            ENNReal.ofReal (Real.log M) := by gcongr
      _ ≤ klDiv Q P₁ + ENNReal.ofReal (Real.log M) := add_le_add hdv le_rfl
  have hmono : Monotone (fun n ω ↦ ENNReal.ofReal (g n ω)) := fun m n hmn ω ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
  have hsup : (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (g n ω)) =
      fun ω ↦ ENNReal.ofReal (-s * logVal E ω) := by
    ext ω
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · rcases le_total (-s * logVal E ω) 0 with hle | hge
      · have hg0 : g n ω = 0 := by
          dsimp only [g]
          rw [max_eq_right hle, min_eq_left (Nat.cast_nonneg n)]
        rw [hg0, ENNReal.ofReal_zero]
        exact zero_le
      · exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (by rw [max_eq_left hge]))
    · rcases le_total (-s * logVal E ω) 0 with hle | hge
      · rw [ENNReal.ofReal_of_nonpos hle]; exact zero_le
      · obtain ⟨n, hn⟩ := exists_nat_ge (-s * logVal E ω)
        refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal ?_)
        dsimp only [g]
        rw [max_eq_left hge, min_eq_left hn]
  have hprod : ENNReal.ofReal s * ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂Q ≤
      klDiv Q P₁ + ENNReal.ofReal (Real.log M) := by
    calc ENNReal.ofReal s * ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂Q
        = ∫⁻ ω, ENNReal.ofReal s * ENNReal.ofReal (-logVal E ω) ∂Q :=
          (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (measurable_logVal hE).neg)).symm
      _ = ∫⁻ ω, ENNReal.ofReal (-s * logVal E ω) ∂Q := by
          refine lintegral_congr fun ω ↦ ?_
          rw [← ENNReal.ofReal_mul hs0.le]; congr 1; ring
      _ = ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (g n ω) ∂Q := by rw [hsup]
      _ = ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (g n ω) ∂Q :=
          lintegral_iSup (fun n ↦ ENNReal.measurable_ofReal.comp (hg_meas n)) hmono
      _ ≤ klDiv Q P₁ + ENNReal.ofReal (Real.log M) := iSup_le hbound
  have hfin : ENNReal.ofReal s * ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂Q ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hkl, ENNReal.ofReal_ne_top⟩) hprod
  exact lt_top_iff_ne_top.mpr fun ht ↦ hfin (by
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs0).ne'])

/-- Any finite-KL admissible measure automatically makes `logVal E` integrable with mean `≤ c`
whenever some positive tilt `s > 0` has `Λ(s) < ∞`. -/
theorem integrable_logVal_of_mem_admissible_of_klDiv_ne_top {P₁ Q : Measure Ω}
    [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞} (hE : Measurable E)
    (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) {c s : ℝ}
    (hQ : Q ∈ dualityAdmissibleSet P₁ E c) (hs0 : 0 < s) (hs : negLogMGF P₁ E s ≠ ⊤)
    (hkl : klDiv Q P₁ ≠ ⊤) :
    Integrable (logVal E) Q ∧ ∫ ω, logVal E ω ∂Q ≤ c := by
  have := hQ.1
  have hn := lintegral_neg_logVal_lt_top_of_klDiv_ne_top hE hE_ae hs0 hs hkl
  have hint := integrable_of_lintegral_pos_neg_lt_top
    (measurable_logVal hE).aemeasurable hQ.2.2.1 hn
  refine ⟨hint, ?_⟩
  have hle := hQ.2.2.2
  rwa [extExpectation_eq_coe_integral hint, EReal.coe_le_coe_iff] at hle

/-- **Weak duality** (`prp:duality`, Step 1): `𝒥(c) ≤ 𝒟(c)` for every `c : ℝ`, proved via the
Donsker–Varadhan variational lower bound. -/
theorem dualityDual_le_infoProjection {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) (c : ℝ) :
    dualityDual P₁ E c ≤ infoProjection P₁ E c := by
  rw [dualityDual_def, infoProjection_def]
  refine iSup₂_le fun s ⟨hs0, hs_fin⟩ ↦ le_iInf₂ fun Q hQ ↦ ?_
  have := hQ.1
  rcases hs0.eq_or_lt with rfl | hs_pos
  · simp
  by_cases hkl : klDiv Q P₁ = ⊤
  · rw [hkl]; exact le_top
  obtain ⟨hXQ, hmean⟩ :=
    integrable_logVal_of_mem_admissible_of_klDiv_ne_top hE hE_ae hQ hs_pos hs_fin hkl
  have hexpP := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hs_fin
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (hXQ.const_mul (-s)) hexpP
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hdv
  rw [integral_const_mul, negLogMGF_eq_coe_log_integral hE hE_ae hs_fin, EReal.toReal_coe]
  nlinarith

/-- **Tilted KL divergence formula** (`eq:tiltKL`, Step 2): whenever `Λ(s) < ∞` and `log E` is
`Q_s`-integrable, `KL(Q_s ‖ P₁) = -s m(s) - Λ(s)`. -/
theorem klDiv_tiltedLaw_eq {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) {s : ℝ}
    (hs : negLogMGF P₁ E s ≠ ⊤) (hint : Integrable (logVal E) (tiltedLaw P₁ E s)) :
    klDiv (tiltedLaw P₁ E s) P₁ =
      ENNReal.ofReal (-s * (tiltedMean P₁ E s).toReal - (negLogMGF P₁ E s).toReal) := by
  have hexpP := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hs
  rw [tiltedMean_def, extExpectation_eq_coe_integral hint, EReal.toReal_coe,
    negLogMGF_eq_coe_log_integral hE hE_ae hs, EReal.toReal_coe, tiltedLaw_def,
    TauCeti.Probability.klDiv_tilted_eq_ofReal hexpP (hint.const_mul (-s)),
    integral_const_mul]

/-- **Derivative of `Λ` on `(0, s_max)`** (`prp:duality`, Step 2): for every `s ∈ (0, s_max)`,
`Λ` is differentiable at `s` with `Λ'(s) = -m(s)`. -/
theorem hasDerivAt_negLogMGF_toReal {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {s : ℝ} (hs0 : 0 < s) (hlt : ENNReal.ofReal s < dualitySMax P₁ E) :
    HasDerivAt (fun u ↦ (negLogMGF P₁ E u).toReal) (-(tiltedMean P₁ E s).toReal) s := by
  let Y : Ω → ℝ := fun ω ↦ -logVal E ω
  have hs_int : s ∈ interior (integrableExpSet Y P₁) :=
    mem_interior_integrableExpSet_of_pos_lt_dualitySMax hE hE_ae hs0 hlt
  have hdiff : DifferentiableAt ℝ (cgf Y P₁) s := (analyticAt_cgf hs_int).differentiableAt
  have hev : (fun u ↦ (negLogMGF P₁ E u).toReal) =ᶠ[𝓝 s] cgf Y P₁ := by
    rw [dualitySMax_def, lt_iSup_iff] at hlt
    obtain ⟨u, hu⟩ := hlt
    rw [lt_iSup_iff] at hu
    obtain ⟨⟨_, hu_fin⟩, hsu⟩ := hu
    have hsuR : s < u := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le).mp hsu
    filter_upwards [Ioo_mem_nhds hs0 hsuR] with t ⟨ht0, htu⟩
    exact negLogMGF_toReal_eq_cgf hE hE_ae (negLogMGF_ne_top_of_le hE hE_ae ht0.le htu.le hu_fin)
  have hmean : deriv (cgf Y P₁) s = -(tiltedMean P₁ E s).toReal := by
    have h1 := (integral_tilted_mul_self hs_int).symm
    have hlaw : P₁.tilted (fun ω ↦ s * Y ω) = tiltedLaw P₁ E s := by
      rw [tiltedLaw_def]; congr 1 with ω; simp [Y]
    have hXint := integrable_logVal_tiltedLaw_of_interior hE hE_ae hs0 hlt
    rw [h1, hlaw, tiltedMean_def, extExpectation_eq_coe_integral hXint, EReal.toReal_coe]
    simp [Y, integral_neg]
  rw [← hmean]
  exact (hdiff.hasDerivAt).congr_of_eventuallyEq hev

/-- **Continuity of the tilted mean `m` on `(0, s_max)`** (`prp:duality`, Step 2). -/
theorem continuousOn_tiltedMean_toReal {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) :
    ContinuousOn (fun s ↦ (tiltedMean P₁ E s).toReal)
      {s : ℝ | 0 < s ∧ ENNReal.ofReal s < dualitySMax P₁ E} := by
  let Y : Ω → ℝ := fun ω ↦ -logVal E ω
  intro s ⟨hs0, hlt⟩
  have hs_int : s ∈ interior (integrableExpSet Y P₁) :=
    mem_interior_integrableExpSet_of_pos_lt_dualitySMax hE hE_ae hs0 hlt
  have hcont : ContinuousAt (fun u ↦ -deriv (cgf Y P₁) u) s :=
    ((analyticAt_cgf hs_int).deriv.continuousAt).neg
  have hev : (fun u ↦ (tiltedMean P₁ E u).toReal) =ᶠ[𝓝 s] fun u ↦ -deriv (cgf Y P₁) u := by
    rw [dualitySMax_def, lt_iSup_iff] at hlt
    obtain ⟨v, hv⟩ := hlt
    rw [lt_iSup_iff] at hv
    obtain ⟨⟨_, hv_fin⟩, hsv⟩ := hv
    have hsvR : s < v := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le).mp hsv
    filter_upwards [Ioo_mem_nhds hs0 hsvR] with t ⟨ht0, htv⟩
    have ht_lt : ENNReal.ofReal t < dualitySMax P₁ E :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht0 htv)).mpr htv |>.trans_le
        (ofReal_le_dualitySMax (lt_trans ht0 htv).le hv_fin)
    have ht_int := mem_interior_integrableExpSet_of_pos_lt_dualitySMax hE hE_ae ht0 ht_lt
    have hlaw : P₁.tilted (fun ω ↦ t * Y ω) = tiltedLaw P₁ E t := by
      rw [tiltedLaw_def]; congr 1 with ω; simp [Y]
    have hXint := integrable_logVal_tiltedLaw_of_interior hE hE_ae ht0 ht_lt
    rw [← integral_tilted_mul_self ht_int, hlaw, tiltedMean_def,
      extExpectation_eq_coe_integral hXint, EReal.toReal_coe]
    simp [integral_neg]
  exact (hcont.congr hev.symm).continuousWithinAt

/-- **Monotonicity of the tilted mean `m` on `(0, s_max)`** (`prp:duality`, Step 2): `m` is
nonincreasing on `(0, s_max)`. -/
theorem antitoneOn_tiltedMean_toReal {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) :
    AntitoneOn (fun s ↦ (tiltedMean P₁ E s).toReal)
      {s : ℝ | 0 < s ∧ ENNReal.ofReal s < dualitySMax P₁ E} := by
  let Y : Ω → ℝ := fun ω ↦ -logVal E ω
  let D : Set ℝ := {s : ℝ | 0 < s ∧ ENNReal.ofReal s < dualitySMax P₁ E}
  have hD_conv : Convex ℝ D := by
    rintro x ⟨hx0, hxlt⟩ y ⟨hy0, hylt⟩ a b ha hb hab
    have hpos : 0 < a * x + b * y := by
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        simpa [this] using hy0
      · nlinarith
    have hle : a * x + b * y ≤ max x y := by
      have hx' : x ≤ max x y := le_max_left _ _
      have hy' : y ≤ max x y := le_max_right _ _
      nlinarith
    refine ⟨hpos, (ENNReal.ofReal_le_ofReal hle).trans_lt ?_⟩
    rcases le_total x y with hxy | hyx
    · rwa [max_eq_right hxy]
    · rwa [max_eq_left hyx]
  have heq : EqOn (fun s ↦ (tiltedMean P₁ E s).toReal) (fun s ↦ -deriv (cgf Y P₁) s) D := by
    intro s ⟨hs0, hlt⟩
    have hs_int := mem_interior_integrableExpSet_of_pos_lt_dualitySMax hE hE_ae hs0 hlt
    have hlaw : P₁.tilted (fun ω ↦ s * Y ω) = tiltedLaw P₁ E s := by
      rw [tiltedLaw_def]; congr 1 with ω; simp [Y]
    have hXint := integrable_logVal_tiltedLaw_of_interior hE hE_ae hs0 hlt
    dsimp only
    rw [← integral_tilted_mul_self hs_int, hlaw, tiltedMean_def,
      extExpectation_eq_coe_integral hXint, EReal.toReal_coe]
    simp [integral_neg]
  refine (antitoneOn_of_deriv_nonpos hD_conv ?_ ?_ ?_).congr heq.symm
  · intro s ⟨hs0, hlt⟩
    exact ((analyticAt_cgf
      (mem_interior_integrableExpSet_of_pos_lt_dualitySMax hE hE_ae hs0 hlt)).deriv.continuousAt
      |>.neg).continuousWithinAt
  · intro s hs
    have ⟨hs0, hlt⟩ := interior_subset hs
    exact ((analyticAt_cgf
      (mem_interior_integrableExpSet_of_pos_lt_dualitySMax hE hE_ae hs0 hlt)).deriv.differentiableAt
      |>.neg).differentiableWithinAt
  · intro s hs
    have ⟨hs0, hlt⟩ := interior_subset hs
    have hs_int := mem_interior_integrableExpSet_of_pos_lt_dualitySMax hE hE_ae hs0 hlt
    have hd : HasDerivAt (fun u ↦ -deriv (cgf Y P₁) u) (-deriv (deriv (cgf Y P₁)) s) s :=
      (analyticAt_cgf hs_int).deriv.differentiableAt.hasDerivAt.neg
    rw [hd.deriv, neg_nonpos]
    have h2 : deriv (deriv (cgf Y P₁)) s = iteratedDeriv 2 (cgf Y P₁) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2, ← variance_tilted_mul hs_int]
    exact variance_nonneg _ _

/-- **Solvability of the tilt equation implies strong duality and unique attainment**
(`prp:duality`, Step 3, `eq:duality-attained`): if `m(s*) = c` for some `s* ≥ 0` with
`Λ(s*) < ∞`, then `Q_{s*} ∈ 𝒜_c`, `𝒥(c) = 𝒟(c) = KL(Q_{s*} ‖ P₁) = -s* c - Λ(s*)`, and `Q_{s*}`
is the unique minimizer in `𝒜_c`. -/
theorem duality_of_tiltedMean_eq {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤) {c sstar : ℝ}
    (hs0 : 0 ≤ sstar) (hs : negLogMGF P₁ E sstar ≠ ⊤)
    (hmean : tiltedMean P₁ E sstar = (c : EReal)) :
    tiltedLaw P₁ E sstar ∈ dualityAdmissibleSet P₁ E c ∧
      dualityDual P₁ E c = infoProjection P₁ E c ∧
      infoProjection P₁ E c = klDiv (tiltedLaw P₁ E sstar) P₁ ∧
      klDiv (tiltedLaw P₁ E sstar) P₁ =
        ENNReal.ofReal (-sstar * c - (negLogMGF P₁ E sstar).toReal) ∧
      ∀ Q ∈ dualityAdmissibleSet P₁ E c,
        klDiv Q P₁ = infoProjection P₁ E c → Q = tiltedLaw P₁ E sstar := by
  have hprob := isProbabilityMeasure_tiltedLaw hE hE_ae hs
  have hint : Integrable (logVal E) (tiltedLaw P₁ E sstar) := by
    rcases hs0.eq_or_lt with rfl | hs_pos
    · rw [tiltedLaw_zero]
      rw [tiltedMean_zero] at hmean
      exact integrable_of_extExpectation_lt_top (measurable_logVal hE).aemeasurable hX_neg
        (hmean ▸ EReal.coe_lt_top c)
    · rw [tiltedMean_def] at hmean
      exact integrable_of_extExpectation_gt_bot (measurable_logVal hE).aemeasurable
        (lintegral_pos_tiltedLaw_lt_top hE hE_ae hs_pos hs)
        (hmean.symm ▸ EReal.bot_lt_coe c)
  have hmem : tiltedLaw P₁ E sstar ∈ dualityAdmissibleSet P₁ E c :=
    ⟨hprob, tilted_absolutelyContinuous P₁ _, lintegral_ofReal_lt_top_of_integrable hint, hmean.le⟩
  have hkl : klDiv (tiltedLaw P₁ E sstar) P₁ =
      ENNReal.ofReal (-sstar * c - (negLogMGF P₁ E sstar).toReal) := by
    rw [klDiv_tiltedLaw_eq hE hE_ae hs hint, hmean, EReal.toReal_coe]
  have h1 : ENNReal.ofReal (-sstar * c - (negLogMGF P₁ E sstar).toReal) ≤ dualityDual P₁ E c :=
    le_iSup₂_of_le sstar ⟨hs0, hs⟩ le_rfl
  have h2 : dualityDual P₁ E c ≤ infoProjection P₁ E c :=
    dualityDual_le_infoProjection hE hE_ae c
  have h3 : infoProjection P₁ E c ≤ klDiv (tiltedLaw P₁ E sstar) P₁ :=
    infoProjection_le_klDiv hmem
  have hJeqD : dualityDual P₁ E c = infoProjection P₁ E c :=
    le_antisymm h2 (h3.trans (hkl.trans_le h1))
  have hDeqK : infoProjection P₁ E c = klDiv (tiltedLaw P₁ E sstar) P₁ :=
    le_antisymm h3 (hkl.trans_le (h1.trans h2))
  refine ⟨hmem, hJeqD, hDeqK, hkl, fun Q hQ hQmin ↦ ?_⟩
  exact eq_of_mem_dualityAdmissibleSet_klDiv_eq hE hQ hmem hQmin hDeqK.symm
    (hDeqK ▸ hkl ▸ ENNReal.ofReal_ne_top)

end StepsOneToThree

/-! ### Right-limits at `0⁺` and lower-tail rate estimates (`eq:tailrate`) -/

section Asymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma exists_pos_lt_dualitySMax {P₁ : Measure Ω} {E : Ω → ℝ≥0∞}
    (hpos : 0 < dualitySMax P₁ E) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ENNReal.ofReal s₀ < dualitySMax P₁ E := by
  rw [dualitySMax_def, lt_iSup_iff] at hpos
  obtain ⟨u, hu⟩ := hpos
  rw [lt_iSup_iff] at hu
  obtain ⟨⟨_, hu_fin⟩, hu_pos⟩ := hu
  have huR : 0 < u := ENNReal.ofReal_pos.mp hu_pos
  refine ⟨u / 2, half_pos huR, ?_⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff huR).mpr (half_lt_self huR)).trans_le
    (ofReal_le_dualitySMax huR.le hu_fin)

private lemma tendsto_integral_exp_zero_right {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hpos : 0 < dualitySMax P₁ E) :
    Tendsto (fun s : ℝ ↦ ∫ ω, Real.exp (-s * logVal E ω) ∂P₁) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨s₀, hs₀, hs₀_lt⟩ := exists_pos_lt_dualitySMax hpos
  have hint₀ := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s₀).mp
    (negLogMGF_ne_top_of_lt_dualitySMax hE hE_ae hs₀.le hs₀_lt)
  have h1 := tendsto_integral_filter_of_dominated_convergence
    (bound := fun ω ↦ 1 + Real.exp (-s₀ * logVal E ω))
    (F := fun s ω ↦ Real.exp (-s * logVal E ω))
    (f := fun _ ↦ (1 : ℝ)) (l := 𝓝[>] 0)
    (Eventually.of_forall fun s ↦
      (measurable_exp.comp ((measurable_logVal hE).const_mul (-s))).aestronglyMeasurable)
    (by
      filter_upwards [Ioo_mem_nhdsGT hs₀] with s ⟨hs_gt, hs_lt⟩
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rcases le_total 0 (logVal E ω) with hx | hx
      · have hle1 : Real.exp (-s * logVal E ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith [Real.exp_pos (-s₀ * logVal E ω)]
      · have hles : Real.exp (-s * logVal E ω) ≤ Real.exp (-s₀ * logVal E ω) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith)
    ((integrable_const 1).add hint₀)
    (ae_of_all _ fun ω ↦ by
      have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s * logVal E ω)) := by fun_prop
      simpa using (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto)
  simpa using h1

/-- Right-continuity of `Λ` at `0⁺` whenever `s_max > 0`. -/
theorem tendsto_negLogMGF_zero_right {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hpos : 0 < dualitySMax P₁ E) :
    Tendsto (fun s : ℝ ↦ (negLogMGF P₁ E s).toReal) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨s₀, hs₀, hs₀_lt⟩ := exists_pos_lt_dualitySMax hpos
  have hev : (fun s : ℝ ↦ (negLogMGF P₁ E s).toReal) =ᶠ[𝓝[>] 0]
      fun s ↦ Real.log (∫ ω, Real.exp (-s * logVal E ω) ∂P₁) := by
    filter_upwards [Ioo_mem_nhdsGT hs₀] with s ⟨hs_gt, hs_lt⟩
    have hs_lt' : ENNReal.ofReal s < dualitySMax P₁ E :=
      ((ENNReal.ofReal_lt_ofReal_iff hs₀).mpr hs_lt).trans hs₀_lt
    rw [negLogMGF_eq_coe_log_integral hE hE_ae
      (negLogMGF_ne_top_of_lt_dualitySMax hE hE_ae hs_gt.le hs_lt'), EReal.toReal_coe]
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (∫ ω, Real.exp (-s * logVal E ω) ∂P₁))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (tendsto_integral_exp_zero_right hE hE_ae hpos)
  exact hlog.congr' hev.symm

/-- Right-limit of the tilted mean `m(0⁺) = μ` (`prp:duality`, Step 2), holding both when
`μ < +∞` and when `μ = +∞`. -/
theorem tendsto_tiltedMean_zero_right {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤)
    (hpos : 0 < dualitySMax P₁ E) :
    Tendsto (tiltedMean P₁ E) (𝓝[>] 0) (𝓝 (extExpectation P₁ (logVal E))) := by
  obtain ⟨s₀, hs₀, hs₀_lt⟩ := exists_pos_lt_dualitySMax hpos
  have hs₀_int := mem_interior_integrableExpSet_of_pos_lt_dualitySMax hE hE_ae hs₀ hs₀_lt
  have habs_int : Integrable (fun ω ↦ |logVal E ω| * Real.exp (-s₀ * logVal E ω)) P₁ := by
    have h := integrable_rpow_abs_mul_exp_of_mem_interior_integrableExpSet hs₀_int
      (p := 1) zero_le_one
    simpa [abs_neg, mul_neg, neg_mul] using h
  have hZ := tendsto_integral_exp_zero_right hE hE_ae hpos
  let Xp : Ω → ℝ := fun ω ↦ max (logVal E ω) 0
  let Xn : Ω → ℝ := fun ω ↦ max (-logVal E ω) 0
  have hXp_meas : Measurable Xp := (measurable_logVal hE).max measurable_const
  have hXn_meas : Measurable Xn := (measurable_logVal hE).neg.max measurable_const
  have hXn_int : Integrable Xn P₁ := by
    refine integrable_of_lintegral_pos_neg_lt_top hXn_meas.aemeasurable ?_ ?_
    · refine (lintegral_mono fun ω ↦ ?_).trans_lt hX_neg
      rcases le_total (-logVal E ω) 0 with h | h
      · simp [Xn, max_eq_right h, ENNReal.ofReal_of_nonpos h]
      · simp [Xn, max_eq_left h]
    · have h0 : ∀ ω, ENNReal.ofReal (-Xn ω) = 0 := fun ω ↦
        ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (le_max_right _ _))
      simp [h0]
  have hXn_tend : Tendsto (fun s : ℝ ↦ ∫ ω, Xn ω * Real.exp (-s * logVal E ω) ∂P₁)
      (𝓝[>] 0) (𝓝 (∫ ω, Xn ω ∂P₁)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun ω ↦ |logVal E ω| * Real.exp (-s₀ * logVal E ω))
      (Eventually.of_forall fun s ↦
        (hXn_meas.mul (measurable_exp.comp
          ((measurable_logVal hE).const_mul (-s)))).aestronglyMeasurable)
      ?_ habs_int (ae_of_all _ fun ω ↦ by
        have hc : Continuous (fun s : ℝ ↦ Xn ω * Real.exp (-s * logVal E ω)) := by fun_prop
        simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto)
    filter_upwards [Ioo_mem_nhdsGT hs₀] with s ⟨hs_gt, hs_lt⟩
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
    rcases le_total 0 (logVal E ω) with hx | hx
    · rw [max_eq_right (neg_nonpos.mpr hx), zero_mul]
      exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    · rw [max_eq_left (neg_nonneg.mpr hx), ← abs_of_nonpos hx]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)
  have hsplit : ∀ s : ℝ, 0 < s → s < s₀ →
      tiltedMean P₁ E s = (((∫ ω, Xp ω * Real.exp (-s * logVal E ω) ∂P₁ -
        ∫ ω, Xn ω * Real.exp (-s * logVal E ω) ∂P₁) /
        ∫ ω, Real.exp (-s * logVal E ω) ∂P₁ : ℝ) : EReal) := fun s hs_gt hs_lt ↦ by
    have hs_lt' : ENNReal.ofReal s < dualitySMax P₁ E :=
      ((ENNReal.ofReal_lt_ofReal_iff hs₀).mpr hs_lt).trans hs₀_lt
    have hs_int := mem_interior_integrableExpSet_of_pos_lt_dualitySMax hE hE_ae hs_gt hs_lt'
    have habs_s : Integrable (fun ω ↦ |logVal E ω| * Real.exp (-s * logVal E ω)) P₁ := by
      have h := integrable_rpow_abs_mul_exp_of_mem_interior_integrableExpSet hs_int
        (p := 1) zero_le_one
      simpa [abs_neg, mul_neg, neg_mul] using h
    have hXp_s : Integrable (fun ω ↦ Xp ω * Real.exp (-s * logVal E ω)) P₁ := by
      refine habs_s.mono' (hXp_meas.mul (measurable_exp.comp
        ((measurable_logVal hE).const_mul (-s)))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right
        (max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_pos _).le
    have hXn_s : Integrable (fun ω ↦ Xn ω * Real.exp (-s * logVal E ω)) P₁ := by
      refine habs_s.mono' (hXn_meas.mul (measurable_exp.comp
        ((measurable_logVal hE).const_mul (-s)))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right
        (max_le (neg_le_abs _) (abs_nonneg _)) (Real.exp_pos _).le
    have hXint := integrable_logVal_tiltedLaw_of_interior hE hE_ae hs_gt hs_lt'
    rw [tiltedMean_def, extExpectation_eq_coe_integral hXint, tiltedLaw_def, integral_tilted]
    congr 1
    have hsub : (fun ω ↦ (Real.exp (-s * logVal E ω) /
        ∫ x, Real.exp (-s * logVal E x) ∂P₁) • logVal E ω) =
        fun ω ↦ (Xp ω * Real.exp (-s * logVal E ω) - Xn ω * Real.exp (-s * logVal E ω)) /
          ∫ x, Real.exp (-s * logVal E x) ∂P₁ := by
      ext ω
      simp only [smul_eq_mul]
      have hdecomp : logVal E ω = Xp ω - Xn ω := by
        dsimp only [Xp, Xn]
        rcases le_total 0 (logVal E ω) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
      rw [hdecomp]; ring
    rw [hsub, integral_div, integral_sub hXp_s hXn_s]
  by_cases hXp_top : ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂P₁ = ⊤
  · rw [extExpectation_eq_top_of_lintegral_pos_eq_top hXp_top hX_neg,
      EReal.tendsto_nhds_top_iff_real]
    intro B
    set C : ℝ := ∫ ω, Xn ω ∂P₁ + 1
    set T : ℝ := max (2 * B + C + 1) (C + 1)
    let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      ENNReal.ofReal (Xp ω * Real.exp (-(s₀ / ((n : ℝ) + 2)) * logVal E ω))
    have hf_mono : Monotone f := fun m n hmn ω ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total (logVal E ω) 0 with hx | hx
      · simp [Xp, max_eq_right hx]
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_max_right _ _)
        have hdiv : s₀ / ((n : ℝ) + 2) ≤ s₀ / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left hs₀.le (by positivity) (by gcongr)
        nlinarith
    have hf_sup : (fun ω ↦ ⨆ n : ℕ, f n ω) = fun ω ↦ ENNReal.ofReal (logVal E ω) := by
      ext ω
      rcases le_total (logVal E ω) 0 with hx | hx
      · have h0 : ∀ n, f n ω = 0 := fun n ↦ by simp [f, Xp, hx]
        simp [h0, ENNReal.ofReal_of_nonpos hx]
      · have hXp_eq : Xp ω = logVal E ω := max_eq_left hx
        have ht : Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 (ENNReal.ofReal (logVal E ω))) := by
          refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
          have hdiv : Tendsto (fun n : ℕ ↦ -(s₀ / ((n : ℝ) + 2)) * logVal E ω) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ ↦ s₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using h1.neg.mul_const (logVal E ω)
          simpa [hXp_eq] using tendsto_const_nhds.mul (Real.continuous_exp.tendsto 0 |>.comp hdiv)
        exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hf_mono hmn ω) ht
    have hfm : ∀ n, Measurable (f n) := fun n ↦ ENNReal.measurable_ofReal.comp
      (hXp_meas.mul (measurable_exp.comp ((measurable_logVal hE).const_mul _)))
    have hsup_top : ⨆ n : ℕ, ∫⁻ ω, f n ω ∂P₁ = ⊤ := by
      rw [← lintegral_iSup hfm hf_mono, hf_sup, hXp_top]
    have hlt_sup : ENNReal.ofReal T < ⨆ n : ℕ, ∫⁻ ω, f n ω ∂P₁ := by
      rw [hsup_top]; exact ENNReal.ofReal_lt_top
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt_sup
    set sn : ℝ := s₀ / ((n : ℝ) + 2)
    have hsn_pos : 0 < sn := div_pos hs₀ (by positivity)
    have hsn_lt : sn < s₀ :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hevZ : ∀ᶠ s in 𝓝[>] 0,
        (1 / 2 : ℝ) < ∫ ω, Real.exp (-s * logVal E ω) ∂P₁ ∧
        ∫ ω, Real.exp (-s * logVal E ω) ∂P₁ < 2 :=
      (hZ.eventually (lt_mem_nhds (by norm_num))).and (hZ.eventually (gt_mem_nhds (by norm_num)))
    have hevXn : ∀ᶠ s in 𝓝[>] 0, ∫ ω, Xn ω * Real.exp (-s * logVal E ω) ∂P₁ < C :=
      hXn_tend.eventually (gt_mem_nhds (by linarith : ∫ ω, Xn ω ∂P₁ < C))
    filter_upwards [Ioo_mem_nhdsGT hsn_pos, hevZ, hevXn] with s ⟨hs_gt, hs_lt_sn⟩ ⟨hZlo, hZhi⟩ hXnhi
    have hs_lt_s₀ : s < s₀ := lt_trans hs_lt_sn hsn_lt
    rw [hsplit s hs_gt hs_lt_s₀, EReal.coe_lt_coe_iff]
    have hs_lt' : ENNReal.ofReal s < dualitySMax P₁ E :=
      ((ENNReal.ofReal_lt_ofReal_iff hs₀).mpr hs_lt_s₀).trans hs₀_lt
    have hs_int := mem_interior_integrableExpSet_of_pos_lt_dualitySMax hE hE_ae hs_gt hs_lt'
    have hXp_s : Integrable (fun ω ↦ Xp ω * Real.exp (-s * logVal E ω)) P₁ := by
      have habs_s : Integrable (fun ω ↦ |logVal E ω| * Real.exp (-s * logVal E ω)) P₁ := by
        have h := integrable_rpow_abs_mul_exp_of_mem_interior_integrableExpSet hs_int
          (p := 1) zero_le_one
        simpa [abs_neg, mul_neg, neg_mul] using h
      refine habs_s.mono' (hXp_meas.mul (measurable_exp.comp
        ((measurable_logVal hE).const_mul (-s)))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right
        (max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_pos _).le
    have hXp_ge : T ≤ ∫ ω, Xp ω * Real.exp (-s * logVal E ω) ∂P₁ := by
      have hlin_le : ∫⁻ ω, f n ω ∂P₁ ≤
          ∫⁻ ω, ENNReal.ofReal (Xp ω * Real.exp (-s * logVal E ω)) ∂P₁ := by
        refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
        rcases le_total (logVal E ω) 0 with hx | hx
        · simp [Xp, max_eq_right hx]
        · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (le_max_right _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal hXp_s
        (ae_of_all _ fun _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)] at hlin_le
      exact (ENNReal.ofReal_le_ofReal_iff
        (integral_nonneg fun _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)).mp
        (hn.le.trans hlin_le)
    have hnum_pos : 0 < ∫ ω, Xp ω * Real.exp (-s * logVal E ω) ∂P₁ -
        ∫ ω, Xn ω * Real.exp (-s * logVal E ω) ∂P₁ := by
      have : C + 1 ≤ T := le_max_right _ _
      linarith
    have hZpos : 0 < ∫ ω, Real.exp (-s * logVal E ω) ∂P₁ := by linarith
    rw [lt_div_iff₀ hZpos]
    have h2B : 2 * B + C + 1 ≤ T := le_max_left _ _
    rcases le_total B 0 with hB | hB
    · nlinarith
    · nlinarith
  · have hXp_lt : ∫⁻ ω, ENNReal.ofReal (logVal E ω) ∂P₁ < ⊤ := lt_top_iff_ne_top.mpr hXp_top
    have hX_int : Integrable (logVal E) P₁ :=
      integrable_of_lintegral_pos_neg_lt_top (measurable_logVal hE).aemeasurable hXp_lt hX_neg
    have hXp_int : Integrable Xp P₁ := by
      refine hX_int.norm.mono' hXp_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hXp_tend : Tendsto (fun s : ℝ ↦ ∫ ω, Xp ω * Real.exp (-s * logVal E ω) ∂P₁)
        (𝓝[>] 0) (𝓝 (∫ ω, Xp ω ∂P₁)) := by
      refine tendsto_integral_filter_of_dominated_convergence (bound := Xp)
        (Eventually.of_forall fun s ↦
          (hXp_meas.mul (measurable_exp.comp
            ((measurable_logVal hE).const_mul (-s)))).aestronglyMeasurable)
        ?_ hXp_int (ae_of_all _ fun ω ↦ by
          have hc : Continuous (fun s : ℝ ↦ Xp ω * Real.exp (-s * logVal E ω)) := by fun_prop
          simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto)
      filter_upwards [Ioo_mem_nhdsGT hs₀] with s ⟨hs_gt, _⟩
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
      rcases le_total (logVal E ω) 0 with hx | hx
      · simp [Xp, max_eq_right hx]
      · exact mul_le_of_le_one_right (le_max_right _ _) (Real.exp_le_one_iff.mpr (by nlinarith))
    have hlimR : Tendsto (fun s : ℝ ↦
        (∫ ω, Xp ω * Real.exp (-s * logVal E ω) ∂P₁ -
          ∫ ω, Xn ω * Real.exp (-s * logVal E ω) ∂P₁) /
          ∫ ω, Real.exp (-s * logVal E ω) ∂P₁)
        (𝓝[>] 0) (𝓝 (∫ ω, logVal E ω ∂P₁)) := by
      have hsub := (hXp_tend.sub hXn_tend).div hZ one_ne_zero
      rw [div_one, ← integral_sub hXp_int hXn_int] at hsub
      have hsub_eq : ∫ ω, (Xp ω - Xn ω) ∂P₁ = ∫ ω, logVal E ω ∂P₁ := by
        congr 1 with ω
        dsimp only [Xp, Xn]
        rcases le_total 0 (logVal E ω) with hx | hx
        · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
        · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
      rwa [hsub_eq] at hsub
    rw [extExpectation_eq_coe_integral hX_int]
    have hcoe := EReal.tendsto_coe.mpr hlimR
    refine hcoe.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs₀] with s ⟨hs_gt, hs_lt⟩
    exact (hsplit s hs_gt hs_lt).symm

/-- **Tail-rate estimate** (`eq:tailrate`, Steps 6 and 8): if `Λ(s₀ + δ / 2) = ⊤` for `s₀ ≥ 0`
and `δ > 0`, then for every threshold `M₀ : ℝ` there exists `M ≥ M₀` with positive lower-tail
probability satisfying `-log P₁(log E ≤ -M) ≤ (s₀ + δ) * M`. -/
theorem exists_tail_ge_of_negLogMGF_eq_top {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {s₀ δ : ℝ} (hs₀ : 0 ≤ s₀) (hδ : 0 < δ)
    (htop : negLogMGF P₁ E (s₀ + δ / 2) = ⊤) (M₀ : ℝ) :
    ∃ M : ℝ, M₀ ≤ M ∧ 0 < P₁ {ω | logVal E ω ≤ -M} ∧
      -Real.log (P₁.real {ω | logVal E ω ≤ -M}) ≤ (s₀ + δ) * M := by
  by_contra hnone
  push Not at hnone
  set N₀ : ℝ := max M₀ 0
  have hN₀_ge : M₀ ≤ N₀ := le_max_left _ _
  have htail : ∀ M : ℝ, N₀ ≤ M →
      P₁ {ω | logVal E ω ≤ -M} ≤ ENNReal.ofReal (Real.exp (-(s₀ + δ) * M)) := fun M hM ↦ by
    have hspec := hnone M (hN₀_ge.trans hM)
    rcases eq_zero_or_pos (P₁ {ω | logVal E ω ≤ -M}) with h0 | hpos
    · rw [h0]; exact zero_le
    · have hlog := hspec hpos
      have hreal_pos : 0 < P₁.real {ω | logVal E ω ≤ -M} :=
        ENNReal.toReal_pos hpos.ne' (measure_ne_top P₁ _)
      have hle : P₁.real {ω | logVal E ω ≤ -M} ≤ Real.exp (-(s₀ + δ) * M) := by
        rw [← Real.log_le_iff_le_exp hreal_pos]
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top P₁ _)]
      exact ENNReal.ofReal_le_ofReal hle
  set s : ℝ := s₀ + δ / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  let B : Set Ω := {ω | -N₀ < logVal E ω}
  let A : ℕ → Set Ω := fun k ↦
    {ω | -(N₀ + (k : ℝ) + 1) < logVal E ω ∧ logVal E ω ≤ -(N₀ + (k : ℝ))}
  have hcov : univ ⊆ B ∪ ⋃ k : ℕ, A k := fun ω _ ↦ by
    by_cases hB : -N₀ < logVal E ω
    · exact Or.inl hB
    · refine Or.inr (mem_iUnion.mpr ?_)
      have hle : logVal E ω ≤ -N₀ := not_lt.mp hB
      have hnonneg : 0 ≤ -N₀ - logVal E ω := by linarith
      refine ⟨⌊-N₀ - logVal E ω⌋₊, ?_, ?_⟩
      · have := Nat.lt_floor_add_one (-N₀ - logVal E ω)
        linarith
      · have := Nat.floor_le hnonneg
        linarith
  have hB_bound : ∫⁻ ω in B, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁ ≤
      ENNReal.ofReal (Real.exp (s * N₀)) := by
    calc ∫⁻ ω in B, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁
        ≤ ∫⁻ _ω in B, ENNReal.ofReal (Real.exp (s * N₀)) ∂P₁ :=
          setLIntegral_mono_ae (measurable_const.aemeasurable)
            (ae_of_all _ fun ω (hω : -N₀ < logVal E ω) ↦
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith)))
      _ = ENNReal.ofReal (Real.exp (s * N₀)) * P₁ B := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp (s * N₀)) * 1 := mul_le_mul_right prob_le_one _
      _ = ENNReal.ofReal (Real.exp (s * N₀)) := mul_one _
  have hAk_bound : ∀ k : ℕ, ∫⁻ ω in A k, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁ ≤
      ENNReal.ofReal (Real.exp (s - δ / 2 * N₀)) *
        (ENNReal.ofReal (Real.exp (-(δ / 2)))) ^ k := fun k ↦ by
    have hsub : A k ⊆ {ω | logVal E ω ≤ -(N₀ + (k : ℝ))} := fun _ h ↦ h.2
    have hPAk : P₁ (A k) ≤ ENNReal.ofReal (Real.exp (-(s₀ + δ) * (N₀ + (k : ℝ)))) :=
      (measure_mono hsub).trans (htail (N₀ + (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    calc ∫⁻ ω in A k, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁
        ≤ ∫⁻ _ω in A k, ENNReal.ofReal (Real.exp (s * (N₀ + (k : ℝ) + 1))) ∂P₁ :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (ae_of_all _ fun ω hω ↦
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hω.1])))
      _ = ENNReal.ofReal (Real.exp (s * (N₀ + (k : ℝ) + 1))) * P₁ (A k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp (s * (N₀ + (k : ℝ) + 1))) *
            ENNReal.ofReal (Real.exp (-(s₀ + δ) * (N₀ + (k : ℝ)))) :=
          mul_le_mul_right hPAk _
      _ = ENNReal.ofReal (Real.exp (s - δ / 2 * N₀)) *
            (ENNReal.ofReal (Real.exp (-(δ / 2)))) ^ k := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add,
            ← Real.exp_add]
          congr 2; dsimp only [s]; ring
  have hgeom_lt : ∑' k : ℕ, (ENNReal.ofReal (Real.exp (-(δ / 2)))) ^ k < ⊤ := by
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr ?_)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hfin : ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁ < ⊤ := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁
        = ∫⁻ ω in univ, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁ :=
          (setLIntegral_univ _).symm
      _ ≤ ∫⁻ ω in B ∪ ⋃ k : ℕ, A k, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁ :=
          lintegral_mono_set hcov
      _ ≤ ∫⁻ ω in B, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁ +
            ∫⁻ ω in ⋃ k : ℕ, A k, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁ :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (Real.exp (s * N₀)) +
            ∑' k : ℕ, ∫⁻ ω in A k, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ∂P₁ :=
          add_le_add hB_bound (lintegral_iUnion_le _ _)
      _ ≤ ENNReal.ofReal (Real.exp (s * N₀)) +
            ∑' k : ℕ, ENNReal.ofReal (Real.exp (s - δ / 2 * N₀)) *
              (ENNReal.ofReal (Real.exp (-(δ / 2)))) ^ k :=
          add_le_add le_rfl (tsum_le_tsum hAk_bound)
      _ = ENNReal.ofReal (Real.exp (s * N₀)) +
            ENNReal.ofReal (Real.exp (s - δ / 2 * N₀)) *
              ∑' k : ℕ, (ENNReal.ofReal (Real.exp (-(δ / 2)))) ^ k := by
          rw [ENNReal.tsum_mul_left]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgeom_lt⟩
  have hne : negLogMGF P₁ E s ≠ ⊤ := by
    rw [negLogMGF_def, ne_eq, ENNReal.log_eq_top_iff, lintegral_rpow_neg_eq_lintegral_exp hE_ae]
    exact hfin.ne
  exact hne htop

end Asymptotics

/-! ### Boundary cases (a), (b), and (c) (Steps 4–5) -/

section BoundaryCases

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Duality, part (a)** (`prp:duality`(a), Step 4a): if `c ≥ μ = E_{P₁}[log E]`, then
`𝒥(c) = 𝒟(c) = 0`, attained uniquely at `Q = P₁`. -/
theorem duality_of_le_mean {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤) {c : ℝ}
    (hc : extExpectation P₁ (logVal E) ≤ (c : EReal)) :
    P₁ ∈ dualityAdmissibleSet P₁ E c ∧
      dualityDual P₁ E c = 0 ∧
      infoProjection P₁ E c = 0 ∧
      klDiv P₁ P₁ = infoProjection P₁ E c ∧
      ∀ Q ∈ dualityAdmissibleSet P₁ E c, klDiv Q P₁ = infoProjection P₁ E c → Q = P₁ := by
  have hint := integrable_of_extExpectation_lt_top (measurable_logVal hE).aemeasurable hX_neg
    (hc.trans_lt (EReal.coe_lt_top c))
  have hmem : P₁ ∈ dualityAdmissibleSet P₁ E c :=
    mem_dualityAdmissibleSet_iff.mpr ⟨inferInstance, Measure.AbsolutelyContinuous.rfl,
      lintegral_ofReal_lt_top_of_integrable hint, hc⟩
  have hD0 : infoProjection P₁ E c = 0 :=
    nonpos_iff_eq_zero.mp ((infoProjection_le_klDiv hmem).trans_eq (klDiv_self P₁))
  have hJ0 : dualityDual P₁ E c = 0 :=
    nonpos_iff_eq_zero.mp ((dualityDual_le_infoProjection hE hE_ae c).trans_eq hD0)
  refine ⟨hmem, hJ0, hD0, by simp [hD0], fun Q hQ hQmin ↦ ?_⟩
  obtain ⟨_, _, _, _⟩ := mem_dualityAdmissibleSet_iff.mp hQ
  rw [hD0, klDiv_eq_zero_iff] at hQmin
  exact hQmin

/-- **Duality, part (b)** (`prp:duality`(b), Step 4b): if `c < x₀ = P₁-ess inf (log E)`, then
`𝒜_c = ∅` and `𝒥(c) = 𝒟(c) = ⊤`. -/
theorem duality_of_lt_essInfLog {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) {c : ℝ}
    (hc : (c : EReal) < essInfLog P₁ E) :
    dualityAdmissibleSet P₁ E c = ∅ ∧
      dualityDual P₁ E c = ⊤ ∧
      infoProjection P₁ E c = ⊤ := by
  have hlt_top := essInfLog_lt_top hE_ae
  have hne_bot : essInfLog P₁ E ≠ ⊥ := (bot_le.trans_lt hc).ne'
  set x₀ : ℝ := (essInfLog P₁ E).toReal
  have hx₀ : (x₀ : EReal) = essInfLog P₁ E := EReal.coe_toReal hlt_top.ne hne_bot
  have hcx₀ : c < x₀ := EReal.coe_lt_coe_iff.mp (hx₀.symm ▸ hc)
  have hae : ∀ᵐ ω ∂P₁, x₀ ≤ logVal E ω := by
    filter_upwards [ae_essInfLog_le_coe_logVal hE_ae] with ω hω
    rwa [← hx₀, EReal.coe_le_coe_iff] at hω
  have hempty : dualityAdmissibleSet P₁ E c = ∅ := by
    ext Q
    simp only [mem_dualityAdmissibleSet_iff, mem_empty_iff_false, iff_false]
    rintro ⟨_, hac, hp, hle⟩
    have haeQ : ∀ᵐ ω ∂Q, x₀ ≤ logVal E ω := hac.ae_le hae
    have hn : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂Q < ⊤ :=
      (lintegral_mono_ae (haeQ.mono fun _ h ↦
        ENNReal.ofReal_le_ofReal (neg_le_neg h))).trans_lt (by simp)
    have hint := integrable_of_lintegral_pos_neg_lt_top (measurable_logVal hE).aemeasurable hp hn
    rw [extExpectation_eq_coe_integral hint, EReal.coe_le_coe_iff] at hle
    have hge : x₀ ≤ ∫ ω, logVal E ω ∂Q := by
      have := integral_mono_ae (integrable_const x₀) hint haeQ
      simpa using this
    linarith
  have hDtop : infoProjection P₁ E c = ⊤ := by simp [infoProjection_def, hempty]
  have hJtop : dualityDual P₁ E c = ⊤ := by
    rw [dualityDual_def]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    set s : ℝ := (r : ℝ) / (x₀ - c)
    have hs0 : 0 ≤ s := div_nonneg r.coe_nonneg (sub_pos.mpr hcx₀).le
    have hs_fin : negLogMGF P₁ E s ≠ ⊤ := by
      rw [negLogMGF_ne_top_iff_integrable_exp hE hE_ae]
      refine Integrable.of_mem_Icc 0 (Real.exp (-s * x₀))
        (measurable_exp.comp ((measurable_logVal hE).const_mul (-s))).aemeasurable ?_
      filter_upwards [hae] with ω hω
      exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by nlinarith)⟩
    have hΛ_le : (negLogMGF P₁ E s).toReal ≤ -s * x₀ := by
      have hint := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hs_fin
      rw [negLogMGF_eq_coe_log_integral hE hE_ae hs_fin, EReal.toReal_coe]
      have h1 : ∫ ω, Real.exp (-s * logVal E ω) ∂P₁ ≤ Real.exp (-s * x₀) :=
        (integral_mono_ae hint (integrable_const (Real.exp (-s * x₀)))
          (hae.mono fun _ h ↦ Real.exp_le_exp.mpr (by nlinarith))).trans_eq (by simp)
      exact (Real.log_le_log (integral_exp_pos hint) h1).trans_eq (Real.log_exp _)
    refine le_trans ?_ (le_iSup₂_of_le s ⟨hs0, hs_fin⟩ le_rfl)
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul : s * (x₀ - c) = (r : ℝ) := div_mul_cancel₀ _ (sub_pos.mpr hcx₀).ne'
    linarith
  exact ⟨hempty, hJtop, hDtop⟩

end BoundaryCases

end Papers.arxiv_2609_27766
