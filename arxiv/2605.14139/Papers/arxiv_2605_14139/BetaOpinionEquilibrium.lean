module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abu Safyan Ali, Elisa Calzola, Giacomo
   Dimarco, Lorenzo Pareschi, Thomas Rey, "How opinions shape epidemics: a graphon-based kinetic
   approach", arXiv:2605.14139 (v1), https://arxiv.org/abs/2605.14139. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14139.OpinionDynamics
public import PaperLib.Probability.Distributions.FourParamBeta
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Beta Local Opinion Equilibrium and Stationary Fokker--Planck State

Formalization of the Beta-type local opinion equilibrium distribution `\mathcal{B}_\lambda(w)` on
`[-1, 1]`, its four-parameter Beta probability measure and exact moments, its zero-flux stationary
Fokker--Planck property for `\lambda = \sigma^2 / \alpha` and `D(w) = \sqrt{1 - w^2}`, and the
second-moment closure identities from Abu Safyan Ali, Elisa Calzola, Giacomo Dimarco, Lorenzo
Pareschi, and Thomas Rey, *How opinions shape epidemics: a graphon-based kinetic approach*
(`arXiv:2605.14139v1`, Appendix lines 1911--1964), under standard Lean axioms.

## Main declarations

* `opinionBetaPDF`, `opinionBetaMeasure`, `isProbabilityMeasure_opinionBetaMeasure`,
  `opinionBetaMeasure_eq_withDensity`, `opinionBetaPDF_pos`: Beta-type local opinion equilibrium
  density and probability measure on `[-1, 1]` realized as a four-parameter Beta law
  `fourParamBetaMeasure ((1 + m) / λ) ((1 - m) / λ) (-1) 1`, with strict interior positivity.
* `integral_opinionBetaPDF_eq_one`, `integral_mul_opinionBetaPDF_eq_mean`,
  `integral_sq_mul_opinionBetaPDF_eq`: exact zeroth, first, and second moment integrals of
  `opinionBetaPDF` over `[-1, 1]`.
* `opinionFPFlux_opinionBetaPDF_eq_zero`, `opinionFPOp_opinionBetaPDF_eq_zero`,
  `tendsto_one_sub_sq_mul_opinionBetaPDF_at_boundaries`: vanishing Fokker--Planck probability
  flux, exact stationary Fokker--Planck equation on `(-1, 1)` for `\lambda = \sigma^2 / \alpha`,
  and boundary vanishing of `(1 - w^2) \mathcal{B}_\lambda(w)` as `w \to \pm 1^\mp`.
* `closedBetaSecondMoment`, `mean_sq_sub_betaSecondMoment`, `betaClosure_upper_eq`,
  `betaClosure_upper_nonpos`, `betaClosure_lower_eq`, `betaClosure_lower_nonneg`: Beta-closure
  second-moment formula and algebraic sign identities for macroscopic boundary inwardness.
* `betaOpinionEquilibrium_witness`: concrete non-vacuity witness on `m = -1 / 2`, `α = 1`,
  `σ = 1 / 10`, and `c = 1`.

## Source correspondence

* Beta local opinion equilibrium, exact moments, and `\lambda = \sigma^2 / \alpha` steady-state
  consistency: Appendix (`arXiv:2605.14139v1`, lines 1912--1964).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_2605_14139

/-! ### 1. Beta-Type Local Opinion Equilibrium Density and Measure -/

/-- Beta-type local opinion equilibrium probability density `\mathcal{B}_\lambda(w)` on `[-1, 1]`
with mean `m ∈ (-1, 1)` and self-thinking ratio `lam > 0`. -/
noncomputable def opinionBetaPDF (m lam w : ℝ) : ℝ :=
  if -1 < w ∧ w < 1 then
    ((1 + w) ^ ((1 + m) / lam - 1) * (1 - w) ^ ((1 - m) / lam - 1)) /
      ((2 : ℝ) ^ (2 / lam - 1) * ProbabilityTheory.beta ((1 + m) / lam) ((1 - m) / lam))
  else 0

/-- Unfolded piecewise formula for `opinionBetaPDF`. -/
theorem opinionBetaPDF_def (m lam w : ℝ) :
    opinionBetaPDF m lam w =
      if -1 < w ∧ w < 1 then
        ((1 + w) ^ ((1 + m) / lam - 1) * (1 - w) ^ ((1 - m) / lam - 1)) /
          ((2 : ℝ) ^ (2 / lam - 1) * ProbabilityTheory.beta ((1 + m) / lam) ((1 - m) / lam))
      else 0 := rfl

/-- Explicit interior formula for `opinionBetaPDF` when `w ∈ (-1, 1)`. -/
theorem opinionBetaPDF_of_mem {m lam w : ℝ} (hw : -1 < w ∧ w < 1) :
    opinionBetaPDF m lam w =
      ((1 + w) ^ ((1 + m) / lam - 1) * (1 - w) ^ ((1 - m) / lam - 1)) /
        ((2 : ℝ) ^ (2 / lam - 1) * ProbabilityTheory.beta ((1 + m) / lam) ((1 - m) / lam)) := by
  rw [opinionBetaPDF_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hw).elim

/-- Outside `(-1, 1)`, `opinionBetaPDF` vanishes. -/
@[simp]
theorem opinionBetaPDF_of_not_mem {m lam w : ℝ} (hw : ¬ (-1 < w ∧ w < 1)) :
    opinionBetaPDF m lam w = 0 := by
  rw [opinionBetaPDF_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hw h).elim

/-- Nonnegativity of `opinionBetaPDF` everywhere on `ℝ` for `m ∈ (-1, 1)` and `lam > 0`. -/
theorem opinionBetaPDF_nonneg {m lam : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) (hlam : 0 < lam) (w : ℝ) :
    0 ≤ opinionBetaPDF m lam w := by
  rw [opinionBetaPDF_def]
  split_ifs with hw
  · have hp : 0 < (1 + m) / lam := div_pos (by linarith [hm.1]) hlam
    have hq : 0 < (1 - m) / lam := div_pos (by linarith [hm.2]) hlam
    have hbeta := ProbabilityTheory.beta_pos hp hq
    have h1w : 0 ≤ 1 + w := by linarith [hw.1]
    have hw1 : 0 ≤ 1 - w := by linarith [hw.2]
    positivity
  · exact le_rfl

/-- Strict positivity of `opinionBetaPDF` on the open opinion interval `(-1, 1)`. -/
theorem opinionBetaPDF_pos {m lam w : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) (hlam : 0 < lam)
    (hw : w ∈ Ioo (-1 : ℝ) 1) :
    0 < opinionBetaPDF m lam w := by
  rw [opinionBetaPDF_of_mem hw]
  have hp : 0 < (1 + m) / lam := div_pos (by linarith [hm.1]) hlam
  have hq : 0 < (1 - m) / lam := div_pos (by linarith [hm.2]) hlam
  have hbeta : 0 < ProbabilityTheory.beta ((1 + m) / lam) ((1 - m) / lam) :=
    ProbabilityTheory.beta_pos hp hq
  have h1w : 0 < 1 + w := by linarith [hw.1]
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  positivity

/-- Borel measurability of `opinionBetaPDF m lam`. -/
@[fun_prop]
theorem measurable_opinionBetaPDF (m lam : ℝ) : Measurable (opinionBetaPDF m lam) := by
  change Measurable (fun w : ℝ ↦ if w ∈ Ioo (-1 : ℝ) 1 then
    ((1 + w) ^ ((1 + m) / lam - 1) * (1 - w) ^ ((1 - m) / lam - 1)) /
      ((2 : ℝ) ^ (2 / lam - 1) * ProbabilityTheory.beta ((1 + m) / lam) ((1 - m) / lam))
    else 0)
  exact Measurable.ite measurableSet_Ioo (by fun_prop) (by fun_prop)

/-- Four-parameter Beta probability measure on `[-1, 1]` corresponding to `opinionBetaPDF`. -/
noncomputable def opinionBetaMeasure (m lam : ℝ) : Measure ℝ :=
  ProbabilityTheory.fourParamBetaMeasure ((1 + m) / lam) ((1 - m) / lam) (-1) 1

/-- Unfolded definition of `opinionBetaMeasure` as a `fourParamBetaMeasure` on `[-1, 1]`. -/
theorem opinionBetaMeasure_def (m lam : ℝ) :
    opinionBetaMeasure m lam =
      ProbabilityTheory.fourParamBetaMeasure ((1 + m) / lam) ((1 - m) / lam) (-1) 1 := rfl

/-- For `m ∈ (-1, 1)` and `lam > 0`, `opinionBetaMeasure m lam` is a probability measure. -/
theorem isProbabilityMeasure_opinionBetaMeasure {m lam : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1)
    (hlam : 0 < lam) : IsProbabilityMeasure (opinionBetaMeasure m lam) :=
  ProbabilityTheory.isProbabilityMeasure_fourParamBetaMeasure
    (div_pos (by linarith [hm.1]) hlam) (div_pos (by linarith [hm.2]) hlam) (-1) 1

private lemma affineDensity_betaPDF_eq_opinionBetaPDF {m lam : ℝ} (hlam : 0 < lam) (w : ℝ) :
    TauCeti.Probability.affineDensity (-1) (1 - (-1)) (fun x ↦
      ENNReal.ofReal (ProbabilityTheory.betaPDFReal ((1 + m) / lam) ((1 - m) / lam) x)) w =
      ENNReal.ofReal (opinionBetaPDF m lam w) := by
  rw [TauCeti.Probability.affineDensity_apply, show |(1 - (-1 : ℝ))|⁻¹ = (1 / 2 : ℝ) by norm_num,
    show (w - (-1 : ℝ)) / (1 - (-1 : ℝ)) = (w + 1) / 2 by ring, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [ProbabilityTheory.betaPDFReal, opinionBetaPDF_def]
  have hiff : (0 < (w + 1) / 2 ∧ (w + 1) / 2 < 1) ↔ (-1 < w ∧ w < 1) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hw : -1 < w ∧ w < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hw)).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hw).elim]
    set p : ℝ := (1 + m) / lam
    set q : ℝ := (1 - m) / lam
    have hp1 : ((w + 1) / 2) ^ (p - 1) = (1 + w) ^ (p - 1) / (2 : ℝ) ^ (p - 1) := by
      rw [show (w + 1) / 2 = (1 + w) / 2 by ring]
      exact Real.div_rpow (by linarith [hw.1]) (by norm_num) (p - 1)
    have hq1 : (1 - (w + 1) / 2) ^ (q - 1) = (1 - w) ^ (q - 1) / (2 : ℝ) ^ (q - 1) := by
      rw [show 1 - (w + 1) / 2 = (1 - w) / 2 by ring]
      exact Real.div_rpow (by linarith [hw.2]) (by norm_num) (q - 1)
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (2 / lam - 1) := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      calc
        (2 : ℝ) * (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (q - 1)
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (q - 1) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + (p - 1) + (q - 1)) := by
            rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
        _ = (2 : ℝ) ^ (2 / lam - 1) := by
            congr 1
            simp only [p, q]
            field_simp [hlam.ne']
            ring
    rw [hp1, hq1, ← h2pow]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hw (hiff.mp h)).elim,
      ite_eq_right_iff.mpr fun h ↦ (hw h).elim, mul_zero]

/-- Representation of `opinionBetaMeasure m lam` as Lebesgue measure weighted by
`opinionBetaPDF m lam`. -/
theorem opinionBetaMeasure_eq_withDensity {m lam : ℝ} (hlam : 0 < lam) :
    opinionBetaMeasure m lam =
      volume.withDensity (fun w ↦ ENNReal.ofReal (opinionBetaPDF m lam w)) := by
  rw [opinionBetaMeasure_def, ProbabilityTheory.fourParamBetaMeasure_def,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.map_affine_withDensity_volume _ (by norm_num : (1 - (-1 : ℝ)) ≠ 0)]
  exact withDensity_congr_ae
    (Filter.Eventually.of_forall (affineDensity_betaPDF_eq_opinionBetaPDF hlam))

/-! ### 2. Exact Moments and Beta Closure Identities -/

private lemma intervalIntegral_mul_opinionBetaPDF_eq {m lam : ℝ}
    (hm : m ∈ Ioo (-1 : ℝ) 1) (hlam : 0 < lam) (g : ℝ → ℝ) :
    ∫ w in (-1 : ℝ)..1, g w * opinionBetaPDF m lam w = ∫ w, g w ∂opinionBetaMeasure m lam := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw ↦ by
      rw [opinionBetaPDF_of_not_mem (fun h ↦ hw ⟨h.1, h.2.le⟩), mul_zero]),
    opinionBetaMeasure_eq_withDensity hlam, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_opinionBetaPDF m lam).aemeasurable
      (ae_of_all _ (opinionBetaPDF_nonneg hm hlam)) g]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by simp only [smul_eq_mul, mul_comm])

/-- Normalization of the Beta-type local opinion equilibrium density on `[-1, 1]`. -/
theorem integral_opinionBetaPDF_eq_one {m lam : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1) (hlam : 0 < lam) :
    ∫ w in (-1 : ℝ)..1, opinionBetaPDF m lam w = 1 := by
  rw [show (fun w : ℝ ↦ opinionBetaPDF m lam w) = fun w ↦ (1 : ℝ) * opinionBetaPDF m lam w
      from funext fun _ ↦ (one_mul _).symm,
    intervalIntegral_mul_opinionBetaPDF_eq hm hlam (fun _ ↦ 1)]
  have hProb : IsProbabilityMeasure (opinionBetaMeasure m lam) :=
    isProbabilityMeasure_opinionBetaMeasure hm hlam
  simp

/-- First moment of the Beta-type local opinion equilibrium density on `[-1, 1]`. -/
theorem integral_mul_opinionBetaPDF_eq_mean {m lam : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1)
    (hlam : 0 < lam) :
    ∫ w in (-1 : ℝ)..1, w * opinionBetaPDF m lam w = m := by
  rw [intervalIntegral_mul_opinionBetaPDF_eq hm hlam (fun w ↦ w), opinionBetaMeasure_def,
    ProbabilityTheory.integral_id_fourParamBetaMeasure
      (div_pos (by linarith [hm.1]) hlam) (div_pos (by linarith [hm.2]) hlam) (-1) 1]
  field_simp [hlam.ne']
  ring

/-- Second moment of the Beta-type local opinion equilibrium density on `[-1, 1]`. -/
theorem integral_sq_mul_opinionBetaPDF_eq {m lam : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1)
    (hlam : 0 < lam) :
    ∫ w in (-1 : ℝ)..1, w ^ 2 * opinionBetaPDF m lam w = (lam + 2 * m ^ 2) / (2 + lam) := by
  have hp : 0 < (1 + m) / lam := div_pos (by linarith [hm.1]) hlam
  have hq : 0 < (1 - m) / lam := div_pos (by linarith [hm.2]) hlam
  have hProb : IsProbabilityMeasure (opinionBetaMeasure m lam) :=
    isProbabilityMeasure_opinionBetaMeasure hm hlam
  have hMem : MemLp (id : ℝ → ℝ) 2 (opinionBetaMeasure m lam) := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [ProbabilityTheory.ae_mem_Icc_fourParamBetaMeasure
      (p := (1 + m) / lam) (q := (1 - m) / lam) (by norm_num : (-1 : ℝ) ≤ 1)] with w hw
    rw [id_eq, Real.norm_eq_abs, abs_le]
    exact hw
  have hMean : ∫ w, w ∂opinionBetaMeasure m lam = m := by
    rw [← intervalIntegral_mul_opinionBetaPDF_eq hm hlam (fun w ↦ w)]
    exact integral_mul_opinionBetaPDF_eq_mean hm hlam
  have h2lam : 2 + lam ≠ 0 := by linarith
  have hsum : (1 + m) / lam + (1 - m) / lam = 2 / lam := by field_simp [hlam.ne']; ring
  have hsum1 : (2 : ℝ) / lam + 1 = (2 + lam) / lam := by field_simp [hlam.ne']
  have hVarVal : ProbabilityTheory.variance id (opinionBetaMeasure m lam) =
      lam * (1 - m ^ 2) / (2 + lam) := by
    rw [opinionBetaMeasure_def, ProbabilityTheory.variance_id_fourParamBetaMeasure hp hq (-1) 1,
      hsum, hsum1]
    field_simp [hlam.ne', h2lam]
    ring
  rw [intervalIntegral_mul_opinionBetaPDF_eq hm hlam (fun w ↦ w ^ 2)]
  have hVarSub' : ProbabilityTheory.variance id (opinionBetaMeasure m lam) =
      (∫ w, w ^ 2 ∂opinionBetaMeasure m lam) - m ^ 2 := by
    simpa [hMean] using ProbabilityTheory.variance_eq_sub hMem
  have hSq : ∫ w, w ^ 2 ∂opinionBetaMeasure m lam =
      ProbabilityTheory.variance id (opinionBetaMeasure m lam) + m ^ 2 := by linarith
  rw [hSq, hVarVal]
  field_simp [h2lam]
  ring

/-- Beta-closure second opinion moment `q_S = (lamS + 2 * mS ^ 2) / (2 + lamS)`. -/
noncomputable def closedBetaSecondMoment (lamS mS : ℝ) : ℝ :=
  (lamS + 2 * mS ^ 2) / (2 + lamS)

/-- Unfolded formula for `closedBetaSecondMoment`. -/
theorem closedBetaSecondMoment_def (lamS mS : ℝ) :
    closedBetaSecondMoment lamS mS = (lamS + 2 * mS ^ 2) / (2 + lamS) := rfl

/-- Variance-closure difference identity `m ^ 2 - q_S = (lam / (2 + lam)) * (m ^ 2 - 1)`. -/
theorem mean_sq_sub_betaSecondMoment {m lam : ℝ} (hlam : lam ≠ -2) :
    m ^ 2 - (lam + 2 * m ^ 2) / (2 + lam) = (lam / (2 + lam)) * (m ^ 2 - 1) := by
  have h2lam : 2 + lam ≠ 0 := fun h ↦ hlam (by linarith)
  field_simp [h2lam]
  ring

/-- Algebraic factorization of `mS - q_S - (1 - mS)` at the upper opinion boundary. -/
theorem betaClosure_upper_eq {mS lamS : ℝ} (hlam : lamS ≠ -2) :
    mS - closedBetaSecondMoment lamS mS - (1 - mS) =
      (-2 * (1 - mS) ^ 2 - 2 * lamS * (1 - mS)) / (2 + lamS) := by
  have h2lam : 2 + lamS ≠ 0 := fun h ↦ hlam (by linarith)
  rw [closedBetaSecondMoment_def]
  field_simp [h2lam]
  ring

/-- Nonpositivity of `mS - q_S - (1 - mS)` for `lamS > 0` and `mS ≤ 1`. -/
theorem betaClosure_upper_nonpos {mS lamS : ℝ} (hlam : 0 < lamS) (hmS : mS ≤ 1) :
    mS - closedBetaSecondMoment lamS mS - (1 - mS) ≤ 0 := by
  rw [betaClosure_upper_eq (by linarith)]
  have h1m : 0 ≤ 1 - mS := sub_nonneg.mpr hmS
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (1 - mS)]) (by linarith)

/-- Algebraic factorization of `mS - q_S + (1 - mS)` at the lower opinion boundary. -/
theorem betaClosure_lower_eq {mS lamS : ℝ} (hlam : lamS ≠ -2) :
    mS - closedBetaSecondMoment lamS mS + (1 - mS) = 2 * (1 - mS ^ 2) / (2 + lamS) := by
  have h2lam : 2 + lamS ≠ 0 := fun h ↦ hlam (by linarith)
  rw [closedBetaSecondMoment_def]
  field_simp [h2lam]
  ring

/-- Nonnegativity of `mS - q_S + (1 - mS)` for `lamS > 0` and `mS ∈ [-1, 1]`. -/
theorem betaClosure_lower_nonneg {mS lamS : ℝ} (hlam : 0 < lamS) (hmS : mS ∈ Icc (-1 : ℝ) 1) :
    0 ≤ mS - closedBetaSecondMoment lamS mS + (1 - mS) := by
  rw [betaClosure_lower_eq (by linarith)]
  have hsq : mS ^ 2 ≤ 1 := by nlinarith [hmS.1, hmS.2]
  exact div_nonneg (by linarith) (by linarith)

/-! ### 3. Zero-Flux Stationary Fokker--Planck Property and Boundary Limits -/

private lemma one_sub_sq_mul_opinionBetaPDF_eq {m lam u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    (1 - u ^ 2) * opinionBetaPDF m lam u =
      ((1 + u) ^ ((1 + m) / lam) * (1 - u) ^ ((1 - m) / lam)) /
        ((2 : ℝ) ^ (2 / lam - 1) * ProbabilityTheory.beta ((1 + m) / lam) ((1 - m) / lam)) := by
  have h1u : 0 < 1 + u := by linarith [hu.1]
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  set p : ℝ := (1 + m) / lam
  set q : ℝ := (1 - m) / lam
  have hp_mul : (1 + u) * (1 + u) ^ (p - 1) = (1 + u) ^ p := by
    calc
      (1 + u) * (1 + u) ^ (p - 1)
          = (1 + u) ^ (1 : ℝ) * (1 + u) ^ (p - 1) := by rw [Real.rpow_one]
      _ = (1 + u) ^ (1 + (p - 1)) := (Real.rpow_add h1u 1 (p - 1)).symm
      _ = (1 + u) ^ p := by ring_nf
  have hq_mul : (1 - u) * (1 - u) ^ (q - 1) = (1 - u) ^ q := by
    calc
      (1 - u) * (1 - u) ^ (q - 1)
          = (1 - u) ^ (1 : ℝ) * (1 - u) ^ (q - 1) := by rw [Real.rpow_one]
      _ = (1 - u) ^ (1 + (q - 1)) := (Real.rpow_add hu1 1 (q - 1)).symm
      _ = (1 - u) ^ q := by ring_nf
  have h_fac : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
  rw [opinionBetaPDF_of_mem hu, h_fac]
  calc
    ((1 + u) * (1 - u)) *
        (((1 + u) ^ (p - 1) * (1 - u) ^ (q - 1)) /
          ((2 : ℝ) ^ (2 / lam - 1) * ProbabilityTheory.beta p q))
        = (((1 + u) * (1 + u) ^ (p - 1)) * ((1 - u) * (1 - u) ^ (q - 1))) /
            ((2 : ℝ) ^ (2 / lam - 1) * ProbabilityTheory.beta p q) := by ring
    _ = ((1 + u) ^ p * (1 - u) ^ q) /
          ((2 : ℝ) ^ (2 / lam - 1) * ProbabilityTheory.beta p q) := by rw [hp_mul, hq_mul]

/-- Zero-flux identity: for linear compromise drift `u ↦ c * (m - u)`, constant diffusion
intensity `c`, boundary-vanishing diffusion `u ↦ √(1 - u ^ 2)`, and self-thinking ratio
`σ ^ 2 / α`, the Fokker--Planck probability flux of `opinionBetaPDF m (σ ^ 2 / α)` vanishes
identically on `(-1, 1)`. -/
theorem opinionFPFlux_opinionBetaPDF_eq_zero {m α σ : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1)
    (hα : 0 < α) (hσ : 0 < σ) (c : ℝ) {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) :
    opinionFPFlux α σ (fun u ↦ c * (m - u)) (fun _ ↦ c) (fun u ↦ √(1 - u ^ 2))
      (opinionBetaPDF m (σ ^ 2 / α)) w = 0 := by
  set lam : ℝ := σ ^ 2 / α
  have hlam : 0 < lam := div_pos (sq_pos_of_pos hσ) hα
  have hf_pos : 0 < opinionBetaPDF m lam w := opinionBetaPDF_pos hm hlam hw
  set p : ℝ := (1 + m) / lam
  set q : ℝ := (1 - m) / lam
  set Z : ℝ := (2 : ℝ) ^ (2 / lam - 1) * ProbabilityTheory.beta p q
  have h1w : 0 < 1 + w := by linarith [hw.1]
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have h_loc : (fun u : ℝ ↦ c * √(1 - u ^ 2) ^ 2 * opinionBetaPDF m lam u) =ᶠ[𝓝 w]
      fun u ↦ (c / Z) * ((1 + u) ^ p * (1 - u) ^ q) := by
    filter_upwards [isOpen_Ioo.mem_nhds hw] with u hu
    have hu_sq : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    calc
      c * √(1 - u ^ 2) ^ 2 * opinionBetaPDF m lam u
          = c * ((1 - u ^ 2) * opinionBetaPDF m lam u) := by
            rw [Real.sq_sqrt hu_sq]
            ring
      _ = (c / Z) * ((1 + u) ^ p * (1 - u) ^ q) := by
            rw [one_sub_sq_mul_opinionBetaPDF_eq hu]
            simp only [p, q, Z]
            ring
  have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 w := by
    simpa using (hasDerivAt_const w (1 : ℝ)).fun_add (hasDerivAt_id w)
  have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) w := by
    simpa using (hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id w)
  have hdp : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ p) (1 * p * (1 + w) ^ (p - 1)) w :=
    hd1.rpow_const (Or.inl h1w.ne')
  have hdq : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ q) ((-1) * q * (1 - w) ^ (q - 1)) w :=
    hd2.rpow_const (Or.inl hw1.ne')
  have hd_prod : HasDerivAt (fun u : ℝ ↦ (c / Z) * ((1 + u) ^ p * (1 - u) ^ q))
      ((c / Z) * (1 * p * (1 + w) ^ (p - 1) * (1 - w) ^ q +
        (1 + w) ^ p * ((-1) * q * (1 - w) ^ (q - 1)))) w :=
    (hdp.mul hdq).const_mul (c / Z)
  have hp_split : (1 + w) ^ p = (1 + w) * (1 + w) ^ (p - 1) := by
    calc
      (1 + w) ^ p = (1 + w) ^ (1 + (p - 1)) := by ring_nf
      _ = (1 + w) ^ (1 : ℝ) * (1 + w) ^ (p - 1) := Real.rpow_add h1w 1 (p - 1)
      _ = (1 + w) * (1 + w) ^ (p - 1) := by rw [Real.rpow_one]
  have hq_split : (1 - w) ^ q = (1 - w) * (1 - w) ^ (q - 1) := by
    calc
      (1 - w) ^ q = (1 - w) ^ (1 + (q - 1)) := by ring_nf
      _ = (1 - w) ^ (1 : ℝ) * (1 - w) ^ (q - 1) := Real.rpow_add hw1 1 (q - 1)
      _ = (1 - w) * (1 - w) ^ (q - 1) := by rw [Real.rpow_one]
  have h_deriv_val :
      deriv (fun u : ℝ ↦ c * √(1 - u ^ 2) ^ 2 * opinionBetaPDF m lam u) w =
        c * (p * (1 - w) - q * (1 + w)) * opinionBetaPDF m lam w := by
    rw [h_loc.deriv_eq, hd_prod.deriv, hp_split, hq_split, opinionBetaPDF_of_mem hw]
    simp only [p, q, Z]
    ring
  have h_score :
      deriv (fun u : ℝ ↦ c * √(1 - u ^ 2) ^ 2 * opinionBetaPDF m lam u) w /
        opinionBetaPDF m lam w = 2 * c * (m - w) / lam := by
    rw [h_deriv_val, mul_div_cancel_right₀ _ hf_pos.ne']
    simp only [p, q]
    field_simp [hlam.ne']
    ring
  have h_deriv_score :
      deriv (fun u : ℝ ↦ c * √(1 - u ^ 2) ^ 2 * opinionBetaPDF m lam u) w =
        (2 * c * (m - w) / lam) * opinionBetaPDF m lam w :=
    (div_eq_iff hf_pos.ne').mp h_score
  rw [opinionFPFlux_def]
  change -α * (c * (m - w) * opinionBetaPDF m lam w) +
    (σ ^ 2 / 2) * deriv (fun u : ℝ ↦ c * √(1 - u ^ 2) ^ 2 * opinionBetaPDF m lam u) w = 0
  rw [h_deriv_score]
  have h_scale : (σ ^ 2 / 2) * (2 * c * (m - w) / lam) = α * (c * (m - w)) := by
    simp only [lam]
    rw [div_div_eq_mul_div]
    field_simp [hσ.ne']
  linear_combination h_scale * opinionBetaPDF m lam w

/-- Exact stationary Fokker--Planck theorem: `opinionBetaPDF m (σ ^ 2 / α)` is a pointwise steady
state of `opinionFPOp` on `(-1, 1)` for linear compromise drift `u ↦ c * (m - u)` and diffusion
`u ↦ √(1 - u ^ 2)`. -/
theorem opinionFPOp_opinionBetaPDF_eq_zero {m α σ : ℝ} (hm : m ∈ Ioo (-1 : ℝ) 1)
    (hα : 0 < α) (hσ : 0 < σ) (c : ℝ) {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) :
    opinionFPOp α σ (fun u ↦ c * (m - u)) (fun _ ↦ c) (fun u ↦ √(1 - u ^ 2))
      (opinionBetaPDF m (σ ^ 2 / α)) w = 0 := by
  rw [opinionFPOp_def]
  have h_loc : opinionFPFlux α σ (fun u ↦ c * (m - u)) (fun _ ↦ c) (fun u ↦ √(1 - u ^ 2))
      (opinionBetaPDF m (σ ^ 2 / α)) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hw] with u hu
    exact opinionFPFlux_opinionBetaPDF_eq_zero hm hα hσ c hu
  rw [h_loc.deriv_eq, deriv_const]

/-- Boundary vanishing of the diffusion-weighted Beta density: for `m ∈ (-1, 1)` and `lam > 0`,
`(1 - w ^ 2) * opinionBetaPDF m lam w` tends to `0` as `w → 1⁻` and as `w → (-1)⁺`. -/
theorem tendsto_one_sub_sq_mul_opinionBetaPDF_at_boundaries {m lam : ℝ}
    (hm : m ∈ Ioo (-1 : ℝ) 1) (hlam : 0 < lam) :
    Tendsto (fun w ↦ (1 - w ^ 2) * opinionBetaPDF m lam w) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun w ↦ (1 - w ^ 2) * opinionBetaPDF m lam w) (𝓝[>] (-1)) (𝓝 0) := by
  set p : ℝ := (1 + m) / lam
  set q : ℝ := (1 - m) / lam
  set Z : ℝ := (2 : ℝ) ^ (2 / lam - 1) * ProbabilityTheory.beta p q
  have hp : 0 < p := div_pos (by linarith [hm.1]) hlam
  have hq : 0 < q := div_pos (by linarith [hm.2]) hlam
  let F : ℝ → ℝ := fun w ↦ ((1 + w) ^ p * (1 - w) ^ q) / Z
  have h_cont_p : Continuous (fun w : ℝ ↦ (1 + w) ^ p) :=
    continuous_iff_continuousAt.mpr fun w ↦
      (Real.continuousAt_rpow_const (1 + w) p (Or.inr hp.le)).comp
        (continuous_const.add continuous_id).continuousAt
  have h_cont_q : Continuous (fun w : ℝ ↦ (1 - w) ^ q) :=
    continuous_iff_continuousAt.mpr fun w ↦
      (Real.continuousAt_rpow_const (1 - w) q (Or.inr hq.le)).comp
        (continuous_const.sub continuous_id).continuousAt
  have hF_cont : Continuous F := (h_cont_p.mul h_cont_q).div_const Z
  have hF1 : F 1 = 0 := by
    simp only [F, sub_self, Real.zero_rpow hq.ne', mul_zero, zero_div]
  have hF_neg1 : F (-1) = 0 := by
    simp only [F, add_neg_cancel, Real.zero_rpow hp.ne', zero_mul, zero_div]
  have h_mem_lt : Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))) self_mem_nhdsWithin
  have h_mem_gt : Ioo (-1 : ℝ) 1 ∈ 𝓝[>] (-1 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
  refine ⟨?_, ?_⟩
  · have h1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
      rw [← hF1]
      exact tendsto_nhdsWithin_of_tendsto_nhds (hF_cont.tendsto 1)
    refine h1.congr' ?_
    filter_upwards [h_mem_lt] with w hw
    exact (one_sub_sq_mul_opinionBetaPDF_eq hw).symm
  · have h2 : Tendsto F (𝓝[>] (-1)) (𝓝 0) := by
      rw [← hF_neg1]
      exact tendsto_nhdsWithin_of_tendsto_nhds (hF_cont.tendsto (-1))
    refine h2.congr' ?_
    filter_upwards [h_mem_gt] with w hw
    exact (one_sub_sq_mul_opinionBetaPDF_eq hw).symm

/-! ### 4. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for the Beta local opinion equilibrium with `m = -1 / 2`,
`α = 1`, `σ = 1 / 10`, and `c = 1`, verifying the probability measure property, exact mean
`-1 / 2`, exact second moment `17 / 67`, and stationary Fokker--Planck equation on `(-1, 1)`. -/
theorem betaOpinionEquilibrium_witness :
    let m : ℝ := -1 / 2
    let α : ℝ := 1
    let σ : ℝ := 1 / 10
    let c : ℝ := 1
    let lam : ℝ := σ ^ 2 / α
    IsProbabilityMeasure (opinionBetaMeasure m lam) ∧
    (∫ w in (-1 : ℝ)..1, w * opinionBetaPDF m lam w = -1 / 2) ∧
    (∫ w in (-1 : ℝ)..1, w ^ 2 * opinionBetaPDF m lam w = 17 / 67) ∧
    (∀ w ∈ Ioo (-1 : ℝ) 1,
      opinionFPOp α σ (fun u ↦ c * (m - u)) (fun _ ↦ c) (fun u ↦ √(1 - u ^ 2))
        (opinionBetaPDF m lam) w = 0) := by
  intro m α σ c lam
  have hm : m ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num [m], by norm_num [m]⟩
  have hα : 0 < α := by norm_num [α]
  have hσ : 0 < σ := by norm_num [σ]
  have hlam : 0 < lam := by norm_num [lam, σ, α]
  refine ⟨isProbabilityMeasure_opinionBetaMeasure hm hlam,
    integral_mul_opinionBetaPDF_eq_mean hm hlam, ?_,
    fun w hw ↦ opinionFPOp_opinionBetaPDF_eq_zero hm hα hσ c hw⟩
  rw [integral_sq_mul_opinionBetaPDF_eq hm hlam]
  norm_num [lam, m, σ, α]

end Papers.arxiv_2605_14139
