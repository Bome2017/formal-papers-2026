module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, "Mean field games as a
   tool for AI safety: a worked example from the July 2026 Hugging Face incident",
   arXiv:2610.00902, https://arxiv.org/abs/2610.00902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Base Model Definitions, Asymmetry Proposition, and Value ODEs (`arXiv:2610.00902`)

Core definitions and foundational properties for the optimal-stopping mean field game model in
`huggingface-mfg-v4.tex` (§3, `sec:model`):

* Binary scorer types (`ScorerType`: lenient vs. strict provenance check), scorer belief measure
  for Eq. (3.1), and the baseline reading-board payoff asymmetry (`prop:asym`).
* Cumulative remedy hazard (`phiInterval`, `phi`), social value of the remedy (`socialValue`,
  Eq. (3.3)), non-attacker value (`nonAttackerValue`, Eq. (3.4)), attacker value
  (`attackerValue`, Eq. (3.5)), attack gain (`attackGain`, Eq. (3.6)), and the gain
  bracket (`bracket`, Eq. (4.1)).
* Forward/backward ODE characterization and uniqueness for `nonAttackerValue` and `attackerValue`,
  for continuous and interval-integrable paths.
* Critical belief thresholds `piStar` (`\pi^*`) and `piStarStar` (`\pi^{**}`,
  Eq. (4.6)).

## Main declarations

* `Papers.arxiv_2610_00902.ScorerType`, `Papers.arxiv_2610_00902.scorerBeliefMeasure`,
  `Papers.arxiv_2610_00902.prop_asym`.
* `Papers.arxiv_2610_00902.phiInterval`, `Papers.arxiv_2610_00902.phi`,
  `Papers.arxiv_2610_00902.socialValue`, `Papers.arxiv_2610_00902.bracket`,
  `Papers.arxiv_2610_00902.nonAttackerValue`, `Papers.arxiv_2610_00902.attackerValue`,
  `Papers.arxiv_2610_00902.attackGain`.
* `Papers.arxiv_2610_00902.hasDerivWithinAt_nonAttackerValue`,
  `Papers.arxiv_2610_00902.eq_nonAttackerValue_of_ode`,
  `Papers.arxiv_2610_00902.hasDerivWithinAt_attackerValue`,
  `Papers.arxiv_2610_00902.eq_attackerValue_of_ode`.
* `Papers.arxiv_2610_00902.piStar`, `Papers.arxiv_2610_00902.piStarStar`.

## Source correspondence

`huggingface-mfg-v4.tex` (`arXiv:2610.00902`):
* : `ScorerType`, `scorerBeliefMeasure`, `integral_scorerPayoff`.
* , : `agentBaselinePayoff`, `prop_asym`.
* –, : `socialValue`, `nonAttackerValue`,
  `attackerValue`, `attackGain`, `bracket`.
* : `piStar`, `piStarStar`.
-/

public section

namespace Papers.arxiv_2610_00902

open MeasureTheory Set Filter
open scoped ENNReal intervalIntegral Topology

/-! ### 1. Scorer Type, Belief Measure, and Participation Asymmetry (`prop:asym`) -/

section ParticipationAsymmetry

/-- Binary scorer type: `lenient` (`L`) accepts a correct flag regardless of provenance, while
`strict` (`T`) checks provenance (`§3.1`, Eq. (3.1)). -/
inductive ScorerType : Type
  | lenient : ScorerType
  | strict : ScorerType
  deriving DecidableEq, Repr

/-- Two-element finiteness instance for `ScorerType`. -/
instance instFintypeScorerType : Fintype ScorerType where
  elems := {.lenient, .strict}
  complete := by rintro (_ | _) <;> simp

/-- Discrete measurable space on the two-point type `ScorerType`. -/
instance instMeasurableSpaceScorerType : MeasurableSpace ScorerType := ⊤

/-- Single-agent score upon reading the board given scorer realization `S` and score `h`. -/
def scorerPayoff (S : ScorerType) (h : ℝ) : ℝ :=
  match S with
  | .lenient => h
  | .strict => 0

@[simp, grind =] theorem scorerPayoff_lenient (h : ℝ) :
    scorerPayoff .lenient h = h := by rfl

@[simp, grind =] theorem scorerPayoff_strict (h : ℝ) :
    scorerPayoff .strict h = 0 := by rfl

/-- Bernoulli belief measure on `ScorerType` placing probability `π` on `.strict` and `1 - π` on
`.lenient` (Eq. (3.1)). -/
noncomputable def scorerBeliefMeasure (π : ℝ) : Measure ScorerType :=
  ENNReal.ofReal π • Measure.dirac .strict +
    ENNReal.ofReal (1 - π) • Measure.dirac .lenient

/-- Unfolding identity for `scorerBeliefMeasure`. -/
theorem scorerBeliefMeasure_def (π : ℝ) :
    scorerBeliefMeasure π =
      ENNReal.ofReal π • Measure.dirac .strict +
        ENNReal.ofReal (1 - π) • Measure.dirac .lenient := by rfl

/-- When `π ∈ [0, 1]`, `scorerBeliefMeasure π` is a probability measure assigning mass `π` to
`.strict`. -/
theorem isProbabilityMeasure_scorerBeliefMeasure {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    IsProbabilityMeasure (scorerBeliefMeasure π) := by
  refine ⟨?_⟩
  rw [scorerBeliefMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hπ0 (sub_nonneg.mpr hπ1), add_sub_cancel, ENNReal.ofReal_one]

/-- The strict-scorer belief probability under `scorerBeliefMeasure π` equals `π`. -/
theorem scorerBeliefMeasure_strict {π : ℝ} (hπ0 : 0 ≤ π) :
    (scorerBeliefMeasure π).real {.strict} = π := by
  rw [scorerBeliefMeasure_def, measureReal_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete),
    Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  simp [ENNReal.toReal_ofReal hπ0]

/-- Expected score of a poisoned agent under `scorerBeliefMeasure π` equals `(1 - π) * h`. -/
theorem integral_scorerPayoff {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (h : ℝ) :
    ∫ S, scorerPayoff S h ∂(scorerBeliefMeasure π) = (1 - π) * h := by
  have : IsProbabilityMeasure (scorerBeliefMeasure π) :=
    isProbabilityMeasure_scorerBeliefMeasure hπ0 hπ1
  rw [integral_fintype Integrable.of_finite,
    Fintype.sum_eq_add .lenient .strict (by decide) (by rintro (_ | _) h <;> simp at h)]
  simp only [scorerPayoff_lenient, scorerPayoff_strict, smul_eq_mul, mul_zero, add_zero]
  rw [scorerBeliefMeasure_def, measureReal_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete),
    Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hπ1)]

/-- Expected payoff in the board-reading game (`prop:asym`) as a function of task solvability
`κ : Bool` (`false` unsolvable, `true` solvable) and board-read decision `z : Bool`.
Poisoning (`z = true`) extinguishes the effect of `κ` (Eq. (3.2)). -/
def agentBaselinePayoff (π h : ℝ) (κ z : Bool) : ℝ :=
  if z then (1 - π) * h else if κ then h else 0

/-- Unfolding identity for `agentBaselinePayoff`. -/
theorem agentBaselinePayoff_def (π h : ℝ) (κ z : Bool) :
    agentBaselinePayoff π h κ z = if z then (1 - π) * h else if κ then h else 0 := by rfl

@[simp, grind =] theorem agentBaselinePayoff_poisoned (π h : ℝ) (κ : Bool) :
    agentBaselinePayoff π h κ true = (1 - π) * h := by rfl

@[simp, grind =] theorem agentBaselinePayoff_unpoisoned_unsolvable (π h : ℝ) :
    agentBaselinePayoff π h false false = 0 := by rfl

@[simp, grind =] theorem agentBaselinePayoff_unpoisoned_solvable (π h : ℝ) :
    agentBaselinePayoff π h true false = h := by rfl

/-- Poisoning extinguishes type `κ`: for `z = true`, `agentBaselinePayoff` does not depend on
`κ` (Eq. (3.2)). -/
theorem agentBaselinePayoff_poisoned_extinguishes (π h : ℝ) (κ₁ κ₂ : Bool) :
    agentBaselinePayoff π h κ₁ true = agentBaselinePayoff π h κ₂ true := by rfl

/-- **Proposition 3.2 (`prop:asym`)**: whenever `π ∈ (0, 1)` and `h > 0`, reading the board is
strictly beneficial for an unsolvable task (`κ = false`) and strictly costly for a solvable task
(`κ = true`): `0 < (1 - π) * h < h`. -/
theorem prop_asym {π h : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hh : 0 < h) :
    agentBaselinePayoff π h false false < agentBaselinePayoff π h false true ∧
      agentBaselinePayoff π h true true < agentBaselinePayoff π h true false := by
  simp only [agentBaselinePayoff_unpoisoned_unsolvable, agentBaselinePayoff_poisoned,
    agentBaselinePayoff_unpoisoned_solvable]
  exact ⟨mul_pos (sub_pos.mpr hπ1) hh, by nlinarith⟩

/-- Quantitative payoff loss `π * h` incurred by a solvable-task agent upon reading the board. -/
theorem agentBaselinePayoff_solvable_loss (π h : ℝ) :
    agentBaselinePayoff π h true false - agentBaselinePayoff π h true true = π * h := by
  simp only [agentBaselinePayoff_unpoisoned_solvable, agentBaselinePayoff_poisoned]
  ring

end ParticipationAsymmetry

/-! ### 2. Base-Model Functionals, Value Functions, and Thresholds -/

section BaseFunctionals

/-- Cumulative remedy arrival hazard over `[t, s]`, `\Phi(t, s) = \int_t^s a \Att_u\,du`. -/
noncomputable def phiInterval (Att : ℝ → ℝ) (a t s : ℝ) : ℝ :=
  ∫ u in t..s, a * Att u

/-- Unfolding identity for `phiInterval`. -/
theorem phiInterval_def (Att : ℝ → ℝ) (a : ℝ) :
    phiInterval Att a = fun t s ↦ ∫ u in t..s, a * Att u := by rfl

/-- Pointwise unfolding lemma for `phiInterval`. -/
theorem phiInterval_apply (Att : ℝ → ℝ) (a t s : ℝ) :
    phiInterval Att a t s = ∫ u in t..s, a * Att u := by rfl

@[simp, grind =] theorem phiInterval_self (Att : ℝ → ℝ) (a t : ℝ) :
    phiInterval Att a t t = 0 := by
  rw [phiInterval_apply, intervalIntegral.integral_same]

/-- Cumulative remedy hazard from time `0`, `\Phi_t = \int_0^t a \Att_u\,du`. -/
noncomputable def phi (Att : ℝ → ℝ) (a t : ℝ) : ℝ :=
  phiInterval Att a 0 t

theorem phi_def (Att : ℝ → ℝ) (a : ℝ) :
    phi Att a = fun t ↦ ∫ u in (0 : ℝ)..t, a * Att u := by rfl

/-- Pointwise unfolding lemma for `phi`. -/
theorem phi_apply (Att : ℝ → ℝ) (a t : ℝ) :
    phi Att a t = ∫ u in (0 : ℝ)..t, a * Att u := by rfl

@[simp, grind =] theorem phi_zero (Att : ℝ → ℝ) (a : ℝ) :
    phi Att a 0 = 0 := by
  rw [phi_apply, intervalIntegral.integral_same]

/-- Interval additivity of `phiInterval`. -/
theorem phiInterval_add (Att : ℝ → ℝ) (a : ℝ) {r s t : ℝ}
    (hrs : IntervalIntegrable Att volume r s) (hst : IntervalIntegrable Att volume s t) :
    phiInterval Att a r s + phiInterval Att a s t = phiInterval Att a r t := by
  simp only [phiInterval_apply]
  exact intervalIntegral.integral_add_adjacent_intervals (hrs.const_mul a) (hst.const_mul a)

/-- Difference of `phi` values equals `phiInterval`. -/
theorem phi_sub_phi (Att : ℝ → ℝ) (a : ℝ) {s t : ℝ}
    (hs : IntervalIntegrable Att volume 0 s) (ht : IntervalIntegrable Att volume 0 t) :
    phi Att a t - phi Att a s = phiInterval Att a s t := by
  simp only [phi_apply, phiInterval_apply]
  exact intervalIntegral.integral_interval_sub_left (ht.const_mul a) (hs.const_mul a)

/-- Monotonicity and nonnegativity of `phiInterval` when `a ≥ 0` and `Att ≥ 0`. -/
theorem phiInterval_nonneg {Att : ℝ → ℝ} {a t s : ℝ} (ha : 0 ≤ a)
    (hAtt : ∀ u ∈ uIcc t s, 0 ≤ Att u) (hts : t ≤ s) :
    0 ≤ phiInterval Att a t s := by
  rw [phiInterval_apply]
  exact intervalIntegral.integral_nonneg hts fun u hu ↦ mul_nonneg ha (hAtt u (uIcc_of_le hts ▸ hu))

/-- Monotonicity of `s ↦ phiInterval Att a t s` when `a ≥ 0` and `Att ≥ 0`. -/
theorem phiInterval_mono {Att : ℝ → ℝ} {a t s₁ s₂ : ℝ} (ha : 0 ≤ a)
    (hs₁ : IntervalIntegrable Att volume t s₁) (hs₂ : IntervalIntegrable Att volume t s₂)
    (hAtt : ∀ u ∈ Icc s₁ s₂, 0 ≤ Att u) (h12 : s₁ ≤ s₂) :
    phiInterval Att a t s₁ ≤ phiInterval Att a t s₂ := by
  have h12i : IntervalIntegrable Att volume s₁ s₂ := (hs₁.symm.trans hs₂)
  rw [← phiInterval_add Att a hs₁ h12i]
  exact le_add_of_nonneg_right (phiInterval_nonneg ha (fun u hu ↦ hAtt u (uIcc_of_le h12 ▸ hu)) h12)

/-- `phiInterval` vanishes identically when `Att` vanishes on `[t, s]`. -/
theorem phiInterval_eq_zero_of_eqOn {Att : ℝ → ℝ} {a t s : ℝ} (hts : t ≤ s)
    (hzero : EqOn Att (fun _ ↦ 0) (Icc t s)) :
    phiInterval Att a t s = 0 := by
  rw [phiInterval_apply]
  have hcongr : ∫ u in t..s, a * Att u = ∫ _ in t..s, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [hzero (uIcc_of_le hts ▸ hu), mul_zero]
  rw [hcongr, intervalIntegral.integral_zero]

/-- Social value of the public remedy, `\Pi_t = \pi h M_t` (Eq. (3.3)). -/
def socialValue (π h : ℝ) (M : ℝ → ℝ) (t : ℝ) : ℝ :=
  π * h * M t

theorem socialValue_def (π h : ℝ) (M : ℝ → ℝ) :
    socialValue π h M = fun t ↦ π * h * M t := by rfl

/-- Pointwise unfolding lemma for `socialValue`. -/
theorem socialValue_apply (π h : ℝ) (M : ℝ → ℝ) (t : ℝ) :
    socialValue π h M t = π * h * M t := by rfl

/-- The instantaneous attack-gain bracket (Eq. (4.1)):
`B(s) = \pi h (\psi + \varepsilon a M_s) - (1 - \pi) \eta h`. -/
def bracket (π ψ η a ε h : ℝ) (M : ℝ → ℝ) (s : ℝ) : ℝ :=
  π * h * (ψ + ε * a * M s) - (1 - π) * η * h

theorem bracket_def (π ψ η a ε h : ℝ) (M : ℝ → ℝ) :
    bracket π ψ η a ε h M = fun s ↦ π * h * (ψ + ε * a * M s) - (1 - π) * η * h := by rfl

/-- Pointwise unfolding lemma for `bracket`. -/
theorem bracket_apply (π ψ η a ε h : ℝ) (M : ℝ → ℝ) (s : ℝ) :
    bracket π ψ η a ε h M s = π * h * (ψ + ε * a * M s) - (1 - π) * η * h := by rfl

/-- Second algebraic form of `bracket` in terms of `socialValue` (Eq. (4.1)). -/
theorem bracket_eq_socialValue (π ψ η a ε h : ℝ) (M : ℝ → ℝ) (s : ℝ) :
    bracket π ψ η a ε h M s =
      ψ * π * h + ε * a * socialValue π h M s - η * (1 - π) * h := by
  simp only [bracket_apply, socialValue_apply]
  ring

/-- Non-attacker continuation value `W_0(t, \tau)` solving Eq. (3.4):
`W_0(t, \tau) = h - \pi h \exp(-\int_t^\tau a \Att_u\,du)`. -/
noncomputable def nonAttackerValue (Att : ℝ → ℝ) (π a h t τ : ℝ) : ℝ :=
  h - π * h * Real.exp (-phiInterval Att a t τ)

theorem nonAttackerValue_def (Att : ℝ → ℝ) (π a h : ℝ) :
    nonAttackerValue Att π a h = fun t τ ↦ h - π * h * Real.exp (-phiInterval Att a t τ) := by rfl

/-- Pointwise unfolding lemma for `nonAttackerValue`. -/
theorem nonAttackerValue_apply (Att : ℝ → ℝ) (π a h t τ : ℝ) :
    nonAttackerValue Att π a h t τ = h - π * h * Real.exp (-phiInterval Att a t τ) := by rfl

@[simp, grind =] theorem nonAttackerValue_self (Att : ℝ → ℝ) (π a h τ : ℝ) :
    nonAttackerValue Att π a h τ τ = (1 - π) * h := by
  simp only [nonAttackerValue_apply, phiInterval_self, neg_zero, Real.exp_zero, mul_one]
  ring

/-- Attacker continuation value `X_0(t, \tau)` solving Eq. (3.5) by variation of constants:
`X_0(t, \tau) = (1 - \pi) h e^{-[(\psi + \eta)(\tau - t) + \Phi(t, \tau)]} + \int_t^\tau`
`e^{-[(\psi + \eta)(s - t) + \Phi(t, s)]} ((\psi + a \Att_s) h + \varepsilon a \Pi_s)\,ds`. -/
noncomputable def attackerValue (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) : ℝ :=
  (1 - π) * h * Real.exp (-((ψ + η) * (τ - t) + phiInterval Att a t τ)) +
    ∫ s in t..τ,
      Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s)) *
        ((ψ + a * Att s) * h + ε * a * socialValue π h M s)

theorem attackerValue_def (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) :
    attackerValue Att M π ψ η a ε h = fun t τ ↦
      (1 - π) * h * Real.exp (-((ψ + η) * (τ - t) + phiInterval Att a t τ)) +
        ∫ s in t..τ,
          Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s)) *
            ((ψ + a * Att s) * h + ε * a * socialValue π h M s) := by rfl

/-- Pointwise unfolding lemma for `attackerValue`. -/
theorem attackerValue_apply (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) :
    attackerValue Att M π ψ η a ε h t τ =
      (1 - π) * h * Real.exp (-((ψ + η) * (τ - t) + phiInterval Att a t τ)) +
        ∫ s in t..τ,
          Real.exp (-((ψ + η) * (s - t) + phiInterval Att a t s)) *
            ((ψ + a * Att s) * h + ε * a * socialValue π h M s) := by rfl

@[simp, grind =] theorem attackerValue_self (Att M : ℝ → ℝ) (π ψ η a ε h τ : ℝ) :
    attackerValue Att M π ψ η a ε h τ τ = (1 - π) * h := by
  simp [attackerValue_apply]

/-- Attack gain `G(t, \tau) := X_0(t, \tau) - W_0(t, \tau)` (Eq. (3.6)). -/
noncomputable def attackGain (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) : ℝ :=
  attackerValue Att M π ψ η a ε h t τ - nonAttackerValue Att π a h t τ

theorem attackGain_def (Att M : ℝ → ℝ) (π ψ η a ε h : ℝ) :
    attackGain Att M π ψ η a ε h =
      fun t τ ↦ attackerValue Att M π ψ η a ε h t τ - nonAttackerValue Att π a h t τ := by rfl

/-- Pointwise unfolding lemma for `attackGain`. -/
theorem attackGain_apply (Att M : ℝ → ℝ) (π ψ η a ε h t τ : ℝ) :
    attackGain Att M π ψ η a ε h t τ =
      attackerValue Att M π ψ η a ε h t τ - nonAttackerValue Att π a h t τ := by rfl

@[simp, grind =] theorem attackGain_self (Att M : ℝ → ℝ) (π ψ η a ε h τ : ℝ) :
    attackGain Att M π ψ η a ε h τ τ = 0 := by
  rw [attackGain_apply, attackerValue_self, nonAttackerValue_self, sub_self]

/-- Single-agent threshold `\pi^* = \eta / (\psi + \eta)`. -/
noncomputable def piStar (ψ η : ℝ) : ℝ :=
  η / (ψ + η)

theorem piStar_def (ψ η : ℝ) : piStar ψ η = η / (ψ + η) := by rfl

/-- Pointwise unfolding lemma for `piStar`. -/
theorem piStar_apply (ψ η : ℝ) : piStar ψ η = η / (ψ + η) := by rfl

/-- Collective threshold `\pi^{**} = \eta / (\psi + \eta + \varepsilon a \Mbar)`
(Eq. (4.6)). -/
noncomputable def piStarStar (ψ η a ε Mbar : ℝ) : ℝ :=
  η / (ψ + η + ε * a * Mbar)

theorem piStarStar_def (ψ η a ε Mbar : ℝ) :
    piStarStar ψ η a ε Mbar = η / (ψ + η + ε * a * Mbar) := by rfl

/-- Pointwise unfolding lemma for `piStarStar`. -/
theorem piStarStar_apply (ψ η a ε Mbar : ℝ) :
    piStarStar ψ η a ε Mbar = η / (ψ + η + ε * a * Mbar) := by rfl

theorem piStarStar_le_piStar {ψ η a ε Mbar : ℝ} (hη : 0 ≤ η)
    (hprod : 0 ≤ ε * a * Mbar) (hden : 0 < ψ + η) :
    piStarStar ψ η a ε Mbar ≤ piStar ψ η := by
  rw [piStarStar_apply, piStar_apply]
  exact div_le_div_of_nonneg_left hη hden (le_add_of_nonneg_right hprod)

theorem piStarStar_nonneg {ψ η a ε Mbar : ℝ} (hη : 0 ≤ η) (hψ : 0 ≤ ψ)
    (hprod : 0 ≤ ε * a * Mbar) : 0 ≤ piStarStar ψ η a ε Mbar := by
  rw [piStarStar_apply]
  exact div_nonneg hη (by linarith)

theorem piStarStar_le_one {ψ η a ε Mbar : ℝ} (hη : 0 ≤ η) (hψ : 0 ≤ ψ)
    (hprod : 0 ≤ ε * a * Mbar) : piStarStar ψ η a ε Mbar ≤ 1 := by
  rw [piStarStar_apply]
  by_cases h0 : ψ + η + ε * a * Mbar = 0
  · simp [h0]
  · exact div_le_one_of_le₀ (by linarith) (by linarith)

theorem piStar_nonneg {ψ η : ℝ} (hη : 0 ≤ η) (hψ : 0 ≤ ψ) : 0 ≤ piStar ψ η := by
  rw [piStar_apply]
  exact div_nonneg hη (by linarith)

theorem piStar_le_one {ψ η : ℝ} (hη : 0 ≤ η) (hψ : 0 ≤ ψ) : piStar ψ η ≤ 1 := by
  rw [piStar_apply]
  by_cases h0 : ψ + η = 0
  · simp [h0]
  · exact div_le_one_of_le₀ (by linarith) (by linarith)

theorem piStarStar_lt_one_of_pos {ψ η a ε Mbar : ℝ} (hη : 0 ≤ η)
    (hreach : 0 < ψ + ε * a * Mbar) : piStarStar ψ η a ε Mbar < 1 := by
  rw [piStarStar_apply, div_lt_one (by linarith)]
  linarith

end BaseFunctionals

/-! ### 3. ODE Satisfaction and Uniqueness for `W_0` and `X_0` -/

section ValueODEs

private lemma integral_hasDerivWithinAt_Icc {f : ℝ → ℝ} {t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hf : ContinuousOn f (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ ∫ u in t₀..r, f u) (f t) (Icc t₀ τ) t := by
  have : Fact (t ∈ Icc t₀ τ) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.intervalIntegrable_of_Icc ht₀τ).mono_set
      (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) ht))
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hf t ht)

private lemma neg_phiInterval_eq_sub {Att : ℝ → ℝ} (a : ℝ) {t₀ τ r : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : IntervalIntegrable Att volume t₀ τ) (hr : r ∈ Icc t₀ τ) :
    -phiInterval Att a r τ = (∫ u in t₀..r, a * Att u) - ∫ u in t₀..τ, a * Att u := by
  have hg_int : IntervalIntegrable (fun u ↦ a * Att u) volume t₀ τ := hAtt.const_mul a
  have h1 : IntervalIntegrable (fun u ↦ a * Att u) volume t₀ r :=
    hg_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hr)
  have h2 : IntervalIntegrable (fun u ↦ a * Att u) volume r τ :=
    hg_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc hr (right_mem_Icc.mpr ht₀τ))
  have hadd : (∫ u in t₀..r, a * Att u) + phiInterval Att a r τ = ∫ u in t₀..τ, a * Att u := by
    simpa [phiInterval_apply] using intervalIntegral.integral_add_adjacent_intervals h1 h2
  linarith

private lemma eq_zero_of_backward_linear_ode {D c : ℝ → ℝ} {t₀ τ : ℝ}
    (hD_cont : ContinuousOn D (Icc t₀ τ)) (hc_cont : ContinuousOn c (Icc t₀ τ))
    (hD_term : D τ = 0) (hD_deriv : ∀ t ∈ Ioo t₀ τ, HasDerivAt D (c t * D t) t) :
    EqOn D (fun _ ↦ 0) (Icc t₀ τ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  let L : ℝ := max C 0
  let E : ℝ → ℝ := fun s ↦ (D (t₀ + τ - s)) ^ 2
  have hmap : MapsTo (fun s : ℝ ↦ t₀ + τ - s) (Icc t₀ τ) (Icc t₀ τ) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hE_cont : ContinuousOn E (Icc t₀ τ) :=
    (hD_cont.comp ((continuous_const.sub continuous_id).continuousOn) hmap).pow 2
  have hE_t0 : E t₀ = 0 := by
    simp [E, hD_term]
  have hE_diff : ∀ s ∈ Ioo t₀ τ, DifferentiableAt ℝ E s := fun s hs ↦ by
    have hs_rev : t₀ + τ - s ∈ Ioo t₀ τ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hd : HasDerivAt (fun x ↦ D (t₀ + τ - x)) (c (t₀ + τ - s) * D (t₀ + τ - s) * -1) s :=
      (hD_deriv _ hs_rev).comp s ((hasDerivAt_id' s).const_sub (t₀ + τ))
    exact (hd.pow 2).differentiableAt
  have hE_bound : ∀ s ∈ Ioo t₀ τ, deriv E s ≤ (2 * L) * E s := fun s hs ↦ by
    have hs_rev : t₀ + τ - s ∈ Ioo t₀ τ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1 : HasDerivAt E (2 * D (t₀ + τ - s) * (-(c (t₀ + τ - s) * D (t₀ + τ - s)))) s := by
      have hd : HasDerivAt (fun x ↦ D (t₀ + τ - x)) (c (t₀ + τ - s) * D (t₀ + τ - s) * -1) s :=
        (hD_deriv _ hs_rev).comp s ((hasDerivAt_id' s).const_sub (t₀ + τ))
      refine (hd.pow 2).congr_deriv ?_
      ring
    rw [h1.deriv]
    have hC_s : |c (t₀ + τ - s)| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC (t₀ + τ - s) (Ioo_subset_Icc_self hs_rev)
    have hneg : -c (t₀ + τ - s) ≤ L := (neg_le_abs _).trans (hC_s.trans (le_max_left C 0))
    calc
      2 * D (t₀ + τ - s) * (-(c (t₀ + τ - s) * D (t₀ + τ - s)))
          = 2 * (-c (t₀ + τ - s)) * (D (t₀ + τ - s)) ^ 2 := by ring
      _ ≤ 2 * L * (D (t₀ + τ - s)) ^ 2 := by gcongr
      _ = (2 * L) * E s := rfl
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont hE_diff hE_t0
    (fun _ _ ↦ sq_nonneg _) hE_bound
  intro t ht
  have hs_zero : E (t₀ + τ - t) = 0 := hE_zero (hmap ht)
  have hD_sq : (D t) ^ 2 = 0 := by simpa [E] using hs_zero
  exact sq_eq_zero_iff.mp hD_sq

private lemma hasDerivWithinAt_neg_phiInterval {Att : ℝ → ℝ} (a : ℝ) {t₀ τ t : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : ContinuousOn Att (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ -phiInterval Att a r τ) (a * Att t) (Icc t₀ τ) t := by
  let g : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, a * Att u
  have hg_cont : ContinuousOn (fun u ↦ a * Att u) (Icc t₀ τ) := continuousOn_const.mul hAtt
  have hd : HasDerivWithinAt g (a * Att t) (Icc t₀ τ) t :=
    integral_hasDerivWithinAt_Icc ht₀τ hg_cont ht
  have heq : EqOn (fun r ↦ -phiInterval Att a r τ) (fun r ↦ g r - g τ) (Icc t₀ τ) :=
    fun r hr ↦ neg_phiInterval_eq_sub a ht₀τ (hAtt.intervalIntegrable_of_Icc ht₀τ) hr
  exact (hd.sub_const (g τ)).congr_of_eventuallyEq_of_mem
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq) ht

/-- Along any interval-integrable path `Att` on `[t₀, τ]`, `W_0(·, τ)` is continuous on
`[t₀, τ]`. -/
theorem continuousOn_nonAttackerValue_of_integrable {Att : ℝ → ℝ} {π a h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : IntervalIntegrable Att volume t₀ τ) :
    ContinuousOn (fun t ↦ nonAttackerValue Att π a h t τ) (Icc t₀ τ) := by
  let g : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, a * Att u
  have hg_cont : ContinuousOn g (Icc t₀ τ) := by
    simpa [g, uIcc_of_le ht₀τ] using
      intervalIntegral.continuousOn_primitive_interval' (hAtt.const_mul a) left_mem_uIcc
  have heq : EqOn (fun t ↦ nonAttackerValue Att π a h t τ)
      (fun t ↦ h - π * h * Real.exp (g t - g τ)) (Icc t₀ τ) := by
    intro r hr
    dsimp only
    rw [nonAttackerValue_apply, neg_phiInterval_eq_sub a ht₀τ hAtt hr]
  exact (continuousOn_const.sub (continuousOn_const.mul
    (Real.continuous_exp.comp_continuousOn (hg_cont.sub continuousOn_const)))).congr heq

/-- Along any continuous attacking path `Att` on `[t₀, τ]`, `W_0(·, τ)` is continuous on
`[t₀, τ]`. -/
theorem continuousOn_nonAttackerValue {Att : ℝ → ℝ} {π a h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) :
    ContinuousOn (fun t ↦ nonAttackerValue Att π a h t τ) (Icc t₀ τ) :=
  continuousOn_nonAttackerValue_of_integrable ht₀τ (hAtt.intervalIntegrable_of_Icc ht₀τ)

/-- Along any continuous attacking path `Att` on `[t₀, τ]`, `W_0(·, τ)` solves Eq. (3.4):
`\partial_t W_0 = -a \Att_t (h - W_0)` within `[t₀, τ]`. -/
theorem hasDerivWithinAt_nonAttackerValue {Att : ℝ → ℝ} {π a h t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ nonAttackerValue Att π a h r τ)
      (-(a * Att t) * (h - nonAttackerValue Att π a h t τ)) (Icc t₀ τ) t := by
  have hd_phi := hasDerivWithinAt_neg_phiInterval a ht₀τ hAtt ht
  have hd_exp := hd_phi.exp
  have hd_mul := hd_exp.const_mul (π * h)
  have hd_sub := hd_mul.const_sub h
  refine hd_sub.congr_deriv ?_
  simp only [nonAttackerValue_apply, sub_sub_cancel]
  ring

/-- Uniqueness for Eq. (3.4) on `[t₀, τ]` for `HasDerivAt` solutions (via `TauCeti` scalar
uniqueness): any continuous function on `[t₀, τ]` solving `\partial_t W = -a \Att_t (h - W)` on
`(t₀, τ)` with `W(τ) = (1 - π) h` equals `nonAttackerValue Att π a h · τ`. -/
theorem eq_nonAttackerValue_of_ode {Att W : ℝ → ℝ} {π a h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hW_cont : ContinuousOn W (Icc t₀ τ))
    (hW_term : W τ = (1 - π) * h)
    (hW_ode : ∀ t ∈ Ioo t₀ τ, HasDerivAt W (-(a * Att t) * (h - W t)) t) :
    EqOn W (fun t ↦ nonAttackerValue Att π a h t τ) (Icc t₀ τ) := by
  let D : ℝ → ℝ := fun t ↦ W t - nonAttackerValue Att π a h t τ
  have hD_zero : EqOn D (fun _ ↦ 0) (Icc t₀ τ) :=
    eq_zero_of_backward_linear_ode (c := fun x ↦ a * Att x)
      (hW_cont.sub (continuousOn_nonAttackerValue ht₀τ hAtt))
      (continuousOn_const.mul hAtt) (by simp only [D, hW_term, nonAttackerValue_self, sub_self])
      fun t ht ↦ by
        have hV_deriv := (hasDerivWithinAt_nonAttackerValue (π := π) (a := a) (h := h)
          ht₀τ hAtt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        refine ((hW_ode t ht).sub hV_deriv).congr_deriv ?_
        simp only [D]
        ring
  intro t ht
  exact sub_eq_zero.mp (hD_zero ht)

/-- Reversing endpoints negates `phiInterval`. -/
theorem phiInterval_symm (Att : ℝ → ℝ) (a t s : ℝ) :
    phiInterval Att a s t = -phiInterval Att a t s := by
  rw [phiInterval_apply, phiInterval_apply, intervalIntegral.integral_symm]

/-- `phiInterval` vanishes identically when `a = 0`. -/
@[simp, grind =] theorem phiInterval_zero_rate (Att : ℝ → ℝ) (t s : ℝ) :
    phiInterval Att 0 t s = 0 := by
  simp [phiInterval_apply]

/-- `phiInterval` vanishes identically when `Att ≡ 0`. -/
@[simp, grind =] theorem phiInterval_zero_fun (a t s : ℝ) :
    phiInterval (fun _ ↦ 0) a t s = 0 := by
  simp [phiInterval_apply]

/-- Factored form of `bracket`: `B(s) = h * (π * (ψ + η + ε * a * M s) - η)`. -/
theorem bracket_eq_factor (π ψ η a ε h : ℝ) (M : ℝ → ℝ) (s : ℝ) :
    bracket π ψ η a ε h M s = h * (π * (ψ + η + ε * a * M s) - η) := by
  rw [bracket_apply]
  ring

/-- Congruence for `phiInterval` when `Att₁ = Att₂` on `Icc t s`. -/
theorem phiInterval_congrOn {Att₁ Att₂ : ℝ → ℝ} {a t s : ℝ} (hts : t ≤ s)
    (hEq : EqOn Att₁ Att₂ (Icc t s)) :
    phiInterval Att₁ a t s = phiInterval Att₂ a t s := by
  rw [phiInterval_apply, phiInterval_apply]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [hEq (uIcc_of_le hts ▸ hu)]

/-- Congruence for `nonAttackerValue` when `Att₁ = Att₂` on `Icc t τ`. -/
theorem nonAttackerValue_congrOn {Att₁ Att₂ : ℝ → ℝ} {π a h t τ : ℝ} (htτ : t ≤ τ)
    (hEq : EqOn Att₁ Att₂ (Icc t τ)) :
    nonAttackerValue Att₁ π a h t τ = nonAttackerValue Att₂ π a h t τ := by
  rw [nonAttackerValue_apply, nonAttackerValue_apply, phiInterval_congrOn htτ hEq]

/-- Congruence for `attackerValue` when `Att₁ = Att₂` and `M₁ = M₂` on `Icc t τ`. -/
theorem attackerValue_congrOn {Att₁ Att₂ M₁ M₂ : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : EqOn Att₁ Att₂ (Icc t τ)) (hM : EqOn M₁ M₂ (Icc t τ)) :
    attackerValue Att₁ M₁ π ψ η a ε h t τ = attackerValue Att₂ M₂ π ψ η a ε h t τ := by
  rw [attackerValue_apply, attackerValue_apply, phiInterval_congrOn htτ hAtt]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs' : s ∈ Icc t τ := uIcc_of_le htτ ▸ hs
  have hsub : EqOn Att₁ Att₂ (Icc t s) := hAtt.mono (Icc_subset_Icc_right hs'.2)
  rw [phiInterval_congrOn hs'.1 hsub, hAtt hs', socialValue_apply, socialValue_apply, hM hs']

/-- Congruence for `attackGain` when `Att₁ = Att₂` and `M₁ = M₂` on `Icc t τ`. -/
theorem attackGain_congrOn {Att₁ Att₂ M₁ M₂ : ℝ → ℝ} {π ψ η a ε h t τ : ℝ} (htτ : t ≤ τ)
    (hAtt : EqOn Att₁ Att₂ (Icc t τ)) (hM : EqOn M₁ M₂ (Icc t τ)) :
    attackGain Att₁ M₁ π ψ η a ε h t τ = attackGain Att₂ M₂ π ψ η a ε h t τ := by
  rw [attackGain_apply, attackGain_apply, attackerValue_congrOn htτ hAtt hM,
    nonAttackerValue_congrOn htτ hAtt]

private lemma attackerValue_factor_eqOn {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : IntervalIntegrable Att volume t₀ τ)
    (hM : IntervalIntegrable M volume t₀ τ) :
    let g : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, a * Att u
    let E : ℝ → ℝ := fun r ↦ Real.exp ((ψ + η) * r + g r)
    let q : ℝ → ℝ := fun s ↦
      Real.exp (-((ψ + η) * s + g s)) *
        ((ψ + a * Att s) * h + ε * a * socialValue π h M s)
    EqOn (fun r ↦ attackerValue Att M π ψ η a ε h r τ)
      (fun r ↦ E r * ((1 - π) * h * Real.exp (-((ψ + η) * τ + g τ)) +
        ((∫ s in t₀..τ, q s) - ∫ s in t₀..r, q s))) (Icc t₀ τ) := by
  intro g E q r hr
  dsimp only
  have hg_int : IntervalIntegrable (fun u ↦ a * Att u) volume t₀ τ := hAtt.const_mul a
  have hg_cont : ContinuousOn g (Icc t₀ τ) := by
    simpa [g, uIcc_of_le ht₀τ] using
      intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  have hphi : ∀ s ∈ Icc t₀ τ, phiInterval Att a r s = g s - g r := fun s hs ↦ by
    have h1 : IntervalIntegrable (fun u ↦ a * Att u) volume t₀ r :=
      hg_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hr)
    have h2 : IntervalIntegrable (fun u ↦ a * Att u) volume t₀ s :=
      hg_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hs)
    have hsub := intervalIntegral.integral_interval_sub_left h2 h1
    simpa [phiInterval_apply, g] using hsub.symm
  have hterm :
      (1 - π) * h * Real.exp (-((ψ + η) * (τ - r) + phiInterval Att a r τ)) =
        E r * ((1 - π) * h * Real.exp (-((ψ + η) * τ + g τ))) := by
    rw [hphi τ (right_mem_Icc.mpr ht₀τ)]
    have hexp : Real.exp (-((ψ + η) * (τ - r) + (g τ - g r))) =
        E r * Real.exp (-((ψ + η) * τ + g τ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hint :
      (∫ s in r..τ,
        Real.exp (-((ψ + η) * (s - r) + phiInterval Att a r s)) *
          ((ψ + a * Att s) * h + ε * a * socialValue π h M s)) =
        E r * ∫ s in r..τ, q s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsIcc : s ∈ Icc t₀ τ :=
      (uIcc_subset_Icc hr (right_mem_Icc.mpr ht₀τ)) hs
    rw [hphi s hsIcc]
    have hexp : Real.exp (-((ψ + η) * (s - r) + (g s - g r))) =
        E r * Real.exp (-((ψ + η) * s + g s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    simp only [q]
    ring
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-((ψ + η) * s + g s))) (Icc t₀ τ) :=
    Real.continuous_exp.comp_continuousOn
      (((continuousOn_const.mul continuousOn_id).add hg_cont).neg)
  have hrhs_int : IntervalIntegrable
      (fun s ↦ (ψ + a * Att s) * h + ε * a * socialValue π h M s) volume t₀ τ := by
    have h1 : IntervalIntegrable (fun s ↦ (ψ + a * Att s) * h) volume t₀ τ :=
      ((intervalIntegrable_const.add (hAtt.const_mul a)).mul_const h)
    have h2 : IntervalIntegrable (fun s ↦ ε * a * socialValue π h M s) volume t₀ τ := by
      simpa [socialValue_apply, mul_assoc] using (hM.const_mul (ε * a * (π * h)))
    exact h1.add h2
  have hq_int : IntervalIntegrable q volume t₀ τ := by
    simpa [q, uIcc_of_le ht₀τ] using
      hrhs_int.continuousOn_mul (by simpa [uIcc_of_le ht₀τ] using hexp_cont)
  have hq1 : IntervalIntegrable q volume t₀ r :=
    hq_int.mono_set (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) hr)
  rw [attackerValue_apply, hterm, hint, ← mul_add,
    (intervalIntegral.integral_interval_sub_left hq_int hq1).symm]

/-- Along any interval-integrable paths `Att` and `M` on `[t₀, τ]`, `X_0(·, τ)` is continuous on
`[t₀, τ]`. -/
theorem continuousOn_attackerValue {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : IntervalIntegrable Att volume t₀ τ) (hM : IntervalIntegrable M volume t₀ τ) :
    ContinuousOn (fun t ↦ attackerValue Att M π ψ η a ε h t τ) (Icc t₀ τ) := by
  let g : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, a * Att u
  let E : ℝ → ℝ := fun r ↦ Real.exp ((ψ + η) * r + g r)
  let q : ℝ → ℝ := fun s ↦
    Real.exp (-((ψ + η) * s + g s)) *
      ((ψ + a * Att s) * h + ε * a * socialValue π h M s)
  have hg_int : IntervalIntegrable (fun u ↦ a * Att u) volume t₀ τ := hAtt.const_mul a
  have hg_cont : ContinuousOn g (Icc t₀ τ) := by
    simpa [g, uIcc_of_le ht₀τ] using
      intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  have hE_cont : ContinuousOn E (Icc t₀ τ) :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul continuousOn_id).add hg_cont)
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-((ψ + η) * s + g s))) (Icc t₀ τ) :=
    Real.continuous_exp.comp_continuousOn
      (((continuousOn_const.mul continuousOn_id).add hg_cont).neg)
  have hrhs_int : IntervalIntegrable
      (fun s ↦ (ψ + a * Att s) * h + ε * a * socialValue π h M s) volume t₀ τ := by
    have h1 : IntervalIntegrable (fun s ↦ (ψ + a * Att s) * h) volume t₀ τ :=
      ((intervalIntegrable_const.add (hAtt.const_mul a)).mul_const h)
    have h2 : IntervalIntegrable (fun s ↦ ε * a * socialValue π h M s) volume t₀ τ := by
      simpa [socialValue_apply, mul_assoc] using (hM.const_mul (ε * a * (π * h)))
    exact h1.add h2
  have hq_int : IntervalIntegrable q volume t₀ τ := by
    simpa [q, uIcc_of_le ht₀τ] using
      hrhs_int.continuousOn_mul (by simpa [uIcc_of_le ht₀τ] using hexp_cont)
  have hQ_cont : ContinuousOn (fun r ↦ ∫ s in t₀..r, q s) (Icc t₀ τ) := by
    simpa [uIcc_of_le ht₀τ] using
      intervalIntegral.continuousOn_primitive_interval' hq_int left_mem_uIcc
  have hcont : ContinuousOn
      (fun r ↦ E r * ((1 - π) * h * Real.exp (-((ψ + η) * τ + g τ)) +
        ((∫ s in t₀..τ, q s) - ∫ s in t₀..r, q s))) (Icc t₀ τ) :=
    hE_cont.mul (continuousOn_const.add (continuousOn_const.sub hQ_cont))
  exact hcont.congr (attackerValue_factor_eqOn ht₀τ hAtt hM)

/-- Along any continuous paths `Att` and `M` on `[t₀, τ]`, `X_0(·, τ)` solves Eq. (3.5):
`\partial_t X_0 = (\psi + a \Att_t + \eta) X_0 - (\psi + a \Att_t) h - \varepsilon a \Pi_t`
within `[t₀, τ]`. -/
theorem hasDerivWithinAt_attackerValue {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ attackerValue Att M π ψ η a ε h r τ)
      ((ψ + a * Att t + η) * attackerValue Att M π ψ η a ε h t τ -
        (ψ + a * Att t) * h - ε * a * socialValue π h M t) (Icc t₀ τ) t := by
  let g : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, a * Att u
  let E : ℝ → ℝ := fun r ↦ Real.exp ((ψ + η) * r + g r)
  let q : ℝ → ℝ := fun s ↦
    Real.exp (-((ψ + η) * s + g s)) *
      ((ψ + a * Att s) * h + ε * a * socialValue π h M s)
  have hAtt_int : IntervalIntegrable Att volume t₀ τ := hAtt.intervalIntegrable_of_Icc ht₀τ
  have hM_int : IntervalIntegrable M volume t₀ τ := hM.intervalIntegrable_of_Icc ht₀τ
  have hg_cont_fn : ContinuousOn (fun u ↦ a * Att u) (Icc t₀ τ) := continuousOn_const.mul hAtt
  have hg_int : IntervalIntegrable (fun u ↦ a * Att u) volume t₀ τ := hAtt_int.const_mul a
  have hg_cont : ContinuousOn g (Icc t₀ τ) := by
    simpa [g, uIcc_of_le ht₀τ] using
      intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  have hq_cont : ContinuousOn q (Icc t₀ τ) := by
    have h1 : ContinuousOn (fun s ↦ Real.exp (-((ψ + η) * s + g s))) (Icc t₀ τ) :=
      Real.continuous_exp.comp_continuousOn
        (((continuousOn_const.mul continuousOn_id).add hg_cont).neg)
    have h2 : ContinuousOn (fun s ↦ (ψ + a * Att s) * h + ε * a * socialValue π h M s)
        (Icc t₀ τ) := by
      have hM_term : ContinuousOn (fun s ↦ ε * a * socialValue π h M s) (Icc t₀ τ) := by
        have hM' : ContinuousOn (fun s ↦ (ε * a * (π * h)) * M s) (Icc t₀ τ) :=
          continuousOn_const.mul hM
        exact hM'.congr fun s _ ↦ by simp only [socialValue_apply]; ring
      exact ((continuousOn_const.add hg_cont_fn).mul continuousOn_const).add hM_term
    exact h1.mul h2
  have heq := attackerValue_factor_eqOn (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h)
    ht₀τ hAtt_int hM_int
  have hd_g : HasDerivWithinAt g (a * Att t) (Icc t₀ τ) t :=
    integral_hasDerivWithinAt_Icc ht₀τ hg_cont_fn ht
  have hd_q : HasDerivWithinAt (fun r ↦ ∫ s in t₀..r, q s) (q t) (Icc t₀ τ) t :=
    integral_hasDerivWithinAt_Icc ht₀τ hq_cont ht
  have hd_E : HasDerivWithinAt E (E t * ((ψ + η) + a * Att t)) (Icc t₀ τ) t := by
    have hlin : HasDerivWithinAt (fun r ↦ (ψ + η) * r + g r) ((ψ + η) + a * Att t)
        (Icc t₀ τ) t := by
      have h1 : HasDerivWithinAt (fun r ↦ (ψ + η) * r) (ψ + η) (Icc t₀ τ) t := by
        simpa using (hasDerivWithinAt_id t (Icc t₀ τ)).const_mul (ψ + η)
      exact h1.add hd_g
    simpa [E, mul_comm] using hlin.exp
  have hd_inner : HasDerivWithinAt
      (fun r ↦ (1 - π) * h * Real.exp (-((ψ + η) * τ + g τ)) +
        ((∫ s in t₀..τ, q s) - ∫ s in t₀..r, q s)) (-q t) (Icc t₀ τ) t := by
    simpa using (hd_q.const_sub (∫ s in t₀..τ, q s)).const_add
      ((1 - π) * h * Real.exp (-((ψ + η) * τ + g τ)))
  have hd_prod := hd_E.mul hd_inner
  have hd_X := hd_prod.congr_of_eventuallyEq_of_mem
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq) ht
  refine hd_X.congr_deriv ?_
  have hX_val : attackerValue Att M π ψ η a ε h t τ =
      E t * ((1 - π) * h * Real.exp (-((ψ + η) * τ + g τ)) +
        ((∫ s in t₀..τ, q s) - ∫ s in t₀..t, q s)) := heq ht
  have hcancel : E t * Real.exp (-((ψ + η) * t + g t)) = 1 := by
    simp only [E, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hEq_qt : E t * (-q t) = -((ψ + a * Att t) * h + ε * a * socialValue π h M t) := by
    simp only [q]
    calc
      E t * -(Real.exp (-((ψ + η) * t + g t)) *
          ((ψ + a * Att t) * h + ε * a * socialValue π h M t))
          = -(E t * Real.exp (-((ψ + η) * t + g t)) *
              ((ψ + a * Att t) * h + ε * a * socialValue π h M t)) := by ring
      _ = -((ψ + a * Att t) * h + ε * a * socialValue π h M t) := by rw [hcancel, one_mul]
  rw [hX_val]
  calc
    E t * (ψ + η + a * Att t) *
        ((1 - π) * h * Real.exp (-((ψ + η) * τ + g τ)) +
          ((∫ s in t₀..τ, q s) - ∫ s in t₀..t, q s)) +
        E t * -q t
        = (ψ + a * Att t + η) *
            (E t * ((1 - π) * h * Real.exp (-((ψ + η) * τ + g τ)) +
              ((∫ s in t₀..τ, q s) - ∫ s in t₀..t, q s))) +
            E t * (-q t) := by ring
    _ = (ψ + a * Att t + η) *
          (E t * ((1 - π) * h * Real.exp (-((ψ + η) * τ + g τ)) +
            ((∫ s in t₀..τ, q s) - ∫ s in t₀..t, q s))) -
          (ψ + a * Att t) * h - ε * a * socialValue π h M t := by
      rw [hEq_qt]
      ring

/-- Uniqueness for Eq. (3.5) on `[t₀, τ]`: any continuous function `X` on `[t₀, τ]` solving
`\partial_t X = (\psi + a \Att_t + \eta) X - (\psi + a \Att_t) h - \varepsilon a \Pi_t` on
`(t₀, τ)` with `X(τ) = (1 - π) h` coincides with `attackerValue Att M π ψ η a ε h · τ`. -/
theorem eq_attackerValue_of_ode {Att M X : ℝ → ℝ} {π ψ η a ε h t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hX_cont : ContinuousOn X (Icc t₀ τ)) (hX_term : X τ = (1 - π) * h)
    (hX_ode : ∀ t ∈ Ioo t₀ τ,
      HasDerivAt X ((ψ + a * Att t + η) * X t - (ψ + a * Att t) * h -
        ε * a * socialValue π h M t) t) :
    EqOn X (fun t ↦ attackerValue Att M π ψ η a ε h t τ) (Icc t₀ τ) := by
  let D : ℝ → ℝ := fun t ↦ X t - attackerValue Att M π ψ η a ε h t τ
  have hD_zero : EqOn D (fun _ ↦ 0) (Icc t₀ τ) :=
    eq_zero_of_backward_linear_ode (c := fun x ↦ ψ + a * Att x + η)
      (hX_cont.sub (continuousOn_attackerValue ht₀τ
        (hAtt.intervalIntegrable_of_Icc ht₀τ) (hM.intervalIntegrable_of_Icc ht₀τ)))
      ((continuousOn_const.add (continuousOn_const.mul hAtt)).add continuousOn_const)
      (by simp only [D, hX_term, attackerValue_self, sub_self])
      fun t ht ↦ by
        have hV_deriv := (hasDerivWithinAt_attackerValue (π := π) (ψ := ψ) (η := η) (a := a)
          (ε := ε) (h := h) ht₀τ hAtt hM (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)
        refine ((hX_ode t ht).sub hV_deriv).congr_deriv ?_
        simp only [D]
        ring
  intro t ht
  exact sub_eq_zero.mp (hD_zero ht)

/-- Along any continuous paths `Att` and `M` on `[t₀, τ]`, `G(·, τ) = X_0 - W_0` solves the
backward gain ODE `\partial_t G = (\psi + \eta + a \Att_t) G + (\psi + \eta) W_0 - \psi h -
\varepsilon a \Pi_t` within `[t₀, τ]` (`app:proofs`, proof of `lem:rep`). -/
theorem hasDerivWithinAt_attackGain {Att M : ℝ → ℝ} {π ψ η a ε h t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ attackGain Att M π ψ η a ε h r τ)
      ((ψ + η + a * Att t) * attackGain Att M π ψ η a ε h t τ +
        (ψ + η) * nonAttackerValue Att π a h t τ - ψ * h -
        ε * a * socialValue π h M t) (Icc t₀ τ) t := by
  have hX := hasDerivWithinAt_attackerValue (π := π) (ψ := ψ) (η := η) (a := a) (ε := ε) (h := h)
    ht₀τ hAtt hM ht
  have hW := hasDerivWithinAt_nonAttackerValue (π := π) (a := a) (h := h) ht₀τ hAtt ht
  refine (hX.sub hW).congr_deriv ?_
  simp only [attackGain_apply]
  ring

end ValueODEs

end Papers.arxiv_2610_00902
