module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Minchev, "On a moment determinacy
   conjecture of Bertoin and Yor", arXiv:2607.00132v1, https://arxiv.org/abs/2607.00132v1, DOI:
   https://doi.org/10.1214/26-ecp829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.BertoinYorIdentity
public import PaperLib.Probability.LevyProcess.ExponentialFunctional
public import PaperLib.Probability.LevyProcess.RealLevySemigroup
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Standing Assumptions, Exponential Functionals, and Laplace Exponent

Core definitions and basic API for Martin Minchev, *"On a moment determinacy conjecture of
Bertoin and Yor"* (`arXiv:2607.00132`), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.00132».IsStandingLevy`: standing hypotheses (`eq:standing`) on an
  unkilled real-valued càdlàg Lévy process `ξ` under `P` (`ψ(q) < ∞` for `q ≥ 0` and
  `0 < 𝔼[ξ 1] < ∞`).
* `Papers.«arxiv-2607.00132».laplaceExponent`: the Laplace exponent `ψ(q) = log 𝔼[exp (q * ξ 1)]`
  together with `hasDerivWithinAt_laplaceExponent_zero` and `laplaceExponent_pos_of_pos`.
* `Papers.«arxiv-2607.00132».recipExpFunctional`: the reciprocal exponential functional
  `X_ξ = (expFunctional ξ)⁻¹` together with measurability, a.s. positivity, and finite positive
  polynomial moments.
* `Papers.«arxiv-2607.00132».lawExpFunctional` and
  `Papers.«arxiv-2607.00132».lawRecipExpFunctional`: Borel probability laws of `expFunctional ξ`
  and `recipExpFunctional ξ` on `ℝ`, concentrated on `(0, ∞)`.
* `Papers.«arxiv-2607.00132».levyMeasureOf`: the Lévy measure `Π` of `ξ` from its canonical real
  Lévy triplet.
* `Papers.«arxiv-2607.00132».isStandingLevy_linearDrift`: joint non-vacuity witness via positive
  deterministic linear drift.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_00132

open MeasureTheory ProbabilityTheory

section StandingAssumptions

/-- Standing assumptions (`eq:standing` in `arXiv:2607.00132`): `ξ` is an unkilled
real-valued càdlàg Lévy process under `P` with finite exponential moments of all nonnegative
orders (`ψ(q) < ∞` for all `q ≥ 0`) and finite strictly positive mean `0 < 𝔼[ξ 1] < ∞`. -/
structure IsStandingLevy {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℝ → Ω → ℝ) : Prop where
  /-- `ξ` is a real-valued càdlàg Lévy process under `P`. -/
  isLevyProcess : IsLevyProcess P ξ
  /-- `ξ 1` has finite exponential moments of all nonnegative orders `q ≥ 0`. -/
  integrable_exp_mul : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P
  /-- `ξ 1` is `P`-integrable (finite first moment). -/
  integrable_one : Integrable (ξ 1) P
  /-- `ξ 1` has strictly positive mean `0 < 𝔼[ξ 1]`. -/
  mean_one_pos : 0 < ∫ ω, ξ 1 ω ∂P

/-- The underlying measure `P` of a standing Lévy process is a probability measure. -/
theorem IsStandingLevy.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsStandingLevy P ξ) :
    IsProbabilityMeasure P :=
  hξ.isLevyProcess.isProbabilityMeasure

end StandingAssumptions

section LaplaceExponent

/-- The Laplace exponent `ψ(q) = log 𝔼[exp (q * ξ 1)]` of a real-valued process `ξ` under `P`. -/
def laplaceExponent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℝ → Ω → ℝ) (q : ℝ) : ℝ :=
  cgf (ξ 1) P q

/-- Unapplied defining identity for `laplaceExponent`. -/
theorem laplaceExponent_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℝ → Ω → ℝ) :
    laplaceExponent P ξ = fun q ↦ cgf (ξ 1) P q := (rfl)

/-- Pointwise evaluation formula for `laplaceExponent`. -/
@[simp, grind =]
theorem laplaceExponent_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℝ → Ω → ℝ) (q : ℝ) :
    laplaceExponent P ξ q = cgf (ξ 1) P q := (rfl)

section LaplaceProps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}

/-- Right-derivative identity `ψ'(0+) = 𝔼[ξ 1]` under the standing assumptions. -/
theorem hasDerivWithinAt_laplaceExponent_zero (hξ : IsStandingLevy P ξ) :
    HasDerivWithinAt (laplaceExponent P ξ) (∫ ω, ξ 1 ω ∂P) (Set.Ici 0) 0 := by
  rw [laplaceExponent_def]
  exact hasDerivWithinAt_cgf_zero hξ.isLevyProcess hξ.integrable_exp_mul hξ.integrable_one

/-- Jensen lower bound `q * 𝔼[ξ 1] ≤ ψ(q)` for `q ≥ 0` under the standing assumptions. -/
theorem mul_le_laplaceExponent_of_nonneg (hξ : IsStandingLevy P ξ) {q : ℝ} (hq : 0 ≤ q) :
    q * ∫ ω, ξ 1 ω ∂P ≤ laplaceExponent P ξ q := by
  rw [laplaceExponent_apply]
  exact mul_le_cgf_of_nonneg hξ.isLevyProcess hξ.integrable_exp_mul hξ.integrable_one hq

/-- Under the standing assumptions, `ψ(q) > 0` for every `q > 0`. -/
theorem laplaceExponent_pos_of_pos (hξ : IsStandingLevy P ξ) {q : ℝ} (hq : 0 < q) :
    0 < laplaceExponent P ξ q :=
  (mul_pos hq hξ.mean_one_pos).trans_le (mul_le_laplaceExponent_of_nonneg hξ hq.le)

/-- Under the standing assumptions, `ψ(0) = 0`. -/
theorem laplaceExponent_zero (hξ : IsStandingLevy P ξ) :
    laplaceExponent P ξ 0 = 0 := by
  have := hξ.isProbabilityMeasure
  rw [laplaceExponent_apply, cgf_zero]

end LaplaceProps

end LaplaceExponent

section ReciprocalAndLaws

/-- The reciprocal exponential functional `X_ξ = 1 / I_ξ`. -/
def recipExpFunctional {Ω : Type*} (ξ : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  (expFunctional ξ ω)⁻¹

/-- Unapplied defining identity for `recipExpFunctional`. -/
theorem recipExpFunctional_def {Ω : Type*} (ξ : ℝ → Ω → ℝ) :
    recipExpFunctional ξ = fun ω ↦ (expFunctional ξ ω)⁻¹ := (rfl)

/-- Pointwise evaluation formula for `recipExpFunctional`. -/
@[simp, grind =]
theorem recipExpFunctional_apply {Ω : Type*} (ξ : ℝ → Ω → ℝ) (ω : Ω) :
    recipExpFunctional ξ ω = (expFunctional ξ ω)⁻¹ := (rfl)

/-- `recipExpFunctional ξ` is everywhere nonnegative. -/
theorem recipExpFunctional_nonneg {Ω : Type*} (ξ : ℝ → Ω → ℝ) (ω : Ω) :
    0 ≤ recipExpFunctional ξ ω := by
  rw [recipExpFunctional_apply]
  exact inv_nonneg.mpr (expFunctional_nonneg ξ ω)

section StandingLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}

/-- `recipExpFunctional ξ` is measurable under the standing assumptions. -/
theorem measurable_recipExpFunctional (hξ : IsStandingLevy P ξ) :
    Measurable (recipExpFunctional ξ) := by
  rw [recipExpFunctional_def]
  exact (measurable_expFunctional hξ.isLevyProcess).inv

/-- Under the standing assumptions, `t ↦ exp (-ξ t)` is integrable on `(0, ∞)` almost surely,
so the exponential functional `expFunctional ξ` is finite almost surely. -/
theorem ae_integrableOn_exp_neg_Ioi_of_standing (hξ : IsStandingLevy P ξ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun t ↦ Real.exp (-ξ t ω)) (Set.Ioi 0) volume :=
  ae_integrableOn_exp_neg_Ioi hξ.isLevyProcess hξ.integrable_one hξ.mean_one_pos

/-- Under the standing assumptions, `0 < expFunctional ξ` almost surely. -/
theorem ae_pos_expFunctional_of_standing (hξ : IsStandingLevy P ξ) :
    ∀ᵐ ω ∂P, 0 < expFunctional ξ ω :=
  ae_pos_expFunctional hξ.isLevyProcess hξ.integrable_one hξ.mean_one_pos

/-- Under the standing assumptions, `0 < recipExpFunctional ξ` almost surely. -/
theorem ae_pos_recipExpFunctional (hξ : IsStandingLevy P ξ) :
    ∀ᵐ ω ∂P, 0 < recipExpFunctional ξ ω :=
  (ae_pos_expFunctional_of_standing hξ).mono fun _ h ↦ by
    rw [recipExpFunctional_apply]
    exact inv_pos.mpr h

/-- Under the standing assumptions, `recipExpFunctional ξ` has finite moments of all orders
`k : ℕ`. -/
theorem integrable_pow_recipExpFunctional (hξ : IsStandingLevy P ξ) (k : ℕ) :
    Integrable (fun ω ↦ recipExpFunctional ξ ω ^ k) P := by
  simpa only [recipExpFunctional_apply] using
    integrable_inv_pow_expFunctional hξ.isLevyProcess hξ.integrable_exp_mul hξ.integrable_one
      hξ.mean_one_pos k

/-- The law of `expFunctional ξ` as a Borel probability measure on `ℝ`. -/
def lawExpFunctional (hξ : IsStandingLevy P ξ) : ProbabilityMeasure ℝ :=
  ⟨P.map (expFunctional ξ),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_expFunctional hξ.isLevyProcess).aemeasurable).mpr hξ.isProbabilityMeasure⟩

/-- Underlying `Measure ℝ` of `lawExpFunctional hξ`. -/
@[simp]
theorem coe_lawExpFunctional (hξ : IsStandingLevy P ξ) :
    (lawExpFunctional hξ : Measure ℝ) = P.map (expFunctional ξ) := (rfl)

/-- The law of `recipExpFunctional ξ` as a Borel probability measure on `ℝ`. -/
def lawRecipExpFunctional (hξ : IsStandingLevy P ξ) : ProbabilityMeasure ℝ :=
  ⟨P.map (recipExpFunctional ξ),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_recipExpFunctional hξ).aemeasurable).mpr hξ.isProbabilityMeasure⟩

/-- Underlying `Measure ℝ` of `lawRecipExpFunctional hξ`. -/
@[simp]
theorem coe_lawRecipExpFunctional (hξ : IsStandingLevy P ξ) :
    (lawRecipExpFunctional hξ : Measure ℝ) = P.map (recipExpFunctional ξ) := (rfl)

/-- `lawExpFunctional hξ` is almost surely strictly positive. -/
theorem ae_pos_lawExpFunctional (hξ : IsStandingLevy P ξ) :
    ∀ᵐ x : ℝ ∂(lawExpFunctional hξ : Measure ℝ), 0 < x := by
  rw [coe_lawExpFunctional,
    ae_map_iff (measurable_expFunctional hξ.isLevyProcess).aemeasurable measurableSet_Ioi]
  exact ae_pos_expFunctional_of_standing hξ

/-- `lawExpFunctional hξ` assigns zero mass to `(-∞, 0]`. -/
theorem lawExpFunctional_Iic_zero (hξ : IsStandingLevy P ξ) :
    (lawExpFunctional hξ : Measure ℝ) (Set.Iic 0) = 0 := by
  have hae := ae_pos_lawExpFunctional hξ
  rw [ae_iff] at hae
  simpa only [not_lt, Set.Iic_def] using hae

/-- `lawRecipExpFunctional hξ` is almost surely strictly positive. -/
theorem ae_pos_lawRecipExpFunctional (hξ : IsStandingLevy P ξ) :
    ∀ᵐ x : ℝ ∂(lawRecipExpFunctional hξ : Measure ℝ), 0 < x := by
  rw [coe_lawRecipExpFunctional,
    ae_map_iff (measurable_recipExpFunctional hξ).aemeasurable measurableSet_Ioi]
  exact ae_pos_recipExpFunctional hξ

/-- `lawRecipExpFunctional hξ` assigns zero mass to `(-∞, 0]`. -/
theorem lawRecipExpFunctional_Iic_zero (hξ : IsStandingLevy P ξ) :
    (lawRecipExpFunctional hξ : Measure ℝ) (Set.Iic 0) = 0 := by
  have hae := ae_pos_lawRecipExpFunctional hξ
  rw [ae_iff] at hae
  simpa only [not_lt, Set.Iic_def] using hae

/-- All polynomial moments `x ↦ x ^ k` are integrable with respect to
`lawRecipExpFunctional hξ`. -/
theorem integrable_pow_lawRecipExpFunctional (hξ : IsStandingLevy P ξ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (lawRecipExpFunctional hξ : Measure ℝ) := by
  rw [coe_lawRecipExpFunctional,
    integrable_map_measure (continuous_pow k).aestronglyMeasurable
      (measurable_recipExpFunctional hξ).aemeasurable]
  exact integrable_pow_recipExpFunctional hξ k

/-- Moment transfer between `lawRecipExpFunctional hξ` and `recipExpFunctional ξ`. -/
theorem integral_pow_lawRecipExpFunctional_eq (hξ : IsStandingLevy P ξ) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(lawRecipExpFunctional hξ : Measure ℝ) =
      ∫ ω, recipExpFunctional ξ ω ^ k ∂P := by
  rw [coe_lawRecipExpFunctional,
    integral_map (measurable_recipExpFunctional hξ).aemeasurable
      (continuous_pow k).aestronglyMeasurable]

/-- `lawRecipExpFunctional hξ` is the pushforward of `lawExpFunctional hξ` under `x ↦ x⁻¹`. -/
theorem lawRecipExpFunctional_eq_map_inv (hξ : IsStandingLevy P ξ) :
    lawRecipExpFunctional hξ = (lawExpFunctional hξ).map (fun x : ℝ ↦ x⁻¹) := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [coe_lawRecipExpFunctional, ProbabilityMeasure.toMeasure_map, coe_lawExpFunctional,
    Measure.map_map measurable_inv (measurable_expFunctional hξ.isLevyProcess)]
  rfl

end StandingLaws

end ReciprocalAndLaws

section LevyMeasureAndWitness

/-- The Lévy measure `Π` of a standing Lévy process `ξ`, extracted from its canonical real Lévy
triplet. -/
def levyMeasureOf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}
    (hξ : IsStandingLevy P ξ) : Measure ℝ :=
  hξ.isLevyProcess.realLevyTriplet.levyMeasure

/-- Unapplied defining identity for `levyMeasureOf`. -/
theorem levyMeasureOf_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}
    (hξ : IsStandingLevy P ξ) :
    levyMeasureOf hξ = hξ.isLevyProcess.realLevyTriplet.levyMeasure := (rfl)

/-- `levyMeasureOf hξ` is a Lévy measure on `ℝ`. -/
theorem isLevyMeasure_levyMeasureOf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsStandingLevy P ξ) :
    IsLevyMeasure (levyMeasureOf hξ) :=
  hξ.isLevyProcess.realLevyTriplet.isLevyMeasure

/-- Joint non-vacuity lemma for `IsStandingLevy`: for any `c > 0`, the deterministic positive
linear drift `ξ t () := t * c` under `Measure.dirac ()` satisfies `IsStandingLevy` and has zero
Lévy measure (`levyMeasureOf h = 0`). -/
theorem isStandingLevy_linearDrift {c : ℝ} (hc : 0 < c) :
    ∃ h : IsStandingLevy (Measure.dirac ()) (fun t (_ : Unit) ↦ t * c),
      levyMeasureOf h = 0 := by
  have hlevy : IsLevyProcess (Measure.dirac ()) (fun t (_ : Unit) ↦ t * c) :=
    (expFunctional_linearDrift_witness hc (k := 1)).1
  have hstand : IsStandingLevy (Measure.dirac ()) (fun t (_ : Unit) ↦ t * c) :=
    { isLevyProcess := hlevy
      integrable_exp_mul := fun _ _ ↦ integrable_const _
      integrable_one := integrable_const _
      mean_one_pos := by simpa using hc }
  refine ⟨hstand, ?_⟩
  let τ₀ : RealLevyTriplet :=
    { drift := c
      var := 0
      var_nonneg := le_rfl
      levyMeasure := 0
      isLevyMeasure := ⟨by simp, by simp⟩ }
  have hmap : (Measure.dirac ()).map (fun _ : Unit ↦ (1 : ℝ) * c) = Measure.dirac c := by
    rw [Measure.map_dirac' measurable_const (), one_mul]
  have hreal : Measure.dirac c = realLevyMeasure τ₀ := by
    refine realLevyMeasure_eq_of_charFun fun u ↦ ?_
    rw [charFun_apply, integral_dirac, realLevyExponent_def]
    simp [τ₀, mul_comm]
  have htrip : hlevy.realLevyTriplet = τ₀ := by
    rw [IsLevyProcess.realLevyTriplet_def]
    refine RealLevyTriplet.ofInfinitelyDivisible_eq _ ?_
    simpa [IsLevyProcess.isConvSemigroup_map, hmap] using hreal
  rw [levyMeasureOf_def, htrip]

end LevyMeasureAndWitness

end Papers.arxiv_2607_00132
