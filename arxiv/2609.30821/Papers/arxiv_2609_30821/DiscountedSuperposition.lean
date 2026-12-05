module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, Milan Korda,
   "Bounding extreme events in dynamical systems over an infinite time horizon",
   arXiv:2609.30821 (v1), https://arxiv.org/abs/2609.30821v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30821.ClockEquivalence
public import Papers.arxiv_2609_30821.Superposition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Discounted and Artificial-Clock Superposition Principles

This module formalizes the one-to-one equivalence between the standard weak Liouville equation and
the time-discounted weak Liouville equation, the superposition principle for the time-discounted
Liouville equation, the superposition principle for the discounted artificial-clock Liouville
equation, and admissible hitting-trajectory extraction from positive terminal mass from Section 4.2
and Section 4.3 of Sehnalová and Korda, *Bounding extreme events in dynamical systems over an
infinite time horizon* (`arXiv:2609.30821v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_30821.discountMeasure`,
  `Papers.arxiv_2609_30821.undiscountMeasure`,
  `Papers.arxiv_2609_30821.undiscountMeasure_discountMeasure`,
  `Papers.arxiv_2609_30821.discountMeasure_undiscountMeasure`: exponential time-discounting
  (`e^{-α t} dμ`) and time-undiscounting (`e^{α t} dν`) measure transformations and their
  unconditional mutual-inverse identities, Radon-support preservation, and Bochner integral
  transfer identities.
- `Papers.arxiv_2609_30821.IsLiouvilleSolution.discount`,
  `Papers.arxiv_2609_30821.IsDiscountedLiouvilleSolution.undiscount`,
  `Papers.arxiv_2609_30821.discountedLiouvillePairEquiv`,
  `Papers.arxiv_2609_30821.discountedLiouvilleProbEquiv`: forward and inverse equivalence between
  weak solutions of the standard Liouville equation and weak solutions of the discounted Liouville
  equation with probability initial measure on `{0} × X₀`, packaged as bijections both for fixed
  `μ₀` and on full measure triples `(μ₀, μ, μ_T) ↔ (μ₀, ν, ν_T)`.
- `Papers.arxiv_2609_30821.discounted_superposition_principle`: superposition principle for the
  time-discounted Liouville equation on `[0, ∞) × X`, including bounded Borel occupation and
  terminal integral representations.
- `Papers.arxiv_2609_30821.clock_superposition_principle`: superposition principle for the
  discounted artificial-clock Liouville equation on `[0, 1] × X`, including bounded Borel
  occupation and terminal integral representations.
- `Papers.arxiv_2609_30821.exists_admissible_hit_of_discountedLiouvilleSolution_pos`,
  `Papers.arxiv_2609_30821.exists_admissible_hit_of_clockLiouvilleSolution_pos`: extraction of a
  finite-horizon admissible trajectory reaching a measurable target set `S` whenever a terminal
  measure supported on `[0, ∞) × S` or `[0, 1] × S` has strictly positive total mass.

## Source correspondence

- `main_submitted.tex`, Section 4.2, Proposition 4
  (`\label{prop:discounted_equivalence}`, lines 754–836):
  `discountMeasure`, `undiscountMeasure`, `undiscountMeasure_discountMeasure`,
  `discountMeasure_undiscountMeasure`, `discountMeasure_superpositionOccupationMeasure_univ_le`,
  `discountMeasure_terminal_univ_le`, `IsLiouvilleSolution.discount`,
  `IsDiscountedLiouvilleSolution.undiscount`, `discountedLiouvillePairEquiv`,
  `discountedLiouvilleProbEquiv`.
- `main_submitted.tex`, Section 4.2, Corollary 1
  (`\label{cor:superposition_discounted}`, lines 842–886):
  `discounted_superposition_principle`,
  `exists_admissible_hit_of_discountedLiouvilleSolution_pos`.
- `main_submitted.tex`, Section 4.3, Corollary 2
  (`\label{cor:superposition_discounted_clock}`, lines 1196–1240):
  `clock_superposition_principle`, `exists_admissible_hit_of_clockLiouvilleSolution_pos`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_30821

private abbrev TimeState (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin n)

/-! ### Part 1: Discounting and Undiscounting Measure Transformations -/

/-- Exponential time-discounting transformation `dν(t, x) = e^{-α t} dμ(t, x)` on Borel measures
on `ℝ × ℝⁿ`. -/
noncomputable def discountMeasure {n : ℕ} (α : ℝ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  μ.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-α * p.1)))

theorem discountMeasure_def {n : ℕ} (α : ℝ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    discountMeasure α μ =
      μ.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-α * p.1))) := by rfl

/-- Exponential time-undiscounting transformation `dμ(t, x) = e^{α t} dν(t, x)` on Borel measures
on `ℝ × ℝⁿ`. -/
noncomputable def undiscountMeasure {n : ℕ} (α : ℝ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  ν.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (α * p.1)))

theorem undiscountMeasure_def {n : ℕ} (α : ℝ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    undiscountMeasure α ν =
      ν.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (α * p.1))) := by rfl

private theorem continuous_expTime {n : ℕ} (β : ℝ) :
    Continuous (fun p : TimeState n ↦ Real.exp (β * p.1)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_fst)

private theorem measurable_expWeight {n : ℕ} (β : ℝ) :
    Measurable (fun p : TimeState n ↦ ENNReal.ofReal (Real.exp (β * p.1))) :=
  (continuous_expTime β).measurable.ennreal_ofReal

@[simp]
theorem discountMeasure_zero {n : ℕ} (α : ℝ) :
    discountMeasure (n := n) α 0 = 0 := by
  simp [discountMeasure_def]

@[simp]
theorem undiscountMeasure_zero {n : ℕ} (α : ℝ) :
    undiscountMeasure (n := n) α 0 = 0 := by
  simp [undiscountMeasure_def]

theorem discountMeasure_eq_undiscountMeasure_neg {n : ℕ} (α : ℝ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    discountMeasure α μ = undiscountMeasure (-α) μ := by
  rfl

theorem undiscountMeasure_eq_discountMeasure_neg {n : ℕ} (α : ℝ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    undiscountMeasure α ν = discountMeasure (-α) ν := by
  simp [discountMeasure_def, undiscountMeasure_def]

@[simp]
theorem discountMeasure_trajOccupationMeasure {n : ℕ} (α : ℝ) (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    discountMeasure α (trajOccupationMeasure τ γ) =
      trajDiscountedOccupationMeasure α τ γ := by
  rw [discountMeasure_def, trajDiscountedOccupationMeasure_def]

@[simp]
theorem discountMeasure_trajTerminalMeasure {n : ℕ} (α : ℝ) (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    discountMeasure α (trajTerminalMeasure τ γ) =
      trajDiscountedTerminalMeasure α τ γ := by
  rw [discountMeasure_def, trajDiscountedTerminalMeasure_def]

/-- Undiscounting is a left inverse to discounting on all Borel measures on `ℝ × ℝⁿ`. -/
@[simp, grind =]
theorem undiscountMeasure_discountMeasure {n : ℕ} (α : ℝ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    undiscountMeasure α (discountMeasure α μ) = μ := by
  rw [discountMeasure_def, undiscountMeasure_def,
    ← withDensity_mul μ (measurable_expWeight (-α)) (measurable_expWeight α)]
  have hprod : ((fun p : TimeState n ↦ ENNReal.ofReal (Real.exp (-α * p.1))) *
      fun p : TimeState n ↦ ENNReal.ofReal (Real.exp (α * p.1))) = 1 := by
    ext p
    simp only [Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    have hzero : -α * p.1 + α * p.1 = 0 := by ring
    rw [hzero, Real.exp_zero, ENNReal.ofReal_one]
  rw [hprod, withDensity_one]

/-- Discounting is a right inverse to undiscounting on all Borel measures on `ℝ × ℝⁿ`. -/
@[simp, grind =]
theorem discountMeasure_undiscountMeasure {n : ℕ} (α : ℝ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    discountMeasure α (undiscountMeasure α ν) = ν := by
  rw [undiscountMeasure_eq_discountMeasure_neg, discountMeasure_eq_undiscountMeasure_neg,
    undiscountMeasure_discountMeasure]

/-- Exponential density weighting preserves `IsRadonSupported` on any subset `Ω` because the
multiplier `e^{β t}` is continuous (hence locally bounded on open time-state neighborhoods) and
vanishes on `μ`-null sets. -/
private theorem isRadonSupported_withExpDensity {n : ℕ}
    {Ω : Set (TimeState n)} (β : ℝ) {μ : Measure (TimeState n)}
    (hμ : IsRadonSupported Ω μ) :
    IsRadonSupported Ω (μ.withDensity fun p ↦ ENNReal.ofReal (Real.exp (β * p.1))) := by
  have := hμ.isLocallyFiniteMeasure
  have hloc : IsLocallyFiniteMeasure
      (μ.withDensity fun p : TimeState n ↦ ENNReal.ofReal (Real.exp (β * p.1))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (continuous_expTime β)
  exact isRadonSupported_iff.mpr ⟨hloc, withDensity_null _ hμ.compl_eq_zero⟩

/-- Time discounting preserves `IsRadonSupported` on any subset `Ω ⊆ ℝ × ℝⁿ`. -/
theorem IsRadonSupported.discountMeasure {n : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (α : ℝ)
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))} (hμ : IsRadonSupported Ω μ) :
    IsRadonSupported Ω (discountMeasure α μ) :=
  isRadonSupported_withExpDensity (-α) hμ

/-- Time undiscounting preserves `IsRadonSupported` on any subset `Ω ⊆ ℝ × ℝⁿ`. -/
theorem IsRadonSupported.undiscountMeasure {n : ℕ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (α : ℝ)
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))} (hν : IsRadonSupported Ω ν) :
    IsRadonSupported Ω (undiscountMeasure α ν) :=
  isRadonSupported_withExpDensity α hν

/-- Bochner integration against `μ.withDensity (p ↦ ofReal (exp (β p.1)))` pulls back to Bochner
integration of `p ↦ exp (β p.1) * g p` against `μ`. -/
private theorem integral_withExpDensity {n : ℕ} (β : ℝ)
    (μ : Measure (TimeState n)) (g : TimeState n → ℝ) :
    ∫ p, g p ∂(μ.withDensity fun p ↦ ENNReal.ofReal (Real.exp (β * p.1))) =
      ∫ p, Real.exp (β * p.1) * g p ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_expWeight β)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Bochner integral identity for `discountMeasure α μ`. -/
theorem integral_discountMeasure {n : ℕ} (α : ℝ)
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ p, g p ∂(discountMeasure α μ) = ∫ p, Real.exp (-α * p.1) * g p ∂μ :=
  integral_withExpDensity (-α) μ g

/-- Bochner integral identity for `undiscountMeasure α ν`. -/
theorem integral_undiscountMeasure {n : ℕ} (α : ℝ)
    (ν : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ p, g p ∂(undiscountMeasure α ν) = ∫ p, Real.exp (α * p.1) * g p ∂ν :=
  integral_withExpDensity α ν g

/-- Integrability characterization for `μ.withDensity (p ↦ ofReal (exp (β p.1)))`. -/
private theorem integrable_withExpDensity_iff {n : ℕ} (β : ℝ)
    {μ : Measure (TimeState n)} {g : TimeState n → ℝ} :
    Integrable g (μ.withDensity fun p ↦ ENNReal.ofReal (Real.exp (β * p.1))) ↔
      Integrable (fun p ↦ Real.exp (β * p.1) * g p) μ := by
  let w : TimeState n → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (β * p.1))
  have hw_meas : Measurable w := measurable_expWeight β
  have hw_pos : ∀ p : TimeState n, w p ≠ 0 :=
    fun p ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hw_lt : ∀ᵐ p ∂μ, w p < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hac₁ : μ.withDensity w ≪ μ := withDensity_absolutelyContinuous μ w
  have hac₂ : μ ≪ μ.withDensity w :=
    withDensity_absolutelyContinuous' hw_meas.aemeasurable (Eventually.of_forall hw_pos)
  have haesm_iff : AEStronglyMeasurable g (μ.withDensity w) ↔
      AEStronglyMeasurable (fun p ↦ Real.exp (β * p.1) * g p) μ := by
    refine ⟨fun hg ↦ (continuous_expTime β).measurable.aestronglyMeasurable.mul (hg.mono_ac hac₂),
      fun hprod ↦ ?_⟩
    have hinv : AEStronglyMeasurable (fun p : TimeState n ↦ Real.exp (-β * p.1)) μ :=
      (continuous_expTime (-β)).measurable.aestronglyMeasurable
    have hg_μ : AEStronglyMeasurable g μ := by
      refine (hinv.mul hprod).congr (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [← mul_assoc, ← Real.exp_add]
      have hz : -β * p.1 + β * p.1 = 0 := by ring
      rw [hz, Real.exp_zero, one_mul]
    exact hg_μ.mono_ac hac₁
  have hfin_iff : HasFiniteIntegral g (μ.withDensity w) ↔
      HasFiniteIntegral (fun p ↦ Real.exp (β * p.1) * g p) μ := by
    simp only [hasFiniteIntegral_iff_eNorm]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable μ hw_meas hw_lt]
    have heq : ((w * fun p ↦ ‖g p‖ₑ) : TimeState n → ℝ≥0∞) =
        fun p ↦ ‖Real.exp (β * p.1) * g p‖ₑ := by
      ext p
      simp only [Pi.mul_apply, w, Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [heq]
  exact and_congr haesm_iff hfin_iff

/-- Integrability against `discountMeasure α μ` is equivalent to integrability of
`p ↦ e^{-α p.1} g(p)` against `μ`. -/
theorem integrable_discountMeasure_iff {n : ℕ} (α : ℝ)
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    Integrable g (discountMeasure α μ) ↔
      Integrable (fun p ↦ Real.exp (-α * p.1) * g p) μ :=
  integrable_withExpDensity_iff (-α)

/-- Integrability against `undiscountMeasure α ν` is equivalent to integrability of
`p ↦ e^{α p.1} g(p)` against `ν`. -/
theorem integrable_undiscountMeasure_iff {n : ℕ} (α : ℝ)
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    {g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    Integrable g (undiscountMeasure α ν) ↔
      Integrable (fun p ↦ Real.exp (α * p.1) * g p) ν :=
  integrable_withExpDensity_iff α

/-! ### Part 2: Mass Bounds and Equivalence of Standard and Discounted Liouville Equations -/

/-- Exact improper Lebesgue integral `∫_[0, ∞) e^{-α t} dt = 1 / α` for `0 < α`. -/
private theorem lintegral_exp_neg_Ici {α : ℝ} (hα : 0 < α) :
    (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-α * t))) =
      ENNReal.ofReal (1 / α) := by
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -(1 / α) * Real.exp (-α * s)) (Real.exp (-α * t)) t := by
    intro t _
    have hd := (((hasDerivAt_id t).const_mul (-α)).exp).const_mul (-(1 / α))
    dsimp only [id_eq] at hd
    refine hd.congr_deriv ?_
    field_simp [hα.ne']
  have htend : Tendsto (fun s : ℝ ↦ -(1 / α) * Real.exp (-α * s)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun s : ℝ ↦ -α * s) atTop atBot := by
      simpa [mul_comm] using tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (-(1 / α))
  have hcont : ContinuousAt (fun s : ℝ ↦ -(1 / α) * Real.exp (-α * s)) 0 :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt
  have hint_Ici : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr (exp_neg_integrableOn_Ioi 0 hα)
  have hint_real : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) = 1 / α := by
    have heq := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv
      (exp_neg_integrableOn_Ioi 0 hα) htend
    simpa using heq
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ici
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_Ici_eq_integral_Ioi, hint_real]

/-- For `0 < α` and any Borel probability measure `η` on `StoppedCurveSpace n`, the discounted
superposition occupation measure has total mass at most `1 / α`. -/
theorem discountMeasure_superpositionOccupationMeasure_univ_le {n : ℕ}
    {α : ℝ} (hα : 0 < α) (η : Measure (StoppedCurveSpace n)) [IsProbabilityMeasure η] :
    discountMeasure α (superpositionOccupationMeasure η) Set.univ ≤
      ENNReal.ofReal (1 / α) := by
  rw [discountMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_superpositionOccupationMeasure η (measurable_expWeight (-α))]
  have hbound : ∀ ω : StoppedCurveSpace n,
      (∫⁻ t in activeTimeSet (stoppedTime ω), ENNReal.ofReal (Real.exp (-α * t))) ≤
        ENNReal.ofReal (1 / α) := fun ω ↦
    (lintegral_mono_set (activeTimeSet_subset_Ici (stoppedTime ω))).trans_eq
      (lintegral_exp_neg_Ici hα)
  calc
    (∫⁻ ω, (∫⁻ t in activeTimeSet (stoppedTime ω), ENNReal.ofReal (Real.exp (-α * t))) ∂η)
        ≤ ∫⁻ _ : StoppedCurveSpace n, ENNReal.ofReal (1 / α) ∂η := lintegral_mono hbound
    _ = ENNReal.ofReal (1 / α) := by simp

/-- For `0 ≤ α` and any Borel probability measure `η` on `StoppedCurveSpace n`, the discounted
terminal pushforward measure has total mass at most `1`. -/
theorem discountMeasure_terminal_univ_le {n : ℕ}
    {α : ℝ} (hα : 0 ≤ α) (η : Measure (StoppedCurveSpace n)) [IsProbabilityMeasure η] :
    discountMeasure α ((η.restrict {ω | stoppedTime ω < ⊤}).map evalTerm) Set.univ ≤ 1 := by
  rw [discountMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_map (measurable_expWeight (-α)) measurable_evalTerm]
  have hbound : ∀ ω : StoppedCurveSpace n,
      ENNReal.ofReal (Real.exp (-α * (evalTerm ω).1)) ≤ 1 := fun ω ↦ by
    rw [evalTerm_fst]
    refine ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) ENNReal.toReal_nonneg
  calc
    (∫⁻ ω in {ω | stoppedTime ω < ⊤}, ENNReal.ofReal (Real.exp (-α * (evalTerm ω).1)) ∂η)
        ≤ ∫⁻ _ in {ω | stoppedTime ω < ⊤}, (1 : ℝ≥0∞) ∂η := lintegral_mono hbound
    _ = η {ω | stoppedTime ω < ⊤} := setLIntegral_one _
    _ ≤ η Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ

/-- Pointwise discounted trajectory integration identity along any admissible stopped curve. -/
private theorem setIntegral_discountedLiouvilleOp_eq_of_isAdmissible {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : ℝ} (hα : 0 < α) {ω : StoppedCurveSpace n}
    (hω : IsAdmissibleTrajectory X X₀ f (stoppedTime ω) (stoppedCurve ω))
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsDiscountedTest X f α φ) :
    (∫ t in activeTimeSet (stoppedTime ω),
        Real.exp (-α * t) * discountedLiouvilleOp f α φ (t, stoppedCurve ω t)) =
      {ω : StoppedCurveSpace n | stoppedTime ω < ⊤}.indicator
        (fun ω ↦ Real.exp (-α * (stoppedTime ω).toReal) * φ (evalTerm ω)) ω -
        φ (evalInit ω) := by
  have hdisc := (isDiscountedLiouvilleSolution_iff.mp
    (isDiscountedLiouvilleSolution_of_admissible hα hω)).2.2.2 φ hφ
  obtain ⟨hφ_c1, _, _⟩ := isDiscountedTest_iff.mp hφ
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ stoppedTime ω) with h0 | hpos
  · simp only [← h0, activeTimeSet_zero, setIntegral_empty, Set.mem_ofPred_eq,
      ENNReal.zero_lt_top, indicator_of_mem, evalTerm_def, ENNReal.toReal_zero,
      mul_zero, Real.exp_zero, one_mul, evalInit_def, sub_self]
  · have hcont_φ : ContinuousOn (fun t ↦ φ (t, stoppedCurve ω t))
        (timeInterval (stoppedTime ω)) :=
      hφ_c1.continuousOn.comp (continuousOn_id.prodMk hω.continuousOn)
        fun _ ht ↦ ⟨nonneg_of_mem_timeInterval ht, trivial⟩
    have hcont_dop : ContinuousOn
        (fun t ↦ discountedLiouvilleOp f α φ (t, stoppedCurve ω t))
        (timeInterval (stoppedTime ω)) := by
      have hdop_eq : (fun t ↦ discountedLiouvilleOp f α φ (t, stoppedCurve ω t)) =
          fun t ↦ liouvilleOp f φ (t, stoppedCurve ω t) - α * φ (t, stoppedCurve ω t) :=
        funext fun t ↦ discountedLiouvilleOp_def f α φ (t, stoppedCurve ω t)
      rw [hdop_eq]
      exact (continuousOn_liouvilleOp_along_admissible hω hpos hφ_c1).sub
        (continuousOn_const.mul hcont_φ)
    have haesm_occ := aestronglyMeasurable_along_trajOccupationMeasure hω.continuousOn hcont_dop
    have haesm_prod : AEStronglyMeasurable
        (fun p : TimeState n ↦ Real.exp (-α * p.1) * discountedLiouvilleOp f α φ p)
        (trajOccupationMeasure (stoppedTime ω) (stoppedCurve ω)) :=
      (continuous_expTime (-α)).measurable.aestronglyMeasurable.mul haesm_occ
    have heq_occ : ∫ p, discountedLiouvilleOp f α φ p
          ∂(trajDiscountedOccupationMeasure α (stoppedTime ω) (stoppedCurve ω)) =
        ∫ t in activeTimeSet (stoppedTime ω),
          Real.exp (-α * t) * discountedLiouvilleOp f α φ (t, stoppedCurve ω t) := by
      rw [← discountMeasure_trajOccupationMeasure, integral_discountMeasure,
        integral_trajOccupationMeasure
          (hω.continuousOn.mono (activeTimeSet_subset_timeInterval _)) haesm_prod]
    have hliouv := hdisc.2.2.2
    rw [heq_occ, integral_trajInitialMeasure] at hliouv
    by_cases htop : stoppedTime ω = ⊤
    · simp only [htop, trajDiscountedTerminalMeasure_top, integral_zero_measure,
        sub_zero] at hliouv
      simp only [Set.mem_ofPred_eq, htop, lt_self_iff_false, not_false_eq_true,
        indicator_of_notMem, evalInit_def, zero_sub]
      linarith
    · have hlt : stoppedTime ω < ⊤ := lt_top_iff_ne_top.mpr htop
      rw [trajDiscountedTerminalMeasure_of_ne_top α htop, integral_smul_measure,
        integral_dirac, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] at hliouv
      simp only [Set.mem_ofPred_eq, hlt, indicator_of_mem, evalTerm_def, evalInit_def]
      linarith

/-- Forward direction of the discounted Liouville equivalence: for `0 < α`, closed `X`,
`L`-Lipschitz `f` on `X`, and initial probability measure `μ₀` supported on `{0} × X₀`,
multiplying any standard weak Liouville solution `(μ₀, μ, μ_T)` by `e^{-α t}` yields a weak
solution of the discounted Liouville equation. -/
theorem IsLiouvilleSolution.discount {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : ℝ} {μ₀ μ μT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hsol : IsLiouvilleSolution X X₀ f μ₀ μ μT)
    (hX : IsClosed X) (hf : LipschitzOnWith L f X) (hα : 0 < α)
    (hμ₀ : IsProbSupported ({(0 : ℝ)} ×ˢ X₀) μ₀) :
    IsDiscountedLiouvilleSolution X X₀ f α μ₀ (discountMeasure α μ) (discountMeasure α μT) := by
  have := hμ₀.isProbabilityMeasure
  obtain ⟨η, hη_prob, hη_adm, hη_init, hη_term, hμ_eq, _⟩ :=
    superposition_principle hX hf hμ₀ hsol
  obtain ⟨hμ₀_rad, hμ_rad, hμT_rad, _⟩ := isLiouvilleSolution_iff.mp hsol
  have hν_rad : IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) (discountMeasure α μ) :=
    hμ_rad.discountMeasure α
  have hνT_rad : IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) (discountMeasure α μT) :=
    hμT_rad.discountMeasure α
  have hν_fin : IsFiniteMeasure (discountMeasure α μ) :=
    ⟨by
      rw [hμ_eq]
      exact (discountMeasure_superpositionOccupationMeasure_univ_le hα η).trans_lt
        ENNReal.ofReal_lt_top⟩
  have hνT_fin : IsFiniteMeasure (discountMeasure α μT) :=
    ⟨by
      rw [← hη_term]
      exact (discountMeasure_terminal_univ_le hα.le η).trans_lt ENNReal.one_lt_top⟩
  have hSX_meas : MeasurableSet (Set.Ici (0 : ℝ) ×ˢ X) :=
    measurableSet_Ici.prod hX.measurableSet
  have hμ₀_SX_compl : μ₀ (Set.Ici (0 : ℝ) ×ˢ X)ᶜ = 0 := by
    rw [← hη_init, Measure.map_apply measurable_evalInit hSX_meas.compl]
    refine ae_iff.mp (hη_adm.mono fun ω hω ↦ ?_)
    rw [Set.mem_prod, evalInit_fst, evalInit_snd]
    exact ⟨le_rfl, hω.mem_state (zero_mem_timeInterval (stoppedTime ω))⟩
  refine isDiscountedLiouvilleSolution_iff.mpr ⟨hμ₀_rad, hν_rad, hνT_rad, fun φ hφ ↦ ?_⟩
  obtain ⟨hφ_c1, ⟨M, hM⟩, ⟨M', hM'⟩⟩ := isDiscountedTest_iff.mp hφ
  have hφ_cont_SX : ContinuousOn φ (Set.Ici (0 : ℝ) ×ˢ X) :=
    hφ_c1.continuousOn.mono (Set.prod_mono_right (Set.subset_univ X))
  have hdop_cont_SX : ContinuousOn (discountedLiouvilleOp f α φ) (Set.Ici (0 : ℝ) ×ˢ X) := by
    have hdop_eq : discountedLiouvilleOp f α φ = fun p ↦ liouvilleOp f φ p - α * φ p :=
      funext (discountedLiouvilleOp_def f α φ)
    rw [hdop_eq]
    exact (continuousOn_liouvilleOp hf.continuousOn hφ_c1).sub
      (continuousOn_const.mul hφ_cont_SX)
  have haesm_0 : AEStronglyMeasurable φ μ₀ :=
    aestronglyMeasurable_of_continuousOn_support hSX_meas hμ₀_SX_compl hφ_cont_SX
  have haesm_T : AEStronglyMeasurable φ (discountMeasure α μT) :=
    aestronglyMeasurable_of_continuousOn_support hSX_meas hνT_rad.compl_eq_zero hφ_cont_SX
  have haesm_occ : AEStronglyMeasurable (discountedLiouvilleOp f α φ) (discountMeasure α μ) :=
    aestronglyMeasurable_of_continuousOn_support hSX_meas hν_rad.compl_eq_zero hdop_cont_SX
  have hint_0 : Integrable φ μ₀ :=
    Integrable.of_bound haesm_0 M ((ae_iff.mpr hμ₀_SX_compl).mono fun p hp ↦ by
      simpa [Real.norm_eq_abs] using hM p hp)
  have hint_T : Integrable φ (discountMeasure α μT) :=
    Integrable.of_bound haesm_T M (hνT_rad.ae_mem.mono fun p hp ↦ by
      simpa [Real.norm_eq_abs] using hM p hp)
  have hint_occ : Integrable (discountedLiouvilleOp f α φ) (discountMeasure α μ) :=
    Integrable.of_bound haesm_occ M' (hν_rad.ae_mem.mono fun p hp ↦ by
      simpa [Real.norm_eq_abs] using hM' p hp)
  refine ⟨hint_occ, hint_0, hint_T, ?_⟩
  have hint_occ_η : Integrable
      (fun p ↦ Real.exp (-α * p.1) * discountedLiouvilleOp f α φ p)
      (superpositionOccupationMeasure η) := by
    rwa [hμ_eq, integrable_discountMeasure_iff] at hint_occ
  have haesm_wφ_T : AEStronglyMeasurable (fun p : TimeState n ↦ Real.exp (-α * p.1) * φ p) μT :=
    (continuous_expTime (-α)).measurable.aestronglyMeasurable.mul
      (aestronglyMeasurable_of_continuousOn_support hSX_meas hμT_rad.compl_eq_zero hφ_cont_SX)
  have hint_init_η : Integrable (fun ω ↦ φ (evalInit ω)) η :=
    (integrable_map_measure (hη_init.symm ▸ haesm_0)
      measurable_evalInit.aemeasurable).mp (hη_init.symm ▸ hint_0)
  have hint_wφ_T : Integrable (fun p ↦ Real.exp (-α * p.1) * φ p) μT :=
    (integrable_discountMeasure_iff α).mp hint_T
  have hint_term_η : Integrable
      ({ω : StoppedCurveSpace n | stoppedTime ω < ⊤}.indicator
        (fun ω ↦ Real.exp (-α * (stoppedTime ω).toReal) * φ (evalTerm ω))) η := by
    have hmap_int :=
      (integrable_map_measure (hη_term.symm ▸ haesm_wφ_T)
        measurable_evalTerm.aemeasurable).mp (hη_term.symm ▸ hint_wφ_T)
    have hfn : ((fun p : TimeState n ↦ Real.exp (-α * p.1) * φ p) ∘ evalTerm) =
        fun ω ↦ Real.exp (-α * (stoppedTime ω).toReal) * φ (evalTerm ω) := by
      ext ω; simp [evalTerm_fst]
    rw [← hfn]
    exact IntegrableOn.integrable_indicator hmap_int measurableSet_stoppedTime_lt_top
  have hocc_eq : ∫ p, discountedLiouvilleOp f α φ p ∂(discountMeasure α μ) =
      ∫ ω, ({ω : StoppedCurveSpace n | stoppedTime ω < ⊤}.indicator
        (fun ω ↦ Real.exp (-α * (stoppedTime ω).toReal) * φ (evalTerm ω)) ω -
          φ (evalInit ω)) ∂η := by
    rw [hμ_eq, integral_discountMeasure,
      integral_superpositionOccupationMeasure_of_integrable hint_occ_η]
    exact integral_congr_ae (hη_adm.mono fun ω hω ↦
      setIntegral_discountedLiouvilleOp_eq_of_isAdmissible hα hω hφ)
  have hinit_eq : ∫ p, φ p ∂μ₀ = ∫ ω, φ (evalInit ω) ∂η := by
    rw [← hη_init, integral_map measurable_evalInit.aemeasurable (hη_init.symm ▸ haesm_0)]
  have hterm_eq : ∫ p, φ p ∂(discountMeasure α μT) =
      ∫ ω, {ω : StoppedCurveSpace n | stoppedTime ω < ⊤}.indicator
        (fun ω ↦ Real.exp (-α * (stoppedTime ω).toReal) * φ (evalTerm ω)) ω ∂η := by
    rw [integral_discountMeasure, ← hη_term,
      integral_map measurable_evalTerm.aemeasurable (hη_term.symm ▸ haesm_wφ_T),
      ← integral_indicator measurableSet_stoppedTime_lt_top]
    simp only [evalTerm_fst]
  rw [hocc_eq, integral_sub hint_term_η hint_init_η, hinit_eq, hterm_eq]
  ring

/-- Product-rule intertwining identity
`discountedLiouvilleOp f α (e^{α t} ψ(t, x)) = e^{α t} liouvilleOp f ψ (t, x)` on
`[0, ∞) × ℝⁿ`. -/
theorem discountedLiouvilleOp_exp_mul {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : 0 ≤ p.1) :
    discountedLiouvilleOp f α (fun q ↦ Real.exp (α * q.1) * ψ q) p =
      Real.exp (α * p.1) * liouvilleOp f ψ p := by
  have hpS : p ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := ⟨hp, trivial⟩
  have hd_exp : HasFDerivWithinAt (fun q : TimeState n ↦ Real.exp (α * q.1))
      (Real.exp (α * p.1) • (α • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))))
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) p :=
    ((((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt
      (x := p)).const_smul α).exp).hasFDerivWithinAt
  have hd_ψ := (hψ.differentiableOn one_ne_zero p hpS).hasFDerivWithinAt
  have hd_prod : HasFDerivWithinAt (fun q : TimeState n ↦ Real.exp (α * q.1) * ψ q)
      (Real.exp (α * p.1) • fderivWithin ℝ ψ (Set.Ici (0 : ℝ) ×ˢ Set.univ) p +
        ψ p • (Real.exp (α * p.1) •
          (α • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)))))
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) p := hd_exp.mul hd_ψ
  have hfderiv := hd_prod.fderivWithin (uniqueDiffOn_Ici_prod_univ n p hpS)
  rw [discountedLiouvilleOp_def, liouvilleOp_def, liouvilleOp_def, hfderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
  ring

/-- Multiplying any compactly supported `C¹` test function `ψ` by `e^{α t}` produces an element of
the discounted test space `IsDiscountedTest X f α` whenever `f` is Lipschitz on `X`. -/
theorem IsCompactC1Test.isDiscountedTest_exp_mul {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) (α : ℝ)
    {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hψ : IsCompactC1Test ψ) :
    IsDiscountedTest X f α (fun p ↦ Real.exp (α * p.1) * ψ p) := by
  obtain ⟨hψ_c1, R, hR⟩ := isCompactC1Test_iff.mp hψ
  obtain ⟨v, _, hv, hvf⟩ := exists_lipschitzWith_extension_euclid hf
  let φ : TimeState n → ℝ := fun p ↦ Real.exp (α * p.1) * ψ p
  have hφ_c1 : ContDiffOn ℝ 1 φ (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    (((contDiff_const.mul contDiff_fst).exp (n := 1)).contDiffOn).mul hψ_c1
  let R₁ : ℝ := max R 0 + 1
  let K : Set (TimeState n) := Set.Icc 0 R₁ ×ˢ Metric.closedBall 0 R₁
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R₁)
  have hK_sub : K ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ := fun _ hq ↦ ⟨hq.1.1, trivial⟩
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn (hφ_c1.continuousOn.mono hK_sub)
  have hdop_v_cont : ContinuousOn (fun p : TimeState n ↦ Real.exp (α * p.1) * liouvilleOp v ψ p)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    (continuous_expTime α).continuousOn.mul
      (continuousOn_liouvilleOp hv.continuous.continuousOn hψ_c1)
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hdop_v_cont.mono hK_sub)
  refine isDiscountedTest_iff.mpr ⟨hφ_c1, ⟨max M₀ 0, fun p hp ↦ ?_⟩, ⟨max M₁ 0, fun p hp ↦ ?_⟩⟩
  · by_cases hpK : p ∈ K
    · have hb : |φ p| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ p hpK
      exact hb.trans (le_max_left M₀ 0)
    · have hout : R ≤ p.1 ∨ R ≤ ‖p.2‖ := by
        by_contra! hlt
        refine hpK ⟨⟨hp.1, by dsimp [R₁]; linarith [le_max_left R 0]⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp [R₁]; linarith [le_max_left R 0]
      simp [hR p.1 hp.1 p.2 hout, le_max_right M₀ 0]
  · rw [discountedLiouvilleOp_exp_mul f α hψ_c1 hp.1]
    have hfv : liouvilleOp f ψ p = liouvilleOp v ψ p := by
      simp [liouvilleOp_def, hvf hp.2]
    rw [hfv]
    by_cases hpK : p ∈ K
    · have hb : |Real.exp (α * p.1) * liouvilleOp v ψ p| ≤ M₁ := by
        simpa [Real.norm_eq_abs] using hM₁ p hpK
      exact hb.trans (le_max_left M₁ 0)
    · have hout : R₁ < p.1 ∨ R₁ < ‖p.2‖ := by
        by_contra! hle
        refine hpK ⟨⟨hp.1, hle.1⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]; exact hle.2
      let U : Set (TimeState n) := {q | max R 0 < q.1 ∨ max R 0 < ‖q.2‖}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const continuous_fst).union
          (isOpen_lt continuous_const continuous_snd.norm)
      have hpU : p ∈ U := by
        rcases hout with h1 | h2
        · exact Or.inl (by dsimp [R₁] at h1; linarith)
        · exact Or.inr (by dsimp [R₁] at h2; linarith)
      have hzero_q : ∀ q ∈ U, 0 ≤ q.1 → ψ q = 0 := fun q hqU hq0 ↦ by
        rcases hqU with h1 | h2
        · exact hR q.1 hq0 q.2 (Or.inl ((le_max_left R 0).trans h1.le))
        · exact hR q.1 hq0 q.2 (Or.inr ((le_max_left R 0).trans h2.le))
      have hev : ψ =ᶠ[𝓝[Set.Ici (0 : ℝ) ×ˢ Set.univ] p] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hpU), self_mem_nhdsWithin]
          with q hqU hqS using hzero_q q hqU hqS.1
      have hf0 := ((hasFDerivWithinAt_const (0 : ℝ) p _).congr_of_eventuallyEq hev
        (hzero_q p hpU hp.1)).fderivWithin (uniqueDiffOn_Ici_prod_univ n p ⟨hp.1, trivial⟩)
      simp [liouvilleOp_def, hf0, le_max_right M₁ 0]

/-- Inverse direction of the discounted Liouville equivalence: multiplying any weak solution
`(μ₀, ν, ν_T)` of the discounted Liouville equation by `e^{α t}` produces a weak solution of the
standard Liouville equation whenever `f` is Lipschitz on `X`. -/
theorem IsDiscountedLiouvilleSolution.undiscount {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsDiscountedLiouvilleSolution X X₀ f α μ₀ ν νT)
    (hf : LipschitzOnWith L f X) :
    IsLiouvilleSolution X X₀ f μ₀ (undiscountMeasure α ν) (undiscountMeasure α νT) := by
  obtain ⟨hμ₀_rad, hν_rad, hνT_rad, hsol⟩ := isDiscountedLiouvilleSolution_iff.mp h
  refine isLiouvilleSolution_iff.mpr
    ⟨hμ₀_rad, hν_rad.undiscountMeasure α, hνT_rad.undiscountMeasure α, fun ψ hψ ↦ ?_⟩
  obtain ⟨hψ_c1, _⟩ := isCompactC1Test_iff.mp hψ
  let φ : TimeState n → ℝ := fun p ↦ Real.exp (α * p.1) * ψ p
  have hφ_test : IsDiscountedTest X f α φ := hψ.isDiscountedTest_exp_mul hf α
  have heq_d := (hsol φ hφ_test).2.2.2
  have hocc_eq : ∫ p, liouvilleOp f ψ p ∂(undiscountMeasure α ν) =
      ∫ p, discountedLiouvilleOp f α φ p ∂ν := by
    rw [integral_undiscountMeasure]
    exact integral_congr_ae (hν_rad.ae_mem.mono fun p hp ↦
      (discountedLiouvilleOp_exp_mul f α hψ_c1 hp.1).symm)
  have hinit_eq : ∫ p, ψ p ∂μ₀ = ∫ p, φ p ∂μ₀ :=
    integral_congr_ae (hμ₀_rad.ae_mem.mono fun p hp ↦ by
      have hp0 : p.1 = 0 := hp.1
      simp [φ, hp0])
  have hterm_eq : ∫ p, ψ p ∂(undiscountMeasure α νT) = ∫ p, φ p ∂νT :=
    integral_undiscountMeasure α νT ψ
  rw [hocc_eq, hinit_eq, hterm_eq]
  exact heq_d

/-- One-to-one equivalence `(μ, μ_T) ↦ (discountMeasure α μ, discountMeasure α μ_T)` between
occupation-terminal solution pairs of the standard Liouville equation and occupation-terminal
solution pairs of the discounted Liouville equation for a fixed initial probability measure `μ₀`
supported on `{0} × X₀`. -/
noncomputable def discountedLiouvillePairEquiv {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) {α : ℝ} (hα : 0 < α)
    {μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₀ : IsProbSupported ({(0 : ℝ)} ×ˢ X₀) μ₀) :
    {q : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsLiouvilleSolution X X₀ f μ₀ q.1 q.2} ≃
    {q : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsDiscountedLiouvilleSolution X X₀ f α μ₀ q.1 q.2} where
  toFun q := ⟨(discountMeasure α q.1.1, discountMeasure α q.1.2), q.2.discount hX hf hα hμ₀⟩
  invFun q := ⟨(undiscountMeasure α q.1.1, undiscountMeasure α q.1.2), q.2.undiscount hf⟩
  left_inv q := by rcases q with ⟨⟨μ, μT⟩, _⟩; simp
  right_inv q := by rcases q with ⟨⟨ν, νT⟩, _⟩; simp

@[simp, grind =]
theorem discountedLiouvillePairEquiv_apply_coe {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) {α : ℝ} (hα : 0 < α)
    {μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₀ : IsProbSupported ({(0 : ℝ)} ×ˢ X₀) μ₀)
    (q : {q : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsLiouvilleSolution X X₀ f μ₀ q.1 q.2}) :
    (discountedLiouvillePairEquiv hX hf hα hμ₀ q).1 =
      (discountMeasure α q.1.1, discountMeasure α q.1.2) := by rfl

@[simp, grind =]
theorem discountedLiouvillePairEquiv_symm_apply_coe {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) {α : ℝ} (hα : 0 < α)
    {μ₀ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₀ : IsProbSupported ({(0 : ℝ)} ×ˢ X₀) μ₀)
    (q : {q : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsDiscountedLiouvilleSolution X X₀ f α μ₀ q.1 q.2}) :
    ((discountedLiouvillePairEquiv hX hf hα hμ₀).symm q).1 =
      (undiscountMeasure α q.1.1, undiscountMeasure α q.1.2) := by rfl

/-- One-to-one equivalence `(μ₀, μ, μ_T) ↦ (μ₀, discountMeasure α μ, discountMeasure α μ_T)`
between probability-normalized standard Liouville solution triples and probability-normalized
discounted Liouville solution triples with initial probability measure on `{0} × X₀`. -/
noncomputable def discountedLiouvilleProbEquiv {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (hX : IsClosed X) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) {α : ℝ} (hα : 0 < α) :
    {t : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsLiouvilleSolution X X₀ f t.1 t.2.1 t.2.2 ∧
        IsProbSupported ({(0 : ℝ)} ×ˢ X₀) t.1} ≃
    {t : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsDiscountedLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2 ∧
        IsProbSupported ({(0 : ℝ)} ×ˢ X₀) t.1} where
  toFun t := ⟨(t.1.1, discountMeasure α t.1.2.1, discountMeasure α t.1.2.2),
    t.2.1.discount hX hf hα t.2.2, t.2.2⟩
  invFun t := ⟨(t.1.1, undiscountMeasure α t.1.2.1, undiscountMeasure α t.1.2.2),
    t.2.1.undiscount hf, t.2.2⟩
  left_inv t := by rcases t with ⟨⟨μ₀, μ, μT⟩, _⟩; simp
  right_inv t := by rcases t with ⟨⟨μ₀, ν, νT⟩, _⟩; simp

@[simp, grind =]
theorem discountedLiouvilleProbEquiv_apply_coe {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (hX : IsClosed X) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) {α : ℝ} (hα : 0 < α)
    (t : {t : ClockMeasureTriple n //
      IsLiouvilleSolution X X₀ f t.1 t.2.1 t.2.2 ∧
        IsProbSupported ({(0 : ℝ)} ×ˢ X₀) t.1}) :
    (discountedLiouvilleProbEquiv X₀ hX hf hα t).1 =
      (t.1.1, discountMeasure α t.1.2.1, discountMeasure α t.1.2.2) := by rfl

@[simp, grind =]
theorem discountedLiouvilleProbEquiv_symm_apply_coe {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (hX : IsClosed X) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) {α : ℝ} (hα : 0 < α)
    (t : {t : ClockMeasureTriple n //
      IsDiscountedLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2 ∧
        IsProbSupported ({(0 : ℝ)} ×ˢ X₀) t.1}) :
    ((discountedLiouvilleProbEquiv X₀ hX hf hα).symm t).1 =
      (t.1.1, undiscountMeasure α t.1.2.1, undiscountMeasure α t.1.2.2) := by rfl

/-- End-to-end equivalence between probability-normalized standard Liouville solutions on
`[0, ∞) × X` (initial probability measure on `{0} × X₀`) and probability-normalized artificial-clock
Liouville solutions on `[0, 1] × X` (initial probability measure on `{1} × X₀`). -/
noncomputable def liouvilleClockProbEquiv {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (hX : IsClosed X) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) {α : ℝ} (hα : 0 < α) :
    {t : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsLiouvilleSolution X X₀ f t.1 t.2.1 t.2.2 ∧
        IsProbSupported ({(0 : ℝ)} ×ˢ X₀) t.1} ≃
    {t : Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) ×
        Measure (ℝ × EuclideanSpace ℝ (Fin n)) //
      IsClockLiouvilleSolution X X₀ f α t.1 t.2.1 t.2.2 ∧
        IsProbSupported ({(1 : ℝ)} ×ˢ X₀) t.1} :=
  (discountedLiouvilleProbEquiv X₀ hX hf hα).trans
    (discountedClockProbSolutionEquiv X X₀ f hα)

/-! ### Part 3: Superposition Principle for the Discounted Liouville Equation -/

/-- **Superposition principle for the discounted Liouville equation**: for closed `X ⊆ ℝⁿ`,
`L`-Lipschitz `f` on `X`, discount rate `0 < α`, initial probability measure `μ₀` supported on
`{0} × X₀`, and any solution `(μ₀, ν, ν_T)` of the discounted Liouville equation, there exists a
Borel probability measure `η` on `StoppedCurveSpace n` concentrated on admissible trajectories of
`x' = f(x)` representing `(μ₀, ν, ν_T)` together with bounded-Borel occupation and terminal
disintegration identities. -/
theorem discounted_superposition_principle {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) {α : ℝ} (hα : 0 < α)
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₀ : IsProbSupported ({(0 : ℝ)} ×ˢ X₀) μ₀)
    (hsol : IsDiscountedLiouvilleSolution X X₀ f α μ₀ ν νT) :
    ∃ η : Measure (StoppedCurveSpace n),
      IsProbabilityMeasure η ∧
      (∀ᵐ ω ∂η, IsAdmissibleTrajectory X X₀ f (stoppedTime ω) (stoppedCurve ω)) ∧
      η.map evalInit = μ₀ ∧
      ν = discountMeasure α (superpositionOccupationMeasure η) ∧
      νT = discountMeasure α ((η.restrict {ω | stoppedTime ω < ⊤}).map evalTerm) ∧
      ∀ h : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        Measurable h →
        (∃ M : ℝ, ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, |h p| ≤ M) →
        (∫ p, h p ∂ν =
          ∫ ω, (∫ t in activeTimeSet (stoppedTime ω),
            Real.exp (-α * t) * h (t, stoppedCurve ω t)) ∂η) ∧
        (∫ p, h p ∂νT =
          ∫ ω in {ω | stoppedTime ω < ⊤},
            Real.exp (-α * (stoppedTime ω).toReal) *
              h ((stoppedTime ω).toReal, stoppedCurve ω (stoppedTime ω).toReal) ∂η) := by
  obtain ⟨_, _⟩ := hsol.isFiniteMeasure hα
  obtain ⟨_, hν_rad, _, _⟩ := isDiscountedLiouvilleSolution_iff.mp hsol
  have hliouv : IsLiouvilleSolution X X₀ f μ₀ (undiscountMeasure α ν) (undiscountMeasure α νT) :=
    hsol.undiscount hf
  obtain ⟨η, hη_prob, hη_adm, hη_init, hη_term, hμ_eq, _⟩ :=
    superposition_principle hX hf hμ₀ hliouv
  have hν_eq : ν = discountMeasure α (superpositionOccupationMeasure η) := by
    rw [← hμ_eq, discountMeasure_undiscountMeasure]
  have hνT_eq : νT = discountMeasure α ((η.restrict {ω | stoppedTime ω < ⊤}).map evalTerm) := by
    rw [hη_term, discountMeasure_undiscountMeasure]
  refine ⟨η, hη_prob, hη_adm, hη_init, hν_eq, hνT_eq, fun h hh_meas ⟨M, hM⟩ ↦ ⟨?_, ?_⟩⟩
  · have hh_int_ν : Integrable h ν :=
      Integrable.of_bound hh_meas.aestronglyMeasurable M
        (hν_rad.ae_mem.mono fun p hp ↦ by simpa [Real.norm_eq_abs] using hM p hp)
    have hh_int_occ : Integrable (fun p ↦ Real.exp (-α * p.1) * h p)
        (superpositionOccupationMeasure η) := by
      rwa [hν_eq, integrable_discountMeasure_iff] at hh_int_ν
    rw [hν_eq, integral_discountMeasure,
      integral_superpositionOccupationMeasure_of_integrable hh_int_occ]
  · have hprod_meas : Measurable (fun p : TimeState n ↦ Real.exp (-α * p.1) * h p) :=
      (continuous_expTime (-α)).measurable.mul hh_meas
    rw [hνT_eq, integral_discountMeasure,
      integral_map_of_stronglyMeasurable measurable_evalTerm hprod_meas.stronglyMeasurable]
    simp only [evalTerm_def]

/-! ### Part 4: Clock Superposition Principle and Hitting-Trajectory Extraction -/

@[simp]
private theorem clockMap_comp_evalInit {n : ℕ} (α : ℝ) :
    clockMap α ∘ evalInit (n := n) = evalInitClock := by
  ext ω <;> simp [evalInit_def, evalInitClock_def, clockMap_def]

/-- **Superposition principle for the discounted artificial-clock Liouville equation**: for closed
`X ⊆ ℝⁿ`, `L`-Lipschitz `f` on `X`, discount rate `0 < α`, initial probability measure `μ₀`
supported on `{1} × X₀`, and any solution `(μ₀, ν, ν_T)` of the discounted clock Liouville
equation, there exists a Borel probability measure `η` on `StoppedCurveSpace n` concentrated on
admissible trajectories of `x' = f(x)` representing `(μ₀, ν, ν_T)` via `clockMap α` together with
bounded-Borel clock occupation and terminal disintegration identities. -/
theorem clock_superposition_principle {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) {α : ℝ} (hα : 0 < α)
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₀ : IsProbSupported ({(1 : ℝ)} ×ˢ X₀) μ₀)
    (hsol : IsClockLiouvilleSolution X X₀ f α μ₀ ν νT) :
    ∃ η : Measure (StoppedCurveSpace n),
      IsProbabilityMeasure η ∧
      (∀ᵐ ω ∂η, IsAdmissibleTrajectory X X₀ f (stoppedTime ω) (stoppedCurve ω)) ∧
      η.map evalInitClock = μ₀ ∧
      ν = (discountMeasure α (superpositionOccupationMeasure η)).map (clockMap α) ∧
      νT = (discountMeasure α ((η.restrict {ω | stoppedTime ω < ⊤}).map evalTerm)).map
        (clockMap α) ∧
      ∀ h : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        Measurable h →
        (∃ M : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ X, |h p| ≤ M) →
        (∫ p, h p ∂ν =
          ∫ ω, (∫ t in activeTimeSet (stoppedTime ω),
            Real.exp (-α * t) * h (Real.exp (-α * t), stoppedCurve ω t)) ∂η) ∧
        (∫ p, h p ∂νT =
          ∫ ω in {ω | stoppedTime ω < ⊤},
            Real.exp (-α * (stoppedTime ω).toReal) *
              h (Real.exp (-α * (stoppedTime ω).toReal),
                stoppedCurve ω (stoppedTime ω).toReal) ∂η) := by
  let t_disc := (discountedClockProbSolutionEquiv X X₀ f hα).symm ⟨(μ₀, ν, νT), hsol, hμ₀⟩
  have ht_eq : t_disc.1 =
      (μ₀.map (clockInvMap α), clockInvRestrict α ν, clockInvRestrict α νT) := by
    simp [t_disc]
  have hsol_d : IsDiscountedLiouvilleSolution X X₀ f α
      (μ₀.map (clockInvMap α)) (clockInvRestrict α ν) (clockInvRestrict α νT) := by
    simpa [ht_eq] using t_disc.2.1
  have hμ₀_d : IsProbSupported ({(0 : ℝ)} ×ˢ X₀) (μ₀.map (clockInvMap α)) := by
    simpa [ht_eq] using t_disc.2.2
  have hpush_pull := clockPushTriple_clockPullTriple (t := (μ₀, ν, νT)) hα hsol
  have hμ₀_rec : (μ₀.map (clockInvMap α)).map (clockMap α) = μ₀ := by
    simpa using congrArg Prod.fst hpush_pull
  have hν_rec : (clockInvRestrict α ν).map (clockMap α) = ν := by
    simpa using congrArg (fun q ↦ q.2.1) hpush_pull
  have hνT_rec : (clockInvRestrict α νT).map (clockMap α) = νT := by
    simpa using congrArg (fun q ↦ q.2.2) hpush_pull
  obtain ⟨η, hη_prob, hη_adm, hη_init_d, hν_d, hνT_d, hint_d⟩ :=
    discounted_superposition_principle hX hf hα hμ₀_d hsol_d
  have hη_init_clock : η.map evalInitClock = μ₀ := by
    rw [← clockMap_comp_evalInit α, ← Measure.map_map (measurable_clockMap α) measurable_evalInit,
      hη_init_d, hμ₀_rec]
  have hν_clock : ν = (discountMeasure α (superpositionOccupationMeasure η)).map (clockMap α) := by
    rw [← hν_d, hν_rec]
  have hνT_clock : νT =
      (discountMeasure α ((η.restrict {ω | stoppedTime ω < ⊤}).map evalTerm)).map
        (clockMap α) := by
    rw [← hνT_d, hνT_rec]
  refine ⟨η, hη_prob, hη_adm, hη_init_clock, hν_clock, hνT_clock,
    fun h hh_meas ⟨M, hM⟩ ↦ ?_⟩
  let hd : TimeState n → ℝ := h ∘ clockMap α
  have hhd_meas : Measurable hd := hh_meas.comp (measurable_clockMap α)
  have hhd_bdd : ∃ M : ℝ, ∀ q ∈ Set.Ici (0 : ℝ) ×ˢ X, |hd q| ≤ M :=
    ⟨M, fun q hq ↦ hM (clockMap α q)
      (Set.prod_mono_left Set.Ioc_subset_Icc_self (mapsTo_clockMap hα.le X hq))⟩
  obtain ⟨h1, h2⟩ := hint_d hd hhd_meas hhd_bdd
  refine ⟨?_, ?_⟩
  · rw [← hν_rec,
      integral_map_of_stronglyMeasurable (measurable_clockMap α) hh_meas.stronglyMeasurable]
    simpa only [hd, Function.comp_apply, clockMap_def] using h1
  · rw [← hνT_rec,
      integral_map_of_stronglyMeasurable (measurable_clockMap α) hh_meas.stronglyMeasurable]
    simpa only [hd, Function.comp_apply, clockMap_def] using h2

/-- Reusable hitting-trajectory extraction for the discounted artificial-clock Liouville equation:
if a solution `(μ₀, ν, ν_T)` with initial probability measure on `{1} × X₀` has terminal measure
`ν_T` supported on `[0, 1] × S` (for measurable `S ⊆ ℝⁿ`) with strictly positive total mass
`0 < ν_T.real Set.univ`, then there exist a finite time `t ≥ 0` and an admissible trajectory `γ`
on `[0, t]` starting in `X₀`, remaining in `X`, and hitting `γ t ∈ S`. -/
theorem exists_admissible_hit_of_clockLiouvilleSolution_pos {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) {α : ℝ} (hα : 0 < α)
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₀ : IsProbSupported ({(1 : ℝ)} ×ˢ X₀) μ₀)
    (hsol : IsClockLiouvilleSolution X X₀ f α μ₀ ν νT)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hνT_supp : νT (Set.Icc (0 : ℝ) 1 ×ˢ S)ᶜ = 0)
    (hνT_pos : 0 < νT.real Set.univ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsAdmissibleTrajectory X X₀ f (ENNReal.ofReal t) γ ∧ γ t ∈ S := by
  obtain ⟨_, _⟩ := hsol.isFiniteMeasure hα
  obtain ⟨η, _, hη_adm, _, _, _, hint⟩ :=
    clock_superposition_principle hX hf hα hμ₀ hsol
  let A : Set (TimeState n) := Set.Icc (0 : ℝ) 1 ×ˢ S
  have hA_meas : MeasurableSet A := measurableSet_Icc.prod hS
  let h : TimeState n → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hh_meas : Measurable h := measurable_const.indicator hA_meas
  have hh_bdd : ∃ M : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ X, |h p| ≤ M :=
    ⟨1, fun p _ ↦ by dsimp only [h]; by_cases hpA : p ∈ A <;> simp [hpA]⟩
  have hlhs : ∫ p, h p ∂νT = νT.real Set.univ := by
    have hae : h =ᵐ[νT] fun _ ↦ (1 : ℝ) := (ae_iff.mpr hνT_supp).mono fun p hp ↦
      Set.indicator_of_mem hp _
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]
  let F : StoppedCurveSpace n → ℝ :=
    {ω : StoppedCurveSpace n | stoppedTime ω < ⊤}.indicator fun ω ↦
      Real.exp (-α * (stoppedTime ω).toReal) *
        h (Real.exp (-α * (stoppedTime ω).toReal), stoppedCurve ω (stoppedTime ω).toReal)
  have hint_F_pos : 0 < ∫ ω, F ω ∂η := by
    rw [integral_indicator measurableSet_stoppedTime_lt_top, ← (hint h hh_meas hh_bdd).2, hlhs]
    exact hνT_pos
  have hF_nonneg : ∀ ω : StoppedCurveSpace n, 0 ≤ F ω := fun ω ↦ by
    dsimp only [F]
    by_cases hlt : stoppedTime ω < ⊤
    · simp only [Set.mem_ofPred_eq, hlt, indicator_of_mem]
      exact mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    · simp [hlt]
  have hex : ∃ ω : StoppedCurveSpace n,
      IsAdmissibleTrajectory X X₀ f (stoppedTime ω) (stoppedCurve ω) ∧ 0 < F ω := by
    by_contra! hall
    have hae_zero : F =ᵐ[η] 0 := hη_adm.mono fun ω hω ↦
      le_antisymm (hall ω hω) (hF_nonneg ω)
    exact hint_F_pos.ne' (integral_eq_zero_of_ae hae_zero)
  obtain ⟨ω, hω_adm, hF_pos⟩ := hex
  have hlt : stoppedTime ω < ⊤ := by
    by_contra hnot
    simp [F, hnot] at hF_pos
  have hne : stoppedTime ω ≠ ⊤ := hlt.ne
  simp only [F, Set.mem_ofPred_eq, hlt, indicator_of_mem] at hF_pos
  have hh_pos : 0 < h (Real.exp (-α * (stoppedTime ω).toReal),
      stoppedCurve ω (stoppedTime ω).toReal) :=
    pos_of_mul_pos_right hF_pos (Real.exp_pos _).le
  have hmemA : (Real.exp (-α * (stoppedTime ω).toReal),
      stoppedCurve ω (stoppedTime ω).toReal) ∈ A := by
    by_contra hnotA
    dsimp only [h] at hh_pos
    rw [Set.indicator_of_notMem hnotA] at hh_pos
    exact lt_irrefl (0 : ℝ) hh_pos
  refine ⟨(stoppedTime ω).toReal, ENNReal.toReal_nonneg, stoppedCurve ω, ?_, hmemA.2⟩
  rwa [ENNReal.ofReal_toReal hne]

/-- Analogous hitting-trajectory extraction for the time-discounted Liouville equation on
`[0, ∞) × X`: if `ν_T` is supported on `[0, ∞) × S` (for measurable `S ⊆ ℝⁿ`) and has strictly
positive total mass `0 < ν_T.real Set.univ`, then there exist `t ≥ 0` and an admissible trajectory
`γ` on `[0, t]` with `γ t ∈ S`. -/
theorem exists_admissible_hit_of_discountedLiouvilleSolution_pos {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith L f X) {α : ℝ} (hα : 0 < α)
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (hμ₀ : IsProbSupported ({(0 : ℝ)} ×ˢ X₀) μ₀)
    (hsol : IsDiscountedLiouvilleSolution X X₀ f α μ₀ ν νT)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (hνT_supp : νT (Set.Ici (0 : ℝ) ×ˢ S)ᶜ = 0)
    (hνT_pos : 0 < νT.real Set.univ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsAdmissibleTrajectory X X₀ f (ENNReal.ofReal t) γ ∧ γ t ∈ S := by
  obtain ⟨_, _⟩ := hsol.isFiniteMeasure hα
  have hclock : IsClockLiouvilleSolution X X₀ f α
      (μ₀.map (clockMap α)) (ν.map (clockMap α)) (νT.map (clockMap α)) := hsol.map_clockMap hα
  have hμ₀_clock : IsProbSupported ({(1 : ℝ)} ×ˢ X₀) (μ₀.map (clockMap α)) :=
    (isProbSupported_map_clockMap_iff hα.ne').mpr hμ₀
  have hA_meas : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ S) := measurableSet_Icc.prod hS
  have hsupp_clock : (νT.map (clockMap α)) (Set.Icc (0 : ℝ) 1 ×ˢ S)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_clockMap α) hA_meas.compl]
    have hpre : clockMap α ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ S)ᶜ ⊆ (Set.Ici (0 : ℝ) ×ˢ S)ᶜ :=
      fun q hq hmem ↦ hq
        (Set.prod_mono_left Set.Ioc_subset_Icc_self (mapsTo_clockMap hα.le S hmem))
    exact measure_mono_null hpre hνT_supp
  have hpos_clock : 0 < (νT.map (clockMap α)).real Set.univ := by
    rwa [measureReal_def, Measure.map_apply (measurable_clockMap α) MeasurableSet.univ,
      Set.preimage_univ, ← measureReal_def]
  exact exists_admissible_hit_of_clockLiouvilleSolution_pos hX hf hα hμ₀_clock hclock hS
    hsupp_clock hpos_clock

end Papers.arxiv_2609_30821
