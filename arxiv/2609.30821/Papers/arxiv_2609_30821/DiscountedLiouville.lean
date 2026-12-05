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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2609_30821.OccupationMeasures

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Discounted and Artificial-Clock Liouville Equations

This module formalizes the time-discounted weak Liouville equation, the artificial-clock
compactification `[0, ∞] ≃ₜ [0, 1]`, and the discounted clock Liouville equation from
Section 4.2 and Section 4.3 of Sehnalová and Korda, *Bounding extreme events in dynamical systems
over an infinite time horizon* (`arXiv:2609.30821v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_30821.discountedLiouvilleOp`,
  `Papers.arxiv_2609_30821.IsDiscountedTest`,
  `Papers.arxiv_2609_30821.IsDiscountedLiouvilleSolution`,
  `Papers.arxiv_2609_30821.IsDiscountedLiouvilleSolution.mass_eq`: discounted Liouville
  generator, test space, weak discounted Liouville equation, and total-mass balance
  `α * ν.real Set.univ + νT.real Set.univ = μ₀.real Set.univ`.
- `Papers.arxiv_2609_30821.trajDiscountedOccupationMeasure`,
  `Papers.arxiv_2609_30821.trajDiscountedTerminalMeasure`,
  `Papers.arxiv_2609_30821.isDiscountedLiouvilleSolution_of_admissible`: discounted
  single-trajectory occupation and terminal measures and single-trajectory soundness.
- `Papers.arxiv_2609_30821.clockHomeomorph`, `Papers.arxiv_2609_30821.clockMap`,
  `Papers.arxiv_2609_30821.clockInvMap`: artificial-clock homeomorphism `[0, ∞] ≃ₜ [0, 1]`
  and time-clock coordinate transformations.
- `Papers.arxiv_2609_30821.clockLiouvilleOp`, `Papers.arxiv_2609_30821.IsClockTest`,
  `Papers.arxiv_2609_30821.IsClockLiouvilleSolution`,
  `Papers.arxiv_2609_30821.IsClockLiouvilleSolution.mass_eq`,
  `Papers.arxiv_2609_30821.isClockLiouvilleSolution_of_admissible`,
  `Papers.arxiv_2609_30821.isClockTest_iff_contDiffOn_of_isCompact`: discounted clock Liouville
  operator, test space, weak equation, total-mass identity, single-trajectory soundness, and
  characterization of clock test functions on compact state spaces.

## Source correspondence

- Section 4.2, Equation (12) (`main_submitted.tex`, lines 703–753): `discountedLiouvilleOp`,
  `IsDiscountedTest`, `IsDiscountedLiouvilleSolution`, `IsDiscountedLiouvilleSolution.mass_eq`,
  `IsDiscountedLiouvilleSolution.isFiniteMeasure`,
  `isDiscountedLiouvilleSolution_of_admissible`.
- Section 4.3, Equation (14) and Remark 3 (`main_submitted.tex`, lines 894–978, 1242–1252):
  `clockHomeomorph`, `clockMap`, `clockInvMap`, `clockLiouvilleOp`, `IsClockTest`,
  `IsClockLiouvilleSolution`, `IsClockLiouvilleSolution.mass_eq`,
  `IsClockLiouvilleSolution.isFiniteMeasure`, `isClockLiouvilleSolution_of_admissible`,
  `isClockTest_iff_contDiffOn_of_isCompact`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_30821

/-! ### Part 1: Discounted Liouville Operator and Equation -/

/-- Discounted Liouville operator `∂_t φ(t, x) + ∇_x φ(t, x) · f(x) - α φ(t, x)`. -/
noncomputable def discountedLiouvilleOp {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  liouvilleOp f φ p - α * φ p

theorem discountedLiouvilleOp_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    discountedLiouvilleOp f α φ p = liouvilleOp f φ p - α * φ p := by rfl

@[simp] theorem discountedLiouvilleOp_const {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α c : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    discountedLiouvilleOp f α (fun _ ↦ c) p = -α * c := by simp [discountedLiouvilleOp_def]

theorem discountedLiouvilleOp_const_one {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    discountedLiouvilleOp f α (fun _ ↦ 1) p = -α := by simp

/-- Measure-independent test-function space `𝒟_α^t` for the discounted Liouville equation. -/
def IsDiscountedTest {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 1 φ (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
    (∃ M : ℝ, ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, |φ p| ≤ M) ∧
    ∃ M' : ℝ, ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, |discountedLiouvilleOp f α φ p| ≤ M'

theorem isDiscountedTest_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDiscountedTest X f α φ =
      (ContDiffOn ℝ 1 φ (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
        (∃ M : ℝ, ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, |φ p| ≤ M) ∧
        ∃ M' : ℝ, ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, |discountedLiouvilleOp f α φ p| ≤ M') := by rfl

@[simp, grind =]
theorem isDiscountedTest_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    IsDiscountedTest X f α φ ↔
      ContDiffOn ℝ 1 φ (Set.Ici (0 : ℝ) ×ˢ Set.univ) ∧
        (∃ M : ℝ, ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, |φ p| ≤ M) ∧
        ∃ M' : ℝ, ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ X, |discountedLiouvilleOp f α φ p| ≤ M' := by rfl

theorem isDiscountedTest_const_one {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    IsDiscountedTest X f α (fun _ ↦ 1) :=
  ⟨contDiffOn_const, ⟨1, fun _ _ ↦ by norm_num⟩, ⟨|α|, fun _ _ ↦ by simp⟩⟩

/-- Weak discounted Liouville equation on `[0, ∞) × X`. -/
def IsDiscountedLiouvilleSolution {n : ℕ}
    (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (μ₀ ν νT : MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n))) : Prop :=
  IsRadonSupported ({(0 : ℝ)} ×ˢ X₀) μ₀ ∧
    IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) ν ∧
    IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) νT ∧
    ∀ φ, IsDiscountedTest X f α φ →
      MeasureTheory.Integrable (discountedLiouvilleOp f α φ) ν ∧
      MeasureTheory.Integrable φ μ₀ ∧
      MeasureTheory.Integrable φ νT ∧
      (∫ p, discountedLiouvilleOp f α φ p ∂ν) + (∫ p, φ p ∂μ₀) - (∫ p, φ p ∂νT) = 0

theorem isDiscountedLiouvilleSolution_def {n : ℕ}
    (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (μ₀ ν νT : MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    IsDiscountedLiouvilleSolution X X₀ f α μ₀ ν νT =
      (IsRadonSupported ({(0 : ℝ)} ×ˢ X₀) μ₀ ∧
        IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) ν ∧
        IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) νT ∧
        ∀ φ, IsDiscountedTest X f α φ →
          MeasureTheory.Integrable (discountedLiouvilleOp f α φ) ν ∧
          MeasureTheory.Integrable φ μ₀ ∧
          MeasureTheory.Integrable φ νT ∧
          (∫ p, discountedLiouvilleOp f α φ p ∂ν) + (∫ p, φ p ∂μ₀) - (∫ p, φ p ∂νT) = 0) := by
  rfl

@[simp, grind =]
theorem isDiscountedLiouvilleSolution_iff {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₀ ν νT : MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n))} :
    IsDiscountedLiouvilleSolution X X₀ f α μ₀ ν νT ↔
      IsRadonSupported ({(0 : ℝ)} ×ˢ X₀) μ₀ ∧
        IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) ν ∧
        IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) νT ∧
        ∀ φ, IsDiscountedTest X f α φ →
          MeasureTheory.Integrable (discountedLiouvilleOp f α φ) ν ∧
          MeasureTheory.Integrable φ μ₀ ∧
          MeasureTheory.Integrable φ νT ∧
          (∫ p, discountedLiouvilleOp f α φ p ∂ν) + (∫ p, φ p ∂μ₀) - (∫ p, φ p ∂νT) = 0 := by
  rfl

/-- Testing the discounted Liouville equation against the constant function `1` yields the
exact mass balance `α * ν.real Set.univ + νT.real Set.univ = μ₀.real Set.univ`. -/
theorem IsDiscountedLiouvilleSolution.mass_eq {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsDiscountedLiouvilleSolution X X₀ f α μ₀ ν νT) :
    α * ν.real Set.univ + νT.real Set.univ = μ₀.real Set.univ := by
  have h1 := (h.2.2.2 (fun _ ↦ 1) (isDiscountedTest_const_one X f α)).2.2.2
  simp only [discountedLiouvilleOp_const_one, integral_const, smul_eq_mul, mul_one] at h1
  linarith

/-- Any solution of the discounted Liouville equation with `0 < α` has finite occupation and
terminal measures. -/
theorem IsDiscountedLiouvilleSolution.isFiniteMeasure {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsDiscountedLiouvilleSolution X X₀ f α μ₀ ν νT) (hα : 0 < α) :
    IsFiniteMeasure ν ∧ IsFiniteMeasure νT := by
  obtain ⟨hν, _, hνT, _⟩ := h.2.2.2 (fun _ ↦ 1) (isDiscountedTest_const_one X f α)
  have heq : discountedLiouvilleOp f α (fun _ ↦ 1) = fun _ ↦ -α := funext fun _ ↦ by simp
  rw [heq, integrable_const_iff] at hν
  rw [integrable_const_iff] at hνT
  exact ⟨hν.resolve_left (neg_ne_zero.mpr hα.ne'), hνT.resolve_left one_ne_zero⟩

theorem IsDiscountedLiouvilleSolution.isFiniteMeasure_init {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsDiscountedLiouvilleSolution X X₀ f α μ₀ ν νT) :
    IsFiniteMeasure μ₀ := by
  obtain ⟨_, hμ₀, _, _⟩ := h.2.2.2 (fun _ ↦ 1) (isDiscountedTest_const_one X f α)
  exact (integrable_const_iff.mp hμ₀).resolve_left one_ne_zero

/-- Discounted occupation measure `e^{-α t} dμ` associated with a single trajectory `γ`. -/
noncomputable def trajDiscountedOccupationMeasure {n : ℕ} (α : ℝ) (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (trajOccupationMeasure τ γ).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-α * p.1)))

theorem trajDiscountedOccupationMeasure_def {n : ℕ} (α : ℝ) (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajDiscountedOccupationMeasure α τ γ =
      (trajOccupationMeasure τ γ).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-α * p.1))) := by
  rfl

@[simp] theorem trajDiscountedOccupationMeasure_zero {n : ℕ} (α : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajDiscountedOccupationMeasure α 0 γ = 0 := by simp [trajDiscountedOccupationMeasure_def]

/-- Discounted terminal measure `e^{-α t} dμ_T` associated with a single trajectory `γ`. -/
noncomputable def trajDiscountedTerminalMeasure {n : ℕ} (α : ℝ) (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (trajTerminalMeasure τ γ).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-α * p.1)))

theorem trajDiscountedTerminalMeasure_def {n : ℕ} (α : ℝ) (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajDiscountedTerminalMeasure α τ γ =
      (trajTerminalMeasure τ γ).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-α * p.1))) := by
  rfl

@[simp] theorem trajDiscountedTerminalMeasure_top {n : ℕ} (α : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajDiscountedTerminalMeasure α ⊤ γ = 0 := by simp [trajDiscountedTerminalMeasure_def]

theorem trajDiscountedTerminalMeasure_of_ne_top {n : ℕ} (α : ℝ) {τ : ℝ≥0∞} (hτ : τ ≠ ⊤)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajDiscountedTerminalMeasure α τ γ =
      ENNReal.ofReal (Real.exp (-α * τ.toReal)) • Measure.dirac (τ.toReal, γ τ.toReal) := by
  classical
  ext s hs
  rw [trajDiscountedTerminalMeasure_def, trajTerminalMeasure_of_ne_top hτ,
    withDensity_apply _ hs, setLIntegral_dirac]
  by_cases hp : (τ.toReal, γ τ.toReal) ∈ s <;> simp [hp]

/-! ### Part 2: Artificial Clock Compactification and Discounted Clock Liouville Equation -/

private noncomputable def clockVal (α : ℝ) (τ : ℝ≥0∞) : ℝ :=
  if τ = ⊤ then 0 else Real.exp (-α * τ.toReal)

private theorem clockVal_mem_Icc {α : ℝ} (hα : 0 < α) (τ : ℝ≥0∞) :
    clockVal α τ ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [clockVal]
  split_ifs
  · exact Set.left_mem_Icc.mpr zero_le_one
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ENNReal.toReal_nonneg)⟩

private noncomputable def clockEquiv {α : ℝ} (hα : 0 < α) : ℝ≥0∞ ≃ Set.Icc (0 : ℝ) 1 where
  toFun τ := ⟨clockVal α τ, clockVal_mem_Icc hα τ⟩
  invFun s := if (s : ℝ) = 0 then ⊤ else ENNReal.ofReal (-α⁻¹ * Real.log (s : ℝ))
  left_inv τ := by
    by_cases hτ : τ = ⊤
    · simp [clockVal, hτ]
    · simp only [clockVal, hτ, ↓reduceIte, (Real.exp_pos _).ne', Real.log_exp]
      have hmul : -α⁻¹ * (-α * τ.toReal) = τ.toReal := by field_simp [hα.ne']
      rw [hmul, ENNReal.ofReal_toReal hτ]
  right_inv s := by
    ext
    by_cases hs : (s : ℝ) = 0
    · simp [clockVal, hs]
    · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
      have hnonneg : 0 ≤ -α⁻¹ * Real.log (s : ℝ) :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_pos.mpr hα).le)
          (Real.log_nonpos hs_pos.le s.2.2)
      simp only [clockVal, hs, ↓reduceIte, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnonneg]
      have hmul : -α * (-α⁻¹ * Real.log (s : ℝ)) = Real.log (s : ℝ) := by field_simp [hα.ne']
      rw [hmul, Real.exp_log hs_pos]

private theorem continuous_clockEquiv {α : ℝ} (hα : 0 < α) : Continuous (clockEquiv hα) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_) _
  by_cases hτ₀ : τ₀ = ⊤
  · subst hτ₀
    have h0 : clockVal α ⊤ = 0 := by simp [clockVal]
    rw [ContinuousAt, h0]
    refine tendsto_order.mpr ⟨fun b hb ↦ Filter.Eventually.of_forall fun τ ↦
      hb.trans_le (clockVal_mem_Icc hα τ).1, fun b hb ↦ ?_⟩
    let T : ℝ := max 0 (-α⁻¹ * Real.log b + 1)
    have hT0 : 0 ≤ T := le_max_left 0 _
    filter_upwards [Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := T))] with τ hτ
    by_cases htop : τ = ⊤
    · simpa [clockVal, htop] using hb
    · simp only [clockVal, htop, ↓reduceIte]
      have hTlt : T < τ.toReal := by
        rw [← ENNReal.toReal_ofReal hT0]
        exact ENNReal.toReal_strict_mono htop hτ
      have h1 : -α⁻¹ * Real.log b < τ.toReal :=
        (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)).trans hTlt
      have h2 : -α * τ.toReal < Real.log b := by
        have := mul_lt_mul_of_pos_left h1 hα
        have hmul : α * (-α⁻¹ * Real.log b) = -Real.log b := by field_simp [hα.ne']
        linarith
      exact (Real.exp_lt_exp.mpr h2).trans_eq (Real.exp_log hb)
  · have hcont : ContinuousAt (fun τ : ℝ≥0∞ ↦ Real.exp (-α * τ.toReal)) τ₀ :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (ENNReal.continuousAt_toReal hτ₀))
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (lt_top_iff_ne_top.mpr hτ₀)] with τ hτ
    simp [clockVal, hτ.out.ne]

/-- Homeomorphism `t ↦ e^{-α t}` (with `⊤ ↦ 0`) between the compactified time horizon `[0, ∞]`
and the compact clock interval `[0, 1]` for `0 < α`. -/
noncomputable def clockHomeomorph {α : ℝ} (hα : 0 < α) :
    ℝ≥0∞ ≃ₜ Set.Icc (0 : ℝ) 1 :=
  (continuous_clockEquiv hα).homeoOfEquivCompactToT2

@[simp] theorem clockHomeomorph_top_coe {α : ℝ} (hα : 0 < α) :
    ((clockHomeomorph hα ⊤ : Set.Icc (0 : ℝ) 1) : ℝ) = 0 := by
  change clockVal α ⊤ = 0; simp [clockVal]

theorem clockHomeomorph_apply_coe_of_ne_top {α : ℝ} (hα : 0 < α) {τ : ℝ≥0∞} (hτ : τ ≠ ⊤) :
    ((clockHomeomorph hα τ : Set.Icc (0 : ℝ) 1) : ℝ) = Real.exp (-α * τ.toReal) := by
  change clockVal α τ = _; simp [clockVal, hτ]

@[simp] theorem clockHomeomorph_ofReal_coe {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    ((clockHomeomorph hα (ENNReal.ofReal t) : Set.Icc (0 : ℝ) 1) : ℝ) = Real.exp (-α * t) := by
  rw [clockHomeomorph_apply_coe_of_ne_top hα ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht]

@[simp] theorem clockHomeomorph_zero_coe {α : ℝ} (hα : 0 < α) :
    ((clockHomeomorph hα 0 : Set.Icc (0 : ℝ) 1) : ℝ) = 1 := by
  rw [clockHomeomorph_apply_coe_of_ne_top hα ENNReal.zero_ne_top]; simp

theorem clockHomeomorph_symm_apply {α : ℝ} (hα : 0 < α) (s : Set.Icc (0 : ℝ) 1) :
    (clockHomeomorph hα).symm s =
      if (s : ℝ) = 0 then ⊤ else ENNReal.ofReal (-α⁻¹ * Real.log (s : ℝ)) := by rfl

@[simp] theorem clockHomeomorph_symm_zero {α : ℝ} (hα : 0 < α) :
    (clockHomeomorph hα).symm 0 = ⊤ := by
  rw [clockHomeomorph_symm_apply]; simp

/-- Time-to-clock state-space map `(t, x) ↦ (e^{-α t}, x)`. -/
noncomputable def clockMap {n : ℕ} (α : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (Real.exp (-α * p.1), p.2)

theorem clockMap_def {n : ℕ} (α : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    clockMap α p = (Real.exp (-α * p.1), p.2) := by rfl

@[simp] theorem clockMap_fst {n : ℕ} (α : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (clockMap α p).1 = Real.exp (-α * p.1) := by rfl

@[simp] theorem clockMap_snd {n : ℕ} (α : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (clockMap α p).2 = p.2 := by rfl

@[simp] theorem clockMap_zero_fst {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    clockMap α (0, x) = (1, x) := by simp [clockMap]

/-- Clock-to-time inverse map `(s, x) ↦ (-α⁻¹ log s, x)`. -/
noncomputable def clockInvMap {n : ℕ} (α : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (-α⁻¹ * Real.log p.1, p.2)

theorem clockInvMap_def {n : ℕ} (α : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    clockInvMap α p = (-α⁻¹ * Real.log p.1, p.2) := by rfl

@[simp] theorem clockInvMap_fst {n : ℕ} (α : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (clockInvMap α p).1 = -α⁻¹ * Real.log p.1 := by rfl

@[simp] theorem clockInvMap_snd {n : ℕ} (α : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (clockInvMap α p).2 = p.2 := by rfl

@[simp] theorem clockInvMap_one_fst {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    clockInvMap α (1, x) = (0, x) := by simp [clockInvMap]

theorem continuous_clockMap {n : ℕ} (α : ℝ) : Continuous (clockMap (n := n) α) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).prodMk continuous_snd

theorem measurable_clockMap {n : ℕ} (α : ℝ) : Measurable (clockMap (n := n) α) :=
  (continuous_clockMap α).measurable

theorem measurable_clockInvMap {n : ℕ} (α : ℝ) : Measurable (clockInvMap (n := n) α) :=
  (measurable_const.mul (Real.measurable_log.comp measurable_fst)).prodMk measurable_snd

@[simp] theorem clockInvMap_clockMap {n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    clockInvMap α (clockMap α p) = p := by
  ext
  · simp only [clockInvMap_fst, clockMap_fst, Real.log_exp]; field_simp [hα]
  · rfl

@[simp] theorem clockMap_clockInvMap {n : ℕ} {α : ℝ} (hα : α ≠ 0)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : 0 < p.1) :
    clockMap α (clockInvMap α p) = p := by
  ext
  · simp only [clockMap_fst, clockInvMap_fst]
    have hmul : -α * (-α⁻¹ * Real.log p.1) = Real.log p.1 := by field_simp [hα]
    rw [hmul, Real.exp_log hp]
  · rfl

theorem mapsTo_clockMap {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set.MapsTo (clockMap α) (Set.Ici 0 ×ˢ X) (Set.Ioc 0 1 ×ˢ X) := fun _ hp ↦
  ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hp.1)⟩, hp.2⟩

theorem mapsTo_clockInvMap {n : ℕ} {α : ℝ} (hα : 0 < α) (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set.MapsTo (clockInvMap α) (Set.Ioc 0 1 ×ˢ X) (Set.Ici 0 ×ˢ X) := fun _ hp ↦
  ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_pos.mpr hα).le)
    (Real.log_nonpos hp.1.1.le hp.1.2), hp.2⟩

theorem eqOn_clockInvMap_comp_clockMap {n : ℕ} {α : ℝ} (hα : 0 < α)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set.EqOn (clockInvMap α ∘ clockMap α) id (Set.Ici 0 ×ˢ X) :=
  fun p _ ↦ clockInvMap_clockMap hα.ne' p

theorem eqOn_clockMap_comp_clockInvMap {n : ℕ} {α : ℝ} (hα : 0 < α)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set.EqOn (clockMap α ∘ clockInvMap α) id (Set.Ioc 0 1 ×ˢ X) :=
  fun _ hp ↦ clockMap_clockInvMap hα.ne' hp.1.1

/-- The compact-clock slab `[0, 1] × ℝⁿ` has unique differentials everywhere. -/
theorem uniqueDiffOn_Icc_prod_univ (n : ℕ) :
    UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- Discounted clock Liouville operator `-α s ∂_s φ(s, x) + ∇_x φ(s, x) · f(x) - α φ(s, x)`
evaluated on `[0, 1] × ℝⁿ`. -/
noncomputable def clockLiouvilleOp {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderivWithin ℝ φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) p (-α * p.1, f p.2) - α * φ p

theorem clockLiouvilleOp_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    clockLiouvilleOp f α φ p =
      fderivWithin ℝ φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) p (-α * p.1, f p.2) - α * φ p := by rfl

@[simp] theorem clockLiouvilleOp_const {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α c : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    clockLiouvilleOp f α (fun _ ↦ c) p = -α * c := by
  by_cases hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
  · rw [clockLiouvilleOp_def,
      (hasFDerivWithinAt_const c p _).fderivWithin (uniqueDiffOn_Icc_prod_univ n p hp)]; simp
  · have hcl : p ∉ closure (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) := by
      rwa [(isClosed_Icc.prod isClosed_univ).closure_eq]
    rw [clockLiouvilleOp_def, fderivWithin_zero_of_notMem_closure hcl]; simp

theorem clockLiouvilleOp_const_one {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    clockLiouvilleOp f α (fun _ ↦ 1) p = -α := by simp

/-- Chain-rule compatibility intertwining `discountedLiouvilleOp` and `clockLiouvilleOp`
under pullback by `clockMap α`. -/
theorem discountedLiouvilleOp_comp_clockMap {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 ≤ α)
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : 0 ≤ p.1) :
    discountedLiouvilleOp f α (φ ∘ clockMap α) p = clockLiouvilleOp f α φ (clockMap α p) := by
  have hmaps : Set.MapsTo (clockMap (n := n) α)
      (Set.Ici 0 ×ˢ Set.univ) (Set.Icc 0 1 ×ˢ Set.univ) :=
    fun _ hq ↦ ⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hq.1)⟩, trivial⟩
  have hdφ :=
    (hφ.differentiableOn one_ne_zero (clockMap α p) (hmaps ⟨hp, trivial⟩)).hasFDerivWithinAt
  have hd1 :=
    (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt (x := p)).const_smul
      (-α)).exp
  have hdg :=
    (hd1.prodMk
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt
        (x := p))).hasFDerivWithinAt (s := Set.Ici 0 ×ˢ Set.univ)
  have hfderiv :=
    (hdφ.comp p hdg hmaps).fderivWithin (uniqueDiffOn_Ici_prod_univ n p ⟨hp, trivial⟩)
  simp only [discountedLiouvilleOp_def, liouvilleOp_def, clockLiouvilleOp_def,
    Function.comp_apply, hfderiv]
  simp [clockMap, mul_comm]

/-- Measure-independent test-function space `𝒟_α^s` for the discounted clock Liouville equation. -/
def IsClockTest {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 1 φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
    (∃ M : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ X, |φ p| ≤ M) ∧
    ∃ M' : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ X, |clockLiouvilleOp f α φ p| ≤ M'

theorem isClockTest_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClockTest X f α φ =
      (ContDiffOn ℝ 1 φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
        (∃ M : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ X, |φ p| ≤ M) ∧
        ∃ M' : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ X, |clockLiouvilleOp f α φ p| ≤ M') := by rfl

@[simp, grind =]
theorem isClockTest_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    IsClockTest X f α φ ↔
      ContDiffOn ℝ 1 φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
        (∃ M : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ X, |φ p| ≤ M) ∧
        ∃ M' : ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ X, |clockLiouvilleOp f α φ p| ≤ M' := by rfl

theorem isClockTest_const_one {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    IsClockTest X f α (fun _ ↦ 1) :=
  ⟨contDiffOn_const, ⟨1, fun _ _ ↦ by norm_num⟩, ⟨|α|, fun _ _ ↦ by simp⟩⟩

theorem IsClockTest.comp_clockMap {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsClockTest X f α φ) (hα : 0 ≤ α) :
    IsDiscountedTest X f α (φ ∘ clockMap α) := by
  have hsmooth_g : ContDiff ℝ 1 (clockMap (n := n) α) :=
    ((contDiff_const.mul contDiff_fst).exp).prodMk contDiff_snd
  have hmaps_univ : Set.MapsTo (clockMap (n := n) α)
      (Set.Ici 0 ×ˢ Set.univ) (Set.Icc 0 1 ×ˢ Set.univ) :=
    fun _ hq ↦ ⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hq.1)⟩, trivial⟩
  have hmaps_X : Set.MapsTo (clockMap α) (Set.Ici 0 ×ˢ X) (Set.Icc 0 1 ×ˢ X) :=
    fun _ hq ↦ ⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hq.1)⟩, hq.2⟩
  rcases hφ with ⟨hφ1, ⟨M, hM⟩, ⟨M', hM'⟩⟩
  refine ⟨hφ1.comp hsmooth_g.contDiffOn hmaps_univ,
    ⟨M, fun p hp ↦ hM (clockMap α p) (hmaps_X hp)⟩, ⟨M', fun p hp ↦ ?_⟩⟩
  rw [discountedLiouvilleOp_comp_clockMap f hα hφ1 hp.1]
  exact hM' (clockMap α p) (hmaps_X hp)

/-- Weak discounted clock Liouville equation on `[0, 1] × X` with initial measure supported on
`{1} × X₀`. -/
def IsClockLiouvilleSolution {n : ℕ}
    (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (μ₀ ν νT : MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n))) : Prop :=
  IsRadonSupported ({(1 : ℝ)} ×ˢ X₀) μ₀ ∧
    IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ X) ν ∧
    IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ X) νT ∧
    ∀ φ, IsClockTest X f α φ →
      MeasureTheory.Integrable (clockLiouvilleOp f α φ) ν ∧
      MeasureTheory.Integrable φ μ₀ ∧
      MeasureTheory.Integrable φ νT ∧
      (∫ p, clockLiouvilleOp f α φ p ∂ν) + (∫ p, φ p ∂μ₀) - (∫ p, φ p ∂νT) = 0

theorem isClockLiouvilleSolution_def {n : ℕ}
    (X X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (μ₀ ν νT : MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n))) :
    IsClockLiouvilleSolution X X₀ f α μ₀ ν νT =
      (IsRadonSupported ({(1 : ℝ)} ×ˢ X₀) μ₀ ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ X) ν ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ X) νT ∧
        ∀ φ, IsClockTest X f α φ →
          MeasureTheory.Integrable (clockLiouvilleOp f α φ) ν ∧
          MeasureTheory.Integrable φ μ₀ ∧
          MeasureTheory.Integrable φ νT ∧
          (∫ p, clockLiouvilleOp f α φ p ∂ν) + (∫ p, φ p ∂μ₀) - (∫ p, φ p ∂νT) = 0) := by rfl

@[simp, grind =]
theorem isClockLiouvilleSolution_iff {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₀ ν νT : MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n))} :
    IsClockLiouvilleSolution X X₀ f α μ₀ ν νT ↔
      IsRadonSupported ({(1 : ℝ)} ×ˢ X₀) μ₀ ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ X) ν ∧
        IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ X) νT ∧
        ∀ φ, IsClockTest X f α φ →
          MeasureTheory.Integrable (clockLiouvilleOp f α φ) ν ∧
          MeasureTheory.Integrable φ μ₀ ∧
          MeasureTheory.Integrable φ νT ∧
          (∫ p, clockLiouvilleOp f α φ p ∂ν) + (∫ p, φ p ∂μ₀) - (∫ p, φ p ∂νT) = 0 := by rfl

/-- Testing the discounted clock Liouville equation against the constant function `1` yields the
exact mass balance `α * ν.real Set.univ + νT.real Set.univ = μ₀.real Set.univ`. -/
theorem IsClockLiouvilleSolution.mass_eq {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsClockLiouvilleSolution X X₀ f α μ₀ ν νT) :
    α * ν.real Set.univ + νT.real Set.univ = μ₀.real Set.univ := by
  have h1 := (h.2.2.2 (fun _ ↦ 1) (isClockTest_const_one X f α)).2.2.2
  simp only [clockLiouvilleOp_const_one, integral_const, smul_eq_mul, mul_one] at h1
  linarith

/-- Any solution of the discounted clock Liouville equation with `0 < α` has finite occupation
and terminal measures. -/
theorem IsClockLiouvilleSolution.isFiniteMeasure {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsClockLiouvilleSolution X X₀ f α μ₀ ν νT) (hα : 0 < α) :
    IsFiniteMeasure ν ∧ IsFiniteMeasure νT := by
  obtain ⟨hν, _, hνT, _⟩ := h.2.2.2 (fun _ ↦ 1) (isClockTest_const_one X f α)
  have heq : clockLiouvilleOp f α (fun _ ↦ 1) = fun _ ↦ -α := funext fun _ ↦ by simp
  rw [heq, integrable_const_iff] at hν
  rw [integrable_const_iff] at hνT
  exact ⟨hν.resolve_left (neg_ne_zero.mpr hα.ne'), hνT.resolve_left one_ne_zero⟩

theorem IsClockLiouvilleSolution.isFiniteMeasure_init {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {μ₀ ν νT : Measure (ℝ × EuclideanSpace ℝ (Fin n))}
    (h : IsClockLiouvilleSolution X X₀ f α μ₀ ν νT) :
    IsFiniteMeasure μ₀ := by
  obtain ⟨_, hμ₀, _, _⟩ := h.2.2.2 (fun _ ↦ 1) (isClockTest_const_one X f α)
  exact (integrable_const_iff.mp hμ₀).resolve_left one_ne_zero

/-- Initial Dirac measure `δ_{(1, x₀)}` in artificial clock coordinates `(s, x)`. -/
noncomputable def trajClockInitialMeasure {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  MeasureTheory.Measure.dirac ((1 : ℝ), x₀)

theorem trajClockInitialMeasure_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    trajClockInitialMeasure x₀ = MeasureTheory.Measure.dirac ((1 : ℝ), x₀) := by rfl

@[simp] theorem map_clockMap_trajInitialMeasure {n : ℕ} (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (trajInitialMeasure x₀).map (clockMap α) = trajClockInitialMeasure x₀ := by
  rw [trajInitialMeasure_def, Measure.map_dirac' (measurable_clockMap α),
    clockMap_zero_fst, trajClockInitialMeasure_def]

/-- Single-trajectory discounted clock occupation measure `(clockMap α)_# (e^{-α t} dμ)`. -/
noncomputable def trajClockOccupationMeasure {n : ℕ} (α : ℝ) (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (trajDiscountedOccupationMeasure α τ γ).map (clockMap α)

theorem trajClockOccupationMeasure_def {n : ℕ} (α : ℝ) (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajClockOccupationMeasure α τ γ =
      (trajDiscountedOccupationMeasure α τ γ).map (clockMap α) := by rfl

@[simp] theorem trajClockOccupationMeasure_zero {n : ℕ} (α : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajClockOccupationMeasure α 0 γ = 0 := by simp [trajClockOccupationMeasure_def]

/-- Single-trajectory discounted clock terminal measure `(clockMap α)_# (e^{-α t} dμ_T)`. -/
noncomputable def trajClockTerminalMeasure {n : ℕ} (α : ℝ) (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (trajDiscountedTerminalMeasure α τ γ).map (clockMap α)

theorem trajClockTerminalMeasure_def {n : ℕ} (α : ℝ) (τ : ℝ≥0∞)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajClockTerminalMeasure α τ γ =
      (trajDiscountedTerminalMeasure α τ γ).map (clockMap α) := by rfl

@[simp] theorem trajClockTerminalMeasure_top {n : ℕ} (α : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajClockTerminalMeasure α ⊤ γ = 0 := by simp [trajClockTerminalMeasure_def]

theorem trajClockTerminalMeasure_of_ne_top {n : ℕ} (α : ℝ) {τ : ℝ≥0∞} (hτ : τ ≠ ⊤)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    trajClockTerminalMeasure α τ γ =
      ENNReal.ofReal (Real.exp (-α * τ.toReal)) •
        Measure.dirac (Real.exp (-α * τ.toReal), γ τ.toReal) := by
  rw [trajClockTerminalMeasure_def, trajDiscountedTerminalMeasure_of_ne_top α hτ,
    Measure.map_smul _ (measurable_clockMap α).aemeasurable,
    Measure.map_dirac' (measurable_clockMap α), clockMap_def]

theorem trajClockTerminalMeasure_real_univ_of_ne_top {n : ℕ} (α : ℝ) {τ : ℝ≥0∞} (hτ : τ ≠ ⊤)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    (trajClockTerminalMeasure α τ γ).real Set.univ = Real.exp (-α * τ.toReal) := by
  rw [trajClockTerminalMeasure_of_ne_top α hτ, measureReal_def]
  simp [(Real.exp_pos _).le]

theorem isProbSupported_trajClockInitialMeasure {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X₀) :
    IsProbSupported ({(1 : ℝ)} ×ˢ X₀) (trajClockInitialMeasure x₀) := by
  rw [trajClockInitialMeasure_def, isProbSupported_iff]
  exact ⟨inferInstance, dirac_compl_eq_zero_of_mem ⟨rfl, hx₀⟩⟩

theorem isRadonSupported_trajClockInitialMeasure {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X₀) :
    IsRadonSupported ({(1 : ℝ)} ×ˢ X₀) (trajClockInitialMeasure x₀) :=
  (isProbSupported_trajClockInitialMeasure hx₀).isRadonSupported

theorem isFiniteMeasure_trajDiscountedOccupationMeasure {n : ℕ} {α : ℝ} (hα : 0 < α)
    (τ : ℝ≥0∞) {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContinuousOn γ (activeTimeSet τ)) :
    IsFiniteMeasure (trajDiscountedOccupationMeasure α τ γ) := by
  refine ⟨?_⟩
  have hmeas_w : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Real.exp (-α * p.1))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable.ennreal_ofReal
  rw [trajDiscountedOccupationMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_trajOccupationMeasure hγ hmeas_w.aemeasurable]
  refine (lintegral_mono_set (activeTimeSet_subset_Ici τ)).trans_lt ?_
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr (exp_neg_integrableOn_Ioi 0 hα)
  exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt (hasFiniteIntegral_iff_eNorm.mp hint.2)

theorem isFiniteMeasure_trajClockOccupationMeasure {n : ℕ} {α : ℝ} (hα : 0 < α)
    (τ : ℝ≥0∞) {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContinuousOn γ (activeTimeSet τ)) :
    IsFiniteMeasure (trajClockOccupationMeasure α τ γ) := by
  have := isFiniteMeasure_trajDiscountedOccupationMeasure hα τ hγ
  rw [trajClockOccupationMeasure_def]; infer_instance

/-- Any `withDensity` measure assigns zero outer mass to every `μ`-null set. -/
theorem withDensity_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : α → ℝ≥0∞) {s : Set α} (hs : μ s = 0) : μ.withDensity w s = 0 := by
  refine measure_mono_null (subset_toMeasurable μ s) ?_
  rw [withDensity_apply _ (measurableSet_toMeasurable μ s),
    Measure.restrict_eq_zero.mpr (by rw [measure_toMeasurable, hs]), lintegral_zero_measure]

theorem isRadonSupported_trajDiscountedOccupationMeasure {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : 0 < α) {τ : ℝ≥0∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContinuousOn γ (timeInterval τ))
    (hX : ∀ t ∈ activeTimeSet τ, γ t ∈ X) :
    IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) (trajDiscountedOccupationMeasure α τ γ) := by
  have := isFiniteMeasure_trajDiscountedOccupationMeasure hα τ
    (hγ.mono (activeTimeSet_subset_timeInterval τ))
  rw [isRadonSupported_iff]
  exact ⟨inferInstance,
    withDensity_null _ (isRadonSupported_iff.mp (isRadonSupported_trajOccupationMeasure hγ hX)).2⟩

theorem isRadonSupported_trajDiscountedTerminalMeasure {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (α : ℝ) {τ : ℝ≥0∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hX : τ ≠ ⊤ → γ τ.toReal ∈ X) :
    IsRadonSupported (Set.Ici (0 : ℝ) ×ˢ X) (trajDiscountedTerminalMeasure α τ γ) := by
  by_cases hτ : τ = ⊤
  · rw [hτ, trajDiscountedTerminalMeasure_top]; exact isRadonSupported_zero _
  · rw [trajDiscountedTerminalMeasure_of_ne_top α hτ]
    exact isRadonSupported_smul_dirac ⟨ENNReal.toReal_nonneg, hX hτ⟩

theorem isRadonSupported_trajClockOccupationMeasure {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : 0 < α) {τ : ℝ≥0∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContinuousOn γ (timeInterval τ))
    (hX : ∀ t ∈ activeTimeSet τ, γ t ∈ X) :
    IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ X) (trajClockOccupationMeasure α τ γ) := by
  have := isFiniteMeasure_trajClockOccupationMeasure hα τ
    (hγ.mono (activeTimeSet_subset_timeInterval τ))
  rw [isRadonSupported_iff]
  refine ⟨inferInstance, ?_⟩
  have hdisc := (isRadonSupported_iff.mp
    (isRadonSupported_trajDiscountedOccupationMeasure hα hγ hX)).2
  let E := toMeasurable (trajDiscountedOccupationMeasure α τ γ) (Set.Ici (0 : ℝ) ×ˢ X)ᶜ
  let B : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ)ᶜ ∪ clockInvMap α ⁻¹' E
  have hB_meas : MeasurableSet B :=
    (measurableSet_Ioc.prod MeasurableSet.univ).compl.union
      ((measurableSet_toMeasurable _ _).preimage (measurable_clockInvMap α))
  have hsub : (Set.Icc (0 : ℝ) 1 ×ˢ X)ᶜ ⊆ B := fun p hp ↦ by
    by_cases hp1 : p ∈ Set.Ioc (0 : ℝ) 1 ×ˢ Set.univ
    · exact Or.inr (subset_toMeasurable _ _ fun hmem ↦ hp ⟨⟨hp1.1.1.le, hp1.1.2⟩, hmem.2⟩)
    · exact Or.inl hp1
  refine measure_mono_null hsub ?_
  rw [trajClockOccupationMeasure_def, Measure.map_apply (measurable_clockMap α) hB_meas]
  have hpre : clockMap α ⁻¹' B ⊆ (Set.Ici (0 : ℝ) ×ˢ X)ᶜ ∪ E := fun q hq ↦ by
    rcases hq with hq1 | hq2
    · exact Or.inl fun hmem ↦ hq1 ⟨⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) hmem.1)⟩, trivial⟩
    · exact Or.inr (by simpa [clockInvMap_clockMap hα.ne'] using hq2)
  exact measure_mono_null hpre (measure_union_null hdisc (by rw [measure_toMeasurable, hdisc]))

theorem isRadonSupported_trajClockTerminalMeasure {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ} (hα : 0 ≤ α) {τ : ℝ≥0∞}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hX : τ ≠ ⊤ → γ τ.toReal ∈ X) :
    IsRadonSupported (Set.Icc (0 : ℝ) 1 ×ˢ X) (trajClockTerminalMeasure α τ γ) := by
  by_cases hτ : τ = ⊤
  · rw [hτ, trajClockTerminalMeasure_top]; exact isRadonSupported_zero _
  · rw [trajClockTerminalMeasure_of_ne_top α hτ]
    exact isRadonSupported_smul_dirac ⟨⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) ENNReal.toReal_nonneg)⟩, hX hτ⟩

/-- Single-trajectory soundness for the discounted Liouville equation, valid for both finite
and infinite stopping times `τ : ℝ≥0∞`. -/
theorem isDiscountedLiouvilleSolution_of_admissible {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α)
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsAdmissibleTrajectory X X₀ f τ γ) :
    IsDiscountedLiouvilleSolution X X₀ f α (trajInitialMeasure (γ 0))
      (trajDiscountedOccupationMeasure α τ γ) (trajDiscountedTerminalMeasure α τ γ) := by
  have := isFiniteMeasure_trajDiscountedOccupationMeasure hα τ
    (hγ.continuousOn.mono (activeTimeSet_subset_timeInterval τ))
  have hocc_supp := isRadonSupported_trajDiscountedOccupationMeasure hα hγ.continuousOn
    (fun t ht ↦ hγ.mem_state (activeTimeSet_subset_timeInterval τ ht))
  have hterm_supp := isRadonSupported_trajDiscountedTerminalMeasure α
    (fun hτ ↦ hγ.mem_state (by
      rw [timeInterval_of_ne_top hτ]; exact ⟨ENNReal.toReal_nonneg, le_rfl⟩))
  refine ⟨isRadonSupported_trajInitialMeasure hγ.init_mem, hocc_supp, hterm_supp, fun φ hφ ↦ ?_⟩
  rcases hφ with ⟨hφ1, ⟨M, hM⟩, ⟨M', hM'⟩⟩
  have hint_init : Integrable φ (trajInitialMeasure (γ 0)) := by
    rw [trajInitialMeasure_def]; exact integrable_dirac (by simp)
  have hint_term : Integrable φ (trajDiscountedTerminalMeasure α τ γ) := by
    by_cases hτ : τ = ⊤
    · simp [hτ]
    · rw [trajDiscountedTerminalMeasure_of_ne_top α hτ]
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ τ) with rfl | hτ_pos
  · refine ⟨by simp, hint_init, hint_term, ?_⟩
    simp [trajDiscountedTerminalMeasure_of_ne_top α ENNReal.zero_ne_top]
  · have hcont_φ : ContinuousOn (fun t ↦ φ (t, γ t)) (timeInterval τ) :=
      hφ1.continuousOn.comp (continuousOn_id.prodMk hγ.continuousOn)
        fun _ ht ↦ ⟨nonneg_of_mem_timeInterval ht, trivial⟩
    have hcont_dop : ContinuousOn
        (fun t ↦ discountedLiouvilleOp f α φ (t, γ t)) (timeInterval τ) :=
      (continuousOn_liouvilleOp_along_admissible hγ hτ_pos hφ1).sub
        (continuousOn_const.mul hcont_φ)
    have haesm_occ := aestronglyMeasurable_along_trajOccupationMeasure hγ.continuousOn hcont_dop
    have hmeas_w : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (Real.exp (-α * p.1))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable.ennreal_ofReal
    have hint_occ : Integrable (discountedLiouvilleOp f α φ)
        (trajDiscountedOccupationMeasure α τ γ) := by
      refine Integrable.of_bound
        (haesm_occ.mono_ac (withDensity_absolutelyContinuous _ _)) M' ?_
      filter_upwards [hocc_supp.ae_mem] with p hp using by simpa [Real.norm_eq_abs] using hM' p hp
    refine ⟨hint_occ, hint_init, hint_term, ?_⟩
    rw [trajDiscountedOccupationMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hmeas_w
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have haesm_prod : AEStronglyMeasurable
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-α * p.1) * discountedLiouvilleOp f α φ p)
        (trajOccupationMeasure τ γ) :=
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_fst)).measurable.aestronglyMeasurable).mul haesm_occ
    have hsmul_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (ENNReal.ofReal (Real.exp (-α * p.1))).toReal • discountedLiouvilleOp f α φ p) =
        fun p ↦ Real.exp (-α * p.1) * discountedLiouvilleOp f α φ p := by
      ext p; simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [hsmul_eq,
      integral_trajOccupationMeasure
        (hγ.continuousOn.mono (activeTimeSet_subset_timeInterval τ)) haesm_prod,
      integral_trajInitialMeasure]
    let H : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * φ (t, γ t)
    let H' : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * discountedLiouvilleOp f α φ (t, γ t)
    have hH_cont : ContinuousOn H (timeInterval τ) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont_φ
    have hH_derivWithin : ∀ t ∈ timeInterval τ, HasDerivWithinAt H (H' t) (timeInterval τ) t := by
      intro t ht
      have hd1 : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-α * s))
          (-α * Real.exp (-α * t)) (timeInterval τ) t := by
        simpa [mul_comm] using ((hasDerivWithinAt_id t (timeInterval τ)).const_mul (-α)).exp
      exact (hd1.mul (hasDerivWithinAt_comp_admissible hγ hφ1 ht)).congr_deriv
        (by dsimp [H', discountedLiouvilleOp]; ring)
    by_cases htop : τ = ⊤
    · subst htop
      rw [timeInterval_top] at hcont_dop hH_cont hH_derivWithin
      rw [trajDiscountedTerminalMeasure_top, integral_zero_measure,
        activeTimeSet_top, integral_Ici_eq_integral_Ioi]
      have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H (H' t) t := fun t ht ↦
        (hH_derivWithin t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)
      have hH'_int : IntegrableOn H' (Set.Ioi 0) := by
        refine ((exp_neg_integrableOn_Ioi 0 hα).const_mul (max M' 0)).mono'
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            hcont_dop).mono Set.Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_mem : t ∈ timeInterval ⊤ := by rw [timeInterval_top]; exact ht.out.le
        have hb : |discountedLiouvilleOp f α φ (t, γ t)| ≤ max M' 0 :=
          (hM' (t, γ t) ⟨ht.out.le, hγ.mem_state ht_mem⟩).trans (le_max_left M' 0)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      have hH_tendsto : Tendsto H atTop (𝓝 0) := by
        have hexp0 : Tendsto (fun t : ℝ ↦ max M 0 * Real.exp (-α * t)) atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul (max M 0)
        refine squeeze_zero_norm' ?_ hexp0
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        have ht_mem : t ∈ timeInterval ⊤ := by rw [timeInterval_top]; exact ht
        have hb : |φ (t, γ t)| ≤ max M 0 :=
          (hM (t, γ t) ⟨ht, hγ.mem_state ht_mem⟩).trans (le_max_left M 0)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      have hint_eq := integral_Ioi_of_hasDerivAt_of_tendsto
        (hH_cont 0 le_rfl) hderiv hH'_int hH_tendsto
      have hH0 : H 0 = φ (0, γ 0) := by simp [H]
      change (∫ t in Set.Ioi 0, H' t) + φ (0, γ 0) - 0 = 0
      linarith
    · rw [trajDiscountedTerminalMeasure_of_ne_top α htop, integral_smul_measure,
        integral_dirac, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
        activeTimeSet_of_ne_top htop, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
      have hT_pos : 0 < τ.toReal := ENNReal.toReal_pos hτ_pos.ne' htop
      have hderiv : ∀ t ∈ Set.Ioo 0 τ.toReal, HasDerivAt H (H' t) t := fun t ht ↦
        (hH_derivWithin t
          (by rw [timeInterval_of_ne_top htop]; exact ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
          (by rw [timeInterval_of_ne_top htop]; exact Icc_mem_nhds ht.1 ht.2)
      rw [timeInterval_of_ne_top htop] at hcont_dop hH_cont
      have hH'_cont : ContinuousOn H' (Set.Icc 0 τ.toReal) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont_dop
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT_pos.le
        hH_cont hderiv (hH'_cont.intervalIntegrable_of_Icc hT_pos.le)
      have hH0 : H 0 = φ (0, γ 0) := by simp [H]
      change (∫ t in (0 : ℝ)..τ.toReal, H' t) + φ (0, γ 0) -
        Real.exp (-α * τ.toReal) * φ (τ.toReal, γ τ.toReal) = 0
      linarith

/-- Single-trajectory soundness for the discounted clock Liouville equation, valid for both
finite (`τ < ⊤`) and infinite (`τ = ⊤`) stopping times. -/
theorem isClockLiouvilleSolution_of_admissible {n : ℕ}
    {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α)
    {τ : ℝ≥0∞} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsAdmissibleTrajectory X X₀ f τ γ) :
    IsClockLiouvilleSolution X X₀ f α
      (trajClockInitialMeasure (γ 0))
      (trajClockOccupationMeasure α τ γ)
      (trajClockTerminalMeasure α τ γ) := by
  have hdisc := isDiscountedLiouvilleSolution_of_admissible hα hγ
  have hinit_supp := isRadonSupported_trajClockInitialMeasure hγ.init_mem
  have hocc_supp := isRadonSupported_trajClockOccupationMeasure hα hγ.continuousOn
    (fun t ht ↦ hγ.mem_state (activeTimeSet_subset_timeInterval τ ht))
  have hterm_supp := isRadonSupported_trajClockTerminalMeasure hα.le
    (fun hτ ↦ hγ.mem_state (by
      rw [timeInterval_of_ne_top hτ]; exact ⟨ENNReal.toReal_nonneg, le_rfl⟩))
  refine ⟨hinit_supp, hocc_supp, hterm_supp, fun φ hφ ↦ ?_⟩
  have hψ := hφ.comp_clockMap hα.le
  obtain ⟨hint_dop, _, hint_dT, heq_d⟩ := hdisc.2.2.2 (φ ∘ clockMap α) hψ
  have hs_meas : MeasurableSet
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isClosed_Icc.prod isClosed_univ).measurableSet
  have haesm_φ_T : AEStronglyMeasurable φ (trajClockTerminalMeasure α τ γ) :=
    aestronglyMeasurable_of_continuousOn_support hs_meas
      (isRadonSupported_iff.mp (hterm_supp.mono (Set.prod_mono_right (Set.subset_univ _)))).2
      hφ.1.continuousOn
  have haesm_cop : AEStronglyMeasurable (clockLiouvilleOp f α φ)
      (trajClockOccupationMeasure α τ γ) := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ τ) with rfl | hτ_pos
    · simp
    · have hcont_t : ContinuousOn
          (fun t ↦ discountedLiouvilleOp f α (φ ∘ clockMap α) (t, γ t)) (timeInterval τ) :=
        (continuousOn_liouvilleOp_along_admissible hγ hτ_pos hψ.1).sub
          (continuousOn_const.mul (hψ.1.continuousOn.comp
            (continuousOn_id.prodMk hγ.continuousOn)
            fun _ ht ↦ ⟨nonneg_of_mem_timeInterval ht, trivial⟩))
      have hg_meas := measurable_indicator_of_continuousOn (measurableSet_timeInterval τ) hcont_t
      have hk_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (timeInterval τ).indicator
            (fun t ↦ discountedLiouvilleOp f α (φ ∘ clockMap α) (t, γ t))
            (-α⁻¹ * Real.log p.1)) :=
        hg_meas.comp (measurable_const.mul (Real.measurable_log.comp measurable_fst))
      refine hk_meas.aestronglyMeasurable.congr ?_
      let S := (clockMap α ∘ fun t : ℝ ↦ (t, γ t)) '' timeInterval τ
      have hS_meas : MeasurableSet S :=
        measurableSet_image_timeInterval
          ((continuous_clockMap α).comp_continuousOn (continuousOn_id.prodMk hγ.continuousOn))
      have hS_compl : trajClockOccupationMeasure α τ γ Sᶜ = 0 := by
        rw [trajClockOccupationMeasure_def, Measure.map_apply (measurable_clockMap α) hS_meas.compl]
        have hpre : clockMap α ⁻¹' Sᶜ ⊆ ((fun t : ℝ ↦ (t, γ t)) '' timeInterval τ)ᶜ :=
          fun _ hq ⟨t, ht, heq⟩ ↦ hq ⟨t, ht, by simp [heq]⟩
        exact measure_mono_null hpre
          (withDensity_null _ (trajOccupationMeasure_compl_graph_eq_zero hγ.continuousOn))
      filter_upwards [ae_iff.mpr hS_compl] with p hp
      rcases hp with ⟨t, ht, rfl⟩
      have hlog : -α⁻¹ * Real.log (Real.exp (-α * t)) = t := by
        rw [Real.log_exp]; field_simp [hα.ne']
      simp only [Function.comp_apply, clockMap_fst, hlog, ht, indicator_of_mem]
      exact discountedLiouvilleOp_comp_clockMap f hα.le hφ.1 (p := (t, γ t))
        (nonneg_of_mem_timeInterval ht)
  have hae_eq_op : (fun q ↦ clockLiouvilleOp f α φ (clockMap α q))
      =ᵐ[trajDiscountedOccupationMeasure α τ γ] discountedLiouvilleOp f α (φ ∘ clockMap α) := by
    filter_upwards [hdisc.2.1.ae_mem] with q hq
    exact (discountedLiouvilleOp_comp_clockMap f hα.le hφ.1 hq.1).symm
  have hint_cop : Integrable (clockLiouvilleOp f α φ) (trajClockOccupationMeasure α τ γ) := by
    rw [trajClockOccupationMeasure_def,
      integrable_map_measure haesm_cop (measurable_clockMap α).aemeasurable]
    exact hint_dop.congr hae_eq_op.symm
  have hint_0 : Integrable φ (trajClockInitialMeasure (γ 0)) := by
    rw [trajClockInitialMeasure_def]; exact integrable_dirac (by simp)
  have hint_T : Integrable φ (trajClockTerminalMeasure α τ γ) := by
    rw [trajClockTerminalMeasure_def,
      integrable_map_measure haesm_φ_T (measurable_clockMap α).aemeasurable]
    exact hint_dT
  refine ⟨hint_cop, hint_0, hint_T, ?_⟩
  have hi_op : ∫ p, clockLiouvilleOp f α φ p ∂(trajClockOccupationMeasure α τ γ) =
      ∫ q, discountedLiouvilleOp f α (φ ∘ clockMap α) q
        ∂(trajDiscountedOccupationMeasure α τ γ) := by
    rw [trajClockOccupationMeasure_def,
      integral_map (measurable_clockMap α).aemeasurable haesm_cop]
    exact integral_congr_ae hae_eq_op
  have hi_0 : ∫ p, φ p ∂(trajClockInitialMeasure (γ 0)) =
      ∫ q, (φ ∘ clockMap α) q ∂(trajInitialMeasure (γ 0)) := by
    rw [trajClockInitialMeasure_def, trajInitialMeasure_def, integral_dirac, integral_dirac]
    simp [clockMap]
  have hi_T : ∫ p, φ p ∂(trajClockTerminalMeasure α τ γ) =
      ∫ q, (φ ∘ clockMap α) q ∂(trajDiscountedTerminalMeasure α τ γ) := by
    rw [trajClockTerminalMeasure_def,
      integral_map (measurable_clockMap α).aemeasurable haesm_φ_T]; rfl
  rw [hi_op, hi_0, hi_T]
  exact heq_d

/-- When the state space `X` is compact and `f` is continuous on `X`, every `C¹` function on
`[0, 1] × ℝⁿ` (in particular every polynomial test function) belongs to the discounted clock
test-function space `IsClockTest X f α`. -/
theorem isClockTest_iff_contDiffOn_of_isCompact {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContinuousOn f X)
    (α : ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClockTest X f α φ ↔ ContDiffOn ℝ 1 φ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  refine ⟨fun h ↦ h.1, fun hφ ↦ ⟨hφ, ?_, ?_⟩⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc.prod hX).exists_bound_of_continuousOn
      (hφ.continuousOn.mono (Set.prod_mono_right (Set.subset_univ X)))
    exact ⟨M, fun p hp ↦ by simpa [Real.norm_eq_abs] using hM p hp⟩
  · have h1 := hφ.continuousOn_fderivWithin_apply (uniqueDiffOn_Icc_prod_univ n) le_rfl
    have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (p, (-α * p.1, f p.2))) (Set.Icc (0 : ℝ) 1 ×ˢ X) :=
      continuousOn_id.prodMk
        ((continuousOn_const.mul continuousOn_fst).prodMk
          (hf.comp continuousOn_snd fun _ (hp : _ ∈ Set.Icc (0 : ℝ) 1 ×ˢ X) ↦ hp.2))
    have hcont_op : ContinuousOn (clockLiouvilleOp f α φ) (Set.Icc (0 : ℝ) 1 ×ˢ X) :=
      (h1.comp h2 fun _ (hp : _ ∈ Set.Icc (0 : ℝ) 1 ×ˢ X) ↦ ⟨⟨hp.1, trivial⟩, trivial⟩).sub
        (continuousOn_const.mul (hφ.continuousOn.mono (Set.prod_mono_right (Set.subset_univ X))))
    obtain ⟨M', hM'⟩ := (isCompact_Icc.prod hX).exists_bound_of_continuousOn hcont_op
    exact ⟨M', fun p hp ↦ by simpa [Real.norm_eq_abs] using hM' p hp⟩

end Papers.arxiv_2609_30821
