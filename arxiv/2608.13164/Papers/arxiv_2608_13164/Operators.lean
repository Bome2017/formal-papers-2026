module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Szücs, Tamás Fülöp, "Exact
   analytical solution for the non-selfadjoint problem of Maxwell--Cattaneo--Vernotte heat
   conduction with heat-transfer boundary condition", arXiv:2608.13164 (v1),
   https://arxiv.org/abs/2608.13164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Differential Operators, Boundary Conditions, and Weighted Hilbert Space

This module formalizes the operator-theoretic and Hilbert-space foundations of Mátyás Szücs and
Tamás Fülöp, *Exact analytical solution for the non-selfadjoint problem of
Maxwell--Cattaneo--Vernotte heat conduction with heat-transfer boundary condition*
(`arXiv:2608.13164v1`, Subsections II.A, II.B, and II.E):

* The two-component spatial differential operator `mcvOp` (`\mathcal{L}`) and formal adjoint
  differential operator `mcvAdjointOp` (`\mathcal{L}^\dagger`), primal (`RightBC`) and adjoint
  (`AdjointBC`) boundary conditions, right and adjoint eigenpair predicates, and the component sign
  involution `parityFlip` intertwining the right and adjoint eigenvalue problems.
* The weighted scalar product `mcvInner` with metric matrix `M = diag(1, \hat{τ})` and its
  canonical realization as the complete complex Hilbert space `MCVHilbert`.
* Explicit witnesses proving that `mcvOp` on functions satisfying `RightBC Bi` is neither
  symmetric (self-adjoint) nor skew-symmetric (anti-self-adjoint) with respect to `mcvInner τHat`
  whenever `τHat > 0` and `Bi > 0`.

## Main declarations

* `Papers.arxiv_2608_13164.DiffOnUnitInterval`, `mcvOp`, `mcvAdjointOp`
* `Papers.arxiv_2608_13164.RightBC`, `AdjointBC`, `IsRightEigenpair`, `IsAdjointEigenpair`
* `Papers.arxiv_2608_13164.parityFlip`, `isAdjointEigenpair_iff_rightEigenpair_parityFlip`
* `Papers.arxiv_2608_13164.mcvInner`, `unitIntervalMeasure`, `MCVHilbert`, `toMCVHilbert`,
  `memLp_of_continuousOn`, `inner_toMCVHilbert_eq_mcvInner`
* `Papers.arxiv_2608_13164.mcvOp_not_symmetric`, `mcvOp_not_skewSymmetric`

## Source correspondence

* `mcv-dual.tex`, Subsection II.A (`fti`), eqs. `eq:MCV-op-form`–`ftc` (lines 589–635)
* `mcv-dual.tex`, Subsection II.B (`sec:adjoint`), eqs. `fte`, `ftg`–`fth` (lines 786–863)
* `mcv-dual.tex`, Subsection II.E, Step 1 (line 1053)

## Formalization Notes

None in the definitions and operator identities of this module.
-/

public section

namespace Papers.arxiv_2608_13164

open MeasureTheory Set
open scoped InnerProductSpace

/-! ### Spatial differential operators and boundary conditions -/

/-- Component-wise differentiability of a two-component spatial field on `[0, 1]`. -/
@[nolint defsWithUnderscore]
def DiffOnUnitInterval (Ψ : ℝ → ℂ × ℂ) : Prop :=
  DifferentiableOn ℝ (fun y ↦ (Ψ y).1) (Icc 0 1) ∧
  DifferentiableOn ℝ (fun y ↦ (Ψ y).2) (Icc 0 1)

@[simp]
theorem diffOnUnitInterval_iff (Ψ : ℝ → ℂ × ℂ) :
    DiffOnUnitInterval Ψ ↔
      DifferentiableOn ℝ (fun y ↦ (Ψ y).1) (Icc 0 1) ∧
      DifferentiableOn ℝ (fun y ↦ (Ψ y).2) (Icc 0 1) :=
  Iff.rfl

/-- Two-component spatial differential operator `\mathcal{L}` of the dimensionless MCV system
(`mcv-dual.tex`, Subsection II.A, lines 619–625). -/
@[nolint defsWithUnderscore]
noncomputable def mcvOp (τHat : ℝ) (Ψ : ℝ → ℂ × ℂ) (x : ℝ) : ℂ × ℂ :=
  (-derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1) x,
   -(1 / (τHat : ℂ)) * derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x -
     (1 / (τHat : ℂ)) * (Ψ x).2)

@[simp]
theorem mcvOp_fst (τHat : ℝ) (Ψ : ℝ → ℂ × ℂ) (x : ℝ) :
    (mcvOp τHat Ψ x).1 = -derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1) x := by
  rfl

@[simp]
theorem mcvOp_snd (τHat : ℝ) (Ψ : ℝ → ℂ × ℂ) (x : ℝ) :
    (mcvOp τHat Ψ x).2 =
      -(1 / (τHat : ℂ)) * derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x -
        (1 / (τHat : ℂ)) * (Ψ x).2 := by
  rfl

/-- Formal adjoint two-component spatial differential operator `\mathcal{L}^\dagger`
(`mcv-dual.tex`, Subsection II.B, line 835). -/
@[nolint defsWithUnderscore]
noncomputable def mcvAdjointOp (τHat : ℝ) (Ψ : ℝ → ℂ × ℂ) (x : ℝ) : ℂ × ℂ :=
  (derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1) x,
   (1 / (τHat : ℂ)) * derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x -
     (1 / (τHat : ℂ)) * (Ψ x).2)

@[simp]
theorem mcvAdjointOp_fst (τHat : ℝ) (Ψ : ℝ → ℂ × ℂ) (x : ℝ) :
    (mcvAdjointOp τHat Ψ x).1 = derivWithin (fun y ↦ (Ψ y).2) (Icc 0 1) x := by
  rfl

@[simp]
theorem mcvAdjointOp_snd (τHat : ℝ) (Ψ : ℝ → ℂ × ℂ) (x : ℝ) :
    (mcvAdjointOp τHat Ψ x).2 =
      (1 / (τHat : ℂ)) * derivWithin (fun y ↦ (Ψ y).1) (Icc 0 1) x -
        (1 / (τHat : ℂ)) * (Ψ x).2 := by
  rfl

/-- Right (primal) boundary conditions `Ψ^χ(0) = 0` and `Ψ^χ(1) = Bi Ψ^ϑ(1)`
(`mcv-dual.tex`, eqs. `ftq`–`fto`, lines 710–711). -/
@[nolint defsWithUnderscore]
def RightBC (Bi : ℝ) (Ψ : ℝ → ℂ × ℂ) : Prop :=
  (Ψ 0).2 = 0 ∧ (Ψ 1).2 = (Bi : ℂ) * (Ψ 1).1

@[simp]
theorem rightBC_iff (Bi : ℝ) (Ψ : ℝ → ℂ × ℂ) :
    RightBC Bi Ψ ↔ (Ψ 0).2 = 0 ∧ (Ψ 1).2 = (Bi : ℂ) * (Ψ 1).1 :=
  Iff.rfl

/-- Adjoint (left) boundary conditions `\tilde{Ψ}^χ(0) = 0` and
`\tilde{Ψ}^χ(1) = -Bi \tilde{Ψ}^ϑ(1)` (`mcv-dual.tex`, eqs. `ftg`–`fth`, lines 844–845). -/
@[nolint defsWithUnderscore]
def AdjointBC (Bi : ℝ) (Ψ : ℝ → ℂ × ℂ) : Prop :=
  (Ψ 0).2 = 0 ∧ (Ψ 1).2 = -(Bi : ℂ) * (Ψ 1).1

@[simp]
theorem adjointBC_iff (Bi : ℝ) (Ψ : ℝ → ℂ × ℂ) :
    AdjointBC Bi Ψ ↔ (Ψ 0).2 = 0 ∧ (Ψ 1).2 = -(Bi : ℂ) * (Ψ 1).1 :=
  Iff.rfl

/-- Right eigenvalue-eigenfunction pair `\mathcal{L} Ψ = μ Ψ` on `[0, 1]` with nontriviality and
right boundary conditions (`mcv-dual.tex`, eq. `ftc`, lines 630, 710–711). -/
@[nolint defsWithUnderscore]
def IsRightEigenpair (τHat Bi : ℝ) (μ : ℂ) (Ψ : ℝ → ℂ × ℂ) : Prop :=
  DiffOnUnitInterval Ψ ∧
  RightBC Bi Ψ ∧
  (∃ x ∈ Icc (0 : ℝ) 1, Ψ x ≠ 0) ∧
  ∀ x ∈ Icc (0 : ℝ) 1, mcvOp τHat Ψ x = μ • Ψ x

@[simp]
theorem isRightEigenpair_iff (τHat Bi : ℝ) (μ : ℂ) (Ψ : ℝ → ℂ × ℂ) :
    IsRightEigenpair τHat Bi μ Ψ ↔
      DiffOnUnitInterval Ψ ∧
      RightBC Bi Ψ ∧
      (∃ x ∈ Icc (0 : ℝ) 1, Ψ x ≠ 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, mcvOp τHat Ψ x = μ • Ψ x :=
  Iff.rfl

/-- Adjoint (left) eigenvalue-eigenfunction pair
`\mathcal{L}^\dagger \tilde{Ψ} = \tilde{μ} \tilde{Ψ}` on `[0, 1]` with nontriviality and adjoint
boundary conditions (`mcv-dual.tex`, lines 835–846). -/
@[nolint defsWithUnderscore]
def IsAdjointEigenpair (τHat Bi : ℝ) (μ : ℂ) (Ψ : ℝ → ℂ × ℂ) : Prop :=
  DiffOnUnitInterval Ψ ∧
  AdjointBC Bi Ψ ∧
  (∃ x ∈ Icc (0 : ℝ) 1, Ψ x ≠ 0) ∧
  ∀ x ∈ Icc (0 : ℝ) 1, mcvAdjointOp τHat Ψ x = μ • Ψ x

@[simp]
theorem isAdjointEigenpair_iff (τHat Bi : ℝ) (μ : ℂ) (Ψ : ℝ → ℂ × ℂ) :
    IsAdjointEigenpair τHat Bi μ Ψ ↔
      DiffOnUnitInterval Ψ ∧
      AdjointBC Bi Ψ ∧
      (∃ x ∈ Icc (0 : ℝ) 1, Ψ x ≠ 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, mcvAdjointOp τHat Ψ x = μ • Ψ x :=
  Iff.rfl

/-- Component sign involution `(Ψ^ϑ, Ψ^χ) ↦ (-Ψ^ϑ, Ψ^χ)` relating right and left eigenfunctions. -/
@[nolint defsWithUnderscore]
def parityFlip (Ψ : ℝ → ℂ × ℂ) (x : ℝ) : ℂ × ℂ :=
  (-(Ψ x).1, (Ψ x).2)

@[simp]
theorem parityFlip_fst (Ψ : ℝ → ℂ × ℂ) (x : ℝ) : (parityFlip Ψ x).1 = -(Ψ x).1 := by
  rfl

@[simp]
theorem parityFlip_snd (Ψ : ℝ → ℂ × ℂ) (x : ℝ) : (parityFlip Ψ x).2 = (Ψ x).2 := by
  rfl

@[simp]
theorem parityFlip_parityFlip (Ψ : ℝ → ℂ × ℂ) : parityFlip (parityFlip Ψ) = Ψ := by
  ext x <;> simp

/-- Exact intertwining between the adjoint eigenvalue problem and the right eigenvalue problem under
`parityFlip` (`mcv-dual.tex`, lines 847–863). -/
theorem isAdjointEigenpair_iff_rightEigenpair_parityFlip (τHat Bi : ℝ) (μ : ℂ)
    (Ψ : ℝ → ℂ × ℂ) :
    IsAdjointEigenpair τHat Bi μ Ψ ↔ IsRightEigenpair τHat Bi μ (parityFlip Ψ) := by
  have haux : ∀ Φ : ℝ → ℂ × ℂ,
      IsAdjointEigenpair τHat Bi μ Φ → IsRightEigenpair τHat Bi μ (parityFlip Φ) := by
    rintro Φ ⟨⟨hd1, hd2⟩, ⟨hbc0, hbc1⟩, ⟨x₀, hx₀, hne⟩, heig⟩
    refine ⟨⟨hd1.neg, hd2⟩, ⟨hbc0, ?_⟩, ⟨x₀, hx₀, ?_⟩, ?_⟩
    · simp [hbc1]
    · intro h0
      apply hne
      ext
      · simpa using congrArg Prod.fst h0
      · simpa using congrArg Prod.snd h0
    · intro x hx
      have h := heig x hx
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have hdneg : derivWithin (fun y ↦ -(Φ y).1) (Icc 0 1) x =
          -derivWithin (fun y ↦ (Φ y).1) (Icc 0 1) x :=
        ((hd1 x hx).hasDerivWithinAt.neg).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
      ext
      · simp only [mcvOp_fst, parityFlip_snd, Prod.smul_fst, parityFlip_fst, smul_neg]
        simp only [mcvAdjointOp_fst, Prod.smul_fst] at h1
        rw [h1]
      · simp only [mcvOp_snd, parityFlip_snd, parityFlip_fst, Prod.smul_snd, smul_eq_mul]
        rw [hdneg]
        simp only [mcvAdjointOp_snd, Prod.smul_snd, smul_eq_mul] at h2
        linear_combination h2
  have haux2 : ∀ Φ : ℝ → ℂ × ℂ,
      IsRightEigenpair τHat Bi μ Φ → IsAdjointEigenpair τHat Bi μ (parityFlip Φ) := by
    rintro Φ ⟨⟨hd1, hd2⟩, ⟨hbc0, hbc1⟩, ⟨x₀, hx₀, hne⟩, heig⟩
    refine ⟨⟨hd1.neg, hd2⟩, ⟨hbc0, ?_⟩, ⟨x₀, hx₀, ?_⟩, ?_⟩
    · simp [hbc1]
    · intro h0
      apply hne
      ext
      · simpa using congrArg Prod.fst h0
      · simpa using congrArg Prod.snd h0
    · intro x hx
      have h := heig x hx
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have hdneg : derivWithin (fun y ↦ -(Φ y).1) (Icc 0 1) x =
          -derivWithin (fun y ↦ (Φ y).1) (Icc 0 1) x :=
        ((hd1 x hx).hasDerivWithinAt.neg).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
      ext
      · simp only [mcvAdjointOp_fst, parityFlip_snd, Prod.smul_fst, parityFlip_fst, smul_neg]
        simp only [mcvOp_fst, Prod.smul_fst] at h1
        linear_combination -h1
      · simp only [mcvAdjointOp_snd, parityFlip_snd, parityFlip_fst, Prod.smul_snd, smul_eq_mul]
        rw [hdneg]
        simp only [mcvOp_snd, Prod.smul_snd, smul_eq_mul] at h2
        linear_combination h2
  exact ⟨haux Ψ, fun hr ↦ parityFlip_parityFlip Ψ ▸ haux2 (parityFlip Ψ) hr⟩

/-! ### Weighted inner product and canonical Hilbert space -/

/-- Weighted scalar product
`\langle Ψ_1, Ψ_2 \rangle = \int_0^1 ((Ψ_1^ϑ)^* Ψ_2^ϑ + \hat{τ} (Ψ_1^χ)^* Ψ_2^χ) d\hat{x}`
with metric matrix `M = diag(1, \hat{τ})` (`mcv-dual.tex`, Subsection II.B, eq. `fte`,
lines 792–799). -/
@[nolint defsWithUnderscore]
noncomputable def mcvInner (τHat : ℝ) (Ψ₁ Ψ₂ : ℝ → ℂ × ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1,
    (star (Ψ₁ x).1 * (Ψ₂ x).1 + (τHat : ℂ) * star (Ψ₁ x).2 * (Ψ₂ x).2)

theorem mcvInner_def (τHat : ℝ) (Ψ₁ Ψ₂ : ℝ → ℂ × ℂ) :
    mcvInner τHat Ψ₁ Ψ₂ =
      ∫ x in (0 : ℝ)..1,
        (star (Ψ₁ x).1 * (Ψ₂ x).1 + (τHat : ℂ) * star (Ψ₁ x).2 * (Ψ₂ x).2) := by
  rfl

/-- Lebesgue measure restricted to the dimensionless spatial domain `[0, 1]`. -/
@[nolint defsWithUnderscore]
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

/-- Canonical complete complex Hilbert space of square-integrable two-component fields on `[0, 1]`
endowed with the weighted inner product (`fte`) (`mcv-dual.tex`, lines 792–800). -/
@[nolint defsWithUnderscore]
abbrev MCVHilbert (τHat : ℝ) : Type :=
  WithLp 2
    (Lp ℂ 2 unitIntervalMeasure ×
     Lp ℂ 2 (ENNReal.ofReal τHat • unitIntervalMeasure))

/-- Maps a square-integrable two-component function on `[0, 1]` into `MCVHilbert τHat`. -/
@[nolint defsWithUnderscore]
noncomputable def toMCVHilbert (τHat : ℝ) (Ψ : ℝ → ℂ × ℂ)
    (h₁ : MemLp (fun x ↦ (Ψ x).1) 2 unitIntervalMeasure)
    (h₂ : MemLp (fun x ↦ (Ψ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure)) :
    MCVHilbert τHat :=
  WithLp.toLp 2 (h₁.toLp (fun x ↦ (Ψ x).1), h₂.toLp (fun x ↦ (Ψ x).2))

@[simp]
theorem toMCVHilbert_fst (τHat : ℝ) (Ψ : ℝ → ℂ × ℂ)
    (h₁ : MemLp (fun x ↦ (Ψ x).1) 2 unitIntervalMeasure)
    (h₂ : MemLp (fun x ↦ (Ψ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure)) :
    WithLp.fst (toMCVHilbert τHat Ψ h₁ h₂) = h₁.toLp (fun x ↦ (Ψ x).1) := by
  rfl

@[simp]
theorem toMCVHilbert_snd (τHat : ℝ) (Ψ : ℝ → ℂ × ℂ)
    (h₁ : MemLp (fun x ↦ (Ψ x).1) 2 unitIntervalMeasure)
    (h₂ : MemLp (fun x ↦ (Ψ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure)) :
    WithLp.snd (toMCVHilbert τHat Ψ h₁ h₂) = h₂.toLp (fun x ↦ (Ψ x).2) := by
  rfl

/-- Square-integrability of continuous two-component functions on `[0, 1]` with respect to both
component measures of `MCVHilbert τHat`. -/
theorem memLp_of_continuousOn (τHat : ℝ) {Ψ : ℝ → ℂ × ℂ} (hΨ : ContinuousOn Ψ (Icc 0 1)) :
    MemLp (fun x ↦ (Ψ x).1) 2 unitIntervalMeasure ∧
    MemLp (fun x ↦ (Ψ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure) := by
  have : IsFiniteMeasure unitIntervalMeasure := by
    dsimp [unitIntervalMeasure]
    infer_instance
  have : IsFiniteMeasure (ENNReal.ofReal τHat • unitIntervalMeasure) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top unitIntervalMeasure univ)
  have hc1 : ContinuousOn (fun x ↦ (Ψ x).1) (Icc 0 1) := continuous_fst.comp_continuousOn hΨ
  have hc2 : ContinuousOn (fun x ↦ (Ψ x).2) (Icc 0 1) := continuous_snd.comp_continuousOn hΨ
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  have hae1 : ∀ᵐ x ∂unitIntervalMeasure, ‖(Ψ x).1‖ ≤ C1 :=
    (ae_restrict_mem measurableSet_Icc).mono hC1
  have hae2 : ∀ᵐ x ∂(ENNReal.ofReal τHat • unitIntervalMeasure), ‖(Ψ x).2‖ ≤ C2 :=
    Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Icc).mono hC2) _
  have hm1 : AEStronglyMeasurable (fun x ↦ (Ψ x).1) unitIntervalMeasure :=
    hc1.aestronglyMeasurable measurableSet_Icc
  have hm2 : AEStronglyMeasurable (fun x ↦ (Ψ x).2)
      (ENNReal.ofReal τHat • unitIntervalMeasure) :=
    (hc2.aestronglyMeasurable measurableSet_Icc).smul_measure _
  exact ⟨MemLp.of_bound hm1 C1 hae1, MemLp.of_bound hm2 C2 hae2⟩

/-- Agreement between the canonical `InnerProductSpace ℂ` inner product on `MCVHilbert τHat` and
the weighted interval integral `mcvInner τHat` (`mcv-dual.tex`, eq. `fte`, lines 792–800). -/
theorem inner_toMCVHilbert_eq_mcvInner {τHat : ℝ} (hτ : 0 ≤ τHat) (Ψ₁ Ψ₂ : ℝ → ℂ × ℂ)
    (h₁₁ : MemLp (fun x ↦ (Ψ₁ x).1) 2 unitIntervalMeasure)
    (h₁₂ : MemLp (fun x ↦ (Ψ₁ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure))
    (h₂₁ : MemLp (fun x ↦ (Ψ₂ x).1) 2 unitIntervalMeasure)
    (h₂₂ : MemLp (fun x ↦ (Ψ₂ x).2) 2 (ENNReal.ofReal τHat • unitIntervalMeasure)) :
    ⟪toMCVHilbert τHat Ψ₁ h₁₁ h₁₂, toMCVHilbert τHat Ψ₂ h₂₁ h₂₂⟫_ℂ =
      mcvInner τHat Ψ₁ Ψ₂ := by
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, toMCVHilbert_fst, toMCVHilbert_snd]
  have hi1 : ⟪h₁₁.toLp (fun x ↦ (Ψ₁ x).1), h₂₁.toLp (fun x ↦ (Ψ₂ x).1)⟫_ℂ =
      ∫ x, star (Ψ₁ x).1 * (Ψ₂ x).1 ∂unitIntervalMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁₁.coeFn_toLp, h₂₁.coeFn_toLp] with x hx1 hx2
    simp [hx1, hx2, mul_comm]
  have hi2 : ⟪h₁₂.toLp (fun x ↦ (Ψ₁ x).2), h₂₂.toLp (fun x ↦ (Ψ₂ x).2)⟫_ℂ =
      (τHat : ℂ) * ∫ x, star (Ψ₁ x).2 * (Ψ₂ x).2 ∂unitIntervalMeasure := by
    rw [L2.inner_def]
    have hcongr : ∫ x, ⟪h₁₂.toLp (fun x ↦ (Ψ₁ x).2) x, h₂₂.toLp (fun x ↦ (Ψ₂ x).2) x⟫_ℂ
        ∂(ENNReal.ofReal τHat • unitIntervalMeasure) =
        ∫ x, star (Ψ₁ x).2 * (Ψ₂ x).2 ∂(ENNReal.ofReal τHat • unitIntervalMeasure) := by
      refine integral_congr_ae ?_
      filter_upwards [h₁₂.coeFn_toLp, h₂₂.coeFn_toLp] with x hx1 hx2
      simp [hx1, hx2, mul_comm]
    rw [hcongr, integral_smul_measure, ENNReal.toReal_ofReal hτ, Complex.real_smul]
  rw [hi1, hi2]
  have hint1 : Integrable (fun x ↦ star (Ψ₁ x).1 * (Ψ₂ x).1) unitIntervalMeasure := by
    have := L2.integrable_inner (𝕜 := ℂ)
      (h₁₁.toLp (fun x ↦ (Ψ₁ x).1)) (h₂₁.toLp (fun x ↦ (Ψ₂ x).1))
    refine this.congr ?_
    filter_upwards [h₁₁.coeFn_toLp, h₂₁.coeFn_toLp] with x hx1 hx2
    simp [hx1, hx2, mul_comm]
  have hint2 : Integrable (fun x ↦ (τHat : ℂ) * star (Ψ₁ x).2 * (Ψ₂ x).2)
      unitIntervalMeasure := by
    rcases eq_or_lt_of_le hτ with rfl | hτpos
    · simp
    · have hsmul : Integrable (fun x ↦ star (Ψ₁ x).2 * (Ψ₂ x).2)
          (ENNReal.ofReal τHat • unitIntervalMeasure) := by
        have := L2.integrable_inner (𝕜 := ℂ)
          (h₁₂.toLp (fun x ↦ (Ψ₁ x).2)) (h₂₂.toLp (fun x ↦ (Ψ₂ x).2))
        refine this.congr ?_
        filter_upwards [h₁₂.coeFn_toLp, h₂₂.coeFn_toLp] with x hx1 hx2
        simp [hx1, hx2, mul_comm]
      have hbase : Integrable (fun x ↦ star (Ψ₁ x).2 * (Ψ₂ x).2) unitIntervalMeasure :=
        (integrable_smul_measure (ENNReal.ofReal_pos.mpr hτpos).ne' ENNReal.ofReal_ne_top).mp hsmul
      simpa [mul_assoc] using hbase.const_mul (τHat : ℂ)
  have hadd : (∫ x, star (Ψ₁ x).1 * (Ψ₂ x).1 ∂unitIntervalMeasure) +
      (τHat : ℂ) * (∫ x, star (Ψ₁ x).2 * (Ψ₂ x).2 ∂unitIntervalMeasure) =
      ∫ x, (star (Ψ₁ x).1 * (Ψ₂ x).1 + (τHat : ℂ) * star (Ψ₁ x).2 * (Ψ₂ x).2)
        ∂unitIntervalMeasure := by
    have hmul : (τHat : ℂ) * (∫ x, star (Ψ₁ x).2 * (Ψ₂ x).2 ∂unitIntervalMeasure) =
        ∫ x, (τHat : ℂ) * star (Ψ₁ x).2 * (Ψ₂ x).2 ∂unitIntervalMeasure := by
      simpa [mul_assoc] using
        (integral_const_mul (τHat : ℂ) (fun x ↦ star (Ψ₁ x).2 * (Ψ₂ x).2)).symm
    rw [hmul, ← integral_add hint1 hint2]
  rw [hadd, mcvInner_def, intervalIntegral.integral_of_le zero_le_one]
  dsimp [unitIntervalMeasure]
  rw [integral_Icc_eq_integral_Ioc]

/-! ### Non-selfadjointness and non-skew-adjointness -/

private theorem hasDerivWithinAt_ofReal_Icc (x : ℝ) :
    HasDerivWithinAt (fun y : ℝ ↦ (y : ℂ)) 1 (Icc 0 1) x := by
  simpa using ((hasDerivAt_id x).ofReal_comp).hasDerivWithinAt

/-- Witness that the MCV operator `\mathcal{L}` on functions satisfying `RightBC Bi` is not
symmetric with respect to `mcvInner τHat` whenever `Bi > 0`
(`mcv-dual.tex`, Abstract line 368, Section I line 477, Subsection II.E line 1053). -/
theorem mcvOp_not_symmetric {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi) :
    ∃ Ψ₁ Ψ₂ : ℝ → ℂ × ℂ,
      DiffOnUnitInterval Ψ₁ ∧ ContinuousOn (mcvOp τHat Ψ₁) (Icc 0 1) ∧ RightBC Bi Ψ₁ ∧
      DiffOnUnitInterval Ψ₂ ∧ ContinuousOn (mcvOp τHat Ψ₂) (Icc 0 1) ∧ RightBC Bi Ψ₂ ∧
      mcvInner τHat Ψ₁ (mcvOp τHat Ψ₂) ≠ mcvInner τHat (mcvOp τHat Ψ₁) Ψ₂ := by
  have hd_const : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun _ : ℝ ↦ (1 : ℂ)) (Icc 0 1) x = 0 := fun x hx ↦
    (hasDerivWithinAt_const x (Icc 0 1) (1 : ℂ)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  have hd_id : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun y : ℝ ↦ (y : ℂ)) (Icc 0 1) x = 1 := fun x hx ↦
    (hasDerivWithinAt_ofReal_Icc x).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hd_bix : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun y : ℝ ↦ (Bi : ℂ) * (y : ℂ)) (Icc 0 1) x = (Bi : ℂ) := fun x hx ↦ by
    simpa using ((hasDerivWithinAt_ofReal_Icc x).const_mul (Bi : ℂ)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  refine ⟨fun x ↦ (1, (Bi : ℂ) * x), fun x ↦ (x, (Bi : ℂ) * x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨differentiableOn_const 1, ?_⟩
    exact (Complex.ofRealCLM.differentiable.differentiableOn).const_mul (Bi : ℂ)
  · refine ContinuousOn.congr (f := fun x : ℝ ↦
        (-(Bi : ℂ), -(1 / (τHat : ℂ)) * ((Bi : ℂ) * x))) (by fun_prop) fun x hx ↦ ?_
    ext <;> simp [mcvOp_fst, mcvOp_snd, hd_const x hx, hd_bix x hx]
  · simp [RightBC]
  · refine ⟨Complex.ofRealCLM.differentiable.differentiableOn, ?_⟩
    exact (Complex.ofRealCLM.differentiable.differentiableOn).const_mul (Bi : ℂ)
  · refine ContinuousOn.congr (f := fun x : ℝ ↦
        (-(Bi : ℂ), -(1 / (τHat : ℂ)) * 1 - (1 / (τHat : ℂ)) * ((Bi : ℂ) * x)))
      (by fun_prop) fun x hx ↦ ?_
    ext <;> simp [mcvOp_fst, mcvOp_snd, hd_id x hx, hd_bix x hx]
  · simp [RightBC]
  · have hτ0 : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have h1 : mcvInner τHat (fun x ↦ (1, (Bi : ℂ) * x))
        (mcvOp τHat (fun x ↦ (x, (Bi : ℂ) * x))) =
        ∫ x in (0 : ℝ)..1, (-(Bi : ℂ) - (Bi : ℂ) * x - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2) := by
      rw [mcvInner_def]
      refine intervalIntegral.integral_congr ?_
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp only [mcvOp_fst, mcvOp_snd, hd_id x hx, hd_bix x hx, star_one, one_mul, star_mul',
        RCLike.star_def, Complex.conj_ofReal]
      field_simp
      ring
    have h2 : mcvInner τHat (mcvOp τHat (fun x ↦ (1, (Bi : ℂ) * x)))
        (fun x ↦ (x, (Bi : ℂ) * x)) =
        ∫ x in (0 : ℝ)..1, (-(Bi : ℂ) * x - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2) := by
      rw [mcvInner_def]
      refine intervalIntegral.integral_congr ?_
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp only [mcvOp_fst, mcvOp_snd, hd_const x hx, hd_bix x hx, mul_zero, zero_sub, star_neg,
        star_mul', star_div₀, star_one, RCLike.star_def, Complex.conj_ofReal]
      field_simp
      ring
    rw [h1, h2]
    intro heq
    have hsub : (∫ x in (0 : ℝ)..1, (-(Bi : ℂ) - (Bi : ℂ) * x - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2)) -
        (∫ x in (0 : ℝ)..1, (-(Bi : ℂ) * x - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2)) =
        -(Bi : ℂ) := by
      have hiA : IntervalIntegrable
          (fun x : ℝ ↦ -(Bi : ℂ) - (Bi : ℂ) * x - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2)
          volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
      have hiB : IntervalIntegrable
          (fun x : ℝ ↦ -(Bi : ℂ) * x - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2)
          volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
      rw [← intervalIntegral.integral_sub hiA hiB]
      have hcongr : (fun x : ℝ ↦ (-(Bi : ℂ) - (Bi : ℂ) * x - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2) -
          (-(Bi : ℂ) * x - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2)) = fun _ ↦ -(Bi : ℂ) := by
        ext x; ring
      rw [hcongr]
      simp
    rw [heq, sub_self] at hsub
    exact Complex.ofReal_ne_zero.mpr hBi.ne' (neg_eq_zero.mp hsub.symm)

/-- Witness that the MCV operator `\mathcal{L}` on functions satisfying `RightBC Bi` is also not
skew-symmetric (`\langle Ψ, \mathcal{L} Ψ \rangle ≠ -\langle \mathcal{L} Ψ, Ψ \rangle`) for
`τHat > 0` and `Bi > 0` (`mcv-dual.tex`, Subsection II.E, line 1053). -/
theorem mcvOp_not_skewSymmetric {τHat Bi : ℝ} (hτ : 0 < τHat) (hBi : 0 < Bi) :
    ∃ Ψ : ℝ → ℂ × ℂ,
      DiffOnUnitInterval Ψ ∧ ContinuousOn (mcvOp τHat Ψ) (Icc 0 1) ∧ RightBC Bi Ψ ∧
      mcvInner τHat Ψ (mcvOp τHat Ψ) ≠ -mcvInner τHat (mcvOp τHat Ψ) Ψ := by
  have hd_const : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun _ : ℝ ↦ (1 : ℂ)) (Icc 0 1) x = 0 := fun x hx ↦
    (hasDerivWithinAt_const x (Icc 0 1) (1 : ℂ)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  have hd_bix : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun y : ℝ ↦ (Bi : ℂ) * (y : ℂ)) (Icc 0 1) x = (Bi : ℂ) := fun x hx ↦ by
    simpa using ((hasDerivWithinAt_ofReal_Icc x).const_mul (Bi : ℂ)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  refine ⟨fun x ↦ (1, (Bi : ℂ) * x), ?_, ?_, ?_, ?_⟩
  · refine ⟨differentiableOn_const 1, ?_⟩
    exact (Complex.ofRealCLM.differentiable.differentiableOn).const_mul (Bi : ℂ)
  · refine ContinuousOn.congr (f := fun x : ℝ ↦
        (-(Bi : ℂ), -(1 / (τHat : ℂ)) * ((Bi : ℂ) * x))) (by fun_prop) fun x hx ↦ ?_
    ext <;> simp [mcvOp_fst, mcvOp_snd, hd_const x hx, hd_bix x hx]
  · simp [RightBC]
  · have hτ0 : (τHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have heval : mcvInner τHat (fun x ↦ (1, (Bi : ℂ) * x))
        (mcvOp τHat (fun x ↦ (1, (Bi : ℂ) * x))) =
        ∫ x in (0 : ℝ)..1, ((-(Bi : ℂ) - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2) : ℂ) := by
      rw [mcvInner_def]
      refine intervalIntegral.integral_congr ?_
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp only [mcvOp_fst, mcvOp_snd, hd_const x hx, hd_bix x hx, star_one, one_mul, mul_zero,
        zero_sub, star_mul', RCLike.star_def, Complex.conj_ofReal]
      field_simp
      ring
    have heval2 : mcvInner τHat (mcvOp τHat (fun x ↦ (1, (Bi : ℂ) * x)))
        (fun x ↦ (1, (Bi : ℂ) * x)) =
        ∫ x in (0 : ℝ)..1, ((-(Bi : ℂ) - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2) : ℂ) := by
      rw [mcvInner_def]
      refine intervalIntegral.integral_congr ?_
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp only [mcvOp_fst, mcvOp_snd, hd_const x hx, hd_bix x hx, mul_zero, zero_sub, mul_one,
        star_neg, star_mul', star_div₀, star_one, RCLike.star_def, Complex.conj_ofReal]
      field_simp
      ring
    rw [heval, heval2]
    have hreal : (∫ x in (0 : ℝ)..1, ((-(Bi : ℂ) - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2) : ℂ)) =
        (((∫ x in (0 : ℝ)..1, (-Bi - Bi ^ 2 * x ^ 2)) : ℝ) : ℂ) := by
      have hcast : (fun x : ℝ ↦ ((-(Bi : ℂ) - (Bi : ℂ) ^ 2 * (x : ℂ) ^ 2) : ℂ)) =
          fun x : ℝ ↦ (((-Bi - Bi ^ 2 * x ^ 2 : ℝ)) : ℂ) := by
        ext x; push_cast; ring
      rw [hcast, intervalIntegral.integral_ofReal]
    rw [hreal]
    intro hcontra
    have hzero : (∫ x in (0 : ℝ)..1, (-Bi - Bi ^ 2 * x ^ 2)) = 0 := by
      have hc : (((∫ x in (0 : ℝ)..1, (-Bi - Bi ^ 2 * x ^ 2)) : ℝ) : ℂ) = 0 := by
        linear_combination hcontra / 2
      exact Complex.ofReal_eq_zero.mp hc
    have hle : ∫ x in (0 : ℝ)..1, (-Bi - Bi ^ 2 * x ^ 2) ≤ ∫ _ in (0 : ℝ)..1, (-Bi) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1) ?_
      intro x _; nlinarith [sq_nonneg (Bi * x)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle
    linarith

end Papers.arxiv_2608_13164

end
