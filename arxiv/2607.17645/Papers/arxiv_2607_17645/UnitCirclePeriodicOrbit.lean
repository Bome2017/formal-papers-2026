module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Bîrdac, Alexandru Fikl, Eva
   Kaslik, Raluca Mureșan, "Macroscopic Multistability and Bifurcations in Theta-Neuron
   Networks with Distributed Delays", arXiv:2607.17645, https://arxiv.org/abs/2607.17645.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RetardedEquation
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2607_17645.KernelExamples
public import Papers.arxiv_2607_17645.Model

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Periodic Orbit on the Invariant Unit Circle for the Dirac Delay Kernel

This module formalizes the existence of a nonconstant periodic solution on the invariant unit
circle `ρ = 1` of the reduced theta-neuron order-parameter system with discrete Dirac synaptic
delay `l_τ = δ_τ` (`τ ≥ 0`) in the parameter regime `κ < 0` and `η + 4 κ > 0`, proved under
standard Lean axioms:

* Invariance of the unit circle `ρ = 1` (`polarRhoRHS η κ 1 φ Ival = 0`) and reduction of the
  angular equation to the autonomous `2π`-periodic retarded phase equation
  `φ'(t) = unitCirclePhaseFunc η κ (φ t) (φ (t - τ))`.
* Global Lipschitz continuity of `unitCircleRetardedField` and uniform positive phase-speed
  bounds `0 < minPhaseSpeed η κ ≤ F(φ₁, φ₂) ≤ maxPhaseSpeed η`.
* Compactness and convexity of the history set `unitCircleHistorySet η κ τ ⊂ C([-τ, 0], ℝ)` via
  the Arzelà–Ascoli theorem.
* Existence, uniqueness, explicit bounds, and Lipschitz continuity of the `2π`-return time
  `unitCircleReturnTime` and Poincaré map `unitCirclePoincareMap`, yielding a fixed point by
  Schauder's fixed-point theorem.
* Quasi-periodic global extension of the fixed-point phase trajectory to `ℝ` and construction of
  the `T`-periodic unit-circle trajectory solving both `IsReducedPolarSol` and
  `IsReducedComplexSol`.

## Main declarations

* `Papers.arxiv_2607_17645.unitCirclePhaseFunc`,
  `Papers.arxiv_2607_17645.unitCircleRetardedField`,
  `Papers.arxiv_2607_17645.unitCircleLipschitzConst`,
  `Papers.arxiv_2607_17645.isRetardedLipschitz_unitCircleRetardedField`: reduced unit-circle
  phase vector field and history-Lipschitz bound.
* `Papers.arxiv_2607_17645.minPhaseSpeed`, `Papers.arxiv_2607_17645.maxPhaseSpeed`,
  `Papers.arxiv_2607_17645.unitCirclePhaseFunc_bounds`: uniform positive phase-speed bounds.
* `Papers.arxiv_2607_17645.unitCircleHistorySet`,
  `Papers.arxiv_2607_17645.convex_unitCircleHistorySet`,
  `Papers.arxiv_2607_17645.isCompact_unitCircleHistorySet`: compact convex history subset of
  `C([-τ, 0], ℝ)`.
* `Papers.arxiv_2607_17645.unitCircleSol`, `Papers.arxiv_2607_17645.unitCircleReturnTime`,
  `Papers.arxiv_2607_17645.unitCirclePoincareVal`,
  `Papers.arxiv_2607_17645.unitCirclePoincareMap`: forward phase solution, return time, and
  bundled continuous Poincaré self-map.
* `Papers.arxiv_2607_17645.exists_unitCircle_periodicPolarSol_dirac`,
  `Papers.arxiv_2607_17645.exists_unitCircle_periodicOrbit_dirac`: existence of a periodic
  unit-circle solution for the Dirac delay kernel.

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  Appendix B, Proposition B.1.

## Formalization Notes

None.
-/

public section

open Filter Function Metric MeasureTheory Set Topology
open scoped Complex NNReal

namespace Papers.arxiv_2607_17645

/-! ### Invariance of the unit circle and reduced retarded phase equation -/

/-- Right-hand side `F(φ₁, φ₂) = (η + κ (1 - cos φ₂)² - 1)(1 + cos φ₁) + 2` of the phase equation
on the invariant unit circle `ρ = 1` with discrete Dirac delay. -/
noncomputable def unitCirclePhaseFunc (η κ φ_cur φ_del : ℝ) : ℝ :=
  (η + κ * (1 - Real.cos φ_del) ^ 2 - 1) * (1 + Real.cos φ_cur) + 2

lemma unitCirclePhaseFunc_def (η κ : ℝ) :
    unitCirclePhaseFunc η κ =
      fun φ_cur φ_del ↦
        (η + κ * (1 - Real.cos φ_del) ^ 2 - 1) * (1 + Real.cos φ_cur) + 2 := by rfl

@[simp]
lemma unitCirclePhaseFunc_apply (η κ φ_cur φ_del : ℝ) :
    unitCirclePhaseFunc η κ φ_cur φ_del =
      (η + κ * (1 - Real.cos φ_del) ^ 2 - 1) * (1 + Real.cos φ_cur) + 2 := by rfl

/-- The radial vector field vanishes identically on the unit circle `ρ = 1`. -/
theorem polarRhoRHS_unitCircle (η κ φ Ival : ℝ) : polarRhoRHS η κ 1 φ Ival = 0 := by
  rw [polarRhoRHS_apply]; ring

/-- On the unit circle `ρ = 1`, the angular vector field with delayed current `(1 - cos φ_del)²`
reduces to `unitCirclePhaseFunc`. -/
theorem polarPhiRHS_unitCircle_sq (η κ φ φ_del : ℝ) :
    polarPhiRHS η κ 1 φ ((1 - Real.cos φ_del) ^ 2) = unitCirclePhaseFunc η κ φ φ_del := by
  rw [polarPhiRHS_apply, unitCirclePhaseFunc_apply]; ring

/-- On the unit circle `ρ = 1`, evaluating `polarPhiRHS` at `polarSynapticCurrent 1 φ_del` yields
`unitCirclePhaseFunc`. -/
theorem polarPhiRHS_unitCircle (η κ φ φ_del : ℝ) :
    polarPhiRHS η κ 1 φ (polarSynapticCurrent 1 φ_del) = unitCirclePhaseFunc η κ φ φ_del := by
  rw [polarSynapticCurrent_unitCircle, polarPhiRHS_unitCircle_sq]

/-- Periodicity of `unitCirclePhaseFunc` by `2π` in its instantaneous phase argument. -/
theorem unitCirclePhaseFunc_add_two_pi_left (η κ φ_cur φ_del : ℝ) :
    unitCirclePhaseFunc η κ (φ_cur + 2 * Real.pi) φ_del =
      unitCirclePhaseFunc η κ φ_cur φ_del := by
  simp [unitCirclePhaseFunc_apply, Real.cos_add_two_pi]

/-- Periodicity of `unitCirclePhaseFunc` by `2π` in its delayed phase argument. -/
theorem unitCirclePhaseFunc_add_two_pi_right (η κ φ_cur φ_del : ℝ) :
    unitCirclePhaseFunc η κ φ_cur (φ_del + 2 * Real.pi) =
      unitCirclePhaseFunc η κ φ_cur φ_del := by
  simp [unitCirclePhaseFunc_apply, Real.cos_add_two_pi]

/-- Periodicity of `unitCirclePhaseFunc` under integer multiples of `2π` in both arguments. -/
theorem unitCirclePhaseFunc_add_int_mul_two_pi (η κ φ_cur φ_del : ℝ) (k₁ k₂ : ℤ) :
    unitCirclePhaseFunc η κ (φ_cur + (k₁ : ℝ) * (2 * Real.pi))
        (φ_del + (k₂ : ℝ) * (2 * Real.pi)) =
      unitCirclePhaseFunc η κ φ_cur φ_del := by
  simp [unitCirclePhaseFunc_apply, Real.cos_add_int_mul_two_pi]

/-- Autonomous retarded functional `ψ ↦ F(ψ(0), ψ(-τ))` for the unit-circle Dirac-delay phase
equation. -/
noncomputable def unitCircleRetardedField (η κ τ : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  unitCirclePhaseFunc η κ (ψ 0) (ψ (-τ))

lemma unitCircleRetardedField_def (η κ τ : ℝ) :
    unitCircleRetardedField η κ τ = fun ψ ↦ unitCirclePhaseFunc η κ (ψ 0) (ψ (-τ)) := by rfl

@[simp]
lemma unitCircleRetardedField_apply (η κ τ : ℝ) (ψ : ℝ → ℝ) :
    unitCircleRetardedField η κ τ ψ = unitCirclePhaseFunc η κ (ψ 0) (ψ (-τ)) := by rfl

/-- Evaluating `unitCircleRetardedField` on `ODE.historySegment φ t` gives `F(φ(t), φ(t - τ))`. -/
theorem unitCircleRetardedField_historySegment (η κ τ : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    unitCircleRetardedField η κ τ (ODE.historySegment φ t) =
      unitCirclePhaseFunc η κ (φ t) (φ (t - τ)) := by
  rw [unitCircleRetardedField_apply, ODE.historySegment_apply, ODE.historySegment_apply,
    add_zero, sub_eq_add_neg]

/-- Explicit global Lipschitz constant `|η - 1| + 12 |κ|` for `unitCircleRetardedField`. -/
noncomputable def unitCircleLipschitzConst (η κ : ℝ) : ℝ :=
  |η - 1| + 12 * |κ|

lemma unitCircleLipschitzConst_def (η κ : ℝ) :
    unitCircleLipschitzConst η κ = |η - 1| + 12 * |κ| := by rfl

@[simp]
lemma unitCircleLipschitzConst_apply (η κ : ℝ) :
    unitCircleLipschitzConst η κ = |η - 1| + 12 * |κ| := by rfl

theorem unitCircleLipschitzConst_nonneg (η κ : ℝ) : 0 ≤ unitCircleLipschitzConst η κ := by
  rw [unitCircleLipschitzConst_apply]; positivity

/-- Global Lipschitz estimate for `unitCirclePhaseFunc` in both phase arguments. -/
theorem abs_unitCirclePhaseFunc_sub_le (η κ x₁ y₁ x₂ y₂ : ℝ) :
    |unitCirclePhaseFunc η κ x₁ y₁ - unitCirclePhaseFunc η κ x₂ y₂| ≤
      (|η - 1| + 4 * |κ|) * |x₁ - x₂| + 8 * |κ| * |y₁ - y₂| := by
  have hc₁ : -1 ≤ Real.cos y₁ ∧ Real.cos y₁ ≤ 1 := ⟨Real.neg_one_le_cos y₁, Real.cos_le_one y₁⟩
  have hc₂ : -1 ≤ Real.cos y₂ ∧ Real.cos y₂ ≤ 1 := ⟨Real.neg_one_le_cos y₂, Real.cos_le_one y₂⟩
  have hx₂ : -1 ≤ Real.cos x₂ ∧ Real.cos x₂ ≤ 1 := ⟨Real.neg_one_le_cos x₂, Real.cos_le_one x₂⟩
  have hsq₁ : (1 - Real.cos y₁) ^ 2 ≤ 4 := by nlinarith
  have h1x₂ : |1 + Real.cos x₂| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_y : |(1 - Real.cos y₁) + (1 - Real.cos y₂)| ≤ 4 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hg₁ : |η + κ * (1 - Real.cos y₁) ^ 2 - 1| ≤ |η - 1| + 4 * |κ| := by
    have hsplit : η + κ * (1 - Real.cos y₁) ^ 2 - 1 = (η - 1) + κ * (1 - Real.cos y₁) ^ 2 := by
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (1 - Real.cos y₁))]
    nlinarith [abs_nonneg κ]
  have hsq_diff : |(1 - Real.cos y₁) ^ 2 - (1 - Real.cos y₂) ^ 2| ≤ 4 * |y₁ - y₂| := by
    have hfac : (1 - Real.cos y₁) ^ 2 - (1 - Real.cos y₂) ^ 2 =
        ((1 - Real.cos y₁) + (1 - Real.cos y₂)) * (Real.cos y₂ - Real.cos y₁) := by ring
    rw [hfac, abs_mul, abs_sub_comm (Real.cos y₂) (Real.cos y₁)]
    exact (mul_le_mul_of_nonneg_right hsum_y (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le y₁ y₂) (by norm_num))
  have hdecomp : unitCirclePhaseFunc η κ x₁ y₁ - unitCirclePhaseFunc η κ x₂ y₂ =
      (η + κ * (1 - Real.cos y₁) ^ 2 - 1) * (Real.cos x₁ - Real.cos x₂) +
        κ * ((1 - Real.cos y₁) ^ 2 - (1 - Real.cos y₂) ^ 2) * (1 + Real.cos x₂) := by
    simp only [unitCirclePhaseFunc_apply]; ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have hterm1 := mul_le_mul hg₁ (Real.abs_cos_sub_cos_le x₁ x₂) (abs_nonneg _) (by positivity)
  have hterm2 := mul_le_mul (mul_le_mul_of_nonneg_left hsq_diff (abs_nonneg κ)) h1x₂
    (abs_nonneg _) (by positivity)
  linarith

/-- The retarded phase vector field `unitCircleRetardedField η κ τ` is history-Lipschitz on
`[-τ, 0]` with constant `unitCircleLipschitzConst η κ` for every `τ ≥ 0`. -/
theorem isRetardedLipschitz_unitCircleRetardedField (η κ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ODE.IsRetardedLipschitz (unitCircleRetardedField η κ τ) τ (unitCircleLipschitzConst η κ) := by
  rw [ODE.isRetardedLipschitz_iff]
  refine ⟨unitCircleLipschitzConst_nonneg η κ, fun ψ₁ ψ₂ hψ₁ hψ₂ ↦ ?_⟩
  have hsub : ContinuousOn (ψ₁ - ψ₂) (Icc (-τ) 0) := hψ₁.sub hψ₂
  have h0 : |ψ₁ 0 - ψ₂ 0| ≤ ODE.historySupNorm τ (ψ₁ - ψ₂) := by
    simpa [Real.norm_eq_abs] using
      ODE.norm_apply_le_historySupNorm hsub ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have hdel : |ψ₁ (-τ) - ψ₂ (-τ)| ≤ ODE.historySupNorm τ (ψ₁ - ψ₂) := by
    simpa [Real.norm_eq_abs] using
      ODE.norm_apply_le_historySupNorm hsub ⟨le_rfl, neg_nonpos.mpr hτ⟩
  rw [Real.norm_eq_abs, unitCircleRetardedField_apply, unitCircleRetardedField_apply,
    unitCircleLipschitzConst_apply]
  have hlip := abs_unitCirclePhaseFunc_sub_le η κ (ψ₁ 0) (ψ₁ (-τ)) (ψ₂ 0) (ψ₂ (-τ))
  nlinarith [abs_nonneg (η - 1), abs_nonneg κ]

/-! ### Uniform positive phase-speed bounds -/

/-- Uniform lower phase-speed bound `m = 2 min(1, η + 4 κ)` on the unit circle. -/
noncomputable def minPhaseSpeed (η κ : ℝ) : ℝ :=
  2 * min 1 (η + 4 * κ)

lemma minPhaseSpeed_def (η κ : ℝ) : minPhaseSpeed η κ = 2 * min 1 (η + 4 * κ) := by rfl

@[simp]
lemma minPhaseSpeed_apply (η κ : ℝ) : minPhaseSpeed η κ = 2 * min 1 (η + 4 * κ) := by rfl

/-- Uniform upper phase-speed bound `M = 2 max(1, η)` on the unit circle. -/
noncomputable def maxPhaseSpeed (η : ℝ) : ℝ :=
  2 * max 1 η

lemma maxPhaseSpeed_def (η : ℝ) : maxPhaseSpeed η = 2 * max 1 η := by rfl

@[simp]
lemma maxPhaseSpeed_apply (η : ℝ) : maxPhaseSpeed η = 2 * max 1 η := by rfl

/-- Positivity of `minPhaseSpeed η κ` when `η + 4 κ > 0`. -/
theorem minPhaseSpeed_pos {η κ : ℝ} (hηκ : 0 < η + 4 * κ) : 0 < minPhaseSpeed η κ := by
  rw [minPhaseSpeed_apply]
  linarith [lt_min zero_lt_one hηκ]

/-- Strict positivity of `maxPhaseSpeed η` for all `η ∈ ℝ`. -/
theorem maxPhaseSpeed_pos (η : ℝ) : 0 < maxPhaseSpeed η := by
  rw [maxPhaseSpeed_apply]
  linarith [le_max_left 1 η]

/-- Ordering `minPhaseSpeed η κ ≤ maxPhaseSpeed η`. -/
theorem minPhaseSpeed_le_maxPhaseSpeed (η κ : ℝ) : minPhaseSpeed η κ ≤ maxPhaseSpeed η := by
  rw [minPhaseSpeed_apply, maxPhaseSpeed_apply]
  linarith [min_le_left 1 (η + 4 * κ), le_max_left 1 η]

/-- Uniform phase-speed bounds `minPhaseSpeed η κ ≤ F(φ₁, φ₂) ≤ maxPhaseSpeed η` for `κ < 0`. -/
theorem unitCirclePhaseFunc_bounds (η : ℝ) {κ : ℝ} (hκ : κ < 0) (φ₁ φ₂ : ℝ) :
    minPhaseSpeed η κ ≤ unitCirclePhaseFunc η κ φ₁ φ₂ ∧
      unitCirclePhaseFunc η κ φ₁ φ₂ ≤ maxPhaseSpeed η := by
  rw [unitCirclePhaseFunc_apply, minPhaseSpeed_apply, maxPhaseSpeed_apply]
  have hv0 : 0 ≤ 1 + Real.cos φ₁ := by linarith [Real.neg_one_le_cos φ₁]
  have hv2 : 1 + Real.cos φ₁ ≤ 2 := by linarith [Real.cos_le_one φ₁]
  have hu0 : 0 ≤ (1 - Real.cos φ₂) ^ 2 := sq_nonneg _
  have hu4 : (1 - Real.cos φ₂) ^ 2 ≤ 4 := by
    nlinarith [Real.neg_one_le_cos φ₂, Real.cos_le_one φ₂]
  have hc_le : min 1 (η + 4 * κ) - 1 ≤ 0 := by linarith [min_le_left 1 (η + 4 * κ)]
  have hc_lo : min 1 (η + 4 * κ) - 1 ≤ η + κ * (1 - Real.cos φ₂) ^ 2 - 1 := by
    nlinarith [min_le_right 1 (η + 4 * κ)]
  have hC_ge : 0 ≤ max 1 η - 1 := by linarith [le_max_left 1 η]
  have hC_hi : η + κ * (1 - Real.cos φ₂) ^ 2 - 1 ≤ max 1 η - 1 := by
    nlinarith [le_max_right 1 η]
  constructor <;> nlinarith

/-- Mean-value phase increment bounds on `[0, ∞)` for any global retarded solution of
`unitCircleRetardedField`. -/
theorem unitCircleRetardedSol_increment_bounds {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    {φ₀ φ : ℝ → ℝ} (hφ : ODE.IsGlobalRetardedSol τ (unitCircleRetardedField η κ τ) φ₀ φ)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    minPhaseSpeed η κ * (t₂ - t₁) ≤ φ t₂ - φ t₁ ∧
      φ t₂ - φ t₁ ≤ maxPhaseSpeed η * (t₂ - t₁) := by
  rcases ht₁₂.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn φ (Icc t₁ t₂) :=
      hφ.continuousOn.mono fun s hs ↦ mem_Ici.mpr (by linarith [hs.1, neg_nonpos.mpr hτ])
    let f' : ℝ → ℝ := fun s ↦ unitCircleRetardedField η κ τ (ODE.historySegment φ s)
    have hderiv : ∀ s ∈ Ioo t₁ t₂, HasDerivAt φ (f' s) s := fun s hs ↦
      hφ.hasDerivAt (lt_of_le_of_lt ht₁ hs.1)
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope φ f' hlt hcont hderiv
    have hfc : f' c = unitCirclePhaseFunc η κ (φ c) (φ (c - τ)) :=
      unitCircleRetardedField_historySegment η κ τ φ c
    have hbds := unitCirclePhaseFunc_bounds η hκ (φ c) (φ (c - τ))
    rw [← hfc, hc] at hbds
    have hpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    exact ⟨(le_div_iff₀ hpos).mp hbds.1, (div_le_iff₀ hpos).mp hbds.2⟩

/-! ### History subset `X ⊂ C([-τ, 0], ℝ)` and Arzelà–Ascoli compactness -/

/-- Subset `X ⊂ C([-τ, 0], ℝ)` of normalized continuous histories `ψ` with `ψ(0) = 0` and slope
bounded between `minPhaseSpeed η κ` and `maxPhaseSpeed η`. -/
def unitCircleHistorySet (η κ τ : ℝ) : Set C(Icc (-τ) 0, ℝ) :=
  {ψ | (∀ h0 : (0 : ℝ) ∈ Icc (-τ) 0, ψ ⟨0, h0⟩ = 0) ∧
    ∀ θ₁ θ₂ : Icc (-τ) 0, (θ₁ : ℝ) ≤ θ₂ →
      minPhaseSpeed η κ * ((θ₂ : ℝ) - θ₁) ≤ ψ θ₂ - ψ θ₁ ∧
        ψ θ₂ - ψ θ₁ ≤ maxPhaseSpeed η * ((θ₂ : ℝ) - θ₁)}

lemma unitCircleHistorySet_def (η κ τ : ℝ) :
    unitCircleHistorySet η κ τ =
      {ψ | (∀ h0 : (0 : ℝ) ∈ Icc (-τ) 0, ψ ⟨0, h0⟩ = 0) ∧
        ∀ θ₁ θ₂ : Icc (-τ) 0, (θ₁ : ℝ) ≤ θ₂ →
          minPhaseSpeed η κ * ((θ₂ : ℝ) - θ₁) ≤ ψ θ₂ - ψ θ₁ ∧
            ψ θ₂ - ψ θ₁ ≤ maxPhaseSpeed η * ((θ₂ : ℝ) - θ₁)} := by rfl

@[simp]
theorem mem_unitCircleHistorySet_iff {η κ τ : ℝ} (hτ : 0 ≤ τ) {ψ : C(Icc (-τ) 0, ℝ)} :
    ψ ∈ unitCircleHistorySet η κ τ ↔
      ψ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ = 0 ∧
        ∀ θ₁ θ₂ : Icc (-τ) 0, (θ₁ : ℝ) ≤ θ₂ →
          minPhaseSpeed η κ * ((θ₂ : ℝ) - θ₁) ≤ ψ θ₂ - ψ θ₁ ∧
            ψ θ₂ - ψ θ₁ ≤ maxPhaseSpeed η * ((θ₂ : ℝ) - θ₁) := by
  have h0 : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ, le_rfl⟩
  simp [unitCircleHistorySet, h0]

/-- Nonemptiness of `unitCircleHistorySet η κ τ`. -/
theorem nonempty_unitCircleHistorySet (η κ τ : ℝ) :
    (unitCircleHistorySet η κ τ).Nonempty := by
  refine ⟨⟨fun θ ↦ minPhaseSpeed η κ * (θ : ℝ), by fun_prop⟩, fun _ ↦ by simp, fun θ₁ θ₂ hθ ↦ ?_⟩
  have hmM : minPhaseSpeed η κ ≤ maxPhaseSpeed η := minPhaseSpeed_le_maxPhaseSpeed η κ
  have hsub : 0 ≤ (θ₂ : ℝ) - θ₁ := sub_nonneg.mpr hθ
  dsimp only [ContinuousMap.coe_mk]
  exact ⟨by linarith, by nlinarith⟩

/-- Convexity of `unitCircleHistorySet η κ τ` in `C([-τ, 0], ℝ)`. -/
theorem convex_unitCircleHistorySet (η κ τ : ℝ) :
    Convex ℝ (unitCircleHistorySet η κ τ) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab
  refine ⟨fun h0 ↦ by simp [hψ₁.1 h0, hψ₂.1 h0], fun θ₁ θ₂ hθ ↦ ?_⟩
  have h₁ := hψ₁.2 θ₁ θ₂ hθ
  have h₂ := hψ₂.2 θ₁ θ₂ hθ
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have hlo := add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha) (mul_le_mul_of_nonneg_left h₂.1 hb)
  have hhi := add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
  have hsum_lo : a * (minPhaseSpeed η κ * ((θ₂ : ℝ) - θ₁)) +
      b * (minPhaseSpeed η κ * ((θ₂ : ℝ) - θ₁)) =
      minPhaseSpeed η κ * ((θ₂ : ℝ) - θ₁) := by
    linear_combination minPhaseSpeed η κ * ((θ₂ : ℝ) - θ₁) * hab
  have hsum_hi : a * (maxPhaseSpeed η * ((θ₂ : ℝ) - θ₁)) +
      b * (maxPhaseSpeed η * ((θ₂ : ℝ) - θ₁)) =
      maxPhaseSpeed η * ((θ₂ : ℝ) - θ₁) := by
    linear_combination maxPhaseSpeed η * ((θ₂ : ℝ) - θ₁) * hab
  exact ⟨by linarith, by linarith⟩

/-- Closedness of `unitCircleHistorySet η κ τ` in `C([-τ, 0], ℝ)`. -/
theorem isClosed_unitCircleHistorySet (η κ τ : ℝ) :
    IsClosed (unitCircleHistorySet η κ τ) := by
  have heq : unitCircleHistorySet η κ τ =
      (⋂ h0 : (0 : ℝ) ∈ Icc (-τ) 0, {ψ : C(Icc (-τ) 0, ℝ) | ψ ⟨0, h0⟩ = 0}) ∩
      (⋂ (θ₁ : Icc (-τ) 0) (θ₂ : Icc (-τ) 0) (_ : (θ₁ : ℝ) ≤ θ₂),
        {ψ : C(Icc (-τ) 0, ℝ) | minPhaseSpeed η κ * ((θ₂ : ℝ) - θ₁) ≤ ψ θ₂ - ψ θ₁} ∩
        {ψ : C(Icc (-τ) 0, ℝ) | ψ θ₂ - ψ θ₁ ≤ maxPhaseSpeed η * ((θ₂ : ℝ) - θ₁)}) := by
    ext ψ
    simp only [unitCircleHistorySet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [heq]
  refine IsClosed.inter
    (isClosed_iInter fun h0 ↦
      isClosed_eq (continuous_eval_const (⟨0, h0⟩ : Icc (-τ) 0)) continuous_const) ?_
  refine isClosed_iInter fun θ₁ ↦ isClosed_iInter fun θ₂ ↦ isClosed_iInter fun _ ↦ ?_
  exact IsClosed.inter
    (isClosed_le continuous_const ((continuous_eval_const θ₂).sub (continuous_eval_const θ₁)))
    (isClosed_le ((continuous_eval_const θ₂).sub (continuous_eval_const θ₁)) continuous_const)

/-- Pointwise range bound `ψ(θ) ∈ [-M τ, 0]` for every `ψ ∈ unitCircleHistorySet η κ τ`. -/
theorem apply_mem_Icc_of_mem_unitCircleHistorySet {η κ τ : ℝ} (hτ : 0 ≤ τ)
    (hηκ : 0 < η + 4 * κ) {ψ : C(Icc (-τ) 0, ℝ)} (hψ : ψ ∈ unitCircleHistorySet η κ τ)
    (θ : Icc (-τ) 0) :
    ψ θ ∈ Icc (-maxPhaseSpeed η * τ) 0 := by
  obtain ⟨h0val, hslope⟩ := (mem_unitCircleHistorySet_iff hτ).mp hψ
  let z0 : Icc (-τ) 0 := ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
  have hb := hslope θ z0 θ.2.2
  change minPhaseSpeed η κ * (0 - (θ : ℝ)) ≤ ψ z0 - ψ θ ∧
    ψ z0 - ψ θ ≤ maxPhaseSpeed η * (0 - (θ : ℝ)) at hb
  rw [h0val] at hb
  have hm : 0 < minPhaseSpeed η κ := minPhaseSpeed_pos hηκ
  have hM : 0 < maxPhaseSpeed η := maxPhaseSpeed_pos η
  exact ⟨by nlinarith [θ.2.1, θ.2.2], by nlinarith [θ.2.1, θ.2.2]⟩

/-- Uniform Lipschitz regularity of every `ψ ∈ unitCircleHistorySet η κ τ` with constant
`maxPhaseSpeed η`. -/
theorem lipschitzWith_of_mem_unitCircleHistorySet {η κ τ : ℝ} (hηκ : 0 < η + 4 * κ)
    {ψ : C(Icc (-τ) 0, ℝ)} (hψ : ψ ∈ unitCircleHistorySet η κ τ) :
    LipschitzWith ⟨maxPhaseSpeed η, (maxPhaseSpeed_pos η).le⟩ ψ := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  have hm : 0 < minPhaseSpeed η κ := minPhaseSpeed_pos hηκ
  change dist (ψ θ₁) (ψ θ₂) ≤ maxPhaseSpeed η * dist θ₁ θ₂
  rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases le_total (θ₁ : ℝ) θ₂ with hle | hle
  · have hb := hψ.2 θ₁ θ₂ hle
    rw [abs_sub_comm (ψ θ₁) (ψ θ₂), abs_of_nonneg (by nlinarith [sub_nonneg.mpr hle]),
      abs_sub_comm (θ₁ : ℝ) θ₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hb.2
  · have hb := hψ.2 θ₂ θ₁ hle
    rw [abs_of_nonneg (by nlinarith [sub_nonneg.mpr hle]), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hb.2

/-- Norm boundedness of `unitCircleHistorySet η κ τ` in `C([-τ, 0], ℝ)`. -/
theorem isBounded_unitCircleHistorySet {η κ τ : ℝ} (hτ : 0 ≤ τ) (hηκ : 0 < η + 4 * κ) :
    Bornology.IsBounded (unitCircleHistorySet η κ τ) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨maxPhaseSpeed η * τ, fun ψ hψ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hMτ : 0 ≤ maxPhaseSpeed η * τ := mul_nonneg (maxPhaseSpeed_pos η).le hτ
  refine (ContinuousMap.norm_le ψ hMτ).mpr fun θ ↦ ?_
  have hmem := apply_mem_Icc_of_mem_unitCircleHistorySet hτ hηκ hψ θ
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2, hMτ]⟩

/-- Equicontinuity of `unitCircleHistorySet η κ τ`. -/
theorem equicontinuous_unitCircleHistorySet {η κ τ : ℝ} (hηκ : 0 < η + 4 * κ) :
    Equicontinuous (fun ψ : unitCircleHistorySet η κ τ ↦ ⇑(ψ : C(Icc (-τ) 0, ℝ))) := by
  intro θ₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have hM : 0 < maxPhaseSpeed η := maxPhaseSpeed_pos η
  refine ⟨ε / maxPhaseSpeed η, div_pos hε hM, fun θ hθ ψ ↦ ?_⟩
  have hlip := (lipschitzWith_of_mem_unitCircleHistorySet hηκ ψ.2).dist_le_mul θ₀ θ
  change dist (ψ.1 θ₀) (ψ.1 θ) ≤ maxPhaseSpeed η * dist θ₀ θ at hlip
  rw [dist_comm θ θ₀] at hθ
  exact hlip.trans_lt ((lt_div_iff₀' hM).mp hθ)

/-- Compactness of `unitCircleHistorySet η κ τ` in `C([-τ, 0], ℝ)` by Arzelà–Ascoli. -/
theorem isCompact_unitCircleHistorySet {η κ τ : ℝ} (hτ : 0 ≤ τ) (hηκ : 0 < η + 4 * κ) :
    IsCompact (unitCircleHistorySet η κ τ) := by
  have hpt : ∀ θ : Icc (-τ) 0, ∃ Q : Set ℝ, IsCompact Q ∧
      ∀ ψ : unitCircleHistorySet η κ τ, (ψ : C(Icc (-τ) 0, ℝ)) θ ∈ Q := fun θ ↦
    ⟨Icc (-maxPhaseSpeed η * τ) 0, isCompact_Icc,
      fun ψ ↦ apply_mem_Icc_of_mem_unitCircleHistorySet hτ hηκ ψ.2 θ⟩
  have hcl := ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (equicontinuous_unitCircleHistorySet hηκ) hpt
  rw [Subtype.range_coe] at hcl
  exact hcl.of_isClosed_subset (isClosed_unitCircleHistorySet η κ τ) subset_closure

/-! ### Forward phase solution, return time, Poincaré map, and Schauder fixed point -/

/-- Existence of a global retarded solution on `[-τ, ∞)` for any continuous history
`ψ ∈ C([-τ, 0], ℝ)`. -/
theorem exists_unitCircleSol (η κ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (ψ : C(Icc (-τ) 0, ℝ)) :
    ∃ φ : ℝ → ℝ,
      ODE.IsGlobalRetardedSol τ (unitCircleRetardedField η κ τ)
        (fun t ↦ ψ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) t)) φ :=
  ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz hτ
    (isRetardedLipschitz_unitCircleRetardedField η κ hτ)
    (ψ.continuous.comp continuous_projIcc).continuousOn

/-- Canonical forward solution `φ(·; ψ)` of the reduced unit-circle retarded phase equation on
`[-τ, ∞)` with initial history `ψ ∈ C([-τ, 0], ℝ)`. -/
noncomputable def unitCircleSol (η κ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (ψ : C(Icc (-τ) 0, ℝ)) : ℝ → ℝ :=
  (exists_unitCircleSol η κ hτ ψ).choose

theorem unitCircleSol_spec (η κ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (ψ : C(Icc (-τ) 0, ℝ)) :
    ODE.IsGlobalRetardedSol τ (unitCircleRetardedField η κ τ)
      (fun t ↦ ψ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) t)) (unitCircleSol η κ hτ ψ) :=
  (exists_unitCircleSol η κ hτ ψ).choose_spec

/-- On `[-τ, 0]`, `unitCircleSol η κ hτ ψ` coincides with `ψ`. -/
@[simp]
theorem unitCircleSol_apply_coe (η κ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (ψ : C(Icc (-τ) 0, ℝ))
    (θ : Icc (-τ) 0) :
    unitCircleSol η κ hτ ψ θ = ψ θ := by
  simpa [projIcc_of_mem (neg_nonpos.mpr hτ) θ.2] using (unitCircleSol_spec η κ hτ ψ).eqOn θ.2

theorem unitCircleSol_apply_of_mem_Icc (η κ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (ψ : C(Icc (-τ) 0, ℝ))
    {θ : ℝ} (hθ : θ ∈ Icc (-τ) 0) :
    unitCircleSol η κ hτ ψ θ = ψ ⟨θ, hθ⟩ :=
  unitCircleSol_apply_coe η κ hτ ψ ⟨θ, hθ⟩

theorem unitCircleSol_apply_zero {η κ τ : ℝ} (hτ : 0 ≤ τ) {ψ : C(Icc (-τ) 0, ℝ)}
    (hψ : ψ ∈ unitCircleHistorySet η κ τ) :
    unitCircleSol η κ hτ ψ 0 = 0 := by
  rw [unitCircleSol_apply_of_mem_Icc η κ hτ ψ ⟨neg_nonpos.mpr hτ, le_rfl⟩]
  exact ((mem_unitCircleHistorySet_iff hτ).mp hψ).1

/-- Any global retarded solution of `unitCircleRetardedField` agreeing with `ψ` on `[-τ, 0]`
coincides with `unitCircleSol η κ hτ ψ` on `[-τ, ∞)`. -/
theorem eqOn_unitCircleSol_of_isGlobalRetardedSol (η κ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (ψ : C(Icc (-τ) 0, ℝ)) {φ₀ φ : ℝ → ℝ}
    (hφ : ODE.IsGlobalRetardedSol τ (unitCircleRetardedField η κ τ) φ₀ φ)
    (hinit : ∀ θ : Icc (-τ) 0, φ₀ θ = ψ θ) :
    EqOn φ (unitCircleSol η κ hτ ψ) (Ici (-τ)) :=
  ODE.eqOn_of_isGlobalRetardedSol hτ (isRetardedLipschitz_unitCircleRetardedField η κ hτ) hφ
    (unitCircleSol_spec η κ hτ ψ) fun θ hθ ↦ by
      simpa [projIcc_of_mem (neg_nonpos.mpr hτ) hθ] using hinit ⟨θ, hθ⟩

/-- Uniform slope bounds `m (s₂ - s₁) ≤ φ(s₂) - φ(s₁) ≤ M (s₂ - s₁)` on the entire half-line
`[-τ, ∞)` for `ψ ∈ unitCircleHistorySet η κ τ`, gluing `[-τ, 0]` and `[0, ∞)` at `0`. -/
theorem unitCircleSol_slope_bounds_Ici {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    {ψ : C(Icc (-τ) 0, ℝ)} (hψ : ψ ∈ unitCircleHistorySet η κ τ)
    {s₁ s₂ : ℝ} (hs₁ : -τ ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    minPhaseSpeed η κ * (s₂ - s₁) ≤
        unitCircleSol η κ hτ ψ s₂ - unitCircleSol η κ hτ ψ s₁ ∧
      unitCircleSol η κ hτ ψ s₂ - unitCircleSol η κ hτ ψ s₁ ≤
        maxPhaseSpeed η * (s₂ - s₁) := by
  rcases le_or_gt s₂ 0 with hs₂0 | hs₂pos
  · have hmem₁ : s₁ ∈ Icc (-τ) 0 := ⟨hs₁, hs₁₂.trans hs₂0⟩
    have hmem₂ : s₂ ∈ Icc (-τ) 0 := ⟨hs₁.trans hs₁₂, hs₂0⟩
    rw [unitCircleSol_apply_of_mem_Icc η κ hτ ψ hmem₁,
      unitCircleSol_apply_of_mem_Icc η κ hτ ψ hmem₂]
    exact hψ.2 ⟨s₁, hmem₁⟩ ⟨s₂, hmem₂⟩ hs₁₂
  · rcases le_or_gt 0 s₁ with hs₁0 | hs₁neg
    · exact unitCircleRetardedSol_increment_bounds hτ hκ (unitCircleSol_spec η κ hτ ψ) hs₁0 hs₁₂
    · have hmem₁ : s₁ ∈ Icc (-τ) 0 := ⟨hs₁, hs₁neg.le⟩
      have hmem0 : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ, le_rfl⟩
      have hleft : minPhaseSpeed η κ * (0 - s₁) ≤
            unitCircleSol η κ hτ ψ 0 - unitCircleSol η κ hτ ψ s₁ ∧
          unitCircleSol η κ hτ ψ 0 - unitCircleSol η κ hτ ψ s₁ ≤
            maxPhaseSpeed η * (0 - s₁) := by
        rw [unitCircleSol_apply_of_mem_Icc η κ hτ ψ hmem₁,
          unitCircleSol_apply_of_mem_Icc η κ hτ ψ hmem0]
        exact hψ.2 ⟨s₁, hmem₁⟩ ⟨0, hmem0⟩ hs₁neg.le
      have hright := unitCircleRetardedSol_increment_bounds hτ hκ
        (unitCircleSol_spec η κ hτ ψ) le_rfl hs₂pos.le
      exact ⟨by linarith, by linarith⟩

/-- Two-sided bi-Lipschitz distance bounds for `unitCircleSol` on `[-τ, ∞)`. -/
theorem unitCircleSol_abs_sub_bounds_Ici {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) {ψ : C(Icc (-τ) 0, ℝ)} (hψ : ψ ∈ unitCircleHistorySet η κ τ)
    {s₁ s₂ : ℝ} (hs₁ : -τ ≤ s₁) (hs₂ : -τ ≤ s₂) :
    minPhaseSpeed η κ * |s₁ - s₂| ≤
        |unitCircleSol η κ hτ ψ s₁ - unitCircleSol η κ hτ ψ s₂| ∧
      |unitCircleSol η κ hτ ψ s₁ - unitCircleSol η κ hτ ψ s₂| ≤
        maxPhaseSpeed η * |s₁ - s₂| := by
  have hm : 0 < minPhaseSpeed η κ := minPhaseSpeed_pos hηκ
  rcases le_total s₁ s₂ with hle | hle
  · have hb := unitCircleSol_slope_bounds_Ici hτ hκ hψ hs₁ hle
    rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hle),
      abs_sub_comm (unitCircleSol η κ hτ ψ s₁), abs_of_nonneg (by nlinarith [sub_nonneg.mpr hle])]
    exact hb
  · have hb := unitCircleSol_slope_bounds_Ici hτ hκ hψ hs₂ hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by nlinarith [sub_nonneg.mpr hle])]
    exact hb

/-- Strict monotonicity of `unitCircleSol η κ hτ ψ` on `[-τ, ∞)`. -/
theorem strictMonoOn_unitCircleSol {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0) (hηκ : 0 < η + 4 * κ)
    {ψ : C(Icc (-τ) 0, ℝ)} (hψ : ψ ∈ unitCircleHistorySet η κ τ) :
    StrictMonoOn (unitCircleSol η κ hτ ψ) (Ici (-τ)) := by
  intro s₁ hs₁ s₂ _ hlt
  have hb := unitCircleSol_slope_bounds_Ici hτ hκ hψ hs₁ hlt.le
  linarith [mul_pos (minPhaseSpeed_pos hηκ) (sub_pos.mpr hlt)]

/-- Uniform Grönwall continuous-dependence bound on `[-τ, T]` (`T ≥ 0`) with respect to initial
histories in `C([-τ, 0], ℝ)`. -/
theorem abs_unitCircleSol_sub_le (η κ : ℝ) {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (ψ₁ ψ₂ : C(Icc (-τ) 0, ℝ)) {s : ℝ} (hs : s ∈ Icc (-τ) T) :
    |unitCircleSol η κ hτ ψ₁ s - unitCircleSol η κ hτ ψ₂ s| ≤
      Real.exp (unitCircleLipschitzConst η κ * T) * ‖ψ₁ - ψ₂‖ := by
  have hL : 0 ≤ unitCircleLipschitzConst η κ := unitCircleLipschitzConst_nonneg η κ
  rcases le_or_gt s 0 with hs0 | hspos
  · have hmem : s ∈ Icc (-τ) 0 := ⟨hs.1, hs0⟩
    rw [unitCircleSol_apply_of_mem_Icc η κ hτ ψ₁ hmem,
      unitCircleSol_apply_of_mem_Icc η κ hτ ψ₂ hmem]
    have hpt : |ψ₁ ⟨s, hmem⟩ - ψ₂ ⟨s, hmem⟩| ≤ ‖ψ₁ - ψ₂‖ := by
      simpa [Real.norm_eq_abs] using (ψ₁ - ψ₂).norm_coe_le_norm ⟨s, hmem⟩
    nlinarith [Real.one_le_exp (mul_nonneg hL hT), norm_nonneg (ψ₁ - ψ₂)]
  · have hgr := ODE.norm_sub_le_of_isGlobalRetardedSol hτ
      (isRetardedLipschitz_unitCircleRetardedField η κ hτ)
      (unitCircleSol_spec η κ hτ ψ₁) (unitCircleSol_spec η κ hτ ψ₂) hspos.le
    have hnorm : ODE.historySupNorm τ
        ((fun t ↦ ψ₁ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) t)) -
          (fun t ↦ ψ₂ (projIcc (-τ) 0 (neg_nonpos.mpr hτ) t))) = ‖ψ₁ - ψ₂‖ := by
      simpa [Pi.sub_def] using ODE.historySupNorm_projIcc_eq_norm hτ (ψ₁ - ψ₂)
    rw [Real.norm_eq_abs, hnorm] at hgr
    have hexp_mono := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL)
    exact (hgr.trans (mul_le_mul_of_nonneg_left hexp_mono (norm_nonneg _))).trans_eq
      (mul_comm _ _)

/-- Existence and uniqueness of a positive `2π`-return time `T(ψ) > 0` for any
`ψ ∈ unitCircleHistorySet η κ τ`. -/
theorem existsUnique_unitCircleReturnTime {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) {ψ : C(Icc (-τ) 0, ℝ)} (hψ : ψ ∈ unitCircleHistorySet η κ τ) :
    ∃! T : ℝ, 0 < T ∧ unitCircleSol η κ hτ ψ T = 2 * Real.pi := by
  let φ := unitCircleSol η κ hτ ψ
  have hm : 0 < minPhaseSpeed η κ := minPhaseSpeed_pos hηκ
  let Tmax : ℝ := 2 * Real.pi / minPhaseSpeed η κ
  have hTmax_pos : 0 < Tmax := div_pos (by positivity) hm
  have hφ0 : φ 0 = 0 := unitCircleSol_apply_zero hτ hψ
  have hφTmax : 2 * Real.pi ≤ φ Tmax := by
    have hb := (unitCircleSol_slope_bounds_Ici hτ hκ hψ (neg_nonpos.mpr hτ) hTmax_pos.le).1
    have hmul : minPhaseSpeed η κ * (Tmax - 0) = 2 * Real.pi := by
      dsimp only [Tmax]; field_simp [hm.ne']; ring
    linarith
  have hcont : ContinuousOn φ (Icc 0 Tmax) :=
    (unitCircleSol_spec η κ hτ ψ).continuousOn.mono
      fun s hs ↦ mem_Ici.mpr (by linarith [hs.1, neg_nonpos.mpr hτ])
  obtain ⟨T, hTIcc, hφT⟩ := intermediate_value_Icc hTmax_pos.le hcont
    (by rw [hφ0]; exact ⟨by positivity, hφTmax⟩)
  have hTpos : 0 < T := hTIcc.1.lt_of_ne' fun h0 ↦ by linarith [h0 ▸ hφT, Real.pi_pos]
  refine ⟨T, ⟨hTpos, hφT⟩, fun T' ⟨hT'pos, hφT'⟩ ↦ ?_⟩
  exact (strictMonoOn_unitCircleSol hτ hκ hηκ hψ).injOn
    (mem_Ici.mpr (by linarith [neg_nonpos.mpr hτ]))
    (mem_Ici.mpr (by linarith [neg_nonpos.mpr hτ])) (hφT'.trans hφT.symm)

/-- Unique positive `2π`-return time `T(ψ)` for `ψ ∈ unitCircleHistorySet η κ τ`. -/
noncomputable def unitCircleReturnTime {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) (ψ : unitCircleHistorySet η κ τ) : ℝ :=
  (existsUnique_unitCircleReturnTime hτ hκ hηκ ψ.2).choose

theorem unitCircleReturnTime_pos {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0) (hηκ : 0 < η + 4 * κ)
    (ψ : unitCircleHistorySet η κ τ) :
    0 < unitCircleReturnTime hτ hκ hηκ ψ :=
  (existsUnique_unitCircleReturnTime hτ hκ hηκ ψ.2).choose_spec.1.1

@[simp]
theorem unitCircleReturnTime_spec {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0) (hηκ : 0 < η + 4 * κ)
    (ψ : unitCircleHistorySet η κ τ) :
    unitCircleSol η κ hτ ψ.1 (unitCircleReturnTime hτ hκ hηκ ψ) = 2 * Real.pi :=
  (existsUnique_unitCircleReturnTime hτ hκ hηκ ψ.2).choose_spec.1.2

theorem unitCircleReturnTime_eq {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0) (hηκ : 0 < η + 4 * κ)
    (ψ : unitCircleHistorySet η κ τ) {t : ℝ} (ht : 0 < t)
    (hφt : unitCircleSol η κ hτ ψ.1 t = 2 * Real.pi) :
    t = unitCircleReturnTime hτ hκ hηκ ψ :=
  (existsUnique_unitCircleReturnTime hτ hκ hηκ ψ.2).choose_spec.2 t ⟨ht, hφt⟩

/-- Explicit return-time bounds `2π / maxPhaseSpeed η ≤ T(ψ) ≤ 2π / minPhaseSpeed η κ`. -/
theorem unitCircleReturnTime_bounds {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0) (hηκ : 0 < η + 4 * κ)
    (ψ : unitCircleHistorySet η κ τ) :
    2 * Real.pi / maxPhaseSpeed η ≤ unitCircleReturnTime hτ hκ hηκ ψ ∧
      unitCircleReturnTime hτ hκ hηκ ψ ≤ 2 * Real.pi / minPhaseSpeed η κ := by
  let T := unitCircleReturnTime hτ hκ hηκ ψ
  have hTpos : 0 < T := unitCircleReturnTime_pos hτ hκ hηκ ψ
  have hb := unitCircleSol_slope_bounds_Ici hτ hκ ψ.2 (neg_nonpos.mpr hτ) hTpos.le
  rw [unitCircleReturnTime_spec hτ hκ hηκ ψ, unitCircleSol_apply_zero hτ ψ.2,
    sub_zero, sub_zero] at hb
  exact ⟨(div_le_iff₀' (maxPhaseSpeed_pos η)).mpr hb.2,
    (le_div_iff₀' (minPhaseSpeed_pos hηκ)).mpr hb.1⟩

/-- Quantitative Lipschitz estimate for `unitCircleReturnTime` in the history norm. -/
theorem abs_unitCircleReturnTime_sub_le {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) (ψ₁ ψ₂ : unitCircleHistorySet η κ τ) :
    |unitCircleReturnTime hτ hκ hηκ ψ₁ - unitCircleReturnTime hτ hκ hηκ ψ₂| ≤
      (Real.exp (unitCircleLipschitzConst η κ * (2 * Real.pi / minPhaseSpeed η κ)) /
        minPhaseSpeed η κ) * ‖ψ₁.1 - ψ₂.1‖ := by
  let T₁ := unitCircleReturnTime hτ hκ hηκ ψ₁
  let T₂ := unitCircleReturnTime hτ hκ hηκ ψ₂
  let Tmax := 2 * Real.pi / minPhaseSpeed η κ
  have hm : 0 < minPhaseSpeed η κ := minPhaseSpeed_pos hηκ
  have hT₁_pos : 0 < T₁ := unitCircleReturnTime_pos hτ hκ hηκ ψ₁
  have hT₂_pos : 0 < T₂ := unitCircleReturnTime_pos hτ hκ hηκ ψ₂
  have hlower := (unitCircleSol_abs_sub_bounds_Ici hτ hκ hηκ ψ₂.2
    (s₁ := T₁) (s₂ := T₂) (by linarith) (by linarith)).1
  have hval : unitCircleSol η κ hτ ψ₂.1 T₁ - unitCircleSol η κ hτ ψ₂.1 T₂ =
      -(unitCircleSol η κ hτ ψ₁.1 T₁ - unitCircleSol η κ hτ ψ₂.1 T₁) := by
    have h₁ := unitCircleReturnTime_spec hτ hκ hηκ ψ₁
    have h₂ := unitCircleReturnTime_spec hτ hκ hηκ ψ₂
    change unitCircleSol η κ hτ ψ₂.1 T₁ - unitCircleSol η κ hτ ψ₂.1 T₂ = _
    linarith
  have hupper : |unitCircleSol η κ hτ ψ₂.1 T₁ - unitCircleSol η κ hτ ψ₂.1 T₂| ≤
      Real.exp (unitCircleLipschitzConst η κ * Tmax) * ‖ψ₁.1 - ψ₂.1‖ := by
    rw [hval, abs_neg]
    exact abs_unitCircleSol_sub_le η κ hτ (div_pos (by positivity) hm).le ψ₁.1 ψ₂.1
      ⟨by linarith, (unitCircleReturnTime_bounds hτ hκ hηκ ψ₁).2⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' hm]
  exact hlower.trans hupper

private lemma continuous_of_dist_le_mul {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {K : ℝ} (hf : ∀ x y, dist (f x) (f y) ≤ K * dist x y) (hK : 0 ≤ K) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  have h1 : K * dist y x ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hy.le hK
  have h2 : K * (ε / (K + 1)) < (K + 1) * (ε / (K + 1)) :=
    mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
  exact (hf y x).trans_lt (h1.trans_lt (h2.trans_eq (mul_div_cancel₀ ε (by linarith))))

/-- Continuity of the return time `ψ ↦ T(ψ)` on `unitCircleHistorySet η κ τ`. -/
theorem continuous_unitCircleReturnTime {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) :
    Continuous (unitCircleReturnTime hτ hκ hηκ) := by
  have hm : 0 < minPhaseSpeed η κ := minPhaseSpeed_pos hηκ
  refine continuous_of_dist_le_mul
    (K := Real.exp (unitCircleLipschitzConst η κ * (2 * Real.pi / minPhaseSpeed η κ)) /
      minPhaseSpeed η κ) (fun ψ₁ ψ₂ ↦ ?_) (by positivity)
  rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
  exact abs_unitCircleReturnTime_sub_le hτ hκ hηκ ψ₁ ψ₂

/-- Ambient value `P(ψ) ∈ C([-τ, 0], ℝ)` of the Poincaré map `(P ψ)(θ) = φ(T(ψ) + θ; ψ) - 2π`. -/
noncomputable def unitCirclePoincareVal {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) (ψ : unitCircleHistorySet η κ τ) : C(Icc (-τ) 0, ℝ) where
  toFun θ := unitCircleSol η κ hτ ψ.1 (unitCircleReturnTime hτ hκ hηκ ψ + θ) - 2 * Real.pi
  continuous_toFun := by
    have hTpos : 0 < unitCircleReturnTime hτ hκ hηκ ψ := unitCircleReturnTime_pos hτ hκ hηκ ψ
    have hmap : Continuous fun θ : Icc (-τ) 0 ↦ unitCircleReturnTime hτ hκ hηκ ψ + (θ : ℝ) :=
      continuous_const.add continuous_subtype_val
    refine ((unitCircleSol_spec η κ hτ ψ.1).continuousOn.comp_continuous hmap fun θ ↦ ?_).sub
      continuous_const
    exact mem_Ici.mpr (by linarith [θ.2.1])

lemma unitCirclePoincareVal_def {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0) (hηκ : 0 < η + 4 * κ)
    (ψ : unitCircleHistorySet η κ τ) :
    ⇑(unitCirclePoincareVal hτ hκ hηκ ψ) =
      fun θ : Icc (-τ) 0 ↦
        unitCircleSol η κ hτ ψ.1 (unitCircleReturnTime hτ hκ hηκ ψ + θ) - 2 * Real.pi := by rfl

@[simp]
lemma unitCirclePoincareVal_apply {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0) (hηκ : 0 < η + 4 * κ)
    (ψ : unitCircleHistorySet η κ τ) (θ : Icc (-τ) 0) :
    unitCirclePoincareVal hτ hκ hηκ ψ θ =
      unitCircleSol η κ hτ ψ.1 (unitCircleReturnTime hτ hκ hηκ ψ + θ) - 2 * Real.pi := by rfl

/-- The Poincaré map sends `unitCircleHistorySet η κ τ` into itself. -/
theorem unitCirclePoincareVal_mem {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0) (hηκ : 0 < η + 4 * κ)
    (ψ : unitCircleHistorySet η κ τ) :
    unitCirclePoincareVal hτ hκ hηκ ψ ∈ unitCircleHistorySet η κ τ := by
  rw [mem_unitCircleHistorySet_iff hτ]
  have hTpos : 0 < unitCircleReturnTime hτ hκ hηκ ψ := unitCircleReturnTime_pos hτ hκ hηκ ψ
  refine ⟨by simp [unitCirclePoincareVal_apply, unitCircleReturnTime_spec], fun θ₁ θ₂ hθ ↦ ?_⟩
  simp only [unitCirclePoincareVal_apply]
  have hb := unitCircleSol_slope_bounds_Ici hτ hκ ψ.2
    (s₁ := unitCircleReturnTime hτ hκ hηκ ψ + θ₁)
    (s₂ := unitCircleReturnTime hτ hκ hηκ ψ + θ₂) (by linarith [θ₁.2.1]) (by linarith)
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- Quantitative Lipschitz bound for `unitCirclePoincareVal` on `unitCircleHistorySet η κ τ`. -/
theorem norm_unitCirclePoincareVal_sub_le {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) (ψ₁ ψ₂ : unitCircleHistorySet η κ τ) :
    ‖unitCirclePoincareVal hτ hκ hηκ ψ₁ - unitCirclePoincareVal hτ hκ hηκ ψ₂‖ ≤
      (Real.exp (unitCircleLipschitzConst η κ * (2 * Real.pi / minPhaseSpeed η κ)) *
        (1 + maxPhaseSpeed η / minPhaseSpeed η κ)) * ‖ψ₁.1 - ψ₂.1‖ := by
  let Tmax := 2 * Real.pi / minPhaseSpeed η κ
  let Cexp := Real.exp (unitCircleLipschitzConst η κ * Tmax)
  have hm : 0 < minPhaseSpeed η κ := minPhaseSpeed_pos hηκ
  have hM : 0 < maxPhaseSpeed η := maxPhaseSpeed_pos η
  have hK : 0 ≤ (Cexp * (1 + maxPhaseSpeed η / minPhaseSpeed η κ)) * ‖ψ₁.1 - ψ₂.1‖ := by
    positivity
  refine (ContinuousMap.norm_le _ hK).mpr fun θ ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, unitCirclePoincareVal_apply,
    unitCirclePoincareVal_apply]
  let T₁ := unitCircleReturnTime hτ hκ hηκ ψ₁
  let T₂ := unitCircleReturnTime hτ hκ hηκ ψ₂
  have hT₁_pos : 0 < T₁ := unitCircleReturnTime_pos hτ hκ hηκ ψ₁
  have hT₂_pos : 0 < T₂ := unitCircleReturnTime_pos hτ hκ hηκ ψ₂
  have hterm₁ : |unitCircleSol η κ hτ ψ₁.1 (T₁ + θ) - unitCircleSol η κ hτ ψ₂.1 (T₁ + θ)| ≤
      Cexp * ‖ψ₁.1 - ψ₂.1‖ :=
    abs_unitCircleSol_sub_le η κ hτ (div_pos (by positivity) hm).le ψ₁.1 ψ₂.1
      ⟨by linarith [θ.2.1], by linarith [(unitCircleReturnTime_bounds hτ hκ hηκ ψ₁).2, θ.2.2]⟩
  have hterm₂ : |unitCircleSol η κ hτ ψ₂.1 (T₁ + θ) - unitCircleSol η κ hτ ψ₂.1 (T₂ + θ)| ≤
      maxPhaseSpeed η * |T₁ - T₂| := by
    simpa [add_sub_add_right_eq_sub] using (unitCircleSol_abs_sub_bounds_Ici hτ hκ hηκ ψ₂.2
      (s₁ := T₁ + θ) (s₂ := T₂ + θ) (by linarith [θ.2.1]) (by linarith [θ.2.1])).2
  have hTdiff := abs_unitCircleReturnTime_sub_le hτ hκ hηκ ψ₁ ψ₂
  have hsplit : (unitCircleSol η κ hτ ψ₁.1 (T₁ + θ) - 2 * Real.pi) -
      (unitCircleSol η κ hτ ψ₂.1 (T₂ + θ) - 2 * Real.pi) =
      (unitCircleSol η κ hτ ψ₁.1 (T₁ + θ) - unitCircleSol η κ hτ ψ₂.1 (T₁ + θ)) +
        (unitCircleSol η κ hτ ψ₂.1 (T₁ + θ) - unitCircleSol η κ hτ ψ₂.1 (T₂ + θ)) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h2 := hterm₂.trans (mul_le_mul_of_nonneg_left hTdiff hM.le)
  linarith [show Cexp * ‖ψ₁.1 - ψ₂.1‖ +
      maxPhaseSpeed η * ((Cexp / minPhaseSpeed η κ) * ‖ψ₁.1 - ψ₂.1‖) =
      (Cexp * (1 + maxPhaseSpeed η / minPhaseSpeed η κ)) * ‖ψ₁.1 - ψ₂.1‖ by ring]

/-- Continuity of `unitCirclePoincareVal` on `unitCircleHistorySet η κ τ`. -/
theorem continuous_unitCirclePoincareVal {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) :
    Continuous (unitCirclePoincareVal hτ hκ hηκ) := by
  have hm : 0 < minPhaseSpeed η κ := minPhaseSpeed_pos hηκ
  have hM : 0 < maxPhaseSpeed η := maxPhaseSpeed_pos η
  refine continuous_of_dist_le_mul
    (K := Real.exp (unitCircleLipschitzConst η κ * (2 * Real.pi / minPhaseSpeed η κ)) *
      (1 + maxPhaseSpeed η / minPhaseSpeed η κ)) (fun ψ₁ ψ₂ ↦ ?_) (by positivity)
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  exact norm_unitCirclePoincareVal_sub_le hτ hκ hηκ ψ₁ ψ₂

/-- Bundled continuous Poincaré self-map `P : X → X` on `X = unitCircleHistorySet η κ τ`. -/
noncomputable def unitCirclePoincareMap {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) :
    C(unitCircleHistorySet η κ τ, unitCircleHistorySet η κ τ) where
  toFun ψ := ⟨unitCirclePoincareVal hτ hκ hηκ ψ, unitCirclePoincareVal_mem hτ hκ hηκ ψ⟩
  continuous_toFun := (continuous_unitCirclePoincareVal hτ hκ hηκ).subtype_mk _

lemma unitCirclePoincareMap_def {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0) (hηκ : 0 < η + 4 * κ) :
    ⇑(unitCirclePoincareMap hτ hκ hηκ) =
      fun ψ ↦
        ⟨unitCirclePoincareVal hτ hκ hηκ ψ, unitCirclePoincareVal_mem hτ hκ hηκ ψ⟩ := by rfl

@[simp]
lemma unitCirclePoincareMap_coe_apply {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) (ψ : unitCircleHistorySet η κ τ) :
    (unitCirclePoincareMap hτ hκ hηκ ψ : C(Icc (-τ) 0, ℝ)) =
      unitCirclePoincareVal hτ hκ hηκ ψ := by rfl

/-- Existence of a fixed point `ψ⋆ ∈ unitCircleHistorySet η κ τ` of the Poincaré map by
Schauder's fixed-point theorem. -/
theorem exists_fixedPt_unitCirclePoincareMap {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) :
    ∃ ψ : unitCircleHistorySet η κ τ, IsFixedPt (unitCirclePoincareMap hτ hκ hηκ) ψ :=
  TauCeti.schauderFixedPoint_compactConvex
    (isCompact_unitCircleHistorySet hτ hηκ)
    (convex_unitCircleHistorySet η κ τ)
    (nonempty_unitCircleHistorySet η κ τ)
    (unitCirclePoincareMap hτ hκ hηκ)

/-! ### Global periodicity and periodic orbit on the unit circle -/

/-- For a fixed point `ψ⋆` of `unitCirclePoincareMap`, the forward solution `φ⋆` satisfies
`φ⋆(t + T⋆) = φ⋆(t) + 2π` for all `t ≥ -τ`. -/
theorem unitCircleSol_add_returnTime_of_fixedPt {η κ τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ < 0)
    (hηκ : 0 < η + 4 * κ) {ψ : unitCircleHistorySet η κ τ}
    (hfix : IsFixedPt (unitCirclePoincareMap hτ hκ hηκ) ψ) {t : ℝ} (ht : -τ ≤ t) :
    unitCircleSol η κ hτ ψ.1 (t + unitCircleReturnTime hτ hκ hηκ ψ) =
      unitCircleSol η κ hτ ψ.1 t + 2 * Real.pi := by
  let φ := unitCircleSol η κ hτ ψ.1
  let T := unitCircleReturnTime hτ hκ hηκ ψ
  have hTpos : 0 < T := unitCircleReturnTime_pos hτ hκ hηκ ψ
  have hPval : unitCirclePoincareVal hτ hκ hηκ ψ = ψ.1 := congrArg Subtype.val hfix
  let u : ℝ → ℝ := fun s ↦ φ (s + T) - 2 * Real.pi
  have hφ_sol := unitCircleSol_spec η κ hτ ψ.1
  have hu_sol : ODE.IsGlobalRetardedSol τ (unitCircleRetardedField η κ τ)
      (fun s ↦ ψ.1 (projIcc (-τ) 0 (neg_nonpos.mpr hτ) s)) u := by
    rw [ODE.isGlobalRetardedSol_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro θ hθ
      have hPθ := DFunLike.congr_fun hPval ⟨θ, hθ⟩
      rw [unitCirclePoincareVal_apply] at hPθ
      simpa [u, add_comm, projIcc_of_mem (neg_nonpos.mpr hτ) hθ] using hPθ
    · have hmap : Continuous fun s : ℝ ↦ s + T := continuous_id.add continuous_const
      refine (hφ_sol.continuousOn.comp hmap.continuousOn fun s hs ↦ ?_).sub continuousOn_const
      exact mem_Ici.mpr (by linarith [mem_Ici.mp hs])
    · intro s hs
      have hdφ := hφ_sol.hasDerivAt (by linarith [mem_Ici.mp hs] : 0 < s + T)
      have hdu : HasDerivAt u
          (unitCircleRetardedField η κ τ (ODE.historySegment φ (s + T))) s := by
        simpa [u] using (hdφ.comp s ((hasDerivAt_id s).add_const T)).sub_const (2 * Real.pi)
      have hrhs : unitCircleRetardedField η κ τ (ODE.historySegment φ (s + T)) =
          unitCircleRetardedField η κ τ (ODE.historySegment u s) := by
        rw [unitCircleRetardedField_historySegment, unitCircleRetardedField_historySegment]
        have h1 : φ (s + T) = u s + (1 : ℤ) * (2 * Real.pi) := by simp [u]
        have h2 : φ (s + T - τ) = u (s - τ) + (1 : ℤ) * (2 * Real.pi) := by
          dsimp only [u]; rw [show s + T - τ = s - τ + T by ring]; ring
        rw [h1, h2, unitCirclePhaseFunc_add_int_mul_two_pi]
      exact (hrhs ▸ hdu).hasDerivWithinAt
  have heq := ODE.eqOn_of_isGlobalRetardedSol hτ
    (isRetardedLipschitz_unitCircleRetardedField η κ hτ) hu_sol hφ_sol (fun _ _ ↦ rfl) ht
  dsimp only [u, φ, T] at heq
  linarith

private noncomputable def quasiPeriodicLift (φ : ℝ → ℝ) (T t : ℝ) : ℝ :=
  φ (t - ((⌊t / T⌋ - 1 : ℤ) : ℝ) * T) + ((⌊t / T⌋ - 1 : ℤ) : ℝ) * (2 * Real.pi)

private lemma sub_floor_sub_one_mul_pos {T : ℝ} (hT : 0 < T) (t : ℝ) :
    0 < t - ((⌊t / T⌋ - 1 : ℤ) : ℝ) * T := by
  have hfl : (⌊t / T⌋ : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have hcast : ((⌊t / T⌋ - 1 : ℤ) : ℝ) * T = (⌊t / T⌋ : ℝ) * T - T := by push_cast; ring
  linarith

private lemma add_nat_mul_period {φ : ℝ → ℝ} {τ T : ℝ}
    (hper : ∀ s, -τ ≤ s → φ (s + T) = φ s + 2 * Real.pi) (hT : 0 < T) :
    ∀ (n : ℕ) {s : ℝ}, -τ ≤ s → φ (s + (n : ℝ) * T) = φ s + (n : ℝ) * (2 * Real.pi)
  | 0, _, _ => by simp
  | n + 1, s, hs => by
    have hsn : -τ ≤ s + (n : ℝ) * T := by linarith [show 0 ≤ (n : ℝ) * T by positivity]
    rw [show s + ((n + 1 : ℕ) : ℝ) * T = (s + (n : ℝ) * T) + T by push_cast; ring,
      hper _ hsn, add_nat_mul_period hper hT n hs]
    push_cast; ring

private lemma quasiPeriodicLift_eq_shift {φ : ℝ → ℝ} {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T)
    (hper : ∀ s, -τ ≤ s → φ (s + T) = φ s + 2 * Real.pi) {t : ℝ} {k : ℤ}
    (hk : -τ ≤ t - (k : ℝ) * T) :
    quasiPeriodicLift φ T t = φ (t - (k : ℝ) * T) + (k : ℝ) * (2 * Real.pi) := by
  let k₀ : ℤ := ⌊t / T⌋ - 1
  have hk₀_pos : 0 < t - (k₀ : ℝ) * T := sub_floor_sub_one_mul_pos hT t
  have hk₀ : -τ ≤ t - (k₀ : ℝ) * T := by linarith [neg_nonpos.mpr hτ]
  change φ (t - (k₀ : ℝ) * T) + (k₀ : ℝ) * (2 * Real.pi) =
    φ (t - (k : ℝ) * T) + (k : ℝ) * (2 * Real.pi)
  rcases le_total k k₀ with hle | hle
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
    have hk_eq : (k₀ : ℝ) - (k : ℝ) = (n : ℝ) := by exact_mod_cast hn
    have harg : t - (k : ℝ) * T = (t - (k₀ : ℝ) * T) + (n : ℝ) * T := by
      linear_combination T * hk_eq
    rw [harg, add_nat_mul_period hper hT n hk₀]
    linear_combination (2 * Real.pi) * hk_eq
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
    have hk_eq : (k : ℝ) - (k₀ : ℝ) = (n : ℝ) := by exact_mod_cast hn
    have harg : t - (k₀ : ℝ) * T = (t - (k : ℝ) * T) + (n : ℝ) * T := by
      linear_combination T * hk_eq
    rw [harg, add_nat_mul_period hper hT n hk]
    linear_combination -(2 * Real.pi) * hk_eq

/-- Existence of a globally strictly increasing quasi-periodic phase solution `φ : ℝ → ℝ` on the
unit circle `ρ = 1` for the Dirac delay kernel when `τ ≥ 0`, `κ < 0`, and `η + 4 κ > 0`. -/
theorem exists_unitCircle_periodicPolarSol_dirac {η κ τ : ℝ}
    (hτ : 0 ≤ τ) (hκ : κ < 0) (hηκ : 0 < η + 4 * κ) :
    ∃ (T : ℝ) (φ : ℝ → ℝ),
      0 < T ∧
      T ∈ Icc (2 * Real.pi / maxPhaseSpeed η) (2 * Real.pi / minPhaseSpeed η κ) ∧
      (∀ t, φ (t + T) = φ t + 2 * Real.pi) ∧
      StrictMono φ ∧
      IsReducedPolarSol η κ (diracDelayFamily τ) (fun _ ↦ 1) φ := by
  obtain ⟨ψ_star, hfix⟩ := exists_fixedPt_unitCirclePoincareMap hτ hκ hηκ
  let T := unitCircleReturnTime hτ hκ hηκ ψ_star
  let φ₀ := unitCircleSol η κ hτ ψ_star.1
  have hTpos : 0 < T := unitCircleReturnTime_pos hτ hκ hηκ ψ_star
  have hper₀ : ∀ s, -τ ≤ s → φ₀ (s + T) = φ₀ s + 2 * Real.pi := fun s hs ↦
    unitCircleSol_add_returnTime_of_fixedPt hτ hκ hηκ hfix hs
  let φ : ℝ → ℝ := quasiPeriodicLift φ₀ T
  have hφ_per : ∀ t, φ (t + T) = φ t + 2 * Real.pi := by
    intro t
    let k : ℤ := ⌊t / T⌋ - 1
    have hk_pos : 0 < t - (k : ℝ) * T := sub_floor_sub_one_mul_pos hTpos t
    have hk : -τ ≤ t - (k : ℝ) * T := by linarith [neg_nonpos.mpr hτ]
    have hk1_arg : (t + T) - ((k + 1 : ℤ) : ℝ) * T = t - (k : ℝ) * T := by push_cast; ring
    have hk1 : -τ ≤ (t + T) - ((k + 1 : ℤ) : ℝ) * T := hk1_arg.symm ▸ hk
    dsimp only [φ]
    rw [quasiPeriodicLift_eq_shift hτ hTpos hper₀ hk1,
      quasiPeriodicLift_eq_shift hτ hTpos hper₀ hk, hk1_arg]
    push_cast; ring
  have hφ_deriv : ∀ t, HasDerivAt φ (unitCirclePhaseFunc η κ (φ t) (φ (t - τ))) t := by
    intro t
    let k : ℤ := ⌊t / T⌋ - 1
    have hk_pos : 0 < t - (k : ℝ) * T := sub_floor_sub_one_mul_pos hTpos t
    have hev : φ =ᶠ[𝓝 t] fun s ↦ φ₀ (s - (k : ℝ) * T) + (k : ℝ) * (2 * Real.pi) := by
      filter_upwards [Ioi_mem_nhds (sub_pos.mp hk_pos)] with s hs
      have hs_pos : 0 < s - (k : ℝ) * T := sub_pos.mpr hs
      exact quasiPeriodicLift_eq_shift hτ hTpos hper₀ (by linarith [neg_nonpos.mpr hτ])
    have hd₀ := (unitCircleSol_spec η κ hτ ψ_star.1).hasDerivAt hk_pos
    rw [unitCircleRetardedField_historySegment] at hd₀
    have hd_shift : HasDerivAt (fun s ↦ φ₀ (s - (k : ℝ) * T) + (k : ℝ) * (2 * Real.pi))
        (unitCirclePhaseFunc η κ (φ₀ (t - (k : ℝ) * T)) (φ₀ (t - (k : ℝ) * T - τ))) t := by
      simpa using (hd₀.comp t ((hasDerivAt_id t).sub_const ((k : ℝ) * T))).add_const
        ((k : ℝ) * (2 * Real.pi))
    have hval_cur : φ t = φ₀ (t - (k : ℝ) * T) + (k : ℝ) * (2 * Real.pi) :=
      quasiPeriodicLift_eq_shift hτ hTpos hper₀ (by linarith [neg_nonpos.mpr hτ])
    have hval_del : φ (t - τ) = φ₀ (t - (k : ℝ) * T - τ) + (k : ℝ) * (2 * Real.pi) := by
      rw [show t - (k : ℝ) * T - τ = (t - τ) - (k : ℝ) * T by ring]
      exact quasiPeriodicLift_eq_shift hτ hTpos hper₀ (by linarith)
    have hrhs : unitCirclePhaseFunc η κ (φ t) (φ (t - τ)) =
        unitCirclePhaseFunc η κ (φ₀ (t - (k : ℝ) * T)) (φ₀ (t - (k : ℝ) * T - τ)) := by
      rw [hval_cur, hval_del]
      exact unitCirclePhaseFunc_add_int_mul_two_pi η κ _ _ k k
    exact hrhs ▸ hd_shift.congr_of_eventuallyEq hev
  have hφ_strict : StrictMono φ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hφ_deriv t).deriv]
    exact (minPhaseSpeed_pos hηκ).trans_le (unitCirclePhaseFunc_bounds η hκ (φ t) (φ (t - τ))).1
  have hpolar : IsReducedPolarSol η κ (diracDelayFamily τ) (fun _ ↦ 1) φ := by
    rw [isReducedPolarSol_iff]
    refine fun t ↦ ⟨polarRhoRHS_unitCircle η κ _ _ ▸ hasDerivAt_const t (1 : ℝ), ?_⟩
    rw [delayConvolution_diracDelayFamily hτ, polarPhiRHS_unitCircle]
    exact hφ_deriv t
  exact ⟨T, φ, hTpos, unitCircleReturnTime_bounds hτ hκ hηκ ψ_star, hφ_per, hφ_strict, hpolar⟩

/-- **Existence of a periodic orbit on the invariant unit circle (`ρ = 1`) for the Dirac delay
kernel**: when `τ ≥ 0`, `κ < 0`, and `η + 4 κ > 0`, there exist a positive period `T > 0`, a
phase trajectory `φ : ℝ → ℝ`, and a nonconstant `T`-periodic trajectory `z(t) = exp (i φ(t))` on
the unit circle `‖z(t)‖ = 1` solving both the polar and complex reduced order-parameter delay
differential equations. -/
theorem exists_unitCircle_periodicOrbit_dirac {η κ τ : ℝ}
    (hτ : 0 ≤ τ) (hκ : κ < 0) (hηκ : 0 < η + 4 * κ) :
    ∃ (T : ℝ) (φ : ℝ → ℝ) (z : ℝ → ℂ),
      0 < T ∧
      (∀ t, z t = Complex.exp (Complex.I * (φ t : ℂ))) ∧
      Periodic z T ∧
      (∃ t, z t ≠ z 0) ∧
      (∀ t, ‖z t‖ = 1) ∧
      IsReducedPolarSol η κ (diracDelayFamily τ) (fun _ ↦ 1) φ ∧
      IsReducedComplexSol η κ (diracDelayFamily τ) z := by
  obtain ⟨T, φ, hTpos, -, hφ_per, -, hpolar⟩ :=
    exists_unitCircle_periodicPolarSol_dirac hτ hκ hηκ
  let z : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (φ t : ℂ))
  have hφ_diff : Differentiable ℝ φ := fun t ↦ ((isReducedPolarSol_iff η κ
    (diracDelayFamily τ) (fun _ ↦ 1) φ).mp hpolar t).2.differentiableAt
  have hcomplex : IsReducedComplexSol η κ (diracDelayFamily τ) z := by
    have hc := (isReducedComplexSol_iff_polar (η := η) (κ := κ) (l := diracDelayFamily τ)
      (ρ := fun _ ↦ 1) (φ := φ) (fun _ ↦ one_ne_zero) (differentiable_const 1) hφ_diff).mpr hpolar
    simpa [z] using hc
  have hz_per : Periodic z T := fun t ↦ by
    dsimp only [z]
    rw [hφ_per t, show Complex.I * ((φ t + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (φ t : ℂ) + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hz_norm : ∀ t, ‖z t‖ = 1 := fun t ↦ by
    dsimp only [z]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (φ t)
  have hz_nonconst : ∃ t, z t ≠ z 0 := by
    have htarget : φ 0 + Real.pi ∈ Icc (φ 0) (φ T) := by
      rw [show φ T = φ 0 + 2 * Real.pi by simpa using hφ_per 0]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨t₁, -, ht₁⟩ :=
      intermediate_value_Icc hTpos.le hφ_diff.continuous.continuousOn htarget
    refine ⟨t₁, fun heq ↦ ?_⟩
    dsimp only [z] at heq
    rw [ht₁, show Complex.I * ((φ 0 + Real.pi : ℝ) : ℂ) =
      Complex.I * (φ 0 : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I] at heq
    have hmul : Complex.exp (Complex.I * (φ 0 : ℂ)) * (-1) =
        Complex.exp (Complex.I * (φ 0 : ℂ)) * 1 := by simpa using heq
    exact absurd (mul_left_cancel₀ (Complex.exp_ne_zero _) hmul) (by norm_num)
  exact ⟨T, φ, z, hTpos, fun _ ↦ rfl, hz_per, hz_nonconst, hz_norm, hpolar, hcomplex⟩

end Papers.arxiv_2607_17645
