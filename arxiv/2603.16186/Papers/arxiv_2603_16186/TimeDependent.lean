module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Qing He, Wei Cai, "Weak Adversarial
   Neural Pushforward Method for the McKean-Vlasov / Mean-Field Fokker-Planck Equation",
   arXiv:2603.16186, https://arxiv.org/abs/2603.16186. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2603_16186.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_16186.MultivariateIBP
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Space-Time Weak Formulation for McKean-Vlasov WANPM

This module formalizes the space-time weak formulation of the Weak Adversarial Neural Pushforward
Method (WANPM) of He and Cai (`arXiv:2603.16186`), including the space-time weak residual and
adversarial loss, strong-to-weak integration by parts in space and time, and closed-form space-time
plane-wave residuals.

## Main declarations

* `timeTerminalTerm`, `timeInitialTerm`, `timeDerivTerm`, `timeEnergyV`, `timeEnergyW`,
  `timeEnergyD`, `timeWeakResidual`, `timeWeakLoss`: space-time weak formulation terms, residual,
  and adversarial loss.
* `timeWeakLoss_eq_zero_of_timeWeakResidual`: vanishing of `timeWeakLoss` when `timeWeakResidual`
  vanishes for every test function.
* `timedep_weak_eq_zero_of_strong`, `timedep_weak_eq_zero_of_strong_witness`: strong-to-weak
  space-time integration by parts for smooth solutions of the McKean-Vlasov Fokker-Planck equation
  and its non-vacuity witness on the 2D stationary Gaussian equilibrium.
* `spaceTimePlaneWave_timeWeakResidual`: closed-form space-time weak residual for space-time
  plane-wave test functions.

## Source correspondence

* Section 4.1 (`eq:ET`–`eq:loss_time`): `timeTerminalTerm`, `timeInitialTerm`, `timeDerivTerm`,
  `timeEnergyV`, `timeEnergyW`, `timeEnergyD`, `timeWeakResidual`, `timeWeakLoss`,
  `timeWeakLoss_eq_zero_of_timeWeakResidual`, `timedep_weak_eq_zero_of_strong`,
  `timedep_weak_eq_zero_of_strong_witness`, `spaceTimePlaneWave_timeWeakResidual`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal Laplacian Topology

namespace Papers.arxiv_2603_16186

/-! ### Space-Time Weak Formulation (`eq:ET`–`eq:loss_time`) -/

/-- Terminal spatial integral `E_T = ∫ ψ(T, x) dμ_T(x)`. -/
def timeTerminalTerm {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℝ) (μT : Measure (EuclideanSpace ℝ (Fin n))) : ℝ := ∫ x, ψ T x ∂μT

theorem timeTerminalTerm_def {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℝ) (μT : Measure (EuclideanSpace ℝ (Fin n))) :
    timeTerminalTerm ψ T μT = ∫ x, ψ T x ∂μT := rfl

@[simp]
theorem timeTerminalTerm_zero_measure {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ) :
    timeTerminalTerm ψ T (0 : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
  simp [timeTerminalTerm_def]

/-- Initial spatial integral `E_0 = ∫ ψ(0, x) dμ_0(x)`. -/
def timeInitialTerm {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ := ∫ x, ψ 0 x ∂μ₀

theorem timeInitialTerm_def {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) : timeInitialTerm ψ μ₀ = ∫ x, ψ 0 x ∂μ₀ := rfl

@[simp]
theorem timeInitialTerm_zero_measure {n : ℕ} (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    timeInitialTerm ψ (0 : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
  simp [timeInitialTerm_def]

/-- Space-time test-derivative integral `E_t = ∫_0^T ∫ ∂_t ψ(t, x) dμ_t(x) dt`. -/
def timeDerivTerm {n : ℕ} (ψt : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x, ψt t x ∂(μ t)

theorem timeDerivTerm_def {n : ℕ} (ψt : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    timeDerivTerm ψt μ T = ∫ t in (0 : ℝ)..T, ∫ x, ψt t x ∂(μ t) := rfl

@[simp]
theorem timeDerivTerm_zero {n : ℕ} (ψt : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) : timeDerivTerm ψt μ 0 = 0 := by
  simp [timeDerivTerm_def]

/-- Space-time confinement drift integral `E_V = ∫_0^T ∫ ⟨∇ₓ ψ(t, x), ∇V(x)⟩ dμ_t(x) dt`. -/
def timeEnergyV {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x, ⟪gradient (ψ t) x, gradient V x⟫_ℝ ∂(μ t)

theorem timeEnergyV_def {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    timeEnergyV V ψ μ T = ∫ t in (0 : ℝ)..T, ∫ x, ⟪gradient (ψ t) x, gradient V x⟫_ℝ ∂(μ t) := rfl

@[simp]
theorem timeEnergyV_zero {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) :
    timeEnergyV V ψ μ 0 = 0 := by simp [timeEnergyV_def]

/-- Space-time interaction integral
`E_W = ∫_0^T ∫ ∫ ⟨∇ₓ ψ(t, x), ∇W(x - y)⟩ dμ_t(y) dμ_t(x) dt`. -/
def timeEnergyW {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x, ∫ y, ⟪gradient (ψ t) x, gradient W (x - y)⟫_ℝ ∂(μ t) ∂(μ t)

theorem timeEnergyW_def {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    timeEnergyW W ψ μ T =
      ∫ t in (0 : ℝ)..T, ∫ x, ∫ y, ⟪gradient (ψ t) x, gradient W (x - y)⟫_ℝ ∂(μ t) ∂(μ t) := rfl

@[simp]
theorem timeEnergyW_zero {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) :
    timeEnergyW W ψ μ 0 = 0 := by simp [timeEnergyW_def]

/-- Space-time diffusion integral `E_D = (σ² / 2) ∫_0^T ∫ Δₓ ψ(t, x) dμ_t(x) dt`. -/
def timeEnergyD {n : ℕ} (σ : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) (T : ℝ) : ℝ :=
  (σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T, ∫ x, Δ (ψ t) x ∂(μ t)

theorem timeEnergyD_def {n : ℕ} (σ : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    timeEnergyD σ ψ μ T = (σ ^ 2 / 2) * ∫ t in (0 : ℝ)..T, ∫ x, Δ (ψ t) x ∂(μ t) := rfl

@[simp]
theorem timeEnergyD_zero {n : ℕ} (σ : ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) : timeEnergyD σ ψ μ 0 = 0 := by
  simp [timeEnergyD_def]

/-- Space-time weak residual `E_T - E_0 - E_t + E_V + E_W - E_D` (`eq:weaktime`). -/
def timeWeakResidual {n : ℕ} (T σ : ℝ) (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ ψt : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  timeTerminalTerm ψ T (μ T) - timeInitialTerm ψ (μ 0) - timeDerivTerm ψt μ T +
    timeEnergyV V ψ μ T + timeEnergyW W ψ μ T - timeEnergyD σ ψ μ T

theorem timeWeakResidual_def {n : ℕ} (T σ : ℝ) (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ ψt : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) :
    timeWeakResidual T σ V W ψ ψt μ =
      timeTerminalTerm ψ T (μ T) - timeInitialTerm ψ (μ 0) - timeDerivTerm ψt μ T +
        timeEnergyV V ψ μ T + timeEnergyW W ψ μ T - timeEnergyD σ ψ μ T := rfl

@[simp]
theorem timeWeakResidual_zero {n : ℕ} (σ : ℝ) (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ ψt : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) :
    timeWeakResidual 0 σ V W ψ ψt μ = 0 := by
  simp [timeWeakResidual_def, timeTerminalTerm_def, timeInitialTerm_def]

/-- Adversarial squared-residual loss averaged over `K` space-time test functions
(`eq:loss_time`). -/
def timeWeakLoss {K : ℕ} (ET E0 Et EV EW ED : Fin K → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, (ET k - E0 k - Et k + EV k + EW k - ED k) ^ 2

theorem timeWeakLoss_def {K : ℕ} (ET E0 Et EV EW ED : Fin K → ℝ) :
    timeWeakLoss ET E0 Et EV EW ED =
      (1 / (K : ℝ)) * ∑ k : Fin K, (ET k - E0 k - Et k + EV k + EW k - ED k) ^ 2 := rfl

@[simp]
theorem timeWeakLoss_nonneg {K : ℕ} (ET E0 Et EV EW ED : Fin K → ℝ) :
    0 ≤ timeWeakLoss ET E0 Et EV EW ED := by
  rw [timeWeakLoss_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sq_nonneg _)

theorem timeWeakLoss_eq_zero_iff {K : ℕ} [NeZero K] (ET E0 Et EV EW ED : Fin K → ℝ) :
    timeWeakLoss ET E0 Et EV EW ED = 0 ↔
      ∀ k : Fin K, ET k - E0 k - Et k + EV k + EW k - ED k = 0 := by
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  rw [timeWeakLoss_def, mul_eq_zero, or_iff_right (one_div_ne_zero hK.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _]
  simp

private lemma spatial_weak_identity_at_time {n : ℕ}
    (σ : ℝ) (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (f ρ : EuclideanSpace ℝ (Fin n) → ℝ) (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hf : ContDiff ℝ 2 f) (hρ : ContDiff ℝ 2 ρ)
    (hV : ∀ x, DifferentiableAt ℝ (gradient V) x)
    (hW : ∀ x, DifferentiableAt ℝ (interactionForce W (densityMeasure ρ)) x)
    (hW_int : ∀ x, Integrable (fun y => gradient W (x - y)) (densityMeasure ρ))
    (hJ1_1 : ∀ i, Integrable (fun x => f x *
      ⟪fderiv ℝ (fun y => ρ y • gradient V y) x (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫_ℝ))
    (hJ1_2 : ∀ i, Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single i 1) *
      ⟪ρ x • gradient V x, EuclideanSpace.single i 1⟫_ℝ))
    (hJ1_3 : ∀ i, Integrable (fun x => f x * ⟪ρ x • gradient V x, EuclideanSpace.single i 1⟫_ℝ))
    (hJ2_1 : ∀ i, Integrable (fun x => f x *
      ⟪fderiv ℝ (fun y => ρ y • interactionForce W (densityMeasure ρ) y) x
        (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ))
    (hJ2_2 : ∀ i, Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single i 1) *
      ⟪ρ x • interactionForce W (densityMeasure ρ) x, EuclideanSpace.single i 1⟫_ℝ))
    (hJ2_3 : ∀ i, Integrable (fun x => f x *
      ⟪ρ x • interactionForce W (densityMeasure ρ) x, EuclideanSpace.single i 1⟫_ℝ))
    (hf'ρ' : ∀ i, Integrable (fun x => fderiv ℝ f x (EuclideanSpace.single i 1) *
      fderiv ℝ ρ x (EuclideanSpace.single i 1)))
    (hfρ' : ∀ i, Integrable (fun x => f x * fderiv ℝ ρ x (EuclideanSpace.single i 1)))
    (hρf' : ∀ i, Integrable (fun x => ρ x * fderiv ℝ f x (EuclideanSpace.single i 1)))
    (hfρ'' : ∀ i, Integrable (fun x => f x *
      fderiv ℝ (fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)))
    (hρf'' : ∀ i, Integrable (fun x => ρ x *
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1))) :
    ∫ x, f x * fokkerPlanckRhs V W σ ρ x =
      -(∫ x, ⟪gradient f x, gradient V x⟫_ℝ ∂(densityMeasure ρ)) -
        (∫ x, ∫ y, ⟪gradient f x, gradient W (x - y)⟫_ℝ ∂(densityMeasure ρ) ∂(densityMeasure ρ)) +
        (σ ^ 2 / 2) * ∫ x, Δ f x ∂(densityMeasure ρ) := by
  have hf_diff : ∀ x, DifferentiableAt ℝ f x := hf.differentiable (by norm_num)
  have hρ_diff : ∀ x, DifferentiableAt ℝ ρ x := hρ.differentiable (by norm_num)
  have hρ_meas : AEMeasurable ρ volume := hρ.continuous.aemeasurable
  let J1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => ρ y • gradient V y
  let J2 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => ρ y • interactionForce W (densityMeasure ρ) y
  have hJ1_diff : ∀ x, DifferentiableAt ℝ J1 x := fun x => (hρ_diff x).smul (hV x)
  have hJ2_diff : ∀ x, DifferentiableAt ℝ J2 x := fun x => (hρ_diff x).smul (hW x)
  have hlap_eq : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 2 u → ∀ x,
      Δ u x = ∑ i : Fin n,
        fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := by
    intro u hu x
    have hu_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
    rw [laplacian_eq_sum_secondPartialDeriv hu_diff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.coordPartialDeriv_def,
      show EuclideanSpace.coordPartialDeriv i u =
          fun y => fderiv ℝ u y (EuclideanSpace.single i 1) from
        funext fun y => EuclideanSpace.coordPartialDeriv_def i u y]
  have hmul_sum : ∀ (x u : EuclideanSpace ℝ (Fin n)),
      ∑ i : Fin n, ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ *
          (ρ x * ⟪u, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
        ρ x * ⟪gradient f x, u⟫_ℝ := by
    intro x u
    calc
      ∑ i : Fin n, ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ *
            (ρ x * ⟪u, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
        = ρ x * ∑ i : Fin n, ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ *
            ⟪u, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = ρ x * ⟪gradient f x, u⟫_ℝ := by rw [sum_inner_basis_mul_eq_inner]
  have h_ibp1 : ∫ x, f x * EuclideanSpace.divergence J1 x =
      - ∫ x, ⟪gradient f x, gradient V x⟫_ℝ ∂(densityMeasure ρ) := by
    simp only [EuclideanSpace.divergence_eq_sum_inner_fderiv]
    rw [integral_mul_sum_coordDeriv_eq_neg hf_diff hJ1_diff hJ1_1 hJ1_2 hJ1_3]
    congr 1; rw [integral_densityMeasure hρ_meas hρ_nonneg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [J1]
    simp only [← EuclideanSpace.coordPartialDeriv_def,
      EuclideanSpace.coordPartialDeriv_eq_inner_gradient, real_inner_smul_left]
    exact hmul_sum x (gradient V x)
  have h_ibp2 : ∫ x, f x * EuclideanSpace.divergence J2 x =
      - ∫ x, ∫ y, ⟪gradient f x, gradient W (x - y)⟫_ℝ
          ∂(densityMeasure ρ) ∂(densityMeasure ρ) := by
    simp only [EuclideanSpace.divergence_eq_sum_inner_fderiv]
    rw [integral_mul_sum_coordDeriv_eq_neg hf_diff hJ2_diff hJ2_1 hJ2_2 hJ2_3]
    congr 1; rw [integral_densityMeasure hρ_meas hρ_nonneg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [J2]
    simp only [← EuclideanSpace.coordPartialDeriv_def,
      EuclideanSpace.coordPartialDeriv_eq_inner_gradient, real_inner_smul_left]
    rw [hmul_sum x (interactionForce W (densityMeasure ρ) x), interactionForce_def]
    congr 1; exact ((innerSL ℝ (gradient f x)).integral_comp_comm (hW_int x)).symm
  have h_ibp3 : ∫ x, (σ ^ 2 / 2) * (f x * Δ ρ x) =
      (σ ^ 2 / 2) * ∫ x, Δ f x ∂(densityMeasure ρ) := by
    rw [integral_const_mul]; congr 1; simp_rw [hlap_eq hρ]
    rw [integral_mul_sum_secondCoordDeriv_eq hf hρ hf'ρ' hfρ' hρf' hfρ'' hρf'',
      integral_densityMeasure hρ_meas hρ_nonneg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hlap_eq hf, smul_eq_mul]
  have hint1 : Integrable (fun x => f x * EuclideanSpace.divergence J1 x) := by
    rw [show (fun x => f x * EuclideanSpace.divergence J1 x) = fun x => ∑ i : Fin n,
        f x * ⟪fderiv ℝ J1 x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ from
      funext fun x => by
        simp only [EuclideanSpace.divergence_eq_sum_inner_fderiv, Finset.mul_sum]]
    exact integrable_finsetSum Finset.univ fun i _ => hJ1_1 i
  have hint2 : Integrable (fun x => f x * EuclideanSpace.divergence J2 x) := by
    rw [show (fun x => f x * EuclideanSpace.divergence J2 x) = fun x => ∑ i : Fin n,
        f x * ⟪fderiv ℝ J2 x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ from
      funext fun x => by
        simp only [EuclideanSpace.divergence_eq_sum_inner_fderiv, Finset.mul_sum]]
    exact integrable_finsetSum Finset.univ fun i _ => hJ2_1 i
  have hint3 : Integrable (fun x => (σ ^ 2 / 2) * (f x * Δ ρ x)) := by
    rw [show (fun x => (σ ^ 2 / 2) * (f x * Δ ρ x)) = fun x => (σ ^ 2 / 2) *
        ∑ i : Fin n, f x * fderiv ℝ (fun y => fderiv ℝ ρ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) from
      funext fun x => by simp only [hlap_eq hρ, Finset.mul_sum]]
    exact (integrable_finsetSum Finset.univ fun i _ => hfρ'' i).const_mul (σ ^ 2 / 2)
  have hsplit : (fun x => f x * fokkerPlanckRhs V W σ ρ x) =
      fun x => (f x * EuclideanSpace.divergence J1 x + f x * EuclideanSpace.divergence J2 x) +
        (σ ^ 2 / 2) * (f x * Δ ρ x) := by
    ext x; rw [fokkerPlanckRhs_eq_aggregationDiffusionRhs V W σ ρ x (hρ_diff x) (hV x) (hW x),
      aggregationDiffusionRhs_def]; dsimp only [J1, J2]; ring
  have hint12 :
      Integrable (fun x =>
        f x * EuclideanSpace.divergence J1 x + f x * EuclideanSpace.divergence J2 x) :=
    hint1.add hint2
  rw [hsplit, integral_add hint12 hint3, integral_add hint1 hint2, h_ibp1, h_ibp2, h_ibp3]; ring

/-- **Strong-to-weak consistency (`eq:weaktime`)**: if a smooth nonnegative density family `ρ(t, x)`
solves `∂_t ρ = fokkerPlanckRhs V W σ (ρ t)` on `Set.uIcc 0 T`, then the space-time weak residual
of `densityMeasure (ρ t)` against any smooth test function `ψ(t, x)` vanishes. -/
theorem timedep_weak_eq_zero_of_strong {n : ℕ}
    (T σ : ℝ) (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ ψt ρ ρt : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ_nonneg : ∀ t ∈ Set.uIcc 0 T, ∀ x, 0 ≤ ρ t x)
    (hpde : ∀ t ∈ Set.uIcc 0 T, ∀ x, ρt t x = fokkerPlanckRhs V W σ (ρ t) x)
    (hψ_t : ∀ x, ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun s => ψ s x) (ψt t x) t)
    (hρ_t : ∀ x, ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun s => ρ s x) (ρt t x) t)
    (hψ_x : ∀ t ∈ Set.uIcc 0 T, ContDiff ℝ 2 (ψ t))
    (hρ_x : ∀ t ∈ Set.uIcc 0 T, ContDiff ℝ 2 (ρ t))
    (hV_x : ∀ x, DifferentiableAt ℝ (gradient V) x)
    (hW_x : ∀ t ∈ Set.uIcc 0 T, ∀ x,
      DifferentiableAt ℝ (interactionForce W (densityMeasure (ρ t))) x)
    (hW_int : ∀ t ∈ Set.uIcc 0 T, ∀ x,
      Integrable (fun y => gradient W (x - y)) (densityMeasure (ρ t)))
    (hJ1_1 : ∀ t ∈ Set.uIcc 0 T, ∀ i, Integrable (fun x => ψ t x *
      ⟪fderiv ℝ (fun y => ρ t y • gradient V y) x (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫_ℝ))
    (hJ1_2 : ∀ t ∈ Set.uIcc 0 T, ∀ i, Integrable (fun x =>
      fderiv ℝ (ψ t) x (EuclideanSpace.single i 1) *
        ⟪ρ t x • gradient V x, EuclideanSpace.single i 1⟫_ℝ))
    (hJ1_3 : ∀ t ∈ Set.uIcc 0 T, ∀ i, Integrable
      (fun x => ψ t x * ⟪ρ t x • gradient V x, EuclideanSpace.single i 1⟫_ℝ))
    (hJ2_1 : ∀ t ∈ Set.uIcc 0 T, ∀ i, Integrable (fun x => ψ t x *
      ⟪fderiv ℝ (fun y => ρ t y • interactionForce W (densityMeasure (ρ t)) y) x
        (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ))
    (hJ2_2 : ∀ t ∈ Set.uIcc 0 T, ∀ i, Integrable (fun x =>
      fderiv ℝ (ψ t) x (EuclideanSpace.single i 1) *
        ⟪ρ t x • interactionForce W (densityMeasure (ρ t)) x, EuclideanSpace.single i 1⟫_ℝ))
    (hJ2_3 : ∀ t ∈ Set.uIcc 0 T, ∀ i, Integrable (fun x => ψ t x *
      ⟪ρ t x • interactionForce W (densityMeasure (ρ t)) x, EuclideanSpace.single i 1⟫_ℝ))
    (hψ'ρ' : ∀ t ∈ Set.uIcc 0 T, ∀ i, Integrable (fun x =>
      fderiv ℝ (ψ t) x (EuclideanSpace.single i 1) * fderiv ℝ (ρ t) x (EuclideanSpace.single i 1)))
    (hψρ' : ∀ t ∈ Set.uIcc 0 T, ∀ i, Integrable
      (fun x => ψ t x * fderiv ℝ (ρ t) x (EuclideanSpace.single i 1)))
    (hρψ' : ∀ t ∈ Set.uIcc 0 T, ∀ i, Integrable
      (fun x => ρ t x * fderiv ℝ (ψ t) x (EuclideanSpace.single i 1)))
    (hψρ'' : ∀ t ∈ Set.uIcc 0 T, ∀ i, Integrable (fun x => ψ t x *
      fderiv ℝ (fun y => fderiv ℝ (ρ t) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)))
    (hρψ'' : ∀ t ∈ Set.uIcc 0 T, ∀ i, Integrable (fun x => ρ t x *
      fderiv ℝ (fun y => fderiv ℝ (ψ t) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)))
    (h_end_0 : Integrable (fun x => ψ 0 x * ρ 0 x))
    (h_end_T : Integrable (fun x => ψ T x * ρ T x))
    (h_fubini_1 : Integrable (Function.uncurry fun t x => ψ t x * ρt t x)
      ((volume.restrict (Set.uIoc 0 T)).prod volume))
    (h_fubini_2 : Integrable (Function.uncurry fun t x => ψt t x * ρ t x)
      ((volume.restrict (Set.uIoc 0 T)).prod volume))
    (h_ii_ψt : ∀ x, IntervalIntegrable (fun t => ψt t x) volume 0 T)
    (h_ii_ρt : ∀ x, IntervalIntegrable (fun t => ρt t x) volume 0 T)
    (h_ii_EV : IntervalIntegrable
      (fun t => ∫ x, ⟪gradient (ψ t) x, gradient V x⟫_ℝ ∂(densityMeasure (ρ t))) volume 0 T)
    (h_ii_EW : IntervalIntegrable
      (fun t => ∫ x, ∫ y, ⟪gradient (ψ t) x, gradient W (x - y)⟫_ℝ
        ∂(densityMeasure (ρ t)) ∂(densityMeasure (ρ t))) volume 0 T)
    (h_ii_ED : IntervalIntegrable
      (fun t => ∫ x, Δ (ψ t) x ∂(densityMeasure (ρ t))) volume 0 T) :
    timeWeakResidual T σ V W ψ ψt (fun t => densityMeasure (ρ t)) = 0 := by
  let μ : ℝ → Measure (EuclideanSpace ℝ (Fin n)) := fun t => densityMeasure (ρ t)
  have h_dens_eq : ∀ s ∈ Set.uIcc 0 T, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ∫ x, φ x ∂(μ s) = ∫ x, φ x * ρ s x := by
    intro s hs φ
    rw [integral_densityMeasure (hρ_x s hs).continuous.aemeasurable (hρ_nonneg s hs)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); simp [smul_eq_mul, mul_comm]
  have hET : timeTerminalTerm ψ T (μ T) = ∫ x, ψ T x * ρ T x :=
    h_dens_eq T Set.right_mem_uIcc (ψ T)
  have hE0 : timeInitialTerm ψ (μ 0) = ∫ x, ψ 0 x * ρ 0 x :=
    h_dens_eq 0 Set.left_mem_uIcc (ψ 0)
  have hEt : timeDerivTerm ψt μ T = ∫ t in (0 : ℝ)..T, ∫ x, ψt t x * ρ t x :=
    intervalIntegral.integral_congr fun t ht => h_dens_eq t ht (ψt t)
  have h_spatial : ∫ t in (0 : ℝ)..T, ∫ x, ψ t x * ρt t x =
      -timeEnergyV V ψ μ T - timeEnergyW W ψ μ T + timeEnergyD σ ψ μ T := by
    have h_eqOn : Set.EqOn (fun t => ∫ x, ψ t x * ρt t x)
        (fun t => -(∫ x, ⟪gradient (ψ t) x, gradient V x⟫_ℝ ∂(μ t)) -
          (∫ x, ∫ y, ⟪gradient (ψ t) x, gradient W (x - y)⟫_ℝ ∂(μ t) ∂(μ t)) +
          (σ ^ 2 / 2) * ∫ x, Δ (ψ t) x ∂(μ t)) (Set.uIcc 0 T) := by
      intro t ht
      have hpde_t : (fun x => ψ t x * ρt t x) =
          fun x => ψ t x * fokkerPlanckRhs V W σ (ρ t) x := by ext x; rw [hpde t ht x]
      dsimp only; rw [hpde_t]
      exact spatial_weak_identity_at_time σ V W (ψ t) (ρ t) (hρ_nonneg t ht)
        (hψ_x t ht) (hρ_x t ht) hV_x (hW_x t ht) (hW_int t ht)
        (hJ1_1 t ht) (hJ1_2 t ht) (hJ1_3 t ht) (hJ2_1 t ht) (hJ2_2 t ht) (hJ2_3 t ht)
        (hψ'ρ' t ht) (hψρ' t ht) (hρψ' t ht) (hψρ'' t ht) (hρψ'' t ht)
    have h_ii_negEV : IntervalIntegrable
        (fun t => -∫ x, ⟪gradient (ψ t) x, gradient V x⟫_ℝ ∂(μ t)) volume 0 T := h_ii_EV.neg
    have h_ii_sub : IntervalIntegrable
        (fun t => (-∫ x, ⟪gradient (ψ t) x, gradient V x⟫_ℝ ∂(μ t)) -
          (∫ x, ∫ y, ⟪gradient (ψ t) x, gradient W (x - y)⟫_ℝ ∂(μ t) ∂(μ t))) volume 0 T :=
      h_ii_negEV.sub h_ii_EW
    have h_ii_mul : IntervalIntegrable
        (fun t => (σ ^ 2 / 2) * ∫ x, Δ (ψ t) x ∂(μ t)) volume 0 T :=
      h_ii_ED.const_mul (σ ^ 2 / 2)
    rw [intervalIntegral.integral_congr h_eqOn, intervalIntegral.integral_add h_ii_sub h_ii_mul,
      intervalIntegral.integral_sub h_ii_negEV h_ii_EW, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, timeEnergyV_def, timeEnergyW_def, timeEnergyD_def]
  have h_int_t : Integrable (fun x => ∫ t in (0 : ℝ)..T, ψt t x * ρ t x) := by
    have hprod := h_fubini_2.integral_prod_right
    rcases le_total 0 T with hT | hT
    · simp_rw [intervalIntegral.integral_of_le hT]; simpa [hT, Set.uIoc_of_le] using hprod
    · simp_rw [intervalIntegral.integral_of_ge hT]; simpa [hT, Set.uIoc_of_ge] using hprod.neg
  have h_temporal : ∫ t in (0 : ℝ)..T, ∫ x, ψ t x * ρt t x =
      timeTerminalTerm ψ T (μ T) - timeInitialTerm ψ (μ 0) - timeDerivTerm ψt μ T := by
    rw [intervalIntegral_integral_swap h_fubini_1]
    have h_pt : (fun x => ∫ t in (0 : ℝ)..T, ψ t x * ρt t x) =
        fun x => (ψ T x * ρ T x - ψ 0 x * ρ 0 x) - ∫ t in (0 : ℝ)..T, ψt t x * ρ t x :=
      funext fun x =>
        intervalIntegral_mul_deriv_eq_deriv_mul (hψ_t x) (hρ_t x) (h_ii_ψt x) (h_ii_ρt x)
    have h_end_sub : Integrable (fun x => ψ T x * ρ T x - ψ 0 x * ρ 0 x) := h_end_T.sub h_end_0
    rw [h_pt, integral_sub h_end_sub h_int_t, integral_sub h_end_T h_end_0,
      ← hET, ← hE0, ← intervalIntegral_integral_swap h_fubini_2, ← hEt]
  rw [timeWeakResidual_def]; linarith

private lemma integrable_norm_pow_mul_exp_neg_two (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ k * Real.exp (-2 * ‖x‖ ^ 2)) := by
  refine ((TauCeti.integrable_exp_neg_mul_norm volume one_pos).const_mul
    ((Nat.factorial k : ℝ) * Real.exp 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial k)).mp
    (Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) k)
  have h2 : Real.exp (-2 * ‖x‖ ^ 2) ≤ Real.exp 2 * Real.exp (-2 * ‖x‖) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖x‖ - 1 / 2)])
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
  calc
    (Real.exp ‖x‖ * ↑k.factorial) * (Real.exp 2 * Real.exp (-2 * ‖x‖))
      = (↑k.factorial * Real.exp 2) * (Real.exp ‖x‖ * Real.exp (-2 * ‖x‖)) := by ring
    _ = (↑k.factorial * Real.exp 2) * Real.exp (-(1 * ‖x‖)) := by
      rw [← Real.exp_add]; congr 2; ring

private lemma integrable_witness_prod {f q : EuclideanSpace ℝ (Fin 2) → ℝ} (C A B : ℝ)
    (hf : Continuous f) (hq : Continuous q)
    (hfb : ∀ x, |f x| ≤ C) (hqb : ∀ x, |q x| ≤ A + B * ‖x‖ ^ 2) :
    Integrable (fun x => f x * (((Real.pi / 2)⁻¹ * Real.exp (-2 * ‖x‖ ^ 2)) * q x)) := by
  let c : ℝ := (Real.pi / 2)⁻¹
  refine (((integrable_norm_pow_mul_exp_neg_two 0).const_mul (C * c * A)).add
    ((integrable_norm_pow_mul_exp_neg_two 2).const_mul (C * c * B))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c),
    abs_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul (hfb x) (mul_le_mul_of_nonneg_left (hqb x) (by positivity))
    (by positivity) ((abs_nonneg _).trans (hfb 0))).trans_eq ?_
  simp only [Pi.add_apply, pow_zero, one_mul]; ring

private lemma integral_exp_neg_two_fin2 :
    ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-2 * ‖x‖ ^ 2) = Real.pi / 2 := by
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (MeasureTheory.volume_preserving_piFinTwo (fun _ => ℝ)).symm
  rw [← he.integral_comp', show (fun p : ℝ × ℝ => Real.exp (-2 * ‖e p‖ ^ 2)) =
      fun p => Real.exp (-2 * p.1 ^ 2) * Real.exp (-2 * p.2 ^ 2) from funext fun p => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e, Real.norm_eq_abs, sq_abs, mul_add, Real.exp_add]]
  rw [Measure.volume_eq_prod, integral_prod_mul (f := fun x : ℝ => Real.exp (-2 * x ^ 2))
    (g := fun y : ℝ => Real.exp (-2 * y ^ 2)), integral_gaussian]
  exact Real.mul_self_sqrt (by positivity)

/-- Non-vacuity witness for `timedep_weak_eq_zero_of_strong`: in dimension `n = 2` on `[0, 1]`
with `σ = 1`, `V = quadPotential 1`, and `W = quadKernel`, the stationary 2D Gaussian equilibrium
`ρ(t, x) = (π / 2)⁻¹ exp(-2 ‖x‖²)` satisfies every hypothesis of `timedep_weak_eq_zero_of_strong`
against any space-time plane-wave test function `spaceTimePlaneWave w κ b`. -/
theorem timedep_weak_eq_zero_of_strong_witness
    (w : EuclideanSpace ℝ (Fin 2)) (κ b : ℝ) :
    let ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x => (Real.pi / 2)⁻¹ * Real.exp (-2 * ‖x‖ ^ 2)
    timeWeakResidual 1 1 (quadPotential 1) quadKernel (spaceTimePlaneWave w κ b)
      (fun t x => κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b)) (fun t => densityMeasure (ρ t)) = 0 := by
  intro ρ
  let c : ℝ := (Real.pi / 2)⁻¹
  let ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => c * Real.exp (-2 * ‖x‖ ^ 2)
  have hρ_eq : ∀ t, ρ t = ρ₀ := fun _ => rfl
  have hρ₀_nonneg : ∀ x, 0 ≤ ρ₀ x := fun x => by positivity
  have hρ₀_cont2 : ContDiff ℝ 2 ρ₀ :=
    contDiff_const.mul ((contDiff_const.mul (contDiff_norm_sq ℝ)).exp)
  have hρ₀_diff : ∀ x, DifferentiableAt ℝ ρ₀ x := hρ₀_cont2.differentiable (by norm_num)
  have hgrad_ρ₀ : ∀ x, gradient ρ₀ x = (-4 * ρ₀ x) • x := fun x => by
    have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) => -2 * ‖y‖ ^ 2) ((-4 : ℝ) • x) x :=
      by simpa [show (-4 : ℝ) / 2 = -2 by norm_num, add_zero] using
        TauCeti.hasGradientAt_mul_norm_sq_add (-4 : ℝ) 0 x
    rw [show ρ₀ = c • (Real.exp ∘ fun y : EuclideanSpace ℝ (Fin 2) => -2 * ‖y‖ ^ 2) from rfl,
      TauCeti.gradient_const_smul, ((Real.hasDerivAt_exp _).comp_hasGradientAt hg).gradient,
      smul_smul, smul_smul]
    congr 1
    simp only [starRingEnd_apply, star_trivial, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    ring
  have hfderiv_ρ₀ : ∀ x v, fderiv ℝ ρ₀ x v = ρ₀ x * (-4 * ⟪x, v⟫_ℝ) := fun x v => by
    rw [← inner_gradient_left, hgrad_ρ₀ x, real_inner_smul_left]; ring
  have hfderiv2_ρ₀ : ∀ x e, fderiv ℝ (fun y => fderiv ℝ ρ₀ y e) x e =
      ρ₀ x * (16 * ⟪x, e⟫_ℝ ^ 2 - 4 * ‖e‖ ^ 2) := fun x e => by
    rw [show (fun y => fderiv ℝ ρ₀ y e) = (fun y => -4 * ρ₀ y) * ⇑(_root_.innerSL ℝ e) from
      funext fun y => by rw [Pi.mul_apply, hfderiv_ρ₀ y e, innerSL_apply_apply,
        real_inner_comm]; ring]
    rw [(((hρ₀_diff x).hasFDerivAt.const_mul (-4)).mul (_root_.innerSL ℝ e).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, hfderiv_ρ₀ x e,
      real_inner_comm e x, real_inner_self_eq_norm_sq]; ring
  have hρ₀_int : ∫ x, ρ₀ x = 1 := by
    rw [show ρ₀ = fun x => c * Real.exp (-2 * ‖x‖ ^ 2) from rfl, integral_const_mul,
      integral_exp_neg_two_fin2]; exact inv_mul_cancel₀ (by positivity)
  have hρ₀_mom : Integrable (fun y => ρ₀ y • y) := by
    refine ((integrable_norm_pow_mul_exp_neg_two 1).const_mul c).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun y => ?_)
    rw [pow_one, norm_smul, Real.norm_of_nonneg (hρ₀_nonneg y)]
    exact le_of_eq (by dsimp only [ρ₀]; ring)
  have hmean : meanPosition (densityMeasure ρ₀) = 0 := by
    rw [meanPosition_def, integral_densityMeasure hρ₀_cont2.continuous.aemeasurable hρ₀_nonneg]
    have hneg : ∫ y, ρ₀ y • y = -∫ y, ρ₀ y • y := by
      nth_rw 1 [← (Measure.measurePreserving_neg volume).integral_comp
        (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding (fun y => ρ₀ y • y)]
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) => ρ₀ (-y) • (-y)) = fun y => -(ρ₀ y • y) by
        ext y; simp [ρ₀], integral_neg]
    exact (smul_eq_zero.mp (by rw [two_smul ℝ]; nth_rw 2 [hneg]; exact add_neg_cancel _ :
      (2 : ℝ) • ∫ y, ρ₀ y • y = 0)).resolve_left two_ne_zero
  have hV_eq : ∀ x : EuclideanSpace ℝ (Fin 2), gradient (quadPotential 1) x = x :=
    fun x => by simp [gradient_quadPotential]
  have hW_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      interactionForce quadKernel (densityMeasure ρ₀) x = x := fun x => by
    rw [quadratic_interaction_integral_density ρ₀ hρ₀_nonneg hρ₀_int hρ₀_mom x, hmean, sub_zero]
  have hpde : ∀ x, (0 : ℝ) = fokkerPlanckRhs (quadPotential 1) quadKernel 1 ρ₀ x := fun x => by
    have hflux : (fun y => ρ₀ y • mckeanVlasovDrift (quadPotential 1) quadKernel
        (densityMeasure ρ₀) y) = fun y => ((1 : ℝ) ^ 2 / 2) • gradient ρ₀ y := funext fun y => by
      rw [mckeanVlasovDrift_def, hV_eq y, hW_eq y, show (-y - y : EuclideanSpace ℝ (Fin 2)) =
        (-2 : ℝ) • y from by module, hgrad_ρ₀ y, smul_smul, smul_smul]; congr 1; ring
    have hgrad_diff : DifferentiableAt ℝ (gradient ρ₀) x := by
      rw [show gradient ρ₀ = fun y => (-4 * ρ₀ y) • y from funext hgrad_ρ₀]
      exact ((hρ₀_diff x).const_mul (-4)).smul differentiableAt_id
    rw [fokkerPlanckRhs_def, hflux, EuclideanSpace.divergence_const_smul,
      divergence_gradient_eq_laplacian hgrad_diff]; ring
  have hψ_x : ∀ t, ContDiff ℝ 2 (spaceTimePlaneWave w κ b t) := fun t => by
    rw [show spaceTimePlaneWave w κ b t =
        fun x => Real.sin ((_root_.innerSL ℝ w) x + κ * t + b) from
      funext fun x => spaceTimePlaneWave_def w κ b t x]
    exact (((_root_.innerSL ℝ w).contDiff.add contDiff_const).add contDiff_const).sin
  have hfderiv_ψ : ∀ t x e, fderiv ℝ (spaceTimePlaneWave w κ b t) x e =
      Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, e⟫_ℝ := fun t x e => by
    rw [← inner_gradient_left, gradient_spaceTimePlaneWave, real_inner_smul_left]
  have hfderiv2_ψ : ∀ t x e, fderiv ℝ (fun y => fderiv ℝ (spaceTimePlaneWave w κ b t) y e) x e =
      -Real.sin (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, e⟫_ℝ ^ 2 := fun t x e => by
    rw [show (fun y => fderiv ℝ (spaceTimePlaneWave w κ b t) y e) =
        fun y => (Real.cos ∘ fun x => (_root_.innerSL ℝ w) x + (κ * t + b)) y * ⟪w, e⟫_ℝ from
      funext fun y => by rw [hfderiv_ψ t y e, Function.comp_apply, innerSL_apply_apply, add_assoc]]
    rw [(((Real.hasDerivAt_cos (⟪w, x⟫_ℝ + (κ * t + b))).comp_hasFDerivAt x
      ((_root_.innerSL ℝ w).hasFDerivAt.add_const (κ * t + b))).mul_const ⟪w, e⟫_ℝ).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, add_assoc]; ring
  have hfderiv_J : ∀ x e : EuclideanSpace ℝ (Fin 2),
      ⟪fderiv ℝ (fun y => ρ₀ y • y) x e, e⟫_ℝ = ρ₀ x * (‖e‖ ^ 2 - 4 * ⟪x, e⟫_ℝ ^ 2) := fun x e => by
    rw [show (fun y => ρ₀ y • y) = ρ₀ • id from rfl,
      ((hρ₀_diff x).hasFDerivAt.smul (hasFDerivAt_id x)).fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_apply, id_eq, inner_add_left, real_inner_smul_left, hfderiv_ρ₀ x e,
      real_inner_self_eq_norm_sq]; ring
  have hinner_e : ∀ (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)),
      |⟪u, EuclideanSpace.single i (1 : ℝ)⟫_ℝ| ≤ ‖u‖ := fun i u =>
    (abs_real_inner_le_norm u _).trans_eq (by simp [PiLp.norm_single])
  have hxy_le : ∀ (i : Fin 2) (k : ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      |k * ⟪y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ| ≤ |k| + |k| * ‖y‖ ^ 2 := fun i k y => by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left ((hinner_e i y).trans
      (show ‖y‖ ≤ 1 + ‖y‖ ^ 2 from by nlinarith [sq_nonneg (‖y‖ - 1 / 2)]))
        (abs_nonneg k)).trans_eq (by ring)
  have hxy_sq : ∀ (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      ⟪y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := fun i y => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hinner_e i y) 2
  have : IsProbabilityMeasure (densityMeasure ρ₀) :=
    isProbabilityMeasure_densityMeasure hρ₀_nonneg hρ₀_int
  have hW_int : ∀ x, Integrable (fun y => gradient quadKernel (x - y)) (densityMeasure ρ₀) := by
    intro x
    simp_rw [gradient_quadKernel]
    exact (integrable_const x).sub
      ((integrable_densityMeasure_iff hρ₀_cont2.continuous.aemeasurable hρ₀_nonneg id).2 hρ₀_mom)
  have hii : ∀ (F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (A B : ℝ),
      (∀ t, Continuous (F t)) → (∀ x, Continuous (fun t => F t x)) →
      (∀ t x, |F t x| ≤ A + B * ‖x‖ ^ 2) →
      IntervalIntegrable (fun t => ∫ x, F t x ∂(densityMeasure ρ₀)) volume 0 1 := by
    intro F A B hFt hFx hFb
    simp_rw [integral_densityMeasure hρ₀_cont2.continuous.aemeasurable hρ₀_nonneg, smul_eq_mul]
    exact (continuous_of_dominated
      (fun t => (hρ₀_cont2.continuous.mul (hFt t)).aestronglyMeasurable)
      (fun t => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (hρ₀_nonneg x)]
        exact (mul_le_mul_of_nonneg_left (hFb t x) (hρ₀_nonneg x)).trans_eq (by
          simp only [Pi.add_apply, pow_zero, one_mul]; dsimp only [ρ₀]; ring))
      (((integrable_norm_pow_mul_exp_neg_two 0).const_mul (c * A)).add
        ((integrable_norm_pow_mul_exp_neg_two 2).const_mul (c * B)))
      (Filter.Eventually.of_forall fun x => continuous_const.mul (hFx x))).intervalIntegrable 0 1
  have hEV_ii := hii (fun t x => ⟪gradient (spaceTimePlaneWave w κ b t) x,
      gradient (quadPotential 1) x⟫_ℝ) ‖w‖ ‖w‖
    (fun t => by simp_rw [gradient_spaceTimePlaneWave, hV_eq]; fun_prop)
    (fun x => by simp_rw [gradient_spaceTimePlaneWave, hV_eq]; fun_prop) fun t x => by
      rw [gradient_spaceTimePlaneWave, hV_eq, real_inner_smul_left, abs_mul]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        ((abs_real_inner_le_norm w x).trans (mul_le_mul_of_nonneg_left
          (show ‖x‖ ≤ 1 + ‖x‖ ^ 2 from by nlinarith [sq_nonneg (‖x‖ - 1 / 2)])
          (norm_nonneg w)))).trans_eq (by ring)
  have hEW_ii : IntervalIntegrable (fun t => ∫ x, ∫ y,
      ⟪gradient (spaceTimePlaneWave w κ b t) x, gradient quadKernel (x - y)⟫_ℝ
        ∂(densityMeasure ρ₀) ∂(densityMeasure ρ₀)) volume 0 1 :=
    hEV_ii.congr fun t _ => integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simpa only [← interactionForce_def, hW_eq x, hV_eq x, innerSL_apply_apply] using
        ((innerSL ℝ (gradient (spaceTimePlaneWave w κ b t) x)).integral_comp_comm
          (hW_int x)).symm)
  have hED_ii := hii (fun t x => Δ (spaceTimePlaneWave w κ b t) x) (‖w‖ ^ 2) 0
    (fun t => by simp_rw [laplacian_spaceTimePlaneWave]; fun_prop)
    (fun x => by simp_rw [laplacian_spaceTimePlaneWave]; fun_prop) fun t x => by
      rw [laplacian_spaceTimePlaneWave, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _),
        zero_mul, add_zero]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sin_le_one _)
  have hint_sin : ∀ t {q : EuclideanSpace ℝ (Fin 2) → ℝ} (A B : ℝ), Continuous q →
      (∀ x, |q x| ≤ A + B * ‖x‖ ^ 2) →
      Integrable (fun x => spaceTimePlaneWave w κ b t x * (ρ₀ x * q x)) :=
    fun t {_q} A B hq hqb => integrable_witness_prod 1 A B (hψ_x t).continuous hq
      (fun x => by rw [spaceTimePlaneWave_def]; exact Real.abs_sin_le_one _) hqb
  have hint_cos : ∀ t (i : Fin 2) {q : EuclideanSpace ℝ (Fin 2) → ℝ} (A B : ℝ), Continuous q →
      (∀ x, |q x| ≤ A + B * ‖x‖ ^ 2) →
      Integrable (fun x =>
        fderiv ℝ (spaceTimePlaneWave w κ b t) x (EuclideanSpace.single i 1) * (ρ₀ x * q x)) :=
    fun t i {_q} A B hq hqb => by
      simp_rw [hfderiv_ψ]
      exact integrable_witness_prod ‖w‖ A B (by fun_prop) hq (fun x => by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _)
          (Real.abs_cos_le_one _)).trans (hinner_e i w)) hqb
  have hJ_int : ∀ t i, Integrable (fun x => spaceTimePlaneWave w κ b t x *
      ⟪fderiv ℝ (fun y => ρ₀ y • y) x (EuclideanSpace.single i 1),
        EuclideanSpace.single i 1⟫_ℝ) := fun t i => by
    simp_rw [hfderiv_J]; refine hint_sin t 1 4 (by fun_prop) fun x => ?_
    simp only [PiLp.norm_single, norm_one, one_pow]
    exact abs_le.mpr ⟨by nlinarith [hxy_sq i x],
      by nlinarith [sq_nonneg ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ, sq_nonneg ‖x‖]⟩
  have hP_int : ∀ t i, Integrable (fun x =>
      fderiv ℝ (spaceTimePlaneWave w κ b t) x (EuclideanSpace.single i 1) *
        ⟪ρ₀ x • x, EuclideanSpace.single i 1⟫_ℝ) := fun t i => by
    simp_rw [real_inner_smul_left]; exact hint_cos t i 1 1 (by fun_prop)
      (fun x => by simpa using hxy_le i 1 x)
  have hL_int : ∀ t i, Integrable (fun x => spaceTimePlaneWave w κ b t x *
      ⟪ρ₀ x • x, EuclideanSpace.single i 1⟫_ℝ) := fun t i => by
    simp_rw [real_inner_smul_left]; exact hint_sin t 1 1 (by fun_prop)
      (fun x => by simpa using hxy_le i 1 x)
  exact timedep_weak_eq_zero_of_strong 1 1 (quadPotential 1) quadKernel
    (spaceTimePlaneWave w κ b) (fun t x => κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b))
    ρ (fun _ _ => (0 : ℝ)) (fun _ _ x => hρ₀_nonneg x) (fun _ _ x => hpde x)
    (fun x t _ => hasDerivAt_spaceTimePlaneWave_time w κ b t x)
    (fun x t _ => hasDerivAt_const t (ρ₀ x)) (fun t _ => hψ_x t) (fun _ _ => hρ₀_cont2)
    (fun x => by rw [show gradient (quadPotential 1 : EuclideanSpace ℝ (Fin 2) → ℝ) = id from
      funext hV_eq]; exact differentiableAt_id)
    (fun t _ x => by rw [show interactionForce quadKernel (densityMeasure (ρ t)) = id from
      funext fun y => by rw [hρ_eq t, hW_eq y]; rfl]; exact differentiableAt_id)
    (fun _ _ x => hW_int x)
    (fun t _ i => by simp_rw [hV_eq]; exact hJ_int t i)
    (fun t _ i => by simp_rw [hV_eq]; exact hP_int t i)
    (fun t _ i => by simp_rw [hV_eq]; exact hL_int t i)
    (fun t _ i => by simp_rw [hρ_eq, hW_eq]; exact hJ_int t i)
    (fun t _ i => by simp_rw [hρ_eq, hW_eq]; exact hP_int t i)
    (fun t _ i => by simp_rw [hρ_eq, hW_eq]; exact hL_int t i)
    (fun t _ i => by
      have h_eq : (fun x => fderiv ℝ (spaceTimePlaneWave w κ b t) x (EuclideanSpace.single i 1) *
          fderiv ℝ (ρ t) x (EuclideanSpace.single i 1)) =
        fun x => fderiv ℝ (spaceTimePlaneWave w κ b t) x (EuclideanSpace.single i 1) *
          (ρ₀ x * (-4 * ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)) :=
        funext fun x => by rw [hρ_eq t, hfderiv_ρ₀]
      rw [h_eq]
      exact hint_cos t i 4 4 (by fun_prop) (fun x => by simpa using hxy_le i (-4) x))
    (fun t _ i => by
      have h_eq : (fun x => spaceTimePlaneWave w κ b t x *
          fderiv ℝ (ρ t) x (EuclideanSpace.single i 1)) =
        fun x => spaceTimePlaneWave w κ b t x *
          (ρ₀ x * (-4 * ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)) :=
        funext fun x => by rw [hρ_eq t, hfderiv_ρ₀]
      rw [h_eq]
      exact hint_sin t 4 4 (by fun_prop) (fun x => by simpa using hxy_le i (-4) x))
    (fun t _ i => by
      have h_eq : (fun x => ρ t x *
          fderiv ℝ (spaceTimePlaneWave w κ b t) x (EuclideanSpace.single i 1)) =
        fun x => fderiv ℝ (spaceTimePlaneWave w κ b t) x (EuclideanSpace.single i 1) *
          (ρ₀ x * 1) :=
        funext fun x => by rw [hρ_eq t]; ring
      rw [h_eq]
      exact hint_cos t i 1 0 continuous_const (fun _ => by norm_num))
    (fun t _ i => by
      have h_eq : (fun x => spaceTimePlaneWave w κ b t x *
          fderiv ℝ (fun y => fderiv ℝ (ρ t) y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) =
        fun x => spaceTimePlaneWave w κ b t x *
          (ρ₀ x * (16 * ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ^ 2 -
            4 * ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2)) :=
        funext fun x => by rw [hρ_eq t, hfderiv2_ρ₀]
      rw [h_eq]
      refine hint_sin t 4 16 (by fun_prop) fun x => ?_
      simp only [PiLp.norm_single, norm_one, one_pow]
      exact abs_le.mpr ⟨by nlinarith [hxy_sq i x], by nlinarith [hxy_sq i x]⟩)
    (fun t _ i => by
      have h_eq : (fun x => ρ t x *
          fderiv ℝ (fun y => fderiv ℝ (spaceTimePlaneWave w κ b t) y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) =
        fun x => (-Real.sin (⟪w, x⟫_ℝ + κ * t + b) *
          ⟪w, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ^ 2) * (ρ₀ x * 1) :=
        funext fun x => by rw [hρ_eq t, hfderiv2_ψ]; ring
      rw [h_eq]
      exact integrable_witness_prod (‖w‖ ^ 2) 1 0 (by fun_prop) continuous_const (fun x => by
        rw [abs_mul, abs_neg, abs_pow]; exact (mul_le_of_le_one_left (sq_nonneg _)
          (Real.abs_sin_le_one _)).trans (pow_le_pow_left₀ (abs_nonneg _) (hinner_e i w) 2))
        (fun _ => by norm_num))
    (by
      have h_eq : (fun x => spaceTimePlaneWave w κ b 0 x * ρ 0 x) =
          fun x => spaceTimePlaneWave w κ b 0 x * (ρ₀ x * 1) :=
        funext fun x => by rw [hρ_eq 0]; ring
      rw [h_eq]
      exact hint_sin 0 1 0 continuous_const (fun _ => by norm_num))
    (by
      have h_eq : (fun x => spaceTimePlaneWave w κ b 1 x * ρ 1 x) =
          fun x => spaceTimePlaneWave w κ b 1 x * (ρ₀ x * 1) :=
        funext fun x => by rw [hρ_eq 1]; ring
      rw [h_eq]
      exact hint_sin 1 1 0 continuous_const (fun _ => by norm_num))
    ((integrable_zero (ℝ × EuclideanSpace ℝ (Fin 2)) ℝ
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume)).congr
      (Filter.Eventually.of_forall fun _ => (mul_zero _).symm))
    (by
      have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Set.uIoc_of_le zero_le_one, Real.volume_Ioc]; simp⟩
      refine ((integrable_const (|κ| * c)).mul_prod (integrable_norm_pow_mul_exp_neg_two 0)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry, ρ, c]
      simp only [Real.norm_eq_abs, pow_zero, one_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (Real.pi / 2)⁻¹),
        abs_of_nonneg (Real.exp_pos _).le, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)) (abs_nonneg κ))
    (fun x => Continuous.intervalIntegrable (by fun_prop) 0 1)
    (fun _ => intervalIntegrable_const) hEV_ii hEW_ii hED_ii

/-- Closed-form space-time weak residual for the plane-wave test function
`ψ(t, x) = sin(⟨w, x⟩ + κ t + b)` (`eq:pwderiv_t`, `eq:weaktime`). -/
theorem spaceTimePlaneWave_timeWeakResidual {n : ℕ}
    (T σ : ℝ) (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (κ b : ℝ) (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) :
    timeWeakResidual T σ V W (spaceTimePlaneWave w κ b)
        (fun t x => κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b)) μ =
      (∫ x, Real.sin (⟪w, x⟫_ℝ + κ * T + b) ∂(μ T)) -
        (∫ x, Real.sin (⟪w, x⟫_ℝ + b) ∂(μ 0)) -
        κ * (∫ t in (0 : ℝ)..T, ∫ x, Real.cos (⟪w, x⟫_ℝ + κ * t + b) ∂(μ t)) +
        (∫ t in (0 : ℝ)..T,
          ∫ x, Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, gradient V x⟫_ℝ ∂(μ t)) +
        (∫ t in (0 : ℝ)..T,
          ∫ x, ∫ y, Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, gradient W (x - y)⟫_ℝ
            ∂(μ t) ∂(μ t)) +
        (σ ^ 2 * ‖w‖ ^ 2 / 2) *
          (∫ t in (0 : ℝ)..T, ∫ x, Real.sin (⟪w, x⟫_ℝ + κ * t + b) ∂(μ t)) := by
  have hET : timeTerminalTerm (spaceTimePlaneWave w κ b) T (μ T) =
      ∫ x, Real.sin (⟪w, x⟫_ℝ + κ * T + b) ∂(μ T) := by
    simp [timeTerminalTerm_def, spaceTimePlaneWave_def]
  have hE0 : timeInitialTerm (spaceTimePlaneWave w κ b) (μ 0) =
      ∫ x, Real.sin (⟪w, x⟫_ℝ + b) ∂(μ 0) := by
    simp [timeInitialTerm_def, spaceTimePlaneWave_def]
  have hEt : timeDerivTerm (fun t x => κ * Real.cos (⟪w, x⟫_ℝ + κ * t + b)) μ T =
      κ * ∫ t in (0 : ℝ)..T, ∫ x, Real.cos (⟪w, x⟫_ℝ + κ * t + b) ∂(μ t) := by
    rw [timeDerivTerm_def]; simp_rw [integral_const_mul, intervalIntegral.integral_const_mul]
  have hEV : timeEnergyV V (spaceTimePlaneWave w κ b) μ T =
      ∫ t in (0 : ℝ)..T, ∫ x, Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, gradient V x⟫_ℝ ∂(μ t) := by
    rw [timeEnergyV_def]; simp_rw [gradient_spaceTimePlaneWave, real_inner_smul_left]
  have hEW : timeEnergyW W (spaceTimePlaneWave w κ b) μ T =
      ∫ t in (0 : ℝ)..T,
        ∫ x, ∫ y, Real.cos (⟪w, x⟫_ℝ + κ * t + b) * ⟪w, gradient W (x - y)⟫_ℝ ∂(μ t) ∂(μ t) := by
    rw [timeEnergyW_def]; simp_rw [gradient_spaceTimePlaneWave, real_inner_smul_left]
  have hED : timeEnergyD σ (spaceTimePlaneWave w κ b) μ T =
      -(σ ^ 2 * ‖w‖ ^ 2 / 2) *
        ∫ t in (0 : ℝ)..T, ∫ x, Real.sin (⟪w, x⟫_ℝ + κ * t + b) ∂(μ t) := by
    rw [timeEnergyD_def]
    simp_rw [laplacian_spaceTimePlaneWave, integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [timeWeakResidual_def, hET, hE0, hEt, hEV, hEW, hED]; ring

/-- If the space-time weak residual vanishes for each test function `ψ k`, then the adversarial
`timeWeakLoss` vanishes. -/
theorem timeWeakLoss_eq_zero_of_timeWeakResidual {n K : ℕ} [NeZero K]
    (T σ : ℝ) (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ ψt : Fin K → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n)))
    (hres : ∀ k : Fin K, timeWeakResidual T σ V W (ψ k) (ψt k) μ = 0) :
    timeWeakLoss (fun k => timeTerminalTerm (ψ k) T (μ T))
      (fun k => timeInitialTerm (ψ k) (μ 0)) (fun k => timeDerivTerm (ψt k) μ T)
      (fun k => timeEnergyV V (ψ k) μ T) (fun k => timeEnergyW W (ψ k) μ T)
      (fun k => timeEnergyD σ (ψ k) μ T) = 0 := by
  rw [timeWeakLoss_eq_zero_iff]
  intro k
  rw [← timeWeakResidual_def]
  exact hres k

end Papers.arxiv_2603_16186
