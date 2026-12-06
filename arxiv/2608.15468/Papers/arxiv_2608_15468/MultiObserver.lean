module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Santos, Kurios Iuri Pinheiro de
   Melo Queiroz, Samaherni Morais Dias, Tiago Roux Oliveira, "Multi-Observer Output Feedback
   Stabilization of a Class of Uncertain Nonminimum-Phase Systems", arXiv:2608.15468 (v1),
   https://arxiv.org/abs/2608.15468v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HurwitzISS
public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2608_15468.NormalForm

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Multi-Observer Design for State and Uncertainty Estimation

Formalization of Sections 4.1 and 4.2 (equations `(13)`--`(34)`) of:
Roberto Santos, Kurios Iuri Pinheiro de Melo Queiroz, Samaherni Morais Dias, and
Tiago Roux Oliveira, *"Multi-Observer Output Feedback Stabilization of a Class of Uncertain
Nonminimum-Phase Systems"*, `arXiv:2608.15468v1` (2026), under standard Lean axioms.

## Main declarations

* `lumpedUncertainty`, `lumpedUncertainty_def`, `lumpedUncertainty_apply`,
  `yDeriv_eq_nominal_add_lumpedUncertainty`, `exists_uncertainty_bound_of_isCompact`,
  `abs_lumpedUncertainty_le`, `exists_lumpedUncertainty_bound_of_isCompact`,
  `IsUncertaintyModulation`: lumped uncertainty decomposition, compactness bounds, and uncertainty
  modulation inequality.
* `IsHighGainOutputObserver`, `IsHighGainOutputObserverAC`, `auxFilterVar`,
  `HasDerivAt.auxFilterVar`, `auxFilterVar_init_eq_zero`, `hasDerivAt_auxFilterVar`,
  `auxFilterVar_eq_variationOfConstants`, `auxFilterVar_eq_variationOfConstants_of_ac`,
  `abs_kp_mul_delta_add_auxFilterVar_le`, `abs_kp_mul_delta_add_auxFilterVar_le_of_ac`,
  `abs_kp_mul_delta_le_of_exp_decay`:
  high-gain output observer, auxiliary filter, exact filter ODE, and singular-perturbation bounds
  for smooth and Carathéodory trajectories.
* `IsIdealReducedObserver`, `IsIdealReducedObserverAC`,
  `hasDerivWithinAt_sub_of_isIdealReducedObserver`, `hasDerivAt_sub_of_isIdealReducedObserver`,
  `exists_exp_decay_of_isIdealReducedObserver`,
  `isLinearCaratheodorySolFrom_sub_of_isIdealReducedObserverAC`,
  `exists_exp_decay_of_isIdealReducedObserverAC`,
  `IsSubstitutedReducedObserver`, `hasDerivWithinAt_sub_of_isSubstitutedReducedObserver`,
  `hasDerivAt_sub_of_isSubstitutedReducedObserver`,
  `hasDerivWithinAt_shiftedError_of_isSubstitutedReducedObserver`,
  `hasDerivAt_shiftedError_of_isSubstitutedReducedObserver`: ideal and substituted reduced-order
  observers, exponential error convergence, and shifted-error ODE.
* `section5Abar₁`, `section5Abar₁_def`, `section5Bbar₁`, `section5Bbar₁_def`,
  `section5ObserverGain`, `section5ObserverGain_def`, `section5ObserverGain_isHurwitzStable`,
  `section5MultiObserver_nonvacuity`, `auxFilterVar_sign_and_substitutedObserver_counterexample`:
  benchmark Hurwitz, non-vacuity, and discrepancy witnesses.

## Source correspondence

- Source file: `nonMinimum.tex` (`arXiv:2608.15468v1`).
- Section 4.1:
  - Equations `(13)`--`(16)`: `lumpedUncertainty`,
    `yDeriv_eq_nominal_add_lumpedUncertainty`, `abs_lumpedUncertainty_le`.
  - Assumption `(A3)`: `exists_uncertainty_bound_of_isCompact`,
    `exists_lumpedUncertainty_bound_of_isCompact`.
  - Equation `(17)`: `IsUncertaintyModulation`.
  - Equation `(18)`: `IsHighGainOutputObserver`,
    `IsHighGainOutputObserverAC`.
  - Equation `(19)`: `auxFilterVar`, `auxFilterVar_init_eq_zero`.
  - Equation `(20)`: `hasDerivAt_auxFilterVar`,
    `auxFilterVar_sign_and_substitutedObserver_counterexample`.
  - Equations `(21)`--`(22)`:
    `auxFilterVar_eq_variationOfConstants`, `auxFilterVar_eq_variationOfConstants_of_ac`,
    `abs_kp_mul_delta_add_auxFilterVar_le`, `abs_kp_mul_delta_add_auxFilterVar_le_of_ac`,
    `abs_kp_mul_delta_le_of_exp_decay`.
- Section 4.2:
  - Equations `(23)`--`(32)` and `(34)`: `IsIdealReducedObserver`, `IsIdealReducedObserverAC`,
    `hasDerivWithinAt_sub_of_isIdealReducedObserver`, `hasDerivAt_sub_of_isIdealReducedObserver`,
    `exists_exp_decay_of_isIdealReducedObserver`,
    `exists_exp_decay_of_isIdealReducedObserverAC`.
  - Equations `(33)`--`(34)`:
    `IsSubstitutedReducedObserver`, `hasDerivWithinAt_sub_of_isSubstitutedReducedObserver`,
    `hasDerivAt_sub_of_isSubstitutedReducedObserver`,
    `hasDerivWithinAt_shiftedError_of_isSubstitutedReducedObserver`,
    `hasDerivAt_shiftedError_of_isSubstitutedReducedObserver`,
    `auxFilterVar_sign_and_substitutedObserver_counterexample`.
- Section 5 (`Simulation Results`): `section5ObserverGain_isHurwitzStable`,
  `section5MultiObserver_nonvacuity`, `auxFilterVar_sign_and_substitutedObserver_counterexample`.

## Formalization Notes

In `nonMinimum.tex` (`arXiv:2608.15468v1`), Sections 4.1--4.2
contain two discrepancies in intermediate formulas:
1. **Sign of `Abar₁ (η - ηHat)` in eq. `(20)`**: differentiating
   `l = (yHat - y) / ε` gives `ε l' = -Abar₁ (η - ηHat) - k_p δ - l`, whereas eq. `(20)` writes
   `+Abar₁ (η - ηHat) - k_p δ - l`.
2. **Cancellation of observer error injection in eq. `(33)`**:
   substituting `l` for `-k_p δ` in eq. `(32)` cancels
   `-L Abar₁ (η - ηHat)` because `l + k_p δ = -Abar₁ (η - ηHat) - ε l'`, changing the error ODE
   from `(η - ηHat)' = (A₀ - L Abar₁) (η - ηHat)` (eq. `(29)`) to
   `(η - ηHat)' = A₀ (η - ηHat) + ε l' L`.
-/

public section

namespace Papers.arxiv_2608_15468

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Section 4.1: Parametric Uncertainty Decomposition and Lumped Uncertainty -/

section LumpedUncertainty

/-- Lumped uncertainty `δ(η, y, t) = d(t) + (ΔA₁ η + ΔB₁ y) / k_p` combining external
disturbances and parametric uncertainties in the output equation. -/
@[nolint defsWithUnderscore]
noncomputable def lumpedUncertainty {m : ℕ} (k_p : ℝ) (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ)
    (ΔB₁ : ℝ) (d : ℝ → ℝ) (η : EuclideanSpace ℝ (Fin m)) (y t : ℝ) : ℝ :=
  d t + ((matCLM ΔA₁ η) 0 + ΔB₁ * y) / k_p

/-- Definitional unfolding of `lumpedUncertainty`. -/
theorem lumpedUncertainty_def {m : ℕ} (k_p : ℝ) (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ : ℝ)
    (d : ℝ → ℝ) (η : EuclideanSpace ℝ (Fin m)) (y t : ℝ) :
    lumpedUncertainty k_p ΔA₁ ΔB₁ d η y t = d t + ((matCLM ΔA₁ η) 0 + ΔB₁ * y) / k_p := by
  unfold lumpedUncertainty; rfl

/-- Evaluation of `lumpedUncertainty`. -/
@[simp, grind =] theorem lumpedUncertainty_apply {m : ℕ} (k_p : ℝ)
    (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ : ℝ) (d : ℝ → ℝ) (η : EuclideanSpace ℝ (Fin m))
    (y t : ℝ) :
    lumpedUncertainty k_p ΔA₁ ΔB₁ d η y t = d t + ((matCLM ΔA₁ η) 0 + ΔB₁ * y) / k_p := by
  unfold lumpedUncertainty; rfl

/-- Decomposition of `(Abar₁ + ΔA₁) η + (Bbar₁ + ΔB₁) y + k_p (u + d(t))` into nominal parameters
plus `k_p * lumpedUncertainty`. -/
theorem yDeriv_eq_nominal_add_lumpedUncertainty {m : ℕ} (Abar₁ ΔA₁ : Matrix (Fin 1) (Fin m) ℝ)
    (Bbar₁ ΔB₁ k_p : ℝ) (d : ℝ → ℝ) (η : EuclideanSpace ℝ (Fin m)) (y u t : ℝ)
    (hk_p : k_p ≠ 0) :
    (matCLM (Abar₁ + ΔA₁) η) 0 + (Bbar₁ + ΔB₁) * y + k_p * (u + d t) =
      (matCLM Abar₁ η) 0 + Bbar₁ * y + k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d η y t) := by
  simp only [lumpedUncertainty_apply, matCLM_add, add_apply, PiLp.add_apply]
  rw [mul_add k_p u (d t), mul_add k_p u _, mul_add k_p (d t) _, mul_div_cancel₀ _ hk_p]; ring

/-- Uniform norm bound on parametric uncertainties `(ΔA₁, ΔB₁) ∈ Ω` from compactness of `Ω`. -/
theorem exists_uncertainty_bound_of_isCompact {m : ℕ} {Ω : Set (Matrix (Fin 1) (Fin m) ℝ × ℝ)}
    (hΩ : IsCompactUncertaintySet Ω) :
    ∃ M_Δ ≥ 0, ∀ ΔA₁ ΔB₁, (ΔA₁, ΔB₁) ∈ Ω → ‖ΔA₁‖ ≤ M_Δ ∧ |ΔB₁| ≤ M_Δ := by
  rw [isCompactUncertaintySet_iff] at hΩ; obtain ⟨C, hC⟩ := hΩ.isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right C 0, fun ΔA₁ ΔB₁ hmem ↦ ?_⟩
  have hle : ‖(ΔA₁, ΔB₁)‖ ≤ max C 0 := (hC (ΔA₁, ΔB₁) hmem).trans (le_max_left C 0)
  rw [Prod.norm_def, Real.norm_eq_abs] at hle
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- Pointwise bound on `|lumpedUncertainty k_p ΔA₁ ΔB₁ d η y t|` for `k_p ≠ 0`. -/
theorem abs_lumpedUncertainty_le {m : ℕ} {k_p : ℝ} (_hk_p : k_p ≠ 0)
    (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ : ℝ) (d : ℝ → ℝ)
    (η : EuclideanSpace ℝ (Fin m)) (y t : ℝ) :
    |lumpedUncertainty k_p ΔA₁ ΔB₁ d η y t| ≤ |d t| + (‖ΔA₁‖ * ‖η‖ + |ΔB₁| * |y|) / |k_p| := by
  rw [lumpedUncertainty_apply]; refine (abs_add_le _ _).trans ?_
  rw [add_le_add_iff_left, abs_div]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg k_p)
  rw [abs_mul]; exact add_le_add (abs_rowMul_le ΔA₁ η) le_rfl

/-- Uniform bound on `|lumpedUncertainty|` from uniform disturbance boundedness and compactness of
`Ω` when `k_p ≠ 0`. -/
theorem exists_lumpedUncertainty_bound_of_isCompact {m : ℕ}
    {Ω : Set (Matrix (Fin 1) (Fin m) ℝ × ℝ)} (hΩ : IsCompactUncertaintySet Ω)
    {t₀ : ℝ} {d : ℝ → ℝ} (hd : IsUniformlyBoundedFrom t₀ d) {k_p : ℝ} (hk_p : k_p ≠ 0) :
    ∃ M_d ≥ 0, ∃ M_Δ ≥ 0, ∀ ΔA₁ ΔB₁, (ΔA₁, ΔB₁) ∈ Ω → ∀ t ≥ t₀,
      ∀ (η : EuclideanSpace ℝ (Fin m)) (y : ℝ),
        |lumpedUncertainty k_p ΔA₁ ΔB₁ d η y t| ≤ M_d + M_Δ * (‖η‖ + |y|) / |k_p| := by
  rw [isUniformlyBoundedFrom_iff] at hd; obtain ⟨M_d, hMd, hd_bound⟩ := hd
  obtain ⟨M_Δ, hMΔ, hΩ_bound⟩ := exists_uncertainty_bound_of_isCompact hΩ
  refine ⟨M_d, hMd, M_Δ, hMΔ, fun ΔA₁ ΔB₁ hmem t ht η y ↦ ?_⟩
  obtain ⟨hA₁, hB₁⟩ := hΩ_bound ΔA₁ ΔB₁ hmem
  refine (abs_lumpedUncertainty_le hk_p ΔA₁ ΔB₁ d η y t).trans ?_
  refine add_le_add (hd_bound t ht) (div_le_div_of_nonneg_right ?_ (abs_nonneg k_p))
  rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hA₁ (norm_nonneg η))
    (mul_le_mul_of_nonneg_right hB₁ (abs_nonneg y))

/-- Sliding-mode modulation lower bound `IsUncertaintyModulation` using the lumped uncertainty `δ`
with gain lower bound `k_min` and design margin `c`. -/
@[nolint defsWithUnderscore]
def IsUncertaintyModulation {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ k_p : ℝ)
    (d : ℝ → ℝ) (k_min c : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ) : Prop :=
  ∀ t η y, (‖Abar₁‖ * ‖η‖ + |Bbar₁| * |y| + ‖K * A₀‖ * ‖η‖ + ‖K * B₀‖ * |y|) / k_min +
    |lumpedUncertainty k_p ΔA₁ ΔB₁ d η y t| + c ≤ ρ t η y

/-- Definitional unfolding of `IsUncertaintyModulation`. -/
theorem isUncertaintyModulation_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ k_p : ℝ)
    (d : ℝ → ℝ) (k_min c : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ) :
    IsUncertaintyModulation A₀ B₀ Abar₁ Bbar₁ K ΔA₁ ΔB₁ k_p d k_min c ρ =
      (∀ t η y, (‖Abar₁‖ * ‖η‖ + |Bbar₁| * |y| + ‖K * A₀‖ * ‖η‖ + ‖K * B₀‖ * |y|) / k_min +
        |lumpedUncertainty k_p ΔA₁ ΔB₁ d η y t| + c ≤ ρ t η y) := by
  unfold IsUncertaintyModulation; rfl

/-- Characterization of `IsUncertaintyModulation`. -/
@[simp, grind =] theorem isUncertaintyModulation_iff {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ : ℝ}
    {K : Matrix (Fin 1) (Fin m) ℝ} {ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {ΔB₁ k_p : ℝ}
    {d : ℝ → ℝ} {k_min c : ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ} :
    IsUncertaintyModulation A₀ B₀ Abar₁ Bbar₁ K ΔA₁ ΔB₁ k_p d k_min c ρ ↔
      ∀ t η y, (‖Abar₁‖ * ‖η‖ + |Bbar₁| * |y| + ‖K * A₀‖ * ‖η‖ + ‖K * B₀‖ * |y|) / k_min +
        |lumpedUncertainty k_p ΔA₁ ΔB₁ d η y t| + c ≤ ρ t η y := by
  unfold IsUncertaintyModulation; exact Iff.rfl

end LumpedUncertainty

/-! ### Section 4.1: High-Gain Output Observer and Singular-Perturbation Filter -/

section HighGainOutputObserver

/-- Pointwise-differentiable high-gain output observer
`yHat' = Abar₁ ηHat + Bbar₁ y + k_p u - (yHat - y) / ε` on `[t₀, ∞)`. -/
@[nolint defsWithUnderscore]
def IsHighGainOutputObserver {m : ℕ} (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (u : ℝ → ℝ) (ε t₀ : ℝ) (yHat y : ℝ → ℝ) (ηHat : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ≥ t₀, HasDerivAt yHat
    ((matCLM Abar₁ (ηHat t)) 0 + Bbar₁ * y t + k_p * u t - (yHat t - y t) / ε) t

/-- Definitional unfolding of `IsHighGainOutputObserver`. -/
theorem isHighGainOutputObserver_def {m : ℕ} (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (u : ℝ → ℝ) (ε t₀ : ℝ) (yHat y : ℝ → ℝ) (ηHat : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsHighGainOutputObserver Abar₁ Bbar₁ k_p u ε t₀ yHat y ηHat =
      (∀ t ≥ t₀, HasDerivAt yHat
        ((matCLM Abar₁ (ηHat t)) 0 + Bbar₁ * y t + k_p * u t - (yHat t - y t) / ε) t) := by
  unfold IsHighGainOutputObserver; rfl

/-- Characterization of `IsHighGainOutputObserver`. -/
@[simp, grind =] theorem isHighGainOutputObserver_iff {m : ℕ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {u : ℝ → ℝ} {ε t₀ : ℝ} {yHat y : ℝ → ℝ}
    {ηHat : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsHighGainOutputObserver Abar₁ Bbar₁ k_p u ε t₀ yHat y ηHat ↔
      ∀ t ≥ t₀, HasDerivAt yHat
        ((matCLM Abar₁ (ηHat t)) 0 + Bbar₁ * y t + k_p * u t - (yHat t - y t) / ε) t := by
  unfold IsHighGainOutputObserver; exact Iff.rfl

/-- Carathéodory (locally absolutely continuous, almost-everywhere differentiable) high-gain
output observer on `[t₀, ∞)`. -/
@[nolint defsWithUnderscore]
def IsHighGainOutputObserverAC {m : ℕ} (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (u : ℝ → ℝ) (ε t₀ : ℝ) (yHat y : ℝ → ℝ) (ηHat : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ T > t₀, ODE.IsAbsolutelyContinuousOn yHat t₀ T) ∧
    ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      HasDerivAt yHat
        ((matCLM Abar₁ (ηHat t)) 0 + Bbar₁ * y t + k_p * u t - (yHat t - y t) / ε) t

/-- Definitional unfolding of `IsHighGainOutputObserverAC`. -/
theorem isHighGainOutputObserverAC_def {m : ℕ} (Abar₁ : Matrix (Fin 1) (Fin m) ℝ)
    (Bbar₁ k_p : ℝ) (u : ℝ → ℝ) (ε t₀ : ℝ) (yHat y : ℝ → ℝ)
    (ηHat : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsHighGainOutputObserverAC Abar₁ Bbar₁ k_p u ε t₀ yHat y ηHat =
      ((∀ T > t₀, ODE.IsAbsolutelyContinuousOn yHat t₀ T) ∧
        ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
          HasDerivAt yHat
            ((matCLM Abar₁ (ηHat t)) 0 + Bbar₁ * y t + k_p * u t - (yHat t - y t) / ε) t) := by
  unfold IsHighGainOutputObserverAC; rfl

/-- Characterization of `IsHighGainOutputObserverAC`. -/
@[simp, grind =] theorem isHighGainOutputObserverAC_iff {m : ℕ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ} {u : ℝ → ℝ} {ε t₀ : ℝ}
    {yHat y : ℝ → ℝ} {ηHat : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsHighGainOutputObserverAC Abar₁ Bbar₁ k_p u ε t₀ yHat y ηHat ↔
      (∀ T > t₀, ODE.IsAbsolutelyContinuousOn yHat t₀ T) ∧
        ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
          HasDerivAt yHat
            ((matCLM Abar₁ (ηHat t)) 0 + Bbar₁ * y t + k_p * u t - (yHat t - y t) / ε) t := by
  unfold IsHighGainOutputObserverAC; exact Iff.rfl

/-- Auxiliary filter variable `l = (yHat - y) / ε` estimating `-k_p δ`. -/
@[nolint defsWithUnderscore]
noncomputable def auxFilterVar (ε yHat y : ℝ) : ℝ := (yHat - y) / ε

/-- Definitional unfolding of `auxFilterVar`. -/
theorem auxFilterVar_def (ε yHat y : ℝ) : auxFilterVar ε yHat y = (yHat - y) / ε := by
  unfold auxFilterVar; rfl

/-- Evaluation of `auxFilterVar`. -/
@[simp, grind =]
theorem auxFilterVar_apply (ε yHat y : ℝ) : auxFilterVar ε yHat y = (yHat - y) / ε := by
  unfold auxFilterVar; rfl

/-- Derivative rule for `t ↦ auxFilterVar ε (yHat t) (y t)` when `ε ≠ 0`. -/
theorem HasDerivAt.auxFilterVar {yHat y : ℝ → ℝ} {yHat' y' t : ℝ} (ε : ℝ) (_hε : ε ≠ 0)
    (hyHat : HasDerivAt yHat yHat' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ auxFilterVar ε (yHat s) (y s)) ((yHat' - y') / ε) t := by
  simpa only [auxFilterVar_apply] using (hyHat.fun_sub hy).div_const ε

/-- Peaking-mitigation initialization: for `ε ≠ 0`, `yHat t₀ = y t₀` implies
`auxFilterVar ε (yHat t₀) (y t₀) = 0`. -/
theorem auxFilterVar_init_eq_zero {ε : ℝ} (_hε : ε ≠ 0) {yHat y : ℝ → ℝ} {t₀ : ℝ}
    (hinit : yHat t₀ = y t₀) :
    auxFilterVar ε (yHat t₀) (y t₀) = 0 := by rw [auxFilterVar_apply, hinit, sub_self, zero_div]

/-- Exact ODE `l' = -(Abar₁ (η - ηHat) + k_p δ + l) / ε` for `l(t) = auxFilterVar ε (yHat t) (y t)`
on `[t₀, ∞)` when `ε ≠ 0`. -/
theorem hasDerivAt_auxFilterVar {m : ℕ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ}
    {u δ : ℝ → ℝ} {ε t₀ : ℝ} {yHat y : ℝ → ℝ} {η ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hε : ε ≠ 0)
    (hy : ∀ s ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s + k_p * (u s + δ s)) s)
    (hyHat : IsHighGainOutputObserver Abar₁ Bbar₁ k_p u ε t₀ yHat y ηHat) {t : ℝ} (ht : t ≥ t₀) :
    HasDerivAt (fun s ↦ auxFilterVar ε (yHat s) (y s))
      (-((matCLM Abar₁ (η t - ηHat t)) 0 + k_p * δ t + auxFilterVar ε (yHat t) (y t)) / ε) t := by
  refine (HasDerivAt.auxFilterVar ε hε (hyHat t ht) (hy t ht)).congr_deriv ?_
  congr 1; rw [map_sub, PiLp.sub_apply, auxFilterVar_apply]; ring

private lemma integral_exp_neg_sub_div_self {ε a t : ℝ} (hε : ε ≠ 0) :
    (∫ τ in a..t, Real.exp (-(t - τ) / ε)) = ε * (1 - Real.exp (-(t - a) / ε)) := by
  have hF : ∀ τ ∈ uIcc a t,
      HasDerivAt (fun r : ℝ ↦ ε * Real.exp (-(t - r) / ε)) (Real.exp (-(t - τ) / ε)) τ :=
    fun τ _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -(t - r) / ε) (1 / ε) τ :=
        ((hasDerivAt_const τ t).fun_sub (hasDerivAt_id τ)).neg.div_const ε |>.congr_deriv (by ring)
      refine (hlin.exp.const_mul ε).congr_deriv ?_
      rw [mul_left_comm, mul_one_div_cancel hε, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (-(t - τ) / ε)).intervalIntegrable a t)]
  rw [sub_self, neg_zero, zero_div, Real.exp_zero]; ring

private lemma eq_variationOfConstants_of_hasDerivAt_sub_div {z g : ℝ → ℝ} {ε t₀ t : ℝ} (hε : ε ≠ 0)
    (ht : t₀ ≤ t) (hz_cont : ContinuousOn z (Icc t₀ t))
    (hz_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt z (g s - z s / ε) s)
    (hg_int : IntervalIntegrable g volume t₀ t) :
    z t = z t₀ * Real.exp (-(t - t₀) / ε) + ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * g τ := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (s / ε) * z s
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (s / ε)) := by fun_prop
  have hF_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt F (Real.exp (s / ε) * g s) s := fun s hs ↦ by
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (r / ε)) (Real.exp (s / ε) * (1 / ε)) s := by
      simpa using ((hasDerivAt_id s).div_const ε).exp
    refine (hexp_d.mul (hz_deriv s hs)).congr_deriv ?_; field_simp [hε]; ring
  have hftc : (∫ y in t₀..t, Real.exp (y / ε) * g y) = F t - F t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hexp_cont.continuousOn.mul hz_cont) hF_deriv (hg_int.continuousOn_mul hexp_cont.continuousOn)
  have hmul := congrArg (fun x : ℝ ↦ Real.exp (-t / ε) * x) hftc
  rw [← intervalIntegral.integral_const_mul] at hmul
  have hint_congr : (∫ τ in t₀..t, Real.exp (-t / ε) * (Real.exp (τ / ε) * g τ)) =
      ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * g τ :=
    intervalIntegral.integral_congr fun τ _ ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlhs : Real.exp (-t / ε) * (F t - F t₀) = z t - z t₀ * Real.exp (-(t - t₀) / ε) := by
    dsimp only [F]; rw [mul_sub]; congr 1
    · rw [← mul_assoc, ← Real.exp_add, ← add_div, neg_add_cancel, zero_div, Real.exp_zero, one_mul]
    · rw [mul_comm (Real.exp (t₀ / ε)) (z t₀), ← mul_assoc, mul_comm (Real.exp (-t / ε)) (z t₀),
        mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hint_congr, hlhs] at hmul; linarith

private lemma eq_variationOfConstants_of_isAbsolutelyContinuousOn {z g : ℝ → ℝ} {ε t₀ t : ℝ}
    (hε : ε ≠ 0) (ht : t₀ ≤ t) (hz_ac : ODE.IsAbsolutelyContinuousOn z t₀ t)
    (hz_deriv : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)), HasDerivAt z (g s - z s / ε) s)
    (hg_int : IntervalIntegrable g volume t₀ t) :
    z t = z t₀ * Real.exp (-(t - t₀) / ε) + ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * g τ := by
  obtain ⟨vz, hvz_int, hz_rep⟩ := hz_ac
  have hz_ac_int : AbsolutelyContinuousOnInterval z t₀ t :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hvz_int)).mpr hz_rep).1
  let φ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (p.1 / ε) * p.2
  have hφ_cd : ContDiff ℝ 1 φ :=
    ((Real.contDiff_exp.comp (contDiff_fst.div_const ε)).mul contDiff_snd)
  have hF_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (s / ε) * z s) t₀ t :=
    ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
      hz_ac_int).comp_of_contDiffAt (φ := φ) fun _ _ ↦ hφ_cd.contDiffAt
  have hF_deriv : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      HasDerivAt (fun r ↦ Real.exp (r / ε) * z r) (Real.exp (s / ε) * g s) s := by
    filter_upwards [hz_deriv] with s hzs
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (r / ε)) (Real.exp (s / ε) * (1 / ε)) s := by
      simpa using ((hasDerivAt_id s).div_const ε).exp
    refine (hexp_d.mul hzs).congr_deriv ?_; field_simp [hε]; ring
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (s / ε)) := by fun_prop
  have hh_int : IntegrableOn (fun s ↦ Real.exp (s / ε) * g s) (Icc t₀ t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp
      (hg_int.continuousOn_mul hexp_cont.continuousOn)
  have hF_eq :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht hh_int).mp
      ⟨hF_ac, hF_deriv⟩) t ⟨ht, le_rfl⟩
  have hftc : (∫ y in t₀..t, Real.exp (y / ε) * g y) =
      Real.exp (t / ε) * z t - Real.exp (t₀ / ε) * z t₀ := by linarith
  have hmul := congrArg (fun x : ℝ ↦ Real.exp (-t / ε) * x) hftc
  rw [← intervalIntegral.integral_const_mul] at hmul
  have hint_congr : (∫ τ in t₀..t, Real.exp (-t / ε) * (Real.exp (τ / ε) * g τ)) =
      ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * g τ :=
    intervalIntegral.integral_congr fun τ _ ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlhs : Real.exp (-t / ε) * (Real.exp (t / ε) * z t - Real.exp (t₀ / ε) * z t₀) =
      z t - z t₀ * Real.exp (-(t - t₀) / ε) := by
    rw [mul_sub]; congr 1
    · rw [← mul_assoc, ← Real.exp_add, ← add_div, neg_add_cancel, zero_div, Real.exp_zero, one_mul]
    · rw [mul_comm (Real.exp (t₀ / ε)) (z t₀), ← mul_assoc, mul_comm (Real.exp (-t / ε)) (z t₀),
        mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hint_congr, hlhs] at hmul; linarith

private lemma isAbsolutelyContinuousOn_sub_div_const {f g : ℝ → ℝ} {ε a b : ℝ}
    (hf : ODE.IsAbsolutelyContinuousOn f a b) (hg : ODE.IsAbsolutelyContinuousOn g a b) :
    ODE.IsAbsolutelyContinuousOn (fun s ↦ (f s - g s) / ε) a b := by
  obtain ⟨vf, hvf_int, hf_rep⟩ := hf
  obtain ⟨vg, hvg_int, hg_rep⟩ := hg
  refine ⟨fun s ↦ (vf s - vg s) / ε, (hvf_int.sub hvg_int).div_const ε, fun s hs ↦ ?_⟩
  dsimp only
  rw [hf_rep s hs, hg_rep s hs, intervalIntegral.integral_div, intervalIntegral.integral_sub
    (hvf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)))
    (hvg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)))]
  ring

private lemma isAbsolutelyContinuousOn_add_const_mul {f g : ℝ → ℝ} {c a b : ℝ}
    (hf : ODE.IsAbsolutelyContinuousOn f a b) (hg : ODE.IsAbsolutelyContinuousOn g a b) :
    ODE.IsAbsolutelyContinuousOn (fun s ↦ c * f s + g s) a b := by
  obtain ⟨vf, hvf_int, hf_rep⟩ := hf
  obtain ⟨vg, hvg_int, hg_rep⟩ := hg
  refine ⟨fun s ↦ c * vf s + vg s, (hvf_int.const_mul c).add hvg_int, fun s hs ↦ ?_⟩
  dsimp only
  rw [hf_rep s hs, hg_rep s hs, intervalIntegral.integral_add
    ((hvf_int.const_mul c).mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)))
    (hvg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2))),
    intervalIntegral.integral_const_mul]
  ring

/-- Variation-of-constants representation of `auxFilterVar ε (yHat t) (y t)` on `[t₀, ∞)` for
`ε > 0`. -/
theorem auxFilterVar_eq_variationOfConstants {m : ℕ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {u δ : ℝ → ℝ} {ε t₀ t : ℝ} {yHat y : ℝ → ℝ}
    {η ηHat : ℝ → EuclideanSpace ℝ (Fin m)} (hε : 0 < ε) (ht : t₀ ≤ t)
    (hy : ∀ s ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s + k_p * (u s + δ s)) s)
    (hyHat : IsHighGainOutputObserver Abar₁ Bbar₁ k_p u ε t₀ yHat y ηHat)
    (hη : ContinuousOn η (Icc t₀ t)) (hηHat : ContinuousOn ηHat (Icc t₀ t))
    (hδ : IntervalIntegrable δ volume t₀ t) :
    auxFilterVar ε (yHat t) (y t) =
      auxFilterVar ε (yHat t₀) (y t₀) * Real.exp (-(t - t₀) / ε) -
        (1 / ε) * ∫ τ in t₀..t,
          Real.exp (-(t - τ) / ε) * ((matCLM Abar₁ (η τ - ηHat τ)) 0 + k_p * δ τ) := by
  let l : ℝ → ℝ := fun s ↦ auxFilterVar ε (yHat s) (y s)
  let g : ℝ → ℝ := fun s ↦ -(1 / ε) * ((matCLM Abar₁ (η s - ηHat s)) 0 + k_p * δ s)
  have hl_cont : ContinuousOn l (Icc t₀ t) := fun s hs ↦
    (((hyHat s hs.1).continuousAt.sub (hy s hs.1).continuousAt).div_const ε).continuousWithinAt
  have hl_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt l (g s - l s / ε) s := fun s hs ↦
    (hasDerivAt_auxFilterVar hε.ne' hy hyHat hs.1.le).congr_deriv (by dsimp only [g, l]; ring)
  have hrow_cont : ContinuousOn (fun s ↦ (matCLM Abar₁ (η s - ηHat s)) 0) (Icc t₀ t) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn
      ((matCLM Abar₁).continuous.comp_continuousOn (hη.sub hηHat))
  have hg_int : IntervalIntegrable g volume t₀ t :=
    ((hrow_cont.const_mul (-(1 / ε))).intervalIntegrable_of_Icc ht |>.add
      (hδ.const_mul (-(1 / ε) * k_p))).congr fun s _ ↦ by dsimp only [g]; ring
  have hvoc := eq_variationOfConstants_of_hasDerivAt_sub_div hε.ne' ht hl_cont hl_deriv hg_int
  have hint : (∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * g τ) = -(1 / ε) *
      ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ((matCLM Abar₁ (η τ - ηHat τ)) 0 + k_p * δ τ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [g]; ring
  change l t = l t₀ * Real.exp (-(t - t₀) / ε) - _; rw [hvoc, hint]; ring

/-- Variation-of-constants representation of `auxFilterVar ε (yHat t) (y t)` for locally
absolutely continuous Carathéodory trajectories. -/
theorem auxFilterVar_eq_variationOfConstants_of_ac {m : ℕ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {u δ : ℝ → ℝ} {ε t₀ t : ℝ} {yHat y : ℝ → ℝ}
    {η ηHat : ℝ → EuclideanSpace ℝ (Fin m)} (hε : 0 < ε) (ht : t₀ ≤ t)
    (hy_ac : ODE.IsAbsolutelyContinuousOn y t₀ t)
    (hy_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      HasDerivAt y ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s + k_p * (u s + δ s)) s)
    (hyHat_ac : ODE.IsAbsolutelyContinuousOn yHat t₀ t)
    (hyHat_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      HasDerivAt yHat ((matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s + k_p * u s -
        (yHat s - y s) / ε) s)
    (hη : ContinuousOn η (Icc t₀ t)) (hηHat : ContinuousOn ηHat (Icc t₀ t))
    (hδ : IntervalIntegrable δ volume t₀ t) :
    auxFilterVar ε (yHat t) (y t) =
      auxFilterVar ε (yHat t₀) (y t₀) * Real.exp (-(t - t₀) / ε) -
        (1 / ε) * ∫ τ in t₀..t,
          Real.exp (-(t - τ) / ε) * ((matCLM Abar₁ (η τ - ηHat τ)) 0 + k_p * δ τ) := by
  let l : ℝ → ℝ := fun s ↦ auxFilterVar ε (yHat s) (y s)
  let g : ℝ → ℝ := fun s ↦ -(1 / ε) * ((matCLM Abar₁ (η s - ηHat s)) 0 + k_p * δ s)
  have hl_ac : ODE.IsAbsolutelyContinuousOn l t₀ t :=
    isAbsolutelyContinuousOn_sub_div_const hyHat_ac hy_ac
  have hl_deriv : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)), HasDerivAt l (g s - l s / ε) s := by
    filter_upwards [hy_ae, hyHat_ae] with s hys hyHats
    refine (HasDerivAt.auxFilterVar ε hε.ne' hyHats hys).congr_deriv ?_
    dsimp only [g, l]
    rw [map_sub, PiLp.sub_apply, auxFilterVar_apply]
    ring
  have hrow_cont : ContinuousOn (fun s ↦ (matCLM Abar₁ (η s - ηHat s)) 0) (Icc t₀ t) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn
      ((matCLM Abar₁).continuous.comp_continuousOn (hη.sub hηHat))
  have hg_int : IntervalIntegrable g volume t₀ t :=
    ((hrow_cont.const_mul (-(1 / ε))).intervalIntegrable_of_Icc ht |>.add
      (hδ.const_mul (-(1 / ε) * k_p))).congr fun s _ ↦ by dsimp only [g]; ring
  have hvoc := eq_variationOfConstants_of_isAbsolutelyContinuousOn hε.ne' ht hl_ac hl_deriv hg_int
  have hint : (∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * g τ) = -(1 / ε) *
      ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ((matCLM Abar₁ (η τ - ηHat τ)) 0 + k_p * δ τ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [g]; ring
  change l t = l t₀ * Real.exp (-(t - t₀) / ε) - _; rw [hvoc, hint]; ring

/-- Helper: singular-perturbation bound expressed directly in terms of `l = auxFilterVar ε yHat y`
being locally absolutely continuous with a.e. filter ODE. -/
private lemma abs_kp_mul_delta_add_l_le_of_ac {m : ℕ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {k_p : ℝ} {δ : ℝ → ℝ} {ε t₀ M_δd t : ℝ} {yHat y : ℝ → ℝ}
    {η ηHat : ℝ → EuclideanSpace ℝ (Fin m)} (hε : 0 < ε) (ht : t₀ ≤ t)
    (hl_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ auxFilterVar ε (yHat s) (y s)) t₀ t)
    (hl_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      HasDerivAt (fun r ↦ auxFilterVar ε (yHat r) (y r))
        (-((matCLM Abar₁ (η s - ηHat s)) 0 + k_p * δ s + auxFilterVar ε (yHat s) (y s)) / ε) s)
    (hη : ContinuousOn η (Icc t₀ t)) (hηHat : ContinuousOn ηHat (Icc t₀ t))
    (hδ_ac : ODE.IsAbsolutelyContinuousOn δ t₀ t)
    (hδ_bound : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)), |deriv δ s| ≤ M_δd) :
    |k_p * δ t + auxFilterVar ε (yHat t) (y t)| ≤
      |k_p * δ t₀ + auxFilterVar ε (yHat t₀) (y t₀)| * Real.exp (-(t - t₀) / ε) +
        ε * |k_p| * M_δd * (1 - Real.exp (-(t - t₀) / ε)) +
        (‖Abar₁‖ / ε) * ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ‖η τ - ηHat τ‖ := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simp
  let l : ℝ → ℝ := fun s ↦ auxFilterVar ε (yHat s) (y s)
  let z : ℝ → ℝ := fun s ↦ k_p * δ s + l s
  let g : ℝ → ℝ := fun s ↦ k_p * deriv δ s - (1 / ε) * (matCLM Abar₁ (η s - ηHat s)) 0
  have hz_ac : ODE.IsAbsolutelyContinuousOn z t₀ t :=
    isAbsolutelyContinuousOn_add_const_mul hδ_ac hl_ac
  obtain ⟨vδ, hvδ_int, hδ_rep⟩ := hδ_ac
  have hδ_ae_deriv : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)), HasDerivAt δ (deriv δ s) s := by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht hvδ_int hδ_rep] with s hds
    rwa [hds.deriv]
  have hz_deriv : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)), HasDerivAt z (g s - z s / ε) s := by
    filter_upwards [hδ_ae_deriv, hl_ae] with s hds hls
    refine ((hds.const_mul k_p).add hls).congr_deriv ?_
    dsimp only [g, z, l]; ring
  have hderiv_δ_int : IntervalIntegrable (deriv δ) volume t₀ t := by
    refine hvδ_int.congr_ae ?_
    change ∀ᵐ s ∂(volume.restrict (uIoc t₀ t)), vδ s = deriv δ s
    rw [uIoc_of_le ht, ae_restrict_iff' measurableSet_Ioc]
    have hae_icc := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht hvδ_int hδ_rep
    rw [ae_restrict_iff' measurableSet_Icc] at hae_icc
    filter_upwards [hae_icc] with s hs hsmem
    exact (hs (Ioc_subset_Icc_self hsmem)).deriv.symm
  have hrow_cont : ContinuousOn (fun s ↦ (matCLM Abar₁ (η s - ηHat s)) 0) (Icc t₀ t) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn
      ((matCLM Abar₁).continuous.comp_continuousOn (hη.sub hηHat))
  have hg_int : IntervalIntegrable g volume t₀ t :=
    (hderiv_δ_int.const_mul k_p).sub ((hrow_cont.const_mul (1 / ε)).intervalIntegrable_of_Icc ht)
  have hvoc := eq_variationOfConstants_of_isAbsolutelyContinuousOn hε.ne' ht hz_ac hz_deriv hg_int
  have hexp_cont : Continuous (fun τ : ℝ ↦ Real.exp (-(t - τ) / ε)) := by fun_prop
  have hI1_int : IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) / ε) * (k_p * deriv δ τ))
      volume t₀ t := (hderiv_δ_int.const_mul k_p).continuousOn_mul hexp_cont.continuousOn
  have hI2_int : IntervalIntegrable (fun τ ↦
      Real.exp (-(t - τ) / ε) * ((1 / ε) * (matCLM Abar₁ (η τ - ηHat τ)) 0)) volume t₀ t :=
    (hexp_cont.continuousOn.mul (hrow_cont.const_mul (1 / ε))).intervalIntegrable_of_Icc ht
  have hvoc_split : z t = z t₀ * Real.exp (-(t - t₀) / ε) +
      (∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * (k_p * deriv δ τ)) -
      ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ((1 / ε) * (matCLM Abar₁ (η τ - ηHat τ)) 0) := by
    rw [hvoc, show (fun τ ↦ Real.exp (-(t - τ) / ε) * g τ) = fun τ ↦
      Real.exp (-(t - τ) / ε) * (k_p * deriv δ τ) -
      Real.exp (-(t - τ) / ε) * ((1 / ε) * (matCLM Abar₁ (η τ - ηHat τ)) 0) from
      funext fun τ ↦ by dsimp only [g]; ring,
      intervalIntegral.integral_sub hI1_int hI2_int, add_sub_assoc]
  have hterm1 : |z t₀ * Real.exp (-(t - t₀) / ε)| ≤ |z t₀| * Real.exp (-(t - t₀) / ε) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hterm2 : |∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * (k_p * deriv δ τ)| ≤
      ε * |k_p| * M_δd * (1 - Real.exp (-(t - t₀) / ε)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    have hdom : IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) / ε) * (|k_p| * M_δd))
        volume t₀ t := (hexp_cont.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc ht
    have hae_le : (fun τ ↦ |Real.exp (-(t - τ) / ε) * (k_p * deriv δ τ)|) ≤ᵐ[volume.restrict
        (Icc t₀ t)] fun τ ↦ Real.exp (-(t - τ) / ε) * (|k_p| * M_δd) := by
      filter_upwards [hδ_bound] with τ hτ
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hτ (abs_nonneg k_p)) (Real.exp_pos _).le
    refine (intervalIntegral.integral_mono_ae_restrict ht hI1_int.abs hdom hae_le).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, integral_exp_neg_sub_div_self hε.ne']; ring
  have hterm3 :
      |∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ((1 / ε) * (matCLM Abar₁ (η τ - ηHat τ)) 0)| ≤
        (‖Abar₁‖ / ε) * ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ‖η τ - ηHat τ‖ := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    have hdom : IntervalIntegrable (fun τ ↦
        (‖Abar₁‖ / ε) * (Real.exp (-(t - τ) / ε) * ‖η τ - ηHat τ‖)) volume t₀ t :=
      ((hexp_cont.continuousOn.mul (hη.sub hηHat).norm).const_mul
        (‖Abar₁‖ / ε)).intervalIntegrable_of_Icc ht
    refine (intervalIntegral.integral_mono_on ht hI2_int.abs hdom fun τ _ ↦ ?_).trans_eq
      (intervalIntegral.integral_const_mul _ _)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (one_div_pos.mpr hε)]
    calc Real.exp (-(t - τ) / ε) * (1 / ε * |(matCLM Abar₁ (η τ - ηHat τ)) 0|)
      _ ≤ Real.exp (-(t - τ) / ε) * (1 / ε * (‖Abar₁‖ * ‖η τ - ηHat τ‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (abs_rowMul_le Abar₁ (η τ - ηHat τ)) (one_div_pos.mpr hε).le) (Real.exp_pos _).le
      _ = (‖Abar₁‖ / ε) * (Real.exp (-(t - τ) / ε) * ‖η τ - ηHat τ‖) := by ring
  change |z t| ≤ _; rw [hvoc_split]
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hterm1 hterm2) hterm3)

/-- Singular-perturbation bound on `|k_p * δ t + auxFilterVar ε (yHat t) (y t)|` on `[t₀, ∞)`
for locally absolutely continuous Carathéodory trajectories with a.e. derivative bound
`|deriv δ s| ≤ M_δd`. -/
theorem abs_kp_mul_delta_add_auxFilterVar_le_of_ac {m : ℕ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {u δ : ℝ → ℝ} {ε t₀ M_δd t : ℝ} {yHat y : ℝ → ℝ}
    {η ηHat : ℝ → EuclideanSpace ℝ (Fin m)} (hε : 0 < ε) (ht : t₀ ≤ t)
    (hy_ac : ODE.IsAbsolutelyContinuousOn y t₀ t)
    (hy_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      HasDerivAt y ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s + k_p * (u s + δ s)) s)
    (hyHat_ac : ODE.IsAbsolutelyContinuousOn yHat t₀ t)
    (hyHat_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      HasDerivAt yHat ((matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s + k_p * u s -
        (yHat s - y s) / ε) s)
    (hη : ContinuousOn η (Icc t₀ t)) (hηHat : ContinuousOn ηHat (Icc t₀ t))
    (hδ_ac : ODE.IsAbsolutelyContinuousOn δ t₀ t)
    (hδ_bound : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)), |deriv δ s| ≤ M_δd) :
    |k_p * δ t + auxFilterVar ε (yHat t) (y t)| ≤
      |k_p * δ t₀ + auxFilterVar ε (yHat t₀) (y t₀)| * Real.exp (-(t - t₀) / ε) +
        ε * |k_p| * M_δd * (1 - Real.exp (-(t - t₀) / ε)) +
        (‖Abar₁‖ / ε) * ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ‖η τ - ηHat τ‖ := by
  have hl_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ auxFilterVar ε (yHat s) (y s)) t₀ t :=
    isAbsolutelyContinuousOn_sub_div_const hyHat_ac hy_ac
  have hl_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      HasDerivAt (fun r ↦ auxFilterVar ε (yHat r) (y r))
        (-((matCLM Abar₁ (η s - ηHat s)) 0 + k_p * δ s + auxFilterVar ε (yHat s) (y s)) / ε) s := by
    filter_upwards [hy_ae, hyHat_ae] with s hys hyHats
    refine (HasDerivAt.auxFilterVar ε hε.ne' hyHats hys).congr_deriv ?_
    rw [map_sub, PiLp.sub_apply, auxFilterVar_apply]; ring
  exact abs_kp_mul_delta_add_l_le_of_ac hε ht hl_ac hl_ae hη hηHat hδ_ac hδ_bound

/-- Singular-perturbation bound on `|k_p * δ t + auxFilterVar ε (yHat t) (y t)|` on `[t₀, ∞)`
for differentiable `δ` with `|deriv δ s| ≤ M_δd`. -/
theorem abs_kp_mul_delta_add_auxFilterVar_le {m : ℕ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {u δ : ℝ → ℝ} {ε t₀ M_δd t : ℝ} {yHat y : ℝ → ℝ}
    {η ηHat : ℝ → EuclideanSpace ℝ (Fin m)} (hε : 0 < ε)
    (hy : ∀ s ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s + k_p * (u s + δ s)) s)
    (hyHat : IsHighGainOutputObserver Abar₁ Bbar₁ k_p u ε t₀ yHat y ηHat)
    (hη : ContinuousOn η (Icc t₀ t)) (hηHat : ContinuousOn ηHat (Icc t₀ t))
    (hδ : DifferentiableOn ℝ δ (Ici t₀)) (hδ_bound : ∀ s ≥ t₀, |deriv δ s| ≤ M_δd) (ht : t₀ ≤ t) :
    |k_p * δ t + auxFilterVar ε (yHat t) (y t)| ≤
      |k_p * δ t₀ + auxFilterVar ε (yHat t₀) (y t₀)| * Real.exp (-(t - t₀) / ε) +
        ε * |k_p| * M_δd * (1 - Real.exp (-(t - t₀) / ε)) +
        (‖Abar₁‖ / ε) * ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ‖η τ - ηHat τ‖ := by
  let l : ℝ → ℝ := fun s ↦ auxFilterVar ε (yHat s) (y s)
  let vl : ℝ → ℝ := fun s ↦ -((matCLM Abar₁ (η s - ηHat s)) 0 + k_p * δ s + l s) / ε
  have hl_deriv : ∀ s ≥ t₀, HasDerivAt l (vl s) s := fun s hs ↦
    hasDerivAt_auxFilterVar hε.ne' hy hyHat hs
  have hδ_cont : ContinuousOn δ (Icc t₀ t) := hδ.continuousOn.mono Icc_subset_Ici_self
  have hl_cont : ContinuousOn l (Icc t₀ t) := fun s hs ↦
    (hl_deriv s hs.1).continuousAt.continuousWithinAt
  have hrow_cont : ContinuousOn (fun s ↦ (matCLM Abar₁ (η s - ηHat s)) 0) (Icc t₀ t) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn
      ((matCLM Abar₁).continuous.comp_continuousOn (hη.sub hηHat))
  have hvl_cont : ContinuousOn vl (Icc t₀ t) :=
    ((hrow_cont.add (continuousOn_const.mul hδ_cont)).add hl_cont).neg.div_const ε
  have hl_ac : ODE.IsAbsolutelyContinuousOn l t₀ t := by
    refine ⟨vl, hvl_cont.intervalIntegrable_of_Icc ht, fun s hs ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hl_deriv r (Icc_subset_Ici_self (uIcc_of_le hs.1 ▸ hr)))
      ((hvl_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
    linarith
  have hδ_ac : ODE.IsAbsolutelyContinuousOn δ t₀ t := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact ⟨fun _ ↦ 0, intervalIntegrable_const, fun s hs ↦ by
        obtain rfl : s = t₀ := le_antisymm hs.2 hs.1; simp⟩
    · have hδ_hasDeriv : ∀ s ∈ Ioo t₀ t, HasDerivAt δ (deriv δ s) s := fun s hs ↦
        ((hδ s hs.1.le).differentiableAt
          (mem_nhds_iff.mpr ⟨Ioi t₀, Ioi_subset_Ici_self, isOpen_Ioi, hs.1⟩)).hasDerivAt
      have hderiv_int : IntervalIntegrable (deriv δ) volume t₀ t := by
        have hmono : IntervalIntegrable (fun s ↦ deriv δ s + M_δd) volume t₀ t := by
          refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun s ↦ δ s + M_δd * s)
            (by rw [uIcc_of_le ht]
                exact hδ_cont.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
          · simp only [min_eq_left ht, max_eq_right ht]
            exact fun s hs ↦
              ((hδ_hasDeriv s hs).add ((hasDerivAt_id s).const_mul M_δd)).congr_deriv (by ring)
          · simp only [min_eq_left ht, max_eq_right ht]
            exact fun s hs ↦ by linarith [(abs_le.mp (hδ_bound s hs.1.le)).1]
        simpa using hmono.sub (intervalIntegrable_const (c := M_δd))
      refine ⟨deriv δ, hderiv_int, fun s hs ↦ ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hslt
      · simp
      · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          (hδ_cont.mono (Icc_subset_Icc_right hs.2))
          (fun r hr ↦ hδ_hasDeriv r ⟨hr.1, hr.2.trans_le hs.2⟩)
          (hderiv_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)))
        linarith
  exact abs_kp_mul_delta_add_l_le_of_ac hε ht hl_ac
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ hl_deriv s hs.1)
    hη hηHat hδ_ac (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ hδ_bound s hs.1)

/-- Explicit exponential-decay singular-perturbation bound on `|k_p * δ t + l t|` and
`|k_p * δ t| ≤ |l t| + π₀(t) + ε * |k_p| * M_δd` when `‖η(τ) - ηHat(τ)‖ ≤ K_e exp(-α_e(τ - t₀))`
and `α_e * ε < 1`. -/
theorem abs_kp_mul_delta_le_of_exp_decay {m : ℕ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {u δ : ℝ → ℝ} {ε t₀ K_e α_e M_δd t : ℝ} {yHat y : ℝ → ℝ}
    {η ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hε : 0 < ε) (hKe : 0 ≤ K_e) (hαε : α_e * ε < 1)
    (hMd_nn : 0 ≤ M_δd) (ht : t₀ ≤ t)
    (hy_ac : ODE.IsAbsolutelyContinuousOn y t₀ t)
    (hy_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      HasDerivAt y ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s + k_p * (u s + δ s)) s)
    (hyHat_ac : ODE.IsAbsolutelyContinuousOn yHat t₀ t)
    (hyHat_ae : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)),
      HasDerivAt yHat ((matCLM Abar₁ (ηHat s)) 0 + Bbar₁ * y s + k_p * u s -
        (yHat s - y s) / ε) s)
    (hη : ContinuousOn η (Icc t₀ t)) (hηHat : ContinuousOn ηHat (Icc t₀ t))
    (hδ_ac : ODE.IsAbsolutelyContinuousOn δ t₀ t)
    (hδ_bound : ∀ᵐ s ∂(volume.restrict (Icc t₀ t)), |deriv δ s| ≤ M_δd)
    (he_exp : ∀ τ ∈ Icc t₀ t, ‖η τ - ηHat τ‖ ≤ K_e * Real.exp (-α_e * (τ - t₀))) :
    let π₀ : ℝ :=
      (|k_p * δ t₀ + auxFilterVar ε (yHat t₀) (y t₀)| +
        ‖Abar₁‖ * K_e / (1 - α_e * ε)) * Real.exp (-α_e * (t - t₀))
    |k_p * δ t + auxFilterVar ε (yHat t) (y t)| ≤ π₀ + ε * |k_p| * M_δd ∧
      |k_p * δ t| ≤ |auxFilterVar ε (yHat t) (y t)| + π₀ + ε * |k_p| * M_δd := by
  intro π₀
  have hbase := abs_kp_mul_delta_add_auxFilterVar_le_of_ac hε ht
    hy_ac hy_ae hyHat_ac hyHat_ae hη hηHat hδ_ac hδ_bound
  have h1sub : 0 < 1 - α_e * ε := sub_pos.mpr hαε
  have hrate_pos : 0 < 1 / ε - α_e := by
    have hrate_eq : 1 / ε - α_e = (1 - α_e * ε) / ε := by field_simp [hε.ne']
    rw [hrate_eq]; exact div_pos h1sub hε
  have hexp_cont : Continuous (fun τ : ℝ ↦ Real.exp (-(t - τ) / ε)) := by fun_prop
  have hexp2_cont : Continuous (fun τ : ℝ ↦ K_e * Real.exp (-α_e * (τ - t₀))) := by fun_prop
  have hint_le : (∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ‖η τ - ηHat τ‖) ≤
      (ε * K_e / (1 - α_e * ε)) * Real.exp (-α_e * (t - t₀)) := by
    have hdom : IntervalIntegrable
        (fun τ ↦ Real.exp (-(t - τ) / ε) * (K_e * Real.exp (-α_e * (τ - t₀)))) volume t₀ t :=
      (hexp_cont.continuousOn.mul hexp2_cont.continuousOn).intervalIntegrable_of_Icc ht
    have h1 : (∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ‖η τ - ηHat τ‖) ≤
        ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * (K_e * Real.exp (-α_e * (τ - t₀))) :=
      intervalIntegral.integral_mono_on ht
        ((hexp_cont.continuousOn.mul (hη.sub hηHat).norm).intervalIntegrable_of_Icc ht) hdom
        fun τ hτ ↦ mul_le_mul_of_nonneg_left (he_exp τ hτ) (Real.exp_pos _).le
    have hF : ∀ τ ∈ uIcc t₀ t,
        HasDerivAt (fun r : ℝ ↦ (K_e / (1 / ε - α_e)) *
          Real.exp (-(t - r) / ε - α_e * (r - t₀)))
          (Real.exp (-(t - τ) / ε) * (K_e * Real.exp (-α_e * (τ - t₀)))) τ := fun τ _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -(t - r) / ε - α_e * (r - t₀)) (1 / ε - α_e) τ := by
        refine ((((hasDerivAt_const τ t).fun_sub (hasDerivAt_id τ)).neg.div_const ε).fun_sub
          (((hasDerivAt_id τ).sub_const t₀).const_mul α_e)).congr_deriv ?_
        ring
      refine (hlin.exp.const_mul (K_e / (1 / ε - α_e))).congr_deriv ?_
      have hexp_eq : Real.exp (-(t - τ) / ε - α_e * (τ - t₀)) =
          Real.exp (-(t - τ) / ε) * Real.exp (-α_e * (τ - t₀)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq, mul_left_comm, div_mul_cancel₀ _ hrate_pos.ne']
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hdom
    have hftc_simp : (K_e / (1 / ε - α_e)) * Real.exp (-(t - t) / ε - α_e * (t - t₀)) -
        (K_e / (1 / ε - α_e)) * Real.exp (-(t - t₀) / ε - α_e * (t₀ - t₀)) =
        (K_e / (1 / ε - α_e)) * Real.exp (-α_e * (t - t₀)) -
        (K_e / (1 / ε - α_e)) * Real.exp (-(t - t₀) / ε) := by
      congr 2 <;> congr 1 <;> ring
    rw [hftc, hftc_simp] at h1
    have hnonneg : 0 ≤ (K_e / (1 / ε - α_e)) * Real.exp (-(t - t₀) / ε) :=
      mul_nonneg (div_nonneg hKe hrate_pos.le) (Real.exp_pos _).le
    have hcoeff : K_e / (1 / ε - α_e) = ε * K_e / (1 - α_e * ε) := by
      field_simp [hε.ne', h1sub.ne']
    have h1' : (∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ‖η τ - ηHat τ‖) ≤
        (K_e / (1 / ε - α_e)) * Real.exp (-α_e * (t - t₀)) := by linarith
    rwa [hcoeff] at h1'
  have hconv : (‖Abar₁‖ / ε) * ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ‖η τ - ηHat τ‖ ≤
      (‖Abar₁‖ * K_e / (1 - α_e * ε)) * Real.exp (-α_e * (t - t₀)) := by
    calc (‖Abar₁‖ / ε) * ∫ τ in t₀..t, Real.exp (-(t - τ) / ε) * ‖η τ - ηHat τ‖
      _ ≤ (‖Abar₁‖ / ε) * ((ε * K_e / (1 - α_e * ε)) * Real.exp (-α_e * (t - t₀))) :=
          mul_le_mul_of_nonneg_left hint_le (div_nonneg (norm_nonneg _) hε.le)
      _ = (‖Abar₁‖ * K_e / (1 - α_e * ε)) * Real.exp (-α_e * (t - t₀)) := by
          field_simp [hε.ne', h1sub.ne']
  have hexp_le : Real.exp (-(t - t₀) / ε) ≤ Real.exp (-α_e * (t - t₀)) := by
    apply Real.exp_le_exp.mpr
    have hdiff_nn : 0 ≤ t - t₀ := sub_nonneg.mpr ht
    have hslope : -1 / ε ≤ -α_e := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hε]
      exact hαε.le
    calc -(t - t₀) / ε = (-1 / ε) * (t - t₀) := by ring
      _ ≤ (-α_e) * (t - t₀) := mul_le_mul_of_nonneg_right hslope hdiff_nn
  have hinit : |k_p * δ t₀ + auxFilterVar ε (yHat t₀) (y t₀)| * Real.exp (-(t - t₀) / ε) ≤
      |k_p * δ t₀ + auxFilterVar ε (yHat t₀) (y t₀)| * Real.exp (-α_e * (t - t₀)) :=
    mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
  have hlag : ε * |k_p| * M_δd * (1 - Real.exp (-(t - t₀) / ε)) ≤ ε * |k_p| * M_δd :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(t - t₀) / ε)])
      (mul_nonneg (mul_nonneg hε.le (abs_nonneg k_p)) hMd_nn)).trans_eq (mul_one _)
  have h1 : |k_p * δ t + auxFilterVar ε (yHat t) (y t)| ≤ π₀ + ε * |k_p| * M_δd := by
    dsimp only [π₀]; rw [add_mul]; linarith
  refine ⟨h1, ?_⟩
  calc |k_p * δ t|
    _ = |(k_p * δ t + auxFilterVar ε (yHat t) (y t)) + (-auxFilterVar ε (yHat t) (y t))| := by
        ring_nf
    _ ≤ |k_p * δ t + auxFilterVar ε (yHat t) (y t)| + |-auxFilterVar ε (yHat t) (y t)| :=
        abs_add_le _ _
    _ = |k_p * δ t + auxFilterVar ε (yHat t) (y t)| + |auxFilterVar ε (yHat t) (y t)| := by
        rw [abs_neg]
    _ ≤ (π₀ + ε * |k_p| * M_δd) + |auxFilterVar ε (yHat t) (y t)| :=
        add_le_add_left h1 _
    _ = |auxFilterVar ε (yHat t) (y t)| + π₀ + ε * |k_p| * M_δd := by ring

end HighGainOutputObserver

/-! ### Section 4.2: Ideal and Substituted Reduced-Order State Observers -/

section ReducedOrderObservers

/-- Pointwise-differentiable ideal reduced-order observer reconstructing `η` via `ηHat = Z + L y`
when the lumped uncertainty `δ` is injected into `Z'`. -/
@[nolint defsWithUnderscore]
def IsIdealReducedObserver {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (u δ : ℝ → ℝ) (t₀ : ℝ)
    (Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀, HasDerivAt Z (matCLM (A₀ - L * Abar₁) (ηHat t) +
    matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y t)) -
    matCLM L (scalarToEuclid (k_p * (u t + δ t)))) t ∧
    ηHat t = Z t + matCLM L (scalarToEuclid (y t))

/-- Definitional unfolding of `IsIdealReducedObserver`. -/
theorem isIdealReducedObserver_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (u δ : ℝ → ℝ) (t₀ : ℝ)
    (Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → ℝ) :
    IsIdealReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y =
      (∀ t ≥ t₀, HasDerivAt Z (matCLM (A₀ - L * Abar₁) (ηHat t) +
        matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y t)) -
        matCLM L (scalarToEuclid (k_p * (u t + δ t)))) t ∧
        ηHat t = Z t + matCLM L (scalarToEuclid (y t))) := by
  unfold IsIdealReducedObserver; rfl

/-- Characterization of `IsIdealReducedObserver`. -/
@[simp, grind =] theorem isIdealReducedObserver_iff {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {u δ : ℝ → ℝ} {t₀ : ℝ}
    {Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ} :
    IsIdealReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y ↔
      ∀ t ≥ t₀, HasDerivAt Z (matCLM (A₀ - L * Abar₁) (ηHat t) +
        matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y t)) -
        matCLM L (scalarToEuclid (k_p * (u t + δ t)))) t ∧
        ηHat t = Z t + matCLM L (scalarToEuclid (y t)) := by
  unfold IsIdealReducedObserver; exact Iff.rfl

/-- Carathéodory (locally absolutely continuous, almost-everywhere differentiable) ideal
reduced-order observer on `[t₀, ∞)`. -/
@[nolint defsWithUnderscore]
def IsIdealReducedObserverAC {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (u δ : ℝ → ℝ) (t₀ : ℝ)
    (Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → ℝ) : Prop :=
  (∀ T > t₀, ODE.IsAbsolutelyContinuousOn Z t₀ T) ∧
    (∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      HasDerivAt Z (matCLM (A₀ - L * Abar₁) (ηHat t) +
        matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y t)) -
        matCLM L (scalarToEuclid (k_p * (u t + δ t)))) t) ∧
    ∀ t ≥ t₀, ηHat t = Z t + matCLM L (scalarToEuclid (y t))

/-- Definitional unfolding of `IsIdealReducedObserverAC`. -/
theorem isIdealReducedObserverAC_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (u δ : ℝ → ℝ) (t₀ : ℝ)
    (Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → ℝ) :
    IsIdealReducedObserverAC A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y =
      ((∀ T > t₀, ODE.IsAbsolutelyContinuousOn Z t₀ T) ∧
        (∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
          HasDerivAt Z (matCLM (A₀ - L * Abar₁) (ηHat t) +
            matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y t)) -
            matCLM L (scalarToEuclid (k_p * (u t + δ t)))) t) ∧
        ∀ t ≥ t₀, ηHat t = Z t + matCLM L (scalarToEuclid (y t))) := by
  unfold IsIdealReducedObserverAC; rfl

/-- Characterization of `IsIdealReducedObserverAC`. -/
@[simp, grind =] theorem isIdealReducedObserverAC_iff {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {u δ : ℝ → ℝ} {t₀ : ℝ}
    {Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ} :
    IsIdealReducedObserverAC A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y ↔
      (∀ T > t₀, ODE.IsAbsolutelyContinuousOn Z t₀ T) ∧
        (∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
          HasDerivAt Z (matCLM (A₀ - L * Abar₁) (ηHat t) +
            matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y t)) -
            matCLM L (scalarToEuclid (k_p * (u t + δ t)))) t) ∧
        ∀ t ≥ t₀, ηHat t = Z t + matCLM L (scalarToEuclid (y t)) := by
  unfold IsIdealReducedObserverAC; exact Iff.rfl

private lemma hasDerivAt_sub_observerSum_ideal {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {L : Matrix (Fin m) (Fin 1) ℝ} {u δ : ℝ → ℝ} {t₀ : ℝ}
    {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    (hη : ∀ t ≥ t₀, HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t)
    (hy : ∀ t ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t)) t)
    (hobs : IsIdealReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y) {t : ℝ} (ht : t ≥ t₀) :
    HasDerivAt (fun s ↦ η s - (Z s + matCLM L (scalarToEuclid (y s))))
      (matCLM (A₀ - L * Abar₁) (η t - ηHat t)) t := by
  have hZ := (isIdealReducedObserver_iff.1 hobs t ht).1
  have hLy := HasDerivAt.matCLM L (HasDerivAt.scalarToEuclid (hy t ht))
  refine ((hη t ht).sub (hZ.add hLy)).congr_deriv ?_
  have hrow : scalarToEuclid ((matCLM Abar₁ (η t)) 0) = matCLM Abar₁ (η t) :=
    scalarToEuclid_apply_zero (matCLM Abar₁ (η t))
  simp only [scalarToEuclid_add, scalarToEuclid_smul, hrow, map_add, map_sub, map_smul,
    matCLM_sub, matCLM_smul, matCLM_mul, sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
  abel

/-- Right-sided error ODE on `[t₀, ∞)` for `η - ηHat` under `IsIdealReducedObserver`. -/
theorem hasDerivWithinAt_sub_of_isIdealReducedObserver {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {L : Matrix (Fin m) (Fin 1) ℝ} {u δ : ℝ → ℝ} {t₀ : ℝ}
    {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    (hη : ∀ t ≥ t₀, HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t)
    (hy : ∀ t ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t)) t)
    (hobs : IsIdealReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y) {t : ℝ} (ht : t ≥ t₀) :
    HasDerivWithinAt (fun s ↦ η s - ηHat s)
      (matCLM (A₀ - L * Abar₁) (η t - ηHat t)) (Ici t₀) t :=
  (hasDerivAt_sub_observerSum_ideal hη hy hobs ht).hasDerivWithinAt.congr
    (fun s hs ↦ by rw [(isIdealReducedObserver_iff.1 hobs s hs).2])
    (by rw [(isIdealReducedObserver_iff.1 hobs t ht).2])

/-- Autonomous homogeneous error ODE `(η - ηHat)' = (A₀ - L Abar₁) (η - ηHat)` on `(t₀, ∞)`
for the ideal reduced-order observer. -/
theorem hasDerivAt_sub_of_isIdealReducedObserver {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {L : Matrix (Fin m) (Fin 1) ℝ} {u δ : ℝ → ℝ} {t₀ : ℝ}
    {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    (hη : ∀ t ≥ t₀, HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t)
    (hy : ∀ t ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t)) t)
    (hobs : IsIdealReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun s ↦ η s - ηHat s) (matCLM (A₀ - L * Abar₁) (η t - ηHat t)) t :=
  (hasDerivWithinAt_sub_of_isIdealReducedObserver hη hy hobs ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Exponential decay and asymptotic convergence `η(t) - ηHat(t) → 0` for the ideal
reduced-order observer when `A₀ - L * Abar₁` is Hurwitz stable. -/
theorem exists_exp_decay_of_isIdealReducedObserver {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {L : Matrix (Fin m) (Fin 1) ℝ} {u δ : ℝ → ℝ} {t₀ : ℝ}
    {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    (hH : Matrix.IsHurwitzStable (A₀ - L * Abar₁))
    (hη : ∀ t ≥ t₀, HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t)
    (hy : ∀ t ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t)) t)
    (hobs : IsIdealReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      (∀ t ≥ t₀, ‖η t - ηHat t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖η t₀ - ηHat t₀‖) ∧
      Tendsto (fun t ↦ η t - ηHat t) atTop (𝓝 0) := by
  have hCLM : (matCLM (A₀ - L * Abar₁)).IsHurwitzStable := by
    rw [matCLM_def]
    exact (Matrix.isHurwitzStable_toEuclideanCLM_iff (A₀ - L * Abar₁)).2 hH
  have hsol : ODE.IsLinearCaratheodorySolFrom (matCLM (A₀ - L * Abar₁)) 0 t₀
      (fun s ↦ η s - (Z s + matCLM L (scalarToEuclid (y s)))) := by
    refine ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t ht ↦ ?_)
      (fun T _ ↦ intervalIntegrable_const)
    rw [Pi.zero_apply, add_zero]
    have h1 := hasDerivAt_sub_observerSum_ideal hη hy hobs ht
    rwa [(isIdealReducedObserver_iff.1 hobs t ht).2] at h1
  obtain ⟨K, α, hK, hα, hiss⟩ := ODE.exists_iss_bound_Ici_of_isHurwitzStable hCLM
  have hzero : ∀ᵐ s ∂volume.restrict (Ici t₀), ‖(0 : ℝ → EuclideanSpace ℝ (Fin m)) s‖ ≤ 0 :=
    ae_restrict_of_forall_mem measurableSet_Ici fun s _ ↦ by simp
  refine ⟨K, α, hK, hα, fun t ht ↦ ?_,
    (ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero hCLM hsol
      tendsto_const_nhds).congr' (by
      filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [(isIdealReducedObserver_iff.1 hobs t ht).2])⟩
  have h := hiss _ 0 t₀ 0 hsol le_rfl hzero t ht
  rw [(isIdealReducedObserver_iff.1 hobs t ht).2, (isIdealReducedObserver_iff.1 hobs t₀ le_rfl).2]
  simpa only [mul_zero, add_zero] using h

/-- Carathéodory linear error ODE for `η - ηHat` under `IsIdealReducedObserverAC`. -/
theorem isLinearCaratheodorySolFrom_sub_of_isIdealReducedObserverAC {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ} {L : Matrix (Fin m) (Fin 1) ℝ}
    {u δ : ℝ → ℝ} {t₀ : ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    (hη_ac : ∀ T > t₀, ODE.IsAbsolutelyContinuousOn η t₀ T)
    (hη_ae : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t)
    (hy_ac : ∀ T > t₀, ODE.IsAbsolutelyContinuousOn y t₀ T)
    (hy_ae : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      HasDerivAt y ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t)) t)
    (hobs : IsIdealReducedObserverAC A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y) :
    ODE.IsLinearCaratheodorySolFrom (matCLM (A₀ - L * Abar₁)) 0 t₀ (fun s ↦ η s - ηHat s) := by
  obtain ⟨hZ_ac, hZ_ae, hηHat_eq⟩ := isIdealReducedObserverAC_iff.1 hobs
  let e : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ η s - ηHat s
  let LCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) := (matCLM L).comp scalarToEuclidCLM
  have he_ac : ∀ T > t₀, ODE.IsAbsolutelyContinuousOn e t₀ T := by
    intro T hT
    obtain ⟨vη, hvη_int, hη_rep⟩ := hη_ac T hT
    obtain ⟨vZ, hvZ_int, hZ_rep⟩ := hZ_ac T hT
    obtain ⟨vy, hvy_int, hy_rep⟩ := hy_ac T hT
    have hLy_int : IntervalIntegrable (fun s ↦ LCLM (vy s)) volume t₀ T := by
      have hsmul : (fun s ↦ LCLM (vy s)) = fun s ↦ vy s • LCLM 1 := funext fun s ↦ by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [hsmul]
      exact ⟨hvy_int.1.smul_const (LCLM 1), hvy_int.2.smul_const (LCLM 1)⟩
    refine ⟨fun s ↦ vη s - (vZ s + LCLM (vy s)), hvη_int.sub (hvZ_int.add hLy_int), fun s hs ↦ ?_⟩
    have hsub1 : uIcc t₀ s ⊆ uIcc t₀ T :=
      uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)
    have hcomm := LCLM.intervalIntegral_comp_comm (hvy_int.mono_set hsub1)
    have hLy_s : matCLM L (scalarToEuclid (y s)) =
        matCLM L (scalarToEuclid (y t₀)) + ∫ r in t₀..s, LCLM (vy r) := by
      simpa only [LCLM, ContinuousLinearMap.comp_apply, scalarToEuclidCLM_apply] using
        (congrArg LCLM (hy_rep s hs)).trans ((map_add LCLM _ _).trans (congrArg _ hcomm.symm))
    rw [show e s = η s - (Z s + matCLM L (scalarToEuclid (y s))) by
      simp [e, hηHat_eq s hs.1],
      show e t₀ = η t₀ - (Z t₀ + matCLM L (scalarToEuclid (y t₀))) by
      simp [e, hηHat_eq t₀ le_rfl],
      hη_rep s hs, hZ_rep s hs, hLy_s,
      intervalIntegral.integral_sub (hvη_int.mono_set hsub1)
        ((hvZ_int.add hLy_int).mono_set hsub1),
      intervalIntegral.integral_add (hvZ_int.mono_set hsub1) (hLy_int.mono_set hsub1)]
    abel
  have he_cont : ContinuousOn e (Ici t₀) := by
    intro t ht
    have ht' : t₀ ≤ t := ht
    have hT : t₀ < t + 1 := by linarith
    have hcont := (he_ac (t + 1) hT).continuousOn (by linarith)
    exact (hcont t ⟨ht', by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
  rw [ODE.isLinearCaratheodorySolFrom_iff]
  refine ⟨he_cont, fun T hT ↦ ⟨intervalIntegrable_const, fun t ht ↦ ?_⟩⟩
  obtain ⟨ve, hve_int, he_rep⟩ := he_ac T hT
  have hae_ve := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hve_int he_rep
  have hae_rhs : ∀ᵐ s ∂(volume.restrict (Icc t₀ T)),
      HasDerivAt e (matCLM (A₀ - L * Abar₁) (e s) + (0 : ℝ → EuclideanSpace ℝ (Fin m)) s) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hae_t₀ : ∀ᵐ s : ℝ, s ≠ t₀ := by simp [ae_iff, measure_singleton]
    have hae_T : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
    have hη_ae' := (ae_restrict_iff' measurableSet_Icc).mp (hη_ae T hT)
    have hy_ae' := (ae_restrict_iff' measurableSet_Icc).mp (hy_ae T hT)
    have hZ_ae' := (ae_restrict_iff' measurableSet_Icc).mp (hZ_ae T hT)
    filter_upwards [hη_ae', hy_ae', hZ_ae', hae_t₀, hae_T] with s hηs hys hZs hst₀ hsT hsmem
    have hLy := HasDerivAt.matCLM L (HasDerivAt.scalarToEuclid (hys hsmem))
    have hsum : HasDerivAt (fun r ↦ η r - (Z r + matCLM L (scalarToEuclid (y r))))
        (matCLM (A₀ - L * Abar₁) (e s) + (0 : ℝ → EuclideanSpace ℝ (Fin m)) s) s := by
      refine ((hηs hsmem).sub ((hZs hsmem).add hLy)).congr_deriv ?_
      have hrow : scalarToEuclid ((matCLM Abar₁ (η s)) 0) = matCLM Abar₁ (η s) :=
        scalarToEuclid_apply_zero (matCLM Abar₁ (η s))
      simp only [e, Pi.zero_apply, add_zero, scalarToEuclid_add, scalarToEuclid_smul, hrow,
        map_add, map_sub, map_smul, matCLM_sub, matCLM_smul, matCLM_mul, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply]
      abel
    have hIoo : Ioo t₀ T ∈ 𝓝 s :=
      Ioo_mem_nhds (hsmem.1.lt_of_ne' hst₀) (hsmem.2.lt_of_ne hsT)
    exact hsum.congr_of_eventuallyEq (Filter.mem_of_superset hIoo fun r hr ↦ by
      simp [e, hηHat_eq r hr.1.le])
  have hae_veq : ∀ᵐ s ∂volume, s ∈ uIoc t₀ t →
      ve s = matCLM (A₀ - L * Abar₁) (e s) + (0 : ℝ → EuclideanSpace ℝ (Fin m)) s := by
    rw [ae_restrict_iff' measurableSet_Icc] at hae_ve hae_rhs
    filter_upwards [hae_ve, hae_rhs] with s hves hrhs hsmem
    have hmem : s ∈ Icc t₀ T :=
      Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hsmem))
    exact (hves hmem).unique (hrhs hmem)
  change e t = e t₀ + ∫ s in t₀..t, (matCLM (A₀ - L * Abar₁) (e s) +
    (0 : ℝ → EuclideanSpace ℝ (Fin m)) s)
  rw [he_rep t ht, intervalIntegral.integral_congr_ae hae_veq]

/-- Exponential decay and asymptotic convergence `η(t) - ηHat(t) → 0` for Carathéodory ideal
reduced-order observers when `A₀ - L * Abar₁` is Hurwitz stable. -/
theorem exists_exp_decay_of_isIdealReducedObserverAC {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {L : Matrix (Fin m) (Fin 1) ℝ} {u δ : ℝ → ℝ} {t₀ : ℝ}
    {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    (hH : Matrix.IsHurwitzStable (A₀ - L * Abar₁))
    (hη_ac : ∀ T > t₀, ODE.IsAbsolutelyContinuousOn η t₀ T)
    (hη_ae : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t)
    (hy_ac : ∀ T > t₀, ODE.IsAbsolutelyContinuousOn y t₀ T)
    (hy_ae : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      HasDerivAt y ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t)) t)
    (hobs : IsIdealReducedObserverAC A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      (∀ t ≥ t₀, ‖η t - ηHat t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖η t₀ - ηHat t₀‖) ∧
      Tendsto (fun t ↦ η t - ηHat t) atTop (𝓝 0) := by
  have hCLM : (matCLM (A₀ - L * Abar₁)).IsHurwitzStable := by
    rw [matCLM_def]
    exact (Matrix.isHurwitzStable_toEuclideanCLM_iff (A₀ - L * Abar₁)).2 hH
  have hsol := isLinearCaratheodorySolFrom_sub_of_isIdealReducedObserverAC
    hη_ac hη_ae hy_ac hy_ae hobs
  obtain ⟨K, α, hK, hα, hiss⟩ := ODE.exists_iss_bound_Ici_of_isHurwitzStable hCLM
  have hzero : ∀ᵐ s ∂volume.restrict (Ici t₀), ‖(0 : ℝ → EuclideanSpace ℝ (Fin m)) s‖ ≤ 0 :=
    ae_restrict_of_forall_mem measurableSet_Ici fun s _ ↦ by simp
  refine ⟨K, α, hK, hα, fun t ht ↦ ?_,
    ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero hCLM hsol tendsto_const_nhds⟩
  have h := hiss _ 0 t₀ 0 hsol le_rfl hzero t ht
  simpa only [mul_zero, add_zero] using h

/-- Substituted reduced-order observer obtained by replacing `-k_p δ` with
`auxFilterVar ε (yHat t) (y t)`. -/
@[nolint defsWithUnderscore]
def IsSubstitutedReducedObserver {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (u : ℝ → ℝ) (ε t₀ : ℝ) (yHat y : ℝ → ℝ)
    (Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t ≥ t₀, HasDerivAt Z (matCLM (A₀ - L * Abar₁) (ηHat t) +
    matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y t)) - matCLM L (scalarToEuclid (k_p * u t)) +
    matCLM L (scalarToEuclid (auxFilterVar ε (yHat t) (y t)))) t ∧
    ηHat t = Z t + matCLM L (scalarToEuclid (y t))

/-- Definitional unfolding of `IsSubstitutedReducedObserver`. -/
theorem isSubstitutedReducedObserver_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (u : ℝ → ℝ) (ε t₀ : ℝ) (yHat y : ℝ → ℝ)
    (Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsSubstitutedReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u ε t₀ yHat y Z ηHat =
      (∀ t ≥ t₀, HasDerivAt Z (matCLM (A₀ - L * Abar₁) (ηHat t) +
        matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y t)) - matCLM L (scalarToEuclid (k_p * u t)) +
        matCLM L (scalarToEuclid (auxFilterVar ε (yHat t) (y t)))) t ∧
        ηHat t = Z t + matCLM L (scalarToEuclid (y t))) := by
  unfold IsSubstitutedReducedObserver; rfl

/-- Characterization of `IsSubstitutedReducedObserver`. -/
@[simp, grind =] theorem isSubstitutedReducedObserver_iff {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {u : ℝ → ℝ} {ε t₀ : ℝ} {yHat y : ℝ → ℝ}
    {Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsSubstitutedReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u ε t₀ yHat y Z ηHat ↔
      ∀ t ≥ t₀, HasDerivAt Z (matCLM (A₀ - L * Abar₁) (ηHat t) +
        matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y t)) - matCLM L (scalarToEuclid (k_p * u t)) +
        matCLM L (scalarToEuclid (auxFilterVar ε (yHat t) (y t)))) t ∧
        ηHat t = Z t + matCLM L (scalarToEuclid (y t)) := by
  unfold IsSubstitutedReducedObserver; exact Iff.rfl

/-- Right-sided error ODE on `[t₀, ∞)` for `η - ηHat` under `IsSubstitutedReducedObserver` when
`ε ≠ 0`. -/
theorem hasDerivWithinAt_sub_of_isSubstitutedReducedObserver {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {L : Matrix (Fin m) (Fin 1) ℝ} {u δ : ℝ → ℝ} {ε t₀ : ℝ} {yHat y : ℝ → ℝ}
    {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} (_hε : ε ≠ 0)
    (hη : ∀ t ≥ t₀, HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t)
    (hy : ∀ t ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t)) t)
    (hobs : IsSubstitutedReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u ε t₀ yHat y Z ηHat)
    {t : ℝ} (ht : t ≥ t₀) :
    HasDerivWithinAt (fun s ↦ η s - ηHat s) (matCLM A₀ (η t - ηHat t) - matCLM L
      (scalarToEuclid ((matCLM Abar₁ (η t - ηHat t)) 0 + k_p * δ t +
        auxFilterVar ε (yHat t) (y t)))) (Ici t₀) t := by
  have hZ := (isSubstitutedReducedObserver_iff.1 hobs t ht).1
  have hLy := HasDerivAt.matCLM L (HasDerivAt.scalarToEuclid (hy t ht))
  have hsum : HasDerivAt (fun s ↦ η s - (Z s + matCLM L (scalarToEuclid (y s))))
      (matCLM A₀ (η t - ηHat t) - matCLM L (scalarToEuclid
        ((matCLM Abar₁ (η t - ηHat t)) 0 + k_p * δ t + auxFilterVar ε (yHat t) (y t)))) t := by
    refine ((hη t ht).sub (hZ.add hLy)).congr_deriv ?_
    have hrow_η : scalarToEuclid ((matCLM Abar₁ (η t)) 0) = matCLM Abar₁ (η t) :=
      scalarToEuclid_apply_zero (matCLM Abar₁ (η t))
    have hrow_sub : scalarToEuclid ((matCLM Abar₁ (η t - ηHat t)) 0) =
        matCLM Abar₁ (η t - ηHat t) := scalarToEuclid_apply_zero (matCLM Abar₁ (η t - ηHat t))
    simp only [mul_add, scalarToEuclid_add, scalarToEuclid_smul, hrow_η]; rw [hrow_sub]
    simp only [map_add, map_sub, map_smul, matCLM_sub, matCLM_smul, matCLM_mul,
      sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
    abel
  exact hsum.hasDerivWithinAt.congr
    (fun s hs ↦ by rw [(isSubstitutedReducedObserver_iff.1 hobs s hs).2])
    (by rw [(isSubstitutedReducedObserver_iff.1 hobs t ht).2])

/-- Exact error ODE on `(t₀, ∞)` for `η - ηHat` under `IsSubstitutedReducedObserver` when
`ε ≠ 0`. -/
theorem hasDerivAt_sub_of_isSubstitutedReducedObserver {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {Bbar₁ k_p : ℝ} {L : Matrix (Fin m) (Fin 1) ℝ} {u δ : ℝ → ℝ} {ε t₀ : ℝ} {yHat y : ℝ → ℝ}
    {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} (hε : ε ≠ 0)
    (hη : ∀ t ≥ t₀, HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t)
    (hy : ∀ t ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t)) t)
    (hobs : IsSubstitutedReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u ε t₀ yHat y Z ηHat)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun s ↦ η s - ηHat s) (matCLM A₀ (η t - ηHat t) - matCLM L (scalarToEuclid
      ((matCLM Abar₁ (η t - ηHat t)) 0 + k_p * δ t + auxFilterVar ε (yHat t) (y t)))) t :=
  (hasDerivWithinAt_sub_of_isSubstitutedReducedObserver hε hη hy hobs ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- Right-sided shifted-error identity on `[t₀, ∞)` showing `((η - ηHat) - ε l L)' = A₀ (η - ηHat)`
under `IsSubstitutedReducedObserver`. -/
theorem hasDerivWithinAt_shiftedError_of_isSubstitutedReducedObserver {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ} {L : Matrix (Fin m) (Fin 1) ℝ}
    {u δ : ℝ → ℝ} {ε t₀ : ℝ} {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hε : ε ≠ 0)
    (hη : ∀ t ≥ t₀, HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t)
    (hy : ∀ t ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t)) t)
    (hyHat : IsHighGainOutputObserver Abar₁ Bbar₁ k_p u ε t₀ yHat y ηHat)
    (hobs : IsSubstitutedReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u ε t₀ yHat y Z ηHat)
    {t : ℝ} (ht : t ≥ t₀) :
    HasDerivWithinAt
      (fun s ↦ (η s - ηHat s) - (ε * auxFilterVar ε (yHat s) (y s)) • matCLM L (scalarToEuclid 1))
      (matCLM A₀ (η t - ηHat t)) (Ici t₀) t := by
  have hsub := hasDerivWithinAt_sub_of_isSubstitutedReducedObserver hε hη hy hobs ht
  have hl := (hasDerivAt_auxFilterVar hε hy hyHat ht).const_mul ε
  have hshift : HasDerivWithinAt
      (fun s ↦ (ε * auxFilterVar ε (yHat s) (y s)) • matCLM L (scalarToEuclid 1))
      (-((matCLM Abar₁ (η t - ηHat t)) 0 + k_p * δ t + auxFilterVar ε (yHat t) (y t)) •
        matCLM L (scalarToEuclid 1)) (Ici t₀) t := by
    refine (hl.smul_const (matCLM L (scalarToEuclid 1))).hasDerivWithinAt.congr_deriv ?_
    congr 1; field_simp [hε]
  refine (hsub.sub hshift).congr_deriv ?_
  set c : ℝ := (matCLM Abar₁ (η t - ηHat t)) 0 + k_p * δ t + auxFilterVar ε (yHat t) (y t)
  have hvec : c • matCLM L (scalarToEuclid 1) = matCLM L (scalarToEuclid c) := by
    rw [← map_smul, ← scalarToEuclid_smul, mul_one]
  rw [neg_smul, hvec, sub_neg_eq_add, sub_add_cancel]

/-- Shifted-error identity on `(t₀, ∞)` for `IsSubstitutedReducedObserver`:
`((η - ηHat) - ε l L)' = A₀ (η - ηHat)`. -/
theorem hasDerivAt_shiftedError_of_isSubstitutedReducedObserver {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ} {L : Matrix (Fin m) (Fin 1) ℝ}
    {u δ : ℝ → ℝ} {ε t₀ : ℝ} {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hε : ε ≠ 0)
    (hη : ∀ t ≥ t₀, HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t)
    (hy : ∀ t ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t)) t)
    (hyHat : IsHighGainOutputObserver Abar₁ Bbar₁ k_p u ε t₀ yHat y ηHat)
    (hobs : IsSubstitutedReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u ε t₀ yHat y Z ηHat)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt
      (fun s ↦ (η s - ηHat s) - (ε * auxFilterVar ε (yHat s) (y s)) • matCLM L (scalarToEuclid 1))
      (matCLM A₀ (η t - ηHat t)) t :=
  (hasDerivWithinAt_shiftedError_of_isSubstitutedReducedObserver
    hε hη hy hyHat hobs ht.le).hasDerivAt (Ici_mem_nhds ht)

end ReducedOrderObservers

/-! ### Section 5: Benchmark Hurwitz Witnesses, Non-Vacuity, and Errata Counterexamples -/

section Section5ObserverWitnesses

/-- Benchmark nominal output row `Abar₁ = [1]`. -/
@[nolint defsWithUnderscore]
def section5Abar₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `section5Abar₁`. -/
theorem section5Abar₁_def : section5Abar₁ = Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ) := by
  unfold section5Abar₁; rfl

/-- Entrywise evaluation of `section5Abar₁`. -/
@[simp, grind =] theorem section5Abar₁_apply (i j : Fin 1) : section5Abar₁ i j = 1 := by
  unfold section5Abar₁; rfl

/-- Benchmark nominal scalar `Bbar₁ = 1`. -/
@[nolint defsWithUnderscore]
def section5Bbar₁ : ℝ := 1

/-- Definitional unfolding of `section5Bbar₁`. -/
theorem section5Bbar₁_def : section5Bbar₁ = 1 := by unfold section5Bbar₁; rfl

/-- Benchmark reduced-order observer gain `L = [3]`. -/
@[nolint defsWithUnderscore]
def section5ObserverGain : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3

/-- Definitional unfolding of `section5ObserverGain`. -/
theorem section5ObserverGain_def :
    section5ObserverGain = Matrix.of fun (_ _ : Fin 1) ↦ (3 : ℝ) := by
  unfold section5ObserverGain; rfl

/-- Entrywise evaluation of `section5ObserverGain`. -/
@[simp, grind =]
theorem section5ObserverGain_apply (i j : Fin 1) : section5ObserverGain i j = 3 := by
  unfold section5ObserverGain; rfl

/-- Active Hurwitz witness for the benchmark observer error matrix: with `L = [3]` and
`Abar₁ = [1]`, `section5A₀ - L * Abar₁ = [-2]` is Hurwitz stable. -/
theorem section5ObserverGain_isHurwitzStable : Matrix.IsHurwitzStable
    (section5A₀ - (Matrix.of fun (_ _ : Fin 1) ↦ (3 : ℝ)) *
      (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))) := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
  have hrow := congrFun hmv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply, Complex.coe_algebraMap,
    Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, section5A₀_apply,
    Matrix.of_apply] at hrow
  push_cast at hrow
  have hz : z = (-2 : ℂ) := mul_right_cancel₀ hv0 (by linear_combination -hrow)
  rw [hz]; norm_num

private lemma hasDerivAt_cos_ten (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (10 * s)) (-10 * Real.sin (10 * t)) t := by
  simpa [mul_comm] using HasDerivAt.cos ((hasDerivAt_id t).const_mul (10 : ℝ))

private lemma hasDerivAt_sin_ten (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (10 * s)) (10 * Real.cos (10 * t)) t := by
  simpa [mul_comm] using HasDerivAt.sin ((hasDerivAt_id t).const_mul (10 : ℝ))

private lemma section5A₁_eq_add :
    section5A₁ = section5Abar₁ + Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp [section5A₁_apply, section5Abar₁_apply]; norm_num

private lemma section5B₁_eq_add : section5B₁ = section5Bbar₁ + 1 / 2 := by
  simp [section5B₁_def, section5Bbar₁_def]; norm_num

private lemma hasDerivAt_zero_normalForm (u : ℝ → ℝ)
    (hu : ∀ t, (0 : ℝ) = section5Kp * (u t + section5Disturbance t)) :
    IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
      u section5Disturbance 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  (isNormalFormTrajectory_iff ..).2 fun t _ ↦
    ⟨(hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))).congr_deriv
        (by simp [scalarToEuclid_zero]),
     (hasDerivAt_const t (0 : ℝ)).congr_deriv (by rw [← hu t]; simp)⟩

/-- Joint non-vacuity witness on the benchmark plant (`A₀ = [1]`, `B₀ = [-1]`, `Abar₁ = [1]`,
`Bbar₁ = 1`, `k_p = 1`, `L = [3]`, `ΔA₁ = [1]`, `ΔB₁ = 1 / 2`, `d(t) = 2 sin(10 t)`):
`IsUncertaintyModulation`, `IsHighGainOutputObserver` with peaking mitigation,
`IsIdealReducedObserver` (with `ηHat → η`), and `IsSubstitutedReducedObserver` are simultaneously
inhabited on non-degenerate trajectories. -/
theorem section5MultiObserver_nonvacuity :
    (∃ ρ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ,
      IsUncertaintyModulation section5A₀ section5B₀ section5Abar₁ section5Bbar₁
        section5ObserverGain (Matrix.of fun _ _ ↦ 1) (1 / 2) section5Kp
        section5Disturbance 1 1 ρ) ∧
    (∃ (u yHat y : ℝ → ℝ) (η ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
        u section5Disturbance 0 η y ∧
      IsHighGainOutputObserver section5Abar₁ section5Bbar₁ section5Kp u (1 / 10) 0 yHat y ηHat ∧
      yHat 0 = y 0 ∧ auxFilterVar (1 / 10) (yHat 0) (y 0) = 0) ∧
    (∃ (u y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
        u section5Disturbance 0 η y ∧
      IsIdealReducedObserver section5A₀ section5B₀ section5Abar₁ section5Bbar₁ section5Kp
        section5ObserverGain u (fun t ↦ lumpedUncertainty section5Kp
          (Matrix.of fun _ _ ↦ 1) (1 / 2) section5Disturbance (η t) (y t) t) 0 Z ηHat y ∧
      η 0 ≠ ηHat 0 ∧ Tendsto (fun t ↦ η t - ηHat t) atTop (𝓝 0)) ∧
    (∃ (u yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
        u section5Disturbance 0 η y ∧
      IsHighGainOutputObserver section5Abar₁ section5Bbar₁ section5Kp u (1 / 10) 0 yHat y ηHat ∧
      IsSubstitutedReducedObserver section5A₀ section5B₀ section5Abar₁ section5Bbar₁ section5Kp
        section5ObserverGain u (1 / 10) 0 yHat y Z ηHat) := by
  let η : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ scalarToEuclid (Real.exp t)
  let u : ℝ → ℝ := fun t ↦ -2 * Real.exp t - section5Disturbance t
  have hnorm : IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
      u section5Disturbance 0 η (fun _ ↦ 0) := (isNormalFormTrajectory_iff ..).2 fun t _ ↦ ⟨
    (HasDerivAt.scalarToEuclid (Real.hasDerivAt_exp t)).congr_deriv (by
      refine PiLp.ext fun i ↦ ?_; fin_cases i
      simp only [η, matCLM_apply, Fin.sum_univ_one, section5A₀_apply, section5B₀_apply,
        scalarToEuclid_apply, PiLp.add_apply, one_mul, mul_zero, add_zero]),
    (hasDerivAt_const t 0).congr_deriv (by
      simp only [η, u, section5B₁_def, section5Kp_def, matCLM_apply, Fin.sum_univ_one,
        section5A₁_apply, scalarToEuclid_apply]; ring)⟩
  let Z_ideal : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ scalarToEuclid (Real.exp t - Real.exp (-2 * t))
  have hideal : IsIdealReducedObserver section5A₀ section5B₀ section5Abar₁ section5Bbar₁
      section5Kp section5ObserverGain u (fun t ↦ lumpedUncertainty section5Kp
        (Matrix.of fun _ _ ↦ 1) (1 / 2) section5Disturbance (η t) 0 t)
      0 Z_ideal Z_ideal (fun _ ↦ 0) := fun t _ ↦ ⟨by
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    refine (HasDerivAt.scalarToEuclid ((Real.hasDerivAt_exp t).fun_sub hd2)).congr_deriv ?_
    refine PiLp.ext fun i ↦ ?_; fin_cases i
    simp only [Z_ideal, η, u, section5Bbar₁_def, section5Kp_def, lumpedUncertainty_apply,
      matCLM_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_one,
      section5A₀_apply, section5B₀_apply, section5Abar₁_apply, section5ObserverGain_apply,
      Matrix.of_apply, scalarToEuclid_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring, by simp⟩
  have hy_nom : ∀ t ≥ (0 : ℝ), HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
      ((matCLM section5Abar₁ (η t)) 0 + section5Bbar₁ * 0 + section5Kp * (u t +
        lumpedUncertainty section5Kp (Matrix.of fun _ _ ↦ 1) (1 / 2)
          section5Disturbance (η t) 0 t)) t := fun t ht ↦ by
    have hy := ((isNormalFormTrajectory_iff ..).1 hnorm t ht).2
    rw [section5A₁_eq_add, section5B₁_eq_add] at hy
    rwa [yDeriv_eq_nominal_add_lumpedUncertainty section5Abar₁ (Matrix.of fun _ _ ↦ 1)
      section5Bbar₁ (1 / 2) section5Kp section5Disturbance (η t) 0 (u t) t
      (by simp [section5Kp_def])] at hy
  obtain ⟨_, _, _, _, _, htend⟩ := exists_exp_decay_of_isIdealReducedObserver
    section5ObserverGain_isHurwitzStable
    (fun t ht ↦ ((isNormalFormTrajectory_iff ..).1 hnorm t ht).1) hy_nom hideal
  let yHat_hg : ℝ → ℝ :=
    fun t ↦ (98 / 1325 : ℝ) * Real.cos (10 * t) + (-131 / 1325 : ℝ) * Real.sin (10 * t)
  let Z_sub : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
    scalarToEuclid ((-66 / 265 : ℝ) * Real.cos (10 * t) + (72 / 265 : ℝ) * Real.sin (10 * t))
  refine ⟨⟨_, fun _ _ _ ↦ le_rfl⟩, ⟨u, fun _ ↦ 0, fun _ ↦ 0, η, fun t ↦ scalarToEuclid (-u t),
      hnorm, fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv
        (by simp [section5Bbar₁_def, section5Kp_def, matCLM_apply]),
      rfl, auxFilterVar_init_eq_zero (by norm_num) (yHat := fun _ ↦ 0)
        (y := fun _ ↦ 0) (t₀ := 0) rfl⟩,
    ⟨u, fun _ ↦ 0, η, Z_ideal, Z_ideal, hnorm, hideal, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp [η, Z_ideal] at h0,
      htend⟩,
    ⟨fun t ↦ -section5Disturbance t, yHat_hg, fun _ ↦ 0, fun _ ↦ 0, Z_sub, Z_sub,
      hasDerivAt_zero_normalForm _ (fun t ↦ by simp), fun t _ ↦
        (((hasDerivAt_cos_ten t).const_mul (98 / 1325 : ℝ)).fun_add
          ((hasDerivAt_sin_ten t).const_mul (-131 / 1325 : ℝ))).congr_deriv (by
          simp only [yHat_hg, Z_sub, section5Bbar₁_def, section5Kp_def, section5Disturbance_def,
            matCLM_apply, Fin.sum_univ_one, section5Abar₁_apply, scalarToEuclid_apply]; ring),
      fun t _ ↦ ⟨(HasDerivAt.scalarToEuclid (((hasDerivAt_cos_ten t).const_mul
        (-66 / 265 : ℝ)).fun_add ((hasDerivAt_sin_ten t).const_mul (72 / 265 : ℝ)))).congr_deriv
        (by refine PiLp.ext fun i ↦ ?_; fin_cases i
            simp only [Z_sub, yHat_hg, section5Bbar₁_def, section5Kp_def, section5Disturbance_def,
              auxFilterVar_apply, matCLM_apply, Matrix.sub_apply, Matrix.mul_apply,
              Matrix.smul_apply, Fin.sum_univ_one, section5A₀_apply, section5B₀_apply,
              section5Abar₁_apply, section5ObserverGain_apply, scalarToEuclid_apply, PiLp.add_apply,
              PiLp.sub_apply, smul_eq_mul]; ring), by simp⟩⟩⟩

/-- Counterexample witness on the benchmark plant documenting two observer discrepancies:
1. Auxiliary filter sign: `l'` equals `-((Abar₁ (η - ηHat)) 0 + k_p δ + l) / ε` rather than
   `+((Abar₁ (η - ηHat)) 0 - k_p δ - l) / ε`.
2. Reduced-order observer substitution: for every `ε > 0`, even with zero uncertainty `δ = 0` and
   peaking-free initialization `yHat 0 = y 0`, the coupled substituted observer has an exponentially
   growing error mode when `η 0 ≠ ηHat 0`. -/
theorem auxFilterVar_sign_and_substitutedObserver_counterexample :
    (∃ (u yHat y : ℝ → ℝ) (η ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
        u section5Disturbance 0 η y ∧
      IsHighGainOutputObserver section5Abar₁ section5Bbar₁ section5Kp u (1 / 10) 0 yHat y ηHat ∧
      HasDerivAt (fun t ↦ auxFilterVar (1 / 10) (yHat t) (y t)) 0 0 ∧
      ((matCLM section5Abar₁ (η 0 - ηHat 0)) 0 -
        section5Kp * lumpedUncertainty section5Kp (Matrix.of fun _ _ ↦ 1) (1 / 2)
          section5Disturbance (η 0) (y 0) 0 -
        auxFilterVar (1 / 10) (yHat 0) (y 0)) / (1 / 10) ≠ 0) ∧
    (∀ ε > (0 : ℝ), ∃ (u yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsNormalFormTrajectory section5A₀ section5B₀ section5Abar₁ section5Bbar₁ section5Kp
        u 0 0 η y ∧
      IsHighGainOutputObserver section5Abar₁ section5Bbar₁ section5Kp u ε 0 yHat y ηHat ∧
      IsSubstitutedReducedObserver section5A₀ section5B₀ section5Abar₁ section5Bbar₁ section5Kp
        section5ObserverGain u ε 0 yHat y Z ηHat ∧
      yHat 0 = y 0 ∧ η 0 ≠ ηHat 0 ∧
      ¬ Tendsto (fun t ↦ η t - ηHat t) atTop (𝓝 0)) := by
  refine ⟨?_, ?_⟩
  · let η : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ scalarToEuclid (Real.exp t)
    let u : ℝ → ℝ := fun t ↦ -2 * Real.exp t - section5Disturbance t
    have hnorm : IsNormalFormTrajectory section5A₀ section5B₀ section5A₁ section5B₁ section5Kp
        u section5Disturbance 0 η (fun _ ↦ 0) := (isNormalFormTrajectory_iff ..).2 fun t _ ↦ ⟨
      (HasDerivAt.scalarToEuclid (Real.hasDerivAt_exp t)).congr_deriv (by
        refine PiLp.ext fun i ↦ ?_; fin_cases i
        simp only [η, matCLM_apply, Fin.sum_univ_one, section5A₀_apply, section5B₀_apply,
          scalarToEuclid_apply, PiLp.add_apply, one_mul, mul_zero, add_zero]),
      (hasDerivAt_const t 0).congr_deriv (by
        simp only [η, u, section5B₁_def, section5Kp_def, matCLM_apply, Fin.sum_univ_one,
          section5A₁_apply, scalarToEuclid_apply]; ring)⟩
    refine ⟨u, fun _ ↦ 0, fun _ ↦ 0, η, fun t ↦ scalarToEuclid (-u t), hnorm,
      fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).congr_deriv
        (by simp [section5Bbar₁_def, section5Kp_def, matCLM_apply]),
      by simpa [auxFilterVar_apply] using hasDerivAt_const 0 (0 : ℝ),
      by simp [η, u, section5Kp_def, section5Disturbance_def, lumpedUncertainty_apply,
        auxFilterVar_apply, matCLM_apply, section5Abar₁_apply, scalarToEuclid_apply]⟩
  · intro ε hε
    let disc : ℝ := (2 * ε + 1) ^ 2 + 4 * ε
    have hdisc_pos : 0 < disc := by dsimp only [disc]; positivity
    let r₁ : ℝ := (-(2 * ε + 1) + Real.sqrt disc) / (2 * ε)
    let r₂ : ℝ := (-(2 * ε + 1) - Real.sqrt disc) / (2 * ε)
    have hr₁_pos : 0 < r₁ := by
      have hlt : 2 * ε + 1 < Real.sqrt disc := by
        rw [Real.lt_sqrt (by positivity)]; dsimp only [disc]; linarith
      dsimp only [r₁]; exact div_pos (by linarith) (by positivity)
    have hr₂_neg : r₂ < 0 := by
      have hpos : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc_pos
      dsimp only [r₂]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hr₁_sq : ε * r₁ ^ 2 + (2 * ε + 1) * r₁ - 1 = 0 := by
      have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
      have h2ε : (2 * ε) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
      dsimp only [r₁]; field_simp [h2ε]; dsimp only [disc] at hsq; linear_combination hsq
    have hr₂_sq : ε * r₂ ^ 2 + (2 * ε + 1) * r₂ - 1 = 0 := by
      have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
      have h2ε : (2 * ε) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
      dsimp only [r₂]; field_simp [h2ε]; dsimp only [disc] at hsq; linear_combination hsq
    have hexp₁ : ∀ t, HasDerivAt (fun s : ℝ ↦ Real.exp (r₁ * s)) (r₁ * Real.exp (r₁ * t)) t :=
      fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul r₁).exp
    have hexp₂ : ∀ t, HasDerivAt (fun s : ℝ ↦ Real.exp (r₂ * s)) (r₂ * Real.exp (r₂ * t)) t :=
      fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul r₂).exp
    let yHat_u : ℝ → ℝ := fun t ↦ ε * (Real.exp (r₁ * t) - Real.exp (r₂ * t))
    let Z_u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
      scalarToEuclid ((ε * r₁ + 1) * Real.exp (r₁ * t) - (ε * r₂ + 1) * Real.exp (r₂ * t))
    have hZ0_pos : 0 < (ε * r₁ + 1) - (ε * r₂ + 1) := by
      have hdiff : (ε * r₁ + 1) - (ε * r₂ + 1) = Real.sqrt disc := by
        dsimp only [r₁, r₂]; field_simp [hε.ne']; ring
      rw [hdiff]; exact Real.sqrt_pos.mpr hdisc_pos
    refine ⟨fun _ ↦ 0, yHat_u, fun _ ↦ 0, fun _ ↦ 0, Z_u, Z_u,
      (isNormalFormTrajectory_iff ..).2 fun t _ ↦
        ⟨(hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))).congr_deriv
            (by simp [scalarToEuclid_zero]),
          (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)⟩,
      fun t _ ↦ (((hexp₁ t).fun_sub (hexp₂ t)).const_mul ε).congr_deriv (by
        simp only [yHat_u, Z_u, section5Bbar₁_def, section5Kp_def, matCLM_apply,
          Fin.sum_univ_one, section5Abar₁_apply, scalarToEuclid_apply, sub_zero,
          mul_div_cancel_left₀ _ hε.ne']
        ring),
      fun t _ ↦ ⟨(HasDerivAt.scalarToEuclid (((hexp₁ t).const_mul (ε * r₁ + 1)).fun_sub
          ((hexp₂ t).const_mul (ε * r₂ + 1)))).congr_deriv (by
        refine PiLp.ext fun i ↦ ?_; fin_cases i
        simp only [Z_u, yHat_u, section5Bbar₁_def, section5Kp_def, auxFilterVar_apply,
          matCLM_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_one,
          section5A₀_apply, section5B₀_apply, section5Abar₁_apply, section5ObserverGain_apply,
          scalarToEuclid_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, sub_zero,
          mul_div_cancel_left₀ _ hε.ne']
        linear_combination Real.exp (r₁ * t) * hr₁_sq - Real.exp (r₂ * t) * hr₂_sq), by simp⟩,
      by simp [yHat_u],
      fun h0 ↦ by
        have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
        simp only [Z_u, PiLp.zero_apply, scalarToEuclid_apply, mul_zero, Real.exp_zero,
          mul_one] at hval
        linarith,
      fun htend ↦ ?_⟩
    have h0_z : Tendsto (fun t : ℝ ↦ (Z_u t) 0) atTop (𝓝 0) := by
      have hneg := (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto 0).comp htend).neg
      rw [PiLp.zero_apply, neg_zero] at hneg
      exact hneg.congr fun t ↦ by simp
    have hdec_z : Tendsto (fun t : ℝ ↦ (ε * r₂ + 1) * Real.exp (r₂ * t)) atTop (𝓝 0) := by
      have hbot : Tendsto (fun t : ℝ ↦ r₂ * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg hr₂_neg
      have hexp_bot : Tendsto (fun t : ℝ ↦ Real.exp (r₂ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hbot
      simpa only [mul_zero] using hexp_bot.const_mul (ε * r₂ + 1)
    have hterm₁_z : Tendsto (fun t : ℝ ↦ (ε * r₁ + 1) * Real.exp (r₁ * t)) atTop (𝓝 0) := by
      have hsum := h0_z.add hdec_z
      rw [add_zero] at hsum
      exact hsum.congr fun t ↦ by simp only [Z_u, scalarToEuclid_apply]; ring
    exact not_tendsto_nhds_of_tendsto_atTop
      ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr₁_pos)).const_mul_atTop
        (by positivity)) 0 hterm₁_z

end Section5ObserverWitnesses

end Papers.arxiv_2608_15468
