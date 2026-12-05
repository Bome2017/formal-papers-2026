module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xingzhou Ji, Li-Shi Luo, "Residual-Driven Lattice Boltzmann Equation. Part I: Framework and
Nonlinear Solution Methods", arXiv:2611.22078 (v1), https://arxiv.org/abs/2611.22078v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2611_22078.ResidualOperator
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun

/-!
# Explicit and Implicit Physical-Time Integration via the Residual-Driven LBE

Formalization of the explicit and implicit physical-time integration schemes and the split
pseudo-time iteration formulated via the residual-driven lattice Boltzmann equation (LBE)
operator `A_δ` in Xingzhou Ji and Li-Shi Luo, *Residual-Driven Lattice Boltzmann Equation.
Part I: Framework and Nonlinear Solution Methods* (`arXiv:2611.22078v1`).

## Main declarations

- **Explicit physical-time LBE schemes**:
  - `Papers.arxiv_2611_22078.rk2LbeStage`, `Papers.arxiv_2611_22078.rk2LbeStep`,
    `Papers.arxiv_2611_22078.rk2LbeStep_eq_heunStep`: second-order explicit Runge–Kutta (Heun)
    step for `df/dt + A_δ(f) = 0` and its exact identification with `heunStep`.
  - `Papers.arxiv_2611_22078.ab2LbeStep`: two-step explicit Adams–Bashforth scheme.
  - `Papers.arxiv_2611_22078.forwardEulerLbeStep`,
    `Papers.arxiv_2611_22078.forwardEulerLbeStep_eq_self_of_eq`: forward-Euler scheme recovering
    the primitive LBE update `T` when `δT = δt`.
- **Implicit physical-time residuals and BDF2**:
  - `Papers.arxiv_2611_22078.multistepTimeOp`, `Papers.arxiv_2611_22078.bdf2TimeOp`,
    `Papers.arxiv_2611_22078.bdf2TimeOp_eq_multistepTimeOp`: general `M`-step physical-time
    operator `D_T` and its BDF2 specialization.
  - `Papers.arxiv_2611_22078.implicitResidual`,
    `Papers.arxiv_2611_22078.bdf2ImplicitResidual`,
    `Papers.arxiv_2611_22078.implicitResidual_zero_eq_scaledResidual`: implicit residual
    `G^{n+1} = D_T + A_δ`, its BDF2 form, and steady-state reduction `D_T = 0`.
- **Split pseudo-time iteration**:
  - `Papers.arxiv_2611_22078.IsPseudoTimeSplitStep`,
    `Papers.arxiv_2611_22078.pseudoTimeSplitStep`,
    `Papers.arxiv_2611_22078.isPseudoTimeSplitStep_iff_eq`: split pseudo-time equation and
    explicit update.
  - `Papers.arxiv_2611_22078.bdf2PseudoStep`, `Papers.arxiv_2611_22078.bdf2PseudoStep_eq`:
    BDF2 pseudo-time iteration.
  - `Papers.arxiv_2611_22078.pseudoTimeSplitStep_fixedPoint_iff`,
    `Papers.arxiv_2611_22078.pseudoTimeSplitStep_steady_eq_self`: fixed-point equivalence with
    the implicit residual equation and steady-state reduction to `T` at `δτ = δt`.
- **Benchmark sanity checks**:
  - `Papers.arxiv_2611_22078.bdf2TimeOp_self_eq_zero`,
    `Papers.arxiv_2611_22078.bdf2PseudoStep_eq_self_of_fixedPoint`,
    `Papers.arxiv_2611_22078.periodicField_steady_bdf2PseudoStep_sanity`: consistency on steady
    fixed points and on a non-degenerate `PeriodicField 2 2 9` collision-streaming equilibrium.

## Source correspondence

Correspondence with `main.tex` (`arXiv:2611.22078v1`, lines
534–726):
- Section 2.3:
  - `\label{eq:physical-evolution}`: physical-time evolution `df/dt + A_δ(f) = 0`.
  - `\label{eq:rk2-explicit-lbe}`: `rk2LbeStage`, `rk2LbeStep`, `rk2LbeStep_eq_heunStep`.
  - `\label{eq:ab2-explicit-lbe}`: `ab2LbeStep`.
  - `\label{eq:forward-euler-primitive-lbe}`: `forwardEulerLbeStep`,
    `forwardEulerLbeStep_eq_self_of_eq`.
  - `\label{eq:general-residual}`, `\label{eq:general-time-operator}`: `multistepTimeOp`,
    `implicitResidual`.
  - `\label{eq:bdf2-residual}`: `bdf2TimeOp`, `bdf2TimeOp_eq_multistepTimeOp`,
    `bdf2ImplicitResidual`.
  - `\label{eq:pseudo-time-equation}`, `\label{eq:pseudo-time-split}`: `IsPseudoTimeSplitStep`,
    `pseudoTimeSplitStep`, `isPseudoTimeSplitStep_iff_eq`, `pseudoTimeSplitStep_fixedPoint_iff`.
  - `\label{eq:bdf2-pseudo-iteration}`: `bdf2PseudoStep`, `bdf2PseudoStep_eq`.
  - `\label{eq:steady-residual}`: `implicitResidual_zero_eq_scaledResidual`,
    `pseudoTimeSplitStep_steady_eq_self`.
-/

@[expose] public section

namespace Papers.arxiv_2611_22078

section PhysicalTimeIntegration

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Explicit physical-time integration schemes -/

/-- Predictor stage `f* = f - δT • A_δ(f)` of the second-order explicit Runge–Kutta scheme
for `df/dt + A_δ(f) = 0`. -/
noncomputable def rk2LbeStage (T : E → E) (δt δT : ℝ) (f : E) : E :=
  f - δT • scaledResidual T δt f

/-- Definitional unfolding of `rk2LbeStage`. -/
theorem rk2LbeStage_def (T : E → E) (δt δT : ℝ) :
    rk2LbeStage T δt δT = fun f ↦ f - δT • scaledResidual T δt f :=
  rfl

/-- Evaluation formula for `rk2LbeStage`. -/
@[simp, grind =]
theorem rk2LbeStage_apply (T : E → E) (δt δT : ℝ) (f : E) :
    rk2LbeStage T δt δT f = f - δT • scaledResidual T δt f :=
  rfl

/-- Second-order explicit Runge–Kutta (Heun) physical-time step for `df/dt + A_δ(f) = 0`:
`f^{n+1} = f - (δT / 2) • (A_δ(f) + A_δ(f*))`. -/
noncomputable def rk2LbeStep (T : E → E) (δt δT : ℝ) (f : E) : E :=
  f - (δT / 2) • (scaledResidual T δt f + scaledResidual T δt (rk2LbeStage T δt δT f))

/-- Definitional unfolding of `rk2LbeStep`. -/
theorem rk2LbeStep_def (T : E → E) (δt δT : ℝ) :
    rk2LbeStep T δt δT = fun f ↦
      f - (δT / 2) • (scaledResidual T δt f + scaledResidual T δt (rk2LbeStage T δt δT f)) :=
  rfl

/-- Evaluation formula for `rk2LbeStep`. -/
@[simp, grind =]
theorem rk2LbeStep_apply (T : E → E) (δt δT : ℝ) (f : E) :
    rk2LbeStep T δt δT f =
      f - (δT / 2) • (scaledResidual T δt f +
        scaledResidual T δt (rk2LbeStage T δt δT f)) :=
  rfl

/-- The explicit RK2 LBE physical-time step coincides with the classical explicit Heun step
`heunStep` applied to the negative scaled residual `-A_δ`. -/
theorem rk2LbeStep_eq_heunStep (T : E → E) (δt δT : ℝ) (f : E) :
    rk2LbeStep T δt δT f = heunStep (fun x ↦ -scaledResidual T δt x) δT f := by
  rw [rk2LbeStep_apply, rk2LbeStage_apply, heunStep_apply]
  have hstage : f + δT • (-scaledResidual T δt f) = f - δT • scaledResidual T δt f := by
    module
  rw [hstage]
  module

/-- Two-step explicit Adams–Bashforth physical-time step for `df/dt + A_δ(f) = 0`:
`f^{n+1} = fCurr - (δT / 2) • (3 • A_δ(fCurr) - A_δ(fPrev))`. -/
noncomputable def ab2LbeStep (T : E → E) (δt δT : ℝ) (fCurr fPrev : E) : E :=
  fCurr - (δT / 2) • ((3 : ℝ) • scaledResidual T δt fCurr - scaledResidual T δt fPrev)

/-- Definitional unfolding of `ab2LbeStep`. -/
theorem ab2LbeStep_def (T : E → E) (δt δT : ℝ) :
    ab2LbeStep T δt δT = fun fCurr fPrev ↦
      fCurr - (δT / 2) • ((3 : ℝ) • scaledResidual T δt fCurr -
        scaledResidual T δt fPrev) :=
  rfl

/-- Evaluation formula for `ab2LbeStep`. -/
@[simp, grind =]
theorem ab2LbeStep_apply (T : E → E) (δt δT : ℝ) (fCurr fPrev : E) :
    ab2LbeStep T δt δT fCurr fPrev =
      fCurr - (δT / 2) • ((3 : ℝ) • scaledResidual T δt fCurr -
        scaledResidual T δt fPrev) :=
  rfl

/-- Forward-Euler explicit physical-time step `f - δT • A_δ(f)` for `df/dt + A_δ(f) = 0`. -/
noncomputable def forwardEulerLbeStep (T : E → E) (δt δT : ℝ) (f : E) : E :=
  f - δT • scaledResidual T δt f

/-- Definitional unfolding of `forwardEulerLbeStep`. -/
theorem forwardEulerLbeStep_def (T : E → E) (δt δT : ℝ) :
    forwardEulerLbeStep T δt δT = fun f ↦ f - δT • scaledResidual T δt f :=
  rfl

/-- Evaluation formula for `forwardEulerLbeStep`. -/
@[simp, grind =]
theorem forwardEulerLbeStep_apply (T : E → E) (δt δT : ℝ) (f : E) :
    forwardEulerLbeStep T δt δT f = f - δT • scaledResidual T δt f :=
  rfl

/-- When `δT = δt` (with `δt ≠ 0`), the forward-Euler explicit step recovers the primitive LBE
collision-streaming update `T f`. -/
theorem forwardEulerLbeStep_eq_self_of_eq (T : E → E) {δt : ℝ} (hδ : δt ≠ 0) (f : E) :
    forwardEulerLbeStep T δt δt f = T f := by
  rw [forwardEulerLbeStep_apply, smul_scaledResidual_eq_unscaledResidual T hδ f,
    unscaledResidual_apply]
  abel

/-! ### Implicit physical-time residual and BDF2 -/

/-- General `M`-step implicit physical-time discretization operator
`D_T(f) = (1 / δT) • (a₀ • f - Ehist)`. -/
noncomputable def multistepTimeOp (a₀ : ℝ) (Ehist : E) (δT : ℝ) (f : E) : E :=
  (1 / δT) • (a₀ • f - Ehist)

/-- Definitional unfolding of `multistepTimeOp`. -/
theorem multistepTimeOp_def (a₀ : ℝ) (Ehist : E) (δT : ℝ) :
    multistepTimeOp a₀ Ehist δT = fun f ↦ (1 / δT) • (a₀ • f - Ehist) :=
  rfl

/-- Evaluation formula for `multistepTimeOp`. -/
@[simp, grind =]
theorem multistepTimeOp_apply (a₀ : ℝ) (Ehist : E) (δT : ℝ) (f : E) :
    multistepTimeOp a₀ Ehist δT f = (1 / δT) • (a₀ • f - Ehist) :=
  rfl

/-- Second-order backward differentiation formula (BDF2) physical-time operator
`D_T(f) = (1 / (2 * δT)) • (3 • f - 4 • fCurr + fPrev)`. -/
noncomputable def bdf2TimeOp (fCurr fPrev : E) (δT : ℝ) (f : E) : E :=
  (1 / (2 * δT)) • ((3 : ℝ) • f - (4 : ℝ) • fCurr + fPrev)

/-- Definitional unfolding of `bdf2TimeOp`. -/
theorem bdf2TimeOp_def (fCurr fPrev : E) (δT : ℝ) :
    bdf2TimeOp fCurr fPrev δT =
      fun f ↦ (1 / (2 * δT)) • ((3 : ℝ) • f - (4 : ℝ) • fCurr + fPrev) :=
  rfl

/-- Evaluation formula for `bdf2TimeOp`. -/
@[simp, grind =]
theorem bdf2TimeOp_apply (fCurr fPrev : E) (δT : ℝ) (f : E) :
    bdf2TimeOp fCurr fPrev δT f =
      (1 / (2 * δT)) • ((3 : ℝ) • f - (4 : ℝ) • fCurr + fPrev) :=
  rfl

/-- The BDF2 physical-time operator equals `multistepTimeOp` with `a₀ = 3 / 2` and
`Ehist = 2 • fCurr - (1 / 2) • fPrev`. -/
theorem bdf2TimeOp_eq_multistepTimeOp (fCurr fPrev : E) {δT : ℝ} (hT : δT ≠ 0) (f : E) :
    bdf2TimeOp fCurr fPrev δT f =
      multistepTimeOp (3 / 2) ((2 : ℝ) • fCurr - (1 / 2 : ℝ) • fPrev) δT f := by
  rw [bdf2TimeOp_apply, multistepTimeOp_apply]
  have hhalf : (1 / (2 * δT) : ℝ) = (1 / δT) * (1 / 2) := by
    field_simp [hT]
  rw [hhalf, ← smul_smul]
  congr 1
  module

/-- Implicit physical-time nonlinear residual `G^{n+1}(f) = D_T(f) + A_δ(f)`. -/
noncomputable def implicitResidual (T : E → E) (δt : ℝ) (Dt : E → E) (f : E) : E :=
  Dt f + scaledResidual T δt f

/-- Definitional unfolding of `implicitResidual`. -/
theorem implicitResidual_def (T : E → E) (δt : ℝ) (Dt : E → E) :
    implicitResidual T δt Dt = fun f ↦ Dt f + scaledResidual T δt f :=
  rfl

/-- Evaluation formula for `implicitResidual`. -/
@[simp, grind =]
theorem implicitResidual_apply (T : E → E) (δt : ℝ) (Dt : E → E) (f : E) :
    implicitResidual T δt Dt f = Dt f + scaledResidual T δt f :=
  rfl

/-- BDF2 implicit nonlinear residual `(3 f - 4 fCurr + fPrev) / (2 δT) + A_δ(f)`. -/
noncomputable def bdf2ImplicitResidual (T : E → E) (δt : ℝ) (fCurr fPrev : E)
    (δT : ℝ) (f : E) : E :=
  implicitResidual T δt (bdf2TimeOp fCurr fPrev δT) f

/-- Definitional unfolding of `bdf2ImplicitResidual`. -/
theorem bdf2ImplicitResidual_def (T : E → E) (δt : ℝ) (fCurr fPrev : E) (δT : ℝ) :
    bdf2ImplicitResidual T δt fCurr fPrev δT =
      fun f ↦ implicitResidual T δt (bdf2TimeOp fCurr fPrev δT) f :=
  rfl

/-- Evaluation formula for `bdf2ImplicitResidual`. -/
@[simp, grind =]
theorem bdf2ImplicitResidual_apply (T : E → E) (δt : ℝ) (fCurr fPrev : E) (δT : ℝ) (f : E) :
    bdf2ImplicitResidual T δt fCurr fPrev δT f =
      implicitResidual T δt (bdf2TimeOp fCurr fPrev δT) f :=
  rfl

/-- For a steady state (`D_T = 0`), the implicit residual reduces to the scaled residual
`A_δ(f)`. -/
@[grind =]
theorem implicitResidual_zero_eq_scaledResidual (T : E → E) (δt : ℝ) (f : E) :
    implicitResidual T δt 0 f = scaledResidual T δt f := by
  rw [implicitResidual_apply, Pi.zero_apply, zero_add]

/-! ### Split pseudo-time iteration -/

/-- Split pseudo-time iteration relation
`(1 / δτ) • (fNext - fk) + D_T(fNext) + A_δ(fk) = 0`. -/
def IsPseudoTimeSplitStep (T : E → E) (δt a₀ : ℝ) (Ehist : E) (δT δτ : ℝ)
    (fk fNext : E) : Prop :=
  (1 / δτ) • (fNext - fk) + multistepTimeOp a₀ Ehist δT fNext + scaledResidual T δt fk = 0

/-- Definitional characterization of `IsPseudoTimeSplitStep`. -/
theorem isPseudoTimeSplitStep_def (T : E → E) (δt a₀ : ℝ) (Ehist : E) (δT δτ : ℝ)
    (fk fNext : E) :
    IsPseudoTimeSplitStep T δt a₀ Ehist δT δτ fk fNext ↔
      (1 / δτ) • (fNext - fk) + multistepTimeOp a₀ Ehist δT fNext +
        scaledResidual T δt fk = 0 :=
  Iff.rfl

/-- Closed-form update for one split pseudo-time step:
`f^{k+1} = (1 + a₀ * δτ / δT)⁻¹ • (fk - δτ • A_δ(fk) + (δτ / δT) • Ehist)`. -/
noncomputable def pseudoTimeSplitStep (T : E → E) (δt a₀ : ℝ) (Ehist : E) (δT δτ : ℝ)
    (fk : E) : E :=
  (1 + a₀ * δτ / δT)⁻¹ • (fk - δτ • scaledResidual T δt fk + (δτ / δT) • Ehist)

/-- Definitional unfolding of `pseudoTimeSplitStep`. -/
theorem pseudoTimeSplitStep_def (T : E → E) (δt a₀ : ℝ) (Ehist : E) (δT δτ : ℝ) :
    pseudoTimeSplitStep T δt a₀ Ehist δT δτ =
      fun fk ↦ (1 + a₀ * δτ / δT)⁻¹ •
        (fk - δτ • scaledResidual T δt fk + (δτ / δT) • Ehist) :=
  rfl

/-- Evaluation formula for `pseudoTimeSplitStep`. -/
@[simp, grind =]
theorem pseudoTimeSplitStep_apply (T : E → E) (δt a₀ : ℝ) (Ehist : E) (δT δτ : ℝ)
    (fk : E) :
    pseudoTimeSplitStep T δt a₀ Ehist δT δτ fk =
      (1 + a₀ * δτ / δT)⁻¹ •
        (fk - δτ • scaledResidual T δt fk + (δτ / δT) • Ehist) :=
  rfl

/-- When `δτ ≠ 0`, `δT ≠ 0`, and `1 + a₀ * δτ / δT ≠ 0`, `fNext` solves the split
pseudo-time equation if and only if `fNext = pseudoTimeSplitStep T δt a₀ Ehist δT δτ fk`. -/
theorem isPseudoTimeSplitStep_iff_eq (T : E → E) (δt a₀ : ℝ) (Ehist : E) {δT δτ : ℝ}
    (hτ : δτ ≠ 0) (hT : δT ≠ 0) (hdenom : 1 + a₀ * δτ / δT ≠ 0) (fk fNext : E) :
    IsPseudoTimeSplitStep T δt a₀ Ehist δT δτ fk fNext ↔
      fNext = pseudoTimeSplitStep T δt a₀ Ehist δT δτ fk := by
  rw [isPseudoTimeSplitStep_def, multistepTimeOp_apply, pseudoTimeSplitStep_apply]
  have hmul :
      δτ • ((1 / δτ) • (fNext - fk) + (1 / δT) • (a₀ • fNext - Ehist) +
          scaledResidual T δt fk) =
        (1 + a₀ * δτ / δT) • fNext -
          (fk - δτ • scaledResidual T δt fk + (δτ / δT) • Ehist) := by
    have hτ_inv : δτ * (1 / δτ) = 1 := by field_simp [hτ]
    have hτT : δτ * (1 / δT) = δτ / δT := by field_simp [hT]
    rw [smul_add, smul_add, smul_smul, hτ_inv, one_smul, smul_smul, hτT]
    have hcoef : (1 + a₀ * δτ / δT) • fNext = fNext + (δτ / δT) • (a₀ • fNext) := by
      rw [add_smul, one_smul, smul_smul]
      congr 1
      ring
    rw [hcoef]
    module
  constructor
  · intro h
    have h0 := congrArg (δτ • ·) h
    rw [smul_zero, hmul, sub_eq_zero] at h0
    have h1 := congrArg ((1 + a₀ * δτ / δT)⁻¹ • ·) h0
    rwa [smul_smul, inv_mul_cancel₀ hdenom, one_smul] at h1
  · intro h
    have h0 : (1 + a₀ * δτ / δT) • fNext -
        (fk - δτ • scaledResidual T δt fk + (δτ / δT) • Ehist) = 0 := by
      rw [h, smul_smul, mul_inv_cancel₀ hdenom, one_smul, sub_self]
    rw [← hmul] at h0
    exact (smul_eq_zero.mp h0).resolve_left hτ

/-- Split pseudo-time iteration step specialized to the BDF2 physical-time discretization. -/
noncomputable def bdf2PseudoStep (T : E → E) (δt : ℝ) (fCurr fPrev : E) (δT δτ : ℝ)
    (fk : E) : E :=
  pseudoTimeSplitStep T δt (3 / 2) ((2 : ℝ) • fCurr - (1 / 2 : ℝ) • fPrev) δT δτ fk

/-- Definitional unfolding of `bdf2PseudoStep`. -/
theorem bdf2PseudoStep_def (T : E → E) (δt : ℝ) (fCurr fPrev : E) (δT δτ : ℝ) :
    bdf2PseudoStep T δt fCurr fPrev δT δτ =
      pseudoTimeSplitStep T δt (3 / 2) ((2 : ℝ) • fCurr - (1 / 2 : ℝ) • fPrev) δT δτ :=
  rfl

/-- Evaluation formula for `bdf2PseudoStep`. -/
@[simp, grind =]
theorem bdf2PseudoStep_apply (T : E → E) (δt : ℝ) (fCurr fPrev : E) (δT δτ : ℝ) (fk : E) :
    bdf2PseudoStep T δt fCurr fPrev δT δτ fk =
      pseudoTimeSplitStep T δt (3 / 2)
        ((2 : ℝ) • fCurr - (1 / 2 : ℝ) • fPrev) δT δτ fk :=
  rfl

/-- BDF2 pseudo-time iteration identity matching `(1 + 3 δτ / (2 δT)) f^{k+1} =
f^k - δτ A_δ(f^k) + (δτ / (2 δT)) (4 f^n - f^{n-1})` when `δT ≠ 0` and
`1 + 3 * δτ / (2 * δT) ≠ 0`. -/
theorem bdf2PseudoStep_eq (T : E → E) (δt : ℝ) (fCurr fPrev : E) {δT δτ : ℝ}
    (hT : δT ≠ 0) (hdenom : 1 + 3 * δτ / (2 * δT) ≠ 0) (fk : E) :
    (1 + 3 * δτ / (2 * δT)) • bdf2PseudoStep T δt fCurr fPrev δT δτ fk =
      fk - δτ • scaledResidual T δt fk +
        (δτ / (2 * δT)) • ((4 : ℝ) • fCurr - fPrev) := by
  rw [bdf2PseudoStep_apply, pseudoTimeSplitStep_apply]
  have hcoef : (1 + (3 / 2 : ℝ) * δτ / δT) = 1 + 3 * δτ / (2 * δT) := by ring
  rw [hcoef, smul_smul, mul_inv_cancel₀ hdenom, one_smul]
  have hhist :
      (δτ / δT) • ((2 : ℝ) • fCurr - (1 / 2 : ℝ) • fPrev) =
        (δτ / (2 * δT)) • ((4 : ℝ) • fCurr - fPrev) := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    have hc1 : (δτ / δT) * 2 = (δτ / (2 * δT)) * 4 := by
      field_simp [hT]
      ring
    have hc2 : (δτ / δT) * (1 / 2 : ℝ) = δτ / (2 * δT) := by ring
    rw [hc1, hc2]
  rw [hhist]

/-- A state `f` is a fixed point of `pseudoTimeSplitStep` if and only if it solves the implicit
nonlinear residual equation `G^{n+1}(f) = 0`. -/
theorem pseudoTimeSplitStep_fixedPoint_iff (T : E → E) (δt a₀ : ℝ) (Ehist : E)
    {δT δτ : ℝ} (hτ : δτ ≠ 0) (hT : δT ≠ 0)
    (hdenom : 1 + a₀ * δτ / δT ≠ 0) (f : E) :
    pseudoTimeSplitStep T δt a₀ Ehist δT δτ f = f ↔
      implicitResidual T δt (multistepTimeOp a₀ Ehist δT) f = 0 := by
  rw [eq_comm, ← isPseudoTimeSplitStep_iff_eq T δt a₀ Ehist hτ hT hdenom f f,
    isPseudoTimeSplitStep_def, implicitResidual_apply, sub_self, smul_zero, zero_add]

/-- When the physical-time term is absent (`a₀ = 0`, `Ehist = 0`) and `δτ = δt` (`δt ≠ 0`),
`pseudoTimeSplitStep` reduces to the primitive LBE fixed-point iteration `T f`. -/
theorem pseudoTimeSplitStep_steady_eq_self (T : E → E) {δt : ℝ} (hδ : δt ≠ 0) (δT : ℝ)
    (f : E) :
    pseudoTimeSplitStep T δt 0 0 δT δt f = T f := by
  rw [pseudoTimeSplitStep_apply, zero_mul, zero_div, add_zero, inv_one, one_smul, smul_zero,
    add_zero, smul_scaledResidual_eq_unscaledResidual T hδ f, unscaledResidual_apply]
  abel

/-! ### Steady fixed-point consistency and benchmark sanity check -/

/-- When the two preceding states equal `f`, the BDF2 physical-time operator vanishes at `f`. -/
@[grind =]
theorem bdf2TimeOp_self_eq_zero (f : E) (δT : ℝ) :
    bdf2TimeOp f f δT f = 0 := by
  rw [bdf2TimeOp_apply]
  have hz : (3 : ℝ) • f - (4 : ℝ) • f + f = 0 := by module
  rw [hz, smul_zero]

/-- A steady fixed point `T f = f` with matching history `fCurr = fPrev = f` is a fixed point
of the BDF2 pseudo-time step whenever `δT ≠ 0` and `1 + 3 * δτ / (2 * δT) ≠ 0`. -/
theorem bdf2PseudoStep_eq_self_of_fixedPoint {T : E → E} {f : E} (hf : T f = f)
    (δt : ℝ) {δT δτ : ℝ} (hT : δT ≠ 0) (hdenom : 1 + 3 * δτ / (2 * δT) ≠ 0) :
    bdf2PseudoStep T δt f f δT δτ f = f := by
  rw [bdf2PseudoStep_apply, pseudoTimeSplitStep_apply, scaledResidual_apply, hf, sub_self,
    smul_zero, smul_zero, sub_zero]
  have hhist :
      (δτ / δT) • ((2 : ℝ) • f - (1 / 2 : ℝ) • f) = (3 * δτ / (2 * δT)) • f := by
    rw [smul_sub, smul_smul, smul_smul, ← sub_smul]
    congr 1
    field_simp [hT]
    ring
  have hadd : f + (3 * δτ / (2 * δT)) • f = (1 + 3 * δτ / (2 * δT)) • f := by module
  rw [hhist, hadd, show 1 + (3 / 2 : ℝ) * δτ / δT = 1 + 3 * δτ / (2 * δT) by ring,
    smul_smul, inv_mul_cancel₀ hdenom, one_smul]

/-- Non-degenerate benchmark sanity check on `PeriodicField 2 2 9`: for a nontrivial periodic
collision-streaming operator with unit-equilibrium relaxation `coll x α = -(x α - 1)`, the
nonzero uniform equilibrium `fStar = 1` satisfies `T fStar = fStar`, has vanishing BDF2 implicit
residual, and is preserved by `bdf2PseudoStep`, `rk2LbeStep`, and `ab2LbeStep`. -/
theorem periodicField_steady_bdf2PseudoStep_sanity :
    let shift : Fin 9 → ℤ × ℤ := fun α ↦
      match α.1 with
      | 1 => (1, 0) | 2 => (0, 1) | 3 => (-1, 0) | 4 => (0, -1)
      | 5 => (1, 1) | 6 => (-1, 1) | 7 => (-1, -1) | 8 => (1, -1)
      | _ => (0, 0)
    let coll : (Fin 9 → ℝ) → Fin 9 → ℝ := fun x α ↦ -(x α - 1)
    let T : PeriodicField 2 2 9 → PeriodicField 2 2 9 := periodicCollisionStream shift coll
    let fStar : PeriodicField 2 2 9 := fun _ _ ↦ 1
    fStar ≠ 0 ∧
      T fStar = fStar ∧
      bdf2ImplicitResidual T 1 fStar fStar 2 fStar = 0 ∧
      bdf2PseudoStep T 1 fStar fStar 2 1 fStar = fStar ∧
      rk2LbeStep T 1 2 fStar = fStar ∧
      ab2LbeStep T 1 2 fStar fStar = fStar := by
  intro shift coll T fStar
  have hne : fStar ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h (0, 0)) 0
    norm_num [fStar] at h0
  have hfix : T fStar = fStar := by
    refine (periodicCollisionStream_const_eq_self_iff shift coll (fun _ ↦ 1)).mpr ?_
    ext α
    simp [coll]
  have hres : scaledResidual T 1 fStar = 0 := by
    rw [scaledResidual_apply, hfix, sub_self, smul_zero]
  refine ⟨hne, hfix, ?_, ?_, ?_, ?_⟩
  · rw [bdf2ImplicitResidual_apply, implicitResidual_apply, bdf2TimeOp_self_eq_zero, zero_add,
      hres]
  · exact bdf2PseudoStep_eq_self_of_fixedPoint hfix 1 (by norm_num) (by norm_num)
  · rw [rk2LbeStep_apply, rk2LbeStage_apply, hres, smul_zero, sub_zero, hres, add_zero, smul_zero,
      sub_zero]
  · rw [ab2LbeStep_apply, hres, smul_zero, sub_self, smul_zero, sub_zero]

end PhysicalTimeIntegration

end Papers.arxiv_2611_22078
