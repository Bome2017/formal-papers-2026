module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou,
   Taejoon Kim, Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector
   Design for OTA-FL with Imperfect CSI", arXiv:2607.16983 (v1),
   https://arxiv.org/abs/2607.16983. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_16983/README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2607_16983.ReceiveCombiningOpt
public import Papers.arxiv_2607_16983.TransmitPowerOpt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Lyapunov Virtual-Queue Optimization and Projected Gradient Descent

Formalization of the causal-CSI Lyapunov virtual-queue optimization framework, drift-plus-penalty
subproblem strong convexity, and projected gradient descent solver from Xiaoyan Ma, Shahryar
Zehtabi, Yinan Zou, Taejoon Kim, and Christopher G. Brinton, "Transmit Coefficients and Receive
Combining Vector Design for OTA-FL with Imperfect CSI", `arXiv:2607.16983v1`.

## Main declarations

1. **Virtual Queue and Telescoping Power Bound**:
   - `virtualQueue`, `virtualQueue_def`, `virtualQueue_zero`, `virtualQueue_succ`: recursive
     cumulative energy-violation queue `q[t + 1] = max (q[t] + P(t) - Pave) 0` with `q[0] = c`.
   - `virtualQueue_nonneg`, `power_sub_le_virtualQueue_sub`, `sum_power_sub_le_virtualQueue`,
     `avg_power_sub_le_virtualQueue_div`, `avg_power_le_of_virtualQueue_eq_zero`: non-negativity,
     telescoping upper bound on average power excess, and long-term average power feasibility
     whenever `virtualQueue c P Pave T = 0`.

2. **Quadratic Lyapunov Drift Upper Bound**:
   - `quadLyapunov`, `quadLyapunov_def`, `quadLyapunov_nonneg`: quadratic Lyapunov function
     `L(q) = (1 / 2) * q ^ 2`.
   - `quadLyapunov_step_le`, `condExp_quadLyapunovDrift_le_condExp`, `condExp_quadLyapunovDrift_le`:
     pointwise and conditional-expectation upper bounds on the one-step Lyapunov drift.

3. **Drift-Plus-Penalty Subproblem, Strong Convexity, and PGD Algorithms**:
   - `driftPenalty`, `roundDeviceMSE`, `lyapunovSubproblemObj`, `lyapunovSubproblemGrad`:
     per-round drift-plus-penalty objective and its exact radial derivative.
   - `hasDerivAt_lyapunovSubproblemObj`, `lyapunovSubproblemObj_strongConvex_ineq`,
     `existsUnique_isMinOn_lyapunovSubproblemObj`, `lyapunovSubproblemObj_taylor_eq`,
     `isMinOn_lyapunovSubproblemObj_of_grad_eq_zero`: exact differentiability, 1-strong
     convexity on `[0, ∞)`, existence and uniqueness of the constrained minimizer on
     `[0, Pmax]`, and exact Bregman/Taylor optimality characterization.
   - `pgdProject`, `pgdProject_mem_Icc`, `pgdStep`, `pgdIter`, `causalAltOptStep`: projected
     gradient descent solver and causal alternating optimization step.

4. **Concrete Non-Vacuity Witness**:
   - `exists_lyapunov_queue_witness`: explicit finite witness demonstrating queue draining,
     exact interior KKT optimality, and strict minimization of `lyapunovSubproblemObj`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.16983v1`):
* Section IV-C (`\label{queue}`, Algorithm 2 `\label{Alg2}`,
  and Algorithm 3 `\label{Alg3}`): `virtualQueue`, `avg_power_le_of_virtualQueue_eq_zero`,
  `quadLyapunov`, `condExp_quadLyapunovDrift_le`, `driftPenalty`, `lyapunovSubproblemObj`,
  `lyapunovSubproblemGrad`, `pgdProject`, `pgdStep`, `pgdIter`, and `causalAltOptStep`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace MeasureTheory
open Finset MeasureTheory

namespace Papers.arxiv_2607_16983

/-! ### 1. Virtual Queue and Telescoping Power Bound -/

section VirtualQueue

/-- Virtual queue tracking cumulative transmit-power excess relative to average budget `Pave`
starting from initial backlog `c` (`q[0] = c`, `q[t + 1] = max (q[t] + P t - Pave) 0`). -/
noncomputable def virtualQueue (c : ℝ) (P : ℕ → ℝ) (Pave : ℝ) (t : ℕ) : ℝ :=
  Nat.rec c (fun s q ↦ max (q + P s - Pave) 0) t

/-- Definitional unfolding of `virtualQueue`. -/
theorem virtualQueue_def (c : ℝ) (P : ℕ → ℝ) (Pave : ℝ) (t : ℕ) :
    virtualQueue c P Pave t = Nat.rec c (fun s q ↦ max (q + P s - Pave) 0) t :=
  rfl

/-- Initial state of `virtualQueue` at round `0`. -/
@[simp, grind =]
theorem virtualQueue_zero (c : ℝ) (P : ℕ → ℝ) (Pave : ℝ) :
    virtualQueue c P Pave 0 = c :=
  rfl

/-- One-step recurrence of `virtualQueue`. -/
@[simp, grind =]
theorem virtualQueue_succ (c : ℝ) (P : ℕ → ℝ) (Pave : ℝ) (t : ℕ) :
    virtualQueue c P Pave (t + 1) = max (virtualQueue c P Pave t + P t - Pave) 0 :=
  rfl

/-- Non-negativity of `virtualQueue` across all rounds whenever `0 ≤ c`. -/
theorem virtualQueue_nonneg {c : ℝ} (hc : 0 ≤ c) (P : ℕ → ℝ) (Pave : ℝ) (t : ℕ) :
    0 ≤ virtualQueue c P Pave t := by
  induction t with
  | zero => simpa using hc
  | succ t _ =>
    rw [virtualQueue_succ]
    exact le_max_right _ 0

/-- Per-round power excess `P t - Pave` is bounded above by the virtual-queue increment
`virtualQueue c P Pave (t + 1) - virtualQueue c P Pave t`. -/
theorem power_sub_le_virtualQueue_sub (c : ℝ) (P : ℕ → ℝ) (Pave : ℝ) (t : ℕ) :
    P t - Pave ≤ virtualQueue c P Pave (t + 1) - virtualQueue c P Pave t := by
  rw [virtualQueue_succ]
  linarith [le_max_left (virtualQueue c P Pave t + P t - Pave) 0]

/-- Telescoping cumulative power-excess bound over `T` rounds:
`∑ t ∈ Finset.range T, (P t - Pave) ≤ virtualQueue c P Pave T - c`. -/
theorem sum_power_sub_le_virtualQueue (c : ℝ) (P : ℕ → ℝ) (Pave : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (P t - Pave) ≤ virtualQueue c P Pave T - c := by
  calc
    ∑ t ∈ Finset.range T, (P t - Pave)
      ≤ ∑ t ∈ Finset.range T, (virtualQueue c P Pave (t + 1) - virtualQueue c P Pave t) :=
        Finset.sum_le_sum fun t _ ↦ power_sub_le_virtualQueue_sub c P Pave t
    _ = virtualQueue c P Pave T - virtualQueue c P Pave 0 :=
        Finset.sum_range_sub (virtualQueue c P Pave) T
    _ = virtualQueue c P Pave T - c := by rw [virtualQueue_zero]

/-- Time-averaged power-excess bound over `T > 0` rounds:
`(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (P t - Pave) ≤ (T : ℝ)⁻¹ * (virtualQueue c P Pave T - c)`. -/
theorem avg_power_sub_le_virtualQueue_div {T : ℕ} (hT : 0 < T) (c : ℝ) (P : ℕ → ℝ)
    (Pave : ℝ) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (P t - Pave) ≤
      (T : ℝ)⁻¹ * (virtualQueue c P Pave T - c) :=
  mul_le_mul_of_nonneg_left (sum_power_sub_le_virtualQueue c P Pave T) (by positivity)

/-- Long-term average transmit power feasibility from virtual-queue draining: if `0 < T`,
`0 ≤ c`, and `virtualQueue c P Pave T = 0`, then `(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P t ≤ Pave`. -/
theorem avg_power_le_of_virtualQueue_eq_zero {T : ℕ} (hT : 0 < T) {c : ℝ} (hc : 0 ≤ c)
    {P : ℕ → ℝ} {Pave : ℝ} (hqT : virtualQueue c P Pave T = 0) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P t ≤ Pave := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hAvg := avg_power_sub_le_virtualQueue_div hT c P Pave
  rw [hqT] at hAvg
  have hRhs : (T : ℝ)⁻¹ * (0 - c) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hSum : ∑ t ∈ Finset.range T, (P t - Pave) =
      (∑ t ∈ Finset.range T, P t) - (T : ℝ) * Pave := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hSum, mul_sub, ← mul_assoc, inv_mul_cancel₀ hT_ne, one_mul] at hAvg
  linarith

/-- `Fin T`-indexed corollary of `avg_power_le_of_virtualQueue_eq_zero`. -/
theorem avg_power_fin_le_of_virtualQueue_eq_zero {T : ℕ} (hT : 0 < T) {c : ℝ} (hc : 0 ≤ c)
    {P : ℕ → ℝ} {Pave : ℝ} (hqT : virtualQueue c P Pave T = 0) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, P t.1 ≤ Pave := by
  rw [Fin.sum_univ_eq_sum_range]
  exact avg_power_le_of_virtualQueue_eq_zero hT hc hqT

end VirtualQueue

/-! ### 2. Quadratic Lyapunov Drift Upper Bound -/

section LyapunovDrift

/-- Quadratic Lyapunov function `L(q) = (1 / 2) * q ^ 2` of a scalar virtual queue `q`. -/
noncomputable def quadLyapunov (q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * q ^ 2

/-- Definitional unfolding of `quadLyapunov`. -/
@[simp, grind =]
theorem quadLyapunov_def (q : ℝ) :
    quadLyapunov q = (1 / 2 : ℝ) * q ^ 2 :=
  rfl

/-- Non-negativity of `quadLyapunov`. -/
theorem quadLyapunov_nonneg (q : ℝ) : 0 ≤ quadLyapunov q := by
  rw [quadLyapunov_def]
  positivity

/-- Pointwise quadratic Lyapunov drift bound: for any `q, x : ℝ`,
`quadLyapunov (max (q + x) 0) - quadLyapunov q ≤ (1 / 2 : ℝ) * x ^ 2 + q * x`. -/
theorem quadLyapunov_step_le (q x : ℝ) :
    quadLyapunov (max (q + x) 0) - quadLyapunov q ≤ (1 / 2 : ℝ) * x ^ 2 + q * x := by
  rw [quadLyapunov_def, quadLyapunov_def]
  rcases le_total 0 (q + x) with hpos | hnonpos
  · rw [max_eq_left hpos]
    ring_nf
    exact le_rfl
  · rw [max_eq_right hnonpos]
    have hsq : 0 ≤ (q + x) ^ 2 := sq_nonneg (q + x)
    nlinarith

/-- Conditional-expectation Lyapunov drift bound for general integrable transmit powers `Pcurr`
given an `m`-measurable previous queue state `qPrev`. -/
theorem condExp_quadLyapunovDrift_le_condExp {Ω : Type*} [MeasureSpace Ω]
    {m : MeasurableSpace Ω}
    {qPrev Pcurr : Ω → ℝ} (Pave : ℝ)
    (hq_meas : Measurable[m] qPrev)
    (hp_int : Integrable (fun ω ↦ Pcurr ω - Pave))
    (hp2_int : Integrable (fun ω ↦ (Pcurr ω - Pave) ^ 2))
    (hqp_int : Integrable (fun ω ↦ qPrev ω * (Pcurr ω - Pave)))
    (hdrift_int : Integrable (fun ω ↦
      quadLyapunov (max (qPrev ω + Pcurr ω - Pave) 0) - quadLyapunov (qPrev ω))) :
    volume[fun ω ↦
      quadLyapunov (max (qPrev ω + Pcurr ω - Pave) 0) - quadLyapunov (qPrev ω) | m] ≤ᵐ[volume]
      fun ω ↦ (1 / 2 : ℝ) * volume[fun ω ↦ (Pcurr ω - Pave) ^ 2 | m] ω +
        qPrev ω * volume[fun ω ↦ Pcurr ω - Pave | m] ω := by
  let f₁ : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * (Pcurr ω - Pave) ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ qPrev ω * (Pcurr ω - Pave)
  have hf₁_int : Integrable f₁ volume := hp2_int.const_mul (1 / 2 : ℝ)
  have hf_ae :
      (fun ω ↦ quadLyapunov (max (qPrev ω + Pcurr ω - Pave) 0) - quadLyapunov (qPrev ω)) ≤ᵐ[volume]
        f₁ + f₂ :=
    Filter.Eventually.of_forall fun ω ↦ by
      simpa [f₁, f₂, add_sub_assoc] using quadLyapunov_step_le (qPrev ω) (Pcurr ω - Pave)
  have hMono := condExp_mono (m := m) hdrift_int (hf₁_int.add hqp_int) hf_ae
  have hAdd := condExp_add hf₁_int hqp_int m
  have hSmul : volume[f₁ | m] =ᵐ[volume]
      fun ω ↦ (1 / 2 : ℝ) * volume[fun ω ↦ (Pcurr ω - Pave) ^ 2 | m] ω :=
    condExp_smul (1 / 2 : ℝ) (fun ω ↦ (Pcurr ω - Pave) ^ 2) m
  have hPull : volume[f₂ | m] =ᵐ[volume]
      fun ω ↦ qPrev ω * volume[fun ω ↦ Pcurr ω - Pave | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hq_meas.stronglyMeasurable hqp_int hp_int
  filter_upwards [hMono, hAdd, hSmul, hPull] with ω hM hA hS hP
  simp only [Pi.add_apply] at hA
  linarith

/-- Conditional-expectation quadratic Lyapunov drift bound when the current
transmit power `Pcurr` is `m`-measurable (adapted to the conditioning information `m`). -/
theorem condExp_quadLyapunovDrift_le {Ω : Type*} [MeasureSpace Ω]
    [IsFiniteMeasure (volume : Measure Ω)] {m : MeasurableSpace Ω}
    (hm : m ≤ (inferInstance : MeasureSpace Ω).toMeasurableSpace) {qPrev Pcurr : Ω → ℝ} (Pave : ℝ)
    (hq_meas : Measurable[m] qPrev) (hp_meas : Measurable[m] Pcurr)
    (hp2_int : Integrable (fun ω ↦ (Pcurr ω - Pave) ^ 2))
    (hqp_int : Integrable (fun ω ↦ qPrev ω * (Pcurr ω - Pave)))
    (hdrift_int : Integrable (fun ω ↦
      quadLyapunov (max (qPrev ω + Pcurr ω - Pave) 0) - quadLyapunov (qPrev ω))) :
    volume[fun ω ↦
      quadLyapunov (max (qPrev ω + Pcurr ω - Pave) 0) - quadLyapunov (qPrev ω) | m] ≤ᵐ[volume]
      fun ω ↦ (1 / 2 : ℝ) * (Pcurr ω - Pave) ^ 2 + qPrev ω * (Pcurr ω - Pave) := by
  let rhs : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * (Pcurr ω - Pave) ^ 2 + qPrev ω * (Pcurr ω - Pave)
  have hrhs_meas : @Measurable Ω ℝ m _ rhs :=
    (((hp_meas.sub measurable_const).pow_const 2).const_mul (1 / 2 : ℝ)).add
      (hq_meas.mul (hp_meas.sub measurable_const))
  have hrhs_int : Integrable rhs volume := (hp2_int.const_mul (1 / 2 : ℝ)).add hqp_int
  have hf_ae :
      (fun ω ↦ quadLyapunov (max (qPrev ω + Pcurr ω - Pave) 0) - quadLyapunov (qPrev ω)) ≤ᵐ[volume]
        rhs :=
    Filter.Eventually.of_forall fun ω ↦ by
      simpa [rhs, add_sub_assoc] using quadLyapunov_step_le (qPrev ω) (Pcurr ω - Pave)
  have hMono := condExp_mono (m := m) hdrift_int hrhs_int hf_ae
  have hCondEq : volume[rhs | m] = rhs :=
    condExp_of_stronglyMeasurable hm hrhs_meas.stronglyMeasurable hrhs_int
  rwa [hCondEq] at hMono

end LyapunovDrift

/-! ### 3. Drift-Plus-Penalty Subproblem, Strong Convexity, and PGD Updates -/

section SubproblemAndPGD

/-- Quadratic drift-plus-queue penalty term `(1 / 2) * (P - Pave) ^ 2 + q * (P - Pave)` in the
per-round Lyapunov subproblem. -/
noncomputable def driftPenalty (q Pave P : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (P - Pave) ^ 2 + q * (P - Pave)

/-- Definitional unfolding of `driftPenalty`. -/
@[simp, grind =]
theorem driftPenalty_def (q Pave P : ℝ) :
    driftPenalty q Pave P = (1 / 2 : ℝ) * (P - Pave) ^ 2 + q * (P - Pave) :=
  rfl

/-- Per-round, per-device MSE contribution `(a * Real.sqrt P - 1) ^ 2 + P * c` with effective
channel gain `a = |bᴴ hHat|` and CSI distortion penalty `c = sigmaH2 * ‖b‖ ^ 2`. -/
noncomputable def roundDeviceMSE (a c P : ℝ) : ℝ :=
  (a * Real.sqrt P - 1) ^ 2 + P * c

/-- Definitional unfolding of `roundDeviceMSE`. -/
@[simp, grind =]
theorem roundDeviceMSE_def (a c P : ℝ) :
    roundDeviceMSE a c P = (a * Real.sqrt P - 1) ^ 2 + P * c :=
  rfl

/-- Objective function of the per-round Lyapunov drift-plus-penalty subproblem:
`driftPenalty q Pave P + V * roundDeviceMSE a c P`. -/
noncomputable def lyapunovSubproblemObj (q Pave V a c P : ℝ) : ℝ :=
  driftPenalty q Pave P + V * roundDeviceMSE a c P

/-- Definitional unfolding of `lyapunovSubproblemObj`. -/
@[simp, grind =]
theorem lyapunovSubproblemObj_def (q Pave V a c P : ℝ) :
    lyapunovSubproblemObj q Pave V a c P =
      driftPenalty q Pave P + V * roundDeviceMSE a c P :=
  rfl

/-- Exact first-order derivative of `lyapunovSubproblemObj q Pave V a c` with respect to `P > 0`
used by the projected gradient descent update. -/
noncomputable def lyapunovSubproblemGrad (q Pave V a c P : ℝ) : ℝ :=
  (P - Pave) + q + V * (a ^ 2 - a / Real.sqrt P + c)

/-- Definitional unfolding of `lyapunovSubproblemGrad`. -/
@[simp, grind =]
theorem lyapunovSubproblemGrad_def (q Pave V a c P : ℝ) :
    lyapunovSubproblemGrad q Pave V a c P =
      (P - Pave) + q + V * (a ^ 2 - a / Real.sqrt P + c) :=
  rfl

/-- Exact derivative formula for `lyapunovSubproblemObj` at any strictly positive transmit power
`0 < P`. -/
theorem hasDerivAt_lyapunovSubproblemObj (q Pave V a c : ℝ) {P : ℝ} (hP : 0 < P) :
    HasDerivAt (lyapunovSubproblemObj q Pave V a c)
      (lyapunovSubproblemGrad q Pave V a c P) P := by
  have hSub : HasDerivAt (fun x : ℝ ↦ x - Pave) 1 P := (hasDerivAt_id P).sub_const Pave
  have hSq : HasDerivAt (fun x : ℝ ↦ (x - Pave) ^ 2) (2 * (P - Pave) ^ 1 * 1) P :=
    hSub.pow 2
  have hHalfSq :
      HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - Pave) ^ 2)
        ((1 / 2 : ℝ) * (2 * (P - Pave) ^ 1 * 1)) P :=
    hSq.const_mul (1 / 2 : ℝ)
  have hLin : HasDerivAt (fun x : ℝ ↦ q * (x - Pave)) (q * 1) P := hSub.const_mul q
  have hDrift : HasDerivAt (driftPenalty q Pave) ((P - Pave) + q) P := by
    have hEq :
        (1 / 2 : ℝ) * (2 * (P - Pave) ^ 1 * 1) + q * 1 = (P - Pave) + q := by
      ring
    rw [← hEq]
    exact hHalfSq.fun_add hLin
  have hSqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt P)) P :=
    Real.hasDerivAt_sqrt hP.ne'
  have hMis :
      HasDerivAt (fun x : ℝ ↦ (a * Real.sqrt x - 1) ^ 2)
        (2 * (a * Real.sqrt P - 1) ^ 1 * (a * (1 / (2 * Real.sqrt P)))) P :=
    ((hSqrt.const_mul a).sub_const 1).pow 2
  have hCsi : HasDerivAt (fun x : ℝ ↦ x * c) (1 * c) P := (hasDerivAt_id P).mul_const c
  have hSqrtNe : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hMseDeriv :
      2 * (a * Real.sqrt P - 1) ^ 1 * (a * (1 / (2 * Real.sqrt P))) + 1 * c =
        a ^ 2 - a / Real.sqrt P + c := by
    field_simp
  have hMse : HasDerivAt (roundDeviceMSE a c) (a ^ 2 - a / Real.sqrt P + c) P := by
    rw [← hMseDeriv]
    exact hMis.fun_add hCsi
  exact hDrift.fun_add (hMse.const_mul V)

/-- Continuity of `lyapunovSubproblemObj q Pave V a c` on `ℝ`. -/
theorem continuous_lyapunovSubproblemObj (q Pave V a c : ℝ) :
    Continuous (lyapunovSubproblemObj q Pave V a c) := by
  unfold lyapunovSubproblemObj driftPenalty roundDeviceMSE
  fun_prop

/-- `1`-strong convexity of `lyapunovSubproblemObj q Pave V a c` on `[0, ∞)` whenever
`0 ≤ V` and `0 ≤ a`. -/
theorem lyapunovSubproblemObj_strongConvex_ineq (q Pave c : ℝ) {V a x y t : ℝ}
    (hV : 0 ≤ V) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lyapunovSubproblemObj q Pave V a c ((1 - t) * x + t * y) ≤
      (1 - t) * lyapunovSubproblemObj q Pave V a c x +
        t * lyapunovSubproblemObj q Pave V a c y -
        (1 / 2 : ℝ) * t * (1 - t) * (x - y) ^ 2 := by
  set z : ℝ := (1 - t) * x + t * y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hx) (mul_nonneg ht0 hy)
  have hDriftId :
      driftPenalty q Pave z =
        (1 - t) * driftPenalty q Pave x + t * driftPenalty q Pave y -
          (1 / 2 : ℝ) * t * (1 - t) * (x - y) ^ 2 := by
    simp only [driftPenalty_def, z]
    ring
  set s : ℝ := (1 - t) * Real.sqrt x + t * Real.sqrt y
  have hs_nonneg : 0 ≤ s :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (Real.sqrt_nonneg x))
      (mul_nonneg ht0 (Real.sqrt_nonneg y))
  have hs_sq_le : s ^ 2 ≤ z := by
    have hDiff :
        z - s ^ 2 = t * (1 - t) * (Real.sqrt x - Real.sqrt y) ^ 2 := by
      calc
        z - s ^ 2
          = (1 - t) * x + t * y - ((1 - t) * Real.sqrt x + t * Real.sqrt y) ^ 2 := rfl
        _ = (1 - t) * (Real.sqrt x ^ 2) + t * (Real.sqrt y ^ 2) -
              ((1 - t) * Real.sqrt x + t * Real.sqrt y) ^ 2 := by
            rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
        _ = t * (1 - t) * (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
    have hNonneg : 0 ≤ t * (1 - t) * (Real.sqrt x - Real.sqrt y) ^ 2 :=
      mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
    linarith
  have hs_le_sqrt : s ≤ Real.sqrt z := by
    calc
      s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_nonneg).symm
      _ ≤ Real.sqrt z := Real.sqrt_le_sqrt hs_sq_le
  have hMseExpand : ∀ u : ℝ, 0 ≤ u →
      roundDeviceMSE a c u = (a ^ 2 + c) * u + 1 - 2 * a * Real.sqrt u := fun u hu ↦ by
    calc
      roundDeviceMSE a c u
        = (a * Real.sqrt u - 1) ^ 2 + u * c := roundDeviceMSE_def a c u
      _ = a ^ 2 * (Real.sqrt u ^ 2) - 2 * a * Real.sqrt u + 1 + u * c := by ring
      _ = a ^ 2 * u - 2 * a * Real.sqrt u + 1 + u * c := by rw [Real.sq_sqrt hu]
      _ = (a ^ 2 + c) * u + 1 - 2 * a * Real.sqrt u := by ring
  have hMseConv :
      roundDeviceMSE a c z ≤
        (1 - t) * roundDeviceMSE a c x + t * roundDeviceMSE a c y := by
    rw [hMseExpand z hz, hMseExpand x hx, hMseExpand y hy]
    have hAffine :
        (a ^ 2 + c) * z + 1 =
          (1 - t) * ((a ^ 2 + c) * x + 1) + t * ((a ^ 2 + c) * y + 1) := by
      dsimp [z]
      ring
    have hSqrtMul : 2 * a * s ≤ 2 * a * Real.sqrt z :=
      mul_le_mul_of_nonneg_left hs_le_sqrt (by positivity)
    have hSqrtExpand :
        2 * a * s = (1 - t) * (2 * a * Real.sqrt x) + t * (2 * a * Real.sqrt y) := by
      dsimp [s]
      ring
    linarith
  have hVMse :
      V * roundDeviceMSE a c z ≤
        V * ((1 - t) * roundDeviceMSE a c x + t * roundDeviceMSE a c y) :=
    mul_le_mul_of_nonneg_left hMseConv hV
  rw [lyapunovSubproblemObj_def, lyapunovSubproblemObj_def, lyapunovSubproblemObj_def]
  linarith

/-- Existence and uniqueness of the global minimizer `PStar ∈ [0, Pmax]` of the per-round
Lyapunov drift-plus-penalty objective `lyapunovSubproblemObj q Pave V a c`. -/
theorem existsUnique_isMinOn_lyapunovSubproblemObj (q Pave c : ℝ) {V a Pmax : ℝ}
    (hPmax : 0 ≤ Pmax) (hV : 0 ≤ V) (ha : 0 ≤ a) :
    ∃! PStar ∈ Set.Icc (0 : ℝ) Pmax,
      ∀ P ∈ Set.Icc (0 : ℝ) Pmax,
        lyapunovSubproblemObj q Pave V a c PStar ≤ lyapunovSubproblemObj q Pave V a c P := by
  have hne : (Set.Icc (0 : ℝ) Pmax).Nonempty := Set.nonempty_Icc.mpr hPmax
  have hcont : ContinuousOn (lyapunovSubproblemObj q Pave V a c) (Set.Icc (0 : ℝ) Pmax) :=
    (continuous_lyapunovSubproblemObj q Pave V a c).continuousOn
  obtain ⟨PStar, hmem, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  refine ⟨PStar, ⟨hmem, fun P hP ↦ hmin hP⟩, fun P' ⟨hmem', hmin'⟩ ↦ ?_⟩
  have hle1 : lyapunovSubproblemObj q Pave V a c PStar ≤ lyapunovSubproblemObj q Pave V a c P' :=
    hmin hmem'
  have hle2 : lyapunovSubproblemObj q Pave V a c P' ≤ lyapunovSubproblemObj q Pave V a c PStar :=
    hmin' PStar hmem
  set mid : ℝ := (1 - (1 / 2 : ℝ)) * P' + (1 / 2 : ℝ) * PStar
  have hmid_mem : mid ∈ Set.Icc (0 : ℝ) Pmax :=
    ⟨by dsimp only [mid]; linarith [hmem'.1, hmem.1],
     by dsimp only [mid]; linarith [hmem'.2, hmem.2]⟩
  have hmid_le :
      lyapunovSubproblemObj q Pave V a c PStar ≤ lyapunovSubproblemObj q Pave V a c mid :=
    hmin hmid_mem
  have hStrong :=
    lyapunovSubproblemObj_strongConvex_ineq q Pave c (t := (1 / 2 : ℝ)) hV ha hmem'.1 hmem.1
      (by norm_num) (by norm_num)
  have hSqNonpos : (P' - PStar) ^ 2 ≤ 0 := by
    change lyapunovSubproblemObj q Pave V a c mid ≤ _ at hStrong
    linarith
  have hSqZero : (P' - PStar) ^ 2 = 0 := le_antisymm hSqNonpos (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hSqZero)

/-- Exact Bregman/Taylor identity around any positive power `PStar > 0` for
`lyapunovSubproblemObj q Pave V a c` on `0 ≤ P`. -/
theorem lyapunovSubproblemObj_taylor_eq (q Pave V a c : ℝ) {P PStar : ℝ}
    (hP : 0 ≤ P) (hPStar : 0 < PStar) :
    lyapunovSubproblemObj q Pave V a c P =
      lyapunovSubproblemObj q Pave V a c PStar +
        lyapunovSubproblemGrad q Pave V a c PStar * (P - PStar) +
        (1 / 2 : ℝ) * (P - PStar) ^ 2 +
        (V * a / Real.sqrt PStar) * (Real.sqrt P - Real.sqrt PStar) ^ 2 := by
  set u : ℝ := Real.sqrt P
  set uStar : ℝ := Real.sqrt PStar
  have hu2 : u ^ 2 = P := Real.sq_sqrt hP
  have huStar2 : uStar ^ 2 = PStar := Real.sq_sqrt hPStar.le
  have huStar_ne : uStar ≠ 0 := (Real.sqrt_pos.mpr hPStar).ne'
  rw [lyapunovSubproblemObj_def, lyapunovSubproblemObj_def, driftPenalty_def, driftPenalty_def,
    roundDeviceMSE_def, roundDeviceMSE_def, lyapunovSubproblemGrad_def]
  change (1 / 2 : ℝ) * (P - Pave) ^ 2 + q * (P - Pave) + V * ((a * u - 1) ^ 2 + P * c) =
    ((1 / 2 : ℝ) * (PStar - Pave) ^ 2 + q * (PStar - Pave) +
        V * ((a * uStar - 1) ^ 2 + PStar * c)) +
      ((PStar - Pave) + q + V * (a ^ 2 - a / uStar + c)) * (P - PStar) +
      (1 / 2 : ℝ) * (P - PStar) ^ 2 +
      (V * a / uStar) * (u - uStar) ^ 2
  rw [← hu2, ← huStar2]
  field_simp
  ring

/-- Sufficient first-order optimality criterion for `lyapunovSubproblemObj`: any interior
stationary point `0 < PStar ≤ Pmax` with `lyapunovSubproblemGrad q Pave V a c PStar = 0` achieves
the quadratic strong-convexity lower bound over all `P ∈ [0, Pmax]`. -/
theorem isMinOn_lyapunovSubproblemObj_of_grad_eq_zero {q Pave V a c Pmax PStar : ℝ}
    (hPStar_pos : 0 < PStar) (hPStar_le : PStar ≤ Pmax) (hV : 0 ≤ V) (ha : 0 ≤ a)
    (hgrad : lyapunovSubproblemGrad q Pave V a c PStar = 0) :
    PStar ∈ Set.Icc (0 : ℝ) Pmax ∧
      ∀ P ∈ Set.Icc (0 : ℝ) Pmax,
        lyapunovSubproblemObj q Pave V a c PStar + (1 / 2 : ℝ) * (P - PStar) ^ 2 ≤
          lyapunovSubproblemObj q Pave V a c P := by
  refine ⟨⟨hPStar_pos.le, hPStar_le⟩, fun P hP ↦ ?_⟩
  rw [lyapunovSubproblemObj_taylor_eq q Pave V a c hP.1 hPStar_pos, hgrad, zero_mul, add_zero]
  have hBreg : 0 ≤ (V * a / Real.sqrt PStar) * (Real.sqrt P - Real.sqrt PStar) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hV ha) (Real.sqrt_nonneg PStar)) (sq_nonneg _)
  linarith

/-- Box projection onto `[0, Pmax]` for the projected gradient descent update. -/
noncomputable def pgdProject (Pmax P : ℝ) : ℝ :=
  min (max P 0) Pmax

/-- Definitional unfolding of `pgdProject`. -/
@[simp, grind =]
theorem pgdProject_def (Pmax P : ℝ) :
    pgdProject Pmax P = min (max P 0) Pmax :=
  rfl

/-- `pgdProject Pmax P` lies inside `[0, Pmax]` whenever `0 ≤ Pmax`. -/
theorem pgdProject_mem_Icc {Pmax : ℝ} (hPmax : 0 ≤ Pmax) (P : ℝ) :
    pgdProject Pmax P ∈ Set.Icc (0 : ℝ) Pmax :=
  ⟨le_min (le_max_right P 0) hPmax, min_le_right (max P 0) Pmax⟩

/-- Single projected gradient descent step for `lyapunovSubproblemObj` on `[0, Pmax]` with step
size `delta`. -/
noncomputable def pgdStep (q Pave V a c Pmax delta P : ℝ) : ℝ :=
  pgdProject Pmax (P - delta * lyapunovSubproblemGrad q Pave V a c P)

/-- Definitional unfolding of `pgdStep`. -/
@[simp, grind =]
theorem pgdStep_def (q Pave V a c Pmax delta P : ℝ) :
    pgdStep q Pave V a c Pmax delta P =
      pgdProject Pmax (P - delta * lyapunovSubproblemGrad q Pave V a c P) :=
  rfl

/-- Every `pgdStep` iterate lies inside `[0, Pmax]` whenever `0 ≤ Pmax`. -/
theorem pgdStep_mem_Icc {Pmax : ℝ} (hPmax : 0 ≤ Pmax) (q Pave V a c delta P : ℝ) :
    pgdStep q Pave V a c Pmax delta P ∈ Set.Icc (0 : ℝ) Pmax :=
  pgdProject_mem_Icc hPmax _

/-- `Q`-iteration projected gradient descent trajectory starting from `P₀`. -/
noncomputable def pgdIter (q Pave V a c Pmax delta P₀ : ℝ) (Q : ℕ) : ℝ :=
  Nat.rec P₀ (fun _ P ↦ pgdStep q Pave V a c Pmax delta P) Q

/-- Definitional unfolding of `pgdIter`. -/
theorem pgdIter_def (q Pave V a c Pmax delta P₀ : ℝ) (Q : ℕ) :
    pgdIter q Pave V a c Pmax delta P₀ Q =
      Nat.rec P₀ (fun _ P ↦ pgdStep q Pave V a c Pmax delta P) Q :=
  rfl

/-- Initial iterate of `pgdIter`. -/
@[simp, grind =]
theorem pgdIter_zero (q Pave V a c Pmax delta P₀ : ℝ) :
    pgdIter q Pave V a c Pmax delta P₀ 0 = P₀ :=
  rfl

/-- One-step recurrence of `pgdIter`. -/
@[simp, grind =]
theorem pgdIter_succ (q Pave V a c Pmax delta P₀ : ℝ) (n : ℕ) :
    pgdIter q Pave V a c Pmax delta P₀ (n + 1) =
      pgdStep q Pave V a c Pmax delta (pgdIter q Pave V a c Pmax delta P₀ n) :=
  rfl

/-- Feasibility of `pgdIter` in `[0, Pmax]` whenever `P₀ ∈ [0, Pmax]`. -/
theorem pgdIter_mem_Icc {Pmax : ℝ} (hPmax : 0 ≤ Pmax) (q Pave V a c delta : ℝ)
    {P₀ : ℝ} (hP₀ : P₀ ∈ Set.Icc (0 : ℝ) Pmax) (Q : ℕ) :
    pgdIter q Pave V a c Pmax delta P₀ Q ∈ Set.Icc (0 : ℝ) Pmax := by
  induction Q with
  | zero => simpa using hP₀
  | succ n _ =>
    rw [pgdIter_succ]
    exact pgdStep_mem_Icc hPmax q Pave V a c delta _

/-- One outer causal-CSI alternating optimization iteration: updates per-device transmit powers
`PNext` via `Q` projected gradient descent steps, sets phase-aligned transmit coefficients
`muNext`, and updates the receive combining vector `bNext` via MMSE combining. -/
noncomputable def causalAltOptStep {K M : ℕ} (q Pave Pmax : Fin K → ℝ)
    (V delta sigmaH2 sigma02 : ℝ) (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (P₀ : Fin K → ℝ) (Q : ℕ) (b : EuclideanSpace ℂ (Fin M)) :
    (Fin K → ℝ) × (Fin K → ℂ) × EuclideanSpace ℂ (Fin M) :=
  let PNext : Fin K → ℝ := fun k ↦
    pgdIter (q k) (Pave k) V ‖⟪b, hHat k⟫_ℂ‖ (sigmaH2 * ‖b‖ ^ 2) (Pmax k) delta (P₀ k) Q
  let muNext : Fin K → ℂ := fun k ↦ alignedCoeff (PNext k) ⟪b, hHat k⟫_ℂ
  let bNext : EuclideanSpace ℂ (Fin M) :=
    optimalCombiningVec (effChannel hHat muNext) (effNoiseVar muNext sigmaH2 sigma02)
  (PNext, muNext, bNext)

/-- Definitional unfolding of `causalAltOptStep`. -/
theorem causalAltOptStep_def {K M : ℕ} (q Pave Pmax : Fin K → ℝ)
    (V delta sigmaH2 sigma02 : ℝ) (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (P₀ : Fin K → ℝ) (Q : ℕ) (b : EuclideanSpace ℂ (Fin M)) :
    causalAltOptStep q Pave Pmax V delta sigmaH2 sigma02 hHat P₀ Q b =
      let PNext : Fin K → ℝ := fun k ↦
        pgdIter (q k) (Pave k) V ‖⟪b, hHat k⟫_ℂ‖ (sigmaH2 * ‖b‖ ^ 2) (Pmax k) delta (P₀ k) Q
      let muNext : Fin K → ℂ := fun k ↦ alignedCoeff (PNext k) ⟪b, hHat k⟫_ℂ
      let bNext : EuclideanSpace ℂ (Fin M) :=
        optimalCombiningVec (effChannel hHat muNext) (effNoiseVar muNext sigmaH2 sigma02)
      (PNext, muNext, bNext) :=
  rfl

/-- Per-device peak-power feasibility of the transmit powers and coefficients produced by
`causalAltOptStep`. -/
theorem causalAltOptStep_peak_le {K M : ℕ} (q Pave Pmax : Fin K → ℝ)
    (V delta sigmaH2 sigma02 : ℝ) (hHat : Fin K → EuclideanSpace ℂ (Fin M))
    (P₀ : Fin K → ℝ) (hP₀ : ∀ k, P₀ k ∈ Set.Icc (0 : ℝ) (Pmax k))
    (Q : ℕ) (b : EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    let res := causalAltOptStep q Pave Pmax V delta sigmaH2 sigma02 hHat P₀ Q b
    res.1 k ∈ Set.Icc (0 : ℝ) (Pmax k) ∧ ‖res.2.1 k‖ ^ 2 ≤ Pmax k := by
  have hPmax : 0 ≤ Pmax k := (hP₀ k).1.trans (hP₀ k).2
  have hMem :
      (causalAltOptStep q Pave Pmax V delta sigmaH2 sigma02 hHat P₀ Q b).1 k ∈
        Set.Icc (0 : ℝ) (Pmax k) :=
    pgdIter_mem_Icc hPmax _ _ _ _ _ _ (hP₀ k) Q
  refine ⟨hMem, ?_⟩
  rw [causalAltOptStep_def] at hMem ⊢
  dsimp only at hMem ⊢
  rw [norm_sq_alignedCoeff hMem.1]
  exact hMem.2

/-- Conditional optimality of the receive combining vector produced by `causalAltOptStep` for
fixed updated transmit coefficients `muNext`. -/
theorem causalAltOptStep_combining_isMinOn {K M : ℕ} (q Pave Pmax : Fin K → ℝ)
    (V delta sigmaH2 sigma02 : ℝ) (hsigmaH2 : 0 ≤ sigmaH2) (hsigma02 : 0 ≤ sigma02)
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (P₀ : Fin K → ℝ) (Q : ℕ)
    (b : EuclideanSpace ℂ (Fin M))
    (hbeta : 0 < effNoiseVar
      (causalAltOptStep q Pave Pmax V delta sigmaH2 sigma02 hHat P₀ Q b).2.1
      sigmaH2 sigma02)
    (b' : EuclideanSpace ℂ (Fin M)) :
    let res := causalAltOptStep q Pave Pmax V delta sigmaH2 sigma02 hHat P₀ Q b
    combiningRoundObj hHat res.2.1 sigmaH2 sigma02 res.2.2 ≤
      combiningRoundObj hHat res.2.1 sigmaH2 sigma02 b' :=
  theorem3_combiningVec_isMinOn hHat _ hsigmaH2 hsigma02 hbeta b'

end SubproblemAndPGD

/-! ### 4. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness for the Lyapunov virtual queue and subproblem:
1. A 2-round trajectory with initial backlog `c = 1 / 2`, average budget `Pave = 1`, and powers
   `P 0 = 3 / 2`, `P 1 = 0` where the queue grows to `1` at round 1 and drains to `0` at round 2,
   achieving `(2 : ℝ)⁻¹ * ∑ t ∈ Finset.range 2, P t = 3 / 4 ≤ 1`;
2. An interior stationary point `PStar = 1 / 4 ∈ [0, 1]` for `(q, Pave, V, a, c) =
   (1 / 4, 1 / 2, 1, 1, 1)` where `lyapunovSubproblemGrad` vanishes, `pgdStep` fixes `1 / 4`,
   and `1 / 4` strictly minimizes `lyapunovSubproblemObj` over `[0, 1]`. -/
theorem exists_lyapunov_queue_witness :
    ∃ (c Pave : ℝ) (P : ℕ → ℝ) (PStar : ℝ),
      0 < c ∧
      virtualQueue c P Pave 1 = 1 ∧
      virtualQueue c P Pave 2 = 0 ∧
      (2 : ℝ)⁻¹ * ∑ t ∈ Finset.range 2, P t ≤ Pave ∧
      PStar ∈ Set.Icc (0 : ℝ) 1 ∧
      lyapunovSubproblemGrad (1 / 4) (1 / 2) 1 1 1 PStar = 0 ∧
      pgdStep (1 / 4) (1 / 2) 1 1 1 1 (1 / 10) PStar = PStar ∧
      ∀ P' ∈ Set.Icc (0 : ℝ) 1, P' ≠ PStar →
        lyapunovSubproblemObj (1 / 4) (1 / 2) 1 1 1 PStar <
          lyapunovSubproblemObj (1 / 4) (1 / 2) 1 1 1 P' := by
  let P : ℕ → ℝ := fun t ↦ if t = 0 then 3 / 2 else 0
  have hq1 : virtualQueue (1 / 2) P 1 1 = 1 := by
    rw [virtualQueue_succ, virtualQueue_zero]
    norm_num [P]
  have hq2 : virtualQueue (1 / 2) P 1 2 = 0 := by
    rw [virtualQueue_succ, hq1]
    norm_num [P]
  have hAvg : (2 : ℝ)⁻¹ * ∑ t ∈ Finset.range 2, P t ≤ 1 :=
    avg_power_le_of_virtualQueue_eq_zero (by norm_num) (by norm_num) hq2
  have hmem : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgrad : lyapunovSubproblemGrad (1 / 4) (1 / 2) 1 1 1 (1 / 4) = 0 := by
    rw [lyapunovSubproblemGrad_def, hsqrt]
    norm_num
  have hpgd : pgdStep (1 / 4) (1 / 2) 1 1 1 1 (1 / 10) (1 / 4) = 1 / 4 := by
    rw [pgdStep_def, hgrad, pgdProject_def]
    norm_num
  refine ⟨1 / 2, 1, P, 1 / 4, by norm_num, hq1, hq2, hAvg, hmem, hgrad, hpgd, ?_⟩
  intro P' hP' hne
  have hMin := isMinOn_lyapunovSubproblemObj_of_grad_eq_zero
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (by norm_num) (by norm_num) hgrad
  have hLe := hMin.2 P' hP'
  have hSqPos : 0 < (1 / 2 : ℝ) * (P' - 1 / 4) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

end NonVacuityWitness

end Papers.arxiv_2607_16983
