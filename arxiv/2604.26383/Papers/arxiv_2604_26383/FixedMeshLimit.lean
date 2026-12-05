module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Park Junhu, Youngsoo Ha, Myungjoo Kang,
   "Drift-Free Conservative Dynamics from Quantized Interaction Rules", arXiv:2604.26383,
   https://arxiv.org/abs/2604.26383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import Papers.arxiv_2604_26383.QuantizedUpdate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor

/-!
# Unquantized Baseline, Fixed-Mesh Quantization Limit, and Continuum Counterexamples

Formalizes the fixed-mesh unquantized comparison and standing-assumption-compliant continuum-limit
counterexamples for the quantized conservative update (Section II of Park, Ha, and Kang,
*Drift-Free Conservative Dynamics from Quantized Interaction Rules*, `arXiv:2604.26383`) under
standard Lean axioms:

1. **Unquantized flux-splitting baseline and fixed-mesh $\delta \to 0^+$ limit**:
   Defines `unquantizedSplitTransfer`, `unquantizedStep`, `unquantizedPeriodicTransfer`,
   `unquantizedPeriodicStep`, `fqnmCellApprox`, `fqnmCenteredApprox`, `unquantizedCellApprox`,
   and `unquantizedCenteredApprox`, proving the `2 * δ` single-step rounding bound, Lipschitz
   stability, `O_n(δ)` `n`-step bounds, and `TendstoUniformly` convergence as `δ → 0⁺`.
2. **Standing-assumption-compliant continuum-limit counterexamples**:
   Proves `isKruzkovEntropySolution1D_advectionSine` for linear advection with initial datum
   `advectionSineInit x = sin (2 π x)` and exact solution `advectionExactSol t x = sin (2 π (x-t))`,
   and refutes the unqualified Section II claim (`δ → 0⁺` suffices) under all standing
   assumptions (`0 < dt, dx, δ`, CFL `≤ 1`, monotone quantized transfers, consistent flux splitting,
   smooth compact/periodic data, exact integer conservation) at both fixed mesh
   (`dx = 1/4, dt = 1/8`) and joint refinement without `δ / dt → 0`
   (`dx_m = δ_m = 1/(m+3)`, `dt_m = 1/(2(m+3)^3)`), plus the frozen-transfer lemma for
   `TauCeti.PDE.burgersFlux`.

## Main declarations

- Fixed-mesh unquantized limit: `unquantizedSplitTransfer`, `unquantizedStep`,
  `unquantizedPeriodicTransfer`, `unquantizedPeriodicStep`, `fqnmCellApprox`,
  `fqnmCenteredApprox`, `unquantizedCellApprox`, `unquantizedCenteredApprox`,
  `abs_dequantize_fqnmIntStep_sub_unquantizedStep_le`,
  `abs_dequantize_fqnmPeriodicStep_sub_unquantizedPeriodicStep_le`,
  `abs_dequantize_iterate_fqnmIntStep_sub_le`,
  `abs_dequantize_iterate_fqnmPeriodicStep_sub_le`,
  `tendstoUniformly_dequantize_iterate_fqnmIntStep`,
  `tendstoUniformly_dequantize_iterate_fqnmPeriodicStep`,
  `tendstoUniformly_fqnmCellApprox`, `tendstoUniformly_fqnmCenteredApprox`.
- Linear advection & counterexamples: `advectionSineInit`, `advectionExactSol`,
  `isKruzkovEntropySolution1D_advectionSine`, `monotone_fqnmIntStep_advection`,
  `integrableOn_fqnmCellApprox_of_dx_pos`, `integrableOn_fqnmCenteredApprox_of_dx_pos`,
  `not_tendsto_l1_fqnmCellApprox_fixedMesh`, `not_tendsto_l1_fqnmCenteredApprox_fixedMesh`,
  `quantizedSplitTransfer_eq_zero_of_abs_lt_half`, `burgersFlux_quantizedSplitTransfer_eq_zero`,
  `jointNoSubgridDx`, `jointNoSubgridDelta`, `jointNoSubgridDt`, `jointNoSubgrid_cfl_and_tendsto`,
  `tendsto_jointNoSubgrid_zero`, `not_tendsto_l1_fqnmCellApprox_jointNoSubgrid`,
  `not_tendsto_l1_fqnmCenteredApprox_jointNoSubgrid`.

## Source correspondence

- Section II (`\label{eq:conservation}`, lines 57–98): `unquantizedSplitTransfer`,
  `unquantizedStep`,
  `unquantizedPeriodicStep`, `fqnmCellApprox`, `fqnmCenteredApprox`.
- Section II (`\label{quantization_error}`, lines 107–115):
  `tendstoUniformly_dequantize_iterate_fqnmIntStep`, `not_tendsto_l1_fqnmCellApprox_fixedMesh`,
  `not_tendsto_l1_fqnmCellApprox_jointNoSubgrid`.

## Formalization Notes

Section II (lines 113–114) asserts that uniform quantization convergence `‖u - δq‖_∞ ≤ δ/2` as
`δ → 0` entails convergence of the quantized conservative evolution to the continuum entropy
solution without specifying mesh refinement `Δx, Δt → 0` or sub-grid scaling `δ / Δt → 0`.
`not_tendsto_l1_fqnmCellApprox_fixedMesh` and `not_tendsto_l1_fqnmCellApprox_jointNoSubgrid`
formalize explicit counterexamples under all standing assumptions; the sharp repaired convergence
theorem is proved in `Papers.arxiv_2604_26383.ContinuumLimit`.
-/

@[expose] public section

open scoped ContDiff ENNReal

namespace Papers.arxiv_2604_26383

open MeasureTheory NumericalAnalysis.FiniteVolume TauCeti.PDE

/-! ### 1. Unquantized Flux-Splitting Scheme & Fixed-Mesh Vanishing-Quantization Limit -/

section FixedMeshLimit

/-- Continuum two-point split interface flux `(dt / dx) * (fPlus (U i) + fMinus (U (i + 1)))` on
`ℤ`. -/
noncomputable def unquantizedSplitTransfer (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ) (U : ℤ → ℝ)
    (i : ℤ) : ℝ :=
  (dt / dx) * (fPlus (U i) + fMinus (U (i + 1)))

theorem unquantizedSplitTransfer_def (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ) (U : ℤ → ℝ)
    (i : ℤ) :
    unquantizedSplitTransfer dt dx fPlus fMinus U i =
      (dt / dx) * (fPlus (U i) + fMinus (U (i + 1))) := rfl

@[simp, grind =]
theorem unquantizedSplitTransfer_apply (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ) (U : ℤ → ℝ)
    (i : ℤ) :
    unquantizedSplitTransfer dt dx fPlus fMinus U i =
      (dt / dx) * (fPlus (U i) + fMinus (U (i + 1))) := rfl

/-- Single-step continuum conservative flux-splitting update on `ℤ` corresponding to `fqnmIntStep`.
-/
noncomputable def unquantizedStep (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ) (U : ℤ → ℝ)
    (i : ℤ) : ℝ :=
  U i - (unquantizedSplitTransfer dt dx fPlus fMinus U i -
    unquantizedSplitTransfer dt dx fPlus fMinus U (i - 1))

theorem unquantizedStep_def (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ) (U : ℤ → ℝ) :
    unquantizedStep dt dx fPlus fMinus U = fun i ↦
      U i - (unquantizedSplitTransfer dt dx fPlus fMinus U i -
        unquantizedSplitTransfer dt dx fPlus fMinus U (i - 1)) := rfl

@[simp, grind =]
theorem unquantizedStep_apply (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ) (U : ℤ → ℝ) (i : ℤ) :
    unquantizedStep dt dx fPlus fMinus U i =
      U i - (unquantizedSplitTransfer dt dx fPlus fMinus U i -
        unquantizedSplitTransfer dt dx fPlus fMinus U (i - 1)) := rfl

/-- Continuum two-point split interface flux on the periodic grid `ZMod N`. -/
noncomputable def unquantizedPeriodicTransfer {N : ℕ} (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ)
    (U : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (dt / dx) * (fPlus (U i) + fMinus (U (i + 1)))

theorem unquantizedPeriodicTransfer_def {N : ℕ} (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ)
    (U : ZMod N → ℝ) (i : ZMod N) :
    unquantizedPeriodicTransfer dt dx fPlus fMinus U i =
      (dt / dx) * (fPlus (U i) + fMinus (U (i + 1))) := rfl

@[simp, grind =]
theorem unquantizedPeriodicTransfer_apply {N : ℕ} (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ)
    (U : ZMod N → ℝ) (i : ZMod N) :
    unquantizedPeriodicTransfer dt dx fPlus fMinus U i =
      (dt / dx) * (fPlus (U i) + fMinus (U (i + 1))) := rfl

/-- Single-step continuum conservative flux-splitting update on `ZMod N` corresponding to
`fqnmPeriodicStep`. -/
noncomputable def unquantizedPeriodicStep {N : ℕ} (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ)
    (U : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  U i - (unquantizedPeriodicTransfer dt dx fPlus fMinus U i -
    unquantizedPeriodicTransfer dt dx fPlus fMinus U (i - 1))

theorem unquantizedPeriodicStep_def {N : ℕ} (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ)
    (U : ZMod N → ℝ) :
    unquantizedPeriodicStep dt dx fPlus fMinus U = fun i ↦
      U i - (unquantizedPeriodicTransfer dt dx fPlus fMinus U i -
        unquantizedPeriodicTransfer dt dx fPlus fMinus U (i - 1)) := rfl

@[simp, grind =]
theorem unquantizedPeriodicStep_apply {N : ℕ} (dt dx : ℝ) (fPlus fMinus : ℝ → ℝ)
    (U : ZMod N → ℝ) (i : ZMod N) :
    unquantizedPeriodicStep dt dx fPlus fMinus U i =
      U i - (unquantizedPeriodicTransfer dt dx fPlus fMinus U i -
        unquantizedPeriodicTransfer dt dx fPlus fMinus U (i - 1)) := rfl

/-- Piecewise-constant space-time reconstruction on `[n dt, (n+1) dt) × [j dx, (j+1) dx)` of the
quantized conservative evolution `fqnmIntStep` initialized by sampling `u₀` at `j * dx`. -/
noncomputable def fqnmCellApprox (dt dx δ : ℝ) (fPlus fMinus u₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  dequantize δ ((fqnmIntStep dt dx δ fPlus fMinus)^[⌊t / dt⌋₊]
    (fun j ↦ quantize δ (u₀ ((j : ℝ) * dx))) ⌊x / dx⌋)

theorem fqnmCellApprox_def (dt dx δ : ℝ) (fPlus fMinus u₀ : ℝ → ℝ) :
    fqnmCellApprox dt dx δ fPlus fMinus u₀ = fun t x ↦
      dequantize δ ((fqnmIntStep dt dx δ fPlus fMinus)^[⌊t / dt⌋₊]
        (fun j ↦ quantize δ (u₀ ((j : ℝ) * dx))) ⌊x / dx⌋) := rfl

@[simp, grind =]
theorem fqnmCellApprox_apply (dt dx δ : ℝ) (fPlus fMinus u₀ : ℝ → ℝ) (t x : ℝ) :
    fqnmCellApprox dt dx δ fPlus fMinus u₀ t x =
      dequantize δ ((fqnmIntStep dt dx δ fPlus fMinus)^[⌊t / dt⌋₊]
        (fun j ↦ quantize δ (u₀ ((j : ℝ) * dx))) ⌊x / dx⌋) := rfl

/-- Centered finite-volume space-time reconstruction of `fqnmIntStep` using `cellCenter` and
`cellIndex`. -/
noncomputable def fqnmCenteredApprox (dt dx δ : ℝ) (fPlus fMinus u₀ : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  dequantize δ ((fqnmIntStep dt dx δ fPlus fMinus)^[⌊t / dt⌋₊]
    (fun j ↦ quantize δ (u₀ (cellCenter dx j))) (cellIndex dx x))

theorem fqnmCenteredApprox_def (dt dx δ : ℝ) (fPlus fMinus u₀ : ℝ → ℝ) :
    fqnmCenteredApprox dt dx δ fPlus fMinus u₀ = fun t x ↦
      dequantize δ ((fqnmIntStep dt dx δ fPlus fMinus)^[⌊t / dt⌋₊]
        (fun j ↦ quantize δ (u₀ (cellCenter dx j))) (cellIndex dx x)) := rfl

@[simp, grind =]
theorem fqnmCenteredApprox_apply (dt dx δ : ℝ) (fPlus fMinus u₀ : ℝ → ℝ) (t x : ℝ) :
    fqnmCenteredApprox dt dx δ fPlus fMinus u₀ t x =
      dequantize δ ((fqnmIntStep dt dx δ fPlus fMinus)^[⌊t / dt⌋₊]
        (fun j ↦ quantize δ (u₀ (cellCenter dx j))) (cellIndex dx x)) := rfl

/-- Piecewise-constant space-time reconstruction of the unquantized scheme `unquantizedStep`. -/
noncomputable def unquantizedCellApprox (dt dx : ℝ) (fPlus fMinus u₀ : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  (unquantizedStep dt dx fPlus fMinus)^[⌊t / dt⌋₊] (fun j ↦ u₀ ((j : ℝ) * dx)) ⌊x / dx⌋

theorem unquantizedCellApprox_def (dt dx : ℝ) (fPlus fMinus u₀ : ℝ → ℝ) :
    unquantizedCellApprox dt dx fPlus fMinus u₀ = fun t x ↦
      (unquantizedStep dt dx fPlus fMinus)^[⌊t / dt⌋₊]
        (fun j ↦ u₀ ((j : ℝ) * dx)) ⌊x / dx⌋ := rfl

@[simp, grind =]
theorem unquantizedCellApprox_apply (dt dx : ℝ) (fPlus fMinus u₀ : ℝ → ℝ) (t x : ℝ) :
    unquantizedCellApprox dt dx fPlus fMinus u₀ t x =
      (unquantizedStep dt dx fPlus fMinus)^[⌊t / dt⌋₊]
        (fun j ↦ u₀ ((j : ℝ) * dx)) ⌊x / dx⌋ := rfl

/-- Centered finite-volume space-time reconstruction of `unquantizedStep` using `cellCenter` and
`cellIndex`. -/
noncomputable def unquantizedCenteredApprox (dt dx : ℝ) (fPlus fMinus u₀ : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  (unquantizedStep dt dx fPlus fMinus)^[⌊t / dt⌋₊]
    (fun j ↦ u₀ (cellCenter dx j)) (cellIndex dx x)

theorem unquantizedCenteredApprox_def (dt dx : ℝ) (fPlus fMinus u₀ : ℝ → ℝ) :
    unquantizedCenteredApprox dt dx fPlus fMinus u₀ = fun t x ↦
      (unquantizedStep dt dx fPlus fMinus)^[⌊t / dt⌋₊]
        (fun j ↦ u₀ (cellCenter dx j)) (cellIndex dx x) := rfl

@[simp, grind =]
theorem unquantizedCenteredApprox_apply (dt dx : ℝ) (fPlus fMinus u₀ : ℝ → ℝ) (t x : ℝ) :
    unquantizedCenteredApprox dt dx fPlus fMinus u₀ t x =
      (unquantizedStep dt dx fPlus fMinus)^[⌊t / dt⌋₊]
        (fun j ↦ u₀ (cellCenter dx j)) (cellIndex dx x) := rfl

private lemma abs_four_term_diff_le {c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (h1 : |a₁ - b₁| ≤ c₁) (h2 : |a₂ - b₂| ≤ c₂)
    (h3 : |a₃ - b₃| ≤ c₃) (h4 : |a₄ - b₄| ≤ c₄) :
    |((a₁ + a₂) - (a₃ + a₄)) - ((b₁ + b₂) - (b₃ + b₄))| ≤ c₁ + c₂ + c₃ + c₄ := by
  have heq : ((a₁ + a₂) - (a₃ + a₄)) - ((b₁ + b₂) - (b₃ + b₄)) =
      (a₁ - b₁) + (a₂ - b₂) - (a₃ - b₃) - (a₄ - b₄) := by ring
  rw [heq]
  have h12 := (abs_add_le (a₁ - b₁) (a₂ - b₂)).trans (add_le_add h1 h2)
  have h123 := (abs_sub _ _).trans (add_le_add h12 h3)
  exact ((abs_sub _ _).trans (add_le_add h123 h4)).trans_eq (by ring)

/-- Single-step rounding residual on `ℤ`: reconstructing one quantized step differs from one
unquantized step evaluated on the reconstructed state by at most `2 * δ` whenever `0 < δ`. -/
theorem abs_dequantize_fqnmIntStep_sub_unquantizedStep_le {dt dx δ : ℝ} (hδ : 0 < δ)
    (fPlus fMinus : ℝ → ℝ) (q : ℤ → ℤ) (i : ℤ) :
    |dequantize δ (fqnmIntStep dt dx δ fPlus fMinus q i) -
        unquantizedStep dt dx fPlus fMinus (dequantizeState δ q) i| ≤ 2 * δ := by
  rw [fqnmIntStep_apply, intStep_def, intUpdate_apply, intSplitTransfer_apply,
    intSplitTransfer_apply, sub_add_cancel, dequantize_sub, dequantize_sub,
    dequantize_add, dequantize_add, unquantizedStep_apply, unquantizedSplitTransfer_apply,
    unquantizedSplitTransfer_apply, sub_add_cancel, mul_add, mul_add, dequantizeState_apply,
    dequantizeState_apply, dequantizeState_apply, sub_sub_sub_cancel_left, abs_sub_comm]
  exact (abs_four_term_diff_le
    (abs_dequantize_quantizedSplitTransfer_sub_le hδ fPlus (q i))
    (abs_dequantize_quantizedSplitTransfer_sub_le hδ fMinus (q (i + 1)))
    (abs_dequantize_quantizedSplitTransfer_sub_le hδ fPlus (q (i - 1)))
    (abs_dequantize_quantizedSplitTransfer_sub_le hδ fMinus (q i))).trans_eq (by ring)

/-- Single-step rounding residual on `ZMod N`: reconstructing one periodic quantized step differs
from one periodic unquantized step on the reconstructed state by at most `2 * δ` for `0 < δ`. -/
theorem abs_dequantize_fqnmPeriodicStep_sub_unquantizedPeriodicStep_le {N : ℕ} {dt dx δ : ℝ}
    (hδ : 0 < δ) (fPlus fMinus : ℝ → ℝ) (q : ZMod N → ℤ) (i : ZMod N) :
    |dequantize δ (fqnmPeriodicStep dt dx δ fPlus fMinus q i) -
        unquantizedPeriodicStep dt dx fPlus fMinus (dequantizeState δ q) i| ≤ 2 * δ := by
  rw [fqnmPeriodicStep_apply, periodicStep_def, periodicUpdate_apply, periodicSplitTransfer_apply,
    periodicSplitTransfer_apply, sub_add_cancel, dequantize_sub, dequantize_sub,
    dequantize_add, dequantize_add, unquantizedPeriodicStep_apply,
    unquantizedPeriodicTransfer_apply, unquantizedPeriodicTransfer_apply, sub_add_cancel,
    mul_add, mul_add, dequantizeState_apply, dequantizeState_apply, dequantizeState_apply,
    sub_sub_sub_cancel_left, abs_sub_comm]
  exact (abs_four_term_diff_le
    (abs_dequantize_quantizedSplitTransfer_sub_le hδ fPlus (q i))
    (abs_dequantize_quantizedSplitTransfer_sub_le hδ fMinus (q (i + 1)))
    (abs_dequantize_quantizedSplitTransfer_sub_le hδ fPlus (q (i - 1)))
    (abs_dequantize_quantizedSplitTransfer_sub_le hδ fMinus (q i))).trans_eq (by ring)

private lemma unquantized_step_lip_bound {ι : Type*} [AddGroup ι] [One ι] {dt dx : ℝ}
    {KPlus KMinus : NNReal} {fPlus fMinus : ℝ → ℝ} (hPlus : LipschitzWith KPlus fPlus)
    (hMinus : LipschitzWith KMinus fMinus) {U V : ι → ℝ} {ε : ℝ}
    (hUV : ∀ j, |U j - V j| ≤ ε) (i : ι) :
    |(U i - V i) - (dt / dx) *
        ((fPlus (U i) + fMinus (U (i + 1)) - (fPlus (U (i - 1)) + fMinus (U i))) -
          (fPlus (V i) + fMinus (V (i + 1)) - (fPlus (V (i - 1)) + fMinus (V i))))| ≤
      (1 + 2 * |dt / dx| * ((KPlus : ℝ) + (KMinus : ℝ))) * ε := by
  have hfl : ∀ {f : ℝ → ℝ} {K : NNReal}, LipschitzWith K f → ∀ j,
      |f (U j) - f (V j)| ≤ (K : ℝ) * ε := fun {f K} hLip j ↦ by
    have hd := hLip.dist_le_mul (U j) (V j)
    rw [Real.dist_eq, Real.dist_eq] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (hUV j) (NNReal.coe_nonneg K))
  have hflux := abs_four_term_diff_le (hfl hPlus i) (hfl hMinus (i + 1))
    (hfl hPlus (i - 1)) (hfl hMinus i)
  have hmul : |(dt / dx) * ((fPlus (U i) + fMinus (U (i + 1)) -
      (fPlus (U (i - 1)) + fMinus (U i))) -
      (fPlus (V i) + fMinus (V (i + 1)) - (fPlus (V (i - 1)) + fMinus (V i))))| ≤
      |dt / dx| * (((KPlus : ℝ) * ε + (KMinus : ℝ) * ε +
        (KPlus : ℝ) * ε + (KMinus : ℝ) * ε)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hflux (abs_nonneg _)
  exact ((abs_sub _ _).trans (add_le_add (hUV i) hmul)).trans_eq (by ring)

private lemma abs_dequantize_iterate_sub_le_gen {α : Type*} {δ : ℝ} (hδ : 0 < δ)
    (stepQ : (α → ℤ) → (α → ℤ)) (stepU : (α → ℝ) → (α → ℝ)) (C : ℝ) (hC1 : 1 ≤ C)
    (hres : ∀ q i, |dequantize δ (stepQ q i) - stepU (dequantizeState δ q) i| ≤ 2 * δ)
    (hlip : ∀ (U V : α → ℝ) (ε : ℝ), (∀ j, |U j - V j| ≤ ε) →
      ∀ i, |stepU U i - stepU V i| ≤ C * ε)
    (U₀ : α → ℝ) (n : ℕ) (i : α) :
    |dequantizeState δ (stepQ^[n] (quantizeState δ U₀)) i - stepU^[n] U₀ i| ≤
      ((1 / 2 + 2 * (n : ℝ)) * C ^ n) * δ := by
  induction n generalizing i with
  | zero =>
    rw [Function.iterate_zero, Function.iterate_zero, id_eq, id_eq, dequantizeState_apply,
      Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one]
    exact (abs_dequantize_quantize_sub_le hδ (U₀ i)).trans_eq (by ring)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dequantizeState_apply]
    have htri := (abs_sub_le _ (stepU (dequantizeState δ
        (stepQ^[n] (quantizeState δ U₀))) i) _).trans
      (add_le_add (hres _ i) (hlip _ _ _ ih i))
    have hpow : 1 ≤ C ^ (n + 1) := one_le_pow₀ hC1
    calc _ ≤ 2 * δ + C * (((1 / 2 + 2 * (n : ℝ)) * C ^ n) * δ) := htri
      _ = 2 * 1 * δ + (1 / 2 + 2 * (n : ℝ)) * C ^ (n + 1) * δ := by rw [pow_succ']; ring
      _ ≤ 2 * C ^ (n + 1) * δ + (1 / 2 + 2 * (n : ℝ)) * C ^ (n + 1) * δ := by nlinarith [hδ]
      _ = ((1 / 2 + 2 * ((n + 1 : ℕ) : ℝ)) * C ^ (n + 1)) * δ := by push_cast; ring

/-- Explicit `n`-step `L^∞` error bound on `ℤ` between reconstructed quantized iterates and
unquantized flux-splitting iterates for globally Lipschitz split fluxes. -/
theorem abs_dequantize_iterate_fqnmIntStep_sub_le {dt dx δ : ℝ} (hδ : 0 < δ)
    {KPlus KMinus : NNReal} {fPlus fMinus : ℝ → ℝ} (hPlus : LipschitzWith KPlus fPlus)
    (hMinus : LipschitzWith KMinus fMinus) (U₀ : ℤ → ℝ) (n : ℕ) (i : ℤ) :
    let C := 1 + 2 * |dt / dx| * ((KPlus : ℝ) + (KMinus : ℝ))
    |dequantizeState δ ((fqnmIntStep dt dx δ fPlus fMinus)^[n] (quantizeState δ U₀)) i -
        (unquantizedStep dt dx fPlus fMinus)^[n] U₀ i| ≤
      ((1 / 2 + 2 * (n : ℝ)) * C ^ n) * δ := by
  intro C
  have hnn : 0 ≤ 2 * |dt / dx| * ((KPlus : ℝ) + (KMinus : ℝ)) := by positivity
  exact abs_dequantize_iterate_sub_le_gen hδ (fqnmIntStep dt dx δ fPlus fMinus)
    (unquantizedStep dt dx fPlus fMinus) C (by dsimp only [C]; linarith)
    (abs_dequantize_fqnmIntStep_sub_unquantizedStep_le hδ fPlus fMinus)
    (fun U V ε hUV j ↦ by
      have heq : unquantizedStep dt dx fPlus fMinus U j - unquantizedStep dt dx fPlus fMinus V j =
          (U j - V j) - (dt / dx) *
            ((fPlus (U j) + fMinus (U (j + 1)) - (fPlus (U (j - 1)) + fMinus (U j))) -
              (fPlus (V j) + fMinus (V (j + 1)) - (fPlus (V (j - 1)) + fMinus (V j)))) := by
        simp only [unquantizedStep_apply, unquantizedSplitTransfer_apply, sub_add_cancel]; ring
      rw [heq]; exact unquantized_step_lip_bound hPlus hMinus hUV j) U₀ n i

/-- Explicit `n`-step `L^∞` error bound on `ZMod N` between reconstructed periodic quantized
iterates and periodic unquantized iterates for globally Lipschitz split fluxes. -/
theorem abs_dequantize_iterate_fqnmPeriodicStep_sub_le {N : ℕ} {dt dx δ : ℝ} (hδ : 0 < δ)
    {KPlus KMinus : NNReal} {fPlus fMinus : ℝ → ℝ} (hPlus : LipschitzWith KPlus fPlus)
    (hMinus : LipschitzWith KMinus fMinus) (U₀ : ZMod N → ℝ) (n : ℕ) (i : ZMod N) :
    let C := 1 + 2 * |dt / dx| * ((KPlus : ℝ) + (KMinus : ℝ))
    |dequantizeState δ ((fqnmPeriodicStep dt dx δ fPlus fMinus)^[n] (quantizeState δ U₀)) i -
        (unquantizedPeriodicStep dt dx fPlus fMinus)^[n] U₀ i| ≤
      ((1 / 2 + 2 * (n : ℝ)) * C ^ n) * δ := by
  intro C
  have hnn : 0 ≤ 2 * |dt / dx| * ((KPlus : ℝ) + (KMinus : ℝ)) := by positivity
  exact abs_dequantize_iterate_sub_le_gen hδ (fqnmPeriodicStep dt dx δ fPlus fMinus)
    (unquantizedPeriodicStep dt dx fPlus fMinus) C (by dsimp only [C]; linarith)
    (abs_dequantize_fqnmPeriodicStep_sub_unquantizedPeriodicStep_le hδ fPlus fMinus)
    (fun U V ε hUV j ↦ by
      have heq : unquantizedPeriodicStep dt dx fPlus fMinus U j -
            unquantizedPeriodicStep dt dx fPlus fMinus V j =
          (U j - V j) - (dt / dx) *
            ((fPlus (U j) + fMinus (U (j + 1)) - (fPlus (U (j - 1)) + fMinus (U j))) -
              (fPlus (V j) + fMinus (V (j + 1)) - (fPlus (V (j - 1)) + fMinus (V j)))) := by
        simp only [unquantizedPeriodicStep_apply, unquantizedPeriodicTransfer_apply, sub_add_cancel]
        ring
      rw [heq]; exact unquantized_step_lip_bound hPlus hMinus hUV j) U₀ n i

private lemma tendstoUniformly_of_linear_delta_bound {α : Type*} (dt dx : ℝ)
    {KPlus KMinus : NNReal} (n : ℕ) (g : ℝ → α → ℝ) (h : α → ℝ)
    (hbd : ∀ δ > 0, ∀ i, |g δ i - h i| ≤
      ((1 / 2 + 2 * (n : ℝ)) * (1 + 2 * |dt / dx| * ((KPlus : ℝ) + (KMinus : ℝ))) ^ n) * δ) :
    TendstoUniformly g h (nhdsWithin 0 (Set.Ioi 0)) := by
  let C : ℝ := 1 + 2 * |dt / dx| * ((KPlus : ℝ) + (KMinus : ℝ))
  let K : ℝ := (1 / 2 + 2 * (n : ℝ)) * C ^ n
  have hnn : 0 ≤ 2 * |dt / dx| * ((KPlus : ℝ) + (KMinus : ℝ)) := by positivity
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith
  have hK : 0 < K := by have : 0 < C ^ n := pow_pos (by linarith) n; dsimp only [K]; positivity
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [mem_nhdsWithin.mpr ⟨Set.Iio (ε / K), isOpen_Iio,
    Set.mem_Iio.mpr (div_pos hε hK), fun _ h ↦ h⟩] with δ hδ i
  rw [Real.dist_eq, abs_sub_comm]
  exact (hbd δ (Set.mem_Ioi.mp hδ.2) i).trans_lt ((lt_div_iff₀' hK).mp (Set.mem_Iio.mp hδ.1))

/-- Fixed-mesh vanishing-quantization limit on `ℤ`: for fixed `(dt, dx)`, Lipschitz split fluxes,
and any step count `n`, reconstructed quantized iterates converge uniformly on `ℤ` to the
unquantized iterates as `δ → 0⁺`. -/
theorem tendstoUniformly_dequantize_iterate_fqnmIntStep (dt dx : ℝ) {KPlus KMinus : NNReal}
    {fPlus fMinus : ℝ → ℝ} (hPlus : LipschitzWith KPlus fPlus)
    (hMinus : LipschitzWith KMinus fMinus) (U₀ : ℤ → ℝ) (n : ℕ) :
    TendstoUniformly
      (fun δ (i : ℤ) ↦ dequantizeState δ
        ((fqnmIntStep dt dx δ fPlus fMinus)^[n] (quantizeState δ U₀)) i)
      ((unquantizedStep dt dx fPlus fMinus)^[n] U₀) (nhdsWithin 0 (Set.Ioi 0)) :=
  tendstoUniformly_of_linear_delta_bound dt dx n _ _
    fun _ hδ i ↦ abs_dequantize_iterate_fqnmIntStep_sub_le hδ hPlus hMinus U₀ n i

/-- Fixed-mesh vanishing-quantization limit on `ZMod N`: for fixed `(dt, dx)`, Lipschitz split
fluxes, and any step count `n`, reconstructed periodic quantized iterates converge uniformly on
`ZMod N` to the periodic unquantized iterates as `δ → 0⁺`. -/
theorem tendstoUniformly_dequantize_iterate_fqnmPeriodicStep {N : ℕ} (dt dx : ℝ)
    {KPlus KMinus : NNReal} {fPlus fMinus : ℝ → ℝ} (hPlus : LipschitzWith KPlus fPlus)
    (hMinus : LipschitzWith KMinus fMinus) (U₀ : ZMod N → ℝ) (n : ℕ) :
    TendstoUniformly
      (fun δ (i : ZMod N) ↦ dequantizeState δ
        ((fqnmPeriodicStep dt dx δ fPlus fMinus)^[n] (quantizeState δ U₀)) i)
      ((unquantizedPeriodicStep dt dx fPlus fMinus)^[n] U₀) (nhdsWithin 0 (Set.Ioi 0)) :=
  tendstoUniformly_of_linear_delta_bound dt dx n _ _
    fun _ hδ i ↦ abs_dequantize_iterate_fqnmPeriodicStep_sub_le hδ hPlus hMinus U₀ n i

/-- Fixed-mesh uniform convergence of `fqnmCellApprox` to `unquantizedCellApprox` on `ℝ` as
`δ → 0⁺` for any fixed `(dt, dx)` and time `t`. -/
theorem tendstoUniformly_fqnmCellApprox (dt dx : ℝ) {KPlus KMinus : NNReal}
    {fPlus fMinus : ℝ → ℝ} (hPlus : LipschitzWith KPlus fPlus)
    (hMinus : LipschitzWith KMinus fMinus) (u₀ : ℝ → ℝ) (t : ℝ) :
    TendstoUniformly (fun δ x ↦ fqnmCellApprox dt dx δ fPlus fMinus u₀ t x)
      (unquantizedCellApprox dt dx fPlus fMinus u₀ t) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hbase := (tendstoUniformly_dequantize_iterate_fqnmIntStep dt dx hPlus hMinus
    (fun j ↦ u₀ ((j : ℝ) * dx)) ⌊t / dt⌋₊).comp (fun x : ℝ ↦ ⌊x / dx⌋)
  change TendstoUniformly (fun δ x ↦ dequantizeState δ
    ((fqnmIntStep dt dx δ fPlus fMinus)^[⌊t / dt⌋₊] (quantizeState δ fun j ↦ u₀ ((j : ℝ) * dx)))
    ⌊x / dx⌋) _ _
  exact hbase

/-- Fixed-mesh uniform convergence of `fqnmCenteredApprox` to `unquantizedCenteredApprox` on `ℝ` as
`δ → 0⁺` for any fixed `(dt, dx)` and time `t`. -/
theorem tendstoUniformly_fqnmCenteredApprox (dt dx : ℝ) {KPlus KMinus : NNReal}
    {fPlus fMinus : ℝ → ℝ} (hPlus : LipschitzWith KPlus fPlus)
    (hMinus : LipschitzWith KMinus fMinus) (u₀ : ℝ → ℝ) (t : ℝ) :
    TendstoUniformly (fun δ x ↦ fqnmCenteredApprox dt dx δ fPlus fMinus u₀ t x)
      (unquantizedCenteredApprox dt dx fPlus fMinus u₀ t) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hbase := (tendstoUniformly_dequantize_iterate_fqnmIntStep dt dx hPlus hMinus
    (fun j ↦ u₀ (cellCenter dx j)) ⌊t / dt⌋₊).comp (fun x : ℝ ↦ cellIndex dx x)
  change TendstoUniformly (fun δ x ↦ dequantizeState δ
    ((fqnmIntStep dt dx δ fPlus fMinus)^[⌊t / dt⌋₊] (quantizeState δ fun j ↦ u₀ (cellCenter dx j)))
    (cellIndex dx x)) _ _
  exact hbase

end FixedMeshLimit

/-! ### 2. Standing-Assumption-Compliant Continuum-Limit Counterexamples -/

section Counterexamples

/-- Smooth $2\pi$-periodic initial datum `u₀(x) = sin (2 π x)` for linear advection. -/
noncomputable def advectionSineInit (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x)

/-- Exact traveling-wave continuum solution `u(t, x) = sin (2 π (x - t))` for linear advection
`∂_t u + ∂_x u = 0`. -/
noncomputable def advectionExactSol (t x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * (x - t))

theorem advectionSineInit_def (x : ℝ) :
    advectionSineInit x = Real.sin (2 * Real.pi * x) := rfl

theorem advectionExactSol_def (t x : ℝ) :
    advectionExactSol t x = Real.sin (2 * Real.pi * (x - t)) := rfl

private lemma abs_advectionSineInit_le_one (x : ℝ) : |advectionSineInit x| ≤ 1 :=
  Real.abs_sin_le_one _

private lemma abs_advectionSineInit_sub_le (x y : ℝ) :
    |advectionSineInit x - advectionSineInit y| ≤ 2 * Real.pi * |x - y| := by
  rw [advectionSineInit_def, advectionSineInit_def]
  calc |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)|
      ≤ |2 * Real.pi * x - 2 * Real.pi * y| := Real.abs_sin_sub_sin_le _ _
    _ = 2 * Real.pi * |x - y| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]

private lemma memLp_top_advectionSineInit : MemLp advectionSineInit ∞ volume :=
  memLp_top_of_bound (by unfold advectionSineInit; fun_prop :
      Continuous advectionSineInit).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_advectionSineInit_le_one x)

private lemma advectionSine_entropy_ineq (k : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    0 ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      (|Function.uncurry advectionExactSol p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux id k (Function.uncurry advectionExactSol p) *
          deriv (fun w ↦ φ (p.1, w)) p.2) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have hkf : ∀ u : ℝ, kruzkovFlux id k u = |u - k| := fun u ↦ by
    rw [kruzkovFlux_apply, id_eq, id_eq]
    split_ifs with h
    · exact (abs_of_nonneg (sub_nonneg.mpr h)).symm
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h)), neg_sub]
  simp_rw [Function.uncurry, hkf]
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q ↦ (q.1, q.2 + q.1)
      invFun := fun p ↦ (p.1, p.2 - p.1)
      left_inv := fun q ↦ Prod.ext rfl (by ring)
      right_inv := fun p ↦ Prod.ext rfl (by ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he_app : ∀ q : ℝ × ℝ, e q = (q.1, q.2 + q.1) := fun _ ↦ rfl
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).skew_product (g := fun t y ↦ y + t) (by fun_prop)
      (Filter.Eventually.of_forall fun t ↦ (measurePreserving_add_right volume t).map_eq)
  have hpre : e ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ Set.univ) = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    ext ⟨t, y⟩; simp [e]
  let integrand : ℝ × ℝ → ℝ := fun p ↦
    |advectionExactSol p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
      |advectionExactSol p.1 p.2 - k| * deriv (fun w ↦ φ (p.1, w)) p.2
  change 0 ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, integrand p
  have hpull : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, integrand p =
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.univ, integrand (e q) := by
    have h := hmp.setIntegral_preimage_emb e.measurableEmbedding integrand (Set.Ioi 0 ×ˢ Set.univ)
    rw [hpre] at h; exact h.symm
  have hderiv_shear : ∀ q : ℝ × ℝ,
      deriv (fun s ↦ φ (s, q.2 + s)) q.1 = fderiv ℝ φ (e q) (1, 1) := fun q ↦ by
    have hf1 : HasDerivAt (fun s : ℝ ↦ (s, q.2 + s)) (1, 1) q.1 :=
      (hasDerivAt_id q.1).prodMk ((hasDerivAt_id q.1).const_add q.2)
    exact ((hφ1.differentiable one_ne_zero (e q)).hasFDerivAt.comp_hasDerivAt_of_eq
      q.1 hf1 (he_app q)).deriv
  have hderiv_chain : ∀ q : ℝ × ℝ,
      deriv (fun s ↦ φ (s, q.2 + s)) q.1 =
        deriv (fun s ↦ φ (s, q.2 + q.1)) q.1 + deriv (fun w ↦ φ (q.1, w)) (q.2 + q.1) := by
    intro q
    have hd := (hφ1.differentiable one_ne_zero (q.1, q.2 + q.1)).hasFDerivAt
    have hf2 : HasDerivAt (fun s : ℝ ↦ (s, q.2 + q.1)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 (q.2 + q.1))
    have hf3 : HasDerivAt (fun w : ℝ ↦ (q.1, w)) (0, 1) (q.2 + q.1) :=
      (hasDerivAt_const (q.2 + q.1) q.1).prodMk (hasDerivAt_id (q.2 + q.1))
    have h2 : deriv (fun s ↦ φ (s, q.2 + q.1)) q.1 = fderiv ℝ φ (q.1, q.2 + q.1) (1, 0) :=
      (hd.comp_hasDerivAt_of_eq q.1 hf2 rfl).deriv
    have h3 : deriv (fun w ↦ φ (q.1, w)) (q.2 + q.1) = fderiv ℝ φ (q.1, q.2 + q.1) (0, 1) :=
      (hd.comp_hasDerivAt_of_eq (q.2 + q.1) hf3 rfl).deriv
    rw [hderiv_shear q, he_app, h2, h3, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have heq_int : ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.univ, integrand (e q) =
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        |advectionSineInit q.2 - k| * deriv (fun s ↦ φ (s, q.2 + s)) q.1 := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ ↦ ?_
    dsimp only [integrand]
    rw [he_app, advectionExactSol_def, show q.2 + q.1 - q.1 = q.2 by ring,
      ← advectionSineInit_def, ← mul_add, hderiv_chain q]
  rw [hpull, heq_int]
  have hzero_out : ∀ q ∉ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      |advectionSineInit q.2 - k| * deriv (fun s ↦ φ (s, q.2 + s)) q.1 = 0 := fun q hq ↦ by
    have hnp : e q ∉ tsupport φ := fun hm ↦ hq ⟨(hφ.isSmoothCompactTestOn.tsupport_subset hm).1,
      trivial⟩
    rw [hderiv_shear q, fderiv_eq_zero_of_notMem_tsupport hnp]; simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
  have hcs_shear : HasCompactSupport (fun q : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, q.2 + s)) q.1) :=
    HasCompactSupport.of_support_subset_isCompact
      (hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact.image e.symm.continuous)
      fun q hq ↦ Classical.byContradiction fun hnot ↦ hq <| by
        have hnp : e q ∉ tsupport φ := fun hm ↦ hnot ⟨e q, hm, e.left_inv q⟩
        dsimp only; rw [hderiv_shear q, fderiv_eq_zero_of_notMem_tsupport hnp]; simp
  have hcont_shear : Continuous (fun q : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, q.2 + s)) q.1) := by
    have heq : (fun q : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, q.2 + s)) q.1) =
        fun q ↦ fderiv ℝ φ (e q) (1, 1) := funext hderiv_shear
    rw [heq]; fun_prop
  have hint_full : Integrable (fun q : ℝ × ℝ ↦
      |advectionSineInit q.2 - k| * deriv (fun s ↦ φ (s, q.2 + s)) q.1) volume :=
    Continuous.integrable_of_hasCompactSupport
      ((continuous_abs.comp ((by unfold advectionSineInit; fun_prop :
        Continuous (fun q : ℝ × ℝ ↦ advectionSineInit q.2)).sub continuous_const)).mul
        hcont_shear) hcs_shear.mul_left
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  have hslice : ∀ y : ℝ,
      ∫ t : ℝ, |advectionSineInit y - k| * deriv (fun s ↦ φ (s, y + s)) t = 0 := fun y ↦ by
    rw [integral_const_mul]
    have h0 : ∫ t : ℝ, deriv (fun s ↦ φ (s, y + s)) t = 0 :=
      integral_deriv_eq_zero_of_hasCompactSupport
        (hφ1.comp (contDiff_id.prodMk (contDiff_const.add contDiff_id)))
        (HasCompactSupport.of_support_subset_isCompact
          (hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact.image continuous_fst)
          fun t ht ↦ ⟨(t, y + t), subset_tsupport φ ht, rfl⟩)
    rw [h0, mul_zero]
  simp [hslice]

/-- `advectionExactSol` is a genuine global 1D Kružkov entropy solution of linear advection
`∂_t u + ∂_x u = 0` with initial datum `advectionSineInit`. -/
theorem isKruzkovEntropySolution1D_advectionSine :
    IsKruzkovEntropySolution1D id advectionSineInit advectionExactSol := by
  have hcont : Continuous (Function.uncurry advectionExactSol) := by
    change Continuous (fun p : ℝ × ℝ ↦ Real.sin (2 * Real.pi * (p.2 - p.1)))
    fun_prop
  have hbd : ∀ p : ℝ × ℝ, ‖Function.uncurry advectionExactSol p‖ ≤ 1 := fun p ↦ by
    rw [Function.uncurry, Real.norm_eq_abs, advectionExactSol_def]; exact Real.abs_sin_le_one _
  have hmemLp : MemLp (Function.uncurry advectionExactSol) ∞
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :=
    memLp_top_of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbd)
  refine ⟨hmemLp, fun t _ ↦ (by unfold advectionExactSol; fun_prop :
      Continuous (advectionExactSol t)).locallyIntegrable,
    Filter.Eventually.of_forall fun x ↦ by simp [advectionExactSol, advectionSineInit], ?_,
    (hcont.locallyIntegrable).locallyIntegrableOn _,
    (hcont.locallyIntegrable).locallyIntegrableOn _, fun k _ hφ ↦ advectionSine_entropy_ineq k hφ⟩
  intro K hK t₀ _
  have hint_diff : ∀ t, IntegrableOn (fun x ↦ advectionExactSol t x - advectionExactSol t₀ x)
      K volume := fun t ↦
    Integrable.mono' (integrableOn_const (C := 2) hK.measure_lt_top.ne)
      (by unfold advectionExactSol; fun_prop :
        Continuous (fun x ↦ advectionExactSol t x - advectionExactSol t₀ x)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, advectionExactSol_def, advectionExactSol_def]
        exact (abs_sub _ _).trans (by
          have h1 := Real.abs_sin_le_one (2 * Real.pi * (x - t))
          have h2 := Real.abs_sin_le_one (2 * Real.pi * (x - t₀))
          linarith))
  have htend : Filter.Tendsto (fun t ↦ ∫ x in K, |advectionExactSol t x - advectionExactSol t₀ x|)
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    have hle : ∀ t, ∫ x in K, |advectionExactSol t x - advectionExactSol t₀ x| ≤
        (volume K).toReal * (2 * Real.pi * |t - t₀|) := fun t ↦ by
      calc ∫ x in K, |advectionExactSol t x - advectionExactSol t₀ x|
          ≤ ∫ _ in K, (2 * Real.pi * |t - t₀|) :=
            setIntegral_mono (hint_diff t).abs (integrableOn_const hK.measure_lt_top.ne)
              fun x ↦ by
                rw [advectionExactSol_def, advectionExactSol_def]
                calc |Real.sin (2 * Real.pi * (x - t)) - Real.sin (2 * Real.pi * (x - t₀))|
                    ≤ |2 * Real.pi * (x - t) - 2 * Real.pi * (x - t₀)| :=
                      Real.abs_sin_sub_sin_le _ _
                  _ = 2 * Real.pi * |t - t₀| := by
                      rw [show 2 * Real.pi * (x - t) - 2 * Real.pi * (x - t₀) =
                          -(2 * Real.pi * (t - t₀)) by ring, abs_neg, abs_mul,
                        abs_of_pos (by positivity)]
        _ = (volume K).toReal * (2 * Real.pi * |t - t₀|) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hle ?_
    have hc : Continuous (fun t : ℝ ↦ (volume K).toReal * (2 * Real.pi * |t - t₀|)) :=
      continuous_const.mul (continuous_const.mul
        (continuous_abs.comp (continuous_id.sub continuous_const)))
    simpa using (hc.continuousWithinAt (s := Set.Ici 0) (x := t₀)).tendsto
  have hof : Filter.Tendsto
      (fun t ↦ ENNReal.ofReal (∫ x in K, |advectionExactSol t x - advectionExactSol t₀ x|))
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend
  refine hof.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm (hint_diff t).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hint_diff t)]
  simp only [Real.norm_eq_abs]

/-- Upwind quantized advection `fqnmIntStep dt dx δ id 0` is monotone (order-preserving on `ℤ → ℤ`)
under every CFL-stable parameter triple `0 ≤ dt ≤ dx`, `0 < dx`, `0 ≤ δ`. -/
theorem monotone_fqnmIntStep_advection {dt dx δ : ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hcfl : dt ≤ dx) (hδ : 0 ≤ δ) :
    Monotone (fqnmIntStep dt dx δ id 0) := by
  intro q₁ q₂ hq i
  have hlam0 : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hlam1 : dt / dx ≤ 1 := (div_le_one hdx).mpr hcfl
  have htr0 : ∀ z : ℤ, quantizedSplitTransfer dt dx δ (0 : ℝ → ℝ) z = 0 := fun z ↦ by
    simp [quantizedSplitTransfer_def]
  have hmono_tr : Monotone (quantizedSplitTransfer dt dx δ id) := by
    intro a b hab
    rcases eq_or_lt_of_le hδ with rfl | hδpos
    · simp [quantizedSplitTransfer_def]
    · simp only [quantizedSplitTransfer_def, id_eq, round_eq,
        mul_div_cancel_left₀ _ hδpos.ne']
      exact Int.floor_mono (by linarith [mul_le_mul_of_nonneg_left (Int.cast_le.mpr hab) hlam0])
  have hmono_self : Monotone (fun z : ℤ ↦ z - quantizedSplitTransfer dt dx δ id z) := by
    intro a b hab
    rcases eq_or_lt_of_le hδ with rfl | hδpos
    · simpa [quantizedSplitTransfer_def] using hab
    · simp only [quantizedSplitTransfer_def, id_eq, round_eq,
        mul_div_cancel_left₀ _ hδpos.ne']
      have hfl : ⌊(dt / dx) * (b : ℝ) + 1 / 2⌋ ≤
          ⌊(dt / dx) * (a : ℝ) + 1 / 2⌋ + (b - a) := by
        rw [← Int.floor_add_intCast]
        refine Int.floor_mono ?_
        have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (Int.cast_le.mpr hab)
        have h1 : (dt / dx) * ((b : ℝ) - (a : ℝ)) ≤ 1 * ((b : ℝ) - (a : ℝ)) :=
          mul_le_mul_of_nonneg_right hlam1 hba
        push_cast; linarith
      omega
  rw [fqnmIntStep_apply, intStep_eq_stencil, htr0, htr0, add_zero, sub_zero,
    fqnmIntStep_apply, intStep_eq_stencil, htr0, htr0, add_zero, sub_zero]
  exact add_le_add (hmono_self (hq i)) (hmono_tr (hq (i - 1)))

private lemma sin_ge_sqrt_two_div_two_of_mem_Ico {θ : ℝ} (h1 : Real.pi / 2 ≤ θ)
    (h2 : θ ≤ 3 * Real.pi / 4) : √2 / 2 ≤ Real.sin θ := by
  have hcos := Real.antitoneOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith : θ - Real.pi / 2 ≤ Real.pi / 4)
  rw [Real.cos_sub_pi_div_two, Real.cos_pi_div_four] at hcos
  exact hcos

private lemma not_tendsto_l1_of_uniform_half_on_Icc {g : ℝ → ℝ → ℝ} {uLim : ℝ → ℝ}
    (huLim_half : ∀ x ∈ Set.Ico (1 / 2 : ℝ) (5 / 8), uLim x = 1 / 2)
    (hlim : TendstoUniformly (fun δ x ↦ g δ x) uLim (nhdsWithin 0 (Set.Ioi 0)))
    (hg_int : ∀ δ > 0, IntegrableOn (g δ) (Set.Icc (0 : ℝ) 1) volume)
    (v : ℝ → ℝ → ℝ) (hv : IsKruzkovEntropySolution1D id advectionSineInit v) :
    (∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 / 80 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |g δ x - v (1 / 4) x|) ∧
    ¬ Filter.Tendsto (fun δ ↦ ∫ x in Set.Icc (0 : ℝ) 1, |g δ x - v (1 / 4) x|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hae_v : v (1 / 4) =ᵐ[volume] advectionExactSol (1 / 4) :=
    kruzkov1D_uniqueness_ae contDiff_id memLp_top_advectionSineInit
      isKruzkovEntropySolution1D_advectionSine hv (by norm_num)
  have hgev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 / 80 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |g δ x - v (1 / 4) x| := by
    rw [Metric.tendstoUniformly_iff] at hlim
    filter_upwards [self_mem_nhdsWithin, hlim (1 / 10) (by norm_num)] with δ hδpos hδunif
    have hδ0 : 0 < δ := Set.mem_Ioi.mp hδpos
    have hv_eq : ∫ x in Set.Icc (0 : ℝ) 1, |g δ x - v (1 / 4) x| =
        ∫ x in Set.Icc (0 : ℝ) 1, |g δ x - advectionExactSol (1 / 4) x| := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae_v] with x hx; rw [hx]
    rw [hv_eq]
    have hsub : Set.Ico (1 / 2 : ℝ) (5 / 8) ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hint_g : IntegrableOn (fun x ↦ |g δ x - advectionExactSol (1 / 4) x|)
        (Set.Icc (0 : ℝ) 1) volume :=
      ((hg_int δ hδ0).sub ((by unfold advectionExactSol; fun_prop :
        Continuous (advectionExactSol (1 / 4))).continuousOn.integrableOn_compact
        isCompact_Icc)).abs
    have hpt : ∀ x ∈ Set.Ico (1 / 2 : ℝ) (5 / 8),
        (1 / 10 : ℝ) ≤ |g δ x - advectionExactSol (1 / 4) x| := fun x hx ↦ by
      have hsin : √2 / 2 ≤ advectionExactSol (1 / 4) x := by
        rw [advectionExactSol_def]
        exact sin_ge_sqrt_two_div_two_of_mem_Ico
          (by nlinarith [Real.pi_pos, hx.1]) (by nlinarith [Real.pi_pos, hx.2])
      have hrt : (7 / 10 : ℝ) < √2 / 2 := by
        have hlt : (7 / 10 : ℝ) * 2 < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
        linarith
      have hdist := hδunif x
      rw [Real.dist_eq, huLim_half x hx] at hdist
      have hg_le : g δ x < 3 / 5 := by linarith [(abs_lt.mp hdist).1]
      exact (show (1 / 10 : ℝ) ≤ advectionExactSol (1 / 4) x - g δ x by linarith).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
    have hmono1 := setIntegral_mono_set hint_g
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (Filter.Eventually.of_forall hsub)
    have hmono2 : ∫ _ in Set.Ico (1 / 2 : ℝ) (5 / 8), (1 / 10 : ℝ) ≤
        ∫ x in Set.Ico (1 / 2 : ℝ) (5 / 8), |g δ x - advectionExactSol (1 / 4) x| :=
      setIntegral_mono_on (integrableOn_const (hs := by simp))
        (hint_g.mono_set hsub) measurableSet_Ico hpt
    have hval : ∫ _ in Set.Ico (1 / 2 : ℝ) (5 / 8), (1 / 10 : ℝ) = (1 / 80 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    linarith
  refine ⟨hgev, fun htend ↦ ?_⟩
  have hge := ge_of_tendsto (htend.sub tendsto_const_nhds) (hgev.mono fun _ h ↦ sub_nonneg.mpr h)
  norm_num at hge

private lemma unquantized_advection_fixedMesh_half (j : ℤ) (hj : j = 2) :
    (unquantizedStep (1 / 8) (1 / 4) id 0)^[⌊(1 / 4 : ℝ) / (1 / 8)⌋₊]
      (fun k ↦ advectionSineInit ((k : ℝ) * (1 / 4))) j = 1 / 2 := by
  subst hj
  have hfl_t : ⌊(1 / 4 : ℝ) / (1 / 8)⌋₊ = 2 := by norm_num
  rw [hfl_t]
  let U₀ : ℤ → ℝ := fun k ↦ advectionSineInit ((k : ℝ) * (1 / 4))
  have hU0 : U₀ 0 = 0 := by simp [U₀, advectionSineInit]
  have hU1 : U₀ 1 = 1 := by
    dsimp only [U₀]; rw [advectionSineInit_def,
      show 2 * Real.pi * ((1 : ℤ) * (1 / 4 : ℝ)) = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two]
  have hU2 : U₀ 2 = 0 := by
    dsimp only [U₀]; rw [advectionSineInit_def,
      show 2 * Real.pi * ((2 : ℤ) * (1 / 4 : ℝ)) = Real.pi by push_cast; ring, Real.sin_pi]
  have hstep : ∀ (W : ℤ → ℝ) (i : ℤ),
      unquantizedStep (1 / 8) (1 / 4) id 0 W i = (W i + W (i - 1)) / 2 := fun W i ↦ by
    simp only [unquantizedStep_apply, unquantizedSplitTransfer_apply, id_eq, Pi.zero_apply,
      add_zero]
    ring
  change unquantizedStep (1 / 8) (1 / 4) id 0 (unquantizedStep (1 / 8) (1 / 4) id 0 U₀) 2 = 1 / 2
  rw [hstep _ 2, hstep U₀ 2, hstep U₀ (2 - 1)]
  norm_num [hU0, hU1, hU2]

/-- Local `L¹([a, b])` integrability of the piecewise-constant cell reconstruction
`fqnmCellApprox` for any positive spatial step `dx > 0`. -/
theorem integrableOn_fqnmCellApprox_of_dx_pos {dt dx δ : ℝ} (hdx : 0 < dx)
    (fPlus fMinus u₀ : ℝ → ℝ) (t a b : ℝ) :
    IntegrableOn (fqnmCellApprox dt dx δ fPlus fMinus u₀ t) (Set.Icc a b) volume := by
  let qn := (fqnmIntStep dt dx δ fPlus fMinus)^[⌊t / dt⌋₊]
    (fun j ↦ quantize δ (u₀ ((j : ℝ) * dx)))
  have hm : Measurable (fqnmCellApprox dt dx δ fPlus fMinus u₀ t) :=
    (measurable_of_countable (fun j : ℤ ↦ dequantize δ (qn j))).comp
      (Int.measurable_floor.comp (measurable_id.div_const dx))
  let C : ℝ := ∑ j ∈ Finset.Icc (min ⌊a / dx⌋ ⌊b / dx⌋) (max ⌊a / dx⌋ ⌊b / dx⌋),
    |dequantize δ (qn j)| + 1
  refine Integrable.mono' (integrableOn_const (C := C) (hs := by simp)) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hj : ⌊x / dx⌋ ∈ Finset.Icc (min ⌊a / dx⌋ ⌊b / dx⌋) (max ⌊a / dx⌋ ⌊b / dx⌋) := by
    rw [Finset.mem_Icc]
    exact ⟨(min_le_left _ _).trans (Int.floor_mono (div_le_div_of_nonneg_right hx.1 hdx.le)),
      (Int.floor_mono (div_le_div_of_nonneg_right hx.2 hdx.le)).trans (le_max_right _ _)⟩
  rw [Real.norm_eq_abs, fqnmCellApprox_apply]
  exact (Finset.single_le_sum (fun j _ ↦ abs_nonneg (dequantize δ (qn j))) hj).trans
    (le_add_of_nonneg_right zero_le_one)

/-- Local `L¹([a, b])` integrability of the centered finite-volume reconstruction
`fqnmCenteredApprox` for any positive spatial step `dx > 0`. -/
theorem integrableOn_fqnmCenteredApprox_of_dx_pos {dt dx δ : ℝ} (hdx : 0 < dx)
    (fPlus fMinus u₀ : ℝ → ℝ) (t a b : ℝ) :
    IntegrableOn (fqnmCenteredApprox dt dx δ fPlus fMinus u₀ t) (Set.Icc a b) volume := by
  let qn := (fqnmIntStep dt dx δ fPlus fMinus)^[⌊t / dt⌋₊]
    (fun j ↦ quantize δ (u₀ (cellCenter dx j)))
  have hm : Measurable (fqnmCenteredApprox dt dx δ fPlus fMinus u₀ t) :=
    (measurable_of_countable (fun j : ℤ ↦ dequantize δ (qn j))).comp
      (Int.measurable_floor.comp ((measurable_id.div_const dx).add_const (1 / 2)))
  let C : ℝ := ∑ j ∈ Finset.Icc (min ⌊a / dx + 1 / 2⌋ ⌊b / dx + 1 / 2⌋)
      (max ⌊a / dx + 1 / 2⌋ ⌊b / dx + 1 / 2⌋), |dequantize δ (qn j)| + 1
  refine Integrable.mono' (integrableOn_const (C := C) (hs := by simp)) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hj : cellIndex dx x ∈ Finset.Icc (min ⌊a / dx + 1 / 2⌋ ⌊b / dx + 1 / 2⌋)
      (max ⌊a / dx + 1 / 2⌋ ⌊b / dx + 1 / 2⌋) := by
    rw [Finset.mem_Icc, cellIndex_def]
    exact ⟨(min_le_left _ _).trans
        (Int.floor_mono (by linarith [div_le_div_of_nonneg_right hx.1 hdx.le])),
      (Int.floor_mono (by linarith [div_le_div_of_nonneg_right hx.2 hdx.le])).trans
        (le_max_right _ _)⟩
  rw [Real.norm_eq_abs, fqnmCenteredApprox_apply]
  exact (Finset.single_le_sum (fun j _ ↦ abs_nonneg (dequantize δ (qn j))) hj).trans
    (le_add_of_nonneg_right zero_le_one)

/-- **Counterexample 1 (`fqnmCellApprox`)**: on a fixed CFL-stable monotone mesh (`dx = 1/4`,
`dt = 1/8`), `fqnmCellApprox` fails to converge in `L¹([0, 1])` as `δ → 0⁺` to any 1D Kružkov
entropy solution `v` of linear advection with smooth periodic initial datum `advectionSineInit`.
-/
theorem not_tendsto_l1_fqnmCellApprox_fixedMesh (v : ℝ → ℝ → ℝ)
    (hv : IsKruzkovEntropySolution1D id advectionSineInit v) :
    (∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 / 80 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1,
        |fqnmCellApprox (1 / 8) (1 / 4) δ id 0 advectionSineInit (1 / 4) x - v (1 / 4) x|) ∧
    ¬ Filter.Tendsto (fun δ ↦ ∫ x in Set.Icc (0 : ℝ) 1,
        |fqnmCellApprox (1 / 8) (1 / 4) δ id 0 advectionSineInit (1 / 4) x - v (1 / 4) x|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  not_tendsto_l1_of_uniform_half_on_Icc
    (fun x hx ↦ by
      rw [unquantizedCellApprox_apply]
      exact unquantized_advection_fixedMesh_half ⌊x / (1 / 4 : ℝ)⌋
        (Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    (tendstoUniformly_fqnmCellApprox (1 / 8) (1 / 4) LipschitzWith.id
      (LipschitzWith.const (0 : ℝ)) advectionSineInit (1 / 4))
    (fun δ _ ↦ integrableOn_fqnmCellApprox_of_dx_pos (by norm_num) id 0 advectionSineInit (1 / 4)
      0 1)
    v hv

/-- **Counterexample 1 (`fqnmCenteredApprox`)**: on a fixed CFL-stable monotone mesh (`dx = 1/4`,
`dt = 1/8`), `fqnmCenteredApprox` likewise fails to converge in `L¹([0, 1])` as `δ → 0⁺` to any
1D Kružkov entropy solution `v` of linear advection. -/
theorem not_tendsto_l1_fqnmCenteredApprox_fixedMesh (v : ℝ → ℝ → ℝ)
    (hv : IsKruzkovEntropySolution1D id advectionSineInit v) :
    (∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 / 80 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1,
        |fqnmCenteredApprox (1 / 8) (1 / 4) δ id 0 advectionSineInit (1 / 4) x - v (1 / 4) x|) ∧
    ¬ Filter.Tendsto (fun δ ↦ ∫ x in Set.Icc (0 : ℝ) 1,
        |fqnmCenteredApprox (1 / 8) (1 / 4) δ id 0 advectionSineInit (1 / 4) x - v (1 / 4) x|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  not_tendsto_l1_of_uniform_half_on_Icc
    (fun x hx ↦ by
      rw [unquantizedCenteredApprox_apply]
      simp only [cellCenter_def]
      exact unquantized_advection_fixedMesh_half (cellIndex (1 / 4) x) (by
        rw [cellIndex_def, Int.floor_eq_iff]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    (tendstoUniformly_fqnmCenteredApprox (1 / 8) (1 / 4) LipschitzWith.id
      (LipschitzWith.const (0 : ℝ)) advectionSineInit (1 / 4))
    (fun δ _ ↦ integrableOn_fqnmCenteredApprox_of_dx_pos (by norm_num) id 0 advectionSineInit
      (1 / 4) 0 1)
    v hv

/-- General frozen-transfer lemma: whenever the unquantized scaled split-flux evaluation has
magnitude strictly less than `δ / 2` (`0 < δ`), `quantizedSplitTransfer dt dx δ fSplit q = 0`.
-/
theorem quantizedSplitTransfer_eq_zero_of_abs_lt_half {dt dx δ : ℝ} (hδ : 0 < δ)
    {fSplit : ℝ → ℝ} {q : ℤ} (h : |(dt / dx) * fSplit (dequantize δ q)| < δ / 2) :
    quantizedSplitTransfer dt dx δ fSplit q = 0 := by
  rw [quantizedSplitTransfer_eq_quantize, quantize_eq_floor, Int.floor_eq_zero_iff]
  have hdiv : |((dt / dx) * fSplit (dequantize δ q)) / δ| < 1 / 2 := by
    rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ]; linarith
  exact ⟨by linarith [(abs_lt.mp hdiv).1], by linarith [(abs_lt.mp hdiv).2]⟩

/-- Analogous frozen-transfer lemma for the inviscid Burgers flux `TauCeti.PDE.burgersFlux`:
whenever `0 < dt, dx, δ` and `(dt / dx) * δ * (q : ℝ)^2 < 1`, the quantized Burgers transfer
`quantizedSplitTransfer dt dx δ burgersFlux q` vanishes identically. -/
theorem burgersFlux_quantizedSplitTransfer_eq_zero {dt dx δ : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (hδ : 0 < δ) {q : ℤ} (hq : (dt / dx) * δ * (q : ℝ) ^ 2 < 1) :
    quantizedSplitTransfer dt dx δ burgersFlux q = 0 := by
  refine quantizedSplitTransfer_eq_zero_of_abs_lt_half hδ ?_
  rw [dequantize_def, burgersFlux_apply]
  have heq : (dt / dx) * ((1 / 2 : ℝ) * (δ * (q : ℝ)) ^ 2) =
      ((dt / dx) * δ * (q : ℝ) ^ 2) * (δ / 2) := by ring
  rw [heq, abs_of_nonneg (by positivity)]
  nlinarith [half_pos hδ]

/-- Spatial mesh sequence `dx_m = 1 / (m + 3)` for the joint refinement counterexample
violating `δ / dt → 0` while satisfying CFL `1/2` and `dx_m, dt_m, δ_m → 0⁺`. -/
noncomputable def jointNoSubgridDx (m : ℕ) : ℝ := 1 / ((m : ℝ) + 3)

theorem jointNoSubgridDx_def : jointNoSubgridDx = fun m : ℕ ↦ 1 / ((m : ℝ) + 3) := rfl

@[simp, grind =]
theorem jointNoSubgridDx_apply (m : ℕ) : jointNoSubgridDx m = 1 / ((m : ℝ) + 3) := rfl

/-- Quantization step sequence `δ_m = 1 / (m + 3)` for the joint refinement counterexample. -/
noncomputable def jointNoSubgridDelta (m : ℕ) : ℝ := 1 / ((m : ℝ) + 3)

theorem jointNoSubgridDelta_def : jointNoSubgridDelta = fun m : ℕ ↦ 1 / ((m : ℝ) + 3) := rfl

@[simp, grind =]
theorem jointNoSubgridDelta_apply (m : ℕ) : jointNoSubgridDelta m = 1 / ((m : ℝ) + 3) := rfl

/-- Time step sequence `dt_m = 1 / (2 (m + 3)^3)` for the joint refinement counterexample
satisfying `dt_m / dx_m ≤ 1/2` and `δ_m / dt_m = 2 (m + 3)^2 → ∞`. -/
noncomputable def jointNoSubgridDt (m : ℕ) : ℝ := 1 / (2 * ((m : ℝ) + 3) ^ 3)

theorem jointNoSubgridDt_def : jointNoSubgridDt = fun m : ℕ ↦ 1 / (2 * ((m : ℝ) + 3) ^ 3) := rfl

@[simp, grind =]
theorem jointNoSubgridDt_apply (m : ℕ) :
    jointNoSubgridDt m = 1 / (2 * ((m : ℝ) + 3) ^ 3) := rfl

/-- Positivity and CFL `1 / 2` stability at wave speed `1` for
`(jointNoSubgridDx m, jointNoSubgridDelta m, jointNoSubgridDt m)` at every index `m : ℕ`. -/
theorem jointNoSubgrid_cfl_and_tendsto (m : ℕ) :
    0 < jointNoSubgridDx m ∧ 0 < jointNoSubgridDelta m ∧ 0 < jointNoSubgridDt m ∧
      SatisfiesCFLCondition (jointNoSubgridDt m) (jointNoSubgridDx m) 1 (1 / 2) := by
  have hm : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  refine ⟨by rw [jointNoSubgridDx_apply]; positivity,
    by rw [jointNoSubgridDelta_apply]; positivity,
    by rw [jointNoSubgridDt_apply]; positivity,
    by rw [jointNoSubgridDt_apply]; positivity,
    by rw [jointNoSubgridDx_apply]; positivity,
    zero_le_one, by norm_num, by norm_num, ?_⟩
  rw [mul_one, jointNoSubgridDt_apply, jointNoSubgridDx_apply, one_div_mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hm1 : 1 ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  nlinarith [pow_pos hm 2]

/-- Joint vanishing `jointNoSubgridDx m → 0`, `jointNoSubgridDelta m → 0`, and
`jointNoSubgridDt m → 0` as `m → ∞`. -/
theorem tendsto_jointNoSubgrid_zero :
    Filter.Tendsto jointNoSubgridDx Filter.atTop (nhds 0) ∧
      Filter.Tendsto jointNoSubgridDelta Filter.atTop (nhds 0) ∧
      Filter.Tendsto jointNoSubgridDt Filter.atTop (nhds 0) := by
  rw [jointNoSubgridDx_def, jointNoSubgridDelta_def, jointNoSubgridDt_def]
  have ht1 : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 3)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ht3 : Filter.Tendsto (fun m : ℕ ↦ 2 * ((m : ℝ) + 3) ^ 3) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop two_pos
      (Filter.tendsto_pow_atTop (by decide : 3 ≠ 0) |>.comp ht1)
  refine ⟨tendsto_const_nhds.div_atTop ht1, tendsto_const_nhds.div_atTop ht1,
    tendsto_const_nhds.div_atTop ht3⟩

private lemma abs_round_le_of_abs_le_nat {x : ℝ} {N : ℕ} (hx : |x| ≤ N) :
    |round x| ≤ (N : ℤ) := by
  rw [round_eq, abs_le]
  have h1 := abs_le.mp hx
  exact ⟨by rw [Int.le_floor]; push_cast; linarith,
    by rw [Int.floor_le_iff]; push_cast; linarith⟩

private lemma jointNoSubgrid_freeze (m n : ℕ) (U₀ : ℤ → ℝ) (hU : ∀ j, |U₀ j| ≤ 1) :
    (fqnmIntStep (jointNoSubgridDt m) (jointNoSubgridDx m) (jointNoSubgridDelta m) id 0)^[n]
        (fun j ↦ quantize (jointNoSubgridDelta m) (U₀ j)) =
      fun j ↦ quantize (jointNoSubgridDelta m) (U₀ j) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have hδ : 0 < jointNoSubgridDelta m := by rw [jointNoSubgridDelta_apply]; positivity
  have hq₀ : ∀ j, |quantize (jointNoSubgridDelta m) (U₀ j)| ≤ (m : ℤ) + 3 := fun j ↦ by
    rw [quantize_def]
    have hdiv : |U₀ j / jointNoSubgridDelta m| ≤ ((m + 3 : ℕ) : ℝ) := by
      rw [jointNoSubgridDelta_apply, div_div_eq_mul_div, div_one, abs_mul, abs_of_nonneg hm_pos.le]
      push_cast; nlinarith [hU j]
    exact_mod_cast abs_round_le_of_abs_le_nat hdiv
  have hzero : ∀ q : ℤ → ℤ, (∀ j, |q j| ≤ (m : ℤ) + 3) →
      fqnmIntStep (jointNoSubgridDt m) (jointNoSubgridDx m) (jointNoSubgridDelta m) id 0 q = q := by
    intro q hq; ext i
    have htr : ∀ j, quantizedSplitTransfer (jointNoSubgridDt m) (jointNoSubgridDx m)
        (jointNoSubgridDelta m) id (q j) = 0 := fun j ↦ by
      refine quantizedSplitTransfer_eq_zero_of_abs_lt_half hδ ?_
      rw [dequantize_def, id_eq, jointNoSubgridDt_apply, jointNoSubgridDx_apply,
        jointNoSubgridDelta_apply]
      have hqR : |(q j : ℝ)| ≤ (m : ℝ) + 3 := by exact_mod_cast hq j
      have heq : |(1 / (2 * ((m : ℝ) + 3) ^ 3) / (1 / ((m : ℝ) + 3))) *
          (1 / ((m : ℝ) + 3) * (q j : ℝ))| = |(q j : ℝ)| / (2 * ((m : ℝ) + 3) ^ 3) := by
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 1 / (2 * ((m : ℝ) + 3) ^ 3)),
          abs_of_pos (by positivity : 0 < 1 / ((m : ℝ) + 3)),
          abs_mul, abs_of_pos (by positivity : 0 < 1 / ((m : ℝ) + 3))]
        field_simp [hm_pos.ne']
      rw [heq]
      have hbd : |(q j : ℝ)| / (2 * ((m : ℝ) + 3) ^ 3) ≤ 1 / (2 * ((m : ℝ) + 3) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hm_pos 2]
      have hlt : 1 / (2 * ((m : ℝ) + 3) ^ 2) < (1 / ((m : ℝ) + 3)) / 2 := by
        rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((m : ℝ) + 3)]
      exact hbd.trans_lt hlt
    have htr0 : ∀ j, quantizedSplitTransfer (jointNoSubgridDt m) (jointNoSubgridDx m)
        (jointNoSubgridDelta m) 0 (q j) = 0 := fun j ↦ by simp [quantizedSplitTransfer_def]
    simp only [fqnmIntStep_apply, intStep_apply, htr, htr0, add_zero, sub_self, sub_zero]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hzero _ hq₀]

private lemma integral_two_abs_sin_lower_bound :
    (1 / 6 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, 2 * |Real.sin (2 * Real.pi * x)| := by
  have hcont : Continuous (fun x : ℝ ↦ 2 * |Real.sin (2 * Real.pi * x)|) := by fun_prop
  have hint01 : IntegrableOn (fun x : ℝ ↦ 2 * |Real.sin (2 * Real.pi * x)|)
      (Set.Icc (0 : ℝ) 1) volume := hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hsub : Set.Icc (1 / 6 : ℝ) (1 / 3) ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpt : ∀ x ∈ Set.Icc (1 / 6 : ℝ) (1 / 3),
      (1 : ℝ) ≤ 2 * |Real.sin (2 * Real.pi * x)| := fun x hx ↦ by
    have htheta : |2 * Real.pi * x - Real.pi / 2| ≤ Real.pi / 6 := by
      rw [abs_le]; exact ⟨by nlinarith [Real.pi_pos, hx.1], by nlinarith [Real.pi_pos, hx.2]⟩
    have hcos := Real.antitoneOn_cos
      ⟨abs_nonneg _, htheta.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ htheta
    rw [Real.cos_abs, Real.cos_sub_pi_div_two, Real.cos_pi_div_six] at hcos
    have hrt : (1 / 2 : ℝ) ≤ √3 / 2 := by
      have : (1 : ℝ) ≤ √3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    linarith [(hrt.trans hcos).trans (le_abs_self _)]
  have h1 := setIntegral_mono_set hint01
    (Filter.Eventually.of_forall fun _ ↦ by positivity) (Filter.Eventually.of_forall hsub)
  have h2 := setIntegral_mono_on (integrableOn_const (hs := by simp))
    (hint01.mono_set hsub) measurableSet_Icc hpt
  have hval : ∫ _ in Set.Icc (1 / 6 : ℝ) (1 / 3), (1 : ℝ) = (1 / 6 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  linarith

private lemma jointNoSubgrid_not_tendsto_helper {g : ℕ → ℝ → ℝ}
    (hg_int : ∀ m, IntegrableOn (g m) (Set.Icc (0 : ℝ) 1) volume)
    (hg_err : ∀ m x, |g m x - advectionSineInit x| ≤
      2 * Real.pi * jointNoSubgridDx m + jointNoSubgridDelta m / 2)
    (v : ℝ → ℝ → ℝ) (hv : IsKruzkovEntropySolution1D id advectionSineInit v) :
    (∀ᶠ m in Filter.atTop,
      (1 / 12 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |g m x - v (1 / 2) x|) ∧
    ¬ Filter.Tendsto (fun m ↦ ∫ x in Set.Icc (0 : ℝ) 1, |g m x - v (1 / 2) x|)
      Filter.atTop (nhds 0) := by
  have hae_v : v (1 / 2) =ᵐ[volume] advectionExactSol (1 / 2) :=
    kruzkov1D_uniqueness_ae contDiff_id memLp_top_advectionSineInit
      isKruzkovEntropySolution1D_advectionSine hv (by norm_num)
  have herr_lim : Filter.Tendsto
      (fun m ↦ 2 * Real.pi * jointNoSubgridDx m + jointNoSubgridDelta m / 2)
      Filter.atTop (nhds 0) := by
    have ht := tendsto_jointNoSubgrid_zero
    simpa using (ht.1.const_mul (2 * Real.pi)).add (ht.2.1.div_const 2)
  have hgev : ∀ᶠ m in Filter.atTop,
      (1 / 12 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1, |g m x - v (1 / 2) x| := by
    filter_upwards [herr_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12))] with m hm
    have hv_eq : ∫ x in Set.Icc (0 : ℝ) 1, |g m x - v (1 / 2) x| =
        ∫ x in Set.Icc (0 : ℝ) 1, |g m x - advectionExactSol (1 / 2) x| := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae_v] with x hx; rw [hx]
    rw [hv_eq]
    have hcont_ex : Continuous (fun x : ℝ ↦ 2 * |Real.sin (2 * Real.pi * x)|) := by fun_prop
    have hex_eq : ∀ x, |advectionSineInit x - advectionExactSol (1 / 2) x| =
        2 * |Real.sin (2 * Real.pi * x)| := fun x ↦ by
      rw [advectionSineInit_def, advectionExactSol_def,
        show 2 * Real.pi * (x - 1 / 2) = 2 * Real.pi * x - Real.pi by ring,
        Real.sin_sub_pi, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos]
    have hpt : ∀ x, 2 * |Real.sin (2 * Real.pi * x)| - (1 / 12 : ℝ) ≤
        |g m x - advectionExactSol (1 / 2) x| := fun x ↦ by
      have h1 := (hg_err m x).trans_lt hm
      have h2 := abs_sub_le (advectionSineInit x) (g m x) (advectionExactSol (1 / 2) x)
      rw [abs_sub_comm (advectionSineInit x) (g m x), hex_eq x] at h2; linarith
    have hi_lhs : IntegrableOn (fun x ↦ 2 * |Real.sin (2 * Real.pi * x)| - (1 / 12 : ℝ))
        (Set.Icc (0 : ℝ) 1) volume :=
      (hcont_ex.continuousOn.integrableOn_compact isCompact_Icc).sub
        (integrableOn_const (hs := by simp))
    have hi_rhs : IntegrableOn (fun x ↦ |g m x - advectionExactSol (1 / 2) x|)
        (Set.Icc (0 : ℝ) 1) volume :=
      ((hg_int m).sub ((by unfold advectionExactSol; fun_prop :
        Continuous (advectionExactSol (1 / 2))).continuousOn.integrableOn_compact
        isCompact_Icc)).abs
    have hmono := setIntegral_mono_on hi_lhs hi_rhs measurableSet_Icc fun x _ ↦ hpt x
    rw [integral_sub (hcont_ex.continuousOn.integrableOn_compact isCompact_Icc)
        (integrableOn_const (hs := by simp)),
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)] at hmono
    linarith [integral_two_abs_sin_lower_bound]
  refine ⟨hgev, fun htend ↦ ?_⟩
  have hge := ge_of_tendsto (htend.sub tendsto_const_nhds) (hgev.mono fun _ h ↦ sub_nonneg.mpr h)
  norm_num at hge

/-- **Counterexample 2 (`fqnmCellApprox`)**: under joint mesh–quantization refinement
`dx_m = δ_m = 1/(m+3)` and `dt_m = 1/(2(m+3)^3)` (with `0 < dx_m, dt_m, δ_m → 0`, strict CFL
`1/2`, and monotone quantized advection step), `δ_m / dt_m ↛ 0`, all quantized transfers vanish
identically, and `fqnmCellApprox` fails to converge in `L¹([0, 1])` at `t = 1/2` to any 1D Kružkov
entropy solution `v`. -/
theorem not_tendsto_l1_fqnmCellApprox_jointNoSubgrid (v : ℝ → ℝ → ℝ)
    (hv : IsKruzkovEntropySolution1D id advectionSineInit v) :
    (∀ᶠ m in Filter.atTop,
      (1 / 12 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1,
        |fqnmCellApprox (jointNoSubgridDt m) (jointNoSubgridDx m) (jointNoSubgridDelta m)
            id 0 advectionSineInit (1 / 2) x - v (1 / 2) x|) ∧
    ¬ Filter.Tendsto (fun m ↦ ∫ x in Set.Icc (0 : ℝ) 1,
        |fqnmCellApprox (jointNoSubgridDt m) (jointNoSubgridDx m) (jointNoSubgridDelta m)
            id 0 advectionSineInit (1 / 2) x - v (1 / 2) x|)
      Filter.atTop (nhds 0) := by
  refine jointNoSubgrid_not_tendsto_helper
    (fun m ↦ integrableOn_fqnmCellApprox_of_dx_pos (jointNoSubgrid_cfl_and_tendsto m).1
      id 0 advectionSineInit (1 / 2) 0 1) (fun m x ↦ ?_) v hv
  have hfrz := jointNoSubgrid_freeze m ⌊(1 / 2 : ℝ) / jointNoSubgridDt m⌋₊
    (fun j ↦ advectionSineInit ((j : ℝ) * jointNoSubgridDx m))
    (fun j ↦ abs_advectionSineInit_le_one _)
  rw [fqnmCellApprox_apply, hfrz]
  have hdx := (jointNoSubgrid_cfl_and_tendsto m).1
  have hδ := (jointNoSubgrid_cfl_and_tendsto m).2.1
  have h1 := abs_dequantize_quantize_sub_le hδ
    (advectionSineInit ((⌊x / jointNoSubgridDx m⌋ : ℝ) * jointNoSubgridDx m))
  have hfl : |(⌊x / jointNoSubgridDx m⌋ : ℝ) * jointNoSubgridDx m - x| ≤ jointNoSubgridDx m := by
    have hlo := (le_div_iff₀ hdx).mp (Int.floor_le (x / jointNoSubgridDx m))
    have hhi := (div_lt_iff₀ hdx).mp (Int.lt_floor_add_one (x / jointNoSubgridDx m))
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have h2 := (abs_advectionSineInit_sub_le _ x).trans
    (mul_le_mul_of_nonneg_left hfl (by positivity))
  exact ((abs_sub_le _ (advectionSineInit ((⌊x / jointNoSubgridDx m⌋ : ℝ) * jointNoSubgridDx m))
    _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- **Counterexample 2 (`fqnmCenteredApprox`)**: under the same joint refinement without
`δ_m / dt_m → 0`, `fqnmCenteredApprox` likewise freezes at `u₀` and fails to converge in
`L¹([0, 1])` at `t = 1/2` to any 1D Kružkov entropy solution `v`. -/
theorem not_tendsto_l1_fqnmCenteredApprox_jointNoSubgrid (v : ℝ → ℝ → ℝ)
    (hv : IsKruzkovEntropySolution1D id advectionSineInit v) :
    (∀ᶠ m in Filter.atTop,
      (1 / 12 : ℝ) ≤ ∫ x in Set.Icc (0 : ℝ) 1,
        |fqnmCenteredApprox (jointNoSubgridDt m) (jointNoSubgridDx m) (jointNoSubgridDelta m)
            id 0 advectionSineInit (1 / 2) x - v (1 / 2) x|) ∧
    ¬ Filter.Tendsto (fun m ↦ ∫ x in Set.Icc (0 : ℝ) 1,
        |fqnmCenteredApprox (jointNoSubgridDt m) (jointNoSubgridDx m) (jointNoSubgridDelta m)
            id 0 advectionSineInit (1 / 2) x - v (1 / 2) x|)
      Filter.atTop (nhds 0) := by
  refine jointNoSubgrid_not_tendsto_helper
    (fun m ↦ integrableOn_fqnmCenteredApprox_of_dx_pos (jointNoSubgrid_cfl_and_tendsto m).1
      id 0 advectionSineInit (1 / 2) 0 1) (fun m x ↦ ?_) v hv
  have hfrz := jointNoSubgrid_freeze m ⌊(1 / 2 : ℝ) / jointNoSubgridDt m⌋₊
    (fun j ↦ advectionSineInit (cellCenter (jointNoSubgridDx m) j))
    (fun j ↦ abs_advectionSineInit_le_one _)
  rw [fqnmCenteredApprox_apply, hfrz]
  have hdx := (jointNoSubgrid_cfl_and_tendsto m).1
  have hδ := (jointNoSubgrid_cfl_and_tendsto m).2.1
  have h1 := abs_dequantize_quantize_sub_le hδ
    (advectionSineInit (cellCenter (jointNoSubgridDx m) (cellIndex (jointNoSubgridDx m) x)))
  have hcell := isCellIndex_cellIndex hdx x
  rw [isCellIndex_iff, cellLeftEdge_def, cellRightEdge_def] at hcell
  have hfl : |cellCenter (jointNoSubgridDx m) (cellIndex (jointNoSubgridDx m) x) - x| ≤
      jointNoSubgridDx m := by
    rw [cellCenter_def, abs_le]; exact ⟨by linarith [hcell.2], by linarith [hcell.1]⟩
  have h2 := (abs_advectionSineInit_sub_le _ x).trans
    (mul_le_mul_of_nonneg_left hfl (by positivity))
  exact ((abs_sub_le _ (advectionSineInit (cellCenter (jointNoSubgridDx m)
    (cellIndex (jointNoSubgridDx m) x))) _).trans (add_le_add h1 h2)).trans_eq (by ring)

end Counterexamples

end Papers.arxiv_2604_26383

end
