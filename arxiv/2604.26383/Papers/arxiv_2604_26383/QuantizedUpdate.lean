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

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FloatingPoint.UniformQuantization
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Quantized Conservative Update, Drift-Free Integer Conservation, and Nonlinear System Extensions

Formalizes the foundational operator-level quantized interaction framework of Park, Ha, and Kang
(*Drift-Free Conservative Dynamics from Quantized Interaction Rules*, `arXiv:2604.26383`) under
standard Lean axioms:

1. **State quantization, reconstruction, and uniform error bounds**:
   scalar quantization `quantize`, reconstruction `dequantize`, gridwise operators `quantizeState`
   and `dequantizeState`, exact bridge to `FloatingPoint.uniformQuantize` and
   `NumericalAnalysis.FiniteVolume.cellIndex`, nearest-lattice optimality, sharp `δ / 2` error
   bounds in pointwise absolute value, finite-grid `L^∞` sup norm, `lp (fun _ ↦ ℝ) ∞`, and `ciSup`
   over arbitrary nonempty index sets, together with uniform convergence `TendstoUniformly` as
   `δ → 0⁺`.
2. **Scalar 1D conservative integer-transfer operator and exact drift-free conservation**:
   primitive integer conservative update `intUpdate`, split interface transfer `intSplitTransfer`,
   composite step `intStep`, periodic grid counterparts `periodicUpdate`, `periodicSplitTransfer`,
   and `periodicStep` on `ZMod N`, quantized split-flux operators `quantizedSplitTransfer`,
   `fqnmIntStep`, and `fqnmPeriodicStep`, exact bridge to
   `NumericalAnalysis.FiniteVolume.conservativeUpdate`, constant-state preservation, finite speed
   of support propagation on `ℤ`, and exact drift-free multi-step integer conservation on `ZMod N`
   (including arbitrary summation-order permutations), finite intervals `Finset.Icc a b`, and
   compactly supported states on `ℤ` (`tsum`).
3. **Multidimensional oriented-face and coupled nonlinear vector-system extensions**:
   antisymmetric oriented-face transfers `IsAntisymmetricFaceTransfer` with internal-face pairwise
   cancellation and subdomain boundary flux balance `faceSystemUpdate`, coupled vector-valued 1D
   (`systemPeriodicStep`) and `d`-dimensional Cartesian (`multidimPeriodicStep`) lattice systems,
   and a 1D Shu–Osher compressible Euler (`γ = 7 / 5`) witness built directly on
   `CompressibleEuler.eulerFlux` proving flux-splitting consistency, pressure-mediated
   intercomponent coupling in quantized transfers, and exact multi-step conservation of integer
   mass, momentum, and total energy on shock–oscillation initial profiles.

## Main declarations

- Quantization and `L^∞` error:
  `quantize`, `dequantize`, `quantizeState`, `dequantizeState`,
  `dequantize_quantize_eq_uniformQuantize`, `quantize_dequantize`, `monotone_quantize`,
  `monotone_dequantize`, `abs_sub_dequantize_quantize_le_of_int`, `abs_sub_dequantize_quantize_le`,
  `abs_half_sub_dequantize_quantize`, `exists_not_abs_sub_dequantize_quantize_zero_le`,
  `norm_sub_dequantizeState_quantizeState_le`, `dequantizeQuantizeLp`,
  `norm_sub_dequantizeQuantizeLp_le`, `bddAbove_range_abs_sub_dequantizeState`,
  `ciSup_abs_sub_dequantizeState_le`, `tendstoUniformly_dequantize_quantize`.
- Scalar 1D integer-transfer dynamics and conservation:
  `intUpdate`, `intSplitTransfer`, `intStep`, `periodicUpdate`, `periodicSplitTransfer`,
  `periodicStep`, `quantizedSplitTransfer`, `fqnmIntStep`, `fqnmPeriodicStep`,
  `dequantizeState_intUpdate_eq_conservativeUpdate`, `intStep_const`, `periodicStep_const`,
  `intStep_eq_of_eq_outside_Icc`, `iterate_intStep_eq_zero_outside_Icc`, `sum_periodicUpdate`,
  `sum_iterate_periodicStep`, `sum_iterate_fqnmPeriodicStep`, `sum_equiv_iterate_periodicStep`,
  `sum_Icc_intUpdate`, `sum_Icc_intUpdate_eq_iff`, `tsum_iterate_intStep`.
- Multidimensional faces, coupled systems, and Shu–Osher Euler witness:
  `IsAntisymmetricFaceTransfer`, `sum_internal_faces_eq_zero`, `faceSystemUpdate`,
  `sum_subdomain_faceSystemUpdate`, `closedFaceSystemStep`, `sum_iterate_closedFaceSystemStep`,
  `quantizedSystemSplitTransfer`, `systemPeriodicStep`, `multidimPeriodicStep`,
  `sum_iterate_systemPeriodicStep`, `sum_iterate_multidimPeriodicStep`,
  `euler1DConsFlux`, `euler1DSplitPlus`, `euler1DSplitMinus`, `euler1DFqnmPeriodicStep`,
  `euler1DSplitPlus_add_euler1DSplitMinus`, `euler1D_quantizedTransfer_energy_couples_momentum`,
  `shuOsherContinuumProfile`, `shuOsherInitialQuantized`, `sum_iterate_euler1DFqnmPeriodicStep`.

## Source correspondence

- Section II (lines 63–67, `\label{quantization_error}` lines 107–113): `quantize`, `dequantize`,
  `quantizeState`, `dequantizeState`, `abs_sub_dequantize_quantize_le`,
  `norm_sub_dequantizeState_quantizeState_le`, `norm_sub_dequantizeQuantizeLp_le`,
  `ciSup_abs_sub_dequantizeState_le`, `tendstoUniformly_dequantize_quantize`.
- Section II (`\label{eq:update}`,
  lines 69–105): `intUpdate`, `intSplitTransfer`, `intStep`, `periodicUpdate`,
  `periodicSplitTransfer`, `periodicStep`, `quantizedSplitTransfer`, `fqnmIntStep`,
  `fqnmPeriodicStep`, `sum_periodicUpdate`, `sum_iterate_periodicStep`,
  `sum_equiv_iterate_periodicStep`, `sum_Icc_intUpdate`, `tsum_iterate_intStep`.
- Section II (line 61), Section IV (line 159), and Appendix A (`\label{app:systems}`,
  lines 169–186): `IsAntisymmetricFaceTransfer`, `sum_internal_faces_eq_zero`, `faceSystemUpdate`,
  `quantizedSystemSplitTransfer`, `systemPeriodicStep`, `multidimPeriodicStep`, `euler1DConsFlux`,
  `euler1DSplitPlus`, `euler1DSplitMinus`, `shuOsherInitialQuantized`.

## Formalization Notes

None in the algebraic conservation, quantization error, or nonlinear system update mechanisms
formalized in this module. (For the continuum limit discussion as $\delta \to 0$, see
`Papers/arxiv_2604_26383/ContinuumLimit.lean` and `README.md#formalization-notes`.)
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2604_26383

/-! ### 1. State Quantization, Reconstruction, and Uniform Quantization Error -/

section Quantization

/-- Scalar state quantization at scale `δ`, mapping a continuum value `u : ℝ` to the nearest
integer `round (u / δ)` (breaking half-integer ties toward `+∞`). At `δ = 0`, division totalization
returns `0`. -/
noncomputable def quantize (δ u : ℝ) : ℤ :=
  round (u / δ)

/-- Scalar state reconstruction at scale `δ`, mapping an integer state `q : ℤ` to `δ * q : ℝ`. -/
def dequantize (δ : ℝ) (q : ℤ) : ℝ :=
  δ * (q : ℝ)

/-- Pointwise state quantization across an arbitrary index domain `ι`. -/
noncomputable def quantizeState {ι : Type*} (δ : ℝ) (u : ι → ℝ) : ι → ℤ :=
  fun i ↦ quantize δ (u i)

/-- Pointwise state reconstruction across an arbitrary index domain `ι`. -/
def dequantizeState {ι : Type*} (δ : ℝ) (q : ι → ℤ) : ι → ℝ :=
  fun i ↦ dequantize δ (q i)

theorem quantize_def (δ u : ℝ) : quantize δ u = round (u / δ) := rfl

theorem dequantize_def (δ : ℝ) (q : ℤ) : dequantize δ q = δ * (q : ℝ) := rfl

theorem quantizeState_def {ι : Type*} (δ : ℝ) (u : ι → ℝ) :
    quantizeState δ u = fun i ↦ quantize δ (u i) := rfl

theorem dequantizeState_def {ι : Type*} (δ : ℝ) (q : ι → ℤ) :
    dequantizeState δ q = fun i ↦ dequantize δ (q i) := rfl

@[simp, grind =]
theorem quantizeState_apply {ι : Type*} (δ : ℝ) (u : ι → ℝ) (i : ι) :
    quantizeState δ u i = quantize δ (u i) := rfl

@[simp, grind =]
theorem dequantizeState_apply {ι : Type*} (δ : ℝ) (q : ι → ℤ) (i : ι) :
    dequantizeState δ q i = dequantize δ (q i) := rfl

@[simp, grind =]
theorem quantize_zero (δ : ℝ) : quantize δ 0 = 0 := by
  rw [quantize_def, zero_div, round_zero]

@[simp, grind =]
theorem quantize_zero_scale (u : ℝ) : quantize 0 u = 0 := by
  rw [quantize_def, div_zero, round_zero]

@[simp, grind =]
theorem dequantize_zero (δ : ℝ) : dequantize δ 0 = 0 := by
  rw [dequantize_def, Int.cast_zero, mul_zero]

@[simp, grind =]
theorem dequantize_zero_scale (q : ℤ) : dequantize 0 q = 0 := by
  rw [dequantize_def, zero_mul]

/-- Reconstruction of unit integer charge equals the quantization scale `δ`. -/
theorem dequantize_one (δ : ℝ) : dequantize δ 1 = δ := by
  rw [dequantize_def, Int.cast_one, mul_one]

/-- Additivity of `dequantize δ` with respect to integer addition. -/
theorem dequantize_add (δ : ℝ) (q₁ q₂ : ℤ) :
    dequantize δ (q₁ + q₂) = dequantize δ q₁ + dequantize δ q₂ := by
  rw [dequantize_def, dequantize_def, dequantize_def, Int.cast_add, mul_add]

/-- Additivity of `dequantize δ` with respect to integer subtraction. -/
theorem dequantize_sub (δ : ℝ) (q₁ q₂ : ℤ) :
    dequantize δ (q₁ - q₂) = dequantize δ q₁ - dequantize δ q₂ := by
  rw [dequantize_def, dequantize_def, dequantize_def, Int.cast_sub, mul_sub]

/-- Oddness of `dequantize δ` with respect to integer negation. -/
theorem dequantize_neg (δ : ℝ) (q : ℤ) :
    dequantize δ (-q) = -dequantize δ q := by
  rw [dequantize_def, dequantize_def, Int.cast_neg, mul_neg]

/-- Absolute difference of reconstructed values scales integer distance by `|δ|`. -/
theorem abs_dequantize_sub (δ : ℝ) (q₁ q₂ : ℤ) :
    |dequantize δ q₁ - dequantize δ q₂| = |δ| * |(q₁ : ℝ) - (q₂ : ℝ)| := by
  rw [← dequantize_sub, dequantize_def, abs_mul, Int.cast_sub]

/-- Explicit floor representation `quantize δ u = ⌊u / δ + 1 / 2⌋`. -/
theorem quantize_eq_floor (δ u : ℝ) : quantize δ u = ⌊u / δ + 1 / 2⌋ := by
  rw [quantize_def, round_eq]

/-- Exact bridge between `quantize` and `NumericalAnalysis.FiniteVolume.cellIndex`. -/
theorem quantize_eq_cellIndex (δ u : ℝ) :
    quantize δ u = NumericalAnalysis.FiniteVolume.cellIndex δ u := by
  rw [quantize_eq_floor, NumericalAnalysis.FiniteVolume.cellIndex_def]

/-- Exact bridge to `FloatingPoint.uniformQuantize`: reconstructing the quantized state coincides
with mid-tread uniform scalar quantization. -/
theorem dequantize_quantize_eq_uniformQuantize (δ u : ℝ) :
    dequantize δ (quantize δ u) = FloatingPoint.uniformQuantize δ u := by
  rw [dequantize_def, quantize_eq_floor, FloatingPoint.uniformQuantize_apply]

/-- Quantization of zero state vector produces the zero integer vector. -/
theorem quantizeState_zero {ι : Type*} (δ : ℝ) : quantizeState δ (0 : ι → ℝ) = 0 := by
  ext i; simp

/-- Reconstruction of the zero integer state vector produces the zero real vector. -/
theorem dequantizeState_zero {ι : Type*} (δ : ℝ) : dequantizeState δ (0 : ι → ℤ) = 0 := by
  ext i; simp

/-- Zero quantization scale reconstructs every integer state vector to zero. -/
theorem dequantizeState_zero_scale {ι : Type*} (q : ι → ℤ) :
    dequantizeState 0 q = 0 := by
  ext i; simp

/-- Exact left-inverse recovery on lattice points for `0 < δ`: quantizing a reconstructed integer
state `dequantize δ q` returns `q`. -/
theorem quantize_dequantize {δ : ℝ} (hδ : 0 < δ) (q : ℤ) :
    quantize δ (dequantize δ q) = q := by
  rw [quantize_def, dequantize_def, mul_div_cancel_left₀ _ hδ.ne', round_intCast]

/-- Gridwise left-inverse recovery `quantizeState δ (dequantizeState δ q) = q` for `0 < δ`. -/
theorem quantizeState_dequantizeState {ι : Type*} {δ : ℝ} (hδ : 0 < δ) (q : ι → ℤ) :
    quantizeState δ (dequantizeState δ q) = q := by
  ext i; exact quantize_dequantize hδ (q i)

/-- `quantize δ` is monotone on `ℝ` for every nonnegative scale `0 ≤ δ`. -/
theorem monotone_quantize {δ : ℝ} (hδ : 0 ≤ δ) : Monotone (quantize δ) := by
  intro u v huv
  rw [quantize_eq_floor, quantize_eq_floor]
  exact Int.floor_mono (add_le_add_left (div_le_div_of_nonneg_right huv hδ) _)

/-- `dequantize δ` is monotone on `ℤ` for every nonnegative scale `0 ≤ δ`. -/
theorem monotone_dequantize {δ : ℝ} (hδ : 0 ≤ δ) : Monotone (dequantize δ) := by
  intro q₁ q₂ hq
  rw [dequantize_def, dequantize_def]
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hq) hδ

/-- Nearest-lattice optimality of `quantize δ u`: for `0 < δ`, no integer lattice point `δ * z` is
strictly closer to `u` than `dequantize δ (quantize δ u)`. -/
theorem abs_sub_dequantize_quantize_le_of_int {δ : ℝ} (hδ : 0 < δ) (u : ℝ) (z : ℤ) :
    |u - dequantize δ (quantize δ u)| ≤ |u - dequantize δ z| := by
  have h1 : u - dequantize δ (quantize δ u) = δ * (u / δ - (round (u / δ) : ℝ)) := by
    rw [dequantize_def, quantize_def]; field_simp [hδ.ne']
  have h2 : u - dequantize δ z = δ * (u / δ - (z : ℝ)) := by
    rw [dequantize_def]; field_simp [hδ.ne']
  rw [h1, h2, abs_mul, abs_mul, abs_of_pos hδ]
  exact mul_le_mul_of_nonneg_left (round_le (u / δ) z) hδ.le

/-- Signed quantization error interval for `0 < δ`:
`dequantize δ (quantize δ u) - u ∈ (-δ / 2, δ / 2]`. -/
theorem dequantize_quantize_sub_mem_Ioc {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    dequantize δ (quantize δ u) - u ∈ Set.Ioc (-(δ / 2)) (δ / 2) := by
  rw [dequantize_quantize_eq_uniformQuantize]
  exact FloatingPoint.uniformQuantize_sub_mem_Ioc hδ u

/-- Pointwise quantization error bound `|u - dequantize δ (quantize δ u)| ≤ δ / 2` for `0 < δ`. -/
theorem abs_sub_dequantize_quantize_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    |u - dequantize δ (quantize δ u)| ≤ δ / 2 := by
  rw [dequantize_quantize_eq_uniformQuantize]
  exact FloatingPoint.abs_sub_uniformQuantize_le hδ u

/-- Symmetric pointwise quantization error bound `|dequantize δ (quantize δ u) - u| ≤ δ / 2` for
`0 < δ`. -/
theorem abs_dequantize_quantize_sub_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    |dequantize δ (quantize δ u) - u| ≤ δ / 2 := by
  rw [abs_sub_comm]
  exact abs_sub_dequantize_quantize_le hδ u

/-- Value of `quantize δ` at the positive half-step midpoint `δ / 2` for `0 < δ`. -/
theorem quantize_half {δ : ℝ} (hδ : 0 < δ) : quantize δ (δ / 2) = 1 := by
  rw [quantize_def, show (δ / 2) / δ = (2⁻¹ : ℝ) by field_simp [hδ.ne'], round_two_inv]

/-- Sharpness of the `δ / 2` pointwise quantization error bound at `u = δ / 2` for `0 < δ`. -/
theorem abs_half_sub_dequantize_quantize {δ : ℝ} (hδ : 0 < δ) :
    |δ / 2 - dequantize δ (quantize δ (δ / 2))| = δ / 2 := by
  rw [dequantize_quantize_eq_uniformQuantize, abs_sub_comm]
  exact FloatingPoint.abs_uniformQuantize_sub_eq_half_step hδ

/-- Sharpness of the positivity guard `0 < δ`: at `δ = 0`, the `δ / 2` quantization bound fails. -/
theorem exists_not_abs_sub_dequantize_quantize_zero_le :
    ∃ u : ℝ, ¬ |u - dequantize 0 (quantize 0 u)| ≤ 0 / 2 :=
  ⟨1, by simp⟩

/-- Uniform `L^∞` quantization error bound in the finite-grid sup norm on `ι → ℝ` for `0 < δ`:
`‖u - dequantizeState δ (quantizeState δ u)‖ ≤ δ / 2`. -/
theorem norm_sub_dequantizeState_quantizeState_le {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    (u : ι → ℝ) :
    ‖u - dequantizeState δ (quantizeState δ u)‖ ≤ δ / 2 := by
  refine (pi_norm_le_iff_of_nonneg (half_pos hδ).le).mpr fun i ↦ ?_
  simpa [Real.norm_eq_abs] using abs_sub_dequantize_quantize_le hδ (u i)

/-- For any bounded real family `u` (`Memℓp u ∞`) and any real scale `δ`, the reconstructed
quantized family `dequantizeState δ (quantizeState δ u)` also belongs to `ℓ^∞` (`Memℓp _ ∞`). -/
theorem memℓp_infty_dequantizeState_quantizeState {ι : Type*} (δ : ℝ) {u : ι → ℝ}
    (hu : Memℓp u ∞) :
    Memℓp (dequantizeState δ (quantizeState δ u)) ∞ := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · rw [dequantizeState_zero_scale]
    exact zero_memℓp
  · have herr : Memℓp (fun i ↦ u i - dequantizeState δ (quantizeState δ u) i) ∞ := by
      refine memℓp_infty ⟨|δ| / 2, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, dequantizeState_apply, quantizeState_apply,
        show u i - dequantize δ (quantize δ (u i)) =
          δ * (u i / δ - (round (u i / δ) : ℝ)) by
          rw [dequantize_def, quantize_def]; field_simp [hδ],
        abs_mul]
      calc |δ| * |u i / δ - (round (u i / δ) : ℝ)|
          ≤ |δ| * (1 / 2) := mul_le_mul_of_nonneg_left (abs_sub_round (u i / δ)) (abs_nonneg δ)
        _ = |δ| / 2 := by ring
    have hdiff : dequantizeState δ (quantizeState δ u) =
        u + -(fun i ↦ u i - dequantizeState δ (quantizeState δ u) i) := by
      ext i; simp
    rw [hdiff]
    exact hu.add herr.neg

/-- Operator on the Banach sequence space `lp (fun _ : ι ↦ ℝ) ∞` mapping a bounded state `u` to its
reconstructed quantized state `dequantizeState δ (quantizeState δ u)`. -/
noncomputable def dequantizeQuantizeLp {ι : Type*} (δ : ℝ)
    (u : lp (fun _ : ι ↦ ℝ) ∞) : lp (fun _ : ι ↦ ℝ) ∞ :=
  ⟨dequantizeState δ (quantizeState δ u),
    memℓp_infty_dequantizeState_quantizeState δ (lp.memℓp u)⟩

theorem dequantizeQuantizeLp_def {ι : Type*} (δ : ℝ) (u : lp (fun _ : ι ↦ ℝ) ∞) :
    dequantizeQuantizeLp δ u =
      ⟨dequantizeState δ (quantizeState δ u),
        memℓp_infty_dequantizeState_quantizeState δ (lp.memℓp u)⟩ := rfl

@[simp, grind =]
theorem dequantizeQuantizeLp_apply {ι : Type*} (δ : ℝ) (u : lp (fun _ : ι ↦ ℝ) ∞) (i : ι) :
    dequantizeQuantizeLp δ u i = dequantize δ (quantize δ (u i)) := rfl

/-- Uniform `ℓ^∞` quantization error bound in `lp (fun _ : ι ↦ ℝ) ∞` for `0 < δ`:
`‖u - dequantizeQuantizeLp δ u‖ ≤ δ / 2`. -/
theorem norm_sub_dequantizeQuantizeLp_le {ι : Type*} {δ : ℝ} (hδ : 0 < δ)
    (u : lp (fun _ : ι ↦ ℝ) ∞) :
    ‖u - dequantizeQuantizeLp δ u‖ ≤ δ / 2 := by
  refine lp.norm_le_of_forall_le (half_pos hδ).le fun i ↦ ?_
  simpa [Real.norm_eq_abs] using abs_sub_dequantize_quantize_le hδ (u i)

/-- Pointwise quantization errors across any index domain `ι` (even for unbounded `u : ι → ℝ`) are
bounded above by `δ / 2` whenever `0 < δ`. -/
theorem bddAbove_range_abs_sub_dequantizeState {ι : Type*} {δ : ℝ} (hδ : 0 < δ) (u : ι → ℝ) :
    BddAbove (Set.range fun i : ι ↦ |u i - dequantizeState δ (quantizeState δ u) i|) := by
  refine ⟨δ / 2, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact abs_sub_dequantize_quantize_le hδ (u i)

/-- Uniform `ciSup` quantization error bound over any nonempty index domain `ι` (without boundedness
or finiteness hypotheses on `u : ι → ℝ`) for `0 < δ`. -/
theorem ciSup_abs_sub_dequantizeState_le {ι : Type*} [Nonempty ι] {δ : ℝ} (hδ : 0 < δ)
    (u : ι → ℝ) :
    (⨆ i : ι, |u i - dequantizeState δ (quantizeState δ u) i|) ≤ δ / 2 :=
  ciSup_le fun i ↦ abs_sub_dequantize_quantize_le hδ (u i)

/-- As the quantization scale `δ → 0⁺`, the reconstructed quantized state converges uniformly across
every index domain `ι` to the continuum state `u : ι → ℝ`. -/
theorem tendstoUniformly_dequantize_quantize {ι : Type*} (u : ι → ℝ) :
    TendstoUniformly (fun δ (i : ι) ↦ dequantizeState δ (quantizeState δ u) i) u
      (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [mem_nhdsWithin.mpr
    ⟨Set.Iio ε, isOpen_Iio, Set.mem_Iio.mpr hε, fun δ hδ ↦ hδ⟩] with δ hδ i
  have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ.2
  have hδε : δ < ε := Set.mem_Iio.mp hδ.1
  rw [Real.dist_eq, dequantizeState_apply]
  exact (abs_sub_dequantize_quantize_le hδ0 (u i)).trans_lt (by linarith)

end Quantization

/-! ### 2. Scalar 1D Conservative Integer-Transfer Operator & Drift-Free Conservation -/

section ScalarIntegerTransfer

/-- Primitive 1D conservative integer update `q_i^{n+1} = q_i^n - (F_{i+1/2} - F_{i-1/2})` on `ℤ`,
where `F i` denotes the integer transfer across interface `i + 1/2`. -/
def intUpdate (F q : ℤ → ℤ) (i : ℤ) : ℤ :=
  q i - (F i - F (i - 1))

/-- Two-point split integer interface transfer `F_{i+1/2} = φ^+(q_i) + φ^-(q_{i+1})` on `ℤ`. -/
def intSplitTransfer (φPlus φMinus : ℤ → ℤ) (q : ℤ → ℤ) (i : ℤ) : ℤ :=
  φPlus (q i) + φMinus (q (i + 1))

/-- Single time-step operator on `ℤ` induced by integer split-transfer maps `φPlus` and `φMinus`. -/
def intStep (φPlus φMinus : ℤ → ℤ) (q : ℤ → ℤ) : ℤ → ℤ :=
  intUpdate (intSplitTransfer φPlus φMinus q) q

/-- Primitive 1D conservative integer update on the periodic grid `ZMod N`. -/
def periodicUpdate {N : ℕ} (F q : ZMod N → ℤ) (i : ZMod N) : ℤ :=
  q i - (F i - F (i - 1))

/-- Two-point split integer interface transfer on the periodic grid `ZMod N`. -/
def periodicSplitTransfer {N : ℕ} (φPlus φMinus : ℤ → ℤ) (q : ZMod N → ℤ) (i : ZMod N) : ℤ :=
  φPlus (q i) + φMinus (q (i + 1))

/-- Single time-step operator on the periodic grid `ZMod N` induced by `φPlus` and `φMinus`. -/
def periodicStep {N : ℕ} (φPlus φMinus : ℤ → ℤ) (q : ZMod N → ℤ) : ZMod N → ℤ :=
  periodicUpdate (periodicSplitTransfer φPlus φMinus q) q

/-- Quantized split-flux transfer `round ((dt / dx) * (fSplit (δ * q) / δ))` associated with a
continuum split flux `fSplit : ℝ → ℝ`. -/
noncomputable def quantizedSplitTransfer (dt dx δ : ℝ) (fSplit : ℝ → ℝ) (q : ℤ) : ℤ :=
  round ((dt / dx) * (fSplit (δ * (q : ℝ)) / δ))

/-- Full 1D quantized conservative update step on `ℤ` induced by continuum split fluxes
`fPlus` and `fMinus`. -/
noncomputable def fqnmIntStep (dt dx δ : ℝ) (fPlus fMinus : ℝ → ℝ) (q : ℤ → ℤ) : ℤ → ℤ :=
  intStep (quantizedSplitTransfer dt dx δ fPlus) (quantizedSplitTransfer dt dx δ fMinus) q

/-- Full 1D quantized conservative update step on the periodic grid `ZMod N` induced by continuum
split fluxes `fPlus` and `fMinus`. -/
noncomputable def fqnmPeriodicStep {N : ℕ} (dt dx δ : ℝ) (fPlus fMinus : ℝ → ℝ)
    (q : ZMod N → ℤ) : ZMod N → ℤ :=
  periodicStep (quantizedSplitTransfer dt dx δ fPlus) (quantizedSplitTransfer dt dx δ fMinus) q

theorem intUpdate_def (F q : ℤ → ℤ) (i : ℤ) :
    intUpdate F q i = q i - (F i - F (i - 1)) := rfl

@[grind =]
theorem intUpdate_apply (F q : ℤ → ℤ) (i : ℤ) :
    intUpdate F q i = q i - (F i - F (i - 1)) := rfl

@[simp]
theorem intUpdate_const_flux (c : ℤ) (q : ℤ → ℤ) (i : ℤ) :
    intUpdate (fun _ ↦ c) q i = q i := by
  simp [intUpdate_def]

theorem intSplitTransfer_def (φPlus φMinus q : ℤ → ℤ) (i : ℤ) :
    intSplitTransfer φPlus φMinus q i = φPlus (q i) + φMinus (q (i + 1)) := rfl

@[simp, grind =]
theorem intSplitTransfer_apply (φPlus φMinus q : ℤ → ℤ) (i : ℤ) :
    intSplitTransfer φPlus φMinus q i = φPlus (q i) + φMinus (q (i + 1)) := rfl

theorem intStep_def (φPlus φMinus q : ℤ → ℤ) :
    intStep φPlus φMinus q = intUpdate (intSplitTransfer φPlus φMinus q) q := rfl

@[simp, grind =]
theorem intStep_apply (φPlus φMinus q : ℤ → ℤ) (i : ℤ) :
    intStep φPlus φMinus q i =
      q i - (φPlus (q i) + φMinus (q (i + 1)) - (φPlus (q (i - 1)) + φMinus (q i))) := by
  rw [intStep_def, intUpdate_def, intSplitTransfer_def, intSplitTransfer_def, sub_add_cancel]

/-- Rearranged three-point stencil form isolating the dependence on `q (i - 1)`, `q i`, and
`q (i + 1)`. -/
theorem intStep_eq_stencil (φPlus φMinus q : ℤ → ℤ) (i : ℤ) :
    intStep φPlus φMinus q i =
      (q i - φPlus (q i) + φMinus (q i)) + φPlus (q (i - 1)) - φMinus (q (i + 1)) := by
  rw [intStep_apply]; omega

theorem periodicUpdate_def {N : ℕ} (F q : ZMod N → ℤ) (i : ZMod N) :
    periodicUpdate F q i = q i - (F i - F (i - 1)) := rfl

@[grind =]
theorem periodicUpdate_apply {N : ℕ} (F q : ZMod N → ℤ) (i : ZMod N) :
    periodicUpdate F q i = q i - (F i - F (i - 1)) := rfl

@[simp]
theorem periodicUpdate_const_flux {N : ℕ} (c : ℤ) (q : ZMod N → ℤ) (i : ZMod N) :
    periodicUpdate (fun _ ↦ c) q i = q i := by
  simp [periodicUpdate_def]

theorem periodicSplitTransfer_def {N : ℕ} (φPlus φMinus : ℤ → ℤ) (q : ZMod N → ℤ) (i : ZMod N) :
    periodicSplitTransfer φPlus φMinus q i = φPlus (q i) + φMinus (q (i + 1)) := rfl

@[simp, grind =]
theorem periodicSplitTransfer_apply {N : ℕ} (φPlus φMinus : ℤ → ℤ) (q : ZMod N → ℤ) (i : ZMod N) :
    periodicSplitTransfer φPlus φMinus q i = φPlus (q i) + φMinus (q (i + 1)) := rfl

theorem periodicStep_def {N : ℕ} (φPlus φMinus : ℤ → ℤ) (q : ZMod N → ℤ) :
    periodicStep φPlus φMinus q =
      periodicUpdate (periodicSplitTransfer φPlus φMinus q) q := rfl

@[simp, grind =]
theorem periodicStep_apply {N : ℕ} (φPlus φMinus : ℤ → ℤ) (q : ZMod N → ℤ) (i : ZMod N) :
    periodicStep φPlus φMinus q i =
      q i - (φPlus (q i) + φMinus (q (i + 1)) - (φPlus (q (i - 1)) + φMinus (q i))) := by
  rw [periodicStep_def, periodicUpdate_def, periodicSplitTransfer_def, periodicSplitTransfer_def,
    sub_add_cancel]

/-- Rearranged three-point stencil form of `periodicStep` on `ZMod N`. -/
theorem periodicStep_eq_stencil {N : ℕ} (φPlus φMinus : ℤ → ℤ) (q : ZMod N → ℤ) (i : ZMod N) :
    periodicStep φPlus φMinus q i =
      (q i - φPlus (q i) + φMinus (q i)) + φPlus (q (i - 1)) - φMinus (q (i + 1)) := by
  rw [periodicStep_apply]; omega

/-- Periodic lift equivariance: pulling back a `ZMod N` profile along `Int.cast : ℤ → ZMod N`
intertwines `intStep` on `ℤ` with `periodicStep` on `ZMod N`. -/
theorem intStep_comp_intCast {N : ℕ} (φPlus φMinus : ℤ → ℤ) (q : ZMod N → ℤ) (i : ℤ) :
    intStep φPlus φMinus (fun j : ℤ ↦ q (j : ZMod N)) i =
      periodicStep φPlus φMinus q (i : ZMod N) := by
  simp [intStep_apply, periodicStep_apply, Int.cast_add, Int.cast_sub, Int.cast_one]

/-- Iterated periodic lift equivariance between `(intStep φPlus φMinus)^[n]` on `ℤ` and
`(periodicStep φPlus φMinus)^[n]` on `ZMod N`. -/
theorem iterate_intStep_comp_intCast {N : ℕ} (φPlus φMinus : ℤ → ℤ) (n : ℕ) (q : ZMod N → ℤ)
    (i : ℤ) :
    (intStep φPlus φMinus)^[n] (fun j : ℤ ↦ q (j : ZMod N)) i =
      (periodicStep φPlus φMinus)^[n] q (i : ZMod N) := by
  induction n generalizing q i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : intStep φPlus φMinus (fun j : ℤ ↦ q (j : ZMod N)) =
        fun j : ℤ ↦ periodicStep φPlus φMinus q (j : ZMod N) :=
      funext (intStep_comp_intCast φPlus φMinus q)
    rw [hstep, ih]

theorem quantizedSplitTransfer_def (dt dx δ : ℝ) (fSplit : ℝ → ℝ) (q : ℤ) :
    quantizedSplitTransfer dt dx δ fSplit q =
      round ((dt / dx) * (fSplit (δ * (q : ℝ)) / δ)) := rfl

/-- Expression of `quantizedSplitTransfer` directly in terms of `quantize` and `dequantize`. -/
theorem quantizedSplitTransfer_eq_quantize (dt dx δ : ℝ) (fSplit : ℝ → ℝ) (q : ℤ) :
    quantizedSplitTransfer dt dx δ fSplit q =
      quantize δ ((dt / dx) * fSplit (dequantize δ q)) := by
  rw [quantizedSplitTransfer_def, quantize_def, dequantize_def, mul_div_assoc]

/-- Reconstructing `quantizedSplitTransfer` approximates `(dt / dx) * fSplit (dequantize δ q)`
within `δ / 2` for `0 < δ`. -/
theorem abs_dequantize_quantizedSplitTransfer_sub_le {dt dx δ : ℝ} (hδ : 0 < δ)
    (fSplit : ℝ → ℝ) (q : ℤ) :
    |dequantize δ (quantizedSplitTransfer dt dx δ fSplit q) -
        (dt / dx) * fSplit (dequantize δ q)| ≤ δ / 2 := by
  rw [quantizedSplitTransfer_eq_quantize]
  exact abs_dequantize_quantize_sub_le hδ _

theorem fqnmIntStep_def (dt dx δ : ℝ) (fPlus fMinus : ℝ → ℝ) (q : ℤ → ℤ) :
    fqnmIntStep dt dx δ fPlus fMinus q =
      intStep (quantizedSplitTransfer dt dx δ fPlus)
        (quantizedSplitTransfer dt dx δ fMinus) q := rfl

@[simp, grind =]
theorem fqnmIntStep_apply (dt dx δ : ℝ) (fPlus fMinus : ℝ → ℝ) (q : ℤ → ℤ) (i : ℤ) :
    fqnmIntStep dt dx δ fPlus fMinus q i =
      intStep (quantizedSplitTransfer dt dx δ fPlus)
        (quantizedSplitTransfer dt dx δ fMinus) q i := rfl

theorem fqnmPeriodicStep_def {N : ℕ} (dt dx δ : ℝ) (fPlus fMinus : ℝ → ℝ) (q : ZMod N → ℤ) :
    fqnmPeriodicStep dt dx δ fPlus fMinus q =
      periodicStep (quantizedSplitTransfer dt dx δ fPlus)
        (quantizedSplitTransfer dt dx δ fMinus) q := rfl

@[simp, grind =]
theorem fqnmPeriodicStep_apply {N : ℕ} (dt dx δ : ℝ) (fPlus fMinus : ℝ → ℝ) (q : ZMod N → ℤ)
    (i : ZMod N) :
    fqnmPeriodicStep dt dx δ fPlus fMinus q i =
      periodicStep (quantizedSplitTransfer dt dx δ fPlus)
        (quantizedSplitTransfer dt dx δ fMinus) q i := rfl

/-- Exact bridge between reconstructed `intUpdate` and
`NumericalAnalysis.FiniteVolume.conservativeUpdate` when `dt ≠ 0` and `dx ≠ 0`. -/
theorem dequantizeState_intUpdate_eq_conservativeUpdate {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (δ : ℝ) (F q : ℤ → ℤ) (i : ℤ) :
    dequantizeState δ (intUpdate F q) i =
      NumericalAnalysis.FiniteVolume.conservativeUpdate dt dx (dequantizeState δ q)
        (fun j ↦ (dx / dt) * dequantize δ (F j)) i := by
  rw [dequantizeState_apply, intUpdate_def,
    NumericalAnalysis.FiniteVolume.conservativeUpdate_def, dequantizeState_apply,
    dequantize_sub, dequantize_sub, smul_eq_mul]
  field_simp [hdt, hdx]

/-- Three-point stencil locality of `intStep`: agreement at `i - 1`, `i`, and `i + 1` implies
equality of the updated value at cell `i`. -/
theorem intStep_congr {φPlus φMinus q₁ q₂ : ℤ → ℤ} {i : ℤ}
    (hm : q₁ (i - 1) = q₂ (i - 1)) (h0 : q₁ i = q₂ i) (hp : q₁ (i + 1) = q₂ (i + 1)) :
    intStep φPlus φMinus q₁ i = intStep φPlus φMinus q₂ i := by
  rw [intStep_apply, intStep_apply, hm, h0, hp]

/-- Every spatially constant integer state `fun _ ↦ c` is an exact fixed point of `intStep` for
arbitrary `φPlus, φMinus : ℤ → ℤ` (with no consistency hypothesis on `φPlus` or `φMinus`). -/
theorem intStep_const (φPlus φMinus : ℤ → ℤ) (c : ℤ) :
    intStep φPlus φMinus (fun _ ↦ c) = fun _ ↦ c := by
  ext i; rw [intStep_apply]; omega

/-- Multi-step constant-state preservation on `ℤ`. -/
theorem iterate_intStep_const (φPlus φMinus : ℤ → ℤ) (n : ℕ) (c : ℤ) :
    (intStep φPlus φMinus)^[n] (fun _ ↦ c) = fun _ ↦ c :=
  Function.iterate_fixed (intStep_const φPlus φMinus c) n

/-- Every spatially constant integer state `fun _ ↦ c` is an exact fixed point of `periodicStep`
on `ZMod N` for arbitrary `φPlus, φMinus : ℤ → ℤ`. -/
theorem periodicStep_const {N : ℕ} (φPlus φMinus : ℤ → ℤ) (c : ℤ) :
    periodicStep φPlus φMinus (fun _ : ZMod N ↦ c) = fun _ ↦ c := by
  ext i; rw [periodicStep_apply]; omega

/-- Multi-step constant-state preservation on `ZMod N`. -/
theorem iterate_periodicStep_const {N : ℕ} (φPlus φMinus : ℤ → ℤ) (n : ℕ) (c : ℤ) :
    (periodicStep φPlus φMinus)^[n] (fun _ : ZMod N ↦ c) = fun _ ↦ c :=
  Function.iterate_fixed (periodicStep_const φPlus φMinus c) n

/-- Finite speed of propagation on `ℤ` (single step): if `q₁` and `q₂` agree outside
`Finset.Icc a b`, then `intStep φPlus φMinus q₁` and `intStep φPlus φMinus q₂` agree outside
`Finset.Icc (a - 1) (b + 1)`. -/
theorem intStep_eq_of_eq_outside_Icc (φPlus φMinus : ℤ → ℤ) {q₁ q₂ : ℤ → ℤ} {a b : ℤ}
    (hq : ∀ j ∉ Finset.Icc a b, q₁ j = q₂ j) :
    ∀ j ∉ Finset.Icc (a - 1) (b + 1),
      intStep φPlus φMinus q₁ j = intStep φPlus φMinus q₂ j := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  refine intStep_congr (hq (j - 1) ?_) (hq j ?_) (hq (j + 1) ?_) <;>
    (rw [Finset.mem_Icc]; omega)

/-- Finite speed of propagation on `ℤ` (`n` steps): if `q₁` and `q₂` agree outside
`Finset.Icc a b`, then their `n`-step iterates agree outside `Finset.Icc (a - n) (b + n)`. -/
theorem iterate_intStep_eq_of_eq_outside_Icc (φPlus φMinus : ℤ → ℤ) (n : ℕ) {q₁ q₂ : ℤ → ℤ}
    {a b : ℤ} (hq : ∀ j ∉ Finset.Icc a b, q₁ j = q₂ j) :
    ∀ j ∉ Finset.Icc (a - (n : ℤ)) (b + (n : ℤ)),
      (intStep φPlus φMinus)^[n] q₁ j = (intStep φPlus φMinus)^[n] q₂ j := by
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    intro j hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hj' : j ∉ Finset.Icc (a - (n : ℤ) - 1) (b + (n : ℤ) + 1) := by
      rw [Finset.mem_Icc] at hj ⊢; omega
    exact intStep_eq_of_eq_outside_Icc φPlus φMinus ih j hj'

/-- Finite speed of support propagation on `ℤ`: if `q` vanishes outside `Finset.Icc a b`, then
`(intStep φPlus φMinus)^[n] q` vanishes outside `Finset.Icc (a - n) (b + n)` for all `n : ℕ`,
with zero hypotheses on `φPlus 0` or `φMinus 0`. -/
theorem iterate_intStep_eq_zero_outside_Icc (φPlus φMinus : ℤ → ℤ) (n : ℕ) {q : ℤ → ℤ}
    {a b : ℤ} (hq : ∀ j ∉ Finset.Icc a b, q j = 0) :
    ∀ j ∉ Finset.Icc (a - (n : ℤ)) (b + (n : ℤ)),
      (intStep φPlus φMinus)^[n] q j = 0 := by
  intro j hj
  have h0 := iterate_intStep_eq_of_eq_outside_Icc φPlus φMinus n (q₂ := fun _ ↦ 0) hq j hj
  rwa [iterate_intStep_const] at h0

/-- Exact single-step integer conservation on the periodic grid `ZMod N` (`[NeZero N]`):
`∑ i : ZMod N, periodicUpdate F q i = ∑ i : ZMod N, q i`. -/
theorem sum_periodicUpdate {N : ℕ} [NeZero N] (F q : ZMod N → ℤ) :
    ∑ i : ZMod N, periodicUpdate F q i = ∑ i : ZMod N, q i := by
  have hshift : ∑ i : ZMod N, F (i - 1) = ∑ i : ZMod N, F i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) F
  simp_rw [periodicUpdate_def]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hshift, sub_self, sub_zero]

/-- Exact single-step integer conservation for `periodicStep` on `ZMod N`. -/
theorem sum_periodicStep {N : ℕ} [NeZero N] (φPlus φMinus : ℤ → ℤ) (q : ZMod N → ℤ) :
    ∑ i : ZMod N, periodicStep φPlus φMinus q i = ∑ i : ZMod N, q i :=
  sum_periodicUpdate (periodicSplitTransfer φPlus φMinus q) q

/-- Exact drift-free `n`-step integer conservation on `ZMod N` for all `n : ℕ`. -/
theorem sum_iterate_periodicStep {N : ℕ} [NeZero N] (φPlus φMinus : ℤ → ℤ) (n : ℕ)
    (q : ZMod N → ℤ) :
    ∑ i : ZMod N, (periodicStep φPlus φMinus)^[n] q i = ∑ i : ZMod N, q i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', sum_periodicStep, ih]

/-- Exact drift-free `n`-step integer conservation for the quantized split-flux evolution
`fqnmPeriodicStep` on `ZMod N` for arbitrary `dt, dx, δ : ℝ` and `fPlus, fMinus : ℝ → ℝ`. -/
theorem sum_iterate_fqnmPeriodicStep {N : ℕ} [NeZero N] (dt dx δ : ℝ) (fPlus fMinus : ℝ → ℝ)
    (n : ℕ) (q : ZMod N → ℤ) :
    ∑ i : ZMod N, (fqnmPeriodicStep dt dx δ fPlus fMinus)^[n] q i = ∑ i : ZMod N, q i :=
  sum_iterate_periodicStep _ _ n q

/-- Summation-order invariance of multi-step integer conservation across any finite index
equivalence `e : α ≃ ZMod N`. -/
theorem sum_equiv_iterate_periodicStep {N : ℕ} [NeZero N] {α : Type*} [Fintype α]
    (e : α ≃ ZMod N) (φPlus φMinus : ℤ → ℤ) (n : ℕ) (q : ZMod N → ℤ) :
    ∑ a : α, (periodicStep φPlus φMinus)^[n] q (e a) = ∑ i : ZMod N, q i :=
  (Equiv.sum_comp e ((periodicStep φPlus φMinus)^[n] q)).trans
    (sum_iterate_periodicStep φPlus φMinus n q)

/-- Permutation invariance of multi-step integer mass on `ZMod N`. -/
theorem sum_perm_iterate_periodicStep {N : ℕ} [NeZero N] (σ : Equiv.Perm (ZMod N))
    (φPlus φMinus : ℤ → ℤ) (n : ℕ) (q : ZMod N → ℤ) :
    ∑ i : ZMod N, (periodicStep φPlus φMinus)^[n] q (σ i) = ∑ i : ZMod N, q i :=
  sum_equiv_iterate_periodicStep σ φPlus φMinus n q

/-- Reconstructed total continuum mass `∑ i, dequantizeState δ ((periodicStep ...)^[n] q) i` is
strictly independent of the step count `n`, eliminating cumulative drift. -/
theorem sum_dequantizeState_iterate_periodicStep {N : ℕ} [NeZero N] (δ : ℝ)
    (φPlus φMinus : ℤ → ℤ) (n : ℕ) (q : ZMod N → ℤ) :
    ∑ i : ZMod N, dequantizeState δ ((periodicStep φPlus φMinus)^[n] q) i =
      δ * ((∑ i : ZMod N, q i : ℤ) : ℝ) := by
  simp_rw [dequantizeState_apply, dequantize_def, ← Finset.mul_sum, ← Int.cast_sum,
    sum_iterate_periodicStep]

/-- Exact finite-interval integer balance on `Finset.Icc a b` (`a ≤ b`):
`∑ i ∈ Finset.Icc a b, intUpdate F q i = (∑ i ∈ Finset.Icc a b, q i) - (F b - F (a - 1))`. -/
theorem sum_Icc_intUpdate (F q : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, intUpdate F q i =
      (∑ i ∈ Finset.Icc a b, q i) - (F b - F (a - 1)) := by
  simp_rw [intUpdate_def]
  rw [Finset.sum_sub_distrib, NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int F hab]

/-- Exact characterization of finite-interval integer conservation on `Finset.Icc a b` (`a ≤ b`):
total integer mass in `[a, b]` is preserved if and only if the outgoing right interface transfer
`F b` equals the incoming left interface transfer `F (a - 1)`. -/
theorem sum_Icc_intUpdate_eq_iff (F q : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, intUpdate F q i = ∑ i ∈ Finset.Icc a b, q i ↔ F b = F (a - 1) := by
  rw [sum_Icc_intUpdate F q hab]
  omega

/-- For a compactly supported integer state `q : ℤ → ℤ` vanishing outside `Finset.Icc a b`
(`a ≤ b`), the `n`-step evolution `(intStep φPlus φMinus)^[n] q` has exact integer sum equal to
`∑ i ∈ Finset.Icc a b, q i` (with no assumption on `φPlus 0` or `φMinus 0`). -/
theorem hasSum_iterate_intStep_of_support_Icc (φPlus φMinus : ℤ → ℤ) (n : ℕ) {q : ℤ → ℤ}
    {a b : ℤ} (hab : a ≤ b) (hq : ∀ j ∉ Finset.Icc a b, q j = 0) :
    HasSum ((intStep φPlus φMinus)^[n] q) (∑ i ∈ Finset.Icc a b, q i) := by
  let A : ℤ := a - (n : ℤ) - 1
  let B : ℤ := b + (n : ℤ) + 1
  have hAB : A ≤ B := by omega
  have hsub0 : Finset.Icc a b ⊆ Finset.Icc A B := by
    intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  have hvanish : ∀ m ≤ n, ∀ j ∉ Finset.Icc (a - (m : ℤ)) (b + (m : ℤ)),
      (intStep φPlus φMinus)^[m] q j = 0 :=
    fun m _ ↦ iterate_intStep_eq_zero_outside_Icc φPlus φMinus m hq
  have hsum_eq : ∀ m ≤ n,
      ∑ i ∈ Finset.Icc A B, (intStep φPlus φMinus)^[m] q i =
        ∑ i ∈ Finset.Icc A B, q i := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      have hm_le : m ≤ n := Nat.le_of_succ_le hm
      let qm := (intStep φPlus φMinus)^[m] q
      have hqmB : qm B = 0 := hvanish m hm_le B (by rw [Finset.mem_Icc]; omega)
      have hqmB1 : qm (B + 1) = 0 := hvanish m hm_le (B + 1) (by rw [Finset.mem_Icc]; omega)
      have hqmA1 : qm (A - 1) = 0 := hvanish m hm_le (A - 1) (by rw [Finset.mem_Icc]; omega)
      have hqmA : qm A = 0 := hvanish m hm_le A (by rw [Finset.mem_Icc]; omega)
      have hflux : intSplitTransfer φPlus φMinus qm B =
          intSplitTransfer φPlus φMinus qm (A - 1) := by
        rw [intSplitTransfer_apply, intSplitTransfer_apply,
          show A - 1 + 1 = A by omega, hqmB, hqmB1, hqmA1, hqmA]
      rw [Function.iterate_succ_apply', intStep_def,
        (sum_Icc_intUpdate_eq_iff _ qm hAB).mpr hflux, ihm hm_le]
  have houtAB : ∀ j ∉ Finset.Icc A B, (intStep φPlus φMinus)^[n] q j = 0 := by
    intro j hj
    exact hvanish n le_rfl j fun hmem ↦ hj (by rw [Finset.mem_Icc] at hmem ⊢; omega)
  have hbaseAB : ∑ i ∈ Finset.Icc a b, q i = ∑ i ∈ Finset.Icc A B, q i :=
    Finset.sum_subset hsub0 fun j _ hj ↦ hq j hj
  rw [hbaseAB, ← hsum_eq n le_rfl]
  exact hasSum_sum_of_ne_finset_zero fun j hj ↦ houtAB j hj

/-- Global `ℤ` `tsum` conservation for compactly supported integer states: if `q` vanishes outside
some finite interval `Finset.Icc a b` (`a ≤ b`), then `∑' i : ℤ, (intStep φPlus φMinus)^[n] q i =
∑' i : ℤ, q i` for all `n : ℕ` without any assumption on `φPlus` or `φMinus`. -/
theorem tsum_iterate_intStep (φPlus φMinus : ℤ → ℤ) (n : ℕ) {q : ℤ → ℤ}
    (hq : ∃ a b : ℤ, a ≤ b ∧ ∀ j ∉ Finset.Icc a b, q j = 0) :
    ∑' i : ℤ, (intStep φPlus φMinus)^[n] q i = ∑' i : ℤ, q i := by
  rcases hq with ⟨a, b, hab, hqab⟩
  have hn := hasSum_iterate_intStep_of_support_Icc φPlus φMinus n hab hqab
  have h0 := hasSum_iterate_intStep_of_support_Icc φPlus φMinus 0 hab hqab
  rw [hn.tsum_eq, ← h0.tsum_eq]
  rfl

/-- Global `ℤ` `tsum` conservation specialized to `fqnmIntStep` on compactly supported states. -/
theorem tsum_iterate_fqnmIntStep (dt dx δ : ℝ) (fPlus fMinus : ℝ → ℝ) (n : ℕ) {q : ℤ → ℤ}
    (hq : ∃ a b : ℤ, a ≤ b ∧ ∀ j ∉ Finset.Icc a b, q j = 0) :
    ∑' i : ℤ, (fqnmIntStep dt dx δ fPlus fMinus)^[n] q i = ∑' i : ℤ, q i :=
  tsum_iterate_intStep _ _ n hq

end ScalarIntegerTransfer

/-! ### 3. Multidimensional Oriented-Face & Coupled Nonlinear Vector-System Extensions -/

section MultidimAndSystems

/-- Antisymmetric oriented-face vector integer transfer `J : Cell → Cell → κ → ℤ`, requiring
`J u v = -J v u` across every oriented cell pair `(u, v)`. -/
def IsAntisymmetricFaceTransfer {Cell κ : Type*} (J : Cell → Cell → κ → ℤ) : Prop :=
  ∀ u v, J u v = -J v u

theorem isAntisymmetricFaceTransfer_def {Cell κ : Type*} (J : Cell → Cell → κ → ℤ) :
    IsAntisymmetricFaceTransfer J = ∀ u v, J u v = -J v u := rfl

@[simp, grind =]
theorem isAntisymmetricFaceTransfer_iff {Cell κ : Type*} (J : Cell → Cell → κ → ℤ) :
    IsAntisymmetricFaceTransfer J ↔ ∀ u v, J u v = -J v u := Iff.rfl

/-- Pointwise component antisymmetry `J u v k = -J v u k`. -/
theorem IsAntisymmetricFaceTransfer.apply {Cell κ : Type*} {J : Cell → Cell → κ → ℤ}
    (hJ : IsAntisymmetricFaceTransfer J) (u v : Cell) (k : κ) :
    J u v k = -J v u k :=
  congr_fun (hJ u v) k

/-- Self-interaction across a cell's own face `(u, u)` vanishes identically in `ℤ`. -/
theorem IsAntisymmetricFaceTransfer.diag_eq_zero {Cell κ : Type*} {J : Cell → Cell → κ → ℤ}
    (hJ : IsAntisymmetricFaceTransfer J) (u : Cell) (k : κ) :
    J u u k = 0 := by
  have h := hJ.apply u u k
  omega

/-- Exact pairwise cancellation of internal oriented-face transfers over any finite cell region
`Ω : Finset Cell` and every conserved component `k : κ`. -/
theorem sum_internal_faces_eq_zero {Cell κ : Type*} {J : Cell → Cell → κ → ℤ}
    (hJ : IsAntisymmetricFaceTransfer J) (Ω : Finset Cell) (k : κ) :
    ∑ u ∈ Ω, ∑ v ∈ Ω, J u v k = 0 := by
  have hswap : ∑ u ∈ Ω, ∑ v ∈ Ω, J u v k = -(∑ u ∈ Ω, ∑ v ∈ Ω, J u v k) := by
    calc ∑ u ∈ Ω, ∑ v ∈ Ω, J u v k
        = ∑ v ∈ Ω, ∑ u ∈ Ω, J u v k := Finset.sum_comm
      _ = ∑ v ∈ Ω, ∑ u ∈ Ω, -J v u k :=
          Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ hJ.apply u v k
      _ = -(∑ v ∈ Ω, ∑ u ∈ Ω, J v u k) := by simp [Finset.sum_neg_distrib]
  omega

/-- General cell-complex vector conservative update subtracting net outgoing integer face transfers
over an ambient cell set `B : Finset Cell`. -/
def faceSystemUpdate {Cell κ : Type*} (B : Finset Cell) (J : Cell → Cell → κ → ℤ)
    (q : Cell → κ → ℤ) (u : Cell) : κ → ℤ :=
  q u - ∑ v ∈ B, J u v

theorem faceSystemUpdate_def {Cell κ : Type*} (B : Finset Cell) (J : Cell → Cell → κ → ℤ)
    (q : Cell → κ → ℤ) (u : Cell) :
    faceSystemUpdate B J q u = q u - ∑ v ∈ B, J u v := rfl

@[simp, grind =]
theorem faceSystemUpdate_apply {Cell κ : Type*} (B : Finset Cell) (J : Cell → Cell → κ → ℤ)
    (q : Cell → κ → ℤ) (u : Cell) (k : κ) :
    faceSystemUpdate B J q u k = q u k - ∑ v ∈ B, J u v k := by
  rw [faceSystemUpdate_def, Pi.sub_apply, Finset.sum_apply]

/-- General subdomain conservation law on an arbitrary cell complex: for any `Ω ⊆ B` and
antisymmetric face transfer `J`, internal faces cancel pairwise so the change of component `k` in
`Ω` equals minus the net outgoing boundary transfer from `Ω` to `B \ Ω`. -/
theorem sum_subdomain_faceSystemUpdate {Cell κ : Type*} [DecidableEq Cell]
    {B Ω : Finset Cell} (hΩ : Ω ⊆ B) {J : Cell → Cell → κ → ℤ}
    (hJ : IsAntisymmetricFaceTransfer J) (q : Cell → κ → ℤ) (k : κ) :
    ∑ u ∈ Ω, faceSystemUpdate B J q u k =
      (∑ u ∈ Ω, q u k) - ∑ u ∈ Ω, ∑ v ∈ B \ Ω, J u v k := by
  simp_rw [faceSystemUpdate_apply]
  rw [Finset.sum_sub_distrib]
  have hsplit : ∑ u ∈ Ω, ∑ v ∈ B, J u v k =
      (∑ u ∈ Ω, ∑ v ∈ B \ Ω, J u v k) + ∑ u ∈ Ω, ∑ v ∈ Ω, J u v k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_sdiff hΩ).symm
  rw [hsplit, sum_internal_faces_eq_zero hJ Ω k, add_zero]

/-- Single-step global conservation of every component `k : κ` on a closed finite cell complex
`[Fintype Cell]`. -/
theorem sum_univ_faceSystemUpdate {Cell κ : Type*} [Fintype Cell] {J : Cell → Cell → κ → ℤ}
    (hJ : IsAntisymmetricFaceTransfer J) (q : Cell → κ → ℤ) (k : κ) :
    ∑ u : Cell, faceSystemUpdate Finset.univ J q u k = ∑ u : Cell, q u k := by
  simp_rw [faceSystemUpdate_apply]
  rw [Finset.sum_sub_distrib, sum_internal_faces_eq_zero hJ Finset.univ k, sub_zero]

/-- Autonomous conservative evolution step on a closed finite cell complex `[Fintype Cell]`
driven by a state-dependent oriented-face transfer rule `JOp`. -/
def closedFaceSystemStep {Cell κ : Type*} [Fintype Cell]
    (JOp : (Cell → κ → ℤ) → Cell → Cell → κ → ℤ) (q : Cell → κ → ℤ) : Cell → κ → ℤ :=
  faceSystemUpdate Finset.univ (JOp q) q

theorem closedFaceSystemStep_def {Cell κ : Type*} [Fintype Cell]
    (JOp : (Cell → κ → ℤ) → Cell → Cell → κ → ℤ) (q : Cell → κ → ℤ) :
    closedFaceSystemStep JOp q = faceSystemUpdate Finset.univ (JOp q) q := rfl

@[simp, grind =]
theorem closedFaceSystemStep_apply {Cell κ : Type*} [Fintype Cell]
    (JOp : (Cell → κ → ℤ) → Cell → Cell → κ → ℤ) (q : Cell → κ → ℤ) (u : Cell) (k : κ) :
    closedFaceSystemStep JOp q u k = q u k - ∑ v : Cell, JOp q u v k :=
  faceSystemUpdate_apply Finset.univ (JOp q) q u k

/-- Exact `n`-step componentwise integer conservation on any closed finite cell complex whenever
`JOp q` is antisymmetric for every state `q`. -/
theorem sum_iterate_closedFaceSystemStep {Cell κ : Type*} [Fintype Cell]
    {JOp : (Cell → κ → ℤ) → Cell → Cell → κ → ℤ}
    (hJ : ∀ q, IsAntisymmetricFaceTransfer (JOp q)) (n : ℕ) (q : Cell → κ → ℤ) (k : κ) :
    ∑ u : Cell, (closedFaceSystemStep JOp)^[n] q u k = ∑ u : Cell, q u k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', closedFaceSystemStep_def,
      sum_univ_faceSystemUpdate (hJ _), ih]

/-- Componentwise quantized split-flux transfer for a coupled nonlinear conservation system with
component index type `κ`: intercomponent coupling enters through `fSplit : (κ → ℝ) → κ → ℝ`
evaluated at the reconstructed vector state `fun m ↦ dequantize δ (q m)`. -/
noncomputable def quantizedSystemSplitTransfer {κ : Type*} (dt dx δ : ℝ)
    (fSplit : (κ → ℝ) → κ → ℝ) (q : κ → ℤ) (k : κ) : ℤ :=
  round ((dt / dx) * (fSplit (fun m ↦ dequantize δ (q m)) k / δ))

theorem quantizedSystemSplitTransfer_def {κ : Type*} (dt dx δ : ℝ)
    (fSplit : (κ → ℝ) → κ → ℝ) (q : κ → ℤ) (k : κ) :
    quantizedSystemSplitTransfer dt dx δ fSplit q k =
      round ((dt / dx) * (fSplit (fun m ↦ dequantize δ (q m)) k / δ)) := rfl

/-- Expression of `quantizedSystemSplitTransfer` via scalar `quantize` and `dequantizeState`. -/
theorem quantizedSystemSplitTransfer_eq_quantize {κ : Type*} (dt dx δ : ℝ)
    (fSplit : (κ → ℝ) → κ → ℝ) (q : κ → ℤ) (k : κ) :
    quantizedSystemSplitTransfer dt dx δ fSplit q k =
      quantize δ ((dt / dx) * fSplit (dequantizeState δ q) k) := by
  rw [quantizedSystemSplitTransfer_def, quantize_def, dequantizeState_def, mul_div_assoc]

/-- Coupled 1D nonlinear vector-system conservative step on the periodic grid `ZMod N`. -/
def systemPeriodicStep {N : ℕ} {κ : Type*} (ΦPlus ΦMinus : (κ → ℤ) → κ → ℤ)
    (q : ZMod N → κ → ℤ) (i : ZMod N) : κ → ℤ :=
  q i - ((ΦPlus (q i) + ΦMinus (q (i + 1))) - (ΦPlus (q (i - 1)) + ΦMinus (q i)))

theorem systemPeriodicStep_def {N : ℕ} {κ : Type*} (ΦPlus ΦMinus : (κ → ℤ) → κ → ℤ)
    (q : ZMod N → κ → ℤ) (i : ZMod N) :
    systemPeriodicStep ΦPlus ΦMinus q i =
      q i - ((ΦPlus (q i) + ΦMinus (q (i + 1))) - (ΦPlus (q (i - 1)) + ΦMinus (q i))) := rfl

@[simp, grind =]
theorem systemPeriodicStep_apply {N : ℕ} {κ : Type*} (ΦPlus ΦMinus : (κ → ℤ) → κ → ℤ)
    (q : ZMod N → κ → ℤ) (i : ZMod N) (k : κ) :
    systemPeriodicStep ΦPlus ΦMinus q i k =
      q i k - ((ΦPlus (q i) k + ΦMinus (q (i + 1)) k) -
        (ΦPlus (q (i - 1)) k + ΦMinus (q i) k)) := rfl

/-- Full quantized coupled 1D system step on `ZMod N` induced by vector split fluxes `fPlus` and
`fMinus`. -/
noncomputable def fqnmSystemPeriodicStep {N : ℕ} {κ : Type*} (dt dx δ : ℝ)
    (fPlus fMinus : (κ → ℝ) → κ → ℝ) (q : ZMod N → κ → ℤ) : ZMod N → κ → ℤ :=
  systemPeriodicStep (quantizedSystemSplitTransfer dt dx δ fPlus)
    (quantizedSystemSplitTransfer dt dx δ fMinus) q

theorem fqnmSystemPeriodicStep_def {N : ℕ} {κ : Type*} (dt dx δ : ℝ)
    (fPlus fMinus : (κ → ℝ) → κ → ℝ) (q : ZMod N → κ → ℤ) :
    fqnmSystemPeriodicStep dt dx δ fPlus fMinus q =
      systemPeriodicStep (quantizedSystemSplitTransfer dt dx δ fPlus)
        (quantizedSystemSplitTransfer dt dx δ fMinus) q := rfl

@[simp, grind =]
theorem fqnmSystemPeriodicStep_apply {N : ℕ} {κ : Type*} (dt dx δ : ℝ)
    (fPlus fMinus : (κ → ℝ) → κ → ℝ) (q : ZMod N → κ → ℤ) (i : ZMod N) (k : κ) :
    fqnmSystemPeriodicStep dt dx δ fPlus fMinus q i k =
      systemPeriodicStep (quantizedSystemSplitTransfer dt dx δ fPlus)
        (quantizedSystemSplitTransfer dt dx δ fMinus) q i k := rfl

/-- Constant vector states are fixed points of `systemPeriodicStep`. -/
theorem systemPeriodicStep_const {N : ℕ} {κ : Type*} (ΦPlus ΦMinus : (κ → ℤ) → κ → ℤ)
    (c : κ → ℤ) :
    systemPeriodicStep ΦPlus ΦMinus (fun _ : ZMod N ↦ c) = fun _ ↦ c := by
  ext i k; rw [systemPeriodicStep_apply]; omega

/-- Single-step componentwise integer conservation for `systemPeriodicStep` on `ZMod N`. -/
theorem sum_systemPeriodicStep {N : ℕ} [NeZero N] {κ : Type*}
    (ΦPlus ΦMinus : (κ → ℤ) → κ → ℤ) (q : ZMod N → κ → ℤ) (k : κ) :
    ∑ i : ZMod N, systemPeriodicStep ΦPlus ΦMinus q i k = ∑ i : ZMod N, q i k := by
  let F : ZMod N → ℤ := fun i ↦ ΦPlus (q i) k + ΦMinus (q (i + 1)) k
  have hshift : ∑ i : ZMod N, F (i - 1) = ∑ i : ZMod N, F i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) F
  have hstep : ∀ i : ZMod N,
      systemPeriodicStep ΦPlus ΦMinus q i k = q i k - (F i - F (i - 1)) := by
    intro i; simp [F, sub_add_cancel]
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hshift, sub_self, sub_zero]

/-- Exact `n`-step componentwise integer conservation for coupled 1D systems on `ZMod N`. -/
theorem sum_iterate_systemPeriodicStep {N : ℕ} [NeZero N] {κ : Type*}
    (ΦPlus ΦMinus : (κ → ℤ) → κ → ℤ) (n : ℕ) (q : ZMod N → κ → ℤ) (k : κ) :
    ∑ i : ZMod N, (systemPeriodicStep ΦPlus ΦMinus)^[n] q i k = ∑ i : ZMod N, q i k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', sum_systemPeriodicStep, ih]

/-- Exact `n`-step componentwise integer conservation for `fqnmSystemPeriodicStep` on `ZMod N`. -/
theorem sum_iterate_fqnmSystemPeriodicStep {N : ℕ} [NeZero N] {κ : Type*} (dt dx δ : ℝ)
    (fPlus fMinus : (κ → ℝ) → κ → ℝ) (n : ℕ) (q : ZMod N → κ → ℤ) (k : κ) :
    ∑ i : ZMod N, (fqnmSystemPeriodicStep dt dx δ fPlus fMinus)^[n] q i k =
      ∑ i : ZMod N, q i k :=
  sum_iterate_systemPeriodicStep _ _ n q k

/-- Coupled `d`-dimensional Cartesian periodic lattice system step on `(Fin d → ZMod N) → κ → ℤ`,
summing conservative directional integer interface differences across `j + e_m` and `j - e_m`. -/
def multidimPeriodicStep {d N : ℕ} {κ : Type*}
    (ΦPlus ΦMinus : Fin d → (κ → ℤ) → κ → ℤ)
    (q : (Fin d → ZMod N) → κ → ℤ) (j : Fin d → ZMod N) : κ → ℤ :=
  q j - ∑ m : Fin d,
    ((ΦPlus m (q j) + ΦMinus m (q (j + Pi.single m 1))) -
      (ΦPlus m (q (j - Pi.single m 1)) + ΦMinus m (q j)))

theorem multidimPeriodicStep_def {d N : ℕ} {κ : Type*}
    (ΦPlus ΦMinus : Fin d → (κ → ℤ) → κ → ℤ)
    (q : (Fin d → ZMod N) → κ → ℤ) (j : Fin d → ZMod N) :
    multidimPeriodicStep ΦPlus ΦMinus q j =
      q j - ∑ m : Fin d,
        ((ΦPlus m (q j) + ΦMinus m (q (j + Pi.single m 1))) -
          (ΦPlus m (q (j - Pi.single m 1)) + ΦMinus m (q j))) := rfl

@[simp, grind =]
theorem multidimPeriodicStep_apply {d N : ℕ} {κ : Type*}
    (ΦPlus ΦMinus : Fin d → (κ → ℤ) → κ → ℤ)
    (q : (Fin d → ZMod N) → κ → ℤ) (j : Fin d → ZMod N) (k : κ) :
    multidimPeriodicStep ΦPlus ΦMinus q j k =
      q j k - ∑ m : Fin d,
        ((ΦPlus m (q j) k + ΦMinus m (q (j + Pi.single m 1)) k) -
          (ΦPlus m (q (j - Pi.single m 1)) k + ΦMinus m (q j) k)) := by
  rw [multidimPeriodicStep_def, Pi.sub_apply, Finset.sum_apply]
  rfl

/-- Constant vector states on `Fin d → ZMod N` are fixed points of `multidimPeriodicStep`. -/
theorem multidimPeriodicStep_const {d N : ℕ} {κ : Type*}
    (ΦPlus ΦMinus : Fin d → (κ → ℤ) → κ → ℤ) (c : κ → ℤ) :
    multidimPeriodicStep ΦPlus ΦMinus (fun _ : Fin d → ZMod N ↦ c) = fun _ ↦ c := by
  ext j k
  rw [multidimPeriodicStep_apply]
  have hzero : ∑ m : Fin d,
      ((ΦPlus m c k + ΦMinus m c k) - (ΦPlus m c k + ΦMinus m c k)) = 0 := by simp
  omega

/-- Single-step componentwise integer conservation on the `d`-dimensional torus `Fin d → ZMod N`. -/
theorem sum_multidimPeriodicStep {d N : ℕ} [NeZero N] {κ : Type*}
    (ΦPlus ΦMinus : Fin d → (κ → ℤ) → κ → ℤ)
    (q : (Fin d → ZMod N) → κ → ℤ) (k : κ) :
    ∑ j : Fin d → ZMod N, multidimPeriodicStep ΦPlus ΦMinus q j k =
      ∑ j : Fin d → ZMod N, q j k := by
  simp_rw [multidimPeriodicStep_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have hdir : ∀ m : Fin d,
      ∑ j : Fin d → ZMod N,
        ((ΦPlus m (q j) k + ΦMinus m (q (j + Pi.single m 1)) k) -
          (ΦPlus m (q (j - Pi.single m 1)) k + ΦMinus m (q j) k)) = 0 := by
    intro m
    let em : Fin d → ZMod N := Pi.single m 1
    let F : (Fin d → ZMod N) → ℤ :=
      fun j ↦ ΦPlus m (q j) k + ΦMinus m (q (j + em)) k
    have hshift : ∑ j : Fin d → ZMod N, F (j - em) = ∑ j : Fin d → ZMod N, F j :=
      Equiv.sum_comp (Equiv.subRight em) F
    have hterm : ∀ j : Fin d → ZMod N,
        (ΦPlus m (q j) k + ΦMinus m (q (j + Pi.single m 1)) k) -
          (ΦPlus m (q (j - Pi.single m 1)) k + ΦMinus m (q j) k) =
        F j - F (j - em) := by
      intro j; simp [F, em, sub_add_cancel]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  rw [Finset.sum_eq_zero fun m _ ↦ hdir m, sub_zero]

/-- Exact `n`-step componentwise integer conservation for `d`-dimensional coupled systems on
`Fin d → ZMod N` for all `n : ℕ` and `k : κ`. -/
theorem sum_iterate_multidimPeriodicStep {d N : ℕ} [NeZero N] {κ : Type*}
    (ΦPlus ΦMinus : Fin d → (κ → ℤ) → κ → ℤ) (n : ℕ)
    (q : (Fin d → ZMod N) → κ → ℤ) (k : κ) :
    ∑ j : Fin d → ZMod N, (multidimPeriodicStep ΦPlus ΦMinus)^[n] q j k =
      ∑ j : Fin d → ZMod N, q j k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', sum_multidimPeriodicStep, ih]

/-! ### 4. 1D Shu–Osher Compressible Euler System Witness -/

/-- One-dimensional inviscid compressible Euler conservative flux on `Fin 3 → ℝ` (`0` = mass
density `ρ`, `1` = momentum `m`, `2` = total energy `E`) transported from
`CompressibleEuler.eulerFlux` via `consToFin` and `finToCons` at `d = 1`. -/
noncomputable def euler1DConsFlux (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  CompressibleEuler.consToFin (d := 1)
    (CompressibleEuler.eulerFlux γ (0 : Fin 1) (CompressibleEuler.finToCons (d := 1) U))

/-- Rusanov / global Lax–Friedrichs positive split flux `(f(U) + α U) / 2` for the 1D compressible
Euler system. -/
noncomputable def euler1DSplitPlus (γ α : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k ↦ (euler1DConsFlux γ U k + α * U k) / 2

/-- Rusanov / global Lax–Friedrichs negative split flux `(f(U) - α U) / 2` for the 1D compressible
Euler system. -/
noncomputable def euler1DSplitMinus (γ α : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k ↦ (euler1DConsFlux γ U k - α * U k) / 2

/-- Periodic 1D quantized conservative evolution step for the compressible Euler system on
`ZMod N → Fin 3 → ℤ`. -/
noncomputable def euler1DFqnmPeriodicStep {N : ℕ} (dt dx δ γ α : ℝ)
    (q : ZMod N → Fin 3 → ℤ) : ZMod N → Fin 3 → ℤ :=
  fqnmSystemPeriodicStep dt dx δ (euler1DSplitPlus γ α) (euler1DSplitMinus γ α) q

theorem euler1DConsFlux_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DConsFlux γ U =
      CompressibleEuler.consToFin (d := 1)
        (CompressibleEuler.eulerFlux γ (0 : Fin 1) (CompressibleEuler.finToCons (d := 1) U)) :=
  rfl

theorem euler1DSplitPlus_def (γ α : ℝ) (U : Fin 3 → ℝ) :
    euler1DSplitPlus γ α U = fun k ↦ (euler1DConsFlux γ U k + α * U k) / 2 := rfl

theorem euler1DSplitMinus_def (γ α : ℝ) (U : Fin 3 → ℝ) :
    euler1DSplitMinus γ α U = fun k ↦ (euler1DConsFlux γ U k - α * U k) / 2 := rfl

@[simp, grind =]
theorem euler1DSplitPlus_apply (γ α : ℝ) (U : Fin 3 → ℝ) (k : Fin 3) :
    euler1DSplitPlus γ α U k = (euler1DConsFlux γ U k + α * U k) / 2 := rfl

@[simp, grind =]
theorem euler1DSplitMinus_apply (γ α : ℝ) (U : Fin 3 → ℝ) (k : Fin 3) :
    euler1DSplitMinus γ α U k = (euler1DConsFlux γ U k - α * U k) / 2 := rfl

theorem euler1DFqnmPeriodicStep_def {N : ℕ} (dt dx δ γ α : ℝ) (q : ZMod N → Fin 3 → ℤ) :
    euler1DFqnmPeriodicStep dt dx δ γ α q =
      fqnmSystemPeriodicStep dt dx δ (euler1DSplitPlus γ α) (euler1DSplitMinus γ α) q := rfl

@[simp, grind =]
theorem euler1DFqnmPeriodicStep_apply {N : ℕ} (dt dx δ γ α : ℝ) (q : ZMod N → Fin 3 → ℤ)
    (i : ZMod N) (k : Fin 3) :
    euler1DFqnmPeriodicStep dt dx δ γ α q i k =
      fqnmSystemPeriodicStep dt dx δ (euler1DSplitPlus γ α) (euler1DSplitMinus γ α) q i k := rfl

private lemma eulerPressureOfCons_finToCons_one (γ : ℝ) (U : Fin 3 → ℝ) :
    CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons (d := 1) U) =
      (γ - 1) * (U 2 - U 1 ^ 2 / (2 * U 0)) := by
  rw [CompressibleEuler.eulerPressureOfCons_def, CompressibleEuler.finToCons_fst,
    CompressibleEuler.finToCons_energy, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    CompressibleEuler.finToCons_momentum_apply]
  rfl

/-- Mass component (`0`) of `euler1DConsFlux γ U` equals momentum `U 1`. -/
@[simp, grind =]
theorem euler1DConsFlux_zero (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DConsFlux γ U 0 = U 1 := by
  rw [euler1DConsFlux_def, CompressibleEuler.consToFin_zero_idx,
    CompressibleEuler.eulerFlux_fst, CompressibleEuler.finToCons_momentum_apply]
  rfl

/-- Momentum component (`1`) of `euler1DConsFlux γ U` equals `U 1 ^ 2 / U 0 + p(U)` with ideal-gas
pressure `p(U) = (γ - 1) * (U 2 - U 1 ^ 2 / (2 * U 0))`. -/
@[simp, grind =]
theorem euler1DConsFlux_one (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DConsFlux γ U 1 =
      U 1 ^ 2 / U 0 + (γ - 1) * (U 2 - U 1 ^ 2 / (2 * U 0)) := by
  have h1 : (1 : Fin 3) = (0 : Fin 1).castSucc.succ := rfl
  rw [h1, euler1DConsFlux_def, CompressibleEuler.consToFin_momentum_idx,
    CompressibleEuler.eulerFlux_momentum, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, CompressibleEuler.finToCons_fst,
    CompressibleEuler.finToCons_momentum_apply, eulerPressureOfCons_finToCons_one]
  have hsingle : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
  rw [hsingle, mul_one, ← h1]
  ring

/-- Total-energy component (`2`) of `euler1DConsFlux γ U` equals `(U 2 + p(U)) * (U 1 / U 0)`. -/
@[simp, grind =]
theorem euler1DConsFlux_two (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DConsFlux γ U 2 =
      (U 2 + (γ - 1) * (U 2 - U 1 ^ 2 / (2 * U 0))) * (U 1 / U 0) := by
  have h2 : (2 : Fin 3) = Fin.last 2 := rfl
  rw [h2, euler1DConsFlux_def, CompressibleEuler.consToFin_last_idx,
    CompressibleEuler.eulerFlux_energy, CompressibleEuler.finToCons_fst,
    CompressibleEuler.finToCons_momentum_apply, CompressibleEuler.finToCons_energy,
    eulerPressureOfCons_finToCons_one]
  rfl

/-- Exact flux-splitting consistency: `euler1DSplitPlus γ α U + euler1DSplitMinus γ α U` recovers
the physical 1D Euler flux `euler1DConsFlux γ U`. -/
theorem euler1DSplitPlus_add_euler1DSplitMinus (γ α : ℝ) (U : Fin 3 → ℝ) :
    euler1DSplitPlus γ α U + euler1DSplitMinus γ α U = euler1DConsFlux γ U := by
  ext k
  simp only [Pi.add_apply, euler1DSplitPlus_apply, euler1DSplitMinus_apply]
  ring

/-- Interface bridge to `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`: evaluating the split
Euler fluxes across `(uL, uR)` coincides with the global Lax–Friedrichs numerical flux. -/
theorem euler1DSplitPlus_add_euler1DSplitMinus_eq_laxFriedrichsFlux
    (γ α : ℝ) (uL uR : Fin 3 → ℝ) :
    euler1DSplitPlus γ α uL + euler1DSplitMinus γ α uR =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux (euler1DConsFlux γ) α uL uR := by
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    euler1DSplitPlus_apply, euler1DSplitMinus_apply,
    NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]
  ring

/-- Genuine pressure-mediated intercomponent coupling in quantized diatomic-gas (`γ = 7 / 5`)
interface transfers: at fixed positive integer density `q 0 = 10` and positive integer momentum
`q 1 = 10` (with both states physically admissible in `CompressibleEuler.eulerAdmissibleSet 1`),
varying only the integer total-energy component `q 2` strictly changes the momentum component
(`k = 1`) of `quantizedSystemSplitTransfer`. -/
theorem euler1D_quantizedTransfer_energy_couples_momentum :
    let qLow : Fin 3 → ℤ := ![10, 10, 25]
    let qHigh : Fin 3 → ℤ := ![10, 10, 125]
    0 < qLow 0 ∧ 0 < qLow 1 ∧ qLow 0 = qHigh 0 ∧ qLow 1 = qHigh 1 ∧
      CompressibleEuler.finToCons (d := 1) (dequantizeState (1 / 10) qLow) ∈
        CompressibleEuler.eulerAdmissibleSet 1 ∧
      CompressibleEuler.finToCons (d := 1) (dequantizeState (1 / 10) qHigh) ∈
        CompressibleEuler.eulerAdmissibleSet 1 ∧
      quantizedSystemSplitTransfer (1 / 2) 1 (1 / 10)
          (euler1DSplitPlus (7 / 5) 1) qLow 1 <
        quantizedSystemSplitTransfer (1 / 2) 1 (1 / 10)
          (euler1DSplitPlus (7 / 5) 1) qHigh 1 := by
  have h1 : (0 : Fin 1).castSucc.succ = (1 : Fin 3) := rfl
  have h2 : Fin.last (1 + 1) = (2 : Fin 3) := rfl
  refine ⟨by decide, by decide, rfl, rfl, ?_, ?_, ?_⟩
  · rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, CompressibleEuler.finToCons_fst,
      CompressibleEuler.finToCons_energy, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
      CompressibleEuler.finToCons_momentum_apply, h1, h2]
    simp only [dequantizeState_apply, dequantize_def]
    norm_num
  · rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, CompressibleEuler.finToCons_fst,
      CompressibleEuler.finToCons_energy, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
      CompressibleEuler.finToCons_momentum_apply, h1, h2]
    simp only [dequantizeState_apply, dequantize_def]
    norm_num
  · simp only [quantizedSystemSplitTransfer_def, euler1DSplitPlus_apply, euler1DConsFlux_one,
      dequantize_def]
    norm_num

/-- General pressure-mediated intercomponent coupling for any `γ > 1`, `dt > 0`, `dx > 0`, `δ > 0`,
Rusanov wave speed `α`, positive integer mass density `0 < q₀`, and integer momentum `q₁`: there
exist integer total energies `eLow < eHigh` such that both reconstructed states belong to the
physical admissibility domain `CompressibleEuler.eulerAdmissibleSet 1` and changing only the
energy component `q 2` strictly increases the quantized momentum transfer. -/
theorem exists_energy_jump_strictly_increases_momentum_transfer {γ dt dx δ : ℝ}
    (hγ : 1 < γ) (hdt : 0 < dt) (hdx : 0 < dx) (hδ : 0 < δ) (α : ℝ) {q₀ : ℤ}
    (hq₀ : 0 < q₀) (q₁ : ℤ) :
    ∃ eLow eHigh : ℤ, eLow < eHigh ∧
      CompressibleEuler.finToCons (d := 1) (dequantizeState δ ![q₀, q₁, eLow]) ∈
        CompressibleEuler.eulerAdmissibleSet 1 ∧
      CompressibleEuler.finToCons (d := 1) (dequantizeState δ ![q₀, q₁, eHigh]) ∈
        CompressibleEuler.eulerAdmissibleSet 1 ∧
      quantizedSystemSplitTransfer dt dx δ (euler1DSplitPlus γ α) ![q₀, q₁, eLow] 1 <
        quantizedSystemSplitTransfer dt dx δ (euler1DSplitPlus γ α) ![q₀, q₁, eHigh] 1 := by
  have hslope : 0 < (dt / dx) * (γ - 1) / 2 := by
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ((dt / dx) * (γ - 1) / 2))
  let eLow : ℤ := q₁ ^ 2 + 1
  let eHigh : ℤ := eLow + (m : ℤ) + 1
  have hadm : ∀ {e : ℤ}, eLow ≤ e →
      CompressibleEuler.finToCons (d := 1) (dequantizeState δ ![q₀, q₁, e]) ∈
        CompressibleEuler.eulerAdmissibleSet 1 := by
    intro e he
    have h1 : (0 : Fin 1).castSucc.succ = (1 : Fin 3) := rfl
    have h2 : Fin.last (1 + 1) = (2 : Fin 3) := rfl
    rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, CompressibleEuler.finToCons_fst,
      CompressibleEuler.finToCons_energy, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
      CompressibleEuler.finToCons_momentum_apply, h1, h2]
    simp only [dequantizeState_apply, dequantize_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hq₀r : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ q₀ by omega)
    have her : (q₁ : ℝ) ^ 2 + 1 ≤ (e : ℝ) := by
      exact_mod_cast (show q₁ ^ 2 + 1 ≤ e from he)
    have hρ : 0 < δ * (q₀ : ℝ) := by positivity
    refine ⟨hρ, sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr ?_)⟩
    have hke : (q₁ : ℝ) ^ 2 < 2 * ((e : ℝ) * (q₀ : ℝ)) := by
      have he_pos : (0 : ℝ) < (e : ℝ) := by nlinarith [sq_nonneg (q₁ : ℝ)]
      have heq₀ : (e : ℝ) ≤ (e : ℝ) * (q₀ : ℝ) := by nlinarith
      nlinarith [sq_nonneg (q₁ : ℝ)]
    have hmul := mul_lt_mul_of_pos_left hke (sq_pos_of_pos hδ)
    linarith [show (δ * (q₁ : ℝ)) ^ 2 = δ ^ 2 * (q₁ : ℝ) ^ 2 by ring,
      show δ * (e : ℝ) * (2 * (δ * (q₀ : ℝ))) = δ ^ 2 * (2 * ((e : ℝ) * (q₀ : ℝ))) by ring]
  refine ⟨eLow, eHigh, by dsimp [eHigh]; omega, hadm le_rfl, hadm (by dsimp [eHigh]; omega), ?_⟩
  simp only [quantizedSystemSplitTransfer_def, euler1DSplitPlus_apply, euler1DConsFlux_one,
    dequantize_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  set base : ℝ := (dt / dx) *
      (((δ * (q₁ : ℝ)) ^ 2 / (δ * (q₀ : ℝ)) +
        (γ - 1) * (δ * (eLow : ℝ) - (δ * (q₁ : ℝ)) ^ 2 / (2 * (δ * (q₀ : ℝ)))) +
        α * (δ * (q₁ : ℝ))) / 2 / δ)
  have hshift : (dt / dx) *
      (((δ * (q₁ : ℝ)) ^ 2 / (δ * (q₀ : ℝ)) +
        (γ - 1) * (δ * (eHigh : ℝ) - (δ * (q₁ : ℝ)) ^ 2 / (2 * (δ * (q₀ : ℝ)))) +
        α * (δ * (q₁ : ℝ))) / 2 / δ) =
      base + (((m : ℝ) + 1) * ((dt / dx) * (γ - 1) / 2)) := by
    simp only [base, eHigh, Int.cast_add, Int.cast_natCast, Int.cast_one]
    field_simp [hδ.ne']
    ring
  rw [hshift]
  have hgt2 : 2 < ((m : ℝ) + 1) * ((dt / dx) * (γ - 1) / 2) := by
    have h1 : 2 < (m : ℝ) * ((dt / dx) * (γ - 1) / 2) := (div_lt_iff₀ hslope).mp hm
    nlinarith
  have hlo := round_le_add_half base
  have hhi := sub_half_lt_round (base + (((m : ℝ) + 1) * ((dt / dx) * (γ - 1) / 2)))
  exact_mod_cast (by linarith : (round base : ℝ) <
    (round (base + (((m : ℝ) + 1) * ((dt / dx) * (γ - 1) / 2))) : ℝ))

/-- Continuum Shu–Osher Mach-3 shock–oscillation initial profile on `ZMod N`: left half carries the
exact Mach-3 Rankine–Hugoniot post-shock diatomic-gas state
`(ρ_L, m_L, E_L) = (27 / 7, 12 √35 / 7, 235 / 6)` and right half carries the pre-shock sinusoidal
entropy-wave state `(1 + (1 / 5) sin(i), 0, 5 / 2)`. -/
noncomputable def shuOsherContinuumProfile (N : ℕ) (i : ZMod N) : Fin 3 → ℝ :=
  if ZMod.val i < N / 2 then
    ![27 / 7, 12 * Real.sqrt 35 / 7, 235 / 6]
  else
    ![1 + (1 / 5 : ℝ) * Real.sin (ZMod.val i : ℝ), 0, 5 / 2]

/-- Quantized Shu–Osher shock–oscillation initial profile on `ZMod N → Fin 3 → ℤ` at scale `δ`. -/
noncomputable def shuOsherInitialQuantized (N : ℕ) (δ : ℝ) (i : ZMod N) : Fin 3 → ℤ :=
  quantizeState δ (shuOsherContinuumProfile N i)

theorem shuOsherContinuumProfile_def (N : ℕ) (i : ZMod N) :
    shuOsherContinuumProfile N i =
      if ZMod.val i < N / 2 then
        ![27 / 7, 12 * Real.sqrt 35 / 7, 235 / 6]
      else
        ![1 + (1 / 5 : ℝ) * Real.sin (ZMod.val i : ℝ), 0, 5 / 2] := rfl

theorem shuOsherInitialQuantized_def (N : ℕ) (δ : ℝ) (i : ZMod N) :
    shuOsherInitialQuantized N δ i = quantizeState δ (shuOsherContinuumProfile N i) := rfl

@[simp, grind =]
theorem shuOsherInitialQuantized_apply (N : ℕ) (δ : ℝ) (i : ZMod N) (k : Fin 3) :
    shuOsherInitialQuantized N δ i k = quantize δ (shuOsherContinuumProfile N i k) := rfl

/-- Every spatial cell of `shuOsherContinuumProfile N` is a physically admissible compressible Euler
state (`ρ > 0` and positive internal energy `E - m^2 / (2 ρ) > 0`). -/
theorem shuOsherContinuumProfile_admissible (N : ℕ) (i : ZMod N) :
    CompressibleEuler.finToCons (d := 1) (shuOsherContinuumProfile N i) ∈
      CompressibleEuler.eulerAdmissibleSet 1 := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, CompressibleEuler.finToCons_fst,
    CompressibleEuler.finToCons_energy, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    CompressibleEuler.finToCons_momentum_apply, shuOsherContinuumProfile_def]
  split_ifs
  · simp only [Matrix.cons_val_zero]
    change (0 : ℝ) < 27 / 7 ∧
      0 < 235 / 6 - (12 * Real.sqrt 35 / 7) ^ 2 / (2 * (27 / 7))
    have hsq : (12 * Real.sqrt 35 / 7) ^ 2 = 144 * 35 / 49 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq]
    norm_num
  · simp only [Matrix.cons_val_zero]
    change (0 : ℝ) < 1 + (1 / 5 : ℝ) * Real.sin (ZMod.val i : ℝ) ∧
      0 < 5 / 2 - (0 : ℝ) ^ 2 / (2 * (1 + (1 / 5 : ℝ) * Real.sin (ZMod.val i : ℝ)))
    have hsin : -1 ≤ Real.sin (ZMod.val i : ℝ) := Real.neg_one_le_sin _
    exact ⟨by linarith, by norm_num⟩

/-- Non-constancy witness for `shuOsherInitialQuantized`: on an 8-cell periodic grid at scale
`δ = 1 / 10`, the post-shock cell `0` and pre-shock cell `4` carry distinct quantized densities. -/
theorem shuOsherInitialQuantized_nonconst :
    shuOsherInitialQuantized 8 (1 / 10) 0 0 ≠ shuOsherInitialQuantized 8 (1 / 10) 4 0 := by
  have h0 : shuOsherInitialQuantized 8 (1 / 10) 0 0 = 39 := by
    simp only [shuOsherInitialQuantized_apply, shuOsherContinuumProfile_def, ZMod.val_zero]
    norm_num [quantize_def, round_eq]
  have h4 : shuOsherInitialQuantized 8 (1 / 10) 4 0 < 39 := by
    simp only [shuOsherInitialQuantized_apply, shuOsherContinuumProfile_def,
      show ZMod.val (4 : ZMod 8) = 4 from rfl, show ¬(4 < 8 / 2) by decide, ite_false,
      Matrix.cons_val_zero, quantize_eq_floor]
    have hle := Int.floor_le (((1 + (1 / 5 : ℝ) * Real.sin 4) / (1 / 10)) + 1 / 2)
    have hsin : Real.sin 4 ≤ 1 := Real.sin_le_one 4
    exact_mod_cast (by linarith :
      ((⌊(1 + (1 / 5 : ℝ) * Real.sin 4) / (1 / 10) + 1 / 2⌋ : ℤ) : ℝ) < (39 : ℤ))
  omega

/-- Exact multi-step conservation of integer mass (`0`), integer momentum (`1`), and integer total
energy (`2`) for the 1D compressible Euler quantized evolution on `ZMod N`. -/
theorem sum_iterate_euler1DFqnmPeriodicStep {N : ℕ} [NeZero N] (dt dx δ γ α : ℝ)
    (n : ℕ) (q : ZMod N → Fin 3 → ℤ) :
    (∑ i : ZMod N, (euler1DFqnmPeriodicStep dt dx δ γ α)^[n] q i 0 = ∑ i : ZMod N, q i 0) ∧
    (∑ i : ZMod N, (euler1DFqnmPeriodicStep dt dx δ γ α)^[n] q i 1 = ∑ i : ZMod N, q i 1) ∧
    (∑ i : ZMod N, (euler1DFqnmPeriodicStep dt dx δ γ α)^[n] q i 2 = ∑ i : ZMod N, q i 2) :=
  ⟨sum_iterate_fqnmSystemPeriodicStep dt dx δ _ _ n q 0,
    sum_iterate_fqnmSystemPeriodicStep dt dx δ _ _ n q 1,
    sum_iterate_fqnmSystemPeriodicStep dt dx δ _ _ n q 2⟩

/-- Exact multi-step conservation of integer mass, momentum, and total energy instantiated on the
diatomic-gas (`γ = 7 / 5`) Shu–Osher shock–oscillation initial profile `shuOsherInitialQuantized`.
-/
theorem sum_iterate_shuOsherInitialQuantized {N : ℕ} [NeZero N] (dt dx δ α : ℝ) (n : ℕ) :
    let q0 := shuOsherInitialQuantized N δ
    (∑ i : ZMod N, (euler1DFqnmPeriodicStep dt dx δ (7 / 5) α)^[n] q0 i 0 =
        ∑ i : ZMod N, q0 i 0) ∧
    (∑ i : ZMod N, (euler1DFqnmPeriodicStep dt dx δ (7 / 5) α)^[n] q0 i 1 =
        ∑ i : ZMod N, q0 i 1) ∧
    (∑ i : ZMod N, (euler1DFqnmPeriodicStep dt dx δ (7 / 5) α)^[n] q0 i 2 =
        ∑ i : ZMod N, q0 i 2) :=
  sum_iterate_euler1DFqnmPeriodicStep dt dx δ (7 / 5) α n (shuOsherInitialQuantized N δ)

end MultidimAndSystems

end Papers.arxiv_2604_26383

end
