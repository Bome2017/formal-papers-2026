module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmed, Heather Cihak, Gregory Handy,
   "Stability and Wandering of Bumps in Neural Fields with Interneuron Subtypes",
   arXiv:2609.13074, https://arxiv.org/abs/2609.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2609_13074.StationaryBumps
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear Stability Analysis and Shift/Scale Mode Decomposition

This module formalizes the linear stability linearization and odd/even mode decomposition of
symmetric single-active-region stationary bump solutions in the three-population (`exc`, `pv`,
`sst`) neural field model under standard Lean axioms.

Linearizing the deterministic neural field dynamics about a symmetric stationary bump profile in the
high-gain Heaviside firing-rate regime localizes synaptic convolutions via the distributional
identity `f'(U_n(x)) = |U_n'(a_n)|⁻¹ (δ(x - a_n) + δ(x + a_n))` to the six active-region threshold
interfaces `x = ±a_n`. Evaluating the separable spatial eigenvalue problem at `x = ±a_m` yields a
closed six-dimensional interface eigenvalue problem, which extends bijectively to full spatial
eigenfunctions whenever `1 + τ_m λ ≠ 0`. Spatial reflection symmetry splits the six-dimensional
interface operator into an odd three-dimensional shifting subspace (`ψ_n⁻ = -ψ_n⁺`) and an even
three-dimensional scaling subspace (`ψ_n⁻ = ψ_n⁺`), factoring the `6 × 6` interface determinant into
the product of the `3 × 3` shifting and scaling determinants.

Continuous spatial translation invariance produces an exact spatial nullmode `(U_e', U_p', U_s')`
of the linearized operator and guarantees a zero eigenvalue (`det = 0`) in the shifting subspace.

## Main declarations

* `Papers.arxiv_2609_13074.interfaceSlopeAbs`,
  `Papers.arxiv_2609_13074.interfaceKernelMinus`,
  `Papers.arxiv_2609_13074.interfaceKernelPlus`,
  `Papers.arxiv_2609_13074.interfaceKernelDiff`,
  `Papers.arxiv_2609_13074.interfaceCoeffMinus`,
  `Papers.arxiv_2609_13074.interfaceCoeffPlus` — interface slope magnitudes `|U_n'(a_n)|`,
  same-side and opposite-side synaptic interface weights `W_{mn}^±`, coupling coefficients
  `K_{mn}^±`, nonnegativity/positivity bounds, and the slope-weighted cancellation identity.
* `Papers.arxiv_2609_13074.interfaceDistEval`,
  `Papers.arxiv_2609_13074.interfaceDistEvalC`,
  `Papers.arxiv_2609_13074.linearPerturbOp`,
  `Papers.arxiv_2609_13074.linearPerturbOpC`,
  `Papers.arxiv_2609_13074.sixInterfaceEigen_iff`,
  `Papers.arxiv_2609_13074.linearPerturbOp_deriv_stationaryBumpProfile` — distributional interface
  action, full spatial linearized operator `\mathcal{L}`, equivalence with the six-dimensional
  interface system, and exact translational nullmode `\mathcal{L}(U') = 0`.
* `Papers.arxiv_2609_13074.sixInterfaceMatrix`,
  `Papers.arxiv_2609_13074.shiftMatrix`,
  `Papers.arxiv_2609_13074.scaleMatrix`,
  `Papers.arxiv_2609_13074.shiftGenMatrixReal`,
  `Papers.arxiv_2609_13074.scaleGenMatrixReal`,
  `Papers.arxiv_2609_13074.shiftGenMatrix`,
  `Papers.arxiv_2609_13074.scaleGenMatrix`,
  `Papers.arxiv_2609_13074.det_sixInterfaceMatrix` — `6 × 6` interface matrix, `3 × 3` odd/even
  shifting and scaling matrices, generalized eigenvalue matrices, direct-sum eigenvector
  decomposition, and determinant factorization.
* `Papers.arxiv_2609_13074.slopeVector`,
  `Papers.arxiv_2609_13074.shiftMatrix_zero_mulVec_slopeVector`,
  `Papers.arxiv_2609_13074.det_shiftMatrix_zero`,
  `Papers.arxiv_2609_13074.det_shiftGenMatrixReal_eq_zero`,
  `Papers.arxiv_2609_13074.det_shiftGenMatrix_eq_zero` — translational zero eigenmode of the
  shifting subspace.

## Source correspondence

* Section 4, lines 226–273, Eqs. (4.1)–(4.4) and Section 6, lines 416–424, Eq. (6.2):
  `interfaceSlopeAbs`,
  `interfaceKernelMinus`, `interfaceKernelPlus`, `interfaceKernelDiff`, `interfaceCoeffMinus`,
  `interfaceCoeffPlus`, `interfaceDistEval`, `interfaceDistEvalC`, `linearPerturbOp`,
  `linearPerturbOpC`, `linearPerturbOpC_eq_smul_iff`, `sixInterfaceEigen_iff`,
  `linearPerturbOp_deriv_stationaryBumpProfile`.
* Section 4.1, lines 274–291, Eq. (4.5): `shiftMatrix`,
  `shiftGenMatrixReal`, `shiftGenMatrix`, `sixInterfaceMatrix_mulVec_odd_eq_zero_iff`,
  `slopeVector`, `shiftMatrix_zero_mulVec_slopeVector`, `det_shiftMatrix_zero`,
  `det_shiftGenMatrixReal_eq_zero`, `det_shiftGenMatrix_eq_zero`.
* Section 4.2, lines 292–310, Eq. (4.6): `scaleMatrix`,
  `scaleGenMatrixReal`, `scaleGenMatrix`, `sixInterfaceMatrix_mulVec_even_eq_zero_iff`,
  `sixInterfaceMatrix_mulVec_eq_zero_iff_odd_even`, `det_sixInterfaceMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2609_13074

/-! ### Interface slopes, synaptic interface weights, and coupling coefficients -/

/-- Absolute spatial derivative `|U_n'(a_n)|` of the candidate stationary bump profile at the right
active-region threshold interface `x = a_n`. -/
def interfaceSlopeAbs (P : NeuralFieldParams) (a : SubtypePop → ℝ) (n : SubtypePop) : ℝ :=
  |deriv (stationaryBumpProfile P a n) (a n)|

/-- Unfolds `interfaceSlopeAbs`. -/
theorem interfaceSlopeAbs_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (n : SubtypePop) :
    interfaceSlopeAbs P a n = |deriv (stationaryBumpProfile P a n) (a n)| := by rfl

/-- `interfaceSlopeAbs` is always nonnegative. -/
theorem interfaceSlopeAbs_nonneg (P : NeuralFieldParams) (a : SubtypePop → ℝ) (n : SubtypePop) :
    0 ≤ interfaceSlopeAbs P a n :=
  abs_nonneg _

/-- `interfaceSlopeAbs P a n` is strictly positive if and only if the stationary bump profile has
nonzero spatial derivative at `x = a_n`. -/
@[simp, grind =]
theorem interfaceSlopeAbs_pos_iff {P : NeuralFieldParams} {a : SubtypePop → ℝ} {n : SubtypePop} :
    0 < interfaceSlopeAbs P a n ↔ deriv (stationaryBumpProfile P a n) (a n) ≠ 0 :=
  abs_pos

/-- `interfaceSlopeAbs P a n` is nonzero if and only if `U_n'(a_n) ≠ 0`. -/
@[simp, grind =]
theorem interfaceSlopeAbs_ne_zero_iff {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    {n : SubtypePop} :
    interfaceSlopeAbs P a n ≠ 0 ↔ deriv (stationaryBumpProfile P a n) (a n) ≠ 0 :=
  abs_ne_zero

/-- When `U_n'(a_n) ≤ 0`, `interfaceSlopeAbs P a n` equals `-U_n'(a_n)`. -/
theorem interfaceSlopeAbs_eq_neg_deriv_of_nonpos {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    {n : SubtypePop} (h : deriv (stationaryBumpProfile P a n) (a n) ≤ 0) :
    interfaceSlopeAbs P a n = -deriv (stationaryBumpProfile P a n) (a n) :=
  abs_of_nonpos h

/-- When `U_n'(a_n) < 0`, `interfaceSlopeAbs P a n` equals `-U_n'(a_n)`. -/
theorem interfaceSlopeAbs_eq_neg_deriv_of_neg {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    {n : SubtypePop} (h : deriv (stationaryBumpProfile P a n) (a n) < 0) :
    interfaceSlopeAbs P a n = -deriv (stationaryBumpProfile P a n) (a n) :=
  abs_of_neg h

/-- For any single-active-region symmetric line bump `U`, `interfaceSlopeAbs P a n` coincides with
`|deriv (U n) (a n)|`. -/
theorem interfaceSlopeAbs_eq_abs_deriv_of_isSymmetricLineBump {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    (n : SubtypePop) : interfaceSlopeAbs P a n = |deriv (U n) (a n)| := by
  rw [interfaceSlopeAbs_def, funext (hU.eq_stationaryBumpProfile n)]

/-- For any single-active-region symmetric line bump `U`, `interfaceSlopeAbs P a n = -U_n'(a_n)`. -/
theorem interfaceSlopeAbs_eq_neg_deriv_of_isSymmetricLineBump {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    (n : SubtypePop) : interfaceSlopeAbs P a n = -deriv (U n) (a n) := by
  rw [interfaceSlopeAbs_eq_abs_deriv_of_isSymmetricLineBump hU n, hU.abs_deriv_at_halfwidth n]

/-- Closed-form sum formula for `interfaceSlopeAbs P a m` in terms of exponential kernel differences
at `a_m ∓ a_n`. -/
theorem interfaceSlopeAbs_eq_abs_sum (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) :
    interfaceSlopeAbs P a m =
      |∑ n : SubtypePop, popSign n *
        (expWeightKernel P m n (a m - a n) - expWeightKernel P m n (a m + a n))| := by
  rw [interfaceSlopeAbs_def, deriv_stationaryBumpProfile_at_halfwidth, abs_neg]

/-- Same-side synaptic interface kernel evaluation `W_{mn}^- = w_{mn}(a_m - a_n)`. -/
def interfaceKernelMinus (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) : ℝ :=
  expWeightKernel P m n (a m - a n)

/-- Unfolds `interfaceKernelMinus`. -/
theorem interfaceKernelMinus_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m n : SubtypePop) :
    interfaceKernelMinus P a m n = expWeightKernel P m n (a m - a n) := by rfl

/-- Opposite-side synaptic interface kernel evaluation `W_{mn}^+ = w_{mn}(a_m + a_n)`. -/
def interfaceKernelPlus (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) : ℝ :=
  expWeightKernel P m n (a m + a n)

/-- Unfolds `interfaceKernelPlus`. -/
theorem interfaceKernelPlus_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m n : SubtypePop) :
    interfaceKernelPlus P a m n = expWeightKernel P m n (a m + a n) := by rfl

/-- Synaptic interface kernel difference `W_{mn}^- - W_{mn}^+`. -/
def interfaceKernelDiff (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) : ℝ :=
  interfaceKernelMinus P a m n - interfaceKernelPlus P a m n

/-- Unfolds `interfaceKernelDiff`. -/
theorem interfaceKernelDiff_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m n : SubtypePop) :
    interfaceKernelDiff P a m n = interfaceKernelMinus P a m n - interfaceKernelPlus P a m n := by
  rfl

/-- Diagonal same-side interface weight `W_{mm}^-` equals the peak synaptic amplitude `A_{mm}`. -/
@[simp, grind =]
theorem interfaceKernelMinus_self (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m : SubtypePop) :
    interfaceKernelMinus P a m m = P.amp m m := by
  rw [interfaceKernelMinus_def, sub_self, expWeightKernel_zero]

/-- `interfaceKernelMinus` is nonnegative whenever `0 ≤ P.amp m n`. -/
theorem interfaceKernelMinus_nonneg {P : NeuralFieldParams} {m n : SubtypePop}
    (hA : 0 ≤ P.amp m n) (a : SubtypePop → ℝ) : 0 ≤ interfaceKernelMinus P a m n :=
  expWeightKernel_nonneg hA (a m - a n)

/-- `interfaceKernelPlus` is nonnegative whenever `0 ≤ P.amp m n`. -/
theorem interfaceKernelPlus_nonneg {P : NeuralFieldParams} {m n : SubtypePop}
    (hA : 0 ≤ P.amp m n) (a : SubtypePop → ℝ) : 0 ≤ interfaceKernelPlus P a m n :=
  expWeightKernel_nonneg hA (a m + a n)

/-- Same-side coupling meets or exceeds opposite-side coupling (`0 ≤ W_{mn}^- - W_{mn}^+`)
for nonnegative amplitudes, positive spatial scales, and nonnegative half-widths. -/
theorem interfaceKernelDiff_nonneg {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    {m n : SubtypePop} (hA : 0 ≤ P.amp m n) (hσ : 0 < P.scale m n)
    (ha : 0 ≤ a m ∧ 0 ≤ a n) : 0 ≤ interfaceKernelDiff P a m n := by
  rw [interfaceKernelDiff_def, interfaceKernelMinus_def, interfaceKernelPlus_def,
    expWeightKernel_def, expWeightKernel_def, sub_nonneg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
  have habs : |a m - a n| ≤ |a m + a n| := by
    rw [abs_of_nonneg (add_nonneg ha.1 ha.2)]
    exact abs_le.mpr ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩
  exact div_le_div_of_nonneg_right (neg_le_neg habs) hσ.le

/-- Strict positivity `0 < W_{mn}^- - W_{mn}^+` when `0 < A_{mn}`, `0 < \sigma_{mn}`, and both
half-widths `a_m, a_n` are strictly positive. -/
theorem interfaceKernelDiff_pos {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    {m n : SubtypePop} (hA : 0 < P.amp m n) (hσ : 0 < P.scale m n)
    (ha : 0 < a m ∧ 0 < a n) : 0 < interfaceKernelDiff P a m n := by
  rw [interfaceKernelDiff_def, interfaceKernelMinus_def, interfaceKernelPlus_def,
    expWeightKernel_def, expWeightKernel_def, sub_pos]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hA
  have habs : |a m - a n| < |a m + a n| := by
    rw [abs_of_pos (add_pos ha.1 ha.2)]
    exact abs_lt.mpr ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩
  exact div_lt_div_of_pos_right (neg_lt_neg habs) hσ

/-- Expresses `U_m'(a_m)` directly as `-∑_n \mathrm{popSign}(n) (W_{mn}^- - W_{mn}^+)`. -/
theorem deriv_stationaryBumpProfile_at_halfwidth_eq_neg_sum (P : NeuralFieldParams)
    (a : SubtypePop → ℝ) (m : SubtypePop) :
    deriv (stationaryBumpProfile P a m) (a m) =
      -∑ n : SubtypePop, popSign n * interfaceKernelDiff P a m n := by
  rw [deriv_stationaryBumpProfile_at_halfwidth]
  rfl

/-- When `U_m'(a_m) ≤ 0`, `interfaceSlopeAbs P a m` equals
`∑_n \mathrm{popSign}(n) (W_{mn}^- - W_{mn}^+)`. -/
theorem interfaceSlopeAbs_eq_sum_of_deriv_nonpos {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    {m : SubtypePop} (h : deriv (stationaryBumpProfile P a m) (a m) ≤ 0) :
    interfaceSlopeAbs P a m = ∑ n : SubtypePop, popSign n * interfaceKernelDiff P a m n := by
  rw [interfaceSlopeAbs_eq_neg_deriv_of_nonpos h,
    deriv_stationaryBumpProfile_at_halfwidth_eq_neg_sum, neg_neg]

/-- `stationaryBumpProfile` depends only on synaptic amplitudes and spatial scales, not on membrane
time constants `P.tau`. -/
theorem stationaryBumpProfile_congr_tau {P₁ P₂ : NeuralFieldParams} (hamp : P₁.amp = P₂.amp)
    (hscale : P₁.scale = P₂.scale) (a : SubtypePop → ℝ) :
    stationaryBumpProfile P₁ a = stationaryBumpProfile P₂ a := by
  ext m x
  rw [stationaryBumpProfile_def, stationaryBumpProfile_def]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg _ (intervalIntegral.integral_congr fun y _ ↦ ?_)
  simp [expWeightKernel_def, hamp, hscale]

/-- `interfaceSlopeAbs` is independent of membrane time constants `P.tau`. -/
theorem interfaceSlopeAbs_congr_tau {P₁ P₂ : NeuralFieldParams} (hamp : P₁.amp = P₂.amp)
    (hscale : P₁.scale = P₂.scale) (a : SubtypePop → ℝ) (n : SubtypePop) :
    interfaceSlopeAbs P₁ a n = interfaceSlopeAbs P₂ a n := by
  rw [interfaceSlopeAbs_def, interfaceSlopeAbs_def, stationaryBumpProfile_congr_tau hamp hscale]

/-- `interfaceKernelMinus` is independent of membrane time constants `P.tau`. -/
theorem interfaceKernelMinus_congr_tau {P₁ P₂ : NeuralFieldParams} (hamp : P₁.amp = P₂.amp)
    (hscale : P₁.scale = P₂.scale) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    interfaceKernelMinus P₁ a m n = interfaceKernelMinus P₂ a m n := by
  simp [interfaceKernelMinus_def, expWeightKernel_def, hamp, hscale]

/-- `interfaceKernelPlus` is independent of membrane time constants `P.tau`. -/
theorem interfaceKernelPlus_congr_tau {P₁ P₂ : NeuralFieldParams} (hamp : P₁.amp = P₂.amp)
    (hscale : P₁.scale = P₂.scale) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    interfaceKernelPlus P₁ a m n = interfaceKernelPlus P₂ a m n := by
  simp [interfaceKernelPlus_def, expWeightKernel_def, hamp, hscale]

/-- `interfaceKernelDiff` is independent of membrane time constants `P.tau`. -/
theorem interfaceKernelDiff_congr_tau {P₁ P₂ : NeuralFieldParams} (hamp : P₁.amp = P₂.amp)
    (hscale : P₁.scale = P₂.scale) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    interfaceKernelDiff P₁ a m n = interfaceKernelDiff P₂ a m n := by
  rw [interfaceKernelDiff_def, interfaceKernelDiff_def,
    interfaceKernelMinus_congr_tau hamp hscale, interfaceKernelPlus_congr_tau hamp hscale]

/-- Same-side interface interaction coefficient
`K_{mn}^- = \mathrm{popSign}(n) (W_{mn}^- / |U_n'(a_n)|)`. -/
def interfaceCoeffMinus (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) : ℝ :=
  popSign n * (interfaceKernelMinus P a m n / interfaceSlopeAbs P a n)

/-- Unfolds `interfaceCoeffMinus`. -/
theorem interfaceCoeffMinus_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m n : SubtypePop) :
    interfaceCoeffMinus P a m n =
      popSign n * (interfaceKernelMinus P a m n / interfaceSlopeAbs P a n) := by rfl

/-- Opposite-side interface interaction coefficient
`K_{mn}^+ = \mathrm{popSign}(n) (W_{mn}^+ / |U_n'(a_n)|)`. -/
def interfaceCoeffPlus (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) : ℝ :=
  popSign n * (interfaceKernelPlus P a m n / interfaceSlopeAbs P a n)

/-- Unfolds `interfaceCoeffPlus`. -/
theorem interfaceCoeffPlus_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m n : SubtypePop) :
    interfaceCoeffPlus P a m n =
      popSign n * (interfaceKernelPlus P a m n / interfaceSlopeAbs P a n) := by rfl

/-- Explicit exponential form of `interfaceCoeffMinus`:
`K_{mn}^- = \chi_n (A_{mn} / |U_n'(a_n)|) \exp(-|a_m - a_n| / \sigma_{mn})`. -/
theorem interfaceCoeffMinus_eq_exp (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m n : SubtypePop) :
    interfaceCoeffMinus P a m n =
      popSign n * (P.amp m n / interfaceSlopeAbs P a n) *
        Real.exp (-|a m - a n| / P.scale m n) := by
  rw [interfaceCoeffMinus_def, interfaceKernelMinus_def, expWeightKernel_def]
  ring

/-- Explicit exponential form of `interfaceCoeffPlus`:
`K_{mn}^+ = \chi_n (A_{mn} / |U_n'(a_n)|) \exp(-|a_m + a_n| / \sigma_{mn})`. -/
theorem interfaceCoeffPlus_eq_exp (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m n : SubtypePop) :
    interfaceCoeffPlus P a m n =
      popSign n * (P.amp m n / interfaceSlopeAbs P a n) *
        Real.exp (-|a m + a n| / P.scale m n) := by
  rw [interfaceCoeffPlus_def, interfaceKernelPlus_def, expWeightKernel_def]
  ring

/-- `interfaceCoeffMinus` is independent of membrane time constants `P.tau`. -/
theorem interfaceCoeffMinus_congr_tau {P₁ P₂ : NeuralFieldParams} (hamp : P₁.amp = P₂.amp)
    (hscale : P₁.scale = P₂.scale) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    interfaceCoeffMinus P₁ a m n = interfaceCoeffMinus P₂ a m n := by
  rw [interfaceCoeffMinus_def, interfaceCoeffMinus_def,
    interfaceKernelMinus_congr_tau hamp hscale, interfaceSlopeAbs_congr_tau hamp hscale]

/-- `interfaceCoeffPlus` is independent of membrane time constants `P.tau`. -/
theorem interfaceCoeffPlus_congr_tau {P₁ P₂ : NeuralFieldParams} (hamp : P₁.amp = P₂.amp)
    (hscale : P₁.scale = P₂.scale) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    interfaceCoeffPlus P₁ a m n = interfaceCoeffPlus P₂ a m n := by
  rw [interfaceCoeffPlus_def, interfaceCoeffPlus_def,
    interfaceKernelPlus_congr_tau hamp hscale, interfaceSlopeAbs_congr_tau hamp hscale]

/-- Termwise slope-cancellation identity: whenever `|U_n'(a_n)| ≠ 0`,
`(K_{mn}^- - K_{mn}^+) |U_n'(a_n)| = \mathrm{popSign}(n) (W_{mn}^- - W_{mn}^+)`. -/
theorem interfaceCoeff_sub_mul_slope {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (m : SubtypePop) {n : SubtypePop} (hs : interfaceSlopeAbs P a n ≠ 0) :
    (interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n) * interfaceSlopeAbs P a n =
      popSign n * interfaceKernelDiff P a m n := by
  rw [interfaceCoeffMinus_def, interfaceCoeffPlus_def, interfaceKernelDiff_def]
  field_simp

/-- General slope-cancellation sum identity: whenever all interface slopes are nonzero,
`∑_n (K_{mn}^- - K_{mn}^+) |U_n'(a_n)| = -U_m'(a_m)`. -/
theorem sum_interfaceCoeff_sub_mul_slope_eq_neg_deriv {P : NeuralFieldParams}
    {a : SubtypePop → ℝ} (hs : ∀ n, interfaceSlopeAbs P a n ≠ 0) (m : SubtypePop) :
    ∑ n : SubtypePop,
        (interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n) * interfaceSlopeAbs P a n =
      -deriv (stationaryBumpProfile P a m) (a m) := by
  rw [deriv_stationaryBumpProfile_at_halfwidth_eq_neg_sum, neg_neg]
  exact Finset.sum_congr rfl fun n _ ↦ interfaceCoeff_sub_mul_slope m (hs n)

/-- Key translational cancellation identity: when every population crosses its right interface
downward transversely (`U_n'(a_n) < 0`),
`∑_n (K_{mn}^- - K_{mn}^+) |U_n'(a_n)| = |U_m'(a_m)|`. -/
theorem sum_interfaceCoeff_sub_mul_slope {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0) (m : SubtypePop) :
    ∑ n : SubtypePop,
        (interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n) * interfaceSlopeAbs P a n =
      interfaceSlopeAbs P a m := by
  have hs : ∀ n, interfaceSlopeAbs P a n ≠ 0 :=
    fun n ↦ interfaceSlopeAbs_ne_zero_iff.mpr (hderiv n).ne
  rw [sum_interfaceCoeff_sub_mul_slope_eq_neg_deriv hs m,
    interfaceSlopeAbs_eq_neg_deriv_of_neg (hderiv m)]

/-! ### Distributional firing-rate linearization, spatial operator `\mathcal{L}`, and nullmode -/

/-- Real distributional convolution term generated by pairing `w_{mn}(x - y)` against
`f'(U_n(y)) \psi_n(y) = |U_n'(a_n)|⁻¹ (\delta(y - a_n) + \delta(y + a_n)) \psi_n(y)`. -/
def interfaceDistEval (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop)
    (x : ℝ) (ψ_pos ψ_neg : ℝ) : ℝ :=
  popSign n * (P.amp m n / interfaceSlopeAbs P a n) *
    (Real.exp (-|x - a n| / P.scale m n) * ψ_pos +
      Real.exp (-|x + a n| / P.scale m n) * ψ_neg)

/-- Unfolds `interfaceDistEval`. -/
theorem interfaceDistEval_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop)
    (x : ℝ) (ψ_pos ψ_neg : ℝ) :
    interfaceDistEval P a m n x ψ_pos ψ_neg =
      popSign n * (P.amp m n / interfaceSlopeAbs P a n) *
        (Real.exp (-|x - a n| / P.scale m n) * ψ_pos +
          Real.exp (-|x + a n| / P.scale m n) * ψ_neg) := by rfl

/-- Expresses `interfaceDistEval` directly in terms of `expWeightKernel` at `x ∓ a_n`. -/
theorem interfaceDistEval_eq_expWeightKernel (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m n : SubtypePop) (x : ℝ) (ψ_pos ψ_neg : ℝ) :
    interfaceDistEval P a m n x ψ_pos ψ_neg =
      (popSign n / interfaceSlopeAbs P a n) *
        (expWeightKernel P m n (x - a n) * ψ_pos + expWeightKernel P m n (x + a n) * ψ_neg) := by
  rw [interfaceDistEval_def, expWeightKernel_def, expWeightKernel_def]
  ring

/-- Spatial reflection swaps the `+a_n` and `-a_n` interface inputs in `interfaceDistEval`. -/
theorem interfaceDistEval_neg_x (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop)
    (x : ℝ) (ψ_pos ψ_neg : ℝ) :
    interfaceDistEval P a m n (-x) ψ_pos ψ_neg =
      interfaceDistEval P a m n x ψ_neg ψ_pos := by
  rw [interfaceDistEval_eq_expWeightKernel, interfaceDistEval_eq_expWeightKernel,
    show -x - a n = -(x + a n) by ring, show -x + a n = -(x - a n) by ring,
    expWeightKernel_neg, expWeightKernel_neg]
  ring

/-- Evaluating `interfaceDistEval` at the right interface `x = a_m` yields
`K_{mn}^- \psi_n^+ + K_{mn}^+ \psi_n^-`. -/
@[simp, grind =]
theorem interfaceDistEval_at_pos (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop)
    (ψ_pos ψ_neg : ℝ) :
    interfaceDistEval P a m n (a m) ψ_pos ψ_neg =
      interfaceCoeffMinus P a m n * ψ_pos + interfaceCoeffPlus P a m n * ψ_neg := by
  rw [interfaceDistEval_eq_expWeightKernel, interfaceCoeffMinus_def, interfaceCoeffPlus_def,
    interfaceKernelMinus_def, interfaceKernelPlus_def]
  ring

/-- Evaluating `interfaceDistEval` at the left interface `x = -a_m` yields
`K_{mn}^- \psi_n^- + K_{mn}^+ \psi_n^+`. -/
@[simp, grind =]
theorem interfaceDistEval_at_neg (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop)
    (ψ_pos ψ_neg : ℝ) :
    interfaceDistEval P a m n (-a m) ψ_pos ψ_neg =
      interfaceCoeffMinus P a m n * ψ_neg + interfaceCoeffPlus P a m n * ψ_pos := by
  rw [interfaceDistEval_neg_x, interfaceDistEval_at_pos]

/-- Complex-valued distributional interface evaluation supporting complex eigenvalues and Hopf
oscillatory modes. -/
def interfaceDistEvalC (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop)
    (x : ℝ) (ψ_pos ψ_neg : ℂ) : ℂ :=
  ((popSign n * (P.amp m n / interfaceSlopeAbs P a n) : ℝ) : ℂ) *
    ((Real.exp (-|x - a n| / P.scale m n) : ℂ) * ψ_pos +
      (Real.exp (-|x + a n| / P.scale m n) : ℂ) * ψ_neg)

/-- Unfolds `interfaceDistEvalC`. -/
theorem interfaceDistEvalC_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop)
    (x : ℝ) (ψ_pos ψ_neg : ℂ) :
    interfaceDistEvalC P a m n x ψ_pos ψ_neg =
      ((popSign n * (P.amp m n / interfaceSlopeAbs P a n) : ℝ) : ℂ) *
        ((Real.exp (-|x - a n| / P.scale m n) : ℂ) * ψ_pos +
          (Real.exp (-|x + a n| / P.scale m n) : ℂ) * ψ_neg) := by rfl

/-- Expresses `interfaceDistEvalC` in terms of `expWeightKernel` at `x ∓ a_n`. -/
theorem interfaceDistEvalC_eq_expWeightKernel (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m n : SubtypePop) (x : ℝ) (ψ_pos ψ_neg : ℂ) :
    interfaceDistEvalC P a m n x ψ_pos ψ_neg =
      ((popSign n / interfaceSlopeAbs P a n : ℝ) : ℂ) *
        ((expWeightKernel P m n (x - a n) : ℂ) * ψ_pos +
          (expWeightKernel P m n (x + a n) : ℂ) * ψ_neg) := by
  rw [interfaceDistEvalC_def, expWeightKernel_def, expWeightKernel_def]
  push_cast
  ring

/-- `interfaceDistEvalC` restricts to `interfaceDistEval` on real interface amplitudes. -/
@[simp, grind =]
theorem interfaceDistEvalC_ofReal (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop)
    (x : ℝ) (ψ_pos ψ_neg : ℝ) :
    interfaceDistEvalC P a m n x (ψ_pos : ℂ) (ψ_neg : ℂ) =
      (interfaceDistEval P a m n x ψ_pos ψ_neg : ℂ) := by
  rw [interfaceDistEvalC_def, interfaceDistEval_def]
  push_cast
  rfl

/-- Spatial reflection swaps the `+a_n` and `-a_n` interface inputs in `interfaceDistEvalC`. -/
theorem interfaceDistEvalC_neg_x (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop)
    (x : ℝ) (ψ_pos ψ_neg : ℂ) :
    interfaceDistEvalC P a m n (-x) ψ_pos ψ_neg =
      interfaceDistEvalC P a m n x ψ_neg ψ_pos := by
  rw [interfaceDistEvalC_eq_expWeightKernel, interfaceDistEvalC_eq_expWeightKernel,
    show -x - a n = -(x + a n) by ring, show -x + a n = -(x - a n) by ring,
    expWeightKernel_neg, expWeightKernel_neg]
  ring

/-- Evaluating `interfaceDistEvalC` at `x = a_m` yields `K_{mn}^- \psi_n^+ + K_{mn}^+ \psi_n^-`. -/
@[simp, grind =]
theorem interfaceDistEvalC_at_pos (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop)
    (ψ_pos ψ_neg : ℂ) :
    interfaceDistEvalC P a m n (a m) ψ_pos ψ_neg =
      (interfaceCoeffMinus P a m n : ℂ) * ψ_pos + (interfaceCoeffPlus P a m n : ℂ) * ψ_neg := by
  rw [interfaceDistEvalC_eq_expWeightKernel, interfaceCoeffMinus_def, interfaceCoeffPlus_def,
    interfaceKernelMinus_def, interfaceKernelPlus_def]
  push_cast
  ring

/-- Evaluating `interfaceDistEvalC` at `x = -a_m` yields `K_{mn}^- \psi_n^- + K_{mn}^+ \psi_n^+`. -/
@[simp, grind =]
theorem interfaceDistEvalC_at_neg (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop)
    (ψ_pos ψ_neg : ℂ) :
    interfaceDistEvalC P a m n (-a m) ψ_pos ψ_neg =
      (interfaceCoeffMinus P a m n : ℂ) * ψ_neg + (interfaceCoeffPlus P a m n : ℂ) * ψ_pos := by
  rw [interfaceDistEvalC_neg_x, interfaceDistEvalC_at_pos]

/-- Real linearized deterministic spatial operator `\mathcal{L}` about the symmetric stationary bump
with half-widths `a`, acting on perturbations `\psi : SubtypePop → ℝ → ℝ`. -/
def linearPerturbOp (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (ψ : SubtypePop → ℝ → ℝ) (m : SubtypePop) (x : ℝ) : ℝ :=
  -ψ m x + ∑ n : SubtypePop, interfaceDistEval P a m n x (ψ n (a n)) (ψ n (-a n))

/-- Unfolds `linearPerturbOp`. -/
theorem linearPerturbOp_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (ψ : SubtypePop → ℝ → ℝ) (m : SubtypePop) (x : ℝ) :
    linearPerturbOp P a ψ m x =
      -ψ m x + ∑ n : SubtypePop, interfaceDistEval P a m n x (ψ n (a n)) (ψ n (-a n)) := by rfl

/-- Explicit three-population expansion of `linearPerturbOp` into excitatory minus PV and SST
interface contributions. -/
theorem linearPerturbOp_eq_three_terms (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (ψ : SubtypePop → ℝ → ℝ) (m : SubtypePop) (x : ℝ) :
    linearPerturbOp P a ψ m x =
      -ψ m x +
        (P.amp m .exc / interfaceSlopeAbs P a .exc) *
          (Real.exp (-|x - a .exc| / P.scale m .exc) * ψ .exc (a .exc) +
            Real.exp (-|x + a .exc| / P.scale m .exc) * ψ .exc (-a .exc)) -
        (P.amp m .pv / interfaceSlopeAbs P a .pv) *
          (Real.exp (-|x - a .pv| / P.scale m .pv) * ψ .pv (a .pv) +
            Real.exp (-|x + a .pv| / P.scale m .pv) * ψ .pv (-a .pv)) -
        (P.amp m .sst / interfaceSlopeAbs P a .sst) *
          (Real.exp (-|x - a .sst| / P.scale m .sst) * ψ .sst (a .sst) +
            Real.exp (-|x + a .sst| / P.scale m .sst) * ψ .sst (-a .sst)) := by
  rw [linearPerturbOp_def, sum_subtypePop]
  simp only [interfaceDistEval_def, popSign_exc, popSign_pv, popSign_sst]
  ring

/-- `linearPerturbOp` vanishes on the zero perturbation. -/
@[simp, grind =]
theorem linearPerturbOp_zero (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) : linearPerturbOp P a 0 m x = 0 := by
  simp [linearPerturbOp_def, interfaceDistEval_def]

/-- `linearPerturbOp` is additive in the perturbation `\psi`. -/
theorem linearPerturbOp_add (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (ψ₁ ψ₂ : SubtypePop → ℝ → ℝ) (m : SubtypePop) (x : ℝ) :
    linearPerturbOp P a (ψ₁ + ψ₂) m x =
      linearPerturbOp P a ψ₁ m x + linearPerturbOp P a ψ₂ m x := by
  simp only [linearPerturbOp_def, Pi.add_apply]
  have hsum : (∑ n : SubtypePop,
      interfaceDistEval P a m n x (ψ₁ n (a n) + ψ₂ n (a n)) (ψ₁ n (-a n) + ψ₂ n (-a n))) =
      ∑ n : SubtypePop,
        (interfaceDistEval P a m n x (ψ₁ n (a n)) (ψ₁ n (-a n)) +
          interfaceDistEval P a m n x (ψ₂ n (a n)) (ψ₂ n (-a n))) :=
    Finset.sum_congr rfl fun n _ ↦ by simp only [interfaceDistEval_def]; ring
  rw [hsum, Finset.sum_add_distrib]
  ring

/-- `linearPerturbOp` is homogeneous with respect to real scalar multiplication. -/
theorem linearPerturbOp_smul (P : NeuralFieldParams) (a : SubtypePop → ℝ) (c : ℝ)
    (ψ : SubtypePop → ℝ → ℝ) (m : SubtypePop) (x : ℝ) :
    linearPerturbOp P a (c • ψ) m x = c * linearPerturbOp P a ψ m x := by
  simp only [linearPerturbOp_def, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ n : SubtypePop,
      interfaceDistEval P a m n x (c * ψ n (a n)) (c * ψ n (-a n))) =
      ∑ n : SubtypePop, c * interfaceDistEval P a m n x (ψ n (a n)) (ψ n (-a n)) :=
    Finset.sum_congr rfl fun n _ ↦ by simp only [interfaceDistEval_def]; ring
  rw [hsum, ← Finset.mul_sum]
  ring

/-- Complex linearized spatial operator `\mathcal{L}` acting on `\psi : SubtypePop → ℝ → ℂ`. -/
def linearPerturbOpC (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (ψ : SubtypePop → ℝ → ℂ) (m : SubtypePop) (x : ℝ) : ℂ :=
  -ψ m x + ∑ n : SubtypePop, interfaceDistEvalC P a m n x (ψ n (a n)) (ψ n (-a n))

/-- Unfolds `linearPerturbOpC`. -/
theorem linearPerturbOpC_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (ψ : SubtypePop → ℝ → ℂ) (m : SubtypePop) (x : ℝ) :
    linearPerturbOpC P a ψ m x =
      -ψ m x + ∑ n : SubtypePop, interfaceDistEvalC P a m n x (ψ n (a n)) (ψ n (-a n)) := by rfl

/-- `linearPerturbOpC` restricts to `linearPerturbOp` on real perturbations. -/
theorem linearPerturbOpC_ofReal (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (ψ : SubtypePop → ℝ → ℝ) (m : SubtypePop) (x : ℝ) :
    linearPerturbOpC P a (fun n y ↦ (ψ n y : ℂ)) m x = (linearPerturbOp P a ψ m x : ℂ) := by
  rw [linearPerturbOpC_def, linearPerturbOp_def]
  push_cast
  simp only [interfaceDistEvalC_ofReal]

/-- `linearPerturbOpC` vanishes on the zero perturbation. -/
@[simp, grind =]
theorem linearPerturbOpC_zero (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m : SubtypePop) (x : ℝ) : linearPerturbOpC P a 0 m x = 0 := by
  simp [linearPerturbOpC_def, interfaceDistEvalC_def]

/-- Real spatial eigenvalue equation equivalence: `\mathcal{L}\psi_m(x) = \tau_m \mu \psi_m(x)`
holds if and only if `(1 + \tau_m \mu)\psi_m(x) = \sum_n \mathrm{interfaceDistEval}_n`. -/
theorem linearPerturbOp_eq_smul_iff (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (ψ : SubtypePop → ℝ → ℝ) (μ : ℝ) (m : SubtypePop) (x : ℝ) :
    linearPerturbOp P a ψ m x = P.tau m * μ * ψ m x ↔
      (1 + P.tau m * μ) * ψ m x =
        ∑ n : SubtypePop, interfaceDistEval P a m n x (ψ n (a n)) (ψ n (-a n)) := by
  rw [linearPerturbOp_def]
  constructor <;> intro h <;> linarith

/-- Complex spatial eigenvalue equation equivalence: `\mathcal{L}\psi_m(x) = \tau_m z \psi_m(x)`
holds if and only if `(1 + \tau_m z)\psi_m(x) = \sum_n \mathrm{interfaceDistEvalC}_n`. -/
theorem linearPerturbOpC_eq_smul_iff (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (ψ : SubtypePop → ℝ → ℂ) (z : ℂ) (m : SubtypePop) (x : ℝ) :
    linearPerturbOpC P a ψ m x = (P.tau m : ℂ) * z * ψ m x ↔
      (1 + (P.tau m : ℂ) * z) * ψ m x =
        ∑ n : SubtypePop, interfaceDistEvalC P a m n x (ψ n (a n)) (ψ n (-a n)) := by
  rw [linearPerturbOpC_def]
  constructor <;> intro h
  · linear_combination -h
  · linear_combination -h

/-- Separable spatiotemporal perturbation equivalence: `\Psi_n(x, t) = \psi_n(x) e^{\mu t}` solves
`\tau_m \partial_t \Psi_m = \mathcal{L}\Psi_m` for all `(m, x, t)` if and only if `\psi` solves the
spatial eigenvalue equation `\mathcal{L}\psi_m(x) = \tau_m \mu \psi_m(x)`. -/
theorem separablePerturb_deriv_eq_linearPerturbOp_iff (P : NeuralFieldParams)
    (a : SubtypePop → ℝ) (ψ : SubtypePop → ℝ → ℝ) (μ : ℝ) :
    (∀ m x t, P.tau m * deriv (fun s ↦ ψ m x * Real.exp (μ * s)) t =
      linearPerturbOp P a (fun n y ↦ ψ n y * Real.exp (μ * t)) m x) ↔
      ∀ m x, linearPerturbOp P a ψ m x = P.tau m * μ * ψ m x := by
  have hd (m : SubtypePop) (x t : ℝ) :
      deriv (fun s ↦ ψ m x * Real.exp (μ * s)) t = ψ m x * (μ * Real.exp (μ * t)) :=
    ((((hasDerivAt_id t).const_mul μ).exp.const_mul (ψ m x)).congr_deriv
      (by simp only [id_eq]; ring)).deriv
  have hscale (m : SubtypePop) (x t : ℝ) :
      linearPerturbOp P a (fun n y ↦ ψ n y * Real.exp (μ * t)) m x =
        Real.exp (μ * t) * linearPerturbOp P a ψ m x := by
    have heq : (fun n y ↦ ψ n y * Real.exp (μ * t)) = Real.exp (μ * t) • ψ := by
      ext n y; simp [mul_comm]
    rw [heq, linearPerturbOp_smul]
  constructor
  · intro h m x
    have h0 := h m x 0
    rw [hd, hscale] at h0
    simp only [mul_zero, Real.exp_zero, mul_one, one_mul] at h0
    linarith
  · intro h m x t
    rw [hd, hscale, h m x]
    ring

/-- Spatial reconstruction of a full eigenfunction `\psi : SubtypePop → ℝ → ℂ` from its six
interface values `(\psi^+, \psi^-)` when `1 + \tau_m z \ne 0`. -/
def spatialEigenExtension (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ)
    (ψ_pos ψ_neg : SubtypePop → ℂ) (m : SubtypePop) (x : ℝ) : ℂ :=
  (1 + (P.tau m : ℂ) * z)⁻¹ *
    ∑ n : SubtypePop, interfaceDistEvalC P a m n x (ψ_pos n) (ψ_neg n)

/-- Unfolds `spatialEigenExtension`. -/
theorem spatialEigenExtension_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ)
    (ψ_pos ψ_neg : SubtypePop → ℂ) (m : SubtypePop) (x : ℝ) :
    spatialEigenExtension P a z ψ_pos ψ_neg m x =
      (1 + (P.tau m : ℂ) * z)⁻¹ *
        ∑ n : SubtypePop, interfaceDistEvalC P a m n x (ψ_pos n) (ψ_neg n) := by rfl

/-- Evaluating any spatial eigenfunction `\psi` of `\mathcal{L}` at the six threshold interfaces
`x = \pm a_m` yields a solution of the closed six-dimensional interface system. -/
theorem sixInterfaceEigen_of_spatialEigen {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    {ψ : SubtypePop → ℝ → ℂ} {z : ℂ}
    (hψ : ∀ m x, linearPerturbOpC P a ψ m x = (P.tau m : ℂ) * z * ψ m x) :
    (∀ m, 0 = -(1 + (P.tau m : ℂ) * z) * ψ m (a m) +
        ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ n (a n) +
          (interfaceCoeffPlus P a m n : ℂ) * ψ n (-a n))) ∧
      (∀ m, 0 = -(1 + (P.tau m : ℂ) * z) * ψ m (-a m) +
        ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ n (-a n) +
          (interfaceCoeffPlus P a m n : ℂ) * ψ n (a n))) := by
  constructor <;> intro m
  · have hpos := (linearPerturbOpC_eq_smul_iff P a ψ z m (a m)).mp (hψ m (a m))
    simp only [interfaceDistEvalC_at_pos] at hpos
    linear_combination hpos
  · have hneg := (linearPerturbOpC_eq_smul_iff P a ψ z m (-a m)).mp (hψ m (-a m))
    simp only [interfaceDistEvalC_at_neg] at hneg
    linear_combination hneg

/-- Exact equivalence and unique extension between the closed six-dimensional interface eigenvalue
equations and the full spatial eigenvalue problem `\mathcal{L}\psi_m(x) = \tau_m z \psi_m(x)`
whenever `1 + \tau_m z \ne 0` for all populations `m`. -/
theorem sixInterfaceEigen_iff {P : NeuralFieldParams} {a : SubtypePop → ℝ} {z : ℂ}
    (hz : ∀ m, 1 + (P.tau m : ℂ) * z ≠ 0) (ψ_pos ψ_neg : SubtypePop → ℂ) :
    ((∀ m, 0 = -(1 + (P.tau m : ℂ) * z) * ψ_pos m +
        ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_pos n +
          (interfaceCoeffPlus P a m n : ℂ) * ψ_neg n)) ∧
      (∀ m, 0 = -(1 + (P.tau m : ℂ) * z) * ψ_neg m +
        ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_neg n +
          (interfaceCoeffPlus P a m n : ℂ) * ψ_pos n))) ↔
      ∃! ψ : SubtypePop → ℝ → ℂ,
        (∀ m x, linearPerturbOpC P a ψ m x = (P.tau m : ℂ) * z * ψ m x) ∧
          (∀ n, ψ n (a n) = ψ_pos n) ∧ (∀ n, ψ n (-a n) = ψ_neg n) := by
  constructor
  · rintro ⟨hpos, hneg⟩
    refine ⟨spatialEigenExtension P a z ψ_pos ψ_neg, ?_, ?_⟩
    · have hat_pos (m : SubtypePop) :
          spatialEigenExtension P a z ψ_pos ψ_neg m (a m) = ψ_pos m := by
        rw [spatialEigenExtension_def]
        simp only [interfaceDistEvalC_at_pos]
        have heq : (∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_pos n +
            (interfaceCoeffPlus P a m n : ℂ) * ψ_neg n)) =
            (1 + (P.tau m : ℂ) * z) * ψ_pos m := by linear_combination -(hpos m)
        rw [heq, inv_mul_cancel_left₀ (hz m)]
      have hat_neg (m : SubtypePop) :
          spatialEigenExtension P a z ψ_pos ψ_neg m (-a m) = ψ_neg m := by
        rw [spatialEigenExtension_def]
        simp only [interfaceDistEvalC_at_neg]
        have heq : (∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_neg n +
            (interfaceCoeffPlus P a m n : ℂ) * ψ_pos n)) =
            (1 + (P.tau m : ℂ) * z) * ψ_neg m := by linear_combination -(hneg m)
        rw [heq, inv_mul_cancel_left₀ (hz m)]
      refine ⟨fun m x ↦ ?_, hat_pos, hat_neg⟩
      rw [linearPerturbOpC_eq_smul_iff]
      simp only [hat_pos, hat_neg]
      rw [spatialEigenExtension_def, mul_inv_cancel_left₀ (hz m)]
    · rintro φ ⟨hφ, hφ_pos, hφ_neg⟩
      ext m x
      have h := (linearPerturbOpC_eq_smul_iff P a φ z m x).mp (hφ m x)
      simp only [hφ_pos, hφ_neg] at h
      rw [spatialEigenExtension_def, ← h, inv_mul_cancel_left₀ (hz m)]
  · rintro ⟨ψ, ⟨hψ, hψ_pos, hψ_neg⟩, _⟩
    have h6 := sixInterfaceEigen_of_spatialEigen hψ
    simpa only [hψ_pos, hψ_neg] using h6

/-- Exact translational nullmode of `\mathcal{L}`: when every population crosses its right
threshold interface downward transversely (`U_n'(a_n) < 0`), the spatial derivative profile
`(U_e', U_p', U_s')` lies in `\ker(\mathcal{L})` identically across all of `ℝ`. -/
theorem linearPerturbOp_deriv_stationaryBumpProfile {P : NeuralFieldParams}
    {a : SubtypePop → ℝ} (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0)
    (m : SubtypePop) (x : ℝ) :
    linearPerturbOp P a (fun n y ↦ deriv (stationaryBumpProfile P a n) y) m x = 0 := by
  rw [linearPerturbOp_def]
  have hterm (n : SubtypePop) :
      interfaceDistEval P a m n x (deriv (stationaryBumpProfile P a n) (a n))
          (deriv (stationaryBumpProfile P a n) (-a n)) =
        popSign n * (expWeightKernel P m n (x + a n) - expWeightKernel P m n (x - a n)) := by
    have hs_eq : interfaceSlopeAbs P a n = -deriv (stationaryBumpProfile P a n) (a n) :=
      interfaceSlopeAbs_eq_neg_deriv_of_neg (hderiv n)
    have hs_ne : interfaceSlopeAbs P a n ≠ 0 :=
      interfaceSlopeAbs_ne_zero_iff.mpr (hderiv n).ne
    rw [interfaceDistEval_eq_expWeightKernel, deriv_stationaryBumpProfile_neg, ← hs_eq,
      show deriv (stationaryBumpProfile P a n) (a n) = -interfaceSlopeAbs P a n by linarith]
    field_simp
    ring
  simp_rw [hterm]
  rw [← deriv_stationaryBumpProfile]
  ring

/-- Complex version of `linearPerturbOp_deriv_stationaryBumpProfile`. -/
theorem linearPerturbOpC_deriv_stationaryBumpProfile {P : NeuralFieldParams}
    {a : SubtypePop → ℝ} (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0)
    (m : SubtypePop) (x : ℝ) :
    linearPerturbOpC P a (fun n y ↦ ((deriv (stationaryBumpProfile P a n) y : ℝ) : ℂ)) m x = 0 := by
  rw [linearPerturbOpC_ofReal, linearPerturbOp_deriv_stationaryBumpProfile hderiv,
    Complex.ofReal_zero]

/-- For any single-active-region symmetric line bump `U` with transverse threshold crossings
(`U_n'(a_n) ≠ 0`), `(U_e', U_p', U_s')` lies identically in `\ker(\mathcal{L})`. -/
theorem IsSymmetricLineBump.linearPerturbOp_deriv_eq_zero {P : NeuralFieldParams}
    {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} (hU : IsSymmetricLineBump P θ a U)
    (hne : ∀ n, deriv (U n) (a n) ≠ 0) (m : SubtypePop) (x : ℝ) :
    linearPerturbOp P a (fun n y ↦ deriv (U n) y) m x = 0 := by
  have heq : (fun n y ↦ deriv (U n) y) = fun n y ↦ deriv (stationaryBumpProfile P a n) y := by
    ext n y
    rw [funext (hU.eq_stationaryBumpProfile n)]
  rw [heq]
  refine linearPerturbOp_deriv_stationaryBumpProfile (fun n ↦ ?_) m x
  rw [← funext (hU.eq_stationaryBumpProfile n)]
  exact hU.deriv_at_halfwidth_lt_zero_of_ne_zero (hne n)

/-! ### 6D interface operator and exact odd/even (shift/scale) decomposition -/

/-- Complex `3 × 3` same-side minus opposite-side interface matrix `K^- - K^+ - (1 + \tau_m z) I`,
corresponding to `\mathbf{M}_{\mathrm{shift}}(z)` in the shifting (odd) subspace. -/
def shiftMatrix (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ) :
    Matrix SubtypePop SubtypePop ℂ :=
  Matrix.of fun m n ↦
    ((interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n : ℝ) : ℂ) -
      if m = n then 1 + (P.tau m : ℂ) * z else 0

/-- Unfolds `shiftMatrix`. -/
theorem shiftMatrix_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ) :
    shiftMatrix P a z = Matrix.of fun m n ↦
      ((interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n : ℝ) : ℂ) -
        if m = n then 1 + (P.tau m : ℂ) * z else 0 := by rfl

/-- Entrywise evaluation of `shiftMatrix`. -/
@[simp, grind =]
theorem shiftMatrix_apply (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ)
    (m n : SubtypePop) :
    shiftMatrix P a z m n =
      ((interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n : ℝ) : ℂ) -
        if m = n then 1 + (P.tau m : ℂ) * z else 0 := by rfl

/-- Complex `3 × 3` same-side plus opposite-side interface matrix `K^- + K^+ - (1 + \tau_m z) I`,
corresponding to `\mathbf{M}_{\mathrm{scale}}(z)` in the scaling (even) subspace. -/
def scaleMatrix (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ) :
    Matrix SubtypePop SubtypePop ℂ :=
  Matrix.of fun m n ↦
    ((interfaceCoeffMinus P a m n + interfaceCoeffPlus P a m n : ℝ) : ℂ) -
      if m = n then 1 + (P.tau m : ℂ) * z else 0

/-- Unfolds `scaleMatrix`. -/
theorem scaleMatrix_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ) :
    scaleMatrix P a z = Matrix.of fun m n ↦
      ((interfaceCoeffMinus P a m n + interfaceCoeffPlus P a m n : ℝ) : ℂ) -
        if m = n then 1 + (P.tau m : ℂ) * z else 0 := by rfl

/-- Entrywise evaluation of `scaleMatrix`. -/
@[simp, grind =]
theorem scaleMatrix_apply (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ)
    (m n : SubtypePop) :
    scaleMatrix P a z m n =
      ((interfaceCoeffMinus P a m n + interfaceCoeffPlus P a m n : ℝ) : ℂ) -
        if m = n then 1 + (P.tau m : ℂ) * z else 0 := by rfl

/-- Full `6 × 6` block interface matrix over `SubtypePop ⊕ SubtypePop` representing the linear
system for `(\psi^+, \psi^-)` with top-right/bottom-left coupling `K^+` and diagonal blocks
`K^- - \mathrm{diag}(1 + \tau_m z)`. -/
def sixInterfaceMatrix (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ) :
    Matrix (SubtypePop ⊕ SubtypePop) (SubtypePop ⊕ SubtypePop) ℂ :=
  let diagBlock : Matrix SubtypePop SubtypePop ℂ :=
    Matrix.of fun m n ↦
      (interfaceCoeffMinus P a m n : ℂ) - if m = n then 1 + (P.tau m : ℂ) * z else 0
  let offBlock : Matrix SubtypePop SubtypePop ℂ :=
    Matrix.of fun m n ↦ (interfaceCoeffPlus P a m n : ℂ)
  Matrix.fromBlocks diagBlock offBlock offBlock diagBlock

/-- Unfolds `sixInterfaceMatrix`. -/
theorem sixInterfaceMatrix_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ) :
    sixInterfaceMatrix P a z =
      Matrix.fromBlocks
        (Matrix.of fun m n ↦
          (interfaceCoeffMinus P a m n : ℂ) - if m = n then 1 + (P.tau m : ℂ) * z else 0)
        (Matrix.of fun m n ↦ (interfaceCoeffPlus P a m n : ℂ))
        (Matrix.of fun m n ↦ (interfaceCoeffPlus P a m n : ℂ))
        (Matrix.of fun m n ↦
          (interfaceCoeffMinus P a m n : ℂ) - if m = n then 1 + (P.tau m : ℂ) * z else 0) := by rfl

private lemma sixInterfaceMatrix_row_pos (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ)
    (ψ_pos ψ_neg : SubtypePop → ℂ) (m : SubtypePop) :
    (sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_neg) (Sum.inl m) =
      -(1 + (P.tau m : ℂ) * z) * ψ_pos m +
        ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_pos n +
          (interfaceCoeffPlus P a m n : ℂ) * ψ_neg n) := by
  have h1 : (sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_neg) (Sum.inl m) =
      ((Matrix.of fun r c : SubtypePop ↦
          (interfaceCoeffMinus P a r c : ℂ) - if r = c then 1 + (P.tau r : ℂ) * z else 0) *ᵥ
          ψ_pos) m +
        ((Matrix.of fun r c : SubtypePop ↦ (interfaceCoeffPlus P a r c : ℂ)) *ᵥ ψ_neg) m := by
    change (Matrix.fromBlocks _ _ _ _ *ᵥ Sum.elim ψ_pos ψ_neg) (Sum.inl m) = _
    rw [Matrix.fromBlocks_mulVec]
    rfl
  rw [h1]
  simp only [mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_add_distrib]
  ring

private lemma sixInterfaceMatrix_row_neg (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ)
    (ψ_pos ψ_neg : SubtypePop → ℂ) (m : SubtypePop) :
    (sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_neg) (Sum.inr m) =
      -(1 + (P.tau m : ℂ) * z) * ψ_neg m +
        ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_neg n +
          (interfaceCoeffPlus P a m n : ℂ) * ψ_pos n) := by
  have h1 : (sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_neg) (Sum.inr m) =
      ((Matrix.of fun r c : SubtypePop ↦ (interfaceCoeffPlus P a r c : ℂ)) *ᵥ ψ_pos) m +
        ((Matrix.of fun r c : SubtypePop ↦
          (interfaceCoeffMinus P a r c : ℂ) - if r = c then 1 + (P.tau r : ℂ) * z else 0) *ᵥ
          ψ_neg) m := by
    change (Matrix.fromBlocks _ _ _ _ *ᵥ Sum.elim ψ_pos ψ_neg) (Sum.inr m) = _
    rw [Matrix.fromBlocks_mulVec]
    rfl
  rw [h1]
  simp only [mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_add_distrib]
  ring

private lemma shiftMatrix_row (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ)
    (u : SubtypePop → ℂ) (m : SubtypePop) :
    (shiftMatrix P a z *ᵥ u) m =
      -(1 + (P.tau m : ℂ) * z) * u m +
        ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) -
          (interfaceCoeffPlus P a m n : ℂ)) * u n := by
  simp only [shiftMatrix_apply, mulVec, dotProduct, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.ofReal_sub]
  ring

private lemma scaleMatrix_row (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ)
    (u : SubtypePop → ℂ) (m : SubtypePop) :
    (scaleMatrix P a z *ᵥ u) m =
      -(1 + (P.tau m : ℂ) * z) * u m +
        ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) +
          (interfaceCoeffPlus P a m n : ℂ)) * u n := by
  simp only [scaleMatrix_apply, mulVec, dotProduct, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.ofReal_add]
  ring

/-- Equivalence between `sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_neg = 0` and the explicit
six interface equations for `(\psi^+, \psi^-)`. -/
theorem sixInterfaceMatrix_mulVec_eq_zero_iff (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (z : ℂ) (ψ_pos ψ_neg : SubtypePop → ℂ) :
    sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_neg = 0 ↔
      (∀ m, 0 = -(1 + (P.tau m : ℂ) * z) * ψ_pos m +
          ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_pos n +
            (interfaceCoeffPlus P a m n : ℂ) * ψ_neg n)) ∧
        (∀ m, 0 = -(1 + (P.tau m : ℂ) * z) * ψ_neg m +
          ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_neg n +
            (interfaceCoeffPlus P a m n : ℂ) * ψ_pos n)) := by
  rw [funext_iff]
  simp only [Pi.zero_apply, Sum.forall, sixInterfaceMatrix_row_pos, sixInterfaceMatrix_row_neg]
  exact ⟨fun ⟨hp, hn⟩ ↦ ⟨fun m ↦ (hp m).symm, fun m ↦ (hn m).symm⟩,
    fun ⟨hp, hn⟩ ↦ ⟨fun m ↦ (hp m).symm, fun m ↦ (hn m).symm⟩⟩

/-- Odd (shifting) reduction: for `\psi^- = -\psi^+`, the `6 × 6` interface system vanishes if and
only if `shiftMatrix P a z *ᵥ ψ⁺ = 0`. -/
theorem sixInterfaceMatrix_mulVec_odd_eq_zero_iff (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (z : ℂ) (ψ_pos : SubtypePop → ℂ) :
    sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos (-ψ_pos) = 0 ↔
      shiftMatrix P a z *ᵥ ψ_pos = 0 := by
  rw [sixInterfaceMatrix_mulVec_eq_zero_iff, funext_iff]
  simp only [Pi.zero_apply, Pi.neg_apply, shiftMatrix_row]
  have hsum_eq (m : SubtypePop) :
      (∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_pos n +
          (interfaceCoeffPlus P a m n : ℂ) * (-ψ_pos n))) =
        ∑ n : SubtypePop,
          ((interfaceCoeffMinus P a m n : ℂ) - (interfaceCoeffPlus P a m n : ℂ)) * ψ_pos n :=
    Finset.sum_congr rfl fun n _ ↦ by ring
  constructor
  · intro ⟨hp, _⟩ m
    have h := (hp m).symm
    rwa [hsum_eq] at h
  · intro h
    constructor <;> intro m
    · have hm := h m
      rw [← hsum_eq] at hm
      exact hm.symm
    · have hm := h m
      have hneg : -(1 + (P.tau m : ℂ) * z) * (-ψ_pos m) +
          ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * (-ψ_pos n) +
            (interfaceCoeffPlus P a m n : ℂ) * ψ_pos n) =
          -(-(1 + (P.tau m : ℂ) * z) * ψ_pos m +
            ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) -
              (interfaceCoeffPlus P a m n : ℂ)) * ψ_pos n) := by
        have hcongr : (∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * (-ψ_pos n) +
            (interfaceCoeffPlus P a m n : ℂ) * ψ_pos n)) =
            -∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) -
              (interfaceCoeffPlus P a m n : ℂ)) * ψ_pos n := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
        rw [hcongr]
        ring
      rw [hneg, hm, neg_zero]

/-- Even (scaling) reduction: for `\psi^- = \psi^+`, the `6 × 6` interface system vanishes if and
only if `scaleMatrix P a z *ᵥ ψ⁺ = 0`. -/
theorem sixInterfaceMatrix_mulVec_even_eq_zero_iff (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (z : ℂ) (ψ_pos : SubtypePop → ℂ) :
    sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_pos = 0 ↔
      scaleMatrix P a z *ᵥ ψ_pos = 0 := by
  rw [sixInterfaceMatrix_mulVec_eq_zero_iff, funext_iff]
  simp only [Pi.zero_apply, scaleMatrix_row]
  have hsum_eq (m : SubtypePop) :
      (∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_pos n +
          (interfaceCoeffPlus P a m n : ℂ) * ψ_pos n)) =
        ∑ n : SubtypePop,
          ((interfaceCoeffMinus P a m n : ℂ) + (interfaceCoeffPlus P a m n : ℂ)) * ψ_pos n :=
    Finset.sum_congr rfl fun n _ ↦ by ring
  constructor
  · intro ⟨hp, _⟩ m
    have h := (hp m).symm
    rwa [hsum_eq] at h
  · intro h
    have h' : ∀ m, 0 = -(1 + (P.tau m : ℂ) * z) * ψ_pos m +
        ∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_pos n +
          (interfaceCoeffPlus P a m n : ℂ) * ψ_pos n) := fun m ↦ by
      have hm := h m
      rw [← hsum_eq] at hm
      exact hm.symm
    exact ⟨h', h'⟩

/-- Direct-sum decomposition of any 6D interface eigenvector `(\psi^+, \psi^-)` into odd (shift)
and even (scale) parts: `Sum.elim ψ_pos ψ_neg ∈ ker(sixInterfaceMatrix)` if and only if
`((ψ⁺ - ψ⁻)/2) ∈ ker(shiftMatrix)` and `((ψ⁺ + ψ⁻)/2) ∈ ker(scaleMatrix)`. -/
theorem sixInterfaceMatrix_mulVec_eq_zero_iff_odd_even (P : NeuralFieldParams)
    (a : SubtypePop → ℝ) (z : ℂ) (ψ_pos ψ_neg : SubtypePop → ℂ) :
    sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_neg = 0 ↔
      shiftMatrix P a z *ᵥ (fun n ↦ (ψ_pos n - ψ_neg n) / 2) = 0 ∧
        scaleMatrix P a z *ᵥ (fun n ↦ (ψ_pos n + ψ_neg n) / 2) = 0 := by
  have hrow_sh (m : SubtypePop) :
      (shiftMatrix P a z *ᵥ (fun n ↦ (ψ_pos n - ψ_neg n) / 2)) m =
        ((sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_neg) (Sum.inl m) -
          (sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_neg) (Sum.inr m)) / 2 := by
    rw [shiftMatrix_row, sixInterfaceMatrix_row_pos, sixInterfaceMatrix_row_neg]
    have hsum : (∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) -
        (interfaceCoeffPlus P a m n : ℂ)) * ((ψ_pos n - ψ_neg n) / 2)) =
        ((∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_pos n +
            (interfaceCoeffPlus P a m n : ℂ) * ψ_neg n)) -
          (∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_neg n +
            (interfaceCoeffPlus P a m n : ℂ) * ψ_pos n))) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsum]
    ring
  have hrow_sc (m : SubtypePop) :
      (scaleMatrix P a z *ᵥ (fun n ↦ (ψ_pos n + ψ_neg n) / 2)) m =
        ((sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_neg) (Sum.inl m) +
          (sixInterfaceMatrix P a z *ᵥ Sum.elim ψ_pos ψ_neg) (Sum.inr m)) / 2 := by
    rw [scaleMatrix_row, sixInterfaceMatrix_row_pos, sixInterfaceMatrix_row_neg]
    have hsum : (∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) +
        (interfaceCoeffPlus P a m n : ℂ)) * ((ψ_pos n + ψ_neg n) / 2)) =
        ((∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_pos n +
            (interfaceCoeffPlus P a m n : ℂ) * ψ_neg n)) +
          (∑ n : SubtypePop, ((interfaceCoeffMinus P a m n : ℂ) * ψ_neg n +
            (interfaceCoeffPlus P a m n : ℂ) * ψ_pos n))) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsum]
    ring
  rw [funext_iff, funext_iff, funext_iff]
  simp only [Pi.zero_apply, Sum.forall, hrow_sh, hrow_sc]
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩ <;> simp [hp m, hn m]
  · rintro ⟨hsh, hsc⟩
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · linear_combination (hsc m) + (hsh m)
    · linear_combination (hsc m) - (hsh m)

/-- Exact determinant factorization of the `6 × 6` interface matrix into the product of the
`3 × 3` shifting and scaling determinants:
`det (sixInterfaceMatrix P a z) = det (shiftMatrix P a z) * det (scaleMatrix P a z)`. -/
theorem det_sixInterfaceMatrix (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ) :
    Matrix.det (sixInterfaceMatrix P a z) =
      Matrix.det (shiftMatrix P a z) * Matrix.det (scaleMatrix P a z) := by
  let A : Matrix SubtypePop SubtypePop ℂ := Matrix.of fun m n ↦
    (interfaceCoeffMinus P a m n : ℂ) - if m = n then 1 + (P.tau m : ℂ) * z else 0
  let B : Matrix SubtypePop SubtypePop ℂ := Matrix.of fun m n ↦
    (interfaceCoeffPlus P a m n : ℂ)
  let L : Matrix (SubtypePop ⊕ SubtypePop) (SubtypePop ⊕ SubtypePop) ℂ :=
    Matrix.fromBlocks 1 0 (-1) 1
  let R : Matrix (SubtypePop ⊕ SubtypePop) (SubtypePop ⊕ SubtypePop) ℂ :=
    Matrix.fromBlocks 1 0 1 1
  have hprod : L * sixInterfaceMatrix P a z * R = Matrix.fromBlocks (A + B) B 0 (A - B) := by
    have h6 : sixInterfaceMatrix P a z = Matrix.fromBlocks A B B A := rfl
    rw [h6]
    simp only [L, R, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, add_zero, zero_add]
    ext (i | i) (j | j) <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.zero_apply] <;> ring
  have hdetL : Matrix.det L = 1 := by simp [L]
  have hdetR : Matrix.det R = 1 := by simp [R]
  have hdetM : Matrix.det (L * sixInterfaceMatrix P a z * R) =
      Matrix.det (sixInterfaceMatrix P a z) := by
    rw [Matrix.det_mul, Matrix.det_mul, hdetL, hdetR, one_mul, mul_one]
  have hAB_sub : A - B = shiftMatrix P a z := by
    ext m n
    simp only [A, B, Matrix.sub_apply, Matrix.of_apply, shiftMatrix_apply, Complex.ofReal_sub]
    ring
  have hAB_add : A + B = scaleMatrix P a z := by
    ext m n
    simp only [A, B, Matrix.add_apply, Matrix.of_apply, scaleMatrix_apply, Complex.ofReal_add]
    ring
  rw [← hdetM, hprod, Matrix.det_fromBlocks_zero₂₁, hAB_add, hAB_sub, mul_comm]

/-! ### Generalized eigenvalue matrices, invariants, and translational zero mode -/

/-- Real `3 × 3` `\tau`-normalized shifting eigenvalue matrix
`\tau_m^{-1} (K_{mn}^- - K_{mn}^+ - \delta_{mn})`. -/
def shiftGenMatrixReal (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    Matrix SubtypePop SubtypePop ℝ :=
  Matrix.of fun m n ↦
    ((interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n) -
      if m = n then 1 else 0) / P.tau m

/-- Unfolds `shiftGenMatrixReal`. -/
theorem shiftGenMatrixReal_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    shiftGenMatrixReal P a = Matrix.of fun m n ↦
      ((interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n) -
        if m = n then 1 else 0) / P.tau m := by rfl

/-- Entrywise evaluation of `shiftGenMatrixReal`. -/
@[simp, grind =]
theorem shiftGenMatrixReal_apply (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m n : SubtypePop) :
    shiftGenMatrixReal P a m n =
      ((interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n) -
        if m = n then 1 else 0) / P.tau m := by rfl

/-- Complex `3 × 3` `\tau`-normalized shifting eigenvalue matrix. -/
def shiftGenMatrix (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    Matrix SubtypePop SubtypePop ℂ :=
  (shiftGenMatrixReal P a).map (algebraMap ℝ ℂ)

/-- Unfolds `shiftGenMatrix`. -/
theorem shiftGenMatrix_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    shiftGenMatrix P a = (shiftGenMatrixReal P a).map (algebraMap ℝ ℂ) := by rfl

/-- Entrywise evaluation of `shiftGenMatrix`. -/
@[simp, grind =]
theorem shiftGenMatrix_apply (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    shiftGenMatrix P a m n = (shiftGenMatrixReal P a m n : ℂ) := by rfl

/-- Real `3 × 3` `\tau`-normalized scaling eigenvalue matrix
`\tau_m^{-1} (K_{mn}^- + K_{mn}^+ - \delta_{mn})`. -/
def scaleGenMatrixReal (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    Matrix SubtypePop SubtypePop ℝ :=
  Matrix.of fun m n ↦
    ((interfaceCoeffMinus P a m n + interfaceCoeffPlus P a m n) -
      if m = n then 1 else 0) / P.tau m

/-- Unfolds `scaleGenMatrixReal`. -/
theorem scaleGenMatrixReal_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    scaleGenMatrixReal P a = Matrix.of fun m n ↦
      ((interfaceCoeffMinus P a m n + interfaceCoeffPlus P a m n) -
        if m = n then 1 else 0) / P.tau m := by rfl

/-- Entrywise evaluation of `scaleGenMatrixReal`. -/
@[simp, grind =]
theorem scaleGenMatrixReal_apply (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (m n : SubtypePop) :
    scaleGenMatrixReal P a m n =
      ((interfaceCoeffMinus P a m n + interfaceCoeffPlus P a m n) -
        if m = n then 1 else 0) / P.tau m := by rfl

/-- Complex `3 × 3` `\tau`-normalized scaling eigenvalue matrix. -/
def scaleGenMatrix (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    Matrix SubtypePop SubtypePop ℂ :=
  (scaleGenMatrixReal P a).map (algebraMap ℝ ℂ)

/-- Unfolds `scaleGenMatrix`. -/
theorem scaleGenMatrix_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) :
    scaleGenMatrix P a = (scaleGenMatrixReal P a).map (algebraMap ℝ ℂ) := by rfl

/-- Entrywise evaluation of `scaleGenMatrix`. -/
@[simp, grind =]
theorem scaleGenMatrix_apply (P : NeuralFieldParams) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    scaleGenMatrix P a m n = (scaleGenMatrixReal P a m n : ℂ) := by rfl

/-- Product of the three membrane time constants `\tau_e \tau_p \tau_s`. -/
def tauProd (P : NeuralFieldParams) : ℝ :=
  P.tau .exc * P.tau .pv * P.tau .sst

/-- Unfolds `tauProd`. -/
theorem tauProd_def (P : NeuralFieldParams) :
    tauProd P = P.tau .exc * P.tau .pv * P.tau .sst := by rfl

/-- `tauProd P` equals `∏ m : SubtypePop, P.tau m`. -/
theorem tauProd_eq_prod (P : NeuralFieldParams) : tauProd P = ∏ m : SubtypePop, P.tau m := by
  have huniv : (Finset.univ : Finset SubtypePop) = {.exc, .pv, .sst} := rfl
  rw [tauProd_def, huniv]
  simp [mul_assoc]

/-- Whenever all membrane time constants are nonzero, `tauProd P ≠ 0`. -/
theorem tauProd_ne_zero {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0) : tauProd P ≠ 0 :=
  mul_ne_zero (mul_ne_zero (hτ .exc) (hτ .pv)) (hτ .sst)

/-- Whenever all membrane time constants are strictly positive, `0 < tauProd P`. -/
theorem tauProd_pos {P : NeuralFieldParams} (hτ : ∀ m, 0 < P.tau m) : 0 < tauProd P :=
  mul_pos (mul_pos (hτ .exc) (hτ .pv)) (hτ .sst)

private lemma shiftMatrix_eq_diagonal_mul (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ)
    (hτ : ∀ m, P.tau m ≠ 0) :
    shiftMatrix P a z = Matrix.diagonal (fun m ↦ (P.tau m : ℂ)) *
      (shiftGenMatrix P a - z • (1 : Matrix SubtypePop SubtypePop ℂ)) := by
  ext m n
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    shiftMatrix_apply, shiftGenMatrix_apply, shiftGenMatrixReal_apply]
  have hm : (P.tau m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ m)
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, mul_one]
    field_simp
    ring
  · simp only [hmn, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_sub, sub_zero, mul_zero]
    field_simp

private lemma scaleMatrix_eq_diagonal_mul (P : NeuralFieldParams) (a : SubtypePop → ℝ) (z : ℂ)
    (hτ : ∀ m, P.tau m ≠ 0) :
    scaleMatrix P a z = Matrix.diagonal (fun m ↦ (P.tau m : ℂ)) *
      (scaleGenMatrix P a - z • (1 : Matrix SubtypePop SubtypePop ℂ)) := by
  ext m n
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    scaleMatrix_apply, scaleGenMatrix_apply, scaleGenMatrixReal_apply]
  have hm : (P.tau m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hτ m)
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one, mul_one]
    field_simp
    ring
  · simp only [hmn, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_add, sub_zero, mul_zero]
    field_simp

/-- Exact determinant relation between `shiftMatrix P a z` and the generalized shifting
characteristic polynomial:
`det (shiftMatrix P a z) = -(tauProd P : ℂ) * (shiftGenMatrix P a).charpoly.eval z`. -/
theorem det_shiftMatrix_eq_neg_tauProd_mul_charpoly {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    (a : SubtypePop → ℝ) (z : ℂ) :
    Matrix.det (shiftMatrix P a z) =
      -((tauProd P : ℝ) : ℂ) * (shiftGenMatrix P a).charpoly.eval z := by
  rw [shiftMatrix_eq_diagonal_mul P a z hτ, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ m : SubtypePop, (P.tau m : ℂ)) = ((tauProd P : ℝ) : ℂ) := by
    rw [tauProd_eq_prod]
    push_cast
    rfl
  have hsub : Matrix.det (shiftGenMatrix P a - z • (1 : Matrix SubtypePop SubtypePop ℂ)) =
      -(shiftGenMatrix P a).charpoly.eval z := by
    rw [Matrix.eval_charpoly]
    have hscalar : Matrix.scalar SubtypePop z - shiftGenMatrix P a =
        -(1 : Matrix SubtypePop SubtypePop ℂ) *
          (shiftGenMatrix P a - z • (1 : Matrix SubtypePop SubtypePop ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [hscalar, Matrix.det_mul, Matrix.det_neg, Matrix.det_one, card_subtypePop]
    norm_num
  rw [hprod, hsub]
  ring

/-- Exact determinant relation between `scaleMatrix P a z` and the generalized scaling
characteristic polynomial:
`det (scaleMatrix P a z) = -(tauProd P : ℂ) * (scaleGenMatrix P a).charpoly.eval z`. -/
theorem det_scaleMatrix_eq_neg_tauProd_mul_charpoly {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    (a : SubtypePop → ℝ) (z : ℂ) :
    Matrix.det (scaleMatrix P a z) =
      -((tauProd P : ℝ) : ℂ) * (scaleGenMatrix P a).charpoly.eval z := by
  rw [scaleMatrix_eq_diagonal_mul P a z hτ, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ m : SubtypePop, (P.tau m : ℂ)) = ((tauProd P : ℝ) : ℂ) := by
    rw [tauProd_eq_prod]
    push_cast
    rfl
  have hsub : Matrix.det (scaleGenMatrix P a - z • (1 : Matrix SubtypePop SubtypePop ℂ)) =
      -(scaleGenMatrix P a).charpoly.eval z := by
    rw [Matrix.eval_charpoly]
    have hscalar : Matrix.scalar SubtypePop z - scaleGenMatrix P a =
        -(1 : Matrix SubtypePop SubtypePop ℂ) *
          (scaleGenMatrix P a - z • (1 : Matrix SubtypePop SubtypePop ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [hscalar, Matrix.det_mul, Matrix.det_neg, Matrix.det_one, card_subtypePop]
    norm_num
  rw [hprod, hsub]
  ring

/-- `z` makes `shiftMatrix P a z` singular if and only if `z` is a root of
`(shiftGenMatrix P a).charpoly` (assuming nonzero membrane time constants). -/
theorem det_shiftMatrix_eq_zero_iff_gen {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    (a : SubtypePop → ℝ) (z : ℂ) :
    Matrix.det (shiftMatrix P a z) = 0 ↔
      Matrix.det (shiftGenMatrix P a - z • (1 : Matrix SubtypePop SubtypePop ℂ)) = 0 := by
  rw [shiftMatrix_eq_diagonal_mul P a z hτ, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ m : SubtypePop, (P.tau m : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro m _
    exact Complex.ofReal_ne_zero.mpr (hτ m)
  exact mul_eq_zero_iff_left hprod

/-- `z` makes `scaleMatrix P a z` singular if and only if `z` is a root of
`(scaleGenMatrix P a).charpoly` (assuming nonzero membrane time constants). -/
theorem det_scaleMatrix_eq_zero_iff_gen {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    (a : SubtypePop → ℝ) (z : ℂ) :
    Matrix.det (scaleMatrix P a z) = 0 ↔
      Matrix.det (scaleGenMatrix P a - z • (1 : Matrix SubtypePop SubtypePop ℂ)) = 0 := by
  rw [scaleMatrix_eq_diagonal_mul P a z hτ, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ m : SubtypePop, (P.tau m : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro m _
    exact Complex.ofReal_ne_zero.mpr (hτ m)
  exact mul_eq_zero_iff_left hprod

/-- Complex vector of right-interface slope magnitudes `(|U_e'(a_e)|, |U_p'(a_p)|, |U_s'(a_s)|)`. -/
def slopeVector (P : NeuralFieldParams) (a : SubtypePop → ℝ) : SubtypePop → ℂ :=
  fun n ↦ (interfaceSlopeAbs P a n : ℂ)

/-- Unfolds `slopeVector`. -/
theorem slopeVector_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (n : SubtypePop) :
    slopeVector P a n = (interfaceSlopeAbs P a n : ℂ) := by rfl

/-- Guaranteed translational eigenvector at `z = 0`: whenever `U_n'(a_n) < 0` for all `n`,
`shiftMatrix P a 0 *ᵥ slopeVector P a = 0`. -/
theorem shiftMatrix_zero_mulVec_slopeVector {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0) :
    shiftMatrix P a 0 *ᵥ slopeVector P a = 0 := by
  ext m
  simp only [mulVec, dotProduct, shiftMatrix_apply, slopeVector_def, mul_zero, add_zero,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
  have hsum := sum_interfaceCoeff_sub_mul_slope hderiv m
  have hsumC : (∑ n : SubtypePop,
      ((interfaceCoeffMinus P a m n - interfaceCoeffPlus P a m n : ℝ) : ℂ) *
        (interfaceSlopeAbs P a n : ℂ)) = (interfaceSlopeAbs P a m : ℂ) := by
    norm_cast
  rw [hsumC, sub_self]

/-- The shifting matrix is always singular at `z = 0` when `∀ n, U_n'(a_n) < 0`:
`det (shiftMatrix P a 0) = 0`. -/
theorem det_shiftMatrix_zero {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0) :
    Matrix.det (shiftMatrix P a 0) = 0 := by
  by_contra hne
  have hmul : (shiftMatrix P a 0)⁻¹ *ᵥ (shiftMatrix P a 0 *ᵥ slopeVector P a) = 0 := by
    rw [shiftMatrix_zero_mulVec_slopeVector hderiv, mulVec_zero]
  rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hne), one_mulVec] at hmul
  have he : slopeVector P a .exc = 0 := congrFun hmul .exc
  rw [slopeVector_def, Complex.ofReal_eq_zero, interfaceSlopeAbs_eq_neg_deriv_of_neg (hderiv .exc)]
    at he
  linarith [hderiv .exc]

/-- The generalized shifting matrix has determinant zero (`det (shiftGenMatrixReal P a) = 0`)
whenever `∀ n, U_n'(a_n) < 0`. -/
theorem det_shiftGenMatrixReal_eq_zero {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    {a : SubtypePop → ℝ} (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0) :
    Matrix.det (shiftGenMatrixReal P a) = 0 := by
  have h0 : Matrix.det (shiftGenMatrix P a) = 0 := by
    have hiff := det_shiftMatrix_eq_zero_iff_gen hτ a 0
    simp only [zero_smul, sub_zero] at hiff
    exact hiff.mp (det_shiftMatrix_zero hderiv)
  have hmap : Matrix.det (shiftGenMatrix P a) =
      ((shiftGenMatrixReal P a).det : ℂ) := by
    rw [shiftGenMatrix_def]
    exact (RingHom.map_det (algebraMap ℝ ℂ) (shiftGenMatrixReal P a)).symm
  rw [hmap, Complex.ofReal_eq_zero] at h0
  exact h0

/-- The complex generalized shifting matrix is singular (`det (shiftGenMatrix P a) = 0`) whenever
`∀ n, U_n'(a_n) < 0`. -/
theorem det_shiftGenMatrix_eq_zero {P : NeuralFieldParams} (hτ : ∀ m, P.tau m ≠ 0)
    {a : SubtypePop → ℝ} (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0) :
    Matrix.det (shiftGenMatrix P a) = 0 := by
  rw [shiftGenMatrix_def]
  change ((algebraMap ℝ ℂ).mapMatrix (shiftGenMatrixReal P a)).det = 0
  rw [← RingHom.map_det (algebraMap ℝ ℂ) (shiftGenMatrixReal P a),
    det_shiftGenMatrixReal_eq_zero hτ hderiv, map_zero]

end Papers.arxiv_2609_13074
