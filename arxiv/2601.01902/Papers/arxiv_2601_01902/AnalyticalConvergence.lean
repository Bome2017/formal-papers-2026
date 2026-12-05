module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory C. Obieke, Ameh Emmanuel Sunday,
   "An Energy Stable Approach for Learning Derivative Operators from Noisy Data for Maxwells
   Equations", arXiv:2601.01902 (v7), https://arxiv.org/abs/2601.01902. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01902.LearnedSpectral

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Continuous Maxwell Convergence, Diagnostic Metrics, and Stencil Recovery

Formalization of the Section 4 (`sec:experiments`) relative `L²` error diagnostic `relL2Error`,
continuous 1D Maxwell (`\eqref{eq:oned-maxwell-model}`, `\eqref{eq:oned-maxwell}`,
`\eqref{eq:periodic-bc}`) traveling-wave and d'Alembert solutions, finite-difference truncation
error, and Tikhonov recovery / noisy stability analysis (`subsec:fd-recovery`, `subsec:clean`,
`subsec:noise`, `subsec:regularization`, `subsec:ablation`) of Victory C. Obieke and Ameh Emmanuel
Sunday, *An Energy-Stable Approach for Learning Derivative Operators from Noisy Data for Maxwell's
Equations* (`arXiv:2601.01902v7`, `main_inline_references.tex`).

## Main declarations

* **Diagnostics, continuous Maxwell solutions, and second-order convergence (`sec:experiments`)**:
  `Papers.arxiv_2601_01902.discreteL2Norm`, `Papers.arxiv_2601_01902.relL2Error`,
  `Papers.arxiv_2601_01902.relL2Error_eq_euclidean_ratio`,
  `Papers.arxiv_2601_01902.relL2Error_eq_zero_iff`,
  `Papers.arxiv_2601_01902.eqResidualNorm`,
  `Papers.arxiv_2601_01902.eqResidualNorm_zero_eq_zero_iff`,
  `Papers.arxiv_2601_01902.IsContinuousMaxwell`,
  `Papers.arxiv_2601_01902.travelingWaveE`,
  `Papers.arxiv_2601_01902.travelingWaveH`,
  `Papers.arxiv_2601_01902.isContinuousMaxwell_travelingWave`,
  `Papers.arxiv_2601_01902.dalembertWaveE`,
  `Papers.arxiv_2601_01902.dalembertWaveH`,
  `Papers.arxiv_2601_01902.isContinuousMaxwell_dalembertWave`,
  `Papers.arxiv_2601_01902.centeredDiffStencil_modal_truncation_error`, and
  `Papers.arxiv_2601_01902.centeredDiffStencil_grid_truncation_order_two`.
* **Hidden-operator recovery, noisy energy stability, and witnesses (`subsec:clean`,
  `subsec:noise`, `subsec:regularization`, `subsec:ablation`)**:
  `Papers.arxiv_2601_01902.nonstandard_exact_recovery_of_injective`,
  `Papers.arxiv_2601_01902.nonstandard_tikhonov_error_bound`,
  `Papers.arxiv_2601_01902.noisy_qp_energy_conservation_and_wave_bound`,
  `Papers.arxiv_2601_01902.nonstandard_radius_two_witness`, and
  `Papers.arxiv_2601_01902.noisy_unconstrained_vs_qp_separation_witness`.

## Source correspondence

* Section 4 (`sec:experiments`):
  * Relative `L²` error diagnostic and constraint residual: `discreteL2Norm`, `relL2Error`,
    `relL2Error_eq_euclidean_ratio`, `relL2Error_eq_zero_iff`, `eqResidualNorm`,
    `eqResidualNorm_zero_eq_zero_iff`.
  * Continuous 1D Maxwell system (`\eqref{eq:oned-maxwell-model}`, `\eqref{eq:oned-maxwell}`,
    `\eqref{eq:periodic-bc}`) and centered-difference truncation error (`subsec:fd-recovery`):
    `IsContinuousMaxwell`, `isContinuousMaxwell_travelingWave`, `isContinuousMaxwell_dalembertWave`,
    `centeredDiffStencil_modal_truncation_error`, `centeredDiffStencil_grid_truncation_order_two`.
  * Hidden-operator Tikhonov recovery (`subsec:clean`, `subsec:regularization`):
    `nonstandard_exact_recovery_of_injective`, `nonstandard_tikhonov_error_bound`,
    `nonstandard_radius_two_witness`.
  * Noise robustness and constraint ablation (`subsec:noise`, `subsec:ablation`):
    `noisy_qp_energy_conservation_and_wave_bound`, `noisy_unconstrained_vs_qp_separation_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open scoped BigOperators Matrix ZMod

/-! ### Section 4: Diagnostics, Continuous Maxwell, and Second-Order Convergence -/

section DiagnosticsAndConvergence

/-- Discrete `ℓ²` norm `‖u‖_{ℓ²} = sqrt(discreteL2NormSq dx u)` (Section 4, `sec:experiments`). -/
noncomputable def discreteL2Norm {N : ℕ} [NeZero N] (dx : ℝ) (u : ZMod N → ℝ) : ℝ :=
  Real.sqrt (discreteL2NormSq dx u)

theorem discreteL2Norm_def {N : ℕ} [NeZero N] (dx : ℝ) (u : ZMod N → ℝ) :
    discreteL2Norm dx u = Real.sqrt (discreteL2NormSq dx u) := by rfl

/-- Nonnegativity of `Papers.arxiv_2601_01902.discreteL2Norm`. -/
theorem discreteL2Norm_nonneg {N : ℕ} [NeZero N] (dx : ℝ) (u : ZMod N → ℝ) :
    0 ≤ discreteL2Norm dx u := Real.sqrt_nonneg _

/-- Relative discrete `L²` error `err(u, u_ref) = ‖u - u_ref‖_{ℓ²} / ‖u_ref‖_{ℓ²}`
(Section 4, `sec:experiments`). -/
noncomputable def relL2Error {N : ℕ} [NeZero N] (dx : ℝ) (u uRef : ZMod N → ℝ) : ℝ :=
  discreteL2Norm dx (u - uRef) / discreteL2Norm dx uRef

theorem relL2Error_def {N : ℕ} [NeZero N] (dx : ℝ) (u uRef : ZMod N → ℝ) :
    relL2Error dx u uRef = discreteL2Norm dx (u - uRef) / discreteL2Norm dx uRef := by rfl

/-- Scale invariance of `relL2Error` with respect to positive grid spacing `0 < dx`:
`relL2Error dx u uRef` equals `√((u - uRef) ⬝ᵥ (u - uRef)) / √(uRef ⬝ᵥ uRef)`. -/
theorem relL2Error_eq_euclidean_ratio {N : ℕ} [NeZero N] {dx : ℝ} (hdx : 0 < dx)
    (u uRef : ZMod N → ℝ) :
    relL2Error dx u uRef =
      Real.sqrt ((u - uRef) ⬝ᵥ (u - uRef)) / Real.sqrt (uRef ⬝ᵥ uRef) := by
  have hsq_pos : 0 < Real.sqrt dx := Real.sqrt_pos.mpr hdx
  rw [relL2Error_def, discreteL2Norm_def, discreteL2Norm_def, discreteL2NormSq_def,
    discreteL2NormSq_def, discreteL2Inner_def, discreteL2Inner_def, Real.sqrt_mul hdx.le,
    Real.sqrt_mul hdx.le, mul_div_mul_left _ _ hsq_pos.ne']

/-- Guarded zero-error characterization of `relL2Error`: when `0 < dx` and `uRef ≠ 0`,
`relL2Error dx u uRef = 0 ↔ u = uRef`. -/
theorem relL2Error_eq_zero_iff {N : ℕ} [NeZero N] {dx : ℝ} (hdx : 0 < dx)
    {u uRef : ZMod N → ℝ} (huRef : uRef ≠ 0) :
    relL2Error dx u uRef = 0 ↔ u = uRef := by
  have hden_ne : discreteL2Norm dx uRef ≠ 0 := by
    rw [discreteL2Norm_def, Real.sqrt_ne_zero (discreteL2NormSq_nonneg hdx.le uRef)]
    exact mt (discreteL2NormSq_eq_zero_iff hdx.ne' uRef).mp huRef
  rw [relL2Error_def, div_eq_zero_iff, or_iff_left hden_ne, discreteL2Norm_def,
    Real.sqrt_eq_zero (discreteL2NormSq_nonneg hdx.le _),
    discreteL2NormSq_eq_zero_iff hdx.ne', sub_eq_zero]

/-- Energy-constraint residual norm `r_eq(w) = √((C w - d) ⬝ᵥ (C w - d))` (`sec:experiments`). -/
noncomputable def eqResidualNorm {R : ℕ} (w : StencilIdx R → ℝ) (d : Fin (R + 1) → ℝ) : ℝ :=
  Real.sqrt ((constraintMatrix R *ᵥ w - d) ⬝ᵥ (constraintMatrix R *ᵥ w - d))

theorem eqResidualNorm_def {R : ℕ} (w : StencilIdx R → ℝ) (d : Fin (R + 1) → ℝ) :
    eqResidualNorm w d =
      Real.sqrt ((constraintMatrix R *ᵥ w - d) ⬝ᵥ (constraintMatrix R *ᵥ w - d)) := by rfl

/-- Zero energy-constraint residual characterization: `eqResidualNorm w 0 = 0 ↔ IsSkewStencil w`. -/
theorem eqResidualNorm_zero_eq_zero_iff {R : ℕ} (w : StencilIdx R → ℝ) :
    eqResidualNorm w 0 = 0 ↔ IsSkewStencil w := by
  have hnn : 0 ≤ (constraintMatrix R *ᵥ w - 0) ⬝ᵥ (constraintMatrix R *ᵥ w - 0) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [eqResidualNorm_def, Real.sqrt_eq_zero hnn, sub_zero]
  refine ⟨fun h ↦ (constraintMatrix_mulVec_eq_zero_iff w).mp (funext fun i ↦ ?_), fun hw ↦ by
    rw [(constraintMatrix_mulVec_eq_zero_iff w).mpr hw, dotProduct_zero]⟩
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (R + 1))),
      0 ≤ (constraintMatrix R *ᵥ w) j * (constraintMatrix R *ᵥ w) j :=
    fun j _ ↦ mul_self_nonneg _
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i))

/-- Continuous 1D Maxwell PDE predicate (`\eqref{eq:oned-maxwell-model}`,
`\eqref{eq:oned-maxwell}`): at every `(x, t) ∈ ℝ × ℝ`, `E` and `H` admit partial derivatives
satisfying `\partial_t E(x, t) = \partial_x H(x, t)` and
`\partial_t H(x, t) = \partial_x E(x, t)`. -/
def IsContinuousMaxwell (E H : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, ∃ dEx dHx : ℝ,
    HasDerivAt (fun y ↦ E y t) dEx x ∧ HasDerivAt (fun y ↦ H y t) dHx x ∧
      HasDerivAt (fun s ↦ E x s) dHx t ∧ HasDerivAt (fun s ↦ H x s) dEx t

theorem isContinuousMaxwell_def (E H : ℝ → ℝ → ℝ) :
    IsContinuousMaxwell E H =
      (∀ x t : ℝ, ∃ dEx dHx : ℝ,
        HasDerivAt (fun y ↦ E y t) dEx x ∧ HasDerivAt (fun y ↦ H y t) dHx x ∧
          HasDerivAt (fun s ↦ E x s) dHx t ∧ HasDerivAt (fun s ↦ H x s) dEx t) := by rfl

@[simp, grind =]
theorem isContinuousMaxwell_iff (E H : ℝ → ℝ → ℝ) :
    IsContinuousMaxwell E H ↔
      ∀ x t : ℝ, ∃ dEx dHx : ℝ,
        HasDerivAt (fun y ↦ E y t) dEx x ∧ HasDerivAt (fun y ↦ H y t) dHx x ∧
          HasDerivAt (fun s ↦ E x s) dHx t ∧ HasDerivAt (fun s ↦ H x s) dEx t := by rfl

/-- `L`-periodic right-moving traveling-wave electric field for `\eqref{eq:oned-maxwell}`:
`E(x, t) = sin(2π(x - t)/L)`. -/
noncomputable def travelingWaveE (L x t : ℝ) : ℝ :=
  Real.sin (2 * Real.pi / L * (x - t))

theorem travelingWaveE_def (L : ℝ) :
    travelingWaveE L = fun x t ↦ Real.sin (2 * Real.pi / L * (x - t)) := by rfl

@[simp, grind =]
theorem travelingWaveE_apply (L x t : ℝ) :
    travelingWaveE L x t = Real.sin (2 * Real.pi / L * (x - t)) := by rfl

/-- Right-moving traveling-wave magnetic field `H(x, t) = -sin(2π(x - t)/L)` for
`\eqref{eq:oned-maxwell}`. -/
noncomputable def travelingWaveH (L x t : ℝ) : ℝ :=
  -Real.sin (2 * Real.pi / L * (x - t))

theorem travelingWaveH_def (L : ℝ) :
    travelingWaveH L = fun x t ↦ -Real.sin (2 * Real.pi / L * (x - t)) := by rfl

@[simp, grind =]
theorem travelingWaveH_apply (L x t : ℝ) :
    travelingWaveH L x t = -Real.sin (2 * Real.pi / L * (x - t)) := by rfl

/-- Spatial `L`-periodicity and PDE verification of `(travelingWaveE L, travelingWaveH L)`:
for every `L ≠ 0`, `(travelingWaveE L, travelingWaveH L)` is `L`-periodic in `x` and satisfies
`IsContinuousMaxwell`. -/
theorem isContinuousMaxwell_travelingWave {L : ℝ} (hL : L ≠ 0) :
    (∀ x t : ℝ, travelingWaveE L (x + L) t = travelingWaveE L x t ∧
      travelingWaveH L (x + L) t = travelingWaveH L x t) ∧
    IsContinuousMaxwell (travelingWaveE L) (travelingWaveH L) := by
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_⟩
  · have harg : 2 * Real.pi / L * (x + L - t) = 2 * Real.pi / L * (x - t) + 2 * Real.pi := by
      field_simp [hL]; ring
    simp only [travelingWaveE_apply, travelingWaveH_apply, harg, Real.sin_add_two_pi, and_self]
  · let k : ℝ := 2 * Real.pi / L
    have hx_arg : HasDerivAt (fun y : ℝ ↦ k * (y - t)) k x := by
      simpa using ((hasDerivAt_id x).sub_const t).const_mul k
    have ht_arg : HasDerivAt (fun s : ℝ ↦ k * (x - s)) (-k) t := by
      simpa using ((hasDerivAt_id t).const_sub x).const_mul k
    refine ⟨Real.cos (k * (x - t)) * k, -(Real.cos (k * (x - t)) * k),
      (Real.hasDerivAt_sin _).comp x hx_arg, ((Real.hasDerivAt_sin _).comp x hx_arg).neg,
      ((Real.hasDerivAt_sin _).comp t ht_arg).congr_deriv (by ring),
      (((Real.hasDerivAt_sin _).comp t ht_arg).neg).congr_deriv (by ring)⟩

/-- Exact d'Alembert/standing-wave solution to `\eqref{eq:oned-maxwell}` matching the periodic
initial data `E(x, 0) = sin(2π x / L)`, `H(x, 0) = cos(2π x / L)`. -/
noncomputable def dalembertWaveE (L x t : ℝ) : ℝ :=
  Real.sin (2 * Real.pi / L * x) * Real.cos (2 * Real.pi / L * t) -
    Real.sin (2 * Real.pi / L * x) * Real.sin (2 * Real.pi / L * t)

theorem dalembertWaveE_def (L : ℝ) :
    dalembertWaveE L = fun x t ↦
      Real.sin (2 * Real.pi / L * x) * Real.cos (2 * Real.pi / L * t) -
        Real.sin (2 * Real.pi / L * x) * Real.sin (2 * Real.pi / L * t) := by rfl

@[simp, grind =]
theorem dalembertWaveE_apply (L x t : ℝ) :
    dalembertWaveE L x t =
      Real.sin (2 * Real.pi / L * x) * Real.cos (2 * Real.pi / L * t) -
        Real.sin (2 * Real.pi / L * x) * Real.sin (2 * Real.pi / L * t) := by rfl

/-- Magnetic field component of the exact d'Alembert solution matching `H(x, 0) = cos(2π x / L)`. -/
noncomputable def dalembertWaveH (L x t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi / L * x) * Real.cos (2 * Real.pi / L * t) +
    Real.cos (2 * Real.pi / L * x) * Real.sin (2 * Real.pi / L * t)

theorem dalembertWaveH_def (L : ℝ) :
    dalembertWaveH L = fun x t ↦
      Real.cos (2 * Real.pi / L * x) * Real.cos (2 * Real.pi / L * t) +
        Real.cos (2 * Real.pi / L * x) * Real.sin (2 * Real.pi / L * t) := by rfl

@[simp, grind =]
theorem dalembertWaveH_apply (L x t : ℝ) :
    dalembertWaveH L x t =
      Real.cos (2 * Real.pi / L * x) * Real.cos (2 * Real.pi / L * t) +
        Real.cos (2 * Real.pi / L * x) * Real.sin (2 * Real.pi / L * t) := by rfl

/-- Verification of initial conditions, `L`-periodicity, and `IsContinuousMaxwell` for
`(dalembertWaveE L, dalembertWaveH L)`. -/
theorem isContinuousMaxwell_dalembertWave {L : ℝ} (hL : L ≠ 0) :
    (∀ x : ℝ, dalembertWaveE L x 0 = Real.sin (2 * Real.pi / L * x) ∧
      dalembertWaveH L x 0 = Real.cos (2 * Real.pi / L * x)) ∧
    (∀ x t : ℝ, dalembertWaveE L (x + L) t = dalembertWaveE L x t ∧
      dalembertWaveH L (x + L) t = dalembertWaveH L x t) ∧
    IsContinuousMaxwell (dalembertWaveE L) (dalembertWaveH L) := by
  refine ⟨fun x ↦ by simp, fun x t ↦ ?_, fun x t ↦ ?_⟩
  · have harg : 2 * Real.pi / L * (x + L) = 2 * Real.pi / L * x + 2 * Real.pi := by field_simp [hL]
    simp only [dalembertWaveE_apply, dalembertWaveH_apply, harg, Real.sin_add_two_pi,
      Real.cos_add_two_pi, and_self]
  · let k : ℝ := 2 * Real.pi / L
    have hd_cos_t : HasDerivAt (fun s ↦ Real.cos (k * s)) (-Real.sin (k * t) * k) t :=
      (Real.hasDerivAt_cos (k * t)).comp t (by simpa using (hasDerivAt_id t).const_mul k)
    have hd_sin_t : HasDerivAt (fun s ↦ Real.sin (k * s)) (Real.cos (k * t) * k) t :=
      (Real.hasDerivAt_sin (k * t)).comp t (by simpa using (hasDerivAt_id t).const_mul k)
    have hd_cos_x : HasDerivAt (fun y ↦ Real.cos (k * y)) (-Real.sin (k * x) * k) x :=
      (Real.hasDerivAt_cos (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)
    have hd_sin_x : HasDerivAt (fun y ↦ Real.sin (k * y)) (Real.cos (k * x) * k) x :=
      (Real.hasDerivAt_sin (k * x)).comp x (by simpa using (hasDerivAt_id x).const_mul k)
    refine ⟨(Real.cos (k * x) * k) * Real.cos (k * t) - (Real.cos (k * x) * k) * Real.sin (k * t),
      (-Real.sin (k * x) * k) * Real.cos (k * t) + (-Real.sin (k * x) * k) * Real.sin (k * t),
      (hd_sin_x.mul_const _).sub (hd_sin_x.mul_const _),
      (hd_cos_x.mul_const _).add (hd_cos_x.mul_const _),
      ((hd_cos_t.const_mul _).sub (hd_sin_t.const_mul _)).congr_deriv (by ring),
      ((hd_cos_t.const_mul _).add (hd_sin_t.const_mul _)).congr_deriv (by ring)⟩

private lemma abs_sin_sub_le_cubed (θ : ℝ) : |Real.sin θ - θ| ≤ |θ| ^ 3 := by
  have h1 : |θ - Real.sin θ| ≤ |θ| ^ 3 / 6 := Real.abs_sub_sin_le θ
  have h2 : |Real.sin θ - θ| = |θ - Real.sin θ| := abs_sub_comm _ _
  have h0 : 0 ≤ |θ| ^ 3 := by positivity
  linarith

/-- Second-order modal spatial consistency (`O(\Delta x^2)`) of the centered-difference stencil
`centeredDiffStencil dx` vs. the exact derivative symbol `i ω` on Fourier mode `θ = ω Δx`
(`subsec:fd-recovery`):
`‖stencilSymbol (centeredDiffStencil dx) (ω * dx) - Complex.I * (ω : ℂ)‖ ≤ |ω| ^ 3 * |dx| ^ 2`. -/
theorem centeredDiffStencil_modal_truncation_error {dx : ℝ} (hdx : dx ≠ 0) (ω : ℝ) :
    ‖stencilSymbol (centeredDiffStencil dx) (ω * dx) - Complex.I * (ω : ℂ)‖ ≤
      |ω| ^ 3 * |dx| ^ 2 := by
  rw [stencilSymbol_centeredDiffStencil]
  have hfactor : Complex.I * ((Real.sin (ω * dx) / dx : ℝ) : ℂ) - Complex.I * (ω : ℂ) =
      Complex.I * (((Real.sin (ω * dx) / dx - ω : ℝ) : ℂ)) := by push_cast; ring
  have hdiv : Real.sin (ω * dx) / dx - ω = (Real.sin (ω * dx) - ω * dx) / dx := by field_simp [hdx]
  rw [hfactor, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hdiv,
    abs_div]
  have hdx_pos : 0 < |dx| := abs_pos.mpr hdx
  calc |Real.sin (ω * dx) - ω * dx| / |dx|
    _ ≤ |ω * dx| ^ 3 / |dx| :=
        div_le_div_of_nonneg_right (abs_sin_sub_le_cubed (ω * dx)) hdx_pos.le
    _ = |ω| ^ 3 * |dx| ^ 2 := by rw [abs_mul, mul_pow]; field_simp [hdx_pos.ne']

/-- Exact semi-discrete vs. continuous spatial truncation error of `centeredDiffStencil (L / N)` on
the smooth `L`-periodic Fourier mode `f(x) = a sin(2π m x / L) + b cos(2π m x / L)`:
at every grid point `i : ZMod N` (for `3 ≤ N`, `0 < L`), the spatial error is `O((L / N)^2)`. -/
theorem centeredDiffStencil_grid_truncation_order_two {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 3 ≤ N) (m : ℕ) (a b : ℝ) (i : ZMod N) :
    let dx := gridStep L N
    let f : ℝ → ℝ := fun x ↦ a * Real.sin (2 * Real.pi * (m : ℝ) * x / L) +
      b * Real.cos (2 * Real.pi * (m : ℝ) * x / L)
    let u : ZMod N → ℝ := fun j ↦ f (gridPoint L N j)
    let ω : ℝ := 2 * Real.pi * (m : ℝ) / L
    |convOp (centeredDiffStencil dx) u i - deriv f (gridPoint L N i)| ≤
      (|a| + |b|) * |ω| ^ 3 * dx ^ 2 := by
  intro dx f u ω
  have hNe : NeZero N := ⟨by omega⟩
  have hdx_pos : 0 < dx := gridStep_pos hL (by omega)
  have hconv : convOp (centeredDiffStencil dx) u i = (u (i + 1) - u (i - 1)) / (2 * dx) := by
    rw [convOp_apply, ← Equiv.sum_comp (stencilEquivFin 1), Fin.sum_univ_three]
    have h0 : stencilIdxToZMod N (stencilEquivFin 1 0) = (-1 : ZMod N) := by
      rw [stencilIdxToZMod_apply, stencilEquivFin_apply]; simp
    have h1 : stencilIdxToZMod N (stencilEquivFin 1 1) = (0 : ZMod N) := by
      rw [stencilIdxToZMod_apply, stencilEquivFin_apply]; simp
    have h2 : stencilIdxToZMod N (stencilEquivFin 1 2) = (1 : ZMod N) := by
      rw [stencilIdxToZMod_apply, stencilEquivFin_apply]; simp
    simp only [stencilEquivFin_apply, centeredDiffStencil_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two, h0, h1, h2]
    ring_nf
  have hf_per (k : ℤ) (x : ℝ) : f (x + (k : ℝ) * L) = f x := by
    have hper : Function.Periodic f L := fun y ↦ by
      have harg : 2 * Real.pi * (m : ℝ) * (y + L) / L =
          2 * Real.pi * (m : ℝ) * y / L + (m : ℝ) * (2 * Real.pi) := by field_simp [hL.ne']
      simp only [f, harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
    simpa [mul_comm] using hper.int_mul k x
  have h1val : ((1 : ZMod N).val : ℝ) = 1 := by
    rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp, ZMod.val_natCast_of_lt (by omega)]; simp
  have hval_add (x y : ZMod N) :
      ∃ k : ℤ, ((x + y).val : ℝ) = (x.val : ℝ) + (y.val : ℝ) + (k : ℝ) * N := by
    rcases lt_or_ge (x.val + y.val) N with hlt | hge
    · exact ⟨0, by rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]; push_cast; ring⟩
    · have hlt2 : x.val + y.val - N < N := by
        have := ZMod.val_lt x; have := ZMod.val_lt y; omega
      have hmod : (x.val + y.val) % N = x.val + y.val - N := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      exact ⟨-1, by rw [ZMod.val_add, hmod, Nat.cast_sub hge]; push_cast; ring⟩
  have hval_sub (x y : ZMod N) :
      ∃ k : ℤ, ((x - y).val : ℝ) = (x.val : ℝ) - (y.val : ℝ) + (k : ℝ) * N := by
    have hlt_x := ZMod.val_lt x; have hlt_y := ZMod.val_lt y
    rcases le_or_gt y.val x.val with hle | hgt
    · have hdiff : ((x.val - y.val : ℕ) : ZMod N) + y = x := by
        calc ((x.val - y.val : ℕ) : ZMod N) + y
          _ = ((x.val - y.val + y.val : ℕ) : ZMod N) := by
              rw [Nat.cast_add, ZMod.natCast_zmod_val]
          _ = x := by rw [Nat.sub_add_cancel hle, ZMod.natCast_zmod_val]
      exact ⟨0, by
        rw [(eq_sub_of_add_eq hdiff).symm, ZMod.val_natCast_of_lt (by omega), Nat.cast_sub hle]
        push_cast; ring⟩
    · have hdiff : ((N + x.val - y.val : ℕ) : ZMod N) + y = x := by
        calc ((N + x.val - y.val : ℕ) : ZMod N) + y
          _ = ((N + x.val - y.val + y.val : ℕ) : ZMod N) := by
              rw [Nat.cast_add, ZMod.natCast_zmod_val]
          _ = x := by
              rw [Nat.sub_add_cancel (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
                ZMod.natCast_zmod_val]
      exact ⟨1, by
        rw [(eq_sub_of_add_eq hdiff).symm, ZMod.val_natCast_of_lt (by omega),
          Nat.cast_sub (by omega), Nat.cast_add]
        push_cast; ring⟩
  obtain ⟨kp, hkp⟩ := hval_add i 1
  obtain ⟨km, hkm⟩ := hval_sub i 1
  have hNL : (N : ℝ) * gridStep L N = L := natCast_mul_gridStep (by omega)
  have hu_pos : u (i + 1) = f (gridPoint L N i + dx) :=
    (congrArg f (by
      rw [gridPoint_apply, gridPoint_apply, hkp, h1val, add_mul, add_mul, one_mul, mul_assoc,
        hNL])).trans (hf_per kp _)
  have hu_neg : u (i - 1) = f (gridPoint L N i - dx) :=
    (congrArg f (by
      rw [gridPoint_apply, gridPoint_apply, hkm, h1val, add_mul, sub_mul, one_mul, mul_assoc,
        hNL])).trans (hf_per km _)
  let x := gridPoint L N i
  have hω_eq (y : ℝ) : 2 * Real.pi * (m : ℝ) * y / L = ω * y := by dsimp [ω]; ring
  have hderiv : deriv f x = a * ω * Real.cos (ω * x) - b * ω * Real.sin (ω * x) := by
    have hf_eq : f = fun y ↦ a * Real.sin (ω * y) + b * Real.cos (ω * y) := by
      ext y; dsimp [f]; rw [hω_eq y]
    have hlin : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by simpa using (hasDerivAt_id x).const_mul ω
    have hsum : HasDerivAt (fun y ↦ a * Real.sin (ω * y) + b * Real.cos (ω * y))
        (a * (Real.cos (ω * x) * ω) + b * (-Real.sin (ω * x) * ω)) x :=
      (((Real.hasDerivAt_sin (ω * x)).comp x hlin).const_mul a).add
        (((Real.hasDerivAt_cos (ω * x)).comp x hlin).const_mul b)
    rw [hf_eq, hsum.deriv]; ring
  have hdiff_val :
      convOp (centeredDiffStencil dx) u i - deriv f x =
        (a * Real.cos (ω * x) - b * Real.sin (ω * x)) * (Real.sin (ω * dx) / dx - ω) := by
    rw [hconv, hu_pos, hu_neg, hderiv]
    change (f (x + dx) - f (x - dx)) / (2 * dx) -
      (a * ω * Real.cos (ω * x) - b * ω * Real.sin (ω * x)) = _
    dsimp [f]
    rw [hω_eq (x + dx), hω_eq (x - dx), mul_add, mul_sub, Real.sin_add, Real.sin_sub,
      Real.cos_add, Real.cos_sub]
    have h2dx : (2 : ℝ) * dx ≠ 0 := mul_ne_zero two_ne_zero hdx_pos.ne'
    field_simp [h2dx, hdx_pos.ne']; ring
  rw [hdiff_val, abs_mul]
  have hcoeff_bd : |a * Real.cos (ω * x) - b * Real.sin (ω * x)| ≤ |a| + |b| := calc
    |a * Real.cos (ω * x) - b * Real.sin (ω * x)|
      ≤ |a| * |Real.cos (ω * x)| + |b| * |Real.sin (ω * x)| := by
        simpa only [abs_mul] using abs_sub (a * Real.cos (ω * x)) (b * Real.sin (ω * x))
    _ ≤ |a| * 1 + |b| * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg a))
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg b))
    _ = |a| + |b| := by ring
  have hsin_bd : |Real.sin (ω * dx) / dx - ω| ≤ |ω| ^ 3 * dx ^ 2 := by
    rw [show Real.sin (ω * dx) / dx - ω = (Real.sin (ω * dx) - ω * dx) / dx by
      field_simp [hdx_pos.ne'], abs_div, abs_of_pos hdx_pos]
    calc |Real.sin (ω * dx) - ω * dx| / dx
      _ ≤ |ω * dx| ^ 3 / dx := div_le_div_of_nonneg_right (abs_sin_sub_le_cubed _) hdx_pos.le
      _ = |ω| ^ 3 * dx ^ 2 := by
          rw [abs_mul, abs_of_pos hdx_pos, mul_pow]; field_simp [hdx_pos.ne']
  calc |a * Real.cos (ω * x) - b * Real.sin (ω * x)| * |Real.sin (ω * dx) / dx - ω|
    _ ≤ (|a| + |b|) * (|ω| ^ 3 * dx ^ 2) :=
        mul_le_mul hcoeff_bd hsin_bd (abs_nonneg _) (by positivity)
    _ = (|a| + |b|) * |ω| ^ 3 * dx ^ 2 := by ring

end DiagnosticsAndConvergence

/-! ### Section 4: Nonstandard Stencil Recovery and Noisy Regularization -/

section NonstandardAndNoisy

/-- Exact recovery of any skew-symmetric target stencil `wStar` from noiseless training data
`b = A *ᵥ wStar` in the Tikhonov zero-regularization limit (`lam = 0`) whenever `A.mulVec` is
injective (`subsec:clean`): `wStar` is the unique minimizer of `lsObj A (A *ᵥ wStar) 0` on
`eqFeasibleSet R 0`. -/
theorem nonstandard_exact_recovery_of_injective {m : Type*} [Fintype m] {R : ℕ}
    {A : Matrix m (StencilIdx R) ℝ} (hA : Function.Injective A.mulVec)
    {wStar : StencilIdx R → ℝ} (hw : IsSkewStencil wStar) :
    wStar ∈ eqFeasibleSet R 0 ∧
      (∀ w ∈ eqFeasibleSet R 0, lsObj A (A *ᵥ wStar) 0 wStar ≤ lsObj A (A *ᵥ wStar) 0 w) ∧
      (∀ w ∈ eqFeasibleSet R 0,
        (∀ v ∈ eqFeasibleSet R 0, lsObj A (A *ᵥ wStar) 0 w ≤ lsObj A (A *ᵥ wStar) 0 v) →
          w = wStar) := by
  have hmem : wStar ∈ eqFeasibleSet R 0 := (mem_eqFeasibleSet_zero_iff_isSkewStencil wStar).mpr hw
  have hval : lsObj A (A *ᵥ wStar) 0 wStar = 0 := by simp [lsObj_apply]
  refine ⟨hmem, fun w _ ↦ by rw [hval]; exact lsObj_nonneg A (A *ᵥ wStar) le_rfl w, ?_⟩
  intro w _ hmin
  have hle := hmin wStar hmem
  rw [hval, lsObj_apply, zero_div, zero_mul, add_zero] at hle
  have hnn : 0 ≤ (A *ᵥ w - A *ᵥ wStar) ⬝ᵥ (A *ᵥ w - A *ᵥ wStar) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hdot : (A *ᵥ w - A *ᵥ wStar) ⬝ᵥ (A *ᵥ w - A *ᵥ wStar) = 0 := by linarith
  refine hA (sub_eq_zero.mp (funext fun i ↦ ?_))
  have hnonneg : ∀ j ∈ (Finset.univ : Finset m),
      0 ≤ (A *ᵥ w - A *ᵥ wStar) j * (A *ᵥ w - A *ᵥ wStar) j := fun j _ ↦ mul_self_nonneg _
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdot i
    (Finset.mem_univ i))

/-- Tikhonov bias-bounded recovery of a nonstandard skew-symmetric stencil `wStar` when `0 < lam`
and `c ‖δ‖² ≤ ‖A *ᵥ δ‖²` (`subsec:clean`, `subsec:regularization`): the unique QP-eq minimizer
`wHat` satisfies `(c + lam / 2) ‖wHat - wStar‖² ≤ (lam / 2) ‖wStar‖²`. -/
theorem nonstandard_tikhonov_error_bound {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) {c : ℝ}
    (hcoerc : ∀ δ : StencilIdx R → ℝ, c * (δ ⬝ᵥ δ) ≤ (A *ᵥ δ) ⬝ᵥ (A *ᵥ δ))
    {lam : ℝ} (hlam : 0 < lam) {wStar : StencilIdx R → ℝ} (hw : IsSkewStencil wStar) :
    let wHat := qpEqOptimalStencil A (A *ᵥ wStar) lam hlam
    (c + lam / 2) * ((wHat - wStar) ⬝ᵥ (wHat - wStar)) ≤ (lam / 2) * (wStar ⬝ᵥ wStar) := by
  intro wHat
  have hmem : wStar ∈ eqFeasibleSet R 0 := (mem_eqFeasibleSet_zero_iff_isSkewStencil wStar).mpr hw
  have hhat_mem : wHat ∈ eqFeasibleSet R 0 := qpEqOptimalStencil_mem A (A *ᵥ wStar) lam hlam
  have hvar (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      lsObj A (A *ᵥ wStar) lam wHat ≤ lsObj A (A *ᵥ wStar) lam ((1 - t) • wHat + t • wStar) :=
    qpEqOptimalStencil_isMinOn A (A *ᵥ wStar) lam hlam
      ((convex_eqFeasibleSet R 0) hhat_mem hmem (by linarith [ht.2]) ht.1.le (by ring))
  let δ := wHat - wStar
  have hcombo (t : ℝ) : (1 - t) • wHat + t • wStar = wHat - t • δ := by ext ℓ; simp [δ]; ring
  have hquad (t : ℝ) :
      lsObj A (A *ᵥ wStar) lam (wHat - t • δ) - lsObj A (A *ᵥ wStar) lam wHat =
        t ^ 2 * ((1 / 2 : ℝ) * ((A *ᵥ δ) ⬝ᵥ (A *ᵥ δ)) + (lam / 2) * (δ ⬝ᵥ δ)) -
          t * ((A *ᵥ δ) ⬝ᵥ (A *ᵥ δ) + lam * (wHat ⬝ᵥ δ)) := by
    have hdiff2 : A *ᵥ wHat - A *ᵥ wStar = A *ᵥ δ := (Matrix.mulVec_sub A wHat wStar).symm
    have hdiff1 : A *ᵥ (wHat - t • δ) - A *ᵥ wStar = A *ᵥ δ - t • (A *ᵥ δ) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      ext i; have hi := congrFun hdiff2 i; simp only [Pi.sub_apply, Pi.smul_apply] at hi ⊢; linarith
    simp only [lsObj_apply, hdiff1, hdiff2]
    have hd1 : (A *ᵥ δ - t • (A *ᵥ δ)) ⬝ᵥ (A *ᵥ δ - t • (A *ᵥ δ)) =
        (1 - 2 * t + t ^ 2) * ((A *ᵥ δ) ⬝ᵥ (A *ᵥ δ)) := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hd2 : (wHat - t • δ) ⬝ᵥ (wHat - t • δ) =
        wHat ⬝ᵥ wHat - 2 * t * (wHat ⬝ᵥ δ) + t ^ 2 * (δ ⬝ᵥ δ) := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hd1, hd2]; ring
  have hfirst_order : (A *ᵥ δ) ⬝ᵥ (A *ᵥ δ) + lam * (wHat ⬝ᵥ δ) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let Q := (1 / 2 : ℝ) * ((A *ᵥ δ) ⬝ᵥ (A *ᵥ δ)) + (lam / 2) * (δ ⬝ᵥ δ)
    let L := (A *ᵥ δ) ⬝ᵥ (A *ᵥ δ) + lam * (wHat ⬝ᵥ δ)
    have hQ_nn : 0 ≤ Q := by
      have ha : 0 ≤ (A *ᵥ δ) ⬝ᵥ (A *ᵥ δ) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have hd : 0 ≤ δ ⬝ᵥ δ := Finset.sum_nonneg fun ℓ _ ↦ mul_self_nonneg _
      positivity
    let t := min (1 / 2 : ℝ) (L / (2 * (Q + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hpos (by linarith))
    have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have htQ : t * Q < L := by
      have h1 : t * (2 * (Q + 1)) ≤ L := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
      nlinarith
    have hlt0 : lsObj A (A *ᵥ wStar) lam (wHat - t • δ) - lsObj A (A *ᵥ wStar) lam wHat < 0 := by
      rw [hquad t, show t ^ 2 * Q - t * L = t * (t * Q - L) by ring]
      exact mul_neg_of_pos_of_neg ht_pos (by linarith)
    have hge0 := hvar t ⟨ht_pos, ht_lt⟩
    rw [hcombo t] at hge0; linarith
  have hhat_eq : wHat = δ + wStar := by ext ℓ; simp [δ]
  have hdot_split : wHat ⬝ᵥ δ = δ ⬝ᵥ δ + wStar ⬝ᵥ δ := by rw [hhat_eq, add_dotProduct]
  have hcs : 0 ≤ (δ + wStar) ⬝ᵥ (δ + wStar) := Finset.sum_nonneg fun ℓ _ ↦ mul_self_nonneg _
  have hamgm : -2 * (wStar ⬝ᵥ δ) ≤ δ ⬝ᵥ δ + wStar ⬝ᵥ wStar := by
    have hexp : (δ + wStar) ⬝ᵥ (δ + wStar) = δ ⬝ᵥ δ + 2 * (wStar ⬝ᵥ δ) + wStar ⬝ᵥ wStar := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm wStar δ]; ring
    linarith
  have hcoerc_δ := hcoerc δ
  rw [hdot_split] at hfirst_order; nlinarith

/-- Box-constrained energy stability under arbitrary noisy perturbations (`subsec:noise`):
for any design matrix `A`, arbitrary noisy target `bNoisy : m → ℝ`, regularization `0 < lam`,
and box bound `0 ≤ M`, the learned stencil `wHat = qpOptimalStencil A bNoisy lam hlam M hM` is
strictly skew-symmetric, bounded entrywise by `M`, has bounded numerical wave speed
`maxWaveSpeed wHat ≤ (2 * R + 1) * M`, and preserves `discreteEnergy dx` identically along every
solution of `IsSemiDiscreteMaxwell (convOp wHat) E H` and every Crank–Nicolson trajectory. -/
theorem noisy_qp_energy_conservation_and_wave_bound {m : Type*} [Fintype m] {R N : ℕ} [NeZero N]
    (A : Matrix m (StencilIdx R) ℝ) (bNoisy : m → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (M : ℝ) (hM : 0 ≤ M) (dx : ℝ) :
    let wHat := qpOptimalStencil A bNoisy lam hlam M hM
    IsSkewStencil wHat ∧
      (∀ ℓ : StencilIdx R, |wHat ℓ| ≤ M) ∧
      maxWaveSpeed wHat ≤ ((2 * R + 1 : ℕ) : ℝ) * M ∧
      (∀ (E H : ℝ → ZMod N → ℝ), IsSemiDiscreteMaxwell (convOp wHat) E H →
        ∀ t t₀ : ℝ, discreteEnergy dx (E t) (H t) = discreteEnergy dx (E t₀) (H t₀)) ∧
      (∀ (dt : ℝ) (E₀ H₀ : ZMod N → ℝ) (n : ℕ),
        let U := (cnStep (maxwellBlockMatrix (convMatrix wHat)) dt)^[n] (Sum.elim H₀ E₀)
        discreteEnergy dx (U ∘ Sum.inr) (U ∘ Sum.inl) = discreteEnergy dx E₀ H₀) := by
  intro wHat
  have hmem := qpOptimalStencil_mem A bNoisy lam hlam M hM
  have hw : IsSkewStencil wHat := isSkewStencil_qpOptimalStencil A bNoisy lam hlam M hM
  have hbox : ∀ ℓ : StencilIdx R, |wHat ℓ| ≤ M :=
    mem_boxSet_iff_abs_le.mp (mem_qpFeasibleSet.mp hmem).2
  have hcmax : maxWaveSpeed wHat ≤ ((2 * R + 1 : ℕ) : ℝ) * M := calc
    maxWaveSpeed wHat ≤ ∑ ℓ : StencilIdx R, |wHat ℓ| := maxWaveSpeed_le_sum_abs wHat
    _ ≤ ∑ _ℓ : StencilIdx R, M := Finset.sum_le_sum fun ℓ _ ↦ hbox ℓ
    _ = ((2 * R + 1 : ℕ) : ℝ) * M := by
        rw [Finset.sum_const, Finset.card_univ, card_stencilIdx, nsmul_eq_mul]
  refine ⟨hw, hbox, hcmax,
    fun E H hsol t t₀ ↦ discreteEnergy_eq_const_of_isSkewAdjoint
      (isSkewAdjointWrt_convOp_of_isSkewStencil dx hw) hsol t t₀,
    fun dt E₀ H₀ n ↦ discreteEnergy_cnStep_iterate dx dt hw E₀ H₀ n⟩

end NonstandardAndNoisy

/-! ### Section 5: Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Closed-form recovery of a nonstandard radius-`2` skew-symmetric stencil (`subsec:clean`) and
concrete `lam`-Tikhonov/exact-limit witness on `R = 2`, `N = 5`, `M = 10` (`2 * R + 1 = 5 ≤ N`):
with `A = 1 : Matrix (StencilIdx 2) (StencilIdx 2) ℝ` and `wStar` a nonstandard skew-symmetric
stencil (`wStar 1 = 2`, `wStar 2 = -1 / 3`), `wStar` is the unique minimizer at `lam = 0`, and for
every `0 < lam`, `qpEqOptimalStencil 1 (1 *ᵥ wStar) lam hlam` equals `(1 + lam)⁻¹ • wStar`. -/
theorem nonstandard_radius_two_witness :
    let wStar : StencilIdx 2 → ℝ := fun ℓ ↦
      if ℓ.1 = 1 then 2 else if ℓ.1 = -1 then -2
      else if ℓ.1 = 2 then -1 / 3 else if ℓ.1 = -2 then 1 / 3 else 0
    let A : Matrix (StencilIdx 2) (StencilIdx 2) ℝ := 1
    IsSkewStencil wStar ∧
      wStar ∈ eqFeasibleSet 2 0 ∧
      wStar ∈ qpFeasibleSet 2 0 10 ∧
      wStar ≠ 0 ∧
      (∀ w ∈ eqFeasibleSet 2 0, lsObj A (A *ᵥ wStar) 0 wStar ≤ lsObj A (A *ᵥ wStar) 0 w) ∧
      (∀ (lam : ℝ) (hlam : 0 < lam),
        qpEqOptimalStencil A (A *ᵥ wStar) lam hlam = (1 + lam)⁻¹ • wStar ∧
          qpOptimalStencil A (A *ᵥ wStar) lam hlam 10 (by norm_num) = (1 + lam)⁻¹ • wStar) := by
  intro wStar A
  have hskew : IsSkewStencil wStar := (isSkewStencil_iff wStar).mpr fun ℓ ↦ by
    have := stencilIdx_lower_le ℓ; have := stencilIdx_le_upper ℓ
    have hc : ℓ.1 = -2 ∨ ℓ.1 = -1 ∨ ℓ.1 = 0 ∨ ℓ.1 = 1 ∨ ℓ.1 = 2 := by omega
    rcases hc with h | h | h | h | h <;> simp [wStar, h] <;> norm_num
  have hmem_eq : wStar ∈ eqFeasibleSet 2 0 :=
    (mem_eqFeasibleSet_zero_iff_isSkewStencil wStar).mpr hskew
  have hmem_qp : wStar ∈ qpFeasibleSet 2 0 10 :=
    mem_qpFeasibleSet.mpr ⟨hmem_eq, mem_boxSet.mpr fun ℓ ↦ by
      have := stencilIdx_lower_le ℓ; have := stencilIdx_le_upper ℓ
      have hc : ℓ.1 = -2 ∨ ℓ.1 = -1 ∨ ℓ.1 = 0 ∨ ℓ.1 = 1 ∨ ℓ.1 = 2 := by omega
      rcases hc with h | h | h | h | h <;> simp only [wStar, h] <;> norm_num⟩
  have hne0 : wStar ≠ 0 := fun h0 ↦ by
    have hev := congrFun h0 (stencilOfNat 1 (by decide)); simp [wStar] at hev
  have hzero_min : ∀ w ∈ eqFeasibleSet 2 0,
      lsObj A (A *ᵥ wStar) 0 wStar ≤ lsObj A (A *ᵥ wStar) 0 w := fun w _ ↦ by
    rw [show lsObj A (A *ᵥ wStar) 0 wStar = 0 by simp [lsObj_apply]]
    exact lsObj_nonneg A (A *ᵥ wStar) le_rfl w
  refine ⟨hskew, hmem_eq, hmem_qp, hne0, hzero_min, fun lam hlam ↦ ?_⟩
  have h1lam : 0 < 1 + lam := by linarith
  let c : ℝ := (1 + lam)⁻¹
  let wHat : StencilIdx 2 → ℝ := c • wStar
  have hhat_eq : wHat ∈ eqFeasibleSet 2 0 :=
    (mem_eqFeasibleSet_zero_iff_isSkewStencil wHat).mpr
      ((isSkewStencil_iff wHat).mpr fun ℓ ↦ by simp [wHat, hskew.neg_apply])
  have hhat_box : wHat ∈ boxSet 2 10 := mem_boxSet.mpr fun ℓ ↦ by
    have hbd := mem_boxSet.mp (mem_qpFeasibleSet.mp hmem_qp).2 ℓ
    have hc0 : 0 ≤ c := (inv_pos.mpr h1lam).le
    have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    simp only [wHat, Pi.smul_apply, smul_eq_mul]; constructor <;> nlinarith
  have hls_id (w : StencilIdx 2 → ℝ) :
      lsObj A (A *ᵥ wStar) lam w =
        ((1 + lam) / 2) * ((w - wHat) ⬝ᵥ (w - wHat)) +
          (lam / (2 * (1 + lam))) * (wStar ⬝ᵥ wStar) := by
    simp only [lsObj_apply, A, Matrix.one_mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, wHat, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp [c]; field_simp [h1lam.ne']; ring
  have hhat_min (w : StencilIdx 2 → ℝ) :
      lsObj A (A *ᵥ wStar) lam wHat ≤ lsObj A (A *ᵥ wStar) lam w := by
    rw [hls_id wHat, hls_id w, sub_self, dotProduct_zero, mul_zero, zero_add]
    have hnn : 0 ≤ (w - wHat) ⬝ᵥ (w - wHat) := Finset.sum_nonneg fun ℓ _ ↦ mul_self_nonneg _
    nlinarith
  have heq_opt : qpEqOptimalStencil A (A *ᵥ wStar) lam hlam = wHat :=
    (qpEqOptimalStencil_unique A (A *ᵥ wStar) lam hlam hhat_eq fun w _ ↦ hhat_min w).symm
  exact ⟨heq_opt, by
    rw [qpOptimalStencil_eq_qpEqOptimalStencil_of_mem_boxSet A (A *ᵥ wStar) lam hlam 10
      (by norm_num) (heq_opt.symm ▸ hhat_box), heq_opt]⟩

/-- Concrete noisy spectral-training separation witness (`subsec:noise`, `subsec:ablation`) on
`N = 4`, `R = 1`, `L = 1`, `dx = 1 / 4`, `dt = 1`, `M = 2`: from constant training states
`E = H = 1` (whose clean spectral derivative `trainingDerivsDtU 1 E H` vanishes) perturbed by
additive noise `η = 4`, the stacked system
`(A, bNoisy) = (designMatrix 1 E H, trainingDerivsDtU 1 E H + η)` admits an unconstrained
least-squares minimizer `wLS` violating `IsSkewStencil`, with modal amplification
`‖cnDispersionFactor 1 (stencilSymbol wLS 0)‖ = 3` and Crank–Nicolson discrete energy blowing up as
`9 ^ n`, whereas `qpOptimalStencil A bNoisy 1 _ 2 _` is skew-symmetric and preserves
`discreteEnergy (1 / 4)` identically for all `n : ℕ`. -/
theorem noisy_unconstrained_vs_qp_separation_witness :
    let E : Fin 1 → ZMod 4 → ℝ := fun _ _ ↦ 1
    let H : Fin 1 → ZMod 4 → ℝ := fun _ _ ↦ 1
    let A := designMatrix 1 E H
    let bNoisy : Fin 1 × Bool × ZMod 4 → ℝ := trainingDerivsDtU 1 E H + fun _ ↦ 4
    let wLS : StencilIdx 1 → ℝ := fun ℓ ↦ if ℓ = stencilZero then 4 else 0
    let E₀ : ZMod 4 → ℝ := fun _ ↦ 1
    let H₀ : ZMod 4 → ℝ := fun _ ↦ 1
    trainingDerivsDtU 1 E H = 0 ∧
      (∀ w : StencilIdx 1 → ℝ, lsObj A bNoisy 0 wLS ≤ lsObj A bNoisy 0 w) ∧
      ¬ IsSkewStencil wLS ∧
      ‖cnDispersionFactor 1 (stencilSymbol wLS 0)‖ = 3 ∧
      (∀ n : ℕ,
        let U := (cnStep (maxwellBlockMatrix (convMatrix wLS)) 1)^[n] (Sum.elim H₀ E₀)
        discreteEnergy (1 / 4) (U ∘ Sum.inr) (U ∘ Sum.inl) = (9 : ℝ) ^ n) ∧
      qpOptimalStencil A bNoisy 1 (by norm_num) 2 (by norm_num) = 0 ∧
      IsSkewStencil (qpOptimalStencil A bNoisy 1 (by norm_num) 2 (by norm_num)) ∧
      (∀ E₁ H₁ : ZMod 4 → ℝ, ∀ n : ℕ,
        let wQP := qpOptimalStencil A bNoisy 1 (by norm_num) 2 (by norm_num)
        let U := (cnStep (maxwellBlockMatrix (convMatrix wQP)) 1)^[n] (Sum.elim H₁ E₁)
        discreteEnergy (1 / 4) (U ∘ Sum.inr) (U ∘ Sum.inl) = discreteEnergy (1 / 4) E₁ H₁) := by
  intro E H A bNoisy wLS E₀ H₀
  have hclean : trainingDerivsDtU 1 E H = 0 := by
    ext ⟨s, b, i⟩; cases b
    · rw [trainingDerivsDtU_false]; exact congrFun (spectralDeriv_const 1 1) i
    · rw [trainingDerivsDtU_true]; exact congrFun (spectralDeriv_const 1 1) i
  have hb : bNoisy = fun _ ↦ 4 := by simp [bNoisy, hclean]
  have hconv_ls (u : ZMod 4 → ℝ) : convOp wLS u = (4 : ℝ) • u := by
    ext i; rw [convOp_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single stencilZero]
    · simp [wLS, stencilIdxToZMod_apply]
    · intro ℓ _ hne; simp [wLS, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hobj_ls : lsObj A bNoisy 0 wLS = 0 := by
    rw [lsObj_apply, zero_div, zero_mul, add_zero]
    have hmul : A *ᵥ wLS = bNoisy := by
      ext ⟨s, b, i⟩; rw [designMatrix_mulVec_eq, hb]
      cases b <;> { dsimp only [E, H]; rw [hconv_ls]; simp }
    rw [hmul, sub_self, dotProduct_zero, mul_zero]
  have hsym_ls : stencilSymbol wLS 0 = 4 := by
    rw [stencilSymbol_apply, Finset.sum_eq_single stencilZero]
    · simp [wLS]
    · intro ℓ _ hne; simp [wLS, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hdisp_ls : ‖cnDispersionFactor 1 (stencilSymbol wLS 0)‖ = 3 := by
    rw [hsym_ls, cnDispersionFactor_def]
    rw [show ((1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * 4) / (1 - ((1 / 2 : ℝ) : ℂ) * 4) = -3 by norm_num]
    norm_num
  have hblowup (n : ℕ) :
      let U := (cnStep (maxwellBlockMatrix (convMatrix wLS)) 1)^[n] (Sum.elim H₀ E₀)
      discreteEnergy (1 / 4) (U ∘ Sum.inr) (U ∘ Sum.inl) = (9 : ℝ) ^ n := by
    let D : Matrix (ZMod 4) (ZMod 4) ℝ := convMatrix wLS
    have hD : D = (4 : ℝ) • 1 := Matrix.ext_of_mulVec_single fun j ↦ by
      dsimp only [D]; rw [convMatrix_mulVec, hconv_ls, Matrix.smul_mulVec, Matrix.one_mulVec]
    let M : Matrix (ZMod 4 ⊕ ZMod 4) (ZMod 4 ⊕ ZMod 4) ℝ := maxwellBlockMatrix D
    have hM2 : M * M = (16 : ℝ) • 1 := by
      dsimp only [M]; rw [maxwellBlockMatrix_def, hD, Matrix.fromBlocks_multiply]
      ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> norm_num
    have hinv : (1 - (1 / 2 : ℝ) • M)⁻¹ = (-1 / 3 : ℝ) • (1 + (1 / 2 : ℝ) • M) := by
      refine Matrix.inv_eq_right_inv ?_
      have hprod : (1 - (1 / 2 : ℝ) • M) * (1 + (1 / 2 : ℝ) • M) = (-3 : ℝ) • 1 := by
        rw [sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM2,
          smul_smul]
        ext a b; simp [Matrix.one_apply]; split_ifs <;> ring
      rw [Matrix.mul_smul, hprod, smul_smul]; norm_num
    let u₀ : ZMod 4 ⊕ ZMod 4 → ℝ := Sum.elim H₀ E₀
    have hMu₀ : M *ᵥ u₀ = (4 : ℝ) • u₀ := by
      ext (i | i) <;>
        simp [M, maxwellBlockMatrix_def, hD, u₀, E₀, H₀, Matrix.fromBlocks_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec]
    have h1u₀ : (1 + (1 / 2 : ℝ) • M) *ᵥ u₀ = (3 : ℝ) • u₀ := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hMu₀, smul_smul]
      ext a; simp; ring
    have hstep_u₀ : cnStep M 1 u₀ = (-3 : ℝ) • u₀ := by
      rw [cnStep_def, hinv, h1u₀, Matrix.smul_mulVec, Matrix.mulVec_smul, h1u₀, smul_smul,
        smul_smul]
      norm_num
    have hlin (c : ℝ) : cnStep M 1 (c • u₀) = ((-3 : ℝ) * c) • u₀ := by
      rw [cnStep_def, Matrix.mulVec_smul, Matrix.mulVec_smul, ← cnStep_def, hstep_u₀, smul_smul,
        mul_comm]
    have hiter (k : ℕ) : (cnStep M 1)^[k] u₀ = ((-3 : ℝ) ^ k) • u₀ := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, hlin, pow_succ']
    intro U
    have hU : U = ((-3 : ℝ) ^ n) • u₀ := hiter n
    have hE : U ∘ Sum.inr = fun _ ↦ (-3 : ℝ) ^ n := by ext i; simp [hU, u₀, E₀]
    have hH : U ∘ Sum.inl = fun _ ↦ (-3 : ℝ) ^ n := by ext i; simp [hU, u₀, H₀]
    have hpow : (-3 : ℝ) ^ n * (-3 : ℝ) ^ n = (9 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [hE, hH, discreteEnergy_def, discreteL2NormSq_def, discreteL2Inner_def, dotProduct]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hpow]
    push_cast; ring
  have hqp0 : qpOptimalStencil A bNoisy 1 (by norm_num) 2 (by norm_num) = 0 := by
    symm
    refine qpOptimalStencil_unique A bNoisy 1 (by norm_num) 2 (by norm_num)
      (zero_mem_qpFeasibleSet_zero (by norm_num)) fun w hw ↦ ?_
    have hskew : IsSkewStencil w :=
      (mem_eqFeasibleSet_zero_iff_isSkewStencil w).mp (mem_qpFeasibleSet.mp hw).1
    have hsum0 : (∑ ℓ : StencilIdx 1, w ℓ) = 0 := by
      have hneg : (∑ ℓ : StencilIdx 1, w ℓ) = -(∑ ℓ : StencilIdx 1, w ℓ) := calc
        (∑ ℓ : StencilIdx 1, w ℓ) = ∑ ℓ : StencilIdx 1, w (stencilNegEquiv 1 ℓ) :=
          ((stencilNegEquiv 1).sum_comp w).symm
        _ = -(∑ ℓ : StencilIdx 1, w ℓ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [stencilNegEquiv_apply]
          exact hskew.neg_apply ℓ
      linarith
    have hmul : A *ᵥ w = 0 := by
      ext ⟨s, b, i⟩; rw [designMatrix_mulVec_eq, Pi.zero_apply]
      cases b <;> { dsimp only [E, H]; rw [convOp_apply]; simp only [mul_one]; exact hsum0 }
    have hreg : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun ℓ _ ↦ mul_self_nonneg _
    change lsObj A bNoisy 1 0 ≤ lsObj A bNoisy 1 w
    rw [lsObj_apply, lsObj_apply, hmul, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero]
    nlinarith
  exact ⟨hclean, fun w ↦ by rw [hobj_ls]; exact lsObj_nonneg A bNoisy le_rfl w,
    fun hw ↦ by have h := hw.zero_apply; simp [wLS] at h,
    hdisp_ls, hblowup, hqp0,
    isSkewStencil_qpOptimalStencil A bNoisy 1 (by norm_num) 2 (by norm_num),
    fun E₁ H₁ n ↦ discreteEnergy_cnStep_iterate (1 / 4) 1
      (isSkewStencil_qpOptimalStencil A bNoisy 1 (by norm_num) 2 (by norm_num)) E₁ H₁ n⟩

end Witnesses

end Papers.arxiv_2601_01902
