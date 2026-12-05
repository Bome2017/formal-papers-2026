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

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2601_01902.DiscreteOperators

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Data-Driven Stencil Learning and Constrained Quadratic Programming

Formalization of Section 3.1–3.2 (`sec:learning`, eqs. (3.1), (3.3)) of Victory C. Obieke and
Ameh Emmanuel Sunday, *An Energy-Stable Approach for Learning Derivative Operators from Noisy Data
for Maxwell's Equations* (`arXiv:2601.01902v7`, `main_inline_references.tex`).

## Main declarations

* **Training fields and spectral differentiation (Section 3.1)**:
  `Papers.arxiv_2601_01902.fourierSeriesField`,
  `Papers.arxiv_2601_01902.fourierSeriesField_add_period`,
  `Papers.arxiv_2601_01902.hasDerivAt_fourierSeriesField`,
  `Papers.arxiv_2601_01902.discreteWavenumber`,
  `Papers.arxiv_2601_01902.spectralDeriv`,
  `Papers.arxiv_2601_01902.spectralDeriv_add`,
  `Papers.arxiv_2601_01902.spectralDeriv_smul`,
  `Papers.arxiv_2601_01902.spectralDeriv_linear`,
  `Papers.arxiv_2601_01902.spectralDeriv_const`,
  `Papers.arxiv_2601_01902.trainingStatesU`, and
  `Papers.arxiv_2601_01902.trainingDerivsDtU`.
* **Patch extraction and stacked linear system (`\eqref{eq:Awb}`)**:
  `Papers.arxiv_2601_01902.extractPatch`,
  `Papers.arxiv_2601_01902.convOp_eq_dotProduct_extractPatch`,
  `Papers.arxiv_2601_01902.designMatrix`,
  `Papers.arxiv_2601_01902.targetVec`,
  `Papers.arxiv_2601_01902.designMatrix_mulVec_sub_targetVec_eq`,
  `Papers.arxiv_2601_01902.dotProduct_designMatrix_mulVec_sub_targetVec`,
  `Papers.arxiv_2601_01902.sampleIdxEquiv`,
  `Papers.arxiv_2601_01902.lsObj`,
  `Papers.arxiv_2601_01902.lsObj_nonneg`, and
  `Papers.arxiv_2601_01902.continuous_lsObj`.
* **Skew constraints, box bounds, and QP well-posedness (`\eqref{eq:full-qP}`)**:
  `Papers.arxiv_2601_01902.eqFeasibleSet`,
  `Papers.arxiv_2601_01902.boxSet`,
  `Papers.arxiv_2601_01902.qpFeasibleSet`,
  `Papers.arxiv_2601_01902.convex_eqFeasibleSet`,
  `Papers.arxiv_2601_01902.isClosed_eqFeasibleSet`,
  `Papers.arxiv_2601_01902.eqFeasibleSet_nonempty`,
  `Papers.arxiv_2601_01902.convex_boxSet`,
  `Papers.arxiv_2601_01902.isCompact_boxSet`,
  `Papers.arxiv_2601_01902.convex_qpFeasibleSet`,
  `Papers.arxiv_2601_01902.isCompact_qpFeasibleSet`,
  `Papers.arxiv_2601_01902.zero_mem_eqFeasibleSet_zero`,
  `Papers.arxiv_2601_01902.zero_mem_qpFeasibleSet_zero`,
  `Papers.arxiv_2601_01902.mem_eqFeasibleSet_zero_iff_isSkewStencil`,
  `Papers.arxiv_2601_01902.discreteEnergy_eq_const_of_mem_qpFeasibleSet_zero`,
  `Papers.arxiv_2601_01902.lsObjLp`,
  `Papers.arxiv_2601_01902.strongConvexOn_lsObjLp`,
  `Papers.arxiv_2601_01902.strictConvexOn_lsObjLp`,
  `Papers.arxiv_2601_01902.lsObj_midpoint_strict_lt`,
  `Papers.arxiv_2601_01902.existsUnique_isMinOn_lsObj`,
  `Papers.arxiv_2601_01902.existsUnique_isMinOn_qp`,
  `Papers.arxiv_2601_01902.existsUnique_isMinOn_qp_zero`,
  `Papers.arxiv_2601_01902.existsUnique_isMinOn_qpEq`, and
  `Papers.arxiv_2601_01902.existsUnique_isMinOn_qpEq_zero`.
* **Non-vacuity and sharpness witnesses**:
  explicit spectral training data and exact closed-form unique QP minimizer on `N = 4`, `R = 1`,
  `L = 4`, `lam = 1`, `M = 10` (`Papers.arxiv_2601_01902.spectral_qp_witness_four_one`), and
  non-uniqueness sharpness at `lam = 0` (`Papers.arxiv_2601_01902.lam_zero_nonunique_qp_witness`).

## Source correspondence

* Section 3.1 (`sec:learning`, `main_inline_references.tex:370-393`):
  * Periodic Fourier-series Maxwell states and spectral derivatives: `fourierSeriesField`,
    `discreteWavenumber`, `spectralDeriv`, `trainingStatesU`, `trainingDerivsDtU`.
  * Stacked local stencil system `A w ≈ b` (`\eqref{eq:Awb}`): `extractPatch`,
    `convOp_eq_dotProduct_extractPatch`, `designMatrix`, `targetVec`, `sampleIdxEquiv`.
* Section 3.2 (`main_inline_references.tex:394-414`):
  * Tikhonov-regularized least-squares objective and full constrained QP (`\eqref{eq:full-qP}`):
    `lsObj`, `eqFeasibleSet`, `boxSet`, `qpFeasibleSet`, `mem_eqFeasibleSet_zero_iff_isSkewStencil`,
    `discreteEnergy_eq_const_of_mem_qpFeasibleSet_zero`, `strongConvexOn_lsObjLp`,
    `existsUnique_isMinOn_lsObj`, `existsUnique_isMinOn_qp`, `existsUnique_isMinOn_qp_zero`,
    `existsUnique_isMinOn_qpEq`, `existsUnique_isMinOn_qpEq_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open scoped BigOperators Matrix ZMod

/-! ### Spectral Training Data from 1D Maxwell (Section 3.1, `sec:learning`) -/

section SpectralTrainingData

/-- Truncated periodic Fourier-series field
`f(x) = ∑_{m=0}^{mMax-1} amp_m sin(2 π (m + 1) x / L + phase_m)` on `[0, L]`
(Section 3.1, `sec:learning`). -/
noncomputable def fourierSeriesField (L : ℝ) (mMax : ℕ) (amp phase : Fin mMax → ℝ)
    (x : ℝ) : ℝ :=
  ∑ m : Fin mMax, amp m * Real.sin (2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * x / L + phase m)

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.fourierSeriesField`. -/
theorem fourierSeriesField_def (L : ℝ) (mMax : ℕ) (amp phase : Fin mMax → ℝ) :
    fourierSeriesField L mMax amp phase = fun x ↦
      ∑ m : Fin mMax,
        amp m * Real.sin (2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * x / L + phase m) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.fourierSeriesField`. -/
@[simp, grind =]
theorem fourierSeriesField_apply (L : ℝ) (mMax : ℕ) (amp phase : Fin mMax → ℝ) (x : ℝ) :
    fourierSeriesField L mMax amp phase x =
      ∑ m : Fin mMax,
        amp m * Real.sin (2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * x / L + phase m) := by rfl

/-- Periodicity of `Papers.arxiv_2601_01902.fourierSeriesField` with period `L ≠ 0`. -/
theorem fourierSeriesField_add_period {L : ℝ} (hL : L ≠ 0) (mMax : ℕ)
    (amp phase : Fin mMax → ℝ) (x : ℝ) :
    fourierSeriesField L mMax amp phase (x + L) =
      fourierSeriesField L mMax amp phase x := by
  simp only [fourierSeriesField_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  have harg :
      2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * (x + L) / L + phase m =
        (2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * x / L + phase m) +
          ((m.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    field_simp
    ring
  rw [harg]
  exact (Real.sin_periodic.nat_mul (m.1 + 1)) _

/-- Exact analytical spatial derivative of `Papers.arxiv_2601_01902.fourierSeriesField`. -/
theorem hasDerivAt_fourierSeriesField (L : ℝ) (mMax : ℕ) (amp phase : Fin mMax → ℝ) (x : ℝ) :
    HasDerivAt (fourierSeriesField L mMax amp phase)
      (∑ m : Fin mMax,
        amp m * (2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) / L) *
          Real.cos (2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * x / L + phase m)) x := by
  rw [fourierSeriesField_def]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have hfun :
      (fun y : ℝ ↦ 2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * y / L + phase m) =
        fun y : ℝ ↦ (2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) / L) * y + phase m := by
    ext y; ring
  have hlin :
      HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * y / L + phase m)
        (2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) / L) x := by
    rw [hfun]
    simpa using
      ((hasDerivAt_id x).const_mul (2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) / L)).add_const (phase m)
  exact (hlin.sin.const_mul (amp m)).congr_deriv (by ring)

/-- Standard signed discrete Fourier wavenumber on `[0, L]` with `N` uniform grid points:
`2 * π / L * k` for `2 * k.val ≤ N`, and `2 * π / L * (k - N)` otherwise. -/
noncomputable def discreteWavenumber (L : ℝ) (N : ℕ) (k : ZMod N) : ℝ :=
  2 * Real.pi / L * (if 2 * k.val ≤ N then (k.val : ℝ) else (k.val : ℝ) - (N : ℝ))

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.discreteWavenumber`. -/
theorem discreteWavenumber_def (L : ℝ) (N : ℕ) :
    discreteWavenumber L N = fun k ↦
      2 * Real.pi / L * (if 2 * k.val ≤ N then (k.val : ℝ) else (k.val : ℝ) - (N : ℝ)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.discreteWavenumber`. -/
@[simp, grind =]
theorem discreteWavenumber_apply (L : ℝ) (N : ℕ) (k : ZMod N) :
    discreteWavenumber L N k =
      2 * Real.pi / L * (if 2 * k.val ≤ N then (k.val : ℝ) else (k.val : ℝ) - (N : ℝ)) := by rfl

/-- The zeroth discrete Fourier mode has zero wavenumber. -/
theorem discreteWavenumber_zero (L : ℝ) (N : ℕ) : discreteWavenumber L N 0 = 0 := by
  simp [ZMod.val_zero]

/-- Spectral spatial derivative operator `\mathcal{F}^{-1}(i k \widehat{u})` on `ZMod N → ℝ`,
computed via `ZMod.dft` and `ZMod.dft.symm` (Section 3.1, `sec:learning`). -/
noncomputable def spectralDeriv (L : ℝ) {N : ℕ} [NeZero N] (u : ZMod N → ℝ) : ZMod N → ℝ :=
  fun i ↦
    (ZMod.dft.symm
      (fun k ↦ (Complex.I * (discreteWavenumber L N k : ℂ)) *
        ZMod.dft (fun j ↦ (u j : ℂ)) k) i).re

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.spectralDeriv`. -/
theorem spectralDeriv_def (L : ℝ) {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    spectralDeriv L u = fun i ↦
      (ZMod.dft.symm
        (fun k ↦ (Complex.I * (discreteWavenumber L N k : ℂ)) *
          ZMod.dft (fun j ↦ (u j : ℂ)) k) i).re := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.spectralDeriv`. -/
@[simp, grind =]
theorem spectralDeriv_apply (L : ℝ) {N : ℕ} [NeZero N] (u : ZMod N → ℝ) (i : ZMod N) :
    spectralDeriv L u i =
      (ZMod.dft.symm
        (fun k ↦ (Complex.I * (discreteWavenumber L N k : ℂ)) *
          ZMod.dft (fun j ↦ (u j : ℂ)) k) i).re := by rfl

/-- Additivity of `Papers.arxiv_2601_01902.spectralDeriv`. -/
theorem spectralDeriv_add (L : ℝ) {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) :
    spectralDeriv L (u + v) = spectralDeriv L u + spectralDeriv L v := by
  ext i
  have hcast :
      (fun j : ZMod N ↦ ((u + v) j : ℂ)) =
        (fun j : ZMod N ↦ (u j : ℂ)) + (fun j : ZMod N ↦ (v j : ℂ)) := by
    ext j; simp
  have hfreq :
      (fun k : ZMod N ↦ (Complex.I * (discreteWavenumber L N k : ℂ)) *
          ZMod.dft (fun j ↦ ((u + v) j : ℂ)) k) =
        (fun k : ZMod N ↦ (Complex.I * (discreteWavenumber L N k : ℂ)) *
            ZMod.dft (fun j ↦ (u j : ℂ)) k) +
          (fun k : ZMod N ↦ (Complex.I * (discreteWavenumber L N k : ℂ)) *
            ZMod.dft (fun j ↦ (v j : ℂ)) k) := by
    ext k
    rw [hcast, ZMod.dft.map_add, Pi.add_apply, mul_add, Pi.add_apply]
  rw [spectralDeriv_apply, Pi.add_apply, spectralDeriv_apply, spectralDeriv_apply, hfreq,
    ZMod.dft.symm.map_add, Pi.add_apply, Complex.add_re]

/-- Real scalar homogeneity of `Papers.arxiv_2601_01902.spectralDeriv`. -/
theorem spectralDeriv_smul (L : ℝ) {N : ℕ} [NeZero N] (a : ℝ) (u : ZMod N → ℝ) :
    spectralDeriv L (a • u) = a • spectralDeriv L u := by
  ext i
  have hcast :
      (fun j : ZMod N ↦ ((a • u) j : ℂ)) = (a : ℂ) • (fun j : ZMod N ↦ (u j : ℂ)) := by
    ext j; simp
  have hfreq :
      (fun k : ZMod N ↦ (Complex.I * (discreteWavenumber L N k : ℂ)) *
          ZMod.dft (fun j ↦ ((a • u) j : ℂ)) k) =
        (a : ℂ) • (fun k : ZMod N ↦ (Complex.I * (discreteWavenumber L N k : ℂ)) *
          ZMod.dft (fun j ↦ (u j : ℂ)) k) := by
    ext k
    rw [hcast, ZMod.dft.map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [spectralDeriv_apply, Pi.smul_apply, smul_eq_mul, spectralDeriv_apply, hfreq,
    ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- `ℝ`-linearity of `Papers.arxiv_2601_01902.spectralDeriv`. -/
theorem spectralDeriv_linear (L : ℝ) {N : ℕ} [NeZero N] (a b : ℝ) (u v : ZMod N → ℝ) :
    spectralDeriv L (a • u + b • v) = a • spectralDeriv L u + b • spectralDeriv L v := by
  rw [spectralDeriv_add, spectralDeriv_smul, spectralDeriv_smul]

/-- The spectral derivative of a spatially constant periodic grid function vanishes identically. -/
theorem spectralDeriv_const (L : ℝ) {N : ℕ} [NeZero N] (c : ℝ) :
    spectralDeriv L (fun _ : ZMod N ↦ c) = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinv : ZMod.dft.symm (Pi.single 0 ((N : ℂ) * (c : ℂ))) = fun _ : ZMod N ↦ (c : ℂ) := by
    ext j
    rw [ZMod.invDFT_apply, Finset.sum_eq_single 0]
    · simp [inv_mul_cancel_left₀ hN]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro h0
      exact absurd (Finset.mem_univ (0 : ZMod N)) h0
  have hdft : ZMod.dft (fun _ : ZMod N ↦ (c : ℂ)) = Pi.single 0 ((N : ℂ) * (c : ℂ)) := by
    rw [← hinv, ZMod.dft.apply_symm_apply]
  have hfreq :
      (fun k : ZMod N ↦ (Complex.I * (discreteWavenumber L N k : ℂ)) *
        ZMod.dft (fun _ : ZMod N ↦ (c : ℂ)) k) = 0 := by
    ext k
    rw [hdft, Pi.zero_apply]
    by_cases hk : k = 0
    · subst hk
      simp [ZMod.val_zero]
    · simp [Pi.single_eq_of_ne hk]
  ext i
  rw [spectralDeriv_apply, Pi.zero_apply, hfreq, map_zero, Pi.zero_apply, Complex.zero_re]

/-- The spectral derivative of the zero vector is zero. -/
theorem spectralDeriv_zero (L : ℝ) (N : ℕ) [NeZero N] :
    spectralDeriv L (0 : ZMod N → ℝ) = 0 :=
  spectralDeriv_const L 0

/-- Array of spectral training states `U ∈ ℝ^{nSims × 2 × N}` (`sec:learning`), indexed by
`(s, b, i) : Fin nSims × Bool × ZMod N`, with `b = false` storing `E^{(s)}(x_i)` and `b = true`
storing `H^{(s)}(x_i)`. -/
def trainingStatesU {nSims N : ℕ} (E H : Fin nSims → ZMod N → ℝ)
    (idx : Fin nSims × Bool × ZMod N) : ℝ :=
  if idx.2.1 then H idx.1 idx.2.2 else E idx.1 idx.2.2

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.trainingStatesU`. -/
theorem trainingStatesU_def {nSims N : ℕ} (E H : Fin nSims → ZMod N → ℝ) :
    trainingStatesU E H = fun idx ↦ if idx.2.1 then H idx.1 idx.2.2 else E idx.1 idx.2.2 := by rfl

/-- Electric-field component (`false`, corresponding to index `0`) of `trainingStatesU`. -/
@[simp, grind =]
theorem trainingStatesU_false {nSims N : ℕ} (E H : Fin nSims → ZMod N → ℝ)
    (s : Fin nSims) (i : ZMod N) :
    trainingStatesU E H (s, false, i) = E s i := by rfl

/-- Magnetic-field component (`true`, corresponding to index `1`) of `trainingStatesU`. -/
@[simp, grind =]
theorem trainingStatesU_true {nSims N : ℕ} (E H : Fin nSims → ZMod N → ℝ)
    (s : Fin nSims) (i : ZMod N) :
    trainingStatesU E H (s, true, i) = H s i := by rfl

/-- Array of spectral Maxwell time derivatives `dU/dt ∈ ℝ^{nSims × 2 × N}` (`sec:learning`),
obtained from `\partial_t E = \partial_x H` (`b = false`) and `\partial_t H = \partial_x E`
(`b = true`) via `Papers.arxiv_2601_01902.spectralDeriv`. -/
noncomputable def trainingDerivsDtU (L : ℝ) {nSims N : ℕ} [NeZero N]
    (E H : Fin nSims → ZMod N → ℝ) (idx : Fin nSims × Bool × ZMod N) : ℝ :=
  if idx.2.1 then spectralDeriv L (E idx.1) idx.2.2 else spectralDeriv L (H idx.1) idx.2.2

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.trainingDerivsDtU`. -/
theorem trainingDerivsDtU_def (L : ℝ) {nSims N : ℕ} [NeZero N]
    (E H : Fin nSims → ZMod N → ℝ) :
    trainingDerivsDtU L E H = fun idx ↦
      if idx.2.1 then spectralDeriv L (E idx.1) idx.2.2
      else spectralDeriv L (H idx.1) idx.2.2 := by rfl

/-- `\partial_t E^{(s)}(x_i) = \partial_x H^{(s)}(x_i)` component (`false`) of
`trainingDerivsDtU`. -/
@[simp, grind =]
theorem trainingDerivsDtU_false (L : ℝ) {nSims N : ℕ} [NeZero N]
    (E H : Fin nSims → ZMod N → ℝ) (s : Fin nSims) (i : ZMod N) :
    trainingDerivsDtU L E H (s, false, i) = spectralDeriv L (H s) i := by rfl

/-- `\partial_t H^{(s)}(x_i) = \partial_x E^{(s)}(x_i)` component (`true`) of
`trainingDerivsDtU`. -/
@[simp, grind =]
theorem trainingDerivsDtU_true (L : ℝ) {nSims N : ℕ} [NeZero N]
    (E H : Fin nSims → ZMod N → ℝ) (s : Fin nSims) (i : ZMod N) :
    trainingDerivsDtU L E H (s, true, i) = spectralDeriv L (E s) i := by rfl

end SpectralTrainingData

/-! ### Patch Extraction and Regularized Least-Squares System (Section 3.1, `\eqref{eq:Awb}`) -/

section LeastSquaresSystem

/-- Periodic stencil patch `(u_{i - R}, ..., u_{i + R})` around grid node `i : ZMod N`
(Section 3.1, `\eqref{eq:Awb}`). -/
def extractPatch {N : ℕ} (R : ℕ) (u : ZMod N → ℝ) (i : ZMod N) : StencilIdx R → ℝ :=
  fun ℓ ↦ u (i + stencilIdxToZMod N ℓ)

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.extractPatch`. -/
theorem extractPatch_def {N : ℕ} (R : ℕ) (u : ZMod N → ℝ) (i : ZMod N) :
    extractPatch R u i = fun ℓ ↦ u (i + stencilIdxToZMod N ℓ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.extractPatch`. -/
@[simp, grind =]
theorem extractPatch_apply {N : ℕ} (R : ℕ) (u : ZMod N → ℝ) (i : ZMod N) (ℓ : StencilIdx R) :
    extractPatch R u i ℓ = u (i + stencilIdxToZMod N ℓ) := by rfl

/-- Periodic convolution `(convOp w u)_i` equals the Euclidean dot product of the stencil `w` with
the local patch `extractPatch R u i` (`w^\top u_i` in `\eqref{eq:Awb}`). -/
theorem convOp_eq_dotProduct_extractPatch {N R : ℕ} (w : StencilIdx R → ℝ)
    (u : ZMod N → ℝ) (i : ZMod N) :
    convOp w u i = w ⬝ᵥ extractPatch R u i := by
  rw [convOp_apply, dotProduct]
  rfl

/-- Stacked least-squares design matrix `A` over all simulations, field equations (`false` for
`D H ≈ \partial_t E`, `true` for `D E ≈ \partial_t H`), and periodic grid nodes
(Section 3.1, `\eqref{eq:Awb}`). -/
def designMatrix {nSims N : ℕ} (R : ℕ) (E H : Fin nSims → ZMod N → ℝ) :
    Matrix (Fin nSims × Bool × ZMod N) (StencilIdx R) ℝ :=
  Matrix.of fun idx ℓ ↦
    if idx.2.1 then extractPatch R (E idx.1) idx.2.2 ℓ
    else extractPatch R (H idx.1) idx.2.2 ℓ

/-- Definitional formula for `Papers.arxiv_2601_01902.designMatrix`. -/
theorem designMatrix_def {nSims N : ℕ} (R : ℕ) (E H : Fin nSims → ZMod N → ℝ) :
    designMatrix R E H = Matrix.of fun idx ℓ ↦
      if idx.2.1 then extractPatch R (E idx.1) idx.2.2 ℓ
      else extractPatch R (H idx.1) idx.2.2 ℓ := by rfl

/-- Magnetic-patch row (`false`, predicting `\partial_t E`) of
`Papers.arxiv_2601_01902.designMatrix`. -/
@[simp, grind =]
theorem designMatrix_false {nSims N : ℕ} (R : ℕ) (E H : Fin nSims → ZMod N → ℝ)
    (s : Fin nSims) (i : ZMod N) (ℓ : StencilIdx R) :
    designMatrix R E H (s, false, i) ℓ = extractPatch R (H s) i ℓ := by rfl

/-- Electric-patch row (`true`, predicting `\partial_t H`) of
`Papers.arxiv_2601_01902.designMatrix`. -/
@[simp, grind =]
theorem designMatrix_true {nSims N : ℕ} (R : ℕ) (E H : Fin nSims → ZMod N → ℝ)
    (s : Fin nSims) (i : ZMod N) (ℓ : StencilIdx R) :
    designMatrix R E H (s, true, i) ℓ = extractPatch R (E s) i ℓ := by rfl

/-- Stacked least-squares target vector `b` storing `y_i^{(H)} = \partial_t E_i` at `(s, false, i)`
and `y_i^{(E)} = \partial_t H_i` at `(s, true, i)` (Section 3.1, `\eqref{eq:Awb}`). -/
def targetVec {nSims N : ℕ} (dE dH : Fin nSims → ZMod N → ℝ) :
    Fin nSims × Bool × ZMod N → ℝ :=
  fun idx ↦ if idx.2.1 then dH idx.1 idx.2.2 else dE idx.1 idx.2.2

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.targetVec`. -/
theorem targetVec_def {nSims N : ℕ} (dE dH : Fin nSims → ZMod N → ℝ) :
    targetVec dE dH = fun idx ↦ if idx.2.1 then dH idx.1 idx.2.2 else dE idx.1 idx.2.2 := by rfl

/-- `\partial_t E` target entry (`false`) of `Papers.arxiv_2601_01902.targetVec`. -/
@[simp, grind =]
theorem targetVec_false {nSims N : ℕ} (dE dH : Fin nSims → ZMod N → ℝ)
    (s : Fin nSims) (i : ZMod N) :
    targetVec dE dH (s, false, i) = dE s i := by rfl

/-- `\partial_t H` target entry (`true`) of `Papers.arxiv_2601_01902.targetVec`. -/
@[simp, grind =]
theorem targetVec_true {nSims N : ℕ} (dE dH : Fin nSims → ZMod N → ℝ)
    (s : Fin nSims) (i : ZMod N) :
    targetVec dE dH (s, true, i) = dH s i := by rfl

/-- For noiseless spectral training pairs, `targetVec` coincides identically with
`trainingDerivsDtU`. -/
theorem targetVec_spectralDeriv_eq_trainingDerivsDtU (L : ℝ) {nSims N : ℕ} [NeZero N]
    (E H : Fin nSims → ZMod N → ℝ) :
    targetVec (fun s ↦ spectralDeriv L (H s)) (fun s ↦ spectralDeriv L (E s)) =
      trainingDerivsDtU L E H := by rfl

/-- Matrix-vector action of `designMatrix R E H` on a stencil `w` evaluates `convOp w` on `H` and
`E` respectively. -/
theorem designMatrix_mulVec_eq {nSims N R : ℕ} (E H : Fin nSims → ZMod N → ℝ)
    (w : StencilIdx R → ℝ) (idx : Fin nSims × Bool × ZMod N) :
    (designMatrix R E H *ᵥ w) idx =
      if idx.2.1 then convOp w (E idx.1) idx.2.2 else convOp w (H idx.1) idx.2.2 := by
  rcases idx with ⟨s, (_ | _), i⟩
  · change extractPatch R (H s) i ⬝ᵥ w = convOp w (H s) i
    rw [dotProduct_comm, ← convOp_eq_dotProduct_extractPatch]
  · change extractPatch R (E s) i ⬝ᵥ w = convOp w (E s) i
    rw [dotProduct_comm, ← convOp_eq_dotProduct_extractPatch]

/-- Evaluation of `designMatrix R E H *ᵥ w` on the `(s, false, i)` row gives `convOp w (H s) i`. -/
@[simp, grind =]
theorem designMatrix_mulVec_false {nSims N R : ℕ} (E H : Fin nSims → ZMod N → ℝ)
    (w : StencilIdx R → ℝ) (s : Fin nSims) (i : ZMod N) :
    (designMatrix R E H *ᵥ w) (s, false, i) = convOp w (H s) i :=
  designMatrix_mulVec_eq E H w (s, false, i)

/-- Evaluation of `designMatrix R E H *ᵥ w` on the `(s, true, i)` row gives `convOp w (E s) i`. -/
@[simp, grind =]
theorem designMatrix_mulVec_true {nSims N R : ℕ} (E H : Fin nSims → ZMod N → ℝ)
    (w : StencilIdx R → ℝ) (s : Fin nSims) (i : ZMod N) :
    (designMatrix R E H *ᵥ w) (s, true, i) = convOp w (E s) i :=
  designMatrix_mulVec_eq E H w (s, true, i)

/-- Pointwise residual identity linking `designMatrix R E H *ᵥ w - targetVec dE dH` directly to the
semi-discrete Maxwell residuals `convOp w (H s) i - dE s i` and `convOp w (E s) i - dH s i`. -/
theorem designMatrix_mulVec_sub_targetVec_eq {nSims N R : ℕ}
    (E H dE dH : Fin nSims → ZMod N → ℝ) (w : StencilIdx R → ℝ)
    (idx : Fin nSims × Bool × ZMod N) :
    (designMatrix R E H *ᵥ w - targetVec dE dH) idx =
      if idx.2.1 then convOp w (E idx.1) idx.2.2 - dH idx.1 idx.2.2
      else convOp w (H idx.1) idx.2.2 - dE idx.1 idx.2.2 := by
  rcases idx with ⟨s, (_ | _), i⟩ <;> simp

/-- Squared residual norm `(A *ᵥ w - b) ⬝ᵥ (A *ᵥ w - b)` equals the sum over all simulations and
grid nodes of `(convOp w (H s) i - dE s i) ^ 2 + (convOp w (E s) i - dH s i) ^ 2`. -/
theorem dotProduct_designMatrix_mulVec_sub_targetVec {nSims N R : ℕ} [NeZero N]
    (E H dE dH : Fin nSims → ZMod N → ℝ) (w : StencilIdx R → ℝ) :
    (designMatrix R E H *ᵥ w - targetVec dE dH) ⬝ᵥ
        (designMatrix R E H *ᵥ w - targetVec dE dH) =
      ∑ s : Fin nSims,
        ((∑ i : ZMod N, (convOp w (H s) i - dE s i) ^ 2) +
          (∑ i : ZMod N, (convOp w (E s) i - dH s i) ^ 2)) := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_congr rfl]
  intro s _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp [sq]

/-- Canonical row-major flattening equivalence `(Fin nSims × Bool × ZMod N) ≃ Fin (nSims * 2 * N)`
identifying the 3D sample index with a flat row index in `ℝ^{2 nSims N}`. -/
def sampleIdxEquiv (nSims N : ℕ) [NeZero N] :
    (Fin nSims × Bool × ZMod N) ≃ Fin (nSims * 2 * N) where
  toFun idx :=
    ⟨(idx.1.1 * 2 + idx.2.1.toNat) * N + idx.2.2.val, by
      have hs : idx.1.1 < nSims := idx.1.isLt
      have hb : idx.2.1.toNat < 2 := by cases idx.2.1 <;> decide
      have hi : idx.2.2.val < N := ZMod.val_lt idx.2.2
      have h1 : idx.1.1 * 2 + idx.2.1.toNat + 1 ≤ nSims * 2 := by omega
      have h2 : (idx.1.1 * 2 + idx.2.1.toNat + 1) * N ≤ nSims * 2 * N :=
        Nat.mul_le_mul_right N h1
      calc
        (idx.1.1 * 2 + idx.2.1.toNat) * N + idx.2.2.val <
            (idx.1.1 * 2 + idx.2.1.toNat) * N + N := Nat.add_lt_add_left hi _
        _ = (idx.1.1 * 2 + idx.2.1.toNat + 1) * N := by ring
        _ ≤ nSims * 2 * N := h2⟩
  invFun k :=
    let q := k.1 / N
    have hN : 0 < N := NeZero.pos N
    have hq : q < nSims * 2 := (Nat.div_lt_iff_lt_mul hN).mpr k.isLt
    (⟨q / 2, by omega⟩, decide (q % 2 = 1), ((k.1 % N : ℕ) : ZMod N))
  left_inv := by
    rintro ⟨⟨s, hs⟩, b, i⟩
    have hN : 0 < N := NeZero.pos N
    have hi : i.val < N := ZMod.val_lt i
    have hdiv : ((s * 2 + b.toNat) * N + i.val) / N = s * 2 + b.toNat := by
      rw [Nat.mul_comm (s * 2 + b.toNat) N, Nat.mul_add_div hN, Nat.div_eq_of_lt hi, add_zero]
    have hmod : ((s * 2 + b.toNat) * N + i.val) % N = i.val := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
    refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
    · dsimp only
      rw [hdiv]
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    · dsimp only
      rw [hdiv]
      cases b
      · simp only [Bool.toNat_false]
        exact decide_eq_false (by omega)
      · simp only [Bool.toNat_true]
        exact decide_eq_true (by omega)
    · dsimp only
      rw [hmod, ZMod.natCast_zmod_val]
  right_inv := by
    intro ⟨k, hk⟩
    have hN : 0 < N := NeZero.pos N
    have hmod_lt : k % N < N := Nat.mod_lt k hN
    ext
    dsimp only
    rw [ZMod.val_natCast_of_lt hmod_lt]
    have hq : (k / N / 2) * 2 + (decide ((k / N) % 2 = 1)).toNat = k / N := by
      rcases Nat.mod_two_eq_zero_or_one (k / N) with h0 | h1
      · simp only [h0, zero_ne_one, decide_false, Bool.toNat_false]
        omega
      · simp only [h1, decide_true, Bool.toNat_true]
        omega
    rw [hq, Nat.div_add_mod']

/-- Definitional formula for `Papers.arxiv_2601_01902.sampleIdxEquiv` in natural-number
coordinates. -/
theorem sampleIdxEquiv_def (nSims N : ℕ) [NeZero N] (idx : Fin nSims × Bool × ZMod N) :
    ((sampleIdxEquiv nSims N idx : Fin (nSims * 2 * N)) : ℕ) =
      (idx.1.1 * 2 + idx.2.1.toNat) * N + idx.2.2.val := by rfl

/-- Forward coordinate evaluation of `Papers.arxiv_2601_01902.sampleIdxEquiv`. -/
@[simp, grind =]
theorem sampleIdxEquiv_apply (nSims N : ℕ) [NeZero N] (s : Fin nSims) (b : Bool) (i : ZMod N) :
    ((sampleIdxEquiv nSims N (s, b, i) : Fin (nSims * 2 * N)) : ℕ) =
      (s.1 * 2 + b.toNat) * N + i.val := by rfl

/-- Inverse evaluation of `Papers.arxiv_2601_01902.sampleIdxEquiv`. -/
@[simp, grind =]
theorem sampleIdxEquiv_symm_apply (nSims N : ℕ) [NeZero N] (k : Fin (nSims * 2 * N)) :
    (sampleIdxEquiv nSims N).symm k =
      (⟨k.1 / N / 2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
          ((Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr k.isLt)⟩,
        decide ((k.1 / N) % 2 = 1),
        ((k.1 % N : ℕ) : ZMod N)) := by rfl

/-- Tikhonov-regularized least-squares objective
`f(w) = \frac{1}{2} ‖A w - b‖_2^2 + \frac{\lambda}{2} ‖w‖_2^2` (`\eqref{eq:full-qP}`). -/
noncomputable def lsObj {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (w : StencilIdx R → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((A *ᵥ w - b) ⬝ᵥ (A *ᵥ w - b)) + (lam / 2 : ℝ) * (w ⬝ᵥ w)

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.lsObj`. -/
theorem lsObj_def {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) :
    lsObj A b lam = fun w ↦
      (1 / 2 : ℝ) * ((A *ᵥ w - b) ⬝ᵥ (A *ᵥ w - b)) + (lam / 2 : ℝ) * (w ⬝ᵥ w) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.lsObj`. -/
@[simp, grind =]
theorem lsObj_apply {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (w : StencilIdx R → ℝ) :
    lsObj A b lam w =
      (1 / 2 : ℝ) * ((A *ᵥ w - b) ⬝ᵥ (A *ᵥ w - b)) + (lam / 2 : ℝ) * (w ⬝ᵥ w) := by rfl

/-- Nonnegativity of `Papers.arxiv_2601_01902.lsObj` when `0 ≤ lam`. -/
theorem lsObj_nonneg {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (w : StencilIdx R → ℝ) :
    0 ≤ lsObj A b lam w := by
  rw [lsObj_apply]
  have hr : 0 ≤ (A *ᵥ w - b) ⬝ᵥ (A *ᵥ w - b) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((A *ᵥ w - b) i)
  have hw : 0 ≤ w ⬝ᵥ w :=
    Finset.sum_nonneg fun ℓ _ ↦ mul_self_nonneg (w ℓ)
  exact add_nonneg (mul_nonneg (by norm_num) hr) (mul_nonneg (by positivity) hw)

private lemma continuous_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `Papers.arxiv_2601_01902.lsObj`. -/
theorem continuous_lsObj {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) :
    Continuous (lsObj A b lam) := by
  rw [lsObj_def]
  have hmulVec : ∀ i : m, Continuous fun w : StencilIdx R → ℝ ↦ (A *ᵥ w) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_sum_real _ fun ℓ _ ↦ continuous_const.mul (continuous_apply ℓ)
  have hres : Continuous fun w : StencilIdx R → ℝ ↦ (A *ᵥ w - b) ⬝ᵥ (A *ᵥ w - b) := by
    simp only [dotProduct, Pi.sub_apply]
    exact continuous_sum_real _ fun i _ ↦
      ((hmulVec i).sub continuous_const).mul ((hmulVec i).sub continuous_const)
  have hreg : Continuous fun w : StencilIdx R → ℝ ↦ w ⬝ᵥ w := by
    simp only [dotProduct]
    exact continuous_sum_real _ fun ℓ _ ↦ (continuous_apply ℓ).mul (continuous_apply ℓ)
  exact (continuous_const.mul hres).add (continuous_const.mul hreg)

end LeastSquaresSystem

/-! ### Energy Constraints, Box Bounds, and Feasible Sets (Section 3.2, `\eqref{eq:full-qP}`) -/

section FeasibleSets

/-- Affine linear energy-constraint feasible set `\mathcal{C}_{\mathrm{eq}} = {w | C w = d}`
(Section 3.2, `\eqref{eq:full-qP}`). -/
def eqFeasibleSet (R : ℕ) (d : Fin (R + 1) → ℝ) : Set (StencilIdx R → ℝ) :=
  {w | constraintMatrix R *ᵥ w = d}

/-- Definitional formula for `Papers.arxiv_2601_01902.eqFeasibleSet`. -/
theorem eqFeasibleSet_def (R : ℕ) (d : Fin (R + 1) → ℝ) :
    eqFeasibleSet R d = {w | constraintMatrix R *ᵥ w = d} := by rfl

/-- Membership characterization for `Papers.arxiv_2601_01902.eqFeasibleSet`. -/
@[simp, grind =]
theorem mem_eqFeasibleSet {R : ℕ} {d : Fin (R + 1) → ℝ} {w : StencilIdx R → ℝ} :
    w ∈ eqFeasibleSet R d ↔ constraintMatrix R *ᵥ w = d := by rfl

/-- Coordinatewise box-constraint set `[-M, M]^{2R+1}` (Section 3.2, `\eqref{eq:full-qP}`). -/
def boxSet (R : ℕ) (M : ℝ) : Set (StencilIdx R → ℝ) :=
  {w | ∀ ℓ : StencilIdx R, -M ≤ w ℓ ∧ w ℓ ≤ M}

/-- Definitional formula for `Papers.arxiv_2601_01902.boxSet`. -/
theorem boxSet_def (R : ℕ) (M : ℝ) :
    boxSet R M = {w | ∀ ℓ : StencilIdx R, -M ≤ w ℓ ∧ w ℓ ≤ M} := by rfl

/-- Membership characterization for `Papers.arxiv_2601_01902.boxSet`. -/
@[simp, grind =]
theorem mem_boxSet {R : ℕ} {M : ℝ} {w : StencilIdx R → ℝ} :
    w ∈ boxSet R M ↔ ∀ ℓ : StencilIdx R, -M ≤ w ℓ ∧ w ℓ ≤ M := by rfl

/-- Absolute-value characterization `|w_ℓ| ≤ M` of `Papers.arxiv_2601_01902.boxSet`. -/
theorem mem_boxSet_iff_abs_le {R : ℕ} {M : ℝ} {w : StencilIdx R → ℝ} :
    w ∈ boxSet R M ↔ ∀ ℓ : StencilIdx R, |w ℓ| ≤ M := by
  simp only [mem_boxSet, abs_le]

/-- Full quadratic-program feasible set `{w | C w = d} ∩ [-M, M]^{2R+1}` (`\eqref{eq:full-qP}`). -/
def qpFeasibleSet (R : ℕ) (d : Fin (R + 1) → ℝ) (M : ℝ) : Set (StencilIdx R → ℝ) :=
  eqFeasibleSet R d ∩ boxSet R M

/-- Definitional formula for `Papers.arxiv_2601_01902.qpFeasibleSet`. -/
theorem qpFeasibleSet_def (R : ℕ) (d : Fin (R + 1) → ℝ) (M : ℝ) :
    qpFeasibleSet R d M = eqFeasibleSet R d ∩ boxSet R M := by rfl

/-- Membership characterization for `Papers.arxiv_2601_01902.qpFeasibleSet`. -/
@[simp, grind =]
theorem mem_qpFeasibleSet {R : ℕ} {d : Fin (R + 1) → ℝ} {M : ℝ} {w : StencilIdx R → ℝ} :
    w ∈ qpFeasibleSet R d M ↔ w ∈ eqFeasibleSet R d ∧ w ∈ boxSet R M := by rfl

/-- Convexity of the affine equality-constrained set `eqFeasibleSet R d`. -/
theorem convex_eqFeasibleSet (R : ℕ) (d : Fin (R + 1) → ℝ) :
    Convex ℝ (eqFeasibleSet R d) := by
  intro u hu v hv a b _ _ hab
  rw [mem_eqFeasibleSet] at hu hv ⊢
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, ← add_smul, hab, one_smul]

/-- Closedness of the affine equality-constrained set `eqFeasibleSet R d`. -/
theorem isClosed_eqFeasibleSet (R : ℕ) (d : Fin (R + 1) → ℝ) :
    IsClosed (eqFeasibleSet R d) := by
  have hcont : Continuous fun w : StencilIdx R → ℝ ↦ constraintMatrix R *ᵥ w :=
    continuous_pi fun k ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_sum_real _ fun ℓ _ ↦ continuous_const.mul (continuous_apply ℓ)
  exact isClosed_eq hcont continuous_const

/-- Unconditional nonemptiness of `eqFeasibleSet R d` for every `d : Fin (R + 1) → ℝ`, witnessed
via the orthogonal-row Gram identity `C Cᵀ = diag(1, 2, ..., 2)`. -/
theorem eqFeasibleSet_nonempty (R : ℕ) (d : Fin (R + 1) → ℝ) :
    (eqFeasibleSet R d).Nonempty := by
  let y : Fin (R + 1) → ℝ := fun k ↦ (if (k : ℕ) = 0 then (1 : ℝ) else 1 / 2) * d k
  refine ⟨(constraintMatrix R)ᵀ *ᵥ y, ?_⟩
  rw [mem_eqFeasibleSet, Matrix.mulVec_mulVec, constraintMatrix_mul_transpose]
  ext k
  rw [Matrix.mulVec_diagonal]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · simp [y]
  · simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, y]
    ring

private lemma boxSet_eq_univ_pi (R : ℕ) (M : ℝ) :
    boxSet R M = Set.pi Set.univ fun _ : StencilIdx R ↦ Set.Icc (-M) M := by
  ext w
  simp only [mem_boxSet, Set.mem_univ_pi, Set.mem_Icc]

/-- Convexity of the box-constraint set `boxSet R M`. -/
theorem convex_boxSet (R : ℕ) (M : ℝ) : Convex ℝ (boxSet R M) := by
  rw [boxSet_eq_univ_pi]
  exact convex_pi fun _ _ ↦ convex_Icc (-M) M

/-- Compactness of the box-constraint set `boxSet R M`. -/
theorem isCompact_boxSet (R : ℕ) (M : ℝ) : IsCompact (boxSet R M) := by
  rw [boxSet_eq_univ_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Closedness of the box-constraint set `boxSet R M`. -/
theorem isClosed_boxSet (R : ℕ) (M : ℝ) : IsClosed (boxSet R M) :=
  (isCompact_boxSet R M).isClosed

/-- Convexity of the full QP feasible set `qpFeasibleSet R d M`. -/
theorem convex_qpFeasibleSet (R : ℕ) (d : Fin (R + 1) → ℝ) (M : ℝ) :
    Convex ℝ (qpFeasibleSet R d M) :=
  (convex_eqFeasibleSet R d).inter (convex_boxSet R M)

/-- Compactness of the full QP feasible set `qpFeasibleSet R d M`. -/
theorem isCompact_qpFeasibleSet (R : ℕ) (d : Fin (R + 1) → ℝ) (M : ℝ) :
    IsCompact (qpFeasibleSet R d M) :=
  (isCompact_boxSet R M).inter_left (isClosed_eqFeasibleSet R d)

/-- Closedness of the full QP feasible set `qpFeasibleSet R d M`. -/
theorem isClosed_qpFeasibleSet (R : ℕ) (d : Fin (R + 1) → ℝ) (M : ℝ) :
    IsClosed (qpFeasibleSet R d M) :=
  (isCompact_qpFeasibleSet R d M).isClosed

/-- The zero stencil belongs to `eqFeasibleSet R 0`. -/
theorem zero_mem_eqFeasibleSet_zero (R : ℕ) :
    (0 : StencilIdx R → ℝ) ∈ eqFeasibleSet R 0 := by
  simp

/-- When `0 ≤ M`, the zero stencil belongs to `qpFeasibleSet R 0 M`. -/
theorem zero_mem_qpFeasibleSet_zero {R : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    (0 : StencilIdx R → ℝ) ∈ qpFeasibleSet R 0 M :=
  ⟨zero_mem_eqFeasibleSet_zero R, fun _ ↦ ⟨by simp [hM], by simp [hM]⟩⟩

/-- Membership in `eqFeasibleSet R 0` is equivalent to stencil skew-symmetry `IsSkewStencil w`
(Section 3.2, linking `C w = 0` to Section 2.2). -/
theorem mem_eqFeasibleSet_zero_iff_isSkewStencil {R : ℕ} (w : StencilIdx R → ℝ) :
    w ∈ eqFeasibleSet R 0 ↔ IsSkewStencil w :=
  constraintMatrix_mulVec_eq_zero_iff w

/-- Every stencil `w ∈ eqFeasibleSet R 0` induces a skew-adjoint periodic convolution operator
`convOp w` with respect to `discreteL2Inner dx`. -/
theorem isSkewAdjointWrt_convOp_of_mem_eqFeasibleSet_zero {N R : ℕ} [NeZero N] (dx : ℝ)
    {w : StencilIdx R → ℝ} (hw : w ∈ eqFeasibleSet R 0) :
    IsSkewAdjointWrt dx (convOp w : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :=
  isSkewAdjointWrt_convOp_of_isSkewStencil dx ((mem_eqFeasibleSet_zero_iff_isSkewStencil w).mp hw)

/-- Structural energy-conservation guarantee for any feasible stencil `w ∈ qpFeasibleSet R 0 M`
(`\eqref{eq:full-qP}`): every solution `(E, H)` of `IsSemiDiscreteMaxwell (convOp w) E H` conserves
the discrete electromagnetic energy `discreteEnergy dx (E t) (H t)` exactly. -/
theorem discreteEnergy_eq_const_of_mem_qpFeasibleSet_zero {N R : ℕ} [NeZero N] (dx : ℝ)
    {M : ℝ} {w : StencilIdx R → ℝ} (hw : w ∈ qpFeasibleSet R 0 M)
    {E H : ℝ → ZMod N → ℝ} (hsol : IsSemiDiscreteMaxwell (convOp w) E H) (t t₀ : ℝ) :
    discreteEnergy dx (E t) (H t) = discreteEnergy dx (E t₀) (H t₀) :=
  discreteEnergy_eq_const_of_isSkewAdjoint
    (isSkewAdjointWrt_convOp_of_mem_eqFeasibleSet_zero dx hw.1) hsol t t₀

end FeasibleSets

/-! ### Strong Convexity and Unique Existence of QP Solutions (`\eqref{eq:full-qP}`) -/

section QuadraticProgramSolutions

/-- Lift of `Papers.arxiv_2601_01902.lsObj` to the Euclidean Hilbert space
`EuclideanSpace ℝ (StencilIdx R)`. -/
noncomputable def lsObjLp {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ (StencilIdx R)) : ℝ :=
  lsObj A b lam (WithLp.ofLp w)

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.lsObjLp`. -/
theorem lsObjLp_def {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) :
    lsObjLp A b lam = fun w ↦ lsObj A b lam (WithLp.ofLp w) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.lsObjLp`. -/
@[simp, grind =]
theorem lsObjLp_apply {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ (StencilIdx R)) :
    lsObjLp A b lam w = lsObj A b lam (WithLp.ofLp w) := by rfl

private lemma dotProduct_combo_sub {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    {a c : ℝ} (hac : a + c = 1) :
    a * (x ⬝ᵥ x) + c * (y ⬝ᵥ y) - (a • x + c • y) ⬝ᵥ (a • x + c • y) =
      a * c * ((x - y) ⬝ᵥ (x - y)) := by
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    a * (x i * x i) + c * (y i * y i) - (a * x i + c * y i) * (a * x i + c * y i)
      = (a + c) * (a * (x i * x i) + c * (y i * y i)) -
          (a * x i + c * y i) * (a * x i + c * y i) := by rw [hac, one_mul]
    _ = a * c * ((x i - y i) * (x i - y i)) := by ring

private lemma lsObj_combo_sub {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ)
    (u v : StencilIdx R → ℝ) {a c : ℝ} (hac : a + c = 1) :
    a * lsObj A b lam u + c * lsObj A b lam v - lsObj A b lam (a • u + c • v) =
      (a * c / 2) * ((A *ᵥ (u - v)) ⬝ᵥ (A *ᵥ (u - v))) +
        (lam * a * c / 2) * ((u - v) ⬝ᵥ (u - v)) := by
  have hres_combo :
      A *ᵥ (a • u + c • v) - b = a • (A *ᵥ u - b) + c • (A *ᵥ v - b) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * (A *ᵥ u) i + c * (A *ᵥ v) i - b i
        = a * (A *ᵥ u) i + c * (A *ᵥ v) i - (a + c) * b i := by rw [hac, one_mul]
      _ = a * ((A *ᵥ u) i - b i) + c * ((A *ᵥ v) i - b i) := by ring
  have hres_diff : (A *ᵥ u - b) - (A *ᵥ v - b) = A *ᵥ (u - v) := by
    rw [sub_sub_sub_cancel_right, Matrix.mulVec_sub]
  have h1 := dotProduct_combo_sub (A *ᵥ u - b) (A *ᵥ v - b) hac
  rw [← hres_combo, hres_diff] at h1
  have h2 := dotProduct_combo_sub u v hac
  have h1' := congrArg ((1 / 2 : ℝ) * ·) h1
  have h2' := congrArg ((lam / 2) * ·) h2
  simp only [lsObj_apply]
  linarith

private lemma norm_sq_eq_dotProduct_ofLp {R : ℕ} (x : EuclideanSpace ℝ (StencilIdx R)) :
    ‖x‖ ^ 2 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
  rw [PiLp.norm_sq_eq_of_L2, dotProduct]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- `lam`-strong convexity of `lsObjLp A b lam` on `EuclideanSpace ℝ (StencilIdx R)`. -/
theorem strongConvexOn_lsObjLp {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) :
    StrongConvexOn Set.univ lam (lsObjLp A b lam) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  have hphi : ∀ z : EuclideanSpace ℝ (StencilIdx R),
      lsObjLp A b lam z - lam / 2 * ‖z‖ ^ 2 =
        (1 / 2 : ℝ) * ((A *ᵥ WithLp.ofLp z - b) ⬝ᵥ (A *ᵥ WithLp.ofLp z - b)) := fun z ↦ by
    rw [lsObjLp_apply, lsObj_apply, norm_sq_eq_dotProduct_ofLp]
    ring
  simp only [smul_eq_mul, hphi]
  have h0 := lsObj_combo_sub A b 0 (WithLp.ofLp x) (WithLp.ofLp y) hac
  simp only [lsObj_apply, zero_div, zero_mul, add_zero] at h0
  change (1 / 2 : ℝ) *
      ((A *ᵥ (a • WithLp.ofLp x + c • WithLp.ofLp y) - b) ⬝ᵥ
        (A *ᵥ (a • WithLp.ofLp x + c • WithLp.ofLp y) - b)) ≤ _
  have hnn : 0 ≤ (a * c / 2) *
      ((A *ᵥ (WithLp.ofLp x - WithLp.ofLp y)) ⬝ᵥ (A *ᵥ (WithLp.ofLp x - WithLp.ofLp y))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  linarith

/-- Convexity of `lsObjLp A b lam` on `Set.univ` when `0 ≤ lam`. -/
theorem convexOn_lsObjLp {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (lsObjLp A b lam) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  have hid := lsObj_combo_sub A b lam (WithLp.ofLp x) (WithLp.ofLp y) hac
  have h1 : 0 ≤ (a * c / 2) *
      ((A *ᵥ (WithLp.ofLp x - WithLp.ofLp y)) ⬝ᵥ (A *ᵥ (WithLp.ofLp x - WithLp.ofLp y))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  have h2 : 0 ≤ (lam * a * c / 2) *
      ((WithLp.ofLp x - WithLp.ofLp y) ⬝ᵥ (WithLp.ofLp x - WithLp.ofLp y)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦ mul_self_nonneg _)
  simp only [lsObjLp_apply, smul_eq_mul]
  change lsObj A b lam (a • WithLp.ofLp x + c • WithLp.ofLp y) ≤ _
  linarith

/-- Strict convexity of `lsObjLp A b lam` on `Set.univ` when `0 < lam`. -/
theorem strictConvexOn_lsObjLp {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ Set.univ (lsObjLp A b lam) :=
  (strongConvexOn_lsObjLp A b lam).strictConvexOn hlam

/-- Strict midpoint convexity inequality for `lsObj A b lam` on `StencilIdx R → ℝ` when `0 < lam`
and `u ≠ v`. -/
theorem lsObj_midpoint_strict_lt {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {u v : StencilIdx R → ℝ} (huv : u ≠ v) :
    lsObj A b lam ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) <
      (1 / 2 : ℝ) * lsObj A b lam u + (1 / 2 : ℝ) * lsObj A b lam v := by
  have hid := lsObj_combo_sub A b lam u v (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hex : ∃ ℓ : StencilIdx R, (u - v) ℓ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact huv (sub_eq_zero.mp (funext hall))
  obtain ⟨ℓ₀, hℓ₀⟩ := hex
  have hdot_pos : 0 < (u - v) ⬝ᵥ (u - v) := by
    rw [dotProduct]
    exact lt_of_lt_of_le (mul_self_pos.mpr hℓ₀)
      (Finset.single_le_sum (fun ℓ _ ↦ mul_self_nonneg ((u - v) ℓ)) (Finset.mem_univ ℓ₀))
  have hres_nn : 0 ≤ (A *ᵥ (u - v)) ⬝ᵥ (A *ᵥ (u - v)) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hterm1 : 0 ≤ ((1 / 2 : ℝ) * (1 / 2) / 2) * ((A *ᵥ (u - v)) ⬝ᵥ (A *ᵥ (u - v))) :=
    mul_nonneg (by norm_num) hres_nn
  have hterm2 : 0 < (lam * (1 / 2 : ℝ) * (1 / 2) / 2) * ((u - v) ⬝ᵥ (u - v)) :=
    mul_pos (by positivity) hdot_pos
  linarith

private theorem isCompact_sublevel_lsObjLp {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (StencilIdx R) | lsObjLp A b lam x ≤ c} := by
  have hcontLp : Continuous (lsObjLp A b lam) :=
    (continuous_lsObj A b lam).comp (PiLp.continuous_ofLp 2 fun _ : StencilIdx R ↦ ℝ)
  have hclosed : IsClosed {x : EuclideanSpace ℝ (StencilIdx R) | lsObjLp A b lam x ≤ c} :=
    isClosed_le hcontLp continuous_const
  let rad : ℝ := Real.sqrt (2 * max c 0 / lam)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (StencilIdx R)) rad).of_isClosed_subset
    hclosed ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hls : (lam / 2) * ‖x‖ ^ 2 ≤ lsObjLp A b lam x := by
    rw [lsObjLp_apply, lsObj_apply, norm_sq_eq_dotProduct_ofLp]
    have hnn : 0 ≤ (1 / 2 : ℝ) *
        ((A *ᵥ WithLp.ofLp x - b) ⬝ᵥ (A *ᵥ WithLp.ofLp x - b)) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    linarith
  have hsq : ‖x‖ ^ 2 ≤ 2 * max c 0 / lam := by
    rw [le_div_iff₀ hlam]
    have hcx : (lam / 2) * ‖x‖ ^ 2 ≤ max c 0 := hls.trans (hx.trans (le_max_left c 0))
    linarith
  exact (Real.sqrt_sq (norm_nonneg x)).symm.le.trans (Real.sqrt_le_sqrt hsq)

private theorem existsUnique_isMinOn_lsObj_of_isClosed_convex {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {S : Set (StencilIdx R → ℝ)} (hclosed : IsClosed S) (hconv : Convex ℝ S)
    (hne : S.Nonempty) :
    ∃! wStar, wStar ∈ S ∧ ∀ w ∈ S, lsObj A b lam wStar ≤ lsObj A b lam w := by
  obtain ⟨w₀, hw₀⟩ := hne
  let SLp : Set (EuclideanSpace ℝ (StencilIdx R)) := WithLp.ofLp ⁻¹' S
  have hSLp_closed : IsClosed SLp :=
    hclosed.preimage (PiLp.continuous_ofLp 2 fun _ : StencilIdx R ↦ ℝ)
  let KLp : Set (EuclideanSpace ℝ (StencilIdx R)) :=
    {x : EuclideanSpace ℝ (StencilIdx R) | lsObjLp A b lam x ≤ lsObj A b lam w₀} ∩ SLp
  have hKLp_compact : IsCompact KLp :=
    (isCompact_sublevel_lsObjLp A b hlam (lsObj A b lam w₀)).inter_right hSLp_closed
  have hw₀K : WithLp.toLp 2 w₀ ∈ KLp :=
    ⟨show lsObjLp A b lam (WithLp.toLp 2 w₀) ≤ lsObj A b lam w₀ by simp, hw₀⟩
  have hcontLp : Continuous (lsObjLp A b lam) :=
    (continuous_lsObj A b lam).comp (PiLp.continuous_ofLp 2 fun _ : StencilIdx R ↦ ℝ)
  obtain ⟨xStar, hxK, hxMin⟩ :=
    hKLp_compact.exists_isMinOn ⟨WithLp.toLp 2 w₀, hw₀K⟩ hcontLp.continuousOn
  have hwStar_min : ∀ w ∈ S, lsObj A b lam (WithLp.ofLp xStar) ≤ lsObj A b lam w := by
    intro w hw
    by_cases hle : lsObj A b lam w ≤ lsObj A b lam w₀
    · exact hxMin ⟨show lsObjLp A b lam (WithLp.toLp 2 w) ≤ lsObj A b lam w₀ by simpa using hle, hw⟩
    · exact (hxMin hw₀K).trans (lt_of_not_ge hle).le
  refine ⟨WithLp.ofLp xStar, ⟨hxK.2, hwStar_min⟩, ?_⟩
  rintro y ⟨hyS, hyMin⟩
  by_contra hne_y
  have hmidS : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • WithLp.ofLp xStar ∈ S :=
    hconv hyS hxK.2 (by norm_num) (by norm_num) (by norm_num)
  have hstrict := lsObj_midpoint_strict_lt A b hlam hne_y
  have hge : lsObj A b lam y ≤
      lsObj A b lam ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • WithLp.ofLp xStar) := hyMin _ hmidS
  have heq : lsObj A b lam y = lsObj A b lam (WithLp.ofLp xStar) :=
    le_antisymm (hyMin _ hxK.2) (hwStar_min _ hyS)
  linarith

/-- Existence and uniqueness of the global unconstrained Tikhonov least-squares minimizer
when `0 < lam`. -/
theorem existsUnique_isMinOn_lsObj {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃! wStar : StencilIdx R → ℝ, IsMinOn (lsObj A b lam) Set.univ wStar := by
  obtain ⟨wStar, ⟨_, hwMin⟩, hwUniq⟩ :=
    existsUnique_isMinOn_lsObj_of_isClosed_convex A b hlam
      isClosed_univ convex_univ Set.univ_nonempty
  exact ⟨wStar, fun w _ ↦ hwMin w (Set.mem_univ w), fun w hw ↦
    hwUniq w ⟨Set.mem_univ w, fun v _ ↦ hw (Set.mem_univ v)⟩⟩

/-- Existence and uniqueness of the optimal stencil for the full physics-constrained convex
quadratic program `\eqref{eq:full-qP}` when `0 < lam` and `(qpFeasibleSet R d M).Nonempty`. -/
theorem existsUnique_isMinOn_qp {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {d : Fin (R + 1) → ℝ} {M : ℝ} (hne : (qpFeasibleSet R d M).Nonempty) :
    ∃! wStar ∈ qpFeasibleSet R d M,
      ∀ w ∈ qpFeasibleSet R d M, lsObj A b lam wStar ≤ lsObj A b lam w :=
  existsUnique_isMinOn_lsObj_of_isClosed_convex A b hlam
    (isClosed_qpFeasibleSet R d M) (convex_qpFeasibleSet R d M) hne

/-- Existence and uniqueness of the optimal stencil for `\eqref{eq:full-qP}` under the homogeneous
skew-adjointness constraint `d = 0` and `0 ≤ M` (`0 < lam`). -/
theorem existsUnique_isMinOn_qp_zero {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃! wStar ∈ qpFeasibleSet R 0 M,
      ∀ w ∈ qpFeasibleSet R 0 M, lsObj A b lam wStar ≤ lsObj A b lam w :=
  existsUnique_isMinOn_qp A b hlam ⟨0, zero_mem_qpFeasibleSet_zero hM⟩

/-- Existence and uniqueness of the optimal stencil for the equality-constrained quadratic program
the equality-constrained relaxation when `0 < lam`. -/
theorem existsUnique_isMinOn_qpEq {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (d : Fin (R + 1) → ℝ) :
    ∃! wStar ∈ eqFeasibleSet R d,
      ∀ w ∈ eqFeasibleSet R d, lsObj A b lam wStar ≤ lsObj A b lam w :=
  existsUnique_isMinOn_lsObj_of_isClosed_convex A b hlam
    (isClosed_eqFeasibleSet R d) (convex_eqFeasibleSet R d) (eqFeasibleSet_nonempty R d)

/-- Existence and uniqueness of the equality-constrained optimal stencil under the homogeneous
skew-adjointness constraint `d = 0` (`0 < lam`). -/
theorem existsUnique_isMinOn_qpEq_zero {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃! wStar ∈ eqFeasibleSet R 0,
      ∀ w ∈ eqFeasibleSet R 0, lsObj A b lam wStar ≤ lsObj A b lam w :=
  existsUnique_isMinOn_qpEq A b hlam 0

end QuadraticProgramSolutions

/-! ### Concrete Spectral-Data and QP Minimizer Witnesses (`N = 4`, `R = 1`, `L = 4`) -/

section Witnesses

private noncomputable def witnessEField (x : ℝ) : ℝ :=
  fourierSeriesField 4 1 (fun _ ↦ 1) (fun _ ↦ 0) x

private noncomputable def witnessHField (x : ℝ) : ℝ :=
  fourierSeriesField 4 1 (fun _ ↦ 1) (fun _ ↦ Real.pi / 2) x

private noncomputable def witnessGridE : Fin 1 → ZMod 4 → ℝ :=
  fun _ i ↦ witnessEField (gridPoint 4 4 i)

private noncomputable def witnessGridH : Fin 1 → ZMod 4 → ℝ :=
  fun _ i ↦ witnessHField (gridPoint 4 4 i)

private noncomputable def witnessGridDE : Fin 1 → ZMod 4 → ℝ :=
  fun s ↦ spectralDeriv 4 (witnessGridH s)

private noncomputable def witnessGridDH : Fin 1 → ZMod 4 → ℝ :=
  fun s ↦ spectralDeriv 4 (witnessGridE s)

private lemma zmod4_eq_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma sum_zmod4_real (f : ZMod 4 → ℝ) :
    (∑ i : ZMod 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sum_zmod4_complex (f : ZMod 4 → ℂ) :
    (∑ i : ZMod 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma stdAddChar4_zero : ZMod.stdAddChar (0 : ZMod 4) = 1 :=
  AddChar.map_zero_eq_one _

private lemma stdAddChar4_one : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
  have hcast : (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) := by simp
  rw [hcast, ZMod.stdAddChar_coe]
  norm_num
  have hexp : 2 * ↑Real.pi * Complex.I / 4 = ↑(Real.pi / 2) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I]
  push_cast
  simp

private lemma stdAddChar4_two : ZMod.stdAddChar (2 : ZMod 4) = -1 :=
  ZMod.stdAddChar_half_period (L := 4) (h := 2) rfl

private lemma stdAddChar4_three : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
  have h3 : (3 : ZMod 4) = 2 + 1 := by decide
  rw [h3, AddChar.map_add_eq_mul, stdAddChar4_two, stdAddChar4_one]
  ring

private lemma witnessGridE_vals :
    witnessGridE 0 0 = 0 ∧ witnessGridE 0 1 = 1 ∧
      witnessGridE 0 2 = 0 ∧ witnessGridE 0 3 = -1 := by
  have hv0 : (0 : ZMod 4).val = 0 := by decide
  have hv1 : (1 : ZMod 4).val = 1 := by decide
  have hv2 : (2 : ZMod 4).val = 2 := by decide
  have hv3 : (3 : ZMod 4).val = 3 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [witnessGridE, witnessEField, gridPoint_apply, gridStep_def, hv0]
  · simp only [witnessGridE, witnessEField, fourierSeriesField_apply, Fin.sum_univ_one,
      Fin.val_zero, gridPoint_apply, gridStep_def, hv1]
    have harg : 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * (↑(1 : ℕ) * (4 / ↑(4 : ℕ))) / 4 + 0 =
        Real.pi / 2 := by push_cast; ring
    rw [harg, Real.sin_pi_div_two, mul_one]
  · simp only [witnessGridE, witnessEField, fourierSeriesField_apply, Fin.sum_univ_one,
      Fin.val_zero, gridPoint_apply, gridStep_def, hv2]
    have harg : 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * (↑(2 : ℕ) * (4 / ↑(4 : ℕ))) / 4 + 0 =
        Real.pi := by push_cast; ring
    rw [harg, Real.sin_pi, mul_zero]
  · simp only [witnessGridE, witnessEField, fourierSeriesField_apply, Fin.sum_univ_one,
      Fin.val_zero, gridPoint_apply, gridStep_def, hv3]
    have harg : 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * (↑(3 : ℕ) * (4 / ↑(4 : ℕ))) / 4 + 0 =
        Real.pi / 2 + Real.pi := by push_cast; ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_two, one_mul]

private lemma witnessGridH_vals :
    witnessGridH 0 0 = 1 ∧ witnessGridH 0 1 = 0 ∧
      witnessGridH 0 2 = -1 ∧ witnessGridH 0 3 = 0 := by
  have hv0 : (0 : ZMod 4).val = 0 := by decide
  have hv1 : (1 : ZMod 4).val = 1 := by decide
  have hv2 : (2 : ZMod 4).val = 2 := by decide
  have hv3 : (3 : ZMod 4).val = 3 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [witnessGridH, witnessHField, fourierSeriesField_apply, Fin.sum_univ_one,
      Fin.val_zero, gridPoint_apply, gridStep_def, hv0]
    have harg : 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * (↑(0 : ℕ) * (4 / ↑(4 : ℕ))) / 4 +
        Real.pi / 2 = Real.pi / 2 := by push_cast; ring
    rw [harg, Real.sin_pi_div_two, mul_one]
  · simp only [witnessGridH, witnessHField, fourierSeriesField_apply, Fin.sum_univ_one,
      Fin.val_zero, gridPoint_apply, gridStep_def, hv1]
    have harg : 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * (↑(1 : ℕ) * (4 / ↑(4 : ℕ))) / 4 +
        Real.pi / 2 = Real.pi := by push_cast; ring
    rw [harg, Real.sin_pi, mul_zero]
  · simp only [witnessGridH, witnessHField, fourierSeriesField_apply, Fin.sum_univ_one,
      Fin.val_zero, gridPoint_apply, gridStep_def, hv2]
    have harg : 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * (↑(2 : ℕ) * (4 / ↑(4 : ℕ))) / 4 +
        Real.pi / 2 = Real.pi / 2 + Real.pi := by push_cast; ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_two, one_mul]
  · simp only [witnessGridH, witnessHField, fourierSeriesField_apply, Fin.sum_univ_one,
      Fin.val_zero, gridPoint_apply, gridStep_def, hv3]
    have harg : 2 * Real.pi * ((0 + 1 : ℕ) : ℝ) * (↑(3 : ℕ) * (4 / ↑(4 : ℕ))) / 4 +
        Real.pi / 2 = 2 * Real.pi := by push_cast; ring
    rw [harg, Real.sin_two_pi, mul_zero]

private lemma discreteWavenumber_four_vals :
    discreteWavenumber 4 4 0 = 0 ∧ discreteWavenumber 4 4 1 = Real.pi / 2 ∧
      discreteWavenumber 4 4 2 = Real.pi ∧ discreteWavenumber 4 4 3 = -(Real.pi / 2) := by
  have hv0 : (0 : ZMod 4).val = 0 := by decide
  have hv1 : (1 : ZMod 4).val = 1 := by decide
  have hv2 : (2 : ZMod 4).val = 2 := by decide
  have hv3 : (3 : ZMod 4).val = 3 := by decide
  refine ⟨by simp [hv0], ?_, ?_, ?_⟩
  · simp only [discreteWavenumber_apply, hv1]; norm_num; ring
  · simp only [discreteWavenumber_apply, hv2]; norm_num; ring
  · simp only [discreteWavenumber_apply, hv3]; norm_num; ring

private lemma dft_witnessGridE_vals :
    ZMod.dft (fun j : ZMod 4 ↦ (witnessGridE 0 j : ℂ)) 0 = 0 ∧
      ZMod.dft (fun j : ZMod 4 ↦ (witnessGridE 0 j : ℂ)) 1 = -2 * Complex.I ∧
      ZMod.dft (fun j : ZMod 4 ↦ (witnessGridE 0 j : ℂ)) 2 = 0 ∧
      ZMod.dft (fun j : ZMod 4 ↦ (witnessGridE 0 j : ℂ)) 3 = 2 * Complex.I := by
  obtain ⟨hE0, hE1, hE2, hE3⟩ := witnessGridE_vals
  have eval_k (k : ZMod 4) :
      ZMod.dft (fun j : ZMod 4 ↦ (witnessGridE 0 j : ℂ)) k =
        ZMod.stdAddChar (-k) - ZMod.stdAddChar (-(3 * k)) := by
    rw [ZMod.dft_apply, sum_zmod4_complex, hE0, hE1, hE2, hE3]
    simp [smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [eval_k]
  · simp
  · rw [show -(1 : ZMod 4) = 3 by decide, show -(3 * (1 : ZMod 4)) = 1 by decide,
      stdAddChar4_three, stdAddChar4_one]; ring
  · rw [show -(2 : ZMod 4) = 2 by decide, show -(3 * (2 : ZMod 4)) = 2 by decide]; ring
  · rw [show -(3 : ZMod 4) = 1 by decide, show -(3 * (3 : ZMod 4)) = 3 by decide,
      stdAddChar4_one, stdAddChar4_three]; ring

private lemma dft_witnessGridH_vals :
    ZMod.dft (fun j : ZMod 4 ↦ (witnessGridH 0 j : ℂ)) 0 = 0 ∧
      ZMod.dft (fun j : ZMod 4 ↦ (witnessGridH 0 j : ℂ)) 1 = 2 ∧
      ZMod.dft (fun j : ZMod 4 ↦ (witnessGridH 0 j : ℂ)) 2 = 0 ∧
      ZMod.dft (fun j : ZMod 4 ↦ (witnessGridH 0 j : ℂ)) 3 = 2 := by
  obtain ⟨hH0, hH1, hH2, hH3⟩ := witnessGridH_vals
  have eval_k (k : ZMod 4) :
      ZMod.dft (fun j : ZMod 4 ↦ (witnessGridH 0 j : ℂ)) k =
        1 - ZMod.stdAddChar (-(2 * k)) := by
    rw [ZMod.dft_apply, sum_zmod4_complex, hH0, hH1, hH2, hH3]
    simp [smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [eval_k]
  · simp
  · rw [show -(2 * (1 : ZMod 4)) = 2 by decide, stdAddChar4_two]; ring
  · rw [show -(2 * (2 : ZMod 4)) = 0 by decide, stdAddChar4_zero]; ring
  · rw [show -(2 * (3 : ZMod 4)) = 2 by decide, stdAddChar4_two]; ring

private lemma witnessGridDH_vals :
    witnessGridDH 0 0 = Real.pi / 2 ∧ witnessGridDH 0 1 = 0 ∧
      witnessGridDH 0 2 = -(Real.pi / 2) ∧ witnessGridDH 0 3 = 0 := by
  obtain ⟨hk0, hk1, hk2, hk3⟩ := discreteWavenumber_four_vals
  obtain ⟨hf0, hf1, hf2, hf3⟩ := dft_witnessGridE_vals
  have eval_i (i : ZMod 4) :
      witnessGridDH 0 i =
        (((4 : ℂ)⁻¹ * ((ZMod.stdAddChar i + ZMod.stdAddChar (3 * i)) * ↑Real.pi))).re := by
    rw [witnessGridDH, spectralDeriv_apply, ZMod.invDFT_apply, sum_zmod4_complex,
      hk0, hk1, hk2, hk3, hf0, hf1, hf2, hf3]
    congr 1
    simp only [Nat.cast_ofNat, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [eval_i]
  · rw [show (3 * (0 : ZMod 4)) = 0 by decide, stdAddChar4_zero]
    have hc : (4 : ℂ)⁻¹ * ((1 + 1) * ↑Real.pi) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.ofReal_re]
  · rw [show (3 * (1 : ZMod 4)) = 3 by decide, stdAddChar4_one, stdAddChar4_three]
    simp
  · rw [show (3 * (2 : ZMod 4)) = 2 by decide, stdAddChar4_two]
    have hc : (4 : ℂ)⁻¹ * ((-1 + -1) * ↑Real.pi) = ((-(Real.pi / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
  · rw [show (3 * (3 : ZMod 4)) = 1 by decide, stdAddChar4_three, stdAddChar4_one]
    simp

private lemma witnessGridDE_vals :
    witnessGridDE 0 0 = 0 ∧ witnessGridDE 0 1 = -(Real.pi / 2) ∧
      witnessGridDE 0 2 = 0 ∧ witnessGridDE 0 3 = Real.pi / 2 := by
  obtain ⟨hk0, hk1, hk2, hk3⟩ := discreteWavenumber_four_vals
  obtain ⟨hf0, hf1, hf2, hf3⟩ := dft_witnessGridH_vals
  have eval_i (i : ZMod 4) :
      witnessGridDE 0 i =
        (((4 : ℂ)⁻¹ *
          ((ZMod.stdAddChar i - ZMod.stdAddChar (3 * i)) * Complex.I * ↑Real.pi))).re := by
    rw [witnessGridDE, spectralDeriv_apply, ZMod.invDFT_apply, sum_zmod4_complex,
      hk0, hk1, hk2, hk3, hf0, hf1, hf2, hf3]
    congr 1
    simp only [Nat.cast_ofNat, one_mul, Complex.ofReal_zero, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [eval_i]
  · rw [show (3 * (0 : ZMod 4)) = 0 by decide, stdAddChar4_zero]
    simp
  · rw [show (3 * (1 : ZMod 4)) = 3 by decide, stdAddChar4_one, stdAddChar4_three]
    have hc : (4 : ℂ)⁻¹ * ((Complex.I - -Complex.I) * Complex.I * ↑Real.pi) =
        ((-(Real.pi / 2) : ℝ) : ℂ) := by
      ring_nf; rw [Complex.I_sq]; push_cast; ring
    rw [hc, Complex.ofReal_re]
  · rw [show (3 * (2 : ZMod 4)) = 2 by decide, stdAddChar4_two]
    simp
  · rw [show (3 * (3 : ZMod 4)) = 1 by decide, stdAddChar4_three, stdAddChar4_one]
    have hc : (4 : ℂ)⁻¹ * ((-Complex.I - Complex.I) * Complex.I * ↑Real.pi) =
        ((Real.pi / 2 : ℝ) : ℂ) := by
      ring_nf; rw [Complex.I_sq]; push_cast; ring
    rw [hc, Complex.ofReal_re]

private lemma lsObj_witness_decomposition (w : StencilIdx 1 → ℝ) :
    let A := designMatrix 1 witnessGridE witnessGridH
    let b := targetVec witnessGridDE witnessGridDH
    let wm := w (stencilNegNat 1 le_rfl)
    let w0 := w stencilZero
    let wp := w (stencilOfNat 1 le_rfl)
    lsObj A b 1 w =
      (5 / 2 : ℝ) * w0 ^ 2 + ((wp + wm) / 2) ^ 2 +
        9 * ((wp - wm) / 2 - 2 * Real.pi / 9) ^ 2 + Real.pi ^ 2 / 18 := by
  intro A b wm w0 wp
  obtain ⟨hE0, hE1, hE2, hE3⟩ := witnessGridE_vals
  obtain ⟨hH0, hH1, hH2, hH3⟩ := witnessGridH_vals
  obtain ⟨hdE0, hdE1, hdE2, hdE3⟩ := witnessGridDE_vals
  obtain ⟨hdH0, hdH1, hdH2, hdH3⟩ := witnessGridDH_vals
  have hst0 : stencilEquivFin 1 0 = stencilNegNat 1 le_rfl := by ext; simp
  have hst1 : stencilEquivFin 1 1 = stencilZero := by ext; simp
  have hst2 : stencilEquivFin 1 2 = stencilOfNat 1 le_rfl := by ext; simp
  have hconv (u : ZMod 4 → ℝ) (i : ZMod 4) :
      convOp w u i = wm * u (i + 3) + w0 * u i + wp * u (i + 1) := by
    rw [convOp_apply, ← Equiv.sum_comp (stencilEquivFin 1), Fin.sum_univ_three,
      hst0, hst1, hst2]
    have hm1 : stencilIdxToZMod 4 (stencilNegNat 1 le_rfl) = (3 : ZMod 4) := by
      rw [stencilIdxToZMod_apply, coe_stencilNegNat]; decide
    have h0 : stencilIdxToZMod 4 (stencilZero : StencilIdx 1) = 0 := by simp
    have hp1 : stencilIdxToZMod 4 (stencilOfNat 1 le_rfl) = (1 : ZMod 4) := by
      rw [stencilIdxToZMod_apply, coe_stencilOfNat]; decide
    rw [hm1, h0, hp1, add_zero]
  have hwdot : w ⬝ᵥ w = wm ^ 2 + w0 ^ 2 + wp ^ 2 := by
    rw [dotProduct, ← Equiv.sum_comp (stencilEquivFin 1), Fin.sum_univ_three,
      hst0, hst1, hst2]
    dsimp only [wm, w0, wp]
    ring
  rw [lsObj_apply, dotProduct_designMatrix_mulVec_sub_targetVec, Fin.sum_univ_one,
    sum_zmod4_real, sum_zmod4_real, hwdot]
  simp only [hconv]
  rw [show (0 : ZMod 4) + 3 = 3 by decide, show (0 : ZMod 4) + 1 = 1 by decide,
    show (1 : ZMod 4) + 3 = 0 by decide, show (1 : ZMod 4) + 1 = 2 by decide,
    show (2 : ZMod 4) + 3 = 1 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
    show (3 : ZMod 4) + 3 = 2 by decide, show (3 : ZMod 4) + 1 = 0 by decide]
  rw [hE0, hE1, hE2, hE3, hH0, hH1, hH2, hH3, hdE0, hdE1, hdE2, hdE3,
    hdH0, hdH1, hdH2, hdH3]
  ring

private lemma stencilIdx_one_cases (ℓ : StencilIdx 1) :
    ℓ = stencilNegNat 1 le_rfl ∨ ℓ = stencilZero ∨ ℓ = stencilOfNat 1 le_rfl := by
  have h1 := stencilIdx_lower_le ℓ
  have h2 := stencilIdx_le_upper ℓ
  have hcases : ℓ.1 = -1 ∨ ℓ.1 = 0 ∨ ℓ.1 = 1 := by omega
  rcases hcases with hm | h0 | hp
  · refine Or.inl (Subtype.ext ?_)
    simp only [hm, coe_stencilNegNat, Nat.cast_one]
  · refine Or.inr (Or.inl (Subtype.ext ?_))
    simp only [h0, coe_stencilZero]
  · refine Or.inr (Or.inr (Subtype.ext ?_))
    simp only [hp, coe_stencilOfNat, Nat.cast_one]

/-- Explicit optimal stencil `w⋆_ℓ = (2 π / 9) ℓ` on `StencilIdx 1` for the spectral training
witness on `N = 4`, `R = 1`, `L = 4`, `lam = 1`, `M = 10`. -/
noncomputable def witnessOptimalStencil : StencilIdx 1 → ℝ :=
  fun ℓ ↦ (2 * Real.pi / 9) * (ℓ.1 : ℝ)

/-- Function-level definitional formula for `Papers.arxiv_2601_01902.witnessOptimalStencil`. -/
theorem witnessOptimalStencil_def :
    witnessOptimalStencil = fun ℓ : StencilIdx 1 ↦ (2 * Real.pi / 9) * (ℓ.1 : ℝ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2601_01902.witnessOptimalStencil`. -/
@[simp, grind =]
theorem witnessOptimalStencil_apply (ℓ : StencilIdx 1) :
    witnessOptimalStencil ℓ = (2 * Real.pi / 9) * (ℓ.1 : ℝ) := by rfl

/-- Intended-domain non-vacuity witness on `N = 4`, `R = 1`, `L = 4`, `lam = 1`, `M = 10`:
constructs periodic `fourierSeriesField` Maxwell states `E(x) = sin(π x / 2)` and
`H(x) = cos(π x / 2)`, computes their exact FFT `spectralDeriv` time derivatives, assembles
`designMatrix` and `targetVec`, and proves that `witnessOptimalStencil` (`w⋆_ℓ = (2 π / 9) ℓ`) is
nonzero, skew-symmetric, strictly interior to `[-10, 10]^3`, and the unique minimizer of
`\eqref{eq:full-qP}`. -/
theorem spectral_qp_witness_four_one :
    let E : Fin 1 → ZMod 4 → ℝ :=
      fun _ i ↦ fourierSeriesField 4 1 (fun _ ↦ 1) (fun _ ↦ 0) (gridPoint 4 4 i)
    let H : Fin 1 → ZMod 4 → ℝ :=
      fun _ i ↦ fourierSeriesField 4 1 (fun _ ↦ 1) (fun _ ↦ Real.pi / 2) (gridPoint 4 4 i)
    let dE : Fin 1 → ZMod 4 → ℝ := fun s ↦ spectralDeriv 4 (H s)
    let dH : Fin 1 → ZMod 4 → ℝ := fun s ↦ spectralDeriv 4 (E s)
    let A := designMatrix 1 E H
    let b := targetVec dE dH
    dH 0 0 = Real.pi / 2 ∧
      dE 0 1 = -(Real.pi / 2) ∧
      witnessOptimalStencil ≠ 0 ∧
      IsSkewStencil witnessOptimalStencil ∧
      witnessOptimalStencil ∈ qpFeasibleSet 1 0 10 ∧
      (∀ w ∈ qpFeasibleSet 1 0 10,
        lsObj A b 1 witnessOptimalStencil ≤ lsObj A b 1 w) ∧
      (∀ w ∈ qpFeasibleSet 1 0 10,
        (∀ v ∈ qpFeasibleSet 1 0 10, lsObj A b 1 w ≤ lsObj A b 1 v) →
          w = witnessOptimalStencil) := by
  change witnessGridDH 0 0 = Real.pi / 2 ∧
    witnessGridDE 0 1 = -(Real.pi / 2) ∧
    witnessOptimalStencil ≠ 0 ∧
    IsSkewStencil witnessOptimalStencil ∧
    witnessOptimalStencil ∈ qpFeasibleSet 1 0 10 ∧
    (∀ w ∈ qpFeasibleSet 1 0 10,
      lsObj (designMatrix 1 witnessGridE witnessGridH)
        (targetVec witnessGridDE witnessGridDH) 1 witnessOptimalStencil ≤
      lsObj (designMatrix 1 witnessGridE witnessGridH)
        (targetVec witnessGridDE witnessGridDH) 1 w) ∧
    (∀ w ∈ qpFeasibleSet 1 0 10,
      (∀ v ∈ qpFeasibleSet 1 0 10,
        lsObj (designMatrix 1 witnessGridE witnessGridH)
          (targetVec witnessGridDE witnessGridDH) 1 w ≤
        lsObj (designMatrix 1 witnessGridE witnessGridH)
          (targetVec witnessGridDE witnessGridDH) 1 v) →
        w = witnessOptimalStencil)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hskew : IsSkewStencil witnessOptimalStencil := by
    rw [isSkewStencil_iff]
    intro ℓ
    simp [witnessOptimalStencil_apply]
  have hfeas : witnessOptimalStencil ∈ qpFeasibleSet 1 0 10 := by
    refine ⟨(mem_eqFeasibleSet_zero_iff_isSkewStencil _).mpr hskew, fun ℓ ↦ ?_⟩
    rcases stencilIdx_one_cases ℓ with rfl | rfl | rfl <;>
      simp only [witnessOptimalStencil_apply, coe_stencilNegNat, coe_stencilZero,
        coe_stencilOfNat] <;>
      constructor <;> linarith
  have hval_opt :
      lsObj (designMatrix 1 witnessGridE witnessGridH)
        (targetVec witnessGridDE witnessGridDH) 1 witnessOptimalStencil =
        Real.pi ^ 2 / 18 := by
    rw [lsObj_witness_decomposition]
    simp only [witnessOptimalStencil_apply, coe_stencilNegNat, coe_stencilZero, coe_stencilOfNat]
    ring
  have hmin : ∀ w : StencilIdx 1 → ℝ,
      lsObj (designMatrix 1 witnessGridE witnessGridH)
        (targetVec witnessGridDE witnessGridDH) 1 witnessOptimalStencil ≤
      lsObj (designMatrix 1 witnessGridE witnessGridH)
        (targetVec witnessGridDE witnessGridDH) 1 w := by
    intro w
    rw [hval_opt, lsObj_witness_decomposition w]
    nlinarith [sq_nonneg (w stencilZero),
      sq_nonneg ((w (stencilOfNat 1 le_rfl) + w (stencilNegNat 1 le_rfl)) / 2),
      sq_nonneg ((w (stencilOfNat 1 le_rfl) - w (stencilNegNat 1 le_rfl)) / 2 -
        2 * Real.pi / 9)]
  refine ⟨witnessGridDH_vals.1, witnessGridDE_vals.2.1, ?_, hskew, hfeas,
    fun w _ ↦ hmin w, ?_⟩
  · intro h0
    have hev := congrFun h0 (stencilOfNat 1 le_rfl)
    simp only [witnessOptimalStencil_apply, coe_stencilOfNat, Nat.cast_one, Int.cast_one, mul_one,
      Pi.zero_apply] at hev
    linarith
  · intro w _ hwmin
    have hle := hwmin witnessOptimalStencil hfeas
    rw [hval_opt, lsObj_witness_decomposition w] at hle
    have h1 : 0 ≤ (5 / 2 : ℝ) * (w stencilZero) ^ 2 := by positivity
    have h2 : 0 ≤ ((w (stencilOfNat 1 le_rfl) + w (stencilNegNat 1 le_rfl)) / 2) ^ 2 :=
      sq_nonneg _
    have h3 : 0 ≤ 9 * ((w (stencilOfNat 1 le_rfl) - w (stencilNegNat 1 le_rfl)) / 2 -
        2 * Real.pi / 9) ^ 2 := by positivity
    have hw0_sq : (w stencilZero) ^ 2 = 0 := by nlinarith
    have hsum_sq : ((w (stencilOfNat 1 le_rfl) + w (stencilNegNat 1 le_rfl)) / 2) ^ 2 = 0 := by
      nlinarith
    have hdiff_sq : ((w (stencilOfNat 1 le_rfl) - w (stencilNegNat 1 le_rfl)) / 2 -
        2 * Real.pi / 9) ^ 2 = 0 := by nlinarith
    have hw0 : w stencilZero = 0 := sq_eq_zero_iff.mp hw0_sq
    have hsum : (w (stencilOfNat 1 le_rfl) + w (stencilNegNat 1 le_rfl)) / 2 = 0 :=
      sq_eq_zero_iff.mp hsum_sq
    have hdiff : (w (stencilOfNat 1 le_rfl) - w (stencilNegNat 1 le_rfl)) / 2 -
        2 * Real.pi / 9 = 0 := sq_eq_zero_iff.mp hdiff_sq
    ext ℓ
    rcases stencilIdx_one_cases ℓ with rfl | rfl | rfl <;>
      simp only [witnessOptimalStencil_apply, coe_stencilNegNat, coe_stencilZero,
        coe_stencilOfNat] <;>
      linarith

/-- Sharpness of `0 < lam` in `existsUnique_isMinOn_qp_zero`: at `lam = 0` with `A = 0`, `b = 0`,
and `M = 10`, both `0` and `centeredDiffStencil 1` belong to `qpFeasibleSet 1 0 10` and achieve the
global minimum `0`, yet are distinct. -/
theorem lam_zero_nonunique_qp_witness :
    let A : Matrix (Fin 1) (StencilIdx 1) ℝ := 0
    let b : Fin 1 → ℝ := 0
    (0 : StencilIdx 1 → ℝ) ∈ qpFeasibleSet 1 0 10 ∧
      centeredDiffStencil 1 ∈ qpFeasibleSet 1 0 10 ∧
      centeredDiffStencil 1 ≠ 0 ∧
      (∀ w ∈ qpFeasibleSet 1 0 10, lsObj A b 0 0 ≤ lsObj A b 0 w) ∧
      (∀ w ∈ qpFeasibleSet 1 0 10, lsObj A b 0 (centeredDiffStencil 1) ≤ lsObj A b 0 w) := by
  refine ⟨zero_mem_qpFeasibleSet_zero (by norm_num), ?_, ?_, ?_, ?_⟩
  · refine ⟨(mem_eqFeasibleSet_zero_iff_isSkewStencil _).mpr (isSkewStencil_centeredDiffStencil 1),
      fun ℓ ↦ ?_⟩
    rcases stencilIdx_one_cases ℓ with rfl | rfl | rfl <;>
      simp only [centeredDiffStencil_apply, coe_stencilNegNat, coe_stencilZero,
        coe_stencilOfNat] <;>
      norm_num
  · intro h0
    have hev := congrFun h0 (stencilOfNat 1 le_rfl)
    simp [centeredDiffStencil_apply] at hev
  · intro w _
    simp
  · intro w _
    simp

end Witnesses

end Papers.arxiv_2601_01902
