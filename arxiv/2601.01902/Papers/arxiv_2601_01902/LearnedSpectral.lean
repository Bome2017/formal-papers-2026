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

public import Papers.arxiv_2601_01902.TimeStepping
public import Papers.arxiv_2601_01902.StencilLearning

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Learned Spectral Structure and Modal Energy Conservation

Supplementary unitary Fourier–Hadamard modal diagonalization and mode-by-mode energy conservation
for QP-optimal stencils of Section 3.2 (`\eqref{eq:full-qP}`) of Victory C. Obieke and Ameh
Emmanuel Sunday, *An Energy-Stable Approach for Learning Derivative Operators from Noisy Data for
Maxwell's Equations* (`arXiv:2601.01902v7`, `main_inline_references.tex`).

## Main declarations

* **Optimal learned stencils and QP/QP-eq coincidence**: `Papers.arxiv_2601_01902.IsQPSolution`,
  `Papers.arxiv_2601_01902.IsQPEqSolution`, `Papers.arxiv_2601_01902.qpOptimalStencil`,
  `Papers.arxiv_2601_01902.qpEqOptimalStencil`,
  `Papers.arxiv_2601_01902.isSkewStencil_qpOptimalStencil`,
  `Papers.arxiv_2601_01902.isSkewStencil_qpEqOptimalStencil`, and
  `Papers.arxiv_2601_01902.qpOptimalStencil_eq_qpEqOptimalStencil_of_mem_boxSet`.
* **Spectral structure and modal energy conservation**:
  `Papers.arxiv_2601_01902.fourierUnitaryMatrix`,
  `Papers.arxiv_2601_01902.maxwellUnitaryMatrix`,
  `Papers.arxiv_2601_01902.maxwellUnitaryMatrix_mem_unitaryGroup`,
  `Papers.arxiv_2601_01902.conjTranspose_mul_maxwellBlockMatrix_mul`,
  `Papers.arxiv_2601_01902.modalCoeff`,
  `Papers.arxiv_2601_01902.hasDerivAt_modalCoeff_E_of_isSemiDiscreteMaxwell`,
  `Papers.arxiv_2601_01902.hasDerivAt_modalCoeff_H_of_isSemiDiscreteMaxwell`,
  `Papers.arxiv_2601_01902.modalSystem_hasDerivAt_of_isSemiDiscreteMaxwell`,
  `Papers.arxiv_2601_01902.harmonic_oscillator_modalCoeff_E`,
  `Papers.arxiv_2601_01902.harmonic_oscillator_modalCoeff_H`,
  `Papers.arxiv_2601_01902.discreteEnergy_eq_sum_norm_modalCoeff`,
  `Papers.arxiv_2601_01902.deriv_modalEnergy_eq_zero`,
  `Papers.arxiv_2601_01902.modalEnergy_eq_const_of_isSkewStencil`,
  `Papers.arxiv_2601_01902.LearnedStencilSpectralProp`,
  `Papers.arxiv_2601_01902.learnedStencilSpectralProp_def`,
  `Papers.arxiv_2601_01902.learnedStencilSpectralProp_iff`,
  `Papers.arxiv_2601_01902.learned_stencil_spectral_of_isQPSolution`,
  `Papers.arxiv_2601_01902.learned_stencil_spectral_of_isQPEqSolution`,
  `Papers.arxiv_2601_01902.learned_stencil_spectral_theorem_qp`, and
  `Papers.arxiv_2601_01902.learned_stencil_spectral_theorem_qpEq`.

## Source correspondence

* Supplementary spectral and modal energy analysis for the QP-optimal stencils of Section 3.2
  (`sec:learning`, `\eqref{eq:full-qP}`) and the semi-discrete Maxwell system of Section 2.2
  (`\eqref{eq:semidiscrete}`–`\eqref{eq:energy}`): `IsQPSolution`, `IsQPEqSolution`,
  `learned_stencil_spectral_of_isQPSolution`, `learned_stencil_spectral_of_isQPEqSolution`,
  `learned_stencil_spectral_theorem_qp`, `learned_stencil_spectral_theorem_qpEq`,
  `maxwellUnitaryMatrix_mem_unitaryGroup`, `conjTranspose_mul_maxwellBlockMatrix_mul`,
  `modalCoeff`, `modalSystem_hasDerivAt_of_isSemiDiscreteMaxwell`,
  `harmonic_oscillator_modalCoeff_E`, `harmonic_oscillator_modalCoeff_H`,
  `discreteEnergy_eq_sum_norm_modalCoeff`, `deriv_modalEnergy_eq_zero`,
  `modalEnergy_eq_const_of_isSkewStencil`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_01902

open scoped BigOperators Matrix ZMod

/-! ### Section 1: Optimal Learned Stencils and QP / QP-eq Coincidence -/

section OptimalStencils

/-- Predicate asserting that `wStar` is an optimal solution of the full quadratic program
`\eqref{eq:full-qP}` (`wStar ∈ qpFeasibleSet R d M` minimizing `lsObj A b lam`). -/
def IsQPSolution {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)
    (lam : ℝ) (d : Fin (R + 1) → ℝ) (M : ℝ) (wStar : StencilIdx R → ℝ) : Prop :=
  wStar ∈ qpFeasibleSet R d M ∧ IsMinOn (lsObj A b lam) (qpFeasibleSet R d M) wStar

theorem isQPSolution_def {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (d : Fin (R + 1) → ℝ) (M : ℝ) (wStar : StencilIdx R → ℝ) :
    IsQPSolution A b lam d M wStar =
      (wStar ∈ qpFeasibleSet R d M ∧ IsMinOn (lsObj A b lam) (qpFeasibleSet R d M) wStar) := by rfl

@[simp, grind =]
theorem isQPSolution_iff {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (d : Fin (R + 1) → ℝ) (M : ℝ) (wStar : StencilIdx R → ℝ) :
    IsQPSolution A b lam d M wStar ↔
      wStar ∈ qpFeasibleSet R d M ∧ IsMinOn (lsObj A b lam) (qpFeasibleSet R d M) wStar := by rfl

/-- Predicate asserting that `wStar` is an optimal solution of the equality-constrained quadratic
program (`wStar ∈ eqFeasibleSet R d` minimizing `lsObj A b lam`). -/
def IsQPEqSolution {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ)
    (lam : ℝ) (d : Fin (R + 1) → ℝ) (wStar : StencilIdx R → ℝ) : Prop :=
  wStar ∈ eqFeasibleSet R d ∧ IsMinOn (lsObj A b lam) (eqFeasibleSet R d) wStar

theorem isQPEqSolution_def {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (d : Fin (R + 1) → ℝ) (wStar : StencilIdx R → ℝ) :
    IsQPEqSolution A b lam d wStar =
      (wStar ∈ eqFeasibleSet R d ∧ IsMinOn (lsObj A b lam) (eqFeasibleSet R d) wStar) := by rfl

@[simp, grind =]
theorem isQPEqSolution_iff {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (d : Fin (R + 1) → ℝ) (wStar : StencilIdx R → ℝ) :
    IsQPEqSolution A b lam d wStar ↔
      wStar ∈ eqFeasibleSet R d ∧ IsMinOn (lsObj A b lam) (eqFeasibleSet R d) wStar := by rfl

/-- Unique optimal stencil minimizing `lsObj A b lam` over the full equality-plus-box feasible
set `qpFeasibleSet R 0 M` (`\eqref{eq:full-qP}` with `d = 0`), for `0 < lam` and `0 ≤ M`. -/
noncomputable def qpOptimalStencil {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (M : ℝ) (hM : 0 ≤ M) : StencilIdx R → ℝ :=
  (existsUnique_isMinOn_qp_zero A b hlam hM).choose

theorem qpOptimalStencil_def {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) (M : ℝ) (hM : 0 ≤ M) :
    qpOptimalStencil A b lam hlam M hM = (existsUnique_isMinOn_qp_zero A b hlam hM).choose := by rfl

/-- Feasibility of `qpOptimalStencil A b lam hlam M hM` in `qpFeasibleSet R 0 M`. -/
theorem qpOptimalStencil_mem {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) (M : ℝ) (hM : 0 ≤ M) :
    qpOptimalStencil A b lam hlam M hM ∈ qpFeasibleSet R 0 M :=
  (existsUnique_isMinOn_qp_zero A b hlam hM).choose_spec.1.1

/-- Optimality of `qpOptimalStencil A b lam hlam M hM` on `qpFeasibleSet R 0 M`. -/
theorem qpOptimalStencil_isMinOn {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) (M : ℝ) (hM : 0 ≤ M) :
    IsMinOn (lsObj A b lam) (qpFeasibleSet R 0 M) (qpOptimalStencil A b lam hlam M hM) :=
  (existsUnique_isMinOn_qp_zero A b hlam hM).choose_spec.1.2

/-- Uniqueness of `qpOptimalStencil A b lam hlam M hM` among minimizers on `qpFeasibleSet R 0 M`. -/
theorem qpOptimalStencil_unique {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) (M : ℝ) (hM : 0 ≤ M) {w : StencilIdx R → ℝ}
    (hw : w ∈ qpFeasibleSet R 0 M) (hmin : IsMinOn (lsObj A b lam) (qpFeasibleSet R 0 M) w) :
    w = qpOptimalStencil A b lam hlam M hM :=
  (existsUnique_isMinOn_qp_zero A b hlam hM).choose_spec.2 w ⟨hw, hmin⟩

/-- Every `qpOptimalStencil` is skew-symmetric (`IsSkewStencil`). -/
theorem isSkewStencil_qpOptimalStencil {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) (M : ℝ) (hM : 0 ≤ M) :
    IsSkewStencil (qpOptimalStencil A b lam hlam M hM) :=
  (mem_eqFeasibleSet_zero_iff_isSkewStencil _).mp
    ((mem_qpFeasibleSet.mp (qpOptimalStencil_mem A b lam hlam M hM)).1)

/-- Unique optimal stencil minimizing `lsObj A b lam` over the equality-constrained subspace
`eqFeasibleSet R 0` (the box-free relaxation of `\eqref{eq:full-qP}` with `d = 0`), for
`0 < lam`. -/
noncomputable def qpEqOptimalStencil {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) : StencilIdx R → ℝ :=
  (existsUnique_isMinOn_qpEq_zero A b hlam).choose

theorem qpEqOptimalStencil_def {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    qpEqOptimalStencil A b lam hlam = (existsUnique_isMinOn_qpEq_zero A b hlam).choose := by rfl

/-- Feasibility of `qpEqOptimalStencil A b lam hlam` in `eqFeasibleSet R 0`. -/
theorem qpEqOptimalStencil_mem {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    qpEqOptimalStencil A b lam hlam ∈ eqFeasibleSet R 0 :=
  (existsUnique_isMinOn_qpEq_zero A b hlam).choose_spec.1.1

/-- Optimality of `qpEqOptimalStencil A b lam hlam` on `eqFeasibleSet R 0`. -/
theorem qpEqOptimalStencil_isMinOn {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    IsMinOn (lsObj A b lam) (eqFeasibleSet R 0) (qpEqOptimalStencil A b lam hlam) :=
  (existsUnique_isMinOn_qpEq_zero A b hlam).choose_spec.1.2

/-- Uniqueness of `qpEqOptimalStencil A b lam hlam` among minimizers on `eqFeasibleSet R 0`. -/
theorem qpEqOptimalStencil_unique {m : Type*} [Fintype m] {R : ℕ} (A : Matrix m (StencilIdx R) ℝ)
    (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) {w : StencilIdx R → ℝ} (hw : w ∈ eqFeasibleSet R 0)
    (hmin : IsMinOn (lsObj A b lam) (eqFeasibleSet R 0) w) :
    w = qpEqOptimalStencil A b lam hlam :=
  (existsUnique_isMinOn_qpEq_zero A b hlam).choose_spec.2 w ⟨hw, hmin⟩

/-- Every `qpEqOptimalStencil` is skew-symmetric (`IsSkewStencil`). -/
theorem isSkewStencil_qpEqOptimalStencil {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    IsSkewStencil (qpEqOptimalStencil A b lam hlam) :=
  (mem_eqFeasibleSet_zero_iff_isSkewStencil _).mp (qpEqOptimalStencil_mem A b lam hlam)

/-- Coincidence between the full quadratic program `\eqref{eq:full-qP}` and its equality-constrained
relaxation: whenever the equality-constrained minimizer `qpEqOptimalStencil A b lam hlam` satisfies
the box bounds `boxSet R M`, it coincides identically with `qpOptimalStencil A b lam hlam M hM`. -/
theorem qpOptimalStencil_eq_qpEqOptimalStencil_of_mem_boxSet {m : Type*} [Fintype m] {R : ℕ}
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) (M : ℝ) (hM : 0 ≤ M)
    (hbox : qpEqOptimalStencil A b lam hlam ∈ boxSet R M) :
    qpOptimalStencil A b lam hlam M hM = qpEqOptimalStencil A b lam hlam :=
  (qpOptimalStencil_unique A b lam hlam M hM
    (mem_qpFeasibleSet.mpr ⟨qpEqOptimalStencil_mem A b lam hlam, hbox⟩)
    fun _ hw ↦ qpEqOptimalStencil_isMinOn A b lam hlam (mem_qpFeasibleSet.mp hw).1).symm

end OptimalStencils

/-! ### Section 2: Spectral Structure and Modal Energy Conservation -/

section LearnedSpectral

/-- Normalized unitary DFT matrix `V_{j k} = N^{-1/2} ZMod.stdAddChar (j * k)` on `ZMod N`,
whose columns are the orthonormal Fourier basis vectors `e_k(j) = N^{-1/2} e^{2πi j k / N}`. -/
noncomputable def fourierUnitaryMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun j k : ZMod N ↦ (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (j * k)

theorem fourierUnitaryMatrix_def (N : ℕ) [NeZero N] :
    fourierUnitaryMatrix N =
      Matrix.of fun j k : ZMod N ↦ (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (j * k) := by rfl

@[simp, grind =]
theorem fourierUnitaryMatrix_apply (N : ℕ) [NeZero N] (j k : ZMod N) :
    fourierUnitaryMatrix N j k = (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (j * k) := by rfl

private lemma conjTranspose_fourierUnitaryMatrix_mulVec (N : ℕ) [NeZero N] (u : ZMod N → ℂ) :
    (fourierUnitaryMatrix N)ᴴ *ᵥ u = WithLp.ofLp (ZMod.unitaryDFT N (WithLp.toLp 2 u)) := by
  ext k; rw [Matrix.mulVec, dotProduct, ZMod.unitaryDFT_apply, ZMod.dft_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, fourierUnitaryMatrix_apply, star_mul',
    show star ((Real.sqrt N : ℂ)⁻¹) = (Real.sqrt N : ℂ)⁻¹ by simp [Complex.conj_ofReal],
    ZMod.stdAddChar_apply, Complex.star_def, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
    ← ZMod.stdAddChar_apply, smul_eq_mul, WithLp.ofLp_toLp]
  ring

private lemma fourierUnitaryMatrix_mulVec (N : ℕ) [NeZero N] (v : ZMod N → ℂ) :
    fourierUnitaryMatrix N *ᵥ v = WithLp.ofLp ((ZMod.unitaryDFT N).symm (WithLp.toLp 2 v)) := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 :=
    mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  have hsq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) :=
    mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  ext j; rw [Matrix.mulVec, dotProduct, ZMod.unitaryDFT_symm_apply, ZMod.invDFT_apply]
  change (∑ k : ZMod N, (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (j * k) * v k) =
    (Real.sqrt N : ℂ) * ((N : ℂ)⁻¹ * ∑ k : ZMod N, ZMod.stdAddChar (k * j) * v k)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : (Real.sqrt N : ℂ) * ((N : ℂ)⁻¹) = (Real.sqrt N : ℂ)⁻¹ := by
    rw [← hsq]; field_simp [hsqrt]
  rw [mul_comm j k, ← hcoeff]; ring

/-- Left unitarity `(fourierUnitaryMatrix N)ᴴ * fourierUnitaryMatrix N = 1`. -/
@[simp]
theorem conjTranspose_mul_fourierUnitaryMatrix (N : ℕ) [NeZero N] :
    (fourierUnitaryMatrix N)ᴴ * fourierUnitaryMatrix N = 1 :=
  Matrix.ext_of_mulVec_single fun k ↦ by
    rw [← Matrix.mulVec_mulVec, fourierUnitaryMatrix_mulVec,
      conjTranspose_fourierUnitaryMatrix_mulVec, WithLp.toLp_ofLp,
      LinearIsometryEquiv.apply_symm_apply, Matrix.one_mulVec]

/-- Right unitarity `fourierUnitaryMatrix N * (fourierUnitaryMatrix N)ᴴ = 1`. -/
@[simp]
theorem fourierUnitaryMatrix_mul_conjTranspose (N : ℕ) [NeZero N] :
    fourierUnitaryMatrix N * (fourierUnitaryMatrix N)ᴴ = 1 :=
  Matrix.ext_of_mulVec_single fun k ↦ by
    rw [← Matrix.mulVec_mulVec, conjTranspose_fourierUnitaryMatrix_mulVec,
      fourierUnitaryMatrix_mulVec, WithLp.toLp_ofLp,
      LinearIsometryEquiv.symm_apply_apply, Matrix.one_mulVec]

/-- `fourierUnitaryMatrix N` belongs to `Matrix.unitaryGroup (ZMod N) ℂ`. -/
theorem fourierUnitaryMatrix_mem_unitaryGroup (N : ℕ) [NeZero N] :
    fourierUnitaryMatrix N ∈ Matrix.unitaryGroup (ZMod N) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (fourierUnitaryMatrix_mul_conjTranspose N)

/-- Exact unitary diagonalization of `convMatrixℂ w`:
`Vᴴ * convMatrixℂ w * V = Matrix.diagonal (fun k ↦ stencilSymbol w (modeAngle N k))`. -/
theorem conjTranspose_mul_convMatrixℂ_mul_fourierUnitaryMatrix {N R : ℕ} [NeZero N]
    (w : StencilIdx R → ℝ) :
    (fourierUnitaryMatrix N)ᴴ * convMatrixℂ w * fourierUnitaryMatrix N =
      Matrix.diagonal (fun k ↦ stencilSymbol w (modeAngle N k)) :=
  Matrix.ext_of_mulVec_single fun k ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      fourierUnitaryMatrix_mulVec, convMatrixℂ_mulVec, conjTranspose_fourierUnitaryMatrix_mulVec]
    ext m
    have h1 := unitaryDFT_convOpℂ_eq_stencilSymbol_mul w
      ((ZMod.unitaryDFT N).symm (WithLp.toLp 2 (Pi.single k 1))) m
    rw [WithLp.toLp_ofLp, LinearIsometryEquiv.apply_symm_apply] at h1
    change (ZMod.unitaryDFT N (WithLp.toLp 2 (convOpℂ w (WithLp.ofLp
      ((ZMod.unitaryDFT N).symm (WithLp.toLp 2 (Pi.single k 1))))))) m =
      (Matrix.diagonal (fun k' ↦ stencilSymbol w (modeAngle N k')) *ᵥ Pi.single k (1 : ℂ)) m
    rw [h1, Matrix.mulVec_diagonal, Pi.single_apply, WithLp.ofLp_toLp]
    by_cases hmk : m = k <;> simp [hmk]

/-- Unitary Fourier–Hadamard eigenbasis matrix for `maxwellBlockMatrix`, defined by
`U = 2^{-1/2} * [[V, V], [V, -V]]` on `ZMod N ⊕ ZMod N`. -/
noncomputable def maxwellUnitaryMatrix (N : ℕ) [NeZero N] :
    Matrix (ZMod N ⊕ ZMod N) (ZMod N ⊕ ZMod N) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  Matrix.fromBlocks (s • fourierUnitaryMatrix N) (s • fourierUnitaryMatrix N)
    (s • fourierUnitaryMatrix N) ((-s) • fourierUnitaryMatrix N)

theorem maxwellUnitaryMatrix_def (N : ℕ) [NeZero N] :
    maxwellUnitaryMatrix N =
      let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      Matrix.fromBlocks (s • fourierUnitaryMatrix N) (s • fourierUnitaryMatrix N)
        (s • fourierUnitaryMatrix N) ((-s) • fourierUnitaryMatrix N) := by rfl

private lemma sqrt2_inv_sq_add_self :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) +
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]; rw [hsq]; norm_num

private lemma star_sqrt2_inv : star (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  simp [Complex.conj_ofReal]

/-- Left unitarity `(maxwellUnitaryMatrix N)ᴴ * maxwellUnitaryMatrix N = 1`. -/
@[simp]
theorem conjTranspose_mul_maxwellUnitaryMatrix (N : ℕ) [NeZero N] :
    (maxwellUnitaryMatrix N)ᴴ * maxwellUnitaryMatrix N = 1 := by
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  rw [maxwellUnitaryMatrix_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_smul, star_neg, star_sqrt2_inv, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, conjTranspose_mul_fourierUnitaryMatrix, ← add_smul]
  change Matrix.fromBlocks ((s * s + s * s) • (1 : Matrix (ZMod N) (ZMod N) ℂ))
    ((s * s + -s * s) • 1) ((s * s + s * -s) • 1) ((s * s + -s * -s) • 1) = 1
  rw [sqrt2_inv_sq_add_self, one_smul, neg_mul, mul_neg, neg_mul_neg, sqrt2_inv_sq_add_self,
    one_smul, add_neg_cancel, zero_smul, Matrix.fromBlocks_one]

/-- Right unitarity `maxwellUnitaryMatrix N * (maxwellUnitaryMatrix N)ᴴ = 1`. -/
@[simp]
theorem maxwellUnitaryMatrix_mul_conjTranspose (N : ℕ) [NeZero N] :
    maxwellUnitaryMatrix N * (maxwellUnitaryMatrix N)ᴴ = 1 := by
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  rw [maxwellUnitaryMatrix_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_smul, star_neg, star_sqrt2_inv, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, fourierUnitaryMatrix_mul_conjTranspose, ← add_smul]
  change Matrix.fromBlocks ((s * s + s * s) • (1 : Matrix (ZMod N) (ZMod N) ℂ))
    ((s * s + -s * s) • 1) ((s * s + s * -s) • 1) ((s * s + -s * -s) • 1) = 1
  rw [sqrt2_inv_sq_add_self, one_smul, neg_mul, mul_neg, neg_mul_neg, sqrt2_inv_sq_add_self,
    one_smul, add_neg_cancel, zero_smul, Matrix.fromBlocks_one]

/-- `maxwellUnitaryMatrix N` belongs to `Matrix.unitaryGroup (ZMod N ⊕ ZMod N) ℂ`. -/
theorem maxwellUnitaryMatrix_mem_unitaryGroup (N : ℕ) [NeZero N] :
    maxwellUnitaryMatrix N ∈ Matrix.unitaryGroup (ZMod N ⊕ ZMod N) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (maxwellUnitaryMatrix_mul_conjTranspose N)

/-- Exact unitary Fourier–Hadamard diagonalization of `maxwellBlockMatrix (convMatrix w)`:
`Uᴴ * ((maxwellBlockMatrix (convMatrix w)).map Complex.ofRealHom) * U` equals the diagonal matrix
with eigenvalues `stencilSymbol w (modeAngle N k)` on the `Sum.inl` block and
`-stencilSymbol w (modeAngle N k)` on the `Sum.inr` block. -/
theorem conjTranspose_mul_maxwellBlockMatrix_mul {N R : ℕ} [NeZero N] (w : StencilIdx R → ℝ) :
    (maxwellUnitaryMatrix N)ᴴ *
        ((maxwellBlockMatrix (convMatrix (N := N) w)).map Complex.ofRealHom) *
        maxwellUnitaryMatrix N =
      Matrix.diagonal (Sum.elim (fun k ↦ stencilSymbol w (modeAngle N k))
        (fun k ↦ -stencilSymbol w (modeAngle N k))) := by
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hmap : (maxwellBlockMatrix (convMatrix (N := N) w)).map Complex.ofRealHom =
      Matrix.fromBlocks 0 (convMatrixℂ w) (convMatrixℂ w) 0 := by
    rw [maxwellBlockMatrix_def, Matrix.fromBlocks_map, Matrix.map_zero,
      ← convMatrixℂ_eq_map_convMatrix]; simp
  let Dhat : Matrix (ZMod N) (ZMod N) ℂ :=
    Matrix.diagonal (fun k ↦ stencilSymbol w (modeAngle N k))
  rw [hmap, maxwellUnitaryMatrix_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_smul, star_neg, star_sqrt2_inv, Matrix.mul_zero, zero_add,
    add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    conjTranspose_mul_convMatrixℂ_mul_fourierUnitaryMatrix w, ← add_smul]
  change Matrix.fromBlocks ((s * s + s * s) • Dhat) ((s * s + -s * s) • Dhat)
    ((s * -s + s * s) • Dhat) ((s * -s + -s * s) • Dhat) = _
  rw [sqrt2_inv_sq_add_self, one_smul, neg_mul, add_neg_cancel, mul_neg, neg_add_cancel, zero_smul,
    ← neg_add, sqrt2_inv_sq_add_self, neg_one_smul]
  ext (i | i) (j | j) <;> simp [Dhat, Matrix.diagonal_apply]

/-- Skew-adjointness of `maxwellBlockMatrix (convMatrix w)` with respect to the stacked discrete
$L^2$ inner product `dx * (H₁ ⬝ᵥ H₂ + E₁ ⬝ᵥ E₂)` when `IsSkewStencil w`. -/
theorem maxwellBlockMatrix_skewAdjoint_of_isSkewStencil {N R : ℕ} [NeZero N] (dx : ℝ)
    {w : StencilIdx R → ℝ} (hw : IsSkewStencil w) (H₁ E₁ H₂ E₂ : ZMod N → ℝ) :
    dx * ((maxwellBlockMatrix (convMatrix w) *ᵥ Sum.elim H₁ E₁) ⬝ᵥ Sum.elim H₂ E₂) =
      -(dx * (Sum.elim H₁ E₁ ⬝ᵥ (maxwellBlockMatrix (convMatrix w) *ᵥ Sum.elim H₂ E₂))) := by
  have hA : (maxwellBlockMatrix (convMatrix (N := N) w))ᵀ =
      -maxwellBlockMatrix (convMatrix (N := N) w) :=
    transpose_maxwellBlockMatrix_eq_neg (transpose_convMatrix_eq_neg_of_isSkewStencil hw)
  have hdot : (maxwellBlockMatrix (convMatrix w) *ᵥ Sum.elim H₁ E₁) ⬝ᵥ Sum.elim H₂ E₂ =
      -(Sum.elim H₁ E₁ ⬝ᵥ (maxwellBlockMatrix (convMatrix w) *ᵥ Sum.elim H₂ E₂)) := calc
    (maxwellBlockMatrix (convMatrix w) *ᵥ Sum.elim H₁ E₁) ⬝ᵥ Sum.elim H₂ E₂
      = Sum.elim H₁ E₁ ⬝ᵥ ((maxwellBlockMatrix (convMatrix w))ᵀ *ᵥ Sum.elim H₂ E₂) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = Sum.elim H₁ E₁ ⬝ᵥ ((-maxwellBlockMatrix (convMatrix w)) *ᵥ Sum.elim H₂ E₂) := by
          rw [hA]
    _ = -(Sum.elim H₁ E₁ ⬝ᵥ (maxwellBlockMatrix (convMatrix w) *ᵥ Sum.elim H₂ E₂)) := by
          rw [Matrix.neg_mulVec, dotProduct_neg]
  rw [hdot, mul_neg]

/-- Stacked discrete `L^2` inner product identity:
`dx * (Sum.elim H₁ E₁ ⬝ᵥ Sum.elim H₂ E₂) = discreteL2Inner dx H₁ H₂ + discreteL2Inner dx E₁ E₂`. -/
theorem discreteL2Inner_sumElim {N : ℕ} [NeZero N] (dx : ℝ) (H₁ E₁ H₂ E₂ : ZMod N → ℝ) :
    dx * (Sum.elim H₁ E₁ ⬝ᵥ Sum.elim H₂ E₂) =
      discreteL2Inner dx H₁ H₂ + discreteL2Inner dx E₁ E₂ := by
  simp only [discreteL2Inner_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Unitary discrete Fourier modal coefficient `\widehat{u}(k) = N^{-1/2} ∑_j u_j e^{-2πi j k / N}`
of a real periodic grid function `u : ZMod N → ℝ`. -/
noncomputable def modalCoeff {N : ℕ} [NeZero N] (u : ZMod N → ℝ) (k : ZMod N) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ * ZMod.dft (fun j ↦ (u j : ℂ)) k

/-- Definitional characterization of `Papers.arxiv_2601_01902.modalCoeff` in terms of
`ZMod.unitaryDFT`. -/
theorem modalCoeff_def {N : ℕ} [NeZero N] (u : ZMod N → ℝ) (k : ZMod N) :
    modalCoeff u k = ZMod.unitaryDFT N (WithLp.toLp 2 fun j ↦ (u j : ℂ)) k := by
  rw [ZMod.unitaryDFT_apply, WithLp.ofLp_toLp, modalCoeff]

/-- Pointwise evaluation formula for `Papers.arxiv_2601_01902.modalCoeff`. -/
@[simp, grind =]
theorem modalCoeff_apply {N : ℕ} [NeZero N] (u : ZMod N → ℝ) (k : ZMod N) :
    modalCoeff u k = (Real.sqrt N : ℂ)⁻¹ * ZMod.dft (fun j ↦ (u j : ℂ)) k := by rfl

/-- Convolution intertwining of `modalCoeff`: `modalCoeff (convOp w u) k = stencilSymbol w
(modeAngle N k) * modalCoeff u k`. -/
theorem modalCoeff_convOp {N R : ℕ} [NeZero N] (w : StencilIdx R → ℝ) (u : ZMod N → ℝ)
    (k : ZMod N) :
    modalCoeff (convOp w u) k = stencilSymbol w (modeAngle N k) * modalCoeff u k := by
  have hcast : (fun j : ZMod N ↦ (convOp w u j : ℂ)) = convOpℂ w (fun j ↦ (u j : ℂ)) := by
    ext j; exact (convOpℂ_ofReal w u j).symm
  rw [modalCoeff_apply, hcast, dft_convOpℂ_eq_stencilSymbol_mul, modalCoeff_apply]
  ring

private lemma hasDerivAt_modalCoeff {N : ℕ} [NeZero N] {u : ℝ → ZMod N → ℝ} {u' : ZMod N → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) (k : ZMod N) :
    HasDerivAt (fun s ↦ modalCoeff (u s) k) (modalCoeff u' k) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * (u s j : ℂ))
      (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) * (u' j : ℂ)) t :=
    HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pi.mp hu j).ofReal_comp).const_mul _
  simpa only [modalCoeff_apply, ZMod.dft_apply, smul_eq_mul] using
    hsum.const_mul ((Real.sqrt N : ℂ)⁻¹)

/-- First-order modal ODE for `modalCoeff (E s) k` along `IsSemiDiscreteMaxwell (convOp w) E H`. -/
theorem hasDerivAt_modalCoeff_E_of_isSemiDiscreteMaxwell {N R : ℕ} [NeZero N]
    {w : StencilIdx R → ℝ} {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp w) E H) (k : ZMod N) (t : ℝ) :
    HasDerivAt (fun s ↦ modalCoeff (E s) k)
      (stencilSymbol w (modeAngle N k) * modalCoeff (H t) k) t := by
  simpa only [modalCoeff_convOp] using
    hasDerivAt_modalCoeff ((isSemiDiscreteMaxwell_iff _ _ _).mp hsol t).1 k

/-- First-order modal ODE for `modalCoeff (H s) k` along `IsSemiDiscreteMaxwell (convOp w) E H`. -/
theorem hasDerivAt_modalCoeff_H_of_isSemiDiscreteMaxwell {N R : ℕ} [NeZero N]
    {w : StencilIdx R → ℝ} {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp w) E H) (k : ZMod N) (t : ℝ) :
    HasDerivAt (fun s ↦ modalCoeff (H s) k)
      (stencilSymbol w (modeAngle N k) * modalCoeff (E t) k) t := by
  simpa only [modalCoeff_convOp] using
    hasDerivAt_modalCoeff ((isSemiDiscreteMaxwell_iff _ _ _).mp hsol t).2 k

/-- Coupled $2 \times 2$ modal ODE system
`d/dt ![Ĥ_k(t), Ê_k(t)] = maxwellFourierBlock (μ(θ_k)) *ᵥ ![Ĥ_k(t), Ê_k(t)]`. -/
theorem modalSystem_hasDerivAt_of_isSemiDiscreteMaxwell {N R : ℕ} [NeZero N]
    {w : StencilIdx R → ℝ} {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp w) E H) (k : ZMod N) (t : ℝ) :
    HasDerivAt (fun s ↦ ![modalCoeff (H s) k, modalCoeff (E s) k])
      (maxwellFourierBlock (stencilSymbol w (modeAngle N k)) *ᵥ
        ![modalCoeff (H t) k, modalCoeff (E t) k]) t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, maxwellFourierBlock_apply] using
      hasDerivAt_modalCoeff_H_of_isSemiDiscreteMaxwell hsol k t
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, maxwellFourierBlock_apply] using
      hasDerivAt_modalCoeff_E_of_isSemiDiscreteMaxwell hsol k t

private lemma sq_eq_neg_norm_sq_of_re_zero {z : ℂ} (hz : z.re = 0) :
    z ^ 2 = -((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hzy : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hz]
  have hnorm : ‖z‖ = |z.im| := by
    rw [congrArg norm hzy, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  rw [hnorm, sq_abs]
  calc z ^ 2 = ((z.im : ℂ) * Complex.I) ^ 2 := by rw [← hzy]
    _ = -((z.im ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma harmonic_oscillator_of_coupled {f g : ℝ → ℂ} {μ : ℂ} (hμ : μ.re = 0)
    (hf : ∀ s, HasDerivAt f (μ * g s) s) (hg : ∀ s, HasDerivAt g (μ * f s) s) (t : ℝ) :
    deriv (deriv f) t + ((‖μ‖ ^ 2 : ℝ) : ℂ) * f t = 0 := by
  have hf1 : deriv f = fun s ↦ μ * g s := funext fun s ↦ (hf s).deriv
  rw [hf1, ((hg t).const_mul μ).deriv, ← mul_assoc, ← sq, sq_eq_neg_norm_sq_of_re_zero hμ]; ring

/-- Harmonic-oscillator second-order ODE for `modalCoeff (E ·) k` when `IsSkewStencil w`:
`d²/dt² Ê_k(t) + |μ(θ_k)|^2 Ê_k(t) = 0`. -/
theorem harmonic_oscillator_modalCoeff_E {N R : ℕ} [NeZero N] {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp w) E H) (k : ZMod N) (t : ℝ) :
    deriv (deriv (fun s ↦ modalCoeff (E s) k)) t +
      ((‖stencilSymbol w (modeAngle N k)‖ ^ 2 : ℝ) : ℂ) * modalCoeff (E t) k = 0 :=
  harmonic_oscillator_of_coupled (stencilSymbol_re_eq_zero hw (modeAngle N k))
    (hasDerivAt_modalCoeff_E_of_isSemiDiscreteMaxwell hsol k)
    (hasDerivAt_modalCoeff_H_of_isSemiDiscreteMaxwell hsol k) t

/-- Harmonic-oscillator second-order ODE for `modalCoeff (H ·) k` when `IsSkewStencil w`:
`d²/dt² Ĥ_k(t) + |μ(θ_k)|^2 Ĥ_k(t) = 0`. -/
theorem harmonic_oscillator_modalCoeff_H {N R : ℕ} [NeZero N] {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp w) E H) (k : ZMod N) (t : ℝ) :
    deriv (deriv (fun s ↦ modalCoeff (H s) k)) t +
      ((‖stencilSymbol w (modeAngle N k)‖ ^ 2 : ℝ) : ℂ) * modalCoeff (H t) k = 0 :=
  harmonic_oscillator_of_coupled (stencilSymbol_re_eq_zero hw (modeAngle N k))
    (hasDerivAt_modalCoeff_H_of_isSemiDiscreteMaxwell hsol k)
    (hasDerivAt_modalCoeff_E_of_isSemiDiscreteMaxwell hsol k) t

private lemma dotProduct_self_eq_sum_norm_modalCoeff {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    u ⬝ᵥ u = ∑ k : ZMod N, ‖modalCoeff u k‖ ^ 2 := by
  let f : EuclideanSpace ℂ (ZMod N) := WithLp.toLp 2 fun j ↦ (u j : ℂ)
  have hnorm : ‖ZMod.unitaryDFT N f‖ ^ 2 = ‖f‖ ^ 2 := by rw [(ZMod.unitaryDFT N).norm_map f]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hnorm
  have hlhs : (∑ k : ZMod N, ‖ZMod.unitaryDFT N f k‖ ^ 2) = ∑ k : ZMod N, ‖modalCoeff u k‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← modalCoeff_def]
  have hrhs : (∑ j : ZMod N, ‖f j‖ ^ 2) = u ⬝ᵥ u := by
    rw [dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, Complex.norm_real, Real.norm_eq_abs, sq]; exact _root_.abs_mul_abs_self (u j)
  rw [hlhs, hrhs] at hnorm; exact hnorm.symm

/-- Parseval–Plancherel modal decomposition of `discreteEnergy`:
`discreteEnergy dx E H = (dx / 2) * ∑ k : ZMod N, (‖modalCoeff E k‖ ^ 2 + ‖modalCoeff H k‖ ^ 2)`. -/
theorem discreteEnergy_eq_sum_norm_modalCoeff {N : ℕ} [NeZero N] (dx : ℝ) (E H : ZMod N → ℝ) :
    discreteEnergy dx E H =
      (dx / 2) * ∑ k : ZMod N, (‖modalCoeff E k‖ ^ 2 + ‖modalCoeff H k‖ ^ 2) := by
  rw [discreteEnergy_def, discreteL2NormSq_def, discreteL2NormSq_def, discreteL2Inner_def,
    discreteL2Inner_def, dotProduct_self_eq_sum_norm_modalCoeff E,
    dotProduct_self_eq_sum_norm_modalCoeff H, Finset.sum_add_distrib]
  ring

private lemma hasDerivAt_norm_sq_complex {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ ‖z s‖ ^ 2) (2 * (z' * star (z t)).re) t := by
  have hre : HasDerivAt (fun s ↦ (z s * star (z s)).re)
      (z' * star (z t) + z t * star z').re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hz.mul hz.star)
  have hfun : (fun s ↦ (z s * star (z s)).re) = fun s ↦ ‖z s‖ ^ 2 := funext fun s ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hderiv : (z' * star (z t) + z t * star z').re = 2 * (z' * star (z t)).re := by
    rw [Complex.add_re, show (z t * star z').re = (z' * star (z t)).re from
      (Complex.conj_re _).symm.trans (by simp [mul_comm]), two_mul]
  rwa [hfun, hderiv] at hre

private lemma hasDerivAt_modalEnergy {N R : ℕ} [NeZero N] {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp w) E H) (k : ZMod N) (t : ℝ) :
    HasDerivAt (fun s ↦ ‖modalCoeff (E s) k‖ ^ 2 + ‖modalCoeff (H s) k‖ ^ 2) 0 t := by
  have hsum := (hasDerivAt_norm_sq_complex
    (hasDerivAt_modalCoeff_E_of_isSemiDiscreteMaxwell hsol k t)).fun_add
    (hasDerivAt_norm_sq_complex (hasDerivAt_modalCoeff_H_of_isSemiDiscreteMaxwell hsol k t))
  let μ := stencilSymbol w (modeAngle N k)
  let e := modalCoeff (E t) k
  let h := modalCoeff (H t) k
  have hconj : (μ * e * star h).re = -(μ * h * star e).re := calc
    (μ * e * star h).re = (star (μ * e * star h)).re := (Complex.conj_re _).symm
    _ = (h * (star e * star μ)).re := by rw [star_mul, star_star, star_mul]
    _ = -(μ * h * star e).re := by
      rw [star_stencilSymbol_eq_neg hw (modeAngle N k), ← Complex.neg_re]; congr 1; ring
  have hzero : 2 * (μ * h * star e).re + 2 * (μ * e * star h).re = 0 := by linarith
  rwa [hzero] at hsum

/-- Mode-by-mode zero derivative `d/dt (|Ê_k(t)|^2 + |Ĥ_k(t)|^2) = 0` for any
skew-symmetric stencil `IsSkewStencil w`. -/
theorem deriv_modalEnergy_eq_zero {N R : ℕ} [NeZero N] {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp w) E H) (k : ZMod N) (t : ℝ) :
    deriv (fun s ↦ ‖modalCoeff (E s) k‖ ^ 2 + ‖modalCoeff (H s) k‖ ^ 2) t = 0 :=
  (hasDerivAt_modalEnergy hw hsol k t).deriv

/-- Mode-by-mode exact energy conservation along `IsSemiDiscreteMaxwell (convOp w)` when
`IsSkewStencil w`: `‖modalCoeff (E t) k‖ ^ 2 + ‖modalCoeff (H t) k‖ ^ 2` is constant in `t`. -/
theorem modalEnergy_eq_const_of_isSkewStencil {N R : ℕ} [NeZero N] {w : StencilIdx R → ℝ}
    (hw : IsSkewStencil w) {E H : ℝ → ZMod N → ℝ}
    (hsol : IsSemiDiscreteMaxwell (convOp w) E H) (k : ZMod N) (t t₀ : ℝ) :
    ‖modalCoeff (E t) k‖ ^ 2 + ‖modalCoeff (H t) k‖ ^ 2 =
      ‖modalCoeff (E t₀) k‖ ^ 2 + ‖modalCoeff (H t₀) k‖ ^ 2 :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_modalEnergy hw hsol k s).differentiableAt)
    (fun s ↦ deriv_modalEnergy_eq_zero hw hsol k s) t t₀

/-- Spectral structure and modal energy-conservation predicate for a learned stencil
`wStar : StencilIdx R → ℝ` on grid size `N` (`[NeZero N]`) and step `dx`. -/
def LearnedStencilSpectralProp {R : ℕ} (N : ℕ) [NeZero N] (dx : ℝ)
    (wStar : StencilIdx R → ℝ) : Prop :=
  IsSkewStencil wStar ∧
    (∀ θ : ℝ, (stencilSymbol wStar θ).re = 0 ∧ stencilSymbol wStar (-θ) = -stencilSymbol wStar θ) ∧
    ((maxwellBlockMatrix (convMatrix (N := N) wStar))ᵀ =
      -maxwellBlockMatrix (convMatrix (N := N) wStar)) ∧
    (∀ H₁ E₁ H₂ E₂ : ZMod N → ℝ,
      dx * ((maxwellBlockMatrix (convMatrix wStar) *ᵥ Sum.elim H₁ E₁) ⬝ᵥ Sum.elim H₂ E₂) =
        -(dx * (Sum.elim H₁ E₁ ⬝ᵥ (maxwellBlockMatrix (convMatrix wStar) *ᵥ Sum.elim H₂ E₂)))) ∧
    (maxwellUnitaryMatrix N ∈ Matrix.unitaryGroup (ZMod N ⊕ ZMod N) ℂ ∧
      (maxwellUnitaryMatrix N)ᴴ *
          ((maxwellBlockMatrix (convMatrix (N := N) wStar)).map Complex.ofRealHom) *
          maxwellUnitaryMatrix N =
        Matrix.diagonal (Sum.elim (fun k ↦ stencilSymbol wStar (modeAngle N k))
          (fun k ↦ -stencilSymbol wStar (modeAngle N k)))) ∧
    (∀ k : ZMod N,
      ({stencilSymbol wStar (modeAngle N k), -stencilSymbol wStar (modeAngle N k)} : Set ℂ) =
        {Complex.I * (‖stencilSymbol wStar (modeAngle N k)‖ : ℂ),
          -(Complex.I * (‖stencilSymbol wStar (modeAngle N k)‖ : ℂ))}) ∧
    (∀ (E H : ℝ → ZMod N → ℝ), IsSemiDiscreteMaxwell (convOp wStar) E H →
      (∀ k t, HasDerivAt (fun s ↦ ![modalCoeff (H s) k, modalCoeff (E s) k])
        (maxwellFourierBlock (stencilSymbol wStar (modeAngle N k)) *ᵥ
          ![modalCoeff (H t) k, modalCoeff (E t) k]) t) ∧
      (∀ k t, deriv (deriv (fun s ↦ modalCoeff (E s) k)) t +
        ((‖stencilSymbol wStar (modeAngle N k)‖ ^ 2 : ℝ) : ℂ) * modalCoeff (E t) k = 0) ∧
      (∀ k t, deriv (deriv (fun s ↦ modalCoeff (H s) k)) t +
        ((‖stencilSymbol wStar (modeAngle N k)‖ ^ 2 : ℝ) : ℂ) * modalCoeff (H t) k = 0) ∧
      (∀ t, discreteEnergy dx (E t) (H t) =
        (dx / 2) * ∑ k : ZMod N, (‖modalCoeff (E t) k‖ ^ 2 + ‖modalCoeff (H t) k‖ ^ 2)) ∧
      (∀ k t, deriv (fun s ↦ ‖modalCoeff (E s) k‖ ^ 2 + ‖modalCoeff (H s) k‖ ^ 2) t = 0) ∧
      (∀ k t t₀, ‖modalCoeff (E t) k‖ ^ 2 + ‖modalCoeff (H t) k‖ ^ 2 =
        ‖modalCoeff (E t₀) k‖ ^ 2 + ‖modalCoeff (H t₀) k‖ ^ 2) ∧
      (∀ t t₀, discreteEnergy dx (E t) (H t) = discreteEnergy dx (E t₀) (H t₀)))

theorem learnedStencilSpectralProp_def {R : ℕ} (N : ℕ) [NeZero N] (dx : ℝ)
    (wStar : StencilIdx R → ℝ) :
    LearnedStencilSpectralProp N dx wStar =
      (IsSkewStencil wStar ∧
        (∀ θ : ℝ, (stencilSymbol wStar θ).re = 0 ∧
          stencilSymbol wStar (-θ) = -stencilSymbol wStar θ) ∧
        ((maxwellBlockMatrix (convMatrix (N := N) wStar))ᵀ =
          -maxwellBlockMatrix (convMatrix (N := N) wStar)) ∧
        (∀ H₁ E₁ H₂ E₂ : ZMod N → ℝ,
          dx * ((maxwellBlockMatrix (convMatrix wStar) *ᵥ Sum.elim H₁ E₁) ⬝ᵥ Sum.elim H₂ E₂) =
            -(dx * (Sum.elim H₁ E₁ ⬝ᵥ
              (maxwellBlockMatrix (convMatrix wStar) *ᵥ Sum.elim H₂ E₂)))) ∧
        (maxwellUnitaryMatrix N ∈ Matrix.unitaryGroup (ZMod N ⊕ ZMod N) ℂ ∧
          (maxwellUnitaryMatrix N)ᴴ *
              ((maxwellBlockMatrix (convMatrix (N := N) wStar)).map Complex.ofRealHom) *
              maxwellUnitaryMatrix N =
            Matrix.diagonal (Sum.elim (fun k ↦ stencilSymbol wStar (modeAngle N k))
              (fun k ↦ -stencilSymbol wStar (modeAngle N k)))) ∧
        (∀ k : ZMod N,
          ({stencilSymbol wStar (modeAngle N k), -stencilSymbol wStar (modeAngle N k)} : Set ℂ) =
            {Complex.I * (‖stencilSymbol wStar (modeAngle N k)‖ : ℂ),
              -(Complex.I * (‖stencilSymbol wStar (modeAngle N k)‖ : ℂ))}) ∧
        (∀ (E H : ℝ → ZMod N → ℝ), IsSemiDiscreteMaxwell (convOp wStar) E H →
          (∀ k t, HasDerivAt (fun s ↦ ![modalCoeff (H s) k, modalCoeff (E s) k])
            (maxwellFourierBlock (stencilSymbol wStar (modeAngle N k)) *ᵥ
              ![modalCoeff (H t) k, modalCoeff (E t) k]) t) ∧
          (∀ k t, deriv (deriv (fun s ↦ modalCoeff (E s) k)) t +
            ((‖stencilSymbol wStar (modeAngle N k)‖ ^ 2 : ℝ) : ℂ) * modalCoeff (E t) k = 0) ∧
          (∀ k t, deriv (deriv (fun s ↦ modalCoeff (H s) k)) t +
            ((‖stencilSymbol wStar (modeAngle N k)‖ ^ 2 : ℝ) : ℂ) * modalCoeff (H t) k = 0) ∧
          (∀ t, discreteEnergy dx (E t) (H t) =
            (dx / 2) * ∑ k : ZMod N, (‖modalCoeff (E t) k‖ ^ 2 + ‖modalCoeff (H t) k‖ ^ 2)) ∧
          (∀ k t, deriv (fun s ↦ ‖modalCoeff (E s) k‖ ^ 2 + ‖modalCoeff (H s) k‖ ^ 2) t = 0) ∧
          (∀ k t t₀, ‖modalCoeff (E t) k‖ ^ 2 + ‖modalCoeff (H t) k‖ ^ 2 =
            ‖modalCoeff (E t₀) k‖ ^ 2 + ‖modalCoeff (H t₀) k‖ ^ 2) ∧
          (∀ t t₀, discreteEnergy dx (E t) (H t) = discreteEnergy dx (E t₀) (H t₀)))) := by rfl

theorem learnedStencilSpectralProp_iff {R : ℕ} (N : ℕ) [NeZero N] (dx : ℝ)
    (wStar : StencilIdx R → ℝ) :
    LearnedStencilSpectralProp N dx wStar ↔
      IsSkewStencil wStar ∧
        (∀ θ : ℝ, (stencilSymbol wStar θ).re = 0 ∧
          stencilSymbol wStar (-θ) = -stencilSymbol wStar θ) ∧
        ((maxwellBlockMatrix (convMatrix (N := N) wStar))ᵀ =
          -maxwellBlockMatrix (convMatrix (N := N) wStar)) ∧
        (∀ H₁ E₁ H₂ E₂ : ZMod N → ℝ,
          dx * ((maxwellBlockMatrix (convMatrix wStar) *ᵥ Sum.elim H₁ E₁) ⬝ᵥ Sum.elim H₂ E₂) =
            -(dx * (Sum.elim H₁ E₁ ⬝ᵥ
              (maxwellBlockMatrix (convMatrix wStar) *ᵥ Sum.elim H₂ E₂)))) ∧
        (maxwellUnitaryMatrix N ∈ Matrix.unitaryGroup (ZMod N ⊕ ZMod N) ℂ ∧
          (maxwellUnitaryMatrix N)ᴴ *
              ((maxwellBlockMatrix (convMatrix (N := N) wStar)).map Complex.ofRealHom) *
              maxwellUnitaryMatrix N =
            Matrix.diagonal (Sum.elim (fun k ↦ stencilSymbol wStar (modeAngle N k))
              (fun k ↦ -stencilSymbol wStar (modeAngle N k)))) ∧
        (∀ k : ZMod N,
          ({stencilSymbol wStar (modeAngle N k), -stencilSymbol wStar (modeAngle N k)} : Set ℂ) =
            {Complex.I * (‖stencilSymbol wStar (modeAngle N k)‖ : ℂ),
              -(Complex.I * (‖stencilSymbol wStar (modeAngle N k)‖ : ℂ))}) ∧
        (∀ (E H : ℝ → ZMod N → ℝ), IsSemiDiscreteMaxwell (convOp wStar) E H →
          (∀ k t, HasDerivAt (fun s ↦ ![modalCoeff (H s) k, modalCoeff (E s) k])
            (maxwellFourierBlock (stencilSymbol wStar (modeAngle N k)) *ᵥ
              ![modalCoeff (H t) k, modalCoeff (E t) k]) t) ∧
          (∀ k t, deriv (deriv (fun s ↦ modalCoeff (E s) k)) t +
            ((‖stencilSymbol wStar (modeAngle N k)‖ ^ 2 : ℝ) : ℂ) * modalCoeff (E t) k = 0) ∧
          (∀ k t, deriv (deriv (fun s ↦ modalCoeff (H s) k)) t +
            ((‖stencilSymbol wStar (modeAngle N k)‖ ^ 2 : ℝ) : ℂ) * modalCoeff (H t) k = 0) ∧
          (∀ t, discreteEnergy dx (E t) (H t) =
            (dx / 2) * ∑ k : ZMod N, (‖modalCoeff (E t) k‖ ^ 2 + ‖modalCoeff (H t) k‖ ^ 2)) ∧
          (∀ k t, deriv (fun s ↦ ‖modalCoeff (E s) k‖ ^ 2 + ‖modalCoeff (H s) k‖ ^ 2) t = 0) ∧
          (∀ k t t₀, ‖modalCoeff (E t) k‖ ^ 2 + ‖modalCoeff (H t) k‖ ^ 2 =
            ‖modalCoeff (E t₀) k‖ ^ 2 + ‖modalCoeff (H t₀) k‖ ^ 2) ∧
          (∀ t t₀, discreteEnergy dx (E t) (H t) = discreteEnergy dx (E t₀) (H t₀))) := by rfl

private theorem learned_stencil_spectral_core {R N : ℕ} [NeZero N]
    {wStar : StencilIdx R → ℝ} (hw : IsSkewStencil wStar) (dx : ℝ) :
    LearnedStencilSpectralProp N dx wStar :=
  ⟨hw,
    fun θ ↦ ⟨stencilSymbol_re_eq_zero hw θ, stencilSymbol_neg hw θ⟩,
    transpose_maxwellBlockMatrix_eq_neg (transpose_convMatrix_eq_neg_of_isSkewStencil hw),
    fun H₁ E₁ H₂ E₂ ↦ maxwellBlockMatrix_skewAdjoint_of_isSkewStencil dx hw H₁ E₁ H₂ E₂,
    ⟨maxwellUnitaryMatrix_mem_unitaryGroup N,
      conjTranspose_mul_maxwellBlockMatrix_mul wStar⟩,
    fun k ↦ (maxwellFourierBlock_eigen_imag (stencilSymbol_re_eq_zero hw (modeAngle N k))).1,
    fun E H hsol ↦ ⟨
      fun k t ↦ modalSystem_hasDerivAt_of_isSemiDiscreteMaxwell hsol k t,
      fun k t ↦ harmonic_oscillator_modalCoeff_E hw hsol k t,
      fun k t ↦ harmonic_oscillator_modalCoeff_H hw hsol k t,
      fun t ↦ discreteEnergy_eq_sum_norm_modalCoeff dx (E t) (H t),
      fun k t ↦ deriv_modalEnergy_eq_zero hw hsol k t,
      fun k t t₀ ↦ modalEnergy_eq_const_of_isSkewStencil hw hsol k t t₀,
      fun t t₀ ↦ discreteEnergy_eq_const_of_isSkewAdjoint
        (isSkewAdjointWrt_convOp_of_isSkewStencil dx hw) hsol t t₀⟩⟩

/-- Spectral structure and modal energy-conservation theorem for **any** solution `wStar` of the
quadratic program `\eqref{eq:full-qP}` (`IsQPSolution A b lam 0 M wStar`), with no restriction on
`lam` or `M`. -/
theorem learned_stencil_spectral_of_isQPSolution {m : Type*} [Fintype m] {R N : ℕ} [NeZero N]
    {A : Matrix m (StencilIdx R) ℝ} {b : m → ℝ} {lam M : ℝ} {wStar : StencilIdx R → ℝ}
    (hsol : IsQPSolution A b lam 0 M wStar) (dx : ℝ) :
    LearnedStencilSpectralProp N dx wStar :=
  learned_stencil_spectral_core
    ((mem_eqFeasibleSet_zero_iff_isSkewStencil wStar).mp (mem_qpFeasibleSet.mp hsol.1).1) dx

/-- Spectral structure and modal energy-conservation theorem for **any** solution `wStar` of the
equality-constrained quadratic program (`IsQPEqSolution A b lam 0 wStar`), with no restriction on
`lam`. -/
theorem learned_stencil_spectral_of_isQPEqSolution {m : Type*} [Fintype m] {R N : ℕ} [NeZero N]
    {A : Matrix m (StencilIdx R) ℝ} {b : m → ℝ} {lam : ℝ} {wStar : StencilIdx R → ℝ}
    (hsol : IsQPEqSolution A b lam 0 wStar) (dx : ℝ) :
    LearnedStencilSpectralProp N dx wStar :=
  learned_stencil_spectral_core ((mem_eqFeasibleSet_zero_iff_isSkewStencil wStar).mp hsol.1) dx

/-- Spectral structure and modal energy-conservation theorem specialized to the canonical unique
minimizer `qpOptimalStencil A b lam hlam M hM` of `\eqref{eq:full-qP}` (`0 < lam`, `0 ≤ M`). -/
theorem learned_stencil_spectral_theorem_qp {m : Type*} [Fintype m] {R N : ℕ} [NeZero N]
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (M : ℝ) (hM : 0 ≤ M) (dx : ℝ) :
    LearnedStencilSpectralProp N dx (qpOptimalStencil A b lam hlam M hM) :=
  learned_stencil_spectral_of_isQPSolution
    ⟨qpOptimalStencil_mem A b lam hlam M hM, qpOptimalStencil_isMinOn A b lam hlam M hM⟩ dx

/-- Spectral structure and modal energy-conservation theorem specialized to the canonical unique
minimizer `qpEqOptimalStencil A b lam hlam` of the equality-constrained relaxation (`0 < lam`). -/
theorem learned_stencil_spectral_theorem_qpEq {m : Type*} [Fintype m] {R N : ℕ} [NeZero N]
    (A : Matrix m (StencilIdx R) ℝ) (b : m → ℝ) (lam : ℝ) (hlam : 0 < lam) (dx : ℝ) :
    LearnedStencilSpectralProp N dx (qpEqOptimalStencil A b lam hlam) :=
  learned_stencil_spectral_of_isQPEqSolution
    ⟨qpEqOptimalStencil_mem A b lam hlam, qpEqOptimalStencil_isMinOn A b lam hlam⟩ dx

end LearnedSpectral

end Papers.arxiv_2601_01902
