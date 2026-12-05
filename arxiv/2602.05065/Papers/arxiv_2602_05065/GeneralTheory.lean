module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Xu, Pierfrancesco Beneventano, Isaac
   Chuang, Liu Ziyin, "Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model",
   arXiv:2602.05065 (v1), https://arxiv.org/abs/2602.05065. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2602_05065.Defs
public import Papers.arxiv_2602_05065.MSECalculusBridge

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# General Theory of Sharpness and Gradient Fluctuation (Theorem 2)

This module formalizes Theorem 2 (General Theory) of Xu, Beneventano, Chuang, and Ziyin,
*Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model* (`arXiv:2602.05065v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the
`C²` MSE expectation bridge (`MSECalculusBridge`).

## Main results

- `trace_mul_bounds_of_posSemidef`: spectral trace inequalities
  `λ_min(Σ_ε) Tr(M) ≤ Tr(Σ_ε M) ≤ λ_max(Σ_ε) Tr(M)` for Hermitian `Σ_ε` and `M ⪰ 0`.
- `expectedGram_fluctuation_bounds`, `expectedGram_sharpness_bounds_of_posDef`: pure
  Jacobian-level fluctuation and sharpness bounds via `expectedGram` from `MSECalculusBridge`.
- `general_theory_fluctuation_bounds`, `general_theory_sharpness_bounds_of_posDef`: sharp repair
  of Theorem 2 for `C²` `mseLoss` models under zero-mean label noise independent of `x`.
- `general_theory_literal_false`: Discrepancy 2 counterexample on `d_y = p = 1` with linear
  `f(θ, x) = x θ` at `θ = 0`, `x ≡ 1`, and `y ~ N(0, 2)`, showing `λ_min(Σ_ε) S = 4 > 1 = T`.
- Anonymous `Fin 2` non-vacuity witness: concrete anisotropic `Σ_ε = diag(1, 9)` and nonlinear
  `C²` model (`∇²f ≠ 0` cancelled in expectation by `𝔼[e] = 0`) jointly satisfying
  `general_theory_fluctuation_bounds` and `general_theory_sharpness_bounds_of_posDef`.

## Source correspondence

- `main.tex` (arXiv:2602.05065v1):
  Theorem 2 (`main.tex:488-506`, eq. 491). Lemma 1 (`240-243`, `558-579`), the $D = 2$ example
  (`246-254`), and Lemma 2 (`294-302`, `583-621`) are formalized in `ExponentialSymmetry`; the
  `C²` `mseLoss` calculus and expectation bridge (`465-506`) in `MSECalculusBridge`; and
  Proposition 1 (`848-871`) in `InitialSharpness`.

## Formalization notes

- **Discrepancy 2 (Theorem 2)** (`general_theory_literal_false`): Theorem 2 (`main.tex:491`)
  swaps `S` and `T`, writing `λ_min(Σ_ε) S ≤ T ≤ λ_max(Σ_ε) S` instead of
  `λ_min(Σ_ε) T ≤ S ≤ λ_max(Σ_ε) T` (and equivalently `λ_max(Σ_ε)⁻¹ S ≤ T ≤ λ_min(Σ_ε)⁻¹ S`
  when `Σ_ε ≻ 0`).
-/

public section

namespace Papers.arxiv_2602_05065

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Section 3: General Theory (Theorem 2) -/

private lemma unitary_mul_transpose {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2

private lemma spectral_eq_mul_diagonal_mul_transpose {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem

private lemma unitary_quadForm_apply {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (H : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    ((hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ * H *
      (hA.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)) i j =
      (hA.eigenvectorBasis i : Fin p → ℝ) ⬝ᵥ (H *ᵥ (hA.eigenvectorBasis j : Fin p → ℝ)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Spectral trace bounds for symmetric `Seps` and positive semidefinite `M`:
`λ_min(Seps) Tr(M) ≤ Tr(Seps M) ≤ λ_max(Seps) Tr(M)`. -/
theorem trace_mul_bounds_of_posSemidef {d_y : ℕ} [NeZero d_y]
    {Seps M : Matrix (Fin d_y) (Fin d_y) ℝ} (hEps : Seps.IsHermitian) (hM : M.PosSemidef) :
    minEig hEps * M.trace ≤ (Seps * M).trace ∧
      (Seps * M).trace ≤ maxEig hEps * M.trace := by
  set U : Matrix (Fin d_y) (Fin d_y) ℝ := (hEps.eigenvectorUnitary : Matrix (Fin d_y) (Fin d_y) ℝ)
  have hUU : U * Uᵀ = 1 := unitary_mul_transpose hEps
  have hdiag_nonneg : ∀ i : Fin d_y, 0 ≤ (Uᵀ * M * U) i i := fun i ↦ by
    rw [unitary_quadForm_apply hEps M i i]
    simpa [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (hEps.eigenvectorBasis i : Fin d_y → ℝ)
  have htrM : M.trace = ∑ i : Fin d_y, (Uᵀ * M * U) i i := by
    rw [← show (Uᵀ * M * U).trace = M.trace by rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]]
    rfl
  have htrSM : (Seps * M).trace = ∑ i : Fin d_y, hEps.eigenvalues i * (Uᵀ * M * U) i i := by
    calc (Seps * M).trace
        = ((U * Matrix.diagonal hEps.eigenvalues * Uᵀ) * M).trace := by
          rw [← spectral_eq_mul_diagonal_mul_transpose hEps]
      _ = (Matrix.diagonal hEps.eigenvalues * (Uᵀ * M * U)).trace := by
          rw [Matrix.mul_assoc U _ Uᵀ, Matrix.mul_assoc U (_ * Uᵀ), Matrix.trace_mul_comm U]
          simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin d_y, hEps.eigenvalues i * (Uᵀ * M * U) i i := by
          simp [Matrix.trace, Matrix.diagonal_mul]
  rw [htrM, htrSM, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (minEig_le_eigenvalue hEps i) (hdiag_nonneg i),
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (eigenvalue_le_maxEig hEps i) (hdiag_nonneg i)⟩

section ExpectedGramBounds

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d_y p : ℕ} [NeZero d_y]
  {J : Ω → Matrix (Fin d_y) (Fin p) ℝ} {e : Ω → Fin d_y → ℝ}
  {Seps : Matrix (Fin d_y) (Fin d_y) ℝ}

/-- Pure Jacobian-level fluctuation bounds:
`λ_min(Seps) 𝔼[Tr(Jᵀ J)] ≤ 𝔼[‖Jᵀ e‖²] ≤ λ_max(Seps) 𝔼[Tr(Jᵀ J)]`. -/
theorem expectedGram_fluctuation_bounds (hEps : Seps.IsHermitian) (hIndep : IndepFun e J μ)
    (he_int : ∀ i j, Integrable (fun ω ↦ e ω i * e ω j) μ)
    (hJ_int : ∀ i j, Integrable (fun ω ↦ (J ω * (J ω)ᵀ) i j) μ)
    (hCov : ∀ i j, ∫ ω, e ω i * e ω j ∂μ = Seps i j) :
    let T := ∫ ω, ((J ω)ᵀ * J ω).trace ∂μ
    let S := ∫ ω, ((J ω)ᵀ *ᵥ e ω) ⬝ᵥ ((J ω)ᵀ *ᵥ e ω) ∂μ
    minEig hEps * T ≤ S ∧ S ≤ maxEig hEps * T := by
  intro T S
  rw [show T = (expectedGram μ J).trace from expectedSharpness_eq_trace_expectedGram μ hJ_int,
    show S = (Seps * expectedGram μ J).trace from
      expectedFluctuation_eq_trace_mul_expectedGram μ hIndep he_int hJ_int hCov]
  exact trace_mul_bounds_of_posSemidef hEps (expectedGram_posSemidef μ hJ_int)

/-- Equivalent pure Jacobian-level sharpness bounds for positive definite `Seps`. -/
theorem expectedGram_sharpness_bounds_of_posDef (hEps : Seps.PosDef) (hIndep : IndepFun e J μ)
    (he_int : ∀ i j, Integrable (fun ω ↦ e ω i * e ω j) μ)
    (hJ_int : ∀ i j, Integrable (fun ω ↦ (J ω * (J ω)ᵀ) i j) μ)
    (hCov : ∀ i j, ∫ ω, e ω i * e ω j ∂μ = Seps i j) :
    let T := ∫ ω, ((J ω)ᵀ * J ω).trace ∂μ
    let S := ∫ ω, ((J ω)ᵀ *ᵥ e ω) ⬝ᵥ ((J ω)ᵀ *ᵥ e ω) ∂μ
    (maxEig hEps.isHermitian)⁻¹ * S ≤ T ∧ T ≤ (minEig hEps.isHermitian)⁻¹ * S := by
  intro T S
  obtain ⟨hlo, hhi⟩ :=
    expectedGram_fluctuation_bounds μ hEps.isHermitian hIndep he_int hJ_int hCov
  exact ⟨(inv_mul_le_iff₀ (maxEig_pos_of_posDef hEps)).mpr hhi,
    (le_inv_mul_iff₀ (minEig_pos_of_posDef hEps)).mpr hlo⟩

end ExpectedGramBounds

/-- Sharp repair of Theorem 2 (`main.tex:488-506`) for `C^2` `mseLoss`:
`λ_min(Seps) T ≤ S ≤ λ_max(Seps) T`. -/
theorem general_theory_fluctuation_bounds {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) {p d_y : ℕ} [NeZero d_y]
    {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
    {θ : EuclideanSpace ℝ (Fin p)} {x : Ω → X} {y : Ω → EuclideanSpace ℝ (Fin d_y)}
    {Seps : Matrix (Fin d_y) (Fin d_y) ℝ} (hEps : Seps.IsHermitian)
    (hf_smooth : ∀ x', ContDiff ℝ 2 (fun u ↦ f u x'))
    (hf_meas : ∀ u, Measurable (fun x' ↦ f u x')) (hx_meas : AEMeasurable x μ)
    (hIndep : IndepFun (fun ω ↦ y ω - f θ (x ω)) x μ)
    (he_int1 : ∀ i, Integrable (fun ω ↦ (y ω - f θ (x ω)) i) μ)
    (he_int2 : ∀ i j, Integrable (fun ω ↦ (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j) μ)
    (hJ_int : ∀ i j, Integrable (fun ω ↦
      (modelJacobian f θ (x ω) * (modelJacobian f θ (x ω))ᵀ) i j) μ)
    (hH2_int : ∀ k i j, Integrable (fun ω ↦ hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j) μ)
    (hMean : ∀ i, ∫ ω, (y ω - f θ (x ω)) i ∂μ = 0)
    (hCov : ∀ i j, ∫ ω, (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j ∂μ = Seps i j) :
    let T := sharpness (Matrix.of fun i j ↦
      ∫ ω, hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i j ∂μ)
    let S := ∫ ω, ‖fderiv ℝ (fun u ↦ mseLoss f (x ω) (y ω) u) θ‖ ^ 2 ∂μ
    minEig hEps * T ≤ S ∧ S ≤ maxEig hEps * T := by
  intro T S
  rw [show T = (expectedGram μ (fun ω ↦ modelJacobian f θ (x ω))).trace from
      expectedSharpness_mseLoss_eq_trace_expectedGram μ hf_smooth hf_meas hx_meas hIndep
        he_int1 hJ_int hH2_int hMean,
    show S = (Seps * expectedGram μ (fun ω ↦ modelJacobian f θ (x ω))).trace from
      expectedFluctuation_mseLoss_eq_trace_mul_expectedGram μ
        (fun x' ↦ (hf_smooth x').differentiable (by norm_num) θ) hf_meas hIndep he_int2
        hJ_int hCov]
  exact trace_mul_bounds_of_posSemidef hEps (expectedGram_posSemidef μ hJ_int)

/-- Equivalent sharpness bounds for `C^2` `mseLoss` with positive definite `Seps`:
`λ_max(Seps)⁻¹ S ≤ T ≤ λ_min(Seps)⁻¹ S`. -/
theorem general_theory_sharpness_bounds_of_posDef {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] (μ : Measure Ω) {p d_y : ℕ} [NeZero d_y]
    {f : EuclideanSpace ℝ (Fin p) → X → EuclideanSpace ℝ (Fin d_y)}
    {θ : EuclideanSpace ℝ (Fin p)} {x : Ω → X} {y : Ω → EuclideanSpace ℝ (Fin d_y)}
    {Seps : Matrix (Fin d_y) (Fin d_y) ℝ} (hEps : Seps.PosDef)
    (hf_smooth : ∀ x', ContDiff ℝ 2 (fun u ↦ f u x'))
    (hf_meas : ∀ u, Measurable (fun x' ↦ f u x')) (hx_meas : AEMeasurable x μ)
    (hIndep : IndepFun (fun ω ↦ y ω - f θ (x ω)) x μ)
    (he_int1 : ∀ i, Integrable (fun ω ↦ (y ω - f θ (x ω)) i) μ)
    (he_int2 : ∀ i j, Integrable (fun ω ↦ (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j) μ)
    (hJ_int : ∀ i j, Integrable (fun ω ↦
      (modelJacobian f θ (x ω) * (modelJacobian f θ (x ω))ᵀ) i j) μ)
    (hH2_int : ∀ k i j, Integrable (fun ω ↦ hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j) μ)
    (hMean : ∀ i, ∫ ω, (y ω - f θ (x ω)) i ∂μ = 0)
    (hCov : ∀ i j, ∫ ω, (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j ∂μ = Seps i j) :
    let T := sharpness (Matrix.of fun i j ↦
      ∫ ω, hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i j ∂μ)
    let S := ∫ ω, ‖fderiv ℝ (fun u ↦ mseLoss f (x ω) (y ω) u) θ‖ ^ 2 ∂μ
    (maxEig hEps.isHermitian)⁻¹ * S ≤ T ∧ T ≤ (minEig hEps.isHermitian)⁻¹ * S := by
  intro T S
  obtain ⟨hlo, hhi⟩ := general_theory_fluctuation_bounds μ hEps.isHermitian hf_smooth hf_meas
    hx_meas hIndep he_int1 he_int2 hJ_int hH2_int hMean hCov
  exact ⟨(inv_mul_le_iff₀ (maxEig_pos_of_posDef hEps)).mpr hhi,
    (le_inv_mul_iff₀ (minEig_pos_of_posDef hEps)).mpr hlo⟩

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hvar : Var[id; gaussianReal 0 v] = (v : ℝ) := variance_id_gaussianReal
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
  simpa [Pi.pow_apply, integral_id_gaussianReal] using hvar

private lemma gaussian_mse_witness_setup
    (f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1)) (hf0 : f 0 1 = 0) :
    let μ : Measure ℝ := gaussianReal 0 2; let Seps : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let θ : EuclideanSpace ℝ (Fin 1) := 0; let x : ℝ → ℝ := fun _ ↦ 1
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun ω ↦ EuclideanSpace.single 0 ω
    ∃ hEps : Seps.IsHermitian, IsProbabilityMeasure μ ∧ minEig hEps = 2 ∧
      IndepFun (fun ω ↦ y ω - f θ (x ω)) x μ ∧
      (∀ i, Integrable (fun ω ↦ (y ω - f θ (x ω)) i) μ) ∧
      (∀ i j, Integrable (fun ω ↦ (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j) μ) ∧
      (∀ i j, Integrable (fun ω ↦
        (modelJacobian f θ (x ω) * (modelJacobian f θ (x ω))ᵀ) i j) μ) ∧
      (∀ k i j, Integrable (fun ω ↦ hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j) μ) ∧
      (∀ i, ∫ ω, (y ω - f θ (x ω)) i ∂μ = 0) ∧
      (∀ i j, ∫ ω, (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j ∂μ = Seps i j) := by
  intro μ Seps θ x y
  have hEps : Seps.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [Seps]
  have hres : ∀ ω, y ω - f θ (x ω) = y ω := fun ω ↦ by simp [θ, x, hf0]
  have hind : IndepFun (fun ω ↦ y ω - f θ (x ω)) x μ := by
    simp_rw [hres]; exact indepFun_const_right _ _
  refine ⟨hEps, instIsProbabilityMeasureGaussianReal 0 2, ?_, hind, ?_, ?_,
    fun _ _ ↦ by dsimp only [x]; exact integrable_const _,
    fun _ _ _ ↦ by dsimp only [x]; exact integrable_const _, ?_, ?_⟩
  · have h0 : hEps.eigenvalues 0 = 2 := by
      simpa [Seps, Matrix.trace, Fin.sum_univ_one] using hEps.trace_eq_sum_eigenvalues.symm
    obtain ⟨i, hi⟩ := exists_eigenvalue_eq_minEig hEps; fin_cases i; exact hi.symm.trans h0
  · simp_rw [hres]; intro i
    rw [Subsingleton.elim i 0, show (fun ω ↦ (y ω).ofLp 0) = id from funext fun ω ↦ by simp [y]]
    exact (memLp_id_gaussianReal 1).integrable le_rfl
  · simp_rw [hres]; intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0,
      show (fun ω ↦ (y ω).ofLp 0 * (y ω).ofLp 0) = fun ω ↦ ω ^ 2 from
        funext fun ω ↦ by simp [y, sq]]
    exact (memLp_id_gaussianReal 2).integrable_sq
  · simp_rw [hres]; intro i; rw [Subsingleton.elim i 0]; simp [y, μ]
  · simp_rw [hres]; intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [y, Seps, μ, sq] using integral_sq_gaussianReal_zero 2

/-- Discrepancy 2 (Theorem 2) counterexample (eq. 491 swaps `S` and `T`): on `d_y = p = 1`,
linear `f θ x = x • θ` at `θ = 0`, `x ≡ 1`, and `y ~ N(0, 2)` (`Seps = 2 • I₁`), every
Theorem 2 hypothesis holds yet `T = 1`, `S = 2`, and `λ_min(Seps) * S = 4 > 1 = T`. -/
theorem general_theory_literal_false :
    let μ : Measure ℝ := gaussianReal 0 2; let Seps : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun θ x ↦ x • θ
    let θ : EuclideanSpace ℝ (Fin 1) := 0; let x : ℝ → ℝ := fun _ ↦ 1
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun ω ↦ EuclideanSpace.single 0 ω
    ∃ hEps : Seps.IsHermitian, IsProbabilityMeasure μ ∧
      (∀ x', ContDiff ℝ 2 (fun u ↦ f u x')) ∧ (∀ u, Measurable (fun x' ↦ f u x')) ∧
      AEMeasurable x μ ∧ IndepFun (fun ω ↦ y ω - f θ (x ω)) x μ ∧
      (∀ i, Integrable (fun ω ↦ (y ω - f θ (x ω)) i) μ) ∧
      (∀ i j, Integrable (fun ω ↦ (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j) μ) ∧
      (∀ i j, Integrable (fun ω ↦
        (modelJacobian f θ (x ω) * (modelJacobian f θ (x ω))ᵀ) i j) μ) ∧
      (∀ k i j, Integrable (fun ω ↦ hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j) μ) ∧
      (∀ i, ∫ ω, (y ω - f θ (x ω)) i ∂μ = 0) ∧
      (∀ i j, ∫ ω, (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j ∂μ = Seps i j) ∧
      let T := sharpness (Matrix.of fun i j ↦
        ∫ ω, hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i j ∂μ)
      let S := ∫ ω, ‖fderiv ℝ (fun u ↦ mseLoss f (x ω) (y ω) u) θ‖ ^ 2 ∂μ
      T = 1 ∧ S = 2 ∧ minEig hEps * S > T := by
  intro μ Seps f θ x y
  obtain ⟨hEps, hprob, hmin, hIndep, he1, he2, hJ_int, hH2_int, hmean, hcov⟩ :=
    gaussian_mse_witness_setup f (by simp [f])
  have hf_sm : ∀ x', ContDiff ℝ 2 (fun u ↦ f u x') := fun x' ↦
    ContDiff.smul (contDiff_const : ContDiff ℝ 2 fun _ ↦ x') contDiff_id
  have hf_ms : ∀ u, Measurable (fun x' ↦ f u x') :=
    fun _ ↦ (continuous_id.smul continuous_const).measurable
  have hJ1 : ∀ ω, modelJacobian f θ (x ω) = 1 := fun ω ↦ by
    ext k i; fin_cases k; fin_cases i
    rw [modelJacobian_apply, show (fun u : EuclideanSpace ℝ (Fin 1) ↦ f u (x ω)) = id from
      funext fun u ↦ by simp [f, x], fderiv_id]; simp
  have hEG : expectedGram μ (fun ω ↦ modelJacobian f θ (x ω)) = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [expectedGram_apply, hJ1, μ, Measure.real, measure_univ]
  have hT : sharpness (Matrix.of fun i j ↦
      ∫ ω, hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i j ∂μ) = 1 := by
    rw [expectedSharpness_mseLoss_eq_trace_expectedGram μ hf_sm hf_ms measurable_const.aemeasurable
      hIndep he1 hJ_int hH2_int hmean, hEG]; simp [Matrix.trace]
  have hS : ∫ ω, ‖fderiv ℝ (fun u ↦ mseLoss f (x ω) (y ω) u) θ‖ ^ 2 ∂μ = 2 := by
    rw [expectedFluctuation_mseLoss_eq_trace_mul_expectedGram μ
      (fun x' ↦ (hf_sm x').differentiable (by norm_num) θ) hf_ms hIndep he2 hJ_int hcov,
      hEG, Matrix.mul_one]; simp [Matrix.trace]
  refine ⟨hEps, hprob, hf_sm, hf_ms, measurable_const.aemeasurable, hIndep, he1, he2,
    hJ_int, hH2_int, hmean, hcov, hT, hS, by rw [hT, hS, hmin]; norm_num⟩

/-- Non-vacuity witness for `general_theory_fluctuation_bounds` and
`general_theory_sharpness_bounds_of_posDef` on `d_y = p = 2` with anisotropic positive definite
noise covariance `Seps = diag(1, 9)` and a genuinely nonlinear `C^2` model (`∇²f ≠ 0`, cancelled
in expectation by `𝔼[e] = 0`). -/
example :
    let ν : Fin 2 → Measure ℝ := fun i ↦ gaussianReal 0 (if i = 0 then 1 else 9)
    let μ : Measure (Fin 2 → ℝ) := Measure.pi ν
    let Seps : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 9]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun θ x ↦ x • θ + ((1 / 2 : ℝ) * (θ 0) ^ 2) • EuclideanSpace.single 0 1
    let θ : EuclideanSpace ℝ (Fin 2) := 0
    let x : (Fin 2 → ℝ) → ℝ := fun _ ↦ (1 : ℝ)
    let y : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ω
    ∃ hEps : Seps.PosDef, IsProbabilityMeasure μ ∧ Seps 0 0 ≠ Seps 1 1 ∧
      hessianMatrix (fun u ↦ (f u (x 0)) 0) θ 0 0 ≠ 0 ∧
      let T := sharpness (Matrix.of fun i j ↦
        ∫ ω, hessianMatrix (fun u ↦ mseLoss f (x ω) (y ω) u) θ i j ∂μ)
      let S := ∫ ω, ‖fderiv ℝ (fun u ↦ mseLoss f (x ω) (y ω) u) θ‖ ^ 2 ∂μ
      (minEig hEps.isHermitian * T ≤ S ∧ S ≤ maxEig hEps.isHermitian * T) ∧
      ((maxEig hEps.isHermitian)⁻¹ * S ≤ T ∧ T ≤ (minEig hEps.isHermitian)⁻¹ * S) := by
  intro ν μ Seps f θ x y
  have hEps : Seps.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Seps]
    · have hsum : star v ⬝ᵥ (Seps *ᵥ v) = (v 0) ^ 2 + 9 * (v 1) ^ 2 := by
        simp [Seps, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, sq]; ring
      rw [hsum]
      by_contra hle; push Not at hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  have hSeps_ne : Seps 0 0 ≠ Seps 1 1 := by simp [Seps]
  have hν_prob : ∀ i : Fin 2, IsProbabilityMeasure (ν i) := fun i ↦ by
    fin_cases i <;> exact instIsProbabilityMeasureGaussianReal 0 _
  have hμ_prob : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure ν
  have hmp : ∀ i : Fin 2, MeasurePreserving (Function.eval i) μ (ν i) :=
    fun i ↦ measurePreserving_eval ν i
  have hres : ∀ ω, y ω - f θ (x ω) = y ω := fun ω ↦ by simp [θ, x, f]
  have hIndep : IndepFun (fun ω ↦ y ω - f θ (x ω)) x μ := by
    simp_rw [hres]; exact indepFun_const_right _ _
  have he1 : ∀ i : Fin 2, Integrable (fun ω ↦ (y ω - f θ (x ω)) i) μ := fun i ↦ by
    simp_rw [hres]
    have h1 : Integrable (id : ℝ → ℝ) (ν i) := (memLp_id_gaussianReal 1).integrable le_rfl
    exact ((hmp i).integrable_comp h1.aestronglyMeasurable).mpr h1
  have hmean : ∀ i : Fin 2, ∫ ω, (y ω - f θ (x ω)) i ∂μ = 0 := fun i ↦ by
    simp_rw [hres]
    have h1 : ∫ ω, Function.eval i ω ∂μ = ∫ t : ℝ, t ∂ν i := by
      rw [← (hmp i).map_eq]
      exact (integral_map (hmp i).measurable.aemeasurable
        continuous_id.aestronglyMeasurable).symm
    have h0 : ∫ t : ℝ, t ∂ν i = 0 := by fin_cases i <;> exact integral_id_gaussianReal
    exact h1.trans h0
  have hind_coord : iIndepFun (fun i : Fin 2 ↦ fun ω : Fin 2 → ℝ ↦ ω i) μ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have he2 : ∀ i j : Fin 2, Integrable (fun ω ↦ (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j) μ := by
    simp_rw [hres]; intro i j
    by_cases hij : i = j
    · subst hij
      have h2 : Integrable (fun t : ℝ ↦ t ^ 2) (ν i) := (memLp_id_gaussianReal 2).integrable_sq
      simpa [y, sq,
        Function.comp_def] using ((hmp i).integrable_comp h2.aestronglyMeasurable).mpr h2
    · exact (hind_coord.indepFun hij).integrable_mul
        (by simpa [hres, y] using he1 i) (by simpa [hres, y] using he1 j)
  have hcov : ∀ i j : Fin 2,
      ∫ ω, (y ω - f θ (x ω)) i * (y ω - f θ (x ω)) j ∂μ = Seps i j := by
    simp_rw [hres]; intro i j
    by_cases hij : i = j
    · subst hij
      have h2 : ∫ ω, Function.eval i ω ^ 2 ∂μ = ∫ t : ℝ, t ^ 2 ∂ν i := by
        rw [← (hmp i).map_eq]
        exact (integral_map (hmp i).measurable.aemeasurable
          (continuous_pow 2).aestronglyMeasurable).symm
      rw [show (fun ω ↦ (y ω).ofLp i * (y ω).ofLp i) = fun ω ↦ Function.eval i ω ^ 2 from
        funext fun ω ↦ (sq (ω i)).symm, h2]
      fin_cases i
      · simpa [Seps, ν] using integral_sq_gaussianReal_zero 1
      · simpa [Seps, ν] using integral_sq_gaussianReal_zero 9
    · have hei : Integrable (fun ω : Fin 2 → ℝ ↦ ω i) μ := by simpa [hres, y] using he1 i
      have hej : Integrable (fun ω : Fin 2 → ℝ ↦ ω j) μ := by simpa [hres, y] using he1 j
      have h0 : ∫ ω, ω i * ω j ∂μ = (∫ ω, ω i ∂μ) * ∫ ω, ω j ∂μ :=
        (hind_coord.indepFun hij).integral_fun_mul_eq_mul_integral
          hei.aestronglyMeasurable hej.aestronglyMeasurable
      have hi0 : ∫ ω, ω i ∂μ = 0 := by simpa [hres, y] using hmean i
      rw [show (fun ω ↦ (y ω).ofLp i * (y ω).ofLp j) = fun ω ↦ ω i * ω j from rfl,
        h0, hi0, zero_mul]
      simp [Seps, Matrix.diagonal_apply_ne _ hij]
  let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0
  have hf_sm : ∀ x', ContDiff ℝ 2 (fun u ↦ f u x') := fun x' ↦
    ContDiff.add (ContDiff.smul (contDiff_const : ContDiff ℝ 2 fun _ ↦ x') contDiff_id)
      (ContDiff.smul
        ((contDiff_const : ContDiff ℝ 2 fun _ ↦ (1 / 2 : ℝ)).mul (c0.contDiff.pow 2))
        (contDiff_const : ContDiff ℝ 2 fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  have hf_ms : ∀ u, Measurable (fun x' ↦ f u x') := fun _ ↦
    ((continuous_id.smul continuous_const).add continuous_const).measurable
  have hJ_int : ∀ k l, Integrable (fun ω ↦
      (modelJacobian f θ (x ω) * (modelJacobian f θ (x ω))ᵀ) k l) μ := fun _ _ ↦ by
    dsimp only [x]; exact integrable_const _
  have hH2_int : ∀ k i j, Integrable (fun ω ↦ hessianMatrix (fun u ↦ (f u (x ω)) k) θ i j) μ :=
    fun _ _ _ ↦ by dsimp only [x]; exact integrable_const _
  have hH2_ne : hessianMatrix (fun u ↦ (f u (x 0)) 0) θ 0 0 ≠ 0 := by
    have hcoord : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (f u (x 0)) 0) =
        fun u ↦ c0 u + (1 / 2 : ℝ) * (c0 u * c0 u) := funext fun u ↦ by simp [f, x, c0, sq]
    have hc0 : c0 (EuclideanSpace.single 0 1) = 1 := by simp [c0]
    have hfd : (fun u : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun w ↦ (f w (x 0)) 0) u (EuclideanSpace.single 0 1)) = fun u ↦ 1 + c0 u := by
      ext u
      have hd : HasFDerivAt (fun w ↦ c0 w + (1 / 2 : ℝ) * (c0 w * c0 w))
          (c0 + (1 / 2 : ℝ) • (c0 u • c0 + c0 u • c0)) u :=
        c0.hasFDerivAt.fun_add ((c0.hasFDerivAt.fun_mul c0.hasFDerivAt).const_mul (1 / 2 : ℝ))
      rw [hcoord, hd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hc0]
      ring
    rw [hessianMatrix_apply, hfd, show fderiv ℝ (fun u ↦ 1 + c0 u) θ = c0 from by
      rw [fderiv_const_add, c0.hasFDerivAt.fderiv], hc0]
    exact one_ne_zero
  exact ⟨hEps, hμ_prob, hSeps_ne, hH2_ne,
    general_theory_fluctuation_bounds μ hEps.isHermitian hf_sm hf_ms
      measurable_const.aemeasurable hIndep he1 he2 hJ_int hH2_int hmean hcov,
    general_theory_sharpness_bounds_of_posDef μ hEps hf_sm hf_ms
      measurable_const.aemeasurable hIndep he1 he2 hJ_int hH2_int hmean hcov⟩

end Papers.arxiv_2602_05065

end
