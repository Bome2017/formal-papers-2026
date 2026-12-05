module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pratt, Oleh Savchuk, Eren Erdogan,
   Ekaksh Kataria, Christal Martin, Syed Afrid Jahan, Frederi Viens, "Optimally Emulating Smooth
   Functions for Bayesian Analyses", arXiv:2610.29685, https://arxiv.org/abs/2610.29685.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2610_29685.BasisAndKernel
public import Papers.arxiv_2610_29685.FourthMomentsAndKernel
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gaussian RBF Emulator, Marginal Likelihood, and Hyperparameter Tuning

Formalization of Sections 2.4–2.7 of Pratt, Savchuk, Erdogan, Kataria, Martin, Jahan, and Viens,
*Optimally Emulating Smooth Functions for Bayesian Analyses* (`arXiv:2610.29685`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `covMatrixC0`, `covMatrixB = C_0 + Δ`, positive definiteness (`posDef_covMatrixB`,
   `posDef_covMatrixB_nugget`) via `gaussianKernel_isStrictlyPosDef`, and the `Λ → ∞` rank-1
   singularity (`covMatrixC0_tendsto_ones_atTop`, `det_onesMatrix_eq_zero`) mitigated by nuggets.
2. `marginalLikelihood` and `normalizedDataLikelihood` (identified with
   `TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • B)` and integrated over `Fin M → ℝ`),
   plus global optimality of `profileSigmaASqMLE` via `ProbabilityTheory.gaussianProfileLogLik`.
3. `dualWeights`, `emulatorMean`, `emulatorCoeffVar`, equivalence with
   `ProbabilityTheory.simpleKrigingMean` / `simpleKrigingVar`, Schur-complement bounds, finite-rank
   and infinite-series feature identities (`tsum_posteriorMean_eq_emulatorMean`).
4. Exact hyperparameter derivatives (`HasDerivAt`/`HasFDerivAt`) for `covMatrixB`, `(covMatrixB)⁻¹`,
   `log det covMatrixB`, `emulatorMean` (`dEmulatorMeanDLambda`), and `logMarginalLikelihood`,
   giving symmetric `negHessianLogZ` (`isSymm_negHessianLogZ`), `hyperparamVarLambda`, and
   `totalEmulatorVar`.
5. Noiseless training-site interpolation, zero `Λ`-sensitivity, zero variance (`Δ = 0`), general
   symmetric-noise and positive-nugget variance, and an explicit 2D non-vacuity witness.

## Source correspondence

* `smooth_theory.tex`:
  - ,  — `covMatrixC0`, `covMatrixB`,
    `posSemidef_covMatrixC0`, `posDef_covMatrixC0`, `posDef_covMatrixB`, `posDef_covMatrixB_nugget`.
  - , , , ,
     — `marginalLikelihood`, `normalizedDataLikelihood`,
    `integral_normalizedDataLikelihood_eq_one`, `integral_marginalLikelihood_eq`,
    `profileSigmaASqMLE`, `marginalLikelihood_le_at_profileMLE`, `marginalLikelihood_at_profileMLE`.
  - ,  — `dualWeights`, `emulatorMean`,
    `emulatorCoeffVar`, `emulatorMean_eq_simpleKrigingMean`, `emulatorCoeffVar_eq_simpleKrigingVar`,
    `posteriorMeanCoeffs`, `posteriorCovCoeffs`, `tsum_posteriorMean_eq_emulatorMean`,
    `tsum_posteriorCov_eq_emulatorCoeffVar`.
  - , , , ,
    , ,  — `covMatrixBDeriv`,
    `covMatrixBSecondDeriv`, `dEmulatorMeanDLambda`, `logMarginalLikelihood`, `negHessianLogZ`,
    `isSymm_negHessianLogZ`, `hyperparamVarLambda`, `totalEmulatorVar`, training-site identities,
    and `emulatorCoeffVar_train_nugget_pos`.
* `smooth_tests.tex`:
  - Large-`Λ` singularity vs diagonal nugget (`smooth_tests.tex:57`) —
    `covMatrixC0_tendsto_ones_atTop`, `det_onesMatrix_eq_zero`, `det_pos_covMatrixB_nugget`.

## Formalization Notes

* `eq:netexactprob`, `eq:ZofSigmaALambda`, and `eq:summary` (`smooth_theory.tex`) omit `(2π)^{-M/2}`
  in `Z(σ_A^2, Λ)` while `eq:Znorm` asserts `∫ Z dy = 1`.
* `eq:summary` (`smooth_theory.tex`) states exponent `-1 / (2 N_train)` instead of `-N_train / 2`
  at the MLE `σ_A^2`.
* `eq:Bprimedef` (`smooth_theory.tex`) gives `Λ^3 dB_{ab}/dΛ = ‖θ_a - θ_b‖^2 C_{0,ab}` (agreeing
  with `‖θ_a - θ_b‖^2 B_{ab}` when `Δ` is diagonal, not for general off-diagonal `Δ`).
* In `eq:Winv0` and `eq:Winv` (`smooth_theory.tex`), `-∇² ln Z` has `+` on `(1 / (2σ_A^2)) yᵀ
  (d² B⁻¹ / dΛ²) y` (as in `eq:Winv`), `-M/σ_A^2 + 3q/σ_A^4` for `W⁻¹_{σ_A σ_A}` (as in
  `eq:Winv0`), and `+ (Λ^3 σ_A^3)⁻¹ yᵀ (B⁻¹ B' B⁻¹) y` for `W⁻¹_{σ_A Λ}` (opposite sign in both).
* `eq:Walphabetaalt` (`smooth_theory.tex:435-438`) writes `W_{αβ} = -∂² ln Z / ∂α ∂β` instead of
  `W⁻¹_{αβ} = -∂² ln Z / ∂α ∂β` (repaired via `negHessianLogZ` and `hyperparamVarLambda`).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2610_29685

/-! ### Gaussian RBF Positive Definiteness, Training Covariance `B = C_0 + Δ`, and Nuggets -/

section KernelAndCovariance

/-- Unconstrained prior correlation matrix `(C_0)_{ab} = gaussianKernel Λ (θ a) (θ b)`. -/
noncomputable def covMatrixC0 {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    Matrix (Fin M) (Fin M) ℝ := Matrix.of fun a b ↦ gaussianKernel Λ (θ a) (θ b)
/-- Definitional unfolding of `covMatrixC0`. -/
lemma covMatrixC0_def {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    covMatrixC0 θ Λ = Matrix.of fun a b ↦ gaussianKernel Λ (θ a) (θ b) := rfl
/-- Entrywise evaluation of `covMatrixC0`. -/
@[simp, grind =] lemma covMatrixC0_apply {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (a b : Fin M) : covMatrixC0 θ Λ a b = gaussianKernel Λ (θ a) (θ b) := rfl
/-- Diagonal entries of `covMatrixC0` equal `1`. -/
@[grind =] lemma covMatrixC0_diag {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (a : Fin M) : covMatrixC0 θ Λ a a = 1 := by simp [covMatrixC0_apply]
/-- Symmetry of `covMatrixC0`. -/
theorem isSymm_covMatrixC0 {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    (covMatrixC0 θ Λ).IsSymm := by ext a b; simp [covMatrixC0_apply, gaussianKernel_symm]
/-- Hermiticity of `covMatrixC0`. -/
theorem isHermitian_covMatrixC0 {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    (covMatrixC0 θ Λ).IsHermitian := isSymm_covMatrixC0 θ Λ
/-- Positive semidefiniteness of `covMatrixC0`. -/
theorem posSemidef_covMatrixC0 {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    (covMatrixC0 θ Λ).PosSemidef := (gaussianKernel_posSemidef N Λ).submatrix θ
/-- Positive definiteness of `covMatrixC0` for injective training sites and `Λ ≠ 0`. -/
theorem posDef_covMatrixC0 {N M : ℕ} {θ : Fin M → EuclideanSpace ℝ (Fin N)}
    (hθ : Function.Injective θ) {Λ : ℝ} (hΛ : Λ ≠ 0) : (covMatrixC0 θ Λ).PosDef :=
  (gaussianKernel_isStrictlyPosDef N hΛ).posDef_submatrix hθ

/-- Training covariance matrix `B = C_0 + Δ`. -/
noncomputable def covMatrixB {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (Δ : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ := covMatrixC0 θ Λ + Δ
/-- Definitional unfolding of `covMatrixB`. -/
lemma covMatrixB_def {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (Δ : Matrix (Fin M) (Fin M) ℝ) : covMatrixB θ Λ Δ = covMatrixC0 θ Λ + Δ := rfl
/-- Entrywise evaluation of `covMatrixB`. -/
@[simp, grind =] lemma covMatrixB_apply {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (Δ : Matrix (Fin M) (Fin M) ℝ) (a b : Fin M) :
    covMatrixB θ Λ Δ a b = covMatrixC0 θ Λ a b + Δ a b := rfl
/-- Zero-noise reduction `covMatrixB θ Λ 0 = covMatrixC0 θ Λ`. -/
@[simp, grind =] lemma covMatrixB_zero_noise {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) : covMatrixB θ Λ 0 = covMatrixC0 θ Λ := by simp [covMatrixB_def]
/-- Symmetry of `covMatrixB` for symmetric `Δ`. -/
theorem isSymm_covMatrixB {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.IsSymm) :
    (covMatrixB θ Λ Δ).IsSymm := (isSymm_covMatrixC0 θ Λ).add hΔ
/-- Positive definiteness of `covMatrixB` for injective sites, `Λ ≠ 0`, and `Δ.PosSemidef`. -/
theorem posDef_covMatrixB {N M : ℕ} {θ : Fin M → EuclideanSpace ℝ (Fin N)}
    (hθ : Function.Injective θ) {Λ : ℝ} (hΛ : Λ ≠ 0) {Δ : Matrix (Fin M) (Fin M) ℝ}
    (hΔ : Δ.PosSemidef) : (covMatrixB θ Λ Δ).PosDef :=
  (posDef_covMatrixC0 hθ hΛ).add_posSemidef hΔ
/-- Invertibility of `covMatrixB`. -/
theorem isUnit_covMatrixB {N M : ℕ} {θ : Fin M → EuclideanSpace ℝ (Fin N)}
    (hθ : Function.Injective θ) {Λ : ℝ} (hΛ : Λ ≠ 0) {Δ : Matrix (Fin M) (Fin M) ℝ}
    (hΔ : Δ.PosSemidef) : IsUnit (covMatrixB θ Λ Δ) := (posDef_covMatrixB hθ hΛ hΔ).isUnit
/-- Determinant positivity of `covMatrixB`. -/
theorem det_pos_covMatrixB {N M : ℕ} {θ : Fin M → EuclideanSpace ℝ (Fin N)}
    (hθ : Function.Injective θ) {Λ : ℝ} (hΛ : Λ ≠ 0) {Δ : Matrix (Fin M) (Fin M) ℝ}
    (hΔ : Δ.PosSemidef) : 0 < (covMatrixB θ Λ Δ).det := (posDef_covMatrixB hθ hΛ hΔ).det_pos

/-- Diagonal nugget noise `(α ^ 2) • 1` equals `ProbabilityTheory.nuggetMatrix`. -/
lemma covMatrixB_nugget_eq {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ α : ℝ) :
    covMatrixB θ Λ ((α ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) =
      ProbabilityTheory.nuggetMatrix (covMatrixC0 θ Λ) (α ^ 2) := rfl
/-- Any nonzero diagonal nugget `(α ^ 2) • 1` makes `covMatrixB` positive definite. -/
theorem posDef_covMatrixB_nugget {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    {α : ℝ} (hα : α ≠ 0) : (covMatrixB θ Λ ((α ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef (posSemidef_covMatrixC0 θ Λ)
    (sq_pos_of_ne_zero hα)

/-- Any nonzero diagonal nugget `(α ^ 2) • 1` ensures `0 < (covMatrixB θ Λ ((α ^ 2) • 1)).det`
for all `Λ` (even in large-`Λ` or collinear regimes; `smooth_tests.tex:57`). -/
theorem det_pos_covMatrixB_nugget {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    {α : ℝ} (hα : α ≠ 0) : 0 < (covMatrixB θ Λ ((α ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))).det :=
  (posDef_covMatrixB_nugget θ Λ hα).det_pos

/-- As `Λ → ∞`, `covMatrixC0 θ Λ` converges entrywise to the rank-1 all-ones matrix
(`smooth_tests.tex:57`). -/
theorem covMatrixC0_tendsto_ones_atTop {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun Λ ↦ covMatrixC0 θ Λ) atTop (𝓝 (Matrix.of fun _ _ : Fin M ↦ (1 : ℝ))) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  simp only [covMatrixC0_apply, gaussianKernel_def, Matrix.of_apply]
  have hinv : Tendsto (fun Λ : ℝ ↦ (Λ ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).inv_tendsto_atTop
  have hmul : Tendsto (fun Λ : ℝ ↦ (-‖θ a - θ b‖ ^ 2 / 2) * (Λ ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hinv
  have hdiv : Tendsto (fun Λ : ℝ ↦ -‖θ a - θ b‖ ^ 2 / (2 * Λ ^ 2)) atTop (𝓝 0) :=
    hmul.congr fun Λ ↦ by ring
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiv

/-- For `M ≥ 2`, the all-ones limit matrix is singular (`det = 0`), explaining why large `Λ`
approaches singularity in the absence of a nugget (`smooth_tests.tex:57`). -/
theorem det_onesMatrix_eq_zero {M : ℕ} (hM : 2 ≤ M) :
    (Matrix.of fun _ _ : Fin M ↦ (1 : ℝ)).det = 0 :=
  Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff]) rfl

end KernelAndCovariance

/-! ### Marginal Likelihood, Normalization, and Profile MLE -/

section LikelihoodAndMLE

/-- Unnormalized marginal likelihood `(σ_A^2)^{-M/2} |B|^{-1/2} exp (-yᵀ B⁻¹ y / (2 σ_A^2))`. -/
noncomputable def marginalLikelihood (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σASq : ℝ) : ℝ :=
  σASq ^ (-(M : ℝ) / 2) * B.det ^ (-(1 / 2 : ℝ)) * Real.exp (-(y ⬝ᵥ (B⁻¹ *ᵥ y)) / (2 * σASq))
/-- Definitional unfolding of `marginalLikelihood`. -/
lemma marginalLikelihood_def (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (σASq : ℝ) :
    marginalLikelihood M B y σASq = σASq ^ (-(M : ℝ) / 2) * B.det ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(y ⬝ᵥ (B⁻¹ *ᵥ y)) / (2 * σASq)) := rfl
/-- Strict positivity of `marginalLikelihood`. -/
theorem marginalLikelihood_pos {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ} (hdet : 0 < B.det)
    (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) : 0 < marginalLikelihood M B y σASq := by
  rw [marginalLikelihood_def]; positivity
/-- Evaluation of `marginalLikelihood` at `σ_A^2` for `σ_A > 0` yields `σ_A^{-M}`. -/
theorem marginalLikelihood_sq_eq (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    {σA : ℝ} (hσA : 0 < σA) : marginalLikelihood M B y (σA ^ 2) =
      σA ^ (-(M : ℝ)) * B.det ^ (-(1 / 2 : ℝ)) * Real.exp (-(y ⬝ᵥ (B⁻¹ *ᵥ y)) / (2 * σA ^ 2)) := by
  rw [marginalLikelihood_def, ← Real.rpow_natCast σA 2, ← Real.rpow_mul hσA.le]; congr 3; ring

/-- Normalized multivariate Gaussian data likelihood `(2π)^{-M/2} Z(σ_A^2, Λ)`. -/
noncomputable def normalizedDataLikelihood (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σASq : ℝ) : ℝ := (2 * Real.pi) ^ (-(M : ℝ) / 2) * marginalLikelihood M B y σASq
/-- Definitional unfolding of `normalizedDataLikelihood`. -/
lemma normalizedDataLikelihood_def (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σASq : ℝ) : normalizedDataLikelihood M B y σASq =
      (2 * Real.pi) ^ (-(M : ℝ) / 2) * marginalLikelihood M B y σASq := rfl
/-- Strict positivity of `normalizedDataLikelihood`. -/
theorem normalizedDataLikelihood_pos {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ} (hdet : 0 < B.det)
    (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) : 0 < normalizedDataLikelihood M B y σASq :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (marginalLikelihood_pos hdet y hσ)

private lemma inv_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.det ≠ 0) {c : ℝ} (hc : c ≠ 0) : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv B hB.isUnit]

/-- Identification of `normalizedDataLikelihood` with
`TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • B)`. -/
theorem normalizedDataLikelihood_eq_multivariateGaussianPDFReal {M : ℕ}
    {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.PosDef) (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) :
    normalizedDataLikelihood M B y σASq =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • B) (WithLp.toLp 2 y) := by
  have hdetB : 0 < B.det := hB.det_pos
  have hrpow_det : (σASq • B).det ^ (-(1 : ℝ) / 2) =
      σASq ^ (-(M : ℝ) / 2) * B.det ^ (-(1 / 2 : ℝ)) := by
    rw [Matrix.det_smul, Fintype.card_fin, Real.mul_rpow (pow_nonneg hσ.le _) hdetB.le,
      ← Real.rpow_natCast σASq M, ← Real.rpow_mul hσ.le]; congr 2 <;> ring
  have hinner : ⟪WithLp.toLp 2 y - 0, (σASq • B)⁻¹.toEuclideanLin (WithLp.toLp 2 y - 0)⟫ =
      (y ⬝ᵥ (B⁻¹ *ᵥ y)) / σASq := by
    rw [sub_zero, inv_smul_matrix hdetB.ne' hσ.ne']
    have hmul : (σASq⁻¹ • B⁻¹).toEuclideanLin (WithLp.toLp 2 y) =
        WithLp.toLp 2 ((σASq⁻¹ • B⁻¹) *ᵥ y) := by ext i; rfl
    rw [hmul, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, dotProduct]
    rw [div_eq_mul_inv, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [normalizedDataLikelihood_def, marginalLikelihood_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, hrpow_det, hinner]
  ring_nf

/-- Normalization over `Fin M → ℝ`: `∫ y, normalizedDataLikelihood M B y σASq = 1`. -/
theorem integral_normalizedDataLikelihood_eq_one {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosDef) {σASq : ℝ} (hσ : 0 < σASq) :
    ∫ y : Fin M → ℝ, normalizedDataLikelihood M B y σASq = 1 := by
  have heq : (fun y : Fin M → ℝ ↦ normalizedDataLikelihood M B y σASq) = fun y ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • B)
        (MeasurableEquiv.toLp 2 (Fin M → ℝ) y) :=
    funext fun y ↦ normalizedDataLikelihood_eq_multivariateGaussianPDFReal hB y hσ
  rw [heq, (PiLp.volume_preserving_toLp (Fin M)).integral_comp'
    (TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • B))]
  have hprob : (volume.withDensity
      (TauCeti.Probability.multivariateGaussianPDF 0 (σASq • B))) Set.univ = 1 := by
    rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity (hB.smul hσ) 0]
    exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    TauCeti.Probability.multivariateGaussianPDF_def] at hprob
  have hnn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (σASq • B)
  have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 (σASq • B)) :=
    ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 (σASq • B)).aestronglyMeasurable,
      by simp_rw [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn _)]
         exact (hprob ▸ ENNReal.one_ne_top : _ ≠ ⊤).lt_top⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)
  rw [hprob, ← ENNReal.ofReal_one] at hofReal
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp hofReal

/-- Exact data integral of `marginalLikelihood`: `(2π)^{M/2}`. -/
theorem integral_marginalLikelihood_eq {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.PosDef)
    {σASq : ℝ} (hσ : 0 < σASq) :
    ∫ y : Fin M → ℝ, marginalLikelihood M B y σASq = (2 * Real.pi) ^ ((M : ℝ) / 2) := by
  have hfac : (fun y : Fin M → ℝ ↦ marginalLikelihood M B y σASq) =
      fun y ↦ (2 * Real.pi) ^ ((M : ℝ) / 2) * normalizedDataLikelihood M B y σASq := by
    ext y; rw [normalizedDataLikelihood_def, ← mul_assoc, ← Real.rpow_add (by positivity),
      show (M : ℝ) / 2 + -(M : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  rw [hfac, integral_const_mul, integral_normalizedDataLikelihood_eq_one hB hσ, mul_one]

/-- Profile maximum likelihood estimator `σ_A^2 = M⁻¹ yᵀ B⁻¹ y`. -/
noncomputable def profileSigmaASqMLE {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * (y ⬝ᵥ (B⁻¹ *ᵥ y))

/-- Definitional unfolding of `profileSigmaASqMLE`. -/
lemma profileSigmaASqMLE_def {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) :
    profileSigmaASqMLE B y = (M : ℝ)⁻¹ * (y ⬝ᵥ (B⁻¹ *ᵥ y)) := rfl

/-- Zero-observation reduction for `profileSigmaASqMLE`. -/
@[simp, grind =] lemma profileSigmaASqMLE_zero {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) :
    profileSigmaASqMLE B 0 = 0 := by simp [profileSigmaASqMLE_def]

/-- Strict positivity of `profileSigmaASqMLE` for `M > 0`, `B.PosDef`, and `y ≠ 0`. -/
theorem profileSigmaASqMLE_pos {M : ℕ} (hM : 0 < M) {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosDef) {y : Fin M → ℝ} (hy : y ≠ 0) : 0 < profileSigmaASqMLE B y :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM)) (hB.inv.dotProduct_mulVec_pos hy)

/-- Twice the log marginal likelihood equals `ProbabilityTheory.gaussianProfileLogLik`. -/
theorem two_mul_log_marginalLikelihood_eq_gaussianProfileLogLik {M : ℕ}
    {B : Matrix (Fin M) (Fin M) ℝ} (hdet : 0 < B.det) (y : Fin M → ℝ) {σASq : ℝ}
    (hσ : 0 < σASq) : 2 * Real.log (marginalLikelihood M B y σASq) =
      ProbabilityTheory.gaussianProfileLogLik B (y ⬝ᵥ (B⁻¹ *ᵥ y)) σASq := by
  have hp1 : 0 < σASq ^ (-(M : ℝ) / 2) := Real.rpow_pos_of_pos hσ _
  have hp2 : 0 < B.det ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hdet _
  rw [marginalLikelihood_def, Real.log_mul (mul_pos hp1 hp2).ne' (Real.exp_ne_zero _),
    Real.log_mul hp1.ne' hp2.ne', Real.log_rpow hσ, Real.log_rpow hdet, Real.log_exp,
    ProbabilityTheory.gaussianProfileLogLik_def, Fintype.card_fin]; ring

/-- Global maximization of `marginalLikelihood` over `σASq > 0` at `profileSigmaASqMLE B y`. -/
theorem marginalLikelihood_le_at_profileMLE {M : ℕ} (hM : 0 < M) {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosDef) {y : Fin M → ℝ} (hy : y ≠ 0) {σASq : ℝ} (hσ : 0 < σASq) :
    marginalLikelihood M B y σASq ≤ marginalLikelihood M B y (profileSigmaASqMLE B y) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hmle := profileSigmaASqMLE_pos hM hB hy
  have hlog := ProbabilityTheory.gaussianProfileLogLik_le_at_mle B
    (hB.inv.dotProduct_mulVec_pos hy) hσ
  rw [star_trivial, Fintype.card_fin, ← profileSigmaASqMLE_def B y,
    ← two_mul_log_marginalLikelihood_eq_gaussianProfileLogLik hB.det_pos y hσ,
    ← two_mul_log_marginalLikelihood_eq_gaussianProfileLogLik hB.det_pos y hmle] at hlog
  exact (Real.log_le_log_iff (marginalLikelihood_pos hB.det_pos y hσ)
    (marginalLikelihood_pos hB.det_pos y hmle)).mp (by linarith)

/-- Unique global maximization of `marginalLikelihood` over `σASq > 0`. -/
theorem marginalLikelihood_eq_at_profileMLE_iff {M : ℕ} (hM : 0 < M) {B : Matrix (Fin M) (Fin M) ℝ}
    (hB : B.PosDef) {y : Fin M → ℝ} (hy : y ≠ 0) {σASq : ℝ} (hσ : 0 < σASq) :
    marginalLikelihood M B y σASq = marginalLikelihood M B y (profileSigmaASqMLE B y) ↔
      σASq = profileSigmaASqMLE B y := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hmle := profileSigmaASqMLE_pos hM hB hy
  have hlog : ProbabilityTheory.gaussianProfileLogLik B (y ⬝ᵥ (B⁻¹ *ᵥ y)) σASq =
      ProbabilityTheory.gaussianProfileLogLik B (y ⬝ᵥ (B⁻¹ *ᵥ y))
        ((Fintype.card (Fin M) : ℝ)⁻¹ * (y ⬝ᵥ (B⁻¹ *ᵥ y))) := by
    rw [Fintype.card_fin, ← profileSigmaASqMLE_def B y,
      ← two_mul_log_marginalLikelihood_eq_gaussianProfileLogLik hB.det_pos y hσ,
      ← two_mul_log_marginalLikelihood_eq_gaussianProfileLogLik hB.det_pos y hmle, heq]
  have hres := (ProbabilityTheory.gaussianProfileLogLik_eq_at_mle_iff B
    (hB.inv.dotProduct_mulVec_pos hy) hσ).mp (by simpa only [star_trivial] using hlog)
  simpa only [Fintype.card_fin, star_trivial, ← profileSigmaASqMLE_def] using hres

/-- Global maximization of `normalizedDataLikelihood` over `σASq > 0`. -/
theorem normalizedDataLikelihood_le_at_profileMLE {M : ℕ} (hM : 0 < M)
    {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.PosDef) {y : Fin M → ℝ} (hy : y ≠ 0)
    {σASq : ℝ} (hσ : 0 < σASq) : normalizedDataLikelihood M B y σASq ≤
      normalizedDataLikelihood M B y (profileSigmaASqMLE B y) :=
  mul_le_mul_of_nonneg_left (marginalLikelihood_le_at_profileMLE hM hB hy hσ) (by positivity)

/-- Unique global maximization of `normalizedDataLikelihood` over `σASq > 0`. -/
theorem normalizedDataLikelihood_eq_at_profileMLE_iff {M : ℕ} (hM : 0 < M)
    {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.PosDef) {y : Fin M → ℝ} (hy : y ≠ 0)
    {σASq : ℝ} (hσ : 0 < σASq) : normalizedDataLikelihood M B y σASq =
      normalizedDataLikelihood M B y (profileSigmaASqMLE B y) ↔
      σASq = profileSigmaASqMLE B y := by
  have hpi : (2 * Real.pi) ^ (-(M : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [normalizedDataLikelihood_def, normalizedDataLikelihood_def, mul_right_inj' hpi]
  exact marginalLikelihood_eq_at_profileMLE_iff hM hB hy hσ

/-- Score derivative of `σASq ↦ marginalLikelihood M B y σASq` for `σASq > 0`. -/
theorem hasDerivAt_marginalLikelihood_sigmaASq (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) {σASq : ℝ} (hσ : 0 < σASq) :
    HasDerivAt (fun s ↦ marginalLikelihood M B y s)
      ((-(M : ℝ) / (2 * σASq) + (y ⬝ᵥ (B⁻¹ *ᵥ y)) / (2 * σASq ^ 2)) *
        marginalLikelihood M B y σASq) σASq := by
  let q := y ⬝ᵥ (B⁻¹ *ᵥ y)
  have hp : HasDerivAt (fun s : ℝ ↦ s ^ (-(M : ℝ) / 2))
      ((-(M : ℝ) / 2) * σASq ^ (-(M : ℝ) / 2 - 1)) σASq :=
    Real.hasDerivAt_rpow_const (Or.inl hσ.ne')
  have harg : HasDerivAt (fun s : ℝ ↦ -q / (2 * s)) (q / (2 * σASq ^ 2)) σASq := by
    have hfun : (fun s : ℝ ↦ (-q / 2) * s⁻¹) = fun s ↦ -q / (2 * s) := by ext s; ring
    exact hfun ▸ ((hasDerivAt_inv hσ.ne').const_mul (-q / 2)).congr_deriv (by ring)
  have hprod : HasDerivAt (fun s ↦ marginalLikelihood M B y s) _ σASq :=
    (hp.mul_const (B.det ^ (-(1 / 2 : ℝ)))).mul harg.exp
  refine hprod.congr_deriv ?_
  have hrpow : σASq ^ (-(M : ℝ) / 2 - 1) = σASq ^ (-(M : ℝ) / 2) * σASq⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hσ, Real.rpow_neg_one]
  rw [marginalLikelihood_def, hrpow]; simp only [q]; field_simp

/-- Vanishing score derivative of `marginalLikelihood` at `profileSigmaASqMLE B y`. -/
theorem hasDerivAt_marginalLikelihood_at_profileMLE {M : ℕ} (hM : 0 < M)
    (B : Matrix (Fin M) (Fin M) ℝ) {y : Fin M → ℝ} (hq : 0 < y ⬝ᵥ (B⁻¹ *ᵥ y)) :
    HasDerivAt (fun s ↦ marginalLikelihood M B y s) 0 (profileSigmaASqMLE B y) := by
  have hmle : 0 < profileSigmaASqMLE B y := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM)) hq
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  exact (hasDerivAt_marginalLikelihood_sigmaASq M B y hmle).congr_deriv
    (by rw [profileSigmaASqMLE_def]; field_simp; ring)

/-- Evaluation of `marginalLikelihood` at `profileSigmaASqMLE`. -/
theorem marginalLikelihood_at_profileMLE {M : ℕ} (hM : 0 < M) (B : Matrix (Fin M) (Fin M) ℝ)
    {y : Fin M → ℝ} (hq : 0 < y ⬝ᵥ (B⁻¹ *ᵥ y)) :
    marginalLikelihood M B y (profileSigmaASqMLE B y) =
      (profileSigmaASqMLE B y) ^ (-(M : ℝ) / 2) * B.det ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(M : ℝ) / 2) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [marginalLikelihood_def, profileSigmaASqMLE_def]; congr 2; field_simp

end LikelihoodAndMLE

/-! ### Posterior Coefficient Moments, Kernel Trick, and Kriging Equivalence -/

section KernelTrickAndKriging

/-- Dual kriging / emulator weight vector `χ = B⁻¹ y`. -/
noncomputable def dualWeights {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) :
    Fin M → ℝ := B⁻¹ *ᵥ y
/-- Definitional unfolding of `dualWeights`. -/
lemma dualWeights_def {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) :
    dualWeights B y = B⁻¹ *ᵥ y := rfl
/-- Coordinatewise evaluation of `dualWeights`. -/
@[simp, grind =] lemma dualWeights_apply {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (a : Fin M) : dualWeights B y a = (B⁻¹ *ᵥ y) a := rfl
/-- Zero-observation reduction for `dualWeights`. -/
@[simp, grind =] lemma dualWeights_zero {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) :
    dualWeights B 0 = 0 := by simp [dualWeights_def]

/-- Posterior emulator mean prediction `Y(θ) = χ ⬝ᵥ (a ↦ C_0(θ_a, θ))`. -/
noncomputable def emulatorMean {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  dualWeights B y ⬝ᵥ fun a ↦ gaussianKernel Λ (θtrain a) θ
/-- Definitional unfolding of `emulatorMean`. -/
lemma emulatorMean_def {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    emulatorMean θtrain Λ B y θ = dualWeights B y ⬝ᵥ fun a ↦ gaussianKernel Λ (θtrain a) θ := rfl
/-- Zero-observation reduction for `emulatorMean`. -/
@[simp, grind =] lemma emulatorMean_zero_obs {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    emulatorMean θtrain Λ B 0 θ = 0 := by simp [emulatorMean_def]

/-- Posterior coefficient variance `σ_Y,coef^2(θ) = σ_A^2 (1 - k(θ)ᵀ B⁻¹ k(θ))`. -/
noncomputable def emulatorCoeffVar {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (B : Matrix (Fin M) (Fin M) ℝ) (σASq : ℝ) (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  σASq * (1 - (fun a ↦ gaussianKernel Λ θ (θtrain a)) ⬝ᵥ
    (B⁻¹ *ᵥ fun b ↦ gaussianKernel Λ (θtrain b) θ))
/-- Definitional unfolding of `emulatorCoeffVar`. -/
lemma emulatorCoeffVar_def {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (B : Matrix (Fin M) (Fin M) ℝ) (σASq : ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    emulatorCoeffVar θtrain Λ B σASq θ =
      σASq * (1 - (fun a ↦ gaussianKernel Λ θ (θtrain a)) ⬝ᵥ
        (B⁻¹ *ᵥ fun b ↦ gaussianKernel Λ (θtrain b) θ)) := rfl
/-- Zero-scale reduction for `emulatorCoeffVar`. -/
@[simp, grind =] lemma emulatorCoeffVar_zero_scale {N M : ℕ}
    (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (B : Matrix (Fin M) (Fin M) ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) : emulatorCoeffVar θtrain Λ B 0 θ = 0 := by
  simp [emulatorCoeffVar_def]

/-- Equivalence between `emulatorMean` and `ProbabilityTheory.simpleKrigingMean`. -/
theorem emulatorMean_eq_simpleKrigingMean {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) {B : Matrix (Fin M) (Fin M) ℝ} (hB : B.IsSymm) (y : Fin M → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) : emulatorMean θtrain Λ B y θ =
      ProbabilityTheory.simpleKrigingMean B (fun a ↦ gaussianKernel Λ θ (θtrain a)) y 0 := by
  let v : Fin M → ℝ := fun a ↦ gaussianKernel Λ θ (θtrain a)
  have hv : (fun a ↦ gaussianKernel Λ (θtrain a) θ) = v := by
    ext a; simp [v, gaussianKernel_symm]
  have hdot : (B⁻¹ *ᵥ y) ⬝ᵥ v = y ⬝ᵥ (B⁻¹ *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.inv.eq,
      dotProduct_comm]
  rw [emulatorMean_def, dualWeights_def, hv, hdot, ProbabilityTheory.simpleKrigingMean_def]
  simp [v]

/-- Equivalence between `emulatorCoeffVar` and `ProbabilityTheory.simpleKrigingVar`. -/
theorem emulatorCoeffVar_eq_simpleKrigingVar {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (σASq : ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    emulatorCoeffVar θtrain Λ B σASq θ =
      ProbabilityTheory.simpleKrigingVar B (fun a ↦ gaussianKernel Λ θ (θtrain a)) σASq := by
  have hv : (fun b ↦ gaussianKernel Λ (θtrain b) θ) = fun a ↦ gaussianKernel Λ θ (θtrain a) := by
    ext a; simp [gaussianKernel_symm]
  rw [emulatorCoeffVar_def, ProbabilityTheory.simpleKrigingVar_def, hv]

private lemma fromBlocks_posSemidef_topLeft {M K : ℕ} {Δ : Matrix (Fin M) (Fin M) ℝ}
    (hΔ : Δ.PosSemidef) :
    (Matrix.fromBlocks Δ (0 : Matrix (Fin M) (Fin K) ℝ)
      (0 : Matrix (Fin K) (Fin M) ℝ) (0 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΔ.isHermitian.eq
  · simp only [star_trivial, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
    rw [show z ⬝ᵥ Sum.elim (Δ *ᵥ (z ∘ Sum.inl)) 0 = (z ∘ Sum.inl) ⬝ᵥ (Δ *ᵥ (z ∘ Sum.inl)) by
      simp [dotProduct, Fintype.sum_sum_type]]
    simpa using hΔ.dotProduct_mulVec_nonneg (z ∘ Sum.inl)

private lemma borderedBlock_eq_sum {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (Δ : Matrix (Fin M) (Fin M) ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    (Matrix.of fun i j : Fin M ⊕ Fin 1 ↦
        gaussianKernel Λ (Sum.elim θtrain (fun _ ↦ θ) i) (Sum.elim θtrain (fun _ ↦ θ) j)) +
        Matrix.fromBlocks Δ 0 0 0 =
      Matrix.fromBlocks (covMatrixB θtrain Λ Δ)
        (Matrix.of fun i (_ : Fin 1) ↦ gaussianKernel Λ θ (θtrain i))
        (Matrix.of fun (_ : Fin 1) j ↦ gaussianKernel Λ θ (θtrain j))
        (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [covMatrixB_apply, covMatrixC0_apply, gaussianKernel_symm]

/-- Nonnegativity of `emulatorCoeffVar`. -/
theorem emulatorCoeffVar_nonneg {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hB : (covMatrixB θtrain Λ Δ).PosDef) (hΔ : Δ.PosSemidef)
    {σASq : ℝ} (hσ : 0 ≤ σASq) (θ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ emulatorCoeffVar θtrain Λ (covMatrixB θtrain Λ Δ) σASq θ := by
  have hC0 := (gaussianKernel_posSemidef N Λ).submatrix (Sum.elim θtrain (fun _ : Fin 1 ↦ θ))
  have hblk := borderedBlock_eq_sum θtrain Λ Δ θ ▸ (hC0.add (fromBlocks_posSemidef_topLeft hΔ))
  rw [emulatorCoeffVar_eq_simpleKrigingVar, ProbabilityTheory.simpleKrigingVar_def]
  exact mul_nonneg hσ (ProbabilityTheory.schurComplement_nonneg_of_fromBlocks_posSemidef hB hblk)

/-- Strict positivity of `emulatorCoeffVar` away from training sites. -/
theorem emulatorCoeffVar_pos {N M : ℕ} {θtrain : Fin M → EuclideanSpace ℝ (Fin N)}
    (hθ : Function.Injective θtrain) {Λ : ℝ} (hΛ : Λ ≠ 0) {Δ : Matrix (Fin M) (Fin M) ℝ}
    (hΔ : Δ.PosSemidef) {σASq : ℝ} (hσ : 0 < σASq) {θ : EuclideanSpace ℝ (Fin N)}
    (hnew : θ ∉ Set.range θtrain) :
    0 < emulatorCoeffVar θtrain Λ (covMatrixB θtrain Λ Δ) σASq θ := by
  let x : Fin M ⊕ Fin 1 → EuclideanSpace ℝ (Fin N) := Sum.elim θtrain (fun _ ↦ θ)
  have hx : Function.Injective x := fun a b hab ↦ by
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (hθ hab)
    · exact False.elim (hnew ⟨a, by simpa [x] using hab⟩)
    · exact False.elim (hnew ⟨b, by simpa [x] using hab.symm⟩)
    · exact congrArg Sum.inr (Subsingleton.elim a b)
  have hpd := borderedBlock_eq_sum θtrain Λ Δ θ ▸
    (((gaussianKernel_isStrictlyPosDef N hΛ).posDef_submatrix hx).add_posSemidef
      (fromBlocks_posSemidef_topLeft hΔ))
  have h1eq : (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.one_apply]
  have hblk : (Matrix.fromBlocks (covMatrixB θtrain Λ Δ)
      (Matrix.replicateCol (Fin 1) fun i ↦ gaussianKernel Λ θ (θtrain i))
      (Matrix.replicateRow (Fin 1) fun j ↦ gaussianKernel Λ θ (θtrain j))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by rw [← h1eq]; exact hpd
  rw [emulatorCoeffVar_eq_simpleKrigingVar]
  exact ProbabilityTheory.simpleKrigingVar_pos_of_fromBlocks_posDef hblk hσ

/-- Posterior mean expansion coefficients `E(A) = Tᵀ B⁻¹ y`. -/
noncomputable def posteriorMeanCoeffs {M : ℕ} {ι : Type*}
    (T : Matrix (Fin M) ι ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) : ι → ℝ :=
  Tᵀ *ᵥ (B⁻¹ *ᵥ y)

/-- Definitional unfolding of `posteriorMeanCoeffs`. -/
lemma posteriorMeanCoeffs_def {M : ℕ} {ι : Type*}
    (T : Matrix (Fin M) ι ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) :
    posteriorMeanCoeffs T B y = Tᵀ *ᵥ (B⁻¹ *ᵥ y) := rfl

/-- Coordinatewise evaluation of `posteriorMeanCoeffs`. -/
@[simp, grind =] lemma posteriorMeanCoeffs_apply {M : ℕ} {ι : Type*}
    (T : Matrix (Fin M) ι ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (i : ι) :
    posteriorMeanCoeffs T B y i = (Tᵀ *ᵥ (B⁻¹ *ᵥ y)) i := rfl

/-- Posterior coefficient covariance matrix `Cov(A) = σ_A^2 (I - Tᵀ B⁻¹ T)`. -/
noncomputable def posteriorCovCoeffs {M : ℕ} {ι : Type*} [DecidableEq ι]
    (T : Matrix (Fin M) ι ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (σASq : ℝ) : Matrix ι ι ℝ :=
  σASq • (1 - Tᵀ * B⁻¹ * T)

/-- Definitional unfolding of `posteriorCovCoeffs`. -/
lemma posteriorCovCoeffs_def {M : ℕ} {ι : Type*} [DecidableEq ι]
    (T : Matrix (Fin M) ι ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (σASq : ℝ) :
    posteriorCovCoeffs T B σASq = σASq • (1 - Tᵀ * B⁻¹ * T) := rfl

/-- Entrywise evaluation of `posteriorCovCoeffs`. -/
@[simp, grind =] lemma posteriorCovCoeffs_apply {M : ℕ} {ι : Type*} [DecidableEq ι]
    (T : Matrix (Fin M) ι ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (σASq : ℝ) (i j : ι) :
    posteriorCovCoeffs T B σASq i j = σASq * ((1 : Matrix ι ι ℝ) i j - (Tᵀ * B⁻¹ * T) i j) := by
  simp [posteriorCovCoeffs_def]

/-- Finite-rank kernel trick for the mean predictor. -/
theorem posteriorMeanCoeffs_dotProduct {M : ℕ} {ι : Type*} [Fintype ι]
    (T : Matrix (Fin M) ι ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (φ : ι → ℝ) :
    posteriorMeanCoeffs T B y ⬝ᵥ φ = (B⁻¹ *ᵥ y) ⬝ᵥ (T *ᵥ φ) := by
  rw [posteriorMeanCoeffs_def, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]

/-- Finite-rank kernel trick for the predictive variance. -/
theorem posteriorCovCoeffs_quadForm {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix (Fin M) ι ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (σASq : ℝ) (φ : ι → ℝ) :
    φ ⬝ᵥ (posteriorCovCoeffs T B σASq *ᵥ φ) =
      σASq * (φ ⬝ᵥ φ - (T *ᵥ φ) ⬝ᵥ (B⁻¹ *ᵥ (T *ᵥ φ))) := by
  rw [posteriorCovCoeffs_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

/-- Infinite-series kernel trick for the emulator mean (`eq:exactmoments`, `eq:exactydely2`). -/
theorem tsum_posteriorMean_eq_emulatorMean {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    {Λ : ℝ} (hΛ : Λ ≠ 0) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) :
    ∑' n : Fin N → ℕ, (∑ a : Fin M, dualWeights B y a * mathcalT N Λ n (θtrain a)) *
        mathcalT N Λ n θ = emulatorMean θtrain Λ B y θ := by
  have hs (a : Fin M) : Summable (fun n : Fin N → ℕ ↦
      dualWeights B y a * (mathcalT N Λ n (θtrain a) * mathcalT N Λ n θ)) :=
    (summable_mathcalT_mul N Λ (θtrain a) θ).mul_left _
  have hsum : (fun n : Fin N → ℕ ↦ (∑ a : Fin M, dualWeights B y a *
        mathcalT N Λ n (θtrain a)) * mathcalT N Λ n θ) = fun n ↦ ∑ a : Fin M,
      dualWeights B y a * (mathcalT N Λ n (θtrain a) * mathcalT N Λ n θ) := by
    ext n; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum, Summable.tsum_finsetSum (fun a _ ↦ hs a), emulatorMean_def, dotProduct]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [tsum_mul_left, tsum_mathcalT_mul N hΛ (θtrain a) θ]

/-- Infinite-series kernel trick for the coefficient variance (`eq:exactmoments`,
`eq:exactydely2`). -/
theorem tsum_posteriorCov_eq_emulatorCoeffVar {N M : ℕ}
    (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) {Λ : ℝ} (hΛ : Λ ≠ 0)
    (B : Matrix (Fin M) (Fin M) ℝ) (σASq : ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    σASq * ((∑' n : Fin N → ℕ, mathcalT N Λ n θ ^ 2) -
        ∑' m : Fin N → ℕ, ∑' n : Fin N → ℕ, (∑ a : Fin M, ∑ b : Fin M,
          mathcalT N Λ m (θtrain a) * B⁻¹ a b * mathcalT N Λ n (θtrain b)) *
            mathcalT N Λ m θ * mathcalT N Λ n θ) =
      emulatorCoeffVar θtrain Λ B σASq θ := by
  have hs_n (a b : Fin M) (m : Fin N → ℕ) : Summable (fun n : Fin N → ℕ ↦
      (mathcalT N Λ m (θtrain a) * mathcalT N Λ m θ * B⁻¹ a b) *
        (mathcalT N Λ n (θtrain b) * mathcalT N Λ n θ)) :=
    (summable_mathcalT_mul N Λ (θtrain b) θ).mul_left _
  have hinner (m : Fin N → ℕ) : (∑' n : Fin N → ℕ, (∑ a : Fin M, ∑ b : Fin M,
        mathcalT N Λ m (θtrain a) * B⁻¹ a b * mathcalT N Λ n (θtrain b)) *
          mathcalT N Λ m θ * mathcalT N Λ n θ) =
      ∑ a : Fin M, ∑ b : Fin M, (mathcalT N Λ m (θtrain a) * mathcalT N Λ m θ) *
          (B⁻¹ a b * gaussianKernel Λ (θtrain b) θ) := by
    have hrew : (fun n : Fin N → ℕ ↦ (∑ a : Fin M, ∑ b : Fin M, mathcalT N Λ m (θtrain a) *
          B⁻¹ a b * mathcalT N Λ n (θtrain b)) * mathcalT N Λ m θ *
          mathcalT N Λ n θ) = fun n ↦ ∑ a : Fin M, ∑ b : Fin M,
          (mathcalT N Λ m (θtrain a) * mathcalT N Λ m θ * B⁻¹ a b) *
            (mathcalT N Λ n (θtrain b) * mathcalT N Λ n θ) := by
      ext n; simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrew, Summable.tsum_finsetSum (fun a _ ↦ summable_sum fun b _ ↦ hs_n a b m)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Summable.tsum_finsetSum (fun b _ ↦ hs_n a b m)]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [tsum_mul_left, tsum_mathcalT_mul N hΛ (θtrain b) θ]; ring
  simp_rw [hinner]
  have hs_m (a b : Fin M) : Summable (fun m : Fin N → ℕ ↦
      (mathcalT N Λ m (θtrain a) * mathcalT N Λ m θ) *
        (B⁻¹ a b * gaussianKernel Λ (θtrain b) θ)) :=
    (summable_mathcalT_mul N Λ (θtrain a) θ).mul_right _
  rw [Summable.tsum_finsetSum (fun a _ ↦ summable_sum fun b _ ↦ hs_m a b)]
  have hsum_ab : (∑ a : Fin M, ∑' m : Fin N → ℕ, ∑ b : Fin M,
      (mathcalT N Λ m (θtrain a) * mathcalT N Λ m θ) *
        (B⁻¹ a b * gaussianKernel Λ (θtrain b) θ)) =
      (fun a ↦ gaussianKernel Λ θ (θtrain a)) ⬝ᵥ
        (B⁻¹ *ᵥ fun b ↦ gaussianKernel Λ (θtrain b) θ) := by
    simp only [dotProduct, Matrix.mulVec]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Summable.tsum_finsetSum (fun b _ ↦ hs_m a b), Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [tsum_mul_right, tsum_mathcalT_mul N hΛ (θtrain a) θ, gaussianKernel_symm]
  have hsq : (∑' n : Fin N → ℕ, mathcalT N Λ n θ ^ 2) = 1 := by
    simpa [sq] using tsum_mathcalT_mul N hΛ θ θ
  rw [hsum_ab, hsq, emulatorCoeffVar_def]

end KernelTrickAndKriging

/-! ### Hyperparameter Calculus, Hessian `W⁻¹`, and Total Emulator Uncertainty -/

section HyperparameterCalculus

/-- Scaled first `Λ`-derivative matrix `B'_{ab} = ‖θ_a - θ_b‖^2 C_{0,ab}`. -/
noncomputable def covMatrixBDeriv {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ ‖θ a - θ b‖ ^ 2 * gaussianKernel Λ (θ a) (θ b)

/-- Definitional unfolding of `covMatrixBDeriv`. -/
lemma covMatrixBDeriv_def {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    covMatrixBDeriv θ Λ = Matrix.of fun a b ↦ ‖θ a - θ b‖ ^ 2 * gaussianKernel Λ (θ a) (θ b) := rfl

/-- Entrywise evaluation of `covMatrixBDeriv`. -/
@[simp, grind =] lemma covMatrixBDeriv_apply {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) (a b : Fin M) :
    covMatrixBDeriv θ Λ a b = ‖θ a - θ b‖ ^ 2 * gaussianKernel Λ (θ a) (θ b) := rfl

/-- Diagonal entries of `covMatrixBDeriv` vanish. -/
@[grind =] lemma covMatrixBDeriv_diag {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) (a : Fin M) : covMatrixBDeriv θ Λ a a = 0 := by simp [covMatrixBDeriv_apply]

/-- Symmetry of `covMatrixBDeriv`. -/
theorem isSymm_covMatrixBDeriv {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    (covMatrixBDeriv θ Λ).IsSymm := by
  ext a b; simp [covMatrixBDeriv_apply, norm_sub_rev, gaussianKernel_symm]

/-- Scaled second-derivative matrix `B''_{ab} = ‖θ_a - θ_b‖^4 C_{0,ab}`. -/
noncomputable def covMatrixBSecondDeriv {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ ‖θ a - θ b‖ ^ 4 * gaussianKernel Λ (θ a) (θ b)

/-- Definitional unfolding of `covMatrixBSecondDeriv`. -/
lemma covMatrixBSecondDeriv_def {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    covMatrixBSecondDeriv θ Λ =
      Matrix.of fun a b ↦ ‖θ a - θ b‖ ^ 4 * gaussianKernel Λ (θ a) (θ b) := rfl

/-- Entrywise evaluation of `covMatrixBSecondDeriv`. -/
@[simp, grind =] lemma covMatrixBSecondDeriv_apply {N M : ℕ}
    (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) (a b : Fin M) :
    covMatrixBSecondDeriv θ Λ a b = ‖θ a - θ b‖ ^ 4 * gaussianKernel Λ (θ a) (θ b) := rfl

/-- Symmetry of `covMatrixBSecondDeriv`. -/
theorem isSymm_covMatrixBSecondDeriv {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) :
    (covMatrixBSecondDeriv θ Λ).IsSymm := by
  ext a b; simp [covMatrixBSecondDeriv_apply, norm_sub_rev, gaussianKernel_symm]

/-- For diagonal `Δ`, `‖θ_a - θ_b‖^2 B_{ab}` agrees entrywise with `covMatrixBDeriv θ Λ a b`. -/
theorem covMatrixBDeriv_eq_sq_dist_mul_covMatrixB_of_diag {N M : ℕ}
    (θ : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ) {Δ : Matrix (Fin M) (Fin M) ℝ}
    (hdiag : ∀ a b, a ≠ b → Δ a b = 0) (a b : Fin M) :
    covMatrixBDeriv θ Λ a b = ‖θ a - θ b‖ ^ 2 * covMatrixB θ Λ Δ a b := by
  by_cases hab : a = b <;>
    simp [covMatrixBDeriv_apply, covMatrixB_apply, covMatrixC0_apply, hab, hdiag]

private lemma hasDerivAt_rbf_scalar (c : ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-c / (2 * t ^ 2)))
      ((Λ ^ 3)⁻¹ * (c * Real.exp (-c / (2 * Λ ^ 2)))) Λ := by
  have hfun : (fun t : ℝ ↦ (-c / 2) * (t ^ 2)⁻¹) = fun t ↦ -c / (2 * t ^ 2) := by ext t; ring
  have harg : HasDerivAt (fun t : ℝ ↦ -c / (2 * t ^ 2)) ((Λ ^ 3)⁻¹ * c) Λ :=
    hfun ▸ (((hasDerivAt_pow 2 Λ).inv (pow_ne_zero 2 hΛ)).const_mul (-c / 2)).congr_deriv
      (by field_simp; ring)
  exact harg.exp.congr_deriv (by ring)

private lemma hasDerivAt_matrix_of_entries {ι κ : Type*} [Finite κ] (A : ℝ → Matrix ι κ ℝ)
    (A' : Matrix ι κ ℝ) (t₀ : ℝ) (h : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) t₀) :
    HasDerivAt A A' t₀ := by
  let _ := Fintype.ofFinite κ
  have hpi : HasDerivAt (fun t i j ↦ A t i j) (fun i j ↦ A' i j) t₀ :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j
  change HasDerivAt (fun t i j ↦ A t i j) (fun i j ↦ A' i j) t₀; exact hpi

private lemma hasDerivAt_dotProduct {ι : Type*} [Fintype ι] {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ}
    {t₀ : ℝ} (hu : ∀ i, HasDerivAt (fun t ↦ u t i) (u' i) t₀)
    (hv : ∀ i, HasDerivAt (fun t ↦ v t i) (v' i) t₀) :
    HasDerivAt (fun t ↦ u t ⬝ᵥ v t) (u' ⬝ᵥ v t₀ + u t₀ ⬝ᵥ v') t₀ := by
  have hsum : HasDerivAt (fun t ↦ ∑ i, u t i * v t i)
      (∑ i, (u' i * v t₀ i + u t₀ i * v' i)) t₀ := by
    convert HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (hu i).mul (hv i) using 1
    ext t; simp [Finset.sum_apply]
  exact hsum.congr_deriv (by simp [dotProduct, Finset.sum_add_distrib])

private lemma hasDerivAt_mulVec_const {ι κ : Type*} [Fintype κ] {A : ℝ → Matrix ι κ ℝ}
    {A' : Matrix ι κ ℝ} {t₀ : ℝ} (hA : HasDerivAt A A' t₀) (v : κ → ℝ) :
    HasDerivAt (fun t ↦ A t *ᵥ v) (A' *ᵥ v) t₀ := by
  change HasDerivAt (fun t i j ↦ A t i j) (fun i j ↦ A' i j) t₀ at hA
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hsum := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j)).mul_const (v j)
  convert hsum using 1 <;> [ext t; skip] <;> simp [Matrix.mulVec, dotProduct]

private lemma hasDerivAt_quadForm {ι : Type*} [Fintype ι] {A : ℝ → Matrix ι ι ℝ}
    {A' : Matrix ι ι ℝ} {t₀ : ℝ} (hA : HasDerivAt A A' t₀) (y : ι → ℝ) :
    HasDerivAt (fun t ↦ y ⬝ᵥ (A t *ᵥ y)) (y ⬝ᵥ (A' *ᵥ y)) t₀ := by
  have hv := hasDerivAt_mulVec_const hA y
  simpa using hasDerivAt_dotProduct (fun a ↦ hasDerivAt_const t₀ (y a))
    (fun a ↦ hasDerivAt_pi.mp hv a)

/-- Exact derivative of `t ↦ covMatrixB θ t Δ` with respect to `Λ ≠ 0`. -/
theorem hasDerivAt_covMatrixB {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) {Λ : ℝ}
    (hΛ : Λ ≠ 0) (Δ : Matrix (Fin M) (Fin M) ℝ) :
    HasDerivAt (fun t ↦ covMatrixB θ t Δ) ((Λ ^ 3)⁻¹ • covMatrixBDeriv θ Λ) Λ :=
  hasDerivAt_matrix_of_entries (fun t ↦ covMatrixB θ t Δ) ((Λ ^ 3)⁻¹ • covMatrixBDeriv θ Λ) Λ
    fun a b ↦ by
      simpa only [covMatrixB_apply, covMatrixC0_apply, gaussianKernel_def, Matrix.smul_apply,
        smul_eq_mul, covMatrixBDeriv_apply] using
        (hasDerivAt_rbf_scalar (‖θ a - θ b‖ ^ 2) hΛ).add_const (Δ a b)

/-- Exact derivative of `t ↦ covMatrixBDeriv θ t` with respect to `Λ ≠ 0`. -/
theorem hasDerivAt_covMatrixBDeriv {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) {Λ : ℝ}
    (hΛ : Λ ≠ 0) :
    HasDerivAt (fun t ↦ covMatrixBDeriv θ t) ((Λ ^ 3)⁻¹ • covMatrixBSecondDeriv θ Λ) Λ :=
  hasDerivAt_matrix_of_entries (fun t ↦ covMatrixBDeriv θ t)
    ((Λ ^ 3)⁻¹ • covMatrixBSecondDeriv θ Λ) Λ fun a b ↦ by
      simpa only [covMatrixBDeriv_apply, gaussianKernel_def] using
        ((hasDerivAt_rbf_scalar (‖θ a - θ b‖ ^ 2) hΛ).const_mul (‖θ a - θ b‖ ^ 2)).congr_deriv
          (by simp only [Matrix.smul_apply, smul_eq_mul, covMatrixBSecondDeriv_apply,
            gaussianKernel_def]; ring)

section MatrixInvDeriv

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hdet : (A t₀).det ≠ 0) :
    HasDerivAt (fun t ↦ (A t)⁻¹) (-(A t₀)⁻¹ * A' * (A t₀)⁻¹) t₀ := by
  have hu : IsUnit (A t₀) := (Matrix.isUnit_iff_isUnit_det (A t₀)).mpr hdet.isUnit
  have hcomp := (hasFDerivAt_ringInverse hu.unit).comp_hasDerivAt t₀ hA
  have heq : (fun t ↦ Ring.inverse (A t)) = fun t ↦ (A t)⁻¹ :=
    funext fun t ↦ (Matrix.nonsing_inv_eq_ringInverse (A t)).symm
  have hcoe : (↑hu.unit⁻¹ : Matrix ι ι ℝ) = (A t₀)⁻¹ := by
    rw [← Ring.inverse_unit hu.unit, hu.unit_spec, ← Matrix.nonsing_inv_eq_ringInverse]
  rw [Function.comp_def, heq] at hcomp; refine hcomp.congr_deriv ?_
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hcoe]; noncomm_ring

/-- Derivative of `(covMatrixB θ t Δ)⁻¹` at `Λ ≠ 0` where `(covMatrixB θ Λ Δ).det ≠ 0`. -/
theorem hasDerivAt_inv_covMatrixB {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) {Λ : ℝ}
    (hΛ : Λ ≠ 0) (Δ : Matrix (Fin M) (Fin M) ℝ) (hdet : (covMatrixB θ Λ Δ).det ≠ 0) :
    HasDerivAt (fun t ↦ (covMatrixB θ t Δ)⁻¹)
      (-(Λ ^ 3)⁻¹ • ((covMatrixB θ Λ Δ)⁻¹ * covMatrixBDeriv θ Λ * (covMatrixB θ Λ Δ)⁻¹)) Λ :=
  (hasDerivAt_matrix_inv (hasDerivAt_covMatrixB θ hΛ Δ) hdet).congr_deriv (by simp [smul_neg])

/-- Second derivative of `(covMatrixB θ t Δ)⁻¹` with respect to `Λ`. -/
theorem hasDerivAt_deriv_inv_covMatrixB {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) {Λ : ℝ}
    (hΛ : Λ ≠ 0) (Δ : Matrix (Fin M) (Fin M) ℝ) (hdet : (covMatrixB θ Λ Δ).det ≠ 0) :
    HasDerivAt (fun t ↦ -(t ^ 3)⁻¹ •
        ((covMatrixB θ t Δ)⁻¹ * covMatrixBDeriv θ t * (covMatrixB θ t Δ)⁻¹))
      ((3 / Λ ^ 4) • ((covMatrixB θ Λ Δ)⁻¹ * covMatrixBDeriv θ Λ * (covMatrixB θ Λ Δ)⁻¹) +
        (Λ ^ 6)⁻¹ • (2 • ((covMatrixB θ Λ Δ)⁻¹ * covMatrixBDeriv θ Λ * (covMatrixB θ Λ Δ)⁻¹ *
          covMatrixBDeriv θ Λ * (covMatrixB θ Λ Δ)⁻¹) -
          (covMatrixB θ Λ Δ)⁻¹ * covMatrixBSecondDeriv θ Λ * (covMatrixB θ Λ Δ)⁻¹)) Λ := by
  have hpow3 : HasDerivAt (fun t : ℝ ↦ -(t ^ 3)⁻¹) (3 / Λ ^ 4) Λ :=
    (((hasDerivAt_pow 3 Λ).inv (pow_ne_zero 3 hΛ)).neg).congr_deriv (by field_simp; ring)
  have hsmul := hpow3.smul (((hasDerivAt_inv_covMatrixB θ hΛ Δ hdet).mul
    (hasDerivAt_covMatrixBDeriv θ hΛ)).mul (hasDerivAt_inv_covMatrixB θ hΛ Δ hdet))
  refine hsmul.congr_deriv ?_
  have hneg : -(Λ ^ 3)⁻¹ * -(Λ ^ 3)⁻¹ = (Λ ^ 6)⁻¹ := by field_simp
  have hpos : -(Λ ^ 3)⁻¹ * (Λ ^ 3)⁻¹ = -(Λ ^ 6)⁻¹ := by field_simp
  simp only [Pi.mul_apply, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub,
    smul_smul, hneg, hpos, Matrix.mul_assoc]; module

/-- First derivative of `t ↦ Real.log (covMatrixB θ t Δ).det` at `Λ ≠ 0`. -/
theorem hasDerivAt_log_det_covMatrixB {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N)) {Λ : ℝ}
    (hΛ : Λ ≠ 0) (Δ : Matrix (Fin M) (Fin M) ℝ) (hdet : (covMatrixB θ Λ Δ).det ≠ 0) :
    HasDerivAt (fun t ↦ Real.log (covMatrixB θ t Δ).det)
      ((Λ ^ 3)⁻¹ * ((covMatrixB θ Λ Δ)⁻¹ * covMatrixBDeriv θ Λ).trace) Λ := by
  have h := (Matrix.hasFDerivAt_log_det_of_det_ne_zero hdet).comp_hasDerivAt Λ
    (hasDerivAt_covMatrixB θ hΛ Δ)
  change HasDerivAt _ (((covMatrixB θ Λ Δ)⁻¹ * ((Λ ^ 3)⁻¹ • covMatrixBDeriv θ Λ)).trace) Λ at h
  exact h.congr_deriv (by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

/-- Second derivative of `t ↦ Real.log (covMatrixB θ t Δ).det`. -/
theorem hasDerivAt_deriv_log_det_covMatrixB {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    {Λ : ℝ} (hΛ : Λ ≠ 0) (Δ : Matrix (Fin M) (Fin M) ℝ) (hdet : (covMatrixB θ Λ Δ).det ≠ 0) :
    HasDerivAt (fun t ↦ (t ^ 3)⁻¹ * ((covMatrixB θ t Δ)⁻¹ * covMatrixBDeriv θ t).trace)
      (-(3 / Λ ^ 4) * ((covMatrixB θ Λ Δ)⁻¹ * covMatrixBDeriv θ Λ).trace +
        (Λ ^ 6)⁻¹ * (((covMatrixB θ Λ Δ)⁻¹ * covMatrixBSecondDeriv θ Λ).trace -
          ((covMatrixB θ Λ Δ)⁻¹ * covMatrixBDeriv θ Λ * (covMatrixB θ Λ Δ)⁻¹ *
            covMatrixBDeriv θ Λ).trace)) Λ := by
  have hpow3 : HasDerivAt (fun t : ℝ ↦ (t ^ 3)⁻¹) (-(3 / Λ ^ 4)) Λ :=
    ((hasDerivAt_pow 3 Λ).inv (pow_ne_zero 3 hΛ)).congr_deriv (by field_simp; ring)
  let trCLM : Matrix (Fin M) (Fin M) ℝ →L[ℝ] ℝ :=
    ⟨Matrix.traceLinearMap (Fin M) ℝ ℝ, continuous_id.matrix_trace⟩
  have hfull : HasDerivAt (fun t ↦ (t ^ 3)⁻¹ * ((covMatrixB θ t Δ)⁻¹ * covMatrixBDeriv θ t).trace)
      (-(3 / Λ ^ 4) * ((covMatrixB θ Λ Δ)⁻¹ * covMatrixBDeriv θ Λ).trace +
        (Λ ^ 3)⁻¹ * ((-(Λ ^ 3)⁻¹ • ((covMatrixB θ Λ Δ)⁻¹ * covMatrixBDeriv θ Λ *
          (covMatrixB θ Λ Δ)⁻¹)) * covMatrixBDeriv θ Λ +
          (covMatrixB θ Λ Δ)⁻¹ * ((Λ ^ 3)⁻¹ • covMatrixBSecondDeriv θ Λ)).trace) Λ :=
    hpow3.mul (trCLM.hasFDerivAt.comp_hasDerivAt Λ
      ((hasDerivAt_inv_covMatrixB θ hΛ Δ hdet).mul (hasDerivAt_covMatrixBDeriv θ hΛ)))
  refine hfull.congr_deriv ?_
  have h6 : (Λ ^ 3)⁻¹ * (Λ ^ 3)⁻¹ = (Λ ^ 6)⁻¹ := by field_simp
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    neg_mul]; rw [← h6]; ring

end MatrixInvDeriv

/-- Explicit formula for `∂_Λ Y(θ)` given matrices `B` and `B'`. -/
noncomputable def dEmulatorMeanDLambda {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) (B B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (Λ ^ 3)⁻¹ * ((fun a ↦ ‖θ - θtrain a‖ ^ 2 * gaussianKernel Λ θ (θtrain a)) ⬝ᵥ (B⁻¹ *ᵥ y) -
    (fun a ↦ gaussianKernel Λ θ (θtrain a)) ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y))

/-- Definitional unfolding of `dEmulatorMeanDLambda`. -/
lemma dEmulatorMeanDLambda_def {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (B B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    dEmulatorMeanDLambda θtrain Λ B B' y θ = (Λ ^ 3)⁻¹ *
      ((fun a ↦ ‖θ - θtrain a‖ ^ 2 * gaussianKernel Λ θ (θtrain a)) ⬝ᵥ (B⁻¹ *ᵥ y) -
        (fun a ↦ gaussianKernel Λ θ (θtrain a)) ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y)) := rfl

/-- Derivative of `emulatorMean` with respect to `Λ` equals `dEmulatorMeanDLambda`. -/
theorem hasDerivAt_emulatorMean_lambda {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    {Λ : ℝ} (hΛ : Λ ≠ 0) (Δ : Matrix (Fin M) (Fin M) ℝ)
    (hdet : (covMatrixB θtrain Λ Δ).det ≠ 0) (y : Fin M → ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun t ↦ emulatorMean θtrain t (covMatrixB θtrain t Δ) y θ)
      (dEmulatorMeanDLambda θtrain Λ (covMatrixB θtrain Λ Δ) (covMatrixBDeriv θtrain Λ) y θ)
      Λ := by
  let B := fun t ↦ covMatrixB θtrain t Δ
  let c : ℝ → Fin M → ℝ := fun t a ↦ gaussianKernel t (θtrain a) θ
  let c' : Fin M → ℝ := fun a ↦
    (Λ ^ 3)⁻¹ * (‖θ - θtrain a‖ ^ 2 * gaussianKernel Λ θ (θtrain a))
  have hc : ∀ a, HasDerivAt (fun t ↦ c t a) (c' a) Λ := fun a ↦ by
    simpa only [c, c', gaussianKernel_def, norm_sub_rev] using
      hasDerivAt_rbf_scalar (‖θtrain a - θ‖ ^ 2) hΛ
  have hw := hasDerivAt_mulVec_const (hasDerivAt_inv_covMatrixB θtrain hΛ Δ hdet) y
  have hdot : HasDerivAt (fun t ↦ (B t)⁻¹ *ᵥ y ⬝ᵥ c t) _ Λ :=
    hasDerivAt_dotProduct (fun a ↦ hasDerivAt_pi.mp hw a) hc
  refine hdot.congr_deriv ?_
  have hc_rev : c Λ = fun a ↦ gaussianKernel Λ θ (θtrain a) := by
    ext a; simp [c, gaussianKernel_symm]
  have hc'_dot : ((B Λ)⁻¹ *ᵥ y) ⬝ᵥ c' = (Λ ^ 3)⁻¹ * ((fun a ↦ ‖θ - θtrain a‖ ^ 2 *
      gaussianKernel Λ θ (θtrain a)) ⬝ᵥ ((B Λ)⁻¹ *ᵥ y)) := by
    rw [dotProduct_comm]; simp [c', dotProduct, Finset.mul_sum, mul_assoc]
  rw [dEmulatorMeanDLambda_def, Matrix.smul_mulVec, neg_smul, neg_dotProduct, smul_dotProduct,
    smul_eq_mul, hc_rev, hc'_dot,
    dotProduct_comm (((B Λ)⁻¹ * covMatrixBDeriv θtrain Λ * (B Λ)⁻¹) *ᵥ y)]; ring

/-- Vanishing `σ_A`-derivative of `emulatorMean`. -/
theorem hasDerivAt_emulatorMean_sigmaA {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (θ : EuclideanSpace ℝ (Fin N))
    (σA : ℝ) : HasDerivAt (fun _ : ℝ ↦ emulatorMean θtrain Λ B y θ) 0 σA := hasDerivAt_const σA _

/-- Log marginal likelihood `ln Z(σ_A, Λ) = -M ln σ_A - (1/2) ln |B| - yᵀ B⁻¹ y / (2 σ_A^2)`. -/
noncomputable def logMarginalLikelihood (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σA : ℝ) : ℝ :=
  -(M : ℝ) * Real.log σA - (1 / 2 : ℝ) * Real.log B.det - (y ⬝ᵥ (B⁻¹ *ᵥ y)) / (2 * σA ^ 2)
/-- Definitional unfolding of `logMarginalLikelihood`. -/
lemma logMarginalLikelihood_def (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σA : ℝ) : logMarginalLikelihood M B y σA =
      -(M : ℝ) * Real.log σA - (1 / 2 : ℝ) * Real.log B.det -
        (y ⬝ᵥ (B⁻¹ *ᵥ y)) / (2 * σA ^ 2) := rfl
/-- Identification `Real.log (marginalLikelihood M B y (σA ^ 2)) = logMarginalLikelihood M B y σA`.
-/
theorem log_marginalLikelihood_sq_eq {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ} (hdet : 0 < B.det)
    (y : Fin M → ℝ) {σA : ℝ} (hσA : 0 < σA) :
    Real.log (marginalLikelihood M B y (σA ^ 2)) = logMarginalLikelihood M B y σA := by
  have hp1 : 0 < σA ^ (-(M : ℝ)) := Real.rpow_pos_of_pos hσA _
  have hp2 : 0 < B.det ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hdet _
  rw [marginalLikelihood_sq_eq M B y hσA, Real.log_mul (mul_pos hp1 hp2).ne' (Real.exp_ne_zero _),
    Real.log_mul hp1.ne' hp2.ne', Real.log_rpow hσA, Real.log_rpow hdet, Real.log_exp,
    logMarginalLikelihood_def]; ring

/-- First `σ_A`-partial derivative of `logMarginalLikelihood`. -/
noncomputable def dLogZDSigmaA {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (σA : ℝ) :
    ℝ := -(M : ℝ) / σA + (y ⬝ᵥ (B⁻¹ *ᵥ y)) / σA ^ 3
/-- Definitional unfolding of `dLogZDSigmaA`. -/
lemma dLogZDSigmaA_def {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (σA : ℝ) :
    dLogZDSigmaA B y σA = -(M : ℝ) / σA + (y ⬝ᵥ (B⁻¹ *ᵥ y)) / σA ^ 3 := rfl
/-- First `Λ`-partial derivative of `logMarginalLikelihood`. -/
noncomputable def dLogZDLambda {M : ℕ} (B B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σA Λ : ℝ) : ℝ := -(1 / 2 : ℝ) * ((Λ ^ 3)⁻¹ * (B⁻¹ * B').trace) +
  (2 * σA ^ 2 * Λ ^ 3)⁻¹ * (y ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y))
/-- Definitional unfolding of `dLogZDLambda`. -/
lemma dLogZDLambda_def {M : ℕ} (B B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (σA Λ : ℝ) :
    dLogZDLambda B B' y σA Λ = -(1 / 2 : ℝ) * ((Λ ^ 3)⁻¹ * (B⁻¹ * B').trace) +
      (2 * σA ^ 2 * Λ ^ 3)⁻¹ * (y ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y)) := rfl

/-- Negated Hessian entry `W⁻¹_{σ_A σ_A} = -∂²_{σ_A σ_A} ln Z`. -/
noncomputable def negHessianSigmaSigma (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σA : ℝ) : ℝ := -(M : ℝ) / σA ^ 2 + 3 * (y ⬝ᵥ (B⁻¹ *ᵥ y)) / σA ^ 4
/-- Definitional unfolding of `negHessianSigmaSigma`. -/
lemma negHessianSigmaSigma_def (M : ℕ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (σA : ℝ) :
    negHessianSigmaSigma M B y σA = -(M : ℝ) / σA ^ 2 + 3 * (y ⬝ᵥ (B⁻¹ *ᵥ y)) / σA ^ 4 := rfl
/-- At the profile MLE `σ_A^2 = M⁻¹ yᵀ B⁻¹ y`, `negHessianSigmaSigma` equals `2 M / σ_A^2`. -/
theorem negHessianSigmaSigma_at_profileMLE {M : ℕ} (hM : 0 < M) (B : Matrix (Fin M) (Fin M) ℝ)
    {y : Fin M → ℝ} {σA : ℝ} (hσA : σA ≠ 0) (hmle : σA ^ 2 = profileSigmaASqMLE B y) :
    negHessianSigmaSigma M B y σA = 2 * (M : ℝ) / σA ^ 2 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq : y ⬝ᵥ (B⁻¹ *ᵥ y) = (M : ℝ) * σA ^ 2 := by rw [hmle, profileSigmaASqMLE_def]; field_simp
  rw [negHessianSigmaSigma_def, hq]; field_simp; ring

/-- Negated mixed Hessian entry `W⁻¹_{σ_A Λ} = -∂²_{σ_A Λ} ln Z`. -/
noncomputable def negHessianSigmaLambda {M : ℕ} (B B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σA Λ : ℝ) : ℝ := (Λ ^ 3 * σA ^ 3)⁻¹ * (y ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y))
/-- Definitional unfolding of `negHessianSigmaLambda`. -/
lemma negHessianSigmaLambda_def {M : ℕ} (B B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σA Λ : ℝ) : negHessianSigmaLambda B B' y σA Λ =
      (Λ ^ 3 * σA ^ 3)⁻¹ * (y ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y)) := rfl

/-- Negated Hessian entry `W⁻¹_{Λ Λ} = -∂²_{Λ Λ} ln Z`. -/
noncomputable def negHessianLambdaLambda {M : ℕ} (B B' B'' : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) (σA Λ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-(3 / Λ ^ 4) * (B⁻¹ * B').trace +
      (Λ ^ 6)⁻¹ * ((B⁻¹ * B'').trace - (B⁻¹ * B' * B⁻¹ * B').trace)) +
    (1 / (2 * σA ^ 2 * Λ ^ 6)) *
      (y ⬝ᵥ ((2 • (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) - B⁻¹ * B'' * B⁻¹) *ᵥ y)) +
    (3 / (2 * σA ^ 2 * Λ ^ 4)) * (y ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y))
/-- Definitional unfolding of `negHessianLambdaLambda`. -/
lemma negHessianLambdaLambda_def {M : ℕ} (B B' B'' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σA Λ : ℝ) : negHessianLambdaLambda B B' B'' y σA Λ =
      (1 / 2 : ℝ) * (-(3 / Λ ^ 4) * (B⁻¹ * B').trace +
          (Λ ^ 6)⁻¹ * ((B⁻¹ * B'').trace - (B⁻¹ * B' * B⁻¹ * B').trace)) +
        (1 / (2 * σA ^ 2 * Λ ^ 6)) *
          (y ⬝ᵥ ((2 • (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) - B⁻¹ * B'' * B⁻¹) *ᵥ y)) +
        (3 / (2 * σA ^ 2 * Λ ^ 4)) * (y ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y)) := rfl

/-- Symmetric `2 × 2` negated Hessian matrix `W⁻¹ = -∇² ln Z(σ_A, Λ)`. -/
noncomputable def negHessianLogZ {M : ℕ} (B B' B'' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σA Λ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => negHessianSigmaSigma M B y σA
    | 0, 1 => negHessianSigmaLambda B B' y σA Λ
    | 1, 0 => negHessianSigmaLambda B B' y σA Λ
    | 1, 1 => negHessianLambdaLambda B B' B'' y σA Λ

/-- Definitional unfolding of `negHessianLogZ`. -/
lemma negHessianLogZ_def {M : ℕ} (B B' B'' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σA Λ : ℝ) : negHessianLogZ B B' B'' y σA Λ =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => negHessianSigmaSigma M B y σA
        | 0, 1 => negHessianSigmaLambda B B' y σA Λ
        | 1, 0 => negHessianSigmaLambda B B' y σA Λ
        | 1, 1 => negHessianLambdaLambda B B' B'' y σA Λ := rfl

/-- `(0, 0)` entry of `negHessianLogZ`. -/
@[simp, grind =] lemma negHessianLogZ_zero_zero {M : ℕ} (B B' B'' : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) (σA Λ : ℝ) :
    negHessianLogZ B B' B'' y σA Λ 0 0 = negHessianSigmaSigma M B y σA := rfl

/-- `(0, 1)` entry of `negHessianLogZ`. -/
@[simp, grind =] lemma negHessianLogZ_zero_one {M : ℕ} (B B' B'' : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) (σA Λ : ℝ) :
    negHessianLogZ B B' B'' y σA Λ 0 1 = negHessianSigmaLambda B B' y σA Λ := rfl

/-- `(1, 0)` entry of `negHessianLogZ`. -/
@[simp, grind =] lemma negHessianLogZ_one_zero {M : ℕ} (B B' B'' : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) (σA Λ : ℝ) :
    negHessianLogZ B B' B'' y σA Λ 1 0 = negHessianSigmaLambda B B' y σA Λ := rfl

/-- `(1, 1)` entry of `negHessianLogZ`. -/
@[simp, grind =] lemma negHessianLogZ_one_one {M : ℕ} (B B' B'' : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) (σA Λ : ℝ) :
    negHessianLogZ B B' B'' y σA Λ 1 1 = negHessianLambdaLambda B B' B'' y σA Λ := rfl

/-- Symmetry of the `2 × 2` negated Hessian `negHessianLogZ`. -/
theorem isSymm_negHessianLogZ {M : ℕ} (B B' B'' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    (σA Λ : ℝ) : (negHessianLogZ B B' B'' y σA Λ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [negHessianLogZ_def]

private lemma hasFDerivAt_comp_fst {f : ℝ → ℝ} {f' σA Λ : ℝ} (hf : HasDerivAt f f' σA) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1) (f' • ContinuousLinearMap.fst ℝ ℝ ℝ) (σA, Λ) :=
  (hf.hasFDerivAt.comp (σA, Λ) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
    (by apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩; simp [mul_comm])

private lemma hasFDerivAt_comp_snd {f : ℝ → ℝ} {f' σA Λ : ℝ} (hf : HasDerivAt f f' Λ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ f p.2) (f' • ContinuousLinearMap.snd ℝ ℝ ℝ) (σA, Λ) :=
  (hf.hasFDerivAt.comp (σA, Λ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
    (by apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩; simp [mul_comm])

/-- Joint first Fréchet derivative of `(σA, Λ) ↦ logMarginalLikelihood M (covMatrixB θ Λ Δ) y σA`.
-/
theorem hasFDerivAt_logMarginalLikelihood {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    {σA Λ : ℝ} (hσA : σA ≠ 0) (hΛ : Λ ≠ 0) (Δ : Matrix (Fin M) (Fin M) ℝ)
    (hdet : (covMatrixB θ Λ Δ).det ≠ 0) (y : Fin M → ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ logMarginalLikelihood M (covMatrixB θ p.2 Δ) y p.1)
      (dLogZDSigmaA (covMatrixB θ Λ Δ) y σA • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dLogZDLambda (covMatrixB θ Λ Δ) (covMatrixBDeriv θ Λ) y σA Λ •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (σA, Λ) := by
  have hlog := hasFDerivAt_comp_fst (Λ := Λ) ((Real.hasDerivAt_log hσA).const_mul (-(M : ℝ)))
  have hdet_fd := hasFDerivAt_comp_snd (σA := σA)
    ((hasDerivAt_log_det_covMatrixB θ hΛ Δ hdet).const_mul (1 / 2 : ℝ))
  have hq := hasFDerivAt_comp_snd (σA := σA)
    (hasDerivAt_quadForm (hasDerivAt_inv_covMatrixB θ hΛ Δ hdet) y)
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * σA) σA :=
    ((hasDerivAt_pow 2 σA).const_mul 2).congr_deriv (by ring)
  have hinv2_d : HasDerivAt (fun s : ℝ ↦ (2 * s ^ 2)⁻¹) (-1 / σA ^ 3) σA :=
    (h2.inv (by positivity : 2 * σA ^ 2 ≠ 0)).congr_deriv (by field_simp; ring)
  have hfull := (hlog.sub hdet_fd).sub (hq.mul (hasFDerivAt_comp_fst (Λ := Λ) hinv2_d))
  have hfun : (((fun p : ℝ × ℝ ↦ -(M : ℝ) * Real.log p.1) -
      fun p ↦ (1 / 2 : ℝ) * Real.log (covMatrixB θ p.2 Δ).det) -
      (fun p ↦ y ⬝ᵥ ((covMatrixB θ p.2 Δ)⁻¹ *ᵥ y)) * fun p ↦ (2 * p.1 ^ 2)⁻¹) =
      fun p : ℝ × ℝ ↦ logMarginalLikelihood M (covMatrixB θ p.2 Δ) y p.1 := by
    ext p; simp [logMarginalLikelihood_def, div_eq_mul_inv]
  rw [hfun] at hfull; refine hfull.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
  simp [dLogZDSigmaA_def, dLogZDLambda_def, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg,
    dotProduct_smul, smul_eq_mul]; ring

/-- First partial derivative of `logMarginalLikelihood` with respect to `σ_A ≠ 0`. -/
theorem hasDerivAt_logMarginalLikelihood_sigmaA {N M : ℕ}
    (θ : Fin M → EuclideanSpace ℝ (Fin N)) {σA Λ : ℝ} (hσA : σA ≠ 0) (hΛ : Λ ≠ 0)
    (Δ : Matrix (Fin M) (Fin M) ℝ) (hdet : (covMatrixB θ Λ Δ).det ≠ 0) (y : Fin M → ℝ) :
    HasDerivAt (fun s ↦ logMarginalLikelihood M (covMatrixB θ Λ Δ) y s)
      (dLogZDSigmaA (covMatrixB θ Λ Δ) y σA) σA := by
  have h := (hasFDerivAt_logMarginalLikelihood θ hσA hΛ Δ hdet y).comp_hasDerivAt σA
    ((hasDerivAt_id σA).prodMk (hasDerivAt_const σA Λ))
  change HasDerivAt (fun s ↦ logMarginalLikelihood M (covMatrixB θ Λ Δ) y s) _ σA at h
  exact h.congr_deriv (by simp)

/-- First partial derivative of `logMarginalLikelihood` with respect to `Λ ≠ 0`. -/
theorem hasDerivAt_logMarginalLikelihood_lambda {N M : ℕ}
    (θ : Fin M → EuclideanSpace ℝ (Fin N)) {σA Λ : ℝ} (hσA : σA ≠ 0) (hΛ : Λ ≠ 0)
    (Δ : Matrix (Fin M) (Fin M) ℝ) (hdet : (covMatrixB θ Λ Δ).det ≠ 0) (y : Fin M → ℝ) :
    HasDerivAt (fun t ↦ logMarginalLikelihood M (covMatrixB θ t Δ) y σA)
      (dLogZDLambda (covMatrixB θ Λ Δ) (covMatrixBDeriv θ Λ) y σA Λ) Λ := by
  have h := (hasFDerivAt_logMarginalLikelihood θ hσA hΛ Δ hdet y).comp_hasDerivAt Λ
    ((hasDerivAt_const Λ σA).prodMk (hasDerivAt_id Λ))
  change HasDerivAt (fun t ↦ logMarginalLikelihood M (covMatrixB θ t Δ) y σA) _ Λ at h
  exact h.congr_deriv (by simp)

/-- Joint second Fréchet derivative (Hessian) of `∇ ln Z(σ_A, Λ)`, equal to `-negHessianLogZ`. -/
theorem hasFDerivAt_gradLogMarginalLikelihood {N M : ℕ}
    (θ : Fin M → EuclideanSpace ℝ (Fin N)) {σA Λ : ℝ} (hσA : σA ≠ 0) (hΛ : Λ ≠ 0)
    (Δ : Matrix (Fin M) (Fin M) ℝ) (hdet : (covMatrixB θ Λ Δ).det ≠ 0) (y : Fin M → ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦
        (dLogZDSigmaA (covMatrixB θ p.2 Δ) y p.1,
         dLogZDLambda (covMatrixB θ p.2 Δ) (covMatrixBDeriv θ p.2) y p.1 p.2))
      (ContinuousLinearMap.prod
        ((-negHessianLogZ (covMatrixB θ Λ Δ) (covMatrixBDeriv θ Λ)
          (covMatrixBSecondDeriv θ Λ) y σA Λ 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-negHessianLogZ (covMatrixB θ Λ Δ) (covMatrixBDeriv θ Λ)
          (covMatrixBSecondDeriv θ Λ) y σA Λ 0 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((-negHessianLogZ (covMatrixB θ Λ Δ) (covMatrixBDeriv θ Λ)
          (covMatrixBSecondDeriv θ Λ) y σA Λ 1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-negHessianLogZ (covMatrixB θ Λ Δ) (covMatrixBDeriv θ Λ)
          (covMatrixBSecondDeriv θ Λ) y σA Λ 1 1) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (σA, Λ) := by
  let B := fun t ↦ covMatrixB θ t Δ; let B' := covMatrixBDeriv θ
  have h1a_d : HasDerivAt (fun s : ℝ ↦ -(M : ℝ) * s⁻¹) ((M : ℝ) / σA ^ 2) σA :=
    ((hasDerivAt_inv hσA).const_mul (-(M : ℝ))).congr_deriv (by ring)
  have hq := hasFDerivAt_comp_snd (σA := σA)
    (hasDerivAt_quadForm (hasDerivAt_inv_covMatrixB θ hΛ Δ hdet) y)
  have hs3_d : HasDerivAt (fun s : ℝ ↦ (s ^ 3)⁻¹) (-(3 / σA ^ 4)) σA :=
    ((hasDerivAt_pow 3 σA).inv (pow_ne_zero 3 hσA)).congr_deriv (by field_simp; ring)
  have hcomp1 : HasFDerivAt (fun p : ℝ × ℝ ↦ dLogZDSigmaA (B p.2) y p.1)
      ((-negHessianLogZ (B Λ) (B' Λ) (covMatrixBSecondDeriv θ Λ) y σA Λ 0 0) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-negHessianLogZ (B Λ) (B' Λ) (covMatrixBSecondDeriv θ Λ) y σA Λ 0 1) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (σA, Λ) := by
    have hfun : ((fun p : ℝ × ℝ ↦ -(M : ℝ) * p.1⁻¹) +
        (fun p ↦ y ⬝ᵥ ((B p.2)⁻¹ *ᵥ y)) * fun p ↦ (p.1 ^ 3)⁻¹) =
        fun p ↦ dLogZDSigmaA (B p.2) y p.1 := by ext p; simp [dLogZDSigmaA_def, div_eq_mul_inv]
    refine (hfun ▸ (hasFDerivAt_comp_fst h1a_d).add
      (hq.mul (hasFDerivAt_comp_fst hs3_d))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
    simp [negHessianSigmaSigma_def, negHessianSigmaLambda_def,
      Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul, B, B']
    ring
  have htr := hasFDerivAt_comp_snd (σA := σA)
    ((hasDerivAt_deriv_log_det_covMatrixB θ hΛ Δ hdet).const_mul (-(1 / 2 : ℝ)))
  have hq2 := hasFDerivAt_comp_snd (σA := σA)
    (hasDerivAt_quadForm (hasDerivAt_deriv_inv_covMatrixB θ hΛ Δ hdet) y)
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * σA) σA :=
    ((hasDerivAt_pow 2 σA).const_mul 2).congr_deriv (by ring)
  have hs2_d : HasDerivAt (fun s : ℝ ↦ -(2 * s ^ 2)⁻¹) (1 / σA ^ 3) σA :=
    ((h2.inv (by positivity : 2 * σA ^ 2 ≠ 0)).neg).congr_deriv (by field_simp; ring)
  have hcomp2 : HasFDerivAt (fun p : ℝ × ℝ ↦ dLogZDLambda (B p.2) (B' p.2) y p.1 p.2)
      ((-negHessianLogZ (B Λ) (B' Λ) (covMatrixBSecondDeriv θ Λ) y σA Λ 1 0) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-negHessianLogZ (B Λ) (B' Λ) (covMatrixBSecondDeriv θ Λ) y σA Λ 1 1) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (σA, Λ) := by
    have hfun : ((fun p : ℝ × ℝ ↦ -(1 / 2 : ℝ) * ((p.2 ^ 3)⁻¹ * ((B p.2)⁻¹ * B' p.2).trace)) +
        (fun p ↦ y ⬝ᵥ ((-(p.2 ^ 3)⁻¹ • ((B p.2)⁻¹ * B' p.2 * (B p.2)⁻¹)) *ᵥ y)) *
          fun p ↦ -(2 * p.1 ^ 2)⁻¹) = fun p ↦ dLogZDLambda (B p.2) (B' p.2) y p.1 p.2 := by
      ext p; simp only [Pi.add_apply, Pi.mul_apply, dLogZDLambda_def, Matrix.neg_mulVec,
        Matrix.smul_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul, neg_smul]; ring
    refine (hfun ▸ htr.add (hq2.mul (hasFDerivAt_comp_fst hs2_d))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨v₁, v₂⟩
    simp [negHessianSigmaLambda_def, negHessianLambdaLambda_def,
      Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_neg,
      dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul, two_smul, B, B']; ring
  exact hcomp1.prodMk hcomp2

/-- Second partial derivative `∂²_{σ_A σ_A} ln Z = -W⁻¹_{σ_A σ_A}`. -/
theorem hasDerivAt_dLogZDSigmaA_sigmaA {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    {σA Λ : ℝ} (hσA : σA ≠ 0) (hΛ : Λ ≠ 0) (Δ : Matrix (Fin M) (Fin M) ℝ)
    (hdet : (covMatrixB θ Λ Δ).det ≠ 0) (y : Fin M → ℝ) :
    HasDerivAt (fun s ↦ dLogZDSigmaA (covMatrixB θ Λ Δ) y s)
      (-negHessianSigmaSigma M (covMatrixB θ Λ Δ) y σA) σA := by
  have h := (hasFDerivAt_gradLogMarginalLikelihood θ hσA hΛ Δ hdet y).fst.comp_hasDerivAt σA
    ((hasDerivAt_id σA).prodMk (hasDerivAt_const σA Λ))
  change HasDerivAt (fun s ↦ dLogZDSigmaA (covMatrixB θ Λ Δ) y s) _ σA at h
  exact h.congr_deriv (by simp)

/-- Mixed partial derivative `∂_Λ ∂_{σ_A} ln Z = -W⁻¹_{σ_A Λ}`. -/
theorem hasDerivAt_dLogZDSigmaA_lambda {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    {σA Λ : ℝ} (hσA : σA ≠ 0) (hΛ : Λ ≠ 0) (Δ : Matrix (Fin M) (Fin M) ℝ)
    (hdet : (covMatrixB θ Λ Δ).det ≠ 0) (y : Fin M → ℝ) :
    HasDerivAt (fun t ↦ dLogZDSigmaA (covMatrixB θ t Δ) y σA)
      (-negHessianSigmaLambda (covMatrixB θ Λ Δ) (covMatrixBDeriv θ Λ) y σA Λ) Λ := by
  have h := (hasFDerivAt_gradLogMarginalLikelihood θ hσA hΛ Δ hdet y).fst.comp_hasDerivAt Λ
    ((hasDerivAt_const Λ σA).prodMk (hasDerivAt_id Λ))
  change HasDerivAt (fun t ↦ dLogZDSigmaA (covMatrixB θ t Δ) y σA) _ Λ at h
  exact h.congr_deriv (by simp)

/-- Mixed partial derivative `∂_{σ_A} ∂_Λ ln Z = -W⁻¹_{σ_A Λ}` (for all `Λ : ℝ`). -/
theorem hasDerivAt_dLogZDLambda_sigmaA {M : ℕ} (B B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ)
    {σA : ℝ} (hσA : σA ≠ 0) (Λ : ℝ) :
    HasDerivAt (fun s ↦ dLogZDLambda B B' y s Λ) (-negHessianSigmaLambda B B' y σA Λ) σA := by
  by_cases hΛ : Λ = 0
  · subst hΛ
    have hz : -negHessianSigmaLambda B B' y σA 0 = 0 := by
      simp [negHessianSigmaLambda_def, _root_.inv_zero]
    have hconst : (fun s : ℝ ↦ dLogZDLambda B B' y s 0) = fun _ ↦ 0 := by
      ext s; simp [dLogZDLambda_def, _root_.inv_zero]
    rw [hz, hconst]; exact hasDerivAt_const σA 0
  · have hp : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 * Λ ^ 3) (4 * σA * Λ ^ 3) σA :=
      (((hasDerivAt_pow 2 σA).const_mul 2).mul_const (Λ ^ 3)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (2 * s ^ 2 * Λ ^ 3)⁻¹) (-(Λ ^ 3 * σA ^ 3)⁻¹) σA :=
      (hp.inv (by positivity : 2 * σA ^ 2 * Λ ^ 3 ≠ 0)).congr_deriv (by field_simp; ring)
    have hfull : HasDerivAt (fun s ↦ dLogZDLambda B B' y s Λ) _ σA :=
      (hasDerivAt_const σA (-(1 / 2 : ℝ) * ((Λ ^ 3)⁻¹ * (B⁻¹ * B').trace))).add
        (h2.mul_const (y ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y)))
    exact hfull.congr_deriv (by rw [negHessianSigmaLambda_def]; ring)

/-- Pure `Λ` second partial derivative `∂²_{Λ Λ} ln Z = -W⁻¹_{Λ Λ}`. -/
theorem hasDerivAt_dLogZDLambda_lambda {N M : ℕ} (θ : Fin M → EuclideanSpace ℝ (Fin N))
    {σA Λ : ℝ} (hσA : σA ≠ 0) (hΛ : Λ ≠ 0) (Δ : Matrix (Fin M) (Fin M) ℝ)
    (hdet : (covMatrixB θ Λ Δ).det ≠ 0) (y : Fin M → ℝ) :
    HasDerivAt (fun t ↦ dLogZDLambda (covMatrixB θ t Δ) (covMatrixBDeriv θ t) y σA t)
      (-negHessianLambdaLambda (covMatrixB θ Λ Δ) (covMatrixBDeriv θ Λ)
        (covMatrixBSecondDeriv θ Λ) y σA Λ) Λ := by
  have h := (hasFDerivAt_gradLogMarginalLikelihood θ hσA hΛ Δ hdet y).snd.comp_hasDerivAt Λ
    ((hasDerivAt_const Λ σA).prodMk (hasDerivAt_id Λ))
  change HasDerivAt (fun t ↦ dLogZDLambda (covMatrixB θ t Δ) (covMatrixBDeriv θ t) y σA t) _ Λ
    at h
  exact h.congr_deriv (by simp)

/-- Hyperparameter variance `W_{Λ Λ} = (W⁻¹)⁻¹_{1 1}`. -/
noncomputable def hyperparamVarLambda (WInv : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := WInv⁻¹ 1 1

/-- Definitional unfolding of `hyperparamVarLambda`. -/
lemma hyperparamVarLambda_def (WInv : Matrix (Fin 2) (Fin 2) ℝ) :
    hyperparamVarLambda WInv = WInv⁻¹ 1 1 := rfl

/-- Closed-form `2 × 2` inverse formula for `W_{Λ Λ}` when `W⁻¹` is symmetric. -/
theorem hyperparamVarLambda_eq (WInv : Matrix (Fin 2) (Fin 2) ℝ) (hsymm : WInv 0 1 = WInv 1 0) :
    hyperparamVarLambda WInv = WInv 0 0 / (WInv 0 0 * WInv 1 1 - WInv 0 1 ^ 2) := by
  rw [hyperparamVarLambda_def, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two,
    Matrix.det_fin_two, Ring.inverse_eq_inv, smul_eq_mul]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hsymm]; ring

/-- Total emulator variance `σ_Y^2(θ) = σ_Y,coef^2(θ) + W_{Λ Λ} (∂_Λ Y(θ))^2`. -/
noncomputable def totalEmulatorVar {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (B B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (σASq W_LL : ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  emulatorCoeffVar θtrain Λ B σASq θ + W_LL * (dEmulatorMeanDLambda θtrain Λ B B' y θ) ^ 2

/-- Definitional unfolding of `totalEmulatorVar`. -/
lemma totalEmulatorVar_def {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (B B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (σASq W_LL : ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) : totalEmulatorVar θtrain Λ B B' y σASq W_LL θ =
      emulatorCoeffVar θtrain Λ B σASq θ +
        W_LL * (dEmulatorMeanDLambda θtrain Λ B B' y θ) ^ 2 := rfl

/-- Nonnegativity of `totalEmulatorVar`. -/
theorem totalEmulatorVar_nonneg {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hB : (covMatrixB θtrain Λ Δ).PosDef) (hΔ : Δ.PosSemidef)
    (B' : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) {σASq W_LL : ℝ} (hσ : 0 ≤ σASq)
    (hW : 0 ≤ W_LL) (θ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ totalEmulatorVar θtrain Λ (covMatrixB θtrain Λ Δ) B' y σASq W_LL θ :=
  add_nonneg (emulatorCoeffVar_nonneg θtrain Λ hB hΔ hσ θ) (mul_nonneg hW (sq_nonneg _))

end HyperparameterCalculus

/-! ### Training-Point Behavior and Non-Vacuity Witness -/

section TrainingPointBehavior

private lemma inv_mulVec_col {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ} (hdet : B.det ≠ 0)
    (c : Fin M) : B⁻¹ *ᵥ B.col c = Pi.single c 1 := by
  have h1 : B *ᵥ (Pi.single c (1 : ℝ)) = B.col c := by ext i; simp [Matrix.mulVec_single]
  rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdet.isUnit, Matrix.one_mulVec]

private lemma row_vecMul_inv {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ} (hdet : B.det ≠ 0)
    (c : Fin M) : B.row c ᵥ* B⁻¹ = Pi.single c 1 := by
  have h1 : (Pi.single c (1 : ℝ)) ᵥ* B = B.row c := by ext j; simp [Matrix.single_vecMul]
  rw [← h1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv B hdet.isUnit, Matrix.vecMul_one]

/-- Training-site mean formula with symmetric noise `Δ`. -/
theorem emulatorMean_train_eq_sub_noise {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.IsSymm)
    (hdet : (covMatrixB θtrain Λ Δ).det ≠ 0) (y : Fin M → ℝ) (c : Fin M) :
    emulatorMean θtrain Λ (covMatrixB θtrain Λ Δ) y (θtrain c) =
      y c - Δ.row c ⬝ᵥ ((covMatrixB θtrain Λ Δ)⁻¹ *ᵥ y) := by
  let B := covMatrixB θtrain Λ Δ
  have hΔcol : Δ.col c = Δ.row c := by
    ext a; simpa [Matrix.col_apply, Matrix.row_apply] using (congrFun (congrFun hΔ.eq a) c).symm
  have hk : (fun a ↦ gaussianKernel Λ (θtrain a) (θtrain c)) = B.row c - Δ.col c := by
    ext a; have he := congrFun (congrFun hΔ.eq a) c; simp only [Matrix.transpose_apply] at he
    simp only [Pi.sub_apply, Matrix.row_apply, Matrix.col_apply, B, covMatrixB_apply,
      covMatrixC0_apply, gaussianKernel_symm]; linarith
  rw [emulatorMean_def, dualWeights_def, hk, dotProduct_sub, dotProduct_comm (B⁻¹ *ᵥ y) (B.row c),
    Matrix.dotProduct_mulVec, row_vecMul_inv hdet c, single_dotProduct, one_mul,
    dotProduct_comm (B⁻¹ *ᵥ y) (Δ.col c), hΔcol]

/-- At zero noise `Δ = 0`, `emulatorMean` exactly interpolates `Y(θ_c) = y_c`. -/
theorem emulatorMean_train_eq {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (hdet : (covMatrixC0 θtrain Λ).det ≠ 0) (y : Fin M → ℝ) (c : Fin M) :
    emulatorMean θtrain Λ (covMatrixC0 θtrain Λ) y (θtrain c) = y c := by
  have h := emulatorMean_train_eq_sub_noise θtrain Λ Matrix.isSymm_zero
    (by simpa using hdet) y c
  have hrow0 : (0 : Matrix (Fin M) (Fin M) ℝ).row c = 0 := rfl
  simpa only [covMatrixB_zero_noise, hrow0, zero_dotProduct, sub_zero] using h

/-- At zero noise `Δ = 0`, `∂_Λ Y(θ_c)` vanishes at every training point. -/
theorem dEmulatorMeanDLambda_train_eq_zero {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) (hdet : (covMatrixC0 θtrain Λ).det ≠ 0) (y : Fin M → ℝ) (c : Fin M) :
    dEmulatorMeanDLambda θtrain Λ (covMatrixC0 θtrain Λ) (covMatrixBDeriv θtrain Λ) y
      (θtrain c) = 0 := by
  let B := covMatrixC0 θtrain Λ; let B' := covMatrixBDeriv θtrain Λ
  have hk' : (fun a ↦ ‖θtrain c - θtrain a‖ ^ 2 * gaussianKernel Λ (θtrain c) (θtrain a)) =
      B'.row c := by ext a; rfl
  have hk : (fun a ↦ gaussianKernel Λ (θtrain c) (θtrain a)) = B.row c := by ext a; rfl
  have hassoc : B.row c ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y) =
      (B.row c ᵥ* B⁻¹) ⬝ᵥ ((B' * B⁻¹) *ᵥ y) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  rw [dEmulatorMeanDLambda_def, hk', hk, hassoc, row_vecMul_inv hdet c]
  have h2 : (Pi.single c (1 : ℝ)) ⬝ᵥ ((B' * B⁻¹) *ᵥ y) = B'.row c ⬝ᵥ (B⁻¹ *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, single_dotProduct, one_mul, Matrix.mulVec_apply]
  rw [h2, sub_self, mul_zero]

/-- General noisy training-site coefficient variance formula for symmetric `Δ`. -/
theorem emulatorCoeffVar_train_eq {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    {Δ : Matrix (Fin M) (Fin M) ℝ} (hΔ : Δ.IsSymm)
    (hdet : (covMatrixB θtrain Λ Δ).det ≠ 0) (σASq : ℝ) (c : Fin M) :
    emulatorCoeffVar θtrain Λ (covMatrixB θtrain Λ Δ) σASq (θtrain c) =
      σASq * (Δ c c - Δ.row c ⬝ᵥ ((covMatrixB θtrain Λ Δ)⁻¹ *ᵥ Δ.col c)) := by
  let B := covMatrixB θtrain Λ Δ
  have hBsymm : B.IsSymm := isSymm_covMatrixB θtrain Λ hΔ
  have hk1 : (fun a ↦ gaussianKernel Λ (θtrain c) (θtrain a)) = B.col c - Δ.col c := by
    ext a; simp [B, covMatrixB_apply, covMatrixC0_apply, gaussianKernel_symm]
  have hk2 : (fun b ↦ gaussianKernel Λ (θtrain b) (θtrain c)) = B.col c - Δ.col c := by
    ext b; simp [B, covMatrixB_apply, covMatrixC0_apply, gaussianKernel_symm]
  have hBinv : B⁻¹ *ᵥ (B.col c - Δ.col c) = Pi.single c 1 - B⁻¹ *ᵥ Δ.col c := by
    rw [Matrix.mulVec_sub, inv_mulVec_col hdet c]
  have hBc_dot : B.col c ⬝ᵥ (B⁻¹ *ᵥ Δ.col c) = Δ c c := by
    have hrow : B.col c = B.row c := by
      ext a; simpa [Matrix.col_apply, Matrix.row_apply] using
        (congrFun (congrFun hBsymm.eq a) c).symm
    rw [hrow, Matrix.dotProduct_mulVec, row_vecMul_inv hdet c, single_dotProduct, one_mul]; rfl
  have hΔ_row : Δ.col c = Δ.row c := by
    ext a; simpa [Matrix.col_apply, Matrix.row_apply] using (congrFun (congrFun hΔ.eq a) c).symm
  rw [emulatorCoeffVar_def, hk1, hk2, hBinv, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    dotProduct_single, mul_one, dotProduct_single, mul_one, hBc_dot, hΔ_row]
  simp only [Matrix.col_apply, Matrix.row_apply, B, covMatrixB_apply, covMatrixC0_diag]
  congr 1; ring

/-- At zero noise `Δ = 0`, the coefficient variance vanishes at every training site. -/
theorem emulatorCoeffVar_train_eq_zero {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (hdet : (covMatrixC0 θtrain Λ).det ≠ 0) (σASq : ℝ) (c : Fin M) :
    emulatorCoeffVar θtrain Λ (covMatrixC0 θtrain Λ) σASq (θtrain c) = 0 := by
  have hrow0 : (0 : Matrix (Fin M) (Fin M) ℝ).row c = 0 := rfl
  simpa only [covMatrixB_zero_noise, Matrix.zero_apply, hrow0, zero_dotProduct,
    sub_zero, mul_zero] using
    emulatorCoeffVar_train_eq θtrain Λ Matrix.isSymm_zero (by simpa using hdet) σASq c

/-- At zero noise `Δ = 0`, the total emulator variance vanishes at every training site. -/
theorem totalEmulatorVar_train_eq_zero {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (hdet : (covMatrixC0 θtrain Λ).det ≠ 0) (y : Fin M → ℝ) (σASq W_LL : ℝ) (c : Fin M) :
    totalEmulatorVar θtrain Λ (covMatrixC0 θtrain Λ) (covMatrixBDeriv θtrain Λ) y σASq W_LL
      (θtrain c) = 0 := by
  rw [totalEmulatorVar_def, emulatorCoeffVar_train_eq_zero θtrain Λ hdet σASq c,
    dEmulatorMeanDLambda_train_eq_zero θtrain Λ hdet y c]; ring

/-- With nonzero diagonal nugget `(α ^ 2) • 1` and `0 < σASq`, the training-site coefficient
variance is strictly positive at every training site. -/
theorem emulatorCoeffVar_train_nugget_pos {N M : ℕ} (θtrain : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) {α : ℝ} (hα : α ≠ 0) {σASq : ℝ} (hσ : 0 < σASq) (c : Fin M) :
    0 < emulatorCoeffVar θtrain Λ (covMatrixB θtrain Λ ((α ^ 2) • 1)) σASq (θtrain c) := by
  let Δ : Matrix (Fin M) (Fin M) ℝ := (α ^ 2) • 1
  let B := covMatrixB θtrain Λ Δ; let C0 := covMatrixC0 θtrain Λ
  have hB : B.PosDef := posDef_covMatrixB_nugget θtrain Λ hα
  rw [emulatorCoeffVar_train_eq θtrain Λ (by simp [Δ, Matrix.IsSymm]) hB.det_pos.ne' σASq c]
  let v : Fin M → ℝ := B⁻¹ *ᵥ Pi.single c 1
  have hv_eq : C0 *ᵥ v + (α ^ 2) • v = Pi.single c 1 := by
    have hmul : B *ᵥ v = Pi.single c 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB.det_pos.ne'.isUnit, Matrix.one_mulVec]
    simpa only [B, covMatrixB_def, Δ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      using hmul
  let w : Fin M → ℝ := C0 *ᵥ v
  have hw_eq : w = Pi.single c 1 - (α ^ 2) • v := eq_sub_of_add_eq hv_eq
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hvc : v = (α ^ 2)⁻¹ • Pi.single c 1 := by
      have h1 : (α ^ 2) • v = Pi.single c 1 := by simpa [w, hw0] using hv_eq
      rw [← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hα), one_smul]
    have hc : w c = (α ^ 2)⁻¹ := by simp [w, hvc, C0, Matrix.mulVec_smul, Matrix.mulVec_single]
    rw [hw0, Pi.zero_apply] at hc; exact (inv_ne_zero (pow_ne_zero 2 hα)) hc.symm
  have hpos_w : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i))
    (fun h ↦ hw_ne (_root_.dotProduct_self_eq_zero.mp h.symm))
  have hdot_id : 1 - α ^ 2 * B⁻¹ c c = w ⬝ᵥ w + α ^ 2 * (v ⬝ᵥ w) := by
    have h1 : w ⬝ᵥ Pi.single c (1 : ℝ) = 1 - α ^ 2 * B⁻¹ c c := by
      rw [dotProduct_single, mul_one, hw_eq]; simp [v, Matrix.mulVec_single]
    have h2 : w ⬝ᵥ Pi.single c (1 : ℝ) = w ⬝ᵥ (w + (α ^ 2) • v) := by rw [← hv_eq]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm w v] at h2; linarith
  have hΔrow : Δ.row c ⬝ᵥ (B⁻¹ *ᵥ Δ.col c) = α ^ 4 * B⁻¹ c c := by
    have hrow : Δ.row c = (α ^ 2) • Pi.single c (1 : ℝ) := by
      ext j; simp [Δ, Pi.single_apply, Matrix.one_apply, eq_comm]
    have hcol : Δ.col c = (α ^ 2) • Pi.single c (1 : ℝ) := by
      ext i; simp [Δ, Pi.single_apply, Matrix.one_apply]
    rw [hrow, hcol, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, single_dotProduct,
      smul_eq_mul, smul_eq_mul, one_mul, Matrix.mulVec_single]; simp [Matrix.col_apply]; ring
  rw [show Δ c c = α ^ 2 by simp [Δ], hΔrow,
    show α ^ 2 - α ^ 4 * B⁻¹ c c = α ^ 2 * (1 - α ^ 2 * B⁻¹ c c) by ring, hdot_id]
  exact mul_pos hσ (mul_pos (sq_pos_of_ne_zero hα) (add_pos_of_pos_of_nonneg hpos_w
    (mul_nonneg (sq_nonneg α) ((posSemidef_covMatrixC0 θtrain Λ).dotProduct_mulVec_nonneg v))))

/-- Concrete non-vacuous intended-domain witness in dimension `N = 2` with `M = 2` distinct
training sites, `Λ = 1`, and `y = ![1, 2]`. -/
theorem exists_nontrivial_emulator_witness :
    ∃ (θtrain : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ) (θnew : EuclideanSpace ℝ (Fin 2)),
      Function.Injective θtrain ∧ y ≠ 0 ∧ θnew ∉ Set.range θtrain ∧
      (covMatrixB θtrain 1 0).PosDef ∧ (covMatrixB θtrain 1 ((1 / 10 : ℝ) ^ 2 • 1)).PosDef ∧
      0 < profileSigmaASqMLE (covMatrixB θtrain 1 0) y ∧
      (∀ c : Fin 2, emulatorMean θtrain 1 (covMatrixB θtrain 1 0) y (θtrain c) = y c) ∧
      (∀ c : Fin 2, totalEmulatorVar θtrain 1 (covMatrixB θtrain 1 0)
        (covMatrixBDeriv θtrain 1) y 1 (1 / 4) (θtrain c) = 0) ∧
      0 < emulatorCoeffVar θtrain 1 (covMatrixB θtrain 1 0) 1 θnew ∧
      0 < emulatorCoeffVar θtrain 1 (covMatrixB θtrain 1 ((1 / 10 : ℝ) ^ 2 • 1)) 1
        (θtrain 0) := by
  let θtrain : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
  let θnew : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let y : Fin 2 → ℝ := ![1, 2]
  have hθ : Function.Injective θtrain := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab; simp [θtrain] at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab; simp [θtrain] at h0
    · rfl
  have hy : y ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; simp [y] at h
  have hnew : θnew ∉ Set.range θtrain := by
    rintro ⟨i, hi⟩; fin_cases i
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hi; simp [θtrain, θnew] at h1
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi; simp [θtrain, θnew] at h0
  have hB0 : (covMatrixB θtrain 1 0).PosDef :=
    posDef_covMatrixB hθ one_ne_zero Matrix.PosSemidef.zero
  have hdet0 : (covMatrixC0 θtrain 1).det ≠ 0 := by
    simpa [covMatrixB_zero_noise] using hB0.det_pos.ne'
  refine ⟨θtrain, y, θnew, hθ, hy, hnew, hB0, posDef_covMatrixB_nugget θtrain 1 (by norm_num),
    profileSigmaASqMLE_pos (by decide) hB0 hy,
    fun c ↦ by simpa [covMatrixB_zero_noise] using emulatorMean_train_eq θtrain 1 hdet0 y c,
    fun c ↦ by simpa [covMatrixB_zero_noise] using
      totalEmulatorVar_train_eq_zero θtrain 1 hdet0 y 1 (1 / 4) c,
    emulatorCoeffVar_pos hθ one_ne_zero Matrix.PosSemidef.zero one_pos hnew,
    emulatorCoeffVar_train_nugget_pos θtrain 1 (by norm_num) one_pos 0⟩

end TrainingPointBehavior

end Papers.arxiv_2610_29685
